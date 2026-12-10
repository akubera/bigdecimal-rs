//! addition routines
//!

use crate::*;
use super::*;


pub(crate) fn add_bigdecimals(
    mut a: BigDecimal,
    mut b: BigDecimal,
) -> BigDecimal {
    if b.is_zero() {
        a.extend_scale_to(b.scale);
        return a;
    }

    if a.is_zero() {
        b.extend_scale_to(a.scale);
        return b;
    }

    let (a, b) = match a.scale.cmp(&b.scale) {
        Ordering::Equal => (a, b),
        Ordering::Less => (a.take_and_scale(b.scale), b),
        Ordering::Greater => (b.take_and_scale(a.scale), a),
    };

    add_aligned_bigdecimals(a, b)
}

fn add_aligned_bigdecimals(
    mut a: BigDecimal,
    mut b: BigDecimal,
) -> BigDecimal {
    debug_assert_eq!(a.scale, b.scale);
    if a.int_val.bits() >= b.int_val.bits() {
        a.int_val += b.int_val;
        a
    } else {
        b.int_val += a.int_val;
        b
    }
}


pub(crate) fn add_bigdecimal_refs<'a, 'b, Lhs, Rhs>(
    lhs: Lhs,
    rhs: Rhs,
    ctx: Option<&Context>,
) -> BigDecimal
where
    Rhs: Into<BigDecimalRef<'a>>,
    Lhs: Into<BigDecimalRef<'b>>,
{
    use stdlib::cmp::Ordering::*;

    let lhs = lhs.into();
    let rhs = rhs.into();
    if rhs.is_zero() {
        let scale_diff = rhs.scale.saturating_sub(lhs.scale).max(0).min(15);
        let sum = lhs.to_owned_with_scale(lhs.scale + scale_diff);
        return match ctx {
            Some(ctx) => ctx.round_decimal(sum),
            None => sum,
        };
    }
    if lhs.is_zero() {
        let scale_diff = lhs.scale.saturating_sub(rhs.scale).max(0).min(15);
        let sum = rhs.to_owned_with_scale(rhs.scale + scale_diff);
        return match ctx {
            Some(ctx) => ctx.round_decimal(sum),
            None => sum,
        };
    }

    match lhs.scale.cmp(&rhs.scale) {
        Equal => {
            let sum = add_aligned_bigdecimal_ref_ref(lhs, rhs);
            match ctx {
                Some(ctx) => ctx.round_decimal(sum),
                None => sum,
            }
        }
        Greater => {
            add_unaligned_bigdecimal_ref_ref(lhs, rhs, ctx)
        }
        Less => {
            add_unaligned_bigdecimal_ref_ref(rhs, lhs, ctx)
        }
    }
}


pub(crate) fn addassign_bigdecimals(
    lhs: &mut BigDecimal,
    rhs: BigDecimal,
) {
    if rhs.is_zero() {
        return;
    }
    if lhs.is_zero() {
        *lhs = rhs;
        return;
    }
    lhs.add_assign(rhs.to_ref());
}


pub(crate) fn addassign_bigdecimal_ref<'a, T: Into<BigDecimalRef<'a>>>(
    lhs: &mut BigDecimal,
    rhs: T,
) {
    // TODO: Replace to_owned() with efficient addition algorithm
    let rhs = rhs.into().to_owned();
    match lhs.scale.cmp(&rhs.scale) {
        Ordering::Less => {
            let scaled = lhs.with_scale(rhs.scale);
            lhs.int_val = scaled.int_val + &rhs.int_val;
            lhs.scale = rhs.scale;
        }
        Ordering::Greater => {
            let scaled = rhs.with_scale(lhs.scale);
            lhs.int_val += scaled.int_val;
        }
        Ordering::Equal => {
            lhs.int_val += &rhs.int_val;
        }
    }
}

pub(crate) fn addassign_scaled_biguint(
    lhs: &mut WithScale<BigUint>,
    rhs: WithScale<&BigUint>,
) {
    use stdlib::cmp::Ordering::*;

    if rhs.value.is_zero() {
        return;
    }
    match diff(lhs.scale, rhs.scale) {
        (Equal, _) => {
            lhs.value += rhs.value;
        }
        (Less, d) => {
            lhs.scale += d as i64;
            multiply_by_ten_to_the_uint(&mut lhs.value, d);
            lhs.value += rhs.value;
        }
        (Greater, d) => {
            let mut tmp = rhs.value.clone();
            multiply_by_ten_to_the_uint(&mut tmp, d);
            lhs.value += tmp;
        }
    }
}


/// Add BigDecimal references which have the same scale (integer addition)
fn add_aligned_bigdecimal_ref_ref(
    lhs: BigDecimalRef, rhs: BigDecimalRef
) -> BigDecimal {
    debug_assert!(!lhs.is_zero() && !rhs.is_zero());
    debug_assert_eq!(lhs.scale, rhs.scale);

    if lhs.digits.bits() >= rhs.digits.bits() {
        lhs.to_owned() + rhs
    } else {
        rhs.to_owned() + lhs
    }
}

fn add_unaligned_bigdecimal_ref_ref(
    lhs: BigDecimalRef, rhs: BigDecimalRef, ctx: Option<&Context>,
) -> BigDecimal {
    debug_assert!(!lhs.is_zero() && !rhs.is_zero());
    debug_assert!(lhs.scale > rhs.scale);

    if let Some(ctx) = ctx {
        if let Some(rounded) = add_unaligned_with_sticky_digit(lhs, rhs, ctx) {
            return rounded;
        }
    }

    let scale_diff = (i128::from(lhs.scale) - i128::from(rhs.scale)) as u64;

    let shifted_rhs_digits = rhs.digits * ten_to_the_uint(scale_diff);
    let shifted_rhs_int = BigInt::from_biguint(rhs.sign, shifted_rhs_digits);
    let shifted_rhs = BigDecimal::new(shifted_rhs_int, lhs.scale);

    let sum = shifted_rhs + lhs;
    match ctx {
        Some(ctx) => ctx.round_decimal(sum),
        None => sum,
    }
}

/// When adding under a rounding `Context` and `lhs` lies strictly below both
/// all digits of `rhs` and the rounding guard digit (even allowing for a
/// 1-digit borrow when signs differ), `lhs` only affects rounding through its
/// sign and non-zero sticky bit. Replace `lhs` with `±1` at a sticky position
/// relative to `rhs` (around scale 0, then shifted back by `rhs.scale`) so
/// rounding produces the exact same value and scale without materializing the
/// zero gap or overflowing near `i64::MIN` / `i64::MAX`.
fn add_unaligned_with_sticky_digit(
    lhs: BigDecimalRef,
    rhs: BigDecimalRef,
    ctx: &Context,
) -> Option<BigDecimal> {
    use stdlib::convert::TryFrom;

    debug_assert!(!lhs.is_zero() && !rhs.is_zero());
    debug_assert!(lhs.scale > rhs.scale);

    let rhs_digits = i128::from(rhs.count_digits());
    let lhs_digits = i128::from(lhs.count_digits());

    let rhs_lsd = -i128::from(rhs.scale);
    let rhs_msd = rhs_digits - 1 + rhs_lsd;
    let lhs_msd = lhs_digits - 1 - i128::from(lhs.scale);

    let prec = i128::from(ctx.precision().get());

    // Position strictly below both rhs's least significant digit and the
    // lowest possible guard digit (rhs_msd - prec - 1 when borrowing drops
    // the sum's MSD by 1).
    let sticky_pos = rhs_lsd.min(rhs_msd - prec - 1) - 1;
    if lhs_msd > sticky_pos {
        return None;
    }

    let shift = u64::try_from(rhs_lsd - sticky_pos).ok()?;
    let rel_scale = i64::try_from(shift).ok()?;

    let mut shifted_rhs_digits = if shift < 20 {
        rhs.digits * ten_to_the_u64(shift as u8)
    } else {
        rhs.digits * ten_to_the_uint(shift)
    };

    if rhs.sign == lhs.sign {
        shifted_rhs_digits += 1u8;
    } else {
        debug_assert!(!shifted_rhs_digits.is_zero());
        shifted_rhs_digits -= 1u8;
    }

    let approx = BigDecimal::new(BigInt::from_biguint(rhs.sign, shifted_rhs_digits), rel_scale);
    let mut rounded = ctx.round_decimal(approx);
    rounded.scale = rounded.scale.checked_add(rhs.scale).expect("precision overflow");
    Some(rounded)
}


#[cfg(test)]
mod test {
    use super::*;

    include!("addition.tests.rs");
}
