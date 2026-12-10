mod add_bigdecimals {
    use super::*;
    use paste::paste;

    macro_rules! impl_case {
        ( $name:ident: $a:literal + $b:literal = $c:literal ) => {

            #[test]
            fn $name() {
                let lhs: BigDecimal = $a.parse().unwrap();
                let rhs: BigDecimal = $b.parse().unwrap();

                let l_plus_r = add_bigdecimals(lhs.clone(), rhs.clone());
                let r_plus_l = add_bigdecimals(rhs, lhs);

                let expected: BigDecimal = $c.parse().unwrap();
                assert_eq!(expected.int_val, l_plus_r.int_val);
                assert_eq!(expected.scale, l_plus_r.scale);

                assert_eq!(expected.int_val, r_plus_l.int_val);
                assert_eq!(expected.scale, r_plus_l.scale);
            }

            paste! {
                #[test]
                fn [< $name _refs >]() {
                    let lhs: BigDecimal = $a.parse().unwrap();
                    let rhs: BigDecimal = $b.parse().unwrap();

                    let l_plus_r = add_bigdecimal_refs(&lhs, &rhs, None);
                    let r_plus_l = add_bigdecimal_refs(&rhs, &lhs, None);

                    let expected: BigDecimal = $c.parse().unwrap();
                    assert_eq!(expected.int_val, l_plus_r.int_val);
                    assert_eq!(expected.scale, l_plus_r.scale);

                    assert_eq!(expected.int_val, r_plus_l.int_val);
                    assert_eq!(expected.scale, r_plus_l.scale);
                }
            }
        };
    }

    impl_case!(case_1d2345_123d45: "1.2345" + "123.45" = "124.6845");
    impl_case!(case_123d43e5_1d2345: "123.43e5" + "1.2345" = "12343001.2345");

    impl_case!(case_0_0: "0" + "0" = "0");
    impl_case!(case_0_0d00: "0" + "0.00" = "0.00");
    impl_case!(case_10_0d00: "10" + "0.00" = "10.00");
    impl_case!(case_22132e2_0d0000: "22132e2" + "0.0000" = "2213200.0000");
    impl_case!(case_n316d79_0en6: "-316.79" + "0e-6" = "-316.790000");
}

mod add_bigdecimal_refs_with_context {
    use super::*;
    use stdlib::num::NonZeroU64;

    const ALL_ROUNDING_MODES: [RoundingMode; 8] = [
        RoundingMode::Up,
        RoundingMode::Down,
        RoundingMode::Ceiling,
        RoundingMode::Floor,
        RoundingMode::HalfUp,
        RoundingMode::HalfDown,
        RoundingMode::HalfEven,
        RoundingMode::Up05,
    ];

    fn assert_same_decimal(actual: &BigDecimal, expected: &BigDecimal, label: &str) {
        assert_eq!(
            actual.int_val, expected.int_val,
            "{}: int_val mismatch (actual={}, expected={})",
            label, actual, expected
        );
        assert_eq!(
            actual.scale, expected.scale,
            "{}: scale mismatch (actual={}, expected={})",
            label, actual, expected
        );
    }

    #[test]
    fn matches_exact_add_then_round_across_boundaries_and_modes() {
        let base_operands = [
            "1",
            "-1",
            "10",
            "-10",
            "1.000",
            "1.00000",
            "9",
            "9.99",
            "9.99999999",
            "-9.99999999",
            "1.5",
            "-1.5",
            "2.5",
            "1.005",
            "1.00500",
            "-1.005",
            "1.015",
            "1.005000001",
            "1.004999999",
            "123456789",
            "100000000",
            "1000000000",
            "10000000000",
            "1e-5",
            "1e20",
            "0",
            "0e-20",
        ];

        let perturbations = [
            "1e-2",
            "-1e-2",
            "5e-3",
            "-5e-3",
            "9.99e-3",
            "-9.99e-3",
            "1e-4",
            "-1e-4",
            "5e-5",
            "-5e-5",
            "1e-9",
            "-1e-9",
            "5e-10",
            "-5e-10",
            "77e-11",
            "-77e-11",
            "77e-12",
            "-77e-12",
            "77e-20",
            "-77e-20",
            "77000e-35",
            "-77000e-35",
            "987654321e-40",
            "-987654321e-40",
            "0",
            "0e-30",
        ];

        let precisions = [1u64, 2, 3, 4, 9, 20, 25];

        for &a_str in &base_operands {
            let a: BigDecimal = a_str.parse().unwrap();
            for &b_str in &perturbations {
                let b: BigDecimal = b_str.parse().unwrap();
                let exact_ab = &a + &b;
                let exact_ba = &b + &a;

                for &prec in &precisions {
                    let prec_nz = NonZeroU64::new(prec).unwrap();
                    for &mode in &ALL_ROUNDING_MODES {
                        let ctx = Context::new(prec_nz, mode);
                        let expected_ab = exact_ab.with_precision_round(prec_nz, mode);
                        let expected_ba = exact_ba.with_precision_round(prec_nz, mode);

                        let ab = ctx.add_refs(&a, &b);
                        let ba = ctx.add_refs(&b, &a);

                        assert_same_decimal(&ab, &expected_ab, "add_refs(a, b)");
                        assert_same_decimal(&ba, &expected_ba, "add_refs(b, a)");
                    }
                }
            }
        }
    }

    #[test]
    fn large_negative_exponent_gap_addx447_and_addx457() {
        let tiny_neg: BigDecimal = "-77e-9999999".parse().unwrap();
        let tiny_pos: BigDecimal = "77e-9999999".parse().unwrap();
        let small_neg: BigDecimal = "-77e-20".parse().unwrap();
        let small_pos: BigDecimal = "77e-20".parse().unwrap();

        let bases = ["1", "-1", "10", "-10", "9.99999999", "1.000000000000", "1.00500"];

        for &prec in &[1u64, 3, 9, 25] {
            let prec_nz = NonZeroU64::new(prec).unwrap();
            let (ref_neg, ref_pos): (BigDecimal, BigDecimal) = if prec <= 9 {
                (small_neg.clone(), small_pos.clone())
            } else {
                ("-77e-40".parse().unwrap(), "77e-40".parse().unwrap())
            };

            for &base_str in &bases {
                let base: BigDecimal = base_str.parse().unwrap();

                for &(tiny, small) in &[(&tiny_neg, &ref_neg), (&tiny_pos, &ref_pos)] {
                    let exact_ref_sum = &base + small;

                    for &mode in &ALL_ROUNDING_MODES {
                        let ctx = Context::new(prec_nz, mode);
                        let expected = exact_ref_sum.with_precision_round(prec_nz, mode);

                        let ab = ctx.add_refs(&base, tiny);
                        let ba = ctx.add_refs(tiny, &base);
                        assert_same_decimal(&ab, &expected, "large gap (base, tiny)");
                        assert_same_decimal(&ba, &expected, "large gap (tiny, base)");

                        let mut dest: BigDecimal = "12345.6789".parse().unwrap();
                        ctx.add_refs_into(&base, tiny, &mut dest);
                        assert_same_decimal(&dest, &expected, "add_refs_into large gap");
                    }
                }
            }
        }
    }

    #[test]
    fn large_positive_and_opposite_sign_exponent_gaps() {
        let prec_nz = NonZeroU64::new(9).unwrap();

        let huge_pos: BigDecimal = "1e9999999".parse().unwrap();
        let huge_neg: BigDecimal = "-1e9999999".parse().unwrap();
        let small_int: BigDecimal = "-77".parse().unwrap();
        let tiny_neg: BigDecimal = "-77e-9999999".parse().unwrap();
        let tiny_pos: BigDecimal = "77e-9999999".parse().unwrap();

        for &mode in &ALL_ROUNDING_MODES {
            let ctx = Context::new(prec_nz, mode);

            // Reference at scale 0 shifted to scale -9999999
            let ref_sub_pos = ("1".parse::<BigDecimal>().unwrap() + &"-77e-20".parse::<BigDecimal>().unwrap())
                .with_precision_round(prec_nz, mode);
            let ref_add_pos = ("1".parse::<BigDecimal>().unwrap() + &"77e-20".parse::<BigDecimal>().unwrap())
                .with_precision_round(prec_nz, mode);
            let ref_sub_neg = ("-1".parse::<BigDecimal>().unwrap() + &"-77e-20".parse::<BigDecimal>().unwrap())
                .with_precision_round(prec_nz, mode);
            let ref_add_neg = ("-1".parse::<BigDecimal>().unwrap() + &"77e-20".parse::<BigDecimal>().unwrap())
                .with_precision_round(prec_nz, mode);

            let exp_huge_sub = BigDecimal::new(ref_sub_pos.int_val.clone(), ref_sub_pos.scale - 9_999_999);
            let exp_huge_add = BigDecimal::new(ref_add_pos.int_val.clone(), ref_add_pos.scale - 9_999_999);
            let exp_neg_sub = BigDecimal::new(ref_sub_neg.int_val.clone(), ref_sub_neg.scale - 9_999_999);
            let exp_neg_add = BigDecimal::new(ref_add_neg.int_val.clone(), ref_add_neg.scale - 9_999_999);

            assert_same_decimal(&ctx.add_refs(&huge_pos, &small_int), &exp_huge_sub, "1e9999999 + -77");
            assert_same_decimal(&ctx.add_refs(&small_int, &huge_pos), &exp_huge_sub, "-77 + 1e9999999");
            assert_same_decimal(&ctx.add_refs(&huge_pos, &tiny_neg), &exp_huge_sub, "1e9999999 + -77e-9999999");
            assert_same_decimal(&ctx.add_refs(&huge_pos, &tiny_pos), &exp_huge_add, "1e9999999 + 77e-9999999");
            assert_same_decimal(&ctx.add_refs(&huge_neg, &tiny_neg), &exp_neg_sub, "-1e9999999 + -77e-9999999");
            assert_same_decimal(&ctx.add_refs(&huge_neg, &tiny_pos), &exp_neg_add, "-1e9999999 + 77e-9999999");
        }
    }

    #[test]
    fn extreme_i64_scale_gaps_do_not_overflow() {
        let prec_nz = NonZeroU64::new(9).unwrap();

        let one = BigDecimal::new(BigInt::from(1), 0);
        let max_scale_neg = BigDecimal::new(BigInt::from(-77), i64::MAX);
        let max_scale_pos = BigDecimal::new(BigInt::from(77), i64::MAX);
        let min_scale_one = BigDecimal::new(BigInt::from(1), i64::MIN);

        for &mode in &ALL_ROUNDING_MODES {
            let ctx = Context::new(prec_nz, mode);

            let ref_sub = (&one + &"-77e-20".parse::<BigDecimal>().unwrap())
                .with_precision_round(prec_nz, mode);
            let ref_add = (&one + &"77e-20".parse::<BigDecimal>().unwrap())
                .with_precision_round(prec_nz, mode);

            assert_same_decimal(&ctx.add_refs(&one, &max_scale_neg), &ref_sub, "1 + -77e-i64::MAX");
            assert_same_decimal(&ctx.add_refs(&max_scale_neg, &one), &ref_sub, "-77e-i64::MAX + 1");
            assert_same_decimal(&ctx.add_refs(&one, &max_scale_pos), &ref_add, "1 + 77e-i64::MAX");

            // Gap > i64::MAX (from scale i64::MIN to scale i64::MAX)
            let expected_min = BigDecimal::new(ref_sub.int_val.clone(), i64::MIN + ref_sub.scale);
            assert_same_decimal(
                &ctx.add_refs(&min_scale_one, &max_scale_neg),
                &expected_min,
                "1e(-i64::MIN) + -77e-i64::MAX",
            );
            assert_same_decimal(
                &ctx.add_refs(&max_scale_neg, &min_scale_one),
                &expected_min,
                "-77e-i64::MAX + 1e(-i64::MIN)",
            );
        }
    }

    #[test]
    fn exact_cancellation_and_overlap_are_preserved() {
        let prec_nz = NonZeroU64::new(3).unwrap();
        let ctx_even = Context::new(prec_nz, RoundingMode::HalfEven);
        let ctx_up = Context::new(prec_nz, RoundingMode::HalfUp);

        // b cancels a's trailing digit at -9 -> exact 1.005 (tie)
        let a: BigDecimal = "1.005000001".parse().unwrap();
        let b: BigDecimal = "-1e-9".parse().unwrap();
        assert_same_decimal(&ctx_even.add_refs(&a, &b), &"1.00".parse().unwrap(), "overlap tie HalfEven");
        assert_same_decimal(&ctx_up.add_refs(&a, &b), &"1.01".parse().unwrap(), "overlap tie HalfUp");

        // Exact cancellation to zero
        let x: BigDecimal = "123.4500".parse().unwrap();
        let neg_x: BigDecimal = "-123.45".parse().unwrap();
        let expected_zero = (&x + &neg_x).with_precision_round(prec_nz, RoundingMode::HalfEven);
        assert_same_decimal(&ctx_even.add_refs(&x, &neg_x), &expected_zero, "exact cancellation");
    }
}
