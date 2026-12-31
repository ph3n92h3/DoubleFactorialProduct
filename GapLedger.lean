import OddGap
import GapRows.S0
import GapRows.S1
import GapRows.S2
import GapRows.S3
import GapRows.S4
import GapRows.S5
import GapRows.S6
import GapRows.S7
import GapRows.S8
import GapRows.S9
import GapRows.S10
import GapRows.S11

namespace OddGap
set_option maxRecDepth 4096
set_option maxHeartbeats 0
def ledger : List (List Data) := [
  part0_0,
  part0_10,
  part0_20,
  part0_30,
  part0_40,
  part0_50,
  part0_60,
  part0_70,
  part0_80,
  part0_90,
  part0_100,
  part0_110,
  part0_120,
  part0_130,
  part0_140,
  part0_150,
  part0_160,
  part0_170,
  part0_180,
  part0_190,
  part0_200,
  part0_210,
  part0_220,
  part0_230,
  part0_240,
  part0_250,
  part1_0,
  part1_10,
  part1_20,
  part1_30,
  part1_40,
  part1_50,
  part1_60,
  part1_70,
  part1_80,
  part1_90,
  part1_100,
  part1_110,
  part1_120,
  part1_130,
  part1_140,
  part1_150,
  part1_160,
  part1_170,
  part1_180,
  part1_190,
  part1_200,
  part1_210,
  part1_220,
  part1_230,
  part1_240,
  part1_250,
  part2_0,
  part2_10,
  part2_20,
  part2_30,
  part2_40,
  part2_50,
  part2_60,
  part2_70,
  part2_80,
  part2_90,
  part2_100,
  part2_110,
  part2_120,
  part2_130,
  part2_140,
  part2_150,
  part2_160,
  part2_170,
  part2_180,
  part2_190,
  part2_200,
  part2_210,
  part2_220,
  part2_230,
  part2_240,
  part2_250,
  part3_0,
  part3_10,
  part3_20,
  part3_30,
  part3_40,
  part3_50,
  part3_60,
  part3_70,
  part3_80,
  part3_90,
  part3_100,
  part3_110,
  part3_120,
  part3_130,
  part3_140,
  part3_150,
  part3_160,
  part3_170,
  part3_180,
  part3_190,
  part3_200,
  part3_210,
  part3_220,
  part3_230,
  part3_240,
  part3_250,
  part4_0,
  part4_10,
  part4_20,
  part4_30,
  part4_40,
  part4_50,
  part4_60,
  part4_70,
  part4_80,
  part4_90,
  part4_100,
  part4_110,
  part4_120,
  part4_130,
  part4_140,
  part4_150,
  part4_160,
  part4_170,
  part4_180,
  part4_190,
  part4_200,
  part4_210,
  part4_220,
  part4_230,
  part4_240,
  part4_250,
  part5_0,
  part5_10,
  part5_20,
  part5_30,
  part5_40,
  part5_50,
  part5_60,
  part5_70,
  part5_80,
  part5_90,
  part5_100,
  part5_110,
  part5_120,
  part5_130,
  part5_140,
  part5_150,
  part5_160,
  part5_170,
  part5_180,
  part5_190,
  part5_200,
  part5_210,
  part5_220,
  part5_230,
  part5_240,
  part5_250,
  part6_0,
  part6_10,
  part6_20,
  part6_30,
  part6_40,
  part6_50,
  part6_60,
  part6_70,
  part6_80,
  part6_90,
  part6_100,
  part6_110,
  part6_120,
  part6_130,
  part6_140,
  part6_150,
  part6_160,
  part6_170,
  part6_180,
  part6_190,
  part6_200,
  part6_210,
  part6_220,
  part6_230,
  part6_240,
  part6_250,
  part7_0,
  part7_10,
  part7_20,
  part7_30,
  part7_40,
  part7_50,
  part7_60,
  part7_70,
  part7_80,
  part7_90,
  part7_100,
  part7_110,
  part7_120,
  part7_130,
  part7_140,
  part7_150,
  part7_160,
  part7_170,
  part7_180,
  part7_190,
  part7_200,
  part7_210,
  part7_220,
  part7_230,
  part7_240,
  part7_250,
  part8_0,
  part8_10,
  part8_20,
  part8_30,
  part8_40,
  part8_50,
  part8_60,
  part8_70,
  part8_80,
  part8_90,
  part8_100,
  part8_110,
  part8_120,
  part8_130,
  part8_140,
  part8_150,
  part8_160,
  part8_170,
  part8_180,
  part8_190,
  part8_200,
  part8_210,
  part8_220,
  part8_230,
  part8_240,
  part8_250,
  part9_0,
  part9_10,
  part9_20,
  part9_30,
  part9_40,
  part9_50,
  part9_60,
  part9_70,
  part9_80,
  part9_90,
  part9_100,
  part9_110,
  part9_120,
  part9_130,
  part9_140,
  part9_150,
  part9_160,
  part9_170,
  part9_180,
  part9_190,
  part9_200,
  part9_210,
  part9_220,
  part9_230,
  part9_240,
  part9_250,
  part10_0,
  part10_10,
  part10_20,
  part10_30,
  part10_40,
  part10_50,
  part10_60,
  part10_70,
  part10_80,
  part10_90,
  part10_100,
  part10_110,
  part10_120,
  part10_130,
  part10_140,
  part10_150,
  part10_160,
  part10_170,
  part10_180,
  part10_190,
  part10_200,
  part10_210,
  part10_220,
  part10_230,
  part10_240,
  part10_250,
  part11_0,
  part11_10,
  part11_20,
  part11_30,
  part11_40,
  part11_50,
  part11_60,
  part11_70,
  part11_80,
  part11_90,
  part11_100,
  part11_110,
  part11_120,
  part11_130,
  part11_140,
  part11_150,
  part11_160,
  part11_170,
  part11_180,
  part11_190,
  part11_200,
  part11_210,
  part11_220,
  part11_230,
  part11_240,
  part11_250]
private theorem joinRows {x : List Data} {xs : List (List Data)}
    (h : x.all Data.valid = true) (t : xs.all (fun r => r.all Data.valid) = true) :
    (x::xs).all (fun r => r.all Data.valid) = true := by
  rw [List.all_cons, h, t]; rfl

theorem good : ledger.all (fun rows => rows.all Data.valid) = true := by
  unfold ledger
  refine joinRows ok0_0 ?_
  refine joinRows ok0_10 ?_
  refine joinRows ok0_20 ?_
  refine joinRows ok0_30 ?_
  refine joinRows ok0_40 ?_
  refine joinRows ok0_50 ?_
  refine joinRows ok0_60 ?_
  refine joinRows ok0_70 ?_
  refine joinRows ok0_80 ?_
  refine joinRows ok0_90 ?_
  refine joinRows ok0_100 ?_
  refine joinRows ok0_110 ?_
  refine joinRows ok0_120 ?_
  refine joinRows ok0_130 ?_
  refine joinRows ok0_140 ?_
  refine joinRows ok0_150 ?_
  refine joinRows ok0_160 ?_
  refine joinRows ok0_170 ?_
  refine joinRows ok0_180 ?_
  refine joinRows ok0_190 ?_
  refine joinRows ok0_200 ?_
  refine joinRows ok0_210 ?_
  refine joinRows ok0_220 ?_
  refine joinRows ok0_230 ?_
  refine joinRows ok0_240 ?_
  refine joinRows ok0_250 ?_
  refine joinRows ok1_0 ?_
  refine joinRows ok1_10 ?_
  refine joinRows ok1_20 ?_
  refine joinRows ok1_30 ?_
  refine joinRows ok1_40 ?_
  refine joinRows ok1_50 ?_
  refine joinRows ok1_60 ?_
  refine joinRows ok1_70 ?_
  refine joinRows ok1_80 ?_
  refine joinRows ok1_90 ?_
  refine joinRows ok1_100 ?_
  refine joinRows ok1_110 ?_
  refine joinRows ok1_120 ?_
  refine joinRows ok1_130 ?_
  refine joinRows ok1_140 ?_
  refine joinRows ok1_150 ?_
  refine joinRows ok1_160 ?_
  refine joinRows ok1_170 ?_
  refine joinRows ok1_180 ?_
  refine joinRows ok1_190 ?_
  refine joinRows ok1_200 ?_
  refine joinRows ok1_210 ?_
  refine joinRows ok1_220 ?_
  refine joinRows ok1_230 ?_
  refine joinRows ok1_240 ?_
  refine joinRows ok1_250 ?_
  refine joinRows ok2_0 ?_
  refine joinRows ok2_10 ?_
  refine joinRows ok2_20 ?_
  refine joinRows ok2_30 ?_
  refine joinRows ok2_40 ?_
  refine joinRows ok2_50 ?_
  refine joinRows ok2_60 ?_
  refine joinRows ok2_70 ?_
  refine joinRows ok2_80 ?_
  refine joinRows ok2_90 ?_
  refine joinRows ok2_100 ?_
  refine joinRows ok2_110 ?_
  refine joinRows ok2_120 ?_
  refine joinRows ok2_130 ?_
  refine joinRows ok2_140 ?_
  refine joinRows ok2_150 ?_
  refine joinRows ok2_160 ?_
  refine joinRows ok2_170 ?_
  refine joinRows ok2_180 ?_
  refine joinRows ok2_190 ?_
  refine joinRows ok2_200 ?_
  refine joinRows ok2_210 ?_
  refine joinRows ok2_220 ?_
  refine joinRows ok2_230 ?_
  refine joinRows ok2_240 ?_
  refine joinRows ok2_250 ?_
  refine joinRows ok3_0 ?_
  refine joinRows ok3_10 ?_
  refine joinRows ok3_20 ?_
  refine joinRows ok3_30 ?_
  refine joinRows ok3_40 ?_
  refine joinRows ok3_50 ?_
  refine joinRows ok3_60 ?_
  refine joinRows ok3_70 ?_
  refine joinRows ok3_80 ?_
  refine joinRows ok3_90 ?_
  refine joinRows ok3_100 ?_
  refine joinRows ok3_110 ?_
  refine joinRows ok3_120 ?_
  refine joinRows ok3_130 ?_
  refine joinRows ok3_140 ?_
  refine joinRows ok3_150 ?_
  refine joinRows ok3_160 ?_
  refine joinRows ok3_170 ?_
  refine joinRows ok3_180 ?_
  refine joinRows ok3_190 ?_
  refine joinRows ok3_200 ?_
  refine joinRows ok3_210 ?_
  refine joinRows ok3_220 ?_
  refine joinRows ok3_230 ?_
  refine joinRows ok3_240 ?_
  refine joinRows ok3_250 ?_
  refine joinRows ok4_0 ?_
  refine joinRows ok4_10 ?_
  refine joinRows ok4_20 ?_
  refine joinRows ok4_30 ?_
  refine joinRows ok4_40 ?_
  refine joinRows ok4_50 ?_
  refine joinRows ok4_60 ?_
  refine joinRows ok4_70 ?_
  refine joinRows ok4_80 ?_
  refine joinRows ok4_90 ?_
  refine joinRows ok4_100 ?_
  refine joinRows ok4_110 ?_
  refine joinRows ok4_120 ?_
  refine joinRows ok4_130 ?_
  refine joinRows ok4_140 ?_
  refine joinRows ok4_150 ?_
  refine joinRows ok4_160 ?_
  refine joinRows ok4_170 ?_
  refine joinRows ok4_180 ?_
  refine joinRows ok4_190 ?_
  refine joinRows ok4_200 ?_
  refine joinRows ok4_210 ?_
  refine joinRows ok4_220 ?_
  refine joinRows ok4_230 ?_
  refine joinRows ok4_240 ?_
  refine joinRows ok4_250 ?_
  refine joinRows ok5_0 ?_
  refine joinRows ok5_10 ?_
  refine joinRows ok5_20 ?_
  refine joinRows ok5_30 ?_
  refine joinRows ok5_40 ?_
  refine joinRows ok5_50 ?_
  refine joinRows ok5_60 ?_
  refine joinRows ok5_70 ?_
  refine joinRows ok5_80 ?_
  refine joinRows ok5_90 ?_
  refine joinRows ok5_100 ?_
  refine joinRows ok5_110 ?_
  refine joinRows ok5_120 ?_
  refine joinRows ok5_130 ?_
  refine joinRows ok5_140 ?_
  refine joinRows ok5_150 ?_
  refine joinRows ok5_160 ?_
  refine joinRows ok5_170 ?_
  refine joinRows ok5_180 ?_
  refine joinRows ok5_190 ?_
  refine joinRows ok5_200 ?_
  refine joinRows ok5_210 ?_
  refine joinRows ok5_220 ?_
  refine joinRows ok5_230 ?_
  refine joinRows ok5_240 ?_
  refine joinRows ok5_250 ?_
  refine joinRows ok6_0 ?_
  refine joinRows ok6_10 ?_
  refine joinRows ok6_20 ?_
  refine joinRows ok6_30 ?_
  refine joinRows ok6_40 ?_
  refine joinRows ok6_50 ?_
  refine joinRows ok6_60 ?_
  refine joinRows ok6_70 ?_
  refine joinRows ok6_80 ?_
  refine joinRows ok6_90 ?_
  refine joinRows ok6_100 ?_
  refine joinRows ok6_110 ?_
  refine joinRows ok6_120 ?_
  refine joinRows ok6_130 ?_
  refine joinRows ok6_140 ?_
  refine joinRows ok6_150 ?_
  refine joinRows ok6_160 ?_
  refine joinRows ok6_170 ?_
  refine joinRows ok6_180 ?_
  refine joinRows ok6_190 ?_
  refine joinRows ok6_200 ?_
  refine joinRows ok6_210 ?_
  refine joinRows ok6_220 ?_
  refine joinRows ok6_230 ?_
  refine joinRows ok6_240 ?_
  refine joinRows ok6_250 ?_
  refine joinRows ok7_0 ?_
  refine joinRows ok7_10 ?_
  refine joinRows ok7_20 ?_
  refine joinRows ok7_30 ?_
  refine joinRows ok7_40 ?_
  refine joinRows ok7_50 ?_
  refine joinRows ok7_60 ?_
  refine joinRows ok7_70 ?_
  refine joinRows ok7_80 ?_
  refine joinRows ok7_90 ?_
  refine joinRows ok7_100 ?_
  refine joinRows ok7_110 ?_
  refine joinRows ok7_120 ?_
  refine joinRows ok7_130 ?_
  refine joinRows ok7_140 ?_
  refine joinRows ok7_150 ?_
  refine joinRows ok7_160 ?_
  refine joinRows ok7_170 ?_
  refine joinRows ok7_180 ?_
  refine joinRows ok7_190 ?_
  refine joinRows ok7_200 ?_
  refine joinRows ok7_210 ?_
  refine joinRows ok7_220 ?_
  refine joinRows ok7_230 ?_
  refine joinRows ok7_240 ?_
  refine joinRows ok7_250 ?_
  refine joinRows ok8_0 ?_
  refine joinRows ok8_10 ?_
  refine joinRows ok8_20 ?_
  refine joinRows ok8_30 ?_
  refine joinRows ok8_40 ?_
  refine joinRows ok8_50 ?_
  refine joinRows ok8_60 ?_
  refine joinRows ok8_70 ?_
  refine joinRows ok8_80 ?_
  refine joinRows ok8_90 ?_
  refine joinRows ok8_100 ?_
  refine joinRows ok8_110 ?_
  refine joinRows ok8_120 ?_
  refine joinRows ok8_130 ?_
  refine joinRows ok8_140 ?_
  refine joinRows ok8_150 ?_
  refine joinRows ok8_160 ?_
  refine joinRows ok8_170 ?_
  refine joinRows ok8_180 ?_
  refine joinRows ok8_190 ?_
  refine joinRows ok8_200 ?_
  refine joinRows ok8_210 ?_
  refine joinRows ok8_220 ?_
  refine joinRows ok8_230 ?_
  refine joinRows ok8_240 ?_
  refine joinRows ok8_250 ?_
  refine joinRows ok9_0 ?_
  refine joinRows ok9_10 ?_
  refine joinRows ok9_20 ?_
  refine joinRows ok9_30 ?_
  refine joinRows ok9_40 ?_
  refine joinRows ok9_50 ?_
  refine joinRows ok9_60 ?_
  refine joinRows ok9_70 ?_
  refine joinRows ok9_80 ?_
  refine joinRows ok9_90 ?_
  refine joinRows ok9_100 ?_
  refine joinRows ok9_110 ?_
  refine joinRows ok9_120 ?_
  refine joinRows ok9_130 ?_
  refine joinRows ok9_140 ?_
  refine joinRows ok9_150 ?_
  refine joinRows ok9_160 ?_
  refine joinRows ok9_170 ?_
  refine joinRows ok9_180 ?_
  refine joinRows ok9_190 ?_
  refine joinRows ok9_200 ?_
  refine joinRows ok9_210 ?_
  refine joinRows ok9_220 ?_
  refine joinRows ok9_230 ?_
  refine joinRows ok9_240 ?_
  refine joinRows ok9_250 ?_
  refine joinRows ok10_0 ?_
  refine joinRows ok10_10 ?_
  refine joinRows ok10_20 ?_
  refine joinRows ok10_30 ?_
  refine joinRows ok10_40 ?_
  refine joinRows ok10_50 ?_
  refine joinRows ok10_60 ?_
  refine joinRows ok10_70 ?_
  refine joinRows ok10_80 ?_
  refine joinRows ok10_90 ?_
  refine joinRows ok10_100 ?_
  refine joinRows ok10_110 ?_
  refine joinRows ok10_120 ?_
  refine joinRows ok10_130 ?_
  refine joinRows ok10_140 ?_
  refine joinRows ok10_150 ?_
  refine joinRows ok10_160 ?_
  refine joinRows ok10_170 ?_
  refine joinRows ok10_180 ?_
  refine joinRows ok10_190 ?_
  refine joinRows ok10_200 ?_
  refine joinRows ok10_210 ?_
  refine joinRows ok10_220 ?_
  refine joinRows ok10_230 ?_
  refine joinRows ok10_240 ?_
  refine joinRows ok10_250 ?_
  refine joinRows ok11_0 ?_
  refine joinRows ok11_10 ?_
  refine joinRows ok11_20 ?_
  refine joinRows ok11_30 ?_
  refine joinRows ok11_40 ?_
  refine joinRows ok11_50 ?_
  refine joinRows ok11_60 ?_
  refine joinRows ok11_70 ?_
  refine joinRows ok11_80 ?_
  refine joinRows ok11_90 ?_
  refine joinRows ok11_100 ?_
  refine joinRows ok11_110 ?_
  refine joinRows ok11_120 ?_
  refine joinRows ok11_130 ?_
  refine joinRows ok11_140 ?_
  refine joinRows ok11_150 ?_
  refine joinRows ok11_160 ?_
  refine joinRows ok11_170 ?_
  refine joinRows ok11_180 ?_
  refine joinRows ok11_190 ?_
  refine joinRows ok11_200 ?_
  refine joinRows ok11_210 ?_
  refine joinRows ok11_220 ?_
  refine joinRows ok11_230 ?_
  refine joinRows ok11_240 ?_
  refine joinRows ok11_250 ?_
  rfl

theorem excludes {rows : List Data} {d : Data} {n : Nat}
    (hr : rows ∈ ledger) (hd : d ∈ rows)
    (lo : 2*(d.D-1) < n) (odd : n % 2 = 1) (hi : n < 2^d.H) :
    ¬ hits n d.D d.q d.terms :=
  sound (List.all_eq_true.mp (List.all_eq_true.mp good rows hr) d hd) lo odd hi

end OddGap
#print axioms OddGap.excludes
