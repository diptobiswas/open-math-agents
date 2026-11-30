import SPRowFalseRow0
import SPRowFalseRow1
import SPRowFalseRow2
import SPRowTrueRow0
import SPRowTrueRow1
import SPRowTrueRow2
import SPRowTrueRow3
import SPRowTrueRow4
import SPRowTrueRow5
import SPRowTrueRow6
import SPRowTrueRow7
import SPRowTrueRow8
import SPRowTrueRow9
import SPRowTrueRow10
import SPRowTrueRow11
import SPRowTrueRow12
import SPRowTrueRow13
import SPRowTrueRow14
import SPRowTrueRow15
import SPRowTrueRow16
import SPRowTrueRow17
import SPRowTrueRow18
import SPRowTrueRow19
import SPRowTrueRow20
import SPExtraFalse0
import SPExtraFalse4
import SPExtraTrue0
import SPExtraTrue4
import SPExtraTrue8
import SPExtraTrue12
import SPExtraTrue16
import SPExtraTrue20
namespace UnitaryResearch.SemiprimePathTable
set_option maxHeartbeats 1200000
theorem falseTable {p : ℕ} (hit : Inside false p) : Row false p :=by
  rcases hit with low|extra
  · change p≤256 at low
    by_cases upper0 : p<100
    · let i : Fin 100:=⟨p-0,by omega⟩
      have e : 0+i.val=p :=by dsimp [i];omega
      exact e ▸ falseRow0 i
    by_cases upper1 : p<200
    · let i : Fin 100:=⟨p-100,by omega⟩
      have e : 100+i.val=p :=by dsimp [i];omega
      exact e ▸ falseRow1 i
    let i : Fin 57:=⟨p-200,by omega⟩
    have e : 200+i.val=p :=by dsimp [i];omega
    exact e ▸ falseRow2 i
  · change p∈[277, 313, 397, 421, 457] at extra
    simp only [List.mem_cons,List.not_mem_nil,or_false] at extra
    rcases extra with rfl|rfl|rfl|rfl|rfl
    · exact falsePoint277
    · exact falsePoint313
    · exact falsePoint397
    · exact falsePoint421
    · exact falsePoint457
theorem trueTable {p : ℕ} (hit : Inside true p) : Row true p :=by
  rcases hit with low|extra
  · change p≤2048 at low
    by_cases upper0 : p<100
    · let i : Fin 100:=⟨p-0,by omega⟩
      have e : 0+i.val=p :=by dsimp [i];omega
      exact e ▸ trueRow0 i
    by_cases upper1 : p<200
    · let i : Fin 100:=⟨p-100,by omega⟩
      have e : 100+i.val=p :=by dsimp [i];omega
      exact e ▸ trueRow1 i
    by_cases upper2 : p<300
    · let i : Fin 100:=⟨p-200,by omega⟩
      have e : 200+i.val=p :=by dsimp [i];omega
      exact e ▸ trueRow2 i
    by_cases upper3 : p<400
    · let i : Fin 100:=⟨p-300,by omega⟩
      have e : 300+i.val=p :=by dsimp [i];omega
      exact e ▸ trueRow3 i
    by_cases upper4 : p<500
    · let i : Fin 100:=⟨p-400,by omega⟩
      have e : 400+i.val=p :=by dsimp [i];omega
      exact e ▸ trueRow4 i
    by_cases upper5 : p<600
    · let i : Fin 100:=⟨p-500,by omega⟩
      have e : 500+i.val=p :=by dsimp [i];omega
      exact e ▸ trueRow5 i
    by_cases upper6 : p<700
    · let i : Fin 100:=⟨p-600,by omega⟩
      have e : 600+i.val=p :=by dsimp [i];omega
      exact e ▸ trueRow6 i
    by_cases upper7 : p<800
    · let i : Fin 100:=⟨p-700,by omega⟩
      have e : 700+i.val=p :=by dsimp [i];omega
      exact e ▸ trueRow7 i
    by_cases upper8 : p<900
    · let i : Fin 100:=⟨p-800,by omega⟩
      have e : 800+i.val=p :=by dsimp [i];omega
      exact e ▸ trueRow8 i
    by_cases upper9 : p<1000
    · let i : Fin 100:=⟨p-900,by omega⟩
      have e : 900+i.val=p :=by dsimp [i];omega
      exact e ▸ trueRow9 i
    by_cases upper10 : p<1100
    · let i : Fin 100:=⟨p-1000,by omega⟩
      have e : 1000+i.val=p :=by dsimp [i];omega
      exact e ▸ trueRow10 i
    by_cases upper11 : p<1200
    · let i : Fin 100:=⟨p-1100,by omega⟩
      have e : 1100+i.val=p :=by dsimp [i];omega
      exact e ▸ trueRow11 i
    by_cases upper12 : p<1300
    · let i : Fin 100:=⟨p-1200,by omega⟩
      have e : 1200+i.val=p :=by dsimp [i];omega
      exact e ▸ trueRow12 i
    by_cases upper13 : p<1400
    · let i : Fin 100:=⟨p-1300,by omega⟩
      have e : 1300+i.val=p :=by dsimp [i];omega
      exact e ▸ trueRow13 i
    by_cases upper14 : p<1500
    · let i : Fin 100:=⟨p-1400,by omega⟩
      have e : 1400+i.val=p :=by dsimp [i];omega
      exact e ▸ trueRow14 i
    by_cases upper15 : p<1600
    · let i : Fin 100:=⟨p-1500,by omega⟩
      have e : 1500+i.val=p :=by dsimp [i];omega
      exact e ▸ trueRow15 i
    by_cases upper16 : p<1700
    · let i : Fin 100:=⟨p-1600,by omega⟩
      have e : 1600+i.val=p :=by dsimp [i];omega
      exact e ▸ trueRow16 i
    by_cases upper17 : p<1800
    · let i : Fin 100:=⟨p-1700,by omega⟩
      have e : 1700+i.val=p :=by dsimp [i];omega
      exact e ▸ trueRow17 i
    by_cases upper18 : p<1900
    · let i : Fin 100:=⟨p-1800,by omega⟩
      have e : 1800+i.val=p :=by dsimp [i];omega
      exact e ▸ trueRow18 i
    by_cases upper19 : p<2000
    · let i : Fin 100:=⟨p-1900,by omega⟩
      have e : 1900+i.val=p :=by dsimp [i];omega
      exact e ▸ trueRow19 i
    let i : Fin 49:=⟨p-2000,by omega⟩
    have e : 2000+i.val=p :=by dsimp [i];omega
    exact e ▸ trueRow20 i
  · change p∈[2137, 2341, 2473, 2557, 2593, 2797, 2857, 2917, 3061, 3217, 3253, 3313, 3517, 3733, 4021, 4057, 4273, 5113, 6121, 12241, 24481] at extra
    simp only [List.mem_cons,List.not_mem_nil,or_false] at extra
    rcases extra with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact truePoint2137
    · exact truePoint2341
    · exact truePoint2473
    · exact truePoint2557
    · exact truePoint2593
    · exact truePoint2797
    · exact truePoint2857
    · exact truePoint2917
    · exact truePoint3061
    · exact truePoint3217
    · exact truePoint3253
    · exact truePoint3313
    · exact truePoint3517
    · exact truePoint3733
    · exact truePoint4021
    · exact truePoint4057
    · exact truePoint4273
    · exact truePoint5113
    · exact truePoint6121
    · exact truePoint12241
    · exact truePoint24481
theorem table {s p} (inside : Inside s p) : Row s p :=by
  cases s with
  | false => exact falseTable inside
  | true => exact trueTable inside
#print axioms table
end UnitaryResearch.SemiprimePathTable
