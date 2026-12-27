import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1
import Mathlib
namespace Q7.Orbit123444
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs




private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 5 z).toNat + (adjacent 6 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 5) +
      (l.filter w.contains).countP (adjacent 6) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 5 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 5, 6, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 5, 6, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 5 (by decide)
  have h2 := bound 6 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit123444
namespace Q7.Orbit123444
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridge (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : Ports p a b c d e len = [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit123444
namespace Cert123444
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert123444
namespace Cert123444
open Q7.Orbit123444
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 5, 6, 56]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

def project (x : Nat) := (x-1)%64
def sheet (x : Nat) := (x-1)/64
def near (x y : Nat) : Bool :=
  if sheet x = sheet y then adjacent (project x) (project y) else project x == project y
def cycleOK (xs : List Nat) := xs ≠ [] ∧ xs.Nodup ∧
    ∀ x ∈ xs, 1 ≤ x ∧ x ≤ 128 ∧ 2 ≤ (xs.filter (near x)).length
instance (xs) : Decidable (cycleOK xs) := by unfold cycleOK; infer_instance

def eligible (x s : Nat) := x ∈ columns true ∧ s<2 ∧ mult x ≠ 1
instance (x s) : Decidable (eligible x s) := by unfold eligible; infer_instance
def satisfied (f : Assignment) (x s : Nat) :=
  if mult x = 0 then present f x else f (slot x s) ≠ true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  forest : ∀ xs, cycleOK xs → (∀ x ∈ xs, f x = true) → False
  unit : ∀ x s, eligible x s → allowance = 0 ∨ 3 ≤ mult x → satisfied f x s
  pair : ∀ x s y t, eligible x s → eligible y t → x ≠ y → satisfied f x s ∨ satisfied f y t

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cycleC (xs : List Nat) (h : cycleOK xs) : Valid f (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply m.forest xs h
  intro x hx
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))
def atom (x s : Nat) := if mult x = 0 then both x else neg (slot x s)
omit m in
theorem atomOk (x s : Nat) (h : satisfied f x s) : Valid f (atom x s) := by
  unfold satisfied at h
  unfold atom
  split
  · rename_i z
    rw [if_pos z] at h
    exact h.elim (fun a => left (posOk a)) (fun a => right (posOk a))
  · rename_i z
    rw [if_neg z] at h
    exact negOk h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem unitC (x s : Nat) (h : eligible x s ∧ (allowance = 0 ∨ 3 ≤ mult x)) :
    Valid f (atom x s) := atomOk _ _ (m.unit x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pairC (x s y t : Nat) (h : eligible x s ∧ eligible y t ∧ x ≠ y) :
    Valid f (atom x s ||| atom y t) := by
  rcases m.pair x s y t h.1 h.2.1 h.2.2 with a|a
  · exact left (atomOk _ _ a)
  · exact right (atomOk _ _ a)
end Model
end Cert123444
namespace Q7.Orbit123444
open Cert123444
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 5 6 56 = [1, 2, 3, 4, 4, 4] := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.forest (h : Physical t p) (xs : List Nat) (ok : cycleOK xs)
    (all : ∀ x ∈ xs, assign p x = true) : False := by
  have slotEq (x : Nat) (hx : x ∈ xs) : slot (project x) (sheet x) = x := by
    have := ok.2.2 x hx
    unfold slot project sheet
    omega
  have seen (x : Nat) (hx : x ∈ xs) : Seen p (project x) (sheet x) := by
    have := ok.2.2 x hx
    apply (cell (by unfold project; omega) (by unfold sheet; omega)).mp
    rw [slotEq x hx]; exact all x hx
  have earlier (n : Nat) : ∀ i : Fin 52, i.val < n → ∀ x ∈ xs,
      col p i = project x → layer p i = sheet x → False := by
    induction n with
    | zero => intros; omega
    | succ n ih =>
      intro i hi x hx ci li
      let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
      have sub : xs.filter (near x) ⊆ [slot (col p r) (layer p r)] := by
        intro y hy
        obtain ⟨mem,edge⟩ := List.mem_filter.mp hy
        obtain ⟨j,cj,lj⟩ := seen y mem
        have close : i.val+1=j.val ∨ j.val+1=i.val := by
          apply (h.ord.2 i j).mp
          unfold near at edge
          rw [← ci,← cj,← li,← lj] at edge
          split at edge
          · rename_i eq
            exact Or.inl ⟨(layer_eq p i j).mp eq,(adj_pack _ _).mp edge⟩
          · rename_i ne
            exact Or.inr ⟨mt (layer_eq p i j).mpr ne,pack_injective (beq_iff_eq.mp edge)⟩
        rcases close with f|f
        · have jr : j = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)];omega)
          subst j
          rw [cj,lj,slotEq y mem]
          exact List.mem_cons_self
        · exact (ih j (by omega) y mem cj lj).elim
      have b := List.Nodup.length_le_of_subset (ok.2.1.sublist List.filter_sublist) sub
      have a := (ok.2.2 x hx).2.2
      simp only [List.length_cons,List.length_nil] at b
      omega
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil xs ok.1
  obtain ⟨i,ci,li⟩ := seen x hx
  exact earlier 52 i i.isLt x hx ci li

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.failure (h : Physical t p) (x s : Nat) (hx : eligible x s)
    (no : ¬satisfied (assign p) x s) : bad (walk t p) x := by
  have bx := List.mem_range.mp (List.mem_filter.mp hx.1).1
  have cond := hx.2.2
  unfold satisfied at no
  by_cases z : mult x = 0
  · rw [if_pos z] at no
    have nw := mt (h.present_iff bx).mpr no
    simp [bad,nw,z]
  · rw [if_neg z] at no
    have yes := Classical.byContradiction no
    have hit : present (assign p) x := by
      have := hx.2.1
      rcases (show s=0 ∨ s=1 by omega) with rfl|rfl
      · exact Or.inl yes
      · exact Or.inr yes
    simp [bad,(h.present_iff bx).mp hit,show 2 ≤ mult x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.forest,?_,?_⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
  · intro x s hx free
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have b := h.failure x s hx no
    have pay := List.countP_pos_iff.mpr ⟨x,hx.1,b⟩
    have one : allowance ≤ 1 := by decide
    have expensive : 3 ≤ mult x := by omega
    have occ : (walk t p).contains x = true := by
      unfold bad at b
      split at b
      · assumption
      simp at b
      omega
    have e : costly (walk t p) x := by rw [costly,occ]; simp [expensive]
    have more := List.countP_pos_iff.mpr ⟨x,hx.1,e⟩
    omega
  · intro x s y u hx hy ne
    by_cases a : satisfied (assign p) x s
    · exact Or.inl a
    right
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have one : allowance ≤ 1 := by decide
    have sub : [x,y] ⊆ (columns true).filter (bad (walk t p)) := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact List.mem_filter.mpr ⟨hx.1,h.failure _ _ hx a⟩
      rw [List.mem_singleton.mp hv]
      exact List.mem_filter.mpr ⟨hy.1,h.failure _ _ hy no⟩
    have m := List.Nodup.length_le_of_subset (by simp [ne]) sub
    rw [List.countP_eq_length_filter] at cap
    simp only [List.length_cons,List.length_nil] at m
    omega
end Q7.Orbit123444

namespace Q7.Orbit123444
open Cert123444
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit123444


open Q7.Orbit123444 Cert123444


namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s2462268 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 25233924152) (lf 548869) (lf 548869)) (node (lf 55528357437477) (lf 139269) (lf 55528357437477) (lf 55528357437477)) (lf 139100906021037) (lf 121510733373595)) (node (node (lf 253959) (lf 3293443) (lf 253959) (lf 253959)) (node (lf 58827831877675) (lf 16912449543) (lf 58827831877675) (lf 58827831877675)) (lf 1613893) (lf 7181475939)) (node (node (lf 1237015) (lf 3244337) (lf 1237015) (lf 1237015)) (node (lf 8781505959783715651750) (lf 119858847760436) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 120410282221763) (lf 13355938164705535475786)) (node (node (lf 10537361557) (lf 3375457) (lf 10537361557) (lf 10537361557)) (node (lf 3825639465) (lf 17046683750) (lf 3825639465) (lf 3825639465)) (lf 132505178595533) (lf 69826572574827))) (node (node (node (lf 1597603) (lf 141304224653533) (lf 1597603) (lf 1597603)) (node (lf 6641602578041397330052) (lf 14630469637) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 8523341871) (lf 68725718605853)) (node (node (lf 1187857) (lf 3162383) (lf 1187857) (lf 1187857)) (node (lf 837765199746654370) (lf 14630469649) (lf 837765199746654370) (lf 837765199746654370)) (lf 117111747322053) (lf 59930162520101)) (node (node (lf 88520954929289) (lf 3440955) (lf 88520954929289) (lf 88520954929289)) (node (lf 16174686381) (lf 131953878499386) (lf 16174686381) (lf 16174686381)) (lf 6241787981) (lf 1071986469458690218)) (node (node (lf 4228112411) (lf 3539303) (lf 4228112411) (lf 4228112411)) (lf 136901614280857) (lf 51132995625029) (lf 110621361578709332567638062))) (node (node (node (lf 1122439) (lf 141304358953199) (lf 1122439) (lf 1122439)) (node (lf 783718705347707014) (lf 17046683653) (lf 783718705347707014) (lf 783718705347707014)) (lf 17248542905) (lf 1135028616763703500)) (node (node (lf 3422773267) (lf 3244315) (lf 3422773267) (lf 3422773267)) (node (lf 11879686315) (lf 17046683665) (lf 11879686315) (lf 11879686315)) (lf 13893165251) (lf 1062977070778040516)) (node (node (lf 32437673615379) (lf 3162439) (lf 32437673615379) (lf 32437673615379)) (node (lf 12550824083) (lf 125358553464916) (lf 12550824083) (lf 12550824083)) (lf 8707854109071898132676) (lf 62129722662989)) (node (node (lf 1318945) (lf 3391859) (lf 1318945) (lf 1318945)) (lf 105016045559987) (lf 16577716375) (lf 1657386792662171696))) (node (node (node (lf 630813) (lf 141304359002353) (lf 630813) (lf 630813)) (node (lf 128104447402149) (lf 14227767303) (lf 128104447402149) (lf 128104447402149)) (lf 1597507) (lf 14967070879)) (node (node (lf 46732801187861) (lf 3211559) (lf 46732801187861) (lf 46732801187861)) (node (lf 3154468903) (lf 98967321215016) (lf 3154468903) (lf 3154468903)) (lf 128106595131529) (lf 128108474212521)) (node (node (lf 981886983952629915) (lf 3195219) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 103915996881045) (lf 835680) (lf 103915996881045) (lf 103915996881045)) (lf 13893198023) (lf 139104127639725)) (node (node (lf 11208532131) (lf 3391869) (lf 11208532131) (lf 11208532131)) (lf 33539064504365) (lf 8120770585) (lf 8892402629997261095088)))) (node (node (node (node (lf 286739) (lf 140754200477928) (lf 286739) (lf 286739)) (node (lf 88255274378863047984037892) (lf 10200743941) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 16980091061) (lf 999920078253801626)) (node (node (lf 647215) (lf 3449251) (lf 647215) (lf 647215)) (node (lf 10994520702001000833058) (lf 10200743953) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 55531042021443) (lf 6913024067)) (node (node (lf 10268893331) (lf 3391797) (lf 10268893331) (lf 10268893331)) (node (lf 62125695672361) (lf 128654940913716) (lf 62125695672361) (lf 62125695672361)) (lf 129206509461699) (lf 13355938164155175485482)) (node (node (lf 12684894365) (lf 3490145) (lf 12684894365) (lf 12684894365)) (node (lf 8120639529) (lf 139653681234026) (lf 8120639529) (lf 8120639529)) (lf 1080978823360118928) (lf 62129856897103))) (node (node (node (lf 172037) (lf 140754468831420) (lf 172037) (lf 172037)) (node (lf 8412526040113757855876) (lf 15301640197) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 12819325087) (lf 68725987057693)) (node (node (lf 663569) (lf 3293455) (lf 663569) (lf 663569)) (node (lf 1417261) (lf 15301640209) (lf 1417261) (lf 1417261)) (lf 7822338331541218279556) (lf 1603336999258325028)) (node (node (lf 101715094446217) (lf 3277117) (lf 101715094446217) (lf 101715094446217)) (node (lf 434227) (lf 116561655005256) (lf 434227) (lf 434227)) (lf 7315628109) (lf 1071985919098699946)) (node (node (lf 6375858207) (lf 3457387) (lf 6375858207) (lf 6375858207)) (lf 136901614182553) (lf 6241820693) (lf 140203907735759))) (node (node (node (lf 1122313) (lf 141304358887615) (lf 1122313) (lf 1122313)) (node (lf 1384489) (lf 1105937) (lf 1384489) (lf 1384489)) (lf 17248526521) (lf 1135028616360984732)) (node (node (lf 10403094675) (lf 3211553) (lf 10403094675) (lf 10403094675)) (node (lf 11879686309) (lf 102264782405656) (lf 11879686309) (lf 11879686309)) (lf 4899528773) (lf 1062977070777794724)) (node (node (lf 10404368998033204142098) (lf 3424585) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 33538661834773) (lf 136353669906516) (lf 33538661834773) (lf 33538661834773)) (lf 6376005711) (lf 68726792429645)) (node (node (lf 10805829785) (lf 3539315) (lf 10805829785) (lf 10805829785)) (lf 103916399648923) (lf 16510599318) (lf 132507192107241))) (node (node (node (lf 1417361) (lf 17249067249) (lf 1417361) (lf 1417361)) (node (lf 101716168319113) (lf 786439) (lf 101716168319113) (lf 101716168319113)) (lf 6644342851) (lf 17114587295)) (node (node (lf 99516071190675) (lf 3424553) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449468967) (lf 119858042454056) (lf 7449468967) (lf 7449468967)) (lf 1044945627757707400) (lf 136904835670185)) (node (node (lf 2214830107) (lf 3375445) (lf 2214830107) (lf 2214830107)) (node (lf 828761849185206420) (lf 16912449632) (lf 828761849185206420) (lf 828761849185206420)) (lf 16040714439) (lf 139104396091597)) (node (node (lf 11476983971) (lf 3506557) (lf 11476983971) (lf 11476983971)) (lf 68723570860061) (lf 52233044189211) (lf 811091)))) (node (node (node (node (lf 1204357) (lf 1153058410315186360) (lf 1204357) (lf 1204357)) (node (lf 125905424130211) (lf 12080021509) (lf 125905424130211) (lf 125905424130211)) (lf 139100905971869) (lf 53332555817045)) (node (node (lf 1695889) (lf 3178761) (lf 1695889) (lf 1695889)) (node (lf 129204361732267) (lf 12080021521) (lf 129204361732267) (lf 129204361732267)) (lf 97926090784102505085681668) (lf 106993846205060452603936802)) (node (node (lf 1253401) (lf 3359031) (lf 1253401) (lf 1253401)) (node (lf 97318524526761) (lf 139650057355316) (lf 97318524526761) (lf 97318524526761)) (lf 1053955576194228418) (lf 130307900334283)) (node (node (lf 14832607389) (lf 3391845) (lf 14832607389) (lf 14832607389)) (node (lf 66524279119897) (lf 138555109113976) (lf 66524279119897) (lf 66524279119897)) (lf 5704933395) (lf 69826438324327))) (node (node (node (lf 1220741) (lf 1153060608667254972) (lf 1220741) (lf 1220741)) (node (lf 3154452519) (lf 15704342533) (lf 3154452519) (lf 3154452519)) (lf 140200551866543) (lf 105181121517887267174711324)) (node (node (lf 1712273) (lf 3195157) (lf 1712273) (lf 1712273)) (node (lf 7315234859) (lf 15704342545) (lf 7315234859) (lf 7315234859)) (lf 8412670172896167501956) (lf 128108474425541)) (node (node (lf 828746454143238280) (lf 3309887) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 483379) (lf 13422608456) (lf 483379) (lf 483379)) (lf 14832738507) (lf 62129722712141)) (node (node (lf 14966595743) (lf 3285391) (lf 14966595743) (lf 14966595743)) (lf 34638710399003) (lf 14765695172) (lf 1144046262788374734))) (node (node (node (lf 6198790635083801870468) (lf 140204310257855) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 31339370061863) (lf 11274616839) (lf 31339370061863) (lf 31339370061863)) (lf 17248493745) (lf 53332690034719)) (node (node (lf 12013756563) (lf 3391779) (lf 12013756563) (lf 12013756563)) (node (lf 15906218149) (lf 10201333784) (lf 15906218149) (lf 15906218149)) (lf 5436416069) (lf 1612345298024710182)) (node (node (lf 120407060603027) (lf 3260747) (lf 120407060603027) (lf 120407060603027)) (node (lf 11363464596172608782356) (lf 125358956118106) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 7449731147) (lf 132507057873125)) (node (node (lf 2617548835) (lf 3424633) (lf 2617548835) (lf 2617548835)) (lf 105015911211163) (lf 8120967253) (lf 141303419347177))) (node (node (node (lf 1679493) (lf 17249018097) (lf 1679493) (lf 1679493)) (node (lf 128104984289417) (lf 835591) (lf 128104984289417) (lf 128104984289417)) (lf 6644392003) (lf 53332690051105)) (node (node (lf 117110136283283) (lf 3195179) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819243183) (lf 128654135607336) (lf 12819243183) (lf 12819243183)) (lf 58829979623499) (lf 1117020815994978472)) (node (node (lf 2214830101) (lf 3359067) (lf 2214830101) (lf 2214830101)) (node (lf 3825524759) (lf 131956697071716) (lf 3825524759) (lf 3825524759)) (lf 62127843434569) (lf 9298240007368016167116)) (node (node (lf 15235113123) (lf 3408255) (lf 15235113123) (lf 15235113123)) (lf 11658900734477227884572) (lf 50033349713947) (lf 2023651)))) (node (node (node (node (lf 1335431) (lf 208915598770236) (lf 1335431) (lf 1335431)) (node (lf 99517413531813) (lf 13422362629) (lf 99517413531813) (lf 99517413531813)) (lf 4228341791) (lf 51133398294605)) (node (node (lf 1433759) (lf 3244301) (lf 1433759) (lf 1433759)) (node (lf 102816082649251) (lf 13422362641) (lf 102816082649251) (lf 102816082649251)) (lf 125907571876035) (lf 15772442819)) (node (node (lf 3825410069) (lf 3522871) (lf 3825410069) (lf 3825410069)) (node (lf 132503030849705) (lf 12483035194) (lf 132503030849705) (lf 132503030849705)) (lf 5167996997) (lf 131407411962027)) (node (node (lf 2214846487) (lf 3359079) (lf 2214846487) (lf 2214846487)) (lf 12416622745) (lf 1744981) (lf 69826438324271))) (node (node (node (lf 73735) (lf 210015244632126) (lf 73735) (lf 73735)) (node (lf 6912532515) (lf 16643981317) (lf 6912532515) (lf 6912532515)) (lf 12819341489) (lf 139103053766861)) (node (node (lf 3422724115) (lf 3227927) (lf 3422724115) (lf 3422724115)) (node (lf 4094009381) (lf 16643981329) (lf 4094009381) (lf 4094009381)) (lf 12027628456416746422278) (lf 130307766132933)) (node (node (lf 32437673631771) (lf 3195205) (lf 32437673631771) (lf 32437673631771)) (node (lf 12550840499) (lf 138551887888456) (lf 12550840499) (lf 12550840499)) (lf 15906513101) (lf 59930565189677)) (node (node (lf 12819095703) (lf 3441009) (lf 12819095703) (lf 12819095703)) (lf 11584834534455804051482) (lf 120960574849172) (lf 1144045712696787118))) (node (node (node (lf 368657) (lf 1153061708849987774) (lf 368657) (lf 368657)) (node (lf 10920724715757726105608) (lf 12482723847) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 1153025970829459616) (lf 69825364451359)) (node (node (lf 29139004465171) (lf 3178789) (lf 29139004465171) (lf 29139004465171)) (node (lf 3288719403) (lf 131951596797976) (lf 3288719403) (lf 3288719403)) (lf 110514274869385) (lf 132506789388489)) (node (node (lf 120409073901723) (lf 3178833) (lf 120409073901723) (lf 120409073901723)) (node (lf 101716973740197) (lf 136354072559706) (lf 101716973740197) (lf 101716973740197)) (lf 14027448523) (lf 139104127639781)) (node (node (lf 2886000675) (lf 3539321) (lf 2886000675) (lf 2886000675)) (lf 855787295844155546) (lf 8120868889) (lf 141303419314385))) (node (node (node (lf 918828892453732484) (lf 3195139) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8560118005452542083208) (lf 16107044871) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 13624729795) (lf 6510321697)) (node (node (lf 117110136348821) (lf 3326251) (lf 117110136348821) (lf 117110136348821)) (node (lf 16040452267) (lf 139649252048936) (lf 16040452267) (lf 16040452267)) (lf 12175328513094859710530) (lf 59930565173323)) (node (node (lf 6241361941) (lf 3277149) (lf 6241361941) (lf 6241361941)) (node (lf 1396146674166186006) (lf 15704342630) (lf 1396146674166186006) (lf 1396146674166186006)) (lf 62128917192777) (lf 9298226494919463764140)) (node (node (lf 29139809902627) (lf 3539327) (lf 29139809902627) (lf 29139809902627)) (lf 16980091067) (lf 12765561280206010400794) (lf 17114800375))))) (node (node (node (node (node (lf 155655) (lf 141303956300009) (lf 155655) (lf 155655)) (node (lf 55528894308389) (lf 1187845) (lf 55528894308389) (lf 55528894308389)) (lf 139100906021021) (lf 122610245001371)) (node (node (lf 385031) (lf 3326211) (lf 385031) (lf 385031)) (node (lf 58827026554915) (lf 16912539772) (lf 58827026554915) (lf 58827026554915)) (lf 42336097181763) (lf 6778806339)) (node (node (lf 1677910035) (lf 3309873) (lf 1677910035) (lf 1677910035)) (node (lf 1450033) (lf 12080382004) (lf 1450033) (lf 1450033)) (lf 129206375243971) (lf 13355938164705535475754)) (node (node (lf 12684861595) (lf 3408225) (lf 12684861595) (lf 12684861595)) (node (lf 3825639449) (lf 131957099724906) (lf 3825639449) (lf 3825639449)) (lf 132505178595529) (lf 62129856929871))) (node (node (node (lf 873787397950718084) (lf 141304224522429) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8412490009117514285188) (lf 14630821978) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 8523341855) (lf 68725987057749)) (node (node (lf 139273) (lf 3211535) (lf 139273) (lf 139273)) (node (lf 1053937981860438178) (lf 14630920282) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 125907840344261) (lf 55531981545509)) (node (node (lf 101715631349911) (lf 3522875) (lf 101715631349911) (lf 101715631349911)) (node (lf 16174686377) (lf 136351925076026) (lf 16174686377) (lf 16174686377)) (lf 7315529805) (lf 8781713157805590528170)) (node (node (lf 6375596059) (lf 3359083) (lf 6375596059) (lf 6375596059)) (lf 12416524441) (lf 51132995624981) (lf 140203907735787))) (node (node (node (lf 1237127) (lf 141304358953183) (lf 1237127) (lf 1237127)) (node (lf 92370185240710) (lf 17046741118) (lf 92370185240710) (lf 92370185240710)) (lf 17248542897) (lf 995415378645057692)) (node (node (lf 5570256915) (lf 3277083) (lf 5570256915) (lf 5570256915)) (node (lf 11611234469) (lf 17046839422) (lf 11611234469) (lf 11611234469)) (lf 927851487757353094) (lf 1062977070778040484)) (node (node (lf 50031738740763) (lf 3211591) (lf 50031738740763) (lf 50031738740763)) (node (lf 837768498751226002) (lf 14227914836) (lf 837768498751226002) (lf 837768498751226002)) (lf 1695823) (lf 62129722662957)) (node (node (lf 53328528793629) (lf 3424627) (lf 53328528793629) (lf 53328528793629)) (lf 105016045559979) (lf 16577519767) (lf 13577312605488510795824))) (node (node (node (lf 630829) (lf 17249067261) (lf 630829) (lf 630829)) (node (lf 128105521160359) (lf 14228185172) (lf 128105521160359) (lf 128105521160359)) (lf 4765294659) (lf 140202699612367)) (node (node (lf 83417800140907063963435012) (lf 3227943) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4228243499) (lf 102265856147496) (lf 4228243499) (lf 4228243499)) (lf 1044949476249747652) (lf 136905372803273)) (node (node (lf 981886983818403986) (lf 3227987) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 6936804533563976614036) (lf 15704342624) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 14966972619) (lf 139104396091621)) (node (node (lf 11476967587) (lf 3416479) (lf 11476967587) (lf 11476967587)) (lf 33539064504349) (lf 1549304248150851608) (lf 9445818464107209818288)))) (node (node (node (node (lf 548883) (lf 1153058410315186360) (lf 548883) (lf 548883)) (node (lf 88255274414894044026257412) (lf 10201636888) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 16980091053) (lf 120960977551514)) (node (node (lf 9961593105864873607174) (lf 3482023) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 10994736874783114616866) (lf 10201735192) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 55530505183301) (lf 6913024035)) (node (node (lf 10671562903) (lf 3424565) (lf 10671562903) (lf 10671562903)) (node (lf 11215841098488869093392) (lf 131953475846196) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 129207314800843) (lf 131407546245347)) (node (node (lf 14832378013) (lf 3514795) (lf 14832378013) (lf 14832378013)) (node (lf 8120639513) (lf 136355548954736) (lf 8120639513) (lf 8120639513)) (lf 1080978823225868432) (lf 62129856897071))) (node (node (node (lf 303109) (lf 140754468700348) (lf 303109) (lf 303109)) (node (lf 1368103) (lf 15301910628) (lf 1368103) (lf 1368103)) (lf 17114325179) (lf 68725718556749)) (node (node (lf 1187977) (lf 3326223) (lf 1187977) (lf 1187977)) (node (lf 3288703019) (lf 15302008932) (lf 3288703019) (lf 3288703019)) (lf 8412634141899923931268) (lf 13134568224772871192612)) (node (node (lf 6789122479188201341064) (lf 3309885) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3959857203) (lf 119860189937736) (lf 3959857203) (lf 3959857203)) (lf 100344827939109294114947140) (lf 1941613)) (node (node (lf 10805829787) (lf 3309933) (lf 10805829787) (lf 10805829787)) (lf 1116994424494424216) (lf 5704818709) (lf 140203907735727))) (node (node (node (lf 40134926082057) (lf 141304358756543) (lf 40134926082057) (lf 40134926082057)) (node (lf 26940786663461) (lf 1187975) (lf 26940786663461) (lf 26940786663461)) (lf 12685025441) (lf 1826911)) (node (node (lf 12013707411) (lf 3244321) (lf 12013707411) (lf 12013707411)) (node (lf 12685025453) (lf 109961363914776) (lf 12685025453) (lf 12685025453)) (lf 5436416071) (lf 56631493189671)) (node (node (lf 102815008792731) (lf 3162443) (lf 102815008792731) (lf 102815008792731)) (node (lf 33538930286629) (lf 138552693194836) (lf 33538930286629) (lf 33538930286629)) (lf 7449747535) (lf 68726792429613)) (node (node (lf 10805813401) (lf 3252619) (lf 10805813401) (lf 10805813401)) (lf 103916399583387) (lf 16510402710) (lf 141303419363561))) (node (node (node (lf 1679505) (lf 141304224751857) (lf 1679505) (lf 1679505)) (node (lf 128105521160357) (lf 1106016) (lf 128105521160357) (lf 128105521160357)) (lf 5033746499) (lf 1144036915530023070)) (node (node (lf 117108257235091) (lf 3457321) (lf 117108257235091) (lf 117108257235091)) (node (lf 7449600047) (lf 11275075624) (lf 7449600047) (lf 7449600047)) (lf 1044949476249747592) (lf 1117024664621449416)) (node (node (lf 1946378261) (lf 3391829) (lf 1946378261) (lf 1946378261)) (node (lf 846776247694688404) (lf 17046683744) (lf 846776247694688404) (lf 846776247694688404)) (lf 16040845519) (lf 139104396091565)) (node (node (lf 12013854883) (lf 3539325) (lf 12013854883) (lf 12013854883)) (lf 68723570810925) (lf 51133398278219) (lf 811059)))) (node (node (node (node (lf 1335429) (lf 140754200363192) (lf 1335429) (lf 1335429)) (node (lf 99517413499043) (lf 12080685108) (lf 99517413499043) (lf 99517413499043)) (lf 9298010295745849426076) (lf 53332555817037)) (node (node (lf 1302663) (lf 3227913) (lf 1302663) (lf 1302663)) (node (lf 102815948431523) (lf 12080783412) (lf 102815948431523) (lf 102815948431523)) (lf 97926681079912863791333380) (lf 15772459235)) (node (node (lf 13745439023113) (lf 3408183) (lf 13745439023113) (lf 13745439023113)) (node (lf 11879702701) (lf 109963645616186) (lf 11879702701) (lf 11879702701)) (lf 1053962173398221003) (lf 130307900334251)) (node (node (lf 8117414157133615939732) (lf 3424613) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 66524279021593) (lf 139654620758136) (lf 66524279021593) (lf 66524279021593)) (lf 6107586627) (lf 61030076833871))) (node (node (node (lf 1351813) (lf 2089087) (lf 1351813) (lf 1351813)) (node (lf 56628003282983) (lf 15704563818) (lf 56628003282983) (lf 56628003282983)) (lf 140200551866527) (lf 121510733455565)) (node (node (lf 1204243) (lf 3227925) (lf 1204243) (lf 1204243)) (node (lf 3288703013) (lf 15704662122) (lf 3288703013) (lf 3288703013)) (lf 1630279) (lf 128108474425509)) (node (node (lf 828750302635278472) (lf 3350935) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 417811) (lf 128656283091016) (lf 417811) (lf 417811)) (lf 15906480331) (lf 62129722712109)) (node (node (lf 10671579287) (lf 3309935) (lf 10671579287) (lf 10671579287)) (lf 33539064487963) (lf 120960574849172) (lf 1144046262788374702))) (node (node (node (lf 7379382255801213173892) (lf 140203773386943) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 31339370061861) (lf 11275395112) (lf 31339370061861) (lf 31339370061861)) (lf 17248428193) (lf 69825498701903)) (node (node (lf 801725406134829203) (lf 3424547) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 15906349229) (lf 125354526933016) (lf 15906349229) (lf 15906349229)) (lf 44535120437257) (lf 1612349146650951718)) (node (node (lf 120409073885339) (lf 3293515) (lf 120409073885339) (lf 120409073885339)) (node (lf 11363446580124630417428) (lf 14630568026) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 6375989319) (lf 139104396091627)) (node (node (lf 2885984291) (lf 3449251) (lf 2885984291) (lf 2885984291)) (lf 102816351084699) (lf 6510256153) (lf 132507057856689))) (node (node (node (lf 1417373) (lf 1157564759124410608) (lf 1417373) (lf 1417373)) (node (lf 6789194545579406164104) (lf 1106022) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 13356277955) (lf 6510338129)) (node (node (lf 99516339658901) (lf 3244331) (lf 99516339658901) (lf 99516339658901)) (node (lf 16040468655) (lf 131952670539816) (lf 16040468655) (lf 16040468655)) (lf 58829979639883) (lf 1117024664621220008)) (node (node (lf 4093911069) (lf 3391835) (lf 4093911069) (lf 4093911069)) (node (lf 4228276263) (lf 136354743648356) (lf 4228276263) (lf 4228276263)) (lf 62128917192783) (lf 9298240007368016167084)) (node (node (lf 8338730055520019054755) (lf 3441023) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 12685107381) (lf 12765570287955625001034) (lf 2023603)))) (node (node (node (node (lf 1597575) (lf 208915598639164) (lf 1597575) (lf 1597575)) (node (lf 125905692598437) (lf 13422862408) (lf 125905692598437) (lf 125905692598437)) (lf 8523341883) (lf 68725718605909)) (node (node (lf 1695903) (lf 3260685) (lf 1695903) (lf 1695903)) (node (lf 129204361715875) (lf 13422960712) (lf 129204361715875) (lf 129204361715875)) (lf 117111747289283) (lf 15772442787)) (node (node (lf 88520954929301) (lf 3211577) (lf 88520954929301) (lf 88520954929301)) (node (lf 16174686383) (lf 125356808634426) (lf 16174686383) (lf 16174686383)) (lf 6241755211) (lf 131407411765419)) (node (node (lf 4228128799) (lf 3408231) (lf 4228128799) (lf 4228128799)) (lf 16711622837) (lf 6241820755) (lf 69826438291535))) (node (node (node (lf 188423) (lf 210015244501054) (lf 188423) (lf 188423)) (node (lf 6912598055) (lf 16644087928) (lf 6912598055) (lf 6912598055)) (lf 12819341473) (lf 139103053766813)) (node (node (lf 5570207763) (lf 3277079) (lf 5570207763) (lf 5570207763)) (node (lf 7315234853) (lf 16644186232) (lf 7315234853) (lf 7315234853)) (lf 113812943986883) (lf 130307766132901)) (node (node (lf 50029859676187) (lf 3227973) (lf 50029859676187) (lf 50029859676187)) (node (lf 12148170915) (lf 139651399532616) (lf 12148170915) (lf 12148170915)) (lf 14832738501) (lf 68726792478797)) (node (node (lf 14966579351) (lf 3457393) (lf 14966579351) (lf 14966579351)) (lf 11584834534455803985946) (lf 120960574849172) (lf 1974385))) (node (node (node (lf 630801) (lf 1153061708313116862) (lf 630801) (lf 630801)) (node (lf 10920724719606218145800) (lf 12483354682) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 1153025970829394080) (lf 12913153249393756454942)) (node (node (lf 46732801122323) (lf 3195173) (lf 46732801122323) (lf 46732801122323)) (node (lf 3288719399) (lf 136349643374616) (lf 3288719399) (lf 3288719399)) (lf 128107132035271) (lf 132506789388457)) (node (node (lf 120409073868947) (lf 3211601) (lf 120409073868947) (lf 120409073868947)) (node (lf 103915996995749) (lf 138553095848026) (lf 103915996995749) (lf 103915996995749)) (lf 14027448519) (lf 130307900350669)) (node (node (lf 3422871587) (lf 3187075) (lf 3422871587) (lf 3422871587)) (lf 846779546229620890) (lf 8120967241) (lf 141303419314353))) (node (node (node (lf 253969) (lf 3219847) (lf 253969) (lf 253969)) (node (lf 8560118009301034123400) (lf 16107233392) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 15235342531) (lf 12986944728738600452128)) (node (node (lf 6641530511650192507012) (lf 3522861) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12819226791) (lf 102266661453876) (lf 12819226791) (lf 12819226791)) (lf 113813212455107) (lf 59930565173291)) (node (node (lf 6241624093) (lf 3342685) (lf 6241624093) (lf 6241624093)) (node (lf 1396149973103722518) (lf 16107044966) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 101553310987325458780586000) (lf 9298240007367613317292)) (node (node (lf 55528088969251) (lf 1105925) (lf 55528088969251) (lf 55528088969251)) (lf 103916399665325) (lf 12765570287405265141786) (lf 2040055))))) (node (node (node (node (node (lf 286727) (lf 136905775456441) (lf 286727) (lf 286727)) (node (lf 55528894341157) (lf 1089553) (lf 55528894341157) (lf 55528894341157)) (lf 12685058221) (lf 122060556427466)) (node (node (lf 385055) (lf 3350935) (lf 385055) (lf 385055)) (node (lf 58827831894059) (lf 17046683655) (lf 58827831894059) (lf 58827831894059)) (lf 55530236715075) (lf 6778806307)) (node (node (lf 2080579607) (lf 3326257) (lf 2080579607) (lf 2080579607)) (node (lf 26941189365801) (lf 125356405981236) (lf 26941189365801) (lf 26941189365801)) (lf 129207314784459) (lf 13355938164705535279146)) (node (node (lf 14832345243) (lf 3440993) (lf 14832345243) (lf 14832345243)) (node (lf 8120639541) (lf 136355146301546) (lf 8120639541) (lf 8120639541)) (lf 132505178579145) (lf 62129856929839))) (node (node (node (lf 1089541) (lf 139104127525053) (lf 1089541) (lf 1089541)) (node (lf 8412526037914533249156) (lf 786437) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 11732696719070832476190) (lf 53332555767837)) (node (node (lf 270353) (lf 3244303) (lf 270353) (lf 270353)) (node (lf 1053944578930204834) (lf 786449) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 125908377215173) (lf 1603340847750594628)) (node (node (lf 88520954912905) (lf 3178813) (lf 88520954912905) (lf 88520954912905)) (node (lf 8855234388183685070992) (lf 138550948364346) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 6241755205) (lf 1071986469458493610)) (node (node (lf 4228112407) (lf 3391851) (lf 4228112407) (lf 4228112407)) (lf 16711622825) (lf 46734814781461) (lf 132507192090831))) (node (node (node (lf 1368199) (lf 141304358953151) (lf 1368199) (lf 1368199)) (node (lf 95668787273862) (lf 139271) (lf 95668787273862) (lf 95668787273862)) (lf 17248542881) (lf 1135028616763703452)) (node (node (lf 82814444134824463330082835) (lf 3375389) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12684992683) (lf 92369177608216) (lf 12684992683) (lf 12684992683)) (lf 1646665) (lf 1044961022799544484)) (node (node (lf 50031738707987) (lf 3227975) (lf 50031738707987) (lf 50031738707987)) (node (lf 1482805) (lf 128657088397396) (lf 1482805) (lf 1482805)) (lf 5436465227) (lf 68727060930637)) (node (node (lf 53328528777241) (lf 3473779) (lf 53328528777241) (lf 53328528777241)) (lf 105016045559963) (lf 16510599366) (lf 1657386792661942320))) (node (node (node (lf 9887797121271134814212) (lf 141304358969585) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 97318121808009) (lf 14630469639) (lf 97318121808009) (lf 97318121808009)) (lf 5033730115) (lf 140202699612319)) (node (node (lf 83418980732527781374738436) (lf 3375401) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7449468971) (lf 109962437656616) (lf 7449468971) (lf 7449468971)) (lf 936859236700815496) (lf 136905372803241)) (node (node (lf 981886983952621714) (lf 3277139) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 846777897163571364) (lf 16107044960) (lf 846777897163571364) (lf 846777897163571364)) (lf 16040714443) (lf 132507057823949)) (node (node (lf 12013838499) (lf 3441021) (lf 12013838499) (lf 12013838499)) (lf 68723570860085) (lf 1794139) (lf 9445818464106941382832)))) (node (node (node (node (lf 548899) (lf 140754200477880) (lf 548899) (lf 548899)) (node (lf 95119098552483) (lf 11274616837) (lf 95119098552483) (lf 95119098552483)) (lf 16980091037) (lf 122060489179290)) (node (node (lf 1302673) (lf 3547567) (lf 1302673) (lf 1302673)) (node (lf 10994736881380318609451) (lf 11274616849) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 55531042054213) (lf 7181459523)) (node (node (lf 10671546515) (lf 3473717) (lf 10671546515) (lf 10671546515)) (node (lf 11216124826914795126800) (lf 136351522422836) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 129207314768067) (lf 131407546245323)) (node (node (lf 12684861589) (lf 3195235) (lf 12684861589) (lf 12684861589)) (node (lf 31339638497305) (lf 138554572243056) (lf 31339638497305) (lf 31339638497305)) (lf 6107603027) (lf 69826572574799))) (node (node (node (lf 565253) (lf 1153060608667254972) (lf 565253) (lf 565253)) (node (lf 2751782947) (lf 835589) (lf 2751782947) (lf 2751782947)) (lf 17114325167) (lf 68725718556701)) (node (node (lf 1319057) (lf 3522835) (lf 1319057) (lf 1319057)) (node (lf 3020251173) (lf 835601) (lf 3020251173) (lf 3020251173)) (lf 8412670170696942895236) (lf 1603340847750348836)) (node (node (lf 720660063086346376) (lf 3162431) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 3557187619) (lf 13422559304) (lf 3557187619) (lf 3557187619)) (lf 14027432139) (lf 62129722712165)) (node (node (lf 10805829783) (lf 3342701) (lf 10805829783) (lf 10805829783)) (lf 1531963) (lf 12544200348022960848916) (lf 140203773485263))) (node (node (node (lf 79791760533807327459983364) (lf 140204310388959) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 31338833174565) (lf 10200743943) (lf 31338833174565) (lf 31338833174565)) (lf 17248526513) (lf 53332690034767)) (node (node (lf 10403111059) (lf 3277089) (lf 10403111059) (lf 10403111059)) (node (lf 15906250925) (lf 116558433779736) (lf 15906250925) (lf 15906250925)) (lf 44535120453641) (lf 1612349146651181126)) (node (node (lf 120407194837147) (lf 3195211) (lf 120407194837147) (lf 120407194837147)) (node (lf 33538930286613) (lf 139652204838996) (lf 33538930286613) (lf 33538930286613)) (lf 5302214727) (lf 110016382146554406048989228)) (node (node (lf 725166411895472272) (lf 3375481) (lf 725166411895472272) (lf 725166411895472272)) (lf 105015911276715) (lf 135254830006422) (lf 132507192074417))) (node (node (node (lf 1286277) (lf 17249050873) (lf 1286277) (lf 1286277)) (node (lf 128104447385737) (lf 15301640199) (lf 128104447385737) (lf 128104447385737)) (lf 5570617411) (lf 6510338141)) (node (node (lf 99516339626131) (lf 3522857) (lf 99516339626131) (lf 99516339626131)) (node (lf 11879702699) (lf 125355600674856) (lf 11879702699) (lf 11879702699)) (lf 1044949476249731208) (lf 1117024664621449384)) (node (node (lf 4093878299) (lf 3424597) (lf 4093878299) (lf 4093878299)) (node (lf 846777897163456660) (lf 15301656676) (lf 846777897163456660) (lf 846777897163456660)) (lf 8781650092566125297862) (lf 139104127590605)) (node (node (lf 15235080355) (lf 3359103) (lf 15235080355) (lf 15235080355)) (lf 68723570810909) (lf 51133398278171) (lf 679987)))) (node (node (node (node (lf 1597573) (lf 2072701) (lf 1597573) (lf 1597573)) (node (lf 125905692565667) (lf 12482723845) (lf 125905692565667) (lf 125905692565667)) (lf 1564735) (lf 68725987057755)) (node (node (lf 1433735) (lf 3178765) (lf 1433735) (lf 1433735)) (node (lf 129204227498147) (lf 12482723857) (lf 129204227498147) (lf 129204227498147)) (lf 112713432342723) (lf 15369789635)) (node (node (lf 1677910025) (lf 3424567) (lf 1677910025) (lf 1677910025)) (node (lf 132503030849709) (lf 116560715481146) (lf 132503030849709) (lf 132503030849709)) (lf 1679437) (lf 130307900137643)) (node (node (lf 1302559) (lf 3457381) (lf 1302559) (lf 1302559)) (node (lf 11511308765289616048152) (lf 139654889193596) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 6107586579) (lf 61030076833839))) (node (node (node (lf 1613957) (lf 69826438225983) (lf 1613957) (lf 1613957)) (node (lf 6912548903) (lf 16107044869) (lf 6912548903) (lf 6912548903)) (lf 1144019321196232862) (lf 139103053766869)) (node (node (lf 1543675923) (lf 3277077) (lf 1543675923) (lf 1543675923)) (node (lf 4094042157) (lf 16107044881) (lf 4094042157) (lf 4094042157)) (lf 56629748359235) (lf 130307497681093)) (node (node (lf 828750302635262088) (lf 3547567) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 3959840803) (lf 131954818023496) (lf 3959840803) (lf 3959840803)) (lf 14027432133) (lf 68726792478821)) (node (node (lf 12819095707) (lf 3375473) (lf 12819095707) (lf 12819095707)) (lf 34638576115755) (lf 14765695124) (lf 1080995317913600174))) (node (node (node (lf 7379454313395251101828) (lf 1153061708850118878) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 10920724719606218145828) (lf 12080021511) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 855787295642878112) (lf 69825498701855)) (node (node (lf 1220629) (lf 3457315) (lf 1220629) (lf 1220629)) (node (lf 8707709976289488486564) (lf 10201382936) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 12101424440460528091144) (lf 13208364209366475784230)) (node (node (lf 102815008776339) (lf 3342667) (lf 102815008776339) (lf 102815008776339)) (node (lf 11363464594523139899412) (lf 128657491050586) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 7449731143) (lf 132507057873101)) (node (node (lf 3422855203) (lf 3473785) (lf 3422855203) (lf 3422855203)) (lf 855787295844221098) (lf 8120868937) (lf 141303419347153))) (node (node (node (lf 1679517) (lf 3162371) (lf 1679517) (lf 1679517)) (node (lf 8560118009301034123428) (lf 15704342535) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 13624713411) (lf 6510338081)) (node (node (lf 117108525703317) (lf 3260715) (lf 117108525703317) (lf 117108525703317)) (node (lf 11745452199) (lf 136350717116456) (lf 11745452199) (lf 11745452199)) (lf 58829979607107) (lf 1925227)) (node (node (lf 6241394717) (lf 3440987) (lf 6241394717) (lf 6241394717)) (node (lf 1396149973103820838) (lf 138553766936676) (lf 1396149973103820838) (lf 1396149973103820838)) (lf 62127843418185) (lf 8855504637150434525356)) (node (node (lf 1351717) (lf 3473791) (lf 1351717) (lf 1351717)) (lf 12685107373) (lf 12765570287955625000986) (lf 1859763)))) (node (node (node (node (lf 1335443) (lf 1711436585126035516) (lf 1335443) (lf 1335443)) (node (lf 125906229469349) (lf 14227767301) (lf 125906229469349) (lf 125906229469349)) (lf 69823216705583) (lf 51133398294557)) (node (node (lf 1695919) (lf 3293453) (lf 1695919) (lf 1695919)) (node (lf 129205167055019) (lf 14227767313) (lf 129205167055019) (lf 129205167055019)) (lf 125907840311491) (lf 1053967672365564066)) (node (node (lf 84122774184073) (lf 3359035) (lf 84122774184073) (lf 84122774184073)) (node (lf 11879686313) (lf 12483084346) (lf 11879686313) (lf 11879686313)) (lf 7315497035) (lf 129207851638955)) (node (node (lf 6375612447) (lf 3424615) (lf 6375612447) (lf 6375612447)) (lf 101716973658265) (lf 5704933445) (lf 69826438291503))) (node (node (node (lf 319495) (lf 1720444884026638398) (lf 319495) (lf 319495)) (node (lf 88859811084653856798556166) (lf 16912449541) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 17248542909) (lf 139103053717709)) (node (node (lf 1812127763) (lf 3162395) (lf 1812127763) (lf 1812127763)) (node (lf 7315365933) (lf 16912449553) (lf 7315365933) (lf 7315365933)) (lf 13490512067) (lf 128108474179749)) (node (node (lf 50029725442067) (lf 3293509) (lf 50029725442067) (lf 50029725442067)) (node (lf 12148170899) (lf 119860995244116) (lf 12148170899) (lf 12148170899)) (lf 15906480325) (lf 68726792478765)) (node (node (lf 14966841503) (lf 3482023) (lf 14966841503) (lf 14966841503)) (lf 11584825526706189451290) (lf 16577716423) (lf 62129856946225))) (node (node (node (lf 368645) (lf 1148553160883421374) (lf 368645) (lf 368645)) (node (lf 10920724719606218129416) (lf 13422362631) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 1153025970560958624) (lf 14967070927)) (node (node (lf 29139004497941) (lf 3227941) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228259887) (lf 138548666662936) (lf 4228259887) (lf 4228259887)) (lf 128106595147913) (lf 136904835899593)) (node (node (lf 837756402579759250) (lf 3342673) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 99517816152213) (lf 139652607492186) (lf 99517816152213) (lf 99517816152213)) (lf 14966989007) (lf 130307900350637)) (node (node (lf 6644129827) (lf 3219847) (lf 6644129827) (lf 6644129827)) (lf 855786745484361882) (lf 6510157849) (lf 9445818464107210014928))) (node (node (node (lf 385041) (lf 3227907) (lf 385041) (lf 385041)) (node (lf 8560118009301034107016) (lf 16643981319) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 15235375299) (lf 1859683)) (node (node (lf 7822122132367603810436) (lf 3178801) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16040452263) (lf 109963242962996) (lf 16040452263) (lf 16040452263)) (lf 120410416455883) (lf 59930564976683)) (node (node (lf 85837127663781805736280084) (lf 3318163) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1396149972701069334) (lf 16643981414) (lf 1396149972701069334) (lf 1396149972701069334)) (lf 101553901283135817486237712) (lf 1957999)) (node (node (lf 55528894275619) (lf 1089543) (lf 55528894275619) (lf 55528894275619)) (lf 103916399665309) (lf 122610379350219) (lf 2089207))))) (node (node (node (node (node (lf 548871) (lf 141303956185273) (lf 548871) (lf 548871)) (node (lf 88253503491431971867082756) (lf 1187973) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 12685058205) (lf 122060556427418)) (node (node (lf 647199) (lf 3416479) (lf 647199) (lf 647199)) (node (lf 58827831861283) (lf 17046757502) (lf 58827831861283) (lf 58827831861283)) (lf 55530505150531) (lf 7181492323)) (node (node (lf 10256524826167014998022) (lf 3375413) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 62125695688745) (lf 12080431156) (lf 62125695688745) (lf 62125695688745)) (lf 120410416439491) (lf 13355929156955920744490)) (node (node (lf 10805813397) (lf 3473761) (lf 10805813397) (lf 10805813397)) (node (lf 3825541145) (lf 138554169589866) (lf 3825541145) (lf 3825541145)) (lf 941365585509941392) (lf 69826572574823))) (node (node (node (lf 73733) (lf 140754468831452) (lf 73733) (lf 73733)) (node (lf 8412526040113556504708) (lf 1089632) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 12819325103) (lf 68725987057741)) (node (node (lf 401425) (lf 3260687) (lf 401425) (lf 401425)) (node (lf 1053944579064422562) (lf 1187936) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 125908377247941) (lf 1603340847750594596)) (node (node (lf 101715631349909) (lf 3244349) (lf 101715631349909) (lf 101715631349909)) (node (lf 1466419) (lf 139650460008506) (lf 1466419) (lf 1466419)) (lf 7315497029) (lf 1062978719843958954)) (node (node (lf 6375596055) (lf 3441003) (lf 6375596055) (lf 6375596055)) (lf 16711622809) (lf 6241820741) (lf 132507192090799))) (node (node (node (lf 1630343) (lf 141304358887647) (lf 1630343) (lf 1630343)) (node (lf 95668720124038) (lf 1187847) (lf 95668720124038) (lf 95668720124038)) (lf 12685090993) (lf 1135028616763637916)) (node (node (lf 10134659219) (lf 3178785) (lf 10134659219) (lf 10134659219)) (node (lf 15906218155) (lf 98966247473176) (lf 15906218155) (lf 15906218155)) (lf 44535120453701) (lf 1062975421309026468)) (node (node (lf 10404224882845128286226) (lf 3342663) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 33538661834789) (lf 131955623329876) (lf 33538661834789) (lf 33538661834789)) (lf 5436465223) (lf 68727060930605)) (node (node (lf 10625473221738958618640) (lf 3506547) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 103916399648939) (lf 14899789974) (lf 1657386792527724592))) (node (node (node (lf 1286289) (lf 17249067257) (lf 1286289) (lf 1286289)) (node (lf 128104984289445) (lf 14630838362) (lf 128104984289445) (lf 128104984289445)) (lf 5570601027) (lf 17114587343)) (node (node (lf 86321931657363) (lf 3408169) (lf 86321931657363) (lf 86321931657363)) (node (lf 4228243495) (lf 116559507521576) (lf 4228243495) (lf 4228243495)) (lf 8560226109437932765320) (lf 132506789159081)) (node (node (lf 1286173) (lf 3342675) (lf 1286173) (lf 1286173)) (node (lf 846777897163571348) (lf 16643981408) (lf 846777897163571348) (lf 846777897163571348)) (lf 14966972615) (lf 132507057823917)) (node (node (lf 15235063971) (lf 3473789) (lf 15235063971) (lf 15235063971)) (lf 68723570860077) (lf 52233044189259) (lf 9445818463007429755056)))) (node (node (node (node (lf 9518817198302440767492) (lf 136905708339384) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 99517145063587) (lf 11275378728) (lf 99517145063587) (lf 99517145063587)) (lf 139100905971885) (lf 1810525)) (node (node (lf 1433745) (lf 3383707) (lf 1433745) (lf 1433745)) (node (lf 102816082665643) (lf 11275477032) (lf 102816082665643) (lf 102816082665643)) (lf 55531042086981) (lf 7181459491)) (node (node (lf 711652314142883974) (lf 3522869) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 11216124826914660876304) (lf 138550545711156) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 981897982156300482) (lf 131407546245291)) (node (node (lf 14832345237) (lf 3375461) (lf 14832345237) (lf 14832345237)) (node (lf 66524279119913) (lf 139654083887216) (lf 66524279119913) (lf 66524279119913)) (lf 5704933443) (lf 69826572574767))) (node (node (node (lf 1122437) (lf 139104060407996) (lf 1122437) (lf 1122437)) (node (lf 56627600613411) (lf 1089638) (lf 56627600613411) (lf 56627600613411)) (lf 17114325151) (lf 105180088500219139439820828)) (node (node (lf 1450129) (lf 3178773) (lf 1450129) (lf 1450129)) (node (lf 4094009387) (lf 1187942) (lf 4094009387) (lf 4094009387)) (lf 8412670172895966150788) (lf 130307766132963)) (node (node (lf 828750302635278484) (lf 3277119) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 3557187603) (lf 125357748158536) (lf 3557187603) (lf 3557187603)) (lf 13758980293) (lf 68727060930667)) (node (node (lf 12819112095) (lf 3211631) (lf 12819112095) (lf 12819112095)) (lf 34638710399019) (lf 121510330671253) (lf 140203773485231))) (node (node (node (lf 110512261243017) (lf 140204310388927) (lf 110512261243017) (lf 110512261243017)) (node (lf 22542605918217) (lf 10201653272) (lf 22542605918217) (lf 22542605918217)) (lf 17248526497) (lf 69825498701915)) (node (node (lf 12013723795) (lf 3359011) (lf 12013723795) (lf 12013723795)) (node (lf 12684992677) (lf 119856968712216) (lf 12684992677) (lf 12684992677)) (lf 4899528713) (lf 1612349146651181094)) (node (node (lf 102814874558611) (lf 3244363) (lf 102814874558611) (lf 102814874558611)) (node (lf 11363464596172608782372) (lf 14630518874) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 6375989323) (lf 110016824881924623630434348)) (node (node (lf 1335331) (lf 3408249) (lf 1335331) (lf 1335331)) (lf 105015911276699) (lf 6510256201) (lf 141303419363537))) (node (node (node (lf 1417349) (lf 17249050865) (lf 1417349) (lf 1417349)) (node (lf 128105521225897) (lf 15301927012) (lf 128105521225897) (lf 128105521225897)) (lf 5570650179) (lf 53332690051153)) (node (node (lf 117108525670547) (lf 3162411) (lf 117108525670547) (lf 117108525670547)) (node (lf 11879702695) (lf 11275124776) (lf 11879702695) (lf 11879702695)) (lf 1663051) (lf 1080992018976014504)) (node (node (lf 6241361947) (lf 3178841) (lf 6241361947) (lf 6241361947)) (node (lf 4228325415) (lf 128658162139236) (lf 4228325415) (lf 4228325415)) (lf 1712209) (lf 139104127590573)) (node (node (lf 12013887651) (lf 3383707) (lf 12013887651) (lf 12013887651)) (lf 11658617006051033448476) (lf 52232909840411) (lf 203416228479026)))) (node (node (node (node (lf 1204359) (lf 208915598770268) (lf 1204359) (lf 1204359)) (node (lf 125906229436579) (lf 12483338298) (lf 125906229436579) (lf 125906229436579)) (lf 4228341807) (lf 53332555816989)) (node (node (lf 1695879) (lf 3195149) (lf 1695879) (lf 1695879)) (node (lf 129205167038635) (lf 12483436602) (lf 129205167038635) (lf 129205167038635)) (lf 117111478853827) (lf 15369789603)) (node (node (lf 3825410071) (lf 3473719) (lf 3825410071) (lf 3825410071)) (node (lf 11879702697) (lf 119859250413626) (lf 11879702697) (lf 11879702697)) (lf 5436448843) (lf 131407411962059)) (node (node (lf 2214846491) (lf 3539301) (lf 2214846491) (lf 2214846491)) (lf 12416622761) (lf 12470404363979179180050) (lf 69826438324303))) (node (node (node (lf 1105927) (lf 210015244632158) (lf 1105927) (lf 1105927)) (node (lf 56628003266595) (lf 16107217008) (lf 56628003266595) (lf 56628003266595)) (lf 12819341497) (lf 121510733455517)) (node (node (lf 1812111379) (lf 3211543) (lf 1812111379) (lf 1812111379)) (node (lf 7315267629) (lf 16107315312) (lf 7315267629) (lf 7315267629)) (lf 56630151028807) (lf 125909316706469)) (node (node (lf 1269787) (lf 3178821) (lf 1269787) (lf 1269787)) (node (lf 3959840787) (lf 136352864600136) (lf 3959840787) (lf 3959840787)) (lf 14832771277) (lf 59930565189709)) (node (node (lf 14966579355) (lf 3408241) (lf 14966579355) (lf 14966579355)) (lf 11584834534455804051498) (lf 14295793812) (lf 1144046262788145326))) (node (node (node (lf 237585) (lf 1153061708850118846) (lf 237585) (lf 237585)) (node (lf 10920688686960707141640) (lf 12080701492) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 1153025970829459632) (lf 69825364451407)) (node (node (lf 29138736029715) (lf 3522851) (lf 29138736029715) (lf 29138736029715)) (node (lf 1433647) (lf 128653061865496) (lf 1433647) (lf 1433647)) (lf 128106595147973) (lf 136905372803301)) (node (node (lf 120407194820755) (lf 3457357) (lf 120407194820755) (lf 120407194820755)) (node (lf 11363464596172608667668) (lf 131956025983066) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 7449862223) (lf 132507057873069)) (node (node (lf 6644080675) (lf 3506553) (lf 6644080675) (lf 6644080675)) (lf 855787295844221082) (lf 5704851481) (lf 141303419347121))) (node (node (node (lf 1679533) (lf 3187075) (lf 1679533) (lf 1679533)) (node (lf 8560081976655523119240) (lf 15704580202) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 15235326147) (lf 6510321745)) (node (node (lf 117110136316053) (lf 3309867) (lf 117110136316053) (lf 117110136316053)) (node (lf 12819226795) (lf 138549740404776) (lf 12819226795) (lf 12819226795)) (lf 12175256455500821782594) (lf 61030211084331)) (node (node (lf 4093878293) (lf 3490139) (lf 4093878293) (lf 4093878293)) (node (lf 1396149973103820822) (lf 139653278580836) (lf 1396149973103820822) (lf 1396149973103820822)) (lf 62128917192781) (lf 9298240007368015970476)) (node (node (lf 24741763391523) (lf 3506559) (lf 24741763391523) (lf 24741763391523)) (lf 12685107357) (lf 12765570287955624935450) (lf 16510632114)))) (node (node (node (node (lf 1597587) (lf 1711436585126035516) (lf 1597587) (lf 1597587)) (node (lf 125906229502117) (lf 14228168788) (lf 125906229502117) (lf 125906229502117)) (lf 69823216705567) (lf 68725718605901)) (node (node (lf 927837191354318982) (lf 3326221) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129205167022243) (lf 14228267092) (lf 129205167022243) (lf 129205167022243)) (lf 125908377182403) (lf 1876069)) (node (node (lf 101715094462613) (lf 3391803) (lf 101715094462613) (lf 101715094462613)) (node (lf 132503030833321) (lf 128655343566906) (lf 132503030833321) (lf 132503030833321)) (lf 5436448837) (lf 1071986469458690250)) (node (node (lf 2080595991) (lf 3457383) (lf 2080595991) (lf 2080595991)) (lf 136901614280873) (lf 5704933397) (lf 110620845065368920025317422))) (node (node (node (lf 581639) (lf 1720444884026638398) (lf 581639) (lf 581639)) (node (lf 96218610196643) (lf 16912523388) (lf 96218610196643) (lf 96218610196643)) (lf 12819308721) (lf 139103053717661)) (node (node (lf 5570224147) (lf 3195163) (lf 5570224147) (lf 5570224147)) (node (lf 90673421238059478307651620) (lf 16912621692) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 13893181639) (lf 130307497435301)) (node (node (lf 50031738724379) (lf 3342661) (lf 50031738724379) (lf 50031738724379)) (node (lf 12550824099) (lf 14227865684) (lf 12550824099) (lf 12550824099)) (lf 15906611405) (lf 68727060930661)) (node (node (lf 8191210140627843104918) (lf 3359091) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 11584834533905444192282) (lf 14966907031) (lf 1657386792662171728))) (node (node (node (lf 368669) (lf 141304359002361) (lf 368669) (lf 368669)) (node (lf 97318121824421) (lf 13422878792) (lf 97318121824421) (lf 97318121824421)) (lf 1153024871049330848) (lf 17114587355)) (node (node (lf 46732801155093) (lf 3309861) (lf 46732801155093) (lf 46732801155093)) (node (lf 7449485359) (lf 139648178307096) (lf 7449485359) (lf 7449485359)) (lf 128107132035269) (lf 136904835899561)) (node (node (lf 981871590655615122) (lf 3162451) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 103916265447573) (lf 15301640288) (lf 103916265447573) (lf 103916265447573)) (lf 16040730831) (lf 139104127639757)) (node (node (lf 87650737709102135901454371) (lf 3375485) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 1548349) (lf 8120967193) (lf 9445818464107210014896))) (node (node (node (lf 647185) (lf 3260675) (lf 647185) (lf 647185)) (node (lf 1400875) (lf 16644104312) (lf 1400875) (lf 1400875)) (lf 1017924579749298371) (lf 6913040483)) (node (node (lf 7822230220957683957892) (lf 3211569) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16040583343) (lf 116560312827956) (lf 16040583343) (lf 16040583343)) (lf 129206509478091) (lf 61030076801067)) (node (node (lf 10805813403) (lf 3342687) (lf 10805813403) (lf 10805813403)) (node (lf 1515577) (lf 16912449638) (lf 1515577) (lf 1515577)) (lf 114912858317001) (lf 62129856929895)) (node (node (lf 29140078370853) (lf 1106053) (lf 29140078370853) (lf 29140078370853)) (lf 139100906021045) (lf 122610379350171) (lf 2039929))))))
set_option maxRecDepth 524288 in
private def p2462268 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a926ccc64b0c09365e31188169b2b1cac4174d93846a1b426c8c33b067a008a6c7c6810e6e123c3524d8d8e6a20626c5c7f90fed362619887ee9b0f02c4057872b0e6a1f9c4378abe9b0b1a045ebc72d0d4921e64ee887891f32f5c045488591f213dc44289549b070ca41bb4d818e121c0c28e84f69aff03741a84d7d8c96181a44ac89500c935ce325864f1ae535ee3f08ab697572eac4e84d798856116a6bbc791155d35d624686a49ae718145514bcf907210541ea487790ee2f3a6b8c3df08b535be39a88169adb037c1a84d6b891a35a63528d679756264a6b2c08b0f3e22a44be89b29ac70a0414385f50be604fc0a284f509e22f225e0cc670d4d268e34087350d4a263c4c88993111e221c44489a3136e279460c87bf102e146c2a28bc09297276c4a54d6188ea14bc2574c8590de357c63787691909357e41588290c7e338a6aec67f16f9356e40d89df1ab3223c4f68bb49aaf033c0874c6f881a31ba6aac5390a6a1b026a9cc0d0a1d354642a8859085e304a6a7c53b0951353629d84ae9a9701a403580b10ef21f9a6a3cd430eda1dbc6a34d499a861dac3b48d4797c201e46a2c40d1055350e413882908162f826a0c64f16b134fe0d681b908b52f8631d8be09a7b130423f4d3b8aca15643f24d398f52160c3f24d3788120d9a69ac9d5100134ce24f8022998f062c29f8cc69a6312643624d2f85fa09ea696c23f04f1349669289089a5712942dd4d2994621cd45144d27859e01e2692c8871a47273c4004d218742203268fc7fb1a3534764c78787111e27b441f4d1b86fe203268cc8171a2f31844ef4d1593ca205a689c9ef131d3446618898e925f229c4d8892e9a1f087436d86c29a1b1a4c3fb454b8a92152a63ac39718e9342e19c83f306c934261cb832308a922ae04588851155341e1f283b89a0b1fd43904d0382b61832680ca2d19ce28a267fc7fb101933f6194835299f711cc2614cf982b60f7267bc76500f133d6204882a91db12cc32585c6911b22344764cf38f3620da474c9d311d133c6630898e99df0d5c676cce1103533ae488888f11ca0962674c40906c9339e016802b18a9339625286c099c71da46634ce19752242a66fc78719bb19fc3664cdb8cfe1b4266cc67f0f0e1b3a66bc83718c2260266ac2fb013d334e36b88088a97152c41b4cd1924a0fc2667c39b101931b66368800999b278c4844ccb996620da664c9e31321331e3b58078998b0e944074cc38ff61722632c8010f0e3192660cc47107132fe659883a997b1b8c4044cbb8f221b5265cc4a10b6132de44489d0917b276c45e4cb5907232ce4f6888f196327344004caf911232b64e8880099571ba46344ca99076155c41c4ca78116052445188bf93ba22fa652c73f185532866508906994714343054ca1911e27b441d4c9f87fe0f5a64ec9ed111e26d43e04c9b97f21b4264cc21d0dc21b0a64bc9d517f21b3a64ac4a700f123ae44588ea99271fbc48389ef137d324632e8c8f8a161832646c49b0b61322e3b7807899130e944054c87917e277445b4c858c7a209a641c9e313c132061cd880a98ff10ac5db4c7d93221b3c63dc887133531e6327883a98ef192c2e44c758646117a639c50d0c19243e446890e98e31d8c3f34c6f881601e2636c9cf13c624241a94c6b90da20324b5c9e312d531a61cf880e98cf2fa44864c659072318e4e68c6193de27b262fcc31139931764e889d31371316e32f85cc98b3185440d4c57896e1b3262ac67f0d51238e4e588e298a70edc48ec88f123931464318826989f00ac0148352989b12cc2e54c4b894a13b2624c7591051311e4e989f2988b0e6c438880a988722944a2c9cb1289310634387ee987f12cc3664bfd97fa242261ec40908bd30ee4318c39881220a247ac9b111e930de19583e5069d30d61948381046a0d4c3688c33920e30c64f78998985f14ec03c4c2d891a1aa2615c67f0d4d30a63a2874700c9309e2028078984b16343f74c0d8a623032611c2d9051130864a589db126d307e36286c30a7a1d9c03c4c138ad2304a60ec29f0e51306e340872d0e05306634087350e01305e4ef8c1593de268a609c2ff013d304629982c700f1302634a8c08981f27bc4724c0d8a66209a605c3c90c0d302634b8022980f0a3c1ec4c05886610c404f4c038d2e1fda600c7a910c221525ffc99117fb278c4e74bfb922e2fe64de899e97ef07d43634bf58ffa10cc334885c97e703541a94bf187ae06f43034bef82b6181a5f6c42907ad2fae3528be9911626525f3c23506e92f961eb87f310ad2f8e36386c10dbe08825f0c63900f12f7e2018bbc97bb0cfc1a0802297b71c8439482d30a6601e25ecc7af0f5a027a5ebc8a317ab019443dc87b112d2f4e3bf8b6097a31dfc3674bcf90ea003a5e6c6990a1a1c9a5e5c6990d36008a5e4c00f00ca21d44ed8894978f0dd45e2c9cd178727bc4884bc189ee15ec5dfc94b13b625625dec7610ebe01e25ddc50b1773198c3024bb786720fcc1eb4bb5883620e25d9c80116cd12ee25d850708fd2ec611c823b175f003c045887913ba228a5d6c8a301152eae40b8ba9911227925d3c7ef100226fc4f789cc974b11dc23a871e974713ac27485350b112e8607885b6973f085c19e835d00462e7624f85b69737083c1b44b9981ee16da5cbc031019206040ae808d00f1) (ReplayFast.packedGroup 6 0xe6c5494e5f93da27cc447888913be267440b873f156e1b945478aaf1cb319fc6c94dcf8ff620241bf81011cb22aac72e83a71b9d39763718ab7155e1cfc3c388171c0e396e61889de9cb31b5c36f8ab7155e2a3c3c38235106e27cc4448915133a0de43f586ce9caf0234525811f018e043a71ec32906fe02bc056883b082a116c1d283df151e206c10189eb121e0d3a709c88b1aee192c3078091011a19ac2fe8e3d1c262aea72ac787106e394e3df8e5193da385e4f789b49c2721c455b8ac3157e384c70b88169c272adc048808f0e561cfc3978aab1c262aca727c33907ad38f64458091011a19ac2ff85fd154e35dc55f8ac318e2192c3078e4b1c7a11042248801011e01a44e689cf111e221c4f689e1106e20ec40b877d08361cac54b83d707b21fd419f871f054538f62ef85db151638f454d4e4d882a0f7c22a4e4b815a02ac1bf838507162a4c5458e4981ee04d2723cd171035391640b8e439a2e20da720cbab100138fe65789e49c2f385c4ef4e319906260a6bbcc710122023431a866a911735dc033806b0cbe191c5538c7111162aec2ed8a9b1c6238dc71ecc71016202b40558133026a16fc71cc5af09c938c66388aa71aee019c035865f0c8e222c55d85db153638c471c4e3b8efe1a1c3664e39954e35dc638806700d6197c323888b157602c405680ab09da13ac2d785bf025a38da718caa71aee31c4033806b0cbe191c4458abb1c6238de2ef8a8a9c632a9c6bb8ab718e2019c035865f0c8e222c55d837f1002176c54d89cf110e26444e6888f12221ff405880af015a02ac0488a4b140e38c42e584e50202042424084a5092e008c555850f1b0a2acc34d87f7064e07bc1bb8727082a2084412845a9c632aec1bf8801139e221c48489cd111e244405780ad015616fc0968aaf01aa03dc549832906a20f7c71886e1151e08d4431845b082a0dd2718c3a30dd9307634d8c1c91171ff40488a4b00ce281c42f880d1012222c54783a90dd21b7c1cf8dcf0b9633ec26185b7003e03ea6e7c08d149601ac503810f003e031c25585b69117217c3fe8809101a2a9c4458aab0dba2a6c1d38e0a91172abc124885f1012203455b869f0dde222c6e78a93040638dc42b8d138cfe0dfc42f8437105208d4194872b1c62344c6e54e3795260dfc42f80af015a214c22d83df06520d3a6e7c85f199d222e42f888b199e2a4a4cac41510ad222e486888b132a241c44789990cfe217c05880ab0406372c354872b0e5a120455984e51b9e37262598dc89c6b03547134e338202172a718c91113320dd436784150efa215a717c0f106d538b607b8a8a9c4f12042db4dd39bca1fda6e5c203185535de035865f00ce191c4308dcb15662a9c3fe80b1015e02b46bb8e230fc6215c39588250ec61054215845f152e2abc1988aab0d020dfc6e98abb0dca0e6c5478a93046a080c1ba86a71bab344c4884dd386622aac340837f1ba61b9c7154dd395561ffc05880ab151e1bc411a83751222245c447888b131e267c6ea86a49aef197c033806b0c8e21846e58ab3154e02c405780ad0efa214c22e845b155e0dfc1ef882507f2102434387e7152e2a4c1958d771576389c6e986d91c57176c54d4e278dce0e8c54d8e0b8bba2a2a6e9caab155e02c40558a8f0de2080c1a78907121a223c4458999132a1b346e986a89aef0dfc37286d7151e2aac1018235069e30cc3674c7180d6019c638865f0c8531c66f78a9f0c962a9c7058ab718e2389c6bb4e298e320f72713c5d115761b8c712c5cf153535de3a980b1015e1f9c4358e1c98e32acc5618c711aed388e05880af0fca20843f04c71816202bc4f6888f131e174455d886b1c462aac36b8c709c471bd405880af0122023c3408e210dc62a6c3dc848d1c1e1f8a710c7fb1011387e3dc87e09c1737bc7058aa69c3b174455d4e1b8f0e20da70cc99d111227cc41b4e17911e27b470acdf1106d382e5618a9f0c96382a709c6931c231edc38f4e0f8e561a92621c4b91886022a705caaf0f0e20dc4f98889133a173c54d8e0b0ba22aec3fd8e07101d382e2e78e0b153538362e98a8a9c170dfc3c3883713e622244ce89ed111e27344008abb0ff6381c43688089c13037c1a94e078dba1ba45558a8f1c0b19fc701c2350d9d31ee11a87ef0d9e31ec4e04e0186ea37fe4f98dfd93a624526fdc9f31bf3274c4ce4df78eb21c7a6fac385100137ce55b8df18f0e2aba6f7c06b00ce19226f6c67f04721b3a6f5c069140e07941104d899b120dd44e089e3122537a61948de7911e26fc3f74de5803a007c34e4de38da2378611a8a8e9bbf11ec23b84e69bbb04cc5454ddb87be206a6ecc20306ad375e1018c549bab1b446e9c4811ba312cc2724dcf811e01a43fc885710aa20a44138dcf07860a840f781f10fed373e048806b0e4a1c842fe847d0a1d373621b880c9b9702c405787a30ea61f8a6e4c77d0d99371e55b8dc58f0220da6e1c6350c0936f6340872d1b7937061cf880a9b7f2ffc3534dbd8f0236c441b4d779aee20da6ddc6810d4d36e6288860c9b6f21844144c5b8ffa316a6dac861104d36ce34e87f69b6327b44478daf931e1a9a6d6c7910d9936ae4f28da99112264c3534da7975236326d2c24b0f812ea65d489929b4715e43df4da18af21f1a6cfc4150836116c1fc8a969b3b1e443674d9b8916)) (q (ReplayFast.packedGroup 6 0x17540848a9b097a008c107827304fa08ac37086d3155632c64cd873f1961268e6ee8ebd157e1eec5cf85e5016202ac050808f00d2281c048806b0fe21fcc3fe85c315861edc3c38ebf1002392c1c48a9f151e17442ea8a9b09ca13ac24086e1155612bc3bd8461174a268c5594ddd9d7a2afc3dd888b015a02ac04780910b921fc43f987fd155e1edc56187871d7e20041bf838b1bb93afe5cf860f139e27444f189d313c227cc4478817103620e45da8ab30e560f7c20a8a970e3e18041eb4ebd973e3aee31a8eb9954e3ac62e88a9e9d4b02345258e95821e355c689c0cd07ad2e7e033806b0c862abc4458aa3173e2aac74a8aa71a262aec7528ab71d622b0c74d84b30ffa392c33f880113aa26f44cf86cd0efa218c42a4eb597961fda758c64f155e1e1c41b89f313a627447594ea59a262aec74a8aa715463ad475887fd1586392c7524eb590de3a52758caaf173e2aac33f8e95154e2a8c4458eb1158621543be8eb49d6f0d0c3fb4eb59a262aec5cf8aab0cfe222c75989d5137a267c7574eb39c962002758c64f1d5220dc4f989d3133a3abe3668ead89661712754c0b1015e1df43c887e30ea62aca752c64f100227444e989f31b3e20ea689ce95154e2e7c4458ea51d522b0c3fc88591012215468987c91b9a20a2689c7f910b22abc3fc8809101a2aac75686e9151e0e6c6898a929c0f26747034ead95361bbc1d48e0a9d533a545538ea511163aa2755c0b1015e1df43f18753155e1e445594ea99546193c61e8a930ff620341bf83291b3e20ec4f989d3122a0ddc08085c89b3f02bc0568d9e9d4f19fc3c38c478fde20dc62389c29d4b21b474ac06700d6191a745c4b319be2aba711c7870d992e7e033806b173e191a6fbc23500960962601c6dd18952e7e5cf8e8b1576300c55b8e230db238ac5534c039d4a2a6c6018ac31d162aec5cf8aa300ce01ac3078aa70c8637dc5574c039d2a208444580b10156019c5038a4b00d6190c25284e5094a1ff425e85c90b6e031c0118697180607943634ea59d163a7e55385db15753a567458abb173e2a8c445806700d6183c3218e811d2a2ada74bc7811ca63712740c0b1015e3a0274acaaf154e3a3c5618df78f0e02c4055864f106e27cc4f889d313c626744b985db1536129427284b30d9a19f43f486870be62acc2778df69d172e7c551888b1d2e2adc7458ab30ff63a7c55786870efe2a9c4368855155e2b0c327883713e6274c4ce8e949d4726f44dd4e9f8ff6222c033806b101220843218e9f094a292c0488cfb0b893a7e05880ab1496024436084ed0d2a130c2e24e958dbe37843674e8b811e01a4503809100d61d6434987210e3e143c010847505421b045f1833907fe1fdc4018828973f222c04780911d2a2e7c55d8e8b1d3e1eda750cbdd05413a7e42f87f910523a76406843710b13a2e04780911d152e7e74a8e91011e02447458b9e9d23023c0488e90973f019c035864301223a5404787b7173e2a9a74dc7fd0b8937ae19e87f6973f281c52585db15361ff425287f70d821b1c5cf86e11bd53a56033806b0ec63a543498e9715762a9c32185db15363a6636c8ce49d2f1d8c05880af10d61b5c3f34e958ec602c4057808f01221ee443087e7154e1b5c36c8e939c562aea748c6930f693a3e3fe88549d1b1cb46dd4c3d815e02b41cd8c3c9d171d643da4e898fd60dd2452c8a501153a1e4de899f0d993a163b18db69d031d8c3f14e7d907637fc1bb498993162622638c08d149603dc078810e981310ac638488f8e5e205a443c88b0c1e024403588871113007c0ad8db8910f19f45258a07155e221c6048aaa910f2acc3bf872f016202ac40b89df13c227944478887111226644db89930d9a1efc35284b30af212042728a9a98e3219c6384e799cf62f72638c86918e139d63fe885c9ce31ff43fb4c718ffa31c260bcc170e0531c673c888b011e0234034806710ba31c41ea83d71cea057c00e8e710fed39d60ad8e750fed31c655d833915260e141a0833f1496281c5ee87f5064e222c42e877d1cf2023c046806b00d2019c63888211cfa190c0af83d905461c6c1238801139a273c447888713322424740849f0d8e07d41a98e8381aa16da740caaf015e02ac0348a071556089c33f86cf0d9a08d42598a8f08fe09dc73fc4970dd539f65258a0717ba222c048808f0f6a39ee2868bcd07a61832638c33915260e145258a0717ba222c307806b00ce2afc3238e7b0a1a183440083d3139e2f34443872b18e139ee048808f0f6939e61f98a9310ce2aec4118abf07be183c1c28e3c9cef1cfc3524e758122023c5258a0717961ed2739c7fd0b9139c638c82a29c9302b405583a11c9139be1cd80af015a1154425845e9cdb2a2c07b8399026939ae1f2881a989702c40558c4a9cd3266444789df102d399e3738a8e9c2708d41bc4dcf95661e8c3f14d778f462abc3438ab29963221c638c9e1102d303e36c8aaf0cfe2aaa4dfc7ef04b2303c4df488b9c26373c4458cff1575222e709888b1aee2afc5618c710c96183c7258cb09b9f384c4458d77157e2b0c638864b0c1e0dfc6e78cb115753996400873f175532c605780ad1962223c4f6883b082a116c1ef8e3d9c7e206a6e7c7fb1012373c2e584b31c7a2aac36b86df156e2abc5478787046a398e41b8dfb0da538f672f8e3d1cc3) (ReplayFast.packedGroup 6 0x298c50f872d1d6a2d1277ec33108360ee277dc07500e61dd277cc63510563bde303860505a6060c60680789deb06e40de85c89ca7394c5da4ef3998226725fecbfd069d3bc631f863d00f109a6135826909d93bbe2bc877f0e5e1efa776c80118be1b42775c0350d893ba64f1858d1dc727043f74ed984221b0a66ac04519a936de3d5843110ad10e64328c25087236dc76c87fb10121f2474788570cce19a46af842d013e297c7718a6a9abf357c773c031006a16da772cb130b9e2c62612c7fb197910e621c87ab0f523b646128669013e27fc52f8a6b190a3b8e2e78a629d3b1b5c3644c258ff6219474e443990ca3b643fd88571d1e199c334843897d712345f58c249dc314dc4134439885a102c2068439013e27fc6718079104e3b7629b87e29db321943fd88871b6a3b6476e88569dbf0e047614edd910e20ac3fd8dcc9db321943fd8ed89db70fe44154ed98f922022602c09f180a3b5e33488589d87080c7618dca9dab29fc04f4ed383721732766c67f0d022de2450c9db11412fae5f589c49d87319c1a74ebd88ea1442752c6cd1a221a92750c031031a338a743c031006a16e273cc18d0b69399e215885c9cbb0cac1a74e0783ea30aa604c85f181137be3fc8865101135ee39588169a6739a43664c718cfe39da604c7f910a925b64e9896c973f36ac40b498593a6264a443c88b173e261455d88870ff6171425985c90c6a302454f4c359d0e27d2604c08d14960244035886d187a203454983a7074a2a2c0878d57151e037c76887f70cfa1a4c5558aaf1233080c61a4887957e261455d87fb111601a4033860f0b9204046f78c711526221c48c8a97082639ac4f289d3122a30245618d33082a35de43388589a670ca41bb837f181f219c4064c09952e39ac4f289d3122a0ca405780ad011e0234419841b086a0ddc1bf845492332e7c4c28abb11161fec2e485c5015e02b45038a4b17ba11e4239860d0b6e0f241e78e5708a9221e3078b9f130a2aec55f888b0ff617246f78c71154e171405880af011e02340348067140e292c048806b123204243fb8c0f179611ec0ae8aaf09862acc6018aab0ef21cd440b89e513a6302456187b91cba221c6bd4c09930a2aec3fd888b18122024747877d1c0d303e60787f692332a4c19487fb0b920404047808d00d2281c525809100d62a2c0878383019a34cc5618d7706ee244c48c89e3126a27844fc8e6b102e206c41c8a970e560f7c3be88891d9a3a826bbc09100d635da699c7fb0b9203347334c71973e37bc4c28abb11161fec2e4808d14960244035860f1c9231c40878d570b6e03346998ac31ccf1fdc768860d0e2e219c7474d338ff61724066809100d634cc6bbc415083635dc54b4d338ff617146998e5f90e2333a6bbc88907ba1fdc38e860c9a672afc25987fb1be620e41cd880f06d2397c35e8aaa981f2f2c23d8db893471cfc7348cde9293274c4a449859d7a35dc5618abf13462adc30789851d86200405880af015a273c4e889e313a627844f9881710361cac1ef87e30efa20e420a845a930b3b0c6bb8ac3157e268c55b8b9f1116019c5038a4b00d6183c5578c0f082a106c54b8aa70c9220044e789d513a2278c4de89d313c2267c4c2881710361cac1ef8d331d4a2aac7698e670cfa1a1c3fb8e7915653b4e0478069140e292c3be879115661a4c7504ea5857a0f7c20d8a970842108c20a8a470142280c33f87491cce1e6c41a808b114622844ee89db112e256403281730cf6176c2be4e67815e02b422a86cf0d9a08d42598a8f0b9a0e8c7524d338e562e7c55780af015a02ac0478069140e292c3f887f307ae0f54300815b1a662aac33f873515661c7c14f877d0f96091c3678235151e342411382769a672abc561808f140e292c0488e670f721f2c14f8d330d81399e05880af0fc21c7c36d8ab3151e378e34387911c05303e7338101157e3b4c3f88aaf1aee2b0c4d18ab7173e222c05880af149602443078801139e27544e889e3137a274c4f0899f13e6205c41c872b0efa1e443f08ab30e3e14342e384b309861b9c6078de29da7222c2e44e67955e35dc5618abf13462adc05880af00ce01ac3078aa70c92176c7258a9b1002273c4e889cd13c6274c4f789e113e6244440b883906f61cac3be82351cce1f82767c93512313aee4f988389d671a4c3604ea18fee1c7c390850d03de3a826bbcb9f1d761ff44d18ab71116019c03586491d6627544de899f1d9e1df46bb8eaf155d3b4600f80cd1b713b3e44589a3156e21a47474ecd8c1a1c741ed4ecb8e3a0f72764c21d04e53b1e04680671d8b03440ae4d758cfe1cfc6ba4ebf8e7e205a73dc5df154d37763be87209347268c5574d91940e292c6c887f6934737740808ebd157e2e7c445860f1346171475f8ac31d8620044e68e7b13de1df4488885d1d1e10541bb833118122a5a761c06700d6392c3244e7b8966023452589cf13aa278c4de89e1133e223c36686d3156619f433f822b046a205c5558a8f0e5639ec6ab87f69cf702bc0558a4b012204241d1827b04e61b8410e821109861fdc73d83429d7f12cc05780ad0f0e3afc4e789d513a2278c4de89d313c2267c4f9881b0da620e45da83df046a105454b8a8f1d4a3b061d184549d7f1e1c25980af0156281c525880106fe392c1c4838b070a2a7c5478a8b1526))) (q (q (ReplayFast.packedGroup 6 0x2d343fe88590cce1c8c6028385062e2bfc1f9845693231fec78b4911809e04cc5318453089e3c545a489110dce09ec13e822b03c2091c0fa82f513220e1457f8bdd86720f524c8c67f10023bb44e784b313c613a44c884810d51244650f804f026204cc0c3844f1e2a2d2422981c9167e298c54e8a1d153e2d1c4888b4d10e62f64400838515fe0ce45db80e907aa057c68581e305862f840118079105e12f424a853909c92f663c3867f098a09244e789d51e66278c4de87410e8626444dd899f19b2337c115823b096609cc0fa86a90902118c24884e5127615bc4e587c512020c2a488c133039204c43fe886316961c8c1c28aff176e03a479b85c88e471cfc3fe88011cca3ccc30a877d1e6a2cf20d6c24914c62a7450e8a61153e287c08081ad0d3e1b845d18aff06521c8c5a68bcb16922f641c28801139e27544e889cd13c626f44e989ef121226ec4f9891106ee0de42118421045608e45ee8acd1e7e2d2c67b830318520c8c5a34c298f0e1f043e287470a96022c45189dd112e236c614820901ba0d4a67bc45704ea0f7c0fa834e97bb1b84085804f021209ec13c83170422027c01184bf1e192f663708bcb169204047908ba315fe1b840278bcb16920e144008329139e27344f189ef121224441bc822b04f609e422981f517e604d25e5c7fb101d1c8e3708a63153e1ff4391885710b219a43338c05062e0bf422b845d04f60fdc09081cc8e472e8c57f83290dc204045318a1f10ce21a44318b49168e2d2c1c28801139e27544e689e3137a27bc48489bb12220de411587231a262f2c5ec8cf708aa043c181831701362fd40d987c10f6a0f5c395869317ba3a5624c86c097b30f7c2268e9497971ff45318a9f0efa1dfc5fa885d168a043c6ab8667019a0f7414e809e8e472d1c3fe8a63153e042c027872304f62174181877d17b21f043978b449747087468547238cce16fc5d141ad94c62a7c5a0867f1e2a2d245e58b4d0e463cec566838b1002273c4ea89e3137a27844dd8f3f16963cf45a383231e1e115c0d68f4187ee073279ec7871e793cfe1fc845919ee06b40874f3d8e7e1f0440c830307be115a79dc72316822f2c5a68f151692131450f810b009e20b45a58f1b1e732d1c19186e708ae09f413d83f307ea0784113482d809e298c54f8a1f07f2115c22c8317063a072c04f8079097e15fc27284951a9a14f44164f1b943a298439f8f1b167d1c8e78a8b490e463c8656685df167d3c3e3738323100227444e989f313aa26f44cf89cf13c624244f08f0f08aa1df41ef83f30d9e20e457f822b06e63a561a781f504e9344e0d6844f1d2933de1a08d12933320dc32585c48e472d045e58b4d0cfe298c50f804f021233dc5a383230dce09f413d81f5045607840118247097a0bd417e84e909d612046b084770faa1aa4391898f168a27bc3c889990d9d33de084804f02162d0478a8b4917962d342628a1d14c22a7c50f8cf70fe63c845a583f907aa0f5c59f8f1b0e561cb44178b45030a0a5c5f0815e9e371e1c4a08f33107220dc400836f0ce63c6a790c7bb102a21ca67bcb4117962d3478a8b491682298c50f8cf71e422f74798c4bd0b893c8675a8b409e03072c09a4eb58212298c54f8a1f1d6a3c8267bc7870212298c54f8a1f0c9620dc79089f31d6a274c19c89d11bea2bfa5e5c7fd1e2a2d245318a9f1796215c42c86670cbe2cfc6028b3d05e61eac22b8b4707e60fe457f8b4b070a18547324bcb9e2a2d2433f84c510d2218c5a38b4b0e7e2f2c566838b1002273c4ea89e3137a26444dd899f0d4e07d467b877d0f821b3c18182db04563c0413a4cf78ffa298c5fa885d021e355c67b80cd089e0f5a5e5c869168e218c5a58b3f0216013c0848bcb1e613cde32f8cf70396057a799c67f139e27544f189bd132226ec4cf86a70f821b3c0fa8f329e6b197c42e4f3190d22d1c4318b4b0e7e2cfc33f8f310d4e07d46858aff070a20044ea89bd1376267c3e086cf1e670c0c11582729e631cfc4c8899313c6274c4db89e51e5f1efc33b881699ef218c5a58869168e2cfc5318a9f0cce197c04f8b3d062e185467b8e6497971ff45318a9f143e1df43bf885d168a199c32f8bcb013e2cf414e861517b6399419c8f2b870a2bfa78ac7fb1e2925063c3867f13e627d479589d3137a24dc4c9899d1376276c3528cdf0f7e2504231854709713c863c3867f0216013c0848f2f106e192c2e284b3097e12f466f809f004608fc7904f2f8f0e19fc4f989f513a626f44c9899d13761a9466f87bf09023cb62598f229e571e1c33f89f313ea274c4de8993133a26ec3528cdf0f7e147c23184909e5306ac0bf81cc9e4f128c03c4f259a162bfa791c56f09c93c864cd899913c627bc4c889b50d4e1f040fa830304e53c7e372880a9e3b1b7c4054f1b99b23c663df8e179c2e266278bc6e910213c56374880e9e27142423f4f118dc21b02787ca9f143e117422a886f07be0fdc1fa8b4b103201e439585850fc13c3624c84e89e171f04784c8191e0f320c4db4f0589461b025edc3dd07aa060c5ed4cf786fe0e1457f83f308a91dce3b38cf68ee31dc403b87729e03218c5a58869168e1df45948a9d14c23c0457386e116862d0433f873f0d4e1a9436687bf0f82118c2a382b3061612e447e8f0393b62502780c23516853bfe3c38b429d6b) (ReplayFast.packedGroup 6 0x10402a458b8162162a2c3c0b10b0d1626058858881f700c407d40fd806203f207fc03101fd0c96057832480a3010402840538082014a609c2ab1845073605681cc97b3011c609410f8086043a122c045048912a601a84a8845300cc1144243808a090a123c045048d09060228240895f00d425744ab806a12aa258c0350961089e0198226844700cc111422580660892110c033044127460568f28937700c479e499d8a5e3af2485c0351ac121d633f86890d16003c104887513b623620d6c1ad13a2242c5318a9f084e10a404f8ebb167d242e4e8890b035a0dfc2158415169a3e4c5a4490b921627444dd8b489327142c302490b967e06b421589d110e62d245a38b4d082a2d0c4ce87871682176c4858bd89283142c393490b94c62a7c0d684270852027c59484bf0cfe10ac5a6878713a22d24220843d0886242c3f98415143a298450f8d0b06ce07d410c883913e625044e9872b132634bc41786a904da063c24080791e8715fc2724f258cba1812620c8710dca204a4e8c7fb121527064f189c11881242e59f890b074a0e8c4e88b489e3f1d4c4144f1d87f2331c22f493d8a161c7a485c93d035a298c54f84270852027c4858eba9e37072c22f4ebb9f222d22485c93d12163c7a75ac7df0abe1f9a49ecb43035a10ac5a68b470f0e242c20a893d169226ec1bf8cb493772d0c0d6842b169a2d1c3c389ba93c30c0c3e049d18bbe2b324ddc415133a2d0433f8f431d76274c4c989d10d4e20040fa83851e4926760d6842b169a10547ab8f92927b242c1d2893d1e2e2ca249ec90b074a3c745a08f430cfe06b42158b4d0f0e105441c89f313ea274c4de8993133a26ec3528cdf122b131c3df490b835a11042158b4d14c62a7c2138429013e10545a1893d169227845a08ba31eae2bfc7c986db167e3de459f83291692160c75a89f313a6242c48a83770202177c78d8acc9f272d0c6328b4693c306b449e8b4914c62a7c2138429013e278459f8f919ef22cfc5a486e70b06177c25f8acd009e13aa75ac83910761df43c8864b0c9e2d1425f8b3d1983142c2b649e1927a2d247b18b43035a10ac5a68b470f0e110449e8b49088610544f08cc11a5f26744e88cd9100208ac1c58d2f04f527865a181ad08562d343c3893d169210544f08bd995fe0e1465a49e1968624f45a481ad08821114221842b169a2a7450e83391a1609b45ec880107162b3475a8132927b2d0c0d6844108562d3420a8249153a2874438886d168e2d2c59f8787107227cc4f889f513a6278c4de8993133a27844dd893d16823e3e36f880e927b1e1c66c867f0e7e30ac66f823b0f7e1a9440c82b90af224f24d4c9bd13513e3602781349f171c543054f5786fe0e147ab4f7393a6242a4d2c9e31349228e3fc8856912f3ddc3cb808b1146277444b8f730e7a1cec0324f89968a1e445a14f87893211fa4cfc99f139d3e160db83d6998f20a4663882a9f071d543ab80789f032ef44144f7f852e0f52450c8a101153df627f871e9ef70b1c1514f798bb62ca27bbc6291eeb0fb440d4f739032205c1f683eb0c4e01927b8c2eb05d20dd27b7c4231edb195441d4f6b81ba0fb41a84f69884223e2656c17906a12276032897d113927b64e98385195906b64f68b49035a3d8a7b3c72b0d8d3d9639788189ec72ca42ed8b3e9ec3185459e4f5f8fbe14e43f24f5797462bfa4c3c9bb137a261a4f6c9ed0ff60e944064f099e121efa4f6cf57074a06b4594886710e221b45a68b4716962cfc2bc89ed16853d766e28f5b9a2e223a4f6c7fb13da2d047a3c6df179527b639f87bf137226d44e989ef133a27b47a34f598cfa1fda7abc3a5153e287c3be8f571eb22d1c37283230fbe115c3f283f707ea14e403c4f598ff61df442b8eff16993d5e4338871169a3d5677f8b469ea711b43664f518cfe2d027a3cf4719bd24f6231893c90f321e4007493d8f821efc185851f120612444be893c9e9f1854447487b8616019443d88fe9a0b34141ea4f4d80ca124444c893b939624ea7a5c2dd05b60dd20d6c1ad074a2d241d18f209e930a741ea4f47896626627a2c77d0f8124e64ee89389e871cac39f8b4b1e830fe44144f3f8e5a2d1279ec0c9030203fa79dc1e3044d3ce6027812a9e6f07ac0f483d49e67013c0994f0f8c2a205a697c04f159930a668b8818980b0f7c4cfc9e313c22062484c2c307a906b60d68b428e4738cc1bc41ad8492298c54e8a1d14c22a7c50f81ad0e461a7c3708ba317962bfc5a48329070a3ccc6028b4d1002273c4ea89e3137a278448489bb1a5e115c22c830306460c745a387870f821f14395856f1e1e2b344cf88291695267e1c2880113aa26f44cf87871e4e27444e989f31376273c4f18909065220e4211842118513c9e11c868b0d9d3c3e370804f03963c9c2764d2f953e287c1ef83f907ee0fd41a78b4b00f207d425188190e561b22602c7fd10ae21647878667009e301418b8d2e9e671b845d18aff06522f2c5a483851002273c4f189091e363c82497c7890f16022c49784249e37013c098813301aa114c1a981f504f93c3e3fe885710b215ac3348c05062e115c7a0845c8e471c8c78a8f2116913c363278d138f2220da67bc29f07a9244625e85ca905b192c41b4723968206b42628a1f009e04cc59f81c9122220b45a5899116923ce45318a9f1e36)) (q (ReplayFast.packedGroup 6 0x409a825ca2f155e409c5bc5049894a2cea823d03916cd40f681e8836a08b2dbc3438b6ca0872dbc3c88b6ca08320ec41b87970e6e1ce41f1903f883e107447c503da06e40ee3c88b7ca0730e3c400503794762aec8138b84a06b19fc5c050338cfe2dfa818c837205f1e44583502d828a2f22815c8b3113140a65218ac31712409e809863f0c7a40965de902398de20a2810caa30036005c00c8966a03f124c007893ea03b3b3c1ba501b8cfe2c1a80cc32b12c1405e1d3880ca02b1fe442c5013904e20ac2068bbca02322e4452500f9f6240364b089f0a01719fc5b05009838e220c46650078cfe31ea802c9cf20022d82801c87d129d400633f89609fff27cc65b8ffd90023fee1c4838515c13fe619883749fef0a443924ff596ce18545ac4ff38cce19a400d4ff18aba159c2754fef9f8a11ec2e54fed853e2f6a7f5c5770ae623e27f4c77f0e053f9e07c840706cd3f961c5838915893f8e23a860a9fc32bac2ed8ae49fbf06dc0af4fdd8726012c12e4fdb9f622c4a7eccb6b0c2a2d727ebc091011a19aa7eac1b103993f4e3b98079094e1b1a7e8c2f905fa07ca7e7c29f1f061c827e6cf830e3d3f2e04e85631f931ca44fd82a09f8f159c2b1847e9f8b011c02185ca9f872b6456a8eef159536763438d9c9f733ee47e0cb890e6a2dda7dfcb89171e2e047dec77f0e013eee0db815c9f732e247d98b769f6f3b3439a86a49f6b26f44bb8fb38d021a927abcf5717061cd45b84eeb80663baa7d8c41b10753ebe56f8b6b1f5b177459d4fab88360eda72ccb7715f239645c04fa98ad619ac7d3c0990f6d3e96019803106d13e8e34d8fa186761fda7cfc7cb0fa21c7a7cec6990fed3e667cc8f9b9f36176c2f08ad09f372cb42ef8aca9f332d9c56d85dd166d3e5e25084e49f2b125c2724bd397a62d8a7c9c33b0fee079c1b24f9186ce0db419d822280ab02ac02a4f578e5e1cfc5b74f3d8b6a16c407c899d1e7705743054f2996be177c5694f1d804207bc28787289dc71a6434d802293c7278c77188169deb295c32385b094af16dc0c785b09117222c3198a569dc720641f28b030c2a2c0275dc325059a0b043904a8792ce18544e34a8388ea126c5354a53803a0cf45294a7f9cd6205c39f8b0494f70f9439f8a5b14ef338440c4a7380ea0572537c03300620db2535c71f13f61dea533c72114c71b1c4f7c1e313dd297e34987210d8607bc4f74a5b840630da52bc5fd0c6e27ec03c4a5381e2293e1b48367059e088a525c50d0a0a17f4524c4ab0b61278e4f18816947f143423f49ff8dba203a4fdc71f058e1ca24f7c2c30441278e58c8615162d27761008c2a930f19ec4c387c693b721bc78e4023946e008a4e5ca1f1395272651f89c8938f289c4e349c5947627124e1ca43138526f651989bc9363286c4d8498d942626324c5ca0b131525f6517897c92ef28ac4bb4973941e25ca4b8ca1712e1259e5118966813f281c04f4965940e25924b1ca0512c501060178040806f27f401b4933804a24ca4e9c0331d750156017805480a300bc0284053805e014a026c0a30072013204fc9ff013d006e00d809e8033006404f4017802e027a011ca7b0045272e531802293932a0c01149c794d6008a4e2ca7f0045270e5438022937b29dc01149b194be008a4c6ca570045262e527802292fb29cc011497794de008a4b9ca53004525c652d802292cf299c01149659496008a4b1ca490045025604a80228127024c0114047808e008a022c045004501060208022806f00dc011493393f6008a04bc0970045010e021802280cb24cc032400f9266003a482c9331209022e4be808a910325f4440495392fa254a44dc9b11135220e4d8888290ff26c443f495193622542462c9cb118921f64e5887c91bb272c46e48b9939622e2459c9cb1165224e4e588928d23277434848d393ba234a4a6c9dd129923c64ee88f091b7277446d48b193ba22c2468c9db11a124b64ed892c91df276c47748d793a6235a454c9d3115125864f18ee2915b278c456495f93c625ca48fc9e3123d227e4f7889e926b27bc4b842bf926a0afa453c935114d031649a80c4924724d44914957931625da295c9bd0a55077e4de81de8fdf27243f748fb938e1fba46bc9c30fdd23564e287ee8d232634348459792ca165a469c9610b2d23464af8596919f259c2cb48c592c6165a295c9570a550afe47d82be83bf23540ef48ad91a2077a454c8d303bd229e46b81de913f233c0ef417d918a05f2062c8ad0189022e454808a9137229c0454065913e019244cc89900c9220e44d8064801f220c00748819102003a43fc87f001d21f643e800e925f1e1c4974b9f8e7e2e7a752c67f1d492ec601e8bb0998f02b46634dd381a2374a6a8c0471aa135264378d4890eb00ac43a4eed8cfe3bb26a5c0af1a9532ee3438cba99131b7c6444c9f8672327a083c03b020d0c36053830c861f029c18741c7814a071a072c02901c90c2e053830a841700ac10542078056081a104c02b041108f601e823c897300fc25c4493805a124a248c02d092115ee054857a809b009c026457d815215f2071c02901c53af636e8bca9d770b0c79d4d618ff63bd26abc86d1e81353e1cd8d0a97470e5c5d14c3d90da30f267dc04719f5353601a8d4e9a5f00d46a64c238086355a261c047098512b601a84ac80ab) (q (ReplayFast.packedGroup 6 0xe3c59e8b4b1002273c4e68cc9199a257c630883b106e3e241828b409f131df48338f88860b298454e8a1d143e2a7c1c782031cba41041ef83b1168a404c414860f0e5617d43f486a6857f0afc5a58b5b17221fec327909a857f0afc7d8864f167a0c145ac50978ff6202436b8b5316ae11c63c38bb4860b1fec327909c857f27dc4c489f112be27cc19583ad212e2d2451c8a7d15722d642c686110c9e235c2e985f50be619f409f8145028613bc8528b73057e2e1483387591052209c3938191058a0be432182a10a76078c36342bf88e227c44af89f91ac61a3c27884f30df221e443b8895175a0f840ff8305057d429623886810d0a21e400788c912aa071c33d8517213f151427c5097a12e193c84f8b3ca147163c2c88876a143173c595509f8ff642762e99017159d425e3fd90972137174c84cc80d074e418456a5097a0c22d0a740cae71d0240c62e88af49d032b9c3fd880d074e174c5624a239d02288c5b48a27154e2bac5af8b0304060cac8188b67071e20044e7902716c61a0471a5031954e289c3fd880d2062409c5b1503186fe0cac575820316d61a0471a891313e23ec420d83771bef192c0808cc2944737dc5118a1315262c3c5809031204e2c22818c64f15c240c45868ffd1526284c4e68c611b8a32145855095a106258482cc59510f940c632787fb101a40c41bf89f31bfa413620d8ff9046a2c1a511cdf7209a288c82c50938d522eb42938bd4a09733341a980d512be16d471a860f0fd217d2551c74f00ca26b2511d04b0c9e288c5518b5b204e2d52825d06120962dfa82cd04d15ee2a3c507902715e141366fb8e8120b22bb4574864f209a2bd43fd880d21262bba74bc72d0af23a5a849c37f0ff61a041958791106e27cc6fe8df90d9a12cc2e5810120a541368268aeea1230a1c4564c639ff620046318fb0a09b193c82650599bee3a0482c5085a0c22dfa820c2030d020e3c40089cf139a33246668c610d4e410472e505986564164842864b0c9e2d445ac868104061fec2e2880d09660dfc71a899b1b5a2d4a842d08513e23ec2847caad14e223e2846c30d04b9421682c908520c242341bf8cff16f942361018681065638d2842d06116d941661958599071e41643278b5114422a8434082031002273c6648ccd12c21a9c354834f06a602ec39b873908ce0f8c4688894a0b30e3c1958801139e273463088370f222db43409029840638d2713c5db165d37de7408b11172a2be45bb8e27172640a43fd880d06fe202419582030d0238d44cd8df716761b8c5c78b810efe380a6fbc7fb1702080c195880d06fe1a0471a88e7202e37dc56f4e35999233343548e3506a5389e1958b7715f2080c1c78801139e33246668353205203543408e270d513a0682c8e81210a2dac5348b69144a2a945138aa715d62d3c5b38b0320b60e3c32b865921172d8c40089cf13aa41ec5b050859d024164842864f14462ba45518b0116b62d641c7905b16aa2d4c3c89089900235666ac89cca10f176c59550859d0241645218b9314822a145608ac315f22e545ae8b1120b60e3c326865117122e0440089cf20f62752841c68d2103164c4b0507b97f20cac34389610b2a164c83d86cf0f2a229443e828703f2077a83dc233045e2eba740d0591d02290c5c98b6b15862e542ed907b167541f62ed8b3a9d0341647408b69144e2a9c5758b671606416c1c78b6316c241e63c88cca9d0341647408b0f15ee2e441c78b7f1002273463088370f0e1e445c68b870d261d4474c904f8bb62ce2740ce8114262a4c586905b16122c1c826c791207b3ffc41b4e81a0f240f474089f3196e4134827507b894a16c431e8ef118de41de3b78828a09b3b9c83e84a5189616c4778876f0d920b3c4144e81906e41343be87910ec63a043ee87df064241ec7759076a07b41e481e89f3196e3ff4827d06115e940f641b904d0f221b6481e85db209d41ee3498a33190941e683c8ee706562df45778aaf20f6176c1c789f316623dcc25285b10b6e3bc406a876f06a607d4364507f8d8a1b041688220a0f728bc5578c85209941de7788d5520ed41e683c89f3196e41ea83ec801071e3f8283dcb7d20722bba83cd03d0bb6413436c8b30a0ef31bc418507587c207fc1a750719e0624da82cd05916b62da45878af7172a2dfc3279060a0b31fec40486dd0dae203477390590c9617142599071074e3eba838d0750c9e2a9c5b28b6120b61e1c8388b62a0eb2a8c5ab8b530f0e416c5aa90718d0e1b34836cbf913ea2ed282dc75920da3bc441350598ff6202436b8ee720b22c445708a93160e41344f98df9204e378c5845059a0b241c45b550598ff6202436e880d20b22cec2ee83a715bd41663fd880d10121b7482d9058a0e716542c98143175d416e8308ae5202e17745625059a0b2177482d507195d641845b0506f970615e4599506d8ede1a4c41482cf058a1b1c3908727093e15946a9506b92962252834c6d720b215e45bd504d906e41346e2879116f5419e34987590e3e209c4148c0d20c541963498759104e20a4360853b20c7064432150619f62106c1c082351bfe3fe282fc6d70d85417620d8be6a0b70e9c56a50598dba2cc282bc3a7102541561c08be6a0a7106c1bb4c478d0e1e44623505193e220da827cb3314362a6c813504da0961e1c5c18ab7146e) (ReplayFast.packedGroup 6 0x27cc4c28f7321a942f641483df1cba42f448350e1877204dc3034a3783ea080c8668829104e102c4438be1006a28ac74e8a370f0e28ba86fc06f21122b62866d0df219a2aac7558759156e1e0455950df94561d643b18a330f0228da866d0dd1a8e35245de909996e21e045b74d9f8d46426432a8d9f219a2ed286cc6dd1011433619589f313ea3dcc7518c4f172e3e2472e83df105620a4443863b21be436486650df93e63dcc72e83df10521cac4c2832b21ab43541a94d9f976a1a8c0ff82030056426432a864b065627cc4f889f51ee6247c7518b9721ae436486e90cd110e20ac1ef8607026e367c1dc50dd8c76351286cc72b13fa28145158763219628da86bc829104e0f7c205888706a22f84868c0df219f3a0450550998d460cac41b89f31ee63e2486890cf21320d4a867c41f106e27cc19589f1123e37f486c90cf21ae20aa867c203106e27cc4fa8ea31bf2221c31d872b21ba351c3b1802f006a433a86ec72b145635245de8b7116de1f041258d9d16d9436620f90d8a1b715dc33d50d993e2247c4f98dfd065620a486bc3df0772434e0cf8376a1a31a8c41b89f31ee60cac86883df06a2426606f87fb21314346351883713e63dcc5cb832b189e20ac41488870c76434c1a9872b13e6261486890d58b561ab2869c9f31ee62e5c1958c4f0406434639589f51d464334017803514561d8c867ca370b9e1efc50d856f0dba13b2866c72b19c6351c5368aa916e2432e3e087bf060e3faa7d5c58f0d1a235a351c7fb1a363eac35150898ff617242e2810b02120574306856108f214447e28bbd1b7b1a6c14a87208d472ed45078a8f1b7a192c77b8be10552351c576863918de20a43b08af10d021cac4f989851ee61a9c5cb86a29b7b36f47d5ca0f151e35245798781211136f641b89f51d4627c448f8a0f151e0cac6de82a907c22f844138fab0e560aac14087c115e21d4c5794dbd9a3e36f2844d02515e136f641b89f31ee6283c5478b970d4639741ef882b105218ec5de8ce31a8e2bc45798dbd15d92e5e19583e301c20d42351c9f51d4627cc195896d14a2283c5068a8f151a351c6a48aed15e607f483388951132428c46b86830d021a8c43e8af101b6404c30785ac94470afc5118b9721122e52863c1b108b542c600d8017008942268588af717220e3c40089cd17860cac8448835218d43261a8816b0771431e57b8b91071e43161ba823516fd430e025825aa1132bdc5c8838f211143062ef8adca1632e448588af6a17b31847d850b9816e0522827c4a5209d424e349875d0d8d32be3c88b7e972f2e5c5218ac315f22d345c98635071e20ac1ef90bf1a8e2dda5cbcb97195e2d22833c7410aee1efa77cc2030cfe372c3ce90929b8f071c33d4caf95ce0e3c50f8a9f20ce192c4008ef7139e2f84664840b1a8e20a45a0872b0ec2080c8544b978c6a3a1c6578b97071e2aec81b8ef71a8e35243258b731716080c6de4b97995e18d4415882705a60f7c74383ad2172371c3258ef90c0e1814035809115762e5c85f85b915561d644ce4dc7995e18d441583df104e3a1c85e90bf2182351c3ac87631b8e2aca860c6351d0e2aac8138d4916de37145b850bf8406349472e50bd8c6a3a1c55d90371a9237145c550bb84061ab285cc63510560f7c19590b5a16a27ca657c6351056209c74383ad151e3bdc2068c6f181a14f43058caf0b7142d67b9903386a2408e06a85b494470afc5118b4b15ee2e541c090230c9638846618101216a40cc5ba86d7216f2e342388b7ea0670e04195820308360ddc48990331c6942d619589f31bfa414a845cb8d210b1e1c5bf5023a10a2bda318c06512f618c2511c3ad14462b0c8028b4c9447288c54f8a1f15ce347c811908aa1670b946535023953e287c833864b1dee18ec31c90b313e6408c5de8ce3168a42b45a35023943e2a7c8114ef790563bdc41350b38406287c54f89851ee639741ef882910561cac31d8bbd215336ec5a25067943e2a7c833908b9a8e2d02833ca1f153e080c6a48b471b7a2d14812d0130c7218ec8124a2386560eb431a882b104e0b4c802806b0b6a288c5cb8d7ca017158c4ce50058c6a20ac41382d31d0e3be4650818d00f230343058caf81923eea650c6350b69288e16983df1d0e1fec2da85b1101a03540c6853d06fe01e41a88d9f19410afe51182bf15fe2c0c65785d1161932be5818aff0d1f1fec2e9880d074e2b1a15fca23057e2da4575900b16ce0e3c6928b3f15d62d3c8028b5f071e2a945128a6916d60cac85986570cb21a3c1a883df1892422a347cb4f0cb2195c59f8aeb200a2d7c1c7858d154a2894534832b01b632bc4f98801139e25843478b6320ce1df441c8b61083a1a243458bae8d1f196432b90830d1e21e48548baca1672bac5b590b19f6242be1c78cb2a15310743cc8838a00b0e3c2c6832b200a2002805ca23057e2cfc5a7858d0ff6402c5af8e8121522b42856c7811769402e575832b2156241c8058de6a157080c68f87fb06560d4c06f901715a142a62eb88090dba2cb2853c6d7060b2d843c38b64857f288c15f8b4d060a42962e88b92860b0c145a6509d8ba62b7a84dc3030f893a063fd9016860b1fec2e9901715bd0afe5118e81057e0c1432790758ba22cf2820c38f1f130cac83a43058ba20c122d2c3530fd2169435443059d02))))) (q (q (q (ReplayFast.packedGroup 6 0xb8c88a40078b52179415f800715d6106c1c08c53954a2894534832b07ca314c4f289df1ee624746308351077220e441d8ca902d602dc88181a3194d314e19583e51cd620642948c53225a05bc0bc83b9225f0d447b98920a25b18bc441897892f738fc1f28aa5144a0cac735881912f6443e0bc90b39a4a0d424bdc5290c5e25ec0328d251f11001e2d485e5057e106c003910f216544a600c8972a21f0dfc7fd8cff15e942ce5068a8d06560f9486490b3107627cc4f88f731906247c72e83511cd60ee41db82ad03a602dc3138899113a220c46e88f7118608240a48d8d010a0a2a859d0c914a22a3419583e50caa194c89589e513be3dcc48e8c6106a20ee41db8839016e42ca808c32b139e2734666891f18c239741db883905764042003c381000d231600c89c4800f44a42f2832b07ca432485a89e513be3dcc48e8c61189e39747c4835107720edc41c883b03f202dc17286550292230446188b311ea039414587910dfe235c4628007155a449285ac32b07ca39ac307912b216a20ea864c32b07ca4322869c5e506560f9489685e506560f94735860f0c4e443c895883b13e627c47b98dfd123e313c1dc90d321fd44b64f289df1ee624746308c4f1cba3e241a883b9076e20e441d81f9016e0b9432a81491182230c45988f501ca0a2c37f88d7118a001c89285df157144ae3368e6aa2534484870c38106560f9487090c99eee27944ef8f73123a4322870ca9d143a179419583e521c220ec4f989f11ee637f4641891f06ee39ac1dc819f0c4e43fa870ca61153a28742f2832b2246320c87051279eee33847b551258ca6195419583e5224627944ef8f73123a31841a883b9076e20e406b90b2a247194c32a832b07ca39ac40c862718a62f5444e8bad1356448c41c89f313e23dcc48f90ff0771448e19583e50f320b943c783b70e9a24847b98a5a98a70cac629502ba0560392890ca9d143a17945a4838f1002447e19583e5139e27346418ccd123e31847358f77077220ec313865521fd447637a8fb6a23703541aa51199752206288bc6930d8d40ee81d8b84a22b1bec1455113894a1b22888c5b51691443e1f28ab9153a42fc55485db22162a62886cf9b221712942d851099cba3e24883c1f91791441624f85b0a1ff0cac7c48351110602dc87cc8c3029143a6004800d0b2d16a615f85a916d62be4408c81121ab0e3c1c690d5172520463118e6b13ca3dcc19583e50ba20d445c980df21a916a615f841b10222bac86f90f921d20cac1f290ff107627cc4f88f7319060d442d48e6aa1ff0cac1f281a307722484875cf7321d60d4287cd0df15d6179487f90e9154a289419583e5220643e441c51038f3a2d8287fd0df15d62a945128a690bca43fc874c38d21d1440644e88f7051543fe19583e521fa32a487cc9f313e23dcc641891f172e3e2473583b90c5643e445e8894a1fb0cac1f2889b1142230c87e8e6b103218ac316889518a73e241588c53120d43f619589e513be3dcc48e90f90771437e575832b07ca2d9c1c790bf16be2ecc4e789cd1906247c6308819076e20e439586f704fe1df486f872116c520462f2832b07ca188c73589e513be3dcc48e8c6107720edc41c883b05ca195432990310b9e43f45468a5115ca226c3fd88c321f20dfc57788110f0e1b8c57950fd93ca17941f2838105ca3dcc1958e5d1f120d4487c81f90b3e230c46b88f521f71bfc14550318ca6195481886231cd627947b985e507ca174453e8ab9175a22fc1c090f986562e5c1a880db02911a8e5fc88d48d1f0e3c19583e5139e27346418ccd123e39ac40c90411cba2e5c1a8852903f2036c2d18895113221f46f388bd11de1a340a4828b07790afe1d682bf0d462a4c587868f200a2bfa347cb0321de1a3c58650f78d022c2287acb090f022c2a879cb0b0f0e2c1a878c82b10521dbc5f050ef8ba22c0a876c79d160d42ae342868310f11a8e15f83ad0d462da455390ab200a2cfa855cb6b21562baa875c0df21d33a0456850df8d262d844bfc79116c5196e455897f0cb542ae5538a271a8e2d7c10190df1a8640943958b630d021a9c4cb890f2155437e5b3838f10022734630841b10722a9c5138d49204a288e5b2878116c51a8e51186a321be174c56e50e78b1e164443c50e58d261b0a871c1e9054143863fd90d6a1bf17447408b90a1af244c4f883771076040463b46a394461a8c15f4df3809a0962351c6a315f217445c98df3071a43567408adea17b0dd411a8b809be72be42e88b93065637ca6d7cde71b5d37ce5618a431a8e43747408d4316ee2b7c3958bbd0406037c5c483530d022f02351c6a320620e0435190310ba237ca755c0a3014e09726f9c41b1be63aac19590bd10722aec51d8d49219b2df43c38b8aa17b27cc4f88f7306a6167c6ae8960a1130b7c1748254a0230b9447c4eab840617446f9446988d225826f9ca3b1576351c5b94d9f86ee3dc48088106946f0f7c41546a38d460e043518d9f146e42f432586550ca620d486690891d5637ca844c32b075a422441583df1cba241c48e90e0a113422474085d31415422686e8d490ba62f8431c877d21be1e0431c8be1177a422456b50cd865620a441390d707be102c443890717c22f0c48e89fd140a0ee41db82e5113622ec1bb80bd0ba6041a85ed0bd219a42f47d8872b0656) (ReplayFast.packedGroup 6 0xee405b8107190e44f2893cc8321ad449618487470f81447e3a287be91eb1954327887107ca0cac1c69127223e106c89589e513be3dcc48e8351186e3e241dc83b701ae07e40a488c311ea318441c878f0f020a2a890c0a70f89447e195838d224e193c53c8a35156a106c89250df8c2a39aa85acc631f6227c4641841b070242d27f5c0a91fd5423e516908e98c71a3c0038c6310da2bda869c5cf167143161158cd8a10b15e43c387bea08f250c25c50398af21f12818d085106d404633e8c3e994f156c2c44c638d1e0cac003841b18c6329c4f98dfd070243126a0cf030971329e41c908510e22e32631c68f10da001a5e2cfbb0c152ece62a8b7492f7177459c4691a2c21812347c6910d1e2bd41c0897a93571d44360497b96ce0f94195897b08362d246a086231cd6277c48e8c6107720edc41c9011107525ee5b38af5178a43ac5ac468f8d22318c5348a25154a2bac1c789ab0bca25ec59f8bb321be107c20e868e935726ac653497b8b320e3c2f2897aa0230b948184c639ff632cc3488c6314a22834546841b107632a432a880121920f944e78c831cd62064313901098c71a442e88c630836450c8908b3c98c71a447d8864f178a106c4008a211542447a5e2c41b2192166420d90d28d231a444f98cb7178a411c5754bc58d222f146318af5070240e28adc57309f1452e36390af93de1c9a81cc69113e62f146318af51bfa0cac20d915a98c727cc65b903922952f1619583ad178a457434889f3196e42bc34889f3178a193c3258f7306560eb46318ffb22ae2ba28b1c61722c545b65c2868116e5313662686cca15f40e457b4c63a15e1a425e2cc63178a2bd2830c5290c612f168308b7c8d231a445e28aeaa2d715d439887be978b2d9c1c7841b178a2d828b4c69b0fed459e69285b4a2cb08d45b04d95871e42fc85d83df1b29458e09f85f48d231a447d85161836e182a6e3cfeb1b8d457e0e3889b119934960c080c901f51a46348832b075a34948aecaf51722106c3278b590c960e048ab89071786456e1ba823516f945662bc87bf0f8a0adc1854d258d22349457b838f16fe417620d8bc5846a20045e28ff89a4b193c325832b075a41745748ffb1a4a455a82ec38f1002192c19583ad139e27346668bc322ae41745a951578c6a3a1c2d885b50c0e181406a81810192057423a852f06a2026c04683df0a222ef4417514d86564532348c69116d2001c5da886f060945563c38b609dff3bfc41b514f8eb220ba8a6c3e31959204623c856109851a460038fb1229a453c3298655065620445a58a9d14c22d241c7841b176a20044e789cd199a2f0c6cf83771ff23dc44378009001602d405f8235175a2d1c1a989610f02080c34848118ba22e444088bb4a2a71d64363515186161f0a8a7c5d30bbe2d226bfc32b07c635fa8a6caf52297174457351478f0e2bba866c9d517f21b4a408c86f21990afe3c38b7c800f001c5888ae1228e0afc4f98dfd102144d61f3881905620eda826c41f083a2eb2408c7fb101a0dfc82642bf800e0afc5889147160644d440850978e962772829c33120a5204620d8fb1176a204464187fb1a36425a8a4c5df158d451e0039123a2462c4289ac66d1f61448e5868ae11ff60cc420d8b07178f08d45e38800a1db193c7d848119036205c1f383e9102143562968586a12f1fec19890d694bf2a4c00b801b00322632408cb030ff6194c32a872b15222954508877d21da2eb45ea87490e8a1cec5828b0b16121b5c3498a5f0fed001e15f8007212e2be486a8af910222d347ec8e6b13ca37f47b98b6b06560f941a88a5b01aa2ddc8988b93226a2b7c2ee8b3b22131b74710481190222daa84bc007057e44241c090969ec3188c7b05097800e0afc84b910995d62ba4875c41b2285425e003832b057e0f9484b8b4f083643ac483890f123a31844f583b9107617a473550eb8836329c8758b3f06560f941a88a5b01aa2d7c89d89df18c220e48538e20a1fb1a245b050eb969e0cac1f2861b1cd643ac4f24ca7969e2d9c71f83e5065639ac40089cf139a247c63083b90bd220ea4d5cb671a4a2d9c71f83e51cba07e419583511f122d9c85f8b4f083a107c5528a2514d20eb44f18e6b0a5218845ea889d175a23dc4d586571a46329c88490830e9a1e346654ca7923e329a84bc007057e106c864914314422994550911f10022d6484b8907121e31844f591231075425e8a190fd14b62d448a190b513be318484b5145894a16da87ec32b07ca106c8a18a2114ca2a8459e86231cd6277c48e8c61076e20e441d8ca905ca195487e51438c2a193c73591419a2e20ea6a0c6231cd6277c63085d11a8220ea89fc4f912aa0194522800e8b5338fc7354007800e2be486a85a8a27b067c05e8148a27739ac881c60f0b6916a62d48007169a2be45b5832b057e0f948988b93220627947b98dfd06a2296c06a8b77226a2b7c06a8b4d0b6e12947d6513595f216dc2528055074e04c45c081011c25440e5a68af922622e4c1f28e6b220624345f49134a27308d43695135969a3a0489a8adea26f0b7412d51358c1e3eb42d8848122162ddc6eb8b80a207183c8815131969a0cac1f290bf16ee44c44f28f7306a244ce06a90498bb641242db513187ca42fc5bb8b4d1cd6183c2ed910b1675440e1959032994f02dc05d83bd12c2)) (q (ReplayFast.packedGroup 6 0x17128dec3991a1546ee4338e80a37306cc08751b78aa646d60d48baca3670ddc1738378a363035c1978350992b16d42db81911929309e7f38c26a35f1b848d6c04f09d12f463438bd09f931fd47e451ab8032006c02151a98cae33ca8d3c5cb0ace33ea8d2c56919f5468e24085b0a1531cac3a990a8a34316342fa519f818e03ea8cec77d1995466e19087e2a333074c156828aa32f45ec4f341d783ae082237bc92113e61bda8cac68911ad464e1658324a3231cfc3df46f7876e1bdc41c518f85160b5c3db518d93be24d42f9518b924627aa8c4c145027e03928c3c4d708e612aa746c2031d1946162c68c46a30720dc6e2878716f146066c2917f99e237128becbe911a945ee75187bea2f3080c12c51778baa2d0a890c0a9224145d659985d5168945ce3c7883899171db46455171891a3612755ceab04062aa28b7c5e115ad3bfe6308efea2c317545a3515d936e1efa8abc781107144c64508891009940c64e68c612061448e2bd806512b90afe15f8836a22b0e3c6914007800e448c4389123049e2c445708b0b2262192c88a5155a25e451c44a86270e8a205a8a3c62922670fa440d51158ff617142598b070f0e106c88a5131849e448c5888ae1226220ec4f98dfd1bf243cc3fd8b07046a1b4c36784b30fd6172c080837ca263093c20d8b10a25f0f9c895c7471031369666c873f1b4a30aa891c24f2245449e12d825905660c3288dc73d1031445641c89f31bf244e2881c5d115fd42fe11a8ff8a17b1a2c11786ce9c6316c46b6c475121b14bc255472388e22c1a26ac5db15f9093e00385e909aa2be41c0824e8bd738c433d424f95f22dac1278b770406296c486890f17d227ac735860f0c462d342d8848118aa2e02127caf90bd62e4c1f28ac316d6290c195824f120e243c5e189eb1cd620643078fd90c461cac5a6910b167616d42ee85b115be1fec24f84a701d603d44e180790d2e085436186d7171e2e043978b89052a1c9c28584c3046a1c8a127caf90bd62e4c1f28b6b0656093c5a68d6d15be173c59d8949874e3af2127c3e506560d4406a8c3715f217ac5c98b6b228a2cec85e864b0ce619b42db8e6b090227943fd8cc31bfa252412785c4a17b2be41f2832b06a203548a280550bd62e4c1f2832b06a203548a28b3b16d621c45c785790bba440c56f8e6b074e04d44f4907b838241864c4867a8bd72dac1c785d1226113562f48007172a21b42f5424f8966040426a824f06f1412e31a85b0a083173c59d45eb8bd22dac5c985eb1b8f17445a64d958aee149c3df45eb8bd22e54003886f0bd5318e5b5863120f917ae2f585e917262be41c78801139a2f0c19590bc919703542dc46f9894a41f22f5c5e917262e3c2f581a90c962be41c78801139e33344e68bc313aa23ac5ca8ac1150a29045b5832b075a1be44658b5d0c9a105c45288930bb62cec0268b8120f608d45c4837904b204040fa82030b922ddc3f884a522a5232e32591568df317a447a8b928d1f07d45f945eb8bd22be41c78801139e33345b5832b0bd642fc1a8913316ed17ae2f48af9071e20044e78ccd2082275c4c4895f172a2b045428a4116d60cac1f183b111ea17ac2ed8b3b0d1e2ddc252863116ba17d42ca85930b6e03541a981f9082e106443e88cb1b8d1a3e666820306a60354650904b16b918c631a910a8bd717a41f183df15f20e3c40089cf199a41044ea8ea3199227342cc8b9515822a145208b6b0c1e318c2f58b89229e20bc5bb872b0406419c6ca87bf0d4e22642bc8683127612422f5c3af07620f8c4d2832b0c621a3c2f58de70df210648654631a0c218c428d870498c717a447a83b107c60f7c57c838f1002273c6669041139a257c6648599158229045b5832b18c62ddc1018353222a184c44c806511662554072800b0b2a379c2fd86810aa213e288ad0610c62149485d4c6385d6183c5ca8ac1150a29045b5914f17121e0c631861317aa43f620c8bac98c7183c56f8b950b322b0c5608a41148618c428a882f0ede01e4629c0f50b6923d62ef8b6a8d1f26944af85fb0fd21c222f4c0070d1e21c447a80070d1e21b45b48aeb16ca106c2f48c5322aa20e2629cb3f07ca2a94512832b13e627c47b98c83123e39ac40c83b9076e44d430d862b0c5a1cac397873f04fe2d3c441889d16c62d7c46188f70d262f343938505219207d41aa80db0b46052446b808503bb077488a45e98702318c2cc83e50656314c3fd85e9224e39aa2f4c32b0c1e17a42da83b901aa44ba631c59907ca2a945128a69065620ec4f989f11906247c7358819226a0ee41db874502de44b444a81450bda235c0ee90fd10ed23d6347800718c623d488d8ae70c4639ac4ef8c61083620e48a3912aa23723d4631868f000e106c88d912b90e22bca88dd1432236451c41c511b941a2a341f2832b13e627c47b98c83123e39ac7bb881907720edc89a860f0c4e1cbc39f88991106227446e88c311ee446c0a48009016e08241aa511b810a0a2c2da81d322354386481830b0f8923d6631868f11ea106c19590e10c4639ac64187fb0702435a870d14321c22cf2864c6c30d8e1b742544ce199c239aa6b6c38d1ad942d66708350990f12dc3694c358f3612dc61a8cf291eb1a3c6318007216a195432783e5065623d420d8381225643244f289df1ee637f448e835106ee) (q (ReplayFast.packedGroup 6 0x19a421780990136246400a801300222164434802312fa091c3da809f1a1a28aa04fc7ed0fd227f400a8013004a00444318867144e27244e2873f192e283c04f898d070a200473291e3139e27544e6862919063a8c5e18da50f823d2c7f5409f923200c40178033072e0d8c226827280df1df404f809d0f560be421687af13c201bc00a8011002625f40388511109a281a69ac6cd14372fe469a484d802a004c008923314dd01be51980150022004c4be806f109a1fc48df80150022004c4be8023247e1a1c7d28ba6909b0054008801312fa01bc51991bf0046494c4268035002a004c00880330d8a286c91fd23f1475286e91e8a0f0dc2493450d5253802a0044009897d00de49124f0c09f085a00543d780130d3a24644f087f6a467005400980110b1a48ca64bc2350712325c40049e190822134922409f8efa00540098011013e1ea42b585650f5a25f450389e0a4a310ac927c3f907a949362ed8a269f4b24641bf83851f4a284a91fcc89247d492e1cd8368a4631efc26586cca37f005400980110662492c215897080df28cc343801500260044011806f006a01c401988631092289c4e4877724961b2491e88d7141e26e43708eef1435281e5198687002a004c008802300de00d40388033140e218c51389c90eee491c364888f13ca279c6fc8ea30d9e3bbc91889b0940f1ff450349e1813e15ac4f08a3b0ff2219c50349e1813e1eb45198015002600443d4802314561cb412385650ad61df48df89e0a497246400a801300220cc41948971142649261f983d493c300bc00a8013002200cc92288631392491c732881706fe0e244f38a0f1d4627841395247802a004c008860f0c0a2a1a922c7fd10b146fe04f856b1092213c503ca07237d490e181924186fe09ca91fc973247b1dfc3438c7a9ecf3d9c515523b85e60c927b6c41f1ed935464318d50a4733d2c3e252378f1a194c41b523587463f52919c65f12cd48c600a801300221b84906897ca45f10847b88838a45b0a74390522b802a004c008860f0c463a1c4e552298ba229ba913d09509ed246600a801300222464912c9c5244700d401885b7143e17445135221840636fe6df88009dcf06f40db83d894df3b9c4e54a0b8f5610b442b491994161fcc48c8c0f1485246648c8a130672285c0088013002a282c537840913920f7c7738a1f144e188c40d89df123a3184038806d0c923ec477e864b0c9e04dc3038966a43312342bc8bb51ca627cc3a189851bf2235c3548f27214623641034a0b92320e6c5094919802a004c0088919139221b450552058d061a1443b4a0b8fe620247738a0b2442286a868c3a91019282e0088013002a24644e487f30dba1ba44068a2b12e625f41018a0b132e372c39592051051282e1bf8ee7143e0c9c48790d106a524667738a1f064e005400980111232282c90c89b10dba1ba43718a2b12e625f401182030cde1cfc6158a43132e243c1a9886721a1488650f85d7219d487e61185caa43b1e1c785521590ae482e3348667085a027a505c37f12321fcc00a8013002220349058a0b0702283c8dd88710dbe290c909d2150045482e1c6920b141e1b7c515520b802a004c008920a9dd7484c01149198fea3bac5158ee7143e1fcc01a802f002a004c008921d09d2203c259897d1232037c1d38a0a923319fc00a801300220e9448c8972a43b486450d521b874e203a90ccee7143e485e2e78a2694ef29dc1a852159456484e337897ca42304dc77e520f806a00bc03884e9194e13b2906c23512e535de2158d76a417219c4388a43145f008c3378a2ea413379c4ef52078ac6182a902c013002210241fc8342a407130c2e652018fe620328ffc2051b7547f63ae875b00f147ee07b8366a3f301d40398778a3ef1b8c27651f5881e104403c4c2f9052209c2078411185d349e41488270d86064469351f382a6182a8f8c9e5103147be4f291ed930a1a928f5c2c707b547a61eb82c507b9479e194867f1b9608d44c78c3117861b3c1bc91e586ea069449751e38f7e478662e880098fb08d463e51df85c2076414451dd9c9e0f6c17b8f7aa3b7087436151d98cfa475e8d186a4a3ab33244db517d8d0245f474651d3930a3dcc35387eb069d474628c8490a39f45f435251cb843a1d743ad836506d2063403c51c1954e006400b89c69b4b0fac4d1c74b10312456342832d12c119be39f867f0f0e369441b89150d9a3a944d1899b1bf200b42928cc9190626e4615881922421efc0bd82b900ca152c337895d09a215ea48ac7871b4a20dc33f873f122a154c8e089b9136e261464186a5102e118c82385251272169c24851c5807e47128e0c7871b4a20dc2a98915007e20e48e081a90cfe1cfc89087bf114222ac4ac894723961a945f489e7102e4736290866f0af5472e2a991c788c612e26d2c7870cfe1cfc4f989f113ea26146fc8c831d4630ac3528ce719b2369440b881922421f0415c852505b605ec43d4d7591fe0c2a48ac7870cfe1cfc6ba883713e627d44c28ea3122a1a926bac7871aea1e1c39f91c72393132c3df51c7807e1e1c33f873f137226dc4da89851906318461586a519ce205c40c88390572122c0bd91c1238b2f548db4d758cfe1cfc89089b9136e261464186a51aea205c2408a9d2387183c2d851c18f0e1cfc17382dd19b2385c3e051bf9aa2) (ReplayFast.packedGroup 6 0x10240c5882aa49b102491f8456a44f489c4e2524b8ed620a2921c18708b53ed67da923f873627141cc9227a12a262a912c18b039946d60c2815ea12b177c4e34fb592ca21bc2048fb506460c84414801119c61d8c7c8818f10553ed6008886f0812331c22f4f23870a0ca45fecbfd10013b261cb8ec8979f15248da44d1804626f43c0872b006e258c499869f0d021dc42688dc5107206a45e7880123c6273c4ea854b1992269475186a70d4a1c0460d87c103a6147c23282e31156022c5d688a512aa23dc43c84f718260cdc84a4bcf937a1e0441c841b070a25c44c6833907f22f3a268c011008e01044f989f5130a3a8c35287bf0902134479149678022311c6a989bd0e56024c023804112ca0c9c19c897108363ed46458ce302ba48944bb80230a6614e434087810c1620e44be896713e626146fc88d70d4a36b42c684c913963e5c4d84fb58022311c208882b067225c420d8d53137a1cac022804110de008c77d8781107225f44f989f50d0e325c65b8ea312e620043e0821d2485311e6a989bd0a7e3ed4193833912e2106c912863f0c76272c4e389670b1a193c623897ca44b00444de8045008225946458ce300f225dc01182d1059a1a043c0883912fa27cc64b8cb712e649044004fb58022209429f8d53137a1cac4b2803712c624cc91f8c8b19c601e44bb802305a21a043c0836506fe20048f189cf139a33244d28c611f6a1a9c60d87011b8a20e45e7854b0a3e074c1718465035225c445588a5076a25549134d538022354c4e28965177a10443a980230eb21d84395924b1056218c912524b802225945de923f8c7e48364e585d1138d354e0088965177a10443a9875912ee1d7c3b0872b008e02540208097247e217c415863f17c2063c4e584af0b12259c6a9858d248e0c9c19c8fc90efa25f433f8beb12c226c44cd84e70d9e1ba4906524786ce0dac1cf8222a47f00444b28bbd0ea6008c3b087590e564892914c7f31f8b00447e25225802210444e18093012a48944e2839b10da20ac0c5818f08b20d9c19c8434a44b48a400889c7244a48ce3f98fc4a453273c4e68cc918c248a44b88c05176948a6208833924520e5c111836b031e0604415922b8882327a914c9771a1607d4615897ca44b20042e8837f1fce272a5e7c011012a3dec5e74bc983b208f24eecc2b13ba2f22844c23321121b3a911c201179307ec5e4521783fa0cb41a94ce199c230da90ac6610b91484e32c883aa41f19bc011520b88b211543ed8872a37f1e4441c4683890a1a0c3545153897e139a8a1c86110b13c8e79189b0a2571a24345887ca20f1814867c56b0e3d385e3d6866310b906760cd819d107530163c3897c978321743e5885894df385c3e24a438cfa1b3c1ea8c05133528ee1978960945f183c40b4a2b8d26454a513c3330b22258250fc3ff06d5246630d881a818b10c41ea407181b6031201ac3df07ad00ce2df84e480632374104402f8aa61b32012c29d0e51005614e843107b9004e0ff9106802301c40088013002a00944e49223147621b46ab80331a9e263401a80311d02262c2db83830e560ca448c80150026004450f80df0ff6203440487f7074a1abc33e89731456080c5e08352804b004c008801514de488c51d8025148600540088013242e26c40178a2b145e262c2e98a26805f1fec01a802f00661b7486786c8a1ff1fc440450cf89da20243ea920e945f0e9c00a8013002228bc7efc8710dc6204a7d2c79711413d9e43788289ceb108c1bb81a710752a1e3a490bb1467149440b4a1787d644aa503c423020a0dda502c72b1c8127f6327883b0bea105409b83d6909b0fc4441892880e301c400a801300224892038c0110026005451380710ba629ba038c0110026005403889c910da433a127c62b102d01c60128a43142e106c1988a0513fa00540098011144e21344c6914307ca093c9158e6b1ab627944ef8f731bfa318448e8f6f19520ee41db82e5175a22fc0388a3b074a1fec5038383219e21c47c79212940f0d441bb816b2279213648c8031002a004c0088033109a0da4036c9c50732177c4c54025804a482c036409f86d210dc1b5406f88ca13da036c0110026005451989c9004a01bc48c806d1cea27147d28f67013e263440089cf1906281c4b890ff1fbe2a1c6ed83d6a1ff197c0124f6780de3b5e3fe88569d0f3b3c1bc4e758ff2219c42b4a3380de009443187fd2429009603787fd004a2152509c7f9101901c600a8013002248a2012c01300220054038898d10ce27147d28801139e27346418ccd123e2f0c0128e74940f289c00a80130022174473589cb0c1e3a1a012c0150026004443189c9144e0ca4502802f004a00cc20a842b0882110c1ba8377142e08ac1f28e6b228e09cc1dc86270c2a25cc0cf90fe80e32464018803306d20dac04f843710b501be0378071142610bc3fe8669013e21624f0c88312520fba04fc919006200cc1b4844906d501c600a8013002201bc04f89e1138a10bc04d803500660ca41c287fd0cd2289c42c886310d227240118801139e27346418071140e2a1c6f38e65102e19f47b34a07923200540098011245639ac4b88159140e1832038c01500e228cc2889247111d283e3328604940f1c6c1ee49e1885e1fe44338ed6909b2464018803324950d8e2e889c4813f1df403781950ffa)))) (q (q (ReplayFast.packedGroup 6 0x35a26b9caa7011a023c048865f2042185423b84810fe201ac6b986b115564a9c25584d70b6a172c06389650d362acc39a8d671f6d35ce05880af0fc2211c3f349998c36205a21bcaaf086e38546b98ab713322aac21b866f254526664438999153e16c423b85b50fe2024434b910b098625946ecc0c70b9535ce4388436933302c4055806b0b3226649538d73156e47dc7128aa69ae7266455584371bb235cc54d8e8b155d4aa6311888e9d172a9c33e8d6b254a2afc3c3885f158535ce035859913324a9c5558437110e35cc70ac867158535ce6b98e8b17f227d470a52a788ee12ba745c0b101563a2c2724d738fe2023c046809100d6192c55385c50b92193c6b9847b20421444303869b019a25926ecc999155610dc39f92a293331a4c5598aaf0d2a10dc3f880b1015e02ac04780911bb22adc43588650dae2afc56187b90fc22a9c3c8872b0d6a188c8fb88170986277c63089989bb33764553501182b6182a6ecc69315664a9c55f84371bb22abc3bf80b10156188c688888f153627942758df920214a9e43684369bb33764951c86d157d4a7e6fc8e029bb31b7454d8aaf0d262acc6888aa6886f221c3f88809154e10dc34986d70d5e1b743588aaf15662adc4138a9b0b622afc54f8d119dde188c4db8c83111d10de3f8880d06fe2024443808f011a01a4048806b15564a7c9518abf1056209c1ef872b0eea1a641cd8a5f086e2a7c2d885b523b212ac06a89970dd2243c6ec8a8e886f2aac048808f011a1fc4404880d253e2adc44392a3157e209c3958437158637c4034806b0eea0e6c52f8aaf0d322a9c33e80b10156166425792a515361ba42728a8f0966372c6888cdea54b15e424687bf23aa1a92951c43715864a7c55b8aab0cde2aba94fcaa70fe22024443806b253d10de55387f11012221c0358437156e1b5c94fc6e315364a847484d6b8c4635aa6e7c0b1015e1cac39a8dce886f2a9c3f88809110e10dc36e86b115363a462d88e618b9e2a7a21bc7f1101a39845558e91086e2afc3f8880d06fe4a7c1d28a8ea54311dc255529f94f64a7654b8d79815e02b46bc4e91886e2afc3dd87f1101a291c050808f011a01a40338091253a215c7488aaf15561cfc1cd8a5f08260e941d691e7151d4a763f88dcc886f221c41587f1101a209c03487bb00d6202435787750e1610dc42b529b88ee495294cc45d0856104a94bc0af015608ac11a8a8f074a1b9413d42419e6e090294ac0f70b694a4e35487eb06a54a4655f866f156d4a3e3ad849d0e3e15a423f528d86461f7a945c40d17794a261ff8bdca50f1cb4380490d974a2432942cb271bc62c7a941c01f01f94a0614f8726a4f70da41b2818d24f549fe19c836507fb0fec1fe8078a4fb0cec34b836906ca1b0c362818d0a7a49ee1698078a4f30a741ea82ff0e4149de1ed86030e4d45ce16e9172a4eb205c40d874507d22252939c7f307ae0f740c882c500f149c64ab89f6a4df1a5c363526d8a7e064403c50598b264162935c401105149a641588270806338a933cbbd082220aa932c2850e11498e3a48d9aa4c310bc42c525f90de0c8c3f3525d86760cf491446ad805a00ac356474d80ca26b43a6525b90022ffc6c25207a40e181a92cca8b0032006c00b898a985f1dfc5844011802230ba613c011184d47d600891f4a35700448d54c8b8022322a8fec01123f93e060088f80a04f004481351cb8022472a693c0111a4d32560088c949def004477b50f1802243c2812c0112049350e0088d42a16300448584fd380223f4a809c0112025416e008905a9f9f00447e74fed80223fb204ac01101293f360088fcc9117004444540938022024a021c0110085025e0088096808b004402240478022011a7f7c0111fdd331e0088cc693b700444ed4ef180223bc23b9c0110ee52f6e0088bda9f0700447c14ce38022338a642c0111909351e0088d4698df00446374d49802235225f0c01117c130460088c10983f004460f4be380222f8a03cc01100f12ef60088bbc97bf00445ef5257832206141ec51e78702479a7a6cc8312c2205c7bb84670c4e188c7a652558a7a12aa926c1810b6948fe2998510a4671fcc2e54fb58a5e143a623c18302b901b60088c4710c621b44e289c70812024c04a8097246610d4036882f249a19ac71cc0110086011c2e34d538fe617324b3c18f1c72190a268c2c3054101b60368c4710c6270c43689c50812259c1b2801100da311c43189c310da27147da8409012a25946a9896705a20d9c2688977043a322c192818708a948ce008806d188e218c4e1886d138a271c7da840912ca0ce46858367247e20bc6a991dd0302322c919523f80220ce40498965031e49340af83db05863bc491f524d8c6a48fe2e889ca80db311c4e3886d00d9311e0088fb508120254623923f072e0c941668828a47f00446238fb5081202544b28cf51052354c166853f064a01e43ba818f043a0db2919c4d112ed311e204882b002210246238965247e3e047da8829191614fc3ba82d124660d92623c0110812259491f8f81137a493420a8fb5004600dc4b1893306fe0e6c1cb8399138a25cc4c588290e56322c6238977138610ac4b883310d0220044e789d5139a33244b08ea317861a9c35284671ff20ddc12581fb0462041405f87c110fa1e0c452523f8812494c91f845ea4a7) (ReplayFast.packedGroup 6 0x4d2737c5b31586221c9674d1b870a0d42524d2d91a362afc6e78aa714922fa42ef8abb13ce16cc561808f011a024488c83df102e18548108e6f14be0f9494e4e6f8ff2221c7378e92a2334b6468d8abf1b9e44645244dcf8b662b0c39f8dcf156d39ee39f91e69a372a9c2ef8d1b1575352e2da8a9e9a3716cc56192d9110e209c4158d1b07be1cac557808f011a02442048a5f06523b0c54783a514252926557867f0b662b0c5538a49156e39ec6a592d510ca4b4296acabf0b662b0c6e786a69a9739ec5248ab7022216cc561808f011a02444348d4b25aa297c1018a8f0dca1b9c7cc52d58b662b0c5248ab710d22a9c96a92d09b2310dc2868d90a5bf1e8c43492dd8856215a96dc67f23ad352e2d98ac30d3e02c405787e50f46352a524ca4925b32a9c2d98ac310ce4b42524caa714924b462ef8aba9af32a5c1ef8d7894932abc33f8e7b157e1cfc3528ca503ea04442d98ac3011e023404888870ff24b5452f8dcb151e2924968880ca5af0e7c40652d58b662b0c969c7f9199d39ee2d98ac3110e39ec55d885f104e4b3c3958aaf0cfe04442d98ac3011e02340488a5f1b9630ac3528a8f03ea284c9688a498d3e02bc055806700d609dc3748a9b091a2a7c2da8a4901f54b462d98ac30ff2098c4044d1b90be1fe468d52cf90c633d2966c021095d4ac624b85b0a5230ca41bc4e6d891a39363118d689867177455346858d0a074435345b398662aec55385b31c6d392e3ce883905ce4b1a2d9d291139a2f0c4e78ccd19920244047808d1cda297c6198abb154e17444438a9f1c960ca472683a3151e080c1a980d50b66120462a8aae9c9b02bc05680ab026604d408092b11c9a0dda948cc331faf2aec7eb8aa69cdb30cc55d92911cda2a7a4d1c3e7134539b655380ad0156177c736529198663a2c55d4e5799921a92675cceb06f130ce72b8c33153e1a7c55792912599292600f8a48a59b221c033806b0ff616d42d88e81199e12ac94bc01f01f54a46436887125213aa6740810e9caf30cc54f8887155e30f455b866f157e21b43fd8e210b6a16c44068e5709ae172a61ec871184930ce557808f011a02447549297157e30f452f92cd06fe0e941d38a8f151608d4194820318654b36419808f011a4a5c55f886d015e02b422e845f07f210d294bcea9154e023c04680910cde188c55b8871259a0dfc1cd83a5074e297c5478a8b0652080c94b8c339c1230cc96352cd815e02b422e845f082a0f7c965ce4710713aa633f8aa7016202bc3be87871d522adc55f88710fc61f9439586e31ad62a6a964c6e5101d0d5e6668356a58f19fc36752c58e6a1a046c686a707be07d41b252c38c2a35ba960c74311293aa63c38ab710d63aa295fc67f253d4af63fd87f6a57709f413d81e1044d4ae63a98826a56f1e3c3e252b5848e09ca959c72b17ed4ac606a835101ee2a4a541c49f15054abe1508710a55b00740ae52ab8c5a206a951c0ad0156019c09a8133018e03fa920c6c10d8e09ac37951d98f1e3ede21088389e7b085c1b54e93886e181c3fb83391d8d38b60fa82589b6b03f41b545498a92155c3df4d878a1a1812388c7b70e4110de21b8abb0e223ae2625c47b09851c4644387f11bc211dc2da87110d36259406385cb18962aac048808f011a221c2da8de108ee1c4434d896501e2297c33e843715762abc24080eb15160e4440089cf19921aa41018a8f00d2089c03592a1015e02ac25984d71dda08ac13b4711956601ac6258de12542120455580b1015636d427584b3155e1c4455b877f0e5a3a92388cc4b155601ac6f092a1016202ac2758aaf0966120433e8711133633246c386a48e231c4455f867d016202bc6d686cd15861df443087e49b6b2acc62588870b6a01ac6f092a108ee120421b8abb0fe2135c2e585c5018e25940f381ed1d261b9c5478db517d22754400838f072638b45494db59bc212046258aab0e222afc443867d011a024435286a90e56080c4178db5152619ac1ff8f3c9d27312c5558437157602bc0558ab70dda490492d4de1910e16c2625cde1154e10dc55d85db18962a6a6f0c6b1086e2aec4438e928e23221c3884d7382b60f6a388c43715761fc405780ab0e222a9c7db85d10bbe35cc54f8a8b221617142e485b101d62aac55784b308f6135c08f89651c96079c776827d1bc13ede5538437157616d47584f2f8e6a1a9a70fc749102d1c463888fb7153535ce54d8437157601ac2ea85e1153e2a2c2d885b501d611dc950869712c91c466b98ac30c961c445598aa71c3e2adc6f88dc50e5e27c44fa8c831d463cba70fc7111ae602c4057808f0122476455586d92556387a8eccaa70e222acc21b8abb0e6a476421b8abb17d227547ebc5d11002392c54f4711955e35cc5618693155619bc55b86990d3625943f880b1015e2a9c7eb92a30b6216d406480c70c16172c388871709ae1f82951c4371d622aea6b9c437157620546b9872b25463edc54d92ab15562a9c70a881713ca26148ecd1d91d614aae05880ab0db21ad427652a380d201ac3bb86930ef53ede21b8e9e9ae735cc7db51f792b615f27dbc43715763a4e2d88eb89d1717445534e15811e0234048865f204218545534d73811e0234048865f20422a9c6b98ab71c2a10dc7494e158c2a120421b8abb0cfa35a455586b11897312c7584d698e7e)) (q (ReplayFast.packedGroup 6 0x13b434b804f04414bee2b084790a1d4be6010850905454bde1a0833f131946e60d991b892f31cbc584462f8d02363439a8d6f0f321a9c931817b0572220c5ea8979175a195432c862ea5eb054c1ed52f3897e1712978d181161138963738e248b3b167435452ef960a19bc58752ed8ae61efa975c7a910a94ba611592c6a5cf10bc2168a5ea5cb06e406950d58ab24352971c9f117694b8620d833106f94b660038afaa5ab1ebc3d38b0716224b4e3378b0aa5a303040a3513f82d644fa95bc27f0e054a8e2468ea4a53b106c94dc96113e220fa94cce431add4a3e16783d4a05f40bc5844d6598c224d441d88370be60bac2a88d64a50f0cc457d52818a621442911d209102d48865908b1b15c62c7454a8a591cf547fe58d820315c5479e3068605030a05728e8c0730c9146e6066815c9d27019c42c8e9310a946ae03380172355457e8af8b42a36f19fc352515f96c2438e2e98ad4985f2c2c6178b069ec33d8459f861b169d42c608480ff0269415e810860d0c0a061429b8648a043156429685889fdf242c3068605030a14ec3244fd782161722351c6a31c753f2e3338f1d8f5a2152763c7af10ad3ae603380190036005c4e44eb189d213ac29a84ae9d3f34445b74e9383722f6271bc04f04f93896027827a9c3b0bf4034c06700d138567b088169b5b09246d645e9868a17a227dc69909f5383639c91fe8f671fc47f747b180ce060403c46458f6202743d946418c8201d43224dad9066001a66ac02b244530ce1a280068bd320cc2f444fb89f64a3a601c38f24412f3e052915e950711dc5414abf8fea3c7255dc681250d2ade2b58fca95671a1c6d64aab81522f3a553c03f236d2a7e34d9280953711948e841dd85620772545c2f521c51ad635a929a89a3078c2684965819a46e2443c4e90ab613b221bc0670032005c00d897c816303ac069409180ce3352034c0192161019e0338aab00d22a6c0488abb18062a7c55380b1074e3832058c0911576019c55580691d7a2a6a048caa701223ac2057c33106f1024644380691536019c8858aaa811b106c7fc406b867e1fda034ce2500ce2aac034806b1d3e023471b8e1d0d721ddc047c86d1c41023674f8067155602c4057808d0dae21c43f3408d9d3e221c55b808f156602347308abe811b1cbc046408f98662a2c21b808f00d202443db8e150e4207bc4b283410541385670a8e9e9cc321b44134c33954e019c5558e25093e3982545ce9f237630cc5454e9190ce4b4a745d147207d3a1e06b83529cdf45cc95b4e1d80ce2aac39587591c39392600e80fa9c6f019c555872b0ec63872715c77f0f7d389655388871d2138760468abe988b007c0ae4a498dae3112046c08d153e2a9c70e8a491c2b1fec21b87f69be31b5c6f74a4994922aec0468eb895870f9453b4a9781be0e0c1a84a49811a2a7c55380671556292436e8e2494932a9c0468a9f0c46292419c8a97102e277c63087f31c2a2adc1cd880b10ce2b0c6f88bb49c2b1fcc6224a49954e023454f8e0d011a2922705c3831c1102ae24f85b8811b2a9c0338aab01562aec6018a9b011a382c0338aab1bc31b7c05040ab954e02ac71b4a8f8ca633ca055c08d0746019c5558a8f011a02ac108896501d63a4a055caa7011a019c55580af01560e8c13e86e11c55364607b8aaf873a0da2547c0671556127c6f04a4787ca2062501c21d015b0e5c1b240a187522f2a046ca8f154e028450180ad15762abc11a83891002273c4ea89cd190623ac5fc8bc3011a291c36886d31032205c3f58a930c4e18a41bc837517aa06946c887fd1585291e55383891002273463089d511d6273c6418235148e028450187fd1586205c7b788190c4e18a45498bd51b2220dc41c8421236d364652380a10f3a1e6c5d64a9385720ad412a408d815a2aec5578aa7151e0e2440089cd178627545fc89cf190608d421b808f011a024440c88170fee183c30a832720420dd420a8a9315661a1c6ce86cf15861df470a885c952710dc3fb8a9300ce2aac1a0833f220a2592549ca971d8e0f943058d911525373e36983291d0e2682056caa700ce2aac6018a9b151e02b47054d6b90ce2022056c067155602b455b8a138dae16ce4389056815b0244047808d1c92297c0338aab18062a6c55380ad015615e48dd83a7158604cc0808aaf0f0e1efc4dc8dfd06520e0470940678b662b0c03388671425319e33f8d6a94930e9c9514a1380ce292454583a70b662b0c5098066987f319c72e4a5b83c6088a4cfc3ff105d019e2d98ac300ce218c4cf4a379122013412d49ed987e13924cfca491516291c050808f011a024455f8a370e7e296c52f899f06fe0e8c5478a7b23ce2aba4cfca37157e1cfc2d98ac3015e02b44f6842b08aa0f7c4cf8fd693db0244047808d14b6297c51b8abf0e7e2aec54b83e5103227b44f24a5b9576292452d8a8a946f28dc55b4d7984063c8a6a5c29f0e4128de2d98ac310d2019e55d8a49151628dc0338a5b954e17444439295153d019e2d98ac30122023c0468a5f070a2afc5248a8b00ce0e8c5478a5b1a45019e05780ad00d2019c94c845e94b733346418dcf0b662b0c52d8d79103128de55d8091011e02347378a5f070a221c1948801139e333451b8e8b1a9528de048808f011a297c1c2888701aa28dc1a85119803a03fa749c0ad0156) (q (ReplayFast.packedGroup 6 0x4f7c5a654319c322df2a16d42d172950be2e88b42a85b2e4c57c8b771f82300c58854158cba5052a15c2351c3150a61cf936ca84f2dac59d8b8917023ee48ea8eeea82b5054302856126f150965ba8a81157a2dfc57b8b0f19a30ca46685423846a4c4aa10cac1150a2be45bb8b811cf62c42822cb8f16f638645c14fc39f862b5a766cecd2089507e12281f2a83b2e545c38e1916fd5056a0a86bd283a481c25284a707a20f140a9807905aa0c74379541d8cba5054a0dc6bd0d2e0cfc04e80210c0a181c27e83d1095250660f986e10489505690383d1078a3c9427e8153282a01e2a0bc68118055056376820d28270c7416a5411907633c4352540f92163c92a06c3f9105d502e5af94098cde2d82a03c62316bd50161b2836b073a03f2a01cb8d172a2e1c8c08b74a8032d045a68b4523022d1a9ffcb8b27fb17445b253fb9d1a2b9a9fcc90b0c094fde58184d516194fd61948bc6a7e70ca491e53f193aa37d29f7c153031a0f6a84ac18b031e006c00b8041235604b484a9258a7db054c3fd86070cc2005c8e088c5002e17444e585b501ea4fae2ef9258a41f483c4bb53e980f214147e652f587fa4bd29f3c1b903660f729f2c07500ee104a9f1c1351f1e01529f0ca1b258d4f7e2e88b6aa1fb105c87e53dd843a0e5c1b653db8b9617242b38c4aa74700649d146a38d0e1a8a925c40f2495287e19c8a1ea7b3481c4ce860aa7af18d487888270eb2322c0c1818d27ab481c305899d0b714f4e3d287a723554f4624a84e70a5a11fa9e7c07927024e1a9e6c1590c0d4f2e04c809b0f694f262988a9ea78f14ec9c053c58fee0cec19e8046a7871fd41b453c1973203dc2da853b1de247d49dfc21906d94ef608591aaa05b04fc81653b98cd24ee29ddc10901a54ee63338068a76f273c4ea8c831d463ddc50b90caa76b0f94523918b07714ece628882b081a322a9d8c3e51ec94ebe0298272a75b16dc52b80faa7570c5c13953a98a1a1c7a9d3c5d90baa2b2a9d2c2f10fc54e8e00b801b13854e8646e8898a73f1434986539da56e0f529cdc53f00f14e6625385b0a72f320c787539585920c929c9c21706d14e4610f927b0d8d4e3e25f85c699af335c33d538d867a0cec4e1538b8a7e21b49c5845b08ae062c1d38079058e27441ec538b8a7e0b3403c818524ae0f5c176833f064a1d4c1515389874a115c22c831d031601e27d2c7991f494e1e0798366a70b186c2fc53838fb61f4416a5381880e101403c537f8b6a16c40c6853d00f14df6303860502a6141403c537b870a0e245838aef043a46f29bcc7fb0b894dde2008f7ea6d3357c9b493749bdf1b8c6f753759052209c31e91f4a6e710243f98365105233d4168853f0ee94dc610886c49c331e4470c8d9ca6df21b4813536d841e0d929b5c82b104e4da63b491f4a6cf0a6c00c53659052218c0034ba78d0e2e9a9b1c3db036a057a9b0c3f707ea01e29afc82f26bb100c2008078a6b720ac413840319154d6627888f8a6af026c7d35355890216ea9a9c6811b1a1cd460b535182be01e40da8401269f0a4c1ea530787a24c1a9a6c37f06d23fea9a5c7a50f4e005a9a4d3490d321a6c4b953498e3e1c9c17c87a522514a2e07585b480cf019c945526d80ce49b2939c06724e549ee033927aa4ff019c93f526980ce49a293ec06724f935460338d508023019c00851f580ce47d2645c067191547f603391fc9f03019c7c0502780ce409a8e5c0672395349e0338d26992b019c64a4ef780ce3bda878c06721e140160339004a04b019c8124d4380ce350a7e9c0671fa5404e0339012a0b7019c82d4fcf80ce3f3a7f6c0671fd93f360338fcc8033019c00c401780ce005a00dc06700353fce0338ff293b7019c4ed4ef180ce3bc23b9c0670ee52f6e0338bda9f07019c7c14ea180ce3a826afc0671abd338e0338ce2990b019c6424d4780ce351a637c06718dd35260338d4897c3019c5f04c1180ce304260fc067183d0146033805080a7019c0294bd980ce2f6203cc06700f12ef60338bbc97bf019c5ef5347857a27828dac3db07aa06d48da53458b1e16445d8534390c63d029a0c20518560af41a7533f80ce18dc3198078a67b0da41078042a67703dc0c585b4a673226409c88a49e5f1a047975337859e089a99ac6950d2e2712999c06723ea20a4168836a918b019c00d88c49dab019c33186651da94cc603393310cd2199c00b533180ce19a433380191fe62712997c0671de21dda996c067043a476c362853d24f54cae3f58378a6531fc497f43fd80ce0ff2613c067184e47ea993c2d305a20db2992c0f307323e42991c6231add4c860338bbd0e414c7e2808604a253019c00d9128a63b1cbc8cb888ea637159498cc60d18b6181498bc18523714c562e49089818e043a7c2c1bd1f0933461c082350cfe080c354898f132e30c45e1888d121e4b1c368837506f2422412a834f06a615540d282b502ee22846685313907a4c466fd92c6a61f18cc305530d8e4e1c7c17c82a0a617019c00c8017003625c2984c71f0e4a1a6c983c2f705414c1603386390c7647d47c0526780ce499c413530380ce21b4812530180ce1d8c7828d26a5df1fec97752ff80ce129488586c10d8a295c29f82d100f14bbe1d28b07181e2c446208b0b101a3e3c43692ee981f1fe46074c41874a310297ec6c10d92) (ReplayFast.packedGroup 6 0xbec35e86f3072e3b24a8880532702127404a833d01d2027aa89c6bd09ae12647e285cb067a031c04f54a1a9f653b421a809d133a0bfc79286bd29425444a609438aa230db4a5e860aaa1f2e4ca86cb3b0bb62daa942cb1d250a2b8aa85c58b0ad954265918b931b5a2bd287ad0f51621541e29784750951539e35894e6aa0b46e43045503939e27346418c6110722c9ca80cb89171e4ec458854fb9e4a2f1435887fd29f553fe5b28b6116c6534457554fda7020daaa7dc65f29cd53e65918b0d06560ee2a7bc2d500f153d6a578b90a9e72cdc5b38b7d1a222e2aa78cb1f0e5e2c82a77cb890e5e2e3aa76c09b133a519aa75d45d29d253ac2f48b15163e2c4c58e8b211a222c62a75cb0b160e2bf45818b091a222bfaa74c007164d539e3fb86070c0a0344a714f25978a1054240949b1e4a4f640ad83c5105e538c302842708565046325865d282153963c8883ea8234e8c00d9410a9c7267423a8096a5e34bc45825427972a509c5c754e1824a16d28ffd1ff15f5537e1c28b10a8233ae44bb89bd0d021cd4a0854dd965e176c5af54db8b6a52f49ec54d78bba2b5a657ccaf170d535658f8b1b1646496c59054cf873a0d9aa60c4df0a6a161a792cf2527b206d4a1fd4bd0b693c96a1f940d1e494fe611282d49e4b533c5e2841509025354a6b8f2527f2192ca609444a9b327c441d4eeb9392270c77589769e4b2f14a6794d71216519c37184ad1e4a006aa6bd4d51216519c20a848129b2535c30254d989024fe4325865d0036005c46284ad28821b9c1c49128a9af192c32e93a30036005c4de89772302008aa6ac90b28ce52145dc94d3a356316aa68c23517a1533e213943ea88351aca55883b13e632dc4009440a99b200c3fb543fa87e242ca3394cd1e4a29caa66c90b0c15532e2e88b1894e7006c00b8a73095d53265bb8b4d17122cec5ca8b8f16d61a0473654c796922dcc5c28b9126462d9aa1fd43f1a8610f441754c590de1f8aa61cc47105d52a60c191b8a9472ddc5c48d85171d50fe04c890b0c1652a4302864b082a1204a1f865f29465306374948aa947192c20a848129465002a5fcb93292e2c42a5ec0c928bd528e32594031eae3b34a3693df107627cc4c286a528e550fe04c94a909c20bc417f94a7290a105424087e310961b9c3718ecd28da50e4222843d2976172c3f994a3285a001ca1f8afaa97703344b2945f0269511676694b3107627cc4f8898519062f5c7ab944497af2dd45c38bd7171952e67ab8818a96f2c64a5ac5d3159152ce5bb8b4d16762e545c08fc118ce2daaa58c66f171552be5a594ad8ba22da2a55cfb9172952a625684b1003e29caa53c4df0a6a12c2a52d4731681528e766841509021bc426f943906ca07d4a4194712901528617882ff270210f4a48c5350fc5521626b84730959503e34b86bd29212f165e2940f29365212a4fc21305a9527637187e30a6a12aa5e2d40f29362f1400c549b837a52660da8606a92f2ddc5c48b8f292b0e1492d549396d652262ef8adea90f177456e54659eae52245ba4bc5978a1a6ca3d4bc581322f1400e946527b12f16a078021178a521c34b86bd291a524400c8159037a18244ce8505053e12a439086d90f6d524619f82fb291f0a640f9548d886210cc00c5487978a503c48594870c09522e7668f3b290220ec4f989850d4a3d5ca44cb870e5a2e32a43c1bd290b109c00c483d9d9a273c4e68cc918c21aa4821883ca9072ddc5c48b930d0251c2a40caed16da2dbca3cd1bf28d337ec6f14f3b95f22e545c08b89171e3ee411a898f18622f425e2c021003a3cec35884af121601d45e286049e77503ca3484d71e761af437086dd28f22674a3d8019037a51ec00c947f8372171aa3ec0071ffa2c8aa3dc2ff05ee1c82a3cc4150c0a192c0de801901220bdc0f983270676197ca3bd475107627cc65b8ffd15ea36b4591547595f22e4c588838f15f22e045e38b929a0f247c6834f3b804212bc485946700ea3ceaa39c5d116bd51c632586a9131e3184a37c83b286551b6a1d8b92a8d7263c5f48c6113aa20ec4008b92a8d3008425480750a5e3ceca33c1bd036a182279dc01d1e755196a2f85b4a87f17a45928ae3163650fc58f5463a8ba001c5938b1b163a19bc5905461842601e2a2fc18102b951760038b24a8b721c4406544b96ea512c5c654598656341aa25cd85170d503ea07809d0136512c2b085631d3610d2a2bc6870d9d51565a286871685514e5c88b8d170e2bdc5bf94518efe513e3438c96a2cb4594575544d968a38645a1544ba81e026c04e8bb908695126637882ea88f135c2e250c1a1822da2a22c6a5102e501ea038b40a82b20bc21e8826a81f027419f9415240e0f44a0786970d7a1b6ca0f540fa82a0084a0786e3095614bc79254439d9a1aa488e8b0904062bc2a07c65d281d51065c28b73223a2e42a1cc441087e1f8aa0dc39923f5503ea0a940f240e0f14a0d83d10042181427e85610a1612ac3739438a87f1cd46015439804212ac417833f090250e2a1ecb87237e2dfaa1dcb8516e62df45c891bf19e24472a1ccecd013a026c00e841525e6171c2da87f1021e091407b81f3285a07d4a1c8b8516e62df43548cf1237d50e67668ffb1002273c4e68cc918c21aa4a1bd0431071506e3318bb90ac23a6aa07c65d2836503aa1acb932867)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1294a4d84c32a61526e04d949a996b001c58f8b1d16462b8c5938afb0f220e3c65a5547878a551431b883d094a1ac45e295471d35552e5c28b9116ce2cdc5be8b8b27623c1e7838eeeaa934e049ee5547902239c4762860caa8b0f146a684d71d36551431d9530aa8b14ec32481850b8e06e43068435013a2672aa1c1f30129550658a8b4d0bd22bfaa9ec8631a8d54ee198923caa6b15ac00d4941852a006434d8940a17f37f465b880116462bd485f8b7c907b0f1429d9187107a51ae3fe865f0b8920f641e83c528d606f42fe8f25086951ae41e83c50a76461c2e285c70fe206e4a33d47b086920f6a3583c528ce20f499f86350b5e14ec3078415090254d4a9e84970dd254ec92e839b2a7f4e041b3553d8ff64a8425587f7003e00843778343074a54e610c938106d954d6a9c865d037a0f1429d9187107a51ac3fd85cb23560bfca609535267d51aea9c864b28ce0f1441e86350c1e1054240946b28ca500c40b89e513be2614630883b295551aea9c83c5107a18d4a33864b267e16bc29d860f082a1204a20837f28d6125c373953b2702294c1b68367042648a2a35c481082a519c1e2883d0c6a54e4325853b037a1974a20837f28da3b34a60933f0b5e12ac378801b05fe0bdc8cd843d088a4e0c0fa821904da04d4a3553a585fe4e92a9dc007163e2c6c59287351d9154e61e2853b230e20f431b94672a6154d6438919aaa63520c2e3899d0372526e04e8434a907171c8dc860ca8cf197c1e2946728e3007c23a9436a8cf0f1429d84ab24ef135c74d490da8ca24325e2c09b036a2674306484f96e62e446b48b8a907b0f1429d848112165214a538d2f254e007c4278bc50c1a06f441e8eb78ff6172c3fb8c2310a321b4740483d90a206f479d8be105fe0bc4a6286ed0c963b3417882f7082a31bc16a81f50432520c41e883b13e626143548b731a3b37d458248518042007c4258851105247d475b4bc5878a14ec25884e11a5e242c2408bc51a3a519a79dc65d00353476325860f082a093437186e91e763b3493b8b8d17ae34745bf424d8c961054a4d8b75170e2e545c894030d021b9c5bf8af71c3251041269470a937192c30784150c92063c0c58ec928da51047ab837f0dce04d47f25467878a242c697801f286f213c3065277a8ca1054764cecd102e27944ef898518c252ac3529436978b007c427865f0c1924366648c83102e2f5a427c185036a05721e2cbc51d922434a3386b10d7a51ec93b849f29361294253884f078a505404b89b129ee1b5c3db8721052e0f3403c93ed1a190f16427947b17de4df43038097052e0f1439082d50f9a1eda427c84f10a6214439083cd0fed213e9be8607052e0f3c390884f1a1953b68a7840108060f0c03c852f0e4d49de76494670d6251ec4868bc52a6206f4a7684a3093249daa76d531037a243476494670d6251eca0a9535178a541ca95856b003626c4a7694f6aa6f011c62d549987fa0daaa33d46729362434a9894991d922f14a9b84a1092e49dea0a8043012e3f143d987f327da01e414b83f524ed54dea4d94151ada54ac305856b07a2006c39387f11f8954d632f9530a933519ca4d890d1d922f1417f947b293254ac3f88d6d09ae4a2c2da90890b9554cea108b8eaa6324347648bc52a5f361c5f78e38a8cf24347648bc51216519c8088605293254ac429856b003612b44e580972a5a23142e891c0aa5b1b8c3db552b8e4a0f44305549985fe2e9404a490d921a526c76486b128f6526421a54f7802e54a2a4cd4992936197c6ec54ed8dae1edaa4ccec9121a1ac4a3d9499037a197c21a54999d922434358947b178a361ca6984d72932264c02185c69327264c00b54d3aa0e53b4254490d921a526c21a8bc51d92526c4868bbb0036005c02394d29bb350fc303490d978a3b24a7b82ff28f63c945d2890d0fe2025426b8dd90b6952c65b98b93172252c45be546baa5627cc41d946aaa57261465b86a9100254861c58ad2a8d72ddca6f946b0d5153de48594671e4a29cc3028ab70ad64a9c03b930894e7242c539860aa9db01dc9864f2585fe3fdc9844ec9978a3c9435e8ec929ee53b435884152a42127c25293d92a3a056c1e789b10fee2144a9486d70dbe549aa94c097138a176c8e05521978a3c9435e8ec929ee53b420a95210dae1b7c36e9507202210aca93801b0cba5472a93c9c3137a008c4b9897d2a4b5344a91cdfb237d54865e28f250d7a3b24a7b94ed2a3a197400d80172a3f48344e2551d97de538c30254f7813a0bdc178899d2022182c04a83c502a61274a7b5415802e158c8084ec9a82a53b4a6d8ec8a7632c8c5c28b9117164ec45864f9ba5163e6aa8dcb9329be2002a8cd3811c5f0cf471754fba37e2c7419583e50dee291a764d4fb1e4a1af476486d70dbe1b743fd94eb29da10d404e899d0736544421e8cceaa2f2e1c5bf8de315ed545640d8623168a3d945a3551397122e545a68b3b171e2e046888b6aa9430cac9da4ec9a9f653b421a809d133a3c9435e84151d921fcc302860b0c9652f404f94a0aa03273c4e68c8318c220eca73cb272a022e52764d4fb1e4a2f1420a94e70c963b24a50d4a128ef51dc37093f72a1e20ec4f98cb71bea53ce5a48b8529e62e42a50c64b0db651dea3b800706522bea764cbc51e4a53eca768435013a2674a50951305e2) (ReplayFast.packedGroup 6 0x561c58d55898662106c77e8bb520a639d489a8ca907d23dc401d88f8ab0f447458f55858c0a55dc48555839ada12ac29d8604a8db2c8c20d946cab03080c587557f8c6a34baabec31b0fc555ee00b815caaf3274422d55778c0a376404d899caadf1f6c1804ec99d9254b626b946aa8232d142e88b629d9335b425584ad0de201d429a853b261e2ee4507860502ba005c3d583190fc60f164218dd2816302c43c3878116f102c65bd87911705027e04f83c528222f1423980b1084e54d2681c39b06cd0f0673f83c0878b02c404f83c50a7609347648d030d621af4864933f085649da681cec9078a14ec058824d013e461c25784ab267e0a5c21592770d36340c2fe93789a071c9417f952d0ad6340c04b4ec9878a14ec058824d013e105476486b10dbe10ac95e8341067e549aa9ad3790ff655bc2e54ec9878a14ec058824d013e183c24084af095616bc31a933f0dd254d42158ec8aad3205cab2cecd13ca279c4c289a90d4a2dbc5b88fbd16d954d619c83fd1d6e0d9c10988051b653b26a3283ad082a3b24a124e7f86725592126c6d70dc612aa058c09f078a02c423a9411178a093435e8e7f17c2100487893f10036110c16a83d10cba18329f8c2f705e20b5273fc24d078a14ec04f80b108ea50445e2849f0c92054c30684271e75093604f80b12822093473f93f0a82311dc23a872728f62e941e8860d037a54d29f8d4a7049a02c42398475013e2f14a358645084e006c32e856c909f2dcc5c28681109d0936058847708ea027c1e2824d267e503c058824d092e0f1499f85af08e611d4010801f013e14ec2408bc528d61bc418f933f07ea109c20a863528da3b34ab494110c1a0f4416a81f52a1a558c4f98839208640bc3548be927e1558e4c28cb70d523472a1ec3851609503e14b8726849b352412649418ba22baa126c24d1fdd214e2b6801a849b027c058847508e6529c42983c50a7612c42708477090206f4126947b174a1e9400d4853886210cc00d86630f5215b2058c09f078a14ec42985af0c6a4cfcab189412aea21cca1e86b10d7a129493b940f08520fd418e82d507820f44149824701620e8c7cc40b188be09cc912812101620102a07c6bd0d62027c1e2853b013a0bc4a0780950782056c06988890b821fdaa1ec3c510a6558c29d89412aea16bc04f8481230e4cfc1fa86350c1e1054ab4943d052e49dc34d87f10fea35cc7e2543da8ca3b34a5f890d1d9227c4a1e4e7796ee2e3c73b8b94aaeb1b6c37384aaaadf19748d549419282214cab79574978b06f45e2557592821bb2ab7c4a50de525061e288530c6a558c99f82a90b5e027c29d860f082a250435e8eb707ea0c8416a829728ea55bc5c28af528f22df2ab7cffb1ffa273c4ea89cd19062fe46309517107220ec6548817103640bc1f69571237e55bcab9c65516c155c65bc93f515e155be8df873b0f32423aa3acb11065251d2ab6c8110b7a18324a0c3c510a618d4ab1933f0b5e027c29d84150902461c213842907ea0c84ab483ad284a55b414b894127f155b6766946d285a3ff4a4089cf2ad73324a215569a67e0fd419c8eb728360b0c1ed85ff2acf25942e35565867e0892ab1c42b013d558632f946b17b23a3aaa3c53b2933461ca354eb786725262429c3c5013e34bc6a686b10d7a135c37086d910a63ada93bd47b052e1c84393850b0f6d3ade75b927728f6557caa3850b0e4e0f443065547a8f6171c0dc91aaa4ef105493b952597262e1457a8b7d2a4a2e2a93bcffd13aa27345fc8c6129fe1744aa34eb78a760ce4aa2927f0c9211040084cb597c210048784853907a0f121e0c3cd07820b5241ec65f1969027e1e2883d0d62027ca3d885300423adc55b81bd0035214e429809f107a1ac4a3d9277037a10d2aafc5fd0e3e15ac3db527790a6027c41e86b128f60f1493b84a5293610d40dc955d8986171a93bcd4d09ae51fc21a4853813e20f435883c524ee17f4429871eaaab2c8c7358b0caa9f0d941b6833d01f951c61c48bc6a86f1fdc7d1833d012549de04f883d0d6251ec1e287fd0fee3adc65a933f0b9206e4067894100853ade00f850d286d32d693b8d4c813f20f435e86b1078a14eca38809f08e6126424f954f1d6e32d26a3c86d1a8d3ade0de8eb72aa9556e2ee8accaab3001c772509d96d642745a655558dbe1b5c324818f032253acaa9c39b06d932d6aa7883d28e206f41e286bd0a76555465a554b9692540659b94778b9e2d9a65ad4712a9e20f404f849f0c961054a808cb50db651daa80c3c5107a027c24f853b28e219240c8818f037a197400d82ff2982126435e836d072e50e4379409fa8e20f1441e86b12aa612942d7809f037a1fec32e87f70986172c61183a71d0211149f1409faa9e0f14aa98635267e16bc41e84a528e206f432586bd0a76183c20a809f0de610d4aa4831d05ee552ca8082d52a360f7c41d89f11906206caabcb390bb62da204fc1bd082a1b6c65a9519013e0cec04a8434aa9f197ca3854f1aa9e53c440b5553a8e206f41e2883d0d7a1ac429d8d4d21921b8436c865f2aa655565f084351a8e31bc22182f705a9554e32584152a625404a3e55518cba0062a98c64924ba5512a38c3c528e254c2aa3cb452a8e2d32aa7ce6b2a9b2c2c4478b08aa8f46fc5a15545831e06441b55531907a0f14aa295470c6e)) (q (ReplayFast.packedGroup 6 0x1ff4af495852be60f1425284a70d62027c3fb865f2bed43e6897881910360ef41db85290832220c87c55f9989e2842afbcbbb0c0e2174a5e80d10f5e1bcc00c9549068557d632f8858abd35614af98bbb29820f1435e86b10f4656f439095f52bd2181c42187e306420c6c15055e98f461c84ade95e52bd23f4aafad5f30f46027c79a55f3a9b65612af8d4d115cd57be5b18bd116c1490e0c69242abdb2d0c7098ae6abd703b4a7e55e9abae55eaaf2c07302a2578e04a82a0825b072c09655df88ae116c1d189d0ab0b197c3fe8605288e541a73bd3a1040d0f1673b957f078a026c348899d14e71414a2443c5878a39dcabf8a730dd6135cac284a1289157360638042ab0b55fc48595ab0c090f1673b957f2b0a29cc04f84812b4212bc485807500ee182c0ae801d054a0f1432281371d9a192c32e957b104e20bc1ef844d08120c04a5f822b016220dc4f989f11bf2247c3678efd16390f160ae83c5104d56ce3118b60ab4705749b3856b0c11551e38f82f90e4d4b565da8b1a9cef4b543308a732a8e56cc37592d52bbe52c44398e76a55f3fdc3c38fb116413fde7d88b1c9cef197490784d72b56128432584e1013e120495785b50c6e4cfc2fe85ff052256ec7fb8727012a1df433e87f501a60424ae688011996273c6648e76a55f197490795e3255e01ccad1831105221c8417e95e50fe6032c2e595a901f6047caf3c20d04e55796af195e4a41f005c90755e580e6192c14887210efa0bf4aed809501d6573440089cf1992332c81acb77206a39daad1c0f10432483c04a833b2b45483e75c84370032483c9d155a38522568c04a52afabc601e40c680ef030e4abaaf1c7f10d3656a2957d5e300324abaaf1c0952b7a0bcc22d55ab9a5e12bc485807500ee182c8dc8fbb003a56ac98655a3847e07ca638c0171d7210dc00c897718e2008a96aca732a8e56ccaef94b110e61bac7f784a109ae027c2408fa70c1e18dc2d7933f0b8a520c2e387f10fe6142caf195a323560a4439082fd2bb6025408492d52181576e10681f2a5ab4b5479455a3813204343db95a2a5ab46ac0e6831105221c8496a95db139e20041bf845cabc70864a7e55e1874604c2ad2c0990f6e56d27d3c6050a1616d46ec8fa72b49577e53995ddaa5a1baaaedccc919065764735873f236e2c72aeccb211cd62c2aaebc7af05221c82aeac31d03de08340f582d5089209caae9c73f148d55be5d48a46aad32174ae38604aa8f29cca3284812a8e55bc307853b1a5e18dcac791871d9a02c448689f1106e192ca4184ef2ad25632ab7d5772add574610c8364ab0f33c4ac355cf862e115aae6c37f1faa0c5c22e55cb948e2c0aab7d5470902242c302864b2802500ca1a946d0ba250265af940916c9551eaa3956f2b935214a355577aaee4f64acb85b4ab8f15944ce55c5858a0daaad9ca730dd955beabb93d90b6a1994a5e4ec9a17e27ca539cec9013e1204ab78a730a7634bc2d7933f230e55d41908bff270256ccae287cb08b634fc0d885c6ab8b2ffcada8dbd01260cf4ae1c10d01a556ce29d93811a5e4cfc19095751d92027cad987cb2b73116c22b8399244956ce29d84ab1a5e4cfc2d78dbd2b66142c2fe95b90e421fc4a2355b9a7020a441618017274610dc98594fd06da27144b9832706fe56faad9cff70e4a3f2426894fc94e755bc764848114e61a44282890b2aea56cc3e6871b17fe16d407c80f1270201e4a4f8092ab673b2453986910a0a55d4485956f090216d45ff80f901e256ca5ffc00716462c6c57191ff15f62c741c78bfe94e756e453955c1964e2e5458895ad87ca0ef2539d56f1d9256b43be87a726961e9400c93a312e627145398dd90c960e2466555ad9d921bc426b956f2b5a12842da95a70a1656f482e87210fe256a62e580c71f8941762da95a70a1656f4ad48291002e4e8c21b930b12e6271400392951fca4172adfc41b178d56f634d93670e4156ee34d82950e4d56e6aba86e70a5e12b4adbd5a70b6956d60a681572b67568c03c55b1a372171aad7c23527c156b6257890b00ea182c38f91b92b571fc42e54bff90022ffc62a55a980f20a840778094ab4f1814acb860aab4b181c6ec87b10192568e6de8092ab2352f41b5556faa5a197cac1528786524a1a764cec92afe5614ac895a1095e01dc485860b00ea3eec00e82a50dce027c12181b70cba55ec41387cb2add56869ec8ca12b2f06dca5e55919d9255fcac28d6d095612b430580751f760324650544196462dcc5c28b910e6a3ec46788fb29f3751044009593139e3324ac34ec9ab22192c76484811f3613843738ecd2b3e568c25095a128da565ca3e880101ee0dfc6138a5302620cec02155a1ab1e183cad055a38902192cacf8ecd1a5e12bc48595a100ea182ca3695971f7646e440080c906fe04c27cdc4811ada12ac256950f00ea14ec9878fbb1f3651b2ad0cb93285a4a54a19559fab3e524c5c9559fa8da565cacecfe51001566e5b38adb2b33174c5a45597939e27346648c612b1a561c41d55959626176c58c559388362c92ac3c41b2b0d564676495830dce560c2408fef2aee183cac7946d0902183cac784a109ae511c2e387f3020256441bf8fe5184e3feaac8c80113aa27345fc8bc320a64a12ac7cb7717122e54a558ba91add56365928b7f170e562e3c88bb4ab0f) (ReplayFast.packedGroup 6 0x4cfcb0394e90ff658ccb1883a71d0204d4098844f08a6042416a8fc5052a001caf195eb250a58d672d888eac674a1c5928b7f171a2bdc5879593046a1e1c5da83811c0158c6943962d2c5f2c4c58c85dd159158b62f48b0b160e2b8456382350f0e0e1cb15c41b1c022ed2b14c7870da5581eb03961fa4ba1fdab03c7f3100a0da2ae0d5c9094e0f1436e86df0dae1ac4ad9809f2c3e55dc2da91072b82181c32580d509861fecb0385cb2b5254d4844811b2b7a0bcc1d3877d08aa0f7c94394e9106e27cc7b9800715c62bec1c08350ac4f380c5705625a9962e52b11d5a727b22674b10c09b2979587eae484a7078a1af41cd93812421587626185ca9c23551c8838e10ab930f1435e86b12b924322a82d5050b91572636e95071a9a1ac403a871b257956cead995c92a5a586a910d22115f5586e6b684ab0a7656daaeccb3329a22b92ae4c3c5013e1b7482e55b3ab920f1436e87f90d623534a8386bd219201d438d87f69c27384c5a1547d971a188c5b24e13ab662dfa41ec36b06ca0e8407e471b8c161a4476243c5878a1ac435e871b1c2618d46a684d70dc21b6441e947d2a122e2c5c98b7d0f0e2bd45918be1081e584411a841b06622ed4b0689f32abe37f41be95858202171aa3ec63528fa3e9e7d39540a8fb18ec5f086350a76103c92e947d06ca0dfc1cc80fd018e171c32e86610bfa005caa3955d8c965814a194e13907a1c6c29d83c50d7a384c36c86db1a9a16bcaae8b23000e5464a7e833b13895576a3e80072b2951f692e94fc9c2720f438d853b078a027c709955d1a9a18dc99f88730de62df45c98b8b0f0e2e44591860f063a51f4ab6c3df1ab555765be8b9317161e1c59186bd0dc254249c0841b176a27cc85f837f242349741b24e13907a1c6c29d860f078a1af404f8e131a9a1bcc31b85af267e21cc18e954928fa0f7caab86f3063a206c4f289df1bfa32dc630891d10023e641bf845d2a365654908864b26154846aae85c90b8e4844ab6555d82020484139822b25c151f61378457074607347ea809b1a7e5572709c60f0d7a135c25286e128fa5174709864b000e53a45718b1d16422bec3c39531871e332a709c5c702024a1c7fd8ffd139e27346418c61178657643918ae31c262c72391ce6b0e462c42a3ec53b2a6120f604f871b078a20f4252905d8ffa51ac79a856909853de619e89c48e370f1438d8827105e41747bc9507095201d4224844f0c16569c8dc812f1f3141762538c6e9ef3128c637471bab0a0f1438d905d0db21b6c7bc950f28fa5862a65d5171bf65632a3ed47d000e532c7fe4f79878a417436d86d90e365614a1a8f792c332c8c5c28af516fa1e44836d06d1bc53de6a1a95071b323de458e8aef1fee106c1c48ec89ef3569470c91650ba23de2ad2cb1f2b4a2bc2a6dd4110f224fde5a185d116c1417682e871b2b0a0f14a6d93f6ac2f1724b09c567098551f694a8f98a7ef51f435e95070de6543ca7980b12c264fdc302864b2c2b0e146655613aa0e0e5cb0995110c960f7c75d89f1190652bc8ba95151eca2d92b09d5070c09580e39787c0a9534e040564ebb9f623aec58f547d8d7a1b84b0780b12c22580cb0994a928fa001ca6556138c961974665899d06fe54447fd54a989ae1af4a2387f30c0e52a4ac856119646106ca92560f971e2e4c5c48b8128a22be2b02c0b1199557ae59085e91615578e58f85e91611568e066804292f325e458554f7800e2c62a65cc5f25094d2e5928b190c462c5282ec71b20b94c2e9578836a0bb026c4ce86909f4f001ca654ebb9b8a2c8238dd585078a1ac475d86db1f4e129c38d91072466417439052338f4e4d2c00c843726164e8c89495a513891c6e1e286b11f4e129c75d86db0db21af438d95b52c091c6e04c82450d22441c261871b2c0a055c0d98093246607caa69c5c101a550fe00b9367a9ee26c27d3c3c51d761b64358950729a61c7c39387a50d224d9a75dd5851f4e0f14358809f1d761bccad184a72c0e21cca1f826eab7f05fc762543fa87e181c2da818700f23f5418e83a308ad09be905826f08b53aee1e286b11d76441e28591069d77027c1e286b10d7a56147d386e110e6128c75d84d72bc6192cadf87f30b96308c0848043067656f4a7495091ff64672adfc7f70b8256fc00b95470c06034cb0680792bd6039c0c383ab24155836148960986260b52adfd54312fa270c4b889c512e6569619883892b7d3aee04d80992b4a1edc75d845b0362181aaf1c3c52b0a128cb0384d70d7a1ac430394470b8e1fcc06680432a874d9caa150cf8a16433aae0d5a529793e9eac283c50d7a1ac404f96090de6568c253938110e63e9c7cc85b52c0e19741d180eb031a130caf184130fe60b2c2e5811b08b943e69438b27171e2e5458895c121f202dc8595589ab122c62b05c3852165568ea8384a929a61c7c393954700ea0074ad1809b0f6d5826ac29603078952a630394a90b8d581e04d95a52c0b19843035603894a1b8425193812a82001ca659508abc7550c9b382c52bc5550e3908e1d2a861edab00c6070c16198c4ce55ff876e57f60d08148856f1f1415b87beabf70ef41dc82e3051557a60a68078ab0b57a43328607078a06cc04d9585094a130c62d4a0f8cca026c50786070a5e26743d195b4abef005c0a895d700f157ce3d1885aabd3))) (q (q (ReplayFast.packedGroup 6 0x1bc426b934d00d20f14402809f1e6e1e8c38f860310d22f9279bc64b2692180c48583d70b6a1fccad44c05a69a01a440283c5013e1ac435e9107180a1b6c79b95650a5e197ca70d5650c062424883864b0e220f7414b829d00f2063473c94e1282939e64e28e7913191c461a083c7012a1c4279bcf370cbe4bde32595ab0c060f5c1a092f7138a39e601189c3070a593a602c6bd0d624d3403483c5100a027c73c8c050db254a479bc33f053e3cdc0f955298cbe192c9a4860307ae0f641a0829d012654a44d85349a0221a4438f9349138a26344e1877d2a6139e6358934d00d20f14402809f180a1b64ab195650a5e180ca8389090c9639e48cec341078e27144e18ffb233a1c8273cd5650c060f7414b8e7900f1559630583cb0e4d558e35883c50f461c8414b83f727d13016358934d00d220141e2809f0de6128c883865f2b56180c6028909867e2422602d1070c9630143f983dd052e0a749f68078a9c306ec06954c78cca0d040ad801528294d361e2806926fa0a5c5f7809f269a0f543f9833f2863011c02185cca69b01a41e283f526f941e611f830080d301a4a0683c48b832bbc3c88af080d30f14ab2900b0d2241e419f809f2caa55f42e080690dce12b49a68805078a5594805860b02a61a4432590791d9a027c24083df07960c8c81e8a0f0cba006411f83010efa1f2c41b8ccb13e60dfc22e81cd2ac607d4a708272a07b2ddc5c48da7172917069a68069100a0f14ab2900b0d2255f483c833f013e1bc427084df0b820f5479b89ef03e259722e0d00b0c160f2c1ef8ecd285a054c348864b067e00741fa822900f2128407f903d0fe207cc11585c12862593281ec64b0fee07b432e801906360c043be883713e2320c81e94c6aacb0f1483c833f013e5592a21cb7f28862db2abec3c5013e01a483c934d2afa402c348940d0c960cfc24094032c0252e41ef965587aa0a64aa8560193ca277c4c28c611f7257760588836aafb0cfcab2d6572cb54d3683c8069078a027cb008159269a55943738d6d177200643d58299047e0c64180556580d254b437854db8f5621a4abe534d80d25772507cb851722369c5b94843aaca52e2034c6b10d7a41e403486db10861b641e2833f0fee201404f96552016182c348965702a63f4c03c85350c960cfc32e948f04563cdc5078b8528622e4a507c9bb00aa1706325833f269a170432e8fd1089e11240998a0f29b6332a507cb4d0bb22b7a421c3c5067e1fdc50796550cc6210ca608fd0acab0cfc302965b133a0a4c04e941e80d30f1483c809f0d620cfc35e96552cb2596c805869100d2597632e948e80d308fc32e8068acb71814303852f02a601e2b2cc33f2cad5956358833f0d7a1bcc25196552016182c0a980792caf0a4c1fa83d4acab0cfc3028607133a054c04e8079048a591a83cc3c5100a5474325900b202227144c6897d137a0e1432f9079138530163fb83411809594e1e2937d2ca310044174c05938a263401189c312e63014a98564f980a332ab26cb8516de2c246bc8af0ac9737143c08c9cac931204a8e864b12ee008c4de91811385591e14981f29c8702c47215645971e4fcc57c4c178e5e305c7b2558184c20c02a3ed58115ed3986a3e8b4694a726943814909853e0f72402c3c5013e0ce452988050a7616bc99f83fd12123ada402ca530b6a4a541e28e61100a267c04f96451ada12acac1930f0ff6197426189650b95591607880f9100a0ce4250964507fa01e43fc83d50fee0a4c14b869cac8b0ce425086e307fa01e49a78eea900b0ce435886bd094e1fdc402927eac6f0ce41f9941aaa3f332c4e15227894e3ada730c3c514a6027c94a85b501f203c473084a11f31398619c83fd00f20f5414992269a5f0ce41078019053208fc18c83d506be09ca529c3c5013e294c29d8d2f1a9a0ff436e86d91c9e056c7304a53878a027c5299011133e58dc25784ad290a01d4a8f86e32c7a0fcc19c83d503c620f2b21c6231689547e1e2809f14a6404419c951f0c0a1a4432e8019053249226d3cda722395906a088b849fa30064a478fd105de1f8ab1fc23f062e0c02b1ec04318b63baab1dce4b11f158de1e283390d624af4b1b548fa91e0062b1bc6bd078a027c52990112c6e1b6425480751b6958e65fc8de29b6b0ce41f991bd1b6958de1e2809f14a64044730963197461bcab0dca9f012e56ae38f95470f6d55fe5a594518baa2ce2730c6bd06721b8425183fd1d6e0f5472787b1052e0a4c4e28973137a25f4a28802294a70ce4297890b07fa1af41ea8e4f1d6e056c3d882970526538a1e2c3c52b82294cabf8e6094a70f14ad595c114a61b8c126853b2b9335b4adb4a53ab565704529961aab67046c22a4a53ab8256cc1e286e928c656ac25083c50dd25704ad9839b2702294cae485af267e0db41098eeaac0f19bc58d55c9ab5616d4b1195ab078a16d426b87fb1f4656a2ad5d5c12b660f1425686e30dd2518c1e295c1095a1ba437184af00ea52144858d2f2b6657243f886050c1656ac6e98fbaab93120403a890b0736393438d95c92b4e0d9aa40c41b290157261ef8e1128ca532c058881913ca277c6fc8c61176a4a12726cb77172a2e045c78b4d16d619fc7265587ab0e3aeaae0c3c52b82572431a8e60ab830f1436e86df00aa1b5c35e86b12b665724ae0860f0b5e) (ReplayFast.packedGroup 6 0x1cc152817f0d22311c24c91070c8a1bcc32e801b04c70c5c22a82630601441e010801f08ea182c7dd8073054a05fc3488c470cba006c81ec6db0636116c3e58fd184860c0279bc6810f024a926dbcaff04062b9a256cb8516e62e2c39684ac845308a41fc882f0453197c11447e38fc64e0a638c3fd07a91f8e73f83d4895b2e145b98b8b22fe3eca18ac3f505970a3cb044229845200dc23a847700d2182c0a986910c96027c24082cb0dd612545eb807907be0c5419c84ad07a90c56a588ecd28ca0c544f995dd297d0c564c28cb70d4a3472165c03708ea11dc03482290c8a182c0a98691013e126424e86f30cba01e400d831126c21c5a114c03708ea11dc03486910c1608a40a982cb062a0fcc24083df207a4d8424a849b0fc61bc218ac49d26c10b2e04f8481062a0b2c19c83d518e22e4ca558be913aa2004a19837f09360d94161807898e30ce41ea827f062a3b342408c7117222e145be8b73223a1cd43c8898f182a1c0a638c33907aa0c54638849509361bc40d68d8b8ba217545964c71895a01e2165c3150fb61f2c04f848105961b9c32e801b0e2e01e424d94350fc7192c0d687e317222e1459b8b7d16ce2dcc39a8c668fc71f8ca1e8385161240bc5818b0f0e6a210e3118e448fc7200466589cf20863324657911d22e91c5e147958105a90b2e18a80210de2089424a82ca895b0a3c79d43158d7a1274165c65d00f2006c1479382845300dc23a860b0d2211dc034822902a6027c18a83390596125403c83fd07aa0a3c16083cb00350b2e19c864b013e1204378865d00360c6416583d507be0ff4507903d0a6a126c3f1877d106e27c46418716862b00dc23a860b0d2208a40a984ad09be1254373807926c20084112884300360a3c18a82d4908715ac8cd44ad806e11d4305869108ee01a4114864b09021bc4a8784ad07be283c32e801b29820c643f1877d106e27c4641936109361c5ea5791751036369ca0344ad84521bc404f865d00360c64aef43cb8aba15ac3f142cb851e0be4a4880788453054c35e849d00f2197400d828f062a0fd416a40698d22441caa3801a806f00dc1e283ad100a12040348c7107be08a430286072a3a596c60584ef0a5e26741e58401059e093404e82cb2b065194374884328490b2e35886df283d08a601b83c51aae0f1463880692016182c1e583c902a61a4401b8805013e1c5c11487f90cc600646a98d8b03ce07b47668be528ca0f7c1d68481059612b437488671e6e228a165cecd28ca0f7c2408db70dd2128403c82cb06023cdea12877d297227944c28df90d4a510c765ce0315d936de37791bb062e0e949d74d538d621fda5f2c7f910ca36da114c3c5006e31c4034900b0c160f241ef864b090208a45f28bd79d9a40f4058883713e627c44c28c8329722f5a5f2c6b1257908a603483c5100a00dc63887172016182c1e481530d22404436b86e30dca093425680770a6a08a432e88711fa21fc480b8d528e2f197c805864b17ca1c5a638c069006e0f1404f882f18e25474b2d833f269d31c632f8c709aa703ec2da4c71a0161a446a98c710e2f402c808864b137a3bac80889c30dbe1c5a6a9d00b0d22192c5f28c71867e59525f2c6e5202224ce4de89c30e2f25f4a15897280d300dc1e2809f126601a45f786050c0e4df4b298c0b02b20f2c1678be50ff2216442e871729992f96297824d0a162f9434d954297cb14bc126850b012a1edc39086b11dd501a64998037078a027c5f28069080610044138079100614bc8088fc480d3027c1e28be500d224cc32f809f078a2f946a98ecb18e20f126a9c3c50d625594638c52f26c101a64998037078a1b5c3718d6d0c160f2c39287a300d124ce1e2809f19ee20bc4998bef26fa010c02382971aa60f52499c65f126530161e98726926724cc04f83c519ee30146388ecba0223baa6bcc72707a61fda638c60307ae0d047754c059266027c1e28cf70d62384430183d712c70d049144933813e0f1467b803700d21fe443287a310ad01a601b86d7078a1b8c6b6901112ee1b944b9897d090220144c6820318aa265c446898f18c2560c32589c3106e1df411a838110e20954181949c806f01a41e28805013e12049a68c0517ca00dc37584d7126635e44b190110c161a444e2898d012a025c1e5838510021c944e787b71992211c4138c709af35594297935d17ca5384a63963c9267301401b86eb09ae027c1e28069269a2f944998963105e4044b1e4933980a00dc37584d7013e0f14034934d17ca441c49990112b561c7c42388312c7924ce0348c05006e1bac26b809f078a4d345f28603105e0f5c1a0963c806f027c1e28069269a2f943258805006e24ccaba852f2022182c4e2898d07960e14392877d0f46547a499c037013e0f14034934d17ca3014402893297cb2a7c301890892670f7c4998963202227144c689731af225da4b1c7f50c063b2a499d5650a5e258c3d189330e41258eab286030c9646741ee8933852e0fdc03c4037980a4d343258069078a201404f848119ee2f94aba86e70a2a14bc808882f138a26344be89b1139225dc1c2867f1002273c4ea89cd1992320c5fc8c6117861a943a580370cbe270a01bc3290cfe258c4998037186a392c73a88a1112a3ddc4e34cf7867e33da5f2c3c5013e2f943f887f507ae056c7e24be5980a)) (q (ReplayFast.packedGroup 6 0x904a968241078a00dc29d84a908e651aa120c7110d7a1ac41e2817f006e14ec04f87d917c218ec20082cb0b16135c26f849900d2191416288890dc2126435e86b1288e38e43f982412c8d162ea8384a90b16503c23986450c1a15b40ac801a8fb305fc01b853b013e1f6403c8153032249cc1eb833f06821834a71850d1f890b162b6860105891f6601b83c50a764742388c6bd078a05fc01b853b0db2541c25484730c1a06140ac80790e22100487887d90f96214c9c14711878a00dc29d86d92a0e05fc30681850c910f2611a8ae6878b05fc01b853b0792393438883c902fe00dc29d8e4d079200dc822933f02fe027c358849f078a01a4162815b0ff638e419f8d52a08b0f240bf80370a761b5c726d18726f131c675b8339058631c21e4c0370a760f24a4c83c90e23027c252849f20b90f2601b8635267e05fc29d809f07921c448c386eb0dda137c24b83c51c9a1914162815b0c0205642e285c71dd615b43f887f323560a4c11f95da9c9b18d499f80690fea1a6c8f4815b1dd51c461e48037267e05fc04f86b1093e0f140349659058a056c71c4069a81e0a5c300850b00d247a438883d8879300dc99f863702fe14ec04f83c9230e17143f98e4d08ea125c30694830de2056482251619666176c5b15045863e4d84aef83d50fb21f2c429c28f10a539360bf80370a760f248c385c50fe64cfc04f83c524e6056c71c82931b174d841ea43c9806e4cfc0bf853b013e1af4252849f078a0f24306815b1c720a4c13143c98c02204493985c4858b183403491e90682538a112d361052e33dc112826386424d8416a424d858a1c9a0bfc263006e17fc2fe864b0a76027c240824d0ff6197c32e866102fe362c26b86dd0dd2172c95391ab2b560f244868e4c97ff08d457843c987922ffc5f043c9879219226c5c17f0cc2197432f8263049a00dc2fe853b013e12c425486b10d7a006cad5890d1b1540f65738b43046a513279dcaf316f608d48224d8b8c92063c0c883c92aa6466a1e4c1910316495c17684ac82ff098c3fd80370bfe027c99f83c9092e05fc1e243c9806e18d4131865f049a17f429d860f0902362c8c392a11e76551ca138ecd0c960f226c5c037267e197413187fb0bfe027c6a9849f19f60f1479d806906820252486c86d1a852016aac9540895b116c40384548793577448689f0849b098c01b853b0dae1b8c372824d230e4a84258801f004218dc3fd86612a6a1fdc1e48e5f06850f2673f82ca84c7201432f83c904c6362c240903d0c9650048b084ad1725458632585d128662d7c5b2918116c540f624c8f9b84de552a73cd1611669301e18e8c6f08b648d422b42639a92098a5ffc401180d098e6c58805079200dc2ff864b0a76183c04f84810c9201cc0c5819117fe197c7dd82632802519442794032b1e205c4ef8c610ba2288c41b426390e6008424c8e79054a191413186f29cf30f64176845a97ff00dc29d8d8b0c9206440c5818f100a0f24239801f0bfe192c307809f0902197c3308e790962563c27086e717fe183c1d692731c9e172c0879425026a0dfc7cd8b8516fa2dcc3c892989f373ff466589cf2ad6410a73cc80507923eec01b853b1b1619240c8818b00e600842ff809f09321b6c73c82a5207939e632f864b07b20bb422a837f1cf22e145c98b7d28562bd273cc64b286645d4665879122ee2cc26c5cd8b006e18d499f85af0792125c24f880508e6192c29d860f090251ac73c950f28823e6c1bf91eca6930e247f051edaa721bc273cc64b0902543ca208f9b287a555c1c2902f25322c22507cb0d17222c8c1f28a0e9b17027c01b85ff267e14ec1e48fbb051e2f5e9b083d8900b0f2423b80370bfa551c7dd43c9806e027c1e288050a7617fc939864b079212bc2548d530db20d0419f865f1cf10f2629d85ff24e64cfc0bfc06923d20d047e24069867e0a4c1ee4037806e007c23a847702fe0f240348604879320bc413860b0d2253341e48c4680d3197c5eb8d8b0c9600dc23a847700d205fc2408fbb013255dc8f693490dd23936726948b2b0e532a9a4c48129923cdcac394449e6f519479b8b8ca3db11d435e8499093a466c1cd93812a21466e36f94ea9f771974330801a9e771984a9a4ea986721fda5ebc65f006e11d430581530d22362c325847700d205fc2408bd71e763aa4a328fbb0dd2544c766919b23063cdc4f991ed26913eee3fd8ea928ca11dc24087f7067239fc16584952992466c7dd8f37970e2ce45a58b751e6e2da27ddd3491f76263c5f48c6113ce371440b934dac862d8a9a4cb6f280e1e04722519b966a2d1c8bfc5cf16c92f5e01b84750c16054c3488d8b0c9611dc034809f17ae3cea883c33907e60e6c7b14fbb9f763ecc5844bd78902127c24b849b00f21bbc18886450e2e0f7c5eb4fbb9f6642ec5784f6387aa0bb422b4ea98d7a1274165d361059601e26c5c17f006e11d43488473003e21c43fd8ea90b9505fe01b847502fe1812114cc472b2105fe01b8475003e08a40bf860b0d22530a137cd8b1ec505fe32f803708ea182c114847700d21a4404f910722fe007c7dd817f188e1bb4439826ea2ff027c01b822908ea11dc03491070c16007c7dd817f0d22311c2408bff8c96482c8bf86e717fe0e64acf517f8de20c8c22a837f2a1e3e6ca2051078042007c23a860b1f76) (q (ReplayFast.packedGroup 6 0x2e2c5c88b85266a090470c872f01661c0438187bf0a8a145c23584f703b2400a4c6c64b0d6602c4665837f1a151c4619c80b10e223d6a442cd1910711c463598697067222141bf927f00ee1c444c64885816220044e68c61131a20e420a94aa8a0315b453180b1075a00dc2f286c7043a530432595dd13e627c44fa8df919062694751850116fa2bd45c58b91170a090485e872f0d0e592c38087030f7e304c2a2851708d62212280ca63006e1b1c10e86f3042e087c19c87f7006e54542d8850102b6162c1b094d28a030ce401b920d0b16182c28083fca41b00dc0a9860300f2150426d847f2419545619c860f0bfe4cfc2c58ddb295d53062b680370d8e298ca605511896637e412054c1843a1bcc10b821f0e225302a66d33f0b711c4619c815b0e222fbaa60d4c10c0e18140a980790a031404296804700821392a60c3390e22180471c8c17897a11fa2b6ca63006e305c370856d0fe21a5434b94c10c9657744fa8ea3263e09bc9ed95cd0b6d3d6e5c58b91170a4cd4a558bef082a183c7ad8838a9831fc44c6815b0c1a52fe40885c4931b1a5c34a87f10622011c2e6456d982e1b8453180b1006e53044c68415107227c464189a50ada2df45c58b91170a1a1c397888f29721c022b6d4bf0d8e0844a158bef0c0e18140a9856ca983192caee89f51d464c7c13785b10d8e086c99f531f96fa2cdc5c58d3d97222e147778b66931b305c3708a63006e263492086c70436099c1308d3d0c0e1834298887300f2064422b4d3d86820cfc3f9864502a605641e98079060234f4a66498d982e1b845318037131a53043638211263e2fbc4e294eb8c0e18140a9850100f14c7e99f94f2931b305c3708a630c8a00dca60943f03ea08441338261263e0f741ea830102b6054c0ac83df00f234f4791898ca63f1fdca55931f0c0e18342989272a63f0a8c04a815304de01e499f931ea99b025c9014d3d8a0234f400d54c796fe530e5c38e3b1719530660b8037297f086c36354b98c1e522e2778604982f298c0589491291619f43fa949d02b652ac1ee83d70c9609fc1ef95dd13e632dc7fe8b8b1722305c5c2549da93a4cd2a55c15b17de47a41eb860d267e06442988648a93b1a5c34a867d12fa325c4b9548b94c6524401b948b02b21b1c4f783c5067e0f72a48c0b1208a4f4aa45d43f006e298c379948b04420cfc0e789ef01620eb41ea83df2932524455c8b7d15ea2e2c5c88b851eca1cbc34389e513be3c2c60b8df918c20c2418382890482577441c88f1154d52461ef9490a9334cfc2d85491a8a63ff44e789d519062fe4a8a94fea91727bc058864500ee0b24167821523364f4c5eb815b138a12eca26c2430602006a8cdd04507aa0d041218ffd060227545fc84bb003644a48cd8436897712ec04b543f806e1b1a9e9c4152a49411620a8fff1071298e01b86db208a1a4ca01942714c64e8c33086932806509c9d1815927a60ce4363821f042e181c686860d0a0a143403c927327ce270a9e9c6932806509c9d1815927a62424a1f53d3882a51d2531d0450d26509ca0193d314c61984a21543f8d8e0f164f783c50441298e9e990450d261b6436d803714c61b1c10b86610d26509ca01801b287d46761cc93ce94c71a4ca13940314c6192c5e687210e4e1df43019445037a3b9c484919d07b951163258019002e297ca988972a7a74114349942728061b6c01b93d328860564a2283390d8e087c10b86070c1a343499f85050a1a49cc32489c527cf06e49f354458d26500ca1394430d8e05644f78bcd288a08842148908a88b0b3c10a83db06822712a21c01711894f4e82286930db200dc9e986c7043e51069be942ba67e09ba9f3c18f01a54f4e82286930db21b6c01b8a6328062f3439084c30b8a171c3f993e727a5509e3d3922ca83f10541ec528fa51e0882901c01b2356480aa01c50b0f4a1c7a88dc3eb223550061f5881aa08b1b64822950ea7eb1e7445052a7867200740ad8bef01e21c44319821f1d6d411636c9045006e4a9c9d7cb991f314a9e36c86db254e29f455c8b7d15ea2cdc5c28b0d16ce1a1c1c08329046a378c70c899b1342194c32a89611d9e4a441ba80bf0842229445c85dd020d4a9e36c86db254e4d3e59885db16c14a9e7fe89d517f23f846f19160a46b47a499f51ed914223f418651d1859e4cfa8cdcde31379411636c90452a953da61c08329046a378c70c899b1342194c32a8c831d9e3ddc6cb83750e761cf47b451778fe61712822c6d904dd3936283801a9baf056c1eb485380ee47423f1caeb1bc62d8a38bd04116d51c46306853107fa162e72783db05ee0a8a2b6c0790a0238e226fc98d12fa27144b984b187124fd21e2c2cf07b10c4634a8697008509065be8ab3170905fe1cd8a4e813f006c0ac860c806f027c0bf83c5006e14ec120858b0961027e12080370a76461ca3583c50482242c01b853b02fe137c31d918729060f14120890b006e14ec257817f09be18345f094a7254e461c04f8401281e056438886ed0c8a15b400d83110e2d1c461e28241121600dc29d84af02fe137c306815917c2100425894a7230e027c373871110511f665be8af516e6375c58647118f96214c3f1458b8ff6511a26fc3c5048205fc7f744a99cb6515a120c2412b8211d40bf803708e618340c295b0858b2cfc2bc8b288483) (ReplayFast.packedGroup 6 0x2f0c73a8fa511fa1e644e7891f1906106c89a8a2d13aa23ac1f4830d22ea22547ee90cf0c562b5430792951685466e6f195a4a2f71ae401b517795de562c5785175955a29c45168b790e760cc473a8bb51f4a225288bc56d0db653a4a2e950920233ff44e789d5139a32dc6418bf918c24a148088b09160e378c5705011a22e40445bc5117ab165692808c41b29f536d61f28d5a8adb01a435d856d0eb647f46da815306720ff4aa28f699f160f6a6dac0690ada47f40a981670eba1d6c7b4872b1b6a1b848088a3914fa2ae45be8b8b17262e4457a878709be183c40b8e4516ce279c32a8ea3224a432a808c1530e56404426fd3610c161c542868bd707b6180c20a833f09bd404630786371ffa273c6418817295d36d60a9872b1b6a2df45c58b9317222cdc3c3901126c24df430587150a162f5c773842728854046307881716ce279c2bc917a9b6b054c9b0942b26fa182c38a850b0a1a2f5c1ed86031dce109c19f93668adb15b47b480690d761ae435791170dc245d43bb80750a6614fc80885b11b6945d61f98339058e411430184150852109c12296472a4e12ec00d51178ada3da4b184f07816220e22b6cf6900d21ae4357856d0dc23c1a822c3f5058e0f52783c6452c1e52440588f070eee14cc29f86050c963cecaee89f31bf232dc7fe8b7d170a534457a4f0780ee0fd416682c70c060f545eb833f02b212ec121919b0602510a2b6cf691e0e411403486b90e5615b2822c64b17162e4c5c28dc513ea3a8c98f456d8c9615b45ca8b0f016258522b6c3ad0ada09bc82285b09e0f3da40348f070eee14cc7cdc53f0c093c1e7b480690d723e6c5be8b8b17222e1459b94f30b62183c4478f0716cd42567518eee9f3701a47b486b90e563e6c2d8950f0162411459c8b0f171a2da41c2857923c54116058860f102e27944ef8df9196e318440088391f3245849bd836f1b393e6e7b486f3035a514403482c71ed21cac1d6856d0de60fd403980770c9202c40d6860509de20447cd8415107227c44d291750baa1c043438b309f3745dc1ea456d8ada2c427b4c0690d761cac3a886db0db21d9c3b287730fa21f4c0a993611ed23e6c19c8bb70b163e1421395509f374d840a99095037a109c7cd933f0c16481c00d85109ed34d840a9904502a6400c3039095082a183c0c5845f06fe51d48678801147229f455c8b7d17222e1457a8b0d16923da45b350cf939e27546418bf9102e545a84ac45708b6072c1d55045867255143035003a67e181a258c4330862005c2584cb58c1a2044a3548c58f560c6c18044b1882a10c42198437118a44a42588a5e878b198c975426b80360f3c283860c83b310ac1ea4069806e076413586930d8e0f1465a90031eb601a45f0914f080601e428290112c3501a634982cf24ee01a48a750038d261b6c3e58d7393de1c8265accb5104d09ae0ec826b1ae61b84a068b3b172618d46ebc5d5169935ce1358d732c1d09ae6b981d904d61fd46eb933520061b84a0686352a95400e0ad940d17c24f4c8f44dd783b2375c37087112819375e13586b30d2e1a543fa8d7303b250345f0840121e2375c0368d0b02b611048f44dd7816241143fa8dd7293909ae0ec80370d8e425480181d9006e1b1c1e28d730c8a1bcc4f7940d17c20b3c10a860304d62712801c1d9006e1b1c801909584364252801c1d9006e1b1c6b986f32006085484acbe12819400e36383c513de02c43228221059e180c13589bd12fa513c4b9426b93de08841678603097609ac214842700353efeae693da9ae735240ec4a63867e0f74180815900311c4631a826e8c070d046b943c5933e087c5f0426b84420b244f783c502b251320ecc03714c6076434987110c0609ac7ad89c30682056c7df90cf2b561414801947b037a4e8a301d095219e56ac28286030a1a27141a091172007400c1fe83d6a22f51ec0de94428e231a4c19f8a9f053e1c44282850b0e42085403c87b702a651ec48450959eb63efc4e2426b83b21a4c531803704d60ce4363821f042e3d6c6869095219e56ac28285fd07fa01e493c93eca12b1a4c7ad8fbf26fa586c04b8093012a4cfc28290950c9109ae0ec869314c609ac86795ab0bfa1434801947b037a10dca0a801900461e1ca2286e126cd400e86795ab0a1a180c2fe85051212538497b426b84d6298c0ec8693006e3d6c7df91171c7208447fe426b806e298c0ec9117139a31843498f5b1f7e586c13585050a160a7c10a872126fa01e43db947b24ad3efe1a0815b29562fbc306927728f61414285807927ce005a135c0371eb6025c04a961b12fa008c3db85050f0e1c8441c829713de10549be807904d606440c5920a9eb7143468cc47f0e3e26362b495aa8e232a7c14f81f30a161c8417e87b683b3298c1d681d917262e542b68b1106721c4434a86970d66270c4c689cf10020dfca1980f106d126365c08b890d0e53bc5c78c83134a223c7df860f09de4042388c3ad172615b458880370d8e0874b07456d97122e045c7877f0d0e53bc5208ac10a2e320c4d2888f1eca285c7df870302f6146c44e88f71206477c5e88bf91bf227544dc88010f820e3c16c830a8a2f266c4db89cf0d9a1efc40084cb071e2cec280c6e115f1076653185e5016215b4280867d0e22192caee89f313e227d46fc89a51d46263451c8a7d16fa))))) (q (q (q (ReplayFast.packedGroup 6 0x105c641872317fa1e24450915516d534f6316862b11292ff65c0823507122c9c1988801139a2f0c1bc89d517f2273c6418c971e4e1b4c34484b302022e3c5938a8514822b045b5915510ee040c56f839917f91c8e5c78b27172a2be41c48801139e320c89789cd18c2247c6668b8106622f1c20b8a4115822c4439183e5148e30dc8a6874503f2440487c4c438c1a06148fe459b8b362df40fb8b8b0f0e15b45918b91157228e48bd841b176a27cc4f889f51bf2320c48f8ea31e4e310c12486e1166e364c10e8d3d0d261b1c39591fd1ca61f040b38575060644bc40c889d07be240c1cb93dd0616232c07982d70676014c95a4d3d966e2c8c5be8787176a27d47518d3c9b272c8c5c88b8b157228e49d88b0d2aaa44bc37a8693148e51645fb85290e5605bc13f87210e4e227428588f7231d310e2cd8b7d03ee2e2c3c3856d16462ed44f98df91bfa106cb088af50bd208d458692e11ff21b4c080837f070e12cc56d8bfda2f6364c2e587f32415232e10e869323961b1a2cdc8cb0ada07dc8bd8c43098a1b845fe859b10023f948bd8b9910020e244a0c94115cd482e35d875b24f5364e34986c71b26087c10b850b261942de079836c9b271a4c7ad86c72b56497410f8505279d166e2cd89cd18c242dc4e68c611ab24abc2ab88350efa27345e18c61139e247c6418331226a364c39591fd0eba205c0b390c324161e1c3c78aef16860e243158e75211d482e579919ba8e22dea6c9c331139a2f0c4e7891f196e1a4c7ad86c70e421c7c6c9821f042e09fc268850507be0efc04a8079026e0cf407680d306ce04041bf905297fb2c745908ae31fba1e1c64b88010fd627544e68bf918c22f0c5fe459b8162532c7df917710023f945cc919b13e2320c905881706620e245778af115ce166c4e0520b87122bcc3978af0a33702c45da51758ba2196a845c5490aa626e46fc8ab29f7f2c74571944f163d310e465856d03ee45ec379821d18861a4c84986c723fa430c7df957f043a424c34986c723fa430c3ad872b22ea2004a15837f0716422c4f88c8310320f7c1b680f3274e2b328bac75b0e56273c4e68c8318c2205c307908b976a4abc32591752a913efe58985d51629310e621908b0e561b1c34b86950fe202c45da89f3196e20041bf8fbf2785422e62180b121162dfc5c38b39171a563472989f31bf2132c559508b988602c45da89f11906205c30785b104dd310e58985d50bc22c545cc8ac8919715b40fb88cb098a1b84af592871ff63ff44ea89cd17f231845e18bfd0bd243cc5da4bfd94b22a5458e8ae30f0e325c11a91d91cea20dc34486d30aa6310a533cccd1906291c9598c36919707dc533856d11964a1c349913708362734630883921e6422c4e78c83196e0f94523872b1b25232e2b6928703ee15b457d83851002273c6668b1d16421e1c665864b0de6299c349917b17fa2c5446586c721261d6c99f90031c131ec42dc48cb83ea086c1a9933f11952ff62b68b1d03ee2c843c38afb070a20044e68c61178639d459291d913aa3a8c4e78c8319962a5452c8a670bca2ff439585491b2e196a5fec1f7070a20044e78ccd0de61a4c2b6917b1eb6490436381f5042209b41a98e0912e2035456481090261299e2b681f714ce1b842f28bfd226e45de0588d58a26f200488bcddd217f176c808c385160537761c28afc97fb02c452c8a95164a2c4c5908b1f15f61cbc1c2880123c6332ca8185790ae2108c210865a94cf4044a2e41f78ada45ec36d86d903ee1a4c3a88a67164e2be459d8bfd0d8e07d410f8217261a14142868079271a270c0a880ed01a604045c98b81066208d41c4810919d6012c56f4bfd972a2c9c36d87510d2645ec588832b07ca1b1c5c98af916220e3c0fa8bfc94cf07dc3a886930db21b6c2b6917b14ce1b1c0fa821f042e4c34282850d00f2377457a8b371646271419e815101da034c0808b7d066208d40848adb00960e1c6754ddda2f6299c0fb87510d261b1c10f856d042e1b6436d930d0a0a01e48618ddd15ce17545724ddd87124c3428280790a1a07d46ee841b217d430e07c94cca17f4c3428280790a1a42fc4f9883910761df432587212bca50ac3034ddd96262c7457189711fba0cf40a880ed046a200406989d511d6042412c804b1591299e2b681f70ea21b6c5338b91161a2c8c19583e50d26106c6c98af5070242fa6c9c92113e60edc41c827f1bb9299e2b681f70ea21b6c8bd8a6697ef0f9419583b6954f08cc89b4a679ffa27346308a67154e2c72533c69314ce2ed2553d2871ff63ff44e78ccd2bf227345e189d517f21a4c52c8a9515c62bec11a8bc706f210845538a678efa299a553cccb0d9e42f43698aa70d1221e405a86f797ee0d4a0fbc56d0db21b6c3dd86f7164e2e045c4868716762be45c98a8514822b041988389046a2f1c4008419082e273c4ea89cd138223ac5fc8bc328ae364c1bc8793096a02fc87e808b114a21e448188b9050e227c0fb8107061a430a37bc56d0db6532c88b856d0db21b6c3dd869f0ded45d63d88606a19f253482646f7ac321bdc9a488009fbb0e2457146f7868a273c4ea89cd196e320c48f8bf918c22f0c942917723362ab45388b3116f20cc41c4841b1cea2ed41ba91351f4a08b446c820b1fba1bdc40c4fdd96f227346308bb514e22ab419891770712) (ReplayFast.packedGroup 6 0x1dc3aa85050b0a4fa42a087f50d361a64307860d044628ec4e494ab2b2528ee33f8801139e27545fc927719961e6c6418a3b103617441ef8b03138e03241b552f780d21bc426281a71002332c3cd85a7295a4bae4e68c611076105433f89d517f249dc4e78cc919ce320c51990971476174458192c5163240fc899c62d22654b161fe833924830f5c1ea815324f5069e6a493f71282440492080690de20e243dd94af11fe273c664909713aa2fe4119867f24ee23ac26281a7167e194c32a88a1112223f418685df009a0f2412d41a793aa2fe4119867f24ee27345e18c610bca17440d34a3f8d3228fa47fca9d0ba22a920d3c8ff1952069a95ac77d1c0508ce119879d258d4ace29486a4a55708d412d527b852e01e2519cc8319921d2451991b6a4ef00fc01e86d0947719fc4e78cc91bae425c67389d517f2320c10191c90d522f5444a88990912250c87c90a3147621f247fc67f139a31844ea8bf91c9620d40d492c70d9a00f447f4eab95220e3c755524180d25292915cbe126f948363ce8fb6a3930fb495548ff8aa6196a2d3c0691d9a23fc2d38b6f282247244e78cc91c1e2e6456b85df16c5387e3138e1e9c1f1204707803694b70b0c52d51cb8ba22d128e4d10115e1463e4e68bc313aa2fe411a86d106f645de2599584a2eb20d470150f9801a08bc25c86d09baf123c3a486a4834f08d41bd81a722e9169e47f80691bae2bbc5b690f922ee169c6a48b7ea2ef273c88045a7945a29c455683451992320c797911d1ade363410084810a4a05ec8bb89f3196e20042d3839316862e6456a5177910624a441b883b0f2e40fc1f750f996da179488089cf21f22dfc9fb863526d21f446c951018712200287cca2d14e22ab46648c83134a3cbc88e8d6f1b1a0ae4292817b00ca22544aa8ef9183255cc7d24ef98a9e01ba6ebc5e50f22375c77c8a0d151a43e441b89f31bf22acc8358d4915ed41ae41b89f1134a320c4f9898525323cbc88e8d8d1832149415c817b0a9a41ac03750f99a92192c5468a0d0f222bdc87888010e22266c4f88d9d06de46fa878c9cf13aa27346648c8317f23184797911d1ade36345598e4b237e0ae4292817b23893be61c48ef89f7f332464192c49df31e44ad74ecb8aa611b425c4dd780d22bb43c88ecd071220044ea8bf91d9523fe6a488fe9b2700dc2d84d7da3be1c2247fc06911fe2dfc5ba8af7195e2c3c1c795ae91ff01a447f8af116120e3c40089d517f2273c6648b6f1d9a300c3a58b79146229d4558964d2ae20fb47018d59884633a63cd8ef891ff3ff44e78cc911fe2bbc5838b6d14e7080c79748ff9ffa27545fc89cf1ff63b343c88ccb0c963b2c388c9a5190635bca5c8c188a2f12f402341f780ee4e42056cb1d0f222c7a034c0ad03ee45ec38886930eb201a4363851714e653a2388c0ad03ee2e4c8bd8711081223fc37093dd072e087459d83650fea1b1c64580f91bad23fe05681f71a92583a388c0ad16d62e4c38894e90dc241f2388c0ad172607dc6a48b8f17022e243bf8b6b00d21cacb0794df0dc2478c2bc8b3a8adb03c42dc45178a2e23fa056c1f722f615b405686930eb21b1c3888a7316462ff40034711a2f607dc05687590d261b1c2b6871114e7084410d930d17c229ca388d17b03ee02b43ac86930d8e15b43888bfd881223fe10f8be1229d1c463ac869313de1c9c28294490c6a3e9a28bc2cf0eb21a4c10b91f50a0a4c32228c21f17c220ba0a0cb8316c641bc3df40ad8a2e02c42b6917b08a22df45c58b232c222e14198841b04921b843438bb5166e27cc4f889f51bf2247c4d28ea304821b3c793916b096a12dc11d8141015a1cac729857916cd02b610e8b8b157229f451c85e50d8e1fd499a80b310fa253c27b87010e664ce41dc83df0159050611d8b23157229f451c8b0d16ce15e43e282b7061623f447f88a110ee2f540a083e329f111460fb917b0e2211443708bfd19161dbc861826e97fb087436387f5072e33a2228c7110a2e15b40fb917b08a2322c35d841117fa02c47df917710012ff61bf90b71fc911462288409105d114631c8be10c6a47d410f90f10d8e1fd434a869729fa0d94036837f08a2032416a82a7013a1444aae860c8e472ed4590471183ee145c2b687230dc21c448bd85b10dc209ba391c0b11ffa35647df456d83ee01a4645876d0d76054c20190f10ada48ac93f456d83ee01a464584030c76054c28b87590e5615b437080b10e462df45c58b37170a1a1c5b385790f7e26dc4da89a518c21c0c41c827f283d1c8e3918bc793e632dc89b47239afa57722b6c1f700d2322c31d81530a2e1d64058876d0e5615b43914a67935227d2391cb7d170a1a1c57a8b8b2a4a534420a899b17ae269495b456d9ff615b22cdcaf11c062de22b6c0b11afa332a28bcd4903ef07dc2cd8b950ada2c9c5c9917b0e46145c3498a67043a0e5c36388cb0eb647f49c695490a1a063cad34a6797262c44a6f951b14ce273a28bc6e116762e545c78b81171253bc3bf86870a2e08741cb8bfd0e0213bc6c989e513ce37e47518bc69b273d9444783df0c1e569c1b64bfd8efe269c4d28df9136e2f1e8e48e3a8a2f2e243438b8f0efe2e54a778b1129ce320c28b47238ada166c593833103ee2e4c5ca8b8f17022a145208ac10bca2be4b0783890dea20045e389cf0832)) (q (ReplayFast.packedGroup 6 0x2ae45be8b850b4f1cd433f8de3133633246418a27223a375c6b784890c5a27721e0c0350b4e542403486f1006a169c57a8b73161a35c451d8599172200dc5be867f157228e42628b67078227cc4f8898519061f6484b8f77150e019449f849108ce4c1e19488d6a56b3fb44e28699275128ee8c780370c96001c5918a3b26c2330467b93069ae300d42d38069006e1bc40038b23256a35c4983cc17138a48ce0ad8341295632441ee8661053a005a7f6c69b067e3fb28bacbad0afa067433d4d71953e33dc28293608f9b0d04a5545a7806a01a401b86f10b4e463c9c08c170b6216dc99f80f1064245d44e245a7806a2e440348b7316fa2bd43788b490b4e2c8c3e6867f098a35c43cd8cf321f34a7c4f94d7196ce089433f82e9157228e47d889f313e2320c8a38065112a251c6fc8a7d147243e4851833111ad1f3601a8b7d00d22dcc57a8b9116921bc433f8b67044a00dc2d38b2305d2188c55c8a7d1472131432586530caa305c51d841b077601d4282860d23724c1c2e487f10e3e3e7c919877d0f9a356c0d58d70a60f3c940da9442877719fc1dd879d1de608ca1ddcbad114a25141dd4225a12e1d2c11243bb91e21bd45ea8167228e0fa432489e513be181c6fc891d026e43e414583ba8b4f0ce41f992b5258a2edc1ea85050b4e056414e86992806006a95accc10a161e9454f952b0e4a214c9838c909983109c214944294771e942c184bf1981169e54f815b13890ba63a48dd7044b2ea46cb403580d21bc42d38035231e0ba457682250e561d4c3ab8f8316ea4cfc7558b05071e20044e78c83148e137c58d4225806e01a41748aed006a169c37892b5160a001c1c78b1b1002273463083c100d20ba457692b5160a0e3c40089cd18c2169c01a8007163600dc378918f0c9628ec3be8839082a089497bd33f26f94ad61748069006a00dc5cc8f28a2eb0a54a4f4c178d32143460b42e98b4e00d417486350ea6364a174c0690de2169c01a918f05d21d5c7c1933f1d56001c8ba84df163945d67558007267e1cac33f84df15f6300c57144df82a6137a755d33f17e703e42da42e985d201a437885a7006a00dc5f98aef1d56001c5838b1d071e20044e68c6107813aae5b08037173235662ef8ad497e701a437885a7006a0ba401b8bf315d635640038ae31ffe0f0641b877d078135665cc85df158934fe861807897e701a437885a7006a463c174803722ea3ff400387bb231e13144e789d5139a33344758c611d5620dc41d877d082a2fcc1e091ff15f651741c789d517f208cc33f9277139e332467388eb190628cc84b8d591eee044444e8d3f11310f068c783c10b612fce5818b1904060e3c9b0924107820c9c5f985b8a2eb00dc5cc959d0cfe273c4ea8cc917f2339c93b90c1139a318441d8415258a45d49bd8d599ab24d9a8bac415258a3ec458c508d9eee23e269fc903112601348464ce9a6ce2c62174c0690de2169c01a918f0c9645d403486f10b4e00d48c78ce915de44044e68bc318c2273c6418b610caa194c5bf8a2d14e22ab401b8d3f163a001c8a38b9914ae16c456a80790c1e0e4c15488170e92423c81f883905d23fe269fc0370c96463c51d93610efa1f2c3e687a50f4e20e421b84151a7e05642e492730b61463e3aa85050b0a1284319854099d3169c01a864b19d245d63ab933f20061ec42da4ce9806e01a437885a7006a33a48ba8af715d619543298a8d14a228344e789d5139a320c5198bf918c2392c5d688a5128a463c571914717aa295c1548078a31f318433f84c514761df496388390d9a3b2c1b98de699d300dc01a8ce913e632dc8bac80122ea3ff2674cce9220145d65cc8fe499d300dc33f80690b4e00d44ea8bf9256a45d433f89d517f249dc4e78cc919ce23ac6418839231e001ca2e8eab15f62c6484b8f770caa33a28c7c8390efa27545fc82330cfe49dc4e78cc919ce27345e1864b17324c7c307933f0552463c97b8aa526f7177c544518f9732192c56e8393231d4bde654891f190628cc40d937b15a20e4c97b537b8caa2eb45ea914726cf177c56452f796320fa45ea8bad0346562295ad2b514774d8432592f707824df419082971b7a4fe21e0d361267e28ec112832107814c7e3038d870ada16e4ada945ea5ef0ff419c85b114774cfc14b8a3b0e4900d69fb8d49006944a600b9128a5d7151c3664a3b8c020f6a0d3d1f5105d00d603494a5128223fc0d380690b4e1bc451d8b4b071200d26acc9cf139a33246418a3318c2425c8a38cf3207e20ea01acb3f143a298433f88011996273c4e6877d0f3633246418a3318c2383c84b883b082a3a2c58a8d5900ea01dc3aa85050b0a4fa42a08a9f0fea1a6430789cb1036056c01a4d5994c2287459f8ccb0f3620044e78c831466332484b89cd18c220ec7458b15082a4b1457f8f771ab128ee1c48a3a9d7325642be4a3b8cfe069c03485a70de2200466589cf0efa1e6c6648e0f14763ae403a80770a2a1d54282858527d215043fa860f0bfe52b44e68c611076105433f89d517f249dc4e78cc919ce320c84b881b0ba20f7c1eb8b1907d240fa75cc9cd18c220ec20a89cf19921314975865d0cc23ae497b8b0f28ba372c9b0829d0e56341297bc415258a564a51dc0690de213140d38801139a318441d84150cfe273c6648e0f19961df42d392f700ea) (q (ReplayFast.packedGroup 6 0x143497281530c6e182a7edc62f1bb6090441b883b0efa10547f685db2466271c34c850d0e5227ec14e8fbb25ed3da66ed80350dce01a41748bc7a67e16c401b8d6d23e63e0a317cddb048200d4373862f1ed22f1c7ed4f698dce2c4c598867f1d1627cc7d84e8b930a383c9d7462f806a1b9c59c8b311bb609047458afd165a341c4e789cd190628cc6308da51eee286454c889514ba33cc41b883b0f3a18ba764d36124813a2e174933f1d161d546c94e8ba67e4b141e0807907a2430c7b480369bb700d43738ec92a9534be0fe95fa9a0f37744004a0f8baa06b2317c42311410c664d18e8a848301a401a86e70bca376c53e8ab916fa2dcc59b8b910cfe0c645c287350f22341c5a48d2f161a18bc5918a0f148e122c24289e513ce277c6fc89a918c2090438088390aa6433c27b462f970a45bc5be87910cfe2cdc55c8a7d14720eb4317899b13e209046ce88390aa60b9c0d4808b114223dc89b516f9c1a2ea46d251378e6a477c9a9870307da269c44a898524c534be5be87911722192c6978b2320f31c449714d2f96fa1e445c8864b0c5e27c441c84150f9a34fc99f900329d6596c30285b902b227145cc87b100a613f46974d3f867201dc10c94a89a0f2df45c2879116e62e4439a8ab914fa123463392a3287644742a981a9131e196c61882e71b390c666ed8b910c9600d49e98d3f161a45bc591832b1a0e4cfc8018d870c0a04dc282850b00f205340a89443138a1e9c18c829b20f24e3420a872b2769341e5918b0d00d22dcc5be867f006a1b9c15480730eae00dc5b38d0713ca37e4972866d13be24741f28f990836356c77e8bf70efa04dc13f8dbd0e4227143fa80eb2775341e3298b0d16460cac55c8a7d1472192caaa860f0c4e181c7459137026e341c4f8516f8c964bdc3ab831f0fb245ba69fd3d30c9600d4373806927ce4cfc6c386052b06141469f53e7806a4f4c3738757006e4eba9e9cddb169200d43739500a2df0fd484642e98eae0ba289bc6530caa451c745889527ea20e2846c2970c064c7c4e24ddb80d200d437394dd006a1b9caab8ec91bb601a401a908d226e4cfc2d880370a7a1de289bc0691d9a192c01a86e700ee01cc89b803724aa461c7078d6d0e5600845f489e7102e183ca8e9482a26f1b9c878d3af226d4236766864b0dce273c641908d0e56205c30790f10ef214cc30250f1939e1cac66486a703ea43c431793e6a1e301dc4e793d31d6e03dc317916ea11b273c6648e0f0dce42344e786e70c5e273c6418b1f134643c29e9c2a9139e18bc878c9cd18c227545fc89cf19062ac453a8a3116f22c7c5198e4b21e2194c32a914711f142364e68c6113aa2fe44e78c830c5e2ac453a8a3116f228cc72593d3267e4fa45848da521194fa62dc80f722dd4f4e4e7862f063e4f4c9f3462f990633242cc864b0e6a1c4435687910f2e2ab4538862f16614f9e15489cd18c227545fc89cf19062ac453a8a3116f22c245198e4b211b43c4329865521194f4e03b89cf134a320c32583fb04323adc16a80f704fe45bc39a8d6f29721c1a8b7d16f166543c65b08b63144a2a948784ddb9bb63e0c3ab864b00d200d4373826f267e400c3028181279f35b42dc4ddb9bb600dc3258ec91c134cfc80186050a0a38229d4cda511294e3634d9403271a00629cfc0210d324e7a9c6c7a72b79376e03480350dce537401a86e71bb6555a972c6990a1a11fc6e48fcc9bb73b2401b85b125ca3b2415480350dce183c6ed9137139e27544e68c8317f2318440d88170e924e9c3298655271a39ac1f48b071522284452a963aa71b28549c653a7963239ac581538d95f6296454a91751639376e01b86e7275d011610c8ddb008a4c7e106829505a94bd634c850d13f52abe0748aae808b0104022839704e54b9632580350dce4b943ab9440a5d3141454f52e5806a1b9c764864b25ee0a5c03b92e5041a098a972c64b25ee0a5c3ec92e507ea180a972c9c70bb626c28bacf772c753b2601a86e704dd35c61a094ab25ca005a4adc3c10a0a1c9a3ecc6990a1a500ca13809e89bf054c30643c186724bd403c43bb9b7a576c3be92e885d30fec18f829704320b5201acd49006a2bd40348b7316fa2e4426f82e90fb24c7c240946c85d300d426f8b23172201a41e087d30fa21cac57a8b7316fa2ae451c86f1098a1eec3ab8f830eaa059c1dd8b67000e35c40e082e91d562d22174c67f1b2e188c174822513be27a45ea8c611312256c33d8cf30af935c6591840708be116c1bf84151d923ec21ddc16716462bd41dd8eab000d0eee3258b23172219fc55c8a7d147213145a48b670ca619541748225207e0eea26fc035172201a457a8b731ae200d41e087bb0eae3e0c3aa9175267e3aac26f517580d21bc45be8b7315ea2e449c681670e5619fc55c8a7d147213145a48b671b2e188c174822513ca277c4f48bd51bf231844c4895b046633cc8ba5391833619ea7b4c33907fa3da29c6c15302ce1cac33f8ab914fa28e4325900316922d9c32986551b2e0ba411289e517aa37e41198bac878335241e0537d8b560d4a1e0c037006a2bd40348b7316fa2e441e087d9263f2e142d8860f1ade27946fc8de29ae317944ee864b16fa2e143c887111477266c6f149dd96fa2e143c88ab9147241ac41b8dfb04811f665a4806916e62e4457a8a3914fa) (ReplayFast.packedGroup 6 0x4ebe10c820f00f214e429e853309ca182c30284bd0b7a374c7e2521f872e10245f08219063a1f241b2833b048e0bec17a845710420b527c5d03100d200d437686eb226e4e9c1cb921f08120d941b6833b1f15487e9d38397041e3e2c69b87f324ba433c25e8661243d3e2e204882f0ebe2ef43b08f8b01da569c286806c9f17054c7c583c0a74f0e5c204863517c218ec10c954ea26f0e5c204804f226e20bc5de8f0181e63c0289bd13708122f844108219063a1f24b06931f048d4c16a458abaa5cb12f4957c58909c944de9829266a06b086403c5031a06201a401a86eb226e546c8188069006a2ddc5c78b95170219fc5b586eb226e2c4439f8a41158213144e78cc9206a32941028f4ca2eb27ec97b4f4d990620641a38f4ca26f2daca5885d1169a43869d59488a07f4c9c99f503180d240c45af803529621bb481f8b051a3a2dd45b88b6d0f0e29b45548a290492273c4ea89cd19063a8c6308a171eee20dc91b865523b2022c7f590e0a07f01a48188b5f006a52c437585d11e524eac5a04e7fa52a03dc5cc8e7f267d40c601a806929621bac89b903f27a601a401a86ed0dd652c44399137207e45d49578b0f1bea01a401a86ed0dd652c44399137207e45d481892af874619bc39f8b071bea273c4e693a71906318432e8661103220ec21b83df082a573a8bac4c522ea2a0455e8b7f16d22c3c33f87870ca619541c2832927c2200411d89cf13aa22945fc894519be3b2c4b051758cde2d8458386530caa0e144008e65139e27343138629190631846d291d9211d40fe5b28b0b16f62e348ba8df516f619fc5c68a79146a2ad44e789cd1992320c5198c611c1e36947bb88372bba20ec679903f0efa305c20a92e5164145d653c8a35156a194c32a83851002273c4ea89cd190628cc5fc8c611b4a45d289bd137255e4ebc9d593d2a75f4abc9d793f6a7572e649d5849724b94abe5b293bb16f619fc95789f3130a4f52957c8370ba22d1cb1b92aea7ab383c2e88b99168d44de89b93cd27a74f4c6accd5916c14f4e33790c0a79b2d949ddc5df15b144de32590cf275644da9dac66f16c94ebe33794aea7572e6494a93c728354e9e5bf8b7b139e27346418c61102e291c41b91831076183c58e877d1b0e10549725383847e4eaa9a9c9d304e54d3e1c28b0aa5cb3fb49198eea9b070e146c151c187162b620f9c29f03e544de89b93f6a31f17445a051378de252bc33793fca19f1fcc798925c8de32d1c3378b4a806b352401a8b930de21b9ca8649c381760392378c03517261bc45938b6b000e4704a1a46f180d21bc401a8af913862ddc5c0867f17264b949a78b11285a0e3c601918f10021cac9b089d5006e2fe4867865d0cc244da4e1cd4913854906437883108be072c67149c3806a2e4c5b59241006a2dac97289c3164e2e4c00391c1a3824ba694a9488a38300d4003933f16d62e4c2ef8adf173203dc1cc8e7fa64e00da4e1c03500d22ddc5c0867f26a639fc4e1942d0dce543a4e1cbef2382361c9b089c30eaa4ba273fd353006a01a45bb8b810cfe2e4c9c18b4d267e18cc5b58e7f285a4906373907c9cff0fd43ab82970fb2180c13192411386083473f83daa70700d49625353806a2e4c972934fac6e524a972c03528694b169ef8b92a573371c5c952b58526084c9c152418c02056cadd89c2a3832fbc6c389c3053e0cfc67b83db036a054c7c1938ca26f4e349d189c3053a180a863c33f07b541ae0de90c69fb70ca433f82030702378c7b4c5a513353a8617b83d69d170a3c1ea4de58c6a357c95c882719c63a840c193d49bb730544c74d078ed6102c418435786ae273a660c01b23812f1e9b0842708b516966648ccd0b4a25824eec01d01f91f261cb821904e518bead085b08adb37941ddc3410fed0c6647791de806b352401a424196320cac58140458d52149c3a7403580d217941208045006a2dcc4ee8b90806b011412080350dce01a413794dd269e01a4aab8ecd0bca0c644f989851bf232dc7458ce71a0e45842ed879115662a948354319906e1e448b040458c5e1f245918b67006a1b9c59b824117222df40348b730cfe30d455c8a7d1472376c2cc86f50bca01147d889f313e226146fc8c83123e0c6470792631346451c44e888311ee2f1c58685b90ada03e4ad392e50a0a01e47c189c5052a1a6c19d83ba978f230c195945917ee235c06181490b2e0214006828a86333324641926306310116591860f267e18cc31b8757063e00dc7d889f313e237e464192e52aaa0864a8c80448f93376c3178b7d00d22dcc33f8bc713e637e44c28e0f219e330491989c50f923da2660c03500d2376c3178b91178e27c46418b7d16e619fc4f98df9130a383c8678fdb19821e943d39443037a4f32660c0691bb618bc5e38b7d16e619fc4f98df9130a383c8679137138a056c6488cc09fb7183c99f881b0eae0c7c1ef908c978f18bc6ed8241006a1b9c034883710761df420a8f6902b60d048f48bc69ed33fb495a89c50eae3e0c286933f23e518be03480350dce53746ed80350dce18bc7b48fdb13e627c44c28c830bb62da45b0867f1c1e3a2c8e193a69fb73da412080350dce3ec4aca4f698c5e3da47ed89f3196e42fc40047c992121f240ac938ca26f1a6c14f8c1d067e3f3c390850b00e61cac97b8c2b0cc207d4048948ea19f)))) (q (q (ReplayFast.packedGroup 6 0x51ac8dc84bd1b7152fe01a94bf298310bca2854bfa88e52ac01a8dd90c6e18cca20842d28a1511ea558bc10dd61bb4a238034a9730c7422a54478ffa1724a23946b182e1374a568f350f5e46ac08681b31c721834801869b0e1a575473854ad885a50548d54dd1809e3742a55cbc10dd600d4a54c7fd25e5527e4308de4a92f1eac216885aa923295c3b9548f88661f34049548b8a621832a3ac6070b7206d4a5e42a78d2e0a9aa36c72109a21b1aa2fc53d0b6145d62859174a56b0fec95a4bc1978200d276fc33107ca3b7aa28c7fd1e692f064348bc092ef006400d89769783197c5e052358bfe48d2a26c7fd288b52fc302534da69a2e1aa20d57b003636e2a1dce4d0a2150b601a942ba8d6197c3fe8e930b912f063fe8bc12ac2505632f81b91ce54fb62e88b4aa74f0e8c22e521f88623fb404a51498c0e52f42dc5137819216da861c073218541463f98366918b10b446250318cbe3a3a7c5c42f0cca216a673c109008501a671c81090b9100d601a803300d22e4c8188b6b19ce42945a686351f162c442d88481292d339e0198b6b172640c46738bbd0c7617445a68c53291134765fc8ea30f164b1c16d87c099cf40c401b9051006650d2416d28b09ed151ead385b8806701a40198b731e5201a40198b6d16e600d437686eb2062151c5b78b5f16e2131490f8d1d160a29b45548d13237e48dc32a943d065210844008ba7115627544a38bf91d962aca2a3c03300d22dcc794803300d200d48188b7316da2dc43c38547105a339c68ec9f3196e3472673c761106e192c91592d4905b01a4818803316e62d7c41680370ba216c45a0482d8c6a463a2a3d03100d200d437591370dd900ce8188069006a1bac7c580330a8e2df45c58adb19ce2e143969149274e20b28a4d14916cd4fa6037928b92a6240a8a4c6352b31339e2a38b7d006a2e2c0198adb1f1640c403486eb16ce339c3958bbd0c76174c416cb490f0e16c42da84e11a4a4fa44168606a2472ef431d908d97be20aa673d031006e339c828c6350b725034a2485052b4d339e019959b0a8f151c0198d588a8f40c47c5803320a2151c79085b50b6234949ec454780d200d437584c520623e2c019908d0e562ef40b389c5224637d43c389cf13aa151c6648ea317f2339c61591b722421efc6ca8cdf040a15cc0328463128e12e2891c03500664f322a3c787139e27546648ea317f2339c61591b722421efc66f82050a3e151c891508d806600dc84685b11e4143164e68c6123054236019903120a318d4790cf210bb217445684f2d8bbe176459f4d998c0e17240668c4693db40842c4855f0e3d27168a48b0289b718e49ae8828806740c403480350dd61bb402783a309b62df45c5878700662e143968d990c9627149f491bf176a105459183f91c0e181427790211576269c4c28df913d9381e5f08821063a115a6ccc72d2bba3864b2589f304560c0c6cc49c5938a00dc01a84db171600cc5c2872d16fa1e1c03486ed0dd6013c9f48d130c961814277902115761394a8889a6938b00d426d8b8b00662e145be80690dda1bac81883a30c722f84637831d138936664c28e0704e5271601b872d009e3cb40fa82d504e60bd617a81e9048d150680c9050806701a401a86ed0dd640c41d1804f006601a401a86eb09b62df437690310746013c7c58037218a305c5c587870746013c31a863917c231bc18e931f211a27145918109026226ec648858909ca12cc5da8dfb19bd136e03480350dda1bac8188f8b09b62c1c9458b7901622d845bd85411bea273c4e689a518c22aec6e284ef1b314a2e1d1804f251600ce3af8bbd0c7600ca945cb610746013c2a090c5905e0fe4637840d0a0a182cad391b90261150631a942e89b701a401a86ed0dd640c47c5928b09b6505433f83a3009e1504a1585d127da16c42508e0f0eea263c18e82d1186243141395415806a01a437686eb20623e2c94584db006e013c2a0942b0b625052a15c635282b17449f6c787035a2d1458a872d27d22ed22a0cb6316061cb49f68df489b701a401a86eb206250541fc8c6f081a019c31c8505006e150426d857f2b561fc430591b90b95505603480350dda1bac81883a3009e5054a15875f177a00ce0e58135026603d40c08c910b12182c303890b006550aea0a882f2061505603480350dda40c431a863917c218ec3b0831d263e00dc9458069006a1bb4375804f1f16305ca0a8801283f3cac2e89010a82b273c4ea8cc917f2337c4f684b3204216242ae860d2906500e0ad8096a51700d403486ed0dd640c4a018b830cfe4ff45a38635251616d42d880f50942125cb118e0f2c92263c19f8c61237e00dc03c84152089500e1d1940307f231bc03386390a0a209cad3844f1f19500e5b283a3009e500c4178bbd039604d407a93d2a80718d49e953f99bf236729fad0ef15fd4fa64f989f5130a37e475193e8a7db1e1c4e789d519923a8c5fc93e98f7e15bc4f6c67f0f0e383c4f64f2d8cfe1e1c615898f199230c44db86cd1e5a1efa9f3cbbd105d4f565b293d38ba22d1a9d7cb190ba22c529d3c5d316cd3e2e8188069006a1bac37684091f16487c9d3882f1df60e5c9d78d0b06ca0db419e871b067603f4a7185b0a75f09b49d7521f8812013c90f882f1df6013c1cb9295275e46f41b2871b24ba4084485847909c9) (ReplayFast.packedGroup 6 0x279c5b88b2f16be42545b745a7a5ca169aa88c2fb048d54365c687871729540e5b8878716ed537629f877a8b4f410ca3182a11e6a169a7d0c6971f41169e15093230b4d4b9699182a08b4f52fc2d352af808e025c95745a78b4e0a84821942b0ee200dc8618b990b6218cc99f839b27024b943f9880306ca0b2422b845f035e0732a69d2d516ed4b962d390430dde50ac3b880370b6e03c42d886331732014486193811f263bac9cf92e4a99b02c43bf8b88a857410ca15546d8dba366290ccb8315e651a439145a78542169c79ac6dd1e6943c634986c71eb6087c10b930d0a1643c46f58094a1e31edca3645a78b4e2d2c87882a10dd22ce41248b750cfe410c5c694bf172a1e1c5408a3d164a0d145b48331243143c62d38b7520862e34a5f8b950f0e2c9415087fb15ee17242e28101096633744d08ecf21e1169ea5f9043262e169c1509323208652fc5bb942b290152fe15094ad8ff652762e48e9b10ce3a4aa29d5cd149d319ea89866f0de22cd46338b648b4f0a842d393238dd23cd22d3d04328560a843fd85c50966169c3378b6b169a2e2472c8e5b2645169e5c18b8f146a29e455a8b470b4e2bcaa15c6ef05421fec2e284bd219e17247d195cd02fd465e8cb8816a62f4c5c5934977802e25da98bd607164143c611a92e0a0870a843718f358ff636666cc85c89def007c0874db988362c526ccc5c510222fea625cb330f222cea600d04316ed2f665a287911699147e31a8ef688873004a2142a787022c32150c0351782110c28f82a117162df45c28bd91b321b8459b94f316ce15e415393cb2636312a6cccbc108862e2c1508b8517b22e443978b7d006a2bd43fe85c917f613bc7de8c43934e37e4a684bfb8c0a4c5c30642d584360b525eccdb90a3d1c365fd94d08543147c01a953d05411abe6fc86d28543147c5e0803505421abc37987af0f5a45ec3fe870c8d5f00d415087ad0f5e147c01a917b0d5e1b843fe8c42909f0e641b342a18a3e00d415090f08a3f110c5be8bc1006a1bb4427851f29ba00d44318bd8909f00d47048035088653743d687af28863cd42218b73172253743be8b7d17822e2c39f860f102e27946fc867f297e00d228fcb9116e62e2c5c2872d0efe2c8c12485e50e2226dc3e083030a3e183c303860509de30644d389a9130a279c65293b11eca07d41cb83df06da52f421781ab08a9147e5c58b850efe2dcc39687c10f7e2e44427888f0a3e27944f38985135232947de8c1b05663662a0ac42d085e510a9f4c76f042a1b1a80dc21f0d8d350e2b285108887110c6a18db9aa7a00d26ccc545050a4fa41854d439782406c6a186eb006a36e430386050aca1ff46cc4db99782406c6a186eb088600d431c863b263636e26ccc5c9237201d42e284bd0a21350e5e0901b088600d46a186070ffa1724a6091b91b323bec4174d43888600d46a188212855350e221803510c6350a6dcc7fd1b714e7e04d801f0a0e057430652b3830601e280dc4431c1200d2768c10d2355382643190248a4b14949594dd9a0362c1249ec7ad127932d634484928887514c5e084431c124e7c65a86f30efa37648bd80350ffa1724066949d0fee50544e78ed1295d50568678ffc9da3320c4d28ed10c1e3984709934d0c0a1cbca694ed1a82a3cc402140cd819a3b4430694758a62181aa29c443178238249cf87b5013232d43798dd922f600d48a487fd2999505640b872b0d8e085ca784cb59bb21b841378443178238249cf87b501323764625c03522f6452431986370dc21ff462587f71d8a32d2625c6951896144498c539f888600d498dc5692635382601a87fd1bb2382422180350f5e1eb48bd870ca063214c303470d8d26305c2e487f7235606cc08680430c1a079438686c6988700d4621920310a63cd630381b31ce538266ec917b17821bcc357826e988700d43fe9203282a41742868d8718864e7a357ce090436424a221cdd9178240c4a5684430dc2514a221d031295e2f048188b8d16d22ce42bc86f3295a2e1c5bf8dd9054f1dfc8bd80350ffa3a3c79a8443087a5054a3a842d0c6e4cfc10d82a70e561abc3df8e71136e3b144d2860d29a713bc7de54ad9bb245ec5e094d30de652b481894aea95b1a4ca5654d3a06237643709556a063534c01a94fd206154063fa86b306c953f625f946aa06340c4137546d8d2651b2465c39711950a86349809d0a1653e439482a129f707bc7385031a062534a7dec6871f7952b68858637267e47f484982c30e4143c63fe8f35295a1722818c03521e240c2a7cc50b13f543c65e080351bb245ec04d9149267e183c04e87fd29523cd43798443087a086c153872b102e279465b90f0854f424c36382a705a92f663fe8bd910b152fe36684b328d552ae5878b9915b950b62858a6a9bb33764a164bd985fe50542e48bd9263646aa982c1af037204ca6eccdd9260a52ba945d28b06154c165e094f90ee200dc7668dd929561bac37680350ffa52fc9fb877d28ca415ca7d89a713ca205c3078e61280e4c149a654fb9bf21b346e88f20a9f352ac6ec803529ba1ebc4208f21277b4ef42e454e7872e083c1b654e1872e54faa6ed4ab29a700d43fe94be9d7f2dec5b68e131d7d52fe01a885d085a10bca23d1ab0b9137665e0944729561bac01a94bf0f6a210404c8dd9299b18dc3198db98b92)) (q (ReplayFast.packedGroup 6 0x54b43fb86c306b227fab38c6e5014153deaad94f6acdf2d145b185d315ad345e68b934cacdb126483f406b8d2e01aa750cea107b559ae2e485c5021212f4188806b1f89009634c850d1f761e9c01256699fde172460b8ce6accf556c5b5447b88f64de2b32c7e316c1598eb31955b0bae2b42b31d55b1659262e4c585d3138d59867e281090b9558c65a58b7516721234a1256238e6a2c22a03cfc5021e24429a6c81b10324d3439a9406a2d30cfc8b455bf844e54f2940c5c50b9258c425f9280aab7556c59485d31595556e2e7955a9af317142e488112c4535363fd86932b7e1d44a8394271af218343058fbb1a99597e3b986c0acbb13ac27485350b11596637480a09d7f3afc5bf56578dbe0e7caa156558b9e2cd2aecc5cf165d553e2e78afca993576479d528192ca3a7e30692810c0d319e3788ecd29923a7c63380b12a9d594e7dd869caaa73b34aa9563dac7a2d32b27c6cd16d959362e4963112ca043c306860701364a02b24cb43169a2d14a91d5231565591e2e78b329de72db45b78ef31565590e8128b0aac7b3b345c08b7716d62e3c59d9585171157662e795d9166158c62e285c908f2588e4b2860cac1f1fec86851238dd2202226dd12309b538463498e112c1e182aaead5d5281d586e22f8429244938067008838a16b42d440d5619a7122092b08c50b0c15583e0a991fcac130e9c4ff4e9f9d3e2dc2b03cbef29d626f274fcb6d16be2dd474f8b2eac03487c00c948d2b591bc63788b42aabf14347088f5b2a8e557c7f755f98b0a1f9aafbc7651e095796039821f183d57861fe807902a6162aaefc6930eb61414aa395ab1c22557c27d860d02b6586a93fc33907fa49fc1b3821f01e601e21e0c75b0781576e36380370d85575630083d8ab9f47a415155c19122225402681ff04b956fe36b89aaab771994ad8c43310b1136e26d8826ab5f10ccad6521fa43e0d040ad8014ab5b056448480990cca5694a4753738dd24dcaad2c50d013d487e3d7829d243e1a64ad0c50d0e51567e42994dcab3b20ec41b84150efa3fb2ac3c32924451bc63788b4ca3b71b7c8ed500f8662403a7bcc21d0dc21b1493e932d09323de276ac8692b3a0f1476a94152b0d56764348859078a50524d5c693135556663979069232d3cd66a393031e693c5e1cf8f16ab230bf442b4991874a2642763c42d1d8d56363058dd3188d562e1d38fdeab131fe42169588ab07005c00d9582ab132194ac3c7ab10ad56163bf95489363005c00d80191361560e00c89caab031dfc5a2557f803e00841a1557d8a721622abbc31d043638daabac9a911a953b62518078a99b1d0c1028c2a9e9b00ac7a648978f32225a93ad12f24e952ee02795e0927b055c49e53d78eb253b20b1c01d02c518be31a862e904b20946ab53018db24c02992c40726494f061ce93c0a70b16349c24071865e01c29bfc7bb29994d46936937e9f971ff47e5505ba7ae416a521c7f51485432e89090ca9ae3056c6b852af80824aba49ec93d2bed058e9a881629c0f49b470351ed814e47b27b1c4271ec5162e19c858aa7c706cca5d520f8036483a9c5c9ff27c52096412938aa66701dc999532580e64c928eec33923b936b61a28dacaabb1a2caae5107884e441a131c07704c531c603b8c70aae716bcb1153198cbe4c62561c32b158501c62c88070a0cb416c83255718c6e314a90fc7af243d1f2618e87c8aad70cacad65429867650a29bfc2d326fd4f6e3f893daa65f14fc9975253888a494a7e7c69b1f9d341e4378d06a92f21a4a4b53e98d2e4fa277cc5191df14e4e19d9392a5f3027497c406f8a3201baab2c1ab2b7d3ed623a8fb4a4db0b4c93655638656188c9048e6a9c6f0e8c71b50e58eb24392aaec78b046e1b3aaacc78917591e563ca823b28ad555e05b95faaaa72db45a1954f96c22dec5bc95491661552e2998774a0872e3c8218b7aaa931cb49525323a6462d82a15c7e71d6a161a6e7c7fb054250ac1bf839b074a552490c88090b921714438810109664b6484a94e9000e1e1c57182351b9d55263fd82a11ad537fe6ff9052aa8749f410e953d84fa09e418b8246a4fb085c93e55398ba62c62857c6930ea21b043619507215d54c639587beaa5b1a4c3a886c10d86541c10f8217261954ae0748366aa53551c2688726aa4f0e844ff5525875227faa8fc2a1101154663fc8d6a94f72d0457f8b4714f62b9aa5fc7f9101d4ed65b48b5f16c24ed45b554ad87360e94a3146f18de22d02a36c48d1b4d50ae1508bca81fb03240c080fca6e70ea4407532396be2cfc5b58b0315d63f6c5b152e5a4964b94324524b8a7e492a972c1910316117a925c5370fcd48fe203818f20a14096582872d1611350e6e9801f1a8618322d3c63917c247d4168882885430a843fd85a70b922fec2e284790ac224344369025247d48660038b1ca0f32cec5a692a516d53cd679a890d10da0e6c86e840919ea4dcc5f08d2105a24c9ca368364a08702c490c4f3590d6492c5f0936a8b4f52fc2d38f350541169e2d38b81163a0a848218b07264617a2821d2e50b4e2dfc5b6904317022c74a158b79016241e2a36c0cb01f93cde2e78b308b4f0a843fd946d054252b42d34c6798ce544c7308f370cde501a736c67f0cde2d3459d8e6d16d554563fd9444a12b57ac5c74c67a8ca544c79b881718ce) (q (ReplayFast.packedGroup 6 0x56b49e540cd809e12ccb2e4025804a373c32580cd087e30f43578ecd12ee1bc49da9465295a3c544c549778d5e10fc01280cd10da3cd44c8954129d2001caf1890d24322bec7ed8ae28d5f10fc61e80251b9e197432586ae887f00943fd8a43087d2436a408b1a887f03340128dcf0cc21fec21f8c6710da243479a90dd1d023f544bb8be124da0b3422f83a52ab64c8a4bbc82b0816552cac6443f804a03346e7864b0ff6351cadf843e819b00946e7865d0c961fec9818977187a1abc37893b5295a3c54a318a631f46188c0668f9d0fee293c775867d2b5203a42598bff261627cc2e98df915aa388c56c4bff971e2ddc6588e588d5f1fec75e96090dba0e6c1d29095243253a400380510f0e4c2c571965d13e608d425986ae92ef00943fd8977148721c483c8e811cbe53da4bbd30312ee4ed4521955a97b32e3c39f8b7694c72dfc5ca8af716ea5434ac99422819b1fd419e80cd1dd5290e5318977260600946e7865d0ff6290c3fa80cd24b9298e4bb9303276a298caad4bc7960e2c4458792d31609298e0128dcf0cc219749818977241e518c18b94ad276a1bc432587fb1d02290c3fa8a63068600840f781eb03ca130c13985cb0242434c3118bc708aa51ec395881713be31849858b81171e39b45bb4bc787be10f4b1f877d1036277c630930b29a62e047368b8e94c7007c067961c94873e743fb84c30d3659824bbc0250ff625dc83c952d0dae42ba4bbc7fb0d261fdc0128dcf0cc21974b39880507363e8c19e897722f643c48fe86bb080e0db40c795a70a1a02549514977804a1fecb39880503db0e6c40740cd8a1a557cacf871b00ea01cc3bd409f85fa1ca2012c0cd0cc21974325809f004a25dc7038c3d03da1bc49da8ecd28ca262e79d88f90c4624cc40b8b8115f227949bf929e9267390c40b48f996fe2bdc11a941c83db1fec75e806b2c121b74a0388090682056c00b84491d41033604f8977004a1fec94085c50b920e9cac5810b2c1212fc25e80cd23561914775842705320cfc1ea87fb101a1fdc22681ed14c51f665ec8b42813f381c4bb8025013e192c21f88710ff61f6447c833907e60e6c88387f71f26594a47cce0712ee009404f864b087e21c474086610ff61f642b6810f0cba0eb4b18898b048624cc7dd8427063623e41808a43244a2f1c29f8edc94871fec52183d30c1620442e54a438ff615b43d987f691f3109c3be82f911f20f7cabc83d893170cfc00c87f7084e0c6c14c81ed06020f543be83df11f352cc68b88368fb3381c4bb8025013e192c21f84df90e211ee3fd8cd2887f544caee89f31bf253fca64903c84d728c453a8ab111f107c65148a6d155223e204fc7d910e225dca8a8853004a381c3fd8e81087e15b404f833f0fee079c0f88d4f04d61054214810f0b9a12ccb24932321c64c8ca5995232c8d09ae1d6963107aa0f7c9bc84b304d62d0c5a28bd907922d0439a8a4284d709ac5b68b7928da2cc2135cecd29664d344f28df90da22acc5ff409f90e23a043fd943108f61fdc04f8429084e09aa21fc8711d0254543fd86d71016586c21f8429084e492c90186491a76137a3ecc9772a2a214c0128e070ff6319c03587d913161a54a18815b0f9a1834213853105464d84301498b8ff601ac3fb833904421b0c8bd8be28fb314fc3bb4025804a30f44bb8e07004a1f6470886610c960eb43fd91691f8a501c7dd8f9d0d32143460b9609053a551c19c872909021bc49da872b0efa509442195328fb31fec2e285c9097e12f48b48e392b9a48cc2138d70804b25dc6a688710fb2009470887fb22d23a044c54e118cc219749198427002d262e4c589ca8fb31fecb3b91691de61d549bc87d9008d35364bb8d4d0ff61bc4708864b0cba19848b48e129c2335344bb87fb22d259d26a6c9770ff634340358d4d2bbe0d04779865d0cc2384421392a29c2325dc3fd806b1a9a577c68683411de6198432e936125460a7404a83d90a1a17fc70852a380363f12779d6692a2925de70387fb10da4c0c6a388251d0215b4214842712ee501caa8964c92ef21b47408e07104a10a43fd8d47260615b408784271e6a3bcc25985cd0cba3eec00c9583274644a44bb8a5f086e3f6c4de4ef39c0e209420a93032c9235247038825082a24343958d47260658f40588ef32aa64a8ca918b329c0f1fec1d28e0725ca0fcc5d194291e2a41e463392c92ce94b9670383a50ff63c54972907925923e3c63352c98ff641e4330865d0c960e9478a8e07035a45a4b398e12a0f30e949644e13a76a483c213829d24663bac34c850d179a1ca4395877d20f22e045bf8e131c8941e6b3c86231c8a2e3c5bb867f20f159e65ba8b8d167219fc95255bf874a3e3a972c3a51e2a381ca8a95bf2ce6319c43883230dca4b92b39c3a51e8d586e3fd806b10a61f3404fc09f021e330a04fc09b01320564049809f054614c45eb55bf9c0e0e9478a951510a61fec8b4961b2ce6014cb3a86e52b7d59d67f787fb2a2a567cb3a8eeb2cef48cc0ad8429084e3244901567588f63d6ab39c7fb22d2381c1d28c891a1a3af443883412a2a577cb34c64902a61834661850d0085586e3fd91691c0e0e94b388f8f0b9259a47f781090086545423d959f1eb5381e1d2886d121a0fe476d8e8117c2381c18e961a904b21b44128edaaa5b1fec36b86930ea2) (ReplayFast.packedGroup 6 0x35a25d5c43f0c6a345240fc0d10c062e145b98b8b0e5a2d9c32f843f098a16642f2904b17222df43bf8711136e1efc2b991c32405180e165865f087e180c24b84a103b24cfc2d791751d6e056c1098e3883b310fc25083fd06725474b2d829303b1180e16583390b624cfc1fd84b10ada197c21f8b9929524fac66044b188623a2a062ce0701890b2e32f843f01a20b2c25285b10c1e4cfc31a84b1170a2e2c5c88b7d0e5e223c343877f13ca279c6fc89a929a21c0457a84ef0dc21834633815b266912c632f82cb087e12942d8933f0b6e12c410a815b01d61834810856109c613943708050896310fc16584a50b6e035432f85b10c0618cc44484b10e5625e41c2832909761a5c34a92ae89771b1c0fa8c6c8963197c44482cb087e12942d880d10c0618cc99f860f09761fcc994856d0dc23ff425889cf1906207c1ef83d5282e0a3c4e4c01b255d12ee32f8889059610fc25285b10c0618cc99f860f00d64abc34a8c670dc22eac7fe4215813a10fc2528e430976319c10a8293067e5062301c635267e10fc2528b87171a2dfc343877f0c06325c57b460384361b8463386c90d2e1a5493682c70c062722165c65f087e131406885990bca0b2c5c28b8b16ce2dcc340872d1ba22e445be877f0e2226dc3df85732406183c30284ef1832269c4c291d6a4071a044478d6913ce26a46108c189ba310fc31a904b1a2b534c302456d886605648f442cba9ee18d4a3287710c6618dc307865f087e15b424084971d9a286c68a809d01320b2c44489e5012a480c40f4a1b970e2e345ba9495161d15b650d94f70c6a197c9d6801d003e1f342b6948f108a558250dca1b087e197c68ad4a90cbe1ed43fe8e66943710fca7b860f0c6e18cc31a809d0b123b34a32877114363454165c985196e2004a1e82cb0d4d286e5878dd1070a286a165c1f5059537467669465280e2dfc6e894c2a9ef197c302843f0b62534ea54899c98871b847de8c4315e9532639789e713523ef2a59cb8d16160f945904c219536308403754ada8ca3324641881728954a8e9518b7ea93b56bca2152a396f62c1c58e95d316d936f66de809d0a164a8c04b87251f9203c426895c4a127361c30286070a0a05347c195b4983b087c84946638f5a142c60e86629b331ff46cc548d8bb626c2a45c6350ec25942a40c863204d518eafe83bca8531fb41dc520387be505a82ec8db175938ae2bc8e2a887f1ff432f8d9901a250a431a87fd0c664cfc32f842b07ea518ca28843f1f323a6c2e4905d0ad211cc90183130b6e51b608f95b2a8c710ac5e088690642216c42c87a90fe6161c82287e6a89b1a5c10a86c2a853197ca265425991601e441782cf0d85508e431851ea83b03dc1b65417867e006414c948d07a9501e5ba8b0f18062bdaa01d5cb16314d3619f9228a5cb0fd418984549d83072476052d3970a2dcc39a8b90a5932e2c5b88b831616505c5794bfb97f6144474f8075237145d619c8eb707f60b0c1ed515d930a3292331c6630f5a142c8ba860d0d32500a81fc0170036010280ec77f1e11401634992fe9e3b400c99f91669d073a0c53b4343803e00841a18f9c991f03ac2db46b5a52a03dc1d0903f07422e6401b880e8ccb35b43928d6d0d6a1ca2283c6b5006d0f16664857922b9034643387f901a2198c6bb951e81a3034433288670ff24b4c00b40d18cca219c3fc80d10cc635dc64740d18a0e03441e286652376219c3fc92d30032219c3fc801b0f6a1a7442b8c890856407419889708a0f034433288670ff21a6c34c8ec72591034633288670ff21fdc068801d067e141c00c8663191f21542b291e68a0f1fe4433866501a2141c3fb833f200a0cec00e83c5237610b442b82f325ca490c07d45079d8e00643318f1c81a31fe443386650a0e1fdc0688c8f0682401406583c525cb20242db917b0ee200da647cec7002e198c64745078cca1fe49728663012e141c6bb91e6a5cb1fe43fb866510ce4b94763801b24514b969729323874a303a972c7f90fee0c9c1e286652376219c80e92d3885a57d28eac5791d1a47543df501da252006c92c84370f6a008c4de94d110ae08d41c389a1082a40721e2c66510ce1fe41e295890032006c00b92c9808e54d2332c8670cca10bc80a52a38c1a18140c2939ea53f1a04aa452338132024c1a092329c8f391c41b5233ab9e0f72857d0af168d486614b87570e41426684c8b769113056c4448beea41f0a4c1ed4889a91622226b8cea11ae1441e3c0872d0d0243c63808a671071438e4368edaa1bb027404d8e4d0c09434e1948b04a15f1e045a24a2394462daa273cbef0c0a547402380412042139a84ac63926ba2f8431d8bbd052e5752605c7f72456302c3b0882e9e6b18340ad83cf1c861fda625cc4b16613bce2b084e2996332c456e4eeb8d0e1c0a76ec2351c0139b67508603067e0252721c6950d2e025a67cc34119f1388e11a87871c01384e1ef8c29985220ea5edc7f30fe20a745ed4e11a4e6181a703cbef05320a3ca7580949b9f2c6c58e8b27164219bc5924187830e117a6a6c693052e47f43934d478dde202269dcc670d8214cc03c4d17971259145884a9786522a5a658cad515b219bc5694c678d8a0b443604bff8132026cad24a43843e0daa4c5c3a91f1d25de3fd80250cbe5272357c42b10b110fe04d8bf50866))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x110c422949c88871de43fe8ed50ffa197c73387dd0cbe1ff473380c50f6910fe3bc8b670ffa031432f8443132610fc3fe8840887f1ff432f80c50ef2110c21f84d888872184221499396e61ff42e28b8b087e2e14340802316922df426c9585097e2cda49ec1591d3d22263b387e0908b1eb473348418b8a1ff42b485611e6a51423eec5690b891de63ee94fd0ef11f7632f80c50ffa511c0118d431e411de6011826e837306e40da815d18b5147e28f94508e3344bc69e927488631e2c21844db90d257ca21fc4db0ef2510c5ff84330e3210fa3bcc4db0f5a1de442a471982b224243ee80930e3233e23eed0951815136e3f984db245621149bb47798a162ee49158821052e1c92388ce3703c2091a331c1490779147e8a187b48a230b0c1514443ab76110a26cc7b5087e510a246c153191510fe0ac843310ba384431c8606886308ec96343fb966e12345b940c5804625dc32f80c516ce1ff41fd8b911daa2e2c216885d0f5e2e145be802316924aa44f28df90d0e1df475743fb8ffa197c216886310b1031632f8c43018a027432f87fd004609bca3585c9097a2fea062c431018a1eaca2840c5818a10c4011921f07f651443be85d128aa06b464b8ae6818b0fec32f80c50046487c16b8b3f144a2a945b48b6516c62f4c3fe8687192e2bac21f8ba316060e1440089cf13aa320c751888f2392285cb01862b10f510fe5b48b5f0e22266c7568e3a87f7008c9fb40c58cbe0312162c04f2a8508a660f821b00f10316218886307f221643f980c4844f079c11340c5818a12c45f041898eb250fc872415788ae11749b0938105a60624209410d96c62d7c5818e8d15d503461628b468047008c0ab87a301a22f040868637267e3e0c4348228821b055c5dd810d0cbe008c3d190931326361c28f422986421f7a0f5c45b024e115a0abc65f01a210fc0118bc1293e055c25284a1292e21a40f582290c0a183431b933f064234e4abd8bc5248908a643495c7133a160c69c87dd06421de20f5c02310d210ac92241578cbe03440118bc1021a055c43481eb0f5216c431b8633288210bc92241eb804621a421f8f8b229218dc99f8633064234e4a20415d87f618320abc10d0cbe034421f80231782057431981570452056421981eb0c1a49cc42c83fb0f9e138a0abc88902b6055c30642298cbe10fc08694a90036006471c41eb82b210cc939885c82bb18143038bef02b239340ab80190a22011c81f85851f2d055e2c18ef2821b008c32f94968047008c21f89c9094a1284086865f03d60cf4078948109b20574114866302ae570a331c01713261eb46de933e845310fc4e484a5094204340f580230cbe52040ae87af0cc61fc45d5415d82ba1dea0f5c43f1392043424b802303d6024c3fe8fa283d72724086865f045210fc011849703d6147e8d580192a6d08a6011843f092e1284a1181eb094a026490f87af012a56f419d877b05a60b44114836b0b5e181a0aec2d305a238ba086c65f02ba008c21f87fd29521724086851f002d198e49e95d72005136690f8a7e82bb008c32f815d03d7198c68a415d81a210fc4e484a50cbe128424b84810046057442095af01260a8434d8e0700e6374c74580fb1d36530473885b5096613643be81eb0c1e390c50d8ffc9d17210432f8d429ba72e2c5b98b910e7e374a721c20d063a09da703d5e92005210632f843f1392125c01187fd1c72006428fc7af1755057621f89c90cbe128424b80230c6a147c303815d029a06cc5de95b5108217220aec65f0c6a181c4e4843f0942008c0ae80732ae23c720aec079291605726e9cb0d16462dcc5c88b7d2ade46da4e4c9c91742272432f8023087e1ff460b8fa31c7134ce39f867f1a6537465ba8cdd16fd311e72d8cda9393197c623843f13921ff4a548ed10b9129fe33195af002d27264e493ac9437273c4ea8c8317f24a8c366867f16e22c6c53f8b749393197c2d88c47004618d431989c91a2a162450d4d438ffa3f5a68ac09b0a16479a4e4c023087e198cb0095af1391311e0118c438f5e1ff45d5c42d10b9286e150843f0b6e13b408e8e72933f3d348db497d8dc24dc2301c38507162b1a065c0cb24510b2e09284e48047180c011865f05961ff421f84a50942267c31b897d2b8e4f2c6a191e6933f10fc25286050c0e55a4ae382151ba62154a718c4708823e4a4bec85510ba110421e842d085e3e4ca20939f012e1a746f5481f970e2e347de8b7e8c07008c21f80d105961204252881f170a2e2c5b986810e5a180c8f793b0903f10fc16584a50902008c301881f0c1e3b34a5689cf1002519450d943d23de53c240fc43f0596197c68a46038596008c2b6d573194113f610d8274859716c4011865f087e0a8416590210c02138c1fdc56108f23a7a165c65f0c1a44dc011865f23ce4f2ca604215a79606d442e41d987463cca011c65f087e034416581d9094a4a9c8618603042a181401184ef170a2e2c99a8b7d17221cbc6218d3a842b10fc2528339267e18cc1fd856d09620854a0b89c88047197c0ec82cb087e129495383390c0a181c2dc8159004601dc1fd84b1042a50ea011c1590f6213f4299802309cf085c9374023a9d6581c04a897d0046139c343877f0dc2325c89446038c6a322c4cf41d98596197c0688ecd0c062e2c5b9881f09022eac5c881d90c1e) (ReplayFast.packedGroup 6 0x46c10c826700f2115424a82a508ee1392650c25f0dd2170c9d58bc504c2042429a8043097a31d4085804f0cd61f2604e855d048e13943e4849500f131d62048863259e2fee414853f0c8509861308bfb054b042c084825f0dd2170c5e2815f0746013c63a8ca1062e0bec13987c9041e01e402184950a0612f4152847e994346ac21a84bf07e60ce41ed8297053e01e402184951e8531d621691ab18c712fc6054bfb84c2097c37486e12756042c08486e70746013c3b88bfb00863284107948518c52fee5e293ab04be1ba42e186e1009e008425e82a508ee139424a938100f208643e493f1048d2f161d180f30a27072c7c64477a94e11fc29685590a250a9625e810b04be1ba42e1804f0fe211dc79884e50aba46ac216866a84c3097c37486e12756042c08485c30dce0e8c0278c751942008425e84e50ade2fec03a80770afe14b40af91ab08fe0c5c3f886991e622edca3282a50c9609847c6845507be0d84139822b29ea2f144f28df919f234542e895ef16c934565c58b7d17a22e1267ccb43168e40745a242618fea19f40e0811b27860d9c0fa826107be0c043be8cf91992320c3538bc516e933e64c189b70f7e398433d8b6497f70e8c5fd8f8d0396112a5fdc3a301e6046c5fd4ca1a4ba010c1079383235612fc272857f27020d9263ac10b02120e8c0278c750236072c65091ab08961254021820f2705328604e8ca10042125412387c900f1328692e933c98eb4eac12f86e1290a1ba408586e70746013c7c680f317f61254ae6820f18c74e0c8d58c0b18b71bc4a588c438ba24ed2605c7fd0cce17122e1c023006914d6107833b0812501212fc10b0b8614d412f84bf2355097e29a825f062e38dc1078109097a16fca1845c38746013c07b80f30236302cae685c3097a13a2605c021041e49f46968019097e3ac22e1d5cd092a4e0403c831d0b852fee9c094b900f12fbe4348c74978b3d8440d45c38122091c13d4091813a026418b827b0122115229ac3a3009e3e3427584e9039614d4225d381277e01e212fc3a3009e414412f827b08963e3212fcbc507461fcc1b4825f041e4144a70804f089e04c40278247013a0bf47af85c32cb92f161d18f8c97770e441978e869773332479781fd1c1a320c3408d6f1b1a14941a383ed12c2226482c912c975707d4a94867d0d512b2e0c885b4957f1b749944a7f81f20e8499d813494f716345ae4a1b881221b441449bd8b3225da4c9d5c90b61218658b8a47160121265918ac3161920b64238849037d18c674d85cb0cce19a4067804323561ebc55f462f8d2647f4363821f042e4c3429880788a8b2c5c3278b188067008c019917b0b6225da162c2c513e6151457c8b810d0e4dfc64b454581622ed458e944f15c50b16a178df90ba257c2129c11d0b8d033612982c50a8a2d240118b931716192c5c28dc513e637e45b385d30b9e197456d8b37006a2df4a688ab3019a2bd22a2cb910c6a412c650862f27b250340c08c8a858b0b145b293d3058a094c5c68b650bb618c459a42c58a8a094c3258023105a218401a96051e5a09bc1bf83891326174456682c515cd264e56882c515d520b6325802310c220b42e88f2b215e332a416ca232c2a2c0a0cdd37f170106660cd819906ed1516129864b0a8a2e1c5b48023172a1e042ed8ccb16720e141c584a52955151612985450c9618d4011882d0bb6431440085df0c622b2c94a8ddc905b288c665838507160e245818ad115d6102407b93dc8a8b094c0118c6284a7094c5c280231726192c2f28b6717161e045b98dc513e2269460d8abb13ea3a8c4f98df90e5a2df4b2590670f7e347466f94d105560c2c2b9846b1059094e32580230bca15145ca8b87171a094c5ba45458a8a4f542a294a50a8a192c2f2886104a650422a2c64b004618d42a28b8f0162286c66548458bb62cd22a2c6350c96008c2a28845252a3ca22a2c54501623b3432585e504a62de464b8af113260d141cb89bc9327585458445458c6a008c5c4899316ed094e3c08dc523021a043968ccb13e627c44fa964b130a269475186a71576306c3df82530566151403782d92515286e1c5838515b24a5458549c980de0a2438349bd8c6a192c8258ca10c5e12049ec940d0a7a1ec41688d0b25e1264e4c994df07164a5456f4993a4b612048254861804650ca422cb7316ee4264a1e8cca87f70fec5a44841859a0b4c22d483d843e1b0a3eec1492bf51ed613f8eea8ef3086c60f465f8036005c00c89bc849f1d1412744d98af60c2c482895c888727946fc8e3a818b07249d34023804625dc062443f94f62c520dcd5451079031632f8443037210fc26c80c51d35147e1c190b489b31ff40118e170f5a142c6488bbb1a2a054442986491f364c22062c0c50ef2510c3fe851f1daa12cc3bc8b6700462d242218b910c4653043be84d88a3f1de421f8b2306620314a2181b916ce008c5a484431722188c3fe865f1a861a4c56d8d99097a4f1458683e50706037c85a44d997162df46998b7283731de45b380231692110c5c8843f0ffa2e140dc931909de2df426c8ed517151366a6492a8837306e43bc802308861ff425f8ed529e506e63bc865f018a510c0dc94510ffa3b543da44439c1210fc32f84432636218c74744438ef21ff4062865f288606e428f443f8ef21ff4062865f087e)) (q (ReplayFast.packedGroup 6 0x2cc299ecf1500a54cd677d8828a6671ebc8a1532192ee06b4320886d074a3c547409662a6374d844369618a0bb193c7224e338c6e25da717c3d7208a382e0c28078940f0fe48718d5710da20943af938881df03bc04944cfa6c20f5a183c3291c15095e7178b7e84173a445b590a716c22dac6fc90bd068a1a7c262824900aa37f44748aa514d208d425b8e030da61fa43f58257060e0c242678ad100960e1c12c8a0720ba082a267c7fb073631ac6678b6b1bfa25b47c589770a2e2cfc26780d5099216b2267c7fb199e0e6c9c581310396072422281010212057c9708bb71631095e5b08b6b1bf208d436984b31c061fac3fd8dfd11d24c6c1c38ad11c6607d426782569c6746f458c8e3325c14c6e11a8dfd11d2096c5f382550096106c0fa8ad1237a2c62863c29f218d4c663ce841d10714bc630a918d1e1d42063449080a5d310bc2168016a58312944be52af892e138a953c4ab17432e8404952a38d861b0410f84a700f149d656f878115ad3c86790959aa4df0b4411147238e462e3a92cc8171729491e3278b3ea48b2cb43278b3aa4572ddc5af864f16a1487e3568a28a42f1fcc1b2520f88520f52901c429002d47c61c58ade9da706f476951ef8f022e2a6dec3971fce4e046de51e7829a182a8f2cb490c362d62430d46529e2218430a9402a3af2b847fd87b3846a3bb2188c69706221eca8dacb911c8e2e4a8d5c2c10649469e2c69222a2eb4cfc94a502b83fa002490b834f02ee40aa8a5c93513bd452601182f728f61ca43ad92faa28719a433380168a8f4cfc2a35137807600f49485129906e0bac41d50c58dbe52fa857c6e119c942562bc8615232d424e2158824a07f209c360853b1a4d4056ac08b4683730e6c635409590da025204bc5b10b6a14f43d8409587fe20ac04b80950c6a25da04bc3ff105220ac29f858b0672007404b8f8100f247740649332812f01cc0c79246812b0ffc414882b0a7e162c19c91b5058e3bc403c81b9031e078c9234093812e025404980169e7f0ce41ff936325113c7e7f8965c93fb318449a89fc8b170ce41ff882910563124645876f030a551410b858a8d771aec85b4ec98ff6219c7638fcb002e10bc33490149c731cfc7874cc1881e20a252fcb2f0e5a2cca4e5cf3f168126c639d8816909b0d4c1a78177057a21324b9c389046a023221bccf30f36154c369425f8fda1fa4701883528e101063ac86932295006e3258fb080332afc4ff40178036005c00c80410ff63f12023c78719950106020801b0032005c2e18e391f8a1ff43354041a88601044d885db19810106a2180190036005c0238041235613a466085d11c72272c21b84a50b961ff412f497180e60a5c990465f90de3c7a12fccc12746510c335948d2886006c00c8017008e197c4008389070a0e2c4b98a5f04be496232fc01b0032005c023903f0c9627346308d131f62197c4b8883b082a3f1475887f309423b2281ac5b10bfa11fa7ecc5b70a7616d27e0cb4d0c462e52690c7fb1a413e2e4368eae9e8710243b18f669e6b14ec1b595450b5e190a799c4f30f261c02126d26d03221a641264f2da4da064434c86c7049b14ec23a824d00f13c7624f85b924da1b1a782caa100462b02779c5b50b6e129c3234ed59bd63e847548fc5093e18bc8824cfb8ff616c42da8d8719f64224768c6610b893abe3fd8a7f0d6a2e6494a8ead8a76191a74fd1d323e13a2e03986469d0f2e543278b5a9ccf3f645ca4e61acc62cfa726cfc11729390e5a88b5b0e6a2d5267dcd8719f6026c8444e2f972a543441b44b7846a12dc3c486d29c37205c40d851d02da4d1a70bc7fb198938266a190889c0f2c8458d8cdf163934f669e80c69ba70cfc9074d9990da36626e4cb530c9e2d8269ecd3d1b0d36f6ae880789b0f1fec6c34d998ff6448c710880d21a21b7c1cf80c71a7a361e8d38cc29a7b34f46a1c09b037633ec9bc4d3da112043c2da801f0c7a12aa696c86b1c41031e3fd85b7275a031c00f8cc32c26172a67cc8711d0128fe51f8cbd9b924bd2650c741258131d65c0823507020ca45608a85102e465c4f28dfd23ca316e5c0823525212f161a0934c95173bbc5c049c7896a12dc5d741138652263c4cb8bc3111a243c948825902260d4a3e4c87119791c464c292da8d0b30ac3e086850566092c73b457fa5d22daa29acb6516c2386c5b545179ec22d6c5b486111695027e545809e88ef55dca76436380f2322c78242618fea11fa036c3231c49010e1d1804f0e2209ea01ac0430746013c09881d901d2072401a806d04c2171c25e8e3880db00d4021938e806b01b4021804f074604c407b80351fe21b8437386e90cce316a152cc430de1099e3378b56806b010c0ec81c9009e0e8c09880e904c2145c02783a3008607640e48261026203a45e2803504bd098610793830031097e02783a3008604c407480f71396271c12f86e906c5097eaa18eb0806b00843d985cb0ffa1fec33580352a7a4f4481a406d808607640e4804f074604c407480f7178a102429a806d04c212f412f807904320c7471b86e90f92170c63a866a84c30984021804f074604c407480f7178a14d425e806c84c3010c2e3425f892a13a427286e70afe55f429b882e80870e8c027825f0dc21ba42e193ab02122f1413084090a6a010c25e8ca1219e171469b83650fe2) (ReplayFast.packedGroup 6 0x33b41a74141926e24fc47788a110ee019460986510b2a458a07dc977101e15b401189ff0dae45ec2d8860f01f62e245ca8b8116762dac5c7872f0af24dfc8cb40fb901e27fc7c7814112ee45ec2d8860f0dae15b407d8b6516c22da45b196350fc503ee36b80b112ee45ec2d8933f055216dc06a860f14ae15b407d8b83156228c45c38b7915e241bc5848381046a0ca485a8e01232e031c1f6842308421d14088826b1106194c46681c719ad03ee36b80b112ee4cfc307856d294a3ceca4e8bf9059e0b244fa95dd1072192c20a82a10f9a12b481a80faa94b1b5c5bf959916f5527636b80b122f615b479d8bf913ea577441c864b082a0a843e683f500d603ec04986950d8e0b3425690358236330a79dc0230ada545c55984b3206a3cec3978932a06b192c9bc414192ee203c8bd85b1267e16dc01186d71f1e52740788405043e02c4a8083651a161b1c19d82a120861cac049864b206a3aec25989f313ea37e475194ff0f7e05045599068a93f207c377549d92ee1ad40118faea3a34cfc2d885b527b212843d8497f96c225fc5b54e2b873e1ad407b92950fe6533c8e88368903f25dc2b687711c2e1ba401b80230ada4ed4a32881f0b62183c40b89e513ce277c6fc8ea318c252745c48b8f170238ac59d549da8ca02c49a681411b462deca4ccd13244a2aca40fc0230ada4ed4a328ecd16ea15b40118b950b321794a4c8b8d16fe32bc5c39183230227cc4f889f51bf2269475192eb103d52662b68b8d16fe008c5ca8caf170e16642f2864b21164de42598cdf1d4a266c6fc89a51372207e40f87bf0af23082912c64b09664de290ac10b2429412e22f8457035e48922b6c56d12ed2e6e1cf8b9a8adb52642b6904aa93318d487144338866005aa45c85f1db6355c215853f26350a8e1ed8ea1054549ae9ad8ef10ede49aaa42cae1247a2c2217dc2fb04894e8e2e78ae4996332c456f53698bd22b229acc6670f523a3a99ec72f212943de5758b6327e62d92854c7ad0f5e005a848cb5f16c61cb45b247438e862d32730cb6516c22d8c58193f315d537965ab8d898c9e3cea6afd55b1cc134f62e285cb03763ea433585630e3d34b63359378937f1feca18486b8dbe0284b2b839f2679111ea5a8b14887313cc9ac418790a2061c43589bf1bca4da45a14187937e21ac9b489bf012a37940c38d2d0dca111c5a08ae7159a2c541e4867f070e362421c8db8937f37940c38d2d0dc61b948488d3d1abe2ca45738b43159a2bfc6db83c90cfe0e340258329137d34f66f28d2d0dc6111c8548d3d168542a694390911bca061c69686e30dca19fc87b8b2915ce2b3457f8db707920e3485450f79a5a1b8c2238d3ca153012c4df50919bca34b437184471a7a2d026f2c59910d63a049d1418790a2061c2c68d2d0dc6379464285d6830f34b46f28c85088e5234372886b212236dc1cd8409030e20a2848cc851a5a1b946f2949507922874371948f088e5234a45886b1d0252141c3804b04b2239c66490912152286c87b50919bca321459e8a61153a34b4372948b088e5234101838d292a1b8ca4787ed0fd21eec40a8cc9199a372c354834f06a6122c85482bd01ba355c58a87ed0fd22a8c44c9059045e4242923d247167952565a9858d1685523e595858d165152365a8858d1681522e574858d15cd5216566858d159d49a62ee8ad49b7336e45a64de590d637944bb4d5f90d649a46af50ffa0b222622ebcb2b159e175c59e50f79602163457f40d381a6024a81fd0f71609349e5a98dd515d129ee53d8b4c9017106ca72444790d61b5c3b18d27207e1fc44058447105140fe3b186d710d640fa693c7630dae21ac3f390ff1aaa349a87fc6d710d643fa177c2fd05de1f7aa35c7f910ce4b7277cc33907fe287c1ed80c903023cfa4a9c54f051223dc4a9808b0cb23be26d4cda91371514636c95f69e6b2bc439a8aec9c5f14fc9368e2e83131d643498a2b03123cd2a11c7811ca5506620880730eb2453c5159545266b0ceca1150b7873a42da809c3871db92fee5fd882a9e2f104499a476190da10248098a1b1f021d8478b4f2da8323cb235dc6bb23f9511e78f85c49f2349c42fa4dc18dbe37020c3c40919c61dac3e981871f21418e41390631051510e34b82209e6b3cd4417462f8c9e3712008c58b0eb2499c6248011032218ba076c0ed012551063b7883ca87f03f41b3543b9ca23712a18c86d1911508e19c833d261a11d4049505f8d261d4482f50c988b2117c17883249e2f063c1cd923f1e2e3e42796c6930eb23124413819100f20b3c79690c8a8331d7c4138c0d0a760102736ce51106d258e7368ea103de258a63acb6b1cce2cec2bc8c74a82f1a4c8b48d0d20fe0d0424f8092a80f1e943d38016a31b463440b52eb8f124bac3df4dd587023752a02c879090e2f526eac3291b9637545f353eb86720f6a6c4c3311b114f1639085650e4d4efe39087290a66143a9d3d1691f894e8e612966286bf0ff41af8fd8a73f14ec2db4acb81ea2b2a934d35d10d618f49345389874e2f2a9b8ca8325ea52629b1c3a718d51d0e3088b5c83b70e9478a40c18cfe1224247802d1bf2163466c878719be235c93b883703b627c44fa895f134a3a8c8d085f3224203042a6887d11e6253c27c872d2c96306c6b18c128d0b53343a18684a69b2cd459c8b2f0cde))) (q (q (ReplayFast.packedGroup 6 0x2f2a178d1fd0eb60bc407c839b27020db435f8a5685e31fec1cd8c17101e1d6c9c0839b0eb21d4436f86bb05e1305e3ad938107361fec3ac80250ea21cac0f686dd0d76305cb334c7395d64e8c5734c178a2e205c4ef8c612616598c9234bf38c9e2d4a561caeb0c9e2ba24b1cad10c9e2b3a178cb95164a2dfc57b8add2b260cc4a869012857f117c1788458804b47f40118963057e00947198bf28783105422c42bf92c61d4415f875d23fa1d6c3958ac318e60f043f98eab191d0f0634987f70782497460b826e991f46747904c7380462df45c58b9316462d9c3c38bb513e227d46418ea31b2e2d2486184a51b462cda60bc499182d256e7e08b6a87831a4c1e08deb12b52b0e3ac8b6917224fb43ac82bf164a2da40118b950ea22e344b191fd0e56430c2528b390af2394c2a3d50d16fd037ea2e8547164e2d3456f8af916220e3406f8ac28a8f55042e9854692c7008c3ac8751057e1d748fe875b12c631cc9ea87ff1e424fdca1994af0ffe21cc3958c91082a323c1d18fa699231e1c41c888513e24d2c6418a472206500a647c72b0396055c22c830307be4872639d33f2ae244324b1c0230ea20afc4b18b8f17162c845858ac7ace617a24b1c0230eb20afc8fe8ac72ae2258a563c75d158e4cfc8858cfb1f312b1e0118759057e258e4bb8b4917222e4c5918b7d16ce2c343c386231b69256e7d0809282a305440494547a6d22b1a1e0c50d093e151a15fc2bf191e25da15fc75118e6192c3958c91191e0f045c58b671692365c4ef8c6100460afc5c943c1991e324401187590ea221cc1e08c730c961d748fe872b0d2632f46b8895b18524f7a4adc15307be36440de895b2c22005c651896292b706f41ef8da71d42256a6d3c5fd178a0f3439482ff1f7535c68fe8c7302a610546b88d9187be0f641eb8bc5053a3eea6b8c75123fa1d741e08c730c961d6401188731922323c65e872b1032279465b8df521dd32f60a980230e562d1c5a68cbd1ae210546c888191dfe277a6c8c15307be0f6414e81ad0c160c940c5845a9ae3008c5a6883b13e632dc0d68ffc997b1cac2868715178a0f741ed84151c25323e8fe81530eba323a648c75923fa054c3ae8b69172217445a58c8fa67e182c2868715178a0f6c9f78c9498e747f40a98c73218e06443034c73a3fa054c6398bc50eba1d64a978c8f012649b40c78d70878347f40a9875d07821c5430691fd02a61d6c1fe83391d423e144adcc91002d0f0634983c112b5323ea97850b0c1a06140ad807909f6024a521c5af14864cfa634c39924fd2abe32795dc950f0c9c1948b0b08122e2c5b28a8728364eea543d3ff168d29fe0c78ef10c6a03c41618f3e8b4f102467a8829031e169c1688bbd0a7e4cbc32145a18fd2205c2d086a4946314fc22c845703160b3403c471ba59e14fc41442f185e24e52119c0f7259e0e649ba93271de104260848b47046645fc59a433d8202361a126cd871bfa086608092908213093410c8233074e46ec5c787fb101e2d9413886df093e45ecaf58de502124e9a126c24d10a22e32188c3df27cd0936740824d04e2086440a8c8f2712201c40191bb0b6e03d45c795eb16ca16c418880fb1bc90c4618891fd22d210147ad8092849b16c452b82710dbe262c3f88c6727361b0210cc0f70b6e08cc38d833d01ee0e842408a310fe60cec900929518d2024c29d821906da0f7c411824d171a2e0c6d38f8f16e1086610c826d14fe01e2518c0f7074236448fd8b9b0432024c24d8acb00f10cf600e801f067a323c5579295043a14ec953471b80aa0d067c58d2084e32dc411983a723762e3c4288b8d27121bbc1a080f5039616d409a860f0c6e06441388b5716ca117c256864f1006105441d89f1190635bc5c181090b6e3b8c38d488b9ada222a1a0c2330dde0e9c1a080f708964e7c94a43418ff60d024c9c037150649521a0d1bb171e08cc5b28993068208cc0848ee30fed04260848d87191d264e5c6949f28ca02c45ab898d8c2a41721a0c23323761fd41a084050b621c6e6b6871b11172a0c92a871e8e373ea48d285c4880b191c298853f0e3e263469e4341846646ec5c68b8f16f62dc433f8341164252cc202899308361df430792ca86831fd41d3916906823f14286871b288a16d42d8860b1f76361c24d87b1079e046c972471ba6e21df4286860f267e503c3958e45102e192c4f293791bf232f2202c7f50542292c445871a846728c45ab8977074e00645b8840516162dec1198a871b5f0ca433f8381205108ce5188b5712ee10145858329046510161d391750d6a03dc202905084670e9c5188b5712ee00645b88023171e13145bd8111156a29e41198a879e2a2bca119c9f11336244c4738235070236bc11984371cea44c2518ce81074e28c475e8b70946321b45c68b650c2a28c41d3811116f6303c5c78329156a29e451a867f2cb22bcc1c08203059e0fac1f68e7f1992320c66689610b4a2a1c81590fe9cff08d44738913133627c412a8e75046610dc8f64daf846a0e048bc4a318ff60e9c6078b8f161600d45bd89ff18d62dc45c68b650cfe193c73f931706720fcc99285e51462296ca958dae9cff403c2c693ab168d36be1f993eb241e057a676c1e1048528c68de8369164203dc807858d168d233673f89768fc70214043879e8f9b0ca41018dae859f) (ReplayFast.packedGroup 6 0x3d5c43492e910b11eae7dd88150046390c30a8f5710d21cac32590c30ade1574974914306361eac3ef86e71f0a40a440083df13ae41ec22d50d9838219ea861cf570e56536c8a14f758c423dd2842c3851f4d326e64d8916a0df1fe4ac493591db9324e1948c93152d41a63a4873b16dd41766de94e1031e192282ac6610cba005a3dcc7df1d6a1ee2827c6e30b9e3f0281acb6d0e6a2de2814c8151f0a38f27f9c5370b0d0a0e1418d809f773fcc5af4f859f763cd47c2838925a53fce39a8b629fbb1cd43a58ab11c462de27c2cf8519f251927e2cb450e6a2d027e0cb330e6a2cba7ddcaf71f760e045874fbb95ee3e14a32838925a621c46904fa7ac462c127c2cf8515ee0e1c56e4f859e6a0e1c7adcad70e6a2b4a7a3c32100f133ce67981b3003933cead181b302bd00be679879b005d3cfe57d811316464a1cb054f3b83fa1aa2799c3851e330ca473a4eff8f36315a656c329070a0fb46568e3c9dcb19fc6648c8312c232941a388189dbb4ba48a188589427044c591838507163f7457d8035159123267d180928d772f9c3f58e028227044c58a88c9296d137e252957d0b12339436480772885044e08984df0736006477244df963a284c26f8b2102263b745938787119201447728e6d094a1b7435d886d09da2c7c9428b250ade1cbc78c4ee5ac5e232608988c916313b7643391bb1db93b8e3d795bc9dbb044c7368a1315c62bec1c084df16422c7411a80c71b0e3b240808b1f0e1a4a4226fc4df022539b655f90d894270e947a38112901b1a54049411382264c8c40644479b0e16da089cb1d16362b8c40687f9088e219c8dd8ac914262c847368b131dba333c5928afb23fe520458f8e8d046a044a736c80d1426219c26286ef1c41284e8dd8def2c5d20365098c4115c62c7411a84470ff6284c58d880d0202172c2598cdb133636bc72f8afa901b284c58e82351cda1b8c58982490ff621c47408ccf101a2b2494391ff06fe012c6754e6d8ff621c44044a13963a4c5c5928a1301e22c5a509cb1d262e2c945938b210f0e2c6c2238b190c9e20dc436902713e627d458f8df91d461cb49428da313222c4a223c447159254e458a4447888e284c58e44479cda111c5928edd90ce1fe466789910f924882223cb190ff24d8c2234e6d9dca2c52509c3a70ff631ac592945b262d232650988c9162a0e9c2e78ebd1625232659083a702222c7450a8a95237639b400c8b2715c62c4c02a87870af221445e58341164a2bec76e8b170c9e185484a883719ae391c3a2874713e605cc5ea8dfd11924a1c0e3838103313b763fd80fb054200cc25b86930bfa3aaea9495da9cdb2c748dd83a718823d1c98b885116491b2e3f586cb06f1394692e836a9c4728ccb1d4e13a1561a9c35281fd280937ee8fe92a29bd7291c6e4d18b17ed369e24985ac9b2316d488280ea9ae31cbc3c0909499f70becac882449147217c4514cbd96d215e45c64ca3a0d22d82342c0630d090b163dd82c48c63008c3184113870e044a63ac67f25d531ce0118f5a8aff15fc5c94215836e08525cdd25d28a52b66a4f85c295871ebc8a449ff8d0e3cca4f1c1552465201619d8b9a82b74c6c87140f1a60615b2049c0f10125053e0a7809282ab055404940e781ce024a075c0eb012503a6074809281ff056c04940cf819e024a064c0c9012502ce0598092803f007c07f415f803e057a0b2c01f02c9007600e815e821f007408748038ffa172a391ce511b4515d62ba8759096e47f45b48b91209e295a2bac759096e53d2126c24d16b9095e74382568a8b2f1468644b7ace6037a1ddcb010bd22c5a178c10915b109365ab8b530a8a2d3a06fc24d0d760bc4764824d0dba1fec75e96091012110406f432595d2388c5a9424d849a3b243ac82f10ea20c945ca8b0f16fe2bdca868ca2864b3b243ac8751049a0094178872b000e12dc19283bb107627cc4f889f51bfa320c751857516062d84575832920a915d67878b5716a615168428b2a877700948fe87fb14ae1ae4a0b8544864b145c6398885102e43cc4f289df1bfa318441d832907022f9c6e4424d849a0eec1928d5e896f31d45ca43258ea20eec12684151d920bc43ae91fd0eb6072c9c48805074e4d8422a90c9064a0bb440183d90f624e2a1ddc949049a105476482f10ff6037e36e87590e561a4c4ff88090892001c06f8cf71a1a59b45e240df81be2c62126c6bb1d921d6401282f123fa059c3a8872b049a53a4b1989e313ce277c7518c61261606a441a8ac308361c8c8928a1514b2432c58c424d8ea21d6c8fe84151d920bc401281670eb21cac349936119ee09345c68b9516fe2d6ca868b3907762da2126c3ad18ea09345858b0121e62bf458183bb8c9e39b46d1424d849a2bac5798cbd15c9093625b8b7b02122d5c5b2823507023c3c3fd83bb13ca09349d644b799f62d3c5348a25154a2d8459687870842108c2ba861f1ae22f545d691a91bf612da6b8c30907d648722bac421102e465c72289e70aea2aac751912517a933ee65e8b3116561e1c4c64cbd997a183c3fd83bb0fee44149144cbd8af2205c8cb89df13d21e1c3c7878d106a31844c48a710cf63dbc2ee8bce98eb2e3c5888c7515f1328e19483811db932467f985c4991f0a741804c178ff2450cad880168d771b7480242f19d920bc419c839b2416)) (q (ReplayFast.packedGroup 6 0x9c45bb87fb037230f45c78b950e7e0cf41cd8b810cfe3ebc3a1899b1906390c90088169f5f2e0411a8af8919b45744f24743864e2ddc33f86d109661fdc7ce85cb0d362e6a19bcc3d171e1fec0dc8b950e7e0e6c4078b810cfe13145208a85046a4eac4668faf169a29ec3a18e151862379c6b489e50da24b1c24489850aaa329425c81f503f6250c6a78879066e044a7d7c73f1702263c4ef91b71e1e12045ae8b9912ed1c5e3078633232e1df4535434181ee3252138cfaf04e221445ca427180aa3ebc38b8b4d0682001c905942119f209c2905c0551f5e1c5c5a68341241653a2910c11f1b0d482e40a8b4d0ff633e419e84b70d26151424f910514ae31cc202520192ee1d0a076c0ed1a0547fe1f290b4a38739ac58851ad9f76031a7b5c7fb26f2172c0dd8f6aa34b36bc4cd5179a4f21eda8b8c0eb0b6943de0da801c86bf0ce434d835f01260daa83dc7210e4e15942874c818e5e263262dcb0f12f22632609cb4f0b1a2a2e87b8b60867b2e3c5c48c1313ca26146408b11151615b419e8b3b03b62be47468b770dba316a19ecb89182627945c7833d15f237e468b433da0f62a2c60989e5130a2e245c78b7722e20cf283dc9bf15172e245c78b951826279c7518b6b20f62a2c59d507ba2f2076c57c4abf957e582483d4c8199022be48bccc1313ca37e45c48b8f1a2f53445c04c8190d60e7c60989e5130a2e245c78a7316ee207c3968b5d1e2a2cec8b88b4d1b322e5484a8b6a98b7320419e4c139a2e2d3462d8c131f5e41ee00c839b074a014426f4c1397122e3c68b833d172a1cbc5b58b4d158229045398b771c7235bc5ae860f0c52189c40f8af90b6212047d9898f199230544db8c1918364494b0187bf09de2274032857311ee255427b800d18260eb4adb4c5b97122e3c68b833d172a1cbc5b58b4d14e6316c57c907b1676368c4dc898522f22ddc6b78e8d0c1e4a545885179874e1fec68b8b89171e0cf45ca8b6b01f63d3c5ae507b9a2e2d3483d86dd157e486a83dcc5b1a2e2d345c48b8f067a2e543978b771ade183c94a8b11148e54ca62dcd17067a2e545b58b4d171e0ea462d801916ee207c71c8b5c98b72e245c08687171e1cbc59d8eef136e1fec721898b16ed0cf6428833c82531b742528bcb025216da19ecb4d171e2e246cc8af90ff606e456f8b11071a21b45c08b4d1c4253444cd89a11b5e3b3c5bb8c5b1cda0cf483d41af90da0e6c204845708be06bc92981cc9a2f2e248d29179235a320638b859914f6076c5c087fb10da320468b51ad96d62e3c9548b94a2f32dac5c48b8f255245e28d2c59912ee2e248d28b77171e1cb45b5859914f638545ca91ad15f22e0468b953b012a044a8d6c599234a1ba4b1e51a596d61b74820517f8d0e380a8bcc0230ada2e525f2c09306cd14ae2da8be50b6d120e241852a94e702c48bc819b14e654628bcca73016254645c751758d0e488a8a4c58d138144c61cd94be94e702c4539877d2186228c604842d2285412e778926d059a412a539ca7322624524058917517022f4c8dd9268a2eb4dfc5e9877f229246eca6b514996621dfc599513194e60bc459a910d8bba2d9276fc80d0d631ac42db4a738efa1b7437480b121fe51945398b71171e2bcc5bd946b02263b7c7488b0a94e71b74a3290ff016229cc5c48bd316f21ba457886dd16de008c5aa8e3913ca26146e58e91161129ce36e90ff01621ba43bf8b8116da2bbc0118b5317a638e44f2898514e63a4461750ff96fe2e343bf8b86a187066c5c74e0793aa27345fc8c611cb22ed4703508996d6288c5da4bf197e23a84303860b0ac6005a5f8c15917e142163c08abaa0f71b7406344438886223a64acf1d043e32542db8367093e497278ec3691e3a0db2837c7bf0f8e0acc16f887a8ab70394004955689bf129436e84ed09d2156c26f50358f1a195c6654f1d8fea3c7492e4e519ca2103e778840f206939468378c8b01f210442dc86bf093e3942837d06f0b61203634b880ca0df129c0d350358c7e3bc4645821f206a0dac834c7f524ba413e24f86c6a06b3bc410f863f191616bc36393e9101940a630a94009fbb1ff496e4fc58d8a1b2434b86950ee61d9c1fb814f05453f062e982f09f4f4a5c72495a89ed7422477b84ab0b6d3d6e19c87fb1a1937fe6ff883e9eaf188444c4f358f165562796c15f178900460088f2c9b9337247354e9393ca27cc7b788969c87332464186a5102e12048e14d7d9d261712694c7fd228652a49de4ceb9afa32ea60bc4bd255d2f9629d92a08fbf21945f29359182d0dce7ee8fc11f8a3e9c40a837325a61f7c7ab8871206a3b3469490690e56310479a8f85046a0ca47108e811eb6031c02580371b0e390c080929119d6244c1018ccd12c242045368aa91ed616540094fdd902a0dcc9698c3d1ead3f167ab881506e64b4c7ddc7fb1cbd204e438906e8fbf3f1440a837325a63d5c7dd904f102a0dcc9698fc51eae21c42e98813074e3d6a1b9cfbb06e6176c7e047ab897a125c8d643739f760dcc40085d10bbe3f147ad93ab21090dce3d588151c9a13147dd90351d9a273c4ea89cd17f2318493b8a8f0fbe2dbc5548d131b3a46fc559865505ce22ac4a38ecb06e625823efcfbb102a1eac7269035151e320c69485df0ba23d6c7e293ab1f4e3ddc7b78fdc8f571eac3fe92f30ffa) (q (ReplayFast.packedGroup 6 0x183c4dc89e518260a5c3fd965922d22cec6d1877d25ea199462d4767804609c41d28adf16d63c547d64587a67e48d48f48965198513f624b92970b6d0c7e01182c1988209c213bcf9d0125066e0118277033644945ca42778046170c8e182708337008c3b387f10d2e1a4c0cd82711c6625dc19e8773267e18cc4c5821b063e3a74252805304ee091c04e82fd0b0e22220cdc02303362e4c40089cf00460b0499f90a48583320c307881500461d9c349881b07be35ec0cd8b8117121de45c986970d2a1fd403b80730c92290c5888c13065203fc8f483db1d421054a8882c10f7251c422084fc9487087c52186c88ef32e4c5c78e3f111d1d9e3b380230ef245744bb833d267e009410d95daa2bb008c40a87428ef3008c40a82710e851d9e011877917261d9c58895e522b91d9e01187790ece2e4a3bcc02304e21de44bb4767868a008c8f38b4d0ef21d9ca7451e780464f7a3bcd33f0c6e1de23b3d33f0c6e319c3b383f5183e127ca2682c301fe37865e283da8337008c0cd8b11211a537c1c18b931bc22b7a8e1c6df0b85457699f9432a11b09c457c838f1725066e1bf80230336423410e827115f20e245c9508da7860db493695da8337008c0cd8b9310d609c20cdc18f00461ffc0cd8217043e087403c8af90a7e14ec1c985c315be4234360419b8ffe063c1bf869f004645741b287f52bb61cac6458773033545763ff926d0b864f1c364513f8b5e3252892c0230c6a42965b58b4d12ee429286ec85321b92fb60ac8beca13b0f8cafd499f8b8613b23a1cb8f172a1d0c39f909d139e320c4cf90e192b649624cfcb9316d641f44cf8b9321c22daa4cfc743213a273c5b58b95171e1cfc58884c519922b045c08ca5299a19fc4cf509d97262dac2ed85d10bbe2cec5a68adf2756546a3a1cb9517262dac5bb819b0e5653bc349950f286a42bc57c8743196e20042ef838f15be4eac58847438d261cac67285c31cce129436390af172a27942d88a570c8e01dc2988743042e1be23a1cc13153e088237ccb990b6216dc52b8051012601e425e87428a034e4c673419b96d64ae45bb86f9172a2e4c5b5819b16ba3c3c4f28cb70bb62cec2d88a570c8e427403b8b9316d620042ef8adf0b622e6429b8b1125fa0e3c280509d8a7e16c20cdcb77224a1be484e819b0c6616c284ec6f9171e543c5ca8b930b86205c67286c913ca279c33e909d170237e465b8ea30b62200436787c1267e094410d8af883371be45ca8b93171e00943bb88170b86319c16689e513ce2e040cd867d1bf232dc75188010d9e1f041bf822b04a213f627e8af8a24b2ddc37c860f0b62256a62ecc5d0f8d4276349819a8df32e4c5b586f92865423634a80e8a0e341c42484553897215342a985f29f0b176c2484dd7a11a209a6b3ce6710362e52640c191031a479c28680d298b703ac2db4c13a3862c9a5d9c0210d3641ea531c5d3196125263a48d671bad24ce3378b5a817303b413889770ec21bc49da85171292258c49986f501723f044bb834514c62aa45a88b6d15da29b4514948d0f0e391c41b83df13e627c44fa8d0312da37e4641895f1d46035485e824f0bea17cc89285ad1c3611948164a6392ee19bc39f949516a628b45568a71102e46344ef8935040317d439f881713be31844f2896d106e20ec894878d03422eb44a682010a32122427c42019ad216b405b90aa817328f457b8b75171a2d6c5bf854704ae163433f89f313e227d44c2896d1bf2235c060895f1d462ecc6e890bd0b5a17d42f99067040211ac2a680b9227d24ce13880ed12ee1d844b18517276a1bc4a32893316ea2e345c38b5b16fe095c8c080c113e5258e9da922b2402193c743866f16a525263fd93b504e21fd419d833924ba433c08984bd0c963ec42e58a6313e627c408081bb1bfa320c33590531b2e2adc7c24761881221b43b087bd9e2e2fea076c0ed07363af2076c9770f7a03b44a48b4b16b62dfc2c6909c92931ef428b80ed129209c40588c1312c62c0462d8b0298272d1c5a28b3d19022cfa4b1c0b122ba20dc4b185d3182548065ab864f16c945764f88c832cde223c7e08b64a13b2bdc5c68b0f27e62e1a076c9771bd21a4c36e839b24fa037c36186c1043e128c24c9335270203b403c4fafa50e58b26f4c6dd096e1a4c36186c113de128c24c907a8f7b21b488443378d2643943ac95290d823ed42518499013a134483d4271866e09c436e87bd067a1a4c6f486c30d8212642518abf1f5e27bc4bb907a9f5f09c419b87bd067a1a4c36e8de90d82126425186c324ba087c8ce8271066e1ef455f909c9bd30cdc3de80df06791ef661e8270866f09c43de8c3d067a0cdc9b78b94866f09c419b8b11187a2e3c5c08af916ee080c39f8ca517d2279c52394208f7b2be419b8b1107022be45bb833716222d344bb8a7b04e23ebc5ca8187171e2e0433f82031bd20ca411a85a50f9a239412a899b0f7a380a7d7cb6b12ee2d745c08203119a2e3cac5909c919b233471c4b9b978a1fda19bcfaf066d1d0e29b84e4866f1d0c57c8b6b04e22ddc3fd81b9187a0cdc0288b8f172a1cfc19e839b170219fc8ae89771736390c4cd4b9b8ff63e8c33f86d1258e12cc3be85cb26e22e6a8aecb950e7e19fc5b58b5d1cce38e46b4922313ca120453d8df90b62295c3688647096614dc7cb474396d6) (ReplayFast.packedGroup 6 0x247c19588831132227446188dd11ee17a412487f912c2000c0ee80050012074c1db83bd083e0522002c1191906291c15d83e5103614a4350802b113a23dc44c88dd1106230c48f832b04123634afd80c3029202140d08bae8007000c040800514d2082462c8d8d0fb90ac6307902283bb04646418a4705760f9440d852900561a843dc8f5682f3568c2e64119999a0cac1f283550052397401886a1123e320c523881b0a5205e408c869f03ba0ac4441874d118622d41dc839112c21bec1db83bd034202dc20e814887730cac33281dd0d4200c464183e51036291c2948ccd06aa00a408c869f02f20ac44b2874c856333341f28e5d070a320c332832b123e44d44ad841b17250776666832b07ca0d54641881b02f2183c52380d51cba1994350891f0b4602ec1dc82b1226a0ef40d085ed0292230445981dc877302ec2d181790c1e14a406a8029110622d40eec0e50722444208ccccd06560f941aa8c83103605e40148e5d03ba168c05d83b9023203921dccc8307ca206c523852912b61a8448f832b115e22d445e88831b4a0ac489a8b77077a107c2f6814883bb333419583e506aa320c40d8179148e14a40148e5d0cca1a844b081dd0722035c53e8b73240a4ea20eec32b12c2320c52383730dea33341f28355103605e429480290062256c350891f077229b45bb874d056244d41de8b6d016e1a2c344887f1102230c45a88f703ba107648c80e48773320c1f2881b02f2291c29480290d42247c1958da5122a220c44e88c3116a23dc2ad95fb0c36198a018c6a1123e333464183e50656291c40d8f65142e14a41dc85990062188420e8e5d06aa00a4441889d116a23dc08c855a883b00c448f8c8307ca256c7b28a171036291c29486a10c4200ac44e88f7158e17b446f83b90c1e3334195896103ae09246d6908d206500c64ad83450062092400340318e2e10746418a470e7e0f9440d8a171eca247c0184717875a320c3328a470e561cfc1f2881b0c1e0ee42cc8ccd06562d645b985c30e2e44421dccc830d4219946098a3912b62d2438c88ef117a47245c98a4507ca206c523891f199a0cac6d6888906aa168c06d866312c207741dc4c13948a320c4ad8a470e7e285c1f28f651036247c20e8c13169a36b4018c88902de55ac56381d3006223ca444c02b1906291c39f83e5103614a450b8f650d42247c1958883113a1fe446188df11ee25841048ac701862222609c41d0056320c523873f07ca206c2948a171eca1a8448f8ccd0656472438c889d117a23bc46f8ac70cc60d441c78209001222260e995fe8cc7320c8e483e51036291c48f832b0b46036c4b081490342222220ecc8307ca256c40d8a470a52285c7b286a1123e33341958e5d06aa0e4401481791106227444c88c3116a23dc2ad85a301b6258444481dd150a44ac5c041dd883a107c0ee866291132fdca2c888903b9291664183e50cca256c40d8a470a52285c7b286a1123e333419585e5123218848f28b4d143a2984441889d113222d447b8dad0f7239741aa83910ab51ee664183e51036188452385290d42247c19587b914892ebe8cc8bf6958f0f9419583b92ad60b8c8cc4a458ff22582521c45727ca055a4caca7d14722eba4b2c9c116f9256e0118665199a320c1f288150656206c30785171fea0e1481947b98bda41640e9956a8ef31c9438f827f0fe226541db46658f72256c6418a4706e628fc48f877907ca206c307866512ca1cfc5af90df16a11fe615d93a103ad19963fc88651bde1e8c42b841517ee09fc33285b08f7328fc3dc8c8307ca20546b34a3f92b61ee40118b770336320c1d689770b62291cadb873f1ada30f45c74a01894e50aa4b2cb6521be2d5a4adcccd07ca0cac3dc895b2b7e09c4607837f06a203540118c83102a206c30785b50a2d256e3dc8ccd19060f9440a832b0fe21fe413886df148e206c395860f0d8607d41aa80d50b6a256a3dcc7b9188217a23dcc6a1123e333464183e5148e206c29487b92ba636946c68b6505e228d462c8629113a220c47b88c31dfa106c1c18bf7186e46c48cc8889810a05223dccc8307ca206c3078a470e561de4666832b0f722d7c5b28f650bd22d8c36f86930d8607d481183548f732b1c64183e51066206c3148c590d42247c5b68a2916e2540c7b28a1722aa22f447783e5075a4b5477e841b13e644f45fb8dfd25c208e411d828a8ef325dc6418f611cd51d9e7da85b08d431d9c06a86a08ecf1d9c55c807f00fa01ec02d805700b2333464183e506560d441aa837f03ea1de455a838107062a3454491bb211e2b043378aa9148e1b7c7c7872b0fe21b0a3bcc8711d020e0c5444767999a0f9419586a101aa346a350cc830d4244ec54e471781aa0d540fa95db0d921a4cab946a1990639ac2cc861b15421a844bb8ab88d4333341f2832b0d42168c68d46a186560f9430d8ccd0d42036c68d46a1865625846418a4700fa01ec02b891f0d422304479814903ba55aa350c32b12c2291450086a110fa1a2c55646a18d122ab20ebc6a103ad11a62338468863f188471e419b8336008c138831f103e25dc3b38635171e2ddc5c08b950e7e1de44c291b7090237e433f933f147e316c34d8b6b1c2e1fecb2c916916760a842bc85fd0e2d1de6011819b16ee0c7c5c7827112ee1d9c7158635172a1cfc5b5933f103e))))) (q (q (q (ReplayFast.packedGroup 6 0x1ec03e807f00ae02940f887f900da08ac84793e10efa3fb41238099013a0bd40538ab51002273c64180a907be4d8471e87550c1e1c940ee8fb5154216c448c8a9c8153016402d807b00fa01fc02b80a503e21fe4036822b211e4f843be867f05ea029c55a8801139e320c66483d907aa34143fa8327178a1cac3aa8f830eae1ca44b084750f62495c2d085b91539029e3fc805900b601ec03e807f00ae02940f8880113aa2fe475180a701521f1c395872d0e7e2ac455e8aad00b2016c03d807d00fe015c05281f107861df4036822b19b22b0417a87210fe21a6ca88886310ad029603687f9014a2ad419b866315621a4c40089d51d4644843be82f50e41198e0528ab500f601f402c807f00ae016c847806d0456029c054877f14de2f4219bc72b014a2ad43fc80a701520cda177c2fd0085029655280a3151a1b6c03f807d00f6016c05280570152016417788691582174454e85db1532401425292ff2652442c2db826b0d2e1a54847860f2b9a1e4463b8cd685df2a9417787730ba22a743318779894a295a177caa501462a341918779157a1b6c0368eb5251a0bbc70e87dd11ca1fc441e86c28fbb4ee482a906b15822a841ef87dc91cb3f5c9bd483d8422091a3bcc0a3151a1b6c3b1925f1dc231bc414406d954a01b4331c5db153101b60368aac87871fe41e1406d80da1fe405380a50152198c54a88ff156a20044ea89d71d4626243e2877d0f0e2b04782842b10ae2174431864b157a2a9430a867a8ccb0c8c47246638cc62af441e89cf000a199454846638cc6256c1ef8c6f081a1de2331c86f10c62ad43318ac08ef3028c5468c0d0ef22ad4373832319c657e23bcc3310ff2029c0548801139e275448f8ea30f8e4484395877d0f0e1dfc56087791561256e0518a8d014e02a44ad8ac110c620a4395883d13aa3a8c4b287c71569259643186e70646331c69c92e908b5256e3fc80a3151a106c6328ab5064632144378cc7153a117c2ec83a315112456370821d06ca1fd4698925c91ff2a940518a8d0646176c2ef8a99151223961d18e248cc71fe433148c187f21fcc76d86a19c5e20a2036c8ff00da2a642ed8aa480db228c3fc807f00fa01ec02d805700b201b455e8c85156a20044ea8ea30d4101b602c805b00f601f403f805701462a3444481f111462a942ef8a890746423c337806d1569228e3fe8ac091131b84994487f829e01e241ec8010ff319941c28a908fbb0294054864f0c2a17ac40d47b990d210246638bee8e331cbc80e4717863a579a350d08f014e02a43c387c48cc71e1c1e1d1e12241028e1e18ab907120f0c55c807b00fa016403f805700b6423c05380a31002275447592aa87872a941e1866310a22af21e1c3c31532177454443c38cc62af43508ac110be008c7828aa5030e2ad405380a501521c5c3be8a73114630243258719153a18444c3872b1052418c03b8c0d0e4a0f0c98447198cc62af43508ac10e2e061ca408a728e2f198c55e86a11582217c03d807d00b201fc02b805b211e061c55a9121137237e48848e0503e11a863318abd030e092441986a115521bee55f80ec8d4301ec03e805900fe015c02d908f0cc62af40c38ab50f0e448495f89b88cc71c5c47487190df62a443508ab500f601f402c807f00ae016c847881504921ee4560866f15523af433147b98df63a44548471980f601f402c807f00ae016c84780a701460dfc95547178d422ad403d807d00b201fc02b805b211e029c05487168df71a8455a807b00fa016403f805700b6423c05380a90df61c5e4dc87c514e61e1c7648ac08df723a438b46a18d421bea38bc07b00fa016403f805700b6423c05380a307024aaa37dc07b00fa016403f805700b6423c11a8a9106520e0443880a70146096c4728c3117860de408087fb0b96202425986d719b607c2350c81504921a84331ca9900aa198a350c39b1fbd199655285d10bb6177c54e8a9927562a2219bcc5d1001069e8728bfd28821d643609529066e14bca838ef1034d198e55285cf0bba2a747578a888bdb125c2db45a3a2e60c2a2adcb95195e374220ec5b909022eaa1e2c69310790ef600291148773024c2da433da4ba36f2160cb4d03364b120eec50b03ba509c00b4271872e342a0eec6990d3603fc3fa871d0a0a4d841ed419b97020774160833d171e2dac1388e171b321b7c3748b9516ee2cec39f867f0772066c2d889931c1e1df41e243b985822e3c5b5827103ba385c3748b3b0af21b7c5bb867f1b322e5439f833d0dea09245208a8515822d747338e39119a42546b48e4313be1e2c3c4848b090a26dc49a8da107530acc837830b11fa252c45084f9027619442fb41dd96d609c45a681db208105261d480f723f64a5471585b715963ab208cc50d178900161a2895b000e0774124895b0006046401586a1123e320c1f2832b16d63164523881b057614a444187f9118625840a480050012074ca3141dd92b6000c3328b93199a320c1f283451036537c8a6414999060f9440d8119123e2fdca2c81d30bda0012001c0030232247c64183e51036052420d8bf703a60774124895b186507766418a4707ca206c2948119057600ac35088990cca29f419587f90f7200144b041498cca18a45b34003999a320c1f2881b00060e148a640039906291c1f2881b0a52046415d802b0d42) (ReplayFast.packedGroup 6 0x497486784bd0b96042c3358fc7293614f424c8455059a1dd22f6c0350732020c41087eb0e564eac4038409007e34dc1b280f305a2322c8ce88a32a9614f429c81f50ffe3b3441e88010966273c4ea89cd19922fe463086a71cb248acaee4535806a4eac4038409007e0e643ff882f058a34dc1b280f30c8601dc29b853b0a6214d445195ab0bda2bac5b08b631446513a451c1e701d21a5411145ed881200fc01a83990ffe56ac40089d5139a3a8c5fc8c61107a12cc25e80e9042e39646f295dd1e0e19cc2f6483d89c61bb410b847f01d114d625f84e309ca04749c786ed042e54047e380e8858b1ffc3fa87f306720cec92e90cf097a192c40085cb139a042c630866b156e590429a82c52085020e20490c901063302403c4090732218c3dc8bfb1052072c04147f981d20d9a176c2ed23551fae20493e7229e4c923dcc86f1e864c945fd4663876e0efc0b6913c8bdb105441a909b08a911462138bdd05da1152221c9d517f2345a1bdc08128350cde10980e8861b322c228403f871200fa100c0570072186c2c6873f231a205c4ef8c61126a3714100408388be0b348644081a4ba03dc2f6403f806a4eac4a0403d8efa2ed201dd497002d00e653880810ff6110c01e803f007219f4343867f14ea29b425b830d0da61df401d8a850f0e334c53c403b90ae3a3ca3d9142807300e40419276807302043fd844314aa4b5c52a92771342294422180811a422934767888d007a00e401d8387066d0c364d08ecf111a02043fd8443007a00e401d808314aa3704528830d066f09640fa83790662353c089430d8886347c040408393423b3c040844319fe0dfc89b408194fa110c01e803f066e2a143f587bb0cc629343fc8a750d0e1ee40408a510746326c221803d007644dc1bc8a5506621f7452c4081810600f401c8081007649dc4d0888d1d9e096c12c82b3061a23f4496837b06f20cc421247b98f720e2452847b986fe110c3fc8a750d0e008c532838514aa1f7401a87b9080e296452e8a8114da0dcc1988beb24ee29844cd8b991992120488e46638cc629f23fcc7fd0f46201a3f5c337150a1fac3fc8a4d071620023fcc337150a1fac3fc910114a11fae3fe8443007a00ec01f89d5139a2fe45e186d10da61fac3be8857082a0df23fcc337150a29e43fc8a5d0ffa110c01e803f009e20f44ea8bf91c76336c36886d314ea29b433e877d1f961b8474788572cba2b0c8a1483d90020e1401a8a54900f3f2c97488568ff3176c53447dd8ffa0fcc19c86af1ec6450a19bc03d00760cdc53c88070ff226841c2838907163b3c52a8a51149a4b8401a8a5914ba58dc2ea8a60866f0cdc526866387161f7219bca69066e0e141c48a5514a200d441e4337807a00fc7768a6d100217442ed89d514c229745fc86d9200a0cda221c66314aa110c53e8a690bb617442ef8a5d14c24eac526483d8bb62972203c21d072e0c8c36d927d04fa09d420393dd122a544402981251a11101e1cb86db043a0c8c13e927d2702101c3b28c1f0d921a549e184a301d2014a3eec03d007620044ea89cd17f21f72331c44314fa0e143314807807a00fcb1446638cc627345e191368ff300f401f8787219a2002331c443100229f2221c44310e229e2221c663150a110c536866f100d198e2218a6d007a00fc011885f10ca29945408a6914f2311c71c44438ff2198cb3987fb007a00fc419886d150221c40038a7914d2044c3c386d317f227d441b864b0c9e29944bb8abf0b8a5114408860f0c6e4cfc2218d4d14e9201e4368a808cc7198c3fcc86715091f765e1932b24ed198e53487fb0cc629944bb87dd0066201c8bd933f183a03ea331c64f0cc61f761cd8bca8cc700f401f86d714f21e1c73145a1a226086c77843c380ae1854787881b0be617d415e851d02da1d3219bccbb14e909ae97f81dd8d2e1a5462d40a988ca24e44a684930e6a13e2053cb0b290a2c1a051c7912a4611ac878407f853e0a5c0aa814b0a0601e203dc753030e21bc61c8b0d00fe01ec414407f830e2cdc0c3886f204e51dc5a4407b98de21bc3a981870b0a01fc5b9807b15ea1b9c92f407f8d264c0203dc20300f6061c437902716921eec6a4806d0b1a0fe4591832b07be379c4838381069d01f6373928c80f7061c6ae406d96ae061c5ac405ba5f629aa02cc95509f1015e0368ab901462a341d28057181e2b0202bc0a7157a028c546806d15720e9402b8c411569015e0368ab90ff601ec03e805900fe015c02d908f01462a343378f8f1551029e0518a8d00da2ae4052c3a50ff631aa036c06d04561fe402c805b00f601f403f8057100227545fc80a904d602946ce8aac814b1fe440089cf139a2f0c0538ab501520774560805900b601ec03e807f00ae02940f8806d04561fe4434842b211e4f843be88a310ad077602c805b00f601f403f8057014a07c41358681190601b411587f9152a0cc404689611e0a163454e8c85154a4b0c55e40a9814e2ad43fc805900b601ec03e807f00ae02940f88801139a2f0c036822b211e4f843be80a9152a02347fc8ac1082a21a476b40a980b2016c03d807d00fe015c05281f10ff201b4115908f27c21df417a80a7156a20044e68bc301462a3405484152a220dd47e7832907ee2a449f5818129cd02a60538ab503ba02a455e41dd87f2197a054c05900b6)) (q (ReplayFast.packedGroup 6 0x7de3fe81cb00f200d41cc87ff0cce450c189842d08ae21a442388010b1227345e1847d097a135c376925d03ed11f6189839903961ffc28085cb05860b4410f821302020484679830119ce13945db822b09022e941bc833129a90c860e4803d019a00fc01a83990ffe20044e68c6106421d0c43983cb0c9619ac41d84bf082a140416484568797433c2f684d70dda07dea8081f68643072401e803f006a0e6408886d9064211f422b83cb0cd6005c2f684270a6b12cc15243cb897e17b428082d1079511f619086d9007e4eac40089cd18c227545fc89cf007a072401a839902221f4422287cb08fa17b4325866b0ac6140416187251d9a14d45ee92848a6b0cc47d88a7b12c114061b692170236172a26eccf30b9511f63e586d9096612fc1528017256a0a3c7e84451819a0e643ff8451097a12fc26e86bd026604d408580f3002e01e4189821308aa117c9f8842d0fa221ca228c03d019a4eac01f803507321ffc40089d5139a2fe46308bc308a2433c74d85c70b8a04041b38365233a1fc407982c305a2087c1648cf30dda115422f83db082a1f2c1bb872106624a12228c64107321ffc32583c10ffa450c334842d08aa0c34189807901e6064c3768c691f42059435e43c185820c3420a946e861b11643ed845485831ffc3a18873078220ea01ec7ff0b860334011803d061a4e042808583275600fc1cc855f0d7a169c00b8451064e1fcc86785cb0c9614d4080831b08aa10541bb8dfd13e620ec1604451873200f41869381019a14042c1855f0d7a169c00b8451275600fc3ea864b0a6a0c6c22a841505fe11f49c3807888fb008c039885325ea3114305899d08fa07dc40089cf139a320c630883b0f651f562c1938107320d9c8ce94bd2061169e9d5865d219e43748ce455f819a008c01e830d270214042c193ab007e00d41cc81110042073c19d927d095e138c2d387b90d36157c3ea4583821619842e3455f8b06157ca1647d58b12005c9c6831b0faa117a3dcc801139a2f0c63089d517f2273c641928505321ece72690e08b4f2fb42289055002e160c82b4501804600fc01a839902221ffc25984bd0b86497435e927d054a2fb42d3430d807a03343ff8023007e00d41cc811100ee0c34439853521920fcc28084b3097a0a9435e85c324f91af6074855799ce04ba280c0750b8e520c8dc9474861b01dc1cc87ff1782161418683f306722fb422885a720aa138c29d965a861b16143ff8bc1004600fc01a839902220c34097855709c612cc25e85010549155e03a91b90a5e14ec305430d8b0a1ffc5e0802302220c3415284b309c614bc29d95a6861b01dc03a877328a2128c45186c8854b015c01c8801139e27544e68bf918c22f0c72c82a506622ed47d8841b053239d42ab80091b3d0a9658e8b1b0f662b8a14cc0570072247c1988bb51f62106c829922f1cea155c6cf808b017e02f447b89611dfa0efc15790fa807b03343ff8023007e00d41cc81cb03920a945e08299061a12cc25e84bf24ba005c18d86bd024a03a493e880113aa27345fc8c611cb21ee42c2899f0a7a4e343f0803d25091ee69c0807904260d9235ec4bd24ba0e64a9f81c9097e005c18d84bd24ba1ffc5e0829903964eac01f80350732161435e87b90c961724090899f0a5e14eca8247b986ce008c2278f5f0efa332c16046bd897e005c18d84bd24ba1fc482885bd28a2293c22792ad2496181a186cbc1053207241cc830d06361af42c284eb09c60484092853d0b961f9c22790508d7b072c9d583992702192403c86bd06da414410985cb024246e46738fe309d11af6092811b09d2172c3f895e51216569a2f6d0cf0b8e046c1b342998392169c14c830da0aa005c2c1830c85330ce41f98399084e3a845ee828f053a0a64af0836701fe16140928ddf27a1169e19c83f3097a12fc00b84271d422f7414c80fe854b03349d587ff0a6a415c152830d8b8e170c09084ea854b0e6406687ff00460c3429a90cf03964eac25e85c3054a4e4c1b38ce72702172425187f11a763e6c3604535a0aa192c01180cd0ffe21cc01f83990a6a0fcc19c8f628a6b1ffc011874319664c2a186c0230ffe4eac1cc81250236170c1868f1f097a03a493e82a4861b170c2e39057097a267c074927d1fdd033601f803507321ffc20485350046352435e81cb03920334092811b0b861ee4867938f0b8e0d9400b84b30b4e0c34676844508a6296c5ee85ec8f733c7c25e85bd1f2603a2066cd49081220541b690511a6e0c347c9925d219e296c9378bcd01991af66a48815006a0e643ff87b91a6e433c06686bd0c761faa3dccd49081200fc01a83990ffe03cc35e90cf06ca0c343dc882f0fd61814168954a8f7310241cc90cf06ca00d4079830d14b6352404180230ffe2f8441082c9042611540748415097a2f342e385c3023a13a44008481139e27346648c611e0e528a35ecd49081220541cc80cd20aa1fac5de845117c217f41898f2508a914d620493ab006a1ee401a93ab100e00fc1628535081200d41cc87ff1a6e0d94092811b107a12fc9c78ff10aba139435e86ec907b14d41cc8d37023610241b281c9039600d49d58807007e19ac00b85c717f612cc25e844508a633b4074821703c64a242f6c30110021df470345358a6a0e6401a80832756201c20488210fd617b43fa87f30672) (q (ReplayFast.packedGroup 6 0x1f0416d8d9c94f729cc53d4a918eca1b22546c1ff07d63c8a49ec20f04e11a460bd87b282bb1a440ac809920aa181c0ae86331da251fc7084691927a2ffc28686990d224cfc14b940f05a63b9a544c2f504e92a165c283851611047e08f85b695031cdc4264a7d86e6205a49ec159127a400c5e2842923d1278e5c98b7727c22e0249ec93d178a06f40dd923513c61a4249ecbc5013624f40de923502b24f642d84a7ba3de2e1253ccb911b1a2dca4f1c15907ae47a42828909190201e23d6c06b0a8a278a219c7af0f5a10ca53ac947128653340fe8065027a16f2538c0ff0c1529be1608de694db1cf439d845094d3294c4db45fb8bf617dc429861709290a9e7fd82a715e9299610b91bc9183218c21588c094c31fcc94a80f7273e309a02cc95f1906145c4478817103617d42f987470e8a05b4235854d00ca0162008d0650dbe004252ecf511685296631e8ef118de41da52acfaf0225294636f934c840308045b6491592ea27944f985f50be63ec448a4a4f8abe1142526c52d08a1291624a80d70b052786577866f15d90ea6181936108ad015e2539360807300e402b83a8932b015c4ca474d80ae1d324e3c0572011267e01c80571e69264e01c80571d25050601c8057028110e602b80390871261e02b80391c25259601c8e7e92b7015c01c8e2292a700e402b89528d0b015c342494180ae3282497c0572055004e02b8039002524b601c8057138d245602b8e1a921b015c01c8bb8909b015c42648ff80ae39da472c039203d21ee02b887a918b015c55148ab80ae5702452c05713c1228602b8f4c913b00e48f6465b80ae00e432d489b80ae00e487e48998072015c81648978072481244ac03900ae4eda441c03900ae3e92440c05700724ce243ec0570072334243cc057268d21de02b934490eb00e402b8d6490a700e482c484f8072015c66a483d80722aaa403c05722a91fe601c80571cf51f9e02b91c48fb700e487347d58072428a3e5c03921551ef601c90ca8f7300e402b904c8f67015c89646bd80722f3a333c0391fd517b601c80571b3d170e01c8880801f00e400745bd807221e22d3c03900ae41ca2c1c03910f9157e01c88768abb00e402b8bac8a6b00e402b88a48a5b015c01c88a08a0300e402b88aa89c700e402b889a811700e402b808a8963015c44144af80ae2272032c05700c9125602b889888fb015c5ea445180ae22521e5c03910e90f0601c8057125d0cde02b8039112d0c8601c80571ac50c4e02b8bb0861b0fcc90742cb953e14c45d942c186622c8a15fcff717010a965c98b2316fa2dcc33f900e83ef1ca42b193be824b2e2c5be8b7315ea2e4c3c3823508364c4a08ec0230812218c3de40cd962a491c7d84049872e245201fc41b18c900f69d5803f019a00f402483df0a2e38f4a5740498732012408e84bd242104761cc8049242e0db40fb85cb023a484424a84e50a5a09841b2404983ee01dc06693ab007e00d41cc87ff0092088c25181e7097a1a5423f94510a5a140c272880113aa27345fc8bc329fe049482883670b960c9c08085d12bd90496092811d057e172c3fe887283cf49743fc404983ea07dc9d580cd007a00fc01a83990676085c0f181e103ce0a9418680490b7a1fda024c64b0a2e1ffc0248801139a318418982c10dda0f042c282ca858313a427181250b0a0b02189c801139e3324240853d0a5e1c9c766958f0d52300466540498ffa450c21688c500910c3619d884e80931ffc376880108fa3c7c4e789d508aa01246648c8311d60c0c75f825d15e62bdc6528aec858b0724085812e854b0cec1cc836703ce078c10b833b1ce2033419d81cf004207dc03a803d275600fc01a839902220b1400e83db061a0a9425985ec807721a49ac803a861b1ffc08887b9054a12cc2e3811d1d621bb4186875528cd0b16088810b241e14d42e341f7807a0e640fb831306420cdc16281c90cd63fc4090812520a2172a162c337064200f40fb831307320b1409785cb01e61fcc90b807905920b0c10984550d7a06f40af84510cd50b1619b8321007a07dc18980cd2756190401a8399021619ac7f8855d0ad60474271836d058a01e41e5819324fa1264ad142c587320db401e93ab007e00d403982c9264e0b0c67984550fc20b14228c3db29350cde19080cd007a07dc18993ab0a2e00fc01a8399219e17b42e3810b06ce0d948ce80f3023a07d416182d1043e0b2467984e908aa0f6c240890b100210d479289cf1d9a563c66486a912190c8601e81f70626033401f803507321ffc25984bd097e0c8422881cb00f212bc2e49051066e485a257c11b19ce084c1b644518ffe0e6408886bd24fa0a94228810b002e109c22c8455063621ca228c12f0b9203cca30921686430e6433585bf039206f4097845908aa03cc7a3887286274eac1cc87fd0642199c8a18669085a11440e580790626115c434858908fa12f42df925d09620584280812501d213b493e84ae8a0349741b6821301a511f62e581211e3d11468a1842d0cce4eac01a839908b2115443483130b1201e4079812f06da16fc27183cb24fa126435e43cba59a088a190c7fd275600d41cc8e9b1fae3cc42e484bf19ce005c93e9497085a12bc2c484ed02421154189923b10b907de01e803f006a0e643ff84510396072403c832103ee3a6c1e584bf0075) (ReplayFast.packedGroup 6 0x259e1d68be317da0e8c0278beb177a2fbc14a89670d3203ac673813097df4f9c65c8c6e92cf18f414a89ed12ce16dc098849719cd259e07584bd12cd2fb6a40800697d703d42894be38c6a55c4adb93e70a0a31ba5eecb771712496c5c7435786ae20025eac63f19c5058e31e8ef10c6a4d740b18dd2976712940ee8e98852b18f47788635052a2eca430c38f10c12eb6373858509d9144e1d185129583091c17a87a70e41286e34d8c5a90c3080c63641b3835606cc0994813975612e23b0c77f1f7a3bac83387c102822a6a35dc7870d750e3659e83258ba22d3a08ec0111d920e34574832516a20044409886116b604745808b5716aa3a344c78c3129a22d4a0d7c8291df62fea08eca1b035e1d8408e486190c23b24008486190c22c0474880108fbb0e6c43387dc90c3204c5398b5516ae0c945a8873f002220545a7838d15d21fec1a28e8d131e2fa44338c1513ce306c4308f651c2a29f413f842b07be405c307916707b1204e409801180222d3a499c20306520e041a78ec3199a1d2c4b243bb8c4e18a4526401180221fec5ab8871202e2b3c3e48be28023066c1928b51002224ca133c78d0ab900463fd886d0022044c667838d000d01b61338599071a0eec0368761830e21b41cd84090106499c0c58bfa80db1ffc03681870b320c945a88b5514e64a7c3b08b2a8777066c133838d077600463ff886d0021099e0cd8b5b064a2d441338c3d214116962d2896495572eb42d8438d969e1fec1c690d1159e448c5f1438d90e20e3459e8aab1b322d6a555cb5316ae0c945a8866f10ce066a1c6c38d159e1fec9b98b2b0b9e2d3a499c93316a51c369888838871b174c5a7426784ce2d4a192c7fb2b7e0e341928b4f10e2219c0768bdc89bf34f423dc47917a90e36192886d10ce066c438838d0dbe11ec202811309be17a458044058d261fec2a29105093e10140c785b688f70c94438886d10ce2afc5ad8b531656066c5aa8ac108f5137e1928b4f10e22afc1d084de871b0c945a78871157e2cac3fd921b071913a663386c109da13a46aa877689d31b0427684e90eb6329a2ebc9ef251d137e595838d8bba2b3a192c325071a3a44580447b96aa2d3c5ab8a730e5e368a1c6c3251d922d541c68b53068a2d6c88487fb08f6405c71084df018d11ee8848b2b064a2d3c59e8d111be22d5a1c6d1090ffe2aaa192c32508f62d5a192c7fb199e2c043fd8c890f76175c80b819b15d20e041c683248baf39b4076438d96021fec6448ae9159e0e345a982350ffe175c0638d87093e04042a292910e1a2d525f1c5dd1655175e5ac8e810bad0c96089833108360c925eecb2b0b9e2cf25eac4c12b552aae1a28b59169e2144555955a82b71cb48ea401196b2061c03680952916355c8718b0103361cac29f815b082a00445aa915713ea3a8c126832916b21fec0369363159e0e0c4c883248023438c6ab853f02b610543958095160200449b78b512642349a008d05b002109861308bc490830ce492441cd97aa218c4158829039a10b43fe93311aa217120e6c863039a2c343fe885710b24f2c8a182f32b7107365b388631462008c5ac8b850a7e2e2c0e68b73191618fc5a4858d16fa0ca491e8bdc839b2e145c58b7d0efe1a1c395869f1df61dd4166884117c607341d18af518fa372a5f1d3cb20d6216a5f0c02311822f5c1ea82151e592f56431882b10521cac8138c491f022dcc0c58bd5161a2d245b38be11f964ba25f0c02316b2163422c8b7d0cfe1f345eec5d315ea0e8c56d4bd580462d644319027169216344158f81030a063c6248b7310521cac63f8b7d0cfe29bc4c78c2b03ea0db41cc8f208823063c20883669197232c2538dbc979f0e1c5f34bc198de504a5dcd46910152ec6142828108712ebe1d290c4975b16d47048d869757251429a4ac79f6237dc8294ac38ace4c52560c9b9136a37e46309498957b350c6c34ab98a76461c7b54ab5874203ac34a8be287430e841a04ab1929611420d7c7fb10da405c0d74aad9dce19aa555c1290ff6031c04784df9aa6361c6a18c22825336640c384df02520142554c2db10f52a963918f0c8b431b842d04aa38dc2442c2d0c77919161682550c0771d152a7634980251d552a663498dfa952b4a8431e85b4835f06bc67a82cd1de12a464108c53177904a609484de92bb2d9c325864f1b862d621cec0f7073a087478e4905894e2a4233bc6930e3d09a6252853f0a6e09a488945e781f2203480d807889b33144414863d18dd06ee2528693215e0102051c1bb1845000626586870f0e028c26c8dc50002269c4d28df9136e48c226cc9f313ea37e4751923089971a1c3c3908b106e27cc4f88df9134a1b342a68fbc81471e1c05184d91b8a00044d489a513ce26dc40b91cd0f7d000653484cb035214044aa855d0f0e3ef4775800113ca37e465b8d9d06de2002000c819102e05ec157851b0bce11f400084f689b327c44fa8c83134a3a8c40b8fbd0f7e146c33b857a814729a43c3895912ba028c482883719963864b2589f104a2320c4d2830b10320abc77544cb94d21a1c3c38839110a548c63290f113e627c44fa851b0a9a37e464189a51d46367440c8eeb0f821efc33b82af04a2132c26c40a38d0e3c0c29681a92a46028c25c4a698d0e1e1c54a89f522ae45cc1718a692c052a563c38ea317f2)))) (q (q (ReplayFast.packedGroup 6 0x19fc49588d7201e0ca41f7411b83360284327883702363cdc3c396548237028443885991d02556a05cc0a103b630f40cd859912ee047432788150c4603b405c8bc70652046c088810913c20e04100866f0f0e08d47228a291c8e20dc70087470e8a0fb44fb84210846271c3339060840328b4100411b902a298a036c97700d90306985819a814316643fd80a10236095c26f80ed2a4a030226fc257175e008c08e858d09be028412b811b1cc2008c6f444df84ae02843fd95270181095e12b811b102a3a449da42578b32028412b8977023a16345af8b610cfe046c3748aeb16ca1cfc3e68b0284af046c5b28b5f0e7e02842cc881512ee2d849da811d0cfe1634898886716061f344c88aea823730f4050c0a119f202841d3811b181e2daa08dd40901420e9c2cc8bcb237625dc36b819b023a2d94050825702362794596940b27121b7c1058aea84af20cc3dd8815276a0284419858d0bca1eec3fd93890dbe001c0898e610d2612dc26f85448237186c40b873f16be223c5b186930e56476c575839b165a1fec40790a7041627cc41c841b1eb6044a060c0c116d62a4405040c190661bec050c5991abd00963968e8d22fa263c2c985951862305466e90bd13fe29fa008c0a116d22d2c008811b0ba6562c56e4011823602845a5802516ea287c5ca8b8d16d22dfc4bb825712c61ac4008851713e602e4a3e898501823152358c11b0ff632ac5878329143e2da40508b4b004a2dd45bf897704ae19fc00889f30b1a235a118c15507ad046e59c80a1023505263c782311c0102860508c3d029102860a480a1004a16ce55585078ff621c48d68ab9101111262a5852d1d7105fe06b87ca8293287c012817f15ee05245ba8b7f0cfe151c5b490f904ad05fe0508add074a3c544118b388293009450f8b950ff605249a6817f0dd233120bfca1f004a2dd45bf854715ee05fc58784058cfe4694701417f95ee287c5ca802516ea2dfc33f854701422b743fd84051f460e1c11a8e0313423b3c0468b2506723e74049817e880b287c5ca802502924d3405087fb11f2192c9404149804a287c9da9487014300943fd840504924dcc0508b390dca11245b48149161e16cc40f8f9d0fee141c50d45b3865200945ba8b7f0cfe287c2a38b8d147a004412b89f313ea26146fc88d71d4653342188f2710a616cc81c4449804a2dd42028b7f0cfe287c05086e50a8e2e343fd93731672092451e832716d232f4224801104ae27cc4fa8df911ae3a8c2188f2710a640e415b85b392020c2a224c40501421b943fd93731672009465e8a1f16fe2da43fa8b750cfe151c5c68b95103e48542248cdd09661714a9a8a4b2a8e1cac7298da3164a26e413089851c1d11265bf867f171a266c5fc8df9199227d44dc8e0f176a368c592872b18e62e6a202caf7004a2dd450f8b950ff62dfc11a901716d221c45c68cd913362fe44fa82570d6a36bc5874025804a1b5c2d98add16d22a544bd4025952a2ce4012811b92ce2da2012ca1f152a1fecadf8b95004a203c710921b07361124220811b0fee10145e2849f018d101650f8a551729046e3fa86950d2e1a4c9ed94cb2b460f5a012ca95004a1a5434b93db2b9a1ac2012ca1f152a1fec0128405096e2ab424f84a7006e046c69e4aad943e009420287fb2b7e2e5452b8ed52c6510163fd95bf143e5892012c7fb0fee287c5b48a952b7e3aa45e2849f018e0e9c01288f901f63a1a012c7fb0fee2f1424f8405004a31ca54aca1f0df509ae252826a8df71fec3e495bf0df52a4643391089513266c4db8cdd1e4e31d453fc5bd208d287ea8c8a1f0dba1b8c7648b7f16ea1ba457b8b8d170e53444cd8cc91d1a3a445874a1f96722da48dd9486942733fc71083a50ddd27b68c9845892cf173c5a548238bba2da23afc7fb00d51bae19d8f3c8d671fec1508d4f0d663aa2226c8f10ab90b0e06d80e1149d094e9b7902704a60b0c4108f9927821faa161c25308124dbc4178ef1089a0b0c7cc847b87325072226c253081220bc7789481190a11343fa925d0e421c9c9ab84750aca005cb06835d0b6d1136129840926de506c7cc4125824a2c8a097c305025e480208cc409204e0ce408c844d281a3bc414b93771df2110453f8d36889b0ce48138759177a1d7c7f380f91b7a110450f8a5b2511046631a93e702a647cc08c8bf0833b067435e4253a6de32140238f9883d3453c0b0d39918dd04be3c38bf282374bec26185690e3d011e813948126de2a440238a9502c23bc431e8635104604bc08d80072b2a5422097c297281e25c483d92fb0a122ab42e287f322f1011e8138a912902011ca0683f91de218f431a8295052e07a45e280eb19ce0f542228441025d07a624b84bd0d320a442db89ed155a094c272404792ce52049b78be316462c8458b8b271632193c5098047163905868138a91290220bc2da940d07be035408d80071e7d046e1d18a95204e4dbc08d882f0b6216d42268c6f0936129c29780eb0e4e54a40f486eb04e9046e1d18a9517c65204813936f0c7e3bc431e829510460c740b085af01d60a4423d80170cd651ecaa394b925f6046c2e3447b82163b040de847b0b8d0a462608f1282c30c741d185b7058a0584148849f08ea1c9ca9486eb15110a46673907b01a60a443f98017156e172254ac6930d321a6c0758a9518b5) (ReplayFast.packedGroup 6 0x20e4642812e859704745ac8b4f14422ab45ff88010caa194c4e789d5139a320c5fc8c61228e15c20fbcb53169e04745ac8a2105962d4419d8b5b155a20044e789d5139a320c5fc8c6103ee2d7454783611602159458b89a31eda451c4ad4565853e21020fbc7fd023a2d641658b5116a60cec5ad8aad1002273c6418cc903ee159442e87a316ae1cfc8db837b103115961658b5116a60cec5ad8b5d06c23e8c5804361823a2d645568801139a31845a78a8f13aa2fe44e78c83144236940028f77162e256c32a959c8677520420189cd18c20cec5ae8b5309b62d5c2388361162d136e34d8753052a1c9c39085650ecd100e08e8b59041f083c40043619fda33dc48493570806007219dd48116ba2d4c08e8b59053e2c5c6428b57041e00fa165c1f70d3630341658b1706c22c0419d8e7086c304745ac948109b62d6c5ab8aad00610b2e34d8021023a2d6414f8cf712120f7c0c191fd10fe0b2c2538361100e1b1a606c69b004204745ac81e9162e3fb414f8cf712120f7c0c1801d23fa21fc9ab82cb00ee0d847e98807960207d479141e996ba201c5ad8575052a07a2403c11d16b22ab46918aad023a2d645a9869b169e28846418005160220044e68c6117863db454793190a5a201c5ab87511a1e25cc57445719906268c4ad41f783ee33dc48481b7030600720fbc1f70ae24ccc7d445718ae22c5c3be864b0d360084a0387a316ba20dc4f88c8516b60014a1b8b008ae315c458b41f79fda2c5c0fb8571955a192c3fe8b5d08362ffa0fbc69b004207dc0f787f6841f04745ac838b07120e145678ae916021024107847a87fb15c43c487be86c30ff425386c706c216e24bdd2b112f50bf637082fc87734ac41dc4c09934a1c225ffc11d197e2d62558c801139e3324a6689d517f23a8c4d28e8d0e5a496c38087c118ea3474945806e90ff49ec83d41bd85fe06f4346c56b002d153e194922e8a3720e4171851a89ff2c5c00289cf143501fe14e829700fe005c27f92f910fd146e38187050d1a146c2a78ab109ed286e5568a1a97fb109c90140318062348a5f9c74514992fc6191839708ad2fbe3a4847c97db152432d4be3991a0ee2556c11d16b22ab41c48ae8955b2d3c08e8b59210e2ab408e8b4f16b200d45e5c5df159d2ebe33f802f12b52ab65568b00973b1a9c1a58818955b04741c28b5886f72d3c1ef8aad160204745ac85db0ba2177c5958b3d06f62b3a556c67f023a2d6455683851b7d2ab608e8b590cfe2d3c1f583ed14420d2c40089cf13aa3a8c68e8aad1b422282556ccc9180621ec93188a0952b1f046ca887a94c71b848024a4b800a348a50fc68b0b05286e08e880116b126f65a8802316ed04ae1d180e7025507ce19f81f29363028400846e5872e1b924c5c697258125ee2d885b5094203bc03c4967853a005a495c4a726c233da47cc4850d49208e88285b50b6203ac07a84a70d2e50923ebcfbd13fe13d43b047cb98de102c03384ff26111da68a48b48804f009c015825c8dcb087499686c524ba126402995428d6308848894619865246ca2e0c08b12050fbe27886190be50cce1d18f1a815b02c41f780ad06663d9a28ec86f187102b619980b10efa102463783f9205e14dc05694c5064617a21f7c51d0f220fba28ec0b11a0e061c81d886f106614742e086b118de01e4418872b0ec630047668c03264a2c1a358c0b110de1ac228ec0b1030e40ec437877d10660c8c1d1924118de1da403e8c4b0bb625fa1f7c0b1030e40ec419897f10de1df428e85c106460e8c9208c6f0ed201f41f7451d8162061c81d883310de092428e86b18ed220c420483f9205e17a4056451d8492341c4378c6f00f220c4395876318023b3460193251611137e22a87d708b10fbe2ed8c4a866720cc058897f030e40ec5ea91cb0f2250ba17ec21b22250bee31389b0857b2e742a242458b06253a00fc01f19cd090e121824505f60bf47f64257805a00a42d6411ba1ee0f6a05cc67f017102860508e9100d9028608d806d0142166443391bb2212556a08dc06d10ce095c08d806d0046047405082bd0666137c5978b711a220fba26fc67f09be279471c965489bf1634983433393220af408d825700da008c08e858d0666434c5768b71247a0fbe7648b6e866701b4011811d0b1a02843118fc10cfe1cfcac342bd8236095c0368023023a1634050862316da2dec194873f057a488a12bc11b00da0af41948256857b3b24766425780da008c08e858d0142188c46b89e50fbe044c1f2881d1d920dca08dc06d004604740508b071422376458280b916162194612954e817316343118e390b9e1cfc46689e513ce320c9118d6903aa37e47518d1d06661224247800f0b7a31d454489550aba1dfc32884f925e101b6050859900da0284311819b07de27c464188170c9e16344af85f30a3a206c15e85f502da046c34f825709be0fbc4f98df912da27c4050819b0c9e16342f2811b017220542cc86230ff616b42e7955b0052262c5988b3515ca1e1c02c913889bf046c05c80a10b321b5c9c4955a84af00b42328065127e095a1f7c0a10336193c05c88370b32173caad8b311d021e1c4388b3484af173c2494201816e05ac0a3411b817226f408e80a10336193c2c68623023627cc4f88c8312be205c40d85f30bea14740b682bd2bb2173c50c8b31095e)) (q (ReplayFast.packedGroup 6 0x126c5418ba5096e01e443885b5031620243e984ac89c316c477a853f0a621c7a25bd36f0ff6126c5418ba500f221c492187d3101110f63fd81bd1fda016c14b8f9d087a45c44bd8aaa887b06f421e83d700b60a5c0c880790a7616dc02d87fb037a3fb414b8ef1002210f41eb819100f214ec30783df1a1a3e7406a88c901d651ac06387c9178e32c4194851e887b016c3fd81bd1fda3e7414b814f019201e49cf87fb037a3fb47ce80c90b690f3e14e829702ba4bdc99f80170ac6481c53883d31f39016e0de8fed0ff6016c1e787f52b422f121e7cf9d01fe0f7202dc1bd1fda1fec1e7805b1f3a03241ee405b80b61fd45e2872908ea16c202dc1bd0ff6495c21e8079096e0b4c5de8f8323fa0f541ec87f519e6016c2e544b7a6c234121e7c5b5079e10f629f85310e490f3e0de85b524ae4dbc9b083d51a0a2f147c18a830b6d06f63fd81bd079e10f47ce80ff029e03249b785b51fb2191a0dec1bd087b1fec8b441bd8ff606f4270843d1b9906f6215819b26de00445fe81bd021e1fec7ce86990a120f3439487270efa1e9439584b70edf26349da44e18856066c0de936f17fa1dbc20a87fb178a15145cd83db052e1e2c06981011fb201e4270852b0f922f1c658896306520e0c73e44e18ff60e9c40781cb1dea04d427084aa8f17573466185670ff656a23b7c7fb06723e741f988c91a0506f65fe96110a1618cc99f860d26c20a5c0de83db0fea53e20f9c69b03e51d9e7be80788e271a64389814f07b5046e08d83d48ea71fec6d940e581ca0d52246c3250dee193c087864b07f220bc24686068e3b044c59146f783362e4a35bc4f509e2293a347cef112f5197e477894b051201bc38245eda0ce11422e3c203180621841a78177128115c623e91f68acb1e2497644ff8d36352a14ccca906620a6400485ec89b7203435b922685170a2c331440b8d2a413a201c24509ed003e00788ce871b20bc68282971de10cbe1978582821f043c5a9433b8caa1f8c41b420f939e27346418c61066e20da0fbcbc90cc504769ad818517f5043e08e8b59169e41d40878b5b03ee321408e8b59041e2d3c0238bca849b1b3c3698689097107de08e8b59041e2c040878b5b03ee32145ab837b16aa1a1c5ae8787075a2d3c5108329070a325c400833b1996319457489cf13aa2d4432a8653084233347518bf91546022c7938b2b049a237c8b58733041221321bdcc8507f25204431842b1db620a4778863d0c7e0b1c5f041f7823a2d645a781f720e90d8643182958ffa3f2c7638edc83ef07dc5aa811d16b22c5c0878b5b290232145ae8b57155a00fa0fbc295041e2c0408e8b5903ee2d440878b5b155a0cec6428b56867719fc3bf8ab0852b0a5459e42b197563b2a0fbc11d16b20e3415881f685b7218c52c832485632c5c0878b5b041e0ac416d432590c64eca158cef10b42102c3b79364821f083c58084ff041e2c045a78a2105622d7450d89cf13aa27346418bf918c23ddc547810f16a236947b7895a821f0a5459e810f05b72d3c08e8b590bb6442c595410f821e286a165cf3119cd043e1588b5d169e183c16586530caa0a5459e810f16ae04745ac820f160228844e789d5139a320c5fc8c611eee205c40d872b07d6256c5a8920d0a5a29b45aa86931d32421a165c2b1052a2cf40878b57041e2c045ae8aad0596108c5ff42cb823a2d3c5ac85db0bbe2cac5678a1b169e28844e789d5139a320c5fc8c611eee205c40d8a8f0e560fac5d9895b16a10ac6087803b16ad0a5608e832516b1043e08e8b59169e41d41078b010652083c580811d16b22ab408782db052a42cc1588e3c852b083c580811d16b22ab440089cf1906092414a833b0f162d3c165872b0e7e2d4434990af210d0b2e1078b01023a2d645568801139e320c50b8249052a27547518ccd169e288472082cb0c1e189c5a8887b0d26368459586e1094a34ac34786c485972ab408e8b591002273c66482ca86773ddc5a742db821e092414a811d16b2083c5808aad100227345e189d517f23a8c4e78c83169e0cec16e8a171eee0b6a16ec577223d0b6e5568a2110f60b6c16e8e890d9d0cee5a787c120721cac39f8b2b16a21a4c8574295823a2d641078b01155a20044ea8bf91d46273c6418b4f14422d545e8877f052a580c50b8f771551043e1d68ae9023a2d641078b01155a20044e68bc313aa2fe44e78ccd169e288419494d1046a1fe4546837506f22d545a881a5021e1a4c1e08f27192e1a2465688950e561d1424a8583016602d424f86f685970dec8db429b87e60ce41b58367072e088a0bcc69b0d321c742b1856102f24faa14ac6270e76390201dc7fd10d200ec5059142807721a43fe92610075083e5a7811d16b207dc01e8bca83ef04745ac8b2b0bb62d3a0b1c4090cbd04be31f8162821f043c34d8021169e04745ac85db0bbe2cac5678c631a521ebc14d93be821f07dc20a869b169e2d74097829f021e2d6c50d89cf139a320c63088392b3a1df4390872b03d319b440b410f825e043c0f48b50821f2d4c0978403139a31844ea8bf9053e2d740fb841509b62d5c41d8cdf0c9610a408c80470966043c2e341e983ee1a6c3ac829527ae16c2097cb5d03ee10545a9811d16b22c5c0f48b5105962d6c09789f3196e083a097cb5303ee10545ae8b1703d22d441658b5b1076) (q (ReplayFast.packedGroup 6 0x44598934d0f0e56fc57281bd106e27cc4f889f51bf23a8c85e82dd03c6043c10cc61512be320c00c8113225e451c24a8c5910a617d41d990811131078e1cd8c9501f21fec4078edf1daa03ea0dec64b0c9e1acc08741b18ff62bf40d8886d10e206f44078019022629442f441bd8032044c57e81b110da004400289f112260dfc56341b18032044c57e8cff074a17a20c8c8990239060652f8b3482bb008c087413395a6401c56240a3a4ba433c25e80a30b9504a61ae8276823f19fc597411d8bf6184c2fb411b8e062ec438040378ca630d2010cec9004200dc572886719fe3884b07839f02361b7c55c80c6806f00dc5398023021e219c6078a13074a0b6c5788aeb15e64cf4008411b8b6a16c49108aaa806f21946f8803680433b2401080110492061c42f8e2105b61bba010c021023646ec568411b870e044408d8b62804304741248021023e219401b411f8ff61bbc6b540218046043c34f8df1004226dc8dd8fc280430bc400c8113000a4e5c4bc872f0041047611a8019022604441c3811b1d222c2406380051b0e244c10c411b9556046c5398df10a0d046e11a801902260cc4a2b89a11d9e0de40808d871d22031a04ac04b224d01b60f1851080b31134144402196de0e8456b401980320084438806c8033016400c8021030e00441b980a10fbe066c4bb87d9167a263459f406d8042309400c80379d0216ca010c0210032016401b856d012a21441fc886d21c620946ab81af1de2358477d8a13058e04a427e811b0ea500de0108019075a00440508037168e1bc45a18ae716821f743fc8afe806f006408e93b503360164a328771002229cc01087fb00da043c0998109243658dc08f89e1006e2f1c307933f070216dc1948885102e0aa406a842313ca279c53b89851d460fb490f87bc8267057402c87fb025204cc94091d10cba41541fa828f17fa0f52099c15d02521fec5558d790b0e19745fe41298ff60ce45e28c230b9612f423980c6823b00643fd88671aee46ec5098669023a2f146118910823b51ac3fd8d7722860be48dd842b0fba0f741ea8d251fb24d82047cf270fad01b602c8a7300220dcc03640218ff641e40108d990022006402c837314e6207c08783a5181e01b63b7819a804306b405080112642438a00cc019004206b44df89b0804300644bb805900da023c00c8977021e01643fd8a73004216340508011012a0fe44369093104a355c730811d03361054213864f00d620fc7bd89f107b60c9c8af89c12cdd008600c8977021e01645a28b4315ce2d1ca68899b190604a4008886d212644240104129968e3d3c59f406d830e1f7c008819b00da491c81e40ef9e9e396ca6840d199ce4f6a047c7fb10a20044b0480a100324e248dd86d7004303440cd40198032008424f910514ae023c09480ef1916355a094c5b700ee12dc55a40ef8ff6016432383a701f5023e00c849f0b6e295c34a87fb1d524a5a00cc7fb00d604cc5e28059003257342da808f00e60644151408f8032573407785b7178a1fec6a9808f1de503be00c8ce72b9a16d42db8bc500b21fec8bd80fb0b0e1104710401982662f143fd8cc30b96034c2b3809301de130c00c86dd0252060401186fa8303442c550864704d212dc35841338ebe0324ad19145088d047e3fd8d932435037e7ec85b7095611cc7b540d19652034459f8b4700b229cc5a28977021e491c6b88837002227d46ab8ea32a61016e4368011212a2cfa02cc05b12ee043c1d687fb023e00440508a1d167e06b4573818100b22d04099867f15fe36dc19483810ff22d1c96f819b12660fb41f589651992320c666908112c2315470f859508a201942af893f125e177424840598302047c00880a100b606b43fd869301be3b240cd80590efa1e1c39084ff168e0a5c524822120bd016608f80110142016c0d6818107922b9c50e8977021e491c41b89f313e237e40d886d70da6380c5a387e900b106c63fd806b023e0044050805b035a037c34986c10d861fec7ad8d0d079e08820c0c11f0022028402d8b428267047c00880a100b606b44bb833907e6353c6818a5b27d60f5418680fd0302057c87b80e8823f355c08f8bdf177a04cc95e8bbd10da375c0c28bdf030e06f438783d905fe10cc0d887b6837b21b47ee8bc500b621b46eb93210eb2061c3fd81bd097a351a0dec05b12ee1fec0de8d2d1da6281a0decbc5023e2f7c5de81330a121ca41e68a06836315ac2b4937882671fd4389411f9aae2f7c5de90c7030a438a02dc05b037a1fec8b4811f02660f1c0a781b0878f295c03a87fb0d32125c24f847508e63dacaa385cb0b8a55c4648810b0ad619aa099c11f0ff645a402d81bd078e01e47ec843d026606c65e28e29173504ce3fd9169023e0f1c03c8fd9087a016c7ce86990936140c19c82610522551c9879297097a005c0858cc3266606c47d4967100aa0e9c099443d81923e7434c850318090f3e3fa8bc508ea503a1e3c7fb037a047c1fa829707aa0f643fa8bc5281e2f3423c84dc823f1fec02d81bd0e1612dc38793511d522e6c1ec83c700f22ef416683cf087a16dc6928aa10bfe330c08f95b2887b1fec23985c50bfe2a821e7c7fb0b6216d42398d2528da172a1e3c07324ae025a02dc1bd0ff63fb402d8297079e10f43fa8bc5078e12b225bc53f28bd12b69b787fb09c2) (ReplayFast.packedGroup 6 0x15543d040158046043c8a180ed053a00541ef8725026e206c277914b0bed03c60a385f681db450c4258f48819b1ff45fa84ff053a005c8a180cc81bf00447cc40cd8a12158467385cc818f00446fc8cb710023452060c0111e41029e2408e5681432f14118407f8e4201fc38f405b81ce034a012c01114722c8c5c28145027e1ada00ccb95003232145c7401995be2e5437b963716220ca4a6f801916ee2dac1fc90490043035407a8c8b105e16bc0ee84ba80332c4437b869f0f762b7c5ca83ad1482166419480190c6a3bc45b5810f0552011c4008b8917ba273c3968681210612046df85b703fa035485989610b2a214c2af8927126e0fc42ed80610921006637b85b50b62035407a848121660c445ee4011814e02843fd802100b60e6c01284c50032044c4078e910372066c0088b6116f615e406086b503c62b645b6873f1f46037c0498e530efa4dc2060c0a70042016c5b08025021e031c0608b9924d1031e3fd802100b606e401284c515424a5455540c1814e1fec010805b037200440508b7b16c20094748819b0736203c6b88b79098a0064060913f0b5e1bbc6b6852b100a537498640c18042016c0538b61004a4a5493440a78142008401284c50032044c063824901821bbc06680a7037a2d9410589f308e1029e05380a1004a44340508025098a031c12480c10dde008406680a70f0e20dc4f985dd0415033601087ff1d221bda060c7fb03da0082053c7fb00420e6c053880f0142009426280c704921bbc060819b05e200840788ad114121e1c00880cd037a043c41b80ed131903c606382490142016c0108025098a1fec90d83a10ddd031e3fd802100b60e6c01284c5018e030466781b9101e03c407b8f8b1fb20154136938108f503c60508021158a21ac65840cd8142016c01087fb0d6a078c65840c780420e6c6078025018e177457540c78042029c050802510d617749da40c19d220082050c7fb1cbe008202dc0210ff6397c01087fb0372030402d91bb0361016e06081090042009400c80a70022028450e8b3f018e219c0cd886b15ce25dc5a1810f248e1e1c066805b01db27cc4f887451bf242f410c40c79d020302053c0a70041030601284c51abd02964f6845c806736a46d140218042008c01987fb20f20a8a019c0210046066c00c80c7014a0a840608a9d0bfa00ca060c0210032008c0cd80c101e200440898bc7147e27c498540c7804225dc01284c50ff6029456c80fb22f60e9c06340a58042008c0cd80190ff60292060c0210046066c00c87fb0c960a84052d21b1c2e2952010c0c10042009426287fb2ab60294adf91bb01d9029606080210ff60094262955b074e31ac28b8011014a2bfc5a180190226047c76486f11882001a08fcb410032044c00289b707ca00945a283731dde20745a389e5188226146e58ae681db029401080192a81008606080210336043c00c81130ff603b49b1801121d64bbc96c40ed80320304010819b021e193c01284c502261fec0638aab1b0e2af429d81011dee12acadf80ed002243ac96c40ed8032044c20d87fb030e4dbc6358a7306fe37fa010c025098a219c8dd8ec91c42031c5558ab90042183c16d8ca31be22de40088b7b14e64c72060c0a5004a13143ff8b3f16c2030401086f681830304419801902261fec9b1921b202e21c400386df2769030600c8113083609045818025098a1fec56880c715560e0c6c385af0202037c1bb95bf1226245c0028bf900224dbcb3240a5804a0284008886d0b3213147408d5e804b006408987fb0182009459480a10022061c0788b35021e523c052819b248a03b457e8b310f0e001c2a09431023d03b606080251652028400880a790da1fec66740a5804a03048dd8d5e804b02948dd80a5181e030405280ed2a321b8c7648a731d9a219c3fd8ccf0dd2006408983310046043c1bf827703b606bc1ef80250b1a029c6498132804b28745a08ae715fe2d1c0128b4483b7006400880a1087d03b654880a58182006408987fb014a59cc0768a49000d0296060801902261fec0528c411cbe001a052c01902261fec0d880a50372001a0d8c01101421bc2060c1b1051e1fec17f87c903722afc9d58cb10022076c0cd80190226028c198841b01822dec5b68aef0e7e0e1c86b8f591c8503060cd80190226106c19887fb0f920bfc0dc8abf275632c400881db018227843c390128183066c00c811308360cc43fd87c905fe06e455f93ab1962076c5798b71046a2f3c48b8dfd17f227cc66d922501810bfe0ed82a38032001c089428f8ff6219c607837f1cda26447488019250e46ec011810f0f923b245398277051e2bcc5b8840516150a3e3fd87c90046043c8dd8e9100324a1c43389911cda303c1bf8ec904ee3b34539880902260a8c5068aed15e21cb4147848109ae46dc8e785cb131e16542c98101186230545e1837728ae27fc20c8312851f219c7488e6d23763b2452b85b709fa0a3a151c7fb0f92008c08791bb1d2200649438867132239b4607837f1d9209dc7668a731012380c11a89a11d9e0de408085cb097a135c52b85b7051f3924065875284ef29cc00c8113145a2dec5b68ad5160e2bbc5bc82031d1a263c4cb8c15121e2aec60d8f8906a635fc27a84f1050e29120d8c1b100422cc20d8ca190ff6066c59681b11f760e6c0dc8b35101e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa4c75b840b01251ede09c87a302251bbe105803b0dee004437747a38182442c06f479389de18123a1c49902651bbe3f6864f1f2220da188c0ff0d2a1fda09cc72b0d3e0c4437781390e861c7200ec185003a084c3c5c63900f101b69f58ea100d91dbe04c806d241d1da60af86388e8721bc7a046fb8416193c8c241398d3e1bec37783110e5604e410586f70c9e1ce6437870a8e6f197428680168e1720a4413863918dd14761f1845082731cac0f1869f06221bbc37d870b0e861bdc08f80110a3a1a0440589f1144e247c4f98df91ee6106c94d89f90e721cdc0f681871fb608643af87d508a20f8c77e8a97076e04e40a3828526263374115892d0cca06ba3afc681050e07f411c88a68ea7173c0d74743875a0b02385c69f06221c2c377471b85824a7238bc5b50e321c5c2d847198c0a565c0874717a0162674b1086068e27214c24a45f18fda17c41df41918e1217cc143859303211c3e4af891f22c604fca14470b990a066a37dc69f00761bba19ac95f066a13d42f9433592be25848d0833511311bce9f08b7a8ddf078c0de872d02251bb64e58b468dd3078c39781bc8dc712e436fc943128e16f4aae85008d1b1a1c3c98c5689d31b8436441b78d821b1c37089ee81db061c58181b70076176c57e85670ba22bfc7fe804f01da0b6c25286e103ba13a2076c187160606dc01d8b0b0bb62bf42b38d291ffa0c5c0278b0710020dfc3fe815d160a37643468361161e03b471c88cd1ad227940fa84811bf24e0c139822b19b612cc272966120421b7634c847e8d1b061c0db803b16062c2c2ed8afd0ace174457f8dd9160a3ff45f5804f160e20041bf8d290ffa28440ae8b09185e409434284b30d1a3e547cb966100f208fc38b468d8076061c5818b0b0bb62bf42e88aff18c605742b7957d0f7e13644db9397161d1a1671d8ea5133637e4664895f134a26e43538701183627fc83387c109ea2a6c0e98140836f00ec0db44bb9606061c2b385d10bb612ea0dbc9cf19062c0c0c3815d161606dc3428b0f01da2c14787954d0d261cac2b385d10bb62bfc57e8a63094a34a436387af1ae51a160ae89cf036e320c71c8b0e85f3176c58141b7830e06dc16d93f4836f1b7443183270d0a4a1c460924f07f20f5c42b885905f206dc34646dd960a1eec4ea8bf91d46273c4d2895f199228440ae8b030dba2c24812903f1f6625842c68b07185e1e545e88da31e4e01743eb46dd90c605748138aff1bb23ba2350c327250e0fe43504685939e057421592e7250e1a1416d8aff0b1a1b7458489c1160d1b76215842f10c6312485487ca8d0b2c0c4318fcb0f762754751902518c62bf46178da28cd7163490489188b471f0429187c4807300e43e3414185b20502187c5a3061d017602f805c81f71fb407d435f8d320d7a318c7fd0c6109a6370826880ff13fc03f40018e5e0002330c6932831136643184d88bf7218c2fd464780e635322f2c5e50c8d190e2f2866a8c831794321401d8bca00720afc5e502bd05962f281648c171794320450f8bca143a087c60b021d1816302810e8c0f181c08740ff81fe043a0a8c151021d18ce319810e8c6f18dc087463b8c76043a300c601021d05360a6810e82a7054c087415982b2043a31ac635021d18e631c810e8cbb1984087450b8a16043a286c65d021d141e286810e8a0b141408743bb8e5e1eec40a877f0af21efc4db89a5267a05741e78a69136a318441b8655151e141c7758719055e0eec8cb4039805600e20a0c2ab0281017602e8684804f009c45546d78efe2a922a7c3850a9d052621081488d5b26ac7e240a38d5a261a040c081014509a6134910a8d6b208482546b3a3ae061a114c6db04510fbe2c683ee8d630e64530461380ee2f02161c029058502a629380a88c1b356408f40138056004a23bc6e108ed182601588fe8bff00b447245fda95e06c2148c6990521069e34981a6861b0ce418645fb88121c6a2e6d26d146116ce3fe8c908467218c11945af8dc255da225c3970895161e34b897c8aff43040d8433f8c7a32e2097c33f025d075e15d81d6878b1d741e2456da75e1c722b3c9c5030d158e6ee81ae8ac350f408945419e56066a295d16103c5147ea6f86f68a2f565438e45119e52044a284cfe10431141e2ed81ec89e33fec10c44e1893246ba26ec609021d130e306810e89772bfc5d98afc895b2ecc2529490895702c40de811f03c6044c6898a67183511e60de820b207206ba23ac31b0fc1016e673805a80073ec400189f08023004481d444d80221da2223c01115090a9e00882a6887f00444f1443d802225720e6c011039910ce0088a7887f700445374125802204921e7c0110e850b0600882c0879b00444ca42a580220a921e3c01122d90eae0088a86874f00448da43a5802215fa1d0c0111a290e7e0088848873700441fd438180224b22188c01125a50bfe0088f7885e30044a0a42a38022546a150c01129610a3e00893b084ef0044aaa426d80225422120c011206d08c60088d5c8433004457a420b80222d9a0f6c0111471078e0088b8483b700441d541bd80222e2a0dcc01110e506c60088b90835f004459b419b80222d220c3c0111619051e0088ada82670044379411f80222df2089c01116e5042600886ec81f717cc2fc81a325a103b658786151605008e11c8f271dda) (ReplayFast.packedGroup 6 0x14fc13486c908aa0ca41c1849287a32a8c37092ff0cfa451440684a503ba262c44486952b5212cc2d8860f07a1124e0fa83df059d0f461c88d590d9a266c5fc8c8313aa37d4aa6439183622dfc5878add21fe0e4469a43bf816220dc4f989f11bf2320ca638e4729e20f7c19acbfd07ad0a4e07f860684a316340f6895f066a468438e813707b508de5fe84588403012c1c3825a82d33c9c3ea413d85ae0a2209cc383028d02de3258606801b04e4089800d0dee0a4c37481b105b602da09dc4bd18b502de105819b0ea6003437b81390dde05740f1811f0d0e0a4c0de87330e621ff4105819b0c2216343bf86e90362044c0f6872b089a379c47d88d7133626dc4b48957134e030409d85ad01aa02dc32586510c9a0b2c09e876901c2061c27386eb094647d209ec4c50b1a1dfc34388bd1e0614b409e85f909ea0efa09ec5ef24ca080205bc0d50ffa0574308858d03da17cc8d08137016e05ac35b81cf059613840b48ce701a62f1438e413b83c6047c0de84c50b1a1a1c47d89571bce241c308877f022607b424085ab04a217cc8d084f509e6124c49b893f1e06019425c813b027a1b5429682370bfd09460f1811f037a1dfc325867305961a5c27385870d8e061c10c83a10f8a07d41288352877f12e471d43b783360c563a9820a86233a6436d832314021b02149c00d00761bda10dc1af0b9e066a0b4c15d0c2216343259143234217cc8b182d7028610e20b0c49906c604ae0e5812a801b1cac09c81130dde00340b0873902d2078c08f8687002220cc0cd83b707f21bf441786450c7618e403c821b062a184c39b827f05260c4420a83d1237e130c4f884ef18110c4618887f124e61b0c363815901fe180437084732a16005a188c3bf0fea0c441eb43bf8fee1b0c36383d30dc2541c26143b78272044c377800d02c21ce40f1819b023e05a45d181870022082c0d8868703da0edc4f891bf151e3dbc21085010a5a15744aa8a6d23920fb407089e513ce3dcc7d588d713520d543ed81d31b010ede39d873d03da320c4e091c914da11f43ea83b7237e2a3c7b784210ab90ede4f98df91e4d05a609c81130dde00340b087390022047c0cd820b03c61c745da89f1190605a40d886e90c46101c13b41698d0e1cac5da89f1144e247c4f988d71f5637f420d820b03da1c2c43781bd0e661cc41df8efd076e0a1414387d50b061da4440862502d21dba1dfc41b0e560f7c417863b0c7201e410d861304fe0efc0b68769117a1f54331823925c11dbe329857319ad1ce60f1811f0df6066a384d35b105218e49ae416182c21c7410c81e3023e1a1c008800d03361bbc10582350bae1054211842118f638646ce858d0b22163c329899b1342157429a83cd199a2694767894d1172360413f81d31082061c1539291060e041a37ec6fb0e71175e10c811f28f2078a0b0c21903c6047c007c01120d9003609c811303c605840d886e9001a1c74008811f0362003c20381870b430014971400fa0da0862006c16103621ba409c81130dde082c0f180110b42047c0d8873b0e7a1cac006800f04310a0e5fe85d6801b047c34383ad0b3207b439584070db6061c2f88bc5001a08bc05980ff0dfa27cc4f8828311ad1bf641b91bf0c96105430383d70c664d82141c6870e761cf464189a51eee29b425888ef0b2e11bc2368cea845f1a5c76c400d830e1cec39e859903da1cac4cd8c8313823ddc1178a6d00120034468400f8d0e06c48bf8bf9001e2352131c27f1081003e2cc81ed045e0024006800e845f2fe44fa88370caa2a3c8df899b134a1a1c1d6822f00b211bc384422f8d0e0eb40f6899b17f2320c4d289f5106e46fc547864b0caa01643848d8109de2554302806504c63ddc0c3405985c60162007c6870b2e003c4698951045e42f470c899b0caa194c4d282830ab9168608f86870362082c78689f313e237e44e090810b2a1dbc08f8f0d13e2320c4f98df90d0e044c0f6872b080e1b6c0c38f7714da157c0e785a10be22f1437e8791098a17749ed81470d8203ac25385b51c16034a3c8c113035e222462646fdab9a339c8a281470bba06ba2f8c695093e1b022d0c07700e60bf410d8229035e102c9ed8ce70bba051a0b0c1390226082c395816107f249ac417886f0c1e3bc431a812f037a29ec32795dd13e637e40c885a1043606bc20585790bba335c0a381c101d60e8c2ab4191823e06f40f194d1043105860c8813902261cac0b0882e83231c740f186ef023e082c31a864f1de20aa430781ed0d0e1e4464281bd0e6237144f8891f12be26940c889610dfa106c2f847c9881e1e8a26dc6db043a343c26d86c88f1718ec3c547bd81fa01b23dbc4a50b62139c52b840f0df201dc2f244e1823e12f4270876f9c060862165c2cb0b911da6399873108a11bbe16086ef064e04e4089872b0652061c8de83f30732299493f81e700ea1edc417876f0ed201b23dbc329030e04e408986ef237a087c1cc83f3064e0d9c5d188a324fe1edc0cd820b03621ba4a2887528f6f0b0437796370652061a377c3270272044c39582c10652061c1f980c10f6e183c20781b10dd2098c3de86ef00d91ef6395813902260b04194818701821edc20781b10dd2098c193954508161794395813902260ca40c380c10f6e14ec2738ba08ddf04dc37742638c6618dc03c821f04c6)) (q (ReplayFast.packedGroup 6 0xa9c8fe8beb029b0be42b14091854e05342b186e1012105362ea80e4826b1dcc0e583f709bd02460728385054e1664301826b06fe007c0e583bf1605007e02781d9091a04d400b801f031a0242072c26b0d3e0a9c1bf818706520e0c0a384530a3e053419187630ee61d943a881b1039619142238167028e07b4395824903062ff438e800507ca291ca508deb13e230a44f281a305020a1c142883919523dcc296855d0dfe22bc46c88d704121f6c06180e48307072c191872b08aa0f7c40c89df18c2004441c414d88a6147c0c38383028e0ca4135872b054e0dfc0de840d0362082c0dc814d0392072c00b91fd062e111c53d898d0306277c6308f6f1b8a104c32581570b9a14cc30241838362206414783df17fa115a0a6c40d08a606e40d8818704d61cac1bf814d13e2320c00288190e3a0f7c11b414d881a114c0dc820b036206f428f8187065209ac39582a706fe3dbc0c18317002e104c2e68459029a106c38e83f726c247f4299844714f637144c6864b0d6d053610591571076078c325864f23fa053430344138e5610545fe9157107620e4654871d03c6193c3c784e30aba0f9452394a11bd647f446188f113ca46640b38f7321720d520c1c20b08be117493682d3082a2ff441d84130c96193c0c1860689cf1e1c08f440d8eb2114c13584e7082a147c0c38383028e322c0e58a7b081a06f4395820b107227d475184eb0a73368c0d744eb830e0e0c0a382a706fe013c3708091091a005a273c4530a3e1d6422381870706051c64581cb14f610340de872b06fe116422a820b10420c0c64e8482891b042c0ec4483a15a20dc246871c88a7114c3b184e688a709ac17882a706fe114c191876510d2055a229c1b104d60bc40ae81870706051c39582a706fe06f4105957d0c2a3c3c4f4898908a6192c8a18317023e120c0d786e11c6e1afc26044838af20eec2e7867b03c6066c0e091fd15961152229c4830e5606f41bf82a704d6061c1c1814705e2082c3fe81b102ba3c3c4f38ea32afa13ac181831d062e114c00b810b037e14e429e84c11b4206ba29cc7b11e7221743be847889d706f4153826b030e0e0c0a382f104161ff40d884eb0a72005c08f8559088e1ddc1dd85af035d15663d7885c8a730724760810b05a64acc0df44eb837a0a9c13581870706051c105957d03621d6c29e844709821bac0d744c1809e1b8427644838e5606f41bf82a704d6061c1c1814705e2082c3fe81b10982120c3578303148513060d8872b02ba3c3c4f489890c2a0bc432591430cd20c5c22b845d02ae07049f2867b1fba15e470e81af009e1b8413d448382ba3c3c4f38ea3037a3d1442d426b8e56120c13580ed070a139c076838503620e0c0a381bd013a082c27581af2286302c73988110ad2130408f8ce707761a5c0f194fb0e5113ae07683850706051c0ae82a70dc2013c78789e71d46027402183030f8e15bc25f84ea89cf322c20681cc84d7120c39582a706fe147c33184e7037a061c1948383028e18940d786e104d6150429c87591916111c53d81cb0e46208426ec04f013a12fc08f80431f1a13ac7f88303137615bc2ac87c309ba11344db47238396103404e809b08b210d49ad86fd831e3e3229cc6e1009e16bc39581b10372365c4ef8c610dfa1ddc29c853d22a51bf68fe81cb0dfa20ec7d884150e3a0fdc22c46fd8c96193c2858f8d031e1812312c4e7090606f4331851f0e5618948fe86fd0c96193c28584c3030a181237ec5791caa047a377c6bd0cf51896331848309ce06f40c383830a3e0dfc2238a7b0c4a06c4375c3bb023d1ade20a85cd0c0918960de8579028e1cac64581cb0c4a1c8c41c4625991610343b6872b082a106c32284590e3a0c0c41087c3091a50ea273c66309e6189430184e70cc51896241934f070a147c64591fd161e111c0008b068667103419944838e560a9c19186db0ec61dcc3b2875102ce111c24186250cc7404410546258a3e111c15386db064602743128603008613ca312c37f030e06c41c1814703961894322850d023e00448df8687110a27c4878860f000a13bc26e81530e39191620a841b08aa4d8438e462580222632241c5430e560dfc0ae80ed10d21ea41c281571a721f940f681b1082a10ac0d7856f0e3a082c30a8f0f1bd652844f3828705020a140128145028615741e6848308f917fe0a986068bdf084436345c1a3120d5215bc6550ca620d43e282b722e6170418745ab8a0a181229bc5cf0a8113ce2ed856286c710341b141b38216072498281b30cba06fa1dfc603054e013c2d786e108ee01e4276853722160efa00fd119003d13c609a89bb021e242c81084e489cf0a9c5f583be85df1994373832305dd13863738323013a010a249ca7f19b50f460e5804f0b5e1b84192847700f214dc27643bf8ba215021c8c153021d04ae0278499025611da1c7c345071e13c2064caa30dc212942d8860f25fe1fd48a2880d13161a5406488892b5212cc25f95cd0b92192c1df81dd0cfa0e4424983d1185e430c134c3851112262c8a286e125fe1a54ae685c92b5212fc55184a503ba16c430780d50ef2057497491430bca3f5418b853f04d21b2422a81f507be33ba249c8891316451437092ff0d2a57342e495a9097e12940ee880d0b62183c5518779030e051c37b815d25d2450c2f28fd5062e) (ReplayFast.packedGroup 6 0x6f40f6873f148e27944ef8985023e10c463a867f185646dc1fd81fd090a16542d383cd08325282149d1d9106e20f441c41c3863a0fd414b82d482eb147c04781bd030e0ca40198067054e0dfc10581750386192c32a865305260be42ae842123b227cc6fe8df9023e08ec1be91770da50be604781870362147c1058293037a06bc2bc81ed05f218a4313847d07d61d1c78442f98066023c0c381b10a3e082c153806706fe05d40e18293037a06bc2bc81ed0492465c3a2874708fa0fb47bb92cb13ce277c7518c61056d0a4e27381bc84cf2f1426741c3837a06bc1058579036207b40e081c30c1e188c313819b04ce11f450b89df18c2139c41b4267837a06bc1058579036207444f889f5000a3a8c38e84e70f7e46443e2800d02260c0c88285b10b6a129c07a80eb00f24d8498f41d1a3b23dbc13388368387070433d8cd7130626043c7878d1906318450b88171ede2fca0e0cf770c5217aa0bac1b9041606c40d781bd0652044412481c105f2017c1f68f77038605d40b889e513ce277c7b98dfd1d460d5414981bd18c247640d785790ca6022c481830f1b4231848ec86530a6a237445c873f041200240e88107056e0df217cc20b036206f40f6811105f219c432a86530d7a1e3c21088850e8a1d1c4e342f98372082c0d781bd038219e4149c11f0f0e0e9c41b83df13ea117c7518303207109f62f8822f01d6155a0f4d45706de20e2034cfcf01ca1fc434c806881cb1c7c90c850500f1023e1c280ed1622507c04780e521e5060e2f8822f0525050631a882e811f507c153838501da023c0a08b030bb6158c5e3814d94c603220a0d41f01cb0a9c191838500ce2c0c2ed85630dce19943d58e3703c2339c07594ba811f3214047409185de01f2047c385029a019c15384c5070a03b4588934f142200cc5518047067e15846ec8b07088e590ca24863516063c340c183ad028100ce04783851606023c1538067006602441bf8323027213ca047c067006600ec10582a700ce00cc1bf8091064604e40d78537054e019c01980e70a3e082c0d8818706fe024419181390e56023c3aa8f83039603d432281e9185220ec1ef83e513e21c749cb863701c907a6325864f0c6e4f3c302408f854e019c01980e70a3e082c04781b10122061c0f685610e56111c7d9898f17d2261463089e7132607a441b40e78646338c4378332811f019c019848101220dfc153832302720e6c04781b104161cac073803b0eaa3e0c28f81cb01ea19142dd860f0c6e205c32791408273013c37392bb05a209f2073c48100ce00cc04881af0736132404791f901ce057425b85e50b61039e0338033011e06c404883c7088e061c2b0872b0a3e068c4cd8ab3023d023e5ea85b080cf180c09c8186806702442b0872b01ce061c0de8067035e023c28f8371088e29ec1e382f9041615e4019437180ce023c04880e706e20e6c02382a086e3024407385610462023c28f809100ce039c0d781bd0ac21cac15382490d4a263c5f48cc918c2279c4db91d9041606f40c381ed0af2173c3e3819b008e06c46d28e1f1eee21ea019d4231b4600cc4dc89b7136a07f41028985134a31843528703210a254c6e242f98e561e3c8ec89f51d46368c105408f8122019c07381af0ac20dfc047854105a7173c105408f841601c40d887fd02ba06f40c3872b0af238e430a909513ca279c4f4877d130a3a8c4c48da10606023c169841508561c74a508deb027e047c0a281430556028c4cf42d390ba115432590d8811f0b4c25b877a80e3073425b8c6e80cf039c0c380910ac21cac262806702ba082c04784470ee20f1c038819b067e0a3e63781cc80e306f408f877f065207b42cc858d0c2211346f388fb0fde473c351899b131e255c24784890aa60e8479386a712860dc453a80710b79023e033836101ce024403381bd0ac21cac0c383290362057410586151c7227944c284c503da044408f867f119a46dc05c922303fa119c2f185950abe25ba033c51f098a039c0de818703da02442b0872b054e0dfc10582a100ce111c53d8efb078e0a14122858d0c9e46046e2964b13e627c44fa811f095637e44af89a51d463474155808e848b013c395806f033618d465c85b100f2120418e82d11f6609cc4c7822b1862336408f406f898a07b42c8858f023e132c5448cc9134a46dc353908503fa09140374285865225846f388d5239e26dc4f8898f13521f046e28bb50d4e3834381908522e608de0fe895280cf0a9c048856101ce147c15081bd030e0dfc5de806717d61504142863b046d0a16105832904d716343278ea7023d08de5f581cb009e03940ec84f127c616fc30341a39992320c5ce40e781220e140768bc7222e02441c280ed269e039c22390f5207e2c0c262838501da2c4450880910ac21cac0c183ad0282455c6e2836f0c9e2c1c66c85d1133615046648635234636120a0c9f313e227d44c2895f134a3a8c6c286a70ba2421460d87c10f7e419c23282b315360b640e98573126e050432f418394224a1c57d841b215a508c88389f313e227d42b98577130a235c4af89a51d4636142e8846f18361f046108a9b050e0502073d117054e0e145de8beb21de1502072c153218e064c0738507021d02460728603054e02442a081830346158c25680c8834742fc07241838122150407283850c06))) (q (q (ReplayFast.packedGroup 6 0x34008898d0b421c741ec83d501fe1fcc3d58f310a82192c421401b8e4a341438e90eb0a0e00143908ce713e21fc400d85c8803f1b9c2d784ad00f2072c00f4015811e061c19481ed0066019c153837f037a0054027814b0362076437b815d046215042c6861b0416047c05c81130dc20ac4165956324461c74006869321521c84066871e8597047c33e868703c642a4390871f019a0bd413c827b062e1342158c1c9091908c600a82a7029a023c0ec86f702ba052c0d8820b0c2a019c1538015009e13140de8187065207b41bf85610e7e38e44f289e7130a37e47518d29023e0c5c466867f236e31d40fa81fd2446119c13985950456124a0ecc08f029620cc150808f03b229ec0068447029606c40de82a7002a03242a082b104623d72158c4c5030e0ca40f6811f0562082a0bec18f02f90ac634392a90c46195432989e5110a488c43b8df908420ac465d420d89ba007a0ecc08f029606c415380150066076410686e10d2633942a082318c46082a106c08f029620cc15041d9811e052c41982a103b2052c00a808f0066019c15386e10d2633942a086930dc233942d7869f036206f4419804f098a061c0f6837f023e1e1c6da871d041a20e420a820b0372193c11881cb08ee01e4443828f8a0a56aa118c45907ee05f2106c32913e627c46fc8c83142e4724127881b08a212541a68f031276073c76587e90faa08e436a41d98dea023c0a581b1037a20cc00a84c5030e0ca40f682a70542047c34f8a630f0e150441b89f313e237e46418005142e47241278451092a23bc781893b0416188c1d3834d0696073c3f4858f0faa08e445686d5051a022425c41cf92da235c65a85ac838716348408da682eb1634753414b8066052c637882f0386019c1538015009e0dfc0ba8ef1063a0704153803302ea3bc40e18561011e184c0fa8231011e019c019820b02ea136428f86350c9e070c2b081bd008e00346d8918282eb052c047828f0a3e15040e18561029631bc04782a700ce00cc00a820b009e06f40c3832903da0dfc0e7863b00f20c740be811f03821e1c33f8613041a05d432586550ca60b2c3f98829088a493c38e8bb513e637e446b887719b105d6153814b0c7601e4019837f00ce0054027831d0386070430981f50ac2023c08f867f037a1e1c0d98175106e27cc4c2859c82eb0a9c31d80790066184c106883318de023c0ba82a503b209ac9e2801685b309ac9e2813e84d71fd434c80ff07b5076631d8079013a109c09f87f526ed073e135820a8387052c63782a700ce00cc00a837f0b5e01e40e586fd105d05d604781870652111c1e3900d1b89052e0ba814b00ce0a9c00a803306fe01d419f817d089e20ba0e0c2f526a505f602790b103b105d60a588630a3e023c1538033002a082c0de8187065218f431c853b0a821634327811f02ea3a9c08986e11d65052e0a5863d0a8218e42c6853b00ea023c0de817502fa0d84047871d054e00cc00a820b0a3e193c80782a50cfa3c420bec3f91f0105d6047811f0c7a150431c858d0c1e14541058187065200cc223800d0efe1a1c46b8de712ea269c7de802526861bec28f402589ea0034381858d03da1c741438281064200941618651023619d41f1817c829700cc413413f852e503c5fe860117ad005609f851f002a023c0d781bd0416052c38e83f902ea14da0cbc50b17f905d604781af023e00cc129882f088e003436b86348297023c0d78579023e1e1c729800d04a614da09fc08f002a00cc26c83150a8100560ba808f036206f4019813f0856052c2b0873f032e05740d881af037a082c30a90950ffa1df47ee885d0c96450c00a87f505a9065e04781b1037a052c2b0873f02ea04fc215815d035e061c0f682a70492111c1e3916f034626dc10585790c2a38e45cf90951b421ff46b489df03fa1df43c287830616122c49a885d11fa240443d864b0a5a214c0e081970be9052e0ba813f011e06c40d781bd0066019c153811f0296111c0aac3bb0415052e34982d5038610ac3fe91430d5e217485481c9021620b40a5807905b2073c28185ef02a9073e34981ce85b314bc24e8a9f02a90b5614e87af0e41073e39383d31ce104fe04782d5022606c40c3871d000a266c1f2817502ba06bc0de81ed00660a9c124811f039e00343a287470e5e1a4c09f82d90efa1c8413f956b124627ac62c820a85b31c74002899b07ca057419481ed1e4e0b6446e820905f255aca2c95fb05c60dbc20c88f1190e157217cc71d07ca057449089231ee627ac1aa8e6b1232035430785b503350b9679382ab0d12160a16cc3e511e61254afd918b1ee90aae79386cf0d9a08ec496413f828604fc0a2847d092a267c79385830d1212d436641cf811e06f40d7811f0362061c38e8005136e0f940ba815d065207b40338111148e0ff44f281cf1bd6528415582e505b23c2a155c14502863dcc1f2855d0a6a22c4199868b03a619ac2e041cf811e061c38e81b1148e277c48e89e5037a00144db81af023e0ff416a811313360f940ba815d065207b40198067054e09241b7841708320e8429685350d2623f4155956b028a0be43be871f10220ccc0e7868b0cd6227c0cd81f508161ff4b30433390a646542c142f99e4e24b436942ab84fe1c843be8f0b05560c2a16ac08f0362061c38e8005136e266c0ba815d035e) (ReplayFast.packedGroup 6 0x405464b43ffa6d60ffc19c840d19c655140c2806c888b2efc2be443b967e1f641654435800e15b2016d63913a900a6016802900564a4c508441fa4ce18ec31c91f51f01104e584862f160510361ff882888034d6c384863b19150ff632b854d0be505460a8860681430a7c05043db8bfe322a18bcdc522ae1e042a481a9062d0cbe4ee80fd23b90ac634989711de21a4c3ac882f07be4d7425385b901aa0ac2196c32d065d0f4e042878502350efe1958853113223cc84e8494874f42a474d84bd01410e6e0fe87d6871b1d046cd4385907620dc20a877d07190e0e0bb834e86e31414087803380660564a0343559a4a4a5c6f0418d8b62125c250818d1a4a0d521b7cd6d25421c9a1b3ce310c090d5e2d88823094e1ae49af4355a6ba2f1411391eb105d0d362da818d9a4a0d340c684011c921a3a1a6d3e7218e01cc347434ba78a143a18bc05918350c563f9808086272d8c5b08fe916c90c2e327960485f3051c2ee820a85eb3e74464836a85c737e4a68811e85c335f473942cb8c9e332a158c6c703ea0d5a140c6510ab909f65988b2f030246da04dc09b1585089e3ba822684eb3b340f6820b0226078c006811f0efe1a12118c801139e27546648bf90d4a593a113c0791de216d40c6882e83d3442c25291450dc22a8c0a68a6311121de42c3860f001a4bfc0d887730d2a444c17e95cd00f217242c28bad0c96099492587e10efa211c72286f683b342f41e641c98336163437a800d03da235446b929b135225d420f87030236187419041bf8e361c72056c20b015a193c0e440ad8416047c37a80ad037e066c00681ed106e27c44af89a51dd609fc0e4844d0b1a184419383210bea1c7409b83f907b507260de811f0dea00340ae86f7039227c44d28fbd09de27cc6fc89850c7206fc34386050c9607640c38409105e1db408991b70d4e3364b25839b049600d410c41d98c7206f408f86f5001a057437b81c913e226947de84ef021e04dc302864b015a3bac4f98df9130a06fc0cd86870a2a076438e940d0eda044c8db8dcb0d4e3364b25839b043207d41158303009e0e8c13941d9923e07b4140828720321f5428e8efc839305740de86f70c72371432586050a665034856871c837f1bd4006811f0c7a32140de877f039205740df86f7136e26d44d28c611f7a3714277843c8393047c1058c85037a18f437a800d03921bdc36b8cb9035d072631e945f09b106fe0de820b197214e20d1c409029627cc65b80151001052e63c8635029631bc41d88390c96181428280b08297052c41d4183821e30441ec414b98f2192c31a86071e0e49349f340eb8a161812069c3f306720dac1b3839714b64faa066c00d03c61bdc08f80111a261a1ca2b8ab3005e1c04775865505c211ac40940c58e0e1c0c3cb84f6815709cc13a86e700a5024e92e936d0125023e3fa869b0d322f9203ec21d20d2232a03ac36701564972034c3650fea497436387190932541a033c61b234d00de03f8bb68067054c09e8fcf01fd005600a803b011e0dfc15380670066005403e80cd023e01ec0d886f50a3e06bc191818703da082c06280750db6158433f80370296017c03480d901a63dbc2ae847d1b4a1d2c1028daa81a700cc09e808f002a01ec0d8807d035e061c03389f1000a1c7427f8bc519ce03fc06980eb0a6d04f628386990e3d039666e8f27096612d42af80b30a0e2e9436e40d988421e7411d870c80d33ddc4ef8c61241a3ddc4ef8c611ede0ca433f89e511ae37e47b989850c520fb40b380370aba14d427180e50c9601a43418355185a03642cb406991e21bd48cc80690e3a106c6e440e58cfe07b47d8883b0e3a0dbc27f80e519b61a6425a84c901663cec2c1405f8cfe00dc0d8832903da185432790eb027a017c1f68f75074e27944ef879d11ae31842ca85931ede0f342ae831303fa227c478828c827b193c33f814b006e04f44f289f320523dbc8948a4c827b19fc0a58985027a1d2c10286a6827b0ca433f88d721d612bc24a813d11ee214c3ce828d03fa08e4454414b9c3e2ea4931413d8c9e263441b813d13e501d619180750fc104f66fc867f0e92235c793871282171b6c13e40c580f6082c0d8877d280e1e942d081c902161c745fe845507be03140df81590c2a193c1d340c5841606c4325865d0c2a0e9a03ac07b03620c8c0c390d5027a01d403b8581018a1c742d0877d029503161918bfd0296501c3e780c482971c947e682f50d26089c13a413da1aa50ac3e7872505ea09d433b89d2819b147c047807d030e0044066871d0b42005404781b110de1c7415383230066019c1bf814b08be115c0e4813c8297023c1058015036221bc223811f0a3e004400681ed00660f7c385841b0d0e193c40589f1123e26943878efd0286046a09ec86f0876526c21a88311fe64e92066c08f002a0a9c191837f019a276c0d840cd8a3e023c008811f002a0034223818700660a9c06681130db6082c0668113075a1a1c19481ed131a060c4f989f111ae320c4d2911b1eee0bec40b8d970e0612c4257814b21d223dc09e87368307263441c8d1306de192c0a584a9102d052e30786230306066a066c6870346266c4f881e880fb0a9c00a8323011e061c019806706fe1b9c177866500fa082c0218e370fc20bd411f951110d221bc27085850a3e06c400f93370036)) (q (ReplayFast.packedGroup 6 0x31c06041a38812162c268833908820f5c07e815318e2322c3c5940c83071e2c0d38c1d043e06243a1925c830327545fc94fe827f1a4c09f850b0c8d031e00e87c9003a031c31a87a2818f06040638fff0162104c5578aeb15162d843f48c9683030074349875904a6442c2529145067e06ec31a863f036e4a5c1a541598952497420493dd043a03a43309282829720841ed410d86c6453a074c6930eb242bc12940c78182007455180de816f07d467e402994b603a4111869900ee1c9c3208506804f102407c863527cd007605b802916ca007401e8844803b00a45b293d30052009c00e80151642106c5b280b70346031a013c027005304345af80b7005200f4713410d816e00a401e826f021a02dc014803d0812007423d81f5029605644f989850bb614ac0c08dba82b33aec327814082972d8c84884ab19e236ea086c0b7005200f4129826e8053007405b8111002a4a1c40089cf139a31845e1810d00523aec32781410ba205620a0c6350e2d00a6014801d086a007400a8801016e044494389cf139a31845e1810d005205041248801139e27345e18c61123e48dc8ec8e750aba14d445f88e303ee15b20a0c9cd18c231e42e88db8821b2c6473a841b05322ed2014c047016d007605b801d005200f4b1b8e78805300740148b6507f202dc00a93d3018f2c2c5c18b6516e204341c080c70e560502086cb8316ca2dc41d1810d0c6a20bc0a5853d0bb61dd459a831d05a2013c139822b01621bca0a5c6350b6104365b88b65018f193c1948681146a04444008ccb139e27343cb908312c231845e185951ede114c0fe8e34805302dc244801d004f02dc5b2804727a5007605b8183003a009c5b780b7002a00a4576834d1ff900a65af90990052018c1d18b6f07f218d441785db165e013c65c85b10eea125c18e82d1178a09cc232822b018e27ca014c2cb16bd009e00e80b70222052c0c18ffd139e332408680270ba2122a013c0151ffa273c6648ccd0052273463089a5075a16640e881d30c6a11ac5849237004d074e00a8413206a009a0a5c0b70296060e01e817fac6e09ba0a5c01d002a0eb440089cf199226944ea8ea3139a31840bf81d300c60fe431a814b105e11ac20a85db1df6060c59985b1012e125c5e2904483a720044e78cc9134a275475189cd18c22abc0bfcb63144642445818e0d183636ec0e98316803b02dc244801d016e2d7c023918e80c717440d6401d816e13c40bf80b710022734630806304ba0fe499287eb237a2ef452d8841061a4fac20a8bfd003a31e413593c484bb02dc0bf8063075a044415a84dd1002273463092370ba220044e78ccd199200a412e42b59002273c6668cc900520eb408890350ba2011c12ecae7004e2bfa031c801139a31844e78ccd075a044440a8a2515d6122458183290406009c3c6854b23c61d0442640279002273463091d9178627544758ea3139e332440a83291e66080c430852d1e4605dc49283f1056a2504031825d0f8e42ec269802682ff02dc0bf84f1802a122601e811904dd05fe05b817f0ba206b408c804687571cdc075417f816e05fc01e8119141e2cb20bfc0b7100227345e18c6116063ccc1948a2513aa2fe44e78047035a17545b0867f19be2584513802f08da1b8a05bc17f016e0eac5798b210662106c8cd43ab818202dc7f28801139a31840bf83ab0296106c9b343ab98c212220bfd3cd02fe14421a6c9d517f253445b6417f82fe0d3405b8fe51002273c4ea89cd134a2fe463084e7075513ae2c6861113f9139e8ab8781082a098c60d43ab81623b342cd41d19002273463089cf134a2bac5788dc5210a496c91b864f0bb630820bfc34d075a02dc7f288151ffa273c666817f146a2dc45c18af316160e041d58203150105fe06080b71ffa273c664834d139a31844d28ccd1fca1444086814b082a0fe4014817f0c6a20bc235872b1df6060c5788b09217634949aa417f884610843278413206a0b2c6e281d1065214b493a8af110c205fc2e344df87f233dc26f434d869a0302270c3f90672107c1c2863b0c7201e414b937727d61104a1f44df86722edc9bb80fd05350d361a684dd8c6a0e121a6c119016e3ff44e68c611fca0d3412941f788e202348298331083607da244cb1908e22d8205bc0b7018105662448b4681d703ac3038159002d134620483391a161ef469b40cf8fe655fc06796170b950b661c283f90c7618e45de8079052e0c7498f82d8870b0fe441793e70722141c2858715178a2ff492740b78a22037c2648015016e20044e68c6109a218d41c2871689a312d419f822705520eb400a80b110022abc4e789d516ca2d8c8488b61134a3a8c5fc8ded062d02de06f84c9002a20044e68c6109a218d41c280b689a300541a684cfa616193c58c8305176902de2da930b1a4a02da264c33f062a36f225acebb0c9e12aa1c2c18d0b690d3681383f9069a3bc431f882109fa0e145e2864f26ee2d845b2841518c912ae8448b1881070e64041448b89162d02244ccb3091112a62048a0289272c2c5bd848d86524002245cb4515fe06b49fd4489968a36e48ab446b9b8a4214325879288cb37148ab864b082a1814822954a88bf2cfc5b0858d174d1166aba870288a716f445b855d020e1862227c239051a22b2226d081143e2582140c64d0501111e5a18ae728aa) (q (ReplayFast.packedGroup 6 0x16542c984b91c32250c11c85bc808f006410581bd035e1b5c31a8113041606f40d783670c963a5a020c14b003203a410c86f70416061c0de81ed002a0ca4020819b04da04fc32785cf0b1a184408f8787046a20dc63d8e0113e627c434484231bfa37e44af92910da646842a983fd017a1b7a020c019002a052c07482190dee082c0de80410c9e011c38e841b1f6227cc08f8dfd1bf21aea023c0190416052c02381470eb20fe4a068ef10c7e0a5c1aa85dd228a06ba0a5c019030e03a410c811304061bdc0de80150652052c0cd811f046a19fc7b48cd8829700640898219030e06f408f8787080903a600c80e90336082c0c3801502961d6434985cf035e1b84360822f0ba612640a38ce70255052e00c81bd0dee047c3c38329041607b4089867f02460b6438e841b08e238044f989f5047226147b988d71d4653345cb87d50bd9048e327817481d31bd400c86f70416061c0de81ed048203a40238113002a0ca408f82530f0e19fc041863510423bc432782a9106e3a9c4f989f113ea164c6fc891f1c6a3a8c79381f520ce184c1df82970e39020e19f8c6f0032044c0de85b10b6a20bc240818d0e5646dc38e898f18c211c200cc123003200742fd92cf10c605740a586410316020c060414b803a0064093cc3b259e3bc4166840910c61ff417091430cd210b4adc4123803200742fd92cf02ba0e5c091864100320074967886318760e5c2e6842d085e005c2158409247e10440c787f527ba539c77d8ab721522152091cc3b259e08cc35a401d8032007416d93d50032218c14a8123003a0c9416d815d024e052c5758b61167e2d8c2c6923c824f218c943842b0d41048e00c801d064a0b6c060826f07460f440be8f8c803b0064076801d071e06dc0918b7115e62d945c185d1168e1ff41948b7b146a218c0ae84d906f61cac5908ec31baa372c1f183e1082a105c20c83af131e215c21c8c150efa1c12091c01902c2136439581b71d9a03b400e838f10c61ff467d84b705c231bc3ba914310560b34163842d0602173422d877d03b6048c09385cb0b6e12cc2408230803b00745b293d3003a2d9400c85db03022cd20dbc3610031007600e8161802a0064076815d036e20044e789d513b233244af89a51d462fe468083610ba2176ca0883291682122c58a8b430dda420c92d8e0d0f2a05820dbc015003203b40ae8b5f144a2cfc5b083290b1a19fc2ea89611bce235c1b0899b131e241c4d3909116c62f4c21891b7299a27fc1898d8f1c763c9c8e3894311e211f45cb8288803b006400e81b70303520426c8efb10c61ff40c041b780320574a408ecd06f64a1c00a8801139e25842c98cc91a02275475189a512be276426c872b0b3203b429585db0a2e2cbc598827d1a3a38340b0c75f02c1007600c948106f64a1c76684d91df600544318b5f16c62d8458c8bd30ffa00740c0cc63067e4ba41708c070ee90076512872b049203b40ae8b2d1002273c4ea89d9199225847518bf90ebe1a947068853086238ec48084c722a1006600e80192865031e1cc8f008033031c00c801d081e0e92063c01d2866007400c80c70301069e23d941b03ca49ba063c01d16ee031c57c8389100227345e189d517f2273c5c7801914822e0472c867f29a208d464b8b890f12094c08c84c5007a2c9c56f83311ff202bc84084b90832040c36f41818c6a0e92063c01d286600745b5948927820062010c0e90191006600e80c7171200545c7943300322be4221880080330074063801916d6032483e4019803a2e3c58880150546273c4ea8ea3018e2f74010943302222ddc5c48cc90e5a36ec0fe84811c1a1a044d2895f199a0ca45b58a41102a16642ed85b70b62006406a8635164e0d4484183e317020f4c0b0c5650ec1031e010801d008e50ca010c01d15be23d400ec01d018e0084728812f807a09ba086c39924fe1db431c940c80c73944204914f0d261d64501821d1746497485b8a2b2a0e12745d295ab0c824d5c2b58ec509850086010812f27a90086031812f004204340a5c5d1088d018e010810d030100860868015025e0084063801d02c216bc3c5806319663aec32586070c0a26ec810851308ee1302031c14b025e018a0a5c10d002a0084063801d16c605842d7878b1002273463084ab281a10046e2864b02950586097826e821b0074010813f025e031c0868434827f1d641c2878b0c7204fa086c69304de16bc370810c825f008431a801d0082031c38b863506ad010631a80e9229e31bc2538505008100860978b6500424f4a097c021002a04bc2e88f55059504be00a8021025e2c0c57583290292200481a89d5139a2fe46308bc31cea14d44a2826f098a2d848b28305049904be097801506160054097802116c62c0c194845e825f00743498759018e04bc2d786e1009e08bc36081610932339a097c26f00430084585812f071e00745b281a71b1104be0108b65003a03a406488448043008400a812f061606060c08ffc825f011c0634021803a03a400a8021196612d2010c0150042007407480c905961e04295402187f2005400e80e90192031c0888a2516c6288c5818b2d0652200481a8ccb00420d5c2db89cf13aa273432c812f093e420c5fc8bc30166114c5b0868b055504363c5810c818f031c9e641a781d2394458595eb09ba0ac43be82ca818f) (ReplayFast.packedGroup 6 0xca013c67f005e0096799895a8043379c4c7890726fa1aaa00ec03b1699006600e8029024e0094642801904161bdc010864f004e18d42da4021803a00a40938025190a006408c8e5100420492012c01d0052394400e8029024e102402080250c6a00640de8cf5105e00340f18113078e1bdc0a08781067204bc23281f513e2342c4d2844104c61c0a020c04703c60f1c089800d0416008410c86f70c9e01040de8dc52c9627cc6d88df904960e82020c01d00420864020871d019a082a023c029190a0062014c01d08120084048802900da01ec8a78047027e060a023c01d081200a4036914f0c1e011c048807b037a1bdc0cd820b004208640f6858d0c9e173c037871d201e3ec408f868913e627c411a87871bfa37e44af92e10da617d405e819f07fa1b7c126406f81220074014804700da01ec204914f0d261d6419c8189042e087c0608399233a079c298853b1a3101b6048801d0052011c37b80210432078c036871d00de00940de80e92159011e2048e85008d01be04886f7012201b4160871d00de082a036c09103c600a40cd820b003a162c03880ad037a1bdc036813701a604340d140d38c22193c8d092711b8901b619c8409193e01b42208d0a805302440108219003a102408980e700f606f40e686f700520b0438e80d3023e1e1c80340d3881201ec0e686f7004206f410c87e9023e1e1c87c84708053039c00e80210672034c20f838509c220843c5863b073246f410980291a6d034e00e809101ce082c01080d301821fac99291bd177a19049e4802881a7102403d81cd0dee193c0cd86110672034c69b81370732468426f895f082a5362073c01d01ce00ec02340e781220f1c0f1800d0226066c1058021043207b400e86f701ce06f453d8123028a0b0438e841b284642b488385730aee27cc4f88db11f56289c0fd8402828b102419c812f03ea46f41b2836b01fa327c2208f17065e1032097cdb10d4e376c27341238122039c0de819b0416008410c801d081218442c6864f037e3714b259181067227c4184848f134a4adc12840e78122066c1058021043207b400e8025008218442c6864f05821c740df88d711aa1e643cb897507de458c19085f30bea13d40a28143079a213c11681de81230074031c12f018101060b1886f07fd00760108015003a08640c380630082218c16d8c85015a090408981bd039a1c741018e8d07be30fa020c01d0082024400e86f700c6082c010821903c6039c0de8a7b01d23714241864f0c6903a617189f281cf008410c8071004a1c74066c64f1772047a048c01d008200740c380210432044c10186f700c6082c00681e3078e32140de8a7b1d1a056c6d8898f186230540664063803a061c19480210432066c031815d10c600ec14a858d037a047c91e81e280c70074020801d0dee018c10581870652008410c801503c6039c0de809104d9039e031801d030e0ca41058071004a01bc38e4063803a066c0c3832900420864089806302ba218c01d82950b1a06f48be81e280c70074031804180f60102056c3f900760732037c64f00dd024608f923d0336163c2c88329004208640f18071037a0524006811f0322175c11a84cb0b9e266c4d08423079a14d4666888d03f2224c1838df280e321bc3b18f4080c7007437b81130336061c010821903c63f6c08f401d803a321400e886f00e21d8c7a08021097600ec0314071803a321400e80710049020e3298797199501c6038801d00761eec00a8021102a020c37a85d1143a2bfc5a08ae714ba2d0c19480071002300c6db823510fa21844ea8f230a4e23ac54981771189020e6e385d1087501c65b08b3f0b1a2c0c1948b5f00422bac101801d0076289400a88150cfe379c3e68063131e241c1d686a9091e2132037c1e3023e004434381c880c750cc2f4856c804b21bc012405d8cfe017454a86a4808f006420481cc80430084642802110de0304073809104de0304010886f01ce02441db40258e161dac671878b1a89008600c81bd004210240e686f7041600940248ba3035e047c38e85790f0e394c006806302b1009601080190812073437b8025001a078c53d804709920064089820b037a06bc0378da3087a26dc27789a5210901be08981bd1d2e06ba023c019004a0f1c0108409039a1bdc53d800d0226082c0de819b254a011c0d74025804200942648252804b0064010820b03360094023c0350181009600c8752804300640c381bd041600840ae8863052a047c00681e306521a1c3bf804705b60c940cd81cd0c1e163463783f911ae379c28a8975134e00947de4047803206f4010811f10c60a540f1877f02ba1a1c0c38329001a082c089804703361634308845911ae379c35191cf04fe25d44d384b30902123c7de802509de098492840478042006403884d88043011c00c86f7008229ec0f1800d0416061c0de83290042066c2e781af0dc203041d180ad0b5e01e40e58513031e0832010c019008e1bdc0208a7b03c6003410581bd004206bc08f86d71b4618d44da8c610905011e00c81bd02261bdc0208a7b03c6082c023819b253e06bc1e3800d030e0ca408f812300de0a12023c5990032044c02083c70dee078c53d800d030e06f408f8285008e131419f8c6f01d218d41138083105e01cc1d1824481d300340f1811f0996082c0f682750c9e))))) (q (q (q (ReplayFast.packedGroup 6 0x20044e7832b210219fc4b08cc9299a247c24a83bf127607f47c286a880bb00645c68d0117f23a8c33f946521fe3474601805d0d9d021e66494cd0cfe057437a8329086225842ca80870aee1d04062cc03014635d43e34087865219fc24a84af10a623dc0fe844e804f011440089cf1992340401280ed02ba006c2cc8027010e039c5b240878dea03b40ae8801139e320c7ba867f1992038400289cd178627545fc8145092a12bc47b80e90fda214c0fe82391e4e0dd445682eb0519011601d8024804f320c1b98f0f121a2d8a012c019004e0f3c9da8bc71002273c4e68c83134a31845e1802516fe2dec0a280051b4a3ddc7328e39246e373c307846b16f20eac16b8f33211d009600c8027079e20044e68c6113aa2fe4725867f005e3a8c4e78bc7276a0094a868b8d1996374432a852d0a0223f44a38329192e25848ac8eca804b00641e78801139a31844ea8bf9139e33246808bc3190600949da40278036011406280f1004e2dac40089cf199234044e68bc30652021c072cf71047610fa043c0190cfe20044e789611992320c0708f77028a01944aa84af136624c447b84951276114400289d517f226942cc80871c9a2e247dc86a71e1e119c24881fd0d1a2722043c67f1002273c4b08b27139a2f0c4ea8bf90f761bd4043841517fa0dd46c18543047202fc3d08f530b05021e043842506ea360c11c80bf10a6160c014812708c2099a043c6f5128a19fc3dd8195010e501c3d08fed0d9a3c9c23684b910a6157c07280b31f06141c31b8390828b1d240a0c6271c81009e40089cf1992340401341398b26185427c85f6824f18cc3aa8370804f20044ea8bf9139a31844e7867f1992320c0708bc3065200cc01340f1808a031433f8801139e332464180e11a02275c4c489cd178631844ea8bf912be1eec00d859916222c0c519802f1c96049c3f680f10c5235bc40d816d02e604bc73a855d09c604e446d893921d2092410386a908ce3e1209fc5070c96130a09cc7ed15c21acc11a837908da02fc2cb412f8c52193c2c985f70cf613e42ed8444824f2c0c58880c51002273c6648d01139a320c33f804512c20c9c07891470c522bec53e881b07be27f4091c02907ae3a845fe8737021b142c26140f1962219fc40089cf1992320c07089cd18c227545fc8b031ede2eba062c0451702348c086801b0b322c1c5b087bb100227346308bc30a9e320c6d28a2d1c3e3ddc258895f000a11f44d78451117a03c48748801139a31844a588ef134a33243f4828902460cec39a911d1e5e031447c88a08247320c6d28a2d1c3e3ddc258895f000a11f44d78451117a03c487488e1092a22cc091823d100227345e188b70fda0de405f85df020d03c640089cd18c2193c16592c30b2a1854894879f0aa21f8c07841238fda0494430410d960e2d8451687bb1002273c4e68c83000a31845e18e1f1eee369458e847d08a226bc086832912c219f47668681112e00a419d81190ca6153c8474119999656743be80b30a0e1ca4261829d0e6d0436630864f2586185419d88748177176c026404580321eec00d8599161e2dfc5b48b950cfe20044e789d5139a332466689a517f231845e1802f1c9604343f6934102320eb40228e7509c6140404590e912aa23dc14481230dea00a409391b708ce165c05d80bf2166360c1ef8415218e0f64059829d0a0e1cdc261412790022734630867f13aa2fe40178e4b17861fb473a8501135a138c49488b5139e332466693410e9e01841f88351024b177c4e1412380322e545c38caf0ab611b46c04045803220044e789d517f227346308e4b0cfe00bc5b48f0d1ede011208cc01916fe20044e78cc9199a04343f6934113aa2fe44e68c611c9619fc0178bc3123e2da45928f6d09c6022c46188f72b26023482991bf18f208e414540458b260112086c01916fe200424689ce81d3124c39f8ee481cf19fc40089cf19063694664873f1cca3b9465288190a4a07f40bd87130d2103863a5881905721a9a069c801139a31844ea8bf9139e03341f4831e819b320c4d1867f005e256c20d9212808b00646668cc90cfe28f42808535135a0cb44b0934110a607f40228c2a817b0ca41c18cfc815b069421240918e8a187c72040838a0e1ca2010c01916ea20044e78c8310320fac4e68c61134a390431486271452020c10783370a3607c200ecbb50e060abc452401b8032006c0108113054206f400c81b10336057408f867f0e7e061c00c801d036101ee1f5820523a5008600c801b00422cfc5a08b4b168e1bc40ae8615002a3992010c02128e501c62c6844c80df40e41264021803601b400a801900420574621406d803217f2010c61b1cca4ff200dc015003500761948066803700740cd820b0ea600ec00c801d030e066c06083290362082c31181130f761bdc08f867f00de0864373832305de01b402786650746010c71b81c1047e54440fa93370036003453e802113ca167c7b9835280df19fc11282030b49007600a806f15fe2d0400e801916962cfc50e8b431002273c4ea89cd19062fe46308bc3004b36947bb8a8f004901bea3990ef0ba22d8401d80190cfe17445128b69286620044e789d5139a320c5fc8c61178636948e4802f1e32256a036c323074604e2023c62b129101061f6862d01c242d2019c3ed221e38f2014c1531f06) (ReplayFast.packedGroup 6 0x23ac5fc8c6117861084211843706f222742718255040222ec0fa810703e6102c0594189803632cc32787510d2631e441b814fab3a10543be921900fe08842058fd3178a0fdc1eb410b894a1b648a2814f25fe4ca452b806b1f4e1fd425f82830d5903d658e8ae3100227545fc8de3163e1a4c3a88e990a2d034607a80bc8137026c58184d5003612b42b3409b8136006c36d80bd01a2129407ac5db010d03460a785df01cd026e04d801b0312129c24f80df074603d436d8773045208bc06840f581ea072c2da810b031b183c50241898036026c36d80df029f077452b965e80b70c8c36d86930ea226ac0c4822f0be2129c5608bc526c208a40a7805b07ae014c220827a8137006c0c6898b095a1b6c97f910b0ef2451444486950ee6467cad482fd0b92026c03c8bfd0c661eb4321418d831a292caca4191a23611420c6c329095a06341f28ce8831b451488580d50c1e42d20c4c6930ea20c4203dd2190ecd00e639f8e3913ca261435389df126a279c75186151ad2368c6d082df0071006e0108113030e06240de80250036047c078873f0416057471c89e500f6277c49a89e713523a8c4c281ed0b32347465291b703fa06340f183bb0fad0636105815d01e2185439f8e3913ca26144f38ea313be24d433f8d1d194a46dc6e58df918ea1bd401c81af090207f403d89e9131237f40f687fd18c60bc40c683ed068e2a54911877d0b2a164c429885d079a1254325819921b500e62bc838d090a00e20c6c0f106523a0a0c4c03b004b008401281248307220c7db852c8007000c07840258042044c00d8025023d006600c85e483030064305417d8032373a0bac0190afd05c600c843282d700641e74163803241720b0c0190a8d056e00c888a82b30064658415780324d320a5c01902ad04fe00c93b4824f0064a2e412580320a8208ec0192895046600c9592822b0064535410d80322e1a07dc019037103c600c81b081d3006458740e780322b7206ec0191695035e00c8b8c818b00645bf40bd80322da2051c0191729021e00c8b3880df0064324406180322bda02fc0191649009600c86f70416061c0d881ed0cfe009400681e3002245bc2d0805f13ca279c4ef89851bf226a4630911d0d4e30647758e4b046e20da02fc98d22de19fc70f8d6f1eee183c257847d11ee017c32586530caa18142ae84ef21e2306417393f9134d017e6898e1913e2477c529402580321bdc33f87bb0416061c0d885990dea0094013864f00c24e5c787898d130627c44f2879b0f3a20ec4c2807b0d4e1a940fe808700be01ba043c01903623c3c4ef893503da146424392f1023a16540d083cc80df07b423e806e80c3006410586f70dea19fc3dd81b103da1d2403089e513be27a46fc8c61131200bc725808700bf3dbc296896f00be006432781b10c2a112433d81c50bc5021e630804500df3dbc2ae4061803206c43a4874b041618541d686f50dee1eec0f68f771036011402f84b111861254327867f00c2260c4cd89f1005e392c41d857127221572030c93b0cfe3324030908112c2124479d885280c3257c6668cc901f60d241a38a9b2525009e013802917fa14340864025803219fc0c381b103da1c74195800507ca266c4f8802f1c963db429a808b0aba22cc47b802500c220641cf8e9f13ca277c8cc88d7123a55ac0b589c280c30f94195874b008a3ddc31489df216a0b3c48e816b1a5d009600c81b1030e1c741f281ed004a011440c839f1d3e279406b8205130a028a022c74b17dd00961f2832b0c52037485a4021803200945ba802102ba2c1440089cf1906001458d8b5f008a185439583731c7a10ac1ef85db165e017667b8c6300ba4ccc1d3405d97ea259c6824021804a2c140108b6d16e22ddca818b5f003231945ba8801139a318441b81a9139e320c50b89d517f23a8c5148a8f1eee0b740f8849522e60b9c4a2806e808b00645ba8f0f16bd008601d8020804f049c014936117ae0f5c14b8bc500f2141c31b810e804300945af8019004a2dd45bb87bb16da2c145148801139e27344eb8c8318c226247bb8a8f00420b2c32786151e1e40a4786879d0e9a148c33d85df0339008600c802516ee2dd45b68801139a31845478b05139e001458d8bc300361eec5148021024e00a49b090c721a6009c9068e750cfa1a24345855d0b7a02cc09f8118804300645ba8b7718022dbc1b98ccb0caa0082013c019004a2dd440089cf19062db4582801b0b32434c01383eb10320aec791402780322dd440089cf12c227346308a8f241a2f0c73a84e321d214b4463855d11b622c46418f7713ae26244ea8bf911d633340f8889d0c4e205c29180270412049467e402784be08d412d867b06f204540e34025803200940ae802716fe2d8430a8e6500762dea013c019008a009c5b4802501da006c00c859902ba021c40089cf19922e34680806100b9021e00c8801139e33245c694cd1a02275475189a512be19fca32944b170e34746df85db073501860ae861700c220044e78cc9299a275c4c489d517f2257c666867f0dea0ca421880bd12c242040fe859510a616f44a78281010e42cc0b68173023a427c33d40878c2e01840b8816b0cf6456c08e405d803220044e78cc9171a533468089d517f23a8c33f815d0b32017437a8087065625842ca80e70aee1d0468e80c481cf)) (q (ReplayFast.packedGroup 6 0x12bc03283791262251c0d283c1084a1b4c0448f4b154e12e426687c4807f0444018807101da057415380210c2a00fc02e8aef077a390458e872b0e5e2de4035c69305aa10ac3fe914310ba3f5c854405d80620a9c40089cd1786275447589cf199a044403880ed02ba185401f8e3d07ca0fb41ef8e410e8e1cbc395809110660136035842b1066176c1948c4f095e12544988893009a017411a9471154e02b41bc405d95e20174572406b854e20044e68bc313aa2fe475189cf250e28545719081095e019411a94711262251c1bc81a50782109436980891e9640e425c403f822201c4153802100062dec579803f10020ca411a89cd17860de408087fd0ba2176c5a38b350b961294035813a80e30a9c001816b00e22c0c512830516c22d945759165199620046328329151a06a44ea89cd084200cc5fc8c610da610dc3f380910cb501c60018071160e02cc5854071854e01c40598aef065220040a48033139a2a346308f6f246e423c3a2814081670a9c400878718ca27544e68ccb1d462fe463086530caa1e1c2ed86731cde0adc29a8235128a0932038c2a700062dec5798801065208d4a3889d5139a2a34211842111d62fe463084370a6a227444980bb04b500fe59083bd15e500c60018015004200c405e85d10bb603740a68086806300fc07680150042000c01880b316c22d94194803302ba02445128801139e320c50b8065127e1254666896b0d3e1ff405b81ad0baa186c0e180db00e102de0358d910c1e3904447872b016e2d8a059c031007e02cc083c15d0c2a03b400a8021000617443fe81ad029a200472089cf0e561cbc666852b016f0af42a280d5016e102a059c03f013703b400a8021000617442ed809a806300fc0768015000602cc58c803116c902ce00a802982ba18540768021000617442ed80b3029a00a469140b38b522c4a04dcb3504d22d1a01fc0150492000c0b5803f02c202f406280d718ca026c400403f807e000c0b58015020e02cc5814107807e000c07d816b002a0e8c12480bf144a0c145b08b6518ca20041948421082a273c4ea89cd0066320c7518c61142e03d428a83a90b4503d623e887b05261f1205fc03f000605ac00a80b38042092400185d10bb606b40a68b31166a20043c38c65013727544e68ccb1d46318433982b6807f000c0b58015007e026c08c80c518ca035a01fc01500062c1c585803f15f5026e001816b01360c142d08b188137000c0b58015004217442ed809b029a292c589409b8ada3d542d0405b8bb614ac59880011669000e00a800280b3320c8a38f6d175d010e02880df0db24514252910b031e13b42c28018805b12f47c340038076000a014c05915fd007e3438a3b1906269440b87010c1e1e4a003cae7005a2d12001c01b0006007c0038043030e1bdc38e819b041607b407885d30b9e0ca40d786d900b627c46418029001a365a02dc1af0db203c43118219023e07b45478f6f00b6078c00680110bae1a1c6cb8421244627942c785911bf2076202dcf6f151e08d43dd802911ce244c5f384210a5a224447e804d224d00a637a86230d3e1eec641895f10360f7c014858d0c9e0f0a014c02900b60c6c39b4043800650cc00f80030f76026c0598b03100227544e688eb17f231845e18b6115d602f42ec85d522ca48347998a8d086e010a059c003003e174404d409d9bc62b1204dc7bb15fe2d0c40089d5139a23ac6308bc3167e2a3c57380dd0bbe176c1e4920d1e662a34021c52d113a28da00fc0030086007c00d40298ea21a4c01483df26c20b3c1b881f50a761b22014c02900b6431c286873715822ff43d38c8e803f0c8c0cd820b0db6173c06081af0746199471b804f03c2091c04e801f09462eb2021c003008650ca02cc0dd000a2c52021ccb300b2000c0d685d1013625fc00d8839082a0c8c36d826f01820e8c02182ef026a027423a8585003d026e00d86db0d261d44191826f0182010c177922c80b700a426185070a162f1419a405980b22c0c05e8a4b1631016600191030ada292c2e880dc8007026c00d81870006001c37b871d023e082c0c381ed01e2016c0f1800d00221a1c02c89f313e237e464189a528ae446c05983190e05016610580f1030e07b42cc805880b7086400d810b035e061c0f680f10d3e1eec37a80270c9e1854194805b13e627c44fb85dd1bfa37e4641895f272e26245f38f7720520f0c21184210e9a1fa42918eff0ddd016e3a88693106e053c41d40038dee000c1d6811f041607b4078859903d2016c19481e3001a0044343898d00b227cc4f88dfd11ae320c4d28f7705f6446c05987030e020194477846f23be233c05f837880b326343438329151e3dbc8df81830842138c05989e513ce3dcc46b89a921d21c0c02c82ad07d60d3a059cf7705f60642001c20b0e3a03c400180110b41000e36d86930ea226ac11785f1094e000c114864b0c9e18dc0a8409b8136001c0598b1116062c1c57d80f5161240bc400868718be589a059c09b003602cc5b594e9021641f2059c09b000e02cc09380bd018a018440089d517f203d46f1810c81eb062401340b3803603d4059810716c22d8c575802d805a2002083c01b01ea02cc085880113aa2fe429585db0a12378c59840b38036042c3dd8751004e090c0c48b61165a2bac8b2880106522a344ea89cd28e2) (q (ReplayFast.packedGroup 6 0xcc404690530836157411c9135117e23c4145403f80061bd440089cd178631844e78c830b32268c01f83df07d2023c3fb832700822d8415f81451eda194c917908e808320044e78c83134627345e18c6113aa2fe473a8bae807f20044e78c83134627345e18c6113aa2fe448f8e3d103214a439f803f228e016425782bf1366194c198922f0f3e2ed201fc7b302de3bf2019c00301ee4a5431b8633089500be00a817d163a28545938b1916361eec33f8801028a273c4ea89cd13ae32dc6648c8312be2fe4630898901c200bc7b7895b02ce18a471e8a7d1ade0f7c0b9816d1f0600a43278031825e2452014c003072e023c01487f3242e36f428295288053000c1cb808f06461fdc7d1925d1582141ca94847b0155009631987370b5500860018c8319923efc5bc8b8916c6038402c401b900238f44e789d5139a18543108bf918c22d845128b6b019a2d7a00ac34500070054001400587ea3dfa001c021023e00940ae80f104161854014819b0b1a00140c380f1000600ca002c005004200a40cd801b01820094010820b02ba16343a986930ffa057401080f1041618542a2966b005a01ac32584ef0e564632009c3031b410016012815d004200a40cd858d01e2082c30a8003023e06f40c381ed0e3a09dc195800507ca3384026956313ca277c02089b701b61a24343868b123a0ccc2de88f3006208640ff80132bf60b740a1899e806300840f6811f0d161a242e188df0b7a03c40c38005136e082c00181bd0492075c1e582b3055a1f1c5fb8573113500a600d8031005100ce37481e3065245d2018c0210416047c012815d000606f4078803103c603bc1dd8219019206ba018c021004a1ff40018545093e00c40199417026645142d8818f09f900ce0f480de80631ff42a2849f14ae47f40354029804203c4001802502ba082c30a81870e3a013406a80051226006c08f81bd228a06bc1dd81e301be16dc2da8029094e006410c8055025a08d408080ae80531ff41a18d0d0d2645141d185b7058a033c25390a903de18c44088728804b00c4060803100060084014826d04321bdc0de811f0f0e03ec012820b030e03c40ed8329046a380420a8033035e04cc1dd81e30d26505c3f9803f014a274448483d700ae41fa01fc7f317b60a7417983dd13a21172019c021030e03c40019145094a035469285b10c1e42d41ef83d905da115a018c003004200a413681bd023e086437b8787004a1a7c07d820b030e07b40788329046a05247008415084600cc0cd80410b9e08d43c3803113e627c46fc8c83217a380c50b824f0d120b0c02e40318f0e2a3c01f8535006225144f28df9049900ce0018021037a047c0788033035e04cc1dd81e30d26505c3f980651c5e1b0c36089ef094e362a032c5b112563642019c021030e0ca400181bd03da03c48a284a5221603540ee860f216a0f7c1f683eb03d6199c176919707b21cac374807f0d8e0b2491d4029805200cc060405d8c461e1c02787450aee465a027c78708a211f424a803f127627cc6fc8169039d013619591fe80670084105802903361d4c01080f103da061c00181bd0dee082c012811f0052066c1948032807f3dbc01f40338082188c1248787006626dc4f882dd23b203d43a383eb243a0acc1674033898a010431187870d3e320c50b8031049e114424a893b006600fc4f98df91e4e1f544b081cf0d120b0a01fd1d9151e1572019c04f0dc20e8c12480851ede108c43d89f313ea38046fe8ea304560ddc3e28279020215bc108812b098100a60108187065203c400181bd0416047c01281e9035e092437b878703da00cc0de81af041615e40f680f113e627c44fa8dfd19063a8c0148f77142e11e416e887a806715e43c38f6f23b22a3c41b88390a5a19b415b9197136e1d143a38c831eee1142014cf712471002e2ec80dc800320044e68c61241a14b44ac88fd0aba253429a89d517f23c9c42980911d46273c4af800100520c3c31087c51c7a15ec0b682e50bf2002c27c4031942e093c8e4847c80531e1c8ec80f4804300c40ba80310006180c0108029160628945b08b6515d64594568880106520ef45469471139e27544e6803319062fe45e18379020a040c1e08e031e4e1a242c184950e8a205c29091e2805300c42b380310c1a00c4010802902ba185401f86030122390471e872b0e8e1cbc1ef83ed07ca20044e68bc313aa23ac4e78ccd02ba20cc2ef804c8053177c03840218062180c010869f0006092402e815d01da00a45128b6116ca2b4440080910652273c4ea89cd210200cc6418ccd17f22f0c50b84af092a11f446f806504122eec2c1406584723c9c1bc8105133d00a6032805d0062180c083802880cb026c02ec0310ace000c0b582490062180c05f8a25060a2d845b28ccb1002319419481a9139e27544e684210066320c7518c61142e03d43a2809117d900fe00193cc806300fc074800300620e3c062880100ba008403089d517f2035ca68810d0aea02f4035810d00421ff434985d10bb6037404383431ce234a4631914501960264771405d81d20e3c0308003018a20044ea8bf9065227345e1823506f204040b58161199623b4369403f8062044400182a700e220cc0ae80ed007e28945b08b6515d645944008091151a0ca4a3883bd139e27544e6803321023a8c4758bf91786) (ReplayFast.packedGroup 6 0xa08cc6f90005045693f8002821b101c001410b83ce000a083c27100050416186800281f70f1400140f986be000a07bcc7f000503d654c800281e7497400140ed9b7a000a074cd3f0005039600a860881c70bfc00140dda19e000a06dc0151149035e174800281ab31c400140d3ac6e000a068ceb70005033e9c98002819b4e0400140cb9732000a063d19d0005031600a887881874c9400140bf9fce000a05ecfa3000502ee5d18002816f393c00140b39a12000a058c0f9000502be07b8002815b03cc00140ab976e000a054c35d0005028e00a8394813f0ce4001409b802a038a04cc3f3000502361ad8002810b0d64001407f843e000a031c21d000501861cb800280b70e64001403f8152157201ec9d517f22cec5728b311bc62cca01ac085000605fc004402b80060fcc19c8122801300240158fe5000600ac01e9349001100ae01a802b018100d6001803504de00ae001802b073a016420380c901bd00ae004805b00c2026c8e0952100060024051873f0cfe33a42cc803f02ba023430a8e39119a176c6b489e513ce277c641802b01be37e43888ea31a3a24d403e8c7502c60cc428a8de70b2a164c2488a89126e24e43bf894b0a5a0a040a1813880c3000c07b803f00120dfc94a8b9900fe14ec92e9381089611cc23d81cb018e16cc132842d08a9016e01d803e80932b9c1c98acc807f000c031804900123f9402b8003007e05ac024800900e24a545cc8d6d0a764e0495080610132069c23d952900b501c69d58002809300fc0b5800906fe027c051808d014a037c001821d0dc2012437293810d264f0c25180b100e21cac299853f131a1c62052c38b02b1027e001809f073a018a04fc003007e00d40b5813f0bb6055a030c38900c100fe01f8009013e028e1c580e6813f00fc04280d081370e2c56a409987122baa04bc003233a01cc02e40918006015402b929517324c940d9860f0c6635b4950807914fa501c4fd408d87162b42041c00324ba141c3fa83231f92020c38f89fb013e0bdc3aa814b0fa209ea044c6d91d2901fe0018dbd252a14ec5cc403f800600fc004807f1fca00f49a4407f8006018c004837f00fe037c3588033252a03dc5cc82c50a764e0419e801908e64cec2e28d092936190a03fc00306460dfc01e86e723e201f46de8585094212dc60b87e10b6216dc3be860f2ada024a03ec315000501b6310807c80bf4a54001400980da00240ba401b9932000a004c06d01be01b4060801b00fe00240ae8041829a017c020401b80da030406f800900fe20044e78cc901122d845b2801b16bd0226641815d0c2a316453e83df000605743fe808105ea1fdc7d1808f077204a41cb85b704461284039801880db02240368057000603dc1cc807f0112002440089cf1992021494a8b99058a12046b6853b023a4a84854811481130214137800307320d04042826f0006002403f8801139e320c0428399000603dc94a8b99058a183c29d8a7d254242a40ad4087806a000a042c03d000501fe01d800880fb0fa440e402380061d44349813d2c3d002600480228087015c0ba4009808650cc021800900ae524a038c003043a13a2037c00325fe20348a2406b80c6000a034c00300f201bc1e28c1d0c0e135cab340658a0e4c3202ec003270201e4037821f000601a41b640438006018c400804300b9010600184a5221601048a24043939a318402184ce80bf000c885853f0f6d010e001800900ae101c021405d8012015c026c04d01bd01660018397043a3c7407c91fd00f900fe01f93ae80af000c1cc8340809b000c252910b228a0084020c18d0bcd00fe0018b190a2e177c9d58ac880630ee4001402f800618cc2828719083a0da2004c0030012018a00dce650e7e183c96d4009802a008c0048801139e27544e689d7196e3324641895f17f231844c48d01005e006c0be8b1d164e2b8c58c8b1b0f7646a45198de3212e3dbc62c86150c9e256c0b9816d006100be40089cf199234044e68bc313aa2fe4641802f007e2e045b589bd15f2396433f8331028a451c84b8e0317ce11f42aa889a807f20044e78cc91a0227345e18c6113aa2fe401f8b6d12e62bb201fcc83134600fc5b082bf028a451c7b68331245e194c526403f9906268c02c897315d500be0018801139e332468089cd18c227545fc817d163a2c9c5718b1916364a1411a90971ede2a3c9f0895b0efa059c3148f831c7a04f41ef925d28364d9a011c05f014602f408c8801139e27346308bc310723db42ef8298801300bc004801b90022734630801b16ee43b45af401b9002273c6648d01139a2f0c63089d517f2320c00d83e707d200fc5c0816b16d619fc19887bb028a4b0c0728961092a12bc42989b3004500fe0698b610c9e0afa010c633197100260018033072e092440089cf13aa27345fc8009007e1fc43f98dbd00ee18cc2828025021e025caa340099992340464183731d9a29f42888015190620641f383e918c233242cc80210d4a1a9c292832708d218242288de70012234201fc003002a20044e78cc91a02247c64189cd072e09242cc86f5007e2e040b58b6b137a19fc1988145228e03846f384b1092a12bc22890e911ba23dc1038c2b0d521cac234802911a20f7c06195fa807f1bd440089cf199234044e68bc318c2247c641803f16da2d7c98c8a8f1eda)))) (q (q (ReplayFast.packedGroup 6 0x560008009000a043410c86f7023e005401581e3001a00443438017110a205c20a89e7023a26a495b40178012002c34383ad0c52189c00b89f11906269440c8703055e036a00bc0091a26192c00f401580120004002810d04320e1c08f82350dee1eec38e82c108363fe47008913122e37f4008879b0f3a320c48f88eb13e61a4c3a891351eda3a6444e8201035d0016004800b0002005408986f7023e1eec10586150c9e007400c83ad013e0264002819b0b9e13ac4ef89811b2e387c48c874b01b605cc0b6867b2342257c06c89f11ede1122002c0010416193c089867f004a0864013877d002e0012013d0f9106d005e004864f0e563e0c3ab9397016227c4ace8128800b009404c80a5000a1fc434c808f01f201dc52d8017026a1c92012c09900c2049c0478031280e10a405581ab01650066000801504161bdc327801903361634152401980021c7437b80150416047c0128219058200a40a380cb00be030c29d8018804b002400580010e3a044c00a820b0dee193c08f824905820a9420d8fb10b2a164c4f989f11bfa320c9cb8e1f228e268c02284511236157c11c8ff906fa045c051401d8002002437b81e300224a6200ac00100121bdc1058025002a066c311801d13e2320c0158a7c803b026401580010012027c08f81e3001a004453e91bf13ce10544d487b507a90056000802504161bdc08f801d0432009c0f18de31bf227cc000800b0012044c4f28e1f134e047c33f81e3001a004453e81710c52005200ec025013e049c00e80ec804b0004105811f022619fc37b871d058200940cd803f098a00d410c8235006627cc4f88df911ae320c70186d10b1e00bc3cd8d40807f000410d4035810e0302017c0010012044c70f802e80670024000800b022619fc02380d908363db4547883b0a5a14044a3802f13ca37e446b88771d96336a017c0010012002c089913313461142012c00105821c7410586f7023e009410c82350052051c0008009015e016c38e80710122015409889e5020237f4970402980020024005811301b208d420d8387179e38044898dfd0f36332464189f3212e387c8a38f6d149900960008009001609242cc86f70e3a106c08f81130cfe00940f1800d002246fc442809313e1009601a803300a6018401487f301e602f42838083280e1e9c32e802509860334ab281b5016500a600080610e3a044c07686330a0a1d540878029005e04dc1ef898f123a3bf201ac07d004203b2005c00103d9002600080f0800f1a540444001806a0004073800b007e000603580350002002405d800700863f94020815c808700ec003403f80860002003c049000e000401a800901763f92003c00702d601340038801139a31844e7895f190625ac0008009075a02ec04e80630c36163448c899904ae4f541279035018a05dc0b685d527ee16b49c28c6523b2108c01f4063900227346308b47168628747aa903518ca476421180630a690276000804d000e00d4020c04101bd01be34985050eb60a3c54f84c309f603fa031cae7006a2b3440089cd178627545fc83c9192e3c9c36986890b06040c365404d800200d402680c0807b4d8404f80b707aa054c93d400380c61b6c00189050ee602c406840079002000400480bb000e00f42ec809c807b028400040078002200400480bb0142001c04e85e1007a1b64037409d93aa2fe401a8adf15aa027456b40a1806a03043498751006a3a6406f40018002012601a817480634864002812901623e0a002d219006e13fc5fe8129016201ea000c001000a00c4024815d06e600d47f28e41100227545fc861529fd001601880a1001200d404f809901ee10ac07e800519ee04a2050c0010062002404f8099085633dc00282230ffa04e2024c03b006300c40354007806a01245a68007168500c60188ecd06e6000401a8fe5006a029c2884031806200d40ac85df027d00c6018806a80ef02640828429014100c6004802b000200d47f28801139e332468083ad0062183c7208e3d0e56144403b874902ce031203bc0350012037c00c80770a6214ec54f8118806300242d885b501623e0c0188fcf053e0414a034031825e00c403c829706dd0296213829d02390006000806a803b18cc0974001801200043fe809f1ce2057404c8061024e00ec05f80f7011e1a7410a815e80030074000803500120294720860f013e049c09780ec814f3904400860f139e029c2d84093990620640bd8cc90d4e038429280e5096243a40ea8960803b000401a8009013e049c076810703ea007476680932a421a9c5f4812f13ce28ba049ce410c1e04ba00ec009013e03b43aa80928003035c39f8b6d14521d1c3dd83730e56092401a800901d202945ec950318ca108c00e903505960002074c009013e39c43fe86990d3604ac074812881af035c01a93cc81af0dcc39580938012035c01a809f01320184191812701da04a40478093284e126c281847f048e0a4425e8bfd00a604b47cf827a803b027c04c8061024e03b40748129011e18cc049828f24f203ac24d8fc6802b005400e400389b6000a09ec7b7000504ee2f3800282730bd40014037806e000a047c08f0005024e049800280eb01d400140818102000a09ac179000504be5f18002825b2fc4001412b9192000a094c29b0005049e49e800282472994001411d9082) (ReplayFast.packedGroup 5 0x19fc39f86f502ba1ff410586151c7202e46b489e513ce066c2408df91d4631d401c81af00fa16dc7ce812a801b000c0008125001a06bc00a800100ae0be200bc1af00b20056169819a800b000c00080090dd202ec06482c10009004604c869300b6048c08a810b0a0600b2007c00100c2038a006c003000e0024000811f0dee1e1c092820b001a193c30a898d106e1cac37487470e8a27cc4f886931bf2257c00d82191c8e42f4007813d0335003e003800b0f0e16348d0816d01b60ec444c83b30d124a6a006c0010416047c37b800d001e001c001800900021e1c37481e30d0e007438e80990031003e00380090002000c105800d0336188c08f86f70f0e04940078e45110a192c20a841b0e3a01bc01e400f8012001c0008003024a1a4c006819b0416131408f86f70f0e1cac3a387450036086411a800f028e0e1c00880a50e6e0eac0378069030a00540cb84c28023000438e82c12c55003e0008003024a1bdc08f811100b6003c05281150e6e01ba007c0010012001c00586230f0e19bc38e82c108e2356c1f4804f13e612546fe88b325c202d404d400d800600040048125094a047c0a680210b62451410c813b14ae183c11a872b23fa39a41d04007800600040de400580ce066a001c03b0002002437b800f001a000c003800480070024000800f0dee000c006c00d0022263410540038002005c00280030432034c0a386930ea23a640d7804b023e003c37b820b0c9e08d41c3801f0efa501c41b807713e6102c4748e2c803f027c38f803721aa2ff4a1c80bf00f5005e00080090016003c00b819b0b1a1c7437b811f003e078c00680110d0e0b041fd81bf11ae277c32c89a700da046a003c001000d007e0008005002e001e0cd820b0ea61d4434986d928a2001c07d80f3018e030200bc0010e3a001402b82c10416005c0a34015a6c202dc0a980fd01aa01e2007c001002a1bdc08f800f013200ac0f1800d00221a1c10580198002002404f819b0c46365c44289e7082a26a49ce400f8002001408682190dee047c38e8019001e078a00ec00100160024343819b0c46365c44289e713be26a46308703151e0a1c1da87b90fb6488a00cc0010012002c38e80150336001408682190d3e1bdc08f87bb0dea1a4c3a882c1046a106c00e8bb51c0227c41bf83871906247c0a39133226a082c6cb874d0a2a017400c8073015a03cc0678064803b00143a88693002a1df4011871f0fe61414060801980b6025a00ac001000a015c1058015028d005e0008005021a08641c3811f046a1bdc3dd841b1ff2380448b8dfd00221e6c3ce88eb13e61a4c3a88f6d1d32022c0d789030129)) (q (ReplayFast.packedGroup 3 0xb140b280f28027000c00887fd0d2605743fb80f301ba318c00c8499005a12f428186690b1201fc054808d1006059427280790242064a007c0030002001c006820b0ffa0054349811f001e086411a80571ce2051c0798081070e127c14881af02661b04178804b0d8a03d439581f5010a02a4046825900ea23a40c589b90026115200ac0030002047c007800d022604240008009000e002c33f8219046a05743fe820b0c2a38e405c8d6913ca066c2408df90196336c02884b301be000ca23400f802a0004349800f002d00663fe8d0d01e61a4c3638ba508e64ccc74d40158002047c0898249001a002c00480070002) (q (ReplayFast.packedGroup 2 0x3408f800f03c61dfc374815d001606bc84a820a8017001c00180010012044c08f800f03c61dfc34386e9001a0574262800100160024003820b0c2a02e48cb8d331ad215cc2bb91c708c641c2007c001002a0034105800f03361d4c0ae81810182057402d801100261d6c8fe875d019a072c05680c70326) (ReplayFast.packedGroup 1 0x408f800d001e078c0018005000e00040048155035d00160ae8001000e00240f186870416001407782188007002400380010006))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2462268 : (runProg 6 (evenMask 217) (s2462268,get4 s2462268 0) p2462268).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.sepC 7 (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z536 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1808 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h44 h52 h58 h59 h61 h64 h91 h96 h105 h107 h112 h115 h122 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u32 := (R u96 Z1587 96)
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2462268 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z858,Z3899,Z858,Z858⟩,Z1516,Z2311⟩,⟨⟨(R u7 Z292 7),Z3325,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1013,Z3975,Z1013,Z1013⟩,Z1693,(R u57 Z2493 57)⟩,⟨⟨Z474,Z3547,Z474,Z474⟩,⟨Z1158,Z4054,Z1158,Z1158⟩,Z1883,(R Z2721 u61 61)⟩,⟨⟨(R u70 Z664 70),Z3758,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R u27 Z1377 27),(R Z4157 u115 115),(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z2040,Z2808⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3198,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z892,Z3921,Z892,Z892⟩,(R u27 Z1552 27),Z2339⟩,⟨⟨Z315,Z3382,Z315,Z315⟩,⟨(R Z1051 u69 69),Z3997,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1730,Z2548⟩,⟨⟨Z558,Z3593,Z558,Z558⟩,⟨(R u96 Z1204 96),Z4086,(R u96 Z1204 96),(R u96 Z1204 96)⟩,(R u6 Z1920 6),(R Z2748 u125 125)⟩,⟨⟨(R u7 Z700 7),Z3792,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1417,Z2122,Z2830⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3242,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z947 u115 115),Z3937,(R Z947 u115 115),(R Z947 u115 115)⟩,(R u96 Z1620 96),(R Z2376 u112 112)⟩,⟨⟨(R u1 Z385 1),Z3445,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u70 Z1086 70),Z4013,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u107 Z1783 107),(R Z2588 u122 122)⟩,⟨⟨Z592,Z3642,Z592,Z592⟩,⟨(R u121 Z1261 121),Z4116,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1952,Z2765⟩,⟨⟨Z739,Z3835,Z739,Z739⟩,Z1455,(R u107 Z2215 107),(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3292,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z981,Z3957,Z981,Z981⟩,Z1640,(R u107 Z2421 107)⟩,⟨⟨Z440,Z3500,Z440,Z440⟩,⟨(R u7 Z1122 7),Z4032,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1841,Z2689⟩,⟨⟨(R Z630 u69 69),Z3699,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1312,(R (R Z4141 u112 112) u115 115),Z1312,Z1312⟩,(R u71 Z1997 71),Z2788⟩,⟨⟨(R u65 Z821 65),Z3874,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1486,(R u44 Z2243 44),Z2908⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3099 u108 108) u122 122),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z868,Z3903,Z868,Z868⟩,(R u96 Z1520 96),(R Z2326 u125 125)⟩,⟨⟨(R u7 Z297 7),Z3333,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z1025 u5 5),Z3979,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1701,(R u57 Z2502 57)⟩,⟨⟨(R u107 Z504 107),Z3564,(R u107 Z504 107),(R u107 Z504 107)⟩,⟨Z1176,Z4058,Z1176,Z1176⟩,Z1890,(R Z2726 u61 61)⟩,⟨⟨(R u70 Z673 70),Z3762,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R u27 Z1384 27),Z4161,(R u27 Z1384 27),(R u27 Z1384 27)⟩,(R Z2061 u112 112),Z2812⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R Z3206 u122 122) u125 125),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z897,Z3925,Z897,Z897⟩,(R u96 Z1563 96),Z2345⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3388,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1057,Z4001,Z1057,Z1057⟩,Z1741,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z567,Z3602,Z567,Z567⟩,⟨(R u57 (R u27 Z1220 27) 57),Z4102,(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,(R u6 Z1925 6),(R Z2752 u125 125)⟩,⟨⟨(R u7 Z706 7),Z3806,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1421,(R u44 Z2130 44),Z2840⟩⟩,⟨⟨⟨Z141,Z3246,Z141,Z141⟩,⟨Z951,Z3941,Z951,Z951⟩,(R u96 Z1626 96),(R Z2381 u112 112)⟩,⟨⟨(R u65 Z399 65),Z3470,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1095 70),Z4018,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u44 Z1801 44),(R Z2593 u122 122)⟩,⟨⟨(R Z602 u5 5),Z3654,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1275,Z4120,Z1275,Z1275⟩,(R u7 Z1967 7),Z2770⟩,⟨⟨(R u96 Z771 96),Z3841,(R u96 Z771 96),(R u96 Z771 96)⟩,Z1460,(R (R u107 (R Z2219 u105 105) 107) u108 108),Z2886⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u96 Z3299 96),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z991,(R Z3963 u112 112),Z991,Z991⟩,(R u1 Z1650 1),(R u107 Z2427 107)⟩,⟨⟨Z450,Z3510,Z450,Z450⟩,⟨(R u7 Z1129 7),Z4039,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1849 u108 108),Z2693⟩,⟨⟨(R u6 Z635 6),Z3707,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1319 u122 122),(R Z4145 u112 112),(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u71 Z2003 71),Z2793⟩,⟨⟨(R u65 Z830 65),Z3878,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1491,Z2280,(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3103 u108 108),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z875,Z3907,Z875,Z875⟩,Z1526,Z2330⟩,⟨⟨(R u71 Z303 71),Z3351,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1034,Z3983,Z1034,Z1034⟩,Z1715,Z2511⟩,⟨⟨Z527,Z3572,Z527,Z527⟩,⟨Z1190,Z4062,Z1190,Z1190⟩,(R Z1901 u69 69),Z2732⟩,⟨⟨(R u70 Z679 70),Z3776,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1391,Z4165,Z1391,Z1391⟩,(R u57 Z2074 57),Z2817⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z3210 u122 122),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u27 Z903 27),Z3929,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1575,Z2354⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3413,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1067 6),Z4005,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1745,Z2570⟩,⟨⟨(R Z577 u108 108),Z3611,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨(R u57 (R u27 Z1229 27) 57),(R Z4107 u115 115),(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,(R u70 Z1940 70),Z2756⟩,⟨⟨(R u71 Z721 71),Z3823,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1431,(R (R (R Z2164 u105 105) u108 108) u122 122),(R Z2853 u115 115)⟩⟩,⟨⟨⟨Z188,Z3256,Z188,Z188⟩,⟨Z956,Z3945,Z956,Z956⟩,(R u96 Z1631 96),Z2386⟩,⟨⟨(R u65 Z411 65),Z3479,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1102 70),(R Z4024 u112 112),(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u44 Z1810 44),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z613,Z3666,Z613,Z613⟩,⟨(R Z1292 u58 58),Z4133,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u7 Z1974 7),Z2780⟩,⟨⟨(R u1 Z795 1),Z3860,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1468,(R u44 Z2235 44),Z2896⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u96 Z3308 96),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z996,(R Z3967 u115 115),Z996,Z996⟩,(R u1 Z1659 1),Z2439⟩,⟨⟨Z457,Z3519,Z457,Z457⟩,⟨(R u71 Z1144 71),Z4043,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1860,(R Z2697 u115 115)⟩,⟨⟨(R u6 Z644 6),Z3733,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R u27 Z1330 27),Z4149,(R u27 Z1330 27),(R u27 Z1330 27)⟩,Z2017,Z2800⟩,⟨⟨(R u65 Z837 65),Z3882,(R u65 Z837 65),(R u65 Z837 65)⟩,(R Z1505 u32 32),Z2294,(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z882,Z3915,Z882,Z882⟩,(R u27 Z1546 27),Z2334⟩,⟨⟨(R u71 Z311 71),Z3375,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1041,Z3991,Z1041,Z1041⟩,Z1722,(R u121 Z2531 121)⟩,⟨⟨(R u44 Z543 44),Z3579,(R u44 Z543 44),(R u44 Z543 44)⟩,⟨Z1196,(R Z4082 u112 112),Z1196,Z1196⟩,(R u6 Z1912 6),Z2739⟩,⟨⟨(R u7 Z691 7),Z3784,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u96 Z1413 96),Z2117,Z2821⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u27 Z913 27),Z3933,(R u27 Z913 27),(R u27 Z913 27)⟩,(R u96 Z1615 96),Z2363⟩,⟨⟨(R u1 Z376 1),Z3425,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1074 6),Z4009,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R Z1768 u43 43),Z2579⟩,⟨⟨Z583,Z3633,Z583,Z583⟩,⟨(R u121 Z1249 121),Z4111,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u70 Z1947 70),Z2760⟩,⟨⟨(R u71 Z729 71),Z3828,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1451 u61 61),(R (R Z2168 u105 105) u122 122),(R Z2858 u115 115)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z3260 u125 125),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z975 u52 52),Z3951,(R Z975 u52 52),(R Z975 u52 52)⟩,(R u96 Z1636 96),Z2398⟩,⟨⟨Z427,Z3488,Z427,Z427⟩,⟨(R u7 Z1113 7),Z4028,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1829,Z2685⟩,⟨⟨Z622,Z3689,Z622,Z622⟩,⟨Z1297,Z4137,Z1297,Z1297⟩,(R u71 Z1988 71),Z2784⟩,⟨⟨(R u1 Z804 1),Z3864,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1478 u125 125),(R u44 Z2239 44),Z2902⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3319,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1001,Z3971,Z1001,Z1001⟩,(R u65 Z1679 65),(R u44 Z2448 44)⟩,⟨⟨Z466,Z3525,Z466,Z466⟩,⟨(R u71 Z1152 71),Z4047,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1875 u5 5),Z2706⟩,⟨⟨(R u6 Z651 6),Z3746,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R (R u27 Z1346 27) u59 59),(R Z4153 u115 115),(R (R u27 Z1346 27) u59 59),(R (R u27 Z1346 27) u59 59)⟩,Z2028,Z2804⟩,⟨⟨Z847,Z3886,Z847,Z847⟩,(R u96 Z1511 96),(R Z2301 u61 61),(R u121 Z3026 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3083,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z860,Z3900,Z860,Z860⟩,Z1517,Z2317⟩,⟨⟨(R u7 Z293 7),Z3327,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z1017,Z3976,Z1017,Z1017⟩,Z1694,(R u57 Z2496 57)⟩,⟨⟨(R u27 Z477 27),Z3550,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨Z1163,(R Z4055 u112 112),Z1163,Z1163⟩,Z1884,(R Z2722 u61 61)⟩,⟨⟨(R u70 Z667 70),Z3759,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R u27 Z1378 27),Z4158,(R u27 Z1378 27),(R u27 Z1378 27)⟩,Z2043,Z2809⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3200,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z894,Z3922,Z894,Z894⟩,(R u27 Z1553 27),Z2341⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3384,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1053 u69 69),Z3998,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1731,Z2551⟩,⟨⟨Z559,Z3596,Z559,Z559⟩,⟨(R u96 Z1207 96),Z4087,(R u96 Z1207 96),(R u96 Z1207 96)⟩,(R u6 Z1921 6),Z2749⟩,⟨⟨(R u7 Z701 7),Z3801,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u96 Z1418 96),Z2124,Z2834⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3243,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z948 u91 91) u115 115),Z3938,(R (R Z948 u91 91) u115 115),(R (R Z948 u91 91) u115 115)⟩,(R u96 Z1622 96),(R Z2377 u112 112)⟩,⟨⟨(R u1 Z386 1),Z3446,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1089 70),Z4014,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1795 u115 115),(R Z2589 u122 122)⟩,⟨⟨Z596,Z3644,Z596,Z596⟩,⟨(R Z1263 u91 91),(R Z4117 u115 115),(R Z1263 u91 91),(R Z1263 u91 91)⟩,Z1958,Z2766⟩,⟨⟨Z743,Z3837,Z743,Z743⟩,Z1456,(R u107 Z2216 107),(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u96 Z3294 96),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z986,Z3958,Z986,Z986⟩,(R u1 Z1644 1),Z2422⟩,⟨⟨Z442,Z3501,Z442,Z442⟩,⟨(R u7 Z1124 7),Z4034,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1846 u108 108),Z2690⟩,⟨⟨(R Z631 u69 69),Z3701,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1316,(R Z4142 u112 112),Z1316,Z1316⟩,(R u71 Z1999 71),Z2790⟩,⟨⟨(R u65 Z824 65),Z3875,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1487,(R u44 (R Z2247 u43 43) 44),Z2909⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3100 u122 122),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z870,Z3904,Z870,Z870⟩,(R u96 Z1522 96),(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3335,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1027 u5 5),Z3980,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1705,(R u57 Z2503 57)⟩,⟨⟨(R u107 Z507 107),Z3566,(R u107 Z507 107),(R u107 Z507 107)⟩,⟨(R Z1184 u32 32),Z4059,(R Z1184 u32 32),(R Z1184 u32 32)⟩,Z1892,Z2727⟩,⟨⟨(R u70 Z674 70),Z3763,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R u27 Z1385 27),Z4162,(R u27 Z1385 27),(R u27 Z1385 27)⟩,(R Z2063 u112 112),Z2813⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R Z3207 u122 122) u125 125),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z898,Z3926,Z898,Z898⟩,(R u96 Z1564 96),Z2346⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3390,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1060 6),Z4002,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1742,(R Z2566 u58 58)⟩,⟨⟨Z574,Z3603,Z574,Z574⟩,⟨(R u57 Z1223 57),Z4104,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1926,Z2753⟩,⟨⟨(R u71 Z714 71),Z3816,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1425 u91 91),(R u44 Z2132 44),Z2841⟩⟩,⟨⟨⟨Z161,Z3247,Z161,Z161⟩,⟨Z952,Z3942,Z952,Z952⟩,(R u96 Z1627 96),Z2382⟩,⟨⟨(R u65 Z402 65),Z3471,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1097 70),Z4020,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u44 Z1804 44),Z2610⟩,⟨⟨Z609,Z3661,Z609,Z609⟩,⟨Z1280,Z4121,Z1280,Z1280⟩,(R u7 Z1968 7),Z2771⟩,⟨⟨(R u96 Z777 96),Z3854,(R u96 Z777 96),(R u96 Z777 96)⟩,Z1462,(R (R u107 (R Z2220 u105 105) 107) u108 108),Z2890⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3301,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z992,(R Z3964 u112 112),Z992,Z992⟩,(R u1 Z1653 1),(R Z2432 u112 112)⟩,⟨⟨Z451,Z3512,Z451,Z451⟩,⟨(R u7 Z1130 7),(R Z4040 u112 112),(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1850 u108 108),(R Z2694 u115 115)⟩,⟨⟨(R u6 Z638 6),Z3708,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1320 u122 122),(R Z4146 u112 112),(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u71 Z2004 71),Z2794⟩,⟨⟨(R u65 Z832 65),Z3879,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1499,Z2281,(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3104 u108 108) u122 122),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z876,Z3908,Z876,Z876⟩,Z1532,Z2331⟩,⟨⟨(R u71 Z308 71),Z3353,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1035,Z3984,Z1035,Z1035⟩,Z1716,(R u121 Z2519 121)⟩,⟨⟨Z529,Z3574,Z529,Z529⟩,⟨(R u96 Z1191 96),Z4078,(R u96 Z1191 96),(R u96 Z1191 96)⟩,(R Z1902 u69 69),Z2733⟩,⟨⟨Z682,Z3778,Z682,Z682⟩,⟨Z1395,Z4166,Z1395,Z1395⟩,(R u57 Z2081 57),Z2818⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3211,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z905,Z3930,Z905,Z905⟩,Z1576,Z2360⟩,⟨⟨Z368,Z3415,Z368,Z368⟩,⟨(R u6 Z1069 6),Z4006,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1746,Z2571⟩,⟨⟨(R Z578 u108 108),Z3613,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨(R u57 (R u27 Z1232 27) 57),Z4108,(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,(R u70 Z1941 70),Z2757⟩,⟨⟨(R u71 Z723 71),Z3824,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1434,(R (R Z2165 u105 105) u108 108),(R Z2854 u115 115)⟩⟩,⟨⟨⟨Z189,Z3257,Z189,Z189⟩,⟨Z962,Z3946,Z962,Z962⟩,(R u96 Z1633 96),Z2390⟩,⟨⟨(R Z417 u105 105),Z3481,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u70 Z1103 70),Z4025,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1812,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z616,Z3668,Z616,Z616⟩,⟨(R Z1293 u58 58),(R Z4134 u115 115),(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u7 Z1976 7),Z2781⟩,⟨⟨(R u1 Z798 1),Z3861,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1471,(R u44 Z2236 44),Z2898⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z3311 u112 112),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z998,(R Z3968 u115 115),Z998,Z998⟩,(R u65 Z1670 65),(R u44 Z2440 44)⟩,⟨⟨Z459,Z3521,Z459,Z459⟩,⟨(R u71 Z1146 71),Z4044,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1866,(R Z2698 u115 115)⟩,⟨⟨(R u6 Z647 6),Z3735,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R u27 Z1333 27),Z4150,(R u27 Z1333 27),(R u27 Z1333 27)⟩,Z2019,Z2801⟩,⟨⟨Z840,Z3883,Z840,Z840⟩,(R u96 Z1508 96),(R Z2297 u61 61),(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z884,Z3916,Z884,Z884⟩,(R u27 Z1547 27),Z2335⟩,⟨⟨(R u71 Z312 71),Z3376,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1043,Z3992,Z1043,Z1043⟩,Z1724,(R u121 Z2532 121)⟩,⟨⟨Z554,Z3582,Z554,Z554⟩,⟨(R u96 Z1198 96),Z4083,(R u96 Z1198 96),(R u96 Z1198 96)⟩,(R u6 Z1914 6),Z2742⟩,⟨⟨(R u7 Z694 7),Z3786,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u96 Z1414 96),(R u44 Z2118 44),Z2823⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u27 Z916 27),Z3934,(R u27 Z916 27),(R u27 Z916 27)⟩,(R u96 Z1616 96),Z2365⟩,⟨⟨(R u1 Z377 1),Z3427,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1076 6),Z4010,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1773,Z2580⟩,⟨⟨Z584,Z3635,Z584,Z584⟩,⟨(R u121 Z1251 121),Z4112,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u70 Z1949 70),Z2761⟩,⟨⟨(R u71 Z730 71),Z3829,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1452 u61 61),(R (R Z2169 u108 108) u122 122),Z2859⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z3261 u125 125),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z976 u52 52),Z3952,(R Z976 u52 52),(R Z976 u52 52)⟩,(R u96 Z1637 96),(R Z2404 u43 43)⟩,⟨⟨Z431,Z3489,Z431,Z431⟩,⟨(R u7 Z1116 7),Z4029,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1831,Z2686⟩,⟨⟨Z625,Z3690,Z625,Z625⟩,⟨Z1300,Z4138,Z1300,Z1300⟩,(R u71 Z1991 71),Z2785⟩,⟨⟨(R u1 Z806 1),Z3866,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1479 u125 125),(R u44 Z2240 44),Z2903⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3320,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1002,Z3972,Z1002,Z1002⟩,(R u65 Z1682 65),(R Z2459 u64 64)⟩,⟨⟨Z468,Z3534,Z468,Z468⟩,⟨(R u71 Z1153 71),Z4049,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1879,Z2707⟩,⟨⟨(R u6 Z653 6),Z3749,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R (R u27 Z1347 27) u59 59),(R Z4154 u115 115),(R (R u27 Z1347 27) u59 59),(R (R u27 Z1347 27) u59 59)⟩,Z2033,Z2805⟩,⟨⟨Z849,Z3896,Z849,Z849⟩,Z1512,(R Z2302 u61 61),(R u121 (R u107 Z3028 107) 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3087,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z863,Z3901,Z863,Z863⟩,(R u96 Z1518 96),(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u7 Z295 7),Z3328,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1019,Z3977,Z1019,Z1019⟩,Z1696,(R u57 Z2497 57)⟩,⟨⟨(R u27 Z480 27),Z3551,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨Z1164,Z4056,Z1164,Z1164⟩,Z1886,(R Z2724 u61 61)⟩,⟨⟨(R u70 Z668 70),Z3760,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R u27 Z1379 27),Z4159,(R u27 Z1379 27),(R u27 Z1379 27)⟩,Z2049,Z2810⟩⟩,⟨⟨⟨Z35,Z3204,Z35,Z35⟩,⟨Z895,(R Z3923 u112 112),Z895,Z895⟩,(R Z1558 u32 32),Z2342⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3385,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1055 u69 69),(R Z3999 u112 112),(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1733,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z564,Z3598,Z564,Z564⟩,⟨Z1212,Z4088,Z1212,Z1212⟩,(R u6 Z1923 6),(R Z2750 u125 125)⟩,⟨⟨(R u7 Z703 7),Z3803,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u96 Z1419 96),Z2126,Z2835⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3244,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z949 u91 91) u115 115),Z3939,(R (R Z949 u91 91) u115 115),(R (R Z949 u91 91) u115 115)⟩,(R u96 Z1623 96),(R Z2378 u112 112)⟩,⟨⟨Z391,Z3451,Z391,Z391⟩,⟨(R u70 Z1091 70),Z4015,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1799,(R Z2591 u122 122)⟩,⟨⟨Z599,Z3645,Z599,Z599⟩,⟨Z1269,Z4118,Z1269,Z1269⟩,(R u7 Z1962 7),Z2767⟩,⟨⟨Z752,Z3839,Z752,Z752⟩,Z1457,(R (R u107 (R Z2217 u105 105) 107) u108 108),(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3295,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z989,Z3961,Z989,Z989⟩,(R u1 Z1647 1),Z2424⟩,⟨⟨Z443,Z3508,Z443,Z443⟩,⟨(R u7 Z1126 7),Z4036,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1847 u108 108),Z2691⟩,⟨⟨(R Z632 u69 69),Z3703,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨(R Z1317 u122 122),(R Z4143 u112 112),(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u71 Z2000 71),Z2791⟩,⟨⟨(R u65 Z826 65),Z3876,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1488,Z2276,Z2910⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3101 u108 108) u122 122),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z872,Z3905,Z872,Z872⟩,(R u96 Z1523 96),(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u71 Z301 71),Z3339,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1028 u5 5),Z3981,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1707,(R u57 Z2505 57)⟩,⟨⟨(R u107 Z513 107),Z3568,(R u107 Z513 107),(R u107 Z513 107)⟩,⟨(R Z1187 u32 32),Z4060,(R Z1187 u32 32),(R Z1187 u32 32)⟩,Z1895,Z2729⟩,⟨⟨(R u70 Z676 70),Z3767,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1389,Z4163,Z1389,Z1389⟩,(R u57 Z2070 57),Z2814⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z3208 u125 125),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u27 Z900 27),(R Z3927 u115 115),(R u27 Z900 27),(R u27 Z900 27)⟩,(R u96 Z1569 96),Z2348⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3410,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1063 6),(R Z4003 u115 115),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1743,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R Z575 u108 108),Z3606,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨(R u57 Z1225 57),(R Z4105 u112 112),(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u70 Z1935 70),Z2754⟩,⟨⟨(R u71 Z717 71),Z3817,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1428,(R Z2142 u58 58),Z2846⟩⟩,⟨⟨⟨Z163,Z3254,Z163,Z163⟩,⟨Z953,Z3943,Z953,Z953⟩,(R u96 Z1628 96),Z2384⟩,⟨⟨(R u65 Z405 65),Z3472,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1099 70),Z4021,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1806,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z610,Z3663,Z610,Z610⟩,⟨Z1281,Z4122,Z1281,Z1281⟩,(R u7 Z1971 7),Z2776⟩,⟨⟨(R Z787 u112 112),Z3858,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1465,(R u107 (R Z2222 u105 105) 107),Z2892⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u96 Z3303 96),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z993,Z3965,Z993,Z993⟩,(R u1 Z1655 1),(R u44 Z2436 44)⟩,⟨⟨Z453,Z3515,Z453,Z453⟩,⟨(R u71 Z1139 71),Z4041,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1851 u108 108),(R Z2695 u115 115)⟩,⟨⟨(R u6 Z641 6),Z3710,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1321 u122 122),(R Z4147 u115 115),(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z2005,Z2796⟩,⟨⟨(R u65 Z834 65),Z3880,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1500,Z2283,(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3158,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z878,Z3911,Z878,Z878⟩,Z1534,Z2332⟩,⟨⟨(R u71 Z309 71),Z3372,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1037,Z3987,Z1037,Z1037⟩,Z1720,(R u121 Z2522 121)⟩,⟨⟨(R u44 Z536 44),Z3575,(R u44 Z536 44),(R u44 Z536 44)⟩,⟨Z1193,Z4079,Z1193,Z1193⟩,Z1905,Z2736⟩,⟨⟨Z686,Z3780,Z686,Z686⟩,⟨(R Z1401 u32 32),Z4167,(R Z1401 u32 32),(R Z1401 u32 32)⟩,(R u57 Z2083 57),Z2819⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3231,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u27 Z907 27),Z3931,(R u27 Z907 27),(R u27 Z907 27)⟩,(R Z1586 u91 91),Z2361⟩,⟨⟨(R u1 Z370 1),Z3417,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1071 6),Z4007,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1749,Z2573⟩,⟨⟨(R Z579 u108 108),Z3620,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨(R u57 Z1234 57),Z4109,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u70 Z1944 70),Z2758⟩,⟨⟨(R u71 Z726 71),Z3826,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1439,(R (R (R Z2166 u105 105) u108 108) u122 122),(R Z2855 u115 115)⟩⟩,⟨⟨⟨Z190,(R Z3258 u125 125),Z190,Z190⟩,⟨(R Z973 u52 52),Z3947,(R Z973 u52 52),(R Z973 u52 52)⟩,(R u96 Z1634 96),Z2392⟩,⟨⟨Z421,Z3483,Z421,Z421⟩,⟨Z1105,(R Z4026 u115 115),Z1105,Z1105⟩,(R Z1822 u52 52),(R Z2620 u59 59)⟩,⟨⟨Z618,Z3670,Z618,Z618⟩,⟨(R Z1294 u58 58),Z4135,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u7 Z1977 7),Z2782⟩,⟨⟨(R u1 Z800 1),Z3862,(R u1 Z800 1),(R u1 Z800 1)⟩,(R Z1476 u125 125),(R u44 Z2237 44),Z2899⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3317,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z999,Z3969,Z999,Z999⟩,(R u65 Z1673 65),(R u44 Z2442 44)⟩,⟨⟨Z460,Z3522,Z460,Z460⟩,⟨(R u71 Z1148 71),Z4045,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1869,Z2700⟩,⟨⟨(R u6 Z648 6),Z3737,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R (R u27 Z1344 27) u59 59),Z4151,(R (R u27 Z1344 27) u59 59),(R (R u27 Z1344 27) u59 59)⟩,Z2023,Z2802⟩,⟨⟨Z845,Z3884,Z845,Z845⟩,(R u96 Z1509 96),(R Z2299 u61 61),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z3183 u58 58) u61 61),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z886,Z3917,Z886,Z886⟩,Z1549,Z2336⟩,⟨⟨(R u71 Z313 71),Z3378,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1045,Z3993,Z1045,Z1045⟩,Z1725,(R Z2537 u115 115)⟩,⟨⟨Z555,Z3589,Z555,Z555⟩,⟨(R u96 Z1200 96),(R Z4084 u115 115),(R u96 Z1200 96),(R u96 Z1200 96)⟩,(R u6 Z1915 6),Z2745⟩,⟨⟨(R u7 Z695 7),Z3787,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1415,(R u44 Z2119 44),Z2824⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z3236 u59 59) u64 64),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z921,Z3935,Z921,Z921⟩,(R u96 Z1617 96),Z2372⟩,⟨⟨(R u1 Z379 1),Z3441,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1077 6),Z4011,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u107 Z1774 107),Z2583⟩,⟨⟨Z587,Z3639,Z587,Z587⟩,⟨(R u121 Z1252 121),Z4114,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u70 Z1950 70),Z2762⟩,⟨⟨(R u71 Z732 71),Z3830,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1453 u61 61),(R u107 Z2213 107),Z2863⟩⟩,⟨⟨⟨(R u6 Z259 6),(R Z3263 u125 125),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R Z977 u52 52),Z3955,(R Z977 u52 52),(R Z977 u52 52)⟩,(R u96 Z1638 96),(R u107 Z2419 107)⟩,⟨⟨Z433,Z3491,Z433,Z433⟩,⟨(R u7 Z1118 7),Z4030,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1835,Z2687⟩,⟨⟨(R Z627 u69 69),Z3696,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1303,Z4139,Z1303,Z1303⟩,(R u71 Z1993 71),Z2786⟩,⟨⟨(R u1 Z811 1),Z3868,(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1480 u125 125),(R u44 Z2241 44),Z2906⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3321,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1003,Z3973,Z1003,Z1003⟩,(R u65 Z1685 65),Z2488⟩,⟨⟨Z469,Z3545,Z469,Z469⟩,⟨(R u71 Z1155 71),Z4051,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1880,Z2710⟩,⟨⟨Z656,Z3756,Z656,Z656⟩,⟨(R (R u27 Z1348 27) u59 59),(R Z4155 u115 115),(R (R u27 Z1348 27) u59 59),(R (R u27 Z1348 27) u59 59)⟩,Z2034,Z2806⟩,⟨⟨Z854,Z3897,Z854,Z854⟩,Z1513,Z2304,(R u121 (R u107 Z3037 107) 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3096,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z866,Z3902,Z866,Z866⟩,(R u96 Z1519 96),(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u7 Z296 7),Z3331,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1022,Z3978,Z1022,Z1022⟩,Z1699,(R u57 Z2499 57)⟩,⟨⟨(R Z496 u43 43),Z3563,(R Z496 u43 43),(R Z496 u43 43)⟩,⟨Z1170,(R Z4057 u115 115),Z1170,Z1170⟩,Z1889,(R Z2725 u61 61)⟩,⟨⟨(R u70 Z670 70),Z3761,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R u27 Z1383 27),Z4160,(R u27 Z1383 27),(R u27 Z1383 27)⟩,(R Z2059 u112 112),Z2811⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R Z3205 u122 122) u125 125),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z896,(R Z3924 u112 112),Z896,Z896⟩,(R u96 Z1562 96),Z2343⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3386,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1056 u69 69),(R Z4000 u112 112),(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1736,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z565,Z3601,Z565,Z565⟩,⟨Z1216,Z4089,Z1216,Z1216⟩,(R u6 Z1924 6),(R Z2751 u125 125)⟩,⟨⟨(R u7 Z704 7),Z3805,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u96 Z1420 96),(R u44 Z2128 44),Z2836⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3245,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z950 u91 91) u115 115),Z3940,(R (R Z950 u91 91) u115 115),(R (R Z950 u91 91) u115 115)⟩,(R u96 Z1624 96),(R Z2379 u112 112)⟩,⟨⟨(R u65 Z396 65),Z3469,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1093 70),Z4016,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1800,(R Z2592 u122 122)⟩,⟨⟨(R Z601 u5 5),Z3651,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1274,Z4119,Z1274,Z1274⟩,(R u7 Z1965 7),Z2768⟩,⟨⟨(R Z760 u32 32),Z3840,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1459,(R (R u107 (R Z2218 u105 105) 107) u108 108),(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u96 Z3297 96),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z990,Z3962,Z990,Z990⟩,(R u1 Z1649 1),(R u107 Z2425 107)⟩,⟨⟨Z448,Z3509,Z448,Z448⟩,⟨(R u7 Z1127 7),Z4037,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1848,Z2692⟩,⟨⟨Z633,Z3706,Z633,Z633⟩,⟨(R Z1318 u122 122),(R Z4144 u112 112),(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u71 Z2002 71),Z2792⟩,⟨⟨(R u65 Z828 65),Z3877,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1490,Z2278,Z2911⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z3102 u108 108) u122 122),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z873,Z3906,Z873,Z873⟩,Z1525,Z2329⟩,⟨⟨(R u71 Z302 71),Z3341,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1032,Z3982,Z1032,Z1032⟩,Z1710,(R u57 Z2506 57)⟩,⟨⟨(R Z521 u91 91),Z3570,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨(R Z1189 u32 32),Z4061,(R Z1189 u32 32),(R Z1189 u32 32)⟩,(R Z1900 u69 69),Z2730⟩,⟨⟨(R u70 Z677 70),Z3775,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1390,Z4164,Z1390,Z1390⟩,(R u57 Z2072 57),Z2815⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z3209 u122 122) u125 125),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z902,(R Z3928 u115 115),Z902,Z902⟩,(R u96 Z1570 96),Z2351⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3412,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1065 6),(R Z4004 u115 115),(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1744,Z2568⟩,⟨⟨(R Z576 u108 108),Z3610,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨(R u57 Z1226 57),Z4106,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u70 Z1938 70),Z2755⟩,⟨⟨(R u71 Z720 71),Z3820,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1430,Z2161,Z2847⟩⟩,⟨⟨⟨Z187,Z3255,Z187,Z187⟩,⟨Z954,Z3944,Z954,Z954⟩,(R u96 Z1629 96),Z2385⟩,⟨⟨(R u65 Z408 65),Z3477,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1100 70),Z4023,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u44 Z1808 44),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z612,Z3665,Z612,Z612⟩,⟨(R Z1291 u58 58),(R Z4132 u112 112),(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u7 Z1973 7),Z2777⟩,⟨⟨Z792,Z3859,Z792,Z792⟩,Z1466,(R u44 Z2234 44),Z2893⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u96 Z3305 96),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z995,Z3966,Z995,Z995⟩,(R u1 Z1658 1),Z2437⟩,⟨⟨Z454,Z3517,Z454,Z454⟩,⟨(R u71 Z1142 71),(R Z4042 u115 115),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1852,(R Z2696 u115 115)⟩,⟨⟨(R u6 Z642 6),Z3725,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R u27 Z1327 27),Z4148,(R u27 Z1327 27),(R u27 Z1327 27)⟩,Z2011,Z2797⟩,⟨⟨(R u65 Z835 65),Z3881,(R u65 Z835 65),(R u65 Z835 65)⟩,(R Z1502 u32 32),Z2291,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z880,Z3912,Z880,Z880⟩,(R u27 Z1545 27),Z2333⟩,⟨⟨(R u71 Z310 71),Z3373,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1039,Z3988,Z1039,Z1039⟩,Z1721,(R u121 Z2523 121)⟩,⟨⟨(R u44 Z537 44),Z3577,(R u44 Z537 44),(R u44 Z537 44)⟩,⟨(R u96 Z1194 96),Z4081,(R u96 Z1194 96),(R u96 Z1194 96)⟩,(R u6 Z1909 6),Z2738⟩,⟨⟨(R u7 Z688 7),Z3783,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u96 Z1412 96),(R Z2086 u43 43),Z2820⟩⟩,⟨⟨⟨Z88,(R (R (R Z3232 u59 59) u61 61) u64 64),Z88,Z88⟩,⟨Z911,Z3932,Z911,Z911⟩,(R u96 Z1614 96),Z2362⟩,⟨⟨(R u1 Z373 1),Z3424,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1073 6),Z4008,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1752,Z2577⟩,⟨⟨Z580,Z3632,Z580,Z580⟩,⟨(R u57 Z1235 57),Z4110,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u70 Z1946 70),Z2759⟩,⟨⟨(R u71 Z727 71),Z3827,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1450 u61 61),(R (R (R Z2167 u105 105) u108 108) u122 122),(R Z2857 u115 115)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z3259 u125 125),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z974 u52 52),Z3948,(R Z974 u52 52),(R Z974 u52 52)⟩,(R u96 Z1635 96),Z2396⟩,⟨⟨Z424,Z3486,Z424,Z424⟩,⟨Z1110,Z4027,Z1110,Z1110⟩,Z1828,Z2684⟩,⟨⟨Z619,Z3675,Z619,Z619⟩,⟨(R Z1295 u58 58),Z4136,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u7 Z1978 7),Z2783⟩,⟨⟨(R u1 Z802 1),Z3863,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1477 u125 125),(R u44 Z2238 44),Z2900⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3318,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1000,Z3970,Z1000,Z1000⟩,(R u65 Z1676 65),(R u44 Z2446 44)⟩,⟨⟨Z463,Z3524,Z463,Z463⟩,⟨(R u71 Z1150 71),Z4046,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1874 u5 5),Z2704⟩,⟨⟨(R u6 Z650 6),Z3739,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R (R u27 Z1345 27) u59 59),Z4152,(R (R u27 Z1345 27) u59 59),(R (R u27 Z1345 27) u59 59)⟩,Z2025,Z2803⟩,⟨⟨Z846,Z3885,Z846,Z846⟩,(R u96 Z1510 96),(R Z2300 u61 61),(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z3184 u58 58) u64 64),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z889,Z3918,Z889,Z889⟩,Z1550,Z2337⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3380,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1048,Z3994,Z1048,Z1048⟩,Z1727,Z2541⟩,⟨⟨Z556,Z3591,Z556,Z556⟩,⟨Z1202,Z4085,Z1202,Z1202⟩,(R u6 Z1918 6),(R Z2747 u125 125)⟩,⟨⟨(R u7 Z697 7),Z3789,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1416,(R u44 Z2121 44),Z2829⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z3237 u59 59) u61 61),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z925,Z3936,Z925,Z925⟩,(R u96 Z1618 96),Z2374⟩,⟨⟨(R u1 Z383 1),Z3443,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1079,Z4012,Z1079,Z1079⟩,(R u107 Z1777 107),Z2586⟩,⟨⟨Z590,Z3641,Z590,Z590⟩,⟨(R u121 Z1260 121),(R Z4115 u112 112),(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u70 Z1951 70),Z2764⟩,⟨⟨Z735,Z3833,Z735,Z735⟩,(R Z1454 u61 61),(R u107 Z2214 107),(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3291,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z978,Z3956,Z978,Z978⟩,(R u96 Z1639 96),(R u107 Z2420 107)⟩,⟨⟨Z437,Z3495,Z437,Z437⟩,⟨(R u7 Z1120 7),Z4031,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1837,Z2688⟩,⟨⟨(R Z628 u69 69),Z3697,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1307,(R Z4140 u112 112),Z1307,Z1307⟩,(R u71 Z1994 71),Z2787⟩,⟨⟨Z814,Z3873,Z814,Z814⟩,Z1481,(R u44 Z2242 44),Z2907⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3323,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1004,Z3974,Z1004,Z1004⟩,(R Z1687 u105 105),(R u57 Z2490 57)⟩,⟨⟨Z472,Z3546,Z472,Z472⟩,⟨(R u71 Z1156 71),Z4052,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1881,Z2713⟩,⟨⟨(R u70 Z661 70),Z3757,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1375,(R Z4156 u115 115),Z1375,Z1375⟩,Z2038,Z2807⟩,⟨⟨Z856,Z3898,Z856,Z856⟩,Z1514,Z2306,Z3052⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2462268 ok2462268)
