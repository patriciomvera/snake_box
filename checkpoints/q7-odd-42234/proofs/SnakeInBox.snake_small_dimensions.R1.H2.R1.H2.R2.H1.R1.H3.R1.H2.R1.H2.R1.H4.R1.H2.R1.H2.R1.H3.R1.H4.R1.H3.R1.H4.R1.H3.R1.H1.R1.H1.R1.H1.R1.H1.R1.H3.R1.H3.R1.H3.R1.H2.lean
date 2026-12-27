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
private def s2461717 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 140204310388959) (lf 286725) (lf 286725)) (node (lf 8412526037914533249156) (lf 13422878792) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 17248542905) (lf 1827035)) (node (node (lf 385055) (lf 3277079) (lf 385055) (lf 385055)) (node (lf 4094042157) (lf 119858042454056) (lf 4094042157) (lf 4094042157)) (lf 13893165251) (lf 1062977070777794724)) (node (node (lf 2080579607) (lf 3424585) (lf 2080579607) (lf 2080579607)) (node (lf 3959840787) (lf 131957099724906) (lf 3959840787) (lf 3959840787)) (lf 15906480325) (lf 68726792429613)) (node (node (lf 4228112407) (lf 3473785) (lf 4228112407) (lf 4228112407)) (lf 11584825526706189451290) (lf 14966907031) (lf 141303419363561))) (node (node (node (lf 1089541) (lf 2105599) (lf 1089541) (lf 1089541)) (node (lf 95668720124038) (lf 16912539772) (lf 95668720124038) (lf 95668720124038)) (lf 1153025970829394080) (lf 17248805085)) (node (node (lf 270353) (lf 3408169) (lf 270353) (lf 270353)) (node (lf 8707709976289488486564) (lf 136351522422836) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 114912455614601) (lf 132506789159081)) (node (node (lf 101715631349909) (lf 3359067) (lf 101715631349909) (lf 101715631349909)) (lf 103915996995733) (lf 14027448519) (lf 139104396091565)) (node (node (lf 10805829789) (lf 3539327) (lf 10805829789) (lf 10805829789)) (lf 33539064504365) (lf 51133398278219) (lf 9445818464106941382832))) (node (node (node (lf 1630343) (lf 3260675) (lf 1630343) (lf 1630343)) (node (lf 6789194545579406164104) (lf 14630920282) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 15235342531) (lf 7181475939)) (node (node (lf 82814444134824463330082835) (lf 3424565) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11745452199) (lf 13422608456) (lf 11745452199) (lf 11745452199)) (lf 12175328519692063703115) (lf 13355938164705535279146)) (node (node (lf 120407194837147) (lf 3539301) (lf 120407194837147) (lf 120407194837147)) (lf 1396146674166186006) (lf 14027448525) (lf 69826572574767)) (node (node (lf 11208532131) (lf 13422362629) (lf 11208532131) (lf 11208532131)) (lf 139100906021037) (lf 120960977551514) (lf 136905775456441))) (node (node (node (lf 1286289) (lf 3293453) (lf 1286289) (lf 1286289)) (node (lf 102815948431523) (lf 98966247473176) (lf 102815948431523) (lf 102815948431523)) (lf 117111747322053) (lf 1603340847750594628)) (node (node (lf 83418980732527781374738436) (lf 3309885) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 132503030849705) (lf 128657491050586) (lf 132503030849705) (lf 132503030849705)) (lf 6241755211) (lf 1941613)) (node (node (lf 6241624093) (lf 3375473) (lf 6241624093) (lf 6241624093)) (lf 16711622837) (lf 5704933445) (lf 140203773485231)) (node (node (lf 55528894308389) (lf 16912449541) (lf 55528894308389) (lf 55528894308389)) (lf 8523341871) (lf 139103053766869) (lf 140754468831452)))) (node (node (node (node (lf 548883) (lf 1153061708850118846) (lf 548883) (lf 548883)) (node (lf 2751782947) (lf 14630838362) (lf 2751782947) (lf 2751782947)) (lf 12685090993) (lf 1827023)) (node (node (lf 1302673) (lf 3244315) (lf 1302673) (lf 1302673)) (node (lf 7315365933) (lf 131952670539816) (lf 7315365933) (lf 7315365933)) (lf 4899528773) (lf 1612349146651181094)) (node (node (lf 10671546515) (lf 3244363) (lf 10671546515) (lf 10671546515)) (node (lf 12550824099) (lf 136355548954736) (lf 12550824099) (lf 12550824099)) (lf 5436465227) (lf 139104396091627)) (node (node (lf 10805829783) (lf 3375485) (lf 10805829783) (lf 10805829783)) (lf 103916399648923) (lf 14899789974) (lf 141303419347177))) (node (node (node (lf 565253) (lf 17249050865) (lf 565253) (lf 565253)) (node (lf 10920724719606218145828) (lf 10201735192) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 4765294659) (lf 17248805025)) (node (node (lf 1319057) (lf 3162411) (lf 1319057) (lf 1319057)) (node (lf 4228259887) (lf 116560715481146) (lf 4228259887) (lf 4228259887)) (lf 1044949476249747652) (lf 1080992018976014504)) (node (node (lf 828746454143238280) (lf 3195229) (lf 828746454143238280) (lf 828746454143238280)) (lf 846777897163571364) (lf 14966972619) (lf 9298240007368016167084)) (node (node (lf 10805813401) (lf 139269) (lf 10805813401) (lf 10805813401)) (lf 68723570860061) (lf 12765570287955625001034) (lf 679987))) (node (node (node (lf 79791760605864921497911300) (lf 3416479) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8560118009301034123400) (lf 1187942) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 55531042021443) (lf 6913024067)) (node (node (lf 10403111059) (lf 3408183) (lf 10403111059) (lf 10403111059)) (node (lf 16040452263) (lf 138551887888456) (lf 16040452263) (lf 16040452263)) (lf 129206375243971) (lf 131407546245291)) (node (node (lf 102815008776339) (lf 3457383) (lf 102815008776339) (lf 102815008776339)) (lf 3825639465) (lf 14027432137) (lf 69826438324303)) (node (node (lf 12013854883) (lf 14630469637) (lf 12013854883) (lf 12013854883)) (lf 16980091061) (lf 68725718605909) (lf 140754200477880))) (node (node (node (lf 1417349) (lf 3244303) (lf 1417349) (lf 1417349)) (node (lf 129204361715875) (lf 119856968712216) (lf 129204361715875) (lf 129204361715875)) (lf 7822338331541218279556) (lf 130307766132963)) (node (node (lf 99516339626131) (lf 3350935) (lf 99516339626131) (lf 99516339626131)) (node (lf 16174686381) (lf 139652607492186) (lf 16174686381) (lf 16174686381)) (lf 7315529805) (lf 62129722712109)) (node (node (lf 14832345243) (lf 3482023) (lf 14832345243) (lf 14832345243)) (lf 12416524441) (lf 46734814781461) (lf 1144046262788145326)) (node (node (lf 95119098552483) (lf 139271) (lf 95119098552483) (lf 95119098552483)) (lf 12819325087) (lf 14832804045) (lf 139104060407996)))) (node (node (node (node (lf 1597573) (lf 141304359002353) (lf 1597573) (lf 1597573)) (node (lf 6912548903) (lf 1106022) (lf 6912548903) (lf 6912548903)) (lf 17248526513) (lf 14967070927)) (node (node (lf 1433735) (lf 3391779) (lf 1433735) (lf 1433735)) (node (lf 12684992683) (lf 102266661453876) (lf 12684992683) (lf 12684992683)) (lf 4899528713) (lf 136905372803301)) (node (node (lf 1677910037) (lf 3178833) (lf 1677910037) (lf 1677910037)) (node (lf 33538661834789) (lf 139654620758136) (lf 33538661834789) (lf 33538661834789)) (lf 5302214727) (lf 130307900350669)) (node (node (lf 12819095707) (lf 3473789) (lf 12819095707) (lf 12819095707)) (lf 105015911211163) (lf 8120868937) (lf 132507057660081))) (node (node (node (lf 1613957) (lf 17249018097) (lf 1613957) (lf 1613957)) (node (lf 10920724719606218129416) (lf 12080783412) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 5570617411) (lf 140752388325584)) (node (node (lf 1543675923) (lf 3522861) (lf 1543675923) (lf 1543675923)) (node (lf 7449468971) (lf 128655343566906) (lf 7449468971) (lf 7449468971)) (lf 1044949476249747592) (lf 61030211084363)) (node (node (lf 32437673631771) (lf 3277151) (lf 32437673631771) (lf 32437673631771)) (lf 846777897163456660) (lf 16040845519) (lf 9298240007367613317292)) (node (node (lf 1335331) (lf 10200743941) (lf 1335331) (lf 1335331)) (lf 11658900734477227884572) (lf 12765570287405265141786) (lf 1859763))) (node (node (node (lf 7379454313395251101828) (lf 3383707) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 58827831894059) (lf 16107315312) (lf 58827831894059) (lf 58827831894059)) (lf 97926090784102505085681668) (lf 15772459235)) (node (node (lf 1220629) (lf 3359035) (lf 1220629) (lf 1220629)) (node (lf 62125695688745) (lf 14227914836) (lf 62125695688745) (lf 62125695688745)) (lf 129207314800843) (lf 131407411765419)) (node (node (lf 837756402579759250) (lf 3441003) (lf 837756402579759250) (lf 837756402579759250)) (lf 8120639529) (lf 8855378520966094717072) (lf 110620845065368920025317422)) (node (node (lf 8338730055520019054755) (lf 835589) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 139100905971869) (lf 68725718556749) (lf 2072701))) (node (node (node (lf 1679533) (lf 3391763) (lf 1679533) (lf 1679533)) (node (lf 1053937981860438178) (lf 131951596797976) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 8412670172896167501956) (lf 125909316706469)) (node (node (lf 117108525703317) (lf 3195205) (lf 117108525703317) (lf 117108525703317)) (node (lf 434227) (lf 136354743648356) (lf 434227) (lf 434227)) (lf 14027432139) (lf 68726792478797)) (node (node (lf 12684861589) (lf 3473779) (lf 12684861589) (lf 12684861589)) (lf 1116994424494424216) (lf 12544200348022960848916) (lf 1657386792662171696)) (node (node (lf 125905692565667) (lf 10201653272) (lf 125905692565667) (lf 125905692565667)) (lf 140200551866543) (lf 16980353181) (lf 210015244632158)))) (node (node (node (node (lf 1335443) (lf 17249067257) (lf 1335443) (lf 1335443)) (node (lf 88859811084653856798556166) (lf 16107233392) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 17248428193) (lf 140202699612319)) (node (node (lf 1695919) (lf 3227941) (lf 1695919) (lf 1695919)) (node (lf 15906250925) (lf 125356405981236) (lf 15906250925) (lf 15906250925)) (lf 12101424440460528091144) (lf 136904835899561)) (node (node (lf 88520954929301) (lf 3375445) (lf 88520954929301) (lf 88520954929301)) (lf 11363464596172608782356) (lf 7449731143) (lf 139104396091621)) (node (node (lf 14966841503) (lf 3408255) (lf 14966841503) (lf 14966841503)) (lf 855787295844155546) (lf 1794139) (lf 9445818464107210014928))) (node (node (node (lf 581639) (lf 3187075) (lf 581639) (lf 581639)) (node (lf 128104984289445) (lf 13422960712) (lf 128104984289445) (lf 128104984289445)) (lf 13356277955) (lf 140752388227232)) (node (node (lf 1812127763) (lf 3309873) (lf 1812127763) (lf 1812127763)) (node (lf 11879702699) (lf 139650460008506) (lf 11879702699) (lf 11879702699)) (lf 58829979639883) (lf 61030076801067)) (node (node (lf 10404224882845128286226) (lf 3375461) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 4228276247) (lf 62127843418185) (lf 69826572574823)) (node (node (lf 6644080675) (lf 12080021509) (lf 6644080675) (lf 6644080675)) (lf 16980091067) (lf 122610245001371) (lf 2089207))) (node (node (node (lf 368669) (lf 3178765) (lf 368669) (lf 368669)) (node (lf 10994736881380318609451) (lf 16912621692) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 125907571876035) (lf 15772442787)) (node (node (lf 29139004497941) (lf 3522875) (lf 29139004497941) (lf 29139004497941)) (node (lf 11216124826914660876304) (lf 138552693194836) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 1053962173398221003) (lf 8781713157805590528170)) (node (node (lf 4093878299) (lf 3342701) (lf 4093878299) (lf 4093878299)) (lf 66524279119897) (lf 6107586627) (lf 132507192090799)) (node (node (lf 55528088969251) (lf 16107044869) (lf 55528088969251) (lf 55528088969251)) (lf 4228341791) (lf 14832853197) (lf 208915598639164))) (node (node (node (lf 647185) (lf 3227925) (lf 647185) (lf 647185)) (node (lf 3020251173) (lf 98967321215016) (lf 3020251173) (lf 3020251173)) (lf 12027628456416746422278) (lf 1062977070778040516)) (node (node (lf 7822122132367603810436) (lf 3211591) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 483379) (lf 16107044966) (lf 483379) (lf 483379)) (lf 14027432133) (lf 62129722662957)) (node (node (lf 1302559) (lf 3375481) (lf 1302559) (lf 1302559)) (lf 33539064487979) (lf 14295793812) (lf 132507192107241)) (node (node (lf 125906229469349) (lf 12080701492) (lf 125906229469349) (lf 125906229469349)) (lf 12819341473) (lf 1826911) (lf 1720444884026638398))))) (node (node (node (node (node (lf 548869) (lf 140204310388927) (lf 548869) (lf 548869)) (node (lf 8412526040113556504708) (lf 14227767303) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 12819243169) (lf 14967070927)) (node (node (lf 647199) (lf 3424537) (lf 647199) (lf 647199)) (node (lf 7315267629) (lf 125355600674856) (lf 7315267629) (lf 7315267629)) (lf 927851487757353094) (lf 61029808365607)) (node (node (lf 10256524826167014998022) (lf 3457353) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12550840499) (lf 136355146301546) (lf 12550840499) (lf 12550840499)) (lf 15906611405) (lf 110016382146554406048989228)) (node (node (lf 6375596055) (lf 3539321) (lf 6375596055) (lf 6375596055)) (lf 11584834533905444192282) (lf 16577716375) (lf 132507192074449))) (node (node (node (lf 73733) (lf 141304224751857) (lf 73733) (lf 73733)) (node (lf 1384489) (lf 17046683655) (lf 1384489) (lf 1384489)) (lf 1153025970560958624) (lf 14967087265)) (node (node (lf 401425) (lf 3424553) (lf 401425) (lf 401425)) (node (lf 1433647) (lf 138550545711156) (lf 1433647) (lf 1433647)) (lf 128107132035269) (lf 136904835670185)) (node (node (lf 6789122479188201341064) (lf 3391835) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 99517816152213) (lf 14966989007) (lf 139104127590605)) (node (node (lf 10805829785) (lf 1105925) (lf 10805829785) (lf 10805829785)) (lf 33539064504349) (lf 51133398278171) (lf 9445818463007429755056))) (node (node (node (lf 40134926082057) (lf 3293443) (lf 40134926082057) (lf 40134926082057)) (node (lf 8560118009301034123428) (lf 15301640209) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1017924579749298371) (lf 6778806339)) (node (node (lf 10134659219) (lf 3473717) (lf 10134659219) (lf 10134659219)) (node (lf 12819226795) (lf 128656283091016) (lf 12819226795) (lf 12819226795)) (lf 120410416455883) (lf 13355938164155175485482)) (node (node (lf 102814874558611) (lf 3359079) (lf 102814874558611) (lf 102814874558611)) (lf 1396149973103722518) (lf 14027448521) (lf 69826438324327)) (node (node (lf 11476967587) (lf 13422862408) (lf 11476967587) (lf 11476967587)) (lf 139100906021021) (lf 122060489179290) (lf 141303956185273))) (node (node (node (lf 1417361) (lf 3326221) (lf 1417361) (lf 1417361)) (node (lf 129204227498147) (lf 102264782405656) (lf 129204227498147) (lf 129204227498147)) (lf 125907840344261) (lf 1603340847750594596)) (node (node (lf 86321931657363) (lf 3162431) (lf 86321931657363) (lf 86321931657363)) (node (lf 16174686383) (lf 131956025983066) (lf 16174686383) (lf 16174686383)) (lf 7315497035) (lf 62129722712165)) (node (node (lf 10805813403) (lf 3408241) (lf 10805813403) (lf 10805813403)) (lf 101716973658265) (lf 5704933397) (lf 1144046262788374734)) (node (node (lf 55528894341157) (lf 16912523388) (lf 55528894341157) (lf 55528894341157)) (lf 8523341855) (lf 121510733455517) (lf 140754468831420)))) (node (node (node (node (lf 9518817198302440767492) (lf 1153061708849987774) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 56627600613411) (lf 15301640199) (lf 56627600613411) (lf 56627600613411)) (lf 12685090977) (lf 2089183)) (node (node (lf 1433745) (lf 3277083) (lf 1433745) (lf 1433745)) (node (lf 90673421238059478307651620) (lf 136350717116456) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 40136939708425) (lf 1612345298024710182)) (node (node (lf 711652314142883974) (lf 3293515) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12550824083) (lf 138554572243056) (lf 12550824083) (lf 12550824083)) (lf 5436465223) (lf 132507057873101)) (node (node (lf 12819112095) (lf 3391869) (lf 12819112095) (lf 12819112095)) (lf 103916399583387) (lf 16510599318) (lf 132507057856721))) (node (node (node (lf 1122437) (lf 17249050865) (lf 1122437) (lf 1122437)) (node (lf 10920688686960707141640) (lf 11274616849) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 5033730115) (lf 17248788689)) (node (node (lf 1450129) (lf 3195179) (lf 1450129) (lf 1450129)) (node (lf 7449485359) (lf 119859250413626) (lf 7449485359) (lf 7449485359)) (lf 936859236700815496) (lf 1117020815994978472)) (node (node (lf 828750302635278472) (lf 3277149) (lf 828750302635278472) (lf 828750302635278472)) (lf 846777897163571348) (lf 16040714443) (lf 8855504637150434525356)) (node (node (lf 10805813401) (lf 1187845) (lf 10805813401) (lf 10805813401)) (lf 68723570810925) (lf 12765570287955625000986) (lf 203416228479026))) (node (node (node (lf 110512261243017) (lf 3449251) (lf 110512261243017) (lf 110512261243017)) (node (lf 8560118009301034107016) (lf 15704342545) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 55530505183301) (lf 6913024035)) (node (node (lf 12013723795) (lf 3424567) (lf 12013723795) (lf 12013723795)) (node (lf 16040583343) (lf 139651399532616) (lf 16040583343) (lf 16040583343)) (lf 129207314784459) (lf 130307900137643)) (node (node (lf 120407194820755) (lf 3539303) (lf 120407194820755) (lf 120407194820755)) (lf 3825639449) (lf 132505178579145) (lf 69826438324271)) (node (node (lf 15235080355) (lf 14630821978) (lf 15235080355) (lf 15235080355)) (lf 16980091053) (lf 51133398294557) (lf 136905708339384))) (node (node (node (lf 1679493) (lf 3260687) (lf 1679493) (lf 1679493)) (node (lf 129205167055019) (lf 125354526933016) (lf 129205167055019) (lf 129205167055019)) (lf 8412634141899923931268) (lf 128108474425541)) (node (node (lf 117108525670547) (lf 3547567) (lf 117108525670547) (lf 117108525670547)) (node (lf 16174686377) (lf 15301656676) (lf 16174686377) (lf 16174686377)) (lf 6241755205) (lf 68726792478821)) (node (node (lf 10805813397) (lf 3359091) (lf 10805813397) (lf 10805813397)) (lf 16711622825) (lf 6241820741) (lf 1144045712696787118)) (node (node (lf 99517145063587) (lf 1187847) (lf 99517145063587) (lf 99517145063587)) (lf 17114325179) (lf 16980353237) (lf 1153060608667254972)))) (node (node (node (node (lf 1204359) (lf 17249067261) (lf 1204359) (lf 1204359)) (node (lf 56628003266595) (lf 15704342535) (lf 56628003266595) (lf 56628003266595)) (lf 17248526497) (lf 17114587355)) (node (node (lf 1695879) (lf 3457315) (lf 1695879) (lf 1695879)) (node (lf 15906218155) (lf 109963242962996) (lf 15906218155) (lf 15906218155)) (lf 5436416069) (lf 132506789388489)) (node (node (lf 3825410071) (lf 3211601) (lf 3825410071) (lf 3825410071)) (node (lf 33538661834773) (lf 139654889193596) (lf 33538661834773) (lf 33538661834773)) (lf 6375989323) (lf 130307900350637)) (node (node (lf 14966579355) (lf 3539325) (lf 14966579355) (lf 14966579355)) (lf 102816351084699) (lf 5704851481) (lf 141303419314385))) (node (node (node (lf 73735) (lf 2105593) (lf 73735) (lf 73735)) (node (lf 128104447402149) (lf 12482723857) (lf 128104447402149) (lf 128104447402149)) (lf 5570650179) (lf 122060556337312)) (node (node (lf 1812111379) (lf 3178801) (lf 1812111379) (lf 1812111379)) (node (lf 4228243495) (lf 131953878499386) (lf 4228243495) (lf 4228243495)) (lf 1044949476249731208) (lf 61030211084331)) (node (node (lf 50031738724379) (lf 3318163) (lf 50031738724379) (lf 50031738724379)) (lf 3825623079) (lf 8781650092566125297862) (lf 1957999)) (node (node (lf 2617548835) (lf 10201636888) (lf 2617548835) (lf 2617548835)) (lf 12685107381) (lf 122610379350219) (lf 16510632114))) (node (node (node (lf 237585) (lf 3178761) (lf 237585) (lf 237585)) (node (lf 58827831861283) (lf 16643981329) (lf 58827831861283) (lf 58827831861283)) (lf 97926681079912863791333380) (lf 15369789635)) (node (node (lf 29138736029715) (lf 3391803) (lf 29138736029715) (lf 29138736029715)) (node (lf 62125695672361) (lf 128657088397396) (lf 62125695672361) (lf 62125695672361)) (lf 129207314768067) (lf 129207851638955)) (node (node (lf 981871590655615122) (lf 3457387) (lf 981871590655615122) (lf 981871590655615122)) (lf 8120639513) (lf 6107603027) (lf 110621361574202983892762670)) (node (node (lf 1351717) (lf 1089638) (lf 1351717) (lf 1351717)) (lf 9298010295745849426076) (lf 68725718556701) (lf 68726792364093))) (node (node (node (lf 918828892453732484) (lf 3522835) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1053944579064422562) (lf 136349643374616) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 1630279) (lf 130307766132933)) (node (node (lf 117110136316053) (lf 3227973) (lf 117110136316053) (lf 117110136316053)) (node (lf 3959857203) (lf 138553766936676) (lf 3959857203) (lf 3959857203)) (lf 13758980293) (lf 68726792478765)) (node (node (lf 14832345237) (lf 3506547) (lf 14832345237) (lf 14832345237)) (lf 1531963) (lf 121510330671253) (lf 13577312605488510795824)) (node (node (lf 125906229436579) (lf 11274616839) (lf 125906229436579) (lf 125906229436579)) (lf 140200551866527) (lf 139103053717709) (lf 210015244632126)))) (node (node (node (node (lf 1597587) (lf 17249067257) (lf 1597587) (lf 1597587)) (node (lf 96218610196643) (lf 16643981319) (lf 96218610196643) (lf 96218610196643)) (lf 855787295642878112) (lf 17114587343)) (node (node (lf 927837191354318982) (lf 3309861) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12684992677) (lf 12080431156) (lf 12684992677) (lf 12684992677)) (lf 114912455614661) (lf 128108474212521)) (node (node (lf 84122774184073) (lf 3391829) (lf 84122774184073) (lf 84122774184073)) (lf 11363446580124630417428) (lf 7449862223) (lf 132507057823949)) (node (node (lf 8191210140627843104918) (lf 3441023) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 846779546229620890) (lf 52233044189267) (lf 9445818464107210014896))) (node (node (node (lf 1122439) (lf 3195139) (lf 1122439) (lf 1122439)) (node (lf 128105521160357) (lf 14227767313) (lf 128105521160357) (lf 128105521160357)) (lf 13624713411) (lf 140752254009504)) (node (node (lf 5570224147) (lf 3326257) (lf 5570224147) (lf 5570224147)) (node (lf 11879702695) (lf 116561655005256) (lf 11879702695) (lf 11879702695)) (lf 58829979607107) (lf 58830516477995)) (node (node (lf 10404368998033204142098) (lf 3391845) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 4228177943) (lf 12396576851988690042896) (lf 62129856897103)) (node (node (lf 2886000675) (lf 12080685108) (lf 2886000675) (lf 2886000675)) (lf 103916399665325) (lf 122060556427466) (lf 2039929))) (node (node (node (lf 630813) (lf 3195149) (lf 630813) (lf 630813)) (node (lf 96218878664867) (lf 17046683665) (lf 96218878664867) (lf 96218878664867)) (lf 117111747289283) (lf 1053967672365564066)) (node (node (lf 46732801155093) (lf 3178813) (lf 46732801155093) (lf 46732801155093)) (node (lf 97318524526761) (lf 139652204838996) (lf 97318524526761) (lf 97318524526761)) (lf 1679437) (lf 1071986469458493610)) (node (node (lf 6241361947) (lf 3285391) (lf 6241361947) (lf 6241361947)) (lf 66524279021593) (lf 6107586579) (lf 140203907735759)) (node (node (lf 55528894275619) (lf 16107217008) (lf 55528894275619) (lf 55528894275619)) (lf 8523341883) (lf 16980353243) (lf 1711436585126035516))) (node (node (node (lf 253959) (lf 3277077) (lf 253959) (lf 253959)) (node (lf 4094009387) (lf 102265856147496) (lf 4094009387) (lf 4094009387)) (lf 113812943986883) (lf 1062977070778040484)) (node (node (lf 7822230220957683957892) (lf 3227975) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 417827) (lf 16643981414) (lf 417827) (lf 417827)) (lf 14832771277) (lf 68727060930637)) (node (node (lf 2080595991) (lf 3408249) (lf 2080595991) (lf 2080595991)) (lf 34638576115755) (lf 120960574849172) (lf 141303419363565)) (node (node (lf 125906229502117) (lf 12482723847) (lf 125906229502117) (lf 125906229502117)) (lf 17248542909) (lf 69825364451407) (lf 141304358953199))))) (node (node (node (node (node (lf 286727) (lf 140203773386943) (lf 286727) (lf 286727)) (node (lf 8412526040113757855876) (lf 14228185172) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 17248542897) (lf 17114587355)) (node (node (lf 647215) (lf 3162395) (lf 647215) (lf 647215)) (node (lf 4094009381) (lf 11275124776) (lf 4094009381) (lf 4094009381)) (lf 1646665) (lf 56631493189671)) (node (node (lf 10268893331) (lf 3162443) (lf 10268893331) (lf 10268893331)) (node (lf 12148170915) (lf 138554169589866) (lf 12148170915) (lf 12148170915)) (lf 8707854109071898132676) (lf 110016824881924623630434348)) (node (node (lf 6375858207) (lf 3187075) (lf 6375858207) (lf 6375858207)) (lf 105016045559963) (lf 16577519767) (lf 132507192074417))) (node (node (node (lf 172037) (lf 17249050873) (lf 172037) (lf 172037)) (node (lf 26940786663461) (lf 17046757502) (lf 26940786663461) (lf 26940786663461)) (lf 1153024871049330848) (lf 17248805073)) (node (node (lf 663569) (lf 3457321) (lf 663569) (lf 663569)) (node (lf 3288719403) (lf 139650057355316) (lf 3288719403) (lf 3288719403)) (lf 128106595131529) (lf 1117024664621449416)) (node (node (lf 720660063086346376) (lf 3440987) (lf 720660063086346376) (lf 720660063086346376)) (lf 103916265447573) (lf 16040730831) (lf 139104127590573)) (node (node (lf 10805829785) (lf 1089543) (lf 10805829785) (lf 10805829785)) (lf 68723570860085) (lf 52232909905995) (lf 811091))) (node (node (node (lf 79790579942186610048679940) (lf 3326211) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8560081976655523119240) (lf 15302008932) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1613893) (lf 6778806307)) (node (node (lf 10403094675) (lf 3522869) (lf 10403094675) (lf 10403094675)) (node (lf 16040452267) (lf 131954818023496) (lf 16040452267) (lf 16040452267)) (lf 129206509478091) (lf 131407546245347)) (node (node (lf 120407060603027) (lf 3408231) (lf 120407060603027) (lf 120407060603027)) (lf 1396149972701069334) (lf 132505178595529) (lf 61030076833871)) (node (node (lf 15235063971) (lf 14227767301) (lf 15235063971) (lf 15235063971)) (lf 12685058221) (lf 1810525) (lf 140754200477928))) (node (node (node (lf 1679505) (lf 3162383) (lf 1679505) (lf 1679505)) (node (lf 129205167038635) (lf 109961363914776) (lf 129205167038635) (lf 129205167038635)) (lf 125908377215173) (lf 1603336999258325028)) (node (node (lf 99516071190675) (lf 3211583) (lf 99516071190675) (lf 99516071190675)) (node (lf 11879686313) (lf 136354072559706) (lf 11879686313) (lf 11879686313)) (lf 5436448837) (lf 68727060930667)) (node (node (lf 10537361557) (lf 3441009) (lf 10537361557) (lf 10537361557)) (lf 136901614280873) (lf 51132995625029) (lf 1144046262788374702)) (node (node (lf 88255274378863047984037892) (lf 17046683653) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 11732696719070832476190) (lf 139103053766861) (lf 140754468700348)))) (node (node (node (node (lf 1204357) (lf 1153061708313116862) (lf 1204357) (lf 1204357)) (node (lf 3154452519) (lf 15301927012) (lf 3154452519) (lf 3154452519)) (lf 17248526521) (lf 1826975)) (node (node (lf 1695889) (lf 3277089) (lf 1695889) (lf 1695889)) (node (lf 11879686315) (lf 138549740404776) (lf 11879686315) (lf 11879686315)) (lf 5436416071) (lf 1612349146650951718)) (node (node (lf 1253401) (lf 3342667) (lf 1253401) (lf 1253401)) (node (lf 837768498751226002) (lf 139654083887216) (lf 837768498751226002) (lf 837768498751226002)) (lf 6376005711) (lf 132507057873069)) (node (node (lf 14966595743) (lf 3416479) (lf 14966595743) (lf 14966595743)) (lf 105015911276715) (lf 16510402710) (lf 132507057856689))) (node (node (node (lf 1220741) (lf 2105597) (lf 1220741) (lf 1220741)) (node (lf 10920724715757726105608) (lf 11275477032) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 5570601027) (lf 14832771233)) (node (node (lf 1712273) (lf 3244331) (lf 1712273) (lf 1712273)) (node (lf 3154468903) (lf 125356808634426) (lf 3154468903) (lf 3154468903)) (lf 8560226109437932765320) (lf 1117024664621220008)) (node (node (lf 828750302635262088) (lf 3162463) (lf 828750302635262088) (lf 828750302635262088)) (lf 828761849185206420) (lf 14966972615) (lf 9298240007368015970476)) (node (node (lf 1319069) (lf 1089553) (lf 1319069) (lf 1319069)) (lf 68723570810909) (lf 12765570287955624935450) (lf 2023651))) (node (node (node (lf 6198790635083801870468) (lf 3482023) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1400875) (lf 15704662122) (lf 1400875) (lf 1400875)) (lf 55531042054213) (lf 7181459523)) (node (node (lf 12013756563) (lf 3473719) (lf 12013756563) (lf 12013756563)) (node (lf 8781505959783715651750) (lf 119860995244116) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 120410416439491) (lf 131407411962059)) (node (node (lf 120409073901723) (lf 3359083) (lf 120409073901723) (lf 120409073901723)) (lf 8120639541) (lf 16174948557) (lf 69826438291535)) (node (node (lf 12013887651) (lf 15301640197) (lf 12013887651) (lf 12013887651)) (lf 16980091037) (lf 68725718605901) (lf 1153058410315186360))) (node (node (node (lf 1417373) (lf 3293455) (lf 1417373) (lf 1417373)) (node (lf 129205167022243) (lf 10201382936) (lf 129205167022243) (lf 129205167022243)) (lf 8412670170696942895236) (lf 128108474425509)) (node (node (lf 117110136283283) (lf 3391811) (lf 117110136283283) (lf 117110136283283)) (node (lf 8855234388183685070992) (lf 128658162139236) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 7315497029) (lf 59930565189709)) (node (node (lf 12684894365) (lf 3391859) (lf 12684894365) (lf 12684894365)) (lf 16711622809) (lf 6241820693) (lf 1974385)) (node (node (lf 125905424130211) (lf 1187975) (lf 125905424130211) (lf 125905424130211)) (lf 17114325167) (lf 14832803997) (lf 2089087)))) (node (node (node (node (lf 1335431) (lf 17249067261) (lf 1335431) (lf 1335431)) (node (lf 6912532515) (lf 15704580202) (lf 6912532515) (lf 6912532515)) (lf 12416589985) (lf 14967070879)) (node (node (lf 1433759) (lf 3178789) (lf 1433759) (lf 1433759)) (node (lf 11879686309) (lf 116560312827956) (lf 11879686309) (lf 11879686309)) (lf 44535120437257) (lf 132506789388457)) (node (node (lf 3825410069) (lf 3244369) (lf 3825410069) (lf 3825410069)) (lf 33538930286629) (lf 7449731147) (lf 139104127639757)) (node (node (lf 12819095703) (lf 3359103) (lf 12819095703) (lf 12819095703)) (lf 855787295844221098) (lf 8120868889) (lf 141303419314353))) (node (node (node (lf 188423) (lf 2105585) (lf 188423) (lf 188423)) (node (lf 101716705222821) (lf 12483436602) (lf 101716705222821) (lf 101716705222821)) (lf 6644392003) (lf 140752388325536)) (node (node (lf 3422724115) (lf 3211569) (lf 3422724115) (lf 3422724115)) (node (lf 7449468967) (lf 136351925076026) (lf 7449468967) (lf 7449468967)) (lf 1663051) (lf 59930565173323)) (node (node (lf 50031738740763) (lf 3342687) (lf 50031738740763) (lf 50031738740763)) (lf 4228325415) (lf 1712209) (lf 62129856929895)) (node (node (lf 2885984291) (lf 11274616837) (lf 2885984291) (lf 2885984291)) (lf 12685107373) (lf 122610379350171) (lf 17114800375))) (node (node (node (lf 368657) (lf 3211529) (lf 368657) (lf 368657)) (node (lf 10994520702001000833058) (lf 16644186232) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 112713432342723) (lf 15369789603)) (node (node (lf 29139004465171) (lf 3440955) (lf 29139004465171) (lf 29139004465171)) (node (lf 11215841098488869093392) (lf 131955623329876) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 981897982156300482) (lf 1071986469458690250)) (node (node (lf 1286173) (lf 3539307) (lf 1286173) (lf 1286173)) (lf 31339638497305) (lf 5704933443) (lf 140203907735787)) (node (node (lf 24741763391523) (lf 15704342533) (lf 24741763391523) (lf 24741763391523)) (lf 1564735) (lf 12839352759550854397980) (lf 208915598770268))) (node (node (node (lf 253969) (lf 3178773) (lf 253969) (lf 253969)) (node (lf 1417261) (lf 138548666662936) (lf 1417261) (lf 1417261)) (lf 56629748359235) (lf 130307766132901)) (node (node (lf 117110136348821) (lf 3293509) (lf 117110136348821) (lf 117110136348821)) (node (lf 3557187619) (lf 139653278580836) (lf 3557187619) (lf 3557187619)) (lf 14832738507) (lf 68727060930661)) (node (node (lf 14832607389) (lf 3539315) (lf 14832607389) (lf 14832607389)) (lf 34638710399019) (lf 14765695172) (lf 1657386792661942320)) (node (node (lf 99517413531813) (lf 11275395112) (lf 99517413531813) (lf 99517413531813)) (lf 1144019321196232862) (lf 139103053717661) (lf 210015244501054)))) (node (node (node (node (lf 1597603) (lf 17249067249) (lf 1597603) (lf 1597603)) (node (lf 92370185240710) (lf 16644104312) (lf 92370185240710) (lf 92370185240710)) (lf 1153025970829459632) (lf 17114587295)) (node (node (lf 1187857) (lf 3227943) (lf 1187857) (lf 1187857)) (node (lf 15906218149) (lf 128654940913716) (lf 15906218149) (lf 15906218149)) (lf 128106595147973) (lf 136905372803273)) (node (node (lf 101715094462613) (lf 3424597) (lf 101715094462613) (lf 101715094462613)) (lf 11363464594523139899412) (lf 100949364644900102929465414) (lf 132507057823917)) (node (node (lf 1297054836638056464) (lf 3473791) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 855786745484361882) (lf 52233044189259) (lf 8892402629997261095088))) (node (node (node (lf 1237127) (lf 3219847) (lf 1237127) (lf 1237127)) (node (lf 128104447385737) (lf 14228267092) (lf 128104447385737) (lf 128104447385737)) (lf 15235326147) (lf 1859683)) (node (node (lf 3422773267) (lf 3375413) (lf 3422773267) (lf 3422773267)) (node (lf 12819243183) (lf 119860189937736) (lf 12819243183) (lf 12819243183)) (lf 12175256455500821782594) (lf 13355938164705535475786)) (node (node (lf 10404369013426501156891) (lf 3424613) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 1396149973103820838) (lf 12396716465226540220432) (lf 62129856897071)) (node (node (lf 6644129827) (lf 12482723845) (lf 6644129827) (lf 6644129827)) (lf 103916399665309) (lf 122060556427418) (lf 25233924152))) (node (node (node (lf 630829) (lf 3244301) (lf 630829) (lf 630829)) (node (lf 102816082665643) (lf 17046839422) (lf 102816082665643) (lf 102816082665643)) (lf 125907840311491) (lf 1876069)) (node (node (lf 46732801187861) (lf 3195197) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879702701) (lf 125358956118106) (lf 11879702701) (lf 11879702701)) (lf 5436448843) (lf 1062978719843958954)) (node (node (lf 4093878293) (lf 3309935) (lf 4093878293) (lf 4093878293)) (lf 12416622761) (lf 1744981) (lf 140203907735727)) (node (node (lf 29140078370853) (lf 16643981317) (lf 29140078370853) (lf 29140078370853)) (lf 69823216705583) (lf 14832853149) (lf 141304224653533))) (node (node (node (lf 385031) (lf 3211543) (lf 385031) (lf 385031)) (node (lf 7315234859) (lf 109962437656616) (lf 7315234859) (lf 7315234859)) (lf 13490512067) (lf 1044961022799544484)) (node (node (lf 1237015) (lf 3342663) (lf 1237015) (lf 1237015)) (node (lf 417811) (lf 16912449638) (lf 417811) (lf 417811)) (lf 15906513101) (lf 68727060930605)) (node (node (lf 4228112411) (lf 3424633) (lf 4228112411) (lf 4228112411)) (lf 11584834534455804051498) (lf 120960574849172) (lf 132507192107217)) (node (node (lf 6641602578041397330052) (lf 12483354682) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 12819308721) (lf 69825364451359) (lf 141304358887647))))) (node (node (node (node (node (lf 286739) (lf 1153061708850118878) (lf 286739) (lf 286739)) (node (lf 1368103) (lf 14630469639) (lf 1368103) (lf 1368103)) (lf 17248542881) (lf 14967070879)) (node (node (lf 9961593105864873607174) (lf 3195163) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 7315234853) (lf 128654135607336) (lf 7315234853) (lf 7315234853)) (lf 44535120453701) (lf 1612349146651181126)) (node (node (lf 10671562903) (lf 3195211) (lf 10671562903) (lf 10671562903)) (node (lf 12148170899) (lf 139653681234026) (lf 12148170899) (lf 12148170899)) (lf 1695823) (lf 132507057873125)) (node (node (lf 10805829787) (lf 3219847) (lf 10805829787) (lf 10805829787)) (lf 103916399648939) (lf 16510599366) (lf 132507191877809))) (node (node (node (lf 303109) (lf 17249050873) (lf 303109) (lf 303109)) (node (lf 31339370061863) (lf 10200743953) (lf 31339370061863) (lf 31339370061863)) (lf 1597507) (lf 14966988961)) (node (node (lf 1187977) (lf 3522857) (lf 1187977) (lf 1187977)) (node (lf 3288719399) (lf 109963645616186) (lf 3288719399) (lf 3288719399)) (lf 128107132035209) (lf 1117024664621449384)) (node (node (lf 828750302635278484) (lf 3490139) (lf 828750302635278484) (lf 828750302635278484)) (lf 103915996881045) (lf 13893198023) (lf 9298240007368016167116)) (node (node (lf 1319071) (lf 1106053) (lf 1319071) (lf 1319071)) (lf 68723570860077) (lf 52232909905947) (lf 811059))) (node (node (node (lf 79791760533807327459983364) (lf 3350935) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8560118005452542083208) (lf 835601) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 55530236715075) (lf 7181492323)) (node (node (lf 12013707411) (lf 3359031) (lf 12013707411) (lf 12013707411)) (node (lf 12819226791) (lf 136352864600136) (lf 12819226791) (lf 12819226791)) (lf 120410282221763) (lf 131407546245323)) (node (node (lf 120409073885339) (lf 3424615) (lf 120409073885339) (lf 120409073885339)) (lf 1515577) (lf 16174948559) (lf 61030076833839)) (node (node (lf 11476983971) (lf 14228168788) (lf 11476983971) (lf 11476983971)) (lf 12685058205) (lf 51133398294605) (lf 1153058410315186360))) (node (node (node (lf 1286277) (lf 3211535) (lf 1286277) (lf 1286277)) (node (lf 102816082649251) (lf 116558433779736) (lf 102816082649251) (lf 102816082649251)) (lf 125908377247941) (lf 1603340847750348836)) (node (node (lf 117108257235091) (lf 3277119) (lf 117108257235091) (lf 117108257235091)) (node (lf 132503030833321) (lf 138553095848026) (lf 132503030833321) (lf 132503030833321)) (lf 6241787981) (lf 62129722712141)) (node (node (lf 12684861595) (lf 3457393) (lf 12684861595) (lf 12684861595)) (lf 136901614280857) (lf 51132995624981) (lf 1080995317913600174)) (node (node (lf 88255274414894044026257412) (lf 17046741118) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 12819325103) (lf 139103053766813) (lf 1153060608667254972)))) (node (node (node (node (lf 1335429) (lf 1148553160883421374) (lf 1335429) (lf 1335429)) (node (lf 56628003282983) (lf 835591) (lf 56628003282983) (lf 56628003282983)) (lf 12685025441) (lf 17114587343)) (node (node (lf 1302663) (lf 3359011) (lf 1302663) (lf 1302663)) (node (lf 11611234469) (lf 139649252048936) (lf 11611234469) (lf 11611234469)) (lf 44535120453641) (lf 13208364209366475784230)) (node (node (lf 13745439023113) (lf 3359055) (lf 13745439023113) (lf 13745439023113)) (node (lf 1482805) (lf 138555109113976) (lf 1482805) (lf 1482805)) (lf 7449747535) (lf 139104127639781)) (node (node (lf 10671579287) (lf 3441021) (lf 10671579287) (lf 10671579287)) (lf 105015911276699) (lf 135254830006422) (lf 141303419347153))) (node (node (node (lf 1351813) (lf 17249018097) (lf 1351813) (lf 1351813)) (node (lf 10920724719606218145800) (lf 12080021521) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 5033746499) (lf 17248788641)) (node (node (lf 1204243) (lf 3309867) (lf 1204243) (lf 1204243)) (node (lf 4228243499) (lf 12483084346) (lf 4228243499) (lf 4228243499)) (lf 1044945627757707400) (lf 1925227)) (node (node (lf 1269787) (lf 3211615) (lf 1269787) (lf 1269787)) (lf 846776247694688404) (lf 16040714439) (lf 9298226494919463764140)) (node (node (lf 1319065) (lf 1187973) (lf 1319065) (lf 1319065)) (lf 11658617006051033448476) (lf 12765561280206010400794) (lf 2023603))) (node (node (node (lf 7379382255801213173892) (lf 3547567) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 58827831877675) (lf 16107044881) (lf 58827831877675) (lf 58827831877675)) (lf 55531042086981) (lf 7181459491)) (node (node (lf 801725406134829203) (lf 3522871) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 1450033) (lf 125358553464916) (lf 1450033) (lf 1450033)) (lf 129206509461699) (lf 131407411962027)) (node (node (lf 120409073868947) (lf 3391851) (lf 120409073868947) (lf 120409073868947)) (lf 3825541145) (lf 16174948553) (lf 69826438291503)) (node (node (lf 15235113123) (lf 15301910628) (lf 15235113123) (lf 15235113123)) (lf 139100905971885) (lf 68725718605853) (lf 140754200363192))) (node (node (node (lf 1679517) (lf 3326223) (lf 1679517) (lf 1679517)) (node (lf 837765199746654370) (lf 128653061865496) (lf 837765199746654370) (lf 837765199746654370)) (lf 8412670172895966150788) (lf 130307497681093)) (node (node (lf 99516339658901) (lf 3178821) (lf 99516339658901) (lf 99516339658901)) (node (lf 1466419) (lf 131956697071716) (lf 1466419) (lf 1466419)) (lf 7315628109) (lf 59930565189677)) (node (node (lf 14832378013) (lf 3424627) (lf 14832378013) (lf 14832378013)) (lf 136901614182553) (lf 5704818709) (lf 1657386792662171728)) (node (node (lf 99517413499043) (lf 10200743943) (lf 99517413499043) (lf 99517413499043)) (lf 17114325151) (lf 16980353229) (lf 69826438225983)))) (node (node (node (node (lf 1597575) (lf 141304358969585) (lf 1597575) (lf 1597575)) (node (lf 6912598055) (lf 16107044871) (lf 6912598055) (lf 6912598055)) (lf 17248493745) (lf 140202699612367)) (node (node (lf 1695903) (lf 3195173) (lf 1695903) (lf 1695903)) (node (lf 12685025453) (lf 119858847760436) (lf 12685025453) (lf 12685025453)) (lf 4899512329) (lf 136904835899593)) (node (node (lf 84626873552489231146975240) (lf 3342673) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 11363464596172608782372) (lf 6375989319) (lf 139104127639725)) (node (node (lf 14966579351) (lf 3383707) (lf 14966579351) (lf 14966579351)) (lf 855787295844221082) (lf 8120770585) (lf 132506789224625))) (node (node (node (lf 319495) (lf 3162371) (lf 319495) (lf 319495)) (node (lf 97318121808009) (lf 13422362641) (lf 97318121808009) (lf 97318121808009)) (lf 97322144410151951708749891) (lf 1153043565163184288)) (node (node (lf 5570207763) (lf 3244337) (lf 5570207763) (lf 5570207763)) (node (lf 7449600047) (lf 138550948364346) (lf 7449600047) (lf 7449600047)) (lf 58829979623499) (lf 59930565173291)) (node (node (lf 50031738707987) (lf 3514795) (lf 50031738707987) (lf 50031738707987)) (lf 4228276263) (lf 62127843434569) (lf 69826572574827)) (node (node (lf 3422855203) (lf 11275378728) (lf 3422855203) (lf 3422855203)) (lf 12685107357) (lf 121510733373595) (lf 2040055))) (node (node (node (lf 630801) (lf 3227913) (lf 630801) (lf 630801)) (node (lf 10994736874783114616866) (lf 16912449553) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 117111478853827) (lf 15772442819)) (node (node (lf 46732801122323) (lf 3506491) (lf 46732801122323) (lf 46732801122323)) (node (lf 11216124826914795126800) (lf 136353669906516) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 1053955576194228418) (lf 1071986469458690218)) (node (node (lf 1946378261) (lf 3309933) (lf 1946378261) (lf 1946378261)) (lf 66524279119913) (lf 5704933395) (lf 132507192090831)) (node (node (lf 29139809902627) (lf 15704563818) (lf 29139809902627) (lf 29139809902627)) (lf 4228341807) (lf 14832853205) (lf 208915598770236))) (node (node (node (lf 385041) (lf 3195157) (lf 385041) (lf 385041)) (node (lf 3288703019) (lf 139648178307096) (lf 3288703019) (lf 3288703019)) (lf 56630151028807) (lf 128108474179749)) (node (node (lf 6641530511650192507012) (lf 3162439) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3557187603) (lf 15704342630) (lf 3557187603) (lf 3557187603)) (lf 15906480331) (lf 62129722662989)) (node (node (lf 8117414157133615939732) (lf 3252619) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 34638710399003) (lf 14765695124) (lf 1657386792527724592)) (node (node (lf 125905692598437) (lf 12080021511) (lf 125905692598437) (lf 125905692598437)) (lf 12819341497) (lf 9298154428528259072156) (lf 1720444884026638398)))) (node (node (node (node (lf 873787397950718084) (lf 17249067249) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 95668787273862) (lf 16912449543) (lf 95668787273862) (lf 95668787273862)) (lf 1153025970829459616) (lf 14967087313)) (node (node (lf 139273) (lf 3375401) (lf 139273) (lf 139273)) (node (lf 15906349229) (lf 131953475846196) (lf 15906349229) (lf 15906349229)) (lf 128107132035271) (lf 136905372803241)) (node (node (lf 88520954912905) (lf 3473749) (lf 88520954912905) (lf 88520954912905)) (lf 11363464596172608667668) (lf 14027448523) (lf 139104396091597)) (node (node (lf 10805829789) (lf 3506559) (lf 10805829789) (lf 10805829789)) (lf 1548349) (lf 52233044189211) (lf 9445818464107209818288))) (node (node (node (lf 1368199) (lf 3227907) (lf 1368199) (lf 1368199)) (node (lf 128104984289417) (lf 14630469649) (lf 128104984289417) (lf 128104984289417)) (lf 13624729795) (lf 6913040483)) (node (node (lf 5570256915) (lf 3391797) (lf 5570256915) (lf 5570256915)) (node (lf 16040468655) (lf 125357748158536) (lf 16040468655) (lf 16040468655)) (lf 12175328513094859710530) (lf 13355938164705535475754)) (node (node (lf 102815008792731) (lf 3457381) (lf 102815008792731) (lf 102815008792731)) (lf 1396149973103820822) (lf 114912858317001) (lf 69826572574799)) (node (node (lf 87650737709102135901454371) (lf 12483338298) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 139100906021045) (lf 999920078253801626) (lf 141303956300009))) (node (node (node (lf 9887797121271134814212) (lf 3260685) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 129204361732267) (lf 92369177608216) (lf 129204361732267) (lf 129204361732267)) (lf 125908377182403) (lf 59930162520101)) (node (node (lf 83417800140907063963435012) (lf 3277117) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11879702697) (lf 14630568026) (lf 11879702697) (lf 11879702697)) (lf 5167996997) (lf 1071985919098699946)) (node (node (lf 6241361941) (lf 3342703) (lf 6241361941) (lf 6241361941)) (lf 12416622745) (lf 6241820755) (lf 140203773485263)) (node (node (lf 55528357437477) (lf 16644087928) (lf 55528357437477) (lf 55528357437477)) (lf 69823216705567) (lf 121510733455565) (lf 139104127525053))) (node (node (node (lf 647175) (lf 3227927) (lf 647175) (lf 647175)) (node (lf 3288703013) (lf 116559507521576) (lf 3288703013) (lf 3288703013)) (lf 13893181639) (lf 1062975421309026468)) (node (node (lf 1677910035) (lf 3375433) (lf 1677910035) (lf 1677910035)) (node (lf 3959840803) (lf 17046683750) (lf 3959840803) (lf 3959840803)) (lf 14832738501) (lf 68726792429645)) (node (node (lf 6375596059) (lf 3449251) (lf 6375596059) (lf 6375596059)) (lf 11584834534455804051482) (lf 16577716423) (lf 132507192107185)) (node (node (lf 8412490009117514285188) (lf 13422362631) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 12819308705) (lf 1576312102422429726) (lf 141304358887615))))))
set_option maxRecDepth 524288 in
private def p2461717 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x945ce89d105e20c6c45f88c310922134450893f0f9e31a44e6869918f226d25cec027004a0dbc4da82f1063622fc42488a1004e008c5ce433b81fa27743db858b0bf231ec63a89b90f96009c012802305e20c6c45e88bf103620c4428884913ca27645f28995114226d43fa833b045931f64cb893898f7044c1b689b098f3009c011821104592e765ce822c98eb1edc08989b106ce20cc3e44be58d3231d44e689d1067618fc39c8be518d131de5cb893898eb1a644e689d118d21ce449f87f3109a2672473c86b12b6239a639c5350c6d31c63d681f90d2a19ea46ec98711b9314632887b298931944383867a988314346284c3b86ba304a61bc35d17b924b64c2892c98670c0c1d9832890df0d74175841a908f021c423886e98430e941bf4c1f8f621b5a5ddc14f0b852c564e88c691399268e3db87c8914f0bc418d43398872120a089c11301fa2eec4ee85950b2e2fe44e289c113ca30cc45389a30f5a274419d8339184621444a18995162a276439c8c20962b009c01280230f7a25ec4c08849109a22fc49d88a5063631a411689b9139a26d43498b1498231c6c03949a39356268c07e858b0b1a14b4306809b13a217e42398c1113b2153c171833b184621444a189950fe21ccc3d086930d1618fc4e648a7986603f45fc89e50b2e270408989d1183e009c0118c250fe631043de89b5114e260a60fc11301fa307a619c0fd17f22794089883513b2304461b89d106761ef439c897910a2250c4ca8c218d1a1fc42398c158bf21622608cc151891229e116884f909e229a5ddc11301fa1edc6108c4d13720bc4619833b1822228442488bf177530ce07e81131842307c61d4c218f6e206c4188c3313ca27644e0858d0b16274423985f90e721fc44cd884b128e30843464c6f8e9a1fc2451c97f114531b65e4893898d7231c428889f045931a601480271779319e232867898cb1c6c3d14c638e3e30f2630cb1d1181317e39c8c5d8c7e1a1a62dc63f0d15316631f87390d11315e61f88a098ab0b1c04d4c538d221f12628c50f0fe1313e46d83b098231edc01380230f920dac6084c4d86c21f225ebcbd70f79312e4c688be9893162c623c5f9188b30943f84c438c02162a5ddc027004a2eec3e44c1f983e2fe44f24c1f983e27742cb89c113a208444da8c2718831ccc39c89d90a9e1a8417587a0983f1edc3e4836b183d30fe4c6893a987b1c840394c3b804e008c3db87c906c20dac4dc89b505e208b419e8b37113d30864e88211136a30841b587ca98731edc2c54c378f6e27444ee883513b22f363de8739179930d65d687f29867165c618c83313b930be34e87c48d1f1d0c3474c2d8bd230ae230857497bf1edc5ef4c29909625f2442c9851109309e3f98c25932a2144611c9790f79307e60f89d0984327443518c1f842226d260ec84b12fa1ef260dc7f50a361fca60cc61b0135221e4c38886982f1bd45c84c158e722742609c2eb0845304611689b4981f265442889610ee130365b4868a981707e434d867a981326045b48688980f119c0394c05909a2292601c7ab117a265c4b54c018c2213442e14bff8c0216f25fec45b0ae92fee392807297f31ee45ef4bf786d61f1a5fac851132a1fc25f9c5f30fc12fc64bd8bef931a262a5f6c7b717d720cc3e24be9966e22f25f3c3eb16512f9649d868917c721244a24be18bf2162a5efc60b0b152f76175842497b7175c2de48c5909e23125ecc3cb00e52f5e4bd898d117e0c6a5eac8270f91246e4c6891a97a718fc18d866517a32d644614bcf86ba07e41214bcd8fe62f2e4bc8bc9932e26525e3cb9712f12f163ba8bc392fa25fc4b24bc18c26163a5dfc4770d0d2ef631f8664913b25dc44e4bbb86c20c6c4dc4bb986fa234642888d0976f20543f04bb585e62ece013802506352ec623284b2975f1c3c3f14bad92fe266a5d5c60d0c712ea643488fb92ee23ea5d3c6470f552e96410860b0c712dbe5b788be97470f242124ba1905e1f125cfc3c90fc52e7610889d097370bcc1d28316973322f45cbc99712852e5627f8072972711343324b918c7e198a5c7c7b510321f225c6c6fb0dfa017a5c5c5530f552dd627a8b7497130a9412a4b878cfa19ec280871d00e52dee2978b7a970b09b436f4b838c821b8c35f4b818c821bac35e4b7f93122df64cb894c96f70b2c04d4b79828e053c0a68b79003e098413380730986026a5bcc147029a131c266807304ba026a5bbc997113d2dd627b87e096e70e242de4b7192762dbe4c6897a96db0cf43448b6b919a2da64b4894896cf0c5c5b2c1d30cfd2d8e3dc83f30c3a203a5b0c0d106352d7e0a785bc96bb0fa41cb4b5b8cc22d66426893e96af084419e4b559076002a5a9c5e500e52d461e18b2e969f0c24185801e969b1b5c36f829f09ee01ca5a5c8671693017c5a3c83d10b52d1639a8688968720e406b8b41906e002a59fc65709a61b7259ec6570cb2007a59dc00b00be20dc4c2885896730cf44bc8b37932e231a59ac0870a762cc65988864966712f429d8905166326144884b2f8e2e1c540394b2d89a22cae30b85ba96530c0c1d98396964f0f6c3f9447b88f613342214b25842a085c591c00b010e20ec4c388669643219c0434b1f8faa2c76425898e96371eac3de896b132e25e258cc43d08761b5258bc0f30af12c5623281f90cf9) (q (ReplayFast.packedGroup 6 0x2ec46cd857301e619fc51481d303f228b410880430459366e2bc8677065d2ec652489af13da2ec433c867b0b12117c0e981f903e628b400f8211020a08b40218a289aef29542c3858b1aee10e423e8579147203cc2cb8a289aef27b4046848308ca35dc2bc4d99815a02a46cbc8330c712ec64f6808d17620ce433c4d95905a364e4258d91815a02a431c4d8f933a1dd46c6c96912cd362e41287c49b131f241fb880a9b0f1ee42c34d858d26319a6c1c7b9100d36063718d009aff1a4c3d1486990d2021a6bec96912921a1a6bdc7330f3d35e6695833e9aef02244f680f301da042a6bac6e50fa933fe00d814f19fd35ce3dc87b296ff2dfc35f4d71863603442bc4d6f88ae1a926b6c6f50cc135ae3dc858a9ad31b8433d4d538b8a1f626a7c3a50fb12ec605680a717612e8e34f87c490a3250c42889890fa92dde1088340909321244c587d492d71eac1168b7712d5212e310884b1746268c52a4ba38c42182c6a98a5914ba2e8c2fc85c51abe353a425c6210c16354c52c8a5d174617e42e283471096353c52a4b1f8f7a1bd458f4d4f815602a46118851132a1fd41ea8421073e232e60e87d890971edc3e288cb0b1a11cc4258a450d221a645288a49145a1ce410887f11a4a1a32425c84b1ad20d84518484b932a266c428884b1312251c3ea86f514a21a7c5168a491a4f18fc67448cb8f6e1f141a380fd11962914693836d1a9d349e34e8a5114921bd439c87d51a4e2e5c4c448cb8d221a645288a49145a1ce410887f11336212c465894706821e9c3444d6985e20d1c05580a90fea0f54210836b073e28b43ec81e11326231418b4d678ede35964ca8d63932e25826b0c303072d357e05480a7068e0d341a98a3114523576079812c9ab721343ec4d598faa355e42687f09aab2c7c3de4c1d983a263a6a9c5eb1745354639a86470d0d2e1632c8b849a9f02244f68065135e042c00d80c308d615e26a6c6e10fc5352e1ea88089a9311cc6854d4381a2350a6a3c0ed065d35160798a289a8711142bc4d4183c22e4263ecc7d118d34fe22284aa9747182c5d146cf8d9e0e7269ec7b70f8934ee52e85f91a3934e64a3884b13361fc269bc851132a347668e87f09a6b1da436a4d338dc219825d4c4791752021a697c0db0635349e34b86a3148a28b431f8d1784221a225d1ca5d147a18843008a410aa62e8c52a87b70f921f146268a311a5e345c516836f0d46349c5144d179492291431f81e11a66294434e8a391726345c49c4d339492291431f87391a630bc45f1c2110f561a245f1896c9a5f1a5c51c836d0b2628a2696c33d1a57266c694c97f1195349e2c98a389a4b266c691c97f128d34660f0831717a22e4a5d1ca5d0c02290451e85530c4234642fc85c5174628c41788d2312f22144490896b132a16a43d584b5149218f431f8647148a293438787e30daa0ee43998a3507b61fe2691cba3146234861a687bc9a3f1eac4b58851117a24e418d856f0cc9347639c8a489747188468c8a5d174617e405580a9184621444ca87f507aa0f242104ba3815602a41a38ba29a3716545144d1980ca018430085f699c3338419e896d131a232268bc2f11a2b21444b587aa9a2704ac5144d11873e1f62687c1e1177934361fb87c89a171ccc3434be997d20cfa684c7370fe133e632086e319f1341e1b287c69a0b2dc43314d038bb61f9267cc73719f21fc2680c6410cc533fe26b85c299fb20443f14bc18f722f0267dc65b0f6533e64ca885119ef24e43314cf58e861a1a679cb1d19c908961128770963b2c7449e4cf18e861a22677c44b0cc133b637587da99d720a43f54ce984221a2a673c6410dda113c3304ce58dd61f5a671c7b50f65338617c87aa99bf0e7c1944cdd815a02ac37086eb0f4620ac52c4cdb8c822d5637186609077261c41d483d907a11245aa4b4b9696021a66cc2f1067d335e06c831890b3216402f4cd58bf21fe2669c79d14a12c7e58f897c99a311343304b4187aa0e5241cc8391681333e1ea839f0841333637587d49997036c18c4cc98cc22c7c49e4cc7810e1d44436893312b933162e685cf00bd330e12782530b5616a40998137097612dc59d4b3397a2198a4a6c6410dd6198449c893b127a2144424884b129a258c4c78b810ede1f542708509166524164c28904998310ec279846e97e720ac65f8bd90e3e2fca65fc7e50fc617d46314cbd8c7e2bea65dc7d9131232e64288995164d32de1cf842498cb15346324cb58196042a5ecc3cd17b132ce27e84f90cf132be6578cb18bde1c8c3f04caf97f632aa656c1ad0be218d2655c7e10fc617c45ec4ca996ea1352653c80710160fbc5bd4ca58a0601cc2f8872e994713fc2344ca189fe11ba64ecc990e461c9464e4c9f99321c8438f8c9d96a601cc64dc3cd0fc932663f087e307962d4a64bc189032a10825a9c5e716a532563ed898910a225344b586bd0b4a1eaa649c75b0a8a1e82648c369191f06bc0954c8d87920caa645c6090c6132260f9801e990f26043de4c85835e2f7261ec16f0a0630f2641c4590cf932063d182bf0f3131fe10d8246920725a44814c7598ea22fa63dc9d50dd6273263cc29b00e531d64248c3192f61ef25f2c3670f910cee4ee833b18622e763db83470f9126c61608220927f1f54426cbc913110cee4ee833b18ea26e408989b1004e) (ReplayFast.packedGroup 6 0x38561dc841f128606240854e138dea1dc43eb82cf073e10725bcc6d9159e382456d88f715ae271c083804b1c262b645bc8ad505d61a8420e824b04920ecc1da81c10405384e0258a05147a271c1dc841d083e0b7c17281a9013601cc23f853f0956115465085010fcd2de639c86f51c061ef41a681af152a0ecc20f46d9959e23dc70486d916f2383e41a8ad49c1b0c5c0e982429b3f06242098da096f32b5c56d8a6706a61ef44be897f133626044b4894912f626344b6898b0c7e281451e89c70e72316462f87f3066e11cc4168ad90dea2c7c3eb88ef0f561fc42e2859b073e1ebc2c18acd072a0e5c5bc85ba92870c2c6cf48ef8fe217e42c346d9959e382456d863f140a271c025810511de2b5417586a1049609240e982070382007c110847d05820b2425784b1088a330421e878f0cca1b6449c8ad3132e1d0c4a1868891df012c56788f71c12121470687af11de37d64168ad891df2b6c39c8ad70c7e28144e28a030dea23bc70181af0fe61ef419a8c1118b20b7c2088df5072a071c1104e0d9c122b6c47b8ad7159e28144e38e0d1c1e2d3c708c47d0b0d383e59e8ace9bef06a40964b3d820a281451e89c7167a37da706c739020a281451e89c70bf21fc46fb899b167a25fc181897d1c17348454a4e098f722084703c60b1015380e31f897b130226344b4893b12ce252433187710d12074c7014e058c26203a701c2cf040e09026f8c34d152923de3db8df091df1ce431f899b133a38044bf896911de24f44a38967130a198462f876f11ee10a428584789bef1ce431f8107009604146fb87f10bf2161c239847f08fa317c04d801f043637d26fbc7390c7e266c4ce897f12d224f44a389670cc2317c3b7844508e637da700c7390c7e266c4ce897f12d224f44a389670cc2317c3b784e5085211426ffc46300e5323e0258c8e9bfb012c6484dfb8b8a35d26fccc33152937de29a84aa9beb25144a1898d132e24ec4b086630ee2074c16782409be71a643e34d639ac6250a3e6c6a30f9937c635187ca9bdf133c2214ded906a153c3d04deb8a961e726f4c459095d379e3b88de58fae378e5f789629bc3118c33c4ddf873a0e540b38b4c98230d1c1a68a950766106a394c71d18211c9e39380710e5137764c288f69bb7198c333864308a1376639c8ad0967b28144e386e3167a2b4a6ebc2f907b60dfa6eac5e10fca374e2de85bb053e059c5ba80729acf359c5934b6f96de0c5a6e8c5f50be601ca6e7c5ef0be201ca5e3c7bd178e1a2a6e6c32d065205c407c4dcb806219f26e4c96d0f55371e1088b6d8c8e2db26e2c1ed0cf5315601f8c549b871d741f8880897170b843ae87a08ef3205c5c58cfd0f6e1f143bc8dc18c16360a65fccbf1b7f00b401885789b131edc6174b8b8c161edc40b8d8896b711345ad8b8a9b7b0d246da4dbb87721f926dac1e11b6a35026dcc1950b1d36de31f864115ed315e62b822c90cb26144324b5b96b625c26dacbd1062d36ce21d84d698ef1a1c63b86609b6300b4018857a9b5f0bcc18b4dad96d60cf26d5c7b5102e1f126d4c6e10fa9369e31f8d6c923b25fc48e4d9992fe24f2441c97f110535f66be899c9b2720c46264585909616146cc8a5490a31bd44288c5e920325fc48045858b0a364a6d2c6470e86345a2c2c5851761368e694833e919f23ac4674d9593361fca667cccf0fe5344e0668150929b1cd434348a58c7e1bd466848498e661b5a2c2ca491a26365452c884b0b8a16142c3884914ba212c05680a9104218e2424c473015602a439c884912f626044be898d12d225fc4c5894913361f6434687f3164e0e7c10883d5146a28b46d183690835212639c84730156029c4d789ed0f7a0d1c6af835106a60d3451e8a2d145228c42c88105147211f400f81eb0482092c103869b0d1a29144a286f5109116166898d9514b21db44528599015a029c04e808b00c626bc04680650f5a1ebc3dc858514ba1da439c8da50f7a357c1a88a3d145a164451c84ab0962111434d8a4508de1cc42138b19129a2932689cd9514b21db442580a9014e022c046858b0f5a1ebc3dc8a490ed2297439c8da50f7a0d1c1a98d129b4b22942e2897b12fa26344bf898b133635d43ea87d90fe62c9c52686e1073e0f5451a86d50b6e0e5a6d1c08913da36860858cb51b3f03241cb48a5909602b4054806100ca22942fb882d0c7136762b98124914b17ac4524b3d967a1eca6cdcbcb0fe132262398586975b1eac3f88bad12dd22964528a45109602b405485c514b218e441a8a510dea1f544c7897f128e322452a881914ba1edc6cd4c899abe32226cdc5871aef11cc6bb4c89909602b4054863914b2229452285c51912295441788190f6e294452e85870dea11cc3ea898f12fe251c6bbcc5f1491322642588a5148a29642e280ad015218e458f8bb1906a2942452c84b015a02a431c88a510422972452cd9500c201942fb8a59109602b405486390156022c4d7808d0b8a1fb46cc8a55149222946af87bd12f625f44c6897f1316266c3ea87d90dc20e7c41a8a510ed21ce46ba87f3149a0f5432886d50836135400d843b087e15e42c4811d01ed229652a85c51096296405680a7135e27b46bb87ad0f5e357c3de897b130226344b4898b114a1f543ec86e1073e2ec451c8465095615e433f847d01da32225d8ca491096))) (q (ReplayFast.packedGroup 6 0x35a63b887d707560b52647c97f127a251c330848718bd2d3e41987b716630dac3e4493b9bca1dba477cd090ffb21346ba46d981fa0d02272c6991c3110366ec8ad4846b2b4459886d9068e0dac56b8369081a381c56d87fd046a2b5417586a10f7a25ec4c0897d131a25a44bf898b1292266c70f88ee846b2cc411184850db20d1c1b58ad706d20d7454a840d1c0e2b6c17887bd12f626044be898d12d225fc49d898b117e259c4a4899b169e1394567869b046a23be4778420846b1eb416782351ad123be50281a70fe217e46d08c8e89cb18fc62f8c591c6a085c330842909c91ff659886d9068e0dac56b840d0ffa2b5417586a11c0e23bc56d4e1f947a271c71148ef8a9e23bc3d14e17835a1082477c6e10f7a25ec4c0897d131a25a44bf898b1292266c477839f07721f5c56c48ef947a271c21088ef035a1a1c3948e0d8c7e2b3a5a7c39f07722b643eb86f5159e1a6c70647fd8db20d1c1b58ad706ba2a541788369081a381c56d8b310f7a25f44bf899b130225a44a4897b131a22fc4c58a05138e385c567869b1c1a1fc42fc858b0b0e250c23e810b169e1ff270bc8ef18bd37b63008586966310347038adb15a21ccc39c8ad511eb0bac3508dec907720ec00544e59476271471a8b910cc2078c3b8876f05aa139445c8451126623d2206c6d906d60da4533835d152a105c20683471c722b3c34d8e1704462b444108e0f090a20b456d8ad70f7a26044b489491c4a25f44bf899b12ce25ec4c688bf13160bc451d89c514062b6471087f305522cc437e8e1f05aa261c45a4b3195b21dbc59887d49c3f1bf470f4e1790422b6c6ec8ad515a21ccc5028a3d138e1d0c56986510e0e1b5c132879d04d6152c2a28073013604fc70b83969c7b0b545a3c05f168e22d271cce391c1d307e60f83949c7725dc4794e398db20d1c1b58ad70f7a25f44bf899b130225a44b3848510422b6c6ec882d15ae2b6437a876f163e2cc62738b309c6f0aa4153833c91df11cc4774e1b883a386c12548f1930e23c271ac6e10dea2b64719c3b90fc51f9e1dc8dcf0fcd35a66b487709c6303140b280fa8a1f143c3bb4e2f8392071c1ca4e2d8f62194432a8271072938ae025812a9c53012c5334e2798b22b426ffc84d0fad305614783948ffb063c1cb46d995a2088c51d89c5140628f44e386d9182a197434d8b791c322a5456b82f1069a1ff47038adb0f7a25ec4c0898d12d2262c45f89671c1a107420f82cf05d60b9456a87390ee21dd437085351bfe299c71087e315b138861a687bd130225a44a487391c4a25f44bf899b12ce25ec4c688bf05e21fcc1f183e11c41389610a864b0d1137fe34d804b035237fc2594e0d947a271c1cf83b9076e0ed418b8ad900e6074c23187d716c71b8434047fd8d36386456b8b79152a0d3424287bd130225f44b4897f12ce266c70682cf05d62b543fe8adb0e721dc43ba84e916632b6c51d8a030fe21fcc620853b030a0f8459847fd85be281451e87b916c61ff42c54b638f722d8a706c69b16f22a5470c8ad7069a1ef44bd898d12fa25fc4cd898112d225244c588211c1e20b456d8739147a271c56c87f10bf238341cf83b708260ed43ec80730b8a15243194e0d8836069c647c9c7140a383451e83950b1211cc23f86870136191c1358ad291cf1cec39e808711ce0f9260aca3d138e2b3c6478a67182a37a456b83531c0e2b6c6a687bd15aa25ec17586a1131a10744c58e23873e0ee41db83b515b201cc2a587d70dc21e8a6a6ca6706a61ce43de897b130226344b4898b12ce384c56c83b9083a0b3c6a687709c0f1ee47034c15991e1b6447b8ad7182a208456d8c191c1d38763a187f096632cc40434c1994ce0d4c3de898112d225244b3897b131a24ec567863f0e7231641038e1d059e30643b84e1d959e090c0e9866318331bd46fa4b6396c630644074c1595ae299c1a987bd130225a44a48acf0d422b544108adb0e72317c2398c149c2b09b41ca4c1595b62b5c53383530f7a25f44bf899b182938363d78e0c982b30543f84e0d969e11f42c64e038bf21fc2647c6d9191d37a63db87cc918f0c0c1ca48b78e7218fc242822312f62604701898d12d21bdc37c893b12ce252462c8c5f040e085c239824103a61994222842908a212ac479853512ee1dd445b82d48db3088c5028a3b138a280c51e89c701fa1b6432e869b16f22a541788e0915b6386456b8e0d069a1ef44bd898112fa25e44c6896912fe265c45f89671336231c19f834107c60f8410382151bd2299c70a8ad91c3a0b3c71082eb15a9388639c87710eea1bf4620808710ce261c70fc85b112e2e340f280d90635387620e82431c370e7c0e983169bd31a6c083804b020a092412382df03da026c00f847f1bd1383634d8e1915ae382456d8b79152a0bc407e8e1b14ce0d2c3de897b130225e44c68969132e22fc4b388c70682081c7068e0f140a271c39c8d9f1286106c08582cf031e1dc41cb86e10f62385a70dcb79152a1a6c0258e1915ae0d343de82f112f625e44c68997117e231c1a082070492091c20c81d316c204b270cc7b70f95385e5a784590cf138361cf84111c192de60fc8c328db3281456788f715ae382456d86d916f2299c1a987bd12f626044c689691316259c70a8ad91c2e2b5417586a1083a0e7c3eb86e10a9e1e8a70bc7391c25) (q (ReplayFast.packedGroup 6 0x80a0ffc02f03fd0806017820083fb00bc0fe493d805a38c2479c4f31b6520de0188cc0880b18fc324864b0016079441b8985112908d611a840507fe10044798a05147a0f9c1f4809b122b151c61a440595a2101456b88f3184e20d4479c40511e608d41a383eb07aa2b6c48a8ad691e723cc202893d15ad251e26885ba91e720b456c8ad5080a2b5c568894f159e23cc37a8946998b134436e4c8f8a7e12aa61ec6110b752e9e418869f0f9d10163db8404974706bc31d496d9aca1fca3e6c98d12da2e9a202c7cd15a2101411a8a05147a0f9c1f4809b0a8e2e8c56b8c2707fe30d63048638984f323c5028a3d046a0f9c1f4809b0a8e0bac1f58adb07aa30d461e8c26991f0d341a98a9514ce0ecc0d78c36987b28f44e387330e861e7c11b8ad2986b0edc0d68424967b1c243f149958772216c212498b835210924bec5310a461e824b3c79b0a4a1e8a3e6cad1046a0fac56d8ad50e7210141ea87cd15ae24f41a38c26927b2b4411a83eb15b62b5439c83d5129e2b3c31f8e351b2a25fc49e897d0cc61ef40e9834d1bf1253e11a83eb15b60f544a789148f9b10141b589670f9a2aea4b3c40506d637cc5678e35128f18fc11a83eb15b61ce41ea87f3133626744bf8969127a251c4b3866118be121e243876e880b08d41f58adb07aa20cc56b8405159e253c41a891595a22f3456a4405906a101245bc04b0961101e2688532880b2b4431f883315ae08d420083eb15b60f5456a8739080a2aec4168ad90dea1fcc4ca899b191e1dba202cad1046a0fac56d8ad50e7210044198ad7080a0f542038c35128e25f462c87bd040e0d4c7148248880f2b4411a83eb15b61ce44198ad707aa101c54a834d184d101e568883315ae08d42008407080a0fac56d8a3b138a0c0c619823d116e1ef41a98a67167a04aa479c23507d62b6c56a87390c7e2b5c2008a05147a0f9c1f4809b0a0e0f5451d89c50dea1fcc4ca876f1c02266c4cc88f312fe26344bb893d1316245433087d509d614ea608c6990f95254e4b48952971b17e43194b4f809604b24a7c347069a3682460c97f118125264c6894e92871ed440448bf88b2110a433c193072d21862a6863690b71f8c61e87e4846f1c2c3868072846b2d3c56b82351576250c11b47e7965e1f8a20cc265072908de11b8b4f15ae08d45028a3d138e106456a82eb083a108c1cf83b307720edc1da81af152a2b64039804f05e20d343de854d12f626044c68969131622fc4a487d7062e386c37081d30d2a1e7c1208acf15a21ccc103865f0d1110665a78ad7182208dc11a8abb147627145018a3d138e353454a834d0f7a25ec4c0897d131a25a44bf898b117e259c4cd8cc510c20b3c17287750ee214dc37084190fce2b6220cc34d05e21fcc1f083e3010e219c4c3885b08322e32430ccc5169e2b5c6a68a95069a1ef44c089691292259c4bd898d117e262c1788237044628ec4e2841d073e0ee456c8e130fae21847128ad09a9b2d3c56b8c11046e0ecc5bc841f159e06bc6a68ad090cb21940434cc59bb2304260cc29304e1304656d8e07046f08dc7074b47875a1f624d8c2b7056a0cf211bcb4f15ae08d455d823712870da4711493181b20eb418c4419875a1f6411fc15f063108de6fa882115b608fc5a78ad7044628ec4e28a03138e376449887ad0f5e2b444a182cf083210441cb89950ee21b8437a8acf16f219ec54a8e31046e38840968a66932b25944b0897f132e251c4be89950f7a1fcc1a68335152a31645bc8ace928708fc4108adb169e376456b822312860e7c1d98413152a304417887bd12fa25ec4bf898d131e266c45f896d0fae2d1c3f8494392622b443d78b4f10422b6c11f8ad7046a281451e89c708360e540d7804f0496092460c81ed136124c611f882115b62d3c6ec8ad7046a2aec1118a051476271450189430dea1bf45678b79152a0bc41a687bd12f626044be898d12d225fc4c588bf12da259c4cd87f30fe20f841f18b471c3e0b3c3ba8537010e219c435898712b6216c4988b8d0bfe0eb466287d8968f17e437a8acf0dc228ec4e28a3d138e0e7c1db83b50fb2218418b80730b8a06e40e987ab0d02166c27985bb1599250e4108adb169e376456b8943059e1dc44b2896112fe265c4a3897d132a1ef43f9834d066a2a545bc8e27159d250e5028e3f1c3d08fe6fa89430f5e1eb43b68b4f10422b6c56b82351576088c5028a3b138a28f456886a50e7219745bc8a9505e20d343de897b130225f44c6896912fe262c45f89671292266c71287f30fe20f842fc8b470dc21b945698861073e35a41678419047d218637e87d9062e0c640f2815f113621845c64d6988360e540d781a704d6367c04d85890a5e149c36a4b478fae1dbc6b483ad075614e45a34e4180be218649988609c7f0e7c20987d718223072711c59714cd250e4108adb1bb2388c1678419082208fe11f8b4f15ae1db411a82231476271450189c715a21a9432e8b79152a0d3471087bd14ce26044be896912fe324409689671336250c3ba87f101f614d42fc8e3982e618ca711cb4f10422b6c6ec8ad70446281451d89c51c3e0e7c1d98413152a304417887bd12f626044c68969131622fc4a487d70fb20c5c18c86f50dfa057c5c6885d15a225dc712889903c9387e20d8629035e367c2c54de58dca1f5a6d0cb791529) (ReplayFast.packedGroup 6 0x2c8a766ccb506ae3092765c737164d3b2644989a09d8f0b3c3ba4ec58f6e397a761c3571d2f0bcc74b4ec1863615a63d285690cc93afe39c8b269d7b15542ab88389d771f241b68e8b14d93ae62fc80fd18713ade75088eb1d6b156c41f4eb38a2a2d2a758c665164213b45a44eaf8e0a017c4ac4ead948a273c2fa8aec9d57094c4364ea99c861ef45e58cb49d4f3a2c57e4ea5948e283c5a54ea39d162baa6a1c1e1187e312c3328d43063532e665c89789d43193474fc55911d506fe5b482f30c8e23ac2ad85591d3a1a243a38869107e094c0eb81be9d3b083c1058b229d371d0c6224e998aea1fac2338bd89d2f0e840ee83169d2b2da44ce8b2699531c3c6548dd10fc13a4e2ad8559026a2c8a654c7250ca21f8c14d82910cfe1b5c36e845f0a5632a2748c4bf1d1f241442c4e8d8aee15d4068867306320e7c3f54e8b996a0f6c1a482111a5734ac71f4e8987b62d5a743c36d0f9d3a161ed833e9d072a145d6c6470e862eb2740c9d3149217d457b4e7f8c8e2bea73ec64715bd39ee576864715d539e6576874315d539de1ef83dd169539d63a18afa9ce70d5c3de4e7193be29542fa8b029cdf1fc43a18ade9cdb18fc57f4e6b8e862a6a734c1371675399e43c885c8beb396c2fa85f319572cbc6554e659482005c0098015121d398e31f8a9a9cc30bcc4754e5f86da1f2272ec7b51015396e3f087e5079a2cba72cc87f10d1395e475863f1509395665a8e5391d62662728c63f17c5393e41f89089c9b18fc4754e4b8c7e2b7a724c99b1c8f30a4722c7bd1c870d441a68a789c7f0be419e4e3584be1b6a718c61b0c3a005a714c5230a5a12c2713cdcb08821632711c26d1bbd388607a83c70655387e1a9835114bd386e0c981529c270d6c02182309c1f1ca403984670cfd380616282c903a137e613682370dad37d611b86d49be702642948dd98dbe26341374dcb808200f42c64cf18c8e33c26e4c0970a5a042c2c64d699ad236ce58386eb15e936865838b0d15fe367e39a86bc9b2b064c0a84d69960e349c57a4d659b6e1bac3304d4d92d2249c693c6410cc128365068b010dd62bba660c02f1b9532d61ed87f4995f2bd45478d2715fd32b632c8a25860a1eca510c7810f121b5250ec6570f65286623084aa942b0c143d981c5065128461958331060a07fa028c0a700a1283637286f515d928260a885c0940b277c52a8072839b00740e684d50dbd280632b8659003d27f62bc81730ae927e621d845b13d927d663087d693e301bc0a849ed8daa263439849e38dae269e33f89878386261a4cbc1e117352656196832b053607fa4c6c6d505261b7a4c3c28f03f926160ef8b9092ff20ac4ca4977905a32ba00fc9db003d25d64e3897492e7278c4b9497193be25c24b7c9e712dd25a64eb896892b7270c4ad4937937624da499c9b3126524a64e98928924f273c4934923936e248a490c9bf1241243e4e5890e813726bc04d48e9935e23a201dc02b007501460158050809b00ac026404f8056013a011c09f0045011604f80448093027c02440238066008a022c0330089012601980488137269c04d4017802e026a00ac0150135004e009809a803f286400f4975940a007a4b9ca21003d25c650e801e92df289400f4969942a007a4adca01003d24de4fc801e926727c400f49299422007a493ca0d003d248e4fa801e924327f400f490f9412007a474c9ed003d0246048801e811f023c00f40418082007a01fc03f003d00ee01d801e8127024c00f403d807a007a02fc8e900bd002e474800a917723a445d40879266021a421c9331085242e499890a90bf256c42f484592b62112420c95b108120fe4bb883e913325dc44c487f92ee21fa43cc97710f1215e4bb8856920f261c49448ed930e241a455c9871155225e4c3889690ef261c43b48e3930a238a454c985115121ce4bf887291d726346e44437931a10da436c98d10d903064c680c091b3263449148d3931a234a28ec9970a3921ae4cb886a9163265c490428b91d60a2a431c8eb10c5224e47588d8912324dc49341bf92d206fa3d5c9750f55223e4b987aa90e725bc3d5487192e21eaa28ec90f0a3910de4768436851722c414541bf912606fa436c891037d21ae44781be818321c4060486390e60302043c86d010d217e435808680bf218c02f485d90ba017a422c85f00bd002e422800a9087210c00548419082002a41fc83f0015329e3208b5a91cf1ce44734c778c7e31da592c0371649216e054885a993f01046534bf79056327a202c02708092f1e31f8bc68d1f191c347453b8d322fda16cc82d1959040e01a810285af028c16b419d81460b62050c0a10339038601280e085ab028c16a41e7804e079a0f2c02703c9086601b821888f300e423c44538052114a228c02908a1011e052853a8047008c02340458046011229ec0a50a790126011804881bf009406f4ca3904e38ca650c36118652de61ae8b788673010419c4c358062328a613c03119412e2601e8cb489070104241446d806211b2028c03b00a11546056855081ef00b407b40f9805a03e207dc02d01f50bb605582ec809b00ec026404f8076013a5bdc2771711253e0208b7a821700f4085421f807e087a234c03108d108160178204843b00fc10e4221807e0882237c03108dd11ae018846a88e300c42384203805e)))) (q (q (ReplayFast.packedGroup 6 0x3c367be82d9139629044bb4bad8bf22c24585835718620d5c4ec8a17090a0bcc61f8c4b1d862eb456a8e8115de078418d87bd01b615a406b898112f220f46028855116a008c76ac231045a0a9c16b4e8185b2276c5288976975b17ac7ef857515de11146878af88dd33f747f186e91f1625e45e48ed48dd30bcc7868e8113be295453981af1e1e266c6cc88c11fce2b5c2e38ae50aa621cc7f48fb3175a2c0a2e3c5db0c0218d21d0c5b10b5204dc09985c716750a2e1d081dd05a6093c374828a9fd3294c50d89dd15e2078432186451fae0d245a14f2985e60e8c7944b4385e63a5c777831b168621627ebc44f0dee3b82787cf6d0fe13a0617983570f7a25ec4c08979187e312c6028bc917661fd43f88d090e721cfc7408ad11fae2bac0f082b5063615a406b8f0f107a3d9a7ebc9d314922bdc7d9cbaf079a25da786c2f306aa3f5c7d987f5133636644608fe715ae036c665831b073e07845788f0d175e2b94581855317593ece7eb8a53143627741aa82f31eda1fc44cd89991b32230446c8e9719ae3f9c56b80db19960c6c1cf837706ea07845788f0d175e2b9458185531f6616ac27084b91ced3f9e2f58fdf0aea39c45788fe5888a336a5d6cbad15f53f5e1aa82f30f7a25ec4c08979187e312c6028bc90fea1fc468487390e7e3a047eb8fe50b2a2b3a7f2cad119960e7c5d78af69faf0d5466b82f317663a5c0f082b50636036c5018f671fae39da7f1cecd16113f861ab8c309fbf17ac79b4fdd905a2c2c7c5897917923b627edc775073e0b3c20d4fd98bae3cda7ebc1e10dee0c6c33180d31e31363e3a082d11b1d3f561d487d89fa70e9c7e8c6fd0fad089662c86f5044a2e427e7c2870fad3f36117822d04fe0b5a6c7cd8f0fe53c7e54f8f1f15493f2e1088e3e9f93192c10586889f8f15d47e2c43b1f8713cc2354fc19d7e2a6a7dfc8f11692077c6ed4fbd9f0215ea7ddc64d107d3ee6068857a9f6f192457f4fb587b22c827d9c94911b216c43d286c29f63222c4578651167e1b742658fa903a60c7406b8567027621cc0408faf837a3cf27a4c2f30b8a167c2bb837f01a23d227a7ce41115e0e941798f4e9eef2c8439b8f769f5b3dc43f94fab97de23227d4c67b0cfe1a5c2344c6198c2353a665c35519953e7663083189e9f2e6c7a78f9c9afb1d3423b8d7d18dd3e9e5f78f109f4b0b4c37e87709f470094013831c9f43028c3ba4f9f8e82095c4578a471c813e761c081d704ad3e6e4e88ea49f3323e423c4ed59daa1fc27cbc0fd067d36566ca85c09f2b2ef45794f938a4e135a7c1cf830b753e46383867897e32fc46a74f8f8cfe261c36e4f8d960619045784f8b9ce62c3a373c5390dce1dba7c4c6590f653e1e7c085769f0b16ac27085b09f07064c2e04f8182ca031407b4f7f8e722b7a7bec5e11b6215d42bb85bd0b7603440b280c502a210ec2798319012e02241cf84d7165e1fa27bcc2f31ef13bae1ed8eeb1c7d3dee38787e89ef30e8c11f4f779156095a7bac43f0a4e120a66bc2f30746335a7b9ca891ee31ce45424f6f93022da43464f6d8e722bea7b5c24d0dad3da61d387d704fa0df27b3c3df07ba2c827b2c70113093a1617c8e849c8f391c4c74b3984222ce43de4f639462004c00b8015126d3d8629787689ebf1a5c69e4f5d92f625e44698bc906fe167c3fa4f5b88ca15e260ecc1d1a9d3d660bd80b902753d5e6a78f558b8a15da7a9c2110d193d46154822e9e9f05f47974f4d85e63b7a7a5c2f3074a353c3eb84ef17723d1c0ad815f06fe3d2618c88c111a93d1e2ea884512553d160af8c7598ea0c627a1c01512453d060e88095043d2fa600a897086770cec5f48bb297730bcc5dc4e679cce03826b2c6af1ac93cfe328867e9ceb39d45814f3d8d6e095a79dc4650d013ce62bb8ad69e6f11942ba4f359b5e3a5c799c1d716753cc622f85749e5f0bcc74b8319108a02cc445813a9e4f0bcc1d28f2d1836266c4cc88c117de234c7778e971a9e0dfc2e88f27110a2162796c2f3074a217c432888b1e5a353c3eb85d10ba621645dcce9704fa2ee445e4f2d85e6263c4c488c111a23c9c1bf4f2b8d72095a794c0dd06393c9e1798eef0632035c09d4f2596d221c2791c25707013c8654f8f1f8e722a6a78ec7e50fc61c945a94f1b91da2c8241ecf191a2a199417f883c9e331914321883a926b211c49a85fe9e2f39640c1833e9e2b15542ab883a9e27194433d4d2b8e72084469587f29e2323244cc833f0fea2f8607e8be099ef345467b4f0f806600dc11642b5813e028c11842ab85560ad41144f0d93be295464e8af09cb30cfc4d88e5902053c2e1cf87e49e133bd412b4f079d8a29ba782c12f0b793c0e22686669e031ce44e94eff939e1c3c38c89d70e6e276a77ec6970f893bee06d8ef99d8a26ca77bce8b13a53bd62aa8ef38c9a21ca778c65904c61b5a777c2f30746037418c418d831a1082776c017002600fa775c21115f93ba6021822e9dcf1944389867e9dcb1d0c57e4eb183c218fc6a0874f1d613b8e0f08c751b5d3b860f086669dbf0c6476ec0d10aed3b6e5858ed99d7e2bf276bcb0b1dab1ce457e4dd38fca374c3f04ed39a022b4a655ce5b0bca179c6554ed18a5223ca764cec906fd37562f087e50fc20a7c6d88dd51da205c40398b750b8203146ca4ed18bc215da767c6490c96) (q (ReplayFast.packedGroup 6 0x2cdc15a8ff9067e3a060c1893493972cd44e581e1073e36ba4e5c9cb1a062b824e5ce5b0fca176c4e54b35939e396c57642d990662e7441985f905b2212c59a899b1a520f6c71f821113a625da59acea91d962cd45934e578692395c57781e10f6e20cc1ed82f30f920db45388e8118963c42740c2f3063636bc06d839f1e1a2b5272bc5f91d0136062f887e48d7718d431d85230aa1171e2f58e8c851706fc2e38ea7051632d44cd8d990d7636026eac83315da3c1c0f083490636034406d8a4115a5360672b8ea3168707846c046bb9d0620cc65a899b0d76212c72d46bb9386273c0f089ad134a00844608d991db23f5c5c9834916850a2e4198ea91982212c4ce8d8d1336230441982f306e60a2c2cc85db193a375435d87e50fc2271c39b839f0dc2332c3b789b30a6a2e8a145c99b1a5223044d0899d13323aa474188331b1a395c1458e8b0e6e0bcc5608a4713a2283c56f86e70f6e3a841ed8349067e38fc75d80ff0412335c59d4ea990663a667f3870f0b0a1f82741c8331096281475181e11dee396c6608db71336366433186e31caf3a2c57b4cc18fe2342459ac73915ed2816419884b0d2e1f143d68cc112ee17c464d45c79d162be20dfc1bf151626dc5168a8d105a171c53e8a050bf23a642c88a7e940b3aa454545c7837e2a344168a89151627cc4db8a2d14560bcc24285c70bf20b646e98a810bf617f45028a831cae29fc2a98fed150e1cdc32086e311d634544b1899912721dbc7878ce71669395e41689b7145a17ac2fa8631150e14d439b86e31acd281616c89b7145a25da2e3ca8905e6281453f8e831506281453f882d1ee21fc44cd899918521ef41ac8a5f035e171c54085531cad396e72d85f11fd93a0e41689b7145a3ecc64e8a87150234662a98e82940b20b44db8a2d0bd63f7c2ba85f51506111454386e999b60e866368d08837f1ba47ee81bf07422c3c7c5835712f22cdc77543a185e60e842fc8a0513be295456383491d322b5c7f48af103c23cf458187370c822e4c68c893916fa2f245c183750fe53cf6563844d05e6294c50d8a5513be27742fc8cab15ca17f42a98f6d0bf63fec46188bd16b223445e48d151fae3b8478787f30c8a1be45908e7711560e8c0998f3d07013fee0f08a5314362774179831b1ff6036c5908f6714e6363c0d785350c713fee0f082f31d2e3bbc18d8b4901ae3f5c78c8ff596b221c27f4c34914a6286c52a89df13ba0bcc7d98c9d16062b9439b85fb0bfa154c765899b133226744d088c11dea21cc4698d8d05163bbc32786e71cee2d2442e883f164204dc12883829d3317ac74c82d90c6a18c45208575035e03dc27c801b08d53c2e6c6876e940b0d5c3de897917923b2c5024ead957e16445674a0586ae1ef44c08c051fd228144bc8bc912f63ab47858b270e723fd27fcc033006e282c7fbc1e104593fd67568ff38b222b42785c2f318962ecc61f89ff157e2aec0f08fd7063615a45a188ea9d5b0d5c2f58f0b1d593fa62fc8d9106ae1ef44bc8bc91d963fa27d0c0a51f413fc62c88acc9fd317e47f48fe71fdf2b0c2c88ad29fd317ac7f480a9015a18da7f4cfe713ae3a62787c3dd1d9b1d043f94e999d320b645fdc72317f533e62268cda940b0ad40f08a428d773f9c57089d719390e867668ac707422bc40f08cf91d9a0d2456383a115e207845298a1b13ba39c456b8f0f133636644608fd716862e4a1d0ca5513be3ecc5818d0913420a2c52a89df1f662c0c39b8d09133a36343738c9d15ca0bcc4cc8ea111b2234c4cd8a53143627747f78a0515ae154c439864f1fd20e8442c8e770d7620e409b8382940b29544ef85eb14823a6437087230e4a1dbc502853502d618ea7f7ca5513be32745728fb31606294c50d89dd0a6e12e43b786e11d322b5c2a983a10c9e21ca74cc5eb1d313fa617983a302660e0435d85b09fcf3ecc328870f005e00c433f484b9096364276cc02d0062271c2f5857c909702a4056884b0c7506fe5848b0b158a0d5c3de897b18963f8c0df8aef06ae0bcc0f0831b01a229045d6c59115a92d0e3218645168529062f58576837f0d5c3de897b1302276c5288a4f13b2285c7d98c9d16022b8c2fd85fd037e2be2374cfdd05e61ba42fc8bad1482277c52a8b0f05b23b6457881e11ba62b947f38ad70aa63fb458186410dc633da7f3c5eb1ce23f9c31887370dc630fc29a89630edd3b6616c8a5513be25da520c3570f7a25e45e48ed906ae1ef44bd8c4b1d860bcc5d98981180a30fc2428a411dde3fa47f781e11fae0ad418d8b4901b615a442a88eb0046190c322822d006e2d0a7f7c3570f7a25ec52082f30bf2273c52282d91ba62b742a988eb1cf63fb672d87e70796373a6e9c5db1ba53fa61ab87bd12f6290417985f906e63fb42a988eb0c7a36447f4802f006219fc38789d30c8e275a7f4c5f91fd13fb67f58d911fd13fae16c800d1396176c2e385bd034e05427f4c2d912ed29061ab87bd130225ec61f85f914820784771839f1e1a28f44e382d90fce36045694f0d8bd61f92520cf0d05e6312c5d985f906e62b3c5058a4314823ab457585fb0bfa06fa786c2f318962ecc2fc83731e1a17ec2fe8fdf147a271c7d98ad314762b4450181be9efb1cdc3f94f0b9e163b8a520c5eb1efa18c44e58a410a922f643f24f0d9e1a28f44e38c9d1599) (ReplayFast.packedGroup 6 0x229631f86f51f4225944b18d9917de198445287d5088a28ec7a5c5c50ae93d2639c86f505660aa462c8d630ee13cf664f85869e6b2cdc68a833f067a192407f810116493cbe1af8c329e5b206c7624f27831e042a791c5171e2f06145904f0b867e0acc1a04f0981a60bdc18c4c078aee15e40ba8c06968b191c5a24dd98f623762783c5c50bf218c277bc015002e00f2779c1af02593bae2fd8c6e9dc7164c5634ed386ae3b8a645c54719153b262c6852d06713aee2cb8aba9d6f19443b54ea7939e18fc4e94ea5888a15d2751c5fb0fe13a3637087091da53a0e2a6863a9c8f20a43f04dd38b2a29aa4d0c2e9084125b62a985aa8b4f030c07b459f85d21e7a145c1af083d06f63008dd281070a2c03f8a8907b6020c0de8a8b1f5a15744da8a2b074a0bcc4cd899911822fbc4698d4f0fae3f4c1be837f0b9217442e986e10dea1b941268a81108a39045418fb1150d06f604181bd1c8e27cc4da8a2b074a0bcc6a78fd30ba2174c5a4859f1182390c741459f91aa266c1bf8f0f183605fc59041bd9c921fd2041c9f3136a28ac0de808313323eb219dc1b504f2095a0dec9b514560e9417987f5133626644608bef11a6353c3eb8fd306fa0dfc0ad86fb0dea3d1c4228e410b4621ec44d8873037a07945cd831d022a171a15acf0b132106e60dc81e480ff0a2c15a89a10b4e0f6c1a4807e81070e941798bef11a6353c3eb8fd30b3e0dfc37d815b1e8d01fe4b68ea306760e94179807f1d4e3a8c19d8e8d117a020a746cd4f0ba63f4c2e88e41115e0e943eb86e50b920bcc4688bc91d760df4787800504ad020e7518e8d1a9d01fe041807f010a17ec7934ea3867625b4751433b8f760bcc19d496d948e1ce44b68fa09d470e941798ea31d4a3a9e4c78989118234a44688bc917363a5c1be837f1e1e1fcc0eb817f0e6e095c4578087006a0cfa752c3a51a9e3d2c2cf8f4914053a8e2fd8c1b109a3d2a745c8331d892ee64198e5e8b4f26841ed8a4f13b2285c2d38349074a0bcc5dc898f131223044688bc917360c6474b837d06fe1fcc60d81d701ae05fc1588869010e20fc4578f0897730e941798d4f0fae17442e98bb91c822d244ab8e8b0e06265c45e88d117920df41bf87f3183605fc1588b209d170bcc6d188c11dea0c6406b8f349b4723544cd8ea28b4f0d2456a8a4f13b2285c1d282f31b46263c4c488c111a22f245cd83191d2e0df41bf87f31836075c06880b302fe0ac44348087107e20f44578ae304ae169c7794da395aa293c4ec83a51a9e3d247a549a1874a0bcc4d083db0fea266c4cc899d11822fbc4698d8d1f46353c3eb8fd306fa0dfc37d86e502b63a2c1a48da29d1701d403b80791d163a926d1c8c105e60e9418c8b9b03ae056c7d188a3108a39045a4887b115e244c12b8081010a1d0416882ad1e5e17242e38775045e010c0234d8f8c9221ca4d0c3a505e6285c4ec8a4f07b61fd44cd899917de234c6a787d71ed20df41bf834902b613bc720895710ba23041d282f3132e2e6c18c870303ae02cc35b883f1d6e3bd47a342b58516363c1a483db056a3a9c5298a1b13ba0e941798da30bf617f42cf898f131223044688bc917363a5c1be8f0f0fe6075c7bb459f8bfa17ec1d282f31a9e3f4c2cf85cd0b9e0dfc5a48893164226847874da3856a3a9c5298a1b13ba0e941798ae51b46263c4c488c11d760c6456b80d11079368e15a8ea714a6286c4ee83a505e6353c3eb8f4b0df6174c75d88bd1d9205fc0c1837f1b462352764c3a505e63c9c7978ec91e1d3aee1d282f311a22f241bf8f0f183605fc7964eb98dea1dba753c3a505e60d5c3de897b130225e45f78c4b11a636345e48d4f0fae3f4c7d183171e1e3de437d86e503ae3a9c1be87f30e723e7a753cf7905e60e947d187ef1f4221647a788a90b3e3c8a751c37d0d661fca15acb0906ae293c4ec8a17074a0bcc1ed82b5117a23144688bc913260df41bf87f31a9e0ac40bf859f1e4e3d2a15acb0907b60d5c1d28a4f142e0bcc18c80d1056a2b541ab8c25074a0d5c179831901ae332c3f98c1b1d46353c4c78d291e2d3a8e1ab8e8d85e60e94741c56d06310ad61ab82b49b1f0a2c1d282f31fc60f6c3fa899b1332228c4608c2917de234c6a787d71fa60df41bf86fb0dca0d240ad82f3074a3e8c5cd83190f7a075c5298b4910b2211448988a910f6095c040808505a2363c1568f2f008e08bc2e480430b8d395e12b82a30ed137562e685cf1ced346644989928b8f04dc09980e0856b15dc2e28c1c851706fc1458a8d15120ad441289b7145a0bcc72d8a870e6e0f6c3f9899b1a523ae45ce833e85b306bc31a42b5951220944db8a2d1cb62a1c684899b1a5223046cc82f307b61edc3e48347067e03f46218a81056a346453f42b5904a1edc3e483470bd60b642ba8fe515050a2e0df82b505150b6641285c71a790ad615a82d9161534ae2bb85790bd22cd624e89cb887211aa41ec5d70aed0b6657e83db069234aa15ace5706920bcc16c83db056a266c6cc88c11a52375471f821116862baa15ac2f310661eec16c83db0676212c7878b2718361cdc39c8b3503c2272c2fe8dd5118622f45ac8c05166e0ad47fc833f164220f472d8af6907b20cc76c8ef90aa603fc41e4dd59066212c59a81e11baa0c6c72d8efb1db1272e59a81e105e6272c46188bd180a))) (q (q (ReplayFast.packedGroup 6 0x26b44d280211b62271c3f48f7b0dc2273c78083e107b60f8c4908303126e1fc439f8b21200b3c6468a866303b63c52780c011001e00342fc9029003e40f481689791792182c4f38f010fed366e2fc903d205a25e45e4860b13ce1fd4008800f001a019c2fc9029003e40f481689791792182c4f38d0912d2401438789cf0dc225ec61f902305de26b44d2802107c20f6c1f18921060624dc6cd873f164221a478c8d150cc6198421681db107d366e30589e70bf240f46cd902ca00b40240334dbf802201ac29485b309a93536033830d0841105e309890e80cf0034008800f12e6019c4908303126e37244b8834d1b7e271c814801f205a25e45e4897b17de40144d689a500421f543eb81610ba217241d58b49121e411c4f38d4d082e17e43f887f50e821cfc1f18b20882f0034008800f00ce24846e48971200a0c0c49b834d205a25ec5f78dbf138e1f542e4890f0b8a16f42dd814d09a2026c0078011001a37244b89029003e40140338921060624dc1a6902d12f62fbc82281af20661f542e28dbf138e172448785bd07260e3c4bc8b3705de00b4015812d024a18cc20b80fd0a6a0d047ef82070e660b326a6c011001e00346e48971205225cc0338921060624dc1a6902d12f60bbc3d88069006201ac017872d0cfe3532822c00d0022003c8225033801a0044007806712420c0c49b8dc912e20d34802902d12f62fbc3ea85c5206618d40d789b2a08f1ebc1f58821207f18144054067a07a019c4c78c292059019e81e8373200a0044007800d0f5e019c3ea85c51b62271c2e4890f207e279c4108605101616f41f78150a08b40cc4995039905a1f92819c011001e00346e48971006200b42ca9032a0470044007800d1b9225c4016802b2072408c07f89b301fa00b401581af0249408e8168011001e00346e489711b7e271c177802d005625e459b83410b2a26cc0d7812d06d2408a821c011001e003434d9041a01624a281fc011001e0034816897b17de40143ea85c51b62271c2e887d702c225e459b8bc911a640a400f82ef135a269401083db1ed232d47878c1b067e2d240c18b20a00b0044007800d2052007c3d88031005e401281ec00d001e00446e48971207700b40159039868e0d4c81bcef3136540a641a9028a06b0f844d887f2a06715e44ba503184d61b5a817cdb112e940b6008800f001a37243de89709a9b273c5f78c3f0022003c00689d70dd619043ea8d4d2057159447550298022003c0068dc912e200c4016802b0af2271c2c8859512b626cc2a784ab035e0494813c5810c7140961ab81e10c82198c49c89411a2a23142b1831aa047248c10889d2a043153c259501f83c2341668287bc82470654091501d8b2a24ca80dcdbf12e93be63ae83ed101137266e489bb0f5e40426e4c011001e00346e48973104e3be280cc6430c8a20e25e9c1e117a53be63d78ef90f893bee6c687709df336fc77d8ef91385405e1b787c89df7003400780111b9225cc3d786970d461f244e789231252078477d89411a821b84804c30d0fc53bee1a38dbf138e0bbc4628efb063537266df89c705de0044007800d17da40246e4895b0d2e1a8c34e89cf124624a400f81e1044a1bd45c889e71282231418d881b1df53be64e385931df1372624288330f5e00447628dc90b16161c5c48097090537263d78011001a372430684831712163280ac7af0c163cf2809c61d0c360fb404d5009868e2fb43d78011001e00343e4900913660d244db8f2d10621a644f3900f003d40261aa9009136e1a644e750098022003c0069008a01b403400f49f593ea0c62808c8331899403e4e7900d844a24a2805c2111245402640d883113ce007c11289d2a00f113c2248b3aa00b1b8437a867f139d400e68a8988a00314a42e0430d801e00341e483b9061934060f18d009fff1c4c38880729ffb03cc1954ffb8d3a12ca7fcc3cf07a201ca5cac7e30fc20f3c1e88b9498f31f8c3f0867b02ea31e27fac9450d153fb64c787d69fd3263c6cc86609fcf05a41cd4fe5872e0a441ce4fe385e218fc6a0821112722e5c59b868906820cf40c088e69fbf1dbc7eecbc30f793f5e0c38632855b0ab40dd82549f7f35841cd82c318313ece0fc867a9d4b3a943304fb18c823fd45a14fad808e3efc4894fa39b3223043318f9f8f4e0c5a7c5c5eb0fc21f9414f8f8b00e613f4205863a9f1705c45204f4f9fea1982748c1f90e261c44194832d02e201ca4b0c8d911d616ac2d784350d6a17ec2718e9090a30eac243c7010fad10a632282f511d5089637a863f0e720894214868718ee21444a28d23005213ac61f8bef12ca2e443eb8fa10ede0584142805f1882245c249804688531ce411287f10c7e1bd4243851712c225944b18d9917de19843ea84291f3213ac478856b08a13d2601c8f4e92c31ce411287f10a2e121c01c87f31e92061431f86f51f421dbc4328847122223f44b0866116b226443ea8f7789ce011a4b0c517114b10a423c42258e7218fc37a899b133226746cc8d2317de36345c8866118d2316411287d50fae3e843b8828509d60a9c0b08e3c890f1ce431f86f5114a1fc44cd899d1b3236342438660914b1ce445287390dea25847b6c48d0edd258601c87390c7e1bd44b2896312c236645f78bc91722198463487d50fae1fcc142844b02c23d247a7cb491e45) (ReplayFast.packedGroup 6 0x8603489e701360044007800d0056248c08889cf037e00844b94451873e354a1d8c74910c900864e9834d0f7a25e459b8bc913022da44bd8bef05e226b40188011001e0084006802f04220cf467883e112d2194433f86e10e0e1f543eb801f075a0eac39c8fdf0fe21a342738f48837f0bc41a68011001e00344918111037e273c1dc87bb0f7a25ec4c0897916d22f241d886e10fba1f8a1d8c949139e0ee41d884510fbb20ac3ee44519292114447547dd806200bc340867f0ca2275c6df86ac88a3273c008800f001a1c3c77f87dd13ae1af43f884b50b4a17e43fd43b1939e019c5d787e313ae3bfc35f87f3049a2d020dfc9cf00620044007800d005e18f43d2867f0e321c3c00f89d71a9a274a088c3730022003c006811112e60ee40df88db03c20d3417887bd12f630fc625831b062e05741d882891a82274a0dfc00d001e00444b981e1069a0bc44d280210f7a25ec625831b062e06fc80f86450c8620e406b8ed8885b14542d841bf82ba0034007801112e626b401086e105120ec44708e410dee276c41587e2822307841a682f106e626b401087bd12f626044bc8983187e2fbc6258c0517922cdc428831b062e0eb44b08b4910b2217445a88851c7626bc0df80db01a604e408887a5203e199437a842d08a2384c71b82d6935f0f8c19f81830fe9258637f8ee110c713ac3ea41bf869a078417887bd12f6312c18b83ad06360dcc44281bf10c6243e059813890c70d343de897b17de214401082f118960c5c1d689ad0faa1bfc42e8879163e276c18d89b3035e20d44d789ad006200b4008800f004200344ba80e1016e258448785d70af506fe1a681e105e21ef44bd8c4b20460c6a088c2f1134a008447584290c8620e407f80d310c500ae03489e7037e00ac4e18011001e0034088859712653aa61d58fd096c70f8c080833e80570044007800d1d52007c015869b201d00ae1a6803100560044007800d005e12cc29a8929044a1ce44e78b631fbd3aa63508c869d4f1b846aa4c87806200ac81041bf81360044007800d022224cc006800f002225cc1dc800d001e00444b9882d037d26fe1d8884511bd06fe3f285eb190d04461b49012813701a44df809b022206fa4d7c031005a00ac008800f001a16447538124837f26bc4d989e70022003c006897112e640b449b81af105a00b4015812d024a0da40df803100560044007800d20523a9e4ad854f204e12aa4d7c011001e00344b98ed9001a003c008859512e10446006800f0022026c4b9806913ce26fc1ed82f90222003c0068011205a24dc4d788271d4e23ac464833d0f6e1f241b590409d4f003c0068011201225a47548ea682f70db480941119db2209c008800f001a154c48786011fd5026e4df8069022226ec0bd809b13bd05ee03481111376279c81d817a984717443ea417b98460f6c17c8067005a0044007800d005e2cdc19e832d12520d74805411193ce0f6c17c89ad134a00841d289af02220c6445e88c117922cdc468898f0fe632d460d833f13620dfc7b48d4f0fae060c43284ef02b62162088c3a507b60be44d689a52046353c65d898f131234a45e488d1067e306c1bf80b1022205ec72c50238022003c00685c50ada40ba809c02d00563bca4d7c02d00560d1c1a5903680d326bc8098068a013191c4e94f3d885612f2034c82100d23c663dc88089e03233c1a04d9b9042201a643c595138d26de42288df075d1fee2dd890e8137019c016802f204501a603487b900d718741f78821101501a604d875d058a0fb43b087fb00d201ac4d748018d0e105e5b48c8680d70044007800d082e406a034c9d7104201a43d69009002200340078929003e366c323903b163501a6008800d001e24a441089d72012007c034803100d600bc79e88011e0200c4008800f001a00bc33e89b71b37366c4ef49b79a9a26dc34d902913851fee04d83ed00221d84007865b00ce1fec3d944178022003c0068553082d3026108835118121ef23fdc7fb10023c62819c3b9072940b6033802d005e0f2419750298b223b626cdc53b1b35408e1b0832ca03b1dbc2468686a0130044007800d05f240241f58920935f20844d74f018e5a19fa4d7c7b9135d026e04d85311e023cf2804c0670022003c00682f905e224844dd900587660e5279ec8211e331ee44054f01813614c43ff8803135f26bc79e4db1868e09026cdc9231a9b1cd43238be2993f205464f40679b360bbc81e902d12f22cdc033833f01fa0c363d7858a80cf0c344f380671b361ebc1ea881310150c361ea8011001e00341f083db07c62484181893720360044007800d207a40b44bd8c4b187e25e40339029003e1ec44d689a5006200bc186873f164221946a689cf1dfe19fa6a6c011001e00348119029003e0bbc4d689a5004236c478c86f90dee345442c8f1501ba076c18d430d80ce0c346a68dc9905a1f8a6a6c011001e00346e48971207a40b4780806713023634814801f0dc21f743b882cf1a9a06bc80e4dbf8022003c0068dbe9e03019c18690389b7f410c67889289b63408c17789a5004240126cdc011001e003481e902d12f22f240339029003e1ec42fc860b13ce34244b48d9b1b621f746df86d50dba14c416287689b63019c0078011001a0c342fc9029003e40f481689791792182c4f38d0912d225ec61f902305de)) (q (ReplayFast.packedGroup 6 0x161468d8a55109618cc40c882f0bf2180452e8a511cca172466e8a450b2628e434b8a490ed212cc39c84590fe213544cc8bef1aea1f5452686e10da93376425882f20de2942669d07512f525363dc894c946303e41974a2d8a1a146c3b74811905a212a374c4d30b7519be3b486d6888302b405486010c65018e3378a4500ca018c83686e914b21614220884b0c1620a452e8a511aee41da3cec32d01863732220c585015a02a431940ab8882120a031c5850f5a1e7421e85771022196447480c30b1a19bc522808d011602242c285770f3a10f4408865911d203b47b1863d20d22954524844501ce28a41ac87bd12f630fc33281e1145a018c101806520c602ac0538473093a2f1c103824490232934032866f0f3a418c2228a45015a029c51884b108e629244088a510e6a1b8c63b48118cde2914032879d20c602b405384b1149211cc222863d1022251461f8cdd0cc120463748a590c7a02b40558cf50d0e297439988110f4128c6526866f0b0a15dc032879d20c610f4222906914aa1eb424e858d018623a40e281cb19a61a845168d1d16b226043de835706b635145184d1d8f3a11143378a450dd229642c2863d0cc21b847234cd38cde29148348a550156029c52886a71b622dc23cec5850ae919be337899b0dd229643288cd30f3a29442c28651149a1ba452c8d1d102629748358d089a3b36448308d3a8f3b02b4055808b011a1c643ce87a310221daa669c66f133619a43748a59015a02a42c290770fc21a4c5288633102634ea4a6cd1d14b919be5248651149a18f405680a71a4619bc335858520ee1a4c2558a5108e62532337cd2314921944526863d015a02ac053858520ee12cc258866f08e61a1c399873519a51ba62c286e8a0f7053c1cd46e9815a02a43748632a0f31bac33146e98dd22ec65d88a50a0ef28e48348a5500ca16442cb8a3d145215d42bb80e7087a418c32a88e8976320d442546e98dd228e48348a550c1629742fc8d1d133630a43de85911abe28f2374d077149a182c52e85f90116022404686011096399483c85751e6e111452286e9176141e64258a4d147a172441a88ef14a141de3058a5d015219445248a45044a408c5284cc98dea332283acbef20e717243ea507181861632837ca49104a206452c822514b935de8358d7716d2267468e506d887a11ba6bbc0ad014e35dc255506b815a02a45c650699066212a833c14f0b8141966918d16a0c710f423550618c16364282fc3e10e821fda82ec0f30aed416e175879aa0b31b8c35e4fc396323f0a82bcab920ab36945585053803603e2828c26d0db9412e196832902e2412a827c30306520ef61dd83bd00e541361828655065a0ca433d867d02e21404825c29f00e541263d686d6a08f09ac1ca82cb0dad3b361548ecca08b1f543ec86fb07522162821c7af072e0e740ba829100e5267e448899ea083140c0ba80729d6b156475a503da07617c46e78c6307821f8a81dc7e50fc20f0c63143d1965e0f443f250378a9e18c2677c6ff19dd40be1f7880aa05b1edc808502990560bac3d1495591262552813c305060e321a811c54f106a18ea810c029004e199a66dc05f12b21c0a5b8c7bd16e2336a800d0010b792e565148015002e004c499400d801a2e527fcc00d1ff13bde0068ef697f700345fd4fff801a3ffa3f3c00d0fcd17d600685f4837b00340de4e91801a3a4263cc00d18f1301e0068c069f1700347c54f1d801a3c72655c00d195532660068c989ddb00347764e0f801a383a654c00d195137e60068df89c4700347114091801a02426fac00d1be9023e006808e807b003401e4093801a024a01fc00d007d010600680409c4f0034713485b801a216a4bfc00d12fd37460068dd08e5300343944dcf801a373a6efc00d1bbd08de00682369b9b00346e64ca5801a3292631c00d18c52fce0068bf2993b003464e4977801a25da5ecc00d17b12fde0068bf696a700345a94b87801a2e1a039c00d00e52d360068b4c965f00345974b51801a2d4280dc17502d20e627f1c3491fc5404e280846aa01f13dc26b500b8f5e1632804c4f309a93fae2f58e469fa31eb42c74f33801a00f402085889e2f1ebc2c74eff851e09ba76cc7210fc5396e0b481529b970d341788b6f96de1ef26dfc50d1e2d358e195832f06ca07fa643c7af18c300346e549e7801a279a10cc1bb0431277e5c8898513bd2cce10782ab0d11279e4168e5a93bf076459d49db83b60bd418d49d798c22e6a4e9c77d0c6d273e1798db4938f17f43fa49c3875a036418f49bb844a007a4d9c1a7084526b63a187f2934b111c32186648a7b310429e49838e8624a2470c6490c9620fa3fdc5bb0a621b520bdcd630ee9026e0d7841a80d317143ea4067834e18ca018c2fd0aae23aa017c5c90fb100b644c81e48043145c343401183ba3cca007c7f5183624d2006c09b001a003c008806912e600844ef8827194600bc6508937006200b476289330af20d2c37082f100ce0044007800d138e036c3db87c90f8a1ecc1b586690c7a248c4e781e116660c6a034c00f001a004480d802113be01a44f38011001a003c0bd895b0fba273c3fd8c8720191fee008800f001a1a7480647dd8d2e2fb20bdc59302f626ca0dfc7ad0f890446293858e805720c434e87ce8043026c033802d005e00844dd83b3065d) (ReplayFast.packedGroup 6 0x184827503d80c240f281dc06120754136030904c993f018464f49e780c2279a006c06100193fe60308ff897f701845fd4fff80c23ffa3f3c0610fcd17d603085f4a02b018480a41bd80c206f2748c0611d2131e60308c78980f01846034f8b80c23e2a78ec0611e3932ae0308caa9933018464c4e0f80c2383a654c061195137e60308df89c4701847114df580c237d200ac0610029004e0308012802f018400b497f80c225fa6e8c0611ba11ca603087289b9f01846e74ddf80c2377a11bc061046d32fe0308cbe994b01846524c6380c2318a5f9c06117e532760308c9c92ef01844bb4bd980c22f625fbc06117ed2d4e0308b52970f01845c3404d80c20132027c061009d253e030894e80e701840394b4d80c22d32597c061165d2d460308b50a1ef0a244db4e5b87360e540c88e5aa1eb15542ab8b24a1e7078c5c88289062d43c603085e30bbe01ca877c32d03d600f283cc64120f143b6329865512e143ae0308ff90fc643a614e832e97d3018400b8be89c630184718861d0c36004a718c0610c3a186c00a8e3112e1439e03081f91f6619f4280904aa1cb2e5c59b8ce921c71e9c1a050e18f5a432286fc6350c7213ec2a850dd9aa22dac19f43bd80c20ef286dc29f053a0cc24e9c0ef06be28423bdc77b13a53d0e03080171e85436629585c3178216ec86bc169210d315e061810a90cf06644334c4f98ae2ef2599c349042218fc0f08665127225045cb8b37109e2314056868b067a0d045998229062e0c6c28c8181050205744328c4ea1ab01842f485ed00e51fde3fb90d39a4a02b2868c5df0b81433e36e86d5058a09ba866c061002a004c00b8920a1971b5436d8659058609ba1e8c06107a21f826f0c0610e32378463c50c980c2119479b86790cfa27f4281829d00e52e9e1b58ba6a18f149c21f84d4a18b00742678270a187018426580730bba05042de5087831e421a3c7c6350f1e18ca860c6e5153924ae3208ce50dd633343a5866319de05841428845169224ac59085fd0ba942fe13286d6a17b11fc2c3506b8d4241aa85dc5610cc942e641a905aa16f06bc31c50b591522162487c5af0b5205fc48750b38d421e8a858c3ef07da3d8a857c2e9084942b60cc8636a15701843cd879905d215346e78bd90fd542a60ca80cea14f26645934d0b8c7e342a852c3db05f20d12851c5510c6142860d38634a13f089454f413980c2189c0d682370f3d02f605e8138a13b113463b509b87b6426647589990ff1355e6ab8ccca12f14b462a4e6b9cd62a72663cbc911621fd43f885a9056e1454663509580c21a742a7802b0c620db41b5804d1ff612c421c8c26a1270be4548509189ea135a847d0030fa942365598aad14f62abc51989fb1451422e55681e114f542262e185bb02d20542843c0c902a141d6030880b20ea201a77bc06100263bda842c63f0cc1420e08280fb02593c967928d50a103186c3af8806a0ff1d84404507d80c2005400b801312e541de25784b109f211ba83ac195129d41be025824aa0d7012c1244eed85920184776407f844601fa680c6ef1a01389e3d68e268ecb01840b280728ec71d8c04c87649f5b02947d64083861e020a74ec0371d39407e1ab901e811710f404550598c8241626f9c5311be533d63238cf49b7f02946df4f2380723c8a828c65920a13ebe13e8fae9dff070c77f4f2781923c9a834c061002a004c00b892898ab018462a4eed802a3bb27ccc73b1f312fd64bc873917e941861ed8e3ea0bf00640f98dcc9fc70c243d94f01904e1f824a6c81b12993ace069831a9d4b006407b4e65969236fa723c3a513e9386606d834b063136c61a58d2e9b2303cc6bbc3630659357e1d287d69a7f07e469bc35d065134761b78e1898d73c044a54bb190361f1252ec34903c23b845e88dae94b3070c0ff4a55877e1fa2528c1e11b95293613686d6947b216475e88ea9473006407d4a35869a0c62514c6f51fc527e61f5880893d718fc75249ab86ca1f224a6c7b5189923a622b857490970bc41a044878e9e1fcc15980ac874f0e9c2434811987e19822c2cc6b0681160600d80f6888320c46c441cd9ab61fca056c63f0d1102a637c8858814f1edc3d9409d849609240e0820280cb088412040638dc22d92030c84b0b0a018451e8063015a02a44108833106a297452a8a510c6611042fc8d5f0f7a25e45e487f11a12253465a8733149a28d403287b2811b173c2e68b4880cb16140308a3d1022018c0468065039a0c2c2ba88e90117117c4fc408980320542030c0611022296468e8a5d145202b4054808b011202344258833106a295452885850b2218cc2208a390bf239942e48553013a029c69b8918813b27ac04e808b011226ac046834706be1ef47b1897b12f20bc45f788d917922cdc4d787d91d5216a43f8905f075a3aca053c0ad0152029c096812b01a2160469f857080c3204452c8d1d14ba28a42ae80ad0152022c044808d0ba22ec43ea898f131230a45e488b1109620cc52a85850c6611042fc8e650fea154c7c287bd196a0f540978347146a2ca40304bb19022296437d8bb09a8b174c3ec40618152029c0308d3b825a04ac06180fa9a3b02b405485850c1618ca68dc6790cfe08ec3564cdd8e8229261f087f2948b1bf43eb82810ee128a6514881114b2018c05680a9014e022c044808d00ca))))) (q (q (q (ReplayFast.packedGroup 6 0x35a66b48b12a38b128c27c8470a35b447c5674b2b893a10e423643f187e22cac8de91aca38707bc15051c18d3a1e7c27c846a87e32cac8de83f1002946f60cc91b3832216f28d4c1ad00e5282650691bd15e50fc61f88659236d0fc604a83f1003246a48b243f19656007450491b30caa19dc1f891c1002a05340cc85bf11e6132c13684690dae1a4c3b451c186120b1c8dfc26703a10fc61f883f3002946ce5048b2b106e46cc2dd51bd960a1b8c58551b3833246b61f380149b2b26b46928da49413007400c8a090cd611bc41b806f1b2a16ea504cb2b235a127450486770d361a5c34991b311e646dc00a8199236e00548ddc1950b1146e659c8a5ea36f0b2c16186d6a3670f542dd85f90332005462a82c303a20bbc182861323661fd44cd8c291c8a2a2c55a91b580fe2a828d9ca8f16222a941ab8a8f15fe2ce45884a09803a11bc41b91ab00de28228d8c8350f3d46be6368b10a35b0074234806f09e628248d5c199032216fa504c019141146a62bb91a782ca05428d2c8310f9140061798c2094bb0e9452e4b2ba002026404b8b2b0a4e14a46c383f4a347191c34451a195a6191c568519f961e2c2c5828a8d15fa467639a919b8c8e3022595d001012e026459583f4a30f2f643f45183893a161a800c0990612461c80083912306195433b86952319460e8c3801d23061a7423584f31879465e6db86651aca2a740f08a86a30718448c14ffd86be3ff28c1d187230640041c29197072200742dd84c30a4e134423586a1003a11ac3f48309088a466a636cb0315e22bec58789ad18da35928cdcdb70132025c00c83d5217a16242bb87ad0216087c07981d1232a074c8cd8b0315e22bec3328c6d1359466e6db8e430f7a25ec4bc8c3f179219948ccce790fe5465e30b8b2b0a4e361a8c4c81d0c61460e3089189230546565898b11151e2bd46d9901f1549461e3089186a327084469c5187a30e16ec293911496672bcc50f8a5715fa2a3455182f11665464652d8a23151e2bd457f8a29154939ee5868af91a722c026dbcdb71cf5463610f81d0a30f461c33b918d200211942338391070a051c039918f85420b94356518d8c2246248c3518ba0a21d8c29951898cee19541848099003a16ec2de84c3072211a40e8869b043d461e8008391070a30f4261814700e61a9c0f482e5054146163fa8c6d0cc1460e41b8c3ca3030ee43f4517f86520cbc1b180f8a2fb2d0c53f517b85e22ce28bcc2f11a9945de2738f46a2eb175c79ac835206d3b3e79a8d1507c23b3a8b9c26522e601cc0a386010b8545ce132826b04da1eb403784cb22ea45cc36a87110a062cbc2e0814d029e44ec00b906920fa26ee4dd8926a2eb132c132861122ea445c28186d4a2eb132c132826d18021844297814f222e024c27f8442a2e701cc2658df4a2e306540c7839ca2df2bf42e48adea2db01bc03883d2a2d720d485b4417882e02b27dac3d71f6936060fc835d066125de4168d8112ed02ae2c6858b0a5a02aa8b4c20f0e8e1a2289cc835035e0d7c89c8425186e0b8c17491670c6a18e48ac854d00a201cc0b9812ca2cf1834304913aa2730d7c0d7883522360f142a68e830c720184306860922760b8c21191390f3d44ee00a913a9d0720d47414f258c8e3c9276cc3cf1db1459680088f30b81458e2f08f1d0fc21c3c5fd816702e240042e088f30af545863ab87591ded457e039911b2241457627c8550a2b713fc88d51598a9e18e28abc3011a2945563d8832ca2a707d41985151820e3bda734c1331cd1453e1d28d5f1a320dfa8a6c3a51bc9452e0278240a29315e44fe80f6a28f18842ba514585be09028a1c4d30da944f62ca859114c944e689c913ca283154431d513f857a1e7a89ec1990a620b2c89dc013002e25ba89cc53103320b2c00a51379132217289ac4d3219d44ce03984670ae944c6037816b0aa218ca6e6cdcd01f201b40ff512f852a0bb2896d0d50aed44ae23f8588a187181c861512986d206bc0935127860e0c144b7512585760bb2891c503104e448c210816f00e60a4c1cc8395030e0c2c2ed8152a247140c14c807302d2406c1cb82b906120bb43848270839f1b6c36a81cf04dd0ec63a583b0a24303bc195511f8f7a164455f911f06a22a0a88fc347009632440d78107169e03bc88f82df05ca3bdc039847f0c12150c25584ff0c65447e0258c91020a06bc5a780ef224203f43f68241040e447c20d83b3214a2ab2890c1f503d601cc493854908fa1154255511f809632440838c55058e11fc2a183f5096208cc797511d8b9216ba3cac7950f120a8288dc3c7078a01ca88cc5770aea05c42808072a22f16f42dd8147099601ca88ac7b70b0d444e4098e069bab32fc6ea91129b571a746d551138fc61f842f98ff897a32d0c5e88996a22307b433e4d398e8634e4678510f904e17d2886c5ed046d442e0f583289d471f943f08dd58e3e3fe2046c97b12f22fbc5e48f0f011a375439f8ea29bab0f7c7e98dd510ca4112046c97917923c3c4bd8bef1fa61fd460d85fd10ca2c840469044a21309a400a510787f2201431b51058c8e2c6a3c9c6330f2618d2881c3b7076a01ca880c3c3078201ca87fc4b7169543f6222857ca07b20a481e50fb8c8233943758b7ea1f309841ca50418eae1d64009406180c24102821c0612085412e030904aa09f) (q (ReplayFast.packedGroup 6 0x489e0d79022a44b387c3de521f87b62ada6b4caf5160e2c4c6b48b1d1999483e55b8afd160a48063a18b26a3fb39e459351bd9f8a11ac27f85baa35f2ad41ed91aea33307845514fc38bc2309a6b7c2e30f3d2eee00981508f2b175c61345b38b7638d404b88f28627127490640cd819a1ce439b8af6819b2be43a18b008197032c066920f237a10e418983e71add033618980cb019a13fc1c287950b6619ac33b8fa921e20fac69d45b38f2a033427f8313070a032c59a846f08d643c413283eb1a7619645dd85b322292eee36d82cb1f8614c45dd80928f2b033427f8313070a032c1ea87950cd61a641f580a706160c248ff4d6fa22a1edc8fe858c8f2b033427f8313070a032c2e2844508de11ac2b985e121e21a8c6b783eb0f29463e6db898f132236644a9866115da2bbc6cf8aea9adf0c0c1de84a5065607bc3e08cfa8f2b28241b983d523322cca1c2c6910d3a11aa189c3131ade116433b80cb0876033427f87950bba0e14039439185860af415043858c02170c1c88385231d1e566b7867701960c4c90791bd087210ec06684ff0bba01cc90f85c307220e1415087970f2935be0658313241e48046b79224a41f10f421d86dd236e2c641c885c30332483a912d1c524020c4c21c843b019646f4906876307ce005c3088532a40348042eb80cca4170d3454c520384ca1b72900c313087610e48e286012402170a3cac795054244fc3c28533002d48068b589f0862703342eb83129adb2bd45868d6d162547f63088ef6a37b066490051b995ee45ec54349f19e4e1622402c613241a253c6c144a5860627c2189c0cd019613fc2228c27186a19ac33b84a509461a6c34988050bba01cc1898d3ba36e099436b86dd09a21da2189c5db0bba17141ea91bd1e3a467c7218e4512f625e448d8bef1792486c3ec87d5241647943fa85f908020c4c0d78d3a86270c4c2b885950f5246e2189c31301b646e68dc8a6ca37b413c3008400a323065477b4f1d96222c0c5458afb23fa2c226f9cb5307823c72402c0cd0bc7184c90140cb819a46f433585e3236e032c00e91911be6066400b40cb8196178c8de866b236e20148ddc19907e9201606585e3237a19ac8db80cd100a119490483f5032a120c2c44805986a12748dd83f48197178c8de866b019a032c2d988050da9488e55a8d4f154133161a88b388197178c8de866b236e03343dc87b32322480c878858b032a032c662803ca323006c2699190a407480c61a5221951e2a946658a76a43f180c310861f227e005a90ec5dd00e5479e90e91e70fa9178e30085e2a40b184400a45e3819a48142f1520b95a6482c56d521d9a9e486e54f8d751539485e7358b26a41726b45684d7382e605d419745e3a37a033490b8d730bc6119490484832415482604b92089ae7033490b85e3237a119433592011ae6361a90cd11b1b0135ce7ba8d731a26170a90bc0cd186a12746c3921688030ffc2008638a42f1774905521583a20242909caa915b6020c54a50b7904242da908c2f91a99483e2988016998b098c00a865919893f2e6948c290f7a2ad45458fcb15f548363dc86130b0d46f606685d7237944fe165913ea417481c2c488f3032a482604c83f4a40f162484385c2a40b006c21d9190a40712746c35201812e064447985c2a3b3209c76251c785d2474a8dec601019a20dc613801b232346442e151b38c720ffc3e451999b6e1f544c789891b322f246b48661233146460b4819102a1033630080cc93e30ef419743f1a3222c32066c9f1019a0fc43748b5f1e653f0e34e876893e327c48de80cd0cd646dc1fa8fc3237a41c63098e349f8703344f8866b236e3f0c0cc861307e93f0e06689f10cd646dc1f886e9165a12748d98947007a16224a3c94700252cb68f8920108d127c64f891bd07ea0fc406691bd13e22cb400b80130082476271ad1db0b7927c61f880cd13e20b2c8db8e3516323f0c3d68091093a41c42bb51ab95e22c4458791c715f5432e1a98a6a93e320dc8d58e3513e216ec6f9853120da01c486549f1906e27c42e0520180e2433a71ac2cb1c6a432a8ffc96f12d2007c491892923fb475c8fdcd25135903361f880cd0c0247e65af91e30b75453655a8b03161e2c248a68aa0a3ef2c448f087bc9a8f446c1838d46a3eb26b455782f3074a368c6af51f3960a2bf46d28a8ca3bb0bcc8a740cd819a47741fa809911e6473a8c2cab9230a2c4a82bcaaf20ae29ea8dacab5162246d454551f189e610ec23451ef92f625e45f78bc90fe62ae48c2cb07161a453455240cda30a0fc433587b9019947b688d832e819b184c06651eb956a2a84179837ea3d32adc58980831545479e55886e51565479658386e51619477604b88f32355394e3238e5313592ed65da89bc819b1ecc2de85bb019a478a8c2c3f107aa11148de91dd22ca053c1c287e923c616ec1f383eb0bf2184489d80172309478e479843b0125422e8458a90a3c30d345525185a0fa249c4b486410dd646128efc577239a4592772cee5160947768e891650322476e8e68576a01b0804150497392e625bc8068926a3b33bdc5e051d784222d128eac7bf0f6527c600b801313e211ba8e9c82b0f3d474641b91cf8c0216ea8e6c0c5234d308661088930f55472e0648f27234e04b25aacaf3160a2d5458551c9941a1f5a8e3c2251611) (ReplayFast.packedGroup 6 0x3792119c233059929768cc8a8c9267252435f47c184da0e7232dc5e301960c0c52e865b09fe15cc87883bd182a129232dca5d0aee41742f189330f822954065865b1f8a11ac8de90d10f6e18442418f270b19196e07680f50f820c0c230928f077a01cc3da83950f660984132865aa51f0c0c230869d077a01cc87c89728f830c0c335867708ce1ecc3e0904ea3130c0c1d98ffc9e031cd43728fde926729742f18a55019615dc78089331f8a473a192c30303d60054133821b05c20e541928240926715dc94780ed01ea417418184a308c21a848c483bd00e60e54132826112e225a48fc89331252248c4b785f906b63a6a947cf0101da03d418186a508c20ef4039839504ca09844b9860523f13c0607680f5060619dc233904f077a01cc1a3839504ca09844b8896923f217e4302896f1307260c6224a5d8bc6032c52e84ff184e30d41de86970d2635840a78f00a51b2fbc8e44cf399e635928dfc015237e380415d879ea517121c5a55289a37e086c4dd51bfa37e005252ec5e3019629748e7528796d23692518c30307663cbc51851898c0a4622942cb790d594a0e828809325031b5492c87689f872b647e0c59115913c0633b83030d36118c1de84a5072a35843b2826504c225c449189691252467400f4a5d860613cc41b83bd0cee0e546b084a5029e1d94132826123c5178e2f185b314ba3f0c7804e05844a2ab252ec5e31f8220f42d9879514ba1a747024a5d9f8220f42d9879514ba38167e2922c94bb178c2d987951c0a111425186a3250220cc31d81af24fe2bd455c8b13161a2a3c52e8aa4a5033f0423085e3107a032c07a807306c2446c4199011083a1ebc14a8328a4ff424c93f924d21193f062d98837184e473a2d9cfc10bae16ca93fd093156e2bf45858a8d1546487c1088739164e0d24696524d81062a7c54d8a7914c2084439c834f248f0f6c6968b268ff71ce434645b39f82178c34b866b0b661fec24187b71bd9459668b8a78a07f48b48b288f3012e473269ad2590ff634d27e0c5e30cee19ac7d4869723e230d4335806f1a26029a702cfc11c0a0c4c81f508da11a2a4252ec6f514b948d60f089d6a07f3f1423584ff246938162f180cb0d2e38127e0d2470bc61a5c3da866b186a47c433b8fa900de344c3d94e35865e0ca41b380f89a2717047c18d128c331ed440c903e8bc718642ed85e29a8f03f42c445e38c3238d42f186931f812dde6a391ed060a25c22f1c5e30c3213fc71a8b771f822bec5888b090e722ad433b869b236a446c1ed8b2713363f2c1a3902706512dde2f186191c6a2ddc7e0c5d718692dde27f85c50cee1274232869b16ee180488d927f230616240b987af01860ca408e80f896ef47a4300858901fa424c7218e4512f625e45f78bc9166e49347e08a7b16ee2aba7e0cd4f1f822a9293fc4ff0c0247b43d791828bc7032c30c8e350bc61194702c7b9241a38142978482a4fb0c1c4b8527ba3e634949075279956a2c0c5458afb0e863a5674a8da4a4db2ac49368a86a4eb1d0c67a8cf10fe200e415991df8a2e1b460c289348c331b4430c91df24e949de2968482a4eb490c8f891cea4d71b943b84d37a23634da927c0d1065d490e251849d0c0218cc920c589035a421c2de522f956a0f6c78e5229835e48a2915cb0d16222c1c57f919d151d442656590c18b2e29da805cab301062a7a064c0c900792ffe8608a9e8da318643684b2da4aa1fc2368c09711e63e0a30cc6191c6a19dc33580cb17fe1a5459684670ff61b4480586d7246e44242de88352455402e3ac9041002a41a4866913b1e8649b44b846d19c6a19ac596846717fe1a5434986772486025410f8f830ff6120c36892410296063c047900b03a1160e2c180cea45748ac2cf829105d2189c210522ba45e15da884d25f1c1e097c5dd4fd78c0e16f491581870f021e0c31b4b2d9c6a2ffc349866b23e22cb436a86dd0eae3e0c8844bff8c3238d4335926b1fae119c92791db17fd49ce078912c8ff713443fd527184be49be16e82a0a4db0be491cc351247149ae3008c3d1c6a1864231924f093a19dc33585bd230616243d780c9007a48568849214a4d344240e85267852e0f4a7ebd1f108d22cb436a86dd24b201bc00c8fd7012e1da2927c097249e490261ec4d11879485636b8eed242a1da2932c37d02fa04ea92ecd4d14bd0a0e3ba82830edd41c61c0837f055e095a30cd0710c3216f471a818f012e49742328483178141c6838925ca4c71d544065261976626e292fc06d028a0244137525d8c261ee42dd918323e1496e061803c9faf054488485310b7d38d63ca8e350c0e46f42de84a31fad38d63008e34a4b31b5416286dc9c6b1e542dd8e35106d495e5938aaca4ab39b439c8cb5156539b665a8aae9377004c4dd4d6d95ea39b46b649bba0fa41a400a89bb2275494e12f809124a3086c0e84da7802641f48348015124e369c00f524f812a1da4915524d9566353c54f524b84be1b5a924c1f50651491e595920c8b6716cc8b281930aed49160d39022a48748ac920c6070b7948fe1d28380a47b0d44622523b8b1a030c630523987b62ce291bc65922121b5a91ad22d0aed48ae0a0814b245601ca919d0870b1148c61088416a45f01cc13780eb012148b62dd81930b8148ae778808ea1270bc4849522986be04aa0c9c1932399))) (q (q (ReplayFast.packedGroup 6 0x44608886930c321b325b9d27513591b362de814d239e3dd45af810b0b1118660d787928b6701cc2638f32894b151c20041118bb217740398695014e12942d9830303f647b4518814f19fe030c08885c28b6717642ee80730d261a542c38c431eea170c0a782010f660e3c7f944a58bb2440c2ee80730f5a1ebc33f81f103f6261c7f9839b07aa0f9c0a785b70b66129422145b3926e24a44b8892306a245ea252c48101950c4e14d83988403194c32a803c83972bec67a8b028197005c0a685c2814f032c0e5861904022dcc05384ff0626072c237801b238a20dc30085c30bba05440c38d9684032dcc05384ff062611c40e586a31d3611bc8e2906d106e2cd430080cb0b8617740a6807324061d8c299801710661b3410041cb8626029c27f8b35241a029c27f8b73062618042ee8837166a481c05384ff16e60c4c836883708de18042ee80732406170c0a691c5166a032c2c484a50d4e1d8c29981ca894b170c8b58f2686270c4c2d9843b0c02029c21c84a48bc71e0c31c44a58b8605a49194313894a0c4c2528b73014e13fc23484392419129633b866b16e6180405384ff094a3ea421c9114894b180405384ff01961294039814702ea410c1cb83090616170c8f184d318c11296252866b0c02029c06585e3093a128c22c83870ec63e0c29985b71dc13e0e06580a70cd612942f18459070e180427f8cff08b2460c79987af1f05178e06580a70c022dcc27f91f108d21294356866b24061d8c770814d087201b427f91030bc60b9400b85330c56452e3168420894b1a445b98601014e13fc34991f108d2006c21c85c302d2452c33b84a5209e03e408e8588a2972dcc05384ff0d2647c430085c302d201cc34a80cb1fe543e61088a7e9fe720d417491031287108420e81af06e10e1e90182650b6e13444a18fe5070e0e627c1c2611e2f440c1ca4ee18b86250c7f2830b23c53b46174910305413a6e348869d08e139ee14886dc9a6b2a2457c82111cf532664138c988f8710843e1841a975b2eb45624ce39fe62b025b9c5d7014d2d565508b0f156a0e9494c4b33a2060e624a1c30904c20e72479c3610651180e3018607002d1efe18187b28403178c00e82010466115435446cd86060ecc1b086168cb7196c6938a9c8cb7349c7708a868c2f0e5415c841c8bc719dc22e8233a20608cc039446d84ba01ca1e0c2e308410e2e55f8acf0b2629aa1c4c7af0729029e053843b239d0b6e54a81e114fd08ce12e926e8397005c16d910304ba08cc15041c58a4614c43cf40a79d36178c1b9865b088a1b3469a839f014e16ec2de91f9251e2dcc25a84f311e60e2c1e0829b070a02640e291bd14121a8c8c78b32838b19ac34c918c814f3a6c2f18ca30bc634d43668ed10b820e2c1c481471f063a6c32d80cb0f7e029c3da8617002a203c67181c5039636dc1028a09073e0dcc2228b5508da1a8c40d8f1712852d566db8a09073e11145aa86a308c201cc14b82cd1e2f2ccc39991c9131e36646918661253a33ce68b8a8296ab1aa479682df06d6452a407c66b0f6508163da88171b85029e2f18e9b1a6a1b3476885c107120e7c2fc8445040a029c6db8cf3019a1fc44cd89991b322fbc8e48b54814f19ac05342058d9a178c32d8e9b1a6a1efc76885c10712051c7c190670d221a7434f838508da01c427c82050c2220c48df87ad1cbe03da3dfc6131da217e440787be9a6b1b3474d85e301961fa469a91f9251e0c2487c4d358c2634d207bc0f70aed34d67688f831e2e34d43dfced120ce17e44b4897320ce25bc34c87be9e2f3b447c185f9101e34d61849204901f1a7c833896912de1efe494919312451b3674d85e3019634d43df8b5f0b7616f488b917916e605341c5829b1e2e1ed4405880f0d9a475278bc4f3070a134478b865924293c5e279838509a202443b486d70cd625ca3dfcd351d36178c065929f1e2e0f0c1e087e100e61efc279906718c13c5e06585e3253e3c5c69a86130196178c94f9295254a47042f152958bc619ac94a91c189e6440a78bcd351d36178c348869d1f8a17041c586db0eaa470269ac5e3019638543f48d3516be445c01e804104ca3c5c1ca4d358c2634d21c9c3930db934d695080cb0bc6385469a92a3254b419c4b952a38b720e5c18589729a6b4a8406585e31c2a19ac69a85b9072e0c2c64352a18196178c70a8e9b23821ed440b87551011470674d86910bc61a747e29067124e1a7c4918929088a196c49b81e1177a25044278939179246f42fc896f0fe21ccc1088349106208a416791c0a53f41442dc87c09c2b0c2470a466f835a408a1c3c30b070e02443374e9b8c023a6a94ac5c107161b723e0c3090f813a6e2f18e9b222e09945af80cb252a0e543d78309008200f42c752959d36178c1da9116a333086c1664e9ba52a3a6a679caf5160e33cc5894e9b8bc63a6c18480cb23314a7657e919715d548161ca826724094a6e06687f0a33346649474d6f8eba207c6b7529996062c3c6798af0a31f463c8e4529795a6165453752959da2473a949cadb2523165453b528f8b7616f4279814700e5466613083b507293a6e2f1865b23f217e4768906712e224dc4948969069a184c74d896ea2f3178c88b83c10fd129465818aed153a29445434c0f9a121cdc60750d184c2074260acb0d22f22a3a5bfc6e516fe) (ReplayFast.packedGroup 6 0x5a2c1c09b0d9a4a12166c0cd0fe5026e36681110ce619a404d869b059910461da829307290b363b1922b08220334166872d09ee140c2dd85f91a6a4a6c4cd8d231852391457d8b0323ae2a2a166c071076a0a64149866d072a2ccc184814d08f608746cb82cd134d026e30086cd0222026c39684f70a0616ea04dc6cd0d5a044433986e1076a0a4c04d8aa105e23a6c57d8b030c8e2c2439a8b0f1622294c4ee82350b06171449483d5135a473c4cc84b5126f252435e49298b763dd449445838c8e1cd46ba8d59211e263c4c889890aaa155c6918d8d179233c451687f307c62c9204dc1110ce63a6c36686ad046a3f04088829305321b3437083730b061ab411a83b5019a026c06682350b7612d47ba892907aa1fcc4cc89491fde164435e8647158124a667f8394813717143ea898f131230a45e487bd0fe644f41a383d50135160e2c18aa48d9b044438e87290c02051c8c945e192f626045f78b690faa47ca2dcd0f10b790e1e17182cc85a31d6c3cf4111814e044416886510cfe16e42f086cd09ba0e1c5a98f7b078601cc265906725050e1e328829b1a760e1c7bd46cd8ca21a543c089870dad17866f987e085a3044416886cd0d3646045658b110bc21da62c88ada8d9b0b44366922a85a30444168876921da176c6d0476985a204442ed8a551b4219543298937069a1da42fc8b7e85a30444053867f17d224a408880a70cfe16e436687630d5a261c8c08b53053607c433682d112e1393e41687e092530444053867f12522fa60fb8be89b4318045af49298222029c33f86cd0d5a24a40f88be996a64602494c67f0b72261c066876303fa0a6c33682d112d224a48cd892285a3261c0fe829b0cda11ec16883e907ce005a4c1d25b01551da64c189688d9b2fdc088466d861641ea2dcca5503f62d4a168c1fd052a261c189814d231d044630080a702220b4479f865109ba19b494185b90996134413681f10dae445c0398769236e406a336c30b029e39245af85c31a7646dc26584d100e62fa400945b9814e137404980910ed21b5c132917089bb134c22186d50a5e4a02168c60105a20dcc0888b111626160c55285b90ca6195433684dd12de25ec36687fd8f7a01c41a3904e8b730b441b9811116222c4c2c18aa5014e472433f4583960e2bfc58687350c8e47944f28a5b0a122fbc4a48d751bca3aa46d086bf02c2138472088af11720ab45a28b691a4626044b287bd0ee20d5c15282d48a1325144b1897b0d0e1dbc3de848d06ae2b2c34d8a8e89bb2bfc583864723ca2c345f789491aea16d46d042d18222166406682d10b0618f42dc85f92536266c4cc899d1a4625246c687fd13ba286c57d8b09161e2c0c87681cb1a721b9405786bd0d7e1dbc28484dd085e12f40dd8e4e8ffb17e433680cd188a0d1c61945b9860603342dc87fca3ab24fc3f945b98cda195418185b9068e413c03886cd16fd16e606687bd12f22f245bf87f307aa39222c1c2d1240a0444053867f03f21ab40f981fb06061ecc83685b9029e09c419385828b730c0c05385b904e217048ea83bc8b73029c0a385b900e61524282520585a2029c33f8111239307e435681f303f61b348e451e3a1e215ea366c303029e1b345af51c9a39216f42dd814700e6475626384f1008200ec25551c986061b342db8f330b6711f422142d185a21a6c2d9860123911ff65848b0f160643b47248b5f07aa17143fe87f2a3931eb45bf814f0b8646fe7ba858696ff195432987ad040201042c745b385a2029c3008b7f0cfe07b48368b5f0b7a16ec0a385b2a32741b42de518d8b7a16ec0a384c700e5462e2398d509fcb2bf478ecb051aa22c2a5bfc1f70cfd16d62e284b50b750b4608880cd08220b4431e87b10b6a053c724839d072e17e4126839f2536266c6148e4516122c3c5bf8b028b6b16d48764e49829e2d7c7f2906c8b6b1954329863d1252302449142d18222104435680a705a219fc4c385b5029a39222dac5f90cfe261c94d899d1b1a10440668763232607f418481c1073a0e542da85b92206141429a8523002a0b3416787751a690b460888411014e0b440a6867f130e39261898309073910460668e491e390b468c680a702221ab48c981fd061206c44c380cd06e60e541ce839f02ce01cc2088a5315f62a2c5848b0f160637943728647131e26246f38b7f1a462f2416982d104aa072c94d87f311563c8a208c39f03fa07044c386ad0ec6462c00a82cd0822103c8df919ea38341b431a51bf9c8a25ec5f787d90b8a18d28c9c987019a1d8c0388295053607c46cb8f1d1666053c4b8847b231f087416680169b2f39241ca830b043a3914166898116d211ec00b8f431b2e41a223dc47b01254636053867e9c5f0ed471790d09e3b0f5478e44138c62104c319518b8a7e130c23f918a9c930f5472487f28627261c18981fc82231804088517b86be457a5f4c19522f5269e0098be88223044432880a7134e19fc0fd9170a2f705cc06749a7934e04428bcc7331de145c68369116934f19443498695014e269c8218b3f0dae120c2c385890f5e45c48b050318eb240c2836c5d92439410e26887570da90f061f383c09fe71fc43a18fee822318040884f8390ca22cc16b411182223b860538e9b8bae15d26cbcda512d133fe3d785868d9b170c27a83bd04e335841cd82c304e1)) (q (ReplayFast.packedGroup 6 0x137433f9281204e07ec265915e819f346c4bc8bc91db625e45e48cb924aa146c3f7873312f22cdc5e4897b11a62fbc17c8f69019e1b847ff87130faa05546cb88490e721d045428ad106a217444d78f9a90932a246628af8819f0be44bc8b3712f6234c614865109ba19fc36b86d5109207ec0f9824d1dfe132c1cf8383012201cc097830701d2033c19580fd068e3a12366caaf156629ec494873918121ef43d3898112f22da45e48b370d99346e066927b16fe384c3de8e1f162e346c4cc8bef1bda1f5417c8351150a2a1c53f855f0f9937b61a88a890dca2a1a68dc0cd164d2ea6516851712ca348c67a4b7f955e29ec8cd8ab0930704a404d811114aa1ab40fc89830ca23b9c33f8fff1b2e2dbc7e181f91dce194433f8fff1b2e1c443708ba90f7a41b41a3835316fe26645f787d7073e0cc4077913d14cd2ea638886e112f625e45f78bc90faa17145bfcb2724aa17e45bf921896df2a9c2c88aa893072dbc5d486e10cfe195432987ad019a2c9c4cd8c290f7a0d1c4c1915497532dbc0668ba915fa2c145648b0b241e359c4cd8d23091a33d25d4cb6f019a384c3de8347164e26645f787d70faa0e7c2e28331065248b43d78f751bd92dbe55385910b2e2aa458b8a628253026c0888129090a1a6c80590931c8639144c0897916d22f2459b86cd01063c8459346cd93f628cc5578a7b0e7230241088cdd135e1fc4324868d0a2e2ea2031cc4b17de357c0318b9a847b1ba426e85c51b5104a608886cd0136295409490930ca237cc1ed897917921fcc7908ed712f62fbc61483a51abe1b8442441298136424c088809b15220d343de897b18962abc5598739188a17e435686cd0ca229540948aa9047a19fc773871121e216e4490c7650af508f60e981f7063643c47dc412981362abc0888ab30e722a441a687bd12f22f2459b89af19ba26046c68c45146627ec366859902521b845168934825304441a687bd12f6312c35686510136295426e8d1b0cfe074c0f6823d063634bc49080d114c6041409446cd813604443668a550d3616645b78df31c27033465c4df38f7a36842c88e9b1be136861a68a9296df03344fd8a33156e2a9c5598ab115221b941a687bd1fbe31148f7853707c60f8449a46cd8d9a47a20eac59514c1044604d8a550d2a1a4c08886510e0e075455c8a8f15962dbc33f81d303f607cc86784cb09a601cc893896f028a03a406780fd16222bfc17c821106a204142c2804314ed2dbe5898ab90d2a1c1c3288a55154a0bcc1d2867f16222a3c552835703a62dba5f8d16b14ed075608887070ca21a4c34a809b14aa075433f81d303f607cc86784cb09a601cc5f88a8b158e2ad44b88307028a03a406780fd15f60be4108810514e6010c1a7858497e329540ea81110e0e194433f81fb013607cc349869517e133fe17c8cc497e3433c26580731b2e2fc453f859114f92fc61a890cf099601cc26981d317e20f6c67f4d9781ea478a69dc1450b7933fe86784cb00e6134c7e5899b0fe61fd439985f90dae497c8c94bf1954e2abc53d892112520c1c0a280e904221ef40678981180a0414116804314c5075604d81110e0e1a540ea8b0f15422ad417983a50ca20f6c4248a8b06923f2a424c8d513360df43f9824d1091075604d81110e0e1a5452a81d497d30e94179837c96cb165c53049e38b2e298a2f0c20f1ea107567228979179217840ea8aae8bc319442f08b2683ab424c7218e4512f6312c9308979166e26045b4865113f628cc53d8a9104222ce41a083e103aa178639989e283ab31143448fc90d1a3c8c324883b01622d9418d411181361a4c34a876d02222ae457f8b070c8e2b2c5478b111446279452d82f906a2084459c87bd07b20f5c4bd898112f21f346028b69166e468c67483410e8a11d405d8fb5010e21a441d88b910fe094c43581d502060b5c774411181361a5493d811101361a4c34a876d0cba17825bfc7650b792dce26d807296a723b47b345e1a4f217843de8e1f06a229f42c88a7f1463175c82e492986a229ea2f0c30f12f626044bc8c2917de234c5b48bc9166e415c5188b53148e283c5608af705f20d441ed89af164e0cf47b483b1041222540f385e11b461f5a2f0caf712f22f245938a0f148e0be45188351166e26bc1d888b30e9625ec4698bef07b63da44e88981180a0ea416b892910b2384c2f085d114da171482e8ad096a736949364a558ce6029a518ca8524022a1a494ca47141e274457b86f105f226bc59383b110b1044604d86950b32044452d89e515fe2c4455c8b13160e2a3c55282f3074a0d5c63a87bd12f62fbc62587cd1a9e357c76185671ef213bc7a341118b32044452b8afd161e2c145468aa306ae24a43de411182221b3457d8b0315422ad41ed83a5135a18044cc85bd11a604bc8f54929930225e45b48bc916e51b36722897b130225e46148bef16d22f2482b86cd153a2a6c6d28a788d9b24a43668af69253480493646cd87b647d2088c5c502222ae45898aa517e247da088d27b0222391457d8b0315422ad43a18669874a32ea088c97b130225e45f78b6917921f6482b8b27074a39aa04dc1110136160e389847ba0da180488b409b81361b3408886750ce619a42c1869b08f61cb403784f70a06419c2ba8a3088f70ecc1818293082219b41ea83e907ce087c86891ff08f6) (ReplayFast.packedGroup 6 0x1a603484511e861c343c4878b046e43c431d816b10793d0e77084509b2f365c03948df80263d0a285c50b0d0d114603280690d56114453f854f230a165430088de9fab31bc73b87f49f73031419747858ba63f52228c3510c021142341c75905c60f9c09c842088a3019403486ab0a9e46142288c450e663f62228cbf700ca01a43558683150a2bf42288fb885570aac3f982a9056608a2228c5f912f22f244bd8bef0a9e461441a8fd90e661e143ab87590fe641a41ea81a70842114431b51858e16029c740468380ca1aac3418a7f0bf2153c2ca916b14bd41ee0ef87f28d071a0c7dc48df8a9e20d47ec916b0c721d5c3ac81a717291a0e03286ab0d0617e44c08c0520f6237a8c0c7331a2d4566107874f0159449e2778660a1db165453a507b8a9e41ec1ad916b144d41ee051809f20cf084411748df92f22f244c08b69090e16640ef8c1b06a218fc4c08b6914a225e459b859911bd3f662a788351fb2412e386859e9fb301cc0d691c09ea709940394e818e16132c2ec850490c72fbc61f86ff10c64212528c039006e1a2a0efc63f12f22f244c08b69090e1fbc0c280ad0d0e00dc0ef468380ca1aac5758a831f7225e45e4898112f22da459b8a51149216643418f531d0129263a78a489ea7146c7a946838f4e06140c187f30d060d12740ca0b148624d2528c5f90a9e29441ad916b14d529462cc8a43141629442fc8e8094a326045b48a509a8b0eb46a24f538a2e3d4a679c6310e1a41b2528c7ef030a1a24343820f03bf145c49a406980ca1aac52881df19e601a27e5c97b187e3db674d8d33888a34cc0534069950e2bdc6db8fcb00d129661478a5880d33ee44bc8bc9160a1fd41ea897b106a01a41a3835b14de06bc811841f0bb2446a034ca4b14261fc43a7860100d133ce0ef8af700ca36dc6798fb9150d33ce54383510bf226045b48a8719e62a1c740c979166e26045b482110d160d0c72bc4731a8d33ce3f78d1680d320d42a78bef1cae1b840348630889f113c37f866091bf0844740834283bf294403286ab19e62a145758f6d11be077c5fb8afc91bf25ec7dc41df93a2283c523830f187e2fbc83c8d65199a33940ef844509d6058446f899b18521ef42b5835b15a22c5c53648df908a237c3f887f50e9239dc1d74f6d95d63ee44bd8f6d15fa3f2e2ed88291d453ee61a887bc9edb17e45f78ccd0b8a3cd2747c5131e7933ce2cc874319e63db44da8a2b1f721fc44cd8d2319ea355c5fb8a8c9aaf1fc44cc894917de266c6cc8d5720f235946728b8109d60a140b085111d1e3cf27dccbf70bf228ac4da8743151a3dec3de85b5128a2664678833513593dee4bd898112f230fc5f78b69179241e46b28ccd19ca33d424389ad050a13ac0b08f489edb0d443a1923099e7019454187431b6e0d443de898116d233ca7a8c1af22b13cfe1dc87ea94a32fdc5284edb99ea145c67887bd12f625e461f8c4b1792340467389ad030a0acc7a48b2101ba276c78a8d1b85e223aa528c06514a22bf45798a8d1dca2a8c1ab923094a3019468d8a509daf175c81b4e578b323ac43998e569d6320d42a786010b3e3a4683686309caf1ef44bc8bc913022da4622868723be1fca528ca87153a0d5c3de898116d225ec61f8aed1b6e407c3808af713aa284c5258a5123720eb468b83e31c8b1d347584e138bf237ee2a7916a9a3739144bd8c3f1a362a1454d8aeb1bdb078483c4d1b9c8a26045b4897b1c8636dc3a18c450bf233cc2dac94917de33342da8b80993b44f475d8a66967320d483686350c6206b42a6807293071da4565484987921fa2032c065105a3272366cb271565142625a86bc847b30a46f9411192a6267204dca871a2e2bda032c11100ca2c4c04d8ab91622295411e85090ca21b340fc835d0cfe04a43888fff224e4864269817324591b365888aa523c247dc031897a8a131a6c5658b13161a2bfc58391e50e6a191c28481f906ba212435e84b51306263c4c88d231b1a1b324c1cde51aea0e7c2e2922d0661212639a89511292348c4b186cd9eda3542284cb070c8e2c3439a8b1323ca2a948c28bef0a1108f604d806515720be40888b1116262c3457f8a2313ca296c3568a8f06a21ef459c897b07b20f5c5f78fd3047a1cec43290451fb22b6c26ec5d30ba2216211ecaff04220d4455c82f90f7a25e459b834113022da4346847301fa033e300858880cb033c57d811116121ce404d8ab5161e294c4ee8a5507b62c9c4cd8999133a348c5f788d31b1a389411e82230d362b1c26e81f90d9a194433f86e11ffe359c3b881550a720b3c7e987d71c820e7c45c835d1b020b5409480ef05460c1402780648d9b2ad457d8739164e26644a48bef161e2c0c32386e50d7a12d46fd91ce89bb2ad45878b0914a627748a68aa124463f4c35786511abe40045f484ef0dc2056c12686d70dba390426888af1cad08f60678afb02222c2439c809b156a2c9c4cd8d231a520f6c9178a8b0106084455090a51c7e1a3407e8347069e11cc5398a5509ba16343d78dec825307e43288e910cfd033e094809b022229544c184850d36346c36680cf0f7a387c424899917de29543de83470ca20d445468601047a409c26e8ded8cea1c4482544dd8ca219fc26e81fb03e6134486748498f7a2c9c92a87ef05f20d447b88848997303bc19844dd8ca2)))) (q (q (ReplayFast.packedGroup 6 0x2b5c0a58aa103422ad45aa8d5f0896111c4c789911312348c4a98bc903961af43f9851716a612f20d0cb0303be2bec3a1863f158e294c50d89dd06e60eec4a28999039633c43f98517056606140438865115e06820efcd01163a21420d0c6eb055a43ec35f83ad12a221646cc8cee82972bec3a18b0f0bf2052c55a85b5214d052e57d8743161e17e41dd89990fe60f548dc814b21e216e48c6928f0b7615ec0a68971162e1d9402784c30649052e181807103ea34da098cafb16061d0c5788b0f0dd6294c50d844d213a31b46b28517030a24e449a8b97056633c207bc03f161e17e403480f702622a840d08ab505e6052c87885b90dd216ec09784cb09a201cc0a08145134e25c43ac82e104d246645dd83d50dc2453a0a5c5f9029506862fc8fd90e1a0b9c06581de826303dc2fc80690d42019409890f10dd216ec8de84cb1b2d04c603485f901ee04c40a5c70d029504c62038fd881ef00fc587806515e22bec31f80690d422b1c111876d15ae113433780f7154204c442887011fd104c64ee8a1b14a62ad417983a5089a1abc31f85990342263c4c48d99120221cc5e488d119de2e4c2ab855503b620ec421883f10aa244c49788af10ba14f483881310b2617fc02284770931068655a82f3074a113431f87d90b8a17440d086651272250468a88c50ace0c720d0ca531a8a277442c88a905e60e94357863f143617e40ed8ebd10e62354782907081ef17e43a4803f0cde17e407b8e81014e41b40d040f7807e19bc07b8b0e847b3dd42c440f7814e01a4350806515e22b5c57d863f0bf203dc4c789891a462f240fa806d156a2b1c57d859314e605440849179164d03de0fa82e700da03dc11e466f807e17e433787498f121e2c679466fa2e2032c03482e703bf0ed40ef44078e1a101a0efc2650cda07a44b841a18cde01cc0d08d3b12e103de2e28d1101ed00fe2fc806500d21a840ef803f157e165c3a48a6a807f077c2fc80690d4200fc564859714ea1d262eb8618807f077c01f80650e9243c42ba80a70a021cba3a4c0651b6e17e403486a100e201b474d80a720262cd46998fc50dc200745ac89910faa17148fc920687772fbc61f855d0bf21bac2da90210e861d245238a0f12562b020efc06500d21a8475685f900d21a840ef87890f1a1e2c318906d053e445a0efc065007e17e403486a1014e2ce41dd8fc31b6e16643c08df312f626040ef8c3f17de2da43fe86632042357c3eb831515622aa44fd8a331db62aba3c0c2e700e2327441a911b1aed0eee7e182751b6e16641dd8df312f630fc5f7878103be1ff43eb8663204219840b0831109d623ac2b28a3b1e8d1ff63758fee83bf25e45e48a9b153a28bc0ef89ac877701b42fc8303077607d43fe897b0f0217145af917e8f032fbc6668fee807f00fc386878b0f1217e4748403f807e029c2fc878121e216e42dd84cb12413ee64288858977719648218bbb00293a0600e865722691e06034803f014e17e4337906d00e634ec2fc906d0dd2029c33780730d423a040d0c7810cb2410c91b81a10f252eee3ac923684bf20d461b40f786ba20d461b8d7706623ee407c403f81ee17e40a5803e82a3195c26984431a9237d20a5c0710bae2f6c3748fd723b500fe01f80f700d201b42fc86a102a216f42dd8c3d210e052c5dd8f752082097c7e886d682a317e4374806d106a054432c8ef120861e0c3ac8637034e00520a8c08f02a216f2854ca93128f164454a41e983d2098c15047818f021e0c318423d83ea0b9c036807106ba20d488d90a91aee49c4198894701f100fe05380690d42171401f8fc3232608f44c751938b8a0b9c35087d9106a0e7c88bcd7719393ee60d3862d208246c26bbc369035e109201fc0f70bf201a435081f5007e26245e48b6f193a2c9c3998ef10212061e32b84d313190426799902701ca35da01fc0690d423f0c0fa82e700da17e4688803f0542195c269825f208628842e18df5002e1e0c0c38638807f07d417385f91a220a84131825f007e3ee42e184d11eea004c0848588a15320d40d38c369f730c1c7dc403f807600fc1ae824081ef17e407b870d22e141463508eac93bf132c82840f780d2277c2fc85d717b62d7c88b81470bae101c1738265014e19bc41a83b51da208ec21281af01ed39261858e492152004a065c65709a6410c81880ca93bf029c2fc80690d42277c8b84e8192b616444ba49df8cde09941738b3f220608d4150866d03d216444ad466f8a9a3a02203c3bb05ce09940fa82a080d32fdc0348a8b00ca2bc457d8b0f2326101c4ef91c1088a46ba203c065080e1aac386823720da19ba8c9c069161e01945458af12326101c386847a880f2fdc0538069151601945788afb161e101c4ef91c1960615d42e28ccd131e348c6d251938b3234942fc8afb16061d0c2da8d57928a3692692cafb16061d0c52989dd1aae1fc469281ca93bf2b5c0328af1161e2a2c4ee8a1b14a62bec58186eb0c7e36944a28c3f17de00c46b2844f199a11242e989dea2870bc44394eb19c4625c432b91428c2b053c1858e4918020e7430a826b0025388e32c83091c45101e03286ab00d220d42a786011d62101c8c951b9861639228c9c759134e463e0d38638a0cb41944cd454585f221ca203c7570a8a11fc2034fd9a1e2445a7a1c2632385114632b84d30b65) (q (ReplayFast.packedGroup 6 0x1ef4300845114ea16541ac8ad912e22a8a228c60116161ce431f84508b6b2fd458544a3807e042403291ab0d4a1a9c2fc86d10bae16d43de897115460d6453a81af0c66128c74d497193761b32368c5f9007e042458587390c7e01948d586a50d4e032c36887bd0b2a29d4228c34d154611444cd899d1b32348c6c68d3318be3164239820712e1086e10d91448da300fc0848b0b00ca46ac353898112f22da45e48b3718be3164239851712e62a8c52b8a1f0b32033c07e89c1042e1b424b9c5f916161ce4228497186ba06bc025812d095603bc29a85490eea01cc167815088a30d745938ab7029630ca084c63f007e01948d586a50d4e089422889710b6a1ef44b981090fe125ce300897292e308942fc85b50f7a25c44ddc4611d3525ce2eb80cd0b76132c4b8c6cd12570d3454f46cd8bae19bc69b8e9b0296490a2dac63f1f951146112863f007e01948d586a50d4e032c36684510f7a16541a3860114e206bc025812d025603f40838105069a2a7c337892b147a1fc449c899b133234cc2da492b81de18043378105020e03f439980cd1402186492d892b03d634a4490899b24a9114631f897b12f230fc5e48d330fe24a6c3fa83d50e66114492a878b9c4618544b946cd807e032c112863f00ca46ac35286a70bf21e2c3de8595068e29c40d7804b192204b407e8107020a0d3454f866f12e228f449c8d330d9a266c4cc85b59a52348c2da80ad0d0e2c0419984731402114443984ab24b624ac2b0854303d638046d346cd8bf2285c52785990fe61b341ea818507c20ecc20d893505ca0b7c283906d231a26ea51ecbc9172e1fcc19a80ac92e30894065859514e21ef41a3804b035e04b41a68a9f01de17e43378c91020a041c07e8a1713b2293c31f85990e6603343a6874f140224d40bf861924b624ac0d881eb119224845f788d310c62acc1d38dd705f20ea451e461988a2134c8c1861922e61b7a3c5c03f0196089450b89d9149e18fc03291ab0d4a1a9c2cc897b130225e47bd8c3f16d22f2459b8b011a66121c4b8874d0fde1e2c54f893513bf060c4e0c34d19b125c64bc8bc920f51e2e11287330e9a1fbc2fc8a17149e16643378451126a05e40c1878b125625be1a98a7092570d740d7804b192204b4082925b140207ac4908ab3234e4294600820724d124865c284d125111e2e0c1878b0ffb1654538478b86ba06bc0258c91025a041492d8e85068628040f58ab3040e1e2613681d08e9318d4318849f248119be3d78e11204d186624e8837240d0c960a380f8829707d40f5906d231a2d7c4b940cb95aa089456c403f8c022fdc065803f162220d42eb8ed71596165c30c8a768197032c01f8adb00ca2c443c48835206e1aaa065c03f15b6032c55c8b1300ca2bd457f863f1622052c55283a505e60c943c48a8e89833af48ab8838829700fc58888350bb241b488d82e902961a8488b414b807e2b6c0328b110cde1aaa065c03f00ca2bd457f863f0e92032c26091950f161a840a58ada89832d7c26086e9220625bc38589de8f172c448ca87898d42157a065c03f0196175c56d40cb81960ed483640cb807e032a3a4c03f0e92462453b917516221e062cb8aca8e9300fc5888adb0b2a44e453b40cb80ca2c442e28af5019635a42268acb0cdf153c2ca8bf08cdb11242b288eb06020bfc41c45b9861243422afc591159513065af86e912de09b41848e15073606440a382371775032e2ee906d046e130413280cb0eae1d64336913b12de053429ec3090735130613280cb1de219b44b7418d8332063223dc2f10c7e07841a48da503962512238c2c3072d10de1798d1487770a443d68b4c82730b8c3ac8138864b07841ab8317118622f45ac90bb1a29077e88183e70841072e61f8c4b1d8223aa0d0c01901f105461ae81f5048103de2c88a3a807f2fdc01f40698b222afa01fc0650b3200fc07b806915e23494587406981ee00fc03486a100ca052c7568fc319c63fcc4cc8fef0c021d0c2da41098212266a07bc0f700d21a84032814b8bae473c7e28e9a821336647b640f78d5e00fc03280690d42166407b89dd1436294c57d8af1158e2c3c56b863f1afa0424550814b13321fc43fa873302a232d455a415195ae2b1c1ea859314e618543008eb10f1645aa0a5c44d0c7e30fc5f78b93089e21446a281db10b221744828ebd098223ac17b883f08ea10da084cb0f0c7e2b5c0848ab50d422b1c2c98a73196a0be44cc88eb17de157c68881af04bd0426203847a81ef00fc03280690d4203dc67181091d5a338c7e1863f0d5e052c6be8591140628ec4e28aa9152a382c17983a512f625e45f78c4b11a6218c5e48d4f074e1fd47b38e771156057c0ad831d03b641c20a5c9c113fe28dc5538abb1526052c6d087bc829725ec4bc8bef10c62f241d38d451fa904263508ead0d423f0c350810908e237cc4bd898112f22da45e4848718de1fd40a585910469052e55d8a93146e27fc4e08bef10c621446a2885907c6219207bc06500d21a848288ce3007e019403486a1021211c40a5863f01ed052e3008b3882630bac1ae883522361072084c54d230903de173870d00da03dc4cd8d23193a054430081f502120f140f440f785ce1fd41ea835d078a20d420e403f80ca01a43508599007e286c5298afb15e22b1c587863f01ee2c0c37587430262) (ReplayFast.packedGroup 6 0x38be1848e2e9f7f063c8e547ff8ffe441a7dec17322611f7e3ef91229f3320c484a4f7b80e243aa7b6c21121c9274e03689d28c530c0c7df407f861e01fa109c64b042504e631481389da301c47684f3d8ae640fa782c64722d13bfe41a90aa9c8f0bcc723415185ca0542778c721238d3b6e179923e9daf0a7c88c40ab8f5a02aa747c821202937e632c8df8932f207c4cb44df89be3a3a760c60b22cd3ac604c90c49d5b137c79e4e99905a3a62748c43b2011018614f80609d0f0da483742138e7a084c3444e818e762c82732c747042e468a731c0b320e134be697867a9c1736dc4754e0589ee1caa6cbc319086e22f2309c61317d9091e6b681f90496091c16f82209adb07cc8264d3b86de1f3a697d1f119bf496477f86dc995720cc74347958c5612cc25884390f2932663d187a10e1a1daa5d8c7b51761032e0658ace81f303140b280f88e93140c27d87a28c27184c3db87490b16337c2c3843f0a4e32644138cab201d349614e90db0652031c07c47498c261edc69286131b2e34bc6b68d3b0c261aa441987489c03402c5864d6d9a5e35b26fbc2c7044137ce58587391625374e577873915e91cc628187309adb184c6e9834706da35b23c5c6f50f1535b669d8d6d0b8a49fc552927f16262ae457a9235151d374e30988331345289632a8a249b7b495c57a4da7819a1cd45834d258d2e34926cfc59314e9366e182905e9a5f34bc3094d978f6e162c6c3881b20e934be3518d2e9afb11345654d6da05a184a15ac2b50fa935866b08ab89ad305540394d619c0a2aca69dc6130d3a34ba69bc01b021534ce1ed8aa89a5f1edc692cc430b0e3dd466f4d119cf22bd2681cad30e862b6a14ac29505361082679c3491541337e2dd90d70b8533660fb82a098db2dac8eb4c5f87da0fbc4d34c0183f619fa26bc52b09ad2fd60b3807297e313ac8934bdb9cc62a62309cbdb007e20843094bdb807e1ee46cd803e977719242294b9383ee3b9a5bfc4b516a92d7e5bf8aaf15661cd4558412986ba04a25aac6471b3d2636268898c8c271ee440582cb0c26162c4a790d91ded128e25182d496a745442c54b3986ba07ac1984b1d878a492251ecef70b1528c6172841a94031ee485e49dfa10e162a4ddc2110c8e1f347fa49978eba0fb4406497393fa1ca24b8caa921f238fa490cf63074a43323fec5010ae91e2e17c83a51b791ba61ab89968da346fc2dd46138c2606546b546cd835a18da352c7af065519b6082803c837b2da46c6873d015a0a9c3b8403f807e20b40de44a3921622e2228c1d515290b062ca8ad0838f0b040e382208667053c049432581de37da140c82d1a0506de1b180ef021306ac5a740658ffa2b5201fc10908a247dc01f80650d4a46ac08486a7036e29dc2ca8adb0c0225c20dbc03f00ca1a948d5810908a21ef43538a3115b61804192866f128a0d1c5868af516261bd457f863f144627942428281131e36646b68c170ac2112443981b706660bf43448c5b10763e62140c1af0faa0a042e281f50c6615248af445180ca042457a8aff0c7e25ec61f8b13007e2c3460b8d6d0dea279452d8599064a2a940f18bef0fae1f541d6831109d640ac7a3432580ca00fc352860102122c4c57a8aff161a30fc60b863f1ada1bd451189e514b61a9c187897115b6113c5f787d70faa0a142e989b70cda2162140ccdf0fad052e58b814b08ae409a0a5cb1720ba456c7fe4109807e01948d586a50d4e04245758aef0e72052c3f88c45133634a4614920b0c0225c48d68dd3159d052e3008af315d62bbc39c8a0b14862734111859902962a641408a6b06b21ef44bd898112f22fbc6258d8d16d22f2475487f3030a0bc466e8931126a0c945168acf0dc2175c5ed80a71f790c9639c87f3030a0d641788e2519ba34bc49a81e5145a226c37d8e4085032a645058a430b320da40d7804b025a04ac90580d1020e0bc43de8c7512f20e7c5e48b370fe633744d783d5126a106c28382df1ded052e3008971159e052c4cd8d291852447c6e9414b95d62bbc39c87f307aa0a0492b835d0c020ecc0a58d6123720c9419842818fe606141ea835d1416290c2cc81af009604ac92b810719ba0ecc6b0893508a2141c77b4109807e01948d586a50d4e042457c8afd0dea0a0430084a31536348457e8af912f625e45f78bc90faa357c3f88cc10fea171455787330dd20f543c544a38c022bf457c835d12e22b442ca8a6d035e128c6ac87f10b6b17144ce86331b1a14d43b7428195fa2be437a82810f7a0d1c2da834d153516d62fc8afd15f225c4568859514da06bc025812b020e128c2da8999133a2fbc6c687d50ede171430cc5350c6516d65078a470b3233743f98b2707aa061455789350766141c594845120d1128e02581af0256041c39980cd0cde28c40d7804b025a04ac07280ef0946195c30c44a3a4b607ac32c8921210e30042de906924a641b2140cafd15f21bd44e88a0f148e16644bd898112f22fbc6c68bc9166e1f543eb8a2d05021d043f784a3126a277c54d428182c21dc43b787f305023b342738e6489470d7457e8af90dea25ec5f787d7073e1f542e289811b1a28b42fc8a0f148e16640668741187a24d48e785bd02f2132c83486cd15a211442ca8a6c88a30b7c0d7804b025a106c1f391cc821300fc03291ab0d4a1a9c08484a30b6a))) (q (q (ReplayFast.packedGroup 6 0x12ac0a8845500e5086e877821b087b041c0828c7f0d4600fc0db815306d2012c29f876305be0b1c120815103d601cc01e8455099211f421e84428ec73bdc1fa847f07660c0c1cd826504da01cc01e8455191d14fe1f68ef7072311fc907421ba1de31fc34d814b020e0414350836900961c9c1c8803d0a7e07ac8e28b2b106e086c77b920f0ec618242994391836e052c63f86a3007e1a6c025801d08fa10f470884ab08aa446c03981f502a20e441104e11a38a110c278851f09b110f623e810700961eb43d8843d1c2212ac2918c5502a215248bd50ef820e04141b4804b21de14fc23e84ab0a9245fa919cb0915f62d14581517f86d245fc5a781a9242945fe1b480ef023248ba29fd027007a07ac10d8ef708fe12ac29f911b065143be083810506d2012c8bf8119035243bc77b921508aa00f40f5821aa1df0264877801d08aa0884915c15100e543be81390eea2ff052c63f869b1656041c1b4804b169e03bc917845524b607ac10d8ef70c1245fa907c7b90c36161a01fc191007d45fe2a484ab184e18ca83bc1eb060a0f248bf4c7f820e483c1b4804b01e603bc08c8c7f24b648ac23e84ae98ff00740f58d6d18fe005423f9076a457496c22a911b00e60b94915522fa23628c4039522d903e30da915d21d0442092290ec099012a0b7c1248c550835485688d915300e5483e0d7920d86d22d3a759c35905ee3aca903cc3f20f2076c6808bef0c8233346728bf106220eb4475885d1d6a3d1a902c7e109fa18ea900c5250a6218e28ffc0b502ba2cea8fdc0f500da44b28fcc1750aed47de34b90e0a397154c57451718792209c3f14ff98bde3fe25efcbdf20ea44527d9caab1abe2a5a6d3c6511ffe19fc0fd81f3219e13d40394d7d80961a6c1234a3d9b4e2bfa302cadb1afa2bd2199d1cb15ad09be3288fb2832306443028821147a02643af833304de201a844c299053e108251ec8211479310e0fd867a947b18143dc8e071c6a28f40ca8c42866713443af8605170a45c42e181870665308e37886f310b925a600b8013002a25a2402c6fb1845064630288211c0e06444024e359c0e0b2c6c14bc1808e0b5445d8916931b35cc71a452786963e720c8c1950322149c5e0426f89a21eb44c686df2112006413744dd9fa613747e551db8e7a476a8fac81f24c547be74381c10441478e09d8380a3bf07e41b18328a3b7085c05651cb958e113457851c9970e471e0fb8072a3871074211910322360a7c0b683d282431084090841c8a4f149c2e151c1951a1bd454451bf86e2106a874c06121d131765798c5d15f9422604b84d12111444634d9110990f0d341a98a60818f031c643509183ee090a293c527087e4242715c3691c5546f6146841aa3730a7c39551af960a190457951ad87da1d844064ee783f63b9a8d3c65503e219ea3f4cbfb00e61fa414d867aa33303cc1985197883e499c2115195a51a25ea8c9caf31546407c546518d8612321a8c2c3b505ba106a8c1cb0315e21bac58751798ca243226e6cdcd132945d671f8ab29ab7356c3f85173898e17028b4c2650e1a1b5a8b3c2610735044635e81110fe5458e4138dbaa2c30bc454c515f95b62b2c83dc59314ed34ee29086388c2b20bc69d46138f6e180430988331d8a41bc30a907aa2b7458411b86daa2af43ec53a51518c8e1afa8a7c2f1228b0844696513984221ce469651359c2e1ca2898c1ad0c7537fe6ff87f4a24f1ebc3d6826b1bbd448e56c8d9f1591080e14e8202a23f2ab45578ab91566089455b511d8dca303a88cc16b0849445e32882651ffe1b72883d0170d5130565838c15154938661788e18a1f729b4538822514d543c633e829d0cf143ae1f5880aa13f2a6c5528aa3213e2a623e5c3610f95340e6818ad0a1cb20c486dc7b718a543664ea8a1314962d2a86bc9cd1416290c5a54e498a061cb230ac7b70b0e162c23f847d1f123ccc92d861507ce3922868c36b182143361b584e48fbf209c3ef8dba9fc719547f1447188e20e6a100c58b0b0e041423e82011fc63182862cc61020a163284ac6eb15393e261848f88a0f7161c2c5907b08fe4252837c5870b163dd483750bd8e5219e285dc563063142ae34c8365048d425679390918b8642442de508187aa26b283fd1fb19e941ee2c3858b087e41be79385c2a0bf1a8c3e24d2d9a5a1fca7cecf9d0fb1414617e883ea02b4054568504f8a961e8a826c06f00da1cb2822c651060607cc3c443bd86060ef4827832b03f603bc03950438cfe029c33d43f387e6202a820c4d30dbd40fe23984a8a057109415e841ea02b032c56d4e5585f23952807c1f90d3619f46b690e708b249f27c8c6511f21402e19481fb22f5402641a82e30e0e1d643cd4ff5810637a61b58de89a771a7c69d4c81905e1a742a78c809fe70fb483f402b86da00aa7f4c84d19693f663da83ed102e1d74404495b8026005c00a895a9faf1cd45694fd585ca07dc7434fd192a621c20d2c1a50c69143628d850d0ee522de2a788b68df31be40f18b909f973f4c8224f8b904a3e2a3efc7df194537863498de093a70f1c4e94ed98aa644726d3c76d1b4d3b5e0308ed69d471ee48404ca9a2c632a2658c8291db2373c7514977905a25dc6588bd89f5b40847d64e49829e39226edd0211bb53f0e32e91969f07028c7c1461787ce185a138c30304e1) (ReplayFast.packedGroup 6 0x267e4cf85a896a319e422e807294231a64683478d8792318c390878d223228421e8cdcf176d00365a8870f07a22ebc00681751b4d03a6074808ea4f7209c29d430786060c1c867843b011d3ea620f8425057a0bb273dc6510e1e2ebc3f0817500e60a6c73d8fa88e2b1c543f08b750fd313fc3f45279849a1b6a93bc89111ad49d64178d3c8eb31d5c3ac80128a171cec285876e98fb0d241788d4118fa2d5a937c3030735338617c8ce0a0df1edc1818ca107660d8452c832b072a41f41cd83e7002603140b28f2702a641bc2c6526d8332004a8fccf81072d440627f8578a07703c48fc45f3a202208c2f9903a9ff30db45ea47e787a23fe43f35269958a2b2455f82251581499e47b804e88230e5c208816900e503ae075808ea47b15d42bb84611f02440c1cb4db185e236c229ec26d0a7948c63a783dd0fe51b3641a86cc9d3f192474f51c587de0fb4009511188ca4442033c60d00cd44ce86a9132a27719ec33c81fb1dc7119c0394c9d993a29cc7718ad6a15b1ebc194507d87d20e52834c3e90025404e03982e51aed3f5e1a98a769b7306646dc4f8f905a069c856841e9ef71cdc5844f6386ba388488d91c48a0314042bd4f338e1615343cc4ef7a2060fa42104ec195b617245744e6795ae17245724e5b94f2390c5e3c211178d38d64168bd9083d389e5878d5b16210a3614682ec9c372be49188a889b3b03d40394be197922cdc65a8be11d09010602580409afb154c8474d639b4a2dac49349db83b6001c4ed831702ba399a64cc3631af9187630e861b0025324601a803710950ade3f882b70fe9304e1b48c12991b22ac41d813720e10f0e7198bfb0be20f0c3f24c618ca21c3c5cac7e10cf213fc63c47e78fca17c43f3498d9fae2b520e1c36117a902464138090812715d42bb85010ec9024604986130121024e1df87e30fca140c5a883030032024c3f380730c5203147bd409380da05cc6b14091877e1f8c3f2850316a20c0c72d82931ba201cc4c681730386358a047c0930122023c0094b5186060efc3f187e5175e2fec39281691ae607cc13849bf8cea32e24d3c7b710363fcc751801307de187472e49758c1638d21e7c3cf0fc5256e18d831702ba0a244df492786a20844830492384222486637874d0a2e1a3246fc7a90f4a345c3f78cc48fd31c3c3288f8e802f005c719446f8b5e138c3ea428f8e661b6a0d5c8cb0b8a3a0a020c54f0d4212c200bcb511919004e00b8013002a007c3db8c60807703c40d58124803f269c01d80150026005c020801f1e6631842fc90690f7244ec39c8c448077005400b801300763bdc1a8892306a632445ca4041934e005400b8013008200ec77b828f124225d42c8895b1c4e3ccc34986a1191e17e4760906908de20dc46f806f0fd248f2490c28f134e00fc8348015002e004c020803b1dee249c647895b0b2e389c7998b950bf23b0458b85750af23d8c86a85eb01a20bc41a6907d18ea311449087330e8645a44b44c8f8a9e12aa493d069002a005c0098ef7088a3a4464c8b950b2e256c7138f330d261a842fc8ec1124e237c70f82110f7a311469c897b0e6625a461f8c8f0da932668348c99002a005c009804100763bdc6ce858899333a4482e8f63002a005c0098ef71c4e3ccc2fc8ec10aee0d340788c450fd31ccc3a18df512d10a3e4d38015002e004c020803b1dee499c4ad85910b2e389c7998975172a182c834858d0f5e326480984671b3a15dc82e80d101e23d8c3f480731c362e1c1a682f120fa0a3c14d8c75073624826cec6231b3932662ba914721aa187c1748c98a027005c00a801312b63ccc76086010b2225d42cb8b951dee17e47138e9108d6404c2f4905d1ec60d3462287330e861b544b45267802a005c00980410076153c2584b3d90562cf285fc7ad0e2642fa931c4730b1141be296847f20dd49862bc84ff0aed497e0ba85f6a4af13e427f8636a4ab0e7c0174be58f6e2f92929c7af0f5a0d74873524989721d1435e4fed906637a273dc06102ea195c33f84ff087639ec0394fa388be15ec030867e9d37144c25f4dcd8aea1f843f2850117b1295652a8e9a932b3e8c7f640c3932a030c6e64db39b662c4a921cadd15ce1bac57052418b92475291fc60b0c6148d67648339012e315a907c21108ee1cec3464e1b8c02386a8f7c7d50fb2138c0ac90f6a2ff45fc62b5149a29243ba8b3c30922cd4636413918ca293452476451c5a49201ca764c7b71d9146363db905f1a7a1f2480b869906ca43bc8a48ec99d9230e28a4d14922ff025c0cb83392229452662b810b0aee006c2f9846aa257208c69e50ef8f6e15e48a480c3003630e493b858ca0ef20c476246f7888a421457f40a98dee02a2708c61315d1323e3709084991b1f9438b8dce98ff2bfc108884a86170c2c8c64c2f8d2e2bfc57a81e1182d2cae23a84771645043e178893912822cdc42788c5109608b4087831a8ec720c461747038c1244aa326d0190c9a1c0a29fc42905ea1c0c21ec64f11d5086e3d88442836f0da402591ef0491041656f8add044a2b8a01ecdfd06d2012c63f869b0d4600fc0a58105036e086c1e49077007a11f429f866f0b0e323419487ad023207d411c80730836115421e8e11095514fe0a581b70436041483b803d08fa0f24083804b0a7e3bdc16f882d1aed14fe04c85230442)) (q (ReplayFast.packedGroup 6 0x187436891131b06025c4a788030b0d1b46409861d238a39744068ab50da21d9a652c2eb0a9e1a8447a87a30e121c643908c63194a1b340d6818d8a62063421082cb00251b465f986d114c62dbc3058f508da32fcc3684fa790c64a2a755c2f701ae0c6a725c7a50f52072a723cfff2275380686a85749a33357c68c8be89be71cd48a84d1d88a615c2683c821174528962bb8f3101cd1f2e5aa859d0fa91936001864c821f0d3c087450b8c7e142a182c02523fd07463239248829f0c140e840ed8322392a047c0ed011d050e0a1808e8293052404740e381c6023a073c0e7011d0396072808e81f7053c04740c5818a023a057c0af011d006e00d80fa82a7006c0a940198032054a085c01902151f0e5338a69005e29d2387ca810b9229fa368c59515511aee2a1847f095119d61858c5083db43340f6416d952e020c555416382da058c29e41ed8fba07b2291ca8122722b7a0f6c1ed134e1c3c00a86750e263ffc38887070dc2380429186bb15fe2a945748a8f15b6172417883490faa3eac5ab46bb8a4638040d688330da2020c35d8ad115822abc8818fa906da3aaa368ca971e42490454a46bb8a46380435d873915122b5457187b706920bc47d390728d7720cc8ea85c50d75148e5898aa315fa2a346f98d0683db2fb474587dd144a0f544d38675002a1c4c7ff87110e1e1c1c37081ed220606b43e182ed057220cc80d86ba83db0f544198523035a1f0c17680990aa2428c31d85f90b8a1b443e581ec8a4720cc92f816d1c8e108c68e863b0a4618d2723c2ed01324502512ca251ffe1c443838e01906617b435dc1ad0d75341e1788349228930f63da83f38c3a0fcc0094a258d2e45e249fc16d02d60cba0e8c1f303a11f2e49f8b2c8ceb1c4488d83610f6e1c4c7ff87070f961a6433a833102d620cc7d446d196262adc57e8a8d14ea487c17c8df31a0d1b2e8b78ad08b071094897841e894337cc57e41ed95722b6c53b8a8f154a0d5406d8e46802b1c4c8368fff239e180400a85bd09a605160a2808e81d335b4074832a802b184c389906d0b0606447ff87110e1e1c1c3708651239e180461e90c30d9616f400a876502ce058c25087af0aee28940f68e0103e618643684e0183a247b41639125237d07b60f69250944b15dc8bd86330a6a154490686d1a3d246d47218e00894318042de8191144a162c79386d10b0e18cc29a84a11f7e0d1c1b491e9236a3cdc700d2131c0248e455c8aa5074a391c2b688caa473424c91c8aaf0e723f7a91cc08314f248e454d525d907a2b6a8afc1af0c6515963d287d50aca19820b7c503083e10740b7829900e544be15e912ea2af03f4764514980da49ca895c2f10c7e0d246a150ff842222844648945133208a44d7915912423e0a7fbc21106923fda5a5c135169542ae078857c99ef0bc40f08cf6985f1a8c586909f185e2a3a82bce1d19ea3e2e2fc8473222937565838aa5161a2bd47d88a8e878720941e142c7858e087a6a6c097034e183486f4d1da2da102c92f914092d7455c53b461b8c361d6c6c1490b8ebe1d840094823953e242c54c478d94de4974536477995aa29fc5698d4d15a11a7e3db927a8be71a6468e90ab06ca499a25cc4b921fd06fe7c587c881b3476406c88230be61e346ea8ad081b317cc4118dd50be602443c680d922561a7c0df8acf14fe299c55490f90c7e0d3c6708779197d17ce3c680d922561a7434f9057229217cc55d8a7f15a2299c54a82db21f218fc1aa804305e225aa8a4c78d22561a740df915f22922b428afd09320ae1e3406c912b0d3a1a7c31f9295157629fc5338a9505b643e41aa915ea52b44ac34e81bf2291457e021896aa0af1e34895869d037e4524567478d81b244ac34e869f037e15743bc878d207a279c8498e0b1192251482b91d922be4a343db8bd5068e0f6c5ab8e8d9d1a29f23c6d12b0d3e06fc411878ca51b3aac56051718bde2f62755c59314d93a362c98a5e9947164c53040d9a3b203642a9912b0d3a184c5f9928e81b344ac3098bf3037e4a7434f882301b20b6c3c6c36107921e343f140d997e644ac34f8613254243e44e2869d253e06fc94e929910463b1494a834f008608b44508c3f01b23a348b8928c81b3184c5f98acd140628ec895869f253206fc94e81e106aa4a8434e929f0f521e943b687d1187e312c6a08665062e0c6c2258e8d051203646518aa90f521e94757885d1d6a082c75552a195be154c568529f957a154c55d529d95ba154c56752999502154c53f529594ce154c5344cbf9a662b6a2f9c8230be632fa947cabd14d2164c566528d952e154c54a51cb812e02543b54c7987de10825cacab905e62a923e3d1cb15b506fe41186910e3206fc5ca87ad0f8e10243f14b958e321a444118b94837f1c6434888230f4606fc6598c78837f1a4441181be85770b2415d879aa5131ed440d89f892172a4c67c8a948a27144c12a88af1216021c2fe84dea147437c037816f21454a160d7883508491cbe281829d046e1ca4397528385c649fe1f68422a4fb2fbc46c87d90b560e7c0978398a4ef2a1c3758a828823140c0308410a15f373c1e590aea23306bc415835f079230dc21289d305d2318c6e7884899d717ac6754e7b8e6e359a183c305060d32e61b18cb89b4f0e0c93b85ae9a0f0d3c8a247158e2a39ea4dfc9bf1ffd) (ReplayFast.packedGroup 6 0x1f542228f4a923341d42c348178f7218745008b52902714bc3b5420589fe418a053c817040a186c61e402b9232430c40990950fa200ec8c1802b141a20c46358db718f644943708ba724ee41dc10882f11a7a3b1484590ef0086029c764924301fa212c2c288c903c2312c4758e9f1416290c498855b002124663e8803b230611045064813941a1f4401d91830a2b1edc6c9402b8fa200ec8c1802b1b662834418894e80571fb43e8803b230628340158ba70a2900ae3e8803b2306246488386132486172450688310056247c86145158fa200ec8c19107141a20c4370908b009a164c861869d0a9e32047cc87991c521daa219ca0d0fa200ec8c188310bf210cc88386132486172448c8f992186247c2c9908a88671f442198db3141a00ec8c18c6b0eda24643758701174e284c93b90771b560bc40f0912b21fd10ce21985150fa200ec40991828a2b28343e8803b230617e4219908b220e3e642c990c288671f4401d8f2d23050cde19b88ea80772834370851517ba153c72586e1141a20d45ee854f0fa222c483b87bd12f22f2401d804d0a2a17e43dd8db30fe21ccc8d887990b3e0b8c01f92430866441c86a863b248a06b400980730a5a2862458c83505d62ec228aca0d106a31ac6db86e10fa2145493b90770f7a26045b488b12186153c60991810b3d304e50688b1218600ec8458835182616548834fd98de638744d68f4919e9304e86a903697bb22c48614bb18a9e42ca458c03b0b2e422a28aca0d0076422c4588514968f173c5a34515941a0bac01d908b106a1b843d186a10a2922c62a785158b2e430a01dca0d106a06bc28a910700763d4489782d900e20ba42e28bb117ba35dc1cf911b1162232a5eec7bb141a1b843e890770d56232c3cd8ffb073e0b2c2104bb18fa214548838a0d106a00ec16c916b0a8e171489782e9035e265c00983ef18f2304c1cf8bb0807706bc50688350f761b8401d861d05c60fb46098fd880771b845068835035e17e428a91070f761f446d98bdd20ee3114399803b0c76065e2cf90d4807720d42a6854f0a8e1aac028879b05d20b8c0398013032e00ea5eec7d11b661b845068835035e17e41758c13038a35dc1ea81990fea004c4cd913f185215343de911b11630d3484a4515a28217e40d78a0d106a1b843e88601248644e42a78e5d1b6610cc4c48979005e1ef41cf834717ba41da219c5530b92449450687d1179222c43f887f5056e25b42d4873302fa145447a908d20ee10ca8a0ca0d106a3d4489cc591218544be86a82d89fb335bc3ae854f0d561e6a7e1c54705a1303660688cc9b5740b484a4813941a2e9c93b87d112321bac57b821120ee422c6d5894d2186425402181e11026313a48fc44d00560db42a9861500a23bcc0688571123e2d645f28fc2929f1ed47ec861b129d3c6e1788c031c311e1e0d388350f0e153477b443380a6173c46581590b5a16ac21985150d6212fc5098f1aa24b1bfc3788aec857b0af400942d1903e0b427fdc79b12ce1daa635caeb0dd62bda5d8d0771195246650687d11b6e44948458bb1220e184c921929d0b9240b484a80db22c2345448c8571071611145d3854f009a3fea5d8d02d0fa22ec46d99125141a2e9c93b907715d62bb48b08211088243bc7648da501fa31aa5d8ca0d224a25346d58bb10c164454877923524c22cd2892c7bb0fa2460c1b687d123061edc8d28a0ca1470ba486a412386be446c0778123083d10f617d843ca11b4234576870121b1423637986eb21ad41de851927720ee0d448c15077a11a41dc504510795a61bac56750c395861bac55f50a3951a428c1a48aa2a1472a348468a0906a2460c4188be4a12b425454c508da11a2a341a78a74a11b49dc1a7908b94de1bac5354fbf906a446c20f841d035a3eae17480729dfb1874406418f9dfa063c00c4efd8192063c0a94c79834e31e272ed16b1c9735bc30e40a990b202a40f18666804331bc3a680209ac30d3417889ae995b1d345df423f85e20d341d6823f11952e8631f8c3f17de23ac60b83110fad29560d788351825253e8e2861d10151b46656808e89cb1b443ee8aa709ca2aa44198ec5129d26f63488ba089cb40b455784e514f635845598a911c962ae47458a630e720d2484982110da226f451989fb10662f7c55380431a7a43bc6a68a5508be3b240858aab01fa02bc42585851192233469481d71d3e30145b4899b107634b4117868d165a3b347914e4b90363cb43688bdf09ca29ec54883491ac22acc557821121de3b244d380fd156231b44254d61a1ca1b425efd1f71df913961b584e50da125d6329808e8da31b4440cc8190f6a182c5ef4813888a43ba368c813174e29ec55782110da21edc4098aad12ea03f42c6847318b625148958d93152125d64098aaf042249d434e8aa704461edc4188ec5189a1f24531909321160d1c021858490272abc6b08ab710061b420dfc825037d200e41285eb1b991b463688a630c262abc5548aab0aa62ab431f8593154e40b454890931a2a22f46d88fed21151b463688803155d1b4640986d1156e206c3da8c4d1bd21d8c84646d193ce1b42409caa910262a9c3da859314c62ec440c910690272aa45538813129f164c5314813902e3b12401c36d0f6e2f5455b91a51ac11a163d3868506811d9e0ed8e4b08511b4640989751026)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b5c4c38f578d2a416a5a5c29713ba286c4d488d317d24004128813316953ca63e68afa946b234c75086b71469353e2d18eb5036a3b6a6a5c6db0daa09343d68d4b06f928d67348380852f206414b47b5850e44dc0dc42978f6a0a5c5f78af5001a357c37a8ba716191f3e1b587ce8f6b0a5c3da90d1103200323dac2970f6a4334006429798962fbc1d282f3052e28d418c80d11ead28d64198b9c8cbf0c3c4a7834b14bd15a6040813a852f184c6258297159a3a2c7318a68852f0a5c18783730ad22b3c87287ed219a484a2b4cbef074a00ba14bcbef074a1f4414b89d115a2283c56f86cb25421f6c37586ff0e0226a44698c4b074a0bcc73084290c86197c73490711e5242d214bc3a505e6089431f88eb052e2b345718569174e4a622b4cc4b187e07842b4831c852f2fbc2a98ad51a9e20c42a988d318960e943e882f3061e0dcc2d1837f174e0f5416d870f052e36bc1aa8a66935328d406889a8946b28d4529807900ee01d402b805300aa312c5f783a505e60c6418e834703a643c45278349069628ac5138f2d1f36296c1128a431abe1a6460886e10f5a19ea878c8311d8a0d2c5134a3598960e9417989a901a228d286fc8ad20e126a65f789a91eae28ea79ec0d1063a074c82186810ca23cf27a6cc4b1e9927a619c858693532fbc6a785c9147e26a43098a529353312c1d282f31352159c51a49a985e60e942e48c4b1352035c51a49a985e623ac5f78d5f00ee01d402988d313522224456813b1f5e3b6a4d4c2f311d627a44d490df107e192c52350df8c92291a0dcc65f037113ae27684eb0fb5430e2e788caa16720b42fa509585c620d40d792850846018489f508d80e201b42fb490f9692138c276890f0ae1422e2e28d54a0ef115c2c085789fb32e9c0064f5f801a2a3c1ab8b109de70d445474b5d829a2d72708c3a320e12f0e5e187769bab19e4878872c9aa711e428885170b510bfe17f8d149957226c0f24b678f620bbc5b34ca981ce15e262bc01d0cb217ca627c6f11fb130be14d817100e530561128ae6980f089437a916f0fa92f46849924c909b21348394a0595c2172456948f38a92118c259482781d615da401c30b0f651e2e0798c068db3047476445158a2a43ba1f8d12b128900360068b0d0a2a2a3c552800d161a1e2c93a869115ea078457f882f07e22b2c3db87c9068e1b6453b90ef008611141088c4e8db31edc0068b0d105e397a245c48b195d0d960738576801b20cc36c8af50f162bfc3b68365001a2c4c1f88a8f0f6e3a2c3e48347042240b46a68aa521de0bc422f8ec90cea03f462b84e5068215dc1d28d5311911e2e1f888f3159500364128ca900191b663b683650db2279c58946d98cba1f441f8846b15b6184c302469d834e3bda1f8c83307e240b455243f19a7a1a741b289e7161a1f7457a8aff151e2c4c3c58b13061e1f741f8429799560db40d78423083e45b414b807302ea05c431d8ef3094e01422f9c6d70dba14ac26a4365961a2c1c36c898f1b320d9455288030be62b2c7f68a8f1686281457a45f3960e1b644c78b0d104e2a3c69185f2904f2f4440186d9131e36645838b0d15ea33e44134bd18d3e200e1b28bd1160e1b644c78d99182a3e7c691846b0f6e20cc29d8802982b2c4c4198bed1ebe30ba5e8cb0706ca1b644c788f315962c345528d990fba2bd45a18fed151d23ce56d8e8b20f5200e547907715fd0d961b28a8f0db2263c6918b07161a17ce8eb8afe86cb17cc1b286d9131e36645838b0d15ea23dc5658cf908d62b6a36cc7b720221b644018b13160e2bd45868aa510663a2c53b834b0f6e1f241b58a8f17a20fc2401cc1510062b6a36ccc1515b62c1c58688f3154a20cc7af8d3d05e21a6457f8a8f23ae08441a4894b1d1643bc46786d91d9123ce8088c1515b647ec3d79133078a07ec4794827a3b22b6c5868b07231a2a3c3db81c314ee2a941aa882715fe2b6c69e91d7128a252c89588cf15ea31fc5ef91571b2530562ae8e110c262c4c3e38bed104a30543db902d0f922a941b582f11ba9305634c8aff205a305283bc6471a2d38465838b0d0dca1f542e48e10a0eb023c19542058aee08142bc50578aa61f327e7cae30e6e2b827cfcf9f019a20645864fa38cd615e27cfc0cd1f3e20645834f9f819a1cd440c8afe9f332bf45858735160928f651e8b0c802f209400b4e818f6e44542c6860d1a6d398e1d28e189c971cdc82c4db387563f3c7cf4dab8792160c1944d5397de354a6c9c69721dd301e64081fb180e15e4195845f204d32061968c81066134ee07080071cc534ae25f85a899931cfc2fd8c4499031ec47d1902692eb19544ba4c7b8f62409c635c45f0cfd2dae931868c93972dac5ab446b9d1640b4635846b0c4217a42f68c39222a169c4e5857888d740b474585750aee31ec21c846b00de3a9492d8ec898f73a2c2bb87b7222a16343068c5698d73a2c3db8c6b222a16343068c3d18ae4982635cd3d1a563a2c91a902d1d1643ba61ec7b7222a16343068c571a6e11ac2bc460596262bd457f860515d218fc2e48cc89827173c42e4bdd8c16361c69d90de8e7b1cf47404bb180e6435431884f90ae90f461e583d096a70b2c8c84a198c16201a506c1a700251c563ed85a10d7900360068714929f0d241a78a60923f247c4cc894520ad247e61f8bef0cc2) (q (ReplayFast.packedGroup 6 0xa5c50d8507012e02dc013876113522fbc1d28d5f0fb21b842778287007e2b942e78e7716962c0c66d875903c21e7c1758a8a8ad3141c05b80270ec20a5c4d48bef074a357c3ec84ef050e00fc2b4855d0ef627bc534853f0b9e336c42e81e10a411dee05b8bef1abe0a1c1d287d909de009c4d48c4b05e60d6449887bd1e8e0f6c7ae4569816e2fbc6af8287074a1f6427780271352312c3e882f30f860d642ca89310f7a280c5668e771eb90e062a3883517de0e946af87d90dc217143cc85310c6104560d78115250909f62d18f46822b151c4b387a112fa01843bd40b798960bcc1d2831d004a36bc3b089a911a62fbc6af87d909de057c08a865d016e09f44228cdb111621ec2b4835911d61adc1be838102fa02cc470813a8ad30bcc14b80b713521d845f783a50fb2357c2778c4b063a009408a865d02be09f47948cda87bb2fbc6af88d305e623ac1ed86b717d109f662583a51b5e0d345f7829705e6234c7b4800507b62c4205bcc4b05e60e9418e8bef0fb2057c2e28d5f01a236bc14b89a911a6159c05b856904fa3da41c0817d0b4604ec444887907b915a605b856702be171427780d1004a211443d83dd81c20d6479c411598960bcc1d2831d17de1f640af80251b5e0f742b380b70ad20454070456997de0e943ec8d5f09de00144d488d305e621d443d8885108a214413e8f6915ea0e041ef85a302750f7662582f3074a0c745f787d902be357c27780251b5e0a5c4d488eb07ba0d640698a1b15e240647dc43dd85e623ac5f78d5f00561abc62583a5063a1f640af84ef004a1d8400289a911a615a45058af519b609f47b4838115d602cc32586491082210c445887b115e0f74470c02f01c115a65f783a50fb2057c6af84ef004a26a446982f310a210a44228e41111621ec4578d3b20e217242b447619352234c6258bef074a0bcc6af87d91bca3aa427789b30aba23842e787611b5e0c7401288451c8221ec45781151a751d8647088d317de0e94002876d1bca3aa43ec8d5f09de26a42e780271c8222bc3b085a3113626cc2e28c4b05e623ac0dc822300fe3d7c76f48e1936615745f783a50fb2357c2778ea91352312c50288e1004e2e6c1ab8f791e8d2e6e50288e117de357c37a83a50fb23aa46f288d3173528d63289042940b0dcc5f782971abe1b8437a83a50fb217144d9855d18960bcc5728af1007e3cf479c49b397de26a414b8a3513ba00143b68ad709ba22a44428d45162226cc1d287d91abe234c62582f300fe281418e856701ae15a447583dd06fd28d64d98bef000a1db46af86f51d520e946f287d911a6238451a8adb00fe2e6e502815b1db61d840da802d115928160138bef1abe1bd41d287d909de3aa46f289a911a60bcc4228e410f6a222c44d88af11d607943b080bf140928d6470802717de357c37a83a50fb213bc7548de51352234c62582f31a8a137472088851152226c3b0856906320d5c0f28007140b06d4932456997de35141d287d91abe234c179856701ae23ac09d817d0ad123865f783a5000a1f646af84ef1d5237944d488d318960bcc6d7831d06b200940af88451c822174445887b115e34ec2b380d711d615a41ee8a2311c22bfa1eec3dd07be3ebc8f1456997d240042b48fae93672fbc1d28297000a1db43ec8d5f09de3aa46f289a911a6312c1798599005e173c7338adb138a280c4228e4110ba21ec457807f0a4236bc18e83591a7514865f783a50fb2173c6af84ef1352234c1798d4f0a410cee19d8be8900f2b8c0178ad48ec30e94179837f1db60abc19d45218f6a23aa24dc8211fe61d82002c297000a018c5f783a5161220840c8860b0ada2c0c37287db0b8a399c6c3923f0aea126c290915c8adb182c41091ad100d018e03188070ad91d864108760900f20843dc87619d4601ac009456d98960e941798bef100e0d3418c80d1032215b2031cc4b074a0bcc5f78807069a0c64068819100c615b63ec85c50aee2812031c09918960e941798bef069a0c6441087611fe61eb43ec856d000a06444698bef074a0bcc6af87d90dc217146a58e910aea018c56a86f5159d201e1a68191000a0e945f78de515c6285c4ec8c4b173614fe4d48bef074a357c3ec85cf1c16308a002c1911352312c5f783a505e61db46af87d90dc213bc40386af0de600ac51a89b317662e6c18c8f791846017c4ac9049000a14fc503802f140514fe1798e0b159a159c06b8fbb11d5001637984ef000a14fc7058567159941265f78d5f0dc2201c357802b146a3d344d9c81d061e0d1c72182eb0d2a3f0c3cd875d00260fbc4d94f4d97de0e943ec85c51e99382e27789a911a60e94179880b1a9e23aa51acbef074a1f642e28191052e312c1798e671dbe20741a3834b14e606bc16c92830c39202e32786f31469178e40e875d0c3a202c3ad80130bc619ea591ca1b13ba2c8a4b4c81d101a47147e1854705d2100c86a8636900f064414b89a911a6312c5f783a505e625a4403802b15c2284c4ea8aed219a1f6c5cd85cd0b9e078c42e8d4f1c15201e40e88d30eaa38241ea83ed17d218741269049100d25a640e829718960e94187896903a636bc85a90cd869a2c0a4b4c81d12d20fbc1f680130c3a3f0c2a384030c7125a640e860b132e47d4406875b12d2178c33d880b8f5a202a2f1c81d034e178a85ac6510eaa) (ReplayFast.packedGroup 6 0xd2483344eb80ea01dc02a807900a6015c7cd8211145e0bc41a488310146027c117889f172e2cdc1a080fd0f6e16343e284730d22316c86b43818b22165c1c0440597861ef21eec4570af10e0651d80f3144d0dbe76682d4867719446214297800a3f8213ec08f0aed09e68138f6282fb069c31687592361055e1af928481ab134406a9031002504961ae8c3281ab195c32c80fb0f621b4c2659103073502de172807280ff01cc86a8c2a801b00347f6883300fe003434c80d480ff1edc7ec8b0d016e1f2403f8adb159600341b7907a81ab1f3c00640b780fe184c56d88250c0901fe419800d0f6e1f1434c846a80231ca438e9272800b0e941798bef1896234c4d48297000a02dc013807f1622288c0be8a8f1ebe1ba40eb831915ea03440088f7919ae3bbc0ab80d50fb629dc56d837f1db606bc7ad82af107a2b2c0288ae9024a2bfc07e8e9f18fe08441ec883f119a2cac4568b691f5e1a2a008cc4b074a0bcc002807f02fa3d7c18c80d1052e2c4454786e915ea02dc0eb8ec30ec22c34511802703a626a446c8bef002209e442e8eb511d609f43ed85c50b9215dc56d427d9016336a13cc599106a3d7c18c80d1061e17343ed86e10de2138c583827915b61f1c91085a90bf216447a88aca84f319447ad8acb00a219fc22f859714ee06bc09285770cda041c89685ed04c61d64174915b2362147c748401198960e94179800500fe05f47af831901a20a5c5888a8f0dd22bd43b08b0d016e074c5f78ae9002209e43ed85d124b909e6378851d160d0046002807f18960a5c588817d151e1d8457483a505e63d7c18c80d1016e3b0c51189a917de09e43ed925d004e39044ab885903ae3af406b88eb0c9a004213cc0b7004e312c002829700fe2c440be8a8f1d8626a442c83a505e63d7c18c81d714463d1c75e80d711d63edc008417d800a01fc14b8b11061e4784002876100fe2c3417580b703a6312c5f78c3f074a0bcc18c80d1067605f457a869504f229dc02780db048a2b6c2bb8695106a0bac86a85ed0e3a2e1c82d82bb12ce3ada13cc0050ec201fc586817d15ea1a541d280b703a6312c179831901a220d417583dc82fb001403f83a5016e074c14b8761161a312c179831904fa02cc068883505d605f44d481e303b609e41c08a7707bb06bc1b48a55022a090c62a8195024d0e061798297000a02dc03f8761161a312c1d28319187e2fbc0e98b110f020cee06882eb11621a843708e870fb629dc2e280db15b63d6c57a86f70af909f662583a505e60c6406880050ec201fc58682971622234c5f78c3f06fe0f5452a8a7701b62b6c13e88b11eb61b8457a87db15fe171487e908484fb0f5452a910884f3088c5118027187e00fc34a86a115d22bd45658aff080a3a7c6778b3a82fb001403f82971622312c5f783a5061e1f648f08f7882772fbc1d287d9016e234c5f49001036a168c09d415b8c1a004a03fc2970ec209f450d807f016e009c4d488d317de0e946af87d9050e13bc0ad83db17d206d40be81e119b61adc05b802717de357c1d287d909de0a1c4d4885905e614fc4758ebd1e8d05f65f78d5f074a1f6427780b7050e009c4d4885d052e286c17987b50a4204ec475415b852e1d8458488d318960e943e882f3061e0dcc0aa815b1ef20dfc1a38835035e0f548cb413b816e2fbc6af8287074a1f6427789a9004e3904457885d1132211444588d305e607946729071017e04ec040817d067501fe3b0829704f22c2450b8a7100fe1dec2ca8bef1abe0e943ec84ef016e0a1c01389a918960bcc1ac89311e8d09e605b829713520e9417984eb04fa09e45398bef03a607845788c4b19962b5c1aa831901a23c24498838107ba3d543ed451d8e0e28d21eec6e10de214721c0cad71436009c0088569107a2b9213cc29704fa29cc1a58bef074a0bcc4d48297016e0e04275827d189629cc4988f090632036c56b88d31bae0f6c5f481b504f20f743ed85c51db90f7654582eb143620d40e986e120b622c402782451dda05e41ee86ff0de22bc428ecf1316050f76013884510ba1ed4445883f11d6156409d427d98962fbc1d287d904fa0d347bc82f3135202dc0138bef074a1f646af84ef0f6a23ac1438c4b0632159c7a3877b1e9a280a13ec0b717de357c14383a50fb213bc01387611352234c62582f30dd20f6c1ab900106323de466d83dd0ace09f2275c0b7004e1d844d48c4b17de0e9417984eb1abe1f6427782870a3a1ba41ed83571ef21ef466d8c291b45147614b851d13de1dec01f8a688ef702dc5f78d5f050e0e943ec84ef004e26a42908c128a3b16543bd44eb870202dc01382971352234c5f78c3f074a0bcc50d8a73007e2b942758a8b0d2a1a845788ac715f6078c0ed8e9f0c7e23ac6778eb51cd222b442e90710b9e33b2275c297016e00fc57289a918962fbc1d282f303c20d5457889311e121a4c3d08ac715f613ac2e680430fb613a427187c308ee17ec3a6851d11fe12623e1c297016e00fc62582f3074a07845788bef15ca26a41aa89311e121e842e687db0dc2074c3788b030ca219fc74881dd004e286c0eb8afb1d3e20fc45688d320e204d441d8693158e010c41a8f671d3a2c8c5f482a3054a1d3c1268013045e1b6c0d3889f0f062f243fc85f90c711e8650d8027002215a674f8afa870320d42a383810ad2))) (q (q (ReplayFast.packedGroup 6 0xf546fb833d1bf20bc41db8a2f24de059459c40a58146293c06a80a514ad03561dc8b3c814b015402b807500ee01e4029817b21ae14fc00f82071f36105c3998e230442025404c81c70146293c3de897b17de02941cf910311961c2c2e286db01aa3a4451f8575005e28ea052c05500ae01d403b807900a605ec86b853f003e081c7cd84170e6618fc0e380a3149e1ef44bd8bef187e0e641ca8c1f0f620bbc18586e10e1608dc38686df11d610ec3b2901b0aca15ec51d40a38a7e015402b807500ee01e4029817b21ae1ef44c08b691b1a028c05287770dc21b8c37a8a4b14ae291c02a805700ea01dc03c805302f6435c1c08733003e081c62c8a5b038e1b5c3d686591bee2054404417b803e14fc0e08a4f07de05ec52586510f7a26046c68fa10e66071c36b417b8382293c03a807700aa01e402980571f36007c10380a3014a1cd40bd8b4487df1b840e08a4f0a7e028c052840485771cd47ef41c1813e28ac34a801f05d620d42778a5b0ef63f0c82d82bb1dda0fbc11081c10bc51dee04f8a2b106a13bc52d803b0f8513be2778a3b013e28ac34a877b0e3a1ca486a81ad20461f0e51b84ef1476165c0088a268f4325ec4bc8bef1792333c3eb477b906a027c51582eb003e081c29f905b12ce1e8c3998eed0f0e28cc17c92468d231c645ec8cea89df027c5158695003e16442ca8a37144e0bac47a82c9036d13ae23289fc81ef4244897401f89d6007c51b8597144e164451d807500ee015403c805300ae3e6c07b81af09de182c5fc857f216e265c0838547002513be04f8a2b06d206bc29f8a5b09de293c17592850a3a2f64881911b14ae28cc5179093000a3c4228ec5e91d0513ae00f8a370b2e289c03a807700aa01e402980571f3614fc05180a509d6293c0d7857f0a3a296a2bfc82117b913ae1ea809f14aa28aa00fc01f148d0e0629f84ea84df1b8c7ef403b8d42153c5c5861d11ea22c4175875b0026069c63c80610c6d007e07b853f0146029401d8a33003e293c3de89811b1a1dd4399873914b60fac4108808803f00ec519809f1456007c52b83b91056329200fc53f0f7a027c5158203144e1eec4bd897917de2f2441a88f51162153c00f87330dc2296c3ea8f070fe1080e175877a8077027c515820314ae09bc52786a10d2220d404f8a2b05d601e403b807500ae014c02a897b12f230fc0028bc9145e0d745e7824321ae074c5c886e10076416c3998755164e296a137c53f013e28ac05180a50f7a25ec4c080051b1a28bc3ba87770e6a1b8437a8a4b14861a6c13742038afe080c1cf8bd9079a0e022bfc82b102a293c2778a5a8703027c5158b750702293c35082eb18c6413a1c0c2f90a7e028c05287bd12f626044698d8d0eee3e8437087330e721cd452d8d4b1495080e04f8a2b014602941018a5b102a1f8c3708691130236341c08777149d0e0640a86a105d6216c64991c50841080e29f809f14560f6c5e68a4f05d62fcc415885b147610942ca8369144d04ee34d81f906521ec4641902681ef1bdc1018a3300ea01dc02a807900a6015c7cd80f7146e04ec51d84ef149e027c51582eb0b2a1e8209dc09f14560f6c2778a4f0d420be43d7853f00f201dc03a805700a6015437490d70c7e1ef44bd897905d62fcc4758bc914ae04ec59389ad145e1ccc5258f630e1637aa07bc07500ee015403c805300ae3e6c3d787ad0f72296c07b857f145e0f6c2778a4f0a7e027c515835d1ec638843de897917922c9c4d68733149637d427983810af115fe2778a4f0a7e1ef44bd89a914ae2fcc07b44119162329438f8bd88407027c515807900ee01d402b805300aa080c51d85910b2a28dc51387b91f36296c2778a4f0d42153c45b857f22d5080e03a807700aa01e402980571f3610443d7809f14560f9c1f483eb0026296c2778a4f05d620d430485470c6210048b585e9144e3d8c2cb8a370dd21c0c35088b10216080c12147a1944e1dee1b4906a89df14fc27744118a7e027c51580a300f201dc03a805700a6029402a86f70f42104451b85970ef51e8637b853f013e28ac051807900ee01d402b8053014a015451d85950ef7289c52a8f9b149e147639c8bc50f79104637b853f00f201dc03a805700a601542088a5717e6293c3de89811b1a1472208c05500ae01d403b807900a6027c51586e921ae1bdc3d78c2d1ec63e6c1128a4f14aa22c4208923c8def1ee452d46e98d364382369c14300e503c689680f122650a2e1b4828a8d331ebc41683b91c6610443f246918a7e1ef2326c81f0792216c91646058b8a140c6bd81cc85a3153441a928307de187400986370a060b42219c83505d625ec4bc8bef17921fcc3f883d518763efc20e81a7073e1d643eb84330ad31a54632456781e636440fa912c8a7f0d1c04f8a2b0a7e28dc2cb8591144e28ec1a68a2f070241748fd85e9242914fe04f8a2b069a0d4c517803d144d148685790228a3b3e6c05180a50e721dd2277c73909d73f747d0401f94a6165c51b854f17f2182c5008ba5132e062400f409f89d6294c1a884eb14a601d403b805500f2014c02b8f9b0146027c3de8981180a419a275c4eb205a28ba275c4eb149e01d403b805500f2014c02b8f9b0146029427789650eea3e7c39c89a714b513be45184ee89d740b427544ef80ea01dc02a807900a6015c7cd80a3013e) (ReplayFast.packedGroup 6 0x40aa1c0c8210c1618d201cc03d029603a40d7835f02ca00e45478191174a2084846854922363ea201cc03d06be059454480e9151a00e42ec906d150a446c1128a8303f60ca201cc03d029629fc0748a8d06be059454485c5150242342028039131235d43ea8a8723822a0c3288329065645ec0f984ff09ea16cc0724039807a052c53f80e9151a0d7c0b28a891502101484681af070217145e480391252080421584ef0fe6258c1ea8bef083635d417682bf0572114a100c7ad0652080450a81fe89df00f40748a8d06be059454481af08561fcc1ea841b059e0bb415f82b924d6114e6ef8a86885700f41af81651ee500e65e48038880b17141cf911b0766018401784f514f6262417c83db19762f244688f7d06fa1ccc93c8a8687032a3453f85f90c021884540908d1f5205ee1cf83b3005e3fa453d41658a9e45ac84a815b8c12056a074c1af007a0d7c41685211b5501f61128a8480f7055c2a7916b05c6180a01ccf71164d00de4cb8012806b409c0744033941e01ec3db817b006e00e4019863d0c8e18fc5098a0b03da05943468733006a288c39c8c53142d00d64048d83236e1872019c03300fa2942019c07b0f6e05ec4fb89ab13ee29444a589f302f601ec5f289ef119e213c01b8033006a0d3c1c041659296233c427807b0f6e05ec01b8033006a01f44fb8a1113e605941c0c22d03a60d0417c8ca109c905960bd8b9d00f501f64a588cf00f605ec4d18347192101ee50d817b006e00e41c08a2302ca1db421589ef080a284c323845300f627cc1b48c0d02f600dc01a8c91068227dc17c83ef13f501ee03e8037006601ec01a8a511296213c467822f045a09fc16b88b311c60d0c1a082f907c9114e229835113e5114e1a3817b080a284c3238191140e0d344fb83ef007a193408f89fb13fe287c505802b05f22d6c5288a03128a2c5c61f84451ac910ae2158a1a880b1ee43aa845282cb05941a38a170702288c3dc817b006e00e41a689f707de27ec17c84051aa21a34509873308a73a8c8e28808880b0e04511817b006e00d44a588cf068a0f5470343ef8f720ecc18190eb0c2e18721c0c037006a0fbc50b84050702252c1a6835106a6233c4fb89f313de429401e89fb13fe46242c88a0287df0fbc4f7842b86a605921f7c3ef02f600dc01a842b119a260485289fb0f7a0d1c1a6835113ee27cc1d98c84885705ec01b8033007230145b4868f18b61a345098a0b0e661c1c3cf8799059e1a544f98351045d0fbe0bd8037006600e429a854d0a9e27fc2158c0512062da41f784990d1e316c3458591088a284c505863d14061c1c58b90d50cfe27dc5c981d3069a08b44f9442b806e00d44668981214a27ec3de834d06a206bc88189f7186e27ca1f7c0330072240c24c8591088a15d450141c18c1a06920bdc037006a20cc50d81c113ee10ac2298a0b1042288c20283ef1296233c1a889f316f205ea229c42b105a208450f8225144510ae41a8a16823f07e41ae82eb0d2a35b412582430856360409d8df7009e047c437442b86ba1a540fc82eb049635b488d83c70e362e1c340865322aa118c072804e82cb00dc01a87bd130225e45b48164838320cc50d834d0381101601b80390ff507060e08979166e32421f7c83314360e0601b80390e723dbc3de41c190661ef450d417ba14a27ea0b2cb3721c6294209fcf3b03ee374206ac6550ca632a2052c2fb20a1028e21588f111da114c37584be813f007c2fd85fd0f7a25ec5f79073005e0a242e4855311b2246c4348b211c7623b404f805b02ba05642b885af0b2210ac25f8ccd08a5027e00f88870aa6236448d890e80f31d0c83f842f022101de5548ab7005e2aaa03ac26d04ca052409f84c900e5015e38480d910562e7c550807700ea015c3f140778e1220ac5cf80d915e21f845d78c6117b21a5427a87e880eb0364384882b158e1f8c06c882b0bea2b5c2268afb0c7e1c245cf8aa10eda0ee455a8bf705e601542a9807700ea0bac68a8a8b1272343a03bc54d17b101d600f80d907722ad43b68bd917ee015441585f515ae154c3848b9f15420bcc26d839f15f6113431f86af13ba286c03a91d316221ccc7308d150f56251449c8893195a1a1c344866508ea06cc0f18e69191a3d9c1bf405797b220ac38480d90a9601dc578805715161a8481440778ca2378203ac3cb17b20ee441587090eaa35bc5ba81ce80af078402b80d9105617d456b876d17ee01542a983b9156a0bcc1cf8d15117a0d2418b405781b232f202acae301b22b92029d0c713d9007e00f8a53013e28ac1b58053171e296a029c0a314ae027c515801f14a60dac0298ba7149d014e00f8a530f6e01d403b805500f2014c02b8f9b013e28ac1128c111485028e04f8a2b003e294c1b587b717a9007e00f82070a7e015402b807500ee01e402987bd13022da405290d9014633c452340a38a7e1ef44bc8b370146293c06a8a5b00aa015c03a807700f2014c0bd90d7003e081c29f881f07d63e6c20b87330dee202206ac01f040e14fc51982f920c20d0452d80fd17f102960518a4f0a7e015402b807500ee01e4029817b21ae1ef44bc8b37003e081c7cd84170e66029451990611c7e296c1ea881f1e31029602a805700ea01dc03c805302f6435c29f801f040e3e6c20b8733038e028c52787bd12f22cdc04f8a2b014a)) (q (ReplayFast.packedGroup 6 0x13023bdc01f136d1d960198f828e63007c01989348e1f007c0198fb48e1300cc00f8e688def00cc80c43b18066007c1d846cb8066007c767408d803e00cc04646bb803e43da353c01f21e91a2e019801f198d19360198eb48c4b007c7e54621806636fa301c01f1e4517d6019801f145116ce00f8f488b0700cc78a457b80663af22a5c01f0066391229fc01f1e8d1486019801f1cb1002e019800a8a3700cc42044ef806620ea26cc033003e3a4a263c033107d12be0198838894f00cc00f8b20893f00cc00f88688857007c019886487bb00cc00f884686ef00cc00f885e810f00cc00f80868647007c42242bd803e390202fc01f00bd099e00f885c8403007c5a441c1803e21620c3c033003e239a09dc033003e330a06fc01f1649033e5428a83044a2a2204fc3b320f901ee86a8d9d0aed01de17c8ab480d739b457f403f8d4212a201cc35d027500561af8165035e052c01e87bb002a180401f807b0cde446c0358267019e0cac194811b0b0612bc3ca91d0802b0d7c0b28039035e052c00a803d0f7601dc1d9830301be208404f85c5211a188403582010d4e0af439887bd12f22f240c3904705da106c1ea83e90fe6004c39986bb106e1b520c3c7bb0855027e01c835f02ca01dc1d980df10420c0c0d7814b002a00f404f854900ce18cc3de85f90c1225ec4bc801317920f9c0e0841b15d22c4c3e38ec1051a49f204fc03906be059403b83b301be20841818373035e052c00a803d077a0af480a87bd12f626044bc8bef1b1a2da45e481c122be14d419181870fe6128404f8bcd180e2baa04fc03313b22a245718af915de456404f4187830e1fbc70d8aee86470c0c1d9835f0fea0f541ee91bd072907062fc860d0c124a6c3fa801304d62d0203bc0390296005401e810d094e446c03b87bd12f22cdc1bb806b01be208415e911f0646395c74240df807206bc0a5803d06be037c0e043778c3e18940e0406b8cde01aa03bc015029600e40d78ba5093e129c88d803d06be1ef403b83770bf2457c337908d07b901de3de897b17de127c465880700ee3b0422a86ca894f00e40d7814b002a00f42a48ba5093e129c31985f90f7a25e41bb8bc911962cb4760437792f625e446c8bc9165a2a3c5748ab915fe1f1c76085ab05f20ddc66244a7802a00e40d78549174a127c03887bb007a0d7c08685c509fe232c1cf8fa90c4219bc03586a7207e0c8a24fcb0b156e2bf4589845587b62f32229c81f25050ae681382b8886b068c0838126806f207c30d80368857467c5048d54880b063c2c643dda24201ca133c191002a00f41af810d0f7611cc23e803f204e0f3c6b6832316ba099a1e7c0e5078f19b40934323803e00cc3de897b130225e45b48bc9166e32bc19182f9164e32d41ed8321135e146c0038e5886472abc5568bc714f50c8600f803311a60be45938cb507b63a1481a89af0a36396404380bb017222bc4758dd7070609ec795426786060ecc23e847f00260f9c23888c704ce03ea16ec3c91f5205ec1e742b981ca0caa146c2b9051900e64168038857b2ba45898adb161a2bd42e48b1e85030df41c181591eb1061e1ea87ef1d8e106a074c8c70572106a03ec0e91ff900e61e4803d06be06bc01c401586a2005203dc5490bb218ca035c1af06be0ca419581fb03e603948bd865308aa11f42a4844309ea18ca01cccb1030d005601c9027060600f41af81af01d229fc00a839f22360f1c1e48321151a049c8438e8f151e01ac54085d922e501ae1818a7b005e26245e4807d19690056074803d00d606bc1af801502ca01ec41681878fc605ee21282991f5105960d78165204503a681380f307b901ee01e8a81035e0d7c0868a7f00f62a3c683882101bf42347d4407b860629ec187848500fa2a342a985c900f501f62fc866e80f7037c65a4015a04e0c0c01e87bb050201ec5468a8900fa005403785d9098e344a03ec07d1505005622c801480fb064403e8a8e80d706bc01e830314f6409c1af85350a92150c2a7911b151203a454189d300e601ac547817b050247046b38e7b0e66061c543417b8a9200f407489d300e6446c2a78543035e0d7c0bd8425083e160c16e82990662004c3f180f3033242340d2417b8c4a19ba035c7af104201ac21282bd083d03a62a785430a92409c3d887bb12ee116400a80e909b2375424f821a81d30d7c0d7817b0f7615242a78977204e116400a803d151a2a2488d85350f5e126c0748a8e82f7409c22c87b10cfe19e419184a7025903a63d886e1137e4324542870f0e720ad200ac7b1007e19e400a8dd4807300f41af81af01d22a3401c902315120e04547817b0c022a1431982250a922a0c88d900a82f700f40d7803907022a3c81180e906be05ec3198549223610148058a82880b2a2403e8a8c81bf007c5468a89136a266c4cc891d17de23643ec87d5100a16ac2d4828902b247048f7885d1caa04dc43c8e3b086a037c68e417b807a2a040a58a7f035e00e41c08a8f01d22a342fc817b007a052c0748a8d035e00e48118a8907022a3c54092990e1e17e43068609002610141af841b059e0afc15c842b223a2a1a215c013080a10ac3708f711ab110ae60f86db14f612d44cf8cb4880b0f5416582c30fea26645f788d91aea1f542d48a870dc212d436d41c1835e0d7c31a81c1174618242a480132236) (ReplayFast.packedGroup 6 0x342fd89cb127222f4680865b172211140ed89d305b64a646738449228623ac4788951128a3bbc7258b831cca144a4e9c5eb0ae9272e5be8d150b4a392a200c0d90c261edc6c586970d4620943e483470386279c4db840122c213aa200c0d90c2620643db8d8b0d2e1a8c41287c9068e070c4f389b71f3e0034275821121261fdc3ef85f907ce0fa42008543002526de5758a8515f22a6c57b82f103c22d0c7d88941254223145b08a409367272c22089cb1fda26dc56c88190c2601542a989b315e62a348168aa305e22bf42508e50829305241cb49cb9d1626dc891420d8e82083469649b7939611044db49cb936e3a2c4d9851592621edc418851511fe1f124dfc6f70cc926de40c89b3137e2a345798afd09421edc80889b6922f011c02f8916937f26cc47bc36b11ee11aa4dbcaa307e318fc1f88d168afb43542be49b38f6e26f44d98ad90fba2b247458d9e93671f743db902d17d63a2c4198d931a9a19ac7648b890f6526ae32a80ab24b63e8a4d4c653087619e24cbcde30fb1255e45584a68f971b944a8898f0f95228606b80dd107d20de215885c8f77263c6ba461586be4662291c4811bdd0fbe23280d51b090a661ab829882130da4084436184ce0c5e32688ea853307845eb41cb84222b7a0dfc36110360fba082c81900a902467c3839880ab1edc0df8adf012213943dd810500aa2b9c1d286151502148c56e817b001904163b687b720220244006861502d90246082839f0c2a2a042918add05322a5c0f0809115ce072c57186f5069226520e5c105073e0a6454b809115ce003430a8a810a462b743b68adf02f707841788349062e36d46258701106d041614c8a970c2a2a042918add11421b8408283d512ad0416082882f02f6228411b81ad0e1a072a450c299020a05ec30a852306ce265c45083e704d6307a4cbc105105e05ec3ac83e9034e072e56f8421059e072a450c5230c2a05ec14c810506ce20bc34e82cf15be072e14c8a970c2a2a041a482f10a462b740f0863f042208a44508c3f03962ef456684451c011a768d885470a9a1a74009436780e20ba41328c572019041604881048533148c30a829906ce41ba14cc52301222b9c0068add0f6e2b7c11291a515c505ee3db817b037f404454b417b95c2148c56e809115ce18545408ded12722e5c0068da515bd024630a8a810a462b743db87bb00aa03644128091037e38cc00b8a97159a2b840f08b43128223148b183b91b9e0a640bd8db114d11cfe39f84a6820b2b9c0068523020924c649885748c2b148c3db8615159a265c82f846a932f20c430a8acd132e4634573499795be2b8c2918add044a206c0064615932e29a43db8615104a405a30ac99714d218545718819001a148c56e8c1515bd267e86987f2932f164c7f68abc92fb38dc3e1495b887e25f2291c8330a4519d610086208a47148c3dd895a8a47148c86d8ae28a471edc6268a970f6e14ec3ee8e5f001a2a041a48523152e1edc29d8a8114d20d5456f82110f76265c8778ec908be03f433a884b18da2b824cbcae51d8a4a3a291c4e505f20f6c291497d89024a024adc81915c9255e63e8ade8437086c185493f860640121f6d11307da1ee47188c9f0b0d04a609484671ec524d61a78b568973094412784b8926315dc8bf8ec8925323ec24f490f812e0254241801d0441240e0cc909691ff13fc59a8c3c89d7272c8eb413f8d363cdc2758bfb027d23c6100826711f2131c23c80ff21b9239e3288e4686c70d8c8a948e3879240e245dc45f0615216e07a8975180201ca288c6931e75089e4d68ade800713843238739044e1444684800312a225246918963203914464cd899d1a46363480e44e18c8e1ce45d487f11336266469189490d0e14445aa42278e72089c45d8d090006254c4a4899112c61f547bb876e8007216c473818507ba2434253873916aa4544001898f1a4630a467883350f79000e3eb87d502c209ec270859d0402000c25e48bb933226745f789491b1a1f545aa876f09c2011a113c85b0e72244448b88e311761fc46228d39181e26641138bef12920b543eb827b22a1239e42d86470e721fcc8ea907f179a04444cd8999133a13842888d2317de25246c68cf10fae45443b8876f04f6089c2468bc091c7191c6ee842b030a41fc03c847890b7191c39c88e3133a3df476682af10b649aa471c7391b1a2da43b882a719e12386766877090d33e7c43448c78ca6195407241dd83ba0eac6e548b783d60492451c2851133058429f488996060d3454e487980561f52437cb1115ea105c57f48699ef62c0a432c3d51a59217e03b8d1490bb1bcc37881c090b724cc4b14859921a0ea402f48479c8633cc54541f383e63cba422c7af18e207e43948d73127e18da421ce0d15a105ee419836d035e35dc0bd484197a213923f4c925131e266c2d585a9196a1fa241fc4af038120f621581c081a7099c06984c6814b2a141128a82806700cc052401f803e2c8a3dac01f0f6920ee00f91769073007c62740a9803e02a2007c033003e003a39ec033003e1cf225cc01f006612e241bc03321fd202e00f80331f4d144e019801f0a25202600f89da900f00cc00f8b2a860b00cc00f83048ff700cc00f90068fd3007c8f747cf803e00cc90347c7803e256a26ec01f09b91f0e00f8e3c8f2b007c75744c18066)))) (q (q (ReplayFast.packedGroup 6 0x2cdc74283431556081c1138a2b00260f9c1358386844f089c57048a399a2228a515c2bb15c60f8c3fa8099030628447428aab07660d0c3f98733106a2b7c1088a8105d6097c34e8a29835a08da15dc2bb15bd231e51687308577041457282bb15d227ec50887bd12f22f241128add1d7e231c5554a278422139e4908730857727cc2b68ae11cfa15b457089fb020a2b9450889c915be1b943de82bb0e6a25ec4c08d5518122fbc6c68b6909ce1f5c7e987711cca05843e149fb95ce20b41e489fb1e1a2b3222ccaab166e2f240828ae508b20be481a4a1b820a165c5724a178b2e2af2508c10515ca285c5088a1b159a0414572835314d20d8e079912d078a0d8a511cbfd04f90c9e193857680fb06bc28e8d5d2236097c03e8050943f1f0c3b84a1b93f62842219c7330865285e1a88a80942718fc010880a9423284454b43158cc60c543eb4a11820a0d345724a0f85d64a12505cae9140f20741f948c796f22a044638a69231227ec56648c7820a2b942cb8595118e2af4566897b08ca3cdc5f791fb226617147738d7515c128160828ae50f7a25ec5f789c90e721f547ef84e71131280e34d91789403001461848538c96131a016c10515ca2ba44bc8bc9166e0bc481a8d6115be25ec5f78d4513022da460289c90b2216540168a8103ba0844490842b10a622cc0e08023100a3f32016c979179204145728ae90fa22cdc6b082f1206a003c1ea859514d206bc2c88abd15be25ec5f78d451896272411183691bfa29545a780fd15c603444258805180e3aa418d8215005927fe08287bd15c927ee0828ae50b22165455e801514d127de2ca8a6893e7064455589ef87d638223c4cadd03222bd2184c3090f11276e04189b2848f0d7412349d38caa4442230c5750aee11840758072917722ec5b3446f8b9a11ba30dc4470cc10fce3dc861b1b860fca4ddd05715ad11be492898f08dd26de639876e805b00b4133498b820a2b944a7c5951599062e2a3854d106a04c488d8c37031606b462a922a91e321fc08148c786b61ef21c0c1af070121061ad8ee88cfb25ec3b0808d152d11665348aab06a60f6c17c8b63001d091e0fc90e70cfa409c22c804f048d2096463915490472074171877f1df91fde2cb8ac08fbf1ebc50c47c98f0e18e23c6c2f11e151de604388b88d531a4c232854f0d4612cc0fb804c8d47435479b469786d2262a32fc54f2046196e7788dce8a370bac6bb44eb92f22cdc5e4897b20c20824190444d906a1a54175913520b5102e5b48d23133a1f2c94d4083a05a020a058c0b1067d0e2e0b9863a8513004c2a3860922d5087e00d866c8217113469340838f6e20cc72f88330f6e2cc410f810b01061aa45f6421f974e087c4a7865f14f1087e30981050106042c2ae8289131e102c2a9887305e2087a144c10b01062e9c30981050aa620640069073005e0a24275821f1a8a0e2c17888731a2a21c43d5899b12722da446789af1d1a4a34634854b1a2d0e2e2ae838a89d71574085808308174a3431f838a83fb208c54e410b8f6e434404187b7137a3a2c30981050b922064006884103da146c2fe85fb0216263c4cd802f0faa486c1668289075a0f8421581fd13b2217458041fd900a35d486c410b81061edc40c800d0fa215743098105137a3a2c42081ed019a146c2fc858b01fa44542fd85fd0b92154c48e8d2906da196c4c48bc9059a0f5427588330d2e1f246a682b51a6e042c29a84830c6218e404c908d186a102c72481fd1c5a19fa34bc4eb0aa62ffc17886e50d461e3232dc5c9005e1f5490d82890cbe35141788f0b094e10ac100885d0df62c0228dc5c9253634d44cc8bef1aea1a8c53741ed8f6e26f440c865103da200c4ad8e8089d729c42c98ac4843f328c54940838fba1edc3b1821f09ca1f4440c800d205a3fb404182c79032427a10fc4411fda13aa10ec21d043e0b1c1648e2289d71f448168819213e184c0828553001a13ac052851b15d6301c0f08833131e3b144608db112d5146e40c800d05e2184c08285530f6e1ce44198ec517c618f4401847d1d0113ae1788af91d1629c45778a8903c218fc6018db08787146c43d437b9a461f2a1b6c029004a15c202ac9b306da015441287b7166203641e187b706f501564d9836d104a1edc3e4836b068e1394816909323b22064309805513ce003406c865b09d61de47cf8819001a0f6c3ef84730d2e2c0457c89bb15111a5e3c686970b262b023efc819001a1edc88a858d0bf203f46bc87f88d2f1a5c351c59315851a5e40c800d0c8e3c947c5909889d7154c5698d3325324a842758ad48cb747642f5893086f71aa46c5430186020dec27787f90bfa129a1b6c9b3104a1edc3e4836d038626ca200c4c71159070e3db8d8b0d46206400681c307aa1f7c1ed84e48387036430988190f6e362c34b86a3104a1f241a381c313ce26dc006840116022a2454f8da504220bc46d6440181b2184c40c87b71b161a5c35188250f920d1c0e189e7136e3e7c0068401150e453c54e440181b2184c40c87b71b161a5c35188250f920d1c0e189e7136e3e7c6db8055001a10044da8a791506297c17886e30cb61fe484c87f7133626642ac855b042e0854694894909de2d8c0e884a68cb71edc6c586970d462a0c3718a7905e226d406c8613103220943e48347136e3e7c6db8055090a) (q (ReplayFast.packedGroup 6 0x4f455e81cf12f62fbc0608851187e20d44e486e1046e1f5c3ea81ad08420bac54081e112c23c0c44c413d8182018c571806715ce284441a82bb00762a5c2a788f51502078409e897b130225e461f8bef189600146028bc9166e37b45558ae104722ba4155896110a208ec1378421059e072e0e5822884df0414572806715ce284401d8a97139206bc0d38a690026270c28382011ac2129a11dc83505c60f0451491b0847320d440686831df904f601d8a97020a39cc57240c180ce2b9c0318ae300762a5c060854d22062aac002897b039d03061cf806315c620d406086e100c204f456e91310e5104f60318ae305760414572813d1502295447a8a1714d104f60338ae7142200ec54b81e1132903061cf806315c6019c5738a11106a0414572879f081e232c2e2863a80cf0aec0318ae300ce20d409e82390182189c3c88420847304f40318ae3106a196c29987ea827b018c571883517b217bc2a6871f0f3e103c31d4067906a019c5ec85ef0a9a1c7c31b840f0f3d019e41a80670182318c3c88e168183153441a8eff230e1e5c8a54067906a196c3f586cd18c5018e15d810515ca00ec54b876d00c62b9c416806715c208e41b9869912ee286456e8ae90c821b8c7e7813d1a0a2dc43de8c4503b6078c4bd8949018241645c182af0a2508e611c813d80c62b9c416813d00762a5c0828ae506ae0d645408a690ec22e8a11cc06315ce0aec11c911315d108e60338aab15c2041446d8ae480cf018c4f38ae680c700ec54b89c904de018c57481cf12f619f45f78c4b155608e47548066847328440aa83ad0fb21f5c6a2815f0dc21bd4566831f15ba22ec0e9865118a219fc85f8ee280c709bc15d810515ca00ec54b88211dfa126c0e7912712f6018c555406784de04f415d803b152e27240e7897b130225e433e8bef1b1a2f2459b8aab1c4613c437086f515ba194436a86d704d618ac03387d9073e01d41cb830b1352133c58c80130cfe069c189823b0472106a03ac26b04ca01d400984c51d621b4a033c9c90df6070449682010b8a019c04285ff056d019e253850700ce004a315c1051ac22b92278cbef0fae1f547bf8433820a2b9450889c90fe21fcc21988e109e110ce50885d1140a2b7a137c26f086513c610086211fbd10ce57086e5057600ec57488210fbe073c4bd8bef129237947d9839f072a2b7c1268df284df2b84372810515ca000c56f413d80762a5c09e8ae704de073c219862b020a2b9457481cf142214d456f82250e722b747ef86e10dca2b8432886d50a3e13c426a8f31005a2b32219cadf04de2ba409e8ae70076272433e8aab1302363429a82bb044a1ce456e876f0eea1b8437282cf15c2194436a86d709e209948818e1700e509be0828ae5027a2b9c5088535057600ec54b88211dfa073c4bd8063155627e48938adf1e022b820e7ca1113fd04f63b682bb105a04f44bb880d13ce187c3138bb7207248148dc413d80762a5c0828ae5069a0aec57481cf14d204f41378bd90b2a17bc27c8575159909be0828ae5105a14d43b68433084206b431680730fd61c5c3928ae11f9e09bc56e413d8eda14d40828ae500762a5c1a6813c839f1db429a810515ca228c01d8a97069a20b415d81af06d2108c05b841f05be0b9427e84f107722aac0e78ae111b71ef45e58eca914700ec54b810515ca0d3441682bb02da0ee409e8942816f20b45ec8e35083a06b405b42bb820a2b9401d8a97069a0aea3b0c82d0be2373c2f783cb20250aee0828ae505762ba41ea803b152e1ef44bc8bc9166e1fcc1788643935e26c40074533a262318a22cc59714d110ce2f784fd0fd5030608280c115c90e1e1f39068857720846e042278ec230c209ec2cf020a2b9457187bd130236347bf877481832f3456f403b85762b8c41a8a11020a2b940608ae900762a0456f82110f7a26044bc8b69166e04f4305880d23ea1ccc8d18ae0827b0f541f58e3f155500ee56f82bb15c620d40608ae900762af44fd811f15ba18fc09e8183820a2b9450887bd12f630fc56e8cef17de2724570802b10f233944519078827b03042b68ae8818328440828ae5184a0302091c2eb06ba1072060c0c10e662c9c55583b3020a2b944fd82bb15c61fcc1ea883514221ef44c08b6903062a04091813d034e29a41af841e83070d74219413d820a2b9450887bd13022da415d8ae301821ccc3f885f9106a286c55e854f231e048e3ac813c8183060c15d8ae313f628440828ae50f7a25ec5f78123044e055c53480c10a9e285a060c10515ca27ec50887bd12f20aec571897b17de089c0ab845906060dcc534898116d246c43708d550fae030456e8b790e0e2a0409ecadf1b4a2b82060c161187e0c3c4e4838703a60a143bd83af17e2236c3d287a70c8a190c44284af027a03fc92780c0870f2e4456f4227873e446c3eb854d0dc246c2091c53305762b8c175822700a22af454082e305d20b3c0828ae514221ef44c08c05106a151c2a6801300e6069c09183868a670aec57182e302b6089c55e82eb15020b3c0828ae514221ef44c08c0522d60e1e53481cb10810d0e37f8200844f0aec57182eb15020b8c174810515ca28443de898116d220d42a7815b0c722b7c0d681a71b4a01cc0098ae1098a11fc2994183820a2b9415d8ae307c61fd40c187f30e6605e450887bd12f2) (ReplayFast.packedGroup 6 0x1ec4185808b030601cc4fe843902b6161a0c1c5030ff9022e36a8b19099227f403940638f6e0324711805304ca2874045836500c624c2045c0c901160e5c029826502ea01cc27f857900a61edc0648e2304ca37444d9808b072e05d403984ff0b8a0e7c6288a1d01a21b44073928921de1d8c84f896b05e2149a045c0530f6e03247118a1d04ca050c062807322021edc0648e23143a03142bb40538192388c3db805301161ec4820830a8117287407d839c80a7032471187b70116014c50e80c50739014e02987b106161b7c21d857480a703243db901b030601cc102829f165e08dc7ff839507321ec40c780530b1908168818c1e811715dc04581838a0613d436d408b819215dc80d910f22060e5460f830b046e022c2bc40c98f6e060c1c783130f66287462880c9018a0e1c38182048307060c189c7b71f11060e3db818306260fec6864183870e1edc50e8657099e0e3436f81830a4a20cc8d94313870e0c2c1cd8265225a496c61c852d0f6e48ea184c65906110bde1d08dec85a31edc67d42bb81c20c7215bc4e515690aa60068b1084fb12ec25b883e84df0b9c15040b58cb22932058c0b50161001e60d82f90642001c29041ff8ca631aa0e7c2f7098d06f6344868d0c9211e20b6c0ff0d9504161d98303065e0cac1ae81fe81db0ec459340378f72207c01b8ef90c3900de40f87b9205e00da033c5370e761dba031c8e908c100ee474827c805b041457280630e6600b42fc803b15d22844622403b8c1600b601d8a97020a2b941a6806715c604145728adf005a2ba4031873300762a5c0b68add01da06f42b68ae0837b1ef44bd8c3f0df226045b48d8d12922d0c3718b710d7a1dc428581bd09463ab20b6c02d15d200ec54b810515ca1ef44bd897715ce00144f940c18df628b2016c06715c605b457380c10dfa1bec0168adf1422019c571810515ca018c399803b152e27245e687bd188a232c0c2898112f20eb46c68b69179208040e088b507c218842158775124208441b7402d84de05b457380c10076019c57186f515ba1b94570865105521bec37e89c90b8a00b42ae853f1e6205540e782b380e244ca0e7cf530be500b6566816d039e2b9c50887ed007600b454b42a994222b8c0828ae513922aac33e87bc82db09bc41687e1020a2b940b681af14d217ac4a7416d905a09bc033803b055238cc0b642a9820a2b9415485eb0ec227dc56642a9905a18d2137c10515ca00ec54b86e101822b9c416826f13fe0d5c1ac8a8114d206bc3b0863484df1b840608ae700ce2b8c031873300762a5c4bd898112f209bc61f8d8d179206b45978bfb15c22b745a18d091efa34043b88a2d030a0aa43bc836e84df1b840608ae7105a019c57180630e6626044bc8d8d179226dc416806715c617c46e78b2f21122b841ea8f7c8183019c57180630e6600ec54b8a11020a2b946aa87bd12f626044bc8bef1b1a2f2475487d7075a10ca033c063106a019c3be818d15ce03042e2863100c617e41378ae90eba1872137c06314221ccc0828c4515c906363be877f106a1c7c6318bd90be206b421081830c6d030650880670dc204146aa8ae480cf06342e280c115ce019c55e88b10a9e20d401d8a97056625ec5f7800515560adc13790d505d20ed43ea87a30d260d9c01542b7820a2b9401d8a9700ce2af44588a8106ae153c03187331bf639742fc8c4515d10ace0828ae500762a5c0338abd116239cc540418d820a2b9401d8a9700ce2af44588a8106ae1ef40608ae700762a5c4bd8005031a2aaa137c98b14d106360828ae500762a5c0338abd11622a041ab854f106a018c3998a0b188e18c2060c10515ca019c55e854f106a03045d18a6917e6253a060c10515ca019c55e883500c617ac6e78acd07960ba42ca8a69035e06346fd4067820a2b9403380c115ce09bc03382b3020a121435580c115ce20d43f591870a9a1e8c2078e828567041457282b314aa1162159c06701822b9c41a82b30fd60ee48c382eb00c60b2c15b823b07ee0b448dd42b780ce0304573883507f21fac159c10515ca09be2f58ff0847720d44309186818304145728add00c61ccc50880c115d21ef4622898112f22da45e48adf0fe6061431f848700421cc2060c0630eaa0302033c10515ca019c5738bf31fe108e6175856883070b2c0ad413d9d0a2d8c07f80de80cf019c060cae115be28440828ae50f7a191c50880630e660414572803b152e25ec4c08979000a2da45e48aab23461a1c23b8a0b188a1fcc0c282b30e61019e41a80630e660414572803b152e3a643aa875915ce2ba40d38a110f7a31144bd85f9000a1f24555406380762a5c15d806315c6019c57380c1027a11340c18ae10e0e19440e7897b000a2aac70a8c1f0daa261c03a839706162c6433f41838306073a0e5c54f0d261e620c1c18315be0aec0318ae3018204f42268a8100ce2b9c41a803b152e25ec4c0800516d22aac6d28ae9101a3bf46b786270781060e0828ae500ce2b9c15d806315c620d4060813d0e5206b4210882315d21e443708a110f7a35544bc85c5179218dc2fc8e6e827b019c5738add027a2af40e58ae10c82060a0e5c03b152e019c57382bb00c62b8c56e81cf12f600145558981180a030450888350472307c135869d059e0bac54081e1039508e601d8a970576018c571806715ce))) (q (q (ReplayFast.packedGroup 6 0x7dc1374273858a09ca21ec3ef0d521a8c38e851084fb236421e87cd05fa09f405e45f58d361a022f9c70f1989179e6438a5507f50e4601b8e092162179c1c88a928bcf070c242859714c217960d7857e8bbf154c801802e824f0da42128171024d17761798d9689d31dc4274877486df15a42dd419d86de0672045c6570115000617a8000817b1ea405e452d80da14b202ac0b500a9000e37280028b8301b488b45998b3217da00cc5990031054e2cc815289ab166426a402d8b8200b22ddc5bb005916f62de802c81f703ec0164145828a00b2266c4cd0059176e2ef802c8bb3179c01645b78b6e00b20a0c1410059051e0a3802c829b053401645d78bca00b22e1c607005916fe300802c8b531774016458d8bb600b22c2c5d9005915a62eb802c89a31344016454b8c2200b2261c4c30059134e269802c8997132c01644fb89f618120bdc22502f500060008808841b0f84106453b8cae256a08ac835022914ce72d81c28a5b0a7c6924527a3260b1a291c6952391009601288a0814713b40514521905a42ba28ac35d245d00a601487fa80fb0d7c03e44f58cae148a278c8211431009e01387b4813f0c0c04f44e5904231e20b7c06102dd10464168410860f1ec418344cf8d363f5225cc35d24290a1e1f3918480eb09b403a41b9850e06e219dc7130675053e32a814e80cb019416844ad98c61cba251cda104351276905814888f337c40f6446b96de0ada230d1e1055111667f782f6889b390c1a444418b7e00b221dc5c3005910ce350869b213d0fbe1f7846512e500360068e74881f003473f440b801a26ea202c00d11110fee006884687f3003443743ed801a0fb21fbc00d10bd01de0068076803f003400f43f1801a3e321e5c00d1c4d0ec60068c9c874300349194333801a0cca1cec00d23050e4e006900e871f003462f438d801a2dda1c2c00d23550dc600691ea86d700348a64367801a488a1b2c00d1ce10d260068a8a862700344ee42f7801a2c0a16dc00d06e10b460068b08858f0034587421b801a2b1a0f6c00d15ad070e0068aa0837f00345394191801a1ab20c7c00d15f505260068af082870034355410f987e27aa06cc1eb24a102f62d485af02fe02f2069c66d0b1d03260068d2318521ef491940c79b6e1ef44bd89490d7e2a1c576901f1539029e2a484ac814b111440840838616052202ac6d700ea1b5200bc3dd12bd003681680c9001a0294568400d8192029400680550fa2206441980170f6e1db4041853b24250036064801709ca015454a83a5103200343db8ad5137a2e9c567817b14fd029640c800d10660294242801709ca1edc4d18e5f1a7a029c1b590ef212617a447f845f070a4932052c0a5018e032455d40c790321f7405284410f6e020c7fc81c2810726cc0419014814b036406387b720221edc3b180a50fba427c0068833002e3fd427240c78f6e206c5c7834717be37a44a6801721263cb40c8802d0ec6269c7cf80d3018e2a2457783f1153d031e3db8763032200b4796894d002e424c40d8de917be2e3c1a389a701a636dc7cf87c509ca043c4da8a83150e1b8c0638445093a42147a7858d1272156c2ac80fd172e2df459b833f234607441ec80de818f206c4a68bdf1e5a269c4fe857920ee031a087c7b70ec606440168f2d129a005c849881b1bd22f7c5c78347134e034c6db8f9f0f8a345c108894b119e0d0407e858d08fa12744fe8579018f3a9406382d081a73e7c00b84e513a22be45758a6d15362a1457b81e1168624e44a08b7d118a41645c18e970636335c25d84b704a6034a06cc819001a005c27287b700aa40b44198bb921262a4c4d18a6507b600141b588c914fa24d456040cb832200b2056c6bf09721af2053c5770aea1b64498405392ae095200bc01700a620c40874017802e02b402980d91366020c05380cb1b6e340c4e28ad315a229fc5678d17128a40b43e78a94821f014c6c480ad1d8a1452029c053014b1f4402a4053819602b41b989b30106014c56a901515a229fc56781bf0bea2a52029c0ad002e1c9c4d98f9f019636dc3db881917d64044770800d058e00b4178810f014a050c57b8aeb1686014c17b41439b6e089468b840b15d9043e0568017141226cc6db8b0115f2247c57740cb819602b447b40cb846a03260418054815b02b406482350d3e276a064c0ad0c2600b400b87b7103201540068083137a2b4c56891a114fe2b54681840b1a2d02b674580ad08be15e44fe86530f6e1efc2c040ad8f6e3f8c056925b0af20c2c3db880f17d902b63db8c390b1a14b42418bdf08ca451a029c9cb1271005e00b8e8b03d9005e02a808300a608d402a808300a62b4402a8083002e20640068053019620bc567822514fe43e44e2902d08822a5476282db15760bc41a4817b14ce0eb41d58043021e3fdc2c2889f02022e5c2a580ac80c714c4292863280a7014c06487b71f12018c0c7814306c9063e4fe806d00de115c22f843924e630f2031c0630f6e3e2402980c9031e01cc930821b06260d9618586cf10050c4e0c7807308b6380210dc0c5143a195c2648392831f1edc0648063076a024e132839507321ec41859203167e10fc20240638f6e014c06486c50d921b1c76b87b310060e640318fff0126086c23e846a8127115c235406380da406c04940538f6e014c132826b00c6) (ReplayFast.packedGroup 6 0xb8c74181de84ab151c2a586368367029c06582a903660f8c1f083d5038603b40978977058e0b9c41a82f706261b841cf83ad10ba10ac2838255035e0f0414dc01304fb05342e185bc84ab20d412a80130536069c16d841e84ab032c171841d0d8e0b6a0d9c6e101da04bc0538977058e0b9c15981c305e2032c154800d05ee1bcc01a81ed0626095413e839f075a1fcc696885d133634a477a833f070606fc6d880ff036612ba1c1c83501960aa428d86c48567070c41a83fb06961a5417581bf12ce0e1c52a427d85e220d44bb82c70de6095470c81bf035e16fc31a425581960aa41b98313118622f44a98bc9166e1fe419e85f90376103c68a41bb8f4a155c2aa85bb096a1b0c15681bb080104be05380ed0dc20e74288858d0c2503de1518254814f03b405382c70dc20ee46e440a785ee00d407681ed0de603dc09780a70626217444282f706e6154c2e482a906920c4c315818f04fa2512053c0f7055200341738835025e0d2401a81ed05ee00ac3e8855301da1b840aa818f0c8e0acc039854d014e0e0c3498be304360bc40e18593076606fc1e0815b22d50e0e2a688350f461e6417191cb002614c429792570952086c8b5837f8b2606fa053c54d106a069c0d7804d07621a4c23181cb0f46029c171852f00250ace0aa883500e20ba42cc82b3035e0ec4164c54f1afd0ace41a81df1dee3fec34e80130f06071431b429b8d2a20d417581a718ca3bda097c2e700561a5407b80ed0dc220d417588b118ca3fec88183c1059206b48e340f785ce281c076c03503da0bdc18986e1056e01dc07b80ed073a0b1c09780cb0aa6063c3238d15111e22f4448829b05660bac08f8fc303860e3c7318a55037d0ace0f680cb0aa62f8c1a4429b8e8a1d1c35886d11db104be17b80ed058e1bc43798077056e00d40f6831305520f6c09785c90566266c14d83a9164e32d460d885d0e9617f4215412f825e0adc15483db05ee01dc729818e82eb446c2a6916a825f00d40f685bf0f4a0adc15483db01da0b1c1ce80f700ee0bdc18986e102ea189c3d6818f001a193c2dd85bd096a04bc1bf84f302aa21742bd82530706255436144f3a10e19521bfc54d09e645ac33c81bf0d2a0dfc1a4465587a21622327c3db0b0a16a4039852305d20d243278b57126a0d1c94281be8c9f23345b4862a8c4f16fc313843b0b7a16141e885868c4f16fc41a89df035a16a431a437f869e1aa20bac5bf056e0f6c41a82f7073e05d40978167210e0dfc46a8d230b1616fc3d686270a9a45b442285e282eb16fc15b82c705ee10ec2de858502ea446c1e881c3000a25142c387ad0c4f148c2f1c62b069110fe1a581be87a310fc7c940ed81ee20d403b82b7006a07b417b86e112ee05241f886070dc20f442a980ec87a30f6c15483d119f903b6439899b0f56224c37786ed06261b842f1838306fa056409a839f038233f407682a88bc71b3c439899b0d662c9a07bc0f70a210ace2a98ef510e6193c35b86b50e12369a14dc8d513360dfc1be813502661acc12881c10ff217ec21540358df200d407bc2e712ee0b1a01ac6f9006a01bc15940358dc21be401a86d901ee0a6c0ff867f13561a0214dc29b185e15f207bc18f106a03dc0df80d500fa146c33f81c306920fec12ec2f103a606bc2ba857921aa034414a831b07aa22f459b8b5681ef063c17b810d0af227f4068885b0b4e070c5fc80ab05e20d2c154867f0a46074c1a4831b1732369201ac6f908ce20d436c86e101ee00d415485e31f86139412e80130cee1d743cd45e3906a0ba417190d500e618741c6c1ad0c69097641a8fc309ca0e3c00985e3084220343138d6e806b119c0c7845f106a0bdc3f6800d006a0b241a482111b4a252c5b488cf133a195433586710d2201cc150825d0ae60e340e183fb05e22d5c33dc3d5084210740d782da84bb20d433d81a7035e06fc1a79061056e097434e80130f0607143184691835a17b433dc4210c6a0f5466a4671906a0ba43cb90d52262383a32ac46708be19ec32a867105d2435441380728ce320d43cd8ffb05960b1421082a123510b2641a851b0d2a0bac7ab804f1ff60b2412240358fda119c41a86770ce200d41758f570a463fec1658e16806b19c433b81d30fda063c233845f106a0bdc1a482111b4a252c42780350f363fec1658421083a06b40d7913b05b500d616782e9045201cc1a3803507f503de17b86f90db2103c37080f70552182c6c383390eb625a207bc4670d220b1c88d81c322060adc0028999128a232441a86e1196a17e407b80fd0b1211cc0c7833919d214bc7ab834881ef070c41a90a51d0a081c1a383fb06961a5417580f7037d1be637086f88db31b8436c86f9873a3fac28846d98dc210f417382c70da717ac72746d1826604d441b46cf806e0aa2364c695055d1b1e34a87a31ff61e6c16582c507320e540a387b11966148a362c349031e365417b46ad801a3a52355c005214d1aa61ed8dc6855f19546e24053855e014a2ecc65308be19e22ebc5d90bad1a8e17881c28d3f12d42dd45d78bae01ca33ec15300320392315cda5031d184e4158f3e8c23170c2a580128c0f1f8c3f085d717b1181603b909a832716ec0c9802c8c03193413345f78b464262288c2f705a21b8c0a442e785ee1b9416842738c8e1d145df426f8d2a0b9c8d3879b04e6)) (q (ReplayFast.packedGroup 6 0x2dc1fd855d190e13cc1a381af017f012c715838f025a004c10f8171243902de279865d07f60d1c0e182f1069606fc0d28461016e0bac38c87290e361c1c16381a909ae10140aa81bf06261b841118167070e0adc00283a51abe477468c89991bfe263c0bf824f04a609443f98c1b118210ac25386b910ea225443981e50b0602fc15d416783520bac370841b073e1f5c4c48bc9001a1fca05bc0b7058e0694168846103860d2c0df84f30dc20fec1a381af02ce004c16f836b13320f3420d83d504310f361a386e1038602dc0d282c7069606fc0d784f302ce004c1fd82df06d6266416884610a220f3415b4511834a02dc23086e1058e01841a381c3069606fc0d784f302ce004c1fd82df06d6266416883b722063ffc27e85e308090dae5f780050fae0adc1cf83e70835086629587f282cf070c1a581bf035e02dc16381a505a2118417884f30dc20fec11181790a4a0dac1cf87d7131e26246948bc90a221c447ff910302ce0adc1ed8d190fea3c3c75f8c1b0bf2127c0cd889d01fa08641a24511834a02dc23086e1058e0dac1cf87d713122f2414f806103860d2c0df81af05a210143968d0909fa2e321b5c3fb09e6070c1a581bf034a118416880b7058e14940d786e1068e28c42a08fff00e6101472484fd0bc626645f7836b04fa41cc28881ec8bc72e346844541868e070c1a581bf035e0fec279809502b60e3c7de84348a571ce40c74525870e0adc0028999079b3afc0c740b783860d2c0df84f307f60d1c5fd8723079a02dc41685f11aee0b7c0098f8f032a37f42a840b78e460fec1a380b6871f041c71541a589e60e3c0e1834b037e0fec1a381af1042108c0b782df002618740d244f38dc20fec279852b01960e441a682f1069606fc1f682c70c1e06bc4108555225e11e42e48525101a0f541f582b7074a1f6c4c488d106fa093485b85410a3e1cb432886de8a4b183c3af85251c9218da2aac2e5053e35da0dbc04b013211fc0c781b7169e12c471482cf127a14d428f87730882102c4b1452b88c213cc2958c87069a24ac4bb8aa30aaa45247ff84050b6b000c54d4555868e0fec2958c87035e11e42aa84051ffe164c2a1c04b0d36150c5a78e291c71155623c852b069a25dc5518c87035e1184279892b0d5e41342aa85b5190e0fec26785938b22128a295c46109e60fec1a382d103860d2c0df81af0a562fec7ff82c7080a21a40c7851108f215542c985b580e639242a086328b27191c370807105ca135c8ea81110b8a172434f45119ffe21a45fd82c7035e0b44370913303060b94288867309ae15d42e291d48a23063c0d7807105ca424426b8511040e17e469c45558bf2152c2e488ee8a5713cc16886e100de01b429582cf12ee1cb44bb82c703860d2c0df8461031e1ce425480f108f241cc77d89908a57070c1a581bf07f614ac4168531879a1a5a295c4f305a21b84163834700de070c1a581bf035e118426b86090a2306bc0c787390fe616d48ea44f387f60d1c175869509e6070c1a58115037d13ce1fd82eb068e045464344d787aa0f6c20d9103056d130603981470b7912a609784d1091b152c2dd444d8b8e0c72031c6330aa2147c03186da881f0ed41db913288031234346439d8b2211e21abc4cb0b7508ee41a8bd9079a0ee463191710a9a482489f926d0475087e51c821e86ab195c5a642ff905a373c31d42e1990e0fec2f38dfb0082240c10142bf8ad23cda138caf90dca2bf212ac30f06ae1132113cb01044e2ac209fc13f0d3611942ba85c521921ec47ad897513a6194c06286e9247611cc23f925b0b1617e412a82bf04e228f44e98f5b0d364324329925b17f10afe4e98f5b0d364324329925b17f20aa2138c13f0d36432431e8f5b12ea119406a89d30dd2194c91d84730aea17143d880c508fe496c2c585f904aa09c415f8bf915fd0afe343894516d22fbc4c08d21243509c61638afd154629d47cc83591001095606687f1133626646918bef1fca356c8f3839f070e0e5a0a7c08f23f6053c12d913284730d5442481c28467154c2dd422d8d2a0b843cd41c585fe13020d9c07100da16620abc483067207fc2bc81fb0b0104be2c285a900e503b65ec85ef0fc1029e2908e83230d010e41a8238806b1b8401a80ed014e032c154812f12ee0b1c173800d03660ecc02181c504aa055a0e2c5850b523eac0dd4157837e010c41a833f02ae153c0e587a3057e004c2a5852b0b75055e5bc8349031e084417b821b2346252c427829b059e055a021cb7906920ecc18180cb05520bdc3498383031e086c4a58211109e0714119806f00e209540df8043069e08b40e9832f01f206841384255876620d40d7835f04aa0e1c20f429b80860d3c1174233838a1a4c41a815705d20b8c039833f035a095400941578766055c1d841c587660c0c41a80cb0b0a16a403982e903f6055c8f6823301f2414c34e84d70ed6071421d41b381da029c0978977058e0b9c41a80cb0552003417b86e103860bc415981b30b0a16a4881807305d206ec34a818f0692084433d8b6c837720d44b387a3070e452a0d9c1c3014e032c15480ed025e25dc163800d05ee1bcc1738373006a07b418981b3053606fc70c88c316d2254c0c786471e3616fc2de81bb1e4e498c34743838d2a178a19fc8350b86428214dc835035e095414d81af106a) (ReplayFast.packedGroup 6 0x3c40f6405f80c60b1c0e18461008a266400282b7133a36344a4899b0b8a08640d780b707f60d1c29a85370a7202a402f85c903da3cc4319830b04fe00d4328840f208e056a13fc1af0ee20b3c1b5815a80bf018c189805f121a0b1c0e182f1016e08641fd8223068e0bfc29f8405006a3bd493584bd0f860a9436040a984460eb42e7827f015101162e28219035e018c16381c3016e0fec1a38cdd0fe21fcc59385f907c60adc30c83d5056a0c4c0868223054e011215ac1af09b6174488181ed055f28c407842a7875a173c49d827f85fe00d2022c7c30b6608043ba8855094e259402285fb120212642b5853e8427018c1c241cd99ba1fc431087f281531f5c6f38989179233743f9819d07c61de202cc46100c60b1c10d82d103860bc418983fb0446084c29b8539039a127437a87d523aa263c4c883e107c636644608d8d010e10ac3b888b905aa016413a83ab04fe02a418e8445066603442be41cd80c60b4423082a70a7214dc16381c305e20c4c0e687f111de0f2c4cd899907560eb469188d9031e099c02f8e251d3e24343268d2a839b018c1688461054e14e429b81c3058e0c4c2fe818f039a10044a28b6917de26747548b4719ba19d43f941cd866a085c8ea81cd094e1bf41d68200854f14dc03181c3058e19a415b8219016e0fec1a382ff080a00d447791d507c20f8c398421380c6070c163846104320b4405b83fb068e19a415b81af0626088c15a80350dea052417f8213054e26644ce8bef1b1a3f6c3ec42a799ba1fc42fe85fb055d084e15a8669056e1b9437e86fb05e20c4c1ea83870fe60734283899b133226741d68d291a4623646c6826700be1dd448687c3054e0d140c782131d3e193426384bf017216ba18ac2e5076a099466c42ff8ca206bc15d838705fe0ed451842ff835e04bc17f84cb2206038c03942ffa4b2004c2e185ba857713442e084a8855f0ad437e86fb010e129c45c820105aa0eb44cb8774852322d449782d5010202142ff42539cae1a320f4c7410e7d06562ec82af01ce0f1a084c82d1aee1fac1728dce80c7018c1cf83fb069a0e4405b8219068e0a44084909f032a11e42c884a3035e20b46fe8b4f0fd605cc10f4195869a0e44148810905fe427a084c219032a07a4039927302120fec14882528213042474c8404821306540f4807307f60d341c88aa5052224ac54d80b70432000c15d8aa3094604240b9918683d30fec10c81e9080a0aec251804b0d3623ca0f4ce9907f60a440f4825388f21644251869b04a507a60ca84671c0106561fd834d0722018c1cf80b704320d1c17284cf03ee128c15082bb080a07a4132859108f207fc07381af08360b0c1fa819522510aee1a68391154a0a444958a9b00062a8c2c882ff08f108b611691a285230fec031839f068e283c10c422d866a1fca0bfc6d522d2132c0394063845a05fc10c806307f60d341c88aa5057639ac35082eb062a1ccc05b8347035e46c4942851d0a8e40ec03982910db63f142ba856906aa135215dc063069a0aea18ac06307f60d341c88aa5045a1a54790422d80c60d341c88aa51e4202dc1fd80630e6642e204cca03027d018e116817f05fe0fec1a68391154608641a381af062a018c2518f37213d018e1a383fb069a05fc17f8aa3043206bc18a822d12561214031815b2292026218ac391154a4354172831480c708640d780b70c6614d449d86f517fe12740788f310aee01c4073826300c50c562e290d51976073454883d5076a106a04cc219035e0d341c88aa502fe0bfc55183470132171486a8cbb050e2a4204cc17f069a0e4455282ff1546121410c81af045a24ac1a3809900e203c424e86f50fae0b8649d89890a6a2f24701863281330a8c04c89b900e6154413a82870c66424c54885f90b7e0f6c65a8cbb1bfe173c2e689990382234c4548dd706fa3ebc2fb422d82fe0bfc1fd834d07222a9455180b704320d1c17582e10bce20d40d7928507aa147488181cd0fe617144cc903b0aea18d45f783d302b61f5c14882cb045a00ac7e286da85ff02dc369417f87f60d3405b8219068e11e40bf8aa30b22128c0d78dfd169e087c0b9806f230d0aee1c88f1e853b20b42c687ea84a708641fd834d08f20d1c2c884a3035e2d3c6fe8391043e02fc2a1909e82ff08641a681af07f60e443e8817f08f20d1c2c884a31bfa2d3c10f909f0866093e2a180be82ff11e41708592816f08641fd8347016e05fc175809d049e128c41a855504a60e72127c24f07f608640bf81c305e20d1c05b849d106a1554129847905d64a1403081af0dc21e3c2df818f0aa618fc7a74253835e14748a48072849f0d1c1fd8219016e05fc175809d088a0ccc41a81af250a155428e8061215601ca125c2eb18c620ac298409d80961a8404e829d04950866643843f038506a63a082d482ff02dc1fd817f0ada059a0bfc3fb02fe02dc0b389e70709059e0d781670e4d069661f8bef062905fe05b834d0722427c05b83fb02ef279c0d78167905a155439584fd05fd038e0a3853d02ee038c269802c816f02dc64383fb02ce11e40bf81a509460fbc09f41a582ce11e405b8c870022121405b834d02fe101464384f3125606bc0d287250e46154417f41a587222a942da8aa282ff059c23c80b7190e45247ff416787f605fc251869b02cd05fe2c880b682cf))))) (q (q (q (ReplayFast.packedGroup 6 0x42214ec2e106960a7427b83d087a717ac4168dcc879b2c0457c8d6315110f1e54f8af905e239321dfcad3152a08d48be43bb95a632fc7be4153905a054c6dd43558b1a238a0d0c6e30341054e2f889e7105a054c1aa429f905a17ac6dd90b30c0e25dc786829f1c0a2f640c9850087433f4435f439d89de0e3e43e84a702061e3212cc21504b221b21c5ce9f10a623aa1c0cad114fe46844c68c0886e326bc007436ba50e2602196d02701ca0cb219bc6a7066d0d561df87e2869b312c85d88ea82e716342df8172854b152423182a4869716fc2c34335956627648ba82f9135e1a9c47542a789d20cd2152c4cb0a0906864bd898112f230fc4a484291b1a2f2468082a682a70efc1818dcf0b1a43a4152815301ca06821a2c7310fe10cd648b87748603164456042f583f2064200bc0170ea10bbe4a4840b16aa12d4170c5bf0b1a16ea153cd091efa1cdc5168185054d06860d080f90c510b7e5578ab1233a29ea0e7c2f5039d0b56179864d0e1222b47088266858b11cc685405780ae05343ac42c396ca2a4a11cc7b90c1608e215acfc520c61b72159c5bf1f8e16ea158c0b91f090a9e0298b82854b09848b3907d0031054e00e862902a6025460c907c84871334246423b8c9a127a11cc9191ad508ce511807281c306bc28e40b181620382116cfc9003d04ee0f685530d5e00d4189887110e642644a9892507be1afc05685cb0275069630282b6831b063c0d2818d045a17ac1d8422d905208b46dd8076845b25dc10d81490e861abc01a8647045a2fcc0f6833316b6349c49c85bf16fa1424119422d82921abc01a86471e9e11142ba8332831b063c0d281bf0d5e00d4116823918c606340d6865e847310441a4882910921fac30989770472070c1cf82b7139e0522116c18f034a104402683490a9e1d0c3f686af006a191c189858d0bd6373c8b8865b03da0ba4390855312ee0524116876b05460b2c16282a103a62e4449c8bc9172e2df468a8cf51f921af48a881d105de10bc1809033056d08b60a486af006a14bc25584451a4e086649c8b971b4906964148647034a2f6428d834917e607b43a182190fd61c640a4911908f6070a10ccbf303da06bc2c685210aa60d7c69881c2834b06bc2f78e82832b006c3de41738fc21f9414f85bb0b7a2dd45fa416389a216ea094c547003a0c2c6fc8b8504da058c1db85291fce18da08ac07307160caa07dc585025e446c174870d02fa109205bc24104861a840274081a04e442c04740638f62196432b907480bf07e463d812880b317246be405580aa2ca202bc147042637e407d401b80b200dc0b983fb00b20bac03180b704320d1c23081a500ae0b1c0c781af141e20d452a839f0036127408a91b10a9a151c881805f042616fc24186350b0e04bc2d483ba80bf086c31f81c3056e00144a28cad11920f541788313021a065411688d511ae224c6cc88731122264c677855303da08ec040874f00bd08ee2ac810d04760a940bc85fd00260b0c36d84b51f8a3d2c2d642a581be127c47890a4847704d409985a3094e1f6c3808200845b070c15b8005128a32b4464831306e22fa409a824d00be1b6c3a784d5093e109c43f80df020642920cac55b026e308208aca55141e0bac3ac875716a618341f484350b1245ac8b68c2f121e1e0c121401b94aa20d40d782eb0d2a3d5c0ca9009022a1d645a9815b086a1624093801b0905084e26986570da906de1f0874f042e267a0cac695032906962308063038600340d282b70d56016403180b704320fec16381af021208ec52a41a580c601641fd82eb068e06944bf82c6834b1184031800d031e016401a8405038602dc0d282b30291069632381a5128a2664116417380b208641a38164817f06bc5a781730701016603180bf0552016410c83fb068e06bc410881705be49fa05fc06304261fb41c28063054a21a401a840505a208641fd8059068e04fc34d81c305e206bc5a780bf02e705cc13b40bf836e02fa152c06304261fb41c28059016e08641fd83470ca21a6c63384cf009606bc479824f00e509fe48e8873177615c213bc04b210638aa109c3fb043202dc02c81b5905a04248b88ba30a922f62076c26524060e1c2db8b3280b301144168058815313441c34059808a02dc07680b70fc6011602289ef00c6011402c856d0069019e712805f0c92131a02fce250d121a1c10b880680b3018c168821b031e0b1c0e182b7000a258c1d2804501960bc41898219021a357c033898f00b234648ee805f05620a946f3405f826e04d446083a5094e127c43b82130c9606d42ef844c80b3018c0e182b7058e357c4c488d1131e0b4400289630436063c0338059029225141d2804501960bc418980b704320fec111833507ae0f641d0842b093e1944459805f1db604dc05487330daa3dd410981b10c96177c43581ed03a607fc3dc90c4842719346c784c681533894403868c80bf093436b87331bce09dc16a405980c60b1c0e182b7000a258c4a280450196086c16883130dea357c4c789891b32063c8ed850b0c7e2e4484283f703b6111c2ad84d9003e0f648ee404580c60b44230852b00b2171410c81af08c2018c163821b05a2070c109804507563aa437e82e0808b08642308063058e070c05b83fb068e01144cc899d000a363415b805f0ede00d417f83150b92) (q (ReplayFast.packedGroup 6 0x63c1d8863f038620d417881a10692295428d83d5073e0d34464818901a224f40b88319043e22f468a85530b7e08f421d41899f2e44a20b3c3950f5e2e242c5409d82ce153c0208149031e18fc0f681c3013a11142b0856f11d634544a288bd063607841a488f5058a00fa04ec167008205240c781ed038606240d08349013a22c20d0c63f03c22ef45e989390ac634520c4c167008205240c781ed038606fc06d8bd30692153c31f8835116223d437087331e9e31dc2a984730b7e00fc2c486310c72309c0c48d3682cf0104351409d85d60da404e40dd875a174c06e8f9c80970eac0f189948083014c0208a95159e2b64421816700962b6c40e801b07e6015e500846a80972b4454a801b00a62b644e287bd12f626044bc8bef000a1f3c5b48bc9166e21445548ad30042012c0aa8b47075a08dc2df88cb00ae06820b3c041159e2b444218a9504060eec0298ad9138a1ef44bd898112f22fbc5b48bc9166e214401081670f520d2c0254203952a080c14e434b875a3d144654041806e010218ec0cb0aa6059e3de8d1b12f50106020816700d1051e0a3823700ad059e020816700a62bcc2ca8a6b04061ef44bd8bef000a2ab441a8dfb035e16fc0ad802f073e0f02128c5bf1e6901060b3804104960c040ca897b130225e45b48bc9166e16445658bef1a8a214461f8b15053d092e0298fc08083059c125825104060104170caff0c7e27943de897b187e2fbc3b3844f10a235140e0857b1a35010610187bd12f626044bc8c3f17de2da45e48b37162a21446a2802900820a7e31f80210097358440540418a9e2a14350804b008212cc23e8c27244d09460298b1315fa014c31f89e1040604343de897b130225e43b38b6917922cdc01082f111d6155c2c18d61071d080e12a8dfb0082080c4818a548497059c00d81d125221ef44bd898112f230fc5f78b6917922cdc58a88511a8a35842ca8a1314d9074602990ec833f153c81b863b0272056a0b3c167031b1644549416780a62a94551801b0f7a30a40ea81670b92154c02989b91546384c3f441678b7e37ea0a9c83511620bac47a86e1046e1ccc3ac819f0f4100a60f08e7312f630fc5f78c4b0ece21446a289611d56070401489be821316fc2c540a7876e059a029c977014e0efc084818d105a029c3f3805305a20d5417b834902a607b415b85532422063a0c6ccb1014d04260538cb1021105ce94b81730b2a29dc6b18a6c82e70d2c56d40a7905a014c05385eb216636ec0b98349038605241b282b703c20bcc5f982d1053e2d0c7d8893912822f245be88c503a215dc4348e4b01a22e0c2d2831d06ea1fe20b9c0a717e60422053c9e7014e04240a481ed03860fc40e8810905a2014c1a482f7168624e45be80351c9612d40b9855305c1029e4f380a702920fc412580cb0319092e01a81ed0386154c0b9418d831a0aa20b9c05319ee0d22053c0a700a6092c1288173006e2a3a128c24b006e2bd20b9c24b04a205cc01b8b0682e70bc4029825502e60eee01b8ada84a30e44552424b905a014c3f6824b14fe164453e854f0b2a297c0d7922722e217c46e7865b18c60ba4900876b227e1082125c24b15da094481e8aac87730e1c00981a7083d092e81e83bb035e424c1258ad31562154c1ed84591bf6197c2fc87331b6e4262125d0930036014c1dc824a87774a5c81e9093003611441dcc17315520d2e6b18ad085df076411442519ac62baa125ca9d14f22a446b18a9a82e7154c0f086411a3d04ee17b818f001a191c09d40a7905605ca029c053014e2fcc12840a7835e092c1b480a684a3014c20883b083a30d2c154418d831a0bda0b9c6070e42318c2eb8c9a82cf0e1c210405387a625dc0298109105a1f9c1f88149031e0fb4154835510d20bdc01a82d103da054c2a982b702ce121403b81a51e9e0e8479285fb0bfa2294128892882cf07b410d8077194d014e4bb89e702120f4c0f6818f06960aa417b83f110d200d40a481c305a20c4c00d82f105de23244a291db18b238941dc821b02ce06fc5b181730aa60e844398f4f1e362544224827b03a22d5409e851300a642620b9c82d02e50ee667c8ca712720b845be8b7e821304241a5c81504710c961af832481db194407684d10b810b7624f864d0e610a765338359152907f61ed8007164d06d6308814c834317142de416389a610ea0a6c1630b7a053400941778b7616f47ba89f0821325dc4f3810907a62b6c2ca8a770b222b2c0b38a8f002a2a941788af5161a2c1c371902482cf05dc0da410992ee279c4168db7019a0f4c0848167003606843de898112f236345b48bc903fa06bc04d8c45077617e48b8863483fb006c3de897b187e36dc1e8834b0b2a29b46048a5e83432bbc5808af915122b5423d8a9e82cf04241e9882d02a62d7c1e682dd1c3e0f42084c3d31b6e0f2400d83d70f7a25ec61f81a102ce04240da839f077207f4849834d053906861e4801b07a60f5c3de897917920f4411a81a10b2a1a64536908114dd0f5e56a80650b22059c0da8ac487930f4c41683c906ba04244718dcf0a5a2e7a1e8c7bd053a25e42ca8bc914c63b2c53743bf8bd6238a1ddc7371a123df42fc83d50c72108429a8ec686970efc56742dd86be06bc16e429d984a0eea0d0c373077208d42ca829d0aa604245358a610f7a0684537410982ce) (ReplayFast.packedGroup 6 0x2a944f281950c7e031c357804505d620d402d8029050223240d48acb0b2e29dc28d81af01c229540879093073e0f5455c89c1067a03f410a9129024e0344039831904ea230c45e8b5911a2345467782918ab20b52140c0051572043c53b81a90f01054e0ca80c7008a20d402d80290f7a25ec61f8b15017a18fc3de897b187e2fbc1078979179226045b4802102a60bac41a820305022d1c40581790bfa1d643fa83d5052204e4102d1b10d3a1534135820485232954142c9e3154d0a0610187bd02a62a4408782c2841f1c043eb82850cc5080e3de8979179226045b4897b04060ea4861420397de0e9c31f8021101607861ed89c6832b1ef44bd805b15fe2a6c063804500520014557810f14da1ef40a987f6827308dc2f681ad076e087c3c7410f906a043a01fc54f11ea352401f410f8a36038488140c780b600ac01480c71aaa1ef42e2810f12f5031e02d80290aba274454d8af70f7a1f3c4bd40bd8ad216fc16c903702ed016e0298aa3008a00a40298afd0c7e1ef44bc8bc9162626045b48487027200844bd89e100b62c2c2508bcd018e311202dc05303522b2414e80530eda1abc57e863f0f7a25e45e4898116d200842438b3712f6312c61f805b172219944d284ed1ac2014c4f083dd093e25640e7819480b7014c3b686af11b230fc57e863f13c2076c6b08377093e0784445864d00b6112c5f888eb1cc202f4271866083c3014c0f181db187e2bf431f89e107ba127c4ac864d0e0a23ac30d81ce835320d40cf910d1161065687987048273014c57e8b130f7a25e45e4898116d200844bd89e11dca31143f980c7830a127c39882f11c4a0c5a022c20f018e0a0401480450f7a25ec61f8aff151e078460b8b0d1a821b845de8bef12c2001455c8851162a26045b48c05106a04e45a38201116a0a6476a848b159504e62b4813904fa05560a18040808b00a42ae8281018e1abc10787bd12f630fc5f78c4b162a05540228225151207845de844512f22cdc5e4898116d2057c2b4857482bf30fc5f78851162a2d1c14f404590a22be454286f5163e07844b0815f0a7e070466480450351055601487bd12f62fbc4288c3f162a25e45e4898116d2157441a81950c7e008443182030eb2082c0a180410dc208dc6aa8b910fae055429f81db06220d82101cbef10a205e40d3860d101618d45a38568808320d43ac87990f36151c0204195906a1db43de897b187e2c544bc8bc9130230140028a85155e078414c82ab053a0654101420f80a6031c84f87bd041e0a44548429d8ad20aca148c02913022da454d8bdb106a0a640a1853322ca11cc3998f332206087c2c387ad22d243541c68bb0827320d42b4827d206e408c2a581390025083e5528a9b0f7a25e453c8b37124d082e41a8290818f0a04014855d018e00ac6db87bd203e25ec4da87cf150d031e0158aa515362a7453c8e6b0f7a105c62280c712f625e4107820b187e2fbc4a48bc9210a26143eb8b810fe60dd42894299833e43542f4870d05d2065c0be8ef70eb10a460cf910d032f153c0cb819e8503014c57e863f151a1ef4293897b130230fc6258b6905220a042508c088503014c5518a8d15fa29745de84ed0d5e1db414089e105e21f1a140c05313c20a0476187948523014c57e863f16263b9468b428187463b4a12bc25712fa1dc212bc2bd12ba26c43e1850f0ea508f637d85cd1aa9011648287bd12f630fc81089791792260460288d903c2407c15589a50f4a1e9c37b8045085506a63de897b17de3aa45a389811b1a30fc66486f5163e40842e682bd0402099c45c89131c76011c6ed8eb90eee07840d4423182321e4a041c0830025087e41a868302b5080e6aa85cf0f7a25ec61f90210b9a2fbc42881c1040225e459b8bc91302301446c8c4b03c2407c15587a50dee358445384a7016617ec2168c44832b1c043de897b17de2d1c37f82bd11720b5c13382010dd625e459b8bc9130230140f082291b96358410487d3094e19342fd868a82bf057c0b0831e814f06b4053405d82c21bd404e87a70c8219144d78195110e22ac46e89070baa017412b83af07b60a0474241a1963e1bd43de897b17de1f5c0b08cc9011a17343bd87bd130230146c6897b187e0a1416986670eee08c424a8fac813b05843318bf1050a14fa020c2e3002500a60298041005205241c282d100a60b1c0f680cb031e18fc37a81c300a602741634195894e07a46208eb880d3154c1c5402980a601040148a95159e2b6456a86f51086407c53f8235155200144bd8194808b0a6425f80b30bfa16c2014c029008a006c0298af3019617246aa856d0055011600d804100520e4402280cb0b922c7c2a987bd078e25ea022c56d00a646bc18e4029840601a402982030342010402280288407014c02081a1090a006c3de802912f626044bc89cd15e62bbc57a8aeb17de36345b48bc91a8a3aa44028dd3179a08043f881850406180c31090d70d1a1dd477582110521080e0428ecd054d00a63de897b187e2c5410182e105e21ef44bd8bef1a8a21444bc8b37179226045b48d8d0052358481a8a1315f21bd440282010f8607a43b8420380a61ef44bd8c3f162a25e45e4898116d212845898afd082e1fcc62e87f10c7e061428b83368343014c020909e82e3076c00f409d85e20162020c01b0082052404e833303da))) (q (q (ReplayFast.packedGroup 6 0x4765f789490faa1af42e2869e81db29fc08e8ad28107194438382bb070e020c3ac827d0b0a03b4097416b836e05ac00081b3076216fc41a81af22d618d42a68547025e440c1c389a0836f05ac00081b715b60aa4149c59103662b2a0dbc1b703860adc14f81bb800a266446482f307b6190c35541b782d600040d990a9000206cc0b581db000206cc0db85bf02d606ec148c7bd046325ec4c0800516d22abc82a8a7a837700040dd87290b5206b43c741bb85d6000434a883520b63fec1658a55076106ce41a85bf206e06cc2d48728836f05ac0008707036606ec54d8a910f7a25e459b81b703c7249c53c41b78d2a06da0ddc0010e0e06cc0b581bb03b7092c12c41bb80021c1c0d98056836f1c1c3288d2f1f2106ce41a85bf206e0b24174812e82d700042b4843d0aee16fc0bb817b0b7605ac0788f75234e08c42c441778ad216fc0bb417f80221b24512416b8e5205ac3c7417b8ad216fc512817682e31c1c02041679b4a297a0a3c259000a2aa2041c1470f821b5c36a817f042609ac26883b7010504761b587bc81ab1714753404b81aa27f485e4001806e0002014c293076a42243118166800301141548001058e00a402281c302920a7c01a804b07e215740e18313053e0bdc3e78999128a00d40c780bd001a26b4678802119ea121c70e85fd0c06127c45582f107b63894156864d0741000602282a9058e00040148045038602f40a4817b053e012c0c7863f05e206dc08e87d5211e263c4c4855b0ab236646948d231792198c4d7802102e1047615b86af053e0c4c2e285cd0b9e06cc08e81be82f71abc14f831302f6063a0d9c83501c20b64881821e82f718fc1798005074a357c4a28999132a263c4c48021090e078c0ed8d9910e623440d98bf1052100060148045053e052437a82d1017a1bfc38086e10d5e070c189855d031e18fc0bd834305e206dc0dd898f131223046948d2310e62f24010855b0ab226bc215801f0382076c4e18000837720d414c8373031e1abc0a4829f06262d1c3ec839f043e04740df810f05b244bc0a182e9037504760e081b705e218fc1aa811d119225141a6434383860a7c18982b706ce0bcc4eb898f1312076c43988d1052105ee0a4818f0c7e0a7c37a82d10dfe1c0435783130fa6173c05981c106860adc17881b702f60d2408781bf06aa04742cd88c9133231bc5b184a686ab1eac43888eb119e2da41a6c99916c6008421543438c7e00144a289990042121c1ed89c7094d06ce179908f0c9a136486f405380a606ca138c05304e10cde0298598863f014c88f431d80a6128218dc05312d50c5e02983ca8623014c93442ed80a63c72170c05323850b5e0298f9485ab014c80a42d380a63b92163c05307090b1602991f28587014c90f42b380a647a2155c05313c10a9e0298b04853f014c163429d80a62a8a140c05314e909660298ad884af014c585420580a62bf20dcc053162506a60298ac8832b014c579415f80a62a320a9c053156d053670e8d3913320ab449940b38e020d0a022c053016601145798a990f7a25ec00289ef155902ce0228a99016600a40298aeb15de2bd46e98bcd15e61ef44bc8bc90fe206142fc800315da0f544bd8005155a2fbc75480df047a2d1c6648cdd21ad037e2b4836f029a134c265826b02a502ce01b805302be01145798af5016634446db8aed005602e63de8c451aaa25ec2ce89368167014c0af8835008a2bcc57a8aeb1532273401487bd12f626044bc8c2917de312c0028b6917922cdc5a38aad1dd60a6455f81950bfa45845248e9f094e127c44b80df0ab623ac6d990d70b9a11bc3ea80b301720c6c3428f6d0371037e06f80670fde0cf20cac83505322afc09c87bd12f22f244c08c0515d631143fa873307aa065416782e305d60ba40ad8a8321aa0b64108884114d5065641a820482bf00a405ec83501790476178863f04ce0af432688af03b6096208ccd611f35031e4d8821707f1016e0a3839708e20e1c30884d1087501160638029008a0e4402d855d104204643dc860b21d630c461f8005162a0654559411980a6011441080c700520e4402d82f102be1ee4305856d17f2161c5048f9908e631dc78e8445128a15d42bc89fd1896435406885a7023a04641728cb70631057e029839105e218fc54687b90c1615b42c384731a86251478e40c7806e011204ec1af06d2295422991c50c3a151c85b405b80a6032c3f6855d15fa274401b8af90f7a1bd458f823d12f626044bc85cf17de00143e78d8d166e208442887d7155e2bdc1cf83eb09361ebc178839504ae09ac13282231dfa0bb4272890a808b014c014855d008a016c063909f0f7a25ec61f8b15013a06540af8b0c832b18fc3de897b17de214461f86f5163e2e8460b87d717e2076c0b086011131057e029809d0aba1ef44bd8c3f162a1f3c002911f12f22cdc5e4898116d20894580815f0ad216fc0da85bb04d60f9c26984cb02a70c2c78b409d80a615743de897b187e2c543e78005223e2fbc4288979179226046c6822315f22bfc57b86f5163e1f5c0b081530a7e027441d84db0c7a3ae43bb8733033a27b445984d309a21bdc1c38e23015d054e57c8b1f0f7a25ec5f786f50fae058457f8851187e2c544bc8b37179226046c68223047a0af410088b9033a1dc46b081e8818f00a441a80bd02a6) (ReplayFast.packedGroup 6 0x7343ba408b8036000454d8a9f08aa2a42000c01b0001012e23e88be800300dc0004011909a1fc2000c0e1031e0aa40e1801102d60004021804b076207b42a982f10116102c47582f70c7a1c1c818828907d205a2045c94511920bc4156834916ae36941ea82f702d2194438390310511012e000816b0022010c41a80e1031e0aa40e18313053e05fc207808b05ee00d400680910b8a17b486a804b0e520ba405389450705029e13a864717de312c4a487db22a21af41d6824d096e12ec1508267039e074c33b8d708123103c0bf88350aee322c2ba8013070e119c1718121014e11b4048408b8e0e1d6409380b5225a44cc04580ea824f19443ac9168821f074412c40e181c200440b5810f07d205fc0b49292821f0384000816b0022010c56587691596043c09d840f21aa0ba40ab90c081c30384008816b024e0fa40bf8169076106362cb81a882d318340d38835020e45ac31a819b0a9a05a419b417f8c1a069c41a851d0c6a428c77b412781c20044000812703520d0c0d4810f081e04ec86a82e902ae0a12093c0e10022049c1d88835035e0a2417183c103be0e7c0d54127906a0004207810f027617b486a872905d21ef44bc8bc902ae096c31691b10e661fcc1ea812682af20d40d7928507821084009815b094904ee2078835191615dc009838705c60484093c2db0839043e20788350d2a043c0258c8b1e6215dc1c3830b23f10386000801102d6010e0a38693106a0aec02180e1009a059404a910308121d22070c2bb087a1a4c2a78835096223cc23f833700260b8c0534095906a37ec0d783c102b5010e15d843d106a010c17588f5066e06b490080a680af08d4076401180220adc0e1805702d600040a381a7106a0a7c00288c905e6063c154860d012a0ec48b5810702fe18d42a682eb024e0cda04ac60d034e20d40c782a9012a147431a85ed21aa3a2417481b10691004602b8097000220d409d8aff154a051c56585910b2e2b6c53b80e10c1a041c07880110156162403684830672148c0ff825d151d04ee02b813b1522055c54a81470319055e54d81a7106a00043de89790c1a2f2459b851d0c6a485c2f68651124e148c53c413b80ae05ac000813b02ae280412c824b028f069c41a814682af069c41a8095012e157421e8a01040a183428e86350bda435439482e90362057c0ab8d63073e0a9c64b86510b123dd42418cdf03fd06c639486950a4619447fd41578352057c0eb82848277069c41a813b08d6051e2a78baa8277054c55781a7106a025c000843d0f7a18344bd863517de17142f690d50fb21ca4174839f0362325c0ab858880af015c15b800102d6070c14f800511920e94179818f0552051c0f685c902fe1a5409d417f9d120d220a3c835000205ac0e1814704360a7c0028999128a0e94179818f055205fc2e2804b0d2a0d240f182f7006a00343238f0504e633d464a87db08ea1fe44c783df10e6156c11641e38bda1ca486a88350ca21d642cf85472496004a0bfc29f074a0bcc0c785770aea3cc464580d108ce135418c8291118622f446082f7006a00344a9898f0c8e1c5421b4147853e0e94179818f05521a4c21e81ed0b9204ee0b882f7006a003409d86471929015e000805702fe078c0dc81470539075e17982ab021a249c4648c4b11a63a7c6d783191bae075c09b83c30b8d012e86a82e90bda1ca40b887a30f36259c7fd804b0c5a3bb4165804f08460a5412282da828f06a43de897b046216440a34231840a1ef44bc8b3713022da40a985ed21aa1ca4118839f04761a54493815e847720d40b8826f058908c62f687290f7a25e45e4897b11a6312c1798c751b5e03440e98579054619ac1ed87f306fa1ccc7b582d283c7015c2e28001046226e45528a9b152235543de823b0dc225e454e8b37106a1d647ab81e28463015c2e28231183a2ae2025d0d50096469c2ec87a312ce19b430f83390b1108c60bf80570b8a307411842a3906a17b486a8b870af21ca417487ad0f46259c30f89e8846320d42e28001155e11ac2f485ed21aa1ef4465872905d20e7c0d882310ca205f4291825b85b61092118c26f046106c641a81af1aee108453d83d5212633120bfc001087a015c2e2816b02fe2bfc0dc8aa515722e5456d83a513ae177c0e9864703622c1a0bfc00102d605fc14e8153087a09642a982f3040a1a4c0b89105054d05fe02b85c502fe2a6c0008a9113721a4c2e28171153a08ee3de8d55119626044bc83a916d22f24918883883631a4c624417f80021a4c0b887bd12f608c45f78da91161015e16c816b000220d402b8aa515222a4c3de89791792251c2ba8f311916119c26a8291242d015e41a82d902d6000402b8aff0372279455c8b95159600141d288c9128a165c2c88a7715b63cc464580e10aee1354009817f144a034414882a3151e06c45838b570c8e177413983d90475015e16c816b0002015c0a981a904b60d0e2c8825884b706a441a85751e62322c23384d505220a9c12d82858b2e0a0212dc20502fe358c0af405785b205ac02b8835000215dc2ba8f3119160344233801309aa096c14282f3074a31d2148c0130ca21c1c92c425b906a00440d780f102fe289431d91a704b61e0c36d829085b3000415dc54f106a408c31881ad02b61ca417182c8855b20d402191030a3506de32381b39aae)) (q (ReplayFast.packedGroup 6 0x3ac132913280af103c0d7836901e2015c17281f7050e0f541c3815b0fe634b44cd82071a5209040c4811b015616242dc848101cd0116004800105520b440c787390386011414f4047931e348c0de40458d560ada004c07513de0024022815f0002081414e804705020d643de8979179226045b482ab063a06e462287f3030a2cdc5e4835905e2084446f892102da212a03ac009008a000403a82b2808b0004004829d008e0a041ac8045021e02640c640858b2a096203ac0010012081414e804705020d643de898116d21ee4305856d19120bb2023c07513de0004004829d008e09543de8979166e26045b4815f040a0c740dc8c450bf20844129884a80eb00040048257053a011c12a87bd13022da40af82050566475c2b682a6808f011c4f780090372000403a804704ae081400d8bcd07aa02140d48343081e015a042c0010132029a03ac01b0089011e0048153035e00040048257040a006c02287bd12f22f2475f81b910422f741b48001013202fa011c6250b5604dc257400980360022007c283033a1dd2004c0230002003c4dc839115362a943de8f2100062f344bd898112f231145f788d91b1a2da45e4818500ea08f46648a491c4a129c24f864d11da291400482011a2e173c32488cb097e05642d740098f7a25e45e48a490856244445984a711da127c4c08b691c4a193411e8d8d12f623640018091033a173c3ba88cb008e056403385af001212fa03ac00f1536008c1c88aa500023c840458bcd188a06143de8979179226045b4807514f229245134075979a0f540018a9d188a17e406f8a95008a038c0ea400f8116008c00789ef00ea2bfc17887bd047a33241a5897b12f22fbc5e48b371d52337408c4075811627bc007837300461ef411e897b130225e45f78d8d180a2da459b8ea9168e01d404d8a8f18fe2794108820105e20cf447288f903020f940c380851c6e178434680e10379026e3de897b17de2d1c75489791792312c11e873919921fc42fe82f114922ecc41e40758f7a25ec5f78b471d5225e459b898116d2312c11e89ef008a1974000822300ea27941788e9f016229dc04d80a71305026e207809a81630bc4090409b81321574111865d021a06bc02b857f07aa279415e832305e2226c43d833d016208540f288a680eb088c3de897b17de2d1c11e87bd12f62fbc7548979179226046c68c4b02ad015e0d78369055d003e04580450046000406585bf00ae274457f82f101361ef4542897b130225e40ee820d17de312c6c68bc9166e08fc6b0800f07aa040432880df15a220140608f9b03d207342838fdf0dc24a0426584d30616440c1ca8075072d04060658aff15ee330413888c68137015c022812700ae022c022836902762b44053830080af16fc04580cb06e6011401187bd130225e45b48b3700ae026c5478c7f04220bc466280fd0302061c5b5409b8f7a25e45e4898116d2000c39c8bcd188a0f540b481010136024a0b4cbcd0e7231140c287bd12f62fbc7548979179226045b48d8d189620146a282f107c22ecc3988923012104060c290f912420f84398409b8b7e037c2b480f1013628940f8863d1c5d015e01187bd12f62fbc7548979166e26045b48c4b0b7e022c06580450cba088c02b89e505e208fc0b480e3012629dc56d8db1100a030415e8101195505a60658001147a479458386470239015e11187bd12f62fbc7548979179226046c68c4b00ae024c11a88051a8a055e1788bb30121015e00182231d520da4071813b13aa015c11f88050121049e53680930581040e8f28b55160d030675488051a8a0802045c0c10722022c55240c1804603043de897b12f22fbc625800517922cdc7548bb5155e29ec0818b47047a080484982df042233142b6884b15720604775820d094d040e3de897b000a2abc53d8979179226045b480cb15721ce45e68c45030a424c108820d09cd030601182230182040c84980010f7a08f41a5897b130225e45f78c4b000a36345b48bc91d522ed40488ab90ada089c73286e50e6a287a048c73919ba0242081ca01155d030611180230196030457f81bb155d030684980cb00021ef41a5897b130225e45f78c4b000a36345e48b371d522ed455c8cdd165a358439c873101820242049c5691e6e05da036c06d04ca1c4c1c4809281c70da40d782ff0e263ffc09783b701c5029e1b481af02ad008e0008a9f15f2049c12a87bd1512029c022898116d2008c53880650b2e2b1479b8f5b0ad217a42f690d50b02169c5fc8703161a13546d285c11601008e0008a9f024e029c01189ef1619008e086800115f22a7c09382550f7a25e459b8bc913022da4602897b11b2312c0538a89008a27646d28b01043a0bc410881dd198a08fc5248d61109624841bb849f094e1d944408857040208bc11480230922074c2428ce90d1a0c245d681030f4a1fbc158817a824f006c0008045024e06bc0b4816b013215fc586416b800201140938369035e2a7c0b480f1140201c403682e50f7a2acc881841b12f20f545e482cd1ffe0c520b4c001024e0da40d78bad02af1a6c1278276827716fc0d7856901e209f431985bb050e147c009412794e201942cb80991589048615e82670402226c08081e51d66131a080c2151c4a0d04080873c81c3123c3ba40b591f606f2053cab3052e2a22048c2010f86) (ReplayFast.packedGroup 6 0x23c8f6406d80020d7c3c5400f8002119479b8f5b001e015e06a885a808300048fd913303f60f1430a8a630b2e2a9c21e846501323b9c5af403b8076000200dc00106ba16fc00a9037116214b4097400780da006c5758af5155a27343de897b12f22f2459b800700430f6c17c8bc9166e010465a401b8036008457f8adb13ca2ae431f805705f21ef401586f512f62c34475855300f5008600d802100d700045688ce30b2a00545364041a06a306c0354021803618fc11287bd12f626044bc8c3f16d22f2459b8b15090e00840458203012201041ed833480831ef44bd8c3f162a218c1018041005601ee03d80870761024e190821520c1024665f82f906e1022e00d8074810f00042df8835035e0d7c07d863480f700042df802b106a153c0a3819f0c72011c20a80fa80eb0004554846b0b2a0054531406b935e1cc202bc63f0f7a25ec61f844f1aaa172402040478dc200ac3ac879e808b164418840418f7a25ec61f863f17de083c4bc8d550fae42141d48899089207042b281c48037011400d820502a606e40af82c319fd006e02287bd12f626044bc8c3f180a2da459b8b1500362bfc55c8af5151e32bc02b82f90c7e08447b28b57018e0d0468b88eb07b2146421880bb0eca127c17784c6803701143de897b187e2c544bc8b371792006c020808d03c2001c542806b09d60be459390611d0a17ec81a8017041203fc2538ea109dd0106000801b12f22f244c08b69180a25ec61f831f155e29ec55680410eda01f42438eeb04223d940bc814714c61d9414d8aa6803700044bc8bc912f630fc2b485bf0aee15d4222801b008e0dbc1ab8fc50b7a01ec01d866f239a07bc13186591e810106000898116d247ec18f8aaf14f620d46d28ab1046e1d64020819702850116022806d840a06e40ca863f02a60aac3de897b130225e45b48bc9166e48c401082f9196a41844d788eb042a0b72033c00103ea07ac86a823280930004175807d06ba04c40918c3b0a9a17a40c18327034e322c8d88eed016d01163de897b187e011457f8af500ae01245864057963e1bd42e289ea8093012400040458f7a25ec61f8b1512f22cdc5e48057008a0234033800783c2080c7758dbd05f20f6c83080071d3e04f2033c001179247ec0358af906ba20d45f085f917621ebc58e405780020c7c5578aad00931ef403e82eb12f62fbc02485750b8a43546aa8879078a1b840be825e809300043de897b187e0bac1ae863f088a421433286e10056074c45880b71f8a081c0e3828f082d011600d85690aea11142df87bd12f625e461f8bc9008a2bfc3c490850dea0dbc58682511f8901162b48575088a0114023c02b1b6e19848fe4045800215a42df836f06ae134c13c401b817a0c7a007c5db185500261878001803600240c78001001d00161da84188003000400482d1038600144f782b6800b0a7c00289450f72182c2b6858723160bda012c2610731007e2c287110549003e004805703da0aa400082d1031e0b1c0e18045001e0d24012821b00920a7c2e4855305521ce418982f10422083406e8be31a5a192432583e3008e17ec253801f0182035c4c7891d1a4615c4244868c808f0a7c2e482a90e720c4c3f883170022266c1d586fb1a460704907842a804b000400482d1031e003c1a4804500ae07b415482c70cba070c24280490aa60aa439c8313053e0bc4108820d01ba2f8c69686490c960f8c01285fb07ba129c47e80470181009614f85c90aa60aa439c83130fe20c5c008899b07561bec01282671c7609fa024c00100120b4439c829f0b7e009c17382f70c8e04744a291d6804f009c02480a90b81012601383b500d9003e022800900ae07b400082d1031e0b1c0e1829f001e06fc03a82e705ee0ec432380db04460aa439c8313053e01242df82f1023a037403389f5119225144b1899907562d8c3f887310a1a145c0ce87c30d1e22cc2e882150af6423a03ac1ed037e022c01383b10093154c06d822305521ce4189829f090a0bc406e80750bf617f40338377093e129c446885701820284024898f1312220c36580ff022d019e10b83e11a59009e2df812f06ae1302007c223008a002402b81ed05520004168818f0e720b1c0e1829f021a029c178821b001e16fc07182e705ee191c270811d119225144cc8e65135e0d12007c29f01ba0aa439c83130aa6172403a85fb0bfa003c4cd8999118234a4691887317de3a7c712880520e60e740138eaa801f1ce466e8087093e129c45c80c1131e264448e8d231b1a019c00780d7092615c203ac29f0b92154c06e82a90e720c4c3f883170022266c4cc83ab0df623044398267004e3aac034405780120004163818f05520b440e18313053e01141b9840f00ae0d24048809300ea0b9c17b82f10422026c06487ba80eb00041688739038601d486a82f104222194036409180020024168818f00ae0d241638045081e0aa439c81c3053e0bc40788211041a34b41ea83e300da0b9c17b80c909c234e43e5873080af01141b9800900020b1c15482d1031e1ce40e18313053e026410d82f100ae024c04882e705ee191c270809b1aea35648ea908f131e17f41f0855b1a46019c24f409b8c8e1ce42e285cf0b9a15dc06889f507560704454814d0b3621cc3e54091881e01d486a808b8e260c5203ac5771e623e04185853d0736)))) (q (q (ReplayFast.packedGroup 6 0x1160008041007a001c8c4801500922eb402285c90b2201a458f8abe808b00244e28a7f15b62b3c02281a08093000401e800700824624024805b8002010400a80de8093271456d8acf008a2b543de8b1f0dea25ec4c08979187e2fbc4698d8d17922cdc3eb800919ba017201ec001000e0ecc01e83eb10420a2a01ec001000e462411a803d01be0106020802300a2000400383b3035e20d403a83c1020e0a22020c001000e0d7c1d98a0e803700041d9830300b5001e00380411c3e0104003801b004601142c880688037000400d8015012d010600d80a1013a01241d8800100721a6c88d92530a92118c02084f100c21ffc70440498036032c003809d01aa028402485c90aa6030486580c512de1bd43ea898f0ada36dc2a2409d800200f404e80a10162006a04ec09d00350286000801b1042182c74791fb01422ec2062c037003500b653f835b14cd006e003801b005a387a034c35114f901161a88a7e80370004016801b002a014400380d71de601140348347018a033e0c880cd800206bc19d8d6d0ca20c941e78fff16a10116016801b000e011405dc0bb019101160008069005a006c00382d5002a01147794069805a001c0348e1e817702ec87d835b019d01a60168007068e01a40288001035e3572034c14b000100b600d800700d2038401681db019a0ec2060c0c1000d033600d800700d203840168347017e260c062c01b00d62eb40018458817f00040fc8825035e02fc03887110cfe13e427f845d060e18cc196815b04d2036205fc00103f2446c69f8cb9215a409c7ff80730a2a14ec9388db907e9023600081f90b7e01bc88d92191a7e42b450a80bf011900b600081f9068e005434d80391fae03546cd8049048e446c329865122aa118c2a480c5019a010437084f700c200b400885f90825038600080690036001c06d82d5007a037e2c8809986222b2a034c01b000e0d1c06f80db0132013c00081f9190203d4899807105ca0f140a88f6304f201a40e48f311bee0b843178a3081bf0d8c00040dd8b2a0b5206dc3530635035e1a8815e8177057c1ad82808037006c00380bb01ab0d4c14040bb8036008c05d81a881a70d4c53640d18002446c098825f24120b2c506401b800220d400383470036387c7798015035e0144095810705120b8c2128423073e446c1ea84fb1d050326547835b14ed006e0008007068e047c00d80c71fae0074024913d016f172417588350a9e23d40a388b1008e1ccc00891d50bf20f540b7903680930d4c533401d8002031c175883523f6019c02480b7241237dc62a801d034e147413c40c7800206bc52a8a0f018e06641fa911b0a9a4254741401b800e0d1c2df80c7017a0ec441a801a818f00040ba8a0e81830d4c53140bf89a63dd406940bb800216442cb825900fa0a02058c5e5076102ae5d686e508b102a60008ee71c01003e2e7800e814f084c0a09237028902860388f62813700042de85bb01f2050426584b8800f022c0034097800203cc1af81af1d1e04b42b380508117208411c4089a32a1ef203dcc0b000101a60008d8103f20d740ff808080470054000400f87521f6a003c00f040a06e40118001001e06e40a98205000e047c0af808904b2358c1538591012206a2011c25705862f32007c007001e2bfc4f28ab900f6022c58687bd12f608f45f788d91fa6025c357809b15b617242a984dd0f0a241413382f91d3e2c6c034864b026e008c74d8ed88137025c02f8021800247ec473802100ae064204bcaff161a1ef44bd894917de47945838a3d0faa1f5c8a88b550c8e0de42d08b1a811700040078ab9000e047c0448a8f15b6157c0008015012205ca044c06d000d01ee03d800f15722bfc58687bd12f62fbc003808915b61e144f28fd3100a080417c898116d236344a4808b1596025c547920f0be5025e2df8b0d13ca2bfc11180970b0a0d5c8f28b07147a1dc473287c2812f0004586911b243234fc813808d096a134c081408d8b7e064c21d85a9210e0c32045c001002a4a42044c001057e15a482e817680f7003c003806d05262b6a03ad2290001008623380710ca21c4403f802080df161403786510116132c03a8fff250101d604b854b01121102020c00103f217d2010c00122760bd433f40178002119c22f867700f5003e02087bd12f625e45f78bc9166e003c01081e1011a2cb42fd82f907b62c9c81a8e8500ea0b34206842b093e044c07f86af0aa613741c58016811b0004010800f0f7a25e459b897b17de0104003811f011a013404d907301421b841d888350d26153c16481cb09620b8c40940a181220ec204dcad1197e25c2049c00101221c1c41a911b00e607ec1748ee724e23d0c8f884690872056c82991ed0f5e37642c78c970eb10246349814702e102363de897917920784086807480431ef44bc80210081022e03886511ffe132c867407592f22cdc5e481fd12f5003e00087bd0082001c00791fb226601c40fd83c500da015c03a8af913a2023203ac7bd12f22f2459b897b0126022c2cb807480af00042328f3700ae3d6a045c00106ba42b45f0406d800247ec8998071078a07ec41a872905d207fc1509027038e47b40a7897510b6056c5c38573191628343c9400f800e01b4007817680bf00041ae81f9190203d47ff805e80eb249c53e404180ea0104003407ba04e) (q (ReplayFast.packedGroup 6 0xccc0278d6512722e5c5be8cf10d7a081c25a80e3025e008a00bc049106a22c481b80ef025d005600180bd05520adc03b80150692000c0c7821102920f6c0f6801705ee00d40068da516da25141a3834f187e06fc08581650435005e001814907b618fc04381bf126a23345b48d170e660ec441a854f033e412c09740158006001c00482a9002a003401a82f7009201dc05e81ed031e052431f80c70b7e005c10d8333009e42740908f4f1aca11dc23a855712722e5c5be8cf11c4a1af410384c701c6242409784bd0d9a2dca00bc5bf106a23d481b858501a1005605e8835009203ec06385bf0b7a0d5c04d8f27239a035c072858a8013000c1894007853e000e00389ef002a002414080850012000c00380b102be081400c831d002e466c1534017800e02c410e80a9004a03a400b810c803301b400140098012000c00a80070162387a004c02100121ef40018007016200640168595005500b6001800700421ef40588019004a01c402b859700890086004802d000e000c0588021013100b601d80090f7a25e45e4897b11b22fbc48d8003000e0dcc0588047005a17242a9802f20e60db401f88051992032c0ae81590b2201ac2b88ed9179a33741f1803c805b1ef44bc8bc915aa2b444e2840d19922f3466e83e3005a127a023c003000e02c40048020807f0054032403b800e009c001402d94fe005453387bd12f22cdc4c08b6921f23024712868d0c92131c07f86848057045456a4025820244ca004c7bd0006001c05880250012165400c40098012000a012c0030f7a001c0588009005a00642cb843d008900664c08b69002a29dc536816714dd002600a800700da0ec402180828007000c00a8281010a001c4f78003032a081431f8009000e0c740338c0902bd002601b800700c202f400182050012065400a828100d206e4060804d058a251461f85970352040403f801905d2111422b82d7210a074c370809d05420984047400980c6025c0034003800e27bc01f800706e600ec0158db7004a000c02380891aaa1ef40b0897b187e2fbc58a820f17e20022023c01501750096052809f007600ac01f802d19a6011a00cc10100fe05fc0308c8f0af211f423f808f070e006401240a5807636dc015803f002a02ac57a80c9014902ae04f803b1b6e00ac01f80151c3e02945768e790171027e01d802b007e02f404f402d802a00b456d80ed15a1027e00a83b104a2171470f8d5481330054949403b802a00ec18d80dd0076001c0308015063601a42cb8099020201fc0028265070e0e6c7938702807700fc01d8047802a489201dc00700c200fc01d821f106a027c082801500d225ec5f787d50156051c2a787590026011c31c81290e06105406140ab807600541d8409f800e006c00a85c50b92299c41a819f1d75025e09c80968077001c01f80151c3e00ec2e28d550dc2025e0bf8155106a0a6201dc0070aea15dc0558237007637e4136809f0eb100ee093803b00e6099415a403f818200fc003801500d20184024810301f2025a01fc007018208d40248015007e0ec42ca8a77016e0c6a01fc007018208d406d80f5002a03846db802b0182005486580d301e21f544c78d991a461984222803f076103c6003804900c2005403485c5106a037c2df8023067e185c0d685bd002603e426180f081eb36dc015800706e61ef46aa897b0ba6174461f8bef12922c543eb8009041e09ec5758af515da39e48a840db800e030411a8049002a03d408785c91aaa036c7eb80b70761043e0038105002a006c0da80db211504161f3826b023503d600380c1046a0054370859501ea43ec53b40f591620ec2070c5950635000e5778aeb15ea000c57640a59aaa1ef42e2897b014a15d2031c00700d203d438580628183001c033c0690092043c0608066810317f41f187f480c7001c070801500d2018402482eb023e03d40828063010240c422d84c90886088427a847d070e013c0918a21049104565688adb00062b4a000c115000103ee07d800080ab0154000406380c60002040c0810001049e51180008247048c000412599320002090c18b00010416082800080fb01f4000411f916e000208ec1f30001046e49f8000807300e40004119877a000208bc11f0001044e15c8000821f0494000409f813e0002086c33b0001040e5f38000811f023c0004101a3f6000207acf63000103ce929800081e312e400040c381860002077c52d000103ae1c9800081d3411400040e78cde0002004c0090ef50396352800081c7054400040e1880e000206fc25f0001036690c800081af446c00040d5a2f60002067cd9b0001032e00486ba818b1e7400040c19c420002058cb79000102ae07a800081470ca400040a18012079a04ec32f0001025e195800080d30c0c00040618766000202ec1fb0001016e0fc800080930d74000404186be000201ec0a3094d008e2df85ba802b00040038023002a06a48c48342802b000400383b3060600f48ef8041002a01248c4805b01560e042e4859100d2355202dc00107660c0c8ef805106be033a024c00106be001c18183b3007a0cac0f980e5077a06bc2c2827d04860e1c0748012808b26045b48acb14fa2b046d28ac2807b00040039189008200f4024804500b60962024c00106be0ecc0658be707d624fc52c828d0662106c07781a30cf9) (ReplayFast.packedGroup 5 0x491a006c00100060b42005c05903d9000601b80030012001c1548017000200d4006818f05ee191c0058117069200640f685c90aa6003c1b9865d0086086c1088be31b4a0bec17e89451296246c5f78949109e1f6c35f86bd04f612dc25d8305006612bc2b888ad112a125c5bd80a104550006007806100d2002c41a80010eb2069c3c388670c71000641a81050e0e194403080690daa45a402a869d070e100c1fe8547098a0002007c003000e002400b801903da154c15b82a9031e006c17b8035001a191c03b83f7034a21cc4c485fd12a2003c056401b8006002c08b8349002e00640f682b70552063c048821b00a2000c108837f000e20d402081af00ea03f408390a5051223241718bef24aa109200cc06d0015005e00380030016045c1a482a9031e005c00d82f7006a00342df81b6802f000c005811706920aa40c782b7002e1ab417b401780060adc005811706920aa40c7807704220f6c00b8d2d069e021c0df401780161c1c32880bd0e661b5426884cb0b7e021c04985a9014e16f2009c007001217442e982008017000c005801d03da063c0a4801700320d2415480130436008417b80350432042a010c3b100c2087c0828835008245ac2a383b88027000c003800903da154c0c78149069201841b9863f0a9e051c04a804d00420bdc01a800d1b4a2f8c4a282fb187e25247b28d650d7e111422484ab006611fc45680f7002500860a3854f00c220d4082821f033e004c31c805308fe06b403984ff191d0076001801700320aa4001800700fa063c0a4834900c201a441a863f012e05fc17b8035001a36944a28c3f129241e46b286bf03a6111412680a30aea43547688029070e0ffc48a401980c201a441a80df0a36048c0d6838700ce0ec43048049106a22c43819037095a031200bc00300320d24005801703da154c15b818f029218fc154807707b608444758ce111920d1c1a790a5037e03f40b2805100e90066001800b002e063c001804903da20d415480c7003217e41d888f5116240dc28180d08033000c00380090aa6052431f807710e624942e482b7034a25b4399874d0e9e04cc09a88f5094e086c0598b5a802f000c03e81bf056e20d40c781490c7e0aa403b810107b6005c1a48211126a23346028b691b4a345c17b8733046e082c10d814305360b3c3cd40178092007200ad0650fe1002e00180070012063c0a4863f055202f40f6801500360bdc01a800d002e0d246d2894516d230fc4a48031133a41e46b286bd0d7e0764224824d0016046c48683d509be1fe200bc0030036003401a82f700c201a441a80490a36185c3088003000e063c0a4863f002e))) (q (q (ReplayFast.packedGroup 4 0x23ac32484c7009202342df80cf01f2058c05740058002000c0068007031e0aa439c82c7002e001417b8647001600461a48da506f60052005c0010006001c17380b1027e01dc0054005801a00040018007031e0b1c328801b0692084400b801903da172424282a90e720014839801123aa263c2fd85fd07c2348c05a849e800b001c00680030002063c163865100360d2400b801903da17242a9848505521ce437086fd0df60074082815b003e06fc026834f0042266c3f9800507aa118c2a480551ec212aa010c003069208446948d231a2e1a342398d470d090016006800900d21ce466e8eeb0fe602041ea84a7000a35a4100401f80c21944020811d0232044c264804a803b000c006800700121bec37e82110e720adc03b8ebf19762f8c4cd89990752192469188d904021a3447c8d528037000c02480ea8033119405440178002000c0c782c700060afc2df80e7002e006417b801b00b6049434d8049018a03cc084401b801a000c003864705521ce40d983488033001c0068003002e16fc1548739004e007c15b807701ae3afc1ed8039133626748ea83491a5236342e2876f126a14d48af81be802f00340008007000616fc07382a90e721b841738651004e007c03d80d7069208440078347069e028c0df805d01a9003e00182b700ee) (ReplayFast.packedGroup 3 0x2e00080030162012402f81ed017e0dfa004c0030002001c0068009031e001410d82a90e72002c17382f70c8e003c1a480151b4a25145b48d2317de26744b282cd19ba3e94373876f1aea379431080131131003e0008003001a001c004818f000a086c00582f705520b9c27086470e720b1c05882b71cf63afc1ed8539133201e40888bef097a37947e988588017000c000800b06920b1c002819100a2009c0008003001a063c10882a90e720b1c0078347069e03340df400b800e0024006800300020b1c05882a9000a017c0f68077031e0adc75f89990e72266c6918e2517de13742bd806f01b23f4c402878504ce)) (q (ReplayFast.packedGroup 1 0xbdc323800b01620042005c003001a001c3238739056e01dc1ed8e5323aa168408840058002000c16380050436002c0c8810d00a200941d880410199) (ReplayFast.packedGroup 0 0x22c0008003001a001c0c782a9058e1ce4004800505ce)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2461717 : (runProg 6 (evenMask 217) (s2461717,get4 s2461717 0) p2461717).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1324 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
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
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1808 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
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
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2461717 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3254,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z895,Z3956,Z895,Z895⟩,(R u96 Z1620 96),(R u112 (R u107 Z2409 107) 112)⟩,⟨⟨(R u7 Z295 7),Z3427,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u6 Z1071 6),Z4039,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u107 Z1783 107),(R Z2593 u122 122)⟩,⟨⟨(R u27 Z480 27),Z3654,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨(R u57 Z1235 57),Z4158,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u70 Z1950 70),Z2771⟩,⟨⟨(R u7 Z703 7),Z3862,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1453 u61 61),(R u107 Z2214 107),Z2890⟩⟩,⟨⟨⟨Z35,(R u112 (R u96 Z3300 96) 112),Z35,Z35⟩,⟨(R (R Z950 u91 91) u115 115),Z3976,(R (R Z950 u91 91) u115 115),(R (R Z950 u91 91) u115 115)⟩,(R u96 Z1637 96),(R u112 Z2464 112)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3509,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1105,Z4060,Z1105,Z1105⟩,Z1832,Z2692⟩,⟨⟨Z565,Z3733,Z565,Z565⟩,Z1301,(R u71 Z1991 71),Z2794⟩,⟨⟨(R u112 Z769 112),Z3886,(R u112 Z769 112),(R u112 Z769 112)⟩,Z1486,Z2281,Z2910⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3323,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z998,Z3998,Z998,Z998⟩,(R u65 Z1682 65),(R u57 Z2493 57)⟩,⟨⟨Z391,Z3566,Z391,Z391⟩,⟨(R u71 Z1148 71),(R Z4107 u115 115),(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1876 u5 5),(R Z2724 u61 61)⟩,⟨⟨Z610,Z3783,Z610,Z610⟩,(R (R u27 Z1346 27) u59 59),(R u112 Z2039 112),Z2815⟩,⟨⟨(R u65 Z821 65),Z3915,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1516,(R (R Z2327 u105 105) u125 125),Z3087⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3378,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1035,Z4016,Z1035,Z1035⟩,Z1730,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z443,Z3603,Z443,Z443⟩,⟨Z1196,Z4135,Z1196,Z1196⟩,(R u6 Z1914 6),Z2753⟩,⟨⟨(R u6 Z653 6),Z3826,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u96 Z1414 96),(R u44 Z2119 44),Z2847⟩,⟨⟨Z860,Z3935,Z860,Z860⟩,(R u27 Z1552 27),Z2361,(R (R Z3205 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3259 u125 125),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u27 Z900 27),Z3962,(R u27 Z900 27),(R u27 Z900 27)⟩,(R u96 Z1624 96),(R u112 (R u107 Z2413 107) 112)⟩,⟨⟨(R u71 Z301 71),Z3445,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1077 6),Z4044,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u44 Z1801 44),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u107 Z513 107),Z3665,(R u107 Z513 107),(R u107 Z513 107)⟩,⟨(R u121 Z1260 121),Z4162,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u7 Z1962 7),Z2781⟩,⟨⟨(R u71 Z717 71),Z3873,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1460,(R (R u107 (R Z2218 u105 105) 107) u108 108),Z2896⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u112 Z3304 112),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z973 u52 52),Z3980,(R Z973 u52 52),(R Z973 u52 52)⟩,(R u1 Z1644 1),(R u112 Z2471 112)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3517,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u7 Z1118 7),Z4079,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1846 u108 108),(R Z2696 u115 115)⟩,⟨⟨(R Z577 u108 108),Z3743,(R Z577 u108 108),(R Z577 u108 108)⟩,(R Z1317 u122 122),(R u71 Z1999 71),Z2801⟩,⟨⟨(R u96 Z777 96),Z3899,(R u96 Z777 96),(R u96 Z777 96)⟩,Z1491,(R Z2297 u61 61),(R u57 Z2928 57)⟩⟩,⟨⟨⟨Z164,Z3331,Z164,Z164⟩,⟨Z1002,(R Z4004 u115 115),Z1002,Z1002⟩,Z1701,(R u57 Z2502 57)⟩,⟨⟨(R u65 Z405 65),Z3574,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1155 71),Z4111,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1884,Z2730⟩,⟨⟨Z618,Z3789,Z618,Z618⟩,(R u27 Z1377 27),(R u112 Z2048 112),Z2820⟩,⟨⟨(R u65 Z832 65),Z3921,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u96 Z1520 96),Z2335,(R (R Z3101 u108 108) u122 122)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3385,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1043,Z4023,Z1043,Z1043⟩,Z1741,Z2568⟩,⟨⟨Z453,Z3613,Z453,Z453⟩,⟨(R u96 Z1204 96),Z4139,(R u96 Z1204 96),(R u96 Z1204 96)⟩,(R u6 Z1921 6),Z2757⟩,⟨⟨(R u70 Z668 70),Z3830,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u96 Z1418 96),Z2126,(R Z2857 u115 115)⟩,⟨⟨Z872,Z3939,Z872,Z872⟩,(R u96 Z1563 96),(R u112 Z2366 112),(R (R Z3209 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3292,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u27 Z907 27),(R Z3968 u115 115),(R u27 Z907 27),(R u27 Z907 27)⟩,(R u96 Z1628 96),(R u107 Z2419 107)⟩,⟨⟨(R u71 Z309 71),Z3479,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1091 70),Z4049,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u44 Z1808 44),Z2684⟩,⟨⟨(R u44 Z531 44),Z3689,(R u44 Z531 44),(R u44 Z531 44)⟩,⟨Z1274,Z4166,Z1274,Z1274⟩,(R u7 Z1971 7),Z2785⟩,⟨⟨(R u71 Z726 71),Z3877,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1468,(R u44 Z2237 44),Z2901⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u96 Z3308 96),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z977 u52 52),Z3984,(R Z977 u52 52),(R Z977 u52 52)⟩,(R u1 Z1655 1),(R u112 (R Z2482 u108 108) 112)⟩,⟨⟨(R u1 Z370 1),Z3534,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1126 7),Z4085,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1850 u108 108),Z2703⟩,⟨⟨Z583,Z3754,Z583,Z583⟩,(R Z1321 u122 122),(R u71 Z2004 71),Z2805⟩,⟨⟨Z792,Z3903,Z792,Z792⟩,(R Z1505 u32 32),(R Z2302 u61 61),(R u121 Z2943 121)⟩⟩,⟨⟨⟨Z190,Z3341,Z190,Z190⟩,⟨Z1019,Z4008,Z1019,Z1019⟩,Z1715,(R u121 Z2519 121)⟩,⟨⟨Z421,Z3589,Z421,Z421⟩,⟨Z1170,(R Z4117 u115 115),Z1170,Z1170⟩,Z1892,Z2742⟩,⟨⟨(R Z627 u69 69),Z3805,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u27 Z1384 27),Z2060,Z2829⟩,⟨⟨Z840,(R Z3927 u115 115),Z840,Z840⟩,Z1526,Z2346,Z3158⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3403,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1053 u69 69),Z4028,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1745,Z2577⟩,⟨⟨Z460,Z3633,Z460,Z460⟩,⟨(R u57 (R u27 Z1220 27) 57),Z4150,(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,(R u70 Z1935 70),Z2761⟩,⟨⟨(R u70 Z676 70),Z3839,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1425 u91 91),(R Z2142 u58 58),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z878,Z3944,Z878,Z878⟩,Z1575,(R u112 Z2371 112),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u112 Z3296 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z921,Z3972,Z921,Z921⟩,(R u96 Z1633 96),Z2424⟩,⟨⟨(R u71 Z313 71),Z3491,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1099 70),Z4056,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1822 u52 52),Z2688⟩,⟨⟨Z554,Z3707,Z554,Z554⟩,(R Z1292 u58 58),(R u7 Z1977 7),Z2790⟩,⟨⟨(R u71 Z732 71),Z3882,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1478 u125 125),Z2276,Z2906⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3318,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z990,Z3992,Z990,Z990⟩,(R u65 Z1670 65),(R u112 (R Z2486 u108 108) 112)⟩,⟨⟨(R u1 Z379 1),Z3550,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u71 Z1139 71),Z4089,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1866,Z2713⟩,⟨⟨(R Z601 u5 5),Z3775,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u27 Z1334 27),Z2023,Z2811⟩,⟨⟨(R u1 Z802 1),Z3907,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u96 Z1511 96),Z2317,(R u121 (R u107 Z3037 107) 121)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3372,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z1028 u5 5),Z4012,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1722,(R u121 Z2532 121)⟩,⟨⟨Z433,Z3596,Z433,Z433⟩,⟨(R Z1189 u32 32),Z4121,(R Z1189 u32 32),(R Z1189 u32 32)⟩,(R Z1902 u69 69),Z2749⟩,⟨⟨(R u6 Z641 6),Z3817,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1391,(R u57 Z2081 57),Z2836⟩,⟨⟨Z849,Z3931,Z849,Z849⟩,(R u27 Z1546 27),(R u112 Z2357 112),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3415,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u6 Z1063 6),Z4032,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1768 u43 43),(R Z2588 u122 122)⟩,⟨⟨Z469,Z3644,Z469,Z469⟩,⟨(R u57 (R u27 Z1229 27) 57),(R Z4154 u115 115),(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,(R u70 Z1944 70),Z2766⟩,⟨⟨Z686,Z3858,Z686,Z686⟩,Z1433,(R (R (R Z2167 u105 105) u108 108) u122 122),Z2886⟩,⟨⟨Z886,Z3948,Z886,Z886⟩,(R u96 Z1616 96),Z2382,(R (R Z3237 u59 59) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3255,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z896,Z3957,Z896,Z896⟩,(R u96 Z1621 96),(R u112 Z2410 112)⟩,⟨⟨(R u7 Z296 7),Z3434,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u6 Z1073 6),Z4041,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R Z1795 u115 115),Z2607⟩,⟨⟨(R Z496 u43 43),Z3656,(R Z496 u43 43),(R Z496 u43 43)⟩,⟨(R u121 Z1249 121),Z4159,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u70 Z1951 70),Z2776⟩,⟨⟨(R u7 Z704 7),Z3864,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1454 u61 61),(R u107 Z2215 107),Z2891⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3301,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z951,Z3977,Z951,Z951⟩,(R u96 Z1638 96),(R u112 Z2465 112)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3510,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1110,Z4061,Z1110,Z1110⟩,Z1837,Z2693⟩,⟨⟨Z574,Z3735,Z574,Z574⟩,Z1303,(R u71 Z1993 71),Z2796⟩,⟨⟨(R u96 Z771 96),Z3896,(R u96 Z771 96),(R u96 Z771 96)⟩,Z1487,Z2283,Z2911⟩⟩,⟨⟨⟨Z161,Z3325,Z161,Z161⟩,⟨Z999,Z4001,Z999,Z999⟩,(R Z1687 u105 105),(R u57 Z2496 57)⟩,⟨⟨(R u65 Z396 65),Z3568,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1150 71),Z4108,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1880,(R Z2726 u61 61)⟩,⟨⟨Z612,Z3784,Z612,Z612⟩,(R (R u27 Z1347 27) u59 59),(R u112 Z2042 112),Z2817⟩,⟨⟨(R u65 Z824 65),Z3916,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1517,(R (R Z2328 u105 105) u125 125),Z3096⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3380,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1037,Z4018,Z1037,Z1037⟩,Z1731,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z448,Z3606,Z448,Z448⟩,⟨(R u96 Z1198 96),Z4136,(R u96 Z1198 96),(R u96 Z1198 96)⟩,(R u6 Z1915 6),Z2754⟩,⟨⟨(R u70 Z661 70),Z3827,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1415,(R u44 Z2121 44),(R Z2853 u115 115)⟩,⟨⟨Z863,Z3936,Z863,Z863⟩,(R u27 Z1553 27),Z2362,(R (R Z3206 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3260 u125 125),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z902,Z3965,Z902,Z902⟩,(R u96 Z1625 96),(R u112 (R u107 Z2414 107) 112)⟩,⟨⟨(R u71 Z302 71),Z3446,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1079,Z4045,Z1079,Z1079⟩,Z1803,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R Z521 u91 91),Z3668,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨(R u121 Z1261 121),Z4163,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u7 Z1965 7),Z2782⟩,⟨⟨(R u71 Z720 71),Z3874,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1462,(R (R u107 (R Z2219 u105 105) 107) u108 108),Z2897⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u96 Z3305 96),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z974 u52 52),Z3981,(R Z974 u52 52),(R Z974 u52 52)⟩,(R u1 Z1647 1),(R u112 Z2475 112)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3519,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z1120 7),Z4081,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1847 u108 108),(R Z2697 u115 115)⟩,⟨⟨(R Z578 u108 108),Z3746,(R Z578 u108 108),(R Z578 u108 108)⟩,(R Z1318 u122 122),(R u71 Z2000 71),Z2802⟩,⟨⟨(R u112 Z778 112),Z3900,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1499,(R Z2299 u61 61),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨Z187,Z3333,Z187,Z187⟩,⟨Z1003,Z4005,Z1003,Z1003⟩,Z1705,(R u57 Z2503 57)⟩,⟨⟨(R u65 Z408 65),Z3575,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u71 Z1156 71),Z4112,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1886,Z2736⟩,⟨⟨Z619,Z3792,Z619,Z619⟩,(R u27 Z1378 27),Z2049,Z2821⟩,⟨⟨(R u65 Z834 65),Z3922,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u96 Z1522 96),Z2336,(R (R Z3102 u108 108) u122 122)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3386,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1045,Z4025,Z1045,Z1045⟩,Z1742,Z2570⟩,⟨⟨Z454,Z3620,Z454,Z454⟩,⟨(R u96 Z1207 96),(R Z4147 u115 115),(R u96 Z1207 96),(R u96 Z1207 96)⟩,(R u6 Z1923 6),Z2758⟩,⟨⟨(R u70 Z670 70),Z3833,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u96 Z1419 96),(R u44 Z2128 44),(R Z2858 u115 115)⟩,⟨⟨Z873,Z3940,Z873,Z873⟩,(R u96 Z1564 96),(R u112 Z2367 112),(R Z3210 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u112 Z3293 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z911,Z3969,Z911,Z911⟩,(R u96 Z1629 96),(R u107 Z2420 107)⟩,⟨⟨(R u71 Z310 71),Z3483,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1093 70),Z4051,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u44 Z1810 44),Z2685⟩,⟨⟨(R u44 Z537 44),Z3690,(R u44 Z537 44),(R u44 Z537 44)⟩,⟨Z1275,Z4167,Z1275,Z1275⟩,(R u7 Z1973 7),Z2786⟩,⟨⟨(R u71 Z727 71),Z3879,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1471,(R u44 Z2238 44),Z2902⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u112 (R u96 Z3309 96) 112),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z981,Z3987,Z981,Z981⟩,(R u1 Z1658 1),(R u112 (R Z2483 u108 108) 112)⟩,⟨⟨(R u1 Z373 1),Z3545,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1127 7),Z4086,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1851 u108 108),Z2704⟩,⟨⟨Z590,Z3756,Z590,Z590⟩,(R u27 Z1324 27),Z2005,Z2806⟩,⟨⟨(R u1 Z795 1),Z3904,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u96 Z1508 96),Z2304,(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3351,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1022,Z4009,Z1022,Z1022⟩,Z1716,(R u121 Z2522 121)⟩,⟨⟨Z424,Z3591,Z424,Z424⟩,⟨Z1176,Z4118,Z1176,Z1176⟩,Z1895,Z2745⟩,⟨⟨(R Z628 u69 69),Z3806,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u27 Z1385 27),(R u57 Z2070 57),Z2832⟩,⟨⟨Z845,(R Z3928 u115 115),Z845,Z845⟩,Z1532,Z2348,Z3178⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3410,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1056 u69 69),Z4029,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1746,Z2579⟩,⟨⟨Z463,Z3635,Z463,Z463⟩,⟨(R u57 Z1223 57),Z4151,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u70 Z1938 70),Z2762⟩,⟨⟨(R u70 Z677 70),Z3840,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1428,Z2161,(R Z2883 u64 64)⟩,⟨⟨Z880,Z3945,Z880,Z880⟩,Z1576,Z2372,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u96 Z3297 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z925,Z3973,Z925,Z925⟩,(R u96 Z1634 96),(R u107 Z2425 107)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3495,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1100 70),(R Z4057 u115 115),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1826,Z2689⟩,⟨⟨Z555,Z3708,Z555,Z555⟩,(R Z1293 u58 58),(R u7 Z1978 7),Z2791⟩,⟨⟨Z735,Z3883,Z735,Z735⟩,(R Z1479 u125 125),Z2277,Z2907⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3319,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z992,Z3993,Z992,Z992⟩,(R u65 Z1673 65),(R u112 (R Z2487 u108 108) 112)⟩,⟨⟨(R u1 Z383 1),Z3551,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u71 Z1142 71),Z4102,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1869,Z2719⟩,⟨⟨(R Z602 u5 5),Z3776,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u27 Z1339 27),(R Z2033 u48 48),Z2812⟩,⟨⟨(R u1 Z804 1),Z3908,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1512,(R (R Z2323 u105 105) u125 125),Z3052⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3373,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1031,Z4013,Z1031,Z1031⟩,Z1724,(R Z2537 u115 115)⟩,⟨⟨Z437,Z3598,Z437,Z437⟩,⟨Z1190,Z4122,Z1190,Z1190⟩,Z1905,(R Z2750 u125 125)⟩,⟨⟨(R u6 Z642 6),Z3823,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1395,(R u57 Z2083 57),Z2840⟩,⟨⟨Z854,Z3932,Z854,Z854⟩,(R u27 Z1547 27),(R u112 Z2358 112),(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3417,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R u6 Z1065 6),Z4034,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1773,(R Z2589 u122 122)⟩,⟨⟨Z472,Z3645,Z472,Z472⟩,⟨(R u57 (R u27 Z1231 27) 57),(R Z4155 u115 115),(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,(R u70 Z1946 70),Z2767⟩,⟨⟨(R u7 Z697 7),Z3859,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1439,(R (R Z2168 u105 105) u122 122),Z2887⟩,⟨⟨Z889,Z3951,Z889,Z889⟩,(R u96 Z1617 96),Z2396,Z3242⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3257,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z897,Z3958,Z897,Z897⟩,(R u96 Z1622 96),(R u112 Z2411 112)⟩,⟨⟨(R u7 Z297 7),Z3441,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u6 Z1074 6),(R Z4042 u115 115),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1799,Z2610⟩,⟨⟨(R u107 Z504 107),Z3661,(R u107 Z504 107),(R u107 Z504 107)⟩,⟨(R u121 Z1251 121),Z4160,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1952,Z2777⟩,⟨⟨(R u7 Z706 7),Z3866,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1457,(R u107 Z2216 107),Z2892⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u112 Z3302 112),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z952,Z3978,Z952,Z952⟩,(R u96 Z1639 96),(R u112 Z2469 112)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3512,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u7 Z1113 7),Z4062,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1841,(R Z2694 u115 115)⟩,⟨⟨(R Z575 u108 108),Z3737,(R Z575 u108 108),(R Z575 u108 108)⟩,Z1307,(R u71 Z1994 71),Z2797⟩,⟨⟨(R u112 Z772 112),Z3897,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1488,Z2287,(R u57 Z2926 57)⟩⟩,⟨⟨⟨Z162,Z3327,Z162,Z162⟩,⟨Z1000,Z4002,Z1000,Z1000⟩,Z1693,(R u57 Z2497 57)⟩,⟨⟨(R u65 Z399 65),Z3570,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1152 71),Z4109,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1881,Z2727⟩,⟨⟨Z613,Z3786,Z613,Z613⟩,(R (R u27 Z1348 27) u59 59),Z2043,Z2818⟩,⟨⟨(R u65 Z828 65),Z3917,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u96 Z1518 96),Z2329,(R (R Z3099 u108 108) u122 122)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3382,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1039,Z4020,Z1039,Z1039⟩,Z1733,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z450,Z3608,Z450,Z450⟩,⟨(R u96 Z1200 96),Z4137,(R u96 Z1200 96),(R u96 Z1200 96)⟩,(R u6 Z1918 6),Z2755⟩,⟨⟨(R u70 Z664 70),Z3828,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1416,Z2122,(R Z2854 u115 115)⟩,⟨⟨Z868,Z3937,Z868,Z868⟩,(R Z1558 u32 32),Z2363,(R (R Z3207 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3261 u125 125),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u27 Z903 27),Z3966,(R u27 Z903 27),(R u27 Z903 27)⟩,(R u96 Z1626 96),(R u112 (R u107 Z2415 107) 112)⟩,⟨⟨(R u71 Z303 71),Z3472,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1086 70),Z4046,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u44 Z1804 44),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z527,Z3670,Z527,Z527⟩,⟨(R Z1263 u91 91),Z4164,(R Z1263 u91 91),(R Z1263 u91 91)⟩,(R u7 Z1967 7),Z2783⟩,⟨⟨(R u71 Z721 71),Z3875,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1465,(R (R u107 (R Z2220 u105 105) 107) u108 108),Z2898⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u112 (R u96 Z3306 96) 112),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z975 u52 52),Z3982,(R Z975 u52 52),(R Z975 u52 52)⟩,(R u1 Z1649 1),(R u112 Z2476 112)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3521,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u7 Z1122 7),Z4083,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1848,(R Z2698 u115 115)⟩,⟨⟨(R Z579 u108 108),Z3750,(R Z579 u108 108),(R Z579 u108 108)⟩,(R Z1319 u122 122),(R u71 Z2002 71),Z2803⟩,⟨⟨(R u112 (R u96 Z781 96) 112),Z3901,(R u112 (R u96 Z781 96) 112),(R u112 (R u96 Z781 96) 112)⟩,Z1500,(R Z2300 u61 61),(R u121 Z2936 121)⟩⟩,⟨⟨⟨Z188,Z3335,Z188,Z188⟩,⟨Z1004,Z4006,Z1004,Z1004⟩,Z1707,(R u57 Z2505 57)⟩,⟨⟨(R u65 Z411 65),Z3577,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1158,Z4114,Z1158,Z1158⟩,Z1889,Z2738⟩,⟨⟨Z622,Z3801,Z622,Z622⟩,(R u27 Z1379 27),(R u112 Z2051 112),Z2823⟩,⟨⟨(R u65 Z835 65),Z3925,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u96 Z1523 96),Z2337,(R Z3103 u108 108)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3388,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1048,(R Z4026 u115 115),Z1048,Z1048⟩,Z1743,Z2571⟩,⟨⟨Z457,Z3623,Z457,Z457⟩,⟨Z1212,Z4148,Z1212,Z1212⟩,(R u6 Z1924 6),Z2759⟩,⟨⟨(R u70 Z673 70),Z3835,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u96 Z1420 96),(R u44 Z2130 44),Z2859⟩,⟨⟨Z875,Z3942,Z875,Z875⟩,(R u96 Z1569 96),(R u112 Z2368 112),Z3211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u96 Z3294 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u27 Z913 27),Z3970,(R u27 Z913 27),(R u27 Z913 27)⟩,(R u96 Z1630 96),(R u107 Z2421 107)⟩,⟨⟨(R u71 Z311 71),Z3488,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1095 70),Z4052,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1812,Z2686⟩,⟨⟨(R u44 Z543 44),Z3691,(R u44 Z543 44),(R u44 Z543 44)⟩,Z1280,(R u7 Z1974 7),Z2787⟩,⟨⟨(R u71 Z729 71),Z3880,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1476 u125 125),(R u44 Z2239 44),Z2903⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u112 (R u96 Z3310 96) 112),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z988,Z3988,Z988,Z988⟩,(R u1 Z1659 1),(R u112 (R Z2484 u108 108) 112)⟩,⟨⟨(R u1 Z376 1),Z3546,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u7 Z1129 7),Z4087,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1852,Z2706⟩,⟨⟨Z596,Z3757,Z596,Z596⟩,(R u27 Z1327 27),Z2011,Z2807⟩,⟨⟨(R u1 Z798 1),Z3905,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u96 Z1509 96),Z2306,(R u121 Z3026 121)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3352,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z1025 u5 5),Z4010,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1720,(R u121 Z2523 121)⟩,⟨⟨Z427,Z3593,Z427,Z427⟩,⟨(R Z1184 u32 32),Z4119,(R Z1184 u32 32),(R Z1184 u32 32)⟩,(R Z1900 u69 69),(R Z2747 u125 125)⟩,⟨⟨Z633,Z3809,Z633,Z633⟩,Z1389,(R u57 Z2072 57),Z2834⟩,⟨⟨Z846,Z3929,Z846,Z846⟩,Z1534,(R Z2351 u48 48),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3412,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1057,Z4030,Z1057,Z1057⟩,Z1749,Z2580⟩,⟨⟨Z466,Z3639,Z466,Z466⟩,⟨(R u57 Z1225 57),Z4152,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u70 Z1940 70),Z2764⟩,⟨⟨(R u70 Z679 70),Z3841,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1430,(R (R (R Z2164 u105 105) u108 108) u122 122),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z882,Z3946,Z882,Z882⟩,(R Z1586 u91 91),Z2374,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u112 Z3298 112),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z948 u91 91) u115 115),Z3974,(R (R Z948 u91 91) u115 115),(R (R Z948 u91 91) u115 115)⟩,(R u96 Z1635 96),(R u107 Z2427 107)⟩,⟨⟨Z315,Z3501,Z315,Z315⟩,⟨(R u70 Z1102 70),Z4058,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1828,Z2690⟩,⟨⟨Z556,Z3710,Z556,Z556⟩,(R Z1294 u58 58),Z1979,Z2792⟩,⟨⟨(R (R Z763 u32 32) u48 48),Z3884,(R (R Z763 u32 32) u48 48),(R (R Z763 u32 32) u48 48)⟩,(R Z1480 u125 125),Z2278,Z2908⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3320,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z993,Z3994,Z993,Z993⟩,(R u65 Z1676 65),Z2488⟩,⟨⟨(R u1 Z385 1),Z3563,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u71 Z1144 71),Z4104,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1874 u5 5),(R Z2721 u61 61)⟩,⟨⟨(R Z604 u5 5),Z3778,(R Z604 u5 5),(R Z604 u5 5)⟩,(R (R u27 Z1344 27) u59 59),(R Z2035 u48 48),Z2813⟩,⟨⟨(R u1 Z811 1),Z3911,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1513,(R (R Z2325 u105 105) u125 125),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3375,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1032,Z4014,Z1032,Z1032⟩,Z1725,Z2541⟩,⟨⟨Z440,Z3599,Z440,Z440⟩,⟨(R u96 Z1191 96),Z4133,(R u96 Z1191 96),(R u96 Z1191 96)⟩,(R u6 Z1909 6),(R Z2751 u125 125)⟩,⟨⟨(R u6 Z650 6),Z3824,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u96 Z1412 96),Z2117,Z2841⟩,⟨⟨Z856,Z3933,Z856,Z856⟩,Z1549,(R u112 Z2359 112),Z3198⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3424,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R u6 Z1067 6),Z4036,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u107 Z1774 107),(R Z2591 u122 122)⟩,⟨⟨Z474,Z3651,Z474,Z474⟩,⟨(R u57 (R u27 Z1232 27) 57),(R Z4156 u115 115),(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,(R u70 Z1947 70),Z2768⟩,⟨⟨(R u7 Z700 7),Z3860,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1450 u61 61),(R (R Z2169 u108 108) u122 122),Z2888⟩,⟨⟨Z892,Z3952,Z892,Z892⟩,(R u96 Z1618 96),Z2398,Z3245⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z3258 u125 125),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z898,Z3961,Z898,Z898⟩,(R u96 Z1623 96),(R u112 Z2412 112)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3443,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1076 6),Z4043,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1800,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u107 Z507 107),Z3663,(R u107 Z507 107),(R u107 Z507 107)⟩,⟨(R u121 Z1252 121),Z4161,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1958,Z2780⟩,⟨⟨(R u71 Z714 71),Z3868,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1459,(R (R u107 (R Z2217 u105 105) 107) u108 108),Z2895⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u96 Z3303 96),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z956,Z3979,Z956,Z956⟩,Z1640,(R u112 Z2470 112)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3515,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u7 Z1116 7),Z4078,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1844,(R Z2695 u115 115)⟩,⟨⟨(R Z576 u108 108),Z3739,(R Z576 u108 108),(R Z576 u108 108)⟩,Z1312,(R u71 Z1997 71),Z2800⟩,⟨⟨(R u112 (R u96 Z775 96) 112),Z3898,(R u112 (R u96 Z775 96) 112),(R u112 (R u96 Z775 96) 112)⟩,Z1490,Z2289,(R u57 Z2927 57)⟩⟩,⟨⟨⟨Z163,Z3328,Z163,Z163⟩,⟨Z1001,(R Z4003 u115 115),Z1001,Z1001⟩,Z1696,(R u57 Z2499 57)⟩,⟨⟨(R u65 Z402 65),Z3572,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u71 Z1153 71),Z4110,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1883,Z2729⟩,⟨⟨Z616,Z3787,Z616,Z616⟩,Z1375,(R u112 Z2045 112),Z2819⟩,⟨⟨(R u65 Z830 65),Z3918,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u96 Z1519 96),Z2334,(R Z3100 u122 122)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3384,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1041,Z4021,Z1041,Z1041⟩,Z1736,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z451,Z3610,Z451,Z451⟩,⟨Z1202,Z4138,Z1202,Z1202⟩,(R u6 Z1920 6),Z2756⟩,⟨⟨(R u70 Z667 70),Z3829,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1417,Z2124,(R Z2855 u115 115)⟩,⟨⟨Z870,Z3938,Z870,Z870⟩,(R u96 Z1562 96),Z2365,(R Z3208 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3263 u125 125),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z905,(R Z3967 u115 115),Z905,Z905⟩,(R u96 Z1627 96),(R u112 Z2416 112)⟩,⟨⟨(R u71 Z308 71),Z3477,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1089 70),Z4047,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1806,(R Z2620 u59 59)⟩,⟨⟨Z529,Z3680,Z529,Z529⟩,⟨Z1269,Z4165,Z1269,Z1269⟩,(R u7 Z1968 7),Z2784⟩,⟨⟨(R u71 Z723 71),Z3876,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1466,(R u107 (R Z2222 u105 105) 107),Z2899⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u112 Z3307 112),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z976 u52 52),Z3983,(R Z976 u52 52),(R Z976 u52 52)⟩,(R u1 Z1653 1),(R u112 Z2477 112)⟩,⟨⟨Z368,Z3524,Z368,Z368⟩,⟨(R u7 Z1124 7),(R Z4084 u115 115),(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1849 u108 108),Z2700⟩,⟨⟨Z580,Z3752,Z580,Z580⟩,(R Z1320 u122 122),(R u71 Z2003 71),Z2804⟩,⟨⟨(R u112 (R u96 Z784 96) 112),Z3902,(R u112 (R u96 Z784 96) 112),(R u112 (R u96 Z784 96) 112)⟩,(R Z1502 u32 32),(R Z2301 u61 61),(R u121 Z2938 121)⟩⟩,⟨⟨⟨Z189,Z3339,Z189,Z189⟩,⟨Z1013,Z4007,Z1013,Z1013⟩,Z1710,(R u57 Z2506 57)⟩,⟨⟨(R Z417 u105 105),Z3579,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨Z1163,Z4116,Z1163,Z1163⟩,Z1890,Z2739⟩,⟨⟨Z625,Z3803,Z625,Z625⟩,(R u27 Z1383 27),(R u112 Z2054 112),Z2824⟩,⟨⟨(R u65 Z837 65),Z3926,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1525,Z2339,(R (R Z3104 u108 108) u122 122)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3390,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1051 u69 69),Z4027,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1744,Z2573⟩,⟨⟨Z459,Z3632,Z459,Z459⟩,⟨Z1216,Z4149,Z1216,Z1216⟩,(R u6 Z1925 6),Z2760⟩,⟨⟨(R u70 Z674 70),Z3837,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1421,(R u44 Z2132 44),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z876,Z3943,Z876,Z876⟩,(R u96 Z1570 96),(R u112 Z2369 112),Z3231⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3295,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u27 Z916 27),Z3971,(R u27 Z916 27),(R u27 Z916 27)⟩,(R u96 Z1631 96),Z2422⟩,⟨⟨(R u71 Z312 71),Z3489,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1097 70),Z4054,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u44 Z1814 44),Z2687⟩,⟨⟨Z548,Z3696,Z548,Z548⟩,(R Z1291 u58 58),(R u7 Z1976 7),Z2788⟩,⟨⟨(R u71 Z730 71),Z3881,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1477 u125 125),(R u44 Z2243 44),Z2904⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3317,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z989,Z3991,Z989,Z989⟩,Z1661,(R u112 Z2485 112)⟩,⟨⟨(R u1 Z377 1),Z3547,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u7 Z1130 7),Z4088,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1860,Z2707⟩,⟨⟨Z599,Z3763,Z599,Z599⟩,(R u27 Z1333 27),Z2017,Z2808⟩,⟨⟨(R u1 Z800 1),Z3906,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u96 Z1510 96),Z2311,(R u121 (R u107 Z3028 107) 121)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3353,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z1027 u5 5),Z4011,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1721,(R u121 Z2531 121)⟩,⟨⟨Z431,Z3595,Z431,Z431⟩,⟨(R Z1187 u32 32),Z4120,(R Z1187 u32 32),(R Z1187 u32 32)⟩,(R Z1901 u69 69),(R Z2748 u125 125)⟩,⟨⟨(R u6 Z638 6),Z3816,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1390,(R u57 Z2074 57),Z2835⟩,⟨⟨Z847,Z3930,Z847,Z847⟩,(R u27 Z1545 27),(R u112 Z2356 112),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3413,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u6 Z1060 6),Z4031,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1752,Z2583⟩,⟨⟨Z468,Z3642,Z468,Z468⟩,⟨(R u57 Z1226 57),(R Z4153 u115 115),(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u70 Z1941 70),Z2765⟩,⟨⟨Z682,Z3854,Z682,Z682⟩,Z1431,(R (R (R Z2166 u105 105) u108 108) u122 122),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z884,Z3947,Z884,Z884⟩,(R u96 Z1614 96),Z2380,(R (R Z3236 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u96 Z3299 96),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R (R Z949 u91 91) u115 115),Z3975,(R (R Z949 u91 91) u115 115),(R (R Z949 u91 91) u115 115)⟩,(R u96 Z1636 96),(R u112 Z2463 112)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3508,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1103 70),Z4059,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1831,Z2691⟩,⟨⟨Z564,Z3712,Z564,Z564⟩,(R Z1295 u58 58),(R u71 Z1988 71),Z2793⟩,⟨⟨(R u96 Z768 96),Z3885,(R u96 Z768 96),(R u96 Z768 96)⟩,Z1481,Z2280,Z2909⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3321,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z996,Z3997,Z996,Z996⟩,(R u65 Z1679 65),(R u57 Z2490 57)⟩,⟨⟨(R u1 Z386 1),Z3564,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u71 Z1146 71),Z4106,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1875 u5 5),(R Z2722 u61 61)⟩,⟨⟨Z609,Z3780,Z609,Z609⟩,(R (R u27 Z1345 27) u59 59),Z2038,Z2814⟩,⟨⟨Z814,Z3912,Z814,Z814⟩,Z1514,(R Z2326 u125 125),Z3083⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3376,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1034,Z4015,Z1034,Z1034⟩,Z1727,Z2548⟩,⟨⟨Z442,Z3602,Z442,Z442⟩,⟨(R u96 Z1194 96),(R Z4134 u115 115),(R u96 Z1194 96),(R u96 Z1194 96)⟩,(R u6 Z1912 6),(R Z2752 u125 125)⟩,⟨⟨(R u6 Z651 6),Z3825,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u96 Z1413 96),(R u44 Z2118 44),Z2846⟩,⟨⟨Z858,Z3934,Z858,Z858⟩,Z1550,Z2360,Z3204⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3425,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u6 Z1069 6),Z4037,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u107 Z1777 107),(R Z2592 u122 122)⟩,⟨⟨(R u27 Z477 27),Z3652,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R u57 Z1234 57),(R Z4157 u115 115),(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u70 Z1949 70),Z2770⟩,⟨⟨(R u7 Z701 7),Z3861,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1451 u61 61),(R u107 Z2213 107),Z2889⟩,⟨⟨Z894,Z3955,Z894,Z894⟩,(R u96 Z1619 96),(R (R Z2404 u43 43) u48 48),Z3246⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2461717 ok2461717)
