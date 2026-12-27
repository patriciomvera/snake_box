import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s2463715 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3195179) (lf 286725) (lf 286725)) (node (lf 99517413499043) (lf 102266661453876) (lf 99517413499043) (lf 99517413499043)) (lf 6644342851) (lf 14967062686)) (node (node (lf 9961593105864873607174) (lf 3391829) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 3020251173) (lf 1032312) (lf 3020251173) (lf 3020251173)) (lf 8560262142083443769540) (lf 13355938164705535279146)) (node (node (lf 10256777031044682629126) (lf 3219847) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 11289668610479358230546) (lf 14027448519) (lf 8523735119)) (node (node (lf 14832345237) (lf 14630838362) (lf 14832345237) (lf 14832345237)) (lf 104466222637226) (lf 51133398278171) (lf 2105584))) (node (node (node (lf 1597587) (lf 3309875) (lf 1597587) (lf 1597587)) (node (lf 11342766243) (lf 128655343566906) (lf 11342766243) (lf 11342766243)) (lf 55530505183301) (lf 811075)) (node (node (lf 1187977) (lf 3318163) (lf 1187977) (lf 1187977)) (lf 12684992677) (lf 113813212455107) (lf 68726792478821)) (node (node (lf 119307280490633) (lf 1089543) (lf 119307280490633) (lf 119307280490633)) (lf 103366442524836) (lf 7583965257) (lf 1657386792527724592)) (node (node (lf 12819112095) (lf 11275477032) (lf 12819112095) (lf 12819112095)) (lf 4094074909) (lf 120960977551514) (lf 3383707))) (node (node (node (lf 581639) (lf 3309887) (lf 581639) (lf 581639)) (node (lf 128105521160357) (lf 125358553464916) (lf 128105521160357) (lf 128105521160357)) (lf 8412634141899923931268) (lf 128108474179749)) (node (node (lf 10403111059) (lf 3359083) (lf 10403111059) (lf 10403111059)) (lf 11879702699) (lf 5167996997) (lf 139104396091627)) (node (node (lf 102815008792731) (lf 1089622) (lf 102815008792731) (lf 102815008792731)) (lf 3825639465) (lf 1744981) (lf 811091)) (node (node (lf 270361) (lf 15704662122) (lf 270361) (lf 270361)) (lf 1135011022429913244) (lf 8389369885) (lf 3326223))) (node (node (node (lf 368669) (lf 3342663) (lf 368669) (lf 368669)) (node (lf 10994736874783114616866) (lf 14630715482) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 113812943986883) (lf 128108474212521)) (node (node (lf 99516071190675) (lf 3457393) (lf 99516071190675) (lf 99516071190675)) (lf 62125695672361) (lf 14832738501) (lf 9298240007368015970476)) (node (node (lf 4093878299) (lf 1105937) (lf 4093878299) (lf 4093878299)) (lf 1531963) (lf 118761551593620) (lf 141304224653501)) (node (node (lf 11476983971) (lf 128653061865496) (lf 11476983971) (lf 11476983971)) (lf 4228358193) (lf 6376087631) (lf 3244315)))) (node (node (node (node (lf 548871) (lf 3326251) (lf 548871) (lf 548871)) (node (lf 125905692598437) (lf 119858847760436) (lf 125905692598437) (lf 125905692598437)) (lf 6644392003) (lf 6376005665)) (node (node (lf 1302663) (lf 3539285) (lf 1302663) (lf 1302663)) (lf 4094042157) (lf 8560262142083443769480) (lf 130307900137643)) (node (node (lf 10671546515) (lf 3441021) (lf 10671546515) (lf 10671546515)) (lf 33538661834789) (lf 16040714443) (lf 132507192090799)) (node (node (lf 2214846491) (lf 15704580202) (lf 2214846491) (lf 2214846491)) (lf 104466155389082) (lf 12765570287955625001034) (lf 3219847))) (node (node (node (lf 73733) (lf 3506485) (lf 73733) (lf 73733)) (node (lf 1384489) (lf 12483280954) (lf 1384489) (lf 1384489)) (lf 97926681079912863791333380) (lf 1876069)) (node (node (lf 1204243) (lf 3490145) (lf 1204243) (lf 1204243)) (lf 1433647) (lf 129206375243971) (lf 68726792478765)) (node (node (lf 7969822186296669536392) (lf 10201636888) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 846777897163456660) (lf 132505178579145) (lf 132507192074417)) (node (node (lf 14966579355) (lf 12483436602) (lf 14966579355) (lf 14966579355)) (lf 68723570810925) (lf 6241869901) (lf 3326217))) (node (node (node (lf 1630343) (lf 3440961) (lf 1630343) (lf 1630343)) (node (lf 8560118005452542083208) (lf 138552693194836) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1630279) (lf 127558718357668)) (node (node (lf 46730922074131) (lf 3178861) (lf 46730922074131) (lf 46730922074131)) (lf 11745452199) (lf 6241787981) (lf 130307900350669)) (node (node (lf 120409073885339) (lf 15301910628) (lf 120409073885339) (lf 120409073885339)) (lf 66524279119913) (lf 51132995510293) (lf 3080313)) (node (node (lf 1335331) (lf 1187960) (lf 1335331) (lf 1335331)) (lf 4228341807) (lf 121510733455565) (lf 3277077))) (node (node (node (lf 1286289) (lf 3162443) (lf 1286289) (lf 1286289)) (node (lf 102815948431523) (lf 131956697071716) (lf 102815948431523) (lf 102815948431523)) (lf 44535120453701) (lf 128108407095464)) (node (node (lf 117110136283283) (lf 3391859) (lf 117110136283283) (lf 117110136283283)) (lf 97318524526761) (lf 1695823) (lf 62129856929871)) (node (node (lf 6241394717) (lf 11275395112) (lf 6241394717) (lf 6241394717)) (lf 33539064422427) (lf 52232641372183) (lf 140754468831420)) (node (node (lf 55528088969251) (lf 10201579544) (lf 55528088969251) (lf 55528088969251)) (lf 4228259873) (lf 8523604055) (lf 3522845)))) (node (node (node (node (lf 9518817198302440767492) (lf 3178801) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8412490009117514285188) (lf 12080578612) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 111063963566275) (lf 1585318752055590944)) (node (node (lf 1695903) (lf 3473751) (lf 1695903) (lf 1695903)) (lf 7315365933) (lf 50032947060803) (lf 1071986469458493610)) (node (node (lf 31338296188951) (lf 3359103) (lf 31338296188951) (lf 31338296188951)) (lf 11363464596172608782356) (lf 8781650092566125297862) (lf 131407344681134)) (node (node (lf 2080595991) (lf 1106040) (lf 2080595991) (lf 2080595991)) (lf 4094124061) (lf 12765570287405265141786) (lf 3293443))) (node (node (node (lf 1122437) (lf 3391803) (lf 1122437) (lf 1122437)) (node (lf 26940786647049) (lf 125357748158536) (lf 26940786647049) (lf 26940786647049)) (lf 117111747289283) (lf 59930162274341)) (node (node (lf 5570207763) (lf 3424613) (lf 5570207763) (lf 5570207763)) (lf 7449485359) (lf 129207314800843) (lf 68727060930637)) (node (node (lf 32437673631771) (lf 12080685108) (lf 32437673631771) (lf 32437673631771)) (lf 1515687) (lf 5704933443) (lf 141303419314353)) (node (node (lf 8191210140627843104918) (lf 14228267092) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 103916399665309) (lf 68725718605909) (lf 3260685))) (node (node (node (lf 79791760605864921497911300) (lf 3424579) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 25841543503907) (lf 15704342614) (lf 25841543503907) (lf 25841543503907)) (lf 47834058006599) (lf 7449665575)) (node (node (lf 29139004497941) (lf 3342701) (lf 29139004497941) (lf 29139004497941)) (lf 16040452263) (lf 7315628109) (lf 139104396091621)) (node (node (lf 120409073868947) (lf 16107217008) (lf 120409073868947) (lf 120409073868947)) (lf 8120639513) (lf 1531274456545656852) (lf 25233924152)) (node (node (lf 6644080675) (lf 1187966) (lf 6644080675) (lf 6644080675)) (lf 8523341855) (lf 139103053766813) (lf 3227927))) (node (node (node (lf 1417349) (lf 3342667) (lf 1417349) (lf 1417349)) (node (lf 129204361715875) (lf 131957099724906) (lf 129204361715875) (lf 129204361715875)) (lf 1477224663142137864) (lf 61030211084331)) (node (node (lf 117110136348821) (lf 3375481) (lf 117110136348821) (lf 117110136348821)) (lf 797232803100295312) (lf 7449747535) (lf 7584210991)) (node (node (lf 85837127663781805736280084) (lf 12483354682) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 11584834534455804051482) (lf 1540282755446259734) (lf 69826438225983)) (node (node (lf 55528357437477) (lf 116559507521576) (lf 55528357437477) (lf 55528357437477)) (lf 1441185969646010400) (lf 52232909938767) (lf 3227941)))) (node (node (node (node (lf 1204359) (lf 3309873) (lf 1204359) (lf 1204359)) (node (lf 3154452519) (lf 116560715481146) (lf 3154452519) (lf 3154452519)) (lf 46734412128323) (lf 7181475939)) (node (node (lf 139273) (lf 3490139) (lf 139273) (lf 139273)) (lf 12684992683) (lf 58829979607107) (lf 62129722712165)) (node (node (lf 10330428900450345598984) (lf 3473791) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 103916265447589) (lf 7583965263) (lf 62129722499121)) (node (node (lf 6375596055) (lf 1106046) (lf 6375596055) (lf 6375596055)) (lf 68723570860085) (lf 122610245001371) (lf 3449251))) (node (node (node (lf 1105927) (lf 3277117) (lf 1105927) (lf 1105927)) (node (lf 92919941079177) (lf 138551887888456) (lf 92919941079177) (lf 92919941079177)) (lf 125907840344261) (lf 13134568224772871192612)) (node (node (lf 3422773267) (lf 3408231) (lf 3422773267) (lf 3422773267)) (lf 4228243495) (lf 1053962173263995074) (lf 110016382146554406048989228)) (node (node (lf 10404224882845128286226) (lf 13422862408) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1564823) (lf 5839151123) (lf 8892402629997261095088)) (node (node (lf 270367) (lf 14630920282) (lf 270367) (lf 270367)) (lf 139100905971885) (lf 6241820749) (lf 3211535))) (node (node (node (lf 237585) (lf 3342661) (lf 237585) (lf 237585)) (node (lf 58827026554915) (lf 1032278) (lf 58827026554915) (lf 58827026554915)) (lf 5302181955) (lf 196819963920422)) (node (node (lf 83417800140907063963435012) (lf 3342703) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 26941189365801) (lf 14832738507) (lf 139104396091565)) (node (node (lf 981886983818403986) (lf 16912523388) (lf 981886983818403986) (lf 981886983818403986)) (lf 12416622745) (lf 121510330671253) (lf 208915598770236)) (node (node (lf 6644129827) (lf 116558433779736) (lf 6644129827) (lf 6644129827)) (lf 12819325103) (lf 1135028616763637916) (lf 3490073))) (node (node (node (lf 918828892453732484) (lf 3342673) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1053937981860438178) (lf 16107110512) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 119311039013061) (lf 61030076801099)) (node (node (lf 1237015) (lf 3473785) (lf 1237015) (lf 1237015)) (lf 3557187619) (lf 6375989319) (lf 7449960527)) (node (node (lf 10805813397) (lf 14228185172) (lf 10805813397) (lf 10805813397)) (lf 105016045559979) (lf 14564262040) (lf 1720444884026638398)) (node (node (lf 88255274378863047984037892) (lf 128654135607336) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1597507) (lf 69825364451359) (lf 3227943))))) (node (node (node (node (node (lf 548869) (lf 3244331) (lf 548869) (lf 548869)) (node (lf 125905692565667) (lf 109963242962996) (lf 125905692565667) (lf 125905692565667)) (lf 5033746499) (lf 14966964382)) (node (node (lf 1302673) (lf 3424597) (lf 1302673) (lf 1302673)) (node (lf 4094009387) (lf 16912466044) (lf 4094009387) (lf 4094009387)) (lf 7969930299079227113608) (lf 13355929156955920744490)) (node (node (lf 87421443301523) (lf 3375485) (lf 87421443301523) (lf 87421443301523)) (lf 1482805) (lf 14966989007) (lf 8523735087)) (node (node (lf 14832607389) (lf 15301640199) (lf 14832607389) (lf 14832607389)) (lf 104466222637210) (lf 51133398212635) (lf 3162371))) (node (node (node (lf 1597603) (lf 3375413) (lf 1597603) (lf 1597603)) (node (lf 11745435815) (lf 131953878499386) (lf 11745435815) (lf 11745435815)) (lf 55531042054213) (lf 811043)) (node (node (lf 1319057) (lf 3375457) (lf 1319057) (lf 1319057)) (lf 15906218149) (lf 120410416455883) (lf 59930565189709)) (node (node (lf 119309428007061) (lf 1187845) (lf 119309428007061) (lf 119309428007061)) (lf 103366442524820) (lf 101553901283135817486237712) (lf 141303419363565)) (node (node (lf 14966595743) (lf 12080021521) (lf 14966595743) (lf 14966595743)) (lf 8389107765) (lf 122060489179290) (lf 3178761))) (node (node (node (lf 1122439) (lf 3350935) (lf 1122439) (lf 1122439)) (node (lf 128105521225897) (lf 128657088397396) (lf 128105521225897) (lf 128105521225897)) (lf 8412670170696942895236) (lf 130307497435301)) (node (node (lf 84672462880915) (lf 3391851) (lf 84672462880915) (lf 84672462880915)) (lf 11879702695) (lf 6241755211) (lf 132507057873101)) (node (node (lf 120407194837147) (lf 14630469637) (lf 120407194837147) (lf 120407194837147)) (lf 3825639449) (lf 51132995625029) (lf 811059)) (node (node (lf 88521290514576) (lf 16107044881) (lf 88521290514576) (lf 88521290514576)) (lf 1135011022429847708) (lf 68725718556749) (lf 3178773))) (node (node (node (lf 630813) (lf 3375433) (lf 630813) (lf 630813)) (node (lf 10994736881380318609451) (lf 138553095848026) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 109964519030918) (lf 132506789159081)) (node (node (lf 117108257235091) (lf 3482023) (lf 117108257235091) (lf 117108257235091)) (lf 7583703085) (lf 15906480325) (lf 1957999)) (node (node (lf 6241361947) (lf 1187975) (lf 6241361947) (lf 6241361947)) (lf 34638710399027) (lf 120960574849172) (lf 141304224522429)) (node (node (lf 93469629776035) (lf 131951596797976) (lf 93469629776035) (lf 93469629776035)) (lf 4228358177) (lf 8523604059) (lf 3277083)))) (node (node (node (node (lf 286739) (lf 3457325) (lf 286739) (lf 286739)) (node (lf 125906229469349) (lf 125356405981236) (lf 125906229469349) (lf 125906229469349)) (lf 97322144410151951708749891) (lf 6241787937)) (node (node (lf 1433735) (lf 3359063) (lf 1433735) (lf 1433735)) (lf 7315267629) (lf 8560262142083443753096) (lf 131407411765419)) (node (node (lf 711652314142883974) (lf 3473789) (lf 711652314142883974) (lf 711652314142883974)) (lf 33538661834773) (lf 14966972615) (lf 131957436268750)) (node (node (lf 2214846487) (lf 16107044871) (lf 2214846487) (lf 2214846487)) (lf 1548349) (lf 12765570287955625000986) (lf 3227907))) (node (node (node (lf 172037) (lf 3522869) (lf 172037) (lf 172037)) (node (lf 26940786663461) (lf 116561655005256) (lf 26940786663461) (lf 26940786663461)) (lf 112713432342723) (lf 59930162520133)) (node (node (lf 1543675923) (lf 3514795) (lf 1543675923) (lf 1543675923)) (lf 3288719403) (lf 129207314784459) (lf 68727060930661)) (node (node (lf 7969822190145161576584) (lf 11274616837) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12819308711) (lf 941365585509941392) (lf 141303419347177)) (node (node (lf 12819095703) (lf 13422362641) (lf 12819095703) (lf 12819095703)) (lf 68723570810909) (lf 8389369947) (lf 3178765))) (node (node (node (lf 40134926082057) (lf 3522881) (lf 40134926082057) (lf 40134926082057)) (node (lf 8560118009301034123400) (lf 14228111444) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 43435608825923) (lf 129757741613220)) (node (node (lf 29139004465171) (lf 3195245) (lf 29139004465171) (lf 29139004465171)) (lf 12819226795) (lf 7315529805) (lf 130307900350637)) (node (node (lf 102815008776339) (lf 15704342533) (lf 102815008776339) (lf 102815008776339)) (lf 66524279119897) (lf 1531274456545771588) (lf 25233924152)) (node (node (lf 2617548835) (lf 16912449553) (lf 2617548835) (lf 2617548835)) (lf 4228341791) (lf 139103053766869) (lf 3326229))) (node (node (node (lf 1417361) (lf 3195211) (lf 1417361) (lf 1417361)) (node (lf 129204227498147) (lf 15301804132) (lf 129204227498147) (lf 129204227498147)) (lf 1477224663142154308) (lf 131957033337000)) (node (node (lf 99516339658901) (lf 3424627) (lf 99516339658901) (lf 99516339658901)) (lf 132503030849709) (lf 5436465227) (lf 62129856929839)) (node (node (lf 4093878293) (lf 12080021511) (lf 4093878293) (lf 4093878293)) (lf 34638576115739) (lf 1540282755446358086) (lf 140754468700348)) (node (node (lf 29140078338083) (lf 98967321215016) (lf 29140078338083) (lf 29140078338083)) (lf 4094107681) (lf 6376054815) (lf 3359011)))) (node (node (node (node (lf 1204357) (lf 3211569) (lf 1204357) (lf 1204357)) (node (lf 8412526037914533249156) (lf 138550545711156) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1613893) (lf 193520355377184)) (node (node (lf 1695919) (lf 3490135) (lf 1695919) (lf 1695919)) (lf 90673421238059478307651620) (lf 58829979623499) (lf 129758144315562)) (node (node (lf 18143619751945) (lf 3383707) (lf 18143619751945) (lf 18143619751945)) (lf 11363446580124630417428) (lf 1712209) (lf 1974385)) (node (node (lf 4228112411) (lf 16912449543) (lf 4228112411) (lf 4228112411)) (lf 8389107771) (lf 122610379350219) (lf 3326211))) (node (node (node (lf 1220741) (lf 3440955) (lf 1220741) (lf 1220741)) (node (lf 10920724719606218145828) (lf 128656283091016) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 125907840311491) (lf 1603340847750594628)) (node (node (lf 1812127763) (lf 3457381) (lf 1812127763) (lf 1812127763)) (lf 3154468903) (lf 129207314768067) (lf 68727060930605)) (node (node (lf 50031738724379) (lf 12482723845) (lf 50031738724379) (lf 50031738724379)) (lf 1515671) (lf 5704933395) (lf 141303419117745)) (node (node (lf 1318945) (lf 704529) (lf 1318945) (lf 1318945)) (lf 139100906021045) (lf 51133398294557) (lf 3293453))) (node (node (node (lf 110512261243017) (lf 3178821) (lf 110512261243017) (lf 110512261243017)) (node (lf 32438747504683) (lf 16107044950) (lf 32438747504683) (lf 32438747504683)) (lf 5302198343) (lf 196819964149830)) (node (node (lf 46731190542357) (lf 3211631) (lf 46731190542357) (lf 46731190542357)) (lf 16040583343) (lf 100344827939109294114947140) (lf 132507057823949)) (node (node (lf 837756402579759250) (lf 983045) (lf 837756402579759250) (lf 837756402579759250)) (lf 66524279021593) (lf 121510599237829) (lf 2072701)) (node (node (lf 2886000675) (lf 92369177608216) (lf 2886000675) (lf 2886000675)) (lf 69823216705583) (lf 139103053717709) (lf 3277079))) (node (node (node (lf 1417373) (lf 3391821) (lf 1417373) (lf 1417373)) (node (lf 129205167055019) (lf 15704457322) (lf 129205167055019) (lf 129205167055019)) (lf 128106595147973) (lf 59930565173323)) (node (node (lf 6641530511650192507012) (lf 3408249) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1080961229026328720) (lf 5302214727) (lf 69826572574799)) (node (node (lf 10537361557) (lf 13422362631) (lf 10537361557) (lf 10537361557)) (lf 11584834534455803985946) (lf 119311307448473) (lf 210015244632158)) (node (node (lf 55528894308389) (lf 11274993704) (lf 55528894308389) (lf 55528894308389)) (lf 1441185969645944864) (lf 69825364451415) (lf 3309861)))) (node (node (node (node (lf 1335431) (lf 3162419) (lf 1335431) (lf 1335431)) (node (lf 3154436131) (lf 12482953274) (lf 3154436131) (lf 3154436131)) (lf 55530505150531) (lf 6778806339)) (node (node (lf 270353) (lf 3178845) (lf 270353) (lf 270353)) (lf 15906218155) (lf 12175256455500821782594) (lf 68727060930667)) (node (node (lf 10330428900450345582600) (lf 3506559) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 103916265447573) (lf 5436448841) (lf 1657386792662171728)) (node (node (lf 6375858207) (lf 10200743953) (lf 6375858207) (lf 6375858207)) (lf 68723570860077) (lf 122060556427466) (lf 3482023))) (node (node (node (lf 73735) (lf 3309885) (lf 73735) (lf 73735)) (node (lf 128104447402149) (lf 13422805064) (lf 128104447402149) (lf 128104447402149)) (lf 125908377215173) (lf 1603340847750348836)) (node (node (lf 5570256915) (lf 3424615) (lf 5570256915) (lf 5570256915)) (lf 7449468967) (lf 1053962173398212802) (lf 110016824881924623630434348)) (node (node (lf 10404368998033204142098) (lf 14227767301) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1368215) (lf 6107586627) (lf 9445818464107209818288)) (node (node (lf 2214830105) (lf 15301640209) (lf 2214830105) (lf 2214830105)) (lf 139100905971869) (lf 8389369941) (lf 3244303))) (node (node (node (lf 368657) (lf 3162439) (lf 368657) (lf 368657)) (node (lf 58827831894059) (lf 125358956118106) (lf 58827831894059) (lf 58827831894059)) (lf 5839052867) (lf 1612349146315407398)) (node (node (lf 83418980732527781374738436) (lf 3375473) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 3288719401) (lf 15906480331) (lf 139104127590605)) (node (node (lf 1286173) (lf 1032197) (lf 1286173) (lf 1286173)) (lf 12416524441) (lf 120960776315076) (lf 208915598639164)) (node (node (lf 87650737709102135901454371) (lf 10201251864) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 12819325087) (lf 1135028616360984732) (lf 3522841))) (node (node (node (lf 385055) (lf 3227987) (lf 385055) (lf 385055)) (node (lf 1053944579064422562) (lf 138554572243056) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 128107132035269) (lf 61030076801067)) (node (node (lf 47830433718291) (lf 3506553) (lf 47830433718291) (lf 47830433718291)) (lf 3557187603) (lf 7449731143) (lf 7449960495)) (node (node (lf 12684894365) (lf 704519) (lf 12684894365) (lf 12684894365)) (lf 105016045559963) (lf 1794139) (lf 1720444884026638398)) (node (node (lf 95119098552483) (lf 11275272232) (lf 95119098552483) (lf 95119098552483)) (lf 4765294659) (lf 69825364418639) (lf 3309863))))) (node (node (node (node (node (lf 155655) (lf 3260715) (lf 155655) (lf 155655)) (node (lf 125906229436579) (lf 116560312827956) (lf 125906229436579) (lf 125906229436579)) (lf 5570617411) (lf 6376104017)) (node (node (lf 1433745) (lf 3473749) (lf 1433745) (lf 1433745)) (lf 7315234859) (lf 8560226109437932765320) (lf 13355938164155175485482)) (node (node (lf 10268893331) (lf 3391869) (lf 10268893331) (lf 10268893331)) (lf 31339638579237) (lf 16040730831) (lf 110621361578709332567638062)) (node (node (lf 8117414157133615939732) (lf 15301927012) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 855787295844155546) (lf 52232909905995) (lf 3187075))) (node (node (node (lf 873787397950718084) (lf 3391797) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11745419427) (lf 12483231802) (lf 11745419427) (lf 11745419427)) (lf 55531042086981) (lf 7181459523)) (node (node (lf 1450129) (lf 3408225) (lf 1450129) (lf 1450129)) (lf 15906349229) (lf 129206509478091) (lf 59930565189677)) (node (node (lf 6789122479188201341064) (lf 1089553) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101167217803412) (lf 114912858317001) (lf 141303419363561)) (node (node (lf 10671579287) (lf 12080783412) (lf 10671579287) (lf 10671579287)) (lf 8389107757) (lf 1810525) (lf 3211529))) (node (node (node (lf 1237127) (lf 3375425) (lf 1237127) (lf 1237127)) (node (lf 6789194545579406164104) (lf 131955623329876) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 8412670172895966150788) (lf 129757943210180)) (node (node (lf 1220629) (lf 3441003) (lf 1220629) (lf 1220629)) (lf 12819243183) (lf 7315497035) (lf 132507057873069)) (node (node (lf 102814874558611) (lf 14630821978) (lf 102814874558611) (lf 102814874558611)) (lf 8120639541) (lf 51132995624981) (lf 679987)) (node (node (lf 88521290481808) (lf 16107315312) (lf 88521290481808) (lf 88521290481808)) (lf 1135011022027194524) (lf 68725718556701) (lf 3195157))) (node (node (node (lf 630829) (lf 3457353) (lf 630829) (lf 630829)) (node (lf 102816082665643) (lf 14630764634) (lf 102816082665643) (lf 102816082665643)) (lf 113263053914246) (lf 131957033566408)) (node (node (lf 99516339626131) (lf 3506545) (lf 99516339626131) (lf 99516339626131)) (lf 7583703081) (lf 15906611405) (lf 7584211051)) (node (node (lf 2214830101) (lf 10201653272) (lf 2214830101) (lf 2214830101)) (lf 34638710399019) (lf 990910679573102740) (lf 139104127525053)) (node (node (lf 1351717) (lf 10201530392) (lf 1351717) (lf 1351717)) (lf 4228325425) (lf 6376087583) (lf 3440925)))) (node (node (node (node (lf 548883) (lf 3522861) (lf 548883) (lf 548883)) (node (lf 125906229502117) (lf 128654940913716) (lf 125906229502117) (lf 125906229502117)) (lf 13356277955) (lf 193520355475536)) (node (node (lf 1695879) (lf 3408215) (lf 1695879) (lf 1695879)) (lf 4094009381) (lf 1663051) (lf 130857723322570)) (node (node (lf 1253401) (lf 3506557) (lf 1253401) (lf 1253401)) (lf 29140480991253) (lf 16040714439) (lf 131957436268718)) (node (node (lf 4228128799) (lf 16107233392) (lf 4228128799) (lf 4228128799)) (lf 4094124085) (lf 12765570287955624935450) (lf 3252619))) (node (node (node (lf 303109) (lf 3178809) (lf 303109) (lf 303109)) (node (lf 31339370061863) (lf 13422477384) (lf 31339370061863) (lf 31339370061863)) (lf 117111478853827) (lf 59930162520101)) (node (node (lf 1812111379) (lf 3375461) (lf 1812111379) (lf 1812111379)) (lf 3288719399) (lf 120410416439491) (lf 62129722662989)) (node (node (lf 7969822190145161560200) (lf 11275378728) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12819308695) (lf 5839167571) (lf 141303419347153)) (node (node (lf 14966579351) (lf 13422960712) (lf 14966579351) (lf 14966579351)) (lf 95509714816837451367415836) (lf 6241869853) (lf 3195149))) (node (node (node (lf 79790579942186610048679940) (lf 3547567) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8560118009301034107016) (lf 14630469718) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 47833655337027) (lf 1062977070777794724)) (node (node (lf 46731190509587) (lf 3244397) (lf 46731190509587) (lf 46731190509587)) (lf 16040452267) (lf 6241755205) (lf 139104127639757)) (node (node (lf 120407194820755) (lf 15704563818) (lf 120407194820755) (lf 120407194820755)) (lf 3825541145) (lf 1531274456545771540) (lf 25233924152)) (node (node (lf 2885984291) (lf 16912621692) (lf 2885984291) (lf 2885984291)) (lf 8523341883) (lf 121510733455517) (lf 3162391))) (node (node (node (lf 1679505) (lf 3244363) (lf 1679505) (lf 1679505)) (node (lf 129205167038635) (lf 138553766936676) (lf 129205167038635) (lf 129205167038635)) (lf 1477220814650114056) (lf 1925227)) (node (node (lf 117108525703317) (lf 3506547) (lf 117108525703317) (lf 117108525703317)) (lf 132503030849705) (lf 5436465223) (lf 8523751535)) (node (node (lf 6241361941) (lf 12080701492) (lf 6241361941) (lf 6241361941)) (lf 32439015923739) (lf 1540282755446358038) (lf 139104060407996)) (node (node (lf 55528894275619) (lf 102265856147496) (lf 55528894275619) (lf 55528894275619)) (lf 4094042145) (lf 8523604047) (lf 3391779)))) (node (node (node (node (lf 1335429) (lf 3244337) (lf 1335429) (lf 1335429)) (node (lf 1368103) (lf 12080627764) (lf 1368103) (lf 1368103)) (lf 46734143692867) (lf 193520221159456)) (node (node (lf 927837191354318982) (lf 3359067) (lf 927837191354318982) (lf 927837191354318982)) (lf 11879686315) (lf 58829174300739) (lf 130857655943338)) (node (node (lf 10330428900450345598996) (lf 3408255) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 11363464594523139899412) (lf 5436465229) (lf 62129856946257)) (node (node (lf 6375596059) (lf 16912539772) (lf 6375596059) (lf 6375596059)) (lf 33539064504365) (lf 122610379350171) (lf 3350935))) (node (node (node (lf 1351813) (lf 3522875) (lf 1351813) (lf 1351813)) (node (lf 10920724715757726105608) (lf 131954818023496) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 125908377182403) (lf 1603340847750594596)) (node (node (lf 3422740499) (lf 3506533) (lf 3422740499) (lf 3422740499)) (lf 4228243499) (lf 981897982156300482) (lf 68726792429645)) (node (node (lf 50031738740763) (lf 12483338298) (lf 50031738740763) (lf 50031738740763)) (lf 12819161239) (lf 6107619411) (lf 9445818464107210014928)) (node (node (lf 2214846489) (lf 1187926) (lf 2214846489) (lf 2214846489)) (lf 139100906021037) (lf 68725718605901) (lf 3326221))) (node (node (node (lf 7379382255801213173892) (lf 3195205) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 58827026571307) (lf 983126) (lf 58827026571307) (lf 58827026571307)) (lf 5839069255) (lf 196819964149798)) (node (node (lf 46732801155093) (lf 3285391) (lf 46732801155093) (lf 46732801155093)) (lf 8781505959783715651750) (lf 14027432139) (lf 132507057823917)) (node (node (lf 981871590655615122) (lf 1089656) (lf 981871590655615122) (lf 981871590655615122)) (lf 11511308765289616048152) (lf 121510599237781) (lf 68726792364093)) (node (node (lf 3422871587) (lf 98966247473176) (lf 3422871587) (lf 3422871587)) (lf 69823216705567) (lf 139103053717661) (lf 3408153))) (node (node (node (lf 1679517) (lf 3178833) (lf 1679517) (lf 1679517)) (node (lf 129205167022243) (lf 138554169589866) (lf 129205167022243) (lf 129205167022243)) (lf 128107668906183) (lf 59930565173291)) (node (node (lf 7822122132367603810436) (lf 3424633) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1080961229026295952) (lf 6375989323) (lf 69826572574767)) (node (node (lf 12684861595) (lf 13422878792) (lf 12684861595) (lf 12684861595)) (lf 11584825526706189451290) (lf 14564360392) (lf 210015244632126)) (node (node (lf 55528894341157) (lf 119858042454056) (lf 55528894341157) (lf 55528894341157)) (lf 1441185969377509408) (lf 52232909938719) (lf 3162407)))) (node (node (node (node (lf 1597575) (lf 3195187) (lf 1597575) (lf 1597575)) (node (lf 10846892702916925472774) (lf 119859250413626) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 55531042021443) (lf 6778806307)) (node (node (lf 401425) (lf 3277149) (lf 401425) (lf 401425)) (lf 11879686309) (lf 12175328513094859710530) (lf 62129722712141)) (node (node (lf 119307280507029) (lf 3539327) (lf 119307280507029) (lf 119307280507029)) (lf 103915996881045) (lf 62127843418185) (lf 1657386792662171696)) (node (node (lf 10805829787) (lf 10201735192) (lf 10805829787) (lf 10805829787)) (lf 68723570860061) (lf 122060556427418) (lf 3514795))) (node (node (node (lf 188423) (lf 3162431) (lf 188423) (lf 188423)) (node (lf 128104984289447) (lf 14227783764) (lf 128104984289447) (lf 128104984289447)) (lf 125908377247941) (lf 130307766132933)) (node (node (lf 10134659219) (lf 3457383) (lf 10134659219) (lf 10134659219)) (lf 7449600047) (lf 1679437) (lf 110016824881924623227781164)) (node (node (lf 10404369013426501148690) (lf 14228168788) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 104465954029718) (lf 6107586579) (lf 9445818464106941382832)) (node (node (lf 2214830105) (lf 15302008932) (lf 2214830105) (lf 2214830105)) (lf 851282596235411612) (lf 6241820701) (lf 3260687))) (node (node (node (lf 630801) (lf 3211591) (lf 630801) (lf 630801)) (node (lf 58827831861283) (lf 128657491050586) (lf 58827831861283) (lf 58827831861283)) (lf 5839118407) (lf 132506789388489)) (node (node (lf 83418980840616371454885892) (lf 3408241) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 7583703087) (lf 14027432133) (lf 139104127590573)) (node (node (lf 2214830107) (lf 1089662) (lf 2214830107) (lf 2214830107)) (lf 101716973658265) (lf 990910679573102740) (lf 1711436585126035516)) (node (node (lf 11208532131) (lf 119856968712216) (lf 11208532131) (lf 11208532131)) (lf 105015844126878) (lf 1826911) (lf 3162395))) (node (node (node (lf 647199) (lf 3277139) (lf 647199) (lf 647199)) (node (lf 1417261) (lf 16107159664) (lf 1417261) (lf 1417261)) (lf 128107668906181) (lf 13355938164705535475786)) (node (node (lf 47830836387863) (lf 3539321) (lf 47830836387863) (lf 47830836387863)) (lf 3959840803) (lf 7449862223) (lf 69826438324303)) (node (node (lf 14832378013) (lf 1106006) (lf 14832378013) (lf 14832378013)) (lf 103916399583387) (lf 52233044189259) (lf 1720444884026638398)) (node (node (lf 99517145063587) (lf 138549740404776) (lf 99517145063587) (lf 99517145063587)) (lf 5033730115) (lf 69825364418591) (lf 3457321))))) (node (node (node (node (node (lf 286727) (lf 3309867) (lf 286727) (lf 286727)) (node (lf 99517413531813) (lf 12080300084) (lf 99517413531813) (lf 99517413531813)) (lf 6644359235) (lf 6376103969)) (node (node (lf 1695889) (lf 3490133) (lf 1695889) (lf 1695889)) (lf 3288703013) (lf 8560262138234951729288) (lf 131407546245323)) (node (node (lf 10671562903) (lf 3416479) (lf 10671562903) (lf 10671562903)) (lf 31339638579221) (lf 14966972619) (lf 132507192090831)) (node (node (lf 1302559) (lf 15704342535) (lf 1302559) (lf 1302559)) (lf 103366643761306) (lf 50033349713947) (lf 3195139))) (node (node (node (lf 1089541) (lf 3424565) (lf 1089541) (lf 1089541)) (node (lf 783718705347707014) (lf 138550948364346) (lf 783718705347707014) (lf 783718705347707014)) (lf 97926090784102505085681668) (lf 7181459491)) (node (node (lf 1712273) (lf 3440993) (lf 1712273) (lf 1712273)) (lf 8707709976289488486564) (lf 120410282221763) (lf 68726792478797)) (node (node (lf 7969714099905612644488) (lf 10200743941) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 103366241058964) (lf 132505178595529) (lf 132507192074449)) (node (node (lf 12819095707) (lf 12482723857) (lf 12819095707) (lf 12819095707)) (lf 8389107741) (lf 6241869909) (lf 3227913))) (node (node (node (lf 1368199) (lf 3408193) (lf 1368199) (lf 1368199)) (node (lf 8560118009301034123428) (lf 14228062292) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 8412670172896167501956) (lf 129757943210148)) (node (node (lf 29138736029715) (lf 3457387) (lf 29138736029715) (lf 29138736029715)) (lf 16040468655) (lf 5436448837) (lf 139104127639781)) (node (node (lf 120407060603027) (lf 15301640197) (lf 120407060603027) (lf 120407060603027)) (lf 31339638497305) (lf 46734814781461) (lf 203416228479026)) (node (node (lf 88521156264080) (lf 983057) (lf 88521156264080) (lf 88521156264080)) (lf 1564735) (lf 105181121517887267174711324) (lf 3227925))) (node (node (node (lf 9887797121271134814212) (lf 3490121) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 129204361732267) (lf 128658162139236) (lf 129204361732267) (lf 129204361732267)) (lf 1646665) (lf 131957033566376)) (node (node (lf 117108525670547) (lf 3359091) (lf 117108525670547) (lf 117108525670547)) (lf 91882494582086001678942224) (lf 8707854109071898132676) (lf 69826572574827)) (node (node (lf 4093911069) (lf 11274616839) (lf 4093911069) (lf 4093911069)) (lf 33539064487963) (lf 52232641470535) (lf 140754468831452)) (node (node (lf 29139809902627) (lf 138548666662936) (lf 29139809902627) (lf 29139809902627)) (lf 4228325409) (lf 6376054863) (lf 3490077)))) (node (node (node (node (lf 548899) (lf 3440943) (lf 548899) (lf 548899)) (node (lf 6641602578041397330052) (lf 131953475846196) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 13624713411) (lf 193520355475488)) (node (node (lf 1433759) (lf 3424599) (lf 1433759) (lf 1433759)) (lf 7315234853) (lf 43435877294147) (lf 130857723322538)) (node (node (lf 18143619768329) (lf 3539325) (lf 18143619768329) (lf 18143619768329)) (lf 11363464596172608782372) (lf 16040845519) (lf 131957436039342)) (node (node (lf 6375612447) (lf 983047) (lf 6375612447) (lf 6375612447)) (lf 4094124077) (lf 12765561280206010400794) (lf 3260675))) (node (node (node (lf 565253) (lf 3359035) (lf 565253) (lf 565253)) (node (lf 26940786663433) (lf 119860189937736) (lf 26940786663433) (lf 26940786663433)) (lf 125907571876035) (lf 55531981545509)) (node (node (lf 3422724115) (lf 3391845) (lf 3422724115) (lf 3422724115)) (lf 4228259887) (lf 129206509461699) (lf 62129722662957)) (node (node (lf 1269787) (lf 12080021509) (lf 1269787) (lf 1269787)) (lf 1564857) (lf 6107603027) (lf 141303419314385)) (node (node (lf 14966841503) (lf 14227767313) (lf 14966841503) (lf 14966841503)) (lf 103916399665325) (lf 51133398294605) (lf 3244301))) (node (node (node (lf 79791760533807327459983364) (lf 3391811) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1400875) (lf 15301640278) (lf 1400875) (lf 1400875)) (lf 4899528771) (lf 7449894983)) (node (node (lf 46732801122323) (lf 3309933) (lf 46732801122323) (lf 46732801122323)) (lf 12819226791) (lf 7315497029) (lf 139104127639725)) (node (node (lf 120409073901723) (lf 16107044869) (lf 120409073901723) (lf 120409073901723)) (lf 8120639529) (lf 1531270608053633044) (lf 25233924152)) (node (node (lf 3422855203) (lf 1032209) (lf 3422855203) (lf 3422855203)) (lf 8523341871) (lf 139103053766861) (lf 3211543))) (node (node (node (lf 1286277) (lf 3260747) (lf 1286277) (lf 1286277)) (node (lf 102816082649251) (lf 15301853284) (lf 102816082649251) (lf 102816082649251)) (lf 1477224663142154248) (lf 61030211084363)) (node (node (lf 117110136316053) (lf 3252619) (lf 117110136316053) (lf 117110136316053)) (lf 132503030833321) (lf 6376005711) (lf 7584211023)) (node (node (lf 6241624093) (lf 12482723847) (lf 6241624093) (lf 6241624093)) (lf 11584834534455804051498) (lf 1540278906820018198) (lf 1153060608667254972)) (node (node (lf 29140078370853) (lf 109962437656616) (lf 29140078370853) (lf 29140078370853)) (lf 1441185969646010416) (lf 8523603999) (lf 3178789)))) (node (node (node (node (lf 1597573) (lf 3260721) (lf 1597573) (lf 1597573)) (node (lf 2751782947) (lf 109963645616186) (lf 2751782947) (lf 2751782947)) (lf 55530236715075) (lf 827491)) (node (node (lf 1187857) (lf 3391835) (lf 1187857) (lf 1187857)) (lf 11611234469) (lf 58829979639883) (lf 1941613)) (node (node (lf 10330428896601853558792) (lf 3441023) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 11363464596172608667668) (lf 5436465225) (lf 62129856716849)) (node (node (lf 4228112407) (lf 1032199) (lf 4228112407) (lf 4228112407)) (lf 33539064504349) (lf 121510733373595) (lf 3416479))) (node (node (node (lf 1613957) (lf 3178813) (lf 1613957) (lf 1613957)) (node (lf 10920724719606218129416) (lf 13422755912) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 117111747322053) (lf 1603336999258325028)) (node (node (lf 5570224147) (lf 3359079) (lf 5570224147) (lf 5570224147)) (lf 7449468971) (lf 1053955576194228418) (lf 68726792429613)) (node (node (lf 50031738707987) (lf 13422362629) (lf 50031738707987) (lf 50031738707987)) (lf 1564839) (lf 5839151171) (lf 9445818464107210014896)) (node (node (lf 2214846489) (lf 14630469649) (lf 2214846489) (lf 2214846489)) (lf 139100906021021) (lf 68725718605853) (lf 3162383))) (node (node (node (lf 7379454313395251101828) (lf 3227973) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 58827831877675) (lf 16912449622) (lf 58827831877675) (lf 58827831877675)) (lf 47834057990211) (lf 196819158614054)) (node (node (lf 46732801187861) (lf 3309935) (lf 46732801187861) (lf 46732801187861)) (lf 1450033) (lf 13758980293) (lf 139104396091597)) (node (node (lf 981886983952629915) (lf 16912449541) (lf 981886983952629915) (lf 981886983952629915)) (lf 12416622761) (lf 119311307415701) (lf 208915598770268)) (node (node (lf 3422904355) (lf 102264782405656) (lf 3422904355) (lf 3422904355)) (lf 11732696719070832476190) (lf 995415378645057692) (lf 3424537))) (node (node (node (lf 1679533) (lf 3211601) (lf 1679533) (lf 1679533)) (node (lf 837765199746654370) (lf 15704506474) (lf 837765199746654370) (lf 837765199746654370)) (lf 119310502125705) (lf 59930564976683)) (node (node (lf 7822230220957683957892) (lf 3449251) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 3959857203) (lf 7449731147) (lf 8523735147)) (node (node (lf 14832345243) (lf 14227767303) (lf 14832345243) (lf 14832345243)) (lf 11584834533905444192282) (lf 14564360344) (lf 210015244501054)) (node (node (lf 88253503491431971867082756) (lf 125355600674856) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1441184869865881632) (lf 69825364451407) (lf 3211559)))) (node (node (node (node (lf 1335443) (lf 3277107) (lf 1335443) (lf 1335443)) (node (lf 96218610196643) (lf 125356808634426) (lf 96218610196643) (lf 96218610196643)) (lf 46734412161093) (lf 876643)) (node (node (lf 663569) (lf 3342685) (lf 663569) (lf 663569)) (lf 12685025453) (lf 12175328519692063703115) (lf 62129722712109)) (node (node (lf 119307817394327) (lf 1105925) (lf 119307817394327) (lf 119307817394327)) (lf 846777897163456660) (lf 7583965261) (lf 1657386792661942320)) (node (node (lf 10805829783) (lf 11274616849) (lf 10805829783) (lf 10805829783)) (lf 4094074925) (lf 999920078253801626) (lf 3547567))) (node (node (node (lf 319495) (lf 3277119) (lf 319495) (lf 319495)) (node (lf 128104984289445) (lf 119860995244116) (lf 128104984289445) (lf 128104984289445)) (lf 7822338331541218279556) (lf 130307766132901)) (node (node (lf 10403094675) (lf 3506535) (lf 10403094675) (lf 10403094675)) (lf 91277957943850287122169894) (lf 5436448843) (lf 132507057873125)) (node (node (lf 87421711769747) (lf 704517) (lf 87421711769747) (lf 87421711769747)) (lf 1515577) (lf 102157552558725185994768402) (lf 9445818463007429755056)) (node (node (lf 270365) (lf 15704342545) (lf 270365) (lf 270365)) (lf 1135011022429913260) (lf 8389369933) (lf 3293455))) (node (node (node (lf 368645) (lf 3227975) (lf 368645) (lf 368645)) (node (lf 10994520702001000833058) (lf 131956025983066) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 98530627489893313900199942) (lf 132506789388457)) (node (node (lf 86321931657363) (lf 3441009) (lf 86321931657363) (lf 86321931657363)) (lf 3288703017) (lf 14832771277) (lf 8855504637150434525356)) (node (node (lf 1946378261) (lf 1187847) (lf 1946378261) (lf 1946378261)) (lf 101716906541208) (lf 120960776315028) (lf 141304224653533)) (node (node (lf 11476967587) (lf 125354526933016) (lf 11476967587) (lf 11476967587)) (lf 4228358201) (lf 6376087639) (lf 3195163))) (node (node (node (lf 647215) (lf 3375445) (lf 647215) (lf 647215)) (node (lf 3288703019) (lf 16912449656) (lf 3288703019) (lf 3288703019)) (lf 128106595131529) (lf 13355938164705535475754)) (node (node (lf 10256524826167014998022) (lf 3187075) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 3959840787) (lf 14027448523) (lf 69826438324271)) (node (node (lf 12684861589) (lf 14630469639) (lf 12684861589) (lf 12684861589)) (lf 105015911211163) (lf 51133398278219) (lf 2105596)) (node (node (lf 125905424130211) (lf 11275321384) (lf 125905424130211) (lf 125905424130211)) (lf 5570601027) (lf 14967062734) (lf 3162411))))))
set_option maxRecDepth 524288 in
private def p2463715 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2fb45724c838bd231ca640c38b0ed931fe296854c836f06dc3094c7d97da18d263dc75115a218d263cc52d1519155603680690aaa175a63bc74d18eb23c43d0891118e71bdc3b94c718c3218d2637c3cd166d31b61e68c6b83820fc2634caef062d319e1a8874e909724741f8879f8f3e212a632c6f70ca5318e3738c618bd21dca62fca8f18693176115871c951f2a3c4584c5b8a421c6a62cc5210e41315e22a865698ab1bdc32a4c538b4a158a628c5351821313e2108632989b14dc3c24c4b8bba166a624c1c10229311e3508c458b761d5a621c5a50ed931062d284130ac530fe2de8c3d8a6214cc5554c3b818a0c9261cc6190d4610943194c3788aa15ba61ac6a10eb130ce30c8c318d3218ca617c0110fee1e1e4808786956f06fc553cab7010120260338aa70fe91e56404849b0f2a21c2616c28d050e0fda3fccbb308d51e3604087bb0f1a1fe410e4c2b8d0a19fc262849a985303441884aa1954222da613c34505ee0e3418747ab8f56019a612c3a3068a2cfa611c38b18432f943ad4c1f967a1d32548ca9111e930763a489c8983714b460cc0d50a99305e2118632982b0d2c3a64ab185f61e163c28ab0982723c43d0888b182311542b54c0f8d421d5a606c74901aa302e47d88870a9930261d1875a980f18cc602ca911161300e34d8c018eae2f965f2890497ff108c31988b30a952ff612b825d0b16162409981370932124c5554779879a1de2434c8ff10d10f0620784d708890efe1e08073077d2fee3b587690baa2bfa5fccad309692fde270843e97eb13842224bf3868e2fc6025811a957b174455e4bef868a1d325f6cad10e912fae3cb88a50c1d2fa62a78be791022f963cb8be391e61d225f0cb6d0e91219647188648f3721943cd88f90e912f7e2ef860e97bb2c9c4794bdb854201e245fc8bf0ca52f663d08bd7911615aa5eac75717a72c744814bd18bd22e445e7caf90ad52f3647b888e97972b042b54bc99226222a5e3c7a112222e425e2cae911592f0e0d9812a907f1ef446a883e9783082c5dfc65f0c8d2ef630f8bbb88aa194a5dcc20b0cbe1afc32347d992a60d4401580290fb22e925bec4ef16f92d0e017802b16851f0604087950f812cae3cb861716552ede1cc8370976b14843094bb3916e244c4314bb18a6a177c2c54baf8bd22d7a5d6c1510b452eae5ce8946970b2e142a84ba99102241c4524ba78bba1dda5d2c1c102352e8e369807897432c744564b9f8e021dca5c0cb81062d2e76017802d161d2dde21d864495ff1b5c5bb48bf95fe22fa5cdca8f11052e663768b978c2e194a5cac6170cad2e4e30b86ed0ca92e462f48776971f1dd45c6caa112212e2e3b98b89963a228a5c3c2cf01292e16441861517071e644534abf957e24425c0c825108d1f663ec879d8f3a23ec3a64b7f8bda184c5bec4f10ee52096483882496f72cb43b94b79920e22ba5bbc6d900f12dd647d8b7391561f625b8caf70ee9196e37b865a96df10dc2ad4b6d8f3223d23eec8ff0fb92dae47a88f710912da6376877496cf1e6447a874a96cb020409d87b90fbf24043ef4b6396ae208a5b0c7a112222d7e376877296bb1d345adcb1f0eed2d662b584fb0ee52d5e3d089110eed2d561d9838296a70c743254b5187460c5a5a7c9110f42236c38e4b4b805e00ac5a54b4d8c3e23e45668654969714b42a74b4987261d6a3fec79b0ff92d1e218855a968b1b7403c4b438b7615425a0c7a112221dca59fc74f0eb62cf64798b3b920e241259ccb1d10452bc6017802b15e12cde2f18776966b2bbc1874b338966168a598c7b90e060202415c79f10552cbe440879711e61d32596cb1f0e99221e3ce8886965722bc31b48b39166238c4424b29910e22ac4144b27920e2202592c7010ee92c8e376875116431dd458fc8f1163b244c4884b178c2e2c5a58dc65316332ba44784b17805e00b431b8ad10e9d2c5647a88f711bd2c4e2d5875a9623114c3294b0f8c2e18da586c8ef0ff12c2e1b7882f8f4220ba584c7a1160f23c43a74b0585ee2c0e016802b06252c0647d8aff88da219e3ce886695fb1b1c3b44afb88ba15ac27e865295f3223c57bc8f7122d217e477885e95eb187c3a345f18a6a17c422e856a95e711243294af18a5e153a577c74f159f2b3c4124aed88ba187c37c8652900b23544024aeb85ee0e641874ae9922622da573c4e100f12b96211863695c7185c31a4ad389b22b4a570c2ab04bd2b7e1fe84c1093610a443488ff10a52b76324864709c61b5403c4adb8c92191c271843e95b3186434c867e95af1864350867c9183244c4604ad58c321a12569c4db0ecd2b464578acf920e23ca566c8e311792b2e062854c959307943254ac782a21672562c4490a212b0e3cd88b29583222c55fc7a110fd2aa600881f515512af62e7807895770edc54d4ab98d1e1a5415284db00f12ade3dc878980ce1e243d64ab58dca1952559c785019e2ac63c18010955f12cc3494aad81ae2aae0088aa980ce1e0c553c8ff0f552a7654e87b6954b15ac551c88b15431e8454fc8f10e912a7647f887495371b3c366807895331aac54bc3a30eb1118623084ad08212a5600880810f0e24043dc4a938f720202548c757151f1e644844a8d8e8e1d2c473891311e12a2e207868c95130d6c0954a8781de1582542c033017e05cc0a9808300f1) (q (ReplayFast.packedGroup 6 0x1eb46c886a90d4e019a6d2c4390c99368e364868d09ae1912482c90511e536860d483829b3f14d451e4d9d8d861b1403c4d9b95361da26ccc26d0701365e0b6875a8f6f1edc0404d5f88aa357a6cac28f061d364e2e083ab0eb536463ac875707560ea42df80669b1f17bc3bb4d8d82da0c423d9c06711421eca6c5c5f30a6a15aa6c4c7410c65361e34b864a9b0b1a6c3ac4d838b5628fa6c0c5bf0ead35fe3768a449afb185c520483f907e02023c3c7870021215e47788569af721dc42ac90110a9358e3558d629af307841c04d77969e31826bac5ab0ead22f610a874911f2238c45e8b929ae72f4c3ac4905920e24143ac4d71852e0e026b7c5e9199135b62f18c72953b148c54e80809ad709d41c04d6985ae08541224d678892359a6afcd5f0ca5359e28984829acb093c1c44d6387161d626b0c6ab1ab9339e38d88b799ce22da6afc7410add357638e87591ab72cec46e4d59887219126abc389070205d455c4d5581021edc3d14ba38daa2e8a42dc8ff10b5354e03a80730dbd35462e5876b1a9f16742cd82a502ea2b4c03c4d4d8b4a172c30785df1411352e22a8d258e9232542b84b719212229c2e08d250eb522ee5b888ba9a930b941e683ee9a8f0b3413c4d458baa174c03c4d438bce184c276856a9a8301d403b83bc9a7f06bc1ee4d3d8a421b9434d871a9a771d2c58c86569a730e4c5104adb95b600dc3244bff8c2e2ffa69bc8e90e8d34d60ff8646917f012c45f4b87808e2e1a699c033006e1582657c29f07791ede47f87b697af103c25b4bc58ca62f1431948f5806605fc57f488b8e8e32bc2b54881806600dc2b14251936a15542e589b10a5a27244de895f012e169430b8bd70aee0434128874911e623e4478890711c6244c44088bd111615343298afb0cae15bc2b582bb015617ac457c08101fe1ef446a87d28fdb241c457425193922a8c4da84490aaa172c2d289c917ae15d42bb89bd136214b405380a10e922f744798413084a241c24288810a9a274406289c9137a1d2447a88f7114e23cc48387ed08b6117408680a3014217a42b6860d0c1e03e405581b9037e0494128835b0ccd0946233861712be025c49187130cc6148c4d0887510ee23fc48087830f6e1eb43e280110102019c06c821703da0be412881da9a630bdc18748b38a9622cc31b4bd79362274429685e90e922f744788413122632b45eb4d2f85ca1c82696c5a5169132b605380a1089232b2695c61719e934a63ab8b9b0a95220e47b8882916323dc45847d791ee1f5a687cd0f123134960b3860e9a13082c3254cd58dca194a584c3a30621176637289c08aab01a403685d70aaa26e405380a3014216944e485d9138a26d429a85df19a21d2468489ad11e22674489888b0ad615b422480f919a92246566889092c7029c0508963010e1224245842d08c919e658488b68bb327242ec89b90cf226d44e885df1a49349e58f87728cf327242ec89b90b4a1d8c3af89d10cf226d2692ccc9014e0294371873b0d821bdc4e04d238c2e1bb457bc7470ee62bdc4754d218d56300268fcc1f1691331637187748cf31d242f9853511e623d4478890711ee244c44b89170cf2162c3bb812f078e0dac66249118dce24446444d1d85ca1c7a470c8e311c1346e22a852108d52f763a48bdd0a95346632e8b769a2f178c6644d15879a1dd267ec0810f72240417187ad00cd304e22a8b9696371bb422a8bcf0ee51eee3dd808091272c6c3a445559372028c050806900da175c2aa889319fa04942b9833f136a26b44e485350bbe304c3a74cfd99fa2722447c8f7111e3042689c4551a2315ac4488d0f91c622f43294d0d8a42342e0e0861499fb33f44e84d0991ea23dc45385df193133f62d28cfc9a0f197c4d04cfd933a33f447b88a70bc63262449c0f913a2178c2d289b5139214d42b6888b1126244c45588a311e2246c682c60f1722340e1f387509a032e243074cff8dee332267ec8f50e9122a645588a899f71a6c3ab4cf9967a1d7267bcc1f181133d6355863299e7169459f4cf18b4a1d6a66accd5024d33be1cc875a8bb301b403485d899db23cc3cbc797120a3022675c61f138133a6574890292231c6c4888ce79226236a672cbd30eb5338e3ab8ce197a61dca66fc77f0e753376548874a99b71bb46644cd98c1e1d6c66bcb3b114922be4578ae299ab15642414cd38dca187c3294cd1997a32ea667c12f0b15322e2248c8a999b0f8c3074ccb83e62b8a664cb8d0ee5331e65f873a998b0e0c4d44cc38dc61dca3ccc8bb0f32330648b877296c332ec5b088a2997f1a5c3194cbd97061d2265dc5210c1932e648b8c0b91ee22ea473cc0b0e9d19e644a88e7122216243a38773091a19e4371868d138132de39d86ed138932d604380830c0532ce1c683708f431154290856b11161e84451860c99631e844738746995f223448388e897d72fac4404ac18a5a1154211856b1582152a656c48308aa26b2655c351195307043a6860f17072e0c47a4ca7878e1dda652c38b0eb52f2e5e58c7e994707cc18b4ca183e62c3a64fc88b0f42228c3074c9d81aa31fc64dc8810f2e229464cc1c10c1d325e1a9874e992b2f244784c93965e31fa3cec56d0f3a224a196c127065a04b2648c2e50e39323e211854a991b14b42a54c8b8dc6194a644c6e70ee5321e2248484990b) (ReplayFast.packedGroup 6 0x9f425f8e07826e2aaa702c9a312d624bc3b5876707161a5c360837106de283c09a813719221e2c27d82b70f75380e4188de69c031f1c3d74dff813e026c30949b99372007400c801b10a137f61a482f70a5a169c3a688f311e223ec5938831179237ee454856b1bd337a43064df9996223c45f74df78852004442c4de9880e15342a580cf08d2131c6f44df58c2e32c26f9c2f71061375e6eb89149be3375409c4def8f161f826f6c18b0166057409c47bf8d4a1efa6f5c6a511c537a621488530c461e126f3c9151a6d379641889149baf0bdc6eb4de394ca2d8c4fa4de185ee2c9c4128831062634c430d861d01ae033c1ca87850f56377e2dc8ddd884a152a6edc7491bae23ca6eccdd10e95375e30b88309b9f371c6ec8dcf13f629ac5128b631421373e6ec8dc71b9e28644b789a71402287450d85a70a5e1d2468b88f311e223ec593882117922c744548c7f0b1616242b687770c1a035c0678dd69b9f37646e38dce9bb3371c5408a6f12b6265c4e789ff145229645258a65142a07cc29a87490b4e0d2417b88f317ba2c9c41288211062109420e854d061e162c30e80ad02be0e545554b63879a2d8c47b4dd7832204e427582bd1bab1f7c5494dd38a6a15b26e7cdcf1ba30d3c1a289ea9b9f1d346e6c8f11b972c7469b48f7871a23da6e3cdc71b93178c2f48a4c9b8f29642ef8a649b8b16ac530450b8a06142c2444dc384ea355a6e0c51f0a322a9a23cc47908fa1ce26dfc5ab14c936f65d180791b7710f43254db9859a0b440f14db784ea36743474db59b3a1a326d9c0930a0e1a5447782769b63142c283841098ab187c62a4d37879a1dda4c6c98d196b29dc3508a6e933329dc53e89958dca19f24c8c1a902a5263653b898514dd262630b86a10c65261630c863292d325a453886a114d12606047870e92fb143c3878979811e180a300c03500660c922ffc601012217fa4bac08d0112180a4b8c7250e561a324b6c1ad0215015e050805692d31a6c3558a66922732d42e4891292cb0a5434749618b562142483c01f120d256667787570d56282a4a2c68f126b192c475c1df11d5247e0f98aea9227164c2e688ef00f1241e0748901864a0c8c150821091ff062c3db48f785ee0d040f9830e91df1a3414d869491db07041a683f691d70a5c10748e383e22b8a012c951004923564a088e2919724f446a48ab92b2232a450c955115522664ae88a0912f253444c48959272225a43ec931112921ee494887c90e7252443d486f925a21ca435c93510dd21464a2886a9087249442840438062010a01cc92100710256013884280af00c402b405580620152027c099009d013604c804c80a30264028404f8076013a026c03b0099014601d8050803b007404a401b8036025200cc019012900964c6802491c725f401248d592f20092465c995004922ae4c880249143266401248999312009244bc975004922564b6802490fb2594012487b930a0092439c969004921be4b8802490d72604012485192c20092045c08b004902260448024808f011c01240438086009201cc0390049210e48f8024811b02340124045808a0092033c84300cd004642180108f53210c3d447cb90861f2a040c8a101011e4645087908f6323543d8479391aa1e4a3c7c8d50f1d213e46a886e902f235440b480b91de202a3c5c8ef0f151fc647787f08fa323bc3e847c791de1f1a3d3c8ef0f4d1fa648087e8909b2404465483d920221aa400c90110011f1648087c48fcf23fc3f3483591fe20f23ffc8ff0ffd1fd647f87f48f9b23fc3e6480d91ee20323f5c8f70fd520c64838d3689a7241c269440b920e102a410c907112d207e483883083b7244c0ed481d92262252149c84d052505c642681709037213441a47db909a1f6a3dec8ab0f79203e45588988f7f238c3df474791da1d1a406c8eb0e8d14fe43e853e901721ec29f44d390e6134a205c84f08151fae428840a8603207c18047e9903a0c023f3c81b06011f964108300857f203c15f4293901a0a4a3dfc80b0525076e3f581da82e31fa40b847bd8fce05c23dac7e502e102063df80808f631ef404040678f6a019a3d7c7af00cd1e4e3d8806680231e4c00847918f2200423c7c78f00211e2e3c58010978b185c5e24d3b8c2e34ea5fbc6e51779196e30f865a85cf027417340db8056036a06ec02b01b907de01681f683f300b40fc4101807a040207fc03d01fd087601f821c88bf010422f4429805e10a256fc02f15bd109e0178426809f00a4027404d80520132291c09f0a450146014805081b300ac06c4bf5806e2fda232c03717e90126024846488c701242314443806e110a02bc04300ad14ae053852a81e700cc07940f5806603d207bc03301ed0bc605282f085eb029417a41c5814607120e3c0a3038d0156021805495c309fc570410b808a042a21fc037087d0bce05282f28387028c0e14227808e089a222c0370889110601b8440888f00dc2234211806a0842109c0350425083e01a820e97af135c5eb43c1806e0f023c1c01103f21e0c47f87ee9b5f07041a183f09b5b060c2ed8077078936ae258869295eb0f1c5c748e9920e23a457a45058e6e141439f4da988d21c6a6d3c4b10a21231e47188c6920b24143a64d9180a604b2461c6890b41209e47b88268f73241c46147ad9b261bf404087b91202))) (q (ReplayFast.packedGroup 6 0x395420c882b0f1537864128b7905ee07cc7288de0905714cc06788e6883314c420c854a85570e341558e890bd23a3c4158d309d1f15ec1558e890bde17a41e68e850eea07bc749882b905623f47474e9383ce0e341e682f70af6386c18880cf1d2220cc1b8836f02760adc3f188050dee0982748cb6d1d1f1d3452a4e8d8a963a2e209864a9d1315ec7428d369d0f2df43064e85922e209c7158e1b05ee2c0c48e879f122a207c5b683cd071a205c1f7837106de34c418882db039a033c3a4813b131e1f843f1878b100a39f413042ab85ee15ec4cf896713f60f341c682ab0e9a1dd43bb88f30bde17b4412881f1c360c441b8836f019e2d92741c9171a6d3a0630c8a509cff31541304e7d8a621894406448f84d61a3a155c91d0f3e245440f8917104e0e341e689671256267c2bd8d31102e123c1554e7b8a5a15b240bc38d09a706e41f8448f872a0bdc14083cd06dd0aae48b88271c3624743cf8915103e0bdc1e6838d05560fbc1b8836f1a620c4403f80ad039a04ec3f087e30fe21e2c40b879303f2107417385b9091e1ab428f84d29c6b16f471a4e798a5a203270dc2f7072e375606b8310855724743cf8915103e245c41382f7079a0e341b8836f06220fbc056813b055637526a8cd4d1aa2386c5414e77803a00640234e758622057c1b84e738cfe13143424e1b94fe27f42bd8e1a9ce31f7c400826106ea02b409d4e6f8d96192a72dc04b08e1386e1a489cb13260f3470787750eee13f42f78e649aa30d846a8895d13a227fc5258a810b960d243b587671a9e0e2c1528e6914de1b1c72d83bc9aa3354470d8a469cdb1ab428f871a9cd71864351867e9c3727c41a48977135e386c2f785ed1ccb1d2c730c8f311fa209440f879f1cbb0bdc1e6838d1cb9354673083411cc2172c3b58767054a0e2c44083611cca34dc2ee8d510b3a166c036808713922a147348563137a1b1c5eb4e6983e62bbc6984e6783e618ea732c57b1c1d39864fd8e61122e398e6e88b669cc3172c44089a11a9e177469b4e5f881229ea707c91d0f3e245440f8917104e0bdc1e6838d1c1d227e033889f0b8d2d9615b8b649cbb0c441b883ef1b5e0fc4056815d05b6036c3e387ba9a9f1dac6a787669c370bdc2bd83cd071a0d0470d87769cb705d40bf85a10ac639662838bd69caf1bfc3ba481b9036247272ac5bd0b721e22729c3491c570bdc7154e518626393e3a085470c6d10263768d1485b3079c0f78c3c8527102448a8821123a2ff43138493092e19cc3c387850f562a4c1ca81ef05b20a4a726c5211a39392e29885330f0939262dc8e2e991f14bc2d38c8e9c8f0f34722c6f70ee9390e29e878a96bb0f341a78b5c9c831aec03388d09c7f098440287c892231a6429089109c7b1b946484e3b8c4a38e629d88309c6f086410b8a949c6b06fc3074e338f6e214a718c5a91c5f146c3064e2d85ca0fba715c3951bfb07bc1874dfb85ca23b26e7cacd123234525fcc6c717f235143b34bf98dba1da415082990c961a3c34984350a122fe26e6c8690f5535366e38d4d0c52373c6e68a4914c6284c4c9895714ae2a0c2d382f71a6e37a629689171236220c5e68dfb101937363148dc71b9a2a044ad899713fe29645258a651bfa28526e6cdc71bd229544f98dcd140d37a66e38de897b32f644784e29915218326f4cde91422282470c8d17141a1b8c7144de985ee37a451f8a610a5a1d2447988f110622f2458e856b0c9e1dca6f4c2f70c5234dc29a89171236220c5e68b6d101a22a42b587490082254c52385a71bd138a6363868d0ece1da456981830bad389e3c787d29c4b2be43b94e23972236bc710c79f1239387e30f8d129c3b0b941a083ee9c37245c48a891d104e207c3cf8e0f86220dc46d783f102ba02b40c4813b01b61f1c3f04af78c3e1bdc57b4dcf9a9a371c6e78a63142629fc52b89fd150614d417b83490e9a23cc4788831163a383a6e7cdcf178f28545088a071ba22f1a70cc6f71a2d373e6e382f71b9e2a044ff8a5914ca0d2429a874d11e623c44128831179215ac61381e50c3e29dc36384550c96385e21d8a3a9c2b191c32486970da210ec53e8e1394760b9462c4dcf9b8e373c52a8dcd13e5384637b8a509b9f371c6e789fb1bcf2e3469b4dcf9b8e373c69b891716da379c7058a609bcf245c5b68e0b123a1e7c6f3881f104a0bdc2a08953131e0f341a0838d1b5e0c441b8836f1a620fbc0998137039a07bc16d80db0f861ffc3c2862504c1383e1a487730e821d344788bc90c9e15aa6e7c2f71b9e27ec4fa85351c1320c45f14dcf85ee379c41885351b9a29826a6cdc71a9a282c5378dcf14d5380e30f8a669bc71bdc5334dcf93ee37366e68e0a9a9b0d846e78dc71a9a284c4fe8b63150535366e38e091b8e378c50a89eb125e25ac4d18a11141214d46a687491a2e23cc478882110622f2458e82fd05fe15ac2b6877709f6065c1e9836b0f761644201878a9bc7371c30b8e031bc538361ea83d3154d380e17b8535196223c47018a811c1627fa701c2f70a6a380a705c3490e952f1e3a583cd178e23c2704ca5913e62d8c5034e0581b61e3c3e447bf83e20e3c16f82570f7d35364d1896b134a24bc49885350e86186c30e8619141a0f345c88917122a246448d8bcd103e208447088a90ad638142d28d4d1a8a1624306858b037e) (q (ReplayFast.packedGroup 6 0x162f4800513e520162688788800b17b42f788050bd229544d985b90b7a17bc2bd82f706923ad470588f3104a207c58287ab0fba0f3422b8005027632ca22bc3491c1623cc41284569853079c1894b298d8e192a15bc2f7072e30a2003c00713f627c469b89671256267c17b85ef0bda0f343ba8dd1071a20ac3a688f3164e209440f8c271c360dbc0e68281056e3a92003cd370bde17b40038805935e25dc52383491cc9001e1e68007013e026c4e386151706382a003c0070bd20d0474840078bd2001c7778a54800f212441985ed0bde15ec17b838d06820fbc1b7837105b60b7c003898f15261f7c09d8eaf16523ab2003c57b1056382c09d88f90fc62b3440287b1000e00fc73f4eef86921d345678e1a9d6b0d2475a4eed91f22b3432c4eeb87361d64142836e9dd30f541e98a929dcf0f34771400980123b9c48b8b6d0e922842773c0091dce2852760c5731d813b9e69b8ee58bd2281a155cc6f0556245226ac4d50a553b8e1c98c6a9dbb269400c801d003621f276dc1f10d6e2b8a75dc5bb1a3d3ace47982ab96762d22004c2ab00123b6c4ff8ebb1b7e3aca76dc00905563b6c76e4dcb9b96240a76dc3411db5360e2dd8d829db700241558edb1dbb27d41e68edc9db7002415583cd1dba250c4db8edb1dc31d2c5304edf82fa04b276ec5ab0bc633bc5e987769d4f12fc3064009801227fc7538ebb86922a02753cea7001227fc2bd82ab1dba062454040b3832202cc09d418995de062433dcc1f19dd06261cc82f7062203147158a4b1cd229bc33d89cf12b616942df8b670ac61ebc419843b0f8e0dc43a68a3b1d7602b447d81910312036c5b9804b02313b76753800913fe0aac5b28a809d8b11542374e758336179c5494b65983e0e646778d930eb216942df8aef0732292c7348a6f05ee2d9c41989cf132e256c6988e2b0622079c3d787b3018a1f1c4038563082610ec3a68a3b11e623e44328b6501b63afc025846d080e10144184b65815a02c41ba8831056a3b32585caef0621002675382ab079a002474e8777122e2db43a489fa923f006c437400986820022417c01b1141002633d80089017207c1b8467b85ee0e6473a40098af60bdc1cc891f1212240c3eb8827105e2c745818d311c560c441b8836f17221dd43bb81e7015a0adc2f7813b0fc21f8c3e387d1100a036c08082610cf62034405800916ca026c04c8118923f15ec17b839919de1d642d285bf16163b1448f8777122e245448d87d7104e207c4548b031a620c441b8836f0f121eac3c981e7015a3aec43b87ff0f9201ec03e81910312036c130869b0c2604640258522923f17a449f8edb123e1d344c74e759b2624244818827105e39d25b2c5ed0bde0bdc1cc891f1212240c413882f163a0c441b8836f0eea031c5b2491f8bda17bc17b839919de1d642df8b0b0f121ecc54988cf123e1dd448b8915104e207c75d8370923f0bdc1cc86ff056e1bd41b786b91066209c48f4b0b85ee2c2a700ce0101b53b6e17b839911e623c459d8825103e2c746778d9306e21ddc2df85ef1d7538be2df8e2e9db315c42b580b701fd3b5e05585390ad93b5600580da9da71bdc5394ed18a2e184a767c5e914a93b3633a82609d97074c1ba4ec988761932763c55f148d3b1617b8399138e26bc73489bb0132027c3a688f311f220944328311018a158c209843b1d8711c44d54ec18876156a75fcd311c56079c5554ebd8a7202cc2b64ebb85ee38ac1888793015a3ae63f1813a9d6b2bbc7294ea785563a9c4ff83411d693ade0c6860e9d6b16ec759ccef12122db4758c74d15013a9e15583cd1d4d2c2e71582851616208a753c2f7073216ec6778903105e2c741b8836f0eea1ddc15b85ed0bde3a742bd8ea69d5f0bdc70d8311019e04ea753c5bb19de2424413888305ee0e645a18ea70692263c4e38a930fbe3ab409d80d7062a15340f38d4c9d5b14cc067854c9d4f16ec677890911062d0c48688a912062c745b6882705ee0e643a68d311c3638ac188898f138e079c0678ea696b317ec5ac4bcf8bf62f3c5cf4ea79d4a3a1e2f68e869d4b1edc7528a9285570aac50a8ea71421223e44789169d571bb45074ea98ed61da436e8abc9d4f0f343a488f1163a2e4450340cd8f6e2a4c72a8d4d11ce152c212841d0f5603343c34ea58f5610643c34ea38c3a186c3c34ea18bd239ea6a8ce551832353629885330f0d2cc63db8a930f761e2c3d58e550831115e5988c26855735441558d4c846b035c06787ab0f5e1e143d38217009e08d2155c2ab08ad389e2968a5888af27fc54089cf132e256c17b857b06921d3447988fd164e209440f879f1c3638ac1c68c270622079c0678e9b08ae205c09d837088af0d243a688f3104a0bdc4e7899712b60e3418880d5019e309c0f38e2b1c3623c45e483c907963a2452c85e70a5a15b42b580ff08ae389a74dc7e10fc61e2c3c985b908310aae1558e9b1ba227ea74fcb8d0eed3a762f489f29d370d041554e998132027411b4e97825e167274ac4230a961d045724e9385620aec1194e898e9a23cc5938e8896631d344788b1d0eee17b42f7877511e6209470d881f164e079c01682f71d2607bc0168e5516613a4e4158e930a62152c200c40110613a4e3c7878b0fc61eec09d82b706ed3a3e3db8a930f56395421285509d131edc3dd8a930f56) (ReplayFast.packedGroup 6 0x36a637686170d563d3c3b98917123222c44708da90c653d3e22a89b30dda1aac7a9871d1e9e2e744568ac3163a242c3ba83e10eb13d4e02086ed0c2e1aac46f88dd11b622c459d8b1d15c618cc5ce87570eb21dd4146842102de22dc7a8c7891e993d3e02086ed0c2e1aac38d871d0a3a11a431988ad15862c7448587750eae1d6445b8f4d02de0a243c448b78dda1aac15c82af172622dc38e4f4d89f23d2e0cd8a92889b14dc226856e9e930bec1884ab58c3e2ad27a3c01b003a01122fbc5f7173d3d1629a8f449cd30d247344f458be630422fdc5fb173d3d0e209855a9d87027c04c8ec29e8314bc2c54f3f817a03ca79ec0c516153cee79b836e9cc7398c4844f3981aa3054567cacf06213cde0e6828104c107460e881f88f3b14b43ce4b69922a2da279ac26105521c3a738c52d019e39c2799c903103a16225ecc74b0a5a2f62798c8870e8d3cbe15283bc88e711cc20684409e5b30cc795cba119113ca620980c50a9d3c9e470871a9e07027c7814f2587a63c8e37a8774968b1b6c5a24f219d3207cc4dd4f1f883e11aa78ec6c7006a00dc3254f1b808200f42b74f198dce1dd278bc06710f12ace55987aa9e2b16bc2a54f1388aa3c4632987410ad53c3e1a68ee69e1b16fc35887569ddf17041ce875a9dcb229c5b88e2f0f553ad61cd8eaf8d661d6262ecb930d5631745714e9b882e1e1a746c28f0eb13a2e35487589ce303fc2b64e538b4a3202713c34d1c1707041fa4cd78d5e1c725e3c623042e19525b2c40f09ae110233dc59d1b1a158a003c007178d00267728a14800f001400380088313335c308400793fe2a041a4867b0692001c2d58b650311381622a846a9bc314b460840cb8382036a004c00513fe273c4cb895b15020d240658a4b1c1623cc0048de114dd1456306818f0c2900260028a8313fe2a040658e0b11fa1e7c4798825164e292c75a834900123c341c68c270a2a381270ace271495381652581e50da2389c7464515939e265c4ad86071caa0fc41e48e7514b1115e28f84cf0e350b660f28e8a801300144ff8a811c1623ec45488f3103e209459388f11496273c4cb895b00121e0436884570b4a183c30681b905ee0d241c68311019e3bbc75a8c2703ce3a6c0f282d888af292c4ad82f706920e3418880cf1dde273c75a8997184e079c74d81e50da20d843b68d411c0a29dc22b860f0c1a06e416cce8d184e079c1c68eef1d6a0d2417b852f05b23abc28a837107923a22702c64b0c8e1c9432e8a8b087d2d9e297854a88af16e42a287af19620d1e312878a819700144ff8a8106922a0c0048f0d071a39a4537874b11e623e441288e1068e2d9c4f485dd071a0bdc1a488250622031461381e703ca394c40f86d10a8227444e7899712b625741b08dc714b215ec2e584570b3616742b1876d0ae6123426b812f02ea104c51d80790532385453b83711c0a0f240658e750f0e113429b8625081538564e8895d15721c9470a4e05825e17ac1b08371079239d43e28e7101b619b40548bd70122054a5b3c38d05ee27fc5408349062203141b0810d0bba371c2e584570ac6101e21d8578868f00144ff8a81150615044cb895b068e2d9c5328a59071a0d2417b8bef0a6a23cc4788cb1104a20845e48c2706223bcc2b581e71dae101c7024b67871a0d2417b8b67114e27a42a0899712b629645f788f311e220945e48c270622079c0628ed71d9a15cc51d889f01b61f0c3c28ebf889a3c1a44fc1bf02da183a1a3c349071a39a453789cf132e256c17b8c151956070475a88f311f223c447d88fd104a21945e48b7311521e7c6138311056e184c1f888ed018a031c26483c9079608c444f8ebf068e046429d87cf1526350c0804f0d8f02002270bc5351be9227e2d28541139e256c44f84cd0992158c72d8e169d9b172c2af41d983b23b32785c5bb1afd343e38084531a1e2e7a784c43b0ac13c1e29b856a85c30b84359871c9e0b1ac438d4f03813a1c7a6e0c09f1b813c06094812b02f2070a77ec52d0ad53bde290871e9d2320744514e2b88aa295a1a3c347056e38ac3c44e1d871a3872742ce910b35001600480050ea61dfa72ec65d1c7f1afc3224e0f8f0e3ba2003c5bb0cf500160028b8d13f60d0400342938c9623ac34940079c1e00240028b8d148e271c4c7895314fe27ec48a8821122e209c17b8e1b1c7e001c530852f0b4e20c42c4858b091a04dc09a829316c629cc53586c70d261a3447586470e4a1e0271fc0051c1e2e344fd8a470af63a12707c0051c1e3bdc4fd8a611dfa0d044e3898f0a8224743cf8915103e245c605882705ee38ac1e6838d102e39741b8836f07de34c4188807f026604dc0f3822b01b6315471f4ef38b5a3bca77fca730c3229aa77ec91d0f3e3bee1e68ef9871a36ba77bcb8d0009383e0028b8d0a8215ec4fd83411c1d3bd628e869d0e353bce099858a800b001469b4ef18dee29d2752c04b08d93a460d485a09cff184c264860e9cc312343464d8d82e602fc0794005800a3b3a4dbc6ed14bd115e2e588810ab6157c2ce859b018a05cc05f8153081e135c188809101060e2c25b8a9b0ed9001600285e91d3a26cc22b497f85ee363222bc5e912f60d2470585ed0bde15047304005800a34dc003c5e312fe26dc4fa8a3f14c20f3422b4005800e001469b4e658d8e1db26c6c3971b19)))) (q (q (ReplayFast.packedGroup 6 0x35411a4ab38b0a25240f989251242009c2118ae51d2a399c3a087430c3a186c268854f1baa37f45594fa38b0a1c4c3339019002e005400988a10ea223c45e488f9159a047c49e8fa3203a03e4810895c9f471c4c47c8acd0b0a25240388031006a3e8c80d8244925316ec7f18745183106ce01980310bd2306c750860f036624a2816c6170ca940ae1e88aa6a04f17cc3bb411f802e004c00a88a1023e21ec300887d006e00cc4a0902711563f3c42885df2053314c6555027a0321d344798b3b1fc940961d18daf17c22122811c5350bbe15b208fc06f006600c40cf858512921d244788bc911f22b3447988250c2e005400980170c0221f480c8925124200cc01880270ae624e44a084551a76194c10a82bb023e049407c844d1a9615bc2ef85eb0bce14e442887bb1f9e1e2c45583a3201d047e037811f0386068419e50219d42250280fc5bb191940664aa833f006600d480c501d8b0a252419e901b842a2e4c4ae5019868a24c61928930a02f1884311878aa02b166c809c50f0d193f0e0c6818f0eed3e8e16282f28b0b16144aa4f1d8dca0b941d18d5c929b2cec4234585806e00d46c38017002a004c2c2886f1f861d2c47c88e111e62cec809802505ca253438e86e5112e3c747d1494d802e0054009858510de404c01282e51f8600cc01a838b064e21f41d1874b115623e478e88e11299404e00b8015002616144378fc3006e00cc01a864b0d2e1b44455874b11e62cec3ac8a9707160c9c498501185f620c27e1c33f06923f0a805c71d1fa32f8446f494d929a1b9438e4585802a004c00b8fd110fa0d142c24fd1806600d43fbc3570649161600b8013002a00cc01a874d11e623e447887b9159a402c1c5832710fa0e8c1cf83a1071a22ac78e894d0c3e1fdc01286e50b0a19523fbc6d11fa1161600b8013002a253430f8b1d124a009c32990130fee003c0ea81d30cfe39cc3428cb10d2e1eac2798fd110d2009424d858516be25723fbc22920221fdc10e501385721dd44ae5011924a009c40087891ec639ca805c037006a361c805500d85724032807c1d503960c3a404c8090439403615683eea0171d3447c8acd11c223cc3dc8825002e004c00a8229124a00c401380352016009448288ab1e3a2534372861f162a1c7433e867f0caa0b5c16e82e303a6085410e8245161a12fc1ad835710061ebc43d887d056e3d8a805c017002a004c7e886d1120a22aa804c6170c65401e30a84ef0a45401622a85228e331c641fb500387660c9a800c5b10eb53ffe29785b10a9937f61cf8dfc9ffb0a1c1f74fb380c20e8418883f702da3ecc1734ffb87160e0a7fcc3a1037e3f9a7fbc5bb18113fd660488aa9fe709cc1c44ff18fe207e27f7c4f90ca533b62dd8cec85930b243474fed8e061df27f5c3a307dd3fa613c83869bab0e846ea4fe78e9a2dac1f84fe3874603542dd8fe29fcb3ea46044fe38622209c4848c089fc31aac3ae4fdf9a9a2a4a7eec38b19e13f6e37e87b69fb3214c3d1804f01aa109a7ebc6b51cce3f5626687569fa702b409c4eaf87523aba28ec51d154d325664a856e9fa300dc01a865f0c993f3e01b80331f9b172c2b14fcb8bc61ddc7e4c58b078e04bc1c148398f2620e27e3c3fd09353f1665283829d6f17ac75b4fc38c0224c240bc3cb102d363e1ea8d8e9e730d2c79c4fc187ea059c1f744c9898e13246464fbf9f7a0fc40b4816518fd3ef60b7816b18fd3eee47d88a911f2238438f83e90c291bce37985ed0ee53ee60f68d4c9f6f1bb43bd4fb587261d627d9c5210c293ec65f287589f5f07d47d6c39f061d3eae139868e9f53005c00a80130b4a16ec44088ca9f4f14d4546462b96761d5c59388310c56152a7d2c34903e6186463d4fa38eb222aa7d0c74911413e7e0f98c7a9f3b06bc0d483849f37177473d41b381f206cc0924f9983820fc44248b6d18cd3e5e72587ef03ed3e5630d861d0f093e4e0388031006a092412682c305e53e461728f8f8dda35727c6c5bb19dd067e0968129033e070a3d0c52d0f413e2e360868c9f13195c07e8e369f0f035c7c2c425083a2aaa7c1ccb112053e0628385a09eff068c0e14f7d8d6e0e943ae4c7183ea31c27bdc6cb0d9201e27bcc0ef0645224644886569eef116c22e8a949eeb0ee41dd807895cf1da43b383b907762b9a5edc7690ece191c0c18bda9ee70ed41db8d4500f2138c3b34f71906222327b3c38907020a847b34f6f952e2a0a7b6c1490b413dae4848758809310340244f6985ce0fda7b3c17507893d961c1829907112c5638d8b150e953d8e15981d304bd3d8610586469ebf0e8c1a081f31eb53d761d381bb07ed3d6e45888271eb318d47abc743061d3d5626084269ea7082c36586c906420c940bf80789ea3187417c880c955307b45544da98752317635b8758916f187417c883087c31aac30b86ed18ba1dd445b86531172302c59d88df0eb20f8438e48b78dda31743ba88b70ee6185c3558da911be23744588b6d16762b8c3198b9d0eae1d64266816f051a3d3c3a489c69e9f01047a84da98dda31743b984f91b5201043ba88b70336185c3558f030e361f044308f4f0c662b0c48586050ead3d3e27c83fb0bd2117a62ec6ed0c2e1aac48b8915123222c46058b3b11c22b8c3198b9d172631743ab87591e060a340e584cd02de1ecc3f98a9703ed) (q (ReplayFast.packedGroup 6 0xe0c1c48183053201e27c4cae917923c442b585710e021d0429b85391f113c465748bc91e2140fe407891aa07b13940c180789c8714ec7214ea3904216247a0877709ee064c056815f057a1ec43dd8a930fc61e2c751813905fa20c281dc5e30e9223cc47888fb1a2e2f744108b1d115210942118f410eee3a1c3068193057a2a7281cc3b50ed137c62c885890326058c6f850378ed61d9c1db8afea06b2a6c1dd876aa067158c3218326a06322c44138f570c6d313e35a8c4ea05f38bc306860f0a2e059c5535029983e1d6c810c6071fcd40763ba8b251f860ac4549501b805e00b431d5019924e266c3d94fe580ce234435c4fd98e962b446194f819f0216727e7c0d71c6a2ea463f484f893a213c3f14fa9933a006c00e801910f53e8e28f85b9107d3e860bf80f29f2711f45fa4f0787f63c1a573c76d07160fda009c01315cd3dce0098f729eeb004c7ba4f4780263d1a5a2c01316893dee0098f7a9b37004c6cd4f5380263d4a5edc01317b5353e0098d4e9d53004c7544e77802639da6dec0131b792fe60098bf89b6f004c6db4dc38026370a045c013011525d600989749b6b004c6da49138026244a044c013011101160098044811b004c04640478026011a6a2c0131a892e8e0098ba29aaf004c6ab4d9d802636725fdc01317f52bfe0098afe957b004c55e4add80262b7203cc01300f12ae60098ab89537004c54d4abb80262aea6a8c0d50382005c11a811b1aa23d2e3d280509d27060c0bb838495432a845fb47f98c3e11543fc8cd49ccf17cc3b94ddb8c3238226b3c57301e534ce4798b792011349e26b84b498a70d141884ba586a23e62559c17502a52aa65c68b9092bb245c5b68fa092a30a5c13b494988462f724a0c5f31a4d24f636c8768924b13bc7a549218a5e178c57b48818a5e376a428c5fd07a21dea41fc5e90c1918061d1875c8b0b109420e8aa88063185c0198031023e1612018cae311c600c22c2ce37152608cc1458788823f0864749865480df03f42b6818f022900ce0f8803183d22aaa013c5f316bd005e0f682f90625005616f88ec802701bc80c85851292005c00a8013006208a41ad8357114221ec43e874911e623ec593882516e600cc49e80d5046a047c1898013002e0054037803106ae21f4450835b10f600cc49e858512924064114874911e62c9c47d8b73104a035411a811f1baa2de430b81ed004e3f6431940278b0a25244928027084a108c3c487a500a22e9208fc0d50b0a252449280270e8a153c2128423083a047c3d187ab00a206ec08d4235873e07d418b403788aa00d629a85df0ad500ce00b8015002623540098017002a00cc428806f00620d6c43d88a10bbe32ac2d288808067005c00a801300de00c4450874911e62cec1ab887d1f9e3f9445540319282005c00a801310de16144a48037006200cc2a0852d12a222843a488f311f223c447d8b7910ca2f24454823510f615dc0e08601112a00d42b58d670c2500d64a085e912b900ce0098017002a232c4a0886f00de40642c28949124a009c450874911e623c447d88fd16f22cec4128bc911521e7c55988511f9e22ac019810d06b221f40f98ccb07461ad435b8317061e364c17d8e008067005c00a8013114221bc0379019124a2484019803510f60d7c0e08fa90c2a0c9c6558b4909de0e2c2f485eb11da0fc416d883f07ad2ace00b80150026228401b80330a6a177c60888951a6615cc814887a92ab16946044951a0321ff447c875112a924c607e85f51cf508d62c28949002e0054009886f0c2e01bc80c8359114221f43a48f9f03e623cc5878ae5104a08d2496c2df03e208ca300c45508463a9211ac601099e107411a811f1ccd18062c2894903e62de44128ccb161e0c5c189829107421802399c52f0b4e2f72300c5851292249401384cf083a047c3d542c9844e0b44164431f98a61d6a0d9c5351261047e490802705f60be43c2406fa032005c00a8013114224b403780251f2621bc3a888f911c22b342c28949006e00c400b8015002625744a086ed1732115468e8449112a01c6289848480df01c403781b30c020ef408f41b38e66047e08f893d2032005c00a801311421d3447d88a911e22f244798b3b164e2504296895d006a00cc18f887d125a00dc0188ff70bd206cc455856b1822169422488950ed61db439684848e6724b400b80150026228408f893d203201c40378037006200d4300874d12ba25041e288f311e223ec2968b27179222a44a886e30dee225c360868f06f209cc55985e91d4215ac60880f90892225419e8485044e1ccc1264ab3802a004c00b860110fa047c49e87670b4a06ca4a8d019002e005400988a112731d344788b1d18c124c62f9856c925b00cc01a89312032005c00a801311421d4447c88650ffa23cc4128b2716f216144a4811f127a24840138fa312a22acc49686631272108c30b863315ca0a3c0f68fd9019e035406b901b0996134420c84710f0a1e8c026501b924a248401387890f561e947f1c785009a113c2364fd9904a2c9c4928921004e153c2a887451c9613446ea87aa956716144a489251242009c0f98ab319962c3c212841d1cce0bec17c87850f1608d418b839f07421eba11ac5851292107421281f3124a248401380d51fb208d414582369ccf16144a481f3124a248401383131bfa) (ReplayFast.packedGroup 6 0x184c3b987891f864202034c4130a82245c453873d137a257c0358923107e3e8c2f4852119123c1c4e084290d8e214c32580690f0a07241074241983a2734043808501063b744798b271836267464389c5191a104c2a088df0e7a26f4656806919d60902656cc1d139a1cf44de89a105ca1c7465686c70bb132b6371873d137a192c475868f0bb1321e4798b27191a104c29685410e7a26f436886450cba15d4656424191e62c9c6468413010e02140418edd183626742a0873d137a01a436386d11382321c4e240698e7a26f4322864b0cc209042ba8068990f23e4566907911e62c9c64684130a5a23e45668541014e02846568cd5190e15d283cc73d137a198483c4c1da1ca26c42dd875712122db460e50f7868a272287ac5bb19b943ce3cb888c96131d344798825161143c62358605182143be07790ed86ba0c92875c38b21d30d5c19050e787321d62872c9c91cbb1cf44de89b513a217a43a488f911e22b3458e89a518c226b437686f70876271472e89c0a1c72cec54b473d8e7a2742870c1df04212bce1d9876c907320e41d6448395e6120a86fc5730abd43760778562a1b709d434750d987163ec27afc3a31ebe3daa6c4cb2716f2362286bc3f107ee0abc17350d5884e214c3fa821c9b1336242a550d390421622868c3a50eb1433e30e81cb0c6930be617821ca19b186434c8c7ca19717b45cf50c98e061dd415c902c98bb0e6c62e50c583ca1fb63a487ed11e534ce6998748a16f2de43195005804203ca496cce50ee91cf64e4874911f622a44788bc9163a23e43fe90b70dc61bdc4e086ed138a1cf4381870112be025c4da85e904a243144968613200a04342bc84670a4621d486387b6a00b26d42f489c90e9223ec45490b70e021c0c37689c50dc61bdc4e0873d11f21ff44788bc904a243144968613163a4014863c3d1172140164af80970f761f043e88879200a3b62496c95f012e248c0df81c103721eec3db87d10f563b643288455135a198c4d0834f125943163a488fb115223c45e4895f012e39fc0e081b9133a1eec3e88ed908aa26b42b989b10a5a16e4861c42517b94306145829107ed42fe26884cb0c2942f614482e69da317b476850bb8bde42e61e88776a16f27246b789b492530d0c49450b58bc61dca859c6a10c3230d431a90b18716079419050af83ba0842856c6af0f5542ae48c8774a153245c5e68e7a8e7b029c052873d0e721b043bf50a78d821d9a564c697159142960b483f0a1472fc417350a184ee41f284fc777213b065c2b6509b874e107e2e2875a825b170c20f854a80d3028c0508069025a04ac05e80f699fb0b7467e50998d660b8c38e50978a5a2f72656c8f1179223cc59380a3014232b463f856f018a03e409350958c8a192c120866aa1270d3c3a750918c5610a2847d01d07e142361d286b31209422e07e85fd0ad92d665e48b1d16b142261e787030ee9421e27784fd0e3542163738d14a10712cc2cd50818dea2a4a83fc617182d33ae3638ceaa0fb1c3c347507b8c3e19fa83ccbf7135941de3768b8e8e331c64309507585160fba839c357048941c63a48ad10c6d15562e58554a0df3acc3a4506d82a20e1a5f3cbe70a9941ae3508634a0d31f1c06c506785ee0e6418850658d6a1d5a6cbc82516760eac6cb831695231d242dd8a909e2f3c5c291506190ee148a603c6ab180d417e2dd8d28a0bb1e7c6fd4d298d3634a27a1c5b10ead344e2968d129bcb17a43cc4d0787160c5a4a6c94d07e1331e0a885a0985334f42dd88dd167633ea542c5351bca409a4b1c2f918510c063c7830084a3029c05085e90e9223e44788acd163a2f2412889a5135a258c4d8852d0ad61124244865d16be27124d2cbc9163a257c05380a5012e248c22a8c110ae23c443a085390a6e1b8c37686f70e021ddc32b89c51382065c35f8e371a0e1ce2128c9bd134a1694128905d1399258e4b1865d0876271465686ed1e2126962f489bd0e9223c45e488f9159a23cc4128b2716f2021c04186030c2e028c0508085150a267482f89a50abe03140778edd198e03e4095833f002e418465684130c6e07cc1ad89a0998f1d244788bc911e62de430b80a7014a15c46648cad0dc61bb42098cc71389269630b8f430c6e269430b81ed03e626848308455135a258c3318780a0c32f2458e895f012e248c2b585710cae3c4429c853705761c045c8878b032e1eea542c9bd0e9223c45e488f3164e020c043860320be157c7a1810d0e9223ec45488f1163a23cc5bc8b6d0c2e257c04b80850106248c04386330c6e1a5c147906113722a144e68c6107c22dc435a85fb17221c0c033878910f22a4c0cb8fc31a96418e2918612950b01ac036876d0b3a2a141d98d8ca0c31d244788bc9163a23cc30b895f012e248c29a90270366345c418856b057a03f407d81cf1eed417e0428083010e26c4296856b195a104c1e0854b0b4e166c4dc505d8bd2257c04b89230e9223cc47888fb16da2cec58e88a916e21d5c63085fb17221adc35a87031d6e2a9a82dc5e9195526964d2905981de157a024c4890092122a82bc6c908661a342868410a0ab0ecc1c050538d3219f2828c02101e9413e13a8692a0930c94190817f20914136190904b875e0ec403c5049854a01e2823c27307020b4c3475045855e3c8a821c7570eb61ac41ce87aaa083))) (q (q (ReplayFast.packedGroup 6 0x4c63d781310f7541ae30c906aa25701a47ba876922530a8c193482f80d2007441751278f0e1e2417c873c9ec301a41058f610c92138c8245125965a409a825c0692095448e7bc832522430a840c183c2a23f01a454d868ea23b01a403c8abd094e166a88dc069076e0ed41bd8079157a12ac2cf491f80d2007448f511980d23dd43688d589b4306bc6d0446f88a6145c23751178c2e41c288ac77b197240b2889c5c90b414446349868d059a09da66bc2e319ad443e034801b00320074435510d859609da87bc0690b9e17447ba8d9aa06b01a481a8766a0af2b3448c8bae895f008c2578278a077345c2d3852f0dda40ea4e8c1a513a1414e0f282a69fa706bc7aa4f9f82920e1a7c1c26d0d1d3dde5078a0b07c2284a7aac1a70b391fd60fb821d0fea1fba7a6c2e307dd3d1e7b187ff0f553ca62c78589032a3f4a78bc0e7018539de58c902c9cbb08548164e378356030a560c5bb0bd22b042968917122a246c4418bcd167622a46468c7f0ad61d5c3ad883f084a05ac22e86b71e2d135627f84d48207040c0444dfd817204e26d9c24f0cfd338668a8bd31f69335641889150ef932de6708c0e995b0a841c04ca98f561ffc12f4c8198e228525e2c4550dee2f12638c6f7141931966e58fb498933e0c3ab4c1d943e07cc4f64beb80e6176a5c3ca230d56287a4e8c0c102a5273603480191e8d272629881ed155927162f5895093830f042d1859b02ee13842ed49bd83822fac60c49b581aa0d0c62449b182fe0f12244c0690036007400c88aa890f121c24484dd088926b6168808580d202124d4c229000d0016181800493430d3c654499d8d4a31c2386c06902e601e2385c70b01261c32019c02d00651616016858492bf01047bb4951807e38da492c4a120ad248e1a48f9e906b1864829473d868237f22aac50f1b65140630f8c6484a3027c492424180823d320ecc3fd1ea9029e14281d8814b077c4a840a3890e140424540a181c6030a043c069170d021600d8e76810716ec59f406d94922a0c7508a5680d301a44e8406b841e192a034c73d137a01b44d68069139219743308087010a15546e8874b11e22c743878251136901a604380850106155476e90f71392021c04280830aaa3b7403489b1196e26d466a8cad17de27144e088f1163a257a034c087010a020c2aa8edd1cba30744e6806d014602840358f2919021d1417b82fb0e9a23cc47c88f111fa2db459388250ffa2c745e4879f014a27141208317018a03544ce89b5014e04941ad89a1041e0b9411b823307ee0fbc027900d0372248c3d1854b106a01a41eb40a781f23a844e840a5814e029466a87390dc626a44e84c819e5230744e6873d137a44344e28cd50c8a104c3a688f3164e209464085a5191a26d2886c087010a020c2aa8edd1cba2cd4120c713183a27341c5874d0f0244243b58697048143961c590798f021daa794c74d11e22c7439e89bd0c8e32b44e08cd5138a257c4da4e718bd6065c73d4e5d939226d439e89bd03ca191c66a89c50e9a23c458e8cad1382257e63189d0924707242a28087010a020c2aa8edd019e257c49181b90c0e15ac73887cf08b61e1a640c087010a020c2aa8edd0e7a26f40f2864319011f6e3ed8888983b307434b8cb7136216ec04380850106155476e8c25139132de03689ad0e7a2ddc4de4c87904a34c2120cb6d0aaa169412089b4935331844da42518e7a26f403689ad0cba27142aa8c6304a2270423e8cad128915de21d85628aab15544e4857720f117664788b1d18c515de2aa833f00da26b439e89bd014a02841058661049915564e48b2d1392397405380a50aaa273460e869713a21dfc4da8c610dc632da2aac9c90e7a26f403689ad0aaa198432e87511342271447c82e511c215dc4e289d1221226d42f486ed07661de44d445778d2e32b42ec871c8aab26d44e489b100da26b405380a301421d3429688f311e22c9c5e489d104a217a475085770ad603e41ac8449090a3ca4092406d939226d42aa806d19aa029c05289d10efe1cec3718d6e934b2134549455593a201b44e48cd508ce1d244788b1d134a15543b683b313520f345c889b48aab27244da8555221926964e480850106021c76e8345134a26d2640cc81061d025e2f18de680db439404b806d0aaa2a7e3c0876690c717a422a846b1e22218a04bc9c513a21bb44e689c9138a307435986b113a2148454f8413012e248c3a48b8f11f22db41e78fbb10ca321c2e08f4f08d501b603689c1138a148454f84130ff226d2884c7810ed101b60428087153e43940368467221210fa886c57504a1442e6048edc956f06e455b51098e1e2a2a883ceef1c1944163ad860f0522440e7e1902ea203178c2d5860ca1ff2c9c64650fd8a422c5287dc30f062e43e617d80da953f1cf44de8a9f0c8a3354872c9c51392148465689c10d2e1b947e8cfd10e354206025834d046d339e29086e519ce2fda54fc9c9136a1cf44de90e5138a420454f8ae917ee27043258cad8e7a26f434b86c71959420687284670cd61cf44de820b2102021c0428083068a3b72840d0811369439639e89bd0cbe26d483c908193a2269639e89bd0bd21d4447c88f1159a269283cc34f134133ae2f4857115f22e42079c01f01e5335639e89bd0d2e1b44656cc1d1399321e48b86f3114e257c04b892316e2) (ReplayFast.packedGroup 6 0x2c748b38e4514e9459e3ba83351bc600b44c489bf130e20145064e0b81de413419f8e0b0ea12e865398a6b14fe39145d089889c1723c447e8b1d0f3e391470589e0a1572a0454187491f332b444c64b5b9bc61dd219ace0323a2378c8388ed286573584011801f078e472c32e86410cbe10fc03a807709ae137482790ab0bba143c8d08af30eda03dc1c5837903c6085419a832b22ce3e645ad8dd923a53e6654089e91ba23e628d0c0932391450e5408a832372292a855cd612396008c32e843f09ae413c03a8641003e0f1c8a1859f23520dfc1bd86e303c64714855517995022a0c8bc8a14a15708548d090ab159a469a8d0ca811506468452551cb9ac2008c22283c1088601dc26e86632395474e8ac8a72a39b473450a51d18eea245c4588b6d0c6e1d2453551c7a38e2a0a8e5c5a10b360dec28791caa39f41c453751cd950227fc53781f320e1472e049876d23930bc466f51c7950227fc5378cb5124628528e2c321064e0d6407a50579472415c53d51c3950617a452b51bf8bd2293a8deca7d0bd2294a8d3cc550cb228cc22a8a50a0af2a0c52b8a7520ae2fda701c6171c05442e8df8a589ac3358432091a70a0e442c2d0505fa0be29e28d3cd610c82469a8d7d1af14f62a0c53f8a5714ea17662ec8748a35f46bc8de905f0e9223cc4788b27163a2e448dfd01f1495417e539905f148d46f65228a79237316ec5ee51a78b3a442e1bf8337866e078a6b0cf8106fe0dec8dc85990046128c220814900f212c43b683c70826199c8d381fb054e0b5c6b091bd2216284a8dec969237a1d2447991bf16f226342f491b0a37b29f452985e9237946e68dc8f8106f61db40a4837f0826413c2cd85dd0cca10dc03c91b5078e17744b491bd0cce07ec15382d7048641346b08749237f23cc4788b79163a2d7c4c651bd94fa29c453486190eee2e8431951b988260f04827859b0b420dfc1bd876d0bba46d433385dd23660f1c8dc91c103ca46fc30b90712379470611081e2a37f29ac5378d01149d46f61f08a80a3770c84193835d01e946e653e89c314d2253c5298ac10eed46de30c9070a36b29ec5418a751e5a29b28d9ca411496290c7968a44a363293c5298c3314a146be51e8a5320be29428a1d1af0946450a8d7c59f06f61db28d6ca071422283c5068aa1140546ae2dd8c02a2f337443a588fd0f3e45e28d4c023087e135c26e84630a21469e0fe89c11f0210dc1bf8149209a01e412182a6a21729ec53a8a6d068a3f626b0ca1114e629ac53c8a7f07461b946b04d2d876e01e2021c075003a0064021817d02ee06040c191a711e62cec8858d2d208221aa8d3c9cd0e9a0cfc1918125234d442e0c181810b4a0cbc191910aa34f3ea460a8edca34b01e42558db49f3f412c7cf46798cf240b28d1c215044227fc73bce772125468650a822113fe0d248cfc3a30105467610c919b8df619528bbc01b22ed46663558c7ca32f108c5bc8b27187227265728ead0aa227242a5493d877224f28cacf8117ae168279ecf3d0ac5464e2e58ea90ece1b1c5a2817502fe46467c085a117ae158a60fc73b0e6a0b0414a865f05e12a6660f8a98a31f0d1460f518d8cbe3d828c5c2ff1961462642083d69c0f04cc7035187869e38b28c2c1a90712368414c8278a3071f7409c5181873236128bfc1c107462a6486b517d84460cf208ec563023a156a8bdc4b30d1945e61d183f0858b0b1439d51778032007444c51758a1e06bc169801aa2e71fc43d7517187162c4a8b7c4b3222136ce6d983809abb0b946ae516d803a006400d88d4820302ac080516b87160ca28b4c43d0ab52dd659d8d74822f0d4c025875116ea045a8b3c0570aea04a25c5cb8b0c213f6e37f8fda9e3f132478f4e1f8dee387a64ac52d192a1d22682c3b315e60c8c0758afe9a0317a42dd8d050eb634043a688f111f62c744548ccd999a2e42680c5e907be0fac6808b909a0b16ec2f48909120624345b68b1d115234128b2c5b10b1d458e398872b054d458629785a711cd40762ce859b029212ac03c48058746212448489171fd60fc454b8c09051640740b488049b330ed46cc515f86ae41228aec35113c145465fd915122b71da43b385d31ee9456637b879918a9455e1728e26a2ab07f419051538ed61d9c8a8c6d71ee9453e60f8b12a29b2f946c2427184e2006a577c34515de309a8a5c61f1bf14526110866aa28f0e1c0d38154a28b0f6400d51438eda45061db913f876a01e289ec76b0ece0edc5a2513b89262a9a6ddcb451b7544e61da8d44a0eb0a4483a4ffd851a3ff289bc269070144d658f8d14a2670dfc88651318e0e1c2400c503d8d1a1a4c1668707123d01a6034903ca08301a4820504980d24122826c069209940de0349036802701a40094f7380d23dca7bac0691ee92d160348b449ef701a47bd4d9b80d2366a7a9c0691ea52f6e0348bda9a9f01a46a74ea980d23aa26dec0691b792fe60348bf89b6f01a46db4dc380d2370a6dac0691b69006e034801a803301a400c401d80d200726a2c0691a892e8e0348ba29aaf01a46ab4d9d80d2367247ac06911e92fee0348bfa95ff01a457f4abd80d22af256ec06915b90156034805480f301a403c4ab980d22ae254dc06915352aee0348abaa25f07d45718291061d44b603485cd0b9201e26fcc2f71bf1448e1ac80ef2245)) (q (ReplayFast.packedGroup 6 0x4a2e207922ea513380c603cc0717c630c68f88c30a50f1d244798b3b0eb62e944f352858122069c5eb85a2980f29ac53f8c0714f13d5604383c108ca00847aa85a3246306bc918528394824a0684b8a6a916b22d4561888711f249fe3a48a47191a295293cc3c108ca49de010922f9eaa168a5adce0316b547ce5248a57212e29fa5adc7571212240c4588b1d241218cc5ad4c3196f22cec3ab8c309eab05dc0d38152810f0f1c043922f24f247cc32091f91eaa10d47e9927f24da49da93fd1f9158e40742ce808d04da0dec34782a70e521c3a7aad22f23e647e493c8087078e3d540d7926d24fe10bc4ae527f9eaa06bc91791f9010e0f1c92b868d0a1e007493e4f55a45e47cc8fc9279010e0f1c8418ac70b363d54046889924ae19744179077004949ce8258326a3e747cc7e9927924fe49cc936922f010e0f1c940842d24ef226404685dd24ed4a065b285a106fe1a4a93fcfd324f248bc0439083158e4074136868f1132022c04683c70dc62e3c41751f3a4f248bc04383c7078247cc663859b24fe1a34287801d12b949fe1698a8b011549f600c895ca4f70644553526b878e49aa920d257248210fa93cd2731fa60f7293bce9f105d49d62cd859d16ca475c8f35273a3f248ba567ca29142a1d2c17b8acea4e329ac540920fa41e29fa920c077222148e6169868ca45f48bc91c876d06f6465291cc087247248bc1e39241086a4654930815112bb22642ee895ca4df32e47225241810e48e4920922ea4d7228474f8898a4d31d24931d1e911e125764ae8776a483498492083c707b2498c93486610cba10bc935926d8032141c663526b914222640128dd1164549a62ee8413248e1d2447988f1164e2d5c932d10b1505498e32092610bba499c931843924c9498e92b8cc724c5499e2199265865e4132931c8991196235444b925b1129498656392350b3546065128a7314fe29e48c08a10954329dc51d8a7d1542296245fca73146e27ec52a89e50c3e1bdc22a88be96032a0451d89ff142a29644f48455182a012c580525da48e1d2447988f911e22cec40f8865159a2c7492e925f9c8a3a9651989f914a23a944f0525d945229dc5418a3b142a296417b83990eb2187c22a86530ce20dba614ca771506292c51d8c2914f9494651492511505492e5238a73249629fa8d5d1ab1505496e2968e1ea35729dc5258a81235629f292cca25135227ea92bc4d7081e10fa92aca8314fe29ec50989e706962c8a929c6ed1445494653b8a7d23022852927ca2514220bdc1b8524d854e01e2925ca37185229e2924cb6d10093a9622a8ea49d77292c75d8a28a48f2a045398a3714aa391422a8cb90a0149163ec8926a48729dc34d8a7ca48302445eb91f299670bdc659523f949628a453b8a59142a2a0417b83450c3e31e291ec00714512c165828932a477049c1af5239a45e021c8ca8151246a166c1bd876d243948de3bf873b0cc948d65eb840f011948c691883dc983b3074500520da41a2e82919ca6b14e629fc51b8bc594aa1a845e24d61922e22c45b687491ac148be7e983dd245e48c60498602a3fb47f469b522f81262f5c2cd522d88fa1992915c0c102153e960038a21143e289c51289ed14021a847d25229a44a337a913c35d0645489623d84dd0a55344e52a86f71a25488e5378a770c324732910c0190049487e45588a1112e21cc3a48ad1131147de8fb92090eee245c5b6874b1ac148761e3921b8826474a90ccab30ed9485e5408bed242b29bc53b8c3314f9475e05f91ee92d3380c82f874911e62de44b4505f948e29fc52a852d20bd25a659d8c3112d2475a618ca6d14ea30c453d521392d21d62908ca83196a48245478fb4a41f0f8453c520da156482e5c691faa4132634541520788f61374223520589ba1cea195c07500ee0f0a043c08706563f4c8a252038746282a8ffc201054d0b3e1d18904810f0cac7e9801b0596021c167864103c547f67108f0ea3e325a48ff8a6c859f47e404782cf0046007c8ca815323de01d48f38440859f0cac01191f123fa1904167801b029e06bc2cf8bd7095609d421f868f0cba1c3a167c2cf240309bc0f151fda3e20cac1e091fd035e45128ffca750d3229ea7ccca831f3247d28fec59f029e45128fad09313fd47c619591f10c8247d45eb91f9003606bc8fc8f55003547ee3bb87750dda46f28fcc2d305961a3a8fad1f523f606bc8fc51fb8b3e050c8fcc01b010e0b2c0f151f1804611141e091f300ea47c25d0cba1150147de4568ac3163a23e43bb8eb0a3eb47c48f9c1af034e167a8f8c01f02a616828f7c17302a50cae048832b23db024c1ee51eb800e289a8f4cb1d1c89315e52c8c571475479e23e855e976f0bdc5db47f98a421fe28f2ca07141a2fdc50151e3825204ac0bc80f6a3c3187c32a51df948a14b452951dda35e001c8edca1b0a5a28628ecc74914e5475e319875723ab16ec52051d38bba382a195cf8106fe0cac3208336a3a318dc8d451cb9c0646828d4ca67149e28c48d3c4550a01468631b8989141a07cc4fc432b9f020dec3b683c708260cac2ee8507209e382e8558e9f174135865398a6b131229fa195cd6106563e041bd81490046166c25184b10a1213fc220847d0cc601e4209876d078e157c3bf873b05ae0a748558ba11c16459e5d08dd11bb223cc4788b6d16f2) (ReplayFast.packedGroup 6 0x23e44788b6d16f2219458e8ec30eee1dcc6f190710c6600b41478ef11312261c5108a510bf62dc470651d394de29dc5419209151e303a8d8c59b18620f028b3c3cd143d445e5668c549ac344244e0847b0efe104c8558ba1186216946b0510996ca1104270859a9ac3156489687491ac223cc59d82d320a70f345134ba1944a0f345d04fe9879a28826d6c1f3142534e62e584649a5300640a94c318b3649d40488bd6866f22c45b6898923b10cd65358a41149e475484b432d8106290a169d28d0eb6303c69c42c58dda1bdc538408785a6021c19a8c31157a0ed47548781058a0b4c19b9167066a19040438c310ba210d421780210b4a0f1c209865f00ae070c9338575248e03dc6e8832d24be36b2619ca4714e629e452a8d2914fd30c619a808709c20b4c1628337086a008c2ed80730292060c5b4c3d91fd10f762d181770bb50cd616982c5066a0cde207869323f22a2c1bf85a3035e0cda19ac087066a0b4c1ee8abd076a44225adc8b516b629045228c3314852d6e45a91b12506425c5398c3314f10f7604383350b4a0f1c20991f11c062d6c6188a7b16d22a0a19cca412502293a19ac2c5081e0b4c0438339225a40940438339225a0b14216866905de104c169840f0b960f1c90e90ab0b460cd41bf837b20a50ce6162840f05a6021c1ee8abd06724096136869286730f741698087157a174427084470cc611fc23e9207058a103420785a508260ed41ec802107b6070c00e83c70ed21c9419783390a2204ac2ee80f50646488c74f8a4714aa284464e89e487bb0f744e04dad94962cbc52c4dab8a2200721eec2c5082606bc1ee91f915161c1c00e43dd878e474a162c2d3010e13842d283c71b5a172c89682c5250a0f7421d92312492482c6d543dd810e36b427082c5250a15641ee82d30826110423f902499eb29bc53e8cf5150540962e585cd078e0f6c0e19117065a4094905920f14d540965408a83142a40944f452858cbe198c220505b8bd229426d5ca7714fa2a046018a82858b0b146d68dab20b5459e0d79284a0b70b143334e819d02293a6d5c43b0cd50b160438dad0b961384169855922ce1904939843b225a17341ee85a508261dfc1628057078e0f6c0e1832d1602497c1368dab0d261a3c258913122da3ea482d88a0a4bf491c3a488f911e2219458e925e858b024c91282c4a52321cc83888a0a2cf021c270844108f611fc6d6912d0b9615642e683dd05a61694209877f058a445c1e383db03860cb48b3826d1b561a4c34784b1226245b48bb891f1f524a4445052558d261a3c25886e30eea45da8b3d1672155445e896904b24e6079414b8201070e05444399117114149265398a3714f2295453f8cfb19d22fda6d6c08707ba0b4c2328bf50c8211fc330865d1b5948c68fc826d235f1a3c34984b10e1d3e4e2aa8a7e9b5b11942708413235e3e4c8fc85531b593c761bf85a29b5b0f6c17a83391e3a176c6d681490302168c1c380c3096209d44508043091148be55e83b523bf1e0475451dd98124a6a8d7c4e124724a7c2ed4f93878e1e041978339209a3e4c88dcabd076a3aa27c9d1af0bb6417c8ef81811ba2376409488f324aa2c9c591910a9e3b2af488d826d054d155653989fb14f2284434d8f1c85a7021c8ee91f905a6008c9178555035e00726d3c50f0c05154e2c9868d0a1e1c3a1eec5531f250b4e8ee82d30c82021c91885590b9644b48fc92992492197c6d383dca54b318450d5249878e001c499896f134e289c51289ed145228041a492490e954a661978324a4631904270841317ea198432e85a5253248e43c09230a54728946778a10a46343dc2ed522f804212cc91751dda4624772950d299253f1e04009528b949214b452b51dd810e4774010928a9a5314b4694529d94863914525529b941e33ec506527f91062db493f4f31948e28945398a55142214b4646861f05ee3cc2943c90912062db458e87490eea2a0292eca49212e295a91cc18124714776169808723ba49742e58559087619041e3866b0fee356c9058aa0a4bb021c8ee82d30c82197c2e5843b00ae154c2ac85cd078e104c923928724ba4a140e1832ca50f172c2d283c722460c9c1c592869ab729cc53f8a3714f246046ad8d3ca3cb4794507529394ea28e452b8bf714f547761698641010e0f1c5fa86610cba4a4c8ee5299a4b24a5e00392959432476c5ee52938f02004c91f91fb122e24745b6879f1bb228944fd8a791c3a28428eec4e123ba06042ed527983c6022a8eec4e1078e104c8ee52779432292c0028a04a3bb176c8ee923983060c9a597cb2f19193d561ac8324866f143c00e42d39eaa021c1698593247234fa169cf55010e1384239927708fa11fc23d92790ab2172c896842d066e0b4c6d3c091011e4a3c387848e85a7369c16983dc9b5709ac6d5801a9b4f16948fc8da6866f44b42e585a50cc60cda906c007143e289460e9116866f48340d0928f065a09ac19b8201000e286c4eb8a2513da28a4948c5e913414a3e0d581a7018602226d3cda7091e122400c88a110e63484012528d9692287a7aad2311ea948361ee877f058b0b4c1624f55810e3d542e583c7082648347aa928d08f6021c20985cb225a156485583c70efe3582946c08724ef13845b29277088135866b0873b053a0a7c17783271f4935863718d610ee9))))) (q (q (q (ReplayFast.packedGroup 6 0x1dfc80986e30e52301c4318eeca027307c3474c079d0a1b8c3458c071ddb16742ee8eed1742245c5e68c0b16da1d2451b8f1314a93bb654089ff0e920d3c91688f0980f0efc0ba814d1b7a022495681e301de085455f8ba1122e24745b6879f0e9228944fd8a7f1e1e27925d0cd1525492afe5408a3b14b21d2422a8eec84e3049c060865d24ae490434686930e0e3a141384863a506050c345924c84cf12c480a40c1957e099c0938641010e104c3358ba121d210f443185570182301c3018d298962404a603c091011e068c0d681a90e1e030c0c291a2818316742cd84b1180e15e41ad80c1214201cc69440c184460cf406080451b72373a6b7c5e91435218e2af80c5253212c4932859d0bba35bc51b8a8114f2295429086ed10c535be3a488f1163a35bc5138d37150535be6b7906724160f341a28a00a0cf0d1450a4d6f8e9223cc41288f1245a419c6b7920aa0cf28a48338a14a4cb301c8eb519fa21e34dc8bb4abf84ce049c32084130876198455f800724ee47ac92c8dd1233e280255fc321067e46e45408ecf157d48b65bd8a59147611547884ba1a4ae10fc920868d0d26154c03a801f1742024438751f78b3a030c2ee80f90ee615b452c507d8d1e26b493c870e84cf0efc19581270c8247dc21f866b0fee4a640bf80e909620f0c14c826720f947de209843b0cc246e45128a7f1502291c53c83cd0dda16ec9438ca4a3731d244798b2724ca1d244788b1d237247ec1a783cd13d92afe8dc8a2514fe29545238d37157e407a8dcc75111e22c748fd83cd144e28646808a1aa3670dd48cac36f032604ea8bec71f05161c6a130c37506e20ad41304b03960624ba893d12715253e66417801b091246e4465427780e6051c04582769d9b16ec51e4d39a2e607da220cbe902da2f72093c4411a72049c54f4d6f879a494a695c0bd00891c660e0871899eb0d5c8be4ba182a609c4287859e970f29044bececd1491154e34682cd0d2511065d081270826199423e84411f3225f4048808f0e1e33d44ba92711ade17742a9855f01d22e1a67ac4370bba104c247855300f249c46b7855f01e22e1e3a488f311e22de459d8b1d19ea34dc5008b87152d25f60938ba1088225f430184b10d1933d6537861719e9099e1338d2b0115428600d90a09f33119422283c100ea01dc8fb495997da2562695c21f03c5260611182d492b30064244801b10e634ac0124441824e2e842208665138210dc23e89810b4a15648968f9924e225646b7ca7b14ae2a0c3768d6e9f33081c3fb4c3183f6078a603c08f0e1e4a0a4c0c59b0962157c93a89811f3125663a488f31676301c4ac8d21143d301e5118cef141d2e8609384131862301c9168ba0a23f081c1904c0788260f042cd85dd236646d470185bb180d3b361f08a44986316949444ba198624654891855e932314245eb44418cce049e04384411a72049c942866300ea135c88485a125321db44c880c117423502093c1270cd211f42208d39214e1db4392929f086e3b347ba817f077a0a6488f529f87821a3294dc81b06dd48a65148a83142a48361cc83749b9f09c43474441824e104c6e784e108ca15648968441250a11ec94d9229253e165c345920d255a022408480c2a55b08040f1833106494a7e94f8089029a168c953c1ad01854a7e1358692a4531dfc914529b8efe48a438491310e0e006c44c88ab10de21ac450929f07260d3c1e69028a453259439d4dcf824e373c942866300ea01dc26b91090b423a144c8801f22621a4413b809305da48a27bfce850956023c941859d035a030c7bf91c8a507050c0a691a39efe01e26e7c1270cd211f494184370abe4a64953929b0dc61a2c8d185dd255a03a46e78974a55b001c5128a29255737445bd4dcf81e2373c03c51a3886e167438680bf0112373c0038a25143628a46e889389b9f08040f18215234628945358a811b9e40b28d1c2150e9223e44788acd163a468c8168a1ea34734548d18a6ea537104c7cc85dd25364832954cad1161d4a9e093866908fa4a0c2af92990962180c93a529f8e1244c48bb891f221e2d74417529b81e203a403c848f113221bc4358b5d11414a662cd91230b414a0e22283c100ea01dc2cd91f78b42264400f91109f33167493a870d017e3dfe24780889ac31e14772490794a23fa45c8447f8122023c38891c8824f241c69c91b11ac211f4331847f010e34e48fb83c10b42111403a8991017e007c0d489d10bba3e643018093044e0cf419f876d1efe0e2c7d28127144a279469b920f9c4231b28fbd1951d9a448e0d491d69f4b177492f4f99950229bc4ff8a29132e273c70185dd0826001c3b691f51eea0eec47888fb097a135c21b8bc91152168452591cf132238d4054803314b214dc22d856a9ac3241c69c91b1010e2d9422085a100ea1db44c889d11a8202fc5d0c66906ae1fdc11d833c92db3e6454049079ac2021c941847d08f6198c2ee841325324a6c4b689071f4a448c82c496da3ee2e82483cfa5120e25d44b6833d03ba0c942ac80f1132246528fbc33f23ee1d2c4788b1d241d4a6e20990aaa533119422283c10b4201dc0d486030126143c8e452838bba104c22090ab097a4822940c74917d223cc2968b79149e295c4c48a50a4cf2e8492fc74911e22c7490ec777241f1dcc37b8fe8a41348cc701874911e6) (q (ReplayFast.packedGroup 6 0x30404392610bba396466388a1112e1194023c045008e443a6d6cdad00f1415e060901d1b5b0ed43b64b4f99121b9c5a74d1b84d2078a5d9cd1b17664a4a660c1f306821bdc8188cc09ae3281c6388c60847708ec16a49599b5a27f247fc35b04890d1e1a387ba90f7049c522447d8f7219fa237c3a31b09069613a83888217030404381a5021613842ac912d047b412c6b89272821703040d28413021611f42ab823d16ca331c334846f1c0621ec0f281fd252121ee3fb866888df413c45088730c2e41c40f290ed0af109be5bd8898847b190421e9272821706942af80e901e2031482c80c115e6021c209846f10f6135c2cd897501820694209808715e641642af80f101d20314237887b09ae166c21b80550cd23a1426e895903fa09bc287810b047a0c841219236847b19a418d9237047a0cf243dd04b00f20e04134826d243d11be4ac8641087610f432f8dbd209a412c13e833f070209a413688a1112a00e404a88431156498443d886f112e17743a8861f0096045c47c88fb16da21945668b731dca11bc8ce88ff0235256620990570cca10dc4ac904b226e01e282bc641087610f4826904b00f20cfc1c0826d04d2228444a88ab004a225c29086e50d362c52137c1fd003609bc10f82ed07020c6c122446598ee22620d2c0c1010e0694270846517ea412c1c1815124692c66450889511aa225c58c88989f3329fc5418a5714ea28e458cc7490c3e2c6273bc5bb14850b0e59d9212834b415c06092070886021c0d292810cc60b0a62fcc5f131125b653f89fd0dee46aa196ca7313f20d3c196447f94d627dc6f191aa85872bcc2098cc7088a12f47cc904f00ee01d44b68af3209e11fc3bf8413066a331c1618e7723890b0e00d92011b720b0c39d4e778716413c855809323921b8c287859f06fa078c10a92bd14fe39dc4fe52bd866e4af448b8c6114a14afe19a863720e222d452385bb14fd4af619b890918690cd619a8a6c9f332284465886f011621cc01c88431156023404486170e9216ec7cc88f320e214c42998b27167600cc2a8816b0eb54a0682b80c115e6021c0d28cc708262564827896892b32284045808d011225624b6ce03198e0794940896d0c6e22b45618b1d11f2166c2ee87730dee4aee539909313f14ae68648aa6a503380c4a389bb14d629044fb8a6f10e6293c53392811bc607243a4834f11f22dec63c8acd0bfa02bc8ce895f0a014a065359281148133a66748d84a56f2a0c53e89ff14ee490c3728d5ca403480400d50578182021c0d28af30826415c32e865f087e01d403b92b7180e312c93252b7998e469482786e3114221bc44c834f256b312c5bd52b3803609bc11281e2a45b445c47c51ab869e2dea82bc0c115e6190404381a5198e104c91a866b087e01d48dd838b2562492c8d5905724ca1d248de88f3164e2cec6c2922ca563413c04692af8d1a154c38752358c8210e48258383029247120d2c4d70782412c3208381070649cc0a8870d04da09a491a410b834a042a4bcc09312f14a863b989171106153a92ec09123ad22ce29688b29cbf3b3452b41278b7629ea060c1270182397c2e58bf50cc219742e585a508264a8272fc0c10b4a049c3208e5f0cba197c5fa855924ba4abc512488f946e2a0452a8aa1111e2e42957ca8114fe3b3c6e5cdcb169149762d2925ca53f3adc817525d8e9223cc59d929f24ba09c294fca271506295c4fe85e916b9497665283269cbf030472f8a8114f21bb453f8a250b4a497294aca2524bb2d245e98d149cbf03042d281270c8249745fa866b0ab21fdc3a488f311e22cec58e8271144e397c541525d8b4a104c21d925ca4f30d245bd525da4ba41be83792949a37295c53d8d1b147109c63ad839307462802060d279024e03043b3827124ee49e409380c10ece1db4138929f087a3dd43c0865f1ba248f4003874b255b288450b88f90dee187c5668bbb14354a7e13884132536391e3a488f1163a2f24483929f1c8e476a94fce47142e286c2f48c10a53728ec878ca4b0e9223c45e488f910ca296470a909708aa43c293cc12701821d9c93c865f0f014a1e3718d14a4f31d9c3b6827107161904209866b0e4a25c434784d70962495c12782991eea36f40ba859d0bba49e45128a8114220f3417b929b1a6d49e66ec88f911e221945668bc91d86001c50b89ed145224cc2ee86031436061c6088f131d7e11543a085390e0211b64a8865684e319743c040c1824e09c432f865d0182104c2369277a02a2a02236c46d0e9223c458e89070dee2e82236ca29150627fc51d8a59202611543a48393069e23cc47c88fd167621943cf875b08d611b4305822f07ed2c6637b8b19177549d61e68a16a4cb49043a4924d94e628dc523925b14a9490647988f1164e2c743b986f7245b29d4528901f14850cb61968a74a37302144e6833ca3471a6c38e4271818209c443182c5202a1d244788b1d1741443e19f833ca143288c0028a0e84e303040938413087619841385015944a0f349235013950229dc3a4861f11f22b3462b4eed944e16ec50c4c079c2a450a0d2c1ad03492a867678a8090c72a8454041a5834a167a138d1b920bd030609382670182197c138922510c61dfc80948638dc61c24898910f22ee247c4178d15069e2cb2138c12704e2099c21e80c10c824894742865f0cba) (ReplayFast.packedGroup 6 0x10ac21888bf0c0525d6586821c917f380c2ee84e9117e29cc5408a371a26291a45fccc12535143e05b840f0b4205246d682128a0710cc6d6444394e629ac53c8f2b1309084e10980b7081e099c2ee8413088649c45f089171602485a221c0b7081e099c22142138efe084a23dccff05990bae6f18cc8859b28cc5518a431bc2294211dc26504760a9a109c0b7081e16847428267088605240438213059a10ac03c904b0702099414a846500390b362ee8087082619a4281801d05da0b341c0838b20960cc462f84dd0a1d084e05b840f0b423a14133844302921774043841308f610ac331807924463a940118213117e007413282eb054d22fe2328295070111ee05b840f0b423a141338443029217742098669215611ec1c583310a06007491282ed0a1f417c39d4503882646ac232843105de01e223dc413088642ac33481490bba021c23d80790862499223dc2ef08ca0074132838088cb140c287873a859b0994166920500f1110e209842f086a46aa196d2ab0ee629cc51b8a55058f245c30f8c0b1775099e74282670aa60072137cbc9229102de05b80c1010e0b1c137897504de22fc05b426f810e030405b82c719861774232832d250a135c66385a111420df402386910dc609ba196c465010e030405b82c719860cb4085866908f6110a661d04f0b320692221c4130886135c8a084430b320e2413682730d1601e40bf82f51efe49b2232c2c70bba02dc06080871ad61194942807500ee135c6638e851142022c04680470e9623c458e89ada34a330c8bb4465858e02dc060810b010e1192196c2c7016e03040438267065a197c23f89758886135c19b432d8c820b1c05b80c10216021c196897508ca09d46bc81e288cb17742328cc71d0a1a3481e88a110fa2264371927892eb02dc19688bf84ce0b1c060808708ff4abc232c59907050cb616380b70182021c22184d70659110e2d0837d0d250cde13392af065b16640d28267071209b403c817f12ea4a9c30142c7816e0304043859b0b3a407426b84b104da0b1c942838104da053c56382a120f90b1e163810b016e030480e826d0b3a053c2cd84b1010e104c1c08ac705420bd46e18db900350bd6450887d10e621bc6ec81f325510b1e05b80c10c820b1c32f859b096216740a7901d04da2b1c83e42c7818202dc80e826d0d1e190419682a70e520b1c17a432d816e03042cd84b10b3a053c80e826d0d1e26b4320810b20ae09f4563838b1a36228443e88ab10de0d046ec88f311e22cec58e832d0876020c465432d8116210c01c810b10fa1a3c37186290cda19ac389889924aa0f3c6048a970ee6066c26886b911921edc2fd88d4816f22fc389846503920cb470180c10216021c2098cdf0bba39642d08e85066e1d4c23f82290cc64a1422184bd0eda3dcc1c5837d0e4a1cc45e2801b09d202dc660898f138e29cc92383cf07a21e348ac4cc19c061d2447988f911e22de44328acd163a2d5c76191a920e218cc1478773134b0af437b89870d760f444d240b79502419c05b4bc5843e0b5205bc74b11fa1e7c4788bc911f22b3451d899712b6177452c8c571a963afc608900d016e30ba23fc33719be0cb4085876d0bba104c1c5922308fe284453989fb198229aa23fcdd911e62de470192ab08fe31c431b81f30dee27e219bccdf0bba22fc23281c9065a104c19b86632156382c7cc8bc50e92443c8844bc594e628dc5e28a6aa21f380c3a488f311f223c447d8b7910ca2b3458e88a91d8646a43b9863320e2262415e86b70eaa00b44c38a51253e28ca884c8f311f223c45b68b3b10ca2b345e487591d8646a435086b7130e252c5288a331a963afc6088ee5016e1e1282fc6e31991317e5378a7718be2a0a19bc32d0216030466f8e590b4205242ee84651c06021c2098669238e417c1c0826900f210dc95f83352482256419b8749121229cc6238a46a0bf380c8e385dd08263a961c5847f131a29cc62f8a7e99bf22fc0608465065a021c884859b20be11ec4c8826907020ed414f8cde931b37644798b791c0611fc8d0896992b218da45fc0c1010e0cb423288bf1cb216840a48665153e177420991b5131a484c1c5838104d201e421b8968931b242448188b1163a2634580c2c50ee522fe333905f04d20cee1108c30866329cc53f8c5f14d50cb6060810b08261904232801f065a197c32e8057221e1db41da83b71b7a417c92b85dd0b420df40f182150aea0cc419d91e3160222fc3a488f910ca4564752510f8c821194196865f0cba03040858087221e39642d08e85240209a41c0829f2566140c2878cdea40305242098dbd2357177489bd265180d443e0e483610b36417c2468bd704fa346c2748215226e3744809910f0e9623e44788acd179245645288a3308aa452660887410cad44de4c789c714e62a04923861f07a20f3c62a86f7010222e440387b904be1a12887cdd10e9623e45b68acd2026443c50689bf130e252c5288a751466115440287710cb1443e6e8922d0e950cb606084650216021c54f864108260cb43308b4d20be177472c85a1029201e421e926510c5417e2cd859d09ae052403c4b4da292346a196c6410cd610ec21c832d0bba39642d0814900f209a41c0838b256e0b149558f92865b104c2ce814900f209a468d8381042a0e2c95b82c520be0cb45a6874888cb))) (q (ReplayFast.packedGroup 6 0x27fc8098a3b14b2301c30f834f042e115463c8415192a02d418040c18cba030413dca47146e29cc52a8aa124b5030632f865d004a09ec32f865d004a03021e0d239238903067cc874911e62cec2d2875b071623c458e82d30efe03043258205066a05dc2ed84df07820e041e383d90eea1b8c8e443c19a8e307a169cf9905a6292c5408a15065b33b43a442d3825a3e641698a7315421bdc19642d39ba237644788b1d05a631843b886f705990b4e72f82d28673309450a42659ba237644788b6d163a099219ac5a309b2412c174cb69070504b69238be51ba2376447988f911e223f45b68b27159a2c745e4879f04ca4a744e7895b132e29dc4ff901314762a0c52c8a151c2a45e484d861f15f6086454b812d1822063c3db90750f5509ee563864b0b3616740a4827b041a081403c84a7163109ee0f288eb04760e041e392471ba21d2c5f288f311f223c45b68b270ffa21945668b1d17924a7413289cf12b6265c53b89ff14762a0c52c8a151c2a45e430f8afb1b2e047c6088a9708aa3c7c0c786a9154d09963ba8c711c8a26fc4c3894b100a29d211dc2a10789042e150838481831694325820d11d60a841c083c7018229d453f8a8324c63762060c3c7248e2f946ec82f511e22c747228c09142902de2808a72810f00740a785a2810728ec77b8a7c804b009406083c10106138422280b70216168c2e880210b4a104c0438153012208ec9578b5a8477009406083c10106138422280b70216168c01085d1010e054c0478abd0b4a08ec5578299185108ee2238663088a008c2098e0304f622d411d80131eea458c0f28637067108ee94b8f30810f009406083c10106138422280b70216168c55e920708e6021c1da9025029e0994333870b0a220074174823a84cb009406083c10106138422280b70216168c0a78abd076a481c239808704ca1da2138c9fb14d6328450842658e4a09941c0410b804a030405b89c081ef0e8c50840c182160304010808304e2174420780b70b46054c048842f004a169420980f7255e1e0419a80131542391c91f40f7804a020c138810b018210bc2ba84e10c82008c20780210ba202dc2d18153011e06744e880870cbe015c113833d07ba03dc91d43dd9eea4712198c75b23e509c608580c10106009421785a5082609c454586e323e641bc94a8a8084e3169420991f320de49da085c271010648bc04184e1010e042c03c81492081042e043808304e20cc421782690216198401285a5082647cc2aa8e6323b90cc6012808309c201cc13885a50826495c21f902500420cc461991f3235a463c8ee42718c82009405b808309c2197492b843f081a168c0bb814f00f209c41da8ea90e5e1c9413291628663190482591c485eb30245064271804a197492b827085a7295467b8a0684e3009404184e1016e0f72109c61f0cad009604185cb0b4a021c2098213004a199421680c1117e4a22012c2130106172c89685a5010e104c320843b086a03041348b4d1eca054401288972492300c5d9426991664092132c2651b55084e04185cb0ff244b42ac84e10b4a104c134842d0cd2084c70191d31f3248cc3a488f311f223c459d8acd163a0b4c3ab91a90d4241c452881e518c230249398c708427103c5458aaf204a1b8c14b87f704262a843a488f311e22cec58e827117422a0a134c0830b961fe489684e10b4a021c20980c102164a1445f8e0323a63d940a882f504d20e041c58331131a37648df88f316f2472c4b448bfa25a09b445f47f98106172c2d280870876197c21a80c102161fe445f8f9907020e2c3ad890918162db46ec8a8114aa28dc8d38a72917f44b434988b38b2e3d923fcc435225a1384134826d2082054445088d5112e226402385e918ed1e8614c86928a1f2ea46464335866a291c52a8a790f4228da19ac335212e294c6688a2c866b29145218a2b0ff228f205bc083066a174455e88bf130202dc2ca84e10b4a021c01085dd0826143c7018f6518be291c52a8f3114d622cc7ba81e52389317e3a488f1163a487452c90971495143e2ee842f1eca143a559c18d205d0cd604188bf130202dc2d285dd0826301c8f98ab3066a22d44c4924123b12ace209842f226d22fe4c080830b962acc05b842d086a22fa559c087010616547b2912c930302dc01180830b2613842098a8b155e34a437189811566444403982990bb64abc614c9710ed12ace2ee85a504da2af4603877324fe245a4c0c0b70106172c557912d052e09b421684350ab22a2c37185dd0b4a19a43fb8213842629fc5098a83068a2dea109c2711212240c5b68b1d0e921dcc54040b781061654270808720820302041c0b7081e166c05b840f0042084c04185a11d0a486245fc4132156177490d923324123e643a4910f11e62cec3ad84d10eb1143e21588f10e9249da215cb1d1792487451d8a591c2a3042133c2ed1301020e05b8213081e099c04185dd0826499c9088a28810710bc21a80830bba30a492f924a810710d43208021081e16847428ab32532177432f842b14522a045418a4b13fe0e4c1a78082885710ac5128a7f148e140e2dd8dca8857487448b8b6d064e3762109c0b7081e16840a482130a06143c21588bf0cc9110e5398a6b14f21a6422149858eda10c489f48bf8e2602dc20785a10292084c281875304ce3a14209850f097a) (q (ReplayFast.packedGroup 6 0xf64043423b841e0a844758380818312b4288844907020f1c5ab850120b5010e01280c104760b4423f804308de22642868d29066e47e40d7917688ff11fc69484bf066d16668258382897f47e40d7882e85a3413c13a82d1095612c4347820300f21c3c0a491f9034911fe237850d1141010e11d80c1004a11fc325820b041a0814164846f0086177469492af0956164c2cc904b208e36841c1926d24d5010e237850d0f2a4074958808d0112022c89684ab0086176a23fc23b018212fc69492af09660cdc1e391f9035e006c93e43379a524abc259859309560cdc23f44bf897e1d223cac46f0a1a4ac445584ab096209d43ca81e2897f08ec060802511e22c74325846f0a1a12fc45592b114f609d410184ab0dda407403c8775078e3a4a25fc025018208ec32588f3167611bc28692b1097e12ac25882750f2b080c347901d00f21c3c8fc8e928a1b05444ae8ac70b4648c48fc84ab096201e43fc8018897f0094237887d011a022c387868f04da255480e446f89661044346850d255d0b46827827503c612c434782d10e1d08ee060823b15060d84540846f142a0094325820b13fe1d24170ca7714fa1b9430f924312b6273c47988f916761ee44708acd19f636144cc867f05c219540b784c31e8d11be53b8a7d17c62cec237433597aa1dd211dc23b01820b141b080250af6192c10583350bba2c0448b89151232302c5b687b911c21d244fd8a7914fe29cc05b8bc70d36187c5a7867d0cfe1c6c57084eb097e100c3ca4335847600943258205041a030445a8a7914fe29cc34d8a7f122622844c689131142169419a85970eae10444848449181602da45ac2c515ea22d24e0d12d0ac5244e0a88335158d22d6105866b040a2574230820d116a16742cd8149029e01e4253808b04f20e0418c91b8916b1694896874911e623c459d8b1d1602470c8de87570d36290c6808a508477244c33080c1058a22d411d83c713031dd448b8b6d0e92491a45ac5dd1602245c48c8b6d11c21d2451b8a7914fe34f4539423b9226198406080250476260432581ff116a2b1c450898d8b3a166c0a484a700f122d6896924a8477244c0608025130222d40ff823b12ba26342ce85a309b241024d6c5a5184126360a4807904f2022c253859b08221694224874911e623e459d8acd23ba29d46698a7a9303244c01282090c9525a62d2848d0b3525760a88ac71eca0e0c2d1912d030624d626c85da84770e241c081490475244e060891307bb0f747c94913916a23ac7b348bfa25a158c6b3855a88c3118404648b5804a192a1eec3c704c90306012865f0cba030432088b307ba45dc5408a3b029e22d42ee81af034a29643a4845511e22f247888c110dc63854347891304da192c222820e916b19044599177117e190445988b522ed0f7606088b30c82197c01283dd126a20bc0a781af035a0694113895d070625a4325495d835e192c085c8eb0216083a49ac3dd018222cc32f8025126a192c1068205044e25740d781ad1b4225a618c833c92bb17744598641003a00644ae83c70e9223c458e89ad02920ec41c149359166190449a8aaf0d1e1a4c371859912d206bc1c449698bba006c00c8edd24f221ba1eec0c11166190432f802507ba20bc4b488bf8c96083445f47f983561fe24b4c641116620bc45ac64b029e23ac45a820f07b6069245ac2a1070d20be00c882e87bb030401283dd0c96083410288b5117f053c80e85a309560f6c82048b591661904244916d0e9223c458e901d008617a44d647f98302030a1eec0c11166190432f80250e92192c475868f0d261b8c59083c7095623ac3fc814f0b3a0f7474985da8ff323ac00d87f891671c247d547f9995a083a320c4b10e0e1a32060c6410cba28ec32f89ff150229dc4ad89cf018217743858a59202611546a5874911e22f247888ebf18221be429c8951031603f40cb89e922f20d3c7f3835907163de23ccc5a5225a1d6c307827d15651c2e4ff861f14962a043a488f9159a467447d88a911e62cec541899712b6273c2ee85bb0eb61d5c30786a9037240ba320c0c10bba197432f8641146e29cc52a86f70f322ef2320c5dd088f1d2447c88f1159a2c745e487730eee2e7c37b89bf129628cc52889f91d7e11546a58447182111ee23d924c8aab0ea474544738eee1dcc15e85a5225a1d6c307827d220510363a488f311e223ec59d8b1d11521dcc37b87770ee60af46ff8987129629d45198a430b76441462240c18cba197c01280c1081a2a04541874911e62cec412855508e628522aac9ff15020d244aa8563018a192c0f28b50881b030432e865f004a1034239c445225a11b6106864a888b156c2b180ef0af1103620682c7946e29cc52a86f7058e3182206cf990e9223c45e48b1d11f22b34222859b091a10344df894b146629444fc8b910bd211542fd8d4b18223afc223c1970e8214e4236440d8e9223cc3dc861f0dee19f4354840c888b1d2447d88a911e22c744798b3b16da1694896875704fa10344df8987129628cc5288b910bd2318475b85fb1dca1c0c3db440d8e9223c458e88f9159a23cc59d86f70a02315472286a718c21dcc15c89b3127e281c6c98f4e87bb16741c282a122590c06756844f12a1079e0f382f9042e076a169c07717d5030632e865f06c20b4c18180c112b6265c5258a771502) (ReplayFast.packedGroup 6 0x46ba199c8251676439c5648aea859b04b4170865d059a1afc1998a811476111c325820d040a444425584b300f2226428e814701ca292c06180f914b2115464a4447950628a432f86bf05c2285417b83990c962a044ff8a150692079459a4333859a1afc32e812d05c2111c325820d040a444425584b300f214742868a47146e2894450814701ca030c07c833314aa0c8c22a852d030615bc2ce8bcd0bba3a0a286c2e1088e0b3435f864b041a04b41029111095601e428e84b30cba197c31e868713de27cc437850d13e11a1e1a7820d0d7e081488884ab00f212cc3a588f1163a0f3459087770dc6177434780a504ee022c2ce80e50306030c19983228c7b285c4358a19143614360a380e508aa1434061451d81e22702223c12d0cbe111c92c444d955e2282223c12d059a1afc32e865f05c2111c22687488a1b03e464a41e183c20b2223dc39905ee0dba226c8f1163a1132223c933134e289c50b89ed1402286c22383490e9623c458e85fb179223e456684551776357c5bd86590e8618840cc895101562c22226cd15088f1b8c4a2418f86a6012c07e874f11e223ec5e48b730ae2063c08c42cd859a04b432e865f088e273c4ad8997150228a45418a7713fe28ec8098a5904321d2447988f911e223ec59d881f159a2f245b98bbd0df211341c9875b0eb21344354867106de0dcc3a2816324f630da226cb3b14b2086410a8a29132e256c4e783c707261d6c3ac84d10d52113407c8197067a2a4c19f83590f1227a40b6816917e1113622a856f089a352c29c819b12a1111e32e8f99025a197422382c686cb0e6c1ce83651ce63832223c7490cba197c47c8acd088e27e44f786f7177a27ca223c65d0cbe4ab44788b1d11f22b34479847b14a217a4223447b967615ec37b850118aa39143b9804109f20f5423d875b0eb21344354850d177a159c22d8937135623a417f89508a1b26cc49f85c11c1911ee27c80410c3e1bdc3dc836306ca23a43428e730ace101424d89b3107a3ba2170c63d00490b36096865f0cba48f492c8749000e4ab2096c0430d2e18fc09682cd0d923dec0a4879505c2198423d870b0716143453c8a8114fe3e444fd450d9bb223cc59d850d0eb22a0a286c8f911c223cc59d875913fa29ec17286ed0e3911ee0a485a503060e0c1e3847b1bb229e45408a7f13f603dc7c8447b91e62cec23d88f1163a23cc59d875714f6470c7db42e18f2a056c34b82e10a1a254c4c789c714f22a0453f8a371422295407b86ed152e3e3c485890305c60b744708b1d0e3621442fd851c8a1b1e5434b850d0dc228e45098a7b14ae1bb45f7845511e23c442ee86868dc3052434b90d90e151a1e0a4859f0d0e1a246ab83c724150b860a4818307060f1c1708a79150229fc51b86ed0dc10b86170920b20cd1e560a4904b24721c2e46183868dc316943ab890b0a423c9a300ca9714290b863a588f316761694170847b9506180450a42e18e9623cc59d8757147229ec37690fc859b04b4021863f0d2e0b3423d86610dc2136c27282e114e627ec5408a7905ca3b3c5a742e186c2166c3a485dd11e22c745808a8305c227fa370c6e12096413414d832f070111ee34b866b10c6457c87484db09ca0e2c2cd85dd1602245c48a8c0b16761d64949440d858a1dd21eec7b90cf90b3609680430d2e0b34330886307ba1b8426d84e50b3617745808917122a302c59d9293152e47921eec29b054a0e0443183c7058a2602166c361059a0b141ee86e109b613947c98dd125690f761b082cd07ba0a6c1528380859b2a0454189ff20ce0b843a5412d808618fc31e86bf0cbe197436a86d3174605243ca85dd025a412c939838301e20f1c923840d0e160b32096c5dd029211ec1c18da116d20f1c959812d225a3e0223dc697071601a40bf856308f62a04541906712091c2e3858a3a8f2b05243ca92390b391e560a487f90f2a0f1c09647f9a25a16723cac149070601a42ce450d950612fe83382cf142912b651c82698b7628aa101d26d158d03067158a388087009402180c10c960c04101847f08de09a455e8e65076e01e42558cc7256109a6150923104d2399223fc65f0e4a23ac3474203a2361d9a060c0c1008648bc54f410b953e042c55e41dd87b64512085c2a123bd0306021865f004a192c18088eb018229dc30f847f0406077455e87670eda1cbc3928731076e01e427384a3095a042a23fc0431502197c012864b060228546ec88f1179223e4566865d1476419c4ff88eb041e0a843b68ea920da16942e5872f0e4a2264525882b097e36c423f44bf847612b61ed83d922ed11fe1fc895b139e13a425685110892195c52c8e1512a217ac60840c18cba0b1c32f80250086192c18088eb0182080c0ee8abd0ece1db439787250e620edc03c84e70946042c1bd859d05ab06bc30142d1963a2d5c722905a82170e2416a814f0035030632f8043004a192c18088eb0cba083c150876d0b4a172c6ec88f311f223c447d8b27159a2c74454906d01820b447ce85951b6200741ec810a86032bcc1068abc81830094021864b0cba197c10782a10eda3aa42d285cb0e5e1c946ec88f311f223c447d8b27159a2c7445480c105a3225c44a8843012a21bc43e88cb0a02315472283d11d0e0c02060cdd911e223e4566820f054223ac060823b05a20cde2cb838685a3)))) (q (q (ReplayFast.packedGroup 6 0x18f62e585630eda031468342e181ae0e8418b42658dee078402186692556177413285cb1a9e167439580250ab6158c2b98d8c84cb376447c8acd18aa23c458e8e4505721bdc955850109f200fc3fe88f30f7220945bc8dd11c0615ec1328b9d05c2268c4f58a0504822f1c1e68c39100220f46a688310c131fa4006849b0cfa1a143528f6285c30ae40cd84f9007e2674170899f13e21edc0408c390f561fec06b801704390b864ce82b909f23c841e6892303e60b82236cf630d090996701826485eb3c1c42c842684cb1bdc4a389bb13ee282c5208a4f06921d2463c852d16f623e447882fb16b217f45668c550a02116c4a841e18086380c2bd82651bb223cc47c8b790f722b340f089cb14da29d482989fd12da3bc45098c550a0225641b083cf133a248c27c82e1848218dc3518801107a0fec7b1849b15a907860218dd911e22c7447c8acd11e6209459d8b7904ca37440f089bf130e252c5338a0d13f20bd486483d11b523f5c1d181f3062e05b43c48a930bf629420f0c0431bb223cc37b92ab0bba46fc085c7b91676303c4b48ad6820b457c19590e881cb0d3c1a889d28087041454080e505c2042c36380430c9628a40f2813115de2852085c10b01ca0784215c609168a0eec8ef440d81d2158a166c3b321d1078608281e10cc228ec1148a770c3e042c53e86e51502265c4ad8a1520ce2fbc47988f911fa2094566879f19a62ad422782cd1452309c6fc82f7071a072c585900d016230ba166c1051502010c34b90fc83c304140858a7d14ee1b9454089ff05ca0784166869720150b36085863c83c304140858a7d13fe0b945408a770dca28545f788f911c21c7434b80432479042e0828a8101ca0b8432f86d1008648f40f0810a82630b34206410b8cbe27fc1a7865d14761d4447888f9159a48f4368895b139e0b8453b861f02161d9c3b6872f1eea139c253864b14b2315c102831d177a22642b186f90152292c878842b082a2712085c6d105c211b455e410585c2039409886c70c960414085440d841a2af4732410b8d8e042a166c2a10d8e08147ba84ab222104c62068a73059a28940828a79058a0f3468a8917122a246448e8c0b103e23843cf80b718aa04c4508863f0cc2491a31fca7901ca27ec172871d0d2e1822098c9c7131e254c17b8cb3071a38741b789fb0566074c12b8661043a28dc5868ef508a604c223fc20d157a1db2206cb8d08fe041416282cd01ca487420685dd1fd2187c3438697168a1b6c31f85d107764124193833f02e6167c3a8848d07ba23ca343c10508fe18f60728609a3be3dd42e78a9e8a1b345450c447f88fe0b34082866101ca1e048c98e4688ff041416680e5058a37448ef8dd921424aac1c588f911e223f44708b1d0f3e34544f682e51a3a11be30483f6859b04140728043168a0edc8ef412d918e2462082c0e505c21b440218105025a0786325820d040a2af48888e6509563dd2096c12d01ca1b44021865d202904b607286d100861974343874911e22c7448386f72269041607286d10086197c1708105000e28945108dd10dee35bc5bd41058da2192c23f87671d520a8455e40e585c20b340828a81150629f4072812d04160d5c87489130716453453b412d820a03943308a83025a28a41668a7d1502265c4ad89cf05c2285431e82f70e9223cc47c88f11676207c5668eb521ce33bc34b86b10b4a42540f086e30de21bbc347824f245211ec0c98163154d07865e48a3b14b2115455f8f111abe08542ee80f9067a0f1c74b8bb681cb0414541812d14520b3453e8a81132e256c4e789ff130248f407286e30de21bbc0f0833f06b21d2c4f488f311fa0e4c1728b3b0f3e1d647ae83ef211a1ac41e58aa683c329644ff82e10a1a11bc32581e10d1e1a341068205014a4434255808f116a0cf403c922b13d203e4695851d192e0c8c52588f103062f247cd859c81cb27fc5148a7d01ca0cfc1ac874b13d223f41c9905c81cb0b84286846f0c9608341029111113212ac03c851d01ca051c70a83230e92060c4788b1d179247da4c0c9ff150628a453e8a7724861b944c0495597c2231231ecbe524a10cce2e285c30f55041617089c1020a0ccc1ab8912866718f40828661146e0b3453c86ed025a289453f82e114220ccc52a8455150e245c48a8bcd18162cec40f8bbb0cb2188c10a8955078e0cf407c8d5e86670cfc68a833312290416096863d144a29fc1668a7913f62a1c48e879f020a0cfc1c98d48820b2a1c48e879f0c7a0b340968a25000a28444fd89c114f20b84286846f0c9608341029111114212ac03c80e5028e0c8c061838b020a279417283cd069a0fba543c63d059a04b4512840914f1270631e82cd14f229fc0968a731382198451b8d5b04160d5c190838b19d22fdc52a49c1859a18f453f812d138127be07d895e938328944fd8a7914e61a6c3768981872635724aaca2514fe29e44e38953230228449518eb50cda439c5db847b09a21a5c0b1824f0d1e1a4c3d984b1100e3cd24a2c573150d244e1058f530c9518f631e82cd0dc31b843a448b588de192c0f08205067a21be08280448f2b29ec37690530ee91b864788b1d226a34dc3b891fa8d0f4ab43a4463d825a0b343a48a230dda23c458e92a48a1b18fc3649048888f18843294225a10e13e446f8c0b0a01078616481e1044a) (q (ReplayFast.packedGroup 6 0x185c3b98b9f0e06303c2d285b90b7a30a4564800704fa27b403c83b70ed918fe36080250c7d328630b8923069e424c4798b79104a0c3c39e8b0f0742133c7204c9789da194a63bc4ed0c1918fe61b863f21262d744788a19163a1ddc1e38c328c7f185c1a7909316f623cc47c88f111f61c0c5bc8b270ffa2b3458e88a9173a2c846ff863e986f1b0425585290b9e139a607c60f0c1a3f0c3db88750a46109426586328c7f1ddc1e38b9f0c2e1b043a9866d08ce1c4c5ae83d10c7e303c61b84ab18bf14a42734c3798522804619caaf1b3234b2614cf750ed9303e3db87a3069e169455e860f134209f41f4804f019a07a411b4b0983c2010c33484670e262c244a389bb1306290453691d50e9223cc47888fb16da2dc459d8b1d115231143ad8773173e1834148870309962b22584c1e1008619a42338713161224ac4b3899f13e227f43a488f311f223c447d8b6d16e22cec59a8acd163a22a462290c9173e1adc5644c0790ea148a584c61703c2010c02c866908ce1c4c84988f311f223c447d8b7916762b3458e88a9173a2c845ad8dff161229245f18b35173e1ddc1e88a930f6e21d45594b098efe424c1a7871316f62c2437180770d8612ac2948bf7a3921cec16086909613185c47c8acd164223cc5bc8b9d11e22c74336877717ee3b6c5844c03a0962abe1c1838102922aba5fbc8f9159a2d6c30b8b2111e62de45ce88f1163a19b45cf877713022c265ab863f1425260659d8b351389078602180590cd22c244c081e11d392fc683a863497d71dd43818a930f6e1e2440882e71f8107861a7874b03c22b9e2f48a3c91c70f1c1e68a191b322bd242ac8fb115223cc5bc81c1217e1854263900883e317bc47c8acd16b6185c59085ed1526213442a88f316f22e7447e879f0d761e248048ae3037e109c1fd86530cae1dc411583f483c323f43cf88fb11521b040f0809f0136027430a85a515cd078623381e111e62de4471861711f22b345908b9d11fa1e7c3fe8b2703e241d20f0c46703c1260658489811256259c4cf89f113fa1d2447988f911e22cec59a8acd163a311486486b717652f8e35b90d093031d245848043130219a24b4c5230c29078647c8acd16b6185c59088f316f22e7459385e90bda17bc4b481e10f75260647c8acd0c2e2c844798b79173a23f43cf88f1163a1ff4593846717c6272c4c08a4897c723ec4548be3013e026c4d785bb0c292f8e4798b791db62cd447c8acd16b6185c5908b9d16762ece2f685ef15261e245b4c5c1074e1d6a5adc2190e0640b25abc3c720a6412c1c08d6b070609b4108870d064d25b647e879f11e62de44b64b5189a218ca557c26d00f12356136848f155e23525a6c8fd0f3e23cc59d83a7214a1d6a59acb3b16f21ad47ea90089643010401f86569633268c1a48f209613010c8df4af5957a4072577c3cf0ee92a1e25584e69383133c3ab441f8756107a0f0c85f1075016602186690e26078402c8a6713f2270454392bb11e22c7457785cb22a21cac69b8af314412bbe4788b1d14ea1dcc3818b9f1296261c4df846711e623ec5b68b79167622a476d8b7115922bae2df90649593019c3c488791526148c7e18612957f104c65f802495671e2429185c1037e1842543c9f914ce380c3a488f1163a2a1c69b8a2115663a7a269c7891072134c5494ab387660f1c82a8b55029205448e28ab1852e4382543c74911e22c745218a750eee1dcc3818b9f1296261c4df88f316f22cec76d8609138b426c81549c180b2416a4c0c34f0bde17b42f481f10eea1c0c3dd885f107603344b6d07511c507c61a785ef0bda1dc41e78bc712d21eec47181f105160a443d3823711da013a4b4c5ef019922d62e28fbd0eb520ee007821708be195a304c4250d6a18ca132c1bf0c2901660f080430cd21bdc13280591d3a33221b1c773122a1ee459d8917116232dc8358989186a2b5c266828d02de13cc6e68fc680bb1bdc3a5867911e623e44788acd163a140472284f9079e066c04087bb0ff6217c10e856703aa20c202dc8f311f223c45bc8b3b159a2c748358989181e30d428090c91c8a0a34266816f1e9d01667018467069e1bdc181857b0e9619e45bd88f311f223c447d88fd0ffa2b3458e8b730f3e14041b187530c12016c02c809b00ba026404e8e9907ee34540f2838b075a269c8018321107603141ac811b20311826722819b09f21ee410b8219007e1bdc12087bb1002217c68a85670c1220c21b1c74b11e22c7472288f9159a140447986f70cf2085c10c8b7b060617742bd83630216272a1b1c19b09f21ee459d803f04821eec400885f0ace20c41b186098c12019412f8e6a8acf13e42b3840508bd0d8e1b08363186a414a304c83d10021822132c04313ee1bdc1a791bf16f507860218e030e2607843a98265137e261c4a58a67141a27e449181f306921a5c3a5802511e6209431e863f14851fa61a486bb1192233c3d980d712c61a1e55883128c7f07cc1a4874b11e62de431b841d1246133c47c8acd0ffa047c47e879f11e22c74412863f0e021fa41e886868fd30d243db88c90d76018489782fb00611a1e83a86bb1192233c3db87b31f860e841f8463f83e60d243a588f316f218dc20e88f9159a1ff408f83490e9623e45668bc70ca619544788b1d11e62dec3ba84f9033609044a88d4d2021) (ReplayFast.packedGroup 6 0x1e2c20e84590a9e06dc06c427180b2113453986f705ea00944fd804314d609c42e58af314223b3c0f983410ee62ce431e427180b2113453986f705ea27ec021866908ca45643b98219042e245c48d88b1104e302c45480b7148e29ac61c89fb138e263c4a984670e262564508827103e60d044ce841d1c6a1a443d585490d0d256652389c7131e254c57985a5157a09f4348ce350c1a1e242768877044d119602c8aa0889b0164021866905ea2a840128c3713f629ac2328a2516c634dc508891b1eea30a43b488a90b4a2af4392848f089a18fe64c89e4889b0d64191832101c20a5c2264465808619a402c82f5004a30dc2328c33035e0f64320882e88cb016417a80430cd2009461b863f18650bd602c804314d629fc17a83638af63b3c198ca730dee271c4a983630ee632e405b42f5808619a402c82f513f629ac5088331154200945b18a2512b225e42328603035e053c6d08f65225a0f140bf856288cb1dfc25887070a4e119434882952391256631f895d12561c1c384882f029e3d943fc492b9b8645ec450463f87b60f6441784b10e0e3c74348433180b20bd4021863f0661140e54985231f861842198c04300b227ec5358a1103e629fc07b8341017a291c53f8617138e263c4a98a550a5a0cc430b892b122e2e7c281492b904e40c47a8880d062e107417d8aac8c7f291c53f8a6b0c2e27ec0f881e10bda17bc50881f3138e263c4a980f70682140c31f88b1104e393c18b4331884a170c3048a8f066118fe05e81f30c2e140c4138c0b2062203418b8b5b083a0bec06b91268a0724244028349879e271217ac05914fe010c0128a6b13f619a41a4894513ca0bd45128aa123f906de033878910f206da19bc70108ba194a0dbca930a4606da17accad0c2e300c1e383370eee245c48d891d11622f34454879f1db625144f28541138e254c233834d03820fc41d38a550c1e39fc3aa806705ea18ca19bccad18060cdc383870907b620ba1a4c059008629ac1a4866883c33b6c35b81e08693291c53f8aa10692140c512434993f629fc05e861708ce1c4c2dd81f10692300c03b84ab0a5218fc37187070e121dcc4178915029e2cec7e2463f8efe2fda1a4c5bb138e263c4a983c70eee245c48a891b18162cec4548b5b2136019c3c48879044e13a4167c3db07b220ba113ca930a4606e430841f18d6a18240f0ca8f188902f676d8a8f17c50166021866900b2078405e89f703e21a5c36086c51b3a29b44b38a0b06920b3a0f8c0bd008619a402c81e1195a07c42e58c29198232fa0f8c043017a27dc4c189bb03c2150402c866d0e2629b40f88a0b06921d2c47988f111fa2cec4128b1d0f3e364c1138b7b173e1ddc38183d115262a5c1d18c090f8a21342df86b903de0b7c39e831711da43e21afd12d2039089e02180bd13ee07c450583490e9623f43cf88f1163a23cc59d8b6d00b207840038a1f14da260c4dd89470cd232b431f8a9718120f3c30385bf21822eca0f8c043017a01640f080250cd225143a488fd0f3e23c458e8b6d13ee277c1a98a6d130626ec4a38cad1dce287c60183c70c7e1dda05ec0430cd201640f08cad03e2172c36080250eda30a42ad85630ae636341af8fa10b3a3e0400f80bd0c0625e47e98227067907c6021866900b20784656871303e225643628d9d008619a44b38617125637645688abe92cf44b428e80f123cd256602187130cd201640f08cad03e20094495c46712b224ac4b3899f13fa33a44e989451bb2374495589eb11e62db43808703100a2cec59a83d117c62abe6c98aa692b3185c2a0846716ae001c6ec8dd1255623cc47c88f111f623f4380870316f21ff45668b1d11521e7c5ce8b1916421ddc1e3882516f2185c33683d115261edc3e2884d10ea2acc5138a1312b2248c5878ca1099e0bec55786bb0716018416f823516bb23b406d4ab396f22cd476d8ab296af119c4a287490c2e23cc47c88f116f22b3458e8b9d16421ddc1e38b5718062d744d389d719d31d241a88cab11e623c447d8b7b0b8216fc59d8b1d11521c043818be31591337e2d2912d0eb609b41c5838083e3010c334805903c207c4656c6c3095614a421b85c909cd07c602c81e10bba07c4362912d0ff21c345f68617157e158a0f8c1f1195a27f2661c27d00f132b64cf896712561d24584c8f311f223c459d8b35159a2c745f190c9176507c65c68749004a010c334805903c21c4c58481f10ee22e820f8c34f0c2e23e45668b2111e62de45ce88fd0f3e2db43ba896d0dc632b40f8800723d6201450041f18bba15043368467128a23542d281f0995b026c04e83f491ab1674841840d0ac64a0c8f741f1869e23e45668b5b0c2e2c844798b79173a23544f3885503e1235659d88d496130d3c47e879f11f21ff402c80431612026c04e8b1907ea412c1e38aae961323e45668b5b0c2e2c844798b79173a2cec8e18edb11ab2cd45d9463f80b207842ee87750dc60cdc31f9083158e4074247887d100a22aa31fcf8322590cde2ee904b066e2b1c80e85e911a90cde896826d066e1a420f0c1e1008601643348b090d82009461b863f0e9223c458e8cac99834504360876c995b32b43bb4cbf800e287a656c3c71866459a31fc6c1004a30dc23387130c7e27c43a488f311e223ec5bc8b1d115232b248fc019123d32b64cf89671256))) (q (q (ReplayFast.packedGroup 6 0x3bbc553436591e22c7447c8acd11e62cec2ee810b137e261c4a58b3521920d9489687f9158e166c4c68149029e225c03c84a300360bb410f846d141a36a41ce446d83fa158c077805520e50d96479810b06ca11b2085c5dd0dee042a236c27d11e22c7447c8acd11e62cec4df89871296283459a90c9073b17b42f78aae86cb0ebc1b1c20721d1016e02380431c060164331857b00b6251c4dd89831bc628c45338a6d14821d2447988f911e22cec3dc8acd163a31542808e45057213e42278241100220f42dd8c450eb61aa43538365093611b2169cbed06c5016e02380431c060164331874911e623e4478805b16f22b3458e89571326272c53a8a3914920d8c62a85011c8a32142118c390d4a0b4a02dc8f300b62cec5938c47168626fc4c38b0880b7290c4d7893b00b50b4e15c81cb1e9e09046a68440829b081c8dd40478bba01643318043029a1a5c3628d9d008e0e745368a911481011e0a68d9d0d8a1a5c02385dd00860164331822905a60e7689687f90b3605cc5b2856285a7056c3a488f316f22cec16983630eae439c77642d38e9223cc5bc901b11e22c7447c8acd1676225416987590eae0e6c2f685ef0b7616fc4bb89af2571053602385dd008605341ce8503119a44b44ac87f8919b140c02388cc92b3166c25580790286051c0a98872919b010c3a488f3167629b4343d1d52519140e0a68025008e19b42ee80590cc608a438986870a06255c4c98a391492289c30b8c850e9223cc4788b7906c60a3c44a830305ee07b41388cb11c96134446486ba912b292451c8617190a1d244798b7906c60a3c47c8acd103e2c9c2118a271396264c4ab866d0e2615ec2f685ef0f46377c2208e408f471d142998f970396073481687710e060ddc1b787b102c23ae2343d12d0ff2166c255870d0ac5140e28187488bb736a43d54503808e0b4c75985bb12ee26bc49d8b0882a719040a9801a89bf11043d9439d804645ba169c93312de269c58441538e12373a0a6c025008e19b42ee80430e2609f40a98947137629b450f85ed0e9223cc4788b3b163a3bbc0a682d3141633bc87385bf1fc90b4e50f89831376251c03b827d251a16942df88d5220e33120a6c043029a29b20a9c153238509ae2598411191636d20a9c5dd008e09ac01280590cc60b4c2ce844502a602fc2b14153a1060bbc0398153077e07ea169c04704fa01642d282d30e9223cc47c88f116762b3458e875b0eae1ad42f685ef047e33bc1ce89a3125e25ac95c423f926628044b789a7047d0b4e3a488f31676081c2d28ca521d109ae02385dd23861d244788b1d11e62cec0a6c2d32106016417780770086198c135859d0b36053425891310d0d09ae1358eed04864a1c247426b994a07ec26f41538112054c2ce41fb83f609ac153427192ae264c51c8a491426185c2118c850e922f740f688f311f214cc298878b1c962c9c6c48865119a1e8c2a886bb01aa09c2026c04d08e1137e5a4886a808f177402180590cc6011c34b86c506be1d244798b791676137c1b18a6c89bf1a5c3ab85a520390d8e51c907f1491011e0218047237d0cee255904e808f016433180470bba0d7c136833b0bba0d7c05b82ef00ee09f4043836302a225742d184b10efe14ac39d83db22610d8e43e8039012a210c45585ed0bde1d2447988f911e22cec59a8acd163a08fe6c992b8808f016433185dd0e9223cc59d88f9159a0d8c11f80472039090e2dd88ca808f1d2447c8acd0c2e2c844798b79173a23c458e8b3b164e1774043824304ea09cc26f85db0956168c0a8913310fa232c44a88431156011c2f685ef190a43246d481ed0199137e0c081490b4a168c25884651fea21f2232c95d1c6e0062121c2430a06176a121c14903060e1a11fc0590bba1d244798b3b11f22b341b18087047e4072043c4b30c8222cc043423f80b21d2447c8acd11e6177459d836308ca1ca411f824309be1c2e03a91a489bf01e482581810651119602c874911f22b3447985dd16760d8c31e827304ea1dfc02c86630e9223e45668617164223cc5bc8b9d0bba2cec1b1870b0956137c2d1873b0e0e1192385c0790e1605242d1470b808612c434586878a5648da31ec44d0a0712ac349446582a2053c2448843161111367cf807886c70b4c05b9083158e09b41b1848f18621b8c72e436390fa22ac7fb88ca84e30134265847083c30a9c83681e503f6321444a40b7875e0bbc1368207054d0166021805914d627ec05b86970e56078436086d90dae29cc55e86f708ca1dcc48b88b1199628440f8cf750ed5078602c81e1144a29fc05b8697154231920f0c05914fe010c535836300b229fc05b869713f6010c53586690e261b146ce81e112ce3d7c50841e1808619a453589fb14fe09c40ad86970c2e271c4c7895308ce291c62285bb03e207844848903121a1e246058b1d115221dc5ad8b9f0a050bd6825870a84e305240ad86970c2e271c4c789530bba1fe452385ed0bde31140f881e112121e246058b5b152502de02c89fb008619a401282f5089a29cc37b8271144a2a843b9891d0f3e02dc2e5876d0ab60e2c2b989e5069a31b205bca730dee1dcc48b8c0b016e22c44fd9159042e08645128a6b08ce291c61c8a470dee1dcc48d88a9122e220c48c89c7131e254c3898b630f7e38d43d587930f5e392c3e48af705fe) (ReplayFast.packedGroup 6 0x17bc1bf83c5813e026c30a437f957a09f42d286170e9223e45668b2111e62de45ce886511e21d4c389857b0f621f0454987c911a209c450c88cb01520dfc50282f7196214fc20b844f0c6611ac28d86ba86ff2af413e85cf0b4a23f43cf88f1163a08a43898f75040e0c8419f835d17d621544ec42718c2e1d2447c8acd164223cc5bc8b9d11f622a44328b270846321460b8bdd0aa21aec2998d4d00c6146c85f81ed08e2044c06c41fb8bba185c0c888f9159a2c84479881f11e21b0433689ab1456285c2f685ef03f6166c2558c2914060bdc65882710ee20f4c32983318f8221842b342718b3a080e0978cb283f7285c4788b1d0b9e2af40fd92750ee907ee13e85ef0bda26ac30b88f9159a2c844798b79173a23c43a987130e061f04549886111a2078450182f71962159c6a68b950396433c31b84cf0d7507867ba836283231b040438af5076a0bbc13681fb03c241b44654047808615ec0238191040629ac1988a7e82d305a486b42038322011c02c866300860bac02182031c062e343b98777173e1bdc38189bf130e252c519874911e62db459d8503047f1adc63e828d0eb1080e7788cc88323011c02180590cc609c411f8953131e271c5358a3714fe185c6878203144a295422a83c51a6e245c48a88b1179a302c59d881f06fe2afc6278f130ae2317477784450e061e245088a9303222eda1e2c4550b4a44b413e83c5122e245448d8bcd18162cec4548f130ae21d6c3078703031640ba1e2c4550c2e343c3b987771b1e1c0c1bf87b1111a22943e98e2f0c1e3b640de8e0c86ff2de459d8c4f12cd080e11f80590cc628dc0238a7f008629ac30b8d0f138e263c4a9827106fe245c48a88b1179a302c59d8abf189e1e641e28a55088a3c4c6088ebf14221c0c29c8d931b521ebc3d5878b0f6e07240c388a1040625e456343c58b4a44b43ad86c505de0e2c02d437f847e09c402380590cc6010c3b987770dc60f1c1bf815112ba3d944bc912d0406127c0d680a10af2156a1bfcdc3125622843628d9d096644b47b642f5878e0cf211fc047008608fc3a488f1163a1ddc8b38043047e29b402380590cc628c43a488f1163a1ddc3b9870311e62cec4c189bb128e2e7c5e4882516da0bd45058a4f1822140c3a283a3068a365454b423f971a0f141bf8271008e0164331874911e623e447d8acd115211cc47d88a91bfe23cc5bc87770c2e2afc2229053173e185c47c8acd164223cc5bc8b9d16761ddc59a89671402286c6d48d4b032e08fa239cb3b16f2185c5ce8b210eee414c6ff8472895b34dc50043c5971a0bd41388047095a185c3a488f311f22de45668abf0f321dcc3bb86e3078e370c455815112ba3d941c18979225a080c0d68f1707891e66259826b029217342d044ad85ea0dfc1388047008601643318777078e1d2447988f911f62db459d8acd1152337c24f87730dc61ddc1e38b3b19be37fc5bc8dc3057a185c5ce8b21173e1e641e384ad140e05446638d4b1eca12ac07c8f1700f11e666d485039dca0f443db44ad964237fc43e879909663db413542f584e20bd402c4099813e026476289b2893f00945b28f6d1b390dfe0238059112a01643318a3904e2011c38982f514061d2447988f116762cd458e8da91b2624dc4d58973173e1dcc381874917062b2217ac663016e44b417a86c3004a111217ad12d1806113403c837f0a3a0bd401242718cda011c02180590cc615ec1388953131e271c5358a3714fe291c30b8d0f095a284424f888d0a0525ae69b8a248a07291c26f8a36893f108c30b8b7916762b943048da9083e07b43d587af10d2392c24f883105f61e2c227840a895b291c53f8663146e12b444684df9bc22952256c663146e185c687842316f22c9c59d8ae50c1218cc0f2828f095a246c45485bb0eb6183c2a8838b018a0ca40e0835d13c912b64e3898f12a61dcc3bb8703138909c6023804300b2140c331827105a728c4520874911e22f246f08a4e84e319b433182290e26185c25689571326272c51c8a4905a6284c2118c8503ea07b413884d10d7623244678e4b09bd12b630b86630e261d2447988f911e223ec5b68b7916762cd45668b1d11522e748648b21173e1ddc6ff84ad12d628145b88da9205525ae58e8777173e2de430b8c8512d6305a256c4ad145525ae14789808e170c342a74503808e1c2c281874911e22c7482987768a071c2c02380430a0623366f38a1e8a071c2c0238617119a343c3a488f311f223c447d8b7916762cd45668b1d11522e748648b210eee37fc2818a1912cf317488345038eee2de430b8503182d256669b8a18919b1c2c0238059112b198c6f38a168e17016405b80470e9223c458e87730eee1b8c1e3870b1805140e35b8980895b12b4607446d88462de459389c8873b15442a580d71879011e0238aa0816f1b1405b405b84da41b40fd88a0808f010c02c8663045215ec0238e0300b626ec4c18de314620e74533405b808e010c70180590cc608a42bd805b1326272c53a8a391de20e763a4810b91e623e447887b9159a2c7462a85011c8a0ae427c8241089e066c3dd883d161a30ac0e9821c80b7016c023804300b2042c3a44365875e447a085ce0311e62de455f866306ca23cc08588f31676288462e88f1163a23e456688f3167626fc4c3894b14422cd486485ed0bde)) (q (ReplayFast.packedGroup 6 0x11c5f08a8084d72a0c5408cb5180106ae2d28a8303561a5c6ce81810e9223cc3cb8c7d142a079419341ab810e06ac0a9826b113212c45d641ab829e06ac3fc826d070d06ae0a78383070e06ac13a88990186168c0c0893484d7054c8bb889904e641b210fc26d010e123c836889883f70b2c1c1419185ee32c204ec0c518fd016e853876715fe23d40ba919080b32de44128e511061011e02180590cc6016c701809d146e29cc37b80470bba31cc48b8c0b02172eec52a4047808e042c2e5805b013a016433180430b36353c5b2872b202a172c2ce8563017e1db42ad859b15e6053c1da914106f636344c684a3023a048c450882f043e0cf2085c0590cc6016c13d809d8086016c0238059013a17741758fa50bba380c3a986630e26042c2e590370e560094579876d0ac60e2c8a080c5097a1d244788b1d03221d2447d88a91bfe23c458e88f9159a23cc4128b7918e62e745908a0d068a3cf400b823505f61ddc3b98b9f07a20f3c4d28a931d364022085ce030452042c3a487130bba23c458e819111f622a447c8acd11e62de43a98c73173a2c844df8a4304d632120c8cc731465042e2bd85a50b9e2af413e81fa813b016c02c8663008602740854165963a459c722410b8e9223e456691a881430bdc0f6846d187e20c204ec05b0322010c02c8663008e028470182290af609c416986f702ca16748d88d4f0ac61d24395817323ae23e447888fd0eda27447e98acd163a1e7c1c58b2118aa31cc10a810b067a026c04e833f07ed05962bd87490dee23e44788865159a2c74590816518e50b4e02d81910e9223c458e890684e30164331805b1466064493a92688323011c02180590cc6016c0508ac7032216742cd8d4f029e1cac39287310eda0ed48a0837d06f61d244c684a311e22c746398897178a006a135cc170d2e0a3c5798a0d1c921aec23688cf0b7a1eca0c8c04300b2198c02d8e03045215ec3a488f911e211ac1688865159a1dc404c8b211826042c5284165821626bc2118ec28143380c114857b0b4a173c55e85cb04fa1d244788b1d03f602846f1849e814323ec45488f1163a23e4566875304521c4c2bd8b21014237fc6398777173e28cc5218a2104e23ba2050c8f1163a23e456688f316f22e7459080a104d623e45668b2110ca23cc2118c851d862f740c8874516422de45ce881f144205942f685ef06061e8a0fdc74911e22c7447c8acd11e61ee4701836103f626ec6f18a3114ce1dd48f0865318e617b415c844f0482200441e8f63185507ee47d88a911e22c7447c8acd11e62c9c5bc8b9d164207ec6ff8c731466290c7248423190a11b42a881e5141a031493941fb91e62de447c8acd11e22c745ce8b21014207ec135ca43135e06420fdc8f9159a2c844798b79173a21945938423190a3b0c2a88bdd03ca03143a2900302ca064637b810a82cb2c9c2118551141a11b406a8503009b146c3d2804c814326ac5198a2b1c8a140462a85e90bda17bc61c82b90f821edc3d5886108be159c20e844080b7011c3a980590cc61c4c021866d0d8200940fd819114d628dc30b805b0e4e28940b282d3122e245448d891d1816207c454879f09be28441bf8a470eda35043b38563079a32cc392817f025e01e41358efb091e22844f28d2b01410dfe458842315ca0dfc31944df8d82009461490350e5e2a1a1bfc28f131e254c17b81ed101a392c4648e490d750b4e393896a82cb172c0b28a4680b701643318191146e07ec023837f148e016c4b58917179a137a0b2c423138e254c33687530e26169455e827d1a6e245c48a891b1106362445485511c92183c0b28e4080b7016c57a419183f6011c02c804303220b4c46687278d8200943cc8cc100ea01dc543872723491e6655e859320490b4e16986c1004a1e643b687670ac61cbc392817f150e01e414c868e8f33198c44a874911e22c743cc8958912b0b4c3a488f1163a1b040128777078e30cc25584e70e5e1d9a169cabd0b261d244788b1d0ee61b8c477419183f6011c02c866300860dfc169866306fe064243ec30d17d106463a488f1163a1ddc0c888e30f331d244788b1d0eee1dcc3818b9f11f622a430b88f9159a2c844798b79173a34dc50b8c17190a0a3c3cc41918c2e0642138c7c5109a09c23cccdff1432392471a902a83f707ec767453f83820362281cb7910623ee431b405b85de1b0404383b500b507ee021804700b207ec8df449fa2ce1dd2239c38d068a0fba0f0cabd0b9e07820fdc5dd03f60dfe36080250b9616742cd876d21061d9c2b184ab0e4a1c3494183b523ad07ee331837f03f511c650d82f7140d11ae2f48a2c83f71d244798b79173a185c4788b1d11f22b3443285dd0d8219b43a987130b3611c40fd84ab0eea194c8168099182630a447182b9140e321412081f50f8a2134235437f8d82009433185e906fd11c62ee859b09561b04614874903f6185c0c888f9159a2c844798b79173a219440f866d0ea61c4c3b884fd0e0617bc2388423190a305c761828f0f621f045498e550f92234413844718b3a04bc50c8cb3140911ae72a827086ff1d240fd85dd0c2e064447c8acd164223cc5bc8b9d11e22c7443285a50ba209ac1bf87750ca640b40cd82b909f2238c2118c851d862f740e58fde86ff2af42d2874911f622a4360866d0dc61dc427e8703091e) (ReplayFast.packedGroup 6 0x22a459d8b6d045201342ee895b139e0b2c2a0826b14522dc41c98b491f6a169435b87af0f121f1c4098445142a419c17b917f10622c2c170c0b101b509ae023804314de01342ee81530cc628ec540874911e62a0c30b8b79157e23c45e488f9159a209459d8b6d132e256c4e7826b142a419c1d18da914b2315c6088ebf201e14e46b0426b94de17743318a3b15021d2447988fb11522a0c30b8b79189e0b2c22285a5225a02dc13542cb96762c9c5408a8312b6273c52585bb1c6a108c3cb8cab1efa1ebc8a185510f8e09c629980d882a7010c3348467008e27fc541804d0bba29bc30b8a8112b6273c389827123ea0d3c453890911e623e45bc8825159a2afc76d82cb02a627a44a28573142a0e8c0f98317018a30242d2855c82a732ac0e085bf0b82054c30942cb8bba185c4ad89cf149618242dd8e350c1a054e3c488770a4613c464b40a18ae64162043ce4b23161e12026c047008629bc30b808702a60b8419d8a2907162a041658a1520ce0bdc734874b161627fc47980c516f2209455f912f0ac628a450a90670e9623cc4128c270cc628ec4cb895b139e292c02685b901410b2e023804314de185c043815305c20cec1c58a8112b6273c7ba83b907761b5c88e8025059616742b1840d13a2031407791d7063622644f481871fa607243a48351038223e447d88fd159a2dcc3cf811507ee0fc4157833d042a2e544f78a588597054c0438f75008e010c537861705c20cec36b80250ece1cbc273848d097a137c53b830314520e2c5408a4b0596087e525874911fa1e7c47c8acd11e62c9c5378617132e256c4e7866313fe0d3c3df919d043e16f472a87ab0f5e1f1c23591cf03d2392c2a7883105fe00cc06c840b038211641f8846d87962a4a235c41d0a8620c417f82fd0f090cee54085a50b96173c55e8f7504fa0132170c153010e011c02182e1010e054c1db83b5223a011c55e8ac71132450436b80250766010c2ce88bf0b36353c1be837b029e19a425187250e622f148bb42e1a2821b5c1db83b5223a2af4563889906762a041d9906705c1054e043815307820efe1df876a8783011c514804314de185c54085a50b962af4525827d0e9223cc5bc804d078230e4236821f8e9223f43cf88fb115223e4566899712b6273c38984670cc627fc1a7919d043e123c0df83910c2a11ac1f8448f8f561e243db8877037225a2026ca4b0e9223e443288f3104a2c9c514899712b6273c50a9067247a0e3417b8ead11ee309c70d86631e7216140f68a3b0a0601341ce43c1950209f45148753078211b61b186688783292c3a488fd0f3e23ec45488f3164e16945378617132e256c4e7871308ce198c4ff834f0782109442a91cf0aa227a40f280c51ea90f062d283c11c6a06fc1c8861507e213bc1e4846b87962a721e0cb790b4a1ecc46786bb1b1218d420e81e5006602a41e04153810e011c540804302a60534113906705c22fec1dfc72b0ed90b8650a8a6f14ee2a043a588f316f22674412895b139e292c61c81ab0b7a1ebc13d8663059728ec21190f084f72854537899712b627fc91181f3083a15244b1831305f61e2a0d5ca8114ee1d2c4798b7914de30e450a899d11f622a447c8acd0ffa20945938617132e256c4e78713232e3ab40d5422795e61cac81b414d808e29dc0218a6f0c2e2a044cb895b139e1c4c2d285cb0b9e2af42e88a4b04fa1d2447988f911f62de441287fd159a22a461c814d142a419c4159197035728ec33189ff244607cc8ce841d043e0b8430b87ab0f1200c442d878510ee089c2f5883a829b011c525804314de2a043a488f316f230e447e879f11f622a447c8acd164e09f41b08753060606ac0a68383070e0f1c14b904d067e0fc40e0835913d10536023804314de0d84525827d15021d244798b2711f22b3447d88a916f230e418181ab0c2e04bc0a8827b029a19a213dc3030e9223f43cf88fb115223e4566827d06c2265c4ad89cf0e26119c33189ff069e467410f827b037e1ef41f880c5078e08f213dc7ab0f12134c3db88770336089a10fc6f90ca613e434841ab8c2e265c4ad89cf0e2620e471a8fbd02d606fc2a685510c2a108c2778523147621d4331885b1c9620ec4ff41538d8209ec55e821f0e4a1da2043c047008629bc5408a8304e224240d5838b186a29dc043832b08d60efc3ad87590b4a1a5c841859b004a23542b1840d0dc61a2c077831d113227a40f18351042a19e2043ca83071630d453b82cb06be1b14043815319e22a0a165ca830716292c165846d0d2e16ec3ae446d95060e2c61a8a772106054e563889904ea054c0a783db07110b2e7ee8a82835709c448488491066011c541804314de185c540895b139e06ac1658a2907263ed461a8697196a1ad435b846b0a8216740978eef0f561ebc3c487ff0f8e204c2368a1520ce39a417b8b0b22fe3b54130446d8b3612ac2ce9083004a2354394868b0ac6103438691ff113111ae0238a8304e224241bfca29169216ec52542eb80160bf40e691b285a70dd41e5813a8597010c0238a6f0c2e09c448481ab04f6010c023826b04e224245418cb50eb205bc1d28a7706c2231453786171502256c4e7859b091a2b5c3418c7d0b7e1bec0e68ca884f72b1c841889904ea35ac1c381a7029236740a941ab950629bc54085a504d62d240d58a2884e3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11ac77d8a1888d72c9c60d8efb14350cc627c8a010bde3c940a9c33102a510162e791410ed10bd647988f10f722c7441a8c89091a312a11fcc61147900fe0f08043008e199411f803f131e271c53c8a1114e61a6417a8573148e3b3c52a8443160214b448b891b15ee22c445482fb15c638d42c242f5808e00fc53c823f14e61a6416280430cca199c02982f5019b2a84639403f808e1e04239838b0086199c114866508ce078411f8e0300ba0b140a684050d2e1d941528d53077a01e456984e3198e11ac3f688bf005a07b40fa846717de0d1447988f911e223f433c8b15164e2b3458e879f007e403404f8b99043e29442768a4310a20332202c0470f0211cc02186670cca078411f8e03029a08a4162846700ba11ac5f788f1163a34543b385cf080a450434c8a20890715cc2ad4473808e010c3338665029a078411f8e030f021da434b822908ce0174162876b080b16942e58abd04fa11ac2338bef068a23c447d8679162a31ec58e88a9007e027c016840488d728343a488f1163a318c503440d8e8a1532202c21f148629442f4883f10a238d43bd83cf1b81017616289c31316283c538834500b908fe0f0814d0086011c3338229047e0efe53c83bf07161e041598abb08150ace37686171422263c4a98a25079a0bdc68a8917122a302c406881f17262e64202924f06de02ec0e982b3185d102e8a083c18b9e1d9a1dfc047029a1e041968a9b0ba21daa196c76902990bd648b89191162302c47082f4847f0cb411f86970086011c3328667218a1d24376805311f22384566871d17260d6c6b4423f808e1e0411f876702990cee150829f04890cb6196823f03c205340238a0f0c2e0d143a588f316f22afc3c0876715362aec0bf856305d50cb611f814d008e41e2175ca0f05d60e3451142f58e36144c30b86ed157e120a165ca9b0ed908fe0f0814d0086011c33286670b962af411f82cb07160ed414f835b00a6091445e82eb9386253c4c58a0f148a288c30b83450e920f3417b88f311e223f402c8831163a1e7c0f68d4d211e11ca165c047029a1e042e88d9a847f011c0a68781157a17441508d9a83c308fc023814d0086199c17581e106ae1e043b5876707663dd426d82cb25320c92175c04704f60532165c6970c2e079431a88ad163a2a84580427b8f02089a135c1491186113211fc14d0086011c3338781044e0b1411381e10ed60ecc3a488f1163a487468a8d6e845f0b144e1898b13c629c41a8805d80ba2dea113d0f72069087e02e8c728357081c03c414d829a011c53e804314de2a0c3559271097e05340238a7d008629bc541861724e2199c0d589e906a246640f286ab21d624120d5c14d008629bc30b8a83008e29f493886650cce0d743a4919911e607945bc8b2716762afc4a28a4b1c2a16ec2a68fe1018a45aa0a9c77510620ae40ea878c829b011c02192710cca05340a98a690dda33243768a6d130626ec4a3874911e623e44788b3b11c22c7484c8775079e3c345d941538e9206ac1f089c3129e262c0a98a0f068a1d2c47988f911e22db45848b3b166a2b3458e8805173e2f8c6c990c92055054e3a483e11316253c4e1861708ce23cc5848b7919d22afc4a289e2829b011c02192710cce054c0a68a6d14820cb4505414d8086011c938897d029a1d240d5c8f1163a29ec37691c30ee5054e0a989471376260c5348a6d23aa1bb43a488f311f223c459d88e1163a1d5c84c87750ee61ac41e78bb282a725f40a68a7b0e921bb447c88f1159a2c745e48b93042a01b48e180f90ef60d5c17a414d87c2270c4a7898b0e9223cc4788b09163a2e7c5bc8b9d1676185c3b987770dda1c0c4e18a7b047e260202dc9d70812278a026ca5307c2295a023c0470356198c51d8153009a1774540814d0b960efc1c5805b0e5600943a488f11792087c50a90671e7a1d146088a58843f054c0a685cb077e016c39580250356198c222405b8b96016a0a6c0470356198c51d8229009a17740218a6f0c2e2a044cb895b139e292c2118c850e9223cc47c88fb16f221944548c171c6a392414787ab0f5e1e9c0a68a1503da392c5f480cf01aa3f8a0a6c043008e29bc30b81ab0cc628ec5408a4b009a054c3a488f316f2305c2ee88fb11523924642828f12b6273c71a87af0fe21eac3ee881f045215ec181814d03ee28a411382eb07160efa0d5c04700862a0402681530cd2119c4ff85dd14de185c4cb89cf069e1d2c47988f911e223ec47e8b79159a2f245b988a90f3e2afc0d585410b96158c1df855b018a0e2c52c857313d207045d288ed1cfe184c08d8115032e0abc118822f0c6e195478384f11c66109a0d5c043008e29bc30b8a8113fe0d3c0a986690e9623cc5bc8abf104a292c0d58a29247a23dc11384df077e29dc1c58f751872087c36b8529091a139a113c1530086011c537861706760f020d5c04700862a0402681530cd227fc1a7874b11f622a42ee8a4b1c6a29bc30b88f316f22afc4128753132e256c4e78713029a28548e681f31246133c20e81ab0cda089c3f483c712d906ae5408a6f13fe185c50a8923239a133c1a7874b11e620945bc895b139e29dc0d5899d04f61eba113cc37186505360a9804d0766089c55e8593029a1b648124153808e054c3318a3b008629bc541861715021d244798b79189e2afc47e879f11f6) (q (ReplayFast.packedGroup 6 0x1b1c53b4937879a2a0249ac7e3016524ae1e58cb29253035c2de854c91ff1abc0fa8ae28f2f28941818796919b14bc46647ad8dfe1eb247bceb5208522ae0d788aa91df197488c48e38a5e45922b3c7130acd23568c98bf8919b00ac75148c3837e3eca0dbcdff036d09ae135807888cb054423248bf88ba2f3a45ec02d1f2d22ae0479184914301dc89548998b7a3f3a44ac303135108f603b823c90bb187c8ce485b868a3fe20f3c62303cd09de0a4827690970bdc906483b8b96156a257c093095d20ce2608fc69037103c6934069854a01a2404c3cb03723f9a3fcc6c70c8d1fd62f587e98372183a3eac6f1201a19523d4c6ef15251e5e2bd87968f470f3c7f647998bd2379a3cbc953131e291c52a8a1115022a8429682f7071a0f3469b8917122a246c5e6880d103e22a475086210c46493c71a80b31d7a37ba3c6c0ad04c1154e36386450aa6191a3b2c6c70262191a3aec3cd1a2a206c6594071889201c239fc7611b4a3dd236fc4db0dbd141614f873f0a0a14aa397cca50e351cae10590e88e5314e4626432983ca0ca2393c20515b5154e92b81c58aa6029434941a19c422e420c2c18503420712240c4490a26120207ac0bf02e603d238dc74515960c8a367cb9b12511a4675483c11ee91a2e5218ea114a1199e53d86ed1505164e53486ed14dd159e16286e514ed157600d92208a631bb4670451d884628ea28dc1e51875145622a8bd08a0737945dd44ef9c22296226fca330dee28ea269cde314dd12fe52186f71495127e2e58d4e87831b6c1e0419981ae0662247ce7914a911ce28484b688d707044f0444384161fda205c3b906c50efe0ba8078873b13345a843978c3e2652196c6ab1f690bae73b8a7484f7286c50b91db182107864798b3b1f6a23cc59d8a971401054e039851c829b2b3447086f1205a0ab438e40478de21c5428a8a92808700fc0218a6f0c2e011c53e8a81029a1994233866704521e040a98a770d321b940f08a1520ce2fbc7ec8c7b0cf22c5447988f911f607940f682150a3e2c9c41288e1159a2dcc38e8cd305ae0b741fd90d5132e256c4e78467045235444f4805311fd078653e8a770dca29bc34c8a8106061d2447c90cd11c22b3438e8ab505ba0b8c0e587f482a729bc30b8997139e089c50a906717de23cc5bc8abf02a61a5c54d82b318f640240ad85d114520e3456780c50332158c5254199819e16120a9c227142a2fbc47d8b7311e620945938a6f132e256c4e784670452054c4f48d511496172c3b3415382a6292c2e5848282a729bc3b38a7d044e28545f788f3104a2c9c5bc899712b6273c2d28abd080a20ac13e8a291c36309c2c2821f03da0176356839c80b7172c3b5876707663dd427184db2532158a01fc043008e19942338667045200fc4dd898314d229ac376805b1c06299c3a488f311f223c45668b1d0a022ad46398e450de617bc15c815280b700fc0218047029a09ec5058a690dda29ac3c08bef11e22c7468a8a1f0566101454f403f8086011c333866508ce053402d8a7903c2284401f89e505d601740cc8d5314e608a43c0832d148e1dac76782a5088601e41de841309b6331c45f432d83820d0c34c89c7131e254c06a8aa118e62d3c48b891505c61f5c196811b1caa3d2a0ccca730d3208a40cc4331909639120ccc1c106861bb44e3898f0b4a172c52380d5065a1f5445288b911ba24544da811b0c1e2e4c38e8e87033201441568d54865b0d0c5bc8b27104a36245718c191d5a161417ac7451ba90bae02d804703c20534021866704520efa10fc617043d0ace54d85d1045f2aec3b5421f95c61614319405d808e016c53c81e1029a010c33382290f020cb41c5840b0565016e02180470cce1994233814d03c200fc02d83310d2e08a42bd82eb058a087c117805d0a821d2447988f911f611ac17a8b79159a2dcc03189e120122e641a581bd01a20fec08d842700a21ea442c405d8e920b1430b822911f223c423588e1163a1c6c02e85bd0c0a31cc521422f8c2e08ba175c043008e199c0a681e100b61a5c1148a9b02b60e5c175874908d71bb447988f916f223845668b9d15c64024781871d08ae2e4c0f681f5055a2022175c047008619943338229029a078401f805b0d2e2a6c0ad83970c2e119c19889c3129e262c4f18c1511e623e44788c7d16f22b3458e8bc903da2afc80482eb0ac636340bf91bd14a616747c085a11e0e0cdc30186891f3a288c6f991fb0a72383a175c2eb157641e21cbc617141e3aac4d1892f0e9231f447988f916f22384566871d1cda2e4c14390cf1a710cc634b857b0b4a172c55e86cf1c060176114805d058a283c4d18a0d140a1d2447988f911e22de43dc8d8911c22b3458e8c39106a1c745cc8b011c8a1bcc7e39045107a0902117c467045d087e5078a0d05ea1d2202ec2c500ba1d244798b79173a209447c88f111c22b3458e8f0316422e64198834b072e087c52143978696035460680171a9a2d7c42e8566866327841a2821e85d7270c4a7898b141e278c5228a23182a0d2c06a82f711e62a3402c8b0b164e14c429981ed03ea0e5c3c585850f5e16e42a8405b808e053454f803f03c2053402180470cca119c33382290c2e1d2447c8acd164223f43cf88f1163a238447985cb0b4a1e0420282eb00b61bb45c98b991e0611ac19884ac88d7) (ReplayFast.packedGroup 6 0x180c7d48c830bf61bb40e088970f6e39fc3098d9910ea148c57a80371371090e61f88f1163a090a04ac8f1163a122404a82438ee230da04ac8f1163a23cc59d86e3003a006c00c8843012a00e48cf877707a2232c76e860318121eb43768961048530fe6238c3f0ee5311e2f4916c987f2e344174c3d8eea38847f54319836617cc712420f803a006400d89b9139a02148138773078e1b8c19e8c3d0dda157435f868d103612d471f864b00ea197c0aa820f06320e0a0c6c9b90a6a45dc2f183610cda006400d801d108600e468b8749031a23cc47885a910422c745e48b59204e06cc01a82bd032e2a4c41e861708b620c424e80b51be106368bb89b91a2e1d244788b1d166e0af42f188fb11522f2447988210032006c00e884300723a1c307818d15261f7c8b681b30a6a37b42c54c3d8d963e0a61dc5370c4a20c2465c9cd003a006c0428019105e30dc1e383cd067a21ac1ac8fa922da180c2f48d0118c21bb437b8cab11961b8c4b0c55d112e0d7c4b04c37972245b2619ca4b0b762a0a618c0d30a9923364668772979f03c481945d789c20c9c91c85590bad2f2e67c874891c7125c37c867c8f4301a40c1864b09c2103c3d080788ce701a4325441596762c9c29790010eae152c148816b099e1eac3c980670f92216446884150ce603641858bcb179e20c2339c00d015e424220acb270a5e152c26788210846105435c8bcb01b202bc05688310ce6238a5e5cb270a96133c7568bcb0f0930be00680ad11c63d0460dc4f509393056714891a96371bb428185e90e822c6a607cf5b1ed5303654185e314c52fee6df8a8297f317a45c88af91df926c665a8a828fb732644ed41c38fb6046a0cecf6513620e0a0bdc17b033a070a5fbd11f00f11ab635690ac97e72f2401b4beb841a01e25f0c6d11a31114e0f28316889f2fcc16f80d10f110a1e2278453152906f62d681bc84572b8c38e90cf050e08ac69c4bd19b06298c2d38a48979f3e5431286b8979722dc17c86b90c4e20c25e2c06922b52eb621b85648a37146c2a741ad835a180a5cec4e50bad2e6e5ce8b9b0a992e76297852d149901c62d385df00e12e6e6c185a714c501360268a58971307f4110824880e323cc47888fb164e2f244548c8d006a18342098070955702bc0b58aaa970f14bc532472397f61c8c3b644d99ef6192c10682052222136403c4b839c0618ca4b2c25f0d051476525851d14dd1b1636289650e6d2d8e10686468abb00742ae4b57900e097a44bc01d0032006c44b48f7888e10a2295c65d0a551b5636a873888ff2c9c412847f0a950cce75a833311ed0e563c2878b0f561f8412b839516a304ec1ba4b398416193258cc29704f12c56105835d06412c2622e8b08961f0b8c34f871c9613179c77e4add818a400a56dcadd041201e2457c03d115d2abe290845118b22abc3094a9d8ed62a743b34ad78d2e4022176c35b00a60bb2024c05300912b463558d32959f01a4894467b972e29b2241c4830cf52b2e102864a95931ee483d44cd899a131c3064abf94ea1864536435f93920d7a559c20d1cdd2abe0dc8cfc83c307843a44aad86ba3d8254ecd531e5d0b0e16188f295231a647e84a8794e629ac3508a7e93ef06fc1f843afa4e60ebc14b838693df07044ef49eb96ca1a524e9cce50ee5237e46f8388937f26fc52249cb94fa32444ff49c984da1b1434749c59c5a27fa232c1fb08c9270e33e812d0ee926fe3738a42870b173c8a08abd0ba22a6c1368384934b26944f349bb9ae61dda14ac2f1052a0a7c1c049b5a08216724d3ca1f1452288c1f08a26934b278c1f089de934729f43558a6e933f3ddc50a49879296261c4df8aa6932b251c4c189bb154d0bb61768223049507ee0fd83868d9f16ec36749938eb61d6417586a123a91b3e3678c088fdf1fbc0fc498da4de14024c5c76d09ce4502202c613171231ca159c2b308090e161c29024930310cc322497d94de164c6304973896216824b7d0a918e525b622a896b8a5a2f2a4b4c1c113d1259e3698d58890b14a42424597a0964134191820d01d601e2226c6c908990c063638301004b192c0128646870b165c1c2495d85f237da477c5e90b7614b46048c9d121224344418bcd11523ab478d8ea10fea37fc45748df9eca09e2223c45b088d223e454883e87833aa41e09140837b06f43074797922e237c45387970c2521460dc86128f2f1dec1f4871e8ecb229c6ff876484cb09943c44405880a1d9a3b2c6170a5a344422e88a711be245c7d187a310a21edc66b87aa89931ddc3b983c70dc6370a23fc199061d09fe5e98c34809b01345274253970e292a01fc7971422289452a8a47150200fc55082530c2e187c2648a6b14e61d9453f425394222954540803f1542291c29683cd111e34dc48a8917179a15ac750891b115238d448e879f110615ec4ae8a7f04a61a443c086d10c8e23bc23f425388b6207c523852d131e271c4a98a6b1bbe20c417f82fd0f0a1e2c3d587e1071e02cc1b9827f04a60fcc0dc895e8a7f38d429f860e8993188c31086170e820e4c2dd875b121224344418bcd1152407c5a58c7f1bc23c6c73d860d015613246fb4963922e2f34750472f964e2cec397883092bb16ec2968b49121224344418bcd101a22a45a5901f18fe3c6c78382ff05fa38d4307878503821f0c06c495994de))) (q (ReplayFast.packedGroup 6 0x427a55bcb8d19051bbe484890316da2c743a687770bc62982132c60d0c1e132c55b40478dde1c541328046819702c40654b21973e1c047f74aef8e922cf420f4ac78e022c422fcc5f921712b0663f854b1d5a3e1a428c5ef10a12aae0e085ab0bbe327c01b4a8d99ee2f1481a40278bc6169c2978027122e220c590854a8e3f2384566871f08d2334a544c5e3089901660f68059116d27061ce90c29377172c54f497389fa25ca390c52118b61c84843897385621eda471c4291af6148a03ec52f0b161624617813900fa1272448ce0315191fa62e280d311cd1e563a688f31676170c4e08b2e803b426c00e87ab06923f6c3ba46f5966a4ae2357c6af073e07d47ac46cb8dea2bba364c1c116fd1a562f78fc30c1d105659384151ffd01663a0874500b10d1e7bd89b4827f1a0434186eb0dd20d1a022c045027e3302344c4690a9518f630b88908387070c2a6422b80ca08aa0f0c75303c114c62a08b9a87c30f84560415980562aaa074c61f11c502260748088828b0514044413f827e02220a5c14b0111037e06f808881c7038c04440e181c202220a8c151011102fe05f8088815302a40444021804205620aac02102a9007e00f815488cb28044f68a23230e2dac5f7426b8b4e1fa201fc6bf0d8e00fc6068a7b04d629fa230c053151111363b98d3724a506060e089e681873044517403f8d8e1afc01f8a7b150629fc8e18cda807f060436386bf01863dec34b803f0e9223cc59d87590eae0e2c2d28bcf03c33ed4776403f807e29e45408a5502a610ec58d8a3683bb2a0c3338b8e83031b1c35f80c30302077434b81e083bb077454141818d7e060453c42d5963629520c0c0c30d8e1a5c0c0426b99b62a0a0eec74911e22c743ca418194fe2a042988a24828f051c04440c38d7e11342ee8697018606040ee8a79148e31144818b1d16be2a020eec18101861b1c135844d0bba3dec34b81dd05aa26ec6198bca85ab0b542ee81490d2e119483389730eee16945ea42d582921a5c7fd81af05aa25cc30142d58b4a33720eecf7b02920f1c7fd80c30d2e3ec20c0c44d1ef605243658180818709ac36386bf089a3dec0a486cb14f629fc0618a49030344b42d08f810d120b541c440c3942617740a481dd08ca25cc1a28a570b4a06043ce8b2f19a203e42098a3901861182232c149190a00646d083db03060e24344814283bb069413a91750d2a141c0ee444d9ef6052422681a517b6060c2cf84b103b911367bd814916661b2c3638ac71a1e0224034818108c909ae7bd81490d96113434485a30d963dec0a486c9209607ec6d0826b00311136226863c84d734a43648f7b2096300c1358181065e0c8a687cac70962168c0bb815100f2249404444538eda19341c58452852f178c580420f830235142e580e9052e083a2a1c7410eae150c3194d079cfe418a67dc16702de183a67cc0ef1ea930de2d58c36957733dc1da8abb1a8a1d9a67bc76b0baa366a678c85310b21ffc3db878500ce2b842f2853d1de533be077819e99d306fc3094ce59c2627fa671c17f05420c741de4cdfa27a351436e9038934b26944f44cd78d660e947c74c4d989a292a665c4972275224622a88911821331e8ac8a50998b296429a8a649983030c044410994520bdc50a4045821201125c3cb87149532fe1d99003070e02fc0b9820e92cf19744b34cb58c4620c40ea8656995b17cc69b4b9d8ed62e743b44c478776311a60acc151a6d258e4b18c62995303ac76f4ca5a07e162a393c0230e4d32860758beb86b20c8a2ebc5d70ed913660c686c7206a2bf4009818309b12d8e36e8b6281bb2fac19040ab8232046c05580dc993b1c1c384801893971c4c4e589ff09e234ba64bd0e31229322e34785090d2532161ec8ff298af02448f6403985ca34bc34b8038989b169c5324b218c2e1074212802f181614bc5c986ed17322034590877303aa245448c88210f7223847a085891e0602e4279878b100621b424e8699169e2b645fe8ae0845723fc357822a9897320c57c8f44909f13ac4274c479aa61da261fcd0d14f930de2f18ce281cf039c0444ac7a1062b1c0444bdb84ea0e1a57ac70307a61dd24e6c5ab13933ccc6ba49b98c4238e24dac6470c8a083421e807892c30a8c108408d8eae2a0a045c6e714f10226044808d0116006248fc51d2215050e0a185a0919716c45254897948e16c453048738da22f02435c5ab1841210e8138af9036520be0f6800b002e0c3c0b58e008e1b0d5c1b28d4515e515763308b7685d31b1c3b3864509c22f6a16cc4e30ab50a4e2ad855f09c61c32107c3b3041d09de51f8c7f1499083e8a39054840b2c7440e8fca831b0ecc3b4876b15fa2d1436e8177247208141744039a1020b6472d401d8b86006e3538756803345dc6238019105e00e448f834f16f645da00cc01d0032006c1499177079a21ac8b6882f0072247c1a7875111e22c7437b8771112e09dc107818d10e509de00e801900360a4c1e39177079a21ac37b88970dc61bb42ae89c91aae469403a82770c0626d2244c4cd0a950a4e4178039123e0d3c8bb875111e22c7461b42438d8e0a4a01cc03922ed025629a85f31be215ac201849c810b0d144024039905e1d244788b1d0486467c61f809511f622a45e4801d003600644218039139a02143bb83c707a20f3c19e835b22da) (q (ReplayFast.packedGroup 6 0x1e1c1c5833f06ae271409f89cb08d901760418a290f022a0450a923d20ce04241c6805d14961d2c4798b79104a309c18882a3018a235453782bf1f9a26ec2098ad6857f2a043a588f114ca385c52c42b39b8e3342151ca7701061e0450a923d1502419c084805d149628a41c68a7d054629bc3a58fd90c322c2c4798413106203147e68cc4854708a4314919314ca29dc1c6895b132e159c5f7914b11e623e429e853b104a23845668b0f23c2403c3c1405d845228a41c68a8114fa256c4cb85410e9a23cc47c882511c22b34613831103ca033c02e8a6f054609e453b856722962c3c72587ee84f31b1c57e82e916521d9c3d08278854729bc0f2862303962ad432a8a7712b21b8c1748b290ece2a2c13cc66117e904fe47e879f16da0b7480683c90dd6096c15f405d94522a043a688fd0f3e205c47988251c36309c5bc838d14fa273c4ad89970d5e07b42c2805d0b7239543d587851f2a1d3447e879f11f22b343ea86f10ca61164744405d964e01746c440838f0204fc53b82b315762e1c525849f1502020c53e8a6f0e9223cc593854d07120a8c4788279015e37d21c4cabb1496056c06b8d9b07662852151c33f20ce0d441d9832313d203ac5ce427985662aec5c38a6f14962f74532822f06c2273c4ad89970e9623cc47e8b79164e2094410879f1bbe239c062827907161da45ce817717b60a8c357805918190a8e1c583610ea6273c4ad8a151072400c5aa828912c20f1c1fa922712d109e65c38a4b11ce03143a588fd0f3e23cc5bc8bdd139e256c4cb8279142a0ecc8018769173a079434b81770c6a2d5430e83c71e9a3e1213cc825164e2de4357847f0e8a0be47c2854a810704fc53b8781093e0d845408a7d139e256c4cb913d07821b1c46a8afd05d213645328a4b170e0e2c8a08a1520ce1d3425e8ad309c22f7441588e711e623e434682431652035c412882111c21b8c33081e501060c3c17182f9181904fe3c0849f06c22a0453e89cf12b6265c1518a6f0782337c0c68a6514962e1c50a90670e9a20ac47388f311e2035c59388210a9604fc185839f1c7632c43138c0d0f1e13044c3413f99be292c1e08b87031a419c3a688f3164e152c47e879f11f223844108a1511ce035c4158a6506c2273c4ad8997027e450425e8279181a189c17c8e0884f319b42b38b0e827f1ee41e08cdf14ca44f44e7895b132e1da45ce86970dba05dc336838303f60e1c1e38279049e0fbc1f881c905ba0b8c0dc8ccb027d0a8e3368a7d0c520e2450a83b3188e1da43b584e500f20a8c567829b209a32fc82a8387067e016c1e3874b1fb203d447e841b06ba1e7c4e243898c321a644e7895b132e0d143a58fd918f623cc47c88fb11fa1ee4470879f07120f5a20dc38b1142106c52543d7868a1d2c479882511e218641b089cf12b6265c65883d7016214f4299831114ca292c1c5841b8b961daa1ebc3451fb218643a588f119620ffc47e879f11f622a447c88e111e61ee4412869918f607b40fa89230f220044403881910b20f5c41a83a11baa06fc21383f705ba230a1ebc457098230fa1c4c1ed03ea186434c836105f60c341848389106a115c20d84c10dd61e445ab86828713186434c8361037e0fc41fb87bd078e0b74097819307120f5c1278841027e19fc27b8080893f0d845408a7d139e256c4cb85a5227a29bc11787670ed629dc34b82a5071645041d986190dbe12f42718a1520ce31ec3a58fd903ea07b447988fb104a1ee44548c3d14963cf417d88350b5a06fc5328fcd093e20ec8898d8d0bba15cc5da8a3a906b18643d987af100e1e2c1fe8835187f1a0c375825e987b16f42a48f490b0908be1178766981b1e4c3d787e30f160ff47944c0597f61d6c5414143830605fc0a184b31981059e0b3816b02352f4e150817f00f122ee5ad8703079e22ea4aec6b5180a182240dcbd31e85120664684130c1a120477e40a5923622a448b8bcd110632345a58fa31e0e3ab44ae8de881271fe436381c50c8a206c21c842f012602946064c2f976a29f208cc1c1069a0462606c68f0d26142425a4bd587020f6c1ec801891cb03f407d8a9490cf393443388e4979f3bf487f888c90cf0d3402581c10a422dcc43388a90236396c68680c518812f2e8638af92115146e5bc8b270a3618da5e2cc3f14752af620e8636914322845e58a1491431c4c5e285a5157a1e043a488a111e603145938c7f14b12f2e34c8619139e265c1d0834518f6161441585a5178b1c4c87243a987523a347ab4b9b86820b6c1e786ff18791ea66c6819c8f1b036c005878c8ab335141dc8d45041a1564193475f886a192a2accd45041a17545a285590c95175e66f87a91a8a172c3af820d0bae192a3d4caf3179e2d12035c0770db601aa378c6f10f512e3e12783868d431d4c3508a868beb14d42fa80fd0ad91cee1fb82d70e752d7e1ae8cee8d431d4c4d8874911e22c7484488f316762d7c86590bb0d412dae1d38b698b822cfa350cb690d410aee32b82bb0ca525361ac8f78878b25343ad412981c604a21b3c7490317177c2d588f311e223ec59d8bc911521d6c14888210a6a15b467d860f078a20c42c5818b016a1eac1b3918296bf1ad43538a66928325043a84b3d8a6a16ac879856a930f1f8c79444158b621052350c6a114ce1adc4c346a18d521a844ca4b338bfa) (ReplayFast.packedGroup 6 0x9440f8b3b07323614757875b21ce134404c85b7005a1ecc40382dd0b021fcc17b8303106226a40414025860626a401282b31676439c35583990eb63abc6c2881f078100961b083031676439c34b86ab07321d6c2d281d10a8213447578d850132207c41282f712a6298453592590aba010c323802503ca3b1c18a816d0f261ecc3e48807029a1e320e8cb3b01320f4c4a98a4706661ffc3ee841f150207441cc875b21ce207c41282f7112a0d1c18a8545019e04fc41880a706e10f4e0e88b3b21ce1aac75783991b0a1d6c40f82b3112a0f061a3816310960b740e68ff110050d1e0168b3b21ce1aac1cc875b09a23abc6c28099103e0bdc3c987b302a61f8c3f98807106207e416e80bb039a465209fcb3b083e0e643ad90e7103e0bdc2a280cf106204ec0c9813e85672cec1cc875b21ce13447578d850132207c41282f71a620c541a5802b02da1e4c3d987af0fc61f24403878d0a8a033c418813f014e265c80b40a787a60f540538b50827f11ec5db813f014d074659d83990eb6439c2688eaf1b0a026440f882505ee15ec80085b7112e24ec4bb87930f661ebc3e48807112a0744698831506961e320e8cb3b07321d6c2db90e709a2026440f82f703a20aca174cf3708f50b761cc82f706e2212c15a8f368567054c418423391d23f92113c98f12a62a520e8c5811c8607344254153851e45cc041413f80f604ea04cc9c7104a0e6417b8099018a314a04cc13f135e2cec1cc89cf0eb616940a9834b1336437c4d5879b0131054e3a688fb115237fc2f489b2804b031418a81e5004904fe59d8f8c810718b40e8405d87fe100202dc5b7167d01466498a58808f0d444f44039950229f402d80391476011c0288a6f00ba10ec6198be5011901765378a8315021d2447988f9167623846ba8a6500862a5c50a87571866054c324834704160ba453b405194fa016c01c804715062a040418d210e9223ec5b988f1179223e447088f316762a0c619805d0b7e17042dd85a5082628ec4e7895b128a27a42b18351038229640628be302361ebc3d3885700a2109c69786051e0d020e6998a8080bb28548338a98808f00e402d8a7d15061aac53786b30d621a5c51d8a81008e01743a488f3164e010c3228413221501766198a4b1506273c4ad8a65170e1d246108bdd11e60e4c1d38b2710421eac3d78fff0fba215c79483fd0851011e54186ab14de1acc35886971502273c4ad8997087615745bb864b13fe010c0f28749069e0b945328bfb11f223ec59f88e10ffa22a41d38233008e086468e85191b821794132403980b62a0c5408a7d00ba29bc04186970d621acc09f8a15007200945fd82b280732a0c35986b10e9223ec45488f910ca1ff44708521139e256c4cb820b041a27fc726803913d20b741138c33008d0b7654186b30d621d2447d88a9139e256c4cb8bfb008d089e077912d0ac6104c7028a58827f2a043a488f3104a2cec2338a83139e256c1a283a3027e079418b830f1b2e302406282fb0f5e169461985bb0f8e036c2af814d821a15e209fca810e9223cc59d8a830746009460240839502016c3a488f316762a0c300805d14de2a0402d8a7d0e9223e4470846719ca23cc59d8a831aea29940218aad00ba29bc540805b14fa1d2447c88e108ce339410588f316762a0c6ba8a650086316416b805506ae093202eca8100b629f43a488f316762a0c23386290d562b4428e8413152e348450a85a50889016e3c08a8114fa020c02e813f14760534314874911e62de402d8a4b0a3a4854399822714c9016e540813f147629f43c0808300ba05343a488fb115223e447088f316f218a402d8a8d14ca29dc90a8699219a108467281e505ba43bc4f442dd94fa28ec62c82e3139e256c4cb81c1178a30bc2d685e50e421eaa0a6ca29139e256c4cb8a6f09b21a4453b8a65029a159c16e8a4b0ab20e242b189e901e2219c5a28d0913fd0b7630f85a70a5e1d24399889319a2382447c85e505fa0bfc38f82dd050d0e262ac90dc829b1a4453284130e66292c2ac843d03e104fe02e808314521e045408a7d12b6265c233813f029a29bc26c8a77057e292c6268b870e92187c2b38bdd11f223c4658889311c20bf417f83fb08ae37da174ce3d13fd0afe21d85590ac603c45a28b530edd053609f805d0f022a041748a4b151a2fb4314921514ee2a0453e8a6508ce1d2415f88f311f220843dc8acd11c229dc30c8a7d0d32273c4ad89970ace26648f0814d1cda2b64587871d07fa07648678cf085d32a040418a29027e2994233805d0606273c4ad89970e92169c29788f311f223c447d8bdd164e208456688a9083a153415182e90e860bfc04380110f0e1f0c430826b0a7e177c2f0838905762a4a135c5e504d50e2622f84f309f21622174ca81027e220453242a38c3a0a0617e8cb0827f01740418a290f022a0453e89cf12b6265c2bd842b044e016c5378a7714961a6430c874918fa23cc47c8b790f722b3490a813f0502376c15f82a303962ad2151c533083a256c4cb801110e20a8a15fc5190dd22a42151ca770c3229f434c857b10662662140c41d0e9223e447088f30f722c9c34c861918fa0bf417f840d002216f44388f8505022c3c34186e9106504fe20e88fd0f3e23e447086990c3231f40f289cf12b6265c06285471bb60bf417f8327064a)))) (q (q (ReplayFast.packedGroup 6 0x4304482414d8e92298200fc32306422ac41c3814d01ea05cc00f815501c11eb63bb87a307a20e620dec975078104667798e91037904060e0834d0232040408d47ab84b6095c374459f8bba167c6e345658aca12722eac86905a514162e98d450ec614120a9c6610baa2d140a9479b83fa1fda3c9c0890abd1e0e12e85da8ca7174c36b843718bd159641e83d2864b03bc1ae820b064913ce21e8792895b197c1ab8f608677088419d439799c6192a141c4ad142908b62b98564844b282482a8a1c8007000c30f86ed044a1dcc48b891518161ee432984f3072d000e5c68c8912aa1e0c83b819b07822c341a5887107a61bb41cb907b000624244858c0b16da238462a874b0e3a074c116821c80071d643ab816f0506130c2be82dd0006126a3c1c61f0dda1e6c48c8f19208a0ad43c191a28f371bb44708acd0e3a0ab462a478f8f1e00620b0c20b06ae058482647938da619323c8c95b0dee252a3c7c3db11bd1e3658f8bee8f171a843ab4789950219e4537408b811629ca0a1c14f07063d9425581a5028601e20f1c27503c51e1e150820106b2038419147858d521a9c169478388fa23723b7c5910b1a13dc2d682e88ecb0c7418d824c8e6710043f14729874227da339c4e10ce51c861ea82d28e3f0e64169409b8c2e2a12021c09b0085089e04d82268deb026c7f2403d807a026c60640a5807a029220ac03d01361052378c03d01362392132c03d01360992375c09b007a2b02374c09b007a332a36fc09b007a25ca36ec09b007a1bd200ec03d01360072115c09b04551ab604d86ac8d73026c4174287807a026c1434159807a026c0ac4085813600f40424095813600f404a444f8136113a359c03d01363e121cac09b007a0e52348c09b1a7119ee01e809b166119d604d803d155d192604d88ae8c5b00f4394462781363902311c03d0ec9181601e809b19f9021e01e80868333026c01e8198843f026c01e821e8c0300f445e41b7807a06da1a4c03d01360d222f2c09b007a2eca2edc03d0136381a2c2c09b007a20122b3c03d01363f6a1f0c09b07c1151e04d88388a8b026c01e903a8a7f00f404d8df089ef00f472144c1813600f47c44033807a026c0194031813600f40184251807a0942120c09b0481127e04d895e88ff026c7a7447b807a3532236c03d1c95116604d8e5488af00f404d8e888857026c01e8e8e884300f46e0441b807a026c73a440d807a1e42008c03d0021100601e878e87ff00f43c343d7807a1e2a1eac03d0f090f4e01e809b15250f0601e809b0f750e6604d803d0f6d0d2e01e809b0f810d1e01e809b0f61020601e809b01010cce04d87928603026c3d940678136019a174c09b0f5d0b7604d878885a7026c3d542b381362542130c09b007a1eb2119c03d01362ff20fcccb91825078604d803d117e17cc2d8877718e61e8c2fc87c110e207844b58efd179e223420e88cc83c3026c01e86170be616c422d895d093a27242c486b7101e24341a441d183c21d5a0c9ca2514362f6450c403d807a25ea0b0c6d31b49004e10580130c99054e76482091a89010604d85ab1aea1d6c2c4858b052213140b08fe4807b00f40208997131e17a4692414b8dee263420189c2828309d4136814b028212a403c414d81222f5201dc5c31bb900a604d802900762a9a04dc09b138d04fe2ac8563087a3dd4193413b828a01e205dcad32281027e1ab81308137273c04d809f017626ca098c6611ec102ee2f48cbd0c2502c6216855a81271fe40588b630d8e19140e2809309ae495c6a28c2881630c0409840a795063bc433d409990de3302041d0070c1d010e02185b70b6a1eca021c75b0eae0e9c35a87b2804b0c0c00380250452010c0168099103e2cec1cc82f71626439c3ad828f09a21e4c0a987e31062029c041800b039a0b4a012c0251502209459d839906061d6c833897e814f2cec1cc875b0086207c23d8bb7039a160404140259676439c1cc875b09a2010c147802d004a026440f82f7079a11ec5db81cd02c61ecc46780a71062160444a8082814f0a3c31686750d71020e0218b3b21ce0a3c1cc875b09a2026401687b3100e1ebc3f887930fc6207c17b81f9186a098405d813b00f6064c174404385ee010c04c802516760e643ad90e709a2209418a802b010618a40b68233104a309c17b881f167624dc77540438106209417b8399062a2cec3ad816d0b4a439c34b80c51a62026440f85450162029c1428eeb06ea064c2c0813b0fc21f1c06d810d0696291c53080431d8e2ddc2bc40a7816215140b684d100561e4c3e480c68107209417b8399062a2cec3ad816d005634c404185450162029c063c34301b5029e59d83990eb6439c2688099103e0bdc3e187c90fba1e4c6d482851dd629bc1ba83d50b0204ea041c82505ee0e6418a8b3b0eb605b487384d1005634c404c883101060d2c063898f14d63e542ed408385ee20c459d90e70d4219b44128399062a1d6c0b684d10056009404c881f0106260c5378fe5050a3bac1ba80ad0c4618843c787910fc61f2440380a72002036a041cb3b07321d6c0b690e709a200ac04c881f05ee36a445b87930f661f8c3e488070f1a09842d8813e804b026440f882516760e6417b90e70eb6361475784d103a21504012857b0b6e020c698831500561e4c3d987c9100e1e341a58dc48107) (q (ReplayFast.packedGroup 6 0x98a211ca6514c2007c504892311e20c7c4a188f3163a42ec844806b0c2e0d1469d8a4d07f7127c17d84ae863f08743368a6100d6299400f8a09124623c458e90bb2112432c1e087d111f622a45e488f3104a2de43a989431b8e1dcc66d8651063e06f452683ad89823b6218fc617068a0be400b81ed219e44bc44f90710513133c31342778c2e0d14897886703ea0bec3b8907107fe0fec5cb421d80d6299400f8a09124623c458e90bb2112432c1e9880111f22b3447987b916f225d452e8c73133a31547b1865880d7296c6e3806a82b308740e9800f185501ae00f8a09124623c458e8975143a298453287770ee631cc66d83c70dc6297452f84c90d821a3c7c5813b0706450426b8da30cbe01aa061c5230c1a33a42e3401f94c2007c4ee8351160e007c4ee81c114c20d445328943163a42ec06183cf02b2298c3a688f311f623f45b68b3b11521e7c5bf87af029b0e640a6822596e239fc169415994ca2c7406183c7060625d450e822516aa371c3b986e318e61bb452e8a5f09921882061ca652176007c4ee89750eee1dd459281590186298a0acc1c114c20d4453289430e9a40a437788fb11fa0e94454879f07ea0ac40a6c5e5217e3602061c1c114c20d4418187530e9a23ec47e8b7311521e7c1fa83f105621b7c1448811106e21d41d6806302d605bc30a87172146148a00fc975143a29841ac80c313ea0d3c00f8597029a298c0ac894d01de10f41c58cf30ac50566530814d14c6299451f8d011499007e061835912ea28740ac83b3129a007a0acc0c313ea298452d909311e22c744798b3b16f20d644ba8a1d06062994531815901de3724859890109922972061c30314ca2984211820b14b60534531831f0e9a23cc47c88f116762b3458e8bc9217605641258dc90eee0f1c0618a4c82b30564531414d86b225d450e83b319420c8c4a680c5173a1e0468285a5029a23cc593827688470d644ba8a1d12f624245b68423059a298a4bdd0ef12f60c820accbd102b21d6a4bdc975143a0e2c1d98a6317a21d6a4baca6512ea05324bbcf7519422fda06ec3591eea328406e497591e22c746e38d3692e70f3459690211a6d18be3a0862f17d1110617486b30f8e1102298c1b91ce20fc20acc10d14c228fc4a1831f1b061d341d283a711e62c9c59d87570d6a0ba43e381590a9609c42a84159821a0c7c530874d11e62cec3ab83a512860e9c35a82e90f8e0b4c5938753083a056400580d90a61056659d87570d6a11b4315815911cd0fb674a8083009e0fb411b496b81de489a4b0c4cd084d257e3b6838b1e792576425849a92b31db44aac38104da351249bc2fb07ad230e3a98a6117a23092130c2610bda0f4a130c8f311e22cec58e82610ee5196652e861f14ca17b452e86f70eea39cc342850123c20ae4201849b107a0902310c13b1f15117e32a86590c42117a440c57301611e4e28f8f048d0316fc3538cdc87371aa41cd890482830af40a0462598ba1b7227ac42520110ace825843d0c960c742b140b18162230a061ca2f14c23afc4a180c31a9611545cf87410a7203e432b821505660cf41ab89f489870d645aa80f5200512be29c883082830ad4261413b84e609b40a08019094a12bc09d44c38cfe1a0431284c309ea175424d4423863e3b821f5c6b505b9059e3a688fb16e6059c5b44329968e1e4a18fca61063e0d3c4fa431f926e0ca452d820b14c20c7c3a98bd111010ca6530831f147e1d4c5e8893712861d2447988fb16f22c9c59d88a91efa300435586b50eb60cfc1c583a707d60ca4033842310f2020a194c54b0aa203141948e4e863f298418f8a5f0e9223cc59d8955126e0cfc1928f791ac6296a18fc93714c20cfc2568a5b0e9223cc59d861706a227740778f7921de0e2c0f2907108260c7a4aac35113b925466c789458c2e2c8436e424b8ae6092c050493794c20d1450440a38ae6198c051492397de2982220c54f08820362472c74d11e22d643ca871e919b29246128a46890717746e3912d0905230e2ad855f086e039c03c48c1827e155c32548bd81024622457c617172a0aec0de418b8d6a185c0c54389887a0e22450c7df02bd225e3ab875b21360a4426786f4912b148460a4881984643a2434c0811031114e2b180c508a5028e05182ed003116be24985af0b111a5647d88a911e22c7434a4867a0ea3ff43f64865837e336209cc2fb0271006e2df801a90c32be46c541b5836a0f4419848598bf217dc1cc484b87ae21b2420c5f30c2e2ba45e4881d09822d6c19b908b0b12116c2b2483b85c6335a41cc5f3163a20745ac87bd0b161f7c09c48358f8e0f02417c52f1212240c4868883103a22a42a6858b193238d405680d890571c043de4805923622a465d8a2d014a280a0afc0ad02be04e23fbc7df07a51fc62dd8917122a246c44188a915e2183c0e0841482f305e40e347ef918232c433e867f05fa1f5624c849304ae1c823e0c9151042245c44185b30a9a057c2c547bd8bf21e8c1e941e38442078a3ddc56705a51ede5be87b38732301a207c40f0c891ec640083d28a4b033c06b87208a170f34542429d81da05f46c8424b80a60d746548b5e84930c0440c41298fa20f02051c05306b6142c03c80a3085a0924110886f02510926124829d0495142e21b8525091504ae28581ad0c06068c09547af874a) (ReplayFast.packedGroup 6 0xdc433b825b04ba04d42ed84f707a6105c22587ea84672a0451283cd0d4a1a8c30c895314220bdc11988ef103e0dbc65986710b023352477ca8111c62892119c3cd0466238e48a8c6e84670bdc40f882106de32cc119825d0a76176a09bca2505fa04da461c821118612642c448c3904220c47a082fd0bb5225e064848690cb16943b1871a90c3294c528869b14ad203e2ef86190a6a1d2447988f11c1220845e482a305fe3bcc75f849303ed1fc65398a790d3229aa3ecca510d32293a3e0cc9b19191d1e539869b14f11bc60e086488c47187c806919a8bff187c37c8b108ba30e9416e410382060062030c5e90c45017e030805e80030be400041958e8a06522bdc5c1101d04ee86d813a80071a6c00140218af600820aac57b02a912e62bd84b8896b15ec25a44bb8af612ea0abc57b02ad16862bd85fe803f168400f459d8b3a007a0a8c151003d051e0a3801e8b93172400f45cd8b9a007a2e7c5d1003d16562ca801e8293052400f414f829e007a2e5c5cb003d129e253801e8967173c00f44b18962007a251c4a3003d12ae259801e807b12ac00f402b805600f203ec5b100f90e5617b83948c471bb4311422b8b7e1d1a02fc05f04551ae62ef8b3c83bb077453f400180021ae2359c86114fd11962328a248d5f1d4c4c942ab8b560aaa348c52f0f8119061a286ae8b5f230c4a945a38cbe2b6a09fc559027d131e26388e28b3714bc2d74525805614920b0c65d02c1122e3ec86f0890f00bc3594481805a1a421d7c077075d0f7e8fa8a80870b0d644bb435f86ae2e22176c66305d904c61ae813084df419c540417da2ba29ca0a1cb1712a504ae2cd801e80930d141a889d5001204ac0248a028257281c095833f00121d246a588f101f22c7419e83c717222852095c009042a04ac50184550e9223e44788acd04dd04ae1a889d5001201260248a0f19b6419a094c5a3003d037e3a4845511e22f247888ed90e021c0c0944049867e37441af814320ce014c3318009140e04ac46c80df14161d2447988f111f62c9c58e8bc91152320c50686c102fa28141c2804909160244383842d1e02436c43743858a2614a441f9141188505f62a085451dfa120400f84490b4a420c24340df81be05f20a1ca150012050c0beccff1419050e5038573140a00246e8866305da0cfc46c80df14161d242a288f1003e2f2473d80f90d82190400c83db029e050c1c285a081bf1b0402986630ff238fc4b381ff085e450456d886f0eda037c0be812486bf1fc4833835f0ae60f7c503435f971a0d7c46c43df9a0228121afc89720ce1fc46e880530cc60cfc503812b001234046308b91140a1b8c1ef83e719b221941af801e91b32e340048282912f28348338ab7140d1fc6509834514fd04b61628a7914e629ac639812d15b10f8653d8cdb14fd078653f8a470b762a044a9866d0e262954550852d101e372c51281e1003e233c1d287f1097a0b4c45f87ad122e24541f088831676225c80f48cf8a5a16ec3ad8cd91212240c0e081b911062f3458e8b590a9a15b476b882f8f4619223f8c5bb12a603dc1d28c03078e1ddc5fc89171236220c454901f099a183423484ed00d507862dd8a811b96289438987f10eee0f1c73386e309921e8c2968953117e16140f088ef0f8a29ac41786bf0eb604ec7fd48c3805e24ec84b893e915b01ac68541958b12163c0ca8dfc90cb16ac509486181822182407c3a710c91d1e35a8b75139a229475347059ba614d405a8ebd0e8e203c2c5444788b61c14223488b8382020a200c0ff08b610043e9486194ae2a8c01a470585761c12024c66300910d6e1ad866300a604aa41bc2fb09251fce20990b682771a3c09d868c86971c141a588d887b329fc52b91c31549099e13983d904cd06060c08d068fdf152c2a680d30d6504de4a98a2514e604dc09984928baf0ecc2eb47ab8ab21daa38bc4550a6a222a206c3cd1c4507de2ed876e8233046429a871705fa0bfc20687ef0fe622b446d8635161e07da38bc5350e2e203407e88c50f551dbe3b785a90b191eae33f87ab0cf920ae69b80251229205622a86508f63077c58c44e58f62097a16cc4e505b11c5e29a8f710ad91bbe28880188cb3070430788a3163a35b2328c861204d190e0dc83d107e1036e06d83148c43104c27344938932124c390453d8e9a00b438981f503da07cc4788df511fa1e7c4788b1d11e6209429784f70a7614f440a83ff08021f243108a29071a435c18881c1037e036a310c5e30b0b20ac3b940b19a8a02c2257c3451f5d0a9e17782a68847189c35d8729037e233c1e883cf1da2020218fc60d19d20e74169421d871645041fb84bd037e0b4a09fc563027e10f43218c2880d70b74830401f863e298400f8a09068a01ac531842314ba087452d8a65128617042df8ee111e623c45b68b3b163a16145f190bb079e0b4c2f283990e022dea211c01f141201ac5318a6114ca250c130431f94c2007c504806b184a298a130c3a3068a30943a689050b8216fc4788b6d0d522c742c282dd21760f3c130421d803e2824530834514ca087449c8a4c843b007c504806b14c6230c532877f0dc626dc0edc6bf0d1e346434684d5183d01ae530801f14120d144ba8a65124623cc4788b79104a2c7485d90cb21120f4c400806b0c2e0874336831f08460be40f681db225e))) (q (q (ReplayFast.packedGroup 6 0x15ac200856c862b29543a288a711462f3458e8b5916660c5223cc4cb09a2133c287883e88331a7c34e82d283f72a8452a889905f60be43a2800b14e6254c1ea81fb073e0a2c5408407108a10641e881b907e510663e680ff0ace38947504407963a2d643d641fb94fe29544a98697150207ec1b684cb09a210645d4883e86db019c46886bc83f71c4c1818aa114aa2a0454f8c890b4a07ea185caa114aa29cc4a9857b0f0a0c2c1d188cf15010c2e50885bb14e60d64540830b18c21bf43d643158e8a2954550882f0ad90c2e3a28743122e24544418b3b0e5e15343ad830b142107ee40284670149077e6c680d78ac6101c2af40bf891a04aa047c7450bc632943b9400b86da1d1418a800b14e62a043148a870d4a1a8c30c89530d2e023c05f82f905f6391448b8915123a220c60587b90f3e077c185830701ae149432183ef07e20c041698567100e2b843428495080608cc806865a83bf15342de84870a9d02fe3148a8700160c5450880bf144a28442a0862906b20cbc23c4171896601e205fc315144a18a4543869715e629cc35186a500160db404780bf150105561c381fb0f6104f685d8b2507a502fe1d985a50e3647a443f408f944a2a043148a73078e05c409e8a1115e60ecc1ac905516aa05dc190832315621ec40ef8385011e02fc0aa84b2827b1d144a982f905f60f441e784bb04660e641a383d305a61f8c22c892901ae0e8459388830f6a229409e85e31c6912ee37e85ed0ee6245c48a88830f7224a418082d3100e0f5412f849515a905c61e883cf078e15043a28a250c52254c4f284791422035417c82fb005211642de83d3090e1bf42f692a080530f441e789bd0052178c2f687f7027900a606a834303820f441e789bd1832070c2f6888900520e840b84479876641545aa80f506460c9c1ab8ab086db002c1b68a81062a002c53986a50c32203448b8e45150229cc7698af70bda17bc30c8831117220344628921079e0f4c400844b04be074c62a444b87a620f430c8ad51856100c28044178f761dca1bbd0bb0ace1dd218ac00b14e61a943518377150217b42f785e3062a29cc30c8953079a3b4c7228917122a203473e881f0f7214cc20b825b04ba089a20bc36f18560e442ea437794e61864352800b0d460c545408361243a0dce247891686db14b452a431595023b4c17e82ff1a2a246c4548aa106290da62de8c30862b2a041e6829d92a629545fc8e3508b61c82099c2f714221d144a987691eea1d9c2d284b30bc631bc461891480f71df466a89150a76207c1b8878306dd002e3148a87148e29cc54087f10d2e002c2e5876d071601ec51283cd1c8a245440f81a70ac6157c09b801f025e493c7ba8437026629520d3ca81144a0f345398e45122a1ee440f891718163b4c1c5861903f212340fb86850ab6096c12e81a70b3a141c2ee8a81079a29cc722891d0f3e29544bc81070e2228dc2b989e5038231b41f98405069a0b5c28989fb0cc61ce20d3c17f144a0e2c4a9812f23ae27441b8924f030e069c17f831b067a085432d849f14a907e60959123003d07de72c8bd724ba167209bce5909ae2d944c8859d185211e40ba8cae80f7172c3b6838b15022bcc8a0807b13ca29540488133946e041e5398ed303f2320a048c57316dd01ee540807b078e031c0488916818f03345394091821a172c605809114a9028e46f89790b39024653986191da6320c6098915146e1ee43298437091a158c3428d8d1ac901ee5088343038229cc1988a80801718a45438a4714e62a043f886a50d461a5c2f18133026e002c1e7877b123622a40fb809119322a042f183cf0ef6245441081f7123a1e7c3dc891713ca0aa400c8a25148e29cc4a982cf04b2041c508807b067e0d0419e89fb14aa088429a8ccf0f1d024654085e3079e1dec48a8821123a1e7c48d88a90f72245c6058a25148e254c0488c9913ca0964508807b067e0d044fd80c7146e15cc05183b7053a1db2063cc1314a901ee413861900021ca419982e90fc613dc063807a84b30ecc4a641f79502178c1e7877b122a1ee44108917144a29cc4a985a50b5a2bcc19982e914221f8c2d6861900f615fc7a880c7906e203203dc07b0d0a096427b876f02722032005c1370c522a1c5238133144a2a042f18a730d4a1a8c30c89530d2e07dc24b8773122e245441387b90d0a0da42d285ad0eda2bcc1998301071628443e4880704be002c17c81cd061e031c18a436994e6125c2f18773122a20842c4853514a907de5238133144a2a042f18629150e29cc35286a30d32254c34b8c7312362474454879f03ee0992119c1bf03721c7a0fbc9530b4a16b43b68af306020b741c58a1110320f4c1e881b90c860fcc1a082e6826f3b4c54041339502238c54083cd06c2178c3148a8714e61a94351861912a61a5c40f8821026607dc33b858d026e16942c1876d07160dca0fbca81079a178c4a98a730d461a94099877b122e1ee4410881f06c218a454387f10c321a5c342844b04b609742d285ad03ee1dbc3b682dd07f204d41b6836907a608cc20b84e91eea28dc25d86528267208440f85e30dfa1bfc338866f026616b416e83d3026a16443a28376826f162c09b8cd48b1b1d142c3837688971a142c4825d0a7607da099c6fd0dfe19bc2c6813502661c7a20bc6a30d4a0ba416e861906de) (ReplayFast.packedGroup 6 0x4502002ca730052001452380ab8c3e123c48b80cc80f70ad4272400b886a1912002c00b14e600a40558ed3019a246c4548915103e245c605861f14fe29ac34b8ecf000a289466f87811a32042c51b400594fe29ac4a98697079a03542ac8d450b96284413e838d00f600141b7869d02a608241278a79054e197c28240d5879a29fc53589530d2e1db43b3838b0f020dc41b787131a32096c1428a3701aa132c28b836d02c6099206acce9182a13441b640d1897a0c5473940ab8e8e002c53586971a320b1a014c00b14e607ec4f28a81026627ec01480d1028a07043a28a6b12a602ac1e683cf07a228942eb80d514fe1a6c35481710202229459d875b0bca0e9c20b4101838205c430a860f1d0e1edc2f485e50782012c48487d10fae04020b8c91512362cec45485e50c1d02ae1818541069a07043a28a6b12a605c451285d701aa29fc34d86a9078a0e9c17482d300ce1f1c1bb8879122e246c3eb88a90156012c04141718382254c722891b123a22a43cf90bf02e105160fd89e5026627ec540800b14e6254c2688145144a0f340b891e9108905c61a681c12182455c77183f107220db20a2c00b14d607ec26880d10052279409989fb069a1d1453989530bae29fc35487550b820b4c54081c1066206d41e78399117e2952068c00b14d600a409989fb150207ec4f281c10e8a1d0c53989530d2e284400382f905f6289406a81450b4a046c06885dd0bc6077c2ce411b87160e8c3b68a7e81a30d3437b8c73066206d448b8915123a0f3c3eb88270f721e7c86083f70236034417482d307ae1ffc1cc825f092a1a1208dc11b04620c5a0a2ca730e8a07ec4f281c1150200a40998007144a035450882fb05f227ec0058a6b12a605140b88a7f19be1e043898177073e0e841b64177869a070419881b5079e05dc45188450c1e4304128884d0d7905de58e8ae90f6e0a1c280417194220d340e089530d3603dc5cd8c09078a2424481890f07a21f5c58e879f16fa1edc1fb844f07a505164f281c115023b4c5508b8a81ab1a5c25e84cb09a213143538a7f22821db42e585e30c223a442c4402983f6279409989fb069a07040058a73148e0514508800701aa05c401484cb09a2133c5c24171851e0a445c090c0805305c43898a810d9e0bec3a2895306da16f4014417195021b3c53f82fb0e8a1a5c53c8a9f0d3e1a742d2802980520c1a0a2ca4715021d0c0058a6b14e61a5c0a2874714f21e0453f869f0d3a0c2a0a2c71303f6291c4f2813313f60d3454081c10e8a002c5398953028a0cc47228291122e245448d891d11062cec454879f217e0fd416d817106d20db20b8c5bb0bca32620a2ca811da6002c5358389041a0c0c0fd8a47026627ec4f2874514e6254c34b83c7079a28940b88a7f028a070c209804b146e1974322417195e62d542d2812f02ee023c0b841c387a20f3c1e6834d03821d142dd81c301a602bc3c287e7073207542f691588713002c5358a810e863b4c1c4865d146e140c52a43f995020f3451283c709860afa1c4c6970c8d051635486a70b760e22099ca8103f627943a2800b14d629cc4a9869702661d1c35486a70cbe051452386cf0b762844105864d08260e262a5887f164e220c58e88a512123a1c0ffc3491c8905160058a6b02661d1c34b8bc1001629ac09987470712197c11481fb13ca1d145398697142203dc17c82fb06862efc0ff8209028a01e421e8644828b1a9c354869b13ca07044a9815b0f0a0c041ea881907f2435c0738145109233045e680f914aa2a842b64389944a0bdc2568a10826707ec0058a6b0d2e29fc0998389144a0bdc508820b0ab243a446091691ee90e265408cdf0bae1e0432f864713ca28441a1865f041235143b69141087a114c4118b1d018d04ce0058a7f150207ec4f281c10e8a29ac4a98697148e04cc50882f706860354512838903ca08242348a9f0eda1c4c1c59141062e12f44148825110e211c49490c106d911a62d289bd0bc610662e781708713284452389e507122a844de43898b4a2efc54f42cd82a2007a099c1fb148e002c53f8a8113ca07043a2874314d629cc4a9869704163b4c1668a25079a345422190e9122e2474062838b1eea220c3cf83f3097a153414585bd02660db43898780857f175c1d98323064203d40aa41fb871207ec523800b14d61a5c68c87470f0229fc66f855d057e49621c4ca5515023b3c3a28a731c3e28da06ec38901b90c56127914107010c2e0c6813314490c1e53f8a810e8a254c34b82f705f20bec18387131c8a0db448b888312510c1e5128a8114f21e0454f8f190ed2245c48a91411106208425989290a9a00ac2a541fb9502043418581fb1422002c5508a730a6629fc5508a55021a1d145358697179a15b405a841915e60c1c2d28315107d106605a80f914aa11e453f8aa10a8204343a18a6b0d2e28941e68d3706b2037418a891d1c6a1e7c20c87130d3e1e04099441994fe29ac4a98a7906da21cc4b3828b052215d402b8bc307e50c1e5e6856b09da220c579818d0b4a1e042a586890e263c1c26341fb80162a8452a874514e6254c44c81fb10ea232420c8a8108f21af425d850f122e24744418bcd0f3e15ac276852308d21a242a7860b060e430225dc2fb15020c545508a5510a212ec5e68533922e143e769877289770bec17c874512a6)) (q (ReplayFast.packedGroup 6 0x8f4110411186320594088802300421db434b832703ca158c2098e030e96068463e88f1048e378c5a041658632044401180210eda0b642b1869708260c9c0f2835f0292380c3a581a118fa23c40b28a6686bf007c72c859c8633008c01083190b4a172c6a2836306aa0d7c1cbc2230e990d7e01183190b4a172c6a2836306aa00843a888f311e223ec4108b1d11520cc4179435593d227fc12389a0866314d459b85f31f910bce12387da85b341e457f876c85af0efc01c4293848e18320fbc1f903ee156a11ec3af047a04bc1e38b371762296212cce310466183a123c5df0bc62962116ca31006e293a09fc76d0d8204fa111c8f1163a08862f1921c8423421450d420f866248720d0cd3314dd04463d581110f01008e0108023151a06841c583b30ec603743b0820f1eea2a343b1814b13ca29541d98a2507162a041e6920f1721052e077814a841f289454083cd14aa2e4448e879f18da279467c80ef034f158c5b281c4834325344f281c100462a34336895315021e0436081110eda29ac2d285cb1a8a178c1b189fb0c2e295429a8bcb0c1e229c4518bcd163a21043828c6f00c620e209fc7811519008e01185a50b9635141dc894d13ca2a042f1865914e503767ba83b30db610f4045c3970ac5008e01180ef129a03747ba8a55029628dc09f8a6a8047008c4f2802103420ecc5408a250716022c6368845163a1de42f18478834341e4011c9e500422a04011838b076628941e68c6d03422952011c1a7022229ac2338a810e2627940e08a7312a61db436c8aff0dae056c078832706460d5c4fd82111562008c0e48a551542088451290370e461cb410742219a6e245c48c891b179a1efc4548e7f0c260b4c035862d1a85083e5ea838720aa05241e384b90b422b1432841a7946e04440abca6b14aa04fe0838a80823300f40fc41118da21564614813f0eda01d403b831d1b7903fe1a889de8043008407f815701ca04442e98075076604643864021867e03fc0ab80e50222174c0d3820f086e156c03a81c700ee08b41e38223067a33d411080890042194c208878105e611d423b87650ed5008603a84a7094200842d081b10031088e03a80f913a2088c0fc84a3035a1672116c35113d22aa44ed422386a2275c4ed89e9079a210a107c5d300aa15e4222832905b210f411081fd06be0914332873122b5069e27085790abd055e08885d300ea0cfc67c80ef04b225340d381fd0ac6135c218886f198205ec0928239067a4a3c62b81570c0604aa0d3c0ff04b2061e0b9834f13e61e644f64173869e27fa0a5c4370459044607f833f1eea2534191832101e201e410380e481ff069c19f817301f2044467c894d05423dd46a28a5501fe42bc19e83c701222a041498815146d03fe08880ef129a33e41508d4514aa0eec7ba8259021a069c0b980f9060608a405081fd06aa158c41684310f9a02a466080ff030e055c1494111867e27941a689fb081604447ba807901e20c8a088c33f13ca0d344fd840b1a8a044419184e10766083c512411193ca0d344fd840b1a8a04443b6807502332bfc83c41118766289408c8111086e083a08cc3b3144a01d44f2834d13f6069c5358617081635144a983030d2e23d426d8a9b14f207e453986e5150229541e685350be6052c08c411187662894671838b067e27941a689fb034e05cc2058d4502222a0410783cd14aa2a845c8891b123a22a43cf861307e6144c16b84e70ece1e0433182470e72088c1108509011212a4388420f95020f3452a8a81146e069c40a8292834f03744f2834d13f6110c105872b01e236ec7ba4173841e05cc4fd834d13ca33e4077894d0ae60a847ba8d45175905ce1078a6b067e102c6a28a8109c22954078807902e6138c3c086d70ca61db4386803d034d138e3b58ad3076607e2270c3230ac610dc7ba420f841e295218cc76b0eda03c457f8780841f2a0419f829302e70c6442183c7079a28941d9838306460c840b9820f05963b4a149c33f09c203bc4f2834d13f603bc2e58579088a2d940fc801f06ca0a4c57944e18b962a0451b8a6b067e0c8c2b18f7516ca138c00f812b0352369c346810683e3172c0508781088a456c27181f0899726c47b744c783364272262c5e316f5108e519894b0f021c4c21144bb8c96079463444b78ece44e43b444958cda00144a9867d0faa19fa0fdc3cd0efa07ec48a8257159111e62e585dd0f020a921dfcb37077d11ce2e3833311390efe2e58781174e0a963b3876b054a04ac2ce8ad3077d11a6258812a88a7197c59c444f8d0619fc37e849a848f0914123866300a9105e8aa8088881f00f4349438982920e046db8150870312ac346437795d62a3c627436d807a4aba0c4cd930b820622198c5dd02550c56346803d00f10c2e0058d3503fd0c1e319863b0c3a0a3424042db807a04aa15acda91b261b72153c6e30d190a1629785a717cd0a060a4801e84bf0d0c4f24251a2820e0a118c19d198107fe0a8859c83f714bc1e6877d122a20842cd88c283bf04bc1c341c386b2165a0bbc909122e07fa0b8c281010d05166f98a1082672a8451b871714a900160028a8082170f1c1c041018b2a05443b689812281035632f8d3501aa05240a8840f0c8a168c270812a81ab197c2ce81290b9e12cc20784b708e601e427f82ef0da900a689e87690966) (ReplayFast.packedGroup 6 0x28dc52a85351b320f1c28a41338b9635141da802100922cb459b83c712a9042e0818d4504fa172c2d2802102162854540895b04de29dc5378a5917de186412385351f4e23cc47d82f905f620844548bb10b12183c0ae84928217042c08ec11d146d042e08185cb0b4a00840248b2d166e42d43b882bd0e9a23ec4548d4504fa137c3c890cb04b1040e034802102161b043b6838b22820edc0ad8103146e2a045088a5514d605d40628563082600dc30b8133111a0c34595417594aa14d45508021142228dc01b85150c2e22fc31e8133111a0f441e781d5037a20941a08ca28207056c2d080490e9a23c45e4811900921d344788b1d02b62cdc85a83c70dc6370c0bc81750abe158c2bc8b6509ba27ac139837d08c63304288810282eb370c071817482f312a434641758af205e46c690051e7e156c0d88b6509ba27ac13984630ddd056e01e801f02af0e240a78c9c8217042c0ab8a36823b29540838a6a82170084024874d11e623e447888fb16f220945668bc91152047450a895b14ee29bc51d8a590c32267408582471c62408c29a8fa71d7e02d445b83d705d20e8444f815a8217047453b8021142a01243a688f316f229bc51d899d0c3229644ad88fb115223c45e488f9159a20942a0810b05b20e2c8a084bd02b603142af85630af22d94086812b0002177475f889f1dae1c820adca6f002e0c4465187451822115457d85eb115d047601080490e9a23c45e48b1d11e62de403490370ea6056c85a8b370ee204742b1841302f61db48a084bd02e905ee2098697170608b208ec02100921d344788b1d02b62cdc85a877100d240dc3a981a701da0b648a084bd023a104c0ba411d821a01243a688f1163a2cdc1e390b50ee2156c08e8123067a08540bd41a7818a0084024874d11e22c740ad8b37078e42d43b882bd11fa1e7c47d88a9179223cc410882516f201a481b83610ea615e46c6855b08260e0c1c59141076e12f421880f3015208b47018221219618dc31981f508460c4433787450a7d056e01080490e9a01a40858aff05b245040ad856308262d941af898509ba04ac1bd837d029e05444bc8da7034e47040f28e0311f22b344798b7923a1069e14a86690e71056e08582d9228212f4034903700421d4c0ad841316ca04ac2ee81759c0601243a688fd0f3e23ec45488f1163a23e456688f316f246a431b8b7b0c660a3c6408c730845056e0ad810d00921d3447c8acd11e2156c08e812305a20f1c19e821502ea05ee3a688f1163a331c5bd90c701be137a0bad1bf0ee240b20adc5791b1a0d7c2ad410b82920d7c2b1855b01da15e2034c021007201a408585a50b960b2c0248b2d1511042e0348781007200840858cf70ece1a5c54d815b026e05fc0ba856316ca167c0bd8953146e29e452a8a25079a34dc29086511232246c60a88e1115216a433a417b807201240d3410b80422a72034c7810072008425b8abb047a01243a6817b11e2172c6a28069163a2cdc14d810a82f71e0455d8039004201243a688f1163a0a5c010878115760a942ee817a859728dc53c8a251542225211eca3714f229ac5398aa1122108e65038a010be6379a110ca0d1406312c50341f79502284452a8a251dfe0bdc28541f1940e17cc14141a78e9623c458e844c82f7218c1628b0116f6245c605834523c904de0bf8175024b158c5b2801e82231db41db91411b1a155c79f8c851316129400c83db036103765b2869280e7157c6c6807302fe0ed407980b080e70b2c5ed8073016102560bf817506be158a03dc07b15b100860888f750ba602540a580ef01ba0ecc67c80210d9a069a08cca3b004700dc52c40218042008c0888f750ba6037404a814b0e9a23c45e48b1d19f207941ac84bd0766046409283c7048e04dc52c8d37143504de1238535204603e419e8215044208b431e8a3a824b23cc47888fd16f22c743cf8b3712b629bc5148a3b14b229dc407861917e1046604a835919f204447ba85d3029603bc06e83bb076607c408c85630dae04dc1af812b02f627444bc8d3f024a0cf411c805682cb073c2404095863204447ba823d08ce174c06e84bd07660e2c01180210e9a23cc47888fb03ee208458e8bc91152059418d866d151a02543c08a2914b21c4c1e488090a6a091c0e08d430f66184a18dcb1d044229bc5148a5914ee00e430c85350ca6091c658848d06d6164218cc1111eea08f421b85d307660e2c01180210ac6031418d81f9007a129c04481c90e9a23e447888fb06322b3458e8b73078e49141dc89e91452296453b83c91012070408a80f901f60cf424f821504250ee61e683299ade487218cc8f111fa2c743cf83f108d639144b4423d82223dd42e984bd07660e2c01180210af20ca40e481190e9a0c6433688f117922c74479882103ee059411e8095a16a0f3404a84fb1b16286a18cc8f117922c740e481f702ca088411eca29147629641e485df006a408c75f8451091507de47888fd163a1e7c63581648233174c09f81190abd05964ed89d7195a27a204ac3d1079e0f341e98a1b107a06cc07d8094827f07dc2af4111929a0084011813f022235141b1874b11f622a44788b1d11e6208454685cb0b4a1e0417983550a6a17cc85a85890dc612347c5413f827e04464a681111a8a172c2d28319004600841b183550e9a23cc4788821163a))))) (q (q (q (ReplayFast.packedGroup 6 0x1b4468c80c7018600d405186d10e2600840248541012202544ad8a3b145248f4084838d0452197c69a87491616002c05488f311f223f4412881f13722b343cf8c27013607943fc8a7711d2188c2ff83c101021f1c1eb881900e607ac7b44095804201245838b1d179231bc50b80371435024606380c3006a028c3688021009218a42e5876d071635043a588f311f223f40488825103e2b343cf8a3b145248f40848c27102e08a432f895f03ca1fe404a835f14ee01e409786230bfe09f41ba83c1039a3fc2048c0210186031c2e5803501461b443b6838b00921d3447988f911e223f4412881f159a2c745e4879f0122190c69b8a1714361e8c6a5845518223c4c75f87410a721c0432b8649201e122a063c03501461b4468c80c7014600840248035048e1d344788b1d1792038c08c86d10eee42d405884c9078e03ce37183b522820edc6de8da30cbe08ea071c74d11e22f2458e824701c635b408c40e394a2314451940cb85f224da063c0c3006a028c36880210092172c3b6838b228210f42b180c50975030e061802111b1030e01a80a300421b4402480c3018e1d444788bc9006e281a061c03501460084368804902ea320450680c3018f346450140c38ea223e45668bbd140d028e0108049006a00e43c088d519be028c1e6802100922cb416b40a39442288c37384c516f6172c2ee82a4813704d44954073837e032a034c1bf0b5a2f7a01ac06900e600d45378021021209bc50a8a29071a3ac447988250622031454084af184e23f43cf88fb115200e4389923d0452296429e8817071a256c2a087530b96157c2b989e903823be415b810321ae0f242f38868806b008401a8a1100e628941c683cd05ee29ac0348aa114aa001c69b8e23122a279440f924f025e026c2b985cb027e007c2ce84b10c0606b40d18460806b008402480730e9a23cc4788825163a2f2405181f1166e42d45829167057a1dc469b85f9143600d429a817a81470084024874d11e6209403988f1163a207c2e5809105062c140348bc911f622a406188f9159a1d4c3bb877322ce1b8c22686170d820e043b986ed0eee1e8c23385411a6e0f4450d833701460f0408685730fa23b642af83fb0392038a061c5cb0042024490e40a39a6e1eb44eb88751136070473f80c2812317740048d6f0b3a0f341014073804201cc1378a6f1d6223f43cf88fb115223c45e488f30072285403484670a8229640518535006a091c0638a770be2116c30b802104de3ac447d88a911e6208447880390e26256c50a8467116e32c408882fb01220ffc4f488770382047483140c7950200d429a8b790e2629bc4ad8619116e20c417d85f108b626741ff83d510ee214c18f89610a461a8c0d040a39502256c0108a150a821d4c2e58123012227a40e080a3078e216c0798dae81631ddc1e3895880e701cc53580211422254c0348a551542031c55d81750f02168429a86c10162245c48a891d179a3d44410879f0c2e0444048811b13ca17d46d78d8b079e0fea088cabb0b4a35143b1858b04da077a058cabb0f021b04010877709920f1c4ac8d9922820edc3b18881022202c2063c07315422954535802114220d84034800514e63bfc0638917122a20843dc81330a6a3d4440682fb02f20f3c1e881b10932125c11341b18a7e1bf433e417980422844063891714e629540998535101a0bec7a8891d0f3e24543dc88b1000a254c1b084670a823b4c33f867d09320f5c1ea880310a62b840ec863906120c141f74133923a1e7c48d88a91542008450889530a821d4c2e5809113ca0d0c0e080a3078e36bc39480f280e705e4010804900d216843a688f1163a2cdc85a81b1157604cc3c0809100e61b043b69141076e044621b8529038e04442b141b18e9a23c458e88f31ae213bc15e8bc90a6a362c263864f1bc61e4445b83fa834f0034201853e82f722dc30b83fa82f301a4010804902461d344788b1d194e028a079c39f020502462b980910abe450407682d8814705d42e5802102f245041db84370122158c6c680f3014505e62e582d902920e0a0bac5cb15761e04360876d02b645020aec15112f2237a091c5cb004217742ce814905b20ed48a084370905048615c87888217256c1fa872902160b4a08ec5a910a9042e36f8399055a1e22081c60f1cfe11ca034c02100d2040c085811d142a2a041378109145229bc5f7838d11e614f4643411d8216040c010811d142229545358a2505ee0f3404d411d80d20474360810b0206008402482390e9a23cc47888fb104a2c745e488a9160a42d459b927522ce0af43b88e31024214f41878313071605ac3b685a51a8a3a1c34a827d0e3d04863a28c1108e104760818021021607dc02483968217040c01085cb023a042c50a8a8112b609bc0848a2914ee29bc52c8bef071a186440488f311f63cf47048b0b16f2209440f8c3b1152104c5b28539184e18cc09581ed0d46177444f8394823b172c08180690042429c360876d071604dc1de8caf05320a8406e85630ab603142bc812102462ae4392824d000e30745128a01009231a2085c11d0206172c09f857900d20084024874d11e22c74085856316ca083a085c0210092172c09f855701da2bfc90e85cb001235bc17b895e8207008408185cb0216057450a8a81147629645f78bf311e105766a285cb0266) (q (ReplayFast.packedGroup 6 0x30e418188fb115238d447e879f11f22b343fe895b00261d4c1b0802713d203ac4ff8deb023a00c2013c0fd004d04b6236883105f6121c2a7830d236d042e04a810b14ed03ae1d9835d244e341419080eb096606aa091c8fd0f3e23cc5bc86a5185a2b8a085c8f316f200845258a6f187223f43cf88f117922c9c30c895b1c2a296441885eb161204fc013804900120164079899d0dd6181c08540279452008452588f117922c244798b2700261d4c1818027025a05cc1a8812313d104fe30c88f117922c24479883111f22b343dc8b2716f20bfc17e8135192a0aec457864907a637ac22c87ee826b116c24f83d704b61bec4368c2a825b23cc5bc8a6f187223f43cf88f1179223e45668b2712b603cc4338fbf0a8e0b4c311839882470d744328d048243125c29180d90f9621e2088c8210a9a057c7a040958e9202544788b1d022231cc533411191e22c7404a802100261c4c701811118ea1e8c47d88a9179223cc5938a510d1614b45848de11bbe046a08ec5470a61046e85d88310f6e02d43788612822333fc52140c38f6e184a04ac5e30129029661c80c2812b17bc2f685e914a2293c74086f70e92224c47988f911e22de43dc8acd163a478472290891a2a00a612080810896200441e87fb1ec637ac0ac4027a2a624f420c4013804200e43c08013012a29e4523811b004e1b1c3b385a5022200a42f1877316c2029452a411180261e0401386c70ece2bf40c184d9012a008492c81110779018625982da804f02545358617023600845238a7912a6004c3c0803914aa2a8429680271a2200d422d8a1111320184458888311fe377c17480cb1a4502a61e883cf0151046e04a8a790dda00e2088c2a104f102563c08013012a0444371802109b201243a588fd0f3e23c458e88f3104a2c9c36387670b4a2bf40c1838b0072190c2628d1500521434511893314020ef4099827d05320a8464582790e1e119415484211f750446363876715fa060c347868d05322b4c03c40958072008408880490e9623cc5bc8bab02360474090809514162dec3a585ef0bda23cc5938825026623f43cf88f1163a23e44708775211204b4091413385ea24a2096c5b90a3e3eea091c9950c0a45f41cf846e812b008401c81110092046c08e81210e9623c458e8094824301243a588f1163a08fa08ec74b11e62de45d588fd0f3e23c458e88f9159a29145348a0f16f6185c4498825164e2de402c87752112090423d82771252377c23f411b80721bb408880391d5600846bf801300921d2c4798b79175623f43cf88f1163a1e045348545023634dc511822f0b9e12cc8a08d9a82371c0c38085ef0ee20164394886708ad044600987810072008401a81111afe345a088d0350b4a1d2447888fb163a22a4743811081371b1c347868d11d6495c594409580261e0401c87491a2e2db401a804902361d2447c88e11cda23cc593810311f622a404d877b1c6a0f441e7809481371d244798b270206026a08dc5ed0a321e5a088c74911e6208481a80350b4a42ec63785e3050a3d0445087bc82072d2c49f409b8222002201ad0350b9e12cc7ba8d9a80271e0401c8021006a29e4523809b14e6187c0028a551542320c673852d014a245451b8a250026051204dc035007200845358a730c3e001453c8a551542320c8ac812d169e3cb448a891b03a60b8c454809a814b18a489e818d0b4a0294508409b948e2954550852d12c638d441880b5090d00d63a488f1163a00d401c8781052e00a408d40358e9200e408e88f316f22eac47d88a911e22c7447c88e116da0b1408181210eea318c01a809b07ca1c72090ca5114ce17a471a8060806b0b144788b1d1a2a23e456688e111e61ee45bc8e0316f62c3c63191bf013619548678034823b23c458e8a711906294a08dc039120e046c6318210823746f469b8a2282232de44128641164e1b2c85d86f300b20f4c22b847b125100a689e80290b9e2d12081c0390042290c52285d9147903e62978a730c3e0f34002895303f633543be85b305fa0bfc48a87b9092903ce26388bd057a0482076c2f7071a3cec61340e387820f4c410882516f222dc2578277115e069c06540c785f6121c385863681872674169401394e60014376801313f6324446e88db0f722c7483d87751a2a093c1e390551449004e330844304161cac0bf873f168a004a058c3b30e5501ee1fa90bd07e101de54d807b00ee30a2054c3d307320b7435684f48147133c2688c8c81371f64529409587321814356871c811714bc2128f1480f72a6c18a4073841a2b7201acc891e321b9c843819b00f5008601a808b00421b1c46a8d190f010086039803501162a040108a11000a29cc769861f012a289417b83cd0eba34544e18917000e203424681530aee161c0fc4095806a022c66f8be10f01022e0398a810042284401a80950d8e23543c0809b144a0bdc1c683cd011631bc48a881f06de093c349868f19161c940058645087a12d2045c02100e6026c01a809511aa1e0436385cb1cca35040458435150228941e68a11071a1b1c51b8a5508aa10345c88ceb13ca245407c881f000e493c32f85a3025e34d40768cc0813701cc540809502ea178c01a88d50f021b1c51b802114aa115401b8651179a0f1c48b90b501621324079409580e60b1c54040918ffe0b4a039c0350146) (ReplayFast.packedGroup 6 0x3b403d8a0b0c0e219c08e41218e9223f43cf88f1163a23cc50f8a011266219c3948059164a42ec8448456822303a4009800902220d3c1a88121067e002401a80130d821d2474f88f10bba2c7468a86e3070201842e784b30ec601e419082070f0e0392090c0d10d8227b44eb8749070a23c401e8101163a1774153877a82230c0c06886c10e9a23c447e8b1d0f3e044469b8d8f01622bd45928b910bba01842d285cf096601e413e8a4f023b0e643e1874d11e62c9c5bc81430c2e10ac16989c110aa09c2088c8f1163a35bc3bb4101896603e6360806180c230a2074c02115ce3a7a068c6c102ae0344259815a81a332148a08383070e0f6c136801900f212c42e78280817301842ce80ab8b9e01e2047c08f1bbe02aa058c1bf07220fc2055c4810c4e1fb2047c61708da180446487ed20e2109435d40158c2e1d344788b1d11e6432c02c8e0908f60f4a004c00914e600840028a471502254c00a85e30b4e14bc0478a111da635b407c8af7122a246c05c80a5915209aa047ca470a5e169c54085e314e63b4c30f8d6d01f22bdc0478915144a04bc3dc83b3171e19fa00ac0090042001400a8a81144a0f345398a471da6187c7228917122a246c3dc88a90cfe097412b811d1542220c1e68a47101a0bfc14e80278b72122200ac00914e62a040108005148e254c0138629002a2844769861f14aa2a840558c830a5a245c48a8e1f117e220c5e687b90ad619f422d8adf0196323443685b9093500560048a73002600840028a471502009c368862915e616942e784b3038601e44f282bf041a400c26183f91da60314167861f13862954550896d09d22b7c3e040098012009c0108015014a292c53b87490b4e14bc51488f311f223c447d8b2710422b34454854d04d6031430f88e90322042417f844313fe21741238cab0b123bcc06c8497106902963a480150446002204bc097143100560138015014a1d3402480b102e5029600a80090042292c2d3852f14ee256c1b0802711e623ec47488a904d6029450a8247017320842978589009e126406587e0814b14bc2d388f3164e153406288fb115209ac47e879f11f22b3453b88e91042256c1b080b107661c6c80189ff02aa0d6409789e910ba3d042c783690dd2178416f88bd1c4d00561b080090026009c36880150a5e169c70c8073122e220c5b6854b0e9a424c209804908a627e2039c5a70bc62cdc2c285f90fbe013c45288f31a06183a027c52f164e044200ac009004212fc68b4009804e004c0048a77002a241c48b878d16da28343a68873069e27e200ac361001200845218a771296004c01386d114a217a400a8049141a1d345ec889911e623c447d88fd08ba116c22a8825163a2f24454879f14661e8c06a80b907a60f044fc880101961cf413181e708ad005657985a5096632ac0e189e08013187c00480a5004e004c0108e1514b201cc514801510e6013a00ac95b00261b440b989ff0e9a31e447988f911e223ec47e82ff05fa2c9c3dc8acd179222a43cf885d002a035424f8bd8802b17ac2f381350ade19241b4867b071e0052039c009014a29644ad8013004e1b440398049142a1d3447988f911e223ec47e8b27104a2b345e488a90f3e04cc58480d117b2378422d8a3b017227fc42e80d507a60f04065873d08b20b742668b2e81ab1fd47298530817319743688d35017222ac08086031b4e149c2838739003e0bbc20c40d18e9a23c45e48b0911e62094593813311f22b341b0895b0bba17ac05c89ff10ba22f463c82f905f60fec22b8c95073e2e94324407380261b440588af302e616942e784b3192601cc03c404f8212012463c4009814a009c00980d500921d344788b1d01d21d344788b1d18e61d344798b27020623f43cf88f1163a23e456687fd0f7220942ee800901721bdc7229089078e066c068812113e617b409983d307820b742808bc70f4e013a090cc7905f20fec28040d581aa2e34074c3b91c89035600980270da200840588af30b9e12cc0e18079057e0394106874d098623c41e391e881731b4406a404f873e1cf40f782df05f608dc4768287009d02960108a4b097e2b9c6644027804e008452380a5150229ac00980050e26169c29785e314e6254c7698d6d15ee2ffc0478917122a246c34880b911061ee44548ddf0a9603a483d826b0c1a107403581d704aa089a052c027150229cc0108a47014a04763a280aa814b009c5408ed314d63bfc5398021000a291c04ac95314aa2a84055896f190622fc05a8917122a220c5e687b91bbe3bf483d867d08b6075c4ae40278e92008404a8a4b14de29dc30c895b002623cc47d8b27104a208445480270a5e169c647808b1062153408e8049142a04cc052411d815e169c29787130606091c71a8c990b120484306410b837e05ac04183f707e221d41578398804f23ec45488f3004202545258a6f14ee256c0858e35004e012450a80a596f202944ce8b270c3201640964027821602545378a770c32009c075c8f1179223cc0108a4b14de004c19f817306a227a41c28e1514b2146c77e84130a3a112433180530909009e04a810b14ee23cc5bc8021149629bc61c830311f622a471a8b2711e218644ad8e1514b220c43ce80b5004e28a409f82a3037203f40918440804f00845258bd908b61e7405a88f117922c244798b7914de))) (q (ReplayFast.packedGroup 6 0x183c30687ad07d21edc032808b10fe08141f3821c809f2c9c756804e80e3169c2f18c8f10fe22145938b1d158622943d18e870c1e38c4119861703ea2b92000c0350092004400980090d8200843a688f3164e0004525852f0b4e152c20980710c8a2ca432e865f11d648f4121809b19161c9405d8bd480e301243a688f3164e292c50a852f0b4e152c8b080cf11f622a4135895b104a29bc0cc8c27048e013e593852f0a96107445b8733009d0006010803500921d344788b1d0022004c00486c10cda00042f18b370ee60f1c371805300c2025c2d3807280c304ec128405392ce368c32f809a800301243a688f1163a178c59b88fb115223cc41088250bf231bc0308a05148200047438cab0c1e1ef40df83e30fbe1f1430b80530e8a0b8418840538b1604e470440018e9a23c458e8c6f00c22904502893b0bc623ec45488f3104220942d685a900a61d142c0857f095e1dbc16e80010d921ef2029c5a90b5a1d344788b1d18de01845208a05127617e42f187a3166e23f43cf88f9159a23cc4128d7d0bee161470487c505ba0bec11a839f01c60b7c5ae4035801201c426c8011004200d4523852f1502169c2f1801300a628940498c6f12e2245424690d280e300d45358011004200d4523852f1502169c2f18303001219b40298a2518de305448b891512361a444418821115215342a58ddf1e82162464c841d015a13ac24e80d90f9621c2029c011004200d4523852f0b4e2a042f183b3040a21fc451854d193203145f589e4806b00440048013004200d4525852f0b4e01dc0b98351177227a453789490e9228ec029866300e2296203bc011004200d452585a70a5e004c00486c10e9a23cc4788b271792152c20980770c8a197408c40778022008401a8a4b0b4e14bc3a688f3164e152c47d88a9104223c48b0895b06060024336801314de377c20e807714520a8c04185891e821834275849d015a212a041c5a70a5e1d344798b270a9610746ef894911f622a413588fd0f3e23c48b0895b0e26178408586171c1205c405787c310ea222c06c4077804200d40088a4b22c203142d383b306460d641ab835480e7178c29788f311e223ec34a8b2710422c7445480270a9616243d185f707fa159201ac011001219b40098021006a178c6f385a70bc614bc0398917122a246c44188211152009c2a6854b0b123d04135860d07fa213c0af406191e22c7403940358d821d244788b1d11e6208459b8c6f078e28645798b550b4a04bc5d88a3c8023002400980210022034401a8077000e0184512407781a21b0432f8d350aa61fe43228967038a082421785a30962173c0a3876d01722f4c031c0450c050186010801300120044068803500921d3447e879f11f622a44788bc9163a23cc4128b270d8228a450c8a011ade286c06a87a3143204cc49991db1436064c13d80271612116c32e83d30782032c3fc82dd03ca3eb201ac6c109b2024c32e8971007a495c6148ab3015500460048013004200d45408a4714d6034451283cd0022284417b80610eee185c1b94061806a2a82008c035002600240688a2514d62a0438980210c2e2a8403084bd079a1ddc48d88a9122e291c4a98a55091e14b45fc8515117e0bfc17e845b002221e429188510c2607043bb8917179a291c4a98a55091e14b45fc856d05fe0bf42004061806a2a04009800901a228941e68777123622a43608f75185216942e78c9900f227941ac83210f0e12ac0e2403580260024068866d0e2600843a980e912b6292c5378a290e9223cc5bc8b27104a00d40248109142a12bc6ea838d0622033c10f86271c2a377a01ac0e90042292c0048a6f0e9223ec45488f9159a004c0688a290606018401a83cb0792018c71a80770b4a0484076860d09e22e5a03bc6c1185203e401e8077193a06a400f40778d8201da031c0d114520f241e5830314de1d2447d88a911f22b344798b790c2e19b438987530bba03e42d285cf096601e413e808f172e13e4120839901da213443a8063037e1aec60b8082811f13f41a5406181d229bc00980090c2e1d240b9835101d627a42ee8101070900d601a8a4b14de1d2447e879f11f622a44798b2716f2034451480b110ce018404785a50ec632644f483590646027452c408f94de256c360866d0e261d4c61484bd007a189c804841318be1472030ca6f0e9223f43cf886701a228a4058830311f22b344798b2712b61b0433687130ea617740308789172e13e407c811101da086410d808e80c3177401a874911fa1e7c371838100c216942e784b30ec601e408e82b107ea07044f483590f0e0c8208ec4fd06060474088c5eb14b103a6009800901a2008407483cd22ce0f3c1e88933143204440248a010e9a23cc5938825002b04cc30b874d11e22c7447c8acd11e62de45908059002a0f0422b80cb03ea2af2088c0d1079a286436086170e9223cc4788bc902220cfc1a7835113da275c1c284b3007a476c6b7827b0a3614a43104111879a03443a488fb115223c458e88f9159a0f441e78d6f1c6a0442090c74911f622a471a85a518ee03b2088c61706061b045908b7b0dc603b403bcc2900ea01da076c5a50b9e12cc661811c81d3004c00480d10cda1c4c074811100921d2447988f111fa209440f8b1d0f3e04840038d371b1e2bd40588b25045204f41cc88011022) (q (ReplayFast.packedGroup 6 0x20c8659089068e1f4c0aa81591792252c5198a5108aa17a41d64155887619740aa81599906281c49f826082ab283454b86970c8904b606881db0dc61c243b987750bba178c1e38013012e019482040e7829227b484988f1163a0562041c9f9190627ca012c5cd00f1002e0a480d10016285450389390dc6076c638400b8e9a23cc59d81490cbe020c05c802518122a5c51485a50b561a5c1858d350016054400f85070c0606b40d7812d1981020e3a688f1163a03440a48155010601140ab408382aa1d344788b1d11e62cec0688149004a0564068865f008a0b441e38c09152e16942d58697061634d4005815c808b197c35f8e3f0c8e020c69a800b087a082464e807901ce01120accba106521b8c0ed41558e9a23c458e88f30292197c21d8e3f02aa055e08c8c7301a9055659d8a970d2e34620a9c39b0d020b720a7c5cd0b9201e20a4c01702920422031c09700ca04b47b2838300f2060c009801f095612c4031414981a2005c06780f71502284453589531542295430b8149122e245448e8c0b16761e7c19b81470c860f4c1e78703201a44520a4c6170e26432c85d87a302921eb41e08f5f152e303c4088909121e07d40f682e718161e7c45783f708b6127c11980cb0a7216fc62441498d6a1adc34b90bb21961e8c3b987ad04660f4c37182d3028e062448785130f3e1cea0a3cda915d6364c16e4001800221820a2c00107c1050e00089a6828300040f0413f80021aca09ec001030104ee00088cc827300043d440c180020302053c001014d04d60009120826700044d2412f80020772046c001011904b6000819c825700049454129800230ca026c0010099049e0008abe8247000433341218002094a08ec00105d504160008104823300048e14111800221ea085c0011de1042600092708203000472f40f980023bb2076c00123e103ae000812681d3000482940e380020caa036c00100d90366000895681ab000453a40d180021dfa067c00114fd033600089e6818f000452440bb800229ea05cc001150502c60008a38815b000452b40ab80020f0a052c00114d9027600089fc81330004513406198e6456448a8f6308f9006e35b83ea802f005c505801b14d229bc2c98001164629b43a588f1163a1dcc0cd88f316763abc47c8acd11c2251c86589391b261e4c4ca82e9208a0ae442f8060810b00046ba8a6c81031d2c5bd8cdd11e615f41ee401b8002005c5369203229e000400b8a6d240629bc3898a0b128e46fc527874904c23094482857b127223cc47e801b0b7e25cc34b86f5051e1b8c412879f143e430418b90db070201944f780c50131006e0008a6f14da23c458e90cb11e62cec6c987b9128e134c533878b0d421dcc3ba801b0aaa17bc0a08994802f000400b874b11e62de45d588f1163a23e4566899f0072185c59090bb0102199c8e18b7a81032cec15a401780021d2c4798b7916762eac00b8a83142a009460484cb145216942d58065003e167425584b1010200640d681af034a08c2040c00111e62a0c0128c851451005e000874b11e22c7447c8acd11e62cec5bc8617002e284c04790bb00b32dac4a2401780021d2c4788b1d11f22b34864861716422f24479882516f21c4c02c90bb07a6295c0408c830a6e14e400b83fe80b31c4c042874b11e620941d58b3f00f607cc02c40858e9623cc59d861716f2023c4788b1d11f22b345b6894507a2021204dc6b50b7e337204bc5c90d86056a049c4b10251020630b8831116e0bec0008a8312ae295c1ec8b33093d01ee3a588f1163a23e456690c911e62cd430b8b791676023c47e879f01023f0c1e88b4d049201ea040c617164243244a28081074e20640b48b3e811f1adc3ac828d0c69005e000861712ae0be40f68017095e0c3c571863702d60a2202dc74b11e22c7442c82d3074e016a045c2d309261ffc4b240838e6a135434640778d1e1b1439b82c105e101660b6816f062d00260008059001249c2030cef708bd0166000800914fe284452385bb1812240c58e81e114e60334540401580022a0453f8aa1119e2952004c049000200245248a41140a24ec3a688f311e22db459d8b1d149636a45758d9305ba42ec04283cf0bca2e7c1e94009800201dc0048a6d23aa3092004c74d11e6209459d8b2700ee0024000874d11e22c744798825164e255c541908921760052004cda900b22c0c004806080b31d3447987430e8a0162004c7410c3a186c01d800880ef0004509892f1416285487a85bb0e9a1a5435b88f311f223c447d8b3b159a2c74454875b1d0e0e9c36e405996f22c9c59d8059106236a420f80c680e717f474f81971a9501c62d885af006901960a48d9d02ad01863a788f300b21d244798b3b1b522de4577860905a611b470482fb090e21f48384035806a1d22029d07120120a3c0b2404f8e9a23c45e48b1d1666239201ac41511e5008609584ab03fd004e234859d029e0062008c52f1b3d0026292862f0625000601080130012004401a8001148e169c54085e3009e29ac03085e318de014c51240618a5e1b0448b8915110620842a5858908261234322865f0485014e36087730eee1b8c1e3805300c1013e2978a811422254c3898071009e28946eb8c6e809f169c2f1836100ca245448d80a5009d01961b085a70a5e178c2fc87a30eee013c42388a51d0e) (ReplayFast.packedGroup 6 0x4ee51e89bf18c104de1a789f082570d3c04e407380b201cc0c340e99a0227c203bc68d0d1e01dc01e84b10a56307a039c073017203a408c8e9e80e701cc003812b095a005e003874911e623e447888fb16da2cec5668b1d1152005c8b8894c825704dc039c0070e9223cc4788b3b163a0dfc5d080730dee1a1c5dc890680e71d244798b3b03a22c9c05988fb115223c458e88f9159a185c35b86b500e5005e02c8351002e04ac4f44137800e0164256813506a227a44eb879913b504d6003824b129a33e40718135040e04dc03c41398e9223cc4788b27179202cc01a8a3d1e8a28aa096c9ff06a627a2095cd8f16763bbc49389df2196189208dc333126903de296804e81cf0b0c3a540df800e03bc2b98f0881b7253c01a8a4481af46340034087806a276202cc059010d02fe16f828f046d016602c80bf0071032e6bf850c817f01643a588f1163a11348de86ed1741016605f8ebb00b202fc06880070e9a23cc4788b3b163a07445d086970dc61bdc4838bb90d1e1a3403b8c1f0cba135205fc059017e001c514839312b612b44ff90931a3e23cc47c88f111fa170459d8acd17921e7c7da8a591012032c53b885d02a60f4c22e85e70df23c42065c6970b8216fc4ad80d10e2618a433681db0dea346437187af1476181c78940bf80b203443a688f1163a2e8437186f703b6241a059c1031275026651e84bf1271016602c8087813202e43a588f1163a046469b405980b2256c52c8a2914de185c1c9874b1a3e23cc47c88f116f22cec5668bc9073a0cb47da8c35011e02cc70a8a4b0546171457d801b05a6234c223808681670164514800714de1d2c4798b790c2e2cec0478fb51a3e0e7447e879f11e22f2447c8acd103e16941c98a5912b6453c777880900360b4c3e780b31dc640a44f48ed90142115451d40b38fba185c1e4841b07a6117457d8b950ae21d1431680b31d95016602c8a1f128e459c591874b1a3e23cc47888fd017e2cec58e879f1f6a391483a808389a21bd202cc74b11e22c7430b88f9159a23cc5bc8b3b011e2eac0418058817f0f345a640598e9623c458e861711f22b344798b791676023c5d58a1b218e0162039d0c91642020c0e880f90bca099200bcb7917562cec5148a1f13ae432459a8be3219642ec0e085e507320892009c303000f001c01c80130212033c07b800b000e29e437680cf01ee284400b834313ca3b3c4e980bf00930b5451b4017800e29e437680cf01ee284452a8aa1163631844e98a37122a246c48e80bf167622a43cf89e50e322a5a009c049000e00e43a680e711e22c7400b80db000e00e4024874d11e22c740098017800e032a009c0070072039c03980130092005c003874d11e22c748fd83c70bd2113461281390b4a035a039c0070072039c03980de81cf001c004803880e70124003874d11e22c7401c80cb021a01cc024874d11e62cec00b80bf1811037e02480070e9a23c458e80cb01b70124003874d11e22c740098c251e163182009c0070026294a039c049000e1d344788b1d007202c403980cb9d563184503407380e601243a688f1163a2ebc009c0490e9a23cc59d8eaf11e22c7449f8d930d9642ec0094073800e46f451a807314a500562ee8014817f16947604063983601f2022c6e31271004e37983d31e1a0b72004c1190289001e00380bf1422097c05f8a5515022844067800700120d0407b80d113f601140054009821a02fc5508a55150228444a980cf000e002453585410c2e004c51b845506ee041c28186e3068203dc4fd86b9105615ec512826700c6245c48a88b1104e2f346058b3b011e30445ca833305a61d1429c862d03961f2406d40638eee13241e38062802729ac0048aa114aa2a045088953019e001c2338573068203dc4fd82ed06b620ac512801314e609fc64140138196245459d8c090b4a16ac00940cb8c2e001c38990bb0f461ddc5cf84c907a60f041e383e700c6051c2d585351212240c486880d103a22a406585890c2212443db40b1823202b4058807380e6037a05fc049000d020e59d8eef12a1007640d8772802b2cec3dc87570cfa169405f400b802a291a003c0070016033c5408a470b7603dc0a08ed31542274a005c007001602e4094833880171c4c0a480070c52002c00e87130e9a23cc4788b1d179223ec454806da112009e8658b27015a0464095806d1dfa37843b980270c9e046a00ec74d11f622a44788b1d11e62cec59381490c521c4c2dd90f516861a543ad8e87052233b484d9089003a0e6437a87c3099e42fc2a58551038209c2005c74d11fa1e7c4788b1d11e6209459d8a05018e24ec09d8a971b26432c1d18261211242ec2df83990dea1f0c3d7828f038243ea003c1490016033c5088a8101ce001c51280d114aa020c52a8a11019e1afc68c81db146e1c1c3848455059e1ae403281a500c5039e54080cf01a22954022c045010729cc0028c971905011635f855d0089002e0a4800b010602e44ad8a1513fe0e8c8498b3f11e623e447885a50b8216fc59d8825159a2f2454b869714b2039c53b885d0f0a04b451d84550bfe084c1cc82170bd618b4608412d88761974764856303ca031463440e781722a5c34b895b01a218a4389866d03b61bd468c86e307522eec51d408381a2002c003814901ce1d3447988f116762c7409681572176)))) (q (q (ReplayFast.packedGroup 6 0xe0c07885cd0309000600080b90046002202ccb4d0e3d015e52580031485014e0e7815280a329a435b86dc806b17242e68139015601e2003c14b029e0492000c0350046043401c805300a2038c3a488f111f62c7445480070002036c85a871522010006011805300a200e401a80e30002001e011874911e623e459d88e1000d0006011803500b2005c029817500a2015c5c6800080af01d4219843900ae15d4335819f02b20382003cc45148a35fc64840018046005c01c91fb078e014c0288175006a1a5c003808d02763404000408d80b20b241b6833d124a21ba028c03500a1014e0118039006a0484680804c806b057c1c5803510d6005c0af813701de17240498563087a023201ac01702be04dc1c5815d01de008c04d803502da03b461085a50b56158c01e843105990146011801700a205c404d813102ca0e2c0a18fb118421a5c088864b0d36495c2198e77209e0382009c01300a505fe0098306800f2b2c003417b88a6001a0bcc72b000d05de20b800682eb070c00341739772001a0b8cb15000d04c6098800682db1e6c003416b86c6001a0b0c161000d05a61258006813f027c00341658b2e001a0afc94d000d057667c800681c30384003415b936a001a0acc727000d05562cc800682a7004c24041518886001a0a5c3af000d02860508006816f02dc003414986ca001a0a3c445000d050e8768006827349cc0034137a096001a09ad04d000d04ae00987e482032f0400340f181e2001a077c0ef000d03ae190800681bb0c9c00340d78646001a059c3b1000d02ae10680068137082c003406d86ae001a02cc359000d01461ae8006806b001c86c896a8047005c01a802300b2050a011c007013601b451d8017006a035c0b9874b11e22f240e186d300a2008c06e4051800e0d640b98a4b025230841c58323018a014204dc09b00da00d400380170e2604340e186d3027225341c589ad0565026e003806d002e00d406b805706b2070c03a84bd0da603740718575069e067c062809b00ca321420780ab06f2006204dc74911e62c9c05988f1163a23e45668b6d013243d42dd8d0111ce29443548741013502ae00380ab00ca00f40708383003e0c743d040dd800e070c4a685c9056501de35f807681af001c1ae80d680db00d400b8059800e259c0e14035806a0374063805902561d2c47d88a911e22f2458e88f301721c4c03640dd806a050c0038017012603bc01a805902561d2c4788b1d0172178c1ac81570992240202dc5b10b6a24ec4f88a41026e02f445d805a8187380c53383a500d1026e5288069964205da01ac713021a00d403480eb00b200d4046c00701de33e44a68ab1071630847d885a50d2e1a8406e856280d31c4c02c803500d21d244798b79164e2cec47c87fd11f622a4080810d14de27fc0b9808c80d3016400380ef002e0d644a68901071602ac061403580b21c4c086801708ce00d44ad8a6f13fe0f7c0b988f311f223ec04d8b79164e2cec41087fd1152023404985ab14b2091c7be82930a6a01a42c480e989d601aa046c09b12b604a4525808d1efa2cfc84d801b05a61e9443b83ed0c6207a42368bdc806b01640748713026a16ac0868035016104d60038017129a0e2c82589ad029503a602c801701261d244798b3b01121e2c3578017012647543a488f9159a23cc59d8b79175602c484d80e3069e0e94766852d16b6013a071c0e913e502c63a488f316f22eac4788b1d11f22b3459d89f1148204dc85d88bb017a026c07189448127001c0778573014215842e685c9085a01e4939820102a20eba02cc05901720434058813500b301640498713021a051c075c5ab006a03ac5254147800e2534038c38b10d500d6297803480b3001c049824b08ce08a4389810d00e20162049c093026a050e05c810d016104d6003824b020b031c05c871302321d2474f88f311e223ec1e78b1d179222a401340ab800e019405540c38d423ec2049c093002e030c3a488f3164e247c080c0890d421d244798b7916761e2c8ea8269023a186460b80ea81f3001c0fe81e28113005c0328c8501120062075c74911e62de45d588f1163a23e45668b3b148228ac6be8be315d62b1c85d90c90dba038e2f2857a8187001c077894d0f36412c04b85c90ac60d7c2188150815709d45ed904b0d86103a049c0070496119c114871305da0164009810d0e9223cc5bc8b2716762eac0498a5914de04a470a808d116a1adc3158c7f00760ba4057906881271d244798b79175623e45668b3b16da022400c878b1c0604748ea85c30202023c19b81768033005c0328383078e0f6c74f80190bba024a044c0070e9223cc59d80170716412c61086af0d8601ce2d2815a80b324ec5258a41147a1d242f4807b11e623c447d8e9f166a2c7445483e707a20f3c061403597ba00bc01a4055800e3ec48588c7c802f01640c3800700b20cfc00b8047011201cc10584430e56038c0bf80ab20a20a7c0758055087e09143a48913042a23e488b817c81d7001c04f80728113001c02c8017067e01cc1058443013e1cac082875f01e20154044833b015501ce02c801700e6032e1a88132802f001c00b81350416110c08280c50c96104c03980390e9223cc4788b27163a032c2a880f9081203aa09ac07302861b8401c4017800e04340398325049600e405880170269) (q (ReplayFast.packedGroup 6 0x5c1b081c10d021ebc018804b08aa059c0c7871e806300c42f588bd00b100c647d88a916da2dc40db402f80521d2c4788b1d005e000447d924511fa1e7c45488f316762db4009402f8002278464189da805b026c32f810109e62e8c078813880531d2c4788bc9163a23cc410800d00521afc0b980011496276451e90890bf600b4068804500ed00a6006874b11e22c7400b8029004d00b600b8361128244940d985350be61b8c07d8e610a7d00a635f8d19000203440ed86e3216a27a452c8aab1475009e032809701a2076c0aa83db1939008e01a8562801f0f3c72b400d801a000406680a5001e031c1a88c6711e62de447c88e1159a23c458e88fb16e6008c05d80b901b20514091861717322e4c590812f00be02a40dd80d3022a15a405640238e26003405c800f018e00040668c6711f622a44788b1d179223e456688f3014a4324013400f801a003c008c001019a0d443a588f1163a02e409181190ee5003e0078011000200340668351003702e408584c480230034007812701aa029400080cd002e0d8405c810b06a21d2c5bd867911e623e44788b790f722b3458e90c9014e2c84722819b0051003e007800d0172029400080cd0c2e0d443a588f911e223ec5668b1d11524324590885910ea003c38980b90002178c09e8467027d003e00b80230055003600886a1001e000400d800d01ca014466e400d8036004470186a1001e000400b83610a82039403a874f19ba241463e88f311f223c42da85b707160e940f2802d16f21ee45668b1d05d203743198857018a00ec4ff89e914ee07a442e84f70116224400680b5022e109a00dc0111c061a840078001003603943a78cdd1f620e9447988f911e223ec0b78b79159a2f245b98bab005e292c4ff89e9034229dc70a8a590b8621742a48afb05ba01bc1e9402f8036003c00080e50e9e23cc5bc80110d42337408e91d5005e30e404c402f801e0004072874f11e62de45d588f1163a23e45668b6d0d423ec41d28cdd1c06047403480b08037005c0088e030d42003c00083610a8203943a78cdd1f6223cc47885a502de2de459d8b1d17560e9400d86330c6a0e7420982e90602051c42b804308ce07a4213800d0256017200dce030d4229bc5338de3002b0054639401180020044007874911e623c447d88fd16da2de459d8b1d11521e7c5d580e5000204cc01c8013838242ec3d78b7f21120532008c66d001e000401780310022006c3a4801311e623c449d89d9148227c451e8b3500a2210200dc001001e292c4ff8a6f12b627a40968a590b622cbc649874f0c2e109420e80d3019223cc47c88f100662de43fe8acd179218d408f89310be2006c1e94031801e0004072874b11e62de45d588fb115223c45e488f9159a1ff459d8b27005e013452589ff14de27a452c81292216324c84d861716121fd442a8c79083a02bc018405180b6232a026c089005f005c007802f00550106145828f210100ee2fc8944805f003c00080e50e9623cc5bc8bab11f622a44788b1d1042005c2d58cdd167e0bcc1c58331031629ba015c09700ca04dc1c3838315620cbc07540138a5e16c400b83610e9230845ee88f3074e0e940178b27167620847ff8757099e019c19988710fc63ca41fe8062801f004c1148001001e1a84701802b0e26015c06580810e96039c66e8c7b074e0e9447988f10b86054c5bc8b3b039e150c658402b801e380c3508013045200043a48fb111e623e44788b6d16f22cec3dc8acd163a2eac3c5804102de16c42e183a500ce21c401580c3007618cc20e8c7d02fa113c0e68152805738540158a6e8077003c35080131f6208a43a488f316f22eac0208b3b0f16170c4788b1d11f22b345b6807b018500ae63e80531c11003e0098001001e013406581210b7604843a488f316762c9c45a852d16f22eac4788b1d11f22b343ab8c211346028c14890c716b20d2407b8f2300a1003e009874911e62de45d5866d04521c4c020803b00021d244798b79175623e4566882116762c9c00b8361002216c47ff9001010e426c1d2854b0eae0324267802b0dea019c199800f196a18ac43887e300fa13e402a403b8452004c000874911e62de45d58713008223ec45488f1179223e45668b3b164e022470a8a6f13d2296402381292216239c3f48f7d0076252444b861d15f622b2020c00113b2292c0208a4080ab12740ca404399ba1d640b785410002023c0bf863500860ba40a9857910ae003c2338426802701e4009806d1c061d2402a88f114de299c58e91bf18e501e60098001010a032c66e8fb10b4a0e2c2d58017004301b407c816b01ae008407881771b4201e42188db10c050216011801300da02147d881e5071603aa042c74911e62de459d8ae3010902065348a6f0006299a03ace03000229bc5338de301fe0202021ccdd0e96169447987f30ab5004e00986ab149e1d244788b1d0d561c4c4be404186a201ea009c0750002004c07f86b50c2e0d44493836713b5004e03a874b11f22b344788bc911e62de45d5882116761a8400b866d0a8208a400083610082296453789e90a6a1adc35a8617008617c42fa8cb111ae03cc2238b4d00360ba400983d310ae109c22a82ba808308a403d8a4f0a6a17cc02040758d4208a4000802314d2268c065894f00f5008e00b8001016e025c032813700f2) (ReplayFast.packedGroup 5 0x4dc0104007800229ac0778093000e28dc0328106802f0004004800d14d6185c5408a73000a3b4c00b83d1036a17bc19a816f00c216fc0484017800200245408ed3000a29cc5358617002e1e2c0078909121617b445888c707a6262433e883d1065005e004800d0b8216fc18082dd100e0f4c2f68060802300040068009144a004c54083cd072629ac30b8141002227ec05e88bb002e279478791fd03820d344248847078a22c459d839d0bc9005e0048001144a2a0400980ef154231946e586970b4a02842b18b65038a0572009c00100122a040028ed319c10046000800d001208a45128a81079a0e4c53586170e2600444f281c114aa2a845c88c651b9615ec48d891d09a21adc16e88a90f3e204c43b861307e60b9c03f82b10a06148a008c001001200345128a8105560f341c98a6b0c2e05a451b837714aa2a845c884550a2a31942bd891519d61d1435b811b1015003e0008009150229cc7698cb6801b00044a940098002033a001c0f11746056a000c003017200240018105000600440078001000603341a8801b001e000c00b800d005a027405c8001019a036401f8d19015a030463385f3098223c2007c017001a000c05c8001019a009c63388f1163a055a001c013001e0034000804701ca000c006807102f1000e00080e502a2005c0bc80b320a203d419f809b026a006400f817d00060d444f1401f807a19cc00f401982f202cc5d18173005d004e007833f001a000400b80e5013605e409a838b087a361c7d8400f801e00e400780010e9623ec92288f1163a23f43cf88a911e62cec5b680190dda004c000893913b50066000801313c5003e00c80290e9623cc593810311fa1e7c47c8acd167600340078a7714b2426c5768035006600c201ac85d0c4627fc1c58178806700044f480fd0bd61e72007c74b11e62c9c08180330e9623c458e800f11e62cec84d88f9159a187c7228b2107a200c2019c74b11e62cec84d8001164e040c47e879f11e22f2458e88f90ffa003431489e114a242242fd852d0f2a2ccc0278399074a1ebc4298fb10d2e04044fc8041017e044c0878be9192a116c2144019803219b4014874b11e62c9c08185410e262cec84d800113d21d2c47e879f11e62c9c00686290252442c0e08cdd099e1ebc37a401980521d2c4798b27020623c458e8b3b213600642d890011e8617dc2fc8b67052242241cc84cf05a5006600686bf002e22cc00c838b026e01cc610403187320f4c3c28cdd120a170c2e8402f82c205ec5fa835e805300a40178099149500be0178017001a00b401487130002256c4f489ff14ee29643a588f9159a2bb442e88fd0f3e))) (q (q (ReplayFast.packedGroup 4 0x14769801c800f002400080031502001c0028ed3186d001e0008007000629540008a810be61afc68c8a37002e00dc3718e248007000454080130006003c53980051da6187c0008a8100160e2c0084003800200240098a55000e2a0400c801b14e6001430f8003146e2eec45c8acd12320052001c65d0876000c011401b800e009c009c009000228941c9800b00022a0451283cd14aa001c00c8d15122e24546058b3b103e004c0008009001a0e4c31487130cda1afc68c8a3717761d0c5a48fb51dd60dc40b180828033000454080070dc63b4c00bc0d103b500460008009148e16ec622833512160f1c4638db2800f001c0008a6b00022a0438980010012003452a85f30a6a08ac2d588bf0af600441e787030f4624b428a891b074a01ac4474011801214d445f85ab0be608ac0088b75111a229448a80370fea1edc41f40118012003435b826505a6101c451400780022a045358007001e29cc0028ed300022954523852d0c2e0252007c0010281001e0048001002229541b08a6b1502001c4f2800f13f600ac05e88bb069a005a007c00900022a040088a55000e27945358aa1038215ec03681490036003c04b80250031006e0008009001a295430b87130b4a16fc00c8a73000a3b4c0838c83080a245459d87b917c603a433e4019812e) (ReplayFast.packedGroup 2 0x220c605885711ee407a002c00b00022a043768003013e27ec17280051aee2952002c0010016002406f89e513f62954630891b123a22a43cf80050eaa37ea001c00300020422005c003000229e2003c0090002291c2dd8a8114aa2a84666800a800b0004550863e800700040048007148e000c54081410bc6)) (q (ReplayFast.packedGroup 1 0x2a040248467000a00240008a81148e000c6228903121a2c7445480068007002c000800d001220ec52386ed000618a43588a55154231842bd891705d2) (ReplayFast.packedGroup 0 0xb0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2463715 : (runProg 6 (evenMask 217) (s2463715,get4 s2463715 0) p2463715).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H3 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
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
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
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
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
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
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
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
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h32 h44 h48 h51 h52 h58 h59 h61 h64 h91 h115 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u96 := (R u32 Z1587 32)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u123 (R u121 (R u91 Z3029 91) 121) 123)
  have u127 := (R u123 (R u121 (R u91 Z3038 91) 121) 123)
  have u107 := (R u123 (R u121 (R u91 Z3041 91) 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2463715 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3519,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z876,Z4049,Z876,Z876⟩,(R u1 Z1650 1),(R (R (R Z2431 u107 107) u112 112) u127 127)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3708,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1063 6),(R (R Z4166 u124 124) u127 127),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1846,(R Z2724 u61 61)⟩,⟨⟨(R Z500 u27 27),Z3868,(R Z500 u27 27),(R Z500 u27 27)⟩,(R Z1237 u27 27),(R u71 Z1991 71),(R u51 Z2823 51)⟩,⟨⟨(R u70 Z677 70),Z3962,(R u70 Z677 70),(R u70 Z677 70)⟩,(R (R Z1476 u89 89) u125 125),Z2283,(R (R (R (R Z3315 u96 96) u112 112) u124 124) u127 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3560,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z926 91),Z4085,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1705,(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3756,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u70 Z1100 70),Z1879,Z2758⟩,⟨⟨Z568,Z3897,Z568,Z568⟩,(R (R Z1317 u89 89) u122 122),(R u48 Z2028 48),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u71 Z720 71),Z3982,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u32 Z1493 32),(R (R Z2327 u105 105) u125 125),Z3341⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3611,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z992,Z4116,Z992,Z992⟩,Z1742,Z2583⟩,⟨⟨(R u65 Z405 65),Z3801,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1139 71),(R u6 Z1912 6),Z2781⟩,⟨⟨Z609,(R Z3920 u107 107),Z609,Z609⟩,(R u32 Z1386 32),Z2117,(R u57 Z2926 57)⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z4006,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,(R Z1530 u96 96),(R u48 Z2345 48),Z3390⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3651,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z1027 u5 5),(R Z4137 u124 124),(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1773,Z2689⟩,⟨⟨Z450,Z3829,Z450,Z450⟩,Z1176,(R u70 Z1949 70),Z2803⟩,⟨⟨(R u6 Z641 6),Z3941,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1428,(R (R Z2167 u105 105) u122 122),Z3199⟩,⟨⟨(R u65 Z830 65),Z4027,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u32 Z1589 32),(R u48 Z2384 48),Z3445⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3525,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z884,Z4054,Z884,Z884⟩,(R u1 Z1659 1),(R u48 Z2444 48)⟩,⟨⟨(R u71 Z308 71),Z3715,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u6 Z1071 6),Z1850,Z2736⟩,⟨⟨(R u91 Z512 91),Z3876,(R u91 Z512 91),(R u91 Z512 91)⟩,Z1274,(R u71 Z2000 71),Z2836⟩,⟨⟨(R u7 Z688 7),Z3970,(R u7 Z688 7),(R u7 Z688 7)⟩,(R (R Z1480 u89 89) u125 125),(R Z2297 u61 61),Z3320⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3569,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z951,(R Z4089 u127 127),Z951,Z951⟩,Z1716,Z2541⟩,⟨⟨Z368,Z3762,Z368,Z368⟩,Z1110,Z1884,Z2762⟩,⟨⟨Z577,Z3904,Z577,Z577⟩,(R Z1321 u122 122),Z2049,Z2892⟩,⟨⟨(R u71 Z727 71),Z3988,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1499,(R u48 Z2331 48),Z3359⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3616,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1001,Z4121,Z1001,Z1001⟩,Z1746,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z425,Z3810,Z425,Z425⟩,(R u71 Z1148 71),(R u6 Z1920 6),Z2785⟩,⟨⟨Z616,Z3926,Z616,Z616⟩,Z1390,Z2135,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z792,(R Z4010 u124 124),Z792,Z792⟩,(R u32 Z1536 32),Z2360,Z3417⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3661,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1035,Z4149,Z1035,Z1035⟩,Z1800,(R (R Z2697 u115 115) u124 124)⟩,⟨⟨Z457,Z3835,Z457,Z457⟩,Z1190,Z1958,Z2809⟩,⟨⟨(R u6 Z648 6),Z3946,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1436,Z2188,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z849,(R Z4031 u127 127),Z849,Z849⟩,(R u32 Z1595 32),(R u48 Z2388 48),Z3458⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3545,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z894,(R Z4060 u124 124),Z894,Z894⟩,(R (R Z1687 u105 105) u113 113),(R (R u48 Z2459 48) u64 64)⟩,⟨⟨(R u71 Z312 71),Z3721,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u6 Z1077 6),Z1857,(R Z2750 u125 125)⟩,⟨⟨Z533,Z3880,Z533,Z533⟩,(R Z1292 u58 58),Z2005,(R (R Z2858 u115 115) u127 127)⟩,⟨⟨(R u7 Z697 7),(R Z3974 u124 124),(R u7 Z697 7),(R u7 Z697 7)⟩,(R u32 Z1484 32),(R Z2302 u61 61),Z3325⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3591,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z963,Z4106,Z963,Z963⟩,Z1724,Z2560⟩,⟨⟨(R u1 Z377 1),Z3778,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u7 Z1120 7),Z1892,Z2767⟩,⟨⟨Z583,Z3908,Z583,Z583⟩,(R u123 (R u91 Z1357 91) 123),(R u57 Z2072 57),Z2903⟩,⟨⟨Z735,Z3994,Z735,Z735⟩,Z1513,Z2335,Z3376⟩⟩,⟨⟨⟨Z164,Z3625,Z164,Z164⟩,⟨Z1005,(R Z4127 u107 107),Z1005,Z1005⟩,Z1751,(R u51 Z2613 51)⟩,⟨⟨Z433,Z3817,Z433,Z433⟩,(R u71 Z1155 71),(R u6 Z1925 6),Z2790⟩,⟨⟨Z625,Z3932,Z625,Z625⟩,(R u32 Z1394 32),(R (R Z2143 u44 44) u58 58),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u1 Z802 1),(R Z4014 u127 127),(R u1 Z802 1),(R u1 Z802 1)⟩,(R u32 Z1544 32),Z2365,Z3425⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3670,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1043,Z4158,Z1043,Z1043⟩,(R (R Z1825 u44 44) u52 52),Z2704⟩,⟨⟨Z466,Z3858,Z466,Z466⟩,(R Z1210 u96 96),(R u7 Z1968 7),(R u51 Z2813 51)⟩,⟨⟨Z656,Z3952,Z656,Z656⟩,(R Z1451 u61 61),(R (R Z2195 u44 44) u59 59),Z3231⟩,⟨⟨Z858,Z4037,Z858,Z858⟩,(R (R u32 Z1610 32) u64 64),Z2393,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3550,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u51 Z905 51),Z4079,(R u51 Z905 51),(R u51 Z905 51)⟩,Z1698,(R u57 Z2493 57)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3739,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u70 Z1091 70),Z1869,Z2754⟩,⟨⟨(R Z552 u44 44),Z3884,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1306,(R u48 Z2019 48),Z2875⟩,⟨⟨(R u7 Z704 7),(R Z3978 u127 127),(R u7 Z704 7),(R u7 Z704 7)⟩,Z1488,Z2317,Z3333⟩⟩,⟨⟨⟨Z88,Z3602,Z88,Z88⟩,⟨Z980,Z4111,Z980,Z980⟩,Z1731,(R Z2566 u58 58)⟩,⟨⟨(R u1 Z385 1),Z3786,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u7 Z1127 7),(R Z1903 u69 69),Z2776⟩,⟨⟨(R Z601 u5 5),Z3916,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u123 (R u91 Z1367 91) 123),(R u57 Z2080 57),Z2908⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z3998,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,Z1525,(R u48 Z2340 48),Z3384⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3641,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1017,(R (R Z4131 u107 107) u127 127),Z1017,Z1017⟩,(R u51 Z1758 51),(R (R (R u51 Z2619 51) u52 52) u59 59)⟩,⟨⟨Z442,Z3825,Z442,Z442⟩,Z1164,(R u70 Z1940 70),Z2794⟩,⟨⟨(R Z631 u69 69),Z3936,(R Z631 u69 69),(R Z631 u69 69)⟩,(R u91 Z1404 91),Z2161,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u1 Z811 1),Z4021,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u91 Z1571 91),(R Z2379 u112 112),Z3437⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3696,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1053 u69 69),(R Z4162 u124 124),(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1836,Z2712⟩,⟨⟨Z474,Z3862,Z474,Z474⟩,(R u57 Z1225 57),(R u7 Z1976 7),(R u51 Z2818 51)⟩,⟨⟨(R u70 Z670 70),Z3958,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1456,(R (R (R Z2274 u107 107) u112 112) u124 124),(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z868,Z4043,Z868,Z868⟩,Z1640,Z2398,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3521,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z878,Z4051,Z878,Z878⟩,(R u1 Z1653 1),(R (R (R Z2433 u107 107) u112 112) u127 127)⟩,⟨⟨(R u71 Z301 71),Z3710,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1065 6),(R Z4167 u127 127),(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1847,(R Z2725 u61 61)⟩,⟨⟨Z501,Z3873,Z501,Z501⟩,Z1269,(R u71 Z1993 71),(R u51 Z2824 51)⟩,⟨⟨(R u70 Z679 70),Z3965,(R u70 Z679 70),(R u70 Z679 70)⟩,(R (R Z1477 u89 89) u125 125),Z2285,Z3317⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3563,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z929 91),Z4086,(R u91 Z929 91),(R u91 Z929 91)⟩,Z1707,(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3758,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u70 Z1102 70),Z1880,Z2759⟩,⟨⟨Z569,Z3900,Z569,Z569⟩,(R (R Z1318 u89 89) u122 122),Z2034,Z2887⟩,⟨⟨(R u71 Z721 71),Z3983,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u32 Z1494 32),(R (R Z2328 u105 105) u125 125),Z3351⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3613,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z995,Z4118,Z995,Z995⟩,Z1743,Z2586⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3803,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u71 Z1142 71),(R u6 Z1914 6),Z2782⟩,⟨⟨Z610,Z3921,Z610,Z610⟩,(R u32 Z1387 32),Z2122,(R u57 Z2927 57)⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z4007,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,(R Z1531 u96 96),Z2346,Z3412⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3652,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z1028 u5 5),Z4138,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R (R Z1796 u107 107) u115 115),Z2692⟩,⟨⟨Z451,Z3830,Z451,Z451⟩,(R u32 Z1178 32),(R u70 Z1950 70),Z2806⟩,⟨⟨(R u6 Z642 6),Z3942,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1429,(R (R Z2168 u105 105) u122 122),Z3200⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4028,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u32 Z1590 32),(R u48 Z2385 48),Z3446⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3531,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z886,Z4056,Z886,Z886⟩,Z1661,(R u48 Z2450 48)⟩,⟨⟨(R u71 Z309 71),Z3716,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u6 Z1073 6),Z1851,Z2742⟩,⟨⟨(R Z522 u107 107),Z3877,(R Z522 u107 107),(R Z522 u107 107)⟩,Z1275,(R u71 Z2002 71),(R (R Z2853 u115 115) u127 127)⟩,⟨⟨(R u7 Z691 7),Z3971,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1481,(R Z2299 u61 61),Z3321⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3570,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z952,Z4102,Z952,Z952⟩,Z1720,Z2547⟩,⟨⟨(R u1 Z370 1),Z3763,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1113 7),Z1886,Z2764⟩,⟨⟨Z578,Z3905,Z578,Z578⟩,(R u91 Z1353 91),(R Z2059 u112 112),Z2896⟩,⟨⟨(R u71 Z729 71),Z3991,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1500,(R u48 Z2332 48),Z3372⟩⟩,⟨⟨⟨Z161,Z3619,Z161,Z161⟩,⟨Z1002,(R Z4122 u127 127),Z1002,Z1002⟩,Z1747,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z427,Z3811,Z427,Z427⟩,(R u71 Z1150 71),(R u6 Z1921 6),Z2786⟩,⟨⟨Z618,Z3929,Z618,Z618⟩,Z1391,(R (R Z2138 u44 44) u58 58),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u1 Z795 1),Z4011,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u32 Z1537 32),Z2361,Z3420⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3663,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1037,(R Z4150 u124 124),Z1037,Z1037⟩,(R (R Z1820 u44 44) u52 52),(R (R Z2698 u115 115) u124 124)⟩,⟨⟨Z459,Z3837,Z459,Z459⟩,Z1193,(R u7 Z1962 7),Z2810⟩,⟨⟨(R u6 Z650 6),Z3947,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1440,(R (R Z2191 u44 44) u59 59),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z850,Z4032,Z850,Z850⟩,(R u32 Z1599 32),(R u48 Z2389 48),Z3477⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3546,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z895,Z4061,Z895,Z895⟩,Z1693,(R (R u48 (R Z2460 u44 44) 48) u64 64)⟩,⟨⟨(R u71 Z313 71),Z3722,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1079,Z1860,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z538,Z3881,Z538,Z538⟩,(R Z1293 u58 58),Z2011,Z2859⟩,⟨⟨(R u7 Z700 7),Z3975,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u32 Z1485 32),Z2304,Z3327⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3593,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z973 u52 52),Z4108,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1725,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R u1 Z379 1),Z3780,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1122 7),Z1895,Z2768⟩,⟨⟨Z590,Z3911,Z590,Z590⟩,(R u123 (R u91 Z1358 91) 123),(R u57 Z2074 57),Z2905⟩,⟨⟨Z739,(R Z3995 u107 107),Z739,Z739⟩,Z1514,Z2336,Z3378⟩⟩,⟨⟨⟨Z187,Z3632,Z187,Z187⟩,⟨Z1006,(R Z4128 u107 107),Z1006,Z1006⟩,(R u51 Z1752 51),(R (R (R u51 Z2615 51) u52 52) u59 59)⟩,⟨⟨Z434,Z3820,Z434,Z434⟩,(R u71 Z1156 71),Z1926,Z2791⟩,⟨⟨(R Z627 u69 69),(R Z3933 u124 124),(R Z627 u69 69),(R Z627 u69 69)⟩,Z1395,Z2154,Z3158⟩,⟨⟨(R u1 Z804 1),Z4015,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1549,Z2372,Z3427⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3672,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1045,(R Z4159 u124 124),Z1045,Z1045⟩,Z1828,Z2706⟩,⟨⟨Z468,Z3859,Z468,Z468⟩,(R Z1213 u96 96),(R u7 Z1971 7),Z2814⟩,⟨⟨(R u70 Z664 70),Z3955,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1452 u61 61),Z2264,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z860,(R Z4038 u107 107),Z860,Z860⟩,(R (R u32 Z1611 32) u64 64),Z2394,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3553,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u51 Z911 51),(R Z4080 u107 107),(R u51 Z911 51),(R u51 Z911 51)⟩,Z1699,(R u57 Z2496 57)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3742,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u70 Z1093 70),(R Z1874 u5 5),Z2755⟩,⟨⟨(R Z553 u44 44),Z3885,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1307,(R u48 Z2022 48),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u7 Z706 7),Z3979,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1490,(R (R Z2323 u105 105) u125 125),Z3335⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3603,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z981,(R Z4112 u127 127),Z981,Z981⟩,Z1733,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u1 Z386 1),Z3787,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u7 Z1129 7),(R Z1904 u69 69),Z2777⟩,⟨⟨(R Z602 u5 5),Z3917,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u123 (R u91 Z1368 91) 123),(R u57 Z2081 57),Z2909⟩,⟨⟨(R u32 Z751 32),Z4001,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1526,(R u48 Z2341 48),Z3385⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3642,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1019,Z4133,Z1019,Z1019⟩,(R u51 Z1760 51),(R (R u51 Z2620 51) u59 59)⟩,⟨⟨Z443,Z3826,Z443,Z443⟩,(R u32 Z1168 32),(R u70 Z1941 70),Z2796⟩,⟨⟨Z633,(R Z3937 u127 127),Z633,Z633⟩,(R u91 Z1409 91),(R (R Z2164 u105 105) u122 122),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z814,(R Z4022 u107 107),Z814,Z814⟩,(R u91 Z1572 91),(R Z2381 u112 112),Z3439⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3701,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z1056 u69 69),Z4163,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1837,Z2713⟩,⟨⟨Z478,Z3863,Z478,Z478⟩,(R u57 Z1226 57),(R u7 Z1977 7),(R u51 Z2819 51)⟩,⟨⟨(R u70 Z673 70),(R Z3959 u107 107),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1457,Z2276,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z872,(R Z4045 u124 124),Z872,Z872⟩,(R u1 Z1644 1),Z2399,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3522,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z880,Z4052,Z880,Z880⟩,(R u1 Z1655 1),(R u48 Z2437 48)⟩,⟨⟨(R u71 Z302 71),Z3712,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u6 Z1067 6),Z1848,(R Z2726 u61 61)⟩,⟨⟨(R u91 Z503 91),Z3874,(R u91 Z503 91),(R u91 Z503 91)⟩,Z1271,(R u71 Z1994 71),Z2830⟩,⟨⟨Z682,Z3966,Z682,Z682⟩,(R Z1478 u125 125),Z2287,Z3318⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3564,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u91 Z935 91),(R Z4087 u124 124),(R u91 Z935 91),(R u91 Z935 91)⟩,Z1710,(R u57 Z2505 57)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3759,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u70 Z1103 70),Z1881,Z2760⟩,⟨⟨Z574,Z3901,Z574,Z574⟩,(R (R Z1319 u89 89) u122 122),Z2038,Z2890⟩,⟨⟨(R u71 Z723 71),Z3984,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u32 Z1496 32),Z2329,Z3352⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3614,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z998,Z4119,Z998,Z998⟩,Z1744,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z421,Z3805,Z421,Z421⟩,(R u71 Z1144 71),(R u6 Z1915 6),Z2783⟩,⟨⟨Z612,Z3922,Z612,Z612⟩,(R u32 Z1388 32),Z2124,(R u57 Z2928 57)⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z4008,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,(R Z1533 u96 96),Z2348,Z3413⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3656,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1032,(R Z4139 u127 127),Z1032,Z1032⟩,(R (R Z1798 u107 107) u115 115),(R (R Z2694 u115 115) u124 124)⟩,⟨⟨Z453,Z3831,Z453,Z453⟩,(R u32 Z1181 32),(R u70 Z1951 70),(R u51 Z2807 51)⟩,⟨⟨(R u6 Z644 6),Z3944,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1430,(R Z2169 u122 122),Z3204⟩,⟨⟨Z845,(R Z4029 u124 124),Z845,Z845⟩,(R u32 Z1592 32),(R u48 Z2386 48),Z3454⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3534,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z889,Z4058,Z889,Z889⟩,(R u65 Z1670 65),(R (R u48 (R Z2456 u44 44) 48) u64 64)⟩,⟨⟨(R u71 Z310 71),Z3718,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u6 Z1074 6),Z1852,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z527,Z3878,Z527,Z527⟩,Z1277,(R u71 Z2003 71),(R (R Z2854 u115 115) u127 127)⟩,⟨⟨(R u7 Z694 7),Z3972,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u32 Z1482 32),(R Z2300 u61 61),Z3322⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3581,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z956,(R Z4103 u107 107),Z956,Z956⟩,Z1721,Z2548⟩,⟨⟨(R u1 Z373 1),Z3775,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1116 7),Z1889,Z2765⟩,⟨⟨Z579,Z3906,Z579,Z579⟩,(R u91 Z1354 91),(R u57 Z2067 57),Z2899⟩,⟨⟨(R u71 Z730 71),Z3992,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1506,(R u48 Z2333 48),Z3373⟩⟩,⟨⟨⟨Z162,Z3620,Z162,Z162⟩,⟨Z1003,(R Z4123 u107 107),Z1003,Z1003⟩,Z1748,(R Z2593 u122 122)⟩,⟨⟨Z428,Z3813,Z428,Z428⟩,(R u71 Z1152 71),(R u6 Z1923 6),Z2787⟩,⟨⟨Z619,Z3930,Z619,Z619⟩,(R u32 Z1392 32),(R (R Z2140 u44 44) u58 58),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u1 Z798 1),Z4012,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u32 Z1538 32),Z2362,Z3422⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3665,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1039,Z4151,Z1039,Z1039⟩,(R (R Z1823 u44 44) u52 52),Z2700⟩,⟨⟨Z460,Z3840,Z460,Z460⟩,Z1196,(R u7 Z1965 7),(R u51 Z2811 51)⟩,⟨⟨(R u6 Z651 6),Z3948,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1445,(R (R Z2193 u44 44) u59 59),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z854,Z4034,Z854,Z854⟩,(R u32 Z1601 32),(R u48 Z2390 48),Z3479⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3547,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z898,(R Z4062 u127 127),Z898,Z898⟩,Z1695,(R (R u48 (R Z2461 u44 44) 48) u64 64)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3733,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u70 Z1086 70),Z1864,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R Z550 u44 44),Z3882,(R Z550 u44 44),(R Z550 u44 44)⟩,(R Z1294 u58 58),(R u48 Z2013 48),Z2862⟩,⟨⟨(R u7 Z701 7),Z3976,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1486,Z2306,Z3328⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3596,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z975 u52 52),Z4109,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1727,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u1 Z382 1),Z3782,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u7 Z1124 7),(R Z1900 u69 69),Z2770⟩,⟨⟨Z596,Z3912,Z596,Z596⟩,(R u91 Z1365 91),(R u57 Z2076 57),Z2906⟩,⟨⟨(R u32 Z745 32),(R Z3996 u107 107),(R u32 Z745 32),(R u32 Z745 32)⟩,Z1516,Z2337,Z3380⟩⟩,⟨⟨⟨Z189,Z3633,Z189,Z189⟩,⟨Z1008,(R (R Z4129 u107 107) u124 124),Z1008,Z1008⟩,(R u51 Z1754 51),(R (R (R u51 Z2616 51) u52 52) u59 59)⟩,⟨⟨Z437,Z3823,Z437,Z437⟩,Z1158,(R u70 Z1935 70),Z2792⟩,⟨⟨(R Z628 u69 69),(R Z3934 u124 124),(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1399 u27 27),Z2156,Z3178⟩,⟨⟨(R u1 Z806 1),Z4016,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1550,Z2374,Z3433⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3689,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1048,Z4160,Z1048,Z1048⟩,Z1833,Z2707⟩,⟨⟨Z469,Z3860,Z469,Z469⟩,(R Z1214 u96 96),(R u7 Z1973 7),Z2815⟩,⟨⟨(R u70 Z667 70),Z3956,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1453 u61 61),(R (R (R Z2270 u107 107) u112 112) u124 124),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z863,Z4039,Z863,Z863⟩,(R (R u32 Z1612 32) u64 64),Z2395,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3555,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z919 u27 27),Z4081,(R Z919 u27 27),(R Z919 u27 27)⟩,Z1701,(R u57 Z2497 57)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3746,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u70 Z1095 70),(R Z1875 u5 5),Z2756⟩,⟨⟨Z557,Z3886,Z557,Z557⟩,Z1312,Z2023,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u71 Z714 71),Z3980,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1491,(R (R Z2325 u105 105) u125 125),Z3337⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3606,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z984,(R Z4113 u107 107),Z984,Z984⟩,Z1736,Z2579⟩,⟨⟨(R u65 Z396 65),Z3789,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1130 7),Z1905,Z2779⟩,⟨⟨(R Z606 u5 5),Z3918,(R Z606 u5 5),(R Z606 u5 5)⟩,(R u91 (R Z1369 u89 89) 91),(R u57 Z2083 57),Z2910⟩,⟨⟨(R u48 Z752 48),Z4002,(R u48 Z752 48),(R u48 Z752 48)⟩,(R Z1528 u96 96),(R u48 Z2342 48),Z3386⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3644,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1022,Z4135,Z1022,Z1022⟩,(R u51 Z1763 51),Z2685⟩,⟨⟨Z446,Z3827,Z446,Z446⟩,(R u32 Z1172 32),(R u70 Z1944 70),Z2797⟩,⟨⟨(R u6 Z635 6),(R Z3938 u127 127),(R u6 Z635 6),(R u6 Z635 6)⟩,Z1415,(R Z2165 u105 105),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u65 Z821 65),Z4023,(R u65 Z821 65),(R u65 Z821 65)⟩,(R (R Z1584 u96 96) u127 127),Z2382,Z3441⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3703,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1057,(R Z4164 u127 127),Z1057,Z1057⟩,Z1839,(R Z2721 u61 61)⟩,⟨⟨Z481,Z3864,Z481,Z481⟩,(R u57 Z1234 57),(R u7 Z1978 7),Z2820⟩,⟨⟨(R u70 Z674 70),(R Z3960 u107 107),(R u70 Z674 70),(R u70 Z674 70)⟩,Z1462,Z2278,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z873,Z4046,Z873,Z873⟩,(R u1 Z1647 1),Z2401,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3524,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z882,(R Z4053 u107 107),Z882,Z882⟩,(R u1 Z1656 1),(R u48 Z2439 48)⟩,⟨⟨(R u71 Z303 71),Z3713,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u6 Z1069 6),Z1849,Z2729⟩,⟨⟨(R u91 Z506 91),Z3875,(R u91 Z506 91),(R u91 Z506 91)⟩,Z1272,(R u71 Z1999 71),Z2835⟩,⟨⟨Z686,Z3969,Z686,Z686⟩,(R (R Z1479 u89 89) u125 125),Z2294,Z3319⟩⟩,⟨⟨⟨Z35,Z3566,Z35,Z35⟩,⟨(R Z947 u115 115),Z4088,(R Z947 u115 115),(R Z947 u115 115)⟩,Z1715,(R u57 Z2506 57)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3760,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1105,Z1883,Z2761⟩,⟨⟨Z575,Z3903,Z575,Z575⟩,(R (R Z1320 u89 89) u122 122),Z2043,Z2891⟩,⟨⟨(R u71 Z726 71),Z3987,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u32 Z1497 32),(R u48 Z2330 48),Z3353⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3615,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z999,(R Z4120 u124 124),Z999,Z999⟩,Z1745,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z424,Z3806,Z424,Z424⟩,(R u71 Z1146 71),(R u6 Z1918 6),Z2784⟩,⟨⟨Z613,Z3925,Z613,Z613⟩,Z1389,Z2126,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R (R Z791 u96 96) u112 112),(R Z4009 u124 124),(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,Z1534,Z2354,Z3415⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3658,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1034,Z4148,Z1034,Z1034⟩,Z1799,(R (R Z2695 u115 115) u124 124)⟩,⟨⟨Z454,Z3833,Z454,Z454⟩,Z1186,Z1952,Z2808⟩,⟨⟨(R u6 Z647 6),Z3945,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1434,Z2181,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z847,Z4030,Z847,Z847⟩,(R u32 Z1593 32),(R u48 Z2387 48),Z3456⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3539,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z892,Z4059,Z892,Z892⟩,(R u65 Z1673 65),(R (R u48 (R Z2458 u44 44) 48) u64 64)⟩,⟨⟨(R u71 Z311 71),Z3719,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u6 Z1076 6),Z1853,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z532,Z3879,Z532,Z532⟩,(R Z1291 u58 58),(R u71 Z2004 71),(R (R Z2857 u115 115) u127 127)⟩,⟨⟨(R u7 Z695 7),(R Z3973 u124 124),(R u7 Z695 7),(R u7 Z695 7)⟩,(R u32 Z1483 32),(R Z2301 u61 61),Z3323⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3589,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z957,Z4104,Z957,Z957⟩,Z1722,Z2551⟩,⟨⟨(R u1 Z376 1),Z3776,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u7 Z1118 7),Z1890,Z2766⟩,⟨⟨Z580,Z3907,Z580,Z580⟩,(R u123 (R u91 Z1355 91) 123),(R u57 Z2070 57),Z2902⟩,⟨⟨(R u71 Z732 71),Z3993,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1512,Z2334,Z3375⟩⟩,⟨⟨⟨Z163,Z3623,Z163,Z163⟩,⟨Z1004,(R Z4125 u107 107),Z1004,Z1004⟩,(R u51 Z1749 51),(R u51 Z2606 51)⟩,⟨⟨Z431,Z3816,Z431,Z431⟩,(R u71 Z1153 71),(R u6 Z1924 6),Z2788⟩,⟨⟨Z622,Z3931,Z622,Z622⟩,(R u32 Z1393 32),(R (R Z2141 u44 44) u58 58),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u1 Z800 1),(R Z4013 u127 127),(R u1 Z800 1),(R u1 Z800 1)⟩,(R u32 Z1543 32),Z2363,Z3424⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3666,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1041,(R Z4152 u127 127),Z1041,Z1041⟩,(R (R Z1824 u44 44) u52 52),Z2703⟩,⟨⟨Z463,Z3854,Z463,Z463⟩,Z1202,(R u7 Z1967 7),(R u51 Z2812 51)⟩,⟨⟨(R u6 Z653 6),Z3951,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1450 u61 61),(R (R Z2194 u44 44) u59 59),(R Z3210 u122 122)⟩,⟨⟨Z856,Z4036,Z856,Z856⟩,(R (R u32 Z1609 32) u64 64),(R u48 Z2392 48),Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3548,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u51 Z902 51),Z4078,(R u51 Z902 51),(R u51 Z902 51)⟩,Z1696,(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨Z315,Z3735,Z315,Z315⟩,(R u70 Z1089 70),Z1866,Z2753⟩,⟨⟨(R Z551 u44 44),Z3883,(R Z551 u44 44),(R Z551 u44 44)⟩,(R Z1295 u58 58),(R u48 Z2016 48),Z2869⟩,⟨⟨(R u7 Z703 7),(R Z3977 u127 127),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1487,Z2311,Z3331⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3598,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z977 u52 52),(R Z4110 u124 124),(R Z977 u52 52),(R Z977 u52 52)⟩,Z1730,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R u1 Z383 1),Z3784,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u7 Z1126 7),(R Z1901 u69 69),Z2771⟩,⟨⟨Z599,Z3915,Z599,Z599⟩,(R u123 (R u91 Z1366 91) 123),(R u57 Z2078 57),Z2907⟩,⟨⟨(R u48 Z746 48),Z3997,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1517,Z2339,Z3382⟩⟩,⟨⟨⟨Z190,Z3635,Z190,Z190⟩,⟨Z1013,(R Z4130 u107 107),Z1013,Z1013⟩,Z1757,(R (R (R u51 Z2618 51) u52 52) u59 59)⟩,⟨⟨Z440,Z3824,Z440,Z440⟩,Z1163,(R u70 Z1938 70),Z2793⟩,⟨⟨(R Z630 u69 69),Z3935,(R Z630 u69 69),(R Z630 u69 69)⟩,(R u91 Z1403 91),Z2158,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u1 Z809 1),Z4018,(R u1 Z809 1),(R u1 Z809 1)⟩,(R Z1560 u27 27),(R Z2377 u112 112),Z3434⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3690,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1051 u69 69),(R Z4161 u127 127),(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1834,Z2710⟩,⟨⟨Z472,Z3861,Z472,Z472⟩,(R u57 Z1223 57),(R u7 Z1974 7),(R u51 Z2817 51)⟩,⟨⟨(R u70 Z668 70),Z3957,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1454 u61 61),(R (R (R Z2272 u107 107) u112 112) u124 124),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z866,Z4041,Z866,Z866⟩,(R (R u32 Z1613 32) u64 64),Z2396,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3559,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z925,Z4083,Z925,Z925⟩,Z1704,(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3749,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u70 Z1097 70),(R Z1876 u5 5),Z2757⟩,⟨⟨Z560,Z3896,Z560,Z560⟩,(R Z1316 u89 89),(R u48 Z2025 48),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u71 Z717 71),Z3981,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u32 Z1492 32),(R Z2326 u125 125),Z3339⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3610,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z990,Z4114,Z990,Z990⟩,Z1741,Z2580⟩,⟨⟨(R u65 Z399 65),Z3791,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1132,(R u6 Z1909 6),Z2780⟩,⟨⟨Z607,(R Z3919 u107 107),Z607,Z607⟩,Z1375,Z2086,Z2911⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z4005,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,(R Z1529 u96 96),(R u48 Z2343 48),Z3388⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3645,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R Z1025 u5 5),Z4136,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1768,Z2686⟩,⟨⟨Z448,Z3828,Z448,Z448⟩,(R u32 Z1174 32),(R u70 Z1946 70),Z2802⟩,⟨⟨(R u6 Z638 6),Z3940,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R Z1427 u96 96) u124 124),(R (R Z2166 u105 105) u122 122),Z3198⟩,⟨⟨(R u65 Z824 65),Z4025,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u32 Z1588 32),(R u48 Z2383 48),Z3443⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3707,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u6 Z1060 6),(R Z4165 u124 124),(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1841,(R Z2722 u61 61)⟩,⟨⟨(R Z495 u27 27),Z3866,(R Z495 u27 27),(R Z495 u27 27)⟩,(R u57 Z1235 57),(R u71 Z1988 71),Z2821⟩,⟨⟨(R u70 Z676 70),Z3961,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1468,Z2281,(R (R (R (R Z3313 u96 96) u112 112) u124 124) u127 127)⟩,⟨⟨Z875,(R Z4047 u127 127),Z875,Z875⟩,(R u1 Z1649 1),(R (R (R Z2429 u107 107) u112 112) u127 127),Z3517⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2463715 ok2463715)
