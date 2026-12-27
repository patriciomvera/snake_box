import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s2459785 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 2072795) (lf 155653) (lf 155653)) (node (lf 88255274378863047984037892) (lf 3539321) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 5033746499) (lf 53332555767837)) (node (node (lf 385041) (lf 3326221) (lf 385041) (lf 385041)) (node (lf 1053937981860438178) (lf 14227767303) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 128106595147973) (lf 1585320401323032608)) (node (node (lf 1237015) (lf 3506485) (lf 1237015) (lf 1237015)) (node (lf 3959873587) (lf 102265856147496) (lf 3959873587) (lf 3959873587)) (lf 14966972619) (lf 128108474212521)) (node (node (lf 12684861595) (lf 3359063) (lf 12684861595) (lf 12684861595)) (node (lf 11584834534455803985946) (lf 128657222615126) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 1540278906820018198) (lf 1957999))) (node (node (node (lf 1597587) (lf 16980484317) (lf 1597587) (lf 1597587)) (node (lf 30239321546787) (lf 1089553) (lf 30239321546787) (lf 30239321546787)) (lf 46734412161093) (lf 123709890928845)) (node (node (lf 1695919) (lf 3227927) (lf 1695919) (lf 1695919)) (node (lf 11611234469) (lf 16912449543) (lf 11611234469) (lf 11611234469)) (lf 12175256455500821782594) (lf 8302034753247350751392)) (node (node (lf 118209782210711) (lf 3244351) (lf 118209782210711) (lf 118209782210711)) (node (lf 12685058197) (lf 119858847760436) (lf 12685058197) (lf 12685058197)) (lf 101553901350691461298487312) (lf 59930564976683)) (node (node (lf 4228112407) (lf 3277151) (lf 4228112407) (lf 4228112407)) (node (lf 12685107357) (lf 131956697071716) (lf 12685107357) (lf 12685107357)) (lf 136903762043081) (lf 132507192090799))) (node (node (node (lf 581639) (lf 141304224686305) (lf 581639) (lf 581639)) (node (lf 1384489) (lf 14362001413) (lf 1384489) (lf 1384489)) (lf 125908377247941) (lf 53332690001999)) (node (node (lf 1812127763) (lf 3359011) (lf 1812127763) (lf 1812127763)) (node (lf 4228243495) (lf 14362001425) (lf 4228243495) (lf 4228243495)) (lf 7315497035) (lf 59930162520101)) (node (node (lf 14563877013) (lf 3211591) (lf 14563877013) (lf 14563877013)) (node (lf 104465886920854) (lf 136351656640566) (lf 104465886920854) (lf 104465886920854)) (lf 5839151171) (lf 68726792478765)) (node (node (lf 53328528777241) (lf 3424615) (lf 53328528777241) (lf 53328528777241)) (lf 4228341815) (lf 9150593986187708924056) (lf 132507192074449))) (node (node (node (lf 630801) (lf 3326211) (lf 630801) (lf 630801)) (node (lf 58827831877675) (lf 139271) (lf 58827831877675) (lf 58827831877675)) (lf 118210990497987) (lf 123710025162959)) (node (node (lf 46732801155093) (lf 3522857) (lf 46732801155093) (lf 46732801155093)) (node (lf 62125695672361) (lf 92369177608216) (lf 62125695672361) (lf 62125695672361)) (lf 8707854109071898132676) (lf 1062977070777794724)) (node (node (lf 981871590655615122) (lf 3440975) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 16711590041) (lf 125357748158536) (lf 16711590041) (lf 16711590041)) (lf 121510599237781) (lf 130307900350669)) (node (node (lf 6644097059) (lf 3441009) (lf 6644097059) (lf 6644097059)) (lf 1564833) (lf 14832853195) (lf 811091)))) (node (node (node (node (lf 548871) (lf 1794235) (lf 548871) (lf 548871)) (node (lf 99517413499043) (lf 3391869) (lf 99517413499043) (lf 99517413499043)) (lf 6644392003) (lf 68725718556701)) (node (node (lf 647175) (lf 3260687) (lf 647175) (lf 647175)) (node (lf 1417261) (lf 14630469639) (lf 1417261) (lf 1417261)) (lf 128107668906181) (lf 123710025212065)) (node (node (lf 47830836387863) (lf 3424567) (lf 47830836387863) (lf 47830836387863)) (node (lf 3959840787) (lf 119858042454056) (lf 3959840787) (lf 3959840787)) (lf 16040845519) (lf 136904835670185)) (node (node (lf 14832378013) (lf 3490135) (lf 14832378013) (lf 14832378013)) (node (lf 1548349) (lf 123159932829786) (lf 1548349) (lf 1548349)) (lf 122060287959238) (lf 7584211023))) (node (node (node (lf 73733) (lf 139104127525053) (lf 73733) (lf 73733)) (node (lf 3691323431) (lf 11274616837) (lf 3691323431) (lf 3691323431)) (lf 97926090784102505085681668) (lf 139103322218653)) (node (node (lf 270353) (lf 3424537) (lf 270353) (lf 270353)) (node (lf 12684992677) (lf 11274616849) (lf 12684992677) (lf 12684992677)) (lf 120410416455883) (lf 9445746396616225063072)) (node (node (lf 18143619768341) (lf 3547567) (lf 18143619768341) (lf 18143619768341)) (node (lf 1499191) (lf 131953475846196) (lf 1499191) (lf 1499191)) (lf 132505178579145) (lf 13355938164705535475754)) (node (node (lf 10805829783) (lf 3408225) (lf 10805829783) (lf 10805829783)) (node (lf 139100906021045) (lf 136355146301546) (lf 139100906021045) (lf 139100906021045)) (lf 136904298930389) (lf 131407344681134))) (node (node (node (lf 1630343) (lf 17249018097) (lf 1630343) (lf 1630343)) (node (lf 10920688686960707141640) (lf 15033171973) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 8412670172895966150788) (lf 6510338079)) (node (node (lf 5570256915) (lf 3178789) (lf 5570256915) (lf 5570256915)) (node (lf 12819243183) (lf 15033171985) (lf 12819243183) (lf 12819243183)) (lf 6241755205) (lf 1603340847750594596)) (node (node (lf 50031738724379) (lf 3408201) (lf 50031738724379) (lf 50031738724379)) (node (lf 16711606453) (lf 117660227125306) (lf 16711606453) (lf 16711606453)) (lf 102157552558725185994768402) (lf 68727060930637)) (node (node (lf 15100813471) (lf 3359083) (lf 15100813471) (lf 15100813471)) (lf 4228309023) (lf 52233044189211) (lf 132507057856689))) (node (node (node (lf 630829) (lf 3482023) (lf 630829) (lf 630829)) (node (lf 10994736874783114616866) (lf 10200743943) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 963880284776317062) (lf 1008928926708908190)) (node (node (lf 83418980840616371454885892) (lf 3260715) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11879702701) (lf 109961363914776) (lf 11879702701) (lf 11879702701)) (lf 7449747535) (lf 7449665575)) (node (node (lf 2214830107) (lf 3293521) (lf 2214830107) (lf 2214830107)) (node (lf 16711491737) (lf 138551887888456) (lf 16711491737) (lf 16711491737)) (lf 990910679573102740) (lf 139104396091621)) (node (node (lf 11476967587) (lf 3391859) (lf 11476967587) (lf 11476967587)) (lf 1548465) (lf 1810525) (lf 2039929)))) (node (node (node (node (lf 9518817198302440767492) (lf 208915598770268) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125906229469349) (lf 3506557) (lf 125906229469349) (lf 125906229469349)) (lf 13624729795) (lf 105181121517887267174711324)) (node (node (lf 1302673) (lf 3490067) (lf 1302673) (lf 1302673)) (node (lf 7315234859) (lf 15301640199) (lf 7315234859) (lf 7315234859)) (lf 8560226109437932765320) (lf 141302345490593)) (node (node (lf 84022336846697872777953286) (lf 3359035) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 33538661834773) (lf 131952670539816) (lf 33538661834773) (lf 33538661834773)) (lf 62127843434569) (lf 1117020815994978472)) (node (node (lf 8117414157133615939732) (lf 3440987) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 68723570860077) (lf 136354072559706) (lf 68723570860077) (lf 68723570860077)) (lf 122060220711062) (lf 909419))) (node (node (node (lf 1122437) (lf 901182) (lf 1122437) (lf 1122437)) (node (lf 88858040197222780681601030) (lf 12214255621) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 117111478853827) (lf 8265136760400524181660)) (node (node (lf 1319057) (lf 3162395) (lf 1319057) (lf 1319057)) (node (lf 1433647) (lf 12214255633) (lf 1433647) (lf 1433647)) (lf 129207314800843) (lf 6778806307)) (node (node (lf 10330320810210796666888) (lf 3490115) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 34638307581975) (lf 109963377180726) (lf 34638307581975) (lf 34638307581975)) (lf 8855378520966094717072) (lf 62129722712165)) (node (node (lf 12819095707) (lf 3375461) (lf 12819095707) (lf 12819095707)) (node (lf 16980091053) (lf 138555109113976) (lf 16980091053) (lf 16980091053)) (lf 136903762026649) (lf 1657386792662171728))) (node (node (node (lf 79791760533807327459983364) (lf 3162371) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1333091880732491784) (lf 15704342533) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 47833655337027) (lf 6376087631)) (node (node (lf 10403111059) (lf 3211559) (lf 10403111059) (lf 10403111059)) (node (lf 16040452267) (lf 15704342545) (lf 16040452267) (lf 16040452267)) (lf 13758980293) (lf 130307766132933)) (node (node (lf 10404368998033204142098) (lf 3539273) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12282306713) (lf 128655343566906) (lf 12282306713) (lf 12282306713)) (lf 46734814781461) (lf 110016824881924623630630956)) (node (node (lf 8264866511433774596240) (lf 3178861) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 12819325087) (lf 52232909905947) (lf 141303419314353))) (node (node (node (lf 1679505) (lf 3178761) (lf 1679505) (lf 1679505)) (node (lf 129204361732267) (lf 12080021511) (lf 129204361732267) (lf 129204361732267)) (lf 40136939708425) (lf 53332690051153)) (node (node (lf 117108525703317) (lf 3244337) (lf 117108525703317) (lf 117108525703317)) (node (lf 132503030833321) (lf 123155503644696) (lf 132503030833321) (lf 132503030833321)) (lf 7449731143) (lf 196819158614054)) (node (node (lf 2214830101) (lf 3277139) (lf 2214830101) (lf 2214830101)) (node (lf 34638710399019) (lf 125358553464916) (lf 34638710399019) (lf 34638710399019)) (lf 990910679573102740) (lf 139104396091565)) (node (node (lf 29139809902627) (lf 3539315) (lf 29139809902627) (lf 29139809902627)) (lf 1450145) (lf 53332555816989) (lf 3080313)))) (node (node (node (node (lf 1204359) (lf 1711436585126035516) (lf 1204359) (lf 1204359)) (node (lf 8412526037914533249156) (lf 1105925) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 55530236715075) (lf 123709890977949)) (node (node (lf 1433735) (lf 3227925) (lf 1433735) (lf 1433735)) (node (lf 4094009381) (lf 16107044871) (lf 4094009381) (lf 4094009381)) (lf 58829040083011) (lf 123709890896033)) (node (node (lf 118209782161559) (lf 3178813) (lf 118209782161559) (lf 118209782161559)) (node (lf 1387141674136125460) (lf 102266661453876) (lf 1387141674136125460) (lf 1387141674136125460)) (lf 62128917192781) (lf 61030211084363)) (node (node (lf 6375612447) (lf 3277149) (lf 6375612447) (lf 6375612447)) (node (lf 11658617006051033448476) (lf 131956428636256) (lf 11658617006051033448476) (lf 11658617006051033448476)) (lf 119311441764505) (lf 7449960495))) (node (node (node (lf 1105927) (lf 7382745150) (lf 1105927) (lf 1105927)) (node (lf 100617059360931) (lf 13422362629) (lf 100617059360931) (lf 100617059360931)) (lf 125908377182403) (lf 9298167940976408625308)) (node (node (lf 1543675923) (lf 3178785) (lf 1543675923) (lf 1543675923)) (node (lf 7449485359) (lf 13422362641) (lf 7449485359) (lf 7449485359)) (lf 1679437) (lf 7181459523)) (node (node (lf 1261025489527668744) (lf 3260741) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 1396149973036613654) (lf 123157516910646) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 6107603027) (lf 68726792478821)) (node (node (lf 14966841503) (lf 3506533) (lf 14966841503) (lf 14966841503)) (lf 9298010295745849426076) (lf 136903761928345) (lf 1657386792527724592))) (node (node (node (lf 7379382255801213173892) (lf 3227907) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 15637815465) (lf 16643981317) (lf 15637815465) (lf 15637815465)) (lf 5839069255) (lf 105784551419033653416149022)) (node (node (lf 46731190509587) (lf 3408169) (lf 46731190509587) (lf 46731190509587)) (node (lf 8781505959783715651750) (lf 16643981329) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 15906513101) (lf 129757943210180)) (node (node (lf 120407194837147) (lf 3293515) (lf 120407194837147) (lf 120407194837147)) (node (lf 1482905) (lf 116561655005256) (lf 1482905) (lf 1482905)) (lf 1531270608053633044) (lf 139104396091627)) (node (node (lf 3422855203) (lf 3342701) (lf 3422855203) (lf 3422855203)) (lf 860289795624386718) (lf 12765570287955624935450) (lf 8892402629997261095088))) (node (node (node (lf 1679517) (lf 3195149) (lf 1679517) (lf 1679517)) (node (lf 102816082649251) (lf 12482723847) (lf 102816082649251) (lf 102816082649251)) (lf 12101424440460528091144) (lf 1585320401457348688)) (node (node (lf 7822122132367603810436) (lf 3375413) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3691421747) (lf 136349643374616) (lf 3691421747) (lf 3691421747)) (lf 14027448519) (lf 132506789388489)) (node (node (lf 6241361941) (lf 3424597) (lf 6241361941) (lf 6241361941)) (node (lf 34638576115739) (lf 138552693194836) (lf 34638576115739) (lf 34638576115739)) (lf 47834326425623) (lf 9298240007368016167084)) (node (node (lf 55528357437477) (lf 3424633) (lf 55528357437477) (lf 55528357437477)) (lf 4765294659) (lf 68725718605901) (lf 17249018073))))) (node (node (node (node (node (lf 548869) (lf 2072763) (lf 548869) (lf 548869)) (node (lf 88255274414894044026257412) (lf 3187075) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 5570617411) (lf 68725987057741)) (node (node (lf 647185) (lf 3162383) (lf 647185) (lf 647185)) (node (lf 1053944579064430763) (lf 14228185172) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 119311039013063) (lf 123710025212121)) (node (node (lf 30238247673875) (lf 3522869) (lf 30238247673875) (lf 30238247673875)) (node (lf 3691405347) (lf 109962437656616) (lf 3691405347) (lf 3691405347)) (lf 16040714443) (lf 136905372803273)) (node (node (lf 14832345243) (lf 3408215) (lf 14832345243) (lf 14832345243)) (node (lf 11584825526706189451290) (lf 131955757547606) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 1540282755446259734) (lf 7584211051))) (node (node (node (lf 1597603) (lf 16980484285) (lf 1597603) (lf 1597603)) (node (lf 2751782947) (lf 1187973) (lf 2751782947) (lf 2751782947)) (lf 55530505183301) (lf 139103322218709)) (node (node (lf 927837191354318982) (lf 3277079) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 15906218155) (lf 16912539772) (lf 15906218155) (lf 15906218155)) (lf 12175328513094859710530) (lf 9445746397716005191840)) (node (node (lf 6715326495144419672198) (lf 3277119) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12148056213) (lf 123157382692916) (lf 12148056213) (lf 12148056213)) (lf 101553901350691461298454544) (lf 61030076801099)) (node (node (lf 6375596055) (lf 3318163) (lf 6375596055) (lf 6375596055)) (node (lf 16980091067) (lf 136354743648356) (lf 16980091067) (lf 16980091067)) (lf 119311441666201) (lf 131957436268750))) (node (node (node (lf 1122439) (lf 17249050865) (lf 1122439) (lf 1122439)) (node (lf 26940786663461) (lf 14362386518) (lf 26940786663461) (lf 26940786663461)) (lf 7822338331541218279556) (lf 6510338135)) (node (node (lf 3422740499) (lf 3391779) (lf 3422740499) (lf 3422740499)) (node (lf 7449468967) (lf 14362484822) (lf 7449468967) (lf 7449468967)) (lf 5436448837) (lf 55531981545509)) (node (node (lf 7969714099905612644488) (lf 3227975) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1499317) (lf 138550679928886) (lf 1499317) (lf 1499317)) (lf 5839151123) (lf 68727060930661)) (node (node (lf 10625473221738958618640) (lf 3457383) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 4228341807) (lf 1794139) (lf 132507191877809))) (node (node (node (lf 237573) (lf 3350935) (lf 237573) (lf 237573)) (node (lf 58827831894059) (lf 1187847) (lf 58827831894059) (lf 58827831894059)) (lf 118211393167559) (lf 123710025162911)) (node (node (lf 46732801187861) (lf 3162411) (lf 46732801187861) (lf 46732801187861)) (node (lf 11215841098488869093392) (lf 98966247473176) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 1695823) (lf 7449894983)) (node (node (lf 981886983952629915) (lf 3178833) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1384601) (lf 128656283091016) (lf 1384601) (lf 1384601)) (lf 119311307415701) (lf 130307900350637)) (node (node (lf 6644129827) (lf 3457393) (lf 6644129827) (lf 6644129827)) (lf 2105535) (lf 14967070923) (lf 811059)))) (node (node (node (node (lf 286739) (lf 138554170359994) (lf 286739) (lf 286739)) (node (lf 125905692565667) (lf 3416479) (lf 125905692565667) (lf 125905692565667)) (lf 97322144410151951708749891) (lf 105180088500219139439820828)) (node (node (lf 385055) (lf 3293455) (lf 385055) (lf 385055)) (node (lf 3288703019) (lf 14630838362) (lf 3288703019) (lf 3288703019)) (lf 128107668971721) (lf 123710025179345)) (node (node (lf 47832447000599) (lf 3473719) (lf 47832447000599) (lf 47832447000599)) (node (lf 92484965266054652776169490) (lf 123156577386536) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 8781650092566125297862) (lf 1117024664621449416)) (node (node (lf 12684861589) (lf 3539287) (lf 12684861589) (lf 12684861589)) (node (lf 33539064504365) (lf 125358956118106) (lf 33539064504365) (lf 33539064504365)) (lf 122060287959190) (lf 7584210991))) (node (node (node (lf 172037) (lf 1153060608667254972) (lf 172037) (lf 172037)) (node (lf 3154436131) (lf 11275378728) (lf 3154436131) (lf 3154436131)) (lf 97926681079912863791333380) (lf 139103053717709)) (node (node (lf 401425) (lf 3473689) (lf 401425) (lf 401425)) (node (lf 15906218149) (lf 11275477032) (lf 15906218149) (lf 15906218149)) (lf 129206509478091) (lf 827491)) (node (node (lf 13745439023113) (lf 3391811) (lf 13745439023113) (lf 13745439023113)) (node (lf 34638307680295) (lf 136351522422836) (lf 34638307680295) (lf 34638307680295)) (lf 132506252353741) (lf 13355938164155175485482)) (node (node (lf 12819112095) (lf 3440993) (lf 12819112095) (lf 12819112095)) (node (lf 12685058221) (lf 138554169589866) (lf 12685058221) (lf 12685058221)) (lf 123709622493337) (lf 1974385))) (node (node (node (lf 1122313) (lf 17249018081) (lf 1122313) (lf 1122313)) (node (lf 1333091880732508196) (lf 15033475168) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 8412670172896167501956) (lf 52232909938767)) (node (node (lf 82814444134824463330082835) (lf 3195173) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 16040468655) (lf 15033573472) (lf 16040468655) (lf 16040468655)) (lf 7315497029) (lf 1603336999258325028)) (node (node (lf 50031738740763) (lf 3424585) (lf 50031738740763) (lf 50031738740763)) (node (lf 1499305) (lf 119859250413626) (lf 1499305) (lf 1499305)) (lf 1744981) (lf 68727060930605)) (node (node (lf 123705863938201) (lf 3391851) (lf 123705863938201) (lf 123705863938201)) (lf 11732412989545260630046) (lf 51133398278219) (lf 141303419347153))) (node (node (node (lf 9887797121271134814212) (lf 3514795) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 10994736881380318609451) (lf 10201653272) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 963883583311200390) (lf 1008928926440472734)) (node (node (lf 117108257235091) (lf 3309867) (lf 117108257235091) (lf 117108257235091)) (node (lf 132503030849705) (lf 116558433779736) (lf 132503030849705) (lf 132503030849705)) (lf 6375989323) (lf 196819964149830)) (node (node (lf 1946378261) (lf 3342673) (lf 1946378261) (lf 1946378261)) (node (lf 1116992775226982552) (lf 117661971955796) (lf 1116992775226982552) (lf 1116992775226982552)) (lf 120960776315028) (lf 132507057823949)) (node (node (lf 11476983971) (lf 3424627) (lf 11476983971) (lf 11476983971)) (lf 1548449) (lf 53332555817045) (lf 3080313)))) (node (node (node (node (lf 1204357) (lf 208915598770236) (lf 1204357) (lf 1204357)) (node (lf 125906229502117) (lf 3539325) (lf 125906229502117) (lf 125906229502117)) (lf 1613893) (lf 123709890978005)) (node (node (lf 1433745) (lf 3522835) (lf 1433745) (lf 1433745)) (node (lf 3288703013) (lf 15301927012) (lf 3288703013) (lf 3288703013)) (lf 8560262138234951729288) (lf 123709890961617)) (node (node (lf 84023517438318590189256710) (lf 3391803) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 29140480991253) (lf 136350717116456) (lf 29140480991253) (lf 29140480991253)) (lf 62128917192783) (lf 1117024664621220008)) (node (node (lf 1302559) (lf 3490139) (lf 1302559) (lf 1302559)) (node (lf 68723570860061) (lf 138553095848026) (lf 68723570860061) (lf 68723570860061)) (lf 123709622509781) (lf 7449960527))) (node (node (node (lf 1220741) (lf 770110) (lf 1220741) (lf 1220741)) (node (lf 96218610196643) (lf 12214902838) (lf 96218610196643) (lf 96218610196643)) (lf 125907571876035) (lf 9298167940976811344028)) (node (node (lf 1450129) (lf 3195163) (lf 1450129) (lf 1450129)) (node (lf 3288719403) (lf 12215001142) (lf 3288719403) (lf 3288719403)) (lf 981897982156300482) (lf 876643)) (node (node (lf 1261025489527685140) (lf 3178821) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 1396149973036711974) (lf 116560447045686) (lf 1396149973036711974) (lf 1396149973036711974)) (lf 8855446076609906966672) (lf 68727060930667)) (node (node (lf 14966579355) (lf 3391845) (lf 14966579355) (lf 14966579355)) (lf 16980091037) (lf 136904298930377) (lf 1657386792662171696))) (node (node (node (lf 79791760605864921497911300) (lf 3187075) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 15637749927) (lf 15704563818) (lf 15637749927) (lf 15637749927)) (lf 4899528771) (lf 6376087583)) (node (node (lf 1220629) (lf 3227943) (lf 1220629) (lf 1220629)) (node (lf 12819226791) (lf 15704662122) (lf 12819226791) (lf 12819226791)) (lf 14832738507) (lf 130307766132901)) (node (node (lf 10404369013426501156891) (lf 3162443) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 16711606441) (lf 131953878499386) (lf 16711606441) (lf 16711606441)) (lf 51132995510293) (lf 110016382146554406048989228)) (node (node (lf 1335331) (lf 3195245) (lf 1335331) (lf 1335331)) (lf 12819292335) (lf 50033349713947) (lf 132506789224625))) (node (node (node (lf 1417349) (lf 3211529) (lf 1417349) (lf 1417349)) (node (lf 102815948431523) (lf 12080701492) (lf 102815948431523) (lf 102815948431523)) (lf 44535120453641) (lf 53332690051105)) (node (node (lf 117110136316053) (lf 3309873) (lf 117110136316053) (lf 117110136316053)) (node (lf 16174686381) (lf 125354526933016) (lf 16174686381) (lf 16174686381)) (lf 7449862223) (lf 196819963920422)) (node (node (lf 4093911069) (lf 3342675) (lf 4093911069) (lf 4093911069)) (node (lf 34638710399003) (lf 128657088397396) (lf 34638710399003) (lf 34638710399003)) (lf 1761367) (lf 139104127590605)) (node (node (lf 55528088969251) (lf 3252619) (lf 55528088969251) (lf 55528088969251)) (lf 2105505) (lf 51133398294605) (lf 3080313)))) (node (node (node (node (lf 1335431) (lf 1711436585126035516) (lf 1335431) (lf 1335431)) (node (lf 8412526040113556504708) (lf 1089543) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 46734412128323) (lf 121510733455565)) (node (node (lf 1695879) (lf 3277077) (lf 1695879) (lf 1695879)) (node (lf 7315234853) (lf 16107233392) (lf 7315234853) (lf 7315234853)) (lf 58829979623499) (lf 141302345441489)) (node (node (lf 100615985488019) (lf 3277117) (lf 100615985488019) (lf 100615985488019)) (node (lf 1387137825643986964) (lf 109963242962996) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 62128917192777) (lf 61030211084331)) (node (node (lf 2080595991) (lf 3342685) (lf 2080595991) (lf 2080595991)) (node (lf 11658900734477227884572) (lf 136354475212896) (lf 11658900734477227884572) (lf 11658900734477227884572)) (lf 123709622509769) (lf 909391))) (node (node (node (lf 73735) (lf 141304224751857) (lf 73735) (lf 73735)) (node (lf 783718705347707014) (lf 13422862408) (lf 783718705347707014) (lf 783718705347707014)) (lf 117111747322053) (lf 1826911)) (node (node (lf 1812111379) (lf 3211553) (lf 1812111379) (lf 1812111379)) (node (lf 3154468903) (lf 13422960712) (lf 3154468903) (lf 3154468903)) (lf 5436448843) (lf 7181459491)) (node (node (lf 10268893333) (lf 3293509) (lf 10268893333) (lf 10268893333)) (node (lf 11437260579116744491030) (lf 125356540198966) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 5704933443) (lf 59930565189709)) (node (node (lf 8191210140627843104918) (lf 3539301) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1564735) (lf 9150593986187843240088) (lf 132507192107217))) (node (node (node (lf 7379454313395251101828) (lf 3252619) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8560081976655523119240) (lf 16644087928) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 5839052867) (lf 123710025195735)) (node (node (lf 46732801122323) (lf 3424553) (lf 46732801122323) (lf 46732801122323)) (node (lf 1450033) (lf 16644186232) (lf 1450033) (lf 1450033)) (lf 14832738501) (lf 129757943210148)) (node (node (lf 120407060603027) (lf 3342667) (lf 120407060603027) (lf 120407060603027)) (node (lf 2039989) (lf 117661166649416) (lf 2039989) (lf 2039989)) (lf 12544200348022960848916) (lf 132507057873101)) (node (node (lf 6644080675) (lf 3285391) (lf 6644080675) (lf 6644080675)) (lf 1564861) (lf 12765561280206010400794) (lf 9445818464107209818288))) (node (node (node (lf 1679533) (lf 3244301) (lf 1679533) (lf 1679533)) (node (lf 129204361715875) (lf 12483354682) (lf 129204361715875) (lf 129204361715875)) (lf 1477220814650114056) (lf 1585320401457348640)) (node (node (lf 7822230218758660702340) (lf 3391797) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3959857203) (lf 138548666662936) (lf 3959857203) (lf 3959857203)) (lf 14966989007) (lf 132506789388457)) (node (node (lf 6241624093) (lf 3473749) (lf 6241624093) (lf 6241624093)) (node (lf 34638576050203) (lf 119861129461846) (lf 34638576050203) (lf 34638576050203)) (lf 52232641372183) (lf 8855504637150434525356)) (node (node (lf 55528894308389) (lf 3449251) (lf 55528894308389) (lf 55528894308389)) (lf 5033730115) (lf 68725718605853) (lf 16712016089))))) (node (node (node (node (node (lf 155655) (lf 1925339) (lf 155655) (lf 155655)) (node (lf 95119098552483) (lf 3219847) (lf 95119098552483) (lf 95119098552483)) (lf 6644359235) (lf 68725987057693)) (node (node (lf 253959) (lf 3211535) (lf 253959) (lf 253959)) (node (lf 1053944578930204834) (lf 14362001415) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 119311039013061) (lf 123710025212113)) (node (node (lf 47830433718291) (lf 3359031) (lf 47830433718291) (lf 47830433718291)) (node (lf 3691405331) (lf 116559507521576) (lf 3691405331) (lf 3691405331)) (lf 14966972615) (lf 136905372803241)) (node (node (lf 10805813397) (lf 3424599) (lf 10805813397) (lf 10805813397)) (node (lf 11584834533905444192282) (lf 136353804124246) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 12617996332616565440534) (lf 7584211051))) (node (node (node (lf 873787397950718084) (lf 16980353213) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 30239724216359) (lf 10200743941) (lf 30239724216359) (lf 30239724216359)) (lf 55531042054213) (lf 123709890928797)) (node (node (lf 1187857) (lf 3375385) (lf 1187857) (lf 1187857)) (node (lf 11879686309) (lf 10200743953) (lf 11879686309) (lf 11879686309)) (lf 12175328519692063703115) (lf 9445746397716005126304)) (node (node (lf 7895918115861830975622) (lf 3309887) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 103915996881045) (lf 125356405981236) (lf 103915996881045) (lf 103915996881045)) (lf 132506252353743) (lf 61030076801067)) (node (node (lf 6375858207) (lf 3342687) (lf 6375858207) (lf 6375858207)) (node (lf 103916399665325) (lf 138553766936676) (lf 103916399665325) (lf 103916399665325)) (lf 136903762043033) (lf 131957436268718))) (node (node (node (lf 1237127) (lf 17249050849) (lf 1237127) (lf 1237127)) (node (lf 22542605918217) (lf 14630469637) (lf 22542605918217) (lf 22542605918217)) (lf 8412634141899923931268) (lf 53332690001951)) (node (node (lf 5570224147) (lf 3457315) (lf 5570224147) (lf 5570224147)) (node (lf 7449600047) (lf 14630469649) (lf 7449600047) (lf 7449600047)) (lf 6241787981) (lf 59930162274341)) (node (node (lf 1269787) (lf 3342663) (lf 1269787) (lf 1269787)) (node (lf 12282405033) (lf 109963645616186) (lf 12282405033) (lf 12282405033)) (lf 6107586627) (lf 62129722662989)) (node (node (lf 10625756950164884652048) (lf 3506535) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 4228341791) (lf 52233044189267) (lf 141303419347177))) (node (node (node (lf 368669) (lf 3416479) (lf 368669) (lf 368669)) (node (lf 58827831861283) (lf 1105937) (lf 58827831861283) (lf 58827831861283)) (lf 118211393151171) (lf 122610245099727)) (node (node (lf 83417800140907063963435012) (lf 3195179) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11216124826914795126800) (lf 100065759117336) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 5436465223) (lf 7449894951)) (node (node (lf 981886983952621714) (lf 3211601) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 2039977) (lf 131954818023496) (lf 2039977) (lf 2039977)) (lf 121510330671253) (lf 139104127639757)) (node (node (lf 87650737709102135901454371) (lf 3482023) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 12819243169) (lf 14967070875) (lf 679987)))) (node (node (node (node (lf 548883) (lf 2072701) (lf 548883) (lf 548883)) (node (lf 125906229436579) (lf 3441021) (lf 125906229436579) (lf 125906229436579)) (lf 13356277955) (lf 105181121531399715726983196)) (node (node (lf 647215) (lf 3326223) (lf 647215) (lf 647215)) (node (lf 3020251173) (lf 15033171975) (lf 3020251173) (lf 3020251173)) (lf 8560262142083443769540) (lf 123710025179297)) (node (node (lf 47832446984211) (lf 3506487) (lf 47832446984211) (lf 47832446984211)) (node (lf 1482805) (lf 125355600674856) (lf 1482805) (lf 1482805)) (lf 1712209) (lf 1117024664621449384)) (node (node (lf 14832345237) (lf 3359067) (lf 14832345237) (lf 14832345237)) (node (lf 33539064504349) (lf 128657491050586) (lf 33539064504349) (lf 33539064504349)) (lf 118761685827734) (lf 7584211023))) (node (node (node (lf 303109) (lf 7449862207) (lf 303109) (lf 303109)) (node (lf 3691307043) (lf 12080021509) (lf 3691307043) (lf 3691307043)) (lf 97926681115941660810297348) (lf 139103053717661)) (node (node (lf 663569) (lf 3490073) (lf 663569) (lf 663569)) (node (lf 15906349229) (lf 12080021521) (lf 15906349229) (lf 15906349229)) (lf 120410282221763) (lf 7181475939)) (node (node (lf 18143619768329) (lf 3424579) (lf 18143619768329) (lf 18143619768329)) (node (lf 34638307680279) (lf 138550545711156) (lf 34638307680279) (lf 34638307680279)) (lf 132506252353737) (lf 1071986469458493610)) (node (node (lf 14966595743) (lf 3490145) (lf 14966595743) (lf 14966595743)) (node (lf 12685058205) (lf 136355548954736) (lf 12685058205) (lf 12685058205)) (lf 136903762026697) (lf 62129856946257))) (node (node (node (lf 40134926082057) (lf 17248952545) (lf 40134926082057) (lf 40134926082057)) (node (lf 1333088032240467976) (lf 15301640197) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 1630279) (lf 6376087639)) (node (node (lf 10134659219) (lf 3227941) (lf 10134659219) (lf 10134659219)) (node (lf 11745452199) (lf 15301640209) (lf 11745452199) (lf 11745452199)) (lf 7315628109) (lf 13134568224772871192612)) (node (node (lf 50031738707987) (lf 3457353) (lf 50031738707987) (lf 50031738707987)) (node (lf 1499289) (lf 123157785346106) (lf 1499289) (lf 1499289)) (lf 51132995625029) (lf 68726792429645)) (node (node (lf 15100813469) (lf 3441003) (lf 15100813469) (lf 15100813469)) (lf 12819325111) (lf 51133398278171) (lf 132507057660081))) (node (node (node (lf 1286289) (lf 3547567) (lf 1286289) (lf 1286289)) (node (lf 96218878664867) (lf 11274616839) (lf 96218878664867) (lf 96218878664867)) (lf 1646665) (lf 1004422578034032798)) (node (node (lf 117108525670547) (lf 3178801) (lf 117108525670547) (lf 117108525670547)) (node (lf 16174686383) (lf 117657945423896) (lf 16174686383) (lf 16174686383)) (lf 7449731147) (lf 196819964149798)) (node (node (lf 4093878299) (lf 3162451) (lf 4093878299) (lf 4093878299)) (node (lf 1531963) (lf 119860995244116) (lf 1531963) (lf 1531963)) (lf 118761551593620) (lf 132507057823917)) (node (node (lf 93469629776035) (lf 3473779) (lf 93469629776035) (lf 93469629776035)) (lf 12685025441) (lf 53332555817037) (lf 3080313)))) (node (node (node (node (lf 1335429) (lf 208915598639164) (lf 1335429) (lf 1335429)) (node (lf 6641602578041397330052) (lf 3383707) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 42336097181763) (lf 123709890977997)) (node (node (lf 1695889) (lf 3178773) (lf 1695889) (lf 1695889)) (node (lf 4094042157) (lf 15704342535) (lf 4094042157) (lf 4094042157)) (lf 8560262142083443769480) (lf 141302345474265)) (node (node (lf 84023517546408279781031942) (lf 3440955) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 33538661720085) (lf 138549740404776) (lf 33538661720085) (lf 33538661720085)) (lf 53331750395977) (lf 1925227)) (node (node (lf 2214846487) (lf 3178845) (lf 2214846487) (lf 2214846487)) (node (lf 68723570810925) (lf 125359358771296) (lf 68723570810925) (lf 68723570810925)) (lf 119311441764553) (lf 7449960495))) (node (node (node (lf 1351813) (lf 7382745150) (lf 1351813) (lf 1351813)) (node (lf 100616656707747) (lf 12482723845) (lf 100616656707747) (lf 100616656707747)) (lf 117111747289283) (lf 9298167940976811278492)) (node (node (lf 1712273) (lf 3244315) (lf 1712273) (lf 1712273)) (node (lf 3288719399) (lf 12482723857) (lf 3288719399) (lf 3288719399)) (lf 1053955576194228418) (lf 811075)) (node (node (lf 1261021641035644936) (lf 3195205) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1396149973036711958) (lf 117659958689846) (lf 1396149973036711958) (lf 1396149973036711958)) (lf 8855446076609772716176) (lf 62129722712141)) (node (node (lf 12819095703) (lf 3424613) (lf 12819095703) (lf 12819095703)) (lf 139100905971885) (lf 123709622395033) (lf 13577312605488510795824))) (node (node (node (lf 110512261243017) (lf 3195139) (lf 110512261243017) (lf 110512261243017)) (node (lf 11879653541) (lf 16107044869) (lf 11879653541) (lf 11879653541)) (lf 47834058006599) (lf 6376054863)) (node (node (lf 29138736029715) (lf 3309863) (lf 29138736029715) (lf 29138736029715)) (node (lf 16040452263) (lf 16107044881) (lf 16040452263) (lf 16040452263)) (lf 14027432133) (lf 128108474179749)) (node (node (lf 87421711769747) (lf 3195211) (lf 87421711769747) (lf 87421711769747)) (node (lf 16711606425) (lf 136351925076026) (lf 16711606425) (lf 16711606425)) (lf 1531274456545771588) (lf 110016824881924623630434348)) (node (node (lf 2617548835) (lf 3244397) (lf 2617548835) (lf 2617548835)) (lf 12819292319) (lf 12765570287955625001034) (lf 9445818464107210014928))) (node (node (node (lf 1679493) (lf 3227913) (lf 1679493) (lf 1679493)) (node (lf 129204227498147) (lf 12214255623) (lf 129204227498147) (lf 129204227498147)) (lf 1477224663142154308) (lf 53332689952801)) (node (node (lf 117110136348821) (lf 3195187) (lf 117110136348821) (lf 117110136348821)) (node (lf 16174686377) (lf 128653061865496) (lf 16174686377) (lf 16174686377)) (lf 100949364644900102929465414) (lf 1612349146315407398)) (node (node (lf 6241394717) (lf 3375445) (lf 6241394717) (lf 6241394717)) (node (lf 33539064487979) (lf 131955623329876) (lf 33539064487979) (lf 33539064487979)) (lf 52232641470535) (lf 139104127590573)) (node (node (lf 55528894275619) (lf 3375481) (lf 55528894275619) (lf 55528894275619)) (lf 1153025970829394080) (lf 68725718605909) (lf 141303956185305)))) (node (node (node (node (lf 1597575) (lf 17249050861) (lf 1597575) (lf 1597575)) (node (lf 8412526040113757855876) (lf 139269) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 55530505150531) (lf 139103053766869)) (node (node (lf 1433759) (lf 3162391) (lf 1433759) (lf 1433759)) (node (lf 7315365933) (lf 16643981319) (lf 7315365933) (lf 7315365933)) (lf 58829979639883) (lf 123709622460577)) (node (node (lf 118208171532435) (lf 3162431) (lf 118208171532435) (lf 118208171532435)) (node (lf 11363464594523139899412) (lf 116560312827956) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 101553310987325458780586000) (lf 59930565173323)) (node (node (lf 4228112411) (lf 3162463) (lf 4228112411) (lf 4228112411)) (node (lf 12685107381) (lf 138553498501216) (lf 12685107381) (lf 12685107381)) (lf 136904298930391) (lf 909359))) (node (node (node (lf 188423) (lf 141304224751841) (lf 188423) (lf 188423)) (node (lf 819750800968704134) (lf 14227767301) (lf 819750800968704134) (lf 819750800968704134)) (lf 125907840344261) (lf 53332690034775)) (node (node (lf 3422724115) (lf 3244321) (lf 3422724115) (lf 3422724115)) (node (lf 4228243499) (lf 14227767313) (lf 4228243499) (lf 4228243499)) (lf 5167996997) (lf 1876069)) (node (node (lf 14563877015) (lf 3342661) (lf 14563877015) (lf 14563877015)) (node (lf 12819292311) (lf 128655075131446) (lf 12819292311) (lf 12819292311)) (lf 5704933395) (lf 59930565189677)) (node (node (lf 1318945) (lf 3359079) (lf 1318945) (lf 1318945)) (lf 34638576148527) (lf 9150562459341049888920) (lf 132507192107185))) (node (node (node (lf 237585) (lf 3260675) (lf 237585) (lf 237585)) (node (lf 1400875) (lf 16912449541) (lf 1400875) (lf 1400875)) (lf 5839118407) (lf 123710025195727)) (node (node (lf 29139004497941) (lf 3457321) (lf 29139004497941) (lf 29139004497941)) (node (lf 62125695688749) (lf 16912449553) (lf 62125695688749) (lf 62125695688749)) (lf 15906480325) (lf 127558718357668)) (node (node (lf 120407194820755) (lf 3457357) (lf 120407194820755) (lf 120407194820755)) (node (lf 12148088985) (lf 119860189937736) (lf 12148088985) (lf 12148088985)) (lf 1531274456545656852) (lf 132507057873069)) (node (node (lf 2886000675) (lf 3375473) (lf 2886000675) (lf 2886000675)) (lf 17248542909) (lf 12765570287405265141786) (lf 9445818464106941382832))) (node (node (node (lf 918828892453732484) (lf 3260685) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 129205167055019) (lf 13422362631) (lf 129205167055019) (lf 129205167055019)) (lf 1477224663142154248) (lf 12986944728738600452128)) (node (node (lf 7822230220957683957892) (lf 3424565) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3557187619) (lf 98967321215016) (lf 3557187619) (lf 3557187619)) (lf 16040730831) (lf 136904835899593)) (node (node (lf 10805813403) (lf 3490133) (lf 10805813403) (lf 10805813403)) (node (lf 11584834534455804051498) (lf 123159664394326) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 1540282755446358086) (lf 9298240007368015970476)) (node (node (lf 55528894341157) (lf 3473785) (lf 55528894341157) (lf 55528894341157)) (lf 5570601027) (lf 53332555767885) (lf 140754200363224))))) (node (node (node (node (node (lf 286727) (lf 1925307) (lf 286727) (lf 286727)) (node (lf 125905424130211) (lf 3375485) (lf 125905424130211) (lf 125905424130211)) (lf 5570650179) (lf 68725718556749)) (node (node (lf 385031) (lf 3244303) (lf 385031) (lf 385031)) (node (lf 1053944579064422562) (lf 14362402902) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 128107132035269) (lf 141302345490653)) (node (node (lf 30238650343447) (lf 3408183) (lf 30238650343447) (lf 30238650343447)) (node (lf 3959840803) (lf 117659019165736) (lf 3959840803) (lf 3959840803)) (lf 16040714439) (lf 132506789159081)) (node (node (lf 12684894365) (lf 3473751) (lf 12684894365) (lf 12684894365)) (node (lf 855787295844155546) (lf 138552827412566) (lf 855787295844155546) (lf 855787295844155546)) (lf 122610110881943) (lf 925807))) (node (node (node (lf 1089541) (lf 141304224653533) (lf 1089541) (lf 1089541)) (node (lf 3154452519) (lf 10201636888) (lf 3154452519) (lf 3154452519)) (lf 55531042086981) (lf 139103322218701)) (node (node (lf 139273) (lf 3408153) (lf 139273) (lf 139273)) (node (lf 15906250925) (lf 10201735192) (lf 15906250925) (lf 15906250925)) (lf 12175328519692063694914) (lf 9445746397715736690848)) (node (node (lf 1253401) (lf 3350935) (lf 1253401) (lf 1253401)) (node (lf 103366241058964) (lf 128654940913716) (lf 103366241058964) (lf 103366241058964)) (lf 123709085556937) (lf 13355938164705535475786)) (node (node (lf 10805829787) (lf 3375457) (lf 10805829787) (lf 10805829787)) (node (lf 103916399665309) (lf 131957099724906) (lf 103916399665309) (lf 103916399665309)) (lf 123709622493385) (lf 131957436039342))) (node (node (node (lf 1368199) (lf 141303956250849) (lf 1368199) (lf 1368199)) (node (lf 26940786647049) (lf 14630821978) (lf 26940786647049) (lf 26940786647049)) (lf 8412670170696942895236) (lf 6510338127)) (node (node (lf 3422773267) (lf 3522851) (lf 3422773267) (lf 3422773267)) (node (lf 11879702695) (lf 14630920282) (lf 11879702695) (lf 11879702695)) (lf 7315529805) (lf 1603340847750594628)) (node (node (lf 32437673631771) (lf 3375433) (lf 32437673631771) (lf 32437673631771)) (node (lf 12282405017) (lf 116560715481146) (lf 12282405017) (lf 12282405017)) (lf 6107586579) (lf 62129722662957)) (node (node (lf 10805829789) (lf 3539303) (lf 10805829789) (lf 10805829789)) (lf 4228309039) (lf 52233044189259) (lf 132507057856721))) (node (node (node (lf 630813) (lf 3449251) (lf 630813) (lf 630813)) (node (lf 10994520702001000833058) (lf 1187975) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 927851487757353094) (lf 122610245099679)) (node (node (lf 83418980732527781374738436) (lf 3244331) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11216124826914660876304) (lf 102264782405656) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 6376005711) (lf 6644359207)) (node (node (lf 1286173) (lf 3244369) (lf 1286173) (lf 1286173)) (node (lf 2039961) (lf 136352864600136) (lf 2039961) (lf 2039961)) (lf 120960776315076) (lf 139104127639725)) (node (node (lf 11208532131) (lf 3359091) (lf 11208532131) (lf 11208532131)) (lf 17248542881) (lf 999920078253801626) (lf 203416228479026)))) (node (node (node (node (lf 548899) (lf 68726792364093) (lf 548899) (lf 548899)) (node (lf 125905692598437) (lf 3473789) (lf 125905692598437) (lf 125905692598437)) (lf 13624713411) (lf 105181121531399715726917660)) (node (node (lf 9961593105864873607174) (lf 3391763) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 4094009387) (lf 15033491552) (lf 4094009387) (lf 4094009387)) (lf 7969930299079227113608) (lf 123710025113761)) (node (node (lf 47832447049751) (lf 3522871) (lf 47832447049751) (lf 47832447049751)) (node (lf 33538661834789) (lf 128654135607336) (lf 33538661834789) (lf 33538661834789)) (lf 53331750412361) (lf 1080992018976014504)) (node (node (lf 14832607389) (lf 3391835) (lf 14832607389) (lf 14832607389)) (node (lf 68723570860085) (lf 131956025983066) (lf 68723570860085) (lf 68723570860085)) (lf 999917878962077846) (lf 7584210991))) (node (node (node (lf 565253) (lf 901214) (lf 565253) (lf 565253)) (node (lf 3691372583) (lf 12080685108) (lf 3691372583) (lf 3691372583)) (lf 97926681115943859833552900) (lf 9298167940976811344076)) (node (node (lf 1187977) (lf 3522841) (lf 1187977) (lf 1187977)) (node (lf 8707709976289488486564) (lf 12080783412) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 129206375243971) (lf 6778806339)) (node (node (lf 18143619751945) (lf 3457347) (lf 18143619751945) (lf 18143619751945)) (node (lf 30239992635415) (lf 102266795671606) (lf 30239992635415) (lf 30239992635415)) (lf 8265082710607389065360) (lf 1941613)) (node (node (lf 10671579287) (lf 3514795) (lf 10671579287) (lf 10671579287)) (node (lf 16980091061) (lf 138554572243056) (lf 16980091061) (lf 16980091061)) (lf 119311307448473) (lf 62129722499121))) (node (node (node (lf 79790579942186610048679940) (lf 1157563659344281824) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1333091880732508168) (lf 15301910628) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 43435608825923) (lf 52232909938719)) (node (node (lf 10403094675) (lf 3309861) (lf 10403094675) (lf 10403094675)) (node (lf 12819226795) (lf 15302008932) (lf 12819226795) (lf 12819226795)) (lf 100344827939109294114947140) (lf 1603340847750348836)) (node (node (lf 10404224882845128286226) (lf 3490121) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 2039991) (lf 125356808634426) (lf 2039991) (lf 2039991)) (lf 51132995624981) (lf 68726792429613)) (node (node (lf 15100813465) (lf 3457387) (lf 15100813465) (lf 15100813465)) (lf 12819325103) (lf 52232909905995) (lf 141303419314385))) (node (node (node (lf 1417361) (lf 3383707) (lf 1417361) (lf 1417361)) (node (lf 102816082665643) (lf 11275395112) (lf 102816082665643) (lf 102816082665643)) (lf 44535120453701) (lf 1843297)) (node (node (lf 117110136283283) (lf 3211569) (lf 117110136283283) (lf 117110136283283)) (node (lf 11879686313) (lf 119856968712216) (lf 11879686313) (lf 11879686313)) (lf 6375989319) (lf 1612349146315407398)) (node (node (lf 6241361947) (lf 3227987) (lf 6241361947) (lf 6241361947)) (node (lf 34638710399027) (lf 123159530176596) (lf 34638710399027) (lf 34638710399027)) (lf 120960574849172) (lf 139104396091597)) (node (node (lf 1351717) (lf 3506547) (lf 1351717) (lf 1351717)) (lf 17248526497) (lf 68725987057755) (lf 3080313)))) (node (node (node (node (lf 1597573) (lf 1711436585126035516) (lf 1597573) (lf 1597573)) (node (lf 8412490009117514285188) (lf 57349) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 46734143692867) (lf 139103322218715)) (node (node (lf 1302663) (lf 3195157) (lf 1302663) (lf 1302663)) (node (lf 7315267629) (lf 15704580202) (lf 7315267629) (lf 7315267629)) (lf 8560262142083443753096) (lf 123709890961569)) (node (node (lf 118208171548823) (lf 3522875) (lf 118208171548823) (lf 118208171548823)) (node (lf 1387141674136125476) (lf 100067638165556) (lf 1387141674136125476) (lf 1387141674136125476)) (lf 62127843418185) (lf 61030211084387)) (node (node (lf 4228128799) (lf 3195229) (lf 4228128799) (lf 4228128799)) (node (lf 68723570810909) (lf 128657893703776) (lf 68723570810909) (lf 68723570810909)) (lf 136903762043093) (lf 7449960527))) (node (node (node (lf 1613957) (lf 7382745150) (lf 1613957) (lf 1613957)) (node (lf 100617059377319) (lf 12483338298) (lf 100617059377319) (lf 100617059377319)) (lf 125907840311491) (lf 9298154428528259072156)) (node (node (lf 1204243) (lf 3277083) (lf 1204243) (lf 1204243)) (node (lf 4228259887) (lf 12483436602) (lf 4228259887) (lf 4228259887)) (lf 1053962173398212802) (lf 811043)) (node (node (lf 1261025489527685128) (lf 3227973) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 1396146124410372118) (lf 119858981978166) (lf 1396146124410372118) (lf 1396146124410372118)) (lf 5839167571) (lf 62129722712109)) (node (node (lf 14966579351) (lf 3457381) (lf 14966579351) (lf 14966579351)) (lf 139100905971869) (lf 136904298930329) (lf 1657386792661942320))) (node (node (node (lf 6198790635083801870468) (lf 3219847) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 15637749925) (lf 16107217008) (lf 15637749925) (lf 15637749925)) (lf 5302198343) (lf 6376054815)) (node (node (lf 46730922074131) (lf 3375401) (lf 46730922074131) (lf 46730922074131)) (node (lf 16040583343) (lf 16107315312) (lf 16040583343) (lf 16040583343)) (lf 14832771277) (lf 130307497435301)) (node (node (lf 102815008792731) (lf 3260747) (lf 102815008792731) (lf 102815008792731)) (node (lf 1482921) (lf 138550948364346) (lf 1482921) (lf 1482921)) (lf 1531274456545771540) (lf 132507057873125)) (node (node (lf 2885984291) (lf 3309933) (lf 2885984291) (lf 2885984291)) (lf 105015911309487) (lf 12765570287955625000986) (lf 9445818464107210014896))) (node (node (node (lf 1417373) (lf 3178765) (lf 1417373) (lf 1417373)) (node (lf 129205167038635) (lf 12214919222) (lf 129205167038635) (lf 129205167038635)) (lf 12101424440460528091144) (lf 53332555735073)) (node (node (lf 6641530511650192507012) (lf 3309875) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8855234388183685070992) (lf 131951596797976) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 14027448523) (lf 136905372803301)) (node (node (lf 4093878293) (lf 3391829) (lf 4093878293) (lf 4093878293)) (node (lf 34638576115755) (lf 136353669906516) (lf 34638576115755) (lf 34638576115755)) (lf 52232641470487) (lf 9298240007368016167116)) (node (node (lf 29140078370853) (lf 3408249) (lf 29140078370853) (lf 29140078370853)) (lf 1597507) (lf 51133398294557) (lf 17249018089)))) (node (node (node (node (lf 1335443) (lf 17249050845) (lf 1335443) (lf 1335443)) (node (lf 1368103) (lf 1187845) (lf 1368103) (lf 1368103)) (lf 55531042021443) (lf 121510733455517)) (node (node (lf 1695903) (lf 3211543) (lf 1695903) (lf 1695903)) (node (lf 11879686315) (lf 16644104312) (lf 11879686315) (lf 11879686315)) (lf 58829979607107) (lf 9445746397716005191888)) (node (node (lf 118209782145171) (lf 3211583) (lf 118209782145171) (lf 118209782145171)) (node (lf 1387141674136010772) (lf 117659824472116) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 101553901283135817486237712) (lf 59930565173291)) (node (node (lf 6375596059) (lf 3211615) (lf 6375596059) (lf 6375596059)) (node (lf 12685107373) (lf 128658162139236) (lf 12685107373) (lf 12685107373)) (lf 123709622509721) (lf 132507192090831))) (node (node (node (lf 319495) (lf 17249050873) (lf 319495) (lf 319495)) (node (lf 819750800901554310) (lf 14228168788) (lf 819750800901554310) (lf 819750800901554310)) (lf 125908377215173) (lf 6510338139)) (node (node (lf 5570207763) (lf 3277089) (lf 5570207763) (lf 5570207763)) (node (lf 7449468971) (lf 14228267092) (lf 7449468971) (lf 7449468971)) (lf 6241755211) (lf 59930162520133)) (node (node (lf 10805780629) (lf 3162439) (lf 10805780629) (lf 10805780629)) (node (lf 12282290327) (lf 131953610063926) (lf 12282290327) (lf 12282290327)) (lf 6107619411) (lf 68726792478797)) (node (node (lf 53328528793625) (lf 3408231) (lf 53328528793625) (lf 53328528793625)) (lf 34638576148511) (lf 9150593986187843141784) (lf 141303419363561))) (node (node (node (lf 368657) (lf 3318163) (lf 368657) (lf 368657)) (node (lf 32438613270563) (lf 16912523388) (lf 32438613270563) (lf 32438613270563)) (lf 98530627489893313900199942) (lf 123710025195679)) (node (node (lf 46731190542357) (lf 3506473) (lf 46731190542357) (lf 46731190542357)) (node (lf 62125695688745) (lf 16912621692) (lf 62125695688745) (lf 62125695688745)) (lf 15906611405) (lf 129757741613220)) (node (node (lf 837756402579759250) (lf 3359055) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 16711590057) (lf 123158724870216) (lf 16711590057) (lf 16711590057)) (lf 121510599237829) (lf 139104127639781)) (node (node (lf 3422871587) (lf 3408241) (lf 3422871587) (lf 3422871587)) (lf 1564849) (lf 14967087323) (lf 9445818463007429755056))) (node (node (node (lf 253969) (lf 3293453) (lf 253969) (lf 253969)) (node (lf 837765199746654370) (lf 13422878792) (lf 837765199746654370) (lf 837765199746654370)) (lf 1477224663142137864) (lf 1585320401457250336)) (node (node (lf 7822230220957885309060) (lf 3473717) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3557187603) (lf 100066832859176) (lf 3557187603) (lf 3557187603)) (lf 13893198023) (lf 136904835899561)) (node (node (lf 10537361557) (lf 3539285) (lf 10537361557) (lf 10537361557)) (node (lf 11584834534455804051482) (lf 125358687682646) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 1540282755446358038) (lf 9298226494919463764140)) (node (node (lf 88253503491431971867082756) (lf 3506553) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 6644342851) (lf 68725987057749) (lf 2072811))))))
set_option maxRecDepth 524288 in
private def p2459785 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x35061b38a24930b27ec4c24d19980a0932687cbe50af9342e50a89809a0f30844d84cd5811e0f2c44489db1245331628686a4993f1bec36d40018002042c5188cd314b204043f789f710ca23ec1a18c9f145932863598c9988b21baa000c10119a629640008c991462322447d8c9f988a28d41e6834b068228a410f8c9e9933334c52c8c8d805a00ac17c8c8091bb084437d80638eae1b6a000ccd314b228b40318a31020200ac0148001142e1fbc4ff886b115a04e40ca81151142216c44388dc933b139c68348dd991a0eec1a0821f1989018e5168ca1005200ac6698a59148204040838d0b027206f40318a1d0fde27dc4fe886510d225dc46e894d19aa20c441984f31aa229240e288b910a6267432c8c2f19313356016802907760cc41e08a35073a0fd416d835719a932866508a40998700bc0148d40994700bc0158cc2994328b4014802b19a629643f789ff10d622b409c89fd10d22534083810100c628740178a17194229240e2884d1172295442988831a1e20c441783c7011e328c27784e70b363462687ca1d142e343a650c0290056334c52c87ef13fe21ac456813913fa21a44a689f710ca25dc0808d5110660cc41ab8ca09aa300bc01580290c7619d4339855d147a162c2c88595089a34626a7c9a510c7023c431888c9a9b0e3c1bf4d4b937a28544a34d499a6a29326a3c34f146133a63f2855899a700b4015835b069e28b451882f919d20cc418d88fb10ca23646694cf78cee11fa674c34f146233a467b4d458c7616426a1c2f90635350628d847e992f040464b4d3f881a119a470c76b00f921b643688e09a7b18ec66c48db93f6236a69dc79b105d34e669588149a6f241443788d7049934d6017802d189934ce21f86d89a631dbc3b8818500f934be3b787de9a5b1dac3ef4cf98ede33e2695cbb511f930e661c89c49a532ed44bc4d278f0e349635586ea9a471164690c6ab0de1347e35587870dd9347667d88d89a371e744184d1988ee28e268bc63f19b13456016802b005204e418f8d139a06229a169c2d30145344643389aa9a1f1e343c7808e9a1b19443cb88389a1722b443589ff0fdd3426323867f1a0f13a44174d0592320e6a669c02d00520d946694d03941623ea680c63b105d33fe32d858a99d30d946744cfd929233ee50589b299f31dc403e4cf7805a00a41ad8365145a28a417c824d06662f3446b4cf58fde04e4679c9ff19e326bc4564cef8e061ff2676c7910de933ae43389f89163280c4584ce9845228a2673c86719cb27e43f64ce3811e05444428ce1940a22ca66fc74318393376321883299b7190c66cc787105d335e3c6882e99ab09245144cd3849a28a2668c64d1065333e017802b199533364fe8bf50dd9332e29b8558999321a446e4cc78fce23e450a89e6998b0d1465047758eea01f2661c5ff0ab933063cd8cbf8c8e20ba65ec2f507e932ee3f88815197327dc65bca0b141132d64328a09102932ce2ce8cb190961ff2657c8fb10ca23641264c2f805e00ac6174cad8b421ff2655cbcd11f132a63c389b30dda329e43289be994b18fc4194ca38c76162a650ca29193f00b40148c9d9882093264dc6670b21323650e8a17106620c42798c8c993328f42c98c978b16325631d883299272f1c4824c9198560c5a647c885191b1e74047490390da240a645c97719132194643c9f70fdd32161d8807c990700b40158c818fe227dc50588fb063531fe2ac8c7d90d625f263dc44d0b1931e62ac8c77936e27944bd4c75863631ce4be8c71935e2402637c94918db282c4bb4c6b8d5631a618d86cb18cf2fb447f4c658f3620c2631c6b318c31e443754c5f8f0e20c262cc6ab18b131763f986eb18b730844fa4c59805e00b462bc6cb18ab30043f84c5393f227ec4f04c518bde2052627c4570dd5313635586ca989725344f289fc989327cc4694c4786fa24464378910988b0bec621c02d00560c6a620c8dd187721a461d4c3f8df230f621f8496987727f43f84c3988f6253e435894e986f16b43fe4c3588ba15f427986ea928727cc4a14c338d661f9a325c53f0c9630c622e857c985f14e42ac4c2d8b2a1632615c7f117ff2ffc47d4c29908e1ff2474c9db11d1309e17d838f062d309617c822906361bc4611c8f9184328544de4c1f884a1b2a60ec6ab0d91306e3a4874b00d530662208563064e0eb41d5807c982f14e43f34c158b2e162a609c6dd0db613743b6807c98231b7436d84dd0885303e35687310e5130364bb89b30ab21b2c06981ef064d302e35687390e4d302650a89c8980f1ab43954c05937a300e50a88d6980326cc5ffca0b13ed2ff6087810d17792fee57880e116452fe619986ed17ef242c5fac9e513852fce0f786de97e3034c18d4bef8d8e2fb643489b697d7042c19a4be984520cca5f2cbe513012f9e43288fb06312f9643789748ecf21bc3b34bd3802207f45e94be38b4616325f0c88517bf01ac5eec85710f12f6e3c186ec97b3214c06d8bd790a200425eac01117a701ac4288a0310ed2f463f88333179f27d45e6ca1512092f2e047851d17872f0c4414bc993022f1e4378bc593ea1faa5e1ca0312c51d9e4de86ea8ecb1d9c3b2807c97830f044184bbf8fda2e6a5dec22d045e2eee008808f10aa28144424bb9910a023a5dbc811176b219c5064bb38fce1fb44f38a1513e9) (ReplayFast.packedGroup 6 0xc841d78adf0e721b1c6f28818902f14fc6d2456186ba2aac0a081fb155e07bc2b08aa701e60c9a2b0c35d155607ec55781ef064e372456d856106ba2aac3f889ff10d622b44fa886f130224140a081fb155e034c40b810b1bc1375e21186c6981b1064228847a90a7200c56f4817826a01341228abb0b4e2b2c1a18ab3066e1f94321857e8b771ce440c43a9900219b20a0cad312ee27a4504835d155607e40f981fb155e37242b089b3157e37641d486ad0a6e07bc5318a1f014a01b451185bb15be05045538dd7102e0c9c60680f9083e02dc008885110a621dc03585f71bbd375e6ec8dd70aae107c6e5481795a607bc4bb89b314120d7455581f903e607ec5578dc90ac227a41d485bb075e2b7a2ddcacb157e376429b86ad14c6287c052806d14461ce43638dad083e2aec2da8aa71b96155c304806b10ee214c4288011016e03e419383891b990ea63568abf0a6e15cc0f7866f0b760ea42aa85570d8a034c19381410712205c56f43a98d5a14dc2ff8adf028305041a3832707522aca2b0c35d155607ec5578359158637241ae8aab03e607e40fd8a09136607bc56986ad0ac22afc6ee8adf0e7236b455d859b1bd72b2c6f3c5ff102137760f789b314120d7455581fb03f207cc6e48ac30ac22afc5538aaf12ee2b4c356806d14463774069832101f202dc6f38acb0b362aec6d684250e5e1cc46eb8ad70bd237a6420882a9bcf37645318a1f014a379c20f801110a2214c43b806b0c02155c29c8dde9bcf375c2f58ddf90022b1a6eec35d155607bc0fd8aaf1b9f0ebc1934561954e2b0c5558adb155e164c56585951576013456986ad1b9e0c9c2b185611bbe2b7c6ee88670d8e2b5c39788431055377621184191bb9377e356873910221b1c26484191bbd37962f484130add373e1c483af1b9d378e11486f09bbb298c50f80a50ade034c3f989ff10d622b409c8ddd03822f526eecddd026937861a18ab29bbf298c50f80a50fe620444ff85e90c0a21ac2b7806b115a034c43b813510a621440088ddd8686040c5594ddb8a7614f45ea4dd98d5a1cec21386c69baf1ab4363855d0aaa1cec29d8dca9bab04dc6e9c905142a22926e8c4590b01373e56f8dcd8e72204a6e5ca63143e029406b80df17a937261ae8dbd955607ec5f0c35b155d0ea61d48ab711a70c043f348678d5a217e39886c690b71cc456b4855940a215242bcbe1011d1d9e085858088e3042c19b435d95a61ab42388ad70e621e0c12089b303de298c50f80a50d8e1d9c56d87eb13ea27e44ff886f10ce21ac4de89e1115a1bb437587b10f6607541fc84c308de1394149885b155e07fc1ae83451192232c4678aa71566214c42b885f1b862144439893b0022014c21480d702691d9e20988d31576109455f85970b522b0c56584590a361ec43b389dc91a702d405980af012a024c53385a10e12096c24883531b79216e120897711f6298c50f80a50fd627d44fc886f10ce26f44f086ed0dd61ec43d983f9098611bc42d885710aa21e449a801100d610a417f80d90a7a0c640bd855690b70ad405288ef05c51fe617c833488e307bc56986ad08e21fe456d87eb13ea21bc4de8357155e07d40fe8791048227a44e58a63143e02cc05780a50dda1bac10f825b0e0e2aec2298457105e20c416081a5011e2214443885710b62154472895511a6004411882ff07821f9c13385471b8f1cac39484c1094111c605a80b3012a024c238872f1b75370606e831899970384665447193662b4c35684710d8d2f1e5e389bc9b7f1e4456946ef8f221bb2238cad30d5a07bc2098dbf1576109455f86ef15b61fc44ff886b115a27d443789bd120a10643c886eb0dda11642388457158616645538dc11b8b0d2c5594dc19b8637041ab8aae9b87298c50f80a50206041c5de4dc185f2298c50f80a5066a04dc09a819701aa2ef2377c0b5016602bc2cb85b10e0a2b0c55387dd04b611643c0821f06a60d7c3778ab3155e270c17c810b10d2242c19b4dbf816a02cc05780950126299c38387dd04b612443c0821f089a1bbc4de886f13ea1fc456d83530b4236f611f802308d536ee3d487da9b7321dc0354db78c761a926dac63b10712ede5db89f89b671fac56d4db18a6e36be07085569b5b10943634dab98f21b1a5ebc85317ad36a61dd838907e9369e4fa886f1302369622c857c9b471ce44084da18fd603846cecd9d13fd367e5088d9d98fa155a6cdc0e1063136662128d978d8e36565db89b49b271ccc6c8c8111b1f32245044d8d884a1b1c63b85549b17098413285d70baa05240a6849f09362f525f1c11917c5362663386c892a7280c4a94d87881e13442244d2d8a5634b2642c3b31909361626c84d50db1360e0e686290d45360626f807d0c521dfa6bfc1590bcd35f626d84429af735ec5af859d16b535ee2d085b316f935e626d84489aef02c405a8ac3159616743534d75809a04e26b9c8010c7e2e42241c58b090616426b8c1a9036a0fd26b7c50309ee1f726b6c819140e272643789c913ce1c9c2e787e69ad716d43534d519aa223ea6b4c5990b19359e330869e9acb1f7c16587d49ac7322c2ac4d6193ca253261dcc3b1299357e33084630b1d357621f85709ab70f0466e4d5994a21ce45264d578fde333c6aacc6d13ed30e661c86ea9aa70eec62f4d5194162362669ccd314b1)) (q (ReplayFast.packedGroup 6 0x17a47508adb1cf22abc3f689f7141628247218ab7109a3a6c56b4e798bd21a0c56d80b501621a9c56f85890b16024c0378095109a2b5c3d38e79004610443f58d9313ee2b4c5058807141209fc408872f0e5939e6533809508ce10fc2b683431cf13a8605a80b11d3f212c3534e9d8f0220c274dce771d2d3a5634180b5104e02c403680711aee18d43538e951d33212c56d4e9580da01c46bb86350d0602d441380b10d4e213474a4e97900e2b4a74acac31aee2b1c56f853f0c9a17a456b8d930fd62b4c4fb8a0b1412263c40a85d71066201c1b98ab6987b1bf461e4d77903e35da749c4131aa935de6bb8827158e1a0c73f8e9315ad30f605a80af187939fe05a80b31cfd3a4e05a80b10d4e345c5654e9193ca278a747c4590a3611d26aac7eb1aaa15526bbc0951aee024c3d34d778f02209c5638683016a02c46bb886515953a2e37c8d329aef21043534c718dee1f7a432c63f105d209e563868300da01c4413866f0d2a21945618d770b26167c55f8e8b0c6d25f64be8c7106313a363ff87a89d172b6c55385390bd2200c4128da11c762aba71bc4591a49343e3988dee97c338cc19a486590ca2b6c41385a90b662aec2db8aa7157e2b1c29f85e90c9a2f840708d0e90cb2b1c32688649bbf1be43ef4da786621bca4bbc33517fa0cca443c887011d22ce0858dd090cb209c563853f0d2a298c0528a1f0bd21fbc4fb89f5141628544bb8a09131e27a44c085d50bae20bc419857d0afe0b1427881a1080203040478885140a22cc43c89551b4e2afc3118adf10ca204440a8ad702da306a6d3ce030aaa05ac25e814f09460de439187e6904f2b1c0368071159618c431a88270b3216bc2d88ac315762b6c29f863d1053369c3f84827959617a44148adb0b5a165c55d8ac30a7e18f471b883b016a02cc22c857d130e27944e18e4f104e1f6c37b8759159e2b4c3558dde9c6f18f429f8e369d131164672c57d130e27944e186ea90532b2c2f48ce50b2a2aec31f8ce710513a1e37d8aaa905302d405980b10bd226ac434882f10662b5c3c083bb108620a2672cacb0fd22a9c56185bf08da33944fd89ab19ba18fc41782c50a7e298c052867b0cf206fc4ce808f110a220c5028a0312aa258c3f989f713ea282c50a898f130217542be84bb0802147c6f984a29d0b023c44489db117e070a741c34f15b53a063c087da905320a43ed4e7f8ed21f6a73ec3c1106539ee4d58680935b26bc4d64e798122299c07980ef024539de3998810903732e440d4e6b8bd232ea734c53f1c35399639786da9c870e3c40a4e258e5e3642601c6f90d562b3a4f3c7e7049a300c4f346839c4a39a47358e6515be1a0c31d85e91c8639bc56d4865816a02cc3f689f710ca282441788110f021cbc3ed4e758fda1d0c5db4e6f816602c441983bb07ea0e2465d4e439566165c3fe8e6f1c862b3a737ce6f17c139ce6108a069ce30244533813b019a048a737c2f9016602c441983bb07ea0d941c48aab102a07ec5098903062d39a604a80911cd139b650a89dc9cd70d3c56d87eb1a7a2b5c7328adf0c7617a405a80b3012a02444fb8865141220bc40887810e5e1f6c734c6870bbe19a2733ccb71351399634180950122187431186689cc726cc60e4e618f06397e35986ea9cbb392c4344c7b820231ea72dc1450bad394e0698e529cb3113472bc1350202163272ac0ef064d35a608c8d689ca7104c2b64e5183f63072341c07100da1a0c2ef8630904f02d405987dd104e1f62727c781105d393639786c69c9734443f54e4983de38e6070831a936f08a437648698a3619e2341ce25157e18ec2f486830d0e196c56385391c722b6c3fe835b155e390c434886f86ca2aaa434cacf0d5607ec66c8ad70e062aec2128c1f136226dc437886913ce25ec3f3855b05f203845598355154d391e17c8e4584521f9c3768ca7994e27a2721c6f71c83336456b490993f6242271fc9fb138138f60fd831718ce307a71cce250cb62b1c55f85391c7238f45578e3f15660be43f689f510de279c3f386b30ffe2b4a71fc5e9069a36845534d9d9b3a1fc271ec6871c7220944018e3b816602c4049809106860f641fa4e399c4a01c403686390cb618da71bcad71c6b116428d857d130221bc4d386789c6726244d7890c9c63234c19989e91416241a717c86f13ce1f9a716c983141627a2715c229155538a629b8459084a15f45f285549c4f123c22c8aba9c4b025404885df0cd920a641483f49a2334444fc486b86362404435897d1c05343e22c8d0f1c05388e0fd831e9c43104c70fc1fb1899387668589f49917322c7014e1b821615fa70ccbc90afd385e4ba810b10de26042bf4e0b9c160c6270ac4250aa9384e3c087d89c230e2418b4e0f8bd21a92706c5370aa932ae65583349c17342c47c4e09869e2aca703cc55183d38163218df09c0714dc2ab4e018f061ec26ffc1bf0cfd37f63568dfb8fe630043644df98a6e2eca6fbc63f1be137d656b8df38f0a20ba6f8c791105d37be35686c89b7702d40598095012636ea6f6cc2b063d37964d886c89bbf11646304ddd8f0a3726321882e9b7b34a440c4c8986022fa25dac5611b9905060a08adb06ca36f22b0cbb513690d7628d87b0828332240a0432187760f041fa83a3156d050656986ad136628241ae8aab03f62abc0a085610712) (ReplayFast.packedGroup 6 0x3c1e17c810b066e38cc2c14d459e0e1ec24d9c603102126063c38b74911b0d2c5998241157a28f4540846d06ca0d8c1ab8b7715d62c7417c888d02161fc44fa89ff142a26bc48288ad066a0f1c1e48981136620ba4c0c6430caa023c444888313b6280c45f887100a604d409b80dd038922365b589b304820d2c599836516ee0d8c1ab8b1d111a3c845ba82f50e0e2bac17c846d0fe227f44f289c31e5a27fc4d788ad13ea285448289f7141627a45048abd147a2a0479483f5037a201c4188d4516e60cc43598c3313023cbe20186ea9e532afc51f8f289e4f07341fa4f238d562dc2790c9b306962ccc1b28b7706ae2c7417c87ed13ee282c50489e91012201c401882f16da2dcc5bc8e770b8a30ca5e1cd27089a3c7441749b386962ccc1b28b7706ae2c7444682f90f0211b455e8a3d0f221e1c5b98b7505ea1c1c78587d716de1cbc3ab875916e21fac5bc86ab13ee282c4d98a0913d23cfc3f34981826e04cc02980d510e6215642a80109277268c49d488d86962ccc1ab8b1d05f20d945bb836315d611b41208abd15021fb44fb89fd13ea282c4f28a151412278c4828981111a042c19b833505820f247a0882f1e5e19544268845011e2dd45bc88831e76280c3a5874911da2f0c17187b6911b0d945bb836315d60d2c5998357163a1fb44fb8a0b1e7a2dac79389ff135e22b44fa8a15120a27f44f289c313d20be42368241157a28f4540888d16ea21345b7882f1062192432383c7011e35144418331140621c4029813501aa2ef435a86eb08061f9a446cb6b16ee1fb44fa8a15120a27f44f289c313ee282c4f482f908da2af45408f21108a2dbc6a2822f100e2dcc6f98c330d66192432386eb011e100c446845f124e25126a2c3370de604042268d45105d3c865bb87ed13fa27944e18f2d13c627dc50588fb14120be455e8a3d15022de47918831056e3cec3a58f2105c628144774f3b96f21eac3d88f3b10213d263798f47820211342c74f218e963c827a2c5ef1ced3c9e3c38f269e870b8c5eec06b17ba23ba7a0c82d0dd2160a79ecf3d1e4d3cfe40988110d8e0e5c1ca860307fa01ac214887b126f27cc49b4f3d86ca2ddc1a58b330fda27f44f289e308da1e1c40187ab16ee2de43a187b11cea3cee2628bc29e730adc15a83329e6f034c18c4f35940a24d2799c5ef10213cc65058a0910253cbe6e48b6e9e471fb44fe89e513861e1c79689e313ee282c47d82f910620f241e38f229e5b08b435b86ec9e571cbc3704bc3957a2a04427866f105e20c44ce851d034a0f1c5e14f2987120e8c1d0839f16f201f429488130e5e1f7a793cb75109a2dbc404880716da37dc5b94bc39786023a792c803109d3c8e3c387b30f6e1d2c4ce808f110a2814790c8791196306c10080dd06353c7e2cd8f1d8c76162278dc80316f13c4678886ea9e330e244094e6d8f6226f673689bc9e2f33645ba4f158d662dca789c53f16d93c463f085809e1f1e44786c80716e53c2e426852d0fb93c263d98f0790263c1665b89de91c310f436c47798eda23823bbc77700f61de2781c2e3011e3b6c476493f940624fa780c7ff16e53bfe18083c106fd1dee03c80770ef53bf60da81b918293bee22c8ef98fde38742c14eb5941a26ac3028eb510293bde1e4865710653bd6316862b00f93bce313862900f93bc628d87830e661ec2777c7ed18b61bc2608cc111ddb00dc36e4d8d8d563632775c9e90fcd2fe611486b317f1081e10386da9873013461c4cfd99fa11ea774c2291d8a1baa169c04705a53b9e01980370ad9385629c8e149dcb16846774ee383f63b862128ec89dbf1bdc3704edd9a260c6276cc2fb05f22cba60bc5970ad52fbe2128bef182d38b60fd8ed91ca1234e4698e2d1c35347668e824c994f11643f38ca70dd53b6e501888297df2fbc4f64ed998ce0c5a76bc40f09693b565c885ad16b93b4e3758d070d8d3b463f38e2d0af93b3e01980370add3b3604781111112276c4514e639416398a765c2fb062d3b262aa8ec798ee1b2a762cbf706653b0e212847518de1552760c7031b753afe39788109c4f02d4057844d1c4d30f62d68c3c9d5f2044694855492f327ec4bc457b8af611f24dac9fb136922a64fd88a89d073a0c7574eb98f222f02741ceb91d053a6e3a18e9a9d7b1acc4e04ebb941a252e4fd894a9d73207c3f78adf0bd227dc5058a091d5e18c41a18aaf1c863ac275bc8050f513abe55986311d5e0f047584eb582e619ea759c6b30f2226da757ceaf0c613ac64048ab69d5f20c43c889c0921f24a44874da99b5220c2756c6ab0e8636b2755c04d155527064028ad2904f0eec418481f900218c634180b5016201b40388827138218c431b881f0d4d3aa65fa89869b7702d40578a67012a125424b843108d535de2c4844d18b927066bb89c10c462b2c563863f0ffe20845698dbb1be93a961908e089d4702d405987810fb61d646df4321816602c41904d77903e27066bb8acf104e2b1c34180b5016201b403885e915be18d4353884d15ae1d0c4088a0d13f627047528adb1d462b0c2c48ea7889a349a752cd77159e209c03680710c6a1a0c05a80b10d4e213456b8adf0bd239d2751c84715ae3a863268cd89d37204450689fb1382349a74ac7870dd539e64268ad69aef209c6bb806d00e218d431b8adf1d2a1a0c05a80b10d4e))) (q (q (ReplayFast.packedGroup 6 0x256243ec9db10f921864ed886090bb276c42e495793b6255a49cc9db127123d64f988f490b327cc42c48cd93e62332450c9f3114122664f9889890eb27cc43a430b940a0c2a4b8ca0513a525be502899692ab28144aa48e5940a2392465ca051195225e50288969257280c495491d94062472471ca0311c52276501889c925f27ec49748c393f6230a4b6ca0b1dd5231650588c49123282c44840cb9416032a4b0ca0b131d244e505891289eb285427a488b942a222a494ca151319223e494888e911324a444449179252245a457c929115d23064d788c0910326bc440495f935e264a4aec9af1311133e4f284ce8817279420541e593ca07923f3c9f10fcd24c64f787e6925f27ac3f3492d93da1f9a2a4c9710a9124ae4b6854891ef25cc2a448f592de152227ac95f09e9231e4b084f4899f2574267440b925e102a462c92b0815230e496840a918324c4205430b91ea0c2a449c8f70615079646281e49123230c0f2488f918e0792445c8c103c9032e44780ca9113224c06548819122032a047c88b011d21f6444808e80d72204035487b90f601aa430c87d00d50046430801090bb2174008485990b200425f7c6ad17dd306601b8c189da71aac7694bfd807a2ff25dec03f1779214601688509daf1aac7774e3b875e38ea760c5ad1d81361e3c18ca099db1acc6764d83908a360a089c03d02250b9605582e485cf02ac17341c38152070a0e2c0a90389039e01580e681d300ac07442e381560b8a101c02d040507fe01681fe840300b41004115807a0452088c03d022108c601f823088bf010422f442b805e10aa214c02f085110b6017842c8a3b02b428e405180520142027c029009d148605685208a3f02b428f4523815a148a029c02900a5039601580e49a7f012469f4d7d806e35f26bcc0371af111ae024846a88d3012423444678092119a223c037088d016e021805a8a6b02d429a452f816a14ba299c0b50a6514c605a853081ef00cc07b40fb806603ea07cc03301f103f601980fc85ef02cc17b40578086015a02cc04300b1074605881d0824701140914125808a049211ec0470479110e01b844281ff00cc07f421d806a087211fc047047d08ee023823a889300dc2244445806e1112225c0370895086e01a821a842f00d410b4219806a086210ac035042930ce2688ed6983700dc6c348518d561ad435b80110402214450188c89413193441c49f98d4a1a7c0e785bc93d3282c4f48c32939f1984353412b82560eec78788309397142427d87dc93871f5c27e87de91fb27944e7487790ee1fba47dc59b0b1122364fd88fc910b282c4e548799eaa1e5c0478885140a21e47a887410e7e01aa43bcf3113ed095e29f8b6a82573c6c78788fb16ea0bd41b28b77111a2d641b18aeb06ae2c741a58b330fde27dc5058a0910ee2afc51f882f0c7604ac5b7825707120e841f5839f102a01f42f488ad8a561a9212bc34b166622345ac836516ee0d8c5758357163a23ec5ba82f51e1e04ac5b787ef10620f2441789ff135e22b44fe89e5138627dc50589e913960be443b8a83157e28fc1fa81bd039a07244fc82570ef2278c5b8880916e6302c5b685cf186527e617c8a83157a28f45408abf13f22dcc3598c330dda1bac201833108ae2ef45eec0d5026527e63d0879f0145095e3ed87d70a56149412b807d014609bc15749e38eb61d7403e48fb86ca2ddc4468b5906c62bac1ab8b1d06962ccc1208abd147a2a043c38f1b0fde27f44f289e313ee282c47d8a0905f22f724a6c179102924d676d808e920b1e1c3db488388b23c4243bc34b16660d945bb888d16b2306c5ba82f5108621345bc8b6f06c60d5c5758b1d025721dc3f589f7141628247aa82f913f227ec7a689f5142a24144d589fd13ca253447d8241157a28f4540812b106220bc1e38647011e2214502887911963d5c49a8815072a01ac26384cb0d0211fc096812f066e0c6c0ea820082570be43f589f913f63d344fa8a15120a26ac4fe89e5129a27dc50588fb14122dd409588830c8e13a4278867908fa203c097831891070be47a787810e5e3d545ba8abd147a2a040478885140a21e47ab893516e2205437d83950fb201ac28684cb0cf211d441686e9066521de3f58f4d13ee282c5048abd147a2a047a888771406220c7ac8831105e0f1c323808e9eb328f455e87eb13ee282c5048f5110ee280c44182f91e9a27d450a890515023d3c3cd808e926b180c407806b05360c5a095c7eb13ee282c5048f5513ea285448282f91e9e1e044fc89fb1e9a26ac4fe89e5129a23ec1208abd147a2a04684808f110a220c5028a0310f224d44388f510e5e3d5c5b886fb0fb2143433f8681105a180c407842f066a0c64095804e885f11f423f83f9085d3d5e3a6874f00d53d563028f53872e20527a8c81310220e5c1ca860300d53d3e16282c306653d361e48f258c9220ca60dc36516ee22345ac836315d60d2c5998357163a1fbc4fe89e513c627dc50588fb14120be41208abd147a2a04792884516f21e1c5eec831078e0f245ee874b1e96306c43b88791406281444188ef011e0b8c28887b69e9703741cb83189e4b1eac7924f2182f20c625eec8130f623c841cb83950a2e2f7243fc06b134621fa7a0c64d1e7f14fc2be4f3d8e5e1b7a79dc73310253ca62f78b6c9e431ecc409839505c5) (ReplayFast.packedGroup 6 0x2dec58f8b7d0a7217ac3f789f713fe31b44b089ad0aae175c41980e102963e3a7e8cf611f7a3f6c17d8ff90a7e3fd47e88b9a9ff32db45c885371fa13fd629f8833078a0f0c6f887ff1fea2a545688ba90fd617ac4ff8da1135a05a27fbccd917053fd66f88b729f7b1ffc7b08df11cfa0d3c59e4f8781c217ac2ab44699f0e3d847de84691fe70d3c73e8b429f6333645d744699ec211a47d84ff18f0a3fbe3598e8888d33d842348fed8ffe3fae6f88b969f6f0f045f444699ec23edc2348fb29fcf0f0419a4fa18ffe37c4587446988d21acc7d044698a7e33647f186f70ed21b6421f8439082611a47f384590afa261c6b08475105e3fa628687810fa93f9e7f085ad187a10fc37e849306ce015a7f0c7ff16c53e8629f82fb0fd23b444b68e2f1262260c4d488f912be15fc419882f19a63e840f787911fc23f963c38fe38ffe2e9a7f0c7691fbf1bdc36d4fbd9ec23ef45c98b2d17622e1c7eec53f05f63f463f789f71fa225b27decfbd1fb72c8c7eccb210ffe37dc5934fd783ee36e27decf611f7a3eda7e9c79117013ef67b08fd31f793f563f68b909fa73eec7e8c82f0fc21fbc4fa8d0b0dc615f27e7c53f17653ef617d8fbd12da14fc7d94fcd8ffe1e445c64fbd93ee1fb47ddcfbd105d3e1e7b08f871f762e927e5c6b3173d3f2616f87b69f7720bc3ff8faf8f222e7a7c3cf611f0e3ebc5c98b9d165a2ec452e8b87162a14fc3f681fb1f753ebe7b08faf170a2c1c5208ac1150a2c7c3f681fb05f627dc67d8d030ffe0c5c419882f17020e341c583c507861ab43cb8fbf8d922ee439d8bde9f5f3d847df8b23145a29c45568b2b164214fc7d787eb10ca27dc4fa896112da342c18383090afa15fc41984f103420f0c1bc88870bba100442c4fbf9ec20bec3558fbf148a2a245628b09172207ec3f689f70ffe33ec6818b8d0d920c5c7e3c833105e1e5c39d873d071a3f161e28fc38786215a7e0c7eb16253efe17d853f105e38bc4fa87ed1f7b1e447dc4fbb93ee27d44ff8d0312c2342c4d6857d0afe3e844194fb98ffe2ea27c3cf611f0e2e1c7dbc7ff1f6b37c45c04f879f0e2e4c7d9c7ff1be22e327c5cf9d11f13e1e7c38f8b165a3ec63ff8df1164d3ebe35687ff164d3eae0a68bd49f173e2c7d58cdc9f5b1ffc57a4fab83f60bec29f87e90d5638bc4988ed1134e23e44ae895f0afe334c7d0c1a11f3e01041e1882f09e224d47d48fa10bad3ea62f885ed1b720e2c7654fa7899a36e27d2c51b08f93e8e1e087ff16793e861b98eca9f3f02b4054867e958f2b1c00e8019003626227bcca4515122b145848b9103f61fbc7bc89f69f2310142ab855501b611bc2618f909f3b1aac7174f9b85f625b27b4cf69029d3e6639e89f29f2f39f47cac34f162d3e4e1a78b329f2310ac49986b717ad3e3e1e181689f1b22844434f8b9cfa3e261a78afe9f0f39f47c2c34f16713e0e0e18861117d255e0e184a312ae22fa7c0ce7d069e2cd27bfc9831b493df63ff8b8c9ef70d3c59b4f7985f631b4681896d06363b2c35786b101c6036c1c58bd71b723dde2fe8f75884e15527b9c6ab1c893dc63f78f6f93ee3db6355896c90d703844354f6b9172070a0b4c5390bd619e433d899d10fa22fc0e1816902e2175c2ab897913213da66708bb89ecf14fc2bf4f658cf634242fe88569ec33d845c48f638c9a2df27b0c63f0c862dea6b9cd7317353d7e18083329ebb2e6c2f78b909eb713ec28284949eb329645cd8a9d15b22eb457c867b0cf207040df85138a32144c42b4f578216160a7a8cb3d0e722cea798c04d04a13c6e0d681d09e1f1de403e84410dbd3bbe16882d503d93bb65a08e7d16a93bae02480450b193b6e73e8ae49547140425b4a9f8a0a11aa377c6b30ddd2a6e5cb85ef17192a5e59f8df316792a4e3c18726951f1aac39c86c695171ab43634a7394e62e9c39c8ba0950f00d47764a83836e049253fc43b091d29ee218848e94ef1e0c5cb405b815e016a539c7330e862e7a511cb1316aa2cac5118ba294df2cec5058b1694cb2bbc0858b3693f727ec532881094d7299c31a856694cf15b40c6856694cb204c1c78b230bde2c82511c38f0e86282c50ccd2b1025285603c815e8af31aac114896d0de215e419b4a0383d2280a505c1fb184d2816222856693f727ec4084a03854208524fdcb4d0bde2d2a4f9c1f91839009652b802493e3290c4f949ef947e27c24f6ca3313dd27ae52f89ec93cb292c4f549db94b627924e9ca5313b526be51d89d2934728bc4d74997944e268a4c9ca4f132d263e5158992931b28dc4c74989948e26324b9ca231311249e5108972808700c40214039943600e2051c027124d016e018805a80af00c402b405980620162028c0a700a1013e053804e80a7029c029405180760142027c03b009d014e01d8052803b0074051401b8036028a00cc0190145009654d802493e72a1c01249f1950600924f7ca77004927b6551802493d72a3c01249e5953e00924edca970049274e53f8024935f29cc01249a394d600924cbca930049264e5378024931f29ec012498d951600924c4ca67004925ce5328024813302640124097812e0092024c0490049011e02380248087010c012403980720092493ca190049026e04d8024808b0114012406b924e01aa008c9270021023e4d1808e92d3268c4b449599346)) (q (ReplayFast.packedGroup 6 0x255e6bb87ef13ee27fc4d6882f12ae3f345c94f798fde27dc6818cfb0fd20bec0fd8f791f170c6c2a8c7e10aa21b2a4abc83307860f147cf882f12c231b417d85390bd640b40b4896d0baa15542ab867b0012022439184bd01c6255a6bbd00116f131a66348b93176218fc7f94c6985f635dc31f86490c8e2db45228a89158a2e446348b8b208a2ee444389351e6a22841b38aef01c23e2c8218c751b5e07dc4bd897f1ac2240c18c838d1b723ffc2d08b5d009a108428a847e9fff1ff437b8ffea08f1e1c5e0504381c20bec33986010bfa36e41c581f7063e23e44808e2f18fa33c42ac8d7507fe10aa7c5c6470c9218fc31d82fb0fc214ec29e8f8b1512291442a81f119c22b1417d857301c20c6c82188f9120216844888c7d19e22d742ae8d75009a10840e0813517be054408a838b1dfd41161e188310f323df2821cac5151229143fe858b0b121bf4080844d16ba013480986f1026a22bc4e34f8b8fc22b145448a450c7619c4339854f0c0217f42a690411f162bbc2d2858906aa11346128b369f173e2c18d85a112022d746788d74a08307c40fb8dda9f171ff42c585890dfa04042268b5d0266013423b8ea79ac222aa634cc690c7e40fc0fd82fb01c23e2c18d4c698c7e18ec17d8c691d4e40fe1b38aee9d4f07ec070831b11fe24045fa8c7d0aba10945ae85a11dca16247538b8e98d31f840fd854f0a9a31a27d9cc67063535de6bb8fb2a07b31cc2ae4d7790660db46bb8b771dda40b481dc34d15f135de4199001205a35da81cc7230ba940b62f5853905f603846d7897512fe24a448185d706e60c6263ac0e118ea36ba800c82f1f8f1e447804edb8a7614f45eb4d77869e0d9c76d492b962a2c2431f8fa0912311a46bb892b151a2e745248ac916162e245ca8b2303f60bec8008b9b0fda27dc4fe8cfb1a063324765838d07161ffc5cb86ad1f8e394c36486510ca616642ca873b15e22d7c43d8db91e62224415a8934a0034004814c7ff172d40062cb82fb161607ec3568e53120e0d3c59c8e7d07820cd431d810118293f663c88830925724ac7ec8b2c9fc3406c4b68fa98a8e21627d1c3c1191124ae6bb8469125640047d1902d205207ec17d87ed13ee340c18b89ff135a33c44fe8cc9106639f41dd83c507860dcc7f08b931f5240c281bc4ed10ad40d60fd86ab1ca234ec819c6cb1772132c5ef4fa995ba2a8417d8317071231142cc859515f62da479882db07ea06f4684867f0cf62ee449a85151f5140c6681831b01a625842b58e530bd21f842eb4fe183f6340c18b8389063615cc81885990b2a3e7c7f08fad009a3cc406a824d05b600fc1fa81bd1a1204dc44388a1022940c6681831b01a625842b58e530bd21f842eb8f7ca05f1d5403589d8a05b2e94815c7ff173d3e8e7d190298c7e3df45c94fa39cfa3e8c7de8bb09f473ee4419834f1f4540064959001162924ae4958df71611224635682fb12da406c2a3885903ea0994448492b9aee24ac2344fc783f61ab43f689f719f6340c3648fc71d9524ae17d892b1be218ec31f8b8b17221ab40fd85970b12113472989bf18c1409e2cb87fc92570bec2a585731be218fc5c58a45158a1ab40fd87ed13ee33ec681896d0d921b2c18b831b017e1cec39e83fd071a24ac6dc4ffb83f6394e67d8d030d96394c18d4f8f81a615b26bbcffb1f1e35dc5468b9d14922b245858b8917362c8c812c7ff0ca2194c811d01d172d40862cc901f8232162a6bbcf8f0c763fec234863f0c92191c5848b2117262e443ff8b8d203e16543c886b31aed407e3ff8b8d16ba1fbc4fb89fd13fe2fd46788d0305f62b145448a450f221acc37786eb12da089c111844d08a6221c42c80c5017e162418d8599048a04d4577501d8fda27dc80a89fca0371ae480cc54512d9405e0e18680a02b2fd417d86b312da151c2a290130dda1e54443885904ca07c40f25013844e088c5dd4f8f9f1e3eee7f68b9c9f1f3fec2348f8f165a2a8456e8b15176239f45a187ed13ee27f44ff8d03199235844d68833105e34ec1e283c30f021e1c3c8893517722ebc5d587571d161d5c52e8add17261af42a58b691f763f5e1a68afa9f7724cc0268fd69f1f3f647dd8f8ea01317b47f24f8f905e3e3c3c087691cfe1f543eb82f3150e40227f2c5150cf13eee419882f1a763e3c1dd83c507861e043c886f91f763f843f589f713fa27fc6818cc91ac226b47f290018ffe2c3a7f2cc451cfe0bec8008ee71fca17a477a88250cf60bcc0de83f4a0033e7c3b486bd0a9616643ff8fad171a2a540268887126a2ee449b8fd7a002143428a87db1f520b6c33d825103823f5a808c1ef0db5403e36e86d905560852806c7690fa9402e6c2852ea0133bd46c28c8510553f967f2856aa00f159c415900588823212801c38b03ee0c5a7d4c5f117be07dc7d450018cf217b42174ffb88d2165c3fe86f71ff62e4c5ce8d17175d3fee2cb87fd0dee3fec7ff863f17321e1c5e08f849fff2e3c3c38bc11ef53ff62a3854502962eea7fdc5970ffa1bdc7c74ff9869e2cc27fac4a312a636e27f2c56701a61b4418c8fd1871220aa7c7c82f0f223f92234cf6108d23e3c5bc8b93173a2cb45508add170e14dc2f588331cfa0f141e18b43069e2ec43f789f713fe31b44d6855701c205a27dec34f16853e3e7de8f611fa22dac5c28ac1150a) (ReplayFast.packedGroup 6 0x29a486250d9a1b22c2c58990dd8bfe436e6c78e42a1b30f0c1e285c321922a345248ac917361fb486bc2fb071e27dc4fa8cb71a06244c72188131f9a3b2c82b8319099a07c406d854f1b7221ec42c8e2f1162238c35c815121ab09a41c150d3889a1bca864c5ff1c8628444d68a0d19d622344bc83c3078a0bec1c78ecb20ae3f34621831903e2036c3f78a9d15b243167f990838c8e420a7f9c935218a2ee2234c4691fe64322868c5130cf1433e3568b26a19b2c9c3c28b28a1971e1c59440d9926a2ee47ff90bd1b3a1554213841f1b72036442a50c990022cb2863c93517723ffc86390bd1b39431e06f80d7218b36e420d8854a18725545dc50c185220e0a85cc6b10d5e2152859c64320c93fce2348ff310022e72857c791172d42ae701909589921562822ca7717313fce234904521562c548578afb212a2ec40708a5d15ba2a8417d90b3063223e4480891118fa42e40f881f71fe6192432390bf17720f0c1be82bf106142fe7ff8daf217b14ec29e8854a173038417d85c3212a2ec48598319120233c447c891115ba2a84858837f06fa33744198831033e0afc5c3863b0c8e2ee467090b91aea04cc5b481010b42162a85cc19f038219cc0a8853d18e942de060811499ef24046788c7d11fe35845f680e1009a109484e8cf71ae942ce85990b103f62e9485b81ef217220c285dc4130db942e63c38791175e018c5d550b78dee42d662f8baea167038417d831b120231f447c8bcd07160e3452e8add154242c441988310c92191c1a78b43066a0ccc7a78103044224d45dc888710b236e47ff841aa1630f047de509581c2297456e8aa105f6170c3f789f71a06415c7e6831b03e24252857c5c3162a42bc1b38bb0992f241c64b8334a15f297456e8aa1024e424412483c1215b0d345a150918fde27dc6818fcd20ae27fc4d681f1191e42441e283c3105a3d92855c80108d116e62dc9072a1530c6c3568cc6a14f25b44a489bf08fa0914378508f8d5a37967178de4a10b10942ac4f65a10a070c7b2424985f61fbc4fb8d030636038406d8fcd20ae310c4ff89ad13fa3324489883110661924323909b211e24d45dc8871117223b46dc8ce11ffe070c0a88681070a145428c81dd00a20b9412450a590ea0142851c0a701560942850c7871759427e19a8b40a13b10942aa87e1183d426e15c82c30495426615f8856a12b4244647882d078a0f0c69d908f8fde27dc636908e991f1fbc41986470c9220c44fb8d0320ae244c63681f1005a0bec84a81f7005a3ffc6475095a11a425429d8555212f0ffc4b6509590ba216445b888702a2424e15f8384a1231fbc4fb8d0320ae31b441788310c92191c1e1908f926a221c5dc8db91ffe106c42c908d8a7a036c6ce441b8a76106c2aa508b85f62a7456c908b11f22f3448883351f1a03041bf508b85f6415c18c80db153a2b647c6908b120d3e3619a8f4f1f1a044a845c91306fe3f6c1be5089916e23a43c88268a10f104c36f5085917222ec49a8fff2107267433c5081a0d609a283fc46f0cfd41f61b38af4a0f70bec71650798d5a2e0283bc367069e2b9283ac4250ab941ce37e87fca0e30d9c513506f8f661ec416f8512a0db1ab40fd86c8a0d714ec834c6b9125d419e748897aa0cb14dc2bf50638a6e24ba82bc2fb071a038c18c504588d241144009056835b06b41fa4047803a00640235057a0b63cbe32186470c9218ec82b8f2ea0c30c640b5837ea0ab01341274f2f970e2c545d88b790fda27dc6818fcd13fa2fd448985c314ba2b7455082fb10622f041e18b431772408457d9055062e0c640f880d501ba416442a86b91e5e25b2097c12f049d415656e8aa110620f0c5dc8b151a063f3452e838d06e241545ef505f8d6e25b282ad055110a1acc82ec72909821caa82dd057105d416667088e504d20e0c05d8150a0af1e4482ac8051755414e3b186dea0a3013423f504f8d5a1cec394503383f61aac728879d20653efe35687991f7d37d63af87691bea2b4a826c1fb18563b2a825c1fb0d9d4116234880116f22c547f9863b0c862e1c2cb9027182a04048228ba50dee41265d7878717823ef2822c2fb03f60d3c5a183c1066a241c3558e529fdb1e1c5d74fdb857e338a234c4691fb62cb2448c425163511a62348b9d11223fb45cd50258f0234027f6cb0b17122b245248a8d204a3fb2811c7ff204540a64fb896d1f8640a2800c6b50d6e2eea7e1c6530ca2406c7bcc6bb10aa3de45dc4fbb8a721fbc4fb8c6d12c215542eb85d5106620bc0a584bd09da3f0a448c89108d22dbc5c4853916162e7417d8fbb06ce2bc4070900111f238bc3ff86b3172d400629c82fb0ffe2e5c800855712ea410e3598e2ea0071e145e0500185f60c641c686530ca217cc5648a49151a0bec18d81f717be1ffc5dc8b971ef30f0c3cc88309aef03841b38af098d31bdc4abc787173124ae209855888d32244234892b18d2255c31f86490c8e2db45228a89158a2e4c7bc8b8b0fde27dc4fe89ff18da340c4428cc9135a41145dc8887126a22e44768d771f9a3ffc6d785550aae038c5ef84c3202d3ffe30085fd17bd3f3617d90029aef21d45b68ac51512291417d87e10a7614f442c81f106363b2c07180e10a9e0e2c0e18bdf0d02143428a84bb0a322d740288b8f05ca1be412487ff201a07745c687810e55)))) (q (q (q (ReplayFast.packedGroup 6 0xc64301829b01aa2f745ef88611b7221fc4178bb9116e238c4eb88790f1a05443a9838303ea09a289cca6d14522aa41c787ef13ee27fc65b8d03135a390c7aa88131d96180c14d8f829a8343646a08468a26f02e42a1857e9f072f7c7c18bb8a26b034c2b551338f222ea2898c8bb1772070c287867ea25f18ec32190211709350622783c11a8244b61a78ab09a830f042e18d412212448c895c34f14e9448e1c782fb111a0c6406a8f4b1d9607c47e68c4307860f148958a0f140e284447e8911135a1264417912d220a36e41c188e3224624d2896c82f07860f1417d838f0c06420c5dc879120b112661e183c505f60e3c323882d110e2ee442c8bdf20b2126439f86b90e4d44ae1c782fb111a3d2c5058fcd18860f0c1e28e431026180c6dc887f126a275c323882f10f21e343a95109878241da87fc5970b622bb27c1c647210626743018f830cfd42de38f82689a83170c48a8a0d1c8617a488188ff11f224046648d0b19e2350485b8041007a00ec5408135026e034c3398c170b062a1285bd0fd1c86180c1c788131eaa170c5ee90b6a1fb00ac0148001026942de41785c31a760f0c1e2887d177222dc8844bdd87860f041e282fb0c8e190c339887d1772345445b88a317be0a441c18151216e2f726a0cd4120fb0d9c5344d418b86440c47f8cc911f228347218603071e204c7aa891507860f1487f907d21fa20bc6a091099c86180c1c788131eaa0f1417d8bdf03ee0a4414b838302a203248848e2ea0fb0f0c1e28647177235045ef8741100a41f2894cb3315d643845b55103941a390c30185e9071e204c7aa891507860f1417d8c431d963f3418c9113220a07c46dc80d315020e0c4718c1704d22a1438d8dc8889f440c5068ceb089e449e3f68ad8889f440c506888d142226b45038911141e23f467589851296113a892c43f0dc1448e3cb8268889f0bec1e087ef1682113c7a5903a889f1fbc5bb838f1d9607c417d83191f9a310c2e191230bd2180c227512387822d0454e83c3078a0bec1c79083110e2ee45ef90590e7e37c454e863b0c8620b45c2902115f2035442c86b909321c9a881ce431eaa17a43019121220622344a5898519d6113e89082fb18863f34430889b071e0c640698bdf14160f0c1e287ef16ee2a745d18bb90c8e15ac2b78413087e2d9c287912301aa013488b844f08ed448e5bb80e715f202fc05c85990afe2e12890c2fb071e2b6455e904d159a447e05380ad0fde27dc4fe8d031ac20c64069856f082610fc88dc47f1571440e17d9103223600ac0148001188644764808cf10269446e88189151c86180c1c788131eaa0f0c1e285c305f6446c01e800700762a743f789f713fe340c6788fcd220a04dc43f83830ce623ac417871b04d1446e2e19113120628041c788131c86180c7aa83c3078a1fbc88d882f10f2441a88dc3c3078a191c5dc8bdf0e82441a889c9151c86180c7aa83c3078a0bec1c78ecb1f9a44140f88bdf10fe0e0c5dc88eb0c8e09a443c882ea207390c3018f552226440c57c8a69144a44361e183c52219444e17d86432236444c6418a58a237010401e8ef91539444e7218603071e204c7aa85c32225446621f8566a22f3b2c7e6911583e22f52889c643122a0f0c1e282fb21fe43f45ef8fcd052223e41c18d0b02a244462a180c10afd440e72186031eaa0f0c1e29103170a2904542910d8fde27dc6818fcd17be2ee432390fca2070f048869103221f0d3453a510d869a28c2885c4390acd4426372824aa20b0bec7e6831910c202ec45b8150a207390c2f483c105f60e3c88283c507863d547218603220620bc87e887917be3f344818a010fde441e4028ba8a20b2d0459987ef0b3227dc6818f379e6e15aa2a4c00b001e152287ec9ab117643f45dc510387860f1431d864720422ee45bb8bdf220330ac7e650ff935622dc458887d1172191c87ec99d038619fa86fc1970cf5436623490d921be43dc87e883305f60e3c0cf837f122a35de4468d77063143f668d8b0b1592292454685c321f143ee17d8a0d140e2234497891106fe0df40f1872504d201940fb815101b60c7287ccc6521e70bec1c7887d126a22dc8798e431026181c3048db9188f3f341488c4711f143ce17d8a0d140e223448890f306fd43de17d838f177e27dc65b891310260df4418871b100a2e5a86fc2fb071e17fc7218a0712220df44188833057e437c7e050f58e4a09a286fc5ff1c86281c41986470c9220c41c782fb12220df415f837f142226b4506888d12f232dc2e18ca321de437c5548a6d10fa2ee445b815101c60c742ab81d72179438e071831ca1c3169480f50df92f243bc41986490c7620c415f8cdd111a170c17d8ecb20ae3f3418c90f303e2038445a88b721be438447485a504d2325c2c5906b023229d442c4fc18c9217fc7218a0d19d6438c7e050f385f6415c18c80db02a143c618e855703e242f2877c53d01b6155a871c5ff1c8628344bc8ca3142226b4675888d05f60e3c3f78ecb20ae3f3418c8a9d15b207c406d90c4a1b311a41e090d921c63e12876cbf5125943ae32a857ea1d31aac71e4c318caa30c2873c4f10af9439632a8d3aa1c7438c7c4c3c11f11438e2ff8e43142226b4506888d12f20f0c1e282fb071e310c76590571f9a0c640f880db01c20d9c86f50e1950a2b0486250df954a) (ReplayFast.packedGroup 6 0x2ab45388a2d228f1e7489dcbb917be1cfc862c805164d3dae0fc874f18393ca61e08f9488372c8c2ff8aad14e228b43f789f713fa27fc6368cb717ea26b440a881121060e441c9841b106220cc3248f290f3a04be3f789ff135a27f466489f718da17fc5dc8935218e2f7c476800b001e1d2426384cb05ca1a042ae9013025d3ca63f789f718da27f45fa89ff135a17fc65b8811210620541c88393083620cc3248831155a29c4516879d1aef420c49a8f831172131c80b441b8bfe2ab45388a2d078a0f0c5dc8bdf0836131c26586790aaa20b43f0853d20261bb2655c5ff1e5131a6655846918d22c2c58485ef194a390c1e08a0d15fe33ac3f7913a98d332ac17d8469071e3dac5c490c518d223e4481891114260dfc41985c91c8531a686291231aee2dbc5058b95106220cc63490271ec135de5c482fb071e17d47218d771419448e5c48b9b1b1e0e3c17d8e430fda440e4fb891306fe172441950c587822ce41a78ce3973630ac5cd8d8f071e3b2c0f882fb06323f345cd904d17120f0c1e28ac914922a341b689fb1c8613342fd8bdf10fe2ee447589d70ca2321c67191172036335c3a94ce39226338a7b5ccab08d23dac6528a45158a44e43f68b91194a2b145448a450e4a0d9c8a38aee9ed70f048b68f6b1206284c72185ef1ef53dae862916d07860f041e282fb071e310c7658fcd063207c488185ef0c7e390c5038a11125226b47b5914501aa18fc7cf912b22d13dae7218a11135a41f40b8cf9f210619ec49a81711ed5440e1e0854b15122b1459b910306aa448c577516d87860f041e282fb071e444c2f78e43141a281c508888d19d624a44d68c431d963f3418c81f10fda2a7456c916722d7451406a91698c7e420c33c8bb917be215425d85450ba9459e81d8b40a2272e446c78ac5151229146158ce72225431617d838f218a32945228a89158a2db42ff8e43140e24441be88311066319415f864921e543161e091651f260bec1c785ff1c8628345038a11111a24a44d68c431d96415c7e6831903e2036c862863f0a7220bc2ea892f09da1c8c20491670946256c0358a610021459e25d8678a18b036c2ff8e43142226b4506897907860f145448ac5218945968648b6d16ee458e2f790daa2c313b42048bba8337066c0608150a2bf116423e515d85820adc127515b8a1e115423e51538342065c09b50d9833a4412671c0bb017e0e0c4b682bd216d32ae86c85c308d232ac58591531592292454682fb071e45645068a07111a244418c837f106220cc632816b01761e740cf8ce2a2b30bec1c78e4310261334623914f02de05e41bf91578632223448a515387822ce48a0834f1735454617d838f1c86204c2668d51229e05d40bc8f4b1a2604e28a7c60b10c226626a8c1f71f9a0a5c6a88250a283363c1c78ac914920bec72188131a8244fe0bc912198560c626a0c4cd0c16266c880806a995743642e184691a8232ac8908b04a25f006c4c7512190661c945368aa905f60e3c324864722422834503888d12220c641bf837d106202ec7ed51218c862c1c32386490c761c945368a2915520bec1c78e43102617a4301867121321fbc5898597182e409c2b3858901a6104c226848106322c0c47f8d6108e9426617d89f71a06244c765837d10620a6c84c50898036276a830cb41225e2be2655d13f0b860bec1c78725001232ac5068a07111a24447658fcd06320dfc1be8831106607c405d82bf0c9242240a84cab906623d672185e90fd20bec1c7864311ea32ac76e8ab11582165c60b8c9701a62f9a655ccd3188632ac5184edd8c920e3c4098c471c86180c39282fb22822184002803d14ea22dc19a8151120e244c1bf48f59c8619cc321863b0bd20bec1c7915111ea029c5609021182e305455280d302023b7409b48f59c8619cc32186490c760e3c4098c470c061c9417d914110c2001401e803b150a22dc810815114d20dfc09b88a912291c9617d838f20c100262e182fb071e454c8908a0d140e2234675891118863b2c7e6831906fe0df466e8831106607c405d82bf0c92054445a88b7113223a407382690e4a24bc47a8009224e450a890c5c31c8617a48908833229e29648aacc8d1461454e2e182fb071e0ca48a98a0d140e22a4446891118863b2c7e6831906fe0df466e8831106607c405d82bf0c92054445a88b71132228447480e7022a09a4392892f11ea00248a180a9014e04da8a9c5c31c8617a489088331c860e3c31d86430ce6453c8a8cd1514824084512514fa27245048a6c7ef153944fe89e82fb071e44fc599914b20c33d545068a07111a2444830514b90662a0455e8a3d0b860bec321914122862dac65b8aeb2293169464b513f95022af451e85c305f644fc8a29147a28620ca8a2cf551a563d2a8a1c6470c920bec1c79141141a281c446891106320dfc1be883101aa3f6a8a0c6470c920e3c72188130c06311c5ef887f1772275c41882fb071e1e6415f878f06fa1d4c48a888d1415311e17d8c46a27f33741948c95225144f655e8a3d0b862ddc3f6913985f60e3c4fb8cb71a06244c7218f5506fe20cc30186492209350623483c11a822bfc89c913b869e2c4a7f2c6031fc944e62e18bdc8223160c2be80c502212f765368a2915520f0c1e282fb071e44e43f789f713fe32dc681891319e2390c7aa88131d96)) (q (ReplayFast.packedGroup 6 0x38484580a719ea2b62845c5c3010e460a234c4691a213d66472826888d3170c2348f5915b245c45585017878242827acc6430c8e19247ac8bb114b22a745a083c11782422c1c58fff10862ee43c78bac9eb3191c17d91010fda27dc4fa8d03179a31147ff8f59078229d420d44698ce2190c31d91830fda11a44fe80a7154a2b046b081190b1616442d1844d08fa2ae2647c41109fe119a234c6430c8e18ec2e191010fda27dc6818c451ffe11a4124804114d22a1408c858b0b464242234c41b10022a82032c5c307020db42348c8f1cfa3bb457f8b33156201948c24c8f85f619243238643191e2aa45148a6d16262c1457f87ef07822f0484689f713ea31b46818bcd1f1a3d7c7a780e11b5e2ee418d81d52179323e32386490b860bec647901716f22af45408b7716661fbc88083c1178227dc4fa8d0312262f346e083351ebe3d3c421810304422ee45ba8ce111ca1e140a890d184d20e1280bc5c301c2465480b80878c8e19248c683c3010d323e6478b7722e22cca85fc7ed214327d45e68c88991f46042e18c8f202f2ec45a090a11781323e17d91750fda27d45e68c8f1eb3092401e803f067629d2124c7ed13ee340c6228248991f1fb44fb8d03188a27fc4d68ceb0c8e19241e083c3168629d44218935221a2cfc45c8519202d11a62e182fb070211a46478833078a0f0c0328b15155228a45368b13160a1fbc070884313ee27fc5888d03135a415c18c86790716144a032c83307860f140328b79147a2af45408b770fde440442189f713fe2dd468189ad1b824342032c83307860f1441782fb01c246548c98bb114b22a744218bad0f1a106c6708f59071607dc7e68c7511f214f485e891104be0e0c03281509eb32a7452c80e1232a049c7ac89ab12f2223485f919783e20c6a8c9c0e1232a1fbc8c689ff135a420a647c2fb191e2c545548a2914da2c4c58287ef01c227dc4fe8c6d1a063a442ae905706320e2c4218b1118be191c32483c3105a106c49a851317be23b426582e30f69323e6478d109b830bec1c68dc0991f170c0709195232620c48c3808781c2191c32482fb0fde46344fb80871a06323c18d5195815a02a40538681027222a44d551938786191c3249183231b038417d87ef220227dc4ff8c6d1a0633c4622831b03e2431c01e803b026911a6234918ca32320bc8c7c8430f0e2c428c6c34d15c111a61c08469105e46248c5cb79108626028c4d18915b2392e7258f9ea31320bc8c291879762428642190a0a30b20cc1e183c5220245d43f689f713fe340c4d68c451eca19ec33c8aa10386210c45d8a990a322f7a234c4691a2320045bc4469870211a44188d11230302b40548ad91cf7392c340446988d2460405680a91cf545fe80f8af89a2345fc446905722fe33ac3f68643170a2be431d81190b16168c5b38591089a2a7452c8bb112f243bc4a586470c92170c17d8d111352210c4898bad0f1e146c5dc847519c210840a88bdf07160dfa8bfd17f22ea460e4008bb0a2ff170c8bf8af9144a29a4124517f9356344632185c31a222e145208a850491344632386490c76170c08c858b0b22168c226909117622a745b38843175a1e3c28d89351a2142463f689f713fa340c6b08c45049200ec5508a7d10863e9454c4249a1220922234d18122fe11a28c0cceb0fda40ea8bfd03b22eb1fbc5ff905688d326ac2349101207545a6289901688d311a4017802b0aba31cc62244698786191c324834d14d211a449a85131a2322e480b4c698fde27f45fa86f288d32bec4218af6870311a4634838122ea2cac6c78d10a18b0d345714d1196462c8431f8b2b0bde2ab45388a2d102a0e4c3f68d1122753f261c8881305220df27cbc78f1f91106e1e283c317710e06634846908362c741c08b231f2e45a46f890c4a2fb2674278847ca2d317a431d86430ce619c458f8597182a409c60b85890ace0404069844d0276104c2408ae3163604cc75384749f2f106c58e8b2322d228344848f970c76190c58f8c1502020d3c58b8fe786023f9a8b4d1691f2d3e565e08f94a28f1fac595438198d22cac2348aad14e228b459187ef13ee27fc6758cb7135a0e044198eb5078a0f0c89d86031a76451a89dc83307860f1440a88110cf2420c1c884c710ad0e063f789f7122632dc2e18aad14e228b432486472276180c302917910621e745dc8ce117be0e44409829106fa0e041848150a2f32ab45388a2d0786451e8bc8bb8a277191c32487ef13ee32dc5568a71145a20544088391072644ec8a38830a277191c3248aad14e228b41e1913aa2f70d3458b517997be45de1c888130e8243128b8c30107822f461148bd088372c8c20d8b2122e22cac8bacb21164618fc7cb5171955a29c451691710a7218fc2ff87ef1b3a27dc06f8cb71f7645ce1c88814a2e318fc41983c3078a2ab45388169135232dc1e183c50bfe2ab45388a2d22db2054408839107263ca667389ab1aed106e59185ff155a29c45168afd08362cac794916d141a32dc4bc890919ba20c44198c65163e18ec324917115c60d3c58b8301066a3d7c64b8f4f020608842d08bb9110e42f442c8b1b082e15528b8d0e10b4a2c5c1808c96a2db2bf420d8b2b1e5245b4419516f955e006400e801b134545b65918afd08362cac2ff9169902a0e4c1c888111e5220c459186470c92) (ReplayFast.packedGroup 6 0xb418e48e98e921ec2339cf1715ed1266324863f10920e3c17d9145230e126447a8a0d140e22344888319184e3f341bf837d01aa07c40a888b711d220c43c7878504d1126617d9145071e0f043398e43141a283c503888d1d2223f44888c430632309c7e680d503e244ac41683c30c9218fc289849919c702ac3db4673905a0f0417d9145024e190c323863b071e17a430186730ce234548c887b514ea338c54247b588363f1484c82e10e9623fc74887b4a3232ac46718ac0a31f03540f88498a30f0bec8a2863f1532295456a9143221f0f04887467d815a02a433e516b86da390c7aa89fb0c0617bc3a58a45158a3f128b2d07706ce0f046528aeea2c70d9c57b4513815a144a8a0cd0b128d44f61c181f104d144e64028ba6a24700241c08849222720bc3c38e7d221f0d3c59f406580120e0441f8064a21b14dc2be406590922ebc0328c5ea1ef146c3db50c988b22e1a84ccdc11f9a2f7a849c4f90a653f066268ba49ebb16b488c406587820192671c597182a162408f8597182e159c84880f7081a179c03c8805177f13fc25a4065869e20fc5a1400980ca2efc004444f8eae1b62004cb9b16260e3c17d8009089e2ddc2ff8e43140e24441be88311f8220ca004cad9153a29645cd8b13071e0bec0048b911eba18fc6528e43078a0f0c5068a071422223449489ad184e0c647e681f122d605c25eec85508352efe0328bdd151a29245648b0b19c6170c8498b6f177e43dc1e283c321ad338e6719122a127152c2e191409f830afc7e04bdd80ca424c5ee916316112f765368a291552170c5ee883318ca19243f68725071e27dc65b8e431026180c84c509380ca4374849844f194a44f45b6444fa2ca4324227509380ca424c31f800922261fb45228ac5227100262a5844f0e4a152c2278008a127152c419844f22c6444a308c5f10c21416e5d486ad1745408e3f68bb09c3f159c88c84131c3e2e8a0b4c51b10d205d433f406580ca2e74585902302d140d628b87350f61408e4008b890ca619445cd8ac914922a348115009809a35d47eec13701aa04520b4c169070118460a485d688d3175c25f85dc80cb0e04308882f230e184473e8469168601947eb4a6b8f222eaa032c469162a1844032905b17263f745c38b930fde27dc6818dc113fe26b467d910114ba2b74550883307860f1469d903508362e945ef84b920122da42ca843f14d540a6026847a9fff1e5c7ff44698c2220bc1c0918f0c220e0484990290fda27dc6818fcd188a27fc4d68e7d221a3e7c234510da21e29a2814c3810c22424c419902907860f143f689f713fe33ac68189ad188a417c7cf910d1a7621f445f81c3231b19fc262867aa12720cc1e187ef220227dc4ff8d0312c226b46228dc11f3e33648148801212634ec20d8bdf0bda19e425d85d50bb20dcc7fe81f11d95462e026917ca313104c8285185820204d2202c10510aa15044b684050af9424e4218b8ea12305fc06780f688d320bc3c6883307860f14234505f90660f0c1e282fb071a3c840b8831888d311a443e8f21117e4612308c6111ae62ec2797c5950b15184603286110c7e2e4c2a58f2e8c2318fc308902d90022c2280bc51b0f621edc14b82e28c23405c31f806507021844418880110861e1c5c7502990862a6273dc229049d184688087ef13ee340c6e08c4513fa3a4432186470c9218fc2a58381078220b430888011512106c4218bdf171e41bc39a8f7c8c231fbc4ff8cf1015201840538e7b027204dc30880d5132a227408a4fa5808200ec7d28a7ca02f405c0324f2185f63c8280bc63f0c7640a47b08b0915de40843f69017166d40a6321863b10022c5457d8b870fda40844fa8b43179a3e8a73dc0ad015239ea7ffc1fb1f7d3c5e59f9021170501961c08065173a2e6c78b816982d220ba7edc7870f613c5e5b78b0b1592292454682fb10022e24328865322ea44043f68f1713ee17cc2e4891317be106c5dc909310613c5e29c8ac914922a3417d87ed211a40a2688c2fb06320dfc1be80db033e3f6a124c41b212213145ef41699086255a043c3c3078a31b47f9887d1342196429b905e80cb0bec1c08065010e20cc41783c50786092458a8aa914da2c245898b050a7217ac4218b111be61e3420d89551b4205a2124c83307860f1441782491a222de451e8abd15022ddc5b687ef108644044fb89ff16ea340c4d6878d1b82106c5ef85130bda19e2688c833205a462c5c8424984922de44218f1688d320cc1e183c5105e1e3443e88bf05f646140b8838d0631092641991890bd618042fe8a4515122b145c887ed19d644320b4c53902d226ac4d48979125e25842aa85d507fe12f425140878c7e19243238a4515122b145848b9316da2e4404391010fda45d412489ff0786106c4d6887d1ffe22fc42181c3171e144c3404065870201942348d1123222c527b2ccd9162134467b28d11105e461c8c5c83307860f143f789ff135a3e7c69d918c9ecb20bc7b2918a9e430e3479051858386144c33f4f65905e18048c3883307860f1441791010fda27dc4ff8d03135a31147cf8f651542210c8c0c787153111a62348801162942861c2837f051e0afc845cfff177111a6338864708d2422c5bc8a3d157a2a045bb91010fda27dc4fe8d031d2237044218b7518be4246416841b0f6213345ef508b8ce6))) (q (q (ReplayFast.packedGroup 6 0x43467e68a5d15ba2a840268dc1232a434462f5195933a13bc23e457b9b8201347e686570caa4344418878f10fa2ee445f9099038a145c2bd8136a1a320b47e285170f62132c82850ab870243448ca50a5910e4294855519d8b36466e3119118a1a321145d88baf204627dc4fe82438486317a85bc1dd04d142ae5dc88e519c23f3417d853720ae34447178bdf21560bec18a80db049a05440f090d08487090c7cac3c114bf3f5c5a140878c9a19546818c6d05f6415c12490ef010d090e41683c3078a340c7e68bf51d2231b467d8adf14ba297c56e8aa105f619bc6e091570486106c12488631f8a269425c8f95174a466c5c386590b3640545d590b716f242f46d050b7887e42dc533807ca33719345c98db116f246662d39198848719444ce865509de2e4c3db8b871a4e1bcc2cd8ba50486466418d80e116f146663099118a32b20bc4228fec9f2b07ec3a2831b0d92035485c4381870204bc4248f94a3271bac3f0857c9f2b04bc0048f95165145e63c78830a2ef431c8b48db922db180c3a48810a2d318148a3c39310293e563c38f94a28b26ac75a8fe51b71431e1c88e678e96204a374ce67102104be8a2880d00122c8c57e83811656213c3d590c722d218ec32486470c862c7c0978b1b0fd627d45e6883122ee1fac4fe8d61199227dc65b8643163e191c324863b155a29c451687910f3a2ee449a897111da45cc3748ae320422c742ff916c8dd30134798824f0dd211ec23e84c30ce2205440883910d8a1d4a15cc2b90586093a097cb2b16462bf48a389f713ea32dc5e68831025e45de6448b16825f1e045568a71145a2bf43c8879d164e45dc58e85ff102a20441c88393025e3ca28bbc5950b12162c2308463023e04844d1916f04720bb41e9827b05b145a641990c78f562cac5568a71145a2c8c57e83c5078645dc31d86470c8620b420d8935163e232c476914713ee27f44fa89ff18da32dc6648bf519e245a457190c7163601348b98f31049e455c8bc86ab04060e448c0c29b102545e602686eb089a114c2c8901302020c2409a80bf1c5d45ce17282970722204a863cafd155a29c4516915722f22c742ff9173218d45e62ca8589089a1bac35586b3164a2c9c37c87571a6545de1e183c516562ab45388a2d16462bf48c087eb13ee27fc6758cb7135a3ad489d8fe50bde2c848bc91771f0545e65168aad0fd627fc4d68a7119d63ad44fb8cb7227617bc5908fe5105e27f46b083c5231645e28c0c82f16362cac8c08b22a31f093c126829305c946063f689ff135a27dc65b8ceb155a29c45168eb52276180c2ff8b1d0f363f141c888130e5e1d3c7458b24a2d71d04409412d825a093a850c301066a3e3429e80b9018242846ce5169878245ea8b2c5a3203d451600491451659455e35b82230dd9452e20784d1088945160048b23228a00241c088432293432c4175145900218fc590514388b211d28a0c87510f544f629b8da4a25315f48a08474a24719e40cc8680a2130c6c2ae81ef210d43fe29c85548ce71144339489d913a2f5c2288110a1f710fc86c50f181a615ba86cc5950acd42de21f859520a615b45f8c1ef17e13e2635a8e2e8e4b24dc214400987020024424806517321c9462f4f8583c642da7acc2fb0bd2172460b837f01a6455a392c00900ca0f047c2449990fe23ac1c782fb21b10cee35a901284bf0f0c1e2841b1f8a40d482c417197721e147ac406580ca00241c0817118be2124588417180ca3e24004406580ca00241c0849902e232941c782fb04be20cc31d86490c8e190c39285ff1c86283465b890910620cec87d8aa515824524878433b807a00fc5348a850676438453a50fb85f6281c488837d057e0dfc506888d11ea023c43e8bb911d622dc87d853d217a05440f890e28e4b097c41986430c7632945b691290e4a452a3dac6db0dbe1bf4221425f871e0bec41990ff04bd19f66958e4284bf1ed417d9145194a28f4540914282e30f0442481710c76190c33e9109225243c412f8a6914ea438454250f1954a2ac48708ac084bf0f0431d863f0c86448c17d838f1c86283444688f5140e24444bc864707860f1420d888719c243c406d80e302a20e0c89e825f217a216449783ff0aa944f617d8e43071e0f140718647078621f445f8a0d111a23d450889ad22d1448e59f8af721c22e0a878c8f521e144262ff91288cfb0e3c17d87b50cfa2a0487fc5ff01c2390c82fcd2b06311ed655e85ff01c2465233ec2fb228a18fc1c7867d1c8628345078a07111a23f448888f5184e0c647e6918e8cfb0bec8a2882d0c8e180c2ff8671147a1ed45ba4171a21243fc50889ad0cfa20bc506888d1f9a46040b8467d957a17fc33e4171871e0bec446831911ea417c41783c3078a05c430185ff1f8a1e345ba50ff871e390c7aa90fea2130e3c17d9109141a223418c882f01c22602884c2fb228a0e3c72190ff9026180c2ff8a3d157a2a045ba874b19ae3f1286ccc2721b244f276ec43f0ad919ce2a0857c8933002403283811092448c31f8499171e459431f8ac515122914323864905f645148a1882d22d6106c5068a0f111a3a4484c8fcd0e9241ba24cc8490932442462f864321fe18fc31d82fb14aa2b5457b8b830ce6408476e8c97996e325a8c8c8051679461e69f856c9e2f20145c04d1585c21d2c3d948f58056) (ReplayFast.packedGroup 6 0x14e4418896d1f86036c87785f704920e2c18c433b810e2c541c08b1114da2aa417d866f08da3e8431d8243160e166c4008b090ca2194c19d8b0d0dc62c1429c87ff161e1e14356873112da38bc4ef89b10f6246cc6ec8bca8dc7211431187ff0d462c3c0e787851782472457f433b8b3646743ff8b0506762c3a121cb150c9a40b2043c08721560e043718f950702336431d8bd914b62b6c5b38243170a42948338b76a38f0dc441851a397da24b2833c7ff10022ea45c885390ca619443c28ad9153a296433791b3178224d45a088b9069a2be40709035120231f467885571aea17dc0e2503597723f3482b90992346419c81a50a58c46164c7108d830d461a7c8db8567039e03dc26a802108893c0674887b097b318ec3f689f713fa31b46818cc91ac242948d991c7234a42545ec878510622f041e28f0116fe2cec1a691c916c2473c5b851c98b26360c8db858b023e03da780c7ed13ee22148268371181d2f663f689fd1992471c84a91a5236635844fb8d0318da47245ec878710622f041e28f01239f3f3417d8c430cde415c8d1899d09de465423a804d084a473657991cb869a2cea780c7ed13ee340c8e48f00a12b00ec01f8a9103f609325ecc2fb1a06310c67d8a7d16c22d640fd9095063615445ec896ca3930bec311902b03f60c6c06987ff0ad6164c5c051c78fda46cc4fb8d031f9a27f46b08e9118da47143c2883117820f148e38ce3239240d48e688012395472640091c899c702b467151cd8ca21fb48d989f71a063f3417d8c4313fe33c4636866f239a415c8d18bdf14ea227c45d834d038a402453451cd95022ccc5dc834d21322baa8e5cfcd05f6310c33791bf15122cdc5b6834d20ae2bbc8d1804d2329472617d8c4314fa2ae45ae8b591662194482b8539069a09246d08ae8a38f152c8e38a430b2631828e3c6230f0a18ec8e382fb188620047108ac1150a2d6c5bd90350ca23f141c68dc106322bb406985ab0ad5471e05880b51d061a928e2c63b238a0bec621866f0ffe401c5b18a9515a22dcc328865320ae468a8e2c623238a02c405a86a4a38b1ffc5c08a531c4146ce1e191789c43164c7108d830eeb1dcc3ba51a5a14607ec56650a590021fb4326863b200e1e1441891bf0caa27dc6818fcd05f6310c4ff8cf113fa3584748866f16ba2a2481a8fc50af645d45778b6d039e16ac31186a2a00f1ffc4008b8c9fc7253c4804e5f832a0712710c623200d379621084748d071a0c8e24c61806600dc51f86230ae11a0e05880b50d061aa2371cbad175e31843714bd98d5e1ac45ec4c618fda27dc4fe8ad514aa2a643ff8801174e46cc5c746e3975a2d943f689ff19e227d468589fd1ac227dc6818ad5153219bc4198e7d105e0f141e18b3f0dc60d3457b8dc1231624d444388b9114222060e290088dc72d948d28da4810f42ac17d83810dc618ec71080871762090c5c28881174607ec4008b9118c22ddc29c87ff17521ab43988de498c3166c3118fb91fc61a7c3c2873119f614344ef87b091032e142cd919b0ffe20045bb8ba917220cee2c48539089a1acc4968bf518c1090e32688011721021e1c087ed13ee27f41218381010e0e0431d82fb0fda27dc4fe8e911a06310c7e690a520ae2fd472f8539238e166c4b686530ca227fc3ff858b0b12040422688810d662a54568878706761bca440c53905f6036c0a68880a38f25b4328896115822a143ff8b810f0a3f0c418814d04923f1424d85da9cbf46ec2cd8e5ea38b02c405a86a6a38720045234e5f8ffe20045c687850b12113472f51bb90022dea852c7ed13fa27dc6818cfb05f642940fd831b01a646ec3ff8d0f16e546ee2d391b78c4615aa852d0a505f6340c6218b7115222b348db902b236719443299014a14b0bec6818c4323661944329919b0ffe2dcc55e8a812029021e17d87ed13ee340c62189f51a1627f46648cfb08da19bc32691bb0a6e25b404381fb212a1abc35890a317b224e6020803d0b01021e3f689f705f614dc4b68d0320ae19346368939237e021c4008a88810f1fb44fb8d031f9a0bec62189fd1d22021c85291c18f0a20c28dfc8011589429632686550cae1fb44fb8d031f9a0bec62189f513fa3324748891318da021c418878f214946f64388050927314dc0708db10ab20ffc264842b0c1e24e44cc51bb8fda27dc68182fb236646dc8d751b989863f128dbc5a70c4620045c591b583f644d689a831aa367466c8d7c80116d9466e2d3919a9c432eb45d790d11706321c17d8cfb1c4246bc5ba51b184a2093415a82e4a35f1ffc5d38801171e46b629c89e89c43188c8ce90d91c422e82868c64d21a11b8e1c08cd90dc546ae035896aa35317742ea814d029217cc5ea51a78d562e8a871c2fb071a438a5ecc2fb1f9a415c18d8bd91b714256213874520953f8e311919d21b23ee45d1841310cd1b8e5d68baf10660f0459f86e3069a2bda371cc871a0633ec63686e3170620bc6e08fcd078a2b5452a8a9905f61e6c20d8fc51fc62dd4070831b03e242f484a8d9c9fc72b5452a8a99233a3f8c7ff8ba08dc70bec3f689f51a1620bc8d2857d0dc625b28d2c53f21a320045c750ab870242ac86851a390fa2ee44d086590a722f7c21091a18be615528cfc59f203d43464228baf1f2b408c5b489f713fa340c7488d611f6243445d78f9518bd)) (q (ReplayFast.packedGroup 6 0x1ccc7bd834f23213a9e425869e83c7444c41683c307820f14623838f05f619bc6a3912b225a3e4c0f18a0d111a309c18c80d3205a3dec328864d083624d443e88b9114641dc84c8f4b0e92071475388a91fb93a9e1238f0883c70f047c9912d2256351c41683c30c760e3c17d866f1c86204c86385e90e921ccc68981670bf63c840b788ff11f22fd448883831d4e195420d88e504d2078c0ee8e2f0aea1bd2753cd2b182e3054066836701ed34ae78b8b7a9a27453c3288fc4988f444c54c8a5515aa443c68985a9188e2dd2689cad514aa2a646898c47871e0bec6238a0d140e22344888c2706323f341be837f106231940f880db033e0afc443808f10b223ac8404c47871e0bec72188130c0e1824623887f17be275c6958753141623e4488837d06fe20c4632819f057e2ee2695c2fb0e362234835831901b6445a38dc9150e35344e5ba8ad514aa2a641c782fb0cde344c5068a07111a244461383191f9a0df41bf883118ca07c406980bb033e0afc443808f10b240b44758b8f04d217448344d1396ea2b5452a838f1c8645643268f591705334e0548aa5157a344c55c4a23805600a46698c43223a289212fc137115e262a0b8c087070247448ea817104be435456c8a9d14b20e3c17d864d20922e14506859f0b26223457c84159b362dda12fd0d504be2b6454e8a59071e0bec5118a0d140e223448890f3184e0c641bf91b318ca2ddc0f8819f082a2ee2511d0d504be2b6454e8a59071e0bec337915921e623e46cd90f915f2195c2cf8b8484bf097c1e183c515b22a7452c866f0ca2193420d8935170a22e42cd859f0b262d9c57c8b771d4e34ac8e4425f905a2b6454e8a59071e0bec5118a0d141e281c4468e911222309c18c8fcd03e23aec5bb8d9b20ae2be42da859f16ce2e1432a825e9d77164c75d86551709288e1e28ad9153a29641c782fb0cde390c40990c70e92288c8e486090caa21845c288bf0b36167c0e28b6715f2344e0708d9b1a2635d2511cad914b219bc5bb85a70b562d9c57c804d22a105c651191d521aa2b6454e8a59071e0bec84f86510ca641245068a07111a24446138fcd06fa46cc41881f102e1412632986511c86431c2fc85fb17be412284fd1d521aa2b6454e8a59071e0bec5c8909f141a281c44690f306322ddc069902ca13f475486a8ad9153a29641c782fb0cde456487988f91b362be487c819f03460dfc48a834d1212427a87cd1b321f143ce1c782fb12220dfc8d98c65033e43ca511d1d521aa2b6454e8a59071e0db4511917f1206284c7218813218e1ccc8838b910ca246ea8bfd0d507822d044168ad9153a18ec1c782fb0cde0c64069917f141e3a448ec86510c9a106c5c291d715b229648108af90ada426421f874916ce145c3d851d985f60c6406983c116822e4481691d796ee366c81d517f9f9a0f045a08ad9153a296431d838f05f6390c4098f210e9221847e289990ca219543058b851b3645fa86ac38f05f61fb44fb89fd196e340c4898e911c86204c863831723661d2439981f118be3c8417d838f11ea20b46718db90932238c2e490d4a3ab0e3c17d866f175a2a6452a8ad5209a1fb488089f7196e340c4898e4310263c84266887f13ae1d4c8e9871b86fa1c6c41851d393ee32dc721838f102613346818f21078a0f0c7e2865121ae35028e8c08719b2474275dc3c3078a2b6454e841b082b221c56c8a9d14b20e3c2d385ab16ce2be406a909910b21d2428b841510263aec82851d1871e2eb454c8a5515aa41343f6910113ee32dc6818e43102620cc4178f21099a3f1443f879713ae1d4a7ddc3c3078a44043f6917521ae17d47dd51cf8bd2390a8e4ce43218e46fe30486071f8946ee2fc85fb1f89467650389290ba9245e48b8a12a1a30e3c17d8c2b0632034c4e4856aa14b15c44e4c5e921b520a629f8828810f021c4e48b15214a2c42855c559214f31f449850a58ffe0d3c842cb0f20062bfa839c1cf0d452726043838113920cea824d1b3177127264e49048a0cf305c2b68621206b12042068444a05b184c2b54fc382ea0712753c0e120ae42640e28517084235d47539050939327247e14c0f93620dc46048c0e9c43038484249c98ffe27242ce85a90b6e0bec3378e211af62bb45b58a4115822a148dd8b810a72194432987850d6638bc47c91b3206938864e485b30b5216dc32a864d200e1e1481689bf1a063884418502d900232845ae4e21a37e401c40082fb18863f345778b5d16da2a246e0853701c21acc22c8fc50636145c85349c985f60d3c71090471391353e6a7865893932cec81687ff167a1e1435687311a1e27244d84e218ffe1b8c31d884b069e1a0c33791b320ce1944329864d20e61e145e08a3314ea2cc45188ab1166a38842c58b33020241dc02680e1223a40d2839d0471679419e8038785178240b64008b369f873f0c2ce90d117053f0e17d834f167e0f041a78b3f0c761ffc5d38801171e19345c18589089a1acc3c88ee89f431a8c35484fb0a610cee66c833a9a1f07ec6874f9598e615625ecc095012202c405a8e830d061a942ce83a8979722ec0e246e3909616cc839433b975e1ffc121cdf1174d021e0438b11162628ac5558b150702211419d8f650c76090c58390a5160a1fac4fe8e9113ee340c6368a6d14522aa417d87ff10022c3c58487850ca2) (q (ReplayFast.packedGroup 6 0x14ac3544e93904a3a4a824cc8514660d345134e9385f63a4a7f9c53920393a4e3f688410ed21a0c1c489f71a060c5c0f786df006e3214295869f0d5218ec1f68eba99070f0417d8c83209a386452f91cd10821a0c17d8e1907761da44158ff30a723a4a80ec9e9190d3a4e4208769105617a43f689f71a060c5c0f78e930dbd320e1e083c505f619bc1c6838b19062a8456e8a5d14be213407087ed13ee27fc6368d0319e20c6c0f884e90bd240c480e8d3aa0633f1420d84c9217a1562274c0e1211a36c46ce90bd09d1407631d869f0d4614b40de8d7516d110b6426842d0ef1320e7b68c82885b07342164f6d85f607ec3f689f719f6340c18d85511ed9320e420868306e60e2c1c685230c76320c5268a91149e2b3481588011b0633e45c5882b0a7219442f48fc50936176c67389909907321c4208769105617a41dd82fb18da340c6418ff30a7225b4326884107160f0c1dd90070df21acc8e2500790821da44158a871de60bcc1fa86990fbd3fce30b8841148e2bbc77981cf1fbb0bcc1fa4c839a0631b407091088a471fb4420837307160e341dd82fb13ee340c4b08c43105e148c2f486171a622e2c3b48c829a6314e42eb4c83948e3d92291c82b10021ffc3b48b8b173e2a4456685390f2e11a47e241158776021c1c0811514b62b6c5d88b771082188c2b58523187f3f74642460d819a03da291c8411056148c67c4115810e0e0408a860d11022de24b8ca3d15022af441688010ffe2db45b98651209e3f12440ca3d15022af41e287ff10022dcc5b686512039183617d860d209a25c45d287ed07822d0c56e8aa10c760f0c1e282fb0cde27dc4ff8d0319e20c64069902d17261944326887d170e228c45f90210ada2bec21f8dc111022da2306c3c307820f141dd82fb07120e341c5860d190630fc0fd87ed13ee27f46818cc90636428c06991b714be035417d8d030636034c8168b930ca2106c85c8e52987f0e24306863b0f5619bc61f8add15be2e9452f812700ae1c5c5b4804d0fda27f44ff8cc91ac233c48ca887d011e22fc47981c505ca04e418a8f30987f21043118c61236e1a0c3518d311055045604382fb0702045456e8abd1082188c4008ac512e20bec1c4837310561da456681fb2062321a08ac3bb010e0e0408a904d187e2de455f8a3f16e221043b48f651fc70ec46428ef31fbb14ac1f586a89ecb21044158ef305e60fd434c8ebb9c9e1f6a61fc3c1010e0bec1c0897116863f5c8268ba515be297455083c307820f1417d866f024e015c38b8b69009a1fb44fb89fd13ea27fc6818d611a1633c46e08319062e20bc8be80d303e221f481688a3117e2e4c0e28405201125c6311856b0ea3034c890472385e61f6a38bc52d187d101629f857f0afa1014278841a822b0eec17d83890c1a320c67381148c1b286c5318aa115022104311882b19f215ac291c185085b0fd43e686a8822b1fb408a882f13220dcc1c5838d05f627dc681842d0f36106c7e2889708d2151c2a280e7232e2152216c115105e1e4421644cf95d6129e1a68b32885b0f048038a5e822b1fb44c8837106e60e2c1c683c505f627d408a8d3b08363f1423487e10a8e151442a81f12026222a0f1c53f0afa17742eb84f1097e3f1208ac82f07160e341e183c50cde078c75d879b08363f14431887d1e6a25544b7897112d6228c45f860d038a3d94417838b07820f143d582fb0cde27dc681831b03f627fc67889fd1aea04cc2918115001a0314216896d094e1c5c39184ce894f1d4425384ce9eb30b9412544e9913e22ec08a81c50265078e1c5838d07860f1417d866f03c6106c43e88bf038a13a40698f591d7513a64ff8cf113ea342c4fb8d03063604cc0f8840483c727d468589fd1ac220bc3d5879709d213b4278918b0b0615f4082854103c63aee8d78b7883c727dc68189fd0cde078c75d831b1ecb034c7acc56b0c46184c5c94ebb83e207ec42c8bd713aa21ec4998751085a133a0f1c9f71a0617a4306899517ae07c489a40878702021c0b88b1103c6317a70cc0e12241351e0eb828d04d1078e1e08aff069e2c445898f6503c6351c5828a6d14522aa41c782fb0fde27dc65b8d0323920c6432a80e1160e167c5704d4794da28a455482fb0b2616ac5838ae10caa1fbc4fb89fd196e340c7488e43218e3d2c12441e383c62c42669cf01141d078e33781e31b1e18ec1e08aff078a29b45148aa91c86431c8e486070c1219545ef8b071176407c2c581c515c2040407087ef19e604ca0f1cd8f14da28a4554838f0cde390c40990c70e92078c6894c4783b608022bdc5371c31078e3f68bff1e4105c6043838102e2311c62f8c47222619bc0f185b70b5216742d982fb071e334c3f48a230af6351c75d8901120633c450991c9007a00ec5348f1781c204d275dc3c3078a0e3c17d8d9b20ae309c18c8fcd14d207c406d91bf239234a47f94d478caa13bc2738d7b15da01346cd8fe308f915ee17d838f19a62bac5408b6b16b219340269151141a283c454888d12963a442bd41e3a226311c0f1882d07860f041c782fb1a8e44ac8968ebb141a283c503888d1d22244482b8c2706323f340f880db1e2e3d643d887490e663f1432884989eb325e41e183c5133a3fca78bc2fb071e223418c80db1f9a415c2fa8607093241ac88b4ebb87820e3c72188130bea) (ReplayFast.packedGroup 6 0x104c7e2804108f524ee026918b0f221d4c4eb893b12d214842174e1f957229f47e28d131a75078e08a838f0782078c27489c9a39a41348b344e9810e04541c783c30f563e742748f371416387c4e48ba29e6f0e3c17d88ff11f2240c6648911142628047218813099a1fb452c8ad916ce2e8c02681fb1b9a1d3c126825122e623b447788e317be05bc85b83829c3f0e3c79b8f9c89d313a470f85e9141a390a7cecb77209a2dc270fc88d19d6282c3f68ba289d313a447f890317da28043f68e1e9e6f0bec79b41e3822a0f040f184cf21a2459a7c9ce430bd213a617d838f1e6d078e08a81e3006600dc52d90a5147d078e0f18903140213a43f98b7689d30e04043884d0d06049c02b811503c6240c5098e430bd20e3c409872f085a280433784e90ad6034c1c789031426204c72183c51ed93de68a8864b23753db64818a010fda2b644808cf121fa01342668d7502ea071445d8d5117bd359e2928d6694bf163444ec5051a7d13a63f68b66885b2134341852d0df2125435487df0faa1b6c28381c905da0bcc00d821483c70e04043884d0d06049c02b8115071e0eec17d866f184e23d47e6831903de07c406980d503c61f1c81684e9085a15ac2b685e90c4a1884721807d140e0bcc1fa86890d321f6c44e85890a0e34fa44ec2fb1a1638bc44e804d1eda30fc52f4f6d970a2a1456087ed0d6a474c42a8d3b083530fe3268da494bf2e445628d8f22a122765ae8ab914fa2d6c35a864b17b910b642686830ef2189421647c796ee2af45408b59009a1fbc4fb89fd23a632dc6b0882f1c8645448c591ba89d32134341838f05f640b42b585e90c4a1884721877900fa283450382f319d624441fa82af0d3209743ed83830f021fb441785d11721078e4268683078a0eec29686f90e2e2af454086db0e5e1d5c3bc842d03c6204c5b98619039a17a45068a0716da1a9c49789290c761ae42ea882f09da3de20f1ca81157a213434183bb0eae1de42168b730c3207345b686a70a8a18ec42a882f0f2e106a08ac0870702045485887c703c613a42918c61113925c62098566913b211c3418c3e83c70f040f187c787820bec1a78a7514622ac440087ff1ef62cf429c86b30f2237c4717892f0ca223e44c889cd08363f3482b8bdf0be6126c82e837b0bb5078e0f184e98b5216745b588010ffe2db444e8b7283c7211c3418c611f2646dc311882b19f21ff40c287c70d5104561e0808705f60e0408a81e3071213a45a18bb112e22de470c8fd692e31fb44fe8d6113ee340c88085ab15f637044b844e987120bec2748a5f1ed93e266cd88f91f3a1f8429b8e3d170a166c5b34f6d96ee20043ff8b91175214e473f8af90b3e22745c24e7f9b36410c47c4a5f8b263ee44008b85172222763268df089d321041c483c1078a0bec3f69101209a27dc4fa8d031a16310c18b831903e2297c8ba80e101b613a45488a4f159a2b3c57983b1190a16d42cf81cf1de612e42958b6116fe1a946dc863b113913a652f82fb07121fb44fb8d0322ea0c5c4fe8d6113ea21040f7876907121ffc36d86df09d21be42098037190a12e47498e7f008200ec7b2c47b14f93a4e05680a7223539fe17d831901b6310c8208f89222d297e1c482fb0fda27dc681831703e2310c4fa8d0b209a297c5b88a91159a164c2d5880116fe2bcc5c58f65080a20ba52fc38905f61fb44fb8d03062e07bc62189fd10820f143b488010ffe1b7c2748037200a2af45408b6d16e61e4480a8a478ca220ba291c6230c4e185c3188a3f190913a604a80930f5239fa0f1c3c1078a0bec33781e315422b7452e8bb114be1fb488089f713fa27fc6368d031ac22fd46788dc112e22de4070831b03e213a48188a5d15ba2a8469d879b0caa13bc5c386f30b3609142918b6892e3297456e8aa10b4e164c5b48b87009a220622c852388fa11ec4ce91b883c70f0c1e083c507760bec0f185231d262dda291c8410b26188c7dc8801170a20ac5c8853f0e5e1da45d181fb211d078e0f183c10776148c34b86170c6217a442083f505e63bcc5198a47069a14e46d08a268a470f048808f6d22ea0bec3f689f71a06310c6368841105620043ff876917162e7c5488acd159e473429c80e11c3225b42ab85230d76194481841e390820eec0f186230d2e185c3188a3f07ea0bcc77941e391021fb44fb8cfb10820f0441588010ffe1cbc0f184cf239a16ac8368fac83c70bec3f689f71a06310c4fa8d0b03c6413418b8b7115222b345c58f6503e2164c417840516fd078e3f689f71a0637044428cfb22020bec1b9837103c63d940fd86cf12e20c6c7f1c41321e13d965b88b8b0b26320e3268b7e83c71fb44fb8d031b820bec62189f51a1627f4664896119f644041e2882f03c607ec367831b2146425420980d31ffe15bc5b941e396e22a445668b8b0b26078c5bf488190820eec3b4882b0c46185c3188a3f11023d9208ac3c307820f141dd808705f60e0408a8c8314b62b6c5d888411fc63a4e5a0834d15f2038440087ff17222ea429c8e93174607ec8544e9395b6296c4008b910a7221043ff8ba916822b6454e8769200e20ac37c8ef316ce0bcc6f886b307ea1944326896d069a06f443e88a715f2228c8044c8387820bec64183891c32297c17d83891c3241341e08e9310821a0c5278af3076241240e78ef3209f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27244a0845f0aea26f24e4c4c903aa33ac79a8855085214f44dec7eb125e2b64195830f15620d245564969808225a24cac787105e13bc23780411062230c0d286ab0e86338c3d8893510c6258c4a289950d8e2fb45078811098a19c428e499589de0fe4261845f0c861472237c787105e116422687870c7611bc6718ac113c226d46758ead157a1fac56c896f8b2e1622237c63b08b21e1c3a1896f0f6211bc286851b1a6a29245208bed13fa283c3f5881114b217a42ce8ea692df01043c386ab0e8627844ef89b5196e30743638d351022204c4188299084605ec461896997be182a47ac5930acd11be02087870d561d0c3d887b30a2e11bc3638bed141e20c440888131186182c0bd829517bd230e3c3874305820adc68f89bd0f6522065e68e2f066a0ccc35a81031053041c5de47c7871e17d438bc31918e6155a369c1af0245182e27784e9834a2ee2267c33505820cda228c54108a2160223bc0d505fe0c62216c6b317b5101636986d509c1078e21d90d8822b04541c783c1010e1eac1c081e3080a11dc5a0842d0f5611dc5d1838f05f63e244404477871e19bc82687ed220229345488acd23a63eec44084ce880b21341e08405168211dc81d449980360074022447795b229641c783c505f619bc23b80e11b3623e44808903122231f46788a131c86204c2fa86070c121cbc7b68b67009a35d409a81c5117222ec4588bdf0336430223bcad9153a29641c783c3078a0bec3378b770b4e164c5b38b85009a12645068a07111a252c4c28911184e3f3418c8dc103e2034c06a89d71722184c2b7841309d211dc4ce841b1f8a416442a84bb0a821ae446144e988a211545ee4499809a2b6454e8a59071e0f0c1e282fb1c86204c266849911f224044888d0b19e213a46ba813701ba275c266860b229e265414888b103360e0a274c175038a22e445d893512de195422a8f3f0c1512661c788131c8637044b4440587860f143f684050932133e3f689f71a0632dc7218f2105f60e3c47a8813220219bc26784e90b3e16ac5b58abd15022d646a091d3105113a626787ed13ee32dc721838f102613346818f2105f623d4880866f15d629a45528ae90b26344c6a0882915d9133e2da85a715d510161c787ed13ee32dc409872f05f6340c47a91010cde38643e3852d0b4e1be43ea8abd15021e048e9882e83c704541c783c103c6133c82684051681133e0f18115071e0f0459d8405880a10b61a68e1e880b078c08a808707023cdc27441e38782078c8b381151ef2078c08a83c121a2133a0f1c087070204544268683071e0f0c1e282fb0cde049c02b81e31c3203846cd8a9d15b223e448089031a1633c45098e43080a17a42fa860916ce2e446ba81bd038a1a8c45c863b0cb624d45c284552219078e0438381022a078c4268683024e015c1c782fb085a2ddc38b8b67009a2724506888d1296309c18c81f101a6035461f4d518ca234ea61fcad9153a29642b6841308f6115c2298bdc93af14fc61f49c9909a1a0c093805716ee1c5c7c988f91a1627241c78813109a1a0c093805716ee1c5c5b3804d15b22a7452c866f170a35444eb442d810e0e0408a866f085a1f1a4e4ce430bd215ac2b3818b01ee03342c5858d1277198469f47c79276440451e87c6885b021c1c0884d0d06049c02b8d8f080b0e3c04383811c86204c2f4872f0859078e08a838f010e0bec1c081e313923e7470c84051f122e8a7cec3c122ce0f0c1e287ed09333e742da84989f3b27dc65b8e430bea0bec1c78d0311ea29a455290d6880b0e3c1e282fb0cde38640708d9b11f224044818c7d1426390c40986070e5e10147b6c84d15b22a7435e846d0a5a166c37c8b850faa14dc3c085591c5e20bc1ff842b0caa3cd420d49c983c604541c783c1010e0e047b689c91e6f0e3c1e187ab05f638646cd8a59153a2b645d189031e6e2134509852d1c86204c2f486070c121d3c34f8fc50c7634ea7b6c1e307823db48b381151ef33de424cc38f07860f1417d87ed13ee27f48809175196e340c4898d611c86204c47a83190bea181c2a7855312da3a4c88284990e3e0e0a7bcc1151b1e0e04043884d0d0614b41c78e43102617a439786a9039e015c2164f6d83c604541c783c5010e0bec1c0866f024e38640708d9b15b6240c02b8a131c86204c2f4872f085a10167b68b6683c704541c780870f560e040f184051102387c2d58f9c9c3f2be48268af291030e3c1e182fb0cde3e742d385931e6e282c47a8fcd17462a445668b6116fe1fb402689f723a632dc4149150880b0e3c1e0866f080a133c8b385ab0b4e164c3f6910114d228945528ae915da27dc8e98cb71a06390c4098f2110523502202c38f05f619bc4408b77157a2a0451e87ed2202474c4fb89f50f8e32dc6818d0b0b36390c4098dc1184e20bc5b58d4103e21012440c38f0cde169c2c9893b16ce2e1402688811206284c4098d511206284c47c8d0b15b22a7452c89d79c8601347bc4881809a2b6454e8a591b823f344eb88811c85275e1c78fcd15b22a7452c896910262206506894b110125a67e68ad9153a296426690e51f8924ee35e838f0f560bec3f6910113ee27f465b8d031ac2390c40988f51b82133470f804d127620bc8ca82fb071e1fb44fb8d030632034c65b8e43102613342f488f513fa3584880856f223e) (ReplayFast.packedGroup 6 0x27d44ff8cb7179a26b440a88111eaa3d3484183950e5e3e9c527874d21f139d601b8017002a004c01a80251cea293c3f689f7196e3cf44085005806200d48028a4f0df63e9c12d872f0eae087c4088a531ce61bba802c2f91442009c3f689f713fa27d467d8cb71a0635845fa8bcd102a20444ca83970e5e1d3439c8db917be435c3ed850d0d5625b4802831b03ea1b1423a8a211436009c22b845317ae031419a84cf221d401635588e3179a0be450d8027017e0c54365841917ae08b44458333057a09aa7d3c037006a1bec3704dcf80ca005c00a801318c3200c4f5491b8bd236821cdc39b10c2246a032ca33146e40ec8038fa7144e005c00a801313b627ac0328c611496324c0e783c1060200cc01883350202050c2cf8a43002e00540098e7d0c9a4012630c3c11442286c01387ef13ee27d44898bcd19ba3c944188c652141019600a8013002e373c4d18c6114960d8c0324c618026005c00a89ef0b5631827d3c017002a004c4f58fa713de435452586231d9d3e9e0098015002e27ac4ed8dcf13460f041808037006a03846498333223a3e9c52787690dc21bec834511d802e005400983c118be00927d3cc81043e288450d8031004e00d40ea81fd03f628ac17a825b0e0e1fc451d89f7084a1aac67d8c6d1a0615642ae86c720ae3b6c7d350d5806e00cc00b8015002639f431f90d4a00f004c00a8017207627ac51b8a331b9e268c88e8a4b234641c480389f122c227bc2cb8ee6a2c318fc1e083011442286c01385eb0a7236bc63a8975179a24a47178839066a17540ed8f4f020e040c8b051a38026005400b903b238627aa803ca3707820c043219006a23b28dc1e08301223a00540098017234625b4483833306ca41a28d1c0150026005c35991518ffe274a88ed11d0a72470a88ec017002a004c4f785a918c140ee51b8a3322a240ec517911d06b6296a88eca332076447451751918c0e204288ecbc507820c0400b801500262f3488e8332a07719bc00b8015002640ec4ed838f07820c045108a1b004e21dc3f789f7196e340c4898e431f9220c473e8c6522063c84266918b9a22453a81dc38f07820c0400b8015002640ec2ce85a90b6e290c51f899717cf042c0708be6a0770c3400b801500260d944c78171060232c41c780370066005c00a8013207615b44f75151946e005c00a80131496462c4d1800922a20d9452d518b946e28cc1e083011442286c0198017002a009c009803506b60c9c4ed83890fde27dc4fa8cb712262f3440a91691f920df47a68c650666180c6dc82bb126945fe1ed8326a2fb1ce443b517587f612828b9c90f066d459e3568bb297c3042c5f08e1aa1ab43544c447c78a721f1a8a8c66f1b1e454286fc64521bd4566087857ea2a3292c00b80150026437472189ef0bd23b3a89ac86112360e623e3c0e10f8d33361148ccd0fd9373e01980351b9d44ae3c186b31c893c961e28f24a23f14e42ab511d86ae41a288dc4c3098a3832889c17b02ee380a65fc78d197d443e1e48bb899af195466b5109826a397c09c510587ea1a9416d850d0f7144061c78876a1f32f7c879cbb921d30f1c7a78830a153288450d8027105a0b1475a90a90cf5435e51080270f0220c441783c712d2349286ac61d0add434624889aea18332dc8588810a16f1f845108a1b004e181c304854d0d8e1b2c3a781f31bb542c6636896d0d7e1552854c19710ad37f60fd8dfca14b07ec6fd509f8eae1b7a740c6ab04523d7c483890b19f633246b08bf50d8e093c23f86ed0e5e0b6c2868e80a12b1abc3588bd699ef07ec67b831a9f2b07ec2128c1f06361f847ca509392fa1572784c7871e11423e22c804d01c214dc47f88f9120235846858c7d19e211f46d285571aea143431d85e9037a1fd635287f50d41286650c8318a0771bdc81d8a4ea10316a4773507d88b224c44ae87669c1714dc0708e0b1c351ebe3d782509c6b14dc71a506d806e00c403a84932126125a834c229131d41661628856a0931bc40849012a08711bc012503b802e005400987050e06263c8748a3aa063109c20f8bd4a02b38bc50350098a6e2f9670d8be51b5d401e00b80150026042c19a890d12ba386c29f9005900226227ffc4670b213fd62c9856a9bdf07f46f74fd78ec61d8403e4fbb84521ad419b810d10b11dfe03c80770efd3ee62c08fad9d521bc27cec459009a1bc46a5cd4b08f93e4e38184969f13116c22e8bba876f0ed41db807c9f0f26fc3784f7992da260a7b6c5391f0d3cfe50688129e6f14dc070897d0ab13ab6296849488d710342354e9b92da241a5f3c33517ce241a654c6ab1ca208a46544e1f8f62314e62987ec9a830aec0ee82669a27084436d4c3f99f6277a5eec9b5111a1b245edc7e3062d2f4e25e84289427468c36349c99596006c00c89e4881325844b685d70bb6102438e865109823fd24dec1f517a526561ca88c38e9e204a338c6b105fa25b2237c7430d561e1c418882f034a230c23786eb1da63a6c4df89c51c7e00bc2648cfb196e33c44f08c1d1026338c3d887b302f60a6443f887b00d636e44ce867111e622644b5893505c61474002803d007600fc728842501d23b5c09a907d153911be3c38831118620bc3558743008211bc277899513c2277c4da8e3f19d632dc60e86c71a6a347c408881307f213240bd829912d2)) (q (ReplayFast.packedGroup 6 0x2f5c43888b900a61fc44ff8cf1027204d40ba8e5ea37309042da89970b4e27bc07085b313b6166c4f885370072028c38087070fe2264c01289f713fa1aac6368d0317ea156420f91af14760be417f885511a2347c62f82c1046146be0fa82fd0635468e0858132a2c31c0c527515181c231e233ec67d184d44760269051215211ea79ec1af024939d63268df298f3109463c8f9494a720f4527c5b30ff92886080834080631164013c4252051005e51086ec802b013479e40138062005c00a8013069e0d0c1a589db0fd627dc6818026946f194c4194027804e293c00b80150026276c35589a3131e429473a89eb10061ffc51b8a53022a3f6273ac027149e005c00a801314161ce473a898ca22b0e5c06e831ea0e314fc8384a2b945626227cac1fb1f2a1f8c60f510f87763f6286bc4190d5e1b2a838c64d0afd41a6438804e9e7b114c23d4a878d561bb252dc5ff1c19295e3989150947714dc4b640758a6e1602039c6b50d6e216201bc197033220ca01ac0e11dcd009e00a8013002e009c52d835b134600dc01a8075150e1bfc4c78171131a01cc36f4075804e41a452d407380e601d440388030ef9288610f8340943708ec1a04027802e005400990d7131e28844d187ed13fa2fd479e91571436295c4fb8885196e00dc01a86df0dba41c439787690df2294c4f58a3b0d66204443b838f0dd61bb43938395072e114c22b84bf004d3cf650d8a5720e21e445294a1b802e005400990d7131e28844d187ed13fa3a443d58037006a1e1c0b8910f14363cf470f510f802e005400990d7131e00dc01a82df1e7a1eca510c3430061286e01883291442286c418899d105e069466a50f98bd2204286bc34b006143560e486a09fc30b044184027910a288450d802710f636e447189531a821cac250885905fe3f8285bc3050a7a25b2858c6ab0d8d42a62728520a1431a04273851ea13f105c5ea5081884a36b43f08558a0e300dc01a909ea0db042c8324db7837a36da834c037006a1bdc36e50058bea2052773c5390bea155a767c63b1b49385e17c83bb17d1222606d88889b9f16642b64d8990f633de466820098c313bc3754a4b83ee4452521c65508aa15f251fc41f10b128ce4198c651a9d28ae40089ea8c7b18f470d497d81c225f46d8406590062632018c017002a004c032803118c121a629c8db10c9a385a204cd89063500ce0708cf68063005400980170066296c519803113de3b3c00a8013002e0d6c4d190811dce16c44cb8a4b0b2e290c32185ad14760be42f48365131e10244d58a0d1fca420c40a8cdd1b920e548544409809a190c0858a211436009c45489091296261409a8fa7066e133c8ad857f08a202fc1108bba8063005400980170066296c1ad89a314660be42048a4f1456265c0708031149621a451d8a3f0c76373c37f898f009a08a46e98101021627c476fc59d0b15374e09a8dd3066d373e434854b002e00d46084a3f90d228ec00b801500260d944c78a3f1966290c6bdc229184b11647834a3f802e005400986f7145f33640124869806e00d437e86dc806300540098017006a01940198a5b06b6268c5158997146610245278037006219bc2ff8a2f13e228fc43489af0dfa168437084970ffa1f2c8364a3f80ca005c00a80130c7e4012434c5ff002a004c00b835b13460be45108a1b004e28fc5e68f4d105e3d3c43489a9196e21e473a486988da152c00b803510d2295c37b8c10947f17fc01b8035140e269c40888690e5e3b7c52b4a2f8c864022515c03306ce296a204c0150026005c0198a5b06b6268c51982f9081226ec4818365131e07ec18d80e120e110260198a5b20e228cc00a8013002e00cc52d835b134610241b28a2a881311bc52b86ab01c20be401b8031002e005400981fb045239446128c1f06361d3c3a6844d135e23fc47c8901111a1c0c5fa8bcd1c5e26b424986ed066642dc29b8d7b0f3642a2019c065006600d42048a2f073a0c9a204ca3300ca005c00a8013147e263c2048a4f1006373c4f5503b8f2e24d279cc99d0a39373e3f689f5179a27f45fa89f7196e0be45108037002e00540138013006a08a419986ef078e274c36f872f0eae20444098025072e0e543c38e1f105e1bcc26289688813005c00a801318c207ec17c836d1442009c3f689f713fa27d45008cfb196e340c6648bcd132a0c6c18b83971aee2f7c6dc887b11de22c449b90070812038406a814f1b9e1f8485286cb0e860ff42148f311e720b92803c3c9066a068c4194d778e9a412c513c4c9102110260fd82f90fda27dc6818317072e0c6c1b688b1200e10242b4c0bb029d10263f689f7196e265401382f91a060c5c1cb8a2110221d3443d889913ea0c6c4ff89ad179a286c2048a4b0ad2039c05c84cf1aed15a667d8568881333ec20485698aa242c2204ca27144200dc0198017002a009c00989ef01ce16ac05f84091312184c2b4500783f60be43f689f71a060c5c00b80150026203c85286ad1ceb201c4e94dcf85f2286c013896d0ce21abc5eb810301aa222251fce750bd23b3c6e78e7500ca005c00a8013147e17d4802c8091311399e1ca8e669f4f0f2408383349c3b38742c04e759b9e01941b68a330062005c00a8013006a39d417a8fa71496213480289af0e0e096c78582d5047d3e9e73a82f91442286c01387ef13ee) (ReplayFast.packedGroup 6 0x2afc29b857d1c4e104c2aa85ff0bd647e656f91f790022b1a8fac64314c6029450f87eb13ee27fc6758cb7135a3ad44088dc921ca33743a7874d0f3a437c42b51f3955e47c6079856aa3df1b2c3f1831a88d712542358496a3db21144268adf08de2b5a8f5c08f11aa08c28f4c2f50fad479e3988726a3cb2cbc7598b50874f06346be802101f10e961d283a700f945e615b9178a3c7204440a8749072636e2824cc211a16464c2be85830f361f842a085432091464e6108d0b232547862cb8566a3bf137c0c7807c9f5315147d4417d8bce20240d3817d02bd3da62ee85d5033a05bc7b451dd8a722eca36bc82b0ade1b5c19351db936a22345ed86caa3b314b42d3869ea3af113422c8b3523ab164c2c44dd78e9a375a8e9c38f072a0f2c48e8db8a3a33f9433c867b0a1e05cc42b51cd9566006c00c801d13d9472642182f50fbd470e3098ff4a21314b442686a8a1a300bc01686ce9faf01ac4ec87529e571b045ed4f0f836a048a77ac7ed1802219a4cbcaa70036007400c8996991332245a44ef3891235f224cc0b3015e1fec12d4013802612623bac0130ee93bae0098fd6808f004c0234d8180263c3a04cc0130131025e0098096808b004c022409b8026026a67cc0131dd501260098048990b004c77a477980261de261ac0131de5278e00989e29827004c6c04bef802633e252bc013190928ee0098c1280fb004c03e476580261d92515cbc71b0d279626e844493b73c044fe49bd93ee33ec85849a3882642c20c0c18102bd263e14382ae82cb0594012834313da25ce4019047131923062128d54848f1934417416580260ebc04b8099108620040b2898906b20d0c4b980770ee21ffc41588c113a6200c2f483f5050e0744157862303de084c4f789930a72091c3568ec892e7004c1a1835702ca210c1d78097013225cc4c7882b19f21da4401821707b20c9c4ccc18507e9263e009834306b225cc0b28843075e025c04c8ef30f920fd4460c80307b11f260c481d082cb0d0c4f6880110860ebc17983f11006004c4c480970092010c4b9898d02ca0c04460872f0ffe33e43b4876f0f921f344e989931042064407a89ef08922fbc86848c1802625cc4158ef313ca1a2e31f8e7c89d30be464844b789ce13a21dbc427083e26f2123c013132601240218413084a26bc296848f0922091c383898e848f264c34589a30b3627c42d389ef0a6e16cc4ed85b5132e249c05187f113ee27f44fa89ff19f631b45fa8d0b048e104c6bc844909ba156470684b901ae037c51d86af0d8e1b2c14d8db912a60edc4f58a57075e20aa1dbc6af0a6e12da123c59b13e216cc4ed85b5132e169c4f789930fe227d468589fd17ea27dc6368cfb13fe1a2c4d18537124e028c12385591c1a035c06f8a2b14761abc36386cb053636e4430895313320edc25bc5f50e7230d422d84a511810ede009872f0bd2026c4b9866f13d6183c2e18a5710561ffc1db84b70a4e138252bc84114ae0092515c6070be628aa51dc039124e028c51d8c4c848f169c4f78993083e109c2cd89f10b66276c2da89970fe227d468589fd17ea33244fb8c6d19f614dc01c89270146091c2ab80d701be28ec35591c501be035c20f84270a6e00e449380a30d5630d4795869b983a27cc34d4f2b81be035c20f84270a6e00e449380a30d8a3cac882c1090cae15fa795d0131772092c14b8bde848f169c4f78993083e109c2cd89f10b66276c2da89970fe227fc67889f51a1627f45fa8cc913ee33ec29b8039124e028c2a9824709163cac3558c352212470c39786c5238a2ee4882822322ae092c3c082db052e1f6c5ef88410c1227aa882c5e90072249c051910510aa1d3c08289eb108236da8e2c22721361bb28e1d1090d5630d401c8927014630744f981f3220a2ee411391b98f3a1bb2884c1090afe06640994db78afe36dc099510590aa2f7c082817502653cae120870c848f004c2cd89f10b66276c2da89970b4e27bc3f889ff19e227f474889f719f601240218039124e028c248850d0a5a009472f89eb0e861ee435587430aa63cac3648105048e04d2795c41f084e1d0c30486c9147707e434dc1f317a91a2e2cd89f10b4e27bc29b85b313b616d44cb8039124e028c0708a3b131e1fbc6ce89f719f631b46818559099244244c9801308da028c49385b5132e16cc4ed859b13e2169c4f78a3b131e1af48dc82fb131a0be44f682ff0fc614dc07087ef13ee31b42ac841313ea342c4fe8bf51d22340c6ce85e90092010c8e184910a5a1a6c34e868b004a397c4f58f2b101e0e241e69104a38700e449380a30df2009461a8787105e1bb4375865708b6404a8dcc53701c236743f789f718da15642648d031c320c6c88981f700d624f484b842aa21314dc2ac81fb235e107c18d831f0fc60bfc88986c910b20a7443d4a3b8b66276c64380131476264c8dc82410b6a265c2d389ef01c216cc4ed859b13e214dc024804308da19bc6368d030ab236c420984c9092214b401287ef01c2249c05189ff19e2397c4f586091e560e54430887b117e21d402991089e57038418f81ef1e5621da72fc8011d42262251dc5b5132e169c4f780e10b66276c2cd89f10a6e397c8e189f718da340c2ac831b0d8628ea8e1c5b30fde276a72fc241190e0bf417f80e10a6e00e4051846d0cde31b42ac8db1083e))) (q (q (ReplayFast.packedGroup 6 0x2b7c4268e6e9c4f36ec01883a915be02d4058809301220254341884b109a2b6c56b8e83069a1a8490a8ab30c762b1c2fa8a63014a024c0488a1f012a0d643f6916f13ee27d417c8cb712c22f3480388151cce17544178e27072e40da6ddc3a915be181c8738811141a281c4bc892907522b7c3038031016a02c40498091012a36ec5618e830b3e1a8431d865b158e14e42ea84bd0aa936ee01883a915be14dc4498abb0b6a36ec74c8682a1cf0ea456f860700621d242658ad7109a1a0c2db859f15b608445614c038c122052449c60708421552108c5371aa90786860842a8063084434181e10a6e2a9c2b983a915be152c53180b5016602c40528a1f21ce2b5c74186a50c7620cc4178781058a1f6c3ee872f00622b6c2de8db318061c1c37c89f713ea2aac5678cfb196e25b468587af1bf63dac7288811220a386c2bf81f3237e023c0828892806307845538a63014a287c2d986f70e0a2aec5678aab0062482622c9049128d47d61dd8e9ca1cf084482cc0b501623a0c69e86a484233a6410887ea9e731e3c74ac3c71061372e070831e842327d468589fd1d2227dc65b87e907522b7c10886070c12078429b8aa70ae6152c3378a63014a287c4268ad71b761ebc2de846d1b961e3c8828bb9126a2f7c4b1874b1e72204c14a87b89b9727f474889f7196e0ea456f866f105e195c6e58e798e96204c14a87b29b9727f47488a63014a287c0358bdf12d62ee479c91790f6d30c627990e68f5f342c61843ff841a0c9a108ce7904221fac74c421183c214dc55383a915be029450f89f713fa31b465b8cc91ac22fd42ab85551b62205440880df0826132c557829d0e5e1d0c0358acf127a1b7c0f7821115560ffc22c804d0f5e11f21ffc42b07fe0fe474a46cf88261b620f0c0b501622b0c74181e115b616748fa86a1108e486a16ecd291dcd078655381e1159e321c65b8c6d19f63a0c1d48adf016a02cc05886cf15760b74397874315ae213435290250fb51b3e1d48adf1d062b0c0588093012202542cd9109242a2b5c5638743240d0b762128dad2102204c40886cf0d5e1ac430382991b9507865538e8315860ea456f8a63016a02c405280930122287c04a81e10b361a8431d865b158e17d429c87ef1b3a27dc06f8c6d196e25842aa9005102234c42ea882f106612f482c41e1954e482416e884d15ae2aec0f083a915be1fbc4fe8e9113ee32dc0488093012a2b1c53180a5143e270443b881102f6181c4048805156e2b4c1c887851be62f7c41884e7083507861d48adf0a7217d43f78d9d13ee27f44fa80e118da32dc6648aaf0aaa401440884130842105c14e86df1b9607bc1088aab009a09340f081df1c5d48267418ac307522b7c53180b5016202940498091143e025434186a50b3618ec32d8abb158e17d429c87ef1b3a27dc06f8c6d196e25842aa9005102234c42ea882f1066108482cc29d033a13b482c49c18e66270216ec72f1d062b0c1d48adf016a02c40498091012a0b7490486a485bb0b7473c521790122b1a904c65b0fe62b1c6fad20913ed0b7639782dd19b12f664028ac685bb1fac4fe8e9109ce27dc65b83a915be19bc40886090bea181c5ec82dc89cf139c27987b097b3069462f42dd94c6029450f8659133e26945ef886305ba1e3c3d943a9908a2f6456d921d0e5e1a0c6fa8acf07522b0c2c9859b157e2aec21287f113ee33ec36787ff028137d690e80b50162485c352863b1be90ea605a80b1242e1a9404a80910ae60ea2910c78f1771487e3558daca43b485c05a80b10d4a18ec0598ebb016a02c490b86a5243718ec72052198d661ca290ac0b50162485435052178c2e18c290ac65b1b762b0a674ce1901c233a2909c1bf0cf548461298340a41f1ce4364520d8e9a2042447ca1f014a21ec531888f044621624a6cd03196e0e5c4a6831e911f298c0528a1f10f636e442c88e305fa09ac4474bb78fd617fc5db51aba356147a905c9650a3d365e3a18d969d5f17fc3998eaea41332dc903c5f51021481629b8e88a4073bc42ff89df240332dc73b51ff8a3610943d88c3f0d8d47f62ff8d98a3f7034c09c51f58b3a1a0a600cc011b5947ce18090eca3db25b48cbc90717d521be114886e9fc30bf48cb4e27878e1e3c41b4dbb816a02bc7f087eb13fa27d45fa8d0b1c4e3a1c55d8dbb157e14dc2be844d092a1be47204e879a16298c05a80b3014a287c22c8da50b06464c3f085430a821e043c387910f3620cc3788ad715a606843ab90131d0e1f62713cacf23e647b42f4881f159647d456f4dbb8ae636ec37c843f15ae389c3c391929fc31fac4fa8c210c862b2c0488093012a193456380b10c7602d43508613157e14dc30b8adf0bd2195432b8a63014a287c3f58d5513ee104c6368cb71c4e155c408881502ee132c14e8bdf17721e747f086f2a3e72b3c8f68acb0c862b3c8f68acb0fd627d468589f718da33ec8fe8aa723f61aac4b886cb23e607ec1b18aaaa3db47b434151fd959e1fac4fa8d0b13ee31b456591fb12e21fac4ff89ad13ee33ec67586ab14c602940498091143e025436386cb053647f4563880115be37242378eb50e9a439466e879d00d62f7c4b58bb9034200dc77d851f0cfd47f63f589f51a1627dc3558a63014a287c29f8cd120e221944b6857d058a042408281d91f1147ee0498091012a) (ReplayFast.packedGroup 6 0x27845618d09929646248f04ca982822b3c05a80b30126025442487df0fba1d5c3d44a058d5647f2500c743195122560188bb71595223e17c833690b7041c09b43a994c6029450f810702062eea0e1c6b103aa1b220a0c095012602440a0916f00620ea40048ab710a6216c50289f719f602540498091028245bc1d48aab1ca207ec62684cb0d56070c5538031159627fc4d689fd17ea32dc53180a5143e3d544ca846f0ce225b46dc806b05fe2f5c4b583f921ae1bac3cd90330a3e06fc324867e90b728144fb8cfb012a024c048814122de0ea45558e5103f6313426589fd19922fd40e18aa70d56471401880091a0628043f283fd062e0c6c1c4829d01ba0354447885b0e722b7a1d4c3a91b89126631f91f68753126456d83a9140a27dc04a8093012205048b782fb0d5625b40188acb13ea22540e18aa71a0637047928bcd1226298c05283c11cfa2f0419a8f5f0c7e3d3c3c88dc317720ff467088e518ae066c6a38384912b00c46608aca875300c45658ab7198202540498091028245bc0188acb03862a9c50289f7196e200c56f89951eaa27d45e680a5143e22543a68bdf07523712461c79d10620b0454343a994c602941d4489580622b2c7aa8a63014a287c408860306962f7c55983a985f23e9c87941c3812a024c048814122de22541d488c3157e049c50289ff135a27d45e689f71a0633ec0188acb14c6029450f834d15663d341b18aab03f60c6c07180db0aa225b485c889f1176044c0e184cf1a122ee2461c2f91d310ea655f8a0513ea342c04a8093012205048b780311596190c29b906519ba20bc3d788c3065a068416282fb0751230e29b8f6f140922560188acb11861664561864309322b6c50289f51a1616bc55d86730a96049c4ff89ad179a27dc6818095012602440a0916f14c6029450f8363069a2aac55981fb05f213a418d8177226e039c44a889717ae088419983c7079244c2461ca0513ee340c04a8093012205048b78e83069a2acc17c8363236a2aaa0a0c49915b60504643481f8722230a0a0c0910126025440f8adf00622b2c69e85ef158e201440f8adf15a61ce43568d37157e34f42f48cfb09322b6c6fd86c7028225c24d1c9a30acd34f665b881f15be00c456588110e9a1d3c50289f513fe2f344d6908306862acc6d98d3d156d36ce0188acb1e9a298c0528a1f22d22f041808db91e9e24d269bc49915b6207c56f8d370fde27dc65b8d3c9a6f00c440f8adf159617fc55b80311596298c05280930122287c04a8a0513ee27fc65b89ad1b4645a4569913b17b318fc5ec4a05893236ca40fc0b301620ebc40f83f510860d0c56b8ab310061ffc55b900315a5207e40e83af103e0f8c41549c18fd6398c4fb49bd937a1faa40ec803103a38ea42dc81f0e5e20ac3ff884310b62b4a437cd37066d12664e08abb10de2afc74186bd00622b2c049809100de02540388e711586190c22c8a050b622a9c715801f004211142b780ef093245ba715c35b0b6239c40488ac300622b2c3218abb08b22a9c04a8e83012601bc036807122de03dc2b784450046126610d834f01262acc11f8f07093238aa78cc2f917d528164e086bd10de2afc741806d00e228142b58ec186ce0d6c07b4a0580422812738ce8300da01c460b91e106ce0d6c2228dbf804203da4e0c86f157e3a0c4e08ad708de1e1c56f883f1d4a0d3c6df9027182e47847388481185936fe0188dbf159527064248ee51d8121be4e08093012202541ad834f06ca0d9c8b78ab315562a9c17c81fb10de38e46118a8693831aac0188acb016a02cc3c0878713822b5c56f88490fb61f74397870323fa2aea767c8050cd13a8e2138d549cdf133426386809c8300c45658093012202544048e2790ca2b1a6dfcac30c8620da69ec0311596024c0488095100e20245698ac70bde368a5f9c7471b7127063c38ad710763a8a3c7c78f0f6d1a0e3978bf28c63201c6df42498bf617e45ef40318d06213456b80b10c6202d40188abf04922b0c2c98d3d0d410926341884d15ae317c0488093012a1a0c713864d158e195c32a884b15b621343f582491d610ea653180a519a909264fe8e9113ee32dc1d48adf15ae298c0528a1f0786431c49a91e3049205ec4e088129c4f1a0c4268e409b77007c0af46838c6200c455f83a915be02d405980b10d061a942d4863b15b6416456b87eb13ee32dc41788330f020eec3ed83f50e5e3c62318c031157e184c31840319b7600c405a80b10126024404a85370a722b0c7418ac70b3e196c3504dbb8062389c2db8adb0fd627dc63680311c4e16dc56d859f15860ea456f87eb13ea1ebc4fb8cb71b7639bc2f486091d9e40dc56b51bf9066439e0d0857ea06f298c05280930122287c04a834d06b22acc8b78ef71e72399c42b4ecf8062389c2db8adb0b6a2aec3f589f51a16167c561854b016a213476789f89cdf00c471385b715b6167c56183a915be39bc32a8657206e2b5c42687eb016a02cc05889f7196e204440a872f07121f6c8fa83f4a06f00c42db8adb0b3e2b0c6dd83a915be298c0528a1f0fd627dc65b8811102a0a748898db9126a3ce474cc34d156539be1d48adf0062389c2cf8ac30b6e2b6c6dd8a63014a287c7378ad70fd6335c4fb89f5196e342c4088815105e20cc2bf829d22261e3c0d088569cdf00c42db8adb0752)) (q (ReplayFast.packedGroup 6 0x24c048806f22de22542ff872f0fd627dc6368d0306962acc17c81e706c62a9a0f3c09501260244037916f02822b3c0708e390aba07bc20986e0816b079c05a8adf00622b2c44a872f025e2afc2ff809501260244037916f02822b3c36d86d903de104c33e8ab70fda27dc63685550a72485a097c06d157605046998ace816b09044018ab700de1fa4018812e816702d405983a910861f7a0f3c06f04821fa40368abb02822b3c01886f915ae04bc55b885309323a5a037c35b00de0504567806d15761be43808aab15b60244049809500622b2c56b878710ca2b1c75e8ccd1bc101be0378ada82d33a0c0368abb028243ec567406f82822b3c0378d1315560d0c55987f113fa27d45fa8bcd04521bbc5698807156e01c61e08f5e80df01bc03883a903ce20743be40a58752079c56b8ddd15a501b6036846d02822b3c0378071014a09fc22183210752079c368877d15a620fc813816915850c860528141159e02d405983210dee21243ef4321814a00c456580930122025456b832115a61e1424c8adf107e3a944008ac70c7e20d224cc73311290c8604a809315ae1e1c0188acb01222014713427f864201b40528093012a1264424883f15ae2b7c44a873304fe2b4a24cc0a500da024c04a849913b609fe3d3840f0046024c037827f0e59276e0188acb014a126456b851b00da104c4ed847f06ce0d947558aa693b72b4c0188acb15ae252c4f08ca91de22b7a24cc141159e02d40598c70814b126455789db15ae029442188031c75029656d80311596298c05280930122287c04a8adf112a1fac4fb8cb717b22b4c39f87410f2220c441786470c7e2b1c4048ab7195f45a47e24bd995b600c456587eb13fe26b44fb8cb7112a298c05280930122287c04a8bd9105e1e744028ac70bde205433d829d006e47425ecc0311596024c048809517b1277631f85ef0cf1276e69b8ada89332b6c24c89db195e277456b4caf95be02d40598093012a210c74687da93bb1e1c0188acb0126024404a886523f1276e0188acb0e5e0ea40f38ad715a6146c3f5878513b51e3e06a831a893300c45658adb112a298c0528a1f0fd627dc4fe8ceb196e3a447aa849915ae146c3a4874b197e38ac6dc8649126a18c68bc878e89331264186803100122adc3188e40893300c456588950e5e050456780b50166024c04880950df61f643c088651d6e2b1a036c141159e01b436c8321875201bc03881e70efa2b4c56b80311596024c0488095093105a656b80311bba2b2a057c51b0f0639b46c3406d82822b3c0368ac3015e2b6c37b86ff15ae05a4555427f900e09fa0b4c45900622b2c28d8a63014a287c32187872326269c4ee894702d219fc3db87b108fa11d416f82e1099601345ef9131032e20da0f3c141159e1cbc3af8dea815f00c4565806d1586050456787eb13fa27d45fa86431d0d01b60578ad702822b3c37b86fb155601b4557835902822b3c1d486df03de2b6c553804d193a08a46f0406d815e2b5c1d48141159e1bdc37d832115660c340368adb0fe227fc6788aab08da0504567806f012a1b7c10a802303ce119c657811906821644700c3bb192932be55f803108da2a9c2e080e1009a395a036ce8302822b3c037806d0dbe159c2b782150b322fc600f80f6864305045678ad70dee2b6c3f889f71a060ea474182f906422afc36f8bf10add0c860a08acf15ae1bdc56d87f113ea2f3437d8aab04520be419b8333034227dc65b803115960c8456f85ff00622b2c56d8adf112a0ca41868a63014a287c1e38f55102a0a74794812706d50c86421832087530504567872f0ed237aa057ce8302822b3c69b8adb0dfe478455580af13c20d6c7048229012a024c048916f05f200c4565851b02822b3c1d4872f112a2b7c3af8e0115a50ea604a8093012245bc55f8141159e1b7c0f78e7101fb01346578e3881631e2c84540af9a6e2b6c0a08acf0dfe3a0c8f0835b12122aac23680b1015e024c048806d012a45bc70482f904520ea419b8aa7020216940a180fd0b1a00842334d3799ce34da6f5c89515bd34de69b80311596146c0498091012a37ac56f87330e921d2c5698805158e18fc715c031159632fc4d58a63014a287c75a867f105e2f7c01b92209bd71ffc654c0311596024c048809515a6126624c8df2912b32a444a835b15b532a67158979141a32a455f80311bd538ae7158ab7012a024c048916f19522afc74c80e11dce485a74cc89515b639c61b38aa69c57225456d8095012602448b78ca9157e00c456585ff071e0bec40c8a0d111a0c640708aa706d2002244acca9112a2afa50cc38f143132a66548e2b1cc70d9456d4e2b80622b2c0498091012a38ac8b787ef13ee32dc7998ac71b8a3ac2715c357195137161c78812995332a456d8aab0fd600c456580a50126024450f809513ee27f465b8bf51026204430186050bde2b1c4048805156e2b4c37783910d661e4411386eb105e25a44184dc38de636ce17c8d3da2e6271a69bc0311596146c69b4ca995560d9c5538141159e30f455d80311596024c048809519521bdc56b851b06b60d3c8b78ab3075234de4f08fda875308a417c80311596146c02688db1212252c127824d066e414423e82df03e20fe422b83a899532aac6548ad70f0e00c45658141159e30f455d851b06ce2a9c74187b11b92) (ReplayFast.packedGroup 6 0x2c9c0fd8b0ea4b70f8c1ef87daa4b33f645d552579fb22ea292acfaf1061494e7e588311f5e315c89952519be22ea2927cba9151e2e8a926d23f175d492e66c8acf94e62e9c5d08b83247a2b3a682cba515422b7458a8b43165a0be46825249974e491e3c88836a48b2e1c3218b9ca48711bc91ad23516fd49065c18643173148fe5c38cdb173948f622c8b64a47737c45cf4fcb8d563f2a91ccdf117553abe7578bac94ef29dc917cbaf170e2eac6ee8b9c94ef48bc91c883119ba29da757cba916ee3abc5cd523996ea2eb45cc85ff1aa948de5c28643173548d63218b94a46717fc5ca52318d5a315a433cb7f1706219c5c0522f96fa2dac5c18eaf170148b65988b3f167a3bc459c4d938bfe364a915c2f9225548a63099001909a4762440c8811c5e0f1c8005227977a0cca821d0431325489622c853708ea253c49843b980f201ec1dc4def909a37ba911cbc7150d48861de83bf1771487639987830d661bac3948885137d1e5611387950dd9413e426904ea437135426d86a893b71acc4ed47518ea215ba6b5c52d1ad5485e1848e2e9b9f16648f840f381e6373a7d5c1491f55245e1c78dc5122e0dfa90ac38f1e75389e2ca8e26a41f15b453380f6a3fb1aa43308530a3f314c43545185915e46141a051f785921f6a8fac8cd10f5479e00e8019003627c28f1c87100a542a623d90a908fd477e03e84410acd33ce02687f319e604d264ec04d1939474e2d58e6d0ad5446e29b8ed0a0771e6481d4de5a23637927f7c7911fdd387629b8e1d0fd546ee2fa85da8fa31f443e282aea36b0eb41d5807ca35314e42f58d9ca31303c403e513790923b92898c62513c544be1b28c89966a32245835129841a1b7a879c6e512d9431e4fb8cb7071e0bec8818e42a1171fa44188bc1166a0d2c1a18b07022a2c7a124c9f7196e46cc124908b148f1e34523508b878a431c8dd893523c509268d989f7196e431c4198c650ca624d45dc824923c542262fd8856a0b31acc5c0427b84f6006a11ac2350e251f3e3e786a2a08318ec6f8503d87420e7c03e503785f227a2809c49b10ad3f6e3c18b82806300c48ef40138062004a3bac0310ee93bae0188eea9b0300c46c0401b8062006a00cc03100310076018801c990b00c4642477980621de261ac0311869278e01889e2982700c46094bef80622fba52bc03114ad30660188c18947700c451d40578062015a02cc03100b101f6018807c8ecb00c43b24f91853a44d27c4c53b0a7a2ef27c2c1fd183a0a7418b4f6f8062187c30d807c828f21ec0a388869e7b1ab49074f29806200748444f0798422f346f18ebd8fc60cda75bc22916713ac635186a709ae14c2755c8471dc90e9601883a49d4b1fac4fa8d0b216627fc4d689f7196e31b467586430a6e17fc6e488111aaa155c33d8eb5106620542658129058a0a747c14e998bfe368a74bc031003a44ba746c73319a639da743c58b1d0b03340914d1d9a3a3132287c4570a1e11f2682c2290d5607ec36589b1137630845e6886d12062a1c3788333066e47141258317063613c40d0829502ee24d46824e838d56315a738c56b0ade169c2224e6d80621884312807c9cc700c400d8019003a263272bc9ab0c8637242ff8f4d21ca1e7433c8eb5102a20445dc911b053a2f7a720c031087e446436c86dd14ce137c155807c9c7713fc20884b2955f06bc55747cb8d461f2c3504e2b8e662c9a713c4630b11382e5948b2508de2cb2704c2f51e1537be0e786a68ad3176c2ea819f0ad137ae38387de9bc30c045d94d9980621f5c3ea82f30a5630d452b882a823b047404b4d378e5e14343ea46e98fba1f5c286872f0dd219e2689c5310d3d32ae0e486a299530e0458c4c7180621a3c0e689e30fb530f6063814e97b311346314bd38b3a162256fc4251da52b6e1e0883895af195c41981a10b092b4e22c8acf8f223b4a565c791164d2b0e01887030a5a16cc34f836706ca015c7c98495081a35e255fc4591da52aee58c8301162d2ade80a881094032d4c5a78b0114022cba559cb4f03f62c02537ca6f15fd2abe068815e95572d1c0708ae6954f00c400c801294c732ac5b785f51711287e08b858a93b743b473049778a6e3b443f3845d08b6243c4bb48958a6e1164212851b2251214e018801b003a00644f5483585aa011a40ec1210b15011e01880468f8f1f847c84115861a04520b8c24102e1002618680088f4b0be470547a38e7a37ba319c7a301421e92317c62f00f218ca3d3c53923511b4e1cb91d2822b090408a460b8d5636621dbc02d076d12de0208f88810f0c340434499805a41021d4c03f20250c8617d87c685a702a4742427f8d5a479a0f3c0ad096d05a6020860a8283164c8db412f87f62f4a05ac2911f0902ce06886d2814b104c246409581a23cf2049c03105a5011e00d8046812317fc65d406f842a1b7a036c8af12fd00c604a8093012201bc8b78141159e01b455d80a515b630f455f86fd00622b2c1a7836715662a9c17c80e101662b7c44a85ff0e5e1b6c36c81ef082640f471c40b38166200c55b806f00620e02059ce63014b01b455d8141159e00c456580b515561c040598abf02d204bc0528ac2816702d4555803115960504567806d15761c040f38adf01662b5c04a809301221e1c43291f683cf00c45658141159e01b455d8701012a)))) (q (q (q (ReplayFast.packedGroup 6 0xf9e1f3870124ae4b5494743e78776104c3898a770912121c1f3527d8776104c61984f709a21224380927ca5b31be437d927f109a27e426a8525003a110a96bc34307764b3493992d7028a179c268c4d1081e110a96bd0b525ab4b543f5891796aa2ea45d68b2b05f61ccc48b52d593ee20c448990cd0a024b4e3c38b52a5a3046408f80450b8210342c452cd82be31141a183d307761be437d92cd24fe149442683e10d494b3e55785e6a59b2a9c69f8590a5972e645cb8b390bca2c2a964d1b5064d4b1e5aa8b2b05f60dfa962cb57010e2cb2951cb49010e2c7a935cb671736480c5d650fd88b240a2512d0fd144949a65a8873316a545f69388b491c362b9a622c09f186649aa3dfc59d08cb4a0c2328087168e2d445a28b5324062d32232cb2916362c8c5939203163906c66228a3482bf202440081b124d2024c951815f24d20f4c232863b22fa19743df517d88ca49a48be92bd87764a5a95bcab3163145f61e9917d25791196232834f256e4b0e93492b5186613dc1f3446587a649a41dd8465252d4b064da8e3f0d8e4982232c4650912165c3854ddd96a22d245a68ddd16a54ad695a85e6a54749a4951815f82be0f6295fcba317522ec45b38b8515a71ce456952b9a48e2eaa95ad2850ad54a8e1dd8c9503624a8c1a7884d23b24ae2951d26925460f6405082d725694a8e0d8809307763254951517d87a619942cb801d0032398c429834322de264c79489d3071e45f295ec6652577007400c8cf8a5470d3c93483bb25764a8c2b58489069a16fa951d2850bce30cc207914b013603bc95152bb87a6119424492b986961c42232c58b0b122a9c08f84650091057e700815ea4d3027c934415f83620eec050809d1866179c942856b0912057c95c85a90e154ae661985e7250a15ac95b8c17252d4ade244870a82bf06c404e92850ad6122416482d70142152c1dd84130b864ad433785a90b264a4c26a84450042057c0b3871106ae4ada8a1c9b917da253c4fe87f116ce450c5c252b79f96495c3f589f713fa33ec65b8d6117ea3a4c93092530d8e00b414d9259151e1d345a88b27229e390a95ad04324b54ace1c08b51169e2d5c5aa8b0116321ce46fe526796a22d3c5aa8ef516a5410e24384d50a5d06c640481b0843308641574ea78032009250ad04313d51efe00e801913a637cc01245e5845210b20d8cea7253e12c460d9267036217949508489142a142c2f281b10f7e18ca50ac01d0032285422447bf87b20eec957850b0f7e1a7c958c34325454abe3d4925aa4cf306c93352ad85f64aae22c911aa553210c3ed529d87c64aa2942c0cf250949b61808537225549967e58eaf0fd627dc67d926c9d5f2ddc5d88b850a6e3aba753c09d0776200494e92651d4d4aa61f086a89d4f3254753526d996e217c539926c9d4f4a7c2588c1b0bce4a8424485891066495475392a7a45e11bc920485f974a2eac42f8baea4cb4a7404e8c1b07761c0c932529d89624a7c1dd929d0e1612241f183e10d524a5c78e8832a54b11bc5d6529d85ae0b2404e929f07764a749498c951836179c95092a38e0e49fa932d2652543111c225802114294a7e24384d508954a761ab929985ae1c44243925aa00307bc62b44b18902103422340939012024a104c209055d024e258926900360b3c04990010daa07b26bdcb1116ca2cfc57b8d7b17054a3e5b48bab170e28ac5d75269837206c494c85e6a003201404e90010962007c61992690912380494785e6a4d312c4619809d0046007c9348444a49329cc9248ba4a0032024800529b84f207b2924cbab0e622eba800c4b124921b548009299900a30ca94bc83310621e1c920529596aa2d1c70c8ae6a52305c4595524989624a4401184130892306c93580792002007c0af85e7100a18ec1dd92950e063364924529583de494a949c84d0fb54a46011844708861b542689001a00249ae0dc81b10bcd400600d8093059e07b2258c809096249ac21f8805013e02841ec83bb20014a3e942856aa0030d0c800865d069649fa800c34306960d3c800528da5060e04945cb4f08de2d4a800c70d0e0e400493f528582fe057a935c09f101202841ec83bb24d60d0c94286650cba201494592898dee1bfc944528ba5021bec93f5285900a027c05083d9003e4a141a79280a5130e045a48b4d19b62d4a943cb1f1646336c594528587761bec93f8525109a1a940be83e50a061f6a941c38116ad4a061a58712a4ff0e04937cfd916a149ae04f88090046007c1dd844500f213440af92648a030bec6a644b19012028404f80230776104c93586d524de12a427f84b109ee14043da844309121c0437c83d906861624400927d94ee0f9e34f83e70d4149ee17d901ca4f31acc37652778d66333275bceb7161549be935880924de1bdc7009276a4df2024935809f01420f6436a83bb082649bc93b86650cba201411a87010686200453bca77070249c65a48537168d08d60118443046a49c293bc09f0046007c40285e70c66057c03c84430902121c28552758046007c2f3815f00f2110c939c48909021622938c1ed00f60a0a937c80924d6008c37c8443013e007c934526d8d8e2044919d23316e149ae404809f1836007c011844924d301e40af92678776499664a85e6a4c73f2c92e5261973e2dfc5b0925f88b2318a92ec6cb151e) (ReplayFast.packedGroup 6 0x1e1c3c88ba6a5b71bdc38184449d3f2dc474f8b7ea4b7492462288670d8e496a96cc6fb0e0e111296bcb810c862e5a83cd07916fd4b5621f8712a5a72ea45b38bad170a2ec473b8e731b0d4b363c88b3ca4df2cf43998b3e81272014049526987022d345978b0116322d145a48ae7184b08a43218c249de7157c77943db9c860f6a4f8cdc9169103fe5aa8e431655024e04985df01fd217e30c807c8f7f4af49348810867b1fac93e42cf96f214dc5c341b58cb606ae0c6863881ff06ac36a80930bd20eec20980ff00421034219843910020b3c0da86ff10be0cf49628e55254638344bc8a0d257a49ba19ec7bf0b1106d640086d50bd20eec209885f0e2627c42c8833d036a0d8c09149f1a4ae363c2f089f1257b390c958cb291cee2c9a19ec33d0b2147de93e917f8bc24a8c043821116393c3e5aa8b2b071e47da4c7d2d10b21217e0c6917e859f03fc0498021100206ac21c840d0daa136c2f483bb08261bec37b885f0c32263c8bf82cf0b1216442cf8f0e859f495c6c785e1059e390c957cb1715962f028bfd17f24d70d6407c498f8776217c30c807d0bd2263c349869524d54a965bb8b5517522e1459585371c1a1acc17d90a6a4d70eec74e8722a3ef2ddc5aa8af91656038417d9092931f008c2c483bb24ae363c4f8881507120bcc1e9898e93e32de41088b8690bf18e493f818d831a217a07fc1ab0daa024c2f480ff0c2610fc2b2855f0c3a47dc4f8926b24a645fc2338589251149ae21f83431e0b1bfc1c08b5116ae2d345a98b451e0a39da4f8c61d0c26157c21f85e907761c4c4f8925308ce162494b5253813e4a924f8c34513e243328fbc09301fe15940d586130daa0eec37d917f24fd43365d48bb117362d9c5d692151e0b3c1477850019692042c57340ff83561b540498d7d1de6120424387010df2200407f4e83870217865a392711aa903fe26d80ff0bc2063431c863387c20f8c35345e18b1245fc93640ff8bc206341a1834d01fd178631983d307aa178272acb47010e2c724f8d0b50fd627dc4188cb7219a390c96945e18bc245fc2858e63010e45ba42fc18f064d1f46180912a835720140d543db973a2e1c6ad8b4287b30e045a78b55256e3a0a167cb5716862ec485f8b14835706ac2ef809285930b5c8fb41ab812606ac30e86130bd20eec20982cf05921c241ad83d885930b3c164809309b640d40d5855f0b1218747b786130bd20eec209844500460f6c42f43dd86a61c3a1edc2870e0a0bcc1ad83db04310f661c08b51169e2d5c39c8e54859f024c26d90350356157c2c4861307764a5c0d582cf090e024c30982c907ba0f6404f92ae87bb0eec95842cf8126136c0d584130c3a184c1648f6f0bd20eec2228023050e0b3c29a87d324ae494c3f581ef13ee0abc65b83891fb220545d542cf850e1c2c1dd82f31d3a1f42164c09309b640d40d5855f0b1218747b786130bd20eec20980a105ae0b3c164904307ba10c43e8885f10921c8a3e8c3bb0e16494c39181ef24d50f7604981ab0c26028482184db206a157c2c48f6f0c3a17a4209844507ba1c0c95e43dd859e0b5c7e583bb13e21c8c92b925507ba40043e852a581420f6294ecfcb13e34a74643924913e14a765d18bb11b2e2eb20d5c80103554a6617992a8a4b72dc474fc211174531164dc8bed18fa27f43f58b771c1a2e120d5c3bb192a06aa42fd25b245d06ae209809309b6306c258929f1af2112c24485e90b12217c62287030c664a64285922f003a06ac74f4c458b1217a487e83bb188a496e9248e54988b0eec74e925a90bf024c26d844b082617a47e58c450e061c2494c885f136230841e9928ea53349241dd8e559f963952622c09309b6112c24484b10b12104c2f48c4521fb2de45c38211176131160498fcb082617a41dd8c45249239564088a0d136a1b1c92a4c458126136c2258707253127c667d8cb71022217a049c80501250e961d283268cd72e8c9528bb082bf315c5a78e7d1675024e4048092827b27bc4f889d307ce26ba049c801188a057c36a8093027a10e421f844121fa1bdc1a783d901420264619853108ce395496692d50cd616a494e52d5982e165c066858ca59b4ad44b792c38b524a2290acb5517522ec45d69215165543f687e83bb252320c47ec8787174d43f60af813d0daa0eec37d90fd192a4a4272ad1b51ca94a4662283d9014230cc1dd92b50bce158c0a2917f24b143f61dd8c9521f949ae1ee82aea1fb057c37d813d087e0eec20992cd068649fc96185ab1c0130e65d48b6716262e1457c86b30f22116461c4e01a4ae1fac4fe8d611fb229de5b18b0f170243f457a413d82be1b5453b813d0dee1bfc37e8e0124d54a3e5d58b431d662c52935cc4507b2028469f8c330bce4a148bf926b24db4a3c9368b1ea51f3b640438b5124e22cbc580912b16a549b65948b19162e2c9c58e926d15f949ae2c885890b4a02ca7f7cb77175249ac5d8413d82be29dc700813c87cf14dc7f7413d988a0f640508c330daa0eec2f38145250a45fc94883e7251e1c0469f85910b1204f4059528f8e26120494752919866179c0a286fb24b3495c3f689f713fa244c5fa883115963b648f28d4d24b147968f28b00a51f16442c480b30b3e49fa53bc34f14ed49f65aa9291162529de70083d3188a057c1dd834325ae4b6493e85e7028a)) (q (ReplayFast.packedGroup 6 0x2d4c0438b28847b2d440438b2682bb057438940d181a20112102ce2b1651069e72a92c523ee0e042ff8b4c82bb20140098413087e1c041a18e55258a49f495182110bfe4b74417863b040a0e045a6411b900a004c36a80930826027c04e8c331bba046c37c86fb08ce326c0ae8441050608f40d392e70fd627f46b08bf523ca0e041ac8a7721171bbc3c88eb7105e190c84541a78cbe21340e481a70d4646d42d5836aa64f316c8f24283813e30cc37d86f91bba024c2098341043e0d341414c3996a22d347028b48850730e43f989fd1ac22fd43778a7682bb027c6198ddd08ce326c04e8413088601ec26a8283264e08f40f6809702ba179c31d92e7259b1fac4fe8bf523ca39f4966882ea64f35fc1a6834318720e04741931796ae2d342ff8b469aff21346c9411b900a027c6198ddd0026024c08d843f1afe119c96ad211193643569738eafa5ba4c5c3f589fd17ea2f045a88b45264e2d4a6eec1b71bb935fe402809300264b5408d42538c862cd208dc09f1866027436a8413023635fc3808467088601ec141825321aa4b747579297262e0f044f842538cbe179c0ae8253012d435633385911bbb06bc2f34d7f9afe1c4a6c9c65f266a179a6bfc11b013e30cc04e86d50912121c21e823d21aa213c99481a7053f18ec11acddd105d069e2f38d7f02ba069c03e809707ea0a7c0f6411b813a1b546c98701046a025c08d92109b271c4c244848721aa0d0c72a92c524fa0e045a88b4d1b262d4a4f8c9f116994cc60439330a66b069c352425984b20fd2999c38f26632f0458b51d381e2474a997c2e9055d4cb65a6864316914cae790914ea6530e2421f8701087a46d472a838124fa4b140488b4ca1ab197c86a53279b0e2d22992c37d033a0542991cb451d1e2d32990cb1b1d1e2c8a98fd12b15c14c763db82970f614c6e1c1837f057a09a298cc4590de54c5e5988b3f167a28ac59a5315988628b2989d19313e94c467788b52a61f11646f1530d9b4a2cc2985c489090e1a82984c4590d660c04768499983162662983c0e11ac54c167cf8ac8a6072df42ff8b6a802720040095295a52a2c620ffd1f503fd4c066b181791aa94bf61808b40a2fb45f459752f7819a011254bc833152e0f045a88df316a5004e4028012a53b2dc4752d2fd16f1395e5a78bc1167537763c38b3f1cfa2d4a60dc319165111265c38b79165a332c57d43f396a6390c59440f78ac23712009c0f70126104c97b929d00261c2c119d2fb040b121c24483f2802711243858489090210ec2b58c1b0b1230b433386651d760334009823306963a14078807d040a09b40f64c1ba52e37741e0834b249e12c659d846f167d11262238489089201e42588c1b08263a9497d8489253e0fce72b83f30d414bf62378b749d4b3a9497dc63b0487336412152f98c764b92917cb9508de2e62752c5890bce4a5c9178eaf1bba2abc1e083c5242228c45588a75166a2ccc7528b38a53b17a494e52f78e1a03de40280f6a5df072488452ed871e0e0a75dc58d019a33e255dd285064d2a0e5c38da516d10a1676c8aba81ef200407b415f87822cca07bc15f01ee0a14244848725c218ec426910907e23aea142c15f01ee18ec0498413088a01ec14292e4906f493c41b42858cb6197432f87110c76484455382eb046e0d44541801f050a393c16c40f782be18ec049841301ee1c1c97692e4a5d70f0459e52e98fd6358c4fb853719f62dfc5c38a8f170103de31d8413088a111c03c84b90e2203dc972d2e70fd627dc67d92ff0aee20ca07bd21106a218ec96c85870bbe03dc2b552d9a57e3f2c3f589f713fa33ac67d8d611d2620cc4178faf18ae1b1c016829b14d62a3c54a8b5117022e5c8728eb51f8903de33284670b1a047c1a280f6a49f2d5c1e08b428aef4bc41e092f682bf104c2bb84db1de635e42b292e1206a4b642c48fcb25664b240f7834325ce315c91a815e8aef024c2098577109a395c8a58445088e4b942f38079097213540a28aaf25d64ba42d592ef249e26c44dc8bed179a24444a789fd141e3a4c3f58a5916aa4bd45a052ef96ae2ec45a18b8715f62f3e18083c10fd62f3c5f5524fa49e1fac4fb89fd13ea27fc65b89131ac22f346788e9325f1395e24484870d3d15de20992ef1cae1c1c9398fcb25ce1fac4fb89fd13ea33ec5fa8bcd23ca4a3c9788301078239f47f3896d0aee322272bd2ef1cae104c8a584450bce1c4497392fb0fd627dc4fe89f513fe33ec65b89131ac22fd45e68cf11d264bfc97892fd0b3249845478b511702356c5cb52fd828a4bf297fcb5717563ae45a152fd89724be651292f8a5f74b9c7e585e700f22abc03d856b256a162c067809d012e1fac14189fd17ea498462b81ef04a7094c0f652f9a5e24bd497bd2f3169d4bc69788b3aa5eb0c041e08eff17823f9c8038fc918ca0e4c7a7803d10ad4bce5478b50a5e32cf47a88a8aa5df4b9438392ed86864aca72bc413088e1c1c93992b306864b9c3f589f713fa33ac67d8c6d196e2fd49478e57005a29349188a509caf4bb45478acd15222cec5b88b7f1cae2e52976cad1152a2cf45c08b731cae2e5a975c5e70d42069c95a52e98b2633fa972d14b088a179c03c92e4a5cf2d545a083c124ad4b9655792110e214b8e0fd8b2ca5c3184c6bc52df97462dc45bf92330421024e4048092a5bb) (ReplayFast.packedGroup 6 0x48264428728a3a320241ed517f95a22a545b18a5115ea2c3c9048a76a2972ec45c38bab16d21fac359933ca1bf17fc5b94bb5976a2a3a847d08f0d96315c6228b77176217fc5cd508fa5be2e9278dc8c310ad2f665d192e916e1296e94d801a8ccf3fbc92683e70fd649044fb8c6d196e3cec52d43db90020f6a223cddd02490f6e5ec8013088e0fcc1ed87030e0a4b6c8a584db06b61fec2b5834f06ce199c9344f059f5e395a567d24d159e490c9254f03810e2c925ecc013088e16a41f992e108260f6c38292db108e135434f86a90c7620141ad834f07e24a4c3c08837107215dc4d889bb1842240c8f283c114dd0f6e00983f307b60d9438743db80260fcc3848bd907b5111e5ec801307e6111c384870307b70d3c99c8e5d07b53bce59d8e8f878249522f1c63b0b83201412143f39002004c2e083f306b6178a72ec0871652411c58b4c8f8f0e1bca2f1c6130dee17a437e88051e090fce2e080130dfa1bdc5ec8805191e15ac1a78e5d0bc6199c07892fb07e5199e84886670bcd3976647856b0dee4a24425836721224bec27bc5e70d3e13dc6194dcf95fa26dc58b4c8f8b2e4b0a2f1cc8f0bc625ba5ecc35b0025199e33386651d0a119c2c647b58a62027c27d92b48b83004c37e86ff0dee1b543da8d7d09a201e4402835b069e11942e086ff0dee49b2500d08f071e366a2e0c59d0cb60fce967858a87b7280458c415d9af62ca209ed303170d03e65d785ff1731005e193836101f1004e40080171de6136c00986d5082604f437c86fb1afa1594309815d16aa4b241c0415d8bd23dbc309815d25920e043f689fd17ea20142ef8b51036b2f642c4415d85121fac4fb89fd13fe32dc6b089ad1d264b241c08a3514f22d145ab8b4d169220546e48cdd0c861e7486f91d0827b005c009813d02ba35f4309871306ae2014866415d975a1e1c5aa870124fa0d0c99b413d802e3bcc2f480130126104c0ae8d7d0e26187c7b7861304820a24427813d05de06d41c48cbb16ae2a8456e8baf173a2da43c38e5d0a36191c32487eb13fa3a443db91b31e0506d612c836303a23c6c04f8d7108ce163a09ec7eb13ee27f41ab8cb71ac2046c40a83f3027a0d2c5a483db163d057677984db0bd21b542098481087e1c040ae81b50b1218ec32d838109ff33645a941b5836a49ca0aed17f0bc20d0c96480d30fd627dc636855d16ea411c599413da6420e3c991411b970e2ebc5ce8e8f16d1005e40080130daa201408d815d0df21bec00b813d25ce170427f8dcf25eb0e0499387ec9b9f170493f87910882373c3f5882f13fa18ec5fa8c6318324b242268e850b1d17062e092e723af1fac4fe8bf523ca49fc3c886ef178220bc1298eb68b834b9c3f689fd17ea47942e0927ea117042c7f345c18fd627f45fa8c631fb21e441e0882f166218ec8eb413d802e004c0ae86fb0df2201409e92e70826134422180790972422c966863b0fe227f45fa91e50b820e0293fcb51161e45c459e508b8cb6179c0a28aaf19fe16442cf844d21162d545d48b1316821e4435983c106023ba2845c7f113ee27f44fa89ff196e244c6b08bf5179a33c474991e5251e289497a8c63167904f6009815d002e1bec4028413134204f43f589f713fa31b45fa8a5b211647924d0cb5517522c4c5bb8b41170a0c0475986b30a6e43b200bc01302ba1bec37c811b100a024c1948017134213fc1a1838124fe29e455a8b5516a22c045a687910d661fb441789fd034a191c5fa879519a926864d0863b0cb649d61a18e01870237c45a849a1888601e426892750bce2abc2c8834108ce028411d40178026057437d86f9100a005c4d0834307022d545a88b45169a2d243f584590c861e4498949a18df60d0c8fb84130df21bec2e1834306522134337854b0fd627f46b08bf51d264cfc4918e01106616ac0e7863b0d45248e3c886b318c61bbc4178041058213bc0d2887d1342248c32c83cb19322c0c08a8b1aa67f1fac4fe8d611d2627dc6818cb714a22d445d58b81161e2d8c5938fcd08b244047218475098e4caa99ec79118b6326292bc5ab23e1005e009815d0df22014049841309a2110c03c813d07ce18ec91b85e70fd62abc4fb89fd18da2fd400b8a5a87cf495c3f58ba916ce2ddc1f38b84a4af27dc636882f0f22296e5d58b81172e296c5b9413d8026057437c844309aa046c402884d13f218ec32e813ca3ef2d5448bcb1324ae0454595413d827a0bb4119ce4f252504f600d80190279005e3c886b3002d057608d88050026024c0ae823323ee245c27f933d219a48b691687eaa6231414233522da5ba27f474892ff106248b41e08b51168a4c445a6533d86ae1c4a99dcc4b20a113fe32d8593256a30cc27f8588a66f2f045a04917a3ee08cc20984d1088601e43898917109e4cdc1dc825906c6074299ccbaf249e317a99bc5c10c762a5a48bc5730b8619bc32d85e7028a2abc1ab8591089a119c27193370fd62d545d88b410782245a99bc9f713fa244c6b08bf51d264b7497f8a971062069432c89a5266e2d4c59f93331dfd4cde6318a9516a246cc43153359e762cfa2e0c4d10bce2abc2c583590b814ca639987b2a503034c19351f7a1aa08ce8fb92e70e024b7411987eb13fa2fd48f292cb105e2f04129415d900a057494091f7a5f649ca0aec34b02b938ae3778b508507))) (q (q (ReplayFast.packedGroup 6 0x1c8c62280931d3a0d0c2bb4093a1fa31149318e9e802f2004049812509b6004c243880907e610cc20680210daa05f40d5880504b20d3c24491b5002d122637f926c84b318640c68aba83571fec2c44093900220241f98433081a008c009817d024a17a40498413100a06ac389825925a643f42f08eaf0fd60d0c4fb8cb7257909662c8858925ba096426d85e90c321a5c34a859f00fa0bbc1ab83f507120d2c4188285249e4a5440a8bc1141a339c5a041ab900a004c40483f308661b540be812501261bec20985e90912008c26d81ab0c3201f44d08389236a199c5068ceb0fd64a924d0c2f3109a0fd41578699050e0b44391448989b610342c485e9082606ac30c86950d26167c4d0807d0e460e248da8781106212245968b57022a2c52244c8151b1e3c3a0d5c4db035612224d0c6190d2e1a543facfdd00f91ed65838b81166a08a493c4667902a43f2332c69907e9177e582822916650f6e5d4821116e5004e00981250c2618740be84db082619942ef903512de201440489a107b5199600981250c2605f426d86f70e061c1481a896f10120d3c1b3835b24d1004e092855f02fa136c00985df206a16222f1c049008a163a009c1250c2618742f484130bbe2014404801308624afc8a587eb13ee27f465b8bf5102249843a6873925ae4b622efc43923a116fe179903d055d121e37b87030895111e5a28b4d1c6a2d1a21ac7f707e9069e2b08f3c83032cac5d88b55071e19920bec5df024b024c8e880210046103c2068125100a20040d385e71012178c21a817d0302121c93984470485121e9508ddd19361c3c9088a97088f4a9c91a418180421b5421984370b7e2aea0bec8090bce05f43fa8bd3090e1354298929f013e028436a86ff030208ec936834106aa111a21ac5e3081e2024010817d081a104c21c843112de10d456785a90f6a1a822f1c40f1012179c37b87030bc64a8494f8bb50dee1c0c3828666976b211c6c945e3881e178c2f34ad38b6247c22f1c36706b642443fd856a834f069c2f14999a49226645d74abb8dfe119253bcfcb258126862188ace93332eac5b48b79174a47fc5ce498fa1be2e5a48acb63161e2e045938b7315ea14dc8a8484fa07a4ba403e468d84de01f21ecc2ed07e9069e09281a710121c141ec4667869e0d6c97f838116a22d145a68b4f25c22d1a1ecc63b06b6201470041a7900247444028093024a202432d87050e061bdc31d802108260f643468667039e0d6c1a781a68ccf00842b581851d810f6642386f707b24a7c3fd86a8834f4bfc14281a687b3211c2d4856b0d521f4c1ec43e795a2453a1ecc9991d81069e7e581a724ba26c44dc8c211c5e253c53b8ad30a6e2c1c7598b34834f2d845b892ab16fd04968e8809308260494402880107b20f9c0d38433086249cc93241a78e160f9c20788010046201440485e7004205f420684130daa10e421b81a70b220966968922d1fdd069e42785bf034e09641c486668b7f46d40c0832702b249aa1f3c021081e05f4985840f100a2024010840d0e260f9c6ee92d487cf1c4c1f385910b12167c4c743e78e260d2c86a43d9a3a2049440088051012024c20983e70b7e1be4939870707b24c8c91b834323ad16fe2078805101200842068915082620042f381450e2216fc6ee8c9b24224afc8a587eb13ee33ec489857706ae3f641428b511a9a2c9a2dfd285254215ac2df85910b32263e1a581228b7f0d8c2df4915881e200401188051012179c20680210daa10e437d8489030202746ee823b19360d048eb89a08303060455d4489881a008c209838116aa4c5c97a898f1d050f9e8e88021081e04940be87cf091204948e88021081e05f41f388051012103404992591bba326c2098d7f09aa24523e7c7cf0d41245638885e71002377490892e7028a35fc8fb850d071246d45da8ce72296450c48a88770aee1404782873916a149662f3880902fa49d21f3d1d1081e049440485e7004205f42068093259a104c04991d10042008c207840d024a20144048433087210dc37d83e71002179c0a2817d0b8649d404e8ddd04760d044d0866f23ee46d492c87ed105a27f46b08bf51d2647945e0892316790f9e2f3817d07ce4b362c88ddd24eb06048fbc84d07ea1f4c35243e78bce0f9c04e8ddd04760d0499789a087cf0604925884d0fa60fd2092c801024a178a119cb770a6e2e12092c80923a204941f38413100a08cc38383d906864be2092d1d11012201411980210126104c32e865f003a0f9c24484870cbe196c32e863b109a0bb488487db039e20d4092834125c90f9e8e88809100a08cc402863b08264c4a119c63b0126104c2198439086e1bec119925124ea4b32119c3e70cbe007431d82ed23ee1a3c11951f78cbe196c31d9321236a47dc997c7eb105e27d4685879125c54c9e599847115d54c8e1a192e4a643213432e83f505da0072989c71106964b928ffc6ad0f0a47fa981cb1d03f62c12971d2e316c54ba6137932e846f08dc16c4ad396f22dac5698b58a5c72dcc89e8b80a5c31ce45024bb5964a2cb45da8b26a5bf13ec28487daa59f2dfc5d08cdb1729495692a8b80a5872cf45c087a515e94ad63c88b0ea5372f34447466597522ec45da8ba287cf18ec332865d07cd49565d38cdb172d49369718b149aaf355c51e524b909a27e2921c0f916e9) (ReplayFast.packedGroup 6 0x3eee4fb89fd19f632dc5fa8f3d151e368c6e68c6311863f6414c84c902f625a25eccfcb08da1fb47ec89fd17ea318c4fb8cfb1a6a1e449118229105e3eec0d284ef110a08a4113803f011e221c492894307963ffc5ec896c9fff13bc2ba840308bd3eee1a18ab097b30c241bb83a90802301a048c80101e62c343c8812f1f961c442e180910fda20bc4fe863b17ea24cc914923481230c34236809086df2134185c1cf1ad502465b88ba515222b3452687911f961fb441789f713fa31b45fa8c630f2a3acc8ab8fd909de05a40d28f35217a221c4b6894317b20c2c25b836f0122353a5eccb71174a003405e845f0ae6380c5ec860708553b161d1882a867b14b42cd869e825f200409742599a821caa097c0f3025e2a8456e8ba517562c545358b2d0fda20bc91189fd044e08a45fa833d18c504be079871104b204bc5cf8b27161e1fb44fb8d03141620245a84429927a10a26bfc63b0c8648a45cb4c458c264762499c82f1d8a1baa097cc450652152c7e5846d0b861e446bf8c8719f632dc442925d1e7a34d46d18dcd1816132414c817b025e24cc49e895300d6020c8ba4f0f8f2226fc631882f1d8b113431d83449aff1e445668a91161a2c943f6882f13fa2fd46318795067b3f6427781a5022a335212ccfcb067a2b4454a8a51173e2c9c5878b73214a07ec3f6872f0e9e1d344fb89fd13ea33ec65b8d0319922fd492e8a0b238a107c12c8b9719ca2e046fc82fd05fe25345ea4ce58b8615cc6728781193509662ff8f55211a21fc43d88eb10b209ac12c4ce5909a14b42cd865b0e46199c34f4c9b8fda27f45fa89f718da20bc3759157106213bc0d280d91a9d0dd63cd9032867b31141948fcb0f2220246438cfb196e221419e837519350cf63c88fcb19f632dc442833d06eb1ce492e8f3d1b4637343949303256e0dd42a689e8867b2c9419e8b4f109a14b42cd865b239e1a7a64dc791149a2b345868b2516e22dfc3f58df90a6e20bc4fe89f505fe1ebc32b8bf50dde318c22d83a8867b1e445268b0d172a48cc3f589fd105e2fd43248795067a3f62622c8091935245e0fd8f3c8da72c344db8b3a868b16542c4433d902220546d1873f159a1b4c592418d820204da079c809100a03cc5aa818d067a1c04973808706862caa19ec80101e620140c688090b861c4c7dd834525cd063640480f316aa20146c986fb0df206341a18916831b35fc62240f3831a0d5c079818d0e022004404880506963b120c6c801101203cc402833d06863c3a079c6f90df620244028d93031a0d0c079418d9002202440285c319ca2b740c64fef8f222d427eecb5317822cfa673cce713993eee5b38ba9175a1e1c5aa8ad9153a48548668a0d0cde38fc00b8d87048620c48d98457078a353a794c6b50dd53c3e96e92ff1de23c0678087ea9e0b139c27789e11c7e318a780d2dd13ee27f465b88851d22090c9488bc1167a29d45188ab1167e49bc3598f3b09ce37ba778cb0116a249dc59746839a0632dc6e28683184d369e22c8da711053b162e18ec50fd64b744fb8cb725fe4ccc5e0933516793b1696e8a79156a2d5c5a28b5316a22cbc51587331c3e20bc418851b0a220f241e38d4e867b4b743898283258a08f464d873306523b141c09199067a166c32d8589089a4874418837110ed0cf672a92c525460cf429b89f7106227a465b836f1e753b1611e82830e664b7451a8ab516022c6435987ed1c3e20bc4fb89fd106232dc5fa81a51e7639dc3ca84c50da538ae431896b1c553a0e0d18e829d8303541d44eaf9686493c5f44e9f871e0bec1be4e9d8d6e3eea741c199026d38ae23d847d09861482700c657107137be1c8839306e241747e24ddd92aa106a6bfd2e701e71fac4fb89fd17ea47946bf927f1d661e4463186ef1fb228c45588b311942115c22983c5166a0ea418489e90a7a02fc06285df19e603cc5724d938da2004a6bfcb0f1d722bfa6a6c4cd229d06365d5928325fe19bc194818c99cb170c64d832919ca2ab458c8b27070219bc0c6c7eb13fa2fd40c64ce58fd6326c19485c313ee27f465b8d0312262fd467283811c86371433784cd1a9a2aa40c68b0e9a9b0e3c17d81151f9a3f64418883318ca310c7908ad1152a462a672c9fd17ea27dc51a8ab5168a2c045a88e2b0f223f64631882f1942113427784530c7606945a483a905fe16444f48101023202fc6798ae699371fb44fe8bf523ca326c5938b171d662bf264dd27f0f223f645e0811515fd31161428ba916262d045aa8eb304520f047624bb58a363c02567ce911de12aee4428726934343245b449238d66378a445cbab1cc22eba1f7c69f07de1a8242fc0191e511a5629b8dd08ccf185442f46398b3e37ba2f0c01d154e3ffa1ecc3cf07b112263098566890f0e548b5444b872a20521d2c213074910ce49a88ed05c910363c88ce487e707c412cc2fd0446222a0d5cb0b172e3acc59c418d92463f620bec2f9045203f2092c72300f9024e2928632802f318c5d44013900205f4009812509b6005c225809324e61c242438809100a0d3c1ad926c8127004c00b812509b6112c0be85e9082620149398fcb24b6004c09284db002e112c38388051f9605f493988090826024c31c92b3211e07bc0c640938826005c0098805024a17a426d817d089649cc87e870710124a7c30c884d00fa)) (q (ReplayFast.packedGroup 6 0x1c345d087870696202472b499b802e3eec4cd8fb0a2730cc478fc34b1685266e00b80f30cd61c2c89c801701e619ac3f580171d4a3eec5d7878715ba2a8452e86ab01e61c2c386824113ee27f45fa8d271a3e11342778f1f23d5183e035899b0c1d47ae90685370cae116c8ff883112da0b040ef91eaa3ff42dc5de51398fd61aac8ff4fbb802e170400b80f30cd61fac00b846f14aa2b547dd9138a4231854293869ea41b2e0c2378b8681cf02fc07351ff93ee33ec1ed8488a3ef3b6c90b8bd6a3e30f1441c51d7877620e20d6c1b90359474617c86ab03f63acc7c589bea39f0bec7174c7185da1e84638518b8ee245d61d8882a939300744e4515fa07a0f3c1fa4f8b99f6340c7c5896c802f200400b50fd91ca25546a08dc6a1b30c4c6b14f6f87820d2c5a04f0f969a0bec5914def96b6190c5af47c58d96132c3aa4017802e20149288805002e03cc91d8017100a48e40798017100a20247e58d3b0fd627dc4fe8cfb17ea34d4196882f10661e447f783c115a21f1459e8343164d37766f88b629bb71d3c6fd8ce98532204a451c5e91ede0a2422c86ab1a7620bc4198e7d1e4a1e74674887d130626a44518fe50cf604440e08fc499d333ec65b8dd7012132be05680a722be2b02622c4591ead1f1617d838f13ee32dc6818913144e390c40f883308363f14472817902de0c7412cc1f52635060618985588123207c657401781e6024438385c304b22a7456c8ba316ce2ec4355880517521ce43c88357165620245aa81811b8a108c20c8a0d141e38fc47e80170e4e20c42778ddd094112063d1856113290d162ae855501c6376a12cc0f301221c1c12085c3100a3f2c12c8acd15223ebc5b08b9f174a1fac4fb89fd110a2fd43778c631fb20b04277816908a6069444388e512aa31246e381dd04620f046a08741051e21da12cc80501e63f2c04887070482170c12c8aa115ba2eac5b48a6b0fd627dc4fe8cfb110a2fd43778c631fb20b04277816908a6069444388e512aa31246e381dd04620f046a0873d051a1b2212cc259100a03cc04887eb1f96170c4048357068a27dc67d873921a232dc6e688850f223eec7ec872906e22ad21a2c9f7196e2d4440f89fd17ea27dc65b8ad1152a29445a88b27144e230c1a289f7196e390c5138a5115a2340c2a5866f26550d1686c86470c9243f212cc80501e63f2c04887070b860d145268acd15223ebc5b08b9f174a2dc43f589f713fa32dc4428bf50dde318c6508fd9058213bc22981a502d2353c47289550bfe379c40a87410e7e37bc2508258868b03cc4028fcb01221c1c40487eb13ee27f42408cfb17ea29745508add17562da45bc8b57068a1bbc6318fd91c0e10946ec873d188912067e582410f5627dc4fe8ce919f631b465b8d6106ae120478785ff16c62c9c6d689950f8943665cb8a4915923eea787c73921a236b455c8fba988b0b040ea84ef12d2311420d4ce996e62af451e8fba988b42f498047c58e721d344078ad114a22d8c5b984250c1233a45ef887312ca013c854448199f631b465b8da3102a2d8c5b98b27183e109418a855c868b2da490f8b7881ef3d5478d4091900243643e2809101e62e8c3888bb1100a494431d80f7188a48dc78784810689436640090d8a2d708a46d950d9802602440798ba30e222ec4402925101ee3c3e31d8ba9245248dc86c85e91b4632dc78740f796ee03cc5d18bb117521ce4589880916aa45ac59580f71ca145ae52c8a9d15b22ea48a583431681452e39c86ab1d6626fc67d8cb7216e2a3c8198da3083e182434d451f80d62f7c4b5851e9bff1e6c22e86ea8a3f2ee428f8dfe84eb3dac3a78274a2871d3481982758ac2379a104c275041143f67aa88569d2f006474b50df8a52138286ac1f304a1433669d8fc5106543264b1851ea13718248a3508f8f420bb41e78c7107e93d6606181329e8f426c41882b70582092a726c51f0d0135fe40a81730d013396113879d150d300e26686c6944f32dc67d874d144e42c2196c041007e1bc2048c805012104be265881081b30e5c601409181e61c443d58fcb025e02445cf8b0f01b20cb43f68801175620bc3ce8d3b14a22a54568846d13ee27fc6758cfb196e26b47b583db09122e5c75a89331937180c906493380d62f7c4b58bb90a3e00dc33f44898b4e12221edc4131c9a004a196cb0f173e3f2c40087eb16e62eac5288a9515a20c344fb89f513fe33ac67d8cb71a1626b48198933172e2b4454a8a511a7620cc417879d07b62e048328df90a6e0684061857d065a023c25b8925060e0f2a499cde70bfe3ad489d8f9110290f6e32d8c9a81b302440798b9f025e3f2c38888010fd627dc5d58b0f01b218ec9148b970c862e044fe8bf507b62c3c2ca893306862cf2499c9f5179a27f45fa82290de23d1c19c43db905a24cc6bf8b8081b333ec5b9903313fa2fd44618cc91ed632dc636863b14a22a5456887ab0b860f6c6328ce51702326c5cb864901b2023c0f9822311e63d62672c657177241745ef4c9b909a14b467d8f6b196e33942cd872f21f21a7a06cc64901b10f6e5b98cfb1ed632dc6368a51152a2b4441683db193641763049113102940ce213874d0d8d0f6e5b98a51152a2b4441686eb193625a4213860707b52f662759174812304bc07987110f2202445ec882f10022aa45148b150fd6) (q (ReplayFast.packedGroup 6 0x190407c8a77251103e600b80b10dfe190409e92c50c82005c05886ff0dfa04f407c899906ce111c3d68087168a1e1c45147ad9cba2c62223c4471651122637f8086888f2d4c5c18b7516222d943d68af681f30e0414192a3169a4c5c32184468163005c0588641027a122400b80b101f230542cb8641027a1c3c4028777002615b40668369241d03e600b80b10c8204f407c84898e121224946489597ee2fa2244c489002620143bb40f9802e02c409e80f9175e2e945b48b870d56116469389bf19b633ec5ce83db14ed03e600b80b10c8204f494588050eee49240098a77259e49549438dc5141a38fc2378b8316ca4b7465040b19332005c5678709027a02c444a8bd3100a11349248933251603e459d8577178103e62378b7516ca4b7456f40b1802e2b3c384813d0b8602c4337880501f126661a7801692672e945bc8b691fda2b7a07cc0f92516492496e8999173e2e845b0893316fd2666906846f1d4a2d9491e8ade912b04f400b8acf0e12201444a9243133211bc9194acf827a190414192c5251611bc7814895a49226644088895141e2e845b08b95159e2e7a2bbc787174103e652e8add175e2e945bc8b69170e1e1c2bb40b181f22e940588b7894ef184c2d485669403006c75349f197822cf24cdcd4b0dd524ce3598d87137e32dc4428f3b238e1ca2451cb4924e22c045978ae708b208a43b38ea90de522562378ea516ca28145cc45778a6e109471b8abf137e1d1c3a285768c830d6c00b411b99a62042058cb9d170e14dc3558baf15ba2a8452e8b69084a116428d889502363b0c32086451292251c67d8c21183e1b1c71b829b016120de00c893281f303e45b08ba116e22e5491992351c6a2dfa07cd20d1d4a11bc07c8b65248238a209ec80502791eb617d8a0089ef07ec71789b1183d12ee2128a76827b005c424813d09ee005c37b87050e061eb45ab8bab14ba2a8456e8b69174a2c545ce8a6b097649145c3883708b20d548c98afb11f2251c026883908f6456c20d84230692426459644bb982a25bc080844d18c6271c4878fe709762d0a3d6c0170e061bdc38284f7027a266c67f87ad13e22d445288a9515a22e045cb86431a76228c1c08ad31702190c22c8b0f15a22a545288af522fe41242118a07012233724f8c791002e1bdc38284f7027a266c67f87b513e133fe4b7844d19fe1ce43c88c631da626fc2098cb721f247824cdcb4f1de612ee1a48380827b005c37b87050e0604f45ab8b7916d22e942128b15069e2d0c53b836715f504f600b86f7027a2d3c1a78ef2827b005c38284f70e06266c09e8b03147229f455c8b6322963fe209ec0170dee1c1427b8703027a266c7e587ab097633fe3da8b5094ef01341e08e808977109439c8791151e2b7c4d889b917da0104226845708a63084604894f141e16243778c0b0e52379c2d281dd161629245a684bb15e1266e5a387b586b60e0209ec7b5027a1eb690b8def105d04f67e5813d16fe3ebc91a9204827b109409e8b81172e1eb43218e28827b1ce43c88a77157e283409e88108f6b2dbc5b592151b9115de63691eb1c1913de00b834f0aee005c37b84f70e0a1c0c3da859d06b62f4c67f8285089a0404774899b17562de458a8b4323a22cb24cdc2851dd2266c8f9921d16062d8c59891d116353ba67e58b3b169e2c347d783c11dd148762129262a3e726c44dd8c21179a240c8f28fe714dd266e5a38b7316662dc45828b1d0e72266a3dacb5b170e2e045b58b7f1fa610943da8d07151d12ee82891f70976258c29051398042048a2bbc0170aee13de30985a906ce15ac1ad8567212213da2bbc0170e0a1bdc381834f1f96487c89c91f3249e32644df8bf519f615dc0af8537084a4874496415f82be2d1a8f5d1eb0ab1487e7e59139106147ce5818b6316b22d14598853723e63aca90ecb3b06022d3a89cd215242e3fbc3c8853708b22c3c89c8b3ca42f1e445b152158f222dca8ffc2a505520fd28f5c1790c1d2ff65fe8d20a2730c048768de2a247083c157506385f6276a7edcbf70bc9170607185c09f77418c5c24fb184261b7a13fcb7f17063f6c13f4f8796662c5c6d78ae4980713246014ef18d562c92515cb53168a2d245158b509cc73bc45a9878316a12a4e3598a929bb708a435989e91f0d34465a385df1ebe2cca657d16f071e398a4cdc301071e38b24c7ccaf157124ce00d801d13250cbe378832f1c5d1eb64c78baa8e1b073435245798fca15e2385c78b0f5a448c5dc45c181b60eda00bc801002d0b362ba882e847f0b340f5823e81ef1f942ab40f390663194688401781e63ec407980170e1611b4335899b01ee1704237923e8b832b5452a8a99175e2e649208b830d561fac4fb89fd13fe33ac65b8a2717ea26b475a8ddb1bfe230c49940f7802e266c079866b0e161c342e0857306ae03dc66c846d0d561e1c2378b9d15f62cb432386490fde488c4fb89fd13fe2fd46788d2719f62b74550824110620b0489c888710ea250c029845f1ffe04d41fc896d06261b2a2e0c0f3002e1c34385866b13360d5c07b8cd90b4611b431d901f08de2a8456e8b9d165a2d0c35587870c8e192417c92230fda08bc4fb89fd110e2fd44a18d271ffe25b207bcb9916522ebc2e08a9914aa2b5432386490fda27dc4fe8cb7144e2fd44ca80f69337266c0798fb1802e) (ReplayFast.packedGroup 6 0x16422b0ce990ac22a3a8bfc7e522a1456e39c8b26a293038409c5107843e07bc12d4533892a124c26a8532a1d706342c850cd96762cf43988b3e89ff1fa440484fea0bf417c40a50a7a14e36ba7c0c5771b913ca69158b42947f25e44978555060a0c0c51f48e1860a21623b5c76b11c138f636f80130db5377622d8f2888f7104c23d4d4b8dee113a69bc1c10cf534be17c8ab6926748345bf44b189622d0a37fc0b10c76452458e8b1f0162197431d834f06ce24cc4028285164e1acc6ee44ff89fe2e145cd8e05220d13fe27f835b0dfd1e9624286d88dff33fc58c44ffa2b618ec26b8b7716aa13fc32f865d10be005c37f86ab0d662e8c5d487a5109a0bb43ab87a10fad1bfe00b82fb170a3eec4e68a0d1002197c32e885f0c762ec437f87a599b22eb237fc38f0a6e3e6c4c1913d16ce26fc54e8ad914b22134176852d1e161f7c3c087a10e5e20e45d488190e52181c30482611bfe3f1227fc4d721d634bc26bd15b09fe1bfc35984d68dff18ec400830d0d66352c1b3834f100a34da27fd15b0f4a197431d86ff168e2d2418684ff168a116488d834f050913fe49984fe8dff200417d915b0f4a197431d830d1a961bfc5c385371262257489e8b6912663fb441c834f249d24ce1b387031265377629b89311da2257422c906515d20d3c0858b308dff197c32e863b0dfe28e61b280868dff0c346a582fb06ce1bfc7c085371262257489e8a390dee1c0c5b04a39926614dc7688459100a3772499c5b30a5a0d94451c05708d51bfe1c782fb0dfe1c1438188a3160e38f45ad48a385f614dc76888a308b22ba237fc38f05f61bfc8f38a3916b60d944994a399aca0d943978e2d160d1bfe42582fb0a6e1bfc7178a071c8603646e289950bd2181c397917f157228e453e90cca2ff212c2d9852d22fe44226a5cd4b16f146ee1a78dee9a972dac1a7880506ce352a6b2c8470e0614b46b247a58f4a1acc26b9197861a33fa69bcbab071e4b0a3d2d15b100218ec3d28b49168e4c5c69b836715cd34de8048977869e2cba3d2c367061a200431d8d37069e1e9473e8b348f4b25dc5788b9d16720e3c3d2497785f6465c52e8add1542493c4bb8b42a32f14dc7614d3796d634dc1a98380935f006400e801b135d462e26c8532a307150422d8ed0a2b702c4875915aa2ff0fc43ef515b900202c45d8880501622ddc5aa82fb170a14dc7178a07153a2b6452c8ba9071e204c06c8fd921ca1d0439f8fc4a29723f449650eb8d66441a697cb7721d62d52294c5291a5d44ee07186010aad43e60718556a1db1d1c0fe8c1ca1d72e6c5c285371d86460a43cc79910f143863378008a17714e48dd488985fe2222837c335021e043491350159f3e44ea28fcf9f0a3d3efe3cb8fbe8d37434434d4f0799c641ba3e3c0410f8d10ce0558432958721245614ea784523c1a0b8c30d02e131c635b8ea68d231a4463845bf80f616fa3cac6b30f2936664268d9894330bec50c48898a7a22221f9c6b707e53c0e3b892989de70bec9764ee99086462a5ecc4bd17b10e9e2b283a680630ab40184ec385f617fc80a8e429d5f1d7c36d4ea78f1608ac3764ea58f122ee2058c80101613a067e5896c9ce71f7c4e1852e8c1f0c648e788f8816302c43078cb30c1e02c41a7835b06ca39cc3fe858b0b122124080844d19520a0c1c08787165e2c046e1c2291b8539fe5fb86f29ce70d3c307836706ca0d6c2d08e35850a201471a8b43162a2eac7578bf71d6538d61428ca907022ad45a38a79169a4c5c5738b51168a3fbc5978b0101c21acc11480fd136e26fc6368cb713d215747aa84210931356e1328dc698732f045a440a5889a0292307c35b069e183a5f3ce0515e9183e2e18285187219bc1b38d5b16ae297456e8b79170e2cb45a18afb0216493c7f38be7120e0e2c1c68c6d1b621124264860e9c532d245c19047166937be5ba815f18bd356e1b38285100a356c5b58b49166a2c7c57683c1071e038418c88f9179a44ba6adc367050a356c55a8b4714f249c458c8b2f16a22b9c4f480e10216229c4838983026a3e9c267888f0b0243ac49a822908b2478a6adc3671a9614dc1428d5b162e2c9c57183c113d2465a6adc53706ce0e3c6ad8ae51cfe2cf26c3c36515fd356e1c7853706ce0f045f38af513d2241c1b28be915c1352e1428a3d157a2a0458e8b3302be2dcc90a8aeb071e3c644838d03122627a423b8c271d3e150441c81d704c6195432b8bba9873201461c4d3796de356c5994c39987233fe1b2838099a71e446534adf83de42ea37fc5370d561bfa569d15116892b3e2ce87fc93331f7c3ee875d0f5124ce71e8b06914703841c782fb0a6e38bc4ba8a0711f2332c6e286c506391efe3558907121625b45fa85410a8637fc6908ef717791bfe87686fe8f5b48bc5ce46ff8a6e1aac4968bed084a38dc91286c70f0234da165c7df05961ea2320cfe715fd135e4028b5088cb1aac09e444789be135c3ef413d884a03e2058c801016103e685385548163005c05886ff1b26190409e80f9088e165c60a91e10ada17a440280cd241e438497f92dd08ca021c3df8e7323c9111e32080f9002e02c437f813d1332111c5e9859d100a11342c5810105064b74232823d010e3984580916b165d11969988b18888f190400b80b10dfe1bf409e880508c903e600b80b11b26))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x45bc17c8f4b1c72399c6c44883803a006400d89728087006c00e80190092010c553859b0b1e18ec517821b8a5a1c1c24a4025803a006c00c8883043627ac3ff87a91332397c012499985ea1c1c785421b9106006c00e8019008e20347048043142a0bd4426852d0e0e096c4cc8357043538264418e090e02110c42f87eb13fa3a444fb8d030036007400c89d31be219344c4919913de36cc16d82f5004a1e149944e0991061c044028ac70c9a20bc66c87811c122802756cbc913ad220e4d784590886217c3f589fd13ea2fd45e68d0b06ae0d2c1b1916f239a265c7ab810b1e3220b44414db3803a006c00c8043008e096c1ab834b06c607bc8b791cd132e264e17c8e3888874cfc95d89c91d5a479c00d8019003a110c01280490086264c1b3899706ca0d3c1ad8e97239a45bc085900f045226bc4478493120e242c486841318da2fd44ae8ccb1a3e41c44f79333106d264e75691e70036006400e8443004a0d6c3c3916f06ca0d3c1b38e97239a265c0858993201e26ba4c9c01d0036006437e8993045236cc543533f9d5a479c00d801d00324aec4e485a9088600940588ea1158d4aee75691e70036006400e844319b60092756cc250b3a272400d801d00323ab422180250162345c5634c2580364aea221c36508860d6c8b74443a67e26bc00d801d003230944f780b1158e14e474b830d0886264c8a88367132d110e00d801d08854cfe61280b1158e006c00e801913de0d3c8e680490086072c1b389c90cd2265c2f5886923ce16842f1500f84520be4085900f1c66223a612ce97069e473417c8849003a006c00c8ead06ce479c4cb933d135e30944e485a90ffa1bdc4c986ab1821309699e89af06ce265c00c801b003a3ab48f38e97069e30948e6533d8b5a33ba756c59719f1110e37b8442839716cc3818eac828703c40e58142a66f149c53f53358a5a123a999d19913114cc62a086b912d94cbe02291e6a657201c5d553278ada136c60b5323831e18da990c4d509b61a92955c0df0aad06d65fa81b4a54f1f9418c50bb8a0e125240dc81b0fd520a624e87930e4d1c7617c8bcd1c5e1fe419985470a8a20a20f0ccb718da14e480288110aaa0a740bb84cb1b722184035889b127a276438e81e101ca0c4495392ab12d9078600680bd03c11c7663685390aaa132c4b08425082e1d4c95380e5017a02ec4b6871d21754a9e6368555099643bc9538bd69e7f305c2b684410c69364e6c98a7697bb2f7479f531380ee18d2987c26306f94c2e31f8b92a53f2df429b8b6e9e273c4c94f8b6a9ea33d445a1530197162e4c39c8b8ca5f329945bd52f59dce1564976cb69084a2e92789d29f1e252b3e4238ace9dbf198c76f52e980da04e2973ca5f1a7e027c74252e58452115c3c486f2a5c32ce431f8b36a41f16342c481b7241d4b669698e84a5ab165c96a52d78bd2478252fc59714bd4b5606692d514bf297c60a52d58b2e483c969c09f036e4b4669f896ea41f3a14091856b004218ac22240cd8ada483c066802117e73054988858c8e8b1d145f952cf8ed23a2a966c1ef063d4b0e2298457177533be4248cee9a6f17c469b52c187f2117a95fcb71171617ac5ca52bd94c62e4c5ce85eb16f14ace17c91dca557425435c8752a54f19c417e8753254b1aec4b652a188de2e3a216cbad085a2ea294fc5390a6e2dea94cc54712d91e3e17f878ea52b33ec79e81f50f4632dc3568da31b9a300c187839712da21ec7d4914ea51b13f428486a697ab02f40bb8bd4890b1b644e187df090a402a944c58b022e4832943c3b70ab149fe2a580b0a4ef2d2c6e28b208c7b14fc31e4a1996aa286459552759082476292ccb4b0c7e2d320cbc197032a0cd2156d25916ed0a9e15382ad07e9280600e8a00a4e7054498d526d8e7e1d0443d49d3803a006400d89d2a3231d248c8526b92aa371a906c019241949a60a881d7070549963c5926485430a841404df985f237e2932c22f150d01d6020803d00ea2a12931c73705c21eca92ec041007a3874542525b884a358a92ccb67084a2e8a8acca3b1d9b083c03e46458c8a4562701c03d1d9913962ff853713ee27d44ff8ceb18da342c4d68eb51c06443483289390cf219ec272819502520b4a92ac2f30fad469609b8aa4827f04fc1fa47c98f920fd2175caad234a2aa211bc2eb046d34966928ba4a4a306fc2895243910a486291fc4c9098619e291bc0570921348e5b48b871a462e9291acb45169e38dc5a450538426414a8bbc93522ed460e35a9182a0e716ac83950eb889a11cc8754e138a1a384a105c20b0db548b65c08b63261e2c3a625cc4b08fd48a65d28b2d214a2c52913cba917461ce45d84219850e08626a2c7831a8930de37e8c36a01f304422c87e10ecd304622c8229021634f46f144439822403c10a807b088520f641e87fca44b2d4c7af8b3ea43f0d9c2d9849506ca015a90ed32716d5483600e84ff8036011226bcb2505f22cea058c4ff09ae196c40480b0914716cc1b28367114538d671a8afa922b24545cf46ff9e4e1de226bc4ff0fd2202426b835b0dfd47ce5a78b5308de2d5a174c2e922bd47ae17c8d9a9c6b2bdc2378af289ff13fc40480b10c76201471a9137048538d61b38365100220241a7835b1c69478e5288a9515a2215a8e3ca4d15222b3442b4e9989be1df2022c049008a) (ReplayFast.packedGroup 6 0x2ccc78a88d297b32bac57a86b301f1256624286f70ed21b6c152883b186a0fa441544858ed21bdc41d87df1b0a1ff4242869314ae20aa163c2d5058e1f5a275c4eb04ce23ac4ac808f0ca62f620c4ceb100f20624689476b8df21daa844cb0f0e722c3280cc1cf0b6a1aa27cac6b712da077c378406580ca2baa6f4c6231bd13c2e33d92510cf13b3e1d78ec1908a20aa719c10b1c3638cc7f340498092162274bc137026a06fc7604e5f96da37dc5b74e3b8eae3f7a718c5a9185138262d68e4081d304dc09c80b901d11e863cf87a1003138068ce88109b7b33445c1441d90aa10745ef4db3860238c26c4c8031699353632688d299f32d945b4846f16c132be4ba855697cb2c8c5be8be515e103b6076809698d719248bb4c67900e090a616c2dd240d309629c8ee70aaa224c06f80d7213d2fde4fb89fd196e289c5fa8813102a230c3a79088958f1e741e18830954f2ce473e8b4c8e1b21343864a2f900a38ec3964a2b8d6a406250aca2b16a910c6218848c940339b48ef49ef8db61b64109844100f927b607a86250ad527ae31f8b5e93a72e5431f8b8a935f3b9c2fa8dbc81330f4400c4097812e026204dc8b90389026604d809900311d6e3ad852b0fa9265e81e83d107e9263607081fb05f238e46338f9493131a94351852d0b7924de20d8e011771249e5768b0716b62dac8a88b7e924303d403e48838b4e446210dc5b500aa086a42fc10b17d638cc83848538202162a299ceb317ee3e8a27fc855217a0fe42ac44dd807a00fc4478a74858b20bc1628832888714fc653440d83f6188c8db856701a6104c635439b8c9a48120b2c64d081903ce1238b34814713742b34065884a2ba2024cf5b0a65011e30380458e7e204201cc31b062e05dc14e839a803b48fc2aa401b809a38aa00cc01b003a006401c89eb00ca110c0128e970032007400d803913d605948b787ff13a604547ec4039804a3a5c221885f003a006c00c87eb13ea2f3402289ef007226340798fa3068627b201cc049007237c4429403989fe006c00e8019008a27bc221885f004a3a5c3f589f5179a27f45fa89f718da249c0518039105a06948ab8921008e08a42f089b7021a27243f186b510c60cdc42c89a501723b9c6ce85ff0cb1011e00e801b00322a9c02388829243110c42f80251d2e1fac4fe8bf522ae13fc49b801b003a006402289ef199227dc63680a30072339411383c70dda27b43f086b506860d3442c916f132e036c846915d0ab2181c026842a89ff006c00e8019008a27bc221885f004a3a5c3f589fd17ea33244fb8cb7124e028c01c84ff22de0364079836d0092262441781a51242089c1e382b70dda27b412587e1069a07dc4cb887b0c0e3682490c921110e0f2c11489c89313110c42f87eb0036007400c804513de13fc0798049124e00e455380470f361e7444383c91107220c4f640f3888627dc65b916f01b2009474b89131a06007400d8019124e00e44c68caf022a431c079883089ff110c42f87eb13fa2fd400d801d0032249c01c8989106220cc632879d0c76221c32b84fe9313009474b801d0036006449380390686473411483c70792272444340499fb2214a022c44310be009474b87eb13ea2f344fe8bf5003a006c00c8927014600e40228229139226243f182f9060a0c0c4db916f0f3a0d644cb804910b2221c1e481070671012600e8019003601144c4844310be009474b82290fd627f45fa87e30de20124553845308b626bc61691e69313262402249c99a761e6c27786f29313009474b844310be1fac4fe8bf51d66274c00e801900362f441e08807131925ce3f182fd05fe21641d491b9110d011600e8019003627b4022854b0886217c0128e970fd627dc4898d03196e249c0518aa7008e0d0c8b789730fc6220c4c68caf21c2045486385011f9a390c880912102d635324b9cf9b131a220e1e683408bc31f943f089b7105a2f42022c4430032006c00e804523ce14fc4c4885f0fd627f45fa85e1100a274a022c44310be1fac4fe8bf50bc2274c00d801d003233e402285931d9d178600d801d003201245538df118c618ec2ba91e7185a1782086c9f5179a08a44fe8bf50dda1f8c19b833303421ad437991571a1633246d3810b021a12dc5eb91bd22b9214e40389d289ff48348f3402586ae45bc01289c90886217c00e801b00321fbc4fb89f5196e2f3427f89890696473417c88831f4e007400d8019124e028c01c880110122014429898d13a621e45e04883a2de00944e4844310be1fbc4fa834b239a0be400c801b003a13fc4c48bcd1012401c44183c11319220e221885f0fde27d45e68333066a27dc00e801b0032249c01c883119ba31947c680c521e513fe01289c90b8619a41a591cd09fe0d8c4cb4837a1060b4c33d44ff8886217c3f789f51a16006c00e80190c7a4cba021c5eb0a7231d2012c01d008600948f3801909fd178e65d85e9209d010e01291e70886217c2f18a0105ea007400d8019008620dc37d87f113ee340c6d989ef0b2633e2021c02523ce196c5638043135e110c42f801d00360064441859f0b26265c4f784250a724c1c1ab916e9107009461291e68bc700948f3844310be1fac4fe8bf513ee340c65b87870482007400d8019124e028c66c863b0bc60d2c2cf8593239a265c4f78f2d1106214c237919106ae)) (q (ReplayFast.packedGroup 6 0x30c64fe89f5021a2fd45e68d0b1d4e378c08787e10fc63a746188f4f110d467622c81658a7e1acc0b24ffb85f21aac7fd517d8452236448389bf0496401c67289c90865215e0a58856a2ef201c96e516f900e2e9a69ccd39062d43ce6f88c630c7611344b7425384a62ce2867cafd22562c9a84fd203171942363378381050641f668b8b4aa0732c2c8a88b9495570a1465483811556417a7e3cafb16f23f1c5b4502b813e07243318eb0a0270ee41f5932323f13fe6571808715cd3f1e5968b1522a22e926a6cd4d172d3efe59c8b0b172e48ac5cc417d95de2db45ae8b21166e05f45844fad85f23eb26a6cd4d16e53eb64b68e2f137e25d44db8dcf15c23db45844ed5810e2d3274dd1fd0d453a0698f8af49ce72dd45828b7322562cca710c7ff00ca4a426a6caf5171a3db45934d1996962d1c5738f6d1631334e24e901293cf2c7c5658e8880cb0d3c03248d385f624c231ec4591f5a36922efc64d161101961b3835b00c90a961e08db280cb200c1428d1919a618f403287030e0a1aac1528b59160a2bac98185df13cd0a9668c86ab050a18f440080650e060a9496a88d316622cdc59a84590c9a3b42469c0650e060a9496a8d190d560a1431e870511a62c0c583907d15c1234e0328703054a4b5468c86ab050a18f411488d316b62ba40858e9b066d234e0328703054a4b5468c86ab050a234c5718c11163d234e0328703054a4b5468c86ab050a18f440081fb11a63534577864d15d9353611489e7809a279a68cccd300ca1c0c38282a5164a2c345b08b7116762bcc96a900f16fd334e31e80650e061c14152834f06b6200c3ff82851f963a044988907137e31f48f2836719a61b4e7d786d299a7152c25d83c117d22c0c57e8c899c422b82641c62714ad256617692a890771434828463d86ce256429c834f00ca1c0c400863d0e0a0a9441d88030279256603288010c7a0a945ec870512b20d6c98149598c7a01943828801069e177c599870319062b4c3f0836712b2013412688d718423f1c4db4c8396ba14e45ac4bd9971614e45b84ad3961214e4582495995d614e4577463d869e18f2493c109075124562c4858d241e06dc742856c8c7b200403287030e0a0d9c31e8915124e0d6c58f492786ce019438182a506b64b5248ac7e50fc214fc5ae8b0915de304459b463d86ce1ffc40080650e060a9418692d50c7a243659a853f166d18f63f2880100ca1c0c382863d121a2d6c5838b8115da07ec02682291a323aca486c53f16ba2c248078aee91a7019417c87030e0a0a9440187ff1f963a044df91e50abe48b231ec2a500ca1c1458682290c7a0ccc1e0864590062d3a31ec2a500ca1c14586890b17ea3acc81544bb962e2bfc5998ae522a22cc2032c36506b6200441d87fd00ca165c2d48f610b62200c152834f0c7a12ec5a78b7f16762bcc27b8b8a8c7b2c8458f8b1716322b8c27bc53f1c6512ee15288030ffe20ec3fe80650b2e16c440085a91ec20d3c25d87e120f21ab484644bb854a20ec3fe80650b2e16c440085a9069e200c14285ad0ffe1fa425d8b35166e14fc64144bb850a12ec5598b49169a2d2c57384f7130618f225dc285078212ec58381fb09ee241c64444f799f6340c36586c90636104c39780d30ade321431582f31ce512ee1428a231ec212ec577853f19a512ee1e088d31ff2042c29f8907121a2e345c48ed516122a245628cfb1a0633c402681fb0f46370409b8839037e3efa032c36706b6019209ecb8b16ba2c245778b4b16da12ec59b406590761ff427b859d0c8a1ffc4018801054a0d9403287e5122a04f45c58b8916ba2c24577803316d904f629c8b6f0c7e0d3c0af813c80cb0d3c1428959124e01940af8b6f0c7e04f690a883880cb249c09e8ae315e62b8457a8af100ca07ec35685eb1d9104f656983c1027a2e545928b9f257e274c7b690a712ea24a481c8838827b35345ec8b2318ea04f458d4d4d961e2c2c58186ad027b17ac09e4bd9931a07ec0218b5e924f2e2c5ae8b0916422bbc4c68b6c922b2c8429c8b1c89ef0d941ad88011e2619143ff8803054a24544938ae315d62bcc5708ae917b21ab427b4927854a19144008f1306b6249c3ff891510062b4c1a782851a9a433c84f8b3aa19f3fe40858907121a25b44ae86ad20e22e2a493c927163d427e58b8aff22a22cca7fcc3c117d535365b08b5b16ba3fe43568d4c95a72c645a38b4f15a62c02669cae715da2bd4574830119a519161ad883b22c21ff42d087ff1006200415283651ec23c4c1a78285219e24c463e895d22fa427c3228b1f16d62dec5be8f6d15d91916142893119e2289471788f912ba31f4846857f127229948798ae315d62b945708aa515e23f3482b864507823ddc6dc903b107143ce4698b1716723db4599509f964a2dc484f8b7ea19f3c4c83c8c75211a1ab45b8909f96762bcc95f9008a11b2cf45a88e3315e941de04f809d0f51361658082fb15f9344e5878b0324be2c1a641cb39166a2cc422c86431da131d68678b2497b30bec5a3915115cd256658b8b3b15fe2ce483b8b3100662cca2afc3c1248d12166418b8a854b1bdc41d87fd12b2121437b87690db60a940f786d9082620ec40087ff10060d6c12a821500460d3c1b383e9050a20ac2f4855f1afa16847b08f1317b2344c07c8c750d662c9a689cb4716d6) (ReplayFast.packedGroup 6 0x2d2c5a3806516ae17d429c8b4d06ce2b9c1ad8b19050a480c02186b303de38ec5a84187830e2d245fe80b11a65061e5a28bfd168e02c45a58539081a41f45a6835b0b3a0d941b38b19069e2c0457380e1165e0a14026822901fa374c89581ef02022d442c6858b030e227436f507da0fa2ff61a78bfc9a673a845a54c298dee30a2683d18b1a652ff61ad840d1c12341c5a6836516022cbc5fe8b5316320d9c5738229168a479c28d8597019a104c52f8fe5a0a2040494d89469a0f0d945808b2f17fa2d4c58c836715ce1e1c1428229081a28d455a8a790b52212c61b8b45201e01345a49027019a40ac6c9843914be048c5a58101016e223c4378907121607c45158cc917ea2154418824f0de608d48bc816897fb46dc20686f706ca2c045978849204e2d241b38ae7201e30dc5a249778452400419b492794be15b23dfc4590a7e25244c185810c96042471545c988260332206c365124e2d3458087bf169e17241a78b2f12ee2d24206806516ae1aac5a284591bc626fc4e28cfb12ba275c5a58a770826201497947bf881a249c5a6834f12ee2d3c381852d165e08a45a48a35156a0d9c90f835b2002113458c82850f7e223a493c5c9081a249c99e8b44924f25dc5a48643069e2cbc5a78a35156a116469d8927130a38fc2c1867317f9249e206806516ae2d3c4bb8b490d5637243ce86431a7611641a78b2f146a2ad453c89ab1d6a3f947a6836517722c045ef8de31a0e3daa2bec9851c7e15f42c18d21018a249a4bbc34f06ca2c0459782290b92165c5a78977020216342268d21137e3fec8dbc35b163125de20685c9165e08a44bb8703168a09041b3835b15ce0a1495b804d10dd25de2cb88490ff9222622690410b1110369458b57081a20045a5440da5162d5c8db8b4d0b9216a45a7834f06b62c641428365081a2c022e4c97701622d2c1b38b4f168e2b9c1ad83290a721aac55a8a7916320a1490180e11c5e1f9c2fa85f712ea23e45ab899300ca4a1c11a81030b922222901cb19050a429a83ec0b120f946de68b8b5294a71bf45294ea383ea3dbc3384c1398063a8a0d6c63f169a3aac3268b48804b0bd4296870713321f7c3ac87690ee22fbc609870d039a14240d683f505ae0092846cfcb1765408e304821181be3672097c7ef13ee32dc303812f04213c6e5138f1aa027192401b867a9ff3192490941e198da07847734fdd85fe036c18d4f6f8fc21f947c5441da1721b2436381f508393bae77589ee9e3b067c0d292c69d3b16547204e9b83921a926e5c30110b221544439221261d03ae8db862301e2442c3ba8a01041603aa6aec5ab0ad6442c07545318a6213e43308588992f2a4c2e3881097ab113478e468784de0e1a174c6211cda1a1c34482e88c7b1aac31e4bb5a5d2155a56fcb9d0a362eba555c7e31d39293e0158bd490531fa408a481b8bfe206a0b0c0651edd0556359882881df188c93a409781de025a08fc155012d03ee08f809681d703ac04b40cf819e025a05bc0b7012d00860108160803f007c07d49fb803e0582091c01f02451fee5758aef200a2bea3afcb090bea2c12261c5390be610846aa41858c4a3fd40c28e9a85c31fec3af8eeb0eae0b84261859313da201c85a92c50696493a261c7fb05c21d5c3af84fb175e3bac39784c3173a2ec44fd8a67087e2da4629835c93f72e742ca902316d22ed44fe44c38eae1d7c7f642e18ebe1d5c27d8bb1216a1d5c3af8fed100a3bac5bc8baf17262b745508a5d02ce1cbc4fd8afb0fd633644fb89fd0ca619446818e910f621ecc8bc8bb909862f7c1708293052a2c541ab8dcb1659130e29c85f3098635524fdc75f100e0d3492747fb8ebe1d5c5d78805241d1d8e07886251ab91d864328b2289f70d940c34435971e336c5bd42f79642021c5a54189900e2d2a0c3c34f031238243ab835b030e062437192970b420d9c56f429f9096293a0c4c1870ebe20141ad8eeb0ec21d5c3978189053e432c418429fa16a4b544188787167e2dd45c7920305f2481c2ce8c968313061c1ad8381106620144039258830f20141ad8757030e201c8464187830e0d9c4fd835b100a1d7c3ab8cb3100e057c7ee9338830f0d9c7fc89fb06b620143b18eeb0ec21d7c3ab88070776497c0c3908d039a10d43fd82f701420a7c0c44187a4be0e2499181870ff613ec95e8aab267113ee80986a909f61a8a92fc84b211b0e048468b4ca41b201c11a4ff986ce201c40287571ff216cc2d0920c9ff327ec1ad8ade9fbb39747fc92a316322cbc5a58f078bea21a256fc6fd0ebe1d5c39787fd10960e044038adf169927ee704875f100a0d6c77581670ec21d5c39792d5100e4ce44fd8a0f1d2208d497081a5105a497c1e08fdd1a2a28d453c8f0716994b5642586250b523e860e68fa09b4b36945ae4e098dfa382295fcb2d16862c545c38afb201e2da295dd30d0afe36940858ae883db08340f6525f961618fc584525195e218fc577522b975e483e5c38ea1172548367b08234a40736f45c751fd8bfe36ba56fd2c515be47e61c08b2e95bf0e0472a8ff9262e2c646f380e1141a25e4446855d15be264a635c7eb19b227dc3238cb7236631aa8f3ccdb1691056e0ad8096a3bf162c2c8859b08cd473629b87aea37b1ffc8dcc63f048511a62ee846909453a9e3f088110a9a1b1a272c2c509c9))) (q (q (ReplayFast.packedGroup 6 0x14b440681790fda27d402d8057017a18ec3f4882f0f024a4c3ea872305da005c980840722b639b42d386a925de073400c807d0a0a29fa0a1ca7321a605d417a80bd0c76434c4068833077620bc3c0817514e6213439792930d1e0d5c1fa8d330696050c7a84179909a0bd40bc40bd94e621343f48fcb0e5e203405e90890fda27dc4fe8cb717ea0cb4630817521a614b40ea82f30e461f7c3c08017105e20c437689b726022fdc11383e700ba17ec8a38cd483ab29cc05e817521a614b440687ed13fa2fd47e589f518c227dc636908900b6346442687e90e5e07548ad82c707ce2fdc41784070e392fde3f4872f034a194c418871da6021e0400b87d48ccf1d046f88fd912d2318a1f3cfcb065a3564945920f237e1e545cf42c794e607548ad880d02ce01f406f90230a6e3b9c8c593010b3648420eace6d23b105d63f689fd17ea3f2c630832d1ac233244fb908900b63464539884d0cde1fa46ac928b0e5e11b4026871102ea0b6c17982ed1e62093c0ea8229044e0b1c3ea8781105e20c464c86eb034a483c02e92c31a9e33541849298858f0a6c286852b0a4a414403e80190d8a059c0c991c682eb016c68c87ed13fa2fd47e5880d18c227fc6788a73109a4a2c39787d71a7a1e04158882f106226dc0d28f51241e05d41a18d3282f314b46f540bd817a07340e48a73101a016c426866f1f96356494581790a5614b4292807d06ae434c02c8019051234cc3f982b113ee27f44fa8cb717ea2f341968c6107ce2b445cf82c7072e46fc1a589771ea10b1e4fe8bf51f962034630832d0fd2356453982c7002e4c045fb8667146d0b1e17a872f058e096c0f7834b09d23d42333c80d1ab22fdc1e4834b1ea10f9e39c8df10f223f646318acd193206944b48d4f061717ec7a9417994e60bd4406884d0fd24a2c39792930fbe1fb43c080170e0e27dc417930121a632dc32882470ca620c48c5921f0d3e17a440a834b06ae3d4469983c7072e483a05eca7305ea213440680bd07ea0d5c1c4834b1a663d440a18e6b0d49050e02d8d1907120be470c866f1ab24a2c539852b207a4a943f983c1218e32ec274912119d61c6c14d817907cd02f63f683bb14e60bd4406805b1a3221343f48fcb1ab21cbc4fa883118ca1e047d791e925261ce400b852515a24c0483e8f510e3a0d5c699405b94e621340e780bd22b6016c18591eb20e60bcc2f483630fd229cc397871119761f5c69e838905ae0fd202dc72f14e621340e7863b017a456c2d587e906c620bc3c0805b0d5203963918e6c80b716ac426852b0a5a1494388805b0fae0bcc176807d003206dc0a140bd817a18ec40680e526022f14203c5390bea4a2c494882f10660b1469885d5033a13b4203920e81cb18ec539884d0fd21cbc00b865f0cba00641768e4f0fad02f60e7812714e621343f4872f101a0c2c05e801701ca01ec1798d3d0fae457c3c092a5069a2f047a840e5824e02f43f589f51a1627f45fa89f71ab229cc33386a50d4614ac2cf807d2316497493081670a6e47348db91be817b434c40687eb13ee32dc6368fcb1ab24c0480285f50a723b9c5d98d5502ee02f4188842501ca2e7c566889924d947ae7369072a1870d6c6994cc785f2331c8f547c3839221343e1852b132d101e02e85fb197605b42ec85d7080e13b438c84a3152a430a952cb510e722d3a0bac39701ba32ec0ba8d74a5171d3439f8b9e81231ce43a68a9515a229440488b50a43f1fac67589f7101a4c0443292030b26167c8ad8d190bea14e46aa8425243e4a9269ec7d713861ea25ecc66f0701228e4068fcb25163464451915b01624c045ec835b1a6603841a784d71c5e25d477348a386b620349458a7306ca015c844834f1ea234644248b9f0e5e34cc26b8d3d2316403c86987030a5a072c45185070fa934f611485a91d56033452f8eb3020234f296ac621182d4a964c8915b1f962f644069301173e1cfc3a08acd149a2a4495292270fd62ecc4fb89fd18da2fd46128ee703be0c1c06f86ed10c21c6445b8568a54b2034951c34f1ea14a6e0268bb4a5171fa4406928786ce489a93ac5f503c1497e38c85d4a4b30bcc736521fa2b631b45cf8741159a2934548880d26022f642fa8c2524270c0c9525203a4062e52907d20f173e1d3c8f1520f8e821ce48e352038e722e5a8f3c5b5221146fe39c874f15a23c6a8dbc657237d462e5c0873916fd456e5b9873916e1434e5b1873916c141f61e983d5003134ce8ad8b249a332bd439c8af299730c048b341af997206bc4fd4cb981a206bc0104c619a761e6c630447f884a1f8462b8dad03f607f40fa8edb10e236e426684c70aba11fc070804e996300dc0e24bfd8fd632e406c497785f2401a371c79b189d079613581e4881b068441941ad8b5232c2057c733015d061e2ac806d0269012620681870dc60d9c0d687ab081a061c37e8bfd01622d341a7835b06ca2cbc1428d191602015c4ba822918422f344bb85a100921e1c86941ad96a60d9c1a78187226e2cbc5fe8b4715ce02c45a5806516ae17d40c381ad169240248db4923908e45821afc7950f7d061e5a28bfd168e02c45a58539081a061c5a980650dee0d3c5ab8b2f0bea34cc65983671692400457384590b02260c4c38c6d17ea38346d884131632352c1af8b5112462c02699c40d030e2d4c1a78bfd0162) (ReplayFast.packedGroup 6 0x1d346ca90328f1b24cc242864d08de2e4a25ec5d70e8620445068979105e20cc162878d033a2ee44aa8a53097a107c2514a539b2e156c05d90b893a71eb44e98f5b08de4c2a289c35b0162294c7a9851316f22e4c29c834f1e51144e5298ee310964af47a9836725ba0d3c74685130ec22c82746cb6d10ca2dba289d2dd0fd220bc418925125c206941e382f91eb6144c5c485391f7d144e070905f072e0e5431f8a2315122e342898e8c9eb72e3c31f8b989dc7294c7a992dd069e32b47718f5b1642091c58f4f5b9e0e3d6c59b8ea116693d6e78992dd05f23d6c583912b17013d6e17c8247161244ac5c64f07a2c62dd45c78b3f1e0e2e0a794cb15175e2cb47948baa9ea70d6c4038f5180920d3c72e4ee397262ebc5c38e7517553a96293843d092d294e4018a5297cb2f945b74cad8dfa32b2529c35b0092294c1c04e858dee39ae3bc89ee9cc30ad43a6874f10fe23cc172413b8276297a637cc6f20a100ce8bf80328123165c04844458b2e25bc2c681b7088939367fd89be8f7f116447f8d0317ea07043df4cfd99fa3132713c7e5182137ae40380489b0f07244cb4d6590960e026acc46f161934761b38d1c9a6726fc64c4d1d86ca015c2494d19821204145dd4d098c762f4a12fc25f20e1341e2f48d0898ff2cfc7308b3c984b2ce48228bc097ef107c3654bdb872a46045ed4a7f8b2e1bf40664493887e1bf42d68497092613e468343b5990a0ed4642821314fe0c9a54dc4390dbd29fe64282130c5a1dd42b286de889717bc225477380f61dcc03743dd90960d9c2ce8a9b17a6163433183dd14fe3a1496a43dd87ba409a561cdbf17e23aea54dd027157e0f7454d4abf8b3a419a54dc36725ce16741ad8367019929fe2ce8bd30b1a198c222ce85227211142b64a738bf621ea3c5c78b1d4926ee03e8e6d0d3e13542b348a38a7e47b240ec1c90031172e40c85cb0e4d1c76355842518fe234a382c5f51849193e57780e116d910c65068f4d10f10a2e5878e05160d072e1b3805b16762cf432785a906ca015c3c8828b166214b40e58f93089a104c769428b95ca193c2d4836515fe013423680570f561e442188b3506b62c5c06681fb122e104c4d889bb1a3a30244368903044e48641288a0b0516350417288e511dd10c63c88431157e2714209895d14ee275c59b464f9b0e2ce41ad8b170c9e33ec48b464f937e43cc7028b3486bf01341af446188c216c64df90f288c333ec65b86c71022104c96b435f937e0d7a218c79118c6328422681cb1661101e7028b3c87cf42ec3d4432b8a7e193c084857e858f181465d42c388c210c20f0c6611c4d0756331881c83831bc416186ea82eb0e044048048817b004c53b405b901a016c91392a30382434c406805b244e02f40ea8597231616c468c81751a66403c1b2908883ab070486981751a66203402d9227017a29cc4248fcb1ab24a2c3978365069e42247a8822905f207548c5902706ce3464066804d0026297c9808101111e21bc48381fb1a0625b45158a91159a3d2c2a38a4a83ab203402d9227069e3d441b290890382434c0ba8d33201e0d9c68c41c1901a016c91380bd267a29ca0bac80d00b60d6c91340bd901a016c913835b1a66456c406805b244e02c498085390bea02f47e58a730e5e05d490181c12112075438190d31dc648ea0eac80d00b6489c058930122b602f453988491ab21eac397882f0f021e443ea8a9515a214342fa89dd135626a44bc8f6d03c1070642487051c9e47a20bacd33101a016c91381c106ca05d20e0c80d00b64a1a0bad089101a016c91388a322b602c4980853914e621243978d1900ae454486987030a5a35942d98ac30faa3d6c3d440bd94e6203402d92270c7602f48ad80b1260218fc29c920311462b0c1ad90d31a660d941b3908922a2346205ec80d14e6016c91387ab017a480c451834f0b521ce43a78f5106ca2a5484490c305f207ec7fd917c817b203402d922714e62124397863f0c864c048c583671dca409c2cb801301230d6c066405b838202f427980911a32016c90187eb13fa2fd44fb8cb7251607547d740bd8382024468c8fcb017a016c90190d30fd627f45fa89f7196e4a2c375845702ea07564618649241e3d541ac8d32838302f486987eb13fa2fd47e586e3017a016c90190d30fd633ac75a81751f9627f45fa832d13ee35648df80911a32203402d92031e9a0d347a840919f9602f402d920321a61fac4fe8bf5065a27fc4d689f7196e33ac6ac81d50e720b1c0e08eb5106646fc0488ff910122a6a0e0c0bd101a016c90190d30fd627f45fa81d513fe26b41638fcb065a33c44fb8cb70fd23564539872f0c7e192498091bf002e18140e088150d0205dc286832b0f021f6417a8d7521110cae375847302710b1e7e586e283ab02f402d920321a605d65cf8741159a1fac4fe8bf513ee221465b8fcb1ab24a2c3718faf0dde318c6f88fd910ca0b04229896902d245a487e40bd8fd611b402d92031f96356494589f713fa27fc6758cb717ea26b41968cc1017a2e7c56687411be21bbc7ec8c630c920b044b4886322d2251466a8fff02870cac4b640bd80b6480c6608cb708da35649458a730f561ce43a78ad1017a00dc78d860502e6205205ec8c3198202f43248f1b126a18144b18e4c817b3ad48d5867e80b71cbc539884d0286)) (q (ReplayFast.packedGroup 6 0xb40398d0305f638647a584f7229e21ec0448a388297122401680b500e6244c65b8cfb071e0bec54e8af9002e2e440a58b130df61c1c5d18b6703fa07d451586ab12da375c7d48fab11ce21ec98d85fb0b75052e05a8489002e2e440398d03196e0e3c17d81fb17463d2c23b86f9082a2d9c82285f9009a206426384c10296115c328879b09ea251c23c414b816a122400b8d0305f60e3c0fd8ba3196e2e440398f4b08ee10542fc88190e7e07dc0168a9d03e228ac42c88e712264c6c0a58bd712c6215437c8b67009a4114337837f08360ea45dd8e9f0566093c46f894f1ff5105654e802d1456292a0a2c84d0a4a05143378415016a2a74271809f091200b41bf8073196e0e3c6e288150e5e133414d8017172217ec7e2885717523f5c3d081fb0fb60bd4589441589c61224016837f016a01cc65b838f1b8a2054266829b002e10542a584f714d22bbc50e85fb1fae21ec0fd8a3889ef122465b8dc505360e3c40a84cd005a02d40398d0305f63d2c3f6914f13fa440c5fa81151f8a23241964415891232dc6e2829b071e2054266802d00e6340c40682fb0ff638647a587ed15022db47e29102828b149404f884d0cde12240f780b5196e0e3c1b681451b8a205439785e913861f5417a82f30f3e1424281850700b61c346ea86e100fa10dc21e89f9082a179c6dd80d10b2110562448cb71b8a0a6c1c78815099a00b40398d03101a0bec3fd875f1c321fbc4148f4b218e453a0a2c0b51a060e3c17d8af9082a02d4292884d091207bc03989131a0632dc1c782fb12562d0477f83c1028a3a7c0eb828d09ee37545d18a0b16260bd46b787df0fba1cbc3cf8819175217a42f38abe89ef2be431d865d0cc22e4427b8b849257149442681ef06962c4c0fd8ba31baa1974284866117221f545c2853f12553756292884d1baa270c37082f3088239b4386807c9bab1db43bc8e6d0e19311e2e6914e984f32dc6e280b512260bec4b681150e3e3a7a1bfcd03071e3b2c6138913196e0e3c3d58f3b1cce20546e284cd00e617ec016887f11d60dfc2e688cf05f625b40b88c4699ef19bc8a74c27996e1eac6e287431cce0e3c79d8815122612240b88c2702de3bcc1bf81d719ee239a613c02d196e37143a1838f102a13347338f3b00e6244c17d886110fe232445b88cf11d625b4100837f0192075c9924a39996e0e3c40a85fb1b8a1334039891305f628e46134dcb9a8e3a7a1bfc38f05f60dfc77982bd1a8d309e464896c943b01cc65b838f1b8a20542fd8a1d24d92f6665b8dc50a961d041c78dcd102a17a4266866f00e6340c17d8c43184e0c64790914f01a649b480d856b119a16ac50e8007007629a45ec8200943b13340398913071e0bec50e8a3912d9287635d8741143924ae4958ba912da1d5c8d34a1f8b3e287a5ddca9d14b22eea55fc88512262a7452c8b911682406c0a5814d1f56372c39f8154925724ac5c84a618df647a242bc0b514b22a7403989131d3e1404131814910ad24ae4958b84943b244c80d871f143928e62e68fa903ae3bca50ecfab070524ae29f89e891930a6c8fa8c46857f2fa41148e7e816b28e48cb80b50b5201cc4898d03071e0bec186834f06ca0d9c613831901a640b44648a0b090a2e2c5158a9114de3bfc1e082bf1d3d12162d48c28857f340c18c80bb02d607c406981ef188632dc5258859097217e447388190e5e1cfc6a382bf10723f7c2d4902d069e0d9c2428cb3226e2afc22248c99a060e3c17d8319184e310c0398913196e2bfc5708a6d16123bfc1e080d514563a7c14681d71f562f5c2fc88c910321d3410044899a06309a18eccb71b8a201402d40b58162340c1c782fb016a2db41b38d9b15dd02d605a8d0305f60c341b6831d16e2122437b834f16661a2c5b78cb31e2627a46138b730aa307bc71d448986ca395218eccb7071e401205ac38f05f61aac4b680b516da0c741b28ad2863b340c67d81fb0aa20c7205ac5391a060e3c186836526063b2a039c073157a02d456c80a70152340c2448849184e0d9455481fb159a1bdc1a7902706ce2ac45608aa502163754845448995aa02d456c8d03196e37143978743159a309c0f784890db502d6681838f05f624ac069806100ba0204041805f00fe02d48e3831d03ea298450e8913196e371440a8dcd00b61b044b68805158a17347d48f9f91ce4c6a495c073157a32dc1c788150bd215ac2b784130fde24ac4fe8ac91ac2169c749492b8fde27f44ff8d61135a3a4c7cf85950c862b02341c4590f22266a05ac073157a1a0c209843f0fda27f46b08e9280e732dc721854b0bea2b1403980b115b101ce681838f05f601cc2a7831880e70bec1c785f5196e371439787e9158a340c636896d00e6036c18e81ef0d822b3400b892b0dc101ce17d896d196e3714040807f00ba244c03988b511ce054405a8ef280e70bec4b68a61143a01ca623c6c1188d422621f85a70ad92f661c784771b8209041869099222e22ec5ec87f1010a00f44ff8cf1038a04da833c3fd212d411626584c910313fee02690512152131c26288189f7f17ec65d4f9380f601dc31b4f6d9baa223a712c5e91c4903de18880f69eb70e3498d4f5382060cda794ccb701b11b5e41586d701ea1dd2771c6b11d1b0c1c7174d9782e605dc09c46678e7e199a6cac48515e62cec8368b7e94a7) (ReplayFast.packedGroup 6 0x2a405682c3159219fc34084cd0c7617fc5608f2f15790b0e0048aa90e0e26642968781154a029c05484cd02722b04070859b1abe2af4161882f0c76477a27bc00906ae2aa2278c4f115ba1fbc0048aa913ee00141ab8aac89e30d1c5588083010201fc030805d00be1ffc75c91e2804b05e4012876f14ad13361a38ab1014e02a426644898c86392a20acab908b210521a3c00906962aa2175c0a7015a109462587f085971ccc6a2406d8df634b2004c2eb0f222b4405580a700da2b64165800915ba1fb44fe8cc9049e08a45588343155a05144038ab485d701b456c87ed10620eec05580a713fa3324127822915620d3455280ab014e01b456c87ed13fa332412782291562087c4ff8cf10152288409b42cb80da2b6456a81198f0e314c671400980da2b646208009155a0ebc05580a700da2b6412782291562428c0f780a9064e0d1c0698cf51549002612080ab014e0c342dd89f713fa27d44ff8cc91ac2342c67889ad049e428c17584f703de2ac408c88410012122208cc11915922004562863f260904664008803158a2ad42e48ac102322a9427880d301c2050455e41198ed2167c08c82cb210e3a4a2e4c53f1e821b9c7cd42cb8ed214b437c8d5f201a3abc16545bb80da449a2d2c101234901b603f808100be020c02e806100da2b740328ad50f0e0d3c3ff8ab123c608a427b8c0524f113d668e85128913200c55a406d80da236c2448aad0156029c1a4824f04522ac2036c06d15aa02ac05684f4891301b456a80ab015a122427ac9e11209122646d84f715620d5424484f5129622a455c830d01522a942808abd1d2617244c7450181c235d227ac94b1152029c054898f0b4a165c5529149157912260368ad509ea2b3437e848903de16ec4f088db0a0116ee56a80ab015a39943dc448980da2b5405580ad2146236446d848913c22ad48bb87b689eb02ac05681fb0e86337c61f87b880db02a41ad8aad09ea2ae42dd8e93131e104c1b38091154a2af405880e1158a35d40368ee68b7725444368501a25a13de05580a71cf513d605380a906ce44dc1a78aa515822ac408582291ed913c605380a9027113360858136882b029c0568c3b08f90c7632a865116f50ace8bc82e2846729ac69241d7a2ae088c69084f108bd0546850867a8297072434c87a1252505160028c8681931de43b691d2816b4cec3f840898c4a28ea042c5a7221101ce2d5859f0465001e3318018800b02d41bf8005153a12240168073122632dc1c78dc5102a0a6c266808501123a7c0eb8007048207ec7eb871f091200b465b8dc5071e2054266829b00e636e417d830d143a25b41c08edb19ed001e65b8dc5071e20542668489053600b4039887b016a2a7417d88c91472001c4b64089891200b465b8dc5071e2054266829b00e602240428861113602d40938d0305f60454464831912da153c07340859a063c82002cd03196e0e3c40a8f21196e37141c78815099a122414d802d00e6244c17d886110f621fc45b88cd11d605140048241119225b400282b3000e002c0eb837d07060f140a84007891232dc6e2829b071e20542668073005a21fc475887b119a218445b891305f608046e6931b01920544045819d1b9500160028085000e2a341008c511b9a49ca0a2c66f02961052044c489005a0dfc05a80731226340c65b838f05f602245d68a9915ee05c46e28815056638647a5847705361334430887b028a453a044ccb7071e02240048241063a13d46288a8d056513d665b838f101a205495e854b001209046e284cd09120a6c01680731226340c17d8aef17123d2c23b886110f605160a288b7119a373427a431d816a32dc6e2872f091207bc00b86db063913d61008f2524d1051665b8dc5071e20542668489053600b41bf80731226340c17d8f4b10c221fc8a78fd7116e23ac0fa931b1e4a0542044c48906fe02d4039838f05f6022427a814515f232dc0f781fb1746340c6cd8b770632034c8448b67009a11dc7a584f71cca20642f485f9098a3fd45c88b850a022ea435986828a031d5c71e44f796ee07ec0fb8a9d0cde00b465b8a4b14562e448a791c310322e149988fd6828b02d427a8b13069613d405a8af91a060e3c17d831901c211dc7a58a9d011205143378489005a01cc4898cb716823bfc1e08e9f03ae0a3427b88190a0221ec8a788cd10b2173410086af12d9140665b838f05f601cc05a8489028a022427a8d0315f23d2c23b831901c22ddc4898b411dfe0f0474f81d7051a13dc40c85e901a60c341b684b90bf2140445a88e702a2022c78e855f1a8d140654e802d119a216410083f70d7a39c227bcb1305ea2a7442681ef0e5e47a40bc805904b620d40c984f70e9a1b6c5d144f7805a218443d88c9116e21644b6854502a113d63378d03196e0e3c40a814b1e42105617d8073091200b465b838f102a371426688c912da0a6c43f88eb0cde244c68183190a9e453c15985cd000e2a045ec931a8297122465b8dc505360e3c40a84cd005a0dfc03989131a060bec50588290a020c647908fd7184e153c62340898cde1224016837f00e6340c65b838f05f6052c6e28815099a0a6c0448a0b10523c843f68fd719d61c6a044c0b5011229a4159801715dd0ace2448cb71b8a0a6c1c78815099a00b40398a3914e502262448cb71b8a0a6c1c78815099a)))) (q (q (q (ReplayFast.packedGroup 6 0x2401d85c08e1700ec004870a9103002489a4433807610ca28fc03b0a3d21fe004803b1a9d21f6004803b1c550d16004803b068921ee004803b244121e601d80091f55218e01d909490c300ec004903a90bb00ec00488808493002401d8248828f002401d814690b300247c8485780123e2242ac03b00123da2428c03b1f5120de004803b20910ede01d8009076d079e01d81e68ff700ec5554169801205a23f9c00922891e9e01d80090f4d12de00484b68f7f00244b447b9807642f23cfc03b1db51d7e004909886eb002401d8374883700ec004841a893300ec00484988e3f002401d8fc48e3700248a7469b807600247c142d380760b4a341c03b202919ee01d80091f19004601d80108c7b00ec42e45c9807621522ddc03b00123ff22d2c03b10b1161601d8bd68b0700ec0048bb889f700ec004888689ef002401d893489e700ec004886289e300ec004887c811f00ec004808e89bb002443044d3801221fa035c00900d51346004887a899b00245ef44bd801236e21d4c0090751122601d885088f7002401d887888f300ec0048d8a882b00245de43db9d422cfa1b9c0090076193422c86ab15fe07ec5188ae5009a1efc67e863d1da2412488a842308320bfc4d888d70d36398412843518a1219b21a3c72d09a628ba196c5b5246d0bae73689211ce10b0e97e8b548183002401d891306022f0473e83c11fce43a480384f31f1a023c06280c111d625b477f8385051e43d212ac03b058a3ad441b411f8012333c08f418d86fa0e140b6819a823f444c7c84119801200ec2fa85390e8638044088a07125237cc25e40078cc2001a03ac5e91d9d01060e791e6807f03b408f8190807b0bcc61a403b80ea2a1401d8119007e01040c686b30d562a5454884fb007a1bcc3c0878715321bdc71d87d704aa0d6c65690270db21b6c2688a030e590636196803d807600f41ad8a70807b271c487803b069e137201dca9d058600fc01d8a75007a324c447835714e100ee0c6803b06a229b20c6c18d058729b401dc119007e00ec02087f113fa33246b08bf5049e0b0c6768d210de60b6c54c8a9515221e043ab87d70fb61be453e850d08f90636534835714e200fc01d803d00823b5c3f78a9113fa27fc6b08bf519e20b0c676813515322a5407086fb0eae2a047458a7d08f6113a08cc18d14e20d0c53a8119153a00fc01e87ed13fa27d45fa8bcd1d7a0cb2161c03f0082323a0c6c03f00820b0c54c884315420bac4fb89fd000a2fd40c68a78858704641618a9c85d7453408cc35b06ca21244258d6515322a340248787105e18fc08c418d99da201c54a411990122a2203ac18d151214fc03a803f007600f450b804102322a741758aa10c9a16144c18987196e25846b08bf51a421bc43798a910d661e0454a84fb0db2104c3c38a99068e2a3442387d50a1a14b423c8a7c868f00242f78f33102a17542eb829d098205b47eb42eb831a2a2429f803f007a01043ff8a950d663ee208cc119031b00f4020818d153a0bac54686431df10bae0c68a9d007a01041a38a7d05d638745404347807e00f402087eb13fa27d45fa8d0b0de21f846e842eb831a2a7401f804123323b5c54842c3807e01043c38c68831b01d401f803b008202c40c685a914ee184c20982c315321e1c37989c5129e2004550846f152244647b242c39c6202c20c6c03f008206344c38bf519da201454a418d951a190c01e80410b0501d601f803d0082063454e82eb15221aac69089bf138a33ec4ae807515020b0c54483db14ee2a3432185828587010401f82eb152234844e2895d007a0b0a175c18d153a00fc02086f70dfa2a641758a8d1f4a251c6108d0b0de21f8449c42eb831a2a7437b8a99007e00f402087870de627144ae80751502364c54482c38a7e19342c240758ae601d20c6c7e9002e0466544853f179224e2053c30311c1020e2eb8373106502068678b2880ff1c1c8f44061971e01945c8405f9782094c417405d8c0e3dd2014c00900524504029400980122aa402e836515b10176053821f00be018403f8081010601743f689fd17ea046437791e282331fb44fa8bcd014e087c1a38ab1100e01c455a40ad93ee32dc6d4881281571da452b8de88153188482740a785d6046456a87f313fa35844ff8cf1082a0b0c56480091552020c040807f00c2017402f884d014e0eec7ec8ad1192a20c43c091e90eae06348e340a781561fcc4fe8d611d26104c55c80ad014e11f422689ff19e2105456082c315920d1c5588009155202a41b182f5109a2a9402c813904b6034c0f78357155a13a40708389157a0fd42c985890d1215c2175c07f0102017c041805d00c2046456a80ab157202b405387f313fa358423e844d13fe33c420a8ac105862b240048aa901521bec8e382eb157a164c2c68101026e0d8c552441581561052075c5ab01d50b0e24480ab1572029c05687ef13fa3584161844d08f90b0e0558e4b0c761fbc4fe8d6113fe33c405680a9135a1a042f48e9308260b0c55e85eb0bfe2b144008adc85872b0405380a90b1216642b791fb1549063656080ab1572029c05480ad05d611f455e844d0b1216642d28590815702ac056818d15aa1fb44fe8e91120906362788ab5031a200c56e418d8fda00245548363154a029c05489ff19e226b427b8aad031a00245548363154a) (ReplayFast.packedGroup 6 0x1acc5d5424f975e093c16f8b9d01624c2c66c42df86ca0d6c7f682df089a34045e942df849e2de42d0836715f62cb40708b1516d201344378101026a0b7c455486f8b3a3fb4680858a85bf2c547f68bf50de608a47de424f975e16845b48a5d0b2e0d9458a8c3f06b606b41a7836710962cb453f8d9316862bec815843914be3fb4030822905f20134080812310de223c05b81f1121633245fa824f251e1bcc16f88071256493c620c653107130fe5ce8365069e0d6c5388c27900e202461f45a1984e168427a4c3f94d64c2c4174c27869e0d9c6134c3b8ef23a2a613cb43170e1bf457d829f248a13d42d680b116f2309c8048c3186b62cb227ac6fd053e33bc1b284f4984f17a47ae92bc90a7214c0994c05900e2d5a207c40f0db105d61ad8f6106ca05d25efc8e50b052f6639989cd141a325a5ebc0db01c6293a5e4ca0d1ced2ef64048f609777201c5cb48a1821a1fc2214c4410ea100463f182fd05fe1b2c0088428907f228427d435d89a221444b642f783f63202057cfd500c30d7441f80490fd20bdc0308b93071e0d9458480af1716261c7bd42f7907e0d943d5835b05ed2ee63ff8b9295bb0d0c59b4ad9a3823df24c3c1fb05f20c5c7168d030e9e261a560d2930a4a14ac6c38018907f201c1ae8b8d015e2e2c4018b9306ca2c2448b89b118423acc7bd45b98c06181451c435d86b62c8209ec35d027a2dec3378f610a964af41a78b3706b62c84804903e827b2e4c0578b8b25420d3c5c9854b06ca02bc5c5913710922d741b3813d140a10d6403805a86bb0d94032835b15a905f656091e0815f0d940be8849015e144c5ae835d16da212c5c48b8f107e2b621aec35b06ca05f442482f6815f05f44258b89107e212468e8b5d06ce2bbc5c7851b17260d94584835b05ee201c5c692dd06ba02bc39989e116f6341c08d435d971a2e245c792dd0e660d720bec7e9086a2e3c030835b1ef62c840be91610b7105f621a8b8f0dee0d9c577835b16423dec1b28b090fd22d740be900f204e2dea21ac35b06ce10d41b287ab17760d9c1a78b3717722b725ddcc370a252ee6590836516122bbc1a78b3704521fa45ae817d201e16a45bd80cd14be0404403888f1fb62e3221acf7b0fd20d943d58b8915aa2c845848aef045216e421a8b5d02fa409c53f8a5f0a36104c7f2417d97220d9c1ad817c95bb411c0244ad9900e427c5c9417d96422d745c8836516122bbc0be8b7b201e3dea0becb9106ca05f4024838119661bdc17b417d97222d74577836516120134590864f02fa0d3c2ce8b3704520be46e981010b1618ec4cdcdf10933201c5c6417d97220d945c48803257a2e4c1a78b5d16da2c2459b8b2105f208a4577864f02fa403c0268dd320be07bc5bd8101072e2b6431d8591089a201c5c687910d663eb44cd851509312b666f88cd9171a38ec5c745b9986e16e46568b6d257a2bbc5bd8f6120112b5640182f695a313ec6248230865f1f946108d0b065d1dce03c84410ee62fc42b74acd94ae3b02564c26304c2263a562c3c111292b0660b92d914bd2afe63d8dd2957b250c27d418b8a0a3a1a076c01907ae424455c80ed031609e41c34ab988ce2b0a55ad2d314bd111626d903508892a9655284a2912b22542f246698cd24b42558c07b26252ab641f902695570c942b74aa98c561dbc21d90de954b25542c14aa181ea3ec403e42ab8df2449210bc2ab0046085a54ecb870b262e72001c003097f1e1c782882e800737cc6738a7918be0694279895b0b061e1c54992191b1e204c408817b051e12fc2e384cd0006128253cc6b30f0e47048bc82bd14f24ca254cc78713fa3a44274d1790f6507de0fb839509d12a563c88a5095230a64546c17b0e352a2602d8810950b0b0c7174a818e821cfc25e4a7d8c22263a53cd20913bd17c62ee85d910a217c426847fb8fc627d45e6810d0ff63d3c27d432f865e160212ac9ab04a929d62d284fa8c7b18f445b45df963e14fc590431d84520904789831d0bbe29045bd8b5b163e2bb42fa865305f203840268dd30aae040c42e897494e7090466c815c94e339740244a338452042c053833707920f1c3f18303060a28ca2efc64d0bbe2d744c58aee849b09341278293086529b6114804d12f2236c71f824d049e3cb4149870494d305cc06f8bb4949f161425e4a4b960a2bac5b5898b16b128fe2128c1f0d8e0a6c0ff4a3989ee12f24c5c4590452042c3b38fb913161f8c8b94a33896e3ee2499cb11160e3a84584478d926619343c68b8e814f042c19c403b8076029a004c009177528be0048fd688ff00ec004847e943b00ec0049274942f00ec0048d188ccf002433349f980760024519435f807600241af478b807600243c544318076002421849c580760024635498f801200ec669441d801200ec20e4987807645f22bec0090af925ce01d800919a925a6004803b1e35257601d8009186113ae01d800909d513fe01d84fe92a3002474b474580121d1249cc03b1e1524de004803b126d24d6004803b149524ae01d800925851c1601d80090e09043601d80090219248601d8009149d2416004803b12e5238601d80092061237e004803b252900e60048038803700ec004801a83ff00240ff48d7801249b2466c00920dd23260048e02916b00247a148a9801240ba44dc03b147d221e01d91f68b83)) (q (ReplayFast.packedGroup 6 0x1842fa853909ea1eac02482850106390c40a9207145a2c9458d8ae315fa0e4c1c8874d084a013426980f9218223cc36088d92361020e1428049141a020c4468909125e29bc3728070810728344468bc114dd01be1b280830e061674614834f24fe01842fa8a71100e090c329865100de2834802881125624a4414e839724de0f1c27b815d14aa2a045d3415da32239dc8f1406f8e0613d4041859d101a152c93f8061069e30a41b38a71100e4b74121863b0b162f4c22685f51c7e31fc0ae884b063a40ac08d91390246143434f8f931afa3a64037431d82ba17d429c897910de081417c87330e123a020aec5f50a7225e44378af716ca29b45884083869e49fc03085f50a7213d4381815d185216dc18e864d2576260c65b8961200a020c408431d82ba1c0c61485b70a9613d41a7927f06ca2c7c59a8b5b160e2bb417c8229063a03f42a88fb482bb0d3c93f83650b420d3c93f815c8b4313d45838367166a152c18e8ff682bb018427a864d0b420d9c0ae44f58e0616cc27a8703124621a4024880d06b60d940438e0a90d31c0c2a5880d0162226c491835b06ca0d9c705834f023301842fa854b1e0e046450688110e862dfc59d886915e504662fa853912f222344c2886f1b2a04643268aed160e2cd40fd899292732034705489b8e063aac406854b06b602c403085f50a72201c02d8e0b1f960d3c69784b0912b38fc5ec486f805e00ac2ad47d196622c0c3e88b628e070d3c02144ed900e2b2a1b4c63f125220cc1628cc10bae06744b9413d96360384574404386d2152c09e83690c7e14e42e180430a9617fc276855508261c0c6a5835b06ce37c46a64703a41a090a374c0bb02d6053a276c63f0a7217fc4ba897912522834408881501070a742eb816d0baa1304419882f058a020c0ce871909da012440391e28087010c1b485ff24fe018429c863f0e0628c45988b3b0dd2182c4ba89791d6a34ec3a6874f1252133441982c50bae06742c1470386d218fc2ff8e7d00921c0c4bc8a0d0a251c0e1b4863f1cfa012441785ff100e485c70a8fae8dd32cc470a8b3a8c5f33842c140438086152c058886f06d20d9403085ff06b60d9c1c080490a2618fc162854b0a7228345088979130a26b47c38c2f1b2a420c3558f4d113613ea021c36906ca010c381854b01620184406862f09ea212437447a581c22872374c63f0a7217fc41787810dd20bcc1f883e90ed601f43d2872f1e6630b450380d31252396c0c847a58f4a1f52437c36906ca44dc02147e9996e144e4038a888087152c0588061101a1fa4289835b1c160d9c40684b105f218fc29c85ff1c6a03846d790a71446010c616905f18da1b0414d8397135221bc5d0413d816204f2437c2c512710da64e9898d112a152c289836910dd274e9178895931a44dc1b3854b0162298c0ba929f06b60d3c44a498d86ce26341ad8b22933b221c4b1498d8a9626744378af101c214e4773898d12ea25fc1a783651842240c59c899303de38ec0d5486f90de2e624cec0b100c126365788b5f06ca40e244acbe5167121be2a580b1171214e42fa886f12f2155c1ad8bfa90df1eac4ab85f51492283490390051cee46446a888310e962e5c6f5883d87261c7a384cb6314da2c3a2d0cea100c10d266448b02857f200c1274081849e200c12783490b4216741b2804906b60d3c1428367100201843ff80650e1220f47398081167e2cf458b8ae516622bfc4f480e1009a276c4538e5881034b741e0808110de113415f8ba71bb62c4215fce8101c20afa437cdb517a50afe2ce886f161e2d8c02682bf04522afa437c9db10721134684483d8a722dcc599815f15a622545ba470986ce188c0be45a1849e012440080610ffe019438487e50a7e0d3c1b285a08e13093c1a4804906b60d3c142880100c201943ff92dd06ce0d942d0864d02ba2b6c59e8ff1166116865c08b83166a2b1458343558e4e1ca424e849f0936098c132826107ba38bc4ba8355099a17dc955435588360d521eec30906ee17241aac8390ca6160a1a9c49f093609845274349849e0d3c152c5b3107a1c2437e806506b61ffc96e8e211006012414283c1167e2cf48668b1716762bfc7288c0f1c59093e152824f12460d94618830d07ba02c45ce930b0b424a0a127c36507ba2de405880610a72093c5d28b1506b62cb41a78b4305f23fb47b942a5854a0d541ee8b7910de018429c82a5049e0d241a98fc686930d24152486f87ba02c2152c86f07ba2de405880610a72093c5d286ab131a2d0c976824104520d841528d04931b2d0c57d836516d2093c5d283dd16f20d6c58a898d16590f764ce933d07b926761a783dd06ce093c5b4899d012305f42cb8849012211143fe499d869e2d0c1278ba50d560d9c57d8b8706ca2c54713898a8b5b26742d6486390c61b2a2d6c4f721910f7612783dd19f216b41b28b15174a3fb41a7835b168629fc59643dd94ee2ebc127846d24560f744e98cd8984f1474567c06b12d529de1b28a7710124b1253fc6ab1c9a26da53bc80514ee2e741a48c2725fd29de1278a77100a1ddc00981ac90df0d9458a45a19be24caa127c367049e16841a7836506b64afa16fcd930359093e1b385a116d20d9458a824f0dee2b3c5ce8afb069e21241ad8b43204e2cb41148b7901624af417c80fd027a14e40f790a71c76) (ReplayFast.packedGroup 6 0x24340308b91061a19bc52287ed13ee27f44fa89ff196e358467884ab13a60d6457786bf06da054c286852d16ba0d5c584804d016a11f422682950e5e2b041ec81bd0d3a1a3c09b81010b1e4be214ac7ed13fa33244fb8cb71b22204c264817b11020a6414a415380c22e4448687ed13ea251c5c7866f13ee32dc4e983590d7e0db457789fd17ea4a4c3978d911026054c5c583570eae2c24511ceb31719054e0bd8cfb061a291460e81ef053222041cc8c0312321f843f186b10d5e22c42c2815302064a040654295852a3cc24e9c389236a204c295872f252526ae1ac8aee8af301845c881271e62042c35f81ef19e60e7494044ab928e2e3c17a84ab16ba2c2416d806117221fb44fe8cc906b22bbc11490548a171d3426644ab928e2e3c17a8b0905da0bcc0308b910fda27f45fa884d0a5a15e4003859b0d4e07340e48eb300fa00645c684ab08c6142a2bcc06117221fb44fa8947171e19bc1ac86bf06da2bbc29682f51612342c5e689fd17ea27dc67d884d148a2dec4d587d50df22e2c2bc8a32935701845c8835915de2dec4a38b8f05ea2c24179890d061a29143978d9110ee17a40bd89ab00fa278c3bc84b9171a2e2c44081f91e7926ae29681cd0e1a021431d8f131c35068e0308b910fda27d45e681a2867336b454841a3879220cc0d18339045222924d3c4e710fd251e56e80611722317c3c3882f034a1fb44fe8bf50cde291479c83571612228411489c910fd065e0cb81c4921b2e4c3ff890d171924e659b86bf178924364018b4b06862cdc1ab8533161122961ab8b088d7f2d2c5e686bf060243a2163c7ef13fe33c46cb82c69137137445f48699e4a211e3558c6112d11fce5a5800513ee02ba3d7c06117221fb44fb8cb7148a1e1c4088e1f098a2a3230ec177110115f63808e4089271adc2d2440780c221dc5c843db8fde27d43d7812f14710dce1e983f4830b01e42c9818485bf27fc4d684f5210625ca12acceb09ea0952129c6ad1f9d072e3558d2103822b42098c13101022d0c1b2835b100647e2098c13104a62034258884722c22cc444d866f03962cec237836506ce0d6c58b8805166e024459a890d06e504c6129889b101a12c4098933d166104c659c8253113620342588b3b06ca2bfc1b38ae5146211b40988091166904c602684590c86372441b8d3b0f3a26c44d388a5128e3dac60690290afa104c3f98cdd09ee3fe401b81a10bd243c4098425391360d9457f836715ca28c47048b3109262cd422c835b162e0b7c59c825319b635ec41b89472052104c6a5840685bf226c2498b35090a0b7c1ed449386b6124c5a1861d0dee2cfc44d836706ca38240be85e914e2201c59e92010b61187644d83650b2e1ff41ad8d65035a21240248b3f101221a2191c597019a15b419186dc8927226c1b3836500ae1874406808100ca124a30ec80d01020d9c0328b3f113618740be89388c3b20340408065167e226c30e8868931b106436343db87b62cda49cc25319b1226e599806f010202c45a18065167e21a659b8d1716711a0e4d58a0d1d6a19e440888150d06131c42c470f84c628e2384d1ad16ed1c0e66287b08dff038471c878f063e0bf42c2839509791b9617a8aef0c9e2db42968b5d0a4a14ac4268a570dca2b342f4869907ea41f459b87ef05f227dc5ae8b6d18da340c83a8e39171607bc64f46e58e5e1d643b48b8d17161ab460087f08d8327dc1bf824916411afe5778b4b21160f041808fa713f11a4e1c48c908b6f05e41b185bc899f0be426745b3811e23ca077c52d0b4e210431186a901de1ffc774856b039a36fc03e8aa31551168637c843f0b4e14b42ad8497041e015a078c77501e215b22adc5a71cda44622a8c49b0be6175227ac9ff135a404a00bd2dd002e0d8c1ac838110063fba00bc4bb06c6485495a92dd00ca44cc3c081cf002e13d490b87ef13ee27d467d8bcd0aa2413c566872f0ed23ebc7e58dac8aa3073c96e88430f22189c61a8a5705e60d641a683f51596385c59e44f58a5a44240edcf031869005e96e8781002e30d43498f02802f167c2da92dd0976073c032913310862a543c084f509721dbc295882b1b323b3c95486a507120e8c00b8acb05ea18ec7f78f13256a0bec3f889f713ea340c7cd8d0b1d960c647e681db1e2a4b8c35c8bd689eb4b740329133159a1cbc3b48faf1f960d645658363214a4ad225dc1cf0c4616ac0548ee9231215aa1bac84d0df60bd437f91e8808b180c02243498a86105218ece3f17b2090a0aecb2701c22bd2037c35b00dd046600c85250cc218e2041c31b11f224047178c7d0d7e156a037c34f06ce0d94041870300de13d42a58939016204643878cb2810749fc03085f50a7213d40378365010628344da8979063a05743558daf15e505762fa853910de2c9458d8ae315fa1ac40ae909c863b17d429c897910de26d42a5892f09ae12ec17c830316362b8c57e8c1f02bb07e4382408380de13d41b2927f01060db403085f50a721eac9039005053a057418e8a2d164a2c6c5718afd0e9a01345348880863b2a2438a854b01b20c7425d82f91c5e24b43f389b112ea2fd44879007069234d41ba89b6863b293426b8a2f099603e20aed27f00c2481c802829d00de17d4544871509ea0d943d58ef101b21aac35b8a4d16c22bcc5868a2f0e0a132c2638c6e8107))) (q (q (ReplayFast.packedGroup 6 0x2b341c483a316960bec70c8b6d0ffe10a42e043b180c22e440a98b2106a2073c57781bd0bd2188c34b8b6d0c9e1fbc4ff8d9d19e2214c789435181de054c56a8845052a1e041a88c3507620bbc41383f486a3211415b866f10560e8c27442b780c22e443f5872f03122e4c0778b8f052a1e040a98b2113ee27f41a88cfb1d2207343b28775171a2e2c6878df323821e8c3d984e7034a0adc2d982b286a31cbc0c48b93108a03bc5c782950f0227f47488703108a03bc5c78629186a1d941538b8d077647020c4c0ef171e0a543c08153164219bc0308b911b221fb44fb89fd196e3a447338813072e1322077c29500c22e440a98b210cde2914077872f0f7606e45c981890bd20d4438689e30ef21fb45c68b8b1f9621dc6fd89f7144e12044de8a8d061e15345d943518c76393c14a41b98f761ef4426876f17de295c31481cd07ea1a9416b81b90a1200620c4c0ef0e5e01846c88b9081df0d442f480ef172606245ae81790a5a21340a98b21015e27dc6368cb71a0600145a58553080e39b417988110fbe1be421a455383122d7414a87811a020dba203cb6d00c22e44584852d15de015c3278da10aba1f9478984131c72166c24b81fb0df22e2a1a8c06117221fb40c48b5d0a5a213480c80ef172605e458482950aa6101c04291d903920d42203caef02a62c8432784068aa706245ae852d109a0a543c0859b1a021a7a203c06117222db44ff8cf113ea342c4fe8bf513ee340c0a98b21052a1e045228b7b1e2637746458db70c0e182408289350dfd03be0308b9102a62c840c48b5d0a5a2134203882b20320e241d18aef01de2d2c5b682fb1c31101e0308b9103122d740bc8b090a5a21342f48623186a2db417987df0df22e2c3f886ab02a62c840fd806117220a543c089f713fa3dbc5fa8da1136e2bbc1a68b3687bf21344568acc80db0bd403643399fce3e9c08184148313062419c8b8c879f0be4874433980c22e443f686b3052a1e0433789fd17ea328493c86eb08ae20bc41881a5058221fa0c4c0611722054c59087ff172606243f6429582a62c8419c8b93052a154c5c64295852a02ba1bac52d0df21f5214ac3cf07be2e3c203829506ea2c2419c8b9302a62c844fb89fd000a18be5fa85798f2a1acc6308eb31fb237c424cc1a512e50a5619c8b930cde2e2c24c8b5d0af22e3435682948af3054c59083391726154e057818993ee00140c4449987be2e3c19c8b9302a62c844cc8b09015e27dc67d8005122e12645a544ab81a20d02203c33917260f7c5c781531642101c295903d0fe5101e1c484ab0e5e0ce42038b9289570e241ef8b8f06722e4c42680611722054c590866f148a1f543ed82f507da0bb458487ed197605144fb89fd13ea17a45a58cb71a062fd468586a5207a204c31d800709722dec2558b8b03f626547958ded129a315c2a9871a895701845c88833148a1be45ae8da51df619cc69d84590fc2150c0d083a90de10ce61ef8b8f109a0f3c2558b8b0ed20ce452b852b07d21f6a19cc769109a15e419c44ab879e0f7c5c784ab109a18bc34e85790d1e1f341fa469d8c5e0f7c5c7884d079e01845c881531642076c415872f0eb22fbc5c681cd0d5a0fd417a90a5161118be1ef8b8f109a01845c8815316420e241d18a57169614ac3b787db05ea413458444ab909a12ac52b86270a561dbc35283ed0fb512ae42684ab0af22fbc3e68f268af314ac4268d99159a1f4c33244ab909a076c415870d17dd0f7e2558b9310062d2c3d581531642021c2bc83df06962cda2e0cb8d00c22e445c586ad0e623bd48908dfb082617043a88b6c87bf0f7c5a5457989562ee2274c06117220d2c1b18938895712ac0a984d9948a02bc3608188899301845c88a45105e20c426c84e90991136630387ae899313340f38e1e89572e34399806100062e421efd00317190f3e0a98b2100c22e441e78b9307be354c5c78525013212aa1efc4d907760f7c26444d987762134264cc5f171d0f7e0308b91079e2e4c1ef83bb02a62c8433792930e5e36443f685e913ee27d465b8bcd24ee20c441983cd0c762cdc35282f9200e1fe47a781cf14ca27e21e7c3df07760f3c6a98b8f2526076c3ac8bef171a1c3431d9246879f0eec0308b9102a62c84264907d166e0be404c8b4b079e0e2452b852b171e44843f689f713ea244c5e68eff200e46cc63287f902d618bc0cd43cf82a62c8417c884500c22e4452284d918be2e3c29683cf16ba152c3ff80ab097637a45c68b8b15de1cbc5f786ad02ce1fc44fb89f519f63e6c5e68a8b0f461fe45f58423083201ac08188f689b3189c26c882a879f054c59082f900c22e443f889f5179a2fa458483630dc902661e780988993149456c8b8e895705145a5437f86fe321a19cc1db0ed220aa14ac06117221fb44fb8cfb1716375c65b8a45171a016c5448dcd06723cf20a9c15315b9068e82e83da82a7251c5c7884d00c22e4448681530f022f045a58357161220bc31d87ed13ee27f465b8bf5034612ac6c881c90f86383a0d1c357161226ac0308b91121a1fb44fe8bf51ac233244fb8c6d13ea251c5c781530f0220c41e3882f0c762f040d1884d061a19bc14a8b5d0a5a12ac0e486a50d4e17a42cd85a7102a2dec5b6812f023d12ae3d08a22852b01348ca887f0af20a5c219415383460ca44a38b8f109a) (ReplayFast.packedGroup 6 0x38cc09841af80c206bc0118049010200144c189d7035106be011804901020014483834f02620f04897417580c206a4011804916462df43ff853f049e05d40028f7e80df01bc04081ad804633fc02441a9835206b45ac806f049e02040328b65100201844f58cd8835b008c02481ad0dfa0a7c1b287b4835b06a40118049035a0d941ad8923070106b61a78023009206b41b2835b054a0e020d6c24f00de4a720d4c1a906b6008c0248b1b232e008c0248081069e0d6c098828516360f040028365120e2fa458141a9a67a0d3c011835b06ca29c20bfc87902a5042629f857f125e04244e6813a82fb201403041538be217b42ec413b8e522b2439341239002018208ec5970ad6478409d817c819f01348c74023900e008c08e81751f6a054c0918023023a200c1278175019e01bc1b2834f0262201c0bf8b0f160a28a499e836716062b846228985086237220bfc0cf069e04c4401824f00de0be40118807045205fc0588f131e2a25b44838367243905fe0a9880706ce2f9c091933d069e04c40678153100e403c90b8dc882a7048c401824f00de0d9408e834f0262033c17c8023100e2df45cb8b6f16161acc99e836716be304457841238046137c08ec3651012018404080cf023a06b42d48023100e0d3c09881230a7e2e045838fd314fe3acc5bf86f7063a2e0a091c081019e04741a7813105f2008c40381231f9624b45fa8153267a48b47598d1282a720343c6824282470184067811d035a0d9c425834f02620be41868023100e1bdc61b92dd126629cc722864d20b104761b3808100de033c1a7813105f2008c40380b11e26292c4918e72819f008c403835b163e2c9c6f880bd8c9a010a051c1e9054102462e7827e80ef2f7c1334023804601dc42480908047201c011807700ca093c037834f06ca3f2c09880b1242a2db451e8b73160a2dc443289b7137e0d6c46f8b1c812301dc7728023069e0d9c04840779006008c127806f253a008c4038777049e4b741b2834f026201dc0d680bd00c2028c6ac8fcb08de26dc18e8b9e8147008c4039249049e3f2c5d38461174101de0118043100e4b743f9404390120182011c365004602c4403834f00ee010c3dd8077004602c40308807069e04c45b98b0516ea17944df8cb7057e2dd47a28b6e80ef008c0588061100e0d3c09880810b3a01bc6148b731e2a2c145ba9215063a26da021c065049e010c3de402386ce165c03b84390ada299c403834f1b7e3a1496e80231a023a1a011c0770872165c533856d1b7e382419188091006442c0118807013a3bf40678c151dbe06cc05140cf813a027c4048e0914ce3a14401856d100e0d3c05981a9036e033c051c6351562028c14086df064a0e1a067c7f71d6101de1a780771c12033c1b0811d0246027c0db846712dd04762cb8bf2819f01dc7048597069e0d9c0668a5f156a048a03bc0cf0b2e201c0bf92f7023a1b0c2b6856b02a601dc30f818f0c4a19a40508281070e0eec0d783e3204d06be40386f72521054e0bf92f70fba01f41d2817f25ee1f7440480610b2e15ac2f4856d0d86047408080cf06ca06bc37b86d50da2200c79f8531069e093c40392dd00fa0a242cb8131207a213c003801912de18cc271844d070e09740a982050b621ccc6e18b0e8b632e9c588916b18c5054e12785b1069e04c417c880725ba20bc41888110ca60f1c5068a0f011e242471f8e9111e60cdc0a98c63174d054e0a987b28b63201c96e8b270d661ca444285b0835f165c55681ad1e7d05fe2cb8c150b1a14147048466819f165c0bf80cf01a21b0c493417f82fe20240d789fb036630523e1ce6916f9137e40387c28147137c051457f8a7e3de42bf47f390ca1eb23eec597264d05fe0bf8183182d1f0e0ba82428f7b397c5b947bb80de0afa3d7c04916a91e2624f849b149d1d9617882ae8eb313349054189896e0bfc0c4470b8dde1c0e11881dd001e371a37fceb5231a12f2372ce6f136519ee63283010182002c33d46c38b2a3b72360c7e10d86358a34ec2690319132617f85a481df27dc65b847b105d02be37686f30d6a117a030c0af1726200c0578b9309922c845a582fb00c22e440778b890d3a1ffc5c687910d662ecc62e8df1158e3c946608abd1ffd1a762648b4b015e2e4c3ff8b8d00c22e440778b890fd627f45fa89f7110a1acc1c086e30f221bbc6318fd9158e3c94120841b17822b440ee845324d502be2648b210fe603bc5c480af198227f45fa836d1336192434e8807171a3f6437786bf858225ca34ec0ef1712266c32480af1982132459089f7196e3d54522854d0b06201c5c68045090e1332340c2d30d01193e16282de8c530e543a5881a8b831e2438545198a3223a22a9c10310b915361e38d1a87330a7448c896313a20e64033817702e615343a944c989922e344038b4b00c22e441a187ef13ea2f3459b8fa3114915362ae842502a113a605c85c889cf180c39f8d9089b31d041c88876899301845c88add0fd627f45fa83571d662c22240c3090b4910d621390b0885306840d29064880f164c50043b18de61adc568435189ee41a443e42b79196080214ac52d0df21f72077c295204a03ba0c4c54312d9054e11482b281df054c0778b8f056e2e4c0c48733171a13645c742b7856e03bc5c780611722054c590884506a2073c57783b11056)) (q (ReplayFast.packedGroup 6 0x10a2e9c0130f7908661af8df082a708640a981af06461cbc3d882a105e21d0439f85d30f5e004c38186fb0f7b0e045e087bc8fbb2f0415f4703869e1b64220870306b60e043dd87bd86860afa3ddc3c117f11c0e192863502ce13347ec8cc10835174e19185d3008511c6114847084571acc3778f2d1bfe08ac3814077857a01da3dac4390db11ec60918793869e37dc191450f809a1acc4538949137e143c37586ef1072114c10f8951077628823c6c0430f5d1dfe3d787779be21db631f80428ecb191c6f8476385f61bf239ac7370e6a12f2399c8030541086610c8359046e1cc617c862d869a0afa10cc2190586010c10c82bf05f208dc161880306ae0d6c19182a1069e17bc17c83250c7e18b4341472b8c7e1a0a389d19d053d086610c871303a11c862208aab1b011c4e19182a10e8208143f2834f064a0bec17e82ff0f5e010c2f7863f0e261e242ea896112be26a4508882f1ff211ea389c2a10fca0c2c503882f1252497a10cc80304321eba0a9c6bd07c6054c37e462d9c7e3aca308d1d1057d174e6fb834e8b9b2184418452f90863b120a9c6bd07c60d7c0a9448b8c7e048a0a9c3230e7a1af41f1815309161ab41a783250026048c29c85eb125e20e44c883c3078a29f42ea448b86da0dee161821985f607461a1823682a71af41f1855b049e200c3d7812306be0c8c39e86ad069e0c94397801303a20e241d78a57046e0bec2af82bf10720f0c1e2815311a624bc4af89cd0c22263c395837b0bb9054e39e873b0d5a0c9429f85450a8e09fc2e7829f02a626fc3718a87075205fe1a5835a82a7258444281530ba617340bf415392c2244c1c1872104ca054a0e8c01310061ebc1af88430d7a0c8c415862d190a18ac17981d1013e027483b8d3d0e4614bc8218707091615b42af82bf069a0d0c5f8821883a3210c4158c8505e618b41af8713069a07448eb83f48e27200c3d7835f0abe0afa388ce0506451c2642884d08dfb200c3d7417f8e561754132854502fd16be4c7872a8b43035c2f6455b86460a9439881ae85e30c8c39982a4850f1acc3c98c4e84171bec178820b0fae0a1c1078764850f0b4414342ab855616bc61d42ab8b42156c3b682aa8def258490989e9060a1e2409846d79bea1faa336c7ef046d183e17d860e881b1ecc26387b685cf195c2068efa85670acc17341318fca04c2197c7e3065d139632184e48cbf11644ae465d8a724bd2001c7330005170e2e1866c8cb7170c40546378b8618da259c5c313f500862e1802082c7170c259415b8b86058a030c15b00c1186e30d806082b3056403044ad895a018230cc65f00c1185e32e80608c2b196c03046138c3201822dcc61700c112a630a80608597184c03041d78952018208dc7330f06146c3d889df110a29e44178649198227844a58cc324320b2c14785b90235003e00781d6883b434420e466b872220f229ac0791f4114c629885348cd348a415046358df645622a8c5390aa118ce0158bd6865b0cb4246461f8002285a2f8c02d126917b601788e083ff00b40ff45af8b5e1d8a012c8450049179e2d393368bbf455419245cf8c56078a2dec663143d16de6ab83248b63323419245a998b20c922c8c5e700c104463f5845913ea342c8c981110f361e7441f44f98e0e1c0470544838b2213e424184668b3b37c41914597854a0d3c87b829e8aff0a6c4544013802644ca293c0130b6d137e00987088923004c54242c380260b0a004c013001101ce0098072890b004c776446b8026416a230c0131e39111600989888863004c50a442d80262862156c01305590f8e009922687af004c7dd43b58026492a1d2c0130cd50dae00992c686cf004c93340ff802603fa1b2c01324f90456009811486c3004c830435f802635ca1adc01316250d3e0098b9a864b004c52c432380262ea218ec01306d50afe0098b40854b004c5d642a180262ec214fc01316cd09fe0098b8484fb004c2de424f80262dda11bc013165508160098af883d3004c38941af80262e8a0d6c0130e2106a667d89a2833f2f4459741758c7e05f20a4c8070f5d04c62ea85db033e30f2061cf670a7e030c888893112be175a02ac70700aa16d4235411d802638fc67587ed085903367e587ed13ee22143948b0f173e429459340b18a4e1242040c2ff0f1101be13e83d7046d01962aa855701be2382024c01314b22d545d4814d02921e22011c3af076a1b5a009c35b0046012403280b100de0d9400984850701004e0378849002602043fe401380ca02c41b280230092020400986130701020603280b106ca008c02485a90701004e03280b106ce20040d4846d0ad6159c00989e5100a1dfc6df406f80460d947a8406580ca19bc0d6406580de01940408b6f06ce0d3c011804902620f042cb8f0f164606a423680cd14be040419a8365120e242c0028bf5049e1ffc0d540818b3a01bc08e808100461eac8dd408180de008c0248081163a0e3c5ba8c2906ca2dc45828987069e04c208ec59d109606a4236802300920d9c813834f023a0d940668621088a10e496d8e5c80cb01840d4817500ca06bc58f8b270bbe193435989e680cb01840ba81a900462c8c7878b7d172e0d9c29f845915e2276c0d4802300922e641b280651616093c0dbc00506bd05d60308023009205d40d78b1f0bbe0d9c326834f15c6) (q (ReplayFast.packedGroup 6 0x1f411b82f3000a270c4df86f906420a7c3598c99049e164c13f415b909a1eac33781c906961a940dd835b068614b40908237053e06dc13f406d8f5e01b410a801902b614943864215909a20ac15081c90d4a1a8c1a1852d046e0a7c1908005049e260c2c981eb93ae09fa036c84d00da07240ac87f480db0064292870d155e36ec1a58a1a803f007c02140218a5621341a083e907d6055c01086a4806b2134036401f8e5e14bc03c801307c6054c01a801e83a71c4c13f4035869640f4295852f068608dc150884d040a0d6c01a80d102ae001c352869f037a166c2c9829f049e013407085390bea2ed20abc2ed05aa1f6a068d03d0a560f34426834107d6413c2c386a4806b40f4426832304fe14fc326803505da34b4051c6f9087900d681e852b109a00d404ac3eb0d4900d681e884d07d2008629587db25be1ea200fc15300f21cbc29783e3068608dc1e6884d040a0c8c00f83f5039a07241a5835b004212cc1c3827304f207ac03e804d0ed60a7a010c3cd109a0d2c1ad83f5039207340de8035012a4a4c295807d04de0e1c16c8021043e0cfc34787d70a1a1be414f86b31f3a120c13f4095814220d41688341070e0084068403586b614bc15083cd109a2b0400c84fd0a12270c11d869f0df20d0414f8101233a013413f81370b26229c1278c6d0069007e0a980790e5e14bc1f183430542004c1e68323064a0bd417982ed086e059c46b801f042a0a0436d83870fa608ec3868341000e025200fc437039a0bb41a183cd06460c940e98851095600640ab83870322028c00f86db0dbe158c3fe44ab909a1494386863b000e142413f8375087b1acc744829e886f0d0c11b820505ea0d6c17682f3079a213403e852b0ed60a7c026843703d60e1c25981b31d3507ae10280a303d6360436f8341049e104c08080e10a72061a21bc21505021b7c1c3823b086e12aa03cc7dd00f2010a133c5250c2e1a92058c2b104cd01e63ee8733064601e43ee824f0e8220140588325150222c421e46f7878e13da21ec323057e0db429c85f506b60c9475986f7137d02c600982f102a62134402835b00f2093c2fa83230e82016c40685390fba0afc192872f02ce1acc3e0807d0a5602c421e86f91d66391414f89bf05f20c0c1cd8c6d046e09fc382839d040a0f640038638887b14ac19186b3109a0d6c29c83250fbe1f541769077003214242839321065a0a7c1cd8e451d6609fc18189bf0c7231b43828204816314ac426835b049e06f40e481cf040a015c06f880b0df210f41ba87df01620bb428380188f83059c426824f0a7201ec17986370f8206f40e7820501be202c40dc52d1bbd202e102824f25360a7a3e0c84d22be265c69e8ac100321f0496f86a490131bec42682f5039234b44cb480585e2016c37d87dd02a61cbc42682f502f234b469e903d07b21fdc0e68ecc900336c411b441188222efa3eec0130fba1eba3f9c7af057e0a9480183228f7b3f64191443b89be048a03cc7bd08760a7c0a983230e5e01e417882a10c462b3409184410ace1d9e2c9824ba33a09fa03cc7bd02a61d9c125807900f62802125c7670e5e1ef412582bf064615b453380d3154208dc17c86df0c6a07bc1ad831b18463aca3b3c72f0f7a092c21d829f057e054c19185930b5609fc10287f31bd20a8439f8767101220023b3c45913161d9c1ad898306ae40dc11b48019bd20a843f2853f0a82150c165856f01a6200455082369003042c426829f100223e44808bcd19e22fac09a91a3077601340de8cbd06b520067a5831b03de17c440047f38b5608142c9827f0fe614fc09182a1100a20263f287e10b5608142c9827f109a304440447f38b5608142c9827f109a1fcc4c5880980da0d6a3f9c5ab040a164c13f80ab207a46d415087af046e00144c188b284971ef421d82bf02a61cbc22080ab05421fcc2c985ab04fe08141258805a07a46d43d78237000a241c845424b857e16ac102859304fe158c220829f04964b2411b900f10031fdc1ad47f38f7a054c21d872f0fe6110442682bf0646004c12587f706b608a475989c7121e1b6c3fe880500fa0abc4008565259208dc17c8be907760fd40e7831c9003213440081c900e21ebc1378ac100321f0496f869e900b0734312880187ea1a8c1dd8db48ffb213417987d31cda36040e686a88fef21341b186fb05ea298402c8d3d05aa096a125c441109a1b5412582f514c218d469e82d71e4d092e36a81ef109a0afc191835b04523acc4e3886d04961f5c69e82d707ea07340e789ef0639092e16d824a8fe70c8c0a987bd08760afc3fb86b30fe51fde22091b5207a1ebc4268323059615ac2af863b07de41cc2929091186616423f9c44101560a848da8237207a1ebc00289bf120e213415f872f1cfa18ec326827f0fe604042c7844d1a7e378c2838a6106b51fce7f382be8f7b10ec15f81530e5e0f8c235855b0c4637a440181230f5e0b0c1e084bb159a081429588a304fe164c48a8567113a0fba21dc1530e5e169c3de83e30c46159c21d8acc8f7b054c15582f123360a823c9c9c32015174e6b493112041086637d820682a71e4c02187af02a6174c3c983230d66004c127834f04320a842ff8357046e03fc7618a0f0a7a14ec417883111fa192432387b187861dfe279800912b6356a2e9c323069e174c3bf47038a72) (ReplayFast.packedGroup 6 0xa7c191801f1dd2048c3b389ba803f054c4268083049e02748ec83e3003e164c2c4869f22161494233401f84fe0c8c0a986b30106093c04e884d20e6007c3d7807904760742036c083049e02740a9884d20e6007c03c83230e5e1a8c1ef859307c6004c0ad884d0d4a149483e852b20e608141fa82ed00d9020e04e8153109a01e4397854b012a020c41582a101861a941a1852b0a4a08dc83e83f505e60bb41a6807d0032081400f84450f5e048419081590375030e04a872f02a62134041882b07c6027403c81cf003e1ebc0e883230d66073c10281bd109a20ac1508005071e229c1a5835b0a020a7c0c7827f0a6e0ba2041c0950a96054c03c872f0bd2030c2dc8c350a720bcc0688157037a073c102834b06860d6c11b80e110161be40d781fb0ec6020a0abc153018630d417985b90a7201e42f48095109a0c8c1fa8343079a08dc1a687af040a038435991cf195d034642687df13861a640ab40c387c6025404e8153109a01e439780c3053e09cc0da80d10fbe34f434c837281a317a416d82f505e609e41a680d1040906d62f486fb069a08140da82db05e609e4068c1d10a720d6c14f804d06461acc15080e11dce25d44bd8e2f1992094418780d0836b1bec1ad829f069a0814026884d0646074407082d90f5e0f341fa81bd0d2e04e40da88aa85b30d6c070829f009a0a84002838f114e0e6a139c3230d6617a413f827305b21e0464c89bf18da0d34102834310010b664268723233a09e6254861300f909ce426852b0a4a1a6483e83f505e601f48ce861281870f8c04e8153109a0c8c397852d0df20dd43ef82ed031e09fc3d4836f040a1e0439781790a5a1acc150873f0e8217a419284e30a0e0cb413c841302ce184c7068a81099a19344ba88b11a1624a441c832b018634c420d814e831f1be4426852d0fbe0bb40bc836f00ae0dd42cd83e6812b02740a9884d00f21cbc139809519060f8c0c7852d0df2166c3ef83ed0d4d063e1a5835b0026320c1508389053e0d34102804d031e0e7c1d587af046e001419f88a7078a3a0c41c418f831e0d2c1a6820506b60a7c64182a10bd20e24191807d0952034629c804d064a0d0c11b80e11dce1c5c5da897512fe0bfc17e8c21115e1e546318135032a24aa04ac07906960b640a9884d0e5e02541f487d6812b1cbc0a9807904e60744186801305b20e244269077012a0bb416a834d0fbe0344102852d0f5e038417d831911f20cfc488846123e1025604e8153012a006216cc2d9071201e437d86f906b60a7c1a68205003e01343d781d105f603846cd890119e20e6e2808135032a0cfe1ad82fb1b3623fc47e8bf506461acc14f82e90a7214f429d82870f2a004c3bf4095909a149404a42e981c2183a16cc273013a054c426872f07c606bc1d183af14ae0f7c3d782370a56073c34f82050b36038414f871d050314e409142798a4a21344e187d505ea0bcc283807d0952136c326832d240a0a7a139c32302b71acc13f82730a6e056a139c153049e09cc1d791b5075a0eac1f186210e4109ce12782790f5e054c13f823704e6188c11d4273846e093c13c87af0e5e054c04e827f04e62b3411d427384e60ee213cc09d02a6213481e839f0c4247ac00f42738a4609be1f583de8477004c0a983e305420aac0028d33053d056e03c815b03a1085642686a5076a0fb46ef415b84fe0e2404e815306461cbc0ad87af207a0e8c1f18013042a081400f80e10bd212a426d8db10c9a25fc0518903259a1b8210ac52b109a073c6b586a5053e0e6c254415b871201e417d91cf11f2366c050c34d040902760a980790e5e02741f1846b0141055e83e83f481432134050800707a60bb41a58157159a20ac29587df035a166c1f5910881430d3410288030f5e048c0d7827f0a7e0d2c1ad8343046e0bec8e781fb11f20c5c71c83891bd2093a04ec15300f21cbc04e80a10043213400383d305da055c566882b0042161c1f5904e82af1a2441283f4807b213429686f90ed61f7c01e8acc81432134091827f0a7e004c31d8323014636640db90770b8502760a982a102b61be410a809d0c2a01e41a6829f0c762134397823b02ae0d0c34280a0847701e4150815b0df21bec1ad8215013a054c30a829f07a60d34102804d0c760d0c11b80a10bd208ec12780e10a72155c8c2897e84771854174865a814308dc009820506461cfc3a08153064a007c3d78005064226fc41c824f18c60a1c2c9844d0e3e3fd42c681670c190276009829f02a601e41a6809d01420c8c359863b04fe170c64c9205137e093c165801f0f5e0d0c0028236842b0c8c14f8153000e09fc10a8019233a185a10ad19d0c31056e191879100f21cbc0a9884d036e41f419182a10d661cfc3a0863b064a056c00c82ed069a1f7c102852d06861a14347829f046e007c1a583f50f5e0d6c1c48005137e49e464c8c63050e20e413f8453078a1c7c30a83a901ba151c30741b78a4a14243ea415b8646213430c866320ee09fc1ba871280db213441582a10f5e0c8c192806d077641f429286a5068606f41f282371386001437d86f9114e26fc93c8c6306b60a7c41c9157044e01346ba8e8301aa24aa036c7af109a0c8c036815b0b2206dc00c84b503920fd435287d3081d06de42685250a061c34092415b909a20ac150815b00321494386869f0686)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27dc17e82ff19f631b43d186cb0ada17b22d7c79113ee27f44f48bf5060e0c243ca8c6312560f1462045878f2219343f8837793ee27d4442896d1dc620e41e183c506ed15fe3c885390fe227dc4fe8cfb18da22144b68ea317ea1e8c2b6857f05fe1bbc3c488e31a82301a2bfc56d084e15ee3d184bc8adb14e42fb90f88ac72c7c56582468abf185c3d4455b81be2b3a298c78106ea485a291c1a50d7d136e30a858888d32d4c52a8b3f244a0c04803885712d9103620684da886b160c27b84cd0e8a10d2063c4b70b06031c4aa84688a2314dc41891b71bf21afa0efc1df046111862ba84608a13107c53a45038d5e18ca27eccfb18da25b40c08c1e89d3342c29b867320ca496c77184e889c7186400c44db984e1eda213c539084e4682087c657021e15ea26ac7e305f20c0c6018a3e899314e4328871f042317dc108413381aa040c09944b59702205c5b144b385fa1322255c9d716f912a6192807906461e0c09d449d85f6214443c88e71eb61342241c44d039511e63ac867e88c319c40c44455964e2c6c8ce8b1e81e31b44078444598be36f2221cb1f164e39d459441ff861217220ecc1d903fd0dde1848377180e127c24e8a74887b2e845a98ba715ee2cfc5c183010d5a228a21bc247105e18fc5be440f89aa14c21f7cca519a22df21f5c85109f50f9e0098e3687cb0694873433f8c46203403c8a510e5e21144018acd10562d4425c8389067e2bd41f28c2b1d9637042bf43e58c461cbc5668079067e2bd44018b5105f6211441583890972048c3f591210ea2291c4fa80d301ba11046858141173e46cc5c087470656478a0c5c09f03150f7638a807900120e9c1329243137d0e9e8ab800886f31f941bc85d686a71c5403c83250e4e0d4c394437b849e14e438a8079064a24b4497883911fa26441e28729027617dc23c4355857e0b4656d87ae83b71b7c1d38326812b1e4438a80790d660c941f28205012a076c2dc8623049e14e440187af06aa27341bd892e83b7076c3b1823710060d0c16141db853e0f9410288410f221acc38a81db10061da409187af159a3b3c415852b006a08dc1c4835b08861eec13f82bf00420fbc2c9824f0a720ba20edc1db05a20a0412742d183b60a7c0d783e50f221c5403c86b3064a200c09187af0ece110c2a385450ace09fc2098ed31516113422b89b10b122454610863b06961bbc41c835b078a0ea20edc29f035e1e4438a80790d66329c509827f082623d415640958e2a01e4296809503b62fbc820870c83b700941ad88411d9e20ac297803d046e0e243d7907b035d02561f2802500ae0d6c29688410f221c5403c86b3064a16e43118c351906076c12782f30ee241dc29c803d035e025434b83e70f520ac416882af03de30744d88c21181238bc63191570e4e48640aa840107b90f9e0d7824f0a721e4438a80790d660c942718507091e104c6bc8a8b14260fdc4d88c21181233948ab921907bb0f7437e40958a5a0fd41dd82c900324a342cd809487cb210435983e514ae0d8c1ad84bb049e1e441f3882b0ed206bc1ac834d0c2208da1f3c4bb049e16e429c834d06b20afc723823687cb12ec12781cf10821dbc2958627209e0f7c76790190a5e167c31d8237053e1ebc956827e867f18ac42281cf067d0f8e40386ef0645069e02d834f035e0c8c0d38de687a705f419143b98c9a39f21dac63f0abd0e8e4328042873717d40be437f854a048c68b834e868338fc4bc878721de155c3f08cd90c9208ba19fc5ab2436159a177cf2d045e1ad42d2422f9e5a1bb4375822f1255092e2cf824a85c73ce441781e710610b66177839f04ee448a045c8ef133e0b8c04582a9811a1962139cf390b05099e748818e84ab201c58c425189e6276427b85ff1bce0a741cc875322d20b4c737424b800e4a22090c6230b56048211dd1cd1dee160a11cc82f1c2619e20f6c5f504cd074682387ae836b0e7c1d08a00831f1924323882d0f6e4c748bc85b30565061e31f85ef04a9056e165888282af2e9c1bf8b5082a71c0474e40798e5e054c00f855b05e20a8403c8157049d056604b89ed03da09b45004157a3360a7c09183230c461d9c090c56708822b3207ec64d093a11542888a43130a231a076c5a512cd01e600f92dd00f209fc17882a1048e048a061c5e9223e16e203cc01f05e20a8403c80c306461acc2268c63137e048c40185390f5e3e6c0e840c380f2007c17880c302a6166c15092dd06460a9439b83250d66048c4018be30a721ebc2c482050c76001c1588343046e0bec1748839125a0e341b883c511fa16ba061c0c3003e01e417882a10ab61cbc1a5834d100608143d7835b053e0134091853903d21b6c36c81ef01da0d0c1a08237043e0bec07e40ed882604041a1818701c208da061d10f0645027630a8661000e198c15585931fea159c8858d3f0ba63aec11c865b14b608340764095941209fa041ce8d110d01b62338d3f153615b41098dbe803f01e40a9809d0106093c00f862307c60d3403680a300260252051c2ab0c4a0d0c2c9858b23aa18348c3409582a6020c127801f1cda0bcc03c862307c6189416583230e5e09fc29f864d014603441548a3a80db054c041824f003e39b431183e305560a7c165809d109a0c8c39785250e46141c8ea824a803f054c03681cd109a020c127809d23b2) (ReplayFast.packedGroup 6 0x1ffc13182d1004a0d2c1b182851f963de495d42d7967a39f45a842d186ae048c3ff816102420d2c40182d70a7e0b4216bc2851ee20dfa168cb7d1fa621920b0c2630ffe004c090827f0246193440187af02c220e2131c34b010e1ffc191812104fe021c15287830246193440183548243098c17a835702421da437d87ff239206e403fc2d106c601fa168c8430ed21e4a0dcc8430df61ffc3b481b914c104861b1812082830e2452b8317097207d438441218696050409188030ffe0484168863f10ca32946f892eb1fdd0b463f889f5179a0a148578af116723e9c1af414182421ffc009834b05a101fe17a8707108614a452b807f1a7a20ac83b82d70f910486131802506c6048431185930282159c1a58915031634fa090c34b0241095e3658257183904f63f889f50a72473c2bf412184c600943ff80951f96048c3f889f713ea33ec6368bcd1a9210ec29c813d12da1cbc26b812106cd10ee0958b7302be2ccc5758b47050a406c207c3331a1a0ce209ecc6d0a7225b426b82850a5e17a40618555084a04f20dcc2f5108606e469e91c905ae14ac52b86651599025604a832286bf0a141bf866106be1d8420788651671103e4328a49169a2bc41e087f113ee33ec6818913110a25b43d18dc11a1a20e409d85d10e761c3c1c2435f8d5a1982168c803057e0d7c168402981c20be449887e7214e31f467889030bfa18042ac899303fa0edc014810302690dfe5ca8b3b0d162d3a15bc09907e9098e1ab8087054a090411b837f081e1af43ff8803024601e419192dd0f5e0bec0a6824f0a721acc49787e706f618f44e689030ca2194c132826304c212a42c182b721c505362c9814c881f1ffc1a58087081e093c191846b25ba01e40d78237054a0c9415f82f90876241c4df92651a3e3cb41b182051f4e048c29c863d125e284c66389cd083e0a3c0aa8a93067213ac03b8838881f021c1bf92dd00f206bc42286230b2605041b185670826103c76985cf089a2b343bd8ac286ff021c1bf469790060d92347cb3300ca2b9233cc5392255018621c8060847b3b5459140918a922b42043c23d0686048c8de823d01222c8c1a580871b1119864328b968c1b19ec5e045358a36063a264cafd21963332245c32b12e5115659c87c315e110f659c904716990d9e5998b3b162e2b9459880e1210108f63ff809110062a5c2458c251699053642286232336159c29a844106cd03c6356860f087a284a048c7ff0246200c04892dd029a0ca41a1834b0992395411e86b319b21fac29c80f118ba2ecc31d86510ca627dc4fe919f089a36146368e9117ea162461787952522166c4b9808708a913265ba8ba716a62ca429c927a829b1ffc96e8123100602446f78539029a13241ab82850b562f0431545aba03a2d42264d2dd1cc61fac4f883b90a7227dc4fe8c6d17ea30bc66c9085200618ec63f85af089a23ec3e843b9967e2e9c2998b10829b048c3ff880325ba0ee459f8b8316a60f0450440d7832a1d7c5e540cb860214e40a6810301ae032a22ac78515fa2c6458d8ae324c6130c26443b98246200c3ff83b8804f2b8c57e80271635110e0d283c310fd10c658e8537163d095e39786c51c2220aa0c2c53904ad04863f182f90d8e224458e4091908a188c048919b0242164c0c28a010eea45d2090c09101d62114011919b02461ffc401812108aa4b7421887eb13ee340c4428247048646cc5208b8115da194432984f71b821acc39a813a81e308f43c28443048e021c5a4409181e21ffc4228623012205042c98343081e173c566877b069a183497d858a881f164c2b38185081e1a7c3548661039e34fc561409182461ffc31188030b5602442d392dd0fd627dc67d824712e2219a048cfcb08aa4b7421887eb05f627dc5d988850a7e20bc0488b808b570d0c0784121974e2e0c8ce8b6481e3188c42280f10b26159c090919b088206141b3c7751599048631180f10b26159c20988030ffe04841b388450c46200c14285930ace104c0a080d317421fc44fb8cfb1a0642c460d843d8e5e3f42090c62301e2164c2b3841310061ffc767872f02420d9e1b3869725ba27c2090cba1174e1ab462a86c681e3048c42288030ffe048401180eb050a03c41dcc67925ba2f04079412182461ffc4018fcb02420a143f889f712da14fc71441218ffe048c4018359087a19e434783b881e32cfc5a98b8315ee0f0442f40eb824216ac07880ea8d2f3bd43c28e5687732cf41dc8b808d1f1e1480180f28cf32d4473a8b48887b2cfc5a983c1087919ce7f98b6e8c7b452c394430798da0c1c877863c8c57407459e44cf913e160c08984ce8c4f31b42b68c2f005d124e515849312d916b631986c106350fee6c6829e803b17ac31f853913ee27fc27a8c6d12c226b400e85550baa0b146a883fb154915ee35587ef13ee33047518bb30f72160a27fc00f03e6381a274d00713f100762fe801c860f14e46368306805f33ec01787a318da1ab4751879f12da0bfc2f68559062648c2183c9610aae1ba46984129858a342c6368537236e42cc886896d1eee160c4b98309060e13a446484ff0b5a04a433f414390ae050a017cdd90af500b6017802b005a47bc51646178bbe28b2308cccf1481175e5fb890483030bfc2f681810d9516e63978bef0d8e059c2f645b383f614e435687f122ce)) (q (ReplayFast.packedGroup 6 0x11ac03f862310061ebc17d802506b607ec3ff8079024603c429f827f1fea034c20440f185f61f9c8e7890313620c6c7f186cc818b01fc05d88030ffe009404380f1161a2e7c5a780c504ca0872062c0f1164a200c5a782fb0ffe048c0628b7e81e3009405d807f010e12ec09187ff108a188c401826301f63fd42c9826501a6159c142841304a62c3c5148b0115c22bfc1e080f10a8a0504483840e82831ab467d8d030d8e1e8c6e0872f028220aa129c7ff03f60c6c47f8bed20961b2c356833e81f7098c01280bb02461ffc40180fb160e2c3c6c2825281f701fc311884503f60a043f087e501f6321a140c281010d099631188450b2609945f78823039a360c35480070f9a0dca140c1fb00fe211431188030ffe0a045a886ad0fe227dc67d8d030d961b24209872f0ade20ac06983891c450a060fd812300fe12ec3d587ff0c460bec1408bef039a02143f8916713ee27f44fa8af516c6340c6648d0b1e6232747e682b517020cac5218432850307ec31188450d2620aa131c0bb0ffe31d403f880316321ffc593812305022c7c29f82628503009457e808709762b8c31188450b26159c20982650e5e2fbc36381cd13720214354894f10762c6a132c6230b26159c7fa8ee9097621144158acd0766173c4dd893b1585098e516858681771ffc05d425781c238e463980c2817702ec04381af049e08dc2358087054a0c8c140802506b6343c4d891cf0df902ee3ff80bb012a01fa05dc0bb024508762998b3a81f733ec68182568177009405d80fb161a2c3c57e8b050d5a4aca07dc0bb01f62e7c299864481f7200c05d8329050a03ec5b98b2716a207ec29c87f113ee31b46818ea31f36109c7e68503063503ee01280fb06520d7a07dc5b30a662d1a05dc025017603ec09ec34d15fd03ee05d91cb017603ec1a68b3c81f702ec8bd85b3094d02ee01280bb161a2c3c5148afd160a1ab409e40bb900602ec5cf8b73164e2d4457a81fb05f61fc45ff8e38817702ec5758ae30b662bca05dc80301762c945b88b4f0a720bec84640bb8f5601fc33780bb00fe11b435680250fe227dc4fa8cfb18da340c7cc802d04c62c7458c85391bb2459c77183090b7201942f485f71dd2134425e85ed0f1208742d283f7118a11341328b1701f62c7a132c9f51a161ab4326832b10c20dda07dc52d108a166c19e858d000e03ec777895884c71fc44fb8cfb1f32340c35681fb0b661b2c3648b470e760bec6e0901b0e4a134205dc7f113ee27f467d8c6d1a0635847cc802d01762c7458d85391bb2109402690a90ab6156205dc7f113ee33ec7cc89fd1992340c35681fb0b6602ec3658b591b82108c13140bb8fe227dc67d8f9913fa332468186ad101a16cc0fd86cb16b21b2464e8f310846106415a82e5007212cc478407f8ffe0d4c05d807f04ca008c4218803010e1fca132c12304ca0c8c03f82bf10061ebc1da834e84430f044fb89fd13ea33ec6648bcd1f323434110426586a601fc012880306b20992110c5450a8e0c041688333066a0894110810707d50b461df83bd10f610cc86a85c884cb0584132863f1cfa0b42132c63f14622bfc59e8b3b165e2b943f686ad13ee27fc3b28ca519f626b47cc8d370e3e1cec91f86c681771ffc09180bb00fe200c16187af06fe0d3a05dc07f10061ffc09183e504ca18fc73e82d7146a02ea132c8030ffe09921f2c7ff02462ce46fb8b3c87bb19e415f437f8c7e0d9a1afcb27162e2bf42998b1886a7009403f87ff10060584091835f195102ee05d8b4684cb00940b0cb0b16722e5c2998b4c805f44ec01741219f961b4a05dc63f0fde20bc3cb82c5194a27dc4b085eb0a7246a416f8d310baa13d490980bb093e29d203fc34300fe048440181610f5e08dc1a7802506b61ffc191801f02460dfc00992cf053e0d3410283250c7e143c35982650a8e3e6a132c6b30c7e0c942878d03110a3704394826506a50dfe0b0834f024618fc11b88030f5e0bec3ff83678646004c359837a82c3200c0128ca902c21ffc4018123004a0d7e87082d19fde21920b0c7ff00fe04844018f0f169a00945858a4902462e5c0b090af259e2d7c0dcc6b3203a1fc42a3854513fa2fd48ab86eb0f2a0a1c2e4892b083631020b0c8031e1e19cc0914121900600946548121004a048c3ff832903722e545858b97169a3c3c0fd86ad02c22dbc6fe8f8b0a721cf44df91cf136223e485786cb20ae3f748ab85ec82c32e543ff8b97024200945858f0f169a058403f87ab0fe21ab40fd8a4913ee27f467d8d031ca633243648f991d9616542cc873b071a2d7c578826389a6013447991b08373009440690e10c7e2d3c51a8b0116a24adc3f686ad105e27dc85287990f2e1c6468189610e76329401c89730fca06742ee41619006048c3ff8121065205845ca8b9716fa3c3c1294161804a18fc1c08b5116921fc429f843713ea20cc3cc87971a160f944b941218ffe08dc0d7846b00fe0d3c09186fd0c7e1ffc00f802506b60bec19180131ca226c46108c091c5e20e467281550a8e15141e283dc80ff0d0c0438697004b098c01281b904c600943b486fb23921ffc17a807e818b14fc846402590060d2c1b1835702421ffc0b08285004a290459a8b81169241e457683c10fe227dc4fa896d179a01c47f38fa7018a048c80d8d0d08290096091864d0a7e) (ReplayFast.packedGroup 6 0x32dc4ca8cfb17fa40cc25e879f17660bfc2f690d918ad012e00b8a5d15f60b3c5c380e10d561fc45d98c8b13ee27f44fa89ff05fa0bfc6368bf51a1633c42248dff220a107c48284b30b9222f443980531f8604e2013c0170f562cb45168b2500ea012c3f5808713ee009c0938a1d02f9009e00b8b1b1de22cb43f589fd17ea1b8c4fa8bcd13ee31b45928425137a1cbc703829b145a2b8c0138b17012a090405287e51f4e25a430480df20e902963f589f719f623044b6902309a902565718b1b1de22bf46e781ad109a3fa405a4027802e2cb458d87eb13fa2fd44618425137a1d3414d87ab0696005c5718b2d16361fac4ff8cf113fa35844fb8c6d084a28b43378afd004e07cc05a911d0e0a258c30a84f7006e43aa025cb2500ea012c00b8b2d0fda021c04a809b909a05e417a89990e5e278c3c087a1038e02b204ac7ed13ea2f3458b8afd1f460952025c34d0095008e01187ea8097021c025807f8a7205f2025c01715c60ca42cd852d1de22c94596807f048213e45d987eb13fa2fd463088c313fe33c44fb8a2719f6408c04a8413092e1234025844d1a423e545688e8322a620ca04acc5721620a6c0ec4087802e2c9459687eb13fa2fd446189f7144e32dc7788a2d00b62b2c54489c1102620c44178c5d0c120a643df407f802e2b8c7788b2d17661fac4fe8bf518c227fc6788b2513ee289c67d846d0ae628b457e90231ed612f44b4893f006e13fc03f80870b423d642f640878736355203fc0171de22cb43f589fd17ea31844fb8cfb164a016c56586c72582317203ac017165a28b458f84310fd643944fb89fd13ea31b465b8bf51a1641748db89690e9e33a44e040658bd207b2024c5372236029407c403d83f61fb44fb8cfb196e340c751899501b235dc7ee84bd0bda218a012c7ef13ea342c8db83da804728744fb402187420ada00bc06500fe211400b8023004a008404387ff06460d6c152880306860b0c09183dd049d008600b83af00fe01943b4803d1d9e30d4109835903b5005e03f80650246200c3ff866f004a005c8cd862301d600840558acd010e0a940a6872f0eea0c941ad823706461ebc14f820504fe059c96e804d0a7e03f432682fb02121ae435d8839078a0f0c30f84f70136097a010c07f00ca005c0758623004a1dca00bc12310061ffc0128017010e0a941ad823706461ebc12782fb0a72008403a80870ffe4b74152834d00fe30d414485e90246093c29c88030f5e0bec3ff8323004a0d6c102804904fe02542cd836717aa418a04ac24f040a0384012835b00fe30d41448065104217a4091853910061ebc17d83250cde0a7c405804d01861c5c12b897b12fe0e340f78d61115e1b7c09a8413032a41440e28517113501263d782fb049e0c8c192864d10d636c41bd81f112ea1ae449487a7009234c2010c123002e021c1278539046e200c3d782fb0ffe0c8c012835b054a008403ad12b057d00861a680650246021c127853910061ebc17d87ff06460a94010877502ce0d9c3598653125e27342544021849e081403f81230a72211440187af0ffe0c8c41583890d660ba200bc07f0ffe025409188030ffe008414280bb00ea200c010828502461ffc01280c506be005c5878ff31609005e032807f0ed2211440181cf190630d417983f524a60eec09187ff002e167c12582c90d0a162c08087f113ea2f343fc8b330a7218aa062c07f00ea073c032880300420a143b4803d02461ffc0128acd07be413c31d859f030a18ac00b8b0f16064c245834017824606143ff862b018a29445c08017114103160c2901c81772d1c29c85aa80eb0084012831c80430d34032807f0ed200f40918845100600940108b19168e2c045738b450a7203843f78da113ee17a42fb85f318da340c41585590712105c18f84770be10086032807f0ed2009409188450ffe00845878afd160a2b8429c80e100ea0e2448d882a80eb1acc307402180ca01fc3b4803d0ffe00843f889f718da01d45b9815d018501d63f889ff19e2289409187ff00ea1f9429c8b59242a06e203ac7f113fe33c4512812324f616bc58d402180ca01fc3b4803d02461ffc422882b159a01d4010826e80eb14ac13e8215209e07241f692df0b85019601280bb0ffe01941ad832300ea0a9440187af06860afc1618ac480eb01fc3ff809500cb01fc05d81230ffe0094043880306b201d40328b9f16e22d3c57980c506862cea062cb0d0a72293418083c10fe227dc4fa92130196406c5e685a51a1a01c47d3822509f501d61d780250c4637a47748bef0ede03d41758217064d019605d87ff1006048c012834300ca2c3c5828b0115fe1ab429c8de080cb01fc05d80870ffe200c1ac8123018a2d445a38a3515ce1ab429c87f113ee33ec6368f9906862cbc90990b700ca16e403a40c580fe02ec3ff8359024603142f48c3506860a2407d853916e614cc59940fb8fe227dc4fa89ff18da3b8c6788a2501f62dcc57a8b3d0196019207dc7f113fe33c451289f718da459c65c83090d1d031603f80bb010e0d643d581230ffe3b3c39783430fe203144fb89f50fc214e467d8bcd0d9228f45b98aeb166608841228070818b02ec0438bef02ce1cbc3ff87f113ee27d467d80c481e3042c83840c59dc642343f1830106121b2436381f90bda0d0c59940bb81761ffc0628237035e))) (q (q (ReplayFast.packedGroup 6 0x9c0078b6f16e211b43d5801716f22c743f789f7196e3d5464d8a3d132a133447784d110ea00145a389ff135a27f45fa8cc902562c149818f472362014466089690c92147a013c017001e009c0258ba524662e54039d0dd0fde2d3c3f489f68097003c013846d005f1eac3f789f718da32dc681802f132a012c98a805d00e9012e3f789f70fc61f94055402f802e1fbc4ff89ad13fa2fd44fb8d0319f629745ce86ab1d46230c017857b12da3e14324803709ea1e7c8c68601097900be00b8b9d19821f9417c802f00962d0c38a8573069a029457d405d8fc21ac4357805d0b5900be00b87e50fc61fbc4fb8d0318da33ec01680ab173a00bc5d5404b802e1fbc4fb8c6d0c220be43f287e313fe26b44fa80ab248a2e745c38833239a04a2013c017165a2c8c5db87ef002e2cb42ff89ff135a420c4fb8cb7102a27f45fa8c6d164a1d3c39c84f5145a1eac461896909ee45a41cc400f804e06bc1278237001e0a7c15680cb002e1aac15083250cde1eac025853d0a7601cc07581f50b4a04140fe80fb0c0e1342082c3970c12424a075cfb3183d01ce00b87ab0cde0c94150804b0a7214dc13f86150a7614f4070854f040a01cc80f82bf0c16038e07080e30e9e1d342668633113e3a8c1168907111e0ccc0d0811280971aac27e846501be38bc50990ab129226fc30389b10e9e036c3718c1f03ea012a065c6ab049e1f9427e89bf0dc6252417c82bf0f56032c63c817e8197005c17f82fd0fca1aac12782a1064a19bc071831306223b848ed8607141a2654025400f804e003c12740c385fa1f9403380d90c12038c06580ea801f08dc0d780c50186003a07dc53d0f3e17b425e855d18ee40ca007c017046e0a8407d8017054208dc00780fd872e1824071905e801f005c426859b0ae614b423686ab05420c9407e85390a7a14ec30a833d06de1a9c2f48205037a294c07084cd09a221cc4a085a51d46229c4df8139001e014a07ec01708da1aac150832512da38bc4538907137e26c447c8c61118640cc26688730b0600dc80382bf069a08140708e39027207ec02940cb872e182406585568187005c11b81af0542030c07dc74f01f30e540fe8bdc818706bc35580c3046d03ae69483448187005c17c82bf05fe0bf43f282a1069a081407080c30bda03643048d9e8187030c2ac40df872e18240718716819725fc4bc8903141a0c7c3628818818b005c13f85370d560a8419290e50156260c4df91b7118613dc06283d71c5e28344d8899501b240cc25e40c58a6e1aac19282f905fa0bfc25b80090b02072c20f88c903f63b1c66540c39b5625ec3978bed02f21b2c0fd835a8177318c3778fd9058212da055ccfb18da32dc751896d132a03640c0404b80d612f44b585850a4210642298474804f009c5b8804b1639021e33888c3196e2654513800512c219341858cd1097a25a442a858508022b5a025c01716f228f433787eb13ee001446f8f0d168d00f61cb913f1975009e00b866f0f56009c01e8a4d174a012c3f589f713fa27d40028bf5179a2d3c043857301562bcc011859f0c2a407c59d854d12ee27e442681cf0c720d8c1dd86a30a5604843098279207a278c13b82f323fe0aba055c017174a1fac4fb8005169e31b4070865d0085021e5b08b7f002e29345d2853721ca1fac4fb89fd17ea11647ca807f15e60d8c00b8a4d174a14dc87287eb13ee27f45fa84591f2a01fc5798b0d0cbe472a03fc7eb13ee31b429b889313ea342c34a845913fa2fd46818cb717fa4c1c08284170b0a187c25e8bdb0381012e01e802700fe2dfc00b8ba5149a1eac0258127004618541b7404b802e2e943f589f7000a2d3c636804b15e501fe00b846d174a293429b87eb17fa27dc6368cb71a0601fc35a86b7025e2f6c0358633127a10ac2ac407f802e14dc5d287eb13ea342c8db89fd17ea27dc00290e5149a01fc043879d0a221bb2043c53717660bfc17e8df90fd627dc0c488c91c3901fe00b8ba50fd627dc0028b4f18da012e0708ee7008500f6013803d010e005c33787ab14ba2da497686ab0fd6381c4fb89fd03f607d40fe8cfb18da13f46b087e508fe1e7c033887112c60d14854817b1c32013a01ec027009601fc05587ed13ee27f44fa8cfb196e3a8c5fa8bcd1a92265406c803d0d56289c4618c6109a625a446a897704623b5c226821b027902ae00b86ab14ba15cc09387ed13ee27f44fa8ea317ea2f3463080ab12da14e429e87b90c2a45945a18977099d02ae00b82f9215901fe013808700fd01d63f889f71d4601d203fc0170d562e1c167804b004e1fc44fb89fd13ea33ec751896d17ea342c6ff91b705f201fc1208483043501fe00b86ab14ba2c5492685d6809711b4013866f009601fc2368087002e297457d8b4301c21aac3f682f913ee27fc5d98f8b19f631b46818ea3216e33c429d92a70f3e07ec0fe85a510e2014c6cb84d1076e300c2ae407f810e005c3d5807f15f502562cd852d067a1aa4348800680ff1fc44fe8bf50d560ca42cd857308da318404a871500fe029600b87f113fa2fd44fb8ea31a0631b467d86ab01c229745d98c130ab20bfc20f84b30b9227544688941258234840e081df214a388c14e8754812b005c3f889fd17ea27dc1198bab089a189c26d404b8096021e3f589f719f635243f589f71d461aac03ac7eb13ee) (ReplayFast.packedGroup 6 0x25dc78f4109802e07f40fa8cfb0d56297427984fb13b221443aa896d131a12ca04ac84d012a44c40bc4105802e19bc12086ab0fda27f45fa88c3018a27dc52e8b87020a2ebc7f68d2718be20bc0d28460820b005c5c387150d561fb44fa89fd17ea31844618d0b1ac227dc6818cfb048219bc3d581050596042469189a116d2349417384f309f60d444ec8c4902262b440ef81f503861b2c26581219f0a1d52089cd0b179a3d5c4168f188213169c4cc92ef0f41041600b8b870c9a091c29f878113322a0a062c0170fda27f45fa89f714ba29ac5d58233105e20c4226863b034a05a44aa80c5170e2a742c440c598c213ec6248885048e08ac0c440a5835a00a2013c017014a031401387ed13ee0414002880723e5041600787ed13ee32dc4ca8cfb1a9227f45fa866f0a96213408286ab18c2289c08487a1015606b4014872f13c6364460e881302ce1c6c0fa830f06b904262c98cb7132a064c0e4866312d21a8c18582ca805321343d087d50fae149401441058fda27dc4fe86ab17ea31840028105100e2d22082c9f719f635244fa8d0b13fa2fd40be80878d5614fc4b682ff010d009e062802704a9038e2458cd0804f005c05287ed13ea2bf44fb8cfb1ed62f345138e0b018a3e8c58b80e3001e164c0ea87a115fa28b4337854b109a02ac0d68b1b0eb60d34571802702ce278c075d25500f902ae42680aa81c7005c0528ef11c16031438a800f163e2bf43f689f5179a3e8c58b89fd17ea31844618d6113ee33ec3d5866f01c6313420980eb1636116417380fb80364312075c84d15fa2f347d18b171a1628b42d3834d15c6015c99a844d1e8220dc16580e58c764762071c7ed13ea2f347d18b1713fa2fd463088c313ee33ec7b58d0b1ac21eac33781f301c62c6c22c8ed705ce091443e40e3909a2fd44618a27196e28b4066896d069a2b8c88280cb12d21b141c98812819b14fc2a08543059617248ec841b1929032e3f28309236e12dc27985831e82256c2e484a508150316052866f001e152c062805b1f961fb485289f71452237c58740c580b62c9c57e8acb0fda488c41780cd13ee089c1118cfb196e221485889f31026302c418837109d5030e04a8e6d0c421d74179808d0296265c3d040ab812a44c4046c52d01ca0252008c0171756394439d8c4d14ba33245fa823307f2023400840a5802e1aac58a8b2d0fda19a44fb89fd19f6340c5fa88c318c202ac0528baf02e23fb462f8ccd093220ba052c0170e2a2c549268c4d09962cb43d58c05002e29740528fcd115102ae00b86ab18c2230c535882f106226dc0d2882912e502961c6904c81431d242fc8d90811b005c52e82f909662d0c478834d15f6013479882972361022e4ff89ad13ee32dc79985ef0e5e08e203ac80f0ad10176426908f000d013e1dd8f26804307340104027809a009a014c2ed0031009e4ff8cf1099a134445d8899196203a2007c017001e0e9400b800f253a005c007802700522e949198b95164a2e843f5862917fa27dc65b9191009d014629c8492809f005c5d089ff135a2e944fb8cb71022293426685c1128227f45fa8e911f0213d462f8cbf238e0b048bc804ba1ee02ba017c7a513ed009e00b800f004e2c745b88b7916ea1d0c79190a500962c12013c0170cde003c013802f005229345d28b6117421fac2bb8cd917fa27dc4fe89ff18da32dc0028e911ac22fd46788e67232220c4268806b09a6137426681a510ea269449288bf196200cc1e5816903ce471c177847d25ca04cc027403390620694046917905821edc37686f308b21f1c2fa86588053009c0078028805f005c00780270cde11b43f6802913ee27f44fa8a4d174a2e8465b8e9117ea001406c8e67232215dc62f84cd105e069448f802d079605a40f391c704761bcc3db8d510452022a016c08d22f21032014c05d002e1fb44fb8cfb1a9227f45fa8d031fda2ebc91188311a4a20bc35590ed1186069427784350286415c4b94027802e382c007c017001e009c1a7824f00520a7c15085ff046e06bc1928a05018a15cc01782bf05f2119429e853b01c600b2017c34b069e0d6c01980a08053009c127800f002e11b4150834f046e06bc19287ab005e0d6c02882bf00520d8c1024029835e1aac1a780e1005200b600b82a1069e17fc17c905f072a0e3c07e81af0d560c948a1854d005a03ec25e871503ea46bc11688e303ca23fa028c237002e1eac19282a1035e0d3c236817f005f1aac2ff827503f6450c01780fd1f16134426688d9135226fc43a88ef12ca471484191b102a2160c0df8050805f1f9417e82ff018617b4764402d802e0a841a785ff035e01e4191846b034e158455b853d076d009e0168b71001e2dbc0138b590f5600ba039ccc10b0500be00b8b79163a1fac4fb8cb7132a3d5451e8c9b099a23bc2688005168e27fc4d689fd1992340c67d812b160a4c0c8d88f4721ae013434d84b309ea0c5c4078e50805b005c007802d174a48cc5ca8073164900b600b800f004e02943f789f713fa33ec6368d031ac22fd40178425005a01745ce86ab118613f43f2847f0af6180427a405d8fde27dc6368d03196e265402e8cfb005a01d202ec7e300b9029600b8b2d145a2c8c58d85ff0fde2edc21289f713fa27fc27a874f197631b45fa89ad0aba420c0bb8968809704ac0a28b46804f)) (q (ReplayFast.packedGroup 6 0x2f745068a0718c2230c0fe81f5136a24bc488823918060172035c00f013a00440b381af0e860a94043874d0e9e1c5411b86ab00d6201c11dc23702ce0c943d780ff05f619f45068a0703ea24bc488805c80d706bc0b3874d0e9e0c942fd806b02921aac00289bf18c2230c38f8a370b0508e617d8ab710a216ec7cf4233900e004c1d1423190c23a5427b422b9e9a11ec41788310c8e1bda112ce7d01ab0d2c15f409d802206bc06a800e802f005c04e4221802e196a10ec0170c6d086e00b91f2842f005c54e4215802e26820fcc017216907c600b8ade83db005c16741e7802e222a0f2c0171a49077e00b923883b7005c25841d9802e3fb20e5c0172489071e00b92828387005c53541c1802e0e920dfc017251d06a600b9316834f005c927419d802e4ae20c0c017089105fe00b92c482f7005c3be4171802e29720b5c017175505a600b8b4282cf005c150414d802e2cb20a1c01715f5050600b8b78827b005c5d74139802e2e7209ac01716d104c600b8b868253005c5d240e7802e2c5206ec01716ad035600b834f046e0a8406a80790646004c432878d0d560bec002838f178238b44df8bdd18c21bbc4618f2503ea2b4206ac34f0a961c5440380170d5608dc15083250f5e0bec002838f137e31844618f2509f6023c2c1889911d6035406e8813085a2f745068a071a8e24bc4888ef302d6039a06ec38f05f61d3c0358f550c0a281c82f8d39122205ac12c40d5802e0a8411b87af071e0c94025806b102610b45ee8a0d01aa07f44da841c80d71d3c285404b871e0bec30280dd20bd009e26891790582250c0254011802e009c0088ba500d63ebc7e58b9f00b60252059c3870166162a04ac7ed105e36444fb85c7157501ae00b8011174a2c943f6806b13ed024620a82ef105a0cca045c0e5105d021e165884d0b26025430a86a30d3e41cc8ec81cd0a4a34fc2338dbf0ae101ae0028807169d00e631f808a804f005c0088ba50fda2c944fb800500862d3a008c017004e00443f689fd17ea230c3558c611d2227dc70587ad00d63fb45d7882f1062349432484f709e623b44a2803906da25cc17c8ccd12da405c7ff4039802e009c00887ed13fa2fd43558c6111861eb4007854b1c1601ac7f6882f0c9213c432188650dda20c494191f3048200e41e0809080d7005c3f689fd17ea27dc67d8d49196e1eb400289951eaa47cc423864918cd0046008806b010d048e3a686031b2101ae3f689f7000a1aac67d8cb7024235244ff89ad13ea27f45fa89611a06009c007854b144e318446181291eaa211c26884d300d6137425e8649006e3d3444c8c49128623ac4ad88331be209ac0d0819d026215cc09a8123027204f42a488070462016c76b90b1080641fc22f413d8a8a17bc25185d882732cbc1a58b0082471f9417b812301cd04d600780270fda27dc67d8d490d5632dc0908005144e27d44fe8bf518c2230c0948f55108e192401b8f4d09a231244ff89ad0f5625b42598139026a09040ef8ed708a611e209acd490f56010c09a41398bde0da209ac4d109660a14559834d21ae147c57341319be220cc4ff89ad0f560b7c33f85ef0eb23bec69541298fda27dc002854b11be2eec5a6412383f60fcc626878f07fa1612062c63f1d69021e0138b230fda27dc67d8d49196e004404391690c0a144c58c408796461aac3f689f719f632dc09089fd17ea211c3248f25105e13b458c4011802e1eac0138b2d002200e40628043002e1fb44fb89fd17ea230c3558c61173a37dc0438f4d1e3d031600b87ed13ee33ec68180390fca3e144fe8bf513ea230c3558c61179a244c5ce8b571e4a13c404788b711d60d2c5a1924f00e23f9c7ec8ca5013708b434e40878a8a0312037c01718c213ec62484f312b62eac5358df70e1500e600b87ed13ee1aac4b682f91e3d004600b80270fda27f435589f71a0633ec5968a5d0f56003c2a58b15249a19a41c092831f82132c01c88070021019e2f48040804f005c0078067004e382c00b854b0cde1fb44fb8cfb1a92237c00291f308de45ba02ec5450939009e043802700ce003c3f689f719f635240be86ab0fda27dc67d8cb7024227d44fe8bf518c22f34089805d061625a44bb880706962cba02ec1130fda27d435589fd17ea31844ff8cf11a16026c4fb8b1b1632275c1b18b1f15c6042402e806f12d104863a7881305321b2202ec5930bf632ec1c4817702e60174429406f85ea21340c986530f4220cc56083c900de2c5a089c7ed13fa2fd44fb811307263efa089ccb7103e1aac6308a2712d21c7c51b41098b26278c31281cd074201743e541059a0627a47a58708810f019c02d800f010e164c6c887ed0bd206a44fb408780ce016c7e5866f001e152c6c887ed13ee27f44fa8cfb196e2fd46858d49183a300c4098299151a31842b1808711be2e02062c0171a0633ec3558a5d09e613ec4ec84b312da3e1442881f50f8a307204ac59309b5019e00b8b2d004e003c00b866f04821aac3f689fd17ea230c06281050b26019c5d78fed1785019e00b809516d205f43d587150d561fb44fa89fd17ea31844618bcd13ee340c67d8067183a1b2c86b84cb0226005c52e84f309f62764259812080cf005c3d5871512c233ec3558a5d03ea044c27884fb021222dc42880670846300c4b68f9b026213043634113802e) (ReplayFast.packedGroup 6 0x1e447ec89e903ba01144b9853b12a60af46e3406f994617fc5178b3d099639bc2a6855d01c20b4a00ec01d00dd03965a380dd09ca2d22037cb23027205145a6401d801600740378a2d163a053458c8b270fde17fc5db89f719d61a0c26c873f196e191c8b4871f1fb101be12080e5028a05ac0e186b30fde27dc4fe888517ea3c945638bc100dd03960d480dd146a2d443f784f513fa07740778bf50c8e033200ec2f5001e1bec005801d01ca053200ec715028e051400e8140828f1c545a3801d8fde00740be400b801608dc0a383810f5e08cc1a74147869e05d40a3827f100e1c420a3c17506da0d3c19281670a9615cc1a582bf100e0c8c00f801310ca1acc17c8cc11e9a3f6411883c709e201145068a0f111a24bc47e85490e5201dc1468395062d01167aa8045028d07764fb8cb71eaa07d20bac34f0f5e05d40098187978203520bac175044904463bb816a820b05f45a8400b820a1fbc0058381001e077c088880700710446007800b070204143f781df13ea342c0c3811116be12ac0214111801e1fbc0ef880702222c7c5658dc882231fbc4fa89fd17ea330414581110af216c47a6922d0ff62e02088c28b0af229445b18b8108b20b9c32188370221061e007800b070204143f781df13fa2fd421f86f9089e08ac0ee8187162e185c58f8afd15962282115cb970af22c2a0c3c00f087e1be4227800b070204143f781df13ea2f344fe8bf503ba010c21b8187256a07ec17c84711fa5077619481dc83bf4cb451a8b49160220bc41982c51a763fbc3ab8e8b168a0b9c32f8972820b002c1c08105029a2c8c58c8807164e2b2c3f681df0d66316c6e7410580160e0408281c70272039c3f689fd17ea07f6660880702d63acc0664105801e041440381fd172e2c2c103c7ed0c5e27f20fec7ed001e04140ef88070d7a1eac4fb89fd13fe32dc5fa89ad198207ec7a6854d09ee27440218f33089627746fb84c70ea507ee59e857915fd07d62438045045612f20efc3290fde077602181258c7e17bc3278ca4820b1eac51a8b4d16021fb44fb89fd13fe32dc6648bf5135a3d542bc8cc116a21d5c7458b4501362cbc1148f4d0a9a07dc2c184cd0866145430190550d01026e3f689fd17ea15e45a887571d162d146648329020a2a6c2e98ae702fa0134652915d0135041619487ed13fa33240f78f4702fa026e2f782df194900e60e581de8017003c37d82f500160534591809b163e37243f7803902fa2b2a04dc00b1646053417a800f0df60d2c58b810516361fac01c89f713fa27d465b8913110a2fd45e68cc10a9a3d3404784f309e223ac4ad88b701360db40be8b2715961acc3778c6309ce114c2508dc70e4e1d046a0409b962e053458c8285255e0f040388fe70e2a3f2404d4115845a09a2082c1dd001d02fe26c84e70999002e17a800f0df6002c05f81cb0fde27f46b08df1105e05ac3c08757089e1f6474584130a1a04d410a8474817f002c09c8171001e0d2c0b482f9020a0f040d383c9078e077409a88070fd605ac0e189f713fa1acc3b288651a0622145fa86ed176608bc04784f3001a02fc475895b1b8e0c641478d40820b04e46528fd9016f05f40b5400b822a003c1a58125100e07d41b187ef13ee32dc2ef8439024a0bd437d80b70e5e204443b8395008600e40fd85f915e22e5c59c800b060a041205bc2f50df6081c05b804303f727f45fa8039215e3fac5cb8b5f1672194c359822e83eb003c37d834b024a0bd43f789f71a0632dc00786d90dba1cbc0f788110bd215bc0698d4301f22ce208ac00f069604940ee86fb087e113c17a811483bb1bec74e4125828a049476c8a35169a2cbc5a88fef0fd620bc660803d09ce27dc3248cb70462051e24384bc824b1bec0a282f5169a039607287ea822b1fbc5de8feb01f300e402140e5807205f2066cfd91be2148c37740b385460e7c1538689016501ae1c390911fe901762d3852d010a4bbc02091d9039a015c2e1850513c629ec092400f802202743378237035e059c192800f0a96017413f806b00f20c8c07c88df13be033415292dd1cea37cc66b87b30cae45e427b88ed056609040218364819b00440668013048d033604e884d001e152c0088237064a19bc0d781670646237c4df82cb06460f9c6f880e5053d01ae008805d0382004413f800f013a06bc11b8715109a01ac0a4816701f21aac19282fb000a0e3c6e289bf17ba28345038dff118607d44da892f1222033436385410a860a7c21185a511ce051c98d406b802206bc38a827f02ce1d3c3a6806b100e0452092c84d0b4e4764296808525de010454f81cd0f42015c2f38124822b19343558167064a1ebc11d882f0bf633443cd871e80d700440b381af0e9a1d3c355809d0cde08dc007854b00861ebc17d8005137e37fc46181dd06b607ec50581150cfa23e4419806b1c5e15d437841dd802206bc0b38237001e027402187af000a26fc46186ab1bfe25243a6874f0e5e19bc2a582f502f20a7c71b84590f021bc4949850d00d619f4362847480d7059c11b87af071e0bec192871b1e4205bc47c89111c5e3bcc1b585410a8607741e2800880bb01740078011013a06bc2a58237064a19bc0b3832311be26fc2c9888918c5017600881c100d6003c04e8011046e021c0d781490e2a059c19286ab05f600141c78dc5137e)))) (q (q (q (ReplayFast.packedGroup 6 0x3c35e87ab109a0164516814d16322c6c3f689f713fa32dc5fa8ac7002e2c742619207200a0e441c98667145d005e2c98ff50ace442c6b38d3f0882058c06f92af002e162202cc07f003e002c337800f012a05c406e813505f601640a085390fde47744fb89f513fe1acc6368d03179a33c40b5856d005e1bec0738fa302d20d340a180e1260e01346ba842101ae3c5a02cc13505f605c442685931fea159c8858d6701a634fc22081630032037c17681c302d602b402c87ef13ee27f40dc8d0317ea039c18d86ef0df6441a056c5932216174c05681690a66039a04ac00b00fe007c3d58095028a007651a801d168d0256426800f0b263fd42b3910b1ace034c69f84410032058c15880df012a0bec1c79120812b1fbc4fb89fd196e2fd4185809481bf1d5c3d0872d04f63aea04aca351fde2d443598667012901fe03f800b001e0aac37c801f005e01042b18087830a021c17d814502e204c40a18141038605ac32680e10d66446c307892f107211741c6838b1322154438f408796923fbc123407f8016003c037c59b0a5a2134884869f039a001c3bc82ed1035007e021801e80ab14b402a404786da01143f689f713fa27d46368bf50c22344c2bc8b631702197c29b8459239a07ec7ca834d00fe2bd2022cb05040e2dca00fc0870016003c0228167064a08dc12787af05f600144c189bf008e0a7c037827f0a6e116452180df02fa0c8c00f80130d6633b431e8e2f057609844ba893711261332037c24f0c2a15cc11b87af02ce19bc03782bf233e0814070842d02fa007a037c005120e0bec1e080679782401c7a789f8808f059c1c782fb019203fc13f8323003e14dc35983d70c1e2834070881900ce0812022c08700160114023800f00de05340a08135026207b406e82150fe227dc4fe89f518da340c6b08bf51a16379482b80b7227a290c32b80dd02e22b1c07b858301ce3f34266406f8cde1eac3f789f713fa27d46368cb7122635845fa8d0b00de28b458e8b19163e10c458d905d158e04bc22c90e5236e3744278858309e600947ca88b712d60e440cd852110ee11d4148841703fe0e0a023c045010e002c0078047029a07b406e80ff24f605aa07fc84d0df214b43ab802f1036072430c82f301fd011e426800f0df214b46438c6d196e011c5168b1d16322c7c21887ef20ba27d468591b7158e0f6c14484d904f22c9c01781c90c321a92023c00524e228d45a48b470fde011c5978111069603e2088c84d0df214b43ab802f0db6072430c83d523fe03fe13c86a4808b15cc005866f001e05f4064804516322c6c5658b270d66317422b80fa808b003c00580c902fa021c0228171028204d406e81c302d61acc17d87f113ee27f44ff8d031f362fd4678853b0a7a1bb4371821f01fe039c0df83a9069a0f140a188390332140207fc0c90df60bd41b180590286392412d40fb905e110c4184045801e002c064817d010e01143f680f993ee27f40028bf5160215e45a840458016213400782f501f21cbc3bc81cd008a1fba07cc2f5001e1bec005884d23d234f416a836300b21fbc12d89f7069607bc68180ef000a0a1471c8ae68193213430a833d0192184c3bc40f78eae213437d91e90f0220c41a581a68193213430a833d10360bcc13c40b7826a04c40e18ca102d502b606482191ab9021e005800f0556021c02180ad0f5e059c11b829f04fe001422c89bf18c60f4a056c00f0016021c15580ad042a1fc44fe8bf518c602da056c00b010e003c155866f0f5602b43f689fd1ac2010c07b8a2d16322c7c58d8afd158e439422c865f05ce03ec58b40f7855601be3f6817d00dd02b60058087001e0aac1a5817d0fde010c03792af163101be4fb89fd000a2fd45a28b491fde32845a84045a2023fbc056402f8eae00a200ec5f50a721fbc0178d9c8017002c00e8381008a08dc127834f02ce17fc1ad81490646007c0098de71062283450789791c7e23f48779219198237c415e864912e60e9c17c906a808b00741c08045169a1fb44fe8bf5100e08aa022c01d07021fbc4fe8bf5008a071c0fe80e6808b002c00e838101fe1fbc4fb8c6d19d6003c35e87ab0bfe2edc6518111008a1db4341404593ee32dc2ff8815053a31b465186bd0f563d5407c89f718da32dc2ff881501ee3d5414e89ff135a420c27a86bd02ea01148d6806e82eb27dc65b8f550bfe205414e89ff135a420c6368ca3065205d42ae834d02b905d64fe8bf50d7a132c0668a2e82bb27f45fa80e102ba051e2bc8ae082231fbc4fb8cb70bfe20545db829d13fe26b484184f518da328c4fe8bf519920e045808b190af23d5451784cb1cde15542ae87e101c20c548e282d281ff2d1c031cb050fda27f45fa85791e190076005801d049e0d3c119834f02ce17fc11b800f0df61ebc07f82fb071e19f45068a0f20be07bc47e80db1e4a3304031832300261acc6fb8fd920d61ec207cc7ab0e2a28bc26587030aa903be0a08005168d011e3f789f51a1646dc4fb8cb701b2340c2a68df917b60f6a00ec01d001604ac0778807172e42bc524813916463fac41887ef13ee27f465b8bf501b2011c24384bd06962ce417c854d13d21efc3cf822d19d903be00786fb0fde03bc403811081df0bd407c404593ee32dc6f385ff102a0a744ff89ad210613d46368ca3110a3ca407b806f0d66) (ReplayFast.packedGroup 6 0x27a417c834b02d102261a68363100e06fa037c573109a19bc10b806f036a02244038e6d02d60bcc049809f0fde1a244fe8bf518c6034622691d4803b01b400b801f0016028c05a802b100e1fbc4fb8c6d06da00740ae8ee6816b21342cf81cf02320bb41ec915f0712178a015c7ab025617d429c87ef1b3a27dc01587a48147002c426800f0b2606d403780890c4a39b43bc82f30126027c344869925260c74051850723a9027e1fa83cd0639024e42681cf07b20fd400c8007012502262c981b5109a359c885856b0032026423382ed027e0084561406f8b26213437d836305ea03bc6b3910b0ad6008455c406d8016213400b836d003e003c29686f9055601b40b88141009204c4326806f0eae00bc0bc83750326039c3c087f113ee27f44fa8c6d17ea464c8ab8ddd089a0c1c19685e9082601040c0406f801e0124098864d0556050429c8171038605ac03780e7203a1fc40b289fd13ea117422d8bf51a162414214883880df213401a817905ea40f43bc81cd07ea0eec0ce404980fe0122036c00b001e005c00f804f809e002c03f800f101221341b6806d0fda27dc65b92070e5e0dd4403907680db0aac4268b6b008a19343ab8e4f06e9013e02486f9005e0aac236884d06da007402787ed13ee27f465b8bf5240e1cbc2988247170215e4583404f909a00d40bc82f5133240f43bc8781009e20c2024c6f9109a01bc024806d00ae015481e83e9088d01b6037859b05561be4296884d092a3a94231821d00320bb40104055909a0dbc0e783d9000d0126037859b0556213401a82f5133208740e6928d004100761b6812b0089005e00e87af02ce08dc0028983002e007c005800f00920a7c0f58167000a241c17d8055016a0d8c06f40558cc60724426859303aa02a435182bf0c4a3edc31a835a80931ebc0b38237000a241c1c782fb013e003c155807f049e09fc2fa897d040a015406f401d802e007c005800f0d7a1eac00e8a2d029a2c640248b1d0bea01b458f807f1636130c6c8809519760e441c98a2e80ff0724426852d00fd01b62fa812f0fde334487289f70cd632d2024c1c9109a003c1558b1b1d5a1fb458f89f50cc6164c0ea8bcd01521a8c58b86251f4618d457e401d802e002c0c9801f0cde003c35e801d05f601b40a28171028214e402481351d5a1fbc8ee813113ee1adc636856d010e16f40a140878fde27fc67889f71a0603849838e390632108414c84cd09a622ec46781c50a020802024c06d028a050429c81710392213429686f900fe04c432680870bd201243ab817906ea039c3c088a11b4205a41a68142810f0bec044838b071a21340e4852d00fe04c48c1814102e20104884808702861c543ab80e10a4e039c64587f10be627dc4fa84bd1a06258468589531fc21e9c32584a2811321340e4852d00fe04c437c814102e202242f4804912fa1d5c0a1817906ea039c3c088a101a1022642681c90a5a01fc09886f90282010404381430eae1b3c79b406d8392213433782ab028a04d47568131042e198c05481d50d4605a4312863522e2039a00ec7ab01ba01b400e407f8cc6166c353406d81ba0724426809f001e0aac02c87ed0cc6164c4fb86a3196e17a43128e6d102a1de4179838901ae35c4036858e802f005c3d7800f0016007c11b8167000a241c1c782fb0112093c2fa80b501be1bec03f40df86b63edc31640b5849e059c19082048113003c005801f046e022414f8167000a260c0f5800b109a003c00f823701120a7c0b38005137e0e3c17d80b50bd203bc37d835b01be0c8c03c80130d661e541438c631ada20642298839141a0f144978547074d037e31287791cda164c42687a10e461494342801904e20d1c2c440b58b26059c1c782fb1fea159c8858d6701a6110423381630632037c47f88f9111a0c8c03c801311fa283435985cb239d02260b3838f05f61be4155824f0bea01fe017832300f2004c1b386b31ad9005e00f800b001e005c03f80b501120532077ce6d05e618943bc87b50fbe270c342846723a9022609a87ed13ea342c4eb8131179a27dc06e82fb0bd20224077853923ba368435b8143018203461a68168811321343f689f5179a27f45fa80dd0b261894736877901120e2406886fb01ce3e8c4148169106220cc1a687810c761c8c8ea852500d90346179884d005e034410581be811318943bc87ed13ee244c68182fb1d9607bc04486fb01ce20a4418883306fa1e040e1863b04ba0d1c8ea40b580fe005c2f4801f0016003c35e87ab01ee28b458c8b1b1b221fb465d80950e5e27d41c88393164e28bc5e68d0b109a1e8426184cb098e275c5308b1d163e2bf47368fa3016a1c8c58b8ae30d0a408207bc017003e002c2f490db109a17a400787ab003a18843128e6d0fda32ec3bc82f30712035c07b87a1029618d494983f50a4a41f418e40f7841603e206bc84d039e0d8c1fa8b01069a0eec142819e8093037417d81310c9a0504043816b0b6a1acc024407f8016003c00f807f029a037415581410a720bec37c802f203a05aa03fc00b002e17a403f800f163228b437c85e9005e2c9c04ac7ed1b2232ec4fe839317ea2b1c333407f801e1be401787ed13ee03e465b8ebf02f1005e00f807f002e025458d8ead163d025604a80ad82623ab409a4095828a01665a48ead1689005e03f801f0016)) (q (ReplayFast.packedGroup 6 0x27f44fa803d196e2fd45e6833702061e1c4db8f2d0d6a169426887491022131470f4027803a0204044800b004e28b458b8ae316522bf43f68cd9099208a44fa86490c8e1f843f18bcd1ea62172013c0810112007405183810fde009c3c38cd918be185c4fb89fd05f2192432383c7196e3a4401e85831cce146426640a38016295459f8b1115ee1fb417c81f713fa27d44ff8ceb19922fd44d68229179a0cdc081810717a227241e3885d09ee10cc2f0812d0dfd027e100878f0b49007612080810112002c00e90cb16462c5c5718b291b9220bc3f68c5f07920f1c32389fd13fe13dc27d8e9117ea33c443889430a6a063c02980af0cea021e1988136803b002c12080810112007430b87ef13ee27f44fa8bf5179a342c043895717322ce45788b7d1e5a0be40858f391f4e0cdc78886e70311021e3f789f51a162f344fb8cb7028a185c7aa80870016185c59f8af724822e0c66082f902163d3470d918306920cda00ec00b048202242b9801d1492255c5cc8b39105e1fb462f82f9034a27dc4fe83c7007a32dc7488e67009e1d2405089a6803b0904044801d06da185c3f789f7196e3d5404f80879cce1fbc4fe8e910f0e317c0438519078e013a04fc00b01121fbc30b8b3f03ba45ba049c39510260a6c648401d801609043f78617003a05144fb89fd16a632dc74887870a9a3d547338519009d02260058089145a2c8c5948003138a0954593408980160ca4040834b0702022404987ef13ee27f44ff8cb71d2233245fa8cf11cce4a5c51280a312ae2c2c5788b7d105e19546ee8657120a25cc01e809e8147020419480278f0e37240134093869602240058093047a000c5dd409fa2f20b0482a802c812715cc1a5808901020e0419480278fda1e1c62f89f713fa27fc4178cb71d222fd467886490c8e399c7aa8519144a009c4b940898702002c1948b990fda049400580430505021e3f78cbf13fa2fd4748878719b214646e486490a6a13344b98941058202ba040c36301020d340b4814d0022039c00587ed13fa2fd409e85e502d60b8417c89f5179a08a419b810117a206844fb8d03027205c40ec8cc11e7220bc79689b70de6160c31d81cb0d6a11342e4858f0172168c6a181e9202102061b18127069a002c0408b231492255c5cc8b3916163adc41787ed18be0be40fb810d034a27f41e3803d17ea1bcc4e487bf014221fa040c00b010228b48658b1716522bf46e4882f0fda317c11486490c8e27dc4fe89ff078e13ec2c18cb71d222fd44d689431a2a146405784cd0a3618146bf408181021e1c6e487ed0f0e317c4fb89fd13fe20bc65b8e9117ea26b432486471eaa399c28c8617004e1a6a040c00b14aa2cfc58887ed05f208a45e889f713fa27fc0fb803d07920f1c65b8bf5135a272416985830dca1332036c14516a5013e26688b505c61eda020c00b027a04e43f581f103f20cec13389fc806332dc8b48868805705f402d402194a22e0459e8b63161e197c3f8401f911a33ac18d866c803b2cbc0a28b16802f1de4075400f81e6091c61c400b803a005c00f800b001e008413f806d006200ac14f4031849e08dc02786f90a5a09fc29f884d046e01041b7808707a206cc403832300f2004c83b86b30faa00c4040408786de010437c827f0a7e1934426802f0b860c8c03c8013036e1acc3bc8031030620e41dd8081870e0d3412e82bf05f218f2036c01f003a008400b800b001e0aac14f827f005746740234021803a08dc00b801f0042093c015804f840a0384024c80702ce3b9c4ba8c090a720c94191807900261acc4d78e2f0e4e0e541cb82fd010100ae398802b09be011e4038322805726fc1a68363057e0d6c11483e28043003c005801f002e0124426801d046e0c940b3859300de06d4403832300f2004c35980210bd2189473680ef0ef2021c1798093013e1a2402389bf0055011e14486b3196e340c442881924321c9c1cb825d0936127c15784d1096607bc36a8f8f063500862c981b500de21347fa8d670ace006404c844105da04fc010868d00d500d64038b268037006c026822705721bca015c0d10dd5007600b801f0016003c00e814d00562c7c756804f163500ae0a68a2d06da002c007804916361fb44fb8cb7006a0f440378089005500d60a6800f0016012458d87ed13ee32dc516836d014602d4015cb1d15c614e480292070986408c42c401d802e007c005806d003a00ac007880901ad00ae00f806d003a005c01a80ad0056201c0234035803e01b400e80170016003c01a80d786da1fbc4fe89f517ea342c40380639a2615e45c0864d096900d64268035100e0bd40438625039a457c0314087806a1de403e820f0fed018e17a86fb006a213400c86350a4a272c386401d80da005c00f800b0cde003c35e801d032620241e8806f0112018c0a18171026a039c0a087ef01c214e44fb89ff1b424c1c6818cf10bee105c7f080870a01018e007880906da1eac3f789f713fe33c45128063015331b43d28ee68113198c0e4884d0b3e045c31c86a3037614ac0c1821c80df198c0e4884d0b2602a43519259132d00760368017003e002c337800f0d7a00740b8813500de050429c87ef13ee27f44ff8c6d1a062fd4678856d0112050c0709307082e035c0738501009a3f8478b8195010f071404384b31179035e37d802f02d6) (ReplayFast.packedGroup 6 0x7040238593036a012c1ad804f100e0bc419184bf008608141b68787057e07541e68053053e07a4026806b0bd239dc6f98831141a194c4b988db22b901ae1e68593036a002c2b3806b0882280c36d82a302f5014e2c986c3223207848488e6d0d0e0062027c00b00220a94025835b003a011c2b987870cde059c1a682bf04523ce441883c9100e0bc4191811d097e37c45ec887e809700740238011001607041528787046e0c940b3808706960a7c15f82f90086201c17883230d6612fc0248e77105e20c455b8a0d0ca60f1c2a38e3f05de13ea024c6b31be217144978bd8808f004400582a50f0e0d940c387ae803f03840248042803b002c008801d06ca002c00882a50f0e0e8c1a7401d8022002c1528787069e00746e4827e803b09040088047049e013c10280d5002208dc070834f02ce17fc00582a5064a0be407e801f19b20d0432489e1141a007200fc167046e0d3c2ff800b01c20be482f839501fa0a943c38325009646444178831141a192432383c712f238fc00f84f323fa43bc24489451ffe215c37a404b899a012a027c01102ce0c9411b800b054a0d3c023824f0e620d2c15f80fd0bfe09043c3805313be146479c804f0e960e5478482931a71014e65b809100973d3479c8072808f004400582a5013a054c14f834f0a3609043c38237064a059c0298205008e1ebc025800513be165c98e8519236622d2029c01100160a943c3834f024e011c3d78bc106c220ba023c01102ce002c152834f013a054c14f811b008d01061e28a36804b41740124037806e216a00ecf39003900d665f858322da133200ece6701510046008801d01ce002c0a6806d02861fb44fa89fd17ea05c40ec882f10620694020803502d101065e682f9045217844e48553111d00d6008800b0fda0764417805313fa2fd440380410069014e008801d001605fa01ac36d13fa2fd41948052803b00d40058011029a01b40a187ed13fe33c44fa8bcd13fa2fd44fb8d0302e2007433781d9105e20c40d2834b02d20be41e78f2d00863544515858309ee172445c813308ee05cc6584035802200d2036c06d06da002c008813d029a0d8c3f689f5179a27f45fa80e702e200740ec882f0c7601d40988cd7021a014e066805280eb167c1a6816904523d24447406d801600441b1817e80a7201c0b5404189de079a01ecea1008500d6005813d0696069c62f40338fd627f45fa82cd03c900363f6854d09ee258c476858312aa13ec4fe8bf51e5a21440508e9113ee25840018081056617ec3db8cbb0a3a05b417785db001a128a008c011008200f40018034802300cc01e836d00221af4020801d0cde024c3f689f7196e0c2c0508e6713fa2fd46648e9112c2340c001878718be3a84523882f034a290426684bd09a6134448f85831162254c4678f39153231c4160808910a21bb410087e30d6a0c5c18d84a300e900b63c3882f034a247c03683cb05824c640164033803a00f4049809f06da010433780330fda27dc65b830b1cce340c0508787148e20bc329805305f215346218a3880a71fb44fe8bf519923a445188aff099a247c0444033802209043f689f7196e0c2c73389fd17ea3a446818c6d01420db435e866f00061e1c62f8a47105e18ec32980a314622cf44b98053099a2a64318802d039e167c4cf872f0a1a00cc35082d91cda04aa051c7ed13ee32dc73389fd1d22340c051405394622b944b98c710582014c35a86ec81534644048878b009d028e17c8c430101027e01e834d003a0044194836d0d7a010433787ed13ee32dc733834b01260c2c05087ed13fa2fd46648e9113ee340c3c38c5f1aa220bc329897318e20b0437687e30d6a310c25e891d0112014c5704093808600f2048ce6723220364266406d834a247c4cf82a9079500f601e804100062c9c3f68a2d163209240be403d8082007401e87ed13ee27f44fa8cb71a0600147488cc917ea2f3473381b1160201b418580a1099a02441428b2f04522f4444781a11aa209ca048c0a1099a247c337832901131e1c62f882f0ca60f2c3188227005a457423986f280db1fb40be80f8807b0104120806d06960a143f680a1007a27dc4fe8cb71a0600147488e6703622cbc040c7871e72013a036c0410016000c0be81568083002c59480410fda27f45fa8b1100da0db42bc916e8083002c52a8b290fde27dc0028b5301020102043c5a70af90206005836315ee1fbc4fa8d0b13fa2fd459489f7000a00440408b8321ca021c07880e30f3a091a043c00b16a600741658883247a318c8b7408180160d8c57b8b290fde27dc0028b5313fe33c44fa8bcd13fa2fd44b08d03196e004452a801d0cde0d2c2c98b3f0afa0be42a6897716ca3d2c04980431aa228ac27884fb0b0622dc45f84cd032e17e40998d910122053c26085d8808304ac0548042804f195c1e28832803b002c040801d029a04e40a1813d004e05a402080e705f21fac0b889f5179a08a4447810702061fac4fa89fd17ea336466085e110b9010600e802702d202040a182410081014e26984d1119e027a020c00b027a1fac4ff8cf113fa2fd4748813903b207e40208cd907920f1c660818f0c8613ec33a88751286014c04380ae804f0d2c005801d027207641d1817e803b02040058089003a009c5918a4917322ce45858eb715e21fb417c81f713ee))) (q (q (ReplayFast.packedGroup 6 0x1fb44fe8bf50069003600287ed13fa2fd451a801500622d342c989ed14020a241a18b2f006e354400f803d16a608d43c380030ca600345a8824103d23baa01ec00500f60d0c1d5821306ae1de417991e51536082401cc0972591007e00f8004806f001401ac34302fa0d5c8f2403180121fb46758a35002200ac5a280311fb20412018c08315ce1fb44fe8e9113ee32dc51a803116a6146c66c853500663e5c324804d058e00d2019c7871cf100c600287ed198227fc67889fd19921eac1ab8b0101360134597803722ba08a4126402b800a10fc87d86c3008e00967128aa0803f0aac21f808720a6398a00ac01f02521aac00a813101ba05c4012814103da1fc44fb89fd13ea33ec4b68d0b1dc61aac5fa8dff061246dc6098ac7017614240654025800a007c09486ab002a04c406e87ed13ee27f44fa896117ea3184012802b015a14fc3268cd1048e25b40e181d906ae0de442685e900b900ae00a801f02521fb44fa89f712c21aac4fe8bf518c2009406e8ac70262009c27d8171005607646ee803317663b8c240402b85961fb44fe8bf5109a05f40e1808b016d009609880dd004e2b1c68581290d5605c409c81cb007238140be853f1e822ecc771845b018d007e00a800b003e2d3c5bf8b3b06020f045e88b0d179e0d8c579401f804a007c00580150d561fb44fb89fd19f631b465b8bf51a92048446181130055009600f800b002a1aac3f689f713fa27d467d8c6d196e244c5fa8d490242230c63080250cde00ac025802712d20e4c84d8815007a2cca015cb49165e49c45a3810f034500963f689fd17ea230c4fb8cfb0d5632dc0908d4918da005403580310049007e00280150016007c3f689f713ea33ec6858d4902262d2459783590c9a39a4573401f803e0b2c337800b0d561fb44fb89fd13ea27fc67d8a2717ea33c46a48c6100560122025c029166901260029257002a086c5a48b2f15ce400402485a7010a15ac0de80d3234501265a48d0b179a2d1491a8c4508b21144416832f1199007e005801f002a1fbc02f89f7196e207c4fe8bf50b521e440be8031172d00965be8b6f253e009200ac0150016012c2b980dd025201240a081690d5619bc18087ed13ee27d44b68539005100560058573010219bc00a8b4f149a2cec3f689f713ea2f34036802987820c045e68066802b0204337800b009615cc355846f0fda27dc4fe89f519f6289c6b08bf5179a35244618c610112044c048801508d20f040ed40158cde1fb44fb8cfb1a92289c089807300b61cbc4fa89fd17ea230c5e68d6108de15cc03a8083012600740d68029032600541e089f8802b1aac59884251c0e2bfc0f98015133a4472049cae5018208b403840919666057c18084e88113002467d86ab196e04846a48c6d0102002c025821b168e2cbc85b808d0112364440986091101023600490050c3a3b9a044c0050d5619bc03a8b45084a381c0418ae701120d5c580408983e60054076911c81070d6400240758c2a21342cd852d00fe1a9c1f8807481030024005804b0fde27dc4fa89ff18da32dc5e689ad01022e545a78a4d1676395c5b89233158e3d344e28cc1060201c47f38791102a094442b855281031fbc4fa8bcd13fa2fd44fb8cb719f6002c02585730d5616a4461812118c201ac089803116722a9c180900710fd01d6397805b0f421f6a015c02b00e71fb44fb8cfb0d5632dc09089f51b22204c8588393151a107c25e8ea7010501ae00487ed13fe26b44fe8bf513ee32dc636821b168e2d340d48b4f0f56230c6f38cc11976368c1cc84f509ed012e00e804b01ba039c0058169034e42fa025c00b003a1fb44fb8cfb1a9227d45e6804b0ae601ac036800500d627f45fa8cc913ee33ec10d8b01169e01cc59787ab06b2230c6a882291ed6064c03f8ae7086641545a2406b93ee33ec2c982cb0ace104c03589fd17ea05f48f24073800a27f45fa859313da086c580884d0af22d444f187a1005202340d640538b260b2c2b580530acd01b602081131aa22cec72b8301078201c433d8a2b067101ae0be805b1f964bc43638e8e80a718540ea84db250a16440be8c3303ae1042025c5730016012400e804b0fda27dc67d8d4913ea2f344fe8bf500a62c347d18b3a80a732dc40f8031009f2c2c7d18b38809700143f689f719f635244ff89ad19e227f45fa821b165e2c045a68b4f0f5615347b581231e9a33044b484f70c0a258c65d817302ee0d645738d7502a101260b880dd025204e40b481a70d560c042a687ed13ee27d44898bcd194a20c46328fd91e4a01c47f3808f09e219ec19c88eb116e419c0c68d4718ad011e30d81e2807b05bc77f401f946a2cbc5a68b4f0d561fb44fb89fd19d633ec65b8bf5024231847a689690c0a2a24062817c803b0d5c00240118bde1caa005c34300090026186800580220014127800b054a08dc023801f06b6010c00482bf069a0072004c1670a721e1c19282f91e72391441886b50d6e0f2466c86510b06002404880db05b9007e0238011000a093c11b8363003b007c102400580220074024827f000a002c01e82a4800b002c1528787038208dc0b383650f5e0904043800517820a7c4df84591932009c8d98cd707610126008800b054a08dc0b3804700960d6c02188070646013c17c8229009204745e4404f801600441528167003a) (ReplayFast.packedGroup 6 0x2fd475989b706461e044f180ab053e06b482a82db0fad0046000800f069e18fc0088807002b0004007834f0c7e002c242401180021672007c043001600043d782bf078205f43de400980020c92001c167000300d40008011002e090c00480bd0005002600b80110fda27dc65b8c6d00020db400e80150072002401485f50a724014903803710de003c00f400980560004008800b002e1fb400e89fd17ea00548dc92cb13fe33c44fb8cb701060db42c98023004e0a2403d802503d20084512872f1b22204c2fd85f90011000e0018b82805300a45ba40238b26009c20340118f560004008804301061fb44ff8cf1144a27dc65b8c6d00020db42fa8539200a008c6c890ff2046132c00f40118056000400e87ed13fe33c44fa8d0b0106289400b8033007a010c005801100620aac4fa8d0b13fa2fd4000836d00c500f63f6802b003a005c01989fd17ea001c00580150356020c3f689ff19e22894008cceb002100e64fe8bf5010600041b6814715e900de29c8210805700ac01ac017003a002c5e381be8057005400b8fcb00b600041b687eb10ee27dc67d8cb7110a352454485f90bf600aa019c00106da0112017c109005d00c60418f6308a900be03780a5109a030a015c00902420a3c5cf8faf2431000e0018b808053000c5b9400591ba0012013c9ed000900864f7800480130024440401f8012216200dc39d0009005e4038000802b010c000400f8e921cfc5d3400d8bf60e4c40c4001800a000406e835701ce002c8b8816880030034000800f002a002c3f680350782111200ac17d001a003c0058f00801f0014000800d002a1af43d58357003e008400b818500161fb44fb89f518da32dc5e680270082003c01885f52136481c80285550722132c51787970035009e3088a3c802f001400a800b001e1e0400b81cd075a03d431283ff0ade10e401c803f005e088200bc005109a1de40138441236a005c03e803905e608241104027800a1de489486df042639b403e856f0a56025c27084af044100863f78ceb07de0f040058b391462004200fc005002a0d5c000800d0fda27dc4fa8cb7179a002c00f866f009600ac01980310b6e426c8e6817d0a6e04bc0138021005213643cc83da8067001442682cb02fa00dc3bc8033225208342208d81183246d417982af04da00f429280190c3232aa01ec84d0e46157c34f4033806e00cc3bc803d0073001422084390daa00e201ec00505961b7c2b78aa1012e14ac2568404806f001416581cd075a03d40c8856f07fe0182019ce6b000900ae0028001001600343f689f5003e19bc025884d179a27dc65b801506ae11b415580ff0a5a00c42db909b025e473401487810a620a54397877905da36440e686130e1a0194271402990622f0438f84d91679007e00287ed001627fc6788357001a0d6400f401b872212f4517866b0b9900062b9800d0fda27dc4fa8bcd003600a40208033001608d4328803506022f048748fe70056260427d80010206014201aca3104922cfa019c0050052006c3f689f5179a27dc65b8c6d001a005435e87ab06ae002c018909b0bea40149038539072221bc6aa84cb012a28ba018c15f1a2100b637c807f005d00a63f689f50ae60034016866f005200c40058b3f000600ca018c7ed13ea00342b9802d0cde00a44fe8bf5002a03240058b31006200ce0be8b3c80631e4414380fa805b0014006800b06ae1fb44ff8cf1005a007e512817d0fda27d45638bcd13ee32dc0b09169003d00b6002800d00160d5c2b9812702fa1fb456389f7196e05848b48f251982160c0158a31017e2cf2015c9f5179a27dc1e0860c803f3c94660858319c2239405f801f1f462cf200dc0050fda003400a801b0056164c4f68a0100f60d0c0038025000a1fb404189ff19e200740f48eeb077228941244025800a10fc87d80250d85001e002859313da280403d83430756084c426877905e62a6c157823f259205645508007147615946b3881d0f9d00ae002808313fe33c44fa8bcd19d600341ab8a250016013c008c0090021006e00a80830056006c2c9861500a60b2c885856b0b12062c233401b802a00ac041854b0fda27fc67889f5179a27dc2b9800d0d7a2894018801d0016024c00d802d138a10f2016c02d173100c600280830fda27fc678802b144a152c4fa8bcd13ee15cc35e87ab06ae002c049801b005a00a459c402d80121fb456389ff19e227f46b08cc913ee32dc8b48f251982160c27b8ce1112e232c4728f35017e23b400f804d231e03a4111802d00d20e442178677197500b600482032361007e4fa8bcd13ee244c65b864115fe066c18083c100e20e147e4811480372c0c7d18b30801b002400a87ed001a27dc5a48c6d196e006c5a3812f003e1b5c08f9004803f2d243f689f5003649c46858b47236e27dc65b8c6d20ba04bc07289fd17ea3a4451a801f16a6317c01983db099a3ce4016401f800a2d240728b4d13fa2fd451a8357160215e45a880ff168a197c1a18b2e80372d244fa90e51a1627f45fa8d611992007c00d8ea100b20aac5a9401b800a19bc5a4815b05962d1492b845905ce2b9c00d8b530f0e317c6d386bf0de5006e00287ab06ae006c580401f800a4cb466c8b5306ae077a006ca350fda27dc6368cb7001a2d1c00f85f5200a481c29c829d011a132c6aa401f800a)) (q (ReplayFast.packedGroup 4 0xaac38940198002004c002c0010022003c00b827f0a7e00043ab8e8b053e00141ad8083001608144c582be802f00043d780110016001c04182bf069e08140008011003a0d6c11487ab07823d7c418890b00261e6c3ce8cc90eae3c94745808f053e23cc06740118002003c00b801d06b60084127801104fe193440383230106081400582bf1d663aa48364011800600040078021049e14e42fa81af0022005c00e8019100e01e400f40198002000c004824f0a7206bc1ad801b06da1aac296807f00aa166c02b8807064601e4009800b057e3acc72289bf060633ec4428f6b151e1ca4209841f091e00ec23188e701620062010c001000606bc0078011002e00741ad836d0d56020c102802104fe14fc00582bf0452201c191807900263acc72289bf138e0c0c67d8885121e3dac3948155014e0f2403b40218002000c04181af06b62134355802f0016164c191807900260afc75989bf19f6221479e8a8f0e5207bc209825d0ace39b42df80b301320f8429289ce803f00041fd824e802f000400e835b001e005c12785390f5e06bc355800b057e0f041148db2802f00043d7800f035e1aac0418205002e09fc29f800b057e0b0c1e091ec802f00040088083040a1ebc42681af0d56002c2c982bf0586009c1e0801d06b608a45f4890b1992) (q (ReplayFast.packedGroup 3 0x4001800f000a01e400983230d6600741ad8007049e17d429c800b057e39147598303137e31b465b888510321ca4393828f0936127c4908ee6800f0004008800f000a0c8c0098865069e0aac00381d2800b201c000800f000a002413f864d049e14e43d7800b057e0b0c1e0808317c20812004c001000600240078005049e14e43d78015064601e400986b300160b0c2488355125e281c32989cd001a04ea00ac001002200741ad800f000a093c3d78015001600b415f82c3053e0004004800304520f0429c8083040a2fa46d989070d6e31b465b89131f921c12002c0010032003c0088017000a09fc1918865069e) (ReplayFast.packedGroup 1 0x1000a000c3c3800f00160afc0038323003a0d6c7598895105d001e0058807000200140e882be800b001400082a4800b))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2459785 : (runProg 6 (evenMask 217) (s2459785,get4 s2459785 0) p2459785).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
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
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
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
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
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
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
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
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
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
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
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
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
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
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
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
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h44 h51 h52 h58 h59 h61 h63 h64 h92 h96 h115 h122 h125 h191
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u28 := (R u92 Z1375 92)
  have u32 := (R u96 Z1587 96)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2459785 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u125 (R u121 Z3137 121) 125),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z868,Z3864,Z868,Z868⟩,(R u1 Z1653 1),Z2342⟩,⟨⟨(R u7 Z286 7),Z3380,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z1053 u69 69),Z3957,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1828,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z474,Z3569,Z474,Z474⟩,⟨(R u57 Z1229 57),Z4034,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u71 Z1999 71),Z2689⟩,⟨⟨(R u70 Z667 70),Z3716,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R Z1452 u61 61),Z4127,(R Z1452 u61 61),(R Z1452 u61 61)⟩,(R (R Z2194 u44 44) u59 59),Z2806⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u125 Z3192 125),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z900,Z3901,Z900,Z900⟩,Z1704,Z2366⟩,⟨⟨(R u71 Z313 71),Z3425,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1089 70),Z3975,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1874 u5 5),Z2483⟩,⟨⟨Z519,Z3609,Z519,Z519⟩,⟨(R u92 Z1307 92),Z4054,(R u92 Z1307 92),(R u92 Z1307 92)⟩,Z2035,Z2710⟩,⟨⟨(R u7 Z703 7),Z3754,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R u96 Z1510 96),Z4149,(R u96 Z1510 96),(R u96 Z1510 96)⟩,Z2257,Z2836⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3304,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z951,Z3919,Z951,Z951⟩,Z1736,Z2387⟩,⟨⟨(R u1 Z379 1),Z3477,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1127 7),Z3995,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u6 Z1915 6),Z2548⟩,⟨⟨(R u92 Z569 92),Z3644,(R u92 Z569 92),(R u92 Z569 92)⟩,⟨(R (R Z1374 u89 89) u123 123),Z4074,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u57 Z2078 57),Z2762⟩,⟨⟨Z752,Z3787,Z752,Z752⟩,(R u63 Z1547 63),Z2275,Z2891⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3327,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1013,Z3939,Z1013,Z1013⟩,Z1774,Z2413⟩,⟨⟨Z437,Z3515,Z437,Z437⟩,⟨Z1176,Z4015,Z1176,Z1176⟩,Z1952,(R Z2593 u122 122)⟩,⟨⟨(R Z628 u69 69),Z3683,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u92 Z1417 92),Z4106,(R u92 Z1417 92),(R u92 Z1417 92)⟩,Z2156,Z2785⟩,⟨⟨(R u1 Z808 1),Z3828,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u96 (R u92 Z1619 92) 96),(R u125 Z2310 125),(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u125 (R u121 Z3150 121) 125),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z876,Z3874,Z876,Z876⟩,(R u1 Z1659 1),Z2348⟩,⟨⟨(R u7 Z294 7),Z3386,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1057,Z3961,Z1057,Z1057⟩,Z1839,Z2465⟩,⟨⟨Z481,Z3575,Z481,Z481⟩,⟨(R u57 Z1235 57),Z4039,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u71 Z2004 71),Z2693⟩,⟨⟨(R u70 Z674 70),Z3722,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1481,Z4132,Z1481,Z1481⟩,(R (R Z2217 u105 105) u123 123),(R u51 Z2812 51)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3204,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u51 Z907 51),Z3905,(R u51 Z907 51),(R u51 Z907 51)⟩,Z1715,Z2371⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3434,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1100 70),Z3981,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1880,Z2487⟩,⟨⟨Z528,Z3620,Z528,Z528⟩,⟨Z1322,Z4059,Z1322,Z1322⟩,Z2049,(R Z2722 u61 61)⟩,⟨⟨(R u71 Z717 71),Z3759,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1514,Z4159,Z1514,Z1514⟩,Z2261,(R (R Z2858 u115 115) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u96 Z3308 96),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z972 u28 28),Z3923,(R Z972 u28 28),(R Z972 u28 28)⟩,Z1744,(R u63 Z2392 63)⟩,⟨⟨(R u1 Z386 1),Z3488,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u71 Z1144 71),Z3999,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u6 Z1923 6),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z590,Z3653,Z590,Z590⟩,⟨(R u92 Z1405 92),Z4080,(R u92 Z1405 92),(R u92 Z1405 92)⟩,Z2086,Z2767⟩,⟨⟨(R u96 Z775 96),Z3801,(R u96 Z775 96),(R u96 Z775 96)⟩,(R u63 Z1553 63),Z2280,Z2898⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3335,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z1027 u5 5),Z3943,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1796 u115 115),(R Z2432 u127 127)⟩,⟨⟨Z446,Z3522,Z446,Z446⟩,⟨(R u96 Z1191 96),Z4020,(R u96 Z1191 96),(R u96 Z1191 96)⟩,(R u7 Z1968 7),(R u51 Z2613 51)⟩,⟨⟨(R u6 Z635 6),Z3694,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R u92 Z1421 92),Z4111,(R u92 Z1421 92),(R u92 Z1421 92)⟩,(R Z2165 u105 105),Z2790⟩,⟨⟨(R u65 Z824 65),Z3835,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u96 (R u92 Z1624 92) 96),Z2329,Z3052⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R Z3179 u58 58) u61 61) u64 64),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z886,Z3878,Z886,Z886⟩,(R u65 Z1679 65),Z2354⟩,⟨⟨(R u71 Z301 71),Z3408,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1067 6),Z3965,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1848,Z2471⟩,⟨⟨Z495,Z3589,Z495,Z495⟩,⟨Z1275,Z4044,Z1275,Z1275⟩,Z2017,(R Z2697 u115 115)⟩,⟨⟨Z682,Z3737,Z682,Z682⟩,⟨Z1490,Z4137,Z1490,Z1490⟩,(R (R Z2222 u105 105) u123 123),(R u63 (R u51 Z2817 51) 63)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z919,Z3909,Z919,Z919⟩,Z1721,Z2377⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3441,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1110,Z3985,Z1110,Z1110⟩,Z1892,(R u57 Z2497 57)⟩,⟨⟨(R Z549 u44 44),Z3629,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨Z1339,Z4065,Z1339,Z1339⟩,Z2060,Z2754⟩,⟨⟨(R u71 Z726 71),Z3775,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R u96 Z1522 96),Z4165,(R u96 Z1522 96),(R u96 Z1522 96)⟩,Z2265,(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨⟨Z163,Z3317,Z163,Z163⟩,⟨(R (R Z977 u28 28) u52 52),Z3929,(R (R Z977 u28 28) u52 52),(R (R Z977 u28 28) u52 52)⟩,Z1748,(R u63 Z2396 63)⟩,⟨⟨(R u65 Z405 65),Z3500,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1152 71),Z4005,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u70 Z1938 70),Z2579⟩,⟨⟨(R Z602 u5 5),Z3660,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u92 Z1409 92),Z4085,(R u92 Z1409 92),(R u92 Z1409 92)⟩,Z2126,Z2775⟩,⟨⟨Z787,Z3810,Z787,Z787⟩,(R u96 Z1563 96),Z2289,Z2903⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3351,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1034,Z3947,Z1034,Z1034⟩,Z1803,Z2437⟩,⟨⟨Z460,Z3547,Z460,Z460⟩,⟨Z1202,Z4024,Z1202,Z1202⟩,(R u7 Z1977 7),(R (R (R u51 Z2618 51) u52 52) u59 59)⟩,⟨⟨(R u6 Z644 6),Z3703,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1430,Z4116,Z1430,Z1430⟩,(R Z2169 u122 122),Z2794⟩,⟨⟨Z847,Z3841,Z847,Z847⟩,(R u96 (R u92 Z1630 92) 96),Z2333,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3183 u58 58) u61 61),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z895,Z3896,Z895,Z895⟩,Z1696,Z2359⟩,⟨⟨(R u71 Z309 71),Z3415,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1074 6),Z3971,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1858,Z2476⟩,⟨⟨Z510,Z3598,Z510,Z510⟩,⟨(R (R Z1292 u28 28) u58 58),Z4049,(R (R Z1292 u28 28) u58 58),(R (R Z1292 u28 28) u58 58)⟩,Z2025,Z2703⟩,⟨⟨(R u7 Z695 7),Z3746,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R Z1502 u32 32),Z4143,(R Z1502 u32 32),(R Z1502 u32 32)⟩,Z2253,(R u63 Z2821 63)⟩⟩,⟨⟨⟨Z88,(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191),Z88,Z88⟩,⟨Z935,Z3915,Z935,Z935⟩,Z1727,Z2381⟩,⟨⟨(R u1 Z370 1),Z3469,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1120 7),Z3991,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1905,(R u57 Z2505 57)⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3637,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,⟨(R (R Z1347 u28 28) u59 59),Z4069,(R (R Z1347 u28 28) u59 59),(R (R Z1347 u28 28) u59 59)⟩,(R u57 Z2070 57),Z2758⟩,⟨⟨(R u71 Z732 71),Z3782,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1532,Z2269,(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨⟨Z189,Z3321,Z189,Z189⟩,⟨(R u92 Z995 92),Z3933,(R u92 Z995 92),(R u92 Z995 92)⟩,(R u51 Z1754 51),Z2404⟩,⟨⟨Z428,Z3509,Z428,Z428⟩,⟨Z1158,Z4009,Z1158,Z1158⟩,(R u70 Z1947 70),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z610,Z3668,Z610,Z610⟩,⟨(R u96 (R u92 Z1413 92) 96),Z4102,(R u96 (R u92 Z1413 92) 96),(R u96 (R u92 Z1413 92) 96)⟩,(R (R Z2141 u44 44) u58 58),Z2781⟩,⟨⟨(R u1 Z800 1),Z3817,(R u1 Z800 1),(R u1 Z800 1)⟩,(R Z1586 u127 127),(R Z2300 u61 61),Z2908⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3373,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1041,Z3951,Z1041,Z1041⟩,(R Z1822 u52 52),(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z469,Z3563,Z469,Z469⟩,⟨(R u57 Z1220 57),Z4029,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u71 Z1991 71),Z2685⟩,⟨⟨(R u6 Z651 6),Z3710,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1440,Z4121,Z1440,Z1440⟩,Z2185,Z2801⟩,⟨⟨Z858,Z3860,Z858,Z858⟩,(R u1 Z1644 1),Z2337,(R u92 Z3097 92)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u125 (R u121 Z3138 121) 125),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z870,Z3866,Z870,Z870⟩,(R u1 Z1655 1),Z2343⟩,⟨⟨(R u7 Z287 7),Z3382,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z1054 u69 69),Z3958,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1830,Z2462⟩,⟨⟨Z477,Z3570,Z477,Z477⟩,⟨(R u57 Z1231 57),Z4036,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u71 Z2000 71),Z2690⟩,⟨⟨(R u70 Z668 70),Z3718,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R Z1453 u61 61),Z4128,(R Z1453 u61 61),(R Z1453 u61 61)⟩,(R (R Z2195 u44 44) u59 59),(R u51 Z2807 51)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u125 Z3193 125),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u51 Z902 51),Z3902,(R u51 Z902 51),(R u51 Z902 51)⟩,Z1705,Z2367⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3427,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1093 70),Z3976,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1875 u5 5),Z2484⟩,⟨⟨Z521,Z3610,Z521,Z521⟩,⟨(R u92 Z1309 92),Z4055,(R u92 Z1309 92),(R u92 Z1309 92)⟩,Z2036,Z2712⟩,⟨⟨(R u7 Z704 7),Z3756,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R u96 Z1511 96),Z4150,(R u96 Z1511 96),(R u96 Z1511 96)⟩,Z2258,(R (R Z2853 u115 115) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u96 Z3305 96),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z952,Z3920,Z952,Z952⟩,Z1741,(R u63 Z2388 63)⟩,⟨⟨(R u1 Z382 1),Z3479,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u7 Z1129 7),Z3996,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u6 Z1918 6),Z2551⟩,⟨⟨Z575,Z3645,Z575,Z575⟩,⟨(R u96 (R u92 Z1402 92) 96),Z4075,(R u96 (R u92 Z1402 92) 96),(R u96 (R u92 Z1402 92) 96)⟩,(R u57 Z2080 57),Z2764⟩,⟨⟨(R Z760 u32 32),Z3789,(R Z760 u32 32),(R Z760 u32 32)⟩,(R u63 Z1549 63),Z2276,Z2895⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3328,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z1019,Z3940,Z1019,Z1019⟩,Z1777,Z2415⟩,⟨⟨Z440,Z3517,Z440,Z440⟩,⟨(R Z1184 u32 32),Z4016,(R Z1184 u32 32),(R Z1184 u32 32)⟩,Z1958,(R u51 Z2606 51)⟩,⟨⟨(R Z630 u69 69),Z3689,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R u96 (R u92 Z1418 92) 96),Z4108,(R u96 (R u92 Z1418 92) 96),(R u96 (R u92 Z1418 92) 96)⟩,Z2158,Z2786⟩,⟨⟨(R u1 Z811 1),Z3829,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u96 (R u92 Z1620 92) 96),(R u125 Z2316 125),(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R u125 Z3155 125) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z878,Z3875,Z878,Z878⟩,Z1661,Z2351⟩,⟨⟨(R u7 Z295 7),Z3388,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u6 Z1060 6),Z3962,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1842,Z2466⟩,⟨⟨Z484,Z3577,Z484,Z484⟩,⟨Z1237,Z4040,Z1237,Z1237⟩,Z2005,(R Z2694 u115 115)⟩,⟨⟨(R u70 Z676 70),Z3724,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1486,Z4133,Z1486,Z1486⟩,(R (R Z2219 u105 105) u123 123),(R u51 Z2813 51)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z3210 u122 122),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u51 Z911 51),Z3906,(R u51 Z911 51),(R u51 Z911 51)⟩,Z1716,Z2372⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3436,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1102 70),Z3982,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1881,(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨Z529,Z3623,Z529,Z529⟩,⟨Z1333,Z4060,Z1333,Z1333⟩,Z2051,(R Z2726 u61 61)⟩,⟨⟨(R u71 Z720 71),Z3760,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R u96 Z1518 96),Z4160,(R u96 Z1518 96),(R u96 Z1518 96)⟩,Z2262,Z2859⟩⟩,⟨⟨⟨Z141,(R u96 Z3309 96),Z141,Z141⟩,⟨(R (R Z973 u28 28) u52 52),Z3924,(R (R Z973 u28 28) u52 52),(R (R Z973 u28 28) u52 52)⟩,Z1745,Z2393⟩,⟨⟨Z391,Z3489,Z391,Z391⟩,⟨(R u71 Z1146 71),Z4000,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u6 Z1924 6),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z596,Z3654,Z596,Z596⟩,⟨(R u96 (R u92 Z1406 92) 96),Z4081,(R u96 (R u92 Z1406 92) 96),(R u96 (R u92 Z1406 92) 96)⟩,Z2117,Z2768⟩,⟨⟨Z778,Z3803,Z778,Z778⟩,(R Z1555 u32 32),Z2281,Z2899⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3337,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z1028 u5 5),Z3944,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R Z1798 u115 115),(R Z2433 u127 127)⟩,⟨⟨Z451,Z3524,Z451,Z451⟩,⟨Z1196,Z4021,Z1196,Z1196⟩,(R u7 Z1973 7),(R (R (R u51 Z2615 51) u52 52) u59 59)⟩,⟨⟨(R u6 Z638 6),Z3696,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R u92 Z1425 92),Z4113,(R u92 Z1425 92),(R u92 Z1425 92)⟩,(R (R Z2166 u105 105) u122 122),Z2791⟩,⟨⟨(R u65 Z830 65),Z3837,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u96 (R u92 Z1625 92) 96),Z2330,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z889,Z3879,Z889,Z889⟩,Z1693,Z2356⟩,⟨⟨(R u71 Z302 71),Z3410,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1069 6),Z3966,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1849,Z2472⟩,⟨⟨Z496,Z3591,Z496,Z496⟩,⟨Z1277,Z4045,Z1277,Z1277⟩,Z2019,(R Z2698 u115 115)⟩,⟨⟨Z686,Z3739,Z686,Z686⟩,⟨Z1491,Z4138,Z1491,Z1491⟩,Z2250,(R u51 Z2818 51)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z925,Z3910,Z925,Z925⟩,Z1722,Z2378⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3443,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z1113 7),Z3986,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R Z1900 u69 69),(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3632,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,⟨(R (R Z1344 u28 28) u59 59),Z4066,(R (R Z1344 u28 28) u59 59),(R (R Z1344 u28 28) u59 59)⟩,Z2061,Z2755⟩,⟨⟨(R u71 Z727 71),Z3776,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u96 Z1523 96),Z2266,(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨⟨Z164,Z3318,Z164,Z164⟩,⟨(R u92 Z986 92),Z3930,(R u92 Z986 92),(R u92 Z986 92)⟩,(R u51 Z1749 51),(R u63 Z2398 63)⟩,⟨⟨Z421,Z3501,Z421,Z421⟩,⟨(R u71 Z1153 71),Z4006,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u70 Z1940 70),Z2580⟩,⟨⟨(R Z604 u5 5),Z3661,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨(R u92 Z1410 92),Z4086,(R u92 Z1410 92),(R u92 Z1410 92)⟩,Z2135,Z2776⟩,⟨⟨Z792,Z3811,Z792,Z792⟩,(R u96 Z1565 96),Z2294,Z2904⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3352,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1035,Z3948,Z1035,Z1035⟩,Z1806,Z2439⟩,⟨⟨Z463,Z3550,Z463,Z463⟩,⟨(R u96 Z1204 96),Z4025,(R u96 Z1204 96),(R u96 Z1204 96)⟩,(R u7 Z1978 7),(R (R (R u51 Z2619 51) u52 52) u59 59)⟩,⟨⟨(R u6 Z647 6),Z3706,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1431,Z4118,Z1431,Z1431⟩,Z2170,Z2796⟩,⟨⟨Z849,Z3854,Z849,Z849⟩,(R u96 (R u92 Z1632 92) 96),Z2334,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3184 u58 58) u64 64),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z896,Z3897,Z896,Z896⟩,Z1698,Z2360⟩,⟨⟨(R u71 Z310 71),Z3417,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1076 6),Z3972,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1860,Z2478⟩,⟨⟨Z512,Z3602,Z512,Z512⟩,⟨(R (R Z1293 u28 28) u58 58),Z4051,(R (R Z1293 u28 28) u58 58),(R (R Z1293 u28 28) u58 58)⟩,Z2028,Z2704⟩,⟨⟨(R u7 Z697 7),Z3749,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R Z1505 u32 32),Z4144,(R Z1505 u32 32),(R Z1505 u32 32)⟩,Z2254,(R u63 (R u51 Z2823 51) 63)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3301,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z947 u115 115),Z3916,(R Z947 u115 115),(R Z947 u115 115)⟩,Z1730,Z2382⟩,⟨⟨(R u1 Z373 1),Z3470,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1122 7),Z3992,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u6 Z1909 6),(R u57 Z2506 57)⟩,⟨⟨(R u92 Z556 92),Z3639,(R u92 Z556 92),(R u92 Z556 92)⟩,⟨(R Z1348 u59 59),Z4070,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u57 Z2072 57),Z2759⟩,⟨⟨Z735,Z3783,Z735,Z735⟩,Z1534,Z2272,Z2888⟩⟩,⟨⟨⟨Z190,Z3322,Z190,Z190⟩,⟨Z1000,Z3934,Z1000,Z1000⟩,(R u51 Z1760 51),Z2409⟩,⟨⟨Z431,Z3510,Z431,Z431⟩,⟨Z1163,Z4010,Z1163,Z1163⟩,(R u70 Z1949 70),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z613,Z3670,Z613,Z613⟩,⟨(R u96 (R u92 Z1414 92) 96),Z4103,(R u96 (R u92 Z1414 92) 96),(R u96 (R u92 Z1414 92) 96)⟩,(R Z2142 u58 58),Z2782⟩,⟨⟨(R u1 Z802 1),Z3823,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u96 (R u92 Z1614 92) 96),(R Z2301 u61 61),Z2909⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3375,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1043,Z3952,Z1043,Z1043⟩,(R (R Z1823 u44 44) u52 52),(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z471,Z3564,Z471,Z471⟩,⟨(R u57 Z1223 57),Z4030,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u71 Z1993 71),Z2686⟩,⟨⟨(R u6 Z653 6),Z3712,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1442,Z4123,Z1442,Z1442⟩,Z2188,Z2802⟩,⟨⟨Z860,Z3861,Z860,Z860⟩,(R u1 Z1647 1),Z2339,(R u92 Z3098 92)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u125 (R u121 Z3148 121) 125),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z872,Z3868,Z872,Z872⟩,(R u1 Z1656 1),Z2345⟩,⟨⟨(R u7 Z292 7),Z3384,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R Z1055 u69 69),Z3959,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1836,Z2463⟩,⟨⟨Z478,Z3572,Z478,Z478⟩,⟨(R u57 Z1232 57),Z4037,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u71 Z2002 71),Z2691⟩,⟨⟨(R u70 Z670 70),Z3719,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R Z1454 u61 61),Z4129,(R Z1454 u61 61),(R Z1454 u61 61)⟩,(R Z2196 u59 59),(R u63 Z2808 63)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u125 Z3194 125),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z903,Z3903,Z903,Z903⟩,Z1707,Z2368⟩,⟨⟨Z315,Z3432,Z315,Z315⟩,⟨(R u70 Z1095 70),Z3979,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1876 u5 5),Z2485⟩,⟨⟨Z522,Z3611,Z522,Z522⟩,⟨Z1312,Z4056,Z1312,Z1312⟩,Z2045,Z2713⟩,⟨⟨(R u7 Z706 7),Z3757,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1512,Z4151,Z1512,Z1512⟩,Z2259,(R (R Z2854 u115 115) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u96 Z3306 96),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z954,Z3921,Z954,Z954⟩,Z1742,Z2389⟩,⟨⟨(R u1 Z383 1),Z3483,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u7 Z1130 7),Z3997,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u6 Z1920 6),Z2560⟩,⟨⟨Z580,Z3651,Z580,Z580⟩,⟨(R u92 Z1403 92),Z4078,(R u92 Z1403 92),(R u92 Z1403 92)⟩,(R u57 Z2081 57),Z2765⟩,⟨⟨(R Z763 u32 32),Z3791,(R Z763 u32 32),(R Z763 u32 32)⟩,(R u63 Z1550 63),Z2277,Z2896⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3331,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1022,Z3941,Z1022,Z1022⟩,Z1783,Z2419⟩,⟨⟨Z442,Z3519,Z442,Z442⟩,⟨(R Z1187 u32 32),Z4017,(R Z1187 u32 32),(R Z1187 u32 32)⟩,(R u7 Z1965 7),(R u51 Z2607 51)⟩,⟨⟨(R Z632 u69 69),Z3690,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨(R u96 (R u92 Z1419 92) 96),Z4109,(R u96 (R u92 Z1419 92) 96),(R u96 (R u92 Z1419 92) 96)⟩,Z2161,Z2787⟩,⟨⟨Z814,Z3830,Z814,Z814⟩,(R u96 Z1621 96),(R u125 Z2318 125),(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3158,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z880,Z3876,Z880,Z880⟩,(R u65 Z1670 65),Z2352⟩,⟨⟨(R u7 Z297 7),Z3390,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u6 Z1063 6),Z3963,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1846,Z2468⟩,⟨⟨Z490,Z3578,Z490,Z490⟩,⟨Z1269,Z4041,Z1269,Z1269⟩,Z2011,(R Z2695 u115 115)⟩,⟨⟨(R u70 Z677 70),Z3733,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1487,Z4135,Z1487,Z1487⟩,(R (R Z2220 u105 105) u123 123),(R u63 Z2814 63)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u63 Z3231 63),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u51 Z913 51),Z3907,(R u51 Z913 51),(R u51 Z913 51)⟩,Z1717,Z2374⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3437,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1103 70),Z3983,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1883,(R u57 Z2493 57)⟩,⟨⟨Z532,Z3625,Z532,Z532⟩,⟨Z1334,Z4061,Z1334,Z1334⟩,Z2054,(R Z2749 u113 113)⟩,⟨⟨(R u71 Z721 71),Z3762,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R u96 Z1519 96),Z4162,(R u96 Z1519 96),(R u96 Z1519 96)⟩,Z2263,Z2862⟩⟩,⟨⟨⟨Z161,(R u96 Z3310 96),Z161,Z161⟩,⟨(R (R Z975 u28 28) u52 52),Z3925,(R (R Z975 u28 28) u52 52),(R (R Z975 u28 28) u52 52)⟩,Z1746,(R u63 Z2394 63)⟩,⟨⟨(R u65 Z396 65),Z3491,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1148 71),Z4001,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u6 Z1925 6),(R Z2566 u58 58)⟩,⟨⟨Z599,Z3656,Z599,Z599⟩,⟨(R u96 (R u92 Z1407 92) 96),Z4082,(R u96 (R u92 Z1407 92) 96),(R u96 (R u92 Z1407 92) 96)⟩,Z2122,Z2770⟩,⟨⟨(R u96 Z781 96),Z3805,(R u96 Z781 96),(R u96 Z781 96)⟩,(R u96 Z1561 96),Z2283,Z2901⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3339,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1031,Z3945,Z1031,Z1031⟩,Z1799,(R Z2434 u127 127)⟩,⟨⟨Z454,Z3545,Z454,Z454⟩,⟨(R u96 Z1198 96),Z4022,(R u96 Z1198 96),(R u96 Z1198 96)⟩,(R u7 Z1974 7),(R (R (R u51 Z2616 51) u52 52) u59 59)⟩,⟨⟨(R u6 Z641 6),Z3697,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1428,Z4114,Z1428,Z1428⟩,(R (R Z2167 u105 105) u122 122),Z2792⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3839,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u96 Z1627 96),Z2331,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z892,Z3881,Z892,Z892⟩,Z1694,Z2357⟩,⟨⟨(R u71 Z303 71),Z3412,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1071 6),Z3969,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1850,Z2473⟩,⟨⟨Z500,Z3593,Z500,Z500⟩,⟨Z1286,Z4046,Z1286,Z1286⟩,Z2022,Z2700⟩,⟨⟨(R u7 Z691 7),Z3742,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1499,Z4140,Z1499,Z1499⟩,Z2251,(R u51 Z2819 51)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z926,Z3911,Z926,Z926⟩,Z1724,Z2379⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3445,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u7 Z1116 7),Z3987,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1901 u69 69),(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3633,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,⟨(R (R Z1345 u28 28) u59 59),Z4067,(R (R Z1345 u28 28) u59 59),(R (R Z1345 u28 28) u59 59)⟩,Z2063,Z2756⟩,⟨⟨(R u71 Z729 71),Z3778,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1525,Z2267,(R Z2883 u64 64)⟩⟩,⟨⟨⟨Z187,Z3319,Z187,Z187⟩,⟨(R u92 Z988 92),Z3931,(R u92 Z988 92),(R u92 Z988 92)⟩,Z1751,(R u63 Z2399 63)⟩,⟨⟨Z424,Z3505,Z424,Z424⟩,⟨(R u71 Z1155 71),Z4007,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u70 Z1944 70),Z2583⟩,⟨⟨Z607,Z3663,Z607,Z607⟩,⟨(R u92 Z1411 92),Z4087,(R u92 Z1411 92),(R u92 Z1411 92)⟩,(R (R Z2138 u44 44) u58 58),Z2777⟩,⟨⟨(R u1 Z795 1),Z3813,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u96 Z1566 96),(R Z2297 u61 61),Z2906⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3353,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1037,Z3949,Z1037,Z1037⟩,(R (R Z1820 u44 44) u52 52),Z2444⟩,⟨⟨Z466,Z3555,Z466,Z466⟩,⟨(R u96 Z1207 96),Z4027,(R u96 Z1207 96),(R u96 Z1207 96)⟩,Z1979,(R (R u51 Z2620 51) u59 59)⟩,⟨⟨(R u6 Z648 6),Z3707,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1433,Z4119,Z1433,Z1433⟩,Z2181,Z2797⟩,⟨⟨Z854,Z3858,Z854,Z854⟩,(R u96 Z1637 96),Z2335,Z3095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u125 Z3186 125),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z897,Z3899,Z897,Z897⟩,Z1699,Z2361⟩,⟨⟨(R u71 Z311 71),Z3422,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1077 6),Z3973,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1866,Z2479⟩,⟨⟨Z513,Z3606,Z513,Z513⟩,⟨(R Z1294 u58 58),Z4052,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z2033,Z2706⟩,⟨⟨(R u7 Z700 7),Z3750,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R u96 Z1508 96),Z4145,(R u96 Z1508 96),(R u96 Z1508 96)⟩,Z2255,(R u63 (R u51 Z2824 51) 63)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3302,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z949 u115 115),Z3917,(R Z949 u115 115),(R Z949 u115 115)⟩,Z1731,Z2383⟩,⟨⟨(R u1 Z376 1),Z3471,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u7 Z1124 7),Z3993,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u6 Z1912 6),Z2541⟩,⟨⟨(R u92 Z563 92),Z3641,(R u92 Z563 92),(R u92 Z563 92)⟩,⟨(R u92 Z1354 92),Z4072,(R u92 Z1354 92),(R u92 Z1354 92)⟩,(R u57 Z2074 57),Z2760⟩,⟨⟨Z739,Z3784,Z739,Z739⟩,Z1545,Z2273,Z2889⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3323,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1004,Z3935,Z1004,Z1004⟩,(R u51 Z1763 51),Z2410⟩,⟨⟨Z433,Z3512,Z433,Z433⟩,⟨Z1167,Z4011,Z1167,Z1167⟩,(R u70 Z1950 70),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z619,Z3675,Z619,Z619⟩,⟨(R u92 Z1415 92),Z4104,(R u92 Z1415 92),(R u92 Z1415 92)⟩,(R (R Z2143 u44 44) u58 58),Z2783⟩,⟨⟨(R u1 Z804 1),Z3826,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u96 Z1617 96),(R Z2302 u61 61),Z2910⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3376,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1045,Z3955,Z1045,Z1045⟩,(R (R Z1824 u44 44) u52 52),(R Z2459 u64 64)⟩,⟨⟨Z472,Z3566,Z472,Z472⟩,⟨(R u57 Z1225 57),Z4032,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u71 Z1994 71),Z2687⟩,⟨⟨(R u70 Z661 70),Z3713,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1450 u61 61),Z4124,(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R (R Z2191 u44 44) u59 59),Z2803⟩,⟨⟨Z863,Z3862,Z863,Z863⟩,(R u1 Z1649 1),Z2340,(R (R Z3099 u122 122) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u125 (R u121 Z3149 121) 125),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z875,Z3873,Z875,Z875⟩,(R u1 Z1658 1),Z2346⟩,⟨⟨(R u7 Z293 7),Z3385,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R Z1056 u69 69),Z3960,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1837,Z2464⟩,⟨⟨Z480,Z3574,Z480,Z480⟩,⟨(R u57 Z1234 57),Z4038,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u71 Z2003 71),Z2692⟩,⟨⟨(R u70 Z673 70),Z3721,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R Z1475 u89 89),Z4130,(R Z1475 u89 89),(R Z1475 u89 89)⟩,Z2203,(R u63 (R u51 Z2811 51) 63)⟩⟩,⟨⟨⟨Z35,Z3198,Z35,Z35⟩,⟨(R u51 Z905 51),Z3904,(R u51 Z905 51),(R u51 Z905 51)⟩,Z1710,Z2369⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3433,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1099 70),Z3980,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1878 u5 5),Z2486⟩,⟨⟨Z527,Z3613,Z527,Z527⟩,⟨(R (R Z1320 u89 89) u122 122),Z4058,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,Z2048,(R Z2721 u61 61)⟩,⟨⟨(R u71 Z714 71),Z3758,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1513,Z4158,Z1513,Z1513⟩,Z2260,(R (R Z2857 u115 115) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3307,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z963,Z3922,Z963,Z963⟩,Z1743,(R u63 Z2390 63)⟩,⟨⟨(R u1 Z385 1),Z3486,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u71 Z1142 71),Z3998,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u6 Z1921 6),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z583,Z3652,Z583,Z583⟩,⟨(R u92 Z1404 92),Z4079,(R u92 Z1404 92),(R u92 Z1404 92)⟩,(R u57 Z2083 57),Z2766⟩,⟨⟨(R u96 Z768 96),Z3792,(R u96 Z768 96),(R u96 Z768 96)⟩,(R u63 Z1552 63),Z2278,Z2897⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3333,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z1025 u5 5),Z3942,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R Z1795 u115 115),Z2421⟩,⟨⟨Z443,Z3521,Z443,Z443⟩,⟨(R Z1189 u32 32),Z4018,(R Z1189 u32 32),(R Z1189 u32 32)⟩,(R u7 Z1967 7),(R u51 Z2610 51)⟩,⟨⟨Z633,Z3691,Z633,Z633⟩,⟨(R u96 (R u92 Z1420 92) 96),Z4110,(R u96 (R u92 Z1420 92) 96),(R u96 (R u92 Z1420 92) 96)⟩,(R (R Z2164 u105 105) u122 122),Z2788⟩,⟨⟨(R u65 Z821 65),Z3833,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u96 Z1623 96),(R Z2324 u105 105),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3178,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z884,Z3877,Z884,Z884⟩,(R u65 Z1673 65),Z2353⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3403,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1065 6),Z3964,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1847,Z2470⟩,⟨⟨Z493,Z3579,Z493,Z493⟩,⟨Z1274,Z4043,Z1274,Z1274⟩,Z2016,(R Z2696 u115 115)⟩,⟨⟨(R u70 Z679 70),Z3735,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1488,Z4136,Z1488,Z1488⟩,(R Z2221 u123 123),(R u63 Z2815 63)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u51 Z916 51),Z3908,(R u51 Z916 51),(R u51 Z916 51)⟩,Z1718,Z2376⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3439,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1105,Z3984,Z1105,Z1105⟩,Z1884,(R u57 Z2496 57)⟩,⟨⟨Z538,Z3627,Z538,Z538⟩,⟨Z1336,Z4063,Z1336,Z1336⟩,Z2059,Z2753⟩,⟨⟨(R u71 Z723 71),Z3763,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R u96 Z1520 96),Z4163,(R u96 Z1520 96),(R u96 Z1520 96)⟩,Z2264,Z2875⟩⟩,⟨⟨⟨Z162,(R Z3311 u127 127),Z162,Z162⟩,⟨(R (R Z976 u28 28) u52 52),Z3926,(R (R Z976 u28 28) u52 52),(R (R Z976 u28 28) u52 52)⟩,Z1747,Z2395⟩,⟨⟨(R u65 Z399 65),Z3495,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1150 71),Z4002,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1926,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R Z601 u5 5),Z3658,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u96 (R u92 Z1408 92) 96),Z4083,(R u96 (R u92 Z1408 92) 96),(R u96 (R u92 Z1408 92) 96)⟩,Z2124,Z2771⟩,⟨⟨(R u96 Z784 96),Z3806,(R u96 Z784 96),(R u96 Z784 96)⟩,(R u96 Z1562 96),Z2287,Z2902⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3341,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1032,Z3946,Z1032,Z1032⟩,Z1800,Z2435⟩,⟨⟨Z457,Z3546,Z457,Z457⟩,⟨(R u96 Z1200 96),Z4023,(R u96 Z1200 96),(R u96 Z1200 96)⟩,(R u7 Z1976 7),(R (R u51 Z2617 51) u52 52)⟩,⟨⟨(R u6 Z642 6),Z3701,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1429,Z4115,Z1429,Z1429⟩,(R (R Z2168 u105 105) u122 122),Z2793⟩,⟨⟨Z845,Z3840,Z845,Z845⟩,(R u96 Z1629 96),Z2332,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3182 u61 61) u64 64),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z894,Z3895,Z894,Z894⟩,Z1695,Z2358⟩,⟨⟨(R u71 Z308 71),Z3413,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1073 6),Z3970,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1851,Z2474⟩,⟨⟨Z507,Z3596,Z507,Z507⟩,⟨(R (R Z1291 u28 28) u58 58),Z4048,(R (R Z1291 u28 28) u58 58),(R (R Z1291 u28 28) u58 58)⟩,Z2023,Z2701⟩,⟨⟨(R u7 Z694 7),Z3743,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1500,Z4142,Z1500,Z1500⟩,Z2252,(R u63 Z2820 63)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z929,Z3912,Z929,Z929⟩,Z1725,Z2380⟩,⟨⟨Z368,Z3446,Z368,Z368⟩,⟨(R u7 Z1118 7),Z3988,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1904 u69 69),(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3635,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,⟨(R (R Z1346 u28 28) u59 59),Z4068,(R (R Z1346 u28 28) u59 59),(R (R Z1346 u28 28) u59 59)⟩,(R u57 Z2067 57),Z2757⟩,⟨⟨(R u71 Z730 71),Z3780,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1526,Z2268,(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨⟨Z188,Z3320,Z188,Z188⟩,⟨(R u92 Z992 92),Z3932,(R u92 Z992 92),(R u92 Z992 92)⟩,(R u51 Z1752 51),(R u63 Z2401 63)⟩,⟨⟨Z425,Z3508,Z425,Z425⟩,⟨(R u71 Z1156 71),Z4008,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u70 Z1946 70),Z2586⟩,⟨⟨Z609,Z3666,Z609,Z609⟩,⟨(R u96 (R u92 Z1412 92) 96),Z4088,(R u96 (R u92 Z1412 92) 96),(R u96 (R u92 Z1412 92) 96)⟩,(R (R Z2140 u44 44) u58 58),Z2780⟩,⟨⟨(R u1 Z798 1),Z3816,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1571,(R Z2299 u61 61),Z2907⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3372,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1039,Z3950,Z1039,Z1039⟩,(R Z1821 u44 44),Z2450⟩,⟨⟨Z468,Z3560,Z468,Z468⟩,⟨Z1212,Z4028,Z1212,Z1212⟩,(R u71 Z1988 71),Z2684⟩,⟨⟨(R u6 Z650 6),Z3708,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1439,Z4120,Z1439,Z1439⟩,Z2183,Z2800⟩,⟨⟨Z856,Z3859,Z856,Z856⟩,Z1640,Z2336,(R u92 Z3096 92)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u125 Z3187 125),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z898,Z3900,Z898,Z898⟩,Z1701,Z2362⟩,⟨⟨(R u71 Z312 71),Z3424,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1086 70),Z3974,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1869,Z2482⟩,⟨⟨Z516,Z3608,Z516,Z516⟩,⟨(R (R Z1295 u28 28) u58 58),Z4053,(R (R Z1295 u28 28) u58 58),(R (R Z1295 u28 28) u58 58)⟩,Z2034,Z2707⟩,⟨⟨(R u7 Z701 7),Z3752,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R u96 Z1509 96),Z4148,(R u96 Z1509 96),(R u96 Z1509 96)⟩,Z2256,Z2835⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u96 Z3303 96),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z950 u115 115),Z3918,(R Z950 u115 115),(R Z950 u115 115)⟩,Z1733,(R u63 Z2385 63)⟩,⟨⟨(R u1 Z377 1),Z3472,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u7 Z1126 7),Z3994,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u6 Z1914 6),Z2547⟩,⟨⟨(R u92 Z565 92),Z3642,(R u92 Z565 92),(R u92 Z565 92)⟩,⟨(R u92 Z1356 92),Z4073,(R u92 Z1356 92),(R u92 Z1356 92)⟩,(R u57 Z2076 57),Z2761⟩,⟨⟨Z746,Z3786,Z746,Z746⟩,Z1546,Z2274,Z2890⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3326,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1009,Z3936,Z1009,Z1009⟩,Z1768,Z2412⟩,⟨⟨Z434,Z3514,Z434,Z434⟩,⟨Z1170,Z4012,Z1170,Z1170⟩,(R u70 Z1951 70),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R Z627 u69 69),Z3680,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u92 Z1416 92),Z4105,(R u92 Z1416 92),(R u92 Z1416 92)⟩,Z2154,Z2784⟩,⟨⟨(R u1 Z806 1),Z3827,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u96 (R u92 Z1618 92) 96),(R u125 Z2305 125),Z2911⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3378,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z1051 u69 69),Z3956,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R (R Z1825 u44 44) u52 52),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z473,Z3568,Z473,Z473⟩,⟨(R u57 Z1226 57),Z4033,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u71 Z1997 71),Z2688⟩,⟨⟨(R u70 Z664 70),Z3715,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1451 u61 61),Z4125,(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R (R Z2193 u44 44) u59 59),Z2804⟩,⟨⟨Z866,Z3863,Z866,Z866⟩,(R u1 Z1650 1),Z2341,(R u125 (R u121 Z3136 121) 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2459785 ok2459785)
