import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1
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
private def s2471401 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3260715) (lf 155655) (lf 155655)) (node (lf 88858040197222780681601030) (lf 123159530176596) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 105015911309487) (lf 6510321745)) (node (node (lf 1433745) (lf 3359079) (lf 1433745) (lf 1433745)) (lf 7315267629) (lf 15638077639) (lf 66528037642281)) (node (node (lf 12282159251) (lf 15033475168) (lf 12282159251) (lf 12282159251)) (lf 11363464596172608782372) (lf 16040714443) (lf 13577312605488510795824)) (node (node (lf 4228112411) (lf 917521) (lf 4228112411) (lf 4228112411)) (lf 33539064487963) (lf 53332555817045) (lf 141304224751841))) (node (node (node (lf 873787397950718084) (lf 3359035) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8486322024707362447494) (lf 15033303136) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 12685025441) (lf 1859683)) (node (node (lf 1450129) (lf 3424627) (lf 1450129) (lf 1450129)) (lf 4228259887) (lf 113813212455107) (lf 131407411962027)) (node (node (lf 6789122479188201341064) (lf 10200743943) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 11437260579666835947558) (lf 6107603027) (lf 17181909176)) (node (node (lf 10625473221738958618640) (lf 15704719384) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 855787295844155546) (lf 123709890977949) (lf 3482023))) (node (node (node (lf 1368199) (lf 3342663) (lf 1368199) (lf 1368199)) (node (lf 101716168335497) (lf 138555109113976) (lf 101716168335497) (lf 101716168335497)) (lf 13356277955) (lf 15906709701)) (node (node (lf 1220629) (lf 3506557) (lf 1220629) (lf 1220629)) (lf 16040583343) (lf 7315497035) (lf 139104127639757)) (node (node (lf 120409073885339) (lf 15435874311) (lf 120409073885339) (lf 120409073885339)) (lf 66524279136309) (lf 14966907031) (lf 1711436585126035516)) (node (node (lf 87650737709102135901454371) (lf 139649252048936) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 103916399665325) (lf 9298167940976811278492) (lf 3293455))) (node (node (node (lf 1286277) (lf 3342681) (lf 1286277) (lf 1286277)) (lf 129204227498147) (lf 1745093) (lf 13208364209916567371814)) (node (node (lf 117110136316053) (lf 1187973) (lf 117110136316053) (lf 117110136316053)) (lf 3959873587) (lf 1695823) (lf 131407411994799)) (node (node (lf 6241624093) (lf 12080021521) (lf 6241624093) (lf 6241624093)) (lf 101717107875993) (lf 52233044189211) (lf 14093884496544365527102)) (node (node (lf 99517413499043) (lf 126456051843126) (lf 99517413499043) (lf 99517413499043)) (lf 69823216705591) (lf 17114603743) (lf 3391779)))) (node (node (node (node (lf 548883) (lf 3309873) (lf 548883) (lf 548883)) (node (lf 100616656707747) (lf 136353669906516) (lf 100616656707747) (lf 100616656707747)) (lf 140200551866527) (lf 141302345490653)) (node (node (lf 1695879) (lf 3539303) (lf 1695879) (lf 1695879)) (lf 11611234469) (lf 15637979273) (lf 16712016103)) (node (node (lf 1677910037) (lf 1917061) (lf 1677910037) (lf 1677910037)) (lf 11363464596172608667668) (lf 8781650092566125297862) (lf 1007667)) (node (node (lf 6375858207) (lf 16912449553) (lf 6375858207) (lf 6375858207)) (lf 94905178124557991190806554) (lf 68725718605909) (lf 1157564759124410592))) (node (node (node (lf 303109) (lf 3277117) (lf 303109) (lf 303109)) (node (lf 57727112241189) (lf 15705358438) (lf 57727112241189) (lf 57727112241189)) (lf 17248428193) (lf 1892579)) (node (node (lf 1812111379) (lf 3424633) (lf 1812111379) (lf 1812111379)) (lf 4228243495) (lf 129206375243971) (lf 1071986469458690218)) (node (node (lf 828750302635278472) (lf 12080021511) (lf 828750302635278472) (lf 828750302635278472)) (lf 101717107957911) (lf 6107586579) (lf 8389615707)) (node (node (lf 15100813471) (lf 139648178307096) (lf 15100813471) (lf 15100813471)) (lf 33539064504365) (lf 139103053766861) (lf 3227913))) (node (node (node (lf 11342651529) (lf 3457359) (lf 11342651529) (lf 11342651529)) (lf 6789194545579406164104) (lf 15235342531) (lf 129757943185604)) (node (node (lf 46732801155093) (lf 3408255) (lf 46732801155093) (lf 46732801155093)) (lf 62125695672361) (lf 7315628109) (lf 1135037413930401964)) (node (node (lf 120409073868947) (lf 917511) (lf 120409073868947) (lf 120409073868947)) (lf 31339638497305) (lf 1622166) (lf 140754468831452)) (node (node (lf 15235063971) (lf 119858847760436) (lf 15235063971) (lf 15235063971)) (lf 139100906021021) (lf 53332690034767) (lf 3211543))) (node (node (node (lf 1679533) (lf 3277149) (lf 1679533) (lf 1679533)) (lf 129205167055019) (lf 13893165251) (lf 128108608643271)) (node (node (lf 7822230220957683957892) (lf 11275378728) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12148170899) (lf 5302214727) (lf 140203773452463)) (node (node (lf 14832345243) (lf 12482723857) (lf 14832345243) (lf 14832345243)) (lf 12416622745) (lf 104576584816600607743361050) (lf 140203773386943)) (node (node (lf 11611218085) (lf 138550679928886) (lf 11611218085) (lf 11611218085)) (lf 69823216672799) (lf 14967070927) (lf 3309861)))) (node (node (node (node (lf 1335429) (lf 3473717) (lf 1335429) (lf 1335429)) (node (lf 127005875314855) (lf 126458467762266) (lf 127005875314855) (lf 127005875314855)) (lf 12819341497) (lf 141302345490593)) (node (node (lf 927837191354318982) (lf 3342703) (lf 927837191354318982) (lf 927837191354318982)) (lf 12685025453) (lf 1044949476048404616) (lf 16712016041)) (node (node (lf 3825410069) (lf 16644087928) (lf 3825410069) (lf 3825410069)) (lf 103915996881045) (lf 62128917192781) (lf 1666398938913718322)) (node (node (lf 14966595743) (lf 92369177608216) (lf 14966595743) (lf 14966595743)) (lf 103916399648923) (lf 68725987057741) (lf 3219847))) (node (node (node (lf 1351813) (lf 3309887) (lf 1351813) (lf 1351813)) (node (lf 89464347826477860678582308) (lf 139653412798566) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 1153025970829394080) (lf 15772475619)) (node (node (lf 5570256915) (lf 3539321) (lf 5570256915) (lf 5570256915)) (lf 11879702695) (lf 129207314800843) (lf 1941613)) (node (node (lf 50031738740763) (lf 12482723847) (lf 50031738740763) (lf 50031738740763)) (lf 855785096552530086) (lf 6241820693) (lf 8255135803)) (node (node (lf 8264866511433774596240) (lf 116559507521576) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 68723570860061) (lf 123709890928797) (lf 3244301))) (node (node (node (lf 630801) (lf 3227987) (lf 630801) (lf 630801)) (lf 8560118009301034123400) (lf 13758931139) (lf 129757540286628)) (node (node (lf 86321931657363) (lf 3539327) (lf 86321931657363) (lf 86321931657363)) (lf 11879702701) (lf 15906480331) (lf 62129856897071)) (node (node (lf 981886983952621714) (lf 16912449543) (lf 981886983952621714) (lf 981886983952621714)) (lf 11511308765289750265880) (lf 6510256153) (lf 1153060608667254972)) (node (node (lf 12013887651) (lf 12080513076) (lf 12013887651) (lf 12013887651)) (lf 16980091053) (lf 69825364451407) (lf 3490073))) (node (node (node (lf 647185) (lf 3342687) (lf 647185) (lf 647185)) (lf 1053944579064430763) (lf 15503843527) (lf 8781695141208057757862)) (node (node (lf 10256524826167014998022) (lf 12214902838) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 12550824099) (lf 7449862223) (lf 1144045712696787118)) (node (node (lf 12684861589) (lf 14630469649) (lf 12684861589) (lf 12684861589)) (lf 136901614280857) (lf 121510733373595) (lf 1153061708313116862)) (node (node (lf 1368103) (lf 123157785346106) (lf 1368103) (lf 1368103)) (lf 12819325103) (lf 140202699612319) (lf 3375401)))) (node (node (node (node (lf 1597575) (lf 3408183) (lf 1597575) (lf 1597575)) (node (lf 127005875364007) (lf 138553095848026) (lf 127005875364007) (lf 127005875364007)) (lf 17248542905) (lf 1153045214564941984)) (node (node (lf 401425) (lf 3457393) (lf 401425) (lf 401425)) (lf 15906349229) (lf 1663051) (lf 131407546245291)) (node (node (lf 101715094462613) (lf 17046741118) (lf 101715094462613) (lf 101715094462613)) (lf 846776247694688404) (lf 123709085573325) (lf 206716307046456)) (node (node (lf 12819095703) (lf 116558433779736) (lf 12819095703) (lf 12819095703)) (lf 105015911211163) (lf 105180088500219139439820828) (lf 3326211))) (node (node (node (lf 319495) (lf 3342661) (lf 319495) (lf 319495)) (node (lf 97318121824421) (lf 17047568510) (lf 97318121824421) (lf 97318121824421)) (lf 5033730115) (lf 15772442787)) (node (node (lf 10403111059) (lf 3391869) (lf 10403111059) (lf 10403111059)) (lf 12819226795) (lf 1053962173398221003) (lf 1639378441399271468)) (node (node (lf 102815008792731) (lf 14630469639) (lf 102815008792731) (lf 102815008792731)) (lf 855784546461073558) (lf 14765695124) (lf 1711436586065690716)) (node (node (lf 6644080675) (lf 15704850472) (lf 6644080675) (lf 6644080675)) (lf 12685107381) (lf 139103053717661) (lf 3162383))) (node (node (node (lf 9887797121271134814212) (lf 3424597) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 1342104577880981547) (lf 13758931139) (lf 61029942616103)) (node (node (lf 117108525670547) (lf 1106053) (lf 117108525670547) (lf 117108525670547)) (lf 1466419) (lf 14832738501) (lf 69826438291503)) (node (node (lf 6241361947) (lf 10200743953) (lf 6241361947) (lf 6241361947)) (lf 136901614297269) (lf 189122443116568) (lf 1720444884832075870)) (node (node (lf 29140078370853) (lf 102266795671606) (lf 29140078370853) (lf 29140078370853)) (lf 9298010295745849426076) (lf 123710025195727) (lf 3277083))) (node (node (node (lf 647199) (lf 3514795) (lf 647199) (lf 647199)) (lf 4094009387) (lf 15503777987) (lf 1908841)) (node (node (lf 100615985504407) (lf 14228168788) (lf 100615985504407) (lf 100615985504407)) (lf 33538661834773) (lf 14966989007) (lf 62129722695761)) (node (node (lf 1302559) (lf 15435874321) (lf 1302559) (lf 1302559)) (lf 136901614182553) (lf 999920078253801626) (lf 17249067261)) (node (node (lf 56628540153895) (lf 136351925076026) (lf 56628540153895) (lf 56628540153895)) (lf 12819292319) (lf 1843297) (lf 3522857))))) (node (node (node (node (node (lf 286727) (lf 3309867) (lf 286727) (lf 286727)) (node (lf 88859811084653856798556166) (lf 126458065109076) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 105015911309471) (lf 6510321697)) (node (node (lf 1695889) (lf 3408231) (lf 1695889) (lf 1695889)) (lf 7315234853) (lf 14027382921) (lf 16712016103)) (node (node (lf 12282224791) (lf 15435874309) (lf 12282224791) (lf 12282224791)) (lf 11363464596172608782356) (lf 14966972615) (lf 13577312605488242360368)) (node (node (lf 6375596059) (lf 1187952) (lf 6375596059) (lf 6375596059)) (lf 94905178124558541550665770) (lf 53332555817037) (lf 17249050873))) (node (node (node (lf 1089541) (lf 3391803) (lf 1089541) (lf 1089541)) (node (lf 8486322024707295297670) (lf 136354475212896) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 17248526513) (lf 6913024067)) (node (node (lf 1712273) (lf 3252619) (lf 1712273) (lf 1712273)) (lf 7449485359) (lf 120410416455883) (lf 131407411765419)) (node (node (lf 720660063086346376) (lf 10201653272) (lf 720660063086346376) (lf 720660063086346376)) (lf 11437260579666835947542) (lf 5704933443) (lf 16712007864)) (node (node (lf 10625756950164884652048) (lf 10201464856) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 846779546229620890) (lf 121510733455565) (lf 3547567))) (node (node (node (lf 1630343) (lf 3162443) (lf 1630343) (lf 1630343)) (node (lf 128104984289445) (lf 139654620758136) (lf 128104984289445) (lf 128104984289445)) (lf 13624713411) (lf 15906709669)) (node (node (lf 29138736029715) (lf 3539325) (lf 29138736029715) (lf 29138736029715)) (lf 8781505959783715651750) (lf 6241787981) (lf 139104127639725)) (node (node (lf 102815008776339) (lf 15436144742) (lf 102815008776339) (lf 102815008776339)) (lf 31339772715033) (lf 1818822) (lf 141304224653533)) (node (node (lf 11208532131) (lf 100067638165556) (lf 11208532131) (lf 11208532131)) (lf 103916399665309) (lf 9298154428528259072156) (lf 3326223))) (node (node (node (lf 1679493) (lf 3359067) (lf 1679493) (lf 1679493)) (lf 129205167038635) (lf 14295867589) (lf 13208337187768711561254)) (node (node (lf 117110136348821) (lf 10200743941) (lf 117110136348821) (lf 117110136348821)) (lf 12282405043) (lf 5436465227) (lf 140203773485263)) (node (node (lf 10805813403) (lf 12080783412) (lf 10805813403) (lf 10805813403)) (lf 136901614297257) (lf 51133398278171) (lf 141304358887647)) (node (node (lf 11611185315) (lf 15704965174) (lf 11611185315) (lf 11611185315)) (lf 69823216705583) (lf 15101321375) (lf 3178789)))) (node (node (node (node (lf 548899) (lf 3375413) (lf 548899) (lf 548899)) (node (lf 127004935774371) (lf 138552693194836) (lf 127004935774371) (lf 127004935774371)) (lf 140200551833775) (lf 123710025212065)) (node (node (lf 1433759) (lf 3309933) (lf 1433759) (lf 1433759)) (lf 12684992683) (lf 15638077577) (lf 136904835915945)) (node (node (lf 3825410071) (lf 917509) (lf 3825410071) (lf 3825410071)) (lf 103915996995749) (lf 1712209) (lf 811091)) (node (node (lf 10805829787) (lf 16912621692) (lf 10805829787) (lf 10805829787)) (lf 105016045559979) (lf 68725718605901) (lf 3162371))) (node (node (node (lf 565253) (lf 3162431) (lf 565253) (lf 565253)) (node (lf 31339370061863) (lf 15435956326) (lf 31339370061863) (lf 31339370061863)) (lf 855787295642878112) (lf 1925347)) (node (node (lf 5570207763) (lf 3449251) (lf 5570207763) (lf 5570207763)) (lf 7449468967) (lf 129207314784459) (lf 1071986469458493610)) (node (node (lf 828750302635262088) (lf 12080701492) (lf 828750302635262088) (lf 828750302635262088)) (lf 105015642841239) (lf 12470404363979179180050) (lf 8389615675)) (node (node (lf 10805813401) (lf 98967321215016) (lf 10805813401) (lf 10805813401)) (lf 33539064504349) (lf 139103053766813) (lf 3293449))) (node (node (node (lf 6198790635083801870468) (lf 3178833) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 8560118009301034123428) (lf 1017924579749298371) (lf 129757943185572)) (node (node (lf 46732801187861) (lf 3441023) (lf 46732801187861) (lf 46732801187861)) (lf 11215841098488869093392) (lf 14027432139) (lf 1957999)) (node (node (lf 837756402579759250) (lf 1106032) (lf 837756402579759250) (lf 837756402579759250)) (lf 66524279119913) (lf 14899789974) (lf 140754468831420)) (node (node (lf 11476983971) (lf 123157382692916) (lf 11476983971) (lf 11476983971)) (lf 12685058221) (lf 69825498701915) (lf 3227927))) (node (node (node (lf 918828892453732484) (lf 3162463) (lf 918828892453732484) (lf 918828892453732484)) (lf 129205167022243) (lf 1630403) (lf 131407143297191)) (node (node (lf 1237015) (lf 12080021509) (lf 1237015) (lf 1237015)) (lf 12550856883) (lf 6375989323) (lf 1144045712696983758)) (node (node (lf 10805813397) (lf 12483436602) (lf 10805813397) (lf 10805813397)) (lf 16711622837) (lf 104576584825607806998102042) (lf 140754603065566)) (node (node (lf 12148088997) (lf 139650191573046) (lf 12148088997) (lf 12148088997)) (lf 11732412989545260630046) (lf 17114587355) (lf 3211559)))) (node (node (node (node (lf 1597573) (lf 3506485) (lf 1597573) (lf 1597573)) (node (lf 100617059360931) (lf 15705260122) (lf 100617059360931) (lf 100617059360931)) (lf 12819341473) (lf 141302345474257)) (node (node (lf 1187857) (lf 3375473) (lf 1187857) (lf 1187857)) (lf 15906250925) (lf 127556637982856) (lf 1908905)) (node (node (lf 84626873552489231146975240) (lf 16912449541) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 846777897163571364) (lf 12396644407632502292496) (lf 1859763)) (node (node (lf 10671579287) (lf 98966247473176) (lf 10671579287) (lf 10671579287)) (lf 103916399583387) (lf 68725987057693) (lf 3227907))) (node (node (node (lf 1613957) (lf 3350935) (lf 1613957) (lf 1613957)) (node (lf 89464347826474012186542088) (lf 1917040) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 1153025970560958624) (lf 15504007363)) (node (node (lf 10134659219) (lf 3187075) (lf 10134659219) (lf 10134659219)) (lf 12819243183) (lf 129207314768067) (lf 68727060930637)) (node (node (lf 50031738707987) (lf 12483354682) (lf 50031738707987) (lf 50031738707987)) (lf 855785096552530070) (lf 12544200348022960848916) (lf 2072701)) (node (node (lf 1335331) (lf 119858042454056) (lf 1335331) (lf 1335331)) (lf 68723570810925) (lf 139103322218701) (lf 3260685))) (node (node (node (lf 368669) (lf 3277139) (lf 368669) (lf 368669)) (lf 8560118009301034107016) (lf 14295802051) (lf 129757942939812)) (node (node (lf 99516071190675) (lf 57349) (lf 99516071190675) (lf 99516071190675)) (lf 11879702697) (lf 14027432133) (lf 69826572574799)) (node (node (lf 1286173) (lf 16912539772) (lf 1286173) (lf 1286173)) (lf 12416639157) (lf 8120868889) (lf 2089087)) (node (node (lf 8338730055520019054755) (lf 136351522422836) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 16980091037) (lf 69825364451359) (lf 3162395))) (node (node (node (lf 253959) (lf 3375457) (lf 253959) (lf 253959)) (lf 1053944579064422562) (lf 1892551) (lf 1044962122311188646)) (node (node (lf 87421443301523) (lf 12482723845) (lf 87421443301523) (lf 87421443301523)) (lf 12550824083) (lf 100949364644900102929465414) (lf 1144045712428351662)) (node (node (lf 14832345237) (lf 14630920282) (lf 14832345237) (lf 14832345237)) (lf 12416524441) (lf 122610245001371) (lf 140203706269886)) (node (node (lf 56627600613411) (lf 126456320278586) (lf 56627600613411) (lf 56627600613411)) (lf 12819325087) (lf 17114587343) (lf 3408169)))) (node (node (node (node (lf 1335443) (lf 3424567) (lf 1335443) (lf 1335443)) (node (lf 6715398561535624495238) (lf 139652607492186) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 17248542897) (lf 9445746397716005126304)) (node (node (lf 663569) (lf 3482023) (lf 663569) (lf 663569)) (lf 8707709976289488486564) (lf 50032947060803) (lf 130307900334251)) (node (node (lf 88520954929289) (lf 139271) (lf 88520954929289) (lf 88520954929289)) (lf 846777897163456660) (lf 15101206735) (lf 141303956185273)) (node (node (lf 14966579351) (lf 119856968712216) (lf 14966579351) (lf 14966579351)) (lf 102816351084699) (lf 123709890978005) (lf 3350935))) (node (node (node (lf 581639) (lf 3162439) (lf 581639) (lf 581639)) (node (lf 101716168335525) (lf 16643981424) (lf 101716168335525) (lf 101716168335525)) (lf 5570617411) (lf 15906709731)) (node (node (lf 12013723795) (lf 3416479) (lf 12013723795) (lf 12013723795)) (lf 16040452267) (lf 1679437) (lf 16980484331)) (node (node (lf 120407194837147) (lf 14630838362) (lf 120407194837147) (lf 120407194837147)) (lf 1515577) (lf 14295793812) (lf 1711436586065690684)) (node (node (lf 2886000675) (lf 11275206696) (lf 2886000675) (lf 2886000675)) (lf 12685107373) (lf 9298167940976811344076) (lf 3211535))) (node (node (node (lf 1286289) (lf 3178841) (lf 1286289) (lf 1286289)) (lf 102816082665643) (lf 14295802051) (lf 61029808365607)) (node (node (lf 117110136283283) (lf 139269) (lf 117110136283283) (lf 117110136283283)) (lf 3691421747) (lf 15906480325) (lf 13503521126143398363182)) (node (node (lf 2214830101) (lf 10201735192) (lf 2214830101) (lf 2214830101)) (lf 12416639145) (lf 189124053729304) (lf 1720444884832075838)) (node (node (lf 10773096719422698307588) (lf 116560447045686) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 1564735) (lf 140202833862875) (lf 3178785))) (node (node (node (lf 647215) (lf 3195235) (lf 647215) (lf 647215)) (lf 7315234859) (lf 15503843527) (lf 66528037642343)) (node (node (lf 10671562903) (lf 14630469637) (lf 10671562903) (lf 10671562903)) (lf 33538930286629) (lf 16040730831) (lf 62129722499121)) (node (node (lf 2214846487) (lf 15436226662) (lf 2214846487) (lf 2214846487)) (lf 9150418326558640242840) (lf 120960977551514) (lf 141304358969569)) (node (node (lf 56628003266595) (lf 138550948364346) (lf 56628003266595) (lf 56628003266595)) (lf 17114325175) (lf 6510338141) (lf 3162411))))) (node (node (node (node (node (lf 548871) (lf 3178801) (lf 548871) (lf 548871)) (node (lf 88859811120685952352403462) (lf 15705210964) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 140200551866551) (lf 12986944728738600452128)) (node (node (lf 1302663) (lf 3424615) (lf 1302663) (lf 1302663)) (lf 7315365933) (lf 15637995657) (lf 1908967)) (node (node (lf 6715326495144419672198) (lf 15436128358) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 11363446580124630417428) (lf 16040714439) (lf 13577312604388730732592)) (node (node (lf 4228112407) (lf 16643981329) (lf 4228112407) (lf 4228112407)) (lf 94905178124558541550665754) (lf 68725987057755) (lf 17249050849))) (node (node (node (lf 73733) (lf 3440955) (lf 73733) (lf 73733)) (node (lf 1384489) (lf 138553498501216) (lf 1384489) (lf 1384489)) (lf 17248526497) (lf 6913024035)) (node (node (lf 1204243) (lf 3375481) (lf 1204243) (lf 1204243)) (lf 4228243499) (lf 129206509478091) (lf 129207851638955)) (node (node (lf 828750302635278484) (lf 11274616839) (lf 828750302635278484) (lf 828750302635278484)) (lf 11437233557518980268054) (lf 5704933395) (lf 140754200363192)) (node (node (lf 10805829785) (lf 136349643374616) (lf 10805829785) (lf 10805829785)) (lf 855786745484361882) (lf 139103053766869) (lf 3383707))) (node (node (node (lf 9739988966106397196292) (lf 3195211) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 101716168319113) (lf 139654889193596) (lf 101716168319113) (lf 101716168319113)) (lf 15235326147) (lf 15637979301)) (node (node (lf 46732801122323) (lf 3359103) (lf 46732801122323) (lf 46732801122323)) (lf 1450033) (lf 7315529805) (lf 16980484301)) (node (node (lf 120407194820755) (lf 1916935) (lf 120407194820755) (lf 120407194820755)) (lf 66524279136297) (lf 14899789974) (lf 141304224522429)) (node (node (lf 11476967587) (lf 102266661453876) (lf 11476967587) (lf 11476967587)) (lf 139100906021045) (lf 9298167940976408625308) (lf 3227925))) (node (node (node (lf 1417373) (lf 3391835) (lf 1417373) (lf 1417373)) (lf 102816082649251) (lf 1630279) (lf 13208364209916567142438)) (node (node (lf 6641530511650192507012) (lf 10201636888) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12550840499) (lf 6376005711) (lf 140203773485231)) (node (node (lf 10537361557) (lf 12214255633) (lf 10537361557) (lf 10537361557)) (lf 136901614297241) (lf 104576584825608357357961290) (lf 141304358887615)) (node (node (lf 12148056227) (lf 12214730806) (lf 12148056227) (lf 12148056227)) (lf 69823216705567) (lf 140202833862863) (lf 3195173)))) (node (node (node (node (lf 9518817198302440767492) (lf 3391797) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 100617059377319) (lf 139652204838996) (lf 100617059377319) (lf 100617059377319)) (lf 140200551833759) (lf 141302345490641)) (node (node (lf 1695903) (lf 3285391) (lf 1695903) (lf 1695903)) (lf 15906218155) (lf 127557309087940) (lf 15638257833)) (node (node (lf 2214797333) (lf 1089648) (lf 2214797333) (lf 2214797333)) (lf 103915996995733) (lf 53331750412365) (lf 811059)) (node (node (lf 10805829783) (lf 17046683665) (lf 10805829783) (lf 10805829783)) (lf 105016045559963) (lf 68725718605853) (lf 3187075))) (node (node (node (lf 1122437) (lf 3211583) (lf 1122437) (lf 1122437)) (node (lf 57727649128485) (lf 136354877866086) (lf 57727649128485) (lf 57727649128485)) (lf 1153025970829459632) (lf 1859779)) (node (node (lf 1812127763) (lf 3473785) (lf 1812127763) (lf 1812127763)) (lf 7449600047) (lf 120410416439491) (lf 1062978719843958954)) (node (node (lf 1269787) (lf 12214255623) (lf 1269787) (lf 1269787)) (lf 100617327796375) (lf 1744981) (lf 8523833435)) (node (node (lf 15100813469) (lf 100066832859176) (lf 15100813469) (lf 15100813469)) (lf 68723570860085) (lf 123709890928845) (lf 3178765))) (node (node (node (lf 237585) (lf 3211601) (lf 237585) (lf 237585)) (lf 8560081976655523119240) (lf 1613893) (lf 1062977070576468132)) (node (node (lf 83417800140907063963435012) (lf 3473791) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 11216124826914795126800) (lf 13758980293) (lf 69826572574823)) (node (node (lf 981871590655615122) (lf 16643981319) (lf 981871590655615122) (lf 981871590655615122)) (lf 66524279119897) (lf 14899789974) (lf 140754468700348)) (node (node (lf 12013854883) (lf 126455917625396) (lf 12013854883) (lf 12013854883)) (lf 12685058205) (lf 69825498701903) (lf 3277079))) (node (node (node (lf 253969) (lf 3211615) (lf 253969) (lf 253969)) (lf 837765199746654370) (lf 15503777987) (lf 1071984270166999238)) (node (node (lf 30238247673875) (lf 12080685108) (lf 30238247673875) (lf 30238247673875)) (lf 12282388643) (lf 7449731147) (lf 1144045712696983726)) (node (node (lf 12684894365) (lf 14227767313) (lf 12684894365) (lf 12684894365)) (lf 101716973658265) (lf 122610379350219) (lf 140754603065534)) (node (node (lf 12148121765) (lf 116560715481146) (lf 12148121765) (lf 12148121765)) (lf 11732696719070832476190) (lf 14967070879) (lf 3227943)))) (node (node (node (node (lf 1204359) (lf 3522869) (lf 1204359) (lf 1204359)) (node (lf 127005338427555) (lf 14630649946) (lf 127005338427555) (lf 127005338427555)) (lf 17248542909) (lf 1153045214564942032)) (node (node (lf 139273) (lf 3408241) (lf 139273) (lf 139273)) (lf 12684992677) (lf 127557309087880) (lf 16712016041)) (node (node (lf 88520954929301) (lf 16912523388) (lf 88520954929301) (lf 88520954929301)) (lf 846777897163571348) (lf 12396716465226540220432) (lf 1851570)) (node (node (lf 12819095707) (lf 100065759117336) (lf 12819095707) (lf 12819095707)) (lf 105015911276715) (lf 68725718556749) (lf 3285391))) (node (node (node (lf 73735) (lf 3547567) (lf 73735) (lf 73735)) (node (lf 89464347826477860678582280) (lf 16644915320) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 1153024871049330848) (lf 15504007331)) (node (node (lf 10403094675) (lf 3219847) (lf 10403094675) (lf 10403094675)) (lf 16040468655) (lf 981897982156300482) (lf 68727060930605)) (node (node (lf 10404224882845128286226) (lf 14227767303) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 828762948696850582) (lf 121510330671253) (lf 68727732019261)) (node (node (lf 2617548835) (lf 123156577386536) (lf 2617548835) (lf 2617548835)) (lf 68723570810909) (lf 139103322218653) (lf 3293453))) (node (node (node (lf 630813) (lf 3375445) (lf 630813) (lf 630813)) (lf 1400875) (lf 1614019) (lf 1892455)) (node (node (lf 117108257235091) (lf 1105925) (lf 117108257235091) (lf 117108257235091)) (lf 11879686313) (lf 14832771277) (lf 69826572574767)) (node (node (lf 1946378261) (lf 17046683655) (lf 1946378261) (lf 1946378261)) (lf 101717107974313) (lf 8120967193) (lf 69827243532351)) (node (node (lf 1351717) (lf 138550545711156) (lf 1351717) (lf 1351717)) (lf 139100905971885) (lf 12913153249393756454942) (lf 3195163))) (node (node (node (lf 647175) (lf 3408225) (lf 647175) (lf 647175)) (lf 1417261) (lf 13893165251) (lf 1071984270166769830)) (node (node (lf 100615582834835) (lf 12483338298) (lf 100615582834835) (lf 100615582834835)) (lf 6863008549520194945170) (lf 14027448523) (lf 62129856946281)) (node (node (lf 14832607389) (lf 15033171985) (lf 14832607389) (lf 14832607389)) (lf 16711622825) (lf 122060556427466) (lf 141304359002361)) (node (node (lf 30239724216359) (lf 15704997946) (lf 30239724216359) (lf 30239724216359)) (lf 17114325179) (lf 17114587295) (lf 3424553)))) (node (node (node (node (lf 1597587) (lf 3522871) (lf 1597587) (lf 1597587)) (node (lf 8486285992611741450374) (lf 126458870415456) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 17248542881) (lf 1153045214564843680)) (node (node (lf 1187977) (lf 3359091) (lf 1187977) (lf 1187977)) (lf 1433647) (lf 50033081278531) (lf 130307900137643)) (node (node (lf 88520954912905) (lf 1187847) (lf 88520954912905) (lf 88520954912905)) (lf 1499191) (lf 15101206733) (lf 17181909224)) (node (node (lf 14966841503) (lf 123155503644696) (lf 14966841503) (lf 14966841503)) (lf 855787295844221098) (lf 123709890977997) (lf 3416479))) (node (node (node (lf 1122439) (lf 3211591) (lf 1122439) (lf 1122439)) (node (lf 101716705222823) (lf 16912449648) (lf 101716705222823) (lf 101716705222823)) (lf 6644359235) (lf 15638225093)) (node (node (lf 12013756563) (lf 3441021) (lf 12013756563) (lf 12013756563)) (lf 12819226791) (lf 5436448843) (lf 15906726093)) (node (node (lf 102814874558611) (lf 15033171975) (lf 102814874558611) (lf 102814874558611)) (lf 31339772813353) (lf 120960574849172) (lf 1711436586065559612)) (node (node (lf 6644097059) (lf 136350717116456) (lf 6644097059) (lf 6644097059)) (lf 12685107357) (lf 8265136760400524181660) (lf 3244303))) (node (node (node (lf 1417361) (lf 3227993) (lf 1417361) (lf 1417361)) (lf 129204361732267) (lf 14295867589) (lf 56631493189671)) (node (node (lf 99516339658901) (lf 1187845) (lf 99516339658901) (lf 99516339658901)) (lf 3959857203) (lf 15906611405) (lf 140203773485287)) (node (node (lf 4093878293) (lf 11274616849) (lf 4093878293) (lf 4093878293)) (lf 12416639129) (lf 189124053827608) (lf 1720444884831944766)) (node (node (lf 99517145063587) (lf 119858981978166) (lf 99517145063587) (lf 99517145063587)) (lf 34638576148527) (lf 123710025195679) (lf 3211553))) (node (node (node (lf 9961593105864873607174) (lf 3309923) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3288703013) (lf 15637995717) (lf 62129454243881)) (node (node (lf 12282175639) (lf 14630821978) (lf 12282175639) (lf 12282175639)) (lf 33538930286613) (lf 13893198023) (lf 13577312605488510992464)) (node (node (lf 4228128799) (lf 1916945) (lf 4228128799) (lf 4228128799)) (lf 1531963) (lf 122060489179290) (lf 17249067257)) (node (node (lf 56628540137507) (lf 139650460008506) (lf 56628540137507) (lf 56628540137507)) (lf 17114325167) (lf 53332690051153) (lf 3195179))))) (node (node (node (node (node (lf 286739) (lf 3211569) (lf 286739) (lf 286739)) (node (lf 96218610196643) (lf 14227996756) (lf 96218610196643) (lf 96218610196643)) (lf 140200551866543) (lf 123710025212113)) (node (node (lf 1433735) (lf 3457383) (lf 1433735) (lf 1433735)) (lf 11879686315) (lf 15638077637) (lf 15638257833)) (node (node (lf 1253401) (lf 1916933) (lf 1253401) (lf 1253401)) (lf 11363464594523139899412) (lf 16040845519) (lf 1007715)) (node (node (lf 6375596055) (lf 16644186232) (lf 6375596055) (lf 6375596055)) (lf 94905178115550791936065562) (lf 53332555816989) (lf 17249018081))) (node (node (node (lf 172037) (lf 3522875) (lf 172037) (lf 172037)) (node (lf 26940786663461) (lf 139653010145376) (lf 26940786663461) (lf 26940786663461)) (lf 17248493745) (lf 1594330349826490402)) (node (node (lf 1543675923) (lf 3408249) (lf 1543675923) (lf 1543675923)) (lf 7449468971) (lf 120410282221763) (lf 1071986469458690250)) (node (node (lf 828746454143238280) (lf 11275395112) (lf 828746454143238280) (lf 828746454143238280)) (lf 11437260579116744491030) (lf 6107586627) (lf 8523849851)) (node (node (lf 123705863954585) (lf 138548666662936) (lf 123705863954585) (lf 123705863954585)) (lf 1548349) (lf 121510733455517) (lf 3178761))) (node (node (node (lf 9740061023700435124228) (lf 3342667) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 128105521160357) (lf 13624729795) (lf 15906414757)) (node (node (lf 29139004497941) (lf 3383707) (lf 29139004497941) (lf 29139004497941)) (lf 62125695688745) (lf 7315497029) (lf 16980484269)) (node (node (lf 120409073901723) (lf 1917063) (lf 120409073901723) (lf 120409073901723)) (lf 66524279136281) (lf 1818774) (lf 139104127525053)) (node (node (lf 12013838499) (lf 116560312827956) (lf 12013838499) (lf 12013838499)) (lf 139100906021037) (lf 1826911) (lf 3277077))) (node (node (node (lf 1679517) (lf 3490139) (lf 1679517) (lf 1679517)) (lf 129204361715875) (lf 1468216364241534982) (lf 13208364209366475784230)) (node (node (lf 7822122132367603810436) (lf 11274616837) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12148170915) (lf 7449747535) (lf 140203773452495)) (node (node (lf 12684861595) (lf 12215001142) (lf 12684861595) (lf 12684861595)) (lf 12416622761) (lf 104576584825608357357961242) (lf 141304358756543)) (node (node (lf 99517413531813) (lf 136351656640566) (lf 99517413531813) (lf 99517413531813)) (lf 69823216672815) (lf 140202833862815) (lf 3227941)))) (node (node (node (node (lf 1204357) (lf 3424565) (lf 1204357) (lf 1204357)) (node (lf 127005338443943) (lf 123159932829786) (lf 127005338443943) (lf 127005338443943)) (lf 9371806279240076607646) (lf 123710025113761)) (node (node (lf 1695919) (lf 3309935) (lf 1695919) (lf 1695919)) (lf 11879686309) (lf 114362498449544) (lf 2040041)) (node (node (lf 1677893641) (lf 16643981317) (lf 1677893641) (lf 1677893641)) (lf 99517816152213) (lf 62128917192783) (lf 679987)) (node (node (lf 12819112095) (lf 17046839422) (lf 12819112095) (lf 12819112095)) (lf 103916399648939) (lf 68725987057749) (lf 3195139))) (node (node (node (lf 1220741) (lf 3277119) (lf 1220741) (lf 1220741)) (node (lf 89462576903014139050622984) (lf 138553901154406) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 1153025970829459616) (lf 1859747)) (node (node (lf 5570224147) (lf 3506553) (lf 5570224147) (lf 5570224147)) (lf 11879702699) (lf 129206509461699) (lf 1071985919098699946)) (node (node (lf 50031738724379) (lf 12214919222) (lf 50031738724379) (lf 50031738724379)) (lf 105015642742935) (lf 51132995624981) (lf 8523833403)) (node (node (lf 15100813465) (lf 102265856147496) (lf 15100813465) (lf 15100813465)) (lf 68723570860077) (lf 139103322218709) (lf 3195149))) (node (node (node (lf 368657) (lf 3342673) (lf 368657) (lf 368657)) (lf 8560118005452542083208) (lf 1459208065340948484) (lf 127558517031076)) (node (node (lf 83418980732527781374738436) (lf 3506559) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 11216124826914660876304) (lf 14832738507) (lf 62129856897103)) (node (node (lf 981886983952629915) (lf 16644104312) (lf 981886983952629915) (lf 981886983952629915)) (lf 66524279021593) (lf 8120967253) (lf 139104060407996)) (node (node (lf 15235080355) (lf 15704948788) (lf 15235080355) (lf 15235080355)) (lf 16980091061) (lf 69825498701855) (lf 3424537))) (node (node (node (lf 385041) (lf 3318163) (lf 385041) (lf 385041)) (lf 1053937981860438178) (lf 1695943) (lf 1071984270166999206)) (node (node (lf 30238650343447) (lf 12214255621) (lf 30238650343447) (lf 30238650343447)) (lf 12282388627) (lf 6375989319) (lf 1076488969238724782)) (node (node (lf 14832378013) (lf 14228267092) (lf 14832378013) (lf 14832378013)) (lf 136901614280873) (lf 122610379350171) (lf 140754602934462)) (node (node (lf 6641602578041397330052) (lf 119859250413626) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 12819325111) (lf 140202699612367) (lf 3326247)))) (node (node (node (node (lf 1335431) (lf 3359031) (lf 1335431) (lf 1335431)) (node (lf 127005875298467) (lf 136354072559706) (lf 127005875298467) (lf 127005875298467)) (lf 12819308705) (lf 1013431976714698912)) (node (node (lf 270353) (lf 3441009) (lf 270353) (lf 270353)) (lf 15906218149) (lf 127557309071496) (lf 131407546245323)) (node (node (lf 84122774184073) (lf 17046683653) (lf 84122774184073) (lf 84122774184073)) (lf 828761849185206420) (lf 14027448525) (lf 2039929)) (node (node (lf 14966579355) (lf 102264782405656) (lf 14966579355) (lf 14966579355)) (lf 105015911276699) (lf 68725718556701) (lf 3293443))) (node (node (node (lf 188423) (lf 3227973) (lf 188423) (lf 188423)) (node (lf 89464347826477860678565896) (lf 16913350780) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 1597507) (lf 15772442819)) (node (node (lf 12013707411) (lf 3375485) (lf 12013707411) (lf 12013707411)) (lf 11745452199) (lf 1053955576194228418) (lf 1639371844329504812)) (node (node (lf 10404368998033204142098) (lf 14228185172) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 855785096552431766) (lf 14765695172) (lf 68726792364093)) (node (node (lf 2885984291) (lf 126455112319016) (lf 2885984291) (lf 2885984291)) (lf 11658617006051033448476) (lf 139103053717709) (lf 3326221))) (node (node (node (lf 630829) (lf 3391829) (lf 630829) (lf 630829)) (lf 1342097980676988962) (lf 117111747289283) (lf 61029942616163)) (node (node (lf 99516339626131) (lf 1089543) (lf 99516339626131) (lf 99516339626131)) (lf 797232803100295312) (lf 15906513101) (lf 69826438291535)) (node (node (lf 4093878299) (lf 17046757502) (lf 4093878299) (lf 4093878299)) (lf 101717107974297) (lf 189124053827668) (lf 69826438225983)) (node (node (lf 29139809902627) (lf 139650057355316) (lf 29139809902627) (lf 29139809902627)) (lf 139100905971869) (lf 15101321435) (lf 3244315))) (node (node (node (lf 385055) (lf 3490145) (lf 385055) (lf 385055)) (lf 3020251173) (lf 127007486173379) (lf 1071983720075411622)) (node (node (lf 10268893331) (lf 14227767301) (lf 10268893331) (lf 10268893331)) (lf 1482805) (lf 14027448519) (lf 62129856946225)) (node (node (lf 8117414157133615939732) (lf 15033573472) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 16711622809) (lf 122060556427418) (lf 141304359002337)) (node (node (lf 56628003282983) (lf 12483166266) (lf 56628003282983) (lf 56628003282983)) (lf 12819292335) (lf 9371954918371161129118) (lf 3457321)))) (node (node (node (node (lf 1597603) (lf 3178809) (lf 1597603) (lf 1597603)) (node (lf 8486322021408760414342) (lf 15705309280) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 17248526521) (lf 1153045214430625952)) (node (node (lf 1319057) (lf 3391859) (lf 1319057) (lf 1319057)) (lf 3288719399) (lf 1486230763086635074) (lf 131407411962059)) (node (node (lf 101715631349909) (lf 1187975) (lf 101715631349909) (lf 101715631349909)) (lf 34638307581975) (lf 1008921229322190992) (lf 140754200363192)) (node (node (lf 8191210140627843104918) (lf 126454038577176) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 855787295844221082) (lf 139103322218715) (lf 3449251))) (node (node (node (lf 1237127) (lf 3227975) (lf 1237127) (lf 1237127)) (node (lf 97318121824393) (lf 17046683760) (lf 97318121824393) (lf 97318121824393)) (lf 6644392003) (lf 15638225061)) (node (node (lf 801725406134829203) (lf 3473789) (lf 801725406134829203) (lf 801725406134829203)) (lf 16040452263) (lf 6241755211) (lf 15906726061)) (node (node (lf 120407060603027) (lf 15033491552) (lf 120407060603027) (lf 120407060603027)) (lf 31339772813337) (lf 120960574849172) (lf 14020088513050138345532)) (node (node (lf 6644129827) (lf 138549740404776) (lf 6644129827) (lf 6644129827)) (lf 16980091067) (lf 9298167940976811344028) (lf 3260687))) (node (node (node (lf 1679505) (lf 3277145) (lf 1679505) (lf 1679505)) (lf 102815948431523) (lf 1679557) (lf 13208364209916567371846)) (node (node (lf 117108525703317) (lf 1089553) (lf 117108525703317) (lf 117108525703317)) (lf 3557187603) (lf 8707854109071898132676) (lf 131407411994831)) (node (node (lf 6241361941) (lf 11275477032) (lf 6241361941) (lf 6241361941)) (lf 16711622839) (lf 1794139) (lf 1720444884026638398)) (node (node (lf 11342749859) (lf 123157516910646) (lf 11342749859) (lf 11342749859)) (lf 34638576148511) (lf 15101321423) (lf 3277089))) (node (node (node (lf 1302673) (lf 3342691) (lf 1302673) (lf 1302673)) (lf 4094042157) (lf 13356277897) (lf 66527500754985)) (node (node (lf 10671546515) (lf 15033171973) (lf 10671546515) (lf 10671546515)) (lf 31339638464533) (lf 14966972619) (lf 13577312605488510992432)) (node (node (lf 2080595991) (lf 1917073) (lf 2080595991) (lf 2080595991)) (lf 34638710399003) (lf 1810525) (lf 17249067233)) (node (node (lf 56628540203047) (lf 119860995244116) (lf 56628540203047) (lf 56628540203047)) (lf 17114325151) (lf 6510338129) (lf 3244331))))))
set_option maxRecDepth 524288 in
private def p2471401 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x171c2a34b1b85c60d4c1994b198bc2151a57ccaf90fed2c5e2f6854c962b12cc2be4b138f462052588c3d100d52c3e45388bb101a0c1257bc77d0f062bda42bc8bb10ad2c361b7872296170d9c0f5824a96131d6c583c8a5160b231c4624b038e062c0645488ab112d2bfe2f5854c95fb1e5409b4afb8b0a1cf257cc89b11592bde48b872712252bd646a802315e70bbc17680208fdb228c3f64af186be1c7a577c38310431e944104aed91ba23541af833707f20fdc0484aeb8ef21d22574c2dd15cf00a4013830495cb0d7c3904ae388ca1522570c461092d2b7e1b5830511d52b76341871c95b71aec3a54ad988e619ca56bc7bd107f228c41f479180fa1e443dd4ad588c219423c8c7910ffa095a569c77f0bc2187255dcabb101920061e784348f2b1f643ca880104ad2b462398548959f22344004acd85ba0eb41804acb8d661ad402c4ac3899e2b0a563c505158d2b2613586ae958f0b040484ac58c6a008234dc69b143d2b0e268874895830e442bb4abf8812101c0484abd8c5e1c5255dc8bb114d2ae644d8886952f0c04549c1d50ca11a6e54b8a2715261a6c35186a504d209ac4bb893f12022ac404884fd095e13fc2a6802101761c52558c4090bea1dca54bcab1144a1a6c549826904d6098c4bb893f12021cb454b8a0f096612c42558021012201ac0a482f30b562ad255bc0c106092ac634d8a9304d209ac1318977127e24043938729144e283c25984b109560084048806b15620524179840902ea0e7a55ac39f033a15da558c69b152609a41358977127e24043938729144e283c2598ab100422ace0a48576953b0fcc1cf4a9583f20c8234dca9304d2098c4bb893f12022a5434d8a270e4e1cb45128a0f028e05240a08091150a1b0403586a70b52141c2ba469b952a2a4c134826312ee24fc480869b144a1ca45078147029205045588a91150a01ac2ba84dd0d4d1a6e5498a9507362a7434d8a93152a0e6c55986a10e292ace5498977120205a41cc86c104d224fc3538a850ee6050c5564a95956e2a4c54e8a950afa283c3968a270e5228945598ab50e861daa55aca9d152a15f4507872d144e1ca455a8a24956f2a4c54e8a950afa283c3968a270e52289434c8ab58ef21d2a559cab30e9e1a643b94ab3872a1a6e3a7869b0e292a5654e8a9304d2098c54a8a0f0e5a1ca45138a25156a2adc5598ab90ece1d3255cca9304c609a454a8a0f0e52289454e872d144e2adc3bc876c956f1a643b1874a956b1c4c34d874b0ece0e7a559c6a70e861db41ca8714952b25dc49f89010af62ac45138727144a2a542d5806a953b2a4c1348977127e0e4c54e8a27077e28943948a0f0afa2ac62f885ef01212abe3188714955b17cc0484aab8d2a1c7254fc6790e392a76549839304c625dc48087270e5a289450783c915552a562d4857a952725dc4808a93152a1c4c1d18a9d153e289c393872d144a283c1e483c7155715ec551c5a900d52a7e54e8a93152a1c4c1d183a512ee24fc4808409080e2a4404886ab155628943948a0f0bde15f254eca93152a1c4c1d183a512ee24fc4808a97144e10242038091094a12c454e4a95952625dc49f8901152a289c5568a910d5e2a8c1d183a105e20bcc54f8020954724fc4bb8a95144e2ab454886af0d522a4c4808aab154628943948a0f096202442038a9907492ab654a8a27152625dc49f890108120e841d282f105e6008455186ad155628943948a0f0be215f2555c3c90d812a8e4bb8901096612a454eca0f0e5228941e483c700d52a565498977127e2404393872d144a283c54a84b3152e0e8c54cc2f105e6008254bc727144a0f2454b4a958d5a1b042d5857a952725dc49f89011526059c54c814702922a1454d8a91144e1c9c54b8a250d822a5254dc6a90d5e0a64268806a95332a64549c977127e2404549814901720bcc09e8143141e0e743968729144e289420386c101222a5427e84ff0a992a4e4bb893f12022a14551814702822a4c01082f1073a2a6c35486af0d8212c451280910e4e2a72554c3f507392a8e551814d02d2283c3948a25154f1aec3a74aa588d61522551ca0f0e5228943968a27120224fc4bb81390812065c0c986c1073a2a541788021088e1532550c0c10a752a4e4bb893f1202051c0a08a8709661b043578a250e4e2a4a54fc977127e12cc2578a0f01221cb454ec407144d2a6e0ca8977127e240416080910dc614045138a950e4e1cb45128a0f02821b0254cca0f0e520efc5124a9792ee2404393872d144a283c1e384ab00d52a564bb893f12021ab435586370c7200840a48143141e1cb4549ca2715231b943718090951f1eec546c05915171e443d74a898f160032543c63709661ab2542c6370c720082541c00d00b21e2c45987ac950322cc3c54a7f864229f64528a7b918e205a53cc7b91166212a360c6c30d8201aa53bc4b114eb17bc2ba4a7385ca0ee41cf4a718e262952537c3e10eb529b6239854288d311a4256844a94d707f40ff8a69801a01f43c788b50f75299e3c88a658f7601f2531c73914c31e7c45e4a5f888a110c3534a5d892a124c269851e94b70d840944a5981fa152252bc67b0e312956108867294a7036c29d4a5183ca0ba41878021149f116c29d4a4d81c214ea525c9cd0cf62742524ca030cf6281a523c02f016a05940a5807f00d5) (ReplayFast.packedGroup 6 0x30444c38747182b15544ad47478bc2200402d805f0bd617046088987067619e438c88a50f4a205c4b380a30142027c04e8083123e238460a8549091e03ac07b8453004212d44bf86390e2a0b640e883230d5a0f6c3a18747086130564c3833b0cf21c64453879d101a22943d2881712ce028404f809d0a8211cc091897b018203844b182db06060e9c349895f03f21de421883db0641304e31c8ac898231dd45fc4c0f87b61db2606c44d091d200602f805b100217842f585bc98131a841d24801900230244bb4c0b92fe020402e86bb0c561ab438a82eb05da09b2604c96f0a9e261c4b7809f013a15444ad8c090a820ddc0944c09814602743478494980f11cc4bd4ad788ce2b5c03e4c058a9e261a601c0a3013a11cc344849498032bdc4c34bff8aa2256a5fec0c906092fee0fc866090031824400898717f31a3c38e4b2183f21c443308b21113d2fde1908bf391962fc6455881a97db232c5f3c8ab110920064c7896f1002258c5f8896706820b6c5f988a50f4a23142eb89730e5a18245f3896f0b8e15fc050809f17da1d1c5edcbdb08612fd635d86a697e725bc400896317e2259c1a0855312b61c64051809d0cf21254239854112f62e5c33f895e97e32fa404f809d17df03f41ae812897db14842e38bef118e2fb25f5c09f013a0cec1a68bea97df1cb4431889d118a159438887590932188436586a712fd20062eb897312de18245f3857f131e1cb429088010b8e028404f8bed0f4a23143ae83db079e10c25f6cbed17d12006050809f067620025f6c8a510aa028c04f809d0e3219e424a84970a82113409180c10a652fae4ad80fd02512fa62a9895a97cf017c02d85c50bae170a5f2c05d11c2071c0f74be38c5625fa5f0ca8512fd2b1648f88e10c662b125efc2e317bb18a438a4bdb87b61d725ecc3a70e792c8e591832297af0d7c4b34bd586de1c7a5e9c2170ced2f462cf874c979f12dc2be4bcd87b60f8421883bf12d52f2e17382e900411e3e45a878e951f2a3c03e4bc985b60c8a5e3c36f04a52f16063830297871a343364bc18b8e15da5dfc7ad00b1298e53188a894cf299c3d74a8987b60e723c6c78d15112ef60648302911f01f436d87c110de223a5ddc8b310852ee6393873d116e1e944628a6e976f0e9c21a4bb581760412588c3d316212ece26b84d30c912ec61ad833097572eac5d7c5b30d8a1d225d5cb2d17552eb60d685b50c312eae3a4874b0b6a2c425d4cac309692e9e3b5876f07fe2b1a5d0cb9d0d8a1b1c5d04ba5920a2e8e314864e97432a8c0358b9f87a61d325cec7490e960f445514b9b831a06642184aa38b562a8a5ccc3fb0edd2e5e1b981af02512e561e78314972711c43364b9188aa193a5c7c2bf04a12e3610483349717177c5c4c46f0a952e1e0248128970b11f429d4b8388c214fa5c0c29500d52d9e19d872096c32d3c39c4b5586761c8a5a7cb05116d2d3619d8af691c7238c5a5c3770e412cf64878af702160ddc4714b3386e22bde347872295db01f41f5882f8f7e22344174adf8c561c52273c4e509cd2356239849490d722cc43547c385ca0ee4189479b80fa1e6c3e147f9875a0e123f9c7130d510c7e16d83048217041c07588dd00460c7c085890f0aa615545a588f711fe245c599872f0e4e1cb4479891311f6241c2d28149028214e407286c1078b0f143a7410b863e1c2408580eb15ee2b9456f88ef101a2d543ce87f316cd1fc60a483a4863f0c7c48780eb1696245c085890b0a922d3c23986cd12051e8e3d187f8863f042c07587f116ca23ac57288ef05b6235418f8b670fe61e744068ade91ab03ac08587f116ca23ac16d88d516c11fc63be891712162b442a4846f0a8e240c23285c70d9a1d6446288cb0f4a1e7c3f8888515da23bc5a68665167a19f4391837511cd2bb61af8aed0e4607c459e4b7f8dae1d623fac8ab0fe90d8e1b18b7d8d2a1c8a184c30916f7298439e4b7988c219225bbc3fb16352986530880e967f0fbc59f4b75842219ba5b9c6e70ed52dc6239866c96df1d64582887296db0af40484b6b88ca197a5b4c3590e41139e273875896cf1c7459ec029004a19e434a8b3c96cb0dac3904b63917620325a7c5490a8e11cc2e38903169e1d62585c5d70a8d2b7e014802715be1c8246ac8d5122e2d2c5aa890e91ab2d54487855511fe07c446e88d50a92151c28184730b8e178c481809103f2239c169875d118a1e9440588a50052009c38c83050cf22c2c4754b6180520094390871d06d60dd433c88eb11ce0b6c119832114f61fc25a6c54908e6240c0fc88e7169a2d7e1ba87228fa321e43e84b0994ae1b345844b5d88c2193a5adc4730a952d662d68b5788ba14da5aac71d169b2b445a64b5394ae2d463cf88a8969f2c1c52b46598cb21c623e9c8b30fa52d36481869503f2239a586c69516192d2e2aa8b1911fd2d263ae84f10eb52d1e03e81370f761f5645a87d4968b0bac1df839e968712cc2bd4b41878a0e7a59fc2eb06652cf611988e6967707ac349864a967322b455c8660966f118c03547f785c60d6419947a18f421fda59ac5e9096215f2599c7270e5a244c47d859f1663175c2bb4b2f88ae14da596c6c700d51a2e34583750e3d1f263ea88b50f912cae39e8b29914e2c9e45d88b8964b1e1c38e4b2394f6202a590c79d11052c7e2e5875c963b)) (q (ReplayFast.packedGroup 6 0x2f322a2cc1f12b5046619480a3013e016c02f87770b82187408c877f131d04663bb805b00be17042e1897313161ca4194809f0142020447080830afe1d4c564898714da25ec60d8a8112c62b8438c88a7115222ec45588b911961ce439e86b1074e260c37986cd0eb625fc1ed862b0d4e10ac25a801d0886111c29d854502320392540c57f065229b44c3898b0a86151c4c1846b12f6238448f84610f3e14ec34980db01c22a044af802112b60d4c17181e5069e0c4c52b83a716552b865db8beb12cd2b26051809f0f0e187246ac68f0f3d1dde4c18ac90f0a1dda442c0a3013a19e433d8c0709291dde3bb898f11aa25cc02d805f0afe25dc2de879f0cf21a14442897a8eef2b243a183290146027c04e805b11c2247c02f87770b7a1184247846108d6151c29d80b3004218bc55e81c70ca12b2646a89730652028c04f805b00be15fc30e85bd13061e7c33c8ac90d0a25ea564c0a3013e18744bb876b131e221636680a3013a1cb42e587591196232445588bb110a2194230848f08ca197c310870b0aca25fc24c8bf4958b23343818aaf91362262528c2e50e29235652883290146027c04e808100b6020c02f88d50e861aec30e86ef0b7a1184342849694a30204041862b0c521bba46ac0a3013a29444bd868511a9294619480a3013e020402d808300be19543798a510b7a1dde3bb861c94a3238448f84610e2a19243288a510d262f92421c6bb12fd1ef63de807c8f5b01643d688b31086127a43bc87910ed2a0603f891f01c2036c082479d87ea1e72462ca6d12f5220600e8149179d1e763be8aaf0652020403f805d00b61dcc3ce839d073e22040a6801b118a1c52440c14915021c523cec77f0f391e964538a568f3b261c172896305d6259c1a082f305e2247c4708a990e260b64194877313062abc040807f00be017402d87a50e8622042de814d074209bc36e897b14ae229c3ce880d08b61944550c1d515420c12440c91f11c22a64194897f09662a1c1cd857c8f4b0b944b182eb12ce0d0448f88e115321c4c3658983065215fc02f805b131617142e0897f0dba12cc4bd857d0cf6295c1cd88a5114e2a1c3d2879d0d62220445c845b0e72112c3838b6a955f0ca448f805f00b623843a28aaf15320e443bf85c10afa12cc4bf4aaf8e8a0ca4041805f00b61dfc2e087730e2a2a0400e81490afa0e9435184b69503020c040891f11c22b1454286ee918b1a84137481b8e0e198a400c72b075a1cf23cfc0a3013a2b823a3c00d15021f6a194cac910360ca4390898686532b2419489670e8e30444c5898f1002171c2bf8bb70f3d206e564832912ce1d1c608898b131e20042e3857f0676206c4c3879f8e4e028404f891f11c22fb43d288c50eb21d741ed83e112d610c41d383b90e7a258c45e82db0f3e203c18180c10a76260c22d8a99155d2fb6051809d114a305c38c481b92ce1c9c38e86791036152423286830d22260c4bd895f0d9a07e43ac8bed0cc9206e38e833b12ce1c9c07586790d061a444c1897b12be1b340fc875911961e7c40d8885064a3076386866095930ca43a38c110b8e15fc041807f0c1217dc2b6856f183a2b244c34c258dfa224e46288c711252b264b3898f13161c9c4c18c250e360dd41b58419083e258c56488c50f4a22dc39e8739075a1ac44b5897f073e18ac5f2864a9593259c040891f0eb21d7436586cd07c225fc4bd896b0c6219bc564821a984b260c4c7898b0e4e1c8c6158739116e1e94462875d184a0f6c1f08a7312d530ae04180810d6225fc341862b18531bcc3534c2785ca0e7a60ec747010601fc30485f70ade15b44bb832912ce30444c5898f1002171c2bf8bb7183a106420f8c2718361c62613c7270102017445288a70f4a1e7446288b90eb21d7439c86cb07c21ac44b5839f07421c4c17886a704dd306e051809d182f19e45704bb7813e027419d8341068e258c4ad80e102552d4e5a7873c94c71ce45a7875886530ca44c147f794c61c62194c7471822262c3fb8987131e1c9c40085c70afe247c4708c1b0c122edc19d8c1705c60bac17682ef0652258c4b580210a920eb423c873d12f62d4c45e4c1786761c9c1ad895f0d021c6445287a5118a2abc3ac4bb78e4e2edc45b87a5118a1d643668c1712f52ede050809f176e1cf260dc7471822262c3fb8987131e1c9c40085c712ee305c4bd86cd0cf61d6446287a5114a1c642aa833b1836256a3fbc747131e304440085c70afe020c03f891f11c20d7c39086090bee15b44c18c2705c61c5461484150fee04045f04c29923e238418a80db17c1309e4c587270142027c4b18c25118a1e9445b873d074e0eb421583ef12d530964c587270142027c02e805b0eb21d7436586cd07b625fc4bd842b0c621abc1ec838f0e292abe366897f155e25ea611cb2710e930861af8722983f027c04e80fd06ca04a2608c801010601fc2d285af0bed1d1e02d805f0bc217ac2e089771822261c3a38c1d982a306e40080a3013e0274094812b0a82306629a848e982f028c04e891f11c211cc568848f0202114c605c021158a0bb438a47479002178402d805f0bd61704051809d182e1d1c6058461091d302e041805f08d612d46054c178bc225dc400805b00be17ac2e08c11130e028c04f809d092e125429a8541024630523a3c5e112ee016c02f85eb0b82) (q (ReplayFast.packedGroup 6 0x12455f82d3171d19363498723141231ec4ed8c8d138e0d0416d8719114e22b445488bb113622ac40688991196325c4cc864d058a281c6398a0d0d9a1bfc38184c5192229e6506896d126a282c3c487270bf21d643ad84e70a2606241f38a7898e70b4c49b896f155a1d8c2a3464d8d2632344e38c7b13b60b6c3918a0906821c6445388bb101a325c45488ab11961934503893712de23e464e83bf0f0a31cc21587131532062c22a846b08960e84324869d1409327650686cd14161c9c58e87589937147430b4c9984d22812326c9990d261c8c5048c7b13b632344e383410e3222944638817115a226c44388a71176203445c82db06fa24dc4b6893512de23e43a987790efe281c5058c99074e0ef41dd8c87060201ac0f881d508be0c9419080ef105e198438386210e761ac4326482f8d9e1b4403e882f07d93266639842b0e262a640c5845508d60e84324844b051a1a7426886c8992f01240938129018210a418281d504a532563b6876f0a0e17d42f08abf05a610b421983bd0361145628a8a7994f201f2648c78519112ab65588aad0ee5322e135839c98e70e7c0c5842a98df0b941ce4a5d98f6276c112893712da23dc49a896f11f203ac3498c8d138e0b6c52e8a0d0e46282463983410e32229c45688a9114a22ec44d88ab118e203444c88cb102e0c8c19283e907ce07c40fe8c6f1332322c5058c91058a281c649c7270d9a1bfc38186b509ce01f43dd88b50f5f1ebc3f28acb03b6031c1824c91885a092c1d38c8f83aa0c02637c69301f6012407b8251049e0b4c0ef8091004211bc6374c738d261c8c5048a5d141a31ec4ed8c8d138e0b6c0758c7313320cfc38c88a7115a229445d889b118e203444c8817064a07c46438a07126e23e43668be117ae10ac08282c503261bfc1cf86b10e26323a639cc8d138e1a4c024872314120d0438c82db114e229445d88c7101a205c19281f104a2093c21481d5156e04aa52ec693126e25bc52e876d0ede17d42f085f3157e0b4c15f842d086609441de811b0361297663d89db191a271c16d869301d6195449b88f90efa1dfc5048a0706821c6445388ad114a22ec44d88c7101a226440b832503e229745f08c73190e2f5c2158105058a0b4c0468ab103261bfc377839f0d6218ac647ca9908aa1922643c3a70846321a639c93712de1b2c5588773140a04145da85f301720e94134809094bb24dc4b780fb009229746394c8d83d61f0a52ec5f30a822972645c3bf085e2f5c0c68104991315545004c87860207541254be1831a10945f04bd785e62f5a642c7590b8e150a641c46b0a8531c63b6876f0bea31c2640c5eb0ee5062e0c58163036131fe22f806a98fb01245cb4c7b98f60d8c5044c7b86b60bac1988209041a2cfc49b896f11f203f4081810113320244010855508ea28042ef854298f311d42a14c77895e112a63ac6930c9131ce3b98c7195222812637c455092531b609e839e98d71bfc39d8c69964e2252633c45f0c912a6e1d2839d02ce2a6a632c33b0682271c1dc842a98c724dc4b7873b0e821ca4395857f13fe27b45028577028e2a4241dc8b31075318636e8a0498bf08441984c5d85c20f841c24c5b842e0ce262cc5a50e9a15dc2ba829902ce2b0c0354c578c523156238867298a72aec1804c518b7216dc0354c4f8b6616d40354245848e091424b4c4d862e0c4c0b880e698970fe407c8332989300cc327489f913e1c42623c1df0c9531160cc854696db01045b64c43805e00cc29d4c4185ba0b6c4ec4abf81222afc61e4c3f881a30f62fa876e9877253c0484c39833215323dcc8b30f7130de22184b6986b00bc019853c979b0fd43b94af385ba0c02564c7750ed52a16393873890b322ac42c479d82320ca42a1854711c2247c3ce8101150a2f323e7c8ab0f9d2a165428c3715e51e7619481190f3a261c5648c350a8d30de223857c986b01fc48f808300be1e0c3908377020a2ed456f8c2a98671df43b74c318efa1c82617c77d0ed52b263ce898706522b243ce898700b6017c46a85c4903b20d440e4c2d8c5619223cec79d130530ae00e80b9179d307e3188b7098171b344bd863112fd301e03f805b17eb02f40a54af391c2247c5794a8580fe016c17582ef0295231617187148f3b0ca4470891f0afe2fd43ce8547020223144bd8a8512c60b8c5e64a858a8e04044c588e1123e2fac52b88a7117622e4400897f12d62a145f2c2eb0e292f2e36586a8918b1e7419485470202150c470891f08f2302a3cec3290f3a23125dbc8e1123e2f2c38a479d92ce301c0758bf513162214194857f0a862f944c78bb70e32229460f88c70d96205c3b9876b07b60c8c170879d12d52ede19480a3013e016c02f8bb70b8a1dfc30e4c1f88ca259c03f891f115a226c443865f0cca18840f881f912be307c5da8714983f028404e8373182f1a4c1284be588ca259c050809f0e4e1b3460b88a7115a22a445d889b115622e444388cb0e7a19943ad8a6f074e07e41ed896b12be2f9460dc3730855305e050809d11c2247c38c833b068a0d1c1a0895f12b6258c07b846b00420774608c69304a5301e194854697eb04642cf85a512ee2fb62a7896e97cb01fc48f8be1820a2ed45ebc0b9073d2f365f0871495c32c1c3ac47778142027c1ed877717ae10ca540c32301d6151a3bbc0a1013e) (ReplayFast.packedGroup 6 0x1cf43ac857f0b8e185a630cc610f112d7e308841f197918463d7864d192219e449b896f11f22d7c3bf87850f76184416982d51533330c3148c6d196a329a3ddc64d0f5e324433c893712de23e43148a9918da32d43788c5704761eec22a8ba2996b1afc34c86bd0dbe32d41d04a99857e0aec339839d08da2a62308cc7b126e1842653c62918da329c5d14cc38c52077c11c8c710ce52d7e5af864d0f5e18a433c893712de23e4661878918da1aec5024cc38f5e31846484cc1809204aa636c6490c9631b422f81e900d532e634c864a996f1af43294cb5812204e40354ca788be1b2264fc69d0af531b6324864b08aa077c54c8c6d0041203619d880c99232d7c326896f11f232441de83bb193e01aa407c8ab101d327e5048a490cf228143148cc099231ebc326862911f224dc33c896f0cde083c65c4c8f83d2192a3d7cb5f1412292432646718c9a19e449b896f11f21b2c65a8c8f05aa281c3d78a09149218a45028671077a329a338c629193e2a6c13582d505a631c41cf8cc30ce21af411e806b02c610ba647c64d196a1b2c33c8c91077a25bc47c83bb00d6281c37a83b9138e0efc5058c7b13b60b6c1d38aab14120d0422f876d141a1c9c39d8a05117a1af44558653101e323a648cc91140d327e3898c9e9923193465a842d06ea282436583730eda28345248679126e25bc47c8a050c523244218818b196d32d665a8a06997f11cc2464cb7874209a465c4cb58d96193465b82d3084632d450686cd140628143188cbe998b11542254cc38c621fcc325826b047231c43384cbf8cf224dc4b788f9197319bc3368ca518e311c42368c70996f193437a86cb0cf231ec4ed896f11f232dc1d383b9077e0ef421283bb138e282c03582db197228343938a050e7622f4455880f197e319418081d50d7a117c3294cbf996e107c65f4cc18d7a1a9c2668648997f282465ec64d197719e43914cb98c9a19e43be8a09149218a45b84c9d993a229a65bc6cb0c9a19e465a8a0d0d9a280c5028c910c6232d43268679126e25bc47c8b5f0f121aec3a787f30d4e1924267826308aa01ac54c8169073d2d7e326867916bd32d63268679126e25bc47c877d141229243b986290cde19b4107847108da024454c8cb3832e0e7a651c6c10e952b2e131839c94cf1c9c36986d5159632645338ca28f731ee403e4acb8e4e32646568aca996317843b74cad8b2632ae1da873c99471cec39c83b50766164402c42ab855a0aac1904c9987d2325e2e7875c9597299c56540c7818e0ed41814c9382be0c0a638c091153231c2406c3411019324649b896f11f21b2c3668a03140a18c4336866f08f611e4107820b012200842f181a9028603fc0cf4c7198e20e7a644c4fd0d4d1ed602c886f0f6932165a8871897c305cc30b4611885618440d78be10a8d31c60a1802097af1ac43284a798b0a27fa406cc8d138d1eee54c87148f5f1b2c3b68a0d0d9a1a2c501464d8c9a0cec1ba8a0906e61ebc3dd8a0d0e3222a445588cb101a280c2398a7918e22f5a639c2d305aa08f433987130c6218d46514bd79912266245cc1ad0861221e393873a901b31ec4ed864d06760dd45048367138e0b6c1b989990f5e1eec5068a790e32155450088a91156232c456889b110e229c45d880d117224dc47c869318e6321432f87070eb2171c2a3854317ae11ac0828a99192d32162328c71990a1cb44ff8c638bae150a53cc7af0f76283440b8a030d1a32aa40bc6cd140d1e3e3c7800c8f7724dc4b78c708f5f19341ba8a0906e6266463d89db06ce271c213833b0d2632b416d8225102e280c3dd8a07141232443d748998b8e15323d7ca0d14121c64456889b110e325445488ab1196226445388bb101a22e416d896d11ee24d4505872719261d6c1508a790d6a1ebc16588b5100d29e65068a0b0e4e1bf453c8738955b19940758a9188ca152a3ddc7790efe281c50587bb1401205e34984730c5219cc0f888168f771c64456889b110e226445388bb101a22e416d893712da23dc49a896f192a32bc0f881ff155a1d8c63186b5140a2a440bc87af116a1eec403807d0596143c38147af8d6a1eba631c96d11ee318a556c93712de2ab464c82c2995f1c64456889b110e19942328816995b32b45068cab9956281a656c77f1911318e37f86fd18c614441da83b315170b2c02c8a8b100d1fce3f9839c906f228c41b4a79898629e2655c6cb0d9a307e5018c1f140932a60248120994f01ac35e8c66994b07340e5839c994709bc1ce4ca18e52161439c4c9f953211b43364c9d917622e439d4c9783260e7a326cc7b13b6193450184730d1a18a464687230ce6271c50481f105b60d0440bc719114a231c40b832501d6152263fc42d08660ef40c881b0957f1a343914a5d8d1a11cc0248251092a083c2a4854301f613e4048464d98f6276c112893712da23dc49a896f11f229743498c8d0e46271c50482db0682193455f8a0d0e32229c45688bb113622e4406889918e610b421782c505aa281c36686ff0e061ac42858c7f1332324c3a58a0a99270d0438c88ad1136221c3668c95115222ac4658899114e22ec40682db0e4e1d6c1f483e7192532560fe86250cc131fe3498049035631fc24b4c7392de23e41d383bf077a0eec1808a0b00d60754393845f0e762e3e3588652957f1db43b78c950be6)))) (q (q (ReplayFast.packedGroup 6 0x3356170832099a709743554cd19446161450b4ccf8be617d400c4ccd89f2140c24a444998e611242a44ccb84d62a6a664c5110a1e2a3a663c0e3079a0c52638cc711351330e66189ad069e2652661c347068a264265fc197029932f65138585143532d60c881b0994f0aec15f81d29923085433b4c8d93ce27e462b8a42990f023c27f86af117609b263fc72b13e931ee28184ff089531ce021803f0a9131c64cb8c57132931b63948a1298cb287c2c28a1298c3315c4f14c5b832e052a624c0311891315e1f0875c989700c40178316986f18e45dac2e70e292eb6395872713f92eae31b8714974f18cc3364b5f85ce1c540e48312968b14ec29c84d90b8205bc244812a948f052c2bd49478c56116c259853d0d4e22ec2bd86bd148d22ce4a188b3128e1ce24abc03308b624da4a9c53b02e614da4a7c2e90e29247e19485a3123d252e0808332928f1cec1d689cb0b0a27224a1c7290e5627ba49fc2d705260a1c354493b90c6161444d493785ea00fc02083369267010c0208676925f279c44681cb066122d60e288b492571a0438c49278c561aa432581d11169248e29d853909b2247e2b685a7117601aa459c8b313de1ca439c48e18d121c8a46cc62b08b6231e259844a91771a9c14686ae916b0a240f748b393e216144f748ab8f0a2eaa010c90d0041228647c88a0913f23c444f489d922a227244dc90111352236488888c90ff246443f487d921221f243dc8ed10f521e6472887890df2414437486791d2219a432c8f510c9218e47e886291470fbc5a2409191c20242419c8e1106500f6016803c809700b40254045812a0112023c095008d011601a8044808f00d4023409191b2024200cc0190121005e00b8090802b0054048402192960082450c9370041227e4978020913b254c010489b927e0082446c94f004121fe4ab802090fb251c010487b9256008243cc923004121be4a1802090cf249c010486592660082431c93b004120ce48f8020810f021c0104085810a0082021c043004101060208020807b00f401040898112008201fc03f004101664198058801b20cc00647ef90661fba03ec86f00f91e5e43787968f5721bc3d547b3911a1eca3ccc88d0f311ede45187b68f27228c3c9485d914621723f3c8a30fcd1f2e45187ca8f8b228c3e247a991461ea2313c8b50c4d211645a88448ffb22d43fe47e5916a1f92415c8b310551fee45987fa8e2322ac38848539176227a0e0c8bb0381214645d8864904722ec41147e1918e1f8241ac8c710c5209e41a8826909321e443344f3913613ca388c8a10e211f8644e87108c4f21ec31347c190fe189a3dfc87d0c4d14ae429852a8f6f214429544f3909213ca0e0c7e1038101f63e0807c8f671efc03e40598f6e01623d8c7b100b11e663d98058801b1e6400647978f2e00323c9c793001920be366882e94d700e45354b4180862e9a3c5c0290f152b1e1768c5a95330d746254a6f85ca2d0252ec785175903c601b80f0859b026416642cf81320b3a0d0c0970341068e04b81a2819f009c06748a98e5e29ba165c0990595076e01481da840700e4101420180720802102c0390409119e01d8466889f00ac22745138136144a022c0250089011e0128046819b009c06648938e4e1d6a40ac36b0f8520361b38c8c8fc700fc5da451f8146147a072c02f01c9039e01780e681d300bc07442d781420b5a025c03d009506c604f81b08f77010c5634105807e0412110c0410441086e020821a843f010410f42238082088a10ec041043907be01881ee8317027c0c547af899a30da3c5c6230c4a00340ed878b11661f8a338c2eb18bd19362588574848311ec33b4239835e187a0c6c23904820632308c8930eb508fe0d584348473280c50382391412184450583bf031a0fd4506893712de0fc41f9809107de276c1ed823e8c2306341fa8a0d0d9a0fbc4ed83db0e4e1d6c46588ab1152203452b42399556063411c8241926e25bc1f883f304820242248c4b10c621b7c35342418d1a281431886df16e108e60c6841507de276c1fa8a0d126e25bc1f883f301220f6c11c8a09047f2034501896f11f2281c52486cd0e3222a445588cb0eb61c9c3968a05141627fc31586bb09621ab43a78263154508f62378542847703ac2a54239831a10645be418d847a06341dd896f11f20ef403587af0c9a19e4239845f0c5219cc11f8239092106363d7823d077625bc47c83bd00d6193433c845f031a11cc22f86290ce608ec12084918ca6135c248418d831a08f41dd896f11f20ef403587af0c9a19e428e8cbe831b184421987af047a0ef449b896f08e629740d88c7f031a153211ec8f912de24dc326867919221ebc3088a990ce21eec11e82d505a6315c40a8adb0de11eee16986e701221dbc639819718e20bc41cf467192de24dc64887af0c2210c433887bb153119c63748670953325bc3d78611192224dc216842f05a62a640d480910dbe281254ccc910f5e1844217842d05a6193433c82d5102a25bc47c874b0e9a2e84362816f0b79205649b896f11f22a62338c6e7012206443b746118f5e324430883bf16be318430883bd12de23e41dd806b0c9a19c464887af074e107c21183bf14162d7c63d89db14121094632845f0772271c16d86790efe14745068c6d106a2054643866b091931b639388c311a2) (ReplayFast.packedGroup 6 0xcc48686fd0a161a3c24b4d6f8dfe1bf41638cc89ad3151c2a180fb01ee052c2be84fd088e12dc63986c11acf18e413086a89aab23a44af8ceb1371353616e83ab01960c0a540c79f06fa2a04397898f1aaa2912540c79f17f235345408a449737006400a804095032e6c50589bf1482171c1a58beb114a29ec16e8d670eae2a026b2c30302aa0e12540ca0b137e29041a58d651501359e4df8a4114160d2c5f588a5160a282c45489e91acb28dc315871505da0bbc44e84b308d633f2540ca8113d12e6e5cd8a409a43193c32481c31a412e6e50589bf06962fac4528b050eba0f8c1f28759114e2d8c69e88af10ee208c2af898912a20b746b38b9b06020c0c0eb8d691ada35945324d6d8faa1ff412b83871ad702a409b4d698eba0f8c1f2898912a2057c0aa815b070e181412b84e70ffa29925cdcc5713d21d741f183e5074e0eac5cd4d678d96262c48a81d5060a030451b862b116a1abc35484ab0d7e191c03585a70a792e6e3ac8b9b1acb1b4c51e4b9b9416244c4c4895114ca2a3425d8b9b1aca14dc2308a0a9acb262c48a85a70a6a01ac51b8d638c561afc3284b9b8976282c29c86cb131624542d3806b146e18ac35f86a9050e097413088bb131615c425884b3113a0bbc5cd4beb8e3219e433f8555145e2fac4d34d5f94da28ba6a6cd5f1a9935860d08604973700545cd80be9abf16943a48c351087210c5d04d5d9196203c6adc3031ab3030429c4d5598b228326a7c2a7168d353647c896f140a33ae67285a90b5633aa699c4ff0f5d31c66a6838498b316943a68749053230d462c8c7102e201ac561857b016a316a638c5a50a711e7e3cf8c71138e272c699854f13a534ce4e589c71a1f15443908377132531c63cf8c71144a26d45fc8a230696343c58988b11a23354438c4d0f99ce26d41a58a2705ba353c6998a0f0ba6174450089b5069614844ba88ff127a0b740628d551196354438c88a710a6287c6878d110d961a143ad8a1d07c6355e311862514d135466a889b49aab26d45a88d538e3235463408a209a9f26d41a582dd1a66339c50089b5144e0304064899d1a9e1d7462b83db13be0d7407e83370666049c17682ef1a7200f26a7c34b11962d4438c86791a22287a6a6c82711a1352e0648d49969626726a3c6831a8b28743668a209a670c0c1d38adb143d31c63cf8c71141a34cc6a1c54f148534ce6998a0c9a8315444d44d338aa234665a589a898e31e7c6738d1918e234cc2e58d3f8a9e27fa69ec34b1a370b7468d4d338a9e34641a58a0b1a62229458287590d96343c5024d318e321a045034d2d85de1c52638cce718e2282c50c8a410b9634c2638cce71a5a31c42e589ff1a66285a69dc6cd115131c6673875d07b60df46388a09122232342a889a501fa0d74199833705da0bbc0208d398a92151c23c84750bee022c10e4c7199ce0df469c87210aa22b941bb8c709a73315c69bcae513b534b6464885111960b741be8d2d1412285c29085810b961c442b28621093228d468786bb0e961d24356817505160aec2de826d09b207143284d2d9a5a172c69989fe9a6b148c292878c9a6715445a5899a9a5b34b4698c5511a5f1c743908ae506ee26543418d0d133d34b65028d111a5a1c823a3c747034134b6341835f140634344ed4d1993623464694c54f1379349e07e81249a3326c439083771a2f15444c845298a521e4a682c4ed151d340656e8a2e99eb15544c88cef81fa2b42583ccd9135a1c645838c5695c325e44a08a8e8f3f1e7c570497381fa151a3cfc79f19de172c47e897319ea286267bc52710a51e7e3cf8cef9232263c68c8a4495c328944808d168f5b2b8438c479f97f2339c3cf89d5137e29041a587ad145e19fc38c88a5160a1d643668a3c8f5b339c3428d2911962d4438c868114791e7e3cf88ed12c61eb44e74beb88c22b44239853b022e124a3cfcbeb188611843cf853718a21b1c32982950e952fae6808d0511962d4467b8c430cf21c6466c834b17d633ba682c65519ce34125aec1d516b934066808ce71a4e34ae3148d249a5318a43ac86cb16e1349e62182dd145a26dc4bd8d050696232c40784610a6e14ec62880c10d8e0c140ea86529a4b29b45688b710a0e066c2fb4d238c9e1924690c29703dd34063428d009a3f0d7468ec0fd0665346e1d481d9060106d611b8235036a081268cc7ad1471345e4bb8a1f0f5b1aec3d68c510e9134562948527026229a2689c03905ba2b9c0f982270f262bcc1d587b097531a0c51447ad8d8e18ac3a582950516194435486ad08b614045d444e38e2215942b38623097a138c09787ac9a0b34143ac4d0f8c561aec35387490e962b0c6874d118c561aec3a4874b0c921364687c1750b79343662b83e1067a07e45f9cbf319a9342e1f08a949a1325cc47e8cf49a0f0f841914d059a021b34681ca33130624346764d01920a25ec6768a2899ff037c29f4cfd88b6112a67dc6290c9133e61f283e3151d33de488898719da28d267acced142533ce1b2872099e304cc5414cef937233b667285b90b6e33ae3608b110e9533a64b98019002a005c4314ce78e5e1cc450d4ce58e921d341e986c08f971f2c3de4ce385da0872670cc5710a6232266fc1a10f321f7a66ec7dd0341336e422849e99b333641a2834b138533664d583411359335e397872d13dd)) (q (ReplayFast.packedGroup 6 0x21dc45b8b0510420f8c1f2850d0b222a0a286c55507c60f942868a8d0fba29940d085cd09ce1812286c55507c60f9416e83ad0f7e08bc28686051ada33723dfc3e307ca0b741d685cd045f35b453240ab85ba0eb44008cad0afe16446c8822f101e2d445738af31a360c0c0eb87b50f3203043e38d990aaa033c00480ab0f7e1c426ccc53914111efe38c867f0f7d36463f7896c95073464541422f845e20042bf85550fde282257ac8251002164465683e307ca0b741d68af31a3634640eb8a838f6a36641c3422f900215fc11789990fdf118429b47c195e6346c3d5c1d7150508be400857f07c20f6c1be87ab045e24d4496835d01fa0ccc17682ef12ae14da3d5c8f711de0d7407e833315ea14ae22d8536845f232c41288010b220eb439d8cad07c60f942af82dd0a5617ec3ac822f070e09ec6c8422f8eb20f8c1f083e505ba0eb468c881110161e843f08d9103b20a046cd8137000e00246ce8b7f0f7e1f043d587ef040a08ba6cec07d0f7a1efc3d4865b045d366e3eb87d90f521fb43d98b7f045e06f41024d91951a1ed4532888b0da61ada68cc2dd1a360c0c3cc80a90fb204da295c8cb104a20042c883ad0e7632b41f182dd0bf634641c3827b0f6a1e644018257000e002c2954d1987c60f841f280b1026e1f5c3ec87a90fda1edc3d9879900162dfc0ec8d1b0502081440887a1045f011411747958eee1e5451389c10fab1f54421c34b0692346452147d58b1e200445e880f05ba0eb42a783031486032468c47958eee0df45d688430f2a26d43ea8d911b360b741d68d9d0eba232c464880f164e0c0c29888009b3b0b741d68183070a20946a5c80f1a960c0a6c8c7d5136a157c6ce8d9b12ea23fc16e83ad1b3e36443ad4d9f8daa28826cec7d5136a25d447f893d0abe364c6cdc3491a91366640182569b2f0b7445e88b7101e1c444108385070606fc12b805303b204dc06283069b270b741d68d111692364646588c9101e2c9c4118d4d1a3620041c285951b261f4c5df4d1185ba0eb43d987b90fb23444400873b0b2a165c5df8aef9a3609ec577880a9a230b7445e88b7101e20846c983848fab26d416e83ad14460d2c3ea88a7114a2c9c4118b050e760e0c3ad86b104aa1b2c6c386a9143d1f566888a228f2b0b741d6858f100222dc4108b05070a0e0c3ad875d054e171c2e787d50aa21e542a18473136e1b344dd4795917a157c1d68795067a36423cac2a7101e1e52694c0cb060d1e565798d1b1b26075c3ca47d58b9a173c2e38d290b1e200445e880f0abe0eb42a78551129a26144d28a650faa364c19e87cc9b270b746a68303018a04da421c37d0eee2eb41f088431b262b944ef4d9387c2364c57289ac9b27364c1a48d9587c236426c9c58f100222f440783e105ba0eb418180c91b232d2c6c6cae51329210e4218d291369210e1f183e107ca157c42188ff12ea277c511834b1b1a1c642a98d8f8cfe26746778a1c9b1b0d2c16e83ad114e2c9c5b1882310021cec69e8af31a9a0c0c26481d7018a2efc3e987fb026e316612b838690870f841ed837d18b20cec1a5834913ce210c4d24c598b1e200445e880f07c20f6c16e83ad06fa0c0c064854f13ce1e7e4d2835d10851dde1be879f0eee258c4ea8d0f18b2271a687c9cb1502343c4e94d8b93a21b344e64d898e9a1d2c3638aa29503153c4e547778f3e1ddc5408a249b0f18ac50f48718f3621c42ea4b9d8f96061c1914a8192ee24046758a1e8eef2a043bb8b9d0aa2269a6c2c5230a4a1e3a6bfc62b0c952fce36681f917e61d6a5cfc1cb04d92e762a78b4b14812c7640c88c906461d740758b1c8eef2a043cf87770e5e2e723bbc777173b263c48c8b9f173a1b0451c4d7d85da0bbc43f4d759ae6085c2a685e9173535ce10b847b1735210e4888d548eef1ddc2a788429ae3025404c82369ad30d746aac0fd0666152417682ef08d624da605c32313cd210e488898717411f2e19182ab0f9603c23e6c97313cd1dde3bb8d55067a1f3457289668f9b35541a4833d1aea2e7c6bd86c10f9915162a289668f9b2d2c4d0477786fa1ddc6b888430b8e173c2e687570f9a35a43ce8983181615dc60387149ad30b741be8d690e9a0e9c579880b104235fa6b4cd69169615444724d69973e154436585a915461b046b489a08f9b0b743a587491afa0e9c1e8879d10162a8c53d882111ae237c1c28383054e1ecc3e68d75064602b42a880f09087210c3a58749074e0f443ce8af31546202c5828c571ae535fe1c2812d0aed35e631886a89ae30754421874b0e920f443ce8aa30066194c341890d0d9a2412421cd7710851dde6aa8d710b9e1ddc6bf8d789b070ddc1af89949aff0b7446588cd101e2abc5738d4d1a362bcc1d3874d0e961e746bf8ba08eef1ddc6bcc75b115235e26c0c6510c5624223bbcd5503b200a46b885cf0b8e0b7446588c9119a203c4118aaf1a9a35f46bf8ba10f3a1d341d38577025a1ddc1c24b9f8b562e7a6bfc6b111ae237c4868a9f1add35f63a58749074e0f443ce8303154603246bdcb4b11c935e63bb8d75174235de35d89089aeb1d2c3a483d1154635ce57288f0845b1bf411687009ae335543ac88cb101e0b746b883a7060603246974d719aaa1d643a6874b0f3a35c433c8af1174200c401988f1174634344824d718d6223345578ba1005a) (q (ReplayFast.packedGroup 6 0x36a43ae88c9164e208c4598801070a0e0c2648b3c82b71c6433c867f1a56284202ac3e100aa0d9458988c3100216140ad436580aa0f8c1f083e505ba0eb45738d1b06060d942c285cb1002230443b8d2f1b5604343018605013633246d2436587c2056e57289dc80ab0d9416e83ad00aa16146df880080ab0f8c1f282dd075a24e44b88a1714d222f445b88c1101e2d444108b0510ee2bcc68d83030e32075c286868100aa164c0ad81550a2a0e1a534c3e113ba23f41ed88010afe15544cd881786ba08ba3edc6790c950d9616e83ad06ca1e5447d893912e227fc2c78801116e208458283830eb61d745a482a70b9e34423cac5850b9620045a7875c86cb0f843ca836513fe276c2c285cb100222dc582875915e21a0c276c81714050d961f183e107ca0b741d6858f100222f445b88c1101e20d4582887715ce2bcc6a68d1b0606075c06280c914d2172c29087590aca1c44276843f097a0d946c644bd893e211c02c891b00190d9602884bd0c0a06843ed87b9125a0d9457b4a698192163c40088b7104224e44b887bf1a5d1e563ca89ff141216142e58801117a22dc5a88b050e321d6433c867f0d96307a3cac3e307ca0b741d6858f1002153c45e88b7142e243c4a68985101e20d458285cb0a422bcc18187590aca1c440eb80c509da10fc5344025804a270442187949b9305fc05681369b8f0c0c0608dc1900215fc29c47958f2a009416e8777075a370445e880f060603045418a0c9b8b060468c4dc3941a0b741d68dbf1b8334dc5064d9f81520e1c434c2a504ad00963ca8777004a21a44da4b4792ea23fc49e82dd075a36cc45e88b7101e20845828303070a1d6c3ae8b4902aa02a46cf8183168d36ce16e83ad10021cec2648aef0b3205640af83851a930c0c407882490d336cc1a583491a92288a2ccc5990f3221a26d9ca0105ba0eb46d98dbf917a203c6dec3031b7303045414db3940234de4008afd8afe1fba012c7950abe1ddc1be8bad004a2bf469b833b1b661d744648b27100215fc6d8833b136223a44af8cd9069a26444b9822f0bda17a41fb8019002a005c4334db38676353c6d8c7211379353e66c834d0156264269bc8e712ba0b741d68d651a6e1d7446588c9101e2c9c4118af3060620041c2838304ee06dc05485910f6a1e6440187d91b6204da69bcd65124a257416e83ad0b9e17346d088bd116e203c4108b0506060e141c1875b0152353a57ec37d175a34dc57e833b067a0d2c1a48db30eba232459388010afe1c844f38db9134936ee18380a9019d36e64c3891112e608bc61dc5ed0bd20fdc61d4db7802e22326d9c7211abb279c05589a495fb34dc2af82dd075a359457e82dd075a20042bf8da11aba1d7259ec7b51b652c8e59e8ae7164623ba6dac5cf075a1cec57788010b22359416e8da70f32000401b892d0fb20c8c09b881910460e126b2c2dd075a35926d9cd19100636c257ec8bd116e203c4108b0515e6346c181838507061d6c3ae81d701520a9c2e78afc9b6301dc12b4da18bf6200269bcda11b620cf469b4db185ba0eb457289db1b5e359665688bd116e203c4108d649b5f25b447b855f05ba0eb46d7875d119623244078bf1164e208c1918801070a05fc2c88d189b5f24d44b688f70abe0b746d38dad964e2c726d5ccad14c2031a6d4c5cd0b9e0b741d68da7117a22dc4078821160a0c0c1c283830eb6030c6a74da78b9a173c16e83ad10021cec2c88aef151a1ed4532888b1b4e1d6c46588c9101e208c68c83849b4f1b5435b4aef85ba2bba6d0c96d11ee157c504834b1a62238e16e83ad114e22945938b6310462c144008cad070a1d742c885cf1a3100961f08025135a238c6cdcae5137935a60db827704ad238e1f089ad07b61f762aa88e906fa35a44c840258f2a0df43bb8bad004a0cec39087dc9027030418347dd8eee0df45d68795004a0d241a5833b07c20f6c50489e7134a02ac3ee88b7160a1d6440988e29b2b18ac32848e393ce244411748138d9624444b980fd06661c4c48f8a348fbb28241f089e7134a24441ed87d1900215fc117465b83b20c1a117c0fd0666152419b82ed05de14dc22080408157171c4b9402587c202ac0128ae512c9009605583e307c20f942af82dd075a00944078af31a360c0c0eb80c11b2a031c0868da10a7215fc40088b71182208458288770c061efc30284e7045d180e6ce892c804b157c41288bd11961f7440088111016204c2bf85fb0c061e843e888e3004a196c01b8035126a35640894025804e009408581128cb71d641f0865a91c7238c1f08d9b0eb2196e2af865b0da6369657289e49b47075c12b4da193b636761af8af68cb70f8c1f287b314ca1f6432d4d9b9696248232dc8010b220eb439d8cad07ca0b7454681d904f60a041c381370162001c00487e10c4e195c32d823099bb276c57ac97313311f7645e82dd15ce2bd2055c3e1015622f45a887dd130a259438c85550cfe256467789788fbb0eb416e80ab117a203c18180c115e6075c68d88c110ee22dc582882116a20f8c1f083e50abe337438c85550a1a19fc34080550b26056c0aa83870fba14566cd860509ce14526cdc5cd0f213646230865299bb2824541c4610a75143645e8b5107c21c642aa867f0a1a1f76490892d19de2502286c3ad117a203c57981d705ba0c0c68d8ae71182) (ReplayFast.packedGroup 6 0x19646df85550e5e1d741ed8c5706fa268c4f28c5b1886375e1ae850c98b71cbc62b89e506fa169461a85370a72114c06f80d50bd231cc62d82ed0af61c5431c87ae9b7f1cbc32c875d0aaa375c6df4dd992b225cc4b24dd78e5e1d643668c5714da27844b9899e8343332454681a10b0618126eac9211ba725cc4964dd184260cc26cfc165016a039232cc0550e5e171c32c8a411a16367c3ad4d5d8b96285c2e38d5d067a372c6e7cb63163936c60fc8a2c9a17171c2e58a170b4a15dc1f08d5d13ce041c2a38d0b0a7119662aa86589a1704040b280e48cb3171c02a8659137e269c1a5897314da27a451783e114fb19fc0fc871914fa335232cc5cb0b8e0b741be8d0b1366353c4c88dcb12e629b44058b13135a26dc53d88b107c222a432c83209a17171c1a58d0b0e3219fc3408dbf1b6237365368a109b630b741be8dcb101629ec6d84d0b8b8e0b741be88a7114a2d8c53d8dcb133625cc53689dd1a1628426e5c5a5186a14dc29c85770aea03040b280b50296110c2668303011a01fc1d384b70d821d3a6dfc3e11ae902be16e80ae9b6335d466a8a6d03f228aa6d1cda3070d35d64d1897313c901563978055144628046ba8c570eba1d641ed8a210d9a154c4ef8a1d12ee24041be8d39933a0d7407e8b1706660cdc56382ef1a72226a6baca010aa635d26d3c68516e136964b989de9aeb26742e3897313be22a451086cd14da28726a5c5cb13fe153c50b40af8756324a02ac72f06fa01540578c57191a189e2a789da815f352c6ba85cd0b9e1cbc16e8da512da24d450489db06960f844548d31114e229453d87cb064633541558007001202bc0fc8a650c4e214a6d2c5c70a9e279c4548d9f94761b345368a2c80ab35d402a4d9b8d7619426bac5510aaa28225e2c2dd07562f126a5c9bd1a1f153c4d84af5915a2ae433240558e5e2bd43ac80551332281c3668cef14050156397875d07b60df402a4b1781fa0ccc19b8ac705de086449b8d7508f22c5a57ec38704aa1aa257ac5c715ea29a62e388438a9e1e7e4b989a48eef000c12b40558a9e1e7a012c37d0eee2eb401289d7135601544218afd139627242e58a689087272c68789c713560df44e98843119623245a88b2711661ac460f87190aaa0cec66c8cf3932633cc4b980fd0a920fdc1fc850311c5210e4e589c90b961d741ed8c571386274c1be85551a96264a02ac02513ae26ac02a884315fb232c5f88afc9b1f0ebc39d827b0705361e1f283e314c92bf638e872106760d7c4e183e119aa07e434189cc908700943bb837d175a275c02a89cb108617ec5344843908622f45f88a690b8e151c39080eb06760d7c4e18af185c2341a421c84314d3315c3ac8a691385210e42188a915ca270a02ac0250eee0df45d68d0f138e015446588c916a22c9c57e8af09aab15544c94af193a6272c4d5837d0e721ac460f87190aaa0cec66c899319e625cc1fb83f90bd2238a02ac02513a61ddc1be8bad13ae272c2aa89d306fa264c02a8b2715e2315c3ae89c307b6352e1ae8cf391da3552578c5c712e6270c66c82e107c22c7202ac9931a1e271c47689cb00aa15fc2fd8c570eba270c1ed881680ab264c4e9896311da1cf41d38af118ae1d744e183db06ba03f402a82ed0665307e33c867f11822732578c9931356171c4b989c319b20b841f08a6d139a29fe33f81f914fe1c62421c73d0e720ebc1d8884294d32bc43418d8a91c7258c00a8019002e21ea421c9cb0b9a173c4b0892911d6238c53288431519249e493871491c71b544e848438d6627423eeccd51385015607e835d085e10b419b81a5056235d410e40258eee009402a449b893615923eac5050de501564e088431382370c3ea8a26804b00941be8777175a015419d87dd136a26cc3ca83db07c226b46d888e906760d3428689908fbb01540128777067a0d2c1a487dd11c629a253ccb271001238e1be8bad0f2a238c50b4a6993be288c679899c8fbb015419d87210fb9238e4ee8cf313351f7602a833b067a0d2c1a4802507b60df448889e7134a143607e833706660bb41778d39126d056e2c78a7880ab00943bb837d175a01544da89b30f2a0f6c1f089ad1b361f744da4055804a0b743bb83ad06fa2eb402a8a0f02b614344058b1310422c1446183850eba1584400450d82b614344718a0105ba0eb41be8bad060603046e088b7160a1d6c6a3871c91c7283c16e83ad0b1220046a588bc8a1b283c16e83ad06fa2eb451188e30a1a200460f880b104229a2286c8bd116e2d4458287190eb619e433f86cb1b0e143260fc3ad05ba371a534cb05070a15843ae48e394460b7450085890a42200445e88b716a21c4458287190c421d6c33c867f0d9614365b88a1c82b70df45d683e113be2b94507837d1446056c2868b13118622c445987190d6219e433f8a1d118318a45bc450d875a288c507815b15e6075428688bd16a21c6433c867f143a14562308ba28a1b346c5118a0f07c60f944ba88ff127a0df445988010992163454687b514ca222c2e886b70d021b4c3d643659046367a0adca2307c2277c16e83ad1402162440088bd101e2d4418187190192363a02ac02506fa1ddc5d680551aca1e5447d893912e2238c0ad8a1706ca202c5898b051186369c3ae43658f2a25c449c88fb1aca0b741d6837d15e6346c0eb8b4b1336))))) (q (q (q (ReplayFast.packedGroup 6 0x156e3d9885f0ab529f604d80970c0922ce397837d100232b445985910b0a1ad447d897119f129a63978d8306ee0f843ca899a8e370d2457b83ad05ba1c6c1af8a7d0e5e315c63089dd0c56161440088bd101e2d745664545801a015c534854511922c9c69b491f84aa1b2c36a825710061ed44be8d7912f1222e04d8cc88d6f1ed444586b68a8b1cbc1be875d18ae1d641ed8d830a8a235c48e8921129224b43668b17128115163978c571b061d741ed87590e2e0df448f86d30d9a15146218b0712b2259458b8978960f0f8c1f287b910b614b42ad491f8e5e1d64365875d07b6315c48689e5134625cc11780fd06661c4c48f8a3294d3015c1d682dd069229a453ec8cb1192203c5938dc694d3003439787590d96315c53486cd1b3a31844f088178c56205a534c72f18ae36744f24057801a009402b8783137d210e1bb88e0902f1a245b846b986922f1468d8a8c8cb718845b5450d89ee147a02bc00d00ae143432d88cb17e21ae44d3874786ee2bda35cc2dd069236744f48323064203ac0fc8ad1145d196e397875d0b8e1d6c51e85878d9a357a286c00d0f0600921d4c2dd0752196a02bc025001a0f8402b8af689c725cc4d344bf8a8e150c196c723020208dc2d380e5170908de29c8d9f0aed043640b857480af0d7c3c189e8801b009400687330f1101565948800801b01544658b51001a26d4511834b1aa5003602a810d046e26f45208a09097e0cec19e834913ce29a451d89a5141226144a6890f137a233455788c910a2232c5f3872f05ba1434516867d0d9a0cb450b85210b02214c2b2856709c61894311813300ae0b240068703108e143c24f45838ca222d4356450d94122324428872f05ba143450b85210b02214c2b28621093228d435d86ad0d0a22d4325450d934a0df44c389110b0630ec58b44bf821a015411b8a09130a25344878a41137a232442888cb101e1cbc16e8d1b097e352c50b85210b02154442985650c42126451a86bb0d5a22d432584e30d0a28b225fc0551196043411b8a09137a29045f882dd0a1a171c2a889a51086279c25f83e11b620c822c1c0fd06ba261c4888583162e153454c833507ee35ca2c1c0fd05de0bb42a68479111914364de872f141228ec4658be70a1a28b468686cd13ce15444d2832d86ba28ec4de8a2d0cfa03f41968621146a1aec38a82ef05da223454388b508aa1942196c9870cbe198423281f10a9a0cd419b85ed0bd20bbc17683f70659143650488cb17e20b742a884bf13490cb600c888c846f232c5a88d0f0696153c698410d80aa232c407872f05ba0df408685c70b9608dc4de8a41142e342c6ae83491b9508de02a88cb16a208dc19689be846f0154465810d0b96171c40782dd06fa08dc6a78dcb136508de6df8c5a821b0154465880f0e5e0b7453e850d137a29044888987142e04342c38a2d1a1a279c11b8275075207646288d59060d08de4d28985129a243c52088cd155e2324428882311962f9c3978a3b0cfa1b343a38853046e138c51a86250c4615fc2c18bbf0f6a2a9c3c6888b0d720e9c0998d6f07ca0e123a3c70b0cbe119452c44e3919e21dc464885111961cbc42982370ace138c3128623026604c43a386048b0f04344d288cb17e20b7425f89bd067a33bc4f344bf95a233bc5f542378b0e12fa086ca17130a243c4de88cf10ee232442888cb17ce203c3fa872f05ba009408383491a3628ec5838a2d0cfa1b343f7857f0b721d0c64683050186043c0868233046e181427185110a4e344a646c1d508c214ec32880e50c4202cc571865e960f261c083804b160d2fae0758d0713cd2c1e5688a6d033617dc3428ccc8a1b29f402a88cb16a214344df834b0e3219e433f8d2b145d143602a88cb16a229f42aa8beb0e5e00941be8c5b11d226ec64689b70cf6295c583833b12e603f4286854907f2140c2fb4c8d991a1cbc67a8b06991b23a44af867908c218a45d18649052e1d0c3628cff00d5316e02a88cb16a20d2c38c867f0d0228ac33c8d2a97d726441a587190cf219fc695899e94fb01544658b511b7e26fc520832d86962faa0d0c0eb15a1015602a81a1144a26d419685c714460d2c62d89df07c229b453e8a1c98b7171c4808a1f0a86151c235810118e6248e17686598c721c522b5c2ed15790cb64bb89010e5e0df462b875d0eb2277c1ed86cb14421b3450f8a1d065a34e225fc12f0acd0eae2b384bf0ad50cb650e897712020df408383ab14d9068602a872f06fa19643ae875907b606845208911130e323451d86cd145a0cb44d2835d162e1432004c2dd16c6214418380cf001204cc24f856a865b0df43978c8d0eb228ec3668a2d146a18c44c389110d96041c1d5871505de0bb41968932875718c4491871505de0bb41d58932924718c42d2871505de0bb449984b30af6367c49141a1804a1e2439786590eb21d741ed8c5706fa06844d689bb0d9a26dc2aa899106ba23a428688e912be2c5a40bc1970af50cb623c854d065a19da1d5cc8708f217dc0cd85488343015439786590eba0f6c3ac8c5706fa0d2c2aa8c5b0d021b4c38c88a7115e2d8c43b8ae91a7a36fc6ed8c431bbe0eac0d089591bae25920d0c3e307ca0f6c6c387b30fbe06846b089dd133615fc40b4ddf8696377616e8dbc9ac333246b04ddb91ae24846eb892c9b7f16943f74c5b80aa) (ReplayFast.packedGroup 6 0x211c5218b4d128d255e6118604928f289c4a38b13118620042bf858f0fde28324a3c9c1108e290c1d682dd1166283413a8747135122ce1d68ddc908f289c1a5854f1b85204e0048025148a1e0c0048a271486204c40bc54f1419204e0048a43148a204c00489a913820d2c51f86810e32229c5b1891905ba00943f7874308c214ec06080d5060a0754328862d0c5e31ca409c009001a290a3e4c4611542358a101c1d5156d014e1508234801b1554513400980a600940068783144a26d44ba88ff127a1cbc5108203001228043e4875d16921d6c36a8813133a0ddc6a3872290270eb416e834904ea202c589882111860e1440081830b1234423e4ca01075a25d447f82dd119623244078b271046200439d83850706363c2c485950b2e1ac43cc87b5143e15163ec88030c561ae40ea8307018a14bc09b871100ee14960df8256801300242e3852506920cf46d2899c8a4b002429683ad0e5e0b745a384bf100222dc5938b05163a1d6c4ef8d47184112fe16e857f0ac214e41c280c11a91002629683ad12ea23fc49e872f05ba1d7446588c9101e2c9c41188010e76363c1c283830d621acc0ac85990f621ed402c8a1f177e04cc2b187c51006211c3158711037e095c3c6807b0c462874341864b03aa2b341a4800881e31ed440183ad05ba03c2196c3ad0e5e202c5898b0511861d64400873b0da616542cb86b519f108de35986fc8407003402983e11b3a277a02bcb490eb6075c0c182a70f21014e006872f00ae014c10189b10b1e200445b8b05065a1d6c11b89ba865b1cbc1f089ad13760cb42e389731a2d0cb63ac82378d961b344dc8817136d080e0298057046e26ec3978795124a239c4ae82dd065a1d745a4875b0b8e173c36a86cd0a86151c3de89b9136e11e407587ed0c621c5405d886703660bb410189ad064e299c5938818865b239c4ae83ad05ba232c464880f164e208c4008cad070a0e0c6c7857f0b221ec43cc87b50fce1f64401832d026e001c05481db060d0cb603b82570a7206dc4094237801a014c02b83ad0e5e0f844d6835f13760cb44c880ab046d0cb6029800d07c226b41af8057020e0cb42e385cb097e26ca196c9bb07c226b41af83ad0e5e08de11b8801116e2c143ac86cd11c226da11bc9bb07c226b41f183e507b62494473895d0e5e0df42bf85910b2616144d98237119223345938aaf0e761ad467c888b0f6a26e436988090c560b2c38a870305de0bb44ab86791a4508de4dd88e90eb21b2c36689b9136e18c438a82ef05da251c49b405380ae003402982370e5e1e541d682dd0a8a0cb42e385cf0b9a1f242c78801117a22dc5938bf1160a1d6c45985251bb20cf458e48b3806e00e449083271ba5149616e88b710420e0c1538385117a203c2ad807d0f66299440187d91b2e14946c2813703ae34a23e4c545065a171c397879513fe337419e8d651b5d0cb61d6872f05ba1d7446588c9119e203c593882310ee156c4008cad0e760e146c7832d0b22163c35887b10f8a281431586b903aa36ea35cc68f0c9515163978795075a0b742a2875d0d72163c13a87bf94c2200235cc3490d721cbc16e8dab0f2a23dc49a8da88a8b0d2435c82dd1b560eb446588c9101e2c9c411855b159a346c40083850706075c2c88b3c84eb0d245de423787c208dc2a283ad05ba0d2435c8275126a163c06488010e37298418146b98aa225b213ac72f05ba0d246d585cb075a09d440088bd116e203c4108acd0606346c38d42758e5e0b741a48dab0eae17342c8858f0bfa23dc13a8a06846f0f8411b85459b062bda1d4c6d30dae27944d18cef14550cb64b6858f14f908de1f083ad0e5e0b741a48237117a22dc4078b0506061d6406489db140e0d7c36688e1140508de39782dd069236ac1f183ad10021cec2c8858f0b0a23dc4b68935140e1ad467c87b50da6200c3ac88cb1192203c41180f1959a37146d14053801a015c1d687330e5e0b742a285c70b96014c50a80f114d2266c3918973168a277406083e1067a373c18140f18b9625c449c88fb0b9a173c39782dd069236ac6d483e10eae22cc6c389dd117a22fc1af880f155e32ec35c8d1b0d6635ba029c5cf0b960eb439782dd046e0cb43df8053067a36846b288bd116e203c5f8882106060c8c1c280a901e21f246e440538b9a173c2e585c7075a1cbc16e8dd91baa17ec40088bd116e203c4108b05070a0e0c3ad86d500fa1ecc40187d9075204dc029815504ae075c18343a9800e02a41d482568f7f172c2e3872f05ba242c4c089a31aea25cc19e8dad1b690cb62e685cf0b8e14b438b83e11bb23754196460385921ad437f455b804e00a4183432d87c6156a11bc5cf0b960eb439782dd069236ac19682371b4222f445b880f10420c0c5668d1b070a0e0c06181d7026e1f645678b050eb61b5412b423786921cbc16e8dab075a0f8411b85fb100222f445f88b7101e2abc4108ae706062b3468d81d70c061d5c1f185cf0b961cbc44587bf013232ec38142759b0e33e435c82c90d6a20445578700846f0f8439782dd069236ac08385cb0b8e0eb41af8c43125a25944b382370afe168c2d3880100d622f445b8275101e20841818acd0e37075c3df432d8e5e0b741a48dab020e172c2e38949121626046d485430a8e0f844f2835f0659151602b800d004a151438d8a6915ed)) (q (ReplayFast.packedGroup 6 0xb7418180c11506281c13a89a304520ea44f2422986960eb416e830104520eb41a582dd0606031413a872f0eb62d2456a8801117a2fc45ce4ad5869629a616e83ad116714c418148b18696171c4598b1311621c6433f8a6d145522ce1f089e506960eb416e8303018222cc50382750752268a459c34b11651fae4d283a9835e2d7202aca5d075a1cbc16e81a10bf20ea402a875d119623244078b51164e208c400873b075e0e0c1c286b10d661fac1a58349067a28d44d289e70c5606bc07e8b5d1616030450b83070b12075456a8a088fd7056416e83ad0ab61cbc566892b03aa075c4c28a35151a2efc315884d0ff6192c12b867914d101561ed83e100aa0cec1a583491222279c4d280fd06660cdc17682ef0a9211ac020405587c60eb439782dd15fa2b9c1818d1b0182015446588c916a22c9c411892b10021cec4c2857f015e1acc07885891b31015616e83ad15fa0c0c06083e307c20f9439787590d9a2ef44c287eb125601544538b271b812ef636686cb177a2c1c5164bbd8da61b3468d82dd15ce0f8c1f083ad0e5e1a0449588a7115a2c9c3d088010e7602bc35986f70f6233e40dac7ed006a06d25c2c58b0b1a33e202ac98512da24ac2c4805496d722dc41a85648fd72b340eb8d1b130a2dac4958205114e2e143f54ba9904e230a5c2c2dd075a0c0c5938823100202bc6b64afd875a1cbc16e880b1626208458288c311621d743ac88010e760ebc49586cb0da628d435886b3121e25344c2862b19f2056457e4b6b812a02644c28b1d8d0224ac57c8234911f04cc09780ce87531cbc51d894913020d2c58e8a0716d6202c5898b0511621d7462b87590e3219fc2a983a9111d2dae1a583ad0e5e0b74566830304ea03044d181af16ba27941f08c570453232c5f88b5119aa08a438c4b5d86ba349a58ec34b075a0b746de834b0e5e202c5898b0511621d6438c86cb0cfe2c745154b3d8cf2321252ec1a1044e297459e89be969b06bc30c4b3d8f0223a44af8b291371297611381a114ba2cf2562c62310a529763c38a5d158a28f2392c787035e0ddc30e84810e492d1e2cd8538958b1cbc5728add13d228bc1f0833d17e52976562878716ce1e1c56e85c714ba0ca45a388cb17e22d341f08cd503f224144554b4d8a7e1e1c57289e2968f14fc3c38ae513c622a459286cd17512b163c38ac4968b16d43a64b3d844e068459e87870e5e2b944f48d0d1a0114fe3c3853f0d761e743a44b3d8f0e1cbc56e832915ca2cf45948a291a1a278a59ec72f120a34344784227844e26fc0d089b90f0a23a44af8b28965b178c2ef8b9a959f026c04c8702921b1cbc1f188fd8daa1d6a460c6c51659161e29f8a1312122e8229fcb290c561aec01880330ca10ca61948b4689c700bc01988f90b5e14fa194c09f01460ca430f422789c6068446085c7121a089c4888987148229745678a34844f171c39781a1069624ac45388ad114a2c1447e82270b0e1d6a567cce519460f4462748fd869624ac45381a1167a0b742e3872f06fa23f429088530c422d1c5678031006635dc3284acf8342171c56748fd91fa2d145a3c09f0146187247eca5d001e23f42cf8b470aee06a40a54b4596522e845094b3d8f9225bc47c8b29140924362e38a3d13062434567ca5d11552b164868983165228ca460c4e30e5e06845628b3d159e229458287590d96230259ec1a1167a24444c38b44968f167c2eb8618968b2ca451a4a6980f6144c5344b3d8e5e0d2c49588a5160a1d6436586cd160e24144bd8a2916532b6c1e988aa963b118431486851746348c0e1866e958b1cbc51d8a3d06962b143ae88cb17e22d4438c86790cfe28ac3148b1d134611cc33981f119aa33bc4f24b1d8aa61f245034ac5921a260c1ed83e113ca2b144d181af06ba10bc1e88b11189e147430f4b078c52369a562cd030aa6281a48ac1af17dd138e0d084e31589015e1c2805707051f262d787ee89c71cbc3c28a41147a2b3c45388ad114a2c14113875b0d9a2c1c51742278b8e0f844f484e30eae2d8c69e8ab9155e1a041a5898b122624544c489510e5e0b745e28b07145e089c67c84bb146e1f242a98a0a8f9311843e4895300d5089e2e884e709de28643818665044e2c5c18280c914152c5e2cd87ee960f171c5364ac5958a232c5a88785159f290451e834b12552b1639787590d961e1451e88c18d9a28dc51786311b4d0686012881313ae26ac4e881a10b8e2302534c6d5058e29a255bc3af15422efc2c886b30e712a862c983b10e79230639785430a8e1194239846f08d6273433e86cd15421d6c4658be70cca07e44604aa187b60f844e1835f02060404471887b14fb0bb46e841a1902600944eb81a113550ebe1d787dd8d6a1cea0d0c72f14fa1d744658bf11b3a270c0d089cd03f21f7457b41a185c2238419d81a08fbb0cec1af87dc94fb0f84460cd9d1385009646087330f120092448c235046609f4166488f87c60f9444746db91221b6a460c813004a27543c188c094d32b143ad41a183420c8a460c81313aa272c4e988c114cf153c4e34a6183f233520f9c62503e619824a3c6310d761a1449348c19026274c4d5837d11820cec66c834f19e5230640989d7135600944e9872f13961fbc2d287431392307c2e58719114a2c143ac89d10d9a2734423c6851181204e00488131382) (q (ReplayFast.packedGroup 6 0x3c445e88b7101e20841c1838503061ef43f381bb02ab055466c41bb860206dc13b81da81e32494473895d0ac203c203cc3ad05ba232c464880f164e208c400873b075e0e0c1c286b302b21e643da85990f8e1fa42b18711037e076c1808307069a223a02bc3e1135a06cc4de80570b8e0f844d689bb00f205561a681ba80f3055403c41bb92e626420aac5c707c226b44b98553132101e61d682dd136201e44d8892511ce25741d6872f0bf2200439d83af0d6605542c680f1962e26ca02bc9bd07c226b44dd872f00ae0d344c880f1037622dc58287590d9a33bc4db41bb93220f844d688010b1226cc0dcc5d712e5043e0dc81da81e326f44dd8057069a0f8c1f2892512ba1cbc2fc80f1116e2c143ac86d30f3621842ac40f1936226f44dd8057069a264419d83e1135a0f6c47487d080af0f844d6892511ce25741d682dd00ae26c41968303018203241d4899080af0eb416e805700f322f44078b5106021c6452b81d50cf214544db4057924a239c4ae83ad0e5e0b74400873b075e1ac44dc862b00ae1d64465880f16a20c0438c81d50fb5015e35986d30dea33e438c8abb015d015652e81a100aa043c02b80f100f20cf415341b5875a1cbc16e8b271046200439d83af0ac20e1435981590b3101e611481b504620eb439782dd00f206ec0da8231058e202c13a42c79002165c39783af0b2a1ed440183ad0b120b744108b050f3e0e0c486877684eb06d4534880080f31cbc03c807500f617446c941b5846208a40da42318e2e0b74591831d046108a6397822912f208b63c38adc845319f43668611159d06d61d6872f05ba17e40da8229037722f445b880f17e220845828acd1a360e0c1c2890d03ae060c12b880300fa00dc19181ba84530eb439788011b66158425f8934836b1cbc2e88b49169e36ca078c10f00ae08a4163875707c60f8438b83ad0e5e0b742fc8231037606d421e88bd117e22dc4078aaf10422c1413a8d4d159a346c24d822d0d6633e42e880f089370f8c1f2872f09ce1ee442d855c887b0f842e388010afe16243c38b4d0f0e18640d4878709362b944f18b0b0c561f8c38a422984520b1e1f082a786920b1a114c10f07c60f841f280570e2e0eb416e85f9037606d41538229117a203c18180c1168e126c2e887b910b6155a163c43d058d126e0d989dc84530f8415381b5037608c42e383ad0e5e17e4400873b075e15fc359815502a608a221ec78716950b1e3c38d8c854f06cc4ed42298a72151c2a180b30e4a03920aac5990ba233e202bc10f054e2604485894902aa08a41d6872f05ba015c1d6872f10021cec2ca859715de1ada0aac229130225241d6872f05ba17e40aa8057917a22dc4078821160a2b3468d805682ab281c4c0890b075a1cbc40084bf1b65043e1d6872f05ba1e44087875d11962324466880f164e208c557855b10021cec1d78383070a1acc0ac843d02aa0b1a21ec72f00da01bc03881b50f0e343456e8ae0858f203c16e83ad159a075c0ac855b0bf21ed45468803109a095c03d86d5058e2c9433c83658a261c0a087c10f0f2108163118710821f043c0aac3490e5e1e1c697410f87c60f841f283ad0e5e0b740dd8231036a043c45e88b7101e208441a8b05159a0c0c68d875903ae1b4c53287fd04ae0e1c0aa80a9151a35b43c7858b1a2a126a0dac1b312c9043e39783ad0e761acc40083af07c208c40dd83e305ba06d467c87990f621ed436987c70fda200c3ac88cb119223343fa880f10462b3418180f103ae0d942c48793019e149c24e8711087a188c27982050df21bec0878234846306cc47741bb836624b20dac3e307c20f9439782dd015e0564408880b0f42208458283870eb21b3436986f70dea06ec12b88030ffe06d403e41bb83ae06ec1184791875a1cbc16e890b13020a9c3ae88c9164e208c400873b1b1e1e441c24229867a08a23c8c15909921ada153c3e1045327940d9c78715c9015652e81a100aa08a415385c703660d2419e87cd134906ce0d98229054e26144a6890f075a1cbc16e87eb0ba2174c2b088bd116e203c4108b05159a346c1c1890d03ae1e422b0c5d30ba20eb439782dd10020ebc2b0858b0b1a0e14546882714ca234448647eb84520a9c4c2894d121e0eb416e8a170fd622f445b880f0f3e0c0c50480c1168d1fae11482a7130a253448783ad0e5e0b742fc88010e7636cc35985970f3e202c1818275018226940d787eb0306061c1c2882516ba2fc460547eb875a1cbc16e8d931a3231c4486479f875a1cbc16e8821160a0e144868b49030634420d9c229054e171c1f089e703660d243cf41b384520a9c4c2894d121e0eb439782dd0fd6202c58988211186200439d83af0d6606cc50b85d1170906ce2bf83e113ce0f8c4c28911121e171c39788b10b2e2efc3fd8b0b0a8615d42bb8101088e04b401f83870366095a458cb1714111fae15383e113ce0eb416e830301822a0c50482750fd50a9e1d6872f05ba0d2c340892b114e22b44528b2716c6208c5578b0510021cec1d7855b0602243405786b10d66075c15383830eb61b3448f42a7815e0b741d6855b0e5e1d5c5678bbf01e21fec2b08c58845328ec1a58981121625241d6872f05ba17e4458822910162c4c4108b0511860e0c1c2875b10020a9c0c185611b2636ca114ca3b11620d2c1d689811292) (ReplayFast.packedGroup 6 0x1e4443d881312162444414c37516f91e46048802f0026004400780310fca0c5c44683690aaa21e2030c82910b60182208c31708220c62030c00f0022004c430889d10521e44478809100c22a84446890916261dfc56e802110f62adc38c88a7164e2b944328b2310c632fc49d872917b20e7a591c5eb10512c4e3c8876c95df20741924aa18efa1db2430c79110521de443048298f2223c4414876a9217004c008800f121520a6008800f002620a443d877d111a00844848ab70e32229c4528b2716c6208c53d8aa10ee52b9648080130022003c2a78801114215fc61a4aa1802600440078779113a1dfc48082db11be00b4011803107b60fd420c841b06420c8c47a81f1075a1cac4008aa104920e142c8858510ce05fc68c4829812200bc018831706322b742088770876f1e6441483b695bb02440178031062e107c18c4ab78cf200cc018867b174923a63958ab68fcb0244017803111d11e463f2808b011a02443c88adf0ddd1fae38c87e111491f963f587e4957707e41a28b39125529a61df839c923f02440178031079e0c62271c4e312012426048833b0682312c47648e986d60c5a413c3b9073902460488aba8f3f0ad416b439b8e5e0f9464b4091802600440078091113e00b4534891511c90e5e36985cd0eb1024604883970f0a2aea1cbc0130022003c048887d0d760c74048879f0e95024655d80130022003c44e891f10ca0244393872912322bbc4314091801e004c008889d123e219417588f105ca21ec413888d0682310c47c802115ba229458288a7164e2b9446f88d700461ce439d81610b2a16241d98a8d10c62bbc48c89090122171c3ac875d0daa1b4c1f48a648123003c0098011123e2194413888d15ca0b9443d82eb11e20d0456e88a7164e310c47c87390b12218c2bf85770aea051c25880910022004c0078827111a0084572891f10ca0b9443d82eb11e20d0456e88a7164e2c4c0d78b230e7215fc62188f90b12218c2bb839b072e229453d88e905b200bc016812b0246185c21380eb0a160c9435b81f10d960b0a589c00f002600445894b23801e004c008891f10ca0bac47882e510f6209c446834115ca2b744538b270e7215fc5348619035e2392577c3f50efe2b562ed876e923f2b5448f88bd16a22b7248fcad50e56247c480837d15ca004c008800f00c21ce439d857f075a30d447688f905c61624478886315de24643bf85db0ede15dc1ff814a95ab247c48080110026003c19d8827111a00bc0168ad5113e0b8c43d834d04512c4e43c8a69802600440078827111a00cc017855314d12bf610683f7066d23a638988e895df1c9c0098011001e2b744538b2715ca1ce42bf8c3511f2165439d8161114a29ec582882300420b6446f88d700460f846c78c57121a2d241918a8d030e2992572c713006600c45eb4add802600440078827111a1c4c474871895ab003c0088013104e2234017802d06760d1c114c22911c92aee48f890094d70f9c155875a923f004c008800f123d29a629d88a094bb09a43544927986a228248fc827111a242e2a788b291d319e462448d1833a065c1d048c38aa621e2459cc43114122c61fe876c904f1a3c41345578bc2155a447c7270d9a31aa430c76d10b717d42f983fd0121209e3898c48903707e440d4063806600b403188118926143424b47eb8dca24223f2c0910dc624223edc3f518651f463f088b68f9b13fc2bd479f8022003c1e783bf05e91e4636e89088eef1afc35e806a8e4b038418a46fb87aa0f5c03546f78e961d24325817517011bd61cf828b07491ade37e8b010e3118460f5864a8ac31c5405b82f10085156e202839c8ab307ac35f86bd06260c5c0b8806a887b00ec546843c8aaf2d042a1454594f61f8419183210c4603b40778a6a8a2b0da43e144f38be61b9c3b944e78efa2d2a25fc77f196112760c98104893718cc31a887c887b13bc196c18914c90b1e06182df06050a9e29c853b02ea2cda13ac6930092124a118c017003200fa114c1af025506fe2e88b7e83070b741d68d5a82ab14842b340f18166039203cc8a70e31015e0d08a5d00aa26ec02b892512ba0eb439782dd00f203c44de81550eba24343ad8b490d961b344dc89b7037e22f445b880f10420e0c1c2818300fa200c6b48acd03770cec470415591ce25741d682dd119623244078b271046200439d83af07060e142c485950b2e1ac43cc87b50a8a26e2078c079124a25741d6872f05ba03c40aa88bd116e203c4108b0507060e144868b49030629943f287fd037635a466c834d060e264406083a882ab171c49288e712ba0eb439782dd10020ebc2ca8597151a08a44078155116508a6397882511960e144868b49030629920dacabb060503c603c88e712ba0eb439782dd0eba232c464880f164e208c40083af070616242ca859713661ed43f481bb19b20d340dc899080f32494473895d075a1cbc16e85f900f226f407881b5119224343ad8b490d961b344dc89b7037e22f445b880f10420e0c1c2818300fa200c6b48acd06761e1c39041bf8c620eb4397873b0d621a0c49340f191ce25741d6872f05ba1d7446588c9101e2c9c41188010e760ebc1c1838502b21acc2cc87990f6a158c3e387e90e2206fc0ed8acd060e0444447407993622494473895d075a1cbc16e85f900f21d744868b490b8e)))) (q (q (ReplayFast.packedGroup 6 0x9ac3544cc9814625dc2a7879d183e25ba65fc209066132ee00d80e89947027c04e812a976f2f8c2598bb6993b0fd43b64c9785b60c92646c3fb1761321628786d30d6d316e00e80e498970ddc5ff4c4396a61d6a606c58f150922160518977010201fc04185c70b9633a4442857697d3028c4bb855519de256a442c4b300fe016c442801b04d6052a442c08100ba20cc0a4826c90ab256c1bc8b0d18e120d636a8702823323544c340a38232028c3f7896e8ebf1ac454943ab8b1a162c54643298de61aa208cc0a312de166c08c40a38756312c4c58c5b131e1c9c5f480a3013e0274040807f01060ca43c3898713061e7430b8c43122a171c674888512ce1624290875f106a215458287590d961b34583897a8ebf1c9c48e8093010201fc46e808306760da438c88e3114e229416d8b2710a22c1453d81870e7a08a42b287590ebe0ed468248358146027c04e812b025203042a08c0d0a650eae625898b18b6263c3938be90a5a028c04f809d010201fc0418595190a1ce445e88b716a22c1441a83290f0e261c4c1879d0c2e310c48a85c719d222144b3875d0a420eac38c8c5707b604b419d896b14e631c2642cc4b13161acc4c14c738b2e1cf2638c09f013a016c635c12b025202cc0744c618666338c19b4c5b8146027c3ce85e10c2d316636a83e71125314e1ad8c5e98a3079418c4c038db2224a5f4cc4b13162f8c051809f013a020403f808300be1e745f489870652185c3bd85c70bae263c4c18ce90e4e1624601868f12f61bcc24b86cd08aa1d6425a88c9164e1ce44bf86b10d4d313e0738318989b139427886fc98971e141944c49896615d252ac68714a9310e051809f0bae185a61dc3170166297261ac79d0a6d30ce0a483a298471c4c1ad8332984305242bd47098e120c023afc3e70daa1d7a60fc0e10a71306635e84590d4e14142254c0b87de2fcc0b28a7297e70d4c18a4beb866a21841994bd984d61ab25d0c317062605c45d04bc585ca0c4c5dec3c1078601aa5d2c2e70c5e0c5c189864b0c9e05c426d8ba1853201aa5cec6e50ee52e6e134839d05821aa25c7c2a111f9233e39c873d0d660ec45df48499092233a5c0c62f0ca114a626e817500d5149e29385289683083c3374b3987fe1dba458c6e911612cde4b38017002a006444f4b2d8c5a18bc44f47cd85ce0ba433846fb8f9a15da007c00f0df52ca60078b2c8463003c11848c1801e23023bbc00f0eed2c8e0078ca29627003c6764559801e156237bc00f0ded0a9e00782a68ac3003c2b04b11801e3622117c00f045d2b960078cea95bb003c5cd4ab7801e3392551c00f1995021e0078086810b003c042403f801e00fa49bc00f126d022600780888083003c0204043801e010a499c00f1265112600784489543003c6284a9b801e313a537c00f153529760078c4c9277003c5d048ab801e22aa493c00f1621247e0078aa280d7003c03546c1801e1b0248cc17502d20e82488c4cd0969242e0b98c190b792426144826c9143003c450490582d610c2480c16f036123e61a082db18a61c62196c4e50659228636586cd126621ba44dc8a10a9e226a472c51f091d19c60078c728a7f18c433b4031883229ba016c00f0f0a2ca2011c35b07de19c2009c35b066d00461fd84be801f004c008800f0062223429f855311ca008c016854f122a24023dfc7bf159923d631886e114b923c608183388123024410e48ed8f0a2f42048c2bf0121237e3c4842e91af188c3128792918715d4459c5070d4d21e637185ef0ee5218e1ae80fd167d218615e821c90b7327438c481386ba06bc21547e58352185a3eec3fb0ed91eae3158d9a8f231624394873c89c7163c40042278fce076a084c4ef0cbd024615b86a880c709a420383a480c307643d540338eba2d24438402380462444018c68f164a018a017c71b0e75008e0848091005e00c401188ed07720c62011c8f100c224640098011001e089c43384e3113a00cc0188023120a1a145d1402386821e4438c88a514f62c144568ab9114e2c9c39382db11be00cc00980110046003c01881f906420f9c43e862b0ca21ac439c873b00420ed41d986cd0d6e1d6433284c308791e4601980310cf219fc5d244e39aee00cc0188d80830f0fa419181870eb9089e0308919044e23c2114c3b30fb9089e0098011001e00843498341006600b40098011001e00c424b84930a1611cc43786cd0cf62e3c35b410980c223d4084822909c6239448c80130022003c446889d123e21ec29f854f120206bc017802d02560dcc113453f8022003c00988b289c7004c008800f111a227429f855509c514fe00780110026154c4464229801e00440098109113a08a4480853f0aa222ca29fc00f0022004c084889d0f0635ea114c011001e004c29f887c821323d403088f10f22042447682290fca2442114c8f100c2042411488ec9017165439c4229812200bc0098011001e00c418b8c4306d2230c47c410992321cbc1f082e111be235c01183ad04520424181880b101e2c1453d8821117a224c62b8b4906460aac1c28d8f10021cec0c387b9099205645df4109875a1cbc1f082e111be235c4098801177222f445b8bf1160a20841918b49070a029c084817f0f95204e0098011001e15fc2988926845300bc016833b067e08a23c8c06111ea004c008800f1202) (q (ReplayFast.packedGroup 6 0x344e1b08d1c9a2318b4317888c9a1b009400c8db69a171db44b383389a0f009455086c89a0b00940f586110c9e136c5d04d0393be07e450e4bbd804a2ef24b7c025066a19cc4b7866e98d331a437e4aff8a0215f457f85751a0305a45994cff93be153c4f34cb3833a32ca67ec2bf043533d601285ad0b6201aa679c5a30af533b66758a450e52286a675c7270e5a2862674ca3d0e4e28fa672c025002a00643384ce38d5a1a9c15d826c999315444cb4ca38d4e1aac31c82b904d9324601284610fde1924327895309ba0a5c0354c878c92194c24b862f009207ba642c08f04d212e2638c4fd088e12d262ec01f095e09ba56cc68d15b1315e080833898970bcc178887a986b1ba43b94b3383262cca60cc589150930560a083a29823177c11e4c07868e270a602c1af0c39300607f808497ff066405f4bed919222a25f4c3e105c20c9a5f1c0f30109298e3938a6297b706844e24bb1841a2ec25ecc20b049d1d8642988c90ec12f1e4e282e113852ede26784b6973f1f4439c4b6d8afa15d40b4814a966f01942e24b338172052a57ec0250ede25bc3b54ae1804a0054118415b82b628042c48a0e95bb03dc074812a957713d4265851e94bb03ec2a3498f841a0cc24c5c40b12fd261e2f989838dc61daa4bfc6e50ed925ee16086ee92ef009400b8019002a22724b7c1990f7525ae024825292cf0afc02d49638206151a02dc02500b5256e01285f5199e005c00a8b37008200fc19c405785ee015a02ac22500a9252e3a9895a80130bdc00444a18c6e1282376c2ef12951bae012816500d516fe375808f0dd916ee2dd80670b7d015e112805680ab1d4c02a495f8cfe2aea4adc2f700ad24ce3958d8e8f2b1cac3ca40098ea60022250c4a1183124764818ae0875f1cac1d749098a0e321a40dc72b10350cb604d832c837f1cb40df48dd8c6a324246ac72f18ad22163978c5c90b718e45ec48558dba14fa2adc35b15f91496175855a84f709ec292479d8c5a33f224ec2b7173d126e0e28908814702e424e40a18c62126a04fc49309ee125a04ec025002e005400c886e81272e4c041c025002a006400b8932810326f41088a2c80ff00945b6405b802e2b72012c025130e23544b780a312ee312c02d405f877e1d3202dcc01004b00944af869300b50096012805b80be028c4bb8be30c9211845f640258106020403f885511c60d2c112871701461a144c1897b125622945828093131e1bcc01286cd12d6016c4c583bf0f3a2a9c4bf405b97c6016c39386b112fe1e743ac86a9110a1a9a049c85b1306020c040807f10aa238c1a5868512f624ac4528a7b114e2d8c11287170142027c04e896312ce0dec0fc82db064a0c8407583db0126262c3bc8431074e338a049c9830106020403f885511c60d2c342897b014625dc49588a514f6216c4b1896705b607e41928321030a1d4c4568ab9114e2d8c5938679123a024c46e805b0d6a256c359882f157619943838623195a01645468841105a119c03d83ec92c70d744b1495b8106020403f885511c60b740518977075a20042a783030afe35644b7485b92c62154638879d0fdd2156051897710aa261c46a896f0aa22ccc4ad4855814625dc2aa8cc8906b006c0f28a5c90670bc438a40c381860c1238fcb8f1069017e4bf86b10d76017a126c2eb080a0cc2091c2e301fa0d5c19a411981fa0d7463040bb8036039202fc05b1315017600e814a80b7016c5f1871480b701744b780a312ee016c602402f8e560eb4017405b85b201744b780a312ee163c040807f0106016c05b82f301760ba4177896b11c6259c39583ad0e7e22f4407805f12b6032419f830280bf027c04e812280b71a3c051897700ba25bc2c7805f05ca25ac3958739116e2c14171896700b60204173821b17c6260c1b5871f0efa263c45486cb0d9a19bc4bd405f814625dc02e896f17fe0174672405b80ba25bc05189770b1e017c02d87330b8a028404e808100fe020c348885b049a238c419811906ea094c0ea8739117a203c42a82d901922ff4183833f075a259c175896a8233020c040807f0e4e1ca44c7897f19d212cc2f5857480bb017408c424d814202740ef81cd0499216e34880a1013a216a02ec0a312ee017460a48d98b9a2dfa02ec05d06e6236402e8bb703be20cc06a8ca2976f0174050809d06e630424b1c0a3182a25da46cc45b1869216e0f58bc690370eb439d45fd86f21c8a02ec95f00ba23544c386811305017646a898700ba25ec051897712be216c4b383450e3222b455c88a7164e020403f808310361cec39c857f0b0a33a44bf8be30e2a17f417982f10a5620ca40dcbe3010201fc04187290e56206c38a897f19d225ac23282f305e22364419485b97c6258c38a808100fe020c17582e312d6238c1a583ad10b5017646a898717d201724b1c72b12fe25ac164c2eb15bd017639982c9131e258c02e805f0dba1b24423496381022f8c38a89630d0a19ba4b1c1cd043517f64b58c07075a15ec5db8962859323544c3895f12ce0d1405189770e32229458288ad155e229c5938733123a028404f809311ba1d4c3938a8519321cec2c88593074e260c3c48c8518b2299454682c90e0a17f45ed4aef8cca0b6c577888896fb0de45be4ce586ee31c2671c3030182048a66ec7a7008a08d2664ccc912b5335607e8b769997) (ReplayFast.packedGroup 6 0x389c51c4dbd85ba36f26f9cddf1c61104663f8df2817b38b4719857907b602f42e3841118fe19e44e78a390eba232c5a88a351c361c62208c5790c8a11f422a86710a920ba405984109c6f0c6c0a5857a817b18f405e4e339be215e47198e3587ee3862719c63d0af202f2718c9f91486252c4e94e2d8af20ff431e8e2c9c5f353418c4e2d9be202f42f78e0e9c570a6c0354e2993f629144a589d49be302343d78df09c4f273c4a589f49c4b06844fe4ae995d223ca711ca0d1352154c52140bd8e2a15dc2ba80bd1c431ebc22180889c3f0b8c18b4e1d93d60d044eb4e1b8682278a70cc5e919c9385e2a3854315c2040423a80429c2b0b8c5ca4e1393da38462a789f09c1f0064706c01510f9382e0b38b329c1328e439789f4829702d40a54c7f98fe28da703c0b90146052c0954cc9999227c2702ca0b0a9e2892701c1e1053537ce6f988a49c030bc46e94dff946a37f64658b511bbd37b60ca8576948f15544d445799bda291c31786451baa37f400b8147033a15e43d7826b0d521a143794dfd85e20af46eec26503a537562038409002d30e66ea8ddc948f18f46f6847d0cf2191434286930d1e291c3d78da1002e06746d08c39002d37ee5d6872f13f537e64c88a7f132937d62a989969b430b0415c86a8948f0f6c52385750b8e06746d0801700fe1a9c15c81d305b20b9c176857b02ce1d3c2f58df51bee1d744658b511bbe26f44fc805513a537de4e08a4313ae0d2c4e08a31148629fc4f54df5975a37766ee8a449b87370c5064df3960a1d7451c4a47948e37c60ce81950af1291e00d8a469bdf0bb46f480e303c201aa0a5c16502951fe616e87f89a07340c4da4ded8bd237926f5c9270e9d37a66a68de786a60c4a6f2c47d0a85378e5128555134d37863a784150e91377e66c87189bbb1c9c51b472586d21c926edca431bb337145064dd78442074a6eac7271471142642d85bf0a11374e31a87149ba30efc3a74d5785b629fa450c8a10d9a028443747e1828205c41d145458a8a1f841f38d569b9f1ac439c4c15977a30526e5c19903260e926e4ca2f0b1228426e3c06700d20f626e2c54f144d370e2a785d7144d37061ee83df14c92d160f58367063522ae3c28b451155368e00b8da28df71bec3d7857a9b5b01ac6a68d5297b307745ec4da789b235326bac6dd0ee534ae38a82e705d2010a678c713062d333e0f3831a98af03ec5704ac78c521a1c33748dd825e33c23b3c5f50be6016a335c6291a5519a617782ed0ce111263148685192108c645388ad164e2abc65682291add085e33485f50be6085c3b387630462256c3898082846317d42f982310432112438982ed1b5619da224c2190672369c2a088dc84630bbc00a821918ad085e33485f30bea085c08082ef002a102c68542178cd217cc2fa866b0eda102c10b82310892020a335c6690bea1ba436e8ccf042e21f2334c66b0cd23702335c01b1b3619ac205840d048119ae6cd82ef0ee619ac62b46698cd21dcc6ba8ac71b561532334c40b081a1d9410b82410cd202243198dad065e19da334c2310cd137063b7876b081a35d43dd854a9b7b0eb440d8ba9070936ee176808495d72bac3a683d3118136de07e835d066d36d610683389b6714ec4a980e49b6303f44b98361199e36be106833694e31a342368a7084930b4c1244dad803211d46b64dab88f2010a6bac1031ae936a600c887c9b4f23c419c8c571aea36046d3803e91e310344784a558c5229526c9c47b07f20fdc6c94da788f219da6d2c3ef073d25be4b78c529b47005400c887e9b43141c0ce82c1002d366e080854c9b2f0fe403f82e306a60fdc57083349b27005c1204d8f8dc21b7c5704d8d8fce1ec26c4c5f5020619ac2a64d878966338a120c47908f600540214217842e18d400b86e7048119a668c80830cd215326c2c681136d263e1718355131d360e5ab806a9b0318d4319803e9af70a3c16b4d7999ea14e26bbc1e5062d35d637386e915c135ce0f68ba10ca135b6667854c9acb10143b94b6f96de18126b0c2e905ce21fa6afc2b105ad357648c82af05ad35661ae8b3e9aa7037418a4a9985c6048c07e8d1d15322e2c03f4d4f8b1215a26a6c3cd079601aa6a5c5770aea0504255806a9a930f1c5654271851609c26a3c6810d6d34f60ef864e970b1e0c589490d83ba0c4a1d5c731114e22945938b05121a0eac5c286d30ba21d625c2c3e5075e1cc45c287b9119d0eae4528b05121a229c59383af0e621d745a485d30f7229941d588ce9a73012c2474d3784ce005a698c4130ed2186a697c3bd077601aa695c685012534a63a78d2787920f1c0354afb84be0e72294c55f12862bea012c0250a512e860128ba0978b00945e24ba5804a2e92016c0250059003e012800e965300945944231804a08c2460c0251181161e01285868eef00943bb4b23804a2c8a589c0251625155e01285568ab300942ac46f7804a1bda153c025054d2c460128b1095cb00945724ab7804a2ada551c0251545005e0128016802b009400a4019804a0062667c025199d2a860128aa09537009454d4a6f804a29ba49dc025127522ae01288aa924f0094493491f804a247a025c02500951eee01287ba80d7009403546c1804a1b0268dc285076d3466012805b002a006400b80430ce9345e30485ba9a2b00942d385a300d5))) (q (ReplayFast.packedGroup 6 0xd2c3d648a191423ac237dc0b30df60524700887c9bbb140c2838676842b18d46ee8215002d3ae612f81d294c329845034eb784d60e9275ac63d0e293ace17283b90e4937766ee80169d631c9c3d64c4f85ca0ee428a8c4e9d5f02cc31e8a509d5b216c0448eab8d4e3a1c3794ea984320cc2728ce6d17d539361f08bf7115138ae36686649853359c37d87af17eb02340a54ad59d0e230c61440b38d1e02ca530ca3d0b1e288212ec57b021a2fd20a2c77b15a902ce33c863d0c8a0514530847d0d0a1a4c71580b31c6228ec5218a2d0d9a26f44fc891f09b20f546f489e7146a07e41f082e1115209744658e5117e208ec19340b38b3e16940598e119c82068470840b38b56247c2d284d907aa1f34726831306760da407380b30a9617a42f6856d002a3a1c752ce090b8e3a946e14a618d0a2982753c7cd0e2939363e68e2e94c338ac0a284d91c9a28b45218a3b0d9a27e432286790d2638c46a68de913ce0f8445488cb14c20cec74cc7cd0625393671581450c8a19e423e84610d2639342a185c70bae068471289af13e627dc4e286cd069639fa726c4d91c9a3792730c2e91119382e07c8ae0828b0514705874e9c6f19a438a4e0b88be249a243c05b15c20cda0a2ce0b028a38ac73086450cf21a143498a39082a28d42438e991bca171c2f48e7f0f5e0cec71b8cd8890f121c23e85d70c2e152c0d68b330aed3a8e45489e29cc3051471580bd0cf211f43428de51cc20cec7514ea5882a1eb2751c5c71472105473f8a349d4327dc4a589d09d3f02e401f4e6b93f627c42c789ec9c1705147054e679d061d62705c08d0f5e04320a2c6850289318e4a588a9138524fe06f8538828b18f40a288c38962230a0a2c0bd0c7a38ac7058e670d26318c3c4845f028a11f433c8de50b8e1c542a487e301ee00fc1738e691c4a38c466c86cb1cfd097612e82d1053506461a28e6a828b023404581450de624fc21881910aed390e69b8e42802700fc0208012916712c44594e9d85c60d541894e679c56191423e869308be37a46be8e668427084c0484e0b9c5611f474c85d70aee382c2a54e9b811a05142f685769d331184349845f1a9a39040d08e111c61318e23e8c629afb35f417682ef10ca252c43d4e97896217642ba4e438d52259c72186f29d2b0e1c749c383030204da140c70305021bf2434c38710d20e12738c72b1ce13a4646282ef06b624da747c5eb0edd24160b889049d1b0b844f34e8b895637aa0dac1b50e313a262eb85749d0f1a9c15d86ac9d0b0d041a689949d073a0436689e511aa27da740c9f311aa278273fcdfb0f5939f64f289d106820c0a73dc373024d051604586f3028939e604586f29b770bbc6dd41e783ce0c4a73bc81b139539d64ed8e738a9e277a738c3ad070d39be2a48e6d816619c2735c3e114fd39a631c8d370d5131066b38538828b04ec0a28c4100d5399e2a48715020218e401f4d678aea398c2bd4c419ace02125e3cc41178d39961998331007e084c5704e63832e052a730c5e90bda15243768ae114fa19c272fc71913c60d144dc4e5d944626942a88a089cb727ec1f089e89cb3062c21846b986d60c5205ec0bd0c7a191435c4e5784c61ab205ec4610179386661986709bf31c546fbc2f305e219c26f8ccd9139e28a44dc8d5713c531ae4f589d705b637da244c0a30a9511362a185e90733005c70c432b8bd6150a17cc2e51be102f605e832b09b2113433c863d091211f424386850d2638ac1cc85a100d60be420bcda104c61aa435684b10de50be62cf85a10afe0f6c61c8a5117ca28d451b8cd91bbe229c4528857164e2c144e7873d140a28e43ae85c7082e0be40d78c6a85f30be429985530e1e37e217cc2f9019237e66fc899e8733394c6d08e511cae12c435683990af9395e6d0854b1cab06645704e53946a1da650f854f14090cae05e8769065618f46d086851bca39462b686a70a0e1bca3b4c32b0c7a02f46f2856d0ed21a9a71ac9f91002274a6f9c34514fd350638a8c3705d2021220dc783127510465138d4114190cae22a832a881f1684035432b88c237940ce80bd0c8a18f426c86b908fa1a4c2f58411123e0cac207893b124e106c15c829a882306742e383db0cf239342088df31c6a0fdc727c5e9002d39362eb85c50f9a3922725c6cb0ced39260b98175063138ce0468e329c3f0d5470f4e47939e20044fa4b459a9a2d12722c2c10ed5105e20b84190c3937a61718de89c87074c0434e4193da28344a589c69c7f1de449d4c058efe301271cc199032a021417780be94c32fc45a8871913f226f45168a6113cd38ce047840e9c5717ac6f24e0d8032005c706432b8e2a0cac2a4438b954e0f1c1e4838b00d613343564df1977a0c626f6cc4919a72acc326c03f0086152a2bcc6890de502f605e863d1b4215e4326819d1c31193605e863d1b4215e4624847d1bda193401f854a8c9b193400a438d8582334c65140bd8af202f41c6845b11371bec0a4887c871b1a3c2bc8645017a0e346f88e210bae17a400c801511362232710cab31c4215d21c6c08f05720acc3d78c210af6021c1c6814108b238aa716c01509fe30826f0cc2110f902f66f080bc96cb290c70e8718882b28a43668a32817b38b43228e33017a1a4471c8df1081e023c3d7836b1c6e10545b24e3d8e7a38ee2c78a049c73) (q (ReplayFast.packedGroup 6 0x105e2df8c391472108c20a84170d92134426e85750b8e37fc75d441780d20eec149828d08420e7405e82f1028e11a410f8ec10586343210ac2eb1b490276216843103560dea010c0b30042027431586511c86085448f8aa7079201ac2558c211d5908563158295082e085455343c5916a1aa204eca39146a1a4c04e863f0c5e18b438980211ba2247c1e38b11078a19c43e1814908321bd21e2c415078a0f6c1f78df0878b1c4c6f08866813b1a4c01080b30ca202740f1891f1ba1027632883c5116a16fc0f78295084221f445a81ef052a1084234809d07e60fc400c442185e630ca1e2c3c503da247a04ec1ef052a0a3c45a839d0af20bac0a38ec2804302cc33c84210c5621bc04e80211c8621fc17981491c4222cc75584ab0df636840ce8da2813b02744598eab095615cc259888d05e6227437dc6fb177a0e7a44ecda1033a3432437c62b05e2216c1358dd7095612c435481e300d61bcc0a08da11d6d02767218e21111900862108e3b084218ac33c886f11663aac2b684b30df636840ce809d1c5a005c01086cd0d26238a37dc8b31d5612cc2b9856d09563adc37d88a090df108405986791b2a22b44378ab90e0e33a43938a2f0d9a19840f8862b1c863884756889d095612c4178826b1232074a6cac679084218ac0598e431c42365432681df17ca377a437c0b3084236544528b050c56390c7108ead10de12ac258826b1233078c3548d4b00d61bcc6d089189c430bcc0a48b2d156615f420b8da1095612c40358e21002921be0598e430112021c756886f00421bcc25586cd0d521d6c13188b507b6352c035840f048e05d40b788de9c8712cc22586a70a0a3aaa6ebc85b04d6074c25886a9057e1bca210c4211471355e34989c0884330e42108e431aae28d461c85c70c7e105433c87ad06761f0a6abcd5714692d865b0875a9aaf18fc31782e51d8a0cec5e280691aae375a762c4150cf21c644528b051bae1d6c1ed8b2c9c8729442104e3d9a2a14f26abc2e50292355c5594dfd88d6112a210c693084134462bb85750282129c0354421882a30e433c842308421c4c317886702922cb41d286f50b8e09bc75d82b711962d4451a87ad1bbe0cec198486790ce3442596c14915661bd41cf857d1a2a103c0ba84cf0b89219e317862d0e2618842b7802110de0104433833912be2cb2210c6790842171c61c8a35082a1eb4284c9cf069626e2210c679084602cc21081470ca222d42bc82f10749108e20a8c391bfa28d2210ceb50cf202cc76281ef05e222d41ce83a502ce01ac7218a35074e07bc0e188b50b7e142400b82c30846108471e4e439a2a14da71ecc39146e2f9433c8ddf114e2c9c39e8e3d1c853b1645a8415187216fc147829503c63b0451a4ec3843e0b0c00c4ec19bfa0e7417982eb043e0b0c75fcda908d311a40444eb581661942757c615084a185a284c517094611bc2844e438afe186450f4dfd87b61d6c1f78dfc8af322d42bc81ee9c030da46d648e38b8e005c4bb801511c61c9c70088669c770b9456f4e2183323882686c0151a1938860b980be881f16742074dd387661cf26cdcd9b1ba50b363dc8805059937962cd85369bc305241cf4b3780d22cda6ebc62d0c5e21f26e9c56f0a99355e2be84cf177a309c1d182b904dd21ee43d889f10de223443383451aad15e614a83a08adf18b4317803e888b00640a3857c8723105451c40b3816637921c7c9b103f2276a194c2f905ca0a242bc42159cae098c2b884b11ba61bd419483a081671a3c05940bd9a5e0e82059c0b3017a0e42059c453016502f60598445042a15b47438cd2816708542b780bd01663abc1c7891f1d6a374c758438f8b8e19e475a868505e60bc42f5838e9ba70bc412f83a499a717a42f680189917141c3784afb8bb2177400c48f593be163c4ed469f9c76287a31ec39d055e10b210ac455042915e65de839c8923386c4e743918bae394a132c10d11863a1c00c4215892202cc10a8265072215d42bb8e2111ea2b043d783931ba60a54047863d0d2215e21c8c0b304ca0854699857b07223ad22bccbe51bad099610a80b3017a099471088f505e22bea132cd33021a37841788264842b124405980bd19a6322c55985750aee352c560814707260a5410a87730d3e1c5210ac4b1016615e431c82151c8515e625880870af218f43544ebd984219c2645ccd30bd602f40598c8b092218f434188c306522b7a669c0b3017a312c66985eb017a02cc62584910c7a1a0c56a8573073e3ac617986709917216c2b98eb698970bc4645489b829219c2248cebd1136124475780b3017a19e431e86451186312c76084cd1a4e17ac37dcec10ae63adc46185c706520e94131826900d605c41c78ebf1c590e3e446887b10de008443f889d0df61b34758432985e60e3c043832898972a9c76185eb1143171c7558573073e0bcc625888d004221fc44e86fb11413b0e178826b194a074a760c57b07261ab275bc2f11d6d3afe0cd80be9d7b02cc44d8d4b04c62acc05e8ebd073a0bc43264ebd913602cc5608ade9c9f0824198824703a509961ce82651c9d3aee20a875891eb15d42bb84cd028201aa44dc0b3113618f4419489b913602ca37dc03f00820cec1a08337113d124605980bd0df6124447a8ebb05e209ac00b814707493aee37d8631016619c417987149c03) (ReplayFast.packedGroup 6 0x153c50e486586a60b8c237846b1b2e1bb473248258c6e231a3e0c553134d196e131806a887700ec01c8662884f154c4c943dd923e352a1e4c3b518e509ce277843b08cd0276080805788d6010a018c0691ae50086018809d082e24ec3c282730c561aec010865100ae196c7124273806228e202bc27307b900c604e84170062015c31586bb0ca20f24213865b83be07a4671891f1d15109e4fc802d07be06821e4c693082e027402b86bb0c56194401883c907bf0f3c1eec1ed123e2a9a1e4c02d0d7618ac45a86ad095637ac2d28e1084e70a5435d862b03ca003c2558ce280af015c04e827305c60d4c1e783130c860bbe0f6891f0e9d09ce34980311c4d015e51a869300ae00c404e84170cf209cc460864307ae0bbc4fa88a10e310bbe19d8933198509ce13983cf0e9d09ce2d4891f0b4a003c0f68b110ca21c4c316862f1c5e0c4c338833b084e02d414d8273011e12dc752857c80af00c434984150cf2377c4fa88a5160a015a018c09d00422304362864302820f2458882ef00622f12177c693013a008446085ab02821aec33c8a351146336420a8ddf115a2ae417787071372278c5fd8a2885df10545e087ac813b1a4c1ee82ef013a28c433c8a3910fa270452289fd0e5628fc5218955122e26344eb81a105ba0d2c1d681b5162e1c6472088a7019603145938b630e762004359852f158a1f021eec2ef148a02744fe84170cf20f7451c862b07be07ac1b386510ab21af43bb8d61168a12cc0b98d6687bf290c4eb8e1d16ca1d7c45343dd813a0bbc4fe89eb05c219e45218a450e5628fc5188955122e26344e083450e3229fc45383df07ba2c9c1d7865b0d9e1ee447488cf144e2c5c50686fb8b2e16545df465b946207e41a289fd05c219e465742ef882e196c37d882505de0b8c1aa855885df209432d835b0cb60bbc4e986fb0c5602744fc8a41082e21944648b27103638d4358857f1c862b5446184ab1d3634346d08a7d0dda24dc73248658cb6209437d862b063a0bbc5168a3b0d9a02746fd84170eb61d641ed85c70dda227c432892f1c9e004a44fc62b0966390c624888d8afa05a43bb48258cb61bec31582ef013a27e44a588c513a51bee1778a348cb71a4c17789e7145a28ec3668679013a27e445488cb17ce2fc44de81f917d219940758ae285df1a4c177455983d618ac2ac865085df0bbc412809d0cf2196c37d40f581ea00fa32dcdfb10fa22945828ebb0b8e10544568ab90cf228a4462865b1b351bee38c833b0df521f631588c4904b0bbc04e8dfb082e19e434988b30c56246441287190676330c526887d11922c9c44f89e913b6223467f489f882e19e45268719067618ac1a289bf1362153c4da888d8bae238c3e6888d0c861af45d0488d8c56194444f81ed03ca12c4671487d8cf21c64661833b111a3a0c3ab887d05c20d1454986cd136d223620b8a4d0abe22a43ad8759125a25944ed83e307ca2234270889f0c861af43bb8d4d1267037418d489f8c56390c3288eab0f9a07b42558dac904b37ec45988a5160a20945178a3d1a7627a2412c8a5160a227c74184f10eae209443ec9e50d9a2782412c6cb114a29ec58288a710462c9c1708933104a1ac43bb86bf150a054c43e8a930d9a1b544db8a03068a16540c3891c952726ec6f98a2a904b0b844528a7b114e208c5a8862b1c86194435486a7104a07b40f28255093612ac1d38389010e01ac09682e901ae02fc18a80eb06762bc244fc8a5160a22b455c8aaf114e2c9c454875b0eb226b449688ef12ca27944f083e30c0607cc44f8887150a1bf462683b1098633e244fc9e113ca2594477892d0c561ac43598e430ca207b40f28ce3113e12ac052806b02a61ec421e87930c46197a48cc9fb13e627dc4d789d90c761b344af87190e1a22b44528ab9160a29ec48c48b393ea228472f488d8a9e21c2177c09d1bf619e4459862b0d2638a454982ef111a0682177c6791bf61a4c750841713e626bc4e286cd069639fc2e389af138a0d2c38c88a7164e2a4c31582ee95273a845e38cd91bbe22b44528ab9160a29ec48c894b1b16318a48cc93112d227cc4d789d90d9a257c0fc8c59030e1d64311866509de2b5a432c2ed1d211d7e5b18b2710361d7c56642ef8e2a0bb4177886511c73124721857f1b9d22ce04e86931c4d228620a88a5160a3a8a44ec9c70682276a446c5d70a861c542358d7c890f02140438353090d21f60718e3c904b209446583830eb609545e5487b875a0b741c141f786960d3c4c9405383ee014a02bc8a9135a015c4e1486f95260c1237dc2e3118a18b4317863f1ca233c231dc9af068a276220bc64101650a361d68bb8813b008431d8643051a1af43bb841717ca02722dfcd2f0429105e0a082e5177a392464f83a2813b008414687770282054c35f86bd0d6219e4349809d121e25344c28a2d1476290c52089bd0d9a105c2bf840f150a298c51188bf0b9e2abc3018d6e813b05043588679013a105e697857b0d3a12cc05e83a308420f6c178887a813b15fc0ba85a7081e1e2420b8c6b07b6357404e44179bbe229c5938a851c090a36010863b17ca105c01086430c8218ec349828d0d92019c26884dd184214dc627428d87720b94146842308420fcc1f882211d723afa2b9c4150eb5105e01086410cf218ec3498be5082d108e1dd828d0739)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15bc41986709db7281476d8a1e954b040c57041058ce20414552465985e21962779c5430a8e3bcc2378ef69df3125424984d30a3d3bde0518bb78afa2edc2bb4ef58cbe28a21ccc5e90bda0e62647c5ab123e23046474ef38a86151c22380a30af92e3607e8b8c97370a545cd4eed9dda395a5fbcbf70eb51c6e38d873c9de312c42bd4d959ce2005c6ea8eb8984318ac17281e51b2921fe610887e9ddf0b945de8bc5062a07b406e806a97971af45e540b38ca202cc3254eed8ae20e82775c6f504dd38ee71d87489dd3102475c4e719ce20bcc0a480629d73051c75b808b0be23ae4222c4b3088939c637282691ce218dc25986ae9dcf1d743ac83db0d962a8a772c435056610ba771c72b0e5e2912670c72f05c23382730c1eb0d26193c5d28d0508aa3982770c31303da38026d7c3611b5d2aae555894a92ff0ff44bf4edf969e235276ec4d70a3d39ee16a81e912d5381e0d386189a9f117c03546578e0a195c38044e589e2139438048cf875e233a69cc0491cf50e2e35d838a981714846a743c38786302a5d7c78511562ebc4934d318dba1dec3b585db0c6217943b6819d00fe19dc0418b2d85721abc6d084d118e1233e39588ce91cb0524596403d807a2392307c60f1a710b3604c82cc8c7b0fc431e4bcf8326381a3b2c7651a61256e2f9895a80ab0bdc02a41fb8c4a07ea362cbcf0d893b161fc8ec4865301a41944c298a6a30a258fc72d163d2a661ab8a989a9f1ca46a7402f85ba00ba74dc5a7127d39c63728e9a8d3f179c34f43918caa0e4270ac2dd1ce11fe639587f897a718d45e94d0789ba341a605c2e31815161e3c285868aaf1dfc2ab4c2b8c5e30aa6fdc3531c2935de1738d7698bb023c62e4bdb8ea637ea488c4431221009614c80248fa30b742c7872b0fa220024b5c37312d52bbe35d8d7e83f71b440fd86608d9f1b3c53240a9815221a204ec547013a150a0b2c03f164a059419d835f06d60dd476e8ecb0a8e150c075846517b63b0471281a10d9a27644d781f90cfa2bba76ec03f1da93b6e2a889a084a72e940f58253049e0b4c1114e9d83d63a725d2c1e5174935860f58d050c9e11546b04ed99d0e126c3564ed78ef61c7276ac77d0e39059601f872281cf02d40b280e6962300fc38e46c596221b140074ecb834227ca01fc68f007d3b067508a3e9cf328f43668a449c7f023473c4e218c5e2ed2472c0430112239241ac2e7106931a663487389a03054c03546c58d8a3882631c33d13a500fe01f8c63146932062ba8d010af90a6e0f4829a98ff2f9c3324c638042318c0108ec1190131161fe83ff1a1930ae36381e30ca12f3e48f874315ff07b43284ae583d6387a01fc03f1c7e0082205c40b0ee5238e0b3806a81ff03fc570414b8ef22b9201fc021029600fc3bf8c448a0b1414280844b0111219e046808b0ddd1a7e3bf8b388297008401f877f0ed502e6311844e807f052c7658ed515fe25ec34986cb082e19e42a380b910ce1c5434f88a7007e28da34fce511b0e238a01fcc7f164e1a7c76b8c83007d02e605c8c2b0afa133c2bb414b9d963b5457f86ef0116105c0108bcf02953b5e39c86b10ca207947234aff9d9600842828afe9dab3b2c0108c638dca1b8c20b862b14fe151c38a8ae1032603fc01f857d038e1a5c328488d896631244468c628c7f1c4c31f83129da711bc195455986ce1562760c62b011e12c476886af04da074438a4c8199023b042a34ed1896222ea767c3fb0ee531163b782c1188a151c3dd8aff15c13b3662b85469d9708f4010877307fa0ffc764cae10a8d2f3e2d385a30a8e0cac599846b179d3b1e1ff8c809d8b0d6c6dd833092ef0ff41ff89769d870b542154ec187fa31145704dbd8e5636f275fc4dd0ae93ae62048ae301093ab6267857c9d4b005c6d4487b8e5621ea562c4b115891a7e34f8a369d47102c3b64c458bd6311274dc4071546021a0a5c577029614f2748c0b50a75099631b84b304c93a2e07b803e9d07193407b85469c7b098c71e8a8710fd39fe2a98a0c9acf359c29e4e659c9e267a728ce511332153c4ce4e5f8aa62812728c5550aa62802727c5531405390e55d851f09f61a9a6aacd55139538f613184209c7716a4693874a9c5b0adc0e582229c4f05240444e218b521d22701c0df168d37fe360874e9be328846f5c54f140d36966d28a06958b22ec5624de1949a36b46ebc4530f9924ee49d8a1c9b9f28842aa89a29b5b293460f8da70e49121e2a186ed08de11ac64f84868493081c1244bc986822f226d2c5531345365613581d282d705ac0b683149b0f320c3e64d7d8aa626a26b9c40f1b8935be17883a29abb0ae41cf4d4b84b60e7269cc1af1a7132fe00d80e6995f0d6c009cc9f0dda004a64fc2ed197d31ce17583ef113f34bc44f4c6b8e72206c7354c63803e18dc6c34c4f86e606bc21a4c378c6e12cc45d4c338956216a5ffc4ab02e601aa596c2f3165a2ffc00a4c15979612ac3564bcb85ca30540354bc182920bcc5968b35074a17b41348014954718e41788aa29743216c6258b45895634ba571c2f316592b5e61b864c95ab0b8c1a98330958b34546a54a9384c2380a53fc637096637f249dc555133d24be43189c492332eac33848e392e6377a463c55512b122ce2aa89969147003c3a748a19a9a10ba44fc39f073a050432d487d9406) (ReplayFast.packedGroup 6 0x5b609b838681cb17ac195816502da1a0c072416d865617ac00a816501161ba40438c35057a05b40478658865717ac19583fd0ee61b9451a43c1878215f2195c5eb094612dc04785eb0656151c23584ac896f12dc2a78e71143d17c650e867b144112de00a8e71140905b600e86330cee111c5b6411f8d763ad457740ff885a10cc6978d4d053205b41ec40e58116023c6ba86311781020e218811f085900fe2048772802b2c5c230803f14a600fc2f5801514fe2b5a01fc5eb096e00fc11e80ff0a8d00fe6d985eb0a6e12dc00a80830b4a168c07284d70a3e00fa26bc08d09622db2072c01501ca36547748832896f0054251c6e507fa1dca01fc03f0a76125c08b854688d31a4c69e44219d0a301c4c940b7816e19c200ac0150b36176c2ba84210f5e146c3bf86148843379400a43c18782150a00ac46100290be634286290ee9005629b80150bd6139c01f82f9157615c424683c189fa111c5db42f98bd615f474880150bd6139c5b688671d8d065643381950ee50bce1b98b8684bf07945c04015802a17ac12f845308ba0bcc68a853509460be40a481e10c990bce22e84530aea12dc2808bcc84bf005429b8d150b46097c17981490be1097e17283c104be2aa2179c01505ca14dc68a83c1007a2b242f5823d1b5100f62038d4a802b17ac00a84610a6e1694179803d14690bce17984611d9e0bac202871509ae1bbc5718f02807b17ac230853b007a11a40a480d50afa2aec27e848d091e1a4c025403d88c214ec06085eb0a6e168c68a84210f3a1ac44f189cf06820b6c42a862f0c5a00f242ac7750ca219e40ea8b0f0e3120ce00c803c8f3b17ac21084610a6e215417985a31a2a15fc77d8bcd007a1b2c377897b0c5a096c3ba86790d2602f46ef8571114e22b43ce8b271572119439c87071de911a62308e3b106611a2179c4610d0a0bca564c409028e1bd2562c9d511f227a2559c3fd0dca1dc2547cee91a1924160f68d6281cb1b8c2588c1301c923863bc8b129163095474a48558b4a28da3edc62f03c6192a378c8c100d61d3c14a864a8ceb0db46824659895a151a041c6dd1aea18c468a8ed10cb20ffc041465987fa30d231ace7713e117c606d84a285e718a477d86490eea1c546838d1105e601022f7c1a518351416697839c89cf17ac53644ad990212dc5db80671665028606d80a089470b9417c83c105120e8a226c713089503962f786e309622b142be86371c4d02263158c9080b71afc3254043803a007c17a8baa802b1df41b880891162113400c801500b6005c072804310a911362f78b7281cb1df404488b106e23832044c77d011217bc3ed8b10811302241b8877d09460052044c3710efa02242f787db0959022604483710efa128c752408981120dc43be86390c6e25fc226408986e21df438a808900360bc407280170bde12b63b5850116d903963be80890e2a0b9c00d84e707fa1db415a84ad120a0392044c77d01121c5405b84ad8e3a105c29d408986e214142f78089095a1f6c5b6450586e21df4282897f003219c2282c3710efa36a4251c3fd1d1d1136021844c86e31df42f88b3884df1b845a041458dc21aba043c087028a17c43ed4145810e17ac0a2424186e223820a2c145010e0594282826f1a4e0902137c165010e141400d8149156600542be86e70962128c564826e8a0b101c61a42418482005c0b28635010e1b9c5c94241810e0594050804104822f0461a801884831b9c23b866c828b021c0b28d310ef6176c0a28b73080e1412043c1650cb2383c31986350c62021c0a3819d1dd9021e0b2868902ca383c31886350c661c4c32c85e9010e010c12081490e3a2a3c3914087810e01fc3788674810f322c68c8675010e0adc3f84c8b99160aec75c4eed811602141798dd49c1f19642f68e0e96a71c9c5a987589c1f059432c86891dd6383c5a54eeb8a06141c3364ead894e15ea707c4791bf1375677583a491030adc15d866e884305244408ab284df2cdc2e2826f02ea1082440cead1101349e341816497832d2c03f87bb0cdd23966ae88e48de30b0437840418082010c3394ac18b52349c48f85ab0d82098c77646c38e2a0f7456086c30e9d2d2e33989670cd920962368455104914166ea8e0e89af140477d857d029238ec2824165820a175c0b284d70f0e2d2c0d98bc11de53c166ae842105e2021a781c62d0c5e021a75cc7f1010d38ee316862f01111fc617987f098ff0e9c621c7270eba2d3c4434bdb8e4e310a5e8c1ad02ed2bf631582630eee1ab23c0c72716c11dd632782970c911116045808d0889135e3c0859f17a238ec69384d70c29041608285eb02ca0cac2a3846f08d62bf43ba8bdb15c2101c5718efb0c992f6e0468ab108123ae44334105820a05942f485c708362bdc3a3868f06be0dac1ba8ec11d9638940d0804b0d9a2f6c73389af13b23be446581f90cfa119463f4f0186d61c8a2b7c0c9060d041632c85ed0bd215bc57b8efb0e8e1a3c082871d05e6052400a8a8f883e357232cc6590ade1d1c7794907920e25144be8a8e9dff1374364465988362f0477f85ed0ade19643a381049783150c2a3846f08d619643268e6d17820fc44724eff8bda17a45e083f100292ff619f8bfc8adf0fbc1af86ed167e15bc5f24efd88aa348a77dc62f106535766ae83a29def151c2a180f708d6)) (q (ReplayFast.packedGroup 6 0x27f416e89d68e9327d43988a128c2b185450646f78dee1d224c8c025086904b63948b2710a21cf42b383a7025a0e82211c4dd004a108a49bc33b19b226ac1a689911356328c07e8d1d0dda35641768c81126d0a1e175842b1a0e0a1c1ce4d0785d60b5c157839c99470fec1f789c1129626ba4c1c5e71731047e35d862b0f56047c4c146738ce619b23a6c2e7194511b63a6846d0e9530fe4c3898b187e005a321c6430eed2126424856497ab1a445ea4cfd8c5e07ba67bc0dd06ae0c524c1c9830e9d035e06b867099cb1b1c20645e78bca179a65ec6950625328e17282e919c6110c3384c9b885e10d415982d6991b095435545e78bce005a0e8cf051aba07447584c8b8336005a644c9110a021aa2640c46b14b12dae5b5873898cf1aa428086ac987b1aa435784d109691c8e1ad8b3e86ef0ddc3914c358dca2b8a617c5cb14c5108e1cf842302d201aa60dc0d90ce12ff616d8bfc980f30e475d46ef8dde28ba5eccd5f086506c60b581b0978709ac6b746d98db20f8c3ad4bc18c4633da1ffc3ff07fa005a234c46108d11f962f187e48c6718cc23c85430bbe294e2a48a530a852ede67a8d829747038c2d885388d8718a45ee894f0d852e4e7288e5c971311cc2a4854303362e1e342862916973bac5a54b3988e615242a1819b0c62363c5e146c38d862ce234bc63109a231c434b4b81889a0c4a5bac3f307392dce1f9801696db01ac2de82d5189d2d064d4834713d52ce61738dab0a912cde66b875883cf0d9c6638d4d03cd1a5e34b866c8a7f322429f4b2d941a162450d4b2b9412162450b4b1194822d4c5214675850e0b5a129c3571a3901061b680490d2607ac33a8ba504a62e8c174845500812c3e00a8b2c95c717d42f9801695c334546b34ad7806e00e464b892c855b1d64156875c95931a4c5bc4ac18c561aec3a486490def136437b4abb8e9a16d45914aa988e61a245368933999a3be2321c643126522163be870f92fe261c00b83ff1879052e2f0814a8b072dfc36b84ef0cc90e26387870b0cfe2fec3ab8df284f31aec315858284af0e24442827904ad005e00b8ce4951f14ec26c853894ef16b464d4a75941a163c5224a5585c63412529c54103362d2a361c2e305ce1f8c6d586c28ce733f4339498389b20c6472485350b7925ee595871891eb116c29e80250ca121fe132887e90f325c400a898c89d713ac24f48558e5227ac00a89dc89af253c7108a510ce2116c26b852a906728e400a8a12901701942e047f1997a29123ddc8f513d11e764658bf115e11bee2c48a048ddf33b45228e790eb11ba61068c8c89831c9c542873d0982055c68d46c38336150a0f3c1e700d51a864f58a3103f2325a34ac1ed00d50276317809c8cef1ddc51c415b82b628645128581141519363a58749078e2a6a269ce7b1a9d0e1e3148b7514aa0fe43dd424980d6230463340d381a619c2042c37300920e1c1284057810a0dcc024812705e6034c0d2805709a609242a5846b0c99134e02b80851711015e02480570d26333202bc08505e606940248373024e034c1248057010a1522124c1dd0492005a238c45100d511b626e85bc81e711bc079432f83563302042c693010903ce2f9854280430054010408581f6021433b80f308de2b82079c67705a625ac0ee80f708d615043264085810a0dcc02480dd022a2e9473680f308d6124a079ce6d08a2353403582d5065d02161b980490d1a2f6434a808515c211c433b849308aa39b2042c68d06e601245ec80f3033206940428cc108da037424a849309a63534761806a8d2b083c1698250865f01fc128842b065e088a03fc08f01160b4c128807f085519de1b980491982125424981ab09a63534667806a81870d3416f80c28cb318a434286488c2b148450d437986f22afa308c375157e05921b7c69506de35822f5c62b147111fe2428713009211fc69145db802a27ba086c1cd0e26315433786e10d2e043400b44e793f200bc4e944d78c561ddc32881ed03ca338c267806a895b045c2a5440b946a102c5d78a368817102c3b4417d8be2153c524417b82fa05ec191440b9b7e28da072c0151b8500fe3158610802b039400a85db007e260c01f840a881b07b4325440b802a176c658814b1d92066458543718dca102a072c371002a176c07284e7032a3b4c76443c18d66202a1b8c0150bb600fc0a5ce451961039600a85db078100fe3bf80158bd600540b2803f0dba30ba01fc01506e200543be801502ca03942f58b731c1900562f5814b0c2a00fc00a840d0a85005600a88790dc612c459a8a7709ae04fc59b85c51d7e328a206c4ad14460054504814b1482163c01f89f90e5603942f58d0d0cb2040c2068b7713a60eb416e8a5d134a0324235871b1b760cec1994659895a279c256803f13f20b840728d0d0c2a288c00a8a09029629042c7872b0bd6297431589a508d634ac4e983ad067e032438d414b8296185225bcd8911e100fe25680e50bd600fc30a84b7151d18562568a34807f12b407285eb007e28d225bc6e3179912b676985eb01ca3b2400a8a5d1ca1085e18e821689470ebc37d88ce888b072c10d43dd83f208d201fc3dd1a1a111420484a3007d0f7637183dd0ed5128e0a38eb70946021435087f089472b0436143dd896229d41ee874304c61aaa1c3c96b0386088a195c2e113e9) (q (ReplayFast.packedGroup 6 0x92e0ef869304951f0652b87190cfe26ea377c51b08de1232020c0410eee06b6230895280831aec31a8a411c0a1aec5058635148228f4517867b01461afc3bb86bd0c5606b4377877f19da291473c87c10eb6154c46589a716a21f8402087188f831aec50587c10d7639e451e867b0d7629140518ced0eee06b431587e11cb601043d685c71ded01064f48345068226fc02089d48fc32fbc07e8a991ab2012471446ef835a282c51e8a2f0cf61f8467688250aa6269c51787e11cf229140d68a3d0d6221f430c861f0b8e142c61286ee90fb0f6c012816902e610c42178b5d06e6396c16b82690179209673c8a45141628f433d86b10eb6154c46588cd134e2d4455787190dfa1bfc19d850b058a264411c47e1897e261c4bb46ed8efe262c4c1469b8092296a31ac829005d18466fb8ade832327244a589ee805f0bd40c886110d1e2bdc3a3871d083200ba2fec68f164900be34786bb0d6218ac57b871d083e1e1c0d0802f189617f456f402f805e27c2308c68f1da917f677e8df685eb1a3c04441d383ca074a159c77b0ede1db437285e684df253c48c41918d1e3c020bacdc9140505be21a82b3085d058e1ed842e8147028c31587150f9a043622a8a7e81b329d451340a3814618ac0b181910d7e05240b7826f1a2a1ddc3418715021a036417a40a382920054051817513e217f40d0417583221ddc74d80150292028c2fe8e2502ea155471845fd8d7e064468a8163029218ac34385fd021a077c10581d30d3a31022fec6bf029206440b78d150eee19c406cc0d90a7109be69689230ce1064605181910102397435886bb002a0524051808102c609bc2fe802f9c5218444fe8a0d135227044eb8349019200ba308ce410aa205d22fecabf02c509be4f889cb144a267450080c9037600ba040c19102c6052404080939086005471840818322058c35d86870c6a02042fe8a408103005404086111485020635886bb029200540a280a318d622dc5828687044a1954315882913f2209434d88d513ce02041378ec501251a6e2e38a5d04de024a31ac82913a5064605181491c26028c38b8b9302c6005405181a10d0e012458384730dbe3be20b1c0150d76028c0a486bf0eee1af40b181911be21c5c5c9887d1bb2381433d87170f120514358863507b61a6c1b98e108c6b1b343ad8b61119239ac593881b14ce18d234dc6b1035603fc21782c5074e223a0b1c015014605240b18a3f147627dc4e884e7905200220b1c0150d76028c0a486bf0eee058c74d81651412290452189f9145a288c71889d30d9a163c1d68b5317b62ee41b985c707b6279c3768d1d111a36dc0e6867082c71afc0b181919a2a1fba0b1c0150d76028c0a486bf0d6205945048a41148627e45168a231c62274c4d286cd0b1e03241d68b5317b62ee427385c707b6279c19d888d0025028e35f840f0eee3a242eb80a30aee12cc09fc13f0ce105167718bad13f5028e0a283950d7e103c0a487770d761ac42eb857702c6248c2eb8577002a38842a380a30a86185c2858483179e0cec1b98e291c621fbc5d68e411d8206444fe89d714620eb4017867b0a6225ea0c8cbc7032226bc4f986cd1a8d06464a589c3135606444e643958bae29b20bacd11132505be259845b15c1051635f840f0eee051409f8b30828b1afc207862b02de19c462484b315f605943418881028905be35f840f0c560594341810d0e2905260a48175010d05260a485d7002a05242e386bd0d621f840ba816f1476288c5218a09181a1c9c45b8b05002a290c3ae875907b61b3444f8a2d104a37da0b7c1750fc200540a485c70eee1ac4315816f072a310c6e1439582820e9c34d819d072a3bc400b8b4303a10e560ce83a7072a357459a43958ada37dc1ca86af0582334a0b7c777029205041ed816f0d370e9c1d0839f1bee09a4669416f8c561af43bb86bf179605242e386bb002a1e243f0817502de1ac434d88bd16a22394540469b8e76221c3a08a750d35239631586bd0eee1afc5e581490b8e1aec00a87890fc205d40b786b111ca305438c854f0be130561a08c7319fd23962e380e50e4e221c45b8b050eb21b2c583416f828200543588a07141a1c9c4728c1507b605bc44388b7160a1d6436586af04d228041ed8555133234bc0c681ab05ae10c20b7c141074e0e84134818d0af60b5c0b78430982b005450687270eba232c5a88c73031a377c34089b091cb1ac4259869d1bee0e941d183db18fd05d63bb81410d7e05d23f0c6bb0eee050435f8a251482153c50581759a2a15ec259869d1bee0e8c3f082a682931ddc0a08149178605d42bb41498eee050458a8df70d7e1aec6f681490ce200940b988e497971ddc0a086bf17961a742be877702821af45de82e51aba32cc59acb35002d2f2e3158bcb182905266f684b10afa05a40a4806b094219c2698c3691ddd34ae0d786168127005c36f809299d31374217842d02de0a4c03541cf8e260cd40e78bea85670acc6bd4c2f947a1ca4674801514292dee2c28c2e81ef03dc6c0490196f60c02345c7870d150ba638982e705d1063e21a842d031e24025d3c479174d31b66368a369a4f0af41104d198bc21daa55fc375157d34464a589968ce71b8c372801685d30b8c1748dab0ce534362d9892698c3005c07c83f918c1341e4d98521136102fe05f86709947) (ReplayFast.packedGroup 6 0x4143624087802a021c33b41e3802a31fa043c629002a103c0f68c728103005404089a903c6021c2d283750ced021e00a89d713d60b6c04089a903c618a420b857f141a0324043891f0b56041446083d1083630ac3ba8a3916b6065c7124087802a291433b80871551078e00a859b03c6290c345809283c7005473f4081802a0de40498a43138218a451f868116ca229c59380810cee389448f85ab020a23041e88c2b1539020600a857f081e167c2cd8a4506d60eec51c808103c602ca63fc6b1014630e439c48439bee0e8a1bcc015108616942cd83790ced210e00a8843148628343438e7b1ae52c3634880208adf04144608652882f105c00a8c7e882f005458689d718a615fc64380b303d2247c68a8a450ade105c521456f802a283405981d513ae059404382f519460eb41b588bd101e15bc1bc89a8990f00542f54c53812627041a58a42961b00546298a43161a024a629c0150e2e314c0f6891f081e19da629c33b002a314c189871318e731fc0594c538e2e009405986290042369c3294417802a0bdc1a68e1d13521c5c0dc80150ced041600a859f0b4a289c50684170c5204146a14417882e2afe48f86c70fb600542cf80b3191e339414a8e25153b065c51c4847828e2a723f8c3b50b261d0233bca43147e289c33b86b1147218ac6ed8847159228c44e087f116a2295c2aa834b135237844eb47f18c561ac45bc8c490fe211843288ac9148a22f429b89530b8201a42678abf03ca227a55fc36b10b607ba44fca4d0a6e14ec4a9804b01b601ac2358abe902f0fc474384ab113d078e0f181968cef290c513881718a6291451f8a2718e6286c65088bd16a214dc4a985c10cee01a45218a27108e28c452b8555135214dc52684d513ae321c1a58d568cef019c33b4c7398fe314c6248c7298ff028c51c4c738bd61922580cb010e0931ae32487750d91314e5218a2708c2205a624c685004113be23384e909de159254bc7e903b51d3638982d9152d1d1e7548e0b06651c764e0809313fa275c718834b0f7d1ae606a853a86d71c744fe422d803e18e4200402f97f21e1c01787471db500be017836b02ca021c11682f486d73124017c62b0d1e0dac5d2802f0c9619240f6845f08aa1d346a686b900d53126347802f08212d3e5a78c18882318ac20845fd8a3a117c24b44118c9622d43248c890d5903663158aef0d763b64324891108be1154047849b0801024e3478a3901261e0c56040938d1e28e43158c490c960754324845508be17f427b89c1148a036420889d7116a024c4d483490f7e0bd40438400812728e427b868f0c56192422a845f01261002208ca390c561a3c624864908aa117c32587cd03da38042fe84f7082131260178a3895f71aec5bc4abf89aa123a55ac87f1cae3452153c0e1054d2aa617a814515511ae606b86b895530eb438d471d9002275a201c0d50a71100635486ad0a0212d2120c39d0806100400b40938e2e05940438241157e024a27bc74706eb2bdc1b58375009613da1bbc68f06ee1c743be8a38826b1f6409a856886ef1a3c1bb8aa90bfa287a554c5f9082a20a45544391872228c253fce79145d1a0e3418cfa87ab0f546ae85770af613fc00b43d5828e2ad216bc0fd12c625cc2ad85df002d0a461fd835d035e260c217829105ae1e7c7514317879e05bc18942a7854607b4153853b1bae0c52151c31707aa0c6a067c6fd0e0a09f41518a8a8153033c00380a889ef11843478497092613dc57d48f58e5a1b4c2e887ac87ab1c4c47a87cc86332a841ea83188a6b18bc53f43198b722a8446081ed0a6a0c6438987cd1887116c3284535954207b42dc88c10a6a19446158a7e984b16146e94c158bc21862603cad101f62a465c3854290cf2a44332477b98b602ec73746fb8b122772368c6fb14251b3e3188df88d1316343d842b38da21b3a11ec2c11ca9052e2f0823d16323b5c344877b180e0acc0a580168567219c0cc82b2980f1dec68c44078eda1dac20385e6845b08b40d04bef9b3e14ea5e5cae3047a3b324b1c5e312c52eb606a8126975316346554b8d99ea2d325bfc5df14d92d862ef85e3002d03de2a4854301f603dc5a543f987ee0fe400b4b5d9b2e094a36bc5e70ee105360a681930035053674f8193029904265bf86d702112d6e343802096870d0416d8186961f0b6c1a083b5192625ea554c04b15510bd63478b2505ea27b43a38cc895f7118476e851f16f2194c0348cfc89af2e8c4fa862b09ad0bd617a89f495c31b947344a8194aa2b945d28a7f8c5a036a32ec70d0cba0c9253ac2650cd22b7a4c1c1af06ba10ca3a4c5db005a260c3a445db93f6051400a89428b9317342e485db13f929c60918973041a2ca252dc5e301f62d6a500c5130e0126462e385411c961d621c3c687070e314a4c1c0151c110b7e16f80c5060925de67a8536929f206c5d4887a889f113c29949238efe08e248ccbb70fb60352472c52b01a922363a98c0690ff005443f4197802a38f20cac197032921f600a8eaa904b1b9458746d98e5e1b62176c2ed1719074e17381d28ce30b8c67b425385c6094a0a1ca710cd1036e06d8670827b04f43384101828619c2074c1010ce10346068867081ab035433840b5816a19c2052c0a50ce1007600e80e8829b00740a64151803a054200dc01b02991f864d985891361)))) (q (q (ReplayFast.packedGroup 6 0x25244d180550162154c593881b0e560eb439e84c9015e0a0c014818316c60b741a680c70aaa1662088c72b05ba060c0578029164e0eb439e881b0992052c42982830f6a200c2fc882316c60c0c29785990162158c0018868816302bc593881b05061cac1d6873d099200a40c182c70d1102be05483ad16c62bcc0498a3b069a268c1a089e505ba0c1c593872b0e661cf42bf80c10a720ea453040a98306208c5b18b270e560eb416e881b0e7a08a426480b10a5a02bc2c6813715e60c1c01387990f6a1f1c4018111015104de0578823164e0eb4117872b04521cf440d84c90306163401487b510060a942b187e9016215fc5b182dd10a6043c112805518a6356a057c0b10a5a2c9c39583ad045e1cf440d84c90452060c5b182f7026e09ec0148159044a0d2c0d080af0bf216620acc13704f62c9c39583ad0e7a08a44118158826f0df417b8b27012608bc40d86b10e560eb439e857f016214b45b182dd142e38c45ad84171b3102c6593818301260604487822f1412128c3fd87d30e560f245218529075a1cf440d882316c60b7402a80b1060e14bc062813710a605b41c241818a522c9c117872b04520eb439e882304f606cc506805502b302c40ac8e15054a06dc11387fe816300a4593881b0e560eb439e84c90452060c41182dd0f321ed40a587d90fd2200c42981db054a02c40c041b384f600a4593881b0e560eb439e84c90452060c4118b6305ba0f2425187b50fa61fec3f482a5026e0c0c1a581db000e06060db8e92826f2c9c39583c9075a1cf440d882305ba14bc0628853026e06040d9427b964e1cac1d6822f0e7a15fc40d84c90d6208a40c1882316c60b7417b8af3060e0cec1a5834d004e057c49b87990f6a1ec43ec87c7100602a429780c510a606cc1ed816d12aa28e450d8e1d04ca19a462f88d7146105b61f183e504f605b20d9c87b0ff206cc13d4529964e1cac1d68093045e1cf440d84c90452060c4118b6305ba157c3c8858d1656283447b89350f321ed43d887c7100601541638af3060e0d3405442c7964e1cac1d6873d0b1a206c264818310460b7416385288adf28543c88a06854b1cac1d682dd070a38541528d688a53052c42944e78bc21dfc273422f8126106c117877f0bc228d4273cab30a51106e11784e7083614a63bf89870d3e005a20dc22f16c60eb416e872b164e106c18180c1002a14a2273cb63075a0b743958b27045e106c18180c1002a139c294c73d0afe14e436844e7845e1dfc4bf441b8efe0bdc19d834b069a24dc39e841b0bce0ff41698433035e26844c58e84883715fc3bf8b99169a3a12163c5630a4e06dc70a422f875a2c9c395873d045e1ccc00a815b18ca18ac230875e845f0eb41be8b27058e14a4395873d002a024c668873302b615fc19d8341069a277c117899c858f1ccc00a8b270e560eb439e815b012633442bf82c706760d041a689dd133608be1fd822e858f2c9c3958015141e32b447d8733075a1cf40ad852d10361324358818310462d8c16e8acd06060a0c3da87b1177e200c3e287d3142602a431582c70ebe118c22d88b108010de63558255181e0e0a0a5c2831b1a043a049cb63075a0b741bc8829012630c419d83030182052c00a8b270e561ccc39e857f0a72056a1bcc4e70f0e2aaa0ddc79d11a906ce03b81368307060c4c28b27036625940c1898516c62c9c1d6837d10361ac44be862b03762b340ea864b01661a444b8894b0a5226340a5897483770cf419f895d16fa25620d9c72b075a0df40d989750a52206c39e89710d6215fc53a897c83071c5c0dd896d16c62c9c39583ad05ba0df41bc897110f2206c39e86b10afe060c0048b5b0a72105e060830703aa02cc329862b1851060e593872b075a0de439e857f10361ac40dd896d12e21c5c0c1834b069a25744ac8b5b0a56380c48c8b4683072c9c39583ad0e7a15fc0c1437994f215fc2c2897503060d2c1a0834d12ba25941b7c2d712b1060e0dd896d16c6060a0ddcb2710022d8c2c4897110f20dbc4c281bb019225645be894a837705941d682dd03760c0a1bac82912b90dbe2c489710b1e25d45b183ad05ba154c4ac836f0a5e0de21b7c36f05ba0eb42c4855312b225c42c789750afe2d8c1ba80c506f30c0c1a081b912c90dd639582dd10a62c9c40d897100de01b4026882306ea1f5c3ff813704f638521bac72b05ba214c4ae86b11236236c0278b63075a1f9c0878af3068225941ba87930c4a25f44bc82650cd20e1a1bac4370c4619a41c3897886df162402a887886d71e14589436380d201942e1429585c6048c4308d1c83c720a4049410588a6316c29d40879756036a040c0150102021c1b18092810f021c00a86770b36020400a81b91c45021e04080150b3e021c0f1862917be1a1c5f28e24810f041448f8c2b0b56167c00a856f157e07b40f48289052a1c4c3168e191c49020600a89eb010228c40f18087148a167c48f85ab020a30ac2b78abf02ca07b40f487130c5a290c4eb89c105b637cc71283db11361bd20f1c01500422c340494087802a17ac00a80811462021c0b28015147e1ccc20b857f148619dc52b840f114e07a459381e30165021e00a8a3f0e66105c2bf80931382290c33b892b081e229c59381e3147202cc3ed81d503da0a540cb871c810318a400a808106d6021c1b7809286d7) (q (ReplayFast.packedGroup 6 0x4f609e806a82db35e406f8bb681b305b433480d9190225642a9896d038b114c0d9c953020905b602d895d06b606cc4ba816d00b625741998331193e040c1068b291c2d05b6027805100da01bc038804d01660f6c1f783fb12d22634397816d123a06de584898082db0fe4059805b12ba026404d8211130205b438c88ad155e2b3c38286cb0d6225f4318853e8367016c4ae88c7030703f4689854912e6140c1fc418186aa1a4c54040d980b6257406c89590aaa25d44b18c11002e0fe44c740c783d60252059c0c712ea0cec02d895d016625841a6834112b225942a7896d01fa0bb452c804908d62eb2059c0c7016505b602d895d0cf625e40acc143070d04fe3498a54818f016c4ae80c712ca0d041a3896100ae2562063c05b12ba04fc1b7805b12ba0d342a9896112da2d64063413f80b62574235896314b2150c4ac85df069a005c1fc898f12c1024e295866880b705644c2805b069e25641a28965069603644b0405b812601b4037804f00e20134028805b123a05644c2867f044a26043668acf112e2d443e0409585c60f3c6f3409393022634036806f009e01c4026805100b624740ac89850cfe026404d8093131202544b0834b02da01e452b81f103f225a44be88ad0c56259420282eb155e1c0c38283390d961ac435486a71aca09a427f8c8a812b05644c2898d016605644c282250efe02541a2834f12ca0a444ac409582b22614036806f009e01c4026805100b6247433f8099012a295c4be88ad0dda1e840c14093809e0144036806f00e201340c0898d00da01bc0278071009a014402d891d02b2261433f8099013625d43bc809312c20d2c52b88ad155e1e84381813f0d961f744b2409382b2024c4c241978b963aea0c0c02d120d05660c087f515ee05644b0806d00de013c038804d00a2016c48e89810cfa026404a833b06b2060e11a81f912c906064c0806d00de013c038804d00a2016c48e867d0132026c44b870306ee1b34442898c82b32604347806d00de013c038804d00a2016c48e867d02b207540c088970fea04fc6ce89648303260404c809b0e0a1c0c3588d7f06ed05664c0868f05ee01b4037804f00e20134028805b123a19f41128099013605643fa88970e0a1c0c35883770d9a263400a841082b32d546b8413f80da01bc0278071009a014402d891d0132025419e83dc80b701c4037806d00a20134027805b120d03660498a9912e9016e342805b1e02261405986310c6611cc5368d41169502ce4ba80938a9e15544b68de112b1016e04986850c62016c059898501b2192c09f828b0eee19bc1de849c816726044b086850c6202ca02dc98112c21a14318805b01b22614059c34b0d0224ac0b688ad03e22abc059866e81b3260404980d913121a1431880990136056432586cb0d62028c4b88701112a2c9c6508b2512e905b604c809506962c720acc0930d0a18c432580a30d2e1aba02dc6850c6204fc02d866e827f024c34286311971016e31886851102024c11281cb0436016c1318215027e1b7c34c89670ca6040409c8470827f18c4336813f0eee04f409c8477002d04fe32986a70882133444d8c7080b7072c02d826c812726044b08225116a05640ea80d913121a143188099013604fc4c28d230d0634840e386b10cde315436586dd0dc2078c00b8701112a2c9c049888712d20e9c5ba41598c8e03644c48631044a05b400a8055150e37e40ac416d8c621aa435686df122105664a58968827f0d2c340813f125503663428aef158207543c1898513021a0406c896106961c6409fcaf91ae103660168975079e2a9c18c854f12d9035e57783df01b102ce3658ace81032e3c165405583c6290c051808104ca015431c80b31352035c2aa8a270a7239b458540d7816626a40f18e7f148502ce0f18a4300aa18e406b80a3010209942018a0d1d1631f46e2405581ae028c02a81df0165015605180b30102028c02a80d704ca1ccc0f18ed9095619dc0f4806b027e2cc206bc0a3010201544fe873303c6290c4e08a3f0cee1a0403c89d702da008406b862b02b1035e31581e3148601544fe89c1147e1a0403c89d702da028c04087330cee38fc74b887d0956353437982bb12ce008413281d3026e035a0b6c1e3148601544fe89c1147e1a0403c89d70c62028c04082651d4d056635384ab1a9a1aa4132864b026e071406bc06b01ae04fc5e841378c56103203cc00b069601e2088c0db0a7103961718bf2818f1f340f3405581460152057cd1501c9015602a82f10c722e8442d881707e612c46d14055815e28340f18a431b8a0444063840f1bee226c02a8b4507a904461dd8196818f18dc25982651cae103a058c3670f8502be05786370c72226c058805519e634546978196816318dc31c889b0e261a942558d2f074502be0578817016212ac2588d2f108e005a058c85b156902be6fb82f109662ad202ac85b10fd002e11780a9147e002c04980a91475002e593872b075a031c05780a916c60b7417b894900aa02c450a800b144204dc1e4811105fe06e473e4137815228841be822f05ee3b04593881b0e560eb439e84c9015e0a0c014818316c60b742cc815f05ae39f2005c0a900aa25240588b2710361cac1d6873d099202bc141802903060b742718cad0f62052c42987e70506076c003800b0f6d031e05480931476) (ReplayFast.packedGroup 6 0x12e46358481089906e61b481af045e1c5c28e8baf0f9a11540558057137e26ec6a6850b09ce06e44e0422f8f9a115438986510c920c3c245812a83730b944d7872b0e261ac432182e9192226dc3f0867b0d9a31a2055c713189219240518c6a8077015c1b48dad1362153c4da81af015600ec2eb81b88077015c6d689b10a9e26d40d780ab06d200ec0dcc617034f14746a68ee0830700fc4df87291376239c46588c910b22c9c428873d0e720f042b38565050a055c26087b119c204cc3e28837087e0334227403b80ae26cc4d68dad1362153c4da81af015605944e08039137e171c01d80571b5a26c42a789b5007226fc0d780ab137605944e089b31a0e1f842e385e30bbe005c0c1836908560ad415789b9002e060c39489ad034e1ac460c8a63116e1b3458289b711aa18c4528863a834f1fcc35589af0932212446a41838e520f6c16082b90eba232459388510e7215944dc86b109321aaa03ac1af06d2186403a82390bbe147400b8d4d1dc905963bf8c148157015c6d689b10a9e26d401c81af06d202ac4e0801515a61dfc1b1851d1a9a326a055c05706d236b44d8854f136a02ac2ce840f1a9a07b418940ab80ae26b46d689b10a9e26d401c89bf06d226cc1b180ab137218ac18983151c02079426c84cf1bfa034a055c7270afe0e9c6a683b9004a1e4426789af116e0b841f08bb910420e0c3658c8d137100ee1d383b90f223b7c4d74039835e015c1b48785062d00de1be89b90c5a1af42548ed8800300045c48940806b178453640038d1a11cc07b40018006000454f8003000200e401d80370c42251431a80350cca1b2c055818312a902ae3b6876b1b422b8a01bc43b006b222440e87a30006000401c8035006e02ac4948bd5124a059411981d516d224b419282e1102a0bd20b2c00116ce000a055c889103a000c000872106760d7c56b4003929a000c4aa89490cf6059405589210e320d1c2aa892d002224f2055c00312aa252433d8165015624943e0834b068a24a466a892c82cb000401c8037007622b44528ab914f6198c33289450e1a1b2c61f876d125a0f6c19340ab800625544a4867b000200e401d8049015622b455c86630cca251431086cb130e1a4c3b5876d1a323be44128ae28157000c4aa80ab125a03f42a3855b15c502ae38c834100ae24a2001c003125a252413d8341068a0d1c494892500ae2482039c36105d9000e0398003127a153c49a8a5908c211ac2b586b8800701cc0dc89390e5a059400180ab0f5a060e366894882cb0cec07e8001171605940d385e302521874241854a82cb000400b83f91b6e0ac44c140758bc6381a039c92100e6249433f834f00ea24a42aa8553127a24d45d18b170f9211843f78bb719d6254429d857f03da14d45eb87f680eb24841a7867f1242154c49a8555127a0bdc38c88a7115a1f2423087ef164e2ae44a8853b12a615fc400843b0ef6316c49886210ac101ce4908553126a1a4c0448944800300e401b8165129a0004494894900e61e143bf895112aa1c9c36682a50516222455c833b103a23343ad875907b6171c03a8925101a24c45f48487125904d60818e1680eb0d3c1a2826c80e724f4000892902ca25342a78555126a378449040058c5a2312000c165129a0004001c67b12910006148895502ca25343bf893d00021c642aa818306820d2c490892d124a0fec6d88668800300fc1488955002a24e43bc89510e521dfc49e8585129201d4002800300e6000446988a7115a2c9c428822f157232846128cad08761acc25e87990e1604d20c1c29112aa1dfc49e8165129a1c642aa834106962484496818312490a460b2894d05220d341a0834b124224b4163892485971a4c04442a5807200ec15242c794b2060c15dc46b0cd10a9633d8e2a85232524145c165129a09ee01c803b0cf61b3457a8a5682cb09ec41489250caa00e401d878312a21c9c3c38949127a1b3433e8665157223343ac85cb02ca24e213dc77d12a909b64908253125907a66c881e91541086e0598c9081b31944059c62f0c5a1ae204cc6850c5211cc5b8848d09f6294a038c43919b501be1bf875c80db27b44fd879113dd016e3a4805192861cc450c404f8cf21922026c26b04c6040409c84a900d500fe01f898500b60dd201fc03f01b202cc038806f00da0144026804f1302026410d891d0cf625f43158a57115a2abc56786cb1c5a1aa204cc09912f2086e10d8959013711cc60340998d6226040598099013619ec5808a568437016c4ae869300e201bc0368051009a013c2a9896d0112241a04bc62915b100fe038806f00da0144026804f120e016c4ae803f12f218c456c403f8166026404b809b007e25a44c0867b14ae22b44578aaf10ee1c0c36586cd131a21e41fa876d0ee61de43bf85c7131225d42c28604836f33d43f7403f836e26244c080b300b6257404c809b0cf6295c45388ad00162abc4b087050d6225f4349803e836f086c0db83a704da249a10dc7791302086c4c6426d9586260406c896505c202cc04c809b0cf6295c45388ad10462abc3828acf0d621b2c366898d10f225f43988378836f026404d81b7131a1de43a586b104da22b455789810cf61c12136c0b314ae26020dbc0d912ca02cc39783e1036d099634981eb06261c4c11acb910f99086e059809901361b3433d8b0314ad))) (q (ReplayFast.packedGroup 6 0x78405f41bb8a92046c499418395c60ff42f9836908560b4428f806b01ba04942a0848d02c72e9422a825c823b0da46418547174a3a2a018c021007200ec1b4811d035601ac0dd8183035601ac33c83690be62b8c16883fd085a1d8c38c851f114a29ec0b1846b08fa1f34018416385a20da40d581630a920a2414b81e101d6046c0a682c31d16123c53981f114be0cac19241bb834a19e4010806f00760da438b8ced0e32229458286770f12060c2e385f70eba11bc1ed8163051e10b20c1cd87037611f4018c63f0061058e0e4831a825305342a4411d80de0da438b811d08de1214094812b01f6037400b806b05a210ac21a83fd0f11047633c802100de378401d8719114a2c142a185bb06d2171c08e8ae30bea0ff421582d100d603740bb8d311c42054412e411d99da1c5c33b878902c61d72010c11d0042060c2a1428b9aa601aa010c3690e2e0082142cba504b90086239846b04ba00845d2425d81a63a2c0924257807e000441182e1115223541f08af114d6061c27887cb00fa02b44018256845f046c2a441c9822a15220ddcd870a96045418a411d8306150c1b4811d030611ac6bb8e8283070e642e3801500de1c5c3c48de1007200ec1b4818303760ee4172863c83771c5c00a86770a92384c07581ba830701bc38b87890cee378401d836908e611ac3e68183028a399c4658b5102fa1c620c1c3b90c79047638b8369023a045456880210392060c49941c995a200842a5818388d602ae5d280d280df0da438b83cf039201bc0d580ab023a04545688021045e24cc2358b5f01a502ae1e780ab063501be39983690e2e09745ca8d87081601bc2d5818284bb0f3c1b4871701ba01bc117cd8701560c4a037c3cf0e660da4205839903061b04037891f0ada0b441c6842a8393072402b8de1045e097438987cd1b0e11ac2a480fb0bee115463d425d86d22e5406e88c08393015c6f0822f079e0da43a78233172a0c4c06e85bd09b2133c12e81c90c5a034a12ec25d08d60794069425d83ca112c06942338e2e1c4c17282e70f9a361c235854901f617dc4848e52845f0f3c1b4877908da1d2c0d582848457034c18a41a7855e19d20c1c3cf154d04363c2822a80df0fc463782af085500e60d380390bae01ba01cc9dd007201be6c38232807300fc0d3803913d208bc086803b030625ec1d381b913b6148438c88a5160a229c4288b2711de0bdc2e385e10aca159c4f5806f098108ce0d3803913d208bc086803b030625ec1d3816e837309ec3924183807227a40c189dd0b1237844ed4183834e175c6c38182834f00e40d3857f183e1eea0d3c9df007227a4117803b021a25ec1d381b9034d08be3938854821b015c08689ac834f069c4ef422b879e015c1b481af051500e61e7822b0e4a276c2a7803913bd08ae13d89db1ce60f3c45541b984f6189a0d3c7250c4d02ae46082ee8077378401d8345015639d2086c68113c902ae05581af037204343928a771a9904360dc803b068a02ac08689dd030706bc0978d4d02dd04be28e859d0c2d0436086803b068a276c055803913d2060c4f585890ba2174c000803f037200ec1a289e50d0202ac01c89e9030627ac39385f911de015c0b783a71a9a0ee439e84bb08be18ec45e88bf116e02645f38aaf160a20844f086d90d9a1e6c03e8a6503e6180c4278803151a144c097870304563074434416f835e0da4189831503da07940698e010c5a1144235851d0896133c30b410d80760d144ed80ab007227a40c189eb021a05bc4ee410d837200ec1a289e5015600e44f4818313d60da438b839513c200843668ba5021a15fc0d38d2a821b2d4c1d389e3062a0434069416f82de27920dcc03b068a2794055803913d2060c4f585c71bc2276c2eb89dd02df16240b783a71a9a2d4c22f86cd013227820b7c36906260c540f681e51c02034c22f862d08d605bc2254183815600e40d7805706d200543bf85e1180a186428e8d4d0e4a09b2055c03b068a09ec4ed8e7300ae0b9431d81b900760d140c18233015505be25489e28157278405589e5035e1cac13d89db0f9a1c4c02b83690e2e1154328864906160c3c0b7802102561dfc4ee848513d614842c4844d0d9a12646c385c710921d62055c1af0f9a1c4c1b480ab1a9a0c2c186845109a204ac22584850c9d02ae35889e5035e1ccc13d87cd05ca015c1b48717050a1dfc4f5822f04662784366845505220a4c4ee80ab081e129c033825c85271cac4ed858918d2142c235848c8523190c4f142338d0a0ba2117c36900ae06bc142877f04f6276c3e68713052610ac1ed845513d61ac44f2871705f22784366877518921bec3c041b980760d1413d89db00ae0da44f483cf0a9e277c0d78290830719e433f82e913c100ee02b803b030626d413d8d0e83071f341728057135a0da40d7827b1362060c1d38d4d079a0f3c18689bf024a2ccc2ab89c1037226cc2ce8eac83730b944d78791116e2c1411988d4830709ec02b89ad037206bc1b4822f03060a463c2828b8e960a1621a8293193509ee3e680e1149d060e02b89b3035e0da408389b103062704491877f04db0d8c64d418385ca26bc17b8233137e14842c481828467171c6c3418383062352117c7cd05ca1c5c47680ab00ce1674253825c8157115405541b98a3614743e687130e2e2ebc22a80ab0372) (q (ReplayFast.packedGroup 6 0xd5c1dc83ef050d113645380a90526272211ac1eb046a3412222c4550f9901f603e88088887230406f853a847f0dcc11f4221949e184200ec01d1d15087e10f82211a4e0afc551402b8056009c2994005800a0e1a21fc101073d07d636a81f517ed10ee2898059109d10e6230821a883b2b945f54419856e11121c2c1c304390dd631684430c910b9e1738c5086d7059c0a642ff818a032c17f421199ce335c4fe412796260dd4470836b024e37441df8aa10b6e16941168263042237dc06a8e8b073a107420c81248423114c2358637087a14ec7218385095a123a093c127042227144fb843908d610ea21ccb1306ea10e406f80d5045a10fa21cc8e113fa10e44f7836b13e2172c3968b8513f22c4c1ba8539045a3a2c56889f30d9a1eb41a58d39135d10f623a8c7688772964021412786fa10e41b5843b06e6012419786c1087e08b421e863701aa3a2c093443f9bfe2d5c493443d8b6e08b4721843d0a76049c2298e8a887b0354235890a887723841b581a0865f037c19744398b4a3a6c6208dff0956249a20bca6d08e617b45a542118cf209820a1c35b028608444b742618c562bea116c5b715421694130822c865f0dcc197441180920d842088017041a105c035845d092e135429b40f981f21a6a208c04906c21044035809f08a6105c10480f51759105e127828f04a1104622e8517092d10362a78a0e88172aec5094403805a284a1fec6d302dd00be414802e87e70f9c47e402f87e62fe43be802e87af111c1eb43f397f21e1c27b43df8eea192424b83df17661b221efc649092e124c35e850c839f18bc31481ce87bb0c643f743d788ea3aaa1dbc2e5104d0eae51a877915b50c560b983d7062908060b187ed04010ea64938aa6872b156423181e6871b0d0c54a43878cd203a45f5438591a217da0f4c6930fde06b446081e8839f18b407a81ce86f301a4405437783ba387a1b6c36d199d0dd63a1893f0d810dbe22d8df6854703841b681eb0545091623084dd09aa09146c843638d2a37a2071c0e30a6a2bfc035435f83d61a4c6c8435988c218ac5648278868b066c3f1433d8c721ab2196c62d0c5e034a195c1d9076623e2058c1dd016105860b0822e864f124451a431b99b226f463189e6862f079428a430d8b6e2a8449386c70e950bfe0ba807485f3056c03a414b858a34bc216403f807e052a067c03f19bd00ce01f80ce8003000401f80328567000401f82b285df000401f8aec80c300fc000806085db00fc25142d1807e2a2a166c03f076d0b0e00082cc856300fc0008870855f00fc0008dc0854b000401f88dc8463000401f8230852f000401f8544852700fc00083aa852300fc68d428b8002149a144c03f119d0a16000832c84db00fc4744265807e10f212ec0011a6908ce01f800119f108be01f85988457000444541e1800200fc3e541c980021e5a0ddc0010f1d060e000879282eb00043c6416f800200fc5324163800200fc3de415b807e00043dc412f800200fc3cd412d800200fc3d9407d800200fc03e411d807e1e6208bc03f0f69016601f8058821b00fc3d84099807e2a3203ac03f177d01be000878a80db000401f882e80b7216c267822c80773a344fc40399d0228c201bc6af09fe30f2018c36704c90086010803108e6296c5484031804206bc01885d7025e353404c4031804200c41dc8039006e182477b4037804204341b48031077200e43bf8ced05ca06bc6f0803b00ae016c28e815b0fca185c38c85c70bbe229c4528017160a0fc401b842b1436291430a8b2d034e04b202dc3691dde00c201bc5c70bc6177c446875d002e09a454440318042045c6a68031006e026201cc10d035e378402b836904da01d201bc6070c1a01d2018c021035e0da401b867902c600c201bc03b00723784010810d00b606bc569806f022e353402b83690e3200dc08e85c71a56361c1b1828a806f1c644538b2700de25ec2b7806d165a00dc0ba41178042043402d81af1bc200e401d805706d21474569806f022e185c2e3815b0e32229408e8b0512f6399c596415b88be00c208ec8a7114a21445828e671382286c4fe8a310c2a2cb42b382e106fe37ca08bc03b00723784010810d00b606bc28e8ad300de01a402b83690afe1364018897b074e326c68b80999b0e05ba037ca3d13f628bc522803787c22c22018c679174a1234235825c8043378401d806f004200c41d383b900a2026401b405180a2176a04ccde10062353422f809902f900f633f8a2a806f056c4bd8e0480630da401b803108d63a62018c369006e0c6c0188549022e3a64228848f09962e0201bc031007200ec02b8369007a026c22f811508d618b422584cb09a212a4027848f0e32229453d811d062a152452882d901d627d41928a2903f200da08ec1170a9104563e6822a8157069407d8124807b0da45af4031804200c401e80ab022a04740d285f7045e333208ec0ab0a9204540558021006200f40378de10b760da407d85f7199a13e408b848d023a01ac0bb8ba508aa3a7a08ec369063600846f08065051e0a240a6842b04660e8c71941158a8602ae0108031007a01bc1b4871708d611bc055811d035601ac2a381151d16078418d411d86d20a12055c3690bee06940ce88de807b0da408e8ae30bea060c0d5806b037611ac2a087cd007a053c05587cd0636) (ReplayFast.packedGroup 6 0x1d439b82091392008c0588a130d9618ac0a18191114e22945b18b0511261d640c48247060614bc4ff8209139202c45b18303018a030418081af004623ec429846d03ae05d421b8623024a28440a68d8f1d6e2f8a123c0230d96224c47d8a150d6a1acc04c882d0412284c315814306fa1d4c4e482d905b627741f5829d02f213ec26587471d55090e1048023142a02c450986cb0c56050c0c88243133618ac0118209048e0a1c67a82631cae0e84280891117dd091e0178a171a5e16b42284243805e285c4cd87ef08a106460178a1707b6100c58486df1421050e0588a15005e285c4e488fb13de0644005844d11921c6452b88a90cf228440a189dc844f00bc50b8785044e06bc4cd85531a1227fa113c785041e0824113864d0321089e0178a17044e16bc1e58482844f1e1430c420f8d62092c0b0ca15005e285c01186cb041227242fc81610cf637320b0c727016200bc50b87f70e32229c45688a5164e2abc58282290e760ed4113413d858206742838016804728545098023005a2862011c209139223ec3998a1308ee286c6768395114e11345938b6313de04f41148022827b02c41da873b07921ac44ff80f986de2b7a011ca130e66083c07c8209139223ec6758395114e22b4452844d164e2abc5828a7b13de2a8c01186b10c561a9c354826902c205e439e83a7009a0e7c6fb8375095e297c00b8651035215e41238243085501361348263009a005c2528c5d027905e647d86b300ea21ac04c873319d617e42bf817900f61754156417982de13843f2801682c309a4131802f142e05e45a1801713ba129462e813d0b7d008e593873319d617e439d8739044e1b3436986d51422008c2ca844913fd008e1d3873319d600bc50b8209139217e447d816100ea14b40ad8b4313ba0bac011839d034e204c143c4531335089e3998ceb005e285c05888fb0eb2224c1438099044e213403d8b8f14010a1e058859513fe12441434227831201d404c815b100e0a142728d470101083e10489c90b0e28641078a1b072a23ec22689ef06da184c113860d14d9089e0178a1714360e54058850b14221b3433d86b70d62284c31586a70d5213d426584b504c63214697852b00d6005c4ff8139044e08544ee4395805e285c0588a5708190db6206820f143600bc50b85871432082447d844d13de22b4557850b01f21b3433d86fd0e061ac41628a130c561a9c35484cb04c634bc45c806a841f00bc50b8587143203e410489c90efe1b5c10788a70836101c4f7420f805e285c0588a5706da24ac508820f136503e610480f907290f2e3c285af0b6a2a6c2d983d116d90e560178a17072a286c1e58ced07b62854584840d960e28421e5c40d07961e1449384130b66187a206c3cb08171474493440387e22dca1e5c78508150e561ed83fb07ea27bc20189dd005e285c10489c91432106c40c8bc901d62c621b6c02f142e28544958a5713662b1c508434f8d660be2104c20914290cc60178a170cfe0a1e2248a1084e33134158420984122e24508420984961ccc23b8ced143600bc50b80b10bf22c2413889dd05c60d4c14389ef07c602c40178a1714ae229458288ad15720822143c3b9101a039414380e1054f039c10a4271805e285c23b8a1b0162295c4528b051a76121c4f7424b88062862104c37d0e4e02c40178a1716121b3433d83db07ca2cdc19882b103e2160a0eec9ff005e285c2a78411141d03861a980e1005e285c0e98555141d074e1a982e3198e2d641b140b1805e285c19d80f9093a27fc05889b3069e0386153899a816303e4206849d13fe00bc50b80b113ba0d1c4cd80e11af20f2c1b640b181f2103424e89ff06760b8c0f385ad022202c41bb81dd04120c4c1ca85350496074c169827082232cbc088449d881a03e4208c02f142e154c249899a881b00bc50b840d13660d3c4cd8a0f01f20cec2a782a713fd0a5614a80fd16ba094c6c98c7b0a99103607c802f141e285c02b848c81f300bc50b89c906960d041a689b3133610344ee8693065e10440d280f8881b00bc50b834d13360d044ee834b136627fc07e855b081a2d844b9440d805e103450b449395320082243c80d0926266c7598287090e27fa249c02f142e154c4ff846117462edc4828a128903120450d4491805e285c52b88a7164e19ec47d86cd150a1adc261816086f300bc50b8733141e153c2aa89ff1336118422487ef149a28442bf83790166254c4e4867b00d632441d684dd099e1a4c4f78651136607bc1a5885b18da1fda246c5551335120e24189fe860b18940c14227805e285c50d88a5160a1ccc6768a7b05b629ac5a18a11114e2c9c1e488ad15721e8447d8553044e26cc33f832b03f2160c0ad87a7100a01d402283c11121089e452802f142e1ccc6768a7b05b6153c2a9899b141e06bc50888a7164e0f245b188fb044a0dcc63e8cc101d628540608c97078208a418281fd044d122e0178a170e32000c508867b1429121e0178a170aa61216010899a8907154c4cd4481802a11de2738a1282430dcc0688120846b0d9c11a44698c5e11a222ec5370a72117460d806a88e309a400b436f86de1d3206fcdb90e35035629585390a6e035406f84630c5e1bc2236c9ff0b2e165459388fb10a600fc39d4227844e0432229c02f142e11462a989fe82cb06bc0b24287835e))))) (q (q (q (ReplayFast.packedGroup 6 0x12c420140a3803200540a280af113637dc0a381410146052431c8c33118601ac00b8b9b194d02be00a814503c2006202ac44b08f20f5a00cc015028a01542598b15040615ec39380f9015e2c54259801880ab00540a28df700aa07441cf83a31786098c1ea8b35033a06642be8bff017d015609e8727002a015209ec13d002a05141dd8d2f0956304c0f18ebc827b00540a28df7041212c435183a5047a04f42a342098afa00540a28df7027a0e941348398840700540a284b3162a15ec0f18019803230da0f1c02f1482103c68a8e048033141c31b82631cae0a641d088d105820062051c015028a028c0f0889a814715c400a814504d6028c19e41e1828e0504259863702922bf4743806b0942005a0eec02f1469075e00a801a83531f346c3846b0351021e187808683530d142a4419b9bee30246fc412984c60e741d087131bee395c54384470251058625a8911099e14f2092c2f513f103e60f18a4281eb2a8409240e18c72332a007c35705c6003c3388cbc800f2d241708257000e078206fc62f0c520cb407a8357083902263168c4280471d3c3f982631541006e0178023003628445078a170aaa026c4cd401b805e285c0118a0f1a7e006c50c8a13005e285c0448023141e049c24640b18cc21994311846680bf1de438740338ef20c343bc8aea803702244e48023141e00bc50b87330162006c4f7805105ba0eb42a789ff0fde15fc06f401b942a00bc0118a17141e34fc04489c900be006c36586cd143600cc16c82db13ba0d6c374824d0ece3592019c05f0066284c0708089139200bc50b80b114ae229c5098b630cf61fdc2bf862b0d2611845c182030c9d00ce01180330e6a0de2019c089139200bc50b867b0162008c52b88a7164e017c1128a1302c222b45578b63141e23ec18080f90e821644300803281f300bc50b80b114ae229c5b186b101f1058601181a9141d006e02f8225142600bc50b8089139202c40118a57114a29ec4568ab9155e229c5b18b270cf6283c0b081910336006c0d4c0e10fe1066e11483b304fa1c220c8c511046d006e00d802f142e19ec05888fb021a0b4414f81fb0542198438686230642060c4ee80a505d62eaa0b0c02f142e19ec37f80e18d6218ac564405f9426017c0f8837d136603844ee82eb07de006c19c8bab01d1017e1be89b301c227740178a170162295c4568ab90cf6284c02f86610c422f9202fc9dd05d60fbc36586cd143635940b0895b0be609a402f416187de1db459f841f00b503860178a1701122724058802314ae229453d88ad1572229c5b1867b141e23ec16d81f906560c841928a13030a006c315806d192a257c3838623161e08c435886b3021a060c05280a708b621ba044c0e1011105361f38c0281c303840ee40898046283c0178a170aaa121202dc5251aca00de1348ae28037006c31c801f0046283c0178a170aaa266c0798bcb0dca099c61e401b80360f6c31c8023141e286c01b826b00b628646768089114e22945938b0511263b9c36586a90d6217ec5424089816200bc50b87190cf2324202dc037003618e435d822d071614da01bc08913dd006e01b8a110c72006c02d89ef029a2ed44e4414d805e285c4708a19142a02c4054c0a90f49016e00d8037142218e400f802f142e0bc4551826b18963adc3728673074e059c6e58a150eee053433d805b08c6058432889c903aa077c1c288f90672277200dc037011227bc5518c4b1d6e059c71f801a8113286c01b8ce7011228640208191045a079445184630f5506460118469034102260178a170162064445387190cf202220c8c0b1005e285c01b8a110046283c47d8b2703221c644528b050736236436c815b04da28520c8c33108d226ca0bcc167003500de31c801f03221b740bc8d75006e099c571417983221b7431c801f02f229b20c8ca6d004618e400f81910bee141c2818ddd006e2f4c10584188323066c5684179806e06740e58ddd1a6d05865de84630ca20c4429e41258a56117204bc12f0db5017e175824106d60e92011c02f142e008c3658a15024a171c23b8a1b027a017c3c2860919d602c43ac87ad11961a045a889b30fde27fc2a9848b1335017e02f802f142e11dc50d81250b8e008c3658b61057e0ad404b843308620cec3d68211077e33b202fc02f142e11dc50d8023024a141c2e386cb041227240d781a90c16266c4b3834d012e1eb4108805f19d9025e50a802f142e1a0433d89b3012e2842092c1250901050e3598c4c824b082401186cb044e286450a8161142618ac0a18ceb041e090c35a86b3024a064450886e102f106460588a15005e285c01186cb0412272447d867b1612295c3d6897b031222b445283b5155e2ae4582809900ea201c43189dd07ce0a140ad87030b0607e404041798dbe3b32092c20f044e28640b0820900461b2c50a8a130c56050c35986b50bf223ec2bf81250a5a08bc2958153029a01a45db414d8cb61002092c20f044e28646758161048606bc1048023142a02c450986cb0c56050c0c886b50ea627fc2cb814d114a2c1444987590312075c0928d2f08560ad40bc84fb01361bca092c0670249075e0178a17142a089c6758a1902c21cdc1078243016208244e4837306ba26cc4ee868105b614c40da414d816228540178a1714ae3732092ca150d661ad447d89ff0b2e) (ReplayFast.packedGroup 6 0x1c4c1ff81451b6a3a120a2c46915061a4c648862d1cda151c737846f03d2118405985370afe030400c81ad03ae0ffc58c8ae3072a32d416984dd028a194c21581d5074e0c22204c46915061a4c648862d1cda151c737846f08c202cc29a87130a6e15fc0f48019035a040405780f903ae0ffc58c8ae3072a36d465a82d309ba05140c9865308560b6c19f8408880f07a43498c910c422a0c29a8461016611a43168e6f08ca28dc29b857f0e2602d42378e6d0a8e171c2028019035a101c4e889a3147e0d340eb83ff16322b8c1ca8db5196a0b4c26e814513ca194c21582db081307541d38900880f28dc514867b0cbe220c55c8b27115a391c4e78a570e46386a202c019082a1d644648b27146e2d4c72383a708060e7a199cea9154a0cca200c311063601aa1fbc403085d0f7e19f80ae87af11ac35c41ef813601420e3c64b0c9222d437b84d90e8a0e4c032816903de071c1d143d588aa0924090c1ab02410f461138c22875718bc623436186c20eaa12fc4610a6e097c4a98319113e01a41ca43cb997e0b9a002cbdf00090f163f7805087570ce403543a583360e6e2a880ae866b0cd4180801686930d2405742cf86f2398c00d42bd9a661ebc5fa8374857720f442081bb03f604ba10bc6930ca5083632486510d2622d2016c101057a272c106802d04ae153c4e38449047a377c024803308c21a4c05983de805b229c59382bd139604040eb802d13aa32844e7862b0d62095c2a789c7059611845e586510dca0f12106c2bd13a204041fd8217139a083452b82570676084e52c80fd05760cca106c2171396075c453802d164e275465089cf0d6218ac1fd825712e636dc571820d042500b601689cb020200cc533402d805a273a15ec4e7139d04d65718134852b1bfc262870284a7048c15e8252848b0c341bc408181020b3a00fc01f05290516349824481c303840a240df8c5a037a1ccc06515f90e562af85c08727157c2de41518abe05421c5c55f0b750dee2af84b4829f157c0a7401b8af6006a1bcc57500350dd62bb801a86df226c00d436d8b46006a1b5c5a700350d862d5801a86af15c400d413b8276006a0a0c1410035051e0a3801a868b169400d433d894e006a19cc5a900350cd62f6801a8663177400d432d8bb2006a193c5d700350c6e2d0801a8623167400d430d8b36006a181c4b100350c062f4801a85ff12cc00d42f58956006a178c733003232b216cc73300321cf214ac357052907d61f381f484f71ca45b541a984f606a2122c2450fdd0b0620b8d24857f0d746304027804e0bfa038c4c700e1018649d80a2805300a403042b98d26134a15ac3f71761037e3e680de855b18dc21e413f86aa04fa150c77f1a3100fe014803e84830bac120429f804a33a2039c07314e10a1e3498e7a84d7378c0a4404d84d60132141c5b716ad043e141810e826f1afc09b42759b4a05e2136c5f10335099e709812484af3554080424d913a04e2125ce1d01f1091e6a8819a8487292409c423d9496040211bc937033908c622a8274845f15f400d422d81fa25cc52c8b61041a36bc11682b905821c4c33484470d5d08b607e83610669089e316862f01d1087633d866084231cbc3ae402f805e0c9a107c02f0635082601783aa840700bc33b403b805e00ea0f1c02f162107860178e6083a300bc62241cb805e38d20e1c02f1c61067601789bc833700bc5114199805e243a0cac02f06f5064e01789e682f300bc51d4161805e1e220a4c02f148104e60178a08820300bc4e940af805e2692051c02f145900de55880e104d2005c57184af09fa3a2c2a64015880a0bac0518339002a329429282b7006e2f7410e403781461c8a00ac2eb080a028c19c801503960adc1c98dd4802b028c39180a305d610141d28339002a040401b80af011e13cc10e410185d6065425b8ab0815f0bac2028333083e342a051c0a301d218b45f240a385d62af2028c02f172500de1ce81790749006600c8c6d002a30e200cc01919da014401b86730dca1b7420480af003e028c175810106720ccc1ad821c8203006467680370ce6040c051c02f015e006400d872919da00dc36e80510ce610240a48041185e28bc3658a410e0e27a408080a305ca309c1ce813904c601ac22c865103d6257c4df40a3815e115401781010032006c3948a4113d227541a080af19da00dc36e8051145e30bc33d86730812052437286cb0e0e1c644568ab90cbe1194051844a8203006402881011a5e02bc00c8051006e33b43398409029212a46fe410188aa02be00c8ced006e014433984091bee04041cf80af186a1dbc212819e820300640288df719da00dc3398193020200bc00c8ced006e1b8c028801b0e521b7433984090292010442d891118960e9c5178a41185e19ec32881d50386079419c8ac4829318e431b81010335028e35180a3074104f66fb843e815f00640288df719da00dc3398dcb04d63002051c1931ad9018e61a8542806f00646768051027a02bc0318637006e1aa2031c0a3027a00640288ced1bee018c57140a3805e04f400c801b0e5202bc0518a4100a233b40a28637016a17cc57185e104d21aac0b08e04828b1aa402686a6827b00646768bcd00a102be00c801b0e522c1c02040a38032014467683f51545006600a8145003202bc6fb889b04d618e405186af14de)) (q (ReplayFast.packedGroup 6 0x1a4c5bc8287009206bc2fe807f00d504ee16d88cb11922f9c593822907920f0439e8075021a0bf441d8837017209cc385825d03fa199a08ec0ff00be05240bc87530032081c08082db033203ec107800301460b2c366824d0eb2232c4648be7164e002c11483c9078201d408e810d0ff620ec42f88370276066c2c781e305fa0bec05c870b0a4609740fe81c10cce0964125c07b08cd02e642c8711017214ca11fc5211782113a09dc1070bf2157202fc05f124e03fc10780fb06760a1c03581ab027605cc660413b954e077202fc13b00be03ec10780850676019c1418239084a1d3a11cc04915ba0bca09dc20f010a136401786931859017e11c85b7049a0ce429084d900ce00bc11f805f01fe049410780fb010a04ec0cd82070496172c670862118e908fe1df8b2284732adc017413b8f0a04ec686840b047102f61318e5708060d5c05e42238606100a10dc2690dca1aa2102c28b040a060a105c3f30eb20a143ad41d185aa0eec131829a835b18ac0d781ad080607441dd8ec283a306bc20081d105ea34bc046806a83a33a1c00b833106f106b61818399081d067e03d85d482cf1b541fe415382a618145b7887510e61b543698b27160a08a45428c99069d054e178859312ad04ee3c28c4f0ea20b5454d40ff81fe04ae10780fb00060b2c0d640ff81f6081c1a08223139606bc107833b003b31f4660801d0d2601fe209807e81f7081c21083df0201034602f81dc811b05045e1817701a20bfc00d4085805e0214126808d0842083c1978776810b02341078421010a0cec296802f0eee06ac349807f80920bcc047812b002e00740b8807e811b081c080833f015e02340d5823e811b086c04680fb02c2052400c8101010a1ac419d80ff11922c9c005873b024a0e9c1fb40ff8436023407d81610336052400c81790496081c08082db010a083c19d8c9901fe0b4c00b8153053e10bc09d83e103a2049209dc19b0eba07742e385cb0eee04ec1ba41538d620f6c201875d0eb62d2409281dd0b961b54096816f075a206c6de894f0eee1f643fe88bd1ad2054c4078d6b060d03fe0cd8019086a10cc012829907b6100c3ae83d90b8e172c0b3837481f7086c0a4808d003205e4125820702020cfc05780850d62083c19d81af01fe005c169819f1192082c21583db01f508c63bb81dc84170cec3588101043600640468149040e0cfc05781af010a03fc00b820f05a6067c46481790496074409283e101f507461de823e833f2c9c005873b024a0e9c1f8842a81f71d743ad85c70d961b3407d40ff840e040419f80af035e023c10740fb8416028a047c0fb05e50236118808503a2081c080833f015e083c19d808d1dba023c57182d30d2625ac32380f6811f023c19d820f010a081c080833f015e07440468edd01fe0b541698429002e03ec0cf825509b603da12ac6eb195103fe1078085040e040419f80af03a203fc12a8017173a00ba12ac1a50bde03ec14c88e3033d03fe35e802e81ef01243498496811f0cec1078085040e040419f80af03a21dbc0e88ae30bea0b4c21680ff1b8e32744b38049182d02360d7877f08660a7c16980170bce381a042c6b1040e083c07b81d7005a0d0416d833f015e08c400c8149010a17940d7877f011a2e341268589011e1dc41ed83f5024a0eb439f88b710420e0c12a8c050a3213d4364862b0d5d023e2f286e309f63bfc30d408d85aa0a646274085840e00b41a08149003205e40cd8207005a0d0419f80af05b6075c047808d041e1a4c21c824d010a1b9c33540858b0214840248ca1117e2abc04780a3010a2e7c16286570a1611bc24a423191820f4c10440f7840e083c19d824b01ee08c4080833f015e1a4c21c824d043617e435880190292058460688b7160a07743bb81ab082e1d7446a83db024a0ef421744178b8e172c1818cc102e60de2118c23f084208c407bc33b041e081c07b8341139610840d7802f0eee104e02486930a3633046668be081ef03dc11fc777005d03de0cd81790d6208fc162820f03362ebc0a48019040e040419f80af035e092c27085df01ee028c366841307ce0fa40b1885d0ab9104e3ad8781119a15fc55786170a161c0207bc68708f603da11fc20702020cfc057820f08261e141e9823e8827019c032820f0d921a4c1038101067e02bc107808f0bbe021436f820a882301ac0a0837484171a1c5d38ac704163a0a207c401065b0c0c196837885030eec1de8bb680fb173c2e687550eae1c0c1408b8f00fa0202206c2f506f109261e98248803b32ec00e4231841e0cbc111421b8d7600ba103c1930842081c4ef820f1386153c10d89da8447153c12642078326088c28d820f00922e5c19d820701f6005c1698c16840f083c0c982230a3601245cb820718ad088e210820f00922e5c19d840d0446081e1038e8b08d608c2111cb61009206bc0958d2b02e6000c11184691975103602481af0256305c16a86930bfa1254127849700d6077c22080d08813050400d41218092115409082b8880f19f433d819c880b0c343f743ff85ee0d2c11b4391889206b2184ca33015227d210dc69308c2064c10d8e84835b07a434984610a6e15fc6488713150614d4234862d016a39bc2378e6d0a8e171c2028a370812101c4e78391028b11a45418693192218b4736854715c639bc23784610166) (q (ReplayFast.packedGroup 6 0x826006891283d3003c3ac41c7801e1d6a0dcc00f0acd06d6007856882ff003c3ae4161801a05820b8c00d13d10526006814882bf00344ea4147801a269a09dc00d141504ae0068a2e824f0034512411f801a291208ec00d0b8903fe007873881eb003c39d40e9801a26fa06bc00d13f5034662580f301a230d408e40d1956211c43f9408f861a091404782ff05ea09a406840d3907e02c2068cdf70a09032e0c283ec818f003c38f40bf801e1acc2c587f68177003451e40ad801e14840d2409589ce0062043c00f00f62e3c09d4055933a218c4f8404f85ba0b6c0928863032500ce00783b50b2e032c38d4023801e0ed44bd815f0369007e00589f48033003451b400f803200365d7800f07ba003c1e7801f154e00341b0890503da111408f400d801e0f3c00f8aa70afe00cc006817901f204e40cd8023033a013c0c981990a421cb42e5805501ae049433c868519c223540518623119623240fc86cd17e22f9c4288be90cca159c056817f02e20aec0584055801e00cc00f83cf154e18ac35d82e5023e07940f6805106d2380408a84cf09b2015202fc02100a1013e00681dd001e02540f681e506a60b8c1e7862b154e0f741b08be5017500ce00683cf0411008e00681dd004600cc04382368067008c5d7805700a1008e5d7800e803f00340ee400f801a034400681dd001a003c315801f17ca070a00fc62b0d760034007819d01f2066c08081790332000c0c982db003e04e40e180e91ba21cb42e585210b02071c33c812b01461b340fc875916422fdc46588c90c460fa45f88be710a2325c332815509de05c405682ba803f003400781c3024e1aec1df8dd1154216e413180f51505003e006829b0272066c35d862b0d2619241d5855108aa02bc7458120801b00343bc870f175e00cc3b4400d801e2ebc6ec800f175e289c523800d079e06e2006c00f1472003c5d7800d024e3762006c00f1352003c5d7800c801f008c027805f01be031c6fd8095001e07940698459003d017e0118021009f02fc5d78769009e03a405f8023175e017c12c40e98d7609341b083390179017e31582870d26017a06ac9cb129627c205fc04f068a03a401180bf068a0352074c34505362a9c493846305ea09e2027cbaf01d228840278dea81d303a40278baf0ed103a60278baf01d206840118273009e03a400180ff0256153c12184ed01f504ae31586bb0d0a251c32c8aef0dbe117c22a88b506f61ab207fc0030c561aec0278baf01d2068439689df139626d412389f105b607d449588f51ba222b445281c715722c1453d818702c620fc3428a1d1a06351405840e9809e2ebc3b4862b0d76008c143869300920eac32483d508aa3a2a027cbaf03d203a450f8509004611240958461082a02cc02780fa81d3049c011cbaf0046373a05dc3cf0d7618ac5538ce3062a133c1c94023975e008c028405f86c20922011c0bb00460b8c04a83530632331c0f2811106c5008e5d780e900462ebc02f81470096081c2248461032e232c59e80fe828f008c1c8405f851a008e35d862b05360f740a388b50046017c1a283a880471aec315829b07ba051c45a86a90d96098433c820701f6008a0a3c4610f55008e1ee829b040e008a05dcbaf0176014205ec62b017a0c0c1cc40bb975e02ec18c83c481772ebc05d80e9868a0f1205dc44901d20a640258baf0176232c5a8846101fe19e46ef40e98c561aec3f7846115060a0c1ac83450b72083462d80e880472ebc4e589b5129624ac4f888a5028e2c14011424984922a9a14dc62b0d762b2214ccbaf03d20142129c1d5063d048e12983850245021e04a8dfb050637bc043428d975e287a139c86304cd09660d0826684a30cd40474147868a0932047c08f06ea051c00b424d877e1d3c6ff840905fe0c0c34e8df7080629a211cc5cb13be27c46a288a8846f0a0c0d481e68177065c50f40238e5a2c4c1df8baf01762a842dc8743020a008c6fb86cf0b96352450e8a2107b62c22103c1f7046d06965e0830510a5065e3968196813b0c9c04e8be4827b147422f813c82e726bc116899682e31cb42e884e90ac905961938542829f119444c413b852a04ea09ec2f509bd04ee21d870282571184221411d8ce6150c235813c81ff14dc2db881080471d743ac83db0d96008a07acd9f18b6210a06ac53701aa118c3208d28817714e46cf80ff02e20f1c05d80f481ff37fc5e1806501e903a6633837a817f14e416782bd0a6d019e03382e306ee14f422b80e9002602fc71c814e81f71cb42e587ac813f0b2c0ee408f86060de2042c7cd121a036a02fc2f50d5900de0708a72805f002c5f6400381fe040404280fb041e0cec024805f029200bc07c81d702560934290809f0336000c349808f023a1f4409281dd0c5619cc35480370d4d047631081dd0ce61aa435380371c5a093c12882d30935023e0d2808e813f06bc660809f02c901fe1658390805f01fc017409f82e608e203fc0ff00be052407d820f0092021419d811d0b8e01fc2bf86930c562de4126858f0b12066c0d681af18fa2f3c1ba407f823a017c07f808501f6081c10786930c562de412680030c561a4c5bc8287029205e43a98019009204040cc833b01461b34146812502761d6c1ed807f033605842e581c103560ae4035809f04ab0bd475541c1885e0ef411c407f8c56) (ReplayFast.packedGroup 6 0x16146e78421080e02fc19f82d50d621ad41d383b5075a295c4528a7b115a1e844538b63080e075c3a98555008901662aa807c80ab01040298421044a01540eb802d00b223fc50e8a2104da277c4ce8a57017e0b6c45388ad114a0bec0118b2716c62ae453d8229022e043404c87e9011602de0ed80c30305022e0fe8c95064a03bc159405980aa0104029842106d6051202ac04104ae080c112804100a6108402a88ff1a8a2874510826d13be0a0c52b833105b6062445388ad114a0f9c0118b27155e2c1411483930d6602fc13840558716014e0208053005a0fec02a805904da26d403c89f100b70b2400a405980c2373c0eb8585040e101c19f82d50d620e9c02c801505d618ac625805b012223c43394059840e075c2c2840705aa0eb4459405580a60fec0208caf038a0142029c04104ae015402981a10082081c0b08203063a016447f8d4501aa287413682830f820cc42e38189114e22b44528a1f164e2abc582822903160e9c69782d50afe103447a834f0113021c177405980aa014c02081a10406018410380c680ab010403f805080a701046e7404387de0694657830118f10106029805502e2022402c80190082049c06580190c56153c09d80430e2a2f2c0798a83016e022c570405982be0ffc074812b0f8222b455c80bb05b6229453d81f9064a03ac2038203062a0a0c0a7866480a702240838055041e01f43a981d7005a014c47f8a1d144209b44ef89b51a061f0405f832b05b637cc03c88a7115a229401182fb157229ec08b80590425014e083808900aa01f401681d7041e16140fb8053136e1a0403c833f13e61ac451480cb8c56086c1fa8ae30ee6297433940538112015410787c1114a29ec45687a1114e2d8c083807d005a075c2c281f7080e0b541d683b5074e0cfc35a86b1017e1d4c022c22107ea1d4c11f82db15ce045c08688310f52011406881f91be6014c065832481a303444dc423f81a2278a110c20f0f82229453d88ad1572229c2038bc713b223cc4d782fb022e01640fc8df3042720c44208325030a01b41f6824b0cc907de1078a2b13ca26ec05487c105b607e44528a7b064a03ac2a78a070a92118477d83d680fb083c0d0820300fa272c47f8d45143a288413689df136a340c14187c106620b6c1958189115a22941f3802315722c1433282f104ca02fc158407d841e07dc6c5823d139a27441418ddf066222b403e88a483ef083c0fb821313c226dc16d892b0d0207d401188a506562c141068249123a1acc2c8833e8427083c063c4070f821b3419888ad114a0a0c03ecaaf15722c142e685cf0d9a17fc063807d02c60bbc0fc80d283ef083c51589e513761f0433f82db03f237cc45688a506560fa41f387a115722c14161405580aa052e1fd835d042502a651589f7137619fc03c40558112068402a83ff125d015604481a1020e015443182030112068418e8ea11d9626bc33e86cd06620a0c1ed85c90b9e046414e82ee81130224093854f00fe04ea044c14b005a0b1c00180a903ee2874510826d13be0b6c01181d7017e23fc52b88a7164e08a402c8839021a2d8c42b8089031a162411f80c50159022677d82210afe0cfc3588089143d0886472853883ef0dac0544089844218440608253011102a60a5802d058e000c0fb8a1d13e202a451041f780060516016854f028a01fc1ac87a5140505160a28a0682970b1c00182250406052c18a8127025602ec33d833106a21c620a5c2c703ee052c1b589ca82970b1c0fb81610406000c1b98225072223fc6a28a1d144209b44ef83310e320b6c1f383db114e22b44528023164e2abc5828229072612ec0a5829487270264168820b0e050e46163838b83ee0dae2a7807f03190d4645688a505062abc58285ff00f907de1018003069207dc13c812b066202ea1a4c003139a270c4e889c507c20cc20fbc20303ee35144f8802f13bd07de101854f00fe39d413384ed005d04160fb834902010026083819b02920c74431812500121e54005822507c60f9446483510632056c40f4093870a150c19a82b50cd2024c1b58104870b11ac23783f9195d0e0e2358cc486b30d644e34377969e07a2155c6b1067d096e00588c910320b741f0802f030e0aac00042419a5e01ac12d824086c3053418f832b05870bc40ad82c319b90d6609d800b13d908561758adf03b9007e00f88a68423174c108418b87de0bac4318215073a062c0d38430834b0bac39182b51549003e00781a4847f003c11f40b9801e02e2105c00f04150d5e00783f282a7003c0a94205801e08121a7c00f175100360068394868b00341c5426b801a09aa003c00f000d07d600781f48683003c590433f801e1fda101c00d04050ce600784ee8103003c0404331801e2c22197c00f14d50c7e0078b428003003c0004109801e042218cc00f11b10c560068a7e860b003c5874303801e240217ec00f13210bee0078bc085e7003c3b041e3801a078a178c00f0b050b56007897a85a7003c1e042bd801e1c6a15dc00f1ccd0a7e00785728537003c5fb4299801e31a214bc00f07910a360078eba8507003c3d64279801a396a139c00f10d109860068e2884b3003c5b7424d801e0a5a124c00f072d061e00781868453003c1144247801e1faa0aac00f02a909160078b488487003c3884237801e214a106c00f1931)))) (q (q (ReplayFast.packedGroup 6 0xb611689930aa601fc4e340238002008c1ff800100060fbc02081a5195e177c63c40238002000c020802307fe0b5c1a680111351008e0118001069a0d2c02a800300821b3433d831d009a002c44188c903d21b640df85c70ba6150c232802c809b05cc4fa402380460002016c6650cbe06f4100402387fe000c020801f870a0592000c055008217e400f800111d600b411e89cd13ae1c646c58331114e22b44528283164e21445578ab9160a062401180bf11ea01344e1814d192a05bc0b1828b108a014c02c809917f6163431182d5093e055c0da40598e322294582814d02b6212c40288ad017e2abc040836480a71ad437f827f01e9013616489ce804700044e68055008200b44eb823d1b16007c198828303121c644528b05115a2ae41ed89cf0bf2008c4d5804d138605340fc8092809b0bac06184010622108c05e402386620f6c4e782830b8e023c4e38059084d000600f8055008201e40008061009a278451880231b0a010402680c680470b6c38c80bf11ea008c45388a5164e2c1453d822918b20c7c48e404d8082007c030800100f20df402a85f90cf6295c05f88a7115a22945938ab914f608a41a7804d00a62704350891713d607e404c82db064220b441e818507da01b403d80b080a7295c4538b27069e08a44528b0516c619ec05f86cd11ea07a42e9805305b6053457382f880a7295c4528b05115a2abc4778086809b295c4538b27069e08a44528a7b115a2ae45b1867b017e0184112804d122e27ac16d82fb00a626a4044c07f0039014e16d80990cf6022c029404d844a295c4538b27069e08a44528b05115a2abc33d80bf06fa17e4366833111ea07a42e9804d11de0222026ca57114e2c9c11488a5160a22b45578b6301a1000603c801f00aa01042fc81d7064e023448189e114620b6c04e805d136e229c4528681065607d45938b63160a29ec182831f00020f6c514862b011e280c16980a9123a059c10584e11a8e1ac475582f505fe37dc697839d009a0e7a04ec08d00820274046801f00820164514408d80820c9c00f81d700f20df402a867b14ae22b44528ab914f6035404689c113d61a840fc82db1be603ac0c2806d10cd023652b88a5160a22b455c867b06fa17e436683310506023420280ee811b0cc433d86cd0506062452b88a7164e08a44528b05115a2ae45578b6305a60a5c04682db07ce2b9c15880b703f20bc2077c189071e276c17883e70561035602a8a57114e2c9c11488a514f622b455c8b630cf6010400f81d700f2089406a891713d60b6c182883300b210144d48a0d17fa0b4c054811701162a5a06ac22514ae229c5938229114a2c144568aaf16c619ec1be85f90d9a0cc41418405031a0b4c14b808d01a30b6c57380b6811b23bc054808c80f3007c03c82c9145102764cf84051c9d01e600f804100f20c741be80550bf219ec52b88a7164e08a404e834f017e03441648a3881a3295c4528b05115a2ae455788a716c619ec3668331037e0a0c2e982ef055208743868ae7010f01d44158086813b010404e801e81870c9c1ba814104a210341968240815308a41698297013102360c4882d10da067c1f5401f803e01544e68041005a275c4e7862b047a362c1418719115a2abc47589c505260cc41f183e5069217e415884e1189a1ac475582ff1c6d007e02a8041011a017445388ad114a2c9c5b1800b155e2c1453d822915d227cc4d7867b003e0d3c05f809901522f1c4ec89f503f237cc2738c9713fa06140df81f502dd02a633d80bf013220b42fc831d0152021e33d86cd06620a0c2e9808707d5007e02e88a7001627cc33d89af114a2c144568ab90bf2075c4fe86cd06620a0c0c4801f178e27640fc81f501270bc4158401f864e007a02ec92b14ae26da00fc1d7003e18ac38a805d0cd1023602a8041044a023404980c3018f01fc00e8e6481872f1c33d8a57017e008c45388ad114a2c9c5b1800b155e2c141148ae913b202dc4fe84e7061102de33d86cd18b20e4a049c08d00aa010404982d700fe3992049c67b14ae02fc4538b2700160d3c04980a993fa1bb4184409394ae229c5b18ae9164e08a404c8807114a2c144568ab9155e002c33d82250d9a0cc4040830905060f6c3818173195e0a1421b81fb00a502361128055008217e40eb808d012628c44f0825b13e5024e5e381d70cf6295c01188a7115a22945938b6300162abc5828a7b04522ba44ec89fd18b20aec18f86cd0562050c1c9408d80820c9c4b9808d01263992046c041064e075c02a8a57114e002c4fe833106120f6c3158caf00bb0bfc1bc822f08020c6c02e8e3f117501f603286bf025101e6376801480b30dcc0d781ad0d7e1ddc20083bd011901564e8804100aa02a402c82750fde2a0c18685ad0b6233d462d80f117160dec1cc8a3280b3274402a80a90082016451f80618efe0fd46584059820e28ac4e8805507fe1f044528a7b160a22b455c87a1015226ec33f886313ca07e41b04055808201fc022801d86e606bc00e404580fe09d2020c041008a09aa029c117021a1fa405b40458082014c2108055008a272c47f8a1d144209b44ef89b51a06267452b82db00f20cac6f988a7115a22940118b27157229ec19280ef01da01b45fd8c950c46060c08686b301fe130c6a340458082095c02080610082014c02a805903ae) (q (ReplayFast.packedGroup 6 0x4140ce80a302f203e4366801d000600040048101029201e403f801f024a04e42c483ad03c6171c029401380120074001800105ae004a006c6ed03b9002600680088027218c0e1400d803a000c000815919de04140ce4009803a000c00481d70676000400681390a42004c16381cf00660772009c001074900360008149033600240eb8585003a000c02d81cb117a203c0808125075a0b745418461013e030429b8953033a0c1c006810503aa137406c40098002028c0008029027203e400e80030202004c0cd80090735004e000819b029200a409c858f02f203e4366801d00060cec0808041024a070c1d6838503c62f6c2e383db1b36004c1c182ff03b9010600e80030002218c0828043033900a6000801d00060164026401d8002077400e80290dba2c1a019c1d7000205240cd858507f60b1c6db8d1f02320adc0e683710dca02442e380330d5d00be1dd8aca805300740148001005d00a600081dd00520004020813900a200740eb85210c56075c0008149033616143088ef70706032c2e3803389321ac413d4029803a075c0008041027214840a4819b0b0a028c0bc8101033204940e582dd00160eb43df805d0fa222f445b8033112a154406286230c4a2084057820503761ffc023819d080e07640148273032204c415940478002066405186250c4607243f481bb029204040058895033605e411282c7021e01bc0c9827d04ee195c43d850f055d0106020800103ba0074308845b0366184422d89530eee032a020c001029200740eb819b0b0a04040928db900b900be27381dc803b0124020801c804f0c4435e813c803b00040bc80a3003a101c0ce802f009e04e40248101008e009c10a8192804f148407c86cd0332052416d81f903ea00cc1a0829b0c4618941f480270ba204bc0b7884100ee02a2013c1490b12148407c86cd033207a40f1837711960ecc3598027021a20dc05c40478002077401fc075007e088c1cc403f80ea0eec03e401d805e0004027817901460124080801d03ba04e4057807b00ea1484064822501f21b342fc8199029201e40c982db006600fc2e885d3010204b40b1816f0fbe1ea405481a3008e22f445b87cf049a03b4089408183fe0f9c14d40798d2606941f786ef08aa32ba03ac32708021034208401d809e0074024403f82921624290803301f21b340cc81e903c60ddc46588c907661acc4078243021a00fc16f80ac805f0004027813901f205e405186cd009204040a481c3024a002c01788c9032607a40e382d706b6171c1ed80af0026032402e857f0b12077417f8378809f0004051804901f201d4140807f033a013c0ee81790d9a04041648079032633d416d81f900fa0f6c14d404f800205e4051807f033a012403a828101f21b34080804f10c605b40c981f905360f6c03e81dc80f71afc0e840798a7214ac6cf8df717860e8c60d8263176d01d6000804d80fe070a024c0010336013409c804901360e6a026c44900930134028804d000201240e1819d01f205e405186cd02c2040402c8193032a0b6c0fc829b07b600040808149150611840608d9f0a6e15fc15e83a70742069c216405980020852026c0010092070c0bc80a3080e067407c86cd02c2066c08081990292013c431819303f207d414d83db07d2013409c803303f21b3402c88cb11922f9c59381f317f608a41698623004e01d202cc6cd063201640b180a9107e01de45e8be70161013600081790146101c0008101009e05e40cc8149150611843f780c1016615fc15e83a7076a0ecc041822b034e0a641d086b103ba0384328828f0f3d0126026804900a101d62c786cd00da1acc288829880db1b3403a8099021a016441b88cb17ce02e464a825c80bb0b741d682bc80930dcc000819b0292013409c858f01f205e405186cd02c204041638287032600bc092804909761acc035878103560f6c0e04049800205240cc810102f203e40cd80a3009a04e402782c703260124366802f024a0a1c349803306e6041c2c7816100ba22dc58281c700b20f6c04c81c1076606ac181806b057207740ea8cb680bb00cc2c786cd045202a460680750df201644658bf100ba033c12c85cd02b607fc1f3832080bb173c0bd815280b3083402c40498066163c11286cd00922254464819106ae0e4c35a83b3111e09f418140498066163c3668b27045202a41698075021a20dc024805911962f9c64a825d046e02e4311802680b30d5c18c816e809301243498373044a01dc10683e905a2232c466829b17e22abc0f883230e06093c075850b03be048407b404d8002027a011c3e5042100060008023008329b423985e3170d008e000844903dd0006020804d00c2000402c80e9017604ac0af8023028e0d3452b88a5160a22b455c867b04120c5408f8283038e0624036805d02e101b653d8b05069a0b6c0fc838905e2325c076824c80bb000402682c900310136000804d00b30004011807f028e01562a9813a80a70e142a140238082014c0308053000202ec0af802307fe01744528a7b115a2ae4074812b0cf60c5408f82830b8e218c0b881f9155a325a029c00100460136020809504c1008e04480408003008c0208001000627341ff834d05ae267a016c289037204cc0ba4023804601044e7800100060cec0168207122a03f45c583f9057e347c53e847f14b1) (ReplayFast.packedGroup 6 0x1a6034802500e902ce2a980b08127000c026804f054e024a058c04f134102b60278e6481530fc413480948087174c1f4817e801f010c007400184be0002052c0e3000100de01b8000814309bc000409f8222000204ecad50001026e18b8000812f0d8c0004095876e0002049c0e5000100c6018800081233bbc000408f822a0002046c1370001022e174800081131f3400040878d860002042c1e10001020e61080008103361c000400980120b3203fc329000101f66a6800080f73804000407980120a4203bc3c3000101d65e2800080e720340004071984e0002037c3530001019e06e800080cb29cc000405f861e000202ec31300010166172800080af0024066404d87720002024c30b000100960f6800080430794000401d86ce000200dc36900010046038816e800f0c9c1bc40038036000c003801d19860044010801d00a100860008003003a001c024401d8002013401040078036015c0038051000200c46a6851d08be007415080250eca12fa02bc00100ae0a8c165800313c60d1c4d040578002006c17186e916ee000c19d83fb193e04d2026c00119aa006e00080570d86006a021c67b1b09006e000804300060cec02b88350036330c1c3862d0099015e000802100b2010c029c051009f000402980208087000400d80030676010c66182e3198e0d8c0348bb70006006c021800100930cec66182e3198e0d8c024800a80372e24027800300be01fc00081eb0676008434980311682017441a8057046a3534316862b19e2117c28e80b5082a007435884d1004a006c1bb85c71d5d017e000807f03d60b8c0278003067601cc15a8c3b16c2151a027c00100ca013c02f80010d1a011c16080a1151e079a032c159009f080c001833b000e019402e804f000207ac3498031046a35343158cf108be105400e86b109a213745bd82ce80cb0004003818100a101760b88347028d015e4ed83471331013e4ef83471339011e0d48000803f00044828976801b0f2c00040039712000c2ab800d003e09aa01ccb3b0001007e00680510006075c00f826d006701fc0248038803f00cc00f88a68067001438c401f8002000c0eb8b2719421ac41af825e801b000c000814b0041001e02b8000800b19e400340038002000c095811f003e0c5405d867b000a0cc407d8279024e0d4c02c883500ba0062002c00302560c5408f80d7000a05c413c82e1053607e403f80e8800b000c00f802d00020d4c006856b0009007e001811f025602ec019833107b609e40098161003d00ce2028003005b010c13540238c560132001c0031462245c4fe8023040628fc52b867b114e02fc5938851075e011c50685890a420bb40198bbb021a013c4f582e105f6091c0568625026600b42758c0a809f154c02c89a8808f28c451f867b040600f60278000806b074c00040238006008c014ca0d040600042498d7c80471014101401d800207ac10b40178002118c22d8645008d000e00080030cf2001c00e8493002e00044b18865009a089c2a4401d800619e4003817c802f00a433d8274801f00f44dd40078002324429a8a828007007438c88a7114a2c9c5828a7b006a000c01180170576174403282e111520cbc578800709da056c0b1810b01da1484176800f012d0196477829313c9005e000801d0e32229458280350006005c1a98059106a019414f804d000a0f6c1e8406580020d4c02c883500bb0004315805906a604fc4b1804b070e219422a83830a86123c15684a90c1e18341fc88a080b32a64000401782c2005c1ed801f07c20aec2e589de803f0004171835300ba0d8c0348ad51a3e2c6c0818c3b036207ac5ec401791262c7c6a24003800200d438c88a5160a22b455c8aaf114e2c9c00e80590bf20c9c00b80130576007c47789e513b61b643668331075e0b4c176803313c60264119862b050a13840848c4d0e06188c31286b1058a05d475582ff05ea02946a682e715261bac0014059800200d438c88a5160a22b455c816100b2017a02dc00100d6047409b890506ea11f4244405980020d4c02c883500ba0d8c02d829f082a0a341ed85c715aa150c0f884650cca28a202ec00106a60b8c03283cd02d63a7464d405b80d218ac3bb82f519c50166000805381be0132003c8a514f62c1445383e1000e22a201ac0010e32010401a804f97462edc0348039800211843f78039150500d64528b05006a08e415d403580020b8c1a98cc706c600d4024c0010fde137412f40358302000200ec01d13e619ec4fb401d8e32229c593803513da01243c883a7003a000417183531d3a0c4c0918df4809300d40248266809b2314000404980260072023c7cd01b638ba021cde10001010600084610fde2a0c005803981c615fc15540358002135c00089f10aaa37844cb40338b2e0ec416c401787c20b845828a7b002e2352014c0011406154c010899e803f27cc4f083e105c22c1453d8039002f0cbc1228016803b00044f685530042265a00bc1870561004e000896310ca0592006c00106aa258c17182b503ce2d8400b85ad00ce150c28c84751d5e0212005c36d16ad002617b8000800710041ba40018012003401a800101f20074001800d00120cec080814916fe258c1fc8333002e1c4c17586690432049423c83370016150c46482fc801b002400e800300020034000801d0026))) (q (ReplayFast.packedGroup 5 0x34ec5dc8341119623241d8862317ce214404c8665107a0ce2007c003003a0212005c461003d002600180a30002000c0ee80050022000c004801303260c9c07c86cd007e009c092803b00fa34ec1f08031119623343c0819d080e2fc4557857f0dfa0e342858d2b015d002600880030026064c193808101f21b3435881dd0c5600fc013803900fa06740fc801906760d0c02e80af004a01ea000c011000a000c05180f90d9a066c00585cb0b0a2dec0f486b103ba1ad435988cb119218ac5f38851007206742038b5303e6002400081388013004400386cd0a4205540ab800906fe0a941c0862305e5002e0068011000a000c0cd800b0272163c00a8193014603e4366800f14c61e042e383db07c2049404b806e801f001400880030c56002c09c80150326066c05180f90d9a1ac435a86b30072067420381f9002e02bc1a1801901520cd4128809700b605a40078223045d00660018193024a00ec7264017800603e405181070036005c0548091066a025a00bc003000a0044003858f03261b34092803b1a762ee41d8806d119604345f887c517d2029c02b400b800611840058a83014a254c11840158006008c0ee4011800605e2007cd2f00e20504073807f00d5003600181dc800f000c0cc40058292000e001804f010d000e0028003001e013c056867b0089001600280038006001c00c40038006016456f40078006001c0308053009e000c0398007001a005466181d700c200ca006c3f5009a01643158c4b0141001e0278007028e01540278087000e00b40068019000601cc10f801f036e020c00b808c801b001c01a802c800f0034003804f000601cc0498cc2801b001c296804f000601cc66183ef0041001e0278087000e004451c4007802202c472f80110e322294582829f07b6001c0cb803d143d001e001804f009a01cc04a8065034e0504014840501ce003403f836f080201ac19e80068053058472c40118022080c01e8028802301040348719114a2c144538851164e215c027800306fa01cc04e80750b1214843c88c19005601dc16988f500f205742a98157015a14cc4ca8c0b06620d5c1f4801080eb1c644528b05140e280c47b89db09da23d4198835707d201d40b1409d808200f401940978c560bd435e825510b608bc250836e80ef013c13a4041800600fc02040759362276c02789990e32229453d88ad15720e3c4af8c950cca188c0c180ed0cb90106027804100a101be697805900e20e740a0865a80d301a401180b280d3008c51c80230e322294582829f07b60086011804f00060164026807300de01dc04e805d140a01a404b8bb71abe008404f8161031d) (q (ReplayFast.packedGroup 3 0x1c52002cadf011218ac3288a5f0882018a000c00303ba00440018005014600540c9862b001e06740fc84070012000400581390b1203e4366800718320ddc3c088bd0ba2174c1f38be701a6058a003c0050022000c00080a30c56003c203819d0012002c09c85890a4200540c980f90d9a1ac435a86b3002602a45b08017015e012c1a180191196071c00383db08be147401b87d5091d00660088003033a07e42038bf117ce2fec332846504761972003c011000e01643668357037e071c02183db02de00bc6808098802f0134315801b0136024404784a90705004e0018011000a001c35986b5032607e436681250076) (ReplayFast.packedGroup 2 0x1a0004001868501162f72001cb390003000c0ee8001000e075c273834500a2075c00d8017000a1af43bb86bf00fa06ac033807b02ee02ac0a88088800b005c273862b03ae1c54044808101e6001422a838308d612a42fa851f004a017c024854902a2123c035811b02ed001e3158023008e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471401 : (runProg 6 (evenMask 217) (s2471401,get4 s2471401 0) p2471401).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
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
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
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
  have Z1746 := (m.sepC 34 (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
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
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h44 h53 h58 h59 h64 h96 h100 h105 h107 h114 h120 h122 h123 h125
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u32 := (R u96 Z1587 96)
  have u36 := (R u100 Z1799 100)
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471401 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3522,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z919,Z4115,Z919,Z919⟩,Z1571,(R u44 Z2446 44)⟩,⟨⟨(R u71 Z302 71),Z3784,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u6 Z1073 6),(R u100 Z1831 100),Z2665⟩,⟨⟨(R u107 Z516 107),Z3924,(R u107 Z516 107),(R u107 Z516 107)⟩,(R Z1291 u58 58),(R u71 Z2000 71),(R Z2883 u64 64)⟩,⟨⟨(R u7 Z700 7),(R Z4007 u120 120),(R u7 Z700 7),(R u7 Z700 7)⟩,Z1434,Z2330,Z3302⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3589,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z949,(R Z4143 u120 120),Z949,Z949⟩,(R u96 Z1627 96),Z2488⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3837,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u7 Z1118 7),Z1879,Z2739⟩,⟨⟨Z574,Z3943,Z574,Z574⟩,(R Z1344 u59 59),(R u57 Z2070 57),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨(R Z760 u32 32),(R Z4027 u53 53),(R Z760 u32 32),(R Z760 u32 32)⟩,(R Z1478 u125 125),Z2359,Z3335⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3651,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z985,Z4165,Z985,Z985⟩,(R u65 Z1670 65),(R u114 Z2579 114)⟩,⟨⟨Z421,Z3878,Z421,Z421⟩,(R u71 Z1156 71),(R u6 Z1915 6),Z2787⟩,⟨⟨Z616,Z3967,Z616,Z616⟩,Z1379,(R u107 Z2214 107),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z814,Z4047,Z814,Z814⟩,Z1512,Z2379,Z3388⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3732,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1037,(R u114 (R u100 Z1733 100) 114),(R Z2616 u59 59)⟩,⟨⟨Z463,Z3902,Z463,Z463⟩,(R u57 Z1229 57),Z1958,Z2845⟩,⟨⟨(R u6 Z653 6),Z3983,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1409,Z2280,(R Z3237 u59 59)⟩,⟨⟨Z876,Z4071,Z876,Z876⟩,Z1547,(R u107 Z2414 107),Z3479⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3550,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z926,Z4120,Z926,Z926⟩,Z1576,Z2464⟩,⟨⟨(R u71 Z310 71),Z3792,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u70 Z1089 70),(R u100 Z1841 100),(R u100 Z2681 100)⟩,⟨⟨(R u44 Z531 44),(R Z3930 u53 53),(R u44 Z531 44),(R u44 Z531 44)⟩,(R Z1295 u58 58),Z2005,(R u57 Z2925 57)⟩,⟨⟨(R u7 Z706 7),Z4011,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1454,Z2335,(R Z3311 u120 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3602,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z955,(R Z4153 u53 53),Z955,Z955⟩,(R u96 Z1633 96),(R u121 (R u114 Z2516 114) 121)⟩,⟨⟨(R u1 Z373 1),Z3860,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1127 7),Z1884,(R Z2748 u125 125)⟩,⟨⟨(R Z578 u108 108),Z3947,(R Z578 u108 108),(R Z578 u108 108)⟩,Z1351,(R u57 Z2083 57),(R u57 Z3111 57)⟩,⟨⟨(R u96 Z775 96),Z4031,(R u96 Z775 96),(R u96 Z775 96)⟩,Z1486,Z2363,Z3353⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3684,(R u100 Z187 100),(R u100 Z187 100)⟩,Z998,(R u65 Z1682 65),(R (R u114 Z2588 114) u122 122)⟩,⟨⟨Z437,Z3882,Z437,Z437⟩,Z1176,(R u6 Z1925 6),(R Z2803 u120 120)⟩,⟨⟨Z625,(R Z3971 u120 120),Z625,Z625⟩,Z1389,(R (R (R u107 (R Z2220 u105 105) 107) u108 108) u123 123),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u65 Z828 65),Z4054,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1517,Z2384,Z3424⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3746,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1045,(R u100 Z1773 100),Z2623⟩,⟨⟨Z472,Z3906,Z472,Z472⟩,(R u121 Z1252 121),(R u7 Z1971 7),Z2850⟩,⟨⟨(R u70 Z668 70),Z3987,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u96 Z1413 96),Z2301,Z3257⟩,⟨⟨(R u114 Z884 114),Z4075,(R u114 Z884 114),(R u114 Z884 114)⟩,Z1553,(R u107 Z2419 107),Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3568,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z933,Z4134,Z933,Z933⟩,(R u96 Z1614 96),Z2471⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3825,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u70 Z1097 70),(R u100 Z1848 100),(R u114 Z2688 114)⟩,⟨⟨(R u44 Z543 44),Z3934,(R u44 Z543 44),(R u44 Z543 44)⟩,Z1312,Z2025,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u71 Z721 71),Z4015,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1460,Z2343,Z3320⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3611,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z973,Z4157,Z973,Z973⟩,(R u96 Z1637 96),(R u121 Z2525 121)⟩,⟨⟨(R u1 Z386 1),Z3864,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u71 Z1142 71),Z1892,Z2753⟩,⟨⟨Z596,Z3951,Z596,Z596⟩,(R Z1370 u123 123),(R u44 Z2130 44),(R u57 Z3124 57)⟩,⟨⟨Z787,Z4037,Z787,Z787⟩,Z1491,Z2368,Z3375⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3701,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1002,(R u100 Z1720 100),(R (R u114 Z2592 114) u122 122)⟩,⟨⟨Z448,Z3886,Z448,Z448⟩,(R u96 Z1191 96),(R u70 Z1941 70),Z2813⟩,⟨⟨(R Z632 u69 69),Z3975,(R Z632 u69 69),(R Z632 u69 69)⟩,(R Z1400 u32 32),(R u44 Z2236 44),(R Z3210 u122 122)⟩,⟨⟨(R u65 Z835 65),(R Z4059 u120 120),(R u65 Z835 65),(R u65 Z835 65)⟩,(R u96 Z1522 96),Z2396,Z3437⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3757,(R u7 Z287 7),(R u7 Z287 7)⟩,(R Z1054 u69 69),(R u100 Z1778 100),Z2643⟩,⟨⟨(R Z496 u43 43),Z3910,(R Z496 u43 43),(R Z496 u43 43)⟩,(R u121 Z1260 121),(R u7 Z1978 7),(R Z2856 u120 120)⟩,⟨⟨(R u70 Z676 70),Z3997,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1417,Z2311,(R Z3261 u125 125)⟩,⟨⟨Z898,Z4082,Z898,Z898⟩,(R u96 Z1562 96),Z2424,Z3508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3574,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z942,Z4138,Z942,Z942⟩,(R u96 Z1620 96),(R Z2484 u108 108)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3829,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u70 Z1103 70),Z1852,Z2730⟩,⟨⟨Z556,Z3938,Z556,Z556⟩,(R Z1320 u122 122),Z2039,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 Z729 71),Z4021,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1468,Z2351,Z3327⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3641,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z978,(R Z4161 u53 53),Z978,Z978⟩,(R u1 Z1647 1),(R u121 Z2532 121)⟩,⟨⟨(R u65 Z405 65),Z3874,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1150 71),(R Z1902 u69 69),(R (R Z2778 u50 50) u53 53)⟩,⟨⟨Z609,Z3961,Z609,Z609⟩,(R Z1374 u123 123),(R (R (R Z2166 u105 105) u108 108) u122 122),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u1 Z802 1),(R Z4043 u53 53),(R u1 Z802 1),(R u1 Z802 1)⟩,(R u96 Z1508 96),Z2374,Z3382⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3710,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R (R Z1028 u5 5) u53 53),(R u114 Z1725 114),Z2601⟩,⟨⟨Z454,Z3898,Z454,Z454⟩,Z1216,(R u70 Z1949 70),Z2824⟩,⟨⟨(R u6 Z642 6),Z3979,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1405,(R u44 (R (R Z2245 u36 36) u43 43) 44),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z856,Z4063,Z856,Z856⟩,Z1532,Z2410,Z3446⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3763,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u6 Z1065 6),(R u107 Z1786 107),Z2647⟩,⟨⟨Z506,Z3918,Z506,Z506⟩,Z1275,(R u71 Z1993 71),Z2871⟩,⟨⟨Z686,Z4003,Z686,Z686⟩,Z1421,(R Z2326 u125 125),(R u96 Z3294 96)⟩,⟨⟨Z907,Z4087,Z907,Z907⟩,(R u96 Z1566 96),Z2435,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3524,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z921,Z4117,Z921,Z921⟩,Z1572,(R u44 Z2448 44)⟩,⟨⟨(R u71 Z303 71),Z3786,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u6 Z1076 6),(R u100 Z1832 100),(R u114 Z2675 114)⟩,⟨⟨(R u107 Z519 107),Z3927,(R u107 Z519 107),(R u107 Z519 107)⟩,(R Z1292 u58 58),(R u71 Z2002 71),(R Z2884 u64 64)⟩,⟨⟨(R u7 Z701 7),(R Z4008 u120 120),(R u7 Z701 7),(R u7 Z701 7)⟩,Z1450,Z2331,(R u96 Z3303 96)⟩⟩,⟨⟨⟨Z35,Z3591,Z35,Z35⟩,⟨Z950,Z4144,Z950,Z950⟩,(R u96 Z1628 96),(R u57 Z2502 57)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3854,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u7 Z1120 7),Z1880,Z2742⟩,⟨⟨(R Z575 u108 108),Z3944,(R Z575 u108 108),(R Z575 u108 108)⟩,(R Z1345 u59 59),(R u57 Z2072 57),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨(R Z763 u32 32),(R Z4028 u120 120),(R Z763 u32 32),(R Z763 u32 32)⟩,(R Z1479 u125 125),Z2360,Z3339⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3661,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z990,Z4166,Z990,Z990⟩,(R u65 Z1673 65),(R u114 Z2580 114)⟩,⟨⟨Z424,Z3879,Z424,Z424⟩,Z1158,(R u6 Z1920 6),Z2788⟩,⟨⟨Z618,Z3968,Z618,Z618⟩,Z1383,(R (R (R u107 (R Z2217 u105 105) 107) u108 108) u123 123),Z3198⟩,⟨⟨(R u65 Z821 65),Z4048,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1513,Z2380,Z3390⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3733,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1039,(R u114 Z1736 114),(R Z2618 u59 59)⟩,⟨⟨Z466,Z3903,Z466,Z466⟩,(R u121 Z1246 121),(R u7 Z1962 7),Z2846⟩,⟨⟨(R u70 Z661 70),Z3984,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1410,Z2283,Z3245⟩,⟨⟨(R u114 Z878 114),(R Z4072 u53 53),(R u114 Z878 114),(R u114 Z878 114)⟩,Z1549,(R u107 Z2415 107),Z3488⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3563,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z928,Z4121,Z928,Z928⟩,Z1578,Z2465⟩,⟨⟨(R u71 Z311 71),Z3816,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1091 70),(R u100 Z1844 100),Z2682⟩,⟨⟨(R u44 Z537 44),(R Z3931 u120 120),(R u44 Z537 44),(R u44 Z537 44)⟩,Z1300,Z2011,(R u57 Z2926 57)⟩,⟨⟨(R u71 Z714 71),Z4012,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1456,Z2337,Z3317⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3606,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z956,(R Z4154 u120 120),Z956,Z956⟩,(R u96 Z1634 96),(R u121 (R u114 Z2519 114) 121)⟩,⟨⟨(R u1 Z377 1),Z3861,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u7 Z1129 7),Z1886,(R Z2750 u125 125)⟩,⟨⟨(R Z579 u108 108),Z3948,(R Z579 u108 108),(R Z579 u108 108)⟩,Z1360,(R Z2086 u43 43),(R u57 Z3112 57)⟩,⟨⟨(R u96 Z777 96),Z4032,(R u96 Z777 96),(R u96 Z777 96)⟩,Z1487,Z2365,Z3357⟩⟩,⟨⟨⟨Z188,Z3689,Z188,Z188⟩,Z999,(R Z1687 u105 105),(R (R u114 Z2589 114) u122 122)⟩,⟨⟨Z440,Z3883,Z440,Z440⟩,(R Z1184 u32 32),(R u70 Z1935 70),Z2806⟩,⟨⟨(R Z627 u69 69),(R Z3972 u120 120),(R Z627 u69 69),(R Z627 u69 69)⟩,Z1390,(R (R (R u107 Z2221 107) u108 108) u123 123),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u65 Z830 65),Z4055,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u96 Z1518 96),Z2385,Z3425⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3750,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1048,(R u107 (R u100 Z1774 100) 107),Z2639⟩,⟨⟨Z474,Z3907,Z474,Z474⟩,(R u121 Z1255 121),(R u7 Z1973 7),(R Z2853 u120 120)⟩,⟨⟨(R u70 Z670 70),Z3988,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u96 Z1414 96),Z2302,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u114 Z886 114),Z4076,(R u114 Z886 114),(R u114 Z886 114)⟩,(R Z1555 u32 32),(R u107 Z2420 107),Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3569,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z935,(R Z4135 u53 53),Z935,Z935⟩,(R u96 Z1616 96),Z2475⟩,⟨⟨Z315,Z3826,Z315,Z315⟩,(R u70 Z1099 70),(R (R u100 Z1849 100) u108 108),(R u114 (R u100 Z2689 100) 114)⟩,⟨⟨Z548,Z3935,Z548,Z548⟩,(R Z1317 u122 122),(R Z2033 u36 36),(R u121 Z2943 121)⟩,⟨⟨(R u71 Z723 71),Z4016,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1462,Z2345,Z3321⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3613,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z975,(R (R Z4158 u53 53) u120 120),Z975,Z975⟩,(R u96 Z1638 96),(R u121 Z2528 121)⟩,⟨⟨(R u65 Z396 65),Z3866,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1144 71),Z1895,Z2767⟩,⟨⟨Z599,Z3952,Z599,Z599⟩,(R Z1371 u123 123),(R Z2142 u58 58),Z3158⟩,⟨⟨Z792,Z4039,Z792,Z792⟩,Z1499,Z2369,Z3376⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3703,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1003,(R u100 Z1721 100),(R (R u114 Z2593 114) u122 122)⟩,⟨⟨Z450,Z3895,Z450,Z450⟩,(R u96 Z1194 96),(R u70 Z1944 70),Z2814⟩,⟨⟨Z633,Z3976,Z633,Z633⟩,(R u96 Z1402 96),(R u44 Z2239 44),Z3211⟩,⟨⟨Z840,Z4060,Z840,Z840⟩,(R u96 Z1523 96),Z2398,Z3441⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3758,(R u7 Z292 7),(R u7 Z292 7)⟩,(R Z1056 u69 69),(R u107 (R u100 Z1780 100) 107),(R Z2644 u123 123)⟩,⟨⟨Z501,Z3911,Z501,Z501⟩,(R u121 Z1261 121),Z1979,(R Z2857 u120 120)⟩,⟨⟨(R u70 Z677 70),Z3998,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u96 Z1418 96),Z2317,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z902,Z4084,Z902,Z902⟩,(R u96 Z1563 96),(R u107 Z2425 107),Z3509⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3575,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z945,Z4139,Z945,Z945⟩,(R u96 Z1622 96),Z2485⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3830,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1105,Z1857,Z2733⟩,⟨⟨Z558,Z3939,Z558,Z558⟩,(R Z1321 u122 122),(R u100 Z2042 100),Z3096⟩,⟨⟨(R u71 Z730 71),Z4023,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1471,Z2356,Z3328⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3642,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z979,(R Z4162 u120 120),Z979,Z979⟩,(R u1 Z1655 1),(R u114 Z2568 114)⟩,⟨⟨(R u65 Z408 65),Z3875,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u71 Z1152 71),Z1905,(R u114 Z2784 114)⟩,⟨⟨Z610,Z3962,Z610,Z610⟩,Z1375,(R (R (R Z2167 u105 105) u108 108) u122 122),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u1 Z804 1),(R Z4044 u120 120),(R u1 Z804 1),(R u1 Z804 1)⟩,(R u96 Z1509 96),Z2376,Z3384⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3725,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1032,(R u114 Z1727 114),Z2607⟩,⟨⟨Z457,Z3899,Z457,Z457⟩,(R u57 Z1220 57),(R u70 Z1950 70),(R Z2829 u53 53)⟩,⟨⟨(R u6 Z644 6),Z3980,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u96 Z1406 96),(R u44 (R (R Z2247 u36 36) u43 43) 44),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R Z868 u50 50),Z4066,(R Z868 u50 50),(R Z868 u50 50)⟩,Z1534,Z2411,Z3469⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3767,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u6 Z1067 6),(R u107 Z1789 107),Z2652⟩,⟨⟨(R u107 Z507 107),Z3921,(R u107 Z507 107),(R u107 Z507 107)⟩,Z1280,(R u71 Z1994 71),Z2875⟩,⟨⟨(R u7 Z691 7),Z4004,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1425,(R (R Z2327 u105 105) u125 125),Z3296⟩,⟨⟨Z911,Z4088,Z911,Z911⟩,(R u96 Z1567 96),(R u44 Z2436 44),Z3517⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3545,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z924,(R Z4118 u53 53),Z924,Z924⟩,Z1573,(R Z2459 u64 64)⟩,⟨⟨(R u71 Z308 71),Z3787,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u6 Z1077 6),(R u100 Z1835 100),(R u114 (R u100 Z2676 100) 114)⟩,⟨⟨Z521,Z3928,Z521,Z521⟩,(R Z1293 u58 58),(R u71 Z2003 71),(R Z2885 u64 64)⟩,⟨⟨(R u7 Z703 7),Z4009,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1451,Z2332,(R u96 Z3306 96)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3593,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z951,Z4145,Z951,Z951⟩,(R u96 Z1629 96),(R u57 Z2503 57)⟩,⟨⟨Z368,Z3858,Z368,Z368⟩,(R u7 Z1124 7),Z1881,Z2745⟩,⟨⟨(R Z576 u108 108),Z3945,(R Z576 u108 108),(R Z576 u108 108)⟩,(R Z1346 u59 59),(R u57 Z2074 57),(R (R Z3103 u108 108) u123 123)⟩,⟨⟨(R u96 Z771 96),Z4029,(R u96 Z771 96),(R u96 Z771 96)⟩,(R Z1480 u125 125),Z2361,Z3341⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3663,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z991,Z4167,Z991,Z991⟩,(R u65 Z1676 65),(R u114 Z2583 114)⟩,⟨⟨Z431,Z3880,Z431,Z431⟩,Z1163,(R u6 Z1921 6),(R u114 Z2796 114)⟩,⟨⟨Z619,(R Z3969 u53 53),Z619,Z619⟩,Z1384,(R (R u107 (R Z2218 u105 105) 107) u108 108),Z3200⟩,⟨⟨(R u65 Z824 65),Z4049,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1514,Z2381,Z3415⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3735,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1041,Z1746,(R Z2619 u59 59)⟩,⟨⟨Z468,Z3904,Z468,Z468⟩,(R u121 Z1249 121),(R u7 Z1967 7),Z2847⟩,⟨⟨(R u70 Z664 70),Z3985,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1411,Z2297,Z3246⟩,⟨⟨(R u114 Z880 114),(R Z4073 u120 120),(R u114 Z880 114),(R u114 Z880 114)⟩,Z1550,Z2416,Z3489⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3564,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z929,Z4122,Z929,Z929⟩,Z1579,Z2469⟩,⟨⟨(R u71 Z312 71),Z3823,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1093 70),(R (R u100 Z1846 100) u108 108),(R u100 Z2683 100)⟩,⟨⟨(R u44 Z540 44),(R Z3932 u120 120),(R u44 Z540 44),(R u44 Z540 44)⟩,Z1301,Z2013,(R u57 Z2927 57)⟩,⟨⟨(R u71 Z717 71),Z4013,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1457,Z2339,Z3318⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3608,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z964,Z4155,Z964,Z964⟩,(R u96 Z1635 96),(R u121 (R u114 Z2522 114) 121)⟩,⟨⟨(R u1 Z379 1),Z3862,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1130 7),Z1889,(R Z2751 u125 125)⟩,⟨⟨Z580,Z3949,Z580,Z580⟩,Z1362,Z2117,(R u57 Z3117 57)⟩,⟨⟨(R u96 Z781 96),Z4033,(R u96 Z781 96),(R u96 Z781 96)⟩,Z1488,Z2366,Z3372⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3690,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1000,Z1693,(R u114 Z2590 114)⟩,⟨⟨Z442,Z3884,Z442,Z442⟩,(R Z1187 u32 32),(R u70 Z1938 70),Z2811⟩,⟨⟨(R Z628 u69 69),Z3973,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1391,(R (R u107 (R Z2222 u105 105) 107) u123 123),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u65 Z832 65),Z4057,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u96 Z1519 96),Z2390,Z3427⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3752,(R u7 Z285 7),(R u7 Z285 7)⟩,(R Z1051 u69 69),(R u100 Z1775 100),(R Z2641 u123 123)⟩,⟨⟨Z477,Z3908,Z477,Z477⟩,(R u121 Z1257 121),(R u7 Z1974 7),(R Z2854 u120 120)⟩,⟨⟨(R u70 Z673 70),Z3993,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1415,Z2304,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u114 Z889 114),Z4079,(R u114 Z889 114),(R u114 Z889 114)⟩,(R Z1558 u32 32),(R u107 Z2421 107),Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3570,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z937,(R Z4136 u120 120),Z937,Z937⟩,(R u96 Z1617 96),(R Z2482 u108 108)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3827,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u70 Z1100 70),(R (R u100 Z1850 100) u108 108),(R u100 Z2693 100)⟩,⟨⟨Z554,Z3936,Z554,Z554⟩,(R Z1318 u122 122),(R Z2034 u36 36),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u71 Z726 71),Z4017,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1465,Z2346,Z3324⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3620,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z976,(R Z4159 u53 53),Z976,Z976⟩,(R u96 Z1639 96),(R u121 Z2529 121)⟩,⟨⟨(R u65 Z399 65),Z3868,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1146 71),(R Z1900 u69 69),Z2768⟩,⟨⟨(R Z601 u5 5),Z3957,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1372 u123 123),Z2161,Z3167⟩,⟨⟨(R u1 Z795 1),Z4040,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1500,Z2371,Z3378⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3707,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1004,(R u114 (R u100 Z1722 100) 114),Z2594⟩,⟨⟨Z451,Z3896,Z451,Z451⟩,(R u96 Z1200 96),(R u70 Z1946 70),Z2815⟩,⟨⟨(R u6 Z638 6),Z3977,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1403,(R u44 Z2242 44),Z3227⟩,⟨⟨Z845,Z4061,Z845,Z845⟩,Z1525,(R Z2404 u43 43),Z3443⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3759,(R u7 Z294 7),(R u7 Z294 7)⟩,Z1057,(R u107 Z1783 107),(R Z2645 u123 123)⟩,⟨⟨Z503,Z3912,Z503,Z503⟩,Z1263,(R u71 Z1988 71),Z2860⟩,⟨⟨(R u70 Z679 70),Z3999,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u96 Z1419 96),(R (R Z2323 u105 105) u125 125),Z3291⟩,⟨⟨Z903,(R Z4085 u53 53),Z903,Z903⟩,(R u96 Z1564 96),(R u107 Z2427 107),Z3510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3579,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z947,Z4141,Z947,Z947⟩,(R u96 Z1623 96),(R Z2486 u108 108)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3833,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1110,Z1863,Z2736⟩,⟨⟨Z564,Z3940,Z564,Z564⟩,Z1322,(R u100 Z2048 100),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨(R u71 Z732 71),Z4024,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1476 u125 125),Z2357,Z3331⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3644,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z982,(R Z4163 u120 120),Z982,Z982⟩,(R u1 Z1656 1),(R u114 Z2570 114)⟩,⟨⟨(R u65 Z411 65),Z3876,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u71 Z1153 71),(R u6 Z1909 6),(R u114 Z2785 114)⟩,⟨⟨Z612,Z3963,Z612,Z612⟩,Z1377,(R (R Z2168 u105 105) u122 122),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u1 Z808 1),Z4045,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u96 Z1510 96),Z2377,Z3385⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3727,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1034,(R u100 Z1730 100),Z2610⟩,⟨⟨Z459,Z3900,Z459,Z459⟩,(R u57 Z1223 57),(R u70 Z1951 70),Z2843⟩,⟨⟨(R u6 Z650 6),Z3981,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u96 Z1407 96),(R u44 (R (R Z2248 u36 36) u43 43) 44),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z873,Z4068,Z873,Z873⟩,Z1545,Z2412,Z3470⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3773,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u6 Z1069 6),(R u100 Z1828 100),Z2654⟩,⟨⟨(R u107 Z510 107),Z3922,(R u107 Z510 107),(R u107 Z510 107)⟩,Z1281,(R u71 Z1997 71),(R Z2880 u64 64)⟩,⟨⟨(R u7 Z694 7),(R Z4005 u53 53),(R u7 Z694 7),(R u7 Z694 7)⟩,Z1428,(R (R Z2328 u105 105) u125 125),(R u96 Z3297 96)⟩,⟨⟨Z913,Z4089,Z913,Z913⟩,(R u96 Z1569 96),Z2437,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3546,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z925,(R Z4119 u120 120),Z925,Z925⟩,Z1575,Z2463⟩,⟨⟨(R u71 Z309 71),Z3789,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u70 Z1086 70),(R u100 Z1837 100),(R u114 Z2677 114)⟩,⟨⟨Z527,(R Z3929 u53 53),Z527,Z527⟩,(R Z1294 u58 58),(R u71 Z2004 71),(R u57 Z2923 57)⟩,⟨⟨(R u7 Z704 7),Z4010,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1453,Z2333,(R u96 Z3309 96)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3596,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z952,Z4146,Z952,Z952⟩,(R u96 Z1631 96),(R (R Z2511 u50 50) u53 53)⟩,⟨⟨(R u1 Z370 1),Z3859,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1126 7),Z1883,(R Z2747 u125 125)⟩,⟨⟨(R Z577 u108 108),Z3946,(R Z577 u108 108),(R Z577 u108 108)⟩,(R Z1348 u59 59),(R u57 Z2081 57),(R u57 Z3106 57)⟩,⟨⟨Z772,Z4030,Z772,Z772⟩,Z1481,Z2362,Z3351⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3670,(R Z164 u36 36),(R Z164 u36 36)⟩,Z992,(R u65 Z1679 65),(R u114 Z2586 114)⟩,⟨⟨Z433,Z3881,Z433,Z433⟩,Z1170,(R u6 Z1924 6),(R u114 Z2797 114)⟩,⟨⟨Z622,(R Z3970 u53 53),Z622,Z622⟩,Z1385,(R (R (R u107 (R Z2219 u105 105) 107) u108 108) u123 123),Z3204⟩,⟨⟨(R u65 Z826 65),Z4052,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1516,Z2382,Z3417⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3739,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1043,(R (R Z1768 u36 36) u43 43),(R Z2620 u59 59)⟩,⟨⟨Z469,Z3905,Z469,Z469⟩,(R u121 Z1251 121),(R u7 Z1968 7),Z2849⟩,⟨⟨(R u70 Z667 70),Z3986,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u96 Z1412 96),Z2299,Z3247⟩,⟨⟨Z882,Z4074,Z882,Z882⟩,Z1552,Z2418,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3566,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z931,Z4132,Z931,Z931⟩,Z1586,Z2470⟩,⟨⟨(R u71 Z313 71),Z3824,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1095 70),(R (R u100 Z1847 100) u108 108),(R u114 (R u100 Z2687 100) 114)⟩,⟨⟨(R u44 Z542 44),Z3933,(R u44 Z542 44),(R u44 Z542 44)⟩,Z1303,Z2019,(R u57 Z2928 57)⟩,⟨⟨(R u71 Z720 71),Z4014,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1459,Z2341,Z3319⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3610,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z972,Z4156,Z972,Z972⟩,(R u96 Z1636 96),(R u121 (R u114 Z2523 114) 121)⟩,⟨⟨(R u1 Z383 1),Z3863,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u71 Z1139 71),Z1890,(R Z2752 u125 125)⟩,⟨⟨Z590,Z3950,Z590,Z590⟩,Z1365,Z2124,(R u57 Z3118 57)⟩,⟨⟨(R u96 Z784 96),Z4034,(R u96 Z784 96),(R u96 Z784 96)⟩,Z1490,Z2367,Z3373⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3696,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1001,(R (R Z1716 u36 36) u50 50),(R (R u114 Z2591 114) u122 122)⟩,⟨⟨Z443,Z3885,Z443,Z443⟩,(R Z1189 u32 32),(R u70 Z1940 70),Z2812⟩,⟨⟨(R Z630 u69 69),Z3974,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1395,(R u44 Z2235 44),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u65 Z834 65),(R Z4058 u53 53),(R u65 Z834 65),(R u65 Z834 65)⟩,(R u96 Z1520 96),Z2392,Z3434⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3756,(R u7 Z286 7),(R u7 Z286 7)⟩,(R Z1053 u69 69),(R u107 (R u100 Z1777 100) 107),(R Z2642 u123 123)⟩,⟨⟨Z480,Z3909,Z480,Z480⟩,(R u121 Z1258 121),(R u7 Z1976 7),(R Z2855 u120 120)⟩,⟨⟨(R u70 Z674 70),Z3994,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1416,Z2306,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z892,Z4081,Z892,Z892⟩,(R u96 Z1561 96),Z2422,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3572,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z939,Z4137,Z939,Z939⟩,(R u96 Z1619 96),(R Z2483 u108 108)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3828,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u70 Z1102 70),(R (R u100 Z1851 100) u108 108),Z2729⟩,⟨⟨Z555,Z3937,Z555,Z555⟩,(R Z1319 u122 122),(R u100 Z2038 100),Z3052⟩,⟨⟨(R u71 Z727 71),Z4018,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1466,Z2348,Z3325⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3635,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z977,(R Z4160 u53 53),Z977,Z977⟩,Z1640,(R u121 Z2531 121)⟩,⟨⟨(R u65 Z402 65),Z3873,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u71 Z1148 71),(R Z1901 u69 69),(R (R Z2776 u50 50) u53 53)⟩,⟨⟨(R Z602 u5 5),Z3958,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1373 u123 123),(R (R (R Z2164 u105 105) u108 108) u122 122),Z3178⟩,⟨⟨(R u1 Z798 1),Z4042,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1502 u32 32),Z2372,Z3380⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3708,(R u6 Z263 6),(R u6 Z263 6)⟩,(R (R Z1027 u5 5) u53 53),Z1724,Z2595⟩,⟨⟨Z453,Z3897,Z453,Z453⟩,(R Z1212 u120 120),(R u70 Z1947 70),Z2823⟩,⟨⟨(R u6 Z641 6),Z3978,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1404,(R u44 (R (R Z2244 u36 36) u43 43) 44),Z3231⟩,⟨⟨Z847,Z4062,Z847,Z847⟩,Z1526,(R u107 Z2409 107),Z3445⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3762,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u6 Z1063 6),Z1784,(R Z2646 u123 123)⟩,⟨⟨(R u107 Z504 107),Z3917,(R u107 Z504 107),(R u107 Z504 107)⟩,Z1269,(R u71 Z1991 71),Z2863⟩,⟨⟨Z682,Z4000,Z682,Z682⟩,(R u96 Z1420 96),(R (R Z2325 u105 105) u125 125),Z3293⟩,⟨⟨Z905,(R Z4086 u120 120),Z905,Z905⟩,(R u96 Z1565 96),Z2432,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3581,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z948,(R Z4142 u53 53),Z948,Z948⟩,(R u96 Z1626 96),(R Z2487 u108 108)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3835,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u7 Z1116 7),(R (R Z1875 u5 5) u53 53),Z2738⟩,⟨⟨Z565,Z3942,Z565,Z565⟩,Z1339,(R Z2061 u120 120),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z735,Z4026,Z735,Z735⟩,(R Z1477 u125 125),Z2358,Z3333⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3645,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z983,(R Z4164 u120 120),Z983,Z983⟩,(R u1 Z1659 1),(R u114 Z2571 114)⟩,⟨⟨(R Z417 u105 105),Z3877,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u71 Z1155 71),(R u6 Z1914 6),(R u114 Z2786 114)⟩,⟨⟨Z613,Z3964,Z613,Z613⟩,Z1378,(R (R Z2169 u108 108) u122 122),(R Z3183 u58 58)⟩,⟨⟨(R u1 Z811 1),Z4046,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u96 Z1511 96),Z2378,Z3386⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3729,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1035,(R u114 (R u100 Z1731 100) 114),(R Z2615 u59 59)⟩,⟨⟨Z460,Z3901,Z460,Z460⟩,(R u57 Z1226 57),Z1952,Z2844⟩,⟨⟨(R u6 Z651 6),Z3982,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u96 Z1408 96),Z2276,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u114 Z875 114),Z4069,(R u114 Z875 114),(R u114 Z875 114)⟩,Z1546,(R u107 Z2413 107),Z3472⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3774,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u6 Z1071 6),(R u100 Z1829 100),Z2656⟩,⟨⟨(R u107 Z513 107),Z3923,(R u107 Z513 107),(R u107 Z513 107)⟩,Z1283,(R u71 Z1999 71),(R Z2881 u64 64)⟩,⟨⟨(R u7 Z697 7),(R Z4006 u53 53),(R u7 Z697 7),(R u7 Z697 7)⟩,Z1431,Z2329,(R u96 Z3300 96)⟩,⟨⟨Z916,Z4114,Z916,Z916⟩,(R u96 Z1570 96),(R u44 Z2440 44),Z3521⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471401 ok2471401)
