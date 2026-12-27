import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s2463846 : Store4 := (node (node (node (node (node (lf 548869) (lf 132503030849709) (lf 68725718556749) (lf 3342663)) (node (lf 1712273) (lf 16980091053) (lf 13355992209000575352874) (lf 3375485)) (node (lf 6241361947) (lf 1477224663142154248) (lf 25233924152) (lf 16644104312)) (node (lf 10920724719606218129416) (lf 132505178595533) (lf 3547567) (lf 117661166649416))) (node (node (lf 188423) (lf 12752191654) (lf 8523603999) (lf 3359063)) (node (lf 10537312403) (lf 140200551866527) (lf 16980484301) (lf 1106053)) (node (lf 14832607389) (lf 1679437) (lf 2072701) (lf 14362484822)) (node (lf 12483657899) (lf 121510330671253) (lf 3227925) (lf 14362132566))) (node (node (lf 630813) (lf 12416524441) (lf 6241787937) (lf 3408231)) (node (lf 14429642899) (lf 5033730115) (lf 69826438291503) (lf 1089638)) (node (lf 12819095703) (lf 14832771277) (lf 1720444884832075870) (lf 102264782405656)) (node (lf 11879686309) (lf 122060287959190) (lf 3211559) (lf 17046683750))) (node (node (lf 1695889) (lf 103366643761306) (lf 196819964190758) (lf 3482023)) (node (lf 6789122479188201341064) (lf 56630151028807) (lf 141303419347177) (lf 11275395112)) (node (lf 11611218085) (lf 16040730831) (lf 141304291885304) (lf 11275157544)) (node (lf 12819243183) (lf 1117012018962432152) (lf 3277107) (lf 12819243183)))) (node (node (node (lf 1204359) (lf 1080961229026328720) (lf 121510733455517) (lf 3490121)) (node (lf 1812127763) (lf 4228341807) (lf 62129722712109) (lf 3473789)) (node (lf 4093878293) (lf 119311039013061) (lf 141303956185273) (lf 17046757502)) (node (lf 128105521225897) (lf 5839167571) (lf 3195149) (lf 136352864600136))) (node (node (lf 1237127) (lf 12752044182) (lf 122610245099727) (lf 3490135)) (node (lf 14295474325) (lf 4228358201) (lf 62129856929895) (lf 10200743941)) (node (lf 2080595991) (lf 7315497035) (lf 1711436586065559612) (lf 1187942)) (node (lf 4094009387) (lf 120960574849172) (lf 3326231) (lf 138552827412566))) (node (node (lf 1679505) (lf 1531963) (lf 193520221159456) (lf 3539303)) (node (lf 18143619768341) (lf 46734143692867) (lf 139654017433774) (lf 16107217008)) (node (lf 2214846489) (lf 1695823) (lf 141304358887647) (lf 10201382936)) (node (lf 15906349229) (lf 119311441764553) (lf 3424553) (lf 17046683754))) (node (node (lf 1433759) (lf 4094124061) (lf 16175145161) (lf 3391859)) (node (lf 7969822190145161560200) (lf 98530627489893313900199942) (lf 9445818464107210014896) (lf 14228185172)) (node (lf 1368103) (lf 14966972615) (lf 3162371) (lf 139649252048936)) (node (lf 16040452267) (lf 122610245001371) (lf 3309887) (lf 16040452267)))) (node (node (node (lf 172037) (lf 1378133375235407890) (lf 139103053717661) (lf 3342667)) (node (lf 10403111059) (lf 8523341855) (lf 68727060930605) (lf 3383707)) (node (lf 10537361557) (lf 8560226109437932765320) (lf 140754200232120) (lf 11275477032)) (node (lf 8560118009301034107016) (lf 5839151123) (lf 3326221) (lf 14631469140))) (node (node (lf 79790579942186610048679940) (lf 8120639513) (lf 140202699612319) (lf 3342687)) (node (lf 47830836387863) (lf 4094107681) (lf 62129856897071) (lf 13422362629)) (node (lf 6375858207) (lf 6241755205) (lf 141304224653533) (lf 16107315312)) (node (lf 7315267629) (lf 1540282755446358086) (lf 3490073) (lf 16107913328))) (node (node (lf 918828892453732484) (lf 94905178124558541550665770) (lf 1941701) (lf 3457387)) (node (lf 10330428900450345598996) (lf 11953868503918561476612) (lf 62129722499121) (lf 16912523388)) (node (lf 270361) (lf 7449747535) (lf 140754603065566) (lf 138548666662936)) (node (lf 4228259887) (lf 119311441666201) (lf 3195179) (lf 138555109113976))) (node (node (lf 1187857) (lf 8389107757) (lf 15638012073) (lf 3408249)) (node (lf 1270031589472165906) (lf 113263121064070) (lf 9445818463007429755056) (lf 1785991)) (node (lf 10846892702916925472774) (lf 1712209) (lf 3227907) (lf 14631256122)) (node (lf 8781505959783715651750) (lf 120960977551514) (lf 3440961) (lf 8781505959783715651750)))) (node (node (node (lf 1351813) (lf 12617973908) (lf 6376054863) (lf 3391829)) (node (lf 10182728842672787832836) (lf 12819325103) (lf 16175177933) (lf 3506559)) (node (lf 12684894365) (lf 1663051) (lf 8389615675) (lf 13422960712)) (node (lf 58827831861283) (lf 1531270608053633044) (lf 3260687) (lf 136353669906516))) (node (node (lf 7379454313395251101828) (lf 2039993) (lf 1144036915530023070) (lf 3473761)) (node (lf 10268893331) (lf 1441185969645944864) (lf 61030076833839) (lf 14362001413)) (node (lf 14966595743) (lf 13758980293) (lf 140754468831420) (lf 16912621692)) (node (lf 90673421238059478307651620) (lf 122610110881991) (lf 3244315) (lf 868454))) (node (node (lf 647215) (lf 103916399583387) (lf 15906414757) (lf 3375473)) (node (lf 119307280507017) (lf 954875284611965060) (lf 1657386792527724592) (lf 1105937)) (node (lf 2886000675) (lf 7449862223) (lf 141304359002361) (lf 116559507521576)) (node (lf 4228243495) (lf 136903762026649) (lf 3178801) (lf 4228243495))) (node (node (lf 663569) (lf 12685107357) (lf 1117024664621220008) (lf 3506553)) (node (lf 120407194820755) (lf 44535120453701) (lf 203417839091762) (lf 1106026)) (node (lf 31339370061863) (lf 62127843418185) (lf 3416479) (lf 136351925076026)) (node (lf 3288703017) (lf 8389369941) (lf 3547567) (lf 3288703017))))) (node (node (node (node (lf 286739) (lf 132503030849705) (lf 68725718556701) (lf 3375433)) (node (lf 1204243) (lf 16980091037) (lf 1941613) (lf 3391869)) (node (lf 2214830101) (lf 1477224663142137864) (lf 25233924152) (lf 16912449543)) (node (lf 97318121824421) (lf 132505178579145) (lf 3383707) (lf 14631370824))) (node (node (lf 319495) (lf 12752191638) (lf 69825364418639) (lf 3408215)) (node (lf 14295408787) (lf 17114325167) (lf 16980484269) (lf 1187845)) (node (lf 2214846487) (lf 5436448843) (lf 68726792364093) (lf 1785873)) (node (lf 12483674283) (lf 120960776315076) (lf 3277077) (lf 14362165334))) (node (node (lf 9887797121271134814212) (lf 16711622825) (lf 193520355475536) (lf 3424615)) (node (lf 14429708439) (lf 5033746499) (lf 140203907735759) (lf 868357)) (node (lf 14966579351) (lf 15906513101) (lf 1720444884832075838) (lf 116558433779736)) (node (lf 12685025453) (lf 118761685827734) (lf 3227943) (lf 16107044970))) (node (node (lf 1302663) (lf 104466155389082) (lf 196819494158374) (lf 3506545)) (node (lf 7969714099905612644488) (lf 56630687899719) (lf 141303419314385) (lf 12483354682)) (node (lf 11611218085) (lf 13893198023) (lf 141304291885296) (lf 131952670539816)) (node (lf 16040468655) (lf 1117012018828214424) (lf 3391803) (lf 16040468655)))) (node (node (node (lf 9798992004) (lf 1080961229026295952) (lf 139103053766861) (lf 3162443)) (node (lf 3422740499) (lf 4228341791) (lf 68726792478797) (lf 3506557)) (node (lf 6241361941) (lf 119310502109321) (lf 141303956054201) (lf 10200743953)) (node (lf 6789194545579406164104) (lf 5704933443) (lf 3244301) (lf 138551887888456))) (node (node (lf 1368199) (lf 1515577) (lf 140202699612375) (lf 3211615)) (node (lf 7822122132367603810436) (lf 4228358193) (lf 69826572574827) (lf 10201636888)) (node (lf 4228112411) (lf 5436448837) (lf 14020088513050138345532) (lf 868369)) (node (lf 7315234859) (lf 1761367) (lf 3375385) (lf 139652339056726))) (node (node (lf 1417373) (lf 34638710399027) (lf 1941737) (lf 3359083)) (node (lf 18143619768329) (lf 46734412128323) (lf 1974385) (lf 16643981317)) (node (lf 270367) (lf 5436465227) (lf 141304358887615) (lf 10201415704)) (node (lf 8707709976289488486564) (lf 136903762043093) (lf 3457321) (lf 136355548954736))) (node (node (lf 1695903) (lf 8389107771) (lf 16175145129) (lf 3424627)) (node (lf 1269787) (lf 98531217785703672605851654) (lf 8892402629997261095088) (lf 14362001415)) (node (lf 56627600613411) (lf 16040714439) (lf 3187075) (lf 109963645616186)) (node (lf 12819226791) (lf 122060556427466) (lf 3350935) (lf 12819226791)))) (node (node (node (lf 565253) (lf 12685090981) (lf 995415378645057692) (lf 3178833)) (node (lf 84672462880915) (lf 69823216705583) (lf 13429734148749316948012) (lf 3408255)) (node (lf 12684861595) (lf 8560262138234951729288) (lf 136904768684216) (lf 12482723857)) (node (lf 1400875) (lf 1744981) (lf 3162383) (lf 14227914836))) (node (node (lf 110512261243017) (lf 66524279021593) (lf 140202699579599) (lf 3375457)) (node (lf 47830836371475) (lf 4094042145) (lf 69826572574767) (lf 13422862408)) (node (lf 86441664369572614550798358) (lf 7315497029) (lf 141304224653501) (lf 16643981329)) (node (lf 4094009381) (lf 1540282755446358038) (lf 3522841) (lf 16644784248))) (node (node (lf 253969) (lf 94905178124558541550665754) (lf 1941669) (lf 3178861)) (node (lf 10330428900450345598984) (lf 13758963909) (lf 1657386792662171728) (lf 17046683653)) (node (lf 88521290514576) (lf 5302214727) (lf 140754603065534) (lf 139648178307096)) (node (lf 7449485359) (lf 136903762043033) (lf 3309867) (lf 139654620758136))) (node (node (lf 139273) (lf 8389107741) (lf 136905372803273) (lf 3424633)) (node (lf 120407060603027) (lf 117661167575174) (lf 1007699) (lf 835591)) (node (lf 11745435815) (lf 5436465225) (lf 3260675) (lf 12483084346)) (node (lf 1450033) (lf 122060489179290) (lf 3473729) (lf 1450033)))) (node (node (node (lf 1613957) (lf 12349374612) (lf 8523604055) (lf 3424597)) (node (lf 10182981046450943836164) (lf 12819325087) (lf 16175177901) (lf 3539327)) (node (lf 14832378013) (lf 1486230763086635074) (lf 8523833451) (lf 14227767313)) (node (lf 10994520702001000833058) (lf 1531274456545656852) (lf 3293455) (lf 138552693194836))) (node (node (lf 237585) (lf 12416524441) (lf 1144036915261587614) (lf 3490145)) (node (lf 118207768879251) (lf 1441185969377509408) (lf 69826438324303) (lf 14362386518)) (node (lf 10671579287) (lf 14832738507) (lf 140754468700348) (lf 17046683665)) (node (lf 11611234469) (lf 122610110881943) (lf 3440927) (lf 16107044966))) (node (node (lf 9961593105864873607174) (lf 104466222637226) (lf 129757942939812) (lf 3408241)) (node (lf 119309428007063) (lf 1630279) (lf 141303419363565) (lf 1187975)) (node (lf 3422871587) (lf 14027448523) (lf 141304359002353) (lf 117659019165736)) (node (lf 7449600047) (lf 136903761928345) (lf 3211569) (lf 7449600047))) (node (node (lf 1187977) (lf 16980091067) (lf 61030211084331) (lf 3539321)) (node (lf 120409073901723) (lf 44535120453641) (lf 2039929) (lf 16107044871)) (node (lf 10920724719606218145828) (lf 7583965261) (lf 3449251) (lf 138550948364346)) (node (lf 7583703085) (lf 6241820701) (lf 3178821) (lf 7583703085))))) (node (node (node (node (lf 9518817198302440767492) (lf 132503030833321) (lf 121510733455565) (lf 3424585)) (node (lf 1543675923) (lf 1135011022429847708) (lf 68727060930667) (lf 3416479)) (node (lf 4093911069) (lf 119310502125765) (lf 25233924152) (lf 16912539772)) (node (lf 128104984289447) (lf 941365585509941392) (lf 3227913) (lf 13422608456))) (node (node (lf 581639) (lf 12349390998) (lf 69825364418591) (lf 3424599)) (node (lf 10537345173) (lf 17114325151) (lf 1135039063399170220) (lf 1089553)) (node (lf 4228128799) (lf 5167996997) (lf 1711436586065690716) (lf 1786001)) (node (lf 1417261) (lf 120960776315028) (lf 3227927) (lf 131955757547606))) (node (node (lf 1286289) (lf 16711622809) (lf 193520355475488) (lf 3457383)) (node (lf 7895918115861830975622) (lf 5570617411) (lf 140203907735727) (lf 1089642)) (node (lf 14966841503) (lf 14832738501) (lf 1720444884831944766) (lf 117657945423896)) (node (lf 12684992677) (lf 999917878962077846) (lf 3326247) (lf 16643981418))) (node (node (lf 1433735) (lf 1548349) (lf 1612349146650951718) (lf 3539313)) (node (lf 7969822186296669536392) (lf 56630687883331) (lf 141303419314353) (lf 13422878792)) (node (lf 1384613) (lf 14966972619) (lf 141304291852528) (lf 136350717116456)) (node (lf 11745452199) (lf 122610379350219) (lf 3178813) (lf 11745452199)))) (node (node (node (lf 1089541) (lf 3959840803) (lf 139103053766813) (lf 3195211)) (node (lf 10134659219) (lf 8523341883) (lf 68726792478765) (lf 3539325)) (node (lf 6241624093) (lf 8560262142083443769540) (lf 140754200363224) (lf 10201735192)) (node (lf 8560118005452542083208) (lf 5704933395) (lf 3260685) (lf 139651399532616))) (node (node (lf 1630343) (lf 3825541145) (lf 122610245099679) (lf 3244383)) (node (lf 1237015) (lf 4228358177) (lf 62129856929839) (lf 11275378728)) (node (lf 4228112407) (lf 6241787981) (lf 14020088513050138345532) (lf 1187946)) (node (lf 3288703013) (lf 52232641470535) (lf 3424537) (lf 1785958))) (node (node (lf 1679517) (lf 34638710399019) (lf 1908933) (lf 3391851)) (node (lf 18143619751945) (lf 46734412161093) (lf 62129856946225) (lf 16644087928)) (node (lf 2214830105) (lf 5436465223) (lf 141304358756543) (lf 131951596797976)) (node (lf 1433647) (lf 119311441764505) (lf 3506473) (lf 138554572243056))) (node (node (lf 1695919) (lf 68723570860077) (lf 16712016073) (lf 3252619)) (node (lf 32437673631771) (lf 98531217821735768159698950) (lf 9445818464107209818288) (lf 14362402902)) (node (lf 56628003282983) (lf 16040845519) (lf 3195139) (lf 116560715481146)) (node (lf 16040452263) (lf 122060556427418) (lf 3375425) (lf 16040452263)))) (node (node (node (lf 1122437) (lf 12685090965) (lf 1135028616360984732) (lf 3342673)) (node (lf 1220629) (lf 69823216705567) (lf 13429788193594314162220) (lf 3441023)) (node (lf 14832345243) (lf 8560262142083443769480) (lf 8523849851) (lf 12483436602)) (node (lf 58827831877675) (lf 1531274456545771588) (lf 3211535) (lf 14227947604))) (node (node (lf 6198790635083801870468) (lf 1515689) (lf 140202699579551) (lf 3408225)) (node (lf 10256524826167014998022) (lf 1441185969646010416) (lf 69826438324327) (lf 14227767301)) (node (lf 10805829787) (lf 7315628109) (lf 141304224522429) (lf 16644186232)) (node (lf 7315234853) (lf 1540278906820018198) (lf 3162395) (lf 16913219708))) (node (node (lf 385041) (lf 94905178124558541550600218) (lf 1613989) (lf 3342701)) (node (lf 10330428900450345582600) (lf 14295834821) (lf 1657386792662171696) (lf 17046741118)) (node (lf 88521290481808) (lf 6375989319) (lf 140754602934462) (lf 102265856147496)) (node (lf 3154468903) (lf 136903762026697) (lf 3391789) (lf 139654889193596))) (node (node (lf 270353) (lf 11658900734477227884572) (lf 136905372803241) (lf 3449251)) (node (lf 120409073885339) (lf 117661570228358) (lf 1007667) (lf 1106022)) (node (lf 95668787273862) (lf 7583965263) (lf 3326211) (lf 12483117114)) (node (lf 3288719401) (lf 1810525) (lf 3506497) (lf 3288719401)))) (node (node (node (lf 1105927) (lf 12617810068) (lf 6376054815) (lf 3490133)) (node (lf 10268876947) (lf 17114325179) (lf 139104396091597) (lf 1105925)) (node (lf 12684861589) (lf 120410416455883) (lf 8523833403) (lf 14228267092)) (node (lf 102816082665643) (lf 121510599237829) (lf 3326223) (lf 139652204838996))) (node (node (lf 368657) (lf 16711622825) (lf 6376103969) (lf 3514795)) (node (lf 10671562903) (lf 1441184869865881632) (lf 69826438324271) (lf 1785861)) (node (lf 12819095707) (lf 15906480331) (lf 139104060407996) (lf 17046839422)) (node (lf 12684992683) (lf 119311441649815) (lf 3490079) (lf 16643981414))) (node (node (lf 1302673) (lf 104466222637210) (lf 61029808136231) (lf 3441009)) (node (lf 119307280490633) (lf 47833655337027) (lf 141303419363561) (lf 10201653272)) (node (lf 10699336765825203077155) (lf 14027448519) (lf 141304358969585) (lf 14631108648)) (node (lf 11879702699) (lf 977398781112287384) (lf 3309873) (lf 11879702699))) (node (node (lf 1319057) (lf 139100906021037) (lf 13355992209000642732106) (lf 3187075)) (node (lf 120409073868947) (lf 1477224663142154308) (lf 3080313) (lf 16107233392)) (node (lf 10920724715757726105608) (lf 7583965257) (lf 3482023) (lf 139650460008506)) (node (lf 7583703081) (lf 8389369933) (lf 3211591) (lf 7583703081))))) (node (node (node (node (lf 1204357) (lf 797232803100295312) (lf 139103053766869) (lf 3457353)) (node (lf 3422724115) (lf 1564735) (lf 62129722712141) (lf 3441021)) (node (lf 6241394717) (lf 128107668906183) (lf 141303956185305) (lf 17046683655)) (node (lf 101716705222821) (lf 1080978823360118928) (lf 3178765) (lf 13422641224))) (node (node (lf 1122439) (lf 104465954029718) (lf 12913288357382309134366) (lf 3473751)) (node (lf 14295441557) (lf 1144019321196232862) (lf 1957999) (lf 1187973)) (node (lf 6375612447) (lf 6241755211) (lf 1711436586065690684) (lf 835601)) (node (lf 3288703019) (lf 118761551593620) (lf 3277079) (lf 136353804124246))) (node (node (lf 1417361) (lf 136901614182553) (lf 193520355377184) (lf 3506535)) (node (lf 1253401) (lf 1613893) (lf 131957436039342) (lf 16107044869)) (node (lf 2214846489) (lf 15906611405) (lf 1720444884026638398) (lf 14630977560)) (node (lf 15906218149) (lf 122060220711062) (lf 3375401) (lf 16912449642))) (node (node (lf 1695879) (lf 4094124077) (lf 16712081641) (lf 3359091)) (node (lf 7969822190145161576584) (lf 56630687948871) (lf 9445818464107210014928) (lf 14227767303)) (node (lf 1417381) (lf 16040714443) (lf 141304157634800) (lf 138549740404776)) (node (lf 12819226795) (lf 122610379350171) (lf 3277117) (lf 12819226795)))) (node (node (node (lf 73733) (lf 3959840787) (lf 139103053717709) (lf 3244363)) (node (lf 10403094675) (lf 8523341871) (lf 68727060930637) (lf 3359103)) (node (lf 10805813403) (lf 7969930299079227113608) (lf 140754200363192) (lf 11274616849)) (node (lf 8560118009301034123400) (lf 5839151171) (lf 3293453) (lf 117661971955796))) (node (node (lf 40134926082057) (lf 8120639529) (lf 140202699612367) (lf 3318163)) (node (lf 47830433718291) (lf 4228325409) (lf 69826572574823) (lf 12483338298)) (node (lf 6375596055) (lf 7315529805) (lf 1711436585126035516) (lf 16107044881)) (node (lf 4094042157) (lf 47834326425623) (lf 3473689) (lf 1785962))) (node (node (lf 1679533) (lf 33539064487979) (lf 1908901) (lf 3441003)) (node (lf 84626873552489231146975240) (lf 11953832472922519257092) (lf 62129856716849) (lf 16912449541)) (node (lf 270365) (lf 6376005711) (lf 140203773386943) (lf 136349643374616)) (node (lf 3288719399) (lf 136903762043081) (lf 3522857) (lf 139654083887216))) (node (node (lf 927837191354318982) (lf 68723570860061) (lf 16712016041) (lf 3375481)) (node (lf 32437673615379) (lf 118211393167559) (lf 9445818464106941382832) (lf 1785863)) (node (lf 56628003266595) (lf 8781650092566125297862) (lf 3219847) (lf 117660227125306)) (node (lf 16040583343) (lf 999920078253801626) (lf 3408193) (lf 16040583343)))) (node (node (node (lf 1220741) (lf 12617973924) (lf 1826911) (lf 3375445)) (node (lf 46731190542357) (lf 11732696719070832476190) (lf 16980517101) (lf 3473791)) (node (lf 10805813397) (lf 8560262142083443753096) (lf 8389615723) (lf 13422362641)) (node (lf 58827831894059) (lf 1531274456545771540) (lf 3244303) (lf 131955623329876))) (node (node (lf 7379382255801213173892) (lf 1515673) (lf 1004422578034032798) (lf 3440993)) (node (lf 10256777031044682629126) (lf 1441185969646010400) (lf 61030076833871) (lf 14228168788)) (node (lf 12819112095) (lf 14027432139) (lf 140754468831452) (lf 16912449553)) (node (lf 7315365933) (lf 1540282755446259734) (lf 3195163) (lf 17047437438))) (node (node (lf 647185) (lf 94905178115550791936065562) (lf 15906709669) (lf 3285391)) (node (lf 119307280507029) (lf 14295867589) (lf 1657386792661942320) (lf 1187847)) (node (lf 2885984291) (lf 7449731143) (lf 140203706269886) (lf 109962437656616)) (node (lf 4228243499) (lf 119311307448473) (lf 3522861) (lf 4228243499))) (node (node (lf 401425) (lf 12685107373) (lf 136904835670185) (lf 3473785)) (node (lf 102815008776339) (lf 1646665) (lf 679987) (lf 868359)) (node (lf 1384489) (lf 5436448841) (lf 3350935) (lf 131953878499386)) (node (lf 7583703087) (lf 6241820749) (lf 3522881) (lf 7583703087)))) (node (node (node (lf 73735) (lf 12819308695) (lf 8523604047) (lf 3539285)) (node (lf 117108257235091) (lf 140200551866543) (lf 139104396091565) (lf 1089543)) (node (lf 14832345237) (lf 13826097355) (lf 8255266875) (lf 14362001425)) (node (lf 11678351531) (lf 121510599237781) (lf 3178773) (lf 14631485526))) (node (node (lf 630801) (lf 16711622809) (lf 6376005665) (lf 3359079)) (node (lf 14429659287) (lf 4765294659) (lf 69826438291535) (lf 835589)) (node (lf 14966579355) (lf 14027432133) (lf 2089087) (lf 92369177608216)) (node (lf 15906218155) (lf 122060287959238) (lf 3522851) (lf 16912449638))) (node (node (lf 1433745) (lf 855787295844155546) (lf 196819964190790) (lf 3457393)) (node (lf 119309428007061) (lf 56629748359235) (lf 141303419363537) (lf 11274616839)) (node (lf 1351717) (lf 14966989007) (lf 141304224751857) (lf 11275124776)) (node (lf 11879702695) (lf 1117012018962530456) (lf 3162419) (lf 11879702695))) (node (node (lf 1450129) (lf 139100906021021) (lf 13355992209000642732074) (lf 3219847)) (node (lf 837756402579759250) (lf 1477220814650114056) (lf 25233924152) (lf 16643981319)) (node (lf 10920724719606218145800) (lf 101553901283135817486237712) (lf 3514795) (lf 116561655005256)) (node (lf 91882494582086001678942224) (lf 8389369885) (lf 3227975) (lf 91882494582086001678942224))))))
set_option maxRecDepth 524288 in
private def p2463846 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x160c2bd868f0b5a151444280d29297111429488410c69252603e807b017e251e11f80e68873038c030805d080e10e24a2c4a908bd24f6051821c907701f403d822b04621c3405f83cd01cd0ab6156844481c7012402280e3107610ac209483b8c32105c49e883b0e61250e1e9870c92830f4c452483b8e5a1cf428d883b0a8212d4394493f810201fc277853109d520ee040807f0d1e160c33784fd0e6a157c233883a927b038c49dc73d082e0fd449d8719127a1cd439688ad122124f639e8417079e1ca439684af0a36150434a857b0c8611b4040807b10d60c5249dc9330c66160c34789398e5a244628d8910926f24cc436c86d09f924d61e7851292670df422149318d2a24be33a86428aff15fc281492d817e039a494c0450d4e02fc06080aa8c330124022841481c70174030843707ce038c20b83f51252186439a492b8472143a30cc71d0e420e2403086db0d4e1ca417a800b0c321c641ee82e3076218842c186171216025405c80928c33020403d83db08da1c341888151058e0e5430c85790c6a1112494c71d0e4213ec1ef84fd071201f403d866f0ce2160c2bc86210c320ecc48580ad012a247e11b80e08fef01f403d822b0462039c38640e38e3a1c8448f87350fee105c1fa807d00f6249438680e701c608ac04a89278a02229c485492584620544280844510db21b4339492384ca14a23f9c7f3121524860fe817e923f018402e8049008a10ec20a855910d1247630c85790c6a24660a884448fef1c7420b83f500c201740248045087610543fb87350ab224623fbc721015a1fdc04a891c9233246448e88690e692476056872107120ecc31085830cde246c05c870d1196086c0b287110466140a48dc07d00f6017436d80c5046e03a248cc0ad0e4202543fbc3890fed245e448866e922b07f426a491387120e52488c4ab0a81243e132853c921b090c287490b87120e5a484c149088d241e44687288fb30e2427c87d90a05241618f83f29207156c29c4901851a23fe0a882b691fb156c29b48fb8462140a2fbc69b056e16062c085f691f312d422f48f788361502296c38907f20e5c3ed852c91eb08e410b48f386fa134a478c37d09b123be25a846091db0e3c2b448eb82a20342474c2370435239e1fa82c707512396241853c91c708e410d48e18ab214da46fc287045115b633f856c91bb053c2c4c58900b5236e0d981ad05792366203843691af222417e47e78d221f9a46ac48108fe0ca418d48d384ca085a3f5c7eb0c7d23460b48460919f1c84466c42b0e49161e2c38042919708ac281456b882e15aa464c8550a51231e3ee86728ad70fac39245698ad615a2462c2e3076115fe33c857f072d215642a868691871494459c8b30d05230629d85390822218a45fc34505b122f601780d491770fcc1f583c70122103407f4595881a165245cc51b0a8122de1cc88b58c3222ce2bc88b18ce213f2457c545115b1a54455c85b09f9181e3308606906320c427e48a98cee13f2453c8370ce1229612285109147091428748a188c6227e0b48224913b160c31083b09137149444cc82d0d01225e20d8873112b20541d848938cea18923f9c7f3076122463488620911f07f40c0488d85c6117a445c4070a7922060a880d486a30d3c1a8459d8026003c440457780b615dc2ce48898c7e1a44301488781fa0fca442c287110702b4423488186fa0c0a43fc2390a2521f607e826290f7126402845cf8b02173a43cc4bf0a81172633a85c890c7127443147db8fb6186a43bc2e308c521d6257846090e7106c2a24871905a18ca437c1eb00dd21b62bd863690d70b6c22f486984721442433c41f088e0d461a8854090cb20842a04863893e0142430c0d50cf216c631e85b090bf203c319485d896a119242dc57b0ce516d633e85b490b319cc33a85f090af17c442ac57b0ce613fa429c477106921462a283590a8516de33f85b6909f1404417854486af0ec41ab8540909b09ec12e484980260044424484b85ae0142424c3890731211e11c82228b9709ac294457d8afa172a422c4a300a1210e33888418d0a1a0a41fc3cb0a2520f61e585108b8f171c34748399072186241dc49709e120e62bc86710a01187611a82248aff15fc30e48378d0a186241ac2430a2520ce25785051063150c417c66f105b1a44347482b88be20a6407866e904f19cc33a865c904b10ac1e3482385c2117a410c8210d1d170e33685c29037206c2e548218b06207e3378502903b0b5418b46098afe182240dc57d0cee141240cc3d50a19205e17383b106b2117a40ac6250cea1a522ffc66d0bfd204e11c822490230b9c25b845e901f1a4431f4803868a0142305c33b10050c961e583c085830b04192831b059e182c33e85fa8c971a44325480d8aba1542405c33d037e0142404c29d0aad201e13d853c8b8f1a442e3480586ce0faa401c33d0a6d2006261855b0aa11ffe33086448fc31f8400247fd853a09723fdc095072d1fe607e83ec8fef0ecc1cb87f38fe618823fac5790c320e5a3f9c5830c2d165620580508b1316542b7c0430ade16223f8c4a908c115a62b480048fdf15642a847ed8c421fae2c1866f09f91fa62c182e30fcf18fc22f47e5853a096a3f1c42f07d51f8602d856d0cfe16523efc59500b51f7629287db8af61a1a3ecc6670d2219ba3ebc0a7074d) (ReplayFast.packedGroup 6 0x9ac3ba434386860e12378c475121919a633484f885f30be422146db805621ba347c4c5053e154a321c6f100dd18ee233845a8c4b1c0403745938cfa164a30dc7b307aa1e0a30cc017023a218a2d3c01700360ea22ccc5670aa102d602d80b50b32195c2d34325853a08a2064c0c90c7601143928619080e1c741c487290756020403d86db00c20fd440e871905c6186c39e83250836258a30dc63b0c32038c2bc87ee81930fd407180450c321c94203871d0c761cc41c4872900be018439684c709521fbc39e851b0836150434a868f0cea1a4430d86250c660ecc19284450e320f6c38680c9121518ee4b286198fb61cc430c80450e52038c1fa896d07b20f54386871908ce0b8c39c86430e7a145420d8151088a18dc31d86750c7a189434c83b7110a21ca321c739010201fc2ae880d09e21cb424185170fba190c483496d8fb61cc4233896d0e7a25c62ae850c92db1f6c39883f5008a119c3948739010201fc02f80610a7e25b426484ea92db1454241872d096a226c47bc51511ed24a628a85248fb71ca44bd87da918705a423144d983fa13623edc0450e521f6c38c82e311851f6e3ed861891871ca422f86410d0a1a0c4618738903b11b44b847db87aa2072339c6750c360e52322c5250fb60e52310c6750c350c96398873d083624ca022c72101c6191439a87250ce618841928407078e0f4c02e80450d4e01840248985063e02ac45d823904f60862339c7210c8a1cd431083cf0db6018417846218c8a1cd4434872101c61c941e080c1064a101c49485350c42087c10c45ad8cea16b2310c05d008a01840248621120a096c07f443993161a5a192c7210c8a1cd40718045009210541e58325077e0304339873d0e4a038c322873500ba0114030804910d210e441dc0ff120919ce29f83cb0db6018411c85110a26158c23982f08c0b19d430246458e4219143398045009220ec20a467392fe19cc27d85608ce725fc39e87390a2a19cc398808100fe017c03083f50a0219c434286830a4a120c26484ec927f041422246458e42038c4b683c707821b6c030864507a20bc2322c6730e621ca416d8725080e13ec38683e311f60c1c33b893f0cc2129c322496d8e4225fc05f870d13120b6c394873d12da08c441585008c8b191422f498b8ffe117a4c4c7250e4225fc20380bf09f6038c1df83e30ce61cc402f8061099211a449f497f8ce61cc439280e300ba0184024897f0ab615542a88729094e13f433b86610c8a117c16d829d063e22ea4bfc72501c6018402484fd0cee1984322897f094e1ca422f82db078e26144c3c6a70db6002a4c2c091120925fe071873909fa19c4342868307ea15442e5897e92fb146c2a1467392fa038c1fa84fd0cee19cc33086750c8a17c431b86a70db626141e380c10015261639486db00c20b6c1de846308be0bc40b483d1044a08a4386822b050e05442248983899e0aea4c0c237044925fe21c871492fb038c27e86770cc219141df82db0e52117c4bdc4a90e5925e61be897782a211224bac3b108be25ce3ff862692e30bd418a45f392ce17ca4b7c72912db12d4396496b9262150240ec46d103925a648b8504903b020403d881c92cf198432f48a789fa229c1ca496392c60ec24b2c497010201fc2af846709e12586146854292bf12bc17188950a81165e2cb805a920f129c483495b85c60ed24a8c82b09f924de24b8902923721c422248d98892232e31e863a88730a7421c48c387ea1cb442fc517090a14923fbc0fd1209188602f8047033d10e621c805f008e160e0cf825a8af3018402f84c6887314d439c826501c60fd42ab84a708721cd439685170a521a0434185830af218fc33888cb0e522344110443980c2017c2ae84c681c70fd402e86db082e038c21c895b0c421cc43fb87350472246c46c854d108e230c0628635014615e410c868310bd23663fb87350472256c07188d90872018402f805d008e0114434839f086e08641f38285053a067c131491b80fa01ec12283d90af5230e03e807b088611141be81510e321c341ea82450af5217e13288d90e720fd44b047f790be1a0c2bc86710872188439880e3082e0fd449b89250a021c6438683d704621fdc38680b9014e246a42fc8d90e72188439883f512a223644af87388b9714642e54621882e23644ad885f0aba1cd41fa8439124a1c34071854d046e1ce439089250e1a13f433786710b0615e43108683014e088c10c80ad04ca0ecc279852890bf23644ad84390e42038c20b83f511861cd4233808100fe143427783d907aa129c38687190e520544171844510be117a461c739010201fc4b384a70e521cb428b896509e2120c461496789fa19c42bc868312c209ac38a829d0aa5259627e866f0b0618fc22f82e312b9258e448863292c314a44afc5170e592576234871891b310e4071806100ba23624adc43912b3018402e843a92af203c34049558d1e254e34886588af7029c07444398af61cd421c84fc92772264294443992761cc446684390e7215ec39e8515082e0fd4040807f0cde19c42c185790d1e1a0c2a08525094e120c2b084ec918f231c27f493b919a24ea4a8c525090a1cb24a7c4af129b22b42a0457b919a1cf421c873901c6105c1fa83cb12921c3411c85130a22158c28a847508e61c4438c802f045a054422286330c6e)) (q (ReplayFast.packedGroup 6 0xff4247852484df0ffc137852894a318dc48389c10b0d293e13684910a4d243e1fa890e949b083c27c4a4b845a054415d4a4982d61182523c4670ac516162c2858a948b0a2414587e094870dec19984d294830b7451a4a3f829e042c2224a3d85aa0f241d1466d87b619b251dc4730a2528e625f82e1087221e251bc2d5074d28d61c783b0946701dc26b4a3180f21b22517c0ad13c528b61c483b0928f02fc1e98946945708fc2894a2986fa135a513c3d513ed2896044825286f30de424384d291cb09944724a23805e0bfa510c447065a111250fc5bf0bdd28764eb87de8dc314743704a1b84da149c0d5825085270a5414987de94330a3450a4a1784a2095410780f0942b09ac47f4a138a0228463388a0f9082172a506c3f90f21282e343885b141314043d94089825202240784a07805e034a502c12d024a034a501c13108321f7a440c8810e9d280634588cb088927061fe89c093ff02141c883b293fb12d43de49fb86e6111a440c417083627343d3400f8022003c44049f985aa116a4fbc2d5074527d6092844486af108c1ab48958846225443c49e9883e27a24f9c09701a927c629d8539094616524f7c41b13c527b62c987df0b2e15c42c389d7059527ae1c487aa871701cc03b818085970e2c165839493d30d4422149498e1a252439049e781d60fb24f2c38b09f1278e1c483b293c3052c15b49dd87f627724efc38909f127760a7844493b70024015432988fe0ca42404303805e0c0a305c53b0c1614da4b1c4070a7614dc0e485a712c612840288113023a0fc41d489d986ca26d24ebc3fb07ee15ba4eac37d1149274e1c5838d0ad127461fb89c0939f1c9c3798588939b0f344e5c0bf078127260b6816b0fc1271e0a485930bf527161e683a2938713f43d949c186ee110a4dfc49709cd26f60fe82b4937702fc11149b983fa19aa452c1fd09ad227644e866e8e13232c22147058b021a6a380c2e312e91bf625a85d50d26150237cc78d03fa23c237ac29505261622376c3d911491ba603c8075088d190e39286428dcb0f6c45246e38ae2183a370c28d0a891b7628e87708db31edc20d879e8da30d7c1b483148d930dec1ba85888d77146428b87748d6700b401483c28d5f0da417a46ad8a2e1eba355c7c90f9e1f04353c4a908f91a86034843a8d3b006400b821a8d23019c031843a8d0b146428a877c8cff050c062403980f600e233ec0c1044519d61ea866d88da144a335c151045a0af2005c6c9001519a635d866a8ccf1adc33446578da2199a31ec6cd0cad18be36a863c8c531b14317460d8d6618a22fcc6ab0c1917ae36085f88bc71ab42f545e18d5e178a037c6a700dd009e35285e0802b0054013401d8d3e00722efc00d0bbd00e600a8038806b005401a4037802a00da018c073003e00c2037c6a100dd0026004806e80171bf4005466b8dda002a334c6e90015199e382800a8caf1c04005463d8e12002a317c6f9001518a6372800a8c1b1b7400545f98dea002a2f5c6e10015178e371800a8bc31b64005406580ca002a031c063001500b6016800a805700ac0054027804e002a00ec01d0015177e34e800a80cf019c00540298052002a021c5eb008500162f580048b5317ac2d445c58bd6171202dc62f00b515d632b85748ae7195c2b945718cda15c22d2c66d0b49168633685a08b0b19b42c245d78cfe18322e8c67f0ba1166e33e859a89f319d427c45d58d0a19a22c8c6850b2116fe34285e28b771a442dd41b98bf206e20aec5f902b916ce2fc85b2826718f409945bd8c7a18a227cc66b09f116ee33384f884231784108459b8bbe08420dcc5d7037116462ea81b882bb16fc0ae41338b7a04ca2c6c5bb0265016e2cd805a80871644021458b8b16010a2bac58d008500162ba80048ae715cc00245718ae20012176c4a91119039e12380e683ff01dc0ff409b8022026a05bc021016d05c6011817085d3009417442eb804a0bb2167c02505d5004e00982ce8583004c1604031801e00c21bfc07906fd02660088098936f11b449a434381020d0a4a4c3d3129122fe00d88be85eb00b417a42f3805a0bca178c02d05e100e60138038870b02041c2438781020e1a055c0170155081e03f8206841701fc105415580fa055201ac027006900de0138036818b00a406242d980360b62104c07f0411054e03e815282eb00ac0ba49b586720c7a4d9c46f0a251986274836109e1194633086508d071a0c28049b1904223da326c6850c9926be169845a8d071a0c33845938b26016a4d6c1bf033d0b461808303057e0b424d5c4210a89163e021862f0b1d26a628b89a7890a149a4d2c1f30321197e223865f0cc218e24d1c52913432104311497b92f6134a4cfc89910bd267628a85268adb15b400249899312111a4cdc8f712aa1352073c03307b6039a341c6850d06149a4ccc1bb04b5265e0f28262932b12d42a04993890a1e524c8c417077d263e2158556931b11bc287495389a618fe4a9863e931711dc49a498986e20c524bfc4d512f7149c4b6c8410cb521ee24d887a92c7101c29d860b87da0fac0e481130c16014249fc2e309fa245c1db49078d0e18dc1ff893f0a512216212854490df07a40cf44118822103c02848298832111c1a683b0903b0514153480d86fa12a424284d28fdf20a423147dd8436085c08e80aa8fb7) (q (ReplayFast.packedGroup 6 0x256421b83f101fa1c5428f88e10e720fe426d464580c20324024831f00be017456644db890a191221cc04900c20c7c064805f00ba10e420b8acc8873136c39e84390e620df4394872d0952199406486f10e72156429b848309a61974331892f11960bb4223872102a2250a378c37d101a1974331892f11960bb4221872107f20f2c38e44db88721cc41be87290e5a12a40248061063e199406486d700e21a8c28d856b0a8228e434a86970d3224bc4b388cb05da23bc1bc84d309ae110c22387210912073c08383d30ade1c340a387de8873119c55a84830e5a259439c851700c20bdc178866508721c841e583d30e3a1c341fc85250d0e1a0434585ad105a232c26d873d0aba143c1158151088a105c37883c70e2202b450344db8092018418f872d0e52032425a89908873119c4b287390e5a1ca4040807f05c6136c277855d0e7a12d421c88f689b70eac2338ab508a20bdc4c386650192136c45183dd15ab028c1d44ab5810201fc02f806109d613c42ae84c894e71ffc34b88f6932315ac2a046658192199438e83a500be01740308049063e261c0478ab48037006c15b46658e5a1ca4434808100fe01ec02f80610cca1cc42af855d08ce1ce439e84c909d6145c25a848308a20fe4539892905e21a0441688f70a82264439049498e2a234e07e83f08ccb1cb4469873910d2199439484a9010201ec1fc8ad310be1c643438315125e21aa469c8690cca144c39687290192020403d80610ab21cf411e871103fa234c38c8317062a114416d82f50a7a23e41d582650c9216044a448d386fa1ca439684a9130e020c36b80710d4607f426b865d0cb224bc41688f908c2244416f82e108422722332c7290e5a12a4064844b08da11bc38c871111a61ce429e826503fa0df426b865d0cca24bc2c082ed129319ac4a448d388de1c4422785090e521cb42548517090a07f4469897e95a720341fc865b1082217a568c5ad012a03522b9c38907ea15fa108c57304212b3e24184ea959b0fac3214acb814e0e92564c27b04b52b1e11280170445287e50f82509507086c10b811d15052b1610b8ac384ee09e40284a838392014252cc1d114b10e3e40788910fce0ec41db84bf071e0e445414ac187ba00d41884abf868e04840284abd9382110c2228373020a162255dc8550a522ae621e8a98956f150c428806f03a61f7a249c0430caa124a53dca7b07d92ad61f88642946b07ec2c44803857e28d2003c007100529be0038a6e908b001c422484b800e212a305c0070c1527c600389f093b7001c4ed4065800e0192348c0070d21018e00380628053001c0144067800e019a015c00700551ace00386b2805b001c0164411800e104243dc00710f51f7600387dc9183001c4604863800e218a2cac0070b29202e003880a80a3001c0284ab38e422abe21586428fd71fac17648d785c6235c4a24aad83860822543c231150d2a8e08980fe91ff0b5c1d448e3800e00a40158812913f156c2a946d583f219aa366c13b01891b2617883c68d8b05a405682288d83030c1144423884621e235bc1ed0aa51a9625a897c8d3f02b444f469d852216222f7c55b0aa9169e1fc891280df049409385448033155c26e8554802f07ac0ba4007800e1b3400b801911c5006e42085ee800f001c360400d89562582003c007155a178c34e80170032003400581fd09fe19dc33d89670ffe160400d86c50952122426b846102da29dc36482bc8037001c55685e30d3a13fc33b8967001a002c0fe84d5095218a2006c6c5000e2ab434e86a50d3e006c00b800d0032141433886770cde19ec42087ff105a160410d821d046e09942fc806f0daa12d455785430a8223e44b08291051e0d542f085931546195c3418529091a122c1fa85870752100c35b406f84ca1a7447f85a700dd23fe132828711fd01be2a9855500de13140a181750451169e003855b0cae169c558c5170a511a76115869c955f001c28d8628955b005c00c8aab846a086a554c1d9039e0ad2553c449069e0dfa552c4d105792a8e00b8019154309ec10e4a9f8a2e17520d6c1ad056916161e683a6806316140184a9d86aa117a54dc19f04c12a662808859056d2a5e255897c93f710644fd4a958976164a549c1e5033d245e48b83b48bcf15d42f34a91880214924fac41d13e91b26352869f001a053c0a586c8951f105c2ab4a8d8576041415a432d86560cb44894103951a0adc083810312152a36086810912152a2e47282b48b4f001c1fa83f90b4e199a4b0c51d12c12a262eb831a950f054415b85f110b623ea037c4c5098601ba542c1fd02f52a0e23180b113912a062628a7f8546154a53ec13d07e529ee1b283f094f3029c10c4a7784ca087253ac3b512e6118a444c889060129ce239831694e30b9417387e094df0a041418050900714e429b82810506200a536c25d037a098a535c4d3104f209c27f4a6983aa05640cd49ad84ba09840f389ac94cf08e41104a63804a298a532c3cb077d298e2b78a5e94c318fc26a4a5f86aa04c43ef42dd871e0b741da484b874a0e9c090884a86d30da41784a5b94b61a224b4c38912d20eca044c5b50111227627f838911392976497888c94b7259c2694a3380f228ca52cc4b30a852116250884494af0b3417e4a55804a00841da4a538086185250cc22d1431293e527826f0b0e) (ReplayFast.packedGroup 6 0xda028c04500a124b611d892c95f30114204840500a1046e053811b07492bc611b80a715e103b62c580ed0b2d2bde11d89ba95eb071c10e4625808a10bc218862495e7154c5038228958701145614af194f2086c577c1c5147f04841424665888628fc3324aed86ce2bae1f9882507d62ba608a8a5c938f0a7c12d81e90aad0b4616889c7088d2b9e170837306012b9649884608a8f12bc2a3887495c710141f84ae18f6e14543da4adf808a00242f04add823e086256dc0c10451297609d8a5c95b3130c2a84ad78d0e18844894acd829628c255ac3cf12dd2ace4b0889900f92abe44c86e092e725cc2304aa586760c7a538c3f307d6045407f4a5f8096105252ec09101fd294e02280090051293e20e899094730d6c19b8386946b05cc110415582a6055408b803301c9286e0f784c6942301140048656940f07b44edc04513b5273e0128a709393146450d46fd8a361bf24c8c0231391261e35f89ce84df14641374981804a297a4b7c36305e1259602280090bd51b3604886cc8db7011436d461f8f361f544f787a88b6716cc30f495d847e19b24acc2c708b5254e2d685c901a61a7c0be48dd829623724a4c529088a06dc4a1c06f157924e6017822d0301247e1be84a912a60bb2470c41b1221233e14e8220919b205443948c3817e260245cc05d158d21561fc8855125122d620f88789143029c447c24104351f7611a82168e7b0f6439cc2470a251cd60d981af02f5179e2f382748e6308c404b84a50e5b13cc2bf472984ca1c9645985288e4324bc46145479262151a38ec93b0a851c661fc89288e2b106c1c483f9076226844944711836206dc15e470d866a0cbc22446f18182024a36bc6951126278a351c107056d191652e86948af322f40ff456b8a8a04b41d944cd825a1622252c273080614a21abc1f71469049614e822281930e2445340bb845e140a040c891105a0d5a03fc02f045a223a03ec51904d6149a03dc271056901c61a7835909a501860fe82bc80bf2a94223405d843602343ee404983620ad2023c483099a14f413282b4808b0124030831f00be017402283f5159a01141fa86450d2a1cb439480c90e6a02ec390804708961a8c39880710fd61c442388718808f018405d82f50e4201141fa80c90e6a1ca4024831f130e1cb40238739010201f403d805d00fe1cc43f5871906220c5416a843707be0fc40478091123d02ee20b86450d2a011c39c805f00ba0184092807f0175049620b804507ea191434a805f00ba018422586a301771cc449c8aaf0e7901163228695008e1ce4092807f0e621b5c022856b0e7a1c8402f805d00c22abc36b87210e521cb40238739024a01fc39884a901921cd44c384a5077e0f0416d80bb08be1c343ff867711f512963228695008e1ce4092807f0e621b5c022856b0e7a15e42ab82870e421ca439684a90c6e17c40648735130e020403d8061094a13f43868677046205443ff8449056e117c1be826505b61c6429e8451062115ae0248061063e1cb42b589108daf01841d582f5008e1ce4092807f0e62032439a87290e5a020403d84fd0ce219dc41b87ff05da1c6418882c705aa244c38e407f810201fc02f8061092e13ac278855b09910496322869501921cd4394872d008e1ce4040807f089613f433b87ff024a1cc423487190d460114171845f11f2129c39e855b09d91a8e0248061063e1cb4023873911fa1cf42b5896f1171049606487350e52191427e86770ffe19c441b865d130e020c39680470e721b5c35184a908be0494022872505da0b9420387190e3a244c2388a4300261c442fd8a490ad1049639480c90e6a191427e86770ffe1cb4254845f05b618dc4c380710e2211c438c82e30e4203041e384171265038e0a382b680e3011c39c844b0a7a099439480c90e6a191427e86770ffe1cb4254846102d2117c2f8898701061b5c03886a3149205b40fe822f057a0ad4092828714e208a40608720808f011c39280c90e6a038c1fa80610092261c3fb87150a93284427e44db916a0e5a023c04700be01740308049063e2b32252c3d101761b2221cc0c1078d0ee604783ec808f011c39e8515082e0ee4337882d12de15021dcc0c909fa1cd2023c4390a42011c39484db0e32020403d846908a20c4418b83b90d5d011e02380490949136e26d8439010201fc22584ef094e032439a84fd0cee1ffc44688ce89b710e424180c90e6a017c023854d09fa19c4420872d0a2e149c132826b0b061c5221cc4390e62136c2a486f10a9a1ca40648735082e017c02e806109fa19c433788411122172c38a88a10a5213cc4628ab29143017c02382650b051bc60648735010201fc02f804709da153c396851709fa19c4420852904ca160c2e587148a93136c2a488cd07f21c741d183a901921cd439084fd0cee1ffc17b83e101be035c39482e31141136e21c873112ba136a332ca5306fd191606488ab0e6910e60308049119a0c7c21c89868a93017c02e8061155e018422689b5130e136c398843981061cb4394872100ba018421b84391291136e040807f09d6152427844398a2e032439a86d700e21a8c254848509fa19c433788410c9a1f9c527847f05ca06642b440c9810201ec02e806100920324332872d063e261c21c8719144e0f3c236871d0e420bd41c48311058e114455a87310c8a)))) (q (q (ReplayFast.packedGroup 6 0x2545d78c0304520a1c35484ff0ce219bc41b882d170a242c3d587a10f4612d45a2488792de221c0164c17878e3056060802898271ef447c87c49807300c0ba4c1194de2d0a5bfcb7f15af1e643bc8ad70f4d303e263855697c32f843e94c0383ca300a606c8ad17f9302e1f38a6d15f130265ad8b6e980f08d410c4c05905a22445e9878d0f561f044f588c497a72f4c2a04c0198021e1a601c1df03951fb63c387ed18031e543dc87a317ff0e2446246fd87121bf25fec4ab0a812fa65f4879697f7193423f4bf597ea002a030c7c300c21d824cccac313322dda5fcc2d716ed2fde33b87ff11f12f5e3e887d50f7e1ea43e3878b17ae13f25fac7eb0c512fce254891497e30fe43ca4ba180562e84114823717e1255e4ab89a697e32f0406246a180da1a825f7cbaf158d2eae5d58b27136a2fb60358b5297d72f9c3c94bb397661ea25f4c3f90f992f9e1fc87be97cb1e243e987a7166621cc40a88c4955f2abc2e54be38d0a14a25f0c7791133172c44c896096ff15245bf4bdf8f7e1ea4446878a97bb2d6c5ed8b8095af2b5c2e54bdb8a5214943ed84850b961dda5ecc99108c528663ba87c70ec228643a54bd7896a20aa5eac28d0ed52f4e2a28b9d096a2f0a5e8c48509a92f3e1328095043925fe4bf87ca979b1dd4477877297970244014497f92fe1de413587d097931de414686a8978f1f4c27e86770ffe2d425e2c77b07f21db259ac9eb16692f0e14687729783050c5e04b3396661f4a5e0c13b07dd27ae4f5879c971325845c4877a977f106c3b7412b84ae094409580f0977b135c0d884d297771d0c4dc8758977301843af482b85c620aa5dbc7930f1e23143bf4bb58f7e1ea449f878a97670fe43c74bb194de14f25d7c08d00512eb60b082168d67030435941bd837a08725d5c3eb027e0fc25d4cb5304392e9e52e8228974b1ea43df88c50f152e8e3d18b9d10e52e860148222827f04fc5a94b9f851a1dea5cec28d0ee92e6e00480fe89572e6c25784ab0f712e6e3dd84b50f852e660f381e103952a6e14c8a9a914f13cc4534b9788361e8a5cac6a5091612f44c34b938d4a2cf25c8c42b077d09f62ca827d171f15944f84b8d8282294a5c5c59504fa27c25c4c8f70edd2e1e3cd83890f512e163ca879d0d4a1e4a5c1c11f024208725c0c7c70f161ea43df82ed0f992dfe3b68b4b114d20e641c891290af08c442b4b1b83de2c6a5bec56310d12dee27e8671108214a4543875096f301b41534b7795860872094c1290b1124c649886a494c307f4254848514c12dd6004836511a52dce31786670cd218a430682b10bd52dc63fc8b6907d52dbe29483f90f2a269c3cb4ad38f321f1456987d085630e24158433986720b625b3c3c116ce0efa5b6c773095e1dda569c7890f7a2b4c3e546a98fa61f143c487a70f7a1a94171893111f1003e00786a896d71f2424287ce96d3019c4da4b67818200b25b2c3cb10d11c1638286e096c71f1c25a87be969320b4448854509e6146c3c38b490f712d86004800a96bf08bc2f14b5d96ba147428d877496bb1df428f87c896a7023c5a94b5b8d761dec28f87c696b31a2403e4b57809a013c14247058e0a28625a3cb37168d2d56342851d0ef52d1e5a387d496a7044407f4b518f561f0443b878c91af0df446b4b4f85da18fe31f880c92ff1ef43b287790f8a1f4428f81fd095212144bf4b4d8f2e0e243d24b4b8ede0e243b64b49918a1e8a5a3c5150a361f1a4fec9fd0f892cd63e987d5166a1e725a2cb370a852d0e10b821d046e02aa5a0c243042d2cfe3ea841b0f512cf620d87a096771f3c20d87a49673146c5834b378a2a145c3e44b3587f2229a599c41b0f4d2cc62b28536965f0c2419f82d887871934320436987860da41e04b2d8292111409780d2965705b4594c4b908c1127e140849f0a712c9e53d89b507e12b2e53d83f1136a0ea2413c22f03fa209a2f4c3cd159500c60a7815100610a5e2f482968b0b029c2c24acd959a0aea413c82711e126f611789bc964b00241518af2964700ac114489f898a227a590c17304512c7e1d480d707452c7621c8435087210cc00446c1854a1b0258dc1e109d92c66004862e962f06b40fc818093e705344f94b1583fa25fa589c0090cd12a5604280b694af09a451849e78ace155242bc8571609246e1fa89e6841300d418a41c1831e06340e08208922f08d451a4701897a2a52347c32d14ad0ac625a8700855f0e2448b84fc855b1a3c2a984c314a50aa620d851507f20abc29482a90a0219bc33c882d11960ab443942a988360aa4158891b10e50abe1fc851508361a1c340868b10b620b4465850110e60abc2224b1189ca13840e54b0f88ee0f5441a4b0d846a2a0a585c2310e952c2628f8770881f14e429b840f14dd2c1e25a896b11dd2c160fe8a4a960714ec29b849d893a29ba580c0490ade2ada57fc035061d09fe13f827d00a12bf629d853704fe2112024c1b7009106b60d981ac95f713fc417c82f12c12afe2a9855503d20db40044045808a2afa541c04515052b160228ac4958301145604007808a001a537c04514dd2116022884490970114425460b808a182a4f8c04513e1258e0228962801301140044411808a104243dc04510f518660228618918301144604863808a218a2cac0450b29202e022880a806b011401a4037808a) (ReplayFast.packedGroup 6 0x5342c4424d85161f7c1ff856e81c7118422f816905c20b7c1148991050e038a125c3e508d6092c3df87d10f8e0b141158b9f0e59092e1f2846908d6092c3c487790f7a1f1425a87650e661b2c162822b046e18f43a7808312c209ac14686950d3624bc2c08c1311de0adc17082df028e2642125c4fd16b611a423586770cde1ffc416824b0ebe1d843ab84b511f2150444682db082e305c3ad424b88d22d6c406867b0b0219bc4168671108211ac12587b9049a0b16227829597de086a126c22b046e2f0c3a4896104d601f415b814d009221445ca424b96b62034337882d0cee1ffc338824b049a1e8c20d858485270b245ec424d8d861bdc395867b0b0219bc4168671108218a40608ac7045608dc3ed8b9d0e961a0c5f182b5056e053419a8b008497210425a88f911de1a942a0802505b60d5414a8417182e092c5f1899d066a1234126888d075a0b943588717153e083c4c8424d8e3e1ae41ff86f484970d5401284b50c9a092c1268a9f09020ca41d682c506361c7c2eb8292901b19bc41686770ffe1dac3b98775096a23e4446854105b61dbc3f6c417182d1cb641086a48dc712ac2a146a9882e1f2c3e987c512221a5c4b3880c87d3193423e43e5889605aa178caf907d9084600c84690856105c22782f1168a0f94108826507d2098c0cf81e5045202b435487d10f8a1e643d3851707f2268c4f146a989fa19bc44886a9176615fc355c93f13c61e4a1f4c0fd07d22e82108c21115350f960258a6d04ee03f45a142f1803210ac20b83f505e20f9c1f28265158609dc1318ae3033e079411480ad0d521f443e287990f4e2ac44d089e28d531fb427e867110822ac45da457f8f160fe43bf443996ea1fe21a5c42f15b10bc612e83e7003109f65c5853682d70bc40b5827d16610bc60b5846b08d2113c17887d30ed218bc117880715420fd42038095175e02743ce857f07c60da44f542f1889e05ac23482f10c7a03f44038aa1109a101c5d7809d050e0f8c1b486a885e3113c0b58469100e09ec55083f5080e085c04a822b0a0a19bc41682f1082e0f9c4268287170a1cb42a242f185e2019c07e884d07e60a1c4b7843906950bc6178840b080e1fdc60c8b72869720b45a48b3d0d4a2e5a191c80702ce16520b5c16b168e0c8c3e987d50c5e22c43e48b6b0f9e2104326885f0d560fd418c88d286472d1c0b584ab12d6105c5fe86950d261a5c497864d12ce265c36586ff0f7a1f2c3e887c50c7a304c5838485010611f423f84d306960c8c161831b02b21b8a4b5c4ab12d6267a44dc89b0a8525ae2278a5f04562b1402789d112d611c45af4a5f895613fc337882d0a860a1c4a1882a940b2be41d449d181fa306c3fc499f8f961f443e2863d12861fe414383f5133e150a4b5c02900ce17ac314802d00c60194306800b078e25aa406c7bd0f121f2c3e8880d0f89265e5a38417181925ae3f58b1292931f1c4a287cc928703f43fc8a6d04ba0fcc57c8121110f0cec20a482b80522c8a3c3cb8717491bc6004863c8d9325bc1e342d194a61b220b5c2d108d21e3423587690fa61f243e086d30e7605ac20b8b470de21e1c3d58bc705c624fc27e866f11221f9c52088c5096e0e444c88123016204b43a9822f153208dc1328a788f0f10a42168b19053218bc07e899715b51bc63e087690f3a1f4c27e86770ffe2cac33c88cb0ce221043ea87070da61cec20b83f90a521494222848d02962af2168c16b082e2d1c234846b089a0b443788417168e1e1c2c287270de61afc3df878509fa19c43378679108220b4465888716891e1e20b882a8de31ef43c487c50f4e12d44b5888c8b0b13f433b866f0ffe20b444885410a8a21e425a872b0d861e1c3d1876114820b8c49f8b3511890b460b58b4708d211ac226894305a218f407e80a30de10b462c28393082e13f433886770cde19e442d88410c0e20b42d888cb0a82151437481db129212ec25a86f30d7e1efc3af87850e92241c4e08233005e221c50282d10752261c04a848d01aa11042924949882e1ba437b86c30f8e1e1c44383a9014618a24a1c469168e05ac20b8429085a20ac3de87990fa21f141fc84b5160e15040b486991196110c31e856106e22b6c58d8008905713f4338866f0cf2216c420882d119615042a2882b03b612ec25a87bf0f0a1e4c4838be70e322744222848d0296261a443c5450a82076c1fa8af90a5211140d28942905715142a081db0dd21bdc36187c70f0e1e541fc89490e3105ae0b5882b14be18ba415c16b08d211344438a5f168a17ac31484b5105618f25a2c3a30752029c1f0482b880a2be40b38ac504561834334882b09fd2cd6096839117b1297e07e87f90146306c202816716ed221e2348887182d084607e82108563013c52f421180ca160a0b5cb4708d211ac1248c1f05621b4c38387c10f3a1f4c3b48bc70f1a1eac59a822f02d60b8c3ec82c9055e022c10842b1983e11a45a287bd0f321e243e287a716660ac25a2c469183e2d143fc8b7396e6106c3344b4588d611a460f84fd0ce221045eb8b4707ea14a41328b45089e2e0c5a14b4587ea03f41f98a9b06762d1260fc469183e0fac4b783c7077e02fc1f14c1f889e2e0c20a804f183603f460ec029005a0f1a60dc3f306762b0c54dca9b04b9306601483c6972b01bc5ca4b459586059c562821d0456)) (q (ReplayFast.packedGroup 6 0x118c36283b6826b11a40718135092e156c47e890310021654205840d03860e1427684c50032241418f8a7c826b038c0d68018821f04d40878b9a8373059c57c8b44835b038c0d6899f08d213f433b87ff054a0a8c0dc425586760fca0dcc34b0aa22c4c0048965094e2b8a0d6c28708d211ac07184e109fa19c433b866f0cf620dc42086070ffe22442c0872d04aa1b3c38187370f7e1dec3e3879b0ece08bc59582a5054628441a48729132e27cc1718103083a1a3c3ef856f03f2065402481ad04ce06e212ac2f309c2038c235846916b613f433888410cee1ffc2df872909c62c345e289970e5a0a1c1b782650a5e0fb4075825508f62234443c3f90f25138e5ad84fd0ce22104294826506df0a942278ba907d90bce07182a308d2038c27084fd0ce2210426e84e308d61ca415283f5089e0bcc4d08b83110e0dba394c2c5046e0f8c5b344e1850e11a4235844d16b62cd457c84e10ece1e2c11785050cf219ec2d885810e522bc43a8472982a200bc15b80d502ce2f3a270c44d166a2be41fa84e11622059c3948b989623113459a88b316212cd61f683a9027a2d4a588c3f515f214a40b3826503462c42598c4c50aa52c5e15282a306961bc258ac2a30de12b6639388b191621c5a156c29d055a2bca4cfc42b133e2b62586cbf10f8d227e151889e933f267c094834b003213145c64b078ee61dbc3b58b4b11892c0625384c512ca00245898ae3911a1832482cb9b12092b66215899f0696006426282d10856050409e86c907e52b2e04680c4820f041c54fc02f03fd1b2609486c895132a241f649a180122682544cb530751297e1c284ec93e71efc5ff879a93c3038c4d3c29d0031268e00486b0824f012c09349a18dea195a396c78b0afe1cb2297c52f0a4e14645e2499f885615424cbc7a91766172c3b749958a9a245a358c6570d621bd24b5c237043117de2fb86a492b7102c29b42f5863a0bd2187c387061d1cc613287dc8807100c398411987fa24a208bc11702320862460c7410b961d42431cb2715a9055e3be85cb07f21e72001c003041a055c095411f87e6047c44341e783ce097230cc407118214dc431861902262b2a4abc51b1329242604a8aa0917b106c3c048b180f201cc38f82e3060122ae45686e0905f09dc5d6480d82c21f723edc067063d1cfe2e587728e5b172c3b546f58b961782358c3f90ccd0f9614783e48d53010c2b786150fbe0dfc48446a385360a64378469d80ea01dc15d45e38012178a327c61306fd179e28a841f08421f7c2b783ff04e614a22c4c67b0b0219c442082730d4614a22c2c0250046118a260c4c1099b0a3c2a1407b83f201ea1f4c56f0bce27843ef43e5894a1a72183c0ad01a50a0e5868b570fb9053611782310e7d038e0a680e3044f089c4228283171d05ae13d87dc829b05343e980e3092e05ac3e0846b0ed208bc234878d0a0a19ec2c086790b6219dc3ff8607092e11343e48b2b060e14f45378321058a099438386d30e7608dc10a8753075200bc0a8866b0f3a2b9c4f982b701a607e42664307892e11ac205859514de059c24f8b11043a068c5d78c0303ce08a20a6c3070f8a0f943bc814d0f7a12ac4b086950d2e24bc4b388ef02d20fa40b28aab175e18721f4c7cb01c61d940fe84d50906089a183c8ad029a12ac1f28b5d01c62f4c3718417173a0c1c24188450942115c206828315060874115811107de141418c83e90ce10c1e0a680e3044f2e3c537840b166105b63288696829b0534071849702d611a423586cb0dfe1ccc3de87790eca1e243e28bc9051a12d435286950d321a6c2e4892f1196160460988ef14920b7c0b482c5044e230c31e822b082e1d3c041802f120205442b88b1704d228842c5414d81c6125c0b58b5d08d211ac0b684fd0cde20b45e98417029a2cf45d184b5105d05361628c17046e25bc1f58b67080e0f8a071c3e501c605343e9877d0faa1f3c28c830702ca1f7413287c91166269a183c14d07ca038c3b487d50efa14643e787c10f922dac254824c85bb22ac327414d829a1ef407187cb095e1f441f28b550f8a0b7423887890d52059411a821704ca255c17682270f4d0b76071814d0fa20f945aa87790eca1f2c3e284850f7a12bc126c26b162908ce1eb87d6829b0534071823309f9092e05c8028846719bc41684ab12c1089e4358c16829b0f945aa814d08e205b640684fc829b0f943bd8b5501c61d5427e87730eee12bc33886770cde210432687ff105a150c2a08773095e1c4c5e6877502da121447c885f08fa260403882c3064e2a22038c07106aa197449788f8825f12bc4184129878e0c1c1e0412781522812083c12f020d042e119802f0162140c3378679112216c41db8107824e034a071c3e516b611a4235824b0e761b4c38387c10fa61df43ea87c90ed21e340718bc70f5605b427e86710cee19bc33c88410b7e1ffc44885b1111a12dc083826b17c6149c19a848d08f6094412a84f7020204a44ad410790821eac0b681690efa1c1c369873b050e09ac5f18527066a12340a680ad025a089c3ef822b046e15bc3a9810b020e22f20a6c2e3076a0b7449f839102622642071c7c108d21e3423587690efa1c1c369873b058a08ac11b84ff0ea618bc33886770cf609ac04180c110821ffc2c0868317c62cac19a848d01c612dc12682b7028e) (q (ReplayFast.packedGroup 6 0x6449548978f361e743c7841b155d115e3b987bf08ae1f021dfc79b0f3a1d643c783bf0e8522261a3834109e121de2ac86f48b530b8c1be802f0b5120ee27283f2901b16045dd478781822b1a394c7e70cb2135a37ac9f1006229ba364c55f093e1654581449d893a14ea00cc2c5003109364c9824c8d8b1f3425787d48d571934353468f82ce086a31fc06300ce20ea187c02d00ce0c3a30cc4ab09521f22305c239158d17d63ca877f169e1e3a162c46f04720b122d4c88908bd152e497888d0f1d068642380ad034111e652d8524849b1464126875888af2cf455743bf88361c121bcc2e3112d06160c283c086c32e8c25a8b88835b29cc44641a194ea05a41104185877e25bc06c415d8f5612d43d141498f2a12d43ce4129880e182a05bc55102921552018c4a112b500660718003016e1f2c3e28019006211c43c4812902ba06f40d64149837a286a094c7d10f7a12a43d3863f111903661f58ae907e500c605b800312fe006605b87c5089a000c3e580e3003205dc2388789025209f42718799006206f42638a1b140e07a40f1855501b2165429a853102c6072a018c37d0f7a12a439986ff0d961e9c44682e30712191c49789750c12232c32e841d08320c0426b8379177a00c40fb8a1d089104a605b80030f960064238878906fa05dc3de87c50952113439986ff0d9606143d3888d05c6191c49786091196197418084d706f22ef401881f713f6112422383f5083a1f7c4eb8b450f31006605b80e30006113423c8019029206f409480eb0c79052613e84e30342286c50381490c7906861b5836706c20fac1f981a1081a2974225c237158d006605b800308f2038c226818505e6006409a8a8907da0fac5a9835b06c6068422788e8826b0bcc58a855681b7277c3d340b7816e038c001813504fa036c30583ed07d6152c1b38a070896044c5d3418b8eee24543aa40db816e102c2ca8003026a09f40b38281043a13945a983f281b311c407183eb12de0fb43648b9114ba0f8c06d80d90226062c22b853c89cb0d9c18f444b8a7a211422b84e4826b02dc09a83ed01c60fac179836f089614f45518009063a29ba272c1110439082e0a8874a831305945554135800602dc071813500331654251836f0aa2082c29a844f003104d62ca84a302c615442ab8535173200640c48134830b06141f58c150d910616071818508f2305409441858aa214d42988595131e058c5cc8c1700322d9c0c48185077a0892271c407151113863d084a90f490dbe151855685e70a942ab42c9838a044c02842ad8b2a14d4406427d80d601a426342118ee61ddc3b5876f0fd61dd20dec36b15d902de0ae800301c602dc50d89e6829308a4075c091130a0fcc19d83ec816f000c05b847916b60574253844d01c601ac1b0836b06ce2bac07581a109fa19c433b866f0ffe22440a487cd0d9e1cdc3df877b0f361d9c3e387a9128a11841c48b2b149205a42ea820f139e08dc20e8a2f04490526420836700d62d6c22783f307d62d4c1fa8a770a5103ae5ad844d15120fcc1fa840901d62d4c07f83a701060f5c27e86710cee19e442d88410ffe232c0de87cd0d9e1cdc3df87670f8e1ea43a88945165629244e7841d13ea02c40a4858c837b0fd45ed40b782ba000c05b81ad9436279c07140b788e22d6c0ae800301c60dac1b38aeb035a13f4338867710821ffc5c080b717b506b60ae836b01c60d9c575806b08e211340018a8907ea068e27e86710cee21043ff8bdc83430f7c57f415d800616640714135889e085a05bcbe90afe2ecc5f582ed161900660d181ca8007038c2268135000606b400c8625053e084200cc0e3134e000e09a846901c600642178625098a000c24b855b11fa240c2ca840b0386297a001c1350f7a038c00c8625098a000c58b855280071f44234842b0f4e105c3bc878900061e645ff83f9141e188a001c54d09ca11a43c4842b0f4e0b8c31284c5082e1de43e280b702d2118c32086470c921ffc49785bf0b7a232c4628a41138213dc1c8826b0a321ccc37f86cb16b2241c24685870b6a15a40cc800302b902de0f8844f0c7a068405181bc803304d407180b71002006205bc13501c6006409a87bd069202dc3e887790f320fe42e58687125e224c234878908d61d9439986cb0e5218f43d38ad701060b8c5ff82c9149e118a05bc0e3016e06e62ad8618816f04d407180b7003306e400c82a50de106e61518018816f038c2618349026a1f44226846908d61d9405b8469089e18f405183a711d20f8205bc7790f1214fc1d5898f050e2cd41fa89cd0e9e05441168a15005e17c42fa85ad119603540698445165a021421380b70b5218c209ac1350372038c218842f04fa0ab4071427d81c606b4226854d042106b624b81ac8373278409a41ad8ab609f209ac46901c604d42178431085606b424b855b11fa240c2ca840b03860e1427e84ed0cee1ffc58041ad81c604d4234842b086210bc20b846b089a06b427e866f11221e1c27e866f112219e446586770ffe19c4420872d132e1aac05682f30546268a0d6c42b086210bc20b81b914220a8c0d641b996b610ac27e867110822d140dc83f50a52099449e86f486971e4c5f3873e85e7265c396822902d20bcc43b8bea85e72dfc39f82f908c506b63df87670f161ea4171822f0a0a19dc33787ff1122) (ReplayFast.packedGroup 6 0x874047883b07e604d451c88ec86cb2b1c12588b90d9a059c2ca83ec81df12a40fe838912ea0ecc17286271126259c3ff8637122a135c5958a4913ba0cbc2448587146215a40a5828b01de1632149c6f502ca08d415687dd14de14cc14989950c490a4e00c845b05a6228a0f6cb5307d906862ad849f0b2a127447e40e780b21e643bc87a70f7a148428c84ef07f2172c20b8419083a1a1c34580190c4224bc06d88cb0b4e242c107809501ce0b1c39986cb0f4e1e6411a81a10eca1e241718292834308dc11a874f07be00d40a8831706e21122073c7fb0d1e115a008c34d0021016606b841700b21e4c3d0877301ce1a843e0881d0dc21a54449888313dd039e07387bb0f261dcc06b8417085e10c44b282a3122e299c3af81ed03fa154c2ac8be70f7e09ac2fa868b0d1a232c2c089330cd61e144ae874881cf1dcc3d0879301ae105c36484ef0f7d016606b80590ede2d2c3b680e70eee0684350877d103a12bc533884702d202b44b989ee8343035c20b842f08622b7c1518a67108e07b4056855307661564311877b178a210435d40e784721dbc3b68b4b0d921dec5e289a70d421df4342881d108e02b44f78623106e21042ee85d480b3035c20b80590342187c350881d01ce1eac3d28a670dc212bc0b48ae481cf035c30f86a1103a039c0ba8a6681cf187c06b86a1103a299c4238169015a0e2420b83b30c4e224c3ff86950dc213bc3ea8b5102861a845298365121a039c15686cd07e1187e43b80d7086210bc0d084170c3e1ea450887cd07120a8c533884702d202b41d986270ffe1fc43e3461f81ae105c0d0842f0862187c5d98b130f4a265c13582a30d161a3448b88cb0b021d6c49981fd0f0219ac4ae87448c3f035c20b84ee8beb09ac6044547906e21042ea89230ff513be1fc83890a32172c343868b0c42224c27c88cb1092169c4858a551006083c10689dd088a15a40a8859f0131068606b84ef0d921a8440e8417108e02b40a18a5306be0db40d087a90faa2e7c30f851d1199068642380ad14ce08e433283890a8e0ecc31188410e5a0b8c0d04547871202b4239851307b60ecc02e8623108205d403e8183159d13be06b8431085e0efe368815d94a6276c409405981ae13bc02c86c90d4220743cb879d051a105c2a3816914cd01663ce80d7082e1b8434a80590ac61e5c0ae877f050711b4495405988ce132c3cd82390a26016433683bf112e059418582830c7513be06b842f08622734277879b0ab20a8c35b8a6689df035c218842f139a1b443cb826b0a3217d45b7895d0d1a0a8c48b880c868713bc1a184e88da30a8c36849cd8012199a355c3190d551b462ae8b3081cf0f6c01984770da210ec0a1813901cd2726004860c848f091c4c649c189521e52486c477121922662af8467113214324d3c42f086215745408ade8ccb14845d98aaf0f55004600886648c33132c30c43e98d3a0fa2354c6e90d5119963748664934b1ba455e43e58a2a0f924ccc077156d14be290852e861f005418746bb8d762f6a44ac2e711290e86027899883930e845d54045839201120b7c56f0b0e1f7c0b785689347290c009499f8516052c54c499380ea01dc15e4985883a052c222416f896205bc23048ab87f2152217ac41b1155044620d895681af0bd406b8111003208fc28983db114625fe0b2897184962b1a451c3eb0672116c2508a8285eb035c17a83ed07d62f2c1e08ab5078d0bd606b81111146006411c851307da0fac0558a39043608640b2845514de0bd456042d98a6626bc53740d78222240c00c82d9048a14d415685130432035c56342d99206044429885350b2a102c451801902ce116c5a08217043a0b6401a850b01560fcc51c89b511db0d8c18a48a38d92044244cc55f13e2125c29b8595038a070c31d8b2f09e10b2627886610709044611c80190222144c1e982c8912f1db43c987430f3a1e540a4826b051a25840a885f70d3608b42c08759057205944d245dd8ff609945f1458f82ca1f722a5c39111d90576257854a8223044411c85dd0cae023c048821b02ca182a088c1110f262fac3d0873f0d0e1a2c31088cb121602544c9878502ba1eec1be844902a21d24122868f0432115e14281130bb90576088858f08ad044600c811102ba0d862b1892a82bb0444342899302ba1dbc3be841b06c22054583415d8032264c26581110472144c1ee805907f2225c3d5815d1131225e1fc86850bba225c29488a30d61225e1fc86850d0e261431087fb12162d5c08980950d1e014202cc6850f1e1e743bf826b051a106c1b08379180a1a4c27b86810c6616fc44b826f1382272402c48a384ca027410c41119326006445182390a260f744bf85dd16a623a40888218914725c42ae88a307b9264e00c899304720b224c9c3db145526163438681105a0d844f584f885930b242eec5dd07d925fe035827d0aae04f44adc3ed154a0fca339c3f50ce517761f982b1067628fc56e84148b1f1574481457f854a2c4a22bcbeb08ad0b260558219043604465ab82c880b31ad438d80430c2a163c2ee85870b6a1e745d9841b0dc21a6c2c0869911961a4c2df869511260a3408882f707b60efc3a1817702a2111c15c837f00b207fa088cbb30afe2edc17184f7144a0eda055c08f022202aa482c3d30e711fee27b87fb0431225e44b876c9207))))) (q (q (q (ReplayFast.packedGroup 6 0x27c57c840701c200745ad81a50f7e1e2c3e387a90ef61c0c39b86cf07ea13f433886770cf221043ff88cb111a261425384b9096e164c578855711820a1c0a88b7b089209a41bb85868347059c4ac40e1813e2be4070829d003a04964048a6d098a130c07dc0fb064903861df809f080e159c14e801d0aa9027e00e83eb07da25bc04f80e1021e044e1df86d103920e941f0845511d1043e00e8b710da103861e380910276019c52940df951209f436440c784b2202c29e409f80da00741f589b500d20b4c544401d885e027c202838515f20fd40d181b9077e10ac2188003003a1bc43c487a70f8a1f443de84c50402031c1718517068613ac3bc826b0a9a120c0df852b03e21c84343401d83460efc001842f013e10141c28af9034a10241fa81b9003a1314100887b09d50076218842f0856105c4b28b130012272450882e30c52177c00e80270a2e13f4337867910b61f9c4658a51096e12e44c28592818f10bc262829f04bd027e0d18431085e10ac1df8003018e1bc404f8b2705ae0e14092887b01e618f2063c1a3077e000c06f81b908562d140e48b2705ae0e941f080c7086210bc21584170226259458980091392294c56f80151422043c49f82e30c52007401380e104d613f4115866f133e22443f388c5096e12e41c880b4822710bc1c2812510f61164089821c824b1314275820100a203cc032409f87520e8c1f0809f0c79037e218842f01be276446986b281bf10ac1df83a907460f8458f80df0249071e1028191038e13aa0d1c3bf085619a41fa84070bd6068c36b45eb885610bc3348407086217ac33280088cd310ac33483bf0db62c9c2f58431085e159c0488b248cd30efc2158b45164e0b5c1638bb10e3a03cc42245eb8c52002c334860d0bd62d3c32b46d78f8a1f2c3e884850dad1b6e1d4842b077e0e8c1f0809f0e521b6c3124729875210ac1df83a307c2027c03246db886210bc21589650db62c4a38ec629001619a430688d70bd51b6e5fa89c88daf1e243d387c50f96247c3de46d1877e2d12364cb350aad1ade05182768ccb0a7c605425f95f210141f3819d04020e14332825e84ef2ddc13b81bb04c11ace0328324877f0efc2ac86b304721274051821b0432059c22a812705091ace1df8559053a1acc07e89431816218a359c29d1055005600480148d5f145c254897a8d570f6412287d7089a144a347c2e306fa1ca21dfc3bf085e155414e868e8d23090c417468f877e10bc48143bf8d1e0efc26385510aa610c452986db10250efe348855508620efa348c2a5077d1a3e53f806903de281c533468588da2062150c0fb0542177208bc11702a519b65dd87968ccb0114275462f83ca21f22eec06908a5146628a893b0a81114e229826289cf03ec4ad425581fa1fe412a87f682db146c23e816d12f910e61b383f301fa019a1ddc3bb14a618ba1ddc23d0bb90d2e28a871c85a71fe403240d78a2a226a060c29d0aa900c616980c10856035c018842b053a250c60e414982921e4a19fc20302e6063a168c34b0f7d030616882d30182035c2168429067e08e4233851307762b1a19fc4750cca20d20f3c1e704c10306060833f05a5078e27884e703c6081a19fc239023f1e1c24e40c185a20b4c44c823d0bba127407e80c10cfa024c14d8519087210a408f4315862a0c4c19f83868c3f0f3c43442d185a60b4406b842d085219b41dd861f102519b611c82c50a2519961dd862f8c3a187e36d884685a30b4c30f83cf07a60c8c2b182d10182182c313c23d1319187e1918b7c86d31acc1b44307860e0f1a2fac1e51591177614c8a348b5324c447c458d881a165445f884502c6116a168c629001618bc2f5806700ca018c2fc860d05a205441be84170a67111c43889568a33030414c829b13b6089224ec0290056089223bc6d712ad0186105806088cb0e243f943dd88ce157449542d389f601641698239053a233c4238029175e03f41d08a9304c50b4e23b846709f6016411c851308ca0f74169816502ce115401a8ac70d9a00a454d89d115861abc1c1831085a72b1424c82d30c75119611c897f08ca1264474863b013a0d143488b7088ef13ec02c83230ac60b144954465848a115e5618ac50432059c0528050864709ec11c82170646211407a89ac864b276c529832488a729b40cf4441890618dc2f883f5088214f4132805e87b708f44d943c385ca117a1b2c4d50be60af2018c55913e200c413f434d869a1192149c15114421aa20fbc4d909a612a43b0413583ee1352077c3db08ee1ce2073c3db147502be233892a80b301643bc80af0f4e1f4c0718b330f7a1e641c4851d051a2f94370869511260ec416d89ef015a1a6446584ef0fa21bd42b2849701ce112c3a783df006a05444c440e78dea0ab40b282d90a7902be02c87790f7a1bfc39986cb0f4e1e6407387d103421f2c37a82930eca04d420b86250a9a07341b282370e9e1f141c4851f095203bc4ba80b1015e0b9c17287df139e175c0cc8a49078623521b2c6ff0e661b2c11180ad01de1f1209ac0590ef2039c3e881a10f961ef414987650f4e00643e2851f09520d9411b874f006a04d42d48788826b08dc1ef87c503421f2c3de813508ae084c229853c88af12a437a82d90a7a087424180ab122a0fbc355865a826b1bd40d0840b081a165429a81671686) (ReplayFast.packedGroup 6 0x19dc3ff8009004e294c4ed8125165600a630e85e2801706840054011804202d2001c01d006200a42158417003a000c008804500b2018444f8bb3132e2494343874510b6140411780ff0eb50186215801d008a016400880290006105c06380df09fa2d6c338866f0cf20184420889111960b444f186e901161dd427787c681170b9c41b8849004a21041c481cd0baa022c1fc85a7156202dc1fc89dd130a164c13885868117022c05681cd0ef6083415189cf044602c411b875081bf2d6c35a871b0dce1e543c9876d0f360224280822f04621d6407f8742811309ac338866f10b621042df8891120e01f4246848b0b0e037c2ea83b1041e083404440df8b6a13dc1c8854b033204aa063c89f00510116014801100060114032408985ca15a2008c01d085600a40d0801100b20224046c8b3132d022600e8417085600a40d0801100b202241c484fd0ce219bc42088910e5a2314168408996b61ad438d878f0f2a1e4c3b6877f0f3609ac49f82e309fa19c4337885b108216fc44887e7120e14bc5db847b091a13dc12b808914a1004601481a10856073420b808d00221b2c37f87c50f4e1ef43c487d107f22ffc28b86231126210431b8529130a09c44d24011803a00a40d0842b039a105c00886b90dd61e8c3c08bb30f52145c27e86710cf221044658529088a09c40a589a48023023414f801d0052068421584cb082e0044280822b018e21f403240c783ca233a008c3890ce219bc33c8837108222444658c01145a2e941fc85a70a2e1494221890b016e0be42468010811b0a7c00e842b082e1e643c787930efe24fc05680de80c319c43378841112228b44cb4045898a0a7c07e887d04ba0774561838309d6011419e88d280530074018842b003a00a402c829f0862023431e40298856007420b80290f421e8c3d284e109fa19c433b885b1082259c3ff87f102d2018437a854d122e08843ad822b046e2454452874508822492030cbb310be1ea2014c01d082e00a43ca84fd0d861bdc39587c30f720e2433b866f0cf219ec2be87ff1122232c2c083b3145a277405682e705ca0a8c1118229018e0194115823702d21d8404180610e96082c39a80b1144205ba014c42b003a0734218842f082e00a43cb86fb0d8e2d343dd84fd0ce219dc33786790cf615f43ff88911196160440b83b3118a277405682a3044603ec11480c7045608dc3bb81690ec61d340a88293032a1cd438881f911b61642014c41700520e2427e866f11220ecc056867b0b0219e446586770ffe15f40e682a3044608a4063822b046e05a43f887490ebe27744928151016207f40bd83f710522ee40d98986824b0b94254838909fa19bc4488a550ce220dc424867712ce147c2ea820f041a15a44e7859f0bf602c404c89a3116d023607e887d109a159c55f40298856007421787930952254416d82e30efe13f433b867b0ffe16043f88169054608841148917005208dc04683df006a19b418a8265089e087207dc29f15e608a42fa856681bf0194317822881231e3c3cb877f05da1e4a026c56f0512280a00ec01d05aa013457c8409077e0244001887b021d013600e82d501be0fb41f5809115aa049426284c301f601343ed412581be1b2406f880881c303841f94113898a0dba06fc0df05aa007206fc113012200742348ad501462be406f810e8227007416a8431085e024400e83bf024e0194016801500060c441c18107820e0142087c16708b503fe11d8033067d037e0228af4818f0a8c5904091803a0b5406380910032049c06f8af9080a059c22d804503e103861b1895a809b013403180fe818f024400e82d5024e031c2038845100d031e1df8599053a10e4263894300c9024600e83bf082e0b5404887c50f96031c3bc851f04661d3c07083f515f2101c0b387d1090a18f449e826502a2280429540e1803a0b541df80e0818f0efc048801d05aa031c070cad50c79024600e82d5082e02441fa84070466031c27e86711082249446040c787ce101457c801d04ee1adc1cf830e8123007416a89f707ae2b5406380e116b617e432b85e10016024431440e18862007416a8ad5085e1aca063c42b003a27dc1eb82d515aa19fc4b1854d164502de198832b0885027e11b8222812309ac24282310d05007604f83bf012200740708185003202dc0638af9073a041e0b3849b08b5031e1f583ed12de2f2c1e3409f877e027c04886d700061e243de87a705c61f4400e80c70ef2044c2048af910f6059c22d82c70392086c11581070be22bc4555874f0eca2854017828705fe155c30184a70fd1041e3de82e30c0a2bc4555874f14461d92063c09f077e024436b801d021e049457c4091813e00741df84070252156c1f683eb12de041c1e3813b0122031c5b484e2818f101c1f583ed01ea031c14e8ac8820f1e243de87cb0f8a0df420387a705c60bb4323860905fa0b1c5a2409f837200740708185079a027c57c81a5080e0fd41df80b7099608043df86cf0e6e1c0c3c587c70ef61d44118850502a2249433b86790cf61ffc2d888cb0b0211241a7837704b2117c25384b9131e0a1c15b82bb04d215bc2ed81070fbd096616d82fb060d02de2b380b6824b0a7409241b9803a038404f81b9040322cc1004161840a05840c84201880e2d6c2028af908120fd4294816704ca07c649e863e8373)) (q (ReplayFast.packedGroup 6 0x24002806100061bc402c8044802b00140308003053a20242aa804701120052023c29d10120074023836706d60fac1f988250b2a02fc05583a0801300140018009009a022c0de8599011a305a048c49b09d5023600181bd003201ac030801d05de0d8c1ae8a7107d60fcc06c82b1117e03cc43d84eb08b6081c0c381830449022e026800900060a7440485550113130c2b3404d80060014004808900d6018402688bb163a0c743ed404d80060014004808900322d9c00e82ef06c60ef402683eb0b1a112a044c4391011013600e83e303090026002800300c20024061882505b601644c7801d009a129c00a822304561404338895110820b4202cc141027a0384412404d800601840028045808a263a004c00918390056002800304aa3072002c01500060074002805910120a742aa85670986018415086f0800b007400a808b011a13f402680050116000c00c80150ce202241fc801d108220dc5ad806100061aec48589130a5214942618095058e09942418557031202cc10c8067043e0ac4049820701e613ac1c0841481130fe400e884100c2000c4ad86b101f22682002c4fd0006018400a801d009a1ea4045877b000a02242618557050e0d2403587c70f7e0e2400c8b5b0ce219dc33c867b106e17543ff88cb0b02083c106809107ea026405982c70732025422a83eb11d20d8c1ad833907be0822059c06707da0fac079831d020d02660f6818881231c0c36787371216261404a81890ece08bc59581030b2e27b42d08267150e0262044c01500c22844152808911f6027c3a840898006018400a801d009a1ea4045877b000a284415285550aae137c25387bf003219c433b88370ffe027c1ef8089058e26d448983f51782234411440898f7e2f7c435830c800b1f1c3df83890e061b3c39b87cd0b32131c27e84a9069219c433b866f0cf619343ff858108c20f0c002404d802a022c5ad801d0d6a1c6c373878f0f361e543b687930a920ff41ff804d046208bc3a180910eb1013613585010d060224246804d157502460b288e9013a199a045c01500c2000c404829d0aaa159c26182a1064900b60b2845a802b005400e806101ea016200ac0610006005401687a50bde20042bf4069801218a2016c0150006018403480ff0032007401680c900ce1f8c1f6831d01e621145d84069800601840d080c5181d011e404829d008b17bc263402d8f2e17bc40082a51399005600e80610006132c07f8019002a1ae437587a309c21e8427e86770cf6259c3ff858101be00b40638557050e01143ad81fd114a2cac1178a8d1599011637a82ad012100b626382f31625005600e80ff0166000c0308019002a0d2401684fd0cf6160433b8967011601a439587750192031c2ab8287008e01140488761122a23944de40918dea08d40484047845608bc585876100ce059404e821a808b12c427e867b0b0219dc4b38045008e0c841bd81f714de163a034c34909fa19c441b88490cf6160433b87ff12ce1934337808b0712000c00c84cb0a4212a43f88a3301be0f0c00282110dea031c05a85570eaa062c143822f1656121c03440058a3e16ec107820d148a0012016c01d01fe02cc0018061003200543ca86f5018e155c143802d045608bc3ac82ad0123059405a88a2805b1bd4254801d0dce1ad426585050cee19bc33c867b12ce1ffc448858101be25143f883c3012205a405c802d016a1d640fe88a516562a34518402d883a052c1d982bb015a07f430e8758800b147c107820d0ada00142e0861111aa065c127802c817305a400e871b0d6a0d241c883ad075e019c08989910eb2187411a816501720172089c8cb0296261448d8132818f1bd400e88050b2a1034205853502ce304410e808f107500b64de8170802b132c2638557054a002400a802d0c521fac3068315093a08dc1ef40b38006132c03080b3022502d60b282d90fb902ce1a4801d0f261ee43b986f30e4e1afc00c84fd0ce219dc33d883712ce16040928123024e037c06488050aae0a1c081856f0aea17f42d180b3018e0d5c54540b389fa19bc4488389083a02d44f18a2d06fa02cc05882cf01320afc45b40c98dea0fd42ca853103460322093c4a7095a155c143804482471bd4115822f0ebe0ab40b280670772086a022c67b0b0219c441b81230089049619083f706f6121c537890b09b20254603875e824719ec2c0814b130602d2089c4c705e6259207fc061003a03d614e827b1592213407a80fd168603ee0dd819e81d70594120821681bf07ec24484d4818f28cc42484d509a60cb41ab40c5854a2d8205ac679119619bc448841d13c6048c223409f817a027a045c02500420abc375406982060fa2030c01d00620184001808b00d21e9a030c00302260182034c2a300da01a405a406180da01a40018061054602d61b78a0715b60192030c08b00d201b400187a30f4a1e8427e86770ffe1fc40b482a300c1011642480450fbd022e1518003075601a4036836f140e01861148221046e03ac06240458206009e34e83570ade099c15a400b84ce15ba001c00b085e10c4001815c801710c4217800308562c4c00e89cd082e002c508832509de2b7a005c003085e10c4004800b0006189420b801d085e10c44e6842b1626259427e866f112228b45ff89e30cf2232c1928adf00122774314896509fa) (q (ReplayFast.packedGroup 6 0x1c8a036c177019e264c34e826504d60a1c3898a6702ea01b40f28258819f033c2f8417f84720a52067c6050b9216b40298055007a015c01d803f130e01dc0398075071605fc0af81690472204c10d80ad012a033c38580e7118622c2150c50110c21c2a14fc53f01c50a6613284ff10b2264a149caa7088909f613e87b6802f230c00b89ba84fb09f4144c1ed0061062e0b28730827308c43a9406596e227641f8404d8fa604e4026878d03160a4c14482d501ea22cc3ce88a700c90a263ea82890fa50a4e3ea87d3058e0a2627e867110820a241fa818701e90a2659b8524831704e45b587d4809b04e43ea8b6b0fa61f3c27e867712ce0bdc0c58165009a0274447404d8fa61f3c27e867712ce0bdc0c581650f6e013447881f3006e08d40c8413982721eda082c1050212035203fc9610b8e01fa105c48b04150a06140846d06c10a060c2827d009e007428e895d08da21fc11c8ac7079e02b45d780470db21d1c10c81bf04ca1a5434d88930b020ecc3d889b90eb509f63db823900620a540b3845500c6281212fc07f04aa173212ec151045a034a12cc25b05360a6400a42578ac61a120dec48503790956116802f02a20df42d88609119603541818979012a239a0f0c23f03c106f60de885e834712ac0d1825500061eb425487ae834712ac0d142558c321f02126c6c50f7d0916122868b11960932122c7b1048a217c3d7424d848a0f4c1e787470f6225e43c14245879600c450642418436059c425821884771044140823a825304a411dc41102ce018c10e4129900e211425080a902522dda119ca6105d902f61ec823f0a26039c23a80bc844f0ffc4644221852226aa10fc23714f1006e00d852884230f2c43f412588660492105c48d12ae1a9453188f884130fd44644201885a10a400a41f189d2198426441a5884a15aa014c0a707b200a20a9c443088a0cbc46e40e590f212fc54e40bd87b2029c01c802981ca00a42bd80bd02a5007600e820104720694233887f125615740f841a5840208243bd82390ee61ddc3b88003034a0f2c0cf4209830a1dc2100c3d503ef11b443f41f187961dbc3be841b0ee61dac171877512ae1a54449892f076e1a7c42e41ed80c606220e4c41b0d2a29440e4859282ab1a8440e815483c30f6428941418d5600c207ec0fd028107761ac81d30b25076e28086711082100441c8333125101a625280690b0e0f94380854283930a4444241c5896613320dcc42100de111207ec00316b900ce11d83d10065030e061839681ef14840dc40a381ee1772031c0a300c503de07b8062813b0274031408f81fa018a041c08300c500163c9876d011e00120e1c22d1509036611680d883830bbc1e883c4837f15043708b6c837b25b447841bb929e1efa0dcc07d178906ce3ea86c5106106963be876b01921dba091c123167503a601c80e88347048c3e741a18dc21dda0cfc513030a000c523851081370f5404d418f829e111a0c5c6f90ed106160188185080e061e56a8062830b0b5c537840708a214f20c1c18300062d1c0278b5c83070504027816f8d5a1ed205ac0b50f6d057605c80310f5a189c2ac80b900621edc05a823d00c619f414380b9024200c425585430d2a24bc3d8815d02d202e401887f10f5d05762378905024208f44c58037031e07040f08adb00c505560ba822082870a343b840938126018a0a0cb090f5d04862af8467092e050428785370a7204840e18051068a0d0431d818703c5050624b84670abe13c428685370a72222409082c900a20c240e2863a82770a24145826714ad04e6001822680b314ec02c853881c30384370413780621ed2052c0a512d50286050806280c30db403041338166085a095c9d512aa2582094c4550751026e289851108e6158a042c0d301aa021404d412780d62de2092c4350029019e5f087d080cb14943ea406380c6019c03280148247000c3d8411b80061eca08bc237137500ce01989cb017e24b409c8154822715040ed8544821f0a9400a408f93821e5a027c323021e012c13d88e3011e041a025c27b04c22a6c025804f037e104c403410f91c603e413d80a3127a08640b3850b08220e92083c2390431040e10c809d093903e613d85390a7621142518115153501a6200848b125100564b28a5313b6237c0ae86f1002a178c11780f916321414337882d0d4a01a205bc0b7072900560bb801481ff09ec2c740f98006190a07ac79d07f21f52079c097072d03a61228947137604dc08b40e38e46000c39d40e18e121a6206cc1fd06fa00bc0a884490c6e18e42e4860512ce2484180845d1451032625781ac801709a400540c7883621cc40a8a2c818b27ac0018047808e1e42061c5b301a902e61e583da816b146c3d740b382ce014204cc2df05c21f82046c313062e0d741c38341144d022e0a1806081131fbc27e4061886e000c21d4059868e104a026c00301c5011e1c4879e808b28343da402b83ea0a245254029815209141ec811b01d100760188770800b00143cb401594a6276c0144009891e2a42001c003003a00c2002c24d0f35000e004800500c2013400280150006002400e804505de023456940038012001403080030de2256c07c802b0d8101160048015000a01840018045008e013658e863c808f06f42a88019003a0bbc1b183eb0b2a14c445f810e808b) (ReplayFast.packedGroup 6 0x1eba057c16507b6030401b80dd111d013e2538a8e8073013c01c823f12e100e6057874700fe00e429f856308ce0544027875d045a1eb43ae853f09f61af411c887f107e2b1c30d879f0db202b401782e301a60a642d540af80fe00e429f856308ce013c3c887ad015e08e449a8ac70f3e1b6405684770f5d02be027875d0e8e08b401c853f02a21e443da87ad015e057c57086bd0f0600bc11c8ac712a602b4343869501a6129438c85af0f5e1ffc06ccb2b02a502be0bf804f80721ed4237804f03da090c0b280af006e06340c881df0182058402287ad0f5e06243ee84b501560284132828506960a1c22940c182ca11bc121818d0322077c55688f4815f07b43c8804f0f0611bc01c87b50a7e2b8435e89050f3e011c3d686d905c623141bc88950e2a224c14787af091a0722027c0ef0e8e11bc01c87b50a7e2b841218b0f126a00ec02286d904ca05444a5403980fe013c36e8143015e1e7c4398695125e0304237824302ca00e416c803a80731ebc3cf84fb00721e0c17687ac8183013c0a186dd015e1e7c439869b0b02007427d80390eba2c143a3895d018102be027801d09f600e429f815d0eba02bc060c783025604840d140af82ba0484140823b144d01fe060827d09f6189c05787b50072048412e82bf0f0601fc3cf80d90dda1b64023895f0f5903663d680c104fa01fc3cf8627015e1ed409082bf0f060b8c06c81430b521eba03fc627018202bc3da8121057e1e0c27d80390eba09f44a08747034608e4027883d117200740af807e81b31d1c31380c1015e1ed409082bf0f0613ec01c875d15fa0fd406c40af815e075c122886883af189c3ae80af0f62030415f87830f3e1eb411987ae81830f740d187b10592155414382470e8e030430f87830c4e1d740eb8b0481831e7c3d682470e8e1ebc1648555050e068c3d881830d7a189c060875d003a2c1414185f1083a24bc4a28b2b14920eb45268206848f1ebc3d681a30f62091c372875d0f06275432e892f12820bb43cf42c9882e0a0e1ee86270eba1ec40d182830c3e25043c1874706fa27540a8865e8507189c3ae87b103fa1eb40d1879f0d1e0a0c3c142bf8d0a0a0212ec1830f6503560a8822d04ba2a5406a42a38f7e1d24382875e853717fc05c4241879608e41ed811e83af17cc4ea414585ae05120e7c0a7046e0f34120410f8546043a0bcc46913f104be564877080030004038c51b095e01c42a086950d2624bc326845f06a61a9a000c8ad12220b74051812f026202e42e180890c22032428d84af0d4e11fc00086870d1224bc42d896711de13fc26a815902f205c2000c99d0a4a04340d4832700ee000418d412f8a3604ba051c51b095e028c34b8a9714b2075c15f8bd0814712bc4b387ff09aa073c4774065811e019200ac0a3002901d60b2823500ea2b120a2c49908b5028e14d845280d701ac2738145014504d62588134858b1234245803e8237046c59942bf97f6196a067c0cf007d082e054803e805300a424941538052082a00fc01f0052054a0eec029003e07720e4c029003e0722034c01f005201a2005c029001504ee00f813a8133007c0148098804f007c01342b1803e00a44f6401180520042156c01f0d510a9600f802907c90a86014801f0bcd0a7e00f80290e0103b6014801f01d90a66014801f071d0a5600f899884b300a44c042078052273a0f2c02914c505f600f89d282eb00a44eb40f7803e28c2073c01f0ad9038e00f8570819f007c2b440c9803e00a43ef40b9803e00a42cb40a98052007c2c94089803e00a42bb405b803e00a402d40438052010a03cc0290b1501de014856e807f00a42c3402585c61192011c0f70a4900862768b1b040d007e37985850c92173c01086eb004a00fc011801f0c4e1b7c03b817d02be250411c883d117101de01f802504560b142874075893226ba01fc03f004901ce1e48a3680af101413b8af8807f008437586ef00620f2c01f8509033d00fe01082110dd5001e0b2800708b5009637f8023004a0222010c0230042009423186470b7a1bbc001870708360eda01cc7b102421eca014c0390e661c8c01880570e3e00a4387803f0dd218dc3028b0f15b1015e01c873300521c3c05c8039019e1cca02ac4a914d5014e0548b76807b08ec1d482d714de087201dc165042d00e601d8039007a01dc03a80790cf219ec4658581088e0aec14381170e3e00fe20d80e2807b00e4280403b8e1600a43878235007201cc03a85030cf216c406a809504320a6401cc0e300ea01e401d80390e3d00ee0298055007a015c01d803f04621c2c461898702d222a43ff88ef0e5501b624286ae8073106c4368446805300a4399822f00521ccc40d80290e660a6403980290e660e2c0af8075042e087411b8095054100a6071805300aa00f402b803b007e261c014873702421cbc2578a330cb220b432e892f10ea05a40278a670e260a1c28e8542805300a401c85210e46000c12b8030807300e438f80290e5e014c02a803d00ae00ec01f89870e2e03240714039807208e430280290e5e014c02a803d00ae00ec01f898700e601e414f873b0a2a12bc5198659136e20b438b85410602105c39182db14ca00c201cc0290e5e014c02a803d00ae00ec01f898700ee01e432e84d7095e038a014c17700da08ac116870b01ce00e401480cf8062)))) (q (q (ReplayFast.packedGroup 6 0x1dc4015868710b604140b587b48057228410b800b0ee2099413d87b5008a14a2005c021006a1ecc00582310e8e00ec29f86770cde1ffc41686e1082e1b6405f88c3078e05a416d84630f59002e03080350f6600ac3da8021051a1af400587910a0219c433786790cf6050c41b85bf105a232c2c089610dc2020c3a382370132053c052832101d60ad4132810281d70a3414a82b30b6e01dc0d38a16814b08dc53780a50265026615b82bb08920994133826903ba086401f809506560e6a041c4a7051a1af40a8890105761124133826903e6074c0ee837101ee00fc3d88377092e1e0c23484ea8017018401587b5006a1ecc010828d0a7e140433786790cf6050c41688cb0b02258437088510db21af411d8a3d0bd21e0c3a3815112ee0aec00581d30191018601a87b300420a3442780350f66017c134826707ea0a3429f86bd0db2108420f843d0a0219bc33c867b105a16c42c089610576074c0ee80c90b3e17640ba87910bd21d1c0428a3d0f5e1e0c54b8a9e80bf0a344108ab90dc100ae010828d006a1ecc030826b1576213a010c0210f6a0414338884100be172c022806300421ed401a87b30f5a0414338884100be172c02283f507fa09bc33d85810cee181c03086bd03120ea43ae82d50f0600ac3a3823712e100ae0a88a15005600bc023828b15ce082a02fc0210f6a1edc0828671108200d43d98771053a017c3a38083008a14a44928265082e1f943fe880901560e8443740838ee2017c3a387b7053a00843da81050ce2210401a87b3004e018c1d483a107ea14a44928265082e271c2c1405f8f6e0a7401087b5020a19e42d88671108201840e3823704ca2b0c1118529015a0fd4022812b11fd009e031845517f100860e18771004e29bc02f80350f6601543a3815104620084280405f84760b5c0c34055813a092c11b8098804300d43d987910cf6160433c88cb0cee1ffc33888410f6e070c3b8802701061ebc3d68a6f0642099435e82bd056e074414380210f6207ec02a894500be06f40f240278f6e00d43d9813b0e8e03ac3ae822f0a0a1edc09d8747004e1e7c01a87b301d61d74117821f046e02943c88219108a02542b9853c804f1edc09d874701d61d740138783022e043c05f84330381009e3db83ab0cf6160433c88cb0cee181c4b38671106e00d43d989370f6208bc35e882706fa275424184a70a7a0fd411d844908861e440a5814f082e0d642ab8427050e18ac318862d004e02242ff82cb059a12c417582fc827724dc3d8804f0b1e1d72027c0350f6608c4282867b0b0219e4465867712ce054401a87b30d7a215c4dc82870276111c02788a483871edc01a87b304f603e4094855b0f620a743fe81c701561d1c27e8189154219dc3ae815f0afa070c0e4c169179608a2010c021082e17ba0e3c237053a1ff45e58222837b12940a789dd07f61ed415b82bd0892105c14384d10bde1ec2096c14b025a0ada095c095014e23ac3a3405589fe12a402a86710cee0dec1ba864d0ffe1a9c23f89450fe20b0c18d8159025506e63db841f0f5e02d425a897d0652120447c846103b20b0c18d85d704b106461fe848b118d0636246826d0d0504b6096813113c5058611b8125909a02ac550410580c2058204fc5010cf216c4082822680c300d43d98061045e1d72030c165006a1ecc0f687910a4201140c487dd012a099427e87250ce213cc3fa40218ab62a040c681250042154c030855b006a1ecc04f8b030e8e0fd449240218ab60634087854f06be127c010418d8bde20040874161806a28220aec5010cde145404081db0415051e031803c815f016c14b405987ae02ba010c4970aa626fc2358020809709ec02c81150095002e1bb843f00160ada0a1c679119619bc41681b8826f051c14885f68257038c30740ef8726030206ec29f007d034e1a880a90c9d02f606e87a9017a1e2c06987d50f7e1f1c5b18645022103761208136818300c401a40bd83ee0f5409b409983122b1a01bc03501de0a2406e800304fa00dc00e828d00622cf425a86a50d2a24bc11c8675117a22342d48a4916561ae40418421013100de20b806b006e02f421c83ba817b105c06085210006158c018803709ba078430586cd07e60d9c4ad40378062030429080030ac601ac01b812b0a0e142422683a7158e02f4565412b847200c42898417011e0fb41f982f106760e7c13b4037806201ac20b8475047a1cf458783bb006e023c1f982f106b6071a06ec0dd0eb50306060892a81df1e8c06ec41b01a609f2060c0d304fa106c2338123018212143d140c18db200c40d1812304fa106c290825708de1e04060875b0cc609543558744811b00bc015808d01a9034e0018034818324544798756815f0b543eb408d8b4a02e203fc29b05d1011e13887110d0500ee01a89c280730ff41ff820a806b01fc27d803904fa1574057878308da257401d8035008e186c16a808c808f08e4057878308da24d4023803904fa1e4403f8559008a00ec3ae855d0f621ed43d681830f5e151c242865b17e500ee057878308da00e413e807f0ab21ed42ae88530486059458783cf00761e443cf80c104ca0c2c22d821b0906060c04a852c815f02bc0f680af0d561d1c3ae807f007209f42ae87b102fe057c12f40af80fe00e413e855d0f62156417b80af0eba07f43da8045037a) (ReplayFast.packedGroup 6 0x2c1450a82b704d205ba04bc05507ea0cd40438037028e02b4116805709ee13d404e80a70076023c246852307fe00fc018803502a217dc09b828f0152107c44a853301060dcc51e808a8033120c190848b0032023a043c0570906021c09580a50286023a043c4cb00aa012c01b8147015a08b402b803502a213dc04e80a70062021c2fb86a5036e1a5434986990d36188442088cb0b021c3415d81f5012e033c0b7409787f20a8448c408780ae00d4018815502ce01540258147015a00dc04e80a709060a1c146803d012e023c04c8087005e022c23481e307062b0c061c04f01f5025e403884d022a057a043c291051e0a34116815109ee0fe40618097010e0b142cd80a902b6107c59c415580aa00dc0a380ad045a015c01a815109ee13d404e8031000a0554234808b00c200bc0b58125011e06b41b48082824b00d4146803d050e04920b5c5f70d4a099434a8ad104390556018804b006e02b4116803502a2029c241845b058e05ac04781550bee1a9413286950ce614f20aac035050e0a340aa803c82d7123424583f902d5051e02b803509ee13d404e80a70906051c095848d091611ac0f6804b07f20594018845b058e05ae1ca8617106e188441686350d0e27a415286a4804f0594013845a828f023c0b58165028d006613f8018833f028c0af4191982a0636027809282d70154025808f00ae00d401b815109ee029c2418165000a05ac01e828d12c206243ee86950d3602541328a6f0c42160415c8321072e06c41fd814302de132c0524185807609ec10c8217015603ea0c1c82d02ff1a94018417b8a7201b413f416f8086195424a40f7863203da0afc06d00a103ee13081e701f505560b088b881bb03742a040f38a36088414f8542819f0fec07940c7814e020c06389dd05ca033a0a1c53914de01b429b413f81ee04fc005414193b226d45f68112827700dc11589008267053c0a5820a825f2474489412b813a121404d412995522ca2093c4b71045048613880768237230c0f58116821b000c086411981fa2e8a000c4850001002e1f8800a82270fb4005410f880a002a051c40d001501b6205800a8073121426585210952000c1be84d30cb6193402b804d014619644168541084222d432e86050b3a11fc03681a9007211e2086c1b3011d042607e8bd2820f145c0c841058a2e063203ac46900e9005e11b801682072c2c04e40f787d6002a077c201001503a61f9800a81b7000c3e681bb011d001600289fc81a3001408d404d800a0132033c00500cd030600286a2817b001406d40b5800a2202056c0050ec9029e00286ca814b00142b2409d800a1f1204dc0050f9502660028560811f00143e8408b800a1e22041c0050f4d018600283e2809700143cc4037800a1d3a018c0050f7900761c483f90a52252c343868102a2052c3108893105a02041cb83b313fe044c008400382de000c5a340199116002a002c08f000a0a24005400580ae026403080bd000a020c13e804b030600dc5e98695125e1a6c2c08a19003a0a8c25a800b006211840b4881314ce018c0bf86cd024e041c0458aef16ae0c7c1f7400580c203bc025800500ae158c5b2806100ae158c0258239001624ac0aa80188133002c0018031030a08e404d408f8282002a041c467010603bc10887928107048405e808308ce0842041c0ef0756012c00e875900621dfc50685cb0d0e1a2c34685ad0c0a232c2c080e90e8608b40178ae7165a0232035c05700690196204800a80c3061400540578006002a027c08f0015012e11c80c10016012c563819f175e013c1ce8064809f002c060808f00ae0ea2025c00b0182012c3488af88097002c03583bb011e29ea01ec01d0ef100ae031802a806b09f43e94021840a072a005c0830eba00f43d881fd006a1ecc11785010cee15f4030804f00421ed400580fd04f62a8414e87fd02be07240bd403d80c200f401087b50016156c581804b01f9020e027818880c302d4005404f801602d404a80350f6602743a3823102a223ec33c85b101a202b4005804f046a088c14e80fc809f025401a87b3013a1d1c1188151007a23ec33c85b101a202b4055806107ea00843da875d158e085429d87fd0ab61dc402787b080c300d43d9803d0f22002c27984da807b00843da800b01fa00ee13d812880570ea401e82d708b22ec2010c6ad001700d43d9802b0e8e08c440f802b0e8e054401a87b30462008435e882d044200ec147800b0f6a140433886790cf6216c42088cb0b02219c02380a900c201ee4838a21007d002e416800b00421eb44ab87ae801720b401d8287001604bc010853f0326192c407882d03721eb201dc021044200ac3a3800b0a8a150c428807b00761ed203dc151006a1ecc11880210d7a140455d8a0b0cf219ec13888cb0b020aec0e980618542011638681188077054401a87b30462148428086790cf616c4465858105760adc0e981dd035e17642f2861304ea0104084810d0892133c2bc837e8057002c3b880350f6608dc015875d045e115c01d87b5008a087c05382d704ca08241d44045806a1ecc01d87b5046e002c3b88457064200ac3ae822f00421af43c880450552215428081430f3e19c433786790cf6045c420882d1196160414384a513d201ec2a2806905420714014403b846e002c3b8827b020500ae0b282370016)) (q (ReplayFast.packedGroup 6 0x3bc08d813b023d00961fb80b68037105c00380d0802b004404e800d005600640258035092e201c1fa80a300da006c0288037030a059c5508161024a00c40028015012a03040b6808301a200941a482c1025d004600680110f9201ac0388061023101c634a885b0a0201bc117876080d7005400887c9001a125c3d1841b100e0fd4036892500361d2a008c06b0022003400a877d0f821b4c04884970056001c0378017082e03bc0208769182a1d4c0e6850102a2249433b86790cf60fd43ff88cb0b0214f422382650cd60adc0fc8287051605d411480c902d212dc1a6401180d60244006802b018a1eac3e0807f01fa1df403786d3001a125c02087690a021f6433886770cde19e433d820f041a20dc32687ff1122232c2c08b2b0022025c103889c8023107420c8087076a004406782b104ce1b52037c071092e163c0c4802d0a6a01ba03fc06b012201fc3d54097930a243c096407f801a125c07f880700820fd4051806d124e01fc028406b80d60186006802b00aa305400a8007082e03bc084869510b61404115814d02e60892003cc1500aa125c1e383c100c211a40038305023e116c1098167033e14f200ac27b002901ae04b88ad00d501be0a0813e80d701bc03540978122003424b802b01fe201c1fa80a300da006c0288185029a059c2808aa102c219c43378095050e20dc416890b012d0246015879d02921e4c28d894d082e106c3c78055182e1d0c16d8bf711f5021e172820701c6065c25c860f11a901c6581849f033d008642486b8801b0294026800d0136006404e81a30a3600c404883ab00421a543498697125e19344b3847f0d4e245447980710fe204d44a281590586021a010c9610041024604e80190106247c048808a804303e401e400d89fa19bc41686770ffe013425580a512c2026407c80fd037e00343ba8773082e00844a2409981f21dda006c04d02320264470800c8133048c0d040978d4a1e82048c09d0a3600642578007015a245432d86590c9a20b423f897d12c2064c1438ac90079001e238818902ca163c08e82d9108a001a043c2e902e21714300407f82ce242203cc2db0fd901be1468bbf021101ae5c9810880cf19c433786790cf616fc41685b10b02003c15a82b700ce05443a9406780de05440a780eb0e81002e00589d902250036006876e805708ec0154043845e1d6c17a8754808308bc3b4402d88d600b201dc019013a00d4018800512ae118447c80e508fa11fc21081d5058601fa010c2db182d006e11b8456803301ac00d804b0a7e006404e80a7090600c4002803b0082010c010808f013204ac246848b07f211ac03c81cd040613c4033837104ca1464558841f0d1604cc46c40798096001404e80310086008404783f90b1e09941a5828715ee114c055818880cf11ac0f884e903de07a412d40218a3614fc03c80a508d6019c20b80ef12ae080c349864d009e021c051806d0a6a01440b1819d0041021e29e800b04fe0c6419b848109d6064c0f7826280cf013c235811301d2028c036831f09ca01441ad82050121010601e8019003600ec0bb809d0062001429f804b0a36029c4b0828d0d2a1a4c34d89e509f216fc2c0838d00ce14840c5825104a601040cb81ab0332121c07380e301da170420f8171167101061c6825104a6065c0d5819902fa038c2ec86530b7207fc24a82b90082052c0784067811e0fe4033403b8062006c025809d003200ec01e8043023e013c60a8093010b085400ac04f03ce00540778c1701d20bbc4b7407982f62bf2021c08301a21bf201dc09d0032006c025800512c200ec34c801f065e0cd4465823712ee00da01dc0ad014e007c11b803712c20a3434d858101f5007e018851b003e1a544ab811f01a1007e08f80bc8037027400c801b007600c400280870d32232c34985bf0d2a24bc01b808f090602d400f803d00b2022c11d853d04fe0b5c4e2888d0105007e047823b051a023c28d853f014e120c29e853704ca02941298251099601640cb81ab0116010c197837302de040400f4043831e038419a816e8077006c047853f00320274241803b081e00f4052803100860a340a8851b0bee1a94134869900f2232c38640798996029c03c81b702dd01e614680a70996010c0b789010356287a00dc393013a029c00d83f507fe02140a88043006207b4056807901160b540c3401b803602160428036810f02d44ab408580b2022c0188005035a073c041401b8a7e148404e812b0726029c241815100620014021801b04ca09cc033808500f202b4013c46b004d021604580c302f101e6246848b00f2168401780850b5e16ac3ff882d01b1010e11681ed0159006e01881510bee018c0a8801b088a18cc41689570061006e146803d0322034200cc09d00aa00dc02b8035028e02b4043809702a213d4053801b051a0a3c148803d007600640478485091a010c05c863510822ac4150827301b902e60a88043089211144f480d308360a8405c802f0d0e16942d680d480871a4c34c884111960a84222401b872608b40a884f5014e045401e803b0032023c242848d003609cc03c803f0086168407986150d2a1a642d688cb010a00bc149411582a2029c0bf86990d36232c2c0870d01f5025e02a8037028e02b402b8035013a029c19a8097007a0a3407d81830bd903ee11681510e22) (q (ReplayFast.packedGroup 6 0xd400680090006027400c8005000200d400a82650015000e00080070012003404180350062003c04e80190006022c44686410ffe1a5c015400f8002001401a400d8012009c06d80098002002401e400b8002001c02583f90e32035c34482870ca2096c0c98024801300040038035003200145594007800201ba001c2d500c60102000c0570002018402a806d00a2003412488fb0ce219dc337864d12ce1ffc41680d3000601ac0688007018e01c4062846101be0d5412c85d10bae29a401f82c30179000e00080510006015403688fb0cde20b4006802700ed000e006800100a2015403680db11f619bc4168076800300240018055027201540a68189001a02ac00b800b02060004118874c8017163c13c887b00150026001805503da0532001c003009a000c00484ff0cde20b400780b88013000c27f867712ce19c4420801b00122dac032818b0039002627f866f105a030c05c84ab0022002400086c70025002614784ff0ce2210404b867712ce1f0c361800901ce07944a8401b8006019c0218796802319dc4b3867110821ee43dd801b1351000e0018055005a13fc3388837004219ec2c086770ffe210400887c10ea61f243d584031022008c00f802e80472cac094818b0ed1007e02a8753016210744b4401189fe19c441b8021072619bc448882d10820044019801389fe19bc41680230ce2210404b86770ffe1a940708291005d004627f86711082025c02a883700420e4c33d85810cde224441686770afa1d2c3dc87a301a602541c481db01b200440548271008e17ec0148049050e01143b0805f003e033406588b7055e0b94009404580aa059411a805d044500be05480c9058a038c0488401024100b60018393001a009e60a804f0126028443d800b010a047a005c075005a22fc005400380d2000c03e879c801f003c59e40038006003401380690996015436987c10ea61da43e487ab09fe19dc3ff8811165619ec2c0800d049205440838047008a00bc171809f0216082a022c045083a02bc02d40458cf2232c42d808f0559000e03484ff0cf61604337882d10b6014c00787b9167a000c011810701aa05440478047130d003e27f866f105a014c02a86790b62003c33d8581119619c4420885b0089014e02a87490e9604443a2404581a603740a880d5008e0112013c16508d6009c0a2805310f501a627f86770ffe019c3c9879d0292029c03c845e80cf036c006404180820ea2011c28f004501963b487c10f9e2fcc3e4402b8056255a022c04500f5017e0d881b51271016e060820a80871e4c3ce80010f290106087806501662dda019c7a100660e2406c4033905a1e843c987b907120204034848d04e20072006c057001900a627e88430039005e1188748801b00340148041002e010c0064017801a005c0a6402980b6014404c802900b60034118803300d9016e0f6805f09fa19c43378841105a03ac02d815680bf07b4006803304621d044558742806700cc08d8117017e03bc15383c7027a25bc0744029816e0392011c4bd00fd006e1558bd0801b015c006801b00a202d457d401f83f206d40c0400d801a033c02f800d00aa13fc3388841004619e42d8866f105a19dc3ff800f003e1d043ba876d01a6100c0a9401f851a00a2006c01f0f821df413586d303da1da405d8a130cee19bc1ff87ff00ce1eac4cf87c91656003406482e7096e1f9a033c77d142602ec33d85810cf216c433b87ff07fa09ac1d581cf00e61d4c03387c90f1a0a2c093808c803f017c0f6801f0a0219bc416805b814612d408c401f839e13fc03986710cee19bc33c867b108219343ff882d0b621604084800f014a12d447c88ef0d4a03845ea813103b2041c16f808900b602a430885d3017a0c6c0ac801f091a0b14137819a80fb1e3c0a489b080e7018c0394029810e13fc50986710cde19ec0768841105a160403e86a500920cd4014405f8ee609ac02f8a1281db0a3406040cf8efa033c50940eb910e1cfa03dc2a1015201ea015c4170055039e24884d5035e0072015c8410c9a00ac00f83f501ed005600a804a81b73054031818c80ef018405b895700e10036082810700ed000e001800c80cf000c033403b800600ea003c00701b5039600188ae80f7000c03d409f8006027a023c003008d038e00188c68047000c01140e18006039206ec0031169036600181a481ab000c11040d380061302068c0070499033e00380f4818f001c0864069800601a2062c0071291002600180088187000c37140c18006162205ec00311a902e60018bfc816f001c59f40b5800e2d8a053c00310c902960038a188147001c5c44099800e2e7a04bc003094902060018080812b000c211409180061a0a047c003120d021e001883280ff000c2a14071800e1f1a037c007011d01b6003875080d7001c3e64061800e1efa028c0070fa900fe00184808057000c2924025800611fa00fc00308f9007600185268037001c3bd4015800e000c01a808f01a200740414011800614043378891105a06940ae4003800e000a006c41f09762192003c057002200340158019002a00d401e828d013a146c02580a700de00c400286a50d2a1a4c34c869b0c9a232c2c0847f0332065400d89dd000e13dc0be801f007e08dc1fb8919006d001e00d862100620a3402584f9041e093c01280c7000e) (ReplayFast.packedGroup 2 0x7000a00040188003011600e404e400380ae0bdc0048005000e00040188035095e012c00187190d0e1a24340892f0ca220b447b803a801300140038001006200d425781ed00b202b401b81fd02a208b4001899b06ca020c13580db0079000e00180010256001a002c0030002026a001c0570002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2463846 : (runProg 6 (evenMask 217) (s2463846,get4 s2463846 0) p2463846).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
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
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h32 h44 h45 h48 h52 h58 h59 h64 h90 h91 h105 h112 h114 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u26 := (R u90 Z1269 90)
  have u27 := (R u91 Z1322 91)
  have u96 := (R u32 Z1587 32)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u91 (R u90 Z1246 90) 91) 121)
  have u113 := (R (R (R (R u121 (R (R Z2945 u89 89) u105 105) 121) u122 122) u123 123) u125 125)
  have u49 := (R u113 Z2488 113)
  have u115 := (R u121 (R u114 (R u113 Z2516 113) 114) 121)
  have u117 := (R u121 (R u114 (R u113 Z2519 113) 114) 121)
  have u97 := (R u121 (R u114 (R u113 Z2522 113) 114) 121)
  have u81 := (R u121 (R u114 (R u113 Z2523 113) 114) 121)
  have good : Claims4 f s2463846 := ⟨⟨⟨⟨⟨(R u1 Z7 1),Z1193,Z2346,Z3651⟩,⟨(R u71 (R u70 Z345 70) 71),(R u90 Z1525 90),(R Z2726 u49 49),Z3873⟩,⟨(R u6 Z642 6),(R (R Z1824 u44 44) u52 52),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z3974⟩,⟨(R Z977 u52 52),Z2040,Z3339,Z4103⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R (R u91 (R Z1370 u89 89) 91) u123 123),(R u48 Z2392 48),Z3716⟩,⟨(R u90 Z453 90),Z1576,(R u114 Z2796 114),Z3898⟩,⟨(R u70 Z679 70),Z1905,Z3158,Z3996⟩,⟨(R (R (R Z1055 u69 69) u81 81) u117 117),Z2161,Z3415,(R Z4126 u115 115)⟩⟩,⟨⟨(R u6 Z262 6),(R u90 Z1415 90),(R u48 Z2450 48),Z3786⟩,⟨(R u91 Z516 91),(R u1 Z1647 1),Z2824,(R Z3928 u115 115)⟩,⟨(R u71 Z729 71),(R u70 Z1946 70),(R (R Z3232 u59 59) u64 64),Z4018⟩,⟨(R u70 Z1095 70),(R (R Z2219 u105 105) u123 123),Z3500,(R Z4157 u115 115)⟩⟩,⟨⟨(R u71 Z303 71),(R (R Z1479 u89 89) u125 125),(R (R (R Z2616 u49 49) u52 52) u59 59),Z3830⟩,⟨Z574,Z1752,Z2896,Z3946⟩,⟨(R u90 Z882 90),(R u71 Z1994 71),(R (R Z3313 u96 96) u112 112),(R Z4043 u117 117)⟩,⟨(R u71 Z1144 71),(R Z2274 u112 112),Z3559,(R u71 Z1144 71)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1213 u96 96),Z2362,Z3658⟩,⟨(R u1 Z379 1),(R u32 Z1536 32),Z2757,Z3877⟩,⟨(R u6 Z650 6),Z1836,Z3096,Z3978⟩,⟨Z995,(R u57 Z2067 57),Z3373,Z4110⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R (R u91 (R Z1374 u89 89) 91) u123 123),Z2419,Z3722⟩,⟨(R u90 Z466 90),(R u32 Z1588 32),Z2807,Z3903⟩,⟨(R u7 Z697 7),(R u6 Z1915 6),(R (R Z3181 u58 58) u64 64),(R Z4004 u115 115)⟩,⟨(R u6 Z1065 6),(R (R Z2168 u105 105) u122 122),Z3430,Z4130⟩⟩,⟨⟨(R u70 Z273 70),Z1428,(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3792⟩,⟨Z528,Z1695,(R (R Z2858 u115 115) u117 117),Z3932⟩,⟨(R u48 Z746 48),Z1958,Z3245,(R Z4026 u115 115)⟩,⟨(R u70 Z1103 70),Z2251,Z3510,(R Z4161 u117 117)⟩⟩,⟨⟨(R u71 Z311 71),(R u32 Z1484 32),(R u114 Z2685 114),Z3835⟩,⟨Z579,Z1768,Z2907,Z3958⟩,⟨Z898,(R u71 Z2002 71),Z3317,Z4047⟩,⟨(R u71 Z1152 71),Z2317,Z3611,(R u71 Z1152 71)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R Z1237 u26 26) u27 27),Z2374,Z3670⟩,⟨(R u65 Z405 65),(R u32 Z1544 32),Z2768,Z3881⟩,⟨(R u70 Z664 70),Z1848,(R (R Z3101 u122 122) u123 123),Z3982⟩,⟨Z1003,(R u57 Z2080 57),Z3380,(R Z4114 u45 45)⟩⟩,⟨⟨Z162,(R u32 Z1394 32),Z2424,Z3757⟩,⟨Z481,(R u32 Z1599 32),Z2813,Z3915⟩,⟨(R u7 Z706 7),(R u6 Z1923 6),Z3198,Z4008⟩,⟨(R u6 Z1073 6),(R (R Z2191 u44 44) u59 59),Z3437,(R Z4136 u45 45)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z1450,(R u114 (R u113 Z2573 113) 114),Z3806⟩,⟨(R Z550 u44 44),(R Z1718 u50 50),Z2875,Z3936⟩,⟨(R u48 (R u32 Z758 32) 48),(R u7 Z1968 7),(R (R Z3258 u123 123) u125 125),Z4030⟩,⟨(R u7 Z1118 7),Z2258,Z3519,Z4165⟩⟩,⟨⟨Z315,(R u32 Z1496 32),(R u114 Z2689 114),Z3859⟩,⟨(R (R Z602 u5 5) u45 45),(R (R Z1795 u97 97) u115 115),Z2911,(R Z3962 u45 45)⟩,⟨(R Z919 u27 27),Z2011,Z3321,(R Z4081 u45 45)⟩,⟨Z1158,(R (R Z2327 u105 105) u125 125),Z3616,Z1158⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R u90 (R Z1318 u89 89) 90) u122 122),(R u48 Z2387 48),Z3708⟩,⟨(R Z442 u26 26),(R u91 Z1571 91),(R u114 Z2791 114),Z3885⟩,⟨(R u70 Z673 70),Z1852,(R u57 Z3112 57),Z3992⟩,⟨Z1022,(R (R Z2141 u44 44) u58 58),Z3386,Z4120⟩⟩,⟨⟨Z190,(R u91 (R u90 Z1405 90) 91),(R Z2432 u112 112),Z3761⟩,⟨(R u91 Z503 91),(R (R u32 Z1611 32) u64 64),Z2819,Z3919⟩,⟨(R u71 Z721 71),(R u70 Z1938 70),(R (R Z3206 u122 122) u125 125),Z4012⟩,⟨Z1079,Z2201,Z3445,(R (R Z4153 u115 115) u117 117)⟩⟩,⟨⟨(R u7 Z297 7),Z1462,(R u114 Z2586 114),Z3826⟩,⟨Z562,(R Z1741 u97 97),(R (R Z2885 u52 52) u64 64),Z3941⟩,⟨(R u1 Z804 1),(R u7 Z1978 7),Z3291,Z4037⟩,⟨(R u7 Z1127 7),Z2265,Z3545,(R u7 Z1127 7)⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u90 Z1513 90),(R Z2698 u115 115),Z3863⟩,⟨Z619,Z1800,(R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59),(R Z3970 u117 117)⟩,⟨Z956,Z2023,Z3331,Z4087⟩,⟨(R u32 Z1174 32),(R u48 Z2341 48),Z3620,(R u32 Z1174 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z1196,Z2348,Z3652⟩,⟨Z368,(R u90 Z1526 90),Z2753,Z3874⟩,⟨(R u6 Z644 6),(R (R Z1825 u44 44) u52 52),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),Z3975⟩,⟨Z978,Z2049,Z3341,(R Z4104 u45 45)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R (R u91 (R Z1371 u89 89) 91) u123 123),Z2399,Z3718⟩,⟨(R u90 Z457 90),(R u91 Z1578 91),(R u114 Z2797 114),Z3900⟩,⟨(R u7 Z691 7),(R u6 Z1909 6),Z3178,(R Z3997 u45 45)⟩,⟨(R (R (R Z1056 u69 69) u81 81) u117 117),(R (R Z2164 u105 105) u122 122),Z3417,(R Z4127 u117 117)⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R u90 Z1416 90),(R (R u48 (R Z2456 u44 44) 48) u64 64),Z3787⟩,⟨(R u91 Z519 91),(R u1 Z1653 1),Z2840,(R Z3929 u117 117)⟩,⟨(R u71 Z730 71),(R u70 Z1947 70),(R (R Z3233 u59 59) u64 64),Z4021⟩,⟨(R u70 Z1097 70),(R (R Z2220 u105 105) u123 123),Z3501,(R Z4158 u117 117)⟩⟩,⟨⟨(R u71 Z308 71),(R (R Z1480 u89 89) u125 125),(R (R (R Z2618 u49 49) u52 52) u59 59),Z3831⟩,⟨Z575,Z1754,Z2902,Z3952⟩,⟨(R u114 Z884 114),(R u71 Z1997 71),(R (R Z3314 u96 96) u112 112),Z4044⟩,⟨(R u71 Z1146 71),(R Z2275 u112 112),Z3591,(R u71 Z1146 71)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R Z1214 u96 96),Z2363,Z3661⟩,⟨(R u1 Z382 1),(R u32 Z1537 32),Z2761,Z3878⟩,⟨(R u6 Z651 6),Z1840,Z3097,Z3979⟩,⟨Z998,(R u57 Z2072 57),Z3375,Z4111⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1375,Z2420,Z3752⟩,⟨Z469,(R u32 Z1589 32),Z2808,Z3904⟩,⟨(R u7 Z700 7),(R u6 Z1918 6),(R Z3182 u64 64),(R Z4005 u117 117)⟩,⟨(R u6 Z1067 6),Z2170,Z3432,Z4131⟩⟩,⟨⟨(R u70 Z277 70),Z1429,(R u114 (R u113 Z2568 113) 114),Z3801⟩,⟨Z532,Z1698,Z2859,Z3933⟩,⟨(R u48 (R u32 Z749 32) 48),(R u7 Z1962 7),Z3246,(R Z4027 u117 117)⟩,⟨Z1105,Z2252,Z3512,Z4162⟩⟩,⟨⟨(R u71 Z312 71),(R u32 Z1485 32),(R u114 Z2686 114),Z3837⟩,⟨Z580,Z1769,Z2908,Z3959⟩,⟨Z902,(R u71 Z2003 71),Z3318,Z4078⟩,⟨(R u71 Z1153 71),(R (R Z2323 u105 105) u125 125),Z3613,(R u71 Z1153 71)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u90 Z1306 90),(R Z2377 u112 112),Z3689⟩,⟨(R (R Z417 u89 89) u105 105),Z1549,(R Z2776 u50 50),Z3882⟩,⟨(R u70 Z667 70),Z1849,(R (R Z3102 u122 122) u123 123),Z3987⟩,⟨Z1004,Z2117,Z3382,(R Z4117 u115 115)⟩⟩,⟨⟨Z187,Z1395,Z2425,Z3758⟩,⟨Z487,(R u32 Z1601 32),Z2815,Z3916⟩,⟨Z709,(R u6 Z1924 6),Z3199,Z4009⟩,⟨(R u6 Z1074 6),(R (R Z2193 u44 44) u59 59),Z3439,(R Z4137 u45 45)⟩⟩,⟨⟨(R u7 Z285 7),Z1451,(R u114 (R u113 Z2574 113) 114),Z3810⟩,⟨(R Z552 u44 44),(R u114 Z1731 114),(R (R Z2880 u52 52) u64 64),Z3937⟩,⟨(R (R Z789 u96 96) u112 112),(R u7 Z1971 7),(R (R Z3259 u123 123) u125 125),Z4031⟩,⟨(R u7 Z1120 7),Z2259,Z3524,Z4166⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u32 Z1497 32),Z2690,Z3860⟩,⟨Z613,(R (R Z1796 u97 97) u115 115),(R u57 Z2924 57),(R Z3967 u115 115)⟩,⟨(R u91 Z929 91),(R u48 Z2016 48),Z3323,(R Z4084 u115 115)⟩,⟨Z1163,(R (R Z2328 u105 105) u125 125),Z3617,Z1163⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R u90 (R Z1319 u89 89) 90) u122 122),(R u48 Z2388 48),Z3710⟩,⟨(R Z446 u26 26),(R u91 Z1572 91),(R u114 Z2792 114),Z3886⟩,⟨(R u70 Z674 70),(R (R Z1874 u5 5) u45 45),(R u57 Z3116 57),Z3993⟩,⟨(R Z1025 u5 5),(R (R Z2143 u44 44) u58 58),Z3388,Z4121⟩⟩,⟨⟨(R u6 Z255 6),(R u91 Z1409 91),(R Z2433 u112 112),Z3762⟩,⟨Z504,(R (R u32 Z1612 32) u64 64),Z2820,Z3920⟩,⟨(R u71 Z723 71),(R u70 Z1940 70),(R (R Z3207 u122 122) u125 125),Z4013⟩,⟨(R u70 Z1089 70),Z2203,Z3463,(R Z4154 u115 115)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R (R Z1476 u89 89) u125 125),(R (R u114 Z2593 114) u122 122),Z3827⟩,⟨Z563,Z1746,Z2887,Z3942⟩,⟨(R u1 Z806 1),(R u71 Z1988 71),Z3292,Z4038⟩,⟨(R u7 Z1130 7),Z2269,Z3546,(R u7 Z1130 7)⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u90 Z1514 90),Z2704,Z3864⟩,⟨Z622,Z1806,Z3052,Z3971⟩,⟨(R Z973 u52 52),(R u48 Z2025 48),Z3333,Z4088⟩,⟨(R u32 Z1178 32),(R u48 Z2342 48),Z3632,(R u32 Z1178 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1202,Z2360,Z3654⟩,⟨(R u1 Z370 1),(R Z1531 u96 96),Z2755,Z3875⟩,⟨(R u6 Z647 6),Z1827,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),Z3976⟩,⟨Z984,(R Z2059 u112 112),Z3353,(R Z4107 u115 115)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R (R u91 (R Z1372 u89 89) 91) u123 123),Z2401,Z3719⟩,⟨(R u90 Z459 90),(R u91 Z1579 91),(R Z2803 u117 117),Z3901⟩,⟨(R u7 Z694 7),(R u6 Z1912 6),(R (R Z3179 u58 58) u64 64),(R Z3998 u45 45)⟩,⟨Z1057,(R (R Z2166 u105 105) u122 122),Z3425,Z4128⟩⟩,⟨⟨(R u70 Z271 70),(R u90 Z1417 90),(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3789⟩,⟨Z522,(R u1 Z1655 1),Z2841,(R Z3930 u117 117)⟩,⟨(R u71 Z732 71),(R u70 Z1949 70),(R (R Z3234 u59 59) u64 64),Z4022⟩,⟨(R u70 Z1100 70),(R Z2221 u123 123),Z3506,(R Z4159 u117 117)⟩⟩,⟨⟨(R u71 Z309 71),Z1481,(R (R Z2620 u49 49) u59 59),Z3832⟩,⟨Z577,Z1760,Z2903,Z3956⟩,⟨(R u114 (R u90 Z886 90) 114),(R u71 Z1999 71),(R (R Z3315 u96 96) u112 112),Z4045⟩,⟨(R u71 Z1148 71),Z2304,Z3598,(R u71 Z1148 71)⟩⟩⟩,⟨⟨⟨Z35,(R u57 Z1234 57),Z2365,Z3663⟩,⟨(R u65 Z396 65),(R u32 Z1538 32),Z2762,Z3879⟩,⟨(R u6 Z653 6),Z1846,(R (R Z3099 u122 122) u123 123),Z3980⟩,⟨Z1001,(R u57 Z2074 57),Z3376,Z4112⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u32 Z1392 32),Z2421,Z3753⟩,⟨Z474,(R u32 Z1590 32),Z2810,Z3906⟩,⟨(R u7 Z703 7),(R u6 Z1920 6),(R Z3183 u58 58),(R Z4006 u117 117)⟩,⟨(R u6 Z1069 6),Z2181,Z3434,(R (R Z4134 u45 45) u115 115)⟩⟩,⟨⟨(R u70 Z278 70),Z1430,(R u114 (R u113 Z2570 113) 114),Z3803⟩,⟨Z538,Z1704,Z2863,Z3934⟩,⟨(R u32 Z751 32),(R u7 Z1965 7),Z3247,Z4028⟩,⟨Z1110,Z2253,Z3514,Z4163⟩⟩,⟨⟨(R u71 Z313 71),Z1490,(R u114 Z2687 114),Z3854⟩,⟨Z583,Z1772,Z2909,Z3960⟩,⟨Z905,(R u71 Z2004 71),Z3319,Z4079⟩,⟨(R u71 Z1155 71),(R (R Z2325 u105 105) u125 125),Z3614,(R u71 Z1155 71)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u90 Z1307 90),(R Z2381 u112 112),Z3696⟩,⟨Z421,Z1550,(R Z2779 u50 50),Z3883⟩,⟨(R u70 Z668 70),Z1850,(R u57 Z3106 57),Z3988⟩,⟨Z1013,(R (R Z2138 u44 44) u58 58),Z3384,(R Z4118 u117 117)⟩⟩,⟨⟨Z188,(R u91 (R u90 Z1403 90) 91),Z2427,Z3759⟩,⟨(R Z495 u27 27),(R (R u32 Z1609 32) u64 64),Z2817,Z3917⟩,⟨(R u71 Z714 71),(R u6 Z1925 6),Z3200,Z4010⟩,⟨(R u6 Z1076 6),(R (R Z2194 u44 44) u59 59),Z3441,(R Z4138 u45 45)⟩⟩,⟨⟨(R u7 Z286 7),Z1452,(R u114 (R u113 Z2577 113) 114),Z3817⟩,⟨(R Z553 u44 44),(R u114 Z1733 114),(R (R Z2881 u52 52) u64 64),Z3938⟩,⟨(R (R Z790 u96 96) u112 112),(R u7 Z1976 7),(R (R Z3260 u123 123) u125 125),Z4034⟩,⟨(R u7 Z1122 7),Z2263,Z3528,Z4167⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z1506 u26 26),Z2691,Z3861⟩,⟨Z616,(R (R Z1798 u97 97) u115 115),(R u57 Z2925 57),(R Z3968 u115 115)⟩,⟨(R (R Z947 u81 81) u115 115),(R u48 Z2019 48),Z3327,(R Z4085 u117 117)⟩,⟨(R u32 Z1168 32),Z2329,Z3618,(R u32 Z1168 32)⟩⟩⟩,⟨⟨⟨Z88,(R (R u90 (R Z1320 u89 89) 90) u122 122),(R u48 Z2389 48),Z3713⟩,⟨(R u90 Z450 90),(R u91 Z1573 91),Z2793,Z3896⟩,⟨(R u70 Z676 70),Z1880,(R u57 Z3118 57),Z3994⟩,⟨Z1032,Z2154,Z3390,Z4122⟩⟩,⟨⟨(R u6 Z256 6),(R u91 Z1410 91),(R u48 Z2439 48),Z3763⟩,⟨(R u91 Z506 91),(R (R u32 Z1613 32) u64 64),Z2821,(R Z3921 u45 45)⟩,⟨(R u71 Z726 71),(R u70 Z1941 70),(R (R Z3209 u122 122) u125 125),Z4014⟩,⟨(R u70 Z1091 70),Z2205,Z3465,(R Z4155 u115 115)⟩⟩,⟨⟨(R u71 Z301 71),(R (R Z1477 u89 89) u125 125),Z2613,Z3828⟩,⟨Z568,Z1748,Z2890,Z3944⟩,⟨(R Z814 u49 49),(R u71 Z1991 71),Z3295,(R Z4039 u45 45)⟩,⟨(R u71 Z1139 71),(R Z2271 u112 112),Z3550,(R u71 Z1139 71)⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z1516,(R Z2721 u49 49),Z3866⟩,⟨Z625,(R (R Z1820 u44 44) u52 52),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3972⟩,⟨(R Z975 u52 52),(R u48 Z2028 48),Z3335,Z4089⟩,⟨(R u32 Z1181 32),(R u48 Z2343 48),Z3644,(R u32 Z1181 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z1210 u96 96),Z2361,Z3656⟩,⟨(R u1 Z376 1),Z1534,Z2756,Z3876⟩,⟨(R u6 Z648 6),Z1833,Z3095,Z3977⟩,⟨Z988,(R Z2061 u112 112),Z3372,(R Z4108 u117 117)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R (R u91 Z1373 91) u123 123),(R Z2408 u45 45),Z3721⟩,⟨(R u90 Z463 90),(R Z1584 u96 96),Z2806,Z3902⟩,⟨(R u7 Z695 7),(R u6 Z1914 6),(R (R Z3180 u58 58) u64 64),(R Z4003 u115 115)⟩,⟨(R u6 Z1060 6),(R (R Z2167 u105 105) u122 122),Z3427,Z4129⟩⟩,⟨⟨(R u70 Z272 70),Z1421,(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3791⟩,⟨Z527,Z1693,(R (R Z2855 u115 115) u117 117),Z3931⟩,⟨(R u32 Z745 32),(R u70 Z1951 70),(R (R Z3236 u59 59) u64 64),(R Z4023 u45 45)⟩,⟨(R u70 Z1102 70),(R (R Z2222 u105 105) u123 123),Z3508,(R Z4160 u117 117)⟩⟩,⟨⟨(R u71 Z310 71),(R u32 Z1483 32),(R u114 Z2684 114),Z3833⟩,⟨Z578,Z1763,Z2906,Z3957⟩,⟨(R u114 (R u90 Z889 90) 114),(R u71 Z2000 71),(R (R Z3316 u96 96) u112 112),Z4046⟩,⟨(R u71 Z1150 71),Z2306,Z3602,(R u71 Z1150 71)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u57 Z1235 57),Z2372,Z3665⟩,⟨(R u65 Z399 65),(R u32 Z1543 32),Z2767,Z3880⟩,⟨(R u70 Z661 70),Z1847,(R (R Z3100 u122 122) u123 123),Z3981⟩,⟨Z1002,(R u57 Z2078 57),Z3378,Z4113⟩⟩,⟨⟨Z161,(R u32 Z1393 32),Z2422,Z3756⟩,⟨Z478,(R u32 Z1593 32),Z2811,Z3912⟩,⟨(R u7 Z704 7),(R u6 Z1921 6),(R (R Z3184 u58 58) u64 64),Z4007⟩,⟨(R u6 Z1071 6),Z2185,Z3436,(R (R Z4135 u45 45) u117 117)⟩⟩,⟨⟨(R u70 Z279 70),Z1433,(R u114 (R u113 Z2571 113) 114),Z3805⟩,⟨Z548,(R Z1716 u50 50),Z2869,Z3935⟩,⟨(R u48 (R u32 Z755 32) 48),(R u7 Z1967 7),Z3257,Z4029⟩,⟨(R u7 Z1116 7),Z2257,Z3515,Z4164⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1491,(R u114 Z2688 114),Z3858⟩,⟨Z592,Z1777,Z2910,(R Z3961 u45 45)⟩,⟨Z911,Z2005,Z3320,Z4080⟩,⟨(R u71 Z1156 71),(R Z2326 u125 125),Z3615,(R u71 Z1156 71)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R u90 (R Z1317 u89 89) 90) u122 122),Z2382,Z3707⟩,⟨Z434,(R Z1560 u27 27),(R u114 Z2790 114),Z3884⟩,⟨(R u70 Z670 70),Z1851,(R u57 Z3110 57),Z3991⟩,⟨Z1019,(R (R Z2140 u44 44) u58 58),Z3385,Z4119⟩⟩,⟨⟨Z189,(R u91 (R u90 Z1404 90) 91),(R Z2430 u112 112),Z3760⟩,⟨(R Z500 u27 27),(R (R u32 Z1610 32) u64 64),Z2818,Z3918⟩,⟨(R u71 Z720 71),(R u70 Z1935 70),(R (R Z3205 u122 122) u125 125),Z4011⟩,⟨(R u6 Z1077 6),(R (R Z2195 u44 44) u59 59),Z3443,(R Z4139 u45 45)⟩⟩,⟨⟨(R u7 Z287 7),Z1453,(R u114 Z2580 114),Z3823⟩,⟨Z557,(R u114 Z1736 114),(R (R Z2884 u52 52) u64 64),Z3940⟩,⟨(R u1 Z798 1),(R u7 Z1977 7),(R (R Z3263 u123 123) u125 125),Z4036⟩,⟨(R u7 Z1124 7),Z2264,Z3534,(R u7 Z1124 7)⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u90 Z1512 90),Z2693,Z3862⟩,⟨Z618,Z1799,(R u57 Z2928 57),(R Z3969 u117 117)⟩,⟨Z951,(R u48 Z2022 48),Z3328,Z4086⟩,⟨(R u32 Z1172 32),(R u48 Z2340 48),Z3619,(R u32 Z1172 32)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u91 Z1354 91),(R u48 Z2390 48),Z3715⟩,⟨Z451,Z1575,Z2794,Z3897⟩,⟨(R u70 Z677 70),(R (R (R Z1901 u69 69) u97 97) u117 117),(R u57 Z3123 57),Z3995⟩,⟨(R (R (R Z1053 u69 69) u81 81) u117 117),Z2156,Z3412,(R Z4123 u45 45)⟩⟩,⟨⟨(R u6 Z257 6),(R u91 Z1411 91),(R u48 Z2444 48),Z3784⟩,⟨(R u91 Z510 91),(R u1 Z1644 1),Z2823,(R Z3927 u115 115)⟩,⟨(R u71 Z727 71),(R u70 Z1944 70),Z3211,Z4015⟩,⟨(R u70 Z1093 70),(R (R Z2217 u105 105) u123 123),Z3486,(R Z4156 u115 115)⟩⟩,⟨⟨(R u71 Z302 71),(R Z1478 u125 125),(R (R (R Z2615 u49 49) u52 52) u59 59),Z3829⟩,⟨Z569,Z1749,Z2893,Z3945⟩,⟨Z845,(R u71 Z1993 71),Z3301,(R Z4042 u115 115)⟩,⟨(R u71 Z1142 71),(R Z2272 u112 112),Z3553,(R u71 Z1142 71)⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z1517,(R Z2722 u49 49),Z3868⟩,⟨(R Z627 u69 69),(R (R Z1823 u44 44) u52 52),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z3973⟩,⟨(R Z976 u52 52),Z2034,Z3337,Z4102⟩,⟨Z1186,(R u48 Z2345 48),Z3645,Z1186⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2463846 ok2463846)
