import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s2388665 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 139104127639725) (lf 155653) (lf 155653)) (node (lf 12013838499) (lf 14228168788) (lf 12013838499) (lf 12013838499)) (lf 4228358187) (lf 414377900465750036)) (node (node (lf 385041) (lf 508967238280806448) (lf 385041) (lf 385041)) (node (lf 22542605918217) (lf 15704662122) (lf 22542605918217) (lf 22542605918217)) (lf 4094107697) (lf 68725718605909)) (node (node (lf 7822122132367603810436) (lf 3162371) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3288719399) (lf 125358956118106) (lf 3288719399) (lf 3288719399)) (lf 127007486173379) (lf 15504023779)) (node (node (lf 4093911069) (lf 3293509) (lf 4093911069) (lf 4093911069)) (lf 101716973740197) (lf 3984911095072614334532) (lf 132506789404841))) (node (node (node (lf 1597603) (lf 69826572574827) (lf 1597603) (lf 1597603)) (node (lf 55528894341157) (lf 1187847) (lf 55528894341157) (lf 55528894341157)) (lf 499757) (lf 122060287819926)) (node (node (lf 139273) (lf 9445818464107210014896) (lf 139273) (lf 139273)) (node (lf 128105521160357) (lf 131951596797976) (lf 128105521160357) (lf 128105521160357)) (lf 3615931174303144902723) (lf 139103053766813)) (node (node (lf 10671546515) (lf 3195149) (lf 10671546515) (lf 10671546515)) (node (lf 16040452267) (lf 138554169589866) (lf 16040452267) (lf 16040452267)) (lf 128106595147973) (lf 59380406698020)) (node (node (lf 8117414157133615939732) (lf 3162451) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 30239992635415) (lf 7449747535) (lf 59930565173291))) (node (node (node (lf 1122439) (lf 110621361578709332567638062) (lf 1122439) (lf 1122439)) (node (lf 8412526040113556504708) (lf 14630838362) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 139100905971869) (lf 14564368537)) (node (node (lf 5570256915) (lf 68726725247036) (lf 5570256915) (lf 5570256915)) (node (lf 96218878664867) (lf 116560312827956) (lf 96218878664867) (lf 96218878664867)) (lf 55530505183301) (lf 12913288357382577569822)) (node (node (lf 101715094462613) (lf 3162391) (lf 101715094462613) (lf 101715094462613)) (lf 132503030849705) (lf 8560226109437932765320) (lf 1044961022799544484)) (node (node (lf 14966595743) (lf 3195245) (lf 14966595743) (lf 14966595743)) (lf 855785096552530086) (lf 16040845519) (lf 1071986469458690218))) (node (node (node (lf 368645) (lf 140203773485231) (lf 368645) (lf 368645)) (node (lf 100616656707747) (lf 11275477032) (lf 100616656707747) (lf 100616656707747)) (lf 4228309023) (lf 423388398255423514)) (node (node (lf 46732801155093) (lf 8523595838) (lf 46732801155093) (lf 46732801155093)) (node (lf 7315234853) (lf 139650191573046) (lf 7315234853) (lf 7315234853)) (lf 8412634141899923931268) (lf 51683221241936)) (node (node (lf 6107127827) (lf 3309863) (lf 6107127827) (lf 6107127827)) (lf 12148170915) (lf 129207314800843) (lf 131407277777095)) (node (node (lf 270361) (lf 1106053) (lf 270361) (lf 270361)) (lf 31339638497305) (lf 941365585509941392) (lf 62129722662957)))) (node (node (node (node (lf 286739) (lf 139104396091597) (lf 286739) (lf 286739)) (node (lf 15235080355) (lf 15301910628) (lf 15235080355) (lf 15235080355)) (lf 4228276267) (lf 119311307415701)) (node (node (lf 9961593105864873607174) (lf 141303419363565) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 252224121671548936) (lf 16912621692) (lf 252224121671548936) (lf 252224121671548936)) (lf 34088887451680) (lf 6241820749)) (node (node (lf 30238650343447) (lf 3227907) (lf 30238650343447) (lf 30238650343447)) (node (lf 4228243499) (lf 138553095848026) (lf 4228243499) (lf 4228243499)) (lf 1646665) (lf 15772475619)) (node (node (lf 6241624093) (lf 3227975) (lf 6241624093) (lf 6241624093)) (lf 99517816152213) (lf 15906480331) (lf 128108474212521))) (node (node (node (lf 172037) (lf 62129856897103) (lf 172037) (lf 172037)) (node (lf 99517145063587) (lf 10201653272) (lf 99517145063587) (lf 99517145063587)) (lf 4094074909) (lf 1777753)) (node (node (lf 1187977) (lf 9445818463007429755056) (lf 1187977) (lf 1187977)) (node (lf 128105521160329) (lf 100066832859176) (lf 128105521160329) (lf 128105521160329)) (lf 13624729795) (lf 995415378645057692)) (node (node (lf 1253401) (lf 3326221) (lf 1253401) (lf 1253401)) (node (lf 8781505959783715651750) (lf 139654889193596) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 128107668906183) (lf 130307766132963)) (node (node (lf 4228128799) (lf 3178845) (lf 4228128799) (lf 4228128799)) (lf 252231819058266134) (lf 6375989319) (lf 495455339820105802))) (node (node (node (lf 1122313) (lf 140203907735787) (lf 1122313) (lf 1122313)) (node (lf 30239724216359) (lf 15436144742) (lf 30239724216359) (lf 30239724216359)) (lf 138551150084252) (lf 1794139)) (node (node (lf 12013707411) (lf 141304224522429) (lf 12013707411) (lf 12013707411)) (node (lf 95669055742114) (lf 128654940913716) (lf 95669055742114) (lf 95669055742114)) (lf 97926681079912863791333380) (lf 140202699612367)) (node (node (lf 119309428007049) (lf 3162395) (lf 119309428007049) (lf 119309428007049)) (lf 1080961228892078224) (lf 1663051) (lf 61029808365607)) (node (node (lf 12819095703) (lf 3162479) (lf 12819095703) (lf 12819095703)) (lf 855784546461073558) (lf 62127843434573) (lf 1941613))) (node (node (node (lf 9887797121271134814212) (lf 9372026984762366017710) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 127005875314855) (lf 12215001142) (lf 127005875314855) (lf 127005875314855)) (lf 69823216672815) (lf 122060556427466)) (node (node (lf 83418980840616371454885892) (lf 141304358756543) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11611234469) (lf 126457259802696) (lf 11611234469) (lf 11611234469)) (lf 1630279) (lf 50583441113120)) (node (node (lf 120407060603027) (lf 3244331) (lf 120407060603027) (lf 120407060603027)) (lf 819754100241744018) (lf 1053962173398221003) (lf 131407143526567)) (node (node (lf 1335331) (lf 1187973) (lf 1335331) (lf 1335331)) (lf 466985) (lf 5704933395) (lf 68726792429613)))) (node (node (node (node (lf 1204357) (lf 9298240007368016167116) (lf 1204357) (lf 1204357)) (node (lf 1351717) (lf 15704563818) (lf 1351717) (lf 1351717)) (lf 279256165601591322) (lf 120960776315028)) (node (node (lf 1302663) (lf 141303419363505) (lf 1302663) (lf 1302663)) (node (lf 101716168335525) (lf 98966247473176) (lf 101716168335525) (lf 101716168335525)) (lf 1597507) (lf 8389369885)) (node (node (lf 10256632912558071889926) (lf 3318163) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 7449600047) (lf 131956697071716) (lf 7449600047) (lf 7449600047)) (lf 44535120437257) (lf 15772442787)) (node (node (lf 12684861595) (lf 3162443) (lf 12684861595) (lf 12684861595)) (lf 103915996881045) (lf 14832738501) (lf 1049465172316979368))) (node (node (node (lf 1220741) (lf 69826438324327) (lf 1220741) (lf 1220741)) (node (lf 125906229436579) (lf 12080701492) (lf 125906229436579) (lf 125906229436579)) (lf 4094074925) (lf 5973385289)) (node (node (lf 1204243) (lf 6577340466) (lf 1204243) (lf 1204243)) (node (lf 8560118005452542083208) (lf 125355600674856) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1613893) (lf 1826911)) (node (node (lf 18143619751945) (lf 3260687) (lf 18143619751945) (lf 18143619751945)) (lf 7583703087) (lf 128107132035269) (lf 130307497681061)) (node (node (lf 6375596059) (lf 3162463) (lf 6375596059) (lf 6375596059)) (lf 101717107957927) (lf 14027448519) (lf 495454789460115498))) (node (node (node (lf 79791760605864921497911300) (lf 132507192058063) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 56628003266595) (lf 16107233392) (lf 56628003266595) (lf 56628003266595)) (lf 516127) (lf 51133398278219)) (node (node (lf 801725406134829203) (lf 140754468700348) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 3288703019) (lf 109963377180726) (lf 3288703019) (lf 3288703019)) (lf 117111747289283) (lf 1144036915530023070)) (node (node (lf 7969822186296669536392) (lf 3178789) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 3557187619) (lf 12175256455500821782594) (lf 60480052543526)) (node (node (lf 1318945) (lf 3309935) (lf 1318945) (lf 1318945)) (lf 3825655849) (lf 5436448841) (lf 62129722712109))) (node (node (node (lf 1286277) (lf 9372022478413690945710) (lf 1286277) (lf 1286277)) (node (lf 127005875364007) (lf 14228267092) (lf 127005875364007) (lf 127005875364007)) (lf 105015575691422) (lf 120960977551514)) (node (node (lf 99516339626131) (lf 140754602934462) (lf 99516339626131) (lf 99516339626131)) (node (lf 12685025453) (lf 139651399532616) (lf 12685025453) (lf 12685025453)) (lf 12027628456416746422278) (lf 6778806339)) (node (node (lf 119857237680274) (lf 3211569) (lf 119857237680274) (lf 119857237680274)) (lf 29140480991253) (lf 6241755211) (lf 1071984270166999206)) (node (node (lf 6644080675) (lf 11275378728) (lf 6644080675) (lf 6644080675)) (lf 101717107974297) (lf 1744981) (lf 132507057873125)))) (node (node (node (node (lf 1335431) (lf 9298226494919463764140) (lf 1335431) (lf 1335431)) (node (lf 55528894275619) (lf 16912523388) (lf 55528894275619) (lf 55528894275619)) (lf 32988704620570) (lf 14967054487)) (node (node (lf 1695903) (lf 141303419314385) (lf 1695903) (lf 1695903)) (node (lf 128105521160359) (lf 119856968712216) (lf 128105521160359) (lf 128105521160359)) (lf 6644342851) (lf 121510733455565)) (node (node (lf 100615985504407) (lf 3211529) (lf 100615985504407) (lf 100615985504407)) (node (lf 12819243183) (lf 131956831289446) (lf 12819243183) (lf 12819243183)) (lf 396360752573235208) (lf 59930162520101)) (node (node (lf 14832378013) (lf 3178833) (lf 14832378013) (lf 14832378013)) (lf 846776247694688404) (lf 1695823) (lf 61030211084387))) (node (node (node (lf 73735) (lf 69826438324271) (lf 73735) (lf 73735)) (node (lf 125906229502117) (lf 13422878792) (lf 125906229502117) (lf 125906229502117)) (lf 8389107741) (lf 5973286937)) (node (node (lf 5570207763) (lf 68726792364093) (lf 5570207763) (lf 5570207763)) (node (lf 7181017131) (lf 138549740404776) (lf 7181017131) (lf 7181017131)) (lf 46734412128323) (lf 8523604047)) (node (node (lf 3246879172297385738248) (lf 3195157) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 7583703081) (lf 128106595131529) (lf 128108474179749)) (node (node (lf 3468267126628559306774) (lf 3318163) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 105015642841255) (lf 14966972619) (lf 131407411962059))) (node (node (node (lf 7379454313395251101828) (lf 140203773485287) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 88859811084653856798556166) (lf 17046757502) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 8523341879) (lf 423388948615282762)) (node (node (lf 46731190509587) (lf 2089087) (lf 46731190509587) (lf 46731190509587)) (node (lf 3288703013) (lf 126456051843126) (lf 3288703013) (lf 3288703013)) (lf 125907840344261) (lf 6376071201)) (node (node (lf 2080612379) (lf 3326245) (lf 2080612379) (lf 2080612379)) (lf 3691405331) (lf 129206375243971) (lf 495452590436827174)) (node (node (lf 270367) (lf 3219847) (lf 270367) (lf 270367)) (lf 3825655833) (lf 101553901283135817486237712) (lf 68726792478797))) (node (node (node (lf 1679517) (lf 62129856716849) (lf 1679517) (lf 1679517)) (node (lf 8486322024707362447494) (lf 15302008932) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 1144019320927797406) (lf 6241869901)) (node (node (lf 117108525703317) (lf 141304291885296) (lf 117108525703317) (lf 117108525703317)) (node (lf 15906349229) (lf 128657088397396) (lf 15906349229) (lf 15906349229)) (lf 13893181639) (lf 6913024035)) (node (node (lf 1946378261) (lf 3350935) (lf 1946378261) (lf 1946378261)) (lf 252230719546621972) (lf 7315529805) (lf 132506789404901)) (node (node (lf 6644129827) (lf 12214902838) (lf 6644129827) (lf 6644129827)) (lf 101717040857240) (lf 51132995510293) (lf 139104127639781))))) (node (node (node (node (node (lf 286725) (lf 139104396091621) (lf 286725) (lf 286725)) (node (lf 15235063971) (lf 14630469637) (lf 15235063971) (lf 15235063971)) (lf 4094058539) (lf 414379549934518292)) (node (node (lf 647185) (lf 62129789599792) (lf 647185) (lf 647185)) (node (lf 26940786663433) (lf 16107044881) (lf 26940786663433) (lf 26940786663433)) (lf 4094107681) (lf 51133398294557)) (node (node (lf 7822230220957683957892) (lf 3187075) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4228259887) (lf 126458467762266) (lf 4228259887) (lf 4228259887)) (lf 15503777987) (lf 15772459235)) (node (node (lf 6241394717) (lf 3342661) (lf 6241394717) (lf 6241394717)) (lf 101716973740181) (lf 14027432139) (lf 128108608430249))) (node (node (node (lf 873787397950718084) (lf 62129856929871) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88253503491431971867082756) (lf 1105937) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 499741) (lf 14899937430)) (node (node (lf 270353) (lf 8892402629997261095088) (lf 270353) (lf 270353)) (node (lf 128104447385737) (lf 138548666662936) (lf 128104447385737) (lf 128104447385737)) (lf 13356277955) (lf 139103053717709)) (node (node (lf 12282159251) (lf 3244301) (lf 12282159251) (lf 12282159251)) (node (lf 12819226791) (lf 139653681234026) (lf 12819226791) (lf 12819226791)) (lf 110514274869385) (lf 55531914428452)) (node (node (lf 1302559) (lf 3227987) (lf 1302559) (lf 1302559)) (lf 34638307581975) (lf 5302214727) (lf 61030076801099))) (node (node (node (lf 1237127) (lf 110621361578709332299202606) (lf 1237127) (lf 1237127)) (node (lf 1368103) (lf 15301640199) (lf 1368103) (lf 1368103)) (lf 103915929829532) (lf 14564270233)) (node (node (lf 3025491222364862709779) (lf 68726725247036) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 129204361732267) (lf 119858847760436) (lf 129204361732267) (lf 129204361732267)) (lf 55531042054213) (lf 14967070927)) (node (node (lf 119307280507017) (lf 3211543) (lf 119307280507017) (lf 119307280507017)) (lf 132503030833321) (lf 8560262138234951729288) (lf 1062975421309026468)) (node (node (lf 10671579287) (lf 3244397) (lf 10671579287) (lf 10671579287)) (lf 855785096552530070) (lf 8781650092566125297862) (lf 1071986469458493610))) (node (node (node (lf 368669) (lf 140203773452495) (lf 368669) (lf 368669)) (node (lf 127004935774371) (lf 12080021521) (lf 127004935774371) (lf 127004935774371)) (lf 8523341879) (lf 122610379350219)) (node (node (lf 46732801187861) (lf 69826371108926) (lf 46732801187861) (lf 46732801187861)) (node (lf 7315365933) (lf 116561655005256) (lf 7315365933) (lf 7315365933)) (lf 8412670170696942895236) (lf 51683221241888)) (node (node (lf 10404368998033204142098) (lf 3326247) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12148170899) (lf 129207314768067) (lf 131407277777063)) (node (node (lf 88521290514576) (lf 139269) (lf 88521290514576) (lf 88521290514576)) (lf 3825639465) (lf 1080978823360118928) (lf 68727060930637)))) (node (node (node (node (lf 548883) (lf 139104396091565) (lf 548883) (lf 548883)) (node (lf 12013887651) (lf 15435874309) (lf 12013887651) (lf 12013887651)) (lf 4228276251) (lf 121510330671253)) (node (node (lf 1302673) (lf 141303419363561) (lf 1302673) (lf 1302673)) (node (lf 252227970163589128) (lf 17046683665) (lf 252227970163589128) (lf 252227970163589128)) (lf 34088887386144) (lf 8389369941)) (node (node (lf 30238650327059) (lf 3252619) (lf 30238650327059) (lf 30238650327059)) (node (lf 7449468971) (lf 139652607492186) (lf 7449468971) (lf 7449468971)) (lf 44535120453701) (lf 15504007363)) (node (node (lf 3394471143134332141588) (lf 3260743) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 103916265447589) (lf 14027432133) (lf 132506789159081))) (node (node (node (lf 303109) (lf 62129856897071) (lf 303109) (lf 303109)) (node (lf 125905424130211) (lf 11274616839) (lf 125905424130211) (lf 125905424130211)) (lf 8389107765) (lf 5973385289)) (node (node (lf 1319057) (lf 811091) (lf 1319057) (lf 1319057)) (node (lf 6789194545579406164104) (lf 109962437656616) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 15235342531) (lf 1135028616763703452)) (node (node (lf 18143619768341) (lf 3162383) (lf 18143619768341) (lf 18143619768341)) (lf 1450033) (lf 119310502125705) (lf 128108474425541)) (node (node (lf 6375612447) (lf 3195229) (lf 6375612447) (lf 6375612447)) (lf 279253966913847318) (lf 7449731143) (lf 495455339820105770))) (node (node (node (lf 40134926082057) (lf 132507192090831) (lf 40134926082057) (lf 40134926082057)) (node (lf 56628003282983) (lf 15704342535) (lf 56628003282983) (lf 56628003282983)) (lf 1564735) (lf 52233044189267)) (node (node (lf 10403111059) (lf 139104127525053) (lf 10403111059) (lf 10403111059)) (node (lf 128654404575394) (lf 131953475846196) (lf 128654404575394) (lf 128654404575394)) (lf 97926681115943859833552900) (lf 140202699612319)) (node (node (lf 6789122479188201341064) (lf 3195163) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1466419) (lf 58829979623499) (lf 56631493189671)) (node (node (lf 14966579351) (lf 3211631) (lf 14966579351) (lf 14966579351)) (lf 1515577) (lf 5436465225) (lf 62129722712165))) (node (node (node (lf 1286289) (lf 8855513644349823500462) (lf 1286289) (lf 1286289)) (node (lf 100617059360931) (lf 13422362641) (lf 100617059360931) (lf 100617059360931)) (lf 69823216672799) (lf 999920078253801626)) (node (node (lf 86321931657363) (lf 140203773386943) (lf 86321931657363) (lf 86321931657363)) (node (lf 12684992683) (lf 128656283091016) (lf 12684992683) (lf 12684992683)) (lf 56629748359235) (lf 1859683)) (node (node (lf 120407194820755) (lf 3260715) (lf 120407194820755) (lf 120407194820755)) (lf 1482805) (lf 1679437) (lf 127008828350631)) (node (node (lf 2617548835) (lf 10200743941) (lf 2617548835) (lf 2617548835)) (lf 466969) (lf 6107586627) (lf 110016382146554406048989228)))) (node (node (node (node (lf 1335429) (lf 9298240007368016167084) (lf 1335429) (lf 1335429)) (node (lf 29139809902627) (lf 16107044869) (lf 29139809902627) (lf 29139809902627)) (lf 34088887402538) (lf 118761551593620)) (node (node (lf 1433735) (lf 141303419347177) (lf 1433735) (lf 1433735)) (node (lf 92919941079177) (lf 100065759117336) (lf 92919941079177) (lf 92919941079177)) (lf 4765294659) (lf 68725718556749)) (node (node (lf 10256632915856606773254) (lf 3326211) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 4058562945784431853606) (lf 138553766936676) (lf 4058562945784431853606) (lf 4058562945784431853606)) (lf 396360752573235268) (lf 8634112179769926238370)) (node (node (lf 14832345243) (lf 3195211) (lf 14832345243) (lf 14832345243)) (lf 846777897163571364) (lf 15906480325) (lf 1080992019110232232))) (node (node (node (lf 1351813) (lf 61030076833871) (lf 1351813) (lf 1351813)) (node (lf 99517413531813) (lf 12214255623) (lf 99517413531813) (lf 99517413531813)) (lf 4094074909) (lf 48933972287513)) (node (node (lf 1543675923) (lf 1859763) (lf 1543675923) (lf 1543675923)) (node (lf 8560118009301034123400) (lf 126455112319016) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 42336097181763) (lf 6376087631)) (node (node (lf 2066179465188917542920) (lf 3293455) (lf 2066179465188917542920) (lf 2066179465188917542920)) (lf 3288703017) (lf 114912455598217) (lf 125909316706469)) (node (node (lf 4228112407) (lf 3211615) (lf 4228112407) (lf 4228112407)) (lf 101717107957911) (lf 14966989007) (lf 131407546245323))) (node (node (node (lf 110512261243017) (lf 132507192058031) (lf 110512261243017) (lf 110512261243017)) (node (lf 56628540137507) (lf 16912449543) (lf 56628540137507) (lf 56628540137507)) (lf 1040447) (lf 51133398278171)) (node (node (lf 1220629) (lf 1153060608667254972) (lf 1220629) (lf 1220629)) (node (lf 3020251173) (lf 116560447045686) (lf 3020251173) (lf 3020251173)) (lf 125907840311491) (lf 6376104025)) (node (node (lf 7969822190145161576584) (lf 3195173) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 3557187603) (lf 12175328513094859710530) (lf 495452590436827174)) (node (node (lf 2214846493) (lf 3342703) (lf 2214846493) (lf 2214846493)) (lf 3825655833) (lf 62127843418185) (lf 68726792478821))) (node (node (node (lf 1417349) (lf 1974385) (lf 1417349) (lf 1417349)) (node (lf 6715398561535624495238) (lf 14630469649) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 139650796011694) (lf 122060489179290)) (node (node (lf 117108525670547) (lf 1153061708313116862) (lf 117108525670547) (lf 117108525670547)) (node (lf 15906250925) (lf 119860995244116) (lf 15906250925) (lf 15906250925)) (lf 12027736546106338197510) (lf 6778806307)) (node (node (lf 119857371898002) (lf 3244337) (lf 119857371898002) (lf 119857371898002)) (lf 33538661720085) (lf 7315497035) (lf 1044962122311188646)) (node (node (lf 2886000675) (lf 12080021509) (lf 2886000675) (lf 2886000675)) (lf 101717107875993) (lf 51132995625029) (lf 139104396091627)))) (node (node (node (node (lf 1597575) (lf 9298240007367613317292) (lf 1597575) (lf 1597575)) (node (lf 29140078370853) (lf 17046683653) (lf 29140078370853) (lf 29140078370853)) (lf 34088216248346) (lf 14564253847)) (node (node (lf 1695919) (lf 141303419314353) (lf 1695919) (lf 1695919)) (node (lf 101716705222821) (lf 125354526933016) (lf 101716705222821) (lf 101716705222821)) (lf 5033746499) (lf 139103053766869)) (node (node (lf 10671562903) (lf 3227913) (lf 10671562903) (lf 10671562903)) (node (lf 16040468655) (lf 138553901154406) (lf 16040468655) (lf 16040468655)) (lf 396360752573218824) (lf 55531981545509)) (node (node (lf 12684861589) (lf 3211601) (lf 12684861589) (lf 12684861589)) (lf 846777897163456660) (lf 5436465227) (lf 61030211084363))) (node (node (node (lf 188423) (lf 69826438291535) (lf 188423) (lf 188423)) (node (lf 6641602578041397330052) (lf 14227767303) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 68723570810925) (lf 729113)) (node (node (lf 1812127763) (lf 8389492828) (lf 1812127763) (lf 1812127763)) (node (lf 7181033515) (lf 139649252048936) (lf 7181033515) (lf 7181033515)) (lf 55530505150531) (lf 8523603999)) (node (node (lf 3246879176145877778440) (lf 3227925) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 91882494582086001678942224) (lf 128107668971721) (lf 130307497435301)) (node (node (lf 10805829787) (lf 3342687) (lf 10805829787) (lf 10805829787)) (lf 105015642841239) (lf 16040714443) (lf 131407411765419))) (node (node (node (lf 237585) (lf 131407411994831) (lf 237585) (lf 237585)) (node (lf 88859811120685952419553286) (lf 10200743953) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 8523341871) (lf 423388948615282714)) (node (node (lf 46732801122323) (lf 69826438225983) (lf 46732801122323) (lf 46732801122323)) (node (lf 4094042157) (lf 128655075131446) (lf 4094042157) (lf 4094042157)) (lf 125908377215173) (lf 6376005665)) (node (node (lf 1946378259) (lf 3162407) (lf 1946378259) (lf 1946378259)) (lf 417827) (lf 129207314784459) (lf 131407277777123)) (node (node (lf 2214830105) (lf 57349) (lf 2214830105) (lf 2214830105)) (lf 3825639465) (lf 114912858317001) (lf 68726792478765))) (node (node (node (lf 1679533) (lf 62129722499121) (lf 1679533) (lf 1679533)) (node (lf 8486322024707295297670) (lf 15435874321) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 4228358193) (lf 8389369947)) (node (node (lf 117110136316053) (lf 17249059068) (lf 117110136316053) (lf 117110136316053)) (node (lf 8707709976289488486564) (lf 131955623329876) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 127007486189767) (lf 7181459523)) (node (node (lf 4093878299) (lf 3178821) (lf 4093878299) (lf 4093878299)) (lf 270245118056103956) (lf 6241755205) (lf 128108608659657)) (node (node (lf 3615787041520735256611) (lf 13422362629) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 101717040758936) (lf 414379549934633028) (lf 130307900350669))))) (node (node (node (node (node (lf 155655) (lf 132507057823949) (lf 155655) (lf 155655)) (node (lf 11476983971) (lf 14630821978) (lf 11476983971) (lf 11476983971)) (lf 4094058523) (lf 121510599237829)) (node (node (lf 385031) (lf 62129655382064) (lf 385031) (lf 385031)) (node (lf 26940786647049) (lf 16107315312) (lf 26940786647049) (lf 26940786647049)) (lf 4094042145) (lf 68725718605901)) (node (node (lf 1237015) (lf 3195139) (lf 1237015) (lf 1237015)) (node (lf 7449485359) (lf 128657491050586) (lf 7449485359) (lf 7449485359)) (lf 15503843527) (lf 15369789635)) (node (node (lf 4093878293) (lf 3162439) (lf 4093878293) (lf 4093878293)) (lf 103915996995749) (lf 13758980293) (lf 132506789388489))) (node (node (node (lf 1089541) (lf 62129856929839) (lf 1089541) (lf 1089541)) (node (lf 88255274378863047984037892) (lf 1187975) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1024061) (lf 14497136790)) (node (node (lf 401425) (lf 9445818464107209818288) (lf 401425) (lf 401425)) (node (lf 128105521225897) (lf 139648178307096) (lf 128105521225897) (lf 128105521225897)) (lf 13624713411) (lf 139103053717661)) (node (node (lf 12282224791) (lf 3260685) (lf 12282224791) (lf 12282224791)) (node (lf 16040452263) (lf 138554572243056) (lf 16040452263) (lf 16040452263)) (lf 119311039013063) (lf 486444291670442020)) (node (node (lf 2214846491) (lf 3277139) (lf 2214846491) (lf 2214846491)) (lf 279253966913945638) (lf 6375989323) (lf 61030076801067))) (node (node (node (lf 1368199) (lf 110621361574202983892762670) (lf 1368199) (lf 1368199)) (node (lf 30239321546787) (lf 15301927012) (lf 30239321546787) (lf 30239321546787)) (lf 138551150149804) (lf 119311307448473)) (node (node (lf 10134659219) (lf 141304224653533) (lf 10134659219) (lf 10134659219)) (node (lf 129204227498147) (lf 125356405981236) (lf 129204227498147) (lf 129204227498147)) (lf 55531042086981) (lf 17114587355)) (node (node (lf 119309428007063) (lf 3227927) (lf 119309428007063) (lf 119309428007063)) (lf 797232803100295312) (lf 8560262142083443769480) (lf 1062977070777794724)) (node (node (lf 12819095707) (lf 3309933) (lf 12819095707) (lf 12819095707)) (lf 828762948696850582) (lf 1712209) (lf 1062978719843958954))) (node (node (node (lf 630813) (lf 140203773452463) (lf 630813) (lf 630813)) (node (lf 100617059377319) (lf 12080783412) (lf 100617059377319) (lf 100617059377319)) (lf 8523341871) (lf 121510733373595)) (node (node (lf 83417800140907063963435012) (lf 141304358887647) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3984766962290204688420) (lf 119860189937736) (lf 3984766962290204688420) (lf 3984766962290204688420)) (lf 8412670172895966150788) (lf 51683221176352)) (node (node (lf 87421711769747) (lf 3162411) (lf 87421711769747) (lf 87421711769747)) (lf 12282388643) (lf 981897982156300482) (lf 128108608413863)) (node (node (lf 88521290481808) (lf 1187845) (lf 88521290481808) (lf 88521290481808)) (lf 3825639449) (lf 6107603027) (lf 68727060930605)))) (node (node (node (node (lf 548899) (lf 139104127590605) (lf 548899) (lf 548899)) (node (lf 15235113123) (lf 15436128358) (lf 15235113123) (lf 15235113123)) (lf 4228210715) (lf 120960776315076)) (node (node (lf 1433745) (lf 132507192074417) (lf 1433745) (lf 1433745)) (node (lf 252227970163572744) (lf 17046839422) (lf 252227970163572744) (lf 252227970163572744)) (lf 34088618950688) (lf 6241820701)) (node (node (lf 84022336846697872777953286) (lf 3260675) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4228243495) (lf 126459138850916) (lf 4228243495) (lf 4228243495)) (lf 40136939708425) (lf 15504007331)) (node (node (lf 10805813403) (lf 3293511) (lf 10805813403) (lf 10805813403)) (lf 103916265447573) (lf 14832771277) (lf 1080992019110461640))) (node (node (node (lf 565253) (lf 69826572574799) (lf 565253) (lf 565253)) (node (lf 99517413499043) (lf 11275395112) (lf 99517413499043) (lf 99517413499043)) (lf 8389107757) (lf 729173)) (node (node (lf 1450129) (lf 811059) (lf 1450129) (lf 1450129)) (node (lf 8560118009301034123428) (lf 116559507521576) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 15235375299) (lf 1135028616763637916)) (node (node (lf 18143619768329) (lf 3211535) (lf 18143619768329) (lf 18143619768329)) (lf 3288719401) (lf 128106595147913) (lf 128108474425509)) (node (node (lf 2080595991) (lf 3277149) (lf 2080595991) (lf 2080595991)) (lf 279253416822489110) (lf 7449862223) (lf 495455339819909162))) (node (node (node (lf 79790579942186610048679940) (lf 132507192090799) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 56628540153895) (lf 15704580202) (lf 56628540153895) (lf 56628540153895)) (lf 516151) (lf 52233044189259)) (node (node (lf 12013723795) (lf 140754468831452) (lf 12013723795) (lf 12013723795)) (node (lf 128654538793122) (lf 138550545711156) (lf 128654538793122) (lf 128654538793122)) (lf 117111478853827) (lf 17114587343)) (node (node (lf 7969714099905612644488) (lf 3244315) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3691421747) (lf 58829979639883) (lf 61029808136231)) (node (node (lf 14966841503) (lf 3244399) (lf 14966841503) (lf 14966841503)) (lf 3825655861) (lf 62127843434569) (lf 68727060930667))) (node (node (node (lf 1417361) (lf 9372026984762365821102) (lf 1417361) (lf 1417361)) (node (lf 127005338427555) (lf 13422960712) (lf 127005338427555) (lf 127005338427555)) (lf 140200551833775) (lf 122060556427418)) (node (node (lf 99516071190675) (lf 140754603065566) (lf 99516071190675) (lf 99516071190675)) (node (lf 15906218155) (lf 131954818023496) (lf 15906218155) (lf 15906218155)) (lf 56630151028807) (lf 6913040483)) (node (node (lf 86871888846994) (lf 3309867) (lf 86871888846994) (lf 86871888846994)) (lf 33538661834789) (lf 5436448843) (lf 131407143297191)) (node (node (lf 2885984291) (lf 10201636888) (lf 2885984291) (lf 2885984291)) (lf 3825541145) (lf 6107586579) (lf 110016824881924623630434348)))) (node (node (node (node (lf 1597573) (lf 8855504637150434525356) (lf 1597573) (lf 1597573)) (node (lf 55528088969251) (lf 16107217008) (lf 55528088969251) (lf 55528088969251)) (lf 34088887402522) (lf 120960574849172)) (node (node (lf 1695879) (lf 141303419347153) (lf 1695879) (lf 1695879)) (node (lf 128104447402149) (lf 109961363914776) (lf 128104447402149) (lf 128104447402149)) (lf 5033730115) (lf 68725718556701)) (node (node (lf 100615582834835) (lf 3350935) (lf 100615582834835) (lf 100615582834835)) (node (lf 11879702699) (lf 139653278580836) (lf 11879702699) (lf 11879702699)) (lf 3246987285079943315464) (lf 1876069)) (node (node (lf 10805813397) (lf 3244363) (lf 10805813397) (lf 10805813397)) (lf 846777897163571348) (lf 15906611405) (lf 1080992018976014504))) (node (node (node (lf 1613957) (lf 61030076833839) (lf 1613957) (lf 1613957)) (node (lf 125905692598437) (lf 12214919222) (lf 125905692598437) (lf 125905692598437)) (lf 8389107765) (lf 5973385241)) (node (node (lf 1812111379) (lf 1851570) (lf 1812111379) (lf 1812111379)) (node (lf 8560118009301034107016) (lf 128654135607336) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 46734143692867) (lf 8523604059)) (node (node (lf 3246771085906328846344) (lf 3326223) (lf 3246771085906328846344) (lf 3246771085906328846344)) (lf 62125695672361) (lf 128107668906181) (lf 130307766132933)) (node (node (lf 6375596055) (lf 3244383) (lf 6375596055) (lf 6375596055)) (lf 105015777091751) (lf 16040730831) (lf 130307900334283))) (node (node (node (lf 6198790635083801870468) (lf 140203907735759) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 56628540203047) (lf 16912539772) (lf 56628540203047) (lf 56628540203047)) (lf 4228309039) (lf 52232909905995)) (node (node (lf 29138736029715) (lf 139104060407996) (lf 29138736029715) (lf 29138736029715)) (node (lf 4094009387) (lf 119858981978166) (lf 4094009387) (lf 4094009387)) (lf 125908377182403) (lf 6376104017)) (node (node (lf 7969822190145161560200) (lf 3227941) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 450611) (lf 120410416455883) (lf 56631426072614)) (node (node (lf 2214846489) (lf 3252619) (lf 2214846489) (lf 2214846489)) (lf 466999) (lf 7583965261) (lf 59930565189709))) (node (node (node (lf 1679493) (lf 62129856946257) (lf 1679493) (lf 1679493)) (node (lf 8486285992611741450374) (lf 14630920282) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 139650796011678) (lf 1810525)) (node (node (lf 117110136283283) (lf 140203706269886) (lf 117110136283283) (lf 117110136283283)) (node (lf 12684992677) (lf 125358553464916) (lf 12684992677) (lf 12684992677)) (lf 13490512067) (lf 7181492323)) (node (node (lf 1286173) (lf 3260721) (lf 1286173) (lf 1286173)) (lf 270246767524986916) (lf 5436448837) (lf 1071984270166769830)) (node (node (lf 3422871587) (lf 12080685108) (lf 3422871587) (lf 3422871587)) (lf 101716973658265) (lf 51132995624981) (lf 132507057873101)))) (node (node (node (node (lf 1335443) (lf 1957999) (lf 1335443) (lf 1335443)) (node (lf 55528357437477) (lf 17046741118) (lf 55528357437477) (lf 55528357437477)) (lf 1548349) (lf 14966907031)) (node (node (lf 927837191354318982) (lf 141303419117745) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 97318121808009) (lf 126454038577176) (lf 97318121808009) (lf 97318121808009)) (lf 5570617411) (lf 121510733455517)) (node (node (lf 12282175639) (lf 3326217) (lf 12282175639) (lf 12282175639)) (node (lf 11745452199) (lf 139653412798566) (lf 11745452199) (lf 11745452199)) (lf 114912455614661) (lf 59930162274341)) (node (node (lf 14832345237) (lf 3244369) (lf 14832345237) (lf 14832345237)) (lf 1499191) (lf 5436465223) (lf 61030211084331))) (node (node (node (lf 319495) (lf 69826438291503) (lf 319495) (lf 319495)) (node (lf 8412490009117514285188) (lf 14228185172) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 68723570810909) (lf 5973286937)) (node (node (lf 3422740499) (lf 8389492796) (lf 3422740499) (lf 3422740499)) (node (lf 7181000739) (lf 100067638165556) (lf 7181000739) (lf 7181000739)) (lf 55531042021443) (lf 69825364451407)) (node (node (lf 3246879176145877762056) (lf 3277077) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 97318524526761) (lf 8560262142083443769540) (lf 1062977070778040516)) (node (node (lf 10805829783) (lf 3309923) (lf 10805829783) (lf 10805829783)) (lf 100617327796375) (lf 14966972615) (lf 129207851638955))) (node (node (node (lf 368657) (lf 131407411994799) (lf 368657) (lf 368657)) (node (lf 88859811120685952352403462) (lf 10201735192) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 8523341855) (lf 423388948615217178)) (node (node (lf 29139004497941) (lf 8523726942) (lf 29139004497941) (lf 29139004497941)) (node (lf 7315267629) (lf 131953610063926) (lf 7315267629) (lf 7315267629)) (lf 125908377247941) (lf 6241853473)) (node (node (lf 6107144219) (lf 3211559) (lf 6107144219) (lf 6107144219)) (lf 417811) (lf 120410416439491) (lf 128108608643271)) (node (node (lf 2214830105) (lf 1105925) (lf 2214830105) (lf 2214830105)) (lf 3825639449) (lf 132505178595529) (lf 68727060930661))) (node (node (node (lf 918828892453732484) (lf 62129789829200) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1384489) (lf 15436226662) (lf 1384489) (lf 1384489)) (lf 4228358177) (lf 6241869853)) (node (node (lf 117110136348821) (lf 17249059056) (lf 117110136348821) (lf 117110136348821)) (node (lf 1433647) (lf 138552693194836) (lf 1433647) (lf 1433647)) (lf 15503794375) (lf 7181459491)) (node (node (lf 6241361947) (lf 3195205) (lf 6241361947) (lf 6241361947)) (lf 270246767524872212) (lf 7315497029) (lf 128108608659625)) (node (node (lf 11208532131) (lf 13422862408) (lf 11208532131) (lf 11208532131)) (lf 101716906541208) (lf 414379549934632980) (lf 130307900350637))))) (node (node (node (node (node (lf 286727) (lf 132507057823917) (lf 286727) (lf 286727)) (node (lf 12013854883) (lf 15301640197) (lf 12013854883) (lf 12013854883)) (lf 4093992987) (lf 121510599237781)) (node (node (lf 385055) (lf 132507192107241) (lf 385055) (lf 385055)) (node (lf 252227970163589156) (lf 16912449553) (lf 252227970163589156) (lf 252227970163589156)) (lf 34088887451696) (lf 68725718605853)) (node (node (lf 30238247673875) (lf 3219847) (lf 30238247673875) (lf 30238247673875)) (node (lf 3154468903) (lf 131956025983066) (lf 3154468903) (lf 3154468903)) (lf 8486430125394151096454) (lf 15369789603)) (node (node (lf 6241361941) (lf 3211591) (lf 6241361941) (lf 6241361941)) (lf 103915996995733) (lf 14832738507) (lf 132506789388457))) (node (node (node (lf 73733) (lf 69826572574823) (lf 73733) (lf 73733)) (node (lf 95119098552483) (lf 10200743943) (lf 95119098552483) (lf 95119098552483)) (lf 4094074925) (lf 14899789974)) (node (node (lf 663569) (lf 9445818464106941382832) (lf 663569) (lf 663569)) (node (lf 128104984289417) (lf 98967321215016) (lf 128104984289417) (lf 128104984289417)) (lf 15235326147) (lf 1135028616763703500)) (node (node (lf 6715326495144419672198) (lf 3293453) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 16040583343) (lf 139654083887216) (lf 16040583343) (lf 16040583343)) (lf 114912455614601) (lf 59380406452260)) (node (node (lf 2214846487) (lf 3342675) (lf 2214846487) (lf 2214846487)) (lf 279253966913945622) (lf 7449731147) (lf 58830516477995))) (node (node (node (lf 1630343) (lf 132507192090855) (lf 1630343) (lf 1630343)) (node (lf 56627600613411) (lf 15435874311) (lf 56627600613411) (lf 56627600613411)) (lf 138551150149788) (lf 119311240331416)) (node (node (lf 10403094675) (lf 141304224653501) (lf 10403094675) (lf 10403094675)) (node (lf 129204361715875) (lf 126455917625396) (lf 129204361715875) (lf 129204361715875)) (lf 97926090784102505085681668) (lf 14967070879)) (node (node (lf 119307280490633) (lf 3277079) (lf 119307280490633) (lf 119307280490633)) (lf 1080961229026328720) (lf 8560262142083443753096) (lf 1892455)) (node (node (lf 14966579355) (lf 3342701) (lf 14966579355) (lf 14966579355)) (lf 855785096552431766) (lf 5436465229) (lf 1071985919098699946))) (node (node (node (lf 630829) (lf 9372026984762366017742) (lf 630829) (lf 630829)) (node (lf 127005338443943) (lf 12214255633) (lf 127005338443943) (lf 127005338443943)) (lf 8523341855) (lf 122610245001371)) (node (node (lf 83418980732527781374738436) (lf 141304358887615) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11879686315) (lf 125357748158536) (lf 11879686315) (lf 11879686315)) (lf 8412670172896167501956) (lf 51682952740896)) (node (node (lf 120407194837147) (lf 3195179) (lf 120407194837147) (lf 120407194837147)) (lf 12282388627) (lf 1053955576194228418) (lf 131407143526599)) (node (node (lf 88521156264080) (lf 1089553) (lf 88521156264080) (lf 88521156264080)) (lf 3825541145) (lf 5704933443) (lf 68726792429645)))) (node (node (node (node (lf 9518817198302440767492) (lf 139104127590573) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8338730055520019054755) (lf 15704342533) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 3422904347) (lf 990910679573102740)) (node (node (lf 1695889) (lf 141303419363537) (lf 1695889) (lf 1695889)) (node (lf 97318121824421) (lf 92369177608216) (lf 97318121824421) (lf 97318121824421)) (lf 32989107322912) (lf 8389369933)) (node (node (lf 10256524826167014998022) (lf 3293443) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 7449468967) (lf 128658162139236) (lf 7449468967) (lf 7449468967)) (lf 44535120453641) (lf 15772442819)) (node (node (lf 10537361557) (lf 3342663) (lf 10537361557) (lf 10537361557)) (lf 101716973625493) (lf 15906513101) (lf 1080992019110461608))) (node (node (node (lf 1122437) (lf 69826572574767) (lf 1122437) (lf 1122437)) (node (lf 125905692565667) (lf 12080021511) (lf 125905692565667) (lf 125905692565667)) (lf 8389107741) (lf 5973385241)) (node (node (lf 1712273) (lf 679987) (lf 1712273) (lf 1712273)) (node (lf 8560081976655523119240) (lf 119858042454056) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1017924579749298371) (lf 1135028616360984732)) (node (node (lf 48930482233367) (lf 3244303) (lf 48930482233367) (lf 48930482233367)) (lf 62125695688745) (lf 119311039013061) (lf 130307497681093)) (node (node (lf 4228112411) (lf 3342685) (lf 4228112411) (lf 4228112411)) (lf 105015777091763) (lf 14027448523) (lf 486447590205374506))) (node (node (node (lf 79791760533807327459983364) (lf 140203907735783) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 30239724199971) (lf 16107044871) (lf 30239724199971) (lf 30239724199971)) (lf 516143) (lf 52233044189211)) (node (node (lf 12013756563) (lf 140754468831420) (lf 12013756563) (lf 12013756563)) (node (lf 1417261) (lf 139650057355316) (lf 1417261) (lf 1417261)) (lf 125907571876035) (lf 17114587295)) (node (node (lf 7969822190145161576596) (lf 3277083) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 434227) (lf 58829979607107) (lf 60480052543558)) (node (node (lf 8191210140627843104918) (lf 3285391) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 3825655861) (lf 7583965263) (lf 62129722712141))) (node (node (node (lf 1679505) (lf 9372026984762097385646) (lf 1679505) (lf 1679505)) (node (lf 127005875298467) (lf 14227767313) (lf 127005875298467) (lf 127005875298467)) (lf 140200551833759) (lf 999920078253801626)) (node (node (lf 117108257235091) (lf 140754603065534) (lf 117108257235091) (lf 117108257235091)) (node (lf 11879686309) (lf 138551887888456) (lf 11879686309) (lf 11879686309)) (lf 56630151012419) (lf 7181475939)) (node (node (lf 119857371906203) (lf 3178801) (lf 119857371906203) (lf 119857371906203)) (lf 33538661834773) (lf 5167996997) (lf 1071984270166999238)) (node (node (lf 3422855203) (lf 11274616837) (lf 3422855203) (lf 3422855203)) (lf 101717107974313) (lf 12470404363979179180050) (lf 110016824868412175078228012)))) (node (node (node (node (lf 1204359) (lf 9298240007368015970476) (lf 1204359) (lf 1204359)) (node (lf 29140078338083) (lf 16912449541) (lf 29140078338083) (lf 29140078338083)) (lf 34088887336986) (lf 14967054535)) (node (node (lf 1433759) (lf 141303419347121) (lf 1433759) (lf 1433759)) (node (lf 128104984289447) (lf 116558433779736) (lf 128104984289447) (lf 128104984289447)) (lf 5570601027) (lf 105181121517887267174711324)) (node (node (lf 10268893331) (lf 3178761) (lf 10268893331) (lf 10268893331)) (node (lf 11879702695) (lf 128658296356966) (lf 11879702695) (lf 11879702695)) (lf 396356904081195016) (lf 59930162520133)) (node (node (lf 12684894365) (lf 3342667) (lf 12684894365) (lf 12684894365)) (lf 828761849185206420) (lf 8707854109071898132676) (lf 1925227))) (node (node (node (lf 1105927) (lf 69826438324303) (lf 1105927) (lf 1105927)) (node (lf 125906229469349) (lf 13422362631) (lf 125906229469349) (lf 125906229469349)) (lf 8389107757) (lf 729161)) (node (node (lf 3422724115) (lf 2072701) (lf 3422724115) (lf 3422724115)) (node (lf 1400875) (lf 131952670539816) (lf 1400875) (lf 1400875)) (lf 55530236715075) (lf 6376087583)) (node (node (lf 3246879176145877778452) (lf 3178773) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 7583703085) (lf 119310502109321) (lf 130307766132901)) (node (node (lf 6375858207) (lf 3277151) (lf 6375858207) (lf 6375858207)) (lf 105015777091735) (lf 13893198023) (lf 130307900334251))) (node (node (node (lf 7379382255801213173892) (lf 140203907735727) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 88858040197222780681601030) (lf 17046683655) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 4228309023) (lf 52232909905947)) (node (node (lf 46730922074131) (lf 1153060608667254972) (lf 46730922074131) (lf 46730922074131)) (node (lf 7315234859) (lf 125356540198966) (lf 7315234859) (lf 7315234859)) (lf 117111747322053) (lf 6376103969)) (node (node (lf 1269787) (lf 3309861) (lf 1269787) (lf 1269787)) (lf 3691405347) (lf 120410282221763) (lf 60480052314150)) (node (node (lf 2214846489) (lf 3187075) (lf 2214846489) (lf 2214846489)) (lf 3825655849) (lf 7583965257) (lf 59930565189677))) (node (node (node (lf 1417373) (lf 62129856946225) (lf 1417373) (lf 1417373)) (node (lf 8486322021408760414342) (lf 15301640209) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 139650795946142) (lf 6241869909)) (node (node (lf 99516339658901) (lf 141304359002353) (lf 99516339658901) (lf 99516339658901)) (node (lf 15906218149) (lf 126458065109076) (lf 15906218149) (lf 15906218149)) (lf 127007083520195) (lf 6913024067)) (node (node (lf 2214830107) (lf 3309873) (lf 2214830107) (lf 2214830107)) (lf 270246767524986900) (lf 6241787981) (lf 1071983720075411622)) (node (node (lf 6644097059) (lf 12214255621) (lf 6644097059) (lf 6644097059)) (lf 101717040857256) (lf 46734814781461) (lf 132507057873069)))) (node (node (node (node (lf 1597587) (lf 62129856929895) (lf 1597587) (lf 1597587)) (node (lf 55528894308389) (lf 139271) (lf 55528894308389) (lf 55528894308389)) (lf 499765) (lf 14899937478)) (node (node (lf 1187857) (lf 9445818464107210014928) (lf 1187857) (lf 1187857)) (node (lf 128104984289445) (lf 128653061865496) (lf 128104984289445) (lf 128104984289445)) (lf 6644359235) (lf 139103053766861)) (node (node (lf 100615985488019) (lf 3178765) (lf 100615985488019) (lf 100615985488019)) (node (lf 12819226795) (lf 131957099724906) (lf 12819226795) (lf 12819226795)) (lf 119310502125765) (lf 59380406698052)) (node (node (lf 14832607389) (lf 3342673) (lf 14832607389) (lf 14832607389)) (lf 34638307680295) (lf 6376005711) (lf 59930565173323))) (node (node (node (lf 581639) (lf 110620845065368920025317422) (lf 581639) (lf 581639)) (node (lf 8412526037914533249156) (lf 14630469639) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 139100905971885) (lf 14564368585)) (node (node (lf 5570224147) (lf 8389361724) (lf 5570224147) (lf 5570224147)) (node (lf 10994736874783114616866) (lf 109963242962996) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 46734412161093) (lf 69825364451359)) (node (node (lf 84122774184073) (lf 3326229) (lf 84122774184073) (lf 84122774184073)) (lf 132503030849709) (lf 7969930299079227113608) (lf 1062977070778040484)) (node (node (lf 12819112095) (lf 3178861) (lf 12819112095) (lf 12819112095)) (lf 105015642742935) (lf 16040714439) (lf 1071986469458690250))) (node (node (node (lf 630801) (lf 140203773485263) (lf 630801) (lf 630801)) (node (lf 96218610196643) (lf 11274616849) (lf 96218610196643) (lf 96218610196643)) (lf 4228309039) (lf 414381199000682522)) (node (node (lf 46731190542357) (lf 8523726910) (lf 46731190542357) (lf 46731190542357)) (node (lf 4094009381) (lf 138550679928886) (lf 4094009381) (lf 4094009381)) (lf 7822338331541218279556) (lf 6241787937)) (node (node (lf 6107160603) (lf 3227943) (lf 6107160603) (lf 6107160603)) (lf 12282405043) (lf 129206509461699) (lf 128108608643239)) (node (node (lf 270365) (lf 1089543) (lf 270365) (lf 270365)) (lf 466997) (lf 132505178579145) (lf 62129722662989))) (node (node (node (lf 253969) (lf 62129789829168) (lf 253969) (lf 253969)) (node (lf 26940786663461) (lf 15704342545) (lf 26940786663461) (lf 26940786663461)) (lf 4228259873) (lf 51133398294605)) (node (node (lf 6641530511650192507012) (lf 17249042672) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3288719403) (lf 139652204838996) (lf 3288719403) (lf 3288719403)) (lf 13893165251) (lf 106993846205060452603936802)) (node (node (lf 2214830101) (lf 3227973) (lf 2214830101) (lf 2214830101)) (lf 103916265447603) (lf 7315628109) (lf 132506789404873)) (node (node (lf 11476967587) (lf 14227767301) (lf 11476967587) (lf 11476967587)) (lf 4228358195) (lf 396363501956268052) (lf 139104127639757))))))
set_option maxRecDepth 524288 in
private def p2388665 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x41463f8c858c4a31f64fd84e918f931fe00083cb18ba27ac082805302a203b43128001020a277401284f5004631fc1ea89f698ff09845f64c7d805a009c28b4c01903a237a28ac51518fd2fde1f489ee8a2b18a400083cb0a2a27bc1f18c8713e5145608286290c4600041e5851497c321443b74bbf8f921cf24edc81d11b900060008bf113e5145662e89eb13ca18dc4fd805302a605440ca8c7885270fcc60089f68223090c3bb4001822218a462e89eb0c8619044fd89ff0a2a27dc1f88000822304444ed89ff0c5a2efc1498c8d13ed276e4ed8110977f31744f5802d004e0fc41fa89f713de31f46308bf71426282c121888b0ef21dfc50389fb17c2145c37584e90eed276e62e89eb01f604144f289dd004a189431186130c2214842de84a30b22141c270877d00b205340cc8c78822332145df80018c5231744f581050002276c321864113f627fc28a89f702220d7c1e189450896242c4978c928ed7189c3b588b49927278c016802913b6180c6288be3142e284c47b8a1b11be23842d681b50dae0224647c30509191456082802d0052009c3018c5117c6285c50988f7143631dc35886d50a2a189a642cbbf191e27dc6428293820a0d7c1e283c306460a4c4ff8c9193ca27745e18a030c4a188c36385bd01390a4e62e89eb020a03ec643815105260e5a647cbbf190a32360828c8d13fe2f0c50186230d8a1ac463b8a1a991b31744f5810501f6053c308862303a219d4645c6b10dc5322617a807c990b2efc6428c7f190f31744f5810513ca277401280fb02a2184c312852300b1321663f8c5d13d6041407d815100a6308631b89fa977f31744f583f107ea27dc4f78c2118c2282c3148bbe984331744f583f513de0fc44fb8c2118c22efc5054c838dd632061218770977f04145fb8243177d31fe31689fe98fb00ac0138c74984331744f583f113ee0fd44f781050056009c312863713f630841444c7b8e121dba5f5c41d17d531e60e081e298af00b4015802918ad31de22c88e098eb0ce41464c5f98be282a639c2370f0e1cfa638c45311c131be20e837c98db279401288d1119a318e220843f18c531ae3ce841698d31c0c45a4c6791be2f944138831140e284c5078c65846e1e1c38187f10e7d1456274851498bb0fac31d8c5c985f167c6174c63901201f24d8c9d713612f8e016802717c53146016802918a131861268bf698bf2f945034c5d8052009c49ac1e10279245604489151269316e215841498b3175c3734c5786f2315645785fe98a7128c2834c518d16180a627c5d7189b1ac43734c4b900a01f2624c83b11b9311e26d873c985b20246164c45904e310e376874e98831bb43aa4c3f84d21dc261ec6cd10c623b261dc4fd0edd30e641e88de986f0c8c04e4c3589d21d3a619c63b027930c635c86e7185f168446e4c2d901601f2615c8310eb130a61aa83a4984f25bc612c9d71291308e35888e0984313f41268a0a983f00a4013813c983b23842d688de98371b143364c198112058c496894b93b2252a60bc3910e85305637a87509827137403e4c11884a22fa607c6c30ac219ca606c4d10c19302e407807c98131ac446e4c07909e23ba602c5030c4d2f0e01680291785300e015802918030d341bc4bff86be22d25fec6b511c12fee358862297f32fbc4f94bf78056009c1444bf58d8e189a5f9c6c511e12fc61a78bef805600a41bc4bed86be0fbc1e24beb9006233a5f4c4e90c4d2f9e41388de97cb1bb45f04bbf805a009c5df89fb0a2e13a43b986eb0e022f845034be38bae146a5f0c02d00561c8a5efc6c50c4d2f7633d88be97b713b43a74bd986ce0d94011425d93c6000c4ed808904ba24bc5ebc9d512bd2f5627e8bc097a7136c2a34bd18ff2233a5dfc02d005600a427e8bc113fe17fc4558723177d2f3e27e8772979b00ac013828c979727544c44bc98dea22c25e3c83111bd2f1633a8658978717942ff4bc18c7e18925dfca070e021dec3b94bbd909e229a5ddc02d004e2eda5dcc5e513fd2ede28b859d0a352ed64a7896b939e25aa5d9c34f176310ac1ba4baf8b2201f25d6c4c30e452eae3768720975317944584b958b0e2e525d3c7410e7e164c403807c974b1d0439f859309bd2e662df8b98974721942df809c97431bbc3e587aa973f211c3e34b9d84220e625cdc6ef0fa61ea25ccc32701392e5e386802297271c145c94b958b1223325c9c70700452e4638388b4971f215447b88ec971b1f2c38f4b8b903e21f25c4c0d30bf92e1e1088374970b0dd45c1c2110e852e06069837896ff09341d24b7d81b60dda5bdc70911692de6482800e96ef036c2fe4b5b801e08845ad4b758d3e01f25b9c7c10f8e0be42c4807c96e3190c3124b6f925a2db6034890712412dae133832896d3207c3a84b679206036c5b2c901001d2d8e38785630f892d86387871100452d7e0718b5d801e2d6e034890116b3275c48f4b579256275c4cc4b5590021ffc03e4b538ac22d463648668969f22cc59c4b4d88c6237a5a5c7dd169310d445e4b4789fa187a5a2c25304aa2d0e0078089120a27644964b41925a022259fc4a7094a1efa59ec4e90ea92cee08e8624967309a43b94b3784620d8c1c4802309aa184a59ac0fb0c252cce07d839696630fa45544b2f87960e4c596c3d507be2af2595c031018e063c0b6808b00f9) (ReplayFast.packedGroup 6 0x29b435884c10bae1b9c370888510fa069c0c182d9060a208c5b74ced8e3a29f410886ef015a02a46768cf3056a1e0c5368c9b14e2190452e83d919e133ce1e58cf186aa0ea2677c1e1091d33b638e8a7d04fa08443148a2113ca02b4054809f048607ac15782ab0f060f2c5368c9b0982175c538888510fa190416c830514ba09644ad8903123e2544034822319d703740ee813696f3241c25e8b78989b207443c8c4d11e9336e0ef8b6f96de02225acc06916b2256a599c2110ea629f405680a90f020abc15a8269079629a438a895f151a090c22c8c77074a0eac358834b020a1daa4afc0af015a01bc036884f177a2064451491185be0b64247475395021bbc3a98a850f96207c13e82110c5228844f280ad0152027c38f87510e9e21f443f824303d6124c2ba850b0b3a0b64155895f0796299411183f507de25444a9895714ba29a448189071222334c48089191302003c02884c701ae04e24afca2113ca02b4054809f0ea21d3c43e8243092615d4285859d05560f2c4af8907120a24844be800f00d2131c1a980d90bd20ddc0c485fc92bf28844c384f08ea7084454086ef16661d4c532821919b62a34418827d144202b4054809f0ea21d3c12182af0f1629b427688dd11be0c340db8089125e242c4af846304ad33963d887ab0ae6154266dc8f715121f4c5a44753950233943778715015e02b4054806f00da0fbc5348ce9151a23dc54488190fa6336c38f8a6d09621e2c2a082af0ea6228a674c8311699336e1f78a69079621cc13e86ef1442279404f87d3117622f438f8c9b0af610e421b8a7100d2336c48f8921106a20cc4818907125625c4044833b19cf076422b848c99cb1bbc05680a90556090c3a88831151a23dc5448ccd8fa6330621288bc96671d1c1088a810dde02bc05680a9011e023459987c90fa61f5c3ea88a511522a2440e88710f16233c4668cc1199a0aaa660c41d14da09f437783cb0ea21d3c0f584eb19821a6c3208a7514ba3394458834f14ca0fbc1aa8a6899cb28844f2809f115e17b400789011206247c4a880690446334606e8376998329b4274862914e233043138cc7828a191a599c21115021bbc05680a90e3e12c46688a6d098629c466383cb0556090c3a88a81103a20c45468b3307aa29a2599c3cb11de0ee41ef83eb14ca2ccc52e4cc795021bbc10884b119a229b42618a710c5202b40548cc70556090c3a88755103a20c42858a8d0c822974671c8ed0d6207843734cc795021bbc10884b119a229b42618a71096e1c5405780ad00de01b466d881d106220d441988a5151a2064663864114ba23bc2258cdd14d20fbc53281e119c3107c2444cdd9442279404f83a5075607bc1ac81091685331e4188a8d106a20740f58cdd19be20c46638a8c99bf0234045847099bb09f451089e5073a0fbc12b88ef14ca25742258907120a0d3c20f8415001e02d41bb4cdb8c521d3c274850b0a1a190452e81e10dce04ec66cc6b119af04143134cd583c204ea669ca2113ca027c08381091689334605780ad01521e2c45382af0a821d4e40e824309d21d4a667c2af103a3336121875099970f7c664c34f083e0dd265cc41f1971331e40e881f11de23dc5424bbd815e02b447b8bbc998b1f2c64d4cc389fa1502660c4c30d8a29d465fc5e5197b19dc2fd4cbb8f061dba65cc6ef11620ddc1ba85e90bce17dc07182190442003c38f89010faa240c65bc91f00d132d63a78a7c995b1ac435a8cac99670abc5304cb1883a22fa657c68b117532b63348a74995712c42a04b6592062d92654ca79194f1f4c45d4ca581c217f2651c8a91509328621a88be993f03841bb4c9d8f9a22ea64dc4c30e3d3266044883f126626e44e84c97882a22c406081629323275c4c84447894a16142724445888e01dc2224c9591a2233c3528c2c992703340934c9184d20aca646c58f0b161cf2643c85304da1dc2642cb950ac92f862828be098ff164426f4c7d8042140c3b7877310a609ca63cc59109c931b6380874098af012c09e4c218ce619a431380cb0d4205b25f1c6230a4a189a5bac6a116e92eee27f84ae84bb13ec3b74001984200044f78be313f60fa462e89eb020a00b4015802705120a345dd8517060213a462889ff1786280c31386b10d8a286c47088dd18ee06cc3a6825c98a319043124c2198422f8e5f189f3000227bc1f48bf097c7315c00089ef07d231744f581050c862f8c6284c618efe1dc25f1c00113de0414015802717c627dc1af83c504860a2262bcc5d13d6190c1f889f7000227bc1f4810517c631465058bf789fa18925f1c00118c227ba149c44d09110006149800118f90a4e5fb862918ba27ac32089ff0002315c4f9400198ba27ac5fb864113fe18a414989fb000200b40148c510c062f8c50b867518da284a601c6b118ed2fde14989fb0c6e04146424515879e300a149c9e5020a31744f5864300a60a4c0a98151032a31e4311429398ba27ac28a89f3005600a41e582928a2b31744f581050c86189462e89eb020a014c1fa864302a203ec4ff862d01da13f45058c9117ca025c503878913ca277401284f909ea0274011822904be0ac2000c00117ee000428a8c7d87be27ca633c2610789145628a8001079631744f5810518fe190c63e83d513ee0d7c5f683c304d2112c505862711d2319c50d4c7f8a2a)) (q (ReplayFast.packedGroup 6 0x1bc03589db0d8a1aa24edcd6b14e21ac4037806b151a1aa43318d8b150a363c3f980af015a36444ed88a49b2336443f9808d00da222c6c9c7c30f7e08341644d9193b636326c7ca81151a19d451089e5013e2374470881d062220dc4188a7d0c5a1b8c0d480891256240c48f8d8d0ef21dfc53c8a6d0dde34042618bad1936180c170817f00d1363605780ad114e23144514d8b951a01bc03586a90cc6360453486b11a962a0454686b1011a01b46c58709116a0d9416489db0f8d362e54686b11b1335f453e4d87811a01b4010870f1b0b0b243e34d83811a01b43fc87030f8a22d41b282c89b03300c5464d7f8f921c7a6bec82711b935ee3178d5a9af303841bc4d77849a1d426bac62b0bae1b826b9c21f06e9329631a8ca49ae31c243df4d6f823a054a6b6c06b13d2047409181009ad701bc03586ae9ad3107c20a4d6780da27a4100823a9acb007400f87129ac709345304d618956129c2a04d5f8fae01a25cbca2513d21c2c5cb4d5d815602a41e583eb02a629726adc1e10dc5356619c828a9aaf29b46aac6ef1989354e05780ad10921fcc4524d51867221fa6a7c4c30bf5353640e874e9a97208446e4d498dde1f2c3904d3195020a4c6988a5d0c8229c437786431a8f2eb45364d45883a23526a1c1d70dcd350613787769a7f09bc3b94d3d8bca34ee33b85fc9a7319d42fe4d3783c23162698cd271a6204a43148a81011e01bc03589e90f921f4c54481e111aa19d430386a90dc60404358801f018e34d62b386729a6723dc4674d318252034c54086ef0c5202bc056806b13d2107469387c90fa61f2c5448a851a5e2a3447b8d29114a19d4303881d109e29c40808a7d0bfa03143a785e509d22f7c53a4d2f87d634b62298d2b83c21222694c8f71199349e1498a811a4b1bbc3904d238e2622d2690c8310e9d347e20e80d307960e341be8a649a3b0d541d34d1b8bae21f2683c5d7110933fe05680a904d20aaa67cc8310ea1325e33a8614991711341d2894984fe121a485c7d5120f130438f49058d6219a23a9c35d11610a4e3a98a61043e299410a821d15021bbc31489e5013e0a4c1e5890b0c8619041f88d0714da29c453487c90fa61f543e5871d15122a1448286750cee1a34034891f11aa2334481841d11ee25245468355089a31dc35d8c96920b28844f2809f0c0617ec05c85e70bca003c48089051206241c48f89b300d2077c0c286e90dc612242e5845908ae1b02485c2930ea6298410f82111502242c5388c8b15121f4c6574c8b84221d4c530821f043a0854149890b14e229745328a810c52023c037806b13d233fc069838d0202007c05880c70ace340451089e5013e33e425e800f1202240c48f80690d1a07742fe85e514ea322c3394cf98dde1c7c67c8d198f9219d446a4cff95021d4c5308211043e0874149890b14e2340452e83cb14ca18a451089e5013e346420e8cff07f6035c06f81e1073a01a4244848f123e11441428903027625040894d1987320d7c1fd490b94ba298431485f10c7e29b448583fa9a2f19d468ac4b10c29344e3e488d49a231f4c45e490b80960f2c5328a2113ca027c1ce835f03c204f409d80d301660e6420e8489091e06cc196811312822514481890b126e24bc0748089030e172c3744c4d849a1d52149c75314c2087c5328215043a084454086ef0c5228844f2809f05262a243e9871f0962341c52e83ed1a2218fc536804b098212dc62688bb117a01a433a841d123e18541c9890301a60d7c480813914d2041c0074d119a0e29c467d841d1a1f1a2c4604d078c8619045368c9b14e10a4e3a98a61043e299410a821d042218a45408a2113ca027c1498a5d0c8619045368a710986340468380d30c0634362ff8d0b8d1a34262f385e916b9341e05580a902960e5c082811d069629a41eb8d05889a0e9a149c75314c2087c53282110e2a18a454083ed1a0a341c20e8cff01a607841cb835f052629a2683ca81011a2894037806d07260e6c459836106be181c4688a6904e6235440a8889112623dc3b88a8d19d229f267fc41d19fd3416094821f14ca085410e82110c5229c467d841d1a0233fc51289e901a633dc1cb84911a070d841b180229a031bbc3ea84c50e3d33fe1f681e1091e33f6142813c99f701ac4f4839307360d8c0804cf98dde1c7c30185fb0faa179c67b4ca3815e02b43e487cb194533de51089e5013e035c06f8b5c989b1a4445d4b33883a0e4a3a9c75314fa084454080ad01522ccc62682af048609a415a8a810e2a31346618a8512be2a341e58a6919e711646144cc38dde2e32626c6ef0f021c7c3e58a8496671d4c53e821115021bbc05680a909621c745998a85189a29a413482af05561e0c1e583ef07e629b45328c9b096e08646618a7099db112c1e44cc394ba18a451089e5013e01ac4f485d703c2221443e86e90dce0cc441186750c2a034c07f8137016206d45a14c4d8e3a12c453e827d0dde18a451089e519da33cc1e58cc314da326c25b85d714e2221443e8641189a209452e81eb04b2041c67ac00f12ba33764ec8904998702bc05487831985313616c86290e3a1bbc51089e5013e326c26084b70bae29c443e8641104620844128a5d151a3374084844b011224ac481891f00d207746264cf3820a1c741088a2113ca02b4054809f05560ad43b287830c4e) (ReplayFast.packedGroup 6 0x207441888a50fe62a0270bc6b518ed385653e88311501384e05780ad0f921f4c45188471501384613187709c1f209c3a74e0d80d601bc3564b3780d601bc59b86ac9c17012c1444ca38962145a59bca7519462cdc5428e0991ee2a346ecc6b518e12cde59b8a6d194623143ad847d015e02a403589e9144a01bc35484db0a7e136c27a86230c2603140118707172208043a14b379946232459b875b08fa01ac03786751c121aa431b88f50c46376452e811d1b9d382643988fd19472cdc3ad8a7508fa01ac03786750d52328c5428e091c162f4e05780a917a5328e05780ad194538267048a7d0ef6382e53688ed151a1ad46d04e0991da2a344138dfc9bf7175c2894b379bf63814542881d0eb602bc054808d00d6023c0378b370f921fe443586a91c12346c536877b0a8d382626d8d1b14d9381e1e5815514b93816046808f0e061c044354dff8c6217ea59bc75b08fa2cdc53e8dff0e7a1d8430f4dff8eb601bc035847d0d522cdc53e89e9144a135445a861f0c461d84066873f0402008a59bc06b00de1aa40478dfb011a1d1c435875b08fa289459b8dff18a6187a6ffc73d0e861e4c108823714ca221c45a861306962e0259bc06d13d2289426d873d0e861e246ff823b166e22d2701c363116937fe047806f004207fc2b287c49bf7207453a8dfb109237fa700c785188d37ee40e8a751bf6213c6ffca8d1bfb1ad446e4dfb950220743ad847d14fa37e637a8df78e9e37d6274861e9be71c0411b877d0e8137c625885fa9a5f200c467841d1a5d37be22988de9bdb18a46a74deb869e0dda6f4ca810f960a4c6924de78efa1cf26f2c92f0111378e3bc873c9bc3034c082814a9bbf0ce45304cb58dfa22c23adca7500d601bc35486ad0c821d6c65a4dd7900634ca65aca5d0cea32d454286290c7e375c5364cb59bbe2a3423e88f70c4e23b4274881d109e360465a4ddf94ba18a435a8ddd8cea356a3adc6410eb62a3435a8a5d1bb719d459e4dd390622372651c80311491d6e314847d0cea18fc3208a6d14ba221c6ec88f111da376c45a86eb1ba629f43ad88590e022a0453c8ca305261c826edc08b144a0eec6494dd991ee2a146ebc5d71bab07843744dd394ba0414476881d03c21d3c374850f027537462eb86e89b9f29a41ea844b08fa188c08283a7069622b41a688b514ca373c309839909620844399872314f1373e0458a2501f603d40934b93972629e26e6c84911e9372e3e48dc98cea22ea6e3c395073208dc1fd4dc5820a0e9a6e1c7dd0e3d370610f8a609b7f08443904dbd820a03426ddc78b14c136e6540884911493606427884914fa1bd454049db8efe1e1453e86ed14f111f64ed8a6908fa36026dbc08b144a050406281269b6b02ac05483cb079e0f645328a5d1b53190407d815493b736a4542847d13b62a2454686b10cea02bc05688dd117620743e48db391f622926d8c7dd117536a623e89db15122a3435886751b520d7c6d6cca114c936a66d488dc9b570d7c5324da99a96209c6c1ca8116f629f24edc9db011e022c34d86d088fb11f454286b10cea36845368d831b52276c31f80af015602a40a981550c3a182c29f4da586ca22d26c1c9db0cea1ac423e8a8500d601bc36286ad1b4229b431f80af015236ac6d28dad1b062f0429f81230766136c45a8b970f1d360e542808f00de13a427a84fd0aca29f43c78d83150236be40f86f50e9d36b61f98da89b5711f4542867513b61ac405780ab015218fc2a385450962136c30584e90c3a13f453c814d14fa1bb452e863b0e9e1c7c43a86e09b4b11f4542867513b61ac46d08a6d0c7e19d43588da51b532cf452e4da58cea1ac423e8a8513b60f2c6d08a6d14d202bc0548a2513d236945e0853f020a045c25884db099a008c53c8cc315021c4445a8da7869634126d2c3cb14d202ac054861d029a034c07d8a65069a368e20f83769b43175c31b86e09b3f0d341ba4d99883a1f244674d4d89d235326c8c0d31b31357e225887f103a23ba48fc0f50731221e05580a907960f541f58a6914ba0474320815288fb01ac03786c50d5a276c3588675015e02b447b8d5308fa22a4452881d109e221c53e4903823a3142443ca810dea2cf452e8641110e18dc536878b14c21d443a7824d09d22cec5344887967a297437a8a2113ca027c3a8874f0dc21b8c274859d03be0764312811d14d2093412a8a6101121e2c3c3892b14da29e4481850b0ba2247c6af871e88fb276c035806f0d8a1ab447b8d530f92200c53c8d270d6219d405780ab0152221c59e8a5d02a60554082861d023a034c30580fb0a7e29a45328a6d07aa0d3431b83a706ee11f43714b3d8c76356a443c3cb00d601bc36286ad100629e447b8d5315021bbc3e48a7513b61ac433a80af0152221c6c68bbd103a29f43a7871f09d212c42a286250c2629b4082814101a618dc286813914b9221e3e48a2113ca027c44388ef0e421c7c25886131b2229a46ce878b14da18dc25b8d5b0dc21b8c52e85cb03b203ec0a08a650c4a367c3c08b3d168a29f26cfc3530bda22c26cec3f701f60fea6c8c44b07960edc1d78625116a13a43ae8a7d1b221d543c58a61043e09fc532848d07e2366e0f08a5c9b3312c43094d979aca22d26cac21f17552cf659e8a7c9b23023c51283b7075e189445a84ab0a0d362e258853e93b7))) (q (q (ReplayFast.packedGroup 6 0x1bc2818989116a38cc33985670fe6211c4edc7c1125f082c16443bd8ed62a1423e83bd0c4e188c497850317b222d44c4c75d0ece3632497c75b08fa2894047892f0c86141c2558e28925f1dac5428a7d09d21d6c34d864709ea14a45ec8d8d116a2074375874e877b1d6c34d8a710c5a37b43b58a8513d2289408281231ada047452e83bd09d2388c49788c907d6078409b80e114ca0d7c6e0492f94fa2a3470c874f0dda34bc53c43bd823a048c3ad869b0ed62a1423e861f0c8e24bc5cb877f0ee60ef445a492f824629f44ed811d0eb61a6c23e861f0c8e29c4316876b150a19d44c4892e93b71d6c6f68a8d08fa022c4f48a2510622d845404989815e02a445589db195617ea497c75b1bda2a3434d8a71023a29f423e861f0c8e14243b58a851442027c046808f0e9e1d447158d8f10e21aec35c8d8d11be1e141868a7901120a4c497872313aa124c4c484f09c571d6c23e8123011627a45128b6196c238aa6f6c76b150a1d6c23e808b011e01bc33a8e390d3623dc6a98e1b14e223c44768a7d089620746c0874f0ea213a430f86271c7637b41dd8c21116a12b42b34ded820a090c05680a901162894534812707aa09341d38643028a29844578a6d056637b43c38a789c77007c0658d349c732a246c1c675182135ae52e811d14d11dae3b58d830c7e29b42eb864114ba18a466fc6751ba92e4e11b87428ed72e4c3b58cde9727360c3ad8d6b0ed629a45c9844d0dd621cc23e808b1c722a3447a881d1c0a29e46f487090f7229f461a8c209c73237c71bc827104229f43848a8097272e4c45a847d0eb61dac6b58d8314d2189c08280cd144a022c64981451c6e00841a580ad015230841b485631bd229e422683a7075a0f5c1218a61046e0aaa71bc34b13d22894011836114ca38d61e78d0497271d6c6b58a711b0618a423e89e9011e01bc2748b930a0613f426f8a6d0bae22d428984c314f236ac71986730ace1fe439e87430efa359a719c08b00d638c6067816c97271dac3ad8a711b0611f4045806b0cea22d45c9801f0952383e0b68672972729f42748a25011e141c321852914ba2e4c4558ca51c1d2e4e53480ad01521d54121824d14c20acc157838107f11dae3ad8d8308fa19d43b58b931c6232e4714c4a90ce638a445a4e318cea11f43ad8d8314e235ac3b58a7d172621cc046808b011e189c08e8a5d1c622a0443586f5103e22d41a583bb06be308447a8a650a922a341f280e10f622f9c20083769c63022c4f48a251c5532e65ec88b4972727a45128cb90c4e048c5b08de9172532e645986eb14fa18a4512808f09d2186c25587550e9e141c1218643078a0f2452e83cb08960784374887909191dae3ad847d011e01bc65c811d0c4e140c5ec876b116a19cc38485669c5f130c2894bd993d228945ec476b823a38a445a876b0e020f1453c8e2d87960fc41f98a6514c20d3c20f8d729c53022c035836702d932e63ad8d6b14e2360c23e8a21013e022c4f48a2513ca297432384fd0c4e048c5cb88b506960ef41af8e290ee62994540877b07ca32e453c4e2b916a38a6313812306ca30842b180229c4f1c045ff4e09803e140c09386269b1321644764d8388fa27a451286751b062a246c486230246389c532835f193a38245404e2799422a22712c81d0f81388e4f48a250a062e5c6d280229b5b207443e4d899b062a2423e86751b1229f430f85031b59383e6d58a649b6b130c3014dad993a2a043848dad1b5727a45128d03116936265348d89020a360c544847d0cea187c6d58a8d1b6a383c40e88f5089634726dac06b00de36d43574e0f89d229a40458a250e9e1d5c37586ed0486093453c8a611c1e324c45a4e0f815a02a408b8e0f07ea36b2707c2ab046e08ac70f4dab9c4629a26c4c47d0c45360e23e86231b122a3433a847d0eb61a6c538862d13d228946c1811d0246187c52e84e91c1e36ac53e84fd0a0629b401185d706ca144c5c884c314f136ae413874f115617f445a80e11b55383e3758b971c1e29f2711c8271699388622588de9b0729a46c48a8d07aa29a40828e0d074e0d2c46f8be71042360a706c45914d1362633a847d0eb61a6c538861f0c4604146c48ddd823a29a41ea8dcf86aa34126e0c8b5073212ac10180229b1318b40458a25011e01bc52e8d8914d2049c64983d9003e032c339856709d2078437485d714da13f453e88b50dd61ee43a788f510f236de225848c9b130414274862d13d2289409181e107d61ba409b85d701c229b453284fd06be29f445a86eb16c21d3c59bc81f15011d6e035806f0d5211f43ad8b3714f202b405489e9144a01bc443861f0c46362453e8b470a06138430980d3018a2e5c01188b50696081c1b28361040236dc53282ab1b820de26c4c47d0eb619d453a8b3714f238346ee8a851b122a3430f84e90c4627a451286ed0e9e207440f88f511da2a044648dcf0776048c704cb611169362635a8d890d6a36845a38a6c9bbb2cdc53c8e0d0eb629d423e89e900de382470d8a8d0d6a187c311850309fa138453686130c6e034c46e881d1b1a1e046ee8a6114ba047407d8a6914ca36d41a68e1d843e0de270dc8f7109e23b2704ce1b1c1a382453a4e1b94fa383453a847d1c362a34476881d1c39387e1b488b49c3b2cdc53c86ed0eb611f46fb4e1b8d6a237470cc0af015a) (ReplayFast.packedGroup 6 0x28744ee49d9942227624ebc9fd13ad27564fa89d4939f27b44e749c1941a27024deca09137926e64f889b8935728144d5409d93d202724d3c9e9134d26964f389a4808300bc020403793be00da4bcc02512f10166017805880ab00bc02a4057805e015a027c0a1009d0136050804c80a30284028404f8072013a026c0390099014601c8050813b278404e401b8036027200cc0190139005e00b809c804729440114a29947a008a512ca350045288e52a802293bb296401149d9949a008a4ebca39004527565188022939f28a401149c19492008a4deca45004526e651680229357290401149a7944a008a4d2ca230045024e0498022812302440114047808e008a022c045004501060208022806f00dc011497993ba008a04ac0950045010e021802280d325e4034400f92f2003a4acc97912b1258e4bc8962923b25e448e493f92f224fa044c9b90111243e4dc890e931b26e44c64925939e2492489c9cf122524364e7890c9317273c4c54975939e25d2494c9d5125124264ea890892ab27544aa494593aa251249dc9d51275246e4ea891a934727644e049a193b226aa4c9c9d91325259e4ec896692a727644a9493993b224e2499c9d7126525964eb896492b7275c4ad494193ae250237fc9bd0dfd17be4d285ee926726842f74931934e17ba494c9a30bdd02264998088924b24c40444069925201a2491c92300d1244e4928068801f244c007490f921e003a486c90d001d2426484800e9dd71bbc5d44c7d803631f25a2c03d1689365e0678d969c13006c7044ee980563ba2763c7031d8d318e4018c6299d70f746754c2b8dea30aa731c3651cc5321e3868c869747011c5d1410f8076043a5cfc709173d0cee052833a81cf00a407340e9805203a2111c02b044508960158224822700ec0894259807a096212bc03d04ad096e01e825a89e300fc27844f3807e13ca264c02d0991131e01684c6899700b4265404f804e013a026c0270099176605385d880a3009c02840e580520392726c0af1c99314e0238c529aa723dc6a94c7f806a31fa63cc03518f1324e0218c928a0f011c28344e3806a138a02cc04100b1178605785e08bc702bc2f140ff806203fa080c0310201040e0188102868b02b41a24349815a0d220f2c0ab03c90156020805483cf02ac0f340578082015a5ccc0471731049e021812684f3011413c4273808a09ca26fc03509bd0d1e056834683c702ac0f14277808a09da13dc04504f509d6022827489cb00d427244e1806a1382273c03509cd09060198240847b00cc11e423f806608fa11dc03304753a460188e909bdb16146f64447806a111a774c6ed0dee1be4480c00f044a24044eb89509dcf22b41ab82230e413b960f083dd09113b8e41088de9dc315843344edf8ac21f1276ec6c30cd13b6e28287769db31fcc4674ed78ac21efa76ac8a10b6a22a2769c5610e12216c3df4ed18ac2170a767c4fd0c4d3b360e186269d97014c0aa4eb7848624b6274877292433aec41b8089125a27644908eb70fb61f640344ec989b21d12763c7fb0f7e161439e4ec58fea1fdc03e4ec38f9221fa760cb55119d3afe0c388be925724ac0444ebd8a32146c24984ca9d771a4475cc43d117d3ade45e88bb087a10ec34780689d6b0c4418783a49d6711ac758c6bb11c13abe06e843d06ed249e03489b9124d3ab6455871e9d571f243a14ea98f9a22f2753c6470c453a9633d8af299af335c1d44ea38dda2bd2750c91919bb337400749819372260274fc49d11613a7635886269d3719ec64e497f93aa25fa74cc30306020e9274bc81d10fd3a5620e80d306ed25f64ec897c9d271f2c57c4e91818e063c0814e8f80a6052a746c7dd1ce93a2e274876e9d13216447a4e87903a23d2742c2530df21d42741c6b51ba53a062ec8b5796ae022273fc211055939f6358861e9cf713d430f4e798d8a23d273bc67b1b6139d620e88bc9ce731a457c4e718cf622ea737c55f095d39b626c873c98971f244424813900e312a408c81100f6204a4c2c9d7130939ae39087270de2131a734c6ed104e1d42733c269078139961aa84630829398e13783c89cc301e403b88149cbf1a6c46884758cda19a417c8191172a01f2239c475012e11ca72ec691117e06043714d3f8e1a34fa72dc1e1026d396635286a300f9395e33b86b51679395603c807b0885394e0e684769ca3175c40f87cd10f9393e1cb8393033604025d2cba5006a1d02726c58f0bc1392e3768c9a9c930d54723c44d074939161a588b49c8708ac39f4c37808a30da720c031006a184a71fc62b1c7b17946a74e39919a22a40cf8e2b85e2110a714c46f0d9e23c2711c8f11c3307243134e0d8dda1bbc58b492b93ae24aa6f6c4a50acd3706018819b1859318e5048c63158936ee01880350c29363e47f88ec9393275c4e4410d8112043449889cf128d36363f08337110935b61a783749a5f090c3aa4d038f9232ae19c888496c327a45128d02877b0ef471c4b478c7e2d1a4edc6eb17fd1dae37a88311aed0ef61de8ded151a29a423e876b0c4e041470683d51a3926261a683cf074d1dae6f6876b150a262454689db103a2d324edca7d09d236344ed88c5100638646218a7893b729f4274808d00da28940478ce91502276c375870f0eaa141c1268dba93b7276c45a49898eb611f4046806d011e)) (q (ReplayFast.packedGroup 6 0x27bc52f8f68865f29d41978fcf9bb22b0a7d9c5ed12110cbe53a832f1f663d8c6ec8b009f9b1c8c5a0857d16d93f266f2894502253efe3f68069138d3ece53a8dd9155d3e8e08e8bd49bf329ec5238b6e94eb0cbc53a4d918096335253aca75159d2fbe3918d9106f129d658a8f631575281632084cb823a188a197cbef0d62132c35a86bb0d7228145578a7515862c247d58b05065e2d1c31f8b03106237e2197ca0514ea3eac58283e314e628fc50187150be22b9431b8fa316061c041978b0710061de47e3432f8c6e175c410832e9f470d3c5398a3f140620c437a8cf90e9e22c4125824709d213ac6f28909017e02e430f83790c820a0409c8a9889972fbc3588a1d1436295c5458a8d15762ca45858acf1f561acc35b8b2309962d1c7d18b1c89970d3c55d8a8b14ae286c7d18b1d1f52132c59387791f91132e55d8af10c6e2a2c52b8a1b0e2a17c42eb832f104a24ac48a897b131e13cc289833909961f3c6834fa98df63e9e2f588b0865f0d3c1f1888310fa0cd419787cf125625ec65b8ebd08520a141ba4fa3869e1bd445885ed0bd63c943a888351bca242415e821303f53c96125824716852fbe6388a1d151a2aec5948b0b159e3eac1f1834f16463c9458e86f5116217b42f58fa317de2bc426d863f1c73184c0698da297df2b3c545863717de2c9c40188cd119e19d47d38e3897df0f8c37a8da10bae207c33c88830ea20cd45f74fa395760f8c1a78a8d143a3e8c26d863f0c263ea40698e5906ee203c20e88ce9f472aec5788637069e0f8c5458a57143617c420f8ccb1f460ddc1098aa516ca190449b8fa901ce19d40ef86e29e4b28745468fab16462aec58587011f663efc55d8b231f661c045458a5714362bc431b8fc9164e36842eb86750cfa19e43738f2509d21dcc3b78325103a21b444185990b820cd4197861f196e190449581d715493c9657885d70a263c942588fcb8c8218327e4c70110063f1e39f8fc58422332a7d9c34f07c62a2c50d87150be21de43bd8b2715e236842eb86370cea19f433c8fa90c822a940258fb3130601a4213821b066a0ae43e882e49f8719e47e0c5d10dc13efe5a38bd5187617040e586d09f7b1d0439e82f704753eee401889e991b32342f04fb98672121a7d4cfa90c213ede08e83c29f6b109c10d83749f671b8433c8ebc9f630ce45204fab8ff23eac72c88cc9f5f17b42f5815f16852fbe01e834f17de091c13f89091ada3eb621489229f57203c38188cf05ea0bac3a187c10f8a13542dd8c849f531834069873506ee235e20e88d69f4f17143704fa58e061fe43df88cd119e2e540cf86a89f47078420f8ee514821b8c373844f08a20ccc33e86790b962dba7d0c46316fd3e7e19c83db090d3e7623183a69f3705747c64f998672341a7cbc5b10bc13e563908b410faa2db27c9c46708ca2dba7c8c8b307853e3e37788b09f1b039c486893c9ef30874210833305723de27c5c16116b93e2649d89229f0f175c28c4f85814e028c3734f8394ea006c00b801913553e065018a3f14e62abc10f83e31ee53dfe264800f13053df637686ef160621645824f7b869e22c27bcc7d705c93dde4a28de49eeb2e5425785930b2223327b9c34f11620de46b686f10de6038c06d842716ca32dc7b8c6891edf13142fd4f6d921226527b5c6ed11613da633b88b10bfa196c32c86f10de61b8405a859b168530c63718c310d122dba7b3c3e907be2a9a7b2cf6507ae0f8c55e4f65954e0f3c5544f63883e29327b0c2c30f853d7e30984a30c493d7636686cf00353d6e2d985bd0a893d662ea85cf16dd3d5e22684148a5f14bc29a88a29eab3d5455483ed15253d561ec83d7151d3d4e56d87d315ad3d461f6804b05193d3e33d8b0a9e9b023c04586d09e97204c03e84dd0e853d261908325041d09b613687769e8f3b143df4f45813616e47a1c7c7148a0b227a0c77f0edd3cfe03a80710d5a36ea79ec0470086189279dcaa119562a3a67cc6f519f13cbe7978f3996461f4c58a4f3798ee2b746a58ada9e6b2c8c5938b1d1e67207c3d44f31838e05b2797cb231e4e2c52796cd3114f13cae70687d30e3d3ca64ec89bd1e4f1bbc38f4f0b9e162c7c3e98b109e4b2a9455d8af10c723c8e2eb804b0a313c8656c835508c6104a626cb1515762c7457086ed18993c7e0198031072d3c763888f1b86c222d278cc88b11261efa78bc70f11693c5631b863b15293c4e266853e9e231c2c3b74f0f86c222d410183929e1b0e541cd83610479016605480589e171f343ee8b0e9e13184430680fd1bda3c1e0b686709e0b004400983689e0718ec54d4f018cf62c0277fcad718fa2af277ec021041615943e34efb94b21ab43064a598c260674306447d88fa1a6452c4ef982460f0a77bc2e70f813bd633d89aa94ab00741b18a549de7328445d87dd15893bc603c816c9ddf00cc018839a9ddb011c02287769dcf22d4308860d0696032406984d506ee27541b28abc9ae71d0c51ec1ff147931f610f8bb294b3198c34e8a4500f9295607a8a51872e0e5417a823c949b0d3c1ed8d72949311341e88486948b1efc17687c6948307841f3848e947b0ba411d4a3986aa113451ac3d116fd28c659f870309ba15943df4a2d843a2eaa514c34d1dcd28963858c7c804728540114a23940228a250cc9f91449278650c8a2293bb) (ReplayFast.packedGroup 6 0x2b2283bcacb104e2b1a83ac0df027941ce46888cf101e2dd2807cacd14c628bc4f98aa70c5a114c80788df11c216b435886bb1ece2de410a821d20da0cb4187848d18521b6c55e906f20e30784548506fa0ce047455f8627098613a4289506d8c5a24ac5a08fe520b617f42fd84c5097a32dc81ec0d919b92de65318a2f13e640cc5a0808913a240f48368a9103c2122421184212052035c7ed8b78a0db419c55f506b8986145a834c4c320b617ea833c6430c46041408e8d1d1579403e53289f5154e2b147b388df11c22074358900f119e233420e8e5516ea121c17582f106722b2c45088a50f0a1de42f08ac70b5e20c43e18ac8a0cb0874831c62d12562d047f2906320b617f2831c0df01ae418665b84b919b9417e3bf8c3aa09f13f43bb4b79a02e22c4391835b16f1405e37986f119b91e8e19787a3202e413c594505d9fca329482dc5e70bd2337282cc6df0a35415e381873ea0ab24ac5a08de5121232dc7f284b8a0a70814164504f95720f8c55c8649209d41460828bfaa09f2a1c5298453209b40b466550178f46405c197502181c6036c65b892316ca246c123804f0511405e80b90211575412e20f8ee4a093113457050219516295c50d834f0c920f8c31690051fc2107c66583770426036c82390212012058c20a5047929a253c48489130d1212e2810c3e30c5a0d3c5458a5714363dcc58a841f06ee038455280db1996084c7f0900508961134227845115c2409408e90211a5e2bc47e885cb1fae32dc37088b116ca17e424f85129a5f04745fb8643163a189427484f5208a22d41e486eb1a5d41161b2836713b940860708aa5042218b45468a8b14ae2874358859f0b52188c23a864316ea2bc4407901d0a26408445850179ece405a821c11d17ed410681f826f0c4e1b0c7ff4bf78c862fda81fc26f0a0a3ffa81ec4c3175a40d439386ef0dda3f943f0883ea077130c2ff503981420294146503782ae19b281ac4c30bf622ac5d65033860a0c3c143503186162dba812c62d204940b631688e10d721aec46f9005042600ac1a7902d0436084c10f802b069e1a247f28fd7124e2d044588839107a0c2c37f849908260dcc2ff502d96ee40b42f385fb205f1264458502d921a24244a78de502c60c2c20d502b883a40aa814c92b168232dc7f284c50c0540964958de5168232dc7f284b916ee24227b9c62d069e087c7ee8f7296ef17a45bb44b98bce12e42fd5017a02e31c43588453083e237c8128fed205140ae0ab8414a053403c808c06b00da0ef48085025883e35b480b8c710d761ae422988df0436233c46686a11c5640927bbc3a71d6a3ddc087502794b6289c20a8c1908254096109821f103a107c229834f0c9240141bb80db082a104c244848702c60c2c0518339129e25ac49282bf1486293c41888a10ef2291a811c5fb20431bac80fc4b10e8540760158fd70bee406e2e88512a03330bc3705017869e192452f8a2b08a6107c80ac8df11c21aec35c900506ee105420980db1831404e2618726a023110c468500fa022403c4078b7508e9403e80884750d4230b48074bb582c62ed415f501194121fe44018a1110422852807cb55201b2c444108b0ea0171c4416287c0a013107c0ec8488a00f17542c05005869e400e214900181c60dda3d1c32f0f46397c5944fff8036005c0224ffd8f5615cc3d84e5f9cbe2ae27f8c7010fe23fc27fdc7030ffa1d0a7fcc5d11fef012c28d4ff58e023fc63bc873e9fd3140c3bb4e5f87c62a1c5298fe88f47397c50e8a8d15762bfc34d83e311a2233423a841d05f23fb458a87f90f46110a72fce5f1fe13fce3ef85d510f93f3610f86ed1b2a20f47e64f958dde20e47ca4ff1955a0f8c51d8a6f1fd331c435d86b914eb0d3c229841f14e9397e7f483e31fd21a6c46888cd05f210746dd8c710d62397c336866900de023c5958fed0c2a29e43fc8dec9fdf352c5424fed843e35b27f5c21f0e4d3fa634d8dbb14c23f7e23a8fa58d6231c27b4cb25104e2c6a4d7c069135e1a5a60cc30b183129d61bb8415090e3b9424480b502ee0cb4073893b1bc911d6468847511991e8e0c8819b0ce21854205c5b91bd90cbe1978a75159e2b044f98a2f14c62b345618f69158a2b0456186770bca1ad432d865911c22374205881d11623e943d18ac89ed318b433b85e50d6a196c470815f08ca102c7b44fd9908e1dba7c0c821169929d61a7832f14ea286c52b8a8b15762ca457f8b0b0bca19dc1f1862d116217f42fd8fe30dd6038c06d84991f021acc35b8fd9162a3f7c6654fe78aea1ba27efc4b11516295c50d821104261d0c5b289090f921fe44018cb71bca2c8c5938575104a21f27ecc21f1ee53e0624c86590dc215bc2cd8cb713222d9437e855294eb0d3c1978a7518e21ad435d86b915e6280c51f8a7316123e043168b011fb22d046f28fdf11623f8c7f285fb0bfa126406d890903e2332a7f2c68d0d122db27f1c3e31fc30d3c7da4fdf95e628fc50185e70bd224241098cca9f030f8c316834f043e3e047eec3791fb722ac2fb87229fb3119446f881d10723e945824fd78426086c6844fd58cee17946524fd38bce17a45b24fd18d123f0253ac34f15722ab455785e50d6a237440e8a7515623e9455a8bc91a962acc55b87010ef230ec5f08c8d1f7529d635a88e108ca119c31685e51456)))) (q (q (q (ReplayFast.packedGroup 6 0x1ac41a789d115322b945028b4715aa3e8458149d18d3636ec30686110cda19a4069818f018e05b4252858506ee0264045841d0ace2d5446a48f98d721aec3588005069e0cbc8138a53150e2ae447c8aa307c621cc5028adf08c62d3475a8f77074e0e9404480bf017609344e888b108361e9441f5027a1761ae435d86b50be240b451f8a73204d40b633a86b1069e19b4334815721a60f8c8168a5b140a1904533860d0c2239942c280d3165610741bc88d5043e203c53b50d38d6219b40ab86691b7629845478a050c822aa430686111cca12942c280f901de10740b688d501322d542b350bb8d721aec35a85f112d642ec51f9027a04e2aba85dc6b1069e434c55c8aa307c6281432090bb15bd434e4b586b10d3619b40ab86b1205a2a3c5028aa9083e3992816c6b1069e0f8c816803b007a289c1d48a05146540b61f186b90d7617c453a4c198ef630ea003c34f06ee105420980db03623062002c00518e21ad451f8a73155e2bcc229902c800b001c0028c70a19b1fe446a40058cea0d3c3588005155a19b40ab8a2b13de297c35c86bb08a6237c042c41b082a0b541858fe51681001635c86bb000a0f8404290d2a09b236c864887d0afe2db2042c3e10da61b5c0708085014204f2042c6490109001635c86bb219a1b5c3248005209a029453383e308c61232826c6b9069e0f8c7f18bf11fca41342318a332191001636986d50d6200140508a5b023a188c313864321b713a486cc51914d50016344868d0d7619241a783e31fc62fc465b8c2508a640b400281631ad1001e0038c71069e1aec35c90d914be27bc5158aad155218b47b28463169a2ddc7bb8c291d6a03846528b4106f207ac82d50d98d721aec86690d9014e028c31686e8a1b319241a78453209b40b401d803d075a28ca816c3e32099001e0038c71069e40b455690d787ca03846d150d58ff21d0a816c6b90d760f8481690d394de28ec53a4cd1869e10a466850d18c46189c27a8646a05b1924317896b010b434c07083e10d721aec1a790d1010a40b41bc50d388ca1ae435d90d181c218bc1f0834f1fc62fc41bc821320c600ec01c8138800f001c5568c710c5a28ac4f78a5f069e1aec35c845311be3d9c20f8b771996401420981ed05a60c2c3d14007800e31c2867c2b70f81001e35d86b9000e43365378a3b204f0f8c53a40078c5a114c46f800712d7029c05186e8800f406435c86bb0c920d3c0038b77083e409a003c6b90d760d3c20f83db090e12242098415065a0ccc36d864916ee058c4a7896b124a00fc0038039007a0afc28c8cf9146e410c523501987c64012197d019159e0cbc7e750cb885a22f416b8412a193119c2328b40a18f1fa451650bf86aa3e72773c453216d0cbe80c832f159e42cc56090bf1dce31c2862c57916dd3b9e553864914c628bc4f986b10d761ae460886750d1e1a4477388df21822d044a58b6d085a22f416b90c38826105c1ae8162a1830fb48604ee787da298c51789f308c611945a08b6d085a22f43f487db05ba0b845628ac91ea21c0c55f863f1dcd4306182883d061e2b1c1458b4700962afa85fca9121662b0463890bd8d6219045028abd1eca0d5485dc463074e041431150b98b06178285bc4251a5542d65328017003600644ea50b38d163042858d03509861f9c10a90ad9a1217ea80cc32f203242b47a78ca0a15b406419790b107c642b2752c68b1d4942b680c832f215a42c68468aaea15f1c0462350ada0320cbc856908d213b280c539909ca15b423449050ab83320552490ca73147e280c49050a995ee209c57d508d8cf6328280cd08d15760f8c80c908d1576192419790a91fc1420e0d680bb02c53f86650842b069e0ddc0698fe115fe3fb458a8ebb1516286c33a868f0c221854491862909b624ec20a8af1210602d40d681a501ce012c09d50a9a032423455d849f065d421e0d981a902753a7e3768722893f10ac6508ebb117a19d4347842b15fe3fb458a834f1516295c50d8d6d1fc20ddc1098923124e034c49d896d0c22185431484b109b62bc485480e7210e012c28b849f1d3d42a605a80b9083222c41849092a147252c0b1508da0320cbc229908d155a428c84d88e0a14f006c00b90a5803226e284dcf6507ca426c54750a391c21ae435d8ebb145627bc52f90318856328445e868f069e35b420988df05c240c2846c3e32119428605a80e6a11b427c60fcc1f0c92328433a908d213a145628a89f6983f19246508675211a238465086b10da61b5c84e8c1f140a27aa7c4cf8901cd427e53789ff0c920f8c84ec34f0856328475d841511c21a3c35d90829f831a3c7e050958c82425284dc6b11409426600480e6a12f172c3735095823a0f0c62883c706ca0d9c30684a30089424e3d082bea123136c3a2508f823a0542846c34f085629bc7f68a77211a18a431b908914d5423605080a706ee034c30a84b109b6422e28d8a6a924332843478ebb08ca119c1a7842b1ada3f84841821316da249c20c8b4112da1ae415f892111b9422626d860ca10f35b47f0821316b9421626a860ca1070d3c7f08377122602d4840c94f02c541fe7f08b6ca0fb309465b507b8f4a0afa830c34f200a0ddc06d8162a0330cbc807c68b19413f7e35c90188f4724ac8308b40865f0cbc3d18acf13ea2994566900f15821a6c7ef50798dde) (ReplayFast.packedGroup 6 0x30663808c18a25f12fc896c67f0bf544ae20f8fb8a2533d8c580512787ce3b9a892d11d224232dc891c68f0fc622ea890c691085e22fa53ac36514e9447e72e8fc1196d447621683358fca22f2197c335116e23ec197511b85c222f2879c42d117941be3848c3aa0cf19d46a24b7987ce0f860f0848c866b0f845668acf14c628bc4f98aa7065e0cd4560862d20ce23f47b3845318e2307446f86b10d6a1aec40e8ac321e62a440428abd023a41bc3138ac709d220c456487f322362b142618c4116f20a0428b511b8e0622d43df836506ce158c4ea40858c5a0212837c81d0d6227d408e862709d2140c88d8ac509862de483785170db60a14246511b8e021de445a877106ca0d9c02250f388a60784696848d084610841968b411fca2db42e886e8810b0d541d38f770bd202cc05d80850bf9419e7b383e1157e2b3c8798a9108a6419a888c6430995419e47086b120cd43ce1f08acd066a2b045678a63145e27cc553832f11fa21cc2298e5703c234b44708c1d11be123421184210d760cb48318b41122a0024006835b1296263c4e9816309e2106c15e81f903e61d5441f50c1842a418a7f0c6f9048e1d427e7c7090ff21dec87987c0866b3d9c1f08aa7066a3f3c2848acf08a631c460e88df0d621ad435d8ac30d3619a47f08a910c8242f630690af894a408e2c284e09fc318dc2f88a63145e012c0f08d2d218204f409d8423168202cc49c80e89f9f0f8455f83e1159e3d9c2298c710d621ad4561869b0cda18fc881906711f10cd67b383e1159e2a9c19783351f9e2afc8118a9111fa2b3c63886b10d6a2b0c502869b0cda2af47f08157083a3992811c637159e04a48118acb0bae36847fb86b10d6a12c4561869b209b19b4823c8f90c29408e6388d2d0d6a1074561869b1fc13f3e87f869b1f9d0cd61f08acf154e0cd45488c7107c242f45674335959e34b433a90ff157e298c51789f3083a06248668ac91fc22b2c6a588210bae1ae446f8883066a41327f0c80311a9127e3bd90ae87c3001455d83e119420f8c807867b093e3f8280ec7df0fc2406648d89229ee707840734c8b8b9e17540ec844f16dd0f860028abb1516295c50d83e319162bfc1f08f73162934be37081ab0dd10f860028b291576322c57f862d20320f8c1a7832f208e1ac48888803083e332c1f0837704222a9488d8d2f2046200c10888c9083e2bfc5468a8b14ae28741a785e516162dd488e87050e0e277408b86270c4613a4321901ca23b1d0c39f889b0f0a0bec63f82b7094a10640ab86729a5f2bfc10888030c5a0d3c81180db0426107c358862d1516295c50d834f0bca179c58589090cda055c20a844b089a113c2288ae11bca34bc2d4901da03a2bc288dc62d0dae1b542fc8489091e112c226828515c2146c6978af0a22b17542be887ca03f084480f506189e61462823c00515762bfc3168a8b14ae286c19788fd1006445433a86e30dc207641a783e3083e0ddc06d862d20323f8c6658213208e0844830511595fe286c1a783e3083e0ddc06d862d20322a2c7f18a571996084c82382111006235472a911b1646445437186e103b241868309023a04622c2830cccb0426107c80c8fe307c60d3c2f28fd720c2171c20a844f2049446e38187430e7e222c3c28b3f09bd44662f285faa22f1bec45851158d1217d449188b120ff1bec4844c8b800a2aec1f1834f083e332c83f86b1222a2a945028c8b15c1445620f834f15760f8c1bb8ccb0426295c50d81290c7607847728a4101aa0ff4225844d08a20a14570813b020a044c1e18943208a124466e507f800a2aec83f8aa50c822aec1f1841f1fda2c541a7837701a61844309867509b6016457886370dc607440aa814d023a0fda889c1df030e1b8a83fc3e3083e2a2c50d834f0c762cf40f08ccb06ee1b9c2448a4101aa15dc2268451050a41fc09d89430225444647e832ea21f0ddc0698614a21b18fc306510b8166043a884c7010f25441e3768b1c970308445c051058c821842881c69b0c21440631f8610a1ff18fc844509383f2424a1f0c3e1193d43f626d8612a1f70cd43f2887ea1f3029c7ac50f782a2054c0ca81e2a1771efc84fc8c50cd141fe1f08cd120fd3e7e20f8f9ea13b16c42f1509b9e6219c284ad0bb0cd140c63f8873c924324ec0734005800a24841f19031201e2ab2818c921000a0f8c84d83e51eca0f2c65088e108962a3c4f88675212924860028921145627bc52f8453183f238460e86bb1d7640c2490c005201e2484229908d213e2bca490c00518e21ad460f89212139307e2f88453183d43d63a18a3d0f8943ce51e873ea1e3175437050ef86ce22d2876c965057d43ae2748902a1d31de438088030e7d434e33e90d2a1cf114c82550e58ba61f3c43e50e386ca438638888b4a1bf0d945c850dd883a344a869c15d0cb500160028c70a177071c3384f878dce15dc3714e5f84e21dda53ac26b078123e60c780c701fd001600285f11cbe1ad43588005069e23e4557869b0cda055c2298d6891f323e41f286b90d761ad400285f108a63e1c51f8a7314e93e1e358834f0d3619b40ab8d6893a300fc01c8f87146d23e6358800511f218dc4e88ab915462bbc1f18a05168e2b7c58d8463204f093461449d18c6e18a435a86b1069e409c557909b13a1409e1f19026a05b2b945a38b02a04f)) (q (ReplayFast.packedGroup 6 0x3f7c8d286bb085644844fa8b6d1f262d041af8eef11be27e41e58eb4a3eb11a475a88dea34b3f7c46e88e113ce277c01288db062239748d286e29c470ec40088013002a23dc4f08e2323e3005400980110cea1a2c782cdbb1445388e1d880110026005447b91f287630ec450e80150026004478289e11c4623b400a801300221b14847cef518213c168478e230762287447783af11da1ac403880750d8a3c141bf88d10cea1aa459e8e4119b319044f645718d3618521d8c0150026004445989e7006a009401983b114121d043a187870ef21f243f888031372270450889e119f21bd441887a9117a22ec21b88dd0496348446f84390ae2460a1d8d08f0796005400980110696279c4ef803500620ec476c89f908b20e9c1d28cd918e22d3460e81b51d6a2d0448a89d323e2288c30a91cf0cea47ce60889e0a3e30f2c75a83a510e6277c00a8013004a00448f889b9049a091441f905b1f1d47c61e589e713be0054009802500221e041fa89c1139e094c82d917c99b327e4711908f07960054009801113aa0fdc8df82a50f161e0450089fd138218c426186ed0e3e1f2445285c50a261d3466c4ed9802a004c00883cb06960d7c4ea91bf083e3d8c50089f1193e0fcc4f643b1a11e005400980110762388c1e5834b1166279c4ef877113821bb476c8a1906be27548df841f08a637bc50088e1183a22c480285e5000d3b6600a80110026388c459908f07621dc44e083cb069600bc019845919d20e944ec824d13e20abc195848d090e10748f883f513aa10d476c89e0a3e30054009801123df07844e7412f83a20414018802f0c5204bc0a689ec87630f2c1a58243076227e48f6c4590749388e7118a1d23d720746f74cd989d20d2c22c83a719b2238a711c81d002a004c008884f10ae215442489c1013a284437a874f09d21b3c71151e990061d0a8f3c6cd013947968ee88baa3c71c6c2ff51e1806a00c431486130c5a28028efc84720bd477645887170bf547260ee86e8a38f22cc01a80150026004401987430f92200c45d89e0a34b06a45b7508f802a004c00891c913aa423c51191a5237e2872712ce2511bd46fe00a8013002200d401886150cea107c22988bf11c2473c4f051a5a392471c8d291bf23b7215436688eca3b3200c8ebc8bd13c1423e00a8013002247244ea841f211d475627e8a0ca3a7087c39051bf813a11b478251a588de3c12847c013002200548e489d507be0d2c8478c9f139d423e0098011002a47244ea864f143a01c4018802f237e423c0a591a3234a078a847c6190236472c476464f802a004c00883df0696327c4f691d3143206c4314908e8363114c1ef834b13ce277c012837706ea4014209841511be238460e848701b607b416c830b0362001c32787a2a3a70d2c018802f08b20e9c2448105239b07440a551c980e601c4018802f06be3bbc4fc841d2392473450e844918e20f548e78a0102ee18a431a89ed02aa47460e8848882ef0f541a589e713be0094732841311be307461483a70912121c0d8830b03e602ec0bb82d116822db43d1894b0cfe420a8e7c0350062005400980110c2a1a6c35a89aaa39b47241af89f91dde10740388031005e47348d183d51a5627b40a58619237d473600a8013002223c4476881d109e215c42a88491382027450881c90dea30d431351cb90ae215404e51c986be27e42258463143a471e47788f110ae2154367809ca38b3f4c8e1c951044547063b7877310a609ca8dfc071006200bc8db51bd8de21bcc5b251bb80e600bc01982b1056a0c5c1a351b986720a1a847c031005e423a524c339149146de0aa8151037a078a8dac7f30f7d42762a1909d0a8d46ce50c835f13e946c60e28672a35f131425e8b5ca35b1f243ee8743141146ae0f181bb234619b28d4c5b90ce1469e0e28470a34b06fc47851a38382078a8d0c1e30295467e3f48437118546761108d24a3371ff43fd807ca33301e403b8818a32f10fc220807c975f233c466843f08822eba644c8cf119a1cfc0cf8c88a32b08dc39f51938672220a8b1c6eb22c61c7a8c8c3a722e2115c495518f8e4246364568374a31715bc2635189846e1ff43fd8393072e066c03e4b5b84322d6a7ecc7091fb1461e21d87e9117946163798351116145fe376882722fe1d3a8c1c03f230945fe41388dd0b52460c01f88df22fe06dc37687dd227624544c7871f0b52124c278518596da45d28c1c8270dda1f7443e850b0e3d46060c482db16d945fe1868e68a2fb22c41d383a50dee041c0848b44a2f710ac1bb51798d9a218c47a51778386049a8bac5a922e706dc5a05171874e0c341d4516f81aa0d4c1bb4c138c22184c0cf8c12a2db1e248b5c0530a852da637a8b689e8722cc7a1516989ae44328b3c0190036010a35ec6bd189145964238770a2c712c4306516189ba378a845c0a70142422a8afc6bd11b945762f2865aa2b7031407f51598826455e0f682d3057d45560708136a2a707c4112515188261e7446f514f82c20574073514d8662121a8a5c3dd193d452617c8442a28f148425184e0a28b087c6a4514391ba352c4138b16a283036c80b513f8962034c2ff513d807200f4521821f051144ee05380a5110544e62329137905e237a605c80d181544d681c821f14ed44ce38187f9006600d43a151318dea34825b3cb67196d) (ReplayFast.packedGroup 6 0x3c7c4fa4177802a004c0088177004622cc01a803303620ebc4f883b114121d043a187890f92346c4fe43b1802a004c00883b114320d7c4ea8ccb083e46940d881770046277c012822111220cc4645887d0bae275c66c848908a211ec87c8a2319a2390432289ec99b3279c4ef802503be07647ac4c8b8026004400a83b114320d7c4ea91e1199608844488219036205dc0118ff31a2619d44f389df004a1c7443d8cd90dd228040ef90ac9123004c0088015076228641af89d5083e46940d881770046279c4ef8025091e220c24381df19150ebe0d88015002600441d88a1906be27540bb8023116600d401983391ec621fc7558a08836346948f08015002600441d88a1906be27541a5841f06ee0ebc50e91bf036228021d7c015002600448f083b114320d7c4ea8ccb083e01cc0388443103a344c33a889102ee008c45989df006a009401990d713da0ebc47a88ef0d62231488986e10dc61d0c8e381d914122844110882521f10ebe008801500260ec450c83af2341435e7728b3d08963bbe35888f49a27469486b89ed0022005400983b114323bbc50e811d1a262074008801500260ec450c835f13aa36ec5009005112205dc01189df00e601c4012844311aa1f2443e887f06620cdc87c91fb88a24022689c011002a004c1d88a1906be27546dd8a01200a435c4f6889100e601c42218d130022005400983b114320d7c4ea81770046277c01291fb07e626e419c912b1fc62214227845121f147ee0388031005e46840a591a311e94686008801500260ec450c8071006200bc23783bb23413bbe6dd8a0123c20054009801107623bbc50c50d79b76280400a801300220ec450c835f13aa0d2c86b4eb188ce3ac286ec48d0302121a601c3311d6a220a1d8d1fb069600540098011234a11341d38105074a300c0bb802313be00941d885d713ae43748ff90f9021227b4900c6430c4547fe22691a523fb077c2118488a1bb090c039802f00660bf41248255068e27c45068783055d0ec62268015002600448d2889102ee008c8fe86750762221486e8486876347f48d28cd91402279c01291fb1fca250c8f0834b089a0e9c1d88e9923fe1b9c0ec81e1021d47fe8fe8675002a004c00891a519b228044f3802523f63f941a5844d074e22440bb802313be06d436b8b41091216b420e8d1310f947f600a80130022469466c8a0123c247ec1a5844d074e04141d283b102ee008c45989e713be00d4018802f004a00cc37486e103a206ac0f081df13da052c8ff8e99067212144f883f513aa0dd40f587a30b5a21f408787c923fa250a8ffc015002600448d2817700460d2c45989e713be00d401280331106221475a85ad0f922d048fec74316da1f7c50451fb889a00540098011234a05dc011833723f310842434cd9a3c200d40188e410c2a19d437481e119b1400607185fc88f70054009801102ee008c1a589e713be009419b847b20023d628fbc88308fe1ba28d5c82d0d722372782c21920b5300e7828c0314393c168d28891002a004c0088177004622cc039803500663c143e4874314121f2c4ec91f7119a46ac3df87c510c20b228d5c01500ea46aa8fbc015116601d447287bf0b7247a63628564a38f2244459801500ea233c46a88e50f7e46ae2dc86630ac93c1600a801300221ac48f091ab03be1b8c33a868d1e0946ae00a8013002205dc01191ab066e10848d9c44d090d46ae1a58015002600440bb8023235a478435891b323561b828d9d1e1002a004c00886b102ee008c4ef802521f2076437191aba3561b144d551ad86623ad443f51ab802a004c00886750cee3c12448c015002600444f0889123e222ea1d8c015002600448d283b114320d7c4ea834b083e45bc1bb89ed01b63b628d4c11d0295369e8d4866c87630f5400a80130022369c08389ed07623b665118eb38c8239021d8cda7020e27b405980bf020a0ec400a801300220d2c0388031005e47842fe86750cee1a2c4d589e111a210741bb91ab13ea0dfc0a543b1802a004c0088da7020e27b405980bf020a22cc01a807500660ec450e91e10bfa17fc33a86770d1626ac4f086c50c46189c33486430b6e159c4fe84c321aa2822711c63f1c81224600a8013002205dc01188b3006a00cc8d643b191b223f40bbc015002600441a58071006200bc7118a1d23c246948d98a0102ee3b6450491c713f211641d3810523d20ec475985e90166041c2ff85fd13da130c33b89d71356190c8d5814c8763388c50e83b1238e27e422c91a506960e9412188b3005e00cc122825313e228343c082af11221dc28f4ced9141246cc500834b0bce473e37888b09d67388c50e91c713f211648d2834b13ce277c0128cdd1d66237c60e8eb51681471e8d98a010022004c00a91e11c462874777c35f13aa06c620f81b09db3004400980151dde27844598035006647a2327c22108620dd20bbc8b3006a00cc0088013002a3bbc4f083b1118a1d0c5048675236628048f08e23143a3f7c0bb8a1906be3b644ea841f0c9d05de8d291e11c4628746f7845311c21aec8d98a010696279c4ef8025185205dc0428eb50842108c83190290de607ac7ed88b0a367005400980111dde27847118a1d239e31c28d2c015002600441ef83d523653bbe8f091f11c4628741a589e713be009445f88bb238e10741718a090fce))) (q (q (ReplayFast.packedGroup 6 0x336666c848e82b700540098011025e26e45ac80230672056c43f881f13b244cc8eb415b802a004c008812f13722d64011833902ee00c4019841d0732275421a89e12266056a5acc015002600440bb8035006200cc5ac87430f92200c4f088bd169210741cc89f496b31c0c5088747002a004c008812f025a05dc018803316b227d41cb839907e2273c6898a1d21af20c46f74d13883a00540098011137206c48f88d1321ad47c620e91ef889634aa5acc12f0e0628443758b58a3b30d4c45850d7825a05dc00988ef11e2472c42b81cb1e7f09d41e44d13802a004c00888f723e12d6600a8013002226e40d88b59103a20c450e8d1311de23d447b86c513c23cfc7528ca09a2704b400a80130022112c236846f013a107c1a786cd08262e3c3ce8b4913c12d661b58015002600444dc812d02ee1d44121894907820f2408e83fc9293112c20f8949199527e60bb88b4836305dc1e583e30361056e508881f10fd04be0098011002a056c4ea83df025d056e0968177006200cc1f78396825f0054008801302ee00c4019812f083a0e6420f89d4825f0054008801313f2270401a8033025e1f243a1874521ae1bac3818789004628444fe87cf0fa2207c3a7875109d613b40ad456d83ea07ac1ba415b84fa04b41ce89e7004a15b468990d502b62d6412b50d5889e0c042434d13848604b40bb835b03d6104c665844b13ea318e1f783c082b704b41ce89e713be009412b895d02b625822b6c12d073a279c4ef8025057a0c1c12b895d12c22db40adccdd0112056c1ae8451082904be00a8011002627e44e0827d025a0e744f3802f004a00cc0978023117a27848998a11103e1bd443e887f0f521eac3a8832b06620cdc0f9824304ae0aac5eb856d07e60fbc49189cf19a227524fcc0350066344a4f4c70321a904be00a80130022476486b412d82ee27a4018801500260044019812f13ea48f450a812d14120e6420e89f913e2435c3e48c6323ad27e600a8011002647bc4e089f9049a493a8f7c12d141248f450a803500663abe3bc8c6c825b005400980111d5e48d49258489025a275c91880150026004432191ee9d670d642f488b0825b48d4757924b090e48f4096924f0602493475984c10e4e1c7c0f5827f0dda096419d8bd712e54936925812d249e090c91a8eaf090e0cac91e8a15005e00cc16c8333175627c45068781055d3ace91a8eaf2496121c096924f0602122491e89e7004a49340c18b6d12e23acc19d8a0104fe404a096d2351d5e27e4918862924961224243812f13ce277c01282dd025a060c2bf8923196e255492883ab074a069c456835906ae242425b872304460a14196851b0a2e1674495525193ce04b42bf8025246a3abc91886292496121c16e848903062db44b8923d06023acc19d8a010506130c82c412da46a3abc4fc80150026004491886292496121c16e8489025e27d40bb80310066493c92684c10af2146c14189f1072e0fd41aa89cf025a0e9a926c01500260044925924f246a3abc2448487249a3acc511524f93f248d47578c289d67077c1808177006200cc09789f5072e48f44f3802516da25c419d827d1d660fea926d2351d5e27e49188629249612244f389df004a130c30185fb02fe22bc2f485e71fb6248c1d281eb1211492e097924993ea491e0bb8031006648ea922c1e1167a490e374859f0bb149062618c9b115617fa91eceaf13f248d409789f5006200bc019923d083a121c244832b067207440f089f113da0fd40a582ab020a090c1d5523f90f6123a918c9f906aa48c291ec12f13ea05dc0188033073148ee20e8398a47312f42fd523193f2113491851f193c247c445f52379cea0e62918d231246b0f544fc52338d0222fa918c9f9074e041409789f502ee00c40178015002600440198399083a12240e8814d23dd48be37588b4a45b179434085fca4570ce4914c5d71105489e2188375244b0b64243522380c610cc1bb848f030e374419d52218866487e0ef8488825f27e4226841f19c20744097521d909223fa8d1c14d2346188a90dc6410c2548663c08770a42f0d3471a5215a0320132834c9550449230e2d4874e825f230c4f689f9069a0f344f38031005e00941d38105029a1904500837506ee1224243812f05b202cc0ec8fe51286043a097c9f9079a12240ec8487118627b41a6836b13be00c40178025020a04bc0a6814b0c8619041fb89fd140209f45bb810f12860dd41d2895305b207ac8348224a4270c743e04ce1879a113467052118dda2702907ccdd22e9431665089e091870054009801113f20dac09483f9069a0f3401780330c76078446189e11d5e0e94246824306560aac4dc83390506093450a813d141a03845118eab1b7626ac33a8b3d0d621ad470d8a1c9d5f11344fc48c393f207841a683cd086a3abc1ba8ee51222115422b91f103c218ec4f389df004a2cf446186e90b3e43126dac7dd118518ce3198db4a41b416c5a0520b90422e82904c2730eed481e3e98f28a40b20dc495520392f6245c02780e1098d11ae23583a7036a23828ffc7e71fd6471e2bd88ba866b10ec19a51bf88d6469608483a6a34313042bb8512a1af00d401987870e8942b609e85110bb13aae01a80310ae1344e3be8c6c99171a4c45d4891892a154223dc6751b750ec63458db0875f189c31f85068363) (ReplayFast.packedGroup 6 0x27541f989cf135628040978a09249609f40708e23013a400c37682192396408438f51cb825e28244f38025218b13142618b6d1232014449a409d81c204bc50489e7004a22bc2ff84c5098612f404e89171d5732dc02881db0279388e218822106f926ae71189fd002200540098eab135601d4096803507e6273c0f083ef13aa472c23d8b3d0dd21ac435a85d7143a285492c90c4a39700540098011025a01d401a83ef13aa0fcc72089ce9d5700540098011025a01d401a83ef07e6273c8e580130022005475589e1025a495c31f81250d8e188a8e5c013002200540968075006a0fbc1f989cf1d5627843a39257013204948ddc6c71fdb141c31341b982be11440dc4b678666087414349df823a132c31386430a0d00d60968015002600444dc80752496277c4fa83f1139e2d9c01a8a1c96cf01cc6964035a49601cc00a8013002201d409689b9006a277c4fa83f1139e1d1c3628015002600444dc81e11482122419c844b142a47548e588f493bf04bc7b18a08806b00d4039c41f249100d600a8013002226e44d5924700ea492c0968fed13ea0fc401a89cf05ba290201ac015002600444dc89ab13be01d4925812d07e2273c01a8cbf140101c602591e6806b05dc0398071006a00c4019924c93bf491c0978a090dda492c00a801300221c747f689f513be0d6c12388b10bca2d9c8dd4fed825e3fb450449df825a04bc50486ed00ea492c0bb807300e200d401880150026004401983f1139e277c511924d8c2a0e6433a844911922cf40f08d2d0d6212249268a1ca48f04bc50486ed1b2a27d45d58a2d0e3e0854923924f1bb22872927c12f14120054009801100ea04b41f889cf0dda492c0bb8035006200cc45e89e10732277c51186150cea232459e81e10d621224926c44b11e1277e0978a0913ce277c01285e5098a12f4458835d1212248c341815d03b6037c0c5523d825e28244f380250afa484e25e809d196d475609681770026025c0928f3ea39b04941e451bb9446388c4eb4fad91b20cba78fd17f004536ee6dd82749d1f05b43364dbb864a484a64bcc97117d2d9e620850d051127c62e2832b1145252625b86f10e4502764ef802506a60d445b2407582ee00c4019807513fa2d9c91e4075802a004c0088e8f013a46ec4dc89f1143a0054009801100460ce401a802f00ea25242a085430b8a190c8c985e3139e20745bc85b318f7112c47a4949825e28240968177002a004c00884e909f213f44a489c10782090c62049f1802a004c0088e8f013a008c8dd89b9025e28244f884e9188a47524f8c339025e282401a802f002a004c00885410b8a22148c987cb103a209c4ec8c7b141902760098011002a3c7c4ea841f069e04bc5048dbb1402492c096817716ce275c7d691cd07860f047b1837713e20384132809d13d947360098011002a3c7c4ea841f1d1e04bc504924b005e00cc2258a4d13e20ad41958486929325240964fad9d1e00d401785dd09f215025b3ce8f002a004c0088dbb1402492c0978a09025a00bc01984c316ce27c41588269056a270419586ed19362eb410c8221204203841b989ed239a493a747c177006200cc747923c813b046404e4e8fa49600540098011025e28246dd8a0113be00947478a151f5a27c43c5878113fa270426186ed0e3e2eb417082192042036c07080e3249a15e42bf84b90a362d9448b804ca49b279c4ef802516da32dc48c920396ca01348f3c4eb0a2d40864f389df004a17fc30188af1fa615fc8018cb69f5b04bc50489e713be005400980250022087c5b389d70efe27046ca8e9f098a12f48f3835306a22d94484902106fa10c47d65021825e282425e84c5043e279c4ef802501c2480c81082dd0519479e0978a09043e279c4ef802506f23ed4070902096cf04bc504821f13ce277c01284c3175a40d47f588ab115a1bcc378857f0bfe400c7da8b669d1f00540098011025e28247478f6313713a3e439924b002a004c0088dbb140204bc0968177249a27043c68e8f24a20f040978a090dda04b412182650ea239a440e8a1d11ea072c8f34e8f90e604b40398031005e00cc2258b5905560efc1a7841f193e12244f681d11d1d4936096817700e600bc019924ca4b7041422583c2a4ab11745b74dbb802a00440099255139e36ec0098011002a3c7c4ea812d02ee39041e14dbb802a00440099255139e3c7c4ea8dbb1c83112c8254dbb825a004400a80131e3e495409289cf03c2495c4f08eab1c8236ec4d5863f0c3219d44fe86e30dd21ad42eb8a1d142a496647b88f0a4af004c008801513aa495c77a8ca0a4af10d477280710022114c608816d143a19d460d525580e200c40178641236d3c7e0bb8f1ea4a7212c3df524b879605dc01880332495494609681770785493e09681771f6d47360968031005e112c1df91cd091549361348e6716b20aaa925c3df247b0e5c4fa52358dee1be448452318cd2475e2e087bea267217c36488f49a2706a40d588e099b30efc3134b5986320d1a4fcc8f5111623c24a4c46d08de02720d8c32304e904be0978a0d0e0227e20adc243079104be00a8013002204bc4dc81b1025a05dc01a8031005e00cc3a38b5900460ce40ad87c90e861d1437587030f26284440f87d111061d3c3a885c509d2090c125853f19b210741cc89d512920f041e4814507f9)) (q (ReplayFast.packedGroup 6 0x497652e80190036005c4e75257869a0f341d2525183be1a34371524f903e2b22926caa724972b1c51c8abca49314d463f5247877a0fac0f0923b9a8a1222909c33716dd4846258861501a604f4886850d14d947c63e4887723d323548f3c41d091d3b6631483cb04fa142476c51e19bd22a125d7c70910b230ea008c011175d465e0089196a2cf00448b34c0b8022302a8cdc01123353b060088ec0a31300448c44c8980223222609c011182511d60088474a0e70044839503f802240fa7ffc0111ffd410600890409e9700447a54fab80223eaa049c01101253d1e0088f4688fb004423e409180220242021c011008502560088094808b004402240478022011a776c0111dd939660088e58902700444094ec580223b12727c0111c9d32560088c94985b00446164b7580222dd25d3c011174d01f6008807c96e700445b94b5580222d5276ccdad0c8629726d6ca21013e27945adc0e103c2004c711813d20ba24640284a1d8f0629f2465c011008e01044d38b5b0f92232c50e89bd242236b48f08ed90046479c30a85411b8222544684ed9802228744de80471b5a48448f08b5b0f92010476c91e70a82163c8f851e18022232c8f088d116b6287491e8615008a011c4598dad0ee627044de87c9012601045d5821123d201dc07e89d51b2a26e41578897068d47a60088045008e22cc6d687731382275c5ad87c9134e30b45aa802323d227628f0c01111962d6c50e923d0c2a011c021819b070e314407f4dad8022484450e88cb16b6269c90988d11b5a14d430a8dc103362d548f04dad9196484c4688a1d16b61f244d3923b1b5948f62c984e0a47720246e084e10c2936b600889d7116601140238dad0045484e0088a1d16b61f2445980450086011c44980231782275c6d6c78d0bae36b43bb5211802228744de88cb16b6269c30684b1242230b45aa802319862762908c01116b6232c3068593143a13842588611137a1f24023804101fa066c4ea88d123e2151438f8feb0dda26e43c189c0a3e300445ad8095112a178a50eca1d1e7b004479e51e9903e346a50ecb5b1006287401151e7802222cc0228047096214d438f877324213b66008871510e6232c5ad8045012601044d388d1083a0be48f0817716aa275412090c503363b6430a8a4d0a6a0abc4dc51e185f2205473084d70c1a1854322838701fd232e0088043008e232c5e089d6919700445ad89a7118a232c64a80230cea0044021804723ab189c3588da096b70044021804716b6008c8ea86750c4e2f043588da113ad477e322814ca3ab23545ad80231db228763148a1ca39716142b2517385d60b22862c2f1068d3b6676c8610a0430cac1574ed9883a0d2c069838713aa3a561ef837696b70044021804716b62354694841d13ba114c62889cf1b3f0fac6954cef832205b25adc0110cea010c02386271e7a314435886291ab6273a50ec0110086011c3138c5117821ac44e78d3713ad2856475862694231f745d54a0d85d20b22504c62d0bf9202e40588ce93eb0f3c6cf447b8b3e45ca0bbc01108f6269c5aa844113ea05da4f6c70910b21dda0bbc01108f61fe44de87f30046269c5aa81750f9200dc4d28979141228644f6887d10fe35447f985cf06620cdc65b892702ee255c514919094130044022804317da0f241e289b908960fc419c8a0196f2273a4fac3cb07d60e5407b89ce93db004423d87f300461fe44de89a716aa1f2400883d5103a11040ba8045008e00dc4d28979025e27045d5882904220e6406980f701fa273c511863b03c224444158137021240a223dc011134e2d543f980230ffe1f24459835f143211ec4ee846311be20744138eed138111ee008835f14320d2c0488093012a11c422683d5235a0e9c0bb881d1e8647a447a4177802205d40218041006e25e443e887f1aa2175c19b89b913ae43e408489cf07ea03dc3218150825f1c243bb412d898a12f45ad409d8d3601d646a8e950c2901ce186920e806b1bb40128015005e00d200acbab145a005201acf2516820a1c16e8b6c805f092c8198750804b087400ac21516b9004e10c835106f100468f0812f141204b400a80130022492c03a802f13da0fc41f989d51372087c23d8a110dde474c3eb8ed9025e282439180251fb6038c91e88b08067090c5b3402f83c200ba018c85911dd00be03a812d005e27d4039924b002a004c00883ef1372122424784530672287450a809d005e27d40bb803100660e649258035141a213c8f889fd91ee23ba04ec02f13ea05dc0188033247600d45068015002600444f0812f1412344404e89d893cf1fa4879402f805e11ee01a8a0d013b05dc5bd402f883e04bc5048a1100220054009812906d601d44f3802307fa330c0968035141a09a4008801500260274511924b02ee00bc01981e11dca123c225832b07920abc0828783027627f4288847b0dd1279e094836b025a00d45068075249600bc01983fd04d21e04157832b19dd26ae38491de813b03840978a092496388c1b5812900ea027413e83fc804b04bc50489e7004a0de41be88af086617fc2629212813b492c070812f1412279c012809d06f2400c10c90c5025e28242ff90211d5900d603a924b025e282409680150026004401a827d07e60fbc4e789d5135628040708e23013a0de40088015002604b403a803507de) (q (ReplayFast.packedGroup 6 0x1bac3808a7d0e062a0440f875104861d3c274872d0e521c1c38289a714222a2405680a911aa10746b18a6105561e241e58a6d09d613b48ea92bb8162027c4f28117024629745348b4508ae3fbe0ea84889ac72844544872911aa1074375870114fa1c0c540881f0ea2090c3838705134e22cc6bb8a6906720fa4243844b199f048c1e44ca98e5618a41de860d0c5a29c2508c3bd015a02a47f78ccf19522844316863b257629c452e9089168e187c311910d140a03bc53c8a7d09d212ac290814114d2269c1018c41056a358a508cccf142229c43068fef258629e425384b119521bac38f87d315021c444d380c50c454b0e30684a7011e1c0484491638a0e187a508cca901a63fbc046808b011e01bc50887030e0a159c33492ca94231a2c65480d30bfa32a47f7868b0be229e4046808b011e179445d8f830fa619b45408a111d2132a67f78ccf0c3e12ac31192c314ba1844538868b0c5a0234045808f1952269c065866d1f0617948b188bb194a29e43e98a6514222a02961cfef0156333c3088a710d1602a40a681170c3e12ac4d38ca98e0e1c44654517b81a648b2667c08b011a023c7f7806f199e1c0c38285670cd23e0c3808707134e18a445992d314ba458c538863f0a0e19ec31388bf018a107430a87330732328485a51638bca1a043818a810e0229f445986eb015e02b42fe80d301c229942fd9233117632742be841d05c61f2454283990e5a08dc4518a61103a3f843a7849319ed333e3148fef011a022c04791630e121c4438789a725860f2c96690b5199e29c49698a5d01c20d3c8bd52d38c86045c7f652d18fce22ea667c08f011a022c96690b500da458c3888241199e1c3c4d38fef0c2a03141d752cf8d0a22ea1d7c70f0e120eba667ca7922c61c2453e86eb015e02b4054806f09624ab438f87230a6a1f243ee821f150a298466788a2a59b18a48b1870f0e22269c03792cd14221854964c63f255928463878711134e29e43848a7d259a22dc459806d00d601bc53892b7142208f49644a11a59a22dc459806d00d6284410892c988920e62508c6eb015e02b40548a110e422eb454287c9259d4b0e53c870914fa1c3c38889a711661bac05780ad01524b0c96492cd072e084450887210e462a143e484b10c2a29c45d692cf94da1e2c2a08d4d11454b367f7808d0116023c06980c701ea19b453892cba45a3e0a964cfef11660234045808f14aa294453880d3018e48b495252c394f21c2438787111fde0234045806d011e42d412092c30fba2a149648a6118fb0f8c63e4ebf887a3afc1be52c9934e02b4054808d011e0ad4155878b04f6141c962c1230c4d4b0e3848a7d0e1e1c444d380b11fde1bac51080ad0152027c046808b13ca023c45d87210e3e36541108219096215ec53082ab04861d542498b65196e1a543438a711f061854063866ca2c729e437592c89fdf1bac9618fef22c629e4962870925932a0414992c78fa61c82962d2c3151a458c53c86b1116e02bc0568a7d22fe2a1446e88e1189220746d986eb1442027c4f287c9117622f438f872103120b7c2bd8f92a2c72a343588e159c2a23727f7d163150a3fbc53692c3151a1ac4375808f11ba2074962860d14e2385453c8c9b0fa62a0438487110e1e141c4d38625024631dc5344e158e021c0c70a52c5815e02b403792ad0e561cbc45152bb94da01bc318863d14e22974306861101de129c9568707134d458e9618a8d0d6238da7f7d2c3151a1ac49638a811fde4b1c96180af015a0234047916314f21c043c292c52575458e9638a810fa6458c6578a70a58f1c2453e92c3151a1c0c53c917f150a1c3c38889a70d6202bc0568f4d258e183430880c7018a19c45e087b50f72148445152c78e1229f43818a7922fe2a143878711134e02c43758a21015e02a404f89e500de29c495b862d0d1614fc2a384e90f1639743a7875514c2312447086e3107a091c86381a90f454b1605780a90f0a1cbc2a086170a8d4b0e95e8c10995332a454052c18d8a3e0a95fc99b0bb14af6046808b011e1b1433d8f82a23318b488c52bb90e2228a95cc68b19394ade25384e49c6f38dc46e52b5811a022c047806f0d62187c31186b5195a12ac7c185670cda1c4406589a6a56709ec1574db9815e02b43e487d31b714ac64248a80a55f034c09e52ad894e1382955c4a724794aa605580a907e2054a953c3ed009604e270ec3e31c394a963368f82a54719dc3348f82a54303ec308529f8e4622b41bc529d8112258412b526b8efa49aa94dc7cb0f514a663188d4ea0472cfc8115297878a06c41e15295833a31fc949c01f02014a3e1cb839303364a3a948c3610e0e0e5c1c9873f0e82066c2c9928f85f201f2946c91513a544de1819136a51722ec45f87e3085e32da944c7070e854a1e363816b0cd94a162ca819f00f93ece2f58fb2a50713f45ea905f0eea3c4408b870d00894a061ad88b0a4ff2d5422088d0a4fb1e041338770a4f71f9c483527994d2006400b801b143149de5a38bd50396049a93ac8bf24e71b5c244527191be30746898305168149be7238adea4db0d8c38483611dda0d7c7a18589094a12a43b7877704e637cc935c781103549063189240a4d303ec1ca5267805a00ac393526580d2271c3f552638e324632930c8f50c4e0724093525f88c62d341d2881d0221) (ReplayFast.packedGroup 6 0x22c047806f134e1c442b392a31679358e33b8f829a630ef404e8a710c5a04d4046808b011e032c3368f83195b19dc6ad4135813a29c431686b10e5229e43a3809d14e21bac047813514da2eb46698cad0c3d334e2558506995b1d1c04e872914f2023c14986470e221c3c96989a6826b334c3948a79013a29c4358806f256e1bac05780ad0152142409a82111a621c7c25e8d631bbe0a4c6cd87110e1e08540f581ef134e29843aa84e90a82189c6568123055629a41e583a89bbf207404e87290d621d1c03792b714222a241de80af015a02a4046808b0a8e4ad43118a8d195a23b447a88f70f1e0aac1db84709b3714246b185ad0d621ca453c83bd0dd6288404f808d01162794047864305262974388870f134e02c466e8909130e13c43aa830f1bca1adc6cd8f830f6a19a26b1c6b10e5229e43758a2113ca1d3c3a884e90b5213c40f5861f130e0a4c66e87110e1e02c44d34d31826a1ca453c809d14e21ac43758a21013e27943e482e11a621d3c3a884e90b5207ac313861f0c860a4c52e87110e1e366c4d3812314d209548314d3194222a2439483bd0f9204d41708a790e3a02745388a21015e02b404f89e5103a16b469880650fbe15fc54285fb114634a43c585e9151a298435d883d042a1e8a698c5ad026a1ca453c871d0f92142404e8a710d621bac510809f1a621d54274861f0c86358c52e89871366366c2788b41093a20f42fd86770d8104d6284872914f2027453886b10dd61c8c39084c5097a04d43aa875109d216a4278861f1ac6261a09ac7290dd629e439087c9013a29c439184bd098a142466986b11442027c4f28d310e9e13a42d484f10c3e263c5e58643123a29746cd8de504a2092c007805101ae078409a4d9b94222a241de88d5083a06dc0d583eb091134c61878d31036e06ac6cd86bb1519366e5088a89077a1f2446a841d1a522a1443b848a9a6316b440e8a1115120ef43e488d5083a1ac404e8a71144202ac054809f168224944db8d63256a2a343608d2911ea179433b8a85089617f443b8d31090e034c7034d6394222a241de87c911aa10743218a5d1a622a146948a8d11b6367a698c09d14e21ca453c809f13ca21d43f08fe523922db2669c72914f2027453886b10e8e1bac51080af015a027c0478105036a188c31384e90956141c294874f0eaa190c40e85ad061e29746f289451a621c8c39084bd0f92334c4518113150a02c46f48711134d34c6121809d14e21ca453c8a21015a02a404f89e5042207ac157906514c132b63948a790e8e1bac046824304121d4413a827b103a1e2c1df8a8511ea39a45464ca99166112c22683c914d10ebe16e8486813b1ca41de806f013a129c95683af0c2232a438889a7018a32b45e04d2187920a641e14cad8e5229e4047808d01160ef41d78611013a129c6548711134e03d485a86eb0e1229f42588723043e2984036824100de4ab405680a909d214846208243055d32a654083af00de1ca404e92ad14f202bc0548ca90a8a13a427e8a7d195a2a1440f8c42995b1ca4037809d255a0ebc05780a90a8a13f453e84e914222a2437580af015a34843a78a8d103a23dc4534ca995021ca41de83af0c2201bc04e92ad096214845e0861f018a32a43c58a61075e0274258872914f2284454483bd0dd6022c047871f0e461f2410f8d2914ca3c243684ca98e5229e46618a84875f01bc39492c9013b0ef4886809d14222a2439483bd0c2a29e43068d310e221c3c4d380ef14ba023c31480c514da0ebc3588f4d1aa634dc542475ba21a1e3204eca1115121ca41de861514f2183469887110e1e269c0778a5d011e023404580f5216a0f9406386710f6a0d3c04e47338d361d6a394c70114fa1c0c5408a1115121ca49618a85103e022c046808f00de1c142b38cad0cea32a43348f830dd602bc054867714e2221c39988d50e9e1f2439784e910fa15042eb8a6c8e5332a465686750e0229f43838705134e1c0c5408a1115121bac05680a90e521cb446a8e15083a2a1440f8d6314c21d3c3a8878909d2090c53682ab09d613b41e592bb0c4d32a63588cad0cea1c0453e87031502284454486eb015a02a4046808b011e32a49618a85103e38dc54686c51f0619dc53888870ea2090c39988d50f921cc443f82af1bbd1cce375870114fa1c0c5408a1115124b0c542881f0ea2090c6568675083a1ccc530919306721b7c2474733815a02a415982af04221ccc68f861499531ac465686750e0229f43838705134e1c0c5408a1115121bac05680a9011a022c04787290e5a32a446a8e15083a2a1440f8e371ac62a34530874f0ea21b143c484e904863e0c53682ab0cee175c27584ed079629c437392bb18a2366a656ca1115121c0438191d525862a141de8cad151a02bc054808d0116023c6fb86b10d8a368459e8f8314da29743218bd30a8e29c425891189bef1c0453e87031502284454491d525862a1440f86eb1bee284454487010e0647549618a85077a32b45468e0511ea112c53e8a81103e1c1c38289a70dd602bc054808f0c524b4c52e83eb03c21ba4244874f0bae10742748a6d11aa1cbc2a04cad80de023c38187050ace2a046568d4aa58702bc056808d011e200c45188a911ee21c28eac72923aa2a141de8e1580de023c38187050ace28445448d29151a32b470a51d5877a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x43045368c8f14ba04743208a711a4e114c84bc4c31442027c4f290972482180c2ff868d1156238460e8bad0d760b84814509789864b8451080ab0152027c046808b13ca023c069814b07e20fcc85a8a61043e036c39189490de6238460e8fc992121aec6f24d27991e29749708def103a236422d882f060a2a14693878114c24b9c1f49033090e084410f841d14ca0fc41c94c8fa18229b431492e11bde20741ce88d903c20fac8c08a851a4e1e04530804b027a04ec0598eb1212e3f2422d8c8ea12f1ae484b52c388ba23827e4ca21013e3f228c0c1e125c237bc40e809d1442027c4f2882d105e175c96186e70dd21ddc35d88db09d22d04246848923424602978c18916d943066f7881d013a288404f89e509fa30ec82f863f0c861ddc3c18a8514e229741218a61105a20bc1f5833916f22d9c143845d2181349e05780ad11464b643e48d26a5df1bb43a8515583c20fac8aa52ed8fa61bbc6888721083a08441c952eb8cf6329a974c1fd04794b9e1af832ea5cb1f8465b52e38dda35da970ca69077a022c046808f1c2e3e0c63b86b11bbd4b7e05680a9056a07f415952dd811601ac964808d00da0b2296dc4a90a0d4b6605780ad114e228c3f988faa5af1fcc46652d583d61c820c1c18309114b4e1a68376a59b0b24965c86f0f814b2600e816c9ceb1f2473a52c3848609a4530804b1ab106ce0d98b6ea58310e495dc695117d4ad621b88bd05ba123a951c0ab015201ac0aa8153018a040a91fc3d50755484e3be8a60a3c3288404f89e523ab0cc49094f0988963c228d9c73d0e860a843c951198f921efa832d1e509913d3693884889e1310942434e378fca22f416d887e9c67288404f90c89c2b08c41cc4e0788b630e263ac04b07ce31d2702c4b1177d37de45586f10de633dc2ff4b978ac62e5a6efc09d1bbb19b471988b49b3707d44584d6b8b3e16b443e4d63904237ba6afc5630cd135764178b409aaf014409e4b398efa2ce26a3cd5f090d34f619c848e9a3f1ddc3b782990f2932a62a486689863038452e4b9783d2269a508c21f21691ca604e88b4826b0f546ae83eb1ad5027604e8a710e5229e45cb8a6d098630c409a8a7d0e122a045088a89077a1bac510809f13ca18b46548a851a021c7c3e487d71a522a3492888e111ba32dc22d845d240932a604e8a710e5229e45cb8a6d026a29f43848a810dd633125cbcb97026a29f40378729013a4adc05780a90a8e1d7429f4c31972e04d453e8709150202745388a1115121ca41de8a790d624ad45468e1b150a187c27e8d56972f30c452e8729026a29f43848b9714f20a4c04e8a710dd62fdc6a34b97826a29f408b8b96986304d453e870900de1ca404e92b714f202bc05481290c8e13f42a0877f23c104d65088a89077a04d4654862918622a3468f87c911aa34a420e8a851a7a29740f083eb1a6134f6654872914f202745388a1115120ef46188a8d1a3e1f246948a851bd21c4438789a7026a1d1c046808b011e190c9698a6d0d8a358c6d04d31a47e1b9a68fc72914f202745388ca90c5204d43758a21013e279438f8c9b1756131425e8a6d0526190c388870f14ba269c058925103c20fac59e8015122217e4491813d12360142618c72914f202745388ca90c5204d471b86eb1442027c4f292511a3e29b43218a5d03c20fac59e868918621c7c5d584bd0bf20a4c488813d0e221c3c49189a7123602c400a8050986332a45088a89077a02745388629026a38dc9288d1f14da190c52e83eb03c2288404f89e50f92235420e8489091e116c22e82dd1861347e3948a79013a29c46548629026a2844375809f13ca2eb464d8fd105260b843cb8fbe995334c43948a790e8e02745388a1115120ef4375808f195229b46698bad1936130c31282110f92041446a8ddd083a0274538862d026a22cc046808b011e297462a8a65193e0f2c6968b3d151a19dc9604c9f872e03147274c5587ca327c0708c54995302743948a791a6204d403792b714222a241de88b30dd602bc05680a90a8e14fc274861d0e9e1d541218d3d11aa347c52e8ca9078a29a41ec824d14c20aac3c58211150a1c8443b841d236532a652e841d0796078465484889a3f107404e8a710c5a1ca453c8a21015602a404f808d011601ac4f2808f02a605341e580d31a3e0e3485a810324a20ddc05888af025a17fa69ec6eb0e5229e404e8a7100de4adc05780a90a7e13a43aa874f1a62187425585470e8e28445448a210156027c046808b13ca023c3e4871f175612f40f58d3d14ba054c0a683cb1b361c4c4d387f3016203b43c78b65216a09f41f98951044204b45348a292005366e04e8a1115121ca41de806d00d601bc00e8711020620541c6889311a134f63948a79013a29c43e48bab03d61bac38f84bd098a1424316808d011601b4047806f1b361c44540881510621e2c5468a610d8a08747c18cf71a79366e3948a79013a29c43e48bab03d60844375871f097a0c3c121862d0e8e28445448a21015a02a404f89e50e26269c3f980b1150a1e3c66e882904fa0aac48c895d16820f2c02882570212075c09d4d318c3e188c2558d310dd61ca430f84e9013a02bc3aa874f00de4adc054808f0e8e334c2a384ab0c46132c08b8a69134e09343888a6115021e2c40f8a849a6329746988a5d077a04d404e8a71011a) (ReplayFast.packedGroup 6 0x30ea4afcce314da04d45468715015e02a454086ef191e29843c1895f150a1f2c38f8de92181323e6718ff914d903566718a6d077a0234045808f1b162a0406a8c8f04de09a45308f2d216a3fe610f86ef026a2a3405780ad228a1c8454287c9109e1dfc4514f2d8e2a02747968e03134d3cb62668cf481ab338c53680d50252027453483d91e5a299470192769e5b42b4709c34d0751362e09a8a8d10b2338c53683bd02520274046806b1b16007c01084cd09ee3c5c30a876f025e03fc3c1835f04e5362e6718a6d01aa2dec1a58bd914d20f6485683a899eb1834796861499c704d45468ce319ea2a142eb8639077a07841f586e70d62362c3e487cb1502216447a844b2475362e67a8a850bae078431c83eb0dce1ac409a8a8d01aa21f440e88f50896362c6148a689b1733d454285d703c218e41f586e70d6204d45468ce310fa207447a844b110a0cc46558a610dd21c5404e806d00de09a43bb84e9248e46846c5881499c733d454285d70c7204d45468a890fba338a6fbc34b16f5338e43e881d11fe338a67ac0d5026a2a340948715013a02bc05680a9011a01b44278cf511ee2a241f58df714c21e04451895f187e384c53490f31ff2084415a83f924da2dea7fcca21013e27943938721129222f426088ad0de610e41d48cb7020e2d926fbccf5026a2a341f581e111ee2a2431c80d500962d9c09d813d051202cc10f8df71822027c4f2868f0d22244c49e80e89bef18e4510809f13ca037c34590b1117533d609a8a8d109e18e428480d50e2a027405780ad011a01bc45388a50f021f2453083ed0096413c3bb92e104e6008410384e10512087467a8a711936130c7fc8df6a5c302b40578135151a213c453878114c222943e492e10e421c7c64d821f096229c4532835f19e94b8605680af026a2a3442788a50f921bbc5408d53244733045444cf5877a33d4306504f89d2012c1f6863901aa0ef41448517043e12c42618a6514e2140c3068b6119eb2dec14940d581aa29a41ec904f14da18e4121809d19ea1ddc3b884e924461e0453082450492012c28c85170b9612dc66a8a21013e279408481071685488e121809d19ea1ddc274877101aa29a41ec904f14da18e43a38715013e279454285d70f2a09f428984c125c22a043e58d4910fa221496a82d9061e09644ae895b12a62db44b78a290446077491152e18486027409a8a8d19ea1ddc1de808f00de4b843e487bf0f8212a48c0c5650d8a460296ac6f325a94b8609a904f14da18e406a8a69150a175c121809d19ea1ddc27483d910fa0c3c28984c11b15390694688449b17221454687970e8e027c4f281e1066e1b9c37486b11ad623d4422844b13964bc42444cf5826a2a348278a6d103a213c42c8a851502175c12dc7cb10f903568278a6d01aa012c09a8a8d07d618e412183bd03c204ec082825b0792112c244848d083a109419c8a89150a23dc468425b811a022c047835f1ec642d206ac3eb073a2884046808b13ca023c06a835f17b242d4248841f22de15b486a8cf504ad0356047808d011629846c590b507d6413c536839d0c72090c3a38a21013e27940f08e410792041409b813b19d60354825830d04b625744b0895b17ae405c4b792e1036e022420f8ccb0b5a16a42cf848f1222144c19d911516d94b8604f89e50dce3e1c288892304421c8a6c5c3eb209e29b431c824317da0fbc08283c10896078409b848901a610741ca4c61813a04d45468c61150a02bc0548d8aa5b34b743e04d8b8eee21645408de91b16330a860c4b10a8d413e04e8135151a090c6308a85218213f43b987770f06207442c8a61150209fc3e5887e991f027409a8a8d18c22a1482780af01522a046f48cc30962323a860c09d026a2a346308a851a922a04827c859209d31864278c60a15b04145ea5097907a237c18692ee9fcf173c416887c99fb0ef446a4c8f89fa14fa508c6ed0e3d221e00f80fe826b37bc9708a1114fa209c41881350c5218b431d8a7114ba221c5abc11d191d04d65088a7d0dda04d452e81e121821c7c5ab857b1fcd2d5e5088a7d026a29741f581e121822eac4888def107a20ec4138a21013e27945ab86bb11b60224495848d091225dc65b833b030a33f25abca1114fa04d452e83eb03c243045d589111bde20f441d8a21013e27945ab9097196d2d5e5088a7d0dda430438f813514ba0fac6f7883d1076209c510809f1d622d5c8565181a5ba19b2856c1e10dce444c85650c1942229f409a8a5d03c20fac6f78827150a20f441d8831103a236451080af015a027c3e48e33114a23ec45b8fa30fda26fc84bceb112553e8e16e82e3091d38ce2bf85790dd104d66f78a1114fa20c441392e1023a38cc09a8c8e9c674b8408e8a1114fa37bc41e883b0dda027c4f286430c8229b45388bad1936425c17088db1c6649447e88b6c991f1bb405580a9013e023404589e5011e05340a992a901a60fcc85a8e2314c2087c8e98e9f06fa15f421984351f7d28466f7881d25c22364046808b011e323c09a8fa32182116c4178839060a2a14540848d25b207843c08a5d14c2047481992a914213e8e316863b0c6e29c452e8fa314d94306647813525c2288404f845311c2307435886bb011225dc26586230c3e297408284fd03c204ec536848d0912012c8c08d2785b60cea647d2e10c52)) (q (ReplayFast.packedGroup 6 0x298453e821f13ea2d5c534475b998204d454680af015a1f243e992b111450a4e149875b151133ee314862d077a4a84538475b8eb6330267bc0fb07312ef60828bde85272ef41498a6c99d71914308429385264042659c26107810a4e1498a85077a233446887c9083a32cc53080d514ba0fd405780ad015233ac1c882b505561e0c1218a7d18821bb4274871f096233d6321853e99d702ac06a8a5d07ea02a4321815499c70fd432280fb1d9532ce09a8a8d07d20ce46a34bbd85262a141de85d7119a1f245de8cab14c12ef68088bbd14e2035452e80ab01520fd46d44bbd81aa29741498a85026a2a3438a83bd119a1f245de8a6507ea01b40378815011a022c64d90130dda084453e803119fe11c25dec4c30c6e175c28d89358986035451089e519363fac92086f30de2013406d8ea0852724d453e8135151a2ef43bf8a6d015a02bc42788a50f92354c54086ef077a1c7c64d8721096229c4149860c926b04d45468d5315021bbc1de80d514ba02bc054893514da23343e4871f0e4212c4149853f0a8e13a43c5875514c236541268a6514d204749544935826a2a346a98a810dde1c541de88cd0f921c7c64d84b119ea29c23adc135151a1f746dc8a8481ab035453e86ed026a2a3404e808d00da1d6c5428cb3151224d439087c90fa62a0442487c119c634345324ce387d62ecc544493599662a2449a8cc098c719ec59e49358eb62a1409a8a8d126a212404e808d00da023c03787c90f821efc6318a6519c6159401082c899c702742b18daa98c71d6c6598a8907d61f9c3f481e1013e279410f84351d76318a662c489091e0c0c19d4c638912123c5b6830312e20cea49accb315122a0449a87d31b9124d66598a8915021f4c38a893501aa29f43768c62996724d43ad8a8501aa29f43768135151a1c541de8d5311ee23343e48c638e3e12c467a4935877a29c4317875b150a04d45468c6301aa29f437683eb1aa62a0468080af015232cc5368cc517561c7c14984b1097a151c29f878b09d229843aa8a2d042a0a0467b8934998b04d46478a8c996729c43ad8a85026a2a3463180d514fa1bb464d8c8f8f9234a2631ca8914e21a2c317875b150a03540948135151a027404f89e5011e329c5408849195e1f243f487e70f7e2cf435892c116da266c922850925b6191c30f475b8eb62a246d88135151a1d6c544808d0116023c33a867b1f061b146ef495f8dce207435888ec8eb70fac06a8a7d077a1bb44af875b03c232cc977874f0486323c3e488d5083a123c2448339089611345308a6906be318a647c0d514fa1bb4647871e9967257c06a8a7d0c761c541de88730dda02b405481e123e22eac38f82110962323c3aa82430c2a1834069813d0c7e0a043c68cb2991f078431d92108eb70ef4046808b011e42d4647875b03c247c23adc08f011a022c85a895f01aa29f431d83bd10e61bb46ca8bab0e3e2984108875b0eaa0784908475b8962035438a83bd015a02a4121875b055d323e4af85f101aa29f431d86ed1442027c4f292ef0e9e3fcc6478d9517561c7c43e887f25aa088424985d70b9e0c04263897b1306256c5b2892b00d2095c0858cea991f035453e863b1fe61bb43a792ef077a288404f89e50f921f8446a841d22de078469890d51dca16a40db91831bca33ac4a283a30225257e046808b011e29c44af881d198a42d464787c919c5323e06a8a7d25de1bb464d887d10fe173c1808c8e99c718ec1de8d4501c2315438e837c998b035453e863b12be20747f986ed0e9e4bbc53883bd013e27941b58cc50f921f8446a841d03c234c486a9247091e460c43d868d0dd1331606a8a7d0dda1d3c9778a711756326c38f887d10fe4b5425e85cf05b209fc656c22312a231864c284f092bf29c406a8a7d0c7604d4546871510e61bb4094809d015e02a4046808b011e257c6308a65198a338c5d5871f042212c42a0853f0f1e37a46ab8dad19f63c7445a83ef16c20d8c7a1856324c23e0c3588cac9b5b107446391ef11dd355e04e808d00da1f04686cf1d0591338e38a887301aa04a404e80af0152023403687c90f962a043e087bf0592111c923801d06c207fc2a0844d1c9e1e3c1f78a68998b035453e863b0e2a21cc376809d015a02a4046806d14da1e346628c9b175a175c2618a810f9208447fb87c114c2414c1574c6194e2035453e863b0dda288404f89e501c2004c6308a6d1936130c31987df0fc23432630c0d514fa18ec538895f0a1231846ca8dac98c3142453880d50c761c54439809d015e02a43e487cb15021efc22385410f1e09f46d6495f94e2035453e8135151a0ef4376809d011a022c047806f09d21d543a7830f1052207c5408c610a1213d44af90b5191e1f243e091810f7d323e06a8a7d0c7603840098a21013e27946ca8bab04424174831891903ae355a630ca7d0dda02740478a6d25b6446464d495f813a1d8e27a8daa81ab04a46718a6d01aa257c5328c8f0f061dfc3b184fd150a318404e80af01521ddc29f8de9011a362c1fd8273003a081c0fe8e4e9b170d7c5bd4d879d5a17ea630ca850e2a01bc25884e5088e330c6c38a808ec71d8c3b08c60991f338c5368135151a02bc0548c8f109e21645428a811bd24304661495f826a2a344af885901aa29c46718a6d07ca323c3c18a61043e0d3c6bc4c8f813a) (ReplayFast.packedGroup 6 0x47ac452437f80de36a41bf8a8d077a34a21bfc06f1b520a4404e808d0116023c1de8c711bde1ac435a881d1f0619a433692d91bd901be037892d14ca0dfc399892f91fa23321bfc637150a2a246b38a8119821f943f1892d151a29942eb809d06fe20743e092dd172e35721bfca89150a33043f287e3125a2a342eb82910962027c4f288df08b647dc6ae86912306144a037c06f06fe2a02037c08d05222994037850909be1294010809d00da33f2496ca6506fe2a044968a7d150a18dc2eb82910962142406a8a79013a288404f808d0116023c497802103d21ca41a58b6117b2082c10090b514d21f0439f83df103a113420f879310fa27d413e82e1044a300c289900912a613b45a0492f94ca0dfc54082910a120274046806d00de24bc26f84a519fb0b243e2492f8522035453c809d09aa22d44d38a6506fe2a04496808f0a120a44629809d011a01b403780cd05921f145ef8564925b0274046806d10b21f044978b7a86ff29945428d67151233f45428a651b921f3c3e8863701aa29e42eb829109620274046808b011e10741bf8a7d1b7229843be873f232a084485a89f514d209a449685129b73288404f89e50672464c1f4848f104a208c66dc1d919b50dfe31b80d514f2175c14884b1013a01b4035881f0dea464c28d875104860dfc26a88b516c2110a1bfca610c6e107414884b1013a02b4054809f011a022c4f2808f14e222d46dc834b05560f2c1bf90b518aa400c90a4dc9950a175c6e48b8b14f937265428d67151229941de88d50bae035453c809d1b721cfc655921294cb2a142eb82910962035453c809d143a1cd4540863714ca207440f85131d1629f26b3c7cd1981355e362866894cb1f246d48d1b15090e066f6866885230e0406a8a79013a1cf43e48da9150a299453e82911be63e64530429194ca29f404e80d514f20e0439e8da9150a175c3e4874104220ef405580a9011a022c04790b510fa20743b787710a0607f44d38fbd116a30fc148834b019a0324534814b0c2a0f3c52e8d7914e1299604e80d514f20e0439e8da9150a175c50e8a810f922e2a50ec0d514f21f243fc92228703035453c809d1aae2a143c3877914c236a41c083cb07c60fb41eb8a6514ba29a41af811d1b5a1d0c0fe92968703355c5428da901aa29e43bc8a7d0f0e298404e808d1ace29943a1823104ea28746d68a69049a02741c081051c8a0ea21c0c0d514f202746d48743015602a445a83890702052a6d6c35f023a0fc41e24a1d81aa29e404e8da90e86084452e804b0512093450e4d679aae2a146d480d514f21e1c1b580d514f202743a18d670e512e065c086149b53035453c87c91006488a6abc6370bae21cc1de8d570f9236b454688fd119a2a243f187e51b5136b66ab87c9077a035453c809d1b5a23543a18db9813a01b403588b5070a110a6d6c5d70c6e355c43983bd151223fc3e687e3150236b46d086e70d1607845388fcb14b936b61de809d011a022c04786b111da23c440e844b110636b47c186690ac636ac85a83df086a49d26d6c67b0d661adc37481df23c136a61de809d011a022c0478d5d0d621ad46ee8f829abb46ac510809f13ca397437388dd16da344c6ae4d578bae330443e88851512035453c881d077a01b4035833914c21df453e881f15021fe48668d570885368e2128a489aa7035453c80ad015208ac10382ae9a8f0d3c5e44d0d8d723122681c0fb19f70fd41cb4c35813a36aa5cbc08d0116023c35886b5077a4a9249ac45924ad04d6103827281ab04d4534893501aa297405580a92352023c046808b172e42d41ef809d01a622d41a58da2972f04d450eca690eb702745ff4135889a04d2149c1ff047904d650e8a6107aa24d406a8a5d015602a4046808b011e04d485a834d043e0e9c6f08378826b04d454682930eb60f5447b8a85143a298419c8487083a123467389350e2a0ef406a8a5d1442027c0368cfb1e1a235406980fb0f9229c46558d510b421b7c2fe88af0bd23dda50ec75b07aa24d41de80d514ba02b405580a9089a0d541d283a70486041415982ab029608440698ccb14ca03ec1c888d514e21f249208bab143a29b249ac135151a0a4c3ad88f7150a0ef406a8a5d015a02ac054808d0116023c1e58b9714d20d5422683a5074e090c0828c3514c20fd485a8ccb083e3384108821906ee43540ef82af01a602cc0a68d031db224d45364d03852604d4546875b11ee035452e871514e2039c32289370f1a256c3a38258986b29a41e58a21013e2794524833904921074210842319ce23547ac8d02972f03547168a5c96af30d429f49358c5a0a4c09a8a8d0eb623dc54280d5013e279426185d70a3624d480e804c8eb70a4c3ad887311fd1d6e5ab8a8515120a4c06a8a5d19f6027466087d315021d6c78c87e70fd2222c4498715172e304433a868b1a1a29c46759022972f035452e8a21013e023404589e5011e034c07d80ed14e21a2c96085fd245a32dc7e98b971f05343633a868b14e233fe07d861496af2a24046808b011e42d4542875b19820f7c21a87d316ae33fc10f8a610f1629b438e87e70fd2035404f89e5117e3aec4938b6d12ee2464662804d20b133fe3f387e901aa027c4f28ebf06ea0df445f891306a61a2c49e80e696af0a4c54283df1116035452e809d0c5218dc536878b20be))) (q (q (ReplayFast.packedGroup 6 0x165430a525f80d608dc8ca87410b264a3a927c459164d491e45683a89dfb0f5477e5245a4d20e5c91dc2f52447067c224521385f20bdc1cd50a780d623bc4768c3d039a11b4853521180d62d543e051f18c3e189c3218126a3df01ac03e8b750aae19a2852c06b00364292546c06b078a1dcc5468770a3c316ec8d4c67317be19a48cec1931b01462e3119181818a049a8bbc4ed0b9614628bac8b30ee63c448b9c32504e5458634c8670a27f01ac00b801b02ed44663e287bf06420b22858c7bf21621f0a876c9391285430603588491e8e1f0c47790b18e2242b618f82c8a12701ac34f86a1232e3b0282ec06b24fe233282cc06b09b6422439e874114b2165417b807ca0a716dc2548564a09f059c3364bcf8f062f3a80ec22b1e91404643288f49b03070c6c05009839a3eb27ffc7790ee138be3188e2e9ff31bbc68887d3194e20e4390927b03120b7c7ebcb6d0d762d02202c4050cb53f4627c861e9f7b20c45644fb581de045c0a74fad838a19b27acc42524653d1633b8ac09e5b173c43e4f2b92b62542792c46f08da42d2784c24d04a6088a77fc437066e121a2e9c5d30982144a77ec42506aa3044660911d18521054209857f02fa1f3465b90d503e643b277cd24501c93b6642a88ec9d7f0adc17d4ead867e2292750c24325dd3a2e09080909c8f16bc85c4e2d90ba21844268ac7159e37ee8bf8aca9bf30b9c1a24de983b243e26f0c12102d603426efc2710ee137761aa8abc9b93161c2b34db99dfe2aa26d5c1c908e136a63398669032605b26d1c0770d5d3606065816c9acf01ac4788a8d11d9357655e8a9107a70f4c22690b69aa732845624cfd95d218ae261862b1bf532e6035801722cd315618f87c6986f2b2c9278ac696bf179c10c8b5e986b16bc2c185e29863111c33986690326300e2c886ae97b3046c3114bd384ca0f020a8c1e303ca06540298150970311b45c04b978d9a217c4764b8190c223ba5b0c32710d52cde03580190036005c4f04a8d83922e62544c32500d92a16092862280db01ac0364a8180d61b3c7ae8019002e49e40228043079129f61aa925e94f309f47d6400586d60012538c7971e5521a63eb919c90cf0d9c77c46ab90ce026c43446a78d4e01e43554a6d84fa0cba534c63518a900960158024825b00ac096400591b20012530c03d1e4929764598efc9443282c6fc4a1d8dde4a6a506c3db1f6927964029160934f18ac7e847638b823d123adc85324f911ee053847a8e6700fc8ba426d8e1a09b2394c49523150ef616b909284bb0c7482941ff8b6e4b6a06ac72f255502b61059172815707fc50640a9819645da04fc5430b62151a04ec06b0032005c00d89c0811f0974045408d80d6218c5d1806f0ee5022e035801700360064776406f80d630da036c0191ffd01ae3ad806f14da035453c809d015a1e243c2877b14c23d9c5428a7d067228740358a69049a0a1c10887430962136c29a8a2080d7035453c806f14da02b43c28a850f12298419c808f011a022c3ad90b500d6297420f8a4080d7035453c806f14da02b43c28a850ef629f43c48a6106721d6c7b38a1d013a02ac054806d00d60ef408e864314e2053431680d30206027c00e84b1047708ec3a140ad811e0234045875b216a0f7c056834b0e5102b6047808d01161d6c85a80ad06ea023c046808b0eb6107c85a40af8d1a17f2056c0d514f201bc536809d04221d0405684cf197102b60378a6d015e1ccc538864301591cce047808d01161d6c85a8a69079a0d343b18a8900de29b406a8a79013a136c3998b810e8102b63ad83f914ba023c046808b216a29a41e680af0c520d3406a8a79013a02b405480e11af208443a082b50962027c53040af80de29b405780a90a8a13f406a8a7900de29b45e980af0152151c2588a2114d2023c046808b0eb642d41e684cf069a02b4055806b13ca0fe44d3814d01a6040c1bc801d04224aca4d3c09d022e269c6a988b49443023c046808b0eb642d453483cd14e218b453083f7013e4a8c618476399821f243b190b314e1279606a8a7900de29b43c480ad0152023415992df04f51d8e0378a6d01aa29e404e8c46813f023c046808b0eb642d4510809f13ca17fc30188af0d121a347eb8378877b0ef40378a6d01aa43fc53c475b81aa29e40378a6d0eb629a41de8a8d15121d8c3c487850ef629845428a7d06722874540476380de29b404e80af01522cdc3b18540966f01bc53680d514f2133c61a4a8d81aa29e40378a6d013a33043e48a8d0e7a133c6d54a8d8eb629a406a8a7900de29b43c4878514c2368c5424a8191aa10745244a65a27e1d0a50ec7c9143a2cdc43f492d803a08c4727429181a6180a037c06f1b52035453c809d015e02b445a834b125a228c3c3877914c229f41f4829114d20dfe1268e468523035453c837f1512027414888b5011a022c0478bff17b242d426a900f14e124b6496809d0a120a4445a834b077a01bc6d480d514f20234045808f103a213c6c0884914fa314c3a88ded1162299444588e50e7e189c3348201019a3e0c4d385e509aa29c2532c37f151224b40378da901aa29e404e80af015a0234045808f11521e1c53083e9049a29a45ff8a65216a3c2421a827f1ad929961bf8a89013a0234045808f17fe23c485a92bd194124b61bf806f1b5202bc0568a8d11f6) (ReplayFast.packedGroup 6 0x22d29e8cb251642352458953cf87260e641fa8100a79b1bbc39153cb95a22b7456d8e5115b14f269e293c71e162d229e3cb251642330c58953c595962b246618ac4a787288c8a5925c9e3f3c7c4de53c180fa156c7a353bf88be11845a053bd83ae1b8c0da813aa777092c9dcc8350ea14d3600c934ca76f130c6808b5f975a2ddc3018b5f0bf5202e21f880aa76b369c6f68670a7674c5c1cc53b18d3641cc46687f9181606440cd93af9b4e19c46f68614a75b212c4268cb8a757229444f831505ce1e1c1a253a98f0e497a9d3c6cd0d9e49e29d2c8b506c20d8c02353a391660e5a9acc70104c64d629d0c7010ede1ddc3be8272a73f0d8c1b093649c0b21f47028512a73b1904950539b8c824e2c07d86110b2239648cb939984660e6a9cbc61f0c46141408d8cb8a42b077c0f092149bd337a424653958eee1dd43808794a727045c31353918fba33029c7c7010efa1dc27c5c15d1f154e361f48fb8a71703ec90d532989fa4ca29c4c19102dd4e1e2238540a4ef1b3c93b5385968e2f5436786cd19714a0e3bf9282a7031ddc9958bdea6bf23dc97d52778d9a01b2047c701011d44ae08a83fca14f231c0d04f2386ce0d944654edb95463c8c5924a81a2561b3c3668edb11d223947928a811166022a792c6cf0d9a3c9413890a711660d949b28776a14f09c41e4935f0c3a09b2792c367002e09c46674edba2561b343678edb02460d9c00b846d24ed3b6e89586cd0d9e4e0447790a708da3c949bc8edb01161c049c1cf6313794e0689586c50d9a1b3c358881d10ca213c42c88eb17462a247ae8a811db642d48528023116627643b99145137a1dec4eb8da10bae19d477a887d166e459e3e488cca2574e048b388ed109e44aa9c0c01d258a4e04236846f26794e06962836711ea1db46675167a2ce23d49b18e6326ca189a8b3c46d08de239c76d933d22ce02543859371077e1dda8b3d167256544ae61e88f126f23d9c225846d08de3c9476d8017137244ac011537f86ca02424fec85713f93f4631f8fd0a6fb078421a8b4b19894dee13283c8a6f311b4237801aa6ef184c52c80fea6eb047450283f31eba09941e353738f0613dc5a7536987e64da29b0d2c50d9e4d829b8c01b09fe4c829b7d04b15394db631a9154a6d711bc08f83c8a57b218c95e4a158f0609a427e8d3f169e1dd49af936314294da62378119078d48664279218a6cf1f345a453658a06011a9b1c12526454d8696286cd002d4d7e8e683c9199e4c8c9958fe900854d7631a86311529473623791cca6b72a243b94b398e022ce29acc77d0ee54d5e5ea935582464caa9a9cb470c7e16cc7895351863222929a7c7cb1aa126be3148abb162a1ac45458a1b154a2bc40258f790da2191c0f090b7167a19242f8813d1f0e061c4d7534d802e006c4ee534ba44a0ccc146507583b641d29a4c85d10b632e29a3c85110a632e29a2c95512454d0e36781250eda189a9a0c56322314cfe1af83ef1ccd4cf62818505002e011a76dc26f0e1a00644318edaa6770d7c1f79314a5674acc045875d0c4d4ce6138903f0c4d4cde0598112a66b108c87c5333846e2aca998cc11082a19d481b532f85660ac41778346a65b217c47a4bd386be0fbc5e9532b8e1a1c2c0214e0b87da382a994c7830ee94c9e1188396a64b11b41e0532390c6219465c53219eba189a69dc62d1a754c7e0a5818d03c54c7658e8abb159e37cc58a531b909a0d044514f2b83d60c1c1698f2aa633081c10082aea62f0d8c1b089dca40b20e4902531584d20f12989c6810cbd4c4644d889305f54c3e2ad807c9e5709647958224a61b0fbc1af928ea6170fac1ea8a92a6130fac54f52fb992a4bec983c8cf119a1a8c8cb530584561d02981c33916f14c0620e92ff84520e4a97ec8d1119a4bee4049196a5f30ebc5b69270a2bf20b48af4efd889a3bf297bc44d08250b1e1638018a5eb114c209408f8ef6023a979c54b16dd4bc61c98d9d0731326646f8c1d19310ebe17183aea44b0b7c91252e787a20d5c12291eca5c3191430684d70c222cac1679285099a27548448ac501f212c40b8816d1e6202643348ded0e222d5416288d50f82107440e871103d2298c4f98def159e212442c8acb116a2b1c1b286ed157a1c8c1ea8a39089a088c244895703be3fcc49352df9096213400b52dda5ba1c3c38889b8a5bb1efc3e2832110964292942c0ef19d501ae0359284a51f01ac947529180d64a42008c06b0021465e0359196a2cf01ac8b34c0b80d6302a8cdc06b23353b060358ec0a31301ac8c44c8980d63222609c06b182511d60358474a0e701ac839503f80d640fa820c06b20813d2e0358f4a9f5701ac7d54f4780d63d1a00cc06b0031005e0358016803701ac00d4f5d80d63d7272cc06b1cb1204e03588129d8b01ac7624dc180d6370264ac06b192930b60358c2c96eb01ac5ba4ba380d62e8a5d3c06b174d0156035805480af01ac02b4b9980d62e6203ec06b00f92dce0358b7296ab01ac5aa52db8bce17a45a252d984422eac1718374a58f1dfc42892bd89f61dd2959c06b00da005c00d8019008e1dd26b7c3f31add4ac63f987c2a55701ac34e869900f94aa60cc8610a48b0fc407d924482b3248c0ac8de4a54b1bbc96352a385ea090294dc3f31f6d49fe1ee916ea4fb0bdc1cc527791de2a241e452618b26)) (q (ReplayFast.packedGroup 6 0x1644223909b18f24adc273801f0a6a26bc33994578d8a515c2395459877622d2a2bc8b507761892a2ac01f27ff26bc3394a01a80a22ec5c649af832607140b6466b94024ffc26a866b201226bc395940b28aa1d8c2259457002e5142a2bd3ff201226bc500872b0cd613543629455a81611dc7708043289f011c5ef53ff935e2804395940b0cd64ffc3b181cd002e006c358844b0d8a513a9ffc9af14021caca05866b1abe369c29a85211f5a3b84811c0430c413b8677080169b4f50f4a2a84de940326bc33593ff2012516450088cd28b623a423b4a01a8b219ac4d793ff2012516c500801f002e369c2e0941d27f2408a500c6b10cd626bc9ff90091402112ca2b84cd289d515e857867102da01e403b92ad22312806a2c89af20122d4c59b866b135e4ffc804945916a6006c00b89bd00de011c4f6809d0dda112c258945b11d623a4a1290230a6a006c00b87230e3e1f7401188a50f160cac4dc821f216a4a845005023a046515c270545b8cd219b4857941d27f1516633589af27fe0c9ca298b3f2046024c29a85210c2203145e0540f9bd62b3a9ffc44727fe514ca0786690ec6170495b945780f642c2a07c447281d515603d9118a8a70c9c7b090b0a8a3308c4ee544f91c2277248fc363123d51365908adf16361dac55c544b91c2316e62d8b28a893238495cd2b91651511e3be832ea5732c8c57f92b9164d5106436808aa87b161425284dea85f188ca17861ea87732e46298626a86f29e455c536791be316e5918b2726ce2b3a4d7d43b135e1caca1e847308ee026c6f68c5b11aa19c40c890ef02d9316ea1d943d08ee19ac23989af0e56316c26a90ef012550b617d807c98b75104a1e94370d6219aca1d847706320c9c04d8473135e509447d88a5285a316ca22cb211652352c592542d8a6a1484267942d0c49316e358943b08ee026c6f68319064611cc39c844b288a511c08e83c5069619c40ab8c5aa88f015c155832ea88b11cc1db944507e60cbaa22c3fd0c8e1df46298624a88350f44d7872b17fe11ca9f3c6b108e6112c6d6942511f62294a2183ef28824f9aa21c35f193e0f12a20c44b11c231768598afe93d731744f5543f96461f34593543d8d8a50daa1dc0991bda4ffa6b4c34f1ad105560a683b702a939465658ac7157e39445645439813611c2a1bc9af0e5619ac778c8b50cda19a40678ef0a81323ec452878c9de337b42528094935f3bc4804844b281223549da88cd283a0644881816d1b0214d400f80cf215e13843348e550d6223a423b847301360c8c3208bed078a0f2c47089af164550d61af83969f7b3ef4563542395c20f3c5675409a8463bc422584b127c25022a19c6c30036005c79e54318c46187c65c942f824613fc023542d8246024aa15cb49159550a65908831163536cea128db2a8471b14a11542787ea0e52a12c5310b161782a11cef128134ed40e2941d0cd216142529408a843005c0115407966e481e4ec920713794f261ea8ad29de3111c9ff93c9284211dc22393ff16a23bc4a03866ea843111c9ff844b096250849f08668a843111c5a8940f8ce23bc600d80171de213929e4c097088e19c49e4940f0a6a426c3128d81283f064446a540791d223329e4c4470cd619c433494072791507606393faa7930c8c19384b1279238345c68f0b0e3e506e6578af4a793025ca07909b09621ddc3c188b30e164adc049807b27fa031c11e83992791501e18c8327280e12c4452844b11d24f825c6cb1316422e345925419959a505e7b18ab8a81f138c273801f1de1501e298858b09cd4ff603c807b0891426e29084a309c53c1e11682fa8cd719ac84d900900320c7c193940f0e0e1ce43e093fd1bda4ed43348f0702ae064446a806f00320c7c383820f064e185c136836506c20d2c22586c50d62501c3c38c5b27db2ca49f68b1a98b7238462d8acea82b18ec55253fd803a4ff49da54059e1650145895413917a50462158ac4a81f503c388940aa81f025c84d8021003a4ed40b693fb00f250269fc84e0a80b2c843e58b24a8032c545918cc3164d426e010801d28021cac272844700f2426c33454018cd650042908535280a1ce43bd8789281237b4a058019039a502c00c81c90c4150361a78f6706ee4dbca0680e115a62dfc556540d951e2dfc549540b864e0c7c3e05409889619a435881cd003201bc18f820f06960d841b286c5280f238455d8acf07c62aec58e8b7f15c1501601084e5088e01e478354038c5a2bfaa00c02109be01e42c28f079e0e4ffe0e681c50cdd3c1e00e8f06a7ab11bc23680188cd719ac9ea8535013200746d393fd8c224fee0c7816ca7ab4f549fd80990136437c23c53fb8132008400e84e100f205b46d353d58cd6026400e86c90cd2369c2aa85b702da063c9ea93f98a6a18429fbc34f18b54f5601084e10e0e4f5430853f58eee081c45a53d597be22d43208365192519ae010866b0aaa16dc2dc93d509bd4dbe9b78ac6a7e72b2c8258aa0a7e32be437a8af6a7df207c37a8d768cd71b0c04c866aa7db2f9c592466b80420074335816d00f2137c9f5c53527d3148430f53e7964a2ae49818aa2a7cb1a2c57a53e38d9219ba9f0c6b127bf2384797cf2f16514f76587883116194f6e59493d715fd4f663918b149c1b383458786f516194f5e34585faa7ab14d430f53d38e1a) (q (ReplayFast.packedGroup 6 0x26e4a6794bd884a0fa422992749b67402c45282e705de0cfc17887c10f8622cc2b08399299509de6ab940704ee521c3c5807900f61614a4f8671212a3cc400e92df0f860b2404d83411b6552e60b3816b296f52f403e512b87920f04895804284ef501ca6085210a6a09dc84a84470c221b1c336818f1b02188213bd4b7280e53043bf8277103a213496f884b0032429404e927925c626f213bd40729821dfc6ab94b7292a14d423c94d109ae1844a2d94c30d621584a6394c90e221ef4a5c8f6504ee01f419f8328a9a312c4272844700f219a433887bf1e621ac437580b118e23132a5bd4072982148429a94b72989533e42694cd98e24d32a64c7c1298e0b1ca6482c329973d9459b54c980fa0b240798092a98f03f407a807d201631c44ee54c58c4a22d409187110085530e33494b10ce153068578791108e35c2a5ac25d07913d9600b90a5296a42d26dccddd1eca34146dc54bf8cda516c59580c7297b402c04854bba83a0e62a5cc07909ca184407e80f31ece37741bfc9c113720dfc50c54b786be0d941b389d513c226e4a5acc7d137952ce6c083c8a95b113456f4ddd869e3772a03d407293651a4a5685350a4252ca626ca8b1436295c58a8b1d15762b8457f8355049a0f5c45887230bce313497783a5042a33742d593bea967526ca5793b5220652c60e3941ca95f526ca5454ada80e526ca3486b11aae11e485784e10ce201e446a81571e62360420e8e55018e033ca558c7115c20d547ab54ab8ebe1e441f79483052a0f1a3afc8b50ebe0f22a03d4071aae4f7e35884b127be52aa53ac6c30d8e18944338cb914ea3cf29efc45327bd52ae2588f2ea9531394223867100f2360431254a79e5e52969ef94972947118c56f549788c6525aa50cb1b164233a456f549795ae2b6c7a98f26a8d319a4a498446a80f30c4a4f877f0f16501ca4b9494a80f527c61885311aae23ec2588f2f280e51a4a49549fa15e13842c88668a8d3182c955845328d1527610f8acca9371a6c63c52078d921b2c9035499802e05b2a4bcd832925525655c8adf07ae1134a3354938cd2516ca48c0991bd9355e6ab948f8a6a1484a185407a8c60d941b380930122501a6abd0af09c216446ab548da91a209c4108b16a91b2c644188b1ea9170c7c18c82faa9132b5c1e78ac49b872c545938dc31651521e3c3878b09c151760e6945ca8e72f1c3ec946d90722882a35c8b30e2251aa9d6ccb9275a15843e14ed18d92217c76854579c1a2802a19c8490f8150c6362861ea7db072465c53e991fa41ca76fcadb0f9a2b724e7c8fd00211d8e40f8d508cd71b149f444798cd6273c395847928163b7c01093e70ec6073400d4edf8cd6492423c89cf0e56502c9f692ab2862073476f9432a7db19ac9f68479139e1caca058c7f0ef61e149f486630f7e170443752498c0a4922a18d3ed08f2273c395866b27d2182c30292ab08e6502ca398edf28614fb623c89cf0e5619ac9f694498cc623ac3df53ff916a3c741b18090a7db11e44e7872b281619ac45a93e727d2181495586230392033476f8042a7cf007c2b193fe88f3521c4e793ed099e11e40e6866b0d621ce433a844b0d86006ca12831f06324f9c5ba82fb11924d444708af11b422c9a9f3c479290e273c9f684d50d62112c9f3832f0f0e51229f3c9cf27da135423c81cd0d86006c18c832700de521c39c93e6a7db521ca44866b28ae1a6c30589cf09b611e439c867508961b0ca12946d0f264fb4239546d839a51b2a44c9cf0ef2521c23c81cd0e561b0c0379441064e1ddc9d29446a90f1b1423c545788f219ac4e7872b18fe49242909456a90b0d841b18f3ca9032bfc0028ac0a8bf2be4a2f8afea8ff3284a3dcacb193a2b22a2ac39907260fc4080447988f21294a2a866aa8bf2f1c57b5163833a067c1cc4479939e19aca3d945f28fe1a6c302860b09b61ce433a844b29021e4c9f69163013211e29f6d3ed29070fbca1a548188e61df43958bff065d51fea2f866b28f6273c3bc869b09b6181430f947d8a0e02642d8946ca8bf19ac4e7872b28f6517c39c92ab0d361a74a2e847101360c7c18c8ded05f619cc2228e0302d9517e236945ea8f719ac9f4cc7f24924fa2a3cc20f01254fb69f69367194230daa3bc3f1286951d664e89d8a8bf517ca3188b4a8e7438ca384edf858a00643888edea8e307240e2809106ce0342a30d46128df2b348258aa2a8c31094a30546b81a20242a33cadf1636409c55c53e18b2251aa4e7c9cf0cd616448a39467039a198c3619453003632e42728bc109c1426ea0288bb278d273e258844b139e19ac84d869b27c2519aa36c47711f64d461939350a8d742bca2a84e0a8d3300445282ef05e20d0c1cc832ea8cf19ac84d8591228e181430f4479813611e2a32cd810ce5273e36289cea40f2cdc00d8019002e481a95bc6eb0eee38324e7c66b139e007c25293fe939f426ca2e866b25561a6c302860b0d3a16442708539256e273ca2f546386ca0d9c04a49cf8cea112c23881e3139e0554a318d8f10c616ec6b293fea8c71dfc42a871311da0834101889b05f61074a30c8bf1b3e2a8aa2fd45d1bda005c9ff545d813207146f68672939f112c23781e3116a05541b28367139e27842128d9ea56f19ac84d869b0d3a026c04b83271bda19cc0b688ed1b2e1dfc47f509b8cd6) (ReplayFast.packedGroup 6 0x4d326d3c2770e564dfc45a466fa7561f02290c27707661e14395943d1b4e1efc3e2884b212a0b1a1d9c2770e561ce41c08e91076614843be8ed30ef6512c197947925e1199ea5c81670f7650b2290c38107663a4413b87390e5614843c9866f09ba3b7433351d7831a38c2797c42b169a2af2333d2cb0a0e3cbc45a947923ae032406680170cce31440f251d786d252a410582070a620c6c17d940d00fa19047d0c0f90c213cbe28392cb0cda507430886410152189a76ec561246129d61aa83d71f41275678f88dc8a4314842b08edc8a430e0413b84d907661e249658e910e721cac197947907260e641fd80f701da01f4a5482c31e5d0ece1d9838104ee1cac3be8e2713a90ece2908e91070209dc39c872b08f21e4c33784dd0766182453a943b296e15848eb54b78d62533432081e50ccd50ee04c809726fe07040e581c710de03440d094b694eb19b4334856103fe533ca1d92c5116a0d9404943b38c22530c2b081ff29ee19b43128a7507665312a7cc3df159d53dea67941ca9eb0f7c60f46679ec2199c0d0807d05860cf417d54f386be0fbc1c94521870209dc29a85210f120cbc1af94c4a89750f484a944a8cdf50f426f8da70f7e1f147b08079003a19bc04c886ea8f30d841b193ff28f13a462228e9104ee1cac45a836106c64ffc04a9478a9d73bf45705479812652a2965c099299e3d26363866c93ab22d4822836506ce00144ea4f2f8f822a24a3c886e9d2309dc2228e27088a0d7c9fe838104ee1ce43958e9109be1e4ca4194c3033603d42b0844905d63d249654e91888a0d7c29a852129890e0613b872b1e5e2354748838129d653c60c894ef9c6222d2a76cb1917922c7aa75c66d0ce21b246f64e918d8a3a42a74c41929cf104ca72c1af02c53a465a982771e5e235420e8d290e5611e43368e890cd206442c28d8100fa465ca579499037622d41a5937f1d22535aa06c05707f20aaa748c5350a72136c3c48e91249a0534a068eed220e452c5498a49151d538e44182dd10f9538654b8fb11559537e20c841506120afaa6dc16700f9535e2838bde87031b2c04c8380a97f005c0b494af00f952a600c8b3724f2008c4bc89a51df93cbe797847917e723fc5f94f2f9e5e212423c8e789e5f11e4797549b87ee052a1bfc3cb06960fdc1b0837ea91f01dc0b480930591512ea1e8da71ec200628b0d3450445441e2268adc9ddb11345694c798bfe061c2fd44e586722ac2271c08b04da3bb213bc4e3293609dc46688fd09c6526c2729095088e42bc29a910301a602646f6855b11aa107429c91970d9619b4a5f81bb038623e43dc92e102a622d41e5834b06ed1396271949b04ee13943c685350a4231e4466945b0d8a23f2798c0c500851396883827709ca45843ca85350a423cc2966c3fb14a1441e88384e3293609dc497510789c6526c36294688cdf05b416385c10cdd3d863df83210f89355e5a68ad689c7535c363827709c6512c8b0878d29ae523c6ab4f1f9b86209c716cc7715b9370e63b8ad89aaf45843618f1f0a6a148463c84d70d6212c46ab86112556198c1618f610f8a207437588dd1b85355e3618f1f1c5a355c8834f1f802e3c7a883c6b105861f0440e88dd162a441c6e14f1f966e027400c8f1f26993d2616194db012538b66ab807d01f203f40798e2c9aaf1c446ab4e2d81a63d240498e2d06ca46043124e2da98a37747164f4980324b32716c0930a623d24108930b06f22b347168ac498f331e4a5454dd90c23d82a6dc25f041d536600b8b37013a00644de80230fba2842a6bc27709c6512c8b093eb0f195356113820ea9a737bc59454d183c6477aa67c09710de52e2a64d4a317cd523e13b84e328964584a47878ca983328456554af90c20b0c3e0549382d602429bfc36726fd45863c18ed30e12139485784e1293e1efc8b0807910ba071ca4c544b89c609dc3ca878f0a6a14842728f318e123b4c30f8bd50d8e32e49a487c10eee0b0c12e44e58e123b4c63c84e5088e01ec3e29095058e4462797c6c50ebd36e6a0293c70e3e504a5c6c86504ce1dda3afc8f5295619a2271c27708f212c47988db9171a12c42719493276a52bc35881c70a6a1824270878d00f23604718875f28963cbaa4bc2330725512e9e394c1292e512aa60d3fd294b0e541508398a8af1ac4a009207a91a23725c6c4b1171a36e633a859109c21e0ca2b4b8d89c612c4a498db90a6a481c3c68865140323fc47744e3a80a12c427187831c1a28045c6871f27c93cc613b84b10f2a14d42908f31065e3cbc3c793d30c3e189479e86b1024652929e9c36127a552bea4993b529621842a55c5bb1bd9501e17583989e6309dca4787949b73524c9da86110d96507213bc479280e09dca4d8d291b72521c3c580790b0a527c33894c3212a235435881571e62032c718841d1caa4b7ca5587c3056e31c45708355089a10426dcd4072982148429a827729364b5c46a888b295e135c88191970336110c8058d569b6710ac20c4d578c4a031479e45318e220b1c3e042779aae501c13b859118f2182c95584e1290e14c43bf8db31b7253243dc93ff065d5326a63809102d619cc0e5832f06c60342a63c711058a1f126dccdb311f652e480588a501220b9c17782f10f8222cca358399020a047c6dc94949b6723ec6d9884d25be212c00c89dd13c2))))) (q (q (q (ReplayFast.packedGroup 6 0x2bbcaa5cd1b16495526a4688deaa8f5284594554591765132aa1d2ab0cd955065a48aceaa532bbc3458ae2a89f32e4a274b51aa522d42a9fc6c513f13b663648ed8aa7b28f43e0553b846a2dd4497486f8ac612bc3df85bf10dd54e69558614aa6f3cc430955218e0e1c14a905535964236bc5924bbb966e27842ae8bba993b1f3464e87ad195319d4654553384ee1d0aa98c4f5095d54be313811b0c8d54b60ff86269fdb006c65c8feca4a715849295525a58a5492820c57b208154ae28586e8aa53157404a55278aba006a6d1c07b1b4554463169510a8ab458ca2a5523aa462bfaa92d51d0c4d548e8078aceaa4354740238626aa3f3d9c46f8fbd2a3e2f1c53d8a471416307c58d551f94fe292c5078c1f164151ce6899472aa3b1c143838042a7bf328456747398e7209d2601c41f0831139e8cb945484ef4f7c13b84a518061a8427386731b02128c3135519882a526e2299048a84b0164a4d4c0384ee1294273867327be064ca128c02aa13175c5715507955a0934569550390922cfaa7ec6f50ea950969ef860509ce1644a1291470c3d529e31b8aeaa8af5424a7e542589aa09da811c0472045313617587c48e572aac5748a3915a1139ea8c86c527be547413b951709ce129c25186b10cea12c439594570d62500479b88dd103a397a395c4cf189a1df43954ead8642540a626cc4d240e36845784c4da40e2c9a39cc31d2a0d139ea8c8ead27be09dca5384a30b2219d439c84e70a6a1dfc3c58e0d0d6212c463886b115fe500c2fd8b3d0bd22a9459d8c4c8e731ac46388ead0ef254743c3873927be2dd413b95170d62164433a8abb163a0cbc59e8011232e2a94988831d147236b45704eada7be54745ba82770d921b2c47b94250036215c756551d8d8a4f7c358867518e2304459454a7a7be1a6c302827709aa5464251867528621ac425894a70c4a0474a8dcc11167a2a8aa8cc277094e4f7c3318f612a2f1b0c363801aaa2b170443655138d162b4a9efc277094a4f7c33454bb99de52ea9efc277094a007c9ef8671212a33bc46a55118c6e2b8a9efc6c504ee12942538edd27be13543588c712a1f3174594550d9582087c556550b95922be48aa8a9eaa13237447088312989541e18b82faaa0b2384a7e8d4b249d540e18e8776aa0309941944b3187aa2cc2a7fc5b30b822292a7ecc7715b53b7684a8edd1ec2006aa7dc25f065153de5598831156953c613083c10542083aa75c45915b5534e02380430c4d533e5878ac9156a2b6c10f89f4a93b527455c507fa0fe3792a66cb2510422ca2927d24f15b9531622c8ad8a96f11e457d4d3d963e34f455a54a98d162be2a3cd09716dd51b6591943f0ec54f0642493c090df1efc7b0886ea8a33cc494b544b904e1d5aa20caa71aee2af29dad4c3276a37b4924c0992839491658e8abb14722b82791cb0d15663d8c56349cf84062942335c44d15b111e63458b2484f31a2c58d427784ee09e423c869b18fe1e243c2866b0e57273c197466b84f211e434d866a88f311e413b8f2304f24924395877d065e521445a447988f209e49248f2328621d8473c4f239e4609e492482770e7251043c2878718fe182c1978675290a0e641cb841d079622fc5949495248a34b455154419e4609e433a8c1128772ca458d942d964a4f2e4138deea24f2074a694f2388f209e492482770cd6136c1d9437f86c60dfa1d9d4311cf216fc2834381812252a213cc38104ee09e446688d5076613748cb88fd1d231e1c19743b387661caca1e8e909de3114ca2f4e918ce24254a7846678cce3a42712cf231169199e0028aa708a64e3222fc2b71c490ece3c288fc84f30e0413b827907661e143bc87871de2199c258845f065e4e748938f151eaa2c6c58b8ad915d22acc54e846306aa44848658ff7169a11ac60e85d128d9449e258845f1b87435c53a445f9516286c52b8b29163a2aec5788ae1065e4e741eb8637049a0d545528b7f0096382c230845f22ee0a2c28d8b4122420b642e88b6c8ccf3bc413b83b30f0e1de43c2827907021ce4333943d120a370c6e98a75956a29d456d466789620cbc98b86669de30e0413b83b30f0e0cbc77882769e930fa455c4ef18e562ffa337cb21156a449c54f466796522bfc316868b0c06369445f43b3876609e41c082770cce19bc7788f48a59716f42834ef18e721cac778877d24623022778cc09065e4e741fd8c710d623bc41cb860923153d263378f48a5732d245634f49a5723d2496553ab9d522b72965d43d0cd148c6a4694a111be11649e54ef186c23bc2820c5771fed3d263588f369b4b1074069839898132a2c50d8b2729d62ca2337c77b0f1219bca468c0927d519be5938b23163a2aec9f78ae08ccf0ecc13c838104ee1cac23c86670cde1e4c6d28d21208a0d941b38ef108a65142337c72b08f219bc6d2c1231b4a010a337c66f20825104a3183c88ccf1dec33393ea9d2300145654da78196010a337ce6304e2024c1b383c88ccf1ac49038520876709e41d94521965250fc66043b3813237b484a427984f209dc3958edd07023a441d942799b4e09dc39585211dba13741c083b30e7250943c38779012e09e484a88fb0cde22343dd8f4902d6199c048844506c2083a6d3c2770e563b741c083b31b4e3a46a128e9111f619ba769c1690cd93a4640e884d1bde) (ReplayFast.packedGroup 6 0x282c5238a7b204e20dc7fe88e108ba3e54071843306f93ff641b88390d763ff2813c8dd11be06dc22d86b91ffb282c5238a7b144241b41a890029f9b25f42634c0991ba30243a74ec391ba1d3c7f088df0b5206dc8364dc390763f326dec4532a3d32a646e8c0989d21ac431f861e94eb329c6548b9a90df041409d4461a6ba2a5c31e8ae2853f4c349fe94f283b70fa41f58a8e83670a7c0ed873503661c0c3fc87430422139c6658ace836706cc0ed84610ccf199c605844127d11ce607a861488c30a7c39c878915e209f458e8b230dea06cc5938a5714362a2c56794f91b5e2da427584ed19963dec1a7841f03d60ddc86a80b919ba25745a0825708c2302239cc29f03662c9c58e8b23103e2aec19c832f1d8606cc0ed8667a7d2465c34f892e83670a7c0ed87350f0e200c197886f0365139e6de8dc283672c743c38abb07d21e14578863714722b8419788030e6a2c8c37a93bb09ce23548cb856b28a2107452b8a1b15160fc41c68aa50c2a012c0f08a4115fe45dc83a848902760ccc0d944e786be200c3c3869f16ea1a8434d91970472202c27393110732007400f82cd1e621ce418f83c8853f1cd40ed8a750ff21c0c3a1829f2a761cd40ed8a750ff21c0c3a1829f0ccd370e11c8b752199199e9f4841d0cce36f617a87f90e0608c48cb855b223130261aa8d691c6a06b405d8b4494eb394414fc1db0e6a200c748829f10df1c0c3a1823904622dd488c90cd0ab6465a14fc1db10063a443c28787053e31c4358835f28a22ffc53a8b9107e207fc6698669285e1a6c323429f88a6370c53d8a4714162acc58b8ad906aa0f546388def0d621aec35c883925ce0a7c46a866d083a055ca8c429f96ea1a6c167945f20c602120edc73503b60a7c5948b27181236f4437823706be0fbca79845f083a3aa4591486f83b60a7c62d8acf18122ca4381873516921f244379045116936f6604829f03b63ff46de832e9ffb2aec5948b2728da2c72604c1db053e30227b4c92b22491a5634a8693196d3c7e339819323352cd63228b3488bf08dc38191890e850a7e14f845f03b63c7a797c11500853c7e6de8e51a91a37ba6dec70317fd117e14f81db0e6a36f43c4845e8aef03dc1cd445f9e5e39442bb8f1f0b5a236c22f8add104e2b6222fc81d06aa432c22f87c923361ff445d817528ce3da4413882f15662bdc1eb869308d628827b4cab7146a2c6222fc3550e0621bc3a187c10f7e117c11c8231056e02ac2ad841d0836024c03e815706c603c40688395020a0f2c85f4577969a237c46e8aa9146627dc5338add15b2119487d8fe11ed222f445d887d1ad610bc2bb8f929ed32b6456e8a6713ee28cc38187c90fc621bc3a182390462446450c855b016201f40ba89232306242437b874e9e5f5134a4692072a922d3456d8a3313ee299c56e8ad91dbe1bd47548d6b1ff936f614f81db0e6a1e4c9188dbd1ca32c6ca648b249b7b08dc38187430f9233025ddc627137314a4311429f83b60a7c38188b5069626e25c3c1930ce52e0e5a48bb30f922e0a4dcc45311be41dc7b4842b16921f2422f46ab9656185214fc1db0d560cbc4dc829f170e0f7c5664b8783b652342299366853f523446f844b11ba1ac43c48dbd053e1f245c38bbb15dd36f645995210246348264ed5432556411a5ddc8df11ba1ac4aa58b87969222f45658ac90802327214fc8b506ce0d943c487350e8646cc1088235052a0a7c16583c7065204945dd8bb31ca126e6a4694a11e5e2d349d58ada83b71cd43c381db0e061fc44dc8abb170e1d0c11c82312232156c2b1807d262e27740b480f101a22ffc0828b1d15c20d5412683d707512e1e59487870fe21cd455d8acf08560d3c381874307c62e1a4dcc7351d22076c3f887030e8608e411887850f0e2ffc88c85630ab601f46de8aa913720d54231836302d203c40688105022e3d541d34dbd87d244642ad807d0ac6409c56c89c1217e0d8c0b480f11b79409e22992f9204e2b42a33c0fd2a714be688c855b00fa158c108946711be238460e9039103a20f435887c10156523c04995430cda0d8c078867501a222fc0828117085a42fc54989eb14662b4c7058eb1048e418a22fc45f08251dae0da876aa2a310ac1a784128ed706ac09d41db9d221e1c3b58b29164649141af8b1d0dea1e1457887871576295c50d8a8b28a22ffc1e583f10e0a1c1c55289dd084a02c409188bd117e4eec2bf87db22a220cc97c848903aa076c5b752f988a22d043488b6ca2a31bd460a874f048613b427583c914c2112c7f7476b8ed62c6c86b8b208ed73a443c287870e6a45443b54ffd885a10bc2008ffd1f2545463c39151162e4be4a28c35f17fe1c14383872d28a24e8a97cc3cb07e2114c54e8def084a330424481db075e3074a395151a2a2283c5258a7f06be2ffc382870713b2048c94b83cb07e210942298a9f117a22fc243848903b615fc97c5151906244c446e84e90d6229d6a928bfe8ed755443b58b1715b20d542318a7522a222f253acb1715b22d345238a7b06aa55441eb846b240a118c8658a0b085e553c65b868f2a891dae53a876b226233e45e389f714ce2b4427684eb08ce29841ae8bc90c6e17a405c80bf2a0e4a9c9c58a928e6b1cd413b555195662ad46748aa8aa9f29ec5238a0b162e2b643ec835508d62d349028cb6aa9b)) (q (ReplayFast.packedGroup 6 0x54b296fcda31abe00141a1807b03661e2ca98866d0cd205ac2b092df281154c6608947323d6402a747c0911d1d51b611382c505f5270e50b8a5316362bbc57e8acd0dda18c42618bad0bf608642f485e712123f4c6c389c3122e180c3f680e128d95486026851aaa3f1c3c2b18a44994f0d8c65355199626532658d8aef1c962bf2a5ecac529434f9465054738d16288aa04c5e1281151b602685790a35504e11982faa6cf465c468402fa4a21b845b6859d133600ba773c0df026d350e68986e492fb01a45b6899f168217646a1402f968217640ec86e4800b06cc3c8802f000a25f477387c90fe61fdc7628b1327f2504a773c1b30f2200bc00289ef1dce1a6c9b34ee79dce0cba7e4c70f0ac654c2773c1b312fa001413b8791166a2ac454d83ed1dce2c4a4bec1b30f2200bc002897d0d361fcc7e452b9a5722c6a9fcd2ab28ce03f49fc497d92fa31c2a26c63b14b53ff659e863b11ba1a44347883b107a279c7fe497d83661e44017800513de25f458d94bd156527be3fa855b0bbe135c34c859692fb00bc00286b112fa1fdc955954316561bb46bf861492fb25f44f78ab8a7f70b3c03e49ef94be28ac4f793e9a312279c604d09723b125f613b86ed03661e44017800510e630241f488df208e20749d5832f0d6217c43cb8509166a471c33a897ca757028c052848ca38f19b46af87390c2a52e49fd497d87d2471c376912517ca4eac55191e912f94eae8c491d8a14b005c8525367a2220cba9aec59d0e9d4c362ce86e0a5f3156c968c5df0b2d44468cb88d49d8744847c94ca7818e0e62002c00518e126e67c2866f8c5a29ba16ed1890cdd00160d9802f0f22142443989b9194e00145598af707d21aec5058a4714f61e5c2298def05ba326410e903285bb18b435d8c9911be0cb4819830f21ba12345bc821505161b5c027891712323f4c7b78b6c800b1ac443982dd13de28ac52f8aad000a114c6f7883d1d860f541f58aa922222a3a761c6ed173648941d7872097371aec35c8b41127218b46e18b9b1fca019400491e901ca40a26e1c8df107a2d044958b6d12de0cec86e42dd87d20b7453787f3116e1e5c284887308a6411c4be80650ad61aec53786ed224a2f9435888df1b862b048cb88d50cea47a497c8a970c863b0a8f4c1e10c7638cc3748575142125f635d91c70dda449435c8b41134625f45f287ed16da28445d581df098e124c3a7875511b609fc24642dd8fe60b7405380a3014a18b437490278cea47a216ed1c70dda44945f28509204e018c0338a2d043a0b7474f828d097a1ae435d862d006a24ac2f48917009e035c2fe86d7116202f409b4ca793721ac40d987910a1221cc6538a7b148e282c5598af7163609e465786b90d7618b445f87e70fd24b44986935d07ae0fb456c911115394d7681988df06060c34143530d842a1c7430185fb030a3422968ca4714f624ac9688a20994f26e465389ef1456297c5568ab9231232bc84b87e923b1329e4dc81b3194e1e4297cc6b115a6444454b52d19332060495dc5d90dd148c60828136a04f14248e386ed224a2f9435c86bb1736409c6f24ca78dda44945f2850924622a1c6538afca46348c405380a314de18b434586e8a463431c8c491c70dda44945f291d98d721aec5a0912116d9471e125883d25dd46ce2bf871e830710e40c188bea3131f9c8e38a10a24b00fc01e875493731ac40d9802f0f222c34558832f14722b5c1af88b51e3a1c3c4de812313724b1287dc55b0b2d10f621e92baa04f2f2c813402f805e31c2836c68f25a13ff60348b6d133e2d042ec8d130dcd35fe2588d7f04ed29c617482928cdf4b0492a402f94e22ad458b81b3161e283c5258a7f005e38343c885090cde3ff457c8ca787d21aec35c8ca711be20f46f28bcb204e41b4823c3af1459329e1f486bb0d72236c22d8fe117363794516821d05ba0b8c48d828d1482013a337cb210d622ad4653866f07ae0fb456d8a05153d19be3588c09156a18fc7618adb140a19ba761c24d0eaa0eac27481050c41302646d8c08994f2be47eb9097218e329c7615027801a091c27887549faf13143f3871e9d8730749608a0f149629fc7eb4ca795f2283c5258a7f11b63b0a538c02f03661e4486b8ab318e22c345058a4714f6383428488730c9229c458d845311be307441c8ffd15ee340435d862d194e48145a0821513321c842ec87d714423f946dec1df0dd1329e7068b0d08a62bdc46f8839194e36f42f487529ffb1a6c97d88931f9309dc8864dbd983a282c5238a7b1e4e12f47e44ca791be20e460e8a0b148e29ec3eb8b9b8d7641b2538ca0b148e29ec9528a71194e344416f857b031201a465b89971b362e6c35d92049b3716944484c6f90624bbc8988bc719d216a422d81b7011237944b08bcb04ae366c24ec5a9093a13c2017c1b31c1a21cc6de88b71ffa29fc5258a0f161e2c5c5648ab523a6087c1f187c904ee31bc57c821f07c61c8c25e91d30afa00bc813883b21f6117482350fb87c624ac4df87ed00c64b641a98034a08f0ebc3f689bf138a24ac4938d1308661222813c21f07c61c8c25e802f1fc21d3c3a888dd11be16a40db873314c2416c8ec4ffd836636f470690d715662b1c58691d3043e0f8c3e487d70faa09dc6378af7158e2acc1f18b0d043e3ff2637c69b0c2a23540698c6e9ffb) (ReplayFast.packedGroup 6 0xe6ca4181eb079647b456c49c1aa222f948928f0522fa44942618bad211617ec60488af224a2f948a086b90d760dac4e0517d95f229bc604c83118114506261860315922d7c070830b207b174448c95209e0b54445358aeb15c62f1c8988cf90d721aec680830d122a24ac65b898f09e2127425e8c789b871fcc13b911120ba226487d4085810a31c2098c939134604c22f7c1e101c90c2e4588f050e4502160d9842d0d6217bc3f98277000a1e2c1858af515ce18c45868a4314ee281c35c91410cea2dd46e182cf0dd622ac37b86f90bfa17ec25f808511be432481e8f92810b1fcc40e80850ac61efa8a0c6b10fe619a42ad9111158a114c9874dc38d4235346f7808596ea0b3c35d86b9148629dc3f9827d10e6207446d883d201602244de8977067602145628b9b883e0f7c243408596ea1a7c5218a77140e465c119836329e60e4c56b83cb06aa47b496d917d01090c2e3f982770f160c2a2f7c7f304ee1a6c33686691abe233430a855b111652e4a0e437385864842185c6b10fe60c2c34d866d0cd2183430a855b0c82444447c430b8d624b7c3f985ef148e282c5748af709861ae418588ab0de217fc2fd86750daa19a4717855b09e644444c39141158d0c2e35d84c30fe621cc5d68def148e29ec3588797103a236c64c82fd06160dcc6af866d0cd2156c2b094b901390dce108867516ea17ec301900b115e034c20d841302ae10741b98c0f0ce62b1c04e856301220d8c1cc45efa5be17bc6f786b10cd2156c3f9911117361bb48928be50f2e22dc43988db0b5a20f435d8dc309862eb464d908b05c2249448a8b411fca24f44e381309b8719b40ab8d69158117be5cd86ed0d4235346f78b750cea1fcc3cb881d11b616b441e900b0d7625ac5ba82cf0cea1bb48928be5116e21cc3248925122a2d0449e89c70262288c0588dc315820d3c45885ef096e13ac38f85130ba21fb26e1cb75059e1a7c33a827d10e6465c119836307260f2c1fa8dc323d22a5a098c6ed224a2f942618bad193617ec30187ed0bd2416c03285d11c66086428d813101c92e6e35886ed224a1fcc3cb8a6b15c61ae435d8b9b0cd2156c8888abf069e22c498788db08ca1d3c9a0c915131e1272987c66d02ae35a25cdc69f16ea37bc16786bb0d7229ac376912517ca22dc439883d122a2d044c789c717362afc1a788b1093a416c62081eb25aa1c8c2be87ec973720f446d82cf14d609f4439836b232e08cca798ad107aa2e6a96fc6292a221a6c30650818fd21c8416f88bc99670d94659504fa97a2c4a80dc5ab0b4238ba7fcc3710bfd10b62168c709a1354a46084b5f89862d7a53ac6030bf6038c684442d836600143c5827d0c9210b47068a7514ee290c58693dd15ce30245874a75885a06cc70680050f1609f43248a7514a62a1c58d8b2115de50a4604ccf922622f1c18685a90e6613ac0db8de513262f5c67281f308c6095a53ac42d000a1e2c53a89e714fe292c5078b172312302253ac6b10fa629d49338831106e29ec5238ff915d110be04a8566885b1ac4002878b036610bc3e487f71d8a10b480d941b162510b62178ec50fee1f2435881b3000a1e2c13e842d20374aacaa18669031e3a3e8578614885b05d42168b49299110b6933901b117a22ec21686b90d761a2c3478af7147629bca3c442f8d6206cc7479127085e413c95590812a85413e217904ea10319a42ad807d02ce05a476189bca09f06cc58989c3a7ca3042217ce8f04ee1e5c35880050f1609f443986ab085e285c5298b1b15de2bf43768bad29920b8480d836b069e08644e188b11fa615fc4df87eca0372bf45778b1b0dda2eb431894c905c2130c5438a53142e1e5c43986490d721aec4e08f7118f23efa4e0c8af0bd247140f581ed25de236c41e841b082624940bd90808d574aacaa186690ab61aaa217ce8f224e1ac421789c10cea406ca398ec303461ae4890868b0d1e2bdc51d8a6f13fe2b0484b892b230e32da4e0c8bf11760b8ca98442f9d1e1ac4002842f1382406e336866902d24c3a4e0c6b10d721aec4e0868b15ee28ec53789ff27d127068939121117e22ec20e82e30fce270480d904f1d871c449298ec3003110be0028e8f224e1ac433a842f117e0d8c20e92df0ab601f4150c19d0542458a96fc3630ce6031ca5242a185420e52893c0210e1e4d02217c675117e001445d842f0fce0b8c20e86b90d762704114836122c6406e1b08229279d27064e08037134a25e4a3c4ec3909a14c2747c2770f2e1ac40d98873059e3a3c5038a7716261ae4890901b1d862b146508b490d1e4992761ca4314ee281c03d82cf182219d434791c71d86300280dc1b325be2c4a747c077059e09dc35880050f1650247478b1b15de1bb435c86bb1a9a449c566946d13c202c480d812306ce189ca3e8d20a0370d3c31b8a8714a6285c56f94a3169a0f3c1d28f77107a33443a68b45168212dc80d8b6ca8db1c44162900b24a6207442688df166e112ca51937f29e1449e119938b1546449c4f0836301ea0e64a418453261634ae20e8d2a9a9b1c3c2b184af1a9a3d1a893d12720153a3e358940904ee00146c1866d2a723a3c06386149d1f357c1a180771d1e1114a36553980f647ac8e35531917e22ec3f386b90d7632842178ac714c627cc5179478a81301dc35880050f16368c33686691b02))) (q (q (ReplayFast.packedGroup 6 0x2bfa6e1c63b154532a631d8a9c96bf0dc43914b2b91be22c418681f525390b7600281b30f1a0b745958b11161a209c46e88271626290c53b8a071c6e237c22d912323b12cae5958b1916362d7c3ee89e7117623748d588e10d1e1a44417914096bf2c6c5058a4714f61f744f388bb0daa1a3c43e882f23b12cae5958b25104e32a46224b2ba2fe2a0c5098a4f16562b2c1ef93e92312307c62489e71d76425c92a4b2ba2fe293c5098a830dda14249f48ffd1afe2cd455042dd800a06cc16e89dd96322c3458d8af704f236c216ec2dd140e29dc5218b1116264f9441388bb1c6e237c46e87e308b6476216ec30b285a45fc5418a13149e4fa462482dc911b35f459242dd97ca1bb446e88e1104e20f45418b2521020b720cbc195032e0e5239cce7b29090df66088aa286172bec8bf8afc82632eb41108b5e800b00141be89dd0d36223420e8131112609dc1858acf29f20d3c887430b86fa277434d888d0262224c13b861511362cac3c5830b000a0e4439c911101f60e34a6186c30d8e015c1558557269a097c02241318d3604c24eec00516561e2c578827d06161ac40d98b15163a1bb452b8a1b15162bfca0184c3175a326c92889a705c232dc491891b13ba2b3c10c8fd30bfe036c070920293bb06cc0028b15163a1bb4595878b15e22bfc185837d19361ac44d38bad05c2286c545940324a2248c4aa8cb7184a09f4324836b04462774782841d11192cae00281b306fa1e4458a8b1d0dda35fc5958c098d364432595c1b3000a2c5458e86ed15760df43c88d7f15fe0cbc7b189dd1b862234591841d232e340460488090bbe15242cb49dd86fa06cc0028b15163a1bb47838b2a86fb00141be878b15e206cc58a8b29163a1bb431b927b1afe09f418586b114362a2c8be85f11cba10946088cc10cea1f2479c87e912462db449d897113ba2b3ca7c834f26fa22c41bb91ef8172039a4eec6150e721b1c07e89dca2fb18dc5948a1b15162bfc34592510986328459e919f12464f6c301893b218f17a407249dd9a9a3b0c4ee437d83661e44284800515762ca418586b1162a2c743768a1b151621cc1f48d7f218e47bc8be8aa5166a19145678435043e0df40698ca10cea183a8bec63b167a0784347869122fa1b9a8f7c6b10dda286c5458aff28063f5c34592510dc245f65b6899b0bb242662d0935c9fbb19149504e8181ea342e31f86128f771d4c65b4247848e3f8462085ab09e11d4e7e9875316c90c2e00281b3162a2c7437687bb1d023c1c20e8d0b159e53e41a78a4d06ee2aec0698d7f25b218545678ccb0f162bc452b8a1b15162bfc318830b0d122d7a685c00503662c5458e86ed0f763a04783841d232e10fc220880923de09dc98b8d0b0cda18546c080fb283a0e34552900907d6078424483c32091342e74087bb232e00140d98b15163a1bb4783880904ee233444c85970a9211042b58dc316460dac20e8c0903fe342c3364c0995fe18b458a86ed14ae286c545878b15760fa47bc93bb18121a347f28cb7124624ec7ee93d9042a3f4c2ff88b106ba009407284a103c213bc244903d88a22d027eec4bd0be622c41ae835b16c93c1e33a869b0d3e2dd48cb82cf06153a063dd8b2b111b22344684b2b800a06cc58a8b1d0dda295c50d86750d362dd457f82cf0c5a0c2c1b58b2b1a023a04604c62d14ae286c54588730a121e2c55d83e9277600bc75081df08461ba460484889d4332dc5b6892b1336076495d430b95fe18b452b8a1b15162b3ca7c832f083e0d3c5bb8f63199640143c5914b025a0864578830b207a29d2595caff0c5a0b3c33a88b7162a2c743768a5714360dac5958e818f222bc413e823309862eb4a7985fb15c241248e283d503d630a2595caff0c5a19d458a86ed14ae286c54588730a121e2c55d83e914722b8459584c523d24f643018aa50422034ca3b4b2b8cea2cac92881df08461ba4244859f089e30262288e8096570d7c33a8927138a1fb46c38721097a084401280b128a9223644988d4805f20cc3a785a9005d1eee00281b3162a2c74594888d083a344459193fd1fba111445f88bd0cea1f246af866904ee4c5c8e386150e7220743dd87b907222774750820e911b001459481b3162a286c5458c09084a330468887c91e721f9c3f48fdd0be219b40ab9121196e248c5b68965127625c44468acf29f229341a7837726fa4264a6f488d8cd2156c3368d5f04ee471c44687bb0c2a1ce45958f0713b93f76002950e9e0b00241ad81ed29d131aea7284189813360c59449c1862a2292216c69b192a04c696b88cd185a37040c893ae82033f744584085803a0402002cfa5010a06cc60481b3000a1e2c2168085026227047828c6a9a1736043134c6b962e2ba47068af7193640dc6354b5f869e08645af8d0b116131ae3e4845311aa237c20e8c6a9383435c8be8085036600143c5842d02622704782c66d28d219a430a81ff031e50746c08bf49383383413e8af9175a326c1708c7115f2283c53f88b710e6192478289c0a2fb00143c5808521ae2baa8a0c45d14413c1634686891f7d04c670686750d3e2dd434d82cf026230269ee8dee8263544445b827d10e61924604912513823e146e988e118922bac57c81312191302613e8a7b148e282c5748b1715ee34042618bad16be180c2fd8211158e471406988af232e) (ReplayFast.packedGroup 6 0xa4e47b8db48333368c00282930f220664323912705920a849298507286132b66088b1286ff304457742a1833e22cc15042c99b460dfa151c6b1167a49720cccda307ea449c164819d033e06641cd82290546052c654c11700850b266d1912707ea21249e086af089222cc388855b0726509c3e18ca901550a4e6d1800510921e2c1648cf5033a067c65692530f821efc149866307360fec4fc93d5215933d66d1800506ff21249e086af0e22156c3e190ad1cf10b263c580051b46449c42482c9033a067c78683f1195a1f04149837f073132b64598711047a458a164cda3224e21249e086af089222cc388855b047a1f0c1cc82c9195303b40494c6f8e1e311636286432046045c5dd4a69a97211c216ec0f919d506ce41592ef060221fa039c82b10ea34bc5a0400580e606cc58a8b1d000a2c9c16e878d0a121e3c13e88fd14d22c8c3e5881f188a2b3ca7c8cc310fa12c42e28daf09d231bc6048afe98df295c50d8a8b0a1209f43168b5b154a014c67a4c45964e2c8c40f8b150f960dac4828aff1a92500443f887d1b5e2da425e83370b9e07ac6564a69962a2c743768a57151636d456794f91afe29a43e48b550e4228440ba86a1083e503c0698a750c2a2bfa53ac0db025929a66da8acf162a295c50d8a8b0a1209f45348aa50c762d6c57f869b119929a65348aff0d362d5a534cb150c5a23345938b1d1b6a2b3c52b8a1b151619d45ba8b77059e4014665812d060e08644d8c7df14e924767b68550920b1a6c46888cd232e164c2c488d7a9861852039c0730366001458693cb162112764579002860f1bb45d5812d0e3d01ce00281b30c9201cc3e48307148e2c6424e8e0d291a2c5c38f887d10fe28746a588df0aea30bc89b8891132611ea29dc63f1655127616e8307000a01cc0d9878f0f1a142473d853b11ae2b1c54e849d15ee2d5431f86110336480a24ec3e51632282c5238a7b01c2004c9064307836600143c7878d0a120b7473d853b00e6235c3e4827d0c9229a4a46849d13620c1c2f88c6f120a019454f8a11188a0f940ee80dd0c76124c09e84c700a224744c14307a91a1bb4637887d060e1a3436a8dd315f126c637689b0965723e43084a69836600143c7878d0a120b7473d80730f9209f45aa817514d22cac637c82717ca2eac508913b10fa445462282210b9e45f2595c00503661e343c782dd1cf614ec03986ed0a12235c6bf910d21e529a63768acb20ee298c4f9872110fe3fcc73482d925aa458246bc7c904fa192433a869b16ea200470683071d562b1a183c27d257652345658a6315923c1c5608d871a02287443f8c45240e2f1c8d58891226e264c39940738a7639ec16e81b3000a1e3c13e878d04ee49ec706948d060e01cc58c8905162d01cea468509093a26c4039861511f219b4358914280e723f446b807293631424637407398de52345f2913b224a3114734929d07ca15b48b789b114d212f48a180732a911276565890515910c1e002927b0366383429d8e7b05ba1e34284878f0cea1a6c1838a7b148e2c645638a9d162e2bdc65483e5194a35245bb8cc3115e400c0964307a91a09f4879849d060e28ec5378af90f960d3c6618bc917ce21f47f38497219215d47e6449d94c628bc6228b2b1cd10c1e5f2913b224a3114734849d153e18b43e58cc31742374c5e38b7725aa12f4183920ea57752346378be522764494622929d093a26c64d88af8893b0f940708ca50026416c8a1898709394a764d88a9ea41b0f941a78eb1227233448d5914b1af20b7c8124eab953a0f945058a4714f619d434d8b7515ee0b3c65480e1194a004c301905b1fa6131448c8eaa96572cac46e50f39506284c5278acb15422bec1f2863501c20d3c458810106ee179c2f48219044210a4484812d12461a2430150158cda2eec0658cee965716a435d9139169a4d045954f4d8c5a2a5a783c63b1521241650e8d4b0a92241229dc0050a7639425abc6450c1914ee73d82dd036600143c686491e0e483420e8f4d24f61f245aa819b19d640540d980050f1a1e3c02990f30a762d5a93dc00511fa3c1c46682dc9d97190c765525585ea0bc41554b5780a6190c5ab501594f6291c5638af708a60f7c1a790149e9b48347838e7b05ba001458c86ed1afe23f44668b55033618547a6520d9e0e0b74002920391fa23428bec49318c232da8a0cccb158d3d36565841f1e9943ce413887d0b8a2d5e37688271afe2d5a6f5c41f1bd53ff65aa88d49e0f39ec16e80050d361a847fe841d1e0d424e1ef8ac69e0f37bc7a68827105e20b483b8f0707be29ec5238a0b15ee1bac1a792f51d62040445881ed24193d365418a13149e2c645658afb0dda0f7c229834f020222c410c905b1e9a2e6a7fec00505ba23f43508ec09e0f207483b9211056e107c1a792f49b7f1f246df4e7b85ba001447e8db51ca131bea468a83149e2c6458f8c6f11b938de2f1853e9b6b424c82e49b198de374a16ec2dd000a2c9c0d98b1516521f74aa082dd000a2c9c0d98b1516522c74376878d0f1e09f471b8aa51afe07843ee83eb21e618ec3768a1b1516142432489b115fe18fc309910d01a619d409e8db523d2014421c901893630fac31d87dd0d164b047eb8b3d196e248c6b589b112361b0402893bc9c6f0b740d98b151652001459387dd163a1bb46bf938b195e)) (q (ReplayFast.packedGroup 6 0x4fb2534c005005e24a252ad499003634d2494c6c518363b644fc885703323fb22fcc46d11dd066636281c9038a1114339402f800a1b1401741319ef2248a017c199000a23dc494896316422c4c57e8d010c5a2c6c5438a53142e00bc0988e0d10e619b433489f9088a07140828d8101965074677817514aa14243c594951572047423683b707d24eec7bc8aa3166e0e6c0f08599042204dc75085f90e45295657e8b130f222bbc0ff8bad0c3e084432383f50735258e60893e5199a52a2494c02f0262224c13b8b730cda19a46c0844491372c341bfcab114722b5a017c199000a23dc33a889b18222c845898afd1a0218b458d8a8714a6285c0988e0d10e627e4225837f0a121e2c5dd94951572041408e83e9208e4eec551802f03c23b9c750437f95fa18b45898b1b14a6285c1b5879106fe546413e84c3175a1f5c30185fb0422034c45791c503d60af43aa841309d21074313861f198e0e6a44dc00511ee19d40988c1116262c6c95582cf112609dc43988d90c9227e42258a87142e4e2c551863b167a07848f483eb0912123437484230b3e244c5b689b712e2266c36085d9010e11f63b5829380960cea098c00511ee224c13b889b03323834149847d1252285c5298a8716262b345908afd1ec618b4680813115721e2c577492998224f9466087d31592403c57c447d8cda1854a0e81c513f111165dd952c8527111433a8c11142e294c5438b13159a2c8420f8f6319960d3c4348ab904221e2c1bf8637276e2bf495582fb056e104c22589f883330664002884919e908fe67d866c833300144248c1b000a1b1444c829304ee001442481991abe19b487d8d08833308fc0cc80050f2209f447b844511320a4c13b884910e6192433a869d25561a64167900b08fa24a46c18b1b16262b34376841f07be0d3c6658d4d042247cc98880b1056e27e40d1844b08de121c244841115be3a640ef8163184e0cea494c5f110921e5c43988d90c921b2c2cc8ed10ac2494c27484ab008e19cc37580b1283a44cc90d844b14d24dbc1ce874f0eaa0c3c42089d3139a258c12b800d03ea24a445846cb802e006c8f9447d85264aac33a8199000a23dc2228d7f042237342368b2d18223324566423f800a23dc0cc8445052609dc424878b14aa1b243658ec3047e11f415094cb13de024c6bf807d02d203cc30781a10c8a07926bfc2c3262111f636586c92556198c23e94dd0e1e532a52ac29313de09dc002884914aa357c3368d09a97233eea0e861494ab00144fc82932556001447b8199088a1e2c424900b047e4c44161867511324f9c8f98a55002e11bc67d4a5584ee3b442b085290ce6031c3094293800a212460d8005052654fa150c70f0ac63b72149c19914aa1e2c00288f7113623a46848d5f05263b0c04c81c929ad0a4e00288e9033229543c588f7113634246af82930542026c283866d02d236045ef4d09909219d46d18d1d27ce47cc12090b1215a156c2b086650f8201f4459819d01a207249d6806f08da045ca064c6faa0e2bda52ac199000a29546378b751a5131be00281990f22342452a827725f201f4893884918de0a8476187110d961f044fc82b7089611bca4a8ddd084a104a684c0051092342468ec7110f82082c45a4d09800a066452a88491a12064c0ce8e790cea449c8f98849215a1f0445980d103924eb42368cfa9a1319d40cc8a55224e001442493c100fa22cc2ad90b10f8609748958cfb9822525252ac0051092402c52a88f71db223b447786cb19f6198c6944cfba8a642d400d801727064b7252ac0051092402c11f844514aa3b6447688ef0d96522c00d8017054129560028da3088a2124805823f26220b0c14986c90d962cdc00d8f648527357c4fc82a11f5a3b820ccc005109233d40cc827714aa0a4c5b9c07728cd0a4e3c58277000a0a4c2ad869911ad0a4e424807d05261b148e34293868608cc424900b052619d4684841d05d62d8c5b987c323e622cc331866501ea03446e68cfb29060414225930b117e347456f4d098466402ca7982fb058609ec684839906c63d0c2b191f29a1303ec07a805723e60aac1c18f1694ab06643c889ef14aa4fe403e4a55800a0a4c0cc879104ee2124805910d0cea295447788ed1db251243658d0894ab19d444c80051092402c13b829314aa44cc4fc86cb08fa3426331870f29ba005c8f94a558cea1e4459a800511d206c49f391f314aa03d41fd861306c64dac23685291da2005a0ccc0051092066467ac8931835329e6848aee98371b1447642c995fa42dc54b4199859201dc0028849194e1f0489380790332306c76186cb297219b260dd48f1835329e1648077224e066400282930e220a84637c16918350b260cc8277000a0b2403e855b21f6226486042c9800a0b240cc8ca718de2d4c3c58cd30c8e50c2653c84920160a4c6534c6f800a21248058293033222cc3878b5319ea31bc150801708da0fec52880c7183534be51c8aac99eb39e40024c6f8d963eb2164c199000a0a4c1648c6f278201f422488b30ab6530ca134c6f85262124805823319ea494c3e087bf295e0bac6374cf587ea1c3c9d180ed05410b26002884904ee06643c892f900fa402c14982c9194f494c3e087bf295e0bac1748c6f8ac60a8465380170d9619b2164c00518de1e42150c9e128e630420ccc0050332) (q (ReplayFast.packedGroup 6 0xa946c080cb22fa02a403c81912a3a46c42b388d5116a07fc010873728620da40a2839a852f00140cc8e790d3e1a8414b87931776360433982a522fa38ea152ce7922de048c1dd95271722010a14bc8ed1192231434f8b751cf21cd43c482350e864384a4588b30e0e3d94a9282cd285e0a9414b861b07890bee34d823e854f00bc62282a71f9a1e3417d8ed10cda19a42dd91b09da30bec0178c45054e3f343c683b3000a1a7c35083218d5638ea17dc02f188a0a9c40e878f0f1a001417d86690b762d844358bd30cd215243369469221a2eec08e81051b0201e42b384f5286218a4a8591e1143a47ca17dc2a7005e1e3c3c68c4507660014350869f16ea1a6c7688bbb0d56047446288c9219204146c0886b1a6a19cc190831b0c52152417d82112a1647846a491f3a2562b148aa8a9aa3c32bec5659155154146c65dd8d81019601e48f884f50acd0a9e0178c450f1a0ecc00282a72361471e1ea8adaa367367c55042a7854e00bc3c783b316ea10fc11994f321c20012895caf522562bda870cb7511da39e40cc88c521c10a9e0178c450f1a0ecc00282a7236319b45dd81991b02405473088d4854f0ecc00282a7118a306a8bec09928710a9e1d986a10d3e00bc622878d000a0a9c04d809722de38ee5dd8d350c8638ec093516f88da23d2153c3b30d421a7c6228005054e29540ccc1991cf10a9e1d986a1000a026470782a7228711c473c4e0f8132007c2ae8e0e854f00bc622878f0766001447a844b11da232404c82770d422dd43c69463116a3594389816d041a080c33982fb186a16dc19582a70a7e450c3218b9b07d62a428a1c8f50896190c76b512b903e287276bcb9b20e21232622c3b3005e31143c787f90e061cd43a184e7147a1f142ad8ed7219f433433682f520fb064403e4ed7876600bc622878f000a1c0c3fc8ed70e6a1d0c2738a3d0f8221843c98b75045e433a750cccb216931161d98c450e6a1fe43818f330e862dd411b90cd088606443364d21a0fa420a622cc45005e1e341d98d210cda19a43dc87b3116a23540678ea119dd34860028c4510c2217c017878d07662dd440082771a423c74867cbbb219e38d60908cb89a430014622802f0f1a34847684bb5890e122417f81a5176934861d9869b000a3114430885f005e1e346908ddd165a142413e8bbb020a32e408d8bf91c6a341455e4e359c6a2b5c5698a3314ce2a4c3168b5a9a430ecc00288e716ea200413b86a1005e1e3469088b506ca0d9c867cfc900862eea690c8b30f72519469050378af646ca7f3cac50dda2b1a622c005076600bc3c68c45219e36d486488f516a611b4237806f19722fb2622c005076600bc3c68fe7206e2cb462250f3889a49e2622cddd188940de002802f0f1a23d4236846f206d3afe1a78ccb083e2e6c108841306563afa870d48b08e1433e6da93eb1f922eec73c8f1d1b56010c1b180cb116a19b433987b516ea2324119948a988b4fac7e48bbb1cf206640828dab0896026c1d38ad915ae2b4c5198a67157a412c801841f15260ddc62280db0a621f2418350c996ea2324860c23329e5411e20f8acaa06f4fac7e48bbb024632e41dd90e101293f9e34d866d1cf6357c33481670ab62d54a5c47bb857a1eea7f1c5bf0b7612bc04a4fcd8132025c4354fad8ce6531ca494ed790be3b5a773c34f083e1042734c0cb1c7619cc2c3866c87673b9c01783b31cd22d840028f6d91fe23c27b2c70519a6159c8d44e699dce0014355c5bf23c10ece73483b31dce0014430885f0e6a1c0c7e48bbb116a32e40e18121008619cc10087b30e850ece0028e690e6a00bc3c986ab1dce218442f8f33000a3fb40cc8f1f0a0e54bc1d94f1f8ac6357c78f91268d571aac799c2351ff53b9e0178ee69e1b14c4a5f80929dcf363c0024edd8dea3cca76cc56114890b367fd8743059a0bea768ced111e139a6734802f0f1a001447888ed1da30c9c0cc8bbb1732478465c4eab940e29dc5888efd15ad3a8633681c3177534d65dd94311b0213d469a4e7ba8b608fa734c02f11fd27e63819252805f0014362802e92532bdc13c8c10805f00bc3c28735000a24a440188f719f634a46998b8f16ea1a7c35082f105ea17843a188a50e0a215c4fc8a550ace46c2494c005125227e26e6c1bb031a5262637c68b15ed24a60028c6f12513696a838c2915a5353642487f119e931be01787850f0e1cd400288931116353467a8c6f142e294c5438b1b16422bf455c94950dea4eec237846d166e16646bf8da5159935fe1f48ccb1fc647ec8028213204931be002802f0f0e35342258d7f08da3044a8983d506aa0e943458c6e9aff112c6a6802f0f0e1e146bf8da5800a06642388fed17fe514438383f10c8e50ba6bfcc110cea35fc3458ac09aff40dc9fb4d4d889600bc3c287870e6a34249558d4d16362ae457783e90c6e28e456f8d7f140a2a8a6bfd04b03c2012c5668489027a08e41af8da49a9b00bc39a8d831a1319b430a81c528390b3638382cc99eb1c0ca0587c101561d0a5c3c56119ea2e1c5a94cfb91ee21244764cf59d8a494a666c6b10dc133262128cc108261f248674c278032006c4de49298d8a309c4944a2d8fae28b2663c61514a20e5c11692aa87431d541d088b0805f0014362802e94d33d8c556402f94d200140178c2798362eec76c89f910ae) (ReplayFast.packedGroup 6 0x1e403b881a9daf3b5c57b5565941e292c53f8b6eaac7281c5218a7716dd55861a08265056524a64948b1aaabf22cc1e453b3883a4eca454c8a9113e0c6c1a2555d8d4230b2aadc7d31591553e0928cb8aa5f187c311952f09f2553aaaccca11579555e2a285430b16178aaaac951044943ee3768bab0e461f2425890faaaa72624560555180da4cbaaa7c0a91b9319cc6e4866c90df21bc313462f9416291c53d8a9d158e0f7631783dcaa9708241e45545963e2baca2a8a9ea69f2c649a78ab2aa830f341e88aa6aa7f4aec565553b95ae2b6c3e58adca98b1a845ba8c7f181608d43a24dd3957a4db454948e391c653144718dd329d554e63508b75181654c611a873eaa5f187c31184a9015219caa96c61f03fe19a2a94c31b0565319e08e8c66aa33010c02283c49a7b0b3469e550f86b22422471d48d11c539b60f08aa486170c2c57b4805900a39b240bc07900ee205aa83c07704722e9a946c74304ee1cfa7c2cf850dc216849468840a9e31154198848ca9cb175c8ea88828437245c65b804f04360a32a1ccb6512f650e23acc59d0eb107760ee86e2a9b307643734dbd9b7a2db26b2cd6521dd5346198887e983f11641e68c1ea9970ecc1ba430b86162bfaa64c2372522530a9e0c7f909ce54cc9e054c796ea19b2a61c2b505620c5c13d45efa4a217bc37150318e0640c2a5fc1e103be0392a5ed0831cc952a650e8d010aa1523e58a87f91645522e0b481a0a90b452c552488d911a2ca2726c8a71c9a2282a3ec017003651f24ebc017003600644eb547d8032288a7c6c3cd13ea0ddc10c8f8ca8e7207c57c546d8e061fc4a05546b883e0d3c8a58f63151d51a600f802106d1163e2c785e287b732dc4918b6512aa036c1bb837b07b60892a33c4511ad102be07180aea8cb1f841108baaa5174474945545b80a65342a2ac6391a6d485605192149e4b11b479252a78c7a4a9aa28c70f28d54e6e1fa939aa627179498951f390e647ca667c367199d3eae9d88faa96b7216460d8709006230f447686cf01160c7c3e3940b0b1201bc829877687bb0f745ad40078b5a001a4becf8512f93e5641b8f94a62f009c98b537d87ba4df200ad26700294c7ea0e931ea7f3006ca6c5271814a49c2735d2671cd53eb65b18fac9c6f010471b52e19fba4b82514d2671451471601591c4a42b009c90a4f2590ca3c929fac70d27e94ace65c92b294f30dac53c4b878df24fe2364c6c9170d4ed630593b4a6a713e49a953bb8dea4eea8bac02122e944fe00c913ea3531b148d442dd8d3a0b728f9c74723e536ce1a78db2a7cf4f9c6af4d418e1a350280ec70720393ed63208fb4a07f09c481f42a78e0e0a9a6cdc56f1b354c9e1b09326912315bc44852958c164a524f2c70113c9475e0dd91d6a39712948e5406b85f201aaa24cb6d196e2d049fc8b64a873445426454358db61232a10c2d905c2244436d8884a837028c052848ea81f1d143a08c0b0e0a1c1c3508ed313b1415e3fc9056a813076437153f9905609443a853e9905643543a853dd90522d029edc83504aa30524fcc7f113f14f6605a94dea6231c0c3fc873d26221cfa9e7c41f13e94f0638187f909ce1cfa9dbce0d11613b264638ec9232d4ebe17888a91daa17829d6cc2502c54e0e31187030fe222d439f80cd0402408a9b5c23729e54a461189290a6bb394458e534184220e6a98bccab066e4852988d43d1ec33d8405587c4a61f45f447a52f9889a2a4a97ac2010e7d0a5e33686730b0e159c839829686170c2c57a52df869622bc5c48394a5bb412c54d52bb958a1f2c564529d9b2e41ce00f90e10ce52d868398b61232d43ee87d9110a4f72c944138b28a4a72c444138b14a41f2ca455190e7159948363838f1aa407024404a809314a938de02380951c6d355e6ab8b14a3e7523440f8b22a3630064a10492d86c224b28cecf3114a145562618af0a0c70bbc1788398984f005c61350158422034ca1a4fe183fa01127dec6230c3e07fc39b4f6b9f7a2b3a7b2d3dd16293b5e57c883115fd34d655c8a3915bd31161aa8f6a94eb23b453a88f096c3203434f88cc94eb1aac5b047378cd2467433944459abe524c33643b381c629d2190c96922ad0a9e407822f0e85066611c8742831f0ecc0178c45054e06647e684450f260c8433485bb0e6e19a4336901523620d7c0c74737805e31140cc8fcd000a0c841d982a7088a1e4c39a82fb0cd216ec3368fcd103a2eec80a91b1020a360408e88d500f21f2487084f5286218a48f08d510e6d0c8601784450f2600141d98c45054e1cd40cc8fcd05f62dd434f86a1059e203c190452999962b22190cfcd103a1cd43558bbb1a6a0c844358105023a18a4294952517fe0bf445a87431ece0d2c1088bf923c244ec39b8ccb23263b5c5638a2f15822a442e784511fc2418a76bc3391dad1cde5568aa722aa2a3a222c3b3005e3114153873503323f3417d8f650cd216ec4358a8906361e24002866903fe19b422294311b02191c0a2814303220aac39b88d49ecb00141d98c45054e1e2439a819916ea1a7c40782351eca1d0a870c5bb0acd3d963558f6483330ecc0178c4503320a9a0c7c8d518161cdc0c74ed1982e235271dcb1915ba28e455b418f831e0e62166c1e1153d0a9611b9482852f00843828e1e8333001473c8199052e19b4334941d088a))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x2543e18f4301ea02aca034ffb9ff6051a60dc147052e00bc23e88490d8a527c73c93e729d2141c60d81c917bd53a64248b530ac21a7495591a91d8a16c49f054d79abe19a4336855b02ce3b14a5c549f8e061fc44fc8c8d0e7e1f0445180ab068228f27fdc297005e306e23e86c519f6212466f86750d3a4aac762900b0d9611f442486c5183623d266fcd5f293e08fa60dd3e70632527c684869d0d323b14adb42fb84723fea0a3c6c508fa0a5c60d814719be0bec04c8d8323750bee23e86c5052e063c78e82fb29ae3fb266fc47d0d8a0a5c0c78f1d05f63ef4320862915462bbc59285d729d2026466f91baa9d311f43628297031e3c7417d8b3729af23fc5cb42fb8d36111417d47b981221ee40b58672a49b1c0cab451bb9abe19b428381c317bd314e6698c530e79051e0a386c508fa0a5c47f924d10be535c47893e7039246eaa6bc297183611f4926885f29ad49360a395be8d932c643648ad8828f0a5c362818f08fa1a6c336866905f6156c0b3844502d601f45aa871111aa08bc20e82f105ea42bc45a90e30c2a18341a58207165a03fc0a3910f055e4932a6bccb90036535a60dc2970d8a11f40c78861012e306c47f82fb8d360bec6af949f09ba433c82b5383856e53a22c5d0af09c21f0c2c59382a7c31f0c17388a2a7070c5445152b387e20f0a64ec233055d11f614b86c51f7a190464e92ab059e1a6c33a920910e6360c7de86291636285c5438a5315de2c8455186f507d6078459e86e90b3e1744437874f103a20d473c844b091212342118b6d12e211f45a0486f89d2143c437520991fe29d28a4c91f2405327636282970cd219b40ff8c9d2a5a189c32080cb038632e40548b51047e437c8574fb59ad22b1a766cd69159908be383822f0e7d39ee605807d11aa0bd439f4c9d81361b14ae386688e6b0fd492f46c9941629ec77e8b1a8a03233446889051cc2452214bc6c5052e3a249f385010d921cd43bc8d4d0c0a4e0a364c2970a021c2436486c519f63a249f3844b10b2527c64e86750d3a4aac34c8ec50bc21f04805940b05ce534c95988a31c0611bc0df878107ee3ed4a304c9d9a123a22280c2970d8a1404aea87359d121c245a9866d1a12071439a958a8a030a5c3628e8927ce527caeb42978d8a14043808297109e1de473c8be12b56562a14bc5010e021b1464e8e7b25561a6c14b95772ad21cdc3028622852f140464e88630d8a39ec34d92ab0cea207438087350ec246a4313866526c60a5c11c87430f92553273dc701116a19a433694ab2b96033c11f93651d9932762808c1b2ba639e438088b50d8a19a433695c91a12071406792b30e6a56e2280c6c50a02213c73c8c9d012e56ac3c09208993b1b14280884f1cf232749f08699255619d42169527256601bc2f08e7b29de11b418c870b2b06228c6e480c705ee0be490d891f281a56f2a93c6c501361414ad492c52a4d53be34c8e7b0e161d742b391a89cf739e4037869d0d8a1ddc28194ef1b913276280884f1cf21b1433490af1a112fce5898acd23a62ae2280c6c50a02218c4328c9d0d3a1a6452a8e7b17e541ce0b58dc89cf707140e490731b922fd4010936497e7327434d8bf2993b140436286690cda42bc11f92870386560c5fa86230a06011c32090e100f622d41b08c9c8a0339ec36295ab2b8a1404a4f82fb1b1d571636295ab2566570c34d95c8ab7f23fc60d4e7b9cf61a6c36294050cea57146c74e7b8d8a19a433690af2b7e1d847668e7aab7f1b14adf55d990c6363aaebce891a12575642c88ed2ba71a6c47f55778e0255dc6f6873d102e55b2ad5c0992b555746385870d0121573e7b38376ab9b2c946a88ab8ab97008410090e10b121d0aae4c6690136571e04b8ded047d482604c81c508de372433980210e1612a490455c5903a553645d954cab8721946c755c1964a2c8450e8b12ab7f342447a55bd98225066a0c8b12885b23dc21655bb95a2292455545018e161402adcd5770e1a2d42adbc5e1114556d6133938eab673e6455a55b195ce3e645584d818e6e159c6e480791b0156be1338774ab5b078454d55ab91ea07146e4867309523c42ad4c863261d549e6d495272b1a10ba63dc7a91dba207463d936ea553078c0ca92a8ab4f112c74355a58e064162595d54325562caa97ac70302ce05ac8cd92f506d1554600f802106d23c5aa94d551151254a2ad1c2c3067a0ca2ad0c0ef0c25567e8258acc9c3f42bc3e190af01aa1f1a475c47111d607143398dc9003e00842568e1eab3b158c6d4559b90ba1f1aacccc2915b9565e33986690326383a0cbc19703c55386a708afa8a03218c280876eab2b321c00c55938b7a17043b7557baaf62be2ac8c31b062e1dc2abfd57f15f5563e5938d51157540368068b14ab1b16ec2db8d409f733ee455d558baaf201bc5cc877090db0c9c436558990422872ac3c1e7039d011602280470ee555ee58f957b161d561600d801929a5560e385870d29a55606562834d15ad4d6e9ad84e2a2eb13dc8ba557f90422be2abecd1b15a155ee3158aeaaaf31dcc544876eaaef16ec2db876eaaeb1dc42df8772aae716dc29e517fa2fe2a8aab8c7050e0e024aab7c7050e0e0252120c2f7048155b6ab4873d0b1201f28bfca9d154245fc54d556b9a261222ab4c74105ee1cf26fdcac7159e2b346fd8ac4aacf) (ReplayFast.packedGroup 6 0x2d5ca2e9203041e23ac9bf82610791083e02991de82ab03fc21686c516c619d40aa823f11e905561178b630c0a1a7433a93b5028e133426d86c501fe10b447a945d03c6083c40d8154841f45f46c0820e96c71b140a3822f2b2e19a25abd07314a908be11795b90d321a745b186c501fe051c4758b5711ea2a1642a8a550c7e2a125abd5b90cea08bc07f842d047d26be13492bc91d71b145ec422fab721a64955869d0d8a051c07f891f11d6204c1179569135e1c1490148eb8d8a28140a386452b7219d45b186c501fe247c2168b5710aa56f40298547111e23ac4784b57828e56e434c869d0cea2d8c36280ff123e10b46dc95bd16ae39e40e28de198c219ca6dcc1470c8a03fc52a8d09135e36a2684c5dd2ae52d8e07f86c5028e026c04b88572b721a748b78b63003e39a46e4941d041e2f660a3863f2a5d083e0f18645041d2d8eadc86990d3a025c04d86c5028e03fc48f8da90ace12b4ab6814701fe247c42b95b9012e1b146d4869d02da31848b78675085a56f45ab812717bd2d5e322916a923f1dfc017481b80a656f2408c2390e8914ee427877f0ee91396236826b065111160a791df00a60fda11fcc11089651ba107d45b07ee053a0bbca63226a297a09fc3412a0103fe11f8147027e136c26b80ff0d8a05dc1b180f5041e11142728de1002e3b8442f9407255513960a3813f09ae03fc0bb823f0d8a083c5b14445923e206a107c01d0d36111429d4177828e04fc26d86c509ca03fc26b84cd047e05dc5ec881d16ae02446dc871106c2438c162822d041e090c4088eab16252d5e09f80ff0d8a2d5c0a384db047e133426b81771812139425893f897b304fc07f86c5047e051c26684d702ee363a5abc23f028e133426b81771812136c04b8861012614c41b0881b05f20bdca5d83990c1619b20bbc1470d3644448cb8fdd16aa05dc07e836121c60e641ca822907f5247e17c82f7123d14ee07a81470d3644448cb928503ca522c5aa40ff8d8a03fc11f81470a763f4431f862302422d8c00b44e5828e135c26d823f2baa3a24384885916a64024272453b8d8a03fc0a3869b0cda031c5ab44e580de562c8a3877685bb1f74565429796222a6c55884e5148103fe11f86c51812051c09f84db0d8a342426b82dd0a7636e403b8bd901fe18fc30f8d8f0c2213a440e8675052d2f660a3853b0d8a19145ec4db9a9b6550a29dc6c5028e04fc266823f0a7618fc811862321c6049a29dc2dd0d8a051c09f84cd047e19148118b6300310b760a3813f0d8a133411f869b0cda0b740b3809116aa438c46a8ddd083a14ec34d866d19d64b84595c0d31d290b76362869b0cda051c0b6807705ba18fc5954d09828e135c26684db047e5754744870910b22d4c804958b228e138a09fc147027e3a046844d0b80d649f2684c13f0d8a08fc0a3863f1f923c748114b739626310c58d413f8d8a56dc5b98147027e3f4431f8e350c4526be32295a0827f051c09f89ae852f0a5c3a786ed16223bcc589413f8d8a56dc11f95d50d3230242f1813e981302642b08da896e708fc34d8b6390c2363a4d7c63f26ed04fe0c781470c8a184c2a3813f0c45204697786c88ebf1e24982427788da4dea11fc147047e136c36282770ebe135c40884b121363834a0286690a921c7c5878b111dba2c323afc14709b6135c408875f1b1e0d7ca5588b50cd21a744d7475f828e136c26b88112b8613343af869d16c656a46f64b638ce62d8c0b595d11e3602425b1c6732b5252623afc75f28ba11c2408d3b50d3619b433494912a5908fe13b86c5181208fc40849af9b1e570c431870b0ed237246c083c9038a526211fc147135e063c5b9920d047e4aac34c82392ad21d14382806b229108fe336904d047d26beaa6877b0e02483466f8e030089204640895b70d3219d460486c51b1e20747e6929d16c636a2408cc0904ee2dcc0a386c52b86204433a86991b1e20744318a55135e2d8e2a495be935f19cc0b595d119be22d41b09202902330243628d091ed909de0a389af09b612c4685909b1a16051c4d784db09622d8c3628669135e37b42db81471a1652ac26d881104ee12c43b786eb1b71342e0a389af276a2d5e31f9102935f1b140a389af16ae1a64955947f031e55a4383869d0e0a480c6858fd11b91342e0638d0aa8ff1dec380956898c316dc2548dc8935f26bcadc869b0cea051c28485f128fe31824d7c6c5135e19cc2a495b90d3619d46c7881d2b7f501445d95c0935f56e434d86c52b8626bc0b595d9002d26beadc86c50d3626bc7b655b9828e1b145ab504d9f9a071447a4b5796ae4132944c231251156de8868146981330240a355ab84220de2630d40516422c945898b1b103e21f466185cf0baa54d424984c718c225eaacbcfd11bd955de38088b4aa9b1decabb552da222398440a8e3129d153be0eb90f8a13719d484d54e9a222465c93e549f8af615d43704ffb96421bbc5894297852e2c6a66fc4f7095d306e72a88d496c738346dc49f98f1e01542a0447d8f060ab214bcb19158e2d2c58641478d8a11f414b8147109200bc60d8b6319be1c0c3f889f92062541c763873f0f82540caa18f0d01552d8e04c94d70d3a4aac34c8ec52016178445182e705e20bbc5b1891f0121337e60d814708fa21243628cdf0d3a4aac7628ffb280f402c04d85612b2e)) (q (ReplayFast.packedGroup 6 0x56655f862b158905165378ad315ea2b8ca848ac11a0e174c28c931719c100be70d802e8287025c04d86c50f76063c6aa814322de11b45448ccf1b52152461a8ded02b22c7c58c86f508da026c04b916f1512333c40e87a90f92051458c916f103a11b407f874f09d22f7c30f8105023a26348f041598136025c362814308da45bc5448ccf1b5237b461a8d550f76063c0ac8b63281e55c45ff82110a512d8e58b916f103a11b407f8e0d0e9e13a45ef861f020a0474a85898d8c8e2f4c4fc41598136025c362814308da45bc5448ccf1b5237b461a8549103a0e746aa87bb031e0bf407f815916c61bd43a8874f227613a45ef861f1b02047424886470a12150402a827d17a6287476e87b10fa20af412b895d12c2254c4c6822509e216742d48ccb13e63f943704b63943a2c34ab88bff0e823f145634159a7e21ea489587c9028b55c439e41438d8a026c3dd82fd012e03fc0a18afb149e284c58c8b1f15ba441c37a835507aa28d44589599074e094c0828fd317be188c4b7891d1b92141c0ab86431abe2a8419d83e082871b143dd818f012e026c0a18b17238e2b6c1aa844d146a2ad41d283a7048604145ef8623123a372428386430a562a7c166904b091a2b2419582af046e08a46cb809282871eec362809b031e025c0a1815916c636bc2748c2117be15246f6814496c7025c04d8ad906aa0f541d3810517be188c48e8dc90a0e055ca0e86431f6a105454e93a5083a4c0c45993330731247600f8b6282b3063c04b809b089623d43358daf09d230845ef854929560516734951d177e3b720a1c6c501362ef40c782fd012e19247068e811cf2112c191831902b2207c6d784e918422f7c30f85491cd2049c50e8143028a0acc1bf4159941629ec5238ad9161a24741aa83d51d6635246618d01104622c41d2922503d612f42fb85f31fa6242465b815903be108c0c54e818d8a026c5de8e0d031e025c324881d1d0224746d784e918422f7c30f85491cd2049c50e8143028a54a41bf491d9416291c56c8b0d06aa0f547598d4904b6330c6808a1d074a07ac2e784bd12393a063358daf09d230842a48edd089a54ea5dec0ff15ee3bb4569835507aa2ef26aac0ff0c525444a18862309ea36025decdaf074e13a45de47bb812e026c36280ff20222194225846d0646331c6c08dc917be188c0ab941d09d213f431486471d2a35545888afb1506293c5098b1f15ba2bb43778bad06aa0f544588d01082a106c2f3922508461eea6aace811aaa55ea74ac701271e22d49d291d7284935560ab8e9506d6274476985d71aaa3b1c28c922b00922ac41fa931e9da72b4457383550dde1f2c6a48d01082a108c5358cc3097a1112763c1570bae355428c8ad700920d5498f841b07ea1e74ad84e959ad22afc6aa8ac49d03055c57c8ad315c654241aa8d69083614645608049263e0fd455691930f3a32aa71ac4f523e133265d3823500f911d657e8ad3084a0d544758709199100be42b802f08e9383e04b809b10c21c0c3fc8ec7295e449c78694c691e74394a72447591ee23cc18c88a12aba11d26dccc35270d23ce42b88f711e5357e210848705a21042685d3ab23aa47e45b64d098fc21c82671c42116d9331e00f870b16c61dda630c7090f822f6690888c51da52d8e2548da896af23a41e44b35a16a2fb48524a85802e0064a3a410d80760432534cadf14ab544c60849ef8ff254cc82b49a786aa11341ea841f13ea0ddc8fd92270166409477488290e9d247e1ea8c2891d72be457a8d1115f9206e57a8a69158120462f485e71fa6416c4848987102213c42e786e129c61a2449148118bae269ca718cb68a673e8c199891105c911161ea8355089a3acc45883a5244a009496a91c4867f1e0cad7415595da326c5884147aa122bea07fc533255603fc0aa88490d3a3b14805951f0d8a051c4f7833f10220244a5c836301ea0344216c1c911e90cfe29992ab01fe0554424869d1d8a402ca8f8675067e1b140a3842d1022024447a844b037e11bc6d594610c8a03bc222481182aa051c07f891f067e14cc216884925561a747628811201619d436548118bba15849f0453382aa1b1407f884929ae0cfc5a98ee10032357ca27433f8d8a051c07f891f02aa212404b85330d3a4aac762951f067e3b0c451863f0c3e188c28e95368a67025c362866d283a44040a3423f812e026c74487092b1508be44b83150f8105560aa86c5028e03fc48f822f0d3a4aac34c823f09b61334305853306be2ffc68590631022213ca5588550e261cdc9ea954a902303fc0a3916f11ea228ca2e85dd14a914ce3628bd90d8a05541178147047e03fc2168533109e52ac42b88550ce637346718d83292914ce362930f0d8a05541178147047e03fc48f853328ba23d2299c4cd1b023724305869925561a740f18e3114aa477c685833f0a66228a11fc22f25561a740aa814701fe247c11f8813102108fe0a38155045e1a6434e86c501fe247c11f881b10ae2a1240dc35f0d321a7407f814722de23d42378a551036359407a92bd135e0ed4663481b8d3a383c2ee8b350d324aac6d4816d24063184684822d0a82181ca418054847f051c0aa8b3511d508be0a386c50cd2565cadb4155828e08bc26b84cd09b61b1407f842d276a0554a55885710aa19a433987371b9a19d434e94992b7a) (ReplayFast.packedGroup 6 0x1c245ad8ed308964f9c0e481bf20122f7c3118b750d3e23244628d1d09d213f431482cf09be22d49ff8cf529a6191c064942504fa050c0a48ebf1595052675f815882872b4c57d8af5028e2b8c5608ce10ba6485428c41038d8a00bc7ff81431cf223c40a4818f10d62224140812517be188c0818c5309ea147c6e4937f0e8a05ac7f083c882071b140178fff050204945ef84e9028639e40a480ff020620743b042818d8a00bc7ff81431cf223c40a4886b111e063c08180ff1aaa0a048d48bf50c3e52ac082811b0386191c985866d0a8219d40248cd506f90a0632480ff0d8a00bc7ff8143020623c473c814910d60a04444818f103a13a43b0876709ea36046e4862302d6147c0238745045642cca4a476789d2314c3b0c9291c1a1d3a0a4c6c5005e3ffc0a181031d29050e0e481c51bc22f7a081c6c5005e3ffc73c925910d6040c9b1934317be398c6679364820700bc73c86c524b221ac40e8fff01fe050c3b08d811b922f7c31181571b9a05ac0b384fd0ece4d943238f1b0206509463087bb1ad211340a491068ec300bc73c86c524b221ac40e8fff01fe140c38591a917ea187c2a494ab020a046c0e1866d0c8e4c2c5ba947f116a0d2c6828adb15ae287456e4143805e39e4362925910d620746aa8fff01fe2b4c7768afb07aa37146c08bdf09d21d8427e8767028e2b8c70281429b8b0d542818dc517e93ffe00b95849f934aec9b68a9a9f6b532c2fd4c098ac2217c07f8c0916a619cc6d181691d8a42c234ad11d0d2a4a2a534c8f5243a23c248fc91f14d13db66ee8b2d216649ba76cc20504e5263642f856111ea45f447693e728c6026476c898d16a619cc3e188c9283a02ac1cc4ed98ac2217c04c8ed90f8e43bc5ba80ab29764f8a786cac120962a5a779c211279d3b866658ac09da73a2442c870908de022a763cc1516412a1600d8a849d87058c20c4e9591ea23c442788fe9d0303b41524e6988de4de400b95189c6b1c345284e0f846e1d12140ceed05012d461f790c916a208a413094f3218a0ab26f4cafb24b22e3c237947c9b7f43746f44d97846e0fd41c94d83866e1f4443f4d39890a1ba2690d0dd1a1504661af8118998f2ce41348ca726d22e8a653c269271d046608c92b2881310244584c618e021df4a9c866d02ce302c60d8e7a986b107c6658f9f17b33cac2094bbf86aa3e3a5b1c44d15b524762268ad68f772afc9e284c3158910460f08a94847f1f5c9128720829354ecabe414395f2542412d8af48197007c71a402f828605244308e7928da1b1401780ff028621848b781491cf2112c23a88ed047e24a40c78319012e026c3dd8caf0f923b0ca2988a3082242e45f180cb1b0619b23ddc8611cf223b411f818f27ce0c64191844b22de026c56f8b13292a0d5437683d5074e04145ef86230a0e14ac29282af1b7e4c6a23ac0ff15fa2474569423f8e1208fc449940a82931b140a18861005e363a0a1c02f01fe1b140a1885722de39e4225814908ea0c6419187bb14aa050c362814910ae00bc73c831922de112c19184750f7624761aa842526611eee0c7809701362b7ca4a835507aa0e9c0828bdf0c462474283852b0c860acc157823707f111d607f86c50136383432482811252025c4b18a87142e2c8456f835507aa22c493783a7020a2f7c31184e9123a141c321874f154620cc08492da850327fc5378afd15f22b4c212835507aa060c45e87d90fb6105469083a6829303fc362802f0286215c73c8323089645bc04d8d55012e331c6c08dc917be055c27484fd028a11d44b18ca714a62b7c5898d691ff6130c1aa83d51abe2eb4458851724de07ac14091c4828b1c047ff41438d8a00bcae19208805f026c362802f028621848b78145031e383c73c844b06460c649f3814916322b745888355146a0f5455b83a7020a2f7c31185070a56149432182af16c64fca0a4c6c5013600bc0a1886122de05140c78e0f1cf2112c191831927ce2ef418f88ed01fe052420887bb0dd622cc4c69453186a156c2238bbf0c5a2df6362818f134e2df45968c6116612df69d58b7d17b2190c549930320962aa455e8c61a32e4444a098b7497b3188c2a38105022e012466a8a92977f03fc6698fbd0c8e045c5ef4b7d86aa28e461483a7020a00045ef862309d2141c3a78bbf0c8620a4558946b07f62a3c5538a510212444406992db1a71269e56c83d506aa0e9c0828bdf0c46141c5df864315664c0c54e41498d8a218473c93e7063e0c64191844b031e383c8b78097013607a4388853124221f240ba88b51e3a0d2c1008b2d02922cb45fc93ab134e28cc55e8ad7083e2df418349a7a7560bf404d8a3918520e9c01e810517be188c2748507134e14ac1578aa6829308041a58ad91e464dbc1d39319055a04140a48622977f190c29582b3055e0fe41198b7522212ef607f818f15ee2b4c57a835507aa28d455683a7020a2f7c31185070c86149429582b3055e0fe45b1c21104662dd487d498d8f6a427a3ddc86111ea23b418f8bd92815104604b959d01250516362802f028621848b7879705fa03fc808870911da112c191831f27ce1ddc90887c118c2024c27481750d421f243fc81e909fa22d478e866d0696055c0a28d69159505165968bf92a2205149d58d5f13a2056420f91fb0822409487c82bf1ad625b43708689124d))) (q (q (ReplayFast.packedGroup 6 0x2be45258a7f15b6471c5878ac90d5e27d2362c6c50ec32c5480688dc8d8b1bbc59687211a9626e457f8a5715c22b3c357c3b325a51aae57f915516291406358802f288a00bc47e869b0a0118be7168b268c371fdc77b88a08abb08e439f4555803646c22a0ccb900da2cd2294c33705c221fa292ce8908da3b4a23ac77d23290df63ec87db12450a7678282248537006c00b801913b10a3e3f18c8a850322c464183a4831f1c049d2416d857a104a0a1c8570bf1040e9a191cc805f1b1408181430d5639e41408d8f02da00bc5ef952528b103fe40388a2805f1b143558e79181214940c78099005e03fc27c85b709fe16c46d486690ce61cdca318da318fe05a440988a30e8a0d1414d828f078905b636281030d5639e414081431b1e3024292818f089603fc04c802f186211d45ef91a926c204741db85550b5e0df42a0805502da19b433a8da324461abc40c819d11460a741cd946082db01540ab941d19de05b48cc88a3053a0e6c4b18ecc88eb1aac73c8d8f1812149404c85b708e9149604c85052a4e15548d4444795fa2bec6d88af4885f1c043bc876e8287040c36281430d5623b421785610e0642ea217c6c50206050c14090df013200bc2238c2126c215542ae842e888f1b1408181430502111c0c786ab11da437ca178629171e166404c80ff09d213e42db84ff0c360df46d4866928c653148778675118a31fc94b86eb0e8a0fc41088ee1228244943a78755061e30dc4b585291b5e284c6bf8ab6888f026428295270aaa30820accae924562aca0a1c1030d8a2e3c01780ff0286217c2b08b97181e2d4c89991a902ae19d45ba88c50896469c4c684e909f20b3c3e19511056e111c77381591595111e6f48af5028e2b8c40d86e90a32174c13e9214828703fc08186c5171e026401781431c1a0a04355818f14ea39e422584750a9216dc2d7844717be187c9b08105023a18a432389f916a24fcca85936f1e1a207c63d8a1d1f9111d66b28da88503040c3628099005e1aac8a14143820600bc8bc850510c62f7c0a19361077e4e020a1c6c52b52040a090d55315a5040e01786c51ffe040c090814308de29a20a1c10305021c0c0a186c5005e3ffc0908a6908964f9c0e481c517be19b428393a50cea1d9ca30437f8c763d321bec0ff0c8e3ef2140c14302061b140178fff024203fc53481c917be13a44948281103a21243a78b730dda3aaa140c6c5005e3ffc081812114d2072431193e702862f7c2838767261603fc0e2866d0cea0df4339855b0d5e0674225852b1b46063c1408c11292a0dfc114959e86ff247c0f08369848640842464281838a0724a2893e7089642b43e093ff0f923304acf414382061b140178fff024203fc74488590e123b4c22593e7039206fc0e28d8f20be188c339866d0c8e156c23a86af033a4ffc0a1414984c648620a1cf6d284a090c90c412182061b140178fff0286063c09093e7039240245ef862316ea141c28f924d0d8a00bc7ff810302424f9c0a181c917be141c3b384e908de052440e87ba82931b140178fff02420724311862902064f9c0a18bdf0a0e1d9c2378cfb0a5640245ba8801059e13a433a844b031e068c46c8649201609ec14093ff0dd605243a7836882931b140178fff024211bc0a1810320122dd4400900b04f605249f381c917be141c3b386230c5219d40e2864911b2068c67d818f089613a4167852b05024ffca2880d30bfa179c37594d3016227ac3cb83690eaa4494187896b06fe2b747c285ad16890dfe362802f1ffe04840e486230c52040c9f3814317be141c3b3846f201219d40d18cfb261627ac5ba88012016534c13d8149038a192446c818f089613a4167852b05024ffca2880d30bfa0da4375875512d60c3c89286730f7a0d8c28f85250d3e20a45be92db16820cac56b8a9323d234821b4c6c5005e3ffc090846f02064f9c0a181c917be141c3b3930b20122dd4400869f0896063c67d8b19153a269c0f0832b09190a0698589eb07f24fcc9b78761265e20a4415896b06fe1bb4892891513761b0437088791b7d0526362802f1ffe04840e4846f02064f9c0a18bdf0a0e1d9c98580ff13d633ec27490090cea112c0d18a6f14762b4c57b8afb15ea05245de8a9706aa3ad441491e9065634845a041218d8a00bc0818143031e3ffc07f8e7911e20da4140870320ae4f04988873d116a1d9c26784d904024dfc86794d325ea1a840909586850339e440e86c50206050c0178fff01fe0a040928bdf09d20524447850909ea1d9c9bf87b907860f241fe824304fa1d5c3178b0c911f1b140178103028639e440e8cfb1ffe0a040928bdf09d2188c07f814911e20da466981ff0c8e19cc3e2811902ae0adc45a834b111e1d3c6018fe6911f2c6467e8b0c8503040c36280ff1cf200bc7ff828123522fd42b1810502361ee49858ddd111e34146e9488f9dda3c32140c14302061b1473c881d005e3ffc274828109ea1d9c3ddc7610f734ffc78e87b88ecf046c90047618c561d3c3768fe7123a4b72315c66b26dd0a060a1828102050da63d9909e850303fc73c881d0d8a33ec274814911e200bc0c78fff1f7a334c0ff85072376191c00f802116ea231413d8fad116a02ac173836902d638ec395862b113505ae1fa82ac82932bdc6218af482871b14017810319f63ffc07f8e8910b2) (ReplayFast.packedGroup 6 0x2cdc690934d0306005c00c801b04fa011c4d2897900da1f9c1d787d30fba2db414d897113da02743768425090e0cec86a83050ea1078e4d28979006e0f7c1a79227194210d45a481830d0a0dd4931892304323ecc45841978e2a006400d801707b6288c465856f03c6065c1b586cb11a223541208d050032006c00b83db144634849a68047197201b45e094d318a22d5ca064d0585e60d1a365c197069e0f7c151841d06ee122406986cb1dca4972365c1d10036006400b83db1446010465c86ca832f006400b801b07b6288c4658041197242d4682841d1aca49741fa80fb032e052a6b2c2a31b3d34162b790b51a0a0d1c0f18019002e006c01183db1446232c38a82a304fa2694020897900da23543e4913f053620546a4856b0422340c15594f324ba0f2c93c81e1244a30a424492d508464582682c1e319f6006400b801b0ade008c1ed8a2311961c5403d82332222340c3e4913f24ba3ca40f084b1221a534c62789d683c7006400b801b07b6288c4658e5903c642d4119843f0732181c79e41e38032006c00b83db1446396415181e31a0a231475f4d0583c634849a6801b0032005c1a783db1446396416786a519f615bc0118715054600bc7c189a512f200dc4678ec10f920a6c7948fa91a923e3c10c841f082a3e2c32b949e83c7006c00c8017069e0f7c1ed8a230d4a078c1518041197210741bb8ee501a64974365c641029915be00c801b002e0f6c5118d21269a1c54151804100da23dc97d8c95216a107495183df069e15bc72c86a305e20abca43837701a63b9490d925c8adf34849a6801b0032005c1ed8a2311ee4bec85a834f07be325420e82a3005e3e0c4bc803725ae0a6c37788b11f520ddc1ba84150bda3b9410c8f9a87b734849a6802f1f0619dc690934d005e3e0c2f282a304fa33ec00d8019002e26944bc8037197201b46b286cb143215045f683df069e107c2fe80e311623ed42fd8ea1244e196424c81f10ade0f6a365c01b002e00641aa8d21269a00bc7c183d51aca17941518cfb134a25e401b88b10bf61b2c32d86590dd6341424c8c290a9215bc04e81f70dda1bd47c58c2705360b3c3fc91189b4717945e44d659a424d340178f830bca0a8c13e8cfb0036006400b80411972359450c854107be0d3c20f914b0bfa497406983f323a2052a6b2c0190036005c690934d005e3e0c2f282a319f626944bc83d50bfa17ec6e78355185206d405988b11a0a126404e86b316890a8e690934d005e3e0c00d8019002e359459b82a31eb2288a151cd65166e34849a6802f0032006c00b80471972314477a82a31ffd36063588b3c9acb112c13e8cb900360064036801721e60f1c2a083c907e60d3c20f88cb2785355617382ae9a4331c43588ffe9a3b006400d8017008e32e42f28c511445341637580190036005c023806d13da1dcc14d877d0dde26f267ec7010ee533ee67d863713ad33ee00c801b002e011c65c862d1782288a677c8031a51150e26d8047008233bc3c2863f0a8533be26d910d0c7e1a8c71b4ce38036006400b88e10d62534a667caff0d162ca2645c35f24bd320e937835515bd31ee08d81172b2a010a630c76f2726560a629c61d039655e2626d5932af2072c3124c3581be17f2618d1730ee530865fb905f02364d1a607cb390a0609a43be87012aea329c667804506ca398c80e954e981316441cc91630c161aa24c6c54d10661ea23cfc06b033e1c3c3cf47eb80d6067c38787430f3f16442528c4d00f91bee26a861500d61d0a2beca73005e2a2a005c5e5246622ec2fd82e3030a15f465b891300d224f44c189c70f3e002c072836f131a1bec458400b801602dc832479f8bca17ec2be84c3096a1fac4c680e5016e02d4458879f262526362fd857d16ee26345b24c0396a600bc5a84bdf8576104a5e7c42319c52ef659486b516112df69638cb896f33d3c5944b75838a11da5b9c70b094647025aecf5315bd2d4e79c8b2896a32c0458487d316092d0e57784c316250b9615c82e4966b526c61441278c4a187c0e5812694eb2af48738a9294d3525c03e4127a302049c308801f14bb1a8c27049f98fbe4b924ecc23900f926e61348bce89d713ac2768b4283bb19f40ee42d9975621fc96a82d904fe4582280c63b0a01269e7528b090cee2bf237dd1bd0df61faa4c6d18506a232d43f5496380d64c1a494d0150bfd247e45984ae91c7233c2ca86a891371b3430f4005805e0012447c4f50a85206e114826105612046196844f16f1201e380877b0e791ef605b818516b91eee2f28b0a8f73081c45995750ee221743d9909500311d8647288e7039d1b1630f86250d9a1b3c06680431972218452e46af90be2164283462f8e06466c3a18239046244642c3807c834f06a40d383a68a034e7455244458c5e1ac4017844511c62c9a222c445005e18bcaa387150d6200bc47e93b116c21b146ee8501103e2f2437a88dd15fe286c52b8a8b15c2500c3a792511d0a2042317c6b1005e18bc358802f0d5e541459446af888a1c543a386b1005e199c280cddd165a3cdc5709049159e30d41d244458d6200bc3178501005e1ac43b0802f0d621abc1b586c50d623cdc3e586ef005e1ac457f8a5715162b84a009403098a12f46a4925108891abe36286af0ec11b1679b8b228d5f1f2c66186af1e6e107c56746af8d8a)) (q (ReplayFast.packedGroup 6 0x2bfa18bc325062e2282047c091002e023c2678fe2900b1e144024ecd956a1f4c5584b3b89ea190c59d4ebf8df222c40fa8754813b027454b4ea1956e358c55a4c09889e1144210933493df1fe438189e913de3022618cc310edd15de1fa85768ccf00bc3334e298dc653bc37048e391c623425c0cb97170238a400b4e9581ee42aa0c7c503031d3a4e26987429cf328e45814e638882302a6f1c7011bc538f61a288a29c6f0d84716c3630121386607b8e189b0319d46c04e1987e20e52604cc0911a9276601786a88c5f1fe482e8bd10022067c31740f181e202422aec80f0ab904564ec8392818b1e041348e19208a03141e49355208a0f243b8812510a503162258e19208a031408a83f3154a412c567411584d21e04733931526aa2a32062ce19208a09a43c083ef26764cfc2258a8d265604540628aa5072a10746cf4e198f0209a438585030ee503a609d813d016603a2425c84b109a005a702c6ed0de609626f4c8732b1e2aec2d08caa8977337425d8b6c9ba71f043e385890ac9373604c809b08ed010619c8cab0f9201026e4c67716152d3e5a7931485b351943f082d89b8b2bb471f8b109b531b3c00b4d9995962a446b78abe9b0b2c9c6b7c5d7006d359607980909aab1aec7b444e389c62d02446c88d163534ae3808c6d0e7e164c9474d218dee3e9a3afc4db0ebd34761138d5529a906f60de81a08a7b133429e4cfd91ba2a9267dc7010ef632e2671c2f7047932e6ac9957897d71df45f541c18e1221640e089ec991f1c2404d885b1b092e66384858920a62e62644c6b515e1313e9338a0690bb216c42e8016984f189c31184fd0c8d303e0e68e1897d71c0492f409596022c146a48b06812714ac3ba409181220254049801697331ecc3b74b5799822ca259bc78113c2090c5118ae1150b0f5472444af8a0612ba511c2690f022782429c85310a2005a50cc4fd171a4e124f0c70922c9275e36686cf09fa0cfc00b49bd96322b749718ab6935f42c447a49a587e23eda4bcc35510fa21fc2e68e99277e46945a048d7909e417a465c1fd04e51cd610c800900260dd40c28f888d9711b423789af002d070612e87c6808b0fd40298789046e1cd494894c918da0d8c267804482a3014c265811d1ade07040a84685994e303c1348b39173207241e2850326fd15be017856f0f821efc856807b20a515be01787fb0ffa414c85687c68aab042422b83a685474e9c36786cd0545150e95588d68a8300ec01e8e1314650c4646e831111c1138e4b38cdd02c2537a1fec789188d0f6e38187f9119a1cf42c88c88870311bc00b429ba2522aba0f1d47315f5065e0f281a0813b130c54a408b953a2c6469b8ae8808f3d6caab40419ea2407c7fb403783c218e43744023887e233a00dcae70f962baa00cce9315e9005e00b80190036011c02090a5032e02740f18023006e309c38084e326b620743bd922b13ad01b60cb809d003634849a680170032011c0f18023005e01b44f68ef5150900de02090a50032006c00b8047032e02740368d21269a27b414d81e300461f2c37783810e4208744bc803706723544655881d104a022c4598dbf00da32e422583c921e5078e690934d005e3e0c00c801b002e011c0cb809d00da27b41c08041214a33ec29d884f13ae10bc95b89bd03c6278447b83db216a4bf497d86751c7a288a1edc8f7069e2ea410f83751446107464a41e380da34849a680190036005c0238197013a213c21789bd13da00bc7c192eb0535065e0cb934d08a6065c671934c832f32e40178f830082429400d8019002e065c4de8cfb03c61794511804717821d1c7f686b118a249744eb85eb0bda269401b9455167a3f0c0ee85550cea3bd400a8c8f13c10e0602083e92149078e0f1801b0032005c0cb89bd0dda0e047bd90b48703006c00c8017032e26f402090a507021f2489f8bab053608445e4834b0ec6155447b92fd22c630b21c0c74707b60d7c00c804119724a5c1f8925d00da0f2422590a507d20e042aa8d2b1a650f6e02090a5147249e21c0c041214a32e400c806d06be0f2494b844b07e24c0c92e42418ff21c0c87a41978082429400c801b002e065c5118cfb048227841518a1907d200bc7c185e50e8e32e403686770bf612c41c0835f07924a5c22583f124ba4c0c0f08555091223dc5f543818032006c00b8197144609044f0802f1f06179485a8ea1069e084445886eb0dea1d0c3fc829a8547010451c90a48483006400d8017032e288c0178f591f05065e0cb81e3966e00bc00d8019002e423a0cbc041214a28e4020801b0032005c2a188cb005e3e0c3a38cb900da28641e492970896065c4748fec832f01048528fab05361bd40cb855525f642d41fe8d1d1ef5065e9c6881f1b323542020c0410032006c00b83db14460a8c0238cb918a2412c92e404180da006400d8017008e065c6138541216a08dc1ed8a2319f6078c4f088cb0a86340c4eb925d00821e1c0118fed03c2313a0f1c0190036005c0cb8c27048222dc0208787070101060cb8c27216a08dc0f180190036005c151804100da0ac415783f506560f8492e45418efa33f2120c27d0a81078e13e801b0032005c1ea83df0add065e1518d21269a00bc7c1827d0036006400b8197166e078c12083d50adf150450c42419a424d340178f83032e2cdc73882a3032e) (ReplayFast.packedGroup 6 0x242822c6bb29b1408e2eb91d529ca2214417892b13f1408664582a52522407e382809092c73e9c4b1905c8a17220c2858daea03b08647569184a02b40dc7b7492f8d3624ba805c5ad201540362eb8d1b110a35ac805c3051255402671b83989bff17946ff4fffa31251e27f6c7e1086208848c74fe38246189a7bec6bb1a261b8a7b4c1850c05002e005922c9e3f0fcc32181509d7f0d4c06d83789d5b22ac45781009d4f258412c4e97a02e1c8438f8219097536fe19c8ce721ba36fc49589f919553a1e385870d1e613a0631f90589c9f1eb43d78825104641fa716c0910c292f7e1aa890919ba37949df8bde9c33072c9a44e03808637d60b280d09ae3175c5924c75a24a5122003d005000d0b6603382d88d8b00bc36247bd80521ef2633c36b2b9d162e426858a966b0e7459a4b7380422dca547c1c720992a0671b919c94030e7454047fb8c621fea0e0c8590381263637a898c863718dc62c422f863608ba1b2c36518cd26961af8e1892bf0d7c4d2492d90b235c21b3d37301e905c60178f7c81eb0d940b8409181ea02420b2c1650121048e091809081d703ac04840ef81de0242076c0ed0121033e06780908193032404840cd819a0242063c0c7012105c61b38090816302c4048401f803e05c20b9c01f02e5007600e8170911b00740b9486795662a745748c751631023e1af808f0d9e1b340378866811f0d7c047867f10cf0f0c433951d17fd1af655c8e0b15dd19fe237806e811f1674496835f0132026c33f84f92a4a4b140478e4f046e09d233fc67f024655bc5ff467f9d4e16761af89a5023a36b4237846d26e249dc99c920d04ea3a04048456f89f2190c31043a1951e2a82079c7f90ade2bf431687f9163615bc0798b0915fa17943f88b250f920e8433f8bbd0bf621f440e927b1b1e1ac4a4f43a18ff21fc45928b1b0ade2bf444680f3233605d43e486bd0b3a21fc40e83a1089628021d0c7f90fe22c943e4887f2336257c2438df50ff2466c4af80f3161215bc57e85e516360e84a4a4df58fe21fe46bac8ff1701257e1f483eb07aa0f7c55c8aa315be2b3407b82a48b3b1f243f887f9233605d40798b250d7a2c242f28a8714a6285c19b892712da167441491d51aea1ac44af4d758ff203cc3dc8b0892bf37d43fc87f1164a3a1c225833915720cdc19880f316121e5c75f82bf02be105c24083a08b3b1fe43f88b25150e294c50b919b02ea1c543e480f316120cdc491859d23aa1adc3fc87f1164a2a1c5298a17233605d438a87c901e62c2419b89230b3a47543dcc6772811167643e897f0bca17346b5859b0b3a1d3c37c86f70cc2132448480b50bfd1af65928b09150e294c50b8b2924f61ee435e8e0310fd22363fc8afd0fe22c940798b09150e294c50b919b02ea1f24314888d165249ec3dc86bd10fa21fc22e8bbd23a922363fc87f1164a18a40798b09150e294c50b919b02ea1f244468643134e23fc55187fd167a1ba435886b70d66175447691d51d2d22363fc87f1164a2bf431480f316122a1c5298a17233605d43e48aef0ff6257c44686b1134e35d24afc81d10c2217c43e887f002e17340d191d4911b1fe43f88d8e8ff7179489743a1883e2b3411b829f15be320c6e7874d0e920e822b7c7f90fe22c9407987c90ade18a4320863f0ffa23fc57785d71a36257c446456f81e6466c3fd87f90fe21c0c52c84db09aa223445a86c50a0e1abc2b786cd265915be07987fb0e06414c2b7820b0f8d2ef62f2867f0aea17ea446cbbd1119380e22e91d49aab528c5944c8f9ed22af24eacf5d0c3d1ff60f08aa28d0b45f499645439c063c5c04841698d6a2c0a079c0f30e062ffc3428c8f005e03cc3fc87f10ffa1f2438181691c0648340488f1f0d6222ec4ea8cce82d31c0c2a181688d0b03cc3fe8684991f00bc07987f90fe21ff459494a30f721a1458d47b9965249ec46f46858e061a142b18f1f0a06545c756959a8d0b1c0c0b4c8b5241a38b2079c02f065e1ff434292ab1aaa1fec3fc926b01e61ee4abb40f38ffa1a142a192ab1aaa466c3818c8f012205a407995430c22185c94395789afb43bc8718090991f158464746858ff21f243428acd195e2b02342c02f0ff235546be832f1fc6483c1f986849fc72ca4a518adf079e237c614881d04864e3a6bec7c9169135563fc87f10f923f8c6aa802f287535560178b49159e2b1c51789f314c635f435c91391aa93f8ea158b249fc3219c65980909f9305a404845438ac613542a14a09915e2822222c4fd0c86410c222861e948b17cc38f41c18e1229140e04fbda6b24e827dac8b3078a082494b4e13820a384a7d6c0fb28ed3e9e46886a51d81045e08b932a9eb33d643ae81170c493e6e0e6958a9f1325ec4c1892b16ca01a435b85ed21a53e1607d91b69f07077c3734f6d90a61dd27b4c459159d0d8e459836106c53d6e55d8f9915e13d66385870d01213d4e03c8e6122213d462818f108887066c17a83910885118608d8620813b118465285fb013a2a6a7a7d17f15493d368258a8f9f3e2a3a79ec85f10c2005a6e4cdc915fd3ce606982a49e5349dca8a436386be0d8c9b28c309def15349794e69a7aa39a277ac7f30f81049e30f8625024e072c8c0861281a303440484a7594ea2b82773d07915893b4e47781cd11d9047e1a78ace8087047c02147bb8f76)))) (q (q (q (ReplayFast.packedGroup 6 0x1fae13e841f164e286c52b85f122962a9466583770422036c4d88b15200a2c7489387eb16463e146a38d831fa655523f5c7f917a20f6c4f488cd0fd64472893cb1504221be40f58b690ea22c8ca47881d07b627a44668b3f223b1e2463f5005883e0ddc06d821123f61c043be83db0e7e2c8c3e4911b200a07ac59a8b4f15c1401650d8a57222e401288dc33121aa113c41282bb0625445e66e905b222d40163a3827d1516295c4ae8b4104b2173c4118b3511022b8419583f304d20ab24d8d005199618b45938a8b1436295c7f68219025a26c433a8689196e46f48b3871e936326c46c34b8591660d2c5c2510396f222fc59441818302061409e50fb81de184a87ac0210e2242b2879c6b5160d43be291814c9beb3a2c6fa50e78e06415c3fc8f610e7a472c26c84cf013602ac85650e586be45d471b4c5998b22c9a85dc1e107ce04ea85cc2eb0f8542b63e087c50b761592454c07b0b2a22a2855cd1b164d1b2e365933e9a2f0f9c02581e10c72175c09e8ff71ade034c68b50a581220e5284fc8b30e1a1c2c0488e34a1372bac6b78a9ea10f35bc54d503f93ae2d1a80fc70b0e1a0242494c9290e45371633b8dc49f832c34587881f16213e168f98b1c9e172ba440f8aea9da32c6c592881f164136166c28af09d9b211c3e04eb9897a1c8a72fc43b22364632648c7831921304e37d82391826184c1ca84d51c6d1bee1cb86fb07352e46073800927b11bee45986fb1c6d29d653a82a79cb210fc1534a7594ea302c07e84410c2a1cec26a900894eb2e4453a8ed11cbb1c1c80f4b918c2a29d626e9110854f1a9472c8c0b04720a9c1cc88b31c6e171e26a8742854f396411c86a51816182c3a182a7203d11f635986790b8e1b821d0c3f9165a0e840178ccb293629d41978b3504222e6c121832b281a11f400282ac8743107c5968ddd17f2332c1bb854128360e8456a8a9315ba037431d8ee523f60784227848f122243e437386e90d6619e48ea43a19996084459685411bba107c1bb8bf907f2113490b8ce11c922e6c059817f0256090c1958a9907420ab4a0687830f124dbc54d86ed1ef634842f28f8c840f13f4103423b80f6203411d42078e021dec3b98c31040e2e4267dcbf70c86046c67d861e9abb308c3134131954e04c49254bbf97d21d52098c1311aba2b32098ca91157a2a9c0988acb089a4c0a098ce5d157a550455381311c2e2b3a098ca9114c627cc5178e1b109e23dc61e8c070d621b3c5ad806f159205147248ac5048a2cf45df86790cfa3ecc0984e5d958600bc1974d1d84c634726f0c235055d36a6592920b1641364641593dc9acf0c9c9f6400b8d02002a036c8b700da36423b2c8cb1fa21d9c00b431187ea3e12036c06d1c0e0c446868eb10ec914f627a853c9a7f16449564cb98eaa0c3c3a74c2f88ba55aa601cd670c3d2d761f8926891971b346d4476d8d0e3ae2036c06d21751dae19d848c80db22dc0368b5d07aa30443b5867b18051dae45b806d16ba0d5423191f5183a238418886bb0ecb448485643118fce1f64587406d916e3644188850301ea01b43b58125079209a4766876509d21db469f80f5024a0f2412183c307963c2c3e48c2f1196257c53c909a985f18f4025828b13e214623b5c76b00da0c4428180f50a0a13a469f8f0b207e005c1e483c105fa041465c811d07961e044658ecd0c7a012c95385190276421c2bc8c2f1cb91dae03683110a0603d428284e91a7e3c2c6f0903f002e0f241e082fd020a32e408e83cb0f02232c766863d00964a9c28c8c1d11c204ec2bc876b1cbb05fc8564de18622140c07a806d024a0f241348ecd07860f2c60e81a31822060c45c857f214901b618888b70a0a3974036846f16a607140e6844b1bc242aa72ec44b0eda3c2c3e488b705fa11b418c8b531cba23ec4504e5d9e161e0445b8f490306304460e88b90afe55ac85643118eda22dc188844b181e2fd431386b11cba11b46388b529cbb1ac445b806d0d9a23845a94bf59a82048c1df870b0eed0c4645b8f0b0eda2fd41888d9196a600bc5a88ced8cf630425fac78104d21dd2188cd3f0c6e1db445b8ecd1e9233b43138bf50d62432472e83111f8223845a8845d0cf63f7c8564ced820a04746c888ca97eb09c4aaf8e5e8edb22dc785884f16a6214c092881d213e37f45a88bf511be1db4676509f824a03d42818bf51bfa2d4269fcd3f213d4296243832d215934fe785877f09fa34fc85281252171429627e904311962f5431390a50d621a2c59e50cf84d24b1c1b3877f1cce4c540e4801710a60c64ab0833f0a4e228a864c6c70d86005a76ac8a11daa21c285dcb0d0fa62c5a85cc8531ea2048a65cc5030a0a0494aca8122996b0d5c65a4b4f87e62d3a08bc6250c3e046c08b8cb898f7140c2828c7a969f04745a790b5a62a140c07a50ada15a2c3c3f49564a15b1f6c3e99562a1572ff45a850a595f21f4c57a509f95d61f4c5734f499e920fa4766509baab62b12465ca9f0fa62a6a18bc145062e232a84ac22d0731336e37086e30af2336a6dec82910ea36f4039508f81723dca83fc50320f3164427048c3989220ec4615073951a0f02832c4c30c6222ac3918c9b043e088410c8fd3122e32dc2bf85790c06146c070804ca0c707bc11146bf8d7e4b0a82cc6b1168d35f63848d7ca09b12c428d50499e3a) (ReplayFast.packedGroup 6 0x269c78085f10cea1f2447f8f0510e63fd4112926516062f2405c910f0c22039c26d862909c62b923dcc02f0b5610ac1a7908d140631f475d8b49117e461c688857f0d162db4493892312e225b449d83df06ee4df45c847b385c24d14285479fab263e6a3ccc08702c51c9e3848ecc8b5710ac1a78b2b0b5517bea8184e08b57403c537842b117e19d43088615096218a431f908a8a171c648a94497892e40ba271cbc909c6242424b807089c7248c1be9041118106c61af8dad03623eda25ac62d16ee17ec05791ae893f13344438612892b08cc1af839709033c5c0484291a32e0a441cc436f86de28221d0c5cf0d661b82172c42929bd083e7da88b480d704146134041892a154a002c06b16ae0104578806b16522c9c3ee943f162a0014314863b0c5a2a9457f84db21124e2c33a93de800b2ca43ee8b150e062bc40028ccf1821001659487dd162a1f943f187c91516286c52b84db093e0ff46238743163a2aec002821107d20ce45858b79117e10e41438dbd0496464c2e790f90d6e336a020c06b16522c9c1078b1505ca1f24a1f870307422b3c020928d16f23042020c70316521f943e687e30c6e175c5458a1b14ae084411b823915760fa419c922b00820a1c1878aa5096a12046678da10dd236f40d585ad1c8112d659487e50f9a1f8c31b8a8b1436295c5858b791b4236f435b86b31c811206955939c87432ca41ef83a104222eca1d0cb29086a4a3488142e580d62d5a107c63700d62c9c59485090e2a175c3ee90ab1f32341c1988337041e1aac26084b11516286c52b8b49117a36c456784810312121433a8cb718b21854806938b01a606d409b8aa4841f1f7466185130e3e284439385ab0de621145a4822312b2274a035c8fd164e01ac1078af107421c5425a8aff0d5650041728db5161512d61078af1164e23f403583a10e2a18dc482896316162c8ca0087cb09823d6c25a939b154912d65938af11a0e0cdc5458a1b14ae07846c28c590cfa1adc8068cb687432a2c50d8a57162a18bc5b08b2316160e8425a91f309c62bfc15386151cba03f49158c0b17262aea271c6f50cee1794172874f1b4222c435b835b06ba142c19884ea896b2c2c58a85d70c6e0dac5458a1b14ae2c74380931d1f321f3c3e8919300821e643cd8aa509b22bfc6e487bb05ca22c432f84b506b63e2a26cc2a719fd0e865b08b0b09620b9457f82a709ba4d9a172c6771bfd083e035836b11fa2c9c50d8a570a120e84585820f162a18bc59184e315fe37243dd862d09b24d9c35481750bde37c458e8b1505ca199e3e488068bdf18b437a91f30bf622c43a7835b06ba124ca1c42e58c5a2c5450d8a57163a4c74380877b06721d041088d5119561cdc41290f908420b9226cc62d16462c542848a1b14ae15ac40684d9100e2c747c286f50e9e17ec458849306b60d747bf44e389b60a9c30a8e5d01fa302c60b88d2841f0e8403588fd041e2bfc4b18715280212c45918aff164e2c2c284857109c64e2c8868b471b022a92271cb230dde2c9c3e58a8b1436295c58e8f851e6a30540d98ff31b06125439492d51f11083e59383a116161424035836b1516286c52b862d0cee17942fd84bd0bfa083c591844509c60d2c456835d0ea6003c66e8937131e1cdc2f786b30cce2d045bd8cb916391cde35b87b88ccf13c42d185a90cb1138e593806b07422c2c33b862d0bca17ec2fe820f164612c447e88b10dd61bb458e84fd116a0d7c71b8ae129363dd448f83d5074a465c12188cf0f661dda222c6f325010e86035836b116e23f45938a8b1436295c32486671b6a241458a8b2315fe1f2c37787212802083c1d08f8f0ae2138c0f581ed042a2da45d087af15762c7440e854909fa111419f90c90e6e309a271c5e9097a2c8c50d8a57222e3f4c0078951132e138a2b8c5cf04b7208c12d44e3897a2c8c3778b270f9619245458a57112252a479a87af104a111415c8b41154a088c2289302874312f43e586ef0e420d6c1ae8a09001e1a344cb91af05a6360c3d788231121083e25e87cb0dde1c841088a8b1436295c06985f71f1e0d2c1aa835b06ba0e641cb8ae119ba10741e583ef1f72446c6f4903c80d723f45938acf065e53e408f841f0fd62bfc6658377042224040698fa71f56395458a89b100d61a6c2b8892f19d612c426687c9074228446be8b1c80d7332c20f8377043208843cb80d323f62a2c50d8a57161601ac10786b10d662d1c58e86ed1a424fa4271406b8c5218ec3088613154a1e7c72c86a500d6014c17590f51952468a107c0d30c7e184430986750f3e396403586e3167a0bac0e88aa521ea32a410749b195e223f4567832f29f2047c3f58aff164e332c10889011f562c547d38e550f2e107c1bb80d323f62a2c52b89b118da185433a8d850c822a92636c5d70c6e12c43028513119a1f245088d071a360cc42d58e4093631844309879f09c1240659188fd159e0cbca7c811f0fd62bfc20f8b271516286c52b8901162a086466187cb0dde0ddc88d84b11162034c88780b9092e47ec33a861319ba18fc5a086411b0a208c6b58cfc92032c8c13e8a8b1436295c38a93b116162404380877d18da1cfc25884db0f92302c57881750bae341c43e8331066e208c8fd8ef723aa19e42c049019646107c50d8a57163a3e146a385ed0bd6360c60a856d1201)) (q (ReplayFast.packedGroup 6 0x3de07b835f14ce04cc05280a3073d0f3e26a84d8873f11342464177899a1832099c0f707c60f5c531835f14cd03de07b821107d240e207bc0f714c60f8cabb913481ef017402f807f0102020c02d80f72ac605dc1cf8a8709c604ccab28d11083a0e4c06980a101460f2c09e8a5b275603ec1f88a6f14ce48b41e740f7873e2a1c27180d302660174041805f0102016c03f81772aca0284051870109ce34ac1e5846715062e9c09e80f714b5139e05280a70ef22a0c3e68884873f0fa427180d302660174041805f0102016c03f81772aca029405080a309ce558c377828b027a296c07d8a6f0a160e4c1f88a6727560e7c22c8ba90af9139e38080d30142028c09e8a5b01ee302c3a1873f09621dec84544e387d216aa1e7c4590af904ce1f485ab079e29ac069813301f619ba099c0a10146296c1bf8bd5020a04ca1e7c6310c7a0f3a233c0a5014e40e41088c4b0e7d10ae38487f11d990a8682b84e70aba1fe439e8f6121ce1614a1e8e59222105de1508a8302ee1c2405280a107d244ec145881d19010a861f48177014a0284145824313c106be3e088a10c360c541a2417782ee0f5c1f18a671b16298a0bbc1af04fa05dc1508d8b14cd0a860d7827d014a02840bb828b2072090c10882a10856119c3ca84e30b570e64285c41d2835138e3848e3709ee27b453e8a8a88cf1c2405080a7108e1dfc86d877688572dec314842b1c6d1196266861288571c2421542a1814a02841458243207206bc13e817700ba017c03f80810106016cab1870916f638dc15086290857140c3bb861f1c321892150c0d30142028c09e8a5b01f629bc21587c90e3a180c2ff86750bca0a84539442b814a029c9208a6b0efe221454143cf94de03ec52d41af8ef629ac3bc83e90c6e2a0c38480a50142029c81c851b042212c4625874282fb490c37140c186d601c4197912104fa05f401585ab08560d3c5ee8b49117e0b842bf89130f66253c45881af018200240f68c6a86f7284458e41af885622fc0be915127ee07b432980c182fa2d24170842b117e15fc2d5802b124e25b449189551226253c1a782251a22537c0608163010e06bc3dc42d78056244c49187b3129e242445885eb02c505f61a7842b06f600a46b6817d0b562d2445f857f030e0f3c38a846505ae244c932894f127a0f9445887a1082610640d780b50a16058a16bc42b117e1a2c1a7842b06f62d2416b8419016a432c0d788bf030e35b41f280e7126e30945ee816288cb0d3c215837b117e061c5a48d6d0b5617d405c846505ae432c20c81af0ca6058c4a6893b08cd119605c85f5030e15fc0148913127a119a1e7c34f08560dec45f8187005235b41e785f501721194233c3e501cd119621588bf169215fc03885ab069e24dc49e8c251226461c16b90cb162a1064233865302c50f3e2158d6d07ca0d3c4588b4900da1e5c215837b117e061c2bf83cf005235b40be80710b560dac2718a43162a4994a4482d721963d9c5118419161a02d437c86f7121a243c4a7893d12da1194285d23301cd138e21588bf030e2d242bf80290b560d3c8c391851226249c4a7893d12da2e44a6f86810f310f3e0be842b1ada0f94550834f06f622dc45f867501a64414a5b417d8b5610ac1a78b49117e3aa419a857f079e17c40be868709c635b41bd80291226249c49e896d0fb5138e0be842b00e23aa419a88bf169215fc2d586870056249c4b684e30ca6255c1a7836b116229b4285417d80e20dac53687eb16921f7421588bf066a3aa40be43cf879e01c45a487dd066a10ac75488bf0fd61a5457f8a7902fb201c0be8db309c607b48348968900f00ac5a487dd085622fc2bf83351d5216ac1a78913124e1ecc4a7895712da22c411284e30182201a34ac7eb00562d243ee842b117e15fc19a8ea90b560d3c21e8695124e30944b2895709c61e641bb83e3044a0024403c1ed29cd1e6621e842b117e2d241a785f501b622c40b181af0f311fae2158071116e21cc45f8675169215fc3e483351d5216ac1a7836b1ada0dec1e583e50052061c7b38913124e248c4a7893d12da2e442fa80db11621e64225846514ae316c5859423054203d47339235163911962328467077a3b0a3ccd15127ee1e641de43cf885601c445f8b490afe0cd475485ab069e48cc3438aff13fe28ec4898927124624f44b68a79079e35b41bd87db87ca2e421e7c42b117e1a1c5a4857f0b560d3c3f583ce8f73455c8a844e388560d3c20a8db30612455a1e7c7b311610df6381943280e31ee401785ab085622dc1a78b49117e1f242bf8675134e3c048468a031d760f3c3e6837d0fb62c1c49d8955196e0f7c5d9837704223fd45818bc901a617c488780b90962136c30880e715ca18a4499800d00e208921e7c02f211a3aec271842b117e1ee478088b7134e2c1440383cf0e06280c21588bf169215fc3e485ab069e2ecc1bb8b8305c202e426e84d5196e42b46129382900f1ee4017842b117e3c048468b050e063aec50184e3116e269c2f88b490afe16ac1a788b1100e2ecc1bb8b831cbe1ecc25884db124e248c9328ae512da24ec2eb86371fee2e42403c02f160a0f3e1e78b8115a91fae3298fb303da36ca271c42b17ba0f7c01787b91d76280c21588bf169215fc2d58bb305c232dc61289231276249c4ab834f06ee034c1088a3f116e) (ReplayFast.packedGroup 6 0x3b4654814e8297190c61084fd144a18943868ca88273016c01c8355169a31dc23190bf23ea11ac2d68f77011202fc05d896d1162399420d82d520f5045e4cd817c80bb104c20d817b210500fe2f28d3a807b38dc32280fb08c900ee380877b1d0100e609c803f14660f542a08a2f007a00ec1d4839f144e03ec91f845914ae0d2c02e8a470072293c427939d243655dc45a92831a7d00e608b803f14660f5401e80391ab1045e515803f14660f540a5828b145e04e407d83f500ba291c26c866f0c82045c9c5939d182641fa145c5ab007f00fc52b828b00ba291c09c8641140a3c94051403f80ba291c01f86370c7628dc8218a26807f0eb451583e902960eb451583e900ba291c01e8039007e0f5c8218701146e0f641088d590a2e293c25887790e810f6601e803905110f5e09c803d007244f41448a2f04223eb21d6c05d148e04e41d68903144e0f5c517933b267e112c6008bf4875b017452383ad267628bc1eb8a2707e642d21ebc3df073d0eb608e828a827304e4145c3ad144d04e609c8a2b0516295c51d805d148e00f401d866f146e0f5c521877d169e19fc51943d78c6200e401f906a82970e7c513413987d228ec02e8a47007a00e41448211027228bc89e8d59149e43a48078a5282730a2c52b81391466114c47086b100ba291c13e83d71b5a04744af83f1208609bc3139339037e016428180ed02950f5e01c803b06fe1a4a09cc03d051604e452b428b87b228ac1458a3307ae00f401d8cf085170f645158a3b051628dc316805d148e00e401d90430d2742ec513457d89fa1c0460c877b10c61dcc9a1957885170f6451583e9147615f40178a3f0bca0174523803d007218c414482110516293c2fd8e3f09623abc52143d989b228ec0178a3f0cee0f6451785e500ba291c6528a27169e16aa26cc05d148e1e043c18a4f051628da1ecc05d148e136450a8a330cde289c1ec839e8cdf1e0c27e8643022d136651d857d005e28fc2f28a370c6213642fd457d805e19dc51f44d980ba291c25884c31be6290a1b2c8ef11da502c465405d875a289c1b2805d14ae00bc26c83cb07aa0f7c1f48a33145e28ac08e835f12be09dc73488cb171e281452984e3934e304226cc05d14ae15f43378a33224a1bd45c08a4a875b0fac1cfc039007618ec66a436580ba295c527857d007a00ec01f8daf0eaa1d5c52588ad103a2e044778a3308960eb2145c5090c6e274202ec05d14660f5401e805d146604e601d84590755017602e81391455017602e8a37051615f401e8039007e14644e88c2b18821d5c2e28a4f1496290c40e87f10f0e227a070c3f306c90176070864302720174515413985160fa409c428b81c218a4145839f0c5a28ec48184db09ea437c87d439f8c6e28da145c03d007e1362070ca2701c228ac1f6863b027315f401e8039007e0a2c1cf8c2b18821d5c1958a4f1496290c40e87f1114222943c28a370b8a1462070ca27007a00fc3498a2f1882038452186290c7a18d451b8a3b0f12569427140e187ca00f401c803b007e3104521839f185604e45278a4b01c21e1c38187f11476380451b8ca320611a4e34983eb007a00e401d803f188204e479c8a428d2700f401f863d0c6a28dc51d84e709b115f62be8a3307aa19ba343c70517fd19fe22c923e8cdf00f401d92472249186e31f90fc8afb15f451789db224915f62be8a570e8e00f401f83df1882290c89287570a821bac37a881d149622d407a8071083e03cc59f8b848b570f7c2a0457d91b223f401f803d1882290c47d880306d630ac5258703065e1e1c7e3455d846e00443a2450ba12208d472c44e39856292a26ccc4114850e7e01e803f28950546383870521f504ce1ab950e82270d7c134933f07de4cec5468e87072903de3a084a31749029e35880a588963a22051c8cb272d01463498f6e804f016c013901900a1028602d802700722dba041c4fd19f5020631f84db14b101fe153861509ba13548cb900880bf397430a405b80b6299c2268133275501761f9815080b7016c5318133073d016e02d8133014a028c271848c80b7136407b8a5f026602840518a5b0a16296c26c836b073a04cc050807f0146016c02e8a6b014e04f409d80e9016643b4089405d94b6136409980a10146142409e813b016601fc040805d0106016c02f80f714be041499d8a2106d60e7450f89e302262fb44a189470486254c80b898b188213c4006849304461c8a053c0a1014e130c28d450b94ee4abc15244e787de1e2481044d9a89a18a407b8a5f07de1362099c0f714be0f2c1f583d514b6299c099862909b318dc0a88a6a82670f5453384d9151600bc0998a8307be298c1f58a5b12be36b4236867f24ee2e3c50289a712d5136607b8a5f07aa299c1f58a5b07be298c6d6826512be112c46c80a3014e2ff4373896b14e61ac433a8b750cd904ce1ea8a6707d6296c05180a70dce25ac35884d90afa19dc09944d987aa299c26c913a89c7112c4af44d9903a03dc52f80a1014e20844138a7f14f609a43848777187e13a43c190d888cf1e246454133940a29ba07bc07f01020174041805b00be03dc51080a501420fa4233828b0266298c1f4903904220d7c1f480a10146506c20e83990726034c1f88c3314b5119e1f4839e87c71ad49034133849a299a07bc0f714c604cc1cfc41f2835))) (q (q (ReplayFast.packedGroup 6 0x3d54568804b190a2b7c33d8e71117e4ef43f487e703020f5c4a183e6990b212447b8b97190a23ba25bc4b70e3d3bf684286110c1a03bc07c84dd0e0e39ea177cedd131a153c1774d918c8a364277bc7790f3d3ba68ed86110c2a0e0431f84e1255a51a445a4ed9a9fe2e3a642c02f0fe621247698365002e1c3c64294529d9b213c3bc8fba8a7713f429d43178ef23fd4427831697732ee448a425584aa11541d24ec388ae069c2444eaf90ee29ac0d4c4870352123a754cb7927453a9e2e886db14861222490c3d5069a0ddc91389891dca0f6405989209d4718ec31b8a9d1e3e2ba274bc861119539be1a691709bab175433c8dd49cd302244bb4e6599e6091409c4e5f875e48945d549958d2a265271ac70d0e1603b471a43a781660e9a6fcc7c11bf22292300c02d00521802727c93b0b55328679288ca85bb39c445f8ca105ba5042512c1070842108c5124195832a079a720c8b10f521eac1ad854f0a960ae453b4e298d2a25a270cd2931a45385657e89a71c7d380628b899e9bff131c3914df181aa22d26e9c2a5252d1dbe017870910b21dc43b784fb09ee374c6f4c31d1db137960fe82749bc3012c85d44a58e0a129439e436186c238526efc69312a1372606d80e314ed36fe3ed8ea6928b012c408894507cd2aae6a88d1b155536f61ea8adc82d305a48794cd195320f946684169904e05a26dac4ff1cdd36ce3528c2c9b23136c0a88e009b0b1a8c72c869b058a43d22efc78b0bbe151a0c6c14d031a0342188c05307ea3a541884a6788c625da4a2c9450b550bbe40f8edd1fe6299c39442b385620bbc1594d818d6a1ac45798a99140a2b526bfca6b232535b6416867e9ab720747774d3f848620740a2419d833a11041ca4c538b562f5c12b4851a0be2d1c5ea877f10a2314a1f3c1e107ce42ec99b813c8b7b16f48c54d3b81ea048c94b4d2ba17242c2685c463138a1fba67fc1df03b223ca67ec0f5079133ee3518e5911924eba285c7890a1533c63c490ff0a170204605850a99d718fc255853d05523c4a66fc6cd1fa1337604d88551c7931ae9a58c6b01d1336e114948299ab0d7c5ae4cb787ea4e623aec75d196d333e0488610996f4e7c45a4ca5918a3e845aa4ca38c82028a64cc70b19bd32064c9867e8df703ec1fa82370df531f640e8ca698eb0bcc6f04c6d80ee03fc1778ba698d724ec1ec4c1381f60fc43208c1298b72a8c3fe804b03ba03a262cc78707de40821c0c46d0701312e1309254988f1d0c8848744833303f472e819900f930fe3818f610e8530ce19c8aa69843110c3a14c1f9bb22aea60bcbe110a6377c00b4c158f0a4242604c31b174a341a5f6cc71159d072e0e58c9297bf48c43114bcf95363c0c6ad4bb393622ea62468a3f091d2e960ec89b0974335bc588460f8c8a183a5c9d38d15612e0e38887c48ed32ffc7c888f507920fbc3b4827496f31c1438380ec96eb03f403f4b6f903a329ca464b6d817e043a5b2ca1b141620c45074b61838a0644964437b86f62c525abcb1525de2c725a7c82b29a12d1607a822d04660fc45a0cf2f252d2cae330865d122a19f41ec4a8b83be07649d683ac950f1a542d54a8387220e3415a4a7f96fe0a6253dcea315ed29e613d932e94ef1a4c1d642d78a820eb2099cf090e4500e601c813280b700e402d82d68f67016c3d94a7380b6499225ac03900b612d2537c03900b64192005c03900b6002a536c03900b6336a535c03900b63642533c03900b63e22531c03900b64032530c03900b62f7a52fc05b0072393a52dc05b00723bda52bc03900b6408a529c05b00723a5a527c05b0072402a525c05b007236fa523c05b00723ffa16cc05b05b1290e02d8bce947f00e460449f980b627e225dc05b007212ea39ac05b0e6928ee01c8e2889d700e402d84ea92f3016c01c89788f7b00e402d87bc946f016c01c8e409467016c01c94f4945f00e402d91ae9457016c8b04a278072342a512c03900b64152479c03900b623ca086c05b0219288601c805b29c9287e01c8f8c93c7016c63a49db80723dfa4e8c05b1f7d086e02d821a937b016c01c8c1e936300e402d91d48ea700e43a943b380b600e41d940738072016c039430780b600e4183499b8072016c6bf43dd8072016c1ee498b807247124bec03912f925ae02d803923b1256602d8039193124be02d8039277d24ae01c805b1f15249e01c91bc924b00e402d92049247016c77e491f80b64b6a48ac0391f65244e01c9270804b00e402d8024825b00e402d812c806b016c01c803488f700e423d401580b600e400a490f80b600e48c8473380b61cca486c05b223d242602d9182920b00e482d490180723f4a469c05b1fc9228602d80391f29224601c9016800f016c01c8006910f00e402d9024908b016c01c90289043016c01c8f928f4700e402d87a2900f00e487c47eb8072016c7bb47db8072243a007c039001d1ee601c890c8f4300e466e47998072016c7d7469580722422349c03916c919fe01c805b168116ae01c805b1bc9150602d80391255145e01c805b1229136601c805b1249022601c805b0111119602d891288c7016c493406980b601a21ecc05b12450f5e02d8b6c875b016c65b439f80b6298214cc0391dd10a5602d8b44826b38dc1af87771ea204d414c829507350a2e385870d1d1505ee4de8b10829f) (ReplayFast.packedGroup 6 0x11a461c47dd836e15023d9c3d50212373a292c6370bae34e468344fb8e22016c78d8ac280e3328403843b591ee301a038c4fb04d22abc1f484fb04d22abc12180711c362c1c02d833915860d7c3d988f5050e112c1da821116664e32038cb0909f609c4134807115860d7c5848c111982269c3e48b7b160a2d443e6803b160e213c4f28ff50ef210bc11c8f971c7913ee27d8b07109e386c0a28b09160210946888cc1160a1f2429289ed0b6e24b227dc05b15860d7c27d83cb07d60f1408e8a9889f7016c56188730f6623d423683810fba1c246c489ed1b1e1dc427d85b7125a1f1c3fc88c7015653cc3ca47dd80b62b0c3d988f508961f746d68a988fbb016c561887303c24c0c2448aaf083a329ca79821101291ece02d8ac31406207443188650702005c99f8119155e2a6438cd193260628fc7d841038206005a0eac1d5021204da36cc06d198118f648088b106a628bc2facb5f0bfd06b6226841f069a400c90b8e4906ee15b420a80db035a058c458894d0bce1a522e4c63d18ad1706377890a82b7056c977417782ee24322aac177199d073619381cd0b82005a241d0bf237e041c14a447f981a333a188c3910c21089611283e9155d089623f822509062c0411b8311116e269c65894f289070c44579862d116e269c1128a03233e22ec3ee87e7117e0f2c20e84390906155403484c3133e05f22aac5fb0c06034c9a08fda86230c4423fc3d515a90d5e33a939c862308941af8357160e0c4411283cb0df649a47468b0086af08941af83cb18b22c049768b0514462c0c37683eb153203ec9348d03083a084439184b1192d0c461f58a98853b1bb44618a46853719141888fdc844b0f7c56140458f1208dc7548c8b008900c647f8030834b4b541ab83a4830f46b42aa8a3682571e24ad2405b869e107c09581a508a62c2c2268ad5089e114422583df06ee332c0608a0300b611fc19c833705362abc35888f5103a08940c385d7100e2b9478f8cd0830f061c43e42258c6e08920c3ca030dd238cc0c387b308ca22c44d685f50d2d016e20f812b034a114c585844b07be123c02d86b10db21b5c36d88f5103a47da14dc47f06720cdc17f8aae80b7016c0d2844d15aa114c585844f08a2332c1ef834f083e0ddc095836b1406123c0bf81e105362abc5068807110632ac14e8a0116050a761a78a0d07be107c1bb881f1d5e20a449c896713362e4214dc48f03c22a640bf8715140609f46638b0305360b84169887f083234dc535429b900e220c4428eaf1296254c14e405b834a113456a844f08a20f7c1a7841f06ee332c0958a0316020a6c526821904420bfc0bf847f100e22144fc87df0e32259445887cb29be02e402d42ff94060c6c12d8225844a2b9212dd1131e49089631d8f1f1531069620f83df09120d3c1bb817f02563e7c24392271996280c2098d6903da069405a82ff176a058c4a6894f12aa119426c82250b92096a095c41f069e0f7c0958b0b08a637bc6388489090e344c527893706ee001c6b481df03c24282095cb0702561ac468b412b960e107c1a783df1c822e3c56a844d1d86332c1bb8e491b9e489c24390d504fe02cc0958974971f2e3c0608b089c8303045848ce1171e2b52705c96f067534de05a90a29a2f107c1ef834f10e603046658377161231c48fd8b0b02862b542268e491b9e489c243904b04fe43540598975821e0cec4ba8946828723dc0a18c4791962e3e92c8b8f07011c7650182e1075a1c7448093d695271be434a4a8d807222c24fecb1d005e2c0a3cfc5ff18f20392046c77b0e021e7c60c808d03923b3a4f8c3bf15191d7e383875e921b183430884d71aca01f2479c63f03ad23c6458835d1c810a8e412867e83af2b440eb8adb005e2b544fb864115260a8c56e85d707d6078401b831b0cfa19e435886b30d6e23cc4d88d368547190454982a315be00bc6768ad4854723dc9af8abd2096112c60388f113fa0a8c56c4685a6be37720ebc641188e2aa40178ad50c5227dc5498d1715b218fc568868511661c0c3878ad71c162b7c33d8e771ce222fc56e87c90fd210744f886b105461b8c370890d05fa075c2e5854093e321240178ad50cf623d422583eb2ab2078401b9049294a27c42464e0b805e2b544fb8c8507d62b740f08d6f28aa375433e86b10d661adc4d88a211a6f569c24646859552382c56b8f350d0a34dc56e4a31916a23d43e087bf19ea082c0ff84d5019a189a342c02f10921e1c81887f114621b343424f3595ae2aa43588f3515ba21243c387f111ea1f0439f946d01553cd60178ad515ae175c35b86b313ee0fac0f080370cea19ec33e867915be26c48f390cc9c1700bc56a86ed1e6a382c56e85d7116a0d2c01b864b11613cd60178ad528aa2b746428c6315bd345e6238aa90e12286468b4db79c6e150a68bca93005e2b5431489f715a22d6c68b8add0bae37541f581e1006e1b9c33e86b10d661adc74489b11b6d345e0178ad511ee345a784c6ed188232e46294c47988e382e0178ad5190a345e6768ade988f345c56b802f15aa311c3e487f91e11311e68b8ad715ba18fc568870304fa18a42eb86411526012c7fb8519096213a439e8c470f26084442c93950486382a792c8070dcd3c267388ade9a2f18fc7848add15a2345c3208a929e1309f40178ad50c5227dc320863f1526)) (q (ReplayFast.packedGroup 6 0x375c58383cf02e22abc11b8577181623543a184d313b105c622683d514060ce451a8b031c92292467390dd048609242108807232620747f4414f9616053c54c8d97155e05c45729577160628e456a81d592be0e0408e86cd0add05c65858dd7160e0fa450186371f32175c91587c9103a235433a82a70dd21b8457981d903be1ac42d688f50d82112c4d989bb136a289c28b8bcb097212fc41584f30a25053e6eb8b07140618ec1f581e1017a2abc11b839929e627bc0698ad5160a11347248dcf027a0754a78848d0486041c024832b055e1df43c48b0315ca094c2758dae817b078431d8a03012b4c0c7d8844b147e1b9c6ad9192809f013c04a84e31611013e04a8af3009e2a640f083eb0c5a016c56188b7017a0d7c56a844d1c92373c244848d0602042421082df1af61ba42cf890c817b0254579804f153207841f5862d00b62b0c5858a03017a10748cb848f091215ac181844b08a2113456a807116061bb40a18b071f620cdc55783ef07860f040828243026e1d5417f80df121102f604a8af3009e2a640f083eb0c5a2c2c50180bd0f9234cc46a8b070cea1ba443d8ba8817b0254579804f153207841f5862d00b62b0c5858a03029e2c1c0b8821112220e640698137020a061c38f84c5097a02f42f98b3d0d6235ac0da8c270d822c0c4dd8b4f0a2d02f631688b10bfa07bc05e868d004a28aa0c3c8ab23c505c6583809515e6013c54c83eb16162eac80987211a922c0c57288ab115a05c40388ad5030e2abc3c1844d0501061e6a88cab0b42061a0a7c8f71a664bf447187f322c62c141088d24809f280c04a8af3009e0b8c1ab8ad5161601c458186ed00b62b0c1f8835f029e0474107435787aa0d542268dcf0912121c20a8413034a077c05d82d1176a340454542e39616016c56183570f92013c17186eb115a1bb4377817116062c140388ad50f820adc97b43578f9215ac3f387df16122c1c8cb8d3285c70254579804f05c60d5c2f488af00b62b0c50185f709120ebc54584148bef112c4af844d15a913ee31692c103be49443468b090912123c37486b1089621ec92c8b0686af0b8c04a8af3009e016c5618b0b11620d5c1aa8ad4886f0f64517893b0f3d0d5e3168f71140601c45818dad12be090c225838125de122424383af0b3207640ef830505ad0b8e02d8ac316160f541f48ad5155e01c458186ed029f36b408e824304ca49dc5df404f812a2bcc02d8ac31616107402783d507d22b54557835f00e253cca138b03042208a43768bad01da2cec572404f80b60254027814f08420b7e5858b09083a19d446888f7160e23543e4809515e61a243468a03075a0b7c22286f314890b7e4b28c2514060b7c38f84bd0ea50b7e45686ed0dde2c0c0388ad5089a373c8d682bf00b9053e04a8af300b62b0c0278b09083a04a43168b0b1406108c0a7856b1ee2131445585e90c06039449b890103d20b7c5728c9b0f921f7c6998b0685bf2bcc31682df1c6e32a41488bf704223a7c581414f812a2bcc02d8ac3083a04a43168b0b1406053c26184bd08420f641d6893b17960b8c2fb80e5088a02cc3a98dcf0dda2b540388b0285c72b94579862d140617f448081e905be38dc0768ca9284e2fdc557824716050b7e3218b3b09ea2b54312828d820a373a0a7c5fb0c0622ac2f480e5127a119416f82e30e49013e0948af30c5a280c7528437087222ec3f383d91276013c2fd90c70c05013e56181291b6222ec0278aaf07ea10dc50184390fce01a44cf83ad160e18b425884c3097a2b940be80530f16074414681e90c86223c0a7428d91761f9c48091e50f7a17f2027c437140610e43f38069133e0f6448d82250c5a013c10a871c809f40d40be804f090a0a3204ac0951612109402d8ac309f602545848357117d13ee04a8b09044a1b7455784fb00b62b0c2f88a03153218ec0f092b5126622fc33a86910d1e0f6449d80e900962b9431f8554926702542128b088dbb0254584805b0dba2b0a498c0fb284d1b7613e822514064e448908c111982109433a868f0fd20f5c4b88cc503c2485436e86df153203ec14d8615209a2b920a4c70d029113ee38a809509f62d446608b08812b2c2c02d8ac3012a1bac376817117fe2c0c56a88b507aa38dc2268c2904863fa204ac05b158602541ea83e907d62b545578b8f1531025638a8b0b00b62b0c9af8b0712622b541af8bff139e0fbc5c78a9903c202541c99483083a24cc92d8488812b1c54108820304661c8c04a8e5909623c5c7164b8f9f5a03ec10882330e46396468a49cf86be280c5578b5f15323eb407d83f1139d2d7e19c863b03c24c0c7d8841d147e221468c86e892630d54498493381a603ec54c863b1cb524c6585805b15864d7c5838a0316be1f2c58284fb116217c42268e491b9e02fc4988723092e2e3c2448423126627e25c7c7df0fc2077c54589f9083607cc34949319b9e02fc0828e49089a17c410881eb171612444984b8b9c6e02441cc902b01a12d7e45885f114061c7c24b844d1b9e069405f89309667527c2634a0d9c363bdc1da45c78e0a171a24dc6f5103e2e2c2ea85cf1dba1eac6d78b69093615440f989949263003c498499b86a61a524bac17f06ed25363a887570dee13c2486c6c109b226da485c63721fe2b923f2c0cb195110ee21d87e51a1d01ce414807288d3) (q (ReplayFast.packedGroup 6 0x23d4a3687f10e061efc1be80ab0e7e1d0c7f88785146250f21a2c9a728c108be3f888490e060d9447b87bf06fa00bc02786b111961b34117831d239605141a2878520610d1672388a30f0e15141a28ced154515161b58d72868b318c58d8acd17fe34d218ac785005e0c542c185af094a159218ac64311460c54173834500a615142a384f9239526ee654862686fb1fc41be415b9626056c58d49b593f24b520adc81d02b526ce07580d092672104489c51713a524361f58aa48c6b18d42fd85fd01be28ba3b1c07700f62a9459487631bb644423b1c7c9163a2ca455d8b23185a1d8c59342038c260e541cc84a7040608cc654812307f5242e4988d03273648ea484c26906ce1c0483948e398222b32447c873000921be15388d08bf323b42fc88ca908724ac32e401b80362bb2408c02f009d072e71b873909ea072c5e04481871212023b0c7611e791ef60ef8ba48cbb2cac33c865c8f77187c0e586248f1722cc71a472595622a6c31c8ae68e3b0d3450f44118dc21b8c2eb8410879b2b041e68121244205a477280e721da043a2acc7bf167e156452c807c8dbb183477d85950b0e1efa369cabf24562a9a31cc6391bc11a463878d3a8c9f26c41e6848f29e210c416b45f79cba01fa2bdc54f0a9629da27dc6ef139a0f6423e87d50a96210c3d443e1865e0dac55d864906aa373c7d488b1020a17942f687bb0f421ee45ea8943127a2bc402c863707c2012c0f08d9f084603a21f0c105154a043c07d8641029a068c954408786aa3ea445885ed074a373c3d0894312ba09640438e9907c2043a24dc02b10e6088410c821f183e138c24d949b17fa2cdc570841f1ad22c8c8fd81611f52298423e892a89c7138c45886ed1bb22c72271c5e5122a17ac2f689730f7224f420f8cc506ee07840ef80e6893709a43c080c50d6a2ff446e844b103a1dc4459870d090b1c2c1e7c123079105de72c817687570f7c32743a7904a53421abc21f23a638741ba818513f10cae19c93e9091e06a40ef88071afd01fe30a807f09ba1cec88842e387ae4afa112c8291e5902fe05f87ea841f33e412b81f3001a3392035c12900d64db2038c071126e05a40728185243d05a605b83a680e325042a0910b061e0eaa02dc62d0bfa28242f487ea809f013c02d8ac300e20f541f483eb15aa2abc54c835f18e21ac408e8dad0c4e4cec121816918d213a45818c2b160905a6580805b158631c435882e2822b0d7c8cb89a514d101c60388b0900b62b0c02781150c5a18dc31d8af315ca2a6414d803d1fba2abc351919716ba399456a4115841e016c56180711612013c2298a03044a2bcc7be8def18e220740b4832b15320a4c56a835f07e236b41ab81df022a01e403d856b04ba0e14243841d08420e541d68b79124a4844582438588a6244c242894b07ae0b44861411587e20d7c8cb89a502290d5e244848d0dd210742108423149e0e541d680d30aea180a195c81d08a6280c0f08d2d091a1ba4210842306560c1452785c5100e0eb458385d110062b943c288a282d3013c1128c711bde083c7be8af308a6280c580816903c234b424684210846293c1d684c51c66361a0b4cb01009e31c435884531bde083c7be805b158601c45848a9905262b541af811d1b5a0b8c1f88169160609bc5288c0501d905a61f88dad023a20743a38bc702d206c47da8b05040a3bd2171cdad0486047499d8b0305bf2fa46204293983a0d5409c80090fd5089610780711612016c561804f08a617c47be8def18e230741128b0105262a646c0939b1cca2aba149cc710d6237bc2298a0303c234b424686e90842108c1828a4f0cfe0eb475391e92059089602d8ac314060a9c87f939d15ca2a640f08037091a3a9c182867e841f01c4584804f08a6238405e84230842107433a805b1586114c50186b10d761ae436986d71bde12341828a4f0cfe16ac49b896f075a234c5e5857f0af62bcc9ce8a9901d2083c5808a1116062d1c572903723421bc4279420fa19a43fc5828ae51dc60a4a05ec45324e631c2038c04f08a60894212927511c1013e02d8ac3009e2c0405e8b09041e30444d380711cba2ffa038c0bd1612016c561804f16022c2c1078071160630444d3867512161a3c890835f044a280c1528615155e136c26a8ae505be2a641f8932716810b7e0f090b71022012c95a845122ee0b5a107cad5017a2c241128a03084a22f405d857f182105c60f08b3d0dd21ac443740bd809e2c0402d8ac3140602f420e91970ad6083c02d8ac3009e2c0405e919705be017c5858171101a053c17f8a9903c20fac171405f854e137402f42ff8e0e1c045bc8f2f07e2374a171caf30c5a2c2c02d8ac3009e2c0405e817105be1c1c0588703160a1c0458191970ad61074501848f09120c0c0a18b07066e126c6d78d3109f6242216fc05b1586013c58080bd232e15ac20e8a0317fe083e56a83d501770d542268dcf08261054244848705a202ec5454171a32e20340a7841d0e0a134c3a1873d042208dc1c58aaf07d205c4583833914924e341438ad50896090c1e0417182861de473c8ad4829f22cc71b83851d2502f65858dd7160e053c459834b06be38dc56a8171153202f45578237041e2dd460585c6841f2a640f0863b15aa11341ea8a031b9e1234a788489020a042419b8423100e1b9c35890d082e3) (ReplayFast.packedGroup 6 0xee67b38b2d078e09941f58a9107724a6c07a86a7159e3d7447a46a7965a3d9c1f58a910796047407087b721260f1c1dc929b04ca090c2298cf909fe2b240ff8f4287733d9c596824307960fac548811d0f6e424c22583b909fe13a4917875489ff3d9c5968265023a189c93b90c929f22ff402743c787962cb47b383eb1522047435383c701ea073427f8627181e1ac45f6846d26e113fe59680f511660f2c7b383eb1522047407087b7212613a427f81ff070253e48988ac918aa3d0a0e6c44b165a0fac548811d103a073431385bf0702237ca7c47b784d24c541e388b301ea140c7f481cd0c4d19ce339804e856709a41b38c9105662d6473347b59b22136c3228a5910250c9e2df8a8910e20c9c1e4476b8c4e16c45f185068d4f04741f983c4890b22cc3868271090917be3828707024514b66548b7082cb03f40b243f9995226ca190c70919a50ab633d8acc81d70244075418dab5a1ba2075cccf20f2184a055c5ed0bca0d344fa8219122a25cc66281df03c2287a017c3f9031a3214055802f009e1e5c439852d01d637745968315142e2c4c58d8adf295a2b3420f86ed13ea086445889150826095419040eb862a02ac642818d07f221cc296802f009e1a9c3668c5f0dda09f44248adf295a0d541ea83a51162095412985e5122a2bf44b980eb055a1ff41d7876a81d70fe407580ab273a0a6c9c585910bdd1b366768b1a8d4f2c4c7808c108a5b00bc02787970a5a149c4d38c110b051a461bf8f1f2a21160e50b8b1316362bf437685e50c5a353c2fd88b115de12f4262835d06b63c7c34987fd133205f2296c27d005e013c18a8a1716262c6c566834f083e1bb41ef83771162348496c8ccb0bca17b410c89150d2625a44b9893729be33140f0914e8a4f3c7401783ef06be3c5c091904901a20f0c1ca81c527110fe6293802f009e21240558c85031a23d4358852d07f256f44af951a8a8b505c58943f9805e013c0558c85031a14b41fc867b28310fe6642802f134e19d41fc809b01d6212404b8531031a02ac1af8f17199e412431f86150f22162a296cced2929149e1fc809b01d6212404b8531031a3214055802f0896502c236831928a622cc38791cb0aca4ff42c3858326a2228c4748791177644346548f31134e0fec1ca946087f306340558849119623d41fc8527002e07242968bbb0f2114b642488cb11ea0fe42938017039203ac017852d20a601ec2c18e3c8a5b212447a818d01d61efc3e190b119a60b9c5f188a28a4f063407580ab109213e42db85b10f221f0c45182e719b90fe642488cb11ea0fe442488f5031a189c1db83bb116a1c4434843f9981e11c20c6c0eb125a212438487c1005e063412e831d040a01ec8298fd90f020b241394345a8320c560178ced009d0b264658cd911e90636075892d0e12321405589ed243212a4017804f19da2c4c55c8f63159a03e671b88b481d700bc3fb80eb16b6224c5cc89e104ba2e7a075cec50fee1fd43e48c850156212407580f9031904fe27c84f5070233f207cc12902ea00bc02780f91ce2285c5898b1b15be04fc1178a110be217b42f584b106aa4e2c566841f143d04fe57e85e5045d03e6017811d05924ae445a834b01ea03e44d3802f009e330409f86ed162503e632080f91ebd0b2608e8b81005e257c6d688e904ba1f1c8298626831b03ac3e48c850156212415682c917fe0632164c849089623d446582fd0d6202ac64287c91d8a05d4017804f08a21b7450b8b1316361ff45518dc30dda0fac59e8bab0cf21b9c48883ad21321502156c02f009e0ab422588f50d624be463194ac855b4c2c73889eb16262c6c56f87fd1906397c376825306aa33841be8baa831b3304a3741658c22185431f923c81d73b146428849005e1c4438780eb11de112c156884901d623bc22588ed0d622e046428ec511661c4438781650fea1f24055802f009e063465486191b4e4c2c0f283150d4e0b240d085e5083a22f411743158c223bec33a84b1062a2cf454e4315942232b20c6c0eb17022124477844b11da1ac43db870f0e2222cc76280ab190a00bc02780d102ae064c0c683150c2a184431f8e1e862b4c2c4d3915d0591063676288b30e1e1c4406881930322212407588ef11da232c18c8b81172e1bac64280ab005e013c88289a7062a18940c68cd30a4e14b445343158c8639343c894a51bba04fe18a88b081d721246428ec511661c4438781650f6a00bc44a813f0d9a23d42e1844b22fa13e409180d50c4603ac06881570322064c30a89a70c8e26946b488e281d73594075864682cb00bc74586cf02ca23d4068844b055b359407580f1068904fe44b88930f6e1c3c38888b30dd61fdc76287c9190a02ac424802f009e005c3f88b13163604fc56f949507aa11341aa88b114221c842f28c831b9e12c41088afd048604146b28b8b055a486c1fc413f88da048c09f832925d215145f947f18f921b760178e71009d15160788399032203421bec8b11a422dfc2f6869323850c7e485939c845f2c6c56f8c45162502ae38188490fe21efc2a4837d005e0d9447b80ab045e026c18f91cb11ea1ac42a286410db91516017804f134e196418ac5e518222bf2117c8490fe21c0c3df802f119623d411791cb1a9908be42488f50fe20df438187bf062a16dc8be8903287a3532055c849045e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x310c65c882914062afc4da839f03731adc0dc439f80c200bc5658ac7013e2b146218829103a310406189f3052a0e7c7848abd03d20e8a4dacc43105231040ec81df052a0e7c2a089b51e11280e31b837d0ba607640ef89b112b71504330c9f91a0d0e8e4088cdf0d4e18fc1c0817711ea200446594dd0586159438787c0821b204404f8fe700c200bc5658ac5039a22c42f28ac10bda2b1c69089f3020a08ac2748c43188232e44148243021a0b4455e813f157e0df631b85d70636192c37442d18746074a086c1d903c20a54086422b8c4e2f0462886b1157e515454841d3916217b42f28d21074a094c349897b02162eac39187df13f2131c0ef867d0c6e3742085c3a504a648941be40c3813e2b14030802f15962b3473b881080c3027c4088061159a01b411540619022027c1dc806111ee21cc5648ac713e6030c45785e5158232540a1841d157a29fc2268a391c92094c2098487122a0ae44b9833a81872b1c04f83b9159220445e4806102863772030cac9158e2b147f389f3159630dca9f92ef0e4207ac0d98061143a26346a882230a9e25444ad85410d26095c0af84510bda0d640b4810b018506ae228815f082e1054243848905a20af4457835d03a606ac2bd8660813f2b1c501809e94ff1bd486a93b894d31bd44198bda940700bc56486f51022246c47b88031bae33bc72a819f00fa1aa471582f51406305467d85e10f0e229440e8857188e510248dc315159908ae15688ba813f2b2c56389f31022027c55f86370bae08ac295881d186e29a448d86b11b421b9c33b81e115821904548491b8e061efc51888f5287a33d2295c5d70c6e464c43e8883066214ac276823b0d6e16ac48d8a770f7a078488a952094ef1ba471986d38cfa26c2295c5d711060cc4a7191930c6e14642899115242a29da115cacb013e2afc31b85d7102214ac13e86d30a32144c11594e31106445490a833114ef0c6c37486b70d6619f4050422b90222b2c04f8ac70da636bc5648a690e0620741158a5383fe1efa369c811013e2afc5638acb09d213b43698c3714d208aa369c5d70c6e27cc4418e7d047515663de86e88477175c3738fc30f7908ae2958811013e2afc565881d186e1c0c312823b0e863ccc115861f116a1ac40668da10ab23d12295c09f157e2b2c31b85d7154e294c3698f990962207461b87c90a261c0c274823b967e1efc2c286c51169027e04f8acb047614ac02a8aa700920ee45638d590486093455e811d027e1892295c04910220ee40298a911e0e078409d813d020a034c30d8ac10cee2fec59e423b813e01241dc86290a5608ec0298a9103c204ec08288110c7e2b0433b8e9d1679027e4088acb077227cc04f86290c8618fc5488ac103c2163e33b803f0e6e0e8437480df0baa2eca11dcacb154e0ce4408858f13e6190c5298a91260628fc520409f9022163c04f8acb158e204452985c50a7e13a427c84f51b5e2b2411d8a698f9239c4079423b95962a9c19c83b9102208ec120cacd055a304211dc703154e20444f48241042228f42b282870f8208ec121824d1e7a08048e68abc94a72a9c5658cab23261f2440e8c370e061f041b28a3d13d223fa04fc8110f1242742a385c50b1a4224560862d0cee1ba404f90708b1f12c426d8ac10bca18b465e409f8f1245b484e809f0a8e13d403c858f0b1a1d14844822b158232a401f80d32345294605a89b2949718b47408ac092131dfc0a5478b8e021e2a1e0c77f06be292c1e283c107761c043858e8715020e54867890910124ff2525c70d04de41ca2bcc87f0af2220a484c3ef14462424867921300fa2064220811284cf099c7b643239b5a0c8c4af406180c601822acc70f0ab112561f7849480070d4400149d3a61234f20e5c63f0395052e821814a911b01eca7443bb876e0eea356d5b513a50bfe38282fe8c93192435646d18c921b42354c6490d51007e324801e803b192400e46718c9222320b9c64902e515a632485688acb19242b2416f8c9205ba027c671009d19b6336804e948b524c02747359f92013a331c663009d1a6634c804e8d3b1a7402746a18d42013a332c665009d059e0b3804e8d371a6c02745578aae013a34fc69f009d1b1e363804e8ac3158402746c38d86013a2b1c563009d156e2ad804e87a31c2c010850318610b661e88a4a82671bb4099406180c20b6210dcbcd0435091e0068246826b22cc09a400380061cd2045cf15011528be6e18eda945722b453f4a1fa4ce294a04ec5f10139072e01e81ca940723dc76c49f18c9238520a5c66f029527be1ef8fec8b1748f42c545c98f0e332203fc2a700fd0eee1dd89f087db0fb42e449e1805237224edc0f51c0506c61f881b09153163445449d3994e3ef225dc02d0975273e0168a2e939b00ac51549b3805a276a08ac3f102290bfe71b82fe934f23dc76648e38e1e36d2365c7830d950a8638182a088cf0fbc23348978e163fa229ec63f0a792256380909e90370fbc40d4871864a3ca2424c3ef19151fd633b8e3e8fe31c24acd44ff87e613fa022c3f500891ede42781448d4f1a8c8b44669805e2cda23ac70108e913fe08e87b6878f19a402743b987be0732159c3670f064c54159956116f907361f58a911ece2cb41e5811d1e3e1edc84983c7048609941dc881d039a4a6c07a875709d213fc990845329f1) (ReplayFast.packedGroup 6 0x26bc0d880ed196d04ce081809f06be21cc017814300da2c4c5908a1716361f5c3ea81330be20ab4465815b140a21547e88aa311ea2bbc78a83eb08961ff46cf8423148611944b8848d127a03a4025833b106a0c0497742ad813e040c017806d028604cc2f88b2116261f543eb8b1b142e21cc40882fd08da0c8c42b8bd31546370c3fe88f51e922ae4358951b0cfa0ab42328243127a4bbc62d883312f904ce0a1835f10222bf4099838102b6257c33b88571dde546a099c81102862bf42f28b1b162600bc50b8b211c1a21cc2cc862d0cee22c42c185fb088a0d7455c93bb0265056e4658381002e23d4092815a855b36b455183eb06be204417e846d17a60f2455c81050c7204dc57780d3055a2cf4374817d0b3e1adc70042ad8cea19dc8808afc85471adc050426d90c610bc2d8826c84570e044318ca1045508ee00c8afa8207027c1af8103018630f41c041038476040a136c4750ef2541c66e423b91ce23a41c0822b8a0a2fd431341a98e1a1c2c1af83f11e5e4c543c54103813e0d7c061cca122f223d48088102811b1af45514031959a0184408808d055a00c4a3d409f80c2030c55f81a907721e0c04f84fd14022af409886431eb22fdc088c10502360ea49918110835308ac0d4806101862afc04f8811175e13f477388b10bca2b049c28865067e09b4788852d026108ae03080c3157e285450041a980c2030c55f857d102201840618abf0ef600ec5608677035235ec548866f0bca1c0452585fb293e00fc38a809f157a1dbc5648fa9196a294432d41a981862afc03087010ef60ee404f86b109fa15f43b98abd04860ea40828ece818706a43e4881101862b2431b806113e639c4566822b1f8608ec565880311ee20245628c070fea2b0464a8db31b823ba211dc6370bae3e0c11d422b902206a43e486371ce22b340618ac9013e3ea4030874713e61ac435b86b31c362b2c2eb8d071f320e9c53182410b56245c6b78bcb009a41820d4c06103522b2c11586b11c36246a115c1a9159608ac31b86e10b8a246c03081a91596386c47b8c0726a2232a115c8110cea34a415641a981862b2431b83b900c21d1c4f988110bae08ac7e18da106363e0c33b81d903c208ec3e587d103520f5c03488231232260c915804d1d7908ee60488231a3508ae31b85d713e61adc359822b1a0e3e6453183a7122e16ac5e582411ade08ec026854b0b02146425984f2848319e4369422b8d661adc31b8e9b159a175c4f981a90dd229dc81341a98fa21f3c0ef8cff07ae0a8a061c6370a120ee4030874713e6204446c8797005e2b2c2eb80c311fe22dc0d486b10d6e1acc744844b04821f241d7822b158219dc3fa87fb0dd2077c685422b80c21c24a058859005e22d4115867519463662120cd071a360cc451b422b8f822354a0580ac835300bc06188ff1596018442c87091022368418d86750cee07845608a91220a22d43208ca50c1a1f0459f820b01dd030e5ad8060813f01846fb80c3013e0d2c1dc8061102255dc5648acb115a27cc56292bb19861c8425883a7045619d433c867d0cee2b040d487af0c9a05dc8868abe835307bc16983d7139a19fc19c8403035108ae1d388ad0e4207bc4f9822a847718dc2eb85591a0d08ae661835d026607342a7854b0d2a003c2d589830356149426341cd915e22b43d7840f0cbd04ce31684bd0e6e2a1a061c8af00c227cc408802f1592030c560803f0c5a19dc05b891b1c361ac459e865924a21b84072854f0b8a24dc4d38693088a2b12061c8110482050c342409f915e018440885990d66027c565802f1592153432c82ad0cee23dc5608c0707021a1204fc061013e2b143808e44813f173c40886b3115e22b404f8721110a32ac43e81ef066e169c32c90370475027e38a8873069601845bd953e80c327cc4088ac7013e2b14030802f1596030c099822510521acc3ef87e125de310c0fa85a309de210a099c0c3115e01840178acb013e2b140e68797158e3f9c408813306b206cc38f8885045601062ba81d90dbe1b6c33f8659132601021acc133018601840178acb013e2b140e68ac71fce27cc40887df0fc20d640ef83d703b222bc33f8a6b27d2220c36f86db08090d6606181cd045712341ff848e826708ac0618061005e2b2c04f8ac5158e3f9c4f98811066e0cc419c8aa707461f7c43b887b0f7a4bbc62181f509e216ac629895506b20a54249813289e308ac55f80c310221adc3738f071e3e37721d1c33906620cdc55f88af0e421c7c0f784b1044625444ab85411302076435b839f0c5a2b043948bc522190e7ea4f86e3047719f44e6422b818601840178acb013e2b140e68ac71fce27cc408852b103a20a441581770d621adc47a8a6b0a82112c4a98e5f03720ce443b90630e4106e686e866082ef175c31b831b04763e0c0ec895a821b00fc31686770bf612f439b84f1136a263c4c280d90a2e27e40d940c380c200bc565809f158a07340618ac71fce27cc40888b11a4217942f68ac1021a0e7c274822b0372280c55f8cdf0c7e187c46586cf1d2e26d411288290b9e1f2497791930a62090c55383a302ee2af4ad1844b03a526d64da84f0940727cc295837d0e9a07841d48a91023a2af24dac987131e1e845c38516837320440ec81b8873f20442f28ac10bda01840178acb013e2b145638fe713e6)) (q (ReplayFast.packedGroup 6 0x18fc35381cb044e465c119839900ef01dc0a04227902a1a1203bccdf0d4e178c03b878f1b3a14f41138b2d013e034c6f542278122465c78740778d4e18fc03b82c1232e08cc0e5853d09ea3c4c154839282831a9c66f88f70bc618fc5a386230c3e13d4798814100ee089c14d919729e6462c7e6842c82832d1c47b878f0c7e188c30f84f51e6213a470686a719be178c0a0836b0e7203ec8cb822d1e1e015497883b70a8e011c47a84b1103a1c7c3a78b0c8283034c04f83b91bd501de03b849f0582188c8ad8f3100a61d940a0822704be0cf4155449f89ea127c0298f1285832394465833d13ae1af416086868d872d1c9c2886513ad1af646588e911ca53ec4eb86878192348a342c07d1cb218440cd88d48cc32ff42fc465b899a3262326c69708ca26b22fcc69b11b223f461185db919a234417c83c70cda2e5483e45c58f0e383a131c0fd08ea1df46f984dd09aa01f4048826318e9170e626861e8aa31ebc3d588370aa116d671b92ff012116ce45987110e1e42922d8c04f078e071c71845af8ac61c3c3df458d8e1a3842282c5050b1904ae0958030858f09dc2ad9119009e0f1c0e382c68b4f1c046f345a3905e35b22c6c5b318c109de384885b04ed160e35883c68b031efc2ad807c8adf1904202877d1cb23bf2163c017058e1fc20b3c1670cd9159e43295b48ac31c045f0453f8ab60f1a13bc5610f7d054631f910d271613f45a380550a7e16342d985e2810341646a5403b86d63d9a018c03b0c7e1d7c30d87891d021c1479886230d62481c678863f0ebe186c3c48e810e0a3cc431184db02a23974459910d01a602043c48005102200c4465864904ee165498587451bba56aa2acc5e5078d14c611b83ef288514be9408752895f1c2c257452d8e021de460b45258d6219b228ec4b11bc513ce46a84f1888618521fcd38b09aa38dc320938b254216443249163032608c41fc44ef92064b2c50244e587e24a440d840c38456030a021c7010efa129c653826916721cf443184a317460e0407a8043079109ce26f8c7f183509b623a87010ef23fd43db884f0e7a08c4139842f04da5644451851d1919132e380877916e61cf2259c7870cda19cc350869f094a159c870807d0b5e0d0c07f44a78e0e390a207c70509aa1cf2202c7010efa54c215ec2bd10850e8e35083a28807132c31187670fc910063e887cf07590ffe2ec86e08787389c3438d3a8753237c41c835887471a7c03e43599d62307433f43499d620cfe49288de864b1b1c361801685af1a3461a41a98e1606a40918c268593071c0b7426b878e52c40274133881637b4924866c8233102c2c290af295619b4888852f032238aa086c489010b077c0ec82d6808f040c09987c9013e0d7c408808505fa11b41918bd3021a056c7068047103a0c9499283c90796041408c8b1f14262a8458c8b11156e18ec0f092ef0fae04ec141848d091e1144200842314b61ec2106c0d7139d046608c8a0715361c645584119855a1f2c08c8a0f156a0ce42478a3f1105011e3e4810d02b60c8c2368bd300aa1e3c17e835f102223d447786b104d60f2430c861d008e22d400d89eb2a8a0b240458a69067e129c956871300f608341a484e4867f3c5430686751cb20b3c536426b8d620c8c02a878f06be09ac45a8713095612b4253833f0c52011c78a433f8f920cfc46a8675179e0ab4371433f8f9210748cb88c9052e165c15685c50dcd056e2368bd3012e026c1af881110c214c445a870f024634ec1e4831d0f86159403c858702de23541c680d0810b04cc081809f010a04366ba9404810b232c3e4835f102200747068085103a21ac2cc85bf0b6a16ec0ad810d116a3f4430f8627020a0cfc72c911111aa165c20e84b109a218243898cdb03b6274c14b87cb269e4f341568ab70ea209fc247433f80363c5470687c906be01ec21f9111033a19d430383990422219c3a78725055a54ac391410d847638341bf8c5f059214241ac82ad067e3e8c0868b1f15421f5433b86e9007e037c171410d8bca1f2c58b810d0e9d0d661bf8c5f047617947068b11161e2c3454d87d10f9e36bc5e486770e6e28242fd80df016e124c4f142c98476006c3fa8dc50cee421a0adc5bf023a189a042c7c9003a232c40888f50702021408e8dad140a15bc121823b00361fd46e28b0f16d22c32042c8cb11ea0e042fc87c9003a0d7c0ad83ef033a465c4648441218a021445a8fd10f1a015c541932f1036185416484a30e25021646588f507020d7c1ac808519b50d6646588b50e2612ac25689d50b86176c323419d87de0d7c46a94f3072a067411482331cb2386219fd30907d61f2c55042ad859a1f2c13ac1e1154108f633a88c925bd056e47a83810b32112c70687c906be0e74408878f00aa056c0ed8fd109f208ec1bf8db90bca170c45885c50bb60ebc888867513b206342fd85fd02ea01dc8b180b7047a07a44e7415b80363c543e489eb02b604647e0852b1619056e0ed8ab71542012c4a28d9f20ce4ef208cc7cb153e4c0c55a401d91960d7c4088b81003a3c5c8719049024603443b48627038a0e0447385b702de01dc4d7401d97020d7c408815b10be3cf447391cd023204941e183ef04ea008438882050f8a159403c81e7003a1d820adc8cb11ea0e041af90e3116a1c3c09186270c4613e42db86471a56) (ReplayFast.packedGroup 6 0x396a07cc1a10116181c94a82a726be1a8c72c869b0cea049c27480f90f1a097c71d872b213636bc2eb8037153903e680f81e501f1068604582a71cb21a6c15a81a101f633541ef938b0962526c5fe8a1b16462c5457092450dde2cd41f081eb279906860458e59034243041ce869b0cea3c5460f8dd915e22a9459e86b70d6625120d0c08b054e1a8c0d0860509c2128c09341a181160a9c3518e590d360ad40d080a91c6e07942c140a9873208b405441e5895e15a404c85b91c11068615a808b0d360a9c06a8e590c0e160c09bc057203e049c2818e37012208b497887811a39041e78a89eb0d6a1adc3598c89162a2a945708b1d03c200dc09b813d020e143c0b9c2951881035600286b51e6d02a61cc82332599022e04590cd06324e7417980a90e1e2ffa054c8111ffa03f486682f30c2a1c3c25188b501524c8404b81e502e6068204dc8d512c61fcc47e408b856a0c649af8a7511a223543e4809b06be335406188b5245e035430a860d01a608a4aa284110e420844a798393055223a430c83c904863c540458b6915422bb455b81e118ad0aa653a835f245e4d7c15a8f150186104438f87212a8a034c45a839d10220dac154862709d212ac28386870b3216fc0f482ad11ea112c78a922501160764a7e848d04fe0e7a114c0d30f92335478a835f018648bc45a839d10221ac435b86b304520d1c15684e90c4e0aa47878ce307250d1e57595b3163d0ab61568aab1b5e3c2c7cc8ab2855b2a845768945156d0aa678a8105076e23d440e8aab1cb62a82114c0d319aa0fbca7985b5042212ac3908627153656b4918409b863223549af8a751ea6234440882b5273a026c258923d0946049c0eb8609055a0d1c472828d0c4d026e3e4939d189e20441b586150c1a075c1bd8e0d0f1a0e3c35886b70d66026c1fd872b1c763c3c55585d719c620747e0888525e223d4182834b089622c42d581a51229026e02b809b116a38dc1c482a88137015c114809b012e334c8c08626871f38346279545071e10465738b112b5a0c6a1c7c7211e2a022c1c78411103e3b7433e865111e10e3e883835502150dee40893d3012212bc2c4856922fa45e2114c37b071e08a453c437b9a0a0abc104827a86330dec1af88d111aa37c418c4301860213ec48a81a5048a1f54533833a8b0727ac2ab8ae1154a2bc45918b1d1c920d543d993db14d2094c5e489150b55155ea4d8bfc86f701fc46888d511fa1f2418c88091126222425890af09c23d441bd949b18e22ff42c1407f90de01fc47e4319863218522aad0490c29149e07d85bc88df0d7c5bd801c82b71f1cac68564803b056c00e432986be18fc78b904902460344164862285e723547fe923d01fa1852176ccd5218201541af863f19be030c2f1878f213a358430590950e25017e8cb880d09ba017c610861482830d7c3538cdf116a18fc40a83810c22155417682f3028208244728329119511b62ad826a885b4e2c32090af09c2128ca6e89d482cb05940dec1cb1e2d02a605481bd19250f166018622840718fc1018bd4877f407c45a43478c2a0d1c2c9923d094601f468f92128723232c9908dab11e90d1e06a901f0c29089e468863f0aaa089c1fd8f0e844f4d7c31f855527a6089a101d01f040501fe40182a7222201fc2fb88d500f201ec1c88f4a856b155c35183cb085a1af40ed83c506be22d42fb86eb26be01ec1b580470d4e030c1df8bd3068e0ad4108872107d62a6a1dfc6bd03b610b42ab86a700ae0f149af86a307960d7c45a85f701861e3440d881108de11b4293853d265e1a1c1df937084c30d7c11482608da72ff4552453d80f20d7c36d43c58d7a155c3538057085a0f2c0ed86a300f20d7c29e88b50bee0f14369880925fa127c36dccdb0c2a13440918fe101a251c40b7459790964ac224fc35f0722098424f8091095a165c44c889d15051b4e2ab86a3079610b435e81db06be22d42fb853d0d4e23f446692610722407c15843bb86be399c98a901f0f060eea35ec5570d464e72307c3e9157516f626b860e8563015c3c682b5056209948624557885a0d7c1e5919719aa0e541c980fd00fa08cc0ed42b580ae1e3415a4547972a09aa1e2c69b085a0d7c1e5939b00ae14f48cb85470c2a336c85784d102460f1c1e282650649151e1af844304d609842ab80908a7b10b41af83cb072a13b646888d5063303f461688fc84c3098418c8cb2893f0d7c30484d108fe3f841308319878a0aac0e4831908ed10b6985939b16610f7e21f8cb686fb2d4c5a48b2886db1bb44148bda867b1adc33f42c187be488449041719c1a204478a801b13d60b0458f8b1116322a8479393cd0faa29a43eb833d27b605c41d684630a8225dc22b8ce7021248fc13f833a82e34f6c534867d03ba05c435b87550e9e16ac129879b122a1284546433d90222c7c58887d703c229a43ea8a1315ba011c10f8219067a19f40ee81710d6e3c2219ec3d908c624544bb88b106da331200dcae915ce006c50842c185822c5c6618b0c85833c542eb85130a3627ac706852b09da207c7e0882b02ee0b3484d872314221adc719867d28420282156c9eb055a2c445868fc10a562b9a156ce0d089a27ac1aa87230e3e22c4156801b06fa33840858b1884bf08cc9cd8057024e097c6698507116a0aa601083832985097e04c85bc844f))) (q (q (ReplayFast.packedGroup 6 0x3542258dd9154a2bc459181ab007903ee2e586b30dcd00f600d91970d4620241af839d25f622d401e8b1d14d2251460f83ef093e14f201ec39d267e00f460f8615009625142588bb681330d7c22090e31e2e412404c88b481ab12245fe8e6c803f006c8cb843f00ee0d7c05480d5056a3c54439839d0ad610742f888b700fe112c00f8453154a2bc459189fd03c211442278a69091e150426c894512de26a44db833b0d82018c34b8b3c803f465c21f835f01aa22d400f88090d46017c01e84850c2a0c9408c83c681ab22d440486a30ab61c4478b83c702461b1c192859728a652d203fc9eb090e12247368d1300fd007e351801f08da1842054c01b232e001447e8dd90d46151c93093068137114c59340778036465c353801b00ee4d7c15a841d232e1a8c02f809b01aa3c74054847e81ab15ac78e847f11e646cc78a89eb090e12249c68331066e07840ec81df0f7a56b490a8a95100e0db428c8c29153a13a412189ec813701dc9af801b232e1a8c02f82b50ad6107404d891d220e2d8c66184b10c1a02a622688f2813727ac2448275090e122419b8331059a56b42b8808480ef006ca4d841d00ee155c054407780ee006c8cb949b0d4610742ad83c70d62238405440778036526c20e80771b3e1b4a03bc2b50036465c351805f293601dc40484730ad6110421f841d003e026c9e982cb007a185408c804f09a216c41e38a45259a0c94429834116d5026e4f5949b013602a66cf8aa48137515c35d8487091201fe0ef8384803f007c3084077800a03542fc403d870e0efa00dc077003600f407d83990c8a01fc34d8e590d4a08b430984cd19520344164816f0c4206ec877407fa73a01de03f80770136258c4628d850d4a1a6c194801a813701fc1538e590036026c05441078dda0aa204dc07700fe258c4628d85003606f4048407f80ee23547fe90cd0f921ffc3f980fd00fe026c1af8399072a3c5c10883ef14e2338c6278107024e2eac54d8b1116be2ac2093cb1915662d7c54e41078e22204442c815a813701dc7fe88d5219a059400d407f813601de00d807f26be29d403b80fb0c8a00f467b81071cb208b430984cd116a080c3894107807a03ec29388d5111a205203bc07f14ea4d7c00d807706be041c72c86a305da22d203bc07700fe29d49af801b024e3964054c1cb0151022e0458810824f235430a84d7099a205471b80a880ef01fc53a935f1022006c284836b0be2041c33a8e590d46182c30382cf026e049c7068cdf00ee178c0e588b5078a4c1c35887c905ee4bc41c9827d19d602440f48c4f179e0506390871f0446255c4c087290cb217b42f587da826f4d7c1af90c1116a015480f8136824f20449e980910116196a083c07f14ea4d7c00d88d111aa0504113408b8ad216e42dd930e80ff006c03f80fb19aa191401e893119ee022c34d8e59045a184c266949b19522f545fe924481174e7403fc01b011601fc083869b1cb218fc30984cd1c6e0e64054822d02462f0431180d109f2071c36841078116440400d404f809e102c336408b856a006c03f80fd0d4e01f408390c109da182c02a808b024e1a6c31f80d3116e3764552876303c218ec3588bde811718fc04581378f1e4272083c01b00fe13b433a869b0c16041c0938e0d056a526c6ec8a1b16462a945708b1d167a0d5435b86b311623ea42f68135852a0e92093d01f10a1041e00d800507c6022e31f84fd02a2407c3c185c2806f1984002401f84d604cc306401b8116396435182a70036200401b842d006e006c0458e59100211bc08382b501160a9c01b935f13d61a940f38057003639644008d8512c61a6c05488b31c6e007c093878d026a025c13d8137193a0fec71d839b04220ba443387c1103a14ac395413785ce1f143e090af0ec2184c0828dcf03ad04d64598c931e7a0dcc9b841279c6e22cc42c850324220b0c09a410781160a9c01b935f1e2a015c00d8e591002361433a860701221c3c5ff88b50902049c1c184e90952140c3df878d103a530c0bd872b0bae0564621818c806f022c72c801b12c60a9c35186a511fa00dc07d83df00b24e2c32084e101f2046c8d140378036022c72c88011b0a1a9434d8107006e0d7c2a18f170133048c06882c902de189c04c8320806f022c00d81070d4a258c47e82a71cb21a6c33a82b50152526c1a58e3701f2025c0d1813717fa27ac5788aa515c22c7459e803704aa1acc753867e826f38dc42385030269041e00d808b1cb220046c280910e1e2ffc045801b1cb220046c280910922181c0698f1512c623f4153869b0cea0ad409b949b020e2ff473686e281f31c3c4258f472422157c16180168037022c15386a31cb219d40d0935f01f203ec66a83df0f2a4e2c32084b109c2128c1e8861f0d62006c6d08e3a81f3022c15381a126be19d41b580f903ca0d7c023922f073208443908a9b17422b9a0f2c0f901163c540d0935f054e396434d8675056a0dac054834b1c6e12440f28171045212c40eb8612845338344f58171055a08a454d8a9d05522a82114cb3d03c200dc35b86b304510ab65738ae915da0aa672482d11b9d08a62eb8511220e2c64acc813d02d20a520f2c6a30d3607942818605024d03e615a808b054e06849af8e590cea0dac069860701f2011c8608f150452097e79d8a950bae2a82114cb3d20a2) (ReplayFast.packedGroup 6 0x107c13e8787094e0ddc20780b11a42332c0eb821120ae2c8c5e48a7f14d216ac044893b0d2a25dc0bd82170676123a03ac21120ad007e0e1803d006e200c0f5801b07721c5434d88d5083a39541128af1065e047c58e8ccb23f609f43c380750422415c00f804f164601f40ab8a7f14d20b3c20c85ab03da41a2112c1c30d36114c6b48c7102ae1492105c3511335080e913833a8387006c5678dd9007a00dc00d880303d61a6c46a841d0386136c2788c1483872b3c2298d9f15222fb4358866d078e1904882941d038607fc31041eb807a00dc8748211199600f401b801b159e114c5fe8779100643a44f287010d36235473d82f5003e06443428727108e19b430b825d0ee900de0028453006d07960f08d6f0482123a0ebc15f28cd05ce227914c819323dc70d884f0f0230f446589d70682393201ec01b007a027c40885f1116e0ee40648173161a0d3c20f81d70f2e00bc58883771a42332c8fd81e503d6080c912891105c20b4c22781e1044a106426c893d229d080e3758ccb01a6107c50388b501ea07c493f8a9b0c8204747af41f183e20a6400787a10672271c535887f0af21fba0f5d1fb083e0d3c5038f7b27d217b40f5891503ce16ac170822483d707ac0f68755083213a432b865312062f3a0f3c7a10d260cacaaa41e599960d3c503891d15ae06f491381691455075e00d803d013e05cc20f834f01922c3450383b9102217c47068b0f03ae050c5888fc106ee351c88d85ed0bd606f42288d830a5636bc27489b512061acc78195ad04b5075e01e85f10036204404f83b902e603247068b0d140e24740dec41f069e34844588ccb06ee35a420985ed0cae057432981ed167a1ee449e91ee83570d3c48a892b12d20b941ec417382e6032400d83b9007a027c40885f103ae1e5c0178c5f069e107c0d583ab06ee1bcc3768b191e463a8c0de816124fe35a454e844b07e64dd47f041cb8dda18dc295882b0395075e04f8e0d17e206ae04f841f149a0d3c40885f111620eac66583770bda17ac10c89150f7224f40bd897301a6107c8fd8cc50912113c2d585cf0d661b9412d86750c5218420b9c01b1bba03241dc803d013e20442f881ab0f2e317c1d58173116217b42f581d682e71bb43788ad90c5619ac20f8129244205ca0e5c5d701520db40b241ab8036377406483b9007a027c9db8bf1075620442f585ed0be2107c6658f6306ee086448a87b912e624f40bd8ce1198a23cc0e58ada82f7077c84740c9807a068406440cd8fb61bfa064c01b007a027c0d5841f02f61c24aa8891d116a079406680c917aa079c6cf8a9a835700f40d081aa837b1bc449387db126e25b40de94de835705ec00d803d035620442f585ed1bba1e5c1dc809f0be22fc41d581d7883e332c1bb8219122a1a4c4b4893729be195c3298b3d229d06ae0bd801b007a5544384802f0f2e0ee404f88110be222d40f280b1019203345ea81e71e2a37740eb81aa83cf486c52e910481f7175c0f094f101f605c20ebc3ab17e2461445886f1124e1f6c49b896d03ad06ae6ee91cf035507965bd870910b2204410593f524221f1c03c85b70ac9075e20f94df06ee06f64958dd5229d05ee3a3801b077200f404f88110be206846ee81bd02f6281c48e8b0f15ae2c4420f81d71726071c13e88ab02da021a0ebcad7077218dc573828d17a9071e20f8ec3058232d47d4847d06ee26240598a60837b006c01e81a11bba0ee404f88f7180e213c64a8c3d1da611c420e8e5500de14ec44b84e10bc2443c6d9935082f737741dc809f102217c40bd8629037a22ac2f685eb0c76071c5f7821f0396529c54f866f1569072e66184b11c71071e2f881aa837b17c4408809f02f6377445886eb0dde529c50c841f299d06860618ca1045603d447a850326c6189a0bdc3b91bba05ec2f585ed17e206ac0dd8adb16c6107c0d041bb8bd617b46a4857119861f2c10c83a7122a1a4c2d5897b0d6e05dc59941ab97e22b74883904703434884772871c82f72fc44588f8f0de22b6c5b1841f24423b940b9cd6902c21c720b2c0850dd21b9c33e816482e30564373816587ae0cf20adc21905dd056633e91c8824f1adc359812682a327bc1a682551162348409b86790cfa194432983d90cba25fc10c8b330e4504de37186e1074217540424127869a348445885ed136a05ca08cc43313f102a63ef8906807b00f40548b150036047ca7c8acf083e0ddc0698ccb04320eac0028873065e09f450d863f0c221a6c271849b12125052054cdd9015101565ea8b4709fa410c9ab81251a8232ec368812300aa4d4a06ec6571ad102a67d280a881ab26ac56340a9807a1a6c31f8611003619b4a0e876711f101de0f0809903ba0b8c373403d803602a456794f9023e2c540028af1083e18dc1bb8ccb0756126c578863714362b3c2f888b70d36035401e8aa50d62078406e80768153376405440d58d3644147e590af04d502a600d869b1f4a00f204cc67923d101de3718f870c9900f601e866d078e190447c8e8e80bf185426a872f01ea22d201ed0bd078d007e0cd8191009e185200dc01b232e1a8c9ce801b232e1a8c02f82b506d601dc1af801f10224d7c35380470132030c45a8f1502e212c430a80d308860e341588fb5020a396c12f401f8036465c353801b00ee007c04c82b51e2a27ac0548057083a)) (q (ReplayFast.packedGroup 6 0x1f843ef8877091a0214098c51513e502961ea84590e121d1c93381a5014a31dc40e862d0d620b4455f84fd1976187c321813082e3021446986e8825f4174350869f232e3b02086c0051bde006c57a809b004600140868ad3105e20b440e89ff116e05c4a888ae3028e04bc82287e10fbe21dc52b80851f061ba446d8189091505c638489b904ae2ab412183e91b1608a2097c82f105a20744ff85d70c6e3e646839045155a0cdc2d1826909fe26840978a9709d207846b785d3063605c434b88db0312367a086c01b000a20bc41689ff0e8e11641ea810d2a222b8c0a390450a8206e443b81a5014904360118709000a13f453e40a587aa20bc41685d70c6e3e646839045066e168c044895312c228a412c91ec813700146f7801b15f6008c002881d013604346e28aed014a1f2409dc5af1af904363848257187613f4138826f20862a8472b83250c4e4fac092812311c6005a052c62d1622130c64d90132482361c37986f10d12362c565822113c1026e00d8afb0c5a20745888a1300461c243a38797000a22dc9278add1b7a0294121830f0eee095c2748aed1c5e406c04d85d100920ebc35d925113a102966de924f2b31026e40e8b111426142405285092482326c0b488ab115a22444ae80dc806349441d6868921e1008e0028e51006223f4002845317fa238435885db0d3e1a8403e8c0b080a008c1974031803600c4086800523563ac489c867f12ce23f46b1845305962ff456488cf119a1a7c8cb4031800a089c5098b1f1622026c01887d50fae37bc1a483a90f3a0eb452188d30826105c0bc8a08821b006c00282270c5a006c3e48031000a089c47e810d07d23a846b191c709fe4c22086d1ab1d6244e433f8e610f92358c5078b0f08a605fc47086b10bb619d42ca8d8700fa13141678a43021900c60028227163e026c3168eb111c2237c1a486b112de20e458886ef142600c427e861f0c4e190c0828aa104ea0fac696848d048204ec2118421050a2282168c9ef22723ac48d5901d0cfe221c48280ae85970d3c20f915919950b0648083ac856b0d4c4e785f485631f24616871f02ea273a156c86907590aa62f2868320010a9e8fa8958853337bc69f83a4851b0f54570427f964e026caa4427b8f120a9411b936b03363b24605855c80eb1e2403a4007800e238212fc2a120ae3bcc567425b9aa2096212bc4fd025d09062468d27091108b6384878304d20d9c839422b96aa055403d911083eb07d412b41198a820d5c62992d5023215b2114caad2a1a46e2113d57f1bdd001e0038dee844b12ac3894217969a2b4a109c8b11ff22eb20f5c81d0b5d079671b9576838726c44fc887e82ff17940bd8a43144e1224341817f0bf905ee2f284c5225905565aa858081bb0e9445882811c0a09f43ca40a596222bb41828eb521ba22b4457929916222bb45098bad02aa40dc91289d08093244c41f403d87aa39241aa833923262924124848d0b9a290c0d3867e8063055457d401f869e10a44ba401b8036007c04f803d0092136c018805f9f8a27a2018c03d003e012402f801b013e00c41a7841f18ce034c30d405f99de375c4018e5905ea3052024c01b003e027c1dc803d00921fe4381805f1c8a22d420f8377170a135426e80f5014a1b143578a52814b027c66583b917e220442f888f30c8211340b4862b037a489c515405f807a01243fc801f0036027c1dc8df7083e0684abb95510e062e1426e881110b224b43e08565056e16e405284128093006c00f809f10220ee401e85f1009203744398bf1069e107c66583770422034c02f817b15d22bac56886f5037f11340de405f9022437c02f85c701ea048c0688a8f02de1a94a0f405f901e396402f417b8c6e107c1a7837703ae2fc40bd852b1052207c53581e515b63d5c49c914e82f70d3c58b81c715b1037600d801f0092027c40883b9007a17c406e81bf1632284c58f8aed069e107c37a83771a4222c40de85ed08a2113c6658a690cfe022449c87a112ee05ec10b8213198906fe47b8cef1bae476c72c86a305ea0bc42f085c7114a141c42b88cb002e303c92c40dd8036007c04f8811077200f42f8880f100639641a7841f06ee0374069805e809306fc01e87010036007c04f8811077217c445a834b0386068402489fb15d62b4420f81c71e2a15bcadd41c7889a107c0e38ec3058217b42f5847d02da2982024c01f034200f438088b50696006c04f83b90c6e175c20f8ccb06ee2e1410880d309621cfc289851b0efa13a402483f703d61a9430291b70f7507ae308910511e611347a641c3807a1c0400f88b5069606fc00d809f10220ee42f881a101ba23dc064831681bb284c58f8aed220e2b7420f8637038e0b0406e8fc2837f00f44078e590f921c0400d801f013e20441dc85f1116a0d2c0e181a128d206fc4fd8aeb15a2107c226910f09620b042a58679200d06fe1a587c90e8e1c5468d8f99103a06fc554841f199611345ec8c28837f203c72c8c0b0ace1df435688cb0b1a4cf447688f51aca033c0df90a6838700f4380801f116a0d2c4078e5910061d1c00d809f07721c54823910f09aa38948838add1736104c92b89f504fe3caa01bc5a72a79007e01e801b006e200c00f84db182a13cc285832e803f070c01e8037100621cc0f5801b077217c400f8dd914362bc4197811f163a) (q (ReplayFast.packedGroup 6 0x286c43980a103c2242455240a18dde1ba417187d712221c8202dc01b00622bfc3168b151646286c050925100b60ee456780bb824221a4377901d0175016e018805b02e32c54011860f07d60f545528ae1018a05e458e405b803600c457f862d0142494458a8b231436008c02d8b1d1a0205c40d48aa502f22b84a4d8b351cbe094c16041a99a0218b492881e11af6029433a85f3075a28449e68c2512021f246a28f0482e31bbc50d88b1088a0d541ae8ae102e20676552817982960c8c19241719a020dac31692510dde07846bd80a50cea0eb423182b1139e25044ab88d5279a088c20e848f09120a1422883e680b7008c050801b00620dac57f862d24a22c5459186ef1436340402d8aa512122bc43558bad19361f243eb83ad08ca309449e80df0bd224040728f0520ce180a06fc8b106ba1e7a02dcaff16462c54680836b0c5a494450d812903c235ec33a805b0bce17a42f993cd1e4e244401287c9075a262c46a8c25083a3c1202dcaff16462c5468086ef116211141aa835d15c2031402d8abb08963de403f82b11a8902860188b1500362bfc3168b230dde286c05083b9159e40740198869024202ee48088b106a6273c2ff83712799028601880a1162a2c7435880bb07d60f54552814b15c102ee0188b230142006c57f8b15163a34043588a1b004605c42f480df154a052c5708dcf017606d40878a431285037e0188b230142006c0118171115e2bfc58a8b1d1a0218b43778a1b03c202940bc8abb27760674346842320ea037c374848f0912062c141828508f610340fd8904833b17a42f383ad004a26144808bad048d05e600d803116462c540508b1d03c20294094802302e2019c57f8d010d6218b450d887304fa05e41af88b5033a1a3421186e914fe3314244859f0fba25ba0cec27d075a118c480897703d23314389841d095a0674462855882f3286c570949b27b602ec1208a4312e105c60338aff16462c5458e8d010d6218b43778a1b11620d2c0b8814b116a2a9416b835d06b605e41f78abb145a0eb415886350a5e19d4248866d11aa1c4c220820916c252ca0bcc35b06ba1bbc11e8929078e273c2a487d705721eba0b8cb150dde22c41aa8ae0814b1f5c4888baa81431ac4018802300360284062809b065d028600d803115fe2c5459186ef15c23acc57083d50d62006c57f8a1b2936373c08281b50c4e309c76784e902522bc4717810f1d4e250a038c54d0bb2039449f899e80d719dc31687f507fd016e1af809b116a12141924031806231c2026c269265100c602680311eca37ba018c01b004621cc026805b1de237bc1dc8e0d0d761ae45b288db1ed600c441c892500e20ea2018c031162d016e026801b00d622dc01188731bde0dac70686bb0d721ac45b28f6511b6016c1af88b501422c5c41e867f02964c240528e5f11a5052e6d6811d04860b7a052c62d1cbe145c4cf8a9f059a47a4244817d2aca061431940a19c1a20c441c89250cfe01c41f583e9153a53dc08e80e1044a189a038c62d0141016e46d86bb0d7202948e38adb162e20f433f8e5f11a6052c094807100b5052e3168e5f0d721aec28b899f0112271454f82cd23d205f43f68e4a814b236c31686bb0d7220c441c892515b219fc1ea80a080d72be486b8af6809b1aec358801b009a2c3c05283b91bde2bd456286bb0d721ac446d883900d62a6c0bc862d158a00cc5038ad72b02489c3f58009110d029600d809b08a62b5c1ea80a51aad01360268dee82433404156404d8e8e1aec35c86b1004621cc00d88db009a0ee4090814b00922b241828b9a829718b446d86bb0d7220e449283a9029605c40bcc4ff065d05c6377887313d602820a5c6ef0c5a21cc09880a082432be4377883909b2251c086948109fe3c32086cac102422b4c082834d184e22c40948b6c809b006c04d804d15b6471c052404d8036008c04d810d0c5a2074492891702e20fac1ea83e916624c2c02687810296318456884e920d505c641c867f124a1bbc00d8023013604343168873014a27dc050410d95a60f54052d0bf052604140948c2681432664680823f11a60eb40b880850bb212242618f6881374f4c1af81a91169019e97e880b074500ae34f853e804723f4011802b00ce20746f7800480cf1fe44668bd1033e1c0c3e087bf05d62e5403e4033893a02ba015c0051bde006c002802b03720ee462f90a920ee18b4019882705a22c32019c1b9000a00ac83b801b21520ee462f8b11163231c4018c83d10761aec46d901d2442397c443402b804623f4015862f288e0f6a016c7f90f821efc51e943d13d100ae0028def021a026c011879711fa00140508179077200ac5628c71105e1aec46d85a312ce0b2a015c82f105a18b401887e10fbe21d482285a302e200a6016802900564a7c4f94031905e20b440e862d0e12499c052925111c211742a082d10062019c6048abf1372095c0198aa6814b499c31686bb11b6168c16880a5066e50d444240a5a4ce234c6c384c3098a2afc1eb89b918664372050c09b000a20bc416881d021a18b4011870911fa029456b84591c2e0f540978ac52b0224d491392210486095c3bb8ae709d2175c2898519208a12fc05040a5800a18b401188fd014a27dc0dc83b905a22af20dcc02311fa00140bccdd9025d0296417882d08b2385c1ea812f014a) (ReplayFast.packedGroup 6 0x24dc3168be50dda21141d6901523d2431a003c0df004600c402d804907720434563841f000d04363f9884702750126011803100b61fcc4398d8b00920fa41f58ab3153a0454611869f01cb1fcc01540498f2e31c46f78c1d1d621ac4024802b060a1a7c78e848d03c22a7408a81b0805700ac88840df804600c402d87f300362bd40508af713fe1e5c47086b10d721aec70380890cfe25b4165802b158244440bc8675152e0fac69691e9148502865118d8b065d0216015866d00e31a8403e405b8062008c439801b00b65444a0189ab0c5a01c2033c62d15a5016e0188797004621cc00d88b700b6286c57f8b1515c20f540338b1d0dda526c72f8b351472094c8fe81ad0107020c7b889cd13a22eaa041c6ed1202262c4df8bab0e4613143f640678062008c3348067065d016e0188797004621cc00d805b010a526c03883b91bba04c46f78eb1183a020c41e867f12ce028416588b1157a247c1d240cf8dda343480e88b1120a19fa063c2211d72082a042c05b004600c43cb88730e8e526c6ee83b91bde3ac44ac8eb5060a2e6c55e405b98e2006c011887300ce00c4038949b0f2e020c6f780a10fe61ac4703835900b620742d78e370d721aec28b898f0a8225bc458802b232e444433a86a100fa0b3c0638ad713ee24140678aa904662cbc04240cf848e08545d64085859e09f411982410522131404240c78d761ae4703854112de0f5451a833b091a078414940a18dda1d245428ad680b724e41b588ad115e0d541ae835b15ae27dc3d084bd005631e4888805b01bd00e645792390071020e56c83d506aa31dc35d82a680e32b4c57b845907aa37bc63b8a391c0e3ac42d682930a8201c2033c02300621fcc423870904ee46d42d787c10ab638dc8cb91110d42198c3328155058a0ba416184730732005c0768f31032a073a018c0310036019c050837f2a22500c041862d018d02860508067004600c4401801b019e2bfc59186770bca21cc2fe85fb0e6e034c2588de3163a1bd45e48f7b023e0d741ad9289054a2aec9dd810d167a196486980e50a9a393a086cabb0e6e19dc50d839d0d6606c42d58517154a1a544cf81e1128a12e40be40cf9bb2019a063ced71bf90286033801b018e500c31680a0818f019c01180311006006c2ab8aff16462b842f2867706aa2f2458e851d0bf5028670b8ad280cf008c018801b00ce0dfca8887850106028434884e5065d028600d80670142500a062c62d15f10286033862d0062006c033837f2a22020c76b821680cf019c591815700ce2c8c011887329d62b6c8e38def183a3ac41aa8eb5052615040248a3500e307844b7824080cf00c401180670dd61bd4038810d17fe06e458e407180ce1bd445688ab0062008ca4d807115c22c741ea8779018a1b1c429828080e3019c37a80710062008c0508def18e21e9435880c5158e107c79040c590061de46f195770ac237b406740a1a9361bf437a88ad0dd6008c4018c73166237bc60e88390f4a028456c8a0b1e423ac409c8a251f3902863bc80a080cf01c40188023018a07a40338acf023e0cbc0b5841f0f0e0c948a5834104ca2a9466583f31cfd019e0f48031018a008c0868b1d21be286c038880300360d7c099806717fe06c435883250c1e2aec2f78aa505fa078459e867511aa1b9c20e8a4109120ccc225845111a60f2433f824310661d62033c06710064dac15285c51192031a0f4c0c502af055c0dccc710d620cbc0b5c0230062200c3c3816b116603d439e84d3094a172435083c682d7008c018880309661e1c08690df116a1c142f795250ed61cd4522832711460d0c715807d0d3e23520abc0230062006c7d2813397fe17bc17f90df1006189c31186470f0a09ec28f83c30e8a0e2c11c83a311a90436abb852d01ea1b1c0928c04818f04cc13540c580e2043450d8ae107aa03140d68ace818b031457083d50062031c570802310060c949228e491b9e1e1c11b85c50682090c08282af02d6015c29b85230c49031e57080230062200c922949b06aa1e1c6398237094e12cc3828157018e4ecc20a40c595c2008c0188803003643a43bc87011bc608440628acf13ea107446a86a10d3e172410383d118fd04360869457021a01c401188730372435c56c41b98d761ae422c83d519d23acc46f83490752282c41c896f024222bc48287eb25ce0784120412186aa22c2086c0230062200c3bc8de32aee15846f68fa5019f43a4100870110060f1c33986a10d3e033c2e484ca818b11d4050c3632aed01c6018802300362bfc0508ad300e211641ea88ad05324fc2050c01b15fe00c4778801b004643a4380821117fe3b82038c01b15fe00c40118ad308b2517c63b8eb111be30743bc86b1103a20e426c95771ea2251c71b810c80b719d4350869f0bf617f403e82cf041900d63bf84fd0ee900c600d803115fe18b458a8b230dde286c011805b0bca19dc3fa817b116217ec2fe84bd006a0ee45678033017500d605b862d0e6e19dc2f2887306d600d49288d7b0cb201c43704035816e2bc458a88730d66031458e80350c1e0fac1ea8aa51e3e2b8201ac0d315e2286c0d4803501422aec0e881e1154a0fd476540c5962a21cc062860f03520482062caf1143621cc062866f15c22a9401c81e1133a05f20d4c1df030a05f4247848913320c0c2a0412195e2))))) (q (q (q (ReplayFast.packedGroup 6 0x1c00c8811003619dc01cc02f06d620444ff8afb15a60f541aa810715ee2a1442c8709048627b43ae8770806322b424c813480571c84456889101090066003801b0032050c1af836b1022011c0158a0716222bd458785e5006222c40618e0c806319dc1d0835d039a0d6c2a7807880570dac023835f1022236401c85e500d62c7c33b8737088a00fc1d0802b01a6020c108803117562ad451b83e92065020e1af947729060e6420e89d280d70dac1af80391022179437788b117860dac023835f088a0d7433b8737039a153c2a687a10cfe0aec3d58825106a030c58c4039808e20444ff8af915f61bbc01c80c315ee44ac40f8d5116d219543288d831a364b540a04039874e330c2b886ef13fe20447c7844506ba00e40e6854b0a9e1e84007867f13061adc0ec831b098d00e64ff88110cfa23c440f80c315ed006600388110036006401c891d15ea2b5c2f283d506aa22c47068a85109e090c140875d256d00e6003801911ee4bf433a8811003600e457c8adb0bca4a641aa8aeb11621bac46b8e0c8073001c47b92fd0cea0dac01c80071022179494c86ef11ee21cc458806b088a05ec2fd860106ba1f5c25e8635086e1e840ef811680d720442f286010dde22c41ae85fb097a0d6c34a899d039a15340bd929900d61ac40be88ed03be20744784039800e204437788f710e60dac46c801b13fe2b4c1ea8eed150a0d548fe88b1047e00e43e487d5119e0f6420e816d122900e61ea86ef116217b411f8721034a15ec0858bb90f520c3c27d4019800e204400d8019140e2c4457a8b0f15ae179433b83d50bfa32d439b83a1123a47f4614816906aa2f247d480230f421a4c210867f080215ec41282bb0f59006600d800710220dac01c80190bca2f0c22286770742020c56d91c716c61cdc1aa817f23ba02168d6867e8107179433b85fb097a0e843e58f8f06ba01e634a8071874e1cdc2d540198036001c408836b007227fc57c801915a61bbc2b883a707aa11341aa81d3047e069416c80868073284c57d8b1f15ba179433b86ef007e4a6465a8eb3116205ec2fd8039097a26743dc817d127a52fa015c87f10222f0c0bd85e506d6354419b802b156a00c410889cd29061a0c5c440318e42404c70686cb15d500ae6a48f8f1986088c1ae84bd1bbd008e1aa8173149210540b08dbe800f01e4015801b000e1a44197400780f2001c01180310fe6006c0388aff0bca19dc2fd84b101061c0c748873c81072bfc56785e50cee17ec01f8b150766332a03cc02b000e00c4011801b00e22bfc2f286770106183c1f58c65154a2c5494c8078810700ac1af803118d2001c00d807115fe19dca0185e50bf600fc50d836b00621e5c0118b150d563dc425e8445010619648ae86e10b36154c05a8994810719dc2f285fb097a3dc494c8737007e286c43986b3135606a458e86ed116214bc05b893713323be2038cdd9000d00ae042803100561c0c00380230036020c57f8ae128062b3c2f286770bf612c44f4903104221e143c389f5005a10740384085804600c40158c651662001c3f9879710e6006c0418aff15c2500c55d85e50cee17ec39b84b113d2378c8188211163a1e141268af105120a1c2868511065a1d5c06786e08107155c003402b800e008c018801b29362ff457f8b1515c2179433b8355253222c457886ed13562c72003c0230062001c0158c690e061fcc07a85af0ac621343e28f61015a415c038c88b17a100ae00d802300621fcc003802b065e1e1c82b84a7046a4c44381873d099e20142e48735010a1ac4638825f15c1016e423814480571c0c3f9862f05421e1478c855b287a444417d8070800f008c018805b0f2e21cc00d88b7000e286c57f8b152806028458e802b07720cbc08f8acf0756400c20f8377290a036c18389d11ee229bc03ccf1f15e100ae003801b15fe00c458a802300b6028458e940306d6020c015844b08a2113c07c925100f219d406f80b10dc21684621407981ca01e4426832480f31fcc888855b00f601e46c9831d256103e6227845106d62c5458e86ed0f2e21cc45b86b101ca19d4350869f00fa0b3c0678c430b521ccc2a080b11346266403281df0fda326c0be40cf8b5a24ca041c00702e100ae57f8b15163a47f472f802b010619d46bd819c81072c5450d87f30f2e21cc45b91110ad6156c4e88a1109624b44355402b962a2c7472f91fd06d6286c3f9879710e622dc358802b16ae310c27485a901ca1a8434f807d019e02c412582510105033e35881a301f23c747f1402b8d620d7c0978b1d0f2e20742d7802b0cea1a8434f88c900fa033c182848d03c22a941f88b450725033e2d68a1b1082272c1eb817923d22a92003c453000d031e01986ed1186407406785ab018e221a03cd11100f20d7c2d7822b0e220f3a06fd2510cea4c34058c6750d421a7c9fd8048800f008c018879710e6037c00380b107720cbc6388eb11c0e47f460e827d06b215044b3896f0596090456286d71cbe0122058c00701be008c018805b01620f2c1af8031025e1d1c01187f311c21ac46f7881d0b5e00ac350869f119201f41c98233168a076a058c35f06d618b43f98c711bde3ac48fe8e07183a1ac440e867f005616bc4a586750d421a7c03e82cf0092281c78e88b5024602c4375862702c61e8c274835b083607cc3aa40498a82) (ReplayFast.packedGroup 6 0x42404e81a4808302142f585e51156192c3298651206e19741ec8003043225fc07d8dfe804700bc04f881111b20104011409d8f2e1f243f687c107420adc2a0824f03f501061dc8747055204c43cb808b2b022b5c58886770e6e22c45bb85fb0742023c24c9115136228843278883136601040fb81f908aa0c4a047ceb5146d022e8c2808b11620d3456e867713de12d2045c8ad02f60eac8c286f100b327840c3837880470ee40988ad315ea027c1a6802f15f61d1c40888b1230a1bc4011401980220ee4003809f1022006c00c8e0d00b2019c04585e513fe06fc57b408b800e004404f801b00b2019c1a68019276d016600388110022006404585e51c1a3774458401980360164033801b00310166003881101161794008809f011e23dc1da884f1c3603248ed8ed31bba0fdc037853b00b222c495b86170c3a43dc33b809c811f0ee409882a9011e17940508b0f15ae2c4433b803f1faa1cdc7d48cb507422ddc34a87a10b56250c8858e6e8143179445886f30de205ec1d589e1007d023e0989581069a02ec56d408b80220ee4003809f1022006c4ff8af915a60d340e34085844210c44fa408394f63dea011c41f089a008c724402b94f622c2013c6b306790046003801b0022009c1bf81d52a21009e00d8011000e019c1ea951106fe18a4013844d06aa373c082808507ea014c87b81530d9e0744201873926021222013c007004e006c00880672a22216404140278022006c013837f2a22019c022802b089a0d54042c62d00d72bdc51a8aac80632bdc55693f103c635da015c0450ef64394abb40278022006c0338027089a0d5431680110036544428480c506fe18a4003881115ee00ac51a88f7155a4bf440583f500a63a5403e85910bbd00ae62f8af515ee08ec57d8a110366078c7428d8305dd009e00d8011003354441bf83d51b9e04145fb4011800e006400880270ff211ba013c007003200440a1802706be204401885e50cee17f42fd80d3096200ac5ff87050bde0344547816f0882064c1cc873111a900e61f78237011e36b4a214031800e00440a18019004e204400d89ff15f22bdc57d81e316d214ac1218ae31b5a09ec54b94e1155a4c0c51f9192804f00441af80c3000d00761af83ef17d5004600380190e2a2044008802f0ff2007401385e5054219dc01f85fb096230fc4f48549046e31a471d8793069638dc28484910952196432f88b10d6202d406580970722207488a89b30df207dc5428ad8804f006c003801900221fe400e802f102227fc5698afb15ee0f541508eed150a369411b878913d2051c57184b10a261d34295401d8e06216449684750f8237a44f684a903c900460188007102200442f2801d003217ec2fe84b101a600ac01388f71bae33bc40191db0b8a11048cb814f115222d43c2872d0e0a141c1cb83fb195203441648626804f17942fe85fb1786009c58f8adb238e2d8c58b8737074239241aa8169092e0a52013c5e50bf62f0c39b803907aa009a01ccadd15b2207c1d08daf179214ac249835d1369009e01383551791009e58c866b150a47f401340318022007400c8007102217942fd84b12aee38dc257808b101a161c0a788d480570d8473192888023007400380191022006c57c8ad307aa00ac57b835517923ea412a85ed006223dc40180110b8a34ba018caf715f227fc57d81e307422da46c182950d6e04da015c00700362b4c3808e491b9e090c082818f0c4e1ddc43288ca804f0d547d48cb51162008c210802702c2057c49584070af61f3c52f40278cbe1e9c20d401d800e204433b8019000e19d4677801b10220dac4ff8af915f62b4c33e867907aa007457b881f27de360c2958aad004e0f64571893b008a2a5c0f080e8803b006c003881115a60f5433c867519de2bec4ff87471dda0d547248fa9003a192c32986511abe0af420d401d800e20441aa8fa907aa32d44588023083a108452188d5125625743e4841b05761e9412d401986d6001c408801b003200bc015835f0062281c5888af50bca19dc2fe873701a62e045bd8047003a2c345a788c716aa0e540ba89a507de063414b8421100d00c6015835f000e00644088031007217942fe80d317022dec00e88c7118a20045aa8395073226941f792e919c647343388196807300c4015835f000e0064017836b1022006c57d83a117022dec023801d15ee2eac5a788c716aa08440ba89a529e60e6454b94e103b6034c0f08b3d01321084151813c8063001c4088677003219d482e802b06be001c1b5801b116a362c78e8047003a1c3c57b8bab118e2d540788b9c8057001c00c802f0f2e204400d802b140e2c4457a8ad7123a179433b83d506aa00fc45881690bf630a439b83a10062125c0fb80cc8057001c00c801b00d600e4003802f1022179494c817b178617ec39b84bd00562b7456883a1088a021456c86ed11620d743d089b514d6310a042c81110b21c2427e81c113da32ec2a4824316622aa432f8b67125500ae00388110bca00bc2fd85fd178600ac04280ad0dda0282056c3d5097a17945428dcf089a47f42228023016610844e74085988a2c62015c3d5000e204439b85e50bfa17ec5e1817b253200bc3cb88d90e8e216404283a1014222b438b871b235a00ac2a08a3701b2070a050c5e5024102165768083950a01e6121825680d7)) (q (ReplayFast.packedGroup 6 0x2532019c03100660ee40214033806200cc1dc80030c5a2c9450b80368077000c01d8afd15ea2b040188b4b15f500ee01d8ac50006016201dc3b9007600c4021c0330c5a010a01dc003006200cc0288b2d00760f9427f8aa280a3000c018862d164a285c0198037806e20441688004806f407431685e50cee00fc2fd84b507663424213918c8067000c56683b1159500c600180311582030457e40318772000c82780312a2200dc8078003142e2bbc5a18033203a29bc81d8f71042622b437883ab13c1010e8c380430052014a021c8ad00a100de001809f159a27cc5678abf0d1632bc26192991efa01b43f487e7117e22ac45785e90bce2eb43018fdf030a291c1eb8025158e19fc55391f514462af2018c3b9000600c457e8af5158227fc01b802f15fe461c8368ebb07ae26f47588a3315a6116c021896b0cfe312457b40318006019c0188059a9422c4a018c62d0006019c0188811005e17946768ffb1ef500c60338031201e000c50b8b291636381c75880c68063019c0188b49135601b2018c00300ce142450b803100be09f433783dd154500c64d5803080a322ac37986f100a2016202fc00317f22ae4a4e901d1c3a0dd40808d791d5a3afc07186f11ee2249c10d82db13c100c600188af115a00a402f80311641019e001809f159a27cc5628acf195e1a2c3168f7d00da1fa445f8fdf0872291c06a405fa03a22c48c3843d0569014e80e9187087a3f5c31e83ac8087211c3848f4109ee35f201bc00315fa10d44754031815e02ea011c5eb0bda1e843cc857b004e197200dc5710f96349410c88690dde0d347d48f8f0bda028404140198c763ea46ea8f8f0bda245434983d912f605642eb84c680230c8c6f28dac801f1e0c837400795f618c457640038006001c00c8011001e18a400180071022006c01187f90e0600dc1bf95110d22047431284f5027e13e46dd820503fa2e0c4f485850ac9008e0038011001e18a400d837f034204743168af703c64fc403440118022003c0018007013e006c6ee951100ce113420f8031004618b4035807513e900c6a88837f0c5200c438084fd0ef630643b98863151221c4230403180ce54441bf86290c5a2bdc0f193f100621d3c3c4805309d2226caab400f801e000c00380199bae33bc0cf80111022006c72a86a8801f0044003809f0006204404585e50cee17ec258805f000e004404f83b91022022c2f286770bf600fc06d87370066010c5fc801900061c54a7683a1001e0044003809f0772204404586770032010c2f294ed074200fc06d803317f22c5c7d488b10dfa1a54349840100e1003e00788b08117004400d8007013e0ee40218bf90032000c4088af715f6023c04e87f901160ddc1ba80d3042227a482b80a704e614e429a8789155a538419c848f03a204740a640a7967e133c40e852b15c5027600d8afb15ee0044003809f07722fe400187151022078c57c93f10ea2360c5e48fa90bda107c665856d03cd023e00d80070022027c1dc804315a6022c7618377089a0f32045c0070022107c04f40438022001c1a7809e8033000c0038701141a001c0d08018806f000c008800700361fe442c8037008624b47e7943c81071e8404186b7034e1b8a041c9430cfe043c7374019800e2044008809f077200645e182a90bca000c38a88d9007e19dc39b80db0bf612c401b808315ba2b6c1d0808b1f5222c437e87a10d2619fc2008331104a341c44085d51365022e0088ddc810700fc06d82a9069a00b4041403780061c0400880070ff2216401b89e88107179433b85fb0e6e2f0c3a38b1f0742023c25891151362288443f866715d500b61a687371faa2f0c2f28fa9196a1e844a1810f242d00ae1218e128033001c0d0801b0022001c011801915f1008e00187010022001c00d87f910b224b460c943d0b4e00b200cc09f15a60d344ff83b9038e2042001c0070022027c00d800300321a443168af52a1a332a00cc0071022004400c80230bca027c0158083005e38347bd408390222f0c1548b0d0e6e19dc5bb85e50bf62c441d08083001f1bdc37c87a1001e29ac4c1911514421322041c811008317947bd402b80460044003809f10220aa42f2867716ee17ec0968cca8047006c00883b90032000c003809f15ea29ec57b80230056075c408402b8036001c40889ff0022027c0a18afb037622bc1d585eb199606f42278219177206ac23e85aa8047006c0038011013e020c00cc0070342000e0088007003622dc00c802300ce18b404f834d0c7654441bf8629005e0ee440889ff15ea2bec4f7804114f62bdc12a802b0bda17ac050808b014e01940ef800317721e842d580270139029e4ff863b083e1c72050c64b0ca6194481b80030cb900ae1dc809f069a18a41bf9511008200aa04ec5cf0dc9022e40886b703b2115c67386e5131221e408280698e9e13a431240418e1213f40888624804700bc1dc809f102204c401180410bca01a4ac08ad716222c3433b8737074209545bb85ab010b348454988b080d301042f2808a80832b4c57a8a7b15ee2bec04281cb024e0542011c3b9005e04c404f881111b21d1c42c8709004617945698af515f601040ef867d2442029c37140418bd617b42f288af11561e5c02083a100d217547f986e10d6e023a034c085075a0f5c0348693121e24bc4e380030432) (ReplayFast.packedGroup 6 0x47c0418053083e1bd41a78f7b06ee179406980650c82186c08c411f862a00aa08ccf5f09dd010e40987870b921c0c76a402b8056010c01d908d159d010e6ec802b865e00ac08f802b023201c4439804282333044088868b023100ae015800913ca1de438085c90d3a2f843ad832502ce005a08fd523007504660608064822f1a7403e41159aca276a015c02b159e04460388059884a0162015c0c10076014c6868e071d6202244b6802a8007000c1fc410f80061922086c0030d99042600194ac820b000c6e14101800608ba07dc00313e103e6001956681eb000c6d440e9800648ea073c0031da103960018f4e81c7000c6b840df80061ff206cc0032a6903560018ec6819f000c7fd40cd80061b22065c00327a10326001959e818f000cae640c5800634d2061c003102d02fe001942c8177000c4ee40b780060a7a05ac003285102c600193c6815f000ca0240ad80065252055c0030a41029e00194a28143000c23c409d800609e2047c00327f90236001926c8117000c64140858006285a041c003164101d600188fa80e7000c56f407180062b32035c00311fd01a60018aa280cb000c57e405f80062c92029c003163500ee0018b288063000c577402980061122011c003103100660018b12801f000c55c4009800600245898019001e204433d82dc8033000c0048ac51626003c0178052801f000c0048b132822000c589805916290026001800f0012204436680030012027c408800f006217c4376801918be008c01488ff000620442f88b81295a06f2014c003164a519462f86ed280a3b449e38b2103661c8468d815a8047006400488110cf639dca6040198006002401788730dda027c408800f18be33b45908f7b10d222bc011843303be29fc1ba848f043e086400c833a8047000c40886ed005e3dec5908869083e332c53f8219004624544c687d507b10026001800f001237ec01480c1163500a6001800f0012317c6fd800500621bb446190971d6215042d58bd7005249ec59288dd1fe6237c3a881c30d62355422c8119086628140fa8fb11e9d00a68c38ebb148d00260078009158e2c74001805f16350026001800f0062317c0048b2901822b3a004c0030dda0024566908100273ac4890829c801321cc0148009212e1bb44618eb10a8225bc33f89a30b56018c032843303be331410f8d951d3e0dd43f6820b092644c2004d0970dda230c758867f127217c4004843104424b64711918f06a63dcc7d14009a12e1bb44618eb10cfe24e42f883d7206e47a401d800901ce004a01dc0031546425c37688c30cfe24e42d585f1007622bc8f78e1d00d2116446f80bf131101a60018adf21d63c2201dc00307ae22c41a6835304162b7c50f84bb120615cc27484a08057114c5e3803a80533aec37690811d620a7200fc0031636230c2d58bd70a2e265c59094291d06083a00dca670481006648a8972801f000c00c800f10222c4c33d8d528033003c408801f1cee000c00f802910e6003c04f80310be200ac00d801880671c244f68b8d0486232c66b401b91fe2d6a00cc00310e62044a028ffb16424f1c3908f7b10d208644578019154619bc27f8aef15be18dc00d402b8006007c439800f013e00c455c949d228a2c84384885900662fcc7f588ad096238740698a0115be00ac3ca921b00d100ae5ea802b04ad00ce001809f1572451459088590e1221cc3e487c1140237a43b882570f29007e00f8315001d007e001800f013e00c4592802f1ff600cc001806b164a00bc590871f0e4221a410c800304fa2c944278a1710223dec48a8973207e2bbc260841f07b2007c662406b80062c940178b210fae09f450b8811069e3dec20f8fa90156068456f4033801e000c1a2400f8066223c00680c1001e00cc00680510f2e46ac89c8eb1011225b401d406980062bbc55c808d1d6e28ba028c003162621cc59093c71b5256246a58ee3061216946cd81b7190100ee22982ca801f00cc006800f0eda0cd473b803b140e0f5c33d86b51bfa39c42d188751a85003e001803310e6285c5898dfd22be1ad440e94cd105e2c84033800f00a1019e001943680a305dc577403b8fc64b3a019c003001a01445948b2700662bc475d803b0cd20df201dc00316522c548c38a1b1576087c8ff894907b2082c5d8403380a22c9c01980310a1200dc001805114362c545938b29001a00c42f88abb043e461c75d91ff07b225fc01d8e6a80bf10d402cc0bd117d014e0368b4880a30cbc006804384fa114c1a7841f1bde31c45cd8c2f060a293c4b78202807723ec3e4806d0e12211c3e087bf035e1dfc72389c11bf100de3c08851168e13f45ea828b04ce0c92019c003006637645948b270cd201b40018e71165100ce006908d00061514006c003159a2b149c88003158a003455e8acf13e62b3464789e711be30740c18cc10e8e1f4c3f383ad139220fc6ee91f4801b000c5628acd2722000c5658acf158a27cc56689e7065e09f45118ac91dce01b460892a51a2240dc0c483ad139a264400681ef03da22c42a886510f5d00c60018031007600cc57e830b102219ec2234033800600c401d8033140e2c4c9f28ac516222c34316843b087a2ddc45f828f06de0f640218811006d010e2f28084806f000c5888b131176281c1eb8073130e2c547be8be72356558c18691372452))) (q (q (ReplayFast.packedGroup 6 0x7c008800d003201ac0298811008e2e045088bab01ce12c410880b9018d0056008801f102200ac042805300be01ac00a801b006214ac40e80e701e61c0c1b2401b8012011402480ac802b00ac029801100be021400f88110032005401880e31b1a072a00ac811003601942f280148037002414d80390159005601c81008017284c0058afa80230034015801f005e020c02980851022006c007801100d2037c08293bb018a28e400a80270062012c5348639128a06d439b84511f8607746354027820a037c03488730a121e14036808500ca179433b82d7167a1ba43598027177a0b8c52182b90a650056006800f00a628e4017808327761bd40428873102200645168099008e26340b280770c720fb425b8945036a02cc0ee801480ef026403b82e30d6e1b540ae84230352062a008c01b005602b40088049003d004600d802b003e204400c80ad002200e4038c0fb006100e60ea8008803700240158053003e02d406f801b046e1e1c0388057007204241b4808a80e31e1c01780831022027c039835500da028a00dc00d001200ac05a80df00d209f400f802f0106014c439881100320264052801b06be011c1f78bab131a08441c9841d00e229fc7348cc480370214039810927b647f400d40b980120fbc1af863f0726443452c808f021d02d6004802b003e20441fa80b5008a08dc3c386fb1d521d040329511096232fa05ac009001a00ac029801f005e020c37a808510220064055803101f64e749c5890b09620d2c1af93cd00e6042408540ab80120a6c03285e51e3e0402051cda300c9027e004835f046e139c42482a526d60fbc64f808f03363e4403e8381068621542ee80fe8073002462c8038812f4ea400440498b3a0022015c315003f00ac029803b017e0024015803b08a6007c02480ad18ca02d46f740498076014c5e38067010500ae676801f0056012450d8b2712462b8403380aa809300ac04b80cd0056025ca4d801f0e2a2f9c5098048812f00ac00f809700ce4d7204bc02b012e114c5f3827e812f019c00f407fa15237ba038c4511fdd00ae015805980b23172015c009003e016458e802b15c2526c1aa83d3146a2a9437d8aba8057002462c8abb0012304433a85010d1e0e742128c1300ce00ac552807f16462bc42288a691289019e381806680db00247408e5d0c35019e5ff80088057002426d90ff0c3600ac6e5819880932f9c608804919822f1c1d7857f14e501262298182803f003400f8067010a014c01d801900ca381c7588d0d0cfe114c8fe8e5f11a60122033c01f18be019c009c9c300263172033cc6f1821007e00f8067010a014c01d801900e6029c376835508d22ff446f8c1d178e3ac467990bf01121364149848312da253c24b805d22ae1c8a033c42517ba0024212801f2936304433a939d198215fc03f402b8d3245a200fc02b010a014c01d80190dda230c84b8eb10cfe007c00880691a5a290c81b91e8803f00ec758839d04fa018400f402b884a2f74004806700223044660857f00da19d4212835f00561e4403f844b08a6438c78b8005024615542c58f3e802300240088fac80cf3304036806180120fbc1af8f17116a438c82485b3024612540688191005100ae00484250c7e22fc33a8611221a3304266904900d9004e4f38012801b0dac004c3b9001200345538009013e2b3c0158acb00e22fb46f7842511b64e32006c061001200ac04f800d0efa2b2c567913900e227cc0338c8f11be060c77f881d2b6a1ab42c6933d0346025a033c009013e2b3c0518060801303040338073069a0ee4015805f0012018438a87470212022c20f8a4917b2332a033c3b9018200240308067034200ea033c06100ce028e63e8dee80c3028c08a8b2d00120324029802b00be204405c80650bca018438a8073069a2f2469088b1083e1be41a6808513ea3b0c1bb80db0f4207c453585288173028c030841f022a2cb4064807300a6028c030834d00560954042800906ee3b0c069861b0062046407380d901aa3a1405c84ea8233045459680c900e6014c0518061069a09544088d21010a1e5c084808b059605a41298e28822b028c064802b1022045403285e501aa01ac5c040d580a6028c030802b01ce036406a874b1ef50456051806107720024064841f069e0ddc069861b0062014c051802b00be0214408806b02232e04077c0e70a55032618a80a38056001405183b9005600140608110814702fc0294097a35619fc89183d6808318fc095402d9022017c0298085103a039c75a8a6b0e0603cc40383d707fa19e46668a3080570ee4004802b00821edc12187790e02213c04f881111ae2f847a8802d023e01a47ea806513ca3234636808b00fa14b41378114805b002402087010056235c04f802f1022047c04180310c6e0684039809700ca00fc06d802c812f0024015884f085e1de463d8f510e02235c32080a3012e159c64392a901de5092020c02b013e00bc408800910e6010408f80850106037c029810500d21bd47bd88af0bca03240e380728193204404186f51ef6179403288af073a032420f91fb1996113c1bb848f1222034c30d803114d215044a28e0a80830464015809f005e2044004811f00e6020c02986f5024201040324121869a00bc0418085102217c43da80310c6e071a08cc02b013e00bc4088009023a) (ReplayFast.packedGroup 6 0xf54039402180020f5452a401b801200049858b31001619049c58e3709463e9430f401380120d7c17f809680230fac54e400f87d2003a001c003001b002400081db03620c8c4af80211b9a394c4ef40038012003400083eb00d2014c1af83cb1e3e0c8c6d6895f01c2090c6e68e5308ee000c60784e90956310404b8018801b0024008807506be00041e5800d0026025c9b582a505fe14c4047819b04ca00a41a180428027317c009810c80230034000801107d642cc54b401180123c7c191895f023a0c9423b8627038a07fc339400d80120d7c000806100164c241f58a9d21ae2a92005c31f0011000e28389ba8003003438a800b102200040428011004e00c40d0807306aa006c02f8025001e000c03287fb0116042419c8a49049200f424690dd0842290c0d3867f104617346858caa800700240008025001e006c02f8011001600340d0881102120ce4246800301bd00960048001004e006c008800b001a068403983550e021df411b802f005603dc012401b80220004005800d0342006c3db402780220034380800b00021dec27e857d004b1dcc00dc243011500360048001003600c400c800d00be004400581a100e60d544088085004e00cc007879506c600d445585e50bda17ac054806516f6020c05780cb01623de410a802509621e84495938b00d2012c4bc8181104624bc20a4035a45e22c2019c0110002002c0068019034201cc1aa8811010a1d1c13e808b021200cc455802f010602bc96a8086806706840398355116201ac067402f801200cc9cf8b7a804f18dc018401b80020064006805f0022002c0d0807306aa204400d800f00d604249c68339010602bc06580b1084622147c78fa90aea023200dc8110f061b0c5d780651dd6020a006c0010022002c0d0807306aa006440888d9010a1d1c439802f0106033c0068031116218dc00d800f1ef2022c0848249048a24548fe84fa80370024408802f019e01cc1aa88b10bca0194041884f10e6006446c80850e8e1e040a48f51011603ac084823f0c8247f418080df0919003601780cf1162002442788110bca0194941903f0036417a005c00100220034005800900e61c0401d818f14f9002e000800d001600ec229805f0076019c7718082801b0004005805f004e00ec0428011003244e40068073014e0d547c08c77169a33cc85f846b183a207426c80890b56253c4b0896d006a037432b891503e6106a01ac35500ba07cc15f82d500c652f2006c00100763764006402d80120fbc134933b09fe225c02b82610245009e000803b0022009c01680a718023062016c0110082009e000800b00be00ec008802d00e63e045a68cf3004e020a016c0350002002c02f80190076004401680650bca00e402a800f00ca44e48af86bf006e19fa01cc01900be020c06780f508123b8a01bc5e5010a410c01f810500d21ad433b90d301ae28ec448821d1a1100b600880350002002c02f803b010200b404140358002002c02f803b002201440068073169a33cc013c81d00f10036000800b00be00ec02880470021002e000803b0022002c0068073014e0d5414c400d8012389c008400b800200ec005803108a6004401d8c1d18e2006404286b51d6247f40368083019e08fc2e0800c8017000401d8dd90012002c000803b002237bc638881d0d6200d4121809b0115002e008800b001221444848037003500361d68821067d000602c800d001200e40088027102201dc3e4810308ea01ec76f8095089a0d542128c110306432c20984151b9e30a4329800121aa22c41d68965077900e60088077004e00e402cc6dd004d00e600680090f92040c1364027804e0162015c009003a11d46f986fb0186164c26a805700fa38dc13182f91b8d009e0158e71004d00ae0138bdd11723042013ccc10056009ca1f8c11117202f2015c00900ee00ac3e4919b01fa1a7430a84d50e7638dc91b402b8012004403b8039012613540f240278012004403b87790056016c4f2807d01fa1a7430a84d5004e08c41b08e751fe902563f187d9163d01ee42c807a8127002417d8199022e185202dc779005610ac12e805a811b17b401240778db233b403b401780121fdc76288470e121e043ad8be10b1a3d44046801701e237d203dc0090e124f4c6c587c11b6e37a444b4077802201dc608807b01f219d4004870927a622d46db85630b6101ee03b80110012204438493d3000a36dc0f58dee80df00244af8dad04de01bc076947080ef0044036c009108e1c240238f1d1b6e225c7a885630f0237a45cf406b80d62d6a02ac00907de08b2027c00906be0fbc3c183bb1cce520c99d8269045a044c6e6886d03920acc07480930621011e6c580088083389c00440398e1201ec34c82c6805b2f54092885d00a900ae00487012a0d009e39a804e803f002413483ef0781006e1fd889480174d5c4284007800e002a00ac68111810046008801f10220054015808500be01a408280df0036163c032401b8056005400f801100d2041406f805300be0214408801b004e01cc062810906aa1ecc24491fd08420104016852b0061009e004805300be0214408835f004e003c273803118d203ba013c0850129006e006802b003e004402f8053010a204400c801b00e60d54083401b8022007c015806b00a6017c042881100360444018401b8056)) (q (ReplayFast.packedGroup 4 0xbc4001805709be0aac22f824319f24c22001c00900020014985801700360f2c11b835f193e243400184670e063e445b78e20802f002400080052616000c00b933f267637346b3802d00120004002930b0006005c99f933b1b9a359c026401b80120004002930b0796006c11b82a509ce4dac05b85c701fa015c0488c4b0051006e0048001000a4c2c0018017267e4cec0278020802f0fac072400580120004002828d002e006c00f8237008a1c043be80f723d61ab200fc001000a00940018dbd27223aaa00dc001000a006c14640178002001414680031b7a0f549e58ad8800b13fc004800b002e08dc15282ff016e034c3a184b100060014348807f0c0602849e5809c802f002c001800508a623843588016801700241af800a802f0024001800500020f2c1af8fb70896237c05d814b24a5000e000801f051a526c0018075001200bc0008b310f024c2c1e5801717d637cc9488e37094600ac6ae4017980200243c08f510b1a38dc0768017011e509a00bc7810066229c44f8343002e008a019c5050bc100be0008b310cde4c2a00cc071003100ae08d8c7b1952214c788401f80120d7c00180010796007c0ed80279f6e0c8c6e68e53023a3014037401f8012007c99f933b004300b46e68d6680070004001828d0002009400d8020804b) (q (ReplayFast.packedGroup 3 0x2dc2f2863114c9001e004800b008a1bec11b8007001a003c004800310221a0400083cb117e10748bd839a801f0034000863107aa2b42003c009001e002c02286fb0252000c408835f26d6107445e88bf000e1f343408e72801f002400586fb00020f2c11b8ea900062044009878718e600945d387c90aee107400a800da7920002005c00b00020014007400b8002002c00280248017000c408800d001633b400c400d8012000c36588110156001618a800380020f2c00181db16620014004835f004d00160008003001a2cc2001c00900020f2c002930b121a0d7c00d8017046e0a949b5801d011e066c00880292526) (ReplayFast.packedGroup 1 0x14001800107d601a2001c0030002001c00580491661001e004800b0006204400083cb046e1bec0228ea9000e00940328031054a))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2388665 : (runProg 6 (evenMask 217) (s2388665,get4 s2388665 0) p2388665).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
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
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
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
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h29 h32 h48 h52 h58 h59 h60 h61 h64 h93 h96 h105 h107 h122 h123 h125 h188
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u43 := (R u107 Z2170 107)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2388665 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2788,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z826 65),Z3918,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u29 Z1430 29),(R (R Z2142 u58 58) u170 170)⟩,⟨⟨(R u7 Z286 7),(R (R Z2883 u64 64) u184 184),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z954,Z4006,Z954,Z954⟩,(R u32 Z1598 32),Z2335⟩,⟨⟨Z469,Z3317,Z469,Z469⟩,⟨(R u7 Z1116 7),Z4133,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1784,(R u121 Z2516 121)⟩,⟨⟨(R u6 Z647 6),Z3639,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1297,(R Z1926 u166 166),Z2680⟩⟩,⟨⟨⟨(R u65 Z33 65),Z2808,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z863,Z3940,Z863,Z863⟩,(R u32 (R u29 Z1483 29) 32),(R u107 (R Z2218 u105 105) 107)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z2907,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z992,Z4028,Z992,Z992⟩,(R Z1661 u161 161),Z2365⟩,⟨⟨(R u107 Z513 107),Z3373,(R u107 Z513 107),(R u107 Z513 107)⟩,⟨(R u71 Z1152 71),Z4160,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1828,(R (R (R Z2563 u52 52) u58 58) u178 178)⟩,⟨⟨Z682,Z3697,Z682,Z682⟩,Z1336,(R u7 Z1968 7),Z2707⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2830,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z896,Z3962,Z896,Z896⟩,Z1526,(R u107 Z2253 107)⟩,⟨⟨(R u1 Z386 1),(R (R (R Z3183 u58 58) u61 61) u190 190),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1031,Z4052,Z1031,Z1031⟩,Z1705,(R Z2408 u43 43)⟩,⟨⟨Z556,Z3422,Z556,Z556⟩,Z1196,Z1848,(R Z2591 u122 122)⟩,⟨⟨(R u71 Z721 71),Z3811,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1370 u123 123),(R u71 Z2004 71),(R Z2748 u125 125)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z2847,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z926,Z3982,Z926,Z926⟩,(R u29 Z1546 29),(R (R Z2302 u61 61) u173 173)⟩,⟨⟨Z437,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),Z437,Z437⟩,⟨(R u6 Z1076 6),Z4076,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1742,(R (R (R u48 Z2456 48) u64 64) u176 176)⟩,⟨⟨(R u29 Z599 29),Z3505,(R u29 Z599 29),(R u29 Z599 29)⟩,(R u121 Z1251 121),Z1892,Z2626⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z3898,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,Z1389,(R Z2059 u112 112),Z2766⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2793,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z834 65),Z3926,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u29 Z1439 29),Z2158⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z2887,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R (R Z975 u52 52) u148 148),Z4012,(R (R Z975 u52 52) u148 148),(R (R Z975 u52 52) u148 148)⟩,(R (R (R u32 Z1610 32) u64 64) u160 160),(R u48 Z2340 48)⟩,⟨⟨Z480,Z3321,Z480,Z480⟩,⟨(R u7 Z1124 7),Z4138,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1799,(R u121 Z2525 121)⟩,⟨⟨(R u6 Z653 6),Z3645,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1303,(R u70 Z1941 70),Z2689⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2812,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z873,Z3944,Z873,Z873⟩,(R u29 Z1487 29),Z2223⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z2911,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z997,Z4033,Z997,Z997⟩,(R u65 Z1679 65),(R Z2377 u112 112)⟩,⟨⟨Z527,Z3380,Z527,Z527⟩,⟨Z1158,Z4167,Z1158,Z1158⟩,Z1833,Z2568⟩,⟨⟨(R u7 Z694 7),Z3742,(R u7 Z694 7),(R u7 Z694 7)⟩,(R (R Z1346 u59 59) u155 155),(R u7 Z1976 7),(R (R Z2721 u61 61) u181 181)⟩⟩,⟨⟨⟨Z141,Z2834,Z141,Z141⟩,⟨Z903,Z3968,Z903,Z903⟩,(R (R Z1531 u93 93) u96 96),Z2276⟩,⟨⟨(R u65 Z402 65),Z3200,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R (R Z1051 u69 69) u93 93),Z4058,(R (R Z1051 u69 69) u93 93),(R (R Z1051 u69 69) u93 93)⟩,Z1716,Z2422⟩,⟨⟨Z573,Z3441,Z573,Z573⟩,(R Z1215 u96 96),Z1852,Z2607⟩,⟨⟨(R u71 Z729 71),Z3818,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1374 u123 123),Z2014,Z2753⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2854,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z933,Z3986,Z933,Z933⟩,Z1552,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z446,Z3247,Z446,Z446⟩,⟨(R u70 Z1089 70),Z4107,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1746,(R (R (R u48 Z2461 48) u64 64) u176 176)⟩,⟨⟨Z613,Z3521,Z613,Z613⟩,(R Z1263 u93 93),(R Z1902 u69 69),Z2633⟩,⟨⟨Z792,Z3902,Z792,Z792⟩,(R u60 (R u32 Z1393 32) 60),(R u57 Z2074 57),Z2771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2800,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z845,Z3930,Z845,Z845⟩,(R (R u29 Z1449 29) u157 157),(R (R Z2166 u105 105) u122 122)⟩,⟨⟨(R u71 Z308 71),Z2894,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z979,Z4016,Z979,Z979⟩,Z1640,(R u48 Z2345 48)⟩,⟨⟨(R Z498 u43 43),Z3326,(R Z498 u43 43),(R Z498 u43 43)⟩,⟨(R u7 Z1130 7),Z4149,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1812,(R u121 Z2532 121)⟩,⟨⟨(R u70 Z667 70),Z3661,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1312,(R u70 Z1949 70),(R Z2697 u124 124)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2817,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z880,Z3948,Z880,Z880⟩,(R u32 Z1492 32),(R u60 Z2237 60)⟩,⟨⟨Z368,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),Z368,Z368⟩,⟨Z1001,Z4041,Z1001,Z1001⟩,Z1693,Z2382⟩,⟨⟨Z538,Z3386,Z538,Z538⟩,(R u32 Z1172 32),Z1837,Z2574⟩,⟨⟨(R u7 Z701 7),Z3750,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1350,(R u71 Z1991 71),(R (R Z2726 u61 61) u181 181)⟩⟩,⟨⟨⟨Z164,Z2838,Z164,Z164⟩,⟨Z911,Z3972,Z911,Z911⟩,(R u32 (R u29 Z1537 29) 32),Z2281⟩,⟨⟨(R Z417 u105 105),(R (R Z3207 u122 122) u125 125),(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u6 Z1060 6),Z4065,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1724,(R Z2432 u112 112)⟩,⟨⟨Z577,Z3488,Z577,Z577⟩,(R u57 Z1225 57),(R Z1874 u5 5),(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨Z739,Z3824,Z739,Z739⟩,(R u32 Z1380 32),(R u48 Z2022 48),Z2757⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2858,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z942,Z3994,Z942,Z942⟩,(R (R Z1581 u93 93) u96 96),(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z453,(R (R Z3260 u123 123) u125 125),Z453,Z453⟩,⟨(R u70 Z1097 70),Z4112,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1768 u43 43),(R u57 Z2496 57)⟩,⟨⟨(R (R Z631 u69 69) u93 93),Z3546,(R (R Z631 u69 69) u93 93),(R (R Z631 u69 69) u93 93)⟩,Z1277,(R u6 Z1914 6),(R Z2642 u123 123)⟩,⟨⟨(R u1 Z802 1),Z3906,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1404,Z2117,Z2780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2804,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z854,Z3936,Z854,Z854⟩,(R (R (R u29 Z1453 29) u61 61) u157 157),(R u107 Z2203 107)⟩,⟨⟨(R u71 Z312 71),Z2902,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z986,Z4023,Z986,Z986⟩,(R u1 Z1650 1),Z2360⟩,⟨⟨Z506,Z3352,Z506,Z506⟩,⟨(R u71 Z1144 71),Z4154,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R (R Z1824 u52 52) u164 164),Z2548⟩,⟨⟨(R u70 Z674 70),Z3689,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1320 u122 122),Z1958,Z2701⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2821,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z889,Z3956,Z889,Z889⟩,(R u32 Z1497 32),(R u48 Z2241 48)⟩,⟨⟨(R u1 Z377 1),Z3178,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u29 Z1013 29),Z4046,(R u29 Z1013 29),(R u29 Z1013 29)⟩,Z1698,(R u48 Z2390 48)⟩,⟨⟨(R Z551 u140 140),Z3413,(R Z551 u140 140),(R Z551 u140 140)⟩,(R u32 Z1181 32),Z1841,Z2583⟩,⟨⟨(R Z709 u143 143),Z3756,(R Z709 u143 143),(R Z709 u143 143)⟩,Z1359,(R u71 Z1999 71),Z2738⟩⟩,⟨⟨⟨Z190,Z2843,Z190,Z190⟩,⟨Z921,Z3978,Z921,Z921⟩,(R u32 Z1541 32),(R (R Z2297 u61 61) u173 173)⟩,⟨⟨Z428,Z3211,Z428,Z428⟩,⟨(R u6 Z1069 6),Z4071,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1731,(R u48 Z2442 48)⟩,⟨⟨(R u29 Z583 29),Z3496,(R u29 Z583 29),(R u29 Z583 29)⟩,(R u57 Z1232 57),Z1884,(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z3868,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,(R u60 Z1385 60),Z2034,Z2761⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2869,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z949,Z4002,Z949,Z949⟩,(R Z1586 u93 93),(R u48 Z2331 48)⟩,⟨⟨Z460,(R (R Z3311 u112 112) u124 124),Z460,Z460⟩,⟨(R u70 Z1103 70),Z4118,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u107 Z1777 107),(R u57 Z2503 57)⟩,⟨⟨(R u6 Z638 6),Z3613,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R Z1293 u58 58) u154 154),(R u6 Z1921 6),Z2674⟩,⟨⟨(R u1 Z811 1),Z3910,(R u1 Z811 1),(R u1 Z811 1)⟩,(R (R Z1424 u96 96) u124 124),Z2135,Z2784⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2790,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z828 65),Z3921,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u29 Z1433 29),(R (R Z2143 u58 58) u170 170)⟩,⟨⟨(R u7 Z287 7),(R (R (R Z2884 u52 52) u64 64) u184 184),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z957,Z4007,Z957,Z957⟩,(R u32 Z1599 32),Z2336⟩,⟨⟨Z472,Z3318,Z472,Z472⟩,⟨(R u7 Z1118 7),Z4134,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u107 Z1786 107),(R u121 Z2519 121)⟩,⟨⟨(R u6 Z648 6),Z3641,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1298,(R u70 Z1935 70),Z2683⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2809,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z866,Z3941,Z866,Z866⟩,(R u32 (R u29 Z1484 29) 32),(R (R u107 (R Z2219 u105 105) 107) u123 123)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z2908,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z993,Z4030,Z993,Z993⟩,(R u65 Z1670 65),Z2372⟩,⟨⟨(R u107 Z516 107),Z3375,(R u107 Z516 107),(R u107 Z516 107)⟩,⟨(R u71 Z1153 71),Z4161,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1829,(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨⟨Z686,Z3701,Z686,Z686⟩,Z1339,(R u7 Z1971 7),Z2712⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2831,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z898,Z3965,Z898,Z898⟩,(R (R Z1528 u93 93) u96 96),(R u107 Z2258 107)⟩,⟨⟨(R Z391 u137 137),(R (R (R Z3184 u58 58) u64 64) u190 190),(R Z391 u137 137),(R Z391 u137 137)⟩,⟨Z1034,Z4054,Z1034,Z1034⟩,Z1707,(R u107 Z2419 107)⟩,⟨⟨Z562,Z3424,Z562,Z562⟩,Z1202,Z1849,(R Z2592 u122 122)⟩,⟨⟨(R u71 Z723 71),Z3813,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1371 u123 123),Z2005,(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2849,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z928,Z3983,Z928,Z928⟩,(R u29 Z1547 29),Z2304⟩,⟨⟨Z440,(R (R (R Z3236 u59 59) u64 64) u191 191),Z440,Z440⟩,⟨(R u6 Z1077 6),Z4102,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1743,(R (R (R u48 Z2458 48) u64 64) u176 176)⟩,⟨⟨(R Z602 u5 5),Z3506,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u121 Z1252 121),Z1895,Z2627⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z3899,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,(R u60 Z1390 60),(R Z2061 u112 112),Z2767⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2794,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z835 65),Z3927,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u29 Z1440 29),Z2161⟩,⟨⟨(R u71 Z301 71),Z2890,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R (R Z976 u52 52) u148 148),Z4013,(R (R Z976 u52 52) u148 148),(R (R Z976 u52 52) u148 148)⟩,(R (R (R u32 Z1611 32) u64 64) u160 160),(R u48 Z2341 48)⟩,⟨⟨Z486,Z3322,Z486,Z486⟩,⟨(R u7 Z1126 7),Z4139,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1800,(R u121 Z2528 121)⟩,⟨⟨(R Z656 u142 142),Z3647,(R Z656 u142 142),(R Z656 u142 142)⟩,Z1306,(R u70 Z1944 70),Z2692⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2813,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z875,Z3945,Z875,Z875⟩,(R u29 Z1488 29),(R u48 Z2234 48)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u57 Z2926 57),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z998,Z4036,Z998,Z998⟩,(R u65 Z1682 65),(R Z2378 u112 112)⟩,⟨⟨Z528,Z3382,Z528,Z528⟩,Z1163,Z1834,Z2570⟩,⟨⟨(R u7 Z695 7),Z3743,(R u7 Z695 7),(R u7 Z695 7)⟩,(R (R Z1347 u59 59) u155 155),(R u7 Z1977 7),(R (R Z2722 u61 61) u181 181)⟩⟩,⟨⟨⟨Z161,Z2835,Z161,Z161⟩,⟨Z905,Z3969,Z905,Z905⟩,Z1534,Z2277⟩,⟨⟨(R u65 Z405 65),Z3204,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R (R Z1055 u69 69) u93 93),Z4059,(R (R Z1055 u69 69) u93 93),(R (R Z1055 u69 69) u93 93)⟩,Z1718,Z2424⟩,⟨⟨Z574,Z3443,Z574,Z574⟩,Z1216,Z1860,Z2610⟩,⟨⟨(R u71 Z730 71),Z3820,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1375,(R u48 Z2016 48),Z2754⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2855,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z935,Z3991,Z935,Z935⟩,Z1553,(R Z2324 u105 105)⟩,⟨⟨Z448,Z3257,Z448,Z448⟩,⟨(R u70 Z1091 70),Z4108,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1749,Z2488⟩,⟨⟨Z619,Z3522,Z619,Z619⟩,Z1269,Z1905,Z2636⟩,⟨⟨(R u1 Z795 1),Z3903,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u60 (R u32 Z1394 32) 60),(R u57 Z2081 57),Z2776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2801,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z847,Z3931,Z847,Z847⟩,(R (R (R u29 Z1450 29) u61 61) u157 157),(R (R Z2167 u105 105) u122 122)⟩,⟨⟨(R u71 Z309 71),Z2896,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z980,Z4017,Z980,Z980⟩,(R u1 Z1644 1),Z2346⟩,⟨⟨(R Z500 u43 43),Z3327,(R Z500 u43 43),(R Z500 u43 43)⟩,⟨(R Z1132 u151 151),Z4151,(R Z1132 u151 151),(R Z1132 u151 151)⟩,(R (R Z1820 u52 52) u164 164),Z2537⟩,⟨⟨(R u70 Z668 70),Z3663,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1317 u122 122),(R u70 Z1950 70),(R Z2698 u124 124)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2818,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z882,Z3949,Z882,Z882⟩,(R u32 Z1493 32),Z2238⟩,⟨⟨(R u1 Z370 1),(R u121 Z2943 121),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1002,Z4042,Z1002,Z1002⟩,Z1694,(R u48 Z2384 48)⟩,⟨⟨(R Z548 u140 140),Z3388,(R Z548 u140 140),(R Z548 u140 140)⟩,(R u32 Z1174 32),Z1838,Z2577⟩,⟨⟨(R u7 Z703 7),Z3752,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1351,(R u71 Z1993 71),Z2729⟩⟩,⟨⟨⟨Z187,Z2839,Z187,Z187⟩,⟨Z913,Z3975,Z913,Z913⟩,(R u32 (R u29 Z1538 29) 32),Z2283⟩,⟨⟨Z421,(R Z3208 u125 125),Z421,Z421⟩,⟨(R u6 Z1063 6),Z4066,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1725,(R u48 Z2436 48)⟩,⟨⟨Z578,Z3489,Z578,Z578⟩,(R u57 Z1226 57),(R Z1875 u5 5),(R (R Z2617 u52 52) u179 179)⟩,⟨⟨(R u32 Z742 32),Z3825,(R u32 Z742 32),(R u32 Z742 32)⟩,(R u32 Z1381 32),Z2023,Z2758⟩⟩,⟨⟨⟨(R u70 Z275 70),Z2859,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z945,Z3997,Z945,Z945⟩,(R (R Z1582 u93 93) u96 96),(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z454,(R Z3261 u125 125),Z454,Z454⟩,⟨(R u70 Z1099 70),Z4114,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1772 u43 43),(R u57 Z2497 57)⟩,⟨⟨(R (R Z632 u69 69) u93 93),Z3547,(R (R Z632 u69 69) u93 93),(R (R Z632 u69 69) u93 93)⟩,Z1286,(R u6 Z1915 6),(R Z2644 u123 123)⟩,⟨⟨(R u1 Z804 1),Z3907,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1409,Z2122,Z2781⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2805,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z856,Z3937,Z856,Z856⟩,(R (R (R u29 Z1454 29) u61 61) u157 157),(R u107 Z2205 107)⟩,⟨⟨(R u71 Z313 71),Z2903,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z988,Z4025,Z988,Z988⟩,(R u1 Z1653 1),Z2361⟩,⟨⟨(R u107 Z507 107),Z3353,(R u107 Z507 107),(R u107 Z507 107)⟩,⟨(R u71 Z1146 71),Z4156,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R (R Z1825 u52 52) u164 164),Z2551⟩,⟨⟨(R u70 Z676 70),Z3690,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1321 u122 122),(R u7 Z1962 7),Z2703⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2823,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z892,Z3957,Z892,Z892⟩,Z1499,(R u60 (R u48 Z2242 48) 60)⟩,⟨⟨(R u1 Z379 1),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u29 Z1019 29),Z4047,(R u29 Z1019 29),(R u29 Z1019 29)⟩,Z1699,(R u48 Z2392 48)⟩,⟨⟨(R Z552 u140 140),Z3415,(R Z552 u140 140),(R Z552 u140 140)⟩,Z1186,Z1842,Z2586⟩,⟨⟨(R u71 Z714 71),Z3757,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1360,(R u71 Z2000 71),Z2742⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2844,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z923,Z3979,Z923,Z923⟩,(R u32 Z1543 32),(R (R Z2299 u61 61) u173 173)⟩,⟨⟨Z431,Z3231,Z431,Z431⟩,⟨(R u6 Z1071 6),Z4072,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1733,(R u48 Z2444 48)⟩,⟨⟨(R u29 Z586 29),Z3498,(R u29 Z586 29),(R u29 Z586 29)⟩,(R u57 (R u29 Z1234 29) 57),Z1886,Z2621⟩,⟨⟨(R u32 Z751 32),Z3895,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u32 Z1386 32),Z2038,Z2762⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2875,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z950,Z4003,Z950,Z950⟩,(R u32 Z1589 32),(R u48 Z2332 48)⟩,⟨⟨Z463,(R (R (R Z3313 u96 96) u112 112) u124 124),Z463,Z463⟩,⟨Z1105,Z4119,Z1105,Z1105⟩,Z1778,(R u57 Z2505 57)⟩,⟨⟨(R u6 Z641 6),Z3632,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R Z1294 u58 58) u154 154),(R u6 Z1923 6),Z2676⟩,⟨⟨(R Z814 u145 145),Z3915,(R Z814 u145 145),(R Z814 u145 145)⟩,(R (R Z1426 u96 96) u124 124),(R (R Z2138 u58 58) u170 170),Z2785⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z2791,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z830 65),Z3922,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u29 Z1434 29),Z2154⟩,⟨⟨(R u7 Z293 7),(R (R (R Z2885 u52 52) u64 64) u184 184),(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z963,Z4008,Z963,Z963⟩,(R u32 Z1601 32),Z2337⟩,⟨⟨Z474,Z3319,Z474,Z474⟩,⟨(R u7 Z1120 7),Z4135,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u107 Z1789 107),(R u121 Z2522 121)⟩,⟨⟨(R u6 Z650 6),Z3642,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1300,(R u70 Z1938 70),Z2685⟩⟩,⟨⟨⟨Z35,Z2810,Z35,Z35⟩,⟨Z868,Z3942,Z868,Z868⟩,(R u32 (R u29 Z1485 29) 32),(R (R u107 (R Z2220 u105 105) 107) u123 123)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z2909,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z995,Z4031,Z995,Z995⟩,(R u65 Z1673 65),Z2374⟩,⟨⟨(R u107 Z519 107),Z3376,(R u107 Z519 107),(R u107 Z519 107)⟩,⟨(R u71 Z1155 71),Z4163,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1830,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R u7 Z688 7),Z3703,(R u7 Z688 7),(R u7 Z688 7)⟩,(R (R Z1344 u59 59) u155 155),(R u7 Z1973 7),Z2713⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2832,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z900,Z3966,Z900,Z900⟩,(R (R Z1529 u93 93) u96 96),Z2264⟩,⟨⟨(R u65 Z396 65),Z3198,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1037,Z4056,Z1037,Z1037⟩,Z1710,(R u107 Z2420 107)⟩,⟨⟨Z563,Z3425,Z563,Z563⟩,(R Z1210 u96 96),Z1850,(R Z2593 u122 122)⟩,⟨⟨(R u71 Z726 71),Z3816,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1372 u123 123),Z2011,(R Z2751 u125 125)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2850,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z929,Z3984,Z929,Z929⟩,(R u29 Z1549 29),Z2311⟩,⟨⟨Z442,Z3245,Z442,Z442⟩,⟨(R Z1079 u150 150),Z4104,(R Z1079 u150 150),(R Z1079 u150 150)⟩,Z1744,(R (R (R u48 Z2459 48) u64 64) u176 176)⟩,⟨⟨Z607,Z3517,Z607,Z607⟩,(R u121 Z1257 121),(R Z1900 u69 69),Z2630⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z3900,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,(R u60 Z1391 60),(R u57 Z2070 57),Z2768⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2796,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z837 65),Z3928,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u29 Z1442 29),(R (R Z2164 u105 105) u122 122)⟩,⟨⟨(R u71 Z302 71),Z2892,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R (R Z977 u52 52) u148 148),Z4014,(R (R Z977 u52 52) u148 148),(R (R Z977 u52 52) u148 148)⟩,(R (R (R u32 Z1612 32) u64 64) u160 160),(R u48 Z2342 48)⟩,⟨⟨Z495,Z3323,Z495,Z495⟩,⟨(R u7 Z1127 7),Z4147,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1803,(R u121 Z2529 121)⟩,⟨⟨(R u70 Z661 70),Z3649,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1307,(R u70 Z1946 70),(R Z2694 u124 124)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2814,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z876,Z3946,Z876,Z876⟩,(R u29 Z1490 29),(R u60 (R u48 Z2235 48) 60)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u57 Z2927 57),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z999,Z4037,Z999,Z999⟩,(R u65 Z1685 65),(R Z2379 u112 112)⟩,⟨⟨Z532,Z3384,Z532,Z532⟩,(R u32 Z1168 32),Z1835,Z2571⟩,⟨⟨(R u7 Z697 7),Z3746,(R u7 Z697 7),(R u7 Z697 7)⟩,(R (R Z1348 u59 59) u155 155),(R u7 Z1978 7),(R (R Z2724 u61 61) u181 181)⟩⟩,⟨⟨⟨Z162,Z2836,Z162,Z162⟩,⟨Z907,Z3970,Z907,Z907⟩,(R u32 (R u29 Z1535 29) 32),Z2278⟩,⟨⟨(R u65 Z408 65),(R (R Z3205 u122 122) u125 125),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R (R Z1056 u69 69) u93 93),Z4061,(R (R Z1056 u69 69) u93 93),(R (R Z1056 u69 69) u93 93)⟩,Z1721,(R u107 Z2425 107)⟩,⟨⟨Z575,Z3445,Z575,Z575⟩,(R u57 Z1220 57),Z1866,Z2613⟩,⟨⟨(R u71 Z732 71),Z3821,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u32 Z1376 32),Z2017,Z2755⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2856,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z937,Z3992,Z937,Z937⟩,Z1578,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z450,(R (R Z3258 u123 123) u125 125),Z450,Z450⟩,⟨(R u70 Z1093 70),Z4109,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1752,(R u57 Z2490 57)⟩,⟨⟨(R (R Z627 u69 69) u93 93),Z3524,(R (R Z627 u69 69) u93 93),(R (R Z627 u69 69) u93 93)⟩,Z1274,(R u6 Z1909 6),Z2639⟩,⟨⟨(R u1 Z798 1),Z3904,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u60 Z1395 60),(R u57 Z2083 57),Z2777⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2802,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z849,Z3932,Z849,Z849⟩,(R (R (R u29 Z1451 29) u61 61) u157 157),(R (R Z2168 u105 105) u122 122)⟩,⟨⟨(R u71 Z310 71),Z2899,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z981,Z4020,Z981,Z981⟩,(R u1 Z1647 1),Z2348⟩,⟨⟨Z503,Z3328,Z503,Z503⟩,⟨(R u71 Z1139 71),Z4152,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1821 u164 164),Z2541⟩,⟨⟨(R u70 Z670 70),Z3665,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1318 u122 122),(R u70 Z1951 70),(R Z2699 u124 124)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2819,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z884,Z3950,Z884,Z884⟩,(R u32 Z1494 32),(R u60 Z2239 60)⟩,⟨⟨(R u1 Z373 1),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1003,Z4043,Z1003,Z1003⟩,Z1695,(R u48 Z2385 48)⟩,⟨⟨(R Z549 u140 140),Z3390,(R Z549 u140 140),(R Z549 u140 140)⟩,Z1176,Z1839,Z2579⟩,⟨⟨(R u7 Z704 7),Z3753,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1353,(R u71 Z1994 71),Z2732⟩⟩,⟨⟨⟨Z188,Z2840,Z188,Z188⟩,⟨Z916,Z3976,Z916,Z916⟩,(R u32 Z1539 32),Z2287⟩,⟨⟨Z424,(R (R Z3209 u122 122) u125 125),Z424,Z424⟩,⟨(R u6 Z1065 6),Z4068,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1727,(R u48 Z2437 48)⟩,⟨⟨Z579,Z3491,Z579,Z579⟩,(R u57 (R u29 Z1229 29) 57),Z1880,(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨(R u32 Z745 32),Z3854,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u60 (R u32 Z1382 32) 60),(R u48 Z2025 48),Z2759⟩⟩,⟨⟨⟨(R u70 Z276 70),Z2862,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z947,Z3998,Z947,Z947⟩,(R (R Z1583 u93 93) u96 96),Z2329⟩,⟨⟨Z457,(R (R Z3263 u123 123) u125 125),Z457,Z457⟩,⟨(R u70 Z1100 70),Z4116,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u107 Z1774 107),(R u57 Z2499 57)⟩,⟨⟨Z633,Z3548,Z633,Z633⟩,(R (R Z1291 u58 58) u154 154),(R u6 Z1918 6),(R Z2645 u123 123)⟩,⟨⟨(R u1 Z806 1),Z3908,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1415,Z2124,Z2782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2806,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z858,Z3938,Z858,Z858⟩,Z1481,(R u107 Z2214 107)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z2905,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z989,Z4026,Z989,Z989⟩,(R u1 Z1655 1),Z2362⟩,⟨⟨(R u107 Z510 107),Z3359,(R u107 Z510 107),(R u107 Z510 107)⟩,⟨(R u71 Z1148 71),Z4157,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1826,Z2560⟩,⟨⟨(R u70 Z677 70),Z3691,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1322,(R u7 Z1965 7),Z2704⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2824,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z894,Z3958,Z894,Z894⟩,Z1500,(R u60 Z2243 60)⟩,⟨⟨(R u1 Z382 1),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u29 Z1022 29),Z4048,(R u29 Z1022 29),(R u29 Z1022 29)⟩,Z1701,Z2396⟩,⟨⟨(R Z553 u140 140),Z3417,(R Z553 u140 140),(R Z553 u140 140)⟩,Z1190,Z1846,(R Z2588 u122 122)⟩,⟨⟨(R u71 Z717 71),Z3773,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1362,(R u71 Z2002 71),Z2745⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2845,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z924,Z3980,Z924,Z924⟩,(R u32 Z1544 32),(R (R Z2300 u61 61) u173 173)⟩,⟨⟨Z433,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),Z433,Z433⟩,⟨(R u6 Z1073 6),Z4073,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1736,(R u48 Z2448 48)⟩,⟨⟨(R u29 Z590 29),Z3500,(R u29 Z590 29),(R u29 Z590 29)⟩,(R u57 (R u29 Z1235 29) 57),Z1889,Z2623⟩,⟨⟨(R u48 Z752 48),Z3896,(R u48 Z752 48),(R u48 Z752 48)⟩,(R u32 Z1387 32),Z2043,Z2764⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R (R Z2880 u52 52) u64 64) u184 184),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z951,Z4004,Z951,Z951⟩,(R u32 Z1590 32),(R u48 Z2333 48)⟩,⟨⟨Z466,(R (R (R Z3315 u96 96) u112 112) u124 124),Z466,Z466⟩,⟨Z1110,Z4121,Z1110,Z1110⟩,(R u107 Z1780 107),(R u57 Z2506 57)⟩,⟨⟨(R u6 Z642 6),Z3633,(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R Z1295 u58 58) u154 154),(R u6 Z1924 6),Z2677⟩,⟨⟨(R u65 Z821 65),Z3916,(R u65 Z821 65),(R u65 Z821 65)⟩,(R (R Z1427 u96 96) u124 124),(R (R Z2140 u58 58) u170 170),Z2786⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2792,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z832 65),Z3925,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u29 Z1436 29),Z2156⟩,⟨⟨(R u7 Z295 7),Z2886,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R (R Z973 u52 52) u148 148),Z4011,(R (R Z973 u52 52) u148 148),(R (R Z973 u52 52) u148 148)⟩,(R (R (R u32 Z1609 32) u64 64) u160 160),Z2339⟩,⟨⟨Z477,Z3320,Z477,Z477⟩,⟨(R u7 Z1122 7),Z4136,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1795,(R u121 Z2523 121)⟩,⟨⟨(R u6 Z651 6),Z3644,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1301,(R u70 Z1940 70),Z2686⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2811,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z872,Z3943,Z872,Z872⟩,(R u29 Z1486 29),(R (R u107 (R Z2222 u105 105) 107) u123 123)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z2910,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z996,Z4032,Z996,Z996⟩,(R u65 Z1676 65),(R Z2376 u112 112)⟩,⟨⟨Z521,Z3378,Z521,Z521⟩,⟨(R u71 Z1156 71),Z4164,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1832,(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨(R u7 Z691 7),Z3706,(R u7 Z691 7),(R u7 Z691 7)⟩,(R (R Z1345 u59 59) u155 155),(R u7 Z1974 7),Z2719⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2833,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z902,Z3967,Z902,Z902⟩,(R (R Z1530 u93 93) u96 96),(R (R Z2275 u112 112) u124 124)⟩,⟨⟨(R u65 Z399 65),Z3199,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1043,Z4057,Z1043,Z1043⟩,Z1715,(R u107 Z2421 107)⟩,⟨⟨Z568,Z3427,Z568,Z568⟩,(R Z1213 u96 96),Z1851,Z2594⟩,⟨⟨(R u71 Z727 71),Z3817,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1373 u123 123),(R u48 Z2013 48),(R Z2752 u125 125)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2853,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z931,Z3985,Z931,Z931⟩,(R u29 Z1550 29),Z2317⟩,⟨⟨Z443,Z3246,Z443,Z443⟩,⟨(R u70 Z1086 70),Z4106,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1745,(R (R (R u48 Z2460 48) u64 64) u176 176)⟩,⟨⟨Z610,Z3519,Z610,Z610⟩,(R u121 Z1258 121),(R Z1901 u69 69),Z2632⟩,⟨⟨(R (R Z791 u96 96) u112 112),Z3901,(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,(R u32 Z1392 32),(R u57 Z2072 57),Z2770⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2797,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z840,Z3929,Z840,Z840⟩,(R u29 Z1445 29),(R Z2165 u105 105)⟩,⟨⟨(R u71 Z303 71),Z2893,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z978,Z4015,Z978,Z978⟩,(R (R (R u32 Z1613 32) u64 64) u160 160),(R u48 Z2343 48)⟩,⟨⟨(R Z496 u43 43),Z3325,(R Z496 u43 43),(R Z496 u43 43)⟩,⟨(R u7 Z1129 7),Z4148,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1806,(R u121 Z2531 121)⟩,⟨⟨(R u70 Z664 70),Z3651,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1309,(R u70 Z1947 70),(R Z2695 u124 124)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2815,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z878,Z3947,Z878,Z878⟩,(R u29 Z1491 29),(R u48 Z2236 48)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u57 Z2928 57),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1000,Z4039,Z1000,Z1000⟩,(R Z1687 u105 105),(R Z2381 u112 112)⟩,⟨⟨Z534,Z3385,Z534,Z534⟩,Z1170,Z1836,Z2573⟩,⟨⟨(R u7 Z700 7),Z3749,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1349,(R u71 Z1988 71),(R (R Z2725 u61 61) u181 181)⟩⟩,⟨⟨⟨Z163,Z2837,Z163,Z163⟩,⟨Z909,Z3971,Z909,Z909⟩,(R u32 (R u29 Z1536 29) 32),Z2280⟩,⟨⟨(R u65 Z411 65),(R (R Z3206 u122 122) u125 125),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1057,Z4062,Z1057,Z1057⟩,Z1722,(R u107 Z2427 107)⟩,⟨⟨Z576,Z3446,Z576,Z576⟩,(R u57 (R u29 Z1223 29) 57),Z1869,(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨⟨Z735,Z3823,Z735,Z735⟩,(R u60 Z1379 60),(R u48 Z2019 48),Z2756⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2857,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z939,Z3993,Z939,Z939⟩,Z1579,(R Z2326 u125 125)⟩,⟨⟨Z451,(R (R Z3259 u123 123) u125 125),Z451,Z451⟩,⟨(R u70 Z1095 70),Z4111,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1758,(R u57 Z2493 57)⟩,⟨⟨(R (R Z630 u69 69) u93 93),Z3545,(R (R Z630 u69 69) u93 93),(R (R Z630 u69 69) u93 93)⟩,Z1275,(R u6 Z1912 6),(R Z2641 u123 123)⟩,⟨⟨(R u1 Z800 1),Z3905,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1403,(R Z2086 u43 43),Z2778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2803,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z850,Z3935,Z850,Z850⟩,(R (R (R u29 Z1452 29) u61 61) u157 157),(R u107 Z2201 107)⟩,⟨⟨(R u71 Z311 71),Z2900,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z984,Z4021,Z984,Z984⟩,(R u1 Z1649 1),Z2354⟩,⟨⟨(R u107 Z504 107),Z3351,(R u107 Z504 107),(R u107 Z504 107)⟩,⟨(R u71 Z1142 71),Z4153,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R (R Z1823 u52 52) u164 164),Z2547⟩,⟨⟨(R u70 Z673 70),Z3670,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1319 u122 122),Z1952,Z2700⟩⟩,⟨⟨⟨Z88,Z2820,Z88,Z88⟩,⟨Z886,Z3955,Z886,Z886⟩,(R u32 Z1496 32),(R u60 (R u48 Z2240 48) 60)⟩,⟨⟨(R u1 Z376 1),Z3158,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1004,Z4044,Z1004,Z1004⟩,Z1696,(R u48 Z2386 48)⟩,⟨⟨(R Z550 u140 140),Z3412,(R Z550 u140 140),(R Z550 u140 140)⟩,(R u32 Z1178 32),Z1840,Z2580⟩,⟨⟨(R u7 Z706 7),Z3754,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1354,(R u71 Z1997 71),Z2733⟩⟩,⟨⟨⟨Z189,Z2841,Z189,Z189⟩,⟨Z919,Z3977,Z919,Z919⟩,(R u32 Z1540 32),Z2289⟩,⟨⟨Z425,(R Z3210 u122 122),Z425,Z425⟩,⟨(R u6 Z1067 6),Z4070,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1730,(R u48 Z2439 48)⟩,⟨⟨Z580,Z3495,Z580,Z580⟩,(R u57 Z1231 57),Z1883,(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨(R u48 Z746 48),Z3866,(R u48 Z746 48),(R u48 Z746 48)⟩,(R u60 Z1384 60),(R u48 Z2028 48),Z2760⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2863,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z948,Z4001,Z948,Z948⟩,(R (R Z1584 u93 93) u96 96),(R u48 Z2330 48)⟩,⟨⟨Z459,Z3292,Z459,Z459⟩,⟨(R u70 Z1102 70),Z4117,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1775,(R u57 Z2502 57)⟩,⟨⟨(R u6 Z635 6),Z3550,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R Z1292 u58 58) u154 154),(R u6 Z1920 6),(R Z2646 u123 123)⟩,⟨⟨(R u1 Z808 1),Z3909,(R u1 Z808 1),(R u1 Z808 1)⟩,(R (R Z1423 u96 96) u124 124),Z2126,Z2783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2807,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z860,Z3939,Z860,Z860⟩,(R u32 (R u29 Z1482 29) 32),(R (R u107 (R Z2217 u105 105) 107) u123 123)⟩,⟨⟨Z315,Z2906,Z315,Z315⟩,⟨Z990,Z4027,Z990,Z990⟩,(R u1 Z1656 1),Z2363⟩,⟨⟨Z512,Z3372,Z512,Z512⟩,⟨(R u71 Z1150 71),Z4158,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1827,(R (R (R Z2562 u52 52) u58 58) u178 178)⟩,⟨⟨(R u70 Z679 70),Z3696,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1333,(R u7 Z1967 7),Z2706⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2829,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z895,Z3961,Z895,Z895⟩,Z1525,(R u107 Z2251 107)⟩,⟨⟨(R u1 Z383 1),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R Z1027 u5 5),Z4051,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1704,Z2398⟩,⟨⟨Z555,Z3420,Z555,Z555⟩,Z1193,Z1847,(R Z2589 u122 122)⟩,⟨⟨(R u71 Z720 71),Z3810,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1365,(R u71 Z2003 71),(R Z2747 u125 125)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2846,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z925,Z3981,Z925,Z925⟩,(R u29 Z1545 29),(R (R Z2301 u61 61) u173 173)⟩,⟨⟨Z434,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),Z434,Z434⟩,⟨(R u6 Z1074 6),Z4075,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1741,(R u48 Z2450 48)⟩,⟨⟨(R u29 Z596 29),Z3501,(R u29 Z596 29),(R u29 Z596 29)⟩,(R u121 Z1246 121),Z1890,Z2624⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z3897,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,(R u60 (R u32 Z1388 32) 60),Z2049,Z2765⟩⟩,⟨⟨⟨(R u7 Z285 7),(R (R (R Z2881 u52 52) u64 64) u184 184),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z952,Z4005,Z952,Z952⟩,(R u32 Z1595 32),Z2334⟩,⟨⟨Z468,(R (R (R Z3316 u96 96) u112 112) u124 124),Z468,Z468⟩,⟨(R u7 Z1113 7),Z4122,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u107 Z1783 107),Z2511⟩,⟨⟨(R u6 Z644 6),Z3635,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1296,(R u6 Z1925 6),Z2679⟩,⟨⟨(R u65 Z824 65),Z3917,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u29 Z1429 29),(R (R Z2141 u58 58) u170 170),Z2787⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2388665 ok2388665)
