import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1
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
private def s2454613 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 140754468700348) (lf 286725) (lf 286725)) (node (lf 11208532131) (lf 11275395112) (lf 11208532131) (lf 11208532131)) (lf 1040447) (lf 1117012018828214424)) (node (node (lf 647175) (lf 3277079) (lf 647175) (lf 647175)) (node (lf 6789194545579406164104) (lf 10201333784) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 8412670172895966150788) (lf 69825364451407)) (node (node (lf 117110136348821) (lf 3162439) (lf 117110136348821) (lf 117110136348821)) (node (lf 8781505959783715651750) (lf 125358687682646) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 7315497035) (lf 7449927719)) (node (node (lf 2214830107) (lf 3408249) (lf 2214830107) (lf 2214830107)) (lf 136351858360472) (lf 14698602707) (lf 1648386740299874350))) (node (node (node (lf 1597603) (lf 1153061708313116862) (lf 1597603) (lf 1597603)) (node (lf 88253503491431971867082756) (lf 15301927012) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 4094042145) (lf 122610245001371)) (node (node (lf 139273) (lf 3162407) (lf 139273) (lf 139273)) (node (lf 129205167022243) (lf 15704850472) (lf 129205167022243) (lf 129205167022243)) (lf 118211393151171) (lf 1144036915530023070)) (node (node (lf 118208171548823) (lf 3391829) (lf 118208171548823) (lf 118208171548823)) (node (lf 417811) (lf 16643981408) (lf 417811) (lf 417811)) (lf 15906611405) (lf 6913040457)) (node (node (lf 14832378013) (lf 3408255) (lf 14832378013) (lf 14832378013)) (lf 103916399583387) (lf 119311307530389) (lf 140203773452463))) (node (node (node (lf 1122439) (lf 3350935) (lf 1122439) (lf 1122439)) (node (lf 1368103) (lf 12080783412) (lf 1368103) (lf 1368103)) (lf 13356277955) (lf 53332555767885)) (node (node (lf 82814444134824463330082835) (lf 3309873) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11879686315) (lf 109963645616186) (lf 11879686315) (lf 11879686315)) (lf 110514274869385) (lf 6913024035)) (node (node (lf 119307817394325) (lf 3277149) (lf 119307817394325) (lf 119307817394325)) (node (lf 11363464594523139899412) (lf 139654620758136) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 14966989007) (lf 129207851638955)) (node (node (lf 10805829787) (lf 12080685108) (lf 10805829787) (lf 10805829787)) (lf 33539064504365) (lf 1540282755446358086) (lf 140753461969072))) (node (node (node (lf 630813) (lf 3326221) (lf 630813) (lf 630813)) (node (lf 26940786663461) (lf 15436226662) (lf 26940786663461) (lf 26940786663461)) (lf 55531042086981) (lf 1135028616763703500)) (node (node (lf 46731190542357) (lf 3178813) (lf 46731190542357) (lf 46731190542357)) (node (lf 3154468903) (lf 126457259802696) (lf 3154468903) (lf 3154468903)) (lf 1486230763086635074) (lf 59930162520101)) (node (node (lf 10404368998033204142098) (lf 3457383) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 846777897163456660) (lf 14027432137) (lf 130307900350637)) (node (node (lf 53328528777241) (lf 15436128358) (lf 53328528777241) (lf 53328528777241)) (lf 139100906021037) (lf 999917878962077846) (lf 16711876792)))) (node (node (node (node (lf 286739) (lf 210015244632158) (lf 286739) (lf 286739)) (node (lf 11476983971) (lf 12483354682) (lf 11476983971) (lf 11476983971)) (lf 69823216705583) (lf 52232909905947)) (node (node (lf 9961593105864873607174) (lf 3424537) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 828759099802173576) (lf 136349643374616) (lf 828759099802173576) (lf 828759099802173576)) (lf 47834058006599) (lf 105784551419033653416149022)) (node (node (lf 7822230220957683957892) (lf 3424585) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11215841098488869093392) (lf 138552827412566) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 6241755205) (lf 61029808136231)) (node (node (lf 2214830101) (lf 3506553) (lf 2214830101) (lf 2214830101)) (lf 34638576115739) (lf 14698569875) (lf 16040943791))) (node (node (node (lf 172037) (lf 17249067257) (lf 172037) (lf 172037)) (node (lf 125905424130211) (lf 1917063) (lf 125905424130211) (lf 125905424130211)) (lf 1441185969645944864) (lf 990912328639266970)) (node (node (lf 1187977) (lf 3408169) (lf 1187977) (lf 1187977)) (node (lf 1053944578930204834) (lf 102266661453876) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 7896134315035445444742) (lf 53332689952801)) (node (node (lf 963857191877664902) (lf 3539285) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 12148170915) (lf 15705342052) (lf 12148170915) (lf 12148170915)) (lf 5436465223) (lf 6912811049)) (node (node (lf 8117414157133615939732) (lf 57349) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 102816351084699) (lf 119311307415701) (lf 16040960177))) (node (node (node (lf 1122313) (lf 3514795) (lf 1122313) (lf 1122313)) (node (lf 3154436131) (lf 13422960712) (lf 3154436131) (lf 3154436131)) (lf 13624729795) (lf 68725987057693)) (node (node (lf 14161191059) (lf 3473717) (lf 14161191059) (lf 14161191059)) (node (lf 11879686309) (lf 12483035194) (lf 11879686309) (lf 11879686309)) (lf 119311039013061) (lf 15369789635)) (node (node (lf 119309428072601) (lf 3375457) (lf 119309428072601) (lf 119309428072601)) (lf 101716973740181) (lf 16040714443) (lf 1062978719843958954)) (node (node (lf 10671579287) (lf 13422862408) (lf 10671579287) (lf 10671579287)) (lf 68723570860061) (lf 1540282755446259734) (lf 679987))) (node (node (node (lf 1417361) (lf 3260687) (lf 1417361) (lf 1417361)) (node (lf 3288670245) (lf 16644186232) (lf 3288670245) (lf 3288670245)) (lf 117111478853827) (lf 1135028616360984732)) (node (node (lf 83418980732527781374738436) (lf 3375425) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7449468967) (lf 139651399532616) (lf 7449468967) (lf 7449468967)) (lf 129206375243971) (lf 13134568224772871192612)) (node (node (lf 120407194837147) (lf 3285391) (lf 120407194837147) (lf 120407194837147)) (lf 170428463464486) (lf 6107603027) (lf 15906676941)) (node (node (lf 88521357631641) (lf 16644087928) (lf 88521357631641) (lf 88521357631641)) (lf 851282596235411612) (lf 119311441764505) (lf 208915598770268)))) (node (node (node (node (lf 1204357) (lf 1720444884026638398) (lf 1204357) (lf 1204357)) (node (lf 8338730055520019054755) (lf 14228185172) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 140200551866543) (lf 12765570287955624935450)) (node (node (lf 1302663) (lf 3195163) (lf 1302663) (lf 1302663)) (node (lf 102816082665643) (lf 102265856147496) (lf 102816082665643) (lf 102816082665643)) (lf 56630687948871) (lf 122610245099679)) (node (node (lf 2080579607) (lf 3244363) (lf 2080579607) (lf 2080579607)) (node (lf 797232803100295312) (lf 126458467762266) (lf 797232803100295312) (lf 797232803100295312)) (lf 13758980293) (lf 131407143297191)) (node (node (lf 6241361941) (lf 3375485) (lf 6241361941) (lf 6241361941)) (lf 11584834534455803985946) (lf 51132995510293) (lf 17114718415))) (node (node (node (lf 1220741) (lf 3187075) (lf 1220741) (lf 1220741)) (node (lf 99517413531813) (lf 16912539772) (lf 99517413531813) (lf 99517413531813)) (lf 4765294659) (lf 53332555817037)) (node (node (lf 1204243) (lf 3195179) (lf 1204243) (lf 1204243)) (node (lf 4094009387) (lf 119858847760436) (lf 4094009387) (lf 4094009387)) (lf 8486466157489704943750) (lf 12986944728738600452128)) (node (node (lf 1261025489527685140) (lf 3473751) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 837768498751226002) (lf 15705358438) (lf 837768498751226002) (lf 837768498751226002)) (lf 6375989323) (lf 8120770601)) (node (node (lf 4228128799) (lf 1187845) (lf 4228128799) (lf 4228128799)) (lf 855787295844155546) (lf 990910679573217428) (lf 17248919761))) (node (node (node (lf 110512261243017) (lf 3211529) (lf 110512261243017) (lf 110512261243017)) (node (lf 96218610196643) (lf 14362484822) (lf 96218610196643) (lf 96218610196643)) (lf 15235375299) (lf 105181121517887267174711324)) (node (node (lf 12013756563) (lf 3408183) (lf 12013756563) (lf 12013756563)) (node (lf 15906218149) (lf 136351925076026) (lf 15906218149) (lf 15906218149)) (lf 972891882211819716) (lf 15504007331)) (node (node (lf 7969822186296669536392) (lf 3514795) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 103916265447589) (lf 8781650092566125297862) (lf 68726792429613)) (node (node (lf 14966579351) (lf 14362386518) (lf 14966579351) (lf 14966579351)) (lf 8389107757) (lf 122610110881991) (lf 1728691))) (node (node (node (lf 1679493) (lf 3522835) (lf 1679493) (lf 1679493)) (node (lf 101716168335525) (lf 17046839422) (lf 101716168335525) (lf 101716168335525)) (lf 125908377182403) (lf 69825498701915)) (node (node (lf 99516071190675) (lf 3522881) (lf 99516071190675) (lf 99516071190675)) (node (lf 12819243183) (lf 125358553464916) (lf 12819243183) (lf 12819243183)) (lf 129207314800843) (lf 129757741859012)) (node (node (lf 102815008776339) (lf 3359091) (lf 102815008776339) (lf 102815008776339)) (lf 1396149972701069334) (lf 5839151171) (lf 139104127590605)) (node (node (lf 1335331) (lf 17046741118) (lf 1335331) (lf 1335331)) (lf 1135011022027194524) (lf 136903762026697) (lf 1711436585126035516)))) (node (node (node (node (lf 1335431) (lf 140203773386943) (lf 1335431) (lf 1335431)) (node (lf 55528894275619) (lf 14630838362) (lf 55528894275619) (lf 55528894275619)) (lf 139650796044446) (lf 122610379350219)) (node (node (lf 1695903) (lf 3277089) (lf 1695903) (lf 1695903)) (node (lf 129205167038635) (lf 119858042454056) (lf 129205167038635) (lf 129205167038635)) (lf 127007083520195) (lf 140202699579551)) (node (node (lf 5838725143) (lf 3211601) (lf 5838725143) (lf 5838725143)) (node (lf 3557187619) (lf 139652607492186) (lf 3557187619) (lf 3557187619)) (lf 14832771277) (lf 127008761233574)) (node (node (lf 12684861595) (lf 3506557) (lf 12684861595) (lf 12684861595)) (lf 105016045559979) (lf 12544200348022960848916) (lf 131407411994799))) (node (node (node (lf 73735) (lf 3260675) (lf 73735) (lf 73735)) (node (lf 6641602578041397330052) (lf 10201735192) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 5033746499) (lf 68725718605909)) (node (node (lf 1812127763) (lf 3178801) (lf 1812127763) (lf 1812127763)) (node (lf 7315267629) (lf 15704948788) (lf 7315267629) (lf 7315267629)) (lf 5436416009) (lf 6913040483)) (node (node (lf 101715094462613) (lf 3391835) (lf 101715094462613) (lf 101715094462613)) (node (lf 33538661720085) (lf 16644915320) (lf 33538661720085) (lf 33538661720085)) (lf 7449862223) (lf 130307900137643)) (node (node (lf 6375596059) (lf 10201636888) (lf 6375596059) (lf 6375596059)) (lf 4094124085) (lf 1761367) (lf 140753462198480))) (node (node (node (lf 237585) (lf 3195149) (lf 237585) (lf 237585)) (node (lf 783718705347707014) (lf 1187936) (lf 783718705347707014) (lf 783718705347707014)) (lf 46734412128323) (lf 139103053766861)) (node (node (lf 29138736029715) (lf 3359035) (lf 29138736029715) (lf 29138736029715)) (node (lf 3288719403) (lf 117661166649416) (lf 3288719403) (lf 3288719403)) (lf 972891882211803272) (lf 1876069)) (node (node (lf 50031738724379) (lf 3375461) (lf 50031738724379) (lf 50031738724379)) (lf 846777897163571364) (lf 53331750395977) (lf 15906726093)) (node (node (lf 2214846489) (lf 1089632) (lf 2214846489) (lf 2214846489)) (lf 95509714816837451367415836) (lf 122609976533143) (lf 141303956054201))) (node (node (node (lf 918828892453732484) (lf 3277077) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 101716168335497) (lf 109961363914776) (lf 101716168335497) (lf 101716168335497)) (lf 125908377247941) (lf 69825498701903)) (node (node (lf 117110136283283) (lf 3195205) (lf 117110136283283) (lf 117110136283283)) (node (lf 16040452267) (lf 138552693194836) (lf 16040452267) (lf 16040452267)) (lf 1053962173398221003) (lf 129757741613220)) (node (node (lf 837756402579759250) (lf 3506547) (lf 837756402579759250) (lf 837756402579759250)) (lf 136901614182553) (lf 14430150867) (lf 69826438291535)) (node (node (lf 2886000675) (lf 1187975) (lf 2886000675) (lf 2886000675)) (lf 4228341791) (lf 1117012018962530504) (lf 141304224522429))))) (node (node (node (node (node (lf 155655) (lf 139104060407996) (lf 155655) (lf 155655)) (node (lf 11476967587) (lf 12080021511) (lf 11476967587) (lf 11476967587)) (lf 8523341871) (lf 1794139)) (node (node (lf 385055) (lf 3293463) (lf 385055) (lf 385055)) (node (lf 828759099802173604) (lf 125354526933016) (lf 828759099802173604) (lf 828759099802173604)) (lf 8412670172896167501956) (lf 69825364451359)) (node (node (lf 6641530511650192507012) (lf 3227975) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1450033) (lf 126458199326806) (lf 1450033) (lf 1450033)) (lf 5436448837) (lf 6912794663)) (node (node (lf 1946378261) (lf 3424633) (lf 1946378261) (lf 1946378261)) (lf 1531963) (lf 14430134467) (lf 16040943847))) (node (node (node (lf 873787397950718084) (lf 140203706269886) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88255274378863047984037892) (lf 15435874311) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1441185969645944864) (lf 999920078253867210)) (node (node (lf 270353) (lf 3211559) (lf 270353) (lf 270353)) (node (lf 837765199746654370) (lf 136350717116456) (lf 837765199746654370) (lf 837765199746654370)) (lf 127007486173379) (lf 1144036915261587614)) (node (node (lf 118208171532435) (lf 3424597) (lf 118208171532435) (lf 118208171532435)) (node (lf 3959840803) (lf 16912449632) (lf 3959840803) (lf 3959840803)) (lf 8707854109071898132676) (lf 6913040425)) (node (node (lf 12684861589) (lf 3441023) (lf 12684861589) (lf 12684861589)) (lf 105015911276715) (lf 121510330785941) (lf 9372022478413690945710))) (node (node (node (lf 1237127) (lf 3416479) (lf 1237127) (lf 1237127)) (node (lf 2751782947) (lf 12482723857) (lf 2751782947) (lf 2751782947)) (lf 13624713411) (lf 68725987057749)) (node (node (lf 10134659219) (lf 3375413) (lf 10134659219) (lf 10134659219)) (node (lf 11611234469) (lf 116560715481146) (lf 11611234469) (lf 11611234469)) (lf 119311039013063) (lf 13060754226330580041762)) (node (node (lf 101715094446217) (lf 3277151) (lf 101715094446217) (lf 101715094446217)) (node (lf 1387141674136010772) (lf 139654889193596) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 16040730831) (lf 1071986469458690250)) (node (node (lf 10805829783) (lf 12482723845) (lf 10805829783) (lf 10805829783)) (lf 33539064504349) (lf 12617996332616565440534) (lf 140753327751344))) (node (node (node (lf 630829) (lf 3162383) (lf 630829) (lf 630829)) (node (lf 2751782949) (lf 1916945) (lf 2751782949) (lf 2751782949)) (lf 97926090784102505085681668) (lf 995415378645057692)) (node (node (lf 46732801155093) (lf 3244349) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228243499) (lf 15705112648) (lf 4228243499) (lf 4228243499)) (lf 120410416455883) (lf 55531981545509)) (node (node (lf 10404369013426501156891) (lf 3195245) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 4228276247) (lf 941365585509941392) (lf 139104127639757)) (node (node (lf 6509830173) (lf 1916933) (lf 6509830173) (lf 6509830173)) (lf 139100906021021) (lf 999917328870719638) (lf 140754200232120)))) (node (node (node (node (lf 548883) (lf 210015244632126) (lf 548883) (lf 548883)) (node (lf 12013854883) (lf 13422362631) (lf 12013854883) (lf 12013854883)) (lf 69823216705567) (lf 12765570287955625001034)) (node (node (lf 1302673) (lf 3490073) (lf 1302673) (lf 1302673)) (node (lf 828759099802157192) (lf 138548666662936) (lf 828759099802157192) (lf 828759099802157192)) (lf 56630687899719) (lf 105785658223678075989245982)) (node (node (lf 7822230220957885309060) (lf 3457353) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11879702701) (lf 139652339056726) (lf 11879702701) (lf 11879702701)) (lf 7315497029) (lf 13208364209366475784230)) (node (node (lf 4093911069) (lf 3539321) (lf 4093911069) (lf 4093911069)) (lf 94902964506261946789871642) (lf 8043744303020015894674) (lf 17114718439))) (node (node (node (lf 303109) (lf 17249050873) (lf 303109) (lf 303109)) (node (lf 99517413499043) (lf 16643981319) (lf 99517413499043) (lf 99517413499043)) (lf 175926021586976) (lf 999919527894007962)) (node (node (lf 1319057) (lf 3424553) (lf 1319057) (lf 1319057)) (node (lf 1417261) (lf 109963242962996) (lf 1417261) (lf 1417261)) (lf 8486430125394151096454) (lf 1585320401457348688)) (node (node (lf 963857191810515078) (lf 3359063) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12148170899) (lf 136354743648356) (lf 12148170899) (lf 12148170899)) (lf 6376005711) (lf 8121000009)) (node (node (lf 1302559) (lf 1105925) (lf 1302559) (lf 1302559)) (lf 7010609527555859234970) (lf 121510330671253) (lf 17248936145))) (node (node (node (lf 40134926082057) (lf 3547567) (lf 40134926082057) (lf 40134926082057)) (node (lf 6912532515) (lf 14227767313) (lf 6912532515) (lf 6912532515)) (lf 14161600707) (lf 68725718556749)) (node (node (lf 10403111059) (lf 3506485) (lf 10403111059) (lf 10403111059)) (node (lf 12685025453) (lf 125356808634426) (lf 12685025453) (lf 12685025453)) (lf 114912455598217) (lf 15369789603)) (node (node (lf 6789122479188201341064) (lf 3408225) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 103915996995749) (lf 14966972615) (lf 1071985919098699946)) (node (node (lf 12819095707) (lf 14227767301) (lf 12819095707) (lf 12819095707)) (lf 4094074925) (lf 12617996332616565440534) (lf 203416228479026))) (node (node (node (lf 1679505) (lf 3293455) (lf 1679505) (lf 1679505)) (node (lf 3288670217) (lf 16912449553) (lf 3288670217) (lf 3288670217)) (lf 125907571876035) (lf 1826911)) (node (node (lf 83418980840616371454885892) (lf 3408193) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 7449600047) (lf 117661971955796) (lf 7449600047) (lf 7449600047)) (lf 129207314784459) (lf 130307497681093)) (node (node (lf 102814874558611) (lf 3309935) (lf 102814874558611) (lf 102814874558611)) (lf 170428463464470) (lf 5704933443) (lf 15906676909)) (node (node (lf 88521290514576) (lf 16912449541) (lf 88521290514576) (lf 88521290514576)) (lf 1135011022429913260) (lf 136903762043081) (lf 208915598770236)))) (node (node (node (node (lf 1335429) (lf 141304358887647) (lf 1335429) (lf 1335429)) (node (lf 1351717) (lf 14362001415) (lf 1351717) (lf 1351717)) (lf 140200551866527) (lf 12765561280206010400794)) (node (node (lf 1433735) (lf 3244315) (lf 1433735) (lf 1433735)) (node (lf 129204361732267) (lf 109962437656616) (lf 129204361732267) (lf 129204361732267)) (lf 98531217785703672605851654) (lf 140202699612367)) (node (node (lf 47830836387863) (lf 3342667) (lf 47830836387863) (lf 47830836387863)) (node (lf 1466419) (lf 15705260122) (lf 1466419) (lf 1466419)) (lf 14832738507) (lf 130857387704518)) (node (node (lf 6241624093) (lf 3391869) (lf 6241624093) (lf 6241624093)) (lf 11584825526706189451290) (lf 1531274456545771588) (lf 17114718383))) (node (node (node (lf 1351813) (lf 3195139) (lf 1351813) (lf 1351813)) (node (lf 125905692598437) (lf 17046683655) (lf 125905692598437) (lf 125905692598437)) (lf 5033730115) (lf 68725987057755)) (node (node (lf 1543675923) (lf 3244331) (lf 1543675923) (lf 1543675923)) (node (lf 7315234859) (lf 12080382004) (lf 7315234859) (lf 7315234859)) (lf 1646665) (lf 1585320401457250336)) (node (node (lf 1261021641035644936) (lf 3490135) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1482805) (lf 136354877866086) (lf 1482805) (lf 1482805)) (lf 7449731147) (lf 131407546245323)) (node (node (lf 6375612447) (lf 1089553) (lf 6375612447) (lf 6375612447)) (lf 846779546229620890) (lf 972894631594852500) (lf 17248919729))) (node (node (node (lf 6198790635083801870468) (lf 3227913) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 127004935774371) (lf 14630469649) (lf 127004935774371) (lf 127004935774371)) (lf 8338874188302428700867) (lf 121510733455565)) (node (node (lf 14161240211) (lf 3424567) (lf 14161240211) (lf 14161240211)) (node (lf 15906349229) (lf 138550948364346) (lf 15906349229) (lf 15906349229)) (lf 936859236700815496) (lf 15772442819)) (node (node (lf 7969822190145161576584) (lf 3539297) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 103916265447573) (lf 1712209) (lf 1639370194458083372)) (node (node (lf 14966841503) (lf 14630469637) (lf 14966841503) (lf 14966841503)) (lf 8389107741) (lf 122610110881943) (lf 15168323762))) (node (node (node (lf 1417373) (lf 3178773) (lf 1417373) (lf 1417373)) (node (lf 92919941079177) (lf 92369177608216) (lf 92919941079177) (lf 92919941079177)) (lf 117111747322053) (lf 53332690001999)) (node (node (lf 117108257235091) (lf 3547567) (lf 117108257235091) (lf 117108257235091)) (node (lf 16040468655) (lf 126458065109076) (lf 16040468655) (lf 16040468655)) (lf 129207314768067) (lf 129757741858980)) (node (node (lf 120407194820755) (lf 3391859) (lf 120407194820755) (lf 120407194820755)) (lf 101716973658265) (lf 5839151123) (lf 139104127590573)) (node (node (lf 2617548835) (lf 139271) (lf 2617548835) (lf 2617548835)) (lf 1564735) (lf 119311307448473) (lf 1711436585126035516)))) (node (node (node (node (lf 1597575) (lf 140754603065566) (lf 1597575) (lf 1597575)) (node (lf 29140078370853) (lf 786439) (lf 29140078370853) (lf 29140078370853)) (lf 139650795946142) (lf 122610379350171)) (node (node (lf 1695919) (lf 3178789) (lf 1695919) (lf 1695919)) (node (lf 102816082649251) (lf 11275075624) (lf 102816082649251) (lf 102816082649251)) (lf 118211393167559) (lf 1144036915530088654)) (node (node (lf 84023517438318590189256710) (lf 3260753) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3557187603) (lf 15301640288) (lf 3557187603) (lf 3557187603)) (lf 15906513101) (lf 130857387475110)) (node (node (lf 14832345243) (lf 3539325) (lf 14832345243) (lf 14832345243)) (lf 105016045559963) (lf 1531274456545656852) (lf 140203773485263))) (node (node (node (lf 188423) (lf 3285391) (lf 188423) (lf 188423)) (node (lf 8412490009117514285188) (lf 11274616849) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 6644359235) (lf 51133398294557)) (node (node (lf 3422740499) (lf 3211569) (lf 3422740499) (lf 3422740499)) (node (lf 4094009381) (lf 136351522422836) (lf 4094009381) (lf 4094009381)) (lf 12101424440460528091144) (lf 6778806339)) (node (node (lf 101715094462601) (lf 3440987) (lf 101715094462601) (lf 101715094462601)) (node (lf 1387141674136125476) (lf 16913350780) (lf 1387141674136125476) (lf 1387141674136125476)) (lf 100949364644900102929465414) (lf 131407411962059)) (node (node (lf 4228112407) (lf 11274616837) (lf 4228112407) (lf 4228112407)) (lf 4094124077) (lf 52232641470487) (lf 140753462198448))) (node (node (node (lf 368657) (lf 3244301) (lf 368657) (lf 368657)) (node (lf 1035923583082487942) (lf 15301640209) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 55531042021443) (lf 139103053766813)) (node (node (lf 46730922074131) (lf 3391803) (lf 46730922074131) (lf 46730922074131)) (node (lf 3288719399) (lf 119860189937736) (lf 3288719399) (lf 3288719399)) (lf 1663051) (lf 7315693667)) (node (node (lf 50031738740763) (lf 3391845) (lf 50031738740763) (lf 50031738740763)) (lf 846777897163571348) (lf 12396576851988690042896) (lf 15906726061)) (node (node (lf 53328528793625) (lf 15301640197) (lf 53328528793625) (lf 53328528793625)) (lf 103916399665325) (lf 999917878962176198) (lf 17181909208))) (node (node (node (lf 253969) (lf 3162391) (lf 253969) (lf 253969)) (node (lf 101716705222821) (lf 116558433779736) (lf 101716705222821) (lf 101716705222821)) (lf 7822338331541218279556) (lf 69825498701855)) (node (node (lf 99516339658901) (lf 3227973) (lf 99516339658901) (lf 99516339658901)) (node (lf 12819226791) (lf 139652204838996) (lf 12819226791) (lf 12819226791)) (lf 1679437) (lf 1892455)) (node (node (lf 981871590655615122) (lf 3539315) (lf 981871590655615122) (lf 981871590655615122)) (lf 101716906541208) (lf 14698586323) (lf 69826438291503)) (node (node (lf 3422871587) (lf 10200743943) (lf 3422871587) (lf 3422871587)) (lf 8523341883) (lf 977398781112287384) (lf 139104127525053))))) (node (node (node (node (node (lf 286727) (lf 2089087) (lf 286727) (lf 286727)) (node (lf 12013838499) (lf 12080701492) (lf 12013838499) (lf 12013838499)) (lf 8523341855) (lf 52233044189211)) (node (node (lf 647199) (lf 3375385) (lf 647199) (lf 647199)) (node (lf 792726454291169416) (lf 126454038577176) (lf 792726454291169416) (lf 792726454291169416)) (lf 1630279) (lf 69825364418639)) (node (node (lf 7822122132367603810436) (lf 3260743) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3288719401) (lf 15705227350) (lf 3288719401) (lf 3288719401)) (lf 6241787981) (lf 61029808365639)) (node (node (lf 4093878299) (lf 3449251) (lf 4093878299) (lf 4093878299)) (lf 34638710399003) (lf 14430134419) (lf 17114718443))) (node (node (node (lf 1089541) (lf 141304359002361) (lf 1089541) (lf 1089541)) (node (lf 95119098552483) (lf 15436144742) (lf 95119098552483) (lf 95119098552483)) (lf 175926021685296) (lf 999920078253867162)) (node (node (lf 401425) (lf 3227943) (lf 401425) (lf 401425)) (node (lf 1053937981860438178) (lf 138549740404776) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 127008023044291) (lf 53332690051153)) (node (node (lf 711652314142883974) (lf 3473749) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 3959840787) (lf 17046683744) (lf 3959840787) (lf 3959840787)) (lf 1695823) (lf 8121016393)) (node (node (lf 14832345237) (lf 3506559) (lf 14832345237) (lf 14832345237)) (lf 105015911276699) (lf 121510599237829) (lf 17248936173))) (node (node (node (lf 1368199) (lf 3449251) (lf 1368199) (lf 1368199)) (node (lf 3154452519) (lf 12483436602) (lf 3154452519) (lf 3154452519)) (lf 14161584323) (lf 53332555767837)) (node (node (lf 10403094675) (lf 3391797) (lf 10403094675) (lf 10403094675)) (node (lf 12684992683) (lf 117660227125306) (lf 12684992683) (lf 12684992683)) (lf 114912455614601) (lf 15504023779)) (node (node (lf 119307280490633) (lf 3318163) (lf 119307280490633) (lf 119307280490633)) (lf 103916265447603) (lf 13893198023) (lf 1071986469458690218)) (node (node (lf 12819112095) (lf 12483338298) (lf 12819112095) (lf 12819112095)) (lf 68723570860085) (lf 1540282755446358038) (lf 811091))) (node (node (node (lf 9887797121271134814212) (lf 3211535) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 26940786663433) (lf 1917073) (lf 26940786663433) (lf 26940786663433)) (lf 97926681079912863791333380) (lf 1135028616763703452)) (node (node (lf 46732801187861) (lf 3277117) (lf 46732801187861) (lf 46732801187861)) (node (lf 7449468971) (lf 136352864600136) (lf 7449468971) (lf 7449468971)) (lf 129206509478091) (lf 7315693637)) (node (node (lf 87421711769747) (lf 3309933) (lf 87421711769747) (lf 87421711769747)) (lf 4228177943) (lf 1728595) (lf 139104127639725)) (node (node (lf 6509830169) (lf 1917061) (lf 6509830169) (lf 6509830169)) (lf 139100905971885) (lf 119311441764553) (lf 2072701)))) (node (node (node (node (lf 548899) (lf 210015244501054) (lf 548899) (lf 548899)) (node (lf 12013887651) (lf 13422878792) (lf 12013887651) (lf 12013887651)) (lf 8523341871) (lf 104575551798932480008470554)) (node (node (lf 1433745) (lf 3522841) (lf 1433745) (lf 1433745)) (node (lf 1400875) (lf 139648178307096) (lf 1400875) (lf 1400875)) (lf 47834057990211) (lf 122610245099727)) (node (node (lf 1237015) (lf 3162443) (lf 1237015) (lf 1237015)) (node (lf 11879702697) (lf 14630518874) (lf 11879702697) (lf 11879702697)) (lf 7315628109) (lf 131407143526599)) (node (node (lf 6241394717) (lf 3187075) (lf 6241394717) (lf 6241394717)) (lf 11584834534455804051498) (lf 1744981) (lf 16040911055))) (node (node (node (lf 565253) (lf 141304291885304) (lf 565253) (lf 565253)) (node (lf 125905692565667) (lf 16644104312) (lf 125905692565667) (lf 125905692565667)) (lf 175925887369248) (lf 1810525)) (node (node (lf 1450129) (lf 3457321) (lf 1450129) (lf 1450129)) (node (lf 3288703019) (lf 116560312827956) (lf 3288703019) (lf 3288703019)) (lf 8486466154191170060422) (lf 12986944728738600452128)) (node (node (lf 1253401) (lf 3408215) (lf 1253401) (lf 1253401)) (node (lf 12550824099) (lf 138553766936676) (lf 12550824099) (lf 12550824099)) (lf 7449747535) (lf 8120999977)) (node (node (lf 2214846491) (lf 1089543) (lf 2214846491) (lf 2214846491)) (lf 855787295844221098) (lf 990910679573217476) (lf 17248936113))) (node (node (node (lf 79790579942186610048679940) (lf 3383707) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 6912598055) (lf 14228267092) (lf 6912598055) (lf 6912598055)) (lf 15235342531) (lf 68725718556701)) (node (node (lf 12013723795) (lf 3522869) (lf 12013723795) (lf 12013723795)) (node (lf 15906250925) (lf 126456320278586) (lf 15906250925) (lf 15906250925)) (lf 119310502109321) (lf 15772475619)) (node (node (lf 7969714099905612644488) (lf 3440993) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 103915996995733) (lf 16040714439) (lf 1941613)) (node (node (lf 14966579355) (lf 14228168788) (lf 14966579355) (lf 14966579355)) (lf 4094074909) (lf 122610110882003) (lf 1859795))) (node (node (node (lf 1286277) (lf 3326223) (lf 1286277) (lf 1286277)) (node (lf 10920688686960707141640) (lf 16912621692) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 117111747289283) (lf 53332690034775)) (node (node (lf 83418980840616371656237060) (lf 3440961) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 11879702699) (lf 119860995244116) (lf 11879702699) (lf 11879702699)) (lf 120410416439491) (lf 125909316706469)) (node (node (lf 120407060603027) (lf 3342703) (lf 120407060603027) (lf 120407060603027)) (lf 170427658059798) (lf 5704933395) (lf 16980484301)) (node (node (lf 88521290481808) (lf 16912523388) (lf 88521290481808) (lf 88521290481808)) (lf 1135011022429913244) (lf 119311441666201) (lf 208915598639164)))) (node (node (node (node (lf 1597573) (lf 141304358887615) (lf 1597573) (lf 1597573)) (node (lf 29139809902627) (lf 14362402902) (lf 29139809902627) (lf 29139809902627)) (lf 105015844126878) (lf 12765570287405265141786)) (node (node (lf 1695879) (lf 3277083) (lf 1695879) (lf 1695879)) (node (lf 102815948431523) (lf 116559507521576) (lf 102815948431523) (lf 102815948431523)) (lf 98531217821735768159698950) (lf 140202699612319)) (node (node (lf 5838675991) (lf 3440975) (lf 5838675991) (lf 5838675991)) (node (lf 434227) (lf 136354072559706) (lf 434227) (lf 434227)) (lf 15906480331) (lf 130857387704486)) (node (node (lf 10805813403) (lf 3416479) (lf 10805813403) (lf 10805813403)) (lf 11584834533905444192282) (lf 1531274456545771540) (lf 140203773485287))) (node (node (node (lf 1613957) (lf 3219847) (lf 1613957) (lf 1613957)) (node (lf 125906229469349) (lf 17046757502) (lf 125906229469349) (lf 125906229469349)) (lf 5570601027) (lf 53332555816989)) (node (node (lf 1812111379) (lf 3260715) (lf 1812111379) (lf 1812111379)) (node (lf 3288703013) (lf 125356405981236) (lf 3288703013) (lf 3288703013)) (lf 44535120453701) (lf 1585320401323032608)) (node (node (lf 1261025489527685128) (lf 3539287) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 33538661834789) (lf 138553901154406) (lf 33538661834789) (lf 33538661834789)) (lf 6375989319) (lf 131407546245291)) (node (node (lf 2080595991) (lf 1187973) (lf 2080595991) (lf 2080595991)) (lf 855786745484361882) (lf 990909030104334484) (lf 15906513073))) (node (node (node (lf 7379382255801213173892) (lf 3260681) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 127005338443943) (lf 14630920282) (lf 127005338443943) (lf 127005338443943)) (lf 1613893) (lf 139103053766869)) (node (node (lf 7748434236364146507923) (lf 3506487) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8707709976289488486564) (lf 139650460008506) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 972888033719779464) (lf 15772442787)) (node (node (lf 7969822190145161560200) (lf 3195235) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 101716973625493) (lf 53331750412365) (lf 15906726117)) (node (node (lf 8191210140627843104918) (lf 14630821978) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723570810925) (lf 122609976631447) (lf 2039929))) (node (node (node (lf 1679517) (lf 3195157) (lf 1679517) (lf 1679517)) (node (lf 101716705222823) (lf 98966247473176) (lf 101716705222823) (lf 101716705222823)) (lf 125907840344261) (lf 69825498701911)) (node (node (lf 99516339626131) (lf 3391811) (lf 99516339626131) (lf 99516339626131)) (node (lf 11745452199) (lf 15705210964) (lf 11745452199) (lf 11745452199)) (lf 981897982156300482) (lf 125909249589412)) (node (node (lf 120409073901723) (lf 3424627) (lf 120409073901723) (lf 120409073901723)) (lf 136901614280873) (lf 6107586627) (lf 9298226494919463764140)) (node (node (lf 2885984291) (lf 1187847) (lf 2885984291) (lf 2885984291)) (lf 516155) (lf 136903762026649) (lf 141304224653533)))) (node (node (node (node (lf 1335443) (lf 140754603065534) (lf 1335443) (lf 1335443)) (node (lf 55528894308389) (lf 1106016) (lf 55528894308389) (lf 55528894308389)) (lf 4228358177) (lf 121510733439179)) (node (node (lf 927837191354318982) (lf 3195173) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129204361715875) (lf 125355600674856) (lf 129204361715875) (lf 129204361715875)) (lf 127007486189767) (lf 1004422578034032798)) (node (node (lf 87421443301523) (lf 3342673) (lf 87421443301523) (lf 87421443301523)) (node (lf 483379) (lf 15435874400) (lf 483379) (lf 483379)) (lf 14832738501) (lf 1071983720075411622)) (node (node (lf 10805813397) (lf 3359103) (lf 10805813397) (lf 10805813397)) (lf 103916399648939) (lf 121510599237843) (lf 140203773485231))) (node (node (node (lf 319495) (lf 3293443) (lf 319495) (lf 319495)) (node (lf 8412526040113556504708) (lf 11275477032) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 6644392003) (lf 68725718605901)) (node (node (lf 5570224147) (lf 3244337) (lf 5570224147) (lf 5570224147)) (node (lf 7315234853) (lf 138550545711156) (lf 7315234853) (lf 7315234853)) (lf 114912455614661) (lf 6778806307)) (node (node (lf 119307280507017) (lf 3490139) (lf 119307280507017) (lf 119307280507017)) (node (lf 1387141674136125460) (lf 17047568510) (lf 1387141674136125460) (lf 1387141674136125460)) (lf 14027448523) (lf 131407411962027)) (node (node (lf 6375596055) (lf 11275378728) (lf 6375596055) (lf 6375596055)) (lf 4094124061) (lf 47834326425623) (lf 130857723101360))) (node (node (node (lf 630801) (lf 3260685) (lf 630801) (lf 630801)) (node (lf 1035923583015338118) (lf 15302008932) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 46734412161093) (lf 139103053717709)) (node (node (lf 46732801122323) (lf 3440955) (lf 46732801122323) (lf 46732801122323)) (node (lf 4228259887) (lf 13422559304) (lf 4228259887) (lf 4228259887)) (lf 50033081294923) (lf 6778806309)) (node (node (lf 50031738707987) (lf 3424613) (lf 50031738707987) (lf 50031738707987)) (lf 828761849185206420) (lf 14027448525) (lf 139104127639781)) (node (node (lf 6509830175) (lf 15301910628) (lf 6509830175) (lf 6509830175)) (lf 103916399665309) (lf 999917878962176150) (lf 17181909176))) (node (node (node (lf 385041) (lf 3211543) (lf 385041) (lf 385041)) (node (lf 97318121808009) (lf 117657945423896) (lf 97318121808009) (lf 97318121808009)) (lf 8412634141899923931268) (lf 52232909938767)) (node (node (lf 117108525703317) (lf 3260741) (lf 117108525703317) (lf 117108525703317)) (node (lf 16040452263) (lf 119861129461846) (lf 16040452263) (lf 16040452263)) (lf 5436448843) (lf 7449927779)) (node (node (lf 981886983818403986) (lf 3252619) (lf 981886983818403986) (lf 981886983818403986)) (lf 136351858458792) (lf 14295916739) (lf 1648386740300070958)) (node (node (lf 6644097059) (lf 10201653272) (lf 6644097059) (lf 6644097059)) (lf 516143) (lf 1117012018962530456) (lf 140754468831452))))) (node (node (node (node (node (lf 548871) (lf 69826438225983) (lf 548871) (lf 548871)) (node (lf 15235063971) (lf 12482723847) (lf 15235063971) (lf 15235063971)) (lf 8523341883) (lf 51133398278171)) (node (node (lf 647215) (lf 3408153) (lf 647215) (lf 647215)) (node (lf 828755251310133384) (lf 15704719384) (lf 828755251310133384) (lf 828755251310133384)) (lf 47833655337027) (lf 69825364418591)) (node (node (lf 7822230218758660702340) (lf 3342663) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3288703017) (lf 136353804124246) (lf 3288703017) (lf 3288703017)) (lf 7315529805) (lf 61029808365607)) (node (node (lf 6241361947) (lf 3473785) (lf 6241361947) (lf 6241361947)) (lf 33539064487963) (lf 14698569923) (lf 16040943823))) (node (node (node (lf 73733) (lf 17249067261) (lf 73733) (lf 73733)) (node (lf 99517145063587) (lf 1916935) (lf 99517145063587) (lf 99517145063587)) (lf 175926021685280) (lf 999920078253801626)) (node (node (lf 663569) (lf 3309863) (lf 663569) (lf 663569)) (node (lf 1053944579064430763) (lf 139649252048936) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 127008023109831) (lf 53332690051105)) (node (node (lf 963853893275631750) (lf 3490133) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12550840499) (lf 126459138850916) (lf 12550840499) (lf 12550840499)) (lf 5436465227) (lf 8121016361)) (node (node (lf 14832607389) (lf 3539327) (lf 14832607389) (lf 14832607389)) (lf 105015911211163) (lf 121510599237781) (lf 16040960209))) (node (node (node (lf 1630343) (lf 3482023) (lf 1630343) (lf 1630343)) (node (lf 6912548903) (lf 13422362641) (lf 6912548903) (lf 6912548903)) (lf 15235326147) (lf 68725987057741)) (node (node (lf 12013707411) (lf 3424565) (lf 12013707411) (lf 12013707411)) (node (lf 15906218155) (lf 119859250413626) (lf 15906218155) (lf 15906218155)) (lf 119310502125705) (lf 15772459235)) (node (node (lf 119309428007061) (lf 3342687) (lf 119309428007061) (lf 119309428007061)) (lf 101716973740197) (lf 14966972619) (lf 1071986469458493610)) (node (node (lf 14966595743) (lf 13422362629) (lf 14966595743) (lf 14966595743)) (lf 68723570860077) (lf 1540278906820018198) (lf 811059))) (node (node (node (lf 1286289) (lf 3244303) (lf 1286289) (lf 1286289)) (node (lf 3288670247) (lf 16643981329) (lf 3288670247) (lf 3288670247)) (lf 97926681115943859833552900) (lf 1135028616763637916)) (node (node (lf 83417800140907063963435012) (lf 3350935) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4228243495) (lf 138551887888456) (lf 4228243495) (lf 4228243495)) (lf 120410282221763) (lf 7315693605)) (node (node (lf 102815008792731) (lf 3342701) (lf 102815008792731) (lf 102815008792731)) (lf 1396149972701069334) (lf 5839167571) (lf 16980484325)) (node (node (lf 87046200935750735069642768) (lf 16643981317) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 139100905971869) (lf 136903762043093) (lf 68726792364093)))) (node (node (node (node (lf 9518817198302440767492) (lf 1720444884026638398) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 15235113123) (lf 14227767303) (lf 15235113123) (lf 15235113123)) (lf 8523341855) (lf 12765570287955625000986)) (node (node (lf 1695889) (lf 3162395) (lf 1695889) (lf 1695889)) (node (lf 1342097980676988962) (lf 98967321215016) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 56630687883331) (lf 140202699612375)) (node (node (lf 1677910035) (lf 3195211) (lf 1677910035) (lf 1677910035)) (node (lf 11879686313) (lf 125358956118106) (lf 11879686313) (lf 11879686313)) (lf 14027432139) (lf 131407143526567)) (node (node (lf 4093878293) (lf 3219847) (lf 4093878293) (lf 4093878293)) (lf 11584834534455804051482) (lf 51132995624981) (lf 16040911023))) (node (node (node (lf 1122437) (lf 3162371) (lf 1122437) (lf 1122437)) (node (lf 125906229436579) (lf 16912449543) (lf 125906229436579) (lf 125906229436579)) (lf 1597507) (lf 53332555817045)) (node (node (lf 1712273) (lf 3162411) (lf 1712273) (lf 1712273)) (node (lf 3020251173) (lf 117659824472116) (lf 3020251173) (lf 3020251173)) (lf 8486466157489772093574) (lf 1585320401457348640)) (node (node (lf 18143619768341) (lf 3424599) (lf 18143619768341) (lf 18143619768341)) (node (lf 12550824083) (lf 139653278580836) (lf 12550824083) (lf 12550824083)) (lf 5302214727) (lf 6778593321)) (node (node (lf 2214846487) (lf 1106053) (lf 2214846487) (lf 2214846487)) (lf 855787295844221082) (lf 8117540287063797563540) (lf 16040730801))) (node (node (node (lf 79791760605864921497911300) (lf 3178761) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 88859811084653856798556166) (lf 14362001425) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 14161633475) (lf 105180088500219139439820828)) (node (node (lf 14161207443) (lf 3359031) (lf 14161207443) (lf 14161207443)) (node (lf 12684992677) (lf 15704997946) (lf 12684992677) (lf 12684992677)) (lf 119311039013001) (lf 15504007363)) (node (node (lf 7969822190145161576596) (lf 3490145) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 99517816152213) (lf 16040845519) (lf 68726792429645)) (node (node (lf 12819095703) (lf 14362001413) (lf 12819095703) (lf 12819095703)) (lf 8389107765) (lf 119311441748167) (lf 1859763))) (node (node (node (lf 1417349) (lf 3424531) (lf 1417349) (lf 1417349)) (node (lf 97318121824421) (lf 17046683665) (lf 97318121824421) (lf 97318121824421)) (lf 125907840311491) (lf 53332690034767)) (node (node (lf 86321931657363) (lf 3473729) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879702695) (lf 14227865684) (lf 11879702695) (lf 11879702695)) (lf 129206509461699) (lf 130307497435301)) (node (node (lf 120409073885339) (lf 3482023) (lf 120409073885339) (lf 120409073885339)) (lf 170428463366166) (lf 6107619411) (lf 16980484269)) (node (node (lf 88521156264080) (lf 17046683653) (lf 88521156264080) (lf 88521156264080)) (lf 1135011022429847708) (lf 136903762043033) (lf 1711436585126035516)))) (node (node (node (node (lf 1204359) (lf 141304358756543) (lf 1204359) (lf 1204359)) (node (lf 29140078338083) (lf 14630469639) (lf 29140078338083) (lf 29140078338083)) (lf 139650796044462) (lf 122610379350227)) (node (node (lf 1433759) (lf 3178785) (lf 1433759) (lf 1433759)) (node (lf 129204227498147) (lf 117659019165736) (lf 129204227498147) (lf 129204227498147)) (lf 118210990497987) (lf 140202699579599)) (node (node (lf 5838659603) (lf 3178833) (lf 5838659603) (lf 5838659603)) (node (lf 3959857203) (lf 138553095848026) (lf 3959857203) (lf 3959857203)) (lf 14027432133) (lf 1071983720075411622)) (node (node (lf 10537361557) (lf 3441021) (lf 10537361557) (lf 10537361557)) (lf 105016045559987) (lf 1531270608053633044) (lf 131407411994831))) (node (node (node (lf 1105927) (lf 3227907) (lf 1105927) (lf 1105927)) (node (lf 125906229502117) (lf 10200743953) (lf 125906229502117) (lf 125906229502117)) (lf 6644342851) (lf 51133398294605)) (node (node (lf 3422724115) (lf 3309867) (lf 3422724115) (lf 3422724115)) (node (lf 4094042157) (lf 126455917625396) (lf 4094042157) (lf 4094042157)) (lf 5436416071) (lf 1859683)) (node (node (lf 1261025489527668744) (lf 3359067) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 33538661834773) (lf 139653412798566) (lf 33538661834773) (lf 33538661834773)) (lf 7449731143) (lf 130307900334251)) (node (node (lf 4228112411) (lf 10200743941) (lf 4228112411) (lf 4228112411)) (lf 1548349) (lf 990910679573102740) (lf 17248690353))) (node (node (node (lf 7379454313395251101828) (lf 3178765) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 127005338427555) (lf 786449) (lf 127005338427555) (lf 127005338427555)) (lf 46734143692867) (lf 121510733455517)) (node (node (lf 1220629) (lf 3522871) (lf 1220629) (lf 1220629)) (node (lf 1433647) (lf 116561655005256) (lf 1433647) (lf 1433647)) (lf 972891882211819656) (lf 8634112179769926238370)) (node (node (lf 1269787) (lf 3309923) (lf 1269787) (lf 1269787)) (lf 103915996881045) (lf 53331750412361) (lf 16980484331)) (node (node (lf 1318945) (lf 786437) (lf 1318945) (lf 1318945)) (lf 68723570810909) (lf 118211661586583) (lf 3080313))) (node (node (node (lf 1679533) (lf 3227925) (lf 1679533) (lf 1679533)) (node (lf 97318121824393) (lf 102264782405656) (lf 97318121824393) (lf 97318121824393)) (lf 125908377215173) (lf 53332690001951)) (node (node (lf 117108525670547) (lf 3178821) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819226795) (lf 136353669906516) (lf 12819226795) (lf 12819226795)) (lf 1053955576194228418) (lf 1062975421309026468)) (node (node (lf 120409073868947) (lf 3473779) (lf 120409073868947) (lf 120409073868947)) (lf 136901614280857) (lf 6107586579) (lf 1957999)) (node (node (lf 6644080675) (lf 1105937) (lf 6644080675) (lf 6644080675)) (lf 4228341807) (lf 136903761928345) (lf 141304224653501)))) (node (node (node (node (lf 1597587) (lf 140754602934462) (lf 1597587) (lf 1597587)) (node (lf 55528894341157) (lf 15301640199) (lf 55528894341157) (lf 55528894341157)) (lf 4228259873) (lf 121510733373595)) (node (node (lf 1187857) (lf 3227941) (lf 1187857) (lf 1187857)) (node (lf 129205167055019) (lf 126455112319016) (lf 129205167055019) (lf 129205167055019)) (lf 127008023060679) (lf 1144036915530088606)) (node (node (lf 118207768879251) (lf 3375445) (lf 118207768879251) (lf 118207768879251)) (node (lf 417827) (lf 1917024) (lf 417827) (lf 417827)) (lf 15906480325) (lf 8121016421)) (node (node (lf 12684894365) (lf 3383707) (lf 12684894365) (lf 12684894365)) (lf 103916399648923) (lf 119311307530437) (lf 140203773452495))) (node (node (node (lf 581639) (lf 3326211) (lf 581639) (lf 581639)) (node (lf 8412526040113757855876) (lf 12080021521) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 97322144410151951708749891) (lf 68725718605853)) (node (node (lf 5570256915) (lf 3260721) (lf 5570256915) (lf 5570256915)) (node (lf 7315365933) (lf 139650057355316) (lf 7315365933) (lf 7315365933)) (lf 119310502125765) (lf 6913024067)) (node (node (lf 119309428007063) (lf 3195229) (lf 119309428007063) (lf 119309428007063)) (node (lf 1387137825643986964) (lf 138555109113976) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 14027448519) (lf 131407411765419)) (node (node (lf 6375858207) (lf 12080021509) (lf 6375858207) (lf 6375858207)) (lf 8389107771) (lf 52232641372183) (lf 1153052362329948336))) (node (node (node (lf 368669) (lf 3293453) (lf 368669) (lf 368669)) (node (lf 1384489) (lf 15435874321) (lf 1384489) (lf 1384489)) (lf 55531042054213) (lf 139103053717661)) (node (node (lf 29139004497941) (lf 3522875) (lf 29139004497941) (lf 29139004497941)) (node (lf 7449485359) (lf 125357748158536) (lf 7449485359) (lf 7449485359)) (lf 50032947060803) (lf 59930162520133)) (node (node (lf 10404224882845128286226) (lf 3457381) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 846776247694688404) (lf 14027448521) (lf 130307900350669)) (node (node (lf 2214830105) (lf 15435874309) (lf 2214830105) (lf 2214830105)) (lf 139100906021045) (lf 972895731106496662) (lf 140754200232120))) (node (node (node (lf 647185) (lf 3227927) (lf 647185) (lf 647185)) (node (lf 101716168319113) (lf 119856968712216) (lf 101716168319113) (lf 101716168319113)) (lf 8412670170696942895236) (lf 69825364451415)) (node (node (lf 117110136316053) (lf 3342661) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040583343) (lf 14362083414) (lf 16040583343) (lf 16040583343)) (lf 5167996997) (lf 7449927751)) (node (node (lf 1286173) (lf 3375481) (lf 1286173) (lf 1286173)) (lf 136351858458776) (lf 14295916691) (lf 1648378493358686254)) (node (node (lf 6644129827) (lf 11274616839) (lf 6644129827) (lf 6644129827)) (lf 516127) (lf 1117012018962432152) (lf 140754468831420))))))
set_option maxRecDepth 524288 in
private def p2454613 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x344e200880c9a2319d46658d0f981a1702686c985125d342e5d785c099cf267c4954b99911626dc1bb87dd1a16339c44589b706ee10043f085f51396275c6408b991995342e4e7888b136e34261bb8d078bde1f82678c9b1004a20043fe83e707ca33c2682c57b0fa5340e36387d29a0303e467fc17701a933f6015802918830c546204cfb846a33e63638cf78eaa1bca60cc7270e62306267ac3bf071d33ce24284ba996314ac6584cf18eda01e260ccc1913bd31de016802918ed312639389df0e62127c4e3488b9892279c01480270fae2624424888b19c121b64a38841811221044364c49822a3122677c3c5071d33b63e78744997b32f42cd4ce3924226544a54c49939e00b4014802719c633bc2f389d7139633b41f981e5080204dc62489ee99db179c4e58ced13ad312644388431242166c3178c4913a533be67187da99db00b4014802703ca04dc44388891086211449088ed0b36109c3168643076e20044f54ceb888212aa674cba313c5338e4e7810d005a00a40138ce313de20944eb89eb03ca04dc443888910862114490894d19d22fec63b89ca99d319ac34786af0c66274a671c40119c6339e41489ee99c7338c4e589d7005a00a401381e5026e221c42189210b36190c672c82b13d5338e4e7810d0052009c5fd866b101a2674426888519c304dc0f289d699bf0f7c4014cdd82ee0ed266dc76900f133663aa87bc99af1de440448ab930a22aa66ac34319a72d5c3f64cd188ee1bc2657c76d195d2d5e5ab88c6999f2d5c4914ccd9902272a665c675101933262a687c0998f1a5c662c79f1035330e24f8712998330a44a44c47903a311c40f4cbf85f6027265ec9230d6a32ee422894c97332e644ce4cb98c661aba65bc8c511d532d6445884913121f5a659c6790d6632c62968808918b2654462495b932a256a657c76f00f132b64a8888a9957179c6164ca988ee1bd2653c4730b5932964678ca3933e23a2650c8451305223e4c6888e993f0edc2134c9d83a6106a64dc80d0a72202a64cc62d076e200264bc327075d32563388865811205844328891931e2242649c5f10fc1324664588c2991f19d4615c7d718562032646c5c10a6e2022645c84d133a2032644c3df075d321e1ab86f6990300b40148c80990b08d43794c8388f201e2640c5670b2d31fe1df87ec915b211c4564c7d8d1a13c43154c7b88da16b263cc77300f131de321859a98eb1e2c40e4c73930231c64ca899298df30a44614c6d8bce1f82604c02d00523022635c5e70fb531a62bc85de98cf20a4632c5eb0fb5318e0158029062a0cfc1b48c6196e6230a62fc6711019317633585dc98b71a442f14c5986d2315e4678c55909a314e4bf87d698a30ee41c64c4f89e618aa626c8650ef60222625c84b11993126347881e988f1a643c9809c988b165c621cc3d1241310619f8c3f918a30f64218c3b93021f5a61ccc2b0fad30de4248926986b0cfc619c927186325444654c2f932a2482616c3750fc130ae4bf8c29933e2672613c68f0bc5309641d8160984718cc3f64c21906222bc14748a592fa229260fc38d11b3213446c4c1d862e306e0158029067d30664e38c17893e301a60ac47709b1304e3ae87fe982317c43ed4c0f8b822044606c92f130a268a481c97d1205302e0448c0b10c919f62b7867d09221702605c83511620a3a604c5690b2d301e2bc85e50bbd2f663c587c0916b2f64462483b912a20ec45a828e980b127c2f587190f9a177a601c895180325a445a4bff862e0f1419d4bfd834e199c28985210e912f962898be497f715e42f385dc97f30c544ce89a3109a211446188e911a60cf4213812f06d52fde37a86f30a3e1dac03c4bf58dea1bcc28f847a97db15345f64bf38f42153404e4bf185421d2a5f7c7830e952fb617f809c97d720a440d4be98da2008a5f3c11515012f9628a87fc97c71f441cf862497c30a441d84bdf8826104404e4bdd8d961f4a5edc79117892f664ca898097af046408b8b5e97ab2a040718ab292c325bc4b04bd381ae16525e8c33b04261bda5e7c4550de12f3606687d29797104c34c8822979315fc3e94bc781ae0cfa5e2c82710352f0e413881c9783069c1d74bbf875e074c3124bbd82ee18924afc84712bd2eee08a836a9773117c2c94bb7848e0da25daca81176704540718bb18b8a16545d7cb9912552eb629087429757209c3ff4ba98eae1d0a5d3c6950d2602725d2c843118a0cf25d1c6cd0fa52e863c2881c973f20cc0074b9d8f0a1d0a5cdc0dd0b292e66426891e972f213449585c096f3003c10f8b78972b196403c4b9387c62dba5c8c32d065e008a5c7c7450e960b4c28a8078971b1d5c4014b8b8f0a1d125c4c8270ff92e1e4328b8580ca216641a8858970709541804b81905e003a5bfc6d309e61d225bec6d30daa008a5bdc00f16f30194417898d10ad2dde1b48b7592fe2dce4cf88ce96e3218c4c6891696df1d943b1807896db13c4349862296d7101c4054b69879e1faa5b3c49f0bb52d9622f8adc96c713b42294b618e3e2c6a5afc24b049a2d7600780891066263c4324b5b90ca02225acc71f16392d5e422899696ab111c221874296a7160c2c2802296a3094c38c4b4f8fa215f42bf80ff00462d36113835c969703fc2d94b49846a1bd25a3c179002201e25a2c031018a065c0bc808b00f1) (ReplayFast.packedGroup 6 0xfd41b54da58ad615b45bd4b7596ea0daa6d1c3290656008a6d0c82b0fb9367e09a8d9d919e267c4424d9b88020dba6ccc1df01be04c25cfc00f114620ce4c78832906b20d422d8b9e9b2f078c5c3cb870111365624285c69b2704542e34d91815e02b403580690f1635f46c7c7750f79363615d82b50859362e08a836c9b130c541b54d8786ea0a2a6c2c0df0679360e0f286b29b030ee42134d7f862e0ee419d4d7d815e02b44138bd89af718bc2c9485790ae01926bcc0af015a1f0a6b8c66b0ce235c26bbc5eb0bee294451c8d758ace35ce07185949ae3188c52a4b81890a1154269483190622e026b7c48b0b8135b61e787ec9ad7038c19e4d6989a6292263ec58118f9359e044877f10d625144b54d65931a24321f6c4430a2212021f5c3ed00e60faa6b1c57b0c49358640087ff0cbe32ba6afc6b916661e0c59c4d5d8fda356e4c88d59909a26745b54d57819a04926aac51b0a2e1bc26a9c78f1aa3095c38a4d4f97ca13d269bc4a71a6d353628e847a9a97008425287130e321e3c12c4d4995ba17ac57f4d458a3a12026a1c78f0f8134fe02180470bc6285269dc06900d602bc3ba87c29a732ba43978b2e9a5700cc01a89c90e5234a639789e113ba348e36286f49a43012c09b4cf19616179c57d4c69988a2b843978a9e988b1c843918a929833177426185e2972b196c5ca488b893a1c4a422c5bb1a7216ec42289bb111634aa4b7c7cd0b65222e42289bb12de273c2dd888b1a8525be42289bb0b7625bc6954b4f8bd231a2445c5bb111626dc2f980ff13560094690496f911626dc2f68845137616ec0868c190e5a1c9c4e589db13be1b1424f87d70e2626043c788431242348a422c5bb1a72222c4db8373108a273c69f89c70b7634a44e580ff1a52272c39289df12de1cac4ed496f93560094362823506ba1bd4195832908e2008a422c5bb1a72222c4db896f0bd2272c4eb8845005a00a45a789811086248463b859b13d618b46784b4f8fae16ea4b7cd4512de16ec4e58d3f021a00b40148d3b0bbe1594622496f9a92222c4db810d136226ac01280ff169e053c2d885dd034225ba6a4c5bb111626dc1b98d389a8f11ac37a4d3f9a7e35164df8cfd0b7534fe44589b71a8a17cc4e58d3f139e34a42dd4d459a7e273c2dd888b136e0434028837302a203fc6a1cd2913953506421894b0d5d34fe44589b7021a01441b985ed02a203fc0a9819d136226ac0128d3f09ae13542ef85170f9a160c5a98481044e2fda69fc88b136e043402883730bda05440788153033a16ec4d889ab004a127c24b8d3f13be008c0e3871f044e17744ed87cd17ed34fe4d889ab004a126c24b809d0046089c12882869a7b1b145a44d3b938e1c944ef84a5138e009439589db0d8a08d45fa496f838e07aa485c96f121521162dd88451a7333f44df4d378f1a1c4a674c74d0de131261938ba2908f121438e4845908a31242dd888b136e26ac01288470fae25fc4c0884d1086233c4ce89211902272c07f85f313ae271c39289df19d21f343e8857f0afa0d740118d19040227bc69ac78b0e2933a667483130f9e0c9c4e18d2f13de1e2c699c71507ea34c612083689a5f101c6654847911626dc4e785ed0bd2271c4eb8847139533ce16f842a908f16ec086802d0052009c3eb897f1302261c4268843108e2674490890b0b2e166c63b856513d6209c4f78d130cd61a9467985e29a531f5c6408c2f1301348e4d889ab005a00a42cb8c090aca274c2ef85dd0d22152c04e4845989216ec44589b7021a26c44d580250fae25fc4c08983109a210c422899d1242264c4a68d2f1902272c07f8151029e348c02b8b4f0b6616c4316851d034201e41188361076e0f943f689ea9a47312444589b7021a16ec3eb8981108624844bf884d133a260c422894d1a5e32044e580ff02a201444dd872713be34a46914d2f821a00b401489cf1a5e272c2cb8c090aca274c2ee868f0cd6344c4f74d2f911626dc08680ff0af2053c2d885dd03ae18b433586af13ad34b61678078989316ec44589b706e626ec62487d71302210c4908d2d139e32044e585f31a5534b62dd888b136e17b46954c498b76222c4db837313761c9c3eb89df12fe26044268843133a248462489cf1902272c07f8d291a4634ae39889c69a531ddc3c589ef1a4f10044054d239a461cb44ed4d258d6e090438a4d239356009436284770e261bd42d98499045e15fc0114c498b76043401680291832272c2cb8c490aca177a690c72d0e4e276c4ef86c508ee1bd42d9822f0afe15f40114d1f90021ffc32d8b6e9a3b0ddc3ef4d1b86ee1f72672c6cd0e2533363f48b99985226422ddc9e70b762e644df888b136e33944e7802b00520c5419f88cb1092249c3ed85f51999345e3c28bea99cb222c4db8cd58bde1f6a2ddc9e71a2e275c5cc89bf111626dc2dd85f5139633546724c63909a267466545bb8fc22e644df888b136e00ac014837913760c5419f88c3109a25c44ce882913de344c20085bb18c6202c3e58241048e1ddc35b871513bd346633a8d129a2f279c68b89ce99ab0f3c321802b0052335268bc88b136e17bc5cc89bf021a00ac0148315067e230c46388cb109a2114424899d132e249c4eb802d0052345c5fd85dd139615942c085990c5e274a68bc66b1a2627bc412868f13d6274c68ac3cf1845)) (q (ReplayFast.packedGroup 6 0x3a762bc85da9d37249c618cc3106793a5622a85929d0f265414688db071938be08a8ddd080238041b54df787be1d9c3ff458b803a00842c54bd786d62f5c1b4486790ce0222486c98d121a13826bbca5500ce01ac52c86630cce35dc2f985f5149229a46fb8e8714e137de2f48a510be62924316856f0cda344c4d1899d130a267c4978949096f170425b86aa9aef296430b8df714d217c42f38a4914a215bc3368e951d3620ac05780ad14c2122c2e0893312a226947178d770f7d38be7178a709d3738c474cc78314c93a5e4a68985125e377274ac8251d293a3e3b38baa9bf302bc0568df89bef3a3c6fb8a709d2b399c40d4e938ade3a463368ddc9bef209c05780ad1bee38ca747ca3914b218b43388de9129e25444d2867110121ddc7194e8d88721382745ccc10d5d3a263ca8a649d0f1c946be8a609d0b17cc3928a489d07315c1b54e7392a2253a421c06b00ce210c3334b7d8af22d9a421ce7b0c2e27e40358067136a19a42bd88430fa62e441d28e72908739ec40a861717d629a43eb806700d619a453289811086264c3e7857b14da185c31689f9136a2df40bb862b0e8237cc1d94e81803e05dc6df4e7f867639f610986f49cf7185c5328e798f0a208a73bc7d109e62dfc1d4862a9ceb11c43784e738c5613cc5324e71987a1fb2737c73f09ed396e05580a906ee17d472d4e6d8ade3772735c5650fa539163a686f29c770f143f646178c2e29b471d8e450c5a023c0458e6b102e20a434e8a690c361f5c4c08843132639b463f8a451be6325a736ca6d1ada2902735ce3b1cce02bc05687c0987b30f44c94e699086264c3f44e678f0a299230bce450c2e023c04586550d3939966898e63879e3962730c08b13f204e406181249cbf1fb410e8e5d9336312c19d4e459c8a38ee71d866b0c5a023c04586a10c3629b4426ca71011a022c20d8d13133a21344c887ed076e0f3c1df8a41192e291272dc0ff02a939665cc87ec9caf1f5c5344e558fd22e644044de7815e02a43958de69ca707941e78e518d5e393e3f68e4d98e2252a5f8c6d517e1392e18a833a9c930fcc40e4e4781f20d7a722c06700d61a3c3338e43904e3742720c41d0d5d38fe1be80ff070138f670587d28c2f01ac03386171c7a1a3c3314e3d976238ee3358a711c6e299271cc73d076934762f78d1c9c6f1d5c05780ad1c661ddc3e1882b14d230e471ac401101d38ce05780ad0f821fd43de4e31815e02b441587c09c5f1ddc4044e2d815e02a4715c49f0bd6135a714c5eb0fc1389e071833e9c4b1f6c5344e23909a25c418a87ca9c4310046898e1f86d238764d188d3930a234a70dc9a5186e164a70cc7570f45385e0718e1598861652708c6cd0e8535de3ab8a64976301ac03386688c2f023c04586170d452e063eb897f124321344ce8d128c2f01ac0338669149a29445d8866b0c2e35dc2fc8a690cd618b43eb8567015e02a44bf8981109a210c49589210b822e042c94d778c5a20946bb8e07904a1f726bbc7cf149a294404689f91aee17dc68d8379149236ac70382591c222974709c7670de538462b38e0508be29842c98719123e2e5e2428b969c0f29243e78a51149a023c4fc89b50042082c2548bf50e3229747028a609b5701a44da8205047135de5268a510ace28e42fd8d7714820c9c5228ddd1c0236aa6bbc5671bae35da700c93312a2235230bc6170fa6381c7008e0f8d8e2992706c147027e0352700ca61149a2944335862d1c01382e00e801f0dad3826496899512e5381e5d18a649a8335044904e0194ba38147008a489c0b159c2458e0388be17045d785929c0302bc0548dff089a111c2694dff815e02a404789f900d626d4258848109a537f64128dd19ba229926fdcb7d14c92fa64fc89b50d9e2fa26fcc7c11bef1f0c3c587671be329846efc71f14b92ec65268a511be229a45d8866b0c5a296405580a91bea28e40a680d71bbd37d60f287d70d5e32ee65d89829be70edc3f648499092249c6e04d0b9a1637026f8c08f011601ac03386a30cd237be41287da9bdb04540f285c51bd724ac42689490d5d2ece2b38bb29bd307943574bb1949a19ac316808f011627e403580670d4619a46f58a69104a2ec46f481289bd7294408685670b8a315662a892a9bd329040868a4d14a2159c05580a9011627e40958315003a030c06580cd02aa0de451e8de911aa212449985c49bd30234034836d06d6091c1f9840107ea29845388a45103a0ed43ca82a4976302ac054808b13f22ec46f48a6902520ddc0aa4de9821a29442b380af015602a404589f90b8a24ac426891f0b261154094815506e628f43988de789b229225d8c10d14a2035c2b38bb08c2f01ac03386170cc53796673897e9bc73774499811507ea0c7442488d506d537862b38ddc9bbf310c6e04ddd822a17126edc3150679376626b8a489bab21340868dd49baf247c08a884d1bab24ac2e24dc99b920cf26e9c3df0829374605780ad0f0a1d5c3df4dcf8ace164a6e6c2070fa5372e630836a9b93339c4614dc78b1205e26e2c3b71005370e1ba87dc9b83159c2ca41db83b61aca6b4c0af01521cbc6b44dbf89ee18aa6dec6d70fa536ee4d388f1884e212e42588f09b7313dc3144db78cea20226dac31d06d536ce31685b49b630da46d7c261084936b62b888309b570c4c6d4c1151b4f) (q (ReplayFast.packedGroup 6 0x160432c881f1a7e02740e581cf0c56178c22484f6968f23340d388291bfa3c0c3c887930f0a2d1c03b8a29013a1a6440f81cf17f6198a5a3c8cd034e0ccc1f448cd905237f478183150b722e2416987670eda1f6c2f788cd0d1e160440f8625039606645a348cd8faa1f9474c8785119a2ca43c583b708be2e9c5888b1d150a15a431780e31d36164a782c2cb07d13bf63d38efc9e0737f4414881b103a1a5c34c87db0bd61054780c2f10f761f043b685629dff15e42f385b09dfb158c28c87fc9df702745ef8699103d2e9e41387db0e4223365c4876d076e1e4c3c88785139235245068a79195e038c0cc833d174e233456d88f30ad218bc49485949df328b404e4ef7839e178a75fcebf0bc53ad600f80211d793a663c28eb51d322bd25d3cba71deb1894313844f09ed3bce35c8b309de306643144e998f161e145c48ecd1d3216dc5988b390be23bbe3908ae29d331e2c3c28b890eda3a6401a8caf07c63bbc3908ef10fb62ce2431c98d10c53bc657185f116713bbe01a833316661f6c2f8859f08fa007c01084471d793bb63908b109dd7110c27b4ee7962a17c456d4ecd8062068c6574eb58f0a2ca2704c7cb1c12170274cc82710522cfa733c031006a16d26efcddf109a29843168a6d14d23acc70ccc3d0fd1377e6ef8e9914c1377e4268ddf14d1374618b833a976304340a58a38925f209440d484d925e20ac6e8892f1056213470c492f976229644c186170c5a24bc2fa8a391cce29c433a8e2583ca1abc4a7c94f12a22694689492f925e29c44cec8290fb524be3168983109a2ec452c8e2514c216e47618a49091602bc05680ab0152023404788050cea368c3de87770f4636dc36389a3133a1bc44c2899f0b5624bc4a485c90d5e04340f28eb49c4b16e47128a5c9ccf399c5f54e2594c21c847124e37933e267468c4e259d862922424c0e3109226626d1c75514c921365328617109a3894532884d14b2260c53886751c6d2e464da89f91b45213652c8a650d9a35dc4c1861700ce26d44fc806b0c5a29b4334857b0fa63b9c5c88ec51d9a29c433a884c9dd31e0c3894ee78d9a13cc3158ec507522fba66cca65015e02b43c18cd89dcb17c460a4923930a248c2c94ed5999e164a765c985124539ee1d487d29c4b20946ecc795103525764c2895c930735dc528898314d238942f785811cf61f4c4fc86171bb2178c0458d569cf7299430b8d7714a216044c18a691bb2178c73d8a611c4a17ac52486c70e42297273dc08f00d62fa43668ed09bb329444c18a691c4a17ac4fc808f1bb2113476384aa9bb337646bb8a510b02185c4da89f90fa639ec3158ec507522e44532875716fd39ee5288dd9130629a471285eb13f2023c2248ed5095522264c288889c4b260c5348dd91056260c7124dd99bb2260c5348a5100ce01ac2f386689bb329b45288d770b02185c31685dd021a3b2c5208dd91cf629141fa8ece9cf718b46bb861714a216042ee810d0bb626d44fc8b91089218ac1d28e7b14e23b8e2008ece9bb335dc4c18a690c2e29442c085dd1d9626d44fc8ee3023e3762771c5810bba02b4054808d011601a44da89f9011e01ac09285810bba00743e98ed10d8e1b3411e825d050a3b861bd87e09d9735dc5d88a59130629a430b8a510b021774046808b13f2023c0358e5b147204946ab80cb1dc229c43e98ed10c561cec7654ee18b021774065808f00d63b8c1f984071dc22912771c5810bba032c0868a6d100a0234045808f00d6106c0f28ee1148a0efc18e8427194a0daa770ce81076a1f4c76ec7410c553b3e18a8edb1ad938ce3e4859492132614484498394a238cc4c14b7d8bca2df24c1cecf14e229b43168edd0fae02bc0568981130626544c2899313461fa43a687bf1dbf1ddc693418b83161aba76ececf0faa20b276dc99711a60daa719ce3314a1235e47988d69c673b3c5388e330eee3b662008ed78fae260c4c289a310153b566bb85810c2e023403489b513f2023c03584a51daa1f4c5c88ec50c5613dc3ab87830e8a08341514ed58e1a38ca74cce991c653b3e7218ece9da704342f14ed1803e032c6df4ecf80ce01ac3348ecf1d9a2982767c71f0e4a297452485e51d513b3630b808d01161e2c765c8231036210c20a4ec98e820ed2763c6cd14c93b1604580671d8303440bc4ebb803e129409285e29d3f1ddc3a24dfb88be166a6f3c9b513f2368c3e94dd99bf61f4a6bbc06700d6198c74f8a5d1d7629a46bb8617136a01ac7608dd914a23a74252849f08fa379a75cc8270f16206a6eccebb14d23ae452c8a550cda15bc7608e9f14ba35dc05780a91c6635f43bb8a711012268c4c2892f0b8212143958dd89d8702bc05489f9011e135c26c846909613b0675d8a6914c23a7c6ef4ebf8956007c010844d1d7b0cc43e94ebb9d7635dc3ed4e19815e02b4046808f1c6638643e14ebb90563ae6033806b0ccd3ade3f48eab9d56265a75ac14d14713ace05780ad0e9a3a643de4eb184a61c5274fc06700d63a7c3334ea98e4a3aa2757c98513061f5a756c3271a053aae4c2892f0b813aa660a8a489d4f08d45204c15815e02a460a4e9f9d3e2994047806b0eba1b1c3a184f51d4b110c3784ea386561f4a74fc06700d61d9c53287830d8e29847508a691d3e198a750c767015e02b441587c29d3f1c9437884771491) (ReplayFast.packedGroup 6 0x2554361486992ae1b0a29dc9150a7510fe47a843e818321bc060486190e20302044c86b01112176434808880cb2184032485b90b6019241fc85d00c9003e41f800e907b20f400748399072003a41bc837001d352e00d8d4a96bf00f45af4fb78fae2c82783c0471e0d38f60688e3c9da316247684ebb80363aea740c5891d0120be015882e9f171b1c7c54ec38be23b0a69dc0ad1a751f8e1bc87e29ea30de47a84c89864e32226fcc8271bf1354e3688d5297e7011c5f9411b8076046a5f7c6cd17dd0c26052830883cf028c0f340e9805203a2075c02901d508860158220844700ac111424f807a093a24ac03f0929124e01f849288cb00b42324463805a118a233c02d08cd3d763688b50809b009c02640ed805203b22adc0a70ab5013e013804e81cf00a40734eeb85863d72493c0af124d33ae0238cea9a9b00d46a64d45806a35126abc0431aad12c602384b08953011c25444ad808e12b2257c047095d12ae02384aa88ff00d423f40578082015a2b1c0af0ac5040e0188102820f00c4083410580620412084c03102110c46056831083db02ac0f640538082014a0f7c0ab03dd0156020805497db011c5f6412580860492094c0430251049e021812684b7011412d4259808a0962095c043025511ee01a847a821700c4085423f806608fa0f5c0ab03d50976022825c890300d4240447d806a11f2241c035090508f6019823c847700cc11d4239806608e2495c5111dd50fb601a83ec919f04543eb897f133e233c4958fb586de0dac12087c91b2b365438d482f8d721afc360800f044620bc4c6889a9f6707942134fb1834e19a47d7c07707e13eb627886229f57129c38e4fa989e21d0a7d3c54f0a821f027d2c7bb0a861f0a68fcd1f15e93e8e3958ad69f431b3438e4f9f8e4a2b5a7cec5810bb53e267c487d684e709cc2694f9b80a205527ccc98b0fad3e5e61c8db69f2b0cec463c985118d3e4e3628f9184661bca7c7c6751ed93e3623a86f89f171d7c3a185110de13e264c989809f0f07341d74f858eb21d6c03c4f8396de1ffa7c0c2990759218e43180889eff0b1c15243d78c920f5c3f64f7d85d60ba41b44f7b881e3de633d880c81bf037c1eb833c9eef3cd437c4f7583220cf242fc065128a217a7b9c67f1ee315bc2e04f6f8c662bb27b6c315022a0db470085c89ed71fb445dcc71125920ce419800e90b3019442c88ba99db33b41d648fb92fa23ea7b4c2dd05b60da27b3c29f07593d9606b833c9ec71f246ee4f61923223e64c788f89ebf03243e947e38bee1f8a7aec20304793d6e028814a9eb3082c10483ac9eaf0a941d64f558eee3d4e24287129ea301442fb81529e9f18cc3f44f4d8c5a1aba7a5c11514f53d266068ddc9e8f12643894993932a264c3f54f458bee1f827a1c79510453d063bb882296e32dc40444f3f85320ec279ec2a107593cee24b85de9e730c9c1d64f37876e3cd6109833a9e6711ac3784f31860609041444f2f892e176a796c68f10453cae2c087d29e53221409a4f2789de114a792c56f15d93c8e23a86f09e430ed41d68199171d3c7e3a6874499b71dac66d4e3d81a638f278ec08910c622e2480c98d12013c6e579879515e93c6618e8407071d3c5e2bd86551002358c78ac62305a606645f280789e2718b432a86af0cda2ac2788c6c5093a1c6220cc1cf03a62fea20bc419012e105a651c1e51bba109c651892a8317265c4a6864903161fb2787c40f0d0e2032783c4a90a7e15343de4f038cbe197403c4f018c5e3bf63388df484ff09fc26c4efb8ce61acc29485c09bfb01d403b83e89ba70d741ac81a3020934fe1df8ace97eb2fd4623c0350de9249e28d8562919b23344938091012628146238dd317561d5c5144c47924e20a440e8785145130c618e8bdf87ea0da2493cc311bfa20a46238c31105231946fe89270f263c024b9c9730f952d4e25a86aa924f37f46188f031052319404e8699039e206c77e89270b0612ac2f085ef1a7e20a44668b53186237f404e86991a2e1f741bd8f0f17bd2d4e3e687dd06ea270455a8b530ece3afe11486f29a7f30c46fe809d0d3220a468b88cd1e0e1f741ba8ab897bf2eac3e183e50621249e4148699039e345c6fe8c3117be3c0c6328ebf0bc612ac22687d3124e2eac1a287dc924f1d9c3ee837518d22ca2466cf03186220a46328dfd0b720ccc466868f0b02207c40d8d3f17be1e4c04e81cf1d7d23361998f031052319477d89271e22006400d89af14421d9c3ee87db0ffa2eac2f381a71a9a23341f086630df2146411c827b0f853c466188dfd1052311c7818efb124e30c44148c651bfa2f7c4668bab1e1f1d9c5944f03986237f4414878b1d721f6c40e86990ba21c6c65fc045197d3bee6188dfd10521d5c3c28bab103a3c0c1cc8bdf0e8e006c6a74927905231ac61888291bfa249c77d8f0d8f263c2e208881c9df728a477d4927986220a46328dfd133a233478385ef10022eac31685210ac63c244934c318d2e2f6a493c31514520ccc04e8699103e073c75f85651e162b8c22f87210b262b34542892701c60ee46184f0b95ae1c845794f09861a1e4c3e04f07933a20a46328c690f163ae440e85d10e261c6c3688e99808a0bec12c4bb9806200d42d94ba795862b045638b478ad22ee2466cf030f261e443c28dfd105216e44668b470d1e)))) (q (q (ReplayFast.packedGroup 6 0x116c07280dd20ce245467389a51292203440486af036214cc1759069a036057a833c5c10b8a41740da893902be0c64832c8371125418e5618ac9158e15a43178a43140e24b44a589a10b82171435586af101a202429481af05d6210442e891d112a1b8c307893b1d962e9c2c984b308c2156a371c1af017206040af4389a01a1b8c55f8aad15662ad44df8a03147e2ac4557862f0ad2410c61789370b26183c305845f08c2116c0ad815d20c2170448a89a5101a202420483890a662d6c49c86bd10654186297905d1272417e1919038a0bb1ae435e904a8dc740343718afb15e2324454a50498e5e412a371c317201a1b8c4ed8a1f16362cbc5808b0f0c5e15bc8218c2f126e24e42c98dc10c1610dc06e84ff20ae1704824905b8a5e416623288f7120220c43608492a0af24544d28fcea093170425a86ab129230a47e7504590fe219a371c317201a41142b4904915362a9c51d89bb13fe18bc8218c2f1272164c3719040a0ab3f3c829c9391341412610e8569201a1f54824901d164a2c8c821905194ae275c50d8317185e231449c86bb0d7a413618b833f1ba2039406e83b7078220dc400885b0c5a40f280ec5690c5e4134496894b0b82171435585bb014e14a401f821d0ad2414435d86bd120e247c49488f31896183c3058dd102b2057427e901c920f1af435d86b9007e164c6e0845f01ba241a828c569062e413e3e58c4b142941364628a14a09700fc29789078926003c4835049843a15a45858aff2086411e5098a4f139e4102822d00d16322c3454c8afd0ace08745298a1713a64104821c9a11f9d410618b8c2f118a24e419f8dd10d761af407280dd078220c442b903f8c8240f62308592a0771c8c599503989c220dc48850378d7224e281ac72d152d408640f9020a0672c3c818c72d153140be559902d956219b4557502b95de2bb43368aeaa0531ae4812866d204f2c743ca8b1ea04b2c143ca8b02a043403480f902115462cac5688c9115754086810902395221cb45655021a03e4034809501f9fde2d0280ec3c116f532461fd8c911429406e4488b5aa0331cb455a501796b621d407350158ade1712809cc391f9d28561dc8a14a01b40348078b0d202319fc57f500f8ce219d457e500d964a2c2c3368b18a0170c741b4500985261d1a803c5b30882177a802cb210c662c52801c6970d32006a800c5410a96135a7ffc3f51ffb0efc2124ffb85423c827fcc5c5022a2a1a7fbc4c90f793fd608a85c89fe707340bd4ff1964a18cc58c4fef965e3fb63968aa69fd7336c03c8fe988f21bda7f3c2570e393f961508f850e893f8e7c287429fc3026c2a38fdf8e9628041514fdd80e201b43338e669fb7011c02185de9fb307440944fd783ca1ac27eac54b09613f4e58f863316253f460e68178988f00cc6234fcf880e20327e6c0970d453f2e019803106b93f2636a869f86521f4a34dc69f01321a6a7e3c09501221a8a7e2c57d0da61f4a7e1c1d102553f06367871280af02a402b4fbf8022004c1984fbd963618cc5874fbb822a29fa75dc021041a13d43a549af935e3aec3f44fb99dd6199c2d64eeb8b6606942d64bc986562f22510c6170ca6288275dc7eb078a2acc3198ab09a970b043a24a3581fe053a518c9550c66261250ec01d06562872516c03300620d82514c047008a1c722dec5bd06d927e610189f8944b08745ff4a218c32195c5008078943b03e450cc35d06b60b3c11d49af935e1fa250ac3171423087419d4a0d87ea1092504c6c70af611c4502c4f308a528063a182c70e9527f60f2842c93f30b0c11c49f7863a0fd4123836913db329421249af959218cc56349ab8d9e352a4cfc5831d75008e4e88022931f27344c7498d93da26324c2c9d9130925f64f4897c92f727c44bd497993ca25e24bbc9c912ed25d64e0897492e726e44b9497193c225c24b4c9dd12d1258e4de896292af27144ab495593aa255204ec9b5013925464da8950928b26cc4a24041805e010201bc9ad006d239e01288e6932b00cc7754057805e015a029c02f00a501560178054809b0284026404f8142013a026c0390099013e01c804e813b26bc04e401b8036027200cc0190139005e00b809c80472854011498f9422008a4c6ca310045261650e802292fb28b4011497b946a008a4bcca29004525de506802292eb2814011497393fa008a4b8ca25004525a6510802292c7280401149579412008a4aaca19004525464fc8022928b27dc01140938126008a048c0910045011e0238022808b011401140418082008a01bc0370045239e4d58022812b025401140438086008a032c8e700c9003e473800e81132514044483d928a20f2441c945110521764b4885c907f25a441f483992d220e248dc969123524164b4890491fb25a447e48bf92d222fa42ac96910a920de4be8836913f25f444f487f92fa21fa43bc97d10ed214e4be88528d87263c361493f931e258a49ec98f127d243e4c7890e9163263c458489d931e227243ac98f10e922be4c688ae91432634450487b931a21ea438c98510e103064c280c0927326544b9443f932a10fa49bc9951271236e4ca88da90df267c43748f3933e24da430c8f310c1237e47988de911b23cc446493392a224f248ac95112651f2e4bd87ca91eb25e43e5487192ea1f2a437c9710f9521ae4bb87ca8d87) (ReplayFast.packedGroup 6 0x84c10a80b3107a2cf4434875d09161bdc23b8ae8a087403482190131545410e8068fcf134632847db904320b541fe3b386f0a087269c425904311b6231418b858d07f60ee47d9833d071e0e346e8842502b205740fa821b20fb0c14610c0e9184221ca83dc57d08e2114a83ac6c50de141be29f8562871340341c48a9d156a2cbc789c3170b233f3c4d189a7118e234c42583fb077236c46e843898d360e0c1c48591201a41bc7899074a0e3102c2048b869e273c4c806907116822a9c83ccc3f142941c66488aa318c71f5c1fd8c6312fd3c4e8068f128b2340342c8906f96162a5c6488aaea0cf04bc35745918b222c6454c8c911561409e074883910f13c4e5928c91153516462c8856f204e2afc55e8f1307f6332c82ac9a3209f0c744384f13947e280c52089bf138215bc35d86bd15720fec66589a1134a24dc73990290c5a3c4c781860b0d56183c0f182ab09fa41360ae8b7aa04f15bc18b9027154e41544ff89bb062e163435d86bd07f60ee466589a31342269c46388db10960e3c7d9904982b205744188873205f03a419e5027862e15bc3ea83f5205e409c5a18ccb134641244385027862e15bc827856f0faa1adc813865f109a412440689f1167a3c0c50a8b6f11861ffc47982c50c16136c3a450498d7a1aec35c856f1346268468689370b821714307860b0b760574824502f8c5a409c6488b42a04f409c59e90298eae1ff2813c21d1996268c4638801076e3742810c87710b52e9e05380a30d6516465928a9b19222aca1c4c38907e62e9c2c88a91159624343968ad0a03f24dc30790670c15243668b8ace91ef0c5449c459191ee40ac4ac8591205e24345868afd0ace41c2486c569121a19b45838a97139e293c509906e92b32c6c580866d161d164681783170b222c2457e8aff125e15a4317902910de247c82f4591862e0fcc2b385910cda274c50b8a5315322c5c10e904c8b230c5c1f98a1b1646275c52b8a9b204224bc10e88d1203e21bc4ac891f118616442c9845b204d41de3968b149e37295400d80170032255247bc8f71e362bc459589db143e2c6c55a8b01161e0c5c2b3862f0fae26044bf8989185e24e467390599ce6170480ed0470d553c6e80e8aed15d62ab457b856f062e1f5c4c089391e36206a80ed01d160e2a5c4e78a4f14262bf45578aff043a15a482c501d8ace243480e9075951e41ce3968abaa03b159c80e907193a6285c5298a99162a41be10e90598fae41044c0501d862e159c80e8aa320b241b64378c52a0b34074836881aa03b1cb480e50258e5a2a7a486cb2115660c5c3eb89811272407c40d48f7a04a2bc459689db143e2c6c55a8b01161e24bc31783170ace23dc6178937127216542c9860b087a037427f890d0b82339c4a486ab0a4e4162835c465001e23fa486c62f0b2613fc2ca80dd087a287c4ed852f20b123de2b383170c5e24b44a585c10d5614a4835886f11ea247c49985930c1610c425a850308ca243447b506b8c5e1aac2948a1f13b610ec823891f11e6183c305815d09fa416682c86c12071416659387951651411e21d85290b2a164c06e84b50a064162812c3f3204a2a545768aeb155a2be42b78317125e3c6c49c88d106d2091c75c8af29e371ae478d5025a08e2c2457e8aaf15fe24bc2b483170c5e417c48f886f0d72409282fc5950b26038c22f8a7d20c22b62823c3f30ace411c4e98a1714a62a645588b17043a0c5c826c92f20be21bc3e58959123e230c2c8859308b6413412188d706d1417e35c8b110f2a2c4a823c567208e41ac55e892f20e2417c18e8938a0bf280c4df862f0ace24b44a585c10b8a1aac357852920de247c61b88f30c1e182c0ae843909fa417c47a50718d722adc3ca8ab8a0df16542c9812f08be29d48308aaaa0d718bc2b387d5062e4074552892f20da23d461b906aa0db1ae454f8795154141ae2b385950b26038c22f8a73152641862fb87daa08f159c1f98a1b1646275c52b8a9b156624bc10e83172042234449685c1203e23d443587cb186e24cc4af8c4b0b22182c21c902786d2090c82645918c5a1ff4400874d076e1ba42c88340a03f1ae48134ba7a01a2e9c823901f101a268c4d08ecb1a1a32847db905b20d641b42b785c10b8a41843eb8af6a0c324dc604862f0b2a182c2c980b3087213fc22f9060a0db1f5c583506b8fae2caa830c03f20c1418e18b8938a0b71f5c58a50519902159c8284ba7a01a2b245618ad51386281c5658aa9158e2b14317880d20c615a44d18c2f126e34345d38dcf1b82183c30584b308b6039406e9066a08f40348238afb15e22a546488aaca08f403482d8b0116162a5c57e8aaf15fe203410e8569208e268282dc56720b62c645868b0f13a6285c5298a991562203410e90411341416e2b3906b13b6287c58d8ab5165e18bc18b880d134626844d28ecb1a1a21c449b8e730b2637042e0843b0c161aac27f84b501ba416a835c56720d62afc55989bf1406203431789a313423b2c68689370b2637042e085c50c16117c230845b01664182835c7d520d62034592901d154d41ae18b8567134626847658d0d10e224dc60485c120424146317860b0a5e241a810cb23153608748284389a042207c806838915922b0c56a89c3140e290c5658aa9158e2b14317856920c630bc49b8ba70b263704307860b0966)) (q (ReplayFast.packedGroup 6 0x2cf2820c21d208123e657d862f0ad22a9c5378a3313de0c5c47c8b2f19aa2a340718c351ae64274109891f125219ac437888d0d6e1f6c2f58ae9009604cc08686f517ea160c22085e2a13b18bc2b48317186a35cc10a821b123e30bc479886f1296183c30586ab02b2057421e84fd16f523e618b821d186a3354546415b8712044c0ad88f9202619c458b872d2139427e32286411709249618b90ae91f323e457c8b17167e19c47e7862f0ad2268c7658d7319aa2a2a47cc3170b72427c7e786710cf619e457689d3142e294c58a90b7161e42845ad886710c623e44818cd514fe038c86290cb186a35cc10d891f124a24a4437890b18960cf41e188570fb617ac56d804b08ba156425d872908761252865c0e3062e1a9c322864110ae0f0410d83431186232c4378c37195a165c690843708c9431633d8671062e15ac2b690c5142e274c41982151122294c18b80e3067e1f6c46188cb0bd6236461b8cad15b6166c690845d03c22e140b083c11e31428620490a1101543165298a1713a61a9c2c786450c82369486590ce9b4b085410d8da4a16f19c45298a1713a619e433d8317216e2dac2038a150772230c5b988d910de0dac7be838f0d761af45ad80b9106542de338866b062e159486690c514fe17bc85b85dca1a3318450a50c5843a038c19f88cb186e166c22f90c4a19b1a9c2c790cd219f335453f50cd843a432e19f88cb195a3484862cc6515b54306619859a9247117c4914c3581c630d46b9509f934224dc4d183170706430457b8b150ad218bc33888710c161adc26d8c9116562ce484f875d0ffe1ff43a481a7058a0be433182a30a3a080c37b50c1934643043388aed14a6285c4e988c711123b2c18b87db0bde17ac53f8adb01c60cfc19e8d21042a086c1e186a71ae6166c864845d10ad430686090c5213b2c3c84e8b12a19315ac2b68830a18f190485e50c58fb617ac861c72f15b543064d18ecb192243042b4862f1ae61f6c2f78a87213a2a0a860caf1213a2bd2304c6711f9d056e54c8a950c5e15a433889ff13760c5c2dc83fb077220344d189a1134e234c43888db126e212c1c7838d0c163ecc0ae815b03fe10f4419887d0b23046c1b54389871216445918b0d16362acc18b8a9b164a2c7c1fd8a150772324446188d918520e3c1c6880b0c120a343bb875710de1adc3a250a98cd641ce0868bfa8b230e240898591151e2ad4635907293ab15dc41b459193aa0e240898317215243043968b0f0ce21642860d0c1161e19c478950c199220c5c3358671162a2fec85bc10d07f6372c50a50a9862e27541c4858d153a2a6433883fb077220344d189a1134e231c46988db10960e3c1c68fb302b205741dc8317084a374419e82b51ed20864610509794be288c5c34a558e622b7a4eac38902263fbc6358b4087130e2484b483da14e1bca1c4c389215219c44ea8a55107a2c5a855c57512710e261c490a993e229c48548b42a14f084c6bf5097964627648534389a156044c1c48aa5167e425c3628731216e2b9a1c4cfcf134632843eb8388a17f18c485e438993d229a41c48b38a17b156435550bb84d2109285cc2130df142de5be8c171986153c0e886a0a16b1bd437882d1047142ce3b387b8a16335542b150af878242b610d833aa15731ac08950a987122cf2853ca5907122c7a41ecb1307131d741c48f030ff90e263b986c70ffe0b3c16286f70e8a1d2423885491a9d044e80683890db2044c41e8af9162e2c8c55e8a2f13d62c245a1862f062e3f3c82cc567134626947658d0d20b221c2852c7d7172e25fa851cab90eee427a850c7771626427e363875d0e861ff43ff8be520ad20f641e909d167920f641e909d160920f684e8ab9213a2c4c58f909d201a20f48478aa0a13b1b1c3ae87fd0ffe1bc428e9057834e198a41ed00d20ae1b6441e86c50ade170424290430e320bf412c86c50402384a41ec56f13be3f3c41e8d0ea137096484cc02104022fd241ec03f062e2bcc317883d1f9d42566068808a03b038c3178594907b268c4d28ecb10e239cc80e41138712403441e8113162e2c245a1856f2129425e8478b34a12b3f3c4d18d0d1bba1f6c2fa8a8aa127332c7d990919096269a847cfcf080e091c8474113822629c44f88b3d0d8e1d7437987fd0ffe0b3c78150498aae2e1a089d00d20922a3c5598ab102262aba847ce1d2015044e2b783fb1996268c4d289a71a1a39cc42585c10b8a28fc50189bf0fb617d42f88a751556079408984890d5e10ac21386350c620adc846c305170d4126806831720922c3457f856f07f60ee440689a3118e21c46e886b70426384a824c317201a41242c88a96a0930c5c2c6904907f60ee4665908b934626844d388c711b6212c844c33d071e3ecc2138181016a06b4843c16101d2421643b8892a107101c1b55049862e16342b79083137627fc1fd83b91996268c4d089a7118e343443888db109617041c6838f1f6610ec0ff9048a10715bc18b858d07f60ee466589a31342269c4638d0d10e2236c4258dd1067a17042e2838f1f6600ac10a80b3007e10ec0ac9026a103153425450438d8a1c4a41ec389201a20f459f9013168520f641e8abf15662aec6318aae907b1b64806831720862d044f78a33154e2c2c58c856f0fae26044bf88c51272339c35b85c10b8a10ec1dc8d7f067a) (q (ReplayFast.packedGroup 6 0x164c21b8938a20320e441b889510ce058487fc2e5072943d64318b5b10ae427c230859aa0bf218c4338b5b10ae427c22c8837203715b406e8e1488b315ac22c8592810f0c5c1fd83b921de180c043905f2036202c87a86750cf219ec8808dd11896262c87f51018c06021c82f90f50cf619e433a83fb2036202c18b83b921de36c487fc7d721f70c5c5158a6721f6230c5b988d906d643f682280b9071d43ee18b90d9067a037487d4db192fe262c5b9884b1b6143ee5158a67208a43ec468504586d63df4822811aa1f7236c1c790c5071943d6301901b1f9d438665886aaa037268c463892521b20c5c4d3884b1342236c1fd83b921ca10941c7838d1ba20cf4182901aa0bf0c5c3018a3b13fe2a8c1fd83b921c21f5c405880d130219ec33c88c511b6436419e838f071a03748624dd59baa052a043c08721ea440c18b838321f644143358675100e440487f90f711ba23b487e8801076e37441c788cb02ae30dc31285650b02109c353905ea1fb196c1dc8fb321fa32ba883c6cd0e894416043910321fe268c7e75103a1e608741c18fcf0cd619d487d90f7220143ee0338069109a0fa440050f7a1ee43ec3ae8773172a440a87dd0f71602160478a865b21f544063bb83830ffe1ff432d83e921f30b2c3dd50f3a1e6102c87c50f38c0643ca87ad0f522022daa881cf150b022c12880c9a321ff231c6bf50f596d6021c87a86750cf219ec1fd89a3118e436410e860321fe269c42583b9084e028c78b8767143d43fe4d188c721b2268446d88d3062e180c3ff83b7067a0e3c06e80e302c2224c43f8590a1eb20244d3884b21ea102c87250fd93a233544dc50fb96de2ca287cc9a71096439287bc9dd0eba279287ac603010e2024879c9a31342236c4d3884b21d943c62f584d8a1db231c86c831707f60ee42128dd1067a0e3c1c68305060e085406e8c24810f28f44de90e90cd619d454b85811e2a2e5432d8659062e0e0c0438777100e0ee48768a7321df038c7d98cb7996e0cf2876c5810bde17742ed8121023e05e43158545089213dc7ed8b6f21d71b5414b8744810f26f451e8603147627fc874867b0cd619d454b85811e2a2e5415583fb010e202a874c3fb101a43864d3884b1342236c4d188c707720fec4ff8a3b0c06374487290e1010d439e2b385c4a1cb0ee4871c1dd084d43861e08317055e0fec1c650df822a29ca043c9a3118e43644d3884b1342236c18b83fb07723c5c212838f067a021c86ec0b502c2225445f8308a1b7159c43850d9862e0f0c869c0e50679406e06e81f518493c5e4d3884b1342236c4d188c7062e0fec1dc838f071a0cf421280b502c20b6480d4c138226304c78b90d31685435e00d80170089434e59f8aa515f2434c3358675207b40f458450d5867a060c1c74d598fae35644bf50d3a0262cfa867c6c519ed433636387610ded422e36286f2a07b1c9c3988b3516fa2b9a78bc3831e2e27c45388aa715f62d042bd865510021ff478a82d30e5a2cbc3ae903d07d13c5e78b8af7152a283c525908b0cf619e4851c7d7214326044c588c511b6212c837c31707f60ee48504f17a0de195440087fd05a615ec733838321123f3c3358f171ac6188c035808f14d22d1439685b514ba1d7449550898c06347a837caa3187219542bd8e67147a3c543358fce9827044c3018c1315f22d0c837867518d62c22837cfcf1a3f269c42589a111b6268c463831707f60ee48444c138706304c538838915f5304e18b8603182629344e68a951496283c845866b0cf619e433a8aeb0b023c5432c8b951a3e2bc43b983fb0772428c837880b11da23ac46388db067a0e3c1c680b52197060c862c2e510c9428e1dc8317134626844d388c711b6212c850c33d071e10947d98427016a060418280e910ee219a68fca4d139a422c335867515d6160478a8b950cb6196468f88ed13464284837c7ff076e0b2c1fd8fb3101629ec3bb85ef18ca1efc83785da9e2b20043fe8f150c49347e10e89cd149a231c6e883b71a3d42865b78af4a1170c5c30183fb0772422c4065087816a421a609c38318260e2632a88010ffa0b4c2bd8e671e2e0e243ae877100f240f60cc81a30c5216d4778c5471255304e32a88010ffa0b4c1c1806707d12f96857838e8713195440087fd05a615ec7338f170712068c03c8be50c5203147e8438985a615ec32a8e670b6216d42f8851f08fa01e42218ef082270e240898abf157a2ab45598ab10c5e15a46098ab521420c7481e50a195662ac433890a3101140f64d18ecb10e2164c35b845520fd304e18e8c12a073117c5554c138ce2280c4df8fcf02b718bc2b489a3134226947658871126e39cc2c986bb0d7a183c30586ab08c20574293903882270e240ad8b2302262c8461f90c5161a2bbc54d872d163615a46094f378d7e1b045ae4c13862e1f5c4c08c2f1272164c35b8455163e1d746098f370ded23e631b903c82270e240ad8aef161a15a4591811321422c6c66a8a8101c623e44658c370b2a431631690b7a0522c7a47cc31711f142be46f89a6a1432a6c50a88cb186e2c7c814862d1ae6410666a8a8091f30cf41db8c13163d056e18b83890226056c4f78a3314de2a9c5a18afb163215a431788f916821f5c4c08c2f118a24e42c986b720822cbc8508dd1076e304c59e50a188aa084c37b909d8eba) (ReplayFast.packedGroup 6 0x231c4698c7111b60dac71d838f036a191c89f5123941e292c4e58603062e19d48b3916b15d631c48918a7aa2d719e433d8317078a459c4cb8991118e2364614833d071e0e34405916981b243128b3c6790cf60c5c1e28e3b0fd6191c60f8b8510be2d6c4b291671016268c4d088c711b644fc1c75167862e0f14172838d0ea623744638a24983f0c5c60f5165a04203a28b1ca4b1396180c57b87d722c30c5c1e2898112fe31c446288db185238ec1eb838f101a191c33d913ea2bf266473986aea17b191c85e515d83ea0abc147515b816615cc2e251598aae1aca8abc0d71dfd45562f385f514f93386014802719c1454e23b86f8a2a315ec2d8514f862e0f145338a4b0e5a15ec52d87d71302231419e80d70b6a11dc3988a46a29b232c6568132a29711dc2d651499ba224948a3c21516f545162b980b90b89450e23885aca27f0c5c492833d107e02d444a8160a26b30fc492483b810e20ec5928aa7225b190c71d89971942231c7658317078a1f5c6e8833d144a2d0410980e3165e2a3466a8b0b0ace373c870d12d10e120ee0438407107644d48708317078a44fc40689a31342231c6868c7111b60cf471d838f01c6163c0da8a810b8a335457f513f862e0f140dc8687071e2bfc46e88c7067a038c82050e19536180c89f8a5713ae0c5c1e28e4521c2202a722c317078a1dec1728b1f163a0e3436688dd11be231c4cd8dd1144a1fac1098e45163544fe54d86031436275c52b913ea2830c5c4cb8991118e21c446c838f071a07fc147805f0436058406e8340a27f0c5c1e2913b193643864d189a1118e31c446d90d9124a38ec1c7864b21c244f64478856a2770c5c1e2885d10c6225489c8e3b0fd6192c3268857183f24941598c1f118544e618b89971322231c46c90e1071d44d654d8317078a2c843968b1b1f6e26044bf8c7111b630a43f5838d10161d34146877707821d1458f483b8c8638ec4c88c29101a19e433d880b078a0c5c46c838d05ca0e3c4cb88c71d96180c63b8b9b107628ec4ff885d16b622540b080e5068216540fa8868a1ef03941a0483b901a19ec40582e5118e180c6e8892521c2085441d50e1862e436419e80dd02c12e6e2b68b9a991b1a1464650138d0a343c66b4c998cf24382089c86320262d6a043c113010e2afc55e8ab3151e43dc55d83fb226a2ad43978aab18ca1f6c55785f70cea332c53a89a3134a269c0f288d31ce6212c3578c99227144d655989c1148244dc1db9135101a268c4d388d3109644e62128267201544de40087ff0ee62e5289aca41138219ac33a8aaf0b023c543ed8b950bd61dcc55587ff0e520b3c8458ab6a1ef2af454783fb0e5a43da899c5ed0bba44c60868db4a1f302cc1b550f79482270455987d712fe30a4405880d19961ddc33590f70ffe1ff487c8b94a1db218c5ad909f21da21a470a50ed81c2036c809c85708b220ca609c6bd0d7620ca4a3c67521cd021e0898383010e2c9459189d914b2251c577857b0caa0e2478a8b210cd6404a4a3cb251536295c4eb8a1b0c060ee40f08a151ba22c6c10983c10de61d7458f43c18d8e2c7a0f0c3b907f60c5c46188cb118a23646148c3711d60e3c1c6880b101a109c21281b905ca14e40c0830710c62d6c420889710ae22444a381e702c21a2407185731b8214242cb40878226304c0438aa5168643b454580e313d629ac517831707820cf446188cb11b230a461b81e1042a086c7e7867b0cf244ac5ad8409071a0b94405512ba13e35cc434c56b0ada20ca0f0c0e3062e180c4348b3f07820cf44658cad118630a446c8a6b145e101c1c7838d1996203440581b905ca2c2433586790b022d6c44881e11a4204c4573810d0bd617720f0c1b903c21a9c0b0856d18690f0689583c0a25f3d24665512b843a2cb4109912aa25b1adc22a86f4a25733e459d51298d8a410c2528bf48783038c18b833f119630dc4618c2916e60f041e189eb14d628bc203880d101619ec33c836b06d23df40878243224f218c5ad8867106e215c84f845890d3038c5358a2f062e180c3eb8981118a0cfc2038868a23b082415150ed954a180c88e8b3f07f633545848ccb134626844d388db109643948765125918623146148ccb1612448e2c091218bde447e46889a106d6203462ec10d18b944065b988d918520da4406880b1ef6090c33c9100a23b29ac517911b8fae260446283fb223321a46bf40879826021c08951178eba443e36386f2810f021c18b83f5221e2a3488ac3b921dd443e1fa8aa7221e2d045378a3313de0c5c30183b919aa2c2c2b3911721b224946e8833d0426085406e91152232285459751198d6e4274379511587720c5c438886f11ba23b448f838f21ca445288bc3b9062e230c46588c516e6236461b88eb06d60da41c790e5084e109408b824303020c1c88ad10d02c1444e2b38b0aa2233a6c6e0510f94de28cc4f783170c061f5c4c0898b185e231446d884b21b224941dc8d7f067a085406e910d07ea43940b0838ea21b224c44a8837107e190422c510b8bda127c2ef5109871e44160ab8624a2070b945c3505f8fae2604617905e90d31f5c4bf8c29101a19e433d880b1302231486c88db185e085401583172206236c617821b042a087401583170c82427c6d2885f16b624e43bd82e510d210dc1c683390b2d440e80d91010ad6))))) (q (q (q (ReplayFast.packedGroup 6 0x21c55f8ab30c060e1c4d189a111a631c446d8cf519a94686147839499eb0c742038cf5233f0f1c3f582b3071933d620386490c8e28fc4df8857111e0c741b586a519e944b6205840916b50e1e1318087157e0e1c556912d15663f3c33a8c6b155d420e18e9082a33b0fec8cb512d84c62aec61c82631576021c55f8387155a2acc8968fcea33703dc0d451998a0e2e1a896ca8f0fae260446d8c710c0628fc50189bf0cd619ec33c8675155e44b43238649080e202c8cc8b5b11222e141e387eb05660e461c68391064a05828ccc77b156e1cc45be8aaaa25b2a3c3eb898118e21fa43a689af8e5a1c9c3988ab5156e45ac5554387947e26fc55983830c8644b455886710ad218244d189a1134a31c449b8e73135e1fb4307860b057e14041e4838700ca21c4489843d09c2149c355460995621824559516f8a1e158a896cab30c8628fc50189bf151e44b455d840722de265c4c88c711d96234c6148ccb1016203464d8aaf0cf616048ca8a75063a0dac805911f1efa043c12185eb16b6219c43488371556115c2c95197877e3eca8cac5810bde464e18e911ea323290400b801b003225d28b7cab30c8631fa896cab320cf190c820c7d7130233566388c7e89bf1c9c55b4263810e098c8208aa7078a3fc471d899111b20c5c1fa8b19071e05640ae912d15f6266473988f3132e328446988c7164a3744492833d042a1f5c5a0919109be419c1b544df94de28cc4f78a8d01d233544398879161620c441f856f09be182a896d12d164945866388e3a9edf190c7b7504184c6021c8208a9b1532101c8b8504184c60c5c04383c522c22c3420390411186312c46c8c2913360e3c40686051c754106203916f20822bbc18b83c51ba20cf4512821301ae2c6c8c78991185220348c8cc6b2019463e5868317070626bc71d874d0c5a3bfc8068aff101a15bc4d188710d6e1bca820cb0d062e0f1431c8e3b132e26444638c29067a20340719041201945be5868b210e5a2c6c8c789911852202c40687270e621ddc1e0916f2019463e1e283171c761f5c4c0897f11b630a41c78605101945be56e8cc3163945ae3628cd0a2cf0f04379516184c6021c20390d522e2274c50b8a5322c21f5c58a916b1186312c614899b22ce20328b5d17114a6285c4e990d5062e0f141c18dd1124a08548c78a7f22d620344d08c7111b626bc71d838f071a14348b7518fa2e2463c4c88c291996335457e518fa2e2294c50b89d321aa459c7894435970a216c47d8434a31b15e42d95189834205528b8c6330ce238ec4f9cb991019003e270891300ca27cc007510389fa1aaa41dc533087a2d72131c83b22062bec2bd8aa714de27bc5928603062e021c1e283f521aa098c4618c4b16e623644cd838f071a38ec3f582b30c8e20fc44a836b0d4b06d405c816084c72bec8c48b4121aa29bc4f78317078a3744492833d042a1a944cb89911332234c46c8e73071e0e348b8826322dd45c605a80e910e6223c1b581b502c11a961e28317067a035c86a8a6f146627bc71d862d0c8e3bfc2d885b5161617d42f88455151a2ba406c804b229215c424386a5124a217c45b8dd1042a0c5c1c7838d22e244fa8c4cc3f2312462e61e8e3aa3130f1418b833d01ae249457d872d165e435453789ef0c5a191c75785b510b6237423b8877071e1f5c574913f016a26240da81ad01d232b4025813484c7191c57d87db0be22ba42ac86b5025e098c1b651878f0646163948b36886b46045ad848923061704372843508cd460e2ab8489097546060df867316b524263918b368d4b23744848d0d09761a942e0517f987a38ec3168c3f078a2bec3968b2f062e0cf406b85b508ee45f63988ae885c70b8c14751039076180c04391031536101c432ca5713ae286c18b83c5183e265c4c888c711b230a419e838f1016203464d8183016a39140dc8864a2f722440b04c1f862e0f1471d87eb0a1a307c8ba818703220e3c8bcc33d22ef231c46e51758c9e20fc4a0514f987e0cf2881c83b0c06021c203914f22062a528b9c01912c5440e4dd8a3b062e0f1486a9103101a268c4d088c718e2236c6e8833d1c760e3c1c682af03ea02d4323885f107e22dc44a917102c1440e86a89ff14760c5c1e2867b0cf2440c4cb8991118e2364614833d071e0e3440580b52189440e33a8a970cf219ec86a89ff137628ec1e28e3b0fd6191c88187d718d62a8a881c317130225fc46288db185237441c6880b057a440a8b1c01912f9453e8b1857b0c060c5c1e290d5229e45d46e5d0d5062e0f1471d87eb0c8e307c6e5880d134626844d288c711b639cc60d8dd1071e0e3410a8ba722df217c8bb4dcb9c7618b43ea8317078a19d46e5916f149e179c77f911f01ae2e926e5c5bb1b96306a8b7c67b078a1fac60f8e3b0c8e435418b9167107e000c01d889506d6058446888db071d435618b83c521a9453e3018317078a45d43018317078a38ec3f5862d0c8e307c8a7916f22e545de89f88b722e145be8b78cfd13cd45d64cb8991118e23646148dd1124a0cf41c7838d1016203410a80b505ca19ec6125173901a268c4d088c711b6306c6e8838f071a215c10a913f115e45c6041828ea2df45848b3916d8fae28aa8b1d16322470c5c1e2912321ab0f5c4cb8991118e236486a51239496272c3018317078a448c40689a31342) (ReplayFast.packedGroup 6 0x472c86a8dcb132e264446388d9067a421c1c751cb8ce2471c6e551c98af215ec80651c7933647164259196a24b163420391711a3e2032874c4770b6542262b885c0a0df31c488f4f17805200ac1a04f139c7639343554c2192ca1d4a0adc263062e3c4c5528a3b13fe0fec1dc8c21152a056c33586710cf219d454c8a970b02445453985ef0bba043488f836b118a236c46b90d9218a269c405415b87720fec4ff89bb062e20344d189a111b624dc1c6828d21d22a642b4862f10e2182c35b84db15421d243ae815b153930861318f13154a0e0c610866b0ce219d454c8a970af619542f38bfb0c4a16c40e480cb223603f40bc4c218b1a3c4c1fd880d134626844d388c71096302c78b8a99062e0ee41fd88db071e05740ac838d1c42374419e82e103f20abc6104f178b1a4222789c263062e021c837882b145e29ac57c83fb077244545458f130ce219ec33c8675162e2c2489285810bde436478b8b6b223e236c86251c38ace17028dfc241201541f62c08b678bd62d9a837c3170b1a41bc8df8b170ce20fec1dc880d134626844d388c711b6212c6e8833d124a0e341c78c0b084a08540ac815d20f947064798948a2d336144928b84a0df098c2c68603080e46fc68f8a6b145e15ec2c68317101a332c64d866b0cf62c242f38bfb021a45a4545836b223e44945b988db11d241ba8b4c80d0cf6326c4058a6b145e180c18b83b9181644b447688eb118e236c6c2833d22d20e328dfc2631056021a8ddc66b1ac546de1db833ca36b17c48a551ad9dfe446c6b150f3a35a188a131c08704c61f944164e958eaa1bc241ec87701d10f0e321918a84c7098c4d188c707862c8c54d8b210e5a1c9c58d8b1d0d8a1d9c41e460993f21d221e1c3c304c630e457b8b3f1546268449b89a31d960c5c8798609162a15a431789390c161adc26d8c9116722cac3ae874913f23a5437b50f384c60f0c61c90f2a3671a941c750f3954643cc57b5135835e0daa1e1c2630b1a0f0c3388d1e8787098c1e18aa3167e44d48478b32a26b2a8c4d188c7077232446e88b2b0426384e3628e128c6b18d48d94c0b87f62d161dc8fb2878730e4131c26307862c8c54d8b211a2619ac8db8b45201a46d48de4b4595022a6c5918603181617a43988b44981715ec3358b230caa18940ab8a9b14ae286c18b8aff0d0e1a1489a87d7130225fc46d8b73181546de3358b21236e40348dd91bd8e4e2c728ddcb21236b2df48da51b98daa1f4a8dbc12d164215ec32a8625223616d43968b1b08ee46d63988adca36705643074fcf926e18521e1c3c31f9d46c61208846a35f073406a51ad839a18a244cc85d113146ae35985050d5d46a626d8742a237065c0628102a07b446c3eb43c384c60c5c1c1866b0ce240f459f8b150caa358c0ab8407225a0f0a8d3c1970b6944b618b83b91f660e3c850c8db11d50f0e3388b150af619d4583866b151217a41e188c5223d40f633a866b04c6428481e8aa4a1431f5c4c088db0ce219ac131831721422a6432a8d6302ae0fec87f50a18fae260433c867b0ce2098c2c68407225a285c52990a0a25b236c33583170caa358c0ab90ff87720e3a5a2c66b0e4e101c5a2900d15b62df45884b45862e0e0c2bd86550786399c6b186230b5a16c446181570a22065c46c838f168a0edc0348caf10050f0e2bd86551cce16b42d88d630c46035c0cb80c502f2110c288833d0132022c1db84f716de200a1c3c31707850e163b7880284c7098c5918b211f9e2bbc54d8a5713ae286c18b91a7161a1a04341872d16360e1c89a87d7070a260431b860511b62e148968b5b21fe202a1c2c569062e1f5c4c08c2f118a24dc49c85930d6e115458f875d0dee084c4fc8dd10e921d1426d87770c260e1440551a795de295c50d8603070e1f5c4c088c511b6101c4058c9b0772431618b833d071e0e3406e81b92189098e13186091f9d446e4c48e73174d18263388a1714a62a64576911b1629098e30482631a253dd63ae880287870f0c7ba42638c5a0c5c335867504c62a8c54a8a970b0218940ab89ff137628ec33c867b080e202c87d91a19d5e237287dc395071e0ac417290a3a13e2d6a131c6790cf643ec1318a4b141e428c57b51198a1a2e12131c263222943ee33a86790cf619ac316831721f6292c5078af715d644d43eb8581130225fc31288db16e6055c605c40716d6402c7be83950486302a87dc6a70c0643ec0528a670fae101c4c5884b085543ee33a86790cf643ea304cfcf062e19ec33c86750c1228ec4dd89ff15462a543eb840716d6406c4c0897f185e23145b9904520163df40718d7316b60cfc0f988688c1319e433d8603062e18243618a4b141e2bdc3eb9135080e2dac4c0897f118a236c5b98d8506d6402c7be810f04862d6c44888b102c24682361c4072229182633a86790cf60c5c3048a4b141e2bdc2038b6b0fae26044bf88c516e641141b5900b1efa002400580b3017a091c5ad833f1272087436146098c1219d433c867b0c0643ee88c840716d60ee487d5119862e1f5c4bf8b73080e44648d2c03b007a0dc288cc7d71302231488c51a38eba1bda6c2c3170786361288ac317222933d61c68cbb851a1d12304c0a70146299c35a8cbb0fad0e1e3eb88b521b1098e4038b6a810f021c1318abf15660e1c55886330c1233544d0438784c6)) (q (ReplayFast.packedGroup 6 0x4d48c7c88d1269462e2868c2190be30828bfc99111e6182a8bcc8df133545a661b88f4a2cf159c54a486da2ce2d6a344c86d0d11459e609886ea2a311242a284a898f31dc463c5141807e00ec2e3513f80ca247289cc6c5198544ce848880c8eff2854587426b81c6165a043c26b157e2acc043877f07f644cc33586710cea2ac4557913f227231fa89fc62d0c862ab42f38eff17f646b409c87e0a273266c638884b233a465453a513387f60efc5598a8f101a26844d38c71109631fc3f5862d0c8618cc3a68aad156215ec8998aab233a29d42fa85ad0b6203cc07e8a4113821cbc3948ab5156e1b14379847108f225d41168078a26726846388c7f0c662ac43218aad0af618b44d188d307f646d455a8ab922721e0c89951398e462ada899c6cd237e1c521e4c64907921fb2896cd0d1d96439c0978dc09b6311546e7477f84d62afc5598a8f1576101c3bf8675155e36c455d8a8f0e5a1c9c55a8ab70d8a330c3bb8ed68eff101c40689a319421f5c55d443592da1dfa043c26b010e2af44158434a20318b46e250fb83ca10aa21ac26b151e2aec3988434a1db0c741b590450ada02cc05c90fb1c2910d61358aab15762acc55f87d712fe2dcc614843514ea101c4068ccb0cd619c45578ab10b0244ca80cc247201510d61358abb15662af421a8aad0fae262c425897f185226046178abf147e280c4df8a8f07f63c040f288c9101a326c21583bd077619ec18290ed001200341919100886b09ac55d8a8f086a4062892c5ad221b110c288847c886b09ac55d8abf151e021c21a8db0a1c318944d7d11b0b6910d655d84350fea26ba21acabb156630e421a4db18e622aaa464c3fb1f6510d623b8c911a5e2aba135c15b04d636c220fce4d0d6109ae553914116820f14592841f165e28944658c4b118a32b4739899b11d638ec1eb87eb167a1d3421a826b151910d67f88b250c862bec2bd862d13e217d48a885ad01e61c8c59b87830d9a1f4c5aa8745041a28a2135cb250c862bec4f7864714de1d445c28a3303ca465c4fe83f707f22d6c1358cf10be219cc8ac8ae884d72c943218afb22a2035c1358136883f2a9c8a08b41078a2c9420f88c91186232c62588c51216339c656899b11d638ec1eb87eb0c5a2c943218afb1fe215ec3a68a7113e210d454685f522a216b407980fd08e211e44bd8079141b1b2c11686f2886b18b4592864315f63fc42bd91b515d2191c1e28aa714de28cc4f7804b141a33c48cb89fd07ee0fe41838434941b18b4592864315f63fc42bd91b515d2454406b81e51a41107e553914116822c948968afb0c8638ec4cb88d3062e0f146b58a8d17fe084c20f866b224a3b2c18b90e10b25107e4f78aa717fe08543218e3b132e3b2c86c8a6f124a28cc1e28317067a0374886899b10963c4c8bc81dd141a264447989971d960c1420f81132272149c2b4860aa25b459c553914116822ffc10983c5062e0cf406b896f15d216345378a3313de2c948bf85f519e22a3433686770ce6037c0f2912d0c8e156471d8e4d0d6944b68b4913f16b60fdc896517f97fe0f1418b833d01ae2a9c8a88e3b1336212c1348a0ca2cf2a9c8a08b4117fe084c1e28317067a035c4b78ae90b1a249436c8a6f146627bc59291670bea33c454680df01b207948bc864710be45244b28571090e17044968c710ea61faa8bcd15f1c75459e06b83c5154e29bc51989ef164a454471d8f131332266c2ac85571ce6212c72286af141a2e140ee830516b5454631691511fe125be2f8847712de1bd28a0d18b164a0f0c57d8ff10af645fa6d8c15b010e2d0c4158db0a277084c88b8b3ca24b15942b38b0b0bde17740868da690a7214c42d51238ad2164a6d8c15b154e2d0418b83b90fae26044628d7f07ea36c285dc487211139160f181910d5d372e23b8c918af217942d64c1f8166046a5e3c213178d21962f485b084c715ec32a85b083c317942d8415b862e021c131815b1436275c52b8a9b10562c8c1e283fb10ca2bbc60f880d1936202c722912303c2265c4c8899b118e236442590d9071e109c0dc88999132079a0f0c9d714ae0f1450d8e3b0fd618e43a681e1142a2ffc58d821322cd307e1e28317134626844d388c718e2236c42590d91c760e3c21386390c9606b489f486587f60f142c68c1f10ca180c8068dcb1c76265c4cd88c7109642ec5ff4c1f8b1a0fec1e28a5713ae0c5c4068c911346268458d88c718e20cf45ff8c1f01ae084c301918ea2470f1418b8d6b1186312c46c899b071e38ec0dc8639227543de0ff828e9b970c5c31686051dfe0e3c06b91789a3f231c19e415b862e056c3f283c51b9628ec4ff8d1f152a190c71d899713223b2c46c8c29080e45c41c7838d101a332c64d880b03720b943358a9716b6224454c858102ae2a54312862b0a2619a40bf8b9b02c1347e6e5815b078a098c18b840722e2347c4068ccb0cd62a5c5fd810d06d63b3c5b986a711d2109a68fc58d1a3d3c5e63888d09b97056c1e28263062e372c203917121ee190c71d89971322266c46988d91852212c1c7880d1936202c0dc91a51e2e029450650f7a2e2448c5764f17862e264446c838d05ca0e3c4cb88c71e2e022442e8b5b116e22548a0856d10d2058410a90f6a1ab2d5c71d508796ae0cf26e5c15b078a098c18b858d224a19c433d84072392) (q (ReplayFast.packedGroup 6 0xde43918962a4870e5c91c89cd06260f3c19e88c7132e498c9274a118f9e311c4ee8397247227344e4845f1422232c61b92430b36498e32189d8a4870e5c91c89cd002a004c00880e3137217bc92187e094231f3c62389dd072e48e44e68313002a004c008926301c626e42f787e106f2258c1e78a10a4c70c4c930c3cf0679494e46d862502ae3c626e4c56701c637246ee524d8cfe344a923c377137148f61f98bba9c0f05540a881c303d50e5e1cb8011002600549268da113190e5e4e88e0713e227640088013002a49344c6923d072e1f449238655177217d44aa89730ade494a92fc2411ed9491e4159246a4b707946a08d74a48f27644e68567247a00540098011248e25cc929c3131c5d3f2e49c892d1bb9381e4e889d90022004c00a924d131a48f41cb862d0f9e01b4018802f00e2209492d8e07064e25d47e18fcb139a198c5d986930d2a26e404e8411246220740a687a10bee25c462389c91c0a27727e5c9d1072e00440098015249a263492d882513b248f418987d10f9e19545dc85f10bea25544e489730ade311c08a8ddd13ba24d446b836d06d609041f9881d0a9e12a438c92529c0f00440098015249a26344128fcb103a1e2c0088013002a49344c689d1072e496c4ec923d06261f44036807112e2497c34a89550cc615bc5dc85f10bea27244b98d6f126a235c7df8e07022a0dd41b6824712c5497e00a8011002649344c6925b104a3f2c40e854f24bb02743ce89e49f9727441cb801100260054926898d24b620944ec923d062601bc1f981d324ba1a747df8fcb071225ca92ec8190f9e004c7f089e4a4b724bc92cc78513c9495e04e879b13c948f600a8013002219ac33a866d13e248f44aa524d872e27644e8806d00e21f94333924d0cd619d44f8923d905248f2926c39700da01c43f286670fa219a45dc85f1002a004400985f512e6272492889dd249a494e3908970a49b00540098011249a1e0c4bc524d93a21f443e7806d002a004c00887150e26090424284a90132152c2a2862b02f20c9c7b68974a47b1f4400a807117d6345c40f87930f2213dc04e81cb0c550e5e3e88e67139a00440098015072e26344ec864313a2159c3e780350066493491e89b924a625d41e792570dea277292bc313002a004c00887dd0fb60de42fb89631392087422f833b24ab30cc2c9525380de01b4193837707de28b2923c7db029304fc0a49246a47b190c2b380150026004408a81e5247a24a44cd8d73247731fc91d524d93b200440098015072e26344e887d11cce2734321924f132230a468c924ca4a31f3c623524f802a004c0088c7f12ae0c9c6b68974a49b20a44f8505190de26421cbc39713e2274400a8013002249348288974a49b27643e88e67139a159c33a83131c5e26e40368031005e0054009801106ee344c4d189a51a1a39cc873810d0296075c92586af0c5e2552828c39713e227444ec87d11cce27342b38675062638bc4dc806d002a004c008905112aa492c92387d11f8604ac0e48624a4971f440f581c124621892924c6750ace26b40128d191346269482c8ecb1a1a21c473985c10d5614a448350518cea159c4d680250c5e346482c89a313423b2c6868871126e41442e0524183ae1aba91fc5470c510e5e412880113a227643e88e67139a159c03680150026004491f9241072e207c7e19231248e25cc08a81e51bba48f449a5247806200bc00a8013002249160a6814b0bee490e1bc8d2b12c549067df83451c0d48fe41288010fa2005400980110cd619b4497881f12aa0e5c17f86250396105291ec313002a004c008888d11ae04c41b580e307ea48ee4e0832712ad48e63e885e717710e264da80150026004408a836b11aa24546ee90e70ade263c1c48954a46f071440f5233904a1f7c018802f002248cc2f78fc3246b052c918c1c703d53f2e1bb923107ce0f7c31686550cb221343fd80790066004401780311f9627644e689c50f9e1bcc3ef89dd0bee17bc4e489d108be159c2c9891f185234bc4f892331f861a540f5814aa46724bc40f82ff082a073c0e2814aa46328b4400884d172948be3a883d10fe548b63b0875f00f148ae07f835aa45301d40398774a44f0edc1af5225889614fc2585223891e12445ae522187ca0f9c03c4d2d8ffe1ff437981a71a59487e1b5921d91ae1f2a80ec5692039486e0b78628a4331ca455352178eaa1ee290ac4410961484e2b78870a42319cc7fa520f8e462a9a906c1151519482e0cd83b2a4130dac5d2cba511a1481e1fa8ad4a40b0ebc16283b4a407325c1d982f71efd3b6e20083151db62da2900c36b23d20ffc43151ff8f8e0cea8feca590032005c4c251fb8d7a0c644384b7984322de2774c6cd1dd147e61ea87510fd547de35e8319127147ae01f8b8523d547d65b9886f06d60da435f810f02222d7a8f9c3c50c7247c619e8c330b2947be0e48124a3db1b3c3688978a3d714d40dfc1bf16b547a61b582e706d9479e2b884870b8d479606c831b0679320e2d885b3034e320a8f1c05109a93f7e3e78fdea3c311cc64851df8032006c02151dd8d02335a8edc7830e2947664cb8e3aa3af00c401a85b6a3ab177c2a58ceaa3a711e437851d18ece1ff28e7c67f160147362b4860ea397030c08151ad81c6453a8d2c1f70445453601480270b76306c8a689b6a32b) (ReplayFast.packedGroup 6 0x20fc4724b5d890e2d72876c407136626b401287d7130225fc46d8c2916e6332c7bc880b193643b2945c8d5122a3772944c5e7177315e45dc483b821e20ea943c6b91c110e264e28407063a19d41c44fbf802a004c00886431f7e15ec4c752859be60eba941c29f013947ce2b491f2a50335bc4b8527f823217128f9c0e323e549f66f9835ea4b321bc4bf4dd5802a004c00885690ace3752928c623146143961fc90e49ef3102c7bc45058a0614146e7524ba496109c0c681891b81492e0c9818f1b8149262f685dc9e3f0a144de4dd580461a3c4aa4c478f42027231bc3c51f110e5e00a801300220e5c4be831300da00c40178f1f13e227643eb898112fe30bc5b98dd5139a18dc92889dd08020dac0869259188e49242b681170166043c01185971c2a26e422f862f12ee25542f6924b0299496692889dd1baa273400a801300220e5c4be87d712fe0c4c2b586bb10dd492678f89f10022004c00a8401072e25f44ec87d712fe2dcc6148313136626b401288331ef6202c64d8f7d16b548d610f83cb0675311e00a801100261f3c1cb897d0fae3c7c4f88979080225fc5b9831306d2090412591db13c118de78f89f10c6e00440098015246a26346238957080227646ea89cd072e25f43eb8981185e18b4193897517361f3c01a80330fea1bdc4ee89891ce625fc5b98c29062626cc4d6802519323dec924880b208a3df48d680e3079a0f2c87a4c478022004c00a839712fa1f5c4bf8b731e3e27c46148b6b0eee311a6eac015002600441cb897d246a26343eb897f18523c7c6ea89f0a46b1f9478f8637072e20b27eec40d1efa202a78fd235130231c431b89d90022004c00a8827131a3f7478f523b853e1d127eec7d11f7f005400980110c5a190c733898e9e3f18dc0088013002a209c4c68d6d247518de91a927d13e226046388011002600544bf8637131a3efc4e8925113ba496440e881b03a60e5c4be87cf1fba1a4c04e8f0d05ee27141df8f891e3e25e27eec011002600544c683130fa225547ee8a310ade49ac4e64fbfa4b2207440d81d3002a004c008868f0d2e28c404e8c7f1e1a255a31bc63724b249f44f8881d1036074c3358015002600441cb897d0fa201b4038927f0d1e1a5c4ec809d1e1a3efc1a288010c5a198c6fa8bb90bd226e293fd25924fa27c440e83f306262dcc1b4824106d6339c40d866b002a004c00887cf136626b401289d1022e046493f85c1090a1c744b8824d0496488a93fc7d1006a00c400a8013002215bc2b38955131e19542da527da4b248d44bf8b73188f00540098011072e25f418987cf188e277438f89e10e2a090493dc40106d1496691a925913e21ddc4bf8c291a4d49ae638926b0fd149d63968962a4db1e0c661526b985e24e436f8592a46b00540098011072e28463eb897c8c6f005400980110c6e25d491a898f142227c400a801300220e5c4be803500621f442da862d0fae26044bf8c71185235b44c68dd5a4ea344a508c637142249ac936803500621f440088015002648d44c785b50c5a0e5c4be806d005e1e4440d866b0d2e1a4c4ec923113a225542b787d71bea25fc6ea89b8a4f31d544f25235802a004c008863712ea48d41db83cf24ca263293bc1d3039a0ec2936c09d1e1a3efa935c4131f7d48d60098011002a18dc4ba839712fa0c4c91a91ad12e548d60098011002a18dc4ba923513e201b4018802f24d649b40119277029648de918923703d549de2e9812124ae206a936c015002600441cb897d062601b4018802f0fae25fc4c58b7319ce212c936814b021a439c335881f07e60daa936c1d7084e0fcc918881ea4d701b4018802f1c0d48d600a801300220e5c4be8313235a26e400a801300220e5c4be8313006200bc20087d712fe262c5b9884b06d6109c516c10d03ae052a31bc06f00da0c9c51689c5076e49ac91a89f107de49b493a89cd002a004c008839712fa0c4c4d989ad004a1f5c4c0897f131630bc46d8c2916e6212c78c838d1016326c805836b084e10940dc82e503f202e40c082ad16b62e1408988910c6e1a9293ac7d1006a00c400a8013002216d432a89550ce22762936c015002600444e2802f0066344c4d189a711a6212c805842504820c0c140826712c548d69358a2d076e01b4018802f246a49b44ec923124ea26e40a585d324cd49d600a801300220e5c4be927383ca49c6213926f9d5e23b291ad23524db496440d523593a249ac0368031005e00447e1926d246a26e292bc79324ad49b600a801300220e5c4be8313022a3a0a935c327138a0fcc20389f11423496440e4397942227041938397145a49ac037806d10560fba935c3970fb948e66028d2a872f28444e08397002a004c008837512c648e42f58d2aa4d31c4c927c7190f1e096291cc397247227343ed8a1113820c9c4e283f5002a004c00883130fa227644158829131a27c4321911f18e2493a933c06d006200bc0aa8151024207aa65ec6bb0d7a20c2508c01500260044508898d105600440098015142226341cb9239139a0c4c3e78c470fb627742f585ef139225cc4ec845f01c6079446689f1080243bc1db88010c5a166c65e89290972223409b52658ffe1d5c4f252438bde1f7e1bc87de94231f3c62389dd072e48e44e68035005e00540098011142217ac26a87e1093e25c492180e31372)))) (q (q (ReplayFast.packedGroup 6 0x37c4d989ad004a41145ad80dd213e0f2c19e44bb897627c420089d901be26e418a89b3135a00540098025002226d42f785d512fa1f5c4bf898b18522dcc4258f7b101a202c64d86a71efa109c5ad8daf8796427a4dac0110026005425d89f10802276403681eb01be26e418a8031005e0534086836b11a6235c4d1898b101a19c44aa85811422037c4dc9267072e0054009801106f21f4c4b189791a061b344ee872312e117562dc89b9062a26cc4d68015002600442f7897d0fae406c4bf8c2916e63dec4058c9b208912ee06f89b900da07ac25d85d5002200540098315072e1f4c35b89b50bde17a44be89cd0fae375492c49b5872e037c4dc806d03d612ec2ea87d3006a00c4017814d0b6604344da89cc97730ebc4f2c82507e126d60088015002612ec3478dd50d6e1a5c04e806d1fe60e5c4da8957258e27924dac31507ea487a2eac031005e17342ea814c8977037c4dc8daf10aa01b40f589b500e24b641db92b1097627a42f78825125e207c4008bed1f3a198a25dc3cd0796037c4dc8855139a0c541998031005e00cc3ea84bb0fae0c0c4bf8b7306d60da4086824102962416142837c90ab17a45dc44bb8faa16e44ec80df13720c5419989b3006200bc01287d71302261c4bf8989131630bc462890b16e639cc425836b06d210ac08681dd029a052c2f6837d1392097c24a80090ada037480d8597067e190422f885b113e088a24ac9b3135a009408d887d1102427c5c28855120a1564863845d08b2013441984bb049614d424a52d99b5e01b40f592d707e639ba96bc0df13720c54018802f002a004c00892d706d604340a685ef12fa1f5c4c5884b25a94b5e00a80130022235c4c588cd14214b5621280df13720c54018802f002a004c008810d029a17bc4be87d712fe2dcc13383689b5f01b40f589d901be26e4199806f002a004c008898d07e24ac46d785ef0bd225f44e687d72553190c96889809d072e1443e4daf81be26e418a8031005e00540098011029a04346d78e8312f936be00a801300224aa21b3c315132e266c46388d310960cec6d78366988f1e7c62352b1872e01bc00a801300220fcc1fa8957075a4ac441152d391d64b466388d6c914b229412752cf853e1d2a966c84b1b014b2e17f841aa5930be404e52c7853e10441da52c5879e00cc47688eb118e21c4638833b0d6e2da410e874d0de62772961c3cf08020c544d189a7118e234c425833b06d24b0613092bca57f18e433f89f31ad94af61e78424a57705340958fc3039e207a95cc31507fe04641b552b7936626b401291478436451a10bc3cb042e0cea869c3cd21a547964d6802506ca07cc8f2426786060904017803304ce3c7a95ac68509121702959c1d7029936061fa8d80a5630be404e879b05494abe215824106060a12956c5b9062a0e5c00a80130022043409581c906d6073c1fa9283875e255a932c031005e00440a881550387070c09540df81be27628f2d1e71065466622d88369e9b0f3c8d64e6787e20eba443cc3d1ad9037e00a801300223d344be8333025a0dfc18a802f006607943eb897f1312262c5b98ce7195a212c06f898d110e0da4215824106060a044b18265048e04dc4f080e3131e4a4473389550c5a37d433586711d7227c2443c0110026005406f898d1e9a25f41f9840113e2221c6fa8e918cd639be413881e910f0044009801501be26341fa8957080227c41ff83fd07e63d344be87d712fe339c18a8397136626b401280710c5a399c4e68887235a18bc320864500460edc1e58955170a1a3c1d6858116b6188c41185251cdd399e00a801300224a4473389550aca15e474889d081bf005400980111e9a25f43eb898b109626247398981118a31c40f2831506660e5c4d989ad00de01b401287e5079e037c1f8833b1f6636341f983f507fa0ffc4ab83ad075e46643238a31170a05d45ad928312f146660f289b3135a00946fa87f30d6a14ac8cc4f4d862a0054009801113b23d344c69265255610044c791e513e14aae1e780e30c864a7a8f2d26507fe0ff40088013002a3d344c683cf13b2079494d92890be227444e491e5129a3efc357866b2553345c4bc52a58ce645628f2c115062a26cc4d68025118e234c68691e506760db48f381f3106646045ad84891fe949960088013002a3d344c683cf13b2079418a90ef084e263c476928911a62eec4e84f4d802200540098f4d00464a944ec9289139a0c5487783b710564992953c82b0fb54a961cb806d002a004c00883f307ea10044ab89f1104a207440f868f0d2e1a647f9809d05f20ed27a6c9d903ca0c541cb806f00da005400980110b720454443898f252225542b7866d1c5e17144f889351a1a209446b894d06d60fcc1fa881f103a255c2a78ff30d3a0ed404b82a50e6a3d343fe4887822a079418a89b3004a038c2b38131110e221461788c516e6339c6ba833d06d647a487385c70c8219148f5c3cb23d53a6e0718e9b1ae94a8e200911ea5430f3c18a80e3253f0cf4463929d932e35b294dc06d006a00c403885b323ae15ec3335299826636741b65297a10e1faa207c40f06d606f44065295816a057a941c52525054a4e207811106d537963eb8de50b8d3efe00a8013002227647df8a30a4f3277493c803500661be2948c03500621954947c57b0b694a360ab83ae91cb) (ReplayFast.packedGroup 6 0xf2c19d82b5856a10924c3c495009a17e4259831513a2276400a8013002225f43eb89cd0ace25fc5b992b9131239cc67384bb12ae26cc4d6802502c6045c1b284670b82121404e897124460054009801112fa1f5c4c085670d8224e204ec9d9006a00bc00a80130022134c2a986ab0c8618bc4c689551d721a543498c47013a242e12a871a88cf0fcc3eb898b1096261c4b08981118a30bc1cb89b3135a01bc00a8013002219ac33685bf2302255447e8dcf08ce27844118c470f421e540ba82a50769119e4d6802508ce1b0421b883288cf3d043854163862a12544e889d90fae260446290d30ace25fc5b992b91316212c6738c2f136626b4012836d21ce171c33691810ce6224443381631206119c47e8dcf08622d7c24948fd93660094353909f079622966c6833a90c326cc012833d1b5e3702233c0dd10c1013624a89d113b20054009801112fa1f5c4bf8b732572339c06f89b9062a26cc4d685f3139221541fe8def009a00242b9811706da17142e3867309162294433404d8b1a1f5c4c5884b131239cc4bf8ce7130e242c4c088c5136626b478e885123022d6c026855709124a948c186ab0b8240bc39585090ae221e447e84669e3b16344d989ad10ea40bc9528f1d21d940be0f1841d205d43b643a858d136600540098025002243b4074833d079e0f2c4c68b85252215644aa866d0d6543b602f83cd061210b26f7c011002a004c42a83fd092a27444ec897d0fae25fc5b992b9131239cc67380df13720ccc4d989ad006200bc12f837d1bde46045ad8489254a28b42e44def8666097c1be8011002a004c25d895710aa0fcc2c6849513a227644be87d7131239cc4c088c501be26e418a839700de01b4018802f10ea43b40868def02960f340f581c1067a0ebc722918d87e219b49488954a1db004400a801310aa0fcc24a89d112fa1f5c4bf8ce716e60c544d6802506da479c123824313c220cc2b985c50cd61e2c4114def892a27443eb8981118a004400a80130976255c06f89b9062a0e5c0368031005e043408b814b01d207ac0e0833d076e0eba42ac9d9002a004c008897d1bde21527cec1d703d6071478fc1c11fe537be1e681e324e1215624a89d1062a27643eb897f16e60dac08b8369257226247398ce7136626b400a8013004a004442a83cf0796263494889550ade19b485f85c1170a216c244848716b6092441b4855862a1f5c4bf8b7306d2262c42582668977037c4dc8015002600441fa83b90976263c42a85f512fa1f5c4bf898b16e6212c805826784ce109242ac011002a004c25d898f1a5221544be4d29892a037c4dc806d006200bc008929b104a48dc95d44bb87ea12544e889d901be26e418a8031005e005400980110ace12ec932885513d20de44b18d29131a190c76792c5021a4acc6c04d29897621546f789e890ab0ccc037806d07060fa41dc83f5092a274406f89b9006200bc3eb927112fe075c5b992ad029912ee4ec849513a20ccc037806d07060fa41dc80df13720c5400a8013002212ec3eb89e90bee272442a88d1185e31c446290d31ba20cf406e85d5131a48cc41283791002258c3168dcf08ba115c95b485581be26e424a89d113b212ec3eb89e90bee27241fa8383062a01b401a801500260044019900b06d6045c42a898d24660de44b189dd848e34a242ac567077226cc4d680250c8638ec4cb899113363b2c463887111b2212c9258dcf1ba207f41c6845d08ae0abc5bd45d58c8638ea25dc3b9130223146e883f512fe2dcc80582411316212c0178033084a0c0c1308f1e892b276406f89b9002a004c0088855139a3e742f7897d0fae262c4258495138a0fd41dc90ed1b020f0c4f881d725ae263224ac0150026004406f89b91f3a17bc4be89d9097621544e687d7130230bc2f689c9012e0ccc037806d006a00cc2ea81cb039a07040ba89550c5e15a42c9845f13ba125420089f1103e208c8c683f10fee1be28c6c39700de004c8c683ac892b0054009801101be26e47ce85ef12fa12ec0908855139a276480d8333006200bc0a5837d04be0c543eb8981118a434c4c5884b131239cc4bf8b73130e242c61785ed139206ac2dc836b092a0da22eac0df137212ec42a89cd002a004c0088f9d0bde25f43eb9259082617544f84495a5aa0f2c24a525989760ccc1cb806f00da0ebc1db83f124b210044f886991cdd496606f89b9062a005400980111f3a17bc4be87d71316212c4bf8b731fe60dac0eb92d49f3b037c4dc84bb0242025c0368031005e00540098011029a075c91881c503823e744f8882324b2360490f8956a4b312ec06f89b9024200bc018814d038a01b49188f9d13e2207c4118855139a27640088015002617742c089550c5e070404b88ed11d63284638921f138a38ec4c688251421487e1cb806f00260ed48c6c78505493fce1cb8015002600442138d81076e4a0a7cec0df137212ec0908855139a27640088015002601b40178031029a48c42ee858112aa18bc2b281d703560c544d68025080219c468989a31342269c46388d310e224dc42590d306d60da40fe860b239a360421e80b920ca057a64fc84b193d26d62f4918c8977037c4dc80150026004425d8855131d17564bf8c29080227642dc80df1ef6202c64d89b50ba937563218d6c936b25fc5b983151efa2604462840113b2)) (q (ReplayFast.packedGroup 6 0xfcc1b24495804a27041cb8031006649f2233c45b0b25013601289c1072e00c400a8013002200cc02683f512ae0d7c1ef898d1f7e37cc01289c100220054009804d07ea255c1cb803100660d7c1ef898d1f7e27641ae840113e20fcc4cb8999194239cc3eb89e906ee25cc0f286af06cb19ac133c829103d013601289c1072e00c400a8013002200cc02688d311ae23b44c587d713d20d741af8377076e25cc213816383ca2762026c0150026004402688ed194228441b4824106d6043401289c1072e00c400a8013002200cc1ae837506ee258c4b98247022a278491c8022829318e43f640df91d631c47df87ec80db118481080e6809b0da401289c1072e00c4019835f076e099a01ac5690c721652012c03513e21004012804d00da269c4258a2c80db12544e8803513e234644ec404d892a27444ec8035013a27c2012c49513a2276401a89f10cea100406f89b9062a26cc4d68031005e00940a481630fae27a42fa85f7139a27242b3804d11a223544698c2f118a245473988ed1346492c87392b5218e36bc407810d02322e140a58b5b03ae33ca026c31501be26e40a4803513e20134200806d006200bc1b5810d0296075c0f581c106ca269c4258ff286cb01b40a4803101be26e40178315092a274401a89f108020dac086814b03d607040eb811706d24ae44ec81630fae27a42fa89cd0ace17dc4e4804d0cea0e5c4d989ad002a004c01280111a5e203c4ab8f7d075e3fcc1db88ed118e343419d92b50b8207cc5ae4163809a00d44f8840101be26e418a806d006200bc4bf898b16e6212c1b5810d0296075c78f81ea829312544e889d9006a27c400a8013002205244be87d71c6e25fa0a4c0df029226e204ec8d300e3268c68c404d806a27c420080df13720c54018802f002a004c008809d012e073c0e2814b009a090412c836906f2235c7cc897c809b02740e280df137200bc01881cf029a052c04b849513a200d44f8840113b219d418a806f002a004c008804d06220de44be80710fae17cc4bf89cd18522dcc6738567101e0da42e087770e1212144bc8fa113c1013604e81c501be26e40178031039e0534026814a813b125401a80df137201b4018802f002207ac095841b029a052c17882fb009b027402689c880e3272401a89f108021254038409d81be26e4199802f006617dc482404d806a27c4200849501be26e4259804d137a0de4038c8550bf101362598d2a806b125406f89b9066600c401780150026004425d8957009a02740388035082604ac9224071809a037c4dc85f51a5100d601a83330022005400984bb12ae013404e80df137200c40178163029a01c40a54163806a025c0088015002612ec4ab84951f86072490f882280e30e5c037806d0fb2207440f8071039a399a01ac03511aa24541998011002a004c25d8957009a027424a89d101be26e4018802f025605340a585f50bee1f644e689c9103a207c2b38c470cd64a0201ac3330022005400984bb12ae013404e80df13720e5c018802f02c605340a585f70fb20de44e4896306ca00d440e881f075e0eb42a781cd259100d618a80350066119a1b2c3330022005400984bb12ae013404e803101be26e40178163029605342fb837912c627242fa87d9062a01bc036803500660fc41b2846787e627741b44365903a207c2a7925d00e30e5c037806d002601c404b8695039a198c1da87fd0e6a0a920b1c04d002212544e8833300de01b40958fc3039e4ab44f2881e813b0e5c037806d03d607140e08bb9246d01360088015002612ec4ab849513a2276406f89b906660e5c037806d006200bc4be87d712fe26244c58b731ce6212c0268a2d07e602744c791d70c5a058c0a681d703d60704357918d075d058e0268011002a004c04e898f23ae25f424a89d10fae25fc5b9898b109628b41f9833300de01b47e192ad07e21fe440f409d8022005400984bb13b225f424a89d10fae25fc5b9898b10960134516809d19ce26044628c2f062a26cc4d680250ace434c1b2836d21ce171c0b1918110c223f406e8dcf23ca11748f5833a86cb12544e885670022005400984bb12ae27644be87d712fe2dcc4c5884b009a28b41f9809d257226247398ce71302231406f89b9062a0e5c4d989ad00da00c40178025021a045c1b2814d08ce075c0f581c11df61abc1d78b5b076e229484f4a2d81be26e418a806d006200bc1b5810d1f3a053204ec0df13720c54018802f07fa3da48f4842b021a4aca026c49513a2276400a8013002225f43eb89891ce625fc6738b7301be26e418a8333009a273404e825f06fa28b45cf83fd048a0da25cfc315092a27444ec87d7130223144c390d312fe2dcc95c89891ce630bc0088015002612ec4ab89b3135a00945ad905f213e2e1400482430a0a0da41b684670d5528b62b38031005e19cc77d8a2d21cd261e1e590ac813b125402685f9139a274400a8013002225f43eb898b10962624739897f19ce2dcc18a89bd130e0ff47b48369084a093404e4987937a0c5424a89d113b20054009801112fa1f5c4c088c5009a273486985f912fe2dcc95c898b109626247398ce7130e0dac1b481171b5e2e7c0f9824b067602764f083cf131a02743358eb8813b159c2e0848501392e7e2b387d712fe339c4d989ad004a417c33985c1244612345cf824e9b5f) (q (ReplayFast.packedGroup 6 0x16e405580a9011a022c04785670c86385406b814d021a04ac2e281fb019e032c33586251e35377e05580a9011603fc0a685b1019e04aa6bbc6fb00ce01ac6ef8d770cd21b1468252ad8b724ab4958c0ab0152022c94052ada50629c4046808b011e0dcc8c880af015a1e2c6be87bd14da1d3494dc3cf1f114a4653284851dd133a622a8ce90fd14a26395928799b22972941d27d17014a060a98155018604aa93ec67514b149e66218592a4eb188c78d526781fe16c2932c2530509498e22487429e730f7c79c45bd8f9216f292ec2a10e9149161ae83590346491292cc32706b2495e1ed83dd00f1491e19486cb06ba0d6437986f50346147c922c2d300f125b6420896ca47f19d440485c10a6e124a91cc37506ee014a91bc6e10ea548ce2fd805309a548b649989a4a44b15e491252278b121a440b98624a44b179c2d652218a42069c03c49d58aea275290fc327245547fe24f8c1719861c6c7e0811f0da20112609c9370c1647344068533036e02d40c182eb10ba219c5ad8895106e304c0af8323127147ae1f087fea0d3185430581b7030e41a28f2c8010ffa0f8c5fb51df96de0f9c40051d784aa1c528d1cb7d182e0744092518d987a1fb48c1c6a724e1311e194832b188d44de4058c9b00660b7c5ad512b97be2b4a876c32b0d9a0ca451483271fbe112438950d7935a0c7c41b50d58dc247fa856c57b247e358a671c0e51ff6338c6e050898afe15f44b9502f9472006400d801712e5408618a9286a0330c541b44ffb83c619143574ff389b2489426a41078192041a7f5c1a302053f967f1836906d6091c08a8a849fc72c0c80c8ac49fb702b40548284886310c48444fc7811a022c04785650af617043368f1a802300449104fbf8022477a63cc01118f13ed6008922c9f0700447c14d2d802234b2641c01119053c560088f149f3b004489b4f998022435a7c2c0111fd53d060088fe49e4300447fd40938022024a78fc0111f8d3c760088fe294430044510409180220242021c011008502560088094808b00440224f0380223f6a023c011008d28a60088a289df700447814cdb8022336a733c0111e41374e0088f849ac300446e94caf802235825fbc011195d2e560088b94972700445fb4079802201e25c7c011171d2dbe0088b6e939b00445c9485181c607944f289cd026e44ac428804e9bdf069c0cd83b09a57147c23e4d298cfe2022679c5f30299311e00887d1188d325628884f4988f179c7ed4bb9833205e25cfc2c305452de60cd817a837f14ac0df4b5d86b60d7c1ba823a945b19d43554a11879e1fca4f8c46108b62de24f4c011008a011c38f89710e2f1b343c187168a6b171c29a85c493cb086418c833e93c3045409849dda1aa2ffa4ecc6cd0f3248ea4e8c795103927361e5821f0685272624589c58ade19b42e049c18d2217724dec4ab0bc51a163428cd6936715bc4d949b98aa6134a4d9c67f0b8921860f281308977190c95587c91ae50e5e2028b8685cf19fc40641fb8ade19b42e241638c86373a06fc5670b8d01be311854f0e8501363cd8693104500ce0d881b3101900c638885e2805f31c4475401585ce0052012c1fb03e60cea00ac2db0849004e36391a2802349e400a8013002201bc4be80df004a270401780330fae25fc4c58b73109600c42128427060621844bb804d13a2058c1cb828b04820dcc25d4163802a004c008806f24ea25f2026c04d002a004c00885ed02c625ca4d6c3210ada24e21cbc02f00660a12018c02513820e5c0188033244d241635a852b0ab521860088013002a01bc395897c871302cc5bd436588ae2dea06fc011002a004c1fa8957004a2704430806f12fa26343eb898118e20e5c018803306be3efc6f9406f802a0044009802513820e5c018803306ba0ddc4b9804d0fb20d7c03789f101be26341ef836513a20e244ec4365804a27041cb803100660d7c0088013002a037c4c683df138a0c74200835d06ee25cc1ba8963076e01344d989ad251217ac4e689d91392079402588c911da23ac474888911a6236c6148135026e402c207838f1936203408780e1048a325206fc401002a0044009802513820e5c018803306ba0ddc4b9835f076e037c4ec406f809a0e5c0188033004a27041ae87d900de0054009801106ca0fcc1fa8957103a3c3440f92570f0a0a940e683b486cb00540088013004a27041cb803100660d741bb897306be0edc1b28023119a27644c680df83ca037c213436593b20054008801306ca25c401289c1072e00c4019835d06ea258c123837712e604541b788d312090d964ec804d072e00c4019802513820d743c5836513a20054008801306ee25cc08a87d9114a23f4482c8ed06be0edc7d948fd91a634347da48a587e631d21b2c0150022004c01289c1072e00c4019835d06ee25cc1af83b7009a1f6446689d9131a079406f8c7507e6109a026c0110026005401289c1009a0c744ab8861131a0e5c018803306ca27c420089d906ba0d7c7df83b70fda265c4cd8ca110961f5c21389e903ca491a1b2c0110026005401289c1009a0c744ab8861131a0d9431691d724c62732430c397006200cc42ac3df06bd12ee4b98495822a0dba1b2c9d900220054009802513820e5c0188033092a265c4cc899b194239cc42587d713d20d741af8377076e25cc0f284270d5e) (ReplayFast.packedGroup 6 0x358449a87d911ae2074995c3f306dd4ca65e38a711d662f645269327149238b4528856714ca290452c83750fba0454412932314da24b43218e6894cb2f64526932714924c845e38a710e1a29943ca932914d238b452887130ace045418a836d1c024c8a994cbc714e229943ca8bd9264e292409686d90faa4c7e38680af015201ac3898cc3093217f424084d897b32f645324f47862a0db25eccbc714e21e549938a490e1a3d1c5e38a710f2a2f64534932714924c84386808f00d64c7c5d1857b0afe13d44a8874b041234d298fc313263e315c1b64bd9978e2f645385327978e29c43958a6917b320a45ec5325876e0d6a991c485093e171c528532184821c345e38a711d121c5298fc10d022a305c528531d8b6e16c42be847ca6370c545dd5319803e040a98bce5910154c5632187e8a61f1abc317930ea62717d43f04eb78cea159c3218eb6a6230ae415f842ca2b3143428386b4a11b0adc1844fd18cf2456272dc57b1e3538c6100823a978f2f1c51e872314c23f4472d8e31178e28f42008a590e5e292471692a714a217dc2f88675147229344078115134634348734e318eee42347188e5aa11b2f1c51e8fd18e5a29a272dca65178e28f472d80af015a3f443de4e5b94da2f1c51e840114b21b644fa809f00d226c4035874d0eea396c53487d7130225fc4c58c711852212c3f487eb1ef6344c64d81930c8e1a9c1e8908d085541ce18288629cb72f1c51e874d20e629047e8808b011a201420d80af015a396c3e05073843a0c5472ec3cf1cba2da272dc84d011602340478a590e9a4c2c78d8e5b065241cc3f58991185234646898a510cd616047625073876e0efc79e8a449fa31e0c3918a609cb74c343d28e5b109a1c34033801f09e6188c3a586291cf63f4272dc70d1bcd2f1e36c8a590e1a02bc05680a9011a022c034808f00d6396c3bb907314d21f043de882b0e9a1dd45368bc714820dd4144930904ba43b4985930f9e361f4c986c5890b0e2542985c633199a4c0a5e3c401178e265c5b45309815a02a41458201051141ce72d8777100a1f548398a64a60719c46895291889212aa839c0af015a1f043de87571059396e72d8ed914d1396e200880b080202b4054808d134626944698d0d1ce641cc5e38a4106ea0a2c144822704ba4c0c5288e5b252229325e3c8d3118e213405680a9062a4064984930b048229345288285178e3bfa839c8d308022964046808b011e19ac33a867114a23c6c9869191062a4c241b5907314994c362c0884d1d894c2e05680a9062a40645dd824114720de41444e5b9cb628e47b18bbaa52334342b392910b814c0e36c8a591c5a4c0c52693091482370c616882b0bde29b451c86431bd14c2646988c7015a02a418a901904820a14144821306f2389c51c53079a1a01c2982c1e5191625243595303909a01ac91285790bce3bfc23e84410bbe39843f05301818e1f4a97fc18d084d216642c8308a5fb0c9c3e952fb879e376a690cd2106114be600e8178a5ef19ac5c041bb901a06ec2e252f59cd224b2326c3d30c9a1fb222ec64b08ba164a979d2c31a25054e05580a900ce05540a980c302114bc612090189b47368c52e4bd9815e02b45ec52efa4d61192976c5870fa532366738c2919192ef62c48bbca5d708bc1af52e988061dec40552e79a264b964d189a11d9631c46748592a5c7333c01a52e18c72448a762c70d0c4a1f4c1938ec4a5bf034476292dd865a254296dc3bf0fd54b663e88585020a0d7a96bc3d108494b56193835ea56310045dd527d89e6188a93ac0e3147144fe38f8a689fb711342554ec3889a12c2707c2b9084937fe1f98fb29be302bc054847709a5363e0bb83b29ae30f1419e470d94ca1c3453486cd0d8e37c26b4c18917d344fc2ad47a39232156a386c70d25611c3e335866d24e91c3636c87a300d61c3c2f88a4925661c843868a608e1f1b643d180af015201ac93e870d14c21c8452485eb17d11c3636c87a3015a02a436686d11ae21c3c3868d69147a3f6c3ec82889ae302bc056806900d638c46c74be99bfe1134269410b8bee17c408547a38f9a21346b88a4d0b5a1f6c05780ad011a023c4148be914ba1b1436386eb0f452fa63ed8a59105229c441587cd109a35c452685b11c1e2fa475992d49c1f01ac3e6884d1ae229342d684470db211f43ed8a59105229c441585b1015e02b40468069011e3b0c70792d512a21b543ba87a38f461ef296aca6d011a022c04780f301f228e48c881e5079e2da42008ec7805e109a707c7cd015e02b4045808f0e9a1ef4532873b0daa254406280c30c521a842ee4d718fb621343e680af0152023c035858d1c1e297493e882b105213645368a7114b229243218d711d8e29847028a5114ca1b5436989510956177c08f8e2514714b260f28e8aa4fb111c2404d718f9a0234045808f00d619ac93e8a5114b2176c2ee86711ae2113478d84f70c4a1b5406589509ae31f346b852c582ee18a295dc25d05094ace223847ca56329943638a5ca55b111c6954fdb80d2370c11e8fdaa50724e44688bbaa0a715bc82982e69afb4a0c6be8a709bbf033c5e64d77a50629c46be87d50b724ac4956837d015602a404592b31aee03fc195812b029935de2dc92b31aee377a959ca6d14b21f5c4bf8ce700ce01ac526866925654ade06b8e14a567)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x36c41ae8377147207944fe85950b261ad43578427060a0c1c0708503170a06fa6d8c56517a629326d5c70d00ce0d641af83771ebe04125abca59096e4c5452645558aaa023c046808b232212dc5268a590c863b2c5304555811e02340459191096e293452c86430aaa29864cb8a108aab12dc5268a590c86231c2aa8a511b9e1154047808d011646440368a5d0e1a0f3c18a8e7e930f162c3e94555811e0234045919100d212dc5268a590c861c342aa8e6b1ae5155646988c70aaa29a4047808d0116464425b806d14ba02ac0548a390bde0c540a98379147a0f3c19d833d0426035c0a6810d06da3b6c1238a7114c238b474491288aab023c046808b2322296425b8a4d0c861f5c4c08c71142101a625b8a4d14b2190c0348e1914d101ae3218e1880d30c4c25b8a4d14b2190c046808b011e01ac00e801f018e0cbc066832b148a46441e287f1132e231c0348d6b147101a60368a5d0e1a02ac0548069029605341bc85f704722fd2035c06b14b212dc5268643064e29143f48991185244fc51c8d1b06ee1f8441485ef14e234bc528406b9be2296425b8a4d0c8601b452e870d011a022c04791911b5601ac51c80e30dea1154860870d1be236ac0368a5d147a01ac51c84b7149a023c046808b23221bd41898d6b078a2914196895104b211ac2208a490e320d9e3948a6080d7023c046808b232212dc5268a590c8628444cb8ecb118e12dc03381091be236ac047808d0116464451e8313149a2964321806b0fca19a40368a5d0e1a02ac0548b57079e28444c390d306760cf410a80dd06ce05342f78a511b621bd21b3c9991ce629644fa809f011626c4086813f02560d9c1fe83ff07ea29141968951085e20cc4188b5b10ae155435587d114b20234045808f0cd619bc2ed8f1b0892188a5abc067021202ac054808b16ad37c6047808d011631048c88313096e293452c83cf16d2265c4638df106f24aac51c4df1862602b40548f3505152d5e0a98df90295167e144930904b912de0368a5d0b3e29a44268df126623bfc52884b714c23b94524848b1cb616d4238808f011a022c62091910e1a02b405487d31d4e254412e832f050a29141098bff16ae2da2753c06d14ba02b4054822904160a1272dca59011e02340458c412322396c7e38e85a5a224b26f8c59f14d24cc499b8c410e1a019c081857f2601361e1e78cd788022fe46894c4180da297405680a91b0d167e046808b011e167c94d9190930731c45b448438cf2335a30bc0ff06e60d722cfc06d14ba12dc5308ea90c2e1c34421859f1bcd210e0368a5d266208d438686f48c2f01b452e847126621c345a4806d14ba11c42be86170b6a16b400f84b714c2019c74281028c2f01b452e847126621c3437a8ea7187a18b450844b7a66201b452e87e50e1a37c425b92651306007c238857d1a7a46ec62086170fa60cc43c5884310353106534808f011a022c0368a5d1a7a464438686f5042616d406b8c40a3772134912933a930712dc6f8870d011e260c2548e890e25260e9988df124ca25448dd870d0b72260c96e928914d14b769808efea51337c49448a48a4cb01b452e80ad015208a493251bb8e1a023c2bf857912a239862548b50896f37c45388e610aca396c2bc84b69cc329c499c808f011a022c998933f232246ec6f892df132e4b746508e611cad4b7e047808d01162da48c852dd803e1c344cb8991194230a440487770e26129499d8e56a3774b7c8dd8a45065e4b728ddca59011a022c047933d080e26448b88c291e36332c406898323754cfe0368a5d172211c469e4d87846a361a99ec3c50fd54cee0368a5d011e213499d85b508e225442548f5ca67701b452e8067267617d42d48d3d02054cee03387e1185a0de408153398e1a1f4a99bc5f51d6512de52c8a510cea29243f489971332343473984b69be34cc40368a5d0e1a0234045808f1dca11dc6f88a690dea34f424c8213045246444a887d70afe26044628bff148a4cd619787d299b333645305331947a4cc4943ca6100da4a1a730c84d14b219ac33a8a511dfe179c3f08e6117f54cce2009018a66301b452e87270e5229a47728a48a65f082c12c4d3b84161f4a2dec5bd1bb92f1e100825880db2f1c538806d105234ea759c3790fc1390e1bb87e09a7734ec5e38e4314e137e62f7812a9b23080c11d48e591ca0f626bbc5f30b612996150874480db29a45328a39178e29c436c8a590e1a027c4d8871f0e5637e43968a61149229b451e8eb31b223ba469a849f0932094c52889e90fae35dc05889810be630bc6388a4d0c861fcc9178a111b82373c1e9806ca65b03fc1af4c278b02309a994c10d1b6b0fd46da532786e617cc07f8f9aa6471c3489f87d29cb72964046808b011e190c3198e5b14994c861fa9196a63f1244908513f94b207941938a45077e0fd476387ea85bb109c21682dd061129965e38a711c862f1c5388a65105234ee5e38a710db202bc05687c10f0a34ea532ca65227e2982387ca510ace121452c808d0116023c52884b10b82112c224870e97b316142c1895094cb29945ec932714922f1c538812d0db23a2498f4a65978e29c47448bd9264e29245328a4126422f1c53886d90e1a02bc054806b0e26126424084d926521c34389849917221c545268e2d14a2159c096808d04b2045400e82012646) (ReplayFast.packedGroup 6 0x1a3c558504b97324b6a823c253050d407e16783aca00f4b6c7f3cb991a253f8663892da8a6730a4479880d1012182c17585331acd3f1e18e8aa89f7f144c27b4fa18cda1aaa7ccd0510fd13d7e565821d15213cd60e784149dcb18ac311819b02f13aee03986689d4f032c0bc4ea194ea4c845544e5b80ce005c7df4e2d956e2c7425d8a849bcf3dbc577863916190fb61f6862b0c46066c28e86689a8307946a08d7290c3038c4304dd783460fc26e4c785167537162b38e090f96124424788d717ad36ae34b879b1035369618a811501c607945dd8d9d026135f65528ae70fc62a2a5d2cba5177535ee03380190036005c4c6448189aa135c28b84809af344545454cd985e20a2265fc45509a931069558a72982b1c8c54b4bd980a20a225cfc2fd00d92e469558a7c80db019c0364b578f8a411a483c567120d056e199815a94e315e496c4a6d862a3722332c067032e01e2330c66100ea1992534c56f203d29763e390d693e300ac4f84a59807e488a0adc80502b5294618b91f2949b44e48944a498f9e3aea522c57d200d28f64ef909694731da48e949fd8872412a4d8c43d20b925462a78fe08e1b1e3c8eb46eb8da23f9a2ebc6d524b9167e3ca8fa085670acc87b43678d9241ea0dfc2f52239054e2a2929082131bac95640af84062e7a056c0cb23dd02ae36691ec8153019c00c8017003625c204fc88b011f019c00b801b003228a2046c0f301a9022e0338cbe80db00647cc406995f22d0c4a38b0880cf01a4536808f011a022c0df919106ce29240368a5d0e1a0c544d88a6900ce1f5c4c08c2f118a27f4526809f0bda29445ab84551b9e18b472d808f011a022c0df919100da297410986ef1b89027e0df89b106fe28e4047808d0116464453487d71302231418a806d14ba1c3405680a901c6389c10986f50516115404f8a3c80cf26c4534806914da0d9c52480af0152135c033849f1afa2942033c9b100da29741b38a49182a02bc05484d908aa054c047808d011606fc8c88a690fae2604462846b09ae0c5405680ab00ce48542cf837f0bae053406b8109067e007410992ba8baf1c3408f85d712a23a9c3e94153811e023404581bf232229a452687d7130228f41be809f02a649d2520c88d125126c65228069811e023404581bf232201b452e8a590e1a01a41e7874d13621bcc52682130c86334c72549f588aa1be22cfc0ad015202342cf49b186ce29240368a5d0e1a3342426c8c51ba11c3e23b85b4813f2314617808f011a022c0df919114b227d404f89b10b2e166c3e486410c8a369419f4555880e402a0dfc1bf134634340368a5d06ce29243868a4114d229c4387846b172215543e98bd9045e396a2aaca4114d206fc4d18ecb0aa91c3e0368a5d06ce29247728a4d109a02bc05484d909a617ac3874a71837e268c7658367149238b42aaca510aaa29166bc8a6c948330e40dfca4114a20d9c524870d015e02a40df84d909a6173c24b8de6837f06fc5348a4114a20d9c524806d14ba115423b846b149a2e443eb8981185e2964386808d0116023c3e98f2b0aca35ec78d4a41837e29a45228a4114d929160df8a6900da297438689fd149a1f5c4c08c2f16ae11546e7862d1cb601b452e8a590dde200c1ef8a451a5e2e245384a418fae2604617855580d21d341b38a4900da297438686f119b211dc52641bf80da29741b38a49109a3b9452681bf14a2159c5208f45147231046bc822f14da15546eb8cd89483294452c8377147207940368a5d06ce29247728a4d109a1c346bc8a6d00d233643a68c2f0de6252c1178347148135e60368ea114b906fe0368a5d06ce292452c870d015e02a4046808b011e17ac3ed84d908d62e440df8f2b104a3c6c9818a70837f01b452e8367149202bc05485eb09b211ac5c8870d14da01a43a681bf0de527f60368a5d06ce292423b89fc99b301b452e8a590e1a01a4321874d179e373a620c06d14ba1c3472d4a4194b21c34046808b011e155498744b7879e392a1b3c4b70e1a01b452e8dab14d21bcc1098cd914da01a452c8d791346231c7af87e70c8629347258a4118823cd41b38a3c9ebf35e47af89a09af336ac53484b71af220a453880ad015e3b7c3de4f5f9b5629a466c8a6d18e235b45208c41147a1ca49434f359b5629a40368a5d096e1c34379822f188221345ab84b3011a023c238895101f23bfc762c4a904b21c62754c0d70b353a262008247203137166e2833a99b301b452e8ea119b229a273fc32d0fa5365e0ee8d96998333045164e5b896e1bca72bc5790fa537e633886330d5537c619d8343063603a2132c26506dd36c606c833e9b5701b452e8cd98e4a33626d1cd1b0bf52ec6254871896af01b452e89fd8e1a12dc378434f8b6a0d3c3e9455594b20234045808f0cd619b478d930d1d8912de0368da2837f08bc5d8406996ae265c6508e5700da29742aa84b714b22934321806916ae265c76589991ce6266c42581bf045e1c344fe8a5117632f643e949fd80da29742aa84b714b22934321806916ae265c7658d0d133239cc4cd884b037e08bc046808b011e159c2ca80d713fa0d6c1bb8a39022a07ec78d930d264527f60368a5d045e296438680ab01520234045808f06a21f4c9868f1b0cda07ec6ee8bb0837f310451e8a4d14b21c344fa809f136236ac1db87d30aca)) (q (ReplayFast.packedGroup 6 0x147477d8011281708c41b054099952501e2f49266a80b03fc4da5403823e178aa00c6c50e2941360ac904ca7ff127c38d53fda7ce1c4a9fdc82727454fe622f8ed4a7ef1b1404f53f58d8a4a1a9f9c3c5267a4fc68bc838ea7df17949434bc38f262f0a9f6c46b0d9242d28f7c5e523dd4fae2d98eeb02054fa62798742a7cf129402353e5803625e29efc3cf084d4f6e9ed93dea7c72e7c38c4e7d88aa39f29f0c4a50e394f7e0e9854f05fe4f7600b801b12f54f6e2a781d305fe00629ecc5850b0625ea9ebc7990f2e396a9eac78d0f1e396a166c7c10f720b34188489f913e216a9e9c4f326194f4625284a7002e011a9e7c01b002e0064011510598fe0e3c3169104a2670efc8cb913311d54f363168ca90b614f2e3cd8822a7931b443678042a78f31c47a7532598e24c943f653c58a7e12a29e1c22f06b94f0602b85f902a14efe80185830bc54ef63c4830d0f794eee105820505094ee6195832912f54ede2b38e08a7671d1c3a1820f05451fee3fd93b2a76b03ec1ad53b386b603ec5fb4e418cea190c61e87ed0fae25fc4c48c291ce6390466553b18c72184a9d7c5690c5e38529d6ceff244a068c28f80789143228431251198af6358c450c62302de13ac03c4389879e0054212833b1b5e098412788a104450ae620087070d7e0e220c6c3cf11da265c4d192bd084e2da46b682b9226e063488c53ab91a621c435f8bd6a7531f343a58a01037d4e9e2c3858912e14e962f38e9c9f030f847c053a3995e4e6c9ce53a18be226729cec7ff0ffa19740084389879e0c5440589a31342269c46388d318e2212c1b4836b1ada2da46d7833d004a064428683888b3b101c2bc857b0b3a2c241df880515fa2bfc806880d134244ce6388c228b3b15e4402857b19522c1c3e89133274216742d0915515fe403440689a71096302c557835b10564e729d0d1330af232a43f08b06a733089c1ac51338af232a45839133155e0ddc53e9399254d4e7e400939d8ffa4e6e3b68010a73315e46548b070af62bf42ce87d910022bfc1db937f9192424498151338af220142bd8ca9160e0ee4415937f22aa2bfc806913311914dfe2bc8ca90fb62c1a840c71521021c629bec22f0ded32a62bc937d16061f34654937f0e290a7614e8018a72f1f4411583e506bd4e564bf8b7320313fa69ca83e507ce3fa29cac7d106be4e442d18c7910054e4e1d981cb02f54e463e8810106bd4e3e401938d87c64e2e1f08078a71320043fe83e318f13fa63e6807918f23fa29c3c71f16054e164139381195e4e0e1f08efaa703209c8f24e3f86b238fc1af537f8f062c12654c57926fa2c0c2bf857d00461f341008253152e1cb43988b0119522b629bec5790afe15f401187cd0e4a1c9c38f8ad9152e2c049bdc2291951359e4058c9b1acd383e15f8e0e856b0aec15a4243863e090c93d537982f601e40e583e1052a0eb29bbc3a725594dd63c38789002d4dce0798d76a04b409454e8727164d409638f9024a6e32cb43968aa4a4432c843178b1480cf019c910523980ce48e292cc06724b148ce0339232a3cb019c8f2524780ce491a008c067002131e60338c789f6b019c7da4f8380ce3e0a696c0671a59320e0338c829e2b019c78a4f9d80ce3e727c2c0671f093d060338f409e43019c7904f1d80ce3c7200cc0670031005e03380168037019c00d500380ce400a77dc0671df5336e0338cda9ccf019c7334dd380ce374a766c0671d9932be0338cae97ef019c5fb4b9580ce2e525f9c06717e52e4e0338b9280a7019c029405580ce01525f6c06717d901e60338078971f019c5c74b6f80ce2dba4e6c06713992de61d983ad03962de2836c56720d94dbe2b5856d16bd4db658b82e716854dae033806d002e006c00c80470e354da63c58d350e26127404553678eae1d1a9b2c0670cae194c03c53638fa215f42bf835d044e010a9b0c0ff033e068491587d10b614d4607f9350a6bf0b3c11e535d80ce00443ff935b85a20d7a8b1c0670036458a77cc0670d261a5477c53598f9a147c29085b4a48b019c11a8c850dea147c92253578bb23f629aac24716394d4e61c82e6a4af019c92b5351a4560d749a7c2cf269b069c1f7534ba33a00bc96d4e458d5639145f4534980ce2dbc3a253478bb6178c2f68124a2e7019c00d9172a68b15249a1c5810c56309c311934183363a9a99fd33b0bba15e42c28104a677030c092533988220eb417c88229f0f074c7c353318f9e1c647e082fd04b14c8e3298628a61f19d4717530d8e921d0c17c82a2a6131c9c54852df80ce006400b801b12ad4aee3a192bb0e8d4b761fa8bd690eb21d443e52d980ce1e1478e8747103a4aee36a92ad85ee0a8a94ac0670cb2196c0088f82a3bf019c8ef87fca52306941ad528980ce1d9c7918d2ca50f019c23b914b0de21bd4775852105a201e28d7c7cf0f9a07448d752758a8a112427a5265804213bc152525d865e0cb44ba52238f42208a753c1c91d4d485631c87e8a3e705bc1d951ef8936176a450c8a1113547b6309860b03724a528e9c791103546ee0918090a27f3b2c6e75129839e035288ec6430cea38142b389a3134226947658d0d18e239cc6e78dc10b821fa43f68a2d08c2063c248875117d143de29e916ea1af101c18e8370a18304740485097810e2aa283dcfe70fd141762b38569155e) (q (ReplayFast.packedGroup 6 0x2d52ad7c04700861782acfc8292b3d56b659195abaa9a2b225f0c3e117c156a6196829507694ede5698ae7166a2c245918af9091619d418e93b6ab4f1a34348801aab4b2b9c55295a38e5e2cb2a46d48d163d56865948ae30e5e2a82acfc6930d2a20743c9801aab3b1a4cac6801aab37268c68954e79772539a6c5cd8b14f556661fa8acaab2f190caa6538b900611b49c5559392fe339cac98ae2ab2b495c1d6559395ea2cc458295918ace35baac7c5410a9e1efa037c58721e601bca88801aab1b20a4786558b960a29b454355899e063c7aac3c3a90e9139ee73d8748ab0b20a45d04ec98f9e18847644f3d865a3cf2ac1c1a301a956061d08748aadf0cb4ab7557f8d2a0cbc0bb92c7258955f61288300aaf7188c312851102de01e2abcc175076955de1f08802aaeb1b4473f55738a96153c38e545f865a1b44a2f82570031483e9078b2eaae32a9c3948ae8aadf0a841da556d88f25262a2fd45f003153460ba94d0aad71e14a14556995962a443918acc9f9b026c7e655678af653b42d85565a87e2cb2ab1c57b29da506c495956181325152a25d44b15e9557eaa189a6aabb2c9c54f8a15156d556e78b8c7eaab31c8c54a5557aa262bcaaaad5211611544ea898b34aaa70d7c1ac83770209554663f954f932e234caa5554d9fce31fa6adcd5b18fd552e1238c30aa931fb41df8d6d1551551e1df83cf155155163358d12aa87212caa0cacf16762c7c8ce8a86aa7f0fec560553d8196010a62dc58118b554ee5698ac90c862b0aa9cc3fb159950cea198b40aa6f30a4a9ad4d91679444e8898afaa9872daca618ac880df13c40375533959219d4562428180aa0dfc1405531960637745424ff99ff22c12171c39305c60e3aa97cac52a4238eaa96c01702da54aea838078aa53306c4df552786fa052a7f1cac507ea3f8aa92caf315d635bc56b5523974e295aa90caff0c862baaa8fc89f0441547604786eb1451546e2b39519863a38baa8bc0c3008554561c08a18aa27190c58e55118e860be43a4550f9342344aa86c33d1569542e1128210aa1307ac67955078f3a0a4c3a2550582e60242a81cb2d2a031c7c59a54ff904653ec31154fda67a2acaa7dc549125553e6162835ea9ef42bc1c654f5878a0e4aa79c5df01863c0aa78c6d5053a1d12a77c6d5052e1d22a74c16902e653a403c54ed8c46538c31454eb8f063842a74d0eb0121539ea2a835ea9cb2c2459a8d6f15cd3f1e18a8fc6a9b32c1458f94d91995538e0e69454a9c3536440641c382aa28740e18150a9bf0fec56554dda21a11f428e8622a9b70fec56954d987f62b3aa6bc01702f153565698b23157a2d1454554d39d422acaa68c01912f1533e17b82f105a952ae22384430b0e1d24a2d8b55074e18ac0e994aaa99b0a643a454cb8cea2c7aa64c41b2947074ca5154c78fa65316197832d1e0552a63e786d529515266193949892a30084a4d895103a6006aa61cdb71589530604392dea2f30efc8bc8e3aa97f186440c8742a97b2b4471d8abaa937161ca4d54bb8fa63f241958090a937007c279949aa9732c9457d8abf1a822a32a5bcaf90ace2c22a5ac32906563c0aa59c1a5034e0d7aa58cac5022a29daa57c2ff103552b6760862aa957153c00d5179a2f20e32a54c0d50121529e59a8b3f0e4e2a92a4ecc7f1595120e28e84830af64434a4e847ca94b2c7c33a8b04a8d7006c00c946aa94702640e5892b0c5552860088ebca93f34fc3f6549d803e526e315819b039605e2a4cd25706bd3eb62c48fad002d525e0e580910b121892a4ac2ff20124aeaa39cbbd28e6524e5de9491a8fa188a962c0170a8e0e262c492c4804b00941c4548f9dfe179c06185de9c8f0cac723548d8c862bd2a45c31727e552262f185db0bde02b2a43c511088611ea7f1cfe3152d52165688abb062e0e3a670cce1136d520e3948a90a1ff0c5c87f5481810e2b5260ecc1d138551fe04d8414a8fb24ac2218094a8f73d7c55454798af6189ca2a85b0a8c351846895477888212a2a3ac37306b551ce2c38978a8e31a4c311946f8b0e162404a546d803651ae00b8978a8ab0314a2a54698b0e1624049546795a62af450a8aa487df01d403b83eea8cb0f3c55a54638ba212a2a30d0912339517e14d8210a8bb10442098018a8b70bfc17b8744a8b3203459e545783a6072c3135455832e05e2153c073054d514e0438ad2a8a30c5c677544f9a761c72a26cb1d159a2adc5a28a84a6ab4d5454d544b8ace2c12a24cac50ace2b0aa17d42f15e1511e4d1880ca88b190c2c9539986ea4e62a21c37506b151065968b35287f1c8c552543d96862c2433a8b22a86350c4580543b963a19d458154398da21f4aa1bcef3165150d65858b2502c62beaa19cb070cea2c82a18c675163550be3218b1aa85b0f8c03c51f58992145c23d4f379952452a206d1f510de103479b542b96be0da2a14c07909d63c72a13c3270e8a1d646e991f3a4ae47caa12c2fb0835508e0e480cb0255508632b8efea4fb161c93e541f8f9a1b142ef85dd0a963f6a9eec01927b950761f2876f0ffd215619388548b7b24b446885bca83715ec856892b0c51453e2da80d7229d50663c387891cb5505e6e785930ad22bf2823c227208d50563e983290656011aa09c7cf06b9504636687951985503e1148bf4a81b17a4a0280ff0b62) (ReplayFast.packedGroup 6 0x265c4699701aa962ccab7fc413012258ae2c4962aadfb1dac66d816f2c0d5ad636395e4a5b31e143aa92d92d6a1ee2b7dcaf32a265902a6bc1c1032a535ab7cc23726ca578ab7bc5130c5556de56195b720155bd600c93e49b172bccadb8d8aade746441e292deaddb1e143aa96ecade331ccaa456ef9ac64a3c0e59454addb1b1ca2d8745015e1bdaabfcb950ede47aa9f4cef90f2610449f4957f2dd70cbcaee55bf89e25b94adf8b6cad0b13c4b4256e985ee4d9c30c9028ad67209cb5956e78ae619dc5af56e59ba6579265dc3bf18e2236c96d838d0e9a32eab71c019003625a2b70d381172a1dbc1f08baaadaf5b5c56f55dd8c365772b6fc01f09ed5b7675d95d2adb7523459d56d996462c24b628a8aad8f5b1c58256d7964e2bc4ac88b00adab2b345628ac1289235bab69c09901361e4420a8820ada3007c01084511d7936fea6b801b1b7d5b3e4c096cd98e25b2e59d96c9a91a527ab63cb1f150e5b160f289e0ad872b4c55e96c187720c5c8a756bf88223c8404956bda0464b6ca5356bb930231c496d898118e22da45545173802e45cc3968968ad7315ecb5bc62528aa16d2b56c01700365ab2b5ad6b30d26158a96cc07500ee4b62b59c785103501be36984f300dd5ac65ff94d2ad5f1f4c76ec7cd02ee3b746c755f180e657c2b56d6a5131958fe57396052c7d5aae357969aad531a3c40d52d9a5b201e2502c58714095a9e584955518fe2b12b52cc7f12ad5a8e209945d0036005c4c756a1ac7e2b9ab4fcaff1612465c562569d823e010a96cc4eb25b15a6e63f8ac8a6ef205c9bb862a9aef03f46bb569785325a5c5bf897a93e303744f8569996de196c4e68800ad2f0a646c756958cb24e343ff569382ee0252b48c57b2d1f17cc2d6568d8cb21ff26bbc57b1aed5a2e275938cad132dbc401568787f60ee418b8e9ea52b4a548ef568594024462b41c06711415a061508210acff191c3f454b5833a067c1ad4f2f9e5e52d2b3eca7718fe2a2ab3dc7bf22de1d1ab3cc56d01cd59de2f99266ac7b1d64b1e567580120c8c0fa838d07270e4c1fc8160ace7374cb235671865a0ecab37c2f7075d371e3118dc70c4d59b646b836eacd70a441d656698caa32bc81487fd17ee3b340cc941b251d47f600d91fca66b374c3c490089c17382c99a56678712263ab32c3e1053253343e783b2acc70794073566182ae43fab2fc3b9084959765628317155d596e56483171565596656c867515b9595e52b8688acab029c05186b4a7d33c842bd93e912fa1d6c6e984f326ca486ab29c48b1fe959461b98a88ac9f191c3a787e8ac6b1ddc6ae55e18eb658d2838c6790cf60f2483888572bc2202ab26c3db04620c9c1ac43c78ea20f1c3f5564ba5b62b3ab24c09509ed591e36a95e52c8e00629e9c0210da64f4ab23c78929e15916112829705a9590e36984f31401590663f8accac7f31fc560563d89d6175ab1dc4eb034a01e2af4c98f0c862612894c32f2bd244a400b56398da613ccaf2923b2b8d4a469488078ac6f05bc31551f3864e47cc03c563587b60c3c14c823105a958ce7fd86ab170a14a4358c9190d6158c66f48a88ac5f0c5443853e99e4225f436993e8ac5b16040bb832f2bd231f41da8691053e005a790c6d5065a3c82b15c32f2bd10e5e201839683b701945c2891d16b6156c0ed46b196b6156c0ee86b0a2334d9488c55ef8da613ccaf756298eb213ac2b084730ca6148ab13c0a3014a10aab12c01722e535a63168b950b2a1abc35582ab1ad158762b08522a85b58747c0942cac4700444015071879241c2b10c9170ab5587e92b83272c3b0ebc1d6816f2c2d586e3a883d10fd528163698a04ac3319e433d8b5b170a19241e987ecac2f0a6403c52ff9316212c4c08c7107a64bfc3f65615972a2282b09c4eb0a454b5e18392d6a1c72e1447290e316b536461618d90872f19341cb48b5916a35fab08c0f9251d583eb078237172a3dd2b07c2cf0eba1b1c117801109d64c32b06c62b03363ed25a5c5f30af62d2a4d7d60726ca26baaf8c57b020257c28c5c19123153a7e46e89a3071a202c1468e9eac170f1418b838c83bf077c5c3560988022d02b03d3651ac55816afe8ae6ac031a543499600a2c7104c208801722c5580e27b8388ac03024c9f255ff82de0fc2afecad70c862b72962d2c5177957ee5558729151d458e208841322c5576eaed9470a2c702a48b1872722e557e634991d2abef0cb41da830102ea00626c7c32f1b1d57d666f8237172957cea528c8a999b333440555f1a6ca16d2ae9c32702ee574c5de55ef892e114aaf6d5170b6557ae2c386250c4605bc2738078abd305dc5de9205075e18ac9b281a70a2619a2af3c01722c548ee3c4923aa03f407c11c49bd8036396c4de55e589e21e1c3a143d587aa1fb2af1c5ad0b6a03fc2ff55e18ef6218aaefc653293157769029364abb713b404a55d989da006a75dc0771d75575e36486cb12f15756ae485e2aba718ac28992572ba3325c1d982f70549573e5318a2713c6063459d55cd859e0fc2ae5c97112fa1c9c4b155c98d921b2c02155c78b0e006c0ba862aab8b50c468955c3879e2aeaae0c67515d556fe0cd862aab7b101c903552780ae549aaddcb411ab62b42adccc712b6956de1238a94ab6b35b455c5595a9320c9c1619594ab670fd456955b18f0a)))) (q (q (ReplayFast.packedGroup 6 0x2f926e6c0c5032e0412601c62d0c0637346018b231436295c58d8aef15922c94ad6969b0d720efc1fd8d5b0a72265c4c8877b11b20c74344c38f10e206e42b386889b9b18b459a9641132e3b2cbd38af31b9a5df47168eef8bde3aca6e6c62d1b9a1f841bb97ac9b9b18b42f797ac98074edc2c0862d1dde17743f0810d18062b2c6e68f5f155137361ba977298074edc77787e10b021774086862d0c06373404397931ebe0de455f970b180537369db8eef0fc216042ed8ebb269a48e4b988f2f092e351426c85190cd20694a598dcd16b93bbe9db85eb2f564edc2f785eb0c5a3bbcbb3c6c32f625e2a777d3b70bd63bbc8e3d767165d3bbe9db85ef0c5a101c7778b2d293a471c5414eefa76e17ac77797bd8e422b9aaa7c1e5080e23b44a689a3119210ac64c86b51ef22dac1dd83bd05be15645c34eefaa9e3aec9a693b70fb217ac20397bd0b0218b41df8c7f132e264476588d917a60e3c0ab8eef1f9218ac0a984f30bc6545c021832b16b92f4e18987c917a60d6abded3b70bd65eee578872115ad5ed6bda89c314862b1456a8ad328922b2c33a911d2a92202466589970ef610147658d0d23f62e6cbd1ca590b814ede31693b7238b5ed4bd197b5238a5e729dbd3b70c5a5ed4bd187e106ee0de404353b78c5a5ed49db97a2af5f5ebc5a18a8d157e5ee618b92aaaf5f5edc18b8b912f5d5ede557979915794ede31693b6af4b4aac5464f5f8c065e4cbd28ad32a920f3c4cb8ecb118e12ec53b83791f8e3d7c19d57a5af26021c1bc86c30d72300c5a192071d9d5e4e561979306f25e92bdad7a915855ec6bd88ac315a629dcbd9d549199e12eabd8d7a52f6235e65a194db1af15ec618b92ab0e4229e2bd7cb09287a496c5454b91aa92265c438856717215ce67028ae6aa9f18b43ee954f0fb617bcb9c97ad959a2cd459b8b1d2a722a148e39640ae7318b43ee954f18ca1f6c2f785b90c065ce4bd5d76b15955ce6b9c8b2314362c94ad68a812d36356c18e8539132e1dec46992932cad5ce6b9c83750d861ae4bd28c03240e5ac65469115157d300e2038c031516445455e4c03880e3f1caa483bf132e26444cd88c710e230a446c884b0ada3de4405838d071e3a84b58877b22ba436460157a595f22bec53d8aad2a9200bc6055739ae7231145965739988a5ce454e579b95f22bec1fa8a7b2b6e32948ce554faf4e5eacbd397a52f362c8c54d954f2d355e6e04383772f354edebd497a72f3a4edc2fb91c4af57270c5218ac515862b545698acb2f422b22bd2d7a72f562c8c58d97a515dd5eaebd3979d2f524edc3f191c4af3b5e745a151c5a38a2c24a1e951baa362a2a8e2c4072a9a31fc33a899b238a29f29dbd7a92f4e0c749db8b2f22262ba4b9fc6b908be5dea9dbd7a72e7a2cb435c93b6ae7b5cf4390973eaf532be457d979915d55e8e4e18a432f462b12bd3cacd166a2cdca1d954caf4b2bfcb4d86b90ace413abd1cad515a62b2cbd0d11d1a315e6ebcb979b13d628bc5358b2d16862c24a1e86b929b65e7e18e8dc4af375e6cbcecb2f222631fc35c904eaf375d2cbccc6752a995e5e57c8afb15d65d1c53d5737ae6e2b2abcac5210a321f0abc9c08715855e466348adf2f1f1ca454e578dae762b72bc5c72115553a6e57f8e9b15015e2671e9787803e1624b8f862aaf0b3e74b468010af072ba4bc0c72f154d1b0e5658ab5165e2bc458d86c315055dfe8488c0aaefb021c566577ba2d2164abbcc62d20522b3abbbc5671a215dd656597738e462a42bb8c82b283a2e549cf539ba73620024f6c9ed20315dbe10c8c24aedb005c4b4576b8e422b02bb4c21d13b95d9e3908ae8aecb1604312862302a65222bb1c2fb04b95d865698af916865d7e5918a8b157a5d76a6d9114aeb7054c2f15705ae0a2a2abaccafb16163a6c546469f8d961a7ababc091012a024c6df575588be2ba2ba9c2c905960d7aba8c9972e9f234cb8e56e3802e5b8aba6cdcf199e5902ba5caff152e29f48ce9749994a552aba3c67528c1070e07f83770bea070aba2ce1d06dd59b66c981152cda24d2ba1c72f152d5d061008044ae7f50c4aa6573dabfa5964aa64d1189163442b9bcac515862b04564953b2e6d5cee3948a9aa2cf459c54b57318b025cc42ee5739aa9e5272b9bc6751c095cd600f8124ae67101c56157318bb6054c9a0572f95c61ca4550572d95ce1ca4552572b95ae1ca454a568d8ee25a329a0c623268218aa30ecb950c3a1d94a775729a4fa5414312572787ea44524f8c0e513e1482608b80dd2411413e8278996a7e30c741df92db07ea4fc286dd0db160d5c963b9822d0ded5c8e5648ac31552218453b572187ea2b3ab8fc54909ed321e6438802ae3b2cc4aa58aa0ae372dccb8ccb0517762a1ab8bcb1f03ca2a1a75ec0210d923af2b8acac9158a5b1453b57138132007c27681790c555c467ba86252e1f0b3c0cc8078984b109421382d9035a3092601cc0302c15c36b1184eb0e855c2e55a86b9156d58363e68b950c3a2802a3fc09928fd3ea63cd8fa8a68b15349a24ed1892e4d1a065c0cb1da218ac2898624a7a749f475d84f324fa58349e957098d7e1b044198a5923021702a96d4f12a5a024a866c65726ca3ed486682c30e895c1e2788a00a5bb0c7496e4bad89d62eb26e3c0750a42371ab82caf9161235d455e570398fe) (ReplayFast.packedGroup 6 0x31c4aa44dad8ae636b2923c22f248d21264248e3a974b2a1c0718ba48c135f7430457ab846a0dd4bcdd2472dab0a2c143830d04b956b63798e9f8426392a304c6c70eaa1bc437994870c112f5e1fd97aa820f041c5698b3515f22c242b38e9f168650f4a6d8d131346234c68685c1091e12445358a2f13d60c745eb4e7d9cfa373a74fc1071a2e2cea083c1072f365e4a083d7d3020e3a7c46f97e12b5a2b245628ad50cea536460696d4ab5b237c74f97d3020e5f84ad69537163d5f8636387550de21bcca438237045e4c32a9bc6432a6e5f8463f8997276e234c3aa954b190a2a5aa9bc6c72a6d5f863218c7f132e4edc7658755179e058abe9ce9f020e237cbe98ac9158a512456a8ac12fbf100468857d3810e5f4cbeec6c70eaa1bc43799487046608a498655ad95de2bac57d8ad707ea34442b295ac820f3a7c0839751933a20a46d1490d88aa058a083c90d1d3e237c08383bf1a2e2fac41487930f22207c3ee841506f2072c75e87cd0b12161c858809117ea08b418887c30e9a1da477a862d2ea21fc2bedc22f17e95f56a4397c5aa2202bc3a4579d86f21f7274fc8df2f8a5f54bed8e9f159254ec56a974b958a19d4a248d1325ca1b1c5674e9fafaa5f3c74f5747a89631fa74fc8df2f8a5f54bed97d12e8e2bfc5928567077e0fd4bce8da9063a1adc4698b1f0eaa3a7aba3d7d12a6e1b1c3aa86f10de63214235822f2e8e190c2b2858925ca25ec6978022ae8f1b1c9e987d327725d1cba555378c8654dabedd7cf2f862b0abead7c52faa5f66564953b158a2b54aa497d78cea3f9abead7c511be021cbe397aeafa74edca469548ab5b2bbc57597a90c5a56b2bd7d0912fa25ebcb98d65b2e615ebe32197d32f5e1b1c3aa87c50de2115476a5731877e275c50d8a5715665cc459257d38c864edcaa457d1950229f454697998c865e62848caef15d62bec5568a7b07f6302c8488ccaaf9f0ddc7a24ed59daa5522be6d47f10455f2e0d481c503d95f264cb899b118e212ca698d6b150d5f1e1bc8f44af870fd4be157c591be2fac4ce88290f261e442fb881f07e6041c5618ac9158a4b7c53b82a71b4a2aa2083c829103e0fcc46f87dd17d61e443c98d17082a07140e597c3020e0a9e414881f0fba2fac3c887931a2e370c12d97c50f9a1f442c48587012208bc5c982a704215f160e594a30c4a18ac28984f70d921f4c1a386f4820f0fac1df837b1d7a1f342c48587020e02441148b930de61bd40d4874d08aa18b43f88999186e15942c94ebd8c4a18ac28984f72f0e3af2be1caef15d629ec8cb97c1994a36a26d3c31d1b4d5efe469831d1e3221c41c686a50566093486b57b5877e1facbd8c99711a636a2bd5c3bf062e5d9a6d4c31d1b515e9e242855309a15e6e68b8b30ae875d0c56c575b953e2c9c3978ae0ae630fecbb355b795a62af4591972715f1512e4cd884b264150fe9908a7ca2134aac53b4d7d95c217dc54248df91be20a440f95f917d61e4c4ce925307e6345ca1b910915a62cd457c8b2d1612159c18e87cb11ae1c845dd954b1af9442646f8829103e57e45f58793133a494c3ee83f31a2e44241ba8b31286e5b244cb899111a63f8cadb856710de0c74bba510991be20a440f95f917d61e4c4ce92531a2e50dc88496c8a4a716042f589bd0396073cbad862aa2133f1c88451b3ad9244264cb944b10e1300e677979291bf300c8d991090b0233bc46f8b2313ae286c52b8aef15922c941fd83bf24a62accb2d80872ece0de45405253964a0dd454d954b24a62342677c581166a2cdcaab95392c825eb463885ef06ee3f1c88f48dfa366237c5698af9165a2d0ca6d8cef157a514c7afd11506f22a2a677c375287d237e88485812366300cb9888df0c8655244cb8ecb19de2afca4084bb06f22a32677c6432a92265c469858119de17740868f5f21062aa246fc8df15f55cc62c083772eca18942f580ad0bb94716bcd8ac2a21346cc601979322122c8c4eb8a1b14ae2c6c5778ac9164a2bfc35c83fb0ace4714559965b269b21c40c651c586ee5e9a884d34d2e62442432191c5010e5ed484b51c586f24712b98c37506ee4714a9d86432f3546ce60197312365369e0c688d31b4d5d9e0718d1f9a3e06328d9d1b3164a2c7458d86b92f565d9c3f057ab95de2bfc2b38ac92f4f5e7454057a5a9b22e64b64579d863a24e446892b0aecf46cc58d8b1d0bee4fce3908adca0e35e9455f4cef8c8617ac2f7976691bf2b0c4e58a4b141e2bc4556831707f618940ab8cef27e6236c46f874f0ea226844cd90711a255e4eaab97a6aefb159c831cd1320c62682884d77d15862bc45758aad062e0efc1fd86b91996268c4d0887111b61594884577d95aa2bec5979113157e0c5c32197379ada1ae482851b3980646cc59a8b372aae54e4b2089911852332cb988b02a367300cb9891b2ae1f37341ad835d07de5c3ab98c7e10bd65d928d9d1b3269b2b4c57c8b2d16862c24a1e86b90ace415682a8d12a367180c9a6953b2aaa50bc32186490c8e2bec33a83bf200e1d448d987e0ab5b18940ab8e2ca367272c5258857111e2becaaa86751a26268446d89a31a1a0fec8d985f72f2d46ceaaa96052a4a122c3e491b30b914d363f0934d238954dea4f93b7aa6e26429a6c5f7269a5e7456a534dae7a5cda716c64315f60fd418e8d19077e)) (q (ReplayFast.packedGroup 6 0x195c6bb533580e64cd2b5fc79d2d7d57be2c395eeabab1f34aea548f8afe523aa7ac31729e9526ea4d927ca7330ca49cc53ad85a64eb29b9c57f26e55e8e2bc91eea81316e4a04408d8afe0232991c57b26453d0636a8f40ab7b0e0cade57258d965c92a31c54b28c54f0e19493c2a4cb026c9324a398d8a28e29edc81927b54976193925c992b110c64a406785a6019ab88c11921cd414618b864320a238ea1fcc3f903ba49c2b78c0a3014a10b2880c0e50c8a4442354c1dd0d525e8a70bc67718c70774357482f81a220bc70b96b30eae318c4e18a43159a2b445618ac9158a51245548ad50fae19d44c0897f185e23146148ce70b82452488083190636332c2028a58a2031c7c56586c7221e1bc41098455067644046e7514988061dec4074c6381a220bc70b96b30eae180c7db808718c6452455b871f156a1b1c88786f1045208cc235847512ea2e542c49710a293180c3eb898112fe262c65088c511b630a44258d7f0426452488796f12d0f5a1c59b56f1a1b20ee418b83fb1a262dac8368c9b2c4e284c86256878e3e2cba8a4c6b72d0e2cdc35c86f3165d318e5778aeb18c62bea7dbc9e714562ccc57b8b21160e2aec5a094330ace0c5c1dc83fb1a26268c4d089a51a1a21c446d8e73128e1afc36094851ff61a948a290649c2f2b3c4178af51c2e2ae27a6c3090851385e45787d712fe30a4a6c8b05062e41b459e86b7286e209c69648af81a22ce2417c0d12f923d3431bce17025a034430188af2de22c8459189d71436295c58e8aff1566596c1df8fb70c6e41b44c086bf18e223146b6864d1afe0cf432582bd01ba452441756b58eaa5ad2b78d6f12fa61f5c1e18981166a23146bf82130e3e33e459657d3862e2ccc5838b3f0ace190c2ea8ed5132e115486d86b70d723a5459548af95ee2be44e58a4b15de2ab41df87d7062e3e244c08c71118a236c6b683c906760cf432382bd107e215c44a8879115e59d407480b505c53d360688f4d2f932b44569953b110e2aa27a6c0d115ea3d3458f57b9a0a255227a6cab916720f0c59d4e1781a2385c7a6953faf862be270bcad1158654eca248a771c2e2aa27a6d53f16422c8c559965b1e9a2a02a9fd7b92a7e5bc655d8abd0fae190cb78553f862e54fabdcca8915160f0c53a553fa5560ee48d68b3e98df31bc6b55115aa7e2b74555911514f15e2656e8aab181629e2bc1c6c70eba5d7e37897d50de55d66363875d2c1e1bca857c3fb16d642bc87f571d8fee3e3400854a195fe232453e521d96162b545469113063a48746d453d38a8a135a987c5eb1859237ebc18b2e81a3034446f8d3b905640a49299061105640a43ab87ff172a5dc492982cb0f761e243e182cf0fba1f6c1bd84cf050a097430e86d51a753c564158f9d0ece34b43fe86c9172a0b3c16586f923ea1f0a46fc0d11056237c78a906124a5369e58f94371f8e369c4e18a43159a2b0c5038ac515aa19d42008dc49e2b20ac3fe8f1510022fdc3b6858703321f743138ef506f25c7c04d853d0599494e32c865b172a2fdc3ff8f4b85962e926d3c7e3010d237e06897711056237c2c08c650fba3c541bd86590cb62e541878bf7174b1f0c7d2856291bf0344bb88fc711be369cade977117493af684894370c5a196c5ca8bf7061e1ffc3dd83b70eee3af45578ab314ea2afc2b3867519453af6bac880b1346231c438833d0ace038c53e4da795922b14a248ad5261e29da46fc0d12ee25acc46688250fb61f74497881f05fe0fcc7e384150396237c3e68d2d1d7a369c5d2caf515720ee45d28b049d7b0de42fb95a09a5b5a343b38d2c9b4f2b0c5648ac51552369453b4cef911e0582601cf4b15d5237eafc96b31e2a18ac75e86590cb65e2427b8bf700421144a508baa820f494c3ed40d181a233bc3ec810711be4f4c59d88df020e034467787d927a620a46d3837506ee5c7460153d38b024f4cba34c0398060342b8ed1c5159e3d7c58f8643150e550e63f802f233947168e28aee99df041c46f87db0bd6369cbf08b3b11be369c06881070fb617acbf09253159e0dd41bb8cef2e3a3d7e5928a8d240e2a9cba491969b4f3d7c06888df0c12550c3ec88291b4d550e46f8f5f0c12041c3ed85ef24a64424aa18ad32ebe2be2aa1d54315e9494e40d881f2bf21e4c9294f5f820e16042f585db092e237c3ed80d110525d1c6d3cda715a62be45918abd1686514ca6d8f5eae8f16042ee86c70eaa1f4c37980cd040a56ba6d3c0d1020e16042ee810d1b4e0de4a409097010e54ec7714da7a212550c56189cb1496283c55697331b4d44268848afa81a3034408388df1c525f8459d88df020e38a406897e1163e237c0838e2901a25f8456788df020e1f842f78e2901a25f84ba3971d80aa5eacb8e8ca52a815d1e46f81070fc217bc71480d12e4e5f8457a86432e635d1c546572790521f72068c10711be1f842f78e292fa6034430491092a865d7c5695543aa862b24b988a80aa87442432195492a86266a884cabf16862b5459297b915190346be981070fc217bc0688ad316462af4b938a8a81a3041c46f97d30fc217bc71497651f8e18b406897c91572442456457c99f8e0efcbe49548afbb35ac54040d18b021b1c9e987d317ea081419880d1019a31f42558c26afa72be456181070fc217bc53d8aef1c525d94990862d11d6) (q (ReplayFast.packedGroup 6 0x417455e86431f8e5ee231bc1ff155a18dcbb88e2d95de03447168af115ea1b1cbf087552d6a1bc437986a308ea11ac11782372f2e07440e3809100f20ddc2fb80ef029d38b657c83bf15f603443358aeb1a26268446d8c711346272c5778a4b0c06586c3f597a90792143442f8857116e223c1df88d315f60fec50789cb15de38b418e97bf0d4a0e346d681f921ad18de31b8af9104a4a5457a46379052370cbe197e52e5507fe0ff8b3320c62ce435c8b2b0d6e2b4457b8b070c6e19ac19986031f6e3be476a875d2a0e2e54b544ed596422b4476a8b3ea0cb2dcc67392b9203217041258a58a0c707fc57b8b21160e2b4431b860306663edc2b39051167e3be43c9882716723c4eb748bc29af342745974b91857249ea536d62f1345241e4d18fc710e118262b388f5127224544d095911a262ba221dcd6b150507fe31b866b0c062e443e287c70c12288c58e8af313be2c0c5668907077252fc59b95391a26338c4d189a11a1a236c4a385c1071e0e3421d91450d4a07fc83249078c122c0c579866b166a544c58e8acd13be1f146b689971e263b547658d0d0b8214a4483460994da1ae4199860915963c54bec8ad28d871d7488b80af0e89182653686b90f8a182478a8d3b286d18261999063010e1b0c8008d790c124edc59d85d5163d35e65968b2f285e5cf2361c3330d865ebc6bc506395862bac5778afb010e42441fd90011a222b5a76ac7c50666190caa48ed51e26265c0168ecb1a1a2d5c2e04a6da0c61a54349866b297e29b4a9d91b3158929b641486b90f8e1adc536958b2f7b1e4cbb582f120c25e463e08927924e1eeaac5c829002e006c00c89792fc625a2a5fc8290d6e3c54a1b878520521d5ca5f881c94db5d6cac58a6d1611562e1df958b1c922a0c9558b1a94db29b4545575ba3fa40bc9558d7aa0c71a5434986b90d6e2bd45788da71c933924bb54b918c6e2e445818af30ace2b34335975b20c62cdabadcb030d2a1a4c0548acd15e6159c58e9051166a2bccbb583f31b4a2a1478a97e72fca5d6a47bc8f712595df66ba8a8caef337745464da7802e006c6d3576b90521e4c40e54a1a9062b02800c5f700a2400435181d1038e3d4290ec58f0679409e00b801b003225da536c3b914d9369e00c898e9ad3392c19e8219204d2e4631b8b910cd60ccc6b48ac515a62b0c564882b1e2a2b2c90e94a114ee369cbb554a195922b0c562882b2ef2496a90ecad30d261a5496f8bc307e6369453b97e72ad1369e78a8d3b1b4d3af63638e498eaa516a6b4c6372fd22e4433583331ad2021c72497e716125df45a14e49862e0ccc6bc8f15010e20acade8d3b1d7a48744008d13076e268c4d388711096159ca504d799af22c8a6b4c6372fd22e443498695105235a478a899d0fba39242fb83792e5935a631b8b912fd235a4bf28e9b2fce5e42ba1d74316013a6ebde8b2c9ad320a434a86930cd6392418b83b91d3635a4bf5c5fb13393a6e57f93cf14fa2f0c1f990ee9ad30c5c414914d09665fac6b48b1b1506496c3169029165135a62b383b9062e5fb446188cb19ce30dc73985c12a461244bf8862d1d3640fc6b457f1a0525fbe3918aa0afdb0ee418b8d6b142a29cabf5c8290772562c81487570f0a2e5418787ba9c930c5c5918a8b1af60ee487787931c911efe16587beafd32e44bf48af89e2b20ac78a87daafd334ec57a57e790565e72bf2c5f713395f4e00f802106612e463f2833317222b14561953b2fb246ce564866b24b629dc4148acf23665f8c56551b39c0a2b043f19772972319ac18b8b91236654bc2b3887120a2268c6898b24aa5f1f94aaa954d161546ce18b866b0c062bec5258aeb15de272caa68d13200e0fec316850d0c92268c4d0887118e2236c2b2857328a2467c0ab88570c52223c2a3816103561a8a5c8d1b30d261a54be988290f0a20745c897e317225f942b3952f1602265c39088c715b228543f19166afcb0c5c4379051132247f45b482f12fbb1d343dd4b91862e1f9419997dd0ace55545c88afeafbb0efc18b886f20a2230cbee57d390521e1440e97c3082a0bc4be997e3a0c24b62be9caf10f761f0449387e32ab146ce18b91b2ae530b3c37c48afa4fa25f42c49728905f215c41880dd067918de0688b33115e2ce435c8ad1066620bcbe987e50c6d5f5607286450b2922be0688b21160e2bdc2b38ad120a2034419988af167d5f4e59f9783165522be30180d115a23edcb5988aeaf7f101cbdf5633807e58ca609c56918255c263e297089c8b00a47225767879e5d9aa84c0512a114de600e9378accb1d94b3254a98da652a2b54c757171150361b9940ca76315a49d853ad80ce4eb2663c7952d521b344e88cc710361a64045871d011e0bdc3a5945b0a2a49d2a15c36b0232045ca1550e3ac4e438ab19cba72c65304e0148c12a18b14e486241db974e076a354c0a30d5139165d38e44adf315ecb7c512982ee44a215cc03d057144de052913696af00fc5ab5179862e45e29bcd37902f9404e2489012acaf286cb2b55d1864e5742a27c6d1289d4d7603b935c99c719146715203864e480a866c6c7219956fe34995beada7209cb6957c98cb64792acac0772b29558e2d59562a92f074ca4b49518da62542a54c7cd295150362bc940ca66300849984fa18c5e3e829a1c68f26853cbe3e88f2e9aef) (ReplayFast.packedGroup 6 0x35b44c88c291b6e2cf2b17d58d105257e48c8959f8d2a104c40f559d918e2224acf83cf2b3a2a04ad6c3151ad5567e54580e32db1567676584bb02c611547248a86ab2f1aa43ea959703fd3e764128f9d2d1a4e32acbcaad15de55fc57d80711e2a2be41e788c715ea562e36387552b5955feac688292bf237146d38695103d54de430918f21cd076e0f291ab03b554be2e08491091e0c54200942aaa373b2c44488c710a152feb4a87fca8db104c9db53dba7364edcb7190d7a1ae0cbc0bb92c6a76f05d4ab792eca7371044a2e841300365db2976c0970d2a5bfc92dc4f32b8d435e3ce829f2d7e1b4c831c4f30e95371620896a293e727c472546a98faa07fc35486b1905655fc8f246a9a0c64bb48318dc520c6435c35489cf149e284caaa939b15d51aa683190d70d5227cc2b386b1163650c4a178d6d24b6265c5418ecb1a1a058cb6b85c108aa157c2fb848509a11ac62b385250d622c744eb8a1b14ae1ae48d953ab89e21e1c8af8bf101291ac62b386431ada265c4c88ecb23f630a435849f3a0c64eac86b46a9a0c64bb483189f30cd61aa46e25295865e3e1c9028dd701a91aa686b86a92aaa3992354d3ab0ace1aa494a8b1aa7572bcc57886b9079e2bbc5078a4b1396398c18a8d19080246cc5fc8649134615c42b988c71ad127ce83189f325db28fc4df8ab7155e2ab45598ab5157a5e8455f49f3a0c627cc6e2cb2d166a1ae46e28b4293e7418c86b89f325da273c5278a132aaa4e6e5818aff160235b435c899713223b2c4698c2909764d3618a840123663dec1b5880b193602f482252ed93e6418c86b85670d522c6ca189295a85e35046b68a83132e26647658d0d1ce6058cb6b85c10d5611542fb97a68d53159c3548b1d2aae35b44cb89911d9647ec6148c8d0d63058c5cd8ccb08be100c35846a98ace1ae435489d71436295c8d9528b901a20241f987771e4146ce18a840126991aa633a86430ace35b44cb899113323b2c68691fb185239cc63b8b9b22921aac35486ae93e7418c86b87d503fe2bcc57886b913e62bd28afc6d325d927ce5758aef0cea398c18a8d19080218b44d189f3177a49f4438874d2bd21594b23832d211d435e59b8b2f0d72435a888cafb164a190c585911114de28cc76588c7286a436e4f8833aa1af2bec5928643222642766b6962f132d418e3ea81ff2b1a20a4afc90630cd61a54ace91911af6005c0548da700324f3c4b483152bd23814bad97e5204d27ce4f98b68906b13c4b1b96e48d6319d432185671ada265c4cc8ecb1a1a39cc81f8163190245045d388350d6137165848b3515f227ac5178a6b287a100418a8dc4a12335ec00b80a91b4e006c00c91fd279e25a447389452f41423e04b81750c4a18ac2898fb11d7619a41d981a5225241ac27b8021054941ae27982a10121398e5758aef15f22bec7318d18a0c720a4ac6905d903e345ca2e841328d93a563638c8499d3190c6178c7119d2058a282c723154507fe2828ad103fe2c1c5a0943316662bdc2b390131a26268c4698d0d0b82123c1fd8b3314ce279c18e942a969308d4bcd41ff8a0a07fc55d8b33160e3a5435c8b2b16725d6459986b916561adc5908ad115ee2cfc3218c7f132e3b2c46981632e0211545a48aa29d2b14140ff8abb1d2a3f2c59f504f83ca36a46ce89e09f97209ca0e8b951f6f4e6c5c44e958a0a2bdc5688b210c8631fc4cb831d21b539263638e949c5b1d1431bc0af0de518262fb8a828a0b07fc30487c50c6e2adc5818af3163a2b34068866b2ee2544c59a979318fe20a4ba689971332266c6e18ecb1a1a39cc4258a9f07ea37042e086ab25ae2d4c28285291c8918de0ff86370c1207fc71646c18d821afc35c87c5077e190c3f6899713323b2c6868e7302c632046e095912282439c35580b30a0a41aa716c0d10cd639247db97711c5a3f2ca978b089f971ae47e587c70f8a1adc8278c8520ba2c948478a9aa0bb56f4a9b89eb14d628bc5a18d1320264eac4d1504f8e9a1d5459d900716793f2e5968b2f2b2e2c6a7dbcaad209e3c54b854e4981a219ac3498695297e3edc4148dc30d6e3f2c82e8b051c924f3a82ec8291a361f1435b905d1c92378c543505d9bc640ba7e5c6b90f8e1adca1b8b2d153a56643c2954b197623427dbc6b72e162ae472491908c13034433581ff0c122bcc5818acd0ace3edc82a8b369f6f2bcc58e8acd01a219ac5818ab706462cd44129295166118260ff86090c6f2aa45628ac31592290c4e1944901a219acbb88ad32a7637b453b863715aa344c88e974b159518de349869510525ef496f460983fe182431b4bd39bc62a0a192cc2f18e224e46f98bd28647190c2b38c7f132e26647658d0d10e239cc64081631b824504218832506463fec357883103ca21cc073490783ca457a304c0d10cd63edc3049771157e2abc6898567120d1826827866b1f965f3cade860916122c8c5a1977715cd1826a97831d0c113f2e7e58b092a362d0a7e5d7d12a5e159c18e8fcaa09f2afc5598abd0c865eda7dbc0d10d261a544148fb72ee24644bb587932dd22ae27dbc0d11f6e5d4406888291b8619acbf2904f16122a9454585672516552a827c6930d2a20a46e188050cd6413cbb5959f002e00641fa8945006e239cbcf93cea09f4f6c20a82f12fba4b6c4cb904f11a6159c7f14fb79566))))) (q (q (q (ReplayFast.packedGroup 6 0x18ac27591f28e131f540ff84bb064e1c0cbb8962f212205dc1ba87e10da61f3492c93750836005c962961f2c560ebc3168d4500ce13ec2ae866b1faa0edc3de96812a5e5b54a09870900aa035c2598dc10a6e247c6739710aa5f1f3435b835704fa0354269810d0ace439c4968325166a5ce459652598faa07fc25d83270e065dc4b17909102ee0dd43f095e10f9a02640d59637242e599c2fd94432daa496406b84b30ac213341db804909f61d6427596130c5618b4335853715f6300c53d84011916221409945378ace54bc6858dc1007e14dc48f8c2f1d96339c4a589972ef2548ca98877b10c6245c2ad8a2d0fda2c8ab17c4bb0faa07fc193962f0b121f4aaaccaf32ab22bc2685c5671a155a065778afb15f2396468c552f9b82247c7658c29132e1fb4a9755e582ee106c00b92c5075e019caf2521782ee162419380992c6e599c1ab8d8f1f0e485ab33c1770b1203547ec9128ac6f03c408e80d4ac5f1f540ff84bb064e5dc43819090abeb0edc72c55d78f120a7ca13559783ca2a32848d15f275625ec049809121214ede86b801928ba4edaa4bcd9104760b3c6c75291975a01e2919c4eb24ad485e0bb8589064e2284b15862b073213ac948470981e204f406a47038faa07fc25d83270e061c24ac688292ea257e490b92330d921b2c9d380172bad4e9e34a96fe93eb1d344fa5233864e1f4ca6485871e464ddc03c84f7045e0064a59816f0d2a189a791c7691e45485e414899d22be39243c291f5242d38be3638327045e5a02384c7d503fe12ec38183271c5e4e9c91987090f9a1b24365959702ee560c902876b046e3aec1ed9497299e4b12acbc6cb0d9225ec4b9898d130a19d44c7958b8ace190c6f65583864e574c0bb8fd92ba20d4c06a4709864e53243848021045e2e4c03a94b307ba05bc8f98c970536106c04c84f728ad1c26a64870926ed5326039823717254dde92b807902de5742919d3a7097638bc3ea81ff0e06491cac580770e121f3436487e10bf64ddc23a8561046a48cc7ea95d3008d1c263b486f129921c24ac1558b864e495c92c835b046e3734ae847098ed21c229d3ce2f274e2bd2ac1c51108de1474b3353a79c5e4e9c59e54c98a2211bc28e838912f54e9e3ea81ff097625b43b48377248e38bc38187090d6e5f3c58f8567274e2cd4aab8d19064a26829d3c5670802346468889a12c0a0c9457347098ace1bc4288846f0a3a0e244c6870913094dde92c90018ed23e327cec9a31a1a3fe2717c7d503fe12ec38183270d8e5ad4724875524761bcc11782371c5e587c92b80792956106c7c380910b1203d48944e2f88ea13ac237851d0712263c4c2897b12ee25c42b397de92db0ddc4b64cff86ea49124b6c32724ae49641ad823701f601e2384d5e925ca3462381c3272f0a0f7c7ce86a90e061fd432d8b952bea554c2c481771b1e322414894c90df11c0e1ef8cdf18f21dc43b9816f23e63224901829b0836074c04c8ef48d531b1c3ae95f50de512ee25d8aaf0d525b94aaa8b091ada0f3c4cb88c72b162c12296c61f076112ee35487d503fe565c25d8ab70a5a3e7459886c721ae1c0c20980a90d261e6cb8384f110361d2c5f893a726ed1c0e86b804d276e02a2296cb1d166e3c546198b3489771aa43ea81ff09763c54296877707822c7c3aa96b50de648ec3a1874523fa0b0c0ba906b28521624197908f1f0e0744ac1452d8faa07fc35484bb1e2a1ddcacb870319fe58bc1e787090a5a19ac5f5470985be0bac17489ec8a5b0c5432187770ace14b44698d0d0b821c241b483f30f0320a440e452d900a1ddc4a68e170d56154c2968a271052485a296cba70d5614b44b6878099ff1ddcac6882917d657e434a8d7a8e07565c35485670e0633fc55f83cf062a37544cb8ecb118e058c725845504261bd435b887099ff190c2b3867518662ae436392e6986719d43218e648e071f540ff86a909763c543bb95970ace2af45a1943d16763e2c3638e490eaa5ad491d86f316aa1d0c3a28d7b08f627e48358589065e423c80083151c5e2a2a25dc4bb1346265c354870315661f540ff8d27164a3e745918cff16d1278690282a48e071f540ff8c332c5e1f540ff86a918663e74b1b84bb132e565c38196a90c8628443a689e10d8e5a8cb4a56bf86f61f72619c4bb13465afcacb84bb1346265cb728c32add337545a156e59e2a1aa2b1bd6370faa07fcb1796370976268cb5fcdb7157d58de35484bb1346265cacb87d503fe58dc381968d2d2927861e786f313c21bc2b1bcf1518673754a9749e188aa084c0b18c331c951c0e0f280e30ace04544f09537110a2dcc67385c70e0616fc7a3559da4a64792a97cb43287a38d27d4ce73145933fe3a68b1f0d8e435c7d4946d23f912ee6868ecb2b2e159c35487d503fe12eca978ab3157e3c544a38abd021a190c6db8dc125ca035c3e687cf0d921b2c67f8974aa5f12ecacb86a92b3a3b2c2b38c812a5d567646985672b3a275c50d8a5717222c92acececb02c6115472486432c6d12eeacb86a90faa07fc7ce962f2b3a5aa425d958d105257e4acf91fcad532a9441487290fba2b9cbf2837a89773b2cb1784bb02c61154b4a8e492d475f94b975695ab1a20a4afc959f205d5676ace968d90525e72a97cf151a1a234ca974b91862a2e448d9552f94d62d0ca1e952eac6f) (ReplayFast.packedGroup 6 0x25d60ed83551cf616048dc8105288225d43358f3b1e2a2a549798aac9e772a6c9798ab29e2b190c68989a118e235b455b8c45156925d61aa85ef0b025d942ed85dd1d76054c08f81212832010c31586d302de50a20edc82b22d104161aa810503b62bec59285eb185a3bbc632882b20e22d0a0edc1db1e2a0d5408285eb185a16047778c651c1620aca5f96a90cd61a343488edd065a006412887d3061a081c14280492e16344a0edcf1506aa04142f58c2d0966097c2c08eef2372319441596a903b625d4335868d0d223b74b16832f02ee005c1f982f7076620341db89a118e21fb432196e49dbb3c0c0928f3a92eb4bb4ad78bbd1f6225d20edcaf9166a27ac5458abd165a29ac51783150802546c877894d13460edc1e583cd12ea19ac8a4880f0ef2076a4bac5810bba4bb4ad781232c5a0cbc76e95e505ee363a082cf15020a174e8e38b36820b567478a83550b0225d41938c2d06ea3bbc3e985d31c163584118822726ee1b5c03a8451089a04141ad83b7167625c433596399fce4246b6d87ec92e31604a44862a8ba701542c083270fa63f248af96d52c725a54335868d0d22174c4b893f3131e42446d34971864e25c4054909182ee035414f9090a7e7344c4d089a518e239ccb4c93f316355a6632193150d561abc3a6855303ca4ef48175695864e457c2c08fc90fa648cc9d58093012226f2b1cc98d2c5a05dc9198c7d0d22022c6bd934d861a0a224bacf152b3a0d544ba8eef2699487618a83cf0802447c63888c5127248743f6534dad524d345798a85156e599c59a534d95ea5aa412f83550b725b6c59d934d2b7356e44d04975ab3a0d5477796a32f760d54777959d2d52097c2dc89750cd63a6c321934d134226946388e732d3125d6b5483550b0216e4bb2862d1f623a6c9a689a118e21fa43a696391ada46e492e96af12e946e619691b8a69b5ccc35c934d0e425a529a6ca75136e28dc4fd8d6d1e2e4d32b99ca832cce2ad2acec82b2b395cae48e855aae23190cada56958c86282c52389c715562b7ca8d929c9e2b0d5478a8eef2d2a2bec5928b4320e25b7661697ab0bd60152838d071157d5a561aa8eef1e2a1604b4a85eb185a5314a5f866b0d1a1a4468996a92dba0124b85c9a51ce6268463889a311121004b72970b0c865a62b85ca8b157a07940718136adbb5aa44d28e73134231c44d184012dca5b74b4cd6990d5d5b9653d8af9155a0f3c5fc56dd91a6231c3218a8b157a35ec18a9019061a389cb58c24104260a12a5fc5810bb61774976849b297d53162f58e491a0611aca6256a393be288c52f8af308022a1455b96a316695a561aa8eef00aa5eacb4a52178b02485ab4acf1506aa39ecb4a96a8a42f176c2ee8153242d39ee2c086c71c921d54a43923b1cf618ac31495a71a995aa657789d71436295c5918a8115661004b51c3152ecd5a660f28a751ada2a2ab4acf1515ea2ae459d9681950e599e18a92aaac7b10041b5563795922bbc5408ab3077235aab19d73314f62ab45a28ac2ac5f232453a5115a22a2b02b09cad5240e5ac457d55d786aa1604b6e9764aaff0a941d854bf815a3efe3158fbf0c4941c618a9070a95713542238480a887038c94c4f918cb62e5463c8f90a5db16042ed85dd0892485e056862a847f0b4411f519985a60fc28b4d699297d3d363fc938d09d60e22296c52d299911be23786f09c3f387c4054599a2d235ca29bc6230c5605bc33443558faa07fc29b859906a930569db92ed279d1666ac688292bf2567c9e743558a6e0d5458244bb846a510a1aac53716162c0c25d87d503fe5dc4aaa8b0906aa2c043848599182923c62008f7b1a262d6cb0c8b851336078c1e988f08b3310045818b010d722bac57f8a13149e273c193825f2bc2166498a907b132e264433d867911a630a4405877b10ce1bfc3e4936f24f51bfe76588710b260c8418f91988b331ae43a787510dfe268c4d08ecb18e226b43f6864d076e216c5ae80d71e9a1664438845b14b93d3646987c90ad620dc125927a8dff10044058c9b1ef6344c3bd961916b602244cd8b851182212c0f183d31e990d5629b87d503fe12ecbb883270d8e5ad472487550e12575ca6486f3279e05d437f80230b12485cb1b83552ccd1bfe23794ab2c3d14de29b8af50a6e1f540ff86ff2b1a20a4afc8703ab3e51aa37fc70309765dc429b8b3116762c7c37f83772a5e2cf44f18a632f4154be5978b2d2862562c541539b9052370a37fc567286e4e6c59d8643064a268459e8eb70dfe36da9cdcb1f1652159ca1b8b3b167a1d3c3a886430cea278c53183251c0a4474496894b229258cc2e05375864220da848c357076525de9078b368a6f1c0c3ea81ff09760c9cbb887090a6e435cabf88291a2e1e148af85672bf2207433586952736005c6bd91fd015257a47028ded12ee5f94b4a4709864e1b5415095d7284e1e1c00c8175076658f492b453789765dc438187d503fe0c9cb17909124663f343ea81ff09760c9c38197712c5e1c24848853726ea48cc0bb841b002e4b1490283af0a82019c92cc3110f7914de919866b02ee1f3419381ab2c6e3e1c0e991af076e495c76480d709f60e2431696810a6e159c6858dc10916247c6739530a46705dc3e68edd246618aa384d62f0f9a12ecbb887030faa07fc19395e1212205dc3848fcd053e)) (q (ReplayFast.packedGroup 6 0x64a2f823f13b1423e97e908eabff161c2c496389d6f05d41aa80910b123ada5f6d5fb01162fb438a4eb7820e4bf4312862b1f62144c27986692c7206941978e8922512e7e08386b12c563adc2c095c51a6e55d45cf4eb78d6258ac08380ab2d02026404d878d2bea027c38984a3012a5d041968f2104a608247ac83b502de0edc24294191e0e1d3466d91990fa6159459e96952122265c4c88ecb1a1a30a4aff96a32d32035c1ae83771d6e2bfc6c98a809d6f190c75b859308be2b62b51caeb1a322bbab4ccb290b2a165c22f9604ad2b50f45918b09260e1702b40c6b12c56041c5cf8021065a354ca1680190f0605d490283af076a080c104871909525a0403a81a71de95a061f88d6106ee4f8e09381ef03a935867a28d60973f1ac4b15810727c658e42c39681173e1124ae3862b0f1e05bc38a866905de148428c87bcad03188c31281752bf659be2248046a7c758ac5c393e30f06374c0478a2902de51a46274b9f8d623aec08387190e2601143c78b9f0b0e0a940ba92fd1f620ec25b1c4a316c558e602280470e3158ce00d801901dd571636786d101dd56065788b01163650c44ed8a1f156a4164ae24da595ea2c7c582840115723694543552f95e254bc58d551d862a2ad29f1d62b170e276400d8019008e4f8a731ce6315594f8e9f1951caaf31264998542d8e2a095c104957926d514b632c938d172a196c5b782990a5936de5758aef15f619d46db4be397c61f44a16876309d6200cac0862697c71f4cb0a8be30eca200a6dbcd0f1b6d57fe5788b01165e50c48e155fb8e322e7c38955f78a92151438955f58e2a153438c55ef8e4202a2aabc62b02ee0e94aab87d2abcb0de45ec502189164082aebc54509a1575619695f7075a0ed416595fea6af4b2c9ab841aab930b1c6c755b989ce148aad7ce891b1e0cb404955a78d921b2c04955578d921b2c04a4cdd865e3372634cc692aad56761468300aaaf555c56f439ba4ae0e6c03385150c4d555ebc78b26aa3720345cc87eaa98b5e04597545385960eca74dce9b1669506618882c105960eb29f9c2d104794fb6163919907654d5e17887c0a5e7008485a523b8eaa1b1c91d52eda04e02a43949624a59f48cc378851500f1494e0198426a4671bd416886f0a38b0c5494f5169ae5a2cd25c3c35502ea58acab7809086ab025c04c925a820f0d54068868f1052041a4bac0e30681076e4f18a2714c62e1a082c9db143e296c5c340ef808e010c2f140d181de03443358355020a5dc44ba81daa12f38746894d3badf62cd20edcd0903b6471484b8d3b1ebf3d7c56a4d3b83b634ec8e25097968634ee68989a311a6269473989a118e234ec8008f3b8c863cecb3e50019592552c54d4f3b83ca5aaa69dcad32a962a924bac1052ee20d5407780d10d221a343358c2d1dde0dd42f580551692174c689897518835b344d049759a26269c425897515de29ec57c9321158525d602a8b491a262684638963f12ea4fccb7d4975966a1c8459641dbaaae5eb2082c35501de0344346866b020a20ac69d8c6524a6160440087fd1bfa2fdc0cc862909ee007c010845106623caa082c1051dde514ca408087212e4bcc5484105a2125d84b548d131342269c638884b2a92190cb1940ef83b60d542f585810d621f84077832724720ddc3e981052956126c24b8537297e382c59d86d70cd61a4400c820712ea0edcb1c8b3c92eb0c9caa9816f1d1114de2c083270fa646e4023817724661a449ab801701aa0d4c744410586ee0c9c2f585810d8e1a7c36494bf2b121a343488177002e3a2492b8351200103be0ed83550bd61f84358810506f625d40778b3b163e2cf429b866b1a262684638971115e914de2f587e10d6216041f685dd0bb604ec24d849721e2158427b853681df1ac42f5858118821a3434880ef1cfe4fb47814e7f8d9639fa077c581065e05dc08f801701aa03bc66d8e891f6257341c4892b0df13a26b3783b29cf72cd455e8e89154931062ee85db023e125cae48e7f1e0525d61aa81db0bd61f84082837b0d621604a6291b912e219ac346869118823c0c4bb962d07e6510479d89750c86203454a92c31559310636984f32b4e1e249674975ac5a005c1f9829f101a57d46c749718b020fb42ee95ef2d39076e6208b3d0d6231044ba8355020a076c2c083270fa62cec73d916906aa160470583270fa61ac4bb292171d7625c436b8207041e35848f987d90a4214648e3c7c30f720bcc188497188a211344b84e7b967639ec8b4c66b1a2626947398b1f15ea190c78ad7170d5d39ee36586c906aa575c02395d4988325d41aa810503b6160419386b11cf646e48af96950cd61a3434894411882174a64fc721165d31066208aef14f6369c4c781e50802344c14f89a7193e363a620cc411e2a2c742008a852aae4b244064f15ae76190c3948e2514e5310656e96051c4a29e24bac3551a12076e082835503b62a9c574872f165e39ec59e41db92ea076c3588af516762ae4b408b1e92eb076c57a81db163e1ac40ed8b3b0c8625d433595b91a2525d608286b103b60d5459d85ef0b025d942ed85dd1d76054c08f862b02de01e4290851d12ea50dc90e95fb156d25d6ae486f083b704141aa8e7b12ea076c5798c4515e1076e1aa8e7b03b65aa4ad2973318825e2c55b4c41862a599c620872f14f1) (q (ReplayFast.packedGroup 6 0x26babc9c6930d2a006a8e2c3cf2389421e1e78a11062a421a908c11523ce04549088b5f1e8d5a4e2bd86930f3613c4b42862b0da65a4abc7c01700360102bc5c1eb033a06842d842a790520a9abc2c6c7250d5e061fa92deaefb16949194cd9a8fe10540458cd8aeef03cc2d94e438bea390a2dec99718e234342de8ff4aedb2bfc56497b515015d9e4c988d0aeb717c46165751af824c82b97cfc7132e266c463884b2e5e534aba6c7db0fba5ce62fa837aa5b34434ba68746940b2814b088092854f0a9cb3495f9274231ac3c28d17103a1a541f992d927362674bc885f5061a40bc6bd93cf23fa4644a50c1e5022a4bb618a975aa5b30a9c68b8695274257e496c958d25d94b6615393a125b21e1440e83f318d657e4b34857b2ea20bdc178967b0e9a1d6c9b2974d0b5a16d406b85f522d25cecb9e973925b65282bb2c72915815ce6b9c872314e55d3688681090e950a9eafc82a6ac9b17d43ef470386ea5932153cc6b054e17d44ce42a7ae9a1c0c153575b86d632949ef42a7acd25d342bd9751054e4e6c7e396d1103e1a5481791fd1af64f3c96f83f52eb32eec6529196ada3105440c81cb0c565b447df42a7ae9a5d449d097590fba0dec153881f0d2a4bb2153c41510320a9abacd3a118d15d465f5881d0d2a1052ba6d3a10f265dacba5c2f12f215cf658d8a831596413c580573b950a2c74581904f15995ce64cb899b1112234c4259715232e4002aaed55d15995cce2fa87daae5f0f3c19d572d8d263312b89d72f16615c2e39480a8a3af398cafb862a8f331e648eb56fb895257eab7bcbf5216a08e403b847aadcb57dc22495faaaff1e643a54bb18c56188c0cd971294c3041c35896e501321a5420981752b3e3d0c412962b274e0084368832d28720ebc1da858114c208241ee93e32f9e2ec29d3c17508261a5404b8099274e27842c383270c4a298475d957eadcb1ac408388292b1a57e4b6ac78b26d51bae010801909521e84375443b88762ad2b66c06d008e5abe2cf8978a85b1b44196801928ba1e84a1656ab8f42024c24c8fc0a96b52d40f552238822488ab01c79f09461c4a358c10700d236e436786d10d9a1ac40ba81d322214a5603387bc8d631ac40838db90d9a1b4436787cf0f9a01a405581772662026c3c78fcd1d123ec4b01871b01164a52b01c5d90ba20354a55c3530fc13ec64f98fb12c0504ee36287cd093e17aca5585df0fc204ec029569991a63622ab9cb951f614cc620d89e0a52b0bd466e5111812e024419789e0a1c7354c00c4e599cb220227a8cd9107653ade12c95729b7301a433581070d62398c75b8021065a354c00c869102ea074c7c383b52ade50b41db82090eee1c642428db90aca3d4459e4faf925a17027a8c809134231c484896949b734bf47d889f31b713ade08380691cc61ac433595ff25fa3ebc3c18ee9173e1c542429429048205bc75b86911ea258e427990f30e8618b43a690e31616444c55f8b430b8222ec50850e39a26268c4d088d318e21fa48474eb797da3adc9b54faf820e57fc97e86b100d23ebc04b81751ea258e4871844921e63aec7d882a524ed438e08380690d6257fc97e866b0e261c643bb8241167a20244d189a111a631c48478af52e222c7a847d33315793ebe7318bed1f5e58e400b82f919b93ebe731801f0d464f9cafd4f5183a2074c94a49e193c20ed275bc799053e1d2c66e84f3008d3a0617982ef0e290be617a82f90e29398e2a5854f0e25380655a8db796024c6c5414da596162afc98d8a8c9ac32becbbe8b0a88772bc4a8e843a973f0a643ad87448737082438a4069820e1ac403487cd0da21b340558177177a08fc3158ebb0136138cb57423f82ee3a045de4069820e2e7c75b8d532d3208fc0838eb71aa60cb401086b1173e0fcc1c18bed02ea423c2b285811b4a36dc2548d611c02495c1ed839b09f6158418880690e221ef2034c3b7066607c438a877700d13806196801d0766080caa9807529663bd26b0c01d06ea089c6b04db786660cb40f883830e263d7438c877704120ecc1db925709f601a659e880b134626844d289a71a1a31c4739884b212250f45918b0913d629ac5178af9154a01a47fd85c1084a045c182830721c6215c24688309b4b3adc5cf86b1065a041c5f6908f0b0215940e281cf02ea08fc01083f314c20ecc10487190e2a121425487771b4a2cf4998880b134231c459e96952e2236da6d2cf511b4a2cf2530cfb11dea27ce03a8fae847f3adc19686b1020e2e7c1f987090f063ba41508f412d561c54242874502de0904129874d0eaa0ecc11f83b70aca16044f98afb164a2afc5a18b2f062a190c8888a6093e75b347318e010fd2546c4cb94311d96231c46985950b26560433a8a4f142627cc5574e019c022c22b66d5551c021faca8d899711a619d4ac0d01915653806a1e8abd0b82380480c533195362c8c55992c310153ade08395ff1d6e1e34afb87130c56128cb494eb78d622e7c0838bed039e05d475b83f325fa423ca51862b0c4a0c4c197862d0122112438993310e32316c3bb8e632d9a2cf44058b052b0226842b3926b16755b3669186f104e21e943ee4eb78d623adca3788349d6f041c75b8becad5f19a415281a71b1d5aae278879717e15aa604d96998132106ab40c29507653a06b7b8e80847f0cb408392fd211e) (ReplayFast.packedGroup 6 0x194c6e990eb0ac61ef416082cb05922dfc723809089075fc4b5d98090f0a25e4bee865726ca374c2418bb1a1d615ec04d84f1176202543a38fdf01f253e605794f889075aec24196ef2fc1601e93e86230c4a13ac0b48dd329d15fc6c0487852d765fc436387552d6a42c437987450f7a02bc18689f8afe35fccbf856efb0121e144bc96ef10455f762bd927d29ba5ae2b77c57b29360bc4a6e96ef0cae194c6e997dcafe3120cbf6cae10e562c9a716c7551c595aee24182a7301225e43c291192d2601dc3ad85630f7a0c3c8b18822ad431b1c91956938f3613c45f89692a1c315ec87056758e422c6aabbcdad127153d632a87652aed297e3e4838e92f30a9cc0486930f0a120c4bc8ef916662b94394872115462cac18686c70eaa42c43de4979b01225e452f93f1afe61c9439386c70eaa32145494a5f92f260242418ae10e621cac54f8cfb164d282659a93f1159925e6c0486930f0a120cc0696eb0d1e12bc34a866b2fe228244bc98072fda180c16b8725138e291c56c8add15562b043eb83b9062e26044bf8ca12d760fe40c58c71118a236c67396a11afe0cf432382bd22b6217c41f88b7112a45740b094f492f3180c4ef8a2314be2b845818b1d156e2cd456689790152603c3eb874d130225fc4c48ca10316591c46288db19ce39cc0498d7f217642f405882bd10ae223cb3a8830941301bc504874d2fe6603e59a96bb0fad603632b93650ca618646e985632fb35f643a356c1956e5b04566580ba5be5b048c857f18d2a1a4c86b97f0b0130a9c59c848316621c9457150a1a90a42847d95651ae0236a4b288aa2b00f1c945735805861e08c414558038c5a527abc3c177047e5e1c315853d0f7a0b041658d8eb0031c8459457ff80ae052a92dd25b1579468655e8ad307ea468492d57f38e3e5fcabfec7d7131232b4b634b778fae0fd45bb57fb98f201e440182cf0de55fe618597dcafeb5fd4bfbc71f16615fd659397f38e4a2b7abf8c0a92fdb1c9481357e996625f8e38f8b28afc35b8cbefc71f01515ebe349816f034618a4744979309ed5d1e187828b05a21ef2b72c32d00320a6ca2e83acad0b0dcc9224979956e0f1459a46eb803225e2241c6eb0d1e120c7a1968529365ebcb7296ed0b4a5d1abd7c6eb09061b342bd95bf0d1e3d0cb42949b0f2a5374bd7865726ca194c6e985630e8a5f6616087bcaf772c8c5698b4515795ebeb778f42adcb3d0c366857b16da18940e58becad0b1e54366868f24465a145e5936a89071bac347857b09061b143c58f2d1a6e5eb45f644838dd61a3c2bd878b2f5a1bac34796e50f163cb4bdd84830ca64d9431696eb054e15ecbd7936b0116158cbef82f10d9e57143de8fbf018a0b4416989b51c8e0a04bec57af8d1e5ebabefcf2d0116195c347857b0e3a12947df8ec11cad5eeeb7286eb0f163cb4347857b0c464434b7756e58dd61e2c347857b24462f2c9b584a70bc6176c2f4899f015a0494b03801d2b9157e60b98fbe9e172b8c3958b288dd71bac3ca86cd1e1615ecafc8f43293656fcbda55f98dd61e543668f0b054e1a54acf8a210e1a5b94afc46eb8f161bac785857b2f5a208cbd797bb0d9e2fb2beccb3928ce30eabddc823082a5ebc17d84a90e355eb604c97ba9cc341247308090a0931b3c368809097e736a458446eb97e65bac3c582a70d2a1a4c3358f0b26d60b5cb0086eb0c5a4d9415590490fae2b94595872f15451bae34a86930f164dac15396eb2c021bac78596e509521c6c17797d908fa34ac28b87bcadcb015c2bd801f0d9e5b947e094ed0c5211042d781792846578c1be85ff032a052a824c981131231c473996a1293e548c4f58a2f16462c2435786ab1c2e078c2ac9048a8cf2314638949f28ce2cb2811d2db20455bae4139668ac031e84aedc2550e2a5eb438d4bf38d261a5437586c517e611c4afc54fda9fa2b2292dd0ff15a53c2e92d8f0aab3f1a4c34a808e96c71b3c5b1801aa85b1044b75809292f35e4c4bc4f0b8af63c2cae3942d2b3d571e36284711cfe576c3e9559fa446537488695c6a85b3c2c34986951de250b4a3b95fb0d9e1b14acf83892c013c2e2bd8f0b24461e2c411841326d6580cbef8623177a4a52befd36b0af64d94aba95c9812a05dc315853d0a8a1c6c12c830f0f7a0b4cae456038d9e580aaedc32f2c714a56afb86d12bb53c2e15386930d2a50b45f9878b1e164dac4138817252a5f62beec5630f795f662bd95e3251e16b406b85ff01e6024c36787d30e1a0c4c59c87d713022314b7c950d965a5194a8656f98e561cb45495295a6ca194c30d82910616158c94a83b097e71a5434982a70d8a48cc37a95f92bf65be411c979317e65f4612a9400854f4e8415357c387ea29dabd4d41b0b595cb69a084f71f7e01d4753525b8af62e8c3ca86cd2372435c197969314525e4c92d55f98d261a54b7d55c78d9e580cae3559f8ca64accafd42a7854e567c414878b133a5cb440d881d0d2a105417d97a917d9567e15388292bf21e2cacf8f0aaf83078c21357bf81f202aa785cf0b26d55ef6193949907b60b0c1d957bb9046072c7df862b2f6f11247e057b589521c4abd7c79f2f995eb636784a8af531c6c3679462af431e2c5f5579f8d9e0252b7fc57b003e0cbc0bb96ff02522ef42d380d4af37104c0ba93e2af2f287405549af8af6)))) (q (q (ReplayFast.packedGroup 6 0x1e44bcd96f4808b0a9c24180490b5e1bac8f180cb2dd64b3c02246ebadd6120c2bd96ff285901161bf93650cae15ecb7a855f0dd601149f546eb80a61bac26940458abe0c3cba387bd098e466416882c70aa20a0c30f95d92ce201128f1c049090615ec2f9942d23c605d420992cf0c56207cc0487ab09a150b611f817702f218aa8f1c483054e032c8f152cf8826208a8f1c5f32dea157c26c84d100a21bae24e971482f3157caeb40cb854e5bac02484830af6026c04b85af0c5a195c3758179003e032c7df94551c7a2fce5f98e4d89061794a5f4e3d83d617ccc1841798dd616bc3298657012e026c024857b1dca13dc22892cf054e120c3c9809b0b5e194c04b80490af61bac77284f70cae05e4c048fc10c5a5bacb8a8bcd024a309c5f9cb390fae26044bf8c7116e659f4a4f8bf2979b17cc8f146eb80921b5e3c98411104516bec088049854e120c02486930d2a005c2d787931de21b5c5e695d50c5a1a3c33596eb0dd65b0a5e6c47328360e24ab3816d00f20c2cc108ff68dd7012436b80f906560a9cb7584830d261a5400b87930cd615ecb3b862d26ca5754185935b1c9a1ef236bc2a700921a4c34a80170dd6007400f942d0c5a1a3c33596eb2d861bac32b92312dd6012400e86930d2a005c00f942d26ca16bc2d585a50c5a120c23b87930cd60a9c2bd8e3d0dae2f34c184e3da8be38f45518abb15a22cacbb48b3ea8bf0c2c12a90230e360b4425e87bca04709547f5c051050938f618587d71302408ca33855304aa01443de82d105091bae34986950092005c24185af08e6506c0b680790616055c37582a72dd611dc77887932ace13247fb87c10e9a0b1c40b83011c7a09545d88abb15a22cfc1fa948a97631f5c9b88bb1130116be024868f090615ec2d7832b2c2203e45a5861b17733f6406a45af8d261a5402480170b5e007400f942d0c5a1a3c33596eb09060a9c2bd97772d8516be34980490d2a005c37582a70d1e15ec24180490b5e4a3c06b8fea8dd7007cb75817707120cbc20883af13e613da024c6950d2651ac24186eb08e611a402486950d261a3c33596eb054e1e4c04983292dde558c5dc862d0cae4d94185935b0f7a48c47e184cb19e65b0a5dcc6930d2a120c239846901265bbcab18329054e15eca0d96771772539c1ad822707011bae34a869328be1baab72c78b0e35517e024848316961a3c153866b2dd6517c31695d52d8539362a990230fae2c8459f86ab1c9a527a811c981131231c4739949f20455b0eb618ad1167e2c1c54497b1293d5b0e3eb898118e259f4a4f8df51645575620896baa8bf0124947848316961a3c153829a9fd75ff4c0a429b81ae608a024c6950d2651ac241804908d211dc15396eb0d1e024c14d862d0cae4d9430d85ab1fd6517aad4d02520772cac81d8aa2a8bf48c4b61837f28be519c46889810fae2b44c178b06a8bf0c2c128822505053fae20895a885370124241846901261e4c23b82a70d1e3fac14d8d51305a2ce214dd41b054e1e4c24184770d2a1a4cb7584112dca05bc14d95cd2baa517c1289715a04a2ce27f5c0492836120c23480931de217cc7f59566ad8717cc7e195a7829e33cc028837c9fd7120c2f987930d2a1a4c34796eb054e1044b72816f053646641f892312baa0c2c12887bd06fa132c94040498d2a1a4c3758693090615ecc1395a7250e334437a8f23246617cc3a68cdb26ca4a3c88d8feb0c5213dc010823926ca15ec94780d7054e5bac34780491f8e603cb6187d71f1226241df8cad2e290126186911b01ae0a9c347857b08225ebc1d8837f06260bd40248b38b04f15ec24198270c320a9c59c98292fd160c6a84837d029d60a64bc9828b05f36a454444cf8f260c34144982b099e205c784582d8fae25fc5b997f71b6d60ae141899506015436a8e950cb0533f7c69a82570125609e3479826ad835b0438f973cb04f15ec94780d7090616b42f99825854e608ebfe8b38b0430b4c1688e46b03f0dfc1434db79b6e2ad2c0ec07929ea05e2acfc6950d261b5400c879d144128a636687952b3e35445144bf397e62b4a9adc06726b5606eb49946d002d5dde2f99776b03302642788ee4b02f0dfc1415811ad1e120a6b8cfc730225c546b896d8b02b2c845688b073027413c5445811956629d4b628aaeb01f2aec59f95c3252d60363629232b01315142248fbeaff301d4273809102f15a3e2bd968f21c15fc6208966aadff120c2f285f3003a5bfabf0c41302ea4812beec6c50fa501263eb8989195a260446282830512084c024833f155e29d408a8132addf495cb7256bb864e57726a8c9791aa145e62248fd48a07142428186aaa0471aac5914fdf8932114a6dbd5991b6d2ec6638902292f31b3c36880928b5f03cc2f985ae890760243c296bb09061b1c3aa96b521621d1437987bd05da02ba241c2a7090660244bc96b3167e1e14b5d8ad10af62cac5d88099300e3f7c316865726ca194c55d94bd1ba6158c4cb87bd118e0c3c50a8aa297630a9c241980912f25acc59f87852d762b44b77862d0cae4d943298dd32fba13c45d8874715760a3402683f322f15f76bfc95e6addf60244bc96bb2fb954b6a3695e69f172e7c88c448392f260243c296bb2fe23f7c24186c70eaa5ad472494c91f161bcc3a295b12c0e54b40574fdf8af60264c03865726ca) (ReplayFast.packedGroup 6 0x1894a2a8483045a0784128422d8af605e43128157008a49f486b809709065bac1538ad1167e0fd451a822c84a3120c12896eb0af605e4312804524fa1e1450290d708ee025ca2a81572c5215ec51a85b10fae18844bf816d16e6024c6db96470e9a1c7c5044a05812e026c7a186cd17d9094602290d7012e15ecb5b81798d2a1a4c347866b054e120c02287850af605e41288ef92f264dac72d91fd00325e3c7ea84cf205e03fc2f9978b0299133e00c978f26d602a40f287d7131239cc359855309a611dc38f96e284a30114267857b02f2120cb3b868f008a58a43c28fc904a211a4049832b01f216c4310816d177118866e9807906163fda128c57b1f92435c34784830b6a584450294ed2d5645e20bcc04502f20944267d3650c324cd20bcc48302f211a423b82a70d2a1a4c0228ef9002e00644f496e284a3120c02296290f0a18845f98d77008a1e142419629054e18845f996eb099e0fac0bc846908ee1a540f6837f1aa228a404996470e9a2ec4784830d04a2132c1444bb1976240ea5f9cdd300f20c2c3dd4b4b9ba654aa375c7b305da1d12310c8172dd6133c1f5848302f211a423b86950d261a3c0228785054e1bac51a81ed0c422c845688b07169635444be8a29053a55f481d4b4b890611a451a82a715121e142bd8dd31fee16c406b904e8c431a54241804502f211a451a81ed2dd6133c1f586eb102e11dc34782a70f0a2d2c6a88a2901261b543104b4b8d1e120c022869502f211a451a84cf08ee58a43c2857b1ba601e47fb95070b621b3406b973d0e3e5cea51ad3731aee59cc04946ebac521ecc185964700f2024c6bb81ed1aa1133e241817908ee1a5434982a7008a1e14b7593e921ae4f6c9b597de82f31a5434982a7008a1e140bc84cf0cae4d94acf90cd0c32374cb2193350e8e3be4036978f015e0b041429172899f05e415386950d2615ec6c186eb02f21a3c1538483008a1e142bd8a3517e60bec17887c10f761d541bf85b50b5a035c26784c30b3e2d2a5f9c9d11c922fca375c179054e1a54349857b0dd6360ec058ef88dd705e43478483008a58a4153857b146a1bac6e980792a0e1b343638bf38b6a035cb6098148dd71a5402284832c521bac40b8bf28c430dfc1f587d71302262463888c5195a35c406b81a90c421d2ca8882f50e9a60acb5e4d5182da466a5f9c045146a05e434a86930d1e0a9c3c2857b1c9216d406b94ed01ee13cc049829d1aa255f45a5d6c1207528d6b4884828dd715ec3d9830b2c8e01bc03c8093052b03dc2da41798d2a1a4c33582a709060114b7593e921ae4edcc0d979323fa5e3c02387d709a613544c485530be639cc6c1902e8197007c0654049963a1c9c54d40458092011414a865726ca194c241817908d216ac14d82a72dd618b45f98049008a0a5432b93650ca6120c0bc84690b560a6c15396eb08ee16942bd86eb0f1653ec3c987910c564d04a6b8a3519e64c9c26094a72686600c4cb88d31fc64094b288ad08dd7012402282950cae4d94329848302f211a42d5829b2f9a012402282950cae4d94329848302f211a42d5829b0af61baca5188228dd715ec234972d1f7e16ac32993650cae07ac7608dbf19e64d6c18584cb0f790a6e24182a7064e495ca4c97bd2fc20d6c118822b02ee07ac1c08041008633ca0bcc2a72dd60a6c241804516960a5431681788537120c0228b4b052a194c9b28049054e0c9c92b97e12fe21bac72690a10f220c9c92b97f12142157c14d949926b60b243de50a1adde4f9214ac0490af6188c14a892b0132026c850841529fd4286153857b008a120cb3b80490c460a5449591ef08e60c9ca49957b24ae08ac14d835e8b5f0a9c0ba902f2bce47f49e78cb52d890a56022928f01ae15ec2418c912cee6092022c483008a11dc02482a70af60a54ab185af0f1653ec3c987910c4618ac9a094d70c5a5c548508e0180a233ca2d7c2950b5e18b485080450b5e195c14a9563090611a402482a70af6208ca51857b28fe5cb471e422d845a2c822d7c0490af60114311892b052a51fca7f42958906011423480490af60a54a7d87930f2218ac11f94d0852b120c022847308d211dc1538049052a195c9b285ab259e16bc71e8e4d10460fcc20891e31c022ce28f1c4830af6027c9b586d12b9116beb7584830af616bc2088e5b23de508c095832f27da5e1a2d7d62b1e5a04aa14ac0490906011423b82a72dd615ec3118625177a24ac2a292950abe47bc2d7911b052a0fcc7008b2115762cfc58394a1151138063eb897f16e65fdc70042958af655eca498295065a120c1d682d305963fdc2d845af8be6135c0289714819757e46df4045819616bc3168045214100be5908abb15a22cfc54494bd005e2d12850d6eb054e05e60248bf2819716bc32993650cae011402484830af6032c66d8a0d24665ddc36497568197120c2f9804501960124153857b02f21e2c3c8971500a213643d596d1103d05e624185af0ca6195c02280cb00920a9c2bd817901325eb4b8a8bcd2142072c8d0d8090c5542862d782a72dd618b402280490af63cb425884490c56055c59c91a1187a527a0bcc4830be615ec6df81792eee3b92116d5c321422a22022c049008a0a9c241857b2dfa5a3c8b586f919a24d943298233045a1b24bc395ca808b032c02491e30b5e195c72686eb008a)) (q (ReplayFast.packedGroup 6 0x2dcc18a942b0232045c4c08ce707fa5c2415341e1835e5e4c34a8693002e0064b6641af83c206bc531976a96eb32ec4754b718d9a1e62531c02f020e1b3434a869317d928d638f8b0083d71c7c57841e1805e1a3c0f081eb0cd606bc86b81ff0c061b0611685f905ae1b045148323007e124424787d7130225fc4c48c2f16e639cc640952325b928a661e8d3a8d832b245038a43159a2b4ca9d87d7130226245dc8c2f1ce6124424581631c2e1aac42085032e5508b65758af915860efc1fa87d7063a4bfc4c0897f131631c446d8b7319ce212c8cf838d071e402c0fc9145184907ae0f581ae83c300bc34781af21ae19ac0f5822d16422c1c57b8ad1167e159c3218c7f03c22642116c1af1dd212140f590d70d1e19ac017822d06472ee43eb422d83d61b343ce90d7005e2be456183bf1f121d343a282f51a6907ae3ce88271e2507866738b73160e17041fa8485237e167a0d7c693005e1e4c0d781072ed620a417d82f10fb61c6cbc884c31a8506be347802f03d608b40d781ff03c20c8c2fccc3d2d4d0c8e0178aeb158a2c0c7e58aaf1f8e0ee43eb83f5235a26044bf872714fa23145b98aa100a235fc80c830d2d6107860f5868f005e06bc0ff866b03c217e457a87d7066626046388d3b163e2b3c59d86c1064517e601781e103d61a3c0d781ff15ea1f5c4c08c71163e2b3c55c85d5167507860f5868f005e06bc0ff82d70cd63f2c57a85670fae25fc67389e314c62cc45678ab921ce0fd408b9064835f2ce43478b050fae00bc3358af50ace08b425982d7130225fc4c48c2f19ce39cc8e190e72282548c58f81e10c86058c35586af0a0614a42ad81af16e107860f08b3a8b5f2c743928adc84af5fccbf6422d96721f5c017866b0d1e07acac941e1882207849c041eb805e1a3c3c986950d2619ac11686d90d8a354c5f695fb0e2a2f0c242824103d6095cb5585f914523f1c51a8bb90fae2c1c55d8ed50b5d28d657b8aad07ea4e543eb41eb8d1e08b4362802f0d261a545f68bc32bf612146a994690e1a19aca3b8a350fa6348c193834703d62d2c5dc87d716422c1c59f958b15112d2ea9f8ac2946b1a4c3478695045a1b14afd94771aa61c3485a422d805e1a3c335822d1f9628d46a996ab16962ca457a8b3906661e4c5d88b74977326044bf8c7119ce470cb534b7596ea121438986b726e21cb454d903506462a425d8c90b090a2dd65828c5523852d2e3c9841102ee337464b82ed24ae15843de80670a2a0e2251ac68f0d26580451a8b2b14ab295454e4a358d1e1a4cb0096f9167108b6349822d1aa65aac2fc8a35159e2ca459c8ab920f22a822d7c5670b5d28d66a9830d04aa28d48119816946b1e4c4ca823d06020b4440b87ba94532b44a248ac518aa17022fcc01f005e10440bb832f17863ec474441eb80ae1a3c01785f90d2a1a4c94081eb032a067403a81a1278218a4b6f8fc294135db459146218ace234c686887106d2470c35b91b08b5f0fd470487cb090a235c698871a890700bc57a430b98622b2212bc6c52802095cafd946909325052153c56712710a6e181959c84a305dc19780d4845b1a3c34996012b4107865ca861b17c105e6223847e823b2c745778add2b222bfa022caef1b822bfa017c22d26ca01143c286571ba643acb218179090658a42bd802f023a0244a74832b01f203540e78822823b047424180450f0a0a9c11693650cae374c310862d03c25bacaf38d7b20824b7a08ec02f090601143c2822d26ca195c6e9862121d6590c0f096292dd651b4c0d829b2f1e011c2d585a709a900be1169365008a1e1432b8dd321d6590c31681e102f20a9c24196eb0af60c2c2d78091005e09442f281230bb900be41183f3038a3cd408e802e84a3208c1f981c51e6a04743eb898113160944638884b2cfa0454b4f411d8be603ccad3408d823a02322d7c045054e120c0bc81e1045a0c2cb75878526ca195c6e9862121d618b42d795e68c43157c27897d88b5f30f4b5644cf8d9a027a185d3650f0a195c6e990eb2dd60a9cb498f8b28da0a649b587cf00da5e3c3a388230c3e458c1d9830f2b9a0a12116c57b008a05e43c2980703c22db4241822d2cee40bc7d6801924fa0a9caf38e5b008e309c9e796eb1af6251401b88e723fa133c0f287d71302262c638884b06164b7cb5692db0792465c3239311170a0fdc8c0430b8af6120c1169677008a05e43c2980703c23eb45b6801924fa396c0238c270c4a58a488c816f0b5e035c14d422d8af601145b681e102f21e14c0391912dd635ec15395e70c4a055c3eb898111b608b496f978128a108b62bd804516da0a9c0f081790f0a601caf396eb1af646441e78fad24fa006418a8e5b0fae2604462833d01ae0cec109804100da120c9b5862502de38f4411981f22c507860bc82a709060114b1487852dd615ec04b90d7140a0784316865726ca374c0f58b4b2c864cd4149830b2c8e1f3c363861f0f7a024c41183f30c4208b407c80d502524c9c9a894a7204a2b44583955b2ca108b61f582d5042608b2310c5e50bb6177425e95ec845b08b4046810d04a21f5c55d8ad113ba2cfa128cfc716e908b601781290fae03544c0898901ae23146568d7083c305e4022878521ae025c24196290af649f4312945503c25ae42d8862102da3f2404941e1808a435c04b857b02f2) (q (ReplayFast.packedGroup 6 0xc7421f8b3f197617e221fc6cd1e86579c0e581c529360fcc3ca8ad1160e00bc57b8be309b613ac3618693087e2aea349d4bb00225834b868b6f0352035c07d9812887f0c743668b070ace0ee48808693241210fa361c6c3165510fe1dc88c506760cf461786cd14ce28ac4f3903f142a2a8c248821f043227c43168857115e20c465e8253108e10fa349c31d0bf323446994491985e231486d859286475c1c3a581bf0e2908b62418693005e36dc5d686030bf208b45ef8a291a760c8c2488be09c5b1d5464244918c06124269dcb2309222b4a191c78506452f8656487d7130230bc69d4bdf89062eb434986c702261e547164693805e36dc5d686030d2617e45148b61045a35dc248c5670fae26044bf898b185e236c5b98ce71096320406f84910cee0c741fa8bdf2c4e492c1b5824d04962d6c08b889117c2449a349c02f1b6e2eb424181af1e861e5436683f30d2617e438a824118b20ccc71e87d71da325fc5b9900a9c9b2c8c3eb831d1976260271ec5671592270c5038a4315a654ec56587d7130225fc4c58e15185e2dcc425890d02c531667e38c589b4f082412c4d8395de2ab45a28a7a916b22d43eb4c15835e5aca5f1d4572c1a18aa5d6c483022606bc0178c150a5a54b43cd84f117e251bca38862b1d7605bc0bb8079175a25f2296cbe32bce0d54209852d259d30562418113035e00bc6db8d83182a1e6c2788bf128de51c43158ebb02de05dc03c8023175b1b4c5d64d83890606bc6c1879b09e22fc4a3795bf0c561f3c0bb93aa9b07360c209802f1b6e044c2418d7b002e006c00c91fd2bd2104c6bd802f1b8a1f5c4c08c2f02c611541f9898b1096492c4bf8b730ace385400b80190036251401b88e71a5a369c72493da9b0706bc73c848297c71e6c6c1881a8a5b05d4ab7852d01221cf466e452d8a5a2f8a6dbc1af2d66120a6c1c4f117e251bca3896150fea0a643a34a6390b6215c41b8a63022e47a2241c483167135165b08b1c92e31b4450c4483805e25c42418bb0919f08d437c4483960a25c446784832fd2159c3eb8981185e2cec58f864302c6385422a80d716621c9c5508d2d157208d437c8769293134b632192d0921b492c6d348cf805e25c45d88b05035e1e2c411841307e600bc4b8811309064dacb0188cf0d8a4fdca008d2d04821f5c4c0897f16e635141f990191b05233e089878b035e208c209936b07e636dc58f8b290fae233c396872b13022a1c5508ae3185e014424e855f121a134a6dbc1af0f16208c1f9802f165a4dc4467872b0d2a2a2c573946f00a212742af83ed09a5369e6388c2f0ace40fc917845b107e216c43c8a5d06d62eec08b80e69b0733a45594d2d8d8a00bc6964d4584821b14467901915162af492e96852fb60962696d2fd17ea08bcaff4cd98c82215a5b2c2c3054925c659c8971022606bc59896e12fc65b4c7e588271a5a1f3473796d1103528161b98b488923124450240df807e00ec06f8a1294c7218c41881170a69281633991c292e306bc75c46958da2094cafa468fad8a29ea247cae508be2caa09ecaef16ca2c6a089c02f0226041c3d081af17d5044e34a802f0d1e2bdc5908b3f0c8606bc0898a6308222b4463f899b1096264446c899711a60efc17f8b0710360fcc2c08097063a0e3c99081571512189409e949b140a3af46a28b332e022cac551872115ca17b4028897109b21ec4b23413d8b0218ac2088ad105f60bfc04b809b1f7e60242478c270bb65c0409e813f19b22a8a698c01f1da11a56698879d005e044c34a868f0bf23cb475e87d712fe2dcc4c08c71035e1a54347802f1a621e7408985f90b023cb41f98a0514520bc404d8d8317724b6c3a694950f7a45bc8988c189b0706bc502802f145235de38f8aca9ae331c446d8d509a631a543478d309aa30efc8824d318fae00bcb674bc38e562cb236bc30921f51b061fa8ac88d2b044c86b84110f263cb45824113805e16e434a811303fe435c59c41138d2a00bc34786030dae1b045e187931452044c1918643208234c269dc163179f1d543638bce9a631f5c4c08c2f02c611545f9ce49159d0c8e564831d0fae0fd44c0906d0d6e32ec58f41138ace16e416b8a6b13d628bc5918ad3063a0fd43eb898112fe262c61788db16e6339c4258da917be0dac33b924b0496045c52c83230ce6218c42e8113112a215c5f0c6a507152f0e2dc822d95de2be456183f5077e463411646c18d2a1b5c2dc802f0d1e180c3608a2917721c7c5658b1b077e0fd48c64bb98e3e2cb25d8d6cf0fad07ae0f58af28daf06bc36b4a638f26208a4dccb93046601e233bc67724fd1a56017868f035e488c50296cf0fae2ce2349caf915861f5c18e8af513021b3465d468f835e1e4c5e2438b87761094156838a8227217443c87d71302231461780630c82385408980e703e635fa247c01f0d9e1c740f0c58708923b920d7c02f0d261a540d7979300da005c00c804703c25abc08342a78d8a57ea0f0c6950d2606bc00c9793002e47f434793cf005e19ac77c81e1054e35ecaf4802f1b4e02a400c8017008e01043eb898112fe26246178ce71ce6058cac886ab08aa26e481342a7835e1a4c34a81e101523be48fe802f0d261a546d3868f279e0064bc98017128a239c01b866b0fae25fc67390e723861244247802f1b4e3f2c8c887d712fe) (ReplayFast.packedGroup 6 0x44d611b8078a2630804840510588ee17c48da85b70f9a035c37a910184260d0a86dc8c72b5a2bea86bc58d0bea483467850cda4422bda850cde7162e2c8c3178af8a10b32f43a94d1f879e347a6ced31b1b3a5b1283cc067273932fe2428cbe9f1f2b545628ac915523e3c53b5065889240eeafb84f683bf1094213830503bd40d60e8869c901f26044d0880f0d471f5c5a044538f9e1f44229469d8d3a00bc35150238a42198a800c6970bb536c67e58db10b293f2e2b4856715f93f0e76594169f632cd45968f8b8e3e2cfa6d8cde70c5e2c5a302c30507ee43ea18dc31b1b61055605b818f16f5048e08081230be211dc4b78eeb045e2eea091c10100e62ba40aa8a8d1f863e2c302835f097608bc553804b1f6218b49b2819b164a07945dd8eeb08e21bb4377897b01aa043409a8889129a1abc35a866b201a154c2ed81230e522cdc9ea93d11d021ef25ddc57d17753ec62db85b108e22eee2bf897a8c0b05545468f8b020201cc03a83b70022495c0d38c8316862b549038eff0f9a15942be857f0af60c74585897b16322eec11788d11bc61bcc63888db0e9a0e3c30287ee9f173f2c0aa8a8d0b1a33c408a8b2503ca3f0c574807300ea15ec7c58375154e012c09a888516e636a456a8d031cfe4dda7c5cfc32be22c942c68cf102aa2a34080835d0dde3e2c7d84fcb964a163467885e71f860554546810100ea2c64806856f1dca37b45a1862d002220043ec835a9f870554546810100e616343e893b908e257c42da8eeb16323bec678856f16863b945924fb19f8605547d84fc399a217c423b87cd1dd53ec659b8ae900aa5eac90c4f8b8d8a3e2c37886f308e208bc5e4897a9f171d9c5a18f8b0dde57c47d6cb190ade3b927c5c10100ea52647a9d75115a9055699b805702020ddc2fa936102a93cb618882ed05e20eb2789c56916313c263f08ef986ea0de459287db157e0c545468afb255620ac5a14ef58d8e2cf2772c5b91632403476ac6331bd93b462dc8a6115f6444c58c900d1c9b18bc6f64e3d81ae382c098918f03f5382e58c86b10af603e497e95750d9e25ea657ccaf0f4a200a246c24f1146229c41980890ae219cc24685c09b8f369454688d311da3eca6dbd4f71a25292610687cf14921d1428a874a9733344c5cc95489a971f448a14d3b879e10046b6818d1336231c469884b06764b0493d4d3386665522692c02f158d316620092b1102b234c0c64813902620540ea4c278d8e3ed437b8237045e4c342898078982b1954563867115912f8e7a985c0836306c489a4be1805e2cf25efcafb2eaa2cba5d8c21d16512eb63ad8d4b0f752db611b86f2913306b40c0889894531c9c55049f194ee56b4554497d84662e4a4a8c9391a4a0da23d0c3bf1f1106be3d0881a809b2d2c2c98ecb132e1fa2017c1af009a00bcbd081068a5b026409393e303aa01d40d08ef483ff52ccaa94113889212a2077c0171f7e3b9400b97f909ed023e48a85c6809b07fc0d7897d13e2044c077852d009a579c0478c27039e1e14796404d8b0200bc04c804d0f3613c463e8b6d303205b475d86691b8e4aea047c11301de579c04789f1164200bc57b897d167e190c2968ad103fe16040d78785300e39e44a88c7f0956266c2fc884b091f4c84544408f93e203bc590802f15ee25f459f86430a5a2b440ff8581022606bc3018f430f2a1b34253849f07e6023c0d581cf18fe0efcc0385dd063a265c4c88ebb0c023b2c46988d92ad604b41c7838d02fe0a343a28755091e1c542cd8241016a40640b08a15a10a039a4becc1513e114b629680ef03fe044c4f8952d0f3613c463e804d17e205bc0bb83a7145225f24f8c0ef167114b60778113035e14b459c484782ea3efa349c76b0f7913b663888db2d92496a077c1af03fe03bc42380ef142a5ad40ff8a150d2603bc27687911e5913b62c081af2aae39fc27689f0942b03bc0ff8a150f3613c463e804d17e205bc0bb83a7012a28a66e98b7e942b07fc0d78581145203bc04c8a151c164d1cbfa4a29942a03bc0ff849b2fe9285601781ff0b021a4c0d783ed01de026408984a70f3e2d8ca2789f1822606bc0178095177a3aec15295d32ae6363a423d34528fe3cb2349c1af17b603ba116c32706b503be07788470d8e1a4c0d7811303fe1604191822d28da39e41f9949b039e072c61386250956505431685f90fae22be4c0898b18e2212cb3e95492f75211e0778785005e08b40ff8581035e044c19180ef28da1a4c5148d7703fe06bc2c08113064603bc1168e79039e1774a36949b0d26309c25585f9005e1f5c0e586250c5a2604638967d0c5613ac33481a52952262c42583f3098e3aec726884718fe529c45782272f7522be4c5884b1da2079495748478396073ca54949b07e61604956874529761d3496d97ba8d2703bc0d7811303fe1604191822d28da3d0c36683f3293652ec34946c384a634d2349cc59048234d22fcc1212491120e8008b1c845b06bcb5980ef805e06bc0ff81130b020c8c241822d01de2ec2241c581039e072c8d08c26887f1b041b54323802e58ca077c1ff0b02044c0d7802f047e03bc116963302ea4e9c0108fbe81df104ca2e801b01dd08b60d78e6e83ff00bc2418bad045a07fc3ca86cd087e13c4191443f89062eb40d7802f045a07fc7a183f30f2a1b345688b210226))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x491c3628021045e422c3d283ab0fb61d9c3aa87770ed240ec5c9874d06ee0ca4a5986f5243201342d481232932557c693404d809a25b406b8dcd19fe1a3c3358627201d1a3e40489a31342222463893150d1e2baa67fc401287a5b64645888492db0d7ca4c83b71696349c4d089a718e2212c98a80d2875731ac6328bf4819f121406786c500d208bc37a832919fe354c01087db097e2fd463593c5095207863c682cc819f01a4117908b0ed21d9c3a6924706ee1b145c983292966354c01088290fb21e94a0082410412033c52681011dfd033ea5980cf0202048c2d8835f293247241db8d13134626844d388d318e2212c18587eb01a5033e36286f508aa33fc5fa93f7009a033c54d91e31645033e7e18db92932059c850900d01ae0eac1f9880d1346269476588891ce6166c347927e809b11545a18b2515f62c2c8898a8d1da2190c0264069819e25b425280cf12da110469e92950d8a1bc43d2940104b209043a6882b1052121494081e10fc20ddc7e6921300d247bc9258fc39f8641fa8f7d2950d8a033c4b684410de21e948f79400a0ff41fc5844fc396964c547e18996a427493c9308b0915fe4c2c57e496d8d8a410c9098e2083c34a540679297250217ec3ec88291056007c3628d3d0de2388402b874d19b61da43d280fb12da500412c80971f9a04ac0a581d703c2428480691ef0d5e252c4a48c711852344c5a192db15a93c967e58f24a52f11ac24c8d3d1c414a0694a8829019e1b14a648a3908e215f403c86f11dd60404af881230f4a179c2fa85b5201a410c31684852502344a94ac0cf0d8a370c3ee8e210882112c69183470fa54a064d189a51a1a39cc93f85c10b9215bc7dd527f94fa37a457f5261a4c22bb453f8fcb080259b2930c67f0ade1704686959aa49f2d0c58c8afb1616444c546863925ea364a925cb0b22262a34903966ca0ff2a2c57c94db0ace59b27e1c8d31a1a3b9453b8ac52892364a772d5bd2015033e3629639065633fc92580cf0fb638847e185f1097e41fc7724fc3a78a12a476282592be93b963629639065633fc0678e21090a1f743ed8d1b249653242fd8f2300f212fc24e84c31c92348c1a88ec5002e09640b28d351d4615942c495d1201a42847724ec59d02350a710c6c51f85033e92586c52c720cac67f94c9019e336c03c86f108ea145c710878d0f1e3b12067c6c52c720cac67f80cf1f87493c82140d39516232456940cf90561b14b1c8bc906561f4c2c48661249620a406980cf0192159467f84851f8649fc0f681a907ba498293fc3772f9e52d4bff5261a14240343628ee5969649845a18b2516163b945465261a5ce5a527e1c6c52c722f2419587d30b12492c06980c919fe026404b84a904b25f3c41590a10cc220a480686c529921c543c187a521161bc422a84bf23aa1f841a881a92ba2075c5a586af1f86253292dc09b06210a9e821878d054d492e36296390b0a3a8a924c3bf0fdd0eae1ee83aaa443290409b521995fe410c3c58b250d8a484c38c82410f1e1ddc2008259248e0ddc54081152e8a202a909cdc30f4a32128f7c2410d8a2bfc01084410932128c69e86f121622a6c12c876719b61da416b8e811646350c4148b25080247bc1b7830b022a25b454051ef964a10040bf8add15fe295c50d89d711a2234c61788ed13464b5c6898c9b1e1e40345ad95f1170a2bbc2b3845ca36347543f0837715022bfc08a899d164a10049538b23185a2a6c8d886cf1f82478c38a848508821264225824115ba16cc025966d01ae1f2494c51b1a3aa4a9c59187e1185a2a6c4ce83772362478e5408aff022a2c942008a571436275c57788fd11da265c4d192d71a26326c787900d14c22b24b4d83bf0c96077a8d8d1d523622a0457f8115164a100438a824106de234c4d18d1323923a8c3e98329130947563c18b1ea3631b3458f4e218e2a1ef47408258996f0c5465b4c61879e4a5a605d2051bae0eba522cd1308025a644d144b99f8e12e43358bfb021a2914aa4862d1dfe035c85491b118c2478a522d1d5132d12e62f3857923de035c2d8862d1731040e5a18b2315162af456990a91815030e2f38579018616c42d9851d08fa007c2208a45024a07442ed40c38bce15e425c866b274a2fec06193eb0206110403a847c897338844658e73195a230c61480d71a262c945748a8d03ca12e2710d17901ae484c904921900aa376c1e78b231516079418a8401067e10ac1098303050a09047105219955629d455981e51a26268c4d288891ce612e609b84b90d65484e06b88ed118e4824906c92111d1482655f92fb168547be7e390a91a26268c46391e329b653528f1cfc724c2534a854c8e9185223b44698d13215258f28c7c5790bbe176c0e8918e99d733ac99d51d591a646c265bc3b9196e36028dfce89083546c67e3963ca35b2acc2008d88a3370cb4b4051978bce15e48ea8bfa99d702640e88ceb2749463e99d81250b62007c32e847ca2f320ac6355173965e45cc8bc9312a303484c58c517986f2531266ccb2f19b245ce3958b4099b312cc5ef8afb165e3b2c5929173043a086410f8aa722c62bec5378a3313de444c8648f090bde2a340718dfb0c8a33628b9cecb15f612cc5ef8b25118e34e455391630f92444c78485ef1c4e2a328b1c5970b26038c3218a8d2fce2d0a8a1c9c91631) (ReplayFast.packedGroup 6 0xd342d087d2a09f2a348278ad4a0e7557c40643458c660d1458c4ca3964a2c8c1a2c4012a3507861ae94130fa20ca42da9269088258e2084c3b70d1e17c402687dd06a60d140f08ca31a5604240108fb7888249a2651cfb700ee5d4c5d241e18d1e17c42f3862d1ea216d494785650afa47240f08ee9163e179c2fa87d5194618cc6a4cb1908023522651ca8b16862c242008ca29f6f471c28b8ba525663a041884f5190564e7a6a4cee716322bf453f8a991f76012c64581e51e511a3e316868f1a92034cbb8882b20523d427ceca7b15f62b0c9bf8aec9ea32bd43178b129a9318b401788291f6e4282347c62d0d1e00bc41490b721411a3e31680d3105642da08cc11901a64a9c2f5804d2ee234242dc868f15362c6c3978d488d1f3d445468a7b150629fc53c93030ad21a3a7a8cf51161e430c54c4f5183ca0c1446f443f9292052e614930281a704646848053009a10fc06990a11d16052c57d8a8d163207942b4895318fe1fa456a874d167a1b343c192fd0e8a0a849ec495395f6265c4cc8ecb1ce6164c35a8bdf0aa638aa0a5d0a11a12254c53d8a7f0ce24c0c2b4930b13421d3449b814b150d254e68490a1009a07940298953060a2bb24a9c40103ca3a8c9818c9b1016285c4e98b0f14a62a647a886b51296254c638884b0fd248bc215874f05be23c27a8c5531c56430a751c9a3134226944d38ecb18e239cc4258c770c9a1fa435786b52caa10ac28393110ce219e433d8857142e41cc54c4e8b95162d0c58b8d5d83ca0c163388e8b2605034e21f804d023234244d5858114c2034c6db8305132e268cb3e949f14d627ac5178b4315a6344c335954f16ce58fa182cb3b11a63b2c7688cbb1aba5b2456589c315aa281c5218a9114ee090c1824db79dd21b347e48ea3008d0c160f28991133630a44258f7b193643ec21392d7060a0f4c47891270ada40fa6aed73111a616e476883bf18fe550c6ae8991063a420c4fd8a3718522364aa681bd193643f265dca7b15f6550c56140d394c23b4421f81191a1254ec06988d31b6e26dc18e88eb077e31c484886cd0f0632ea6dbc04d02322a945a18b2d2106402c0868241180a1cbcb024605890a3ba459d40d39da223b44d189b715f22d0c5458aa50c0a28bc4f58a6b01a63dec1dd8c9b214526de321932114f510fe02681191a1216e44eb8a1b14ae2c9454d8a8115de2c8c20089b70c062984564831d077e2e5c325843f11ba23b44d1838f25ae344c64d81b903bd10fe564831d1636234c185843f048204346028d5b8e5e2b725cbc31d121a55346ad89970a72234c9498f7d2cad26de2008b23009a2bbc8508b0d0ad224344cb89911d9630a44058777124604ec661492395de04f42c9490dad361fa43a68b1f0d9a1e0c4ec87151b4e1d12122cd1320f626843a68937163e052e30586cd0f0646a208cc04d023229848068db7214209140a58aff164a2a0457797cf1a2604f489f89a28297091408c8a61009a36dc8508f25201a052c5808aeb14fa2c2cbe78d1315b21a3e49189a28297013408c8a61201a36dc1228f25029601345a18afb151a5f3c5ef8163167a247c5cb8ee8829742840268f250666346420089a31342269c76588d31096052c4fd8a37136e29ec5418a8b1b9e24342ca414b934a39cc4d18d0d1d9642840268f2506ee5f3c02b85c50b821abc086848503ae3ba40a580d716261a3c57a4245823229840268db721423c94806824503ca1abc4a48c291bda344c5854db7864e20ac8f283df0ffe2fdca59862183363d42122c11914c23c948068aff164a2c342008ddd1a1a268c1734119809a091408c97cf1b6e5dc480686211c9a2bfc6f18ac89c9b18848068ed11f3a2b145618e4d158d3e768068de316160c746898b05134626843c188d312a118868068ed1151a29dc5408a7b14fa0c7468c89a30c421e0c5434db7809a091408c97cf16963e746db8a8d14ee29f4bcc8a8a9f3b013412281192f9e2a6c5918b1f0f06478a6dbcb4b1da236dca978f9d16862b543219321063a49ac4754f9d8cea44ba6dbcb092a42484a122ced120fe459c79294492ee252dc44c8245025a54fc321954291332bfc2b38aee848b52dc7928603289241fc3e4824515d65a8c57883bf0ae619d44d189a1134e401caa68db711a6236c42587510c92090c612838e848b52dca24907f0f92159c2b68643149e284cb538d5b2a9a265c33c867b11a6411208cc04d1f3a04b41bb8da102322c945a18afb0c8647ba08cd24b1da2493c50d8a5715362b745918aef163604f456483bf063a046446e88ed13460e341c784272986326c172889882332b2418e8a571436275c76588d31a1a21c42cb830b0486420c95a86bb0166091441b811910cd493e76886751996268c4d08d0d18e217042428ee92d95492e5848b012a422bac56c93f92d4d3e7602685fb254e46c47ce8b092a42486653e92139616550c5624f9d9da2484c2428ee9167a19d47ce8ccaa4272d2c76895a50c8647bc903c675199630348e151ef97be2b54a1a8ccf18fd444e33f91c2a0ff444c0178f24a01f1d343f54fcb87660eb40e592ca9f870fcc1d68ed083c312a49e2809b03c13c967928fcb15d53b46200920699ff402ca58836e92db3eec57e468f806a165c1d5cae708be2cb2067cde315a901a631c8af4809b033c821878b00d2)) (q (ReplayFast.packedGroup 6 0x2c342b78244818340342c68d49018210fc93f40c1a01a15bc0848d191342269449b8e730c16183c35786ab09fa06040604a1da01a344c4d189a511a63434739927f12f23524357856f0b8212147748ed1201a07948394979950236a4564434b8fc2179c9898da12e4e01341a589790eee1e0c50e86cf1a0a0c4c1938ed11b7e3d8e7688b2516862c2c546975915a936feaaf880a943b2874055857b143a36fa4bcc57b143a25e42968dbf9e5258e24bcc57b0bce00843678fc10e2a110425195f112f21a746828327295925e604b82588697013450e87e10bce324c1a597b70a5a57dcbda452d8da241244bc809526d50d2e0268c93221a57c42bd8a1d0fc2179c9898da12e4e1ddc3c6878f0f063d8c20b834b01ae4a3c30f86530c3214b46df4f63943a3d8a1a5c5e706962c948278b0a9ec715ec680c0ab25f90d2e2f3834a936f3fc45a1470395fe2c243198afc8b3b422457f40ed81da0dd49cd8c2d1b42167477785e70bd6428402a858114c2411ca9d87031a0226dcb648f319dd212946db49b79322266c614884b1a2626dc5924d01a14229842c0862d0cd61894b87948906564f9a381c0ed06ea3684616859d0bce4284530953b063a4e6c7688eef0bd60154c0285810c5a2a2c5918b4303ca1c0c40587771a0206fc59d8db709e62fba680c2890e2a1c6c18680ab094e489c9b547039346269c469884b22563cc4215459d81da0dd46d08c2d27361674be785f5214225c43818985968652dc302969492e31f342c385892c72094c840470381da30b42ce85f506ea36848508a6127361c0c59289711b6e5b6a4b8d53b214218b44b890070cd649f4b6d49718e9a01bc58f470381da4e6c1ba8da1185a16742fa90a114c254ec76895550c5a190c57d96a3077e19d44d0951b18e21d3468096c88b3b03b49cd83751b4226144b8859d0e062984850470386ea5d6c3818055208e42247b1862d151618cc53f95eb177a25ca844c62d161218cc57e8fd9abd62ef40114f638c5a2d2c3198f511c172eec7058b192af64a3a5a5cb43287a428a2cec97101da4e6c1ba8da1130a3b445a5975b0b3a01548234b4baaaa2d2ca9d86430ace2a2ca1e8de28b3b0dd46d0939b0b3a2d0c5858f53151916762ce8a7d151629dc8448d190c660c744d08d7114fd16762ce8ac51ea319d4504cf631a31167618e8a0916125a7c2ce863311d635c457e4a099a3238746d449719fb203b49cd83751b4226144b88b4316162a343218afb2eb601548238a091ea525c63358d1327363f3434d866b06ea368431689711516190c53d975b0af601548238a0914ee401c3a68a871a0301bc6db4a098d3615ec19387d30d9e340478f4971934e212c4d18d0d11a61004335862d03ca25c4213969f2aaa0edc193857b27323e1c3e9869d258a5e7a4c2c62d164a2a0457f81e1130a19ac6898e1d12e126165408aff022a2c944d98b0d08022c8c316868f11a2234c46d89a31016344c3bb834f14122b243a687e7063a0e3458f828d220d0d3e193834e8d1f045459289b3161a36a4958897115920c4c1a7cbbd14c21c0c8e495eb287226120f0c115080224d468688d7134636a41b782e71016344c5648241161a1ddc3358bbd0e2a1c6c36786d1008d03b6316804d0d1e3d44076802f2e4e20a44ce878b27420ddc635810903c22a045868aff0ade0d3c49a88d71b522b24ac68c7517d60b3420985410d39322e0178b0d0ade339c1a7cddd04cb19acbd041e1805e1f543198ee7161e1cbc54c410995162a945918b1715ce2c240f28e93009604548ca40ed8c5a1a3c7a880ed0fc20ddc084834f15162a940f08264974f052c442426596860794200943d1612322c08a8ccb11d222144d1842b026a234c132434f8c5a1a3c07681090fc20ddc319834f174e403458c8afd14fe428e200880d1ec7268c4698d0d12e12e9e316868f01da042432486470c660d3c5d387e10af616c42d680f9069211a46db94391ec541ce8398a8ca1231c4c3d584d69ec715eca3e95890122524ca3c4ba782121f841bb858d06662e9c2bd85b10b5a3d8c07c8fb71b6e5624a4995629f6f1b3c7db4f638af63ca61949438974f2c640608afc869f18b434780ed03c326ac6238eff0af203e4a1c8f0282131f841bb804d236226ac77f8579244a03e478191a31aa634ac23e80770a2e0c448ea87bc81db18b43478f51009a17d42f385f102120784723834f01da2c945408aff08022e9c3e78313064e0ca49588a09159249a4b1c88d10fce112446d838d163e0a345f74ba79c8e0d7c2d087d328721b3c4c240ed8be217d42c680ed154e33c45468ae921ae07940258135110a2dcc6d48ad51c7a4b52076c6470c9217c42f385f50b1a0cccba180c18802346433a89a3134a269c44488d31a1a39cc4258ce1174e25c453989fb14f2090c96b90bb10b6215c43b88371b5a03b41908117228a03024b8cf6325610d3e5458aa516462d0ca1e8b0915ce10040f2804b022a322c79441e18d1e179c2f8862d1ea201340f080210d9e15f49348441069d0d2eaaf94c283c318b40f087cd0d9a1b4411d807708fa16d407c898d1e3e592492841e1a10238c410082c905a23c1c93441098d1e17c42f3804d02121f640f0835706960b3c50c89711c62008484041e18d1e013408487d9143a02ac316868f02121f640268a1d03c2) (q (ReplayFast.packedGroup 6 0xdd43f2880501a603040f0837711e21a246a986d100420c9c40292fd0af24724840820911fa026425487130eee3f2c1db8e5891fb0824193841b1eb20ed41ee817a91e315fc6248b130ce2344c4d28e731e291a2603883750fca201406980ab2c7215f468080c08ab32224b6341e1864e15ec97e943903c2268463887ed076e02ac1d5d4971c8d07862bd92fd064e50e420086cf0af62034405866b0eee537429680f9292e577cb0840c180e20dd43f2880501a60ddc0768ed10182180c2bd81e10c0a26444cc899b075630a4739884b14ee2b045218a0713862a440f290fb25ae1ad47e8880b05be1564478460581da1fa4a4f874d1dd21b343c192631b6d0eae4028ed11322266c6388c291096332c18e83ab14fa455488f43ab900a3b443f2969f0bce447a0f0d69b15922a044cb8b97027b234c4bc40c1900a01c476883750fca034c1bb80ed018204f42bc81e12d362b24638919283c3078453f8a77072f19c4aa641e19c4a19c4aa18ac6827b201476887e5201a344c4d189a1134e31c4425949f2cfa5a7c3c1811511f903060388375100a034c1bb80ed0faa179c50e407181da01343f097271b42030403881e1027a0e5c806822d1a1217ac02a83ab0d1219c453f8605158d1a2658c8a8d15aa15a40f2895318fd0e5eb93839712e62cf41cb89731b422cec0268da1018203b40f0839712e6527c4c88c29132e3b2cb9387e100e204f468485eb07561a2453b8ac1159607946fd80d71246349a4b9c5811e61248e3bb88070d1e0edc1ad87cf06520cac9fe468f9d8e1fb2344cda103c2013407687e12e4e0304038813d0cf219ec1cb8d090bd60eac3018c7f07f60efc4cb899113323b2c61488d91ce6595430289fb150629e422f85930b362dac3e4856d071e432c1c64605809a368406080ed18fe266c425972703c21f84038932102790eae65d8af8872f013407687e12e4e3684060807103c204f41cb95c115f50e5eb9381e11b4201c4a1e804d01da1f84060813d06660e5c09697cf23de50c433d86790cea59645278a132d4e2b14925845f132e26441fd83bf0f9215b47658c2911b22dac1c7838d0b36060c1729016872f3684b938071287a013407687e10182078409e83ab0cea2b5463f8c7111a20e5a1d5c7e101823684b938071287a013407681e1243204f21cbc04d01da1f84b938da1018201c40f0813d0cea2a346d48ad4827b2c945918aef2d362b244cb8991077e3b2c4698c2911b20e5c30183ab15fe373c09e97cf12f10eae76583fb15de295c50d85eb12461f143e48b6b19360e341728688872f2bbc8068b0d0bd60d2e2b4892283c301c406097270fc22984806839703c20d2a116cb430ce22c5a0f0cb3d0ce22c4a038cda101821f84076807103c22bbc57c8aeb1a1229ec0f286af129631c463f8af5072e2b0a0f0c0711b425c9c07681e1045a2c9457f95ab06971f841cb8b1e845b013407687e12e4e3684060807103c208b45858d090bd62a345ef81e50d5e25344a58ecb18e2164c63f856915aa298458c422d81da5c9c6d080c100e207841168c2f1d96252c4cb86af06965a9c6848f3a869703b43f097271b4201c40f08ecb132e1fb41db832706b60d2c6849717072f3ba436685cf25f90d3e774878324ea1d0a1a5cc2f129649fc07d80f1160a02ac122422d809a03b4b938da1018201c40f0822d16020d2c1938a61282e36c422f80d715b20d6cbe783b71c9e49fa1a5d54d158908b602680ed0fc25c9c6d080c100e2078468485eb045a166c68980d7134231c43f683b706b60c9c194832b293e4f9c774422d845a0c9c530834f08be2a0c1a58b0e869f29e456d834b83ca00d435780d7264a252a116c22d08be29e4483963e845b2a0c483949c83c32c8c5a18b091a1238945454071809a368406080ed00e25f3c0f08af90756373c48f8ce70c0a470a0f0c0712f9e16e402680c12e4e03b40f08afb17be41fc8f78dcf14c2247c7658b1911e6265c30587e909b61d34a758b3c83c301340769727018201c4be781e12fae013407680c100e25f3c116949f1dd21214aa685b915962b0456194491c0508b6076804d01821fb41db972700e25f3c0f0832706b6035c07d80f1015609141168af4848b3ba43c18f412cde3c72116cdc11c6e247a0f0c5b913ae286c52b8b1b164a2bbc44c813d2a9a373c564891f1d96298461488f3191a265c586880d0c161fa49178501072d01c60268da101825c9c07685b92a5e10fc0f08071151a562c57d407180e2282483d8d191d9629ec4d081630ace1b7c19241e18b722c9454088991e92344a060c7e11b425c9c07693131926179c02a80c1300a08b45928a8115fe100408a81e11a26268c58f878311f907865918aff15022c94335900d26ca07841a7868f1e2e5a6a116d313192601540609047300a1f842f38da12e4e03b4116866b201a50f43019365048a2c2c8aa95431fb22b12122c66b0cea2a347058f52845b1f842f393131b425c9c0768245087e0d2c54681e50d5e25344a5888911a631c4b628da90fda035c56a83b7045910fe5a58a8a869703b49898c9300aa0304823894f0d5e344c4d08c710fda0edc63f81e514ee0c9c1ad971701f23f144b942459616253c93f40c18fc2179c64993131b425c9c07683330faa0d2c0608b2516862c2c7d68a8c818340340608b2315fe) (ReplayFast.packedGroup 6 0x18c62bc8f0289bb1d9c5c443ab8d8e51aa1a4c07305324d22128d5e728d6006400d801713d104269c68f74813b2c8c31880c716860d244d188d31a1a0274084943d04a2539204ecb43013a3bbc6848e7a86932cd45918631018e2d0c9818b17167615ec1a4809d2f0a3bbcab2434995ce2cd43188d49018d04267778e431cf5034e1ba8070818f031c08186b12ec230b406381030d625d84069810682072c8c8508e8a818f10fc2bc810307561f8406381090b61040e61684dd164610fc5a18401157a040c3f0837b0692311c4698d89021a2cec6a5c5791c925e148cb4c479516100447689a31f664c0c1db8b171676354c62346318bce17d421f44dd89ba2cd43f08379069113767598b2d0d722af45918b43151610fc0f2857902060e0c6a582410496093426e8d5b1675137618a8b43080229ac51789eb162e08b4981911f127229145fc8937017a275408883cb079a224c433885b02be18c426e86109ab715e48dc86fb157a0c542008d53188e0edc4f9935f084e23b446388d3067a362406b810d0b6650842ef9197098201e416582849aa710643488b86988f15e46238d53237235ec14f8d8f27d63b7409291969aa7152c24d92169a972c8c21f81030af22a2c5a18401211e234c47689a31f664c0c1db8b17167646e40618c47092e26346c7962d053e106420d4c478bb6177c348868d015a396c6ab8e88875710fc2f38ee1087e179c2bc944116761b1c6818c47075611c477548a58b66147477f40c7964610fc2f387e10af22a2c3168b430692031c029837b135616cc026851d08fa2df4715866b0aa6253c7eb434986ea2af41a485790bce031c4ce85b31686040c45295c70185229660b8b7d021a19ac522434986ea2af418a8a8b161222943ec8b23087e00bc58b8e93126a235c91e8c74818f04241ba83490bce267408185e70af21f4ca6380c723464fac23880c282072af418a8102869304241ba8abd01ae1b3c36886c52a2e0d242f38c17133a030a1a4c349114b267421f434996122a2c3ec8b23087e22946ce4109821203e41bd41099a960d2401793a1133a179c0844d4b8d9e1b444c6434986f60d2472b843e84a32c245a18d191346234c463843f0bea10042b287c90ade2c5c6a58b352626390c1bc8abd06d62a940ad810d15a655d412880d701e60cfc4c68213043a1b3c7db86f5165909462d98fb704a226326a5c43f0bea1bec04e8ae71a931ca4680ceb31549027621f8b091a024cdc5a1809d1cf534e63668783173d34061bb8c92887f10fc5844cbb95f6190c5a14605af22181416640438242047c871804299171c4c3e694032b89249e7628e810f1e249a2ecc5d903a257ea613cae91556163453c91150d622b6c2b4862f0ce23502609cc1310112e5e1db8148969703b408c4a1d8d8e2c4a504c05309b125ee8858cc302424f524b9c51d06be52cc2d5866292cf2b1467f88d31346332a4a9cb0b019f033c54649239c5248e487849218afa11c42da80670ded2436529802f14dd0cde6388c2f0ad205243f48593057e063c2858857107e019443c88ff12ce243449080e7066e421449c4921801602dc977490d985e15a42c9850b08be1d4a483c00b016a4ec48e688f18a62138234fc5791dfe16cc23c8666875715e45e4869f0fa64bf47818471184e352a122d043094a44e43628a4d040209c4b7b402380e20ddc1ba80ed004609145928a81121a20a4bd08991133219ac7398c8b24fe331c58f424580461f94038837706ea0134122866b2f42034c54683ab2392079408a85b9201a23c41938e3d25fa50e436686cf12f6525cae98077293123c656a831d1ec518162b1807706210eae122866b00461f940388375009a034c5538b0b16fa34e2122c0230fca01c41ba80ed048a0eac30280d3161615e40f286af129631c463f8ad518922cf2302c245005e20a43028afd198e2c4a302c0ed00e209141d589070f1620a41ba8f4f0e9a1eec3dc85530d56252c49b86050ad223c468b86cd198e27447318e8103a64f3a478caf518d62c12302c7ed076e182c30784db02ae3844a4f832707660b0479643ab804601c41bb80ed009a2a345418a7d075600bc414899714fe31946358ecb14f22d1c53d4245804601c41bb837501da0914546802f10521e2c53f856f0756265c4cc8d0d1ce6170435584850aa61c6c16682ef0f810eae038837700462a340178a7f0f16267441487e501da3d3cb3e8a870e9a0c9c68b8ee917461ee4261844b28c5091601180ed03ca1abc4a68d0d1fea3a4c2428ee903c32cf40178b1280471f94038837501da013440280d303c223c4122880506ee0dd433591c90ce219d45be8afd14fa550c562832725fa50e436686cf00460eac1ed9582848b2014038860511e20dd43f280d303c20ddc0768fe70fda0edc68989a3134a22244698e731e2a1b343c18715048209147688cfe848b17c43ed807124720ddc1ba804d048a0c9c00e80f90afe0eac2d985b116ba147447ec0730ccd091619380ab0e2a424424c974106be035c08082452d8d181603883750fca201406981e10be21f6c91c83770af238ac5be849f182e468c2af87ab0e360744a47808b0d425aec7f3860491e301c41ba87e5100a034c0f085f101da46c44868b7d13221a26335892083c301c41ba804d03c2082658d8d5b1535078602680ed00e2)))) (q (q (ReplayFast.packedGroup 6 0x18f2124c95527ba00bc78d8569185e164c49b83230036006400b894511ce00dc31f824910ae216c447886323da3da42198a5c8c7f25549ee802f10423c6a298c3830182579c3eb898b109625549ee802f1e3615a470a80d70c7e25549ee802f1e3615a406095e71c2a063c3eb898112fe2dcc1d583230036006400b894511ce00dc2988249104319bc8fe463f876e0c8c00d83cb056e464492e842b0c7b51d4817845983ca47f2124c569185e164c49b845909fe184c8f680b50372224c448883716b6297412483688a6338540c787d7130230bc2c9897f16e62514473803711ca215c18a9019203624e40fe843710610eae4aa93dd005e3c6c2b480c12bce006c00c8017128a239c3eb8981185e31c449b80350b26193463f87e90fda0afc2858857111e35948f6843311e10c8e4aa93dd005e3c6c06095e70036006400b894511ce00dc1f983ab1af61f5c4c08c2f18e224dc191898f0ad218e40a4864d110e5a943f48593076e0f448c8850b192e215c1fe83ff02ae218c8e6853127610c8e06095e7075635ec4aa93dd0c7a4f3c01780190036005c0238e5b19522d3c8fe8a31064640bc3358df4875725549ee863d279e0304af380190036005c0238e5b23fa5e041d5898f19522d3c191902f0cd637d4248c62d27010eae06095e712aa4f741f9802f0fae262473991fd1e3618bc1d5841d1d221aba1d5c95527ba00bc78d85690182579cbc083f30c7e1f5c4c08c2f23fa18bc2c984550b2a231400d8019002e0c544a280370676124410996e31042311c1d586f6988f31e43b9875d07c63d5a410c7cf0de918fe8c880170c7e32243ab817b0336337a31ec95527ba006400d80170c7a26342dc83f328d6209c3c2869d104118f6bc083f307fa0ffc31e946a8c7f006c00c8017232249744f0817b00e60f747ab463d8182579c4aa93dd0fae25fc6738981126e2314638802f1e3615bc00c801b002e011c4a288e7006e01b42cf80a90cfa218c62391910c7e0edc1e883d3192e215c0ab863d0c2614043f4463f802e006400d80c12bce25549ee802f1e361f5c4c08c71118a311c8c8894511ce1fb47c4863f0c7a1d3442b87511d2a5b8a623c94511ce35b418a83cf16d218fc31e833b057a215a602c56f0cfe41a474685c092ab47f406095e70fae25fc61489551a252e26160828492ab006c00c80170cd619d433893cf17122552128c0c104a12e262c0832285630e5478c82b1051d258e317856918691ede023806d0e311206362871886a326cc33f9094838719b4077c56f1bd9030600d8019002e03046238c048183006400d8017008e0104060902723fa4f3c34e80ef0be24e8426a93dd083611cc0e189550af65e2c24083512921120600d8019002e010472d85ab19e63d4481743518af6006c00c8017128a239c01b8d630b62065c06b9455303a587c5c48d7a8387006c00c801701de03048138041008e17c426a847723fa4e849ee84d70aa64f3c1a89303134626946868e731d2637e4516902f131a18b40e1882b23ca5302077d3cf0032006c00b80c1204e47f44c78567090217dc817847b27ba00bc78d862f01dd120600c801b002e263c02380410182409c8fe848109ae0a9c2a98107133a3c6c9ee862f19824c0a1a8c0c1204e006400d8017008e01040368351180a4f3c4b1902f0bee1f8caf287b709ad301606090270032006c00b80471cb601b460285eb020e17844ce86a092c7006400d801706a2263c8fe847b27ba00bc9cd8f1b1a92464223dc115260e251a1a8c0190036005c02380410182409c8fe85f12742311c26b93dd279e154c20086752f8e4c1481740c18036006400b80c106a240bc23d933712c511ee00b80190036011c23d96e3054e5c2a1a8c0190036005c0608c4706a24f3a23dc0170032006c0608c47279e11ec817835186a24f747a891fc8c630c5462c447b8db20d449ee80c10036006400b85f50c624f3c23d882b1af647f468c8eb3002e006400d80c10bea18c41a893dd008258940e192c3232111eeb9980c086a30304259801b0032005cb6a80a906a2263423d872112d111ee41493a30ece26743ee87fd0bea3bec32e837b061e2e921a8c02f1e36005c00c801b0182311c9e7856f133a17d48fe8a31205e03be3368dec8183006400d8017131e0d444b4845f0966011c03680ef105620a46bd91fd27ba57a41358955020e1ac438d80c112ae5bccb1a426b8ad2386c98140ef8036006400b835112d2263c22f847b01de3c6caf785690032006c00b804700da1c646e186b723221f7418a837910de40bc48f826a81df006400d8017131e011c036802f020e1ac49ee871b1dd21c644ab97811b861ddc3e6831d23221f7407783b906f219ac8178c6f102111ee00d8019002e0d444b4872f2c490d4625983511c9251aa1a8c0190036005c4c78047054e041c78d8d5323220104bd583511af618e42b4845508f6145c28f859300ee247c8e38c29105247f498193dc86a320ac3b3835108f6145c03b91c686a31be43ee83510ffd354e00c801b002e011c15381071e36263c6a9862d0c72263441591d09aa7006400d80171aa6263441587670ffa51ac6a68e489aa7006400d8017131e011c15381071e3615a41e7909d0d6e2fd4a3582131c92392c22a92549a9318bc3368bb2988f179c3184b89a32227a620083151a3d) (ReplayFast.packedGroup 6 0x8ea660ce632bf51a8e366851524ea1a8a62ec7e916852dde3388aee96eb2c2c72c8b08942316242c380908eff178c2ee849f0c0102560e98ef6812715bc3bf409181220254049801690b32d045448b1515a22c1c33f856f2a311ed64c0897f18e230a43f4936d16111a8e3998712811b16dc2da85790bfd011e046874d0eae2d0c0238ad50d463f844c04047811a1d5c5a18dd30eb21d3459287830d9a097c351898118e23d3c58c816f008e1ed43a58bf1053e1fac1e78abf2c3e2ddc20d47b58eae2d0c3a68b250eaa1b343c18b2f0d4626046388f4f163225fc5b98dd302fe29bc4f78739284e2afc18a8a1123f23da43238858808f02346e9875716861d3459286cd0f061a8c4c08c711e9e2c640b7898b109623143ac80470f6a1f0462e873921ee2dd4279942704aa56bc55f8969076e3a7a62ecb43164a3d3c58c874b053e1fac1e78abf2c3e106c62e80992f211ed60468dd30eae2d0c3a68b250d9a1e0c351898118e23d3c58c816f0eb2011c18687b516ea2fc43f583cf157e587c9ab8b7783a657fc3154b758d9a1e0c3ab86a31316212c4c08c711686374c3a68b250e722dd427884f302de509c00b8abf079e2844212862d19760fcc6b18f2119ba1a4478f4b75964a2d0458c834f987a3d3a046c0470f061b343dc87bb06062ddc5a1834f188e02321a7cad51da20c745ba8ffe811b1e0c02387bb061e01e45bb8b4316820c3418187b9164a1b343a287430a7a43dc00b81670fae26044c5884b18ba0d3c1d783b707ba068c0d3842d157e07946968a8d15f617cc04685b720d632521a7c6cd0f061d0c3a2832f20d60d3a62ec3f3039e0714212842b079e079455f8a8d06e603ec7ad4b778f06011c3dd830f0f721b343a287430a1e01e44f28713037e5f2493a40478f061b3441687570e8a1d0c38689e50e2657dc1298449008e005c6608b7700ee31640df8277065e1f4c9ec8c5d09512dde41687570d9a1e0c3a2874313ca1c4c129870d2bee005c6608241168201e41a48ad5063a2dda660c449008e1b3403a807302ca49d40df95ff0cb63d34312832f1f0d31be64a8e4898bb2c2c3ab8743168201e4a1485110a1e2c6480684d30ade429262cc7830d9a1d643de8c478a1e1d0a5e9cee51e2e4b6a5d7c1690c512de612089e4869f1b341a74b4f965e1cac5744995932a0a1252ec58d0fca2c9465d94351d96476252cd07f161635845d7977894631e3c3c6801693cb1b348ed43219e4a20148068321062a0ccc68989a3118e21c4b1b86b91c9a06f24decacd1b522a124c7c6cd1e39263634b8699093e242c00b49699fd6605a4abc31d158925561208e1e928b1e2c66148f198ba420a473c01f27d520863b38c848fc715a47cc47b785ce30344d9477f8cfe343c173463f8a3a18f60d386668b47086400489e50676063c8b2453191e6264227fc37300a208d4b4292471692348c195846b2c7100de34c8697006d11663e8847127d510de01d803d1e8d0bae40482eb10190eae51b8a3b14ce1f8c52343238efe2a62190cb0117a62b2a163d47f103a153c40f42b59df6168c9cb42518a3e16b2036c82b00d909262ee85eb1fb507fe22f8a7881df2a1c0778b12837b2a1459b8b0315e611ec58e41b38b5a16c428f866480db0f7c40081b300da00bc32a86b083670f7c3ff88010a4237dc193801d01523e0c03c9203018a4d72054c073034a2d72036c3df0ffe20042908df7064e2de41638efb00f207fc0d2820316b9006619383df0031006e5768dc115f900669c98f38802f51ac00c8017003600dc05486cd0f6d01062818592806f00dcb1280c10e4e579a01bc0190036005c023806d04a25b8c24080a90182579c3eb86fb03660304af380410fae262c42580190036005c01b898f064625549ee80471cb64f3c6548c07137a2d3c8fe866b205e07945a28df527be255c3169381131906ce4bf8b7300820c8c80c824b049a3624673895527ba006c00c8017005e3c6c4a288e72572045c52c89c523f9010606095e70fae262c42582512dc6464411a80190036005c191804100da0a1c1428373060640bc22c842a806f25549ee802f1e3600dc31791fc806f006c00b8019037a255c18e895527ba00bc78d80c12bce06cc2b48323128a239c01b87d7130225fc6178c71126e24e45b985932d5a183c30586b72daa10dc80584db09fe02a40fe86b9209a5b8ca3582ab0eba4c320dec0c12bce06cc4aa93dd005e3c6c2b4825f0036006400b88e7006e0e0c0de831506420c7c70a87d701ae26044c48c2f18e224dc65685930492183c3058969030610cc22f8a5d107220c44498879109e057c073804f03b206d409a41bd803606f492e91910182579c0d9895527ba00bc78d85690032005c70a87d701ae2604638824912d20ad44c683df28ea40bc6fa91fc856b15a49354249803649748c8823510aa0d7c6f98d7a837b0304af381bd110e35ea0dec95527ba006ca3588270f0a00bc3ab881d1a9e2eac1cc93668367006400d801712aa4f740178f1b0ad20304af38323128a239c70a87d7130225fc6178b730b2606cc4ab8db5063a402c0de80b312725b5421b80a910422d7a0d9c0c12bce1f5c4c5884b12fe2dcc4c088c512aa4f740178f1b0ad2385406b80190036005c1d5898d06460e0c2988427084a06240d98249056a392c8c8925d07be)) (q (ReplayFast.packedGroup 6 0x4204a3b92f29947008400e97410de5260e3c38789002d0dfe2c297dc850745fc3f4414395622afc5578aad0cfe18e483d409d8eaa374c3ab87890e6a1e1c3c187a50f521ccc3c28017039602740a18b2d166a0dfc20b8dc1076609749f9832f0e460244552828313063e2a1bfc417038b0c9c1d941438f0a050c20b87570eaa1e2439a87830f4a1ea43c28787002e072c6e98733013a071459b8b2f0e9a37041d9825d064e0cbc9f980910e462a9c1bf8983898e1f6a1bfcabf06fe25a45b48ae9132e45cc66c41c5965e105c6e083b304ba0c9c3ee93f316820a0c7f641438f0a1e0c3ab8dd30eaa1ccc3c48787002e02740e281d303961ea43d287350eee1d341f98983082e37041d9825d0fa20c9c197862b27e602440a187dd101633344d08c710fd64014266c71f28c9050e0a187db098e0dec2fa81470cc206a2263c379050a015426384cd08a5050e1be837f199a0a1431681430351260e0e587770e9a0fcc20b83b3064e202c55b87f3930626823f1d04b101502763d287770e9a019ca2b83b707e61f8c3f98ca301390d164cb899111a630a44088da4813b0fcc04e90a10689328e1ee84168fe72d0c58b8b23165a2cd433888110d7226843f9893916eb0c7418a8ad307ba2af23f9c56f0ad22c246358af88fc70edc1f98fb10fd62644614880b165e2d0438f8b36868b4c5c5978abf166e2c6457d86b9062a1f8a04ec3f308324034651809d068a4c5c3f98b75165e2afc59b89970d720c548c045378f9a0bfe3a285490e9109263cb8faa84770c9c11d82490d9a1f4c2bc85851b820a846e68e5b06b508ee193809b053e3a241d682ff015a37741af835b1d0646e43e9853704760b4436985e700ee402453084f49d071f342c185811cf71d143a5851509e914de04d832723721f4c2ef823b05a21b4c29b807709ea40226eec3271d120a7c1d680ad082203146e685790bce3f145fd91b92b110926193824906b20d6c6c883ad0766072c6ee801684930c9c72d8d9105420d7c2c287d30da60244a8b80c5075e39ec00b81d30492025273dc09908361a5c6d587d90bb9396e1d683b30c1a072c05680170d2e1e6c6d587d90bba17843e68e3d8a8a1d2a6eec0c5032e37340bd85e70d1a4cfa536ca6d1a2516162c285830121367640d881d1e1a074c00b4d998b82171c3368fba86a7495c1a985b1180714742d94bb3894e398c9d24a698c5e2c6252cca5915f617c49534a5994b22afc592858d14d20de477c8a8d0bd6038c5858d9d022a3b44a9b8a61201929a62c68a59164a29a43588f452c2529a62c68e2920fe40345344a5994b25d6c57d4a5986ea38a452c9771201929661ba8e291616159c52c4a698b1a3d145928a59297218bc58c86b12c2529667a28e2900da254a427c6c715711036530866110561032306c3b3075a072c20d42179126225441b8217107d1036530866100da18b4206883b1e4a1834427979d1769213e3068a610c5a1984036840d1076213c3168a610cc201b47928a59155e350453e4a5994c219840368a5914ea11ec55f899d0bf6300c55c4a5994c2198431683830faa0c545d9914d14fe27ec5348a590fb617ec5438c038eae1e143ff87b90ac24e32534c315260609ac6718a451346268482c845b022e343422f8a68909f2984bf386608d5b44f4371460d94c218b4330806d081a20ec792825f07062ab457697e715d60c545778a4b141e29ec6018ddd03ca24b449a8d0d0fb624dc44688d7129a17ecb6281351b324ae48f486ad09660364027884f111e218c0af85270c1920ee92188cd10762bbc5768a7b15f6389e9649302907723349218c650b7238f450d89d714ae2c345598a81164a15a418a84011c4e247c6148b7311e621bc40891ad24f64a4c30581fd1efa20ea71ecc271c7a100468989a3134a269c7658889118e234c739884b19c23fec86395230d5e07940ee8a75062a36245cd8daf1d06046a727c5691a8139362c59438976b2acc5da8afe9c8f2ac45868d4114fd38f658c85692971380e2098411002d371634c8016881b2984335840d15de2bb4338866d15f62bac40f8dc51b562bd2206c66b14c21984206881b103e0bfc2098bdb002d10363358a610cc201b4806840d16322c9455f9243151a4074018c929189622345928c65151a0154430810d1c0656b410983b70ffe2fdc0d2819b18ca2ba43b387dd165e1c8459b8e3d1a6e38ac13a82532f224f640184e2b9c560a1271ec7cd0f9e0354ae2440d94c219848068c6500da18b470d85690ce21a0c3408a1b13ae295c5598401062a389c48f892916e621bc6258d8920321adc12097e71502015470195ad021e084c1db840d050a1ffc58e8e2b8f521c52713c59501c65e745404e1b95622c3420083152fce29fc87783b70ffe1d5c5894e0b8ce2395207bc0f70121380e18a8e26977b49f45de80909bf7344c59b8aa72a962b526f9d2e32429313e23886f486cb15a401a859308ba038406d83648b0f161c6274dc1854259c26dfc6c72d6a1d5491d8b9f0e861d1400b942920d616245de9615034a44a2204c77b0812202a6dbc63322fe3d3a6d0c6bf21552e262bf857d01221f349bd4225844a2e24a854d7b8932356e23484d09aa756ec59f4d498bbe17642ed4d2d8de61bc411b847900f1343e75b801699e72a34a8d8a8a99bb1b1466042d185a2) (q (ReplayFast.packedGroup 6 0x93e06a8090844346bc82440d181a218a4312854709ee1b3c75a4207819620ac018880123ca023c76887572fce1f6c9cf8fc7076e081c2f585f10442230c12742219f8e5c6a103c0cb17ee20ac018880123ca023c76884170eae1f6cbf3939f1f8e097c0cf8199076e05fc3a68fab040e17ec2dc82210d6e50dc69b870d002e093c4618b7306d60da4086824103aa174438c424f95722a1c6b58af484433f1c3e58c4b087616fc37d8ed11f8e21c43e588f510d6237462588d7186e257cb1b80a906d60da41c7838d017206d40fc82e1049e228c4538891113a220c352811b0c063e74206901d055e08822dfced11f8e041c3e588f5111a312c46b8c3719c258dc7ce836b007616fc5558a79148e21422dfc8f5186e117c2c9862f1dd910363748dd12071081e0658bf7105600c440091e5011e3b4420b87572fce4e7c7e3819f03323b343b68fab2cd245e4296869b0f9a15f42bf8091024e07542069437040d103634a96fa811f20acbf38031273e479406588011d9a0edc3b687571f5600bc46682c70f26023c6fd93a10f1650dc29685650b320fd4206459995522b145658acd15922b1c560866d204114b62da8d2b25663ad2206cfc7040d0bbe5578ab3205a378c53a42078f96235cb8c408f900a233483f802f10560b1c7e38fab0f2637ec3c594370f96312c05483f5011d02a64f88ac2811f3f1c3e58c4b2c6e23d448a88d7160a36641b585bf1ff100c6065876f10563bec10387a90062233440e881b1bf60bc434e8311081a0b1a018c0cb0ede3bec5ca8fab0062023c20680a92fce0c82047cfab01961d5c3b78b9500623bec10380671056023c054862d05de1f6c582900d286e3c9455c8939125a14b457896d70b321822296d55911ea30dc6ba977b08be14b43918d7c8a5b29cc2fb8a9285df0c4c7968fc6811f032c3ab876f172a00c48068efb1e4a081c3d48bf7034a066c41587dd254e2d2c18882f105de0bb4740871b1bde1adc3e687cf0d9e14b424280d51c1a0434047965d0b8224d444680872e45023e0478b04806320ac3ed85ef0152032c3b78efb172a1d5c31680311b16254c41d4d8b90561f6c2f780a92d7d00c64158c650c5a3eac55f8b2515f62c6454688df203a20ec3358030840f032c3b78efb172a3eac3ab862d10561f6c05482072fce10346c583210bd620ec3358953157e2c9457d881117be00c48b149539056254c70dc671163d254e70d8aec86433c948068fb10642254a6c5c0cb0eae1dbc77d8fab040e1034054882b1f8e5f9c40288cd1b1641fc3c98dfb0f1650dc49c88d1125a3fe4335881f07e65c626fdc81d03a6206a3c9c0170d3a1e4c5f54d8b9f4e2f6a103cfab040e02a4634882b0fb61f74664c5f706f5303e3908ada89f32b5418b8abe865f074c40e4207815220ac3ee80cb17ee06840cd876f1df62e543ab837b0fb61f742f79061027e3c9427c87cf0fa2081caba832f24d2024424284a32f221ddc3c58a31201a1a6c0ea83f3167a303c58244f989f2008436787d3089649a227cccc909f21f343688e0d012113e63e9858b24d1081e3e797d31992420438982fd265d02a641587db01961dbc77d8b951f561d5c033862d17ee1db40368dc31a36081c40288cd058e41fc2fd80a909f21f3c3e88329065602446c58fb71fbd362ea1b83130f9623d446b8c37122a120c7f18d8b282e366422a848508a5081e5a59437040e17ac63448119e262bea103d00d1e4a02a418988710f96268c46b8dfa815352cc0548207130d1f0e58f930316250cc61ba835a8217473c58740cb821620ac3fe87ff034e1f743ed8fbb00f200449c682cb0f861eec7d28777174a17ac2fb85f109863c5c01780d11dd21e3c38c80cb06621f4caff8f5d06f50cc6105833081970904017801d0b12032c12c8ed10cd6296440889a319ff234c67f410b90561ff43ff81a70f9a1f6c7dd807900224e3416587c30f763e945d285f10216130c78b802f01a23ba4518878f209246bc0654fbb9056069c03b865d0a32471c2068dc307d13eae41587671f561f743fe87ff034e0b2c03c851d0a321be413d91c69f632afc53a8ab115522abc33f8de29f571d9c41587c30fb61ff43ff9795034e2e9403c84c92e513e2e6f48ab29ec717ac24f8b670a9e35220ffc1ff14f53b161948ec49eb353341a4854919293d5e40090230ffd331e6638ab89ea72abc8168675005e2afa726c20b1c993d3679085849e9303ec8c44f3180421b2cbed4f1f83a61a7278bc7fd20ae1ffa781c329065602424b9c973100503d607a80909df31dcc5b64d559aaa471a77bc6c5216a1f741bd90611c425bdc25194769dc3153c34e4ec78b0a4bf2762c32706564c3422180909d6f0ddc9da4e9fab5e3a241068e95865e0242664c4a9278a3322748c5b920fe56f40698abf07724cdc59285b91b8d3a362a581d1002d023e04788f49d17008436890809cb7011c59e4d798dda16d25ddc5f12f09084659782110666396c2bd8bbb0eaa116615086c70de214dc64a85d684230ccc59786c70b1a4cdc54682112372340c197809108e211643788cf11af23ed45928b431f5a195c279921a84231b1c3e8857917762c2c1508229022a445c379821116861d3412083cf2ece3d1a72dc6c72372340c85a832f08e202426eed5c7216904de09a8137016603aa666d5f50e32) (ReplayFast.packedGroup 6 0x15ec1c4807901561c5484087191462112487940ab81564acc14a438980aa0a141879365061a0e24715851526b2446c991438993e600bc1b887cf0d9e18347e183890eee1c6c9e287b887131f8ca588edb15510dc638a90810f5e11b4adc434584f64fcc11e807717490a260b980d5266e09042f3802f051208fc55f4289806200bc14488d3167a1004ae74289862a3d1c93d90d6850f0a241438e8b061e08f213cc401157d08fe53a8aaf04433d44559417381aa088411f878f0f1a05ca11fc2210eee035461693370af600c401780c70f1a28c411f838904f21c641f6908084f300bc2bd824104f219ac0e683452b6a18b4bd44345932230a44048a8d0b7a2c2a13cc25304f215ec2c4862b28fa4faa13cc17512e108fe11087db0fc21eac11f82790e22135a11fc0d504421f6c3d58d7b0af63d8c3d68a31266e30b438c823f0af61f4c2c4809127d613049dd423f81aa08843ed8031005e1eac6bd8a31266e031c3bb8c2d0af619ac0e981cd047e18b41a2957522210d1676883452a9108fe2bd97a8844303543f08c2d266e15ec1b88221047e05cc5b387150e2609041298275093202440178031018e128c25e87bd0e9a48a48cc8f7f1b1e3b4427194fd25b6259c56a44e39da233fc4cb44a3812215ec98085b28603105c0ea423f893a1c6c13c855f09ad05ce055801714d205ca110c37101aa30b499b857b006200bc04d825512164ffc38a87cf0156031c7e6830d047e105c1108301098226521b8c0d507120dc404d95da871330b499b802f01850dc606a87e1006230b499b857b005e031c1b887cf0d9e02ac0b9841b0442443423e86530712559a110c5ad0b6618b406b911b181655244cb8991118e30a4a6c920882e702ac36887cf0d6e00c40179337018e30b42bd81730b1219ac0e9822113c23f1cab185ad0c5a2e64bdc8ad51d222c2a1b8c57b0e2a1c4c129827506e2026425483eda8ee239a1b8c02f0af6005ca128e6309460244783962b0e9a34ac7e385b301ae318455c40d5969a0de47a28b4d020e2ddc06a809b04aa1c5438d86cf1dde12a206acc27020e00bc3588031002e034c7e380d50cd6398c34686b7167a344c4d189a110e231c4b6494b681ab00bc3588107169a309c00b80d31f8e1a54a378ed116ee00c41f68b63012230d43e78eef09da055c31586252342138c38d866904820694a9a80d5134604344698370986b00bc69b91d702ae13b2613c02f020e2d344e086b10062034c59e89710cd6310468944ed967a3b4458f84ed1342332c582497192e202642c480ab1d6a39825bbc02f0d6200c43bb8b76938316042f7812113812dde59e8c411a4d2d9e7b18cc2969b041c5a6858116ee309c5b393ff0d2228c2613c02f0d6227c47688031184e0c0cbb096c91336212c95e94d2984f01545bb802f0d6227c4018828504265d84b9796c896ef00bc35889f11da23f1c01882412ec25b244cb88d306d12d3601889f1169a00bc3588b7697371c5413a87c096ef5e94bb04b4d805e1ac48844a698d2216262c4801f013257e24f8c0d3020d257e3e7832b86520caa4a9c375169923d62528fc0919b068c167835707d1229e08a8a44835f207c66281af1147104c00b489d9d2e1aca441c3b31d120a92435d3891df61dcc8f5485183fe3bbc01881ff0bde15e42c089d714ae286c55990a116462a6c41d899d164920ee18a8d3a8edf2fc49d487148b9f16147ae85cf0fc1099e6f392e31ad907fe13385790b0a07c42c085830aca1f3401890a1107607fc5408aef161a2c8c6b680e325c507fe0f88031107642840ff8a7b15f60abc7298af883ff07c4018883b2142115c0ff8a8b045a350222bca8d2dd2333c6b941ff83e200c441d81ff0ce2599c53f41ff80621dbc0f8883b2142391c42881ff203a2e6c2c997d518ee35b45fa89fb08ae26444cc8213106e23cc73989dd1126183c35781dd02bd214601890a1123e3b2c47989970c1655245b484db0e9a175cb88483ba14228fc50189bf14ea2ac45598aad15562afc55e86711f1625344a58ecb18e20d941e887ec8b9b0c5461a443baf1a2c720ffcd730b2607fc5414267806216142c0857904ce20a43e5945d0fb6173468b843a8f971a5c8e942678f961a5c133443ba1423f1c4159549132e3b2c463843b2c6d1f2e3e58266905756dc54547cb8d325dac00b429d8b0a0a74741479d8f361e7400b443b88762bd23e1ca6915f51dbe6138ad68c13160c010801f0bd6125c2ed85df03a23b722dfc6cb281d166677796dc8a5b3b2c57a8b1f08772a1c589901d15710cae19593e724d110360e982c70d390c86444813485c35cfc55542af96ee2bb2135c5db0bbe463c0e8933b0b65085e2b78adb15321ca45884207961615bc58c40cb958a15bc2cc408f8c5e09aa018c08f105600c49cf87dd0fb6332404780cb0eae3eacad040d187f62b1a054cab32c5e2aa2047c82b019600c44008ecd273e47943b68fab040e15940478c110a59023e103856501962fdc4158031100247940478757273e06643b680d11022254c415803123ca4e7c0658bf710025f9c0478ed1040e1d5c3b681990aca03444088fab06423f1c1db817f0faa20ec157836b0b760b8405e803b10223f1c4d189a1118e236cb1b80a91e323e743178641036a15ac5588a53042e0582170c7c310210abe76888d3288d))))) (q (q (q (ReplayFast.packedGroup 6 0x242076c59715860034564803101da2b4c3198ac7005e2fcc2f3896697e72b240188ad30c662b1c0178ad50b2e2b0c2bd800d01da2aa431689c31486281c2d880d713d1259e00685f5159e3ba44b389e4948317d498c4967890a09047c74907840208e22cbc58d006254ea065c58116cd012e2cb8a4102650036006804b020e2b1c56189c31486281c0188c6715a618e4065812d2fca2b5468983371341032e0258ac314ee041c563803115a618e40068c67019617ac4ce8d2515a9032e0258ac314ee2b240838ac700622b4c0068c672b162b12006c04b1586041c56380cb159218bc0068aa91f8e00c45699547120e0cea006c00d15aa2b04566939b29050036564804b1586041c56386712606268c765800c920f084c67c8ace8097241c5488acd1c4a032c025847717e5012e4838a911c8a2aa45648ed115aa2b3412380cb1582390c53b8967009607942f38acf1a9604346cf836e9c8b00c45698acd120e2a441238ad51386290c5038ed10d61241e4838ac522f2179c569899d09722b52483c90706ea2aa41bc8acd14ee270c5218a0700622b4c3188ad5005e4e845648ac71582079448d4907959a324c56087dd18da2b144148ad51da22b247a88d1114ee15bc4838ac6989b1b24048491b8c66318a065d569189a00bc563891b10524e6c9d08c6b019538969d097649bd7465c2d943218642265a631c66d1bd627222acc55920f2477a626cac912362b546269569158a4cdc7a88a76989b2b2c0188ad315aa246c56697730973179c0188eef185a12e248dcacd020e2b1c6318ad515962b0c2b486b91386290c503803115a618e448d87e90c9a586c3a7885b170a1bfc4d191dd1a26349c3418c4c9a4b38945644c63ae4e00c45658acd18c60dd4bba4c6395a6041c5638ac30c72246caa4490786f24c4c08348ff905231aa334cd2515a9119629c82df10c50216781835e801b15a4317859308aa0034560845f17e62b2a006c56900622b4c2598ac90c66270c5218023159a003448f8c2f1d9623cc4a589970316182c35587ed0fd2140429382bf17d100360188ad30ad22b243198593096602140068991133223cc739860b0d56140c219852708ca3d842ad400d95962b4c2b48ac90c66164c22a80350966270c5218a070fda1fa415f818f0e9a142c03286f111fe1b2c36484652f9e02c40068f3b238219a2042c03115a615a456486330b2600d42c684b31386290c81f845b123619349178857111e359404289371296268479d8e452fca477456a40858ad2183c305890702be0214270491b958618e42b489971322266476588f31ce600d42c9845f08c22b04633860f0c1602d40c18ac918c61aac0af85270ab6246c44a4c67959219c43368ad518ce2b12729cfe9045e03e2723c0d7049d00ce33d80330d5d0cde6178337006938ae36786d12a2d38467da8d2c9c1b07449eb4e0b82ca093a6efc825103936e607c87d29b6348842ca4669805219a26ccd0d92189363e402969496c71f945b14d8b8b1a36c22e2c5b90b89055601481549afb00bcb4b4d7b9ea23eb26bac0211f6d046606981189a63596cb1b4c378b0630da2dfc0210b7d1bae0178f08899f1e5426742f385e61baa67fc5831a61334e0b89110902b1614a7947af8af620520bec17d0f5d254e1948952931f1e0c4c74b4b81a62d2a30ece77121515fe3ca8e1082fb187450840f98afa05f2048c0f9012105ae0b5809082cb0594048417182e20242079c0f3012103c6078809082ef05dc04840cd819a0242064c0c9012105f62bf8090818b031404840b18162024200fc01f02f905ee00f817a824f007c093401d803a05ea092c01d024904ae00e812a8bc317842ef86990d2e0a72631c62f18c5333e6f48a7a99932c5c591866d1611331645d8f4e98c318cc0e14bbb97122eea620c401168530de80185da806f00dc82e4c359ade2b6a3f7d5470fdd309e6ef812697db03f42fa814c8b8b54c42e28d6f022a29e25e4c3f522652ece5648a811bc62bfa5bdcaf915da2b0c53d913315dd2dde5e48fc501212d8e96d953a969b32ec5924a698eee0904a00416d82da02424d7d24701ea0d6a4cac90b1a0525c62b38c8c92ab159c93c490b865a3a52473c8030df20edc880409f802e1e5c04f4019834a3bec32a80f90586006240ac0fd0cae16c23f1cc790df11ebe2be865d1df61d94a7782970a6e13d23d6c56f20411e3e3198e0a8e2322f416e46b1902a406234ac0970c1913b618a84ec8cd3183c305818308662dea2dece1d176d16262ac83e1139a3bec3fe45599002197c7c1451588024afa276c21d07d9138e3ed979d0d8a41842fa8d1b1dee426466644c1879e0c5472f44a3a2162d9c08fc11f27910cee669833a87db06341e78f9486e336e45d994c7094a35221a2cd6d13d218b48ab4295804212947104289893e330c38c877712a90a1e0e98bec82e715ec9b285ad0b62506c2398664815703fc70340a981a6035499b81730be201542f38031005e0a2474582870fb20d1459e8055050a0c34745830f054a4d94017843f0af60a543a680ab13e60dc43e7860d1f8e0fb488689af0b6a19ac06b8d131732268c4d387e7118e212c19e80a887db1b3c31190f328c60e26518871a815710049b2857b00f202ac38a90810e321ddc220880b0b6a268c06b8558852b0154142830f26ca) (ReplayFast.packedGroup 6 0x3a443bb827925620dbc3e482410fae25fc6738d949d472abc1108abb151e2ac40178e97957e3a443bb8ab90d9a1cc46618aaa84430dec1108aaf2e4e3a5c558837b0fc2179c0438a6100193a5e1bd8221155e5c9c55f827914ea180c01887e1157a179c5598de7155a079474b4221ae4e29d41108abe9d2f3a8c9814e91900a09e476b422584a60892742d33b2e6a11f42d94e7780d22c4a722c315080241bc5b44e258d9a531a6ddc1a3076127b66f18a8a929f1b143c58d35208609c4a3b8d229147426c66643658c720d923f3ca7f01c62bb220ec79103c3228c40f40d593da2ce420e80d5150e2ca45e68ae32f8e5fba06ac9ed16722f3457180d515ea4e8459e8b1f025a07940f087e70ce22c4c33585f1297d1f9e5e68ae313da2ce458f93a1167a253c35787e7080236ec68941e193da2ce406a8af5163e2f3457193a1167a3d4458240d593da2ce40f08b3d01aa16340838b130c72357458f41e193da2ce441480d50b1a041c58985690c722f345718c65160a2c7c0f08dec9b8b18e419b40ab86e602aa6adc4971ab532ce28e92b2880b10149294037905256343e58036818732ac77780c2979b600420e41e18cea19b40f04b51892e11a45e649edafc61072293c6971b89107659880d596a2107459c89ed01522a8406a878b167a149c9618ab896a303543c58edf167927b658980d50f162cf43bb841d1672100440589a118e2149c55c83cf258605245fc8aa115ea4cdc5434527883a008c59c40d5883a2ce406a8b3d163e27b45898633260626846388d6d0a4d27b620e8b3913da2c7c06a8b3d16a22a1c7a88b050bce1f84054802306f52d4620e8b3913da2c7c06a8b3d08024cdc9898aa106ee2ae404392c3001a3464981880d160a2c4c33591c911ea4e94aba8177234127b620e8b39163e035459e8af516963914b888b130d5b052c4c8452780462ae206ac41d16721d34017882916261ee458f81af001a035455c8d1b17922a1a0d7c829035e15046ce441d963e39dc3eb897f18522dcc7428cb3083a2cf42008d1913da3dec68992ff1016326c5828b130cd638942c082d705d2005c1b784a71da5107674283830fae2624739897f19ce260449b8c711cee00bc58986330fda595415f83d3083a2c14336856f03f61abc30788450d59107601787d7162618cc7428cb31462262c42589891ce61d3420e866b10460fcc29381e508561ad418185530f79149e0178b13083a1f5c4c08c710c661fb47428cb314620edc4438ab9064e19ac99c936b094e322c543441d9d0a00bc5898633110e2ae419387d7130231c43f683d3076e32cc51889891ce625fc61489370d561abc6fa81dd083a2a1c293801716a2129c64545279cee0b5c7448e2502ae149c3084e858fae25fc614898118e2527c742863303c132ce7488b0519662a1c09080990fae25fc6148e95167a27b46898b130cd6160462d84a5108d32ce7488b0503561f5c4c5884b131239cc4bf8c291cee4c840f28acf1d2a2cf42008cb325fe10ac40582df1c493a563c58bca9d231f5c4bf8c29130224dc6388d19167a00bc58986330cda15bc443949f0fda183c55c832708260edc94649e393c62a824f6c6710c6625fc4c48ca1185239cc0c58c9913d93a16567831d080e2c7c37d87d712fe2dcc7ee8e8493db39dc7bd89ec9d0b326c4068e770cf6389402c8a271acd39de3a78b289cc3152c2a286229763052457a4b518cd6005c34b945894a30bc400b49ed85d63892045ca3101161c6a4f1c72d165117062b786331d0a17022b9ca610af63efa2b8c6910d1a005a06ac0d515420f1418b8571162618cc5d8833a8ae30354199802f010d03561c18573167a15c45828a51162612e406a4573805e2c4c41483c5062e0e0c5288b05005e2c4c61189970e9a15bc43886b7286e1e2c69a87bb04820c0cb9089ec8ae30f1418b94cb2a9a18cc3218649162602a4a1b840720aa344c2b985711346231c469931b16a2289c4f18d6894a30e0c7778a8714a22bd42f3899d09722cf272fce1d1a5d36c60718db09c8b00bc0838b4b14c20354660c08700192d460178b3d14b6276c50f8a870c5a50bc2bd85f50b62499c06b89e91571047e5a885df0bb6048408f8cc096a31f345a885848087129425380429c4b2ca43a881da83771a1c0dd4d9fa14238126cbc9971322328461487d7101a2c543388b208393365c0e4801c9b2f54f40e4817a9a971dac6684d338d561abc2838d9697e710040c649c58d0610144064967890a2712334c0e304cd03b62a38f1e801b03b400689c31486281c0188ad30cd22fcc0268aa9133a259c56a8a771d6620ec5484bf380622b4c0068bf300462aa25f9c96714ee2b2c334803115a603b42608eb3152119a633485f717e519a60188ad3001a19a456180ed15822fcc2f78ac9158a51246998acb0d8a138c41492e51a322b52699cac900622b4c3348ac308be058c765899700622b4c076800d004655225f9c96714ed0916122871492cf2b240188ad30cd22b0c076800d00465ecc554466980622fcc53b8967155203b45699547159207946998999133639cc4258fb31a96179c3578ac50cea19b43344d4b933a3b42692c66b16f9319e06b833b12df084c4b74bf3a66e2a444b38aa90bea03b44e18a43140e00c4569883b133a2b524b3c00d0062008c56945979f92)) (q (ReplayFast.packedGroup 6 0xbc09187e3020d352e01783330fca25d43168d4b020e3dfc5a04d4d8e4e2a9a6a5c02f12ea2cdc9b28d4b0fc655c24bac02f0c5a1b144ba8b411afa35347bfcabf110e2d0a4bac02f02461b147c88b43009a2afc1e783150c5a2c947bf87e315f61bac838833b0bee25d41098bf50f4a348c7c1c4411f813dfe017804d02461b147c88b430fb65e748388afb2efa4d926a6c02f16821b143168b4329924d943eb8981185e31c474886f30de232141178455286a26ac934849f1a993a463a687e892fb242c1d947e3a6ca195c4be47738ee61f8a4bac02f15f61bcc1098abf0de2298422a800d09f20f1474889971d96231ca1a89751dde2a323b9c51d08aa18b4017865515f635f43e786c50dda041c5a08c43157e1dcc4aa8b0a988700441af80d718851dce01786551afa1b140838b4115f6115431687731887310c2cd47739afa2e543b98a0d005e195457d80d701c63dfc5464d7d972a1dcc506802f0de63e4477c82cf290235f459e4f7f94221f3c3648d4d2d3a17b4127861b0bb93d8e50894731de218a27b0c7d125d61612092cb7d182e07440924f5fa1e61a743114bd18f9e0c4c5e84f5d936e1fb45a14baf9422069c0d18baf09e6093a76dc0f30b653a4676d8ad49c17008436a854898cf0b3c0d1807897d328440bb86292d162efa085c10b1506378458049778eaa1b1c4bb40af815e026c64a49778de61bc44fc847508d61522491cdcf08aa1aacbd391c292132ed457748dfa376382a408c6c7222e1d74be286f1192a11d4235809b015e1522091c8df121225dc55f88110be211dc64981232472336c26c86f90ac244d2408c977157e237cbe788df121225dc55f804d020e204458c803116862d3457d8b3709662c940298a8d019e3d7c2f58be90b2a164c06b84551c92248c26a8561092e495ca4c8237045e01e40b595d097d32bec0f28b4314de27bc6178ecb1296265c35786b50c9a1fb462e866f07a245645f4497780622d0c48488df079e25dc5a68d6d132e436c54683151d2125de0188b43062a319a484caa7165e24245538b2f12ee2afc0188b431eba2d342604f5d967a00c45a18977157e2cbc5538f5d0af626dc2604f5d91be3ba424c86cd12ee520479dc90b0fa53c7e2bc8b6692ef25dc018802316850d4eabc8f02840f15e41a9823a819f2a345858b25201a081c6bd80cf00da2d0a46fcf1f157e2ba455388df009a4612796d78316793c7e78f8b3c9e57337459b4f1f91be1b1c553833315d21d5467c89f9230e1d1278bc48509163ba459b4f1388e2265277bc57d0b6216b407e8b6f2715248659b8107228520be0188b4315f62c2c53789ef14662cdc0838b191392371449646bf81fe248222ec0d7038e053210dc139232d08568e28d6d079e0c5419d80e5132e085410d8ecb118e21c422e86bf105d3b7600683c5253d3b6e71d8abe9daf079409a4e858af2179c9d285df03a23a12769c0f30b613b361628746971f0c9c5bb82a1171e37022a4c7450e92152427a4eb580ee14848e34e918bee2674748899d164a00c41e78b3d1c9233e423b821319760cea633cc670c5a26dc2bd91b498cf0f3c63391c49d47115483a4d799af2500274bc09b012e1a749114e91af9e2afa497c92f050e377a6bcc5f127ea11dc07c82011a4516fe57f8b0d156616fc5404d318d8a3212659c54b125d29362bc85e71dfe32cc2d949f1aefe4c0a313c5f52f1603cc0a645bf8ade0c54941432b8bce52342f385eb0bde16fc6f38a61001a041c19580868b7f379c530800d020e1f945a6862d080e27c468280a90d8a16fc69b90b10c4e1ddc5b589a3134e231c4258d310c86360a313cd0501521b143868d37002e15c4a0088f5149a541413786270f7a1da481d4d058b021b345b887831a6e15c4c03801686571b341958f2a99bb1e0c3a24cc781ea093a643c6d90faa3fbc38f8047166d2efe5df8e890c4a18a42a38016977f05d45df4c83a236302a490c361046e320c2d9835b08e23c0a1b0c35d12420d82626cd0514c12f762bd961f0e1213ac3ac86530c5201bc0bb4a8fa16a1bd437882010f4a1c524b9c90b2fb924863e789211e0521ae435859f9df60f942cf486b9ca621ac63c810107ce16d43778471010921ae4b9886b190e267e3658c4c92e7394c2da886b88f2588a2cfc65f1df631e411b859f06be1f3c78184710ded167e77d82370cbe31e42d5859e89bf21ac19384df1df619543fa823712e60d7c2cfc6f72e4a313226fc3271ca6337c63c8771020252646bc87d2868730fc1a143d58c660f52105c49f0d8a1c64934820b17b9124688585ed024233742ed436590362074208852684432a3c1108abb09be088455d8e910fae25fc6148365157e4c0c559436584422aec2488abd0fae262c42594d314ea088455d8e9109222af475187d70b3e2abc663898b10962604617922314ea2a3c51f89bf14062ae43ca86cd1e862f2c1f98017133e4b5c124890b04b2395c0f88cc3155a0d945554cc78cd62acc3198df48b3f25fc67381150ade379473689b3090a19ac55f859f07e63d0c55c459f822a167c1b744919d463a4453a8cc7155e04546d48aa909222afc13c87b689232acc557856f1ea612446f6459f8482167c55c4cc784422aec5478e97104e331a751c22118ae2aea748c22115762ac47518c5714ea045455d802f157e) (q (ReplayFast.packedGroup 6 0x279478b866b24bd0ce609180d303eb06dc2fa833903ea2afa19cc0311686048c0db85f10bea01541ba9805164a16346788ae9151a079459b891b163215ec06685e717c25d4456a88a117ba3f3464e41b7964a048c57d81b70bd617dc52c907f169a115c55f8b4b020e033a0dbc393067217bc0db899700622d0c5a68d6c836f2c2c5748afb164a048c7658d0d19b224840db8b431e5a2cf4530875d0f863a8ca0b4393957e2ba45928393025a17bc5a5882e87272ba402a8123157e0dd45a58b371692327a19ccafb06662c94838839283eb2cdc5468b2513de29bc2c685e70be233c457481f5129223a44618885067212dc1c9c03116850ce65468b250666048c12f8a3314de0794b628d8d254a0ce46e3842d07fa0ffc044838791820c22171c4f3121507d6245811516e6339c7a38d9323ce594c98f96e6817f06dc2fa858d19e2179c05f8ae9164a0ccc1e78dc707fe2a346bd857b0ee65d4456a83cf062a1f9419989ef14de07d459b82e32412392c06b82130b6a33e4238941b02de05dc3658b9285c7122c46188cb16e6339c656921101b25b120fac6c52b8e41d437a874d042639720dbc0bf15d22c943f28afb169a0c540db8b0b0bf604b41e78d6d105e265c19d86c51d9639f20dbcafb164a0ccc7779070817f1f942f885eb0bee2bec5a6907f16162a344248d6115aa247c5308ce7201a5de2041c6eb017e020c46283c5062e0cf45c58aa7124a289401582b318e24cf48c587ec81070b8c12f86eb017e2e2c01582b311b631c41e28317164a308c99e87ed057a143441f858f112a24e40db8083001207d41c942e3918a31c41e283870fd906de63883c50fda2e2c46d960b28a207d40db40bf98e24cf41e287ed0a1a2e2c15e802b0566236c18b83fb2c1651440fa818710be259405f8939036f181c04140bf857a48da041cb8b18e24cf415e83c50fda1434159802b10be22dc41f889511b60c5c17180bf02c2020c0db8a0097bf54f42f14b8b918a2ffa500d15d2c15227e35c8b008f331b1c5c546eb878a31c43f6933d118a2ffc109802f0f323ef43a6910f1fa5175637585d518e24cf406a88db0ba61d341e287ed0c5a28022c7c2bd113e163a500c8292742345c3c2881d07e6074cb05828d0e8e4b642a392250f251bae375832318e20f1450045d38dd631c43f285d28dd7175419188c5078a00bc0918c0101522f7c3758afb13ca33dc1298a1099ef00bc09180a916e203343c18ee91cc256b49ee8a8d21e6601c2fb84f328c52f7e191802f019a23141e2831717bd3006191802f019a23141e28317020e2f7e2bd8a5d064617d45468b250b1a5d4467845d5864623142ea802f167a0f143aa86c70de62e561098dd08bab31c471d8b950baa2c343f290a10bce17d4381975114fd0a1e7318286972b175446287e5062e458485086330bce2bfc2b7893917fe1adc1098cf71fa528063f28f5c8bab231463883c5062e4cf43f68bff067a1d34316821301ae1bcc3e686c50d8e16c40838e768ba7428471d4341842633e2191c8db18e20c5c5b483fb1ada1d34b059451051a0d0436c80d50ba610a41918af3020e1ae45008aec86470fec46d8c7116d20d0436c80d506460c5c2bd8d510cd635b4316874d2c160a3421488c5078a0ccc1c18d13134e212c2ea8a5d9eca16c22eac5f10bea5e24390944c864731c46b68b690e9a236c1fd960b051a0d0436c80d5085251442ea86d9118a0c5c19983830646557430390368bab0e0c25c8c711ada20143f2900d0e06344c4d188d3068231c46b688db07f651440c38b690a1a582c18b919f056623141e28c1b17fe435421b885703ea55da2e9cc71078a16342ea8149161a041c214c6cd19b90d066388d6d11b60feca28818716d2143418b919f0566231460d8c20856731c415985d312190ace1598a4b0682299c05280a318e20f141fd8d6d085218b44748c2914ba035c65b4a5d9dfe293c6658a56944333e40ed4a018c0e24e21a0c05d00b201f403f805b00f60d040828799918a31c499e86e717fd0d061598a4b00fe01f403d805d00b2016c4628c71078a0c5c1c1879914a615ec99e87ed0e9a18b41a085b508ee2ffc52382130de61b143928a3c8683035c1a082130de61be436395628f3331c42e9c3c51846295a159cc71056638ea2c7c6e123490ace6388639121a4cf403e807b00b2236c46283c5062e101c19e960b28a203742c781611272225460082b2860300bc50b40cd805e048c3b9862d00622d0c0668afb020e046453086eb157e2b5418085f70bde2f7c52e4301805e2afc0188b4314c213e457d8a8d01c63b72066c02f02461dcc2bd93650cae174c0548783266e1d6c87586cd14025c1c510964303de1e643e98b9f0c3e030406683008ba700bc59286570af600c45a181230c5a174c2f88c9306f20dd45468abf03ca0f3c5ca8d4b16163a44768868e9d230f3c316890b1afa0fcc3474d7da6ca577490280ad17f5352e2bd86570ba617c4017812326ca324c1bc8375172a00c45a18abf079e2c9454685b92ea2371c56a83f312161f4c90281770daa2cf25cac469263216ca2e9c02f0ee6174a4bace4300aa60123f1c17707651dce0178975166e1f8c5a18655172a196c3b98107046635345a047e3805e3bd40178975166e18b43f18b411a962afc3eb898118e23a446428d4c8fc7) (ReplayFast.packedGroup 6 0x4bb433583f31e85013e5b8805900fa2bfc2b78b710f2a1b3438a825300b22bfc03d81150e261214120805b005e171c496893511ae25e41b68f47009e1f1c5598db906ea42841928aee80fb01ec5b880590c66070c03e826524fd01f631981c3129631c46b680d3155d01ee3ca86cd0e2612145b8805900b600bc53e8a8114fe2a2c33680d30b8229d202ec66d1ed9016e3898cb3125d016629397a0809f1b345b8832712162acc02780bf005e1e54b018b0d0e2623d44978017090a112457f8b23082615fc2b78f430e9a19ac7558b68809f242c0278aff0f0623d2027c6cd009e016458684011a26268c4698d0d0f6e2f9c40293371ee6121438c82411696560202cca61189a4cdc1938a81114e2aca027c0350d9a16e440289d7143619ac8068a61189a4cdc88c8327150253d455986311645009e01a802710a6013a01ac05b121a016401a8a4f1ea2295a02dc059006a293c05180a70ade028202cca57006a293c3548a67056628dc082810714a60be4537867f14962124535863900f601f402d807f00b2017451e80a51476028c0538fa118c625345238ecb1a1a17dc0288163197e470a17cca37020a292c4248a6b0d52299c159810714a618e4052807b00fa016c03f805900ba28f401a8a4f0146295c6318829075504163548a67014a4cdc51d40a194ae107c44e403585661aa453380a5147600d41ba8379147e28dc0828a6b22f2041c52980a114ad04160528a3b0d52299c01a8375147e0c541bc8a37079e041447688eb118e31c419e8d6b01ae292c77f862d0fd900d63548a6718da295c15986a914ce029451d8a4b020e294c3179655129a252c0188ecb18e229ac01a8c7f029235b406b8a43076e28fc19383308567029451d86a914ce0acc0698a3e85671f0c1598a4f109229ac3548a67014a28ec051840127be4bb447588e9022a0c8c6148a3714860b9c99b82f88567295c3e1884914d6029451d86a914ce028c4508c2d147e0c542008105079e23b4159868f118e294c31686430b02297452548a194d61f0c40286a914ce17bc2f38a3714962d2cb338a3e90931aa40188a668f87029451d86a914ce028c0538a6f121a295c3e18a6b104a5e746e18a37147e02846358a4f083e15bc44e47c394de1aa45338a57121a18ccb9386a914ce029451d8375147e4b4c08244918b0a127c24846a994ae1f0c4868a6f0d520fcc3eb903d131219ac7398e6f2caa18cc535482f8bca11dc5c48eea90231f346518584810b167c2da847908e2004404247c388021aa23b9c99f0b691c7611a83590f9e351c78146a9a4de589a2c7c16b00f1107e3368675121904d665a81348567028c05386710c66107c3f6426d8c2e089c07c40a5814a299c03d807d00b601fc02c805d05661c9c51e40a5814a00c453540a18142028c52585690c5e36c2082c3cf2de102960828a3f00f601f402d807f00b201741598a3d014a5bc4b1383b7077e0fcc5218327080229bc01b8829103e20747c38ee0814b01ec03e805b00fe016402e82b3147a029405088ed11561c8c52d858f0426091c136458f80f601f402d807f00b20174510410580f601f402d807f00b201741598a3d0b1e1c8c082458f879e5bc44758c7111da231c3f2807b00fa016c03f805900ba0acc51e8729148e35b43169105020e4282159c07f00fa01ec02e805900b60acc0ed442d88d216b2211cc111af21e948b543eb821a093a17cca6114a50ace2168a6b0d9a0acc53383eb14b61d5472484550e62291c1088cd1149e292c4aa87d70c72262c486884b05f10fae1f582b3885a29ac01182b285f31004b1342b385661b3412f89e505f2369a159c783147e10b453586cd00fe01f403d805d00b2016c22b81050e3a1aa41598b790b1d0ace1db80a5014622a445682b311de290c73383f308451c7602d805d00f601f403f805908ae04142168a6b1dd227945f784490482242c2c78a43010622a2354c05b00ba01ec03e807f00b2115c0828783147e10b453586cd13ca09042c788a90566290c1d98bef0e8a374c0b786a28b1f087405280a104d9115e3aa8428885b10b452d86cd0eba1bc422a91170062299c22b8ef91d8a163c30383df19be18b42cf851d1496198c4aa81a5149e3d84bee4607a22e163c77c875d0de25f144088511290e3becb11458f8d52583a22bc25f085a296c366875d222e27e466e442d80620fae3968a66878b11a42d943938d9a129438e85db1c1a177a19cc6c716d90846366926c83eb241435741b7965e048e05f8c87168103666a68b36819f4d947af40cda01a248a05fc0bf02463c2459e812300622d0c592825f13de28cc0668b19136e07d454680cf036e079455f80d9079e35b4347899113363b441fe831510960cec2168d8d0612084445c88bd043232f44ea8e2283eb048c05f8eb2836f00c44db8b43019e471455f40cf824632ac06740cd824602fc59280cd0af616c406b81b715aa559c27584f303ea2a340f28cb7157e040403c8375192625d20fac0311c861ebc07983eb1ba601e41879644836f02fc09181b71d662a320dbc0cd017e15ec2d88123017e04b406b80cd00622d0c5928c2d23722afc88d8bbd079e18a490484f3118a3cec4758dff1d9102fe5928123036e16342fa85f119e22a3457481f506722afc0188b43017e5d446bd8ad5019a15ec0549575177a)))) (q (q (ReplayFast.packedGroup 6 0x3792040c003145632a42b28c552281003e040800f146600f401d897f16e6366a040c00322d900e66518718801f000c515803913fe003c3988a0a801f003c50980071446020450f86c5128902060018a2b00721cb44ff403f88aa17b41594039801e284c5078007144600f401c803b007e280c0408a0b009611d44fd4081943600fc501800f1426001c5118a0f000628ac3c5872b143e1b14be890430d86149c9e88bc5179628bc1e18a068097127c2f6811e807f003c5098007144600fca088a26807f001c51180031456282c3958a1f0d8a08d43c580592085003e50785b9000628ac62a80de8007286c0018ce7010200fc5094003910a000c5058081142600f401d8a1b001e27ecbe78a03062a0db446a8915007f00ec01f85c903f619d4025400f807200ec76b4003801e02045098039007600fc50d8003146600bc4148a172e6615bc1d589fb0b8624d44468ed6800702040018a12801f286c507800f143e117c0408a130ace00ec01f8031145e058c48f8ce70b86251c1d5804a801f1aa4501800f13f6283c0408a13000e288c2718031105228bc5198c331435012e1808a32801f02045098a0f000e288c0258a1f001e159c01c803b01c604cc4428ce72281012e0408a13141e159c0038a23007200ec22f804b01c6280c39780d313fd02060408a1f026a31945058245094627ec09a803d007200ec6e18a0318d611d450744a3826a31945058081143e17bc3ef82458e5e27fa09ac031010228bc0038a23007620a40118a331406091450b813513fe02a468284378c5a3b8a09ac8291466020450f80071446008c5018245142e160412f872f141638a4251837a8103020450b86a9140604d45198245886e234c4d19303143504d63548135000e288c36288290f1631ac1224081800e288c0268031145e00bc5198a03086e23442ea800d0102298209ac1350d52280a09acc6d026a285c5308a071a0e27ec50780e3062e00f401c803b253104d650d8d0713f631b45078039007604d4494888d0d52280c07181328d53001c0268a22826b001c511901d001f01345014007800e284c09a800f18d6283c01e8039007631943ed8a0b0bde1ca44fd89ff1b86280c23ac31528850cc640e881b28b6149a09ac13513f628ac38f8a1f0fae25fc5b986fb007a00ec39287271e8e282c4ff8a0300a2281209aca2b143600e401d81e502690c8637a86f90f9e1b2c3648cdb01ea0d7a007c3311406003c5158321145e1c7c50f87250e4e282c4ff88210ece08d43e791530df25c74507845508ea200c3168c428643003c515871f143e0c84507800f145600f401d86a91466100462b836e8d5300bc50b86390ad2003c515833114061c9c4ff82350fae26046178c710b2627d43f44321801e28ac1988a03000e284c01d8ca90e3e287c190897f16e636d450392fd0e4a267c50585c78bca43a22a1c477133e16ca198c32112fe2dcc21b4321a2da003e1908829001e287c0188a1b145e28cc01d87210e46282c4ff97c713f6079420092ec8643003c50f80071426280c390872314164c3c4ff400f86620c840078805000e284c043800d144e1d547248cf913f21b1c3a287490f0e110c64a858113290c861908031145d0c861908331905228ca190ca1b000e284c37d8321142e16040838e4313f600f401d840106de234c476919d144e3ab40064321800e284c01c803b1a1227ec5d38ed6801f001c50986fb001e1664501400f800e284c0188a2f001e28cc37d8081141e041c50b8639006228bc01d8ee2810300c4517803b0bce15e421b83151dc623441e7862d118a2972007c00714263bbc4fd8031145e1bec01c803b005e285c50d863303ca166450183211ad9001e0018a33000e20a41988a170ade00ec01f80070756172c49a88d7111a000c5198a1b0072003c4ff872914165f9476b89fa801f370c21b8a02800f28ac38f8a1f000e1d545134007800e28bc38f8a1f0e4e27fc3928a0b0662285c0078a0f19a2454c35b8235140602042b7914081030cc450b856f11ed003e2dc80df0c7224b46178c711b9e115437c82351ada280a003c71f143e1c9c4ff87251416000c51985b9007a00fc41387670ffa4a2435b8005141e037c49889610e161ddc40d90b3103a1eec6fd854114a100168a982331df5000e1988a170ade00ec01f867f0b9624544c4916d007e0cc450b856f007619fc2e5892d126e31c40408007000a000c4d48a1b006228bc319860b0c1e150c7a787ed0ea21d3c0c2800e8a870cc450b856f007600fc33f85cb143600c4517892d126e31c44d4841f806a18cc7a787ed0c16183c15f8501030a30821d5c66d14350d8e17c9286866300bc5198a1b260e00bc5198a1b0cea00ec01f85c886471f3417cc6cb0d923b6a159c6c5093e330c38c84d11a4608042a185851a91099618f9374820b350c1788c74814f00d467390e7022e30a44b8880d05d60d8c43640a5942205b412740a39ea62aca050c2a1053205c40b384e900f101f63908b3280f700c458a405d9226138202dd4b71b1d013eb46804e80b31bd42208bf4809f1b343ca805b16e21c54129805904821c4c242802f00f6013c5848b23162e33242b7805d0386378c55e90a1001a03e497e404f80f61e543668713090a1c541208b7100b200bc0278b0d15fa25b403e807f81a62ac203ec1e51eda) (ReplayFast.packedGroup 6 0x2e2e04d80972df52e16860824e96db026c3e9932f2be92d8ea67966a96bf11c4485482190422aba5adca8115fe04548d64b498d3a005ca57881e82a303fc1b985f300a259dc9b18150953b19743b684732c3909b63e8826c951f243c442436181fe0dcc11a836094df471c5d2925b0ac5296e52d80f8841f11e41074a6b9ea237b455f8633005e2ac21c3c089070d295e52b97aa94cf2a146308b1094c74c0c70e927a84ff11dc290851904fe454a063c99d018d29760278b3a929f1b14b9388290f16253c821853f1735296e1298e8a94b31b145474a57846a30b41ba8d3d0b520d8252ac7cd26fa03e2529c8cd0ded29469818aa6949f03f40d44a4383a2355a51ecb1b1bd22a0a506c42b056e2392423c5f30b6d1da67ba8b128e1f05dc7b144e78d921b2c078438597121c3a107c7690df104fe0c9889c827315ec04b8175041e00845218139064e27840e9862b08a21f4a09cca43041e00840ba857b027219548798d631ec6139c51e938d070904e6521820f004228340ba857b027e04e43358a4f14a2268463888471ec616b2423c62d108d29460178a4a949f290c0ba8097027200bc09f8a470cd602fc506857b0bea10fc52790f30c5a3f9c39d4a4f9486083c04c857b0c3224ac2da8a3d00e64c6209cc09702ea290c09f8a47005e02fc506820f013215ec6b1862b0c5a195c495813916761cec4c88a4f0bea07bc0ea83f32be5293e017873b132230a406a80bf0af616cc06b82651a32421c5594a4b9a2602fa09cc1270bea04e43f04a478af615c48d093a4827f290c5068175012e15ec09f85711ac64684316802f18b6043452387d7130225fc6388b730e762af46208d88948f2cfc55d96091d9d290e107857b06aa13cc36990f326ca0a64a6682d324ed04fe0178a0d167205d409f866b287a358c3168a3f987a1cea09fcb391476035409f4a3b988230ac5a1413f967230e4689929b157d04e609f81390b65211e59d873b81aa1fa2107c175108e358c32a890b2c0e00bc51d882d041e0a6434a82cb00ce15ec31587d30e761eea51dc175108e358c32a9607005e242c902820f05321a541ed83b7039e18b42bd80bf083246e412780d70b4e03cc06387ed132230a413291c51a322aca423c20f121615ec0e981d12bba290c879420f8af6242c04c884703a605d41da8cd3041e1f4a506c57b141a28fc51d4a4382ea0ebc90284eb2ade2ebc03c4a3f947e1d545bf806f05324d9251fc4710d9200845068175012e278419392332c0e28f601080970af64d9415290f30b6a49dc273938d1bad28ee73f899519a528360ba81d32c0e15ec51e8a3b02ea074cb0381cf0af6528c2388755121628341274a3d82ea074c6b196070af616ac51dc09924665a843648846946f28440bb862894671c2492b829902ee0712517c2b310dd28ae5908b07286619b40178b14944f15ec5df4a2583c607746778856924739cc4914a23822a281c510cd7b16190176032805c943f30d45884a1b92f22bfa4dec9bd16051f1e3e38ad8942f10f444ac8391129284e1e697c0941f2abc2b78ab0913f227c5814a0b831a234c49848319062215a503c4010f6d28163918a9884cb273c58489d5155d000e0018264814f000c0534035806a3082501c003006a2fca500c003006a37124ffc003006a34ca10ac003006a0852232c03500061192276c035000613b2358c003006a1ac21f6c03500060fb241dc003006a20ea19bc003006a0cda1a2c003006a0d122d1c0350b4527ee01a8003228d0556001803502a927d60018035182527a601a800318091236001803509192756001803513d126de00180351a3d077e001803503bd26be00180351a7518c601a80030c6126a601a951e92f7000c01a8a6292e300d4a154965800636b24b0c0031ad11bfe00186fe928f00d400191b29263000c01a8b90925f000c01a8bd6924b00d40019618857300d415c4921806a000c6b3491b800600d4826418d806a000c0c64913800632f2486c0352239241601a936e8a67000c01a853291cb00d447248f7800600d483448ef80062752465c003226d22de01a8003240121a60018868915b000c86448ab806a427a454c03500063662453c003006a417a450c035000643d244ec03522e922360018035208920e600188389067000c4194837800620da418c00310612216001803516b5219e001803510cd218e01a800310c52106001803510812176001803510b902260018035011120fe01a883e90bf00d442f4065806a019242dc03510b521b601a8b8490af00d442b485380064162424c03516bd20867a88a748f8f3d4453c47c39a1a594c3908a828f0f336c696470b8916342a37ac72915cd1aa655287291669170e01a8003139e2abc54b883b1611128e01a8003156a54744ed8a9d1a762cb223acb630fd10f16b7c8a548787175c2898e0a875720741da81cd1dc10c061ef920b1ead0ace18e8ad085631d2c2a38e7a848b35dc56641c99e9a4bf20a7c6cf0da246ea09ac5ed0bb504ce0e485de823f03c4b4e814e810317b44bd849f1356177c368969c807b00d400188db063a2dac689840721063f742078539208a022405c88b7056100ee1c68395030a1a92007cf030fa217cc07f83c4800f3c0c4d74003800602040074003800628ac62b8007144600f401d836d06262e8c51340df8ade)) (q (ReplayFast.packedGroup 6 0x2984526857b027219ac88c8983237201dc3ad9643177a187451981770c5a028c9028d6d07e6265c4698d89238a043472347bf8cd6293468b900d14d2003453087db0be21efa534ca4d0cd6345c80680bf07060fec534831d0eee1e0ca618107134215ec6b84a698cd6293468b80bf07f640343ea831d14d2295c6e180a30baa2d2446888eb1342041ca1d90831862103c64d964d0b7609344338b5b13aa21fc5139321183d29a63358a4d1a2e0efc05f8b49287627dcaa5830311a229a43dd4b4987061b344f28bad048206fc2aa842911a229a63a68fe094af2a6c5138a96949b2c7c5828a278cea19b405f802f00f5288640f881b08261e445a447bf827215ec88c91b913061d6c14c96430c3a1d1c3f190f70f7d25e6241837912f125c64c0897f1b422dcc4b84a0595ba59d458e42e38af61954b44816f24360b8c51344a189423c9a4e8c65f17ed248e32f8edb0fcf197477d8655271a4de48cd432388ee0c8c668472f8cba3bec32a82971c15173e3e685b08b9b158426c44ed81f216c2055c05106e63d24055447b87a24c447c441058f16041416640ed87ea2b1a03fd749264101ee03f8a9901da2c3c3ea872300f62c4458b8cb301da01fc0cb8a99161e1cbc56d88292fca29fc9d08c651e4a1f5403d90a115da08742e64197840e2c320bdc32706b60d646c881c50d2a37340cb801d02f603c2103c07f040e003404380ed161e1f5403d8b1700462c4403f8a04840f02fc3ea807b162e081c55880ed161e01fc54c89d3080213b2103c0bf02322bb40768b1300fe173c2f88c9306ee081c23d8a7e8b9f04645768b130b9e390c53f45cf864e03b43ea807b162e02fc011811915da3f142e78f3b1f9202447a88a4d15f9173e2b28579239203e457e928b181a287a08cc7d500f602fc58b858d214203b4587807f1532274c41d8ab1023210763918b10819b3b2c686892280ff1f5403d807f2142033203fc9d101da2c3c03f8c1115b63bb403f8b0d18d6107457e4345a44a30d477f407f81da2c3c1a28ab106ea173c776807f068b0d1457e80311052288458b441d9ea21f9c05f4345819a18b44e991791dfe2c5c06b882913aa02fa066c0cd15da295cb268a7f068a2ac40188b1718d62bf41e78a21161a0794ba8841d0cd6394252bc34515620334576803110522c5c05f8b0d079e35b44cd884b266e29fc2008fb293a34cdc53f45cf8faa3b9c3f04345819a2bb41ba8c6d1b860334576837515fa00c44148b1726262c346bd8a7e819b295c4e88b17161a0d1453f882914d22c440698ab11ada265c4cc8ecb1a1a39cc2e78adb0bee012c0668afc8b9f274458b8829017e29a458880d3156235b44cb8ecb068a29fc1bc80ed161e117ca0b85930bde173c3e2921c94d303b45878c0f068a5f1c53f4a57868a5e7453f4345868a274458b447b9ea22bf21a2c34515624e6c23d47e7809e2c4a23dc345156211ec0698b1088f70d14558847b15b630b42f5900d0b1a3c94586837501da2c3c35c8325129637a223dc345156203b458780d31dd90d163ea92a100f62c5a076c0ed03fe20a405f42298d8e1d5437986f1045211c44858db883ff274c0188b17068a2a6420081ff009a2ac41a3d2c30d6229a440541ff83fe0d1454c8031162e2c4423d83471a121f9a23dc1ff068a2a640188b170d7e1f9a1a3c80500622c5c0ff8b0d08022bf466589a118e2268c686900d21423c946b68a1f2f9e2ac20ffc031162e11ec1a3804d084607fc558434788f600c453f834515322c5c58883470fcf1f9c558496f93f2407a3f3c9d30c63100412386b0868f00c44028b1714422bf42bc8c6d196a1f3c7818347189d11ee0188a7f161a2c5c57690a12cce2ac4318822f00622c5cb338ab12a860034193847b15fa161465a4345868a2ac411a863199f22c4a1a2c34515da00c458b86311dde2bf46198b0c8c630d140188b1713a61f9c4ea434592de4cdc02a8031162e07fc52b8ab083ff29fc20089d306660c543188afd03fe179c837834492df00c458b89d32f8e32f45588401062a27541f680d712de1f9a65ed7c714fe00c458b880506ea5d6c714871d161a428480683b7196f079472849d18faa01ea076c7d500f6274453f80ed162e32dc5108afc996f03b405f89d1162e32f455887db14fe3194635832b1e622c34aa18585196e003265eca7f13a618c44ea8afd18d61f9a659c0231561274665989d1162132ce8308adb2f3a32ca20ec00d2b1a107440d49d18fb617bc27140ed96261d5436380ed0f0a0cc2143c2871bb103b668b87550d8e1e1440e80ed0e850a1e14389d0996f0c9c65acd03162532ce3948a98993f114c4854c878136025c34e458b8b163f22631caa30e522b92630c6c522621bca3c6c937125917666618b7d182e1e342ec4c5b94f22b64ba88adc98af2cd458e9461150930d66759196984311dc26a84d90a7e3b0c7f99286982720a45f586050a820b32602c247176e49ec1f99585017d300619382a11b711afe2fa83770d7d2a3e54784e097ff3b3495d4bf5a4ee1a825f9c65d1df61fe47a540058cbe00125f0cdcb105e001663c800497bb03fc77d87f917352f5e07c85b4856b0ad407c4bbf8d2e5e8a5d7c24714c521962bc8864974f026c3c8925891fb01dc47e4ba58d8e38425cdc37328152e4604885b08d7f03fc35f93c301f1) (q (ReplayFast.packedGroup 6 0x41c6f3861d019a5f945408aff0b1a041c03d889913ae2ed408a8de11bc64e6c496893526aa30bc49b88d7092a01146e7860b0c1e0db41ff80db01c210cc18f889502bd04762c68105020e379c06689d7023a3d14be38377153620ec559411d820a2bfc2c681071502201451141058b1a04746f388990c3a03340cb8b2510521f6c83082b9098604149cd8908857320a43c590612dca1c4c40e86b70da20fcc17d85bf1b8609620cbc11d0b1a2bfc4028b4b0a2a2aca08ec58d0c3a00bc53080bf169600342fd8ab2819b275c2c6811d156603345408bd5041202fc1168a61032d08b62c6826700f508262c6802f0875033608e8ab30b1a0ae44148347041208b4bce8b1d019a2a6c49a831511ae301458f4209857220a4bce8208868f20a42e885ef163a1f7c01b800d0906174c46842b9817e1aa42f7811d10a22acc4eb8401062a487435883ed1c8a0ae43708b1d163608b608e8ab313ae08b427180bf0d523bbc54d8401068d1aa608e8ab30b1a2bfc30e851514c200342fdc5d32a1d145628a807a89c720a42e884e2845b04742c6822d0ba25faa116ca81156616341168a61087719a403d422d817e2acc54089d7032f24bc006411d823a013408e819700aa5eac21d41978b1a041c6f3807b13ae04b468480cd066e24b208eca050b1a047441497270ba21f6c1bb85fa823b16345a540cd8c3a0472063c22f1d8d016e0ce81ee80b300c4021c0c7032e2a2c02197c700b5010e5918043018e0164335822d20fa50f202dc0c7032e2a2c2fb805916862c8c02d804316962af457c86a91612056c5698a6121420332354c043018e11761088b3a819b0334689419780b22c8c02d804316962af457c845d032e42841168e4e8087016c0218b09020e0164591822d21422d0c3548c411995010e02d810700b22c8c1168af9032e15a40218b2d166a1ae45a186f510e2268c620880c8deb0c5455e8d0914b91aa64d28e731346031c02d8af9019a1abc2fb912d151518ee4968d0d185e268c6e7859508b627d2066c9a3019a2692313c171075d0a564d0893713463b2c31d85950306183a081c9c505d62212063c05b00b2031c081805b018e0a5402c8a61169620aa063c0c715ce016c57c8043165a01642f78b09287a189c59a81071b3d189e06385ef00b601644c240c7818e340402195a315cd0a560218e9a840f32c4431962080b7016c02c80c70bce10fa0ffce5f2105016e99b8043154a2cb402d87231669016e98983770bea01645a1808715a62a9455e83151646016c58b87af0af655d459d89e51ba6276412c405b975e298c59a8b791675010e0218059087e0164021943d16462d0c58481ff15ce100414a8abd040e2a9499b94b71a26016c6888a6d1346121459a86b711a64bc438c429580b22c8c0218b0903fe2b9c5a186bf296e01346888b34840f097c591804303fe01645a18abd062a081c59a86c509c6333452c82411aea298c5c58b1711462f1c2fa87af1725081e0ff86f480871aa4026804315162af45918207052a117602c8b4313da2be2103c05900862a2c354804d157a2c8c103822d08ba2be48508e4e88bb010c14ac5e7018d010e354804d157a07fc4b18057164601645a185ef0fb6296418a84550086081c116930314c629144d18241021a231ca008a310f4a422c047821315f20cfc22e8bfa80870a542f786c51a6e013402b85811382352487180430c4e5bda354c1ff15ce1aa44b1ceef12c6297602c80c70bce041c081496380b23bbc02680c70bce20ac530810286c7160408386c516cd07fe4b180590bd6310406381ff0af211dc1b141ffaf9e2af418a97c7154a01645a18b2312c62be40438ad314c207fc1168baf0ad229b459a86b70511258e4b1804d14d21b645a48059287a2c8c55e831515f22d0c58489eb1a32021c52e885296930164be3843e94d3108c4b14a5da142298456949ed94c25d740064963966a01645a189630bee5f1cbe78aa5157a091c18a8b2314c62c5c08387af19b60c8a4b1c059087d1a666c08ca51b690bd617a8da680b320a402c802f182231948508b0912c61a645454963a0c2016234ccb23005e070c03d405995ce1a6402c8b2d12c61c8459a496394ba1a6634c916912531e2cbd08c8718251a666e4882917d61f2c40e974b0a4d1746414878b0fb616645f587cb0d3217440454599905231d2153c02f08220a7c6f787470a26199a071c57927c2531a02cc59900b2013455e405994d23bbc54585990d8a00bc03d89ed15f215a459190a101c60c544b191f104260ee402c8ad31d2a0a9a2ccca691dde2a2c4f68af9005e2c8c03d8b350b322af480e8929189600dc00683b92b5929a6017807b13da2be42b490a119922974a72892d185e4e6c414979d2e0927b6017807b11fe2c242b78cc9266e27b456982291675295e643882293c3025c20989e0949b1b242c192fc94671b247524a2786524baa4bad5750d8a377230ec61d0f7e20a480640e581ba0394418461d805e02fc30e800d12ea008c05185d511a24ccc12089e5149925d60178a330c3a003405f8107266e25d405185d511a223ac5ad8a27287d25d65198107266e15ec30e866b06ea5d6c4ba805526ca5eac5268fc924fa581ca6e95052d7128ce30e800d063a00bc05f8a57010e008c083943b2a96234463888db0af60fec3358d508c3b) (ReplayFast.packedGroup 6 0xdc016882900fe31949cd804d008a003406d8d170f0a041641482c7065e1e4a06dc6432e9e265c63f40cd90523c3451087931dc2157c166407f805a20a401b858d00fe368c4ce407f805a03bc0068829006e3474026802f00f6011403f8bc9150901fe01b802d10523474077800d273600bc03d8045018e1ca403f8a78818f2f245394037805a16340638037019a20a40778c65020a2ae2066c037018e00b40228643133a17bc94e802d005e01ec0228ecb118e407425b821319f22a1a01bc037018e0134016802f00f615a4022864301b60c5406640ef9052037678687cb0a4e078206dc829005e01ec35b94371a2e1e14335852706ca0cc440e82f72a8e1d343a587f109b645fa066c02d005e01ec2b480450c86036a01bc0c7009a00b4017807b0ad201143218ab7156a20a401b8c651f8e0b82063c0cd018e04b4026802d005e01ec2b480450c86037408c8ab7137e5f940778aaa82330114026861d005a00bc03d85690c8635b41e7822d0b82265c4c889991ca23b2c68688f31ce607740b1860b0c1e3e845a985030a5e04642ad9051122e223c0a140dd955e227c84e40c7819a0134016802f00f615a40228643018e2c0c4e78aaf10525f94bce8ad9042a2a5a063c0cd0c3a031c0bd804d062a277c022812d005a00bc03d86430b1a20a4bf2979d15c22a7c13385c1079e338c50080dd090e0cec4a590bd13f505ee0638045019a04b430e802d005e01ec321817b0e1600a4077417b808a1b64096802d005e01ec2b486432fca271c18a8d6d1402265c496894b1d9605ea063c0cd025a0134016802f00f6011455b89bf01de2aacbe380c7157103be4e48a011259033630e8045019a03bcac58aae81df0334104802c819b0134016802f00f615a40228643150a29d418a80cd2e6e2a0a06dc8712539033653a8315005a00bc02286431ada0f3c19d834101b5013602680cd032e163417d861d005a00bc022864301de00bc3ca86cd05720a2438a404d809a03340cb802d06f65c9a066c1970b1a0bec30e802d005e01ec2b480450c860c7c36c86c5009a03343348d6d14fa265c4cc83151d963434739817b82f621c218fc02d009e065c17d861d005e011432180ef8e76266473980ef24fd0bee2e8802c857300bc52b871504b24cbc4c342899c9a3a620cbc02d10525e74830802d133a17bc49440db8b1a036a0bdd1c319022d5c7d04119913e470c6408fa1228a26c45ab41058d8e1d54baf402d8b1a0114016811914c2003408380bf0c862d2c0438b992a92551c203861d132e26444cd93171dde231c46c884b11523a82065c4551d5100b602280bf020a268463886710ad224dc06586d902f600b420f417b820a268c76580450ad25112082c1050089050e05a818302bd032e0658045017e16343218143032e0464530817b001a3b444cd8c711996212c15c828916020c74990858122422a0a15cca611da2003405f8ad9063a4c842c0912114f10a260228643017e032c0cb811902f62664739899111b2265c765858d14c23b44006814308be32646938f790b26166c3e4856d077e0e3c1c6818305ca06f60b088911109065e08281438c862684638817b028601ea0bdc58d0fda041c5308b4b2a8d050e2c68643017e268463887ed0fd20afc49b89a31d9615a4338860b0c1e14040c2817b168e0f3caa68aab001a2d2c0a1417b93b600d20a1c58d0c8602fc4d08c710ce2180c3f683b7134a39cc4d18ecb168e271c57083cf1bd224345558a7915b23bbc09dc37702f5032e02280cb017e1634083807b0ce2042e6898643134626844d28ecb1ce6302435781e51401036e29689968197036c02280bf0fca163432180cb0d8a2d2c085861d0b862e642b38ce914c24b94496807b10123d54889410b8d8a319424f91391c421c643d28ca28197036c02280bf0b1a042c09d849f0196330c774807b0eee03543c7410b81b612cc022861d0df602fc3f2858d0c861f545a585c309462e642b38a6100f618ec88981fb090a16ec77480d50e7636dc0a18df3132e03748fd89fc820b4c0c05f40db8b1a036c530807b0216011408280be81b7042c06d8045017e163400685d31342065c52586710232041c05486cd0195065e08580bf0b1a174c4d0811d8c3a344a085c0db0b1a02fc02297c70216041c05486cd01962d2c410410b80f65f1c02280bf0c86042c3388e2714e9042e02280bf00f65f1c06d858d169630b41ba85eb0ad2190c2c681bd2606268c4d08d0d064a1ae408540db808a02fc2c697c701b6065c08e807a832f0d8c083804d10410476be386430ce24c0c4d089a518e239cc0a48de9076e29d41ba871c81b7011405f858d01b60d8c03d81058c8603863568d6c81b702fc02286431ada599c4c88e3714f9033653a8aaf19d224b46f040c7805e25da022c0cd008a38a42f5899d0b1a036c5598b4b06ea2c7454d80c70e460f0458d40c7819a011471480db15660dd454d85eb133a16345a58b1d018e1c8c58d40c781c20c74006804501b62acc0638755163d031e06386f281c3163406680450bd6267406d8ab31696041c03d85691bce38a41ba8a9b163a02fc2008bb7163e234463889392d36485435b86b9064e1d343e98b1b08b23b1a06dc0cd008a17ac4ce80bf0802275c2c6833313aa0c543588bd52f8e4d5409d8288808b0474592858d020a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x163c3eb897f049301ec58a8b0d0daa30a45b98d2f0aaa2bf46548241049229243e9458f80f62c5458c87771ab115263c18f208a8719ec4bf8c2916e614b67ee89208a3f07344f0451b81aa4b6a24ac72b15b50d5e92b84790dee08bc1ab8bd6885b03e421684948a2b0b6454c44ff81f210b42414435908210d214dc31d077e30c47ff838d04820a6a012c3cf0d620c5401244edac2e1522271d0832526043c42444cb862a3f72050c29f0532028400b84e524ca163a1fcc51b188d0e1e38f8b1085b301ec58a87310e4e1cb456d8b11019e2c3a134c74f10d907ce07c8c7b09050546113835709d902ae2f980ab02a106f611a82fb09fd06e641387671756479428e938c835b04444314189816636d20c1c3b9062e23b447588c711b60cf41c690ff05ca06e405a8183037904be1dc8317134626844d388c711b6212c6bf833d071a43fc2138daf084a09a40c482d9035a4372068c3b9062e0e0c0f983f5084626044bf898b01a206c44628b73109635fc19e8c311b6a36bc212801504c202cc09783f883e701ec58a87d7259a262a068cac71302020c58b898b109625fc5b988c5077201ec58a831703e619ac0688eb916222c341fa81b1049a1c9c3398daf070e1092246c8b906110346563831707722604462833d1316212c4bf8c2911b62c640688687084a109c87f8189119602d48bd41f3961a2b1c0f9807b162a16e43eb8ac707720c5c4c0897f131623145b9884b1afe0cf487283f5186236d46d78425168a098400a80b307f3046c18488bf110107ce03d8b1507720ccc1fa831d13a62bf43eb83f9130225fc4c588c516e6339c4258d7f067a30c46d784250426456c12081f304c200541818a99061212344b488b90df6259450f449d857a00d2211c07b20b50ffe38f8b0e870b01ec58a8c3d00f62c543258385110e2ac21c2c07b162a192c63f8ac7064e1f5c4c08c2f070a1fa4587874d0a162c4c2c986c7190a159454c97dd0e4e2c421c2c74f0c9601ec70c8b1486db01ec83b4273893e16142f1420595f2221c57b40cf8d8a33443aa80ce82cb265c4c888d3185220346d240cf8d8a33441028cdb08464a1c2f884771a7a1d9c51c84a30be64fbcc06874d0fa61c3413983130996121424e849920ca309c07b81651216033c1c2862d03420db43c5869b10b207543eb83f30f690db6a00824106da0fcc1ff836886db0754335836d29620ffc618436d86da235448a8e730b9249fa1ffc8d111ae31c44c587ef07fd09ce10284771a461b14668904309021e9c13944cb94624fda262d11b18ce0eca261c66b201a4d94b474205840a0d4c26142058d8a11dc69190b5040a130e36287d3084713145c48477301a348c261890728021ddc78889f90af203e43e886c519a21d343b3878319b6108c69a90e3099616dc2f991c9010e2b3c0b383b3076a0edc1f9843f1326203a265c7d10e9a18b4033819b2392021c1d98ad51caa2b4a262cb8908ee603469184c3120e50043628cd10b4211dc66d87a701fa2822261c47701f208bc69144a38d964dea24ac0f90b5a16c423980f700f1120e07c8b9080df04e4037890b02ee0ed4856829f002d0b8e2c4865505c6242c5f444599ca602142d4899f0ded11467818b7688772d7c5e842878d9a0a1a21bc62d0c6601ec2bd85970b61014e0298c930be211dc61084d506f615e424b85432829107ebdf87d285c7195417187f700dd0ffe3eb8b3e864717cc191436386c62e8459c43c1ab1e5b4a1d5d0d12e010d8e77d82c513a2197c1b1802f28fe2ce43c28bff269211446a74363a7064e021a3c4130822005c3c8875717b6151c3a383990ffd0d065a38ae4865f0dcc7cd8f5b0bda04340fd8b0686034e7c0178df707be0c9c5d58f570ff60c04a5983731b210c9624f96e4863f1fa43f6864d057e142c01a424d849a0ff41b441b19316212c4bf8b7307fe06c421342fd8e562c3a17dc4e728250b8618a8981118a0cf44c5884b12fe2dcc6d78d891f66216c059883c858f100415ccc392306344a11cc23922a50a260e3923103da01d40ce81a10bea4c72133c0891181096e2da80d711cd08b63848bbc80672624739897f185200ca10ac5e51e6d05ee0f18e50823302fc1e78333005a04640bd85790af6472403d8d13134626844698c711a2a2d6a08cc0bf079e00b40bd8119042a19ac30e85dd068a043421b4215805a0f3c05f817b1496268c4d088c718e235b431685b101ae4bea0bdc10714f60abc66b4119817e05ec30e8119001a08543168e64842b0ccc3f285b10b5a035c234890b19060fcc40689a3118e4bea0bdc7e5017e0f3c19984b9032e02fc3f284b90c12242c0bd83f32d5210640f08173297e19aca8d874d01aa0826119915283c3005c35085dd267602b42d885b30c7e3a220cbc60912162eec8dc817b2ec65aa420c801713060c3414f819726be4eb414287bd098a132c40a85b2832f1f8c7448bf52a7a17720bdc579190616c42d98d7d0a3a199c0cd8bc0823302fc2ea950e82270a8479e89f31c15036e20089d51416035c2b285b0819b1004358407fabee044a022c7550089013618a92a2808b1b1c76382a11c5e1d1417e825a806f136c2eb402d806e01340168829273601fcbf28c6500a601141938a211e1a03347c381d324ae0f6c40e83ab0ac2471c3c282a50a3e00847ea84d2808b) (ReplayFast.packedGroup 6 0x2ac400d8ac7064e0aea00dc2db004e2c5c00d8b0f013e2ac403d8b15161a0b6453f83610a290b66937932085770b6c15d809f15622c3472b8afd0846262465682d9013e2ac400d8b0f004e2c5c16d817d158e108c4c08c7106020edc92b87ed08f236ca180c35f046a145216dc2bb004e2c5c03d8b15013e2ac400d8b0f13a62bb485087d7130225fc6178c7116e6339c3268c7f0fda1fa456383b707a20c9c16d80d7144e0d6c1af8235070204b473585930a16215c42d887701ce02dc05880b3149a22dc29a8afc85b701ec58a8e6b1c290aee00d8a1d161d06264cf86ed2ad903b63e6859f08f21dca013c09f1562006c5878489158e009c00884fb076e01ec58a8b0d13a61f5c032c31d07ea26044bf898b11b62dcc4258db5071a0e3c2138425055a02e451240279d1e2c6200dc0ed004e2bb403d8b15161a006c53f87d71316212c4c48e73130231c40f2809f15622c644e98b172142193423d87e90312019448e872b03e903b603d8b15161a006c53f87d71316212c4c48e7312fe2dcc0f2809f15621f940768327158e0fd46188db51b52109c21582db02220aec6f486b50a5614da076c07b162a2c3400d8a7f0fae262c42581e5013e2ac418083b707be03b42134301804e027c5588b1900f62c54395871f0e5a2b6c5888a99104e1e2c29d8eb918ea50749cf8f57050e37ec4c68c870336220c20a401b86da006c03d8b15004e027c5588b190e561c7c3968adb16222a643c5804b1f122c5c4138eb918ea0c046fd8c8708290db60138aed013e2ac403d8b150e9a1cac38f872d0dca1b6c56d8b111532012c57e906d12aa0c7431690a119be2b1a0c4c74d09f61d3c58b80111755006e04f8027023e2c5c1db8b190312006a15dcb19162e0edc0c4c62d104e200200dcb0d004e2bb403d8b150fae2604617809f1562047c1db812d1632274c00d818900c640fc230856d0b36039c4398877115a238c0f883d9092a2bb403d8b150fae2604617859b01ae3c942b2836d1e065a74a3a910b083a2a6200dc9891ce6260461783b7161a2bb41de818f1ff62b1c2ca859b003619ac193856508be4ce456d85ed0bf2176c24d80168313009c576807b162a1f5c4bf8b731302027c558811f076e04b44e9815508be0aec472885b10ae21dc1c3818901cd0e1e56d8aed00f62c543eb8981185e1b644e985950036159445681f106da3c0c078969d28ea442c812436d8bda159403d8b150fae25fc5b984972652177a15dc027013e047c58b8b1907760ff45634155985e256c2c9859b0f8a15b40738879107e0aec15f86e8823f04b403d8b1515da274c6f387d707a20f4c4c08c2f18e21fa43a7885b10ee047c2c996790b35047e558812d00f62c5458687d7130231c43f4836d15320dcc1e889d307a61d3c032891d10b621dc42b89891ce630bc3f2845508be116c56d81f500a2075c0aa81f10012039c6c585ed023e125c26a415598e21fa43a788ad24d6055470a402780f62c54818807b162a009c1c3413781fe51d2013c4a3162e01ec58a809f0e56097c0be8ab10b1a01ec58a86d9161a274c56d80ab14fe07943eb89811312262c6388cad10964c8423d8ac718921cec324864710b6009c43b81368a771b44361417d82fa03e2251cb19013e4fec55844638a06118a068c803076e453a04fc09f162e0344563848996320ff60d88b1285c316243fa82e0868f200c170cced05323bea0d8c785104e0d1c40e409f80f62c545868b19079e174c2c6809f110e3e2432486470e4a01ec58a8b0d0fae2604462874d19422c4c1e780d1158e2c644e98b110afe276426d8315096e0b840d882bd07e60ff442f886d1cf222144b5866b0a4e155c57e84890efa14ea04fcb130fca0344563833315b6108c4c08c7116d21d343c284a316221b34445857f13b2027c3898413093249d44f985488947174c5898adb084626046388b690e9a01ec58a871f0945174e3f2807b162a428444345c98f061b3493a87128b83020ca8745499e7a242c1d783ad02e20a7c78d45378d1621744a144a3961e0ffe3638cd087371b5436987410a8e15145ef81c48653259444d417d82fa2c4a16cc0d701fe5b1453f420d8cbe1f9a0bec2d9041a0ca40be839b01a24e0456343298daa00847e48ab101a23cec563420d80f62c543eb8b1700f62c541068b110a920ffc58b839b094614dc1948ac68a6f0a84a2e87550a6d15262a48b0f065239fc563432992fe2dcc4c0807b162a0e6c25183f3041a2c4436a86eb063a2ac4393836b065208bc54c8e570c2e25b21cdc4a307e6083458886d500f62c5458c839b0542108c4bf8c2910161ddc3a2875507fd163e586807b162a323c57e454980f62c541068386873708345888ac707362c3c03d871f1629128e1068b1100f62c5425183fe80271d7400944a38daa00841cd8ac71e7a55bc0cc8fb509da11e4724439b87362c5c3aa84a300271cbc117962308f2004a251c0d115610e6e03d8b151876020c16ccab1041a2c4403d8b1505b21c7c9f88a9909462c3a124cf3d2ade07340cc801c841b09243ca86d5041a15243b782490f2a1b540108545073639ea2a4c2490f2a1b54389420d8f2a1b545d1944f041a38f452442498a920fcc03d8b15161a2c6436a80210fae25fc61485c11e762b1c2c782488b83332c6544549963201ec2a48ac7162a)) (q (ReplayFast.packedGroup 6 0xe8c36981810e9602743a4418183c23f141d186d301f20b8c0cb800907e613a422184ef06ca3ee405f8043070617d430e880d02ca268c4d2838511a639cc3a68b5b0e8a18cc410877724fe0f540c043658826104406041e181f20b8c0cb890b1e760d943a083b3006207844f984f50a8e345a1b2c48910520d9222fca6b14e90d9624484130822005c22f80f91e76242c1b2881b0a82128c1d982990e6e12c426a824f2e6604a226ac5a70fb512c607c83d90252093c07b80790a4616a43ed44a389121254209845f121603e417183990e8e466403380f707b204a41274495904a1622244c45f01f23cec48596a903c2599477d8489002e073ca5480f716de5a241cc874689130bdc74489cd0e8d0786b5480f91e761adc48582e3032e0fcc0218489092a179c20c81e0892b002405f861d0b7e05943198d6d1041122648580f901e60f6412788fd039e0fc48df445f81f23cec35b890b05c6065c1f987770e7a0ff41d984190826073ca5483b7017e03cc0188043001216fc3199316884703e421081290bea300c1ec44218bce2292171c197001201b402183271f8a0fcc17187cd0aca03e42bc8c011b820edc92b83dd171e1ddc1fe8099082602fc40589a118e224dc20e83c30bae0d5c26d85110a1e18743058633004612c450285f109a11076807804285c70c9c7e291b925fa3ab42cb824f039e0b8c1fe841d05320e645ae441d838a1d1c9ac925687fb1e7496542e38e82071492b85130a2216d20cbc02f0272106c0cb82f7038a495c2759322832f15ec8dc8139005e0fccb54841b25960ff46b1862909e63cec1ec86cd0af646e41718139005e1a741a285e7032d0ff601780bf0af646e417180430c5a4d94b218f3b1d3e1b341db80670fda40244c886191852203430e85e717f6176cb4e8153032f065c1bd8c9287e3069c1f84113a332044a1ecc0f90bea3b4a0c0c6710ade34a44d289330c16183c73989a311120d4467086af0d56060437184fd111e215a1e6cc711e9e2c7a1ddc551002d0e464d189a51a1a39cc0fd927e870f265c4cc8d0d1ce626cc93f43859e9e1fac1e78ab285fb010c0168af485d31b4c39b816b07650b562d68a410b690b1e0068ad0843b02fc5a041038fae25fc614802b043e086410e8a5102063b4462f8e5a820725fc614810310de1ae459b953918bd040e4c5884b12fe30a44c088c50ad223bc2ba8577117a20cc41c887902062b541dc82dd067a07940f180e8820719c462f88092a721de408141b987c20a640dc42bb9df610b20e0cb51121603ccb4e8e01049e0704bc542b7992a1bc20dcc30f05a9063e4858922823f46ac357885703220f3419e40e39d1e06e41db8f76810b16d404284790dde588a05ec86d0f4501ee3aa86c719a201863a190f70f71006e36a8a64801301ec58a800916221c7c00d842312fe30a46938b0d003602f433a80611562108c4bf8c291ef6002458892e91086219c43f88631172226c4c5884b16e626044628807062a4ccc6c48bb71b5e092c184822308560cfc0f28c1e817b108c4bf8c291a26006a004c01b0802002204fca13025a07944308fb3085604341e582df0efe229c0f88584801301ec00d8b0d00c22ac4211897f185220343358ccb15fa326c4c5884b1ef62dcc4c088c5185e027c56389d3062a132c6c48daf110a04340048a7f017a2bb43bf88ab0aca35ca05ec07b162a05f45be85e315b6129448597dd05f9002600d807b162a0184558842312fe2dcc99982411316212c4c088c5161a0c546d78d891852132c6658afd10161ddc64d8a131ef6027c56389d3025a223400480bd114e24e457686b70bd2038a030c07b162a314c00d8c2908022c3400d8f7b023e29fc04f880d1016326c0c78061162d063e58681e500f62c5400d89d30fae46346cb898913160f44739884b08560b7c49291592cfd018658681e500f62c5419987e50fae26244c58cad1ce6212c215842705be119415b88b911c2245c1ec8061031e064c35a8d210ab5047e04f8ac7064e0ccc00d807b162a04b4200811f0fca0f7c15d84df026e40ca15dc07b162a027c00d8b0d13a62bb43eb897f131630a45b9884b1ef6344c68c880b19360aec0738e150c8a1a9c3208a0d058d039e1748873016e039c0c797c0816f02dc87c42e990f6218c60f82e906dd0aee3e482ba8603385471982bb8ada223208fc07b162a006c2008333161a274c58b82bb15da42843eb806b1b2e0e1497f811f0fda0b6e1e88034857701ec58a801b0802163c04f8ac7064e5024a02851d24ae04dc28a411f962e428408f87ec813f0aec03d8b15161a027c58b801b07f61f5c4c0897f1312262c0198c2916e639cc4258b6b19960b6c180803c86db0fec4658421112221b4156839086031ddc1fd8b0d03ca10ac35a83030aa61d9c3de42db80f62c5400d8b0d0fae25fc6148d1316d6262c42582bb00660fec58782db03ca232421583bb05be119445c872d06110b6e00d807b162a2c343eb897f18520fec6658b6b16e60aec0198981007b326c18e803d0012223215dc09f162e01ec58a801b07f630ac03d8b15161a0ae41dd83b70c5a0fec40289d30cd6403433d86790d4e1f5c4bf898b1852212c5b5842b05be22144558aed0ed22c3c38f8b1116fa125215cc3fb0571027e00d83fb00f62c545868027877e4634615401b813e) (q (ReplayFast.packedGroup 6 0x1b4c217812101ae4c642fa8133008618740cb81a505321cfc03c84fb08da327c2d686f10c5a1e142428777017e15bc02187d51012268c4d08e551cb234344388937057e51942e5860f0d7a16ec08b81851061069636983b10e922ff422185ac833b0e945bf419782423f141938aaf013a17d409980430e064712099c5891dee03063fc8f3f1df501be04e812903d21b4c8dc81210182068c0d280fd033a0ec40378c27053e1cfc09985a9032d04ce04e812903d23f140908c9f1dd615342f884af002e1e541ec40c1813a04a40f480c108861cfc6f785b4818304a43c28121013a04a40f486d3026617d461391b90e920e940048fc5073a54441938777017e1a6c80680c1100606a402181d71012268c1e189a4818316940d08c9f03aa15340604133a372027409481e90da61d241d28073024216c43168efb034204cc0cbc19703971a6c0ea8982832f1e7440987da82673f141938009024204a408681270f0a1ddc3f080bf06f20d442e14121825202742bc91b9032e04cc090816b03d104862bc85e71dd601d4369846908e2110c2208e852a22177c2ed87af186e04842a786a08267065c2bc91b90252027409980790842072c0e881e9921638e479d41d18af2065c099807908423f14369846d09d20c9c64f86f12632125c2528eef18d1072e0628fc50da613a4ac34133832e15e48dc85e7013a0a6409985ad1dfe0b8c0d9c7cf1216110ca664133813a15e42f3819702660f8414c8077036648144858b7f0ccd06ce04e85790bce065c09983e1053201dc8dc839f0396199a099c299075a0ec43e7890b299a2dfc2248132832f15e42f38129013a1cd49d683b11ba601cc6f781b28253027479080f9032e0a6414f81290f9e242c0f485e704ca094403c8eeb08d211c422085df0bb63a140e88eef1a1e31a2128c52104a109963a18b5509d23bac03c41e9832e04a41d4890b0f9e027479083a5053e0a6407c81e90e862d5427484ef00f2030477585f5184e1e0434d81d5034206742da41e9832e04a41d4839d12161f3c04e8f21074a0a7c07c8265018207a422082891bbe0b845b7869b0b6a0e440ce8c2703a90a26094890b03d211040cb829f04ca03041d487cf013a3c841d280f906ce16d42d685f10bea12bc613805b05110d9e094890b03d211040cb829f04ca03041d487cf013a3c841d2829901f214841c380790be217d40d084af184e0a260ea85990d3507a60cb829f04ca030439c874d02520ea41ce890b064e1f3c04e8f21074a0a6407c836708a611a423680790062010c0f4862d0b4a068430e8289184e1f6c0ea88290d350a2699b805717da0744411907b017d07a614481e9149d0a260048c2705121f6c2d88829033a0f6634d81d4851316a430e81a903ae0a2441180bf070a265c4cc83c391a639cc65c8b5a872317d477b426584ca1d34094890b032e0a6404e8f2101f20e44220854b0b6a208c3168efb017e010c30e907a8723065c39c8129064e027479083a500b21e0405f80090e9a1a6c2a883850aa61ec44cb89990fb6234c73985f51bf22d6a132c031032e1ce4094890b064e027479083a50086035c3a680090786152c1c8882304ca2c2a1e1c4530b521f6c41487b10d3615421c8c4850a96208c05f8f7311760e121c3c5ad1f7214842898742825302747908197053203e47e28db91a060f0c1d783870252120c2d6842d256627cc04e8f211b721b341c38fc507b2065c14c8129085a0d1425680f90b62545c07b8d030b5a4acc28b83c30e820e9414f8ddf0d3607bc2a881d5018104a6018809d1e423f141e180f90252106412741298bce010c30e809d1e42065c1d280091f8a0e1c1ec8299021a04a40e88823017e281c2ce8aff0722344a1c3c09d07860ebc1db8f2101f23f140cb83a500120a7c14c862d034e3bec03c804307fa0304244824f0842043486090350c3a208c05f83870fd912260cb809d1e420a6477d83c301f23f1420c43fd813a3c840cb82991df60f0c1d781a700f203e47e2809907fa10662cb8c0a87fb03e4211824e8787065c04e8f211b721b343a080f91f8a0e9414f829902d603140b88079002e10841fe851d0a3216cc2f883c287fb02747908db90d9a03e47e280c5032e0a640b5807908420a7c0b880170e820e942e785b50be2145c1e1c4ad0aa21e0434d43a5853e0a6409c911926ca005c2a390ad146e0ea48af4197813a3c840cb81cb0f9e418c48541cb9f8a05dc1da4197813a3c840cb81cb05c73f1406283b48397072c0cb809d1e4203e43e7832712161d2c22185ad0bea4c6488d8dba8397065c04e8def03c2374c7908ced0e8a495c9c687cf0da6031460541978396065c0f0c5210a261d1a0cbc09d039637bc0cb41cb813a3c8407c85b10b6a17c478992d8832f01e45cf809d00f23c8407c87cf0d8e3e0433385cf0b6a17c496c409d813a0e9c1d28fc5032e03e40bb80c502d6072c1fe8dd30e8e0784158c4f5192a144c2da41e1ad52151c5f54197813a0e9c8dc857b074a3f1436a81cb07fa39ec1588d172d5102760cb82e3013a0a846e081e11c1600c44f941e1813a37044e6874d076e46e42bc82a10daa00840cb83f303c251743cd82b11a2d0786021861d2a3602fa0c0c2a100ce0f0a04ec19703c23f1436983a3013a10641fe874b089213bc9d283650d41027601881e11f8a) (ReplayFast.packedGroup 6 0x15e473f80991216179c2bc801d0152545c2d8812100e6069c44141218af202a4a8b842100f204840954139803a2ae2095c5e722f21a7a090c0a92d3a15e4a8b85c700aa179c2d885b308420264485806d003a1f846be8a471b725ef4bb182f10dda0a141bd40a98132242c2f3857900da00745fd85df049e152c04880f701e612ac6498031015205cc029876b041102a68a588fd0cce09fc12882388133179c2bc806d01320314a9e85c71bd502662bc8e7e80db02a403680990e9a0484362813b019e41d4238812b1216395a095c6c518c233345c582588243026400e812080af015c703412181aa016204cc139013201b4054813b0af625d204cc0a9027604e4036974d14b211c448580990af25f7204cc13b027202a4036974d14b211c400480310086048406780570d8a33345c5824105ea09645e38c6117261e9482184a901325aa4095816517da06540cf83b082cb18740b2838482730484054813b003a059c004857b027255d40c0819718da1a740ce81770ae5067609d812102ce002409c801d015215ecaba8181032e31b434e8031008618749898a3100da1b3c6ba871521c2090431681650fd1065e09d80a900da5d342bd8121017e00c402187d9032e26ac6ba861d0b5a18b483d4197815201b41bd813b2e9a1f6409c801d024215ecaba8181002e28c4018890b02ee3a7c2b98edb189a27cc7e691ff2565060604d8b6d0f9e1b3c0bb933082cf007409080bf163e00c402181670fd22664739899118521bec338878f1ef60bac0becc990869059e3018031008600747e940d3862a2582036c06d0047008c02140c39cda2bfa054c0d302764cdc00e803102ce04840618f1f024a033c60b86090f9e053c0548e2b2a7a108c9988eff0c7a3a22061c13b0bce15e406186c514720dc4ae38fb882cf00c4021813b266e007430e817d0152059c0c0417d82764cdc01880430c3a048405f817d047e048405f861d02760c54acd88d31a1a49ec1209401090228c424281391ee600220becaaf1b0e29f20b3c13b266e00c4021801d001203541c2817d0482266473989971a1a187418a81850ade21c435b8719090a059c2e54185803a2c120bec01d0086002406a8385133239cc4cb861d02fa06060048a0f15662abc76a8a7482fb234c7a3816782ce2f9c57f4167801218cc93f815f9a1a057a0b2c99711a602fc0b2927b062a09e20afce93150d04ee0898133805a0162094c62f163d04863c597a1105256346ce81af059a5c9c3e0854b04ea1c6a089c01d15e903063a684db05050116366829f13b21a8cabf401d808a03bc00e406f90ea046a00ec031008600b400e89cb14c2002485083831e4a1874575806f155a0c546b683cf238a265c4c8833b11a621c447992b903ee183c30580b5142e050a037c01d0062010c0168a611e4a2bbc850861d15d637b453d804500120c9c2c5837700de0edc1ee87ed132e264468688f30c16136c06080f102262864be3804f2a49044e7da8f450afe5492060c01d14c23c9400480312142010c30e806f076e1fb44c888f30c16136c1ee80450da6374c5ce406f803a00c4021802d14c23c9457790a10c3a2bac6f68a7b06ee162c193804500123adc1ad835901e21b4c97e844b089e03044c888f30c1e055c1d983af05320d94037807907f21d0c3af855105a2205c6e140c1808a00c4021802d003a2bbc53080091e9e1d345ce40458062010c016801d15de272c530800921420e0c05f82af2616344c4d189a11a1a31c449b87ed1ada0edc1e883d3155a0c9c0228f250b162bac307860b1af6055c2808a7b075e3a2442b83770836223c6b2835b035603c40af842f022e138429785ca808b00c4021802d003a298485080bf055e344c4d08c711ada2ab43f683b7134a39cc5778023008a03047778cce81830074530813b0475011619384bb0089027679d825927c101be3cd8364806f1f3c174401d813a04a43bb806f0aca15ec0be80f91e7a55bc0cc8157003a12545b780bf2392175c69384db1f9e268200ec09d00de03e42bd80c10242010c30e806f0af605f404e80f92ade3cf40ab83b7049215940948777003a207c05f8809134231c449b841d006e185200ec09d00de03e479e956f0332374c04e806f01f23cf41ed8121008618742bd817d2ade066400e809902ae06042be87d10aca1f342eb835709b6185449d89371a1a252c08985f10bea16843ec84a912a60d7471887190b8a1c0c93f4113813a01bc07c956f0af6175c79e8199003a026464a8181295616da060d56f1e7a0664089406f825246e403780c102e2260a060c06f013a3f1436983a901821d2422181331bde469a099c06f1f8a0ea436980c10e92110c27484db23720674193815705aa002409081290eee18b43338495017e4034308922d101103066e9812900de059c4c1406fa37204a404e81e91f8a0c9c03787350e660ec41698067018211b42388079047a068c5f787890f4a1ea42d8825d0fba131cb9c40c18b6a16b40d18a4080df027409481e91f8a46e40378133032e16cc2da80c10bea0612060c0c10b11065e23681b300f106162f8819d0012010c090861d0da6309c7e281290eee027431685a50cce13a464f84850a9a12bc3ca80bf0396075c40489a3134a34347398f730d5e2bfa099d1b9013a04a40f4819d001201bc7e283270626)))) (q (q (ReplayFast.packedGroup 6 0x179c2fa8c5b018e01b42b7848b01de0bba02cc031008600b4011804f003a00343ea8aad020e42840048397043a014c00e800d0062010c041892d020e00b44ce85ef0bee3c9481595248047013c00e800d004601641bb80311e8a010c038802d020e42845798ad718fe00244cb8d0d13922bac77780a880e3390c02cc0590132008c00e800d00624e6c6168cab008602fc1958107005a0abcaa6405980b2008c04c807300aa5eac038801d001a00b430e80d502262bac0369007017d044e00e800d009e008c0638071013201cc02a97ab01aa316c30e943709161f9418e83f5077e5d447048cf30ade04160178008818f2a14ba88b028133013c01180730062010c054801d001a026401780090c66031c30e806d042e171466a892c813300c4021802300e602a430e8071003a02fcaaf94e080e7008c0388b3100e60024099809880e701c4011801d001a00bc0838031017e5d6c039831d0239026603880992eb62bd204cc0711542007400683f5003a003418e804f176e23446388031008618cc63f4071804601c404c81070062014a063c02d003a003463f89991ce6013c53d81e50c3a1aba04cc023013201c4bad80c7006201ce02193a10c3a01ca063c0990be25d6c0388023009e0074006857901b60c74018812b008602fc768911f18e2031c8af843718fd031e00e8ed1017e010c006831d009e00243388c571a2616f406340db9e063cbc24b8a43180d02660188099020a036c6e18112820b31ac06dc04300e220a40828c6d105202fc021807101b600740068043105202fc011861d00e2015408997ab1a26268c4698c5b0f8626f2089c0430c3a008c0388073817e00747688072820b02fc00e802306ea02a4768861d00e7425c082407186ee4c4c1bb8f4500e201cc4128d1a80e70074006802f0012008c0278043214200b45798ad718fe265c68689c91a122baa038cd09003a003405f80230062010c30e8d13134231c47218107214231fa029c043005a007400683f516f5013e089804f153604b44eb801d001a00c4021802d077e2bbc039812b017e0fec0388b1d0152014c9aa831d13ee42a458d8e1f060e109c5e9877903b21d3c0ef4071809e01c4089812d06f6008e018802282574e842e880a880e700c40218113025a007457f861d00e6268c525802f001215bc5d94073803a2bfc089812d027901c60188043005a2bbc0388b1d009e2a6c649872915b901c6027801d001a01c4b938086809f0164027801d005a2bbc2f3899d097202fa027c113025a0074006804f0062010c016861d15de01cc3ee8c93025620a402a97ab017e170455940738062010c0278aff003a00341ba807312f104ae58d8031008600b4577861d003a00341df8aff009e2c744eb87dd192620a456e80bf09160feca8d8d132a9a024c3a787511346268444e8d0d11b6061c52f8d6e809f04ac0278b1e82572bfc089812d003a02fc01880430c3a344c09e89a2822700c40894121803a3302089ca81008600b457781131c8600b457785f5003a00344ce808682272a04021802d266e2bba077c02f001215bc00e800d006220a402187bf01063eba054c01d001a00c4021802d01de2c745798a9f13be179c636899d017e02a418e862d215226bc9908ab71c862a12077c031008603bc089411da1525502089c02d003a00345778a95020e3dbcaa840ef8b7201b40774105803a003418e8fe52106437c7f140ef803a003405f80ef1c86021a077c01d001a0c742bc85e7080e447c63883450c5a00c4021801d18fe003206dca7d003a00341df8aff0c3a483446440a98bce15e42d8922504360d12036c06d0133007468b88290f0a04146d5807b103a15e42f3852705ee0bc496c967b1dd6374a039cab301062342036c8ff160900ae1018b64803b04ec06d809901521c84015933700e600c4021861d003a026436c80d500da1f54077821d005e00249d0939b0ade0e1445d85c481df4cdc03980310086187400e80990db20354200811d2a365d6c1e7823e805701cc01880430c3a007404c86d901aa02a40368ef301de044c05f8b1f08023464571907b2616546c4d185f10c5a191c3248009079e0f444ae857b0b5a1154234870f0dd207c401587231351044e9d08c4481df12cc00e806d2e2502a6036801d16610266039806d0faa026410e802f027602a45818b1d133a00c42fa8a67008502a609d87d501320874017800900e6007401893a1008602a458080d516362b7c9e3892d139102a6018804300e61f5404c821d10521efc09d93a1005e0024036801d133a17d402a80db0ade17144968c7101525eac7e98d6d08be2aca054c99d0bea20a43ee958d00e628849d0801d18260dec7708819064e02a428f8f872b2a1b2c11783dd1f09036e0398184813301642008113134626844d388c711a631c4425809901de04e418a8d6d079e4b0c80c8c1b096e36bc012862d17f2092c498822301b60ca48aa40ef81de026208ec7c715b903be039801d160a2c7c7a880ee822701cc08e40ef96521afc54340a98202267c3c34073803a01cc594801d00da2cc4054801d2fdd02a6054813b003a179c6168ab8815304ec8bc80430bce01b499b80ef023101ce0188073003a0bf204cc02d022501ce03980210d9211c404c86bf266e42d204cc5e700e615e423885b31dd61b2497e931880e7) (ReplayFast.packedGroup 6 0x15dc2b487c913ce570c09c413d801a15d42bb85690f92279c1db925702732aec26084b712c2086410f81e511de1c42060c00d02562cfc0178009003a1d345908f4f132223cc4cb8ecb200a2cac3ac8dd30f0a3e6418980c101ba1ec418a8abb24ae04cc4118e0302720a8439b873916ee154457b849b068104e61d981570c26136c5f880370e9504ce29388171ecd0306006812b167e00743a6802f200a3e640048b211e9e26444798a2b0c1e055c3c280c1160e0c4c4cc8e73132e34347658b2b1ba61d64749831515122aec07d9257075e00dc209813316664da45bb8ae5168e2bda099c00d160e2c847498a89145635bc572872315464904197412b8eae2eac413902902561d5c0d88785005e069c1f482cb058a0f049a486d31a9e4d9a095c757104e06c43c2941d0ffe477c008881d0a264aea064c4db0c2103065f880c1003502be67e80af166a2c9c58183150fae26044bf8ca118e224e48fb93c716e6339c0c583d50d761d3c33b897a815f33f438f8b2d16023ef43eb898112fe26246508c71126e4f1c6738e7303160f5430585011ade19f405e86aa81432564336938680e700345838ae515761eb4595401d815e01cc09681b102660a7c3c287550036007409586c70e86136c01780090142104c00b84ef1e76159407c90a10fae260461789370c1633248158c09066d028672487850eaa1b1c3a1802f192a151c9e5407180e22c8a039c00d0f0a1d54057801b0d8e2e7c095807319a203e42ff8265132901ce3c286c70eaa1d0c05781b10266006c050829f005e1984039882308260e641d1801703da340c27784e5019206a42764073805e1b1c3c2875500e502be36387850eaa1d0c099802f0de602bc724412b8d8e1e143aa874302660cc4095816721ee04ec3c2875502661b1c3a18139005e149c411813d192a5bb209ec78510461d5409986c70e8651fc09ccbcb00360a7c00b85850a4e04e2095c7550f0a1b1c19888270e8604cc017812b10463af409e841300360e9c1cc83a3002e07b42c28e5709de151427285e30cc213b499d81a8827b1e1409588231d7a1d543638637026504ae3aa87850d8e1d0c017869718dd007600686c70f0a1d543a1802f16420074544812b0662209c0f28b3f200a05cc3de800d0eaa1e143638331104e2cfc09982ed0582149c18888231c5a0fccae1868e82571b1c3c287550e8600bc0b8800d13ce1b1c3c287550e86136c36c802f02ca2cfc0af813d200a24ec4998cd11d9626640c28af6803b00344f386c70f0a1d543a184db02661b64017801d0256433457b81670302059459f815f127624cc7658999030b0c7ca0b41818f0a1d54363874302e700bc0b84167805e059c0b8c50f0a7a28cc27a41678bda1ef417682c10622014426b84d90936325200ec6c70f0a1d543a190f702ca007409ec00d15ca136c0178009160e28ac2b7813d166635bc3c6815e82cb1d543c288270f71057e006802f00122c1c2b78a2b167e4014305413d80fe410a00ec00d0d8e1e143aa874321ee2c840178331104e2cfc802801d0a4e04ee17987bc803b1b1c3c287550e86208c00e8ebd058e104c00d80170b0a04e627785452d3a178a00ec00d0f0a208c1c1947f178a2cfc1df831d07e600bc0048ae5025a279c3f6899713223b2c46c838d051a3a0c0998b2b25b22d1c57b85e9280a177455d810d1e6a00742608b3316e22a8a099c7550f3104ae3aa8322824300340178c71200a1fb208ecb3b023303541c2411381aa3e22083c3cd130103bea0c87bc818f00bc00487d712fe339c80a8aaf0e06221a05fc02f00122be485091cc8153242c31340998e8a02843a140738e86151c15b407183f62c22036c6d32c864a4202cca1103a6073c315963b049d014e508857118fa20d43698176809f003459c404d87b60a440e24031a80a147409b8617281a495c9a7402d805a002445787d7001a2c845449133167d00b65548ad3110e0b1a011cb43151a08740118b2f005a2afc18a80431302231401880d701fa1cb419f833d17ee2a9c10983b710063bec0dc8b3c80632d0c546886513a200c2021c7d7043900c65a18a8d10ca3bec4da803103662cf2018cb43151a219477d85e904c626d401884471eb22cf2018cb43151a219410689b50cbe197401185792d3a11f41278c1702e22cdca84920e805b008c10e832707be04dc7f7402380460f7c26f4023843a17a42bc8abf062a1f5c4c088c5005a035c8db8022805b00343b383230bd215e443289b50cba197c238890b041a5a74a0f824f02e25e2c4dc9526804703f463c88030b560be4378401d8d720ee41fa8d890d3223440f188c5127236842bb8960801b0134b9380310086013c01780090c6600b4011801d001a0164556808313ba2344475805318623ffc1bc826115290166018804300b201344148c6b2e664e84143804f005e00243198023003a551c006974d18b6253c5e687f1132e266c0af884b287d013600e800d0046021c05f8031008600b400e800d0046013c0368aad01060fec47589a122e2360c68980090c3a16042f7804c80db4cdc05f801d0062010c25c807280b3007401880430046013c02c806d017e01c499b8fc700e6179c85481191d4101ce011804f003a003430e85c1104101c60368023024101b602c80310086008c027801d001a00bc00493a1133a)) (q (ReplayFast.packedGroup 6 0x25c00d858501ba01f4095807f005a1b4cad884a080ff00bc85083271796380c00b8823258e19ac0ab807f017e04ce757893a805b00343c28037012e006c2c28697005a157c29f85db0bc65a74300402d8f0a00dc04b80ef005a00bc09586610d2e006c2c2801d026640042ee849b0a8a545c23f8523026904ce34b802f02561984016809701de57843c280370036161400e8f3b026601e407a8135a4ae0c9ca4c835b04f61ef2099c4e50a46154425f81788263025c00e8785006e03bc09581212fe601f2090cbcb003617945df84ff054e005a077c07d008a04ac00e9503187600bc0048c7101de2c7468a8ab681df00bc63884cd0fda03ae38f8fbc812f0074095804500fa00bc00480970fae2604638871f01532c7459a86332c81025e5968acb1f7a410203ec00d005a097c022812b003a00bc0048b21167e2cac802807d2b8604844758095801a570c3f68997118e2aec59986b913ce0c5472588710432087c09c88ef03c61c4203ec00d005e04ac59f9005003a2cac590802d008a1e14004807d15a231fc1df89971322266c76588d9109602545728b4715ee0acc1fa9321071a2a2414692d9280902560068b3f200a2c845688c7f1336212c04a80ab091d02560068ad118fe264459986b915ee15a4517407d801a00b401b812b0f0a00bc00d8bcb2bc2161404a866b1046380c03e8ae509365e8c2af8cff0152178c330855103da545ca9e84e500f2495c0d4407d801a0074595804500f9025600687850256007401b8b3f005e401406e832700fe011400d88232ec6380c1f9858506662ccc5958b2113ce00b400480950fda1fa491783b707a61d3c42d887701de16345bb8fc50b2e04dc04b839b01622a244a6874701d6079444483a707d604c2077c00d13ce216c29286b916422bdc2b48721017a1aac37f894c812b0034193802f200a2c84004899713323b2c7398095076e025c57b8b471bd22b9454480a9893604d204bc00d164204dcb184095801a266c42589971d960c9c347842503ca0c0c544837317b22b945a38af70c2e00c490f85e902a101fe01780090a4e04cc14f92c7076e1d1c0ab87ed09b614c4308402d801a011401b812b003a1e140178009005a026c04b829d29e201fc411866b012a0a7c67687450e8e0edc3e786d309b64b1c0ab80c5056242843088933133240943f68b3e812b0114095801d005e0034a538095204a401204ad025001a2b44b818aa280ff00b404d80370f0a00bc208945b05e2525436984f50a1e1ef2016c7850a4e208c016807f002e073c01b802f012a49d403b850f24b102563c288231c06011401b87430e8e4aec3e68fdb058230643de407f806e1e142a2853f0e8e1ef41608ba6805b00343c2852710460fcc022803702560074016801b1796380c2c285e3021a01fc3e786d32a7a545cb4e81ed2a2a0884a5380950e8e15441cc82990aba01e40d4862d1d9d025603f87cf006e1e1429e87410f7a514c5d3407f806e1e143a18b9f00fd00b63c28527104600dc095801d082a3cd4a3f8095277e3a0c3e685851b220a5c3a18311005a45bc3de407f8a7a2e9a016c52710460fcc01784151e6a51fc04a85e1180e13d42f690a100ea0fbc538802c808b1e14017816500fe2f2c022407f806e1e14366857f00fe003401b816513b21e1400d857f0d9a04ac017888b1a6a1c4c26784991c06325493a890b0152208c62c89f30a1e03bc74681c704ee09d45bb85cd0bfa03c47ad407f80fe1c4a0b2c0370afe1e143668745005e27940df80770b91037e006802f167e2b44802815f0a6231fa01bc02f0eb600dc06f86a313ca06fc5f740df806e1d34095801d005e002406f8165001a2cfc5958b33200a2c1c15986b90ade3e6206fc00d006e374c0bf874d025600743c2802f0012037c0b38b21167e2cac5688b33200a03041df86b9132e26444cd88c711a6236442582b32e0228bc1fa8aa30ad204e41c68af7280a02ac14692d882cf00bc0b2800881bf00dc3a6812b003a1e14006802f0012037c1f986c1104619acbe195b30c664f1c6fa88eb26422b4206fc0df02cb1f5c4c08c710182540a06fc00d16422cfc56891331511030696d8f4f159100de3a6801d0f0a00bc00480c101be2f2c01b8165008b1b34022403781be1e145e580c1025600740178b2d006e1c7c0228b34806f003406f80dd0f66374c0608759025600743e687cf0daa1b4c3668737006e05ac1da925703464d7cbb19371049e25a4b4e828081bf03046e9874d02560074017800901be1f3c36a86d30d9a1cdc01b816b076a0fcc70181650a4a1f5c4f58b09166a2dd44b840df81821d34095801d005e002406f950302cb1f5c4c08c710fd23d3c07bcb591f79037e060874d02561e1401780090e26121406f8e03104619ac62a8f7116120d3c57f40df8f0a00bc3518bf10e2612140608dd30e9a04ac00e80091116580c485816b027a3864850870301f203dc127810d01bd04f65e18ae6818300346e987590e9a04ac00e802f00122c8459f8b2b1e9e40144cb899b118e3434425813d01821adc35c8b3302ca00343c28a2b17c62c1a0b2c00d003a2cac3c2812b1ba61d645908b3f005e4014004874d1e9e265c463899b109604f406086b916661adc5e58045808a34dc00b413d82fe00bc0048565027a04e41938fc9006e1f4a09cc00d0aea) (q (ReplayFast.packedGroup 6 0x8f62bc826a83671b4c0d940018632000204bc649012d036e2f280da810b394c042423b8c06199a11cc6030cc5007e301801e845b180c27a42238c061a6a004c6290011087e312800884375414004417782ee00220b6c16d0011085e30c8008842b194c004420d8cae0022102c65b0011080e30f800882d305a400441fb8c3600220b7c16f001105d60ba800883ef195400441ed8cb200220efc69100110766278800883af1a3400441d189e600220e5c4eb0011071e5088008837b160400441b98af6002203fc64700fd06ce2be8264800300042d1409b8136249a0d8c245058d06be319839681b7003c06d41a98ad20a52040c04b010106960f58058810b167c04240e5805203920d0c5830725067e28c8eb480ef01dcbde419d8b7208520cbc57914b506563638606831715e49f741878bca356a0c2c6c52f2d06062bc85c682ff0dcc0de417b8f1650020bcc65d23c105ce196820c82e31d8419c4047803a011a0b5c5af015d059e9b8807482cb3fbc10e416399fa02920afc62300110556315800882070ee4a7b400d801a040a04fc00d013d054600683aa829b00341b1413d801a081209cc00d14550236006808c826b0034a8a4133801a318a098c00d056504ae006877e808f0034023410b801a5c0207bc00d2c1103be00695e281d70034a4240df801a529a06ec00d1c7d031e0068d5e817f00341c040b5801a2a8a057c00d1641029600689e6814300341be4099801a20b203ac00d167d01c60068ae480db00342ff405d801a2c1a02cc00d15ed014e0068aba808b0034544402f801a2cca016c00d16550086006802116422cfc57b8643003a0874016866b0ce200242c0802f0eee260c6a98b8702ea0fcc3158625262e13ac39f8ebb23e6570a017c00d003a2c8459f8af7004200b410e86710012160433d86790cd6190c4f3802f132e26444cd8ecb118e234c46c884b008a2b446a983fb077e014c02e81570c56189402c84eb1d7607c403c817f00da221417282b3071901b6448886902c202d42ca405d801a2b44159838e80b3003410e8ad107f6160459f8c7d0c56161c31284eb1e063aec03c80f5014a46ec00b84170535014e0068b3f15a20efc00e821d07f62c8433888a9157501162c0805900ba2ef402980451d760fc42c3890b075d017636a801b1e820a841968b9f02de5a0c1d94045977a014c75d83f10b0e242c02240598b020c9c11687091d76014c31584eb2c3e495c022405382de01b40bb404598fa3a242c38059002d00be0068b21003a087433880090cd6008459f8af70c86279c6b68c7f0fda2aec16383d1064e08b43848dbf1d762cacb27892505ae014c00b8b8702ea0d5402c402d803a0874689800d15ee190c04b89e7134226946388e731ada1fa43f68de90d560f4428380350dca0552010c00d16422cfc57b8643003a08744f38b071456159c04b954d058e0084004802f07a200b403a84fb09d6215c4c78b33202600dc4d189a1121a3b2c638831f02c500de7bd82eb10c500be3218fe70fd900b6006864313ce570c1e8961f07e6203490389a3134a3b2c73981630a061aac25a85290179008600e810b043900760068805005e002400e812b008a00b401090a120fe00dc04c89e716422cfc5958b33160e28ac57b805d1c0a025c03f845500e2373a04cc02f2142002405080992a0502864ed871f13bd02660f58d45014237d404aca0118750176006880520fe00bc850800913ce2c8459f8b2b16662c1c5158af700fe025c7028ae500e2505c22d8095129a252c6868c71126e19f4917805d02bd025600689e70d5637a42a98a8914020144496896709a501c648f8c2f1d96339c4a589970cfa1aac91780bc806f0034ad44021808a00b401b812b003a1e14017800900e21b4c3a184db00420254a81863301ed0256017800901321c7c58e8b030cda025204cc02f0012256458080958ade04cc3054021801a1b4c3a184ef09b600840178009167e2cac5998b0702be037c80286b90ade24ec49980991c0621c44cc8313250901c600680450256007401780bf00e2409459f8b2b15462aec80284c080e302fc0178009003a04ac022802d00fa01c404a8bb901ba03ba04ac00d16422cfc51595c31512401465b4071801a097c05f802f00120074095804500e22c8459f8b2b2b8640143f6899b10960252038c0bf005e002400e812b008a00b403e87d712fe339c03887030ade031c06e8b23199202ba06ec02f01d5031e55e8633156501c605f802f001200740958045005a01f401b878501ba01442f98131018e1d0c36a80f300e1031e06385110b9904c63e68ff30e8611cc063c4f50a7a4f4a038c5f300a200bc00485b10b6611cc33381a1029a043403888870146031a06ec13d110e2abc55989c9155502fe0178009003a04ac022802d00fa02fc06e813101565fca098c02f001204ac00e802d008a01f405f80dd01de03ac5dc40ef81de2d82090c4e10c2503be51a866d1bea1c7c54140dd801a3c0c5908b3f160e401406e81c3151103760068b21015604dc57283b71ed6272205fc00d005e002403e90250a0a2caa04bc3d302f501fe3a793c71b6e252c881407d801a2c745998b35160618cc33688871bea2adc5429025001a2ccc05597ec805b011401b812b003a1e1403e809701de00b409081312fd900b60778785006e) (ReplayFast.packedGroup 6 0x16c200fcad51b522c2a00cc34d083d003e00f8055001e04dc00c80ff010a0d7c6c885590026070c3fa84292049007e00c81c30b3e3bec02a81f904623c0c06d93fb003d08f653b8e93158907e69fd8019038615643fa872f0122167c0fb862d00aa004c00f832d06763b440fc8b1b06722cba0fcc1230e3e2c7477e8a8483872e3400cd3fb00aa004c00c80ff0be6003c09b932d10d636440e181f71df60ad411585b308d207e4100969d182e4092100cb3d187207fa0fcc3f31e723b420e1c01900aa003c99680ff10d604dc2f980130b9e13fc1008caf0e2a409200cc055003221ac0fc8efb056a070c2f285b308d23c0c11841c383f200640fb862d002608f43eb8ed112fe26246148b731ce607fc50d82b703862a32113cd29101219c457f41f980aa00644358225195e07e42d885b508d212fc781835f06b602fc11382710e3636f20fcc7d101f207e49c841ef80123bc410f401980aa07bc13581f700260064197432daf7e176200cc9d1020205e403c85e5064e05cc00c8b630122125c0c3855f002e3e1c74e42b795fe0cdc93f41ef80261f5c4bf898918522dcc739826b0c5a07dc0f78a1b1da20cdc0ff832c83df09ac0fb85a70b560ad43168055064e05cc04887d3089a13442a981ee84d70404112cbf7100507be4c48e73163e0cdc35540ef837209dc13585ac80ab4fec0778efb0b3e004c15b80ef00aa167c0fb8013047a3b4409387d712fe30a462f8b4e824f2b743958b1a80ab03bc11281271df61d943978091085e169c2cf81f70c5a004c19d80551da21f5c4bf898918522dcc6568e7319c207bc1a88c5f065b565c35741ef9da22c945408ac906162c7464d831d09c5049e77d87650e5e024400fc1f704463bec32f832d03de167c19d8127082e007c0ea432d8da6260c78e934909de0a4c00b4225a7f603bc2cf8efb0026089415bc0ff065a0f12112c0ef03ee004c112823d065d08c61af822b046108f62cf865d1df605cc1a24225802603bc0fb82b7065d015602a97bf047a129478180910456089406e42b781de004c0fb859f0c5a0adc3eb89891ce62c7c78a83518ce25a1a118c23106bd0d161939499046308c409a43378cda19c458542b7864e5efc15a87d281df2e349fd80ee851330e4a6c41ff98be0b9c57f40ef967a0a24435880317ee04040ff801301de09b41e240ef851221ac401880117ee04040ff87a5002603bc19b910d056e3512178c2f129c107fe03681fe86830c148088b80867f2c7c76883399872317a197c7d712fe30a459e8ed118be2c7a144c01310d615e4400880305122fdc3b687a5221a11f447a8d452d0e0ade15b8ed10fae25fc61494e118be0bc215bc2b7060b19c45c042898af216d40808bf681db00441ef8e530ee211e4076824394a616d20ffc08d0b62111469541f986b6089c05f40c9839609da009c04f0ab2004c9fd8757015e087407b830501fe07e431681f71df6197c3fc8bdd260619c415580b5134626844d288d31a1a236c49b8e730486032409882c702161b343c193490e860a34161839501ba0d4c886940505110326193829900ee3f2c0ab80c926cd07e607f80af19be588c401886502620b1c19783b700ba04e469781ff134626844d289a7022e234c68688db1ce6212c1b48f19071a109c21281f903c60ab41448c24860b4fec07b821d009e02bc3ab804503ca0ce4316830503ed0cee3ab872f0ab21fe477d83272bc2037400c813486733d4402e857919be588c4018131058e0edc46488eb11d2236c614838f2606055c0e58008866f03fc2da8f831a5507ce2bc94068027167c0278f750eba021400983df0022233422c81f28663260c9b3432f88e6211a196c3e5173503a605b80e8865701e477d85b10346200a194c651107e25020ecc1d902bd0c7e35b80c70e890c660e58748862700240af81cd1d810c1e0b782f91e8205da17ec72100e10be60e886d30e850bde3688eb085e7129c17942f58f9e1b4c0bb83b285e7150464542c18d9a1e5c16042f18cd6057a174c2e90e850bbe3a18b9f05d3072c03c42e383720a4414a82b285af1c9455b42d5803a013a169c721005d0b460b4821e859b072c0af42cb8eee4d22160c1d90e850ade0b78008856705dc10f42b1900623342da42599bd202ba128c35b06be08d405f414d904e13740a68e8e845f34c4362908b02f61e2c378822f04b2410c1288e810f7a12f485842af8d8a35d437842a783f605dc40186c908de4e3214ec295053a05bc0bb86c914661bc44dc851d02bd0a7610f8155040a07b451984f72e3e01e429e830f0d25091e05a880501ee091c70f429ba7121ffc0f6938c852b1b2c75f42918d9239d2144c071015e029402e90bb217e246a0c4c235190a062437c428786b60d646e6802a850b03fc72b8189136900e63628491093e00e2141c1bd2fb900de6148c8d006d00ae0e28e8900550a067bd827f99362212026c1bd19be0c9c79487d3040a07b4367807902ee01dc02680f11c5604ac13cc1df03ae005a081c4070206344a13bc15f29c60022135cef11256558410f42659de2144488694fb043e588c7fb81991e09098e6ed805284c317cc653425d990e087a000c671014a014c5368001142623bc42d4159926e236c31a815914bd09463cf90430a7e34c4a648ba68493430400b4245803a2ae211fc2550711))))) (q (q (q (ReplayFast.packedGroup 6 0x4e3400f80230ce208443ab802f0656200c0b9808d1346269c469884b05561ae405786710bca014c05280f7062a4ccc536824d0e46092c05a88ef038222f436b8044811b203440483f30eee0d1a039c015015e00b400780530002017409c801f004615bc032c7571ea229b402286b7018e17cc1a4801b0575007e027801598720054981801f001e000458d80652a8a268c469871f163a305c08691ac80cb000400f8179271a179400a8b1f0b121d5c195829900ca260c3d58695030e242a032c29902f20d249b386d32f4608b200fc3410029002e005843911ed0056000800f03ee008c032801f0bca324400a85b0803f000400f8b8080cb17cc13085b1271a03f4112402383ee1d5c40182012719007e0fb800f0cd6087c0b7822507c24e3423984c28003003c00081b9003e051c2bc8565004601c402e82c7015e0fec0438d11032e00ba011c0230371007e0008579239203e42b287cd003e08745748b0b0fae25fc59e8ce705421d5c6b78f2a803f007c05780010af20174007805300e203e40f891c90372029407b8ccb0f6e024c18a8117134626944d38487118e39cc42588371b5e42fc509885a803f00042bc8341037100060008b4f043900060008073003e01942c6800f0b7202bc037c671058e0fec02983b91a26088c4f889a31342269c52288d302b2212c05980e921ca01ba032c01f00472e043388126803f003c03981f7011a19ac0008fc71da2007c02982c70772344c5fc89a3008a231c7b28864803f003c03981f725ee0232000c073001e1f940798001157e008c59e8757167a08745928ae903ca1f5c4c48e73003e25fc5b98981118a2cbc4f78315246a019459b824d06a2047c0d688b680cb1e0c366804713b2006c04e400180e6003c07981cd01de00b408785e9025a02bc02980710eae03dc18a8a630482000427d938d0656200c14c8065031e0684169400180a64c0c4d3884b14260c544d188c71b5e02942c6800110ae1adc0638913173e006c0d980b0821f02bc007805300e2044402240ef839a01cc07785e92fe65fb43c188f51c4903be5c0800f0fae26246568ce112fe2dcc614898101e619c4340868315022acc8d6810f062a1004265933301de24820e6c1cd009d04460f28671014a03dc9818315148a04445fc89a3134a269c1e588c711a639cc4258fd1023e10ac7b48862839b2e0470d80f380e6003c0fb808d03be09e40798f0b009d03ce0fb829f06621d5c0e5938e81db1abc8d58328811b006410f815f0bd2446c886808c80e7003c03980ed01e6051e55f821d09f22b545978b250fae0ee44c0800d109903ce0768073001e03cc3ab814700a6017401682c702720c5c1dc83fb1a26414c4d08e87063d051e0768073028b1f5c4bf8c291da207fa079c0730512013a076c0ed01e62cf2076c1f700e6003c3ab8803076e37f407683e91e0a0b1416780650b6a16b406b806d028a051c145808728f60b1c1a18aa881e7013c03981f700aa01b43eb897f185203cc2da910d05e103ce00781f700aa16a407e8bf729c207dc0519533062e0342039c07303ee3bec07981cd043a2c945748b0b0fae25fc67389c91a722cda0e6cefb053227440fb800f039a014c02e802d02720c7c2b78a6c839b07dc77d83e11872089c0ff877707e60b82079cb3d009e01cc1a081f680e7003c0e6875710060edc9c683e3040203cc10e81390462035c2da910d131e01cc0174231815e003c111c2630296230a079c20104461f5c4bf8ce704622c945748b0b066e27242b78b370f06263c00d82532ef2443407985b484631f5c4bf8c29040207fc11383f30eee3c84129890b046216c42da806d221a145c96c898f053e0e84256824f0aa20922118cf2101e608c2129c6d309d21d0a118c06d00b6446c98c91cb0b5a0754886851725b2263c14f84ad077508060e5800903f30c1c0ba8982839b013c59e87d712fe070e20095f28347094c38d413782de07bc2da85ad01fa01b2076c1a3033203262da910d0011021659781231679019688692b30e9100660dc912502bd005688d81ee802706e40d1819903de16d2007d3fb001e004432e80150026502407683e507be3b4400c80650fae25fc61481ff036d01963b1865d0372072c0af8009190e07344c193b28033003c1ef8ed10022197400a80132812080400780110cba005400980ff01da13ec1ef83b7037200642da876d04ca057c33587d712fe30a458f8d1313de019456a401f8aae19bc35940198cba06e402a80c90b6100569fd800f00220f7c0098019002a05e454e801f0395005600c800f07be004432e80ed076e004c04281b71da21f5c4c0897f1312262c46d8c2916e632b44258c5f1a26326c1858ce115921a0c00a9083063a3c6449080b901df3684424401f9da21f5c4bf8c2916e607fc00f40858032003c008876307be197407683e70372072c13b831302be00242da85b1039a145c03692f904f24ef409a401f803e2a3200cc00f07be3b4400883b7002600640bc87d712fe262c6148b731096286c0429273151902166658fb314f9006600783df00221974076801300320cfc5a740198026003c1ef80110cba03b404285790eda105c1f383e500aa095c79482a9003216d413281ef08da0c4c0af821b026a09e4518830d17050216768806d0fae25fc614805503fe2d3a02ac1b901de) (ReplayFast.packedGroup 6 0x2ee1828aee809b01343eb897f18522cf49818b1e813b4c0c577404d963e2cf420087d7130225fc4c58c2916e6212c665804d159e349c64d8f7b063a3df401e8863086a1c9c0f288b9003d013659e8001163e10043eb897f1852332c5828981118a02ec0268b3101a22ae404e8a2881a32cf40008af5163e10043eb897f1852332c58281bd01761d9c06880d304f101363b38283009a242c55c809d055d03a65598f531a25027604e81bd0ece0a7414a8279054e03a44018e89040a07b43e789b881d30edc3fc8e4b03de42e2069c32707be337c0fd8e8881a302ec3b3832707be337c14e862d040a07b403c823710aa0d6462180bf08aa139c37b40bb809e02ec59e40c5926e16540a191cc81772e0470d97e91db21beca528b1f0cf619e433a866b100e02ec3eb897f18522dcc21a84cb157102ee0de800101762b3c3eb898112fe30a45b99083007a0434096812a817706f4794804d07be2fdc0b79202816707b416640b182c626fa051cc81139d02861ef87fe813b4e2414d820518f1024e6148b73011a349c3808368811b30a45b989c50a5901be207852c80af000457a402395aa065488b90a7157d007e215908d084d004e366832707be4bf4009858505423f2a00ac567014d004e97e81c90b0a5aa41508e82801f15a447c400b96de0ba2002c1c7056500060008005029a0004007800b0029003e002821d015e003c0298001002a1d74363801f058e0c5c1dc83fb00264c0c4d088db071a0a343a482ff05221bc423c822c8027003c0028053003e0b1c1dc831700020054363875d043a07dc0dc80131eea37f412184710046015c05a802f07f6042c12388d10eee236c67a40578d8e1d744dc9117052a05b4be2821f21ee4ef413c4023843a0b1c1fd8053077202bc02e8ccb1346231c5ca9116803f000400a86c70eba001410e80af001e014c00f802f00460c545d780b5222e1bc411984791df60422011c1b900450056002804e80171d741ff4005800a000400584dd1d1e1d9c77d82cf22a5002e002800109ba3a3c3b38bf2800b0004007876700de002c23b8cd10646454c3e682b10c5a0014a408087182a2b246fa8a768017002c00a808b18a6052c0b5401580de015c00087d7130200544628ad5227635fa00ac00f001601bc0fb81b900021d9c40180151bfa1ff44bf8c29011a19ac0ef827903ae53844c185630d8e04ea046c1b9043e057c0cc81531d4e178a00ac7d7130225fc46d8c29002902165668725158101be02b80010ece003c037808508ee334419191530f9a1f3c365808d0fae26044bf8989118a30a45b98e7304b618b400282b712de0fcc1738da4811b06040bc8be113f21312042c00b010a022e5748725166d02163eb897f18520214981806e810b002c0b5406f80ae00043b381f70372200c9c68479062a0342032cab70e4a2aaa02bc001001e1d9c00582d71556213c668400b8002384c109800b003e004c45a805595aa0c14564401f80021d9c1488e131472033c007938d1216200c77d81731f260b24161837f12de1a5478396a90115002e000876720ea28e40078abf1566002c55483fb0672004e3b382911c2628e436280cf03ee06e440197fb059e004c0cc832b08521e0c10f9463037e1c6a005c001019e003c9c688031df6197c2d285ab1f26088405080568003000416a800b003a0002005c00f001600045948245020a16343eb8fc7003e2c7c2ba85771302231460e898b10962b3cb9083b914263ecc069401f8fae26044628c1d1316212c46d8b1f12721aec56797210772284c7d98064801b209c63a840d1d71002e9c28001801e0004005801f157e087427c8ad5165e2c940218981118a35fc02a800d0371015600784f9157e2b541dc80431302231419e80d7043a35fc59280550bca16c400681f680ab003c27c8abf15aa0ee40218981118a0cf406b821d246a35fc4c5884b131239cca40825f164a2c2c00690e5077227bc2c687e503ee16c42f98a8d03ca2d146c280ed05ba0fdc3398266803f002c007858d003e06e42bc91c900aa0294029802d058e02bc02e8d1307f60ee418b89f11346268482988c711b6056435d8065a1fe05740694055a3922e0200fc00b001e163400f80af00ca16e4037800100ca1794007801f00a6002c16383b907f607dc2d880d700aa19ac40689a3118e098a02ac1f7192211a42f285b100aa05e410f815728aa03143328169215e1b5414b82ca80cb003c00f805300160b1c1dc83fb062e02bc01680a50002163409c805d1a26424c4d189a1008a231c46d80eb00ca414c0ac815d0d76034a032c5f3001e014c16383b903ee16c406b8262803f30e4000801f00ca344c335867116fa3512032d2f700c901ce1088ab680cb000400f81f7192211a42f285b1001601540bc800f16fa087c0ab9455018a19940b486d5052e08947e38ed126920edc3bb81b117ca2daa00fc7d712fe30a400f81ff044e201c689401f801e1f5c4c0800b12fe30a446d81f7002b344c33580a32a66087c1fd96608017021400a8579239215941c180010966003c0058053005a02bc02e8065000212cc1c180152392013c005c1b901f207c42b28ca90fae26044bf89371852339c64682eb101a20240dd8f73202a2214433800b108a20cc48180bb09261c1449c4015810a00040078015005a02bc03981790bca)) (q (ReplayFast.packedGroup 6 0x1cac53c408d8e562b9a044c72b1555015e0008b3a80ab2c6c3968a9a802718bc00987d6801b06f413c800c809b15e420f40418c5a087a01ec56718523dec053403b81862a02007c1d102a900360ec821f02ea005a002ce2b0b9d000600282d5001e001474784dd034e1d9c0068245020a000411c87d71bfa2604462831501c5003e00782d50009003e002801d000a041402b800d048a0c5459487d7130215a449c88c5185e1af435d8b1f001e48d407293ae80470c9c05f8286802302b4a8b80772ba10036002801d009e001400e87d7000a041402b8569004600344c08c2f0b2611544138e8f09ba1d9c467819f0021008e00281050252015a006c005003a003200fc569185e164c22d85951812003c49b8939063a000c449891102860482006c005020a0004413801f001a56645658af10ad20c743eb898112fe24e45b994370f162542006c005104e007c082800115ea2b3c3eb85690e560c744c08ae312721adca1b89450019007e9cf83df064e02845fb94b3033600aa009c6710ad226044bf8989006630bc49b8c290a6639cc02085930c160bac8ee8433151d00160028001003e1b640098023014a02bc10e805900a619c431793030ad20c546a08a4514da26844298a6303fa24dc30591cd087a02e40da88391102046a011c04d003e0014000803b0026001400087d7130225fc614809d0ad24c0c5b98c291566100418a9333101624e4383808c8027013400f86c7000a00041998cfb002602bc10e805901ee02d4338862f260615a44d189a1134a234c49b8e730c16096426d8ba90f06260c08580228027013400f80050002004c01dcafb164a15a43eb862f130230bc5e785928027004c026801f07060652009c005009a007c67d87d712fe30a4200930303fe2b2454d80132379007e002804d0eae000401e801f007602bc10e8059005a19c431793030ad2415402a89a0807706dc3eb8b81017619c42b48b1b063a00ea01ec03d015e087402c802d00a64c0c338862f0ad226845368055926e1adc06391a90c1500f60db8b810ce22bbc58d8ab30ad20c543eb803b880226044bf89390d72023200fc00500020ccc00f80af043a016407b82c70ce218bc2b4930307be0c9c4d089a5126e39cc307825902ae3224744841b004706ac4d188d31d9626842b481a90b2a031405b8a14803f001402a8005009a1d5c00083df19be0c9c316801f00462bec59285691bea385454680d710aa51d46c883b31f96066c0f0823880472e0400fc04d036e013400286710cfe2c6c57f801316b1001602680050d8e1d5c000803b032a007c029821d058e0ee40ad82952f06445c37881c71e46084c119846b137237440b688c30d12022200fc001009a1d5c002803b032a007c0439117052a071c11997830d8e1bc42358f23137205b4044866b170230fc011401f9f8e3b44026800115aa270c5618ac90fae25fc6148b7324f60dac665824100162b34393824d1a26006e3eb898b109619e433d89050035002e3c19400800b0014016800100b20874026875701ee002c0298315003e00ec16383b9101a040c4d189a1134e0a3446388db10960c7c72590d31b5e3c644d6976e807701343ab80d3009a1d5c0fc938d1b82071c059803b193a0a7c17a945a80774e341d88299007a200a00fc0050016014c18a80f7005a000402c821d015e0294026866b027219e433d801f037a00ec01786b901660b1c0a883b901da237447689a3071a10945b582e5055a119424640b38eae07e49c6808902aa0a640e8897c807701343ab87830d9a03ac10887450e860b1c87b80870e1a0bdc3de830f0545007e3358139037a02ca005c005043a013406882c7005a002c01786b9026203dc0008059015e029400f880d20aa268c4d089a5134e15ac2b688d311b639cc4258ee5210609347fd824b106e224c459803b0d4a0e2c147401f800a087402680d1058e00b4005802f0d7204c419980f70002016405780a50eae19ac09c86790cf606f405996230c5a081403c82ab01da2374476894d1346007c20486b910c6221443988911162215c230977b0ada24140b08555072a23448ae895b185e1ba4450966322b103b64698871120a3b92069c1ed039608042eb81c6811302cc10f803d840a01e2002c04d000a06da00fc1e3077a109a002c001007a03b40028ed1034a35147e387d712fe2dcc61489810162349c7bd8c9b01a61bf449c890506d1006e33c867b10ba022444088c1003e07943538c1f1c29001602687d712fe30a42008757101620343bb866b05f2006c002820503da01e4177938d05320bd2076c03d0fae25fc5b98c291302236c02687570df61e0c3668745051a03ac7688fc71a4e03b47bd8f7d124103b65648c51156503ae02687570f061b343a181cb05f207e44ec801b05de242c9c683af193a0814002403d8fae26044bf8c291a26002c02680d11da235140698d771a4e1bf43ab866b063a24e42b280b32c46081403c82ab0cf619e49748863117219d43eb872712fe262c1848b73109610ac0f2803c80071f24233800281a72b343eb831d0a862e02068c75703f20f7c66f81c5040a07b4b0b400b809a1d5c3c186cd05822ea417c874503963c0c0089623040a085c101800b05de0a5c1618293082e0d7c00b80f12a2e016c0ea404d809a013a020c641008103162b48c2f0189) (q (ReplayFast.packedGroup 6 0x4f6010804e8037002400d80d9823e2c9405dc14f110e2afa00dc01b016f2acc09089d70175006e01e80090db201c403581230fae25fc61480b704be006a05bcd190235006e3eb897f18524ba4097813b16e616e40ac880d062a0da400d8d8880d71f5c4c48e7312fe30a44c08c71185e00f436c864300d631dc01987ed19320afc9548ab70c9a4ba4431803510e6142c8ac85930b360794b3c40718fae262c425897f185226044628c71155a04a44e58af3027a2da41eb8843079e4ba47bd864710c600d4439847b057a07946f8405f8252020c5614009801200f4029805f005e013c05a86c70eaa3344394807080bf02bc10e80b100be0b1a058c07501060fec4d08ccb016d017e114804e8013002406c8009010e163401e86d900ca02c43eb898112fe054c58e8ab30242275c02f8afe82a730a40e1800f8132003c07c91c9251502c600480490012021c032803d0fae15e404c897f1852003c02b807b994202c45018ab8801f01ec3bb8e35101619ac33883f3018a003c0f4408b841a01e2032d3091599002601e809900ca002455f8ab3155e3e5c3bb807b1571002603287d713022314638803d0116047c5928083079e35b45b48ad50c5a18cc3a682e303720a54148843b02ee00242a3869d206a074c0a9824e8117019407980650fae25fc6148981013200f4041808b0452070a045d4c3159e1ddc03d4065813200f40b6808b00c90396559812f1552551c15c9548811700f404c816d011605a4091408b807a02640b6808b01ca1f5a0b6c4770bca06744178cdb0412454c03c85cd04fa5e520b4c7250239057e0b7820d03dd0336106821500f100f601e82d5019a00f4029815f0439033601e802f043a014c0168075014a0c5407b80cd07da1c0437387f31015059e341880c82bf013c03a80a502bd058e3a6804f02c30844030415f93ca090406640618f061b3403040b79ef601d4052831701062dac1fd8d1311a223ac29c8b45136e02dc4464001800208ea010c001004101f6000807c81530004054413d800204f20aec0011699056e000843e82b300046204157800231720a9c0011815054600094b6829f000465d414d800259f20a5c0012db5051e000953a81bf000406f41438002544a09fc00107dd04ee00089ea8133000404c4075800201d2097c001157904ae0008a8a8253000457c412380022cd2090c0011645047e0008b42823b0004573411b80022c2208cc0010ee9045e0008b2c8223000455240fd80022b4a075c75104d1031e0008b2d1e9e2c6a02fcc711ada2da42868083126e23144bf898b194230a4673884b031a1a1478792e9110a218c487893d127e225c3a9805f26220af432781e7063627a201ecc3b000200f455a8b2d13b631c44628d6d16d21434a8684b703221272061c2150eb20802059c001018d00f638f80b3187600f455b8c7116d2231437384b681670004a80803d816600f461e8105003a0462059c001018e00f2046cb731852101c478880c807b00f40758fef007b000406180b3007a02345969465163604447c488870e9a035415c80fd15950446a188b80811b02cc04680b98fae02c405c40edaa66344a046c00101da030c01e8111011903ce00080f28223000407780f280c700044f58ad329b60c5c1dc812f16d6344c64d81832cbe101421382df08ca22e4184805f00c636bc8bb836c81db00040768b2d28ca04447c4402588020092088c001165a026408740ed800200f406180b30df6163404c80ad021e03b41e28c3d01c5043e3a680d502171b34084c78302071d145d687bb05da0c4207ec6cd0f062764177820d001903cea1e8a3a81df17645be849f182e053c11f827881db1cac3eb898118e21fac3f4819323f22624739897f19ce30a44ad872d13762a5c54d80ed2c9e215c48080ef0dd21f1435d923e81df086436e833512ca24e2076c1930a1204fc42d867511f610c423140c3800202cc0618b2d1636034631988868187030c06880eb808e2cf2074c00116860d3c59240d18fae034405980e5930232844628a0300524bea071c5b9042217642f28c170e7638ac9e640d399ce30a42b7867f1a5232340dd82eb086903463eb800112fe0344584872b08ba2b9a068c0011852310417340058bb2305c2f28004818700040618b2d165e0344a328f8881a3000459686fb01aa0f141088001160219fc2b78b2d163618cc3eb80330a6625fa061c1650166030c94d80ac818702cc05680d50e5a0f1436d89bb04222a5c2b7894681672afc55a803d0e562aac61c8d131a4a03a201ec001007a008402740899f462bc201ec08915e200f47d1408980020224596942f110e2ad2044c03d01121f5c4c08c7100e6375409340738002023200ac00116462d0c6148f7b13d650f400a8b08807b000401e8af9155a272c3eb8af5194200745018afa807b0004039803d165a50bc443403d80021f5c4c08c71007a041400e811c807b1f5c4c08c7100e600f4061871f1baa2c7201ec7d7130231c4039803d16d203543eb8981185e084405180b2807b000406887d713022314a94845d00022c8c5a187d712fe50f401e8b0881a30c54039c001048a2af45598ab5157e01ac06a8e410e3e01cc55740c7803a2cea062c16f1ba607e2061c0012a0102ee3eb80b99942280a059cca11406048a056c00102cd029e50089808143) (ReplayFast.packedGroup 6 0x18e490a80df293a1b7c00f40f3804e01ec1e28009003a1e0c3668d3713ca0bdc47a80992f223c0c048827504de0d72076c6cd1cad03a60048dd30f061b343868d3705ee23d487680170b0a03d446f40a9804e1bec57d806f1585020e31c808280b701ec1e28027020a01ec20b80e5015200243c186cd037a339447a870d05ee4f4478182792376086c2ee81d5049e050402d40e580121e0c0dc80e51ba61d6c080820d0b6a34ac96c8441037e1c5a072c00901c61e0c36687430e8a0be48a88f0303461c5c048825529f206fa037c31d080e01ba071c009037a1e0c3668fc911ea1142070c0090d8a532206fc7d7130230bc63885930fda0efc56140dba49a2baa06cc0d5018334fc7c4407b8012009c03d8105003a0304032874d045e0352068c0bf0309019603287d6818301ec00e8027019e02de06a8105020e1f5a043cc3d018101ee03d808701531f5c4c08c7108ea1d344bf8c2901a2262c4258ed10132009cb6487830f760c0c7fe408780f6021a042c0090d8a3c8ca648079093e1c6404080fb102202dc7b0407b804e033c3eb898118e2021400480a90fae25fc61480d1131232b45b98027019e3b4406c80ab008e286c6708ccb00f503663eb897f185203444c08c710132009c08792da81a303b456a40a98012009c0678b7d042215e419680e30102036c092866b01aa264409a8c2901de344c0744087804e08443eb898118e25b22042c0d52c9501ee3eb897f16e630a44c08c7116162bfc5808957078e3de4b2783c9080e3f74436827e80cf002423b80ff0be643a42db80f914aa019c5134027804e007402b8027020a01ec042816b0c66410203dc027003a02a4043807b01a228a406f4087804e04143eb898112fe31c458f8ce70c6631fc04340d1820a014c3eb8981185e31c406c84750e9a0342054c07b004e007408287d7130231c40548b1f0c66038463f808481c300240bf8a2881bf009c0828c3d015103665408633029903460048105119e115406892e105b22bba068c14722462b0a05bc74d0175024e9228008810f08f4564407b804e007406a8087003a035403d40878e3e1e84566407b8f422b2a032c98118e201ea01ac0650011009e0048027006a037c032ccfb00ad009e004803501c2009c76880d1006a021c03283bf012603644c88bb0812700241df8cfb0e4e2a5418e814901262642043c0d1006a019404380090d8e1d5467d8cd1001d01965678009006a33ec03240878fae0fec4c0897f131602dc6388c2910964b6c63f91dd010e1024707850d03b5038659b8727154e33ec59e40d998522dcc693870118622b3a068c0d101b22b540ae904081b302640688035004e03640de872701c22a5454890671535038604c80350fae26044bf8c71185211d4693874d00121ddc67d8c85119e2b3c3dc86c923ea023206cc0090fae26044bf8c71185211d4a61874d0eee53643638cfb02050346004803501a22cdc56a8b2505b21c9c5468361154d034601a80d100a611dc724828881a30024013872527e22b8a013cacd2a72009c58e40bb876e3e2205ccd2d0011028e05189ca80a700240c5899f0301003e0078052806b02c4b4380b90fae537c4ed8acb1302262c05b8c711096527496d8e0f0a1a00d205cc71f13be2b34a9c83bf0fae49c47c4897f131602dc0758c291096232c21240b787f64bfa058c1230e3e045a04fc21523c1026e1998008810f102c0b3407b9e9e1fa431c8aee801301ec16a8008810718cc577407b8012007402b8009048a007408280d1163d01c666d8f8d00f1018e08d815926a5017e06c811c80b3142c16d405395c21cc454f403d9f3e2bca012c2552699006e398811c801f1c9c3928a928013003c03a8053043a02bc004863301c1002600780af043a014c052807500121bec01e86d9003601643218d6d132e266c463884b0049006e00780af043a014c0528075007a002436281b901620b1c07b831507da084c8678d2302be2e4a007c00f016e2c92007c00f0036047c0688abe80370c14007c05f00c600243eb897f1852003c01e801b01e602643628d37037a082c0ac809b10161ddc302405f801e00f400480cf00be006c035d17d154d017e0dc808701fa01ac079401b807a0024007801b00f61f5a007c00f00be018e05d811e80bf003c04c800900be03cc0048099001e017c097825f00c61f5c4bf8c291ef604a409d898b109626246568b73007a1b142dc8d37037a1c3400b827902ea087c0ac862d1936202c18a901b013e223202fc7d7130200f4362805f00e202e45568e41155d01c64c08c711a6e06f43868279002e05d410f862d0fd21d3444381611571017e638954901ca190c02f400f807a00243628a39037226e4007811f157e011c1e78f890fae1d344c090750106057c56a400f807a002451c86c5137208340dc825f001e04bc031816f25ee087a007c03d001228e436289b9041a06e406780710fae25fc6148153001e04da0a9c7d712fe30a44c08c7101ca020c0764071807a28e436289b9041a06e403840d98e620442038cd370e1a09e41688016806718cc4c48e7312fe30a43388e3505d600cc0be406b935625ca00dc45713f2433a004c009027a002406c801b00d62c74559812113ae18c454d406b807a1b64004801b00e201ac06f407180e22bba0a7caf30e4e2a5200dc0090036)))) (q (q (ReplayFast.packedGroup 6 0x2604638805703d6034439d96870162095c04c80c1002a009202bc057020a007406a87d7130231c47a78b59018d015ebf48257204a019c04387d700fa25fc38f8c2900ae2cba043c00b01be15e48dc85e50af2002c039842d0122029c03c819b1dd63a2404d84690836073c04340918bca15e423985610b66061c048409f80d6027a02cc05915e903363bb82411b290326001800b00e6022c061ca3901c202fc0538079012a021205dc00b000601cc075806b012a0492051c6c5020e1d5404c810880b318e40a4921500b2448a04fc0d70249022e01f8135041e336c04a80d8807300e42da40098372002c001804d01fa004460b809f0d9e029c00440678016019c03b404d8af201cc008804d01fa1b3c0bb801280ef01cc0dc80c3018a029c0748d91017500362bc8073018603140538e8901d2003414c808a8077000c01d8aff0cfe2c92033c1b90016000c03980df018603140538079075e025410697ca80af49345804039842a083406c806300f1004e03b80cd03720322008c07303721f4a001c003003a015c001801d020a04b400887d7130230bc00980a314022bd2009c011001601cc00980390006024c033817b1d2e28e45e380d880cf004c033800b0006007403980392e250046005800300e6004c082812f0022010e03d80648023002c009800300e604bc01c8105025a053c02487d700864eba004c0110011013602680088047008c004402b8056002209ac189001104be1428008824b0944004411983e60022089c22f001100c60188008820f33ec004410389fe0022080c361001103febdf800881fb3ca400440fb944e0022055c0ab0011001e003800881eb0c8400440f382e20022078c99f001103be4af800881d72e94004409181220022074c1c50011039e698800880ef01dc00440dfabc2002206ed5d100110366a4c80088177037400440b7a80a0022053d2570011027690f80088137325c004409582020022049c0ff0011023e1af8008810b0d6c0044073864e0022037c3db001101ae1ee800880c708dc004403f846a002200dc3730011004e001801d00ae000c00e80b680070024009800b064e000c01c81110e4e048c36280e10036016c3aa805680370024009800300160c9c01c811100361c9c0918121023e019c0948063007e023a00dc00900160c9c001803900260444037801a802700240058327000600e4009806b0012000c00583270072004c00786c501c2016c3a6808500ca01cc70c408580121d5466d83dd02de03ec513920280a3002402881c71d5900e60048373046a0bec04940138006002c033812d00de004c4f7809515f5004e005800300de019c09680130fae26044bf8c2f1852028c500809c80270024001817f00ce004c54a8727010a2bca009c00b000601bc0338065001205fc3a6801300720122037c009013205fc193806f0eaa1b1c02880c51e66040c0e380f1170a260a037c009013205fc193806f0f9a1b2436584e702ee01dc12795d121825a7492b9331033e0972037c0091e46532492b807902de03ec51395d08007000c056800300de0f12039c0090c5a07cc1a0406f8006059404c800300e601bc812810f00c901be812806f068101ce04c800300160104812810f01821f5c4c08c71009752343f44027804e2a5a020c00901fe06e42f996770b66083410a846900f25264115817700ed000e0208121023e000c0ac8338808726040148a00808301045a780410006010c09380130111010e004837300160c9c91583b7024e18cc73840418012000c09680ab008227bc57d80a70085010609680df004a0054025830513ae2bfc500867f2a1d00961828b1a802b1c7c1828b1c8007000c08b80730012026c090811f001604b4055812902b21f5c4c0897f131630bc6148b73002a212c6898f7b1996202c64d81bd0cd6039c02b8301018a0102001c003004a007e05d801f147d02ee04c801f04ae1f5c03089810e9a39a2028c009018a0362012c00906e6002c193826d24560edc92b80c30225000e004800b025a12cc055802513de2cbc0ae8afb164a010c4c0897f131230bc6388b731ce6055c326922f0fda1cec3a780eb10b60edc062887d1232000c64b81f524d60fcc0ee85670ada1642012c00906e60144c0280ab0132002c19380df018203540748025208e0a9405d860c81d3034451f40c18012002c06280d90012002c0628327038e03040e28e89192e327420d8155039e1cfc3a081d10e72021c17740df801202ac57781eb009657045c040d98542370436a92570eb20c62068d42f0e3e050a060c00900160edc92b8561001603143ac81cb04021ee40aa862d0eee19ac72c40b398e61fb2054c00911ea0bdc78180f1015204fca3a40a981521f043dc830f01d20462054c2f30ac5021e6638008804f2a6c7208a948017002c05980268103084402b406f8af20202013c00b023e03f401386fb0fae25fc6148b7300dd005e00481b90bb2020407780d08017009c00b800b00f6002c043810480f700243a6822e8017005c013800b0182002400b807b004e0384362874d1a62016e04c8d5514dd002e0708457037e002a00bc01701b1007ea17872b2bf9005e00b805b00f60f1400e8027028a011a00bc07b078a03cc013801d00b61b34023870d1da234dc00b81ab0fae26044bf8c7118522dcc0548c9b0ad2) (ReplayFast.packedGroup 5 0x1400780090fae2604638800701c20044362805b0e9a1d540254007800e002400786c51e46002c0538011000a000c0114007801200140034011801200140078003001601cc0614009800a0024082801d002a0152004c00513c600140b283c5001e000c10880090fae009c4c4872d1ce650bca188a3c801300141e2800f042205940088066800b002c002800f01ce1d343eb898118e21fa4083808b029500160028105003a03540328009024e00563198a3e8013002c0078005003a035429d807301f21f4c07f8a3f1f1218b41db81030b6a021404784bf04e25b92002c005003200240348a3e801300640078005008e1f5c4c08c2f002a084404480091e0218e41a54015801e1bec00187d712fe034c61480db14fa3c0400a4019803200140a58a3e803300140078047003e02640604011801e1bec3eb803312fe339c01d4009800602845414005800a002451f800f001601cc0768010800b002431981270c6618b40078005002b0d045924011801e0d04023400980ce28fc03380d50c5a00447c483b7001e002c0dc8067002a05d45188009000601cc04c806d0032321c34e854b1f4e18340d1830f054900460dc800f001601cc04c8f89076e00540ba8a31002216c4042808f0b6a132413d87c08023003c00580ff002100560398e890136327410f400f801600540078105004a048c3938725022204740458129005218bc09040258016003c0828003004a0074015814f004618e43eb83b7016500ae01280030016003c082801500e6015c09280490fae0edc31980b2804b003c08280250c7215a400a800b000601cc0374029801e04142b48015001600fc039806b256e023a012c00b001e007400a808b000600fc039803d00d61f5c04789811b9a31c404d8e030f22157c01287e90e9a0a543de830f110500960418104801f005400781230e4e00d4088400f804a005436c8063001e053c01585690c72001c3eb8e151ce2260401483d3185e31c402c40078006002c36380f30eaa3c8c79980a700f202fc003402b80c6009400a807100a2002c0a7800f002a01cc3eb8981185e31c43f687e9076e1d3401c80530006002c03980d71b9a166c015845501e90146028800a80e3053c321804880df1f5c70a898101ae31c45cb812480d7002c037806b00e1018e0128015020e00fc00580730fae26046178c7115ea018c3f683b7011e032c07a4063804a052a029c0fb011e05dc03180dc80731b247994025804a0054001800b0116003c02984770092015c01c8633066e37d45434039837200e202bc09501e2336c05c402581760056058805703d60054082801d0c7228fa00ac0b10fae)) (q (ReplayFast.packedGroup 4 0xc10e8003000a001c02e867f0ade02bc03f86332026025c00684030ef6452498b8d11134a0f4405e8fa8801b00142b790130c6619fc03f800d278e24b44a589a11392385c1038a2c801b0014003875113fe215c01b89488013000c004813c801701dc027400980060874004800100ba002c0228f51015d002e00180930082004c062804e8003000c0028001008a0874057800d0c663572000c003001201cc006800b0042024c08c80b7001e147405380010c420362006c003001204f4001800d009d003e01881188013000c005802f005a00840048003043a02bc016800f000600140038045058e0fec09893212696550c47688e90a1a1d4432488d3185221b41268280801f000c01680ab05f9002e001804e80131c8c05a400780060292002c0750007000c002800f001601cc00381050242002400881130252336c04f93ae80130014003800f0242000c3c58105025602b408b87d705ee1cac4bf811d16e6339c749811b064a2634139824110460434995400780060014095811f000e002400881291e020482008c005001e002c067808b00bd0026001800f000e001408f812b001601cc141811b02b203240a887d7022a25fc6148b7319ce202c066836e800f003c00281170e560474001808102b500160088009001e00140218104800b) (q (ReplayFast.packedGroup 3 0x2bc1638009008a0004ba88bc900ba038c027400980060b5400280030012087400080af0132002c319867120f61d34085804e8017000c0068009001500360018005015e087416381af000a000c004821d058e0fec1df8099000206e408792db2a36264409c85e90119002600280030036087400080ab01320024039809d001e03dc1db81392a361d34030804e8013000c00280ab015e000416383bf00122684638851b18460392004c003043a0b1c1fd8099015e0004665805d1dbe02a2000c00305aa0002003c00528964922000c003027a000c000802f009e1b1c3aa810719a204ca000c003000200240178003005a) (ReplayFast.packedGroup 2 0xc09e80010012002c082878b00f6410c2428007000a15e407797dc800b000c00280af00ba04e46628f70800f001400180010012002c082807b015e18cc080808b008a001c163400b8006013c00080a30013000c16a8003000a002c10e8009008a000405780991ea201740b1930b002e0132005c0050006))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2454613 : (runProg 6 (evenMask 217) (s2454613,get4 s2454613 0) p2454613).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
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
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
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
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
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
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h32 h44 h52 h53 h58 h59 h61 h64 h91 h112 h120 h122 h123 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2454613 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z3207 u122 122) u125 125),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z821 65),Z3946,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u32 (R u27 Z1541 27) 32),(R Z2275 u112 112)⟩,⟨⟨(R u7 Z294 7),Z3427,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z998,(R Z4024 u112 112),Z998,Z998⟩,Z1744,Z2396⟩,⟨⟨Z466,Z3642,Z466,Z466⟩,⟨Z1158,Z4125,Z1158,Z1158⟩,(R u6 Z1915 6),(R u52 Z2601 52)⟩,⟨⟨(R u6 Z635 6),Z3859,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R Z1426 u91 91) u96 96),(R u121 Z2102 121),(R (R Z2830 u53 53) u56 56)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3261 u125 125),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z866,Z3966,Z866,Z866⟩,(R u32 Z1601 32),Z2317⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3498,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1048,(R Z4043 u53 53),Z1048,Z1048⟩,Z1783,(R Z2432 u112 112)⟩,⟨⟨Z507,Z3708,Z507,Z507⟩,⟨(R u57 (R u27 Z1232 27) 57),(R Z4144 u112 112),(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,(R u70 Z1951 70),(R u52 Z2650 52)⟩,⟨⟨(R u70 Z674 70),Z3882,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1462,Z2147,Z2850⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3328,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z898,Z3984,Z898,Z898⟩,(R u65 Z1670 65),Z2340⟩,⟨⟨Z391,Z3550,Z391,Z391⟩,⟨(R u70 Z1086 70),Z4078,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1829,(R u57 Z2503 57)⟩,⟨⟨Z566,Z3746,Z566,Z566⟩,⟨(R Z1294 u58 58),Z4166,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u71 Z1993 71),Z2745⟩,⟨⟨(R u71 Z714 71),Z3908,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1486,(R (R Z2191 u44 44) u59 59),(R u120 (R Z2910 u116 116) 120)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3380,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z952,Z4004,Z952,Z952⟩,Z1710,(R Z2376 u112 112)⟩,⟨⟨Z434,Z3598,Z434,Z434⟩,⟨(R u7 Z1122 7),Z4107,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R (R Z1875 u5 5) u53 53),Z2548⟩,⟨⟨(R Z602 u5 5),Z3789,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1321 u122 122),(R u120 Z2049 120),Z2786⟩,⟨⟨Z752,Z3928,Z752,Z752⟩,Z1516,(R Z2221 u123 123),(R (R (R Z3102 u116 116) u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z830 65),Z3952,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1549,Z2289⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3434,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1002 u116 116),Z4029,(R Z1002 u116 116),(R Z1002 u116 116)⟩,Z1751,Z2404⟩,⟨⟨Z472,Z3654,Z472,Z472⟩,⟨(R Z1186 u56 56),Z4130,(R Z1186 u56 56),(R Z1186 u56 56)⟩,(R u6 Z1923 6),Z2613⟩,⟨⟨(R u6 Z644 6),Z3863,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1440,(R u121 Z2109 121),(R u120 Z2836 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u120 Z3295 120),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z875,(R Z3970 u53 53),Z875,Z875⟩,(R (R u32 Z1611 32) u64 64),(R Z2327 u125 125)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3509,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1055 u69 69),Z4049,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1794,Z2444⟩,⟨⟨(R Z525 u91 91),Z3715,(R Z525 u91 91),(R Z525 u91 91)⟩,⟨(R u121 Z1251 121),(R Z4148 u53 53),(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u7 Z1965 7),(R u52 Z2657 52)⟩,⟨⟨Z682,Z3895,Z682,Z682⟩,Z1471,Z2158,(R u120 Z2889 120)⟩⟩,⟨⟨⟨Z141,Z3337,Z141,Z141⟩,⟨(R u27 Z909 27),Z3992,(R u27 Z909 27),(R u27 Z909 27)⟩,(R u65 Z1679 65),Z2345⟩,⟨⟨(R u65 Z403 65),Z3568,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u70 Z1095 70),(R Z4082 u112 112),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1836,(R u121 Z2522 121)⟩,⟨⟨Z572,Z3758,Z572,Z572⟩,Z1298,(R u71 Z2000 71),(R Z2751 u125 125)⟩,⟨⟨(R u71 Z723 71),Z3916,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1491,(R (R Z2195 u44 44) u59 59),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3386,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u52 Z964 52),Z4010,(R u52 Z964 52),(R u52 Z964 52)⟩,Z1721,(R Z2381 u112 112)⟩,⟨⟨Z443,Z3614,Z443,Z443⟩,⟨(R u7 Z1129 7),Z4112,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1884,(R Z2566 u58 58)⟩,⟨⟨Z610,Z3823,Z610,Z610⟩,(R (R (R u27 Z1344 27) u28 28) u59 59),(R u57 Z2070 57),(R u120 Z2791 120)⟩,⟨⟨Z766,Z3934,Z766,Z766⟩,(R Z1528 u96 96),Z2253,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3237 u59 59) u61 61),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z840,Z3958,Z840,Z840⟩,Z1575,(R Z2300 u61 61)⟩,⟨⟨(R u71 Z308 71),Z3443,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1032,Z4034,Z1032,Z1032⟩,Z1763,Z2421⟩,⟨⟨(R u27 Z480 27),Z3665,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨(R Z1210 u96 96),Z4134,(R Z1210 u96 96),(R Z1210 u96 96)⟩,(R u70 Z1938 70),Z2639⟩,⟨⟨(R u6 Z651 6),Z3873,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1452 u61 61),Z2135,(R u120 Z2840 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3318,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z882,Z3976,Z882,Z882⟩,(R u1 Z1644 1),Z2331⟩,⟨⟨Z368,Z3519,Z368,Z368⟩,⟨(R u6 Z1065 6),Z4054,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1798,(R Z2459 u64 64)⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3721,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,⟨(R Z1263 u91 91),(R Z4153 u53 53),(R Z1263 u91 91),(R Z1263 u91 91)⟩,(R u7 Z1973 7),(R u52 Z2667 52)⟩,⟨⟨(R u7 Z694 7),Z3900,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1478 u125 125),(R Z2166 u122 122),(R u120 Z2899 120)⟩⟩,⟨⟨⟨Z187,Z3352,Z187,Z187⟩,⟨Z925,Z3996,Z925,Z925⟩,(R u65 Z1685 65),Z2354⟩,⟨⟨(R u65 Z411 65),Z3574,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1102 70),Z4087,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1846 u116 116),(R u121 Z2529 121)⟩,⟨⟨Z577,Z3763,Z577,Z577⟩,Z1306,Z2005,Z2771⟩,⟨⟨(R u71 Z730 71),Z3920,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u32 Z1496 32),Z2201,(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3410,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z979,Z4014,Z979,Z979⟩,Z1727,Z2385⟩,⟨⟨Z450,Z3619,Z450,Z450⟩,⟨(R u71 Z1144 71),Z4116,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1892,(R (R Z2588 u116 116) u122 122)⟩,⟨⟨Z618,Z3833,Z618,Z618⟩,(R (R u27 Z1348 27) u59 59),(R u57 Z2078 57),Z2796⟩,⟨⟨Z792,Z3938,Z792,Z792⟩,(R Z1533 u96 96),Z2263,(R (R Z3183 u58 58) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3257,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z854,Z3962,Z854,Z854⟩,(R (R Z1583 u91 91) u96 96),Z2304⟩,⟨⟨(R u71 Z312 71),Z3472,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1039,Z4039,Z1039,Z1039⟩,Z1775,Z2427⟩,⟨⟨(R u27 Z493 27),Z3690,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨(R u57 Z1225 57),Z4139,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u70 Z1946 70),(R (R Z2644 u116 116) u123 123)⟩,⟨⟨(R u70 Z667 70),Z3878,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1456,(R Z2142 u58 58),Z2845⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3323,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z892,Z3980,Z892,Z892⟩,(R u1 Z1653 1),Z2335⟩,⟨⟨(R u1 Z379 1),Z3545,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1073 6),(R Z4058 u53 53),(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u52 Z1818 52),(R u57 Z2490 57)⟩,⟨⟨Z556,Z3735,Z556,Z556⟩,⟨Z1286,(R Z4159 u53 53),Z1286,Z1286⟩,(R u7 Z1978 7),Z2736⟩,⟨⟨(R u7 Z701 7),Z3904,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u32 Z1482 32),Z2170,(R u120 (R Z2906 u116 116) 120)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3373,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z945 u91 91),(R Z4000 u112 112),(R Z945 u91 91),(R Z945 u91 91)⟩,Z1698,Z2363⟩,⟨⟨Z424,Z3589,Z424,Z424⟩,⟨(R u7 Z1113 7),Z4103,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R Z1851 u116 116),Z2541⟩,⟨⟨Z590,Z3775,Z590,Z590⟩,(R Z1317 u122 122),Z2022,(R u120 Z2782 120)⟩,⟨⟨(R u32 Z745 32),(R Z3924 u112 112),(R u32 Z745 32),(R u32 Z745 32)⟩,Z1506,Z2214,Z3097⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3417,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z985,Z4020,Z985,Z985⟩,Z1736,Z2390⟩,⟨⟨Z457,Z3633,Z457,Z457⟩,⟨(R u71 Z1152 71),Z4121,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1902 u69 69),(R (R Z2593 u116 116) u122 122)⟩,⟨⟨(R Z627 u69 69),Z3840,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1421,(R u121 Z2093 121),Z2823⟩,⟨⟨(R u1 Z804 1),Z3942,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u32 Z1537 32),(R Z2270 u112 112),Z3200⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3209 u122 122) u125 125),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z824 65),Z3947,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u32 Z1543 32),Z2276⟩,⟨⟨(R u7 Z295 7),Z3428,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z999 u116 116),Z4025,(R Z999 u116 116),(R Z999 u116 116)⟩,Z1745,Z2398⟩,⟨⟨Z468,Z3645,Z468,Z468⟩,⟨Z1163,Z4126,Z1163,Z1163⟩,(R u6 Z1918 6),(R u52 Z2604 52)⟩,⟨⟨(R u6 Z638 6),Z3860,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1428,(R u121 Z2104 121),(R u120 Z2833 120)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z3263 u123 123) u125 125),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z868,Z3967,Z868,Z868⟩,(R u32 (R Z1608 u28 28) 32),(R Z2323 u125 125)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3500,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1051 u69 69),Z4045,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1784,(R Z2433 u112 112)⟩,⟨⟨Z513,Z3710,Z513,Z513⟩,⟨(R u57 Z1234 57),(R Z4145 u112 112),(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1952,(R u52 Z2651 52)⟩,⟨⟨(R u70 Z676 70),Z3883,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1465,Z2150,Z2858⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3331,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u27 Z900 27),Z3987,(R u27 Z900 27),(R u27 Z900 27)⟩,(R u65 Z1673 65),Z2341⟩,⟨⟨(R u65 Z396 65),Z3563,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1089 70),Z4079,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1830,(R Z2511 u53 53)⟩,⟨⟨Z567,Z3754,Z567,Z567⟩,⟨(R (R Z1295 u28 28) u58 58),Z4167,(R (R Z1295 u28 28) u58 58),(R (R Z1295 u28 28) u58 58)⟩,(R u71 Z1994 71),(R Z2747 u125 125)⟩,⟨⟨(R u71 Z717 71),Z3911,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1487,(R Z2192 u44 44),(R u120 (R Z2911 u116 116) 120)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3382,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u52 Z955 52),(R Z4005 u53 53),(R u52 Z955 52),(R u52 Z955 52)⟩,Z1715,(R Z2377 u112 112)⟩,⟨⟨Z437,Z3601,Z437,Z437⟩,⟨(R u7 Z1124 7),(R Z4108 u53 53),(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1880,Z2551⟩,⟨⟨(R Z604 u5 5),Z3811,(R Z604 u5 5),(R Z604 u5 5)⟩,(R u27 Z1334 27),(R Z2059 u112 112),Z2787⟩,⟨⟨(R u32 Z755 32),(R Z3929 u53 53),(R u32 Z755 32),(R u32 Z755 32)⟩,Z1517,(R Z2222 u123 123),(R (R Z3103 u116 116) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z832 65),Z3955,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1550,(R Z2297 u61 61)⟩,⟨⟨(R u71 Z301 71),Z3437,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1003 u116 116),Z4030,(R Z1003 u116 116),(R Z1003 u116 116)⟩,Z1754,Z2408⟩,⟨⟨Z473,Z3656,Z473,Z473⟩,⟨(R u120 Z1193 120),Z4131,(R u120 Z1193 120),(R u120 Z1193 120)⟩,(R u6 Z1924 6),(R Z2620 u59 59)⟩,⟨⟨(R u6 Z647 6),Z3864,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1449,Z2112,(R u120 Z2837 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u120 Z3301 120),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z876,Z3973,Z876,Z876⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),(R Z2328 u125 125)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3510,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1057,Z4051,Z1057,Z1057⟩,Z1795,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R Z526 u91 91),Z3716,(R Z526 u91 91),(R Z526 u91 91)⟩,⟨(R u121 Z1252 121),Z4150,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u7 Z1967 7),(R u52 Z2661 52)⟩,⟨⟨Z686,Z3896,Z686,Z686⟩,Z1475,Z2161,(R u120 Z2893 120)⟩⟩,⟨⟨⟨Z161,Z3339,Z161,Z161⟩,⟨(R u27 Z913 27),Z3993,(R u27 Z913 27),(R u27 Z913 27)⟩,(R u65 Z1681 65),Z2346⟩,⟨⟨(R u65 Z405 65),Z3569,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1097 70),Z4083,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1838,(R u121 Z2523 121)⟩,⟨⟨Z574,Z3759,Z574,Z574⟩,Z1300,(R u71 Z2002 71),(R Z2752 u125 125)⟩,⟨⟨(R u71 Z726 71),Z3917,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u32 Z1492 32),(R Z2196 u59 59),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3388,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u52 Z970 52),Z4011,(R u52 Z970 52),(R u52 Z970 52)⟩,Z1722,Z2382⟩,⟨⟨Z446,Z3615,Z446,Z446⟩,⟨(R u7 Z1130 7),Z4113,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1886,Z2573⟩,⟨⟨Z612,Z3824,Z612,Z612⟩,(R (R (R u27 Z1345 27) u28 28) u59 59),(R u57 Z2072 57),(R u120 Z2792 120)⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z3935,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,(R Z1529 u96 96),Z2257,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3245,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z845,Z3959,Z845,Z845⟩,Z1576,(R Z2301 u61 61)⟩,⟨⟨(R u71 Z309 71),Z3445,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1034,Z4036,Z1034,Z1034⟩,Z1769,Z2422⟩,⟨⟨Z481,Z3670,Z481,Z481⟩,⟨Z1216,(R Z4135 u53 53),Z1216,Z1216⟩,(R u70 Z1940 70),(R (R Z2641 u116 116) u123 123)⟩,⟨⟨(R u6 Z653 6),Z3874,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1453 u61 61),(R (R Z2138 u44 44) u58 58),(R u120 Z2841 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3319,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z884,Z3977,Z884,Z884⟩,(R u1 Z1647 1),Z2332⟩,⟨⟨(R u1 Z370 1),Z3521,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1067 6),(R Z4055 u112 112),(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1799,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3722,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,⟨Z1269,Z4155,Z1269,Z1269⟩,(R u7 Z1974 7),Z2729⟩,⟨⟨(R u7 Z695 7),Z3901,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1479 u125 125),(R Z2167 u122 122),(R u120 Z2900 120)⟩⟩,⟨⟨⟨Z188,Z3353,Z188,Z188⟩,⟨Z928,Z3997,Z928,Z928⟩,Z1687,Z2360⟩,⟨⟨(R u65 Z412 65),Z3575,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u70 Z1103 70),Z4088,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1848 u116 116),(R u121 Z2531 121)⟩,⟨⟨Z578,Z3764,Z578,Z578⟩,Z1307,Z2011,(R (R Z2776 u53 53) u56 56)⟩,⟨⟨(R u71 Z732 71),Z3921,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u32 Z1497 32),Z2203,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3412,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z980,Z4015,Z980,Z980⟩,Z1730,Z2387⟩,⟨⟨Z451,Z3620,Z451,Z451⟩,⟨(R u71 Z1146 71),Z4117,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1895,(R (R Z2589 u116 116) u122 122)⟩,⟨⟨Z619,Z3835,Z619,Z619⟩,Z1415,(R u57 Z2080 57),Z2797⟩,⟨⟨(R u1 Z795 1),Z3939,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1534,Z2264,(R (R Z3184 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3258 u123 123) u125 125),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z856,(R Z3963 u112 112),Z856,Z856⟩,(R (R Z1585 u91 91) u96 96),Z2306⟩,⟨⟨(R u71 Z313 71),Z3488,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1041,(R Z4040 u112 112),Z1041,Z1041⟩,Z1777,(R Z2429 u112 112)⟩,⟨⟨Z496,Z3692,Z496,Z496⟩,⟨(R u57 Z1226 57),(R Z4140 u112 112),(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u70 Z1947 70),(R (R Z2645 u116 116) u123 123)⟩,⟨⟨(R u70 Z668 70),Z3879,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1457,(R (R Z2143 u44 44) u58 58),Z2846⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3324,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z894,Z3981,Z894,Z894⟩,(R u1 Z1656 1),Z2336⟩,⟨⟨(R u1 Z382 1),Z3546,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1074 6),Z4060,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R Z1821 u44 44),(R u57 Z2496 57)⟩,⟨⟨Z561,Z3737,Z561,Z561⟩,⟨(R (R Z1291 u28 28) u58 58),(R Z4160 u53 53),(R (R Z1291 u28 28) u58 58),(R (R Z1291 u28 28) u58 58)⟩,Z1979,Z2738⟩,⟨⟨(R u7 Z703 7),Z3905,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u32 Z1483 32),Z2183,(R u120 (R Z2907 u116 116) 120)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3375,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z949 u91 91),Z4001,(R Z949 u91 91),(R Z949 u91 91)⟩,Z1701,Z2365⟩,⟨⟨Z425,Z3591,Z425,Z425⟩,⟨(R u7 Z1116 7),Z4104,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1852,(R u52 Z2542 52)⟩,⟨⟨Z596,Z3776,Z596,Z596⟩,(R Z1318 u122 122),(R Z2034 u56 56),(R u120 Z2783 120)⟩,⟨⟨Z746,Z3925,Z746,Z746⟩,Z1512,(R Z2217 u123 123),(R (R (R Z3099 u116 116) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3422,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z988,Z4021,Z988,Z988⟩,Z1741,Z2392⟩,⟨⟨Z459,Z3635,Z459,Z459⟩,⟨(R u71 Z1153 71),Z4122,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1905,Z2594⟩,⟨⟨(R Z628 u69 69),Z3841,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1422 u91 91) u96 96),(R u121 Z2096 121),Z2824⟩,⟨⟨(R u1 Z806 1),Z3943,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u32 Z1538 32),(R Z2271 u112 112),Z3204⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3211,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z826 65),Z3948,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u32 Z1544 32),Z2280⟩,⟨⟨(R u7 Z296 7),Z3432,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z1000 u116 116),Z4026,(R Z1000 u116 116),(R Z1000 u116 116)⟩,Z1746,Z2399⟩,⟨⟨Z469,Z3647,Z469,Z469⟩,⟨(R u32 Z1168 32),(R Z4127 u53 53),(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R u6 Z1920 6),Z2606⟩,⟨⟨(R u6 Z641 6),Z3861,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1431,(R u121 Z2106 121),(R u120 Z2834 120)⟩⟩,⟨⟨⟨Z35,Z3291,Z35,Z35⟩,⟨Z872,Z3968,Z872,Z872⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),(R Z2325 u125 125)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3501,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1053 u69 69),Z4046,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1786,Z2437⟩,⟨⟨(R Z521 u91 91),Z3712,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨(R u57 Z1235 57),(R Z4146 u112 112),(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1958,(R u52 Z2655 52)⟩,⟨⟨(R u70 Z677 70),Z3885,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1466,Z2154,(R u120 Z2887 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3333,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u27 Z903 27),Z3988,(R u27 Z903 27),(R u27 Z903 27)⟩,(R u65 Z1675 65),Z2342⟩,⟨⟨(R u65 Z399 65),Z3564,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1091 70),Z4080,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1832,(R u121 Z2516 121)⟩,⟨⟨Z568,Z3756,Z568,Z568⟩,Z1296,(R u71 Z1997 71),(R Z2748 u125 125)⟩,⟨⟨(R u71 Z720 71),Z3912,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1488,(R (R Z2193 u44 44) u59 59),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3384,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z957,(R Z4006 u53 53),Z957,Z957⟩,Z1716,(R Z2378 u112 112)⟩,⟨⟨Z440,Z3602,Z440,Z440⟩,⟨(R u7 Z1126 7),Z4110,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1881,(R u52 Z2553 52)⟩,⟨⟨Z607,Z3816,Z607,Z607⟩,(R u27 Z1339 27),Z2064,Z2788⟩,⟨⟨(R u32 Z758 32),(R Z3930 u53 53),(R u32 Z758 32),(R u32 Z758 32)⟩,Z1525,Z2251,Z3158⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z835 65),Z3956,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u27 Z1552 27),Z2298⟩,⟨⟨(R u71 Z302 71),Z3439,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1004,Z4031,Z1004,Z1004⟩,Z1757,Z2419⟩,⟨⟨Z474,Z3661,Z474,Z474⟩,⟨(R u120 Z1196 120),(R Z4132 u112 112),(R u120 Z1196 120),(R u120 Z1196 120)⟩,(R u6 Z1925 6),Z2632⟩,⟨⟨(R u6 Z648 6),Z3866,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1450 u61 61),Z2117,(R u120 Z2838 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R Z3313 u96 96) u112 112),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z878,Z3974,Z878,Z878⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2329⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3512,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1060 6),Z4052,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1796,(R Z2457 u44 44)⟩,⟨⟨Z527,Z3718,Z527,Z527⟩,⟨(R u121 Z1260 121),Z4151,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u7 Z1968 7),(R u52 Z2662 52)⟩,⟨⟨(R u7 Z688 7),Z3897,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1476 u125 125),(R Z2164 u122 122),(R u120 Z2894 120)⟩⟩,⟨⟨⟨Z162,Z3341,Z162,Z162⟩,⟨(R u27 Z916 27),Z3994,(R u27 Z916 27),(R u27 Z916 27)⟩,(R u65 Z1682 65),Z2348⟩,⟨⟨(R u65 Z408 65),Z3570,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1099 70),Z4084,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1840,(R u121 Z2525 121)⟩,⟨⟨Z575,Z3760,Z575,Z575⟩,Z1301,(R u71 Z2003 71),Z2753⟩,⟨⟨(R u71 Z727 71),Z3918,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u32 Z1493 32),Z2197,(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3390,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z972 u28 28),Z4012,(R Z972 u28 28),(R Z972 u28 28)⟩,Z1724,Z2383⟩,⟨⟨Z447,Z3616,Z447,Z447⟩,⟨(R u71 Z1139 71),Z4114,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1889,Z2577⟩,⟨⟨Z613,Z3825,Z613,Z613⟩,(R (R (R u27 Z1346 27) u28 28) u59 59),(R u57 Z2074 57),(R u120 Z2793 120)⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z3936,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,(R Z1530 u96 96),Z2258,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3246,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z847,Z3960,Z847,Z847⟩,(R (R Z1581 u91 91) u96 96),(R Z2302 u61 61)⟩,⟨⟨(R u71 Z310 71),Z3446,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1035,Z4037,Z1035,Z1035⟩,Z1772,Z2424⟩,⟨⟨(R u27 Z484 27),Z3683,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨(R u57 (R u27 Z1220 27) 57),Z4137,(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,(R u70 Z1941 70),(R (R Z2642 u116 116) u123 123)⟩,⟨⟨(R u70 Z661 70),Z3875,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1454 u61 61),(R (R Z2140 u44 44) u58 58),Z2843⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3320,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z886,Z3978,Z886,Z886⟩,(R u1 Z1649 1),Z2333⟩,⟨⟨(R u1 Z373 1),Z3522,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1069 6),Z4056,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1800,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3724,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,⟨Z1274,Z4156,Z1274,Z1274⟩,(R u7 Z1976 7),Z2730⟩,⟨⟨(R u7 Z697 7),Z3902,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1480 u125 125),(R Z2168 u122 122),(R u120 Z2901 120)⟩⟩,⟨⟨⟨Z189,Z3355,Z189,Z189⟩,⟨Z931,Z3998,Z931,Z931⟩,Z1693,Z2361⟩,⟨⟨Z417,Z3578,Z417,Z417⟩,⟨Z1105,Z4089,Z1105,Z1105⟩,(R Z1849 u116 116),(R u121 Z2532 121)⟩,⟨⟨Z579,Z3767,Z579,Z579⟩,Z1309,Z2013,(R u120 Z2780 120)⟩,⟨⟨Z735,Z3922,Z735,Z735⟩,Z1499,Z2209,Z3052⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3413,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z982,Z4016,Z982,Z982⟩,Z1731,Z2388⟩,⟨⟨Z453,Z3623,Z453,Z453⟩,⟨(R u71 Z1148 71),(R Z4118 u53 53),(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1900 u69 69),(R (R Z2591 u116 116) u122 122)⟩,⟨⟨Z622,Z3837,Z622,Z622⟩,Z1416,(R u57 Z2081 57),Z2804⟩,⟨⟨(R u1 Z798 1),Z3940,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u32 (R u27 Z1535 27) 32),Z2265,Z3198⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z3259 u123 123) u125 125),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z860,(R Z3964 u112 112),Z860,Z860⟩,(R u32 Z1590 32),Z2307⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3489,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1043,Z4041,Z1043,Z1043⟩,Z1778,(R Z2430 u112 112)⟩,⟨⟨Z501,Z3696,Z501,Z501⟩,⟨(R u57 (R u27 Z1229 27) 57),(R Z4141 u112 112),(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,(R u70 Z1949 70),(R Z2646 u123 123)⟩,⟨⟨(R u70 Z670 70),Z3880,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1459,Z2144,Z2847⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3325,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z896,Z3982,Z896,Z896⟩,(R u1 Z1659 1),Z2337⟩,⟨⟨(R u1 Z383 1),Z3547,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1076 6),Z4061,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1826,(R u57 Z2497 57)⟩,⟨⟨Z562,Z3739,Z562,Z562⟩,⟨(R (R Z1292 u28 28) u58 58),(R Z4161 u53 53),(R (R Z1292 u28 28) u58 58),(R (R Z1292 u28 28) u58 58)⟩,(R u71 Z1988 71),Z2739⟩,⟨⟨(R u7 Z704 7),Z3906,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u32 Z1484 32),Z2185,(R u120 (R Z2908 u116 116) 120)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3376,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z950 u91 91),Z4002,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1704,Z2372⟩,⟨⟨Z431,Z3593,Z431,Z431⟩,⟨(R u7 Z1118 7),(R Z4105 u112 112),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1854,(R u52 Z2545 52)⟩,⟨⟨Z599,Z3778,Z599,Z599⟩,(R Z1319 u122 122),(R u120 Z2040 120),Z2784⟩,⟨⟨(R u32 Z749 32),Z3926,(R u32 Z749 32),(R u32 Z749 32)⟩,Z1513,(R Z2219 u123 123),(R (R (R Z3100 u116 116) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3424,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z989,Z4022,Z989,Z989⟩,Z1742,Z2393⟩,⟨⟨Z460,Z3637,Z460,Z460⟩,⟨(R u71 Z1155 71),Z4123,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u6 Z1909 6),(R u52 Z2595 52)⟩,⟨⟨(R Z631 u69 69),Z3854,(R Z631 u69 69),(R Z631 u69 69)⟩,(R (R Z1423 u91 91) u96 96),(R u121 Z2098 121),(R (R Z2828 u53 53) u56 56)⟩,⟨⟨(R u1 Z808 1),Z3944,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u32 (R u27 Z1539 27) 32),(R Z2272 u112 112),(R (R Z3205 u122 122) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3231,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z828 65),Z3951,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u27 Z1547 27),Z2283⟩,⟨⟨(R u7 Z297 7),Z3433,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z1001 u116 116),(R Z4027 u53 53),(R Z1001 u116 116),(R Z1001 u116 116)⟩,Z1748,Z2401⟩,⟨⟨Z471,Z3651,Z471,Z471⟩,⟨(R u32 Z1174 32),Z4129,(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R u6 Z1921 6),Z2607⟩,⟨⟨(R u6 Z642 6),Z3862,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1434,(R u121 Z2107 121),(R u120 Z2835 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u120 Z3292 120),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z873,(R Z3969 u53 53),Z873,Z873⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),(R Z2326 u125 125)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3505,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1054 u69 69),Z4047,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1789,Z2439⟩,⟨⟨(R Z524 u91 91),Z3713,(R Z524 u91 91),(R Z524 u91 91)⟩,⟨(R u121 Z1249 121),Z4147,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u7 Z1962 7),(R u52 Z2656 52)⟩,⟨⟨(R u70 Z679 70),Z3886,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1468,Z2156,(R u120 Z2888 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3335,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u27 Z907 27),Z3991,(R u27 Z907 27),(R u27 Z907 27)⟩,(R u65 Z1676 65),Z2343⟩,⟨⟨(R u65 Z402 65),Z3566,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1093 70),Z4081,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1834,(R u121 Z2519 121)⟩,⟨⟨Z569,Z3757,Z569,Z569⟩,Z1297,(R u71 Z1999 71),(R Z2750 u125 125)⟩,⟨⟨(R u71 Z721 71),Z3915,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1490,(R (R Z2194 u44 44) u59 59),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3385,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u52 Z958 52),Z4009,(R u52 Z958 52),(R u52 Z958 52)⟩,Z1718,(R Z2379 u112 112)⟩,⟨⟨Z442,Z3613,Z442,Z442⟩,⟨(R u7 Z1127 7),Z4111,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1883,(R u52 Z2554 52)⟩,⟨⟨Z609,Z3817,Z609,Z609⟩,(R (R u27 Z1343 27) u28 28),(R u57 Z2067 57),(R u120 Z2790 120)⟩,⟨⟨Z761,Z3933,Z761,Z761⟩,Z1526,Z2252,Z3178⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z3236 u59 59) u64 64),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z837 65),Z3957,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u27 Z1553 27),(R Z2299 u61 61)⟩,⟨⟨(R u71 Z303 71),Z3441,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R (R Z1027 u5 5) u53 53),Z4032,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1760,Z2420⟩,⟨⟨(R u27 Z477 27),Z3663,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R u120 Z1202 120),Z4133,(R u120 Z1202 120),(R u120 Z1202 120)⟩,(R u70 Z1935 70),Z2633⟩,⟨⟨(R u6 Z650 6),Z3868,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1451 u61 61),Z2124,(R u120 Z2839 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3317,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z880,Z3975,Z880,Z880⟩,Z1640,Z2330⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3517,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1063 6),Z4053,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1797,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z528,Z3719,Z528,Z528⟩,⟨(R u121 Z1261 121),Z4152,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u7 Z1971 7),(R u52 Z2663 52)⟩,⟨⟨(R u7 Z691 7),Z3898,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1477 u125 125),Z2165,(R u120 Z2895 120)⟩⟩,⟨⟨⟨Z164,Z3351,Z164,Z164⟩,⟨Z921,Z3995,Z921,Z921⟩,(R u65 Z1684 65),Z2351⟩,⟨⟨(R u65 Z409 65),Z3572,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u70 Z1100 70),(R Z4085 u53 53),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1843,(R u121 Z2528 121)⟩,⟨⟨Z576,Z3762,Z576,Z576⟩,Z1303,(R u71 Z2004 71),Z2770⟩,⟨⟨(R u71 Z729 71),Z3919,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u32 Z1494 32),Z2198,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3405,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z978,Z4013,Z978,Z978⟩,Z1725,Z2384⟩,⟨⟨Z448,Z3617,Z448,Z448⟩,⟨(R u71 Z1142 71),(R Z4115 u112 112),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1890,Z2586⟩,⟨⟨Z616,Z3830,Z616,Z616⟩,(R (R (R u27 Z1347 27) u28 28) u59 59),(R u57 Z2076 57),(R u120 Z2794 120)⟩,⟨⟨(R (R Z791 u96 96) u112 112),Z3937,(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,(R Z1531 u96 96),Z2259,(R (R Z3182 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3247,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z850,Z3961,Z850,Z850⟩,(R (R Z1582 u91 91) u96 96),Z2303⟩,⟨⟨(R u71 Z311 71),Z3469,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1037,Z4038,Z1037,Z1037⟩,Z1774,Z2425⟩,⟨⟨(R u27 Z490 27),Z3689,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨(R u57 Z1223 57),Z4138,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u70 Z1944 70),(R Z2643 u116 116)⟩,⟨⟨(R u70 Z664 70),Z3876,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1455,(R (R Z2141 u44 44) u58 58),Z2844⟩⟩,⟨⟨⟨Z88,Z3321,Z88,Z88⟩,⟨Z889,Z3979,Z889,Z889⟩,(R u1 Z1650 1),Z2334⟩,⟨⟨(R u1 Z376 1),Z3524,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1071 6),Z4057,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u52 Z1805 52),Z2488⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3733,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,⟨Z1275,Z4157,Z1275,Z1275⟩,(R u7 Z1977 7),Z2733⟩,⟨⟨(R u7 Z700 7),Z3903,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1481,(R Z2169 u122 122),(R u120 Z2905 120)⟩⟩,⟨⟨⟨Z190,Z3372,Z190,Z190⟩,⟨Z937,(R Z3999 u112 112),Z937,Z937⟩,Z1695,Z2362⟩,⟨⟨Z421,Z3579,Z421,Z421⟩,⟨Z1110,Z4102,Z1110,Z1110⟩,(R Z1850 u116 116),Z2537⟩,⟨⟨Z580,Z3773,Z580,Z580⟩,Z1312,Z2016,(R u120 Z2781 120)⟩,⟨⟨Z739,(R Z3923 u112 112),Z739,Z739⟩,Z1500,Z2211,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3415,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z983,Z4018,Z983,Z983⟩,Z1733,Z2389⟩,⟨⟨Z454,Z3632,Z454,Z454⟩,⟨(R u71 Z1150 71),Z4120,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1901 u69 69),(R Z2592 u122 122)⟩,⟨⟨Z625,Z3839,Z625,Z625⟩,Z1417,(R u57 Z2083 57),Z2806⟩,⟨⟨(R u1 Z802 1),Z3941,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u32 Z1536 32),Z2269,Z3199⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z3260 u123 123) u125 125),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z863,Z3965,Z863,Z863⟩,(R u32 Z1595 32),Z2311⟩,⟨⟨Z315,Z3491,Z315,Z315⟩,⟨Z1045,Z4042,Z1045,Z1045⟩,Z1780,(R Z2431 u112 112)⟩,⟨⟨Z504,Z3707,Z504,Z504⟩,⟨(R u57 (R u27 Z1231 27) 57),(R (R Z4142 u53 53) u112 112),(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,(R u70 Z1950 70),(R u52 Z2649 52)⟩,⟨⟨(R u70 Z673 70),Z3881,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1460,Z2145,Z2849⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3327,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z897,Z3983,Z897,Z897⟩,Z1661,Z2339⟩,⟨⟨(R u1 Z386 1),Z3548,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1077 6),Z4062,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1827,(R u57 Z2502 57)⟩,⟨⟨Z563,Z3743,Z563,Z563⟩,⟨(R (R Z1293 u28 28) u58 58),Z4165,(R (R Z1293 u28 28) u58 58),(R (R Z1293 u28 28) u58 58)⟩,(R u71 Z1991 71),Z2742⟩,⟨⟨(R u7 Z706 7),Z3907,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u32 Z1485 32),Z2188,(R u120 Z2909 120)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3378,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z951,Z4003,Z951,Z951⟩,Z1707,Z2374⟩,⟨⟨Z433,Z3596,Z433,Z433⟩,⟨(R u7 Z1120 7),Z4106,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1857,Z2547⟩,⟨⟨(R Z601 u5 5),Z3780,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1320 u122 122),(R u120 Z2043 120),Z2785⟩,⟨⟨(R u32 Z751 32),Z3927,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1514,(R Z2220 u123 123),(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3425,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z991,Z4023,Z991,Z991⟩,Z1743,Z2394⟩,⟨⟨Z463,Z3641,Z463,Z463⟩,⟨(R u71 Z1156 71),(R Z4124 u112 112),(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u6 Z1912 6),(R u52 Z2600 52)⟩,⟨⟨Z633,Z3858,Z633,Z633⟩,(R (R Z1424 u91 91) u96 96),(R u121 Z2100 121),(R (R Z2829 u53 53) u56 56)⟩,⟨⟨(R u1 Z811 1),Z3945,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u32 (R u27 Z1540 27) 32),(R Z2274 u112 112),(R (R Z3206 u122 122) u125 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2454613 ok2454613)
