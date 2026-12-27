import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s2471401 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 17249018097) (lf 286725) (lf 286725)) (node (lf 95119098552483) (lf 14227783764) (lf 95119098552483) (lf 95119098552483)) (lf 4765294659) (lf 6376087631)) (node (node (lf 647215) (lf 3178821) (lf 647215) (lf 647215)) (lf 8560118009301034123400) (lf 44535120437257) (lf 16040927463)) (node (node (lf 47830836387863) (lf 16644087928) (lf 47830836387863) (lf 47830836387863)) (lf 11216124826914660876304) (lf 5302214727) (lf 132507057823917)) (node (node (lf 4093878293) (lf 16912449553) (lf 4093878293) (lf 4093878293)) (lf 101716973658265) (lf 47834326425623) (lf 9445818464107210014928))) (node (node (node (lf 1089541) (lf 3260685) (lf 1089541) (lf 1089541)) (node (lf 2751782947) (lf 17046683734) (lf 2751782947) (lf 2751782947)) (lf 46734412128323) (lf 140202699612367)) (node (node (lf 663569) (lf 3277149) (lf 663569) (lf 663569)) (lf 837765199746654370) (lf 128106595131529) (lf 136904835915945)) (node (node (lf 252219172996694036) (lf 13422362631) (lf 252219172996694036) (lf 252219172996694036)) (lf 483379) (lf 8781650092566125297862) (lf 69826572574767)) (node (node (lf 4228112411) (lf 138548666662936) (lf 4228112411) (lf 4228112411)) (lf 279255615845777434) (lf 51133398278171) (lf 17249018073))) (node (node (node (lf 1368199) (lf 3162395) (lf 1368199) (lf 1368199)) (node (lf 1035923583015338118) (lf 136354877866086) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 117111747322053) (lf 6913040483)) (node (node (lf 10403094675) (lf 3219847) (lf 10403094675) (lf 10403094675)) (lf 11611234469) (lf 120410416439491) (lf 9150666052579047833768)) (node (node (lf 7969822190145161576596) (lf 16643981319) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 270246767524872212) (lf 1080978823360118928) (lf 131407411994831)) (node (node (lf 1318945) (lf 109963242962996) (lf 1318945) (lf 1318945)) (lf 11658900734477227950108) (lf 1810525) (lf 141304224653533))) (node (node (node (lf 1286289) (lf 3309863) (lf 1286289) (lf 1286289)) (lf 128104984289447) (lf 56630687883331) (lf 130307766132901)) (node (node (lf 99516071190675) (lf 13422862408) (lf 99516071190675) (lf 99516071190675)) (lf 11879702699) (lf 14027432139) (lf 68727060930605)) (node (node (lf 120409073885339) (lf 14227767313) (lf 120409073885339) (lf 120409073885339)) (lf 34088618868758) (lf 51132995510293) (lf 62129789599792)) (node (node (lf 11208532131) (lf 126456320278586) (lf 11208532131) (lf 11208532131)) (lf 140200551866543) (lf 68725718556701) (lf 17249067199)))) (node (node (node (node (lf 548883) (lf 3195139) (lf 548883) (lf 548883)) (node (lf 125905692565667) (lf 15705210964) (lf 125905692565667) (lf 125905692565667)) (lf 5033746499) (lf 8523604055)) (node (node (lf 1695889) (lf 3162439) (lf 1695889) (lf 1695889)) (lf 1342097980676988962) (lf 43985364615176) (lf 16040911015)) (node (node (lf 84023517438318590189256710) (lf 17046741118) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 11879702697) (lf 7449731143) (lf 139104127590573)) (node (node (lf 10537361557) (lf 92369177608216) (lf 10537361557) (lf 10537361557)) (lf 16711622825) (lf 47834259308566) (lf 9445818464106941382832))) (node (node (node (lf 565253) (lf 3211535) (lf 565253) (lf 565253)) (node (lf 6912548903) (lf 131956025983066) (lf 6912548903) (lf 6912548903)) (lf 55530505183301) (lf 139652943790238)) (node (node (lf 1712273) (lf 3309923) (lf 1712273) (lf 1712273)) (lf 1053944579064422562) (lf 8560226109437932765320) (lf 132506789388457)) (node (node (lf 88520954929301) (lf 704519) (lf 88520954929301) (lf 88520954929301)) (lf 3959840787) (lf 62127843434569) (lf 13503584177088541343790)) (node (node (lf 6375858207) (lf 109962437656616) (lf 6375858207) (lf 6375858207)) (lf 104466155389082) (lf 423388948615217178) (lf 16711884985))) (node (node (node (lf 79790579942186610048679940) (lf 3178785) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 26940786647049) (lf 16644915320) (lf 26940786647049) (lf 26940786647049)) (lf 7822338331541218279556) (lf 6913024035)) (node (node (lf 29138736029715) (lf 1187845) (lf 29138736029715) (lf 29138736029715)) (lf 15906218149) (lf 981897982156300482) (lf 130307900137643)) (node (node (lf 1269787) (lf 17046683655) (lf 1269787) (lf 1269787)) (lf 101167217803412) (lf 6107603027) (lf 9372026984762366017742)) (node (node (lf 10625473221738958618640) (lf 125356405981236) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 4228341791) (lf 6241869853) (lf 16980476124))) (node (node (node (lf 1417349) (lf 3309867) (lf 1417349) (lf 1417349)) (lf 101716705222821) (lf 98531217821735768159698950) (lf 129757943210148)) (node (node (lf 117110136283283) (lf 1089622) (lf 117110136283283) (lf 117110136283283)) (lf 11745452199) (lf 14027432133) (lf 13429788191944442740780)) (node (node (lf 120409073868947) (lf 14630469649) (lf 120409073868947) (lf 120409073868947)) (lf 3825639449) (lf 50583239688212) (lf 132507192107185)) (node (node (lf 1351717) (lf 138550948364346) (lf 1351717) (lf 1351717)) (lf 17248542905) (lf 121510733455517) (lf 17114718431)))) (node (node (node (node (lf 1597573) (lf 3326211) (lf 1597573) (lf 1597573)) (node (lf 125906229469349) (lf 139652204838996) (lf 125906229469349) (lf 125906229469349)) (lf 6644392003) (lf 52232909938767)) (node (node (lf 1433759) (lf 3162443) (lf 1433759) (lf 1433759)) (lf 129204361732267) (lf 119311039013063) (lf 132506789404901)) (node (node (lf 86871553228934) (lf 1187975) (lf 86871553228934) (lf 86871553228934)) (lf 132503030833321) (lf 14966989007) (lf 9298240007368015970476)) (node (node (lf 14832345237) (lf 116558433779736) (lf 14832345237) (lf 14832345237)) (lf 1531963) (lf 136903762026649) (lf 679987))) (node (node (node (lf 1613957) (lf 3326223) (lf 1613957) (lf 1613957)) (node (lf 88859811084653856798556166) (lf 126459138850916) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 97926681079912863791333380) (lf 6376005665)) (node (node (lf 3422724115) (lf 3162479) (lf 3422724115) (lf 3422724115)) (lf 7315234859) (lf 1663051) (lf 136905372803273)) (node (node (lf 88520954912905) (lf 15301640199) (lf 88520954912905) (lf 88520954912905)) (lf 29140480991253) (lf 7583965261) (lf 132507192090831)) (node (node (lf 14966595743) (lf 125355600674856) (lf 14966595743) (lf 14966595743)) (lf 33539064504349) (lf 122610379350171) (lf 1153058409375531192))) (node (node (node (lf 6198790635083801870468) (lf 3293473) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 252227970163589128) (lf 138554572243056) (lf 252227970163589128) (lf 252227970163589128)) (lf 8412670172896167501956) (lf 59930162520101)) (node (node (lf 29139004497941) (lf 10201636888) (lf 29139004497941) (lf 29139004497941)) (lf 4228259887) (lf 5167996997) (lf 1071986469458493610)) (node (node (lf 10404224882845128286226) (lf 11274616849) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 4228325399) (lf 5839151171) (lf 9372026984762097385646)) (node (node (lf 725166411895472272) (lf 136351522422836) (lf 725166411895472272) (lf 725166411895472272)) (lf 8523341871) (lf 68725718605901) (lf 8523726942))) (node (node (node (lf 1679533) (lf 3178813) (lf 1679533) (lf 1679533)) (lf 128105521160357) (lf 127007486173379) (lf 1892455)) (node (node (lf 117110136348821) (lf 15301910628) (lf 117110136348821) (lf 117110136348821)) (lf 16040452263) (lf 15906480325) (lf 132507057873069)) (node (node (lf 1286173) (lf 15435874321) (lf 1286173) (lf 1286173)) (lf 8120639513) (lf 121510330671253) (lf 132507191877809)) (node (node (lf 55528357404707) (lf 119860189937736) (lf 55528357404707) (lf 55528357404707)) (lf 17248428193) (lf 139103053717661) (lf 1153061708313116862)))) (node (node (node (node (lf 1335443) (lf 3227913) (lf 1335443) (lf 1335443)) (node (lf 8412526037914533249156) (lf 1917014) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 111063963566275) (lf 69825364451359)) (node (node (lf 1187857) (lf 3178833) (lf 1187857) (lf 1187857)) (lf 102816082649251) (lf 119311039013061) (lf 136905372803303)) (node (node (lf 18143619768329) (lf 12080021511) (lf 18143619768329) (lf 18143619768329)) (lf 434227) (lf 16040714443) (lf 69826572574823)) (node (node (lf 2214846487) (lf 126454038577176) (lf 2214846487) (lf 2214846487)) (lf 33539064487963) (lf 136354006204568) (lf 2089191))) (node (node (node (lf 319495) (lf 3277077) (lf 319495) (lf 319495)) (node (lf 127005338427555) (lf 138553766936676) (lf 127005338427555) (lf 127005338427555)) (lf 125907571876035) (lf 6308986912)) (node (node (lf 5570224147) (lf 3309935) (lf 5570224147) (lf 5570224147)) (lf 4094009381) (lf 129206509478091) (lf 9150666052579048063176)) (node (node (lf 119309428007061) (lf 1916935) (lf 119309428007061) (lf 119309428007061)) (lf 270246767524986916) (lf 132505178595533) (lf 132507192058031)) (node (node (lf 12819095703) (lf 136350717116456) (lf 12819095703) (lf 12819095703)) (lf 68723570810925) (lf 122060556427418) (lf 8389492796))) (node (node (node (lf 368669) (lf 3227941) (lf 368669) (lf 368669)) (node (lf 92919941079177) (lf 139654889193596) (lf 92919941079177) (lf 92919941079177)) (lf 47834058006599) (lf 59380406698020)) (node (node (lf 83417800140907063963435012) (lf 12080685108) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 4228243495) (lf 7315529805) (lf 68727060930661)) (node (node (lf 102815008792731) (lf 12482723857) (lf 102815008792731) (lf 102815008792731)) (lf 4228177943) (lf 1744981) (lf 62129856946225)) (node (node (lf 6644080675) (lf 116560715481146) (lf 6644080675) (lf 6644080675)) (lf 12819325087) (lf 6241820701) (lf 69826371108926))) (node (node (node (lf 385031) (lf 3211583) (lf 385031) (lf 385031)) (lf 6789194545579406164104) (lf 1035941177349128326) (lf 60480052543558)) (node (node (lf 1237015) (lf 1917061) (lf 1237015) (lf 1237015)) (lf 62125695688745) (lf 5436465227) (lf 139104127639757)) (node (node (lf 6241361947) (lf 16107044881) (lf 6241361947) (lf 6241361947)) (lf 66524279021593) (lf 120960574849172) (lf 141303419347121)) (node (node (lf 55528894308389) (lf 131954818023496) (lf 55528894308389) (lf 55528894308389)) (lf 140750240481440) (lf 1135028616763637916) (lf 17249067249))))) (node (node (node (node (node (lf 155655) (lf 1157564759124410608) (lf 155655) (lf 155655)) (node (lf 99517145063587) (lf 119860995244116) (lf 99517145063587) (lf 99517145063587)) (lf 5033730115) (lf 8523604059)) (node (node (lf 9961593105864873607174) (lf 3195205) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 8560118009301034107016) (lf 43985364631620) (lf 15638257831)) (node (node (lf 5838675991) (lf 16912449541) (lf 5838675991) (lf 5838675991)) (lf 97318524526761) (lf 6375989323) (lf 139104396091597)) (node (node (lf 6241361941) (lf 16912621692) (lf 6241361941) (lf 6241361941)) (lf 136901614280873) (lf 52232641372183) (lf 9445818464107210014896))) (node (node (node (lf 73733) (lf 3293453) (lf 73733) (lf 73733)) (node (lf 56627600613411) (lf 125358956118106) (lf 56627600613411) (lf 56627600613411)) (lf 55530505150531) (lf 140202699612319)) (node (node (lf 1187977) (lf 3162463) (lf 1187977) (lf 1187977)) (lf 1053937981860438178) (lf 128107668971721) (lf 128108608430249)) (node (node (lf 252215324504653832) (lf 13422878792) (lf 252215324504653832) (lf 252215324504653832)) (lf 417827) (lf 1712209) (lf 69826438291535)) (node (node (lf 6375596059) (lf 139648178307096) (lf 6375596059) (lf 6375596059)) (lf 105015911211163) (lf 423388948615282762) (lf 17249018041))) (node (node (node (lf 1630343) (lf 3195163) (lf 1630343) (lf 1630343)) (node (lf 1384489) (lf 138553901154406) (lf 1384489) (lf 1384489)) (lf 125907840344261) (lf 6778806339)) (node (node (lf 10403111059) (lf 1105925) (lf 10403111059) (lf 10403111059)) (lf 15906218155) (lf 129206509461699) (lf 9150666052578913616040)) (node (node (lf 7969822186296669536392) (lf 16644104312) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 101716973625493) (lf 1080978823360086160) (lf 131407411994799)) (node (node (lf 2214846493) (lf 116560312827956) (lf 2214846493) (lf 2214846493)) (lf 11658900734477227884572) (lf 6241869909) (lf 140754468831452))) (node (node (node (lf 1417361) (lf 3162411) (lf 1417361) (lf 1417361)) (lf 101716168335497) (lf 56630687948871) (lf 128108474179749)) (node (node (lf 117108257235091) (lf 14227767301) (lf 117108257235091) (lf 117108257235091)) (lf 11879702695) (lf 13758980293) (lf 68726792429645)) (node (node (lf 102815008776339) (lf 14228267092) (lf 102815008776339) (lf 102815008776339)) (lf 34088216215574) (lf 50583239802948) (lf 62129655382064)) (node (node (lf 11476967587) (lf 15704997946) (lf 11476967587) (lf 11476967587)) (lf 140200551866527) (lf 105181121517887267174711324) (lf 141304358887647)))) (node (node (node (node (lf 9518817198302440767492) (lf 3219847) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125906229436579) (lf 131955623329876) (lf 125906229436579) (lf 125906229436579)) (lf 5570617411) (lf 6376054815)) (node (node (lf 1302663) (lf 3211591) (lf 1302663) (lf 1302663)) (lf 1342104577880981547) (lf 114912455614661) (lf 131407143297191)) (node (node (lf 87421443301523) (lf 139271) (lf 87421443301523) (lf 87421443301523)) (lf 132503030849705) (lf 7449862223) (lf 9298240007368016167116)) (node (node (lf 14832345243) (lf 98966247473176) (lf 14832345243) (lf 14832345243)) (lf 16711622809) (lf 51682885550102) (lf 9445818463007429755056))) (node (node (node (lf 1122437) (lf 3244303) (lf 1122437) (lf 1122437)) (node (lf 56628003266595) (lf 136354072559706) (lf 56628003266595) (lf 56628003266595)) (lf 55531042054213) (lf 139652943691934)) (node (node (lf 1204243) (lf 3178861) (lf 1204243) (lf 1204243)) (lf 1417261) (lf 8560262138234951729288) (lf 136904835899593)) (node (node (lf 119307280507029) (lf 1106006) (lf 119307280507029) (lf 119307280507029)) (lf 1482805) (lf 7583965263) (lf 13503584176538181550126)) (node (node (lf 10805829787) (lf 116559507521576) (lf 10805829787) (lf 10805829787)) (lf 12550750362) (lf 414381199000682522) (lf 141303956185305))) (node (node (node (lf 79791760533807327459983364) (lf 3211553) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 2066251531580122365960) (lf 16913350780) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 8412634141899923931268) (lf 13060754226330580041762)) (node (node (lf 46730922074131) (lf 1089553) (lf 46730922074131) (lf 46730922074131)) (lf 1062946280693907620) (lf 1053955576194228418) (lf 131407411765419)) (node (node (lf 32437539397651) (lf 17046757502) (lf 32437539397651) (lf 32437539397651)) (lf 12148048020) (lf 5704933443) (lf 9372026984762366017710)) (node (node (lf 10805829789) (lf 126455917625396) (lf 10805829789) (lf 10805829789)) (lf 8523341883) (lf 51133398294605) (lf 140754468831452))) (node (node (node (lf 1679493) (lf 3178801) (lf 1679493) (lf 1679493)) (lf 97318121808009) (lf 113812943986883) (lf 127558718357668)) (node (node (lf 99516339658901) (lf 14630469637) (lf 99516339658901) (lf 99516339658901)) (lf 12819226795) (lf 14832771277) (lf 132507057873125)) (node (node (lf 837756402579759250) (lf 14630920282) (lf 837756402579759250) (lf 837756402579759250)) (lf 8120639541) (lf 121510599237829) (lf 141303419363561)) (node (node (lf 29139809902627) (lf 139650460008506) (lf 29139809902627) (lf 29139809902627)) (lf 12819243169) (lf 139103053766861) (lf 17114718399)))) (node (node (node (node (lf 1204359) (lf 3350935) (lf 1204359) (lf 1204359)) (node (lf 125906229502117) (lf 14630469718) (lf 125906229502117) (lf 125906229502117)) (lf 13356277955) (lf 69825364451415)) (node (node (lf 1695903) (lf 3195211) (lf 1695903) (lf 1695903)) (lf 102815948431523) (lf 128107132035271) (lf 136904835916005)) (node (node (lf 1253401) (lf 10201653272) (lf 1253401) (lf 1253401)) (lf 16174686381) (lf 16040730831) (lf 9298226494919463764140)) (node (node (lf 990879889489084564) (lf 10201251864) (lf 990879889489084564) (lf 990879889489084564)) (lf 34638710399027) (lf 136903761928345) (lf 6577340466))) (node (node (node (lf 1105927) (lf 3178773) (lf 1105927) (lf 1105927)) (node (lf 96218610196643) (lf 15705342052) (lf 96218610196643) (lf 96218610196643)) (lf 97926681115943859833552900) (lf 6241787937)) (node (node (lf 5570207763) (lf 3211631) (lf 5570207763) (lf 5570207763)) (lf 3288703013) (lf 1486230763086635074) (lf 136905372803241)) (node (node (lf 101715631349909) (lf 15301927012) (lf 101715631349909) (lf 101715631349909)) (lf 33538930286629) (lf 7583965257) (lf 132507192090799)) (node (node (lf 10671579287) (lf 126455112319016) (lf 10671579287) (lf 10671579287)) (lf 68723570860085) (lf 121510733373595) (lf 2072701))) (node (node (node (lf 7379382255801213173892) (lf 3326241) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 252227970163572744) (lf 139654083887216) (lf 252227970163572744) (lf 252227970163572744)) (lf 1630279) (lf 55531981545509)) (node (node (lf 46731190542357) (lf 11274616837) (lf 46731190542357) (lf 46731190542357)) (lf 7449485359) (lf 7315497035) (lf 129758144315562)) (node (node (lf 10404368998033204142098) (lf 11275477032) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 4228276263) (lf 5839151123) (lf 9372022478413690945710)) (node (node (lf 1335331) (lf 138550545711156) (lf 1335331) (lf 1335331)) (lf 8523341855) (lf 68725718605853) (lf 8523726910))) (node (node (node (lf 918828892453732484) (lf 3244349) (lf 918828892453732484) (lf 918828892453732484)) (lf 128104447385737) (lf 927851487757353094) (lf 61029808365639)) (node (node (lf 6641530511650192507012) (lf 15435874309) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 16040583343) (lf 15906611405) (lf 139104127639781)) (node (node (lf 2214830107) (lf 15436226662) (lf 2214830107) (lf 2214830107)) (lf 31339638497305) (lf 120960776315076) (lf 141303419347177)) (node (node (lf 55528894275619) (lf 125357748158536) (lf 55528894275619) (lf 55528894275619)) (lf 104465954111648) (lf 1135028616763703500) (lf 141304359002353)))) (node (node (node (node (lf 1597587) (lf 3178765) (lf 1597587) (lf 1597587)) (node (lf 8412526040113556504708) (lf 16107044950) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1613893) (lf 69825364418639)) (node (node (lf 139273) (lf 3211601) (lf 139273) (lf 139273)) (lf 129204361715875) (lf 128107132035269) (lf 132506789404873)) (node (node (lf 18143619751945) (lf 12080701492) (lf 18143619751945) (lf 18143619751945)) (lf 3959857203) (lf 14966972615) (lf 62129856897103)) (node (node (lf 4228128799) (lf 15704719384) (lf 4228128799) (lf 4228128799)) (lf 279256166205636650) (lf 136354006106264) (lf 17047683302))) (node (node (node (lf 581639) (lf 3162391) (lf 581639) (lf 581639)) (node (lf 783718705347707014) (lf 139653278580836) (lf 783718705347707014) (lf 783718705347707014)) (lf 117111747289283) (lf 51683221176352)) (node (node (lf 5570256915) (lf 3342703) (lf 5570256915) (lf 5570256915)) (lf 7315234853) (lf 120410282221763) (lf 9150666052579048063144)) (node (node (lf 119309428072601) (lf 1917063) (lf 119309428072601) (lf 119309428072601)) (lf 270246767524986900) (lf 132505178595529) (lf 140203907735759)) (node (node (lf 14966579351) (lf 138549740404776) (lf 14966579351) (lf 14966579351)) (lf 68723570810909) (lf 999920078253801626) (lf 8389361724))) (node (node (node (lf 630813) (lf 3309861) (lf 630813) (lf 630813)) (lf 128104447402149) (lf 56630151028807) (lf 55531914428452)) (node (node (lf 83418980732527781374738436) (lf 12482723845) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 7449468967) (lf 6241755205) (lf 62129722662989)) (node (node (lf 120407194837147) (lf 12483436602) (lf 120407194837147) (lf 120407194837147)) (lf 34088618967078) (lf 51132995625029) (lf 62129856716849)) (node (node (lf 2886000675) (lf 12482953274) (lf 2886000675) (lf 2886000675)) (lf 17114325179) (lf 8389369933) (lf 69826371108926))) (node (node (node (lf 647175) (lf 3277119) (lf 647175) (lf 647175)) (lf 8560118009301034123428) (lf 1646665) (lf 60480052543526)) (node (node (lf 1677910035) (lf 16107044869) (lf 1677910035) (lf 1677910035)) (lf 62125695672361) (lf 5436465223) (lf 139104127639725)) (node (node (lf 2214830101) (lf 16107315312) (lf 2214830101) (lf 2214830101)) (lf 12416622761) (lf 990910679573102740) (lf 141303419314385)) (node (node (lf 55528894341157) (lf 136352864600136) (lf 55528894341157) (lf 55528894341157)) (lf 1153025970560958624) (lf 1135028616360984732) (lf 141304224751857))))) (node (node (node (node (node (lf 286727) (lf 3162371) (lf 286727) (lf 286727)) (node (lf 125905424130211) (lf 125358553464916) (lf 125905424130211) (lf 125905424130211)) (lf 5570601027) (lf 6376087583)) (node (node (lf 1302673) (lf 3227973) (lf 1302673) (lf 1302673)) (lf 1400875) (lf 40136872591368) (lf 128108608413863)) (node (node (lf 5838659603) (lf 16912523388) (lf 5838659603) (lf 5838659603)) (lf 11879702701) (lf 7449731147) (lf 139104396091565)) (node (node (lf 6241624093) (lf 17046683665) (lf 6241624093) (lf 6241624093)) (lf 136901614280857) (lf 51682885648454) (lf 8892402629997261095088))) (node (node (node (lf 172037) (lf 3326221) (lf 172037) (lf 172037)) (node (lf 3154452519) (lf 126458467762266) (lf 3154452519) (lf 3154452519)) (lf 55531042021443) (lf 139652943790286)) (node (node (lf 1319057) (lf 3318163) (lf 1319057) (lf 1319057)) (lf 1053944579064430763) (lf 8560262142083443769540) (lf 136905372803301)) (node (node (lf 252219172996694024) (lf 14227767303) (lf 252219172996694024) (lf 252219172996694024)) (lf 417811) (lf 5436465229) (lf 69826438291503)) (node (node (lf 4228112407) (lf 98967321215016) (lf 4228112407) (lf 4228112407)) (lf 12752216234) (lf 3468402267056396386330) (lf 16712016089))) (node (node (node (lf 1122313) (lf 3244315) (lf 1122313) (lf 1122313)) (node (lf 26940786663461) (lf 139653412798566) (lf 26940786663461) (lf 26940786663461)) (lf 125908377215173) (lf 6778806307)) (node (node (lf 84672462880915) (lf 1089543) (lf 84672462880915) (lf 84672462880915)) (lf 11879686309) (lf 129207314800843) (lf 131407546245323)) (node (node (lf 7969822190145161576584) (lf 16912449543) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12349513892) (lf 1080978823225868432) (lf 140203773485263)) (node (node (lf 2214846489) (lf 12080300084) (lf 2214846489) (lf 2214846489)) (lf 1564735) (lf 6241869901) (lf 17181941996))) (node (node (node (lf 1679505) (lf 3195179) (lf 1679505) (lf 1679505)) (lf 128105521160359) (lf 98530627489893313900199942) (lf 130307497435301)) (node (node (lf 99516339626131) (lf 14228168788) (lf 99516339626131) (lf 99516339626131)) (lf 12819243183) (lf 14832738507) (lf 68726792429613)) (node (node (lf 120407194820755) (lf 704529) (lf 120407194820755) (lf 120407194820755)) (lf 1515577) (lf 50583239802900) (lf 132507192107241)) (node (node (lf 11476983971) (lf 131953878499386) (lf 11476983971) (lf 11476983971)) (lf 1144019321196232862) (lf 121510733455565) (lf 141304358887615)))) (node (node (node (node (lf 1204357) (lf 3227907) (lf 1204357) (lf 1204357)) (node (lf 99517413531813) (lf 136353669906516) (lf 99517413531813) (lf 99517413531813)) (lf 6644359235) (lf 8523604047)) (node (node (lf 1433735) (lf 3227975) (lf 1433735) (lf 1433735)) (lf 96218878664867) (lf 119310502125765) (lf 15503777959)) (node (node (lf 83573018345606) (lf 1187847) (lf 83573018345606) (lf 83573018345606)) (lf 16174686383) (lf 14027448523) (lf 9298240007368016167084)) (node (node (lf 10805813397) (lf 102264782405656) (lf 10805813397) (lf 10805813397)) (lf 136901614182553) (lf 136903762026697) (lf 811091))) (node (node (node (lf 1220741) (lf 3260687) (lf 1220741) (lf 1220741)) (node (lf 6912532515) (lf 138553095848026) (lf 6912532515) (lf 6912532515)) (lf 55531042086981) (lf 6376104017)) (node (node (lf 1543675923) (lf 3309933) (lf 1543675923) (lf 1543675923)) (lf 3020251173) (lf 8560262142083443769480) (lf 136904835899561)) (node (node (lf 119307280507017) (lf 14630469639) (lf 119307280507017) (lf 119307280507017)) (lf 33538661834789) (lf 5436448841) (lf 132507192090855)) (node (node (lf 10805829783) (lf 11274993704) (lf 10805829783) (lf 10805829783)) (lf 104466155389082) (lf 423388398255423514) (lf 141303956185273))) (node (node (node (lf 79791760605864921497911300) (lf 3244321) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 252227970163589156) (lf 17047568510) (lf 252227970163589156) (lf 252227970163589156)) (lf 8412670170696942895236) (lf 1876069)) (node (node (lf 29139004465171) (lf 1187973) (lf 29139004465171) (lf 29139004465171)) (lf 1433647) (lf 1053962173398221003) (lf 130857723322570)) (node (node (lf 50031738724379) (lf 10200743953) (lf 50031738724379) (lf 50031738724379)) (lf 101167217803412) (lf 5704933395) (lf 8855513644349823500462)) (node (node (lf 10805829785) (lf 15704948788) (lf 10805829785) (lf 10805829785)) (lf 69823216705583) (lf 68725718605909) (lf 2089087))) (node (node (node (lf 1417373) (lf 3211569) (lf 1417373) (lf 1417373)) (lf 128104984289445) (lf 127007083520195) (lf 129757741613220)) (node (node (lf 117108525703317) (lf 14630821978) (lf 117108525703317) (lf 117108525703317)) (lf 16040452267) (lf 15906513101) (lf 139104396091627)) (node (node (lf 981871590655615122) (lf 15301640209) (lf 981871590655615122) (lf 981871590655615122)) (lf 3825541145) (lf 121510599237781) (lf 132507192074417)) (node (node (lf 55528088969251) (lf 116561655005256) (lf 55528088969251) (lf 55528088969251)) (lf 17248542897) (lf 139103053766813) (lf 17114587327)))) (node (node (node (node (lf 1335431) (lf 3178761) (lf 1335431) (lf 1335431)) (node (lf 6641602578041397330052) (lf 15301640278) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 13624713411) (lf 52232909938719)) (node (node (lf 1695919) (lf 3244363) (lf 1695919) (lf 1695919)) (lf 129204227498147) (lf 114912455614601) (lf 128108608659657)) (node (node (lf 18143619768341) (lf 11274616839) (lf 18143619768341) (lf 18143619768341)) (lf 16174686377) (lf 13893198023) (lf 9298240007367613317292)) (node (node (lf 1302559) (lf 119856968712216) (lf 1302559) (lf 1302559)) (lf 34638710399019) (lf 136354006204616) (lf 2089209))) (node (node (node (lf 73735) (lf 3195157) (lf 73735) (lf 73735)) (node (lf 127004935774371) (lf 131956697071716) (lf 127004935774371) (lf 127004935774371)) (lf 112713432342723) (lf 6308986960)) (node (node (lf 1812127763) (lf 3244399) (lf 1812127763) (lf 1812127763)) (lf 4094042157) (lf 113813212455107) (lf 132506789159081)) (node (node (lf 119307817394325) (lf 15435874311) (lf 119307817394325) (lf 119307817394325)) (lf 33538930286613) (lf 101553901283135817486237712) (lf 140203907735783)) (node (node (lf 12819095707) (lf 15704850472) (lf 12819095707) (lf 12819095707)) (lf 68723570860077) (lf 122610245001371) (lf 68726792364093))) (node (node (node (lf 7379454313395251101828) (lf 3178789) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 97318121824421) (lf 138555109113976) (lf 97318121824421) (lf 97318121824421)) (lf 47833655337027) (lf 59930162274341)) (node (node (lf 46732801155093) (lf 11275378728) (lf 46732801155093) (lf 46732801155093)) (lf 4228243499) (lf 5436448837) (lf 130857655943338)) (node (node (lf 10404369013426501156891) (lf 12080021521) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 4228276247) (lf 6107586627) (lf 1974385)) (node (node (lf 2617548835) (lf 139650057355316) (lf 2617548835) (lf 2617548835)) (lf 11732696719070832476190) (lf 6241820749) (lf 8523595838))) (node (node (node (lf 647185) (lf 3277117) (lf 647185) (lf 647185)) (lf 128105521225897) (lf 1035937878814244998) (lf 56631493189671)) (node (node (lf 7822122132367603810436) (lf 15436128358) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 8781505959783715651750) (lf 8707854109071898132676) (lf 130307900350669)) (node (node (lf 1946378261) (lf 1916945) (lf 1946378261) (lf 1946378261)) (lf 66524279119913) (lf 120960776315028) (lf 132507057856689)) (node (node (lf 29140078370853) (lf 126457259802696) (lf 29140078370853) (lf 29140078370853)) (lf 140750240546992) (lf 995415378645057692) (lf 17249067261)))) (node (node (node (node (lf 1597603) (lf 3195149) (lf 1597603) (lf 1597603)) (node (lf 8412526040113757855876) (lf 16643981398) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 46734143692867) (lf 69825364418591)) (node (node (lf 270353) (lf 3342673) (lf 270353) (lf 270353)) (lf 129205167055019) (lf 128107668906181) (lf 132506789404841)) (node (node (lf 31338296188949) (lf 12482723847) (lf 31338296188949) (lf 31338296188949)) (lf 3557187619) (lf 16040714439) (lf 62129856897071)) (node (node (lf 6375612447) (lf 131951596797976) (lf 6375612447) (lf 6375612447)) (lf 279256166205636634) (lf 1794139) (lf 2039929))) (node (node (node (lf 1122439) (lf 3211543) (lf 1122439) (lf 1122439)) (node (lf 1035920284480454790) (lf 15705358438) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 125907840311491) (lf 6308888608)) (node (node (lf 3025491222364862709779) (lf 3252619) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 7315365933) (lf 129206375243971) (lf 8855486620552901755048)) (node (node (lf 6789122479188201341064) (lf 16107044871) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 252230719546621972) (lf 132505178579145) (lf 140203907735727)) (node (node (lf 14966841503) (lf 139649252048936) (lf 14966841503) (lf 14966841503)) (lf 11658617006051033448476) (lf 120960977551514) (lf 68726725247036))) (node (node (node (lf 630829) (lf 3211559) (lf 630829) (lf 630829)) (lf 101716705222823) (lf 56630687899719) (lf 59380406452260)) (node (node (lf 83418980840616371454885892) (lf 12483338298) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 7449600047) (lf 7315497029) (lf 62129722662957)) (node (node (lf 102814874558611) (lf 13422362641) (lf 102814874558611) (lf 102814874558611)) (lf 34088618967062) (lf 51132995624981) (lf 62129789829200)) (node (node (lf 6644129827) (lf 119859250413626) (lf 6644129827) (lf 6644129827)) (lf 17114325167) (lf 8389369885) (lf 17249067247))) (node (node (node (lf 385055) (lf 3309887) (lf 385055) (lf 385055)) (lf 8560081976655523119240) (lf 44535120453701) (lf 56631426072614)) (node (node (lf 47830433718291) (lf 16107217008) (lf 47830433718291) (lf 47830433718291)) (lf 11215841098488869093392) (lf 6376005711) (lf 139104396091621)) (node (node (lf 4093911069) (lf 16643981329) (lf 4093911069) (lf 4093911069)) (lf 12416622745) (lf 52232641470535) (lf 141303419314353)) (node (node (lf 88253503491431971867082756) (lf 138551887888456) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 140749837828256) (lf 1826911) (lf 17249050873))))) (node (node (node (node (node (lf 286739) (lf 3187075) (lf 286739) (lf 286739)) (node (lf 99517413499043) (lf 126458065109076) (lf 99517413499043) (lf 99517413499043)) (lf 6644342851) (lf 6376054863)) (node (node (lf 1433745) (lf 3342661) (lf 1433745) (lf 1433745)) (lf 32438613270563) (lf 43985364631560) (lf 16040911047)) (node (node (lf 5838725143) (lf 17046683653) (lf 5838725143) (lf 5838725143)) (lf 132503030849709) (lf 6375989319) (lf 139104127590605)) (node (node (lf 10805813403) (lf 17046839422) (lf 10805813403) (lf 10805813403)) (lf 12416524441) (lf 51682885648406) (lf 9445818464107209818288))) (node (node (node (lf 303109) (lf 3162383) (lf 303109) (lf 303109)) (node (lf 56628003282983) (lf 15705260122) (lf 56628003282983) (lf 56628003282983)) (lf 46734412161093) (lf 122610177917086)) (node (node (lf 1450129) (lf 3195235) (lf 1450129) (lf 1450129)) (lf 1053944578930204834) (lf 7969930299079227113608) (lf 132506789388489)) (node (node (lf 252219172996677640) (lf 14228185172) (lf 252219172996677640) (lf 252219172996677640)) (lf 3959840803) (lf 5436465225) (lf 13503521126143398363182)) (node (node (lf 6375596055) (lf 102265856147496) (lf 6375596055) (lf 6375596055)) (lf 12752216218) (lf 423388948615282714) (lf 16712016057))) (node (node (node (lf 40134926082057) (lf 3277083) (lf 40134926082057) (lf 40134926082057)) (node (lf 26940786663433) (lf 16108044400) (lf 26940786663433) (lf 26940786663433)) (lf 125908377247941) (lf 6913024067)) (node (node (lf 1220629) (lf 1106053) (lf 1220629) (lf 1220629)) (lf 15906250925) (lf 129207314768067) (lf 131407546245291)) (node (node (lf 7969822190145161560200) (lf 16912539772) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12349513876) (lf 5839167571) (lf 140203773485231)) (node (node (lf 2214830105) (lf 119858847760436) (lf 2214830105) (lf 2214830105)) (lf 4228341807) (lf 8389369947) (lf 17181941980))) (node (node (node (lf 1286277) (lf 3244331) (lf 1286277) (lf 1286277)) (lf 128104447402121) (lf 98531217785703672605851654) (lf 129757943210180)) (node (node (lf 117108525670547) (lf 704517) (lf 117108525670547) (lf 117108525670547)) (lf 16040468655) (lf 15906480331) (lf 13429734148748914294828)) (node (node (lf 120409073901723) (lf 1187926) (lf 120409073901723) (lf 120409073901723)) (lf 3825639465) (lf 46734747664404) (lf 141303419363565)) (node (node (lf 93469629776035) (lf 136351925076026) (lf 93469629776035) (lf 93469629776035)) (lf 12819308721) (lf 139103053766869) (lf 141304358756543)))) (node (node (node (node (lf 1335429) (lf 3260675) (lf 1335429) (lf 1335429)) (node (lf 125905692598437) (lf 138552693194836) (lf 125905692598437) (lf 125905692598437)) (lf 5570650179) (lf 8523603999)) (node (node (lf 1695879) (lf 3342663) (lf 1695879) (lf 1695879)) (lf 102816082665643) (lf 128106595147973) (lf 1071984270166769830)) (node (node (lf 86871620378758) (lf 1105937) (lf 86871620378758) (lf 86871620378758)) (lf 11879686313) (lf 14027448519) (lf 8855504637150434525356)) (node (node (lf 14832378013) (lf 109961363914776) (lf 14832378013) (lf 14832378013)) (lf 1116994424494424216) (lf 119311307448473) (lf 811059))) (node (node (node (lf 1351813) (lf 3293455) (lf 1351813) (lf 1351813)) (node (lf 6912598055) (lf 139652607492186) (lf 6912598055) (lf 6912598055)) (lf 97926090784102505085681668) (lf 6376103969)) (node (node (lf 1812111379) (lf 3342701) (lf 1812111379) (lf 1812111379)) (lf 4094009387) (lf 8560262142083443753096) (lf 128108474212521)) (node (node (lf 119309428007063) (lf 14630838362) (lf 119309428007063) (lf 119309428007063)) (lf 33538661834773) (lf 62127843418185) (lf 140203907735787)) (node (node (lf 12819112095) (lf 119858042454056) (lf 12819112095) (lf 12819112095)) (lf 33539064504365) (lf 122610379350219) (lf 136904835801273))) (node (node (node (lf 110512261243017) (lf 3277089) (lf 110512261243017) (lf 110512261243017)) (node (lf 252224121671548936) (lf 136355548954736) (lf 252224121671548936) (lf 252224121671548936)) (lf 8412670172895966150788) (lf 59930162520133)) (node (node (lf 46732801122323) (lf 10200743941) (lf 46732801122323) (lf 46732801122323)) (lf 3288719399) (lf 1679437) (lf 130857723322538)) (node (node (lf 50031738707987) (lf 10201735192) (lf 50031738707987) (lf 50031738707987)) (lf 4228325415) (lf 6107619411) (lf 9372026984762365821102)) (node (node (lf 10805813401) (lf 131953475846196) (lf 10805813401) (lf 10805813401)) (lf 69823216705567) (lf 51133398294557) (lf 69826438225983))) (node (node (node (lf 1679517) (lf 3309873) (lf 1679517) (lf 1679517)) (lf 101716168319113) (lf 127007486189767) (lf 1062977070777794724)) (node (node (lf 117110136316053) (lf 15301640197) (lf 117110136316053) (lf 117110136316053)) (lf 12819226791) (lf 14832738501) (lf 132507057873101)) (node (node (lf 981886983952629915) (lf 15302008932) (lf 981886983952629915) (lf 981886983952629915)) (lf 8120639529) (lf 119311307415701) (lf 141303419363537)) (node (node (lf 29140078338083) (lf 13422477384) (lf 29140078338083) (lf 29140078338083)) (lf 17248542881) (lf 139103053717709) (lf 140203773386943)))) (node (node (node (node (lf 1597575) (lf 3211529) (lf 1597575) (lf 1597575)) (node (lf 8412490009117514285188) (lf 15435874390) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 13624729795) (lf 69825364451407)) (node (node (lf 927837191354318982) (lf 3342667) (lf 927837191354318982) (lf 927837191354318982)) (lf 129205167038635) (lf 128107668906183) (lf 128108608659625)) (node (node (lf 13745439023113) (lf 11275395112) (lf 13745439023113) (lf 13745439023113)) (lf 8855234388183685070992) (lf 14966972619) (lf 1957999)) (node (node (lf 2214846491) (lf 125354526933016) (lf 2214846491) (lf 2214846491)) (lf 34638710399003) (lf 119311240331416) (lf 2040039))) (node (node (node (lf 188423) (lf 3227925) (lf 188423) (lf 188423)) (node (lf 127005338443943) (lf 136354743648356) (lf 127005338443943) (lf 127005338443943)) (lf 117111478853827) (lf 51683221176352)) (node (node (lf 3422740499) (lf 3285391) (lf 3422740499) (lf 3422740499)) (lf 7315267629) (lf 120410416455883) (lf 136904835670185)) (node (node (lf 119307280490633) (lf 15436144742) (lf 119307280490633) (lf 119307280490633)) (lf 33538661720085) (lf 114912858317001) (lf 132507192058063)) (node (node (lf 14966579355) (lf 131952670539816) (lf 14966579355) (lf 14966579355)) (lf 68723570860061) (lf 122060556427466) (lf 8389492828))) (node (node (node (lf 237585) (lf 3195173) (lf 237585) (lf 237585)) (node (lf 101716168335525) (lf 139654620758136) (lf 101716168335525) (lf 101716168335525)) (lf 56629748359235) (lf 59380406698052)) (node (node (lf 46732801187861) (lf 12080021509) (lf 46732801187861) (lf 46732801187861)) (lf 7449468971) (lf 6241787981) (lf 1941613)) (node (node (lf 87421711769747) (lf 12080783412) (lf 87421711769747) (lf 87421711769747)) (lf 3422871575) (lf 6107586579) (lf 62129856946257)) (node (node (lf 2885984291) (lf 109963645616186) (lf 2885984291) (lf 2885984291)) (lf 12819325103) (lf 8389369941) (lf 69826371108926))) (node (node (node (lf 253959) (lf 3309885) (lf 253959) (lf 253959)) (lf 128104984289417) (lf 1035941177416278150) (lf 61029808136231)) (node (node (lf 7822230220957683957892) (lf 1916933) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1450033) (lf 1695823) (lf 130307900350637)) (node (node (lf 4093878299) (lf 1917073) (lf 4093878299) (lf 4093878299)) (lf 66524279119897) (lf 118761551593620) (lf 141303419347153)) (node (node (lf 55528357437477) (lf 15705112648) (lf 55528357437477) (lf 55528357437477)) (lf 140750240546976) (lf 1135028616763703452) (lf 17249067257)))) (node (node (node (node (lf 873787397950718084) (lf 3244301) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1368103) (lf 16912449622) (lf 1368103) (lf 1368103)) (lf 55530236715075) (lf 105785658223678075989245982)) (node (node (lf 401425) (lf 3178845) (lf 401425) (lf 401425)) (lf 129205167022243) (lf 119310502109321) (lf 136904835915977)) (node (node (lf 31338296188937) (lf 12483354682) (lf 31338296188937) (lf 31338296188937)) (lf 3557187603) (lf 16040845519) (lf 69826572574799)) (node (node (lf 2080595991) (lf 136349643374616) (lf 2080595991) (lf 2080595991)) (lf 270248416591036442) (lf 52233044189267) (lf 17249018089))) (node (node (node (lf 1237127) (lf 3227927) (lf 1237127) (lf 1237127)) (node (lf 1035923583082487942) (lf 131956831289446) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 125908377182403) (lf 6174670880)) (node (node (lf 10134659219) (lf 3187075) (lf 10134659219) (lf 10134659219)) (lf 11879686315) (lf 129207314784459) (lf 9150634525732254580904)) (node (node (lf 7969714099905612644488) (lf 16107233392) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 270245118056103956) (lf 941365585509941392) (lf 140203773485287)) (node (node (lf 8191210140627843104918) (lf 102266661453876) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 11658900734477227950124) (lf 122060489179290) (lf 68726725247036))) (node (node (node (lf 9887797121271134814212) (lf 3227943) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 97318121824393) (lf 47834057990211) (lf 130307766132933)) (node (node (lf 86321931657363) (lf 13422362629) (lf 86321931657363) (lf 86321931657363)) (lf 4058562945784431853606) (lf 7315628109) (lf 68727060930637)) (node (node (lf 120407060603027) (lf 13422960712) (lf 120407060603027) (lf 120407060603027)) (lf 30789681332246) (lf 46734814781461) (lf 62129789829168)) (node (node (lf 3615787041520735256611) (lf 125356808634426) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 17114325151) (lf 68725718556749) (lf 17249067231))) (node (node (node (lf 647199) (lf 3350935) (lf 647199) (lf 647199)) (lf 8560118005452542083208) (lf 44535120453641) (lf 60480052314150)) (node (node (lf 2080579607) (lf 16643981317) (lf 2080579607) (lf 2080579607)) (lf 11216124826914795126800) (lf 7449747535) (lf 132507057823949)) (node (node (lf 6241394717) (lf 16644186232) (lf 6241394717) (lf 6241394717)) (lf 16711622837) (lf 52232641470487) (lf 132506789224625)) (node (node (lf 88255274378863047984037892) (lf 139651399532616) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1597507) (lf 6376087639) (lf 17249050865))))))
set_option maxRecDepth 524288 in
private def p2471401 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b5c616c97707f21f8c3664aa5954a04fa615c3b30f7530a61b58956984f1fa43664c1d98321fe42e08c191836260c05480a7183a30143c34c2584522ca2611c22906bd308636b8c1f8f0e3076397897698372aa404480850bce189a60cc089010a18aa60bcbe112bd301e05480a7180d305636c87b6982719045cf4c118f1e19ea607c7510d9930361d3895a98170f141f94c09814e02945e783fa980f1e2c602c6d70f6d300e2d883a6954b15c42534807900e08bc5524c0186320ce25ffc1490b4d2ff636b87c497ef031c5fb4bfb81d20d2a5fcc7f317852fde20d857697eb07e45604bf38ffe1e2a5f8c0a9014e1e243e0878497df1c5c3e84bed8dae195a5f5c7190fa12fa606a833c97cf1aac35b896f12a62f963208be3845219ea5f0c5330c692f7e18c879297bb2f3c1fc4bdb8dda1d4a5ebc6ed12ed2f2e03280610bf52aa604480850c56258c4b385470bfa17040448085122223343138bcb0b5e16c43ca859917ae2aa42c38bbd01f2031c5ed80c503a6007a5edc32b0226151c48688c90b0e16142b18bbd015a10040058805100e20cc06c8bd982f618e25ebc1130a8e17f42e08911119a2aa42c38bbd01f2031c062801f03a62f5a554c547155216125ebc9570a8e243446480990b0e16142b18bbd015a041c20080d7001620144038849039218e2097c139025e03125eac547170d2f0e5e1897697a705144a74bcb92c6259c5e585470bfa17045e98a93129d2f4e05280a3027e2f460638bbc979f0f143ea4bcb92c617f45e54bcd8f2e25ca5e5c0f912ce2f262a38586978f151c5494bc5818e03541a38956978702a4053872f0dda1e1a5e0c7170f092efe2a38562977b151c2b24bbb838a18f25dcc4cb0b7d2ede3f987c4976b1fcc3e14bb38c121f425d8c5470bae15925d7c103129d2bae2158aea975b14cc3b14bab8e2e19ea5d4c5c10af12e9e2148656974b154453e4ba3883615e25d0c6d70f912e7e114867c9517152c2a68a7890132304404480b901610945454a839506020a5cec1030b112e6e081835e973314cc3ae4b9786320d725cac0d106752e4e2b6834a9717114c5c586569723206c02f4b8f87b60fe25c6c5471709298e531881c9717106c2544a7d900e29f25c4c3c507f12e1e22e8584970b03542b24b8381aa0cea5c0c42b0cad2dfe0418727105e229445c4891917e22425bec41509c6113a5bdc7ff16f31f1c3e285f1165d2dde19e836507f92dd627684e90ccd2dce277844896e313bc2274b6d8f8a1c245b64b6f8f8a1c145b6ca870f8d2dae023812696d306b40dc83f8950f17b45434b678a3214343c44b658e7614ec3c44b1b831e13cc58d4b63862a0fd25b0c2f105012d7e36b866696bb104c2b94b5b8bfe18e25acc3cb16252b46014802315a12d5e2fe863896ab238c58688e696a70ba41204b518d321a9459e4b4f905a22dc43d4b4d84221aa43344b4b88ba19e25a4c5e70f912c7627e8b1c95ef0dec57b48a3917e228a5a3c02900462baa583c029004a2c1a418c37b062a0fca409c083102620c25a2c10311cd2d0e1d9839c968314cc31e4b3f8a9e17fc2d34b3d91e62ba44774b3b8f22159a59cc5330bfa18f259bc6ff00e52cd6375878496671c8c3e84b31888a199a597c70316352cb638c8b2b8c8219e2594c45d164f190433e4b25961a238a591c6410e3219ea31bc63709f212ca590c2ef012d2c7e306863d163b13fc3e84b1b8e0a01ca58cc4410ae5210645f8840962f1f5428587d2908723044214b158db22b02589c6090fa92c462c285090fa12c3e38f87d0961b00a401285470acd2c2e21d857296131c240394b078bae15a2582c5fd0fa12b2e014802515952c0e2fe87d49603009c0128aff86320cf257ec3db074d2bee30187d495f308441a24af7862a0ff257ac4c70b7d2bce1c4831505012bc638c87d295d319045744aef8d6a1abc47d8aed8db223ba575c53309112ba601480270cb52b9e2e387ba95cb116c33c4ae38c82196a570c8bd10bd2b7e3fa87c295bb0c6c56dc027004a0cf256cc445095d2b5e37987c495ab118c2c2850b0cf12b4e45e888c959b020c566882895a311742424acf8a9e18442318584959b202c4328288959715242b34ac98fea1f12563c31b07660ce2562c31906ce0cf2561c42b0cb52b063208658957f1b7c370805e957b15bc1a54abb83b2209c41488071016215440481ff0c86002a55cc66b0cd213c43808072956f19ac33484f108912ac628e8ab0956b0a7c36a4ab38e5a1b52558c2f3012d2abe0b0816902ce2abc00f8293053201cc25b8096955f05840b384bb098201cc1478096955b139c16180729557139c2de4aa98ac6114c20d8418954f041c0828a66954b209c0414aa3818e1592550c1e90cd92a7e063833c953b0e9c0de85b8953705a42dc4a9982060d7254bc42b0ac52a56114835a9527040c2c34a9189e61b32547c7dd0f892a363118621012d2a2e404800a9513033c2b24a77801607ec53b4a878bd601ca542c16114e52a0e4148a8180be29fe405881c94fb20140054a7b898e1b4a53cc00b14ef017c40288bf103529d641388bf113129ce37d86f900e529c62628a6f8c4216da536c3cb0fa529ae2358a6989821062533c22d045e29960058083101223044144a6390162986414808294bf10543664a5d81de15da52dc2110cd5) (ReplayFast.packedGroup 6 0x33f433b81a90b15348e0f283a49a430a8c1d24d019a02007a68fc04f0b26051268ecb2306b21f6268dc5c70f6d346608189909a2f0114027899102060dc40924d1585820e9261ec3f3035a30f40884cff924e30f467f81109a271b645074d118e322eca687c7c5141d343611686490cf533f638d871d169f020c5a783d497fb1c6467e8a0f07ea0bdc5fe875e9a1733d41d34a758a6a29d40414d0992c6340a683c2970751341614f83a49a070e9c67a83f29a0303041d34cff83660e9a67ec6d90ebe0bdc1fa4cfb96c6282a67cc7550f66200a67bc36b138533d60d5818703a133ce0e0863c99d733ac33c4cf18836148c2534cef8d5e199a676c54f140533ae3c6858899d3110c3334b3785762a02386c701166d1c2e38580710e19339e17e8ce5810632cc4354889917e2222671c6590cba190c2174ce186420f2c1ce4cdf80de01b43874cdd88ba162a40dc821116e213c40d88bf104e1f543e882dd07a6020c58f85090392336e081858a9943177465087ba99b30f4c30e87d499af11cc287851d0f09335617682a299a717c42f7807299a3181c31e8ccf89f6161255bcab7006219aa666c4ed0a7d332e3208b80999315243c94cc788fa18d2662c42b13e1330e1028668964301045904cc1885627da65fc04105de08ea65ec02d006215da65dc9d913ae27742a48a969973250c04b4cb78f2a287265ac641147932ce45f8826996310542654c75805a00c42bc4bd792e62f5c6194c4b8d36312a5ebc88d130625bc4b380991192170430487bb0f6e18d431c8bb3162605f415e86d90dc62c7416e805f0e4e206c458c8bf116122364b78bd717862a944b385e712c6151c05480a30b82158c446841b0856253c2cc895f094e114c5ce488d92e6259c55285e712c6151c2e08563085610942b2888d0c1230ce3cc8986911b044c48680990b0a161c31a863909f606640bd8467111a22f442681c897af259c55285e712c6151c4b7890d013223242e0864117ae158c2128c3297af114c55285e71786259c2e08c750b2a166433889630a8e02a405280a31962261c30485630b0e106c07c84a90aca031c09e838717ae1aea658c6710152029c05280a30fea2fe42b1841b09521aec1c383fc995b0c6c19c4c7592de258c3208547121a026446485630836109461b8c3395aa30ca5e1c795178530262158482980f1b7432c4bc38f2e25cc5e18bdb92f6261c5e5c7191766259a5e1cbcb0ff62f0c5528bcb0bce258c3fd89670f2e25cc4c38bdb0c121ac45ea895e979731d44bd89670b822f2c60387af0f561e544c386091811301e4c18801180d2f2e5f88c7512f617044b38797179632b435280a9014e329c3c28717176532b64c1896f12e61904657895f08ba32b433c4caf8d62321a656c7170152029c6568c050f0932b638b80a9014e30143cf87869957106c32b4c378152028c229845d186d327e3208c2c98eb17044b3879712e6260c5e58ca9193e1edc36c8c7512dd327e64f87b70db225bc35586ad12be254c22e82290cfd327e3db86d70db2327a654c71917e1329e3758976966b02a4053872d166931fe2c68c7e994b18245f04ca38f22159264ec0a9014e02943db86d70f0e1c5c64e4c2f878a30ba650c17d0c713236074834697af1ffc646898717ae1f4a64fc66712dd32765c487d29937084413c4c9981aa15a264bc7170d9d32561c383f2992716cc1d34c4d878a1f4a61ec0c3074d2a9603080650bea30f44b580a9014a028c2e08c4d12f6259c2a785ff17c231144af894f0b0a161c22980f91549307660e833c99230c64647c1f90679321e05480a31222022425684af086e11e2626cc4d0ffe321a626cc8712d631345e18986989b180c6264bf18f2a261a5edc0a9014e021c0448bf117b61e2a5ebc0a9014e2f5a646c0a7014a2e22645c54f191319043c94c8780c201942fc4c858b823052641c13f129d312e05480a70dae312c3c24c818e2e1f4a63fc6ab15b131f62a78b8698f7153c2ff858495b302a40518ad898f3180c5f04c778e32319263ac41b088a257c639c45d18e314cc2414c6f8f3e1f12636c695166131ae2a785ff170d31a60448065003a078c26486d298cf1a9c5984c658c061f42631c2110d2e19aa630c45d1655317e379897698bb029c0528c5b86fe0ff262cc6970ccd315e1ac867e98ab0d74553835a98a720ac0414c5188ba1622623c6910ccd30f64b5806100ca17d42fc8c470b1e259c4af854f0bfe30f44c3858508ba313e3cc8972987b259c2ff858f12be170461e85ff0ffe313605480a70fa22f5e38b8bd70f0d312e396897698931bf45db4c47929e259c622c54f0bfe2a4a621c6a912a5310620484b2987f153c2c34c3d97c225ea61dc3cb0fa930c63f08c309873006c0b48bb8986f129c4af4c3192ee0e9c3ee83a5186216cc36687c113061b5c61ac5c10f6d30ce33e8aa70b1130c60448087010a0194031806102da006400d82a309921b343e085f8985f03e41ae4c2d8db2195a60ec1f912a5306e2a78a9295533064554879512fd305e36b86689553259c60d89831552253c60c85fd0b82029c0528a9306e2040c3c8854f0f6e0d744b586d7078a16bc6164aa9985e30744bd8aa90bfa170405280a301de0df40a3858f182d30be60c85c11836260c4ab8c2b12b60f6c05380a50112021431385af0f6e)) (q (ReplayFast.packedGroup 6 0x1c9a6abc1c10c7d35562ed87b500be354e15d83389107270c69888279a9a0c641b58d470e2e30f4121896111c6249458f80831052209c46088bf103a220c40a8d490dae353c50286a90f0a148c31e863f0f9e176c3da8d5106ba0cec08b80489aa3121c24484010865353e37186e500bd35362ee8d4b87761eea6a4c7b90f6e0eec1dc85db00bd351e16e82db06b530f61e98b4f8c1e1f52542cd2904be27b461e838713222d3c5428a009a8b298c55f4a858f9a1d544b188e5100618245f08a93141217042a78a030f922a141d34d4381a20eec19d4b4f84be27b461e838713220dec4e1831906ca0e444b089250a662804081835d06be0b646a1860b0c0e2d3a6a1c63d0b16071422c8b4e9a83060c19d4d3f95261e441af4c3d987a2844694825f13da28043aa88030a6634fa67cc1e3074930f661e825f13da249c3fa8a0f0a6628043cc8a0708ba121c2418a09008a106c1d2829d053e090414082f7175a1b5c36c8667140930f661e8a1119f2283c12f89ed0a66280469fc60917c218f42e081c107e60bdc5d0876299f330f46948cf89047017c45288229a7b184c69cc54f0b0934de3c68656987b34a4506875504be27b449389630a6628042ca8799140e1ae422e8af90906121c50489c3083601141d2831906d60a7414f8241187a0bdc1368bad1a071b5c3364c3d84f207a419e80c7187a050c6814d2d8b8e280a694c3891a5a34a269ac78309da1e22692c41b0905342e0d883fa97170c64081836906bd2aee07c835e955f176c3db425f84be0e1c4c8837b13860c64557824308f60d946858a111402040c1ae835f043e18243e88abb1716281a68bc64114092aee38b847b12c2238c38c8a0914160c5435a87830dae1bac3768a05141e190455d87929a170c641c8896111c624943e68b531402040c1af835d05b21e645038d0d19d6118c2308d0b03362d3a685c125024201340648817101320240054d019a160fe25a9c7170fe21e642fe8a01140e040c1af86770b152abe12f837b13860c641c4838713220d941c88a0102060d7c1ae8aaf14222d4c5d94aaf84be0d941c4837b13860c641c389911402040c1ae835f0722249c4b088e3124a258c4728b530f321f7c1d383a5140e0524675846108c634042a9854f0afa299c501819b155e18e42e085b69a03040c18c85870c16299c5fec0c901792d4e10f8b5314221e6c5c5c6a31a4d2d4e4b089250f9a1fe43cc8a0b1a4a281a53fc2fd00be29fc4364abb8f721edc32b83bb0772176c2028a8d80be10bc40f8885917a221242fc2d1059e0d6a415c29d0749097e500882b1322040c12f8af913860da418c8b530d5e340418783151416217c506835f043e0c244b188e507ee0e9c1d281c1030e345c039827f0886081433386f50545217e3cb8795140e3444508482b84be1abc5a9896311ca0fd4184830f105601cc22186670cd61bd41028d209057073c1fb425f9a6e2d4c5028a01157626440818d39141a0dc41fa8315141634d418482f70722090c4b089250ebe1d8c38b8a8d0a4613fc508879b17fa1c84415858b1716114c12f868e905718743e7808306c20d744158323117a217c1184a8d8e2e1e643f88a070bfa2a343c88a929a6f2d4c5028a011576264469c8a0d06e20fd418a8a0b1a6a0c2417b83910d4609b4503879b068a270c18c8d369a7723044414d3996a634a650087970f2a281c50883f5062a34a255dca0516a6280423d824312c2238c492804f1a020bdc18a8309141634d469c8d3b0f322844304875f0ec61c7c39085230a622e2c0838105010620a4460888319c607a413f83450d1a270c25481fb08362aec32b4b8b8b0e162c3c68b8a9a77281c4938a09074a2b0414f81e9048209fa69cca0116a633fc5028d01062a282c69a830905ee28341c886a304da281c3cd834513860c641b58d378ebe2a363e6892712c224944b187170fe217f45468a030a9e161c2c281070cee33f41ad4d358dae1b646874d0196a60fd267fc6b7182f164c3d84b5394020e444728cff1a5a28345a983f1074e34043578af913860c641b58d131a122644081835d06be087c60b8a111a6e1e6a693c7170f9e34d260bc6af062a282c17b8961124a1f343cc8599140e349c692826b182e1d7a689c0c1031203da680cb53062a282c1f882f7140234b45068cff07222814680834713860c641b58d091322040c1ae835f043e344c508879b0d4634de5d986090e2e34d62c584530d1d34ce0f1821a9a27258449287cd0fea1e645078a070db234943af4d09809e04f2680cb53074a0e9c18a8a0b061e0c24696892712c62394060818901ee01cc1a2820303d20a8c6808435097a10642368a070f362b043fa8d1296a728046968a0d19fe258c4728b53140a1abc57c89c306320dac684899102060d7c10f82811a2e34c60e083f29a131abc0278283050207a4102820f067a031c09e83a5039e0ba415180730dea33a25a9cd09140234b44b188e5009e2d4c508879b0c121a8c141828103c21a2411b8d3114160fcc0e081cf0c7a0e9429182c105461e1437780729a63258c4728755100628241f981c1039e18e45398d2f8b821f225a9c9270ff21fd43cc8a0b141e281c36c8ac103d209e450483a5053e2d4a696ca010f2e1e544008d2b940e2844694cd111415349e692876119d6148c22984ac9a4b) (ReplayFast.packedGroup 6 0x284a48dc91b1af21eda554c577032215ca499caa90bca24ca6bcc7b90766171c4e34d77862e0b1c15f86ce9aeb171c4524d73882a10ec4a14d7198561edc36c89c89a6701bc0b54cff8c8208a44a5c7930cfa251e2c0835e92871b344938714927f1b3c49dc66d1247078c491493783f22b1a499c5af0bd2249c039491b92361eda497c43f1257131c20c49278d9a0b0c36a49238582085248fca5f088e1324366491b8b8e277248bc1f71581007e47e801e922723a448f491191ca246a482c905122d243e480891291db242448848cd91f2243a461c8e11185230646c88c0917f234445f48bd91ea22f245bc8f1116d22a646a88a8914f237445348a591da229204bc8cd012d224e466889290ff232c43f403d805600f2019c8c5006521960108864918f00bc699405580560152028c02b00a1014e01580528097026c025404981360122026c09b0099012e01a804a809300d4024404d806a013204bc8c7012d005e00b8096802b005404b40138026025a00fc93f003d247e495801e9237249c00f4917928e007a489c943003d24464a5801e921f24ec00f48c39246007a460c91b003d22fe489801e917b24dc00f48b79266007a454c917003d229e48f801e914b24bc00f48939222007a43fc90f003d0236046801e8117022c00f40438086007a020c041003d00f601e801e806700cc00f48659186007a047c08f003d00fe01f801e80bf21fc02f400b90fe002a429c87f10a5020e452808290a322944284821916e2082408c8b71021203e45b880e901b22f44064859917a216241fc8bd107d20de45e8836903322f440c464b9182192a431c8c1112520ee4608864906b230441a482f917e218a416c8bf1075192e453864a904b22a43254083905e020a410c82d0105017e412805e903f207c02f48119042017a005c8110015203e407800a901b20340054cfd8e3233f2553c037154d299e01c8a66904f02944134cd78086335a5b7c7ff16dd20160138804995f1634657438d871a33fa68fc38d1a3d35be1b58b00821300dc08442ff813e0bfa180c09f0601072604e81c881b7009406d40dd804a037217ec09f05f907f601381fc83ff009c0ff4231807208c2232c03b08c911a601d846888cf00ec2334431805210c2217c029085d10ce01484328097008c02540498046012229ac0a10a690136011804c81b3009406c4d33858234ca6b6c7fd0f8935ae1bf83449ad30dec57c4c5d8ffa3172666c0a919992cd63488b3496e700c45b94b7180622dc22a1c0a90a8511e6021847888e7010c2394475808611d223bc04308ed1136018844c80ab00f402a45458152151229fc0a90a7d1506054854081e700b407940f5805a03d207bc02d01ed0c5e053831680a300f40284053807a014a0e8c0a503a12ac60218ab0821f00fc087410d807e043211fc041047d08ee020823a822300fc08844498062112210ec02f043908f6020823c84830104120444f8062113a225c031089511460188450843700bc10d4217805e085a10cc02f04310856017821499eb029467a4d13805a344a658c4e319612df60188b7c9acf080c10682a2900b19043238649001607fc40288bf10a9356e027814484bf097c1ed8d5b1421359626285b69ac713143694d618dda1f126afc4c50d9935760e783fc9ab70f145898a009ab3147c28887889aab1e0c289878a9a9f13143a086cc9a9313142904d4586d22a626a1c3d10fa534a602781469a1f083c3344b1b830e0fda55fc21f1a4d20a637a86cd09c6199a40ec1b7074d206e2a78a0084bf097c4148bb31401097e40e8a0b062a206c4b188e504be283c1fc88278f8a2c6c3e3425f903a282c18a8abf06f6270c414881b1a52283412f89ed07f207044134a638dde1bc4039481d84be27b455f838706f6270c1b2881b0486298c40e4d0194e61f125a9c2970749298e40d896311ca28245318a0f0f8a1f1c1d3818b14e5298e4148abf06f6270c4b088e3124a1c7c3908b53187a298c6a44cfb83061eea55fc81b157e33ea659ccb301052afe12f89ed0a662afa5a9cc3d1a9a351255fc81b124e258c47283f507ee0bdc184830f0ec21d8c1d387170dae06ac0c38a09012e01cc542c4b90d99220e16182a29053097c4f68a1110520e1c4c8837b13860d9440d831916a6258c121881d14160c54680485788ba33aa40ec3191322258447185330eba1d8436b82b710be0bf443688c1103a343c6a18abe9053206c12f89ed07ea0fdc17b83150382282c29987610c7a1c5c2fe87f0903734a4506825f13da25844718925150a282c18a87f90ffe2844507888306ca0e1c1bd8991138635344148d491402182440d48299a9a0c6461e824312c2238c4928d590fa61f441e8860d010620a4460881d10ae353c6aa87bb0772017c26c84dd0c7e122408c811b06be0cf40ea81fe9ab30c6461e8a0b104e356430684ff0a1218d424387b502360cea6acc3191a8e1c5c36b8d4d141625844718925010620a441788c1114a207445c8d4f1aaa28143dd86a907721e1402f852309ba18d424187270f9e19dc1ad48839a5228345428a0b0ffe283c12f89ed0ff2284418a8a011766220c5428a0b0ff228443ff8a0f04be27b45008b1307a2258449286091942206c5d98c3d11c620c457c81c1140a2c7c31e8d4f010614b43dc882f00be229415c88b91582))) (q (q (ReplayFast.packedGroup 6 0x179c3e34e5f8a2e32c272ec6470c92299272dc5cb1b9539663798a4c9caf17642ea8a809cab0dd470dc31b1c35394e19e855f8f1a157c32d4e518b8a2a02727c78d0cb1393638c8a6c951707ac0fa8a8a9c97170c2a48b849c9317045f04e478d2619aa722c54b0a9a29f2721c5d51c4939062a485c3152d38fe5058be113d938f636b8bac9c77155c4064e398cb6298426e8a809c6f0cf4063857517ee17043c685a688d310042344e3592e224d45414e3383f22fde32d8bf7067938c62aa87929c5f072431f4e2d844e088c5324e2b8a4618d2714ccb31101389e2e28e258a5a18d2711c1c107f138860f486689c3f19ac33382c9042938765ba853e9c370ebc0fa83389c3322244404e17805e19b270aca470a6627da709cad71399384656b8a269c1f170c5c28dc69c1b151c2c24dcd8b86159227cc4f91b7a3734705cc3b14b137366e68ad7149938261c587b09c0f0d9c54a4e0587960d72701c6a50cd1380621f84189bdf0be43b044f98c4a0e446f784f89bff0f3c1e68a829bfb153c3c94dfb920225fc65d8a489bdf37bc4748a1f12ce32ec50c4df9822a18e26fbc0db101e20e26f9c14f14f137be6f98def162629626f7cb131bdd37d641b881e9be737cc1e58a589be70f2c6f7c909130e32ec5264ddb8a66121a663c0a1013a18f265dc7c70be2340227cc4f9078a32ec66389d911b624744ef89bf13ba276c2e185490bfe158c21584250aca035c0678dd98b4e37bc2d14cc7998e37446eb87951ba6376450985471be937662a485ff143a26b44738965125237ca6ebca150bfe288a4b5c96b002e004c00a88a4998f1e546eb8a0511de24c44e48a1514460c6c6634dd79bb2375c50e89ad11ce25944948a13138a0dd40fc85491bb9375e2a38dd7138e16146ed85869baf151c6eb8df591d624b44b489af145637ce0fc83751bb9375e18d85470f26170c32087990a8e29046eb89b29bd710c4005888688fb103427d85650ac6033c23e84d51bd537961908792997732ec6f24ddb9596170c2b285a30ac602b420484d1085600ec6ed4df186361e4a6f2cdbd0faa27aa65dcdbd19761f545084cbb9b7a32ec6efc7d5144132ee65d87d5145d32ee65d87d5147532ee6f287d513a913e627c87951b7a377c4ec88db123a277c4df89dd13b6170c2a48cbb0ac62ef42d385a308f6109406b80cf1bdd37166e281509bdf16142c38de3033e1e4c0a8831d101a21126f6c199016a05cc0a84ddf9b7a377c4e189c911ae24644e389c50b8615242b185a70b4610ac2168425029e16146edc5011bc61e4c1938dda9bc719043228de29bbf0c6c6de8ddf140a26ac5008a0f03f2280c2a7892511c61e4c32086430c8a1f1c2e085a70b46053c40688950b0a14046f184b30852134c32e4ddf863636f46ef88ef126228545118cc78b86153c3c98563177a168c20380cf09a2161466385011bd710c4440888914fa19242334cc7998e16126f0c83f18a5377e6ef8dbd1bca37826f4c1c91bcf20444274de58b86152418d87931596158c5de85a30c82190c322842b019e16146f1c03b0a02119c005888e9bc3152418d87930c821e5c50b4ddf935e284c1b3854703f225a449688eb1bbb0c6c3c9833d195a190c32280d7019e0ebc53e8b911b9f17546e5c42d0ac513e627c8dcb141a28dc51589e713a2152418d8799191229026e5c4f90fe21c5c6e78dcb134e277c3cc8be513c1372e6e58a051bb3280c50089c30a9e0c6c3cc87930c82281a6e5cdcb134a27244e287991b82272c6eac32119fd372e18d8dcb0a9237542a4831b0b86376447789310f3228c43c986490c8e2ef42b185a3159e18d406784d51bb712cc40688949bb30c6c6eb8799191226ca6ebc31b06ea07e45868563085a10943c98bbd067219142c2863501ae033c1d7803b014229e26eaca150f321e4c3208a169b9f13e46e88dcf13ba17fc4ed4dcf9b9e374e4e385ff1389373e18d8dce9ba3280c2ff8a009b9f1fc46e585490f26373c2ff8a149b9f19042ff8a190e7e285a6e5ca231426151c3c987990c82289227ccdcb1b7a373c4ec891d12b226fc4ee89db0b8615246328bbd0b4e168c2c387d50c6a035c06784f89b9f372c6e6cdbd1875372e6de8a571476241c4a48985137a27ac5108a11145e27540fc854f0b860dd418d85630f2610b421285650672169c32280af02ea0ebc53c4dc9909207226e3c5490b8618d431c8b1d1042213c0e481730b4d13e60cf815109f20b746e2c84314c1370e31c8b1f0baa2a0a6e0c36f06d626926decdbd1b7f180c3048a129b7b28842ff8a2e9b770c841ad4db985221b426dbc5c7145536d6288851b095936ce47f894112fa293c4cf86390c6a071c0e28db18a6214ac5414daf8b0e040c4cd4dad81e20d1a6d5cc3b144136a61b8836f1311369e1bc804704a536962e38a2e9b4706c40e84da18e1a01cc223866c9b3f279c61d8a569b3b298c3664d9b812a145c36a89270541366628d85170831365e03580670bf231d26cac1bb021d364e61d89e29b23146c23c4d8f8b8e289a6c6c1b702d536066c08a469b1728ec4de8c131489362628f8751012218aa314c02f005a0d22312c629012618926c3c08f011618aa6c2c76b0ee61b326c1c1bb0221015605180549b031b645194d7f8b8e288a6bec01905d20a8403180129af7040c4ca4d798b8e) (ReplayFast.packedGroup 6 0x25844928a0d0c970dd41e58a6d1bc20d746dd8d47000e002405680b90452298419e879303f2192a790ce930c121834307859d1d5e295447f894107960d9c5368e9907620ebc3ff8a4f0e423c82757c31b0796092c01b803906c5092e1ba8add049536ce1b987d5079a0f3c7578a550ffe386c0898db29e5307ac19e4eaf9d2639947934e9f8de619b25cac31b07622e52143c7ff149e1c842fe859d1d2601e447f890112fe2504307860d14c20a1c4a0837301aa3a4c53088ff06360cf40f58eae80f303541b9860d0c1e0c6c79380791d3e0cf2143c31b05560ebc5438b850b723ab40a482869e4f03541b9831b1caa2b7419e81eb084200dc01a81229e4b0a143674dc38faa0f341e783751caa3c8c56e8dc30c7218d44a281c90ffe212c49e853115013a4e050809d0c7d092e1ba8e9304953c8e1ba8e849c5f36c47174f21996636c44248e2e9e3f1f3c5364f1d85120e8278dc3b50f720ac41cd4def8e4237ba78cc3cf079a298278bc6390c6a072426c8de69e2b2c7428484869e271b9448b4e058642381227cc4f91d6f3adc4ea4f1181ce064a787c7d5079a0f3c3dd87b70c6a39941da84d915053c362c78ed29e17180c61d4f0989c214fa777c9570026005c00a88c09d6f0f2c75b4eed9cca32cc76f884909b238ba27cc4f91dda3bbc783cda5185534b62eb8d2c9dcf23ac4b48ee69b93331c7328639196605ec6e44ebf92d223ac75f4efb8b8e30aa485ca070e32282a005c4b3112e017c485800a9ddb3bbc4de83671dde26f42ce84f91df63bb2782c19f016a054a776c3b31a9a26144838c2b0bb6386c4118869195a07ac18d839d07363bb47644f0398560ecc18d833b018e386c5088e73147635344c289070b82176c2bc881f088a20dc1ce89ff1d9202bc0cf819701b6011c0924efb9dde13e44de859d076630ac6a685db1df53c062938459090d3bfe0d2819b02493bf60d4860714c13bee4c28907063632b470d81eb104621a477c839f03423b22768cc2b1a9a17042ed83b3142239cc51d831b130a25244838cad1c360cec0f5881f1046031c41b88690af2106c22289ff1df6036c7688047090a103420587929df702bc1cf8ef985aa0a22777c4f907963bbc77bcef30fa93bd600a88a89de718244d64ea3876630ac3dc85db063632b41cd87d305763a8a777c3671ddd3bc600a890e9ddf1f54775c31b0c122b6c4b28d4d06363bac01b835c9daf167461585c11dae3b9c6b788fe9ddb01f41444eeb8c1a183c61585db1c362a0453087d306360ecc16b839a9beb37d406d4ee992c2238c2ce8a0d06ea3b9e18d83b3185635341ce87d50bb6183c7644e258bb63892156c1d7055a0a22772c0ad0aa6161a76fca811dbe2982771c84b14c20724293863c9dc316444c94edf8c1a399458e8edd8bb637a431e4b45804a008c5a281229db712fc29f4ed9888a19ba76bc31b07662584739896d0136028419d80c70af2106c2228ed58912257275fcc2b0bb635341e683cf06360ecc6568e1b1d9207ac4118ebf073d3b161e683cf1d893b4e22285729da332b470d8ecf83d629e2766c553016a161a762ce1b150229843068ec49d9710fc2b94ec98636386c19d8811015e211c0a94ec590963b145304ec78c1a3b1658e81c90c793b0e0cd86389d8307246684ebf90d20a2275ec5d718552c4630d8b109d7714242c24eab8c362cca74ac6e50dc629e2732c60d1d2913e627c8e651d553ae64e7871913953ade3ea860913893ad611489ca9d573aac4e944219966298472b84211d5a1592210c0d301962e4421088089d67218c530480b9d621e4c32d832710153ac6322864310113aae4ab88d91cc6273274bc60917913a3635387829ccb13e47328e8d1376296474b8eab13413abe72b8b851d5b152c2a688089d5703541b98981128a0c6c2ce833d07963a7a74ec1e505413a5e4dd83670b3a26ec4818981128a044c74b8e939c363a140f58e9f1d3a0f3c1e687cf1b853a3627c8e931d193a6e2a38a209d1b261c4848e8d0f8a29cc5264e978796092a6e1ce970392370a125c31b067a03540678e1b1d0a2b6c3e987d50c1e18347528e9b1966298440a884910d62e444218e570392054c31f83a10a5a14c40ed804b05fe092a754c09b013e094a143c287073d3a9e21585630f1a2b0a752c2d305b60932751c2d7150520963c98567080e209274fc7d50c1a183c3e98e8503d6009c18d8e9f03ea07ac0fc80270636175472b8a8b104629843c9872505ae2094203839b066e159a74fca891d3e152c2b18ea1880e1e4a74fc80f101a211c629815305ae0e8274ece850fa21f4c307860d079a3a6e6598c5314c22e4472b8421151220326eec31b03f2394c6ee4a898a9a2a22210c54b0842158a74cc31b0676033c4a0897d1bc30d746a38de102113a5e424884b1966395c74acb1d0c693a4e61d86090f8a259c4748e8d14e62862748c79711e93a3e215865c9d1b17b43e34e8b91e21bcc47c4e898ebe1d7417c8db09d0f0a543674e8586360ec406b833a9d07005c00980409d03011c1284e7f8dd639e273ec6f70cd939ee02384889cf31a443344e778db639d6298875c9c7307e43208bf50e4a38e2739c1f9195939c636b8e6f88361972736c1f90cb9399627c8e651cd72964734cc3b1ccf182450f4e659cc223944b18a091cc71f1c2f68d009cc3)) (q (ReplayFast.packedGroup 6 0x28425fbc9bd17ee295c4008a5317ee295c1d9831b0676031c61585c11bba16442bc8ef3134537762e0857497ef30ac1ba8ebd0b8e3b4478146e980f213e452c87fd00f226f44c28949120e295c1ba8bf714221ba46ee8a3a9e4718d40ce863e8dd301e452c84f90ffe01e452c8bf7137a295c5088f231caa0c6c27c8f430b821f04529864d130a241c5268e9b0f26158c203841b0cda248c36787171e9a207c4118885115a10c43748b989e9b14c426e875c9d8b297c2244e998a92158a5fbc07914b213e43ff8bf69c6f11142cd4df788aa3baa5fbc07914b226f452b8f4f00f2295c4de837514a629642ac8949120e0c6c7aa89a31d8a28ec0fc8e73067a0ec40638f51145e3a642e08be113fe163c71b8bf7029e190c3228df69d8b01e45298f4d145e3d644848987130a241c510854f1ca23b142c34f5980f23cfa7abc0c70af13d5603c89bd14ae0dd45298e5514b22524483831b172a3d5451d81f9067a3a642e086390c6a071408d8f3705f2094a74cc375063607e419e80c71d313d5603c89bd14a6295c1ba8e5514b23d544838985172a0c6c79f85c10c6a14ac298805f112e28842a785850f26168c20684b29eab29647a68a2e9de7106c2228ef313fd3d3e1ba831b1e9e28ec0fc833d018e3d446de4f538c8229127a8c5e71d332e8c74c4f4f80f23d346de4a9f83d22a7a7a6c5e71e7d3d2e2ce8dbc9e930b441284e3783f20cf40638f471c6e28ba7a3c5e70ae93d1626d8e6c9e873cfc52c4f41834a02f279fca8b149907760ee828880f301e477bc3cb1ded3cf6334866d0d56112279dc4450aed3bae2a8858480f301e461d83cb06ce3baa79cc2fb0dc21d7a79bc0a11b613cd641181f91e6722b43734f31998e376c31e4f2f8f1a196a03cc07909f21ff47344f2d8a661c643ae4f2b881a119a774c5330ec13b9e6de87d49daf07145414ea38a1e1502707cd8d0b79245670785b680f301e448a89b906ce3a8a75fc6eb0ccd3a8e7518ebd14193a8e4dc8ed71df628aa48acdc100f23afc48a88d312a20f2c3ea8b170c1e35347514ebf80f23af475f83cb1df63ba45014ebf80f230ec3018ed71d7e3b9a76bc55907963b5a793c52b09653c863368f1f92461b4a78ec9230cd13c662ec80d717793c560cc835c9de714cc73d4e518b923942762c5c119a60aac757c6390c6a06640e485311bcd3aa62998be102fe18f274ccba11cd939460a685a69c5f12cc2d6407980f230ea70dc0470909383e0db85bc9bb70724410884e9b9318f426b86389b8f011c78a4dc389621b326d9c189018203ca03cc609143a399c304807913590b5e29982878eba1d8415b82fc80f30a1c03c8e5507961f4c16b8dbc88d3011c243846909110b5e1bb85fd0636179c2dc814907420e743e482d7013a026c09383371d510b5e16b85fd0bce16dc2dc8c750c121834307892912ce298441d8a190512131c53981d302be244a01ac03b006a376c4904acd879620961148dba850f01e41438dbd0c123bcc4b2831b06ea20941ba864b1caa17f42e085b902921834307855906360f2c3e983a105ae298441a883b0512001c0f580db0679192e18d8e98850f1824306860f0c060c6c27c8e93050e24b432589ae850f182450f8e930bfa179c2dc81490c1226b418d8375050e209601b803906bd0a1e1ba8add1caa1824306860f06360f2c3e9839d07420ec416b8821109e38bc3ff8a1a84971704545407989f20a1c03c87d5079e0f341258951122a26bc4d585491c1d092e3ea83cd079e1f441258373104a283c4718961124a283450187ff1caa282c38f8b951e322a046d885c50c6920967258db3145617642ea882484971f543e8824b141e238c4b08925141a280c1ba87ff14161c7c78c8e55159a17247284acd924a258447187d5079a0f3c3e8871f1042213c18d8e1b1b920ec419d424b8faa092c2e185d90baa23ac496896914560dd4762424b8faa0f341e7824b145625044be8dc68497331c6e140798c06183c30688eb125a25a44d78a2d140628ac03c8e551e46092c1e68f191042395c42787ff039228a46d8863e850f13e41438acd18752a2e37987c8904b03541b987d5079a0f3c18d8e5515ba0cf466381f903d63c9c411807b16662a2c4124e998762350270dc1c91b6218f2566c5c1063617f456689ab0b72052448a88d312a2183430783cb0fa60e841ce82af05ae395c5304acd8c5a183430785fd0b820c6c56683731c36283c4718961124a283472a85b902922e543ff8a0b1d321f4c1d087170e420a145048a6110762a04367828909b61bcc0f581dd0cb6281274cc7cf1e321d7426f8a809c370dcc31780d51c36026c0934e1b86e61834307859d00f2295447f89411e3e1f4c3ff8a4f0e42298470d8e56959b183430785fd0b820c6c74c8961124a28341ba8e550b7205241e58a6d1b76351c1d0822115993a66304859d12ca1824306860f1d5e295447f894107960d9c5368e99075e395c3ff8a610e42293a143c4f918760c6c307860d0c120a1c4a888d3122a26e44d58dc1079629b45448de11b76351c06a8b8514c20cf40ea8eac850f1834307859d06363c841b9828712c224945068e55079629b45ca835d1b76351c07d822114c2210c41d81531e390a1e2ce8e9300f229541e5828714d901e6306860f1e4e0f3403c4f218c121834307831b1e42) (ReplayFast.packedGroup 6 0x25c166887b0a8e2444601857890f7003c006801111d21e6445e903f118217f443d47f7801a003c00889052002231401088a51b2e153c4728793202611f42c24629801e0034008819f11d217f431488bf020600c40168011001e00345498bc919d518a6007800d002240fc460819f0bfa00c40168799117a36444748d830fee18a404b82cd203221ea675c54f202d21ee18c88cb118a00842c38585020e04147ea86490f2518a6007800d00221fd42fe8067005a00ac03581cd0c463fd409f8b870c52230a3fbc7f50bfa019c018802b0022003c035800d0a221884452854f170e230c25386298b1e17d43e3419f8e7e00b40158011001e0034017903f11820c640cf87f1078a0f741ef8795121e1e6447481110c5222f4120835b06ba08a408188d511a20e1c13c83eb0279067e007800d002240fc46083190f9a232c462802d00561fd43fb87f9120a243c00f8629033e3b244538799117a23a480088cd074a0a7478b8cbd10f603e4083810311a2163c4708be10a6615fc31f9045038233f409e835b070e3fda43dc8cb118a0d74761887b19fa118c6754ec38c163b0a78bc00d001e0044482806700d623942fd8547170a411c04b8a71114a3c5c2ff904b820e161a764c011001e003475e8c2b1222170463a419f8022003c00687f5120a0c64465802b004200bc1e283db07d20fb41ad835d11ba087c1d98c2b1ebe09e41ce85db0b8e22a40cf8ec88e7f1cfc81f88d8a08708a4081903d86420d7a7f9c81110ea0ef239fc011001e00344898ff3207a003c008800d0f2a243c1b5831907be065438b88cb118a019c010806b0e7e23943ee904b0b8217d45c28a890c4623440e68799117a34348269043037d413668681cd032a232c462802d005600440078021001a06cc0b3813d11ba0e1c45482290cfe36ec1e38fd4a097003c008800d208e1f1c48250498c4616da823c1950022003c00685d71d7a2e144538f170c46059c2dc4f17801e004400688a50bfe3c5a39fc795032a1c5c65e873f208b232c0108d0d208a23442c788e11ece117430385890cf219fc3238aa6a08b003c008800d121e0dac18c88cb118a008408981031526166c7d2835f0b12181c23d82291faa32cc0648815009a048a821c0f91f4a3f542c44f17801a004400788cb004235d465087bb0f6e0af478b487b919623140108fa506ba2084659887b1ec60f5281ec7171fe606543c688cb0022003c010800d0f3222f447485530aa219e433d846314cd3fd6008800f001a188c81e4ff39fea3fca820c3db074940fe016802f069518a61b2836b0c52236281ec8a50a9e23a281dc2e7062d40e635188c2969f0f3c5a7503786ee2e0a81ac5332067217c3b0503189aa135c5df502f830a06045de502d8e3e18343e8502b8c362c3a814c23706120bd2813c5ff17c140961d987b8a0471b241d450219502407e530901d87a2351c3e950079196231401087cf05ba32848038638a0370a7436750198a9e151c80bc8a5122240562f38578a02740343db50118ca6159a807c561067940363c9864f0ac5402e19e86550ad140260e3863ea00f066c5415003805600bc801500583f21962801c315050540062e08c750bae23927ffc6430c8a29f247cc7c50dda23e27fec78d0acd3fee34f88f49ff300c4015806b1d4712ac75184ae9fef08a44544ff58e8e23e27f9c0970e8a23e27f8c67d020238b27f7c6d9003d3fb654481fb03e6035c7f5c42d084a29e27f4c5d70f753f9e0e086389fcb145c2de473f91ea1cfc47c4fe38dee1bd40394fe18452191c1af810510193f7e1c28fdd81de0d1a7edc06f00da1c4a7ecc45d17393f5e35884ae9fab11842318a649fa70f141d34fd194223f3e2eb8bbe9f9b28843cb8a4506320d941c58389134626f47e5c10318453f262eb85629f8f104c23c4fc58c0e336a7e1ca670aa216227e0c1f915c53efe0c583aa9f7b069467e4fbb874e0eac17588829f7308443344fb78f1e0ce253bc1f314ed3ed61dc86e50f713ece322831d0f253ebe32087191f5e19e27d8c03b1f613ebe38c87d10a0e3ecc01d87d31f5e06a432086d91ef6204c44786570a0e100430484649f671c6436c8b989f632a047d44faf85b22c8a7d6c79306ba0d6c32380fb01fe299a7d5c37d06893ea62838fa7835229827d2c35d05b20d7a22ac55108aa16227d1c0c9063e0cea7d0c015002e00fa7cfc617166539ce1ba8e729f3b106c2b94f9b888e311a76ac0a101363b527ccc31307f13e5e2a485a69f2b0c4c3c34f9388ce16227c8c1d903fd3e3e36c875c9f1b137c799c8231e6537fe2e885d31bfd3e2e2a389aa9f13123c209844a9f0f3dd4530480b81f6202a7c2c4170a2a11ca7c1c7d10e3228f27c0c41b1eff031c2b34f7d83f2093a7bdc0a1013e1d827bcc3cd1eef1c843e94b098e0e2c227baceb10f253dce01d80370b113dc66598f6f902a012a7b6c2531ed7093c16782fe9ed3017c44e4f6788ba3d9633c878d0b093d8e7ac8f5f17223d862ed86df0f6d3d7e2ee8f5d876e1eea76bc53317c2389431e85dd1dad3d6e6508e2517213d661da8f558dc21ee27a8c3b50f713d3e45d87269e871924111867a9e3b1bcc34a8f039e3a1b3a779c5731da31054271844a9bbb13e475b4bf78b721ba66d9857889f313e403c89bd0dd20d9c4de8bf7126e28ea5fbcbf71d7a)))) (q (q (q (ReplayFast.packedGroup 6 0x22f481c828083b7076c11850038c1218d253bc42d084a29da800c72d0d1d3fde2c485070b0d245e56089171fed3fee1138ea50cf504060808587033a0482124c24902453fe60fb8ff783da29e27fac1f3063a0cf27aac1030241391e06a8e469e2f1acc3d84eed8e86406a767c5231aad3a567d7801e9d2317342b14e8b87ee0fcc3be880299d7153c6754e4783f2323c3c78ac29c2f107c321865a9b2f148c2544ceb8c26161a65ec815009131d63c88b84987f184c3ea49098a9e17fc2c349018a8e1e4a47ec5470b1123d63238649101923c62db88e98a3e1b32472c19b033a1f52470c31f0f252356192854d0f25234631f84fd0a69232e3d483488c3717343dd45298a9217342b2419f87c20e92018cb171bc100be42c81fe805b141c33c402b853a0f841d6402183ea3b3a008c61b08b21612007c64310190036006800f00220084482802b1202067c4848031005a00bc67588bf0aee0044007800d0a522392017c02f11d11a1606a8c8e805f00bc46885910b2623946cb88e0805f1824008800f001a040c26b89110d0a30fc4524021801e0034008802b1202067c4848021122231d4007800d002200bc6b588c1197a23a4304858d11c217047128e650f762c4c5d983b9200d23161148b8a8043003c0068011004222fc0cf89090a53244c26bc609178d008601088f1005624040cf890909ae164c47088e90a8e1824018802f170e391c47a44d7805633ac4804021801e0034008802f005624046b588c1033e242429488d1071623f4470842b0042235426b801f0db2195c3c685d7152d0086215831911962314010836703f22b0c6478e6d0c8a190c06b80cf1d2923f61c58011001e00342c988dd003e3fe47d78ffa91bb200435887b08a53003c0068011005e00ac4808d6b1182067c48485291d2123662eb87b68a533ebc47e806911aa0e2426bc6b3200501a606a8369192100ae016802f00560d2c46c402b91ba067c4848011001e003401588a900d223c470b890506d60c6446588c5006200440078021001a00bc76484d711ea19ac34a86910cda238400f86d716721edc3dc85c1077614a438f8d4714c22a042ef8c751221135e1b58319119600c4008800f00420034017822906b60f44466866d0dae1bac3db87b9003e0eec1dc87190eba1f4433f84d71f61385e008800f001a22a403488f11d1600c470b4069872201a4776889f10e221240fc836b06320cf419c81810786017415a82bd04a6401473686431d923c5c6d3842b0902072431f863d0c06178a78bc881102a012c06a842e9ddb00340078011120a07e41b5831911962314010833d06723b2477690050f1a19143218a7d015e033c05689111f4a1a1465988a50c061f4428285ac9ddb0604006800f0022241446580210dae0af41e1887710461b6c47e8b638ffe1f12034c1f906d60c641c888cb00423ed419e8339077638f45408b91103e21b442088851d9201a406a80c902a22d8c3c690050cb61b64202842f1b4e217c17f4ec987a60d740d387d49c7b1b8c7368bfd89b61eda034c1f900d22ff2681c0af02a12ff61b58fb500420c6419c83bb11961edc371881f106e0cf44628bfd01b602b47d28eec97fb157c806406986d607e418c833907760cf47da88cb118a00843da90051cda191432184db14fa02b47d28ede805700ac800806896c70c6446280210f263ecc3218a7d01f62ff259cc3b91ea92afe1e980ff81fe0d72294c8cb118a00843e887d30eba06a41e885290a5e2a0a47ccabf06bd01a6015819f121223e41b583191196231401087bb0f6e353461e8e6507721b5c03488f10dc6408247cc0310022003c006802f003e3054478806b9a061eda034c031005e1aa4337402b848623740cf89090022003c0068905005622fc03488fd0ffe23e2034c00d001e00444828391006200b4034891100d61a144528ba905bd1a16018802d20290b7e30187d50b4e0f140a483a680d70044007800d18ea179c452854f122501a61b583191196008406a8b83067a0ae4034806b0bb21754033406b987a0ae4732806b102a21c404b81c70785025e31f81270a660132035c8cb118a00847228cb303aa075c1e8885f1a8e0b7a034c0d5119600845c28567030a136c033c3c3102221d2015c011001e00341c38b63003e067c48488dd06d60c643ce88cb00d2019c016802b004200bc764813d028607040e6806b05ee0fac18483f1074e0e94151809715ae05b427b84c511e21a1413f8b39117a1ae43208719164619e42c788e511d218242308aa717912ce6351874111c238f4366468585ee00c40158011001e003413082410e821b3436b87630a4614cc461846f095101ae008800f001a2d8c00f88dd00d2019c015806b005e09e4141821f06b60f141d383a502da0ba415180970482131435187410d0a23842a28b390a412d8e46e802b001e00bc18a900316c609e434e83d704812d8e3ff8b629d9323741b58319001a03e41ae83c5074e06cc08848dd833e237448483cb162623a26cbc6090022003c006879717aa22f26c1c3cb06422a62675c02d0056003443dc38b028e1fde0a181cd02211cfe2ef87b68c530884144419f8e7e067c31483db07ba0f7c04b800d0022003c6cd88cc8c53003400780110c5224140cf85fd006200b44749001207e18d446083191d92229c3fb86230c42) (ReplayFast.packedGroup 6 0x1a3c1dc83b512ae256c6918d6904753b167658609011211cc3478575020630ec4a7895b01c6348c4494baf811225dc76286670cd210fc239868f03c2224c2ba80e3175d3b160328ec50ccd42a662f898317a6257c05480a70b821edc36b86090fa21c5c3c28ca512f5320e20d866698bf317c75580f9010e02140448667083642c47778c8312c642a42b887c89907029405185470ace031c06a8c82a16319a4333841b01f20294051820b2162258c2a390b38ace031c09f8baea16310fc44980e9215315d47a38aa49d573aac61b89730c12161c2c587d10faa42a4693821f128d42b659a89769d572f4c4af8c3712e63aac348897b215a3a5c4b18ca50ae542b685686090b0d32962e08ca4a15b182461b89731d56151c4b1843f0cbe1a444bd869717a6257c3e8871712ee1b3c8568e490ae942b64a980c7215a253c091c379008e048a856c7cd01de038c6ee8893053e256a755cbd3186e01944b78bd70c121f4438b858717921e344b189770ae6106c2258bed14bd2f4e61b8973121a02a405188c908f63aac4b78609215a1a8c34d895312f62f4c2c585870fa2114c3c685530aa21c7c25384670836222c32d81ed10112f4e61b89731d5642b43518953014a028c07c90b106ca0de45e950b181f225cc34d897b0d46254c304896f121a02a405280a30132021c04288c90112040c4a7813f018e041c08290b108363bac25384530b0a151c3e889630e421c7c0778a611dde3fd440450b1818e021c04280892162159c4b180ef1dde07e485050b1921a0264464878d0aa21f4432d87210e3e07b453250ad9d5618244b780a90146019425684af08a6104c22790a90b0a162c3c880f9215a42be66d894ea15b02940518087010a022409f8145018e03bc777833d03f20e1c4a950a9814a028c042836506e2253c852c145028e02fc0884eab986e25cc05480a30d2a2b64256896308a638b62a386090b0930de05480a30c123aac621895f186e258c2a3858508a612b43538beb12f5310e48680a9014e0264464845d170e162c7b2878d0aa6154438b87190e461f5433e897b12ee06943758e2d18861e12755c96f1d56170444690a5130530de3388c870d4e11144bd8c371f3b1c647b24eab8c1225bc3e68085011218ac8548f9d0c82243404c88c90cae196c36b82bb0f92260c5d98faf19421b8c7558b130e4a017c540889d14c206944728cdd215714d431e50a9810e021404489630a8e161461b841b16fa158c2e185b712d5429e16e8fd4a14b18244868099119232843db8bb31d562c4c37286e30e4a3b0c54150a381de15d2850c65b0f1e0cf284fc4ad1f8e12ba84ec9831f5e25ea84dc0a7014a0fca84cc6f5087a1b3428e8418a12f0c543c150778d2e41da4a3c791128d42560c88b73003603d2849c29f0da5424616e86091d2e151c0d285850a122dfa45dc8131175423e30487d10b0a1424233508d8b8e180c2d4508b853a1d1c3674f7785a23dda844c7b70f761b7c1db8b909fe33d942c2858b0e461e342a885531fe1421e1c1838500a142160b08192a1070bcc1f280930e9d38ee2aa8e3aa103061c0b64a758c0631942b1842d08563e5c3ea8e650c6a068416e8a749b8b16b42d181a102f2371283fc5790cca0d2a5d3c6e3174d41f6400907d07ee072c039507d90020c4c1fa507b9c4a18d431c852702fa2a0a83cc7ff062a1e2a83bc69d0e2941d601480270cb941ce46a8323101941c607480f102d93f967f285b8a0df253c00a8017002622fa836c319191141ae29885d5200541a6833835b06ba08a40818998a0cf285c41289da9f4312745b94eeb88023baa006c00d1f412c260068b089fc700347f14d01801a340265dc00d1975398e0068e629d0700347414da1801a3682046c00d0119361e0068d869b3b00346ce4933801a24ca045c00d011500fe006803e811f00340474041801a0102021c00d0085209e006882699a70034669470d801a1c32531c00d14c52de60068b78965f00345974b7b801a2dea5b6c00d16d92dbe0068b6e950f00345434aad801a2ab255cc00d157101ce006807294e70034539506583160ea27f6cfed1779418e3c987b71a9a10142ed85d715194186278844aa0bf03b42cd505d8c261f4282dc58f01e5416673b8b90a0a7163c09f504f89c6132281fc2a90595405e006904f0fea023482988a7207e405c82b88cd11da1b3c38b8a6ca0af0b041505017a02e0d12829d017209e1fd44768345068e00340458893207e1f240c89053078a2c4c4895053801a0e9c1d2816d05822a1a80bc00d209e1fd4476808d06fa0fa480b88a720a60e943e490071105414e00683a70116224c829818b02da0e94543905585820d2a829c00d0116064407a85e7114a05b430183a71876229a828c18d07f1413e81f87c4a09b063c0e85047831605b2822c36b1801326e1bd8c9a9f4f13f47d3503f919a401e00686f3116e224c53986f90df61bb4021803d011e401c2e085f1150e0644488844f0a8222941a3834b0a92085c1388563095210ac4615007801a1bcc4498a730df61b5c3e387f5200d40e60c89021868e0d2c1c18216a00f401c476501983220d1a803d007114e405e5ac8912a00f401c1bd8217069606440c487c707d20e9a803c00d116e010401e8347068a36b40c8818903d2085c48887c7074e197456083ed0856)) (q (ReplayFast.packedGroup 6 0x26442f8ce6985f14ac38f875c9833193444683e90f8d2f160448087010a3bbc18c80a7014a0fcc1e28a9912cd2ebe0448087010a10847778bc5175e0c644b181130d0a25fc486809911920dac61e8c19070e254c0fc833d01ae033c2af87931d6220f4425810903923e9458f8a6098331a144bf8089010e02142108eef06d630625d7c9630c122f2458983550a8e1824486809916261f443c98641175e42425e2c089010e02142108eef0d0a25fc1b58bc50112021c04284211dde306605380a501460c6460681e903f2254c13c821f18160d6a606c319014e0294051833d018e0fcc617813c978b2f144b386090d0a25fc2c7895f1bee15640898089010e02142108eef121a0264464838712a607e418c9045067a060477280db106620d453e822106b60f441e98ee2978b1a144bf8b0f12cd202e07c8c0b06b910864bb8c9d0842260c5e2897b0db2202c38b875d0c5a1f425e2c80b0e2e2f143e98953078a0dec84d480b810a021c0448421130632742e3896b0b821f344058c0d183216da606c6c921920f14873480b8d9a1b3c40591070faa30ec1e28c0c993b10844c187b70dae1b6437186e512ee25ec64e8e65211a0d941f4837b12a642f46a2895aa17b30f4486809911923d7c53683211722351c659508d814e02948854f5782d616e26a2c3a5074e202c3668bc58e2e1cb45f28972901705240438085011212c484690f512d51086326888d0f923d5c4b180a5014e2f141f9837b12a60fe43ff897b221a253c486809900c223244058d4503ee07b41a580f501820e9c4ad8a6d169e3de438f84209a8b029c0528bc507f21ffc4bd86d70cba202c886894f0696031c860480b8dae3d5c4b180a5014e2f141f9836507f21ffc4bd837b221a253c326890d0132018c46481e9042e19640f1878d0f1e0e9461e895b14da0f2c7bc871f06ba202c5304bc5a21a253c7ab89630c9a22346a286d70f8e42f41f4897b068a2f140f486590f1a43042b3510d814e02941be910b87e60f14864cb1312cd3d5e7ab90af86fa3f727abc94f17ce193444690bd12f642bc20d8f5721831a144bf890d013223244b3860902063bac1b88a931d8a336c3e881210f1a154c4a3871f038a430432c50af929e2f9c32b878d12ce1824549509d8c82195a6a2c64d18b722343e44be78c9a22345d046858f2e2f9c4af868512c625cc4b3860908ba316c2c890ae990f0c646a24c5b97ce19343428963190e259c3e68089010a18ac5e180a7014a021c0328573089610542db896b0a9e41b462d8956995f006c0794c878ffa200484e4be78d0a258c3cb8973195e25ec38c89730b1a2f9c6434d379a6e158a342cbcd010e021404490c913063174777910b06ca0e241c58684a21743244c187fd2213029c05283fca1934324043808501123ebc4bd880122120d941bf838907163bbc342c953129e0c643425109814e029462683faa193190405480a70e2e1c644bd88010f0e1e2436b86b12191441e0438085011217f4301896b21ea16e2882c4df09b218fa881cbad0e4d43d626390f4a203190433d50ff83c2085a87ec6dd172143ee3d28572a1f3029c051828303c20a0287bc2830502078410d50f5810a018487a8019053e05aa87ac08700c6224c0b482a0a1e71c843b050f18dae2a82877c54f0c262e1a876cf57067543ae2e985d1150135ce21f8d72a1d300640b550e7874a0f2c4ad50e58faa438e0d28586a1c30dac77750df8e2e313286ec5e10f75436e2ef90d9884e158a86bc0a5014601840a38145017e03da86aca670cf9434e333866d04e21b02868c5a30f6e12c436b86cc994f329c4b750cfa02610c2866c7211a853aee2858ebaa197082c1a54b5f88362d7a864cb8112bd2e0e3e8871712ee1b3c2638b82a18f03d41a544fd89fa142c3ae50c5898e16da861c72114c12ebe2a38587121a02643e887d50e421c7c0d28baea18329840ea880897070a7c4494b3b86ee2e0c06a8b3aa17f071431c50bd8ffe1f1a85dc5e7154942e605480a3088a12a285bcbbf12c542d60b483aa9937029c051808704820dbc1b589531936255a859c6e30f6d088e4648099103e24348598223101933ee1dd8cfb068142ce48680991192207c5c8880d105e0c74858c28b03bd42a612082789eeb038c2cd4f6982f63ca67b485349137226c29a4eab8b9a1eda62fc1690b79308605480a718412e3e05380a5171d30de691823a983b17042b24bd3814a028c04290a495b31a5456c4b5d863a3ca2587cc3712e62d7460e869112f61a5c4a98eab01f22f4c4af890d014a028c04c88c90206041c082894f028a04fc0638c5f0c1237dc5878ec514c9317e1b78c5e9d8b0f4439087d898bf021c042808906460df47948eee983b3aac07c80a50146021c042808912de18243ea8c5f0f220d44081894f028a04fc1be8387018e30747774c5f92de18245e9895f1d561f543e882dd034a243404c8011175f298448688c9020a0d547ba4b5d97a6257c61b89731d5602245d7896f17ae182462f89630fa21c5c7628b5d08e53b1607c80a50146021c032868f0ae6112c081801d129e08ec1c3814498bf03e405280a30a8e10ac8594baf97a6257c61b89731d56243404c80871192317c4c190a90c121f543e883c5034a1c5c16e8baf0dae1ee43db81851d8a258c2a385df0022161453084531502) (ReplayFast.packedGroup 6 0x3c6534fbd92ae260a771d02d121a02644648ca10c7a1f4454088e52185382600d816a9b6325dc0078a8b12dd32a6007896f0cce19b435782710b2a435a64dc7f5171d313e1b78952981b03e474b495792ae23644b14bcb81aa0da419d4ad986d22fa24abc00f12de2b644bf8bcb010e1ab44ab80a701460e2414090f904812b66043808500c2022456c8eef181a30d468d896b189e03cc6d9902512b62a6c1d385fd078a0f6c3ea8986989f3034007896f186a15e4222879d0b3615d2619c60d166530365e58387001e25bc5e58c33040a255c64d81e90112021c0428ad9181a3bba619c089010e021456c8eef12ae25cc5e5800f12de243405380a3013230cc0638387050609e435486af043e25ec4af853306320dac3ae833b06be0d6c1d98fbc98672f2c1c3895712e62f2c007896f014e029405181470506163c354896712be25ec22e8533090630d45d14bd781de0e041a44ad9801e25bc6b48bca92af1e6456c895b1796003c4b790251ad2255a5e6c37b06892b664c38ad91796003c4b78697014e02940518087010a02245e689670f2e25fc587859b02220e1c141813d03d208440638eef06d62bfa5e6c085011218ac3db8087010a02242e085c7153625aa56ccbcb001e25bc34b8ad92172163c2298967129e1e644c3860919b52f2e4a9890d013223245e5897f179a25cc114836f17ae19f43dc87b70f1e19245ee85db0bba207c7f0896697af0dbc1148bd712cd2f7615c82b504992f5e229800f12de243405480a3013223244a3845d12be1114253858f129e2a4c081860b06be0d843c78323064a429c33d4bcd98662f2c4a987b3121a029c052809911921f343db8c3d0bb617745e6897b100630bc8668a6115020bec3b1862d17b92f3600790ad12dd2f2e5e58bd717992f9e0f0823a97af003c4b78c7f12be2f5c5f3897a97af19c4007896f0d4a02a4053808701121e543d08bd69797003c4b78bcb0f2e25cc627897b0d4a20043d84c4f801e25bc63f895f17cf14cc654875c97971e9c3ca8be712f6261c3cb8bcb12e52f9e007896f0152029c04380890f2a20043cb8bd78f161e243758752911b2004704400f97ce003a04bc1e3042d003e0078987111a1fd404b894f001e261c04380850112260c5eb86d91b623bbc771838712a62fd46274ee3801e261c05380a51dc6407e1ed83f29ed7163c2534ee38112021c0428db11dde2f5c4c186d9204a256a6d8cbd713061b646d84e7187b6426a71cc0ef0af130c6618857897af2f5c4bd4c19853e1b3a5ebc00f130e1fe4446c97f111a260c60c8bd71b63003c4c38c4f012e253c56081e90f6e175c4b18ce781de0d2a60cc089010e0214777836b1306025c4a79109070e254c0078987126e3062610c58f0ae92fe61c0858f01de34a2446c64d111a1f1a5ebc00f130e1b64610897a8c671b645fa409797ae260c319897b001e261c043808501121fe4610809717f23bba04bc00f130e1e544bf8371001e261c319897b0ff22e3c4ad809712e6029c05283f915ee0f14412895298b732cc625c4631f892fe6812895b0ff22e3a5ebc63312f6003c5fc89868c67025c4b9864117ae260c36c865708362f9c4bf8371182a17042eb89630af2031c4b38103024218bc3198a930b161d7433b894698332e3c4ad4be7801e2fc25ebc00f130e19344468bc58fea1f1a5d7c01d089d1a1618c835e89f310ac61641d58c8a075432c442191761caa111c0c7068d025e619800f8112021c04284211dde1a144bf809911922ebc4a78377012e254c0fc800f0f1a1e44802865b06720cf45f482bd09ba1014068805f10462f9c443886f130610bc36c80471ed6369a007c22312e60224043808508423bbc04b895303f2243404c88c909f2260c6a68fb51c7a3ecc40f800f0f1e0c7c802880d0db2385c4bd8c4b12bd003e46480990d0a25fc0448087010a10847778baf129e0ddc27c89831f6a353404b89531c7a207c7d981f9121a0cf43c980c9001d13e6326822317ae1a144bf8089010e02142108eef012e254c0fc8baf129e0ddc27c833d17d2031c4b187c91ce215e227cc089010e02142108eef012e254c3c78be72009088e0448087010a1084777809712a619345fa86d70446316c4c1422384460224043808508423bbc04b895317ea07e457184dd0c822ebc4a7890d013223246a68fb51f5e3ecc3c98b9100be0c7c53e889d0802385c33c87231c7214d40e2860f0c79088e0448087010a1084777809712a62fd40fc868512fe2b8c26e8baf129e0ddc3208ffb0f9a13e43c8840506720cf415e80d10192088a04bcbaf129e025c30687d10a12336c4b340978d0a25fc0448087010a10847778baf129e025c4c18fb51a9a02644648c190dc62a045e24c9d8e4a1f4c16c9100978b0ddc4868099178930666a68377121a026446487b70bb62a045e2c319157e407a04bc2430112021c04284211dde1a144bf8baf129e0ddc32680a7014a223418c8abf178a30641fc87ff12f6025c06380d50192258c5f38c2f19ce1d7c64e8d4583f60ad419c4ce78112021c04284211dde0c64342897f175e253c1bb8abf121a02644648d4714c215e47588caa812f0224043808508423bbc18c868512fe2ebc4a78377157e243404c88c9067a0cec0fd8be7185e32743af87631a8e36c4629817d030a206404b4c9d921a))) (q (q (ReplayFast.packedGroup 6 0xa641d24aa594ee16fc2db818b09d617ea53bc50d09c215024c3cb7d0b7e16dc0c5898389de17ea4bfc54720d925ee0078015002e004c482497788f225ce25584ad09d2113a4b7c04f0505259e027828080c7003c03149638db228643978a1a92a734b43db447d8f1a11f23a5c24312a501e619580788e93003c0c480728bef1d2404a874a8be717cc03785f692bf153c6ec495b998e3aba4abc78f20e5254e3e68ddc929f009c7fc493f804e29da486c03b1fa901e63e68078896b12d484c48c9813a376a449c8f31c6921e637f8f9a882310446f1480b8a3e366a0eec0a11f4d029e01d8fa8814b1e547e640a38562077204cc2e91d3902260f19056810f003c00a8013002e22f2042c0e3018901960078b2080c700547414061941e296474b8a1e801f0224043808500c63bbc007806106d2253a030c00f06ca2a944af806112fe164c5e9400f8112021c04280631dde003c4b78aa512be01844bf8c7f12c61aac032838b129e0c6404c898312ae1b5c33481e917d10266030897f178602063fe87c680cb01844bf80a7014a01944c187fd07f90196007896f154a257c032896680c32a944af800f12de01844a986af0102258c7de809881030224043808500c63bbc1b5806112a602044c180a30b8236c2054c5fd1875028e007896f154a257c3578089010e02140318eef014e028c05481e9050619ac1c3841b1932253a054c089010e02140318eef06322a944af80a7014a21e419e894f018e0e1c4058d088103003c4b78aa512be1abc0448087010a018c77780a7014a028c4ab85d70dae020418c80a9129e0e1c141828103d2087c19e80c715763422054c089010e02140318eef001e25bc06a8be90ad207a420d866e81030224043808500c64382030c08100c202a44c148798112021c04280631dde31d45f440a99886259a04ccaa512be003c598896e80c3020404c897b00c2256c12180a91f7a003c4b786671dc62b7a054c0631bb9026605480a7194e2fca030cc9b010202644bb800f12de2a944af8c291516199c636806081331d54040824300c6003c4b7808701121d444bb8c291e050206044808704862a944af800f12de1a9c34a8081130e1d444b3800f12de2a944af8063161e25dc24e8c29127d0206007896f154a257c0448087010a018c77783750d2a25cc05380a504520c641ad83c50102260c3fa83f88103003c4b78aa512be1a9c4bd8089010e02140318eef06ea1a544b9831904520d7c1ad81a50f9a243404c88c912ae1b8444986df19fa3d0c5f1867f0c8e353402f881f1502223c7f0887908ca02041ea48938112021c04280631dde0c6c552895f001e25bc1d98c2b1d7a0cec2e08963018e0d0e222857880c70d0c4bf8063189e018c1b28aa512be003c4b780a70146084435782828687003c4b78aa50686257a031c00f12de2a944af80630687259c62e898300cb1aac621406380ca003c4b78aa512be224c043806312ce2e0c38b897718521b3c5ed84450cda082c15083db21362e3c1a18c3097b7259c5c1871700ca003c4b78aa512be1a9c4bd88930d2a25cc4bb8c290d9e1c7438d86af12a6243404c88c912c6151c1148bdb06fa253c54981030c1616241af8c5308c219cc8394bdb801e25bc04380631ce2307c1504b8380ca003c4b78aa512be224c34a89730d5e254c486809911923d0c1148be30cfe1e3c7f0846306be0d6c0d2810318a6253c1e3837d1ce2256a449c00f12de2a944af86950d4e2f6c4b9406592fe2a944af800f12de259c0328987161e2e0c222843912c630342cc854711260df41058c8280cb003c4b78aa512be02a405380a50146018c0328f81095e199c6538c290e222f1485d87f50b320df41fe4f8192ce3b8c5e28c4313053b8e007896f154a257c2228061883601840328f9d0bf530364bf896312ce02940518b0f0b320df40708c0d027938e61e58dba9887255c36b8aa512be003c4b78667188611144b14c83801e25bc3358f810691310e007896f12ae175c36b8c83177d307e1058344966b031c2b44aa5954a106c59a8c1f1c7225ea60fcc431306255c36b8b350152029c60f4c43a03e2cd64bb89871dc625ec007896f166a25cc6218966a14f180c848c5c70c693b8e29990911b62260c4ab86df0dc23b8c3048966a12317048018966a03f2a9420d8f9d1f7a2b7a7cec5c112ce42ec85b4c1f8ff2307a71cc53309061e644b9845d12cd32a61b5833a994b032419e4c699eee43ca5f8ccb10b6d2a965528b83801e25bc7de8666954b003c4b78967154a25fc352869312f625cc5f8845d0c123e72552c96708f6003c4b78087010a018c044879d154a1a5c348897b195219844bb8799130e182458785950b36329471c8eef042a01e400c895b21262e0c6344ca9801e32a44b74fbd985225da552c00f12de2a94654c9770cda30a6007896f0dae1bcc7de4aa5a14e1e7423d86c1001e25bc1088c2912ce25cc22e90a712f614cc007896f0f3a11ec3608211090e25dc138866103d242444c38089010e0214777879d014e029418c833d154a260c563901f12b52a96007896f1516170455285e70c7e32a408d894ea14f259c4b9845d001e25bc3aa86a9194e254c1b790910cda07a4114890d119219f433f878d0f1e192475d8ea50e523f8445a5091801e25bc621c6091885423600c80f2994f) (ReplayFast.packedGroup 6 0x3da11fc23f1ead47962a38ebd1389478e505854714353d5e00c81e7054a01b47ab51e19f9228228efd18b012a024c53783e4a3bb37744f151b3a36628828edc9db0a8e27628ecd18b012a024c00e8019089e2df4037816b23a60f928ebc6570f6e47562eb8a04a3a718842dd51c78bfa46428c5c09523163f941d191c70cc6474635486912359466e2fe90932335473e5198cb5239b196c4e691cb83f226d28e3c3c507b6471c2fe8517212646428e4c3e907ce1e1a8e3d18b1fca0e8c00e85b7096e1314225869b0d6a106c04a823f03ce07a465a865b1465471632d8a38a3870e0c875519fa33e291a8e0ca39148626ec7e089d29ccf399c52c51bfa3763ebc8dec609142946ee3048a16a37326f451d8a450c6627528dbca530c12286a8dac45d143146ce4ff8a1123632f5452251af947e11744fc4cb5996a28ca8d6c23f03cd3f467e88a20a347079c357823ea317462c8d184c5234d46ae3048a18a353182450e51a7878a46448ccd1991431469618782caa347462c84991a1a33a16da8cfcf83149946762fe919b878a46428ccc6091499465e3e49195949628247e78a18a3270d141a5838101e946463ea8a4ca3171f243ca918b0cc646447f28445088e0e8c0b087990d82079c0398261059546468c586630c4202543cc91910d5e08fc0f383a30b71464600e844909c616da8c7c3191529462e31087990d761ae44c38fe508820e8c0b0807304020b2c13081e6a30312647d6c4e9089139767d6879307a239727e5c1910b82004c00b918b2302229c1908c2b11820d1c1be837b20de22a48c683cb229a1e640438fcb1225463654c9140a317062c1d3918b07b645328c5c06d03160eac151806f074e0f142e080170f6e1f4c36b87170d9a13240b083a723130f148c3c7d5230b18248a0518394ce0d6a8c0c36506d60d1c460517f8dc60af45414e959d2a22da8bec073097e36728bdc6cf1ce2298a061c1b3018604428bcca430b9a28928bbc3c7079229828bac21122e70dec1a6514d802a45328b8c6d90cb145be18a869d050145b638287c4a2d73f9465885bca2d32efc2b185491425459e8958072a2cb080c62e432986521e4a8b1c75d22c32d7c241515f841a0d328aec86b05f937ce0bd88c8829b05346f9515b96fa12a2744cd4d16723a228acc84102a1455e2bb8aa901e545561848278a2a7131c3665151802e23328a7c2e50f0d4536009801711d9452e065894ea293216440f51478e6a1fe43f85145898e3ef28a1c0130085450600b8013002a244a89fc815009944f62798072a277064407a513986f2011c1275137858a0c5a89ac50f08e544ce109834485c70b8c18b513189e61ff489883f907ea063c1c58073058633d41d4513189e60b1c039912f83160e9a896c38907ea0fdc187818f00e544ae0758346a25317342d551278efa1dcc16551258a923732891c5b90b6e058425f8072981b170c6065121868a1f1488fc7c7059213cc387511d840a19aa88dc7fd197543ae10183449bff3de48758dff0c2f1c7c30b87d09bff0f3c7ac8dff19664222875cf791eb21f5458b8619196629848759088a233014425351178536005288ac7c50fea3772889c36b1389444658487c8a21f0eac0da816ca21b1b6468d510b8fe61f1a884d0710695441e22e861313e143e63e98b1716fd43d614983a4a0fb038c610400f801e41f2843c00f210d2c260078b089fc7003c7f14d01801e340265dc00f1975398e0078e629b43003c6d04d9d801e367200ac00f0029004e0078012802f003c00b4cd3801e334a386c00f0e19298e0078a6296f3003c5bc4b2f801e2cba5bdc00f16f52db60078b6c96df003c5b74a87801e2a1a556c00f15592ae60078ab880a3003c0284053801e014a558c00f156101ce007807294e7003c53950f3857a3fca823c3ab074a06d482350e78a96153453350e183f62b0415e8338a1af1a6c39b846f0d1d43265168c3f14b1430e00780630026005c00a80430d1d430600785e90bca01ca85ec7c521770b241a54ef1801e005c7784cb9801e18843118cb8a173003c6698710a16f2e7c3c7835ea15b0b241a6509b81d642661be8346a0e73a5c30485470bae2ecc3db85630aca18e465087d50f76137408a82dd057a3b7a82bc00f14e61b3a77ac00f002e3bd280fc18b164120760de881c9ff3116c29384869fab006c00c844f00e2086a7e6c5e50b793ef636986cd05da0a827d4c00f002a004c00b88a69f4f1fac3664f9d85d60a827cdc00f0bda34027c0c00f0ffa398a78bcee30f2a273c4ea879713961c645d989c49e07003c2228ed30cce19ac55484f3059201ca771c38910023c5a757c01d09860a8a74ec15b0b7129d663285c30a921c6453a4b2183662c82741c1bd1bc539c60b083aa9c6b0a5c36749678d6a259a6f1c1b50b71376e114822d03f9376629784290905340e2d585a30346340a6d8c3df07ba3bba6cdc5471bc9329e0dc80c4993738ac3c44c998a1a3c22641c3cb06420d8a63fc10b011531d66ee89be98e33ebc4e74c5d846a09fa627c7d50fa2168c16e850516fd310e2098b7098630c844df4c2989ca132a606c5ff0c692fce4f289df134e18cc4f04bdb93be07e44d34bd38b7e16dc0c5816a9787105c23c4b8f80da17ea5c1c9e50db2277a590c0c302d52c3e2158c70801b003c009800c9577)) (q (ReplayFast.packedGroup 6 0xd2c6e09067177e27341d989d8a3cf147c00b51a7a34e08fc91e85af23ce06f492583e50fde24ca925cb71003a202c00b523da34e08fc92592510ae210dc93a9283218249540498091037206d491e9270a4b728dc520864124b54a165ac8a58a47b48f47434d63852a358c00a52838d624a0634d879aa4eb08fc8d3924b24a210dc86085e7093613bc7c485c124ea0f7c1ee927ca4ff005493c527da4fe1d1400a927ca4ff3524743927d92f6004c45b927b982a007a93cc97b0026021c93bc01f193e22da93ac23f234e492c24d84ef0e5e297c22790c124e71fe47ca5271818a022a937c9e9148620944dd524b89de492a92ad1f507c9453e179914ea4973b44925844aa34f49548d3526da3561f5292ac7ed24a949ae00b9269802a485292ac23f24aa497e00d84152489495692a823f2182179c277844b0936497c93185c124ca47c2933c799196949963fc873b1f29498e9308cb100264912930c093036a32c42df525f847e495424d90c10bce0bcc17582e50fc21e643ca87870d76485c92ec20d0595496e51b8a55185a293a92ac23f16fa2dc400d87e724aa16fa92bc09507c949563f6919ca4a72efc502525196e22df4925c01b248b1f9c2df51f1949646868fc87b69bc71edc52547e7831606d40b5423f878a08fc8d092510fce198c8fa8de3087e3a0c8f89245244e023c9295245a3e247d454d9123011e0a5c36782cb0eda48f63408750a3e31fb492a4de3a3421f9c8fa9251047e0f148f88de3037a489c9228439247949166f181bd234247d48f8823f078a48cc366851f002e494a6f1d1f123421f9c8fa9251047e0f148628a9b0b6e378c04788ed24661a54353808715e2007a8f8c3db24a11f9e3f391f11d06494492b9245244e468411f83c5249610dc91e524b9da216f41d186d28fcf47c4741925124ae491491391a1047e106c3f387ef0c42297c36691ef097e3b443cc849d010e1f0c45b864112f622dc9258574a4b346e45295257a4a2468411f90c51536448c14b92570d9e437c4765257a342494492ad123052e1fac36751f1a4a2468411f83c516fa47c462f85b724aa1b343f7851f002e48f292ac2f314be0232928ce83234247d492883e4a4a7004c91e52519d06468411f87ed23ea16e46b2816b00da3e7436787eb07c9493e0098017249e24426b2cd650025493e7e78912a44348cc9108448a49b4314488808f2282151c20d8fc8a497005c009865b0cae1b6400f86b5115207e477780f124933e5403952478b6e16e4768918b23b149168fa91a0a41328dc52b8a5524122902921c371132d34ce5be8d330b7948860388fbca3cf0bcc36651a18f9208fc8d091e7244210fc920d16b247f05a4466523d960623b2910c23f23ce0f1491091c724772a6c90d85b6a44f004c28b8c5ea443489c20d83e12442188400b801312f645047e78910a4430f849138a9b243648828f3c7c923cd48e651e8719148d386e4fb89b5147a286470d899aa46f1eec91ac5d7141104b60968278a467138c20a8448a463279c52b807913a1479e91391a10cc60f148b5814923160d2c8f383191399419e83389aca45f276c03c89c4a45b03940624e1b88ba386a5a2cb45119d48ae8ed89db24532a4c4c65227812632c48f851eda3da2732912cddd13d52b7656e88daa34308fc1e291a122d605a490d85b707b6471a911c5fd0c56361c28f8511087601cc3cb879f1f2a467a910ca6f22a1486e6588415011d468674191a107ca467490d4bdb97b626fa90fc36b13a948768c5916aa43702545f85219882611ca8d0c7ed2341485e4e689e314963604812521387020d1a8f7c49b09d214fa8d0d1a122d606d48c585b709c610548f751d38026007a8d0c23f23a6484c5be91a0a4272df48f88a6f242d474e8e98b7d078a0f848e385b6a3a708fc9098b7d23e20f945be8a6f1a66474c90b4d33802e004c699844ea42f005c90ac0131199484e5be85b70fda4846048920f812a18aa906c1e904f1462e060918aa3af32d45258d8123ad482e6c087b8a4133ebc5275207a3ee2932902c49b09d211428cdc4e90f0d08fe11f8e83002a47d48cd5203840e0b2a8cdd19b047e32c42db8e83002a0f848ce519b847e3a0c00a82eb00ca466c33181e6a40328fc4db899d118a286a8ffc7b913be0ecc4e4519ba3ea02448cd801d003245ac0b5918b00de47be8ec844aa33708fc00e91ef2336198c8fd91ff002a059c0de85bb196212fc14f84490d9e1a543538750a3ff0bbc8fec29903cd47ee1f083e30029466e8f7823f16fa466c2db51f99b02292a8cdc1bd002a0f848cd51f39f5e291a8f7c23f23e6198c8f78cb123ea00540de91f51bc600528fbc7d50fa646dc38c91baa3eb0bcc17586cea3df47bc8fb81bd23e947de2dd815b23eb005403282eb03cd47ce00e844f16fa01bc8f7d1ef23e306f40da85baa3df00640b585bca3db01e44f151eba3a237744f589df13c23ebc4f2518b831205aa11fc0932316025411f83e4a3d31ab48ee51d19bba27a211fc23f2316025404980190c4229c42db8fe5096e05ac0368189030e0a948e891d9893a15d25a1c31b1685474600e844b0cc647443cc879523b21b028f3ca4b23bf27345a189e2a3b3079c3f0826504c20ff211fd18b012a024c00e91d90cc6477c25b84c50a2e112434a86af047d3d5e0a18145031a) (ReplayFast.packedGroup 6 0x1fbe3fb872f0fde13bc5b890c10896126c93947ef8fee1cbc11f8a710fde126c3fc87f11f2a1e1c311830d0d9e005415052e393be2f6c57189e0a5c316e4923874901824b7e743808aa5bb462c1a552db943e290c5c389fc986308b453e8f5a976b0c6461847f78fee1a6c5da879aa5b306dc8c547f78fee4b5e5bd844c8fef1fdc5da92d58bfa4b4e6c98a4ca5a30dbc4da52c9a59a4642646c3cb13d11fde5da92c30d361ad496184a1093a261c6b18571149a4774964837d028f051c64687f6a593292465a92c8a59f0d946d48fdd1b814b361e589e2a58f293496392cb93d2295450f89a106420f2c6d48a98a58f29246d48ed5258d4b266d489e306420f2c61d8e050f2615fc83352c7968a278c19083cb19c229b47028ec91e362c5c1db8d47006e2a0a962c5b71ac62df2961ced1089613bc2db520783f2274a5dad207176a4b062f38b70a40f1fbc24d823f0ff2481c91e873d24f30c343c3523d8c42188c93552078ff21ad425089870fe21cf439d876d1ac632c42f485710b7e030c8a7919d03560fec829838ea33b004c0b5514fa15e33d41fc4d638b6e491c0498cb08fdf1e64768844b089a1afc03784e909de3f3453790490b6e05ac009873d06161f963ef8786847f08fc27787ef0fca358c20a91e7229e10fc3ca919d00da35b42fd514f8fde358c8f3823f0b82481c2f391f10fca358c11f92070ae20074359914f0432488e1bf8346a29f08fc90390c10fde1f946b191e724c2105420987950bd2007400d9223229d481e3f78d6323ce1f9411f84ef08a21ac42e08c6f23e146761e2807302c2471c2df4d638fca1fbc11f84ef1f4246746b186630d263cf486087952479358e8ce823f09de1f947d087ef08363e24227844b0bce430424d869f247a0f841f18d491ac649e28cec23f09de1f947d083c5233a1a4c3ca9206a4bf0054466519d847e13bc3f28fa10b82106c227844b0ae2179c35b869f233a47063d38346a33b47e43db91c09f431a94358844a8fcb1fbc11f84ef0b820f147d084150826479c930919d0cc610e49608a8716da4b0c00b92c50a8a1f941f682cb074616fc2fe925e8fcb4ad43f28520a58b2dbc960cfa1233a10fc3f791e724c2105411f84ef25814b0e17582e505954b061e285fb02c216fc2fe92b52321453e2df83a305961dfc8a752bf8b7e062c2fd519d8fde3e848f3823f0b82467495f85e723e1479e20a86d323ea297c1d185bf037a479a95fc23f257b170495dc41b257328245df8a18a56b0f843108016a33b3e8420a87ef047e467486092b30fde0f6c95a879aa56f0dac4e452b5847e467420d87ef1f42105420990c1086e49841ed801d078a1a741eb8313002e1cdc8e385bf0a420e8c29182cb043242bc4da89f71cf6266a959c2970da546765b7919d130d4aae5088bbf1441453e89382cb229e1db494ec521002d46763f78fa1082a104c902929d037a46748fa8a5f0e62005a94ec3e107c6005c310873b0a413e863f7823f09de0f1494e90c11f424aac95892b30d2e48f490352b3847e4a747d084ef25564ac43f7844b0d46179c86085c1247a47c2616ca3b14a630b452c52b18d521ad422552ab847e4a747d087ef0b820f1495583d707b24ac422286c12566353c8a0914d0c12497a959ca4d2356497a930c1bd24c14ac611f87ef253a43042e085e725561aec8f892af852e1a0436752ab847e4a7486085710fde0f1495586630d220d2c18982cb052e2924956cdc1139a28f48c789b4a55708fc7d0928189de4a0422552a9943e274c64389a09a9318843a28d48a54f32d4952d1f92547195c51952a18f321aea94fc72f0d9d4a7611f8b7116e61a547d0879aa5370a4c466523da3ea0a5c36786d3098a1d428d3c1b900193e861ed87ee9f372efc48847ef847e13bc8d38663247a47d43f7929b1f423e6c34986ad0d563cf402a857107ca06e40d7834b027e23166ee89a7137e27844ed88c513194a6e00e9245101606f400b522fa45e288294cc5af0d9a147c3a84fa18ad63e827cdc7ef234e198c11f85c1078a3e6c2b885e706964a6c34b86a925324a748fb89eaa53b30ac735529b9bba27ac58989daa53347dc4ea4f9b96e61a543cd47efa47a08fc7cd85af0fde1b3294bc9e7185627427cdc23f247a49148fa85c11f36179c94b83df1f4e13146d88fa9185625ea94bc23f247a49147cd8571234e198c1a54f9ba47a469c331823f09de3e6c8fa84ef07be492c2fd818b0b7e131400a929580263bbc7d4897b1d7a2442949c36f15293e6e3f092631f3617ea922c01b098e4912948c7fd16d94a3e5c289a2a4bf1f544ff8be114a548f692f919d2479497e3f6923ca49f0234927523d847e497c91e528d941e2efc50f526383220d2a91ed1a7047e48f4931928f078a4a3490352578126495a946c5710cc61a5c946528fa4c608fc91e8571234e198c354928d86964772931d23d24c61e543cc823f0bce15c48d384450b821b048ba928b94964a264e68c2b13c54a1e4ed81031319498e11f91a7247a498486085e90cc6498c8f7877f012a14342df816b2507006481f5263a1820f749329262a47b469c331823f078a2dcc34a86af0d4e48f4903527593b249c68ed8562a4ab06442fd525193b2284403c89c2a47b48f4925c7f516d948f62778f3d09de17041e2841b0bf629240c88a4b0f76))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa964ed9315185504b611f812d0c4602fc15287990122198c82485b909c606ac0b292eb01161b2c3ee81e7259246b26beca511486287c63989fc985b117433f4bf1938a3f3c4e142a58c46024c5f842618026057c97d8072825f1cbc3f8412d817e478422284470cc6098453882a50f321b0409780130e8e4bec61683090d9e01cc2ba8d7d02be04b2097c23f017e47842228261054a1e643608a710836044409785b90fd24bbc13bc01f1226230c63988bc825f462c0b58575030e09dc2cd412d8b3604bc09680c495b72b6c46b42a5a3c2098453891ef017e198c39792ef0d9e0a942dc87df0f0e0c4c18682a0854b1cbc36792ef263a4c7c6d04261817e47842228447047e45ac8c5857526461e64360859b070e09842db87df163601cc18783f484c31b04331823f19620254130807302d60c3c94142618cc6061c152826107e509de1c3813d04ee0fca991c0bf23c245ac331823f264618848f787df0fd21e1c992815f061a497a992cda1060e4672991c5b70ff24c5a926c45d173d3f2600a897b1f9224428f0c0bf047e106c8f08a71249e110c613924d0fbe1fa42da92ef0d9e479400992fb05c201cc82880c51b2a073c1fc4c23940e308c4d5532181ca0d2a926ca71249e110c2dc924d0fba4bbc367931d00e64c7e97d919ca63b01b40af808d05414c562eb8a00a49b29c411f87f10e8e004c00a924d12f5309e61385b6a49f48cc9108acd00294796310924f1209478611f80bf262a106c3cc8663263a127425086af149648dc98f8cb10c4216e48c5834b23c2476c8f283b313850a96658809500da057c15281e724354c7e2db85bd25ca17f43ef80c306964c7c0e086390bae1ed44ec902513854c7e1fb813f071d4c7691984490d8216dc2de806f0c421f7c8ce830926370fd498cc3f9070e33d298bccb1254218843f85315817e1a9c91984490b6e16f403784e90c42467439e87df24f14c4e8a481fca4ef159c0c18562a407041448647ef944228445e389a2817f1fbc96087c8807f02fc01f51d1a4721f427a9c16b222e147c2dd4c2d959a12fc97786cf05224b9a566c6cd05da1b4a3fbca6d13bd1fbe3fb87ef08362b348e892030bfa49dc7a98c2d26234c0438c8c3b13c94c0661d89e09ea71f446164e9580263a52616ca3b1ea630b274ac97b010e005474a914ca5d30a44988808ca4ef1fbc3fb8acd23a21ae424e9203091e126c6a492e90882188c98092770b8243042d7930f25fe25ea987c7471b7149de3f787f7159a474435c849d091e126c6a492030c464ba4220841b0aea49dc9878072a62308cc0f3530f88364bec93f4ca999522722986cca9139d49de07392770e8e4c2e977808ca603106c985857126024302985c57501d203c403992770e8e3a1c046527792f6021c00a9276a613327c00f52e996e2113c5be806f00e24ba2901c7ef0fee2b348e892030d72261c220849d25c217042b890c126024bfc983ca51148629646468af0a60b08040f35303870e050a97ac0910ea24baa970c5b7098a15d492392e124fb02443a852038fde1fdc56691d10d72261c220849b091e128420d92f50b8215c486092fb24fa0654901871726024bfc51c89031302287c52189d30c82196c88081e903e6087c1178679121a02ac045829503cd4c06106834aa407065415586cf1d0e4bac16082bf0482022c062834b04f202ac07c810b176a0d94901802725fe27a451c89451302294450f8a4313a6268484e8fa503e62e5436d890d17223f1465952ffa5fa35c460a89dea5fb279461589cea5f71d1c14886cea5f305940455203a406471451c86411485480e90189df1ae228d2901c65b0cba190490152f78db2409297ac7f70b7216dc56691d10fde1ae424e8987088208fc2ba924725c21d2406081ab0d96022c10087dd03ce4b26132826107f5480e36c8a3ea3a31a8c6a792031da2112c96186cd1f9a01bc3a181b723392b363fb87ef08361aec90192c90ae243043cc86bb23a21a0456652c98fee1fbc36186bb093a480c220841b25921e648e8857501d203c43408d871d0e01ca964c7f70fde1b0c35d849d240611042ba868125c147468e88ddd1706277c5ed865ca407353c5b8844f16fa01c43698915222e3ef28ffd1f91496195c8ff4d63a3f2106c95c8a4b23aa195c3c691e08fef1fbc8fc92030fee17046f147f78fee4b2496a8d62a59b4b343e952f3841a0d123fbc7f725c717048f847f7a5921fdc24e92df8f321ae2964d1f9083611343518cb523e2292c32b91d4a407480c940d28114994a8628c8cb0a50346ac96452038fde4a823fbcd6322d615d4311918a8fdf1fbc94087f6a0ab0b043674acda0aa1b3a3fbc7ef0fee106c5668915097e2df476892b1093a1a6c96f876d0d964b8c2ba80f101d201cc901808aa5bf1fdc56689151da21a6c24e84bf25622df43f7841b0aea4b8c07880e925bd2b363fb8acd25621ad4037807109c64b0c974c5bd1b1a00647de4d3387660e7a566c7ef0fee2b3438b87330e6245346998b05248d2b363fb92730d3612743f792e908821b3c2ba92e5098a4bbc9738291002645340438fa91152243c6ee90a31b522b32978c3cb15294bbe88b86cea5db0a5436952eb82b6059496fd2df00e54ba65be86cca5c7377497152e780e60a84073808ca5cb16dc96c85bca4e73b4435f872d0d99) (ReplayFast.packedGroup 6 0x49d60479274a32f106c8cb52758d0647f446652079492273451991cb2089096e12d82f49d17481c4dd4e1ba4ea282a6c3c29f07592dc605f823f16e2361c2b890c11a2b34541a54d879d161e94745879716e215d407480bf1d164d443e4823f26de4b0c3ca8d871d16106c05f8b710f924d44851823f0aea4dbc96185fd1da21e54849919f0d66386a9b7c0e901e24d443ca84410d6201cc87a8e94a5831e9c1a24e8b96e23a2c24e914fa15e166a7e4c7170fa223b2745c0bf0f922dc411f85752146031c07880e91f92453c9608e8b0d3a49cc34e924f949248764fb8a1913364dbc4da4e8b96e215d407890a3047e02fc3e48fc9229e03a496092c31b461b0c3cc88031d15453e07884470d221e640398803074a0e9c15f914e9f9302fc5b8823f0f92428c2ba80f101d23f2490e84e31f9a33d422086bf1062493a7e4d24f0cc63f246d0524f8836493c35c844126d64dc687a8072a6df040c091536d82063372960c4412439493e223921d80e63f2692783a496e302fc11f8fc916e22dcc1d381692581486e1a5813906893f2690e844d017e08fc90d8c5f0f92106c7e4869b26da244445b801f120a475e2eb8c149f93487405f844d047e486c8eb86b51f912aee55d80149f931f2420d8c5f089e133c7e4936da12646527e4c911115222f404688b7006621fc482808f011619042eb8fc90cb6152c2a6894f0ad206043dd51d7a43a02fc3e4823f2436317c20d936b2126475a9b5c08d011e022c93f52e1993a2a0a616ca4d247227dc51e8c2d1431487605f823f24361f24970921d083646528fed1fd00294b8633180bf047e486c62f92e10d4e112403793699f56431a9b3c72f22f94b8605f823f2436317c9709365149a48e458285b6a6cb424c04793618d9a2b343a852e1817e08fc90d8c5f0f924b0422484e9083611d48ca8d49159a424c48889130116151c7e452c18cc6110c1a583a5074e1d24927c2972535486e2718b7d0cc60e941d3834b02d21d2414b8293243502fe9708f532582493c05f53538642278a970c0bf0f2e02fc9a98f5325c21ac47d08ed126c14d3e190934ea5c302fc9a98f5325c23b44225936189de4d829b1ca4d237f292c52391bf233d4d863d2934da5ca15d274ac08d011e022c74a52e1817e1adc9a68f5323d602fc9a992e10ae247029afca43147229444dd935d8e322f929adcfaf13bd4b8624e93530aea4d549a98441093a15d4078807301d23d4c9a692e11b0e362474353539ea64d3405f844d0d621adc34f91eb017e3d4c5b88b7d06fe4b941a3524f8f3e1f0a7a9c0bf0d561ab434986a50cc64d347a9924f0ae24d4c9ac52c980f24b244e75359a44a48bc6ee89d7134e27844f2845d04521c6433f53538f4e0d22927cf53088e02fc35586ad0d261a949a6935323d2493c2c888c4a49f493c2ba535797c62692927c8f1249e16e402a862b036206ec462838b02894d56972916b1962024c8c55353817e4d463318d6aa69f0db454c4c0f959a23c46074f53817e1aac34986a5269a2dcc7a986ab16e61ab48ee86ab2466198c1bf92e506914d363ca80be97e72fcc4df534ba402273a9a4cbe113ed4d1e5f88a06a68b4c5450f52758bae29425f8c5d7148504b61a58345070a03d205fc0bf0cc604b45f885e716e61a5435786a7268a49d29a0d341148149d62f385c1083649d4912933924a237744d389e10e32158c3c68be2a4eb179c2e0841b24e94d1605f924b17e1488638e8cb297e3488405f8bf10d2204b434a8b730ae21a5c2e086630696377491289d713ca4bd45f052218f322fc65f8812d017e198c20d92210d4e1aa45b985710b8243041558ed50696377491288db123a275c4f489e113b61eec5d98b130c121c949a1cec320f54d0638c8a6d13cd4cf64f08beb13c94b2672689caa4eb49d41a580c70ad228445038e4d14152fc611f812d017e2fc486085710cc6488435492c906261fe41fc83f505960d2c9469333839a0e3a964c7f91f2a1fc428891eea51b1cf4397873b002a0aa2910c12d017e2fc4222857108361b042e091751afa4bf43dd922113b64a0e61589c4a4434a0c1d992c897e313bc331841b0bf6170493a928d1856498c5f8412d8f9204b290ec6810d9904b609680bf2442487434886a91492293451e89e325e226d290ed333244204b405f933d24394cfe1b589cca43b198c52691ed243a0d2a99ec69725994cee1bb899aa673279403c89cea66f27a42eb89d8a667488499952cd949a48e4966533583764cd28d4d1a914ad4cd60d985ba9d373a6c5085333812632c448a532da6221f42910c0bf025a4884348879aa657079c0455221825a02fc331932d0d2a353c910844726561a0431586cf25de16e498e807326624672995c0bf025a4cb434b8d4f047e1a54910844710061a0404892eb26553a2e745827507f123c626288f0a6630a44997c30505954bc6190836f25e14cb6096879aa65735dc1fc81b10b7123a626288e8a5eb18244ed524fa5ea462a910d233122a493a7a9d2330892488436686d3159a01bc00c8f5301261d42994cd890b6d04b605f924b025946d651e89f71c2a46d424153278b7216f43108cb0a64b0e7c991c39b263f06840a952c993ae31cc4f05283938231cc4e551e1942e2a4c4cc4daf9b5e286215bc761056e1d7277cc39f1df20e72824c15b00e5)) (q (ReplayFast.packedGroup 6 0x3624226821d0b5e297c3688297017d1a4e7d087e5043a16bc2fe86931b121b343f14fa18fca1e5410e87e50d4a13bc35884510ae21acc2d8823f1f420e9c8e091dc9f4308743f284ef1f4216bc11f8a5f11d236143b6862b03620fe23f2c21d0fca4aac95e47e5a5564cbc10e85c1087e179c8f892ab043a4dd486092d50c4248f48f7873d0fc94dd611f8c0304394d0e5268a4b26861eea955d32f043a16bc52f88e9159a1c5c00b862326ea17f42e0841b0fa24aaa9bccd850f894dd6997821d0b5e2b3447480170c4606c453d823f2182179c15f937526ef200c1fc5375a65e08742d78acd11d2005c53d90c1057e06c411f8d8507f14cbe10e85b1047e0e9c05f42ed85260eb210ec21d082a0bb42db52df93d2287c6cd8a0ea5af01e44e6444d996a1132957c9db204a27123d7c51f0e9d0bb61768795043a10543d78fc905da17f43f1524f86fe49061d282e107e9391e51989f7136a27345048e471335483e331843d239f1df40394e0f861a0fe23d7c21d082a473c176801b047e1ac435288010f5e11440378e0e8f5f4d343d785bd163636328e7c2ed0d321ac4352821d082a3f2490786b3003a11440388217083635ac8e7520f843a10542de816108760bb411f807310020c4c3d383f49ac728144808a1485db087420a82ed0b6d14464fb89b52272266a176c7c9043a10547e482ed241e1e6428886b9086e358a5cdcb9b1321483e176862123de087420a891524f2005a176c21d05da10547e492d4a33f0c241f9826505e934864e181f913550bb63e4821d082a3f2417685111a42358c21b92de9a43087420a85bd02c23f2417689150c42005c8f787991a41465e08186849a4317f46909197086a47928cbc73d00e61f9618387e49a43144439e843708761afc03983030fc90bb610e84151f9216f4176841b1a42465276ac28f074934860b0843b00e6144421b86c3047e0c3c401931a8efb0a3c99742ed843a10547e489150b7a0bb48cb869d0d361a443be8161003a006c11f8d21074a3b54038843b042e4da276ac07308a20b041a580c701de493a690c6710eaa3b54038920f1a413b5600e82190bfa106c03982ab05960a3c00b84f7238e293476a87d105ba23dc52589f723371c9c4588f5aa32f058411f919b074a14448cb843508761afc2fe825f1062070452585d70c71465e20d80730582465c5e686bea33714448cd86b5233d47964fb8a09147a2f5450c425b851e096c165519f996a17f420d8a4d238e292c9a1937d1466196c0f989cca337144420d86bf232f10dc8ca4511883610fc8ca42ed843a10547e485bd02c2245411f83a50a220b841764511803a1444151519185c20e92690c01d1a41144600b8511057e0e92288c5110a3e1e1a176c28f05da466c0394fc9922a23c4566801695770c24993444d947a29344fb8a1924722d2a13bcbe31361087613b821d017e2dc411f844d255e48ea226ce5f18be2454226862115762332226c5fd089a1f8e3cb919e889b1a9435886b3089a1e942ba80c7139a26d451981f9158909de05f823f0f9209dc5a9912284ef08743ca8277047e02fc682821d0fc6465c62f87971d291f8e13b823f017e08743499197181d09de11f80bf1a0a087435280bf0d623b4462f88b70d6622a434c88bd08362dc47e088c0843b087413b8fc9047e02fc8c8924123ca106c47892d718be4d8436687e30f964daa96bc23f017e465c92051e5a12616d46c34fc9a32202fc11f8d052482464405f823f1f921cbc8cb86cc84ef49048c8821d017e08fc20d866311e2479435486af26f24dd496b8276a3cb198c9209191043a02fc11f91e50d4e4ddc9bcc29f1a46079a9bbc8f11f9217f4397862325ae4bbc48988bd1152230c22e8b9f0f1a2e1a8f2d191151623c4920821d017e08fc20d86c1088a47949bad19726c1479631192d71a0a479296bc62302d200ac9135275918222dc45e8fc11151490605f919122460a5c11f83a4a3234ddc93a919124821ad496b532784660bd2920c21d24ea2dc420d91cea3234de42fe9377043a4c9c92081d324ea106c9ba86b5149a4644525937b268732d476a8a330fa2195c32d82dd0dca1ed4013893914324d0c4fb537d94964dee3dc8ed514661b9449c8a3d11ee28644fb8cdd1bee2e1c7ad80b914f94dd693a80bf26f2397c2de8161043a490411f841b26ea1afa9bcd377043a49d45b8841b25861ad48e75377817e08fc10e927524824abc72f85bd02c21ae43e4841b26eb0e9414980730882465293cc73d0ff249e2993c0bf264e059c920823f255e18849b9c0150532410298cccb508364a92957d0f524e549d605f9241047e1f2420d90f524e6397c2de816100e6111c8ca52738b6e16e4271816100e5490692080be84eb1a6c34e9272843b087405f823f1a0a087405f8799047e09d47e4c5fd1f92465e2da83a69f93317c7e486cc84eb087405f92af224508763e49275017e09d434d92c31da224545b8869d18be1e64466844b00e208749b784f70bfa133c5269191139a25d449c88f71496481c1e983d107760ee45414275a4ea02fc11f919722d605a43cc88cd26e61a8c3e491f910064c6417b827507e94c664fb8bad148d09d613a9318a6e745ac0b086c308824dc29b7d1fd0472005293ac0bf0cc6465c8b5844702ce05a40b080730d0649d49a8c29303cd) (ReplayFast.packedGroup 6 0x4d462de86c907554d0e91c87d2a65f0b0c1d252cb89e616da913c3f507f2073c1c75151a18216e2778c3e307c2004c77848bd8bae27b234fd2cb0f3602fc336869f04164cbc1f083e3117a489c54d48bd917a4542997c0bf0cda1a7c105821325961a9c3cd8693074a05a40b082a3117a01cc04684bb08ee106298dc73d061a0bd2778c3c507c20f8c10e48bd917a29ba10ec0871de23bd410e8eeea5971e6c3fc92caa5ab27f422e8a1e8a23144451e52cb817e19b43cd92cb0426082c34985b107b60e943f8873d05454b2e354879b12464102963ca8715154af61078a870f914aee3e48213150d4ac61e2926ca55b131c20c86cd0a3a4d82955d0c10af109d62dc85b702c209d294ec5b90b6e058425d8072a53705a41d3525389ca17ea907c5fd23a14816860905b8af2416c2b951fda2a229ae535808ea31f02fc33651279a464d4281fc37d22cd406e0b3892307553e860098ef098a3151c6284f9b8e66406a7ccc16707b20e9a7c4c92307493d4e26287310d99383e1eb8e0e9aaf2ef43dd8181015a0362649c3b90f7531be2b9857901de166a5c7c01902d203a43498b7184260d2a590c2130cd92a3e659886b05fd1a7e52486a9017e1a7a45ec4c1011d1df626080168ef701c45c7469f8cda248c1d283c525591a4e1d383ab05d60a8a288c9b50452144224dcb11112509d603984bb119908fe46088bd121e22a410ec36f231d02fe12d879704b61e6405f42198b7e059c935413f802e059c2df40bf84b6087409f85e7043202fc2e0841b25721a0452f4219843a04fc2f38a870b82106c10c8b7d25664ae210cc21d027e179c2f6825b0d2613bc34886950a8a48cc22485bf0826483c0b380170d02148209fc25b0d260874277823f0936086405f801b082a16fc0c5816b00e606ac09f8a7b04ea0afc9bb413f882a16fc0c58b21003605ac0d581490b82106c95d856b0ae210dc52691f10d3a015409f92d3237a4b1c85992ca8433087411f8c930d3e087424d90c10b82086495991f084331a7c34985bf02ce096c10e84ef09363e2411f90c10ae234542e0869b0d3a4b0c00e821906261df400b87370a42148c3bd8d5707f11a7e7a9849b843a08fc24d843f017e324c10e849b04b610fc05f90c10cc61a4c2df92b302d21a0c9a888cc8937096c34a91fc84b7096c6378f9884b71a7c24d821d09de113c7cc85c10836096c54792b88bef281c5df8a1684b71a7c24d8b7d043a13bc22786931f3216fc2f6801b0b82106c12d816b012617dc9b092b88bef1a7c24d8b7d043a13bc22786931f3216fc00d85ed04b605ac0488a870b824de4227801d083632d415487c5224e07a432d8b7084b71a7c24d8b7d043a13bc22786931f3216fc54392051f1208fc95981671f361aec2fb8521002e0c0c12d4f9b8d3e126c5be821d09de113c3498f990b7e059c54392051f1208fc3e2876b1f413e6634f849b1ea71a4c4c34b71a4a6285224dcb711ada126a6c2c18b0b7d2a3e5478a5e8937126c9258b7089370874331849b1ea6007420a843916e22a1c00d85ed0d2616fc0b5809301222dbc3609361061e40fa616cf9900e52dc624d8f53082a1a7c349821d09de4afa24dc21d047e30b45438b53047e08741d385b31f362dc4616869f0936123c10e8a870d2613bc2e0823f151e0e94290828f1b092dc6616821d150e3e6c5b8869f0d2613bc11f92330892151420985bf02ce2a3c7d0cfa1074949d629989eca3fb1a4c10e84ef24664afa8e7d23914993e6e5b886630d3e1a4c10e84ef0b8208fc6168a870bda473c8fe848f09361f942fb8f9b1b0b10e420d8c391b0947f691984490a8a4acc20985f70b7e14840b38016985b0874277823f185a01cc87ac161074d3e6e64985209b0b36140b382ed0115361600a8f9b228130b610e869f09de2e3a5b8c6630d3e1a4c10e84ef0d4e48cc22484130b7e062c0b3807316e22db43bd876b1f42449a5b8c69f043a13bc35392330d264afa3f1c22913551a7e34f87950d2608745b887e30bce17a42e08c2d017e006c20a85bf02d6024c9b091f0985b08745b887e30bce08fc6c2936296e31a7c10e87e321821a4c277823f0cc61aac21f8545017e1f942fb83a702d216cc0b3847516e2148404691fd043e30b25b8c5f708ea148492f47e38d3e1a4c10e86a50d623b44860823f0b7e200418983f907ea0e2c67a469f843a179c11f841b0d3e1f8c35c8437017e361495347e38fc6087434f90c10bd21a4c11f8b710036105421b85bf21ea05ac0d586bf06221fe41fc51ef8e5e297a87ac23f0d260874277869f1f122dc420a90c1086e1afc8f785be96e308fc10e84ef0d3e430420d80bf16e24ac41d3816921ea49d23f1c21d0bce170411f87e30d3e1ae421b80bf1b0a47c291fc233260947be0b3831126360e943bd876b1f430a3c94e4d85a1821f9614b87e48fc708742f3869f21821a4c2e0823f08361f8c20a84370b7e1afc6c28a4d143218249a18b129b0b0c4c6c2931a8fc71a7c10e90c109de08fc05f8b7125621f8c1d383a502d24a6a3f1c2971a0a08643f1469f843a08fc21f80bf0d3e0e923f2cc930da51f8e18982ca8d3f10fc8608293052e48fc1d346938fca1e547d087e5043a17f42778693242247bc228869f25321f8a8f7c7e50f2e47ba91ec3f90f5a0fca8f7c21d21824cbc21b86931f42))) (q (q (ReplayFast.packedGroup 6 0x4762923c3e11a0a02328ecc5b902b6431e9239244984747643cd872f0ff24c849fe8c2316f602fc8348fa7218e309c53892490d6a4c6c94a897aa63749e42518572a52b004c7d48eef1dea22dc739c3b31ce549263cd87f90e5e1afc76d83150f0d491694a85b8a18f1e6c3fc8fa70e5e4c849fe8b7b0b8217a486092491db61ad429d90c70b5e4c3c7d4897b18563bba863d3210fe20f141ee9245218d4a568c585789c6b38d49ef4c238f361cbc61186b50ff20c543c38fa71db73b6c310853e9f4f01bc98d4edb8e5e1fc47d38f531db53f265218bd5141d309e2638fc8984741a43cd86bf23b22dbc61387f926ce4514397932127fa1b3c7ce82a1263a1fc493c830d011a17f42919051018a03e45da8dc10c6a4d145e48c22984f1cbc3fc932127fa3e5429d807100da17ec61392fb098e4a528ecc79b0e5e0f6c36684bf2791431e009823ea0d3431c8348a630de217a407891d90aea1afc9e7859aa0d31e6c863872f017e41a495587f926424d9c1bd92ab041a2bdc1a680ef03a14aae03692aaa63701c49b35069817e431c3cd872f0d7e4f5c9cb90ff00da1fe4990947506263e540e8853b09460ff41fc857706ca0f141ee80e91dea3ea41909068a1ff476403950c78f36431c36b87730eea298c37886ef21fe0deca198af6a4df004c00b93caa1ff51d4397932128ee49bca3d90ff042e025c36a84c5002a0f7498d547b8696062482887ed0b7149be2e0818f07fa0fe41b283c50f6e49baa3ac3db27914f3e0759212a7974504043891117aa230a863c79b0e5e51d43fc932127fa431c35a83150f0e51ec0378a710a7d4c861ef86230fe1431e3cd9475218e51f403691450e5e085c36782a126420232863c0bf28ea1afc9e7879b0ff251dc397924900e6148c3bf853b1d0e51fc039872f0d9e4bec16093cb218d51fe1be83fd07ea07040e683dd12f6005c00993f50c7d51f61ed93c9097e309aa3dd3670e5e3a1c10683111ea61b3497d84c727ee4f2e9e580130c4616e2a3ac79b28ee51d2a3cc3db18061fc2a3bc7f31cc551d63cd94770d7e5004a3a54778d6a1e6c3bd872f28ea06443678097069551d63bd9366a8e703b461054718e3a4404167875ea8db1b6ca368b90a8df2e545c8546d9fea0cf472286550acd3c8e38e87571e462982a2ec29728ba29ec476546b819e24faa34d2e50af1519e1d782b3195951963208ac1127e195aa31ca1d1be3151c6f8451394ee150428986cca8c329b44df545f937e0ddc4c6545d852e42d2a2dc2e903ca0902a2cca6d13b5515e2c78572a8ab29cc3e45453896e12ec23c54518f92513e90980eb14e551361e283a4a89715042535449924e4f7a831c7b9065a418aa23c8d91421315e0418f3710de315aa22ce6717d5510e5f58a42a8834bcc039543fa18215ca8aac23322a950f64638278972f0dac5cb543b86e22672a1cc29f03cd50de51f8a31148650d65038bf1182950ce0c68346a863282c7d78a0ea85f286c7d78a1ea85b08b453e542b8ffe1f2c1fe81cf165d428e2c790a2a8532e44194ce45065229f2a13c5d70f7d509614f8d05075606d40b08a6327f9508e0f4834aa8434ff48a688ed053a42d2a0fc2eb074d50761eb83f89ca7394c3c9541b86f6083413c541998762762a0bc60913dd5056372865905721ee2a09c78d28232a9c33e409b8142026c4b2845d090d436e5d3878d21b5503e5028bd514290cc61988566a81b1b5c812540b845e44027a8c6e51ea150261068bcca32708348c95407811e132aa02c1891da215e29c7d0c122a216dc25f938ea8073ed45c853fd9ea64ff400a54018322498c1388346a28b00748a253ff8406464a9fec73325dd4fee1008295059523064538c2b11814fe62638926a7ef00f4020837b04f14fd62eb8910994f4a6c6538012a7e7131c7a98f9b027d4fc680c8072a7df05842df53eda7d612fc36953eb9ce201ca9f4cf9b00294f9e46c8a0ca2a734148a9890ea7cb239431d53e393ce46a461d4bbb80be2a0444e8a610a6a2eea9f0ceeb085d4f7e8609122a3b3430495580f123b14f769558072a7b70f149ecc167074d4f5e37784bf0a7a11042f284f486a70d4c3c953d5878a4f229e9c0131de94f4627d8678a79f12fc29e84f4a79b32cc31e88990a694f2e060834a9ebb17847ae524994c649229e4c3a7074a05849df4ea59d4a1f4c16882d904994f1e29a863ea78b1eec0be863ea7871c5c5f14227844e1c9488053c189be195a9dfc29700e52ff63718bfd21394ef601d80390cf94eee5439122a7731c946a153b7897e13d29dac4dd0f6d43761dd90dca167176c85953b391ca18f25f6c41b17da096a9d8c2c1012d4ebe21686e30cad4eb6283857d081611929d5c5790b1e36ca9d4c89d21554e9e1ba90f0a74b03a42bc53a3948e38543ae53a186e2262a963c213258d4e7e6598f62a73b17842ef8b90a737131c95690c5273316fc0c58fe2a72f163c52e53958cc20d129c9c6470cf14e4646c89d8a1e340948788ac698af0bf43b0485788ba315c42b538f8e9215e29c6c6d711b14e2e8a890c10dd14e261b589c0a70f011c4d1538586da0d7a9c1d167117d4aae07892aa9f1b060c7c6537b834e4dea9c0c3b306360e6a9bfcc5326fb19247f04f49844e3d22550caa106794dee0ce8124a6f3133c039537786de269a9bac65f04b5) (ReplayFast.packedGroup 6 0x1d14262869f2596250a34fc4c50f361d14366421d8f36087434f94770f361afc34f821d0ed61dcc3b2872f0dd63b6a3b9c21d285a1e6a3b5c79b0ee61dac6118fa71db7422c9f986cf1f420a7c71a4c238ee63d4c7d3469f8d7e0874520879b0d3e4dd43538a1d0bfa27ec6118bd51419308e35386a90eda292234fc21d0d7e4dd43cd947d0d3e14447d08c2326411a7e39d87f123ea2922288c73d07ba1fc210ec6bf0d4e1e6c10e85110bfa1884311869f23ca1a9c375915327d249ba34fc79b0d4e1aa49ba876d0d3e1c0438690c11552417c2bc45118d7e0874288879b0d4e1aa476d928d1f4e1d9634f870d0eca05843f891fb1f754a363cd86bf0d521a9c10e85111db61cec7d383db0fe13e9e3b9869e9db71cbc375908b27e61b3c7a9829f1c6a4504009808710fe00cc46188a910ca244422e822906de151c47e8b87034e2e7c33f878f0c923f846a3850b18a538d61f1929b011514463cd8e350a221a7a71ac7010e1a05848a845118e5e1bac71a421d8d7e1e6c624879b0a221afc35386230c4217f4354937528fa08748f2893b8e5e1bac7d38edb0d9e4bbc7ca9279054108763b68a4b0c4618842fe821d18de4aac2fb90c10bca1c34189853f05964a343c3421d843a24ec2e093338af215cc2cd8139026a0fda49dc7bb0f6e18d493286d70a4649e210ec3c507ba08723b6c72f0dd61b3c4998c6f1275144635f879b18921afc35386a926ea1e6c288947d0fe21d9439e876d0e5e1cec336933314961fc439d873d2891522e0d58187233951260f4944924a70fe41fa837d19ea16e42df818f24a551265da8dc116ee1eec19c948296ef2ddc93253338cda17dc99985b90af215cc8c58db303565122999c5e90bca2ee45bbc3f926660fd22fbc213218231ba288c6bf26ea1e6c8fa8a4b16ee1e6ca3e83c50d7e1a9c35493750b2a14448fa83df07ba522c2dc85b723161df41a58213041617dc9fa815f002612dc03945f7865617dca46c365068d522e19585c10ef617dc1b28da9068e459c8c58d5789ca16fa2fbc7b70f760af475a809b164a522450385f713c240bc26e832106ba2a6440f88371aad52266ea89b50f1e2a5275ad06706de26b2288c6a70d524dd41e29489176a3704288933721e20d6c75a89a48a230f741ef91f500aa1edc3dd86d724ca1cec2db866d0a1a07a42885489a3ea01542e0877b0f6e1eec36b83df07ba499439d866d03d2085400c87e70b7e1434288c78723920fac85285109737281c3f18b9aa4cb3bbc1d98fa8a3eb1cbc37591f496ef1e6ca3e86bf26ea1564a3c85e921821794386948914961e6c35f93750e1a1aa459085c10f761c34a4483c506260f7c1ee8bb51b82419c5dc92650a46143433686350c7e16fc0f4860b038205f43f383fd01560e3c08981c9109620d406d8b771399522639791f4a90f4b742dc5485a66e43c4a41c5d7138551f63fc879aa8f316e42bc81b5231547d68fa91d98d9e3da6044866c8d7f476435f879b1ed251de65c91531491512609c83faa2a73e6c531816100553da635f879b23b2512494d8f690ee61dac8a98a48a8931afc3cd91d907c20f8c7d0942d9492361626291cd1b0a29c2a14c4c528912ede3768bb6a3b31afc4f38a41146e190450e91d906424d9e4808a0ca3b31afc3cd87f923b23da465c8a490f361fe439e830d126651dc53192fb26cd476635f879b07be0f747d08cb923b2473452453c38aa6182c53351cd94c63d4a7b4c7f118471cbc52446bf98461afc5194dd5941228646cd89e28d7f2dbc3cd8dd507b61afc61187f9196a1d5451e897511ee282450c8a4b281e4654a3e93af0a8e159421586b515aa26d4789877f0bfa18e47b486349bab2dbc35f8c23196a25d449c88f714122864525940f232a278c9d785470f6e10947af90130dca0c9ca14494b86de08a4190894a98630c843c985510aa62a9c533860b19b91dfe9e187f08d7f308c3cd87f916f2292c50c8a3d1466156465a87550f9a2fb461886bf08f637541ed91cd215e0e9c67a83f90eea1db43bf83130fe251e487f85b509e9473651e89b51e2623dc4ba89cd239a0dd40fc900519f63fec3718a8100be22cc443842f080a100456a87290cf137564da87f916f2292c51989e31ce627349cb899b06f23752618c79b0ff22de46118cb5146628645f68a4b147a1ad44fb845d18c22e9c33e8717043e520c4e6942d07b630c43f8542d949623dc49c897513c63534a165483862a0dec63790c1041a506c57b834d0262014aa16c31b1f6a1e4c5c8895d8aa2154ca16409b92e2026c4ae5481820e2432a3fc015002e22da10ec0130439442e8858a870e0a2edaa3eca33147a28244fb8a1923ca11742158c090c5a4ae2618c5fd186151ee94a89f29863331c65a8a33147a292c4e6893911ee27dc50c845d1f6a37dc5c3867d0aa630c21abc67d06ae1e4aa07d23514954a56a078a30a44f27844ed89d720d3476c5c34bb9a33a005c5dc4db18efa132a611c79b0e5e41a461187730eea1bb453186ef28ea1e6c99086d7252a18846d8931b07ba0fd41fc9227030e09942de86c905e94c6e98d897aa8ef41442bc8575093a166c35f81cf27970e1c1fd531b9f5240947774db1831e0fe41ee8db0a52b4c843f883dd249229c46d8cfa91b6240944bd5249831616fc262897b1f9700547e551d98bd2)) (q (ReplayFast.packedGroup 6 0x181c53388150cfa192453e429b900e16e4497924484cb03341328aef0d5e0a6c4f1940f246e3d7c8ca87b719ca0ed401484dd25a20e4c51e8975127226d450c8dd526fa207a672d2d1291228f214dc79b019a099457786af19ca4dd414d85c1266e16dc2dc90c5097e3524048918b18461b5c3308eda9a93476436b86611fc640940ad818906963bba14dc7b70dae1b3436791d90cda12fc2638291053602444918c2300e602340728347018a0df40874ce58126025426286cd1fc649245384aef95de099410e86c1019a503c9ba8c558f6e1b5c336821125112bbe06693750f3608743b58477125609943608d6915de0f7c1ee88c095df03349ba826515de02448ec86d7186a3a747f14aefa6ea0874360879b0ed611dc4958d6911822bbc2db85b9097e308c7f186c9030e467a611d2ef04c20232577c6c106124dd412d85fb031e062c8cf83f30b7e1b2486948c1802a004c9fa88c08ed70254262869f0daa1b3415086f5003a11d62a284751a910996066937504ca1dac922880715211dae357937509462a4476985b90b6e15e42c7815b02ca36a46d98b450ed601cc27384bb0cda082c045476b865636a4155876b0426176c2ee866d0dae1ee45778a3d064225d449c89b51432207c9be894a95df25647f94a918b821dac86044a3900e3b4c2dc84a3092e24ba403c5e921823f8c82a8e7c84cb201c066821d26ea1b042a184771522170413290c09523026c63785b9248a2ed40a48195125e27348ef836b21e224744f089e513ae276c4b1ccfd10ad24be0ad8fe3125e4edc9754267a6ea08742e082672181201e06693750126491486085c10d3e1dae3db86d70cda084c944469f898a249a133c6c104cb083c03541fd9f52021c00b80152282004c48888b70642052e2a38c88819b07f45218a3923ca07f44f4821d14a21aec12186b902961c5c1908559148628e43208981128a240c23d8bed1cee440433c8a1f08c61184553822f019a0f2462a8b9706e2274c9cb89a0819b28e44c08945019a32cc36e8881085e42720a5c1fd148628e4320814b043a1e6c3f88bed28f2179435f926f149507f60a5821d0d721aec3cd81fd0eca417c13287170fd61d143a38a91241a065413385c11c36475486285b90b6e2c5488081650d9607a410f932a84cf1eec3db8c2b076a0edc5778807142a28144e48bbd24a6031c136834a84cb08740fe879b0296417c3b286bb0fe2308c2dc81b523163daa0fec79b043a4a3496581fd0f36087494692cb0e8e1dac0ca87eb0e2e052c35d82670b8243142dc85b702ca056c0d584bf0d96022c039830f260a09941fd426784861eec133869f25fa35c4672426786f6099c1fa48078e2e190488086d912c61b8c9de867912f22e44231880699cb277c48e89e512b22e0ca388b150ebe1d7415c82fd0a563392965c79b043a4a340a587f107ba0f7c3b5528d8126431c2e085e523421d14937c4c51285483600b920ca2a706bc0dc81448297454c525821d22a6052c8fc940f0f6d454e3cd87dd22a5483600980151fde4fd43db4fef802600547f788b6a2a7052c8a98a4323eb28e48f2c64125bd47160838b96a2a708740a586bb184616e42db84bf20be3dac689908ba8121d2282fca3f286a28c27b5ca911ed6190451a91d51ae23e9e1bd83469ed72a4462b8f6b142a366c5024f6ba2e2305436c81e91db740941a5948298af478c6f24a9193be2a444f24c238b82096c2fd940125fa35c44ef8a91a3ae276234fca3f1ae2278212dc4bf1521052e0a5825b149507f63a6809103f9096e10e814b0e1602fc8fc86b90d761e6c12d83df0f6e17042dc85790ae606ac2c78db306f60fcc133c26d0689096e10e814b03fb47e461a90c68297156434f821d0d7211ec35d82430f36096c5288a43147227a43208bed029616e42db84bf03fa1c5c3a3897b032a056c03982ab019907f62db84bf0b72431486385790ae64bac3a4858f05922f346d9414b948628e43208bed13d229442ac847b048643042f282ab0a82099c38b874712f60654066ca1f1472190433c846108c639dc8808981128a240c1908d0d045e2a9c5338c571966154c0a58855110202f421780cd03fa4712133d0c1061e0aac2e086bf143e27a452189451206249c263847904ce065476d86d705860b24a388bcd13a60dac61183f30382073431f89a1172a3cda611c2ab13022514481838704ca26849828c230156241276dc1950122430449385b3098e0aac2e089e9130225144818e870d9e241404480ab17f6274c1b58c2313420216085808498470c840818b9506be3e9479b822d0c6a24343038fc284cf430418786bf12f60a4413346bf87ba0f7c4bd425b8f36087435d86b90d3e1afc12d4773861e0fca12dc7dd04b51dae00b8013002a22dc00f8c150b82431a12dc25b0ed643142dc8915035605940ad84bf011601cc14a9305061e09941f9476b8b82430449384c7180a0c3c04893fb0d9e022c0448bfb25fd096e86385c12182249c26384790ed6301412d476b8bca1504860830f0b821eec3b586d705860b245e6931b04cf467c17a904d04ce3daa3b5c927098e4bbc36792fb0112004c9fb92648d7f0f741ef83ed07d2005c009808700c6005445b803d003e190490691708d3f1afc34f8765996a375235fc21d0d3e1c2c05f809325c6491234fc21d0f36) (ReplayFast.packedGroup 6 0x1af686982270d7a293451991f326bd1af611386bd019a483405f84410e2a0b24960520d844e033435e858d0ae615dc86080e90f4e0d141648207255a3a52869cd5f21a5474e00a91d2a1a7434c11392cca1a7434c11380cd0d5a1aac02a93750f4e1e949cd9133272a19b41058fbd098a12fc906807301220234a1980e502be429491bc10f018948363a891d8a3cb27945ac8a1aa3bf10ac4ff50c7a18e27aa8e0c9fd085635f2869d0d3044e03343ca919f94a2511452c5111802651fa87fd0ff1475434e86980cd222244663ca8a3aa223089c86980cd0f2a43fe52991d71421434e1138e69218f4d6c4f24e699cd2417e8de8c3a9cd31f347d78b51a36e30ea113c0cd0f2a089c412ca4523764c02113c0cd0f2a1ac435986a5044e27fc510845d1b15089e1138e6913d1051e07783850b22051a113c0cd044e1e5435986a5104a277c4d88a151bba417c4cb83cb269d209606686b1104a2d444eb48258c820334359882513b6117484ccb9f134d209606682270f2a1acc6ee905f16b226b44128992a0bf03bc8e05055868a07a45614fed83c20102113c0cd0d623fb4113901f93b627647f089d6844f1ac41138b51a82e30ea113c6410d662d445d38f5f1ea2089a7c5cf8b1359089e5a78ef70c824ef41138b9f08ba116c4b28a829fdb033435286b113e646f494a482587960db44124fe18c122f5277acef514313bf61e589d89deb32d476dc9f708ba2e7c4da4d5f8f2a0332133c26726410dce1b389d0819b03341b98a488d7316dc80f85be8947083c16543738d721e6c92580cd0d724dd43cd8373218a29c42dc85b7097e128c3a38fa102ca056c76d44a3843a3bd4360879b06e616dc25f85b914e243140668a550d724dd46af86611fc6128c0ad8a0d25ba175c7b54ef58f360dcc2db84bf0b7229c486280cd0d724dd477a87471f42056c14d80729deb12fc6af8fe30d92056c0af8fa1121e0f7455d4373819a1ae49ba821d0f363bf477a83730d813f261b38ac686e7279c52a87450e8e3e841ef89b906e61704552877b1a9240ec23c877f039a4a5c1be87dd07f50dce8608e7d03d20b1410989d1158e0d941b983f3039a267a77ec6b926ea033410e825b100e3bd43608efd100e096c2e08aa50bf635240c884790efe42647b5d29714a93bf626292be9deb033435c85c114aa35a494b4edb921e01cc1048e7c8d730334524879b0fd61ae26eac0d728d5357e9758c231f411ae60668a37043a293c52a86d90d721aec3cd8d5f0b7216dc25f8dd513a24f9c1bd90c721fe0f7c0d587729bab033451b821d149e295436c902513cd357e0668a37043a293c642cc8514a92dde38482090cd92da654387c116412bbe95591108ecb286454c899a819b1e6c066924b0ec92a462f392448ecb087435d8a91019a1e6c3b287f506f64482460c9d923b615923b2c21d15221ae457792c50b7223043b24aef952203342e085e715de1b5c95c8cb5139a00a451989751272282450c8fed0cb12bbe0668ac90f351306049801b098205ac2df4a91819a1fac3cd48c1a75615ca3f5c7f51cc51d3626d93c08727272432089ca84cf024c048874c84cb1d146af40cd8726099438b80cd043a099c360847b0fd6292c326940f232a1eec3db802909ba0af44f18a47076e3dec40f8885147a375432384308fd7099410e83930fd61d3404888c101991fae10e826707260994066879b0126230428c809501264dd42df85b703161dec039816b062e13cc00c866d0fba1fac929821491834dd49228a911495099e1c980cd26ea2304132821d0726099c3a68091019a4dd492285c118aa292a133c0cd07264dd413388c19496503c62a426781260334357839326ea49141338a4a8eff166488c4393819a0e4c35782650f361d1c3a287171182240c4a28981148627a44bd89bb032a3d0c3ee87eb143e1dfc190836f04522a547f0867f078e118c62948c1918203341c986af04ca1e6c3a387450e2e4dd410e87dd0fd62ddc74e866d011244dc53d86d3097e2bbc1058213011601cc0b280e516d20312577cdc1290a2bba6a4d0c50ef633925bbcfa9010e005c00a9141002621949fa8ef510fe00cc00f8f5f0f6e3ce47a186df06420dbc5f18fe1103d230606683930d5e09943cd87470e8a1c5c4608a1f120625144c08a4313d225ec4dd8195064208a41b78be306be36ec3c68105078e1daa460c79b019a4dd413287450e8e0e4c357821d11821f743f58e9d0cda022436984bf226e2ddc10990fe96ef2bbc2e08ed3275616e2577cb770f7523069228fa90026430477a8e7d274e084c7774393819a4dd410e86c115de090c132839326ea1e6c3a28747043a1b0457784771256230474e866d040a022c0b285b90b82352274ec6d71fc61b143db815b0b8216ea6a4c79b07be4dd410e86c105361edc36b90d30cda08141368fbd07e612fc0e580729183005400988c127ea08440354ce5898e43149cc914495df4e3c14dc20f1cf909961328a4b019a4dd410e829b0d82128c132829b13760dbc521822913d20c844c089451206283c54a8a1f07920f1c2a3835f020a1e4c3b5c6470c9220244868efd0b09128e40384a324890a6e132879b043a03349ba82430d5e1dac2a1847705360e4e4fe8a43143e11745288533130225144818a0f11fa041c08181051afa121c7e4841d0092)))) (q (q (q (ReplayFast.packedGroup 6 0x1e5c8d651f3802e49fa49dcf531275329e0b48ca699c7163c981447d807611f2547d07519c5099601e91f284c30994130409f813e2a3a920c3d7248142de11490b68e970cac3a5422b8c9208aa7f7c0171fdd36163108d8496d32da45b6524f87ae493a9aac57126a950b62f49472a8370c3ca0d51cf8ce2473a98ec161263934ce18d8d32a56b06f495a50b989e642e25aec37516b914463fc8510a12b179c2b94eaf812a3aba840c5712129413e0d59080882b1054827540195022e44530822b14f94fde0838bc892df0e1c4b753f38a8e2e1431a863f0c1607227a6cf4d08614fa6379866884571c74115867aa7cf1c6c53053c18fa219cc4804f538dd63d4a9dbcebd14a94b360578ef8a58b1bcc33392c50cd14b1e37992c70cd1025e04b8f812599261e2c985b714ee261a6cbc4531b2d4eae8f18a1b133a46dc54953a789ce1c3a9ccc2130cd12c3e5088a53147628845228b0f13fd4b369cc879525994e6e3c58d550a7d4e665b78096a72b262c26b89d49a3334645005383983e0844942c28304fe0c24120518b93b2281c5008a1113221f8c0818c82812f1e548c5809722cf467c52140978f2a462c04b8a171436288438c9458812f025c8c593109bcf1e545088d499a9228025d2c553174935265ac89d8812f033404b916706fe1e548c58a4513d63a6c5088a530bae293494289a31bce35243db86d7068e0d1433380e10426082c22193829bcf28442eb8985120e46cc6f389fea50b0c844c28949120e175c3c98bbd1ec6191c32480cb14f9462e066809722ce0dfc8c590190e1a17ec2778666a5074d1c6155167a2ce27a450f87952509459e8b387952506276c98889eaa5074e549a29282a72b1e545ac9394a62318249888bb2a72b284475e89d4a6bf2d645085167812e03343ca916725971bac33392cb26be4e3c6ee898d13b24cdc8ed8b85137d4e3e4008ee3062a12643c5535f8b2622328b3c9e3019a025c3ca880122ce0e2c446859326be0c546ee535f8d7216dc2dc923316ce199c70e870d0f122c6c1798752a2cf3774400831507121ae48b385b8a5974b2c78f535b84220e0c1a24f1f8dd6199c33492331e3d4d660f4834ca69f1c5c3b0532b8dd6199c33492330426082c7de52d181c20d1a965c6eb0cce19a4919820f040a3ef26f3c5330c1618fc3db8f5f1eb2072436f8de6a58b48cc8a2cacd16fb0224369498796fa129420b851508f1025e3ca8987012e50da27cc4f90f1a2a5a4c3c097130e467a734d20d0fa1261e04b90c7118b39a487f414ba862281204bc0972316052c1c4838b2596494446285d7130d052e04b918b029627845218a0714624d1c4e58a1706363f862a390128297033440087b1012e462c2dc85b7176a3f849a291450b2633d4995814b141d451696891f49fc320043d88fe1228a164c18a916799ea0ff27f0d1f5258a459c7f08c2b203d4b1696289c2a657175c5089251062a0fec98dc3c516254b462eb925114120c5425f84c50a7e1e2c3628788a58b283c61589d8a3172004066837f0f6216e48c592bf868e03d6060818901e9462e1a38135231606d41fb51eb9c0a26f28d3c79115472a8c1a340979002025a8b3d2c114753bd654b89fe812f170404b837f0712459a04bc0cd012e0c5435cc6b923d617ea35cc4f30d71025e06680970b82469c96591451de9469e0668097203217ec27984e509d616fc3c0878b05ce1d4c049918b2445025e0668097062a0e248d391eb831e0ff28d3ca630bf61ae6275878a812f033404b85c10d7245148b3c38b130d23164628a1ea28b1ec42c98987a4a237748ed89bf170a2632462cbb50297052c51c46b9812e033402a86b90716231235cc77b0f62165c4c385fb239a45f427287330b7e1ae4a458d130279261e0e7819107ee0ff409e9257061a469a04bc0cd0ef60dfc3d88987012e164c028901914c617ec8e691450a7a1eae23c84a8812f0dfc3bd859722ce01bc37784e51f7a1b4c00c80970259089e73392da819b033411388251cc2179c3d585750b7215cc0c480bf14e64d52412c0cd0f2a089c06688250f3e2db2412d1eb019a4b4435b86b3104a2ed495f92c4a5ff277c82f8a3aa58b28fc5058a350c824b12968d1eb044e03347c091dc9fc327147f089c0a59737744f052c59202286a960c9ff1d362a5a95fd2bf147646f45f552bfa57e28844ff8a11161f117458752bf8e3239344ed8c6113ad47ae066822723d64ab66af87fd06fe448294aca091d2e28628f5c0cd1f02089a6afc7fb22da2d4654387c6887701e44e542279abe10ec4f08a450796089c8fb443b819a1e540668b510d5a1aac21d822726b12d46113843b019a2d4435b879523d52d466af822716a2294451c89fd14b2287c596c45d16592d4621d8227218e2d4451d91c30fed2d465a886d91f5e4a3681289d4a4fb21b417e4b5196a2294a929c013116d24de1b38936a4934ce452942ef85de0902906ca510e3229628e1ca350e3228ea869c09324f93a5627987148d7b2844510844d971a268a21dc0cd06fe10ec9ba90d3019a1e94899943e887703343ca80cd0d7a1adc8698227089a03341c186b7044e3a5476892c3017e16dc21d87150ae242b274ac0cd0d6e0e0c11392ab241a49248e18e94a4934e94074915f2181483649584c108ed1af606687950d7947ce021808f2895) (ReplayFast.packedGroup 6 0x4ab43a9814b0f3a003c6b58a3914b2399c90691c1130e23b49d883a5078a1f62226c7950899261e5e389a0894344c43e3444d8ea6113425091f9029623648b344a1889a28243ce800f0ffa1f1c2e0844d0ea6151c4c389d5161e12841c5928e89431ff43e38d6d150e0b1c16190b505920fd41fe83d907ae0444826914d0b260e343d88f572606128453549878ffa1f1c9f59130889b1e543a98f810296459c2eb898713aa496458788ed0899261e2eb8547130e272c5188d1f8632404a4c3cd11146a25fc4e748ed9a3e2a944c347538f3a003c6958d6b06fe082c10992910d4a20043ca924f11da1a4c94c81690dfe2dd43338781087a023c3a948ed8d4a1ec4109820b1ea6476437591e723021e0438b8bb311da4d94a1052918f2a34ac1bf879d001e0d1c6b5821327aa2824948879d001e34ac6b5821306fe0d1c9ea8a4b018e2ec29eacacd279201cc3a483c507b20f5c0c88f1f1626453278fc4c50b7934ae69592910f3a003c78f8a0914961a945af4f1f8d4a4a447a991d90dd6106c7cd8669271e3c7c4918439216a50647e7947727aa2442a0cc97b120a4f561ec8d04a71f20043528315271e38743c54d2b8f2a34ac703ca4d24722eca695c7951a561e740078acd1c0e29148cfd3d523ed381e3ce800f159a4f248cf83c5283227544de83191c0d50668fb83c50f3a003c56693c8a33f467c3568b5ea33f4a448cf53f1a1fe37c48a051e7887a479c9e44c1198220d6a13aca9b04e94fbe192880ca7d70f1430492390fb14d9640e9364a7c7038408580c4a1ff00ac00a91fb21fd4ede9d890b48297052c503536784b601ca555c7151d2a2aaa9b2c169224616fc25f93f0a6c31bfc674532b80de01b4388531180da084c55c529980e605843494acd8dea12fc5669361181e4a6425a85bf02d24d92965c345068e084c0758072982f1aac60b52bd8dea4faa929c66d017e19a2923ceeb08cd22ee663863509fe22ec394522988c24e4a901c8151722012c0fa8252a3b31a9475f51cd83c2090273ac6df1ce946ce2ec8c43838e18e24c3c6b7009e164c62189869e7b0f8c87f4de59e7a43fc888802b9bca05a401550ff82ce361c6f84f3d87c247ec1f1801724a537c604886231c6a04fe263813e9bcb1d1c14e9247098e1b526d5cff708cd366e3ea83c51a092fc66ea8338954713149f791cc92770c6448048c5a85e2852412c1072405052e0a58a10812f19046f2400f801e025c152d3e314ad025e0078a1d13ce025c9258a41054a29244628a4f14aa283449d85fd104a2d7a49dc94112fa23fc32486470a8e161c474c10514fa3d8a462c7f90e5e3d4c990893b1f410a965068d9b13cd025e5208321146e19049b3400f854a36ac6f890ff06fe003c5038a1717e2088c5de400f854a43fc6d58df1012e17f43208795118a28e45258e6906fe003a462c2a51b5643fc55187950c8223144ed91b313bd23163ca80971b1237c490888c523664d1450c87b70dae23a49b091d914be1b3c25f80891e7946ce04b8d8924220dfc60f9311149a2be46bb880b0c5606f40d883f295470a946d590ff23661e341bf85d7154546ce3ca864106fe025c5048a05001f1bac7a986a50cce18ac9958443037a003a87fc097137e271495e879513aa407e75c8bb29b57025c2fe8dab0f2a379e9808a449b574b2c3ca901f1b5652244ed4daba55a1e5480f80970bfa39a43ca80970bfa36ac3ca8097203e17f487f8de716be1aac8d98beb18ad2d7e2a385d70f6e2d7c2b150ff96b243fa80fc795012e4edc4f589db23b617f480f935f24514ede04b87950bfa36ac6cd87951422025c2fe9418a55b4a447c092aca597025c2fe89bf257a273c3ca8beb13a94af63ca8ddd0d66342a941ca93132d3a368d38792854b0a944f38a41141a4af49418641146e29247469211276e1bcc5b792990f913a3651b832b249629542eb929692771d1c3fc830d0dd63a3449d5283854a512a72cce591475356605287b0854b4af41528df11ab227849418a429ab317f419586410f2a37c46ac89eb13be278c3e8871913ca1a949654d598f2a19046ac94830bfa3af4734ce6914b13566195948f0d623562a47c5fd065651ec3528d599bba342e4008389062a356431581bd1a15521604486ce9be34a447c08cb4999b1e246668782854b0a945038a171be22782152d2bd0bfa0a943ca948514422fac50d54858f2a0a94a42948993ca34444f554859be21e5415294838bfa282c5f58a10854b17f415289db13b22f1c4c6922726bf0e2c2c988dc854b2dbc3ca935f1be20a9450f547f9526268a9afd35f140151de009801728ed347e2c9804f0d6e36d431581bb0362347aa3ec013002e00544615477802a2442a32ca8928c951ce2768540a8db15443c9546ba5d6056c7f15463861e083c4b74c43895a310c25752bd812e28344f38a41104a0caca318641146e29249db924b0de64fa495e8ddca7e729f4424888127e613542998430a8c7025ca25ca0d28c6279aa24c0d70bb21592a22cdcf286a2a0472b943f81ae1592a1ac6dd03f62b02831c02720c51dae3c6876aa1133d648444ce3809e338a8fbc7cd23ed09860b2826095df2da45775131a26235b2894c5492251473e3aa91cea3070d74083810523053c3e6638f0ea8631b74a364bbb998e2eea83dccc720f5245e83a8916a607)) (q (ReplayFast.packedGroup 6 0x16c43cc82ed019a43042e08bc10ff20c4c9cd8d318dae378a5e0ca4b0f6e1b5c9cc91f886230c44106828296cf179c52549638a462f023b2caf90bce16c4337c5c1251516c63ca8af90bce179486082ed0f320f6c4b18765252234541d2857105822f34360866f0b611d963ca879905da2be486085e512c6179c1ed929b0b821d924b1c3db043a1fe418987f10e7614fc997878a8ecb0e448f889cd0eca415421f88cd0412449a3b2c36b06321b0418789631c2a1d9431f83871a61258e04d8a3d127228644fb8a471d86258a57cc7990f2a2be410e933305da16e42db92170ff2030c9b8935519624c5c5b3857507ce0c541f5859b2933015409e537185da16e43ca8c6f256b4ad40da9244a56b1fe42dc87f10e76522c2bc8573256a36ca90bcaf926660bb42dc85b71536059c3be87f907b6485c3f8525f841219a290bc73b24bd2be63cc8af90f320bb42db85b9266652c49b880cd0f2a31bc90b924502b6459a9b8c3db153605840b3877d119a005425b9370a92f2ab43e4533385da16dc04a8cb10122491417685b7012a32c43ca8c6f0b7230e41ee80910af215cc6d98139026a526494e8edaa42b29fc5d651fb860e525a176c2ed0f321e5410e86230c4249a48dac73d0ff20c3466645b1996a16c276dd3731199315631081610b7a2e6ca4884ca96e30c4414182c90f0916c651e8edb14310bb63ca87990bfa48548da85c12182179c17694a10b624d545b892888b63415462a86c085db46d42d890c10c424ccc8fd82eca6671e643108477242a46d42d78e010c4652728dac79926662be620d91b487030e0457c54b393960ecc52153338f2a1fb43ef9332a94b0054a4d52158bfa52943cc9215083652c49535215a42a1e54637921729631fd473052158bfa52943ca8799242a32d43ef933308361f1c95252b582720fda90ac6230c424ad41f091fb242949a6a489268a95f28e44e99005137552b60b286b8a957293c51b8c1514a952a618783f304ae0b2aa53c65f017d2de63f98b78a94b17042f394a4926f28dc52a89b913ce24dc4e854a5a3f2528e3db94a194a22f844fe549f81d25252238c471002d527690a8c0387c2300aa4dd4911199526618283f29eeb3dd42b94c95839a3252a4bc53f0f0952561a582c1075538d600d81691c6a043c54d94938ada03127e3cfc711d952463108623002d37c66f8802b1dde50a631087452851523e0098017007937c60498df086070a4418182f4a913038c2bb53858642040c1149384a9073b4436a544ba0a203caa17d24d08ba1e345ce4ab78e8249ba224cab71c3e08540388448a843131c5e9541f8e861b52260c5bf0b6e062c260541d89d61502a0cca15190e265a9f5ca2113aa321c4d153d583f226a29dbc2970de21b3a61cc16918722a6a6abc68b0f0930e66ab8c38a72b2e6c653474f85e61d3a9c7c797044d11c62388a689c5b28247168a18a6cb0c644e447e5950e17b453987e4a607281450a8a3b237a3832960c51509494ab689889a0a5234cbc388528f94b248343e9525994d610e404740a5814a2752927c6eb1f350a6654d8299051e4a7404651e793be27844f589e51f5e27a28ecc305283947060c683fca33f0a5c7f186d2a303014c1415167a0aa199c2738072918b231450b4bcb86322f2a898c999133a3ebc4cb50558cd60b24333413f827e059c94d8d87011504fe0488093027d406e6b892fc98e3272c4ea89d318e227226b3c06f00da1c52695c8f7127225d45414d1f91de24c44b68a829a1725bc46383a49853274c18c89d315b226825d8c241050112863fe84a09737507c1d54acd8bda2cba551c30b050125fe2a5856900be221c21848ed895a12ac27485408ea71ab41c193828d7316fc61485b888a317b45438b091a1d11362788450844f1e54113879d001e11343a988ed138a28646b594250d724edc48993b1042e1bc453d48ed844e28641138753142e113450a864114021e7400783190d7226b40fc83671ca51d4e113844d142a288450b942f1f022862226c2270f3a003c3a98d6b06fe082c109844d0d4a200492788ed0d264a640b486ff122610f433348ed8426082c7a991d90dd645048f3936501151136113879d089a003a3a9c2270f3a003c2268a190d4a3d4c8ec86eb271e3e6c334901b2281113650c8acd233e2882113c795044e0dfc1a380c7089a2dbc3a98d2b140d1d4e113879d001e35ac3a988ed04be28449d8931b074923b6113837f0f3a003c1a3844d1002493c6b5875312fe261c1d583a501ea0f149af8a3311da2c4c4ff49879ace4ec24bfc37f068e031c5b7897f176228e447689fc92ff0dfc1a38d6b26be03d41d586b9276123b63209054844f1e543a9844d16de089c47646b996de200418a86b30712342c35c8aa3224616e4038806d0de2059c7cd878b07fa018c29f896703a123b650389cb1462290c9a385471a3d089e22687530f3a003c113825f138628144d58367063223b49af8b9a91db190492689ec844f151c226875316de089c2eb88ed12fe18244ea92c1170a4d7c4d1497f97aa19042a3897f26be2f7c9ca497f92fe2702476ca3b0c122f1c4cb935f28f5089e2a38e67130e4d7c113444d8f2a11341bf8347018e1d4c95688ed1eaf052c695d347177923b63a9844d255a052c1bf8347018e2ec44764b0f9476470c5d948ed889a) (ReplayFast.packedGroup 6 0x1c5c49788c3166e2a440ca8717019a15642ce8bc1013610cc50d89cf25fa46bc6308f67204a28d4316916088673d7c2998f59168e1d747b186d90dbe228c540884b086614cc3ae86d722c619a422e845b03d2271430f8ac70c7a0ddc0e44433942a272422e922908652f0638b89db13ca117463085330906277c20d8e9d0ccd2cde4fe8a1f14a21174630853322c628e2461c799048e25c456880cd118524be38b80cd010e51f40098015002e25ec8a0801f08ba14cc3ae91631fdd150e4b884750f2a2b443cc8247019a0c1417688c3166e0f7c71085431382453c4eb454381362ed423b85431782453c4e789c511ae14cc7b1845d0906106c49785c1100e35c2497c92b11ae24644e285b91bc624bc045839303a62e943c9514fa04a30ac36b85c10d9a43142dc84bf25d52f0604d847711b6276c4f289bf08ba14cc241841b12562f042e090c1100e0aac3dd8bf31706277c1dd8243175a51c42148a7e9c4303344618b37013611dc48189fd143e29444f48d7d08ba106c4958bc10b82201c5f08a390c0e19046188b26978316dc2dc85790ae6378c25f948b02b61d24079813925d60b1c1f94b379f5225ec7779265204a411436b8e211fdd11d612382ed0f3229c426284c10bca11d2461ca3f1396230c4f04ad1848e0bb42f38e610b7243142db897d097e056c53987dd25d525c612382ed27be01c4a3a4305848e0bb43cc809100561d1c182897d07ba25c42e090c125f61b5c56887b713f92b46048897d16521edc5684b298f6e290a4b8c24705da1d1c0158091012a43142db85b9248a12fc9458c228ecb182c659430585da00ac1668799013652c43b2830511be27e44fe892113de275c3058607273d0c163b2824705da1d1c1ee94b10f3225c404d802b059a2b441828a1b127a23ec4f289cf25fa182c3038f5f076640942ed8a61166e4112182c2ed0e8e0f740158bc10b82430418292fb05221bdc17a8d71043e276c59489de97830bb43a3802b0122025412390c50b6e16e492284bf0836308c36b8533090611749574ad18122287c6be845d083649148608807060a0a4451c921705e91d9612382ed296225c43cc802b019a0b349488765152327e44e089d72712409456386d70db207a433489f28ecb0b344b8824729624a44176802b01221e6456892450b821d924bec5e71522431454592c292e31e6412382ed0056033451f89cb13c252c4461ca432966409482286d70db207a43348a30848f18843cc8795048e32e44618a4f043a46d2461c795048e27ec299879914820bb465c802b13ce287422e85b114aa25f447f85fd0ab2120c461841b13a2392463748c386361db42998c2b0bba176c22e843389063d64812881f0db22214219476d8c8e51b2123c2ed0f2a1e6431186210bfa091c397821d0ff246d46669491002651f400a808722820c5443f886508ba4f4c05c822908362c9c3b691108b631fd465d42478f32188c31085fd12e2026c1239491002651f400a91411ece219400f845d19ba2e1c6fb8bc0848f25c412385fd05da0b34a5892910b62230c2e090c10b5e1edc36b930e91870bb4a5887470f2a188c3108c6f1ae64a2c97788c301d2453c2ba528ba0c23f8c3328ed781e20d2a2d8c5fd0f2a25c416682ed005652c49488747048e1e6457c85b118de170486085af0f6e0a4436b86d08b634a4404d841b0b62239c4948a1b1c4a3d7c2998f590c7a120c2448a8108b6205c5308ed7033601241218eb495f3276c57c89e4a1ab170420d8c6e848f25c431186210bfa0bb494594b1048e52447d4801328fa00548a08eef12f638947af887f10ca00cc00f8cdd170e37dc9998f66848f0bb43a382cd12e24a2ca5886230c4217f43cc859d01364a4412388df13f227044eb8f631ebe0ecc18d8c2b204a21042e086d7184e4bbc46180ab0d9e406e14293249ecb4c7c1cf42478bfa25c4176928b29620b34948879901361d1c7b28ad1048e1704403901a95a3026c9488f65083616c44738929143627147128f5f0a663d6431e84831502116c530819b032e2d0a123c5fd0f2a1e644b882ed2516026ca5882cd25223d943a3862108ee188c4958247138a4354812424785da1e643108477125617f43ca89712516026ca5882cd25223d943a3862315a211745c3878d0cfa091c86ac6d725de4352123d0250f7238947af89cf076a14cc5d68487048e29fa7b2c8db123a276c4f289bf1c4a117466e8f65170e37dc75493338a661c6c3c685530c7a2ce40cc9400a52325144fe8a1f14a23d9c22e8cdd1d5214cc38d84870c7a066408c88c8a517188c31085fd00565244009947d002a4504019801f08ba33740818533020e3d9438d871d1e633aa479849718f2a1e6431186210bfa0bb42ac87cd11e625c44fa8a17147e021c5f08533059a00ac3a385c1296227845218ca10bb63d647b18df70c7a22c49458c6f0836120c22c88930e56066c0cc81970eba161c3da879107394a2e4798971103e221452189cb29660c6c81286d70db210cc24186cf08b20a14449819b07353dd6768844b0da213a47ba5217843e2c9a893c2bf0f0943566f1808c9eeb0b843c24de39eea15e25e0c71b28252be622e853317c217046928c6e8ecb2f8497e45b181362b4405cc45d19ba37dc5c384831eca02e4083878d09fe4352176c79514921d9457c85e50bce))) (q (q (ReplayFast.packedGroup 6 0x19bc3ca87990bca430478183e30d5e3bc41d29373051e2cde00b8264892f091c1768799006a111433790c115a229ac24b4ad1806a163c00c8e3494d7025401a844514d6415410482932345125e01a824705da111433787950f32430461c905507c61abc24b8ef1074e16cc7008eda8cdf16e454d816120b50f8e1f193d885db0bb42f391f90b821edc5b382ed848e16e40b08a9b006a416c20d8799254e00d454d85b902c2416c933841b0f921b5c95142478f2a292401a8247088a0bb42e090c10bce19bc1098d310cd919be56882ed0bce19ba568c2ed0c461884601926a85db00d412384451da615e42c782ed25562b44972879922ce1abc6d48a1913c628f44cd904313692b4612382ed0c4600d4769858f088a4aac0e893a50c420f6c9b983a529360b843ef83f885db091c01a84451da6163c56882ed139a292c4f1899b06360ecc57cc37721d92b7e52889cf07662792176c247006a11142bc8ed30b1e36cc2de8b9b0c46188401a949100260bb42654ad1a496091e3ca8247149109263e482490e1d243e0e28f36848f091c1fdc5e725c5091e311862124d200d44878247274a03a4933841b088245ac0af8073254a092685d87c8848f092412391f9006a243c1fd843726aa02341a592670f3207a4101865913c628c450a894b13610fee3ca8035121e428c12486230af24aac97281d114ee1e641ee8a910da20dec18487df07f52a4620b8d9092e3136c26a8634886710cc521492188da1062487c249121e248420d94b1125f499c8ff4921806a006c31085fd08f615e497284cb099e52c43cc8cb50ab22ed48ff80290f261014663842f110a292c944920b0bba207c1da83b9137d243e124890f083645ac6c68cdf0f321f2465a91fe921f188401a82ed0a8209243ca85730af2163c97284cb082e1e6436887df0fda0c24a2546d18d76014425442ed80de110482d42498c46188493486230c420f84487824926e60e941479298849300d485186d123f20bb41f0862300de11040e88579018e1e6465a83a70b6a0e9427a82e10a460fcc1b2837b148e2864519899b149626d48b8876302060922487c3e112424a6c4874921806a01bc038844125364812487c0350c42188c9b9808d086e315482d46d195be0bb638582478fbe398201ac2ed121e1cbc3cc824712e2033401a86eb1ea6387436784758cd21e141708088806b1e5401a82ed048e243c5db8a550e5e25c43cc80cd08ea230c36885c1252d11d63ca803505da091c487872f12e21e6406684750bd243042f28a631b0a47ec7d0447585da091c4b88474921f1e5401a897113ce1e6412380cd05da2484497890f0bd243042f38fe314aa19a40f48213041e27447e489b8921f43142db85b9097e056c0b280731fc6497c487492f8f2a00d449785c10bce52aa497c7990f2a00d45208a37124227ec12382ed218a4b0c50e892f12fb1c5c630492f85da00d412390c50f2a16e40b2890f0b6e12fc0ad8073052a1e640498c6f012225c4a4581b525d60b1c16483f317ee0e1c8d6492185da248453887450d3e4302490c2ed12421e5401a89fb149e14cc3cc8a411f42287422e892f0bd2430449acfe325f524be12389710f2a00d44fd8d25248924863ca8035146e293c4b8824705da25f4642847491473cf47d0461f9846199496e4433947e272c4f092f7146100d612382ed0f321e5401a872f043a10cc45186d10c3e1bac7a98ebf262220a433486cf23de454461180888da3024c46185e9218217945318e870a7e1e1415f82c514f62fec04544c19d0e025426284c1011e1b4407480890695228e17680350e5e1e643ca821d0866228c123861f0126230c2f490c10bca298c29f91270d9d230e86285b70b7212fc0ad8a6325d5228e3758f531c3a19a4367878501120c2c491461f85da00d46c2803508661e643ca821d05da091c39784750bd21794531853f0ff21e0223ad0c525864912219c2ed048e1cbc182d3b727bd026e1098e7c806b10cc3ca824712e21e64066830508ea187c45181950136230c01a88df13f224844f789d71ec60c842fb90af131d17de08183711f4a316a296d0d5182900d64978035083617dc33540358c9a026c01a8a1b11f627948d780b91ebe120c316852d0f761edc1da8f32806b026c49a8035168e14cc7b1848308ba116c659871d078e1d7475a86d71f7124d663989da925f026c4978a1b127a23ec4f291af146a2c9c3208321186208a411687931ff23f145d28cbc925f24bc01a8b470a663d8c49a8a150db21d74a38871b196524d6299803508ba120c20d8c6f0b822f843038cb30e3a08bc33f492f865624744ed8af91706277c22e8607175a51c45608b2718a60acc42c8dda91871e6404d8247060a10cc4b884750c3e228c47989f5147e278450b8f6313c224d40ca8321215e266408183711f4a32cc22c8fc4914703348a0947d00260054043801708ba007c2998483083649142e090c10f6e41547f7461f8f2a0bb4123843312e21e64066861f08ea0c14521897b120626044a289fd143e29440ca853308ba2cdc6be84870e2e1c6c38e841b18a632cc63788190b824304403863f055628e43208dd9173e2e440e380488c3f179c96390c5258631ba2a1c533056e3ba432091011cee19e41678b9108b632ca219c97115a21e6412380cd060a0bb43e684750a86) (ReplayFast.packedGroup 6 0x1d14260456d8a8211e4368449781d23e9a1a4c02b2852329a131c0350d724e5c12383fb02d61e642f385e5218217043ca8497019a315482a8541100e31840ca8b370e2e0d24252856d04c50d262298b29146e2cac5204263a0aa24ac25486d10116083414a834904c6079a594cb67165219fc33c80390f6e1e3c3208b83146a23bc4b68b8e965328c451f86d916512d9e51c8b2b14852cde86093f9011611e41038b930949201e048942108f22d9c36844978bce1794123802b285243fc79e8b37092e021c00b911112f615b4320801f284645c235cc3fb02d6201c12387992182308c65e80cd20aa00d412383fb02d61e64611801b18b6201c65e80cd0d72356c6f846b98ada36cc2df84c514ee1ae26adc795048e0fec0b58799006a308c62d85e7100e32f486082ab0b821c5c3a28d5b002600ec0ca8db09be31e5412383fb02d61e6401a8c2318b6179c4038cbd21820aac2e08de3032a05947b58dd9815632a46ec80391b2210cc06280f91be24bf46b8895919f937c633b8a511206260450f871b1f85378e123869f002537665da8dd925fa35c44df89db190e26326ecca1f1342274c1bb8a98997b50a479e801298b7163ca444c2387f605ac3cc90c11846316c066905502d6091c1fd8c2318b631543ca8799100e179c86082ab0b8231840ca8cbd0e2e356c01d8db19ed636462198d85976a35f497e87bb1ae23dec46d89bf13b626344ef85f7077641626becbb514a2240c4c08a3913d2287c4d089d30bee39dc1bb946e9ab710cc33c86411a6328d44ef8d71147132f63ca816b0b82179c1fd880718b6091c62a8c610f3217942a090c1006a4fe423c808b0da20a5410081e7043e3dac654cc8525fa35c44df89db131a517c8cb4c85943e26844e98377232d318600a897b002e49ec8884c5b8f2a091c1fd816b100e4304a1490ff1e7a0a5c8378df11f4245041bb8319289a2a62611c3fb02d6201c12387990bce179486080350f2a163c2bb8b37019a3c0c6118c55812613145e94c23819a031c2a0909f094a013c2298479098e249c38b8937176a10cc33c8b2b0726300e4ef8a39076632a259bc247006a50a487f8f3d166d201e12387990bca430401a8095012200ac3a38541019a201c6018c230036249c08784790b66524c2524c23848e0254048802b18060a443a380350f2a508404692ef08f20b1c36883dd264d300e06680350b1e15dc25280e3284211e20b5c3fb048e43142db85b9097e300c95593a500e605ac611924501161e64618c207052a2f348d64c23a8ea091a0b5c091005605aa601c3fb04ea00d25e1c9df171f265c50a8b7d8bee3d8a35cc47909490fee12380350c42188c1fd86b9218217942d7854116fa2f0c9cb8c032922005400980430f322e3a601ca91048d2df686085e9100e3f8c73e874716f92f0e12e86b907f6091c5488bc18c4618844bd8fa91dde3fbc8124a918e8e24ca35cc3fb048e00d43cc86b921464aac9d2857925ca131c25f8a77152201cc04d8b8f8c46188412380350f2a1b445b38063002a523ca0d4b67811a0a4491f4af9976a273c48c898b137e274c4e28f6315322aae1e485f6926b01bc03689430e2a131c98546b987f609743118621006a1e542b9858f0d7232e44bd8fa91dde41bc932831b15f11ae61fd857925ca091c25f84c7006a1e543ef87ed0d722aac073893500e52aae2bc85730b1e416c046818d14d60e3c1fb4a6b8d5e447235cc7ed0fbe091c3a3879907f615e49728a9114ee131c01a85730b1e097431186210f2a1b4435c80e70612368c1fc492f86d64e8235cc5730b1e15e46d9905b011a01b455592ee87f7097431186210bfa091c3ca802b21fe32e4a48897b0026450400f887f10ca1e641fd85c10bd243042d7919f182a37921fdc2470056021c87f803507f637c485182ed06e241ba1fdc2470056021c01a836b05db15cc2bc858f018e41bc5498cdb1eaa154c205894708c60714533425d8b62091a124ccf507e5091e01a8247088a09741fd879908824c649aa85e70491091e1fd825d048e0bb49558799019a459c82a90c10b6d0bb63cc82ed0b8252c48f842ed8f2a097401a83fb272e091c2db85b9274a49142bc8a7701260bb45e186d085db0dec845834504060bb21fdc25d296200d41fd8445083624ba1fdc247006a0fec13a90c104ba19bc06690548cdf1a5482a45158a2a105c35c43fb87f600d41238274896f0e1c6ad42ed80de12ec045816a84eb515c5fb425d85da09745c7879904ea125e01a84452182179410983e307c229ac1a59373002e15b41324275848e09741768035088a1e645c785b70b7215e40b3827500e20f845358db084eb1d2427382750527082c336425d85da499c123803504ba10dca5891f9052643042b89495069605a40f482070cb222da149d23b052649ca12ec2ed04ba4304149849702d2527a149c2932081125e12e90c107c20f8c8fe803487c30f8476a425da9621c2c3ca824705da1e6401a93970b6e16e49d28a7702ce125c038819f0efa501c2658293040e14541a282cb0da20974982419f8532067a24bc5b902ce16dc53b8579006a4e5c3ca8749096e514c3688275002a08cc101829903cd0bb612382ed0f3200d4222866f2182125c2bb8b6714d605a407185bf14ee145425284a70d5e01425b3c2471872125c1768035088a)) (q (ReplayFast.packedGroup 6 0x451c3f883f90efa014439d87710f5504ee0798795006a02140b58b790276111422085110ff2086412385b70b7e17042f490c106262d948ce819524c24c848a3871704b9091e3fc92a1196214ec5b2878106261c4a10cc0850ff214441ed87f1262e1cec10c4165809e414a09dc0f30f2a00d4042816b16f2059409d87f9047a1c5c39a873b048e17042f490c10bca0c4c5dc83df20aa06540b5825d996a2ed412e87b70dae1e2c76783f884bb240c4c08a39143e290c880822f045a1e4c2a9890d16cd091e04292b50b7108f604287f9006a4c8492285e9218217941898b6517710806a568bb8827705940798795006a02140b587f907b608043f8873b04ea17a4860831307c60fe49b983f5002e523c0e88043027612aa100c085006a2b4461c81690b7e14ec9604165810a1444079c165010a03cc31086230026430418385c1006a1cf42fe879502d61f7c64d416b8d3608720b2c0850c42188c0798013006a05ac220916b02be01cc18381651cbe1cf49a68499093a1f7c3c4416b810a188431180f3002600d40b585e921820c1c3fc83dd07f2316c6d1416b810a188431180f300261cf400d879502ca1e643fc830d043a34d4265946882cb006c042803518be132c29e84e724f103ce311862124d600d40b2843701e6188c310808d26e64d540b590c1040e0d2a0b5c6210c4600d421b808d26e6397c222808516f245ac6c6934d1fb6126493c41658c461884a5280f32556188c01a939703a202143fc830d07ba0fe2079c6230c4249ac01a80f3086e11143ca808516f21cf404681650b824304183828d0f321fe41ee8abb043a32d43c186d70f6e52ba0b2c0850e7a03cc72f8035088211145bc87950f321fe418683dd043a1e243c184990e264cbc9a640f38c461884a52808501e617a486083070ff20f741fa83f91b4604ec099857681e7021401a905b0af21fe418683dd20a10216123803502d61114220808501e61e6410085b104c6033411e825d04c2024c0b285b927c615ac7e3849700a109860098d650e8a1304860425d806a05ac2228441010a080412380f30b62098411ec25d0e29080601a816b01e61e640428441086e091c11e8201011630c4403420182d60214079823d006a111412394b104021e6420d91f2847b091c01a8437088252c41008445012200ac3a3808d25de1c5416492dd069615c42dc40f3810a00d40b58441048e188431180f301d2004c3a3823d20fa365406285b502be01cc6dc825d85922fea11ed0c10b5e42ec6dc40f38c46188401a816b086e111420d82470f3203cc93f8247006a05ac21b8441010a03cc3118621088a1d1c04692ef0ada1c5416389350fbe1fb485181d107f103ce3ef8e62810b08f43ca816b04ba1e6420d8035088a52c412380f304c6496c0668441010a1c5c3a28013032a059440385b9055617042b58fc705ea013c65480391b210bd63688432810b08f4a58816b04ba03cc123808505ea35946f190c085eb1e540b5841b006a111412e8799048e03cc131925b088206540b288070b720aac2e085711bb1021601a8441285a41f4039803508821114123869f1286004c2d98084847b1e540b5841b006a1114a58825d0f32091c079826324b611045da823d08660d2413086d7213a25b41fd426184c24bec8a8423d806a05ac12387470882097404a85410f3203cc13180cd0032163ca16909f00e6013c14892fb047a0b1c1ee82f484c700ac65e425d82d6106c01a8445048e18840798623002600ac12e879504c61e6492d8433069217f4663874700322ed41ee83fb213a0c0c36b90c10b5e4c3a1fdca3511de24c44e4899714722854a0c8aab1ec50c0e20d8445086642743208bed06060dac4e786d913a50c0e20d8445213a190432d82bb03d24ef45748349198e0b3423d8af903f20fec1848303043e32a4642867b0cfa137c32586d90a122eec4ce4303888210dc18182f504fa4b9c24f43fb93761b644db434993ca27a464f89de84c700d4123862101e6188c0098747126641f2079c247069203cc100d42918a903ce3ca803502d611141a48799088210dc20d82472962098c79e808b100e01b492d83fb01e608021fdc247006a05ac21b8263011652c479e83490f321e5435c42018882201c15580cd032a111420d843307f61c5c548821f007235f46c289370b82080424fc49f0ae924de01c8bb51b522fcc56d8229135a25444c48b7d136d0806100893695232ed48808c85146a23bc4b68931178524de187827c900f41248a846b9819a1114220841b0b1e50b47e38073009e24dc21983fb0e2e1ae40638c210b821b46698864126ae196c0fc8bdb1d1635c44db46b9976a1ae460189c88d7337045da864126ae196c19d8bdb07663a2a1fdce870dae42744e489df229e28e2131c26329621e5401a816b088a1e6422084370836091c9b58015222e1d1c49a86cf00e6074416382c903ce4ba4032838f07e5098e01a816b088250b4039858f088a52c41a48799086e106c1238263019a3f1c01e801507f64bea2b6c6230c422a4400a4349848e05ac20d8035088a10dc3cc825d0692188c3108bc10e8e023497783fb8dae10cc84e89c913be409451c43498c461884131c02b21fe3794043930912f505ae12380350f2a0fec0b590c10bca1e6435c939704c6006c0748349019a415485d84970ada) (ReplayFast.packedGroup 6 0x4ae45de8a3d0f7e0bd45198181040251c458a842d057234aa2b5c36b139d145640f8b91101a13040828fa48a23054c1cf43039e322a249f98bbe84cf099c5b78a4684cf286401a802b0f32065c9258cb50fea1d541338511001e49ac27b8a3d277a282447b89751466278c2a38321040214541e29293136a1f143e386d70b822a1ca3880f3177a0b2418180c722e5145627b87f10e2e14645e992290cf602ac53345118fea0f6c3e2932f16a1118e16082a285eb118c17a44c1996629f40828ff685eb181c7064261807600dc47e8928847b10ac2b3419f884e2a0a015c795032e14440cb823d0e8e00d417a802b033e024404a8799019a28049a28a1f13b6286c75e89c5182a28543db88290dae4bbc97d866704c2339481f80730c3e043c91642f58fd608f2130c0912842023211ec19f143100ae0cf802b1431067e0cb8511006a065c0cf8799047a098417a80cd07f62d7c2a3864d059a29444c08903128a0804176860714c210cc96f449f86de0dac1b889bb13a60e044d0449791fa19dc1af44338c0e191c3248809020a314447e8673060d0fee5af8a4284c3283c4ec8511140e24944b088e3059a282c7b182610c0e1d9217ac1970a220bd21a4c32120250bd61a485470f3208f401a819f059a2c34a1b8f7307c6175c1fd8a3513be25b484482f50402181c65943fb8c82475c62b89e487c747d4a1b4349832e00d45028511006a1e64503823d13b2067c5078091032e282c36c8b15182a40940f485c1290e270a11ec34904790f8687a870c8693065c288423d806a067c015823d059a503c5258a470f6e1eec10c86df0dc240bc30586071a5508fe55c820f00e50806305904a833f492c3cc81970402067c3f58a46833f1e6411f819f032e08043f58197196a0d2451e83dd0fea1fc4890871717c60dec4da4349996a151c01a800f1ee62c34166897513c628cc51e89cd288a2b54530810707922e5a0cfc197033d080639e821d04010c1e305881314c2221c7a68bbf0c5a0adc72b43038a8e25d45238a33139a182ca228a6084031fcc10082e50f062b343e3426394ee456a0cfc19f07c22a1a11fc7eb03e108f601a802b1411080639e87f30fe1065e01a82010c4618840cb80152922004c8a080350bfa1e6411e897b27ea021c01a9477002a004c021887f10ca00cc01e80f3003e08742a38bd50ac651f420d8e2b095103ce2a38be10ac63bac4b88bbd179238345498ee50c72041c231817b119203cc1158dea847b065c31086230f32021c3108623002a5244009823d2216007a11ec0350c42188ca3b9141002a5244009887f10ca00cc2a385fd17923834925901722223bbca2480f3820a118c230810714ce151c3208dcf01e61c748804197806a080411e802b006a1e643f583dd0e8e0b342fe826313b64d1450f8197047e286a0cbc3211252239c65087b71eb218d431c86d71e6e1b3c1e48197050a0e82131c263047a00ac3cc87eb0bfa0bd616682ed0433175c2a38ca1177a38345e48f730c6a18e427d821885db2604521890313d20c842a387930c9238344128bc884c708f401580350f321fac16685fd11c625844928a01140e283c4ec8263051b09845054263847a1e641ee87470bfa08fe3fc830d043a1e24291823e84c30c846508f591ec609842318cb3020e0f242c3895d06c509862c58cdb020e256c79b8edc84bb203445a42478de6463c9f4423d806a080450c8799006a17f411e8b6f0e7a1fe4186821d0f12148ca078634847f388c31e423d8f3200d416685fd03e208f449c8a3d281e2ef45e48e0d0c72045423181991be508f652387990bfa0b340f8924b1792331c70685471ee62c3465a8a3d14662b546e780f30bb22f645de42198332045446442018f32089a0f8c035141105ae2a38587020a041c5498f731c1a2984629883515a603642338eeb0acd03ce2308107020a500448686dd03e21962042d275141500d604280f30e5e00d43ca816b040217a48608a630ff208f2100c21904021e5401a808502d603cc3978a710b72230c8618fa1010e08fc8518cf50ff22bdc3f893d3078a0f6c94983211f5108fe0798a710f2a086410080850e5e230c5bc897b002a00d40b590c31aca431477787f90fe20f141ed823f1f52503484b42198402144404242018f2a00d4042816b01e61cbc2fe86210c461fe41008cb92922004c00a914110ca21fc10c85e92182298c11ec3130f0508660428795006a05ac100872f2186021c9eb82191dde428c83783711526336c3c885510aa6118c4a38a9914ce0f141e493c91f5108660428795006a05ac86180870ff2086420d84452222190484e865b0dae07e484b93d284330dac861808705da00d2100c0850ff200d49eb872f061a0f7410087890bd241442bc84990ae908065318073060e1e0a09dc15f1e2104ce1fc813307e903ce0428b79006a1e540b580f30a221fe409d8445086e110410c82470b6e16fc2f490c106262d94100948b0fce0fe209dc0f3010a1fe4288813b0f2a00d40b592ab272e08f42e090c10bca0c4c5b2825d17720f7c1fc83f5038206ac1bd85bf00a2145425485230c7d09761ed83e3209a0fe211ec0f3010a1fe401a813b272e4aac288879502d616dc2dc8cf504ba08f4a3c8735185a14f427394530f1612a418a805084bb00d49cb80850ff214441ed81671062)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a8c1c3804f22ca04ac08581b9039a022c694846d01d612b425584e90ee71dcc0394937846e0c24140493588de24c629b84a891eb28a44848a1a91d3288c4848a1482570e1c0958346918b17fc07948b5941e287c516877b8b8617fc3bd48a3897a106241ac6af270520a669685c3145920965d887f3812a0244184828100ca0fca3f6c387009e34a425684ab039e13a43f5d15f00e51f9e4628a208fc300ac31387f08f5f34b48d047ab82160734684477f86ee0c7c652477d8d2a199a3bdcbbf18f618d420d8d968ee302c40c08a788ecb0dfc6d6473f8d561cf62c68f0289331e3492642e78e7a199c04a82e709321e0239ec6671aaa1e2c24cc4991c391b462a48a2e814b0e0c05246bf8f220c9419185890402243235cc93f0acd19de118885d10c2202404185510c0e117c2c2461f8bce180c4ee44ff9496291c24b91ab17d613fa09dc13b149105ae10f868e8277291c525813b02d617f430f86b9092e17f46c98d6913ee26d41b791d1141217f433b929506aa1f5235cc4970bfa187c6c98a09139a27dc1b5831923a219de2fe802b0d2a484450c87af0a8e1614229868f043e20741ad862b078a348c1d3816924b1188e74d82011441188606b817d0675187e5b6802b08f6187c5268d93269217043e48b090e121c1c0b09299074e0fa460f461f88f629347628a091272273470a93491c860dac18c863d0b8217642c0857d0f921c7c36b88c91a561d8c15a90368b03066c78a413b949605ac24b85fd02763e0a2bec53317421d7209dc5fd0276179c57787c91cbe45ac3328b09122a058496e413b8bce27341b583190afa364c70a87c90c7a2c240e08161210a04ec8b580ed0b36455a2bec695088a19ac54f901482d7292c0b5920f092d05ae2be8a47005619c42fe8cc7149a364c5048a3314324a547628547152604140838daf0b0227341be881d068e18ac06384f70ace159421585d902d516062a3906b11ee3c642c086dd150234ac4258ec08b0324e447b8c2f14c234ac75881fb0cb115f652385fd092e19c427fc5e70f9228cc50c86d7185e336450c8975127223dc7628a6109fe425420d86570f1a3ac4082858689ff25d4762893918a62b4c50c84ff0b3636bc4cd847b0aa2119c66d44ff9272044c2c789f71c2a3cc224fc3d32389125e0158a4c8867011424443fb958627da1f1ca1123be28ea1cac01723a50c1e0a98ef886071a5c7dc42ed841e2ae2130c6df0e7d096e2a3836b21c23c646e782f504022a0a10ec1cd279500ae3ca802a825b498c09641fd941e282c60a8a0483e3106c2b4403593ca277c4f49337182900ae01a821d00561e64007419797e2158a015c1fd03e2065c015821d0e8a131434f86d518aa006415041fd83e207f401a825b043a00ac0cb8799019a08ec13088e712ca24a49a28a1f13b6450450b83df06423af409789c514361eec3db8f630dae199c7dc8669083626b475a81e90ac608a41ca878d03be3912130c03503e2087412d81fd04c2065c015879904761e640668b5e84cf3d649ce908884c3065c0158799019a00d411d83fb0c9a25ec35f812f093e098438b882904cd098617a89e90642240c4c0922904c2460a133c0cd07f6294417a819513d20c844a289031302193438e849705da298407c81030b0610cc4d0867d039a2a9c0df83ff28d50986528922905ea27a44a2890313020f1c42b830705d908ee4718961124a280450789d928ee281c0ca83df025e282c7b1823b0e36488211dc3211a1a48a45d284c114fa08bc1e3810506c507f601a821d00561e6411d83df03f908ee01a81f1043a096c3cc8197025e50dc11d9345143e276c1f08a1484771e6401a825b032e07c4015821d025e50dc11d8261161a0bd4133830303fa175c7e787bb1ebe065474987b7076a13745408a6107c228d4791822b064245dc117922911d20d8a1f0c641182a315a181c035043a096c1f1428d8e3a502a133c26713d104be3fc812e84cf277c8eb89e4847700ac01a88e312c224945008a0f13b251dc5038a050642065432087931ebe08ec33e867b0b0215f438b836326420f1c3fc828c8477154c2a8822f045a299c5d2890d0c0e3f144248679039213fc31e41e583ca08ea12dc7eb03e108760f8802b032e00d412d821d0606228a12dc1f10056065c01a826704b64fc4181c745098a29bc2df877b02c24d9a12dc3db03e20c0c3a28a7104b64f22181c267032e4a6c0f8813f006a00ac3cc947712f6005c00a808708f2219401993f50c3e1c5c3978aa5003e2efc20d8bbd2452343406383e10c9a0c0c9e48eef0dea35a41a386670d820df43bf461f827e25ec1d2829722463f2c12d85fa87c300d4a3b897b23ae3792133c19703e2087673193bb0fc22d4a0f8ca190f32065c10e80cd04ce07c42a38a4b16be0f822b6d1cd12dd0f8665a93530f25087650c8035032e099c3cc8a0907b64a6c0158a4b0ada291c10e87f90fe21cec310861f07c2199a30fc3db0ff21fc438b80350c3e0e9c1d28161130e4da2310c035196216fc2db81611305187e2eb8547160e3f3c51e82f51d2628cc4e68201220210945448a668adb00d413387991412292c1ed929b005615b430f83a7074a05849b4820b04260a8a30fc5d70a8e2c1c5de8a3d139a437459c87b704c23a4c06783190dbe1e4c47a881e8adb175c3aa854723f2) (ReplayFast.packedGroup 6 0x1b542df897685e7284474d856684370a0413f830f043503de3cc9463009e0e1c49b82f321860f6407b42f3a8c6013c0308041070e24dc3a782f30952106c07b8ad707b2097c4bd83099f9e4502179c387009e1a2c558828107b20c3c07bc04f02860e1c49b83e5039a06e40de81b5027a022c06f807308861df48b38fe309e616ec4bb40618082013c1c38937007e0fb41f7828112de018c8a981b907be164c2c7813d100603dc10d813300c23fb40a1c46d087212a2099c073161233a207bc06d041e03dc7ea868d095101060278387126e00fc18a916f12de08d403181cd008204cc03682c90582083ca5483fd22a606e41ef87ff0b1e04f407b8fd502861a2c2488b70828717ec254876f078a1b3c7418ee7149904ce027803f062a0e1c8b7896f046a01040e68073043601847f6846d087212a41fe87770ef901861c380df0f55010603780710a7a086c221870d1aae12a201fc387009e00fc24980610d4624dc8b2813300e6050c18a916f12de0bcc03181cd027a0384020846d1fd90bce29e89350e6e13c43c2414382860384909414385e6124c099807300c20e1c02786a322ca24dc2b68c63126a0c2423681428adb1a8c2218435011e050a184c2f3092604cc0398061070e013c3519165126e318c49a83090287022c4898143218600ac38b8bb322990c26085804f00c21a8c2c78c6304c62482179c493026601cc0308387009e1a8c8b285832426038480b846d086a12a2099c0610d462092030c4930216163c2c98387009e01842b6813305e61fac03980e1026a506c9ff82ef0ee50bce1c38347019a0e1c09a862706120fcc17982eb07ae0f746de905725a5189e07093ff202e04d406683870c4e0d1406687af1b7a024c3a8826d07e60f649698a73097a1b32313c0e127fe04d4038838702da486c13683f3018e0e1c13683fd0fea0f9412f869312863074a28413380c2124c085858f0b260e1c0278627061e0c24039921301c204d49ff901702661e6c3d7c7f507be0fda313c387068e25bc1018387009e0a0408581350fe609022c1c4eb09da1f222b6c4930216163c1c383150d6a2dbc597942b20f213ac2fa406180c2031c9094537941e287c51685c316b50f8660a8a1a8287241445b801f1aea3052099c435002e11ac4984061870e013c41a803f009e0e1c09981c1027a0384085858f0a6e114c0a183e102961f9c2a38f570aca386c2eb862f147229649068d1d00c10f862498387062a1ad44b3804112de00747f6414382660704085858f00560f8418a86b502850f861f08829141d0f866968829140a281c12f83e113b114de099810b0b1e14dc0158829140231ec5014143828608ea29bc58f070e14dc10f856d062a259a2b6c14b0fce151c2b2862f1c1914de29b8a17164e285229bc537140a2c9c50345378a8e15949818b27268d124e01f838701d6073c684423b870e013c2b682808287013c1c387f280830e1c0278311008201ca099c10b0b1e04cc3d788291ba104ce2c980cc80830e1c02783150a7a259c25484350081042e01f8387009e050c11d84b7018e03bc0e081330a6e042c31384930b05189e0858537007e12dc0e6804f070e050c07786a3070224dc00b89728b07160c84f84ab11da13a41888072821700fc02783870286038425b81cd0a6e189c09981c101de031c021846d0926160c01f84b7009e0e1c0a180e1047603bc0998537039a189c021846d09260704063909f250a4e0c10680730a7a042a29bc5370fda14dc01f804f070e050c07784928a6f08ec02786a308de12b429b8073104b0834187896e8fdb04cc01f84b70382013c1c3814301c203bc06385830fda4e0c08547ed870e013c18a853b050225bc25681e108d601022c1c6af0d6a042e08587af10522804501858318f51ebe41486391a5a283a313c20322aa0052253c46b091f189c015862a8267013c1c3803f02860384077823b27fe405c247846d0266124e01582270f3504ce01f804f070e050c07080ef04764ffc80b84b7039a11ac00b813307ba0fbc1eb8dbd1a024b4a099c03f096e013c1c3814301c203bc11d93ff202e07342358017061211b409987f50ffa1e6a247c04f070e00fc0a180e101de08ec9ff9017091e464c039448f886a12ac25386b50a6e51cc27587c888f31f1427985f484770e1c075812b839e34a201fc03f025303bc7d3403f82560e1c027803f214a04a41a3410b92da23a447a810b116a287a085c8fd1212114c5168d2d1f9e33c431f40cd80561e6a01fc7af0d6e1abc06186b50fda04ac07c8387009e024c08581b9039a06ec69480c701d600fc247849308f2105c11d8825074e170406689430ac92096500825f019a257211dc1b90ee606ec048809301864cd427a8983104a1c2c1d388290475260e5e283a714e625de6de92d2807f06e43b980c701f24ffc01f8435094e13ac27684e1266a1f24414896d940225764848a029053250c4148564928715242a38a12916b34b460a482590060fda3d7c7ed02560e1c0278943012607349c18bf90f5e00744bb47af82560e1c4a181cd1a5203ac5fc87ed009e4e0c049909f036606e401f8825250a12ac106841700e620c427584ed266a0e9c8a287c90f5e22d24a1c95d2425209601f843500e60c3c41247ed82560e1c02786a3126e250c006846f0fda257607081109287)) (q (ReplayFast.packedGroup 6 0x2d4424793de96a30c647648d4d10fe2194019891127ea23643dd86d707721b3476f87171a851f963f29454801b0fc48a68017002a004c01e800d0b3a180c57d83c51876229c5a8906f070e0e9c827816d031204f2462ce65119218e2402c5c719250fc61f888cc896f005c00a801306422bf445343f187e22cdca3e802b12d62d94006802b12d6005c00a8013007a12dc1c3813d0b1e031c8a089110b862ef21f8cb3728fa018c015896b04861e0c7d08017002a004c43f803d10ca00cc5b8906f007e0e1c777831906d62314063833d067607a415c9141091e09e463d8909159e0fac1f88461020a2a9c3f888051755231600b801500262cdca3e803f1dde0c6400687831f4221fc432803316da22dc67188c512221ad48a0825b051a007a5b8c02b16a225aa5b6c02b12d61abc4628b65a0de2d466229140918b19c4006802b12d6005c00a801310fe2194019823b19c60c544889141003e170c4624b37805625ac635914096571a748004b298c262faa466c799010d1e0e8a080150026005c3c1801f0f2e021c3ca8d1122991e0e3ca8063002e0054009803d15e64f4c3cb87830d621a94a3e88b722823094043478380c6005c00a8013007a2bcc5948eef06fe1e5c043914d22822caca3e878306262cdc11390c11b5a123c03985b7097e233259bd47d21de25aa595c063002e0054009803d15e62ca4777914106fe20043d8914d0f2e4d7c2c6906f044e1fac6df8a928f07018c00b8015002600f4579914110021e5c04393d308ba08a4593867f222249ac38b86eb0f052bce3598af296534534594938f12d62cac8a08613228251f400a8017002624445ea8797010d2cae594938f12d6005400b801312224d7c83785c3171a4502594d3d3002a005c0098043007a1e5c0439141165251f4358858d09561cfc20d8fc1116d2ca6400845d285e41bc1c585910f62304c352911095f31c5c34745fb802a005c009804300c617ec577c68f0f3517eea53865f123d09962fd8265011e022c0468a8b24d50996047808b011a11148a0801f10fe219401985c10bce334c2f7896b05564154384866f04ca17fc355866d010e163c7d081e9042641bc77786390ada18d40e285310efe31ec79b8b9108c208ac53e48bb8d2a1a3a2d2c6350c7222ec53085311086218c6f684b30b4922fe036829720ad1b0e3ce87cd0026005c00a804300c645043cd848f0d1e0c261b5849f0c120c640098015002e21fc43280330fa2351c184847b0d361a8c00f93d30e3e07e4530833d1a763b9475887931ca6401432d85510db610ba184c36b063218243e88d47093e004c00a8017006651f418482430d3a22fc00f89050e3e14cc75493bb0c7a25ac62288c886131e743268017002a004c9e986c306122414568c7ff1ac12b363c68017002600541b591410f9a1e743cd87170086018c347849f0632351c01991110d221a5400f947d0e3e14cc3048ea90c7a2a4c4644abb874e05b4827806f031220c4264834b27621bac36648a9a2822ecc38b8609187a1f340098015002e21fc43280330086018c3ce879b0ce21a3c8398911215e41bc549810306e2336c3c885510aa60d7c2848a6110262024447822108ce22a445f8697222122fe00a8017002622a43158abb159a21fc4328033187a22fc2ed85dd14c2020c54088b90dca1ee415c82b51582440a55dc721193a2aea566c723205a2aee0438abb072922fe61e8015002e004c454862b10fe21940198c150f6e1eec732839524d60af43718abb010e3274530907b150217f43018d4d1ebe229477788a728124f7a315c013002a005c48893f508561eec2b18569018e157c0f4833722e63bba184d47d002e0054009862b122210ac184462ba8fa1f348a0862b117d2aee3e68013002e00540218063228218ac5d987170d1e1a6c34e947d27a622fe5d98b1305ba18243d98013002a005c43f8865006630ec61e88a715760aac7da86e503ee3bbc3dc87b7215e0ad46d388be957738946508f5b1dbe371c6594ab18026005400b887f10ca00cc48893f50faa30f41e88ca111b21eec732917e955747341414aa59422175c52c4a9181a6159253cd13707e529c6078907e94df13bc1a592630ae217d24c1d47f1441147628e84ac92e7031c0778565142125b6400859107164d7c3cb87b11dc628844ff8a450d4a26f422e8c1314750fbe4b4802b130902c62a4861b0f6e158c15e818109ba2e44408805f1072221c457896d0162036419783ef0f2502c600480b1219d25b62a4856309ba10ac373495d801202bc8948f970a0612ca4a1ca590c0628b249ac5a30b4e3c3c3b949319b4a2962489cd79143d22fe2e089a10b8e265494e8a9b117d23b63098e0c91d33a6c01587eb8fd6250c50048359b764a1c1b048259af6284a3f6d44714b11fae4a18cec82af055c91647af8a120ada3d5c22908b61c6c33f47738f6e1eec269817721e51d463018a248d17275c5f089e48d131644a4446278db643f22fdc6fd18cd160e22b845b14c915b62e48c428927100423244919a5a28b42e18a0e87df3ffc373426393b626fc5c5898c81ef06ec2474061809e0e1c49b80f70b1e018207bc4ad22a611b48a1406180c2013c1c38937007e03dc10d8063039a098c18783fc84c700fc07b804f070e24dc10d806307b20a840da81bd07be0104346868904c6) (ReplayFast.packedGroup 6 0x1edc8648a1e84fb09f436b86ed14c6296445689eb204a1edc4ea8aa506f636b2456c27d0e5a1bb452c8a630dae346c5178161115a1b248bd48b7878a4faa456ca591a3628bc3d385c10b791e9e3db8a588a1f346c517449587c63f4213ec27d043e0c54396869d0f0a22a452b86cd14421434784804113460dc4081836106be1e9c1e28321145e4f244f5427d862a1cb434e878511522cac287853f0d9e1254245916f04fa3afc1bd88c691531cb4377878509c3138436648a781220a841ec83f8914b0614a18487f8d6616440298aab0501219650685cd1455215e39c873700191f960158a128f5b0afc18b47ab9da216dc48a848f11e213c455b47a7921228823b8c32113b51b0e61d857f1c091a4e0f980071fea0ce40c08df48c57202475684010acd17ee86094688a831f4416e87d489571abc598446b93f226741c689b682df4a0c50a403d807a19c40b780f1095601c47ef854108d60d1497982c900a21f143cf909e88d719c40b780f1095601c42a090870f4e427a01ec67102de03c425580e908d600f41038d6a8957334c03983f10f9111ae7ef843708d615cc669837f068a4bcc16480510f8a1e7c255416f9fbe018c1a3834b1e8e15d42bb908719a617c421b90bd040e1eb401e8fc7012605bc91b40638ffa018a2d2c42b131d140e4cc8a45142e135c50343f189e215ca096c5730aea13c43a440638f8e04b403185e7271d04b63e287c709e6005400c80871a0201cc7dd80c12179021e036903880c71f143e384f3002a411c1618cd300e604b40c881e3204100f6047808d01161e0a019d10f0749005e9d88344802b1f143e38ad716121c240c5926304161a4a009c9ef1526263a006c00d229a021c466400da4d6018c00693d30f063e84281837507e225ec00a8017002621fc43280332282127c18c8d470b4a00f471e8fb503f233ec19e8a811722207c7728a61106e3ffc2848e5319b6036a01ec00d0a060cac38b8015002e004c01e87831f4216943ea83c5074a248c18c91410f9a444456689010f2624442a785fb114a19b437a93c88b4b1e0c7d0800d27a60dd418c8d472282127c00b8015002621fc43280330f9e142c5cb8a61020a15fc3c98eb11599140e8c38eef0f063e841f8897b07a222a201ec017002a004c01e88a687e3005c00a801307e2140c53688a68a0749ac1f887cd0fa61f441e285fd16a64eec6de44b7867a0ce40c082bd00cd0fc69358717001a1e0c7d08013002e005480b8eef0f9a450418c8ddd091e229c45f93bb0d8625ac2a78acd0f2509964b8856284bb2ccc39185070cfd021e3c180870ce21e6a043c02b12d6021c2a79140810f005c00a80130f063e8404388b70c8209944bd87930f9a00349e9886500660fc45718b150c820dbc1148be3064a0c8c7fd8b270a12100412e872887e3005c00a8013010e22dc320802b12d609944bd8793001a4f4c789887f10ca00cc0f481ed07e2244418c8eef0056442425b43f18b9a14a49d78563084a19543b887bc84cb005c00a8013010e22dc00693d304ca3bbc5fa86d71591099600b80150026405a043c017002a004c1328905202e005400b8013010e2444015896b0a9200342e1856308360994482926b0de60e5433684c900e208521cac6f31e4109963c18fa1001a4f4c00a80170026021c488802b12d6152443f886500661734294861b0f6e158c0c082bd09ba2a0413288a706de08a46dd839722ee44a428185a684cb005400b8013010e2444015896b001a4f4c30d8529030217343db82bd10ca21fc2a4856309ba208c4568b911122210440f88850c9a0e44681840308621b9c3d584b2810f00ac4b587cd001a4f4c3c18fa1002e0054009887f10ca00cc043897b072a0e4413287f9003e35d48a08c7b1212153c56782af020e17fc230871d0b490e5600b8013002a229c3c18fa1005625ac00693d310fe2194019914106130dbc1148dbb078e0f241908acf26fe252a132c7831f4200ac4b5800d27a6005c00a801310fe2194019836f045249ac132801f2282153c15787170e3a1f841e2929306c21e3c191832529020d5a157c22906de19ec3c7835f06b60694323867f1e86215c0818105121a29f47b78f4884cb00ac0068017002a004c375872f123e1b3c9db866d042a0f6c55d4087802e004c00a8265166e51f2021c54f0c2637146208584801b0fc48a69185002e0054009800d1ad222dc021878307e2453480b897b06f61f5455883c51b5a07441fb88311005010e006803f28fa004c00b8015202e25ec6b490af0c5622da006c7831f423bbc1b583f1229a3bbc006804300c72ecc8a04043a4d61e0c1f8914d0632005c0098015007a229c0218063231a0f14043839516561e6a043c71707e245343c18fa1002a005c009804300c61c64043868f074a1a5c8a0848f052e0c2445b403d96b24502018c3a119c20abc144400d802a005c0098031120a0fc48a680150026005c5a8800d114a00f41e5926b114e0e943f2931d074d2d461e2803d87e2461c8a6403187e245348c483f1229a3bbc00b8015002621fc01983191d9200f4453926516ca29b41e58b59067602bc018403da0de0e1c00b8015002600f403183a516a20a8c18782c104f12d9600b80150026229c9328ce096a3005400b80131dde003445283f1229a0e949e484cf097e0a5c00b80150026))) (q (q (ReplayFast.packedGroup 6 0x1a645bd8a0685472ee40098bf90d621fec36882a307161dd43e185c107062a5c4e042a397e6004c3598bb90ab2357c15185c30b491b465dc86d08b4b004c3588bf91772357c2b185a50da12ee600987fb177116962ac842b0b4a27c472589c08eeb1dd441383fc97f72c4c5094bb986fe2ee43e24bf996f6357c3f54bf1935e15244d547058f1a153c4f889af249a2892381ca210a9e28ba1c1cb7b0ff60e0c3e343859dfa28421c1cbf300261acc34c86b1063217045f886d70dda0e0c1c246d197e627249b2911917e6004c34c8a310d6626c41b3822906b60f141e584a113bd0a8e51189af138e26540348a0280271fec00987c6818b031404540138f2a004c18a8bf317e21bb43828a8719a6004c5978191031e062c3fd8797244632d46de87eb05461e4a1f3c7eb0f250a8e5da8b9b074e0eac1f383d905461ec400c811117f2164c50c899b178e2822281c45302d50e161c289c2871b0f7c1fc4385940e28145fa89aa870732d46b18cc10ac505be4f5831b13a9021e3688a1080272fc459781910e0a334c5438bf30e061b5c3ca87971b7a1fac281816f010e0e141a383830026007402887a9089e3f5a0b7c7fb0a061e2438b8bf10e0a334c5438bf30dda1e543cb8b2f031e0e34601816e871b1fac6de8bf30b821fec2f9838d17f61f6c1e592268a072fc43828cd3150e1fac5f986ed0f2a36f43cb8b2f0322063c38186d70ff6307429f801302de17cc92b83f882df0ff41c583651c8d020604089988027018c1c28383231605bc2818ccb002530765f8870519a62a1c3768c038fd61e546de8c0298270e9c5cd890498074d7c6d7438d871a36ba1c1c383068d2fee01e8a3b1dea28425fcd4990b2d2fce37e8bf18ff61f125f6c34b075603040c4803297a71a9c9b04ad9a1362cba537c4f315b116962d28990848f1bcc74f824714dd243e31c890f0c6911e623c87c696fb1ff43e38b7d1a012f0e4e28dd30c1200ac4ea48a58d562ec41c288a4978306f42474bb9965e1dd48e0834694df29bc3e440e581ca022a5d8c70927312eae2458fac9727147c2474385870a44aa5c7c6eb1c052e361fb83fd05ca0c5a5bec37f20312de62878a5881bb049409380ad01b92cee3988733001922963558132868303541bb86dd0682159c59d879111490d0606a83771fea19543bf8341030a3faa5b8c71b27a21d723b4c80908462a020dac6eb0dda1b5c38b87330e621cb43b38769001a06bc0da8a3914862dc40d783fd078a28e452189d317ea26ec1c392a896e3190457b8be3137506d6397872d0e661cc400681af0ed21d9c36b83c521be29141fe8365036a27ac1908b7115ee2a544de4b71a51a27aa0dac7330d8e1cc400681b507552d9636785190da5260e36786d509ce132235ec5c3145d00f635b803d13aa1af4508858d0ffa356235ec559271e156401e89d5145e170c3fe838d0d7900f635b838300c627ac01e87970f6229142c688e926b62d9201ec7fb130628443cb858d007a29124c1c55913062db69c78dbc930728842a3806313d61e5c4c18a451442151c027875316cb025c51d4b518632273a59bc9f913fa27cc7d789f48faf507484f45f3a71e17cc6b687fd09e644b41e283db0fae2cae7738a2e8faf4e3c2f987fd1ada13cc89683db1b7a1f5c089938f0b8217cc03187fd1ada13cc89683c507b61f5435e89d48faf4e3c2f987fd0f2e35b4279912d078a0f6c1c485f5031e0ff418a8b2b166e26744d187190c061f5a59bc25f271e17cc3fe87971ada13cc89683c507b62cac1c68dbd1bbe2f543ea89fe9657289457d8a4495c717a41134ad9874e4cbc0c58072959b039c0454081844e281c5c685c1010245e255dc31915b12ade307939e9537431454d808a956339a45214aab853e0eaa535c725079a1f4a4c3c6471c6125ee2228a6a92ef19a43338213088e01ca48fc4b900191c5616482168e1f180c4ff44719476180c5114417a0ea23ba0abc37b1f4e038448f87151f4e031c046803f026204ec7f1844d0dae105c5e682c91d2a1e6434386d502ae2454972829d08e1055e0f4870f0fd6055c4bb825e82af1fac387815712f625de2b3852912ed1c567d380e1011a00fc098813b1fc611341bd8715068925ee4b0892511c6282c5018dff13b125de6628a228e2b0b2410187150116139c20c491f868a080c045491187b20e923a1c7410e860032175cf9d05d624161ec800c8e1f27f451c8e8f141d055e5178a1107c63a4209dc06f00da03ac8ba87148263055c09d944f026104ee1bd83150ffe2cbc57b818f285504c61bd834702621f043fa837b02ae1e5c04680eb01c24ffc58487b3068a0b249d3870f1f76241409d85b6920b00cc0b68091130d1c3e972897684db09b41fe413182621a5c1bd911f068904c60ab813105920844482870e82630dec1a680eb0f8e13cc039830f050604c41fe415786f6055c488837b068e055c046913b0f8d24461a3834501ca0b24039890589e61f1a466c8cd0fa9055e3e087ff0fea02341bd83471ad20d1407a82c9040624142de85b909ce4e9c90885171b2a01cc263800d02ae401a482cdbd0fde1f541e283a7119b0f2c91548c78d3a0c5413d408d86f60d1c1a280e90406231c045c08b0119231e3cb808f09e20dec7ee84e7124213cc2cd8572811f0dec6d69440811b023c046800c915b) (ReplayFast.packedGroup 6 0x1b5c43b89d311b2270a43bc02b0de614d443b889d9cd627a243bc5350dae50349c848518de61bac29a86d710a221dc015930690ef00ac43b89eb13c21c643ae87d10c5a1eda43bc02b204a27544e5891911ae25545f5860d1ef22ada428ca5110a22792429c9eb1a22276a428d025139d04ee1b789b706e204ec4ce415f82be022a2adc4c7087e17ea29ac53510a24e3a29ac55b0a6a3f8c0b086d7074e06f461a8f1f17360032428cfe302c21bdc429455b8ab61bcc37585351fc6058437b8a5114aa21445078853a1824d42428c945005629644e989030bfa05c4429836b1d8a21dc2e085d51302240c1c8817110a20ae4033485193a60dac18c8c29067a031c4284877863218e431a85810a563cdc15c8abb1191214e2fe8945005629640b8831906d640dc4d0833b1d8a031c42885c10c7218d42c0852b119114d67f1816115563f8c0b08af50dee2a6c29a808b03224e522adcfe302c21bdc2ad86c90b7e1bdc2ad86c71fc605845cd802b103a003478f851b1ad240649318be706fe1984577455ba57a4fb229aca9b098a16fc0c5816900e612d404544fb8a8e2c42019c19119a6179c07482c10065127e3e3849f0f8913063c687b70ab6195a24fc4f307ee0fd40c782c700e511ae2ff846b236d117e5e284f30f89008624f858f23c6282c23d8113040200840158a290bfe170c6068c7b177a18e481884fb0a6a05ec0e488531139008624f858f141623d408291e3040221dc07c88ed08f6044c4bc893d11f6294c8db8c3b1c1a2d445ec89cf0632512460e85c30baa28a40108387009e1f645cf8cd108be07040e4813d1092212c06384c11a76159c7fa8430973f25e449e88c927991f661e88d470fb100862e089cf13ca478c5058979127a23ec4db8021018e21445cf4021867a159c7758020983b38345df86390c6a3bac0e484fb109222242334bd986fa0d1c06380eb0aca17045cfd455148d2d468db8a53093e163c505801f149e383447a810523c6080443b847b022625e449e88fb05ea11845338b51139e00fc7d589b703d20abc12787251ee12d468db8a5312f224f447d83192892460c1e88cb3119222646e490aa95bf18e42e0945491eb3a5c47a802b14a52b1621c808a91db127c2c7811311da00ac41448ed893e163c5288a0b14a646dc10c42e585ca44da43bc01f149e0dbc1b589b7007e273a10cc541043121360778bc506fa1f148568cd28d130dbc15790b7173e041c3c6878f26fa3aec6a38c52893f007c2ca868914a62d644768689236e294c2ac801f149e42bc4e7836b0632127c4264851839e4212426c01f149e273c0898979127a1504426930d067a0ae44be83c310e221dc65988511d8d25f60be81850c7121362a08ee5109a060c5ec484d81b620cc41b8cb3109a3b1a476c689236e294c4fc801f149e044c4bc893d11f6328466c85411c4a3b7c85789cf06d60c64385c3b91aa61ee2344c9f9022625e447d802b1452153c2ff868914a2171c3858d1b0f76169c47a8639057a37b44208f5a90f70234181470b8b8e17fc2a78ca10f7608047138639076a37a2344c5b1148d042e4fc91af147e25e447d8c6b145200ac52991b7170e37dc2c5878d1666504200fc7950f2e007c1138a291416042c4fc8a3f1436294c12ac45d11d9007e3cb8a3f021627e450d801f18d628a200fc6890b22095400f843f088e1e547ef8a530e1601cc43d8fe3148d21ee929925f041e0b0404590b526711c2e07685e90ae9095650d887b0d12042c4fc8797147e2b1451480bf26ea28d4385897d04a92b1650d8797147e042c63589f890f71ff465d8a468d13164434480c70aed1a2656f810b00aa1a242c8887b01da3f7c56f801f136e273c5238fe30cda07a45624adf8b2215cc554801f0d5a415489e866688d700ac51442ef80aa051a00fc2ef14a21e543cb8a3f146a190408589f90b22286c5a58e070e2e086c34485730aee007c077906d139d007e2e0854f145243049fc801f180a3a1a10dced104350bbe1c58797147e28d432087fd1976398450d912114522d446fe4255817e35cc830421b9ae64184366410b821628a43cb8227285a0e2c39f8a351fbe273c51f86410ab2164c23d811312f224f447d83190f26305c4db846b0d6e1ff450d8a511a9a15442a98fb5183a086c859881e8437013c4e78113127a23ec41b880d01b6074c19f821b250a0bbc56f82551a1530760f481f312de20341879379103d305e18c864106ce38ca085c38b0f2e28fc0858319183a305c51a8c8b143530763fe8a51183a28d4355873f14162d7c50d4c1d8f2e28fc320810b063237f450d4c0384520d9c7be48a596fa4482085ca1b139e042c35588a50e7e29445af8a0a82170e2c2c9879514a6286c3098797147e273c0858a4716fa294461d90c7213616747d593b125a200ca5fcc07d00fe1c9a5f9c3db07ed20a65058a2914a2171c4bc893d11f602c44144bb9a18215cc2ba916b08821d223fdc6b307123b8c40083150b1a21fc04a8ccc8f871e5c015874726c51dd642b868e835f0ff41fa81af20991d1e0158a4d0026286430487458f2e4742368c5c318f11af66ee92252492275c63c89dc833f0be40cf8e7a8d331c8415b45a5a55a268a1c1c7450e8e0032151c6bd1421004e1c182a300261ac43598bf316f628144f689ab184a28021c1c2a30026)) (q (ReplayFast.packedGroup 6 0xc543c241198c12331c6508e2518ae2c7c22c88f71466162c37288111e02213c08c8ac498af1f442a087d51b021d5462a81a519ba28cc37288f72335315651986e51a5530e64da8c3906de2922620c61d21c930e662a8a4b187247e49af879713ee0bbc5048227144e17343cb82270fd6158c2158c4098ab26d41b389cc98a32a5c5194c419bae51ea61cc9b506da266a61ac69b0a761e02021c54f00863b340048e2e98632e4431381fb0cb930be3ea8541196606847a0402d96661c8c0164c2d88561e3432d8b8103f207ec0f98e45102a2e4426f84d90ad2122406a804898531a5c0664c2583e6196a611c36b06323b225c2c72315c92dc618c836b12b30eec6a087ba923b1a7418a88a599321e12446c6410f262c5419687b884c7194c80741e183c20852007c797001d095654a878f17c5003e131800f044e27744f0879513d62ca44ed400f801e27949af8263044e27745b8922a801f095400789e113ae276c22e826313b2089c4ee8549173a2632131c9e104c6308c4f2426384aa1a944f08263134e276c429898d285e1cfc4eb48538b222232131c38904c62004612426384aa1cfc35689e10f621e549ad859100a6098c10f885315e6279212ac79504aa229448e89d7126a269c2c689e113be23741bf8c17137d1afe35f835e926b1634771491d93c222944ef89db0c822d2c38b845d04aa1fec84c48a593c2431c4f488a501d22772452c9eb0c064cf212ac22713ba1e544f5825513b226342e186030a92236c4ac891d265a004c4f48ca1170a24d212ac9e113b2089c3ca89dd0a9227ac45289d704aa276a452c9df0c820e2c9af90c713d21ff44528bb50f25003e4f0879d184a1a949af888d0f2a275c2c889db001e36f4834495d92ba27a2612c9e513c2308e3ca88529843275c63589da8ceb1e3c33a835e981f07cc5418fb297b3142c1698cb2973f1b740fb8e8e92bb236c2a485c30aca1eec0c085630f6e13744ac82bd1722224442085a3080615242d385a312ba054403f84b296e31e5430189ea96a317845484af58bbe4ed45df4aef97fa4b82571d10d13c92b1647281c8957b183c47286389563183c85f40b1816214a2553c31f019e0cf2541c78d0f22394a3b4ceb10cb2195c0f9876893033f8c4bb49799dd610c2071c5751d96038a4b0c53314a125569de940092a34f0470648a5802622924a6c78f26f925163208b70927b1ccc7ba48f5805651723adc02b181d05b63968d9c81d33e043a3408b81d2022a0aec15d0115058e0b1808a81bf037c04540e381c6022a070c0e1011505a60b4808a8183030404540ab8156022a00dc01b02d9043600d810c803300640b64111803204422e5c9af0b9a26aa2bdc9a11376048c4fe41658a92172c86c40f38de600e43c18a1f01e6268460d8a2c81e71bcc50f86eb14a21cf452a8a43007228b47f18783039e03cc50f854f148626044818c7b159e242496d846101f22a9c0b240f3930225144818a0f092203ca0b2c981128a240c076858f088a059482981410af626ec02283650b820abc128875b0c69185630a93f6919717fc4ca4783945a17fc50f4449889228ba39ec6eb0de600e43ca88510dae346c35eca29127a28ba0c3c6ad0e79007e00f899c81cf1e5437980e700721b5c5bc81870fa911265148a251e5a27c20c3c0391b79039e3ca86f30072232c37b8fe30dea1bac1e288f501ce254435e8d05129a387c22492330826061c4aa87a307e5061e2a284910dae061c0e583a9053a1b1c3c185210bfa528a4aac6f70dd634141fc8e1f062e40ec17092330da9254607388f5078a1e5446580390dee3f8c37986eb0d7a253491e8187074d25368c883168d7b124435e40e7878a1e5446580390dd61aac4a680e7244925367f18d05074e387c0ae8ac491eb1cfc3758795119600e437986d711ea2944521920d173227f247ac8f5129a007c9a5494d8f6e171c49eca251233344450948f592621eda476cb8713e1233e8f08587170e040c4c748cb8f2a232a0f3c20b03cd232e37980391fc61bac36b8765092236f43db8ab0913b180c4d748778c062652428ca5114b2287c5218b291459156e8bc8a0685cb0ff417283f681cf36f499640399fc6039c01c855b044e2b8c95580f10cca232c2ba455b8f2e00e2152c3c507ed00e6066855b005614d415286d700721edc09dc02b01ce3f8c37985c1154a4aac0788665157a15d201cc0e70a6a1bdc7f186d7007223644ec90c114e100e607386f30dd63f8c428837106de04ec07386eb07963de461d8b1710ee227455b80370072320a44ec94d02ae254243bc8cf02ae234a428c6d70de61bac3db85c101ce3f8c19083cb187629b47028b171a8e00dc5388e1b11b2238c4b08ab68ab700ac37985351139039e01586f30a6a23b444e88770dee14d4860802b0dd63f8c0b886d701ce044c0768c210ab6090c42890251d6d214646d895913ca27ac4df89d713b618245d987b917c21c841dc85db2429156e6ee9225245e279448e89d70c122ecc5a0871f0e42239446440e7805614d43758fe302e21b5c07392251bba4ce446d8959123a26fc3dc83b90f6e30f481690cd0bb62a0a073c6f710ee430442885350dea1bcc83b80e7040a08d433581e7088a1b242cd934c81cf1bdc29a88770ab643047f1808b01ce15e471b857491db1e5c42848778de6) (ReplayFast.packedGroup 6 0x16e42fe8b410382064a68ec695019934462338e19085d0c9e32283270f25342e3518a4499f7204440f8847101a100c681406783f20dd40338c07056a3ffc901400b8c6a14ac00585a299e324c43dd8a5899db05f40c08126995332a44f54ce9803a329a666c205041e01cc0af915099731ccc367829122f91d1682e8a1881cf039c3a246ab8c0628a2073d38f199a1aac1bf8c1f0f2e039c33486670426110c21c8cb900e533363cb86ab01ce3332672c15d074d338e04480950829333633486671246110c21c8ca689334fa437991450cce10542218439012a022465342ef8932293417787fd15ad0bbe17784990e7e4e3c17784990e7e28443558ccd0cce2a9420d80870ac5333624c8a4d0f2e039a5b6cb5f14411afe4d18a2114222db45e3449985de1afc2c68a3b0f2e29144de8499182e27525bec6b11002356235fca3b093227543cb8227010e41b452244998f2e0bbc51d8499149a2df452c935f14a61b6446c8fdf14211266510837f1476291432089bd05de261448389a306da040c11484990b1a2374529828d0d7d25b68868a2e89330dfc50888e9044e0a8c74642ef93fe26f417789a30f2e1262177cccb12da293466582ef13aa26f41b3911b14b227fc5298533063216445108797148a46e4073845d1a4a15dc54f866c999727fc3cb8cc5944229141138cc198d628ba65ec41b1d3d32e60729222995330ac4ea4499948a288424c8fd91441329e36786d30a3213223a2cca70ab21d143cb8227144d329e39f8a088e8b29343018744994b2e645294c9f812a486262fc54f1431315e17d86e11759315600f8a2918a3311450d41af99a60b1c0d7445b8f2e116a61cc10319d530de8e78a4488b748e422d4c35a41a290a604c72d0d9d2a7654e8b9b0b7216f428b800c953b059c54e488391060ea25c2c75d0ec60acc1698a7e96ff036c00392cc958b12cc2d14a5d8ae21f245388b088ae3334c1098571069525d621f866c8ae3334c10985f1161215c433645258bfe37e4484440f8c021714292863485b7174c40f42998e3a4f9a147d1cb0cb104662e680b080eb19f416d867880af01d414c89f7081e292408c805714321644029899b051e27346c0942f171626d449cc21f15e5015e50c840f1492360477189b5053227dc03a8057196a4932147c119081e29246c0837f051e27dc293c58d11b9141642986b305dd0a3e6c0840f1492046450c828f00ea1b5c5c385050a9e266c51388530b2202fc52e450580ea286422e828f19b504662078a490232116e3ca8a4c823328242078a4900ae089c51385490b9a360408c86b118a227da08cc40f1492015c1138a27051e360440086d70fa21c5c08c8780851f0a3c8cc440f853227dc207828f149a116c6508ca688b70a3c52680570f3a180c0668a26881f01d402b8cb5170a116c2938a4d0cf200ac2858d8f0c690a6603a8057196a4ef4519828f149a01d4619847b11ee32a46c087550dca25d414c88e515de17740be87ba8533327461982990c1e2bbc65985dd11324f1a14ccca11e5218f2147c057196a23dc654802b144e286405bc5ff0b8e1eec15e854f0b0e25f431c8e930f26169c0cc80b717220e648ac407b8ba6352a03aca3d00af015c3cb8a4880af360402b8735149a1c5c03a828f144e29b43e993db13c5015e03a80571b021b5c03d8a4d00561fe462f8a27197a1e0203dc28f144e01d414c8f9900f50a6603a809300ae1ecc6c086d718720dc418a899b0f0a010464c853f09d62452147c6030b8e32847328ca680eb0a3c00684f70f32293403a8a271952327a147cd8110ae1b5c02b8799149a01d4513830d0f0a046629190a680f7278c19083cb0ce24074662407580564a0401586d71b02015c42b807507ae003427b8a1900f627dc29d8ca5186901d601586d71b02015c42b83a7074a058450c8075012a13dc03d89f721ae14ec5628c3680f729343048c570bba329a03ac00d091e0c3414782990f0a13ac039405780ae00ac52691ab0f66015c0158a4d1b021a744da8c390d3604643ea83d30fa233043388755127225d403a800d09ee2dfa03ac0570056293461d89e319724f6202bcccb19c60464666800d032a1ecc5138d810d3a26d461c869b13ee1e743388ca90eaa15043e8805718aa01d403d8b1d0a12371c4cd88f714661b94604881f141242bc4e6920706321a4c3da8e3b189d015e02b85d30f7605dc2d485a7081e141425989391d65338e5138cb919c63602660c3d119821f4a666ca27197236046668ce38bfa180c8a38a4c999b13dc6508ca719971e645264ca7995230f46534cb99b021a744da87b318721a6c3cc8a4d078a30f43e986710eaa25d465c8cc1946627dc80e82251d4a0b4c3c8831904a207a432a89cd008e266c1be90af069a3dfc50441198f66360434e8c390ce232a43aa82cd02320f141eb83dd149a2c5c4f183211d923302662cb170faa32a46c087550c1e330662a8057197104666608119149933066c086d70056451c93c8a27197b17f429190908233046450c4cb9927243e208ccd810d3604644fb4ca98dc628ca653c54118a9019642b80650d1d32961f68784993f171c3018ca10a8218e44728c549927023c92a8fa699071fec9c74c619bba003a62fc3df228d231e10188c698b7215c3c24c578c121f542a08e651c4a3b0c6508c54958b)))) (q (q (q (ReplayFast.packedGroup 6 0x193408f81278b8217242ec8a2f1422048e3d9945509fd047e3ae876305a6016432c81e9130a241c4a4863f0c6a071c0e184fd1346020c530886f05fa40140f689d506fa0d3407789731d5a284207eca5314ae196432b8985120e252407e805d09b6108c26a8e7712e218fc3b184fd033a0b4c4648c53010621bc17e81ed06f209144068325020303ec1af40fd94ae294c32b865903d201fc4c28907129203f40fc81f303f626f45c28b91103e14cc40c804d0202284449f8e4511c1040629989ff120e261440f8885083615642178401023e031c08089a30246163c1878cd30ae5048e1c3804f12de09e4351821f164e2912080c3770201047e80a8a2f18f62882080c1270c623bac51040fd94a6295c32c865700fe275407e8101080a100485789a3173a2882080c559130a241c4a4810106ca0dec1be89bd134607dc4a7881f064a03ec442835f085e09145d6410183d215644c2890712920d3406380ef0202268c40f8885085e14cc5c2894f01f6048a080c1e905560acc0fb8cd30ebe26f43e4808d06f630dc1a680f128a903f64ea865903d203f40fb810081fb195c508842513aa19640f48985120e252440f80fd0f2615344a78101979a26f207ec9071292255a043c1e9130a2524063834d06f60df44de914b134501fe5298a5900161b643f68a530016296436c8a57130a241c4a4808713fe14cc65280fd13aa053c03f9171200a2e9c5c2407f8db22eb41698641182a2ce42ed8b91102229fc4588fff109e07e4395877f00fe13f40e48b4081fb2964529800b0db2021c07e852d0cad03f60438a5914a6002c36c8d1b145e19343208c15148a29342e087ab18dd021e52c8a5300161b6468d855914ae2614483894908f6021c1958a2102021e343c786450c82190c60a87b90b8217742ed90a31346047c32e8a8f08362204443857910823ffc02f80c701fa0ed405e85870346055208fc2b926262e444a7888901fa36ac2c44101944211ec36c8559130a241c4a491710cae106c9cb89a3182a1ee42e085dd0bb60ae42bc8b91103e04d4063888506f207b42178ba51dd6040427e862d19660be43b140878016296452986d913aa053c23d8559130a241c04381f9137a293408f8a20829f0eec2ee87be823f241c4c286d90ab211ec04381fb048640944f58d1b145e252408f8657026a1efc19b8333029e135473b89710ec6182c5ec82d322b9053e0f4824308f615644c289071292207c5c28819110a01342178eeb0bfa182c31893df1e6e049c18794711346342c4b741358bb6207c5c288850c5a4f8208fc1f303f61b644c2890712921e343c78643182a1ee42ed833304021452043c6590cba1edc3dc86430bba176c1dc8a8c8017294c51d8135023e021c36b8b311a3a31b40058a44822b424c10a400b926228bc52c8907144236f43818ca10b4e1b8436f80b70c8e1924766800a810f047c51d8a59026a294c37086df0dae2614483894914222a9408a814f0d2a34745228a2f010e33c429486050ac6060440f8a81110a0a64136414f8dae0476333841b1fa104565298a57026a28445528a59023e1b8436f86d7130a241c4a486350c721d5c0e0814f13aa067c4d191b3121e207c442826d0ac615a43c88115023a3e92136c47b1476106c7a6877d080e100433c8a44833f04d452c811f14761b5c401803f06fa3f4420d82e50cd9053e508863908f62614483814f21ba256c6f4819b172d053e06a856521ba25fa08fca5713fe294c2998803026a29640cf841b0912120c51d86e10dbe1b5c4c28907129209b43da8be10c7e17f4283819d02fa2e4440f8811112232cc42c884f0392011c08f811b137a15a4508843f088e09c4517850f0cd21a5c522822b08ae07fc71d8a7d09661dfc2d5814f1fe5143e0f4821115fe2752138cccd24a509b609a8a5914761b5c678925304da2a943dd426d83d204d45298a5713fe33c451d8803033e529c299841b09121b5c13881e9008e26f47dc826c84e3295c4d190af04db41144ea419f94ae27fc2998a3b14b21b8436f86d7130a241c0cf85c10f6a24c455285d70bba207c333866d0af2221461481e91aa226f40239045134603bc4ea419f94ae27fc2998a3b14b226144838be10c7e07040ce87bb02fa207c4088885109e07241388a11130a241c4a486670cda07a413689bd008e369c2438507033d09c651d89070ab23544333866d008e26f4136c27104d904d652c850f147604d409d8d2514a626144a48d2913fe14cc5f087630cce03346148671137a329427e863f05f206742104d299a3a199a09dc039149904d651d8d25126204d44ff8d1d0cce28ec498813b14990bae48a848f0b6d04d651d8aa51a4a170449885730af229642ed85dd0bae200c5298985120e14cc5d68ca505a61c5c17580710f720ad453f881f048622146a88047134604e409a8b8c85d7294c52c8a3b0b8215cc5d685330af2176c2ee85d71a5204ec61382ea9a530bdc51d8a59130a241c6948c290f7226f415a881f110a354402389a3027204d41fe4d298cce41543884d259006295c529841b0f4e24c455294a7087e111c22289ff0a663294241850908a61c5c52c8bad05a6176c2ee8985120e25241758c370f721a3c15a821f14fe2e44510836f1966251c10042eb975a0bdc2e0813b24a61b3c47881e305820bac039905102be) (ReplayFast.packedGroup 6 0x34cc16a82ac8a0302fc3c944ff8c82285226ac94111fe2992268c0c70ab243b405984450aea036c089859a892f168471d81d71a6510461d98ae700560ecc3dd80a91b6e0dac20844238a663542208c02b1a9a23ac3d983b30f7612442088d7f0ab2409426f86d708020c6c563833b0576208c40f8b9110d220dc4208a2716fe3e8c8788447087e406c6534411805610443fc802b082219340548efb1456409402b872f07661eec69685c10dae0c6c3668423078a3c949c0442380561fc428b841506d643b2208c3b3204a1b6421140a98f2a02a205fc2bb22920cba054c0bf01523c1a05fc797017e02a40158a3b014a0e4411384110ae640949a686d91da22df45294411817e02a451d841125ee294a208c59113460bbc1b48ac703d2104205fc497005602a405f8c2b05de1ab43d98aa50b22268c1b48ac703d2293401c8668892f0ecc05487950f6633c2211cae714510ec604a80910fc102fe05483b30f660c6c3ca82ef0d5a40943dd86d70b8219a40f4833f018e15d455240a98762108c05481e9082201e2054c3b101520ecc18d833f004a19343dd902509be35343aa8401017d02a61d987bb204a137c6a683b10eaa100418d80a911de02fe79983cb1e3502a681283b30f76137c6a68ae70762108c2008fb5015223ac411881110d220e405f81e903f210444d740bf8ab20ecc18d8cad08ae0cfa054d02500ae0ecc3dd85c10dae0ec4211831b0722309c054833f018e15e42ba80bf0b1a112c768893d258601bc03882eb1f9a245428f90e90542520a054d02507661eec2e08fb509be3534200831b004e07cc41188691df2052405485b8876310041d990250f76137c1d892f71f6a007c47d8ae70bba208c4088869108e33841e5836927022b1c7d182ad090701f40a943b18f2e0ecc3e687bb0b82409436b842306360e44573848300f21ab435e83b10af2111c21f849704e219a46c492112909125e21183b30f9a1eec2e08ae70d7a0c6c81286d7076215e4670814922d5120e3e68a3123860e443fb445786d22dfa211d38f084511461b480da88471ecc2488c2a88233b8c3598389062a16442c6918088030ecc2008ae712d1101634e9096880316741f78cc70c1225921d8c0c7067e07a4929432f8ca23e42176c4051d410ace32e865908523edc7ff8ced056a2e42136ca1114b217344c28907129201fc3aa80b0848b101c2d18e0d09a21044280813f88623864233413b9512158ca248fea814b00ac08e8a3b014a294c177938f027e1e5c2c885e714b21b6486082ab0b3a0fbc1878a21148a294c17782430b8225240d189ff0a6604ea0d1c6b7009e08ec04a87d6827f00ac052811d271e179c52c85e505de1f0c2e08c93195222dc9e4413b8c6a1d743b1860b0e3a2f648ae40a5a71e1e5c052802b126a0bba052c02b023a28ec522864105de43040098a590b8227fc51080a5027632a452693b70e2e2d2a09dc6b30252014c18840a5814a0bba08ec02b023a04fc09d824514b104fe01580cd03460bba09dc13b0056047409f826d044e29348608039041e494a136c02b03df1ecc03f413f80561ecc177807e827700ac08e8a45027617044a4875503de295c09f89d5262243045088c05169a494c33389bd03d2106c114824d1fd2158c5ee878d0f223fec33d867d25260d7c28481a5013d07be01582ef033a089a09fc32b005604fc508819d065e489209fc02b06320474522864d0b82241c4a4859d07de156475e8a8913d643746028497249e3d4c006819507b204fc2fe85af0c6a18e43f786d3144223a47e8903102260a1417a8b871c1a3bac6f58de914ce11f40f781de833b43042f482ec823b06741368797023909b61368b68823b00ac2e08a5900fe1a4498890c1180a04720e1ceed0019067601582b305de067403f9225150e17b41368b0916ee070a0cec2b3005648940ce8496865f43042f490550e022ae421f925f05820be60b483aa856700ac34b82b30bce43042f48797041e2ae403f42b380561a5c2288a5916da28420d1c6ad019904ee0d1802b0275068e01581a313aa0b94929820f21824e3c1598a5685cb0bbc4de837514ad068e1b2802b03460d3410882ef137a0dbc52b41a38056068c52b935b05dd068e0c8802b0f3a0b941098a8700e613cc277807f0346199a172c36506890b4e1b789bc856700ac195921e85332cd41a5426da94e0916543870924be00ac2288bb1244a070e47a8a4c83471a44066419f865e328a0cecf53249e00341ec881d027d055629586010c6904d65088a5700fe17042ea85d9026a1f2436b80d30c82190c5228a4d026251544de909b06de055404385610cb905564d18a210fde18bc7aa4135942217642ea8a5714a62614483894913aa05540ce81350f1e487c131419d9862159c3c68c251c8905564ea8a110bb217545298985120e2524067856118623ffc09ac9d5142224ec510412787623be2091c22106bd047e4b9834681fb2f8c114835f06c20c8467e40d394a6193403f86590cae07a407e8171023e14cc2958127026a27547d589a3038e18e40698dbd0bce048a069cfab1346284406988e90ac904d609a8f19144104d619589ff0836284409a859d00b626144a48a211b7a31ec77586391a2210bc0e194711c5104d651785e7212a09d42c785fd1886268a093c1710c9a049a08fc17114a6)) (q (ReplayFast.packedGroup 6 0x11042bb4355839e0fca01bc03712510cfe76c820f19a500ee04e85c71a361eec2d185a7057a134c0bb8f32806f0cfc01589490c1200dc01d858a867f24b42a78f72865f0c8c9f74329813a2f2408284fb0faa15041aa8f86864f057c062430793b227a430d89dc85fb31144f742f1853e0a5c0b18159097a01ca177ca6d001d0b6e7068a0e8377177c6e540a182060d7c1b0879103522a4a04ec965013a02840dd863c85ab0c541c38966856303e45cb42ad8f8e099e53787c483df1abc78141d782ba01ca0ddc5ff0c120fba073c73f01cd05e630191d082a710dc2b9411d8dd6302205dcf7705f902a6002807e810f02a44f580bb023a054c39686cf1a9e021c61380a902f201b47438291001a4be446185fd037603140eb80e10fdd05e608e81530e5a1b3c043917d04ce05e4396917d0d9a12fc6138d4f03de4ff40af85b901ee0312133c005215e4aac078834b0aea38dc9d841ef80e6056c0e5819282f31ecc0638a1114422a945de408782a602a40bc80870bd2430408e81d793d6001413e872d1bba1b3c65c8e8727f202240dac08b0695047600280cc810f047451d85c1015227ac4838949130a28443db87bb19521b8c37283b71722021c3278425065223a4193418791a218e2043c5630ad2152c043855e82f3047451d85c1182a294a0a9c0a913d602ec0a981790dae511a0bcc0391476298c36b92ab01e2106ca11865c82a700140f740bb80062752054c0a901670a741eb83a4815302a43d9800501664f24377807e816702a436b87b307b2453426280b30daa0e8c54e85c10f4d02ce05480050f6606d403f40a98f66001403f8f9916761b342628f9b0019029601c8d1d166100f60b08a9c800b1e5c05980a9149a294c1778a451442001451d86ad0e7a061c33389ff083631ca002ca450166293400282ef0c9a02ec01e89ff02a6029484a8ed10b7a4d340b0945482a7330451040bb8152294c52c896d0152294c52c86d9148a19040598005014a32ac2b940b38f2e0bbc9c78a2f142202a45298a211b7a02cc66289ff007a29645af910d147502ce17786b70d4246c44ff40a985de3b8c002c797000a16342c8805305de0e24054831515e61fec178887e81530014510858d13fe29142c8805313460bbc5298a4d2236296405489d50ea628ec36c8b79014a02cc2fe936c816716dc25f808e815329144d18907130a163451089ff00ef117408183690d0a2e7422a936d18964f0a002cccb0b1a164c35f4003815210440018a57000a0ecc18d82e5067602cc4de8e551ce6009c0518401204a3e343dd40058176090c059802708020ecc18d8ae7204a1eec15d84df102202fc423879300ee001400381d71ec902ee20880030152295c1d9832b0f76487c325407787661eec05993811686075c2d080048007028c00180b3004e10041d990250f760aec26f85dd07964e040eb8f35204a0ecc3dd84df01660aec0138401103e02a44a0831b017e125c002879280070ecc3dd800306d6192a001d02507661eec26f80b30576009c200831b1022208c423886900f2090c05f8793000605e4002800703ae0e6c1cf83cf02a50016059902505760ecc3dd84df0802009c41188691022211c18d8ef90176054c03e81a10559000e0018077000a2b9c18341798166409415d83b30f76137c0138401092e0b6a059c31b07660cfc01280a3080240943dd84df030602cc3268f33076632b41b580a906363c6c20883cb14ad02ce18d83b3067e1eec0c18025195a05e42ae80b308a20ecc3dd902509be1044200831b106620e442088111f6a0ac478d8a3b073e0f3c2d0815282f30c6c1d9833f0f76060c81284df004a32b405484010f2605e41bb80c9128228dc7ff940282f30c6c1d9833f195a02a41958179256e28da0bcc3b30f76060c81284df004a100418d8fb51f6620444118847107221a45bf8ef90b9a120a051c0a908020ecc18d90250f762ce426f80a30ab205e42ce85d304ce32b419f80251022208c41c886916fe0ddc6db426782f20ecc2088b390f76409426f84010ba6009c411886905aa168442d831b06561e4c133832e82f31044195817904cf090c6ee417984ce143c81286d907661eec59c817884cf0e4419580a90822409436b86d907661eec051855909be2ce4200831b11fe28ac51b9231185219a40f48cad067e060c4088823107221a422b40a3880202a428f88ff08222834133882f1082437452b850107661eec812831b0e96144419f855d019e120c3c980a30739147e2808411204a1b6459c83b30f76143c28f8a110e9605e628881791a660b540eb802f10cd144601390250db20ecc3dd84df1672100418d8811104602fc423885b10d21e4c0ff82d50176144228fc50f004e409436c83b30f76137c59c8401063643741338823108220bc42d82d509060cec1ba81ff000e14460eb9322890743741d987bb204a0c6c2ae80cf0f26054c0d084828a1f0ecc20887bb204a137c59c840106360cac656833f06ee00940c188111046211c41c886916fe157406787930906487c051c3cd079e028c2884483a7022d0c24180a28a030ecc05484110f76409426f8b3908020c6c2ce861b0ba6219450888e3124a2044411881f107221a43a58497195a0cfc1bb8b7e892f0ecc3dd85d3204a137c200831b092e1402156c2ad27010b561d9831b073a) (ReplayFast.packedGroup 6 0x22a13dc6b30f161e8c13d42ef88020a3c1828b3b0e2e1e5400286cb05de059c62683ac85df0c1438b879505de00121cfc401051e0c1459d8797044e1e5400290c1122a12fc3658073100e39c42fe83899876003a182c28f08021e5c1138305071243041e782eb0b6e1b342fd839f10150f3e1478401071245f43cb822721821e540028305001e0f2c76883cf255603b4581938a87131bc449386cf19320afc3c3879f0f090c163cb8227060a4edc499803d22f90a3e50c83ef14961e5c2008227051e1acc7718c8307120c54429887f00a62d82147ca33086a003c3ca80050c121e5c65a87d5078a0e949d88d6b139a015c14744358f2a2d64002440187de1e543cb87e71c0e0fbc3cb87950fce0014200840716b2479a203c797044e1e542038071097e3f34891875b05d6362428d84f1156a15e453480c0880f1e543cb93c907ae0f64006926f098a4ca2200c795000a18243cb82270bca2d640078bcf27910fbe3cb822700261d1c2f38e610f424254768875b0b7a1bec09643dd8ff63b8c1c483150e66163443f43cf8af215d42c68ed0873f0074830427184e2083c10280f70b6a01cc56680c486131a943868976854b2004358837f0f2a00145e9931100e61f54911818d05490c1e04e803708ba1a22163c32113cd0a8e36a85171305034e5228a3b0c82034a142c06d03a108966328a6d13b904de5d782168063027401b832114da30ec1e58e05203a3b242858de1010602d44348030810f025492b8a7880ff0b1c3e24043807e0df4021802b215e0f3c09b8043215e00ac01f837d02260cac23d849100fe0b340438307078a0f741ef800d044a27744ed85ff0545089601b809d09ee1d543f5847b064236ec1ae821f21ae419c1008105044a32cc44c828500b605f40c34285813a00dc65988331192036431c856505090896112822f13650c1e01587f909220fdc1fa81c1039a0c34006873b16ae1fc2166c7f900560df457e83db17e62c6c0e6801b0032048e070834680ff00ac248882900fe048c15183db074a04d47f383f2826b0b843d64123813a00ac24887eb06561e0c09188e71402284c2b2861b12a6060413090f2824700ac248832b050a1eec3db826107dd01fe04e84910fd60e44190808700fe1e0c3db8f59076e1b7c0918285161a04d2142c5ff1405048e04e828480ff02741c88087064212443f5807f0f6e3d641db86df02460a164738a01026b017c44382848247161c592895a810f124418387bb0f0601fe04e803709221fac51689bb143e240c1848a0e808742bc0218137007e0df4089847b00fe021c091940f073d048e23d84010246280409a860916b21f5499b83c51f32366c9e483a7153605a425384351255048e23d84010246088c3ce934509f63364586854708f6159c20d84db080e0c8499b8f99059a115468e85350ccd0b3616683d10a8200343e985fd098a1c5c55a8a9a88ab027401b83250646314c530832f0c5610949814407813a00dc27d8cd9161a151c80e890105da32cc4098a611102223c2188eb10c8204147c944018b820e7e091813484db05ec60e4123a34e027401b901d1d9239946598c5314c2220441f826d11ce26b450f88d9050a1534756810902450a162b1901305da1374218426d813a00dc80e8ec91cca32cc44089012006151c5868bbf0c12101c8188329086104d65008a0f19b218241ce4087826e010c03f847b010e398c08f85c10f822a1c09a8d49013a00dc2ce837d234e3b2480e826d079629b47028b170e2e20843678847050a0e6a136c09d006e476c4ed8b110ac618244098eeb0b0a25444478466826b3eac14b820714f60be208fd09b28a9021e01b804300fe0df450c8a0911ee4a542a381070c123eac1a380eb073e0ca4519407f8f3a00fc474807f149a2dbc1be811f0b8204d45458a3a80ff1e7403f8a59010e2932021c1130f3a010c8578401145e115c13644019b7a044c20087ff08a9115e3ff909b08f111561be87d5078a127a200c0370fd636f424887d50a820f4c1ce8a2d143e283c7cb8b11224a14dc0ba88c8873b00dc2a08ca111890a8e4ee895d13b1010e01f847b008642bc1be82a3058a0d12021c03f022611ec1ce804305460c5c1eb9190854736f41be81130fd610040218fab068e031c07582a308aa170422844558f922c243ea93b1289911462b282df14050a8e15189728087027401b87eb1b7a010c48389bd145e0a8c5088a2113d60c26728820106123072021c037013a30ec3ea87d10a8227944ee89db13b20f4c38f881320d6225c02144018f3a200c03f87d5078a0fd21cec58f01de0e7481f43ef813a2c341f7439b87360e840bb8f0487df40bc87943cf8fea11e43e281cf15b20b1a09bc36f026d0e7e58492ba858f0ff41638b8c826f00fc857837d079e04dc4dd8347068a426c0638207073e2a1ca2a89b4873f00fc1cf4137879e04dc857803f136226ac08983ef080230543db89b700ae50947c58349134d10062eb89aa87df027401b89ab11a626bc2e58c1502310f3e1be834701c2031c01f8137215e0df41a293b10e2a0e7c53d89b4873f26ac4d78bf11b9904de01f90af13560df43ce8345068e082c10980c701d6038481f8137073e033433089af17e214a42b28d2f13750e7e21c839f0ccd04de21c869508da2dd4252813709510e7e7f189b4873b))) (q (q (ReplayFast.packedGroup 6 0x17cc2a78dbd000a007c38c88f30ab517ce3ca80391b7a1f4400243298f2a0dfc00287971fba44c44cc935b065112863ca80391b7a001425085f30fa1128600984a126be31144d045f38d621c5c250837f11ba16343b9854f0be51dce02b876b9d562822358c4a106fe1ac44008795000a2f4c988807328660fdc1e28c3e8ed30eb418244a18a9e1e5401c8dbd000a12843e887170f2e004c52185f3147912863ca80391b7a00143e8854f00261c5c25089fd13ee17ce2e38795007236f486844a18a9e1e5401c8dbd170d0e262a78795007236f43cb89cb071212845c389c089434d7c1c5cc4513150e263ca8797203e0012040c8ed1449018e1f2884680271dac3fe801300721e5400287970ed21c5c22d911b0f8e0e242f98063094222fc1eb84791d720c5c0c78c5507fa1c641c58081142d0e263ca80391b7a0e24002476b8ffa1e5400283c507960ab400747698f2a00e46de87db00091d6e68b8a068ea7334c38487c489ff13fc50b455b944a290c2ad869f8b4e168c61d869e8e930e7c113450b85f2089a197ca15138a3b8c60b89ac86531cfc3cb879500720014285832f0651142e4d689af13662ca44db432f8e0a184c8838b9d13290ca639f8795000a1e5c3e8871911f6286c00f91af0a1500de01b832e813b00dc1944077813a01da26ac09d09a902fe04e80be8e8f027479942b3813a00dc159413b806e027409d40fd806e027407e473d813a37a239dc037013a33ea033c09d006e019a395c037013a30b208cc037013a0462381c09d006e30ba380c09d17091bbe04e8c308d97027401b87688d7f027401b8aee816300dc04e80b0868300dc04e83408c4f027431346b9806e0274a324693813a1a4a35bc037121d1ace01b809d156d160e01b809d0b050abe01b809d055d108604e803708411ab601b809d1fd519de01b809d0ced1a8604e80370d711a7e04e8772896f027425b45f7813a00dc2fb4543813a00dc2a14689813a4c4a28ac037013a14520cbc09d006e065a12dc037013a096a05cc09d017119f601b8ba48cf30274a224651813a2552327c09d14fd192e04e92028c57027401b8dd48bf700dc04e8f228b9702747f945b5813a418a2d0c09d006e1daa04fc037013d164e01b8bba8b23027401b90f88b17027401b9176829b00dc04e814c8abb00dc7ff454d806e02747444537806e027472e4535813a00dc6ff452d813a43ca28fc09d21cd147601b809d189d146e04e803714e9144601b809d1b89143e01b8e3a8a17027401b8ff08a0300dc83d41dd806e077225ec09d006e245a253c0371299029e04e80a6894b02747b1449f813a243224bc09d1f61120e01b8eac88ef00dc7224457806e3ac222ac037013a3b7a21ac0371191101e01b8f36880300dc78743ef806e02746f043e5806e203a1e7c03710110eb601b880c873f00dc53e4327806e02745304305806e027462942f9813a00dc65942ef806e027440942eb806e02744104083806e027404142e7813a2042161c09d1045017e04e805e851f027440f4271813a2a02113c09d1721068e01b895e828f00dc04e8cfc81d3027453340398f2e089c01c858d028e1cfc3ca80e904e2068c6ee800f051e15d42038a9d1b661ac4429428f828e1e5c11380390b1a0a3c1388795034637740078f9927920f5c00683c5000a4304640869e834709c40748797044e00e42c6828f028e1cfc3ca800507ba3c5c3f386090586430418781a30b4a30ec00793c9078a321a161c795000a03a43cb822700721cfc0a383dd0fce1824203932c84e31e5c11380390b1a0a3c0478270851f179458c42718f2a03a43cb822700721cfc2c6837f11ba1f9c3ca80050c121e5c8fb932d078a35ac104d3b10749051e3cb8227007216340a382090072051c9af827084f7015c3db42718072051c3588797044e16345dc806d0f2a0c4c4008ee300a237740078f9903a24764006853b0a3a1e22104c37f11b9051e3ca80050f2e1d1c11380390e7e46fa01cc0390e8e09c40a386d705860b245258d6b139a0824812800e84130e941e2879524da00120a3c2710072051c3ca800524a6084c16082090cce47a495883a4841309c40a39253041e0b0410980390f2a001410483ab25ae003a104c797044e051c21f827124a6083c10482130f2a05a463042718072051c3cb82270f2a0014860827b051e494c13894a722d6111c21f80730e92057c0b0815b0aea081400787a10f524b2417383e516350a3e0a380390f2e089c860828f22d6111c09680730f421ea40b082ef19620baa177c795057f495c58d428f828e00e413d8797044e43043ca85790ae61e843d4859117ee36cc9088fe5001a06f40d883f684f71e5c11390c104f60a3c2de916b09ce4f72147c797044e430409687a50f52307c14792ab0af2459c06082eb1b3216da147c665068909ee3cb822724a6082c13894a722d610fc0af897684e343ec3334039828e1e5c113803924a609ec8608c2711e20bac25f807304e203c4105832702be03dc8a842718f2e089c0a3803904f6430447882eb097e309c929827100e61e5410a8c6127be05845e08d8684f7051c01c92530f2a083c10982c1041229ec17c8c60828f1e5c113879508020a3c182873108ee0e7c03886f10a7e0bbc17592b30da64bb4007914528b60afc13d80551bba051c1a590811256) (ReplayFast.packedGroup 6 0xf3414b87c1083e27c4512899511d6071c299871915621d842a182f71446165c3b9820f0d81107e63c857c879b23ec4fc899d147e1aac51487831c4e2ac47cf856d0e4a142a068cb7b019a0acc1e6803d0b621f24a2a8a8b0dae05c4224841701a227e451f86ab146a389c599909d1582106c20f81f303f615e4113828f018e0e7c287831f0e0500f62f3803d28a90f364e78eb918ca271c5a486d708e10ace5bd80cd079a0acc4f28f0b14510ace1e682b30c322a2a159d11b019a2dec1e6845b0566034436b87c90c3317043c4445b949e290463b8a2a879b0334085911b16f6179c54594550f9205c436b83cd2682293a1e6c45b079a11c44e7445b93ae279479689e0879b105c18d83cd13f2267451f8a35169e30cc1bb8a6b213a438417c8429044d0f361e68377131e3cb44cc43cd8e963de45a7902d05f221ac1e6875f0ec61c6429989f4879b519c05d42b393e228944e389dd0a661c643a587d115e2183c30683cd05f20adc3b0886b0175071e3e48b490b8227c44ca8533201103465bd80cd08e2042c2d8845b06ee071c159817101a22e54539945519a60c3c30c82970b2e07a457f46198b82187c345457d98ee27d2238c9c11d722e6222dc59d10ee2fac4cc42b38b3a105c30b81c704860acc38c845b17d61d7430c84710e1e14bc17c9435044d0ace4fa85331732180c3b187211c4e193c38082b52089071e1bb8417038e27d451889b30a6607e402387630efe0aca0e3c59d17d611c45fa889c819b042c2d8911b16f6294c4ea89a3019a28bc3c581c70dae1bcc06941c7a23616c452289ff16f6294c29989070f9217046698be102aa18fc15582970c0a071c2be86c1137a1dcc73d8a3b01a610a42a1865184e217ea2bec2ab14ae29145298907234a07a4107877f1476034c3208e170db61942066d11b0199042e2d88b7b021615f44ff8a45144231cc635841b145e40540768a731691042e0858a1a8afb044c2be879517d616c488d80cd1b791e564fa91bb1462092c5f0457d8afa27d48dd8a1717c22d040bf902b0fa21c8447284348afb15f4a0b8bea8afb1c645968c651426179c2be478b8b62446c5bd87890b822a2c5d080d28f1316c43c489ff1b7a2f823c4cb7b265a08943a8c7190ea11e0e5148c6514a504ae076812a826304c43e447738de64fa43338447087e2d246538a8b0582334a14ac5ef19a6179c14a8ce88ecb0dd4647412b870e04aa399c24128b61ccc367448f943e285450d87e7221a1f92140c46f0a7612b20d9c1ab036605120d8c27f058a0a0207bcdb501ee123c0d881448e7f1c7c1934705844e433417c46bd812a024424746b194921fd43e38cbb15ae340451b818b0f322bf45208641005628ac5068549065d005e3c880168d4b42342bc45bb8bfa16ec6de446988d217ce56983048be3017c443455b8ab612ca19fc6af0be22c2419f45ad811615d22cbc7c90596334a235c46b1435156e43183268843351c210452781e22c84039450584221abc76c44a781da064a22dc7191eee1d7a1eec45b14910e260fa83b920890dfe1018bcc86e74cfc524435786d60ce2197c2c70f250ca650e91a90bfe00ac51543098b5a16a428785c9051d0ab66e0837313710a961058faa81631fd41ed82ac80730c8457e89e8803f1e3c1b782af094e351c182401786ae1622009c795007200141948dbd0f2e285c00b811300262fac00f4013802e044c0098329143e00e44898a130eaa4d7c0588505054a2712058c8e701622802152c01702261e5c1948a171dc2214c77186a5135a305c50a40e7874a0a5c41583a707ee2c6c0e68d9d123e01ca00bc329065e271400b80130f2a00e448987971b7a286c3f38be126b6039c4f7401786520cbc4e2837f00261e5401c89131b7a1e5c00b83090b1a1fac50082a509fe3a32184c01706520cbc4e2837f0026287c3ca80050072244c3cb8dbd0b2e1d9418487b70dae28641ee83452762325c3e8401790020ca419789c506fe004c50f8795000a00e44898dbd1dc61ec435287d114321c5c3db86d7002e1b3a197c3291326004c3ca80390f2e285c509832b0712392c500873f0b1a0cbc3f343898f2a001401c83291426004c50f8efb001e264c19589130f2e285c6de89ef17c2286c3e88a190e2e366c9db83891dc608544d68b8f008e300c50a43898f2a001401c8329002636f43cb8a171226264c4f787d10e2e28645f08a1b06d21e843d2859707ba326c4d682f704523a02194c01307120ca43ca80390f2e149c4fe8c4513424d7c428452798d6290a250c29500e50e26194854f0f2a00e46de8a930f2a001419480391b7a171c2a7820107390ca63ca80391b7a00143cb8a250652280c5e3899507124d7c5f58a28871328945ea89f0865300e43cb8a2506521e541c489f10d7a128451186a510a62654029942f171624e44d744a180721e5c512838913e21e5435e83290c8241b45a587170ff61c121c4c329002600e45168795000a1e5c512858d0e7e288c7d78a291dc6305c4d743298f2a00e46de87970652271c1bf83890942149c51289f10a0a117466d8994894300e419487970f2a36f43f5808100720ca450183890f2a36f49af8bc713290e2601c87970f2a1af2194c0130f2a1e5c1c484a10be630d42ad8c450651156e3ca854f007236f454987970f2a004c1c484a10072)) (q (ReplayFast.packedGroup 6 0xdf41bd8995270a26ba343c7990cdf284c517931b0cdd080e1018ce68cdf28bc682865393ba2d6450945e19a0a27722dac321079604a44758c3b0c1e183480e86b30b2116b67da81f9044e1dfc2ae9170814b0694052454b8a960eb206ec04701b9054e0a985e0883f1abc20f44c18d4e1114260458d85de3d3a2afc5530f2514669df8ca689730c6480e42f1800627720ebc29d052e0bc400684b91d5e075a276c013184628aa270c4ed09c113361eb89048997284c4ca88251a7d130675f8a2688930c541bd83f485c735a44d7426b8f6623ac248840082a32c2c2d64129802628ac094836f135d04a613587b30252280c24882e3144608443db86d722ea054433642e3802604a45018a2b0f6612441358365089210ac17189f08893158c2b480c726b2157a094c01304d628ac1b8812913290cde0f48e6f0af10b8e01f8371132909d6320802d0d7d09ae0098a2b06d6271a12bc3330f7103fe0ea832306b503f67d78a2f0c82004c51588eb04d6271c8b881e928e2251412b899512a60dc407e89dd094a0c8417c83c901fd03f64ca801314560dc45e68afd069626bc8388195104a03f2137c1810b95095e0f4825719ce280a135c6410cb219041dc83bb11d651c41358bad0b6909ae802864f174e16d2134c6490759095e2ac88b4805f1b6426088eb04ae271c1dd833703f20c642b286a1005e235212bc2b9002628ac12b89f10db21304475832b008626545a881bb044e172c19087930ca61574065856684af1b642608559085634b42b141bd9d7613f4667875c833b1c6c00f40d9944600ac51d40a583522f22043c56724ee0362032c38701be04f2005c69516621b5c043897b00161bcc7f1819d159a0d0c03283c50f320292032c19d0d2a2cc4043800b1fc61bac37984451e0616343358799100601920cec6951662002c375844512421b1412b406592f62b341a1818f0379002e043844518c61a54781858f0cde2cc403290b9068636cc0ce83a70d2a3c0c2c68445010e318c3378b3100ca42e41a1897b04d22b3409991670c9a1e64005858f1b6616ec5e74269833a1a54781858f088a021c6318b310cde019485c83431b6625ec490825719aa14641d487990e9d06760ce8087088a318c4bd8695166219bc03290b906863c0c2c78db30dae1e648418257159a01cc8b381331f9a16ec4f1891b1c15095e0438695088a19ac23686a504b21a3a0dec3f704d20fe20cec6951e06163c222808718c62cc4337806521720d0c6d9897b0dae1e640ce807322ce04cc7e685bb03790676043869516621114337806521720d0c4bd866b159a0634352826f04d60fca032c08712f6111463186950cde2cc436b86fd0e1a1e64032819d1b7a095c1d381bd93c606f47054257831606241a141bd854e1a2a0cec0650d2a2cc4043870d088a25ec335819d06862b340c6846d08920c541fc82570ece1a3a032c69516621bf43cc870d10f2021c4bd844518c63c0c2c7866f0dae0f140528343159a11b449082e300ca13340de827485c7495c75782e2814b17042f488ac810f1a54781858f088a19ac59880870e1a1bac052820b03c61e648ee82e385c63efc2bc42e39b660eaa0f0c5fd1b7a430413a40a58d2a2cc404386eb0e1a1bf4781858f0dae111470f80f10af217040c5834706ca1e647dd87b7143e26840818a591c0a27a2043c7990d2a3c0c2c68b31014a2c24222866f19a615e437987070b1e0144352866b01e20e3c491818d1b66334c1d58087244a132c2dd8d92814b1a54781858f00a21a942c684450cde19ac0f0820b0d0e1e644c0880301e215e40c7818b018a0b8c0528135114e043a171ccbf05c60fe2352c4450d2a2cc40a189210a1a51ca343c695088a19ac105866f166242e4995857922ce248404541e18d2a3c0c2c78051088a19bc3358b3103c2387c491801d014a42e499586a4814b1a54781858d088a2cc405286870d1e11bc4c146878e8251cc34384a88d170e9448d461f840a1a5c62e46198e5a1e122f0c5730aea110456680728bbf2af41ce4597862a22a4047457d8b8e2f822b6ced71fc5100665086350f6e1eec20084d90a59098e3c690d083b313743a3402f8bc2177c2b3833d0676098c0ec83b9005e0a3a1efc3df025d008e011802704a5150e1bc8e8088fb0c647d24471810621ba22dc31905d9112e1c38d5c88930fcc3bc83f6813f0e24114809e883f083c76c43e5932601a44d643cd87ca20e2128c4b31a05027e04f825085d33834586847d1819054620d8b34815f02bc0ba8150858332bc83042b382c60e9a148cee50ab909062a08326838f071c52842098192115a0f2cea9086a18f20e3c49112862f82085c2e903c900e601c879281a3033c06b8748807b32ec066803d0f821bcc53986f901e23b5c2bc844b003a023c38a403d819a00cc2d8911b16f62d243e4829519a615c401e82c105220904673805328360344996810b044903464ff8a53134628ec06989bd01a214cc32a8e7a82171d4435540d194ae27fc52289a3137a08a489c403d819a16c43e485ef011e15c45a480330d9e1c5c1128a4514762f944de4033997600f406887c919a60a5c5a98bed07d200cc1a340d199761bcc53986f91b5a03c404783e904120d2a066d11b16f60334159803d08b62dec88d85b11976042c06682b3007a03442e08cd30556) (ReplayFast.packedGroup 6 0x3a433e913f1dfd02b60178a290e5e4edc01b8a03003a284c1ed87f911d602fc4f880b9083615cc2bc813901cd02060178a2914260f6c01b8a030ce202b42e08a27003a04bc39785fd0102161c9db8825017f163c0a940ad805e28a41ed803714061edc36b8a27003a1cbc051c6cd074a075c1d34037815a005c4e385d7006e156447587bb07721fac05140ad8bae1edc26e9168814f0ee43709426805f005c4e3802f14061ecc248803721ba23ac4a98261167209c411380a10146343423b40a38f261594324864701a1028638d85fa806f067c3dd402f802e271c18c8017138e004c094802f048600dc6a688eb1672028419d87bb0f720ce42e085db0db202fc1478a230f2620dc26840a1802e271c59c8d4d0e3a1c6c47580a10dbe1ed432840a1802e271c0948b39048623ac3db80fd0b82176c511864f175a27c4357844506862a7c3354037805e090c00b89c7006e39d459c8d4d025223ac32782cf05a2304201bc75f1dd21b5c36c89f10956288a017c391135e004c5158017138e04a44758319045218cc1c4835b06be289c51181a5003a051c6868be30c8e2dc42a686d70dbe0a3c1d680ab015a10fc5504017814e28b40948225144a028c1c88037145200bc8578203135e08a44ca8013145623ac5098825002e0abc0508146840700dc5148225144a029c5168d6905c62f3200bca9906c21e3c3c88323064a005c1178201093d00be01b8a2901460e441128a25014e28b40098a2b025223ac501802f144635a44d7822914261fac10182af1af608040a38360806f028c51380370e5e0f6c1368a13025e1fac16685fd1526265201bc75501460e441128a25014e28b40948a27065623ac5178c3d18664ee417c8327060a09ac00e90af132a09b438b87311676343426683a719ea058c41883ff135e0f3c01b8229020109b6513801d014609b49db835d14c61bac07882a286bb1b34367850d0986075c04583a723920d1a135ca2d1406124446c87bb033b0af4438889911560ef402d818102fa09ac37340a3844a28944ee819d145e30f461980a2833b06744ee8321014e28b47af88eb06ba280c24887eb1fd245a43db9013076a07621aec19d1452284c3fc89dd0642089451280a7145a04a48578995104a2a641af83c5045211244d7419d93ba0c840538225144a28b40098a2b025223ac2f08a23142635a44d78a9512960abc1e4819c81fb03f484e402f82521b6458a802f284d0b8e0f48b1514450a8e1a5834706f6085a136ca27099a34141d283a7053a075c4b581591b39028e1128a25014e28b40098a2b11d63d7c97882a3014509ae2b4842b030d08963cc8a27044a28a43968671014e28b419588eb145e16d44ee8dbd17f609ac2008d9b078a42bc2e083a5074e075c67a8d9d0d9a20c4538840c844b19c4053826d09221e64112426d8f32289c00e87550ce2029c516801302520cac4758a2f219a40b461e85b505de277444790af132a284c6de8bfb104a2ecc54984cb0802336c1e287170aa2087c2e08467074a0e9c693847b03ae31bc366865f0435029e1718a2f144e2b4451480a70ce209b409885c114262d644ee8033044909b651382e3145e0d7408f826d1406284c4128e9684db289c1ae94550f922b4451482e3014e09b400e840d81e21c541a5435d944e0b8c51785c106ba00cc329435d944e2b4451482e3014e19c4112426d8ce22a2c2e08571044b280c5178a130fd636f45de8cd915262f841368638814f0b8c5178a2715a228a40098a2b11d6289438c8225135e0dbc1149101144609545458be31a1a19fc1e885c10ae21e34206867514062fac2b280a7015a0f3a112c2251ad2288a112cfa7018e0dec5138ad114520b8c5178a250e32004c51588eb0c8208940198345140607a4591865915861b5c4f887c9008617044ca8451156200b428f42e3944e16c45e287f5140611e42e08ad70f8a05c40c88a230dae34dc21684250f322894560864103d223541a684bd06f626ba101c7b306fa42bc1a38a0309222f420e9c2010f6e1ee42ee82b90a29028e1718a22803b19bc2d88a2d0cde00740518a2303a60f6c4ee41d38252004c515866f003a0f143438a2508220c844e3929306ba082c4d78bd71049028e0948013145619bc00e83c50d0e289432080a313ba10444e38a130642252c1ae89af04062092051c66f07b600763438a2511d6028c511856d145a00745178c331a0a27747a88b4f1ebe1afa00ecd051426028c5118687144a15b45168641003a074c47589dd06421e4c33e84a509c1178636c909d01fa1ee22b6c5b1145e1a1c5128b7b145239342f0429596f628a2079ce4d1451028e00e8687144a03cc68289dd0146271c1058a13052a13860978a28852b15b4336841b088a31cc4f840a38b6204bc51680a3145103ce2f08a2f09c228b434380f3052a2a2a270c01314561a1c51288eb0006271c5a78c3314d60be42528a290dd62d3497889ae85473d4435f401d803a1c5c2fe87e90fa228ba00ec687144a074c00e8d050546078c3508a2d1426189434587df0d9a145c26484e50d4a004c516812913ba284c34586cd0006145c2648321138e1054270866d18de1e0451186b519fe26ba352c9dd0bfa23ac5148003094a271c509867d0102161c85188248d4327742fe85b1187628ba345c6d713ba28b481289c7068a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b9c1cc879280eb01d4394407d844e09c441688b1073e08b46868b270a121ca42c5807d1a8e0d8c1b88108877b190c3228514865f004c197411189fe1e4a02ac055077a1cbc3758c190d9a075c57e405580aa0fc41f7872f0dd61b341de802b002e044435386910d5232641ef80890cda138c919812f0ff23e548e483c51b5201cc6d690670a9e233c4658c8717850f7e39786eb0d9a00ac1de81110d4e326493c41118dd6044202ac72f0dd61b341de802b00aa1a9c088c66919c63afa02ac72f0dd61b341de8c9908ea1cbc37586cd19320fc41de86a900aa04bc3fc927907be3e548e4878701120a841f5866d02220514919856f02790fc639786eb0d9a0ef401585170d7a10547b443ef8e5e1bac36684b115a20f9e009802b002e28742a7832914aa36dc2d143bd8dd64a7a1c5c28714950d9e36781d70d990d864848a1e86bb287c7338584864b004c52443098b1e3c0a17ac5710f8d0bc630686b285c700ac00b42d1861217142d442cf86ce0c643428abf08fa08843b441e383c6118a14ace650b190a1e02b8d1a84db262462289ac84d70e2c4e2425b943231144cd42419a0e334a117c4f307e10896290800c842b2a14039400f801e279a002c00514ad076e0fc90050eca0ce40c0862683a709c444d4159893e0c7c2af4031a20a2aba003cb17064200c400383ee8253163c79d40fd8f1a4042056c971085d02963e48037874a0a5c669402f8cea162200ec31f0759005e5138017138e00dc516802f144a02b400189dd11d61e645178d4d03a628a40ed80fd0f720ee4161827111720074531820302522acc14e8225064e11542c884f7163e044c1e280a5001a07040ac810d037d04a60178037145a289400b89c70f3228bc0e981db11d6353407e87b907720b0c45c8203042a04a2101c60f17f21f42094c01d0d9200bc5128017138e00dc516800313ba1e640e988eb03b6353451780fd0f720ee413882030922170419384550b2213dc08983c5082a1ba41d4401d806e28b4094802f144a005c4e3800313ba1e645178203092200740e98a290e5a1b3436781d709da0c6480e8fd30b2103f601b82030922007400b89c7145a00bc512800313ba1e640e98a290e5a4edc36b86cd045e3ed451186910016326407e422f802e271c01b8a2d025200bc51280ad000627743cc8a2f03a628a439686d70d9a080c248801d0d9e13b40eb8eed0f6a076c6a688eb051e09c43a38ae1044a0c9c2c884f7163e0f144b581c1180206fc0fc81f301f208c43424225805e28943cc8a2f042b36f42a0420383b600bc5128017138e00dc51681290f32353451788eb157a1edc3dd8e65057a09c425c832683b700bc5128037145a1e642ed87b709b236f431a41d3806e28b47b081d3145e183c01b8a2d002e271c59c902d1a9a23ac38241d3945e30f401b8a2d145e150400b89c71672353447581d3080e09c42ed863483a728bc816824082c707cc33e81d282a730f419340ad805e28943cc8624806f284c0178a250f3228bc056931b006d02b600b89c7002628ac1b58319005e28940568799145e1f645098cd90f6623ac5148a2702a615640b18a2303b617043e494550dae05c410184070c7a1d7438f8327086a1b2c2a98a92840701740fd85e3067a1964148889e83b70dac18c87d919b22f8480186390a6214ac19382f91a76076c203862703f62a3a0edc97d02f60cea0b1c0ad005e28940058a8b1c9227c20a9c0ad002e271c0178a250f3228bc5138a1319b223ac50187eb178e3c6404e8a23151617045f08c1c828f101c39e863c806f00bc5128799145e02b461d89dd16f600da09cc3f707e61ffc09a40f383b60e6a056c02f144a1e646de40a59a0a0e9c1d28163053a25aa01bc7ff08f244bc3e3402f805e28b401b8ad1144d00de5138a29006e00bc51680a501622caa052c0ad1406284c17a87eb005e28b401b8391002e271c47580a5028e246451787f515ae288c880867905b20c9a056c02f145a00dc5bd8a29016202b2073c67b0cfe191c23240cd851a096a01bc017138e277418d8037144619041f38a2713ba00bc51685b116f603cc51740ad945e36f45f54037805e28b401b87f51c21027e3fa8ad6806f00bc516801713ba377401b89f10d5e12645134037802e27746ee8243145e00dc0178a2d08f6289c96286a914d62d3c6198a2901061c64299886f050d00de0178a2d0ce2005c01b80cd144d02063fa8753178900de4ee802f145a005c01b8bc5145e36f45f58294806f334c19f8709222900be00b89c705e2005c4e388eb010228bc6a68c33005e288c7da8c3d0d7d00be0408a2f015a183c009802f145200dc50184c113e230cc00b89c71a9a04a451588eb2772039c3e983c5013e26bc3548a27003a1bac75f843f088e339428c409f864e08a41c4809f0cfe09c423f80470bb610d431f40fd8cd21e1418a821481cf005c4e38319002628ac38b87cf2526289c4d786eb062a1aa405cc8a50d9902b601b8a03005e28a404084c113e228bc6198017138e353409488eb0a8238942768319064e1c2c13840818252005c4e388eb14260c640408d4d01ce02e405681130b821edc3dd86390c6a0ee42c084d90e79039e2a985510c0e182c2bf80e90d0902b60408129002e271c05c80ad144d02e650985530aa223ac4ca84cb190e312c03b8229045a) (ReplayFast.packedGroup 6 0x4ac5cc854c89e70da41b588d7055a0ef44ea86d70486004c3758fe30de615ac0b8870113a50da6365836306d2098c27981cf0df113ce2798705081a0fc41b182bf06ca0fdc36b84cd0e1740940074705897a1b5c38242bf8dae0afc1de836b097a0ef41b5870587e21c0e68d82e2857f1c0c36586d706ca004c7f186f307e210343db85c10b8e131420f82bf002d1c0e36586d706ca24bc2b586f9039e1c0c2a684f307fb14cc206876305ee0ff2381c6f906d624bc36b82ad0256148400986f311b2274a380c7b904c21d7c86682b50c9d1be67f180128dd3302c58946cb8dd6004a360c1610b711af61e2853308e22f845a081c102fe066c1f982f70ec61d8436e86db0e42051a238c60f0c1a1f3c3b082b71eee11c405d46bb82c2129a359c6030d63171c2ef469994c6004a2b3c4770acd17ce26286cc89e71bcc00941998d6a0c5404a853b18b608ea043c92f022615ac29081990a8e1c6475d87210402021a20fc161002d021e7068bc90a8e0c141b58105106e2b4c9238086833341ac30485331d522d04592902b1792066439e869908690dd62a7905d0a8231048478ebb0be50d0e0178325001623dc5268a19147a26d491c82ae867f0cac1ba84f2805f107c017833f06861114357866b03d2296c0638aff1399107e18486af088a296c20f41e1925e0d8c1b48262805f002c18486b1005e07841a18db3015248e48e885fd0e8a16e220fc92f0649078600586b1005e1114359841f015207848e846b38b821b5c05487b71cce4742358c6af088a296a017c2e30d62317c01746b1801628f2017c6b1077a0c2418c8a191336040c01787928d630c24192933b07790c2635783088d5b05a42dc46ab80360302353cbe70d1d1a9621c813300cb073c03244f786521f52185c6970e7208dc185868f0f0a13dc33346a18d2208fc6618ce48d27002c348868b1cf21a4c1ec83d710ae2f9c3ba913519ae0fb43c046938d2239e467c868b1f120e9c0ae89768d1710fc33346898d2e343a337c5eb0cdd1a1e07a86528ceb180c200466f8bc201ca00cc01b00320382329c3ab1736078a328cb17064d192e04881e3122118ce2ec8a908c4b138496c801685b70b6c50f460b809e1dec4e2446588ca222c44783cf04560bba2cfc5331682167c31f45fb820a0f3a1dec8d705c627145e18c45121217e44e783bd13a601d468d8ca10f760af44ad45f9805627321dec3bd0bf202c45da45f9939a1fd41718cbb0f32270c1c98cc8877b1fd4709426784ce2ed2180c78d07790ba62ff82e8817702ec1804001863a000210cc60904310d9e60c836688bf1fd422f45f580da467a2cec59d0bf117b62ce85f48033167400c401b8b3a006a264c59d099116f62ce8624802f16f400b45b98b72005a0b4c169002d057e0af80168b5f16bc00b45e58bca005a2f4c5e9002d17ae2f680168b6716cc00b415b82b6005a0b0c161002d059e0b380168bcf179c00b44bb8976005a2f0c5eb002d13162628016898f131c00b44bf897e005a1dec78f07790ba62e182e88b7f009439d40238046192a2dbc755274500060008692832f065c19d44b986d612e20e3c59d038d16d683a86ca80c31a8c03045978d6a165a0d7c7c1035d169e1c8932c8af715ec1f8459b990a0fc22ccceb507cd08fe354823e86f30de45b540d1804a0342020c6a30081165601486ac8b0b009c344412b8b1e04aa140c69b050115fe3fa884c8adb1abca3141438d2a050a0ebc29f03ad157e37b939884fb00ac13e4555a2260f9a2a6d38907dd14ae95b80a28a4333dc1ef4519a6ee003a286d21f000913e66b7844889ef104c5d544f39b821142276cbe1168217742ed8b390a82239422a44e18b6e005a26ac5bf002d134663384450b1e2aa438644cb9876003a261d44314a113062eb84f8861b0c343c2437380e60394151401380260dca156c01305590ca60098328897b004c35842c780260b1a24cc01309a912460098d9e81a7004c069427d802609f223fc01318dd11e6009920888eb004c94b4467802648c2231c0131bf51186009859488a3004c4dc4449802623fa20ac0130b310e3e009838e8823004c527440d8026200a1f8c01314a90fbe00989fa87d7004c2cd43e7802628721efc01314190d8e00989d084c7004c4cf41d380261e6a097c0130d8104460098a408147004c51b409780261aea03ac5c713a500e696a803880ab118403a9228807331ec50f402b80262edc015803914aa015436b80131b6e1eda03ec6cd0962168a02acbb700721cbc6e183e6807300e41c880550e5e00ac00b87550f320f6c04b812f0bfa028c4e988d71392171c68d8ca100fa1eea051cd050056005c088854f143e244c3db86d7014504466b78111148628c450b836b06321e4c7d98d1b1942201432186e304021452088cd6f20da28e450a8d7f1a36328440285a309a62e1c56781d30c69025e39793b707b6341402a8afd05460d9c0c48a6280731e6402a802b002e00e446d89e913b627844ef854f0bfe19043c98d1b19420c64573807d8dc614b201cc79900aa00ac00b87cd0eaa00e43c8854f0aae15544738a1f142e285468d8f5f15ce1b8c15e807c80731e6402a802b002e025c01c85ff0642044204bca43012e28e201cc7990e5e015401580170b8e00ac00b85a70292098c5218a390c8200e2131c5a704c6)) (q (ReplayFast.packedGroup 6 0xf04307860d07fa433419343fd80ca021c1b183f10a1a078405583c107fa10441f7853308921d7436f86e11a9a09c222eceed18321b3426284c7099a0acc00643fd8c1e180c2fe84110e2e0f741df86cd098a0ff4615800f06ce304a1fec4490b8217742ed85b904e20d9c370870a878310441f7853307e211246a6863b0bb60f0459c827087830dac20843bf8e421cfa1b5d0cd187a1cfc3e840ab87e23534208811306d6183c30680aa86d71044089834fa19a30f43e8871f086902ae8668434810f0dac1df89bf010e13341de89d5069e274c055806503c2044c35989cd05e31d042f9408785e20dac15683bd13aa0d3c4e980ab00ca07840898365010e0fd41f98c95081a070442b869d0f0a247429186b30c7e18f42e085fd09c1021e178854d06d60ab41de834f13a6021c1b282f7062a15ac206853307ee1d8c0e087b50c7d07960f286cc85e30ab40f08065015601041b586a3009e0efc4df83bd13aa2f0c17885210256163c27187d085e30dac5e183bd13aa0d3c4e988d70bae10020ccd0cd05e10106020809303310efe1b5851a869f021c1b583bd13aa0b2c2b584f313aa1ecc1a78875219a30f481682ea869f0efc02c83c0859701945b140ab86d60ef44ea89cb07fa15ac75c80ab0a56182c59140ab86d60ef44ea83fd1d7207841b282cb015601cc0e7834f0fa60f1420683f6869f004c16580ab00e60dac1de89d507fa3ae45458c650bd502ae009836b077a27541fe856b1d72272c46b8d0d1c9a4ee43e989bf078a0d3c1e98d050cf619fc12e83050c8e114c1d680ab087a228a165c2ad06d60ef44ea83fd1d720194187820f0596004c14b946087fb0dac4e58013055a0dac1de89d5010e07843aa80650226090c1fe852b0d522d8c4e98c33187a4ee417c88150092161429084d11d7e153420d848508ba15522c2c2ef115e0be42eb88d9057a06743738f5f086a44121fec36b077a2754043875511ae01941fe852116c6274c5fe85d711b232746198c3d0dca0be411383b703390ff61b583bd13aa021c0f088d700ca044c5bd89d30d662ff464e8c33187a0be42c283fd0e2e4404305c34f0fa516163db8ac10bba0ae422a43fd91ae1b941138171076e26fc36693b703cb12fc039408786d6235c1de89d5010e16141fe852b03ca272c3808eb883cb1ba42c28087055a0dac1de89d500ca0784305854d0e0a15ac390871f03c91c161b582ad03c2019404385850dd2182c38b891d0d9a004a305c3bd13aa013c095858f138a2d644df860b09c71c5c4e686cf0d9a0a5c53b807309c612ba374c3fd0a561614043836b11ae0ab41de89d50dd21a744e587018e462dec4e987b90f7630f437285dd0d7d1ba62c2836b055a0ef44ea81e10ad63ae4390871f0d4615340f2c1130a6627145e18cd903c91a6636c814287fb1614156836b077a27541fe86a90d2e3ae21fec0870b0a0dac46b82ad077a275403281e102260d9434c856b139a3ae4390877300161a244e986670a9a111c0398171039e0ff436f86e1187a115234cc065055a161438b836b077a27541b283150f0a148c4e28bc319e61ba2305c28100811616043836b077a2754032858513a61f2463285e68b0b0dac15683bd13aa29b44df806504861ecc3dd87d30fa2170403a85fd0c5a11c42dc89cf002613ee0b38b3b06cd0b262f087c8810f0b241b589c5077a27545e180870fa1112e27d8cd9064d0b26290836b00ca2d8c7f489d2828f1f444b1863480cb112c156836b03c2051c16489d300ca14ac36b82430f6e1ee485988d90b82177429084f708361a64076857889ef195c32e86450572161224cc3d107a61152225c2ad03c2051c18a844b0ff21434009836514c6073c60584f688970ab40f08147062a112c34c42c9862a2cbc3ff844a857f00ac1924257809e1ad487b82c90505053e0069117283d041e08381050931051e0a3860b0a1a0f9c20890cd205633640a3860b0a1a01942958363057e0f9c0a782570df3044c1928a7302e210d4365c3290c79095e0a382bf07de14cc208414f88221b5c1f88cd9219a095c208902b0dae19741f883ef0dae10a47da82f90892053c113460b828e1b5c171860b0c3f346c1f8460b828e12f215fc013028e019415f82e306c60c64295860b0b6214843cc854919120442305c14700ca0afc1718587882214ac88683f0857f004c15680650a56051c28682bf06c629cc09585210c1617ac2c3460b88f60c6422486d70a92180c2e18c8907ce2a2469b82450f25161e0e780df06d3003c5ac83e68667073c2f580de857f0fc423d836308921b5c7da87b911b242cc6a6805f0666221c54741478226019429586d706d615ac1de89d511ae0afc4e989c5178630543ea85dd0bb60d441e883d3028e161c3dc82b91c9d0afe00982bf055a0dac032852b14e6073c095852106d2146c2f580df137d146e1de89d509e72d642aa4369877a275428d89cb0d46182a06fc1611556064c06f84c7002d0afe1b282ad04860dac46b806502260ef44ea852b0ad6153435e8b130aa9050e2998b990ec61c8460a85dd0bb6193c15a87b880cb0ab41b4836b077a275427986cb0dd63ae42b586f3125e3f8c0e782bf0dae0d9437c8697009e24dc30f9473001a050c63f80648df30ff42a646cba67e0da2279c01309e614841b4892f0dae0ab43758fe30ad6) (ReplayFast.packedGroup 6 0x336c54987d1077e07542058553079d09261c8847b18ca2bec0ac89cc83af075c0c4c5e703121b04a2a41d7844a2bec1e281d31a0a00dca2a83a5074e075c11c815c844b0894124422f8796056a112c3eb021a06fc2f3818c837f319457d87cf187614aa0c6c5730b6615d2086c3eb0582319457d85bd0e2e0f1445f8037014a04b42b9857528aa08bc83083a91da206342a28413021a06fc11242c18bce06242b542498492291c4fb82e107d60b02170c5c118f2179a160c7c90ae60b042ba42498492502466987c902621b5c91c85b684930dec0ad83c5079627945e683a5074e078c170824880ff0df403f454385b2150a1c9c9cb07263ae433d8af117d606a41a94611939e41b451f4561885608f437780cf0ab907ee3d980cf154e0cec15c83c280c718542e782b306321e4c6078643060207ec36e8339067a2a9c32e83af0ac20eb40318845112a184412847238a92206a38ec10519d51c6e7c284e08e2b1924387c3cf08f91c2e18c82e912011c1630285810c7111f641e8327021211f2134c22d216109964c382690f2504fe2e181550ac617fc63d90271dd6099409f40d181a203f419e46018eb61e4a19ac60106691c063e387c5165e498c0c5865280c72a242a48563084a3ecc03180ae8ab7170c201c6030a922af428e82650ac6168c2a08f9f0806156a185c11d061602222eac6411866303c3c98483064d09962ea8264815f15242b280af1f2d147e241879286a7147c1a946e98f8e45b433746e78de61b3c366892324663a7a363ce4b013b0d3c31c40278a8e336404e40258052009401390a111ad13e627c88d68d8b1f1c2f58d008d6b1f1c3e285eb16111ac65df85c10f95173e2a485cf287d1aa6764901d0b2119ce80e858c887710ec4f0463d8a8e0272159c5491cb5079653981e4853f0a7c159462588ae1e4a305cc2113c10c7645f8cd31515007618e801c865f153c19741278636143c0a68867024e0a3a2f9c4c7047114463ea83c50149056650c82dd0f9e153c69e83fd16220c145698009211e19cc51988f71f660562004c009081214422d9ced10c49161e9d387c88b0b0fac6d985210ae50a760b085210af215cc07683ea844b1b1c14e82248ad73bcc27042c199be0b022aac3210a9b499c3c944598c2e27fc51084590c2234e2295c98d188a276a290c0171cbe16e228bcc45144114364f98a1518d628c2277c3eb0ae9134625d808a893b14cc813863d0b8207042bc813d083610ca055c01301561f2223cc6410e362b921fec1a921c50d9e5bd8367247231942f38ba086cf2dec1fe8a470dae123451986dd174217042f3836708f1123634482d488f30ff452388f70dae1f242e085e719a6180c1558689063228cc36d833b0fa21d5c31d836b02fa09c21feca470dae26d43e485c10bce334c30182ab17c247444fb800b146632441b3c603148e1b6c30b87d10e421d5c0ad863b02f6066c69543358c0a0c9a16accd30f9108ee2f7806f28aa0c920adc15b0fa908e621b89208467005c55683a88313179ca2a8161083e145c609415b95f6179c2fe860909c216e40ad8a190bce5154545940482b7179c3e485b909c22864a2a86fb098a131c362815b0312057c096800d0af2123424e91f704721a3a10ec4c509c10786875808a81570d940468fdd08a20db4131408786ce0e9a032c2f11dda13340068167074d018638b841107ba1c6422e81108027021c1568061062a01940f0801300821ad416a823b04661ccc1924013810e0ca410e82e30a1a2fbc009821d05c6021c0308ad107e20ca428683e706c6112403281e102260ab405586a90a5642cc6508fb509322c4a165c91d0d9908760438061043a0b2c1f8421d80c2021c0f08113057e14341f386130d61064626386cc81570c543c28ad107e20c541b18c99015601bc29c81910367000c0074191862a13346ce8b3b0ede0872055cc9927361dbc366406180c2021c0d9800501560b8c1f885210b9a0d8c0c88528815702ac0f082ad0b1e07bc04381b3000a0b8c03085868367004c043806107e210443e681e1055a02ac027806506ca0cd42c783090a5611e436c86a3126e03dc3db85c10b8e0bc42dc81b300190cd604383e700c20fc41b185210a8e175c2b28191866a1eea030c0650f92021c0328061159214342f386030b820f9c2a78c3f002630ec1e2800f17fe0902030c087097a14341fe8087055a0784055836503220ab41fe85eb00e60c3c3e684d103c20194055804f010e0d94194801327f6018424884ef0a372d942714061809e1a8c49b82f10a2600340308c94832317b40e7819089a30ff404382ad03c202ac1b2856d00e6073c26885eb0323064468480f912120f9a268ca8b06490ff61fe84d089df516ca1e43fd87fa1fd42868087055a01940558363063217bc2f084eb09de14842a4851b0222322467780a28a37021c301852103c20ab402786a309520f9c2298e0c89e72d6400743fd80de340400941b785e212fc7de801709c206dc0a740ab815601943e4808708220fbc29983fd0a1a170480183e689c70a5c95984cd0b660ea2268c0650f91128e26284cc890b17642ea83c305ce21d21fec087097a02ae055808707fa044417183ef18d632da1fec7990155077686687d103ba1f4a102c205046a50e21e0c30f052e128a055c50d010e10441b181e10156))) (q (q (ReplayFast.packedGroup 6 0x39345ac8a6d0e2e08240f289ac841316dc57589f483db03ec0118037215e010c8168113017e30f48668209064e047c2e081ed07962d64003c00714d907b646d89d913ae3a9c54b81ed090508268168c3d219a0c9c17c83051086205457080f3009207ee4ec8aeb13ad008e01b8013176a008c6c9860303ae07ec8f64023804603ec089803700262ed401287b3041237745ed9251134e26fc119d04515062a9c6e794490f2615840334209806e004c5da8023017e07ee1218025205a433476482f9064e0c14438884315c203cc4df825313b102fe3018afb1876076c1c240238026009401b80fb022640b405f8ddd134e008c4df40bf82b60f2c1c382430226004c0ad80bf0bce009435e94550256275a05fc013004a2ed4301836b0796276c2a7871d0c4900de01b80bf148d00860108a1a817f00dc51a80fb017e010c1be80331f5627e4505834703d210ac0638ffd158502fe01b8a35017e08ba0acc55b141502fe4e78a1b18ca153c3088cd9162219c425c858c806f00dc05f8a32821b14cc23840bf806e03ec08980bf02b2010c1be8fab215e0d1c0f480c713ee28240868ac282b3004c0128391136a27348168022817f00dc07d8387017e010c7d590af068e07a412f80c713ee0fec086c78d047902fe01b80fb00260e4401280bf021a097c012902d219a30f417c832710e2094c4e6410d870e090c08985e702b61f241e286bd19be08cc4fb858f265e04b205fc025070e090c08989cd18ca2bec35e8158806f03ec0868209017e04344d8836f11de0e4407d811326ca272401b818906660f945028a3104ee1c6412a8d0d04521e3432382af07a20f4c12e94490e1e0be443881fa806f0e4401b81db1409043605f80fb045e0e4401b81db04bd00de3018a1518ca2fac390871f19b200da05fc0fb021a02fc1048012817f043407d80bf0413426c7d58a7327620e945b284cc817f03ec0868391022608240c4833307ca02fa1c9c5b3134902fe012902d219a30f405f82f9064e0e4c438825287cb29cc3e482f10bc2138c03942538632303c24194490f2607ec22b40bf804a02fa104c0250722044c30b8c6503b6433461e8719006e02fe4d58023138500de57d83c50c06366c0898511006e29cc37d8171039e129c0ae80bf086a0ffc5a0837513dd008e86687b30632308c0fc876505f241140c0887107860ad4313805d04a61d8c736848100450436117810d002600cc136825e821b08bc1c880fb03b6097c01980250219076e3018208821b0e1c1218113197606240ad86030d7a14445f58d9b14e61f0409581cf094e05744f783ff06e903ee08691e5021a03ec0dfd05f13bd03ee0df8da9021a076c5a283a914da38e4702832107962d645a78007077e346407d89ad08ae088428f42098b8630f428d41db837e36a408690cd02b640b461e83cb064e236c4d3898d25ea276c66d8a93128e15442a98208821b0434523810d03b628244cd84d7143109b62a485c305bd076e0df81db021a26d40ad83c5074a4ec41a580f104da17f430185e7292e1382136cda911ee266c50c8daf19b615442a9894706d6082611083ce83b7043452381bf021a076c5048a33139a26d4034899a83b706fc0868da91466056c1e2802503b6179c3e486d719be08cc4da89cd1cda36cc5d141db87a60f4430189cd0c2e0dac18c82f9133626d43b2820903b50436086826d07ca180c1d543e5821a06fc1368609178646f41f28a0084db04343018188821b06fc0868545075609b451a89b71416273c034899c87571b1411285eb0bc201cc14b8b5307560fa495f426d821a06fc6d48b4504da16f44c98027132d16f65e389ad138a01a450a427794621c6413b45b39d722f8c4e5426d9d8a2d1450289c31356264469083190efe3b24816826d06d515160df810d0722366c3ea83c50b7a15142d98a0a8b7b0e9c5a980f5054516ce6d486170a821f545a28545140a270c4d589911a420dac1e983190efe09b617c845703b504360c4810d04d731444ce410d806606fc2ac85110dae043423d836b04da34ec13585730b4f265c6228a148ae707e47368971151d06fe0df85a7081506fe2d9846b0b66169c2b981bf0c060ea45368e4d0e2e07948dd45b793b2393450340f39c9a38e47028321079603ca2d9c1bf119a169e2b9837b037e104c1a380f5074e0f1457d822e8ae715cc2058573037e0e4412f91ab148e161e27c80130f66266c4e683190fb240dc5f491b30572121435b4573837e004c121857327560ea47bc8a6d169e40b438c830515c223345e191bd0c121f3c5008835181e08c22b9c1bf0722097c2a2822e843b08742dc8167001915162e18603157a100c28dc0af0fa2210c1df4413868a1a1c1a3440ba356364a0f2c37b026217ac97981e487534bd491542c194da169c3e791f6845f08942f585e114e601cc14b851a844b1f24a2a841f098a1b2426683a483af08bc6c941bf837e075c11282c1045f08bc97a42c18bce0b040098bb5265a1f443ea86a305c330ec94388f913b50b0609881d2837f075c0df42498c06364a0ebc1d706f600cca048bcd06fe0d1c66985870ca6192c0458dad0262006c91c8b0509c1075e112801309f2075c12485e70f9227341608a1b133a11ac081868519b647443e8821f08a61a8c57c42c18dae28cc4cd8a1906323b2408186850c12) (ReplayFast.packedGroup 6 0xbc0338a1100c6044c52989d50632004c4838387045e27ac74280bd13fe013c51088e90c4603346e78a450d4624dc06480d50dae1b7431382f10e7a030c0068cd1018e073417c8d0901f23e9206ac1bd08421d7a064c24305ee217c87b82ab0c9d030e57f8ff50caa159a05ec72b0f26373c2b0406780c6005452989d5002606242f3922504860e1c033812b28a9019e2f3890713fe14cc3e494550dae05c40e780ed0326008c0618429086604f2031c113002a294c4ea83190026241c3d98063137a37740fc87650672060405e8a111c820acc5538066817b00544ea831900c626f43b2801303f20ce40c08113120e15645108f4b0a9e3b943c98fb301b6190c1e64063802a294c4ea8013120e02f4508854900c6288205ec387022600544ea83190026294c5108f4b121203e4034812b0b1e013c0a281c115bd01a6510854f04023d2c48389ff08b214cc6358ea91682389c21082b70e7900be00a8a3b13aa268c01780bd137a48940348189142102f601780151346294c51d89d50632004c483822f13d62e5405e8a11179603545f483af1fea03f40648657084a10b451088e90c461452064c0d50682402a05ec01513aa294c51d8013134600bc11789eb172a090c18c89070bce28849f5810307920f1c1af80bd0192291406985f70c4d032633886771742075205ec55301923e8c1cb80bc817f2e8406940458bce08bc1f5818c805f00544d18c45002a2882011c53306322e643b18d471a8a193a00ac023002a00bc02280bf06fa4b2c38382c8817f0df412482a51f564b2c32983470c9601bc3554045802a00bc021837d0226008c5458a5d0b820114899866e808b180c55e8e3f0a8218e47cb81730806055421a402f8266291c0228ddd0266278c05f8133005e05e42e0866f0556004c27c89cd141246ac18c86350c721f642c08621080d05e605f80451bba04cc009802f002a008c3d987c9161205c40e7816111ee27344da8a0903260c64063833b067a2d740fa848507862a242b2854b10e50116099840b005e005401180450ada19bc02786af070e04cc00986b50f922c240e781610fe6064c06389cd15fe07a4141827f07da348c4414045848604cc05f802f002a008c0228d930bfa06fc0bc866f0e121a220dfcd93041204349a14179870e1a5c2dc84e11a2648cc8b381cf08c2030c0a04045802602fc27c8015070e04cc01780230d6a097c0bc85c10cde1f04344820f061e4694a2d8279008a2734544923913ee385451e831917c21d842438d0d0c1e217c2c14179817e097c1c8801309f2090c099802f002a008c3d987c90dae2c240b881cf02c227344fb8e1503260c645cc8763018e0cec39082b50c9e12142138568826700bc011815b23ca008c017815b176a1bcc00980bf002a04cc6ee9251134e26fc46d817908f62a2c2e08a89037e10ec38c8229055e2f8c54a867f0c8e0f4c8168464837f1df420d927082f3056c37392c50d0204ba0adc6f3044a092c3374133870e04cc0acc56d047904ce11786f3258a1a5c104853302662a2c337820f061e4fec99890a8826701141398cbd091102fe01780150046179c786802f004607ec0eb85e70f920a74584402f817e00bc0ac40bf817e00bc0998ddd03b6282205fc02f0266377401180bf0272180c5f581db140d04e637986951e3a1df49f48741088610e449184c90da502fe05f86e6826704cc01780150046044c30181f1009e1abc504877b143104ce01186f3002a0e1c01781390ada1abc0278cc30cce04cc35284391516073c63f85c10fe61c8c0068b6505be0a8209cc60300461bcc01787d10e2e1b349198e9f053631640f481bf1d7100be09c802f002a044c011815b001605e20adc60302b63192017c02f00461bcc6328afb0e2e1f3c1e286cf12463a7c2228a8b014a17046ee8be113ad00be3018023007a00bc00a811303e31f440adc7210e3e27dc5a08be10faa066c0bf8434802b056c00a93aa83db03540f88aba82b7005409cc023148e00f452e933903120c7405fc71718c90056011813902b602fc12d840b002a104c1f483a701ea058468a8b090cde1f2205fc15b00462a2c05f81e58cde084c12340bf80461bcc09c860315f61f441e28717010e02fa0adc13903da37740ad91ab03c9056e09c81ed1bba008c379815b151619bc1d4824b89c613142fa41f1951607a42e081f11d3d085e11285eb07c9056e011813903da377430187d10e2e1b9c78e81db121504e60118a5d004604e41a1813907d6096c2f385850ae904e60f6802302b60f1409c81fb8bce2a2a09cc6f3071e319438b86cf0d9a248c74f8975088e132416a813901260a120f6c0231ad2085c0fd91ab03d907ee10b8013004600bc1f581d7049648e40fd424b804600bc2468709161242e4096829d1fa62bea10bc023007a085c125822f05820ea2125c6030e462fac8f04217807a1bcc3448217047b19bc54542178de6180c63287230e2e1b34258824b0b4500f637984ab091a00f2104c9f51c9a275a0fdc9cd06ce4e8a0f6cd931876161c12f41e58b0e28220dfc0130632008c19c833d03022a2c2e0866f18ca180c363890a81f74ec4070821700e21b4c2f684c6806f03c42f39454804700dc8f28023006e06fa011c037081600dc01180fb008642bc81681ed022602fc1b78c3d219a0be440a804903f6)) (q (ReplayFast.packedGroup 6 0x1413683de80c70c94022c037002a019c568804500c631243e688e915922cbc84d85550a55018e01b8015008a2b4403382491499011656887ff0e0100de01b804500c61fd42314063808a00dc01e800500c6020437981fb0c0614442334063806e00140228363007a028c0408ad10822119c1f381890a9e43345ef86430c8a0f9c815810719d5011601b8063008a1fd456b8324808b018c01b83df007a00140408ad108220f9c02286d107de2ca409c811080c700dc1ef83630146018c17185490f3241b40884063806e028c1ef803d08a200140408ad108220f9c194846709ae098c04b833307ca018a04bc547012d020601b832480ff162c54a4037806e01fc01b8b7b010101a60348a3a810300dc03380370e460204058802b015d020639180370ffe004c7a580a51476288448389d51422293418c85c30dda2efc0cb8bbd01023bac215902f1dca0e440d140a5806e2b4401b87550ab62822040c723007a020451d8a21120e27541728a11137a05bc2ff81f90b861ac45de842b01ae033c729900d0d720912040c03d1bba276c05589d8808b005401e815b08cd00f601e804500ff1bf45b14045810200f403f8045144200ac50c4045807a0114568854f014a02c4057cbb50a99029601e808115a22932040c081007a0114052839116f6097c50c80ab8c26170c55e8541015e210c22540a5808a029478589da814b011404086131b250206568803c808b019c01ec015007a12f4002403d802a0c9400a8081008a005401e8324808b00540228324813f005425e4045802a028c02281110c820f9c04f800505c602c4197409f8f9a0054022811107ce10441948b29045e1242022c015064a011435180150f32001404f80a5070e013c11d858f025629cc039851303621a3425640a587ce098c08180a50bce06240558e05001d029667583e6813f1e6400a800501030ca41f383df0a8e020404bc0150b8630ec16f800e808b0054192801507ce1e640028045012e027c0c484f2813f005420883e707de14cc04b90cd20562d640078c3f0d960f140cd86f90149025e00a841107de0f9c1ef86d1010308bc27940458f32005400283e704c6040c04089090089020600a83e71d2e0f7a03fc7ff104e2bda034cf0b13bd019e3ff86e880c74d74088401580c6005401b845f178a1fd417180670bda063c03f825b006e018c00a87f5178a117c17180670bda063c03f84150f9a23a4028806d15921b5c2e086f30f32025c034878f24c607a409b8ea30cb21432034c4150c021e4c2b184ff08363a8c2ff88ce80cf018c00a803715921b5c5e285c10fea0bd42d88cd305561e640588cb500ce26dc51f8a1b12962792033c2e3082e278c50c854f0bfe2424728810312b5018e00a803708be2f14171837b00c617b400a8037178a0dec80c406395922f142bf81ae806f005401b8063013e291a031c015006e2f1403380810f9a23a400985c10c9a0ef4171809f00c617fc50c40678fea2ed41ed826680c718d42988be102aa282472585cf0ac62a2431c8705086a07247d28849109620b469d8979021100de00a83bd00c628d418c8037147e190452380150f9a16c4474879280c7018c01b8015167a004c1de82e30f9a23a40588bb50c02019c50a82e90f25019e2e182b3032e170c0aa8a891c965124382806716b6285c33c847c80cf10d439e828d075e2782031c037002a0b8c2d88cb501622ed462f8792806f1e6400a402f85fa263a00ac015006e00bc0318a4d03ca2a2a031c01500ce26f41b7806314a6284401b864d005e15242e191250ac6106c0348a450452293472c8e9f0cce07a4097824f049a010c17d89a30c66045c065811b06be40f431f83230a6216fa034ca110a921934338813f1441019e01b8d69005d018e01b802f002a15c479f4037802a294c51d802f00d226f41b780371422018c52280d30c8208a436b8be30f921d642e0824d03d2195414c4063802a293400a802f00ce010c4d1847b0ce2018c01b8a11147601a44de836f14a6241c10b89eb144223a43118321178e040c54c8dcf0c66181c47e8fa5060a125c56981f71e56301a033c063002a00dc5088a3b00d226f41b78a53005e241c1f189ff149a2e7c29982171cf627ac4d18321023e170469b85690c7e1b6c2c0817b0e79018e00a8037142228ec0178e4113fe010c0314037802a28ec01780670bce1f2436b8a4d006e0cdc1a54069802a00bc03480bd06f64bcc33740bd826202fa034c02f06f600540338a1104464492033c01500c642bc01740638a2e268a017c015149a00bc00a86f300ce48940ad87c90b82018c50885490ac6106c74f8395124613945b285ed099a4192031c01514a6004c4ea8067137a00bc912815b00c6044c18c8907063a2884034871700160abc522406780c6044c01786f3002a2754009803d1422019c0ac86f302b6005401e8a5313fe4b1434b8a8b0b8219bc2f58be1053617f49198b7314be13548698e0880cf0c6452989070b9e152489285c30ac6033c0aa8705083631643338a450d5e27fc299841d18d618fc387822b0869018e01786f3002a27544d181ed142207ec01e9225071e2a2c66985ef052e17d45b284cd099209044ba8cf5058a0fca017c015149a00545298a3b13aa0c6400989070f6600bc08980671422018c4de8ddd03f208ca031c0151476) (ReplayFast.packedGroup 6 0x2a3a056c7b90f6e06147da80ad0cba195c0f9832d0f1a190c8598c410a2902b60c284db051e18244428eeb015903b67da86710dae015c371872d08ba276c5ed92f5134e2b746508bb30a820b0c43788b91eda080c3938455163e046c57f404b802a37740088671143e399c3e88541009652bc3c68c4116221632025c0150e2e012a06bc0150fa21c5c4dd8671004e156406b94af0ae61e3432188811112423a06bc015009727a436b845d1495004600a804b002228d434e8a3b14720c5405340118096004452980c984fa2932008c01100c63ed403d804b019223ec2e38603216615041388c231cca0c9a064c3150d3a029e6328afb0f9e346c2e386d7028d01d650d854f0c2641745888c410a821632008c01500c612e433886031876287c57d86030a9e31ec0088b11001300241ba404b80c6012c51d8075002a346c51c4075802a28e402b86d7146a1cb436684b100f623bc33885c70c0631944028afb0b5215043a381a1081e1632025c01500c6009c03a8a591a36005452c89bd149a294c39686d70d9a12c471e8fb5120e01ec1388817058621bc11381f90ab23db4053804b0efe28842ae80b6814f38f47da807b05ce211c147800303f2385c023801d00021d9419c850f0f6a340a03ac0751a36005403a806313763a2ca57865d0f1a1e3c20d8765018e19c4013860318462ea428e407580c6009403a86e50dc601ec25c827118460c9c2e38e6480eb005401286711d160c646118ddd096e180c26e84df1e5e1472031c0150ce2009c2ac89d311ae27244ea8063048601d460a86d90f72061486681430bb630f406b80a7057234ec547407580c6275403a89cf0d3a090c18a80c881a314242c640c9802a273c4e488d713a619c406887b70f7217040c285db187a035c15582b91ea219644df89cd0f1e1cb4454901d08ba01cc2c88161083e0f148114075939e01d400a80c913a5035e13885cb10ba0c841e58e39203a03fc1184075802a018c18a869d13aa272446b89d30dae015c37186190a4601d430187bb187618ec06ac17d0a59018e4e480270ab2018c00a89d3182a269436c87b9030a235c4ea90cd0bb640b461e8ddd060a172c44282b918ae2a3a031c01500c6273c4d289d511ae274c33880d10f6e1ee42e081851bba26fc2ed8c3d0b960ae475289cd0b221cb41e2845d01a7298c0b09023083d034600a89cf13a619c436b80570e5a11744df8bb5019f0f2c3544063802a274c03180c980ea1eda031c0151392275446b89d30dc6018c3dd8ddd0a5a030e3018ca080c7005403a40118a9e30fc82e8c4100220b742c64027802a018c05183f1004e104436c80bd91b20f7a053c327077e2c747c74063802a009c0648063141e052c17185c703f9018e00a80270192018c4778a3923aa272451a8a31014e437454487bb04c2067c14780c305c602f2061c54904c902f600a8a3514721edc47782710142222c51d8b0f157a2bc48168d1f05b23ddc052cee901cd018e01380a50026018a052c027017a0324009801514a2240c06182e30149032600a80c9141e28144e180271416238c60a85db0b8e17741718a111f6a40b413884b902a5032601380c91392005451c91d5146a437459c8261019e1e6451d40cfa05a2af48668d1e8193004c064802700c7018c05e40c9802600540138a51120602f406182e3017d030e60785490b8644942e782b302aa2a242b1813b0c5610946038fb7075a0ebc422889504a102f600a89d323ae273a052c015167a30d452c8a4322021f4c5b387d10c8206a42838352804f009c1ef80a506c502c61948bc707cd010605e8040814b028c00a831907e2175c7f083e6804f005401389c3141e000c4ec80b1004e281405289ed0eaa28240158a11002a283c4e18fb51a9a238c8598271116621b4147800313b2097c4d58d211eda3a9470b804708aa00741018abd06721ed45fa40278026009a05fc01514b230f44818e670c7a287a052c013004e281423d8755002a283c4e18d4d2166238c7da827110da0a3c40c82270006276412f89ab1a423db4025877f0aba196c22d80a4804f00543aa80bf004e23bc51c91d521ba1eec3db83b90e8e2bd450a406785c600ac1c54027817e009c03382e3005600dc02b8eaa80cf030c031cfb500c62b6c0648066819b1cf431f40638f1e1e4403140c3802a240c52c8a430c82303c64e83190baa1e4c870860f11ca2af423b8dc90bb2089a013c799017e030c01380031f6a0334064c78d0c8a0322066c01512021e4c9a289db0a921edc13d86d701971cb422e402781862b6c00a8a591cce009c50f40c98c8606ec06840c3863202fe00a89d30bf2275410c89c4817b0c541c3825680c7303c3c98fb521ba018a058c25f067d02be30e87d5034a3372055c5510aa6029602f8227110e0e7c2178c24813f00ac525409782c2298c27d40818c8200b461186be80cf303c7da90dd275e089c23b879300c70c7c2ca83310cb5011600189e2807b13e408c4037802a292a019c9eb131a30e44ed4015807a2dec00a8329006e00f4031804516f6005400280330995018e5bd809e808b0c9401e8b7b002900f601b803d00c62a2c0f2803d01020114002860300ce132a040cc49013d00f60228329008a12f42488063006e00f403386c5044a0eac3e0866f0bd60df47d5820701f60d1a033c045097a)))) (q (q (q (ReplayFast.packedGroup 6 0x8e2518016803b00540008a3914761d544e488ef237a2854519800313be1f541e2809f0a9e00ea000c0150012007417180011486171c60a8a3f005609ea000c04b0082002400e83bd004e00545288b3d00020b8c2e4805b286a190418c828d00461e4c4c381f30aae143c1e78895066a015419d817702fa18dc16840558b92016c0bd81750c763c9c1684001802a2944a1a8b3d0c820b8c2ac805506361e4c2ab80010a621b6ca38805c80030c6c4c386410f2650d41478271024e22140f9822b0002196c21784790b3e07141934055a86a19041718319051a1e4c2ab80550a621b6c02ed0050b6a49f43b140558632190414782c30a1e21a40f98268808300240258b3d003a0ef4171807b0c82505400190b3051e0b0c43480410f22143c0f9822d1a1a0d6c0ef82dd0515012e00a8067003b005400480270ab200740548c71167a012c5218a3f21663ed46a686d92376123c2a080fb00ba1e34055404b802a00740548009193a19040168c710096483452887d116ce183c17c82ef10d6223c18c8be30f260b5c9d6404b802a02a459e8fb51a9a020200ec009004e012c0318641167a505403c80831a9a42cc51082c31172089c14786410eaa156400e80ab0cfa01dc000401d8f262b5402a801c813f025c1d3408380122cf432094150632256404040798096018c0048b3d0eaa2754320802d17fa50545e189c5194209d402f88e5015e4ea2031c04b00122914013855900121d544e588f32376285c65090b31f6a150402e879119423ed485982270cfa07cc19c878d058622e42a080ab01f6080c3da850080bb310424d404b802a00244e98a43002a296464e8641005a240c50f804b0aa2154c66c80e900b3251c593404b8c821e4c7d9831f002a29644818a1f06ba310424f40418c221b644464025802a027a011c31915fe060419c40098f320022008c7350ff21012004c011001200543aa80a88013004403180270012008c012824300b2012c4778003167235344ef902d00ba27cc2998c6900821edc5d685db0c9d012e03180110046009412186d90095016651980150eaa47e4121804b982a176c2ee841716720b0c138886f01761d8c316836a804b008c004801100c6009c03c8b3900b2012c4d889df1a9a40b402e89f30a6637bc02087b70bb6009468f40418dae1b7c020405d8be646f43ea8d9b078a05a41d340419a3e0654020404b80c600440118b39004e156436c90b320ea1ee41dd828f04e2221402e804b02862e642d683bf0c1e13b202ec0270ab211ec0564059802a018c008802316721d54013855923f209ec20b8d4d0bb60a3c4428a33205a353459c89b503f23a945478d2b004b14cc30793b280470054013800900221d540318a39006e009406b89fd12c20054121902d12060c648668ec901060bac430886f108e03cc4f480df0ec602ec02c805d0045037e36b86dd08ba02ec9a740d7802a1a8c2f98a1f1cce2c4c3e883c50e2e036c646845d0b1e013c1c38d9b14de03dc3564025802a004451c80090eaa009c0318559137600944fe89611bde287c00a902d1206182475490031682239417582f91142189c7a285e2804b005450f8015001228e423d8ddd00c6182406b40098022018c004807b1672443406588ef04e2171c3018c651a360efc3ab93e4801300540088063120628e463286170c061c840128243001227f45f08b410b92171447282f90c4e008a004c0150ce211ec50f8b590011009600a860312061d543388ddd1376037c4fe8be112c22d042e488e5086a009423440df802a19c423d8a1f00132bec301854f001231ea069c1dd0ec1032e36f85d10f6d00963098df70a9e417461f8fb307fa33ac2fd83be8023005403180270022009452c8a53019627fc0018d4d13d6032400a8a5914763ed44838a53137a29340fc8e3d058621bc7b680df270d032e0128a5308f6032400a8025120e28ec5298a590022018c0138559137a48940fc8fb51a9a38f4147888501da2a3a020c2f1038500960088063004a032c00a8a35147223bc3388a15237a417c5d980410f72336465083b90f6e2c4c25c858d0bb612642848fc481970094008806301fa032c47d846b14362ecc6508fb521661f542a0822719b2126417c850919b5032e27c80031f6a01043db87b90b820eec8598227187a12e422a82f90c1a2c5c3e883c50a123f144ed8a1901a6032a020c3150d3a1b5c02b80ed11520bc430c89db25ea2ed429f8bb31626010417040fd802a00440128a51002a1a740138e67187627a43e8871701b600dc06fc0cb14c617a40e780de81b7005450f89a10b36140c66d4025804e00440318025136237744ef8015147228d407685590f6e176c2ee87b9077223bc1738839058621bc1138a15237a150417f80fd0cfa154c0f58b5d01b63db408d8b1f1b4e164a07ecc411622347a076c6d70196015a012c0150022018c33880270ab2009452888fb249226dc0fc8fb5216635347528a47044e0b0c14788b110de22141018f6d05f218343e8871708ba1b5c07e8a8e80974f5454740259bba00440318671004e15640258fb501da1edc3dc8185015a00948598227058603ec458886f135a07e47b68ea5040603f6023845481f71ee43db81851f6a089c14786091bee00740b1865905220cf2056c7b90f6e06147da8025015a26b40fc8e3d0be2) (ReplayFast.packedGroup 6 0x940548243007613e46a6803d167240b402790cd187a01ea027c71915e239d41e880d2807b009400f892f1a9a13e40008a3f277230cc18c8c3d148e0c9c02782710bb61edc26c90a70079013e1dc87b905760d5a01ec4cf0bb61edc36b84d9078218d403985fd02c2063a01dc0250152090c27c800313c2279438c93b91a9a2ce473a80d2803f00f401d80af014a01e402a833f063208a4949835f034a013c17180630a9e2b3c00f404f804a02a409980fb0fa100ee089803d00760ef417182ad0b8e013c0cf88f313660c644ac80cb0712285c382873d16b5067e01e811300760ef402782e30b8e1f3415687b70f76032c37083bb076613e4161805f04e221f444780a1033e05544d6831904524a4c38280e7206a0f520b9c4b3064e16ac05a8fa4809f044c01d82e30b8e0ab4000864d004a23ec4db831907121edc4ac846b0c6a13643a3403b804a02a4012803b11ae3ae44e589cf134a2ecc3e88af10452183c30683d1060a0c9c5698f391cea039c13885330bba4f1201dc2ad009e057438c8bb3007505764d98319219a25641c48c3d205a01ee7b0889280771c6457887d10c1e18346a68b391cea13e401d8454809f0ab40128a3f11f626dc18c822925260e244ac83d307a2097421a8327006209c2024c02501ee11ac2ef403d8226009400980010c9a074c17183bd007a02bc03c80810632261c027804904be15242e18a890f260554382870b0e2901261718063061231ac033403d82ba0e440e983bd05c6004c000864d0486044c2e3803d09f201ec68d88050f76055436f805f05ce0a3c4438897108e2064024817304be0c2421189ef033f17fc4ad890882e71524892819f0ac6340c17684b2807b074c171815d002600040898025147e00f412f802103de27e46358a1a82bb074c1de804f809e0b8a069c2710c9e034a027c04f00f20104031831b0bfe153c3c98c7d0c82019c02d82e90612020a027c025034205cc357804f06120574001877b13b50686001819b95c6277a0a2c079004a0204054811b023e11c40a2402580260092022cf5f169e09d2012c19b004a01120cdc75502b2193402282e3005617e447b8a190b8e17fc2a78d1b194220142d184d30e8d05ce001860a82bb066c4e1414780161a443458e7908e61a9a064d05d28b102e6348871b0d1d029e11b8aa2808b01140e981590192011405383df01720014055815903a61a4418a83250dd6051a053c04502b2074c05380c88173011405c815903a60574064c0c9064905760ac8173064902e60ac804503a602e46ee80c902ba003a05cc159014f002c18a80b9064901163aa804500ee029c0d0855b010506860228077014e180c0ac81d30d222bec3e883c50e2e06846ee804100c631ec229868f02160e920d0c3c510f21a4418a823f01b60e1c1aa40a7808a05640e980a70342032401b41a182e600da053c04500ee074c0ac80a71bba03240ae8040814f05640058879062a08fc05c85e900c62d6414e8040808b05640e980a7019201145268197832e2822022c0a702b2074c064804502ba346c36b869282eb171c30187d10a822af414a415d80161a4c38685e9053901160ac81d3014e03240228c74819304744918e7e814f074c0ae80c902b20c5434880a702e606840cb825e82e71cb4375845d061639fa0aec31502b2074c3488879047e068c4ea827d000627ac0b98d1b0dae1a2c6618acd0d4205741e282b1018905ce348817502e5068e0ac800b0d22029c2f480b9053a068602289cc81731a4439680b8828f180c2eb81468337020c00189d8832f086450c41958bfa064e04b818f89aa1314609418d93b2010410c89da831317a4039417991b627844ed89a713c61bac633830713ad05de116828881731bac05c417582c217a429041738cce19ac36b870d03d2346c2f48579018e2bfa0add3b70429056600080a3003a056420882e3221a02aa0acc001057e007203ec5c7167d00760008363014600741948005015610447da844921663534138836a803b00041f38329000a028c055801d02b2003c0b780ab0dae0c94076872d0b8e153c03e415982b20d8a00ec3630156044400e815b02df0c940b1c7b71a361704013415b81561b8c37284491a9a089c9dc8c3319b20be20acc0030155005600a861e82a700542ce414b802a0b6a0a2c015098504fe00a91e68073005401c413d802a0d8209dc015038d04e600a8d66826f005424740a9802a02a2099c015186904c600a821a825700542d24127802a15ea08fc015251d046e00a8960822f005459b4109802a2a92083c01503f903fe00a859a806b005401a40fd802a3a5207dc0151ccd03de00a8e1a81d3005499b40df802a47e206bc015232902ee00a8710815f005448140ad802a1032055c01507e1029600a89d2813f00544d04083802a283a040c01514a101e600a8a4280ef005452c4067802a27f2031c015143d017600a871280b7005451c4055802a26ea020c01513d1007600a836303660fc2000c015000228e400e8a350012010417180cb11de272459c807b05ce211c00185c7091e012e4848b5b1bda2cfa020c00113920024518801d146a28ec8e1801515e228e43e881a9167223bc6198bb31a9a39d468f803b851e3ddc16c8ad301490076000801d0056002465a936505c637f450a401f803e1e4a013c097013e)) (q (ReplayFast.packedGroup 6 0x40778128820b041408980db00260b8c07f81231a3604cc06586e1025a171c7af815500fe2d1c299857d027f18fc302873c80ff27d446f89a9064209c403f413391f60464505412d91b627944ec82610099048e00080db01fe0414097837d025a004c1718001183e346c36b868b024504b600980db05c603fc0924105809e036c0828013024a0b8a08ac11513e504962868115024a443451f412598d604da08ad10d13f1041601f800081b7004c01580db006d04060748e9913b103fe021800081b7004c0158a3d0002004c07f80db1ad200ac4f1899b136a4e1450c40ff82260094009802b0eaa0b8c5048acb0231038e1db87bc81b7004c06cc02b01a7015c38140458006277ca0a85ca807728644f18d831335004e01d80410026000403c8d6900aa4bc403b403b807627ac00980011ad229144de82290642241c94983c7079240f451081050b42252a01dc045058200ea022c03b1e160112068c001087e198c0da40c389ea13442bc40a583b2158a02cc0711fc612fc7de404580761d5402c8001002600ec6b48a6b1ebe0112003cb4f0796001a04ec001226601ca02ccde7169e0162022cb4f18660c9c421883b25e2011203dcb45003b000c00e40598c1a0c843398a6c809f35a40004045a3d63c1419083cb1c720e8478d81768077004c0c6800113c24bd45f589e51ad205e2016c19d27720be2012d0af0001004e0098079008201dc02d80630c820c84361879280274bfc0018013148a241c51089eb0c820c84480894b14221e4c4de94150a9e0164116867d10aa376c56086d7004a015a009c013005a285c10c8a06805b00ec009c0130006319457d87cf26022ba40274013802600b40228061a376379a022cf5115d2011202fc003142a184c477804f8b8e1002026c0030c3609bc294403b8c822ba4a0a8045000604fc4f089d901d2277c3aa8c9d11b230cc3dd819d157a0be2009cb3d0076004c52280d9137a362c320832121663d7c7898be3152a09c4284858a80272cf40098a3125e226c2009cf510026379c8598f5f169e0c8480e860d0a1500ee0008b3d027e27844f589a713be1d549dc8f13216630f461986bf05f2177444c87bb02fa0604857898d06f2061a016c13f13c2236c4f589df0c8250540168c3d0d7e05c42ee827b14c6030c012c00106f60d1404784bf228900762e3867480273d4402240038656000600980030f32056432680010222000c171802508220d8c00e83e718d60ca41f383df0a9202ac2248fcf2892346c36f86e100be221c4bc401d80020c940ac800100060b8c00e83e70076012662282628077000400182e302220f9c63583ef0076163c2228f0d1552054c7f1807109ca0454336403b85c602ac25586d71a35007600182e3000202ac2e3847480070004055800307be175c012800508220d8c19480b121ba0272001c001000a0f9c5d9800100060094208801d0076002c1f78005064a0ca4233804907d62f8405585c10b8e018402686f7025a2aaa001c001000a0f9c5d9800106c6009400e803b065202ac0028003001e002c1f7841107ba081402483eb17c201361ee80ab0b82171c2ba8ecb00c22b347f1404980020d8c01280ab000a000c007841117c20f7405585c10b8e01847f181cf0d7500ee0008025000a1044088871917660f9a018c049008e00c467687bb02fe060c1bc4031a056011c01d803104e20efc19387d31eee150a018c61d0061012637082fb0f720ae46d3403b8dbe14bc3db84db1cf500c677f87d4803f108c440888705f21ebc02f40099a8e40ca000c0310002004c004801f004a020405280af0152018c07d8cd9205a43343e883050e2e2b4c01d8067168237dc754834f0226040c54980db0aa61a5c16780548077018c338847b0016020c0a58f2b1275007e00f80318f320002010cb0711c5007e009802501520004004802111ae273c5e189c51942150410c89c3001627045a088e5003e1b843dc82b5175900860008021004a2d140548671007600944ce846b14360c6480e8c2319b603443e84021804a02a40898031004a02a4580803b004a02a408980010012000c02489e508d6286c66c8021073a291c2e0820501c500c6580803b004a26dc6a68319071230f480e84550bb600c47328434807743346118b391a9a007e81683271ec209c2000c01f000201e401d8055045203fa01dc001003e027c121803b00970b8c01ecc4500c500ee0128079010202941bb80a90266047c0a28beb07a60f4461984710c120c14318881915a6013401e80e68003000400f892f004a00ec46b83bd1396262c4e789d5134a2fac1c982290c1e18343c6878f020214da01dc001003e012c171803b1332311450b403b803e000402582e30b8e00ec49780cb0f6e1eec37083bb09f2055402f828f04e2225c05083191a1a261c382850f02e60eb2025c03b125e0094054815d0e322fac57884f90632183c30683d112b20c9c59c8e7504e100ee0129200800300ec1de82e30486007c49780010c9a171c02784f90006353459c8d1b02aa1b7c161805f05ce0a3c138885b112e211c0258a1701420c6468689870a1e07fc2598d030679013e01d82e3003e0094135403b8486007c4978025015200ec75c89cb1316273c5d987d115e20f4c1e8860d05f20c1440a8ad3021a11c402680e70c6200f61ac81248077) (ReplayFast.packedGroup 6 0x41be8303015a016403681cf1719016600082f106fa0c0c04e807100b212fc5c681cd029d017e02f804595960282009c0090f32004c019804502261acc05440458066039a009c001002600cc017800910f6156417180a901161edc3dc85c1030a0114049865f0cc215e467380f11fc6364c2ed862f00d20ed415a89e5175a275a034cb4500d1024e00080450066004c017800910f6022c3db87b9030a170417180a90ab2024c10590cb0cd6339c07884f1168a260405d809b1b25024e0008089087e19940da408988fe0002022c0010066004c017800910f6022c3db87b9030a170417180a90ab20224022809304160a4c8658ce7088e03c45a28d9300e6026e2ed862f055601a6147883700d1024e00080d108fd022e17180a90dae02242054045800219a4333868b12ee084c10584470089022600080a50112022c06890cb0d0603c425081e68117000404d8527031215e2044c0010cd21a2c4bb855f0416011604585e9207e13ba019c0090f3200cc004802f00260224049876b001200bc049869100661d5433886d70cce106c2e38e990089024e019809301721eda062c3c50faa1fba05cc5c1005e004c004810901d238e45368c3b043e1c5c2fe80b8812700cc0048013005e022434886d70cce106c06b409180061eec1378568806700243cc80010012004c01788790d22012c03980330dae1edc2e08a708067000406e88790d22012c03980f1219621ec81f803300021a44345804b10f201cc07883eb003e15d40c580c5021e024c04881470e2e032428b40dd800221e4348804b025a01ca044c69100961cb408e8e7f1d7e02640448c9f0d1d011e2e980e2805f011c171802f050d01a600189f7133603744da4011800202340084047805e015c03489e3082e02a402380cf833230ea03fc0571466291c0a189f680d31d5401789e3149a011e023800880bf238c03f402f80121e64034802f016e017c05440b595da105a02fc05f016a41d405040b7801219c452980cf13c901a600487990eaa00bc004867100d205d468d85c71e963284859890713d628843728c1b0c720c84382873c808f19c4067404582ea2842017c2e3008e00bc00082e3008e42bc022402f96aa02a401a8b59005d014e052808e808f0b8c00980090252014c05b86d714c604140b8801316aa1ee409b89eb147628444ff89bd134628841da90db1702011c5e3937b060104de3aa80090ce2033c1d440b78002004c004812900a61cb43aa82e30d9a1b3c0c884bf276202dc1a580c701ea04dc0048671119a17f42dc85c1019e230209bc3e305e5014e000801300120dec34e8315115204bc53186f1026e014c8b7916501322acc2638372826f4f3c000412f8e5a0b2a094c0010e5a046c0948a63025b03c42f4909b09dd04a600080a50d9e06449d8834b01e21284045411b80021cb404682ca820b426c00040cf8642033a05bc00106fa0d3407080eb094101d603a8a52802700243cc80128077346c36c85a68027000401d86d7002602dc02187b7015203a498a8d83003d01fe508807f13b1039691a827a8077039407f803b1499039607f801301ca039e5a280a081cb000400480ff0026039c34a8d690efa19a42af84430872082c039815f01ca031408781b9035a024489b80ad07f1039e07f80130089036e1068372816f002407f80130016011605491e5168a02d43db87b9030a02dc4c692f513b6277c8598a930f1a011205bcb45003e360c01740b597061b6482f40a580e217940db40a1803a02a203fc5351415012e9888000802700243cc800100121a6c0258043168a004c00f807f1ad2028450c8d8316be2842050c69b0e5a047473f86eb1d7e042c04488bb09160c3203fc02f1b0628ec508810911d20d22025c00100121a6c0058043168a004c00f802f0206360c51d8a4d1ebe40f410f872d04fa1a3c8f590b308a608842c4867d0f1a5054113402f944228543b88f51169e42cc7af83cb203a09c4328401f93462d644c9401393d6263497a89db0fa22a4c66d871708a605ac4a340098012004c082804b013d002606d80a100260b8c0048d1b020a2d1405a864d0b8e2b9c15e812d1ebe02940aa80cb04e200bc00f807e805f00046b480b4801300042ac81050142036c5a280b50c9a004c17185c71a362b9c36b82bd016e055436f80e7025e00244c081710c1600bc138801fa04e046a004cd1b0dbe171c4f189b513ee38544cd8f5f0642011c0048705003e121a073c00122ea08441bd897503c102de06d80b50142004c1718d1b15ce0af40828b450c9a27944fc899d1ebe1d1c02784d909ba39ec4db40a1816a041406d801305c602dc68d8b45000211ec32682e30b8e2b9c15e8d69025a3d7c05284a502aa1b7c444889104e20a3c44281290142039c914854f0bfe2b12094ca07064215242b182ed0861039e0aa80a101ce1f8c2a4856309264e4c21840a59416152405240b7816a000400982e30b8e041406d8d1b15ce1b5c15e85050a562d147af826b0dbe0554138811b0a9e17fc63d8b3f016e168c8f084090c92053208dc58b0b3102d600980db020a0b8c0cd8b3d0b8e3d7c68d8ae7057a04dc2a789090bfe2cfc05a91e10c6a0e6426c8265051d0416000810501b60204020811300260b8c01280830b8644940aa80430642019c382811b0c7e00240bd84348247))) (q (q (ReplayFast.packedGroup 6 0x15681f8000808f000c2964045868a0002021c831000101060788000807f0d2c0004035868e0002019c213000100861bd8000803f0df40004019800203bc2c790a30aee17a42f2843700e60d2c10381692929004e000800706fa004c96582a507020d1c03780e100320b8c1668afd07b6006c1d281cd026a0fca00cc01900020df40038013068e0a9407092cb070201c41a280a9015a2e3492081cd226e00341fa84b525610066000801306fa4b2c1a382a501c210f437f8c4703a5004e00080070026007c00c8021215e007200cc00106fa0b8c57e83db074a4ec409a834d07e603ac0e68018805b02d447d40218002004c00f90af0226010c0728033006a00fc0168020807f000c003839111de475451a88d90a661eec13080d50c7d0086003802100734e340324021967a175c010403593f227cc45e8c148067000c003839111c626ac50289ed020e282c62b86d9216617742e587b8803f000400390af007e097c00f805b00ce00cc72082e28067007c009805b006e000403b8007215e00fc0338081015e090c1be811302761af40198060803f000400390af04be004c089801f05c600b62e680070722346c0998c150dbe1b84477804c803f00040098007215e097c072801f008a00ca00fc0010006001c857803f002602a412f8243003e2cf42eb88d908022af43dd802d0db204345788a30805b000c2eb8e65000e0e440168a3e806700040ab806480431eec3db82bd000e0e44371842b0121004e0008007215e0b34009801d80b602fc04140138002001c16690af022603fc3aa80e50012004c56588e280270464008c01d142100260038097074e12541e281950fa9001e00380111b52004400380550002001c00880130132010c050800905c617342a485190226008403f85630afa14cc68d87bb02ca00a430286e1076e0332010c2e30b9a15243aa856300520462009c001000e03bca4640118002002417180070022004c03480590a92173401082110ac6106c0354021800e004c921800905c601a400880590b9a3054a1d802b050d004e008800905c6008400980010106449406391748027000400482e30022171c01f8013004208440898d1b02661b5c36f86e10cda106c08087bb076e45d4063852911c6021409f8e3e8043000401f801100120b8c0108001007e004c089801100120b8c01a85c70266346c0838c150dbe1b8447789f30a6615f47ae813e8027000401f801100120b8c0158d690026008602d80831c82019a009c0d3001100460278009000e004c008803300020024009801104860b8c0038365022600fc07780210102018c033813d0bfe03e424e402180120b8c0cd8115004200e450a85ff0af900e600080030db230543dc80470b82174423f841b09ed008600482e311f6286c23585c71ebe346c573854f16b6080471282bd0e79004e0038013004200cea1d9243000e01a4004910d05c50086000801300120b8c01f8125007201e2009c00905c6004c020805b00f2017c031401381b2002601980130012001c28c802100fd02861b789a881330dbc4d5402180aa0b4c61d8021033101fe1b789b680a71d0426289268067004c9678006803f045c4ff4013809e000401980090152090c003801f002601fc050808d0132014a050c009002602a401a8b55187611aca0b86992379007e00080090152001c02180692486007c02c85d704320f8200fc001000e010c0348033001202a404c80a11b2600240548007003e4bd2050c001011a014a04cc3710d6501fe00480a901be105c03f40338012001c019804f06e204aa030c11f00f100ce0008009015200fc8fb8061079600ca004c009000e1464169836f1ded00260e9804f000e0d940368099002600241f5809500b2175c13d87b70dae04ba00fc371003d0256000804f0236015c68d808f0bca0542047c08f000101762f485748013074c04c831501422934004871710ae1f4c1e28c94801301740e9804f013200940508a4d012a139c22680a70002074c003836500da002204ac05d062a074c34e878509d213ac0458099123a001c1b2806d004a11840508071054e01bc04a81cd014a029e20c84531c59029600080e118fe050204ac69d001a08dc8148775078a44d470485bb0fa9017600081d3009e02640038365014201b434e809525e6017204ac001062a1e1429f809524ae0aa441881cf24ba01ca050c001025e4f3c531409d800213ac274847e813300040e9804f000e0d9402180690126105404e872d01310276003806900b2026e2eb827a8133000434e8099013611b434782590689026e18a869d115201b4027800101b60d1204cc001062a1a74454804f22de029c18882810132003403981cb15ee026c23686cf089e1ddc257409b895a1ddc6044093800201b4027808d0b2e015c04780010a7a110468d85e5018501561b7805481171cdc29c878480db000411a88c680d30dc404f405f8642322a02cc371132100ce00392f513b6275c3ea835119b900be9658000801303847d3400780121e64003801380ee01045ac8062800f00243cc8033002602a402f80070dae1ee43db80e901ee0ed47bc8c3b14da38e470283cb064213f40d38305077e2b84421883b01e618a41cd40078066004c0038b45015202dc06783a8800f00cc009805f015200bc004811300b2278c5ac800680b3) (ReplayFast.packedGroup 5 0x4c67a83f91c1e0c4c0f1803f00823682008c0110026027c018808300c603ec5e34031802200240e98077006e001c027800b0026027c0318c390206019409383eb1fc6031c02e401180220024011c013009e36a200ec01d141500460118a4d0066008c52680110046065a008c1d30012013c0118013168a002c06e8a47143200444da803113ed004600880238072008c5108013188a268a011c02303a500e60e980330047001c00480650dae1bd47f187b7005a05842e080228067004c03d402d874e0e940b093be805300cc022401d80262d1400383910b9a152430d81190f6e3a645a884dd008d0046009899a8013004c004809f0022020c00e82e3224a170c2928062803b0024008801c804f009c171401180120044013c013007a027a008c0090022009c1718077000e02b401b804300ca01fc031931b14dd009e03c82e3000e004c056811f078a0e941d38cf507f20fdc01081348023002401b80130012027c0158077002230e403140118056001c01381d3032617a42d7816c801300243cc8090801300440728009002200b40148a05221a282a016c00700720244008800900ca1b5c3db85c1005a2844056807e80730244008800704be00a404d802d8072001a008c011001202a4016920b00ae28cc3db81850026001c1c88a190bb6182402d8daf0f1a5052000c02100e6023c03085e5010200042b784bb09ea08e404e4011802200240488671002600ec03a4011800e0244004801100a21edc2e080ad015201fe00380130166019410e81390bfa20745c98da30faa35dc5c440518122001c021c06900c9004636b80648013010c072801300fe01440488043000e004420a809700120e9c14084cc80ff010c003825f00520212021c07f00ae346c03f80910086004c13d85c100a2001c04583c5099a0f5c04c83eb238e15aa04cc69b21ae0a0429d846f17ce12a42b7803e8117001c0488043074e0e949d8810b007e031c04580132439022e0b3869b21ae1dd49b7846d02d1010e00380130d3a023c18a80690116133402183a680ff001c048872d00fe1b5c0b1407fa76e021c60c84cd00fe01040ad4091802602440e982e3007609aa048c1d3005628cc59e8cb500ae001c1c887b70f7250543a6818500b5004601488e30021023648883d9053d00a62e680290f6d02160038013012e064c1d385fd018900a62a485cd000e0e443dd8563057a00a426e804c80c3018403f404399ea010a000c1e1000102060a8800080ff0a8c000400380061a7a039c37f000101c6152800080d7432c0004069811a0002033c30300010186a04800080bf29c4000405b8006172a02ccd150001)) (q (ReplayFast.packedGroup 4 0x5600e8009001e001c36b86d900ce028a007c007064a001c0e982e30222008c00a83e7001e31ac1f7400f800e0b8c01383e70092002c171801f001e2bf41ed80b300e200bc014803501820c5c03783f3039a006a007c0070012003c1638d1b000e004400e80090eda0f7c2e686e10dbe3324324814d167d009e00383e70a9e048c1948a9304c5008e0278015803a002400380a30db2074c00a82e2804300748868008803b002c00384108017001c00583df003a02c4131401d800e002400583df0bae007c1f38bbd018e00d2005c007003a0084005869110f21e64002804b01ba01541318c3907cd008600382bf000e009413183e7188a001c0048021003a03b40b7400180d20002010c007004211440078005004a098c1b68d8307cd00860128009003a0084036809307d6025200ec007057e074a009c007064900460038448801302ac003c007004e0042003c0090062008c00882e300560074065800700260e4468d85c7168a1b843dd8047009a05f40c089911a320482018c009000e013c00883db074a00ac09a803115fa0524171807d143100c61ed8afd0062021c1c187dd03560e32018cfe314de017a015c00700220f6c1d28afd0012004c01587f9006203d4035803f00b233541d881e2806300443fc802b000e0f6c1d28afd0012) (ReplayFast.packedGroup 3 0x4c0078799000e00140088009000e0f9c00086130a9e002c1ef85cd0005002e003800107ce009461c82628003003c003800b0002019437a8329179e00b2005c00f0f32006a000c00f0f32001c00e800b001200041f780050146130429983df07ce2ecc38b8131011217048014001802a0024003801d00020f7c8eb80a28003003c00d85f30032003c005801b000202cc032808d015a04e43a1800d03a235dc02984c507f203f436a83a3002d006e0038005000e0da2000c04f0001005600380148003001c00080158042028a000c00f000e002400a80010179)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1.H1 := by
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1503 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1504 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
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
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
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
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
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
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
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
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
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
  intro h27 h44 h48 h52 h53 h58 h59 h61 h64 h91 h94 h96 h107 h112 h122 h123 h125 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u32 := (R u96 Z1587 96)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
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
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2471401 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R u96 Z3308 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z872,(R Z4113 u107 107),Z872,Z872⟩,(R u1 Z1644 1),(R u48 Z2384 48)⟩,⟨⟨(R u7 Z297 7),Z3632,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1002,Z1812,(R u123 Z2625 123)⟩,⟨⟨Z481,Z3934,Z481,Z481⟩,(R Z1189 u32 32),(R u7 Z1971 7),Z2792⟩,⟨⟨(R u6 Z650 6),Z4011,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1415,Z2185,Z2906⟩⟩,⟨⟨⟨Z35,Z3376,Z35,Z35⟩,⟨(R u27 Z900 27),(R Z4131 u107 107),(R u27 Z900 27),(R u27 Z900 27)⟩,Z1698,Z2422⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3746,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R Z1051 u69 69),Z1841,Z2682⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3955,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,(R u57 (R u27 Z1229 27) 57),Z2005,Z2815⟩,⟨⟨(R u7 Z700 7),Z4030,(R u7 Z700 7),(R u7 Z700 7)⟩,(R (R Z1454 u61 61) u157 157),Z2283,(R u123 Z3084 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3441,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z950 u91 91),Z4155,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1730,(R u57 Z2490 57)⟩,⟨⟨(R u65 Z399 65),Z3868,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u70 Z1089 70),Z1889,Z2698⟩,⟨⟨Z576,Z3973,Z576,Z576⟩,(R (R Z1295 u58 58) u154 154),(R Z2061 u112 112),Z2844⟩,⟨⟨Z739,Z4051,Z739,Z739⟩,(R Z1504 u32 32),Z2329,Z3198⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3505,(R u70 Z271 70),(R u70 Z271 70)⟩,Z984,Z1760,Z2580⟩,⟨⟨Z450,Z3916,Z450,Z450⟩,(R u71 Z1139 71),(R u70 Z1935 70),Z2768⟩,⟨⟨Z616,Z3993,Z616,Z616⟩,(R (R (R u27 Z1347 27) u59 59) u155 155),Z2135,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨(R u65 Z821 65),Z4084,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1575,Z2348,(R u123 Z3244 123)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3319,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z878,(R Z4118 u53 53),Z878,Z878⟩,(R u1 Z1653 1),(R u48 Z2388 48)⟩,⟨⟨(R u71 Z303 71),Z3642,(R u71 Z303 71),(R u71 Z303 71)⟩,(R (R Z1027 u5 5) u53 53),(R (R (R Z1825 u44 44) u52 52) u164 164),(R u123 Z2638 123)⟩,⟨⟨Z496,Z3938,Z496,Z496⟩,(R u96 Z1194 96),(R u7 Z1977 7),Z2797⟩,⟨⟨(R u70 Z664 70),Z4015,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u96 Z1419 96),(R (R (R Z2194 u44 44) u59 59) u171 171),Z2910⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3384,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u27 Z907 27),Z4136,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1705,(R (R Z2431 u107 107) u112 112)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3773,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R Z1056 u69 69),Z1848,Z2686⟩,⟨⟨Z554,(R Z3959 u107 107),Z554,Z554⟩,(R u57 Z1235 57),Z2017,(R Z2830 u53 53)⟩,⟨⟨(R u7 Z706 7),Z4036,(R u7 Z706 7),(R u7 Z706 7)⟩,(R (R Z1478 u94 94) u125 125),(R (R Z2300 u61 61) u173 173),(R u123 Z3088 123)⟩⟩,⟨⟨⟨Z162,Z3469,Z162,Z162⟩,⟨Z963,(R Z4159 u53 53),Z963,Z963⟩,Z1741,(R u57 Z2503 57)⟩,⟨⟨Z424,Z3900,Z424,Z424⟩,(R u70 Z1102 70),(R Z1900 u69 69),Z2736⟩,⟨⟨Z580,Z3977,Z580,Z580⟩,(R (R Z1319 u89 89) u122 122),(R u57 Z2070 57),Z2853⟩,⟨⟨(R Z760 u32 32),Z4056,(R Z760 u32 32),(R Z760 u32 32)⟩,(R u27 Z1546 27),(R u48 Z2333 48),(R (R (R Z3209 u94 94) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3524,(R u70 Z275 70),(R u70 Z275 70)⟩,Z988,Z1772,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z457,(R Z3920 u107 107),Z457,Z457⟩,(R u71 Z1148 71),(R u70 Z1944 70),(R Z2778 u53 53)⟩,⟨⟨Z625,Z3997,Z625,Z625⟩,(R u27 Z1378 27),(R (R (R Z2143 u44 44) u58 58) u170 170),Z2889⟩,⟨⟨Z845,Z4088,Z845,Z845⟩,(R u96 Z1620 96),Z2362,(R u123 Z3254 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3327,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z886,Z4122,Z886,Z886⟩,(R u1 Z1659 1),Z2393⟩,⟨⟨(R u71 Z311 71),Z3661,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1034,Z1830,Z2674⟩,⟨⟨(R (R Z526 u91 91) u107 107),Z3942,(R (R Z526 u91 91) u107 107),(R (R Z526 u91 91) u107 107)⟩,Z1202,(R u71 Z1993 71),Z2803⟩,⟨⟨(R u70 Z677 70),Z4021,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1428,Z2265,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3390,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z921,Z4147,Z921,Z921⟩,Z1716,(R u48 Z2444 48)⟩,⟨⟨(R u1 Z376 1),Z3818,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u6 Z1067 6),Z1852,Z2690⟩,⟨⟨Z564,Z3965,Z564,Z564⟩,Z1277,(R u48 Z2025 48),Z2835⟩,⟨⟨(R u71 Z721 71),Z4041,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1487,Z2306,(R Z3104 u122 122)⟩⟩,⟨⟨⟨Z188,Z3473,Z188,Z188⟩,⟨(R (R Z976 u52 52) u148 148),Z4163,(R (R Z976 u52 52) u148 148),(R (R Z976 u52 52) u148 148)⟩,Z1745,Z2548⟩,⟨⟨Z433,Z3904,Z433,Z433⟩,(R u7 Z1118 7),(R u6 Z1912 6),(R Z2750 u125 125)⟩,⟨⟨(R Z601 u5 5),Z3981,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u27 Z1328 27),(R u57 Z2078 57),Z2857⟩,⟨⟨(R Z787 u112 112),Z4060,(R Z787 u112 112),(R Z787 u112 112)⟩,(R u27 Z1552 27),Z2337,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3598,(R u70 Z279 70),(R u70 Z279 70)⟩,Z992,Z1784,Z2594⟩,⟨⟨Z466,Z3926,Z466,Z466⟩,(R u71 Z1155 71),(R u70 Z1950 70),Z2783⟩,⟨⟨Z633,Z4003,Z633,Z633⟩,(R u27 Z1385 27),Z2161,Z2895⟩,⟨⟨Z852,Z4104,Z852,Z852⟩,(R u96 Z1633 96),Z2374,(R Z3261 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3353,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z895,(R (R Z4127 u53 53) u107 107),Z895,Z895⟩,(R (R Z1687 u105 105) u113 113),Z2398⟩,⟨⟨Z315,Z3689,Z315,Z315⟩,Z1041,Z1836,Z2678⟩,⟨⟨Z532,Z3947,Z532,Z532⟩,(R u57 (R u27 Z1220 27) 57),(R u71 Z2000 71),Z2811⟩,⟨⟨(R u7 Z691 7),Z4026,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1434,(R (R Z2272 u107 107) u112 112),(R u123 (R u121 Z3036 121) 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3417,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z937,Z4151,Z937,Z937⟩,Z1722,(R (R (R u48 (R Z2458 u44 44) 48) u64 64) u176 176)⟩,⟨⟨(R u1 Z383 1),Z3824,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u6 Z1074 6),Z1881,Z2694⟩,⟨⟨Z569,(R Z3969 u53 53),Z569,Z569⟩,(R (R Z1291 u58 58) u154 154),Z2040,Z2839⟩,⟨⟨(R u71 Z729 71),Z4045,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1499,(R (R Z2325 u105 105) u125 125),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3491,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z980,Z4167,Z980,Z980⟩,Z1751,(R (R (R Z2563 u52 52) u58 58) u178 178)⟩,⟨⟨Z442,Z3908,Z442,Z442⟩,(R u7 Z1127 7),(R u6 Z1921 6),Z2764⟩,⟨⟨Z609,Z3987,Z609,Z609⟩,(R u27 Z1339 27),Z2117,Z2863⟩,⟨⟨(R u1 Z802 1),Z4079,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u96 Z1563 96),(R u48 Z2342 48),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3608,(R u7 Z293 7),(R u7 Z293 7)⟩,Z998,(R Z1798 u107 107),(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨⟨Z474,(R Z3930 u53 53),Z474,Z474⟩,Z1170,(R u7 Z1962 7),Z2787⟩,⟨⟨(R u6 Z642 6),Z4007,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1395,(R (R Z2168 u105 105) u122 122),Z2900⟩,⟨⟨Z860,Z4109,Z860,Z860⟩,(R u96 (R Z1637 u94 94) 96),(R Z2379 u112 112),(R u96 Z3299 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3311 u112 112),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z873,Z4114,Z873,Z873⟩,(R u1 Z1647 1),(R u48 Z2385 48)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3633,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1003,(R (R (R Z1820 u44 44) u52 52) u164 164),(R u123 Z2629 123)⟩,⟨⟨(R u27 Z484 27),Z3935,(R u27 Z484 27),(R u27 Z484 27)⟩,Z1190,(R u7 Z1973 7),Z2793⟩,⟨⟨(R u6 Z651 6),Z4012,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1416,Z2188,Z2907⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3378,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z902,Z4133,Z902,Z902⟩,Z1699,Z2424⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3750,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R Z1053 u69 69),Z1842,Z2683⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3956,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,(R u57 (R u27 Z1231 27) 57),Z2011,Z2823⟩,⟨⟨(R u7 Z701 7),Z4031,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1468,(R (R Z2297 u61 61) u173 173),(R u123 Z3085 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3443,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z951,Z4156,Z951,Z951⟩,Z1731,(R u57 Z2496 57)⟩,⟨⟨(R u65 Z405 65),Z3896,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u70 Z1093 70),Z1890,Z2699⟩,⟨⟨Z577,Z3974,Z577,Z577⟩,Z1309,(R Z2062 u112 112),Z2845⟩,⟨⟨(R u48 Z743 48),Z4052,(R u48 Z743 48),(R u48 Z743 48)⟩,(R Z1505 u32 32),(R u48 Z2330 48),(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3517,(R u70 Z272 70),(R u70 Z272 70)⟩,Z985,Z1763,Z2583⟩,⟨⟨Z451,Z3917,Z451,Z451⟩,(R u71 Z1142 71),(R u70 Z1938 70),Z2770⟩,⟨⟨Z618,Z3994,Z618,Z618⟩,(R (R (R u27 Z1348 27) u59 59) u155 155),(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨(R u65 Z824 65),(R Z4085 u53 53),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1576,Z2354,Z3245⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3320,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z880,Z4119,Z880,Z880⟩,(R u1 Z1655 1),(R u48 Z2389 48)⟩,⟨⟨(R u71 Z308 71),Z3644,(R u71 Z308 71),(R u71 Z308 71)⟩,(R (R Z1028 u5 5) u53 53),Z1826,Z2639⟩,⟨⟨Z501,Z3939,Z501,Z501⟩,Z1196,(R u7 Z1978 7),Z2800⟩,⟨⟨(R u70 Z668 70),Z4016,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u96 Z1420 96),(R (R (R Z2195 u44 44) u59 59) u171 171),Z2911⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3385,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z911,Z4137,Z911,Z911⟩,Z1707,(R (R Z2433 u107 107) u112 112)⟩,⟨⟨Z368,Z3810,Z368,Z368⟩,Z1057,Z1849,Z2687⟩,⟨⟨Z557,(R Z3960 u107 107),Z557,Z557⟩,Z1269,(R u48 Z2019 48),(R Z2832 u53 53)⟩,⟨⟨(R u71 Z714 71),Z4037,(R u71 Z714 71),(R u71 Z714 71)⟩,(R (R (R Z1479 u89 89) u94 94) u125 125),(R (R Z2301 u61 61) u173 173),Z3095⟩⟩,⟨⟨⟨Z163,Z3470,Z163,Z163⟩,⟨(R Z972 u148 148),(R Z4160 u53 53),(R Z972 u148 148),(R Z972 u148 148)⟩,Z1742,(R Z2511 u53 53)⟩,⟨⟨Z425,Z3901,Z425,Z425⟩,(R Z1105 u94 94),(R Z1901 u69 69),Z2742⟩,⟨⟨Z586,Z3978,Z586,Z586⟩,(R (R (R Z1320 u89 89) u94 94) u122 122),(R u57 Z2072 57),Z2854⟩,⟨⟨(R u96 Z768 96),Z4057,(R u96 Z768 96),(R u96 Z768 96)⟩,(R u27 Z1547 27),Z2334,(R (R Z3210 u94 94) u122 122)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3545,(R u70 Z276 70),(R u70 Z276 70)⟩,Z989,Z1773,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z459,Z3921,Z459,Z459⟩,(R u71 Z1150 71),(R u70 Z1946 70),Z2780⟩,⟨⟨(R Z627 u69 69),Z3998,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u27 Z1379 27),Z2154,Z2890⟩,⟨⟨Z847,Z4089,Z847,Z847⟩,(R u96 Z1621 96),Z2363,(R u123 Z3255 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3328,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z889,(R Z4123 u107 107),Z889,Z889⟩,(R u65 Z1670 65),Z2394⟩,⟨⟨(R u71 Z312 71),Z3663,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1035,Z1831,Z2675⟩,⟨⟨Z527,Z3944,Z527,Z527⟩,(R u96 Z1204 96),(R u71 Z1994 71),Z2804⟩,⟨⟨(R Z682 u94 94),(R Z4022 u107 107),(R Z682 u94 94),(R Z682 u94 94)⟩,Z1429,Z2269,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩⟩,⟨⟨⟨Z88,Z3412,Z88,Z88⟩,⟨Z925,(R Z4148 u53 53),Z925,Z925⟩,Z1718,(R u48 Z2450 48)⟩,⟨⟨(R u1 Z377 1),Z3820,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u6 Z1069 6),(R (R Z1875 u5 5) u53 53),Z2691⟩,⟨⟨Z565,Z3966,Z565,Z565⟩,Z1280,(R u48 Z2028 48),Z2836⟩,⟨⟨(R u71 Z723 71),Z4042,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1488,Z2311,Z3158⟩⟩,⟨⟨⟨Z189,Z3475,Z189,Z189⟩,⟨(R (R Z977 u52 52) u148 148),Z4164,(R (R Z977 u52 52) u148 148),(R (R Z977 u52 52) u148 148)⟩,Z1746,Z2551⟩,⟨⟨Z434,Z3905,Z434,Z434⟩,(R u7 Z1120 7),(R u6 Z1915 6),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R Z602 u5 5),Z3982,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u27 Z1333 27),(R u57 Z2080 57),Z2858⟩,⟨⟨Z792,Z4061,Z792,Z792⟩,(R u27 Z1553 27),Z2339,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3601,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z993,(R Z1794 u107 107),Z2606⟩,⟨⟨Z468,Z3927,Z468,Z468⟩,(R u71 Z1156 71),(R u70 Z1951 70),Z2784⟩,⟨⟨(R u6 Z635 6),Z4004,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1389,(R (R Z2164 u105 105) u122 122),Z2896⟩,⟨⟨Z854,Z4106,Z854,Z854⟩,(R u96 (R Z1634 u94 94) 96),(R Z2376 u112 112),Z3292⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3372,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z896,(R Z4128 u107 107),Z896,Z896⟩,Z1693,Z2399⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3690,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1043,Z1837,Z2679⟩,⟨⟨Z538,Z3948,Z538,Z538⟩,(R u57 Z1223 57),(R u71 Z2002 71),Z2812⟩,⟨⟨(R u7 Z694 7),(R Z4027 u53 53),(R u7 Z694 7),(R u7 Z694 7)⟩,(R (R Z1450 u61 61) u157 157),(R (R Z2274 u107 107) u112 112),(R u123 (R (R Z3050 u91 91) u107 107) 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3422,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z945 u91 91),Z4152,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1724,(R (R (R u48 Z2459 48) u64 64) u176 176)⟩,⟨⟨(R u1 Z386 1),Z3825,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u6 Z1076 6),Z1883,Z2695⟩,⟨⟨Z572,(R Z3970 u53 53),Z572,Z572⟩,(R (R Z1292 u58 58) u154 154),Z2043,Z2840⟩,⟨⟨(R u71 Z730 71),Z4046,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1500,(R Z2326 u125 125),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3495,(R u6 Z262 6),(R u6 Z262 6)⟩,Z981,Z1752,(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨⟨Z443,Z3911,Z443,Z443⟩,(R u7 Z1129 7),(R u6 Z1923 6),Z2765⟩,⟨⟨Z610,Z3988,Z610,Z610⟩,(R (R (R u27 Z1344 27) u59 59) u155 155),Z2122,Z2869⟩,⟨⟨(R u1 Z804 1),(R Z4080 u107 107),(R u1 Z804 1),(R u1 Z804 1)⟩,(R u96 Z1564 96),(R u48 Z2343 48),(R (R (R Z3237 u59 59) u61 61) u191 191)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3610,(R u7 Z294 7),(R u7 Z294 7)⟩,Z999,Z1799,(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨(R u27 Z477 27),Z3931,(R u27 Z477 27),(R u27 Z477 27)⟩,Z1176,(R u7 Z1965 7),Z2788⟩,⟨⟨(R u6 Z644 6),Z4008,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u96 Z1412 96),(R Z2169 u122 122),Z2902⟩,⟨⟨Z863,Z4110,Z863,Z863⟩,(R u96 Z1638 96),(R Z2381 u112 112),Z3301⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3317,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z875,Z4116,Z875,Z875⟩,(R u1 Z1649 1),(R u48 Z2386 48)⟩,⟨⟨(R u71 Z301 71),Z3635,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1004,(R (R (R Z1823 u44 44) u52 52) u164 164),Z2630⟩,⟨⟨(R u27 Z490 27),Z3936,(R u27 Z490 27),(R u27 Z490 27)⟩,(R u96 Z1191 96),(R u7 Z1974 7),Z2794⟩,⟨⟨(R u6 Z653 6),Z4013,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1417,(R (R (R Z2191 u44 44) u59 59) u171 171),Z2908⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3380,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u27 Z903 27),Z4134,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1701,(R (R Z2429 u107 107) u112 112)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3756,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1054 u69 69),Z1846,Z2684⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3957,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,(R u57 (R u27 Z1232 27) 57),(R u48 Z2013 48),Z2824⟩,⟨⟨(R u7 Z703 7),Z4032,(R u7 Z703 7),(R u7 Z703 7)⟩,(R (R (R Z1476 u89 89) u94 94) u125 125),(R Z2298 u173 173),(R u123 Z3086 123)⟩⟩,⟨⟨⟨Z141,Z3445,Z141,Z141⟩,⟨Z952,Z4157,Z952,Z952⟩,Z1733,(R u57 Z2497 57)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3897,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u70 Z1095 70),Z1892,Z2729⟩,⟨⟨Z578,Z3975,Z578,Z578⟩,(R (R (R Z1317 u89 89) u94 94) u122 122),(R Z2063 u112 112),Z2846⟩,⟨⟨(R u48 Z746 48),(R Z4053 u107 107),(R u48 Z746 48),(R u48 Z746 48)⟩,Z1534,(R u48 Z2331 48),(R (R (R Z3206 u94 94) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3519,(R u70 Z273 70),(R u70 Z273 70)⟩,Z986,Z1768,Z2586⟩,⟨⟨Z453,Z3918,Z453,Z453⟩,(R u71 Z1144 71),(R u70 Z1940 70),Z2771⟩,⟨⟨Z619,(R Z3995 u107 107),Z619,Z619⟩,Z1375,(R (R (R Z2140 u44 44) u58 58) u170 170),Z2886⟩,⟨⟨(R u65 Z830 65),Z4086,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1586 u91 91),Z2360,Z3246⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3321,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z882,Z4120,Z882,Z882⟩,(R u1 Z1656 1),(R u48 Z2390 48)⟩,⟨⟨(R u71 Z309 71),Z3645,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1031,Z1827,(R u123 Z2640 123)⟩,⟨⟨(R (R Z524 u91 91) u107 107),Z3940,(R (R Z524 u91 91) u107 107),(R (R Z524 u91 91) u107 107)⟩,(R u96 Z1198 96),(R u71 Z1988 71),Z2801⟩,⟨⟨(R u70 Z670 70),Z4018,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1421,Z2263,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3386,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u27 Z913 27),Z4138,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1710,(R u48 Z2437 48)⟩,⟨⟨(R u1 Z370 1),Z3816,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u6 Z1063 6),Z1850,Z2688⟩,⟨⟨Z562,Z3961,Z562,Z562⟩,Z1274,(R u48 Z2022 48),Z2833⟩,⟨⟨(R u71 Z717 71),(R Z4038 u107 107),(R u71 Z717 71),(R u71 Z717 71)⟩,(R (R Z1480 u89 89) u125 125),(R (R Z2302 u61 61) u173 173),Z3096⟩⟩,⟨⟨⟨Z164,Z3471,Z164,Z164⟩,⟨(R (R Z973 u52 52) u148 148),(R Z4161 u53 53),(R (R Z973 u52 52) u148 148),(R (R Z973 u52 52) u148 148)⟩,Z1743,Z2541⟩,⟨⟨Z427,Z3902,Z427,Z427⟩,Z1110,(R Z1902 u69 69),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z590,Z3979,Z590,Z590⟩,(R (R Z1321 u94 94) u122 122),(R u57 Z2074 57),Z2855⟩,⟨⟨(R u96 Z771 96),(R Z4058 u53 53),(R u96 Z771 96),(R u96 Z771 96)⟩,Z1549,Z2335,Z3211⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3546,(R u70 Z277 70),(R u70 Z277 70)⟩,Z990,Z1775,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z460,Z3922,Z460,Z460⟩,(R u71 Z1152 71),(R u70 Z1947 70),Z2781⟩,⟨⟨(R Z628 u69 69),Z4001,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u27 Z1383 27),Z2156,Z2892⟩,⟨⟨Z849,Z4102,Z849,Z849⟩,(R u96 Z1622 96),Z2365,(R u123 Z3256 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3351,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z892,(R Z4125 u107 107),Z892,Z892⟩,(R u65 Z1673 65),Z2395⟩,⟨⟨(R u71 Z313 71),Z3665,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1037,Z1832,Z2676⟩,⟨⟨Z528,Z3945,Z528,Z528⟩,(R u96 Z1207 96),(R u71 Z1997 71),Z2805⟩,⟨⟨Z686,Z4023,Z686,Z686⟩,Z1430,(R (R Z2270 u107 107) u112 112),(R u123 (R u121 Z3026 121) 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3413,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z928,Z4149,Z928,Z928⟩,Z1720,(R (R (R u48 (R Z2456 u44 44) 48) u64 64) u176 176)⟩,⟨⟨(R u1 Z379 1),Z3821,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u6 Z1071 6),Z1879,Z2692⟩,⟨⟨Z566,Z3967,Z566,Z566⟩,Z1281,Z2034,Z2837⟩,⟨⟨(R u71 Z726 71),(R Z4043 u53 53),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1490,Z2317,Z3178⟩⟩,⟨⟨⟨Z190,Z3488,Z190,Z190⟩,⟨Z978,Z4165,Z978,Z978⟩,Z1748,Z2560⟩,⟨⟨Z437,Z3906,Z437,Z437⟩,(R u7 Z1124 7),(R u6 Z1918 6),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R Z604 u5 5),Z3983,(R Z604 u5 5),(R Z604 u5 5)⟩,(R u27 Z1334 27),(R u57 Z2081 57),Z2859⟩,⟨⟨(R u1 Z795 1),Z4062,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1558 u32 32),(R u48 Z2340 48),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3602,(R u7 Z287 7),(R u7 Z287 7)⟩,Z995,(R Z1796 u107 107),Z2610⟩,⟨⟨Z469,Z3928,Z469,Z469⟩,Z1158,Z1952,Z2785⟩,⟨⟨(R u6 Z638 6),(R Z4005 u53 53),(R u6 Z638 6),(R u6 Z638 6)⟩,Z1390,(R (R Z2166 u105 105) u122 122),Z2898⟩,⟨⟨Z856,Z4107,Z856,Z856⟩,(R u96 (R Z1635 u94 94) 96),(R Z2377 u112 112),(R u96 Z3294 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3373,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z897,(R Z4129 u107 107),Z897,Z897⟩,Z1695,Z2401⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3696,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1045,Z1839,Z2680⟩,⟨⟨Z539,Z3951,Z539,Z539⟩,(R u57 Z1225 57),(R u71 Z2003 71),Z2813⟩,⟨⟨(R u7 Z695 7),Z4028,(R u7 Z695 7),(R u7 Z695 7)⟩,(R (R Z1451 u61 61) u157 157),Z2276,Z3052⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3424,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z948 u91 91),(R Z4153 u53 53),(R Z948 u91 91),(R Z948 u91 91)⟩,Z1725,(R (R (R u48 (R Z2460 u44 44) 48) u64 64) u176 176)⟩,⟨⟨(R Z391 u137 137),Z3854,(R Z391 u137 137),(R Z391 u137 137)⟩,(R u6 Z1077 6),Z1884,Z2696⟩,⟨⟨Z574,Z3971,Z574,Z574⟩,(R (R Z1293 u58 58) u154 154),Z2049,Z2841⟩,⟨⟨(R u71 Z732 71),Z4047,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1502 u32 32),(R (R Z2327 u105 105) u125 125),(R (R (R Z3183 u58 58) u61 61) u190 190)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3500,(R u6 Z263 6),(R u6 Z263 6)⟩,Z982,Z1754,(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨Z446,Z3912,Z446,Z446⟩,(R u7 Z1130 7),(R u6 Z1924 6),Z2766⟩,⟨⟨Z612,Z3991,Z612,Z612⟩,(R (R (R u27 Z1345 27) u59 59) u155 155),Z2124,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨(R u1 Z811 1),Z4081,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u96 Z1569 96),(R u48 Z2345 48),(R u123 Z3242 123)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3611,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1000,Z1800,(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨Z478,Z3932,Z478,Z478⟩,(R Z1184 u32 32),(R u7 Z1967 7),Z2790⟩,⟨⟨(R u6 Z647 6),Z4009,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u96 Z1413 96),Z2181,Z2903⟩,⟨⟨Z866,Z4111,Z866,Z866⟩,(R u96 (R Z1639 u94 94) 96),Z2382,(R u96 Z3303 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3318,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z876,Z4117,Z876,Z876⟩,(R u1 Z1650 1),(R u48 Z2387 48)⟩,⟨⟨(R u71 Z302 71),Z3641,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1009,(R (R (R Z1824 u44 44) u52 52) u164 164),(R u123 Z2637 123)⟩,⟨⟨(R u27 Z493 27),Z3937,(R u27 Z493 27),(R u27 Z493 27)⟩,Z1193,(R u7 Z1976 7),Z2796⟩,⟨⟨(R u70 Z661 70),Z4014,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u96 Z1418 96),(R (R (R Z2193 u44 44) u59 59) u171 171),Z2909⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3382,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z905,(R Z4135 u53 53),Z905,Z905⟩,Z1704,(R (R Z2430 u107 107) u112 112)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3767,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R Z1055 u69 69),Z1847,Z2685⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3958,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,(R u57 Z1234 57),(R u48 Z2016 48),(R Z2829 u53 53)⟩,⟨⟨(R u7 Z704 7),Z4034,(R u7 Z704 7),(R u7 Z704 7)⟩,(R (R (R Z1477 u89 89) u94 94) u125 125),(R (R Z2299 u61 61) u173 173),(R u123 Z3087 123)⟩⟩,⟨⟨⟨Z161,Z3446,Z161,Z161⟩,⟨Z957,(R Z4158 u53 53),Z957,Z957⟩,Z1736,(R u57 Z2502 57)⟩,⟨⟨Z421,Z3898,Z421,Z421⟩,(R u70 Z1099 70),Z1895,Z2730⟩,⟨⟨Z579,Z3976,Z579,Z579⟩,(R (R (R Z1318 u89 89) u94 94) u122 122),(R u57 Z2067 57),Z2847⟩,⟨⟨(R u48 Z752 48),Z4054,(R u48 Z752 48),(R u48 Z752 48)⟩,(R u27 Z1545 27),(R u48 Z2332 48),(R (R (R Z3207 u94 94) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3521,(R u70 Z274 70),(R u70 Z274 70)⟩,Z987,Z1769,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z454,(R Z3919 u107 107),Z454,Z454⟩,(R u71 Z1146 71),(R u70 Z1941 70),(R Z2776 u53 53)⟩,⟨⟨Z622,(R Z3996 u107 107),Z622,Z622⟩,(R u27 Z1377 27),(R (R (R Z2141 u44 44) u58 58) u170 170),Z2887⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4087,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u96 Z1618 96),Z2361,Z3247⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3323,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z884,Z4121,Z884,Z884⟩,(R u1 Z1658 1),(R u48 Z2392 48)⟩,⟨⟨(R u71 Z310 71),Z3651,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1032,Z1828,(R Z2643 u113 113)⟩,⟨⟨(R (R Z525 u91 91) u107 107),Z3941,(R (R Z525 u91 91) u107 107),(R (R Z525 u91 91) u107 107)⟩,(R u96 Z1200 96),(R u71 Z1991 71),Z2802⟩,⟨⟨(R u70 Z674 70),Z4020,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1425 u91 91),Z2264,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3388,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u27 Z916 27),Z4139,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1715,(R u48 Z2439 48)⟩,⟨⟨(R u1 Z373 1),Z3817,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u6 Z1065 6),Z1851,Z2689⟩,⟨⟨Z563,Z3962,Z563,Z563⟩,Z1275,Z2023,Z2834⟩,⟨⟨(R u71 Z720 71),Z4039,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1486,Z2304,Z3098⟩⟩,⟨⟨⟨Z187,Z3472,Z187,Z187⟩,⟨(R (R Z975 u52 52) u148 148),Z4162,(R (R Z975 u52 52) u148 148),(R (R Z975 u52 52) u148 148)⟩,Z1744,Z2547⟩,⟨⟨Z431,Z3903,Z431,Z431⟩,(R u7 Z1116 7),Z1905,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z599,Z3980,Z599,Z599⟩,(R u27 Z1327 27),(R u57 Z2076 57),Z2856⟩,⟨⟨(R u96 Z777 96),Z4059,(R u96 Z777 96),(R u96 Z777 96)⟩,Z1550,Z2336,Z3231⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3550,(R u70 Z278 70),(R u70 Z278 70)⟩,Z991,Z1778,(R Z2593 u122 122)⟩,⟨⟨Z463,Z3925,Z463,Z463⟩,(R u71 Z1153 71),(R u70 Z1949 70),Z2782⟩,⟨⟨(R Z630 u69 69),Z4002,(R Z630 u69 69),(R Z630 u69 69)⟩,(R u27 Z1384 27),Z2158,Z2893⟩,⟨⟨Z850,(R Z4103 u107 107),Z850,Z850⟩,(R u96 Z1623 96),Z2372,Z3257⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3352,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z894,(R Z4126 u107 107),Z894,Z894⟩,(R u65 Z1679 65),Z2396⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3670,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1039,Z1833,Z2677⟩,⟨⟨Z529,Z3946,Z529,Z529⟩,Z1212,(R u71 Z1999 71),Z2806⟩,⟨⟨(R u7 Z688 7),Z4025,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1431,(R (R Z2271 u107 107) u112 112),(R u123 (R u121 Z3027 121) 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3415,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z931,Z4150,Z931,Z931⟩,Z1721,(R (R u48 (R Z2457 u44 44) 48) u176 176)⟩,⟨⟨(R u1 Z382 1),Z3823,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u6 Z1073 6),Z1880,Z2693⟩,⟨⟨Z568,Z3968,Z568,Z568⟩,Z1286,Z2038,Z2838⟩,⟨⟨(R u71 Z727 71),Z4044,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1491,(R (R Z2323 u105 105) u125 125),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3489,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z979,Z4166,Z979,Z979⟩,Z1749,(R (R (R Z2562 u52 52) u58 58) u178 178)⟩,⟨⟨Z440,Z3907,Z440,Z440⟩,(R u7 Z1126 7),(R u6 Z1920 6),Z2753⟩,⟨⟨Z607,Z3984,Z607,Z607⟩,(R u27 Z1336 27),(R u57 Z2083 57),Z2862⟩,⟨⟨(R u1 Z798 1),Z4078,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u96 Z1562 96),(R u48 Z2341 48),(R (R (R Z3235 u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3603,(R u7 Z292 7),(R u7 Z292 7)⟩,Z996,(R Z1797 u107 107),Z2613⟩,⟨⟨Z472,(R Z3929 u53 53),Z472,Z472⟩,Z1163,Z1958,Z2786⟩,⟨⟨(R u6 Z641 6),(R Z4006 u53 53),(R u6 Z641 6),(R u6 Z641 6)⟩,Z1391,(R (R Z2167 u105 105) u122 122),Z2899⟩,⟨⟨Z858,(R Z4108 u53 53),Z858,Z858⟩,(R u96 (R Z1636 u94 94) 96),(R Z2378 u112 112),(R u96 Z3297 96)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3375,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z898,(R Z4130 u107 107),Z898,Z898⟩,Z1696,Z2408⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3742,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1048,Z1840,Z2681⟩,⟨⟨Z544,Z3952,Z544,Z544⟩,(R u57 Z1226 57),(R u71 Z2004 71),Z2814⟩,⟨⟨(R u7 Z697 7),Z4029,(R u7 Z697 7),(R u7 Z697 7)⟩,(R (R Z1453 u61 61) u157 157),Z2277,(R u123 Z3083 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3425,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z949 u91 91),Z4154,(R Z949 u91 91),(R Z949 u91 91)⟩,Z1727,(R (R (R u48 (R Z2461 u44 44) 48) u64 64) u176 176)⟩,⟨⟨(R u65 Z396 65),Z3866,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u70 Z1086 70),Z1886,Z2697⟩,⟨⟨Z575,Z3972,Z575,Z575⟩,(R (R Z1294 u58 58) u154 154),(R Z2059 u112 112),Z2843⟩,⟨⟨Z735,Z4049,Z735,Z735⟩,(R Z1503 u32 32),(R (R Z2328 u105 105) u125 125),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3501,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z983,Z1757,Z2579⟩,⟨⟨Z448,Z3915,Z448,Z448⟩,(R Z1132 u151 151),(R u6 Z1925 6),Z2767⟩,⟨⟨Z613,Z3992,Z613,Z613⟩,(R (R (R u27 Z1346 27) u59 59) u155 155),Z2126,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨(R Z814 u145 145),Z4083,(R Z814 u145 145),(R Z814 u145 145)⟩,(R u96 Z1570 96),Z2346,(R u123 Z3243 123)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3613,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1001,Z1806,(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨(R u27 Z480 27),Z3933,(R u27 Z480 27),(R u27 Z480 27)⟩,(R Z1187 u32 32),(R u7 Z1968 7),Z2791⟩,⟨⟨(R u6 Z648 6),Z4010,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u96 Z1414 96),Z2183,Z2904⟩,⟨⟨Z868,Z4112,Z868,Z868⟩,Z1640,(R u48 Z2383 48),(R u96 Z3305 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471401 ok2471401)
