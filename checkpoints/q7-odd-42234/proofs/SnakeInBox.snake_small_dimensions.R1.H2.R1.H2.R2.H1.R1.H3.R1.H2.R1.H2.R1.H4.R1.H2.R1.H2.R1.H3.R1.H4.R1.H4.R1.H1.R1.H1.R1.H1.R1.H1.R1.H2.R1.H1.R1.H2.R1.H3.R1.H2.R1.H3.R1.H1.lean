import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def s2474028 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3195157) (lf 548869) (lf 548869)) (node (lf 1026915284114751620) (lf 15302008932) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 141300197744825) (lf 141302345490653)) (node (node (lf 1695889) (lf 3375425) (lf 1695889) (lf 1695889)) (node (lf 15906218149) (lf 123158187999296) (lf 15906218149) (lf 15906218149)) (lf 1663051) (lf 61030211084363)) (node (node (lf 10671546515) (lf 3441003) (lf 10671546515) (lf 10671546515)) (lf 101716973625493) (lf 62128917192777) (lf 7449960527)) (node (node (lf 4228112411) (lf 14630469637) (lf 4228112411) (lf 4228112411)) (lf 33539064504349) (lf 14967070923) (lf 208915598770236))) (node (node (node (lf 873787397950718084) (lf 3457315) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 26940786663461) (lf 116558433779736) (lf 26940786663461) (lf 26940786663461)) (lf 5033730115) (lf 6778806339)) (node (node (lf 1712273) (lf 3424585) (lf 1712273) (lf 1712273)) (node (lf 12819243183) (lf 119860995244116) (lf 12819243183) (lf 12819243183)) (lf 5167996997) (lf 68727060930667)) (node (node (lf 828750302635278484) (lf 3391859) (lf 828750302635278484) (lf 828750302635278484)) (lf 4362543157) (lf 5704933397) (lf 62129856946257)) (node (node (lf 1318945) (lf 1187847) (lf 1318945) (lf 1318945)) (lf 103916399665325) (lf 68725718556701) (lf 210014103650366))) (node (node (node (lf 1368199) (lf 3244331) (lf 1368199) (lf 1368199)) (node (lf 10994736874783114616866) (lf 15301640232) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 55530505183301) (lf 130307766132933)) (node (node (lf 15944596496403) (lf 3342675) (lf 15944596496403) (lf 15944596496403)) (node (lf 62126769446957) (lf 126458870415456) (lf 62126769446957) (lf 62126769446957)) (lf 14832738501) (lf 110016824881924623630434348)) (node (node (lf 102815008776339) (lf 3391869) (lf 102815008776339) (lf 102815008776339)) (lf 35737953443865) (lf 14899789974) (lf 141303419347153)) (node (node (lf 7084274890716363292816) (lf 14630838362) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 1564735) (lf 139103053717661) (lf 1157561459784024256))) (node (node (node (lf 1286277) (lf 3359031) (lf 1286277) (lf 1286277)) (node (lf 4094009387) (lf 136351522422836) (lf 4094009387) (lf 4094009387)) (lf 56629748359235) (lf 131407277777063)) (node (node (lf 117110136283283) (lf 3375457) (lf 117110136283283) (lf 117110136283283)) (node (lf 3557187603) (lf 138554169589866) (lf 3557187603) (lf 3557187603)) (lf 14027448523) (lf 9298240007368016167116)) (node (node (lf 10805813403) (lf 1089553) (lf 10805813403) (lf 10805813403)) (lf 33539064422427) (lf 52233044189267) (lf 141303956185273)) (node (node (lf 1351717) (lf 1187880) (lf 1351717) (lf 1351717)) (lf 105565935583406) (lf 123710025195679) (lf 3227913)))) (node (node (node (node (lf 548883) (lf 3162391) (lf 548883) (lf 548883)) (node (lf 2751782947) (lf 15704662122) (lf 2751782947) (lf 2751782947)) (lf 106115557105825) (lf 141302345490593)) (node (node (lf 1433759) (lf 3522881) (lf 1433759) (lf 1433759)) (node (lf 3288719403) (lf 131954281152576) (lf 3288719403) (lf 3288719403)) (lf 58829979639883) (lf 59930564976683)) (node (node (lf 1677910037) (lf 3342701) (lf 1677910037) (lf 1677910037)) (lf 101167217803412) (lf 132506252353741) (lf 110620845065368920025317422)) (node (node (lf 6375858207) (lf 15301640197) (lf 6375858207) (lf 6375858207)) (lf 35738221977645) (lf 53332555817037) (lf 17249050861))) (node (node (node (lf 303109) (lf 3309861) (lf 303109) (lf 303109)) (node (lf 26940786647049) (lf 126454038577176) (lf 26940786647049) (lf 26940786647049)) (lf 5570650179) (lf 6913024035)) (node (node (lf 3422724115) (lf 3195211) (lf 3422724115) (lf 3422724115)) (node (lf 16040452267) (lf 128657088397396) (lf 16040452267) (lf 16040452267)) (lf 7315529805) (lf 59930565189709)) (node (node (lf 1269787) (lf 3539315) (lf 1269787) (lf 1269787)) (lf 4362543145) (lf 6241820741) (lf 13577312605488510795824)) (node (node (lf 35736342732825) (lf 327687) (lf 35736342732825) (lf 35736342732825)) (lf 139100906021021) (lf 123709890977997) (lf 141304224751809))) (node (node (node (lf 684626317392527492) (lf 3522861) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 102815948431523) (lf 16643981352) (lf 102815948431523) (lf 102815948431523)) (lf 97926681079912863791333380) (lf 129757943210180)) (node (node (lf 46732801122323) (lf 3473749) (lf 46732801122323) (lf 46732801122323)) (node (lf 91882494649641645491191824) (lf 138553498501216) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 1695823) (lf 132507057873101)) (node (node (lf 1286173) (lf 3506557) (lf 1286173) (lf 1286173)) (lf 136902151184565) (lf 14899789974) (lf 9445818464107210014928)) (node (node (lf 2617548835) (lf 15436144742) (lf 2617548835) (lf 2617548835)) (lf 4362592303) (lf 9298167940976811278492) (lf 3219847))) (node (node (node (lf 918828892453732484) (lf 3522871) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 7315267629) (lf 116560715481146) (lf 7315267629) (lf 7315267629)) (lf 15503843527) (lf 127558852591782)) (node (node (lf 117110136348821) (lf 3391845) (lf 117110136348821) (lf 117110136348821)) (lf 3959840803) (lf 13893198023) (lf 9298226494919463764140)) (node (node (lf 10805813397) (lf 327685) (lf 10805813397) (lf 10805813397)) (lf 11584834534455803985946) (lf 51133398278171) (lf 16712007864)) (node (node (lf 29140078370853) (lf 12483436602) (lf 29140078370853) (lf 29140078370853)) (lf 1581121) (lf 14967070879) (lf 3260685)))) (node (node (node (node (lf 1335429) (lf 3162395) (lf 1335429) (lf 1335429)) (node (lf 6912548903) (lf 16644186232) (lf 6912548903) (lf 6912548903)) (lf 7121298999747529801888) (lf 1153045214564942032)) (node (node (lf 1187857) (lf 3195205) (lf 1187857) (lf 1187857)) (node (lf 3154468903) (lf 14630469704) (lf 3154468903) (lf 3154468903)) (lf 120410416455883) (lf 13355938164705535475786)) (node (node (lf 2214797333) (lf 3342703) (lf 2214797333) (lf 2214797333)) (lf 3422871575) (lf 6107603027) (lf 132507192058063)) (node (node (lf 14966595743) (lf 15704342533) (lf 14966595743) (lf 14966595743)) (lf 68723839311901) (lf 68725718605909) (lf 16980484285))) (node (node (node (lf 1351813) (lf 3375401) (lf 1351813) (lf 1351813)) (node (lf 10920724715757726105608) (lf 138548666662936) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 13624713411) (lf 59930162520133)) (node (node (lf 3422773267) (lf 3359055) (lf 3422773267) (lf 3422773267)) (node (lf 8781505959783715651750) (lf 123159932829786) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 100344827939109294114947140) (lf 68727060930661)) (node (node (lf 50031738707987) (lf 3424633) (lf 50031738707987) (lf 50031738707987)) (lf 8120639529) (lf 121510330671253) (lf 141303419363565)) (node (node (lf 87046200935750735069642768) (lf 12482723847) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 139101174472877) (lf 139103053766869) (lf 141303956250849))) (node (node (node (lf 630801) (lf 3309873) (lf 630801) (lf 630801)) (node (lf 129205167022243) (lf 12080185396) (lf 129205167022243) (lf 129205167022243)) (lf 125908377247941) (lf 1892455)) (node (node (lf 83417800140907063963435012) (lf 3440987) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 132504104607917) (lf 136354743648356) (lf 132504104607917) (lf 132504104607917)) (lf 7449747535) (lf 130307900350637)) (node (node (lf 6241361947) (lf 3408255) (lf 6241361947) (lf 6241361947)) (lf 136352328261812) (lf 8120868937) (lf 9445818464106941382832)) (node (node (lf 3422871587) (lf 16107233392) (lf 3422871587) (lf 3422871587)) (lf 4362592287) (lf 6510338139) (lf 3326211))) (node (node (node (lf 253959) (lf 3506491) (lf 253959) (lf 253959)) (node (lf 90673421238059478307651620) (lf 126456320278586) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 40136939708425) (lf 136905372803303)) (node (node (lf 1237015) (lf 3539301) (lf 1237015) (lf 1237015)) (lf 29140480991253) (lf 16040714439) (lf 62129856929871)) (node (node (lf 14832345237) (lf 12482723845) (lf 14832345237) (lf 14832345237)) (lf 12550758555) (lf 50033349713947) (lf 2072763)) (node (node (lf 88253503491431971867082756) (lf 1187912) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 11806208975238779568176) (lf 53332690051153) (lf 3211535)))) (node (node (node (node (lf 1597575) (lf 3490077) (lf 1597575) (lf 1597575)) (node (lf 127005338427555) (lf 98966247473176) (lf 127005338427555) (lf 127005338427555)) (lf 9445602264933327044768) (lf 1153045214564843680)) (node (node (lf 663569) (lf 3211591) (lf 663569) (lf 663569)) (node (lf 7449468967) (lf 15704342600) (lf 7449468967) (lf 7449468967)) (lf 1053962173398221003) (lf 13355938164155175485482)) (node (node (lf 101715631349911) (lf 3457393) (lf 101715631349911) (lf 101715631349911)) (lf 1396146674166186006) (lf 6107586579) (lf 1080995317913600174)) (node (node (lf 12819095703) (lf 16643981317) (lf 12819095703) (lf 12819095703)) (lf 95509714830349899919622172) (lf 68725987057749) (lf 25636487262))) (node (node (node (lf 319495) (lf 3506473) (lf 319495) (lf 319495)) (node (lf 58827831877675) (lf 589864) (lf 58827831877675) (lf 58827831877675)) (lf 55530236715075) (lf 1603340847750594596)) (node (node (lf 10403094675) (lf 3342673) (lf 10403094675) (lf 10403094675)) (node (lf 62125695688745) (lf 131956025983066) (lf 62125695688745) (lf 62125695688745)) (lf 15906480331) (lf 68727060930605)) (node (node (lf 102815008792731) (lf 3539321) (lf 102815008792731) (lf 102815008792731)) (lf 66524816023605) (lf 120960574849172) (lf 141303419363537)) (node (node (lf 106113677893785) (lf 1105992) (lf 106113677893785) (lf 106113677893785)) (lf 7084401006900703232156) (lf 123709890928797) (lf 1157563659344281824))) (node (node (node (lf 9887797121271134814212) (lf 3424565) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1053944579064422562) (lf 125356405981236) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 8412670172895966150788) (lf 1612345298024710182)) (node (node (lf 99516071190675) (lf 3277149) (lf 99516071190675) (lf 99516071190675)) (node (lf 1080969475564863632) (lf 136354877866086) (lf 1080969475564863632) (lf 1080969475564863632)) (lf 6375989319) (lf 139104396091597)) (node (node (lf 4093878293) (lf 3539327) (lf 4093878293) (lf 4093878293)) (lf 34638710399019) (lf 6510157849) (lf 679987)) (node (node (lf 11208532131) (lf 16912539772) (lf 11208532131) (lf 11208532131)) (lf 516143) (lf 6376087583) (lf 3482023))) (node (node (node (lf 647215) (lf 3244349) (lf 647215) (lf 647215)) (node (lf 11879686309) (lf 138550948364346) (lf 11879686309) (lf 11879686309)) (lf 44535120437257) (lf 136355080093924)) (node (node (lf 10256524826167014998022) (lf 3457383) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 11363464594523139899412) (lf 62127843434569) (lf 7584211023)) (node (node (lf 2214846487) (lf 589829) (lf 2214846487) (lf 2214846487)) (lf 35738222026797) (lf 12765561280206010400794) (lf 138554170359994)) (node (node (lf 125905692565667) (lf 14630920282) (lf 125905692565667) (lf 125905692565667)) (lf 106115691421881) (lf 6510321745) (lf 3326223))))) (node (node (node (node (node (lf 286727) (lf 3227925) (lf 286727) (lf 286727)) (node (lf 1026919682161262724) (lf 15435874321) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 106115691323553) (lf 123710025212065)) (node (node (lf 1302663) (lf 3408193) (lf 1302663) (lf 1302663)) (node (lf 15906349229) (lf 125357211287616) (lf 15906349229) (lf 15906349229)) (lf 50032947060803) (lf 61030211084331)) (node (node (lf 711652314142883974) (lf 3457387) (lf 711652314142883974) (lf 711652314142883974)) (lf 103915996881045) (lf 101553310987325458780586000) (lf 7449960495)) (node (node (lf 6375596059) (lf 14630821978) (lf 6375596059) (lf 6375596059)) (lf 68723570860085) (lf 999920078253801626) (lf 208915598639164))) (node (node (node (lf 1089541) (lf 3178789) (lf 1089541) (lf 1089541)) (node (lf 31338833174565) (lf 119856968712216) (lf 31338833174565) (lf 31338833174565)) (lf 5570601027) (lf 6778806307)) (node (node (lf 1204243) (lf 3457353) (lf 1204243) (lf 1204243)) (node (lf 16040468655) (lf 123159530176596) (lf 16040468655) (lf 16040468655)) (lf 6241755211) (lf 62129722712141)) (node (node (lf 828746454143238280) (lf 3424627) (lf 828746454143238280) (lf 828746454143238280)) (lf 3825639465) (lf 51132995625029) (lf 62129856946225)) (node (node (lf 35736342749213) (lf 1187975) (lf 35736342749213) (lf 35736342749213)) (lf 103916399665309) (lf 105180088500219139439820828) (lf 210014103650366))) (node (node (node (lf 1630343) (lf 3260715) (lf 1630343) (lf 1630343)) (node (lf 96218878664867) (lf 15435874344) (lf 96218878664867) (lf 96218878664867)) (lf 55531042054213) (lf 130307766132901)) (node (node (lf 29138736029715) (lf 3375445) (lf 29138736029715) (lf 29138736029715)) (node (lf 62126769446953) (lf 128657893703776) (lf 62126769446953) (lf 62126769446953)) (lf 15906480325) (lf 110016824881924623227781164)) (node (node (lf 837756402579759250) (lf 3416479) (lf 837756402579759250) (lf 837756402579759250)) (lf 66524816023593) (lf 1818774) (lf 132507057660081)) (node (node (lf 8264866511433774596240) (lf 15033171975) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 4362592315) (lf 9298167940976811344076) (lf 3162371))) (node (node (node (lf 1417373) (lf 3408183) (lf 1417373) (lf 1417373)) (node (lf 7315234859) (lf 138550545711156) (lf 7315234859) (lf 7315234859)) (lf 56630151028807) (lf 128108608413863)) (node (node (lf 99516339658901) (lf 3490145) (lf 99516339658901) (lf 99516339658901)) (node (lf 483379) (lf 136355548954736) (lf 483379) (lf 483379)) (lf 14027448519) (lf 9298240007368016167084)) (node (node (lf 10537361557) (lf 1187973) (lf 10537361557) (lf 10537361557)) (lf 32439015923739) (lf 52233044189259) (lf 17181909224)) (node (node (lf 29139809902627) (lf 12080021521) (lf 29139809902627) (lf 29139809902627)) (lf 105565935583390) (lf 15101321423) (lf 3178765)))) (node (node (node (node (lf 548899) (lf 3211543) (lf 548899) (lf 548899)) (node (lf 56627600613411) (lf 16107044881) (lf 56627600613411) (lf 56627600613411)) (lf 141300197728417) (lf 141302345474257)) (node (node (lf 1695903) (lf 3547567) (lf 1695903) (lf 1695903)) (node (lf 3288719399) (lf 136352327729216) (lf 3288719399) (lf 3288719399)) (lf 58829979607107) (lf 61030076801099)) (node (node (lf 18143619768329) (lf 3211631) (lf 18143619768329) (lf 18143619768329)) (lf 103366241058964) (lf 1008921229322190992) (lf 132507192090855)) (node (node (lf 10805829787) (lf 15301910628) (lf 10805829787) (lf 10805829787)) (lf 35738221977629) (lf 68725987057755) (lf 17249050845))) (node (node (node (lf 565253) (lf 3162407) (lf 565253) (lf 565253)) (node (lf 89462576903014139050622984) (lf 128653061865496) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 6644392003) (lf 7181459523)) (node (node (lf 5570207763) (lf 3293515) (lf 5570207763) (lf 5570207763)) (node (lf 12819226791) (lf 131955623329876) (lf 12819226791) (lf 12819226791)) (lf 6241755205) (lf 59930565189677)) (node (node (lf 50029725442067) (lf 3252619) (lf 50029725442067) (lf 50029725442067)) (lf 4362543129) (lf 6241820693) (lf 13577312605488510795824)) (node (node (lf 53330676293661) (lf 1105960) (lf 53330676293661) (lf 53330676293661)) (lf 106115557138605) (lf 139103322218715) (lf 141304224686305))) (node (node (node (lf 79174032212100) (lf 3178801) (lf 79174032212100) (lf 79174032212100)) (node (lf 129204227498147) (lf 16912449576) (lf 129204227498147) (lf 129204227498147)) (lf 117111747289283) (lf 129757943210148)) (node (node (lf 29139004497941) (lf 3490133) (lf 29139004497941) (lf 29139004497941)) (node (lf 91882494649641645356941328) (lf 126459138850916) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 5436465227) (lf 132507057873069)) (node (node (lf 2214830107) (lf 3539325) (lf 2214830107) (lf 2214830107)) (lf 136901614280857) (lf 6510256201) (lf 9445818464107210014896)) (node (node (lf 2885984291) (lf 15704342535) (lf 2885984291) (lf 2885984291)) (lf 4362592287) (lf 9298154428528259072156) (lf 3227907))) (node (node (node (lf 253969) (lf 3359035) (lf 253969) (lf 253969)) (node (lf 4094009381) (lf 119859250413626) (lf 4094009381) (lf 4094009381)) (lf 1035941177349128326) (lf 130857387475110)) (node (node (lf 6641530511650192507012) (lf 3424613) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3959840787) (lf 14966972619) (lf 1957999)) (node (node (lf 12684894365) (lf 1089576) (lf 12684894365) (lf 12684894365)) (lf 11584825526706189451290) (lf 51133398212635) (lf 140754200363192)) (node (node (lf 55528357437477) (lf 12885426193) (lf 55528357437477) (lf 55528357437477)) (lf 35738356260913) (lf 1008928926708908190) (lf 3293453)))) (node (node (node (node (lf 1597573) (lf 3195163) (lf 1597573) (lf 1597573)) (node (lf 6912532515) (lf 16912449553) (lf 6912532515) (lf 6912532515)) (lf 9445602264933595545776) (lf 1013431976714698912)) (node (node (lf 139273) (lf 3227973) (lf 139273) (lf 139273)) (node (lf 4228243499) (lf 15033172040) (lf 4228243499) (lf 4228243499)) (lf 129206375243971) (lf 13355938164705535475754)) (node (node (lf 3825410069) (lf 3375473) (lf 3825410069) (lf 3825410069)) (lf 4228177943) (lf 5704933443) (lf 132507192058031)) (node (node (lf 10671579287) (lf 15704563818) (lf 10671579287) (lf 10671579287)) (lf 68723570810925) (lf 51133398294557) (lf 16980353213))) (node (node (node (lf 1613957) (lf 3408169) (lf 1613957) (lf 1613957)) (node (lf 10920724719606218145800) (lf 12080021544) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 13624729795) (lf 59930162520101)) (node (node (lf 5570256915) (lf 3457359) (lf 5570256915) (lf 5570256915)) (node (lf 1450033) (lf 125358956118106) (lf 1450033) (lf 1450033)) (lf 14027432139) (lf 62129722662989)) (node (node (lf 10404224882845128286226) (lf 3449251) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 8120639513) (lf 14765695172) (lf 132507192107217)) (node (node (lf 106113677910169) (lf 12483354682) (lf 106113677910169) (lf 106113677910169)) (lf 139101174472861) (lf 121510733455517) (lf 141303956250817))) (node (node (node (lf 368669) (lf 3326257) (lf 368669) (lf 368669)) (node (lf 837765199746654370) (lf 116560312827956) (lf 837765199746654370) (lf 837765199746654370)) (lf 954875284410613892) (lf 61029808365607)) (node (node (lf 83418980732527781374738436) (lf 3490139) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 864788446912544912) (lf 138553766936676) (lf 864788446912544912) (lf 864788446912544912)) (lf 5302214727) (lf 139104396091621)) (node (node (lf 2214830101) (lf 3441023) (lf 2214830101) (lf 2214830101)) (lf 136351858458776) (lf 5704851481) (lf 9445818463007429755056)) (node (node (lf 6644097059) (lf 16643981319) (lf 6644097059) (lf 6644097059)) (lf 516155) (lf 6510338127) (lf 3350935))) (node (node (node (lf 647175) (lf 3522875) (lf 647175) (lf 647175)) (node (lf 11611234469) (lf 128655343566906) (lf 11611234469) (lf 11611234469)) (lf 5436416071) (lf 136905372803301)) (node (node (lf 1677910035) (lf 3359079) (lf 1677910035) (lf 1677910035)) (lf 11363464596172608782372) (lf 16040845519) (lf 62129856929839)) (node (node (lf 14832607389) (lf 12483338298) (lf 14832607389) (lf 14832607389)) (lf 855787295844155546) (lf 12765570287955625001034) (lf 1925339)) (node (node (lf 88255274378863047984037892) (lf 14227767313) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 11806208975238779568160) (lf 53332690051105) (lf 3244303)))) (node (node (node (node (lf 1335443) (lf 3178785) (lf 1335443) (lf 1335443)) (node (lf 95668720124038) (lf 102264782405656) (lf 95668720124038) (lf 95668720124038)) (lf 9445602263833815416992) (lf 1153045214430625952)) (node (node (lf 1187977) (lf 3227975) (lf 1187977) (lf 1187977)) (node (lf 7449600047) (lf 16107044936) (lf 7449600047) (lf 7449600047)) (lf 1053962173263995074) (lf 1071986469458493610)) (node (node (lf 101715631349909) (lf 3482023) (lf 101715631349909) (lf 101715631349909)) (lf 1396149973103722518) (lf 12470404363979179180050) (lf 1080995317645164718)) (node (node (lf 14966579351) (lf 16644087928) (lf 14966579351) (lf 14966579351)) (lf 106115557187765) (lf 68725987057741) (lf 25636487230))) (node (node (node (lf 581639) (lf 3522857) (lf 581639) (lf 581639)) (node (lf 58827831894059) (lf 14227767336) (lf 58827831894059) (lf 58827831894059)) (lf 55530505150531) (lf 1603336999258325028)) (node (node (lf 10403111059) (lf 3162451) (lf 10403111059) (lf 10403111059)) (node (lf 62126769446959) (lf 136354072559706) (lf 62126769446959) (lf 62126769446959)) (lf 14027432133) (lf 68726792429645)) (node (node (lf 120407194837147) (lf 3187075) (lf 120407194837147) (lf 120407194837147)) (lf 31339638497305) (lf 120960574849172) (lf 132507191877809)) (node (node (lf 123705863938201) (lf 14227767303) (lf 123705863938201) (lf 123705863938201)) (lf 9298023808194401632412) (lf 139103322218701) (lf 1157563659344281792))) (node (node (node (lf 1286289) (lf 3473717) (lf 1286289) (lf 1286289)) (node (lf 1417261) (lf 126455917625396) (lf 1417261) (lf 1417261)) (lf 1026937276964839556) (lf 1612349146650951718)) (node (node (lf 117108257235091) (lf 3342685) (lf 117108257235091) (lf 117108257235091)) (node (lf 434227) (lf 138553901154406) (lf 434227) (lf 434227)) (lf 7449731143) (lf 139104396091565)) (node (node (lf 6241361941) (lf 1105925) (lf 6241361941) (lf 6241361941)) (lf 34638710399003) (lf 8120967193) (lf 203416228479026)) (node (node (lf 11476967587) (lf 10200743953) (lf 11476967587) (lf 11476967587)) (lf 516127) (lf 12913153249393756454942) (lf 3514795))) (node (node (node (lf 9961593105864873607174) (lf 3277117) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 12685025453) (lf 12885491776) (lf 12685025453) (lf 12685025453)) (lf 4899512329) (lf 136355549880550)) (node (node (lf 87421443301523) (lf 3539303) (lf 87421443301523) (lf 87421443301523)) (lf 11363464596172608667668) (lf 62128917192783) (lf 7584210991)) (node (node (lf 4228128799) (lf 1089608) (lf 4228128799) (lf 4228128799)) (lf 35738222026781) (lf 12765570287405265141786) (lf 2072701)) (node (node (lf 125906229436579) (lf 15033171985) (lf 125906229436579) (lf 125906229436579)) (lf 141300197744829) (lf 6510321697) (lf 3391763))))) (node (node (node (node (node (lf 548871) (lf 3277077) (lf 548871) (lf 548871)) (node (lf 1026919682631049348) (lf 15436226662) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 106115557171377) (lf 141302345490641)) (node (node (lf 1433735) (lf 3440961) (lf 1433735) (lf 1433735)) (node (lf 8707709976289488486564) (lf 126456722931776) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 58829979623499) (lf 59930565173323)) (node (node (lf 1253401) (lf 3506539) (lf 1253401) (lf 1253401)) (lf 103366442524836) (lf 101553901283135817486237712) (lf 7449927759)) (node (node (lf 4228112407) (lf 15033171973) (lf 4228112407) (lf 4228112407)) (lf 68723570860077) (lf 1810525) (lf 1711436585126035516))) (node (node (node (lf 73733) (lf 3195173) (lf 73733) (lf 73733)) (node (lf 22542605918217) (lf 123155503644696) (lf 22542605918217) (lf 22542605918217)) (lf 5033746499) (lf 7181492323)) (node (node (lf 1543675923) (lf 3490121) (lf 1543675923) (lf 1543675923)) (node (lf 11745452199) (lf 125358553464916) (lf 11745452199) (lf 11745452199)) (lf 7315497035) (lf 62129722712109)) (node (node (lf 828750302635278472) (lf 3473779) (lf 828750302635278472) (lf 828750302635278472)) (lf 3825639449) (lf 51132995624981) (lf 1657386792662171728)) (node (node (lf 35736342749209) (lf 10200743943) (lf 35736342749209) (lf 35736342749209)) (lf 139100906021045) (lf 105181121531399715324264476) (lf 141304224751857))) (node (node (node (lf 40134926082057) (lf 3309867) (lf 40134926082057) (lf 40134926082057)) (node (lf 102816082665643) (lf 15704342568) (lf 102816082665643) (lf 102816082665643)) (lf 55531042086981) (lf 128108474179749)) (node (node (lf 46730922074131) (lf 3391829) (lf 46730922074131) (lf 46730922074131)) (node (lf 91880723694654925561987088) (lf 131956428636256) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 15906611405) (lf 132507057873125)) (node (node (lf 981871590655615122) (lf 3441021) (lf 981871590655615122) (lf 981871590655615122)) (lf 66524279021593) (lf 1622166) (lf 141303419314385)) (node (node (lf 8265006124671624773776) (lf 15301640199) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 35738356244511) (lf 8265136760400524181660) (lf 3187075))) (node (node (node (lf 1679517) (lf 3424567) (lf 1679517) (lf 1679517)) (node (lf 3288703013) (lf 105565599039546) (lf 3288703013) (lf 3288703013)) (lf 12027628456416746422278) (lf 130857454854342)) (node (node (lf 117108525703317) (lf 3514795) (lf 117108525703317) (lf 117108525703317)) (node (lf 417827) (lf 138554572243056) (lf 417827) (lf 417827)) (lf 14966989007) (lf 8855504637150434525356)) (node (node (lf 12684861595) (lf 10200743941) (lf 12684861595) (lf 12684861595)) (lf 11584834534455804051498) (lf 52233044189211) (lf 140754200363192)) (node (node (lf 55528088969251) (lf 12080783412) (lf 55528088969251) (lf 55528088969251)) (lf 105565935485086) (lf 15101321375) (lf 3195149)))) (node (node (node (node (lf 9518817198302440767492) (lf 3227927) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 3154452519) (lf 16107315312) (lf 3154452519) (lf 3154452519)) (lf 141300197695649) (lf 123709890896033)) (node (node (lf 1695919) (lf 3424579) (lf 1695919) (lf 1695919)) (node (lf 4228259887) (lf 138551351017536) (lf 4228259887) (lf 4228259887)) (lf 12175256455500821782594) (lf 61030076801067)) (node (node (lf 2214797335) (lf 3285391) (lf 2214797335) (lf 2214797335)) (lf 846777897163456660) (lf 1080978823360118928) (lf 132507192090831)) (node (node (lf 10805829783) (lf 15435874309) (lf 10805829783) (lf 10805829783)) (lf 68723839311925) (lf 53332555816989) (lf 17249050813))) (node (node (node (lf 1122437) (lf 3211559) (lf 1122437) (lf 1122437)) (node (lf 10920724719606218145828) (lf 131951596797976) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 97322144410151951708749891) (lf 7181459491)) (node (node (lf 1812127763) (lf 3342667) (lf 1812127763) (lf 1812127763)) (node (lf 16040452263) (lf 136353669906516) (lf 16040452263) (lf 16040452263)) (lf 7315497029) (lf 68726792478797)) (node (node (lf 50031738724379) (lf 3375481) (lf 50031738724379) (lf 50031738724379)) (lf 8120705081) (lf 5704818709) (lf 1657386792661942320)) (node (node (lf 53330676293657) (lf 12080021511) (lf 53330676293657) (lf 53330676293657)) (lf 106115557138589) (lf 123709890977949) (lf 141304224686273))) (node (node (node (lf 237585) (lf 3211569) (lf 237585) (lf 237585)) (node (lf 102816082649251) (lf 102266661453876) (lf 102816082649251) (lf 102816082649251)) (lf 125907840311491) (lf 127558718357668)) (node (node (lf 46732801155093) (lf 3359067) (lf 46732801155093) (lf 46732801155093)) (node (lf 106114751783085) (lf 128658162139236) (lf 106114751783085) (lf 106114751783085)) (lf 5436465223) (lf 139104127639781)) (node (node (lf 1946378261) (lf 3359103) (lf 1946378261) (lf 1946378261)) (lf 136902151184537) (lf 8120967253) (lf 8892402629997261095088)) (node (node (lf 6644080675) (lf 15704580202) (lf 6644080675) (lf 6644080675)) (lf 532543) (lf 9298167940976408625308) (lf 3260675))) (node (node (node (lf 385041) (lf 3391803) (lf 385041) (lf 385041)) (node (lf 7315234853) (lf 123157785346106) (lf 7315234853) (lf 7315234853)) (lf 44535120453701) (lf 132506789404901)) (node (node (lf 7822122132367603810436) (lf 3457381) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1482805) (lf 16040714443) (lf 62129856929895)) (node (node (lf 14832378013) (lf 12080021509) (lf 14832378013) (lf 14832378013)) (lf 11584834533905444192282) (lf 52232909905995) (lf 2072811)) (node (node (lf 55528894308389) (lf 12886089792) (lf 55528894308389) (lf 55528894308389)) (lf 35738356260897) (lf 1843297) (lf 3326221)))) (node (node (node (node (lf 1204359) (lf 3244315) (lf 1204359) (lf 1204359)) (node (lf 6912598055) (lf 16912621692) (lf 6912598055) (lf 6912598055)) (lf 9445602264933595545760) (lf 1153045214564941984)) (node (node (lf 270353) (lf 3342661) (lf 270353) (lf 270353)) (node (lf 7449468971) (lf 15301640264) (lf 7449468971) (lf 7449468971)) (lf 981897982156300482) (lf 13355938164705535279146)) (node (node (lf 88520954929301) (lf 3408241) (lf 88520954929301) (lf 88520954929301)) (lf 1396149973103820838) (lf 5704933395) (lf 131407411994831)) (node (node (lf 12819095707) (lf 16107044869) (lf 12819095707) (lf 12819095707)) (lf 68723570810909) (lf 68725718605901) (lf 1153060608667254972))) (node (node (node (lf 73735) (lf 3424553) (lf 73735) (lf 73735)) (node (lf 10920724719606218129416) (lf 12482723880) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 111063963566275) (lf 59930162274341)) (node (node (lf 82814444134824463330082835) (lf 3178833) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 26941189365801) (lf 126458467762266) (lf 26941189365801) (lf 26941189365801)) (lf 13758980293) (lf 62129722662957)) (node (node (lf 10404368998033204142098) (lf 3473785) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 35737953542185) (lf 14765695124) (lf 132507192107185)) (node (node (lf 123705863954585) (lf 12885426183) (lf 123705863954585) (lf 123705863954585)) (lf 139100905971885) (lf 123709890928845) (lf 141303956119745))) (node (node (node (lf 630813) (lf 3375413) (lf 630813) (lf 630813)) (node (lf 1053937981860438178) (lf 119858847760436) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1026932878448541828) (lf 1612349146651181126)) (node (node (lf 83418980840616371656237060) (lf 3539291) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1080961229026328720) (lf 128658296356966) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 6375989323) (lf 132507057823949)) (node (node (lf 4093911069) (lf 3473791) (lf 4093911069) (lf 4093911069)) (lf 136352328261784) (lf 8120868889) (lf 811091)) (node (node (lf 6644129827) (lf 16644104312) (lf 6644129827) (lf 6644129827)) (lf 4228341807) (lf 6510338079) (lf 3416479))) (node (node (node (lf 385055) (lf 3178813) (lf 385055) (lf 385055)) (node (lf 12684992683) (lf 131953878499386) (lf 12684992683) (lf 12684992683)) (lf 4899528713) (lf 1117024664621465828)) (node (node (lf 2080579607) (lf 3408231) (lf 2080579607) (lf 2080579607)) (lf 11363464596172608782356) (lf 8781650092566125297862) (lf 7584211047)) (node (node (lf 1302559) (lf 12885426181) (lf 1302559) (lf 1302559)) (lf 1548349) (lf 12765570287955625000986) (lf 1925307)) (node (node (lf 88255274414894044026257412) (lf 14228267092) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 11806208975238511067168) (lf 6510338129) (lf 3260687)))) (node (node (node (node (lf 1597587) (lf 3211553) (lf 1597587) (lf 1597587)) (node (lf 1035923583015338118) (lf 105563317338136) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 1597507) (lf 6913040483)) (node (node (lf 1319057) (lf 3342663) (lf 1319057) (lf 1319057)) (node (lf 11879702699) (lf 16643981384) (lf 11879702699) (lf 11879702699)) (lf 1679437) (lf 1941613)) (node (node (lf 6789122479188201341064) (lf 3539313) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1396149972701069334) (lf 1744981) (lf 1076488969238724782)) (node (node (lf 14966841503) (lf 16912449541) (lf 14966841503) (lf 14966841503)) (lf 106115557187757) (lf 68725987057693) (lf 25636356158))) (node (node (node (lf 1122439) (lf 3162411) (lf 1122439) (lf 1122439)) (node (lf 58827831861283) (lf 14630469672) (lf 58827831861283) (lf 58827831861283)) (lf 55531042021443) (lf 13134568224772871192612)) (node (node (lf 84672462880915) (lf 3227987) (lf 84672462880915) (lf 84672462880915)) (node (lf 35737416605737) (lf 138553095848026) (lf 35737416605737) (lf 35737416605737)) (lf 14832771277) (lf 68726792429613)) (node (node (lf 102814874558611) (lf 3219847) (lf 102814874558611) (lf 102814874558611)) (lf 66524279119913) (lf 14966907031) (lf 141303419347177)) (node (node (lf 123708011454621) (lf 14228185172) (lf 123708011454621) (lf 123708011454621)) (lf 9298010295745849426076) (lf 139103322218653) (lf 1157563659344150720))) (node (node (node (lf 1417361) (lf 3506485) (lf 1417361) (lf 1417361)) (node (lf 3288703019) (lf 128654940913716) (lf 3288703019) (lf 3288703019)) (lf 1630279) (lf 13208364209366475784230)) (node (node (lf 99516339626131) (lf 3318163) (lf 99516339626131) (lf 99516339626131)) (node (lf 3959857203) (lf 131957099724906) (lf 3959857203) (lf 3959857203)) (lf 7449862223) (lf 139104127590605)) (node (node (lf 6241624093) (lf 1089543) (lf 6241624093) (lf 6241624093)) (lf 33539064487979) (lf 8120770585) (lf 2039929)) (node (node (lf 11476983971) (lf 10201735192) (lf 11476983971) (lf 11476983971)) (lf 106115691405487) (lf 15101321435) (lf 3547567))) (node (node (node (lf 1302673) (lf 3309885) (lf 1302673) (lf 1302673)) (node (lf 15906250925) (lf 116561118134336) (lf 15906250925) (lf 15906250925)) (lf 5436416009) (lf 136355549880548)) (node (node (lf 10268893331) (lf 3359083) (lf 10268893331) (lf 10268893331)) (lf 103916265447589) (lf 62127843418185) (lf 7449960551)) (node (node (lf 6375612447) (lf 14227767301) (lf 6375612447) (lf 6375612447)) (lf 68723839311931) (lf 14967087323) (lf 68726792364093)) (node (node (lf 125906229502117) (lf 15033573472) (lf 125906229502117) (lf 125906229502117)) (lf 106115691389105) (lf 12986944728738600452128) (lf 3490067))))) (node (node (node (node (node (lf 286739) (lf 3293461) (lf 286739) (lf 286739)) (node (lf 1368103) (lf 15704342545) (lf 1368103) (lf 1368103)) (lf 106115557171361) (lf 123710025113761)) (node (node (lf 1695879) (lf 3473729) (lf 1695879) (lf 1695879)) (node (lf 1433647) (lf 128655746220096) (lf 1433647) (lf 1433647)) (lf 58829174300739) (lf 59930565173291)) (node (node (lf 18143619768341) (lf 3309933) (lf 18143619768341) (lf 18143619768341)) (lf 103366442524820) (lf 132506252353743) (lf 7449927727)) (node (node (lf 6375596055) (lf 15033475168) (lf 6375596055) (lf 6375596055)) (lf 68723570860061) (lf 53332555817045) (lf 1711436585126035516))) (node (node (node (lf 172037) (lf 3227941) (lf 172037) (lf 172037)) (node (lf 31339370061863) (lf 125354526933016) (lf 31339370061863) (lf 31339370061863)) (lf 5570617411) (lf 6913024067)) (node (node (lf 1812111379) (lf 3162443) (lf 1812111379) (lf 1812111379)) (node (lf 12819226795) (lf 126458065109076) (lf 12819226795) (lf 12819226795)) (lf 6241787981) (lf 68726792478821)) (node (node (lf 828750302635262088) (lf 3506547) (lf 828750302635262088) (lf 828750302635262088)) (lf 8120639541) (lf 46734814781461) (lf 1657386792662171696)) (node (node (lf 53330676293663) (lf 10201653272) (lf 53330676293663) (lf 53330676293663)) (lf 139100906021037) (lf 123709890978005) (lf 141304224751841))) (node (node (node (lf 79791760533807327459983364) (lf 3457325) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 129204361732267) (lf 16107044904) (lf 129204361732267) (lf 129204361732267)) (lf 97926090784102505085681668) (lf 130307497435301)) (node (node (lf 46731190509587) (lf 3424597) (lf 46731190509587) (lf 46731190509587)) (node (lf 91882494582086001678942224) (lf 136354475212896) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 8707854109071898132676) (lf 139104396091627)) (node (node (lf 981886983952629915) (lf 3473789) (lf 981886983952629915) (lf 981886983952629915)) (lf 106115288703129) (lf 14899789974) (lf 132506789224625)) (node (node (lf 1335331) (lf 15435874311) (lf 1335331) (lf 1335331)) (lf 4362592315) (lf 9298167940976811344028) (lf 3195139))) (node (node (node (lf 1679533) (lf 3473719) (lf 1679533) (lf 1679533)) (node (lf 4094042157) (lf 12482838586) (lf 4094042157) (lf 4094042157)) (lf 15503777987) (lf 130857454854310)) (node (node (lf 117110136316053) (lf 3375461) (lf 117110136316053) (lf 117110136316053)) (node (lf 417811) (lf 138555109113976) (lf 417811) (lf 417811)) (lf 16040730831) (lf 9298240007368015970476)) (node (node (lf 14832345243) (lf 10201636888) (lf 14832345243) (lf 14832345243)) (lf 11584834534455804051482) (lf 51133398278219) (lf 17181909176)) (node (node (lf 55528894275619) (lf 12482723857) (lf 55528894275619) (lf 55528894275619)) (lf 105015844126878) (lf 14967070927) (lf 3244301)))) (node (node (node (node (lf 1204357) (lf 3277079) (lf 1204357) (lf 1204357)) (node (lf 56628003282983) (lf 16643981329) (lf 56628003282983) (lf 56628003282983)) (lf 141300197630113) (lf 141302345474209)) (node (node (lf 927837191354318982) (lf 3490115) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7449485359) (lf 14227767368) (lf 7449485359) (lf 7449485359)) (lf 12175328513094859710530) (lf 58830516477995)) (node (node (lf 3825410071) (lf 3309935) (lf 3825410071) (lf 3825410071)) (lf 4228325415) (lf 1080987069898653840) (lf 132507192090799)) (node (node (lf 12819112095) (lf 15436128358) (lf 12819112095) (lf 12819112095)) (lf 68723839311917) (lf 51133398294605) (lf 16980484317))) (node (node (node (lf 1220741) (lf 3309863) (lf 1220741) (lf 1220741)) (node (lf 10920688686960707141640) (lf 136349643374616) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 13356277955) (lf 1876069)) (node (node (lf 5570224147) (lf 3375437) (lf 5570224147) (lf 5570224147)) (node (lf 16040583343) (lf 138552693194836) (lf 16040583343) (lf 16040583343)) (lf 7315628109) (lf 68726792478765)) (node (node (lf 50031738740763) (lf 3408249) (lf 50031738740763) (lf 50031738740763)) (lf 3825541145) (lf 12544200348022960848916) (lf 1657386792527724592)) (node (node (lf 87045020344130017658339344) (lf 12080701492) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 139101174472885) (lf 121510733455565) (lf 141304224555201))) (node (node (node (lf 368657) (lf 3244337) (lf 368657) (lf 368657)) (node (lf 129204361715875) (lf 105565196386356) (lf 129204361715875) (lf 129204361715875)) (lf 125908377182403) (lf 129757741613220)) (node (node (lf 46732801187861) (lf 3391835) (lf 46732801187861) (lf 46732801187861)) (node (lf 132504104607919) (lf 131956697071716) (lf 132504104607919) (lf 132504104607919)) (lf 6376005711) (lf 130307900350669)) (node (node (lf 4093878299) (lf 3383707) (lf 4093878299) (lf 4093878299)) (lf 105565532881048) (lf 6510256153) (lf 9445818464107209818288)) (node (node (lf 2886000675) (lf 16107044871) (lf 2886000675) (lf 2886000675)) (lf 4362592303) (lf 1826911) (lf 3293443))) (node (node (node (lf 647185) (lf 3440955) (lf 647185) (lf 647185)) (node (lf 7315365933) (lf 125356808634426) (lf 7315365933) (lf 7315365933)) (lf 4899528773) (lf 136904835916005)) (node (node (lf 7822230220957683957892) (lf 3506533) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 33538661834789) (lf 14966972615) (lf 7584211051)) (node (node (lf 12684861589) (lf 12080685108) (lf 12684861589) (lf 12684861589)) (lf 12819325083) (lf 52232909905947) (lf 2072795)) (node (node (lf 55528894341157) (lf 589841) (lf 55528894341157) (lf 55528894341157)) (lf 35738222010417) (lf 6510338141) (lf 3162383)))) (node (node (node (node (lf 1335431) (lf 3277083) (lf 1335431) (lf 1335431)) (node (lf 88859811084653856798556166) (lf 10200875032) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 9445602264933595480224) (lf 9445746397716005126304)) (node (node (lf 401425) (lf 3162439) (lf 401425) (lf 401425)) (node (lf 4228243495) (lf 15435874376) (lf 4228243495) (lf 4228243495)) (lf 1053955576194228418) (lf 13355929156955920744490)) (node (node (lf 101715094462613) (lf 3441009) (lf 101715094462613) (lf 101715094462613)) (lf 1396149973103820822) (lf 6107586627) (lf 131407411994799)) (node (node (lf 14966579355) (lf 16107217008) (lf 14966579355) (lf 14966579355)) (lf 95507501207548606221221916) (lf 68725718605853) (lf 7449862207))) (node (node (node (lf 188423) (lf 3457321) (lf 188423) (lf 188423)) (node (lf 1400875) (lf 12885426216) (lf 1400875) (lf 1400875)) (lf 1613893) (lf 1603340847750594628)) (node (node (lf 10134659219) (lf 3211601) (lf 10134659219) (lf 10134659219)) (node (lf 35737416622121) (lf 128657491050586) (lf 35737416622121) (lf 35737416622121)) (lf 14832738507) (lf 68727060930637)) (node (node (lf 87421711769747) (lf 3506553) (lf 87421711769747) (lf 87421711769747)) (lf 35737953542169) (lf 14295793812) (lf 132507192074449)) (node (node (lf 123708011454623) (lf 589831) (lf 123708011454623) (lf 123708011454623)) (lf 139100905971869) (lf 139103322218709) (lf 141303419248833))) (node (node (node (lf 630829) (lf 3391797) (lf 630829) (lf 630829)) (node (lf 1053944578930204834) (lf 123157382692916) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 1026937276495052932) (lf 1612349146651181094)) (node (node (lf 86321931657363) (lf 3195229) (lf 86321931657363) (lf 86321931657363)) (node (lf 1080969475564880016) (lf 131956831289446) (lf 1080969475564880016) (lf 1080969475564880016)) (lf 7449731147) (lf 132507057823917)) (node (node (lf 6241394717) (lf 3506559) (lf 6241394717) (lf 6241394717)) (lf 1531963) (lf 8120967241) (lf 811059)) (node (node (lf 87650737709102135901454371) (lf 16912449543) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 4228341791) (lf 6376087631) (lf 3449251))) (node (node (node (lf 647199) (lf 3195197) (lf 647199) (lf 647199)) (node (lf 15906218155) (lf 136351925076026) (lf 15906218155) (lf 15906218155)) (lf 5436416069) (lf 131957033582820)) (node (node (lf 2080563219) (lf 3424615) (lf 2080563219) (lf 2080563219)) (lf 11363446580124630417428) (lf 1712209) (lf 62129856897103)) (node (node (lf 2214846491) (lf 12885991488) (lf 2214846491) (lf 2214846491)) (lf 35738222026805) (lf 12765570287955624935450) (lf 1794235)) (node (node (lf 99517413499043) (lf 14630469649) (lf 99517413499043) (lf 99517413499043)) (lf 11806208974138999439392) (lf 6510338081) (lf 3293455)))) (node (node (node (node (lf 1597603) (lf 3277089) (lf 1597603) (lf 1597603)) (node (lf 126455515504774) (lf 10201137176) (lf 126455515504774) (lf 126455515504774)) (lf 4765294659) (lf 7181475939)) (node (node (lf 1450129) (lf 3375433) (lf 1450129) (lf 1450129)) (node (lf 11879702695) (lf 16912449608) (lf 11879702695) (lf 11879702695)) (lf 5436448843) (lf 62129722712165)) (node (node (lf 720660063086346376) (lf 3359091) (lf 720660063086346376) (lf 720660063086346376)) (lf 1515577) (lf 5704933445) (lf 1974385)) (node (node (lf 8191210140627843104918) (lf 16912523388) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115557187741) (lf 68725718556749) (lf 210014103650366))) (node (node (node (lf 1237127) (lf 3195179) (lf 1237127) (lf 1237127)) (node (lf 10994520702001000833058) (lf 15033172008) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 46734412161093) (lf 1603340847750348836)) (node (node (lf 1220629) (lf 3277139) (lf 1220629) (lf 1220629)) (node (lf 62125695672361) (lf 125359358771296) (lf 62125695672361) (lf 62125695672361)) (lf 15906513101) (lf 110016382146554406048989228)) (node (node (lf 120407060603027) (lf 3375485) (lf 120407060603027) (lf 120407060603027)) (lf 66524279119897) (lf 1818822) (lf 132507057856721)) (node (node (lf 123708011454617) (lf 14630469639) (lf 123708011454617) (lf 123708011454617)) (lf 9298023808193998979228) (lf 139103053717709) (lf 1157563658807279808))) (node (node (node (lf 1679505) (lf 3522869) (lf 1679505) (lf 1679505)) (node (lf 3020251173) (lf 131953475846196) (lf 3020251173) (lf 3020251173)) (lf 43435608825923) (lf 131407277777095)) (node (node (lf 117108525670547) (lf 3342687) (lf 117108525670547) (lf 117108525670547)) (node (lf 3557187619) (lf 136355146301546) (lf 3557187619) (lf 3557187619)) (lf 100949364644900102929465414) (lf 139104127590573)) (node (node (lf 85837127663781805736280084) (lf 1187845) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 33539064487963) (lf 1794139) (lf 25233924152)) (node (node (lf 93469629776035) (lf 327697) (lf 93469629776035) (lf 93469629776035)) (lf 106115691405471) (lf 123710025195727) (lf 3383707))) (node (node (node (lf 1433745) (lf 3350935) (lf 1433745) (lf 1433745)) (node (lf 12684992677) (lf 119859653066816) (lf 12684992677) (lf 12684992677)) (lf 12101424440460528091144) (lf 1925227)) (node (node (lf 10671562903) (lf 3391851) (lf 10671562903) (lf 10671562903)) (lf 103916265447573) (lf 62128917192781) (lf 61030076833839)) (node (node (lf 2080595991) (lf 14228168788) (lf 2080595991) (lf 2080595991)) (lf 33539064504365) (lf 14832853147) (lf 208915598770268)) (node (node (lf 810742502000967812) (lf 15301640209) (lf 810742502000967812) (lf 810742502000967812)) (lf 106115691389089) (lf 123710025212113) (lf 3178773))))))
set_option maxRecDepth 524288 in
private def p2474028 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23744874c31847208f42ba8573025a04c42458485160930be5b986388f3f0f1c3cf48a79276229a22cc431096a11625bcc783127e1f7c4a68afc87670ecc5bc4c2d897e12ec3244c2b8e2608643334c29837a16f430a4c1788d2305a613c13b0b05309626084529847007c23386650cd21c4c10d4c218982116260cc7130ea12fd63b7895b8ba22aea42bc18d0332105a087c85712ea0c4c087896501e2257c4ad802312f2012c2a8855712fa26140df8c19024a0d1c5fa48578046256c4af804b12f225a41898343021e259407885510aae25f44c2854310ae25b407385350c06047a41bc5e30c211f6641b87d9183f24d43af4c1d81ce04825fac85712d9217e42f8bf50ebd306e0148027175d228e48d88a298330c7c189810f12ca03c40928123037e039c4ba833912d9305e3888664982b25343ef8c13925a1d7a42bc3130052009c3af892f0faa215c5d74c11840e19aa607c609024930364c886a71311302e1e6879a98130d2c3b34bf786961d92189c99906262fdc603c31f0ecd2fde1898bf7064625a2602cbff0efd300e18f876897ff2dac49f4bf793320c4c4b68bff12ea1ed44c2831f021e2594078895f12b6008c4bc804b0246039c5fb4c018dea2d325ffc313065225a241ac94310650c4e07889990a86173c41a896d0052009c01282db05ee215442b87df0faa253441989690f3a0c4c1184bfd879a1e725fdc029004a08441184bad858608d241ac83512ea043c4b2834b0ece1ed44c28bad12fa152c4bc4bad821e25941a580f112be256c01180e717592fe659e88e697ef152c4be4bb997ee263241ac10f12ca0d2c41a8768975b012c09148ed91da1e6c3ec8954906b0f34087896501e2257c4ad8029004a008c4b48bad132a0b0c11a88350fae22141fa804b034204925d6c029004a2ee43388673046226345d6898897ef2fa44c44877927a21da5e9c4cf17a52fd63ee89388ff30e6c18247d380f61f4c3fc4bf387060d9a5f8cbb70f312efe16d896c976b10bc2354baf85b60bda5d6cbdd17d1043e0878bb497071b54034483b8fba20ea087c10f170625d45df8bcf12da0b6c5d78313175a20cc3ea885716ad2ebe078810f177e2f3c4b682db175d2fbe382879897db24cc41a4bbd8f3a2ede5b588e697072edc1e6810f01e22e0c5de4bb7821e04341e68bb697d72f9c3c14bb7805200944b48bb7130a1ec44ca82c307ea22143eb883504692fa6015802916c12f1e36c8bc697cf2bbc42c4be58dea2f8e30e865497c3187432c4bdf8c3a1bd432b4bdd979220ca470c79916d623825edc2ab011d2f66338876297af175c38087a297ab2f344414bd389a21e625e8c87507312eb6014802517592f3e1a48766979b250c42b4bcb8bba150a5abc029004e2d5c3b34baf976a00a401385430b9e1d9c1a48baf12d92f264a188e8978f1b6c0344bc595fe20c25dfcbbf12f12f0e3af86f5169d2f065aa879a977f15642ae89850f6a26625dacbb513312ef62a185cf0f3a00a4012894d0fbe20c45d64bbb8dfa1972430c861129e22025d8c7d71261204649d881097071d8c5d887df129a2e0a5dcc671177226325d8c83117612ee61088968976f15644bc4bb58aba25e25d9c79d09ba1e6a3f8c07b026a1fc4409c93d10252ec64b48029004a084411a898d058619c44ca4baf85ee2d2e5a58854975b08c44b44bab906e0fc43ec8886975323e432c4ba7926a23e432b4ba588a201a25d1c37d0f052e863ec8836973f1d6c42a894f123d2e7636f806897371f7c4a687989733204c49e880a972f24bc5cac94312812e4e3da876297232dac42a4b8f964225325c6c5e50a852e2e57f885497131f5447a4b878ba21e725c2c5cf0a852d7e5af88369707150c2e7879c97031bac3334b7f86ee0d925bec7dd10bd2dee2e787a296f30ec403448cb925e250c42b82f68fb71f6c4654b778f521d9a5bac45d0a8923164a188c496e72c4442d4b718c4a2dbe37e865496db24b45b5c94f12992da659e892c96cf24c4499891696cb162c3c14b6388c619525b0c61d0c752d7e48d893496bb0f1c1f84b5b86ca21ae3ef886a96b30b74452c029004e0bda41cc8a510712d5e1a482f712d922963ed88a496ab24cc4a94b5386921ecc3b2489b9256226a5a8c6250eb52d3e4968b4d8fbe25343cd4b1d963a215a5a5c7df129a1e725a4c51112f92d1e3d88762968b205c421c90d10852d0e16e838305e52d0616d832304220bdc32c8b3f90aa2cf64a788f29677110c31d4b398c3a18e259bc3ab00d12cd6288875a96670b6c4a689530fbe1f5c42a888110ca0bd41f98107062d2cc6144823e965f193432584c30dae01a2596c64d0c96130c2294b2789e22c9a595c61f0d3e1a4a594c61f0d4e1a4247ec94f11f92c9e157808e964b187c34c4b2391e62c864a78830963f23a458ec943125d2c6e18a86571633219c47cc91b11f12c5e109821515eb2bd40064b15817e0bda589c9350c6e2c463ec88ec961f084418a4b0d83fe193a585c7f10fcb01643e4c7c90fc92c263768656960f1f1406487c38f860032582c00d00b21f0c49d87e296070c54580c92d15ff253c4304afd87a61e6a57dc6b115f30e343c04af788862a4a57ac07b0f8e24f43f84af38fe201ea578c77f15df1f5c4a24aed81ce14da575c0e901ce01a44ee832b13d92ba6193832d149d) (q (ReplayFast.packedGroup 6 0x343e0f682f699a32db43cc4c37982a1e72363c0a1013e1bac37e874f0d8e2822432cd0f19f616dc4fe8865140227e42e8876d0f1e282461b8a0d0d3e1bbc4f8850119a130de050809f00fe02045ec8c369a270c5c688c0f10a852d563ad879916aa248a687c78b19f711f4050809d00b6017c2e4861919f6343c50887b513da27841a0833513ba338c4f24d0f999233ea686c0a1013e1a74353874d0e16282267dc47d0142027402d805f0b92186450a88651402161467d8a110f621ed450689ed0d621dfc49f8941129e250c4a688831a1a27a41e3837d07e20b0c4f04d0d8eea28243778c0a99f711f402d805f0b9221945008a150b0a028404e86190ebe2bc44978a0d12861edc4a089ed0efe2e8c3538cb9997227a2432ccfb00b6017c2e485cb142a11f4050809d0c3216144328a111a1e34344f24d0f8b0a11f46878a111346020429f846b085e14dc4f880e71a11343e50880a1013a186450a853f0a86119c4f88d1313ca34443368d0e9a27028404e86191a1b34344a28933126233243af4d0d987232cc4f689e90f6e34345064d11942a2844050809f00fe01744b189a31a221edc4f6832d0ebe24bc4988943126625044a98ba30efe1e0c4f4869d06ea1dd43a6864b0dd607ec3cd802104aa0f0405d83729a232844687c7bb1a1e027404d8ce9024e3422687c3471a1315744ee48658142027430c87b10f6a150c4f68a0d1a1227a44328d0d99ce32e2432c0f1141a24fc4a7894d079a21943cd831f0dea1da43378a0490cb24fc4a7894d128a24cc43283cd06361e6c10386eb0dea2814685c66f0ccd342607883c71746251449f8933129e21944a6879b0dd61bd4502866f0cce1da4103831f0635341e4a0877e99f733ec4f84d01982a1e6a67dccfb142234044fe85b70aa227d2682c4670a7d340e05d85429a03155c5084cfd8dde333c63f4cfb93f211f4050809d19ee28343b68a0919f619bc50286250dda33f44fe866f140a17443cc8953126623dc6434cff92aa1cb448cc91b123133f63d3861899f71e2c3b14c87990e195a67cc5b7197933de36980a1013e1e94339875299eb0f1c3cd4cf38d3e33c630f863899df1d5c18a47f38fe601ea676c66d0c9133ae64e831691c723944714ce980fa268c07380e10205339e350877e99cb03c418b4ce3813a026c1a58cc6906b20d44a04cd38d3a192a65bc9dd01ce0d1c0934cb387061e0a590c21106311f7e3ad82311642247a23eccd3196611f43b38a1088fb334c65b8a1508fa173c2c28cc90fbd32ce6698cb7142a11f42e78585063e32cc3ef8a1095e31d7c3588af08fbf027c04e8c130fbe25343ce8bfd078227b420b837519c31e0c3eac9410faa3366497875e99671d8c659854508ba336450086730cde283450289e10dea084466fc79919b7325c32d4cd98fae2ff466c89ed069227923ebc94d12a61f7c3eb893f11ee1dfc3588a0d0ce22784502861d18b532ce3b1831f01e2336c659834d181227b44f28bfd071a331266ecb3d127d336e339866f141a28144f086f504221e644a987d710ca23dc18c87570cad336616d831f013e02743ce8bfd078227b420b837513c2335e3c181ed19ab252c5be82f299a7020403e86010afa17aa668c799199f1c94666c94d1997253c4894cc9813a026c18f8327066627944ee8cc781ce049a662cbff0f05330e3bf8cc197fe1e6265fcaf10ebd32f64fe855713e132ee4fe855913e132e63ba8a08996f11f4040807d0b6216dc2f54cb58dda189432a4cb380fa268c02f89630206007405b84550a6d2dd60788b7499630b6c1794ca9817e32a2657c0f10a8932b6070830a99570d440738354995310dc29b4ca783da2ce2649cc9313f93266050809f0f4a19c43a8447d88fa32644fe4ca591ee1f5c4a98798993327d4649c54b13e13226108865688fb32244fa85cf0c02323c508876708fa281464c8c9313c9328e16d8b8984221d6c32b8b891241324e4f889e1063e0b6c1088ca1192627b2650c3cd17fa327e18a8c9d92a6326e4998864993330244ee855313e1325e4a98c95926623da23ec7630ece19c433789f1141a2784500847d0d3e32463b68a0891d307b41798b73167511f618f8c9313da0b0c23e81ed13ca3024648447d888618fc47487d51066245411a847d0e5d324e1a68c918aa62772296c75b123e1f7c42a88e705ee14b431d4c8f93ea32362a889f0991702fc2974c8980be016c2e685dd0b95321e10889e0990b07b417d4c83858608ca640c2c30e4d2e2e5c5831698ff1bbc3cc4bf18c3e1a7c3778bf10c7131f658f863898f71dc43b789e913f231e61e38b8698ef2564444c3f30fbb1f744444c7595de3152639c2db18e30f3418a4c6f85c60c5a636c2210e4d2bbe57788ea98d714043924c698a021cba633c5850a713196220863698c70f0c18b4c618b321dfa62fc7ab0f2931760d683c707e5316e108865898b319c43d2876498af02fc1844c558d4e1e02629c3cd18a30c54627cbc110c931364a9879a9897187c624c69f0c6d1f1e49e87c6988f1404377872496172c2c03d4c4585b60c5a621c6fd181531060d383cb07e930fe06582f4987b1bf432b4c3b86720b741bb82f28fc71f8c02c4af195e224c23e2c4430c6d1f0e3e287c298730e343c14c378e3a1d3a61ac0cd05e930ce31b8af111d5243e03d87090fee) (ReplayFast.packedGroup 6 0x82460c9ab004122fe4d98020917b2704010487f93460082042c0850041020e04180208087010c010404180820082043c087004100fe01f802080b321fc02c400d90fe0032429c87f10a501ee46e807a8f9f23743e748ab91ba22aa403c8dd100d1fa648687e88fa324343e847cd921a1f323fec92b0ff91f2e49587ca904f24ac413480d92562032401c92b10051f8649587e0917724f446b48a9927a22a241fc93d107d209649e8824900324f440048219276208241ec93b107920ae49d882a901324ec404488d92662232216c933085922ce4a18d44816b250c05a48b19286233a436c94310d921264a788488ff7253c3fd488b929e2332138c88b04e121ce44588728fef23943fb415f91ca057a3f6c8e50fd922be47288d289bf246c26f47f592361fd20ebc91b03ad1d6e494875a911f249c3ad488d92461d6a424c91f0eb5211e492875a8a3722fc28d48219176146a40cc8c10a351ff645e851a89bf22cc26f47fb9162137a258c8af096110b6446842c8fef223c2164271909209c23fac84704e1075e41081d682bf20640af40b58ff602d23f6c7fd016901ee3fb807a8fd31fd403d40598fda01623f3c7e700b11f463f48058801b1f4400647cf8f9e00323e6c7cd00191f2e3e5800c9a2b187c59a4b33864a2cca614c6b11a292fe630e8bf8984700646114b1780722c5a575c02f15d52eee3128bba8a071ebc61440f9806e03e2164c09705910b1e04b82c68597025c16541af812a06ba0d8c0950361034e01380d2858b025c16241f5805207d20f8c02903e107ce01481f2842f00e410b446580761192224c02b0891111e0158446808f02642814025804a011a06ac02701a9141604c850481a3009c0684d4986921fe2612c0a11a912ed60218bb4984300cc612446b8066308222bc04308d5012e0198456807b00f4025450f8142143a285c0a10a151436050850c81d700bc07540ed805e03b2077c02f01dd0b5604f82d485a7027c16942d7813e0b5a16cc09f05b1070604e81c0809300f40244b3184ba2cc20e1c09d03852c9e0218b26820700fc081421f8082087a10dc0410435114e0198452840b00c410241c5813a071210ec04104391156019845488b700cc22d420180620802101c031040507fe01881fe9ae300bc6b84d31896a34c222cc03308b136e60d6833707e536d62838db49b6f11a43354b51999a1e6a490c94312422d426dac5e30c31139e3a584e70ea536ce23687249b6306342a149039236240a6d7c5cf0c2536b61ec879a9b5717bc3cc4da9925a2dac63f4da785e62166499885891ff250c47f4da5944215745474da39b362a8a6d0c5090c2d367e36486cb00d136765568d9b8aae2a3a3f7c7ef00f536662ce8d97872a1e0a6cac29b05320c526c9c3db1b2317543ce4d8f81960e5417a4d8d82b60bd23f5c05911ba1faa6c5cbb10ebd362635087809b0f162c5504d8588ba14fa6c1cc7f17fe339a6c0c775155135fe0de84169afb177429f47c78f8e00326bdc2c50f9301643e4884c9af3016422387e7112724ac4494d77851a0a2c18a4d75817e0bd2448c93d112135ce34f8aa89ae302e40b180ee9adf33343934d6d8b161dfa6b5cbff0f0125064a189410f0135a610986290cad359e2e88d658dfa1e626b1c5cf0a7d332e3588d5e91e7332c4794d618ab22a3a6afc7270f022e0e5ca89148dc71b5c5c146e18dc2019c37148979276225a6aec6390c7e188422348f7926623dc32b4d5b85c60f4c1b343e3833206742a143e187c602241f04ccf999e2bf2649c75719261e6a6acc65b17832f0447b4b5d947e2b1453682c316b92c7658e82f29aaf17042df80689aab16ec2de80689aa7019403383b89aa3140437686a10e49353e184830502de03b26a6ca7306fa2a1a596cb2d1a9700cc3264d49897e142a6a3c32905c60f0c18a4d4592421d6a6a1c2111637189458d4d41842234ac32a4bdb80822f6a69fc02f006614da69eca691a77299c69cc54b14d92cd62218b350c6e2c444924d3783da34cc6534d358c3a187c56a47ef92761fba699cb7305e534c6218849697f319545fc86369a5f00bc01985389a5b0b741794d2b96320c52694c6a70efd349e161872e918f24cc46348658e4a219448a4d158efe2bbc31c48eb926623aa649cd1512a917362e285cd0b6227d42d58c929a4b0f3468f45cd8b0a17146478a11142a11f42a180f10b9a27943b98777141227a41c18b7907a61bbc37e8d1f141a28144f687d78f662f622e6c5c50b9a169c4fe8c8f142211f42a1858519c633a44ee85370fae0f4c4a6c77713d11f5e2a180f10a7e28543eb894d1a431ecc5e7494d93da06b4195877713d20df417183f310c20c5a3ebca1508ba2834690879b129a253c44087d7063e0d244f689e1035a0b0c1fa47d78ed20c243eb86451401173623e8c8f1422171450a80a1013a016c02f85850b9a18643d887b5141a27b41e68d210f3625444a1894119ce2e8c65c4d238eea27a2690ca0d0dde1dcc5044d1f85b630e41908d189a3b1ac45f28cdd0efd228649988a0991f323c2e285a71979346e31286fd191134664a28d1799360c5a434c88b10d1345647c86549a0f0f4c18b4cfb8c3a1ac43e248659286341a2e2c47d0142027402d805f10ca17142e5878b0c3124c64a98933126233e6196875e90cb21945088cf919f5))) (q (ReplayFast.packedGroup 6 0x1fa4424863b05ee02ac21c851a9b530cf43af892f179a22c45e48da90aae2a526d4c33d05ba187c0f6863905e61a74340837506b61e542c2857699532f245e6863b19520bda58ac0bf0a6d27667088b151cbe2b2451f8ab114ae1db42eb85d915862b1c19e89fd13f626144e1875f125e24d44968bcd03ae2dac5608e61158a1b4c33689d90c9636a45404e618dde2bf272fcb151c22174472ecabb1cb7155c5484e598c561bfe28b88b283af23e416e86251166146428b8e570cae1bfc3f987cb047a078c0eb4e57841e082c57a4da983c230ea58ace11162a2b2451f8ac714ae1db419e8ac31b522b0437e8cd199a21d7a6d4cda9182a27f43ce8c7f078e2b144ec8a809b5319b43af8da915892c567088b151cab2b9c729c557153d2c5658a8e5194c2391e2ab8a50962b2c5472889531762391c7148a489ca30d5c3cc86fd1b9a155c7094e4d8eda2a1a58acb151c9a0f1c3ce895312b221645d887dd1ca20ce43af4e5186ee292472483350da634b4727c1e10c95393658a83571c9a393c4a9895512ae2ec448c88e31a7e00f44de8e4714222a745458e0313b22b8c37785010e4a1a74324864b089e11441d987950b0a355c29885fd03f2068446e80fd023d393e6e6855713e229ec70989d918fe2a6a726cad90aae2a5a4ecc9d90da6305c3248e4308a21d4c1d982d11aae1e52725c64d0c920a040ff4e43985a142a58acb15078e0ddc3ce895312b22ec43ee8e430cda391c724ca491c422b8a71fc2c307e12c5658a8e130aae380a58ac2dd1c7e254c4aa895710b2326c5d8891911c6390c336803d137a391c5248a9d15162b8c28086ef0e5a0c8c1598a111a7e38bc2c285bf0bfa0ecc0d0841707820c5c18a80f104422c5408f4e478ebe391619e8dd69c872b645218e41867a1d7a71fc3571b9a31fc2ab8a970cda2a6a71ec5330f2a11441d94e3986fe38de0f482f29c231d8c3378e11157a2b245318a4b15b617447144e118ec619bc3398e110b9e14fc22e8e390ba22b14560876d0dea38dc5614e3995722ad437a876d156e38de31286551c3f23e44aa8afc9c231d8c33786731c3e28cc52d8e1112a632543b68d1b14b9387e3b1866f1c6e0b743b3831f0ec619bc3398e1112a625444aa895910b2325443689190fba22943b68e1f1c721bf45aa8625187a195401c845d0a7e15140cd85eb099238f41e3837705ea34b41b2836707e2072414483f3012e02ac213817715e938f67148a37147237c471dc559142d38e67148a449c3f19bc3398e1f15ae290c7188ad50ab21bbc514872d069a0b0c5424e37947e38a45604e3595020ddc5ae4e3395ba140454c4e318cde19cc70f850115ad38be29a8533017e190417a83750f2938463cc8e1118fe1bf456b4e2d87a6378a715c7dd12b138a64ea83d306460844713cc9d1bc53896339864a9c470f4c5874e2185860cd41f84e1f8cde2a5a70ec34d0ed5386e1918b0e9c330bd41b38db907e6052c05381771c2f04d40698e15900620525aac6250dfa2d52709c76d1531384670686f51c1f1db456e4e0d8eda2b52705c66f0cc93826271850a9c0f1e743cc87010d521aac1c08e0587ae0f545854e038eda2b7a3e4c231046a0a2c3e482c89c0319c43b247f583d60de415e82390fe937fe3cc8c7f0dfa297c3388a5a9bfb04c45824dfb90061f9a4fcc9f90032005400b887e9bf30ddc6fbc2c3124537d643483149be70b744594df1869a1d9a6f4cde902651fd635587f4901b20343f94def93aa37b645989509bd706bc3e8881e96970f1c5a589289bd3204c5794de786620c9c519492986ee24a26f2cbf5158d378e17183149bc314dc21785449bbf2b1c2c58aba9bbb0f0c1be83f089f713fc27d8b0a9bb703a41d683069bb30ccc1988a169baf28fc2ab8a389bab0d1402282349ba727545334dd18dc601a4228864e9b9f0aa415681de9b9b275453b4dcb89de13ac21a4dc9808600fc2a24dc7945a28a46a88a1e9b8b28b46938a16987b189461e4dc39586162c55b4dc1820615126a5c9d51a9536fe37686909b7b34d46ddc6a70c6d352e5fe8a649a8b187c31b49b393662b743538ace93b300c46a549d587a61e724e8ca6d139b299c2ac8a1a93930f4c1b2471b89e617ac044819b0e36197c2a249c1806200bc18449bd937a27042ab855d14492706549855b143d26f65638a2f0ab22a7201ec09b007926e6194832b142d26ce35086b1159926be4cd8a1100d1269e4cf89a70d62268e55f858b1565247e48f89a30efd26ae29b81710a65269e4cf89a38f020e0c52b858b14a9267e659877f0d6229624c1c3830d62258e49d894f97ce1e024a1c065028524f602180410cd524960ed8924927707b45a1493386120c1c13f820092571154299491f923e1dfa494c2dd066a07b4179492787860ca41f8492584e607fa491c2e307860ca4108831510c20fc248fca6d0b1629aa48dc1eb167100864cb8020921b25fc48d48e5933e243246ec99b11c9235e4c988dc91a725ec46b48cf92de234a466c967119d23064c788cc917f25ac46048bd92e622fa43fc9831179023e4b1887e807b00b401e4049805a0122012c093006a009200cc019011d005e00b808e802b0054047402193a2008248dc9bd004124364ec802091cb275401048dd939a008246bc9b90041234e4d78020919f269c01048cd9392) (q (ReplayFast.packedGroup 6 0x275c16e81ed1cde2a346f88a3107a62bf418b8863179a32a417b86210c46187406187c715b62bcc33886fb15c939be16e8e6e9d530b744a98c9b1a0d39b65258e6d1cbe2b4a753cae50dea2b6a70cc9590fba2544436895310b20b741e383771c31397e3b1866f1cbd39b65258b4b1cd93a962ac8a9e9d470a543f84ea185ea0d9c1f88db907e6029c0a582b701a6200c3f94e17814e385a26fce9506cd0ad626f82b514ae294c71ac54b14a10ad626f82b51c6a3a7e74f8ac69d3b17642eb8e590c5a1f1c74e8af29d3f3a6c5514e9d87aa1c0c3cd4e9b8aa22a4a74bc70b0cc938d626f82b515462ac42888a3f1c6a2afc74b8df98ec61d9c3378673069a2b045628df915013a5643989589c6b28fc60382dd06ae3a6c42a8bcd1092220c30e8ac11d2a28943b38bd9069a38d274dc1ed180e0b7417b8929019a3a665408df114493a5e5128e958aa62a4a749c66f0ce6276656086f51589201e159872c856b137c4ec82b5100e17442a68aa09d230cf471cc2dd1c7139c617b85278eaa149c31d480793b2127e19e8e66856b0ad45578abd15ce17444ea85d10b0e14444ce89d705ba254c4a8895712b2223445888e30fba153c2b98575025a04c4097849f15a61d8c3b38e8f0ce60c7c1e3837707e20b0c57242b5856a27542e88aa11576201c5598d618ec619bc3398ab515722dbe37a8afc900f17442e782dd0a9e288c3b38543063e0d34738442b96e60bda15ac9511162254c16e8807155a26644e98a0f157614442c385d1111a15d42b9812d026204bc701842b12a222c44ac8c310c5a121424486850f8e1f0c3f18af306fe07a415a8270893f10ac5a5861f0c461f1c006881d115a06bc2fe849f0996123a403c2dd100e17442ea85d31542358455987631ce627dc4df898112a632544a8866f156a2a443128b6f187a22cc23085151cad35864a9885912523582403c8071cd62a82744c5130a2a1f0a735c54b1521358653f854f1be2288a403cd611cd6201c744854f1d1f1d8c3b38e8d069a289c3378e2914513a367148e8a9d131db4554480792b21f744a888b110da254c42c82dd078e0ddc19a8db906ce34b417a83f306ca0fc4452812d0262078c0f48095056e09044228841100e1fac06985890a2215cc446842b0f961db44e54e6b9cd60b743b187671d1214445aa854f1d160d34513866f14513a2e541866f15093a26552866f1c522a9a735c9590fba254c64d885905ba0f1c1bb833507e239ac6964d619696301c0f6895310b20b7417b87671ac20334741834d1d0f152c50f4e838a9629ea6b0ca7d069a358451047c990b22fb4696838106fe1f224ecca3b13b23a062a68a4893b328f451d85870a22276451b8767069a153c50b4e7d819a285a4ecc5d1135225a416e83c706ee1e744a9895112b2326c446886d11621f741b383650ae636e4098812f03aa10ac3e3880b0ece03e418f831689bf276426f8ac9147e2afc52b81ed05ba39f4563833d0ebe24bc3b68ac30c3e32a273ec7671cfa1db45614e7d863e0b7451f81ed0c3e32a473bc86312a227541e98e51862e1c6e2e78d1089bf276438d8a5914c6295426f8dff8eda297226fca3309be394261bce591166208628c87ca8feb0f1c1a18c3689bf17444f189ad12da1d9c3b18dff063e254c4a8895511d6326c64a882103ca1fd45278df114320b8c1e983171bc6396407880f501e6084410687cb0a8a296c3f9845d17b2122438084df14a2140452f48218ec6187c5f8863b14be19c452d8a5108de2dba3fac5d11bfe25543fa83c712b21f744a9895105c6079464d831f0c3e278c4d6896d111a396428c87cb10420fc4735c2210629208647f88b10c3e0dec3f386a90b12121434b83610aed1c6e4ec88211cd61c6c73e8e7703da0cf416e875f125e2f34179892d16d61e741ad8e811d062af2742c63b15e612b43f24e83979a0bdc05f88b10a6a32a42c287550ae93a060f6833d179a0bdc05f88b10a6a32a42c287550aea39ca73fc6c100b2242238dc71b1cfb2b4c73dc76d159939e61f88d2d0442378a38dc71b1cef174473acabd1ce71db455b4e7181e229fc737c3c7171624a238dcb4b1c521c6c5738e6d951a37c4732ca9f1c1b1564518471b9c0638340f682dd0ec62f643b38e65063e2f3417b80bf0a6a14dc2df8455003e10bc6f0853f03361c6c2f5866b011a086a735c821149633f63b68a44904327644108a41147a17446eb8a490ece39ac5218bd91472291c34f850119f939ae18f861f05ba1bf43cc89531936325432a845d0a8a03c46834e699bce399e3af8e0796da2752410c9d910422af456985d103da267450989d717e22b947038ae717b2397e7148ada9c0f07b430f833d0ebe24bc4968bc9179a2dac31c8e071a59208616e88211cbe173c2e88ab31576187c0f6853f0ece117418f8ca911ea24545b78ab517b22a4455c869f188d397e72f8e6592a22752731ca03138e2c2a72fc8211cbe0c8c0f6861f05ba32a272fcad113aa255448c8a951c522b2c5ec8acf0a021bbc39682c3150637c46d4c559144d208616e851d067a36a42e88ab3130227dc30f81ed0ebe24bc5e48bcd116618e431d82f305ee02ac35486ab08460e0441087e29c2307b46544da9867a0b7428e875f125e24b45e48bcd16d61e743cc83d707aa1c046d48ab3137e27dc548861f03da) (ReplayFast.packedGroup 6 0x27dc5508599196624fc4358b6b06ca1e6c3ce8bb3052a17547914f658b1617446598bff0f39256e2cc8cb3127e2dac2a6895b0f393d8e0bf80ad02693d86108865a9ebf060478d4e99814e02ac1b588b305263d02002ce990abe0ad40028a3f07a60c8c3f8c9fb130a270c16e83830ffa2b1c7ae8945127e21644358b6b05ea0d9c3cd879d176605340538f2f03061fc27aec2dd070632cc3c084af16b63d640a8815b06ce3d6e17a885910dd3d662d187d111b11ff63ea838313f6261416e8cb30f021ff47abc15b1eab217c17a47fd895e168c46d805910be38e2002ce990abe0ad41e980050ffa0c7c6f3876714911ff64b489df05ba0e0c75d87fd0f3a254c4a88859172a21b469682f519660d9c1b2825f0396029c2cd87e70fd61f444138845102e07cc09a8c5500ea09023fecebb1352277c16e83830baa174c7a88945127e21644358b6b05ea0d9c1b2879b014e3a8a002c3231e9e157c16e83831d763b2c7548945127e21644358b6b114a34b471c82f512760d9c1b2879b0f3a078c05382950baa04d440a88171006210c06982410dfa1a3444687fd000a3d244ff8a031ea719bc3b14ea985ba0e0c65985851ea23aa43ce4b8b86262e2c4524f3790da0d9a75dc2dd07063aea765c55f05ba0e0c7a9855f05ba0e0c659859b1e6e3d443ce895312a2216464d886d114a0d9c7658f1a9ea7251449f885910d62dac4528d2d1c720bd41b383650f361e740f180a7052a175409a8815102e200c42180d304821a3444687fd000a3d242ad8a0e9ea317bc6594f4f86460b741c18f4f1d7736644a2893f10b221ac75d4f4f93e625f42af82dd07063d3c3ce895312a2216464d8b9510da0c5c659836702fe166c78d4f4f937627cc4be855f05ba3d1c7a6cb951de93d2e6cc8be71b1d3d262e985d505ba0e0c7a38945127e21644358b6b05ea0d9c1b2879b01863a8a7a3c5d30baa0b741c18cb30f02166c5ad87e50fd62bcc4838f470f36254c4a8885910da3c6c1b34f4785ba0e0c38182950df60d9435f886f10b224ea5adc2dd16b537ee6fd80d29e8b02fc17c4f438dfa2b627a0c68704813cfe259850a9e7b02fc29a89ba9e772f4c2fe4f398a6a2ab279bca0f1e6b155c4f74f33820a26f2798cd2d1c723cb60f18b049e4b113c2994f1b85ba38e417a87d1014e205c09a451b800e002c28d4e99856a0f4c78d8a3f1e423c9474c82dd07063cb43ce895312a221645ca82f50a5632ca796c2dd0706060c1b3886f1bf3216417a893b1bf13c967908a3f0abe3cb474c89fb130a0b741c18f2f1e4a1e6a797c2dd07061bec3838295158a2b041b2867110de21cc42c894b1a5a24ec3c081e119a62afa796cf21147e27ec4c289c30abe3c9c74cc33506763a62795c2dd128a24fc42c888d10d60d9c1b281d50d1a090402981e9026a3ca606482f89e4f0b741c18f2317663c964a9895110b22e544368ebf1c7232cc1b3859f1e2a20443f14f2385ba0e0c3f487ef102e3c8c65987810b3e16843f18b5b9c72098c5ad88549e470b744a2893f10b221ac78a83669e4328fc16e8383158e0cf478e892f125a2e544368b6b0f020d943cd86831e3f1dcc5614f1d8ebe2b1a78dc2dd07061664659893f10d62dac1b383650f361e742ea854b147225142af838306460a5442c82dd1a5a38e417a8f1503c6148440b888d10863c6634682409e2f033c17c4e818ba6175474085991966251442c855f070615344e98a0f15e6204c1918f1585ba3afc17a80c902693c4e47c88469e230cf416e8383125e24b45ca8bcd10da32cc3c08e911a5a3afc17a84af03c6032429287e30fce1f2c4248811107a18ac09a8e6d84820daa15ac2b51cda1dbc5314f0f8c3e2972786ca5f0dea296a785ca5d0dde297a784c4e70a153c1e4548af29e0b188c31087c69cdb0ad4736876f159137e655f80cd1bf2289246fc377078e0b7442a886b16d60d9c1b2879b0f3a060c14a84dd0bb71f4c46f85da9def20340c383169de72b143778ac29cdb39b47798ef71e07153c5184f018a2614543e34eff8ce619bc5728adb1dfb1bd4713c2111c4e1e6a77dc1dd04a53bde525832314960b742a68ae71dee2a341e383771df224a456987630ce619bc5728df715b53be65e68ef49def15346f88ae69deb218c4a883170e361e72779c76f05693bc62a68eec9ddf024c04b82349ddb152c54e4eeb851e0a64116480d862e365440680f89dd310dc3274ee7902a205c3e588431dcb3b1c1204ee39be228aa2fbc5f707e53b86221863e9dbf2dac6a54edd8dea2a125a2c135168a090276dca831d1619cc37a8a889db3262c36686d313261bbc4cb4ed7959e1bbc5664ed5950e1bbc5444ed39be2259a768c0f9062d3b3e6f88a269d9b152c54a4ecb82fe0c5a764c7270e4a0ae427d4ec78a263b16315888c9d870ddc0d383f29d83152c51c4ebf85ba0e0406782f49cdb0ad4736876f1ca93af600c801500813aee17a814d06cd3ae602282329d6f1a4c25286989d6b204c41f824106d6029c09a4eb3907e2bca758c6c51d093abe368864e9d0b19b43254ca783da187465387071d093a8616e83c706ee3a82756c1ed10be34b2755c1ed0c7d3aa64a9885905ea39be05f85349cdb0ad43b78aaf14960c8c73685cf0baa174c3b1854301e23aa47378ad30ce619bc5728b6f15b539be191899d1426)))) (q (q (ReplayFast.packedGroup 6 0xd34722895312ae216464d88e3007a2a7c280876907a60c8c77f8f8b1462267450982dd1c723a8418b4e4597ea367474f8abc9b3b147411280050f521e946ce8e4512a625444ac88590fba3a047658eed878e38861bb8e209d9714743d487a512a2254c42c89590fba3a044ab88e312aa246464d82dd14fe25d44f58a1d0ba20f4c1918317062a38a471c8207150a00f453d85011d4207b41108e8b17021cb2750c0f105ba0bdc69680bf014a0e0408f80d3034220142fe85890fa13a6630e888c9d0321b416e8ab9139e265454483c706ee0cd41f983f105ea34b41b383651c7206ac15b80a703c6396e06987ff107a1f0c72c82409c8b001411287a50f520b746e98e45078e0ddc19a82c30f3a0fc42e7888519cb150c64d8ce49c8b001411287a906ae29fc2e88d4a9ba72ae463c8a889b9b0f1c3ce4d9d800a08943d48d9d12b21f746dc895a9b3b0cec3d287a91b3a0b743ce879b176617442ea89bf13ee29fc55c83771b723e3c37d88850fd2216440b8c3f05ea030c09a4d9d8f520f1c4ad4bf5844a147416e80050abe0f4c3b78bf512a63e9c42c8c9b151a3a94518834d06460c5c0788769007a3bfc0918d0f15a52fd64ce8a1313ae147416e879d0f362ecc2e785d50a8603c47528a3106460c5c77a8ef915fe21b471c88811d422a343d9834d15ca1da437d86ef1dfe2bcc569883f03da32a417b86231e0a0904053836c92b7156453d47fd8a6a14cc7c380eb085e160c032877309d2125a243caad1de22b1a112c7fd14920894191848690bf1b143244487958e0e0c16e848707a62ab44ad8599196624fc4358b6b06ce0d943cd8d9d0f39121e5638a49090e37e455d47fd844a2fd44e1898513f628fc19e885f0abe1ff45518f1d1e420f5c1ea8f1090bf217c74c47fd8a3a0cf42af87fc9b3b0a547404bf59c8a375c2a68d9d044a37344a88b951966162c5fa4dcd9bae15346ce82251ba617445face5b090f0f4c75d851d07a63b2a112cdcd12a62ec41128a3f1c822b1a112cdcd044a121c7768aac890f254c5d88e41090d08965fa8dcd1f4a3e8c5248ae7044a38a456c4fad907a0902112ca4912a6216400282250f5a2a2c1bb8335169634b456881e11e6719b4369864a844b3ccc5178a4912aa24644a988a11936216416e8ae31f5a00f454e850107a60c5418b80f10a86151422e84ef0bd6064408f80bf05ee07840f68221044a2b44397847f0d3a3ba27d6c32314913e562c68f949f572b7c30f8ad09a1f02fc6874db9878e0ddc6dc4fa39bae3e8c6e64fa59b9a254c5d88fa514963ea67208ae69f4b157c28e8dcd12a6228464d885905ba00142d88fa514923e9c54587ad15c60f4c1918317062a03c454e85010a8a14d4299845d017e10dc23f822505ed3e9e19a8e189f4b375c7d1c953176239026e6c2dd1b9a28fc563833d13aa173c7d0c3d30a8603c418b8f9f96021d7a7cec4fd0d461c927cdcf870a693e5609685749b9b2fd47ca8dcc9f330b745e688b105f2034c0048131091e15ea6e6c3571b993e5e0cb80bc9f2b2fd46e9c55706ae374a7c9c1af1f231fa440f4f8782c602e40754bf59f0e2fd45734f8f85ba0ddc6dc83671f1b21b44414f8b83da2b4a7c3c5571f0e2a7a7c4c2110ebe2c046f14f878aae17443b78a909f0b0b747c24ea385ba0bd41b383650192060c7514f85870236327bfc4af0fc93df641f82409eef09041b64c3f85ba0e0461f44878a9a28ea15ac93511f2196a002c2b5000a28cc52b848714aa162c7ba8f7712a6254464d8f7c9eef295c52a8e9f8ba22752243c005056a278c4d6896d14ae28cc2af8f771d3e254c4a88c9b172a21b447f8f7d0b36167417183d31f061f943f18811107a3dfc19783171bc603d40798f63041208341b3836d0f862bcc3be82410c561c0424386909eff16742cd8f7f14313e0e1c2878104c60d927bfc3d305c6278c4b687631be21d9c7bf8a4f063e1f8c1be831710223d8c6ad4f8187ae0f545794f7f870a1e0435e86b914b219cc52f4f7d972a1d8c3b3831f07a6378c1088a5b17b219bc4cf8a5e9d3f001415a8f7714ae3a7c2f789d49ef71af448d4d0785c6341a7bcc3c71ee53a7e1e989d515fa3a7c5ca8c071ee13dde0028f7594c2391e7238a5696070844581875e9d3f1e0c3bf8385070e3a7a7b9c37d035a0fca7b8c2e31de93dbe4f280150032005c4674e9f94ae174c2ea89e3135a25b474f8af30fca1ab46b04e9f8e0635863b98a5c800b001415a8e9f064635826c3c5991b0d358600282b51ac23a7e51f8a3d1bf30f4c7b24d61800a0b7415a83831ac22ac41e98df910aa2df44358b6b12960d9c3ce8565196537e61e98e991bf22a8c16e838305ea24ec05f8abf1ed224fc5b5879b1d261d8a6fccab105ba0e0c2c88cb31bf2251274ccab105ba0e0c5638e9f0faa32cc7b6885510d63a627b6c38305ba3dae17a80bf1ed332cc7b3c5850a693d1e497892d10da3a665b583670aca1e7242fcac710be2b1c3ea83831a5a078c16e82f51c722b1c7568ab107aa0f5c4fd898513860d5c48f8cb3095e165c3f287eb15e6211448385d719b23a647988e590d7e1be46684e9990da3a626b0c005056a0f4c75d8f65130226fc4fb8e5b1576358442a8b7d16d6252c7a3879c9ac33d947b3893b15663d94754893f16d635827b3c2dd07060f4c7b28981137e) (q (ReplayFast.packedGroup 6 0x2954528850107a633fc3f78f5f127e2dac3cd86ef1ac133fe37d82b919fd3d7e7a78f510fc63d6e2cd86b70efd3d462ce83870f05269e0028dff0ef61efc1128a5f1cb6295c5198a510a020f4c3ce895312aa326c64a8919134e1c943588a590ab228641a687690cde296c108865b0cae11743ab854501e20c724d3ca5f0f3a25445ca8a5714a21bbc37a8a5d14b6156450c834d0ed219bc3b989a69e9f0e147a5c6b90f0131b65ef86b118da2ce27a4c233046209941644f458d5e1e026ffc22514ae00145318e5b0f521e9452f8dff0ba21dbc52a4cff99fe1e6a6ffca4f1bfe295a7a0c2eb06cd37fe1e3879d12aa246451982c314a2140439686ef1bfd3cbe337864a9e570d040d683f49e5308446f14f218c52082c32b4e5b844a298452b85571cb53ba62998ebb886212d422a4e5b844a294270bc8910fca07ac6ae4b5d83c23ba246fc62b0f951fc605f85388be7029407c422585ba001411285f3138626144fd8a3f16ba2b241c18e170f662a041e383350fe22a8c72d879d17661e6c7978f2911be251449f894b10b221ac3ee8ebf06ce0fcc0c18eb59f2206c246fc9fb066a0e0c4e18cb30f02164434e88df12522d0c55f81e11c49396e19a838305ba254c4a8895910b22e5443687dd1d7e32cc1b383f30b22167c0bb8f1a8fe30cd41e383830a3a396c2e787f10a863c540788d1e9cb70cd41e3838305ba396c3ce4e178be600141128b5d15920e0c51f89fb130a270c16e87bf158a0f4c75a8aa31e421e745d9879b0df63ca4512834d1e56251449f885910d60d9c0c18af31d7614444468e17157e3a4c3b44f2b8dde2b0c65985910ee62ac2794c38305ba0cec750885516fa21ac4a583671966060c2c88f229e432a8c1c18951172a32cc3c085910d423c7c5584f1d83aa3d0275ac3231d6a14741c182dd0fe23c547a68cb29e2b0b742c285650a6a0d9c05f8f5a9e23216417a4eb58a3a0e0c4fd898513860b743ce895312a221645ca886d19661e047c1836706ca1a7435b86a10d6205447ac87e70fd6016455f87e3026215a44018845115a22340ea82410f8601e43138ac10cde192c0f08b4306763e6270bc1ed1e523c12707c7eb108a0e0c16e8e1697eb1adc3924b5d947e27ec4e182dd06ae1ea43d28a81158a0f1c1bb833516ba2214441888110b221b45b58e391a5a0d9c1b2879d17332ecc3cd81e303060a545a2caf30dde3df22f9cb991c1e2e645a28383044a0b7400283d31eca3ad452387b3146e2fd43ce85cf0a8603c419083171a3e2bfc2f9888107e52fd63d98a370a3a2fd275acf65147a3ad43cd86ef1dff1dcc5224ecb972a218a75ac96913be0e0c16e895312a221645ca886d196636643c0836706ca3e0c2c2859b0d421ac43f387d10fd6209c40b88451d6a04d400380a703e60be275ac075048214d40e58f4497332d145cc83d305ba3ad42cc8cb3172a0c8c77a4ebb85ba24fc4358365052a0d9c4a288591dce01ec3f48af3108a205c79585151e0204d40f18f169d6b3d947a78aa09d53114c3274be797ce32ca750c33b18693a065f382f49c2f2d0c7af8e8097332d141c182dd0a3a2e6475085d10baa0f4c75a83231d763aa44a2893f10b221ac17a8e1706cd3ad619d8ea905ba0cec7a585d1070625144a588590fba3b9c7b989eb136a3d22750c3d30f3a25445ca8eb4973308945a280051d4217542e8838305ba3b2c1e983231ea23aec4a2893f10b2326c43582f5062e0d9c05380f917323d8a778c2bf0d721c9a773c02700520be2765c5d50ba21ecc1c182dd06763d2c6ce83d31ea2251449f885910d60bd45a18e3906ce0d9406181e3026a205c4218b6b0f361bec37782409d8715644db47fd8a8614d405b87fc9d432d141c189d512a6254442c8b95196616147504eb586463aa2751c6fb048221143f58773140d13ee04c84fa9d430b7429a80bf1d3f0c8c17a4e8186d6078c1204e5b92a6254442c8b951ed5391605f8f669c3319bc3b44d9d8ab22a6a5a2cb451b3a383e7608a3a9b73048c0928169038936765a28a4b1b3a17443b78a3c9b3b14745a28005044a292c3d48a37078e26a44b4879d12a625444ac88590fba36e46ce8a3d05ba0ddc1e3886d06ce04c409683650642328469682f50522073c12f8e5a9b3b14742af8bf5864238625a2c225000a2fd45a28d9d155d374e28086f50e4936762a58a9e968b0b743d487a5168a367472283c706ee0cd416183f1110a220c440885910da2dac17a8d2d1c720d9c3ce879b176605340f181830ba21bec37789bf13ee3ad45794d9d85ba2aac55c89cf132a282c5448dd30ba214442c383c706ee254443688b106ca30c47074b458abe2d144a9895112b221b43ee8d9d1dda39126cec85905ba2aac4e7899515120f1c1bb83351d860fc417a8d2d06ce0d9471c82b7014e078c7738f14968b157c16e8d9d1d02175472283c706ee0cd4161879b07e21bec3778885110621644368e3905ea34b41b38365014e05340f18b449d031e741e38e459d0629f26cec55f05ba2aac4e78a0b15120f1c1bb83350f3a1e6c5d98ef5179a21b475f8ea297eb0b7428e8bf51b3a275c4ce8abd0ba2391454683c706ee0cd43ce895312a2256442c886d0fba34b417a8e3906ca0d9c6dc83f103c604b409882b71cb539165fa8d9d157a1744112851d000a1ecc5728ea51462) (ReplayFast.packedGroup 6 0x140e16e83d30646140c56781ed0f6a0f4c16e8767069a28b477c82dd05ee02fc0668faf1555140e3da85cf0eda2b743b1866f0a7e2b5c22e86250dfa3502138c1d7000a09c42818ae519e62a32281c50319e60d5c61f8a831a96254c4758e2f8ffa3932703c6150c3613942864c3f99e61e9c3178c3e99e70cd47bb4c3f9d1a1d8a5f8c55314f91f262db8e2e8a072a241e38377066a1e744a9895910b2326c3ee8e7884e3075c002850304e21f2456981ed0f6a0b741e9832313aa254c42c8c9b05ee0c5c3b380bf01e20d3451880cd155e14d429b8de10b6a11523e4c7b51cbd09c63e489d512a625444aa895911d6216464d89190eda1ed416e8b990dde09c43fe8fc313122a544e28ecf1f3a0cec61f83d3062e378c3f180f101e608243e18bcb1cb22aca5ccc7b5159a3b8c0f6832305ee02fc0668faf15511ff60f68cf28f9327543b78953193621644ac895512a21db431787b50fea24641f487c904e238a437782dd152e280c4c689c7156a3e7472c83d306460c5c6f18e8f01e6082461f8b048feb1ed47a947c99c522b52281c7b507d22b944ca8a0b15361db456e8b931be228b419d804513aa254c71488eb15ae19bc56781ed0c3e1f24220863a83af075c5258a49148e140c51b8ae9078e30543cd86ef19f9140e0eb8a4912d6278452580050f5e28e43fa85cf0a06154451d47f59cd229223f6cc4b0a8f2edc63f41d783ae392416e87f4893f2e6471f41d78ffa0b7400281d7093e2b9c7d48a9f1c0e0cf449685cf15fe157451881bf0c2a186425e83d3062e143407884e30a8d127e002849f0b9e1fb44cd8a11153a140c5f88aac9f9307b416e8e391d7e0bdc3f280c91f223c147e3cb11108d2fc61918a0f13a6266416e876d0ede2b7c55d86ef0bae17642888e6112a625444aa895910b23b1c446886d123209c475f862d1f3a38143f287e70f962bcc098823b06d9140e2db8bf10a0618543088faf0a6606fc07584bb003a11523f6c33d0ebe24b45b58e610fd93eee54a855115491fb619e875f126a2e847dd89af125a2dac4978bcd1f8e1fb457e833d0ebe24bc5e68fc7125a2dac7db84dd1f9217642a88fca9f9f00d401c89c51f9b07b41184fcb867a1d7c49a8ba1135e24bc5e68e9105ba22945e48aa513763ab457983810fca1acc2208eaa9f933f1c2a8876f15411fb616e8bcd114a2f244db8a95151e07b47c882f70a4e1fb44594fc7867a0b742db8e7b1f8b07b473782f69f770cf43af892d16d639847dd4fc38132025c3964fc18aa22a827ddc5cf1f761db47dfca990aa22aa27ddc5b71f76027405086169f771db44c98bf09f6f0f5471ec6fb0f352fc671e8503173b1b745ce49af9dde07b44ff449f800a127c54e89af15a207b45f8849f1c0526be3b68adf18fe2564138876d15be1bbc63f895512323e743b78abb05ba254472c88b110da254c50789d313323eec4d78aad0a2222343168fb706fe1f8c702868f0f8604c41b649af9422266c2db8faf1c7a1a7436e86df0e4a26bc27b8fbd82d2186a7ddca1113361dbc55d876d15be283c4e9899909f21224392869d1c7a2ab4288837f0c5a223271ec5b71c793ee647586389f6f0b741c0812d06d61a3c2bd4fb58aa22a527d8c55d145511f623e8fb09f4300bc019897f0b6e14ea23ec09d014211f430d41d795c62b9454d833d0ebe24bc5e68fb303ae2b3c19e82dd03da0bdc05f8faf1d3b154455547ed8c42188c7d041d7867a1d7c497892d16d624dc49a8a0b132a273c3b6876f15ba2ae42eb85d903ae2b5c3b78ab90eda2b742e78a0b132a273c16e85430a7e03c42348fb5155614443f68e9d11653ed62db85330c2211442864fb3893e2b8a3f6c51105ba032409887ec9f63027405086189f5f16dc29a4fa78dde1e6a7d2c23504620a2c164437f8af615cc098812d0b1e2c12138c37f03d20afc11c86a504e13c5e16e83811e2d3e8616e8e391d7e0bdc583cb070fc53e4622286b31d55396e21b8c4a8ffb0b740028e5b1c921fd63fa8f911f42274c5078a8b078e1ff27d0c5cf05ba3e827d1c3d31a253e4672482dd15c6273c4ca8a0b15120f1c1bb875f125e24b45e6886d16d638e461d82f506ce0d945d9879b03c6060c053814d052a01ec3f48af30f8e211440b82411cb204d23face4906ae1fd47bb8a8b0ebe3b7c4964f77878e38fc715879c9ecf157453d47f595c61fd45444e5b85ba1ebc4eb8a1315ce2b947d48a9f067a24bc4968bcd10da2bfc5b58e391c0e15741e983171bc62bf41048bb3030e0a64377807b101a21140568f769c0f381c7d44e49867a0cd454547fd8ffa0ddc5ccc8851106220442c886d16d638e4696836717320d9271fc3771c7d37fe53e89291549358653f89a792522aca3feca8b06ee3922002c357000a08945198a571bfe396c4d387b3149e0f1c6b085cf0ba229543fe8ba3172a3d9a3fec5850b32294c29a85430a6614fc05b87fd01fe039408b81431f32160c2748bb49ecf0ca47b84d618f66293c1e3837d14ae28cc3ce895312a225644758c95172a1f745d185850b32162c5298a550a6610dc6b08f911f32296c3b486731ece29626b0c3c714ae3e447cc8a5b0dfa35827ccc6710ed13e4618f8f8f8bf60fca7c5c3411ef13d9e30e8b610cae088411183f0934f37fc11289e3135a25b452b8a3314be269c2e885d50ba6))) (q (q (ReplayFast.packedGroup 6 0x7340f9400383ae001424f84df16b60f4c191800280f30e0c16e8b9510da32cc3c08f4f1a2e0d9c35b81511eb1000e4c18b9917160e0c16e80791bfe2e645c5800310aa33ca001ccb30b423d3c2cf87eb108a0e0c3c086a10b220b744358b6b1c5e0d947db8003048133ce5cc8d0f196501e603b807300f2175c7934b999716260c6794b8b8eba0b745c5498393060e0c4ff8d6114063d4c33787b513d62e64442888310b22e545a1878103c2334a6b0c6f516a23f0a679c38305ba17b46798d611bff251449f8859193621ac5b58b431c720d941b38fb70f36078c0c186ef0482211403d8037062d35861c18cb31eba345c78a89ba99e7175c5d98bff1eb930063da8df096b7137c1e98a0b132a273c600832307060b745ad8945127e21644358b6b16860bd471c836506ce1e6c5d981e30192060c14a87f300f61f2c4228ee496b70e0c16e8cb30f02167c2d08b5b0fd61f944838cf30d7e24ec42a886b16d60d941b3879b1766060c14a8af299e70b7461b88591d8e0bd40648f30986f21bc4a98d6098030c8c5558a0b132a273c1c182dd0bda30044a2893f10b221ac5b58b4305ea38e41b283670f362ecc0f180bf014e060c14a87f300f61f2c61f8845157209042b78ec498032aac5058995070632cc78a8f5c89bf0e0c16e84df19e60f4c3ce895312a221645ca886d1dce32cc3c08f4f06ca0d9c35b86b10d42054461b8323180130de035806d00de27ac4ff87b51c523d4c7314c0190b20b741c18b4303c605447738c9b0fd6211412082911bc52d16358872e89bf0e0c16e85ed139e265450583d30f3a254c4a88b9510da32cc3c08f8306ca0d9c1918151095e1fac48387e710b20e0c16e893b16860bd435f81e3014e1a1c3e58c371d8e3d6224fc1d7000a300419183d3093e37fc50789d313320e0c16e84df0bae176468b8945127e21644358b6b168638e41b28fb70f36078c5a24d178bb2175c1c182dd19663d3c2b285950b2e0d9c3f2887315e625647db44df893e37fc50789d313320e0c16e8abb09be251449f88591c5e0bd455680bf187d137e24f8dff141e274c4cc838305ba17b465987811eba1adc2d08e2f10aa137c0c1818706ce345c43744df87060b747938f1b09be3eda717c38305ba21ac5b583671f6e2ecc0c18f229c1f1ac43924dff87060b7419e875f125e24d44968b95179a21b448c8b6b19661e047a78ee705e63edc7c286b70d42078c6ff836506ce1e6c7a381831e363a8c4fb4dff9f0a0b741c18ee70f2e3f0c3f18e0f107a15947364d6186ca1a0c3cd449f95c60cf45058995139e0e0c16e85ed07a6127c42a8b7d10d62dac4a5836506ce1e6c6598295030615947938f5c893f2b8c1e9833d0706282c4e782dd05ea02fc24f8aab067a30541c1833d05ba0bd40648ea10f362ecc6b08cb3128a326c77b4d61867a343e16e838319ff14ac17a449f867a127a61ac55d153530060eb838305ba00142f68fb307a61e744a9895117da21645d88b9510da32cc3c08f4f06ca0d9c35b86a10646054416e83831dce2d0c17a875f03c6283c3f287e30fa222dc41e8805048201d403c82b919fe0a4478d804704661644022881a969b16542cb8e04924724fc4458572907321cc4a5481b826204b40694809907211fa24fc5350b0a09c63ea8cb283af00140eb82711496291c24f87a705ba1db452286ef07a61e6c4a98c9b0e36301c18b47c9837e1852346c3371869127e523849f146e0ddc1e382dd0f3a2544436836712b21f744a98c9b10b217b419082f507e602fc0a680a702ee3ebc51d80cd0362206c4048ed08a0712ec286449f8f4e1db45228c7f12a6326c42c88eb05ba0f4c5c98767063e0c5c0788bcb147a127c51d851116aa2234521861f0cde290224fc7a70ece0c7c2db87c90a66396c520427183ae0b7400282710a061a344eb8a1315ca2a341e38377066a127a346c9230f4e1dbc603868d10b62f34588888317322d347178a8297330f1c71f4b4d8f4e3d4c3b78c070d1a21545b58b6f15091a363d382dd1732175c2ec868d169a37fc2888c01078e0ddc4948e3f05ea3a844e289ff110a22040648c9b16d620343cd4c0185ba22944f589b5150607b47e482f710162bcc7c080cd019203e46758fb6969b0b745a6837705ea02fc7d74b4d9506343c7d7468d8bb2175c71c87a705ba3d4c6008b4d0a2235841e383771c7e34b444288831102078c446886d16d60d947db879b0d1a1bd412089c714063aca6b0cf53150a1bd41e98e26969b29f455383c71c7e1bd45a6888098030b743e4c7a70f921d8a5ccca7f1ac20f1c71f8f531102300455a492395120cd41bb83c71416273c16e876f1572175c2ec892310aa2f344358b6b11060d941b3879b07e215bc14a82bd10922bcc34681d51ef9248e3d38763066a0ddc5058995139e0b744948d2d05ea2b3c0f18f530f922b5c55585110192248c10882b71bc62bcc43187c70c4e22ca281c7b50a062b945cc8ad303da1ed42e782dd1be21d9c518831f07a6394477c82f69ca302fc0668aaf0a7e393629a85370b6a39262178454987f169c29a4b999ea62b6c1e983231df9140e281832305ba0f4c5cc8953193639425ccc2dd187e0f4c2e78afd0dde2e6442a8aff1a252e663b68b98987f1ed460385cf05ba30fc4a98c9b1f4530fe3b68e6115fa2e4c37a866f15a9) (ReplayFast.packedGroup 6 0x1bd479187990cb6129c767452b80260044007852b1a7d406e26b857aa0330f6c18b9017830e1e7280ac6bb1d564046255877e8a5714ac8085013814e04ca808c3270ebe24bc5ca877f0026004400786a70eea235a295c32703da0b6c3af892f179a14ac17b500587263d2a801c3db1fef03d418b4ff392c2257401187990f361c940c483d909f213f45854fe39fe6261a69fc77111c921ee1cc87d110f5233e4678d3f0026004400788dd11ca004c008800f200a234a769c0f1023d34fe00780110026233c4728d3f130e3b4c2a78fec9da7003c0088013119e23943d48ed29a7f3e84008800f00262de47f188cc96f30d3480848cf92e6233c5bc896f1a7e400c4cd4d3f96f234fc4b74fef8b3e1dfa69fc02f002600440078031061234fc1a38fef12fd2de61e982e312c2257401183831fee2de417a885510b22dac57f886b128a1e6c4ea8bb3062e36541b38f8319661e040c387ef095e05443f14b7987060f4c171896112ba14ac6598b79128a24fc64d8b6b10d60c5c5d98367014a04240bf880c8a57004c008800f0b0a14ac4865011805e00b47364ff7805e00b418f83251fed233e4b980130022003c4c39011044a233a808c02f00260044007803120060c2446e83470ab623321fcc30907f20c2a807c421091940364348318a0171f4443d8396a00700bc0189002a0131d7c424892c974f08441988ba70ebd401e1d7830aa00b15442ab8fa1130d400e1a48308a0031c9423986549fff1bb43128b889ffb0a8c16a4d9187ae36427f8cff107e53fee1fa815507e13b664c58ed90c9d3fe637c85d30f313f2601980311f913fde73689669feb0f646ca879a9fe7004c008800f0b0a1664486cd2f12193fc60d080f1005e00b4086811f12cd3fbe2aa88cc98fb07b463e875e823b066408e4fed9a7e24327f5c6651fd319a4389821a9fcf0d2c4668fe59a7e25fc7f1c55312f53f8607f81c49fbf188431187c29fbb07b46b04fdb92321c9a699cd331d553f6637a8d5e929f253c17a4fd78586249a7eac7b5179d3f4e1a589669fa3049c091818d03893f2e222843d16093f2634e86b10c9e262a7d9c849127d3ea60c881c499e307bc6784fa38da21b3c0344f7d86963dde07383069edb0ed41db80689ebb0f0c79383169e6325143c04f279166218a791c72516ce1d7a78dc291039e08fa78ac38d066a07b47714d19879a0b6c68c8af89dff187c37786371dfb320477ccbc912293bde30f8fc70ff9385e0238e17116d3b9e1c881a907ed3b8e47588591b6718e468ec75705e533ee0c881c098db3f1c31b4899872614a635e8780888f188c16f88b2883f1ac430e86f518da1e6420f865517f2347447a8c95005612ac5e48b95122e2ce43c08fc30e4a0574135805917a617c445c8477008d107e37a8c6d0f3218743588cfb09b236cc48b891511d62e5431b877f083e111c44c8464888f12ac4488529088d3b3e01d8ee29b671bd4636879909b233ec01d879b1d9e062430e86b11f861c943f787d3116a22746d986371622251c3bf8ee5894e17c40234db389b2107c2324c6d8dea1874358895312a225544758c95172a246459c863717d22f7c636877f0f023f0c393826b039212ac145815d0fca1fac4268829058a2be40f84cfb8dea18743588cfb0f32254c4aa88eb123236cc31b4cfb8dea33ec37a86b11dca11cc3924ee580761bd430e86b1122e245448988eb172a2dac59c863717d21dfc3c0879b04d611040ae8ecf1dc71f947594cfb8c3a1ac47e18917122a23ac5ca863719f61dfc21b89f31da316142994ecf8dea1ac414b828d17be23cc39347f9868e1fe2762c19302053ace26c8ead83122bca751c317052e0c62747c0c305c20bd25d2c5350a6e05cc5d24b379bb62cda584c62516113a362db86109cf3005c00c803e9cdb06fc0934e698bae2fba72fc5531539396e19e8eac9ca31c2c3334e3f8aba2a5271ccb95179a3db241bc507106d38be3b98d310b0538a62a284ef176937fe21b85329ac30bdc5b98b609a2f11446764d0f8bae1e623f8c4370fe133fe284861a99e7102430d4b998aa229ea5c5c5110ae9260e05b80ea893f28c42ae8a9e83af0b443a741d58b6e169c55e4079800a075c0018a4707a626a44b489df07060b7403c81d51492127c3ce8fb70f362ecc37786f5148a290c4c18945127e2164435836506ce060c3f4807b15e6205c4228b5b16860be478b831f019204d4288888d1e0a3864520449f870625445ca8cb30f0216443508eff1479075603c849f171607544a24b8b935225a44ef838305ba32cc7a7859f0b421f945c588591bce33fa5c5c86f12a60d9c7db8bb303062bca24fc79d12a607565d884de80f326a44b489df07060b742f6849f1492075403c89511f6e1e6c5d986ef148a260c4a2893f10b221ac1b2836703061fa403d8805108a2d6c5a182f9063e029c0a680d30ece0cdc3da8a3696b7072c12f8240930726a44b489df1a2e1dcc51e41d592d2277c1c182dd0f3a254c4a88859172a21b465987811e9e0d941b381510d6e1ac47ac87d10fd615a44028829111a07540f98b4305f2044c40d449f935225a44ef85ed093e1e7403c892f09bf379c3af449f87060b744a9895110b22e544368cb30f023d3c1b283670d6e1ac40a887d10fd63d6440288290ad222340ea81f305e60be419f881a839b)) (q (ReplayFast.packedGroup 6 0x30ce3588c32a0af16443bf5055816e1512829c03307e5414616185010e5a413e48b904d992a3222825cd510b322454824cb9519cd411e28084430e4a3be431b4c879782321a822c3231a6d410e0738534a08318ec3ab82f6a07f285420f8a0c985f07b46178928a07b1a7c348503b9a3629ca81cc171184200740764f8d87860b8c4938f8d06c940c6184830502de40c281bc305206b0e841d18068a0670c24182864b0c9a05bc2619031850601a271ec28d1c7940be3bf87830d6e0e1c3f1502d915e255a815c69f0f8940a6262817300d1208628b8820a04f1c442f184f49bd315ec2b9818102a237a2812c795204714e4323830aa04323ac42c8d1d0c75319635d8c648bef17dc2f787828bef252c3ee85f69fdb1e6c5d988bd051e2bca7f3c02b005218fa7f1c01305ca1f2a7e9c05912121afa625c6331a392c7e3af8b1f18953f2607080e902893ea616d832106293e8e5198a5b14be293c6fb8a4c966f0b04585400f801e2cda7b6c00f1ed939e60078e78973b003c5ce4f01801e3e8a5d2c00f17493af60078ebc9ba3003c6e84085801e0212041c00f010500fe007803e810f003c0434041801e0102021c00f008524f6007893c9aaf003c6ab46e3801e1b8a6aac00f1aa9367e0078d9e9a9f003c6a74bc7801e2f1a1d9c00f07652cbe0078b2e961b003c5864069801e01a26bccb9511661dfc6cc84230b3616646bc4ead898611526e4c4550a7134be25a849484a709cc1294be782d2105a0e1c16d03852c7619382db163a1d7a4e0c4cf1d59266e100830a932f1404667498f801e37224bfcb39123625fa4c5c20f1dd6195a4c3c1eb12ff0794582497b83ce0b7c17b497797ce2d0a4b7c6bd071e1e024b5c5e90a85258637a872c92bb17643ce48e5872a032c17d48dd8dfa1e6a466c4390c4218ea460c5070e9122fe1e88b0a917b05ec0be879c90ff0ab410e452b85860e346af43a587e207463c08033972a220a018c6f50cb500be0db8612805b2e5457c4021852e0082011c1d103920bca010c28b07e1004e1738515116500460528b04801f003c0088013005a25bc01982e3117a0e9447288bf0a5625dc0178031079a00844c3830906163f8c1ba8783128a252c5d887dd0ebe0fcc4cd81ad1fa500860078011002600b44b7803305c622f41d288e5005e00c418583750046008443f8fc90f0121fe2958977079a22fc4a587dd07e20b0c4b54023805a25bc017803106160dd42958977079a003c008801300660b8c45e83a511ca0b941738757117e25844ae802310fe1e0c4a2893f129632545d88b6b0fba1d7c5d9879b0f3a0fcc1f8899b051e05f43d88bd9131e2bcc46087c70cb211844bd487f805a25bc0078011002600cc17188bd074a23942c28d2f12fe164443f8013001e0044171877711790e960178031074a0c2a019c52b12ee0f3401988bf805a25bc18f89c0806700b44b7852b12ee00bc0098011001e00c446e886310ce326c4348bc9118a23e444289390ebe266c184830b06960dd445f88cd07e60fc415b82c3057a06940d681a9132e261c4c787b117b22304019898b0c3a3fb44b0895d0046196432b84db15e61f942228b610c6e07942578f01022214ba019c033006219cc32648dd802600440078fa9110a2ec47f3875f11b93f9e016896f005e004c008800f00623f9c1844ff18b221e0a7f2c7a517b13ea618b802d12de14ac4bb802f00620c2c1ba8ff0931f00b44b7852b12ee00bc0098011001e00c41858375117e0fc410882c3131e265c7d0c7b117b138de1618df58a021cb24b9c3891c6d259e1c482f304cb09941f840618b3232ca016c52b1fca259c4b98df501fe0184016802f023e3ea42a14df5801e00440098df511ca14ac4bb83cd12e6261c03081c51fca259c16d8321005e00b408f80f1062e326c4a9879d0ba21dbc43f4df58a5637d44bb4f5d904e07ca76cc4d90ca925ce2958977001e0044009897311ca37d61c68fe512ce0b6c190896112ba00bc01683cd1bea0c5c078811f03420fcc442888110b22dac17a879b17664064052880c9beb0e344b0895d0046218c64d8b95179a22144a98af918720bcc7f983f30f3a1e6c5d9826d095e055c147817d1615264e3ad82111be925ce007801300223b642ee887f1f4214442e7852b12ee0f3416d832112c2257401187710eda25cc4c983771dea2f3443688b11cb222cc69683650c5a097c347837e9db314ac4bb83cd1f42003c009801105b60c843b8876d0ede150c4b9899310fe03c428883171eba326c30f89530f3600cc0188ed8989f313c18b501f871a0f3416d832112a6256480ec85919361f74179831504423fce1c683f09e5b07a47964d3f8b9e13dc3084b798f3a2ecc2ed48d3869e1d9a467cc2f05ed14ae008800f00263fb4295899b0026003c00888d30a96154c4c38b7912cd14ae467802f006214ac4b7839b0615235e3778b2a8a57233c0098011001e22fc295898b0ee2235c472490d8e021fba46bc32705b625844ae803300260044011800f00621d7c4978935125a2e5448c8b6b15fe406446b898f0c9a19b4327897b00421a74802877f0f0216141ca8ff30df2365457987e50b3e243246bc3270ebe24b457f8b6b126a23e44978b9505b6258401980130022008c007803104220c5461e83d911ae193c34e86c50efe1e0401083950726) (ReplayFast.packedGroup 6 0x16e83e805f2142114c0488a01213a19bc32590a30122280433785cd00b6023c0fd85350ed20d3407550a3821a41f402f90a108a6173403e80810ee617ac65d50a1821a27f40488a0120fa113c65e509f9ea23812575ce3d15d542060488a010d3a1b34840509d93c2284284dc75718e1426600d80eaa12f0244500869d0da6420283ec10d13fa17342998cbc93eb41f44fa5081942a00b60169080a12b1f944e05081a10227d2849c383129d4246066832505e9423e1be8fd6a11b174c5f7508b9da21dfa806c3830f0132ee29a80b70a8532e61e68fa8970309ac133822c805b00b465c49e1821a155c4fe402d93c204344fe89f1005a4212590c2071701281632d89dd85b611f680688fa813b27740868cba805b17340488a0100fe01f40408ce31ede00b45068673013627b457c838d066a251442c853505b611f204dc7b31c3900b6040807f00fa338c7b78091140227c408689fd013a026c280802d13da0d3409280f10ed219bc50286f50e4a245c64d82db06462c82016cd27005a2452843c32303da3aac5b98d2ca07f076c1004fc581ce14e278ac38d1e2a3cc260fcb11183d36ce00d80ee99930f0c6374cb797922f346d94c8f87e60fdc14682c6991b0b6c18c4c878c46072431c492b8e0e1e6c14b8c908123321c4978bcd010201fc03e80911ede24ac508810d13fa153464789f519920b6c7e289e0990f24ac508810d13fa15343af8cc913e902464958a11012227b46438c8d13e914a61c28528991b04344fe809d0136156c65b4c87991a24ae84089f50b9a02444f6862f00b6017c81f892b0a6a421c3d4908b142a321c040807f00fa3dbc2e685350a6602fc21b82db13c207b475583230855422e4f8810d13fa42044fa908999c642162ac89dc978b0c645e28230a07f42044fa809113da18bc502903f2109421e6f88bcf01d524ae00e892aa10b173402d805f0a6a14cc6f88bcf08aa420e00e80eaa07f02444f687a90f6640fa840c9f120fb04342a589fca0f733143cd4fe5821a01f4040853f0ee617aa686c267058d33a62ea8c9987a21e72648c61d0cad321e3588a0d0ce2343263dc6a70c3e315431c89a186ea0784182495f8b1634a2363c3430ebd02464f083290d8e1ba4502809119d228424a6c6b50fc51ba61e6861d04222f0432b40918d8e02444f083cd1fca28343b68b510d3e2822363c09113c20ca437586e912a62ec43af8a110d8e281464c8a0d0dde3242363c6f5141a1e9436346e998f602464f08329079a04344fe83e90142027c03f807d01022854374894d0d621a9c5068a0921021d343a787bd0ce21d8450289f10c3a084464387050e0e02444a98d7520f502461e689a1013a026c048895f19363254638831b0cb20b9417380f108c204943e589dd01ea1fca643c671190e28124a6c6e9142a27841e6807f00fa0fa408689fd0102399c4fc907d141241fc50690830f3625445ca878106fa2532841c10d0142027c37586fd0e9a1d3c50286710f7941fe3778b50a0fb01f403f8081021a41fc4fe4b5196a23202374ca150c5e017402f86e900fa01fc040810d13fa1a7483e50818dd61c2c3cd8a0512a61874826507f942a41f6733907b8ee627e2733c58b180a35d263dc10d18f627f26bac5d117f9348e21984569a130cb4674cc15181532f62a589f4997328440868cbc95d71bec396410d821a27c22e2c15707e511f605f82f501ce2792086c47d13d232e40868a11065a1734050809d0c26173c733410d8b8a285465c847d13d20df42e68d2313ea028404e86130b9e0f1c29a89d505c6254c4ac885919361f745758d75062e04341f94aeb87d201fc03e805d0102017c5758ce888fb32e469189f500fe01f4040907d142211f419589dd19c633a61908f6e88fb02742e680a11a4627d483e8a110c26173c2e28a151a1232e403f807d010214d405f879912a6216483d85cd1a4627d429a853308fa1ec42e2805d0102017c0708ce90a8a1dd45da842f0dce023c22a81fb1e5d35d6040807f00fa348c4fa89dd19c63dbc2e6853505b635d283ec5c5142a342465c85cd1a4627d4050809d00fe01f4040832d0c26173c3cc895310b215744ee8535017e039c83dcf6f20f30e3483bc2db05e9342623e85c5142a1bac3ba8a090dde1bf45068a050f62284483c85cd1a4627d429a8d09017e348c4fa807f00fa020407390771edd41e6050809f0d3a1a9c3a6866d140141de2e28a1519720e3419682db129d32e623e85cd1a4627d4050809d13da1ed43db8a11141a184c2e78cc90ebe24b45b58c7f13aa32e283ac5970b2a1f92839c0451905348e69189ed08fa1ed46465071872241662d087829a47348c646cc8d1421348e1e6809d0b9a028430985cf0f3a25445ca847d0f62283404e85cd0142184c2e28a1500fe01f404085dd1a4627e482c8a089a4702742e680a10c26171450a807f00fa02042ee89f90b222e8c6914b37865a0c6a15dc2bb166d3b4e05f8ed2a0df19bc3b2506d8df636b2835c6b90f02099c3935069879e419e383879a975b01141a08baca0cb0df43c04daf871e0fc2498c4cf09ba1c922e2c0a1013a171423e87a7142236bc3d789ed079a24c22e2c5ab0b8924c63d789ed12621e726a7c309016e353a831c26907e141860d283f2a0bf1a9c31c505d8d761dfa82dc5730d021e6282cc59119cd))))) (q (q (q (ReplayFast.packedGroup 6 0xef2884c03d024d441e0f68335046140f63db903ca20b32445b4875e99ff1edc67f51038976130430d4a118c4a284286bc06921aa435a880c2eb10913b4621b8ed0a1ff03fc63e41a7834e0fd26fec12d1bf943f6155821a9dfb1ff434f8efc907320e41b340eb8a6e26ac07550fb8c0214ca87cc467008543de2aa8551143d43d61c683f2a1e7119c33550f18a1a186a132c265057a08d2877c7170e2a31f2876c7110e2631f2875c7510e9209f416950e9904e1f9a873cba1046543960d28b0a9abf0b0c6af50e388ce11a400a80429fb71a847ed507586fa3dcc83a8882a1c301a486fc4510a65437603281690a1a184a86dc27905a940c68518534905707f4818864e85230724148825f1055238647085fca1b30a7c16a490d8e06243286bc0e3060d43561d683ab00d13fb61c6802107e20bcc4b382211057085c41581f280230f34329862700213dfe1c68885128a254c7f983f315f230e41348fed02ae3dfa5eac3f117aa0bca869c333065a287267dc61b19f61842008c38d06420b6c3cd895312a2256442c8c9b172a1f7418a831718722be44b382f50046056c2578010994b1bf46528c3ca1a304c478250cf972a2e8a83acb9516c92e7e494861d173d0d764a9895111fe22341ae8692969b24bc4968b9516d63edc83a8b4d0df2343a5a6c3d71e9e2d343f7902ea0eb24b45b58fb7125e2e547a7879d176617643f78af320ea40ba866c59716153eb61e18faca197093c00b47458c261d1430a43a9873e0e7403443a787520e9c03450c9890a2c2a655c30519560c2a487c79b1766243a831c26f20c509961358264a0530ca4172820918e100b60169028a06300b48185037805a40da819c02d20653db60168f6c973b00b45ce4f01805a3c025d2c02d174937460168dd0802f00b400b4015805a005200cc02d0031355e0168d568dc700b43714d55805a35526cfc02d1b3d2f1e0168bc6876700b41d94b2f805a2cba024c02d00912c9e0168b2680d300b403450c784de402a862c5130a2a2c5a861c1ef167209bc17950c18c3a18da2e1c6010b8542fe01685b30b5e01a285ec0e7217705b429a400f81ce003a82fc61f20bd42e6140830aa16f00b46ab86e6a16b0f3454450b3967a2bfc62d90b18eae0c62857c21115813eb61968fac897b185430c84bd0a193eb67d6875ea06b00b481a400f805a3ddc184800f04fe05cc1dd50ad85060a0418650ab9ef242a60199064a14f038c1a383069003200440e4bd18b3234a24c5c54309b702dc08143eb8646084430e81ed0c76239c4788b3d15fe20ec5be8c910cb20c5418c898b045a0bcc17b84db030a099c1f581590fde2f42852c2ad0435428e01685b50b7201a2850c7a1213b325c648443389d210cc24a4ce38326338a3a0c6150e82184a813c4690a0e409a84bc169038142263508a5ca10b19b433350818aba2942804c61f201120ae4158822a0fb0e3c16083f0a07b06fc30c502b907a1f8a7d6c9390fba24b457f892f10da2e541be82e3174641947a78de306ce0d9425781510d421f8c01081cf1f59404e2bc85730306404a7f1c2d108353ece016874b0e920b442848d5507661e52041c10101053cfe2708f3e9f47254457e431d87a60b8c18e40fb81f6020a7c9c50d0c213dbe0028a4c9ecb1dfc5ff8bfc9e3b107c52f44fb805a181c0de8d9f0e9d02c60588132834f069c27d4f1399ea2ffc8324eff88862fe277dc8b31d8b25443d14ebd998234a2759c6fd14b939e637e8bf89cc7419472bcbff1b99385e37e86e89b7b2dac445879d0f3215cc14d84d7121d36ee30f8dba9a470b8c5264c638642318a68ccfb30efd345e53781ed146933de5278a4d06fa3e8a678ca750d6229ba671c0bb028532f61958f789977152c54b4cb194d2033450d4c7d805a005473c4bdb9b0e2a8c2c88ab0942b03fc2a14a119e2632d202dc2ad005a016a506cd870efd282634f8efe844b0bb41124a018cfe36f24fec6ab19e1171e016816300d1170e2e180650b8d27e604c8e1686ff14441bf49f58eae3f8a4c3c029130d01e6176807893e300e472b49ed864234624f4c33d18f9279604a8f9293c3263473149c18c3e40f24b9c33512e5173636a8d1684a7187c815410d81322702050c03b1d6502761318f1c81230a9477d408189d2348a03fc1db04a501f605d8ec480bf00b400a8019002e24f202ec02d17b5016e00b8ebc805b27c44f08a11005a425c0488a010ce6192c0f0805d142a016c4f6807f00fa020402f895310b202747b7809f871a023a04ec10d13fa32f44f08a1119c60272047c3211961017e4f08a11005a425c04f80a101222804339874d0dd6016c60589ec80bb0244500802d19ee4272016d07d021a01f404089e1142201745da802d142a1dbc2f5853e805b27845088a0d13ea04344fe805b13da01fc03e8081005a28243b9877513f227a41e38f652112279202ec091140241f44fa844f00ba016c086807f00fa02042e6866f0c96017c3df876d0ede1c642f5866703b232ec047405f81223d4c500405da13a017402f90810dce1e240488a0120fa19043b1405ba0fa0244500805d00be427402d9097210219043738fe58f521d8a02dd09d01222804050809f00b619cc3d9875280b7427408689fd141a016c504802d142a1ea46f89084805b1a84016405ba0fa020402d8bb51fc9) (q (ReplayFast.packedGroup 6 0x46be2d68068810b46bc04251bb953e155c5644085810a45e6217853e969f2d3c55451578dd619aa680ceb315f92d3e46e8aa687f305c40b9830a810b45e404291bb1a020fe43378b4f2283115c29f4b4f811645021fcc5a70a6219141e083e107f200145a791569a0302148dd853122f2169c32283c10cda19cc68083f907c134060028a7314e229dc51a8a4d0dfa0cf468051bb984202128dcc3ff080218628dbca6900f2294a8dac2e31ffd46ce1c1837d149d3e2653c8adb15ce3e2452551b194de2e8c5414f2999362ec43af8a7714923ca456c5179a2f246be2be8084a30b43541865179810a13048a5ce490a7d45262608454a0ab1ea46f84fed85a2457a042c7730109340e81a830a88b32b448bc8ae6810b1ddc04243fb992e23720a1c0231fd902163b7914908b2050c1fd844f1a0619bc1f3808d010a115c82a8534969f29cc53a86ef169d340e22c83fb08a2113c1f091490c8a050c1e083e7010a340c2e7914b195b43546564d03a2920f9c046918487fb237453882dd070630dc80643fb87c2116432283fd0ce619bc68183fb235b17748c343fb86920c141fd8bcea3571e744a98951192a2e548cf917323532b8456d8d1b149545ce3c18599155236245554d03a2920f9c04691a287fb050c1e08d0307fa45ca8cccaad15be466457351a7864e1d7a8b9c5cf229717748a543fd828611641f08d0322920f9c15582af234e19ec8a483e7011a0abc1f084590c8a45cc18283fd0bba45ba8d3c6450cd614f487c8bcb07f203644de51a595c62b1c3508c469a0745241f3808d1a620aac15785831a06468e5da853ea07729c481d8a349a0719ac68190f8a34312d42188452a33f2b145608ac31b7628fa8ced0d50615466e53c807914c5466654e8ac715b2412c571519781ba02f28caca730d4229d28a4c08b1a6245228c8c2dd06ee0d9a6f6c6251bda23728c3d13f224601e45348a7314ce29c453a904b14d9448e52f8a5b14a2295c52e904b14a52d665ac89709c5f2a1c46e8a8488b31ddc22c49978dfa1e8a22cc76f08b238bc0a1912307ce461c2ee8e2f078210dc33b85cf22ba464c8c88996a327410c29a84db01c243e42a25191800a345e68b8a4ca31f18fc54a8acd157e311c56751239c5e448c1f385dd230d3ace7598a5aa2470f8422c8e2f02860f9c04682af054245bc3a787b31c5e0f9c15582af224619e28c6ca950aae2afa891c5350cd610bc02180e12245462e54c8ac30ab228aa8c4ca6f1506290455f8a2722d745ac6e64e2f811638ba8c3c459011a02248c2cd312307160c8a28534a24700145398a6f14f229dc51a8a4d0d4e448a8c0cae122ff1bf456d517b94e629bc53b8b1f14e945be25d850a8407080c1424dbb84222c2222cc77708b1250e5748321151519d65de879d12a62ec43af8dba88b311640ca894288b319d422c8583033a179c00c804aa2bf1eb43a751458172451233ac2ab055e02248b783c10ede19ac33a843722f6173c8af4c4995a62b846248ae4a2ef26cc3c046758cea0abc15091770e9e1ecc1f05175800a29a4536854f143519d68b782ab055e19ac8ba8674a2f32b6420f8ae2a2eb1dbc8b782ab055e19ac150808922ee0f0421b874f225a45e48a8917b0b9e1e744a988eb22fa45d47df517d955e15345645175940245d28bdc4591286160a8bcc76f08b21ef44a185dd0b05250e025845b003a250a8bbc4bb08b545d6552854d157d45ce15082af21aa0fec25d874ea2e3019403383baa2df10bc02541438eee050a8b6c8eb0c6d4596541838d14b1450e0fb82848287450c7178017054e01740a1914d8c8a077a8a5c79d16da455a717c19d032a38ba0a1c7730285451e1618a82828745948a18d310112452c00f801b086e115403280670976050c2c191470cf20a8415783c10b9e177429a81e10ede19dc102874f01ce1ecc8b4914d14de2b2c5418acd157e290451388dd22d738ac7c55169953e459e7068ac8a29b34d48a65165a28634c4044914b003e006c1e0843708aa019403384bb228e050c0f085830ede173c2ee91650ce2265c8aec9b322ba2b4a4cbcbbd0c7e29bc5678acd157e2a543778996a2cb1dbc33e82a1055e1d3c10287bd07f6458e7bb89bca2c309340ef515f9a6a456c3ce895311d618dc4d9915d95c21a7c57250d3a1a61d7a8adca4115962b3446e9159992e346a8a5d1432295455e00284df14ed455626f9153949229dc0018a60a2a31edc3a7514f8d42398a8a6cbbd0c75452e00f804b08a6191425a9147a28e45260ce81950b05451e00b805d054e077a8a2c1630285450e0458777228302341f3513f800a29e289ec7b30ecd2fce16e8bf2a10f0e0c843513b8c4a195a89ccaa90c4a2a9a89bc6ed0c4a2e9a857d0af147d44d65548ca5154d44ce0a1806508a5447e88f8aa4a26334d4897c63b140229740f68a449b772b7c5688dbb15cd0ff620083fd0e9d3dde1a38f76a25b2b7c5688ad915ce23745db8a009e873d0c56f512b959a1bf45655129842232921f5c2db07d5449e56b8ca515b934d669a8acd0c4a2b2a892cae1194a2b6a891c61f13d1448620f8ac0a23f166455f511d95ca2b843f68ad2a2371ff451d511985b62c0a88bca6114be297452c8ae9163d445625d8452a227129c7ac51118b6614d2887c69f0c3e31b2886cadb0b222ad2885c06500ce) (ReplayFast.packedGroup 6 0x29e45388a7514ca1bd480f8c0aa30b47f41a49184a3fb169c3df8767063e1dcc2be853f0a8611740788ea9a39a3a7c51a8a7114ca08441e68d589d3f473457e852b92a6326c68340819b8e114412b866f0ce61914754852b0ee614d405f8081248a47f492b80e501b601a48e9898f0b9e179c2f48017059a090c1428375239a3a7a92bcf8724ae160a92ec5830c2213846984e9f9a461e644a98859000a28d474f8a4ca4b73224519452b9d52095c33786730ee63dd429580792366297c2c0ca5b146637dc527452b946a29c453a8a4d14ca14ac53940818102160429f5259869243541824ea99b8e095c754866f0a6a410c07491d324af17a42f384db08ae1512922c50d011613948c151ad950e2b546fb8a449d53095c33780810ee634c4275853e9b8f095c3228ea91842468403287731b8e19cc33791ad23a5371e25d80652342308433786730c8a18bc6e38349060a0dd47ea91d30b9e48bc8d58953192a0f4c81d4dc780ca45c4076830b060a036405c831f0ec233ec2c185cf1eea352c4a9895512b2325448c87dd233e40ec9258dc71ef23a2c68d8a36a45b2b2c5218a851252296a909caef0c6d48367658ba2a40b2a646dd8a38a3ef24f455351d595ca1664562493da41a2b6a076c30b060a0d2c076425784ae24f42d88c20927b095c26091d50c8a48143368c210a62169c49e8a7723ee467400251f78ee6491249ed1d5240a095c61085a70a6213043228085245a19b42c29213217e0c2c13d82750afa150c29f86630cbe11a415891f7127a040402f520584ae13042c291d50c8a308429885a7240a29dc56c8a4915ce00148ce8a8b24ab2e8c4a28c9b1a8d395e72b8ba2a40b169c902922da33a48b2929c53f24a311745b852058b0a4944002920514f224bc5ca9144a4a31614185830906ea0c7c3af892f172a1e0c7c4524f97462ffc67a523794f22b6c5728a8d0dea33d2909cae90ebe24bc5ca91452335351e1088d46a28b1e0c8d98a4d18722992794d1b3242629325b4c7830efe35343508a7517462a2212bc76f23aa1dcc91b82570cda3ca45b4924c9eeb46a464b91e296d345147ba800516d2137a794d1d504ae19b43b98f29249b29dc56f8a4915b21bf4899ce1f1a353ca68d0845300ca44cc6cd85cf23a5366e6cd8a711486481c1e983311e51366e5818ca5215e15346cd4b0394e62c0c52251d9958229b48ec8a80a49729cc5708ac3150e29147c58a2aa4931bf45b88c3d0f3200ec14b84d90312176a923ca67078e29ea8aac79d23ae1bf491d4257a46e1dcc8ea808504ae45148aa8ce2a34b15142a184ef08ad45567ba91458bba460c69884e90a7d3dd682189bc84af191422982571ee944ce2ee91d284af114c03282570809338e8aa919b000a48fc920893514ce29b43508919188d101620285cf245e254c4aa8bb11232152456f8a9d234a2b9a2a4c75f0662375a202d1a123a5095e33d845300ce01948d085dd0b06451467191330a92006c331865f21c6095c15882b3080a45548cd8935123248fc92086ef244b1a843934405861210141854f75897619148b892251ee948ae5b5917f95fa47d43cd4f75a34249148bf919b000a3dd49158a35203e29928bfc305063e1d7c4968b6b1a96173c8bf8582a45f27549178a72a48b29dc56f8a4915ce2b8c54586ef19ea38ac8475243a12e1852920ca7500f2297a91fca7300f2297205dc0bb007d42268448a5e96d32da481d523d94f229b42cc8a68a47729c491cc3c7150948d60cd9234a46f1dcc0458d310bd2160c0c98542a46b064c2c1523396d648c69048798a45f31fc53a522d800a479a915cae9000a29b45268a651a960e341e685f6a45301a40728534a44b1774912522781ca40c2912c7bb0c21488e166828496070b8c1988b029dbb3b74544522184f60ef290fce9515f948761938f54a4370b0c7c6521986ca060409a52179ffe285a134c72d04d21c9290ac36b06ce0a4c1205213871a29925f3c16f17cd07c687481f0a4230f0c5445147a28e2902907c3c314f948362cc8ac0a3f32a948fc8aaea4172bf45375209a40e1bd44ea8a74a40f2754538520595d21d7a901c32705e94806358900ca3ff115425d8ebb23fb17740c546758cea44b28fdc41f151147e6555841f154d448655f9121158947de0fb81df04ea0c2a8fac3cd14c93ca67948952a3e70e0c1b551f18a8a47ae05b898e96070f4c581517fa28a0c2a691c2db1a4519d633a875f23ae4774497892d17922dac500917f0f3147568ea85dd23d547be38982cf22a12ede53b8ad115be2b9c35389d5176e35128f5d1eb23a947b66a5917112a60c1447581e10c763eea8f5c04b0afa26f482191e9800a29dc8f3ca670aae29b28f2c3d314f1478e53c8adb15c2478637e8afca3bf29bc5398d170c3e18ea0c5c5830c26062c8c151dd94de0f1c54151db94f20f1c54651d98dfa33d2896ca7715160f1c89651d794e60f1c54351d59d76115403284c123a7160c6718542a3a307b4531446b8b4e11aa7c4ca7915ce292c546833107863e228e7d1b10f0634a46a640858eee02128e6d1cd0dea1bbc56a51cd95ae1bf456e44f58bbe13d28e5c67308a9472615382a10509471e1938a58a38b066463e452b8d421bb429540858ee6021267bccf714c5470e1988b02a383156451051bf800a34ea8dec54b14cd))) (q (q (ReplayFast.packedGroup 6 0x208c0fa9249186e1e02924cad5125a2dac57e89c714060b8c8f0833115fe4064486884b0e0624bc4368b9507a63e0c4c6893517420df41c382c9251e1f8c6ea92490b3e28a42c29043154d2c0e68d8b02a523190402551e194864784522528f9406271c4c68ad50d5a0b8c80c8afd121a1f8a8c3cae11496298c89f833d0bda1d7c49a892d11f22dac8c343fd89be24bc49a892d17622e5447c8b6b20760ff452e8a5b1a3628ca1fed28f07fa2b52947d1e116050ff61e983fc9a57348c56c8adf1492298453b83231a3608441e98d2aa51b1e743cc90b50dea498a943d1cd0f35496647f86908a2718943768ce7198634644a28947127e144c28a8c9512322dac61e89310f360f6c58b5249925e24d45ca88f90efe46a2911ca8f0b322a4a8ffc2111a360b6c58c8c70980b30143cd51ed972a36228f4c6110816184a86bc34721ad46be2d491ae976f0f745db4f4587263d128efc3930f0546fe0fe8d02a3572bb44de51a78fde212c16451998096464e2d38532a31f28fc68d8ac2a30f492446e5179837e1d1288ccadb14962b9c5468a630686446222dc27f077d021628391b8810345bc573404b80960214260808108b515f6545838d14c102063bb80810afa45e28c2ca77249e2a2a8becaa30a022a3a8b8c60d082d45be2a88a9ea2c7084451d514b94ba30e4543404b810a15f4260804b2295453e54c8557158544d63538a828097113c025512f808600fc2a0512d85a20ea4142512794762a9c10891349ffb291c56b8211224d3a768df91b69aa3105c3b084109343299c51c8a971a8e29ea3dcce9d1535179e54b8551154d15f62be8085809610bc3b780850a7d03b6536904b14d102163bb87b90b9e012c3b98085003e00742f385dd1aa210dc22d806700ca08047fe917101da26827fecffd22ba44b41a4918e9ffb45747fe8ae49aa31914337844d225e49647ba922f12a6255464a8919233e40ec1e991ab1a9a0df45448a851aa229ea897c66f230d179e2f385cf003e10dc22780890cee464c896d15d2309179e2f385e90031448e27987189e072abc7818ac89ffb2b8454f8aaf15a64a345644f7d9efa2b0a74dc54b1589366e6cd8d4514b9366e6a28eab1489338e1d4922300d12f9e12280688f731dbc3dc4bb7859e105a3dcc04b0ee61ddc2ee80850ce219cc2e7801f003a10dc3dc8bb708b601940339171040203b48aa800512a623ac8ef4bb7810a1dcc2ee87770f7219c433985cf086e34d412b8d4b1eea254c8ff88eb208644ba3dcc6710f66173c3b383490ee600145398a71225228d233aca95154a15262a98a2688971e6437e9276810b012c0429178880b1a9c53940858ede1ddc0258085089619f43b985cf0c8a113c22685dd0cea10142a48a7715ce2b7c571914f15151526942895317621522202c42f0f72338c202919d00c63ff45f34675a33247349398cd112a6254418f8bb1172a45f48d39123065a0c141ba90d522e62a02225c5dd00961ddc3b98d9b08961ef433a842f0bce17a48b79287003119d621b85cf1a6a44b433a831f137a2ba482191ed08b5112e21b844b0ee6173c5db8da39d36368a225c44b23d243548b150d9895e1e026cdc5cf089e19b42ee8d9b15be2b648948a489ffb3ff486c866aa2ab45543cc528d8c3e1bbc823528b879a293a944ca5303da28ea943c7130e9e0a7c33552858f3a49dc63f90b4a44709149115283879a2a2a940cbfd15053a6e2a68e9aa4ff2a542a58abea4fb07b4524527b865a0cc451b527989ca13cc3a7527797fa2a1a93aca430dfa2912939d1cd0f3149c61e68a86a4df2b7c5668a5d148a07b458e526d98fe1bbc6b7526b8492077a934d1cd1981499e16d8ffea3a3474452548df91be1fca932c6ef15c9498e1e68a84a3ab4754555525791fe1a4a925c38d1b11012e3bb804aa2b72a0c1e6915aa3130e6c7bb516195061a9c5434f7d8b322aa263acc7514013bf65538a3b14fa385c5544dc1a2c2005a450c8f91a35012e3b7804a88d726c44f38a6f146a0fac5384257a3ba456a025c08104ae10dc025846b1b8219c475d845500ca1304450877322ba474c2e791849343001491f924114de28d45268a650dde3bf2450cebb08aa01942608671086e14d482180e10ee645748e985e90b9e040c2a2845d1efa0d2491789531342228454f8ae5149628c45648501008a11fa7bec77322ba3df48c4518fa45e26864a9895112aa23ac5ca891922ee26848c7518995ca292c54691e520fe2b827bed15d245e46244a9895911d61f746a2924a9b8311ac12b804b0102498c8e58ebb00ca13046e085351efa1ecc6f892569efb1dcc8e985cf1a9600144a98c95207537068e58d210982019475d91711efa14d407091d30bd2179c22b8dc0a4c7020433b52618dea1ba292fc41f14dd47fe7ba895312b223ac64a87dd2076492c500840ea30b48bc91f895311d6477c6a28dc780f22962235c04b010211ac8ff4cf799522542025c0810095103e1e9915a81031dbc12b803d0cde19cc3228dc708a202042c28531217e169c8c28cf7193e497c1a68df1024e048c205840f01fa0a144c7824b000a48fc920903b19bb33746734c9f9a4629e456d8ae51496298c8f282110dea2bf41918c9ea4bf348c4e891fd80f2297c52d8a331432084437a832f07a6327c57e4cf78ce619bc67b8079146a) (ReplayFast.packedGroup 6 0x31d491f8079196a43dc51a4c75949a28cc8998a5c82ff0f0c0bf45138dea2b92076c0ed12c64a4429983fd12c6095c07692910ee63dd485f81fd1056193c18f83490d3a47342a1853f18ea03c422e85131d3e32d447992fc81db1dcc0768f74985f154c51840ed8ee60ff412b91cd01da3f5429f845d18ea144c3508cb511f232544aa891715fa4bf2289d1ad14e503b68e68c7501da25e44f78a8f14ce2a6491186a105c6144a076d1cd18ea30bc07686a1239a35048258e1f233d35068be8cce98eb2b745239159255130be77f8aa897a30d2c07181bb221124ce8f5893292c7095c33b473fa4be29d2207cc9d0635095e3b983fd0ce634d412b87b30e7a1ec4025840f14e2290c5658ac115aa2a5c56d8a850d4e0df4617906518ea296c4a584430fba2a9c7c58aed1451103e7ba82570e7a012c1fe87b10f6619cc69a8d410a66161429f845d239e251464a8b71210d095e1fe867304ae103c5388a4315962b0456a8adb0d4e1d9c18f873f14b60e0c4b1473f863e0d246048a85215628a2207c3fd081e29e457085430a7e1d9c078845d063e2dc447d88691a0d103e1fe867304ae1cfc2078d350a7e11745e88a73000a34848434bd18d4e1bf45b88bf911ea10dc5ca908a881f103c537473f84ae0ff4339873f15962b0456a8aa7152e2b6c353844317a22bbc6a2473f84ae1cfc7ba8d4187fa19cc73c92d9127e2dac8228d411532491c46e5045959a477446e473f84ae1cfc5578a9f12ff152c564473f87fa19cc12b873f24fe0ff433982570e7e411451c8979136e27bc4bf8a98a08b0ff433982570e7e35066a08eff8a962b0a6a0c6a70dfa361477f473f94d22aa45528a3b000a0d2463d88f51a35095e12b85a70c2214cc39f804a84af35041fe867304ae29c45658ad5154e2a5c56d8a8508860df463a42579a82095a73ccaaf14fa29a45548aa5260e497212bc3fd0ce634d429f845d208a095c53c8a4b25ca2a3212bc2571cf22a6453d8a67261249763538f129cf3095c69a9087088639e2843ca73148a4b945434e798d4e39e2822ca7d14d24b9451d4d4187fa19cc92e8d4114e2290c5658ad5154e2a5c56d86a71faa110c8438a5a9a830ff4339925d1faa14fc5e587671a461174078831f1a8241145708aaf14964b1c53150459a463504822930f262228e454c92c714a1350669a8a6f148244ac1e98d40a623110c898530f91ce2cf457f8d07207541165348aa9154a28ec52986a720894c3600e8102a4bb169c60085351faa14cc7c3925ca6170f4c53453098dfa2a62983c6fd15514c1613c827f082d4c0e1918a60a603325432d483985c60df483283c310714bfe0fe864ea5fb29c453a8a730dda4bee53a8a351902299297ccad71512351c52352f795aa2a1c6a38a44a49312ac92452f594b2187452d52f395120ddc52f51ad9a9a46b2043c4f109da10d40434dbf8c4a36fa978c9e720154bbe0c7819902494bb68d892eb8efe1e0c67886b106fa2a22974ca7520ca2a22973cd4715b14b966a38b1918b524f6553893d25694b8e53491631bc54116171838320894b8617188b2a5bf0cf449d43118cb20c4442452dd9efa2b8296dca8320ca29ba96cd1cf247a447c7be86a720ca29f45e88a80a5af06f430b52d5a3661e02969c0fd007d4b465408ba314d94b3e0bc81b098ef31dc46e421d854a077410e4d79972a1e041778d78a15b42b485f425184a2077a966ca1b143a2e8c51852cb8156034a880ce8922021f0a964c63b16e6023a963c2db0c3a07b41918d1b1ce223d2962c2dd1091264e1718992a5871b6c1d88794a5830ea41ee84169ce32f245e68e711165323e4fd85da8d8318ec25686c082af055c64752bf809614ca84fc529213d4af64fe8aef113146ae8c991aa9f633ec454c52bb91321f8a95cca51256f154452952b594e22e8c54250f78646277610889dc92ff1a9c30e8d1b11ea2f245ca8013140243dc694843d0b4225fa45fc3cf117d4ace7bd8aef12dd0ff61fe8678a287092c8a152b1812a025c1fa4505916a141227dc70f059e0f7427d8416a55f3bac3cd828d052e08b2956c5d30baa2bcc3f2859d07221e0a648c20f0e0e3242924c4af0c6d131e2d484c68b8b24e43ee892f172a0e442e28782a0232e545e486bb202243028f6c03b007219626d7c2bd1b5d41661ca9058a0bb166c82e503f84e640fa45fd071117d461e22e80f10a8143de22286bb0c6d403e26a900e98f72f245ca8c7a884f136421384649fb70b6c4594ca78e0a329a6d2c1ed20bd0d764a8835d23d934ae7ed895487fb19ec3bb83fd0ede1dcc317871f15ce49246954b03a1ee36921fec67b0ee61ddc1fe862f0ede2c0a415c06710550ff63b787770ee6157c1fe8a13230e2b6a581c71f16054aae53886fd14e52c0e5818f7498c729a467a8a7c82ff0b8c8c88c6302fe02b458b52a995fa29d2953c90312a94a965228c8915a94a8e2d0859f0fc5357e1be8d5ea543038c186529f9262136448b8c9516e14a76533855114d14a6e2318b70a5330b8c8e152979476154451c529587060b741b252938aba286a947c10501f149360d48b0aa4934934581cb030ebe37641988a391bae154451d91e18b4e410a581c2ed125e24d44968bb1172a21b447c8b6b15fe40ec8f08b031406271c54b8ad505c60cc41e9901915fa0c547c1890d0412)) (q (ReplayFast.packedGroup 6 0x33166628798a7530f3454653a789de13cc33253a58f7e1d8a9d1c77f0f061ac48b253a185460a7c33342a9854a0aa4333539f945a154c54d539d83da28e29c5d05f27154e6e54d86ef15314e6654683cd26fd4e5e77b8a38a72b023404583e4964f4d8c02e8b270ccd4e4e377869f0c3e4e4634892a70f35010602080430cd14e3e234853ea71b4244512512f8032005c897538b9dc22a629c4c2db14b14e1e3348665055a1c629c2caab0dde2aa29b1c66900b61992276c4ed09d2199249ec66709e219a2295c93d0bba1ddc29551fba6c628c2605cc0b23f54e0e3128692a7032b6c5728a8d14962b846058c971b754dfe5698ae5151a292c6a08ae0822b0454309537d91d635129bdcadb151a298c5258513266a0b6c9bcc21118a147ee8fd8a84a6634c94998537784224dd637a8c50a6e706f430d4d6b9ad61e7289ad271079a44d2984d30914f54dc65578c2f153d4dbe5378a7114ea107c53c42cd859a4b029b6c6770ec54dae42a808ea6d345d432484b900d14d9e35b84fd10c94d9634e86eb1809424616d9090a6c728a4516841f144d4c7698e8a84a6c31a848a5535f8232184a9aec8bd07e545d632682810c91302e8e68c0aa24f0b6c1908e80927b1ddc49e91750eee1dcc29585cf224d45d63d98df11a4245d2919d2330efd4d6e1a48768a46748cc49f5269a4d21dfa892cadb149608448925359a60e2a9a902c6730ec5449e9398953192a467c9029126a6af26444e58a0716154d564c489c513fe2c2a373c4c50dcd3b7e76f893e927b1ddc29585cf0ede24f29a9c211146d24f66a5895312a2326c5ca89a126a624f456d53539a96254c64d93130a964c2c53e8a3b06524b8a989ca6d26262a0298bca79262e2a329a8c7530e920a8c1695309a6122a529a7d34f0a9e154c512534f8a9e2a4a984ca9726121ba451c534d8d4e29729a5c7830f024b74353911ea6930f3416d83211e994bc616d838d079a0c8477a8b95179a22cc9788782a383112c931879c8a9f4704547854f143d47062a591c0a10f0b6c84353478dc619229a2c54b13414d0e6578d06a5f34be453a53419506351c520533f862e341c8fa5209a41227548fa87a0a67b29f41958a20a6772afc5628a9304a62b0a99cc54b153548169028ffc87f70fec5b8533795aa1ba4522533586420ca45194c4586423112993d32724c64c9c6b29270a40b152c9028a96a667297c52391e315b944a65428a3722522a1a998c283077d3a067408782a65f390c3a94889879a364c5fe8af3255a1f944a581ab07222222996c2e70f954cae53e8aa515562aa4994cd4114754c9e8e687a0a64b019403186e6a647018c0fe8b2ea06f40d481b830703fa038c03453218c9e012c32542bb8a020aec396531185b60c84988908a98e728ec19a916318e53c7652d8a591e3a298a845c2db079a0c84845531f865231c298ed1fb150537be1718deea63723d462d53199b7628da827d04f19014c563db82cf0d8a1c3c3a55311802231c23a8c751184b30943a552fd97fe2752978c52505e94b0e3768aa8a47b240c42351ff8fc61f9c3e1882701920bd417c833503e5429e1e291909af300a46bc5087871a421a1aec6a106b940be7a7902e875b0eb485349f99fce27e2764cfc31d91004601c80109abb3f9c6ae51318c5e44c28f9c97125e1323e4e18c8ea34f025c8d351e3866a47fa86ec17121b942ce10890b280070bb4001512d80ce44b27d9c7b71f65424e16e90929fdb1b6c7f651d985ba47ca85bc4c5216d411e1f492fca0731eb4961500f8942403a4a1c2ed128534be2989038886310c4697402d850600b2822c095012e0fda7b9c0a7242914ae3b7852a9d2b0f1c67a8e9523213c2669a88b29dff1a7c8234ea99e121d4a692cacd153223a4522452b81da14ac29f8b9308ba1d8c3b485430f620c7c07887731d5114ae0769045063e14ac1a48e790ec6150c29f87b301e211747b79241000a1bd451a8a0584222812295c7730a5629e454691e3193a4c62295d0450ee6150c0788d2506960c7c2958f73208914ae77f852b14ca29cc51a83cd0422103c46e452b8a5648f45619315193a476291ec599227e4c42295c3d30a5638ba89fcba300663de277fceff1545349689f854301e23dbc002923d1a4a299298ccadb262f351c525531595824c4e6a38a3ea623287451586fd249d4c3e0fd903299df08441948cef19114bf6890832b143149fe13c8752a4bf20ec48e525d83f62cb2922c34b0ed1483e3da8e1ca3ef1864308816d235b06340e0515999363dfa890c321064a287287bc2e31e4e351a855d12115913dce18f8adb23ee48ec95a8f73172a0d2c6918ef49dff3bfc534508b911a3dfa843c337019a3c467888f7ea0970c8477a504581da1da27baca7b0aa628727b9ca7115b62b04542923b14524ad40198f729dff2abc9078a3b144229f497188611f153a7e55f8a3f1502385c5614e79800a29c2076c76f01d9350634f907e92c72afc51f9261150103b64b183fd01da35049489193158238c412b8adb14e22b5c3b98ad5239a1a84667418ba48a062a70fc2c317a935060768a7104ae350403c8a5a9a83095c0768adb14e22b5c1fe877315aa47343508d411486357c7ea8a849a832b6c3508ac123ee21942808a9698eb32ec55340ed81da095c29f877308ba150c0789241239a) (ReplayFast.packedGroup 6 0x14d429b84510b9145b694891929fd742f48568aed208613042e44f318efe2bbc7554c8f9dc63cc2626c50b00ce0b4a5a9c0630b9127367cc834b063e17a47d080410ce22d4c4e68777189a26144e189fb15022afc51f8a2515262ac41e69197008a251449f894b172a23ac5f68c9b16d61f741328bfd1766173c2ec854301e23bd418d8757041a3194579924d07221f92626c67116a601042f48f99139a1ddc1a58775191e3fac50e8a23189a28aa7f5cc8f1fd644fe2ac8a909fd73fac6ba895a9fd725445ca8d291ccf156454c4c8f944e156454a4c4d8d4e399a4e6cf9906960c7c2f48fa1008219c45a98c4d0abe323c89f8feb139944fe2f480410ce22d4c3b991ce9fd744447324c8f957e29b46478a24989b3e643388b5322220d2c18f85e91f4231349688a6d1ccb2e547b84c4d989a28745118a1b0ba2395a626c55914f644fc5334c2b84760d92611c37b27b91e462e88abc8bd316149e187911f320d2c7f58e650b0a4f0c7f5858b0ce22d4c7d087910082308c29a853301c203a421b898f18563ab475d8455182e019c25d93ab05a61d34375870b0bd22acc7f48dc31a8a23ac7658c4c8bd31ddc2f491d29fd719c45a98fa10f2201045408abf15920f3461185350a66038421b898f18563ab422a806709760b4c3a686eb0e161e6c56189530c3e1a9c8b64c59885e3faa3c8c0410ce22d4c62c87a513360ed417f87911eda4d4425d853893371e943ca86db178e1b6407485391336007c22a53c3a78619c4922854ea7df02b44064c8f85c62a0419591971cae493c4a284dd1936400c6ca8c8ea78719c47d0924523eb4d3c5515197a5a234a43ba8ac2a2230f4c8fa4fe995662af43538ab69f2f2a7c2218ad29e0716446024ecb879a29fa020c04103f619c4597801f07f22cb402fc0e90a69010602084670ce2017a630ca8d0b2229f260cd3a11831017e7f493ee80b7023416940418ce2010460b8f97232e4d8c00a8b2700b64e8415493c30d3a1b4c37186c50daa13b43388b4701ba016c103924516a63e6418f942901e201f429e942b0ef2444402f85851e062a345408a6514fa341c7658c609e070f3418d8863172a3c0c5368a6918c229e2781cf030f0b0df43c2542da2fe254c64d831b063a47d2a15c3a306e550a605e8543027e17aa9e1c74d0e961ec472151978112086a7cbc6710082199c334871321c604045c691970dc63e5a8cbc137232d3e5e3388f971f3145268a485369f2f3a1460b81fb060201047cb80150e264e849e14f9782023e5c2a154279c522ed404584daa84b144c3cc46f78422118c37b865aa8471dfc3c184a5029e431aa10cbfd079a4eb44a94de18a6a14dc2608455003a10bc6f0941f8206066c29f541d94f61564540541b91022dac4428c9b1a961c6c99f54118a8a14fc0cd941081bf037c4c754198336136aa0bc55914ad505605b94151c5338a42a15415a822504e045819b2345504626d81030a6a00742df8454929b1e943b140b78a6e03ac05b801d23491ace359894ca81f07b43588ee2a81b11842318af497b72f6c55e8ac90b0e2abaa05c62d11653c461c68f10984f32046668afc80bf160c613813f00be086402044ed89da125a926c3f107e60adc9264b0995c62b645848adea8132f2482f81e713fa2e5430f8d2918aa4924177839511661f9c4108f58960b02a40ac8b049bb70d246ed50bd81d20d2c85e812685474cbc04682a31c861d22997c4e7265d501e07e90f90cd544be2a180ff225d40761c683cd18723dfc80e894aa80b29dc8498a60a80729ac2e88a6c82f70ff494885330a5505e60bd8179062d5006562855715354ffe4968b6b245d4ff69f28aac9abf41946af8945148a290451c88eb04a509f613e8283082d4fee0fe864a82ef1614867414b82ee052c75a53f98d5a1abc3f353f78d0e0d927f7c6b71fdd4fd6161820d1d6a0fd270ac047058a214c45c40d19c2a03429f9c8ff0d294fc636b874ca7df19b433252a3a7c60c5a897c015225d40be7a792a3205d4fb60ee821aa7d7084411953e9826a0daa0d3cffb034d09ce139825485830b043528726a7cf1a9415f8726a7cb2a742218ad095ef2a8c57b8abea7c729b41e18a80a7c329ec1298a82a7bf2c646dd42bb9f3a0aea9eec3790fc90ef6209841907524354141816b07794f6e2cc9144a7b30ddc72d53d795862afc52b87fd147d45f68be8aaaa6774cec55153d5882e046c20949af93c626bc4ef53d3a68229ba85cca4b0d62291a5f1c02d21712ba65698be315b5250e4a18ae914c14f46193833314314f3e0fd864e9197232c3af53cd95ca297c1c18a74a7972c7c52c53c995c2187c56953c783fa3aba7afc7ef1ebd4f163ac8366a787390c3a653c19e9e00cc83e4825904a2bca9dfd3b714c54ef60fc864aa777039c1865221882a488420c536995a6298c4f48a4a9a6313b46988649264a4da29dccae91ea94b6e8ae8b9511fe4ee48bb8d4d16524b6a9dccae515c2270456953b794f2464454653b588822c2a893cadf15a21a9c573425980961dbc370420384b2080a85dc38d224d07160e28169217542b682180e7069642b41a58aed00961da24a0c37d1282218a430c31710c243d2916d22d14e14ece5968e4b03fe019c22953b18f4e1d8a9d7cde314e93bfe30f8efe97072e0c69353ad993631129d5cc2b002d)))) (q (q (ReplayFast.packedGroup 6 0x51ae54d8a9f152a107c54b42f191d6231c4468b3b05e214baa12caa30ba22a82a0fc5d11985426e0b380689ebf42dc29a8f2501bd32be2ea8f5e904b509456d44758cde3a4c84d8ac1192a3c84176862f007a326c5f689fb1386084437b8c890cb61d543ab847505720afc6578a25008a0cbc1189003104a07d2657c34916ee2f3c4638fe10a562f6c5518caf017e11bc2974caf979e0d24884840b060d11d65608c950422196c22e8c890eae326c5f6941f065e289465781e108ea08ba657c7f914da32bc18e541f8422326c5f68233161e08b402283d303c228943fc8a6ca1373a4c3378ac1192a326c54090af0652426c64453dd8e0e0f543cd52d78f6e4b5a8d5c77308661a6a37fc6270dfd46168c28ae68e2f005410c90cb0e2e0ac2017c5e5005d373e10c8dcf0ccd438623390358a7e178c24c4cad80ce092481a8372893315149ee853e810f2c0c04385cd0cda4c8c03484f11379021e5818087137a13c485b806703fa1264757844f21c203846568355061143864c7824b283d42de85190e0893312645818087137a019c0fe864f0096113c85b8faf1a061de285bc067160626f40708531131e507c0ee8243216e11a42869123802a43e62f28543031a184a85bc53f224619aa24ccb03010e190432194690a6646ac07090b7098a09dca0f898f21f210d429f84eb0931507e0ef8663283e1512043cb03137a13c438c8f0128d2038404354698a6a2f8c85b47198c9619240fe845100d113c607485b90a69021e58189bd010e263c0fd930f0c9a114427886650cce11a410c80150a1a0d542f2919d036e14c430944f19b9e448c38c84f10a7d021e00f844f010d519e3778a2aa8cb4e9c9b152fd8ba24bf2a2ec5d11525516e55f85d1156551567f38988a70f1c5438b8014a1db0f7c00a4087a1f2199404393869cbf199c49e871896072c0c5178e5f155943363778ae2a013130c26285328d931c2c03386c90e9a12cc8044941928238b2804c77520121a6a82dc3a907be105a804c0911ca13fde556859115751c46389871100293e7e2538d269d4733145734e2f81d201a2080c10114f52c4e17187250e4e13e46bb8f811fee2bca080c101151249ec4f589b512ea1d7c4978935125a2c4c5ca891916d629943ba87710eee2a1c76a9285151a29fc3508f9d0e4e175c2ec906d0efe1e0413390cc96270f4c0808a8913d626d44ba892d16d63e9c543876d0ee62a345a68a7e820349ec0808b1314fe1dcc3bb8a8714ca44441718ded150a3e7c71682071c5e45fc375908520122a0a717d27b18292c4e93d875f16262a343b88a6524f624b45b58aff28b6352a589c71f24f627ac4da8b13150e1dd4532911105c638bc7cf86511c5a1d7c51b892d041a2dac80c890e962749ec58987d51d452c4e53d867f0ef6157c2c28c610b162a043bc8533086e49ec717905b1506187c3538b130ebd416e29a80bf0cda305c82d93dd0bca151400a8b2727560aa487c80e10172293c1b982db06ea4ee282dc66d01fa5152751cd290efe2a0c53d810124f638bc336855d143a03f42e78ea30ebd03f660b853f0a8603f407f93ab21f13a8e4968b6b125e22c482d4101a4f61d54a2e8a650eea2a1c3b88a8d0eee29fc28b851914f638bc75181010a86173c3ac89eb136a1d7c668892d0dd61c043818b6b15fe199c80c82070fd20c64407855d01f13a8e4f589b50cda1d7c51b8a83125e1a9c5e48b950efe18e46328597130d040693d945d14ca1ddc53f8e2f13d626d44ba8c1727ba14fc07887590ebe24b45b58aff20323a8c18c82070cce1bac8768cd10202175c87c87f3038e20827cfd27b1f3d517693d945d28c724b4a30cb6b15fe517ea2d89d4a8bb49ec3af4de985ca0b9c3e5848b1bd1516e38d8d0681d7115c5da801d01d53ef67de8cfaa8b3039c7d754578a223462007d04315da1304007465385c62bfc18e8653042620844244e2f8ebe24b45b58aff28ae38bc3ce87750b9e29946888d06a8af2a148888775239f473c54354558aba28728e7c6fd239d37ee68d8b19286925ee0f3800712f60bcc0ac8dfaa8a700dc01c8c8c85371e6414d879ca8a319c403c544f8a02162c4324d6183da16dc7d78533017e10dc6b0499b85fe266aa26cb9105e5512e39183f6934f29fc4d38a3ca89329a450d94478aa6299a9e9cc9b111a18749e952c3a5862aaaa22c34916ed510e22a8536a883110c50f543f9c3240fa4adc95b14394a8632192a0a87b1ac46b6543b952a1a7c54c4d739ae62a92a1cc59f286f1ab43bf487b85ee0bcc0ac826f10f550d619882111c5913665f7870509b2196aa19c579094a1dfaa18c3391efd4136108879b18a2254c3ab904c98fb1e6c7158ff2973f0b745cf4043879a0c8416d8f10803307b4647401781ca06ec08f4015802e006400a804318fa1512a17ce290a6d50ae29b84c10a693a965188b471d4a2b22a14c1730b9543ae25d84c10c2d31365e380e91f5d1d463a88c4d21d500fe07f80fd275600fa612cc1927421c4c61253dd8a7a066c9b152d1a74e4d8c0cd8544960f0cd416181ed079a2ff416d8ca112a62f5410488eb10b222341c4838b1f220bdc3108b06a4a70dd47f84fe1869642f40738feb0246049c3d48fe0a15342a46ee50a59c1619a68528668a39f1d7c66889350b9e23e492941c18c2218640b681c0a32f) (q (ReplayFast.packedGroup 6 0x179425e53078aa628b2947ca5b00f229c2878d10b080e50a48785281a63a2a32933ced51e160e3400c525b94a649462a98a50a42f1ae41c78fd8a3eb286403c8a1aa01f297c8078a58a2432b145608ac314ae499c51f50c9957217447fe4d479456485c5144c73955628ec5548fff154d266e2a791f4929b411c8908a4e8fbf2a3453e93db15011e9624490c888d7351c4cd8d47129a1f7c23592810f4a2a945478a3b14fa3024529910718e5351e82a87de929b1f7c3d28df108d625343388aa7133752743efcd47129a19c43d287df08d62a9c5148a970ece266c2ac8ac0a2bf117473d4f0987a636da6a3c94d0ce24a043d287df1e121db469a87710ede351c3b38e7b22220c7c4cd845d24a24c4c92d821118b6378c47c8a6514d625546ba4f098ee211ac9479281154a28ec5108a6922c61874197930b1b6d1f7e3b8846b129a19c494087df282a2a9a3efcd231e1211ac947861d22be2a3c51d8a2114a64a248b1833b0fbd457e4a68671250250523efc0450fbd3c26235894d0ce24a04a0a8aa488d74a3c4a68671250211ac8af87710eda348c784886311ea40ec9838e1316ee0c7c1e98b0f111f223c51c5307a0aa11aa923c51d269d457e23587a5179d384e5a58a969a4b16ec1d94b9f859e457a4c9c3c31b6d11ae4a6846b147229ec5cf8a1f068219c454b9281152a1874947877114ce491c4c94b9f929a11ac3389281251e1e943b88c09173d11ae2358d250ee24a3c4a686710f4a44447098767063e154c5148a171326286a709c61d169511ae23587a5181134963b8928f129a19c49408acb14de4d0417188630eda3c2267ec55314452d2e2a98a28911f154c50b480f8aa62862235d281129a19c43b7930716964a3c3d2877b111e263452d8acb138e2a14521926305b6110c3b881ed0bb211ac9e9922d06ee21bc42a92c906ce2bfc3108131101d223e940877b111e2a0c4da89eb146e293c22182110646526c71683ea911f4a044a686710ede4c1c5a5888f14b233f4520488f8c3a4a3c99a888f14660f341088db71c25223e4a693350c3a110c338928f25021dec16d949f12d2277c2eb83cd0eb6223c43488730ee20c54235837702fe1db4692846109161fdaa4fc2db266a0844a545307956628f455a8a7f14aa0b6c10894aaa51f1dbc4a6867125021e943ac928f2942528ca5294a7260e1444108949f20aa302453f949729570ca4a54d10718e1527e98385110ede4a3ca4c5307929a19c43b7928f294e4a04a51930714fa527c0f09289263f0d241d78304a60f52843ac8755263e219c47c9306a93f4a3c4a686710ede529c8b194a529421d543d28df1293e0cbc022823110622cf4983d3071911529e55a8511154d52965488511151d528e55985111549528651e85111475527e510851114454a3e6a3928f293b4a043d28c090ece2d2c2e785430a7e045c29a85370b7e3922947c7a5129a19c494087711a8e1dbca0a876d0ece0c7c73d845d13364a3c54b8ac128231564514499ba50216dc4cd8faea51f44443ac875524a22c3c92dc3fb148949464338c9b11f2254c62d918f147a35d451b4e7b8a7e1514a08819b09b614da6a3c7a51be2253433892811a4250525a5c94d0ce24a045a58a5914822a0c5658cfda3c639ea5a5c94d0ce233f452d8a8514861dc45a58a70901f0f348148c450ece1f341a7880f251d33f667e8d4724a228dc10883231c5a1dc4532525199fa351c19082db079a311458780f10ee228d43b68a45132e254c64a92510a89351e5198a4f1a8e384e3b88a4c99fb18744a6867110ce23e467e925b0eda3aca67ec94d0ce2384c67e949b90ce23e45d088631792187451b821118b607b4191949b046133f664d8953220e0f343d186fd19f9441e43388f91742218c5e4861d0422316c0f69107293711c45b04e1394a228e453d8a9723c6384a5cfca9514a2299c51c8a7b173e2a5aa4cca911446154c550549794aa1444529549594fe0f1c53540bd817a263a787cf0f14b1524e5438ac31aea2ada4cbc3d3132d4f4e691885927a648b2940c67312990ab6156829f0e95403e528825314a522ae26a823f108a22ac03d85d9201d3ee67dc8916a3bb151433e91dd15a61e9c5c686751f5e16dc84b8533220639228eeca27159e524c54183410586150c2e7877514de47741be83f111022dac940549395062b3c1618acd1dae48944898b6b0a86173c9404f93897a01940b68f92a92306fc3db841aa91f2e5445887830aea0dd40948372a91b29143538a409fc7113c32743b19aaa0ec47f1548b837e1eb41a383af08360eb41688bc71aaa5202a20d4411441522654d8a99248e3e9a62fc5b718bd19a633486649c570f1c63c8e2b1e55521e1b6870f0af152161979378a90722bc4825481875e51fe3d78794992f325c644532f80fa34c48d78582a5434a84780525d803e4972816d02d0ae51136324844d00d10a8e99782a305a54c1e3b69306a8fb1eac6aa93510f2a14247b6547ba6163e9a06ec0dd131d1b7e36f93faa8f30d2c70c531f9476458c98f5477885e42925d5c34105860df41e38bab175951d63628e24a8e7105420d82a105a93c9e71b8ccd19e91c3e45788708e1b1c3438780149247248c3bf443b8f8e10ec3f24db785c63c9c6f147158e2a36daa38c553154551be07281730a6951b623493a70a7d) (ReplayFast.packedGroup 6 0x5a478086cd0d8a13c43df87630c8226aa321cad714e22ad45218a29150a2b041618e2a82d31b343b98f010d8a1a740b49111231e48dc5ed910d17a24be42c8933d1d1905a61a481690ed21b3c86a83490d9a1b14950931682d31b3c86a83490d9a1dcc3688f010d8a1a749ad864325420c340b494730f6a2f6c3bf893f16d648c49a79424a66728fc2e88a3ca62f29e456d8a4b14624794171851329093a368b18e8ca5f32ae451e8a6b14fe1bd4613510da21a2a9a91bc77f180a25144a58edd19361f7497c86f514e2423c52142a188360a8420a518f95b64c5c64e9236a1b70d2470c50c98aa2294274dc55b143535be7db82b91add04fe09f898e81bb4c3c06e83069d1b29a4555930b154e0b8c9ba45238eaa1dfc291863685430a8486d46538ca63a345558a9b2966194c8c78ad70ece30241a6876d266527d601e8e6c8ca7194c7468aab1536300474d4653a31e3a342958ab915562b942c8851115362a2485a89f50ca6395c3ba8a748ca7463c54d8e8d155614ac55c851115ca164454490b513ea2b5c50589cf132a173c2eb85d90a8603c43ba8a75249e194c38387f28ca72e8c9278653127d27d656b8a0b139e265456e91cd250e0fec6f6907b180a2544230839113ea4fe2746d18f15ae52fc52f90c9151242d41908a0b139e26547468ae522b208445234e8d9d1a1dbc55c531b8b1630e2948c0f119193ea6312892126353a368648fa9297e463c54483cd14be0c8416d8a0b139e26547148ef501e22e54a4f94af0b9e1744572853f158a2ed427187a71d1943267d494bf231e0d343b48c01158a52f494892410eea43227d4d4c115ca4154a5f8a5f231e3ea44318bcd29853ea65448a4715ae08447d454c3a9822b94a5f8a5f148e0c8c16d8537017e0bd4979877114e9530658a94c1139e52fc52f89951416010c6f88a88a9835304a5f8a5f231e282c4e7899529861d8429b80bf298a010c6008a88a98b490456287751ac64322a61ca47297e297c50589cf132a14cc2c293db29762a22a60d4bf14be463c56b8a4704222a6c56794bd1512441c7d4d0b51f5152fe01e93cda79a3022a5ed18f0cee52ee1a68768a83f162ca0f4e1185b618741918e10a9730844419886311ea25441169019192213648d34fcd84220c8c7e654b7825e2c2a66bc32919ad45668ac8fa8a6d70ca416d936a80ef01d403b8708a6d707b46d352eb85b607b4424936a99af0e3416d8cd6a31f2a6c8c78c09007a4f3455592eb29671e9c74d53cd8696410c7f0860f198d4bae8c792450cde2b945678a4715362aac22193cd151242d419492eb0b222ae43bb8a7505c60df477a8b950ee645da975ca4715120ca45728acf1cca1dd456e915d0c3e484c6944e65959e29d473292eaa79b2a6c555918f1faa3a6a8c7ca5f231e291c191834d007a2ddc92093cd078252cc60087771c322b3c0f6832315ca0b6ca5b82f7017e14d429b8127098205b42e454b790b62c44a5b4beb97d60bcaa59cae5148e0c8c01e834d05b62a6c5558777157216442a58ac50f6a06fc7368415017e0dd474053cda31e0d3470c8acf16ee2b9452f82db1dea2f24a5993cd148e52de6d294b58eea2b72a59cb9511322f3450589cf132a0bcc3c0878305ea079c2578c4b0b0a056c05f87e3116614d47448aaaa31f297c16d8a0b139e265454490b50642463c70c8acf29662b947bf838d1dea21645ca94af0f022aac62592f0a31f463c4ca89cf1416297c16d8a89216a0c845238f53159e07b46d38ae529671dc49204da79efe0e346d3518f8ec2463ca58cab90eee49028c7ca4714be2a2419090b505b63bd45ca8bcd231e2b3c0f6808f24820e343b88ae4a31f157c52f832105b6282c4e78995295a463ca3694af15ca1e9c3b68ac50ba235d4a4f895301e2326c2a18c710bd6081c0448e5ea95f30e47228042a31f297c8c79240a95b007c23390a4a31f2cb40f08771011e0e345724e31833a2c9a6b1c52b0ed21dbc3b3916d0ce61efca56852b252214cc2c286730ede358c5628ac115922b0c66e918e9ac719cc8e6852b252214cc85f825b0a6e02fc2c283e90ede358c56e8a0713222b8456a8a451c662974191821105b63a046288865016e0e541ed83d90d6e04149ab87d10ba6207c0d788e09ac719cc8e685850ede358c3398adb15ae38c435088649ac719cc6b188f912aa49cc2e792698eee03b26b1c76f23522dc422e8d631ffa1a8493454ad8a561da49488533295342fc3b78767295219cc3df83ab295707f418254a98a5645b43d88676a947039c7e850479aca2dc46c2c5cf1b0925ae07f896a99ab2be41c6904719a9070e7798afd14d9063e20d8413031e070aa4fd42114bd52765398a6d14ea299451a8a670dde3e9c6668e368ccb119c332545d82de09fc18183b8a66711ac9998a889d83293c16d949c85570aac10f4e839d064ce47668ec11c6a17b42a589b712f227bc548945d160d527651b8fff150d526e38f8c5300f2084451a4c538dea314a826c651149e28cc78683cd2099505616d865106420f349bd8c51071a458c108907b0b2228f2a07c3cd127e252c5b587dd17fa2ecc3cd83f51ff6176437d8eb49e63110c79853db85b64f4e19a901c97ab0b6c1e68bd4a63b0cd457d838d281e2512798c6b11e613dbe2a98a2a9963348c7b7800519623a02989c08b036e))) (q (q (ReplayFast.packedGroup 6 0x29ac07880a3191a2f1443188671936078c37f8ba111f2254c3e38c510466196c9188e3d014105e612b8179180229b262bc6f526ed2dde5bb8a4d18ae1ec4a5f89d098af481412b4b7788d629e412b867314e228d41088b770f661d8a5bbc97113ce26c4532911119611cfe6f889d08ddb078462b4257946a095c5358cc50dda29c453782110e7e173c2e8853f0a8629b422e80f10f622f843b388f511f60c7c7088869149a0c6c7ea91108e7f29c41088cc50dda29bc39f80f10a8a11745f088f511f238444aa8a4d1a42352a39fc6ed14e20844533873f0f6637c45e787671436348c68b831f008a2f1239fca71042229948888d4b0652103a12bca6f0dda11ac5388a3504221cfc12b85cf194a1dcc539473f8ed21d8c18f87b322221cfc5f0845d0a7e15142e780f1081e352a39fc8fb11f221a44aa831b0e36352a376ca710e7e29e4376876f14d51bb6538873f14f229d437a8a6f0dda29b42e887990eda2554539891924c11bb65388cc516ee1db453a86ed14e12dde5378fd5149a348c5bb831f1ac228d2930c69f18d6299a662ccc5289144f6a238a68998b14ac5348a6b0a2229c45378cc51a762994538861d12e2279c4d88a3524c229d423587b114f230248458a4c8ddb299453986ed14de1a7c48f8a34998b0d345bb8a79227a1cfa0bcc1790ce6026a0bcc179035f46f4534417994ea0d340828a7107d225c44f38a3514ce00f437a850120aa4f3453c8a4d248629ac2e8858b289e1e644708cc50d6e1ae44a981550fca326c40e8d23035e0c8c0bc52438ee6358a272c50d011613949215377866a0b6c1e69378a6eb348ca4d534f83ce39c4223533d89ba0a3c3f746b58d6a07ac7705333831a136a45fd07128721f8c45f890d0f352c2e808892b16154c5e37d92d9879e1e6a968c3390ebe2e5c57d52a999e21dfa926d43d14e9455e2e7853d22ae1e6291ac2e101920bda738c7550eb239c28c1c44114cd20be417821698833c1431c863703ce10ea0d3c2c318823fec0d387ef0d66349a8accf010e3143c65e585dd0b4e48d48c14fd981ca2e743248451089e3f64034504f8c961c640fe80e90a6a170485f877891bf251449f8c9b16d62bf4590831c8de31a5434b86f30de2237a615c2e30f961f1c3f98f81185540767d785b701ca3c945ce90b71fb34ef406d4f03a5a214fa764c13701793a7629a8f2501b53a3635086ef289d39e628684e30bc614fa72acdbf0ac61dfa70dc32305ed0b362da90a30c02180c1664dd38a7e150c23480bb23d6020c29a80150b6a428c12283a906e5354619493f499ab0d049264cb18642456262cc2ed19a9218616d886097ab1dec96c4b4b86422f52582c0271609263e17693b8923f18748274141803e3162070c0e1131d04f609e898e826f04dc4c740ef8282263a06bc0d7131d036e06d898e81b303644c740b98172263a051c0a3131d007600e80ee828b00740a2401b80360512081c01b020520965108a231fe228c2366ca3d0b2228ea24fcc6114fd0206366816915ce3c0404088250b7214d4072849e904b1b340b48e55159102063668aaf02d20202367c79110490ef6a0f8a5685ab295403c8a6a853b194c516416b947a4ddc55a416982d64c04366877302d21b4478086cf0d8a1a7414e82d5267a06f43da891f00f20ef45538a9714e20ea4a39834d1695247e52a8f0d1e06294a1dec2d5267a0ef437a8a4715562ae419182db1e9a415a1dec7b5180a1614703429d82d61b340b486c5053a0b565318adb1496144c80e429d8d8a05ac3b981690d3a001414e879d12a625444aa8c9b172a246416a8a57158228fc16d8e1a85ab35b455c8ab51ba62a4214ec7730eea500a0b5c91f053a266c0b58b93260105ae14e891f260205a43b986d11e021b3c36686c50d3a1dd41e08ec902d63a740de8d5105aa02342868f930c36173c2c28e8c82d73b241ba942902d60ef420c831f1cf22f6c65893169cf343c430d84e50c290ef615982d5011a143430d8e7924823f6498b429d8d8a00f448f83c1260205a43688f010d9e1b3434e865303720d3414e8ec9077a1054159837502de39b473c8fd923353b263da8e9c853b0d341d4841105aa0a741b985c72211247e98086cd0ee605a478081490d9e1b1434e933d0eea327c48f8947127e24645b5923103121e5c99983d325523bc44b889b11d9229b299ec7b50b72381e0de8e06a6031b3434e86c502d235ac3ba91109ad74dec6b58edd150a293c51b901d85b60c8c9bc4d6ba66a27b45c2d04d14b527b64f6838d01e22e146b5446da10e11b49bd9301266a4cf478686f505b6271c501898d1486443480e533da6024cd4602910d282a4132980cedd14fe3184602446da67a4ea49318ecb0dea0f3453e8a3714f6318482b821110ca25142369300a67b4ea494592630dea3b2c1e68a7d136a25d451b92f918c2415c1ec82db04220c8c6618d1910ca25143148627021a231c64d87c70a5e02946465087932a273c5058ae50ca6297c51690b51512421c555522b8dea48aa7ebca43150a3f5c53852f994fe144453e52a198d6320453d523794aa424c535523381ca047a7afc5b91ebd41d61e19074937326e450e832f146d48465728ac514ea28b4544921120ea2ae2715c1fb03bd05a63ba8f010d9e05a40748e2b06924354186864713553a3691993169c57) (ReplayFast.packedGroup 6 0x292c66b8bef22ba0cc489387b31811335e66b8a4b06522a3266bd48d19ae0ca45414cd7a91a1a9c1948a8699334d3452c4bef97de292c1978a3097df52341978beb94561a9c5134b6d8f6e435420a8413037a0b440344b6396da2e1a0c9cb630326006a5b1c0bb032605124e8caa920ae2ada43ccbef0e0a3b6243aca4d019629dc691921c8bf70c9c16d90188a071c145b144b385b60c9c1ca8d8d19c1120e1e69430835f176464c4179871a3fc2065c0cb14d2299c69c848314ea05e40d78a350a0629940658a6914ce19bc5378443141229cc2fd8503222217b42418a7502f206bc51a8a6505860ca40658a6914ce19bc53784430966279c4d892ed186633c44a28947127e252c3ab8f65193624645b587dd203224c46388ffb0aa63542281c50314ce032c9158a688a07032c5348a670f6a34e20d7c1af1436032c89e41af835e491452641af8a0629e49d88a6d019606ba281c0cb14d2140c9078d3a8a0712cc532897113ce26c42814483896605e44b889e7136211ac53c8f5f14ca120c0208a4d0a074f6c51a448388d629e40bc8483139a2932241cf5f14de29942358a790966335c51a40cb8196140a132c34f1c31032e6b08a1b04ca293425983e917d61dec235876f0eda29d45358a7314ce28d4022833b13a229bc68b87fd11ce23c4445883b16fa08c411a82bf149a0cec4b889e71362348c10482f305ee032c061839910ea21f443c88110f861fac4108483202527464e8817897d705e45f589d18cde2e4c6b089d09ebf1f5c0bc4beb82f22fac3eb8a7497d729bc1328a351a2e348c6b08a1b04ca293419d8a790d6212cc4b889e713621dfc5f5894507260e5447588590c7e18e417b80c31fbe460c3f14d6194ce05e451a8265149a0c8c69184b312e2279c4d885031be20d3460087b30f5238645368a7514f229bc68b8cf10a0221949548beb0df21bec4a2893f07260e544758c9b16d63aac80c93b48a0728d41328a4d096625c44f389b114ca140c9ed8a788a0711ac2818a65079a1db4a4e450394ca05e451a8265149a3e8453a85031ac229e2281c4b312e2279c4d893da84cb52fc281817913a23e8453a82650692299451a8d618f4e1db48888f5314e63504537450382f227447d08a7504ca0d245328a35063e29e4281866f22221cfc34e8d610da241fc5394ccd999a32026b0c265063e0d244e881791f4229e4281866f0e7e191c326845109e201a2323c30103fa191c698d0a30a751cfe325871903fa07ec7af45e9808a19bc5d68c8303c2081c32593651a15140e51a8a6514ea0b0c2f68a1b0a3a12cc4b889e7136229bc67892ed128a251c4a588eb17da24643ee92fb1a4e3b9c26883cb222236bc28189f90fca0114579820d1905140e27e8a6687970f2c0d283f484cb27440bc8a671f3229d450d84b312e2279c4d88fd51c321d9c8888a65137228d43d382c3008a29e46788c0525521be437d8945128e252c5f689190fba099469383f51ff613f4872424ba326428c3bc81f70496077a259c5e9096629a42c2897113ce26c439f87a70f6a29e45328503149a39bc02145038bd21cfc3d38179096629a47d084f10a0619bc8ac8d3121e21de2281c179096629a42f48fa10b0a410c50d8533086e1cfc3da8a65146a0ca43d38a7913ce26c45378cf11d7643c453585970b2a140c4a988eb193618dc31f87570c42261c079933e8a0714cc29a8fa11a96173c4c5938f0a0643e239fc179096629a42f48fa10b0a1cfca5f8d599faa14cc2788cfb097639e239fc179096629a42f48a350ece0c7c7a98a6f1f4229d42c28a4d1a46345c29a8533017e10dc17b885b16221ff47558a730d6217ee3b68a788bd317ec53a846b14f212cc53481790bd22934338858512e2279c4d887630a6a1ecc05f804314c917ee2fd8a651ab229e43d4873e9ab317ec532871f14da12cc534858502f21dec2c58a6b13a20d342998e190ed2012c3b986e08bf70fa42598a6913a200f42fd93cd1a464cd4a0d45fb87d229b42598a6913a217ec51a803d279a0b0c888933507e912ce8de84b314da3f5453381790966356453794791ac135660bc8a6d146a29945338fa114ea110c6ac8179146a29947d0921714e9356653c8a090b2229cc3b98a6a896705e46ac8a670cde29bc221867114ea29b42c292310f6a498453c859114d617749c786111f26143425991d2a4c3147482a9448a46328d45268a65263a29e490bca090eda29ca6acca4d14da25c44f389b1276229e42c88a6b179603c45c98a6522220c849d68f7e998b2c3c3ab8c8884af117432d4179a46233145328a350652095c5388b7714ea05e49ba8a4c82f333145329261146a095c5bb8a7505860ca4538821114ce04142f681790a5629ac534897113ce26c460487a7222229e437a8c53281e485c6ac82e705ca41c47f787e308c21f0a930ca1b14ce05e42a98a68a46305e469e4cc594ce05e45348cc514da1ed4915cdf11ac3154c50d4cc582f2152c53442d784960a140ef829f05ad2dde3398b4682f32ddc53a8a3502f229941948cc514e2084453394bf14360114641922b106105e66628fd502f133166628a71146a2ddc53a8a4d18ae29940bcc17913a133165388a3516ee29d45268c5714ca05e450d86f50646348c108825712e2279c4d887b514ce01143b180b7262645b42278e290206)) (q (ReplayFast.packedGroup 6 0x61c4d987b3098e01cc69a8c0d269a1a74a468bef04220b6c3b18df117d602dc022804b1c523fa40788c8d178a218c0f68bcd11661bfc4e289ff1b1e1464796447d93661dec00b8d21224d061e69d81872456335a0c3c8610ef6005c893847d1a7601cc2958fe90b2226cc3d981871a71218669d8beb0aa634e239dc2db03da3844a5c44819a4202da00bc017090113a62cb8d96898f01cc930449b8b0a338200bc01717d6157469c401793661edc0df84c71a76005c24d87c905a21614039875d13661a743bd8bef0cf233843a5871d06ea0abc20b40178d3a26cc03987b7037e173c2638d3b0eba1dec5f78cd10dd6005c30d81d72145005e3db85090a0e19e401e874b05a20b3c03480150336005a263c5511a71126e85187c8880b2ea4433418788860d34288803d1cda02fc29788c916223024898407393661dec03991270ce2061c3d984050ed227341a744058ef601cc89389b3030e1ec466b87b322c219c43b4948d06963264002901f019635d43bb8fe8830f26cc3bd807317b2449a039c07322c20cb489a81870b8a10120c3c18712a62ec4202c07319f245820c3c073226a45843bd8bfd17664aa466b832d269a10142ef85d9117a061c7f48861193234e42a8855d1a7647845f5440580e645845fe85cf050e101469c4491a3c23fa2202d2a919ae10149c78014880b15745f584038bca28521f3c619036e1edc39d850920b501ce03992a9227a335a039c77b0ca226cc38f869d291a2fbc202875f125e24d44968b9517422dac57f80730096126c20185cf098e281c56683e70e220054264936509222db466b8777213d0f9e2638a070ef626cca468bef0ebe24d45d0892d16d62bfc039849b0ca21c7c0ba8b6d07a60f9a263c77b291a2fbc3af8935174224b45b58aff00e6126c5d8934d0d4e131c0ba84e90bbe1c043bb920a89d31ddc8c183d305c60e1c61b44c78806173c3bd89b3291a2fbc202875f126a2e844968b6b15fe01cc24d869d009624bc5ca934d0e22005426493650922177c66b8f5107cd100e3bd8bef0ebe24b45b5807313aa0f9e3bb918280e70f9c2028403002a05d43bd8fe913662fbc69c875f125a2dac49788b1179a1d74328934d0e3e0a6c66889d52306131c2ef806f00e615743808beb13222b3435e85510fce34ec8c48c9924de0b6c4bd877d104236f2263c04d0b2e33840a785770aea10a426b8681091e272c78343e7880a100c00a81750ef63fa41f389b3291a2fbc3af892d15fe2dac49a8ba1269a173c2e885d719ae1edc0db849b0bbe165c6708375082e1d1c30c449b9fea0f64171879b23061c0c8e94403880612069548cd6880726cc264877b1fd22fbc3af892d16d624bc458934d0f6e100c14d879d07b6177c2cb8ce1029e15dc2409026880726cc28385cf1a0a409c24d84b70c210f9e4d9877b17de10143af892d16d61a741e083e707be1c4400a879d0b9e4dd435384c728b61edc2838d05204e1d3c24d8403096e185a263c9b30ef62fbc69c84050ebe0f9c1ef8015125a2dac38883c10f3a173c34e804b1ac21246283849109d2131a9bac9b3291a1dec5f784050ebe24b45b583e707be1c4400a83c10f3a4d943cd8aff126a2e84328871f140e474c5b653658ef626cc34e85d91b263fa466b84690921474e69c8ff5041a0a3c16d8233193201145f591891f7d0f9e1e089b3291a1dec5f784050ebe24b457f8b6b0ca21c7c8c191d31396281c1f38de3041a243a1f3c17507cd474e8c1934d05c60f043af83e7125a2ec40ba8b6b15fe30dc5d98ff5070e13d2202c77b13662fbc328934d0e3e0a1c20283c107ba1d7c4968bb116d62bfc5d9918305c640642ef804d070e30dc5b6440593660b3c046877b17de1a743af892d16d62bfc2028d9307b617ec66b879d19321edc8f785cf0bb214246828fe921aa125c20b87770c1a06f48e944059a7210146b0518394e61a9c5374b6d9396243a202c77b13662fbc3af892f179a0a1c69c934d0d3a47bc28484050bbe12cc64c8b6d068e460a202c9b30d3a47bc284877b17de1d7c4968b6b1a722ecc9b283d30f2e175c7f48777080a482a9b2c9b30f6e1d7c4968b6b059e2754668855d0e022fac53981bf25814d3635d86ad15994bee2f185e500294aa62ab8d38a13f1a9c35d89cb140e264484f8a728e3b1d2c273871ca4c32b2c3538ad4a457152c69c447d936611f43388b9288fb48ac7ea877b242e52345f78acb159a4e2410880b71c52346c078847ca46316d429a522ba42e19d290ed2171f3226ca90bc75d291a1dec8938acb242e08441a6834b19322a0c4ff8989138a44d465852178ef6449c4d98f990ece1ecc8ad51bd800a032a83fc2d1214504761a390d501c6047420a48c18f6e1c44460907ea27b26cc3db877b227a1d8c893513d93661a743db913d08d241fc8728d390a8603fc8c1c55d17d544f634e89b30a7e43963db85e30bca41fe3888015059e1d2a7afc5531a753b66172940a9b1b180429a4d618aae335a68bc5450a7e03fca32403f88ce11a401f4cd799ae2afa2efc4f5159a1af49ab44f58d5e1a9c9aa44918f6e141c27a85df03ae124468b44c78f6e131c0eb8d1780d246bc96b4bef9a2e52345f78331224d335e3538ac297df335c5f7915d1aa31ecc6f84d3b95521a9c5524d3995321a9c54a4d179496345c1918a629a2f) (ReplayFast.packedGroup 6 0x88c31b8d070eaa12fa271ca8d128a254c3bf8afd093e1dcc76a422394fa110c47588c719363b8431b82230eaa0c7425fc0f11796048c24f8c8a837700f43d380cb0ca617b40dd8329148228e44b489df1352292c51d90b917de20e42218e631e2625140c186f90df623ac57985db21a218da0ddc0cb0f4e194c0dd914715a6377425f8884837706ec1618a4b17de251425fcc9b097d06ee88881050bda06ec1be837b13ae284c25f8c9b110a254c1fa8bb31f6e22f475a44bf9a0e03c408d41bb87e22214441888119362e544368b6b17de275c50982e31a0e356c80c84e315f904666008653003a04640dd87a726da1dc488884bf14b2293c5198d410eda48fa271cbb327dd12fea2880ca8377300400e81bb08fb032c8cd8079016906ee00e865308fa12fc5418a7b146e293c35883230eea06ea25fd335079a1dd48ae846d14b227b451941bb93d625d44da8a37149e3b5454381ed05b64af43fe84e3191d046600e8b9327621da408c81bb08fb4ea43ba937e837700745c993b10ed2194c08c81bb097e0c7c0dd847d0b86293c519928b0eea27b66a08a5c8b8706ec16d846d13d625d44da8a370eea07b49338a87191e417c95e84e3872a239c5e48b6b122a3bd494287251f3a0f6484a446d85b611b225fc31f14b22a0c569938908db0f347a68af883771dd48ae4119863e194c0658d232222466c7a692d50d62371a00ec653003a1d8c0dd903521c211a45ba8119097e1804851854301fe11b496944bf8ed2438481a84690a6a12fc07280db0bca42dc236c01503f2373a08cc01d0ed2194c0dd90e1206a11a45ba81190ec64ec45c9803d27662cb449281f903b20b64685846d21f22c9c38b8779097e182429e811f1b6635c40b78372897f4d7c2a1446d965a07e42e18c210a8628543248c2d0e2e1b9a08cc5dd1796046408b8613187e46bc610917483771da418f93b1172634ec3bb84bf0eea11b46b592631d9649c41e6931922523b0447a85612091007601e8653003a1e9c3da8761023603c40dd425784ee0dca0ddc66f0b0218bc0dd8edd1d1628dc108832305b6095a0ddc4bf03760f3427189ec8b03293c52d93352099138e3ba846c897f4ea49bd42578632358443385cf11f2095c29f446da70242243508a4515aa315c54341bb8196466c03c91b30b01046e6078542803b19bc01e86530ece37c418f84e31796150c5c685450b9e178c5da8457002a007c25f801d0376046c30181450a6e2e143278b0d124a09fc3ca846d1a761dd41b99381264e42241e086a112a60b6c5228ad519362c3a5c2c69d173a11b200ec66f0ca6047c30d858502e2051400e85b7214634ec1228b850d3a4c049988d6b07820dca5c2c66f0c9e116c3ba837327024c9c1e089511ad62e549b044bf8a1a12fc0338b0c89c71d9c08c8b850b9e12f430c84e30a7d2e163b3831f1be219bc5c28df10cde03c43b3831f05b63586946895319360c6418b83cd26a6498a69dc0cb00f22e1269cc5970fcd335e47f85671b7d326603490a30c2212ec2994c2d855e4712606d30d08ad2fbe358906497d72ad45538b6d15092ea60db801496eb30b42864b6d8b222e8a5a0c323065e28624d9c42f1c95267e1038d0a92f7497433448c98422264a114ca4d0a6610dc3ba86b10e3e18bc4f1896d1e1629747878a090922402c48a8ef0816b296452f8a330d62278c4d6896d06ae232429492d50f02267c1c382291a460f4c00287b51be21d9c50c8a51063e3bd405a855314a502d65e4858506ae14cc29a8491086e3aec05f87550c46188431f90f1246e16546fe898701e602d2114ca5f119229643588781070e267c2948a61000a25ec5198a5109be14742f686b113c626b44b6892f126a2d345e48919114629547ac8d7d095613f422e863f0e5e08a423f497ba5722982464c9451762232426f8a609193252c3ee8b9506ae297c5198d23211e0f4c0028a4f0f6a1d9c18f8ef490c301e452745df8922140e47a8951208d12465e48b950c6e3b443bf447d952a28e453d8f1514a1061e3bb80ca80e334e400b91610ef6061c8938cf90ef6061c89385511a7615745f5855719ae005c8b08c0d125a2ec423e8b6b00d601c41e894310f3a32642ec849088fb131c00b9161125a2dac83480731a6a24d447c850323da24bc5ca934d0bbe01341c887830b2e16742ed91c088e30f449ae418788e211f4430801722c22fac1958187072206a489a8889a0a61e0a430c0730b0a18d629a8533284e38a4a0c853e830f1dec263948d0422005c8b0847117d60cac0c38fe9269a18d456686bd0dd244d4383870526ae176407a840f17f918d603980170d4e456a23ec4711ebe2faa238c9b308e2326460494bf0f6234ec2a58cd688e3131c0399217002e458469a847d086e110c31a8d3b013e14dc42d948d017e2e845a084711f9911f600b9161071a01cc90b8d35259207b4a46444b80ca14242608cfa830f01cc29588890a6642fc12d89b30d3a218423e8cd7002e45842638c0d269a44d40c3844b11ba1e6c4a289cb140e1c1c95648898d3a26cc039852b10c2335c00b9161098e11f48468c0d269a012c3b4831f226a061c46e879b110a272c503870720c62222430d199168d11f64a98187802e1dec89a8c951936131c0398d35291a2fbc1088c5b16ea0c6a00bcd3908fa32643bd8017224e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x252442c88e30a9617f455481a1279a049c52e80bf0646091a0d4cadd159a2adc54c81a914ba15645618b831e6227425c1c59113a302d455441a9953215647ea8ac282bf499406091cd0cde457476b86ef053a2a6c5238ab90256057c58889471749057e6d28fd514bd04ae2ac8ef2818347343378b8313a2499476a91cd0cde2e0c76b89d10c3e45745c289cf132a282c14e8a9b148e2ae43818701174a251449f894911d62dac82f8d4518ca06bc38b81e503d610e43f987e30f960e442cb81a9025603040af4ba5a0ae02d45554b85a39a19bc5c186ef13a33b5c8ae8add15c2291455b8a870df21bec5c280b513a12e1656e8a99128a251c49f88eb12322dac4458d2709fa2e1431b863f03d62e942cb8bbd835e4d5a5d2c6210eaa281c4c889cb035e4d5c3e98af3115a3c14247812b0af12e1623b8a9897074734337915d170a2b745708acd1532291455b8a87158650f42808b82970b1bbc14e8a9b163315645624a15869642f4a514a03950a271c501898d24c64daa4f6c53f0a8a1794986494d8cde52b2479c3832121237e7798afc8fdb19bc32447858dde270239ec3af05420c1215bc335056e0f3c3818c7c8e2f06bc3f7890d1a1d1bb65058995139e42d47bf46df8cde02da307c30903fa2e9418345c381a6001c7b9453d8df2175c66843b7876e0ed66ab83b50a790ede2e18b9d01d20edc81145c38a6614d40738a1d01d211447b6806914f61e540fe86df060a1d842ae8a8a8a7b355c0fe830b1aae07f42e08b9d0a62193a23ec58b23bd10d603386dd1619103e5ce8794880f0bfc53083e1a102286217fc34f05fe28641f08f9914bd0f86528871f24b6386405a941685ff0bfc52983c9a4a2286217fca33149e4cd41a782ff14b6084405b8e290ed21d9c07886770e7a1ec40258a57251629541ddc40f1ae90bfe52d82111432278c4b689ad14a2011405b87691c5219cc0788a5f0586320c4188ba115fe42cc443831b06320f2c1e482e705ca503216bc9531762434a166cb19161d08a6081808b04ca2ed205ac119023602d411486010b6a16e42a1853f1306392429b42298a660b3421785350232046c22a8065213247ac05a80a3093a1ed44a685430b9e2f2c3d3847d0a6a02fc299843704510b3608c85350a7e15142f284da816b046405a853f0a8a179415884db2461092e841909923e102d67268767063e1d8c08d8119017e02d421b842f1a5e3924756806500ce127488184bb2332426464c8cfb0146173c203879508fa08a61ab877522ba092c114911c8497290452387ed148908a611489ff138a262452c938915662b3476b894f072a1e644a9895110b2396479682f68453366c4788b1116fa251c3bf917702ba091c1148a5e848f07b45d740b5817e1d9c18f87630236046405b91930a6626ac234865f08ce16d485185b721320d3c24a91eb2626150c00a82cd01961de4123869b0d3a466c84980b48237046408d87630ece35642da90a30b6e19dc1588e4908ce198c29b80e1060249ac12542b18a7e15142f2816989b64c34a21411b8232046c29f85450bca180426d853482371e9c7ea811902361da418f81690562161416b87750f4e3f548ae915b1a6a4e6416ccc0b0922254216bc0cb2222463c1719281219e3bd2158c533284e14d20b4c11b0ed2438423481690a6614d422a830101c212ec0ddcdcf224505a68708769063e1e9c2788fd5023216142d386010b6a428c2a1845501e2064c29b82ff060203844c583e3195a032c888824b0ef2081c16b869d03760ac40b48a3111be4192158ce6515c906ee54688df25d905a618d88df10ce1e145d08a9f20e6292a08dc119023643ec29b8533232613c42a1819313160f8c33b90a30f4e119c33180e1195a092a08dc7a71faa046421b8e49085e019c2da84bb098614d48cc80e10236173c2f185e50a7a115c00a865f0cc60b640b48775049a37048ae82b103c20f040dd8bbd0c7d06ee8ee8a4082d30f8438b8778823713c47ea8543235a184a08cc11918120d2c08d904301ce183c884411b8232491460487a70696300432981bb0c5e51e45e8803d0a56170c0659111231e138c0b4811b077607ec0fe864525a601a4249843508ba1bb437586f51db61a6c521837d046e486a376d18f22fe254c4a88959192a2e543ee8beb0cb61bb41be93528ddb41ec366908f093d0eee3298c01023230243d381bb28f22f4429585c3019644448c784e302d20eec1a5830487770dd41dd81fd1d5e09d48d0869b0dd641ec366849f1bee44322e1d47918121e9c329852b0eea4e04271d1cd097e1b3424f910d0586138c2c8913922c62aa41e68ca50d42158c9c844e3956e48944798d1a897f12fc93183cd24e2337498c44bfa39a4a1c60289530d42326c64a8a8715aa33bc52241bb823230243d38c0103761dd49cc811918121e9c0dd834b1802194c08284bf09c629f41e687752655138e3bb84e30d9a127c2c88ecb1a821dd455b44e38d621ddc3bf894511d6231c2718a7b25f2110c77086ed0a5d138e3bf893f16d617b41e68fa70eea291455b8a0713960b0c194940e897f1ddc1a581050bda27fc4e28a83228e29045528ab306521644a07877f0eea4872111c677248900ce019908e8377046401e8c090f4e032c1a58c010ca606ec5418a7b146e2a3453e86b10886138c47588c71936) (q (ReplayFast.packedGroup 6 0x9c05387eb0fce1f8c41488451006204468f868d15f634ec696833701a62db4292813500ea02744594d3b839634ec0f9468d95561a3414e4d3b987205441e382ed06ae49049258e2116b6220403a86fb16d604d42b2879e9a3f2e5457c8c39095e21b41e38bf302a20b747c1884307062f3494a8e4513830bd417c8335066e00a40e5829d0fd62bec4e048439a3e02fc4214d1f979a0e0c16e82f50646277a687cd8b110933de30e85691165210e5ca88431ed227ca4fac0bf05f207849904843972a32cc5e685990b2227ec4fb8843141e33dc05f80cd13b627d44ff8b7700f127d65e689df127624a418f89f513d533de28e852b00de01b40358051009a013c1c182dd05ea0be418f8e1926aa07b44ef4843979a0e0c16e88430a4a480a421c84305ba0e0c2c88bcd19ee03249014cf785ba22cc5ca900d00da01ac026886d19ee20544208135013a476267bc2dd1166013c5e68383104e07341938d2c839b18cc0e64843972a1644806806d00d601344368bcd07060b7419e83d305ea4a545f980c90a4a04d4459881710860272677cc671871337625684ab0f0d32862cb8ce09933019c03185ca9923404c2974c8b86fa338263ec5310c1d0ff633683fc96cf2d9c3974c69876a3f12616c795204a03a45ce4c2985d221224e0c82903e51bce30f87eb0fce21143e5842113821a5c379823e981f09fc0b7806898173b7c9764bc199221c1c1e78bc0894315d4358877f127e2dac4a288c70f321e7414d86f903022bcc4548c0b094210f42474c0b986614bc0538f0497d7348c8fe4bd197fe415a5deca37150a3b747134bad81063b225d2c6711ca12e16073860e93a302fc0c8811e933f14cc29a8117822e38a241ac3490f7d202670c80410fae0d3a240c7d7090105a629f8545033605a22f4c5090bd11c860db905a8c8f07dc0ef45e98b6a33ea13dc34d037e106420a910b04f601a40b789f487971ed400241c58d4235b2083c1c5020e042c57293b1170906ee6ce829c8217041c0859385053a154c9cd410b838a042c76a8b931de6041c4e8410b8ef647340e286eb07d2042c78587690ec61efc33284f1016a382c39f90b708d2191ca34917516ea14c40dd80e08257373c00a410b87d2041c0e2876905da194c1a74107838a1bbc0958ae1020e1da43b1834d148a0f2c76a87bf263a042c76b43cb838a4914785410b820e07149078ed50dde04ac5708a071322272c8e686eb28f2342c785820724e232c2083c6ef28ce041c0d09384820f1bbc4cf8ac328ce04ac5708a071322272c0e28b931daa1da418f83cb02163c2c8a5894b0fba0f340218d1f020e43d2085c1c5239a1bbc4cf8ac317263b543b48a45058649c41e5831f28ce04ac57086eb0cce081c2f4915d0efe25144a58bed19361f74641831b02160fd22f4c6ef038a47344cf8ac30ed229145c9927107960c7c76a946702562b8439f939b0d3a17a441a877e87970714377899f15861da418f8b931daa1474a33812b15c21be437d872124e2291416183cb110622045ca8b6b10122eb45d2838f1e952eb60a483910f0245dc34e8718974b281c4c88bbd1eb1202635b85950f022adc3bb8d4c879741f41f88ee707964d5c6a685950eee2ada390c1c50dde267c5618769063e2e4c76a946702562b8437c86fb1e160e34390894b0fba20245d282470b2a2eb42cb9357079a41f25d6c3d1034a43d25d2cc3f017e424c0c348098e461adc35c944b1dce06949ab47218dde04ac570838d239a07143758af922ee1a743908e0b0fda1174325939b086e07845228bad008a20224cfd4670dde399a0d3c2bf0d7231a2095c1c52762069c0959466834f1dbc12391cd038a4ec477985d1174a3b5437c86fb0dde1bac3b4831f0696291478581a705b63b5c4cf8ca0974b3f940e2c0c117d63b543d48df1038a519c14e41c5a39a4e6c3378bd1174a07125f5cbd1038a473433780b517d61bbc5c2412b82564e6a5f5d1cd17a207143378beb016a2b0a5f5c3e917a20714060803d0bda462c50a8bea834f0cd40f685ed0586281c4c889cb07d2524c938895512b22d2c48c87dd0712069a5e8c0c10ede091c8e6866f1dae00f43aa87590a224e145e88a45016a302c76a918b142a3c2ca49832103da33da605d44517d71dc491f4bd181821dbc1238511270a47349cd866f0dde0a745d2c0b502552e1677989d1853a15649cd424795721bbc55b41c5a70a091c78589d1038a2e0e7b78a98838b4e1437781c493a3030432986ef153230243d3854b1de5091e06089d10f52091a4e8d385038a1bbc54c8553145637c4123d1cd0cde4e140e286ef1532154c51582ed01821dbc08c8e831de50716329939e835307140afc0db023d03068e6866f01823b5c0af86e122ba1bbc14e8a9b035235142218aab233204aa0d4c15f0dde473433780c124ca1b84025915d1622251c0d4877f0b0a14cc8ea41a98182057c37791cd15360a7433786e12332154c9c2415fa39a19bc06086e102be2b0c8cc93850342046451541a18aa62a620afc0c1239a19bc76b8ae115321b84025915d0bda057c2c285331ef9057e56e815f0ab2519a0afcadd0a962aa43bf894510b229148568a5d0a6e07b405f8c290eae386a060d1cd0cde4574060815f15c229140d48a2b069a2b3455b8a45153200f46008ef31b8638cc3bf85d1128a) (ReplayFast.packedGroup 6 0x20544018112839b02ac292815b0b0a12bc05f80270fa22014089c0d3067e3ce2061cbcd05ba0e0c17c8b950f06056c0138d2d0186149405581cd0226034a0e6cb9507061e0c80684af108621b416e87ff100a20443e882631f060dac1eb85690269030e5e682dd07060be45ca878302b6403425780271a5a033442188b3039a0cfc06189d315a23f7c95d41cd85ba2e5480680710cfe2f341c182f91a5a033417681cd238e2b420e6cb9507061e0c0ad900d095e009c421886d05ba226422387d10fd6205c40288450b8648542c8827a813b210c4368bcd172a0e0c16e900d0f06362480284af013a14741ea8597039a34b417c80270fa21fac40288450226170a0e6c3d510da2e541c1871f1b1240143c1900d095e210c2cb80290fd6211457a856910520b74459800303990f5604e851d172a0e0c3c1900d095e40144218bcd05da27041ea802913ea0cf40028f85196717b47ac49f593820f545ca900d0d620e0c3c190051b1221b467b49c1972a0334806869d0d620e0c3c18585013a14745e682dd15762b444fa8f38813b2e5442180cd1a3e266438f8aad205e20f4408905913820e0c3c1900d10da2f3416e80031966027417c4d1f93822e5438f900d0d6240141c18d890f0621b41ea800319ef32cc0a891d915ea072c7ae8840996700a45ca900d0d620e0c3c184af200a3624421886d05ba1f443f586c9102e20a442288b303e62bd405981cb243109ee5ca905907061e0c806886d05ba149406488b3026a060413d43d5972a0e0c3c1900d095e40146c4884310da2f3416e8d2d05f20cfc013815b0fa21fac40b8805108a170c04ec525019222cc13d83d507ae02749f4427ba52a2fcc13d809c93832e541c180cd0e3e1e0c80684af200a3624421886d179a0b742af8ff10b2e3fdc4be89bb0fa21fac3f38805108a000c3ef8d2d05f20cfc2e147df972a0e0c3c18597201a12bc421886d05ba1f7c4e04b4396b64a5257ac38305ba0d9c8ec829316b5270636488b28ecb210c5ca8383201a1e0c2cb93f9095e210c436838305ba1d943ef88b28ecb18b43578764934f2a942c88ab291b7274c4cc8af490c303344cc89d3108621b494a8bf3047604b4a5b476590da396434387648fbf15a441081cb23b11d966fe836a8d9309b487481cc853f4e9c71840cd979a2e541c182dd019a3dac112829f0f6a301a14fc6c9053e1b3617688608d93089414f86c90d9a2ddc54146cd853e1b245e68a37064624ea364c225019a3e843d8884310da2f341c182dd1be2149c5a182f503c202fc61f86c912762ddc5598765138a1b346ad47658dfe3964565947515a91b365e687b11be2149c17a80a7029a02fc0f088a5172a3cb424e85950f0e1a7471287b11be239340b446c9979a0e0c16e852705ea2d0c452884310da2e5450b89a9148628f46ad83d301861bfc94a825f039637f43e1859510461e1c35d81f28a4f0bb45a08325142d0cde1e98f8285a71dcc038427b80ea04d2066cbcd172a0e0c13d852b05a6033419b852700c21b245628d891e3d1b263d98abf20de0d349c6452784f62e5431780cd07061dec2934337819a0b4c13d8b9507061dec55183370c5e149e3b9934a866f2e541c1900d0d3a14ac5e68aa50cde192c0f08d2d063e41bc3d9877322e50336169827b0a56033419b87f515490cde06682d304f614ac5e68b9524022aac338920f14420cdc19d8a3a819b0b4c13d852b172a149c9008bcd019a1ed416e83830eca19c414e8ea1148d149e16987b504f614ac5e680cd20de0bb429386711b8d149e3da906f241e23cc51340cd87060b7418f834d16860bd419b81e1019a236c51342d384f60a7c5ca877b05da0d5c3ef852b172a0e0c7d08a891b121dcc543427b853e2e543bd827b093e32ca13dcb950a4e0b4c5e683830d92300413d831f1686078419b86cd11b719bc3268b2d003e51da19bc38305ba0bd45a182ed127639f4944427b972a0b4c36487b5070641bc36692011c022e541c18aab04f626544e78591066d1b365ca8ff115491b263da8bcd172a1b241a6920f20de19c4559920115711b263648aa085a70a7c5e68b9505a62a8453f852718021b264798a228a4f1dec5ed8cb285a70b4c14f82ed06ae149c53e8aa5236e19cc6fc8b931545149e5ca83831fe10b4e5ca83830ef60b4c4c68aa7138e2ad488694a7066f1e1c35386bb0d7a210c4368bcd07060b746f984470c4218cc6fe92151e2e40aa169c29f07060b7420f861d11664be413d8aa129422f345e481ed0a4e0be213dcb950a222aac65987b30a2221b45e683830ef60b74176835717b615a41b383c125121b3413d8d2d0676288214fcb9515f2236c31780710ee62e5461c8af90d3a21b41e39295046e0cdc46d862f00e20a7c5f983e90c5e2f3416e82ed06ae269c67b922c853f0fa4338870b1ca23a5c8d580670d920a7c16948db866e1c7c5ca8c3910da0f1c5f9815115f212bc34e82dd1f06210c5e683830ef60c844528b4305ea1fac0f089070d7e19fc0388e8511b61474292852b1bda443246dcb9515f20cdc38f82dd10da0f1c7c18c39095e210c5f98151179a0c8445287eb120e1afc94a868700b2236c346cb95187221b41e38bf302a22be425782dd044a22cc2f685690b450cde5ca8c3910da0f1c5f9815115f212bc94a82dd1f06210c5e683831382))) (q (ReplayFast.packedGroup 6 0x1dc498f8a0b13ce27ac1b58341123a1f741e192b086d71c7c0838fc2851302540e68a0f009e01bc028806d009a01ac9ab809701320d2c0738f9913de27cc50581070e5a245c475825313fe19bc819426d81d20ed420741cd839a0c7c1368308839b09b404a81cd14260c2c1ba83af13d6343c82241cd809e01bc028806d009a01ac9ab875f125e2e54185837518aa1e046c489ff0d3a3a145054095839a0dac04a935b141e0a2450789ef007a15442ae89f313b609ee1a381bf198d02564f5827b012a283a13dc27b0eda0dac4f7803d05a509ee0e68c031f42282c4f5827b07fb0f3495843d596ce1d7a1b5c3d506d6278a1eac3d5039a394415493ec87ab013c028806b00da01bc02681cd067e4d544f1876d14260ff410384311066210c1ea443183da025c049822e87fb073472843d58eea279a19fc6c5067e217a1b5c77500f2279a19fc70b0ee61a6c25a84331d2d0cde3af8b5f1ddd09ee0e68097012622144438bed123208cc5908fc2812b0d0c04b80950ebe0cdc49c41cd8eda073413d8289141e27bc01e82d30646278a144cf3513f509ee0e6827b0662283a13dc1cd063e1d9c13d87b513c60cd44f5427b9faa0ca44f541cd809e0144035806d00de01340e69355012e025404c827b141e19c450589ef007a0a243b68a130d620b4c7ea89eb0e5e247419bc7dd079a0fd2169c9fb0a9615644f98feb13b50a2613d8a0f0ce2282c027805100d601b4037804d039a4d544d78bed122e0a243b68a128513025c04c8b4484f71d7c49a8ba1039a26bc77781e104f60c2c1ba877513ce1dcc3b682e313ee284c1e9875f1e8e338213dc1cd135e09b613689f30aa227ba136c0e713b615744f741cd839a19bc507826d13c60cf44f78a0f012e024c2ab89fb0a7e15142f290ef0ebe19ac49a820721cd09b60e6866f141e27bc04385510aae27cc4fd877501ce410c7d7853f13ce183c2c28a130b9e0d1c72b89ea839b11744f7866d0cde283c1988a0b141e025c04980990ebe24d448c8ba111461cbc777847f0d3a2d720c0ce3d0589054603a833d19b1044e0db860d0e1a4542061c347292102ce37186d7244d01d60598b95019a01d480683830f0612bc061826d00520274421886d05ba274c54583c7252a2fcc0e581510fd61f443f1890711b2044c4598e890d19044e13686330d0e1afa03ac0cd013a02cc4e981cd018600a4421886d172a0e0c806878304da12bc08983d3252a072c03a81ed1fa61a1c0618029172a40341c18783095e09b442187e305ba0bb43b288b3000a3a246594075972a40341c18783095e030c136802910861f9c06689d305ba1b243ef80751165044e066809d15c621b45e683830ef60b741768357029216740a88f85158e0d9c18f87b7037e0f0491040b3979a2e541c1878301660c9c7c240b38226089203ac0c3172a403413683830f0612bc42180290fd621143f388270fa2205c43682dd03e6315490a80b3026a01d40c08b4282270bb42f681131bce09ea0e6c09d019a073457189cf145a000c1448555172a40341c18783095e030c136802910862f3416e833f1b1e156c7ac41cd844a03340e682d3145e0cdc0668383172a030c0f081ed15a22f3416e8ea106760bd405f8e8f1b1e210c1b583d515761654669878687ab2ab42d38f3886d72ab40f68ad113a600a40f08f2d06d630fc55d436b8dfe396456c8eb115bd0cde0668a4905a717b45e68b9507061e0c08983271f0a09ee16e8843018600a45ca83830f06403425786c9116609b42f68bcd05ea14947ac82891c7226ea089c0c3172a403413683830f0612bc014809d108621b45e682dd25be0f4c19e8bf305ea3e147e983370a4a044a0e6c5ed018600a404e8843179a2e541c182dd039a40343c184af04da09ec96f83d3067a3e143af8fd3176230da13dc27b142d0a260618b95201a09b41c18783095e00a442187df1a7109ee2aa836a839b07340668a2f1492033406182d31576210c5e68b9507060b740f6833b15a2363c747866d04f62a7456c8cdd0b2a01143c384a9094a0a2423185d70e0a1fec44f847e8513033406182d3179a0b741c181ed15a22e5455d88430676363c747827b0b2a1e1c34e81e10d5a2b7c327843103d200a44e981e30cda2b6437f87cb108221b490a812f0f8e2a7402287b71f0227c446d9295050e0a243838237002a08cc34d81b710621cdc5b587a30b9e1862169c3fd24fa2b4213dc9d3005207b47968ad10cda1bfc56c41cd839a17b416980cd13a613240618029013a210c5ca8383201a1e0c257826d04f62aec2cb8e0510c249f47e942d38992030c014809d019a210c5ca8383201a1e0c257826d04f60b4c28e836b134a288c3b285971fa61f9c0f687de86d7030c5ca900d04da0e0c3c184af0052210c5e682dd067e363c3af8f5907a63d1a169c0c3172a403413683830f0612bc0148843179a1dec16e8825067e15546c7875f13762a847028f4684f70ff416941cd8a0e1edc5ca8383201a1e0c34e85850e9213cc30841138ad23d62061c843013a2e541c18783201a12bc5e682dd05f2009c061862f02b607347e9811310da09ea19bcb95201a21b416e827b91660f4c3439294839b2e5416e886d066d044e5e682dd07060be45ca878302b6161480680bf1a5a0334421886d0a4a02ac0e682631f060dac0c08569026a) (q (ReplayFast.packedGroup 6 0xc6c17180cb1a920f344da440f82f6301c01842b5856a23ea1fec55313490ad6434803102f61d9c18f94528063274c01c803707fa273c01882b511f60c9c196833310d226b44da89a5063a26c44db91890aa226ea1fec3fd134a0ccc21943fd881e0ff40bd8039006a00ec5d088f917762f8432d89cb138a1bac362874f056626a41988232881f00e401a803b09ee26dc1fe8ba1114623e423f8bbb17c2154421b89cb138a26ec3628aed0c9e26b40f08327046226a21fec935093e1d7a0bdc17b13a6103c1fe849f866226a2207c17b13a6127c4e787b7081d127e4da817b13a60cb40bd89d3086700e401b875f126a24b447c8aff216247b2218c3cd166d00c601c803b0061103e4e18557136d0ff60bd89d3056b00e401d86f5056a1d7a1ddc869127233e20bdc17b138a00e401d83bb139e1ecc3d889b513860ff437e89cb17c200e401b88fb10d21dd418e89b087fb187401c803b0cba23e44aa8cf50f320ff406543bb82f6271401c841f0dea2f7c4eb88f90f521dc44aa89b519ea26c20bdc17b007200ec1dd87b30f6a0f2c4e789c301961bd432d88f912aa1e641fec5d10eee26fa1ddc9ad135200e401d89b5066a0eec4e78673168e001406583fd17761dd44e543fd935226b44da833511f621a4a2943bb807200d401d86f50cb62c8c641417b807200ec0bd89d708d61ea43b889cf136a26c437a8cdb19e905ee4d48039006a00ec0bd89c30f621ed44e789b50dea196c47d883b0652320a0bdc651077626fc29590ad134a0ff40bd876129510ff601c803700761da418f8349136a0f3418d8867193623e44428bbb1ef2272c1eac77501950eee01c80370ba20f543b4831f069226d41e683ba87ab00e401d8673139e1bd466f436b85ca4cb219bc421112222a422486a7091d0c2637e83fb084a4e42169cadb221a4ad2144ca81158a28fc8578c8284572ae42358aba83a322b424741cda746127c57d89a6813319342178b2c812f50f454a40938da60ecc62f406f80ea3bd2036c5b519fd01ae1da853908a23db418540518d3e3c8a027d03101ca42da026c6dd290101264ef8049141e0cc40248a0f0fb20732024c097142611ac505809313d60124035806d009e01bc026805113c21bd47e1891316d633d43b889e68127025c5098093288a278a049c049012614ac4fb806b00da013c037804d00a227844f98511012e284c2358a0b05b63ffc3b68a06812701ac036804f00de0134028804913c2025c509846b141602644fd86f503a21db47ea935713c608440498b232275074604b8a13013227ec3d3846b0b6e04646ac88d2813327bc0e894bf013107464f181d100d601b4027806f009a014402489e1012e284c2358a0b20aa315c4f541d193de02662ac89da812f025c11589e2812f0744505806b00da013c037804d00a201244f0809701320a245f680928513245c4b041d183a227ac1158288812701ac036804f00de0134028804913c2025c049832327d50a26035806d009e01bc02680510092278410889e305b60c8c3d98097012608cc4188b3d15fe0c6407885450ec611743398be126a908ae0e889eb0ef627bc01e8fd505a5074619483fd110a2fb40e6c06b00da013c037804d00a201244f0809701264faa0e2c7b31c01025623389ec809301240e68a0e80930254027805100d601b4037804d038a4d5402481e103a2013c037805100da01340359357012e0264777883317da2f2448b905f142611ac50581070d3e1ca20e8c04f00de0144036804d00d602549ab81c526aa187c02481e1012e026460186711416041c34f8fb90e51071602481e1012a0734507866f03a2282c08381c518063bba0e8c1cd141e19bc5a381cd141e0a2402481e10082278c0e8822a851301044f1831f066a41bc3d989ea845727ec04b80930456081c68586eb0082278c2358a130fae27ac1c69045110622045ca8b6b1b5630e20e8c9fb08d6284c4198b95019a279c3bb87d713ee4c6c4f541cd809207841988336838b497c7e14049809e01bc028806d009a01ac04a93570092278c0e28a0f039a284c14481d113fd0a2619e81ed1b4a2f7477741d1809e01bc028806d009a01ac04a9357038a283c02489e3067a073450981d114163a14027806f00a201b4026806b012a4d5c0e28a0f0092278c19e81cd1426074450589ef0aba276c2a8855713e602cc4fd41d1812e026435083d4839b0714507804913c60cf40e68a0b009e01bc028806d009a01ac04a93570ebe24b45b587711cc2279a0e6c33d009e01bc028806d009a01ac799935503da0cda0e2c1c5142611ac50580950092278c027806f00a201b4026806b26ae0dac48b88eb0ffa27fc337864b0cde1e243b141c5812a01244f1804f00de0144036804d00d64d5c0e681d113d60a244fd87d7012a013c037805100da01340359357012e026450581070e5624545ca8843038a279c3bb89f68513013c037805100da0134035809526ae07340e889eb012e02647d08a0b020e1cac48b88eb0ffa1fd44ff41d1871a0cd40e89044839b01bc036806b00a2013434e8f2f09e9012604a81cd141e0124184830b063e0d241a5837513d6276c822840f110e284c48c89cd06d6282a024c1cd141e0a244ed8049081e10c47ea82d313dd10c604a8a13139a282c1b5891d0fba27ac1a083fc881f0734507809508d6) (ReplayFast.packedGroup 6 0x3794315862d18fe25444588a9d028f2aec5638501032a2b9c15381471f3a1a8c24293f312290a9e1348b9b122506563508ddf10c9055692b8914828f26643b88a77108604dc24481470b1a3e543ac851918fe23843e3895102aa1f7c79b4147898e0f4c3e187a105d62544436836c826f15ec2bb87eb0b1a170a035cde72606292202ec46908ce0a9c234846700ba0654593866f00d64b4c307853706aa1144322919c80d7119c02e8195017a0dbc035853902ce15fc0a3406b80ba11a42338451026e01aa0cac083032a02f202ec46900b90a9e070805d87c6005402e82a71c5501ae03481fd0616340c035827505061c64990865f23561de20b2d2d30a8504de05e8165026e0c2c3228b26884b07ec3fc41d191622e545ed8ce70efe1e0c2ba85730d721adc0a7842509a601640e849fb8f961caa4fbcbeb019527d659e8aff198926be468894512a615d42b989d5135d24361908831193624324d3c7c3098d23de39484c691b7269c219443188622b2a1b5c9530eae23da018c03106d5012602488da93e701247e949f1809237aa379c04900621bca241c0310092120a4f7c049222527b6018804916f11c5e01880490e2d1cee018873a93d700c40248c2a8de3012401886f08f4b012401887a493cf01240188c4093cb0124018933c93c700c4a5c49df809200c458549db809200c49b549d78062012465849d3809200c46d349cf806201249ed48bf8062012445f48ab8062012445549cb809200c46f449c78092308a359c0490d6510ee0248031087527160188049195d270e0188049281927060248031162526fe0188049160926ee0248031286126de01880491f95010e0188049008526d601880491e2126c6018804919a926be0249422935b0124018940890f7012443d49a9809200c4583414b806201240a541f1809207c24d2c049205d261e02493f8857700c402482ba92c300c402491fe924701246bd491d809239fa487c0490062422a486c03100924c42483c0312201228e024900a913f01246bc48918062469a0bfc04902fd176e02480310bb52186024803125590046024801090bf0124018890e908700c40248dfc906301240188f7e904b00c47ef482180620124486480d80923eb23ffc04900622d321f5c04900620faa3fdc049218d1fce02490c48fdf00c40248dbc8fd700c441047e9806201244c3410d80620432050c04901410dfe018804906fd1f9e0248ece8fcb00c478247e3809200c465347df806201247c047d980923d623e9c03113c91f46018804910191f3e01887ce801b00c400647cd80621f323e3c0310f8d1f2e01887ca8f8700c43e1476580620124579472b806201243f94729809200c43f746dd806201243e946c9806201243f4407b8062012403d46bf80921f42346c0490fd5016602480588b8701243f344f580921f92263c0490fc512d60188049186112860248b1682470d34091449f9d66314223fc6730dc61c62225c0490062294454f897914724f6c53d4433809200c452c938913122a0c52093d315a510c652d8a4314062b6a039c073197d103e82f8ad3155e4f247cb863a856b2b4456c861d056a2b621fed0a31c5e37221ddc5330896115215aca77151643dc524427b85c629da0c3ca69284a2752090c0d925a6048201dc049006221b41718afd13aa0f4c6838ff520321374406807b015e02b442288b31ab60db41308f18806f0d941b6814f1ec500d602480310b22144435889230efe24fc5b5888b18fe1282018c031030e26b2018c9b7006a270c01b89b5007600f4018827b134900c6018855d13a508c60df803d198d061e01889d3030e1d7c4968aff28a5061e018832713a505ee2f1938e82f3037c818411b9d521e541688d56807337fc6a240378062274c1dd803113a600e401b8430807726ec01889d30aa226da01ac0310aae274a018c9b7006a26940bd8035134a00c44e3811b136e00ec5ec80b502f105ee2a989ba806b046c01d89c5007200d401b8c09135a0b6c4d4832303da2f1208dc17b02361dbc4df411b82f61ea44da846b139e046c4e18039006a26a41948d75171e320a0bdc9d702f6273c4d487b3136a00ec4e28031138e27344d68187137e3c543b984c6830f046c4e180370ba250820bdc9a913ae26dc01e817b134a061c4df877300762714358871f0236270c4e58107188e187c77f8915092226ea0c3c03b138a1ac408d89c31ada152c4a289bb17da4f344d683231f9d05ee4db811b02f315644e1411b807627143d887a70f6a273c4eb89b513524c744d6811b023226dc1fe89ba807700c44e38f530062271c337803b13ae4ec44e1817b137e00dc3d489b5030e1744a1089ac807705ec4df803b063e00c44e3866f030e26b4a298863172a2f343b18179136a1ed41a689c31d8626920bccc3902f241e42c28f3c830f00ec4d48031138e01044e78349136a0c7c01c8035006e0f3418d88671742320a0bdc03b063e00c44e38039006e061c1a4817b0eee50b20c3c76f13ae00ec18f89ad28a6218c066818682f701043b98106807700c470c89c6806300c40bd8039007608c430e89c5081e196c37a9205139d08c611882b523d908c64d691ed11f626a40bd803118122694434883b007200d401b832f0461103e47d8869107600c401c8035006e0ad44d689a9081e08c611881e10632)))) (q (q (ReplayFast.packedGroup 6 0x232a19ac38d05f6347405f863b086e33ba195c00b03ca2aea115c9e507e907962a88a908017002c0658a3d06562acc3ae898103ca08ac55e891714fe52545968a5503da0b7419a89d2965b2c8c55881e51572245c53f87b10016032c51e832b156630247d08ab50c3a2cb455092e50c6a11742da82b0965b079455c8b2315621ec46048b2c922f2c8c55889171faa295248bc1e515722c8c55889170016032c3ae81e504562af41c18a3d06562acc1f48b4283cb1c7c5918ab116f207947ea8b5e96f3002c16a4b5f96be288c00580cb147a0cac5598a7f292a0d046a08ab70eda2de25afc71f001652fc16a41e58e3e002c16a8b5f03c92de655e837d07492d1637d8d6e83cb07945114b4383da0b6c19182f31a6e2f3435e89e2922f3e8455a4721a2a2141c284872100291bce338870b0e950e9635882c30749002e3ba800a83cb2c8c558801398121ec408c400b96462ac40058a5500263f5453f401386562acc55b861f0ee23fa455e835716462ac451e898116f22ad47d08ab9020e0b0c5048c811996245c48a838f072223ac5ca88ff20be1dfc0f292490afe004c379400b956e0cac5598771157a28f45918ab100162ae46d288e7167a3e84265cd1b1569002e1958ab30ee22af41ab8a3d13021bbc3fe92bd11ce2c445e488fd128e2454595878519ce36249128e0f09460e5415c84cb098e20f4453823f00161232591cb2316862ae43d98df116892c8e3ae8b4304562af45918a5514fe0cac5598a3d13023b2c4ed4b79947a0cac70b8ab296871c7c59182d516f22af47358aa115221dd45a14b23952239ac55094bf16452e3e37c876496870cac55986b10e3e17b455b8b430c3e124448a4b7996f21ea43b880cb179e17b40024b79947a29fc1958ab3079a35047394b67a13a1e6a195cb4d15420cac0b58a7f0f6a39ac5584b4d865605ac53f87b3169a1dd40658b6700f229525a6c32b02d629fc3da87b30f522af45a6866f156a2a4455b8a1316852d9e195816b14fe1ed45588a0316892d36195816b14fe1ed45488ab129762c8e2ac8a2282d70fa44c08b23157a28f45a68ab91d9605ac0208a5516bb407c4eb879b16a7081c375908482d72d3455c867302d628f45918abd156a49145a98a54969b0fa41958b230e3e1efc08c816b944628f419583e9169a2d743d88ab906822ad437a8a3d1d9608440b5836b86d61e6a5aeca2316ba2d7e550855315212d765a68e190cde28f419587b115720b0c5918abd07d23b2c1a78b5d09e245625aecab9156e041c6958fa696a70fa44c08ecb0422275a596ccfd15212c8e3b880cb06561e9c3ae822b147a2a445908f2715612c86235876d020d0cae5968b2114fe3d4c55a8b2314460cac1e686f50f36254c64d8c95198a28f2591cb231ea62ad2591ca3d164229fc1e6898104222c8c55e89d718122952591c65114fe28f4194875d04562c8c3b880ca96872adc5588ab9020e1a846354b2196422cb69028ab896432f3c52a8df1164228f41918b2d14aa28f4511833b16422ad4108875d168602dc71480f10eea32349ef8ab6969b2ac45a2d13f14452c863ae8b2096872aec6f89498965b032c591c2e307a605aa590cf53157503ee0da80fb023d0cfe336833e90ff0cbc587466181221a6c330887e8a730f4c3d1443580ca114421a90990a712c5e4f284c696270ecca3f4b0b989a317a583ce090cbe3fb208dc6d30f5a173433683b30126046a582c23b04721e9257ac23d0f8520d670c88351ea52bce0788d610b9e47da50ac4ef1315284e48b8913192a2dac8234a0fa82638a20b4c4c11c9205a2505c37d1f19281e5868a0386962e124ffc03d142927c645384c6859b0b346dd49578bd6468a470c211092d22e60338b52915b038429a48978bd6150a429c7630ed21ea41a745f9869e1da2270c23d1085016e9a88ea900b6142a269c54321ba260a24bcd75193a31c2239c06327e209e4597440d9006170a1fdc84306d90fbe0a583f2861f03a497f8068861303c468342018502055600f820080030a2c31286f502aa0c2463f8001120223fc64a891520010c264a98955192a2464800428b8c4a1bd494f879912a6254464a88ff0caa134c6df41558dea0a2c1f78c7f0002240c47f8947122a1dfc77287248003055418481890dba22b43b286f51b7e4e0c0008945192a2ec461e830f0ebd00063c0877f02ba0984251856309ea000424643ef92a225545ca88ff12321dfc6df8725094617e4023428b8612055437a88b511720a2c39488530f323344652926d07a225441138b9511fe0b143c0826127050c260aa86250dea1e6c60283fb17864e444a9895112aa128c2698c95172a23fc48c8c3d0f024e0c39387250bf209841f7822708e63852145c625112e1ca40c483fb061211920aac6250dea0a2c4aa8fa71c7a0a4c0aa922485171bd448c88f90e4e0a2c61e418b8b4e062c24b84e101161844309840d212d062e2d3818a88d314fc23484bc854f041c15347f983d20e4c58e47df931a1bf44c846b9895615fa307c26b0aff05743ec436f99820aee038877e854f433456f41958d5e1ab42634147832a1dc453b85ed1bca2aec4cc886d116223fc3498eb70d322a74352848b0912051c3cc82e912aa255c48c88e3057615ac15342bb8a0215642fe82a7025e04b415d89f0854f0f4c1b641958bda) (q (ReplayFast.packedGroup 6 0x2c235810701960f1c1c4875d05c62bf4628895312a225544ac88eb193624643ee8cc9062612c436680f3081e39641608f9d04a64ca4552425391d60fa42888253111a451c0e98ffb134d1b365158a2104a6289a258c75d063e032c235876d020e2bf44a98c9b19920c4c4aa891912a222c443683c705c631443b7800b07d20e24366888d03a61dac5158a21142e396461393e71f3a12c23b5c0cb08d61db40838afd12a6326c1f493b10cde4bdc18f80cb08d61db40838afd12a6326c66480f30eba0c4c3b7800b12a20b8c72c86cd111a18b43e38955123222c443683e90cde27041608f9d096231ca366c76f001611ac366866f27611b3e3b5809b08d60a7452f8a9b0d9e1e9c23583890b6e35623b5c3b701360e243d3876705da0fa41a746f38ee2026a367c5531555103e2a98aa887d72974476900e876f026c3b8809b071211ac1db83eb081e02d433a440f8f4e1d9c18f80cb1faa348c9d883890ede002c3b6846b0cde103c3668c73020e0f4c379845d0d9e2b7456b8fa9148d1b3e6a386cf0aa62a5a379c53f0a8a173c0788ceb0f451b3e0d086251422361477d46cd8a222aa498594a1294e0b34555440f871216dc31a43eb9faa18bc23580b50c5e1dbc005846b0eda041c06583eb1556294c5548d7305ba187c98592890c72239c5b582290f450fae3b7800b0eda0e24235851107d628645158a2d28820b7488743eb8ede002c288846b0eda154c54d8a5115320b749cb43b78712287453d83eb081e2a0c1db8bf08963032c42184b10d1208ec1bf85790bb2175c2c988f68963032c888836c887f163c21f84fd090a12c2207c389143a29ec5f8862f08d602d21f5c0cb149e11ac366438988d60462114c8fd109215b43c24123950e2a245428a3705c60b3204dca4b07d61b3c04d8229155e3e5c54f8ad3133a00f44b582db064607b4091876b0eee002c4748a8d2752152c564840f0de62b9416189a9041a2d2c2ec85d707120e2c77a876517923e4427a46f38f6219c472882070de5103e5698ae127923f1c20746f381362b4c0f6832305b631c44318867179222cc5d08eab279208b434e82b30de523a63678a9f04523004509476b92d60fac36780cb11d22a341a680cb05da0f2ca28876a91d3026c56981ed06460b6c54f8229155e3e5c1bb892911d2408442a93c9110a2bfc7768e2d15ca081c5d2412381362b4c0f6832305b608a455787550a2239c431d8abd10c623c43bb8b7d01960bdc4948d07017e2a3407881228e631cc40d8496b84522a7c509896b0d9d0fae367809b04522abc7cb8a9f15a62b6c295800b0a22152c5648a4b07d625ae0098a6287d7084430e83231e120faa367c22926e1083637d820d18a108a604d82290d9e25ac31a848122d216d4158845d27522b6c569861d1462292c197821113a20b8c53c877518b6460447d90a110d2173c688831a890305a424049d192d62b6c108822914620cbc31a809b15a61874546916918e216d443382b111f2117462d450597a614124bfc8250c751416394850492d71b3c33882291d491e4629f854503362faa398c6c9103d1b3e04d822914622a7c05a8559159108a6525809b15a608a456d82110e6230046f88ac90f662b945ef88f511f2255436790ad1c22298a398c229297e2a345258adb0422026c5698a631972441c54f4229a97e298c16d8a4b0646026c56991d10e6237c41e58a79045232a43ba93c8845352fc3988df1079629e4114867118022b243ae89510eee1e443cc88e18eea0a9a398d4bf045219c404d93990eea466a114ca4b01362b4ca5d8769151a4ea418f834b14c6474416d8ef5179a32a449493c903531dd453c409b845225fc114809b0082298c01e8673168e2b243b48bd90fae0c7c54682db03522c8c3c88d75092e50844a9820701e2216484287110e623a140f082f713a2150a0d4c94d0fae19cc60b8041007a2d1c4b58499275600fc0d493b28137292c1148673168e2b2456d8b75248a1da404d8a63063e2a3416d91e311c22b843b98abc96eb08a44bfc6731d491b7e3b48f53069a1efa114ca9f04522abc36f897e94272b242a58aae8dbf08a45578a9f023230ba114cae5153e26741148a4b14263f545c981190f6a298c36f866f22da2d045189313089e38a456d8ea70016084416d804501e2040c5e28c8d0146078c4338c9b174223e44a982332352196c15c8775138647942ec87a294272a7c01e8ac914262dd47068feb193d2dd63ba87770f224492509ca9f045219bca5d916684532b9454f8a8d04522b243df8f5315b63a9c5258f271c6e29e4509877515c108a6114866f231e1dd49c042299806046430085430a7e040c045818d16ea184c8519175277a08a42988be28c031d8c3b486010bc6179431a801505520864715834e980704643b187691806180429a8f2501c20d3a601c53f08ba150c0788ae50ed20c7c54693a91806438404191eb21c614d481882a90b6a16e46038953193631145318be30e7d301e7d3879b15c21bac78091aa98072b6c7538c93189d0a9615293ec97d7040c986893297c301a486a8171060d2f763379268977720fc3b24b9b8d4224044a28e54905f032406789a68f9f1f3c4174b79a54231ac51c4b5f868e4eea3e9c8bd0fa5232e19e88ca82c3047c0b080bc965b1a3442849178b861fac45948cb83da) (ReplayFast.packedGroup 6 0x30402087b1181207042f28db10c31070600a85e303810bfe0608d210112023406080411f421ec460482ff0b9e14fc606854285ff0bfc8e087751a950bfe28e852b001616442888951172a22c415d85750eea102c06542f1802a141c2f1903c839b0bdc42a885d10921f6c318852e8343110c6a240c1808207343da8df105e201040e687b503421dec28e85ed079201e40658777001614442c88b9326264e7c33b80950eea01c415d836f0182219416d89450b9e17642eb8c0509ee3464475938f0a863e4c1ec861128aa040c08687290b96028c45a849d0fca152402342f185e22d042938a3285e30bc400581a10a3a0104186894505fe144444682db07910c360d0804105e2002c28890571fe209bc1868fa10792416418982db111a2124423875b12a6239c47c88692032223c7098be90fc63222189c51d0ce90c36020851d03420bfe7d08e130c3a19d2178c51d00823e8429541cd8082073438f82ff03421dec28e8fa10a5610c446d800b0c3a14442c8830d0f06112c4a2844305e1073617f81a1008204643bd851d210e07343bb8079019507363bd851d039a2e541898f7485ff294440780410232010452781a105fe14747d0852b14b64bd45199335292e23241ea42ff8342010417f8a59149e4a2c1f58fa114b63acc3748a3287d7147408583ea85ff0bfc020811900820684038877b0a3a3e842958d352612236c00582db16690bfe0d0804104ca0bfc2c8800b0eee032c03c840685ff1dec28e90872746251447582ff201e297217fc77b0a3a421c9d1894511d62e540858071180a49c418993e084cb1ec446941a180822ddc08c81a10fea09920d0c0410ef6147417f800b16ee04644fb8775021611242e785430b224e7c27187b503424c4c432930d020613dc3088c9918421b9c58641a1a73e144484482db0d4206846a344498b2249cc7fe8951172a339c5c142ff8082147429587f50eee032c3378b47023201e417f431385b60f34825421b8f9a20120eec02b004e14ba0e8ca97147246d454c4061942e41d451b40418a3a018402081d11cd614ac33787770196153c922800483a30184020877b0a3a074433783130dbe153a0e8c0410b32086c4a88b950efe174428888b10ae612943c1826f0aea053c030862f03ba0c4c10d8953192a231c4a880410ba214442af877b0a3a1664297854b004e2a5c54d8a390dea07447b0431380c201042cc851d0ef619cc2a5854f2976491422541dd8056108402c889503b9086e02085d104361e6428e854b0a9e141454b8df10dea1ecc54d421b8082018428e866f0a96153ca5d850483bb152c2244097924a0dca030c4b100c2002c04b80410ba214441f4859903ba254c4a88b9511621dfc3c185730aea12940a7826f1d9a152c4bc8a970d1a187443e888d1bde0b6c1cb41dd808217443cc81dd19761bd499c41dd80821ecc28e8df10a9d025e02080610016174428884b10b32194404b83130e3e07744a2893f16d6222c2b9821b00e2364c4ea941f0f3a0a6c3f784d70d161cac4468bbf1395086e3ba91bc83bb1ecc338877f05761a743858e510e920ab479f821b03ba1a6a189c5d12672152c4bc80351529025e2e8851d0b324f0c1b7809706261e7204bc951172a4ce42a5809686df041c1b740618a3a14ac3bb80cb09ca01849e18773020e2bf2030c4b10a3a14ac3bb80cb0c6651440208061128a216447994bb1d0d18ce71a804089cb01042cc8951172a1dcc15d44b1808216642588e6b09ca2e5431987772222032c53d82e31dea0ca451c46338a96010209ac13510261d92258c4b10a9614166ba8a7a896316644a88b9509ca12c400544e58a3a1e0c29587771e524f0c97644b18b3217442a58a7b1cae032c2cc8951172a103e3ba82ba881725445ca878312a60d5c1af92b51d3246c21dbc5050bf90c3630e838d072628dc16d832303da22cc4f1404180820c343d983899be2491a186cac507121dcc92380411aa214741db933b11ce2dac562830d00161ddc46f80ca876f491c020834d0a3a38643b4852b0ce6002c1868ac482d73edc4f640418082295c5408985079a0b6c19092f113ae274c23680110c662b0455f804102d62b1452b8a81130a28fc1e68b5c80832a04549851d0ef60edc20580410cde2b1451f830d00161ddc3df80cb17ee25ec512809903c22eaa205c3b70a3a14ac005830d158a19cc922899a876f2a0428e8abf076e14ac560800b0c3a144451f8e9f215e0ca44c983d4876f147457b8abf15024f0c5628a3f061a282478f800a82d72a0452b840b14ae2a04186816b0eee032c04e88831dda28fa1c4c00b061b0e2452b830d0b220eda205cabf263a28fa1dbca81130a273c51f43898ef61c7c18687bf1812491a186d247076e0e244a28a93061a52ec23a8a3e861b0edc1c48945118e23ac1a485910a22147455f8af70d6214bc31f80bf179e078401e830d0816049a1dbc5911526295c1db8abf1e6228fa1dbd2470a221c7ca5d866f000a032c3ba9120871316443bf86b1157e339c5618a3f06922a4c3b48e9308ea254c3cd831387a60f52129c09b08d61e9c1c483b707d21bcc36782530b6e14cc29a82c19f7a12ec272425381960f1c129876d0ede2a64a5282c1152e189446e92e112a10b063d3876d1532032c1e38a391a823d4c54a42538f4e1d9c18f876d0ede))) (q (q (ReplayFast.packedGroup 6 0x2aec1e0804d14aa17b43af892d16d62bfc3cd82db054340646ca89ec85034dcc5e3414b87ba43b208ec61f00162aec1a2875f125e2f245598c65172a260455b807105763154150905e809b0d140058abb182a01343758afd14d60e6c0058abb05022ae43cd83c10f6e0d143af893511f228f408e8339036e288c1a38414823b1c3438884e4809b0a0455c804d068a002c55d875f125e2e5408e84c30186052a272cab51a362ada261c37521aa1e04284869d22a104762618281157200f45488a3d059e0b44159800b15760d143af893517421edc28387470a12005403481b7023a288c27e82070422199c55a44c385022ae416792fb1522002c55d903d06671574511432b8d7613d2150c7c50c1d0a06140800b157601341a2875f125a2bfc5b5892f172a17b44c0835707a60b8c68384e5176640640788347037e307439d8aa0850329ac1f482ed009a1dd40058abb068a1d7c49a8919125e2e5438f8981156e091c3508d8919ce4894791815d04ce129c451426d8bda27b20eac4d90bb501361368abd03aa0134559876d156e0ebc0058abb06562a842db8b5f144614cc1998437163d09b655e800b075e09b455c41d5957a1ebc1d782810f2a07542c74281809a1db43c7828105421b94261832b0a662a82150c3af001609b6a458b0b160501363d783af0bda002c55d877104da07f46aa804d290201940de86d321ae0a8418f84e5182509b61d7800b1576401c182826d068e1be4550404d80d2355402644e594d62bfc5b5800b157613941718ff4868b002c55d831f0dbe04d41958aa10eba29fc51e83450462288a0a5c14b14451d76005832d15751cee7db872913491be62aa8a228dcf187443c89de8dbf2954005832715751b3664382e506290ce60058abb0297157454841358d9a2ac2088c00b15760d5c1f494950dbe33d41bb83391b9a2ecc09a811107e504d61bb82dd110a220c42c886d05ea0d948c882950306029c0a681348223002c55d835707d2525436f8bb319ea0ddc19c88bd0d9a044444183f1051e27b2088c37705ba2f3443682f506ca4644088829502951b7e19c8c148d9f212c16346cd80163972345c6290f9519361b982a904a9178e2ca85e28903120431a43018ed202dc29b83010c9919d621c86368cbb3f6429a463388a231a2318c6d31e6619b40fe947c8bdf2ab428889208bc723444a294328b332d243f5458f86562a822a4c34304221d7c5808b368a0b1adc7cf44fd868a3ae204ec92f013a1ffc52a44e5944629ac19983d305c6400c4f644e39582280c63a44d1865a0f3425885ef17f912c64ac87dd1f1d0996132825288970b4482d444980f62142221cb9d01ca14da205c4850b1e15ca1f5cfed1aa90f560df85b700da40e491443c9925a2bfc5b5892f1c5a082401d43718b3650da190c10b044a032c3ba8a37150a08441918a872252346c2e788fb0a8621a494842ff91f232544aa8b9b24e5042e1328a85021628dc19182ff0e3e2ddc5418b4307261cea17fc26505b6042c3bd928100f2032c3bb8b4d0eea2a1c76e8a89150a25d416986a124e62d546618cd712a10b4e31285cf0bb2175c5cd853f192a223422e865d0a2e1464250426585a6042c3d8876705da099417f8585133d0b4e16980b502150c4e1c6894512a630e43c080c10b2e0652169c10b16ee0b4c2c282ffa69230e2169c321071a0b6c1e681c10052265470f8968838339bc021410b808229f44be8aa722c603161e689d6818306bc7348728808303040208fd5038201041698119018a002c3bb8bcb01961dcc08582ff0626254c57e431380e203c4060851d11d6326c9c581e11a9e0c7c68342ff80e22a0c6af8ace818b0704020811905a614741898945128e252c46389190fba19d47ba81c1008214442c881dd0bda0bfc50f8a9b14721ac416183411902349c77386fb0df203142228047116a22dc39484f507a241f2062c3410586164428881dd0a5e30cc06281110fca0fd4086803485ff070417f9306862716440e082d305761dd497642ff8886164428881c10d62154c82b8c3312ca25144a3893f11d6231c48c8b6b142e14bc6e29317035e1ad464084fd09a21ca43b284c7018e1f9217ec0a5062d0b4e16982fd03820304a3c939e85fb0304169866f0a3a1dec0e0925d214a02640fe804128f226e43b4894d02f60c0417e82ff001614442c883130eea032c88882e31dea2e545b68f7486271dec3bc830d0a8602f42e78e3102520dc42ba948f115e25444a48ce724ed0c3603e808321c62c9c154837285ff19bc3b98bcb0bba4cba169c1c1008204640e08f75273e1474295800b0b22070425f877501962db41be924f12961bd43ee8fd6838301045bb80c11a420bfc0208fa10382141c00a817505a623ac18683130eea34d48ad87c526110c4e020851d1f4214ac00587b103820bfc283801502ea0c3482b8b950ece0c7c06591111ee10c361698c9b018201047d0851d0a56002c2c887b118121dec038877513420c344a88b950aa64b32186d111176645fc06580411f420c34383828f052a290c5058a84861b01c433f82d300823e8438f86dd12221c2464d851d0a56002c28880cb26821874171888c85a701047d0851d0a56002c2c8877b128a254c82b8ff1057609bc3ba80cb22220b4c8d8917f06fa0e1c5d986bb0e0e25d447b41c185fe) (ReplayFast.packedGroup 6 0x1ddc0058017283e2b0c30287990f36173c1e0854300fa50fc1b946058136254463d8835157d005e34e80170cde1c622dec77101361dd44e681070be616f42fbc777001517ce5618ac5150228fc35083cd16a116f63b8809b139a1dd42e89285106a254403884e481bf037c5d644b18962163e02086f289631bcc3bd84b114fa1dd455487770016163c5518bdb284a35d46c1895115562e549e18c3914a5163e7d084b114fa0f343ba8aa9020e2aac3cd86a112aa24646408a3a896312c42c787b30ce238744cd458f9f4212c651d877515521ddc0058aab0b1e094c3da8fd51ea6294c55282db0ffa08a6258861f0452239a2c7ca8f15462aac3ba8aa90eee002c74686f28a8f1ea43da809b289e2a8a21dc43b0ec913fe40585f2898b0a9487e8372896f131425b869a89fb507c85544f3a1760c821dfc173077d058e0b181670a6913965ca8d6c899735b43c08a57071a2a021b7c58b0ba20dba22dc92508b60dca261cfa1016912c62a38da4894f009c01482fa8943032c53b42fd891612144d3403b81520bf2003cbb305c600ec00387d088cb0df42fb879d0962395a1f5c9c319690f9e1208036868b003440c433385c21f2a123c5d500ee1e620f2c6570cb6189c232419d84d20b120a1c4ff17e904d61ec90668223208457e407f98220c52005c00b0269006603f8e848017002c55d81e50031017e4e186588033002c55d805f003229fc1e6832d1302044452a875f125a2ec45b589bb1f4e39d2088c00b1576017c38f801914fe0f341968981022220343af8a6b125a2dac3cd8775048d0446548800b15762a840a18abc80bf002c55d801914fe2a44550805f157a1dc4535811114aa050ea2c833280bf006453f800b15762a8419683e7033a130c4978b95079a171449a8981176226ec52a834500be1dfc1c788f902862ae44c0862f206203a4034849d0b9a28f426589f280bf006453f838f1542428c2f689810afe127402f8068868b002c55d801914fe0f3419685ed13020d14497893909422e543ee90630f0106760058abb003229fc1e6832d0bda2604535819d05c60df43af892f09422e544368f8287cf006453f83eb06fa0f9c53543eb87d6096c0058abb003229fc1e6832d0bda26043af84a1925e17145ca90d90fb10f9e005801914fe0f9c55043eb8016006453f8aa1033a0d141f3c375071a29541f381438eea050a1f3c1fd19550d160058abb065a33820cec00b1576006453f832d191629aa0a1c34500162aec559801914fe17b43af892f17922e544b78ab313022adc03882bb18aa1ae46a2411d8e9618143a6404d871a275c16d8142805b019c03290b68033067455e811d009a00640168ab90d422adc3758a550eea29ac16ac0751f45067601682d4823b00b455c80190dd6013452a834500162aec65f875f125e24d44968b9512322dac8028781072a129a016c0190f6e00b4399819d157a04742c286110b9e00641a286eb0016334455d419d8e661cd43db86d9178e0ecc2de81bd082e185c157819d09e6005208ec345005a1a740058cbf157500b6548800b157600b408e8abd07ce00b41f5800b0cf2047455e87b70f2a2c4c2848753081233fa1f5c0190e2206dc016811d157a0fac231ccff16250fae0058abb07cf16dc7e042978f6e3684589411d80162aec55980190dd617b41a2875f19a224d449688f916d60a5c55a870b02390a5e3cd81890c3a24ac43c85da805b002c55d802d157a157451183d51f810276683900301e61282016c09d156e1edc00c86eb00162aec0268a55068a0a5c55a866d118206dc016433985b63fd214bc34500162aec3af8625068a0064375800b157617b449a892d11f22dac89d865508c633443cd828183120a5c2ed409d8f6e0064375800b1576013452a876d0e1a2af40db8345005b1d7c668892f0b9e01d41f38a6a8033013452a8281157a00640168ab68033163c2728019156a28f404bc8a11269006619c809d157200641f58a3d05022af43db804d14aa002c55d866d11821d243a5850905a201a40a88a6b0272025c74244e580162aec1408abd0672027455c87b700320fac37181bd082e1d0c167869d068a32fc2c292fb0c2d0fae1408abd0bda2acc54883eb023b047455b43eb809a29541408abd005b163c497807509f900661408abd013a2ae40268a55003214241d48a6b00ea24bc2c7401986ea027455c87b707d61a74016801915664dcc3714019947a0a0455e8345009a006452a43eb86ea027455c8281157a0d143db800b15761d3c2048ce10b0a186a140c339013a2ae427287b70d2a0a0430786070e86105a140c695013a2ae43db83eb05021e5234ac09d15721edc1d985bb0a121b64679874e89cb1edc27283b30b76142436c861708121d3a272c7b709ca183c5e387431afd183e28487b71f662c4c3a3917089cb1edc1f5879525ae2f1a04ec09d09ca2af204ec60f009a260404e858e894f002c55d834513021e643cd84a70d2a38f4393460f80162aec1a2871f009a29544c08ab70d42163c123892f126a24b45ca88ff12322dac8028d8919ce3e9c63f83950c1e0a4c34a84a7894e1c9234ac4f5021a3c8a307c6930d2a18ac25184d513e212322c7c3450985027604e84fd8eea29aa272c71f05ab01343b882d48673013436f83388987002c3af8aba87bb40644f643398016)) (q (ReplayFast.packedGroup 6 0x11ac04d80711a6a1bf41088a8724e21244194886312a20c6c38d927682c702e40818775003a0174235809b00e2005c69a816302da177c543416d82c60174235809b02061dd400e8071002e34d41e686e9266e30143cd939112d216144a98951094614cc0e088eb172a23fc21b878112de1a4c31e815d039607c20b1c05d08d6026c05c81030eea007403880170862498c60285850217410c31a40b9820601743d980b882071dd400e805d08d6026c0388041002e34d43bb9359154225f45548aa714762a94a0f8c891dfa2a8c47a8fd5135a294a05cc05d003a005c6f8848080bb1bcc3ba801d00e202e402e80171a6a0b648ad40b980ba1dd4083801d002e163c5558aa714762a9453e8d73123d017600e801700ba1ea49b6405d803a005c04d804123f2007405a801d0bee1dd4083809b00e2005c27e401d803a1ddc00580170eea0174129804116ee2aa4553913914762aac9ac82ff191101763b8805c81472a9c89c8a3b14fa4144547405d8136010400e8017154e458c00b8041154e1dd45548777284a329200ec05d003e113c79289ab0a6e02fc0518a031c9619cc00e81030ee202e2081c0672012281a05cca030b0a005c3ba809b0b92358c1a68162814701747928585089e14dc4d5877521061dc423f809b0eee041c0518fc91316173c6e585eb002a428c12283a103fa0dcc8e4869d1985028e02e844f002e26ac29b908306021ddc3b88f25003e1dd404483e30146150c5c681970171028e044808b0eee26ac23f87710a6e1dd403e818d0336028c05cc5c91172402412a864f06060dca051d0a3097a1d84415405d802e028c02e94bf234a040c045819b22810176051801700ba02dc7148a0f0205017605180b903f249ac124877700ba005c10f82ab011a02241b98457050614fc32585eb0ce6007205cc10b0eee002c3b8809b002e1dd403490b708a250ac804864f0a6602dc05f864903c2161433981070ca602e416d816d0d42291456183230ba20bdc5c8927282db507c6618ac3130a0b4c56040b9a11202e20b1c01709e61602085c0a30eee002c3b8809b002e01743ba8063135638a4507810328de039401e8535206216140b68957024e0c7c1a6939506e6076c085869d0c9619cc25f86528217005c3ba80b908da0c8205cceb30779028e02e80170eea02e407892d323d6020c29b85350146018c2d985c102e616e4005809b12ae023412a837307820f946ed810b0ec610043b4410b802e1dd433981070f36254c64d8c95233e507c84482db0a4e0c5a051c0b923d650ac03491bf017247aca158777001614d42c2853701064b4c07880a300ba005c0b186730c8a19043b8809b232e39e40c9810b080d064e00b809b0eea041c034825b0f6a0ea4671876725f6005418f853f2372132422e8373046e064c84481c50d422b545028a44838b2b7456b8a4713ba2dc20c9c767063e026c0c982db07d21dd40838017198630143bf85d907b225144a3893f00f6216464d8c951232240c5b5885116ae0c640e28add16e22b5a0e2c72703020844104822115aa28a437888e50f49064e3ba8107002e297452d86250d2623fc28141638ed2214c1a78b93232d02e600b91a480bb005c02e80b9017650ba02ec1630eee064c00d81970a85005e258801700ba1a740e282290cde1fb43258451124a0a7c1b98257277a171c84d853484af071400b805d0d3a08a4258866f0c9624943f6844f053e0dcc3b887630eee04f412b429fa8da0f8c5934257832602e42a18d8d232d08a63ba822900b9071602e8775038a08a603886f2838b017434e8017096219bc3f6864b08a2303c13f83a9074e0efc29a405d802e12c43ba805d0eee002c11481070ee2026ca0f8a57147e17cc16d8323038a0dd41d4894f017e50aa0e2c1c50cde005c12b90a513660a7c0e2866f04ae42943ba805d0ee2026c3bb8229020e002ca0f85f32976397c49e8089061a225a14fc25709620714337877500ba1dc404d87770452041c005941f0be652ec00b84c51f0e04f48cb42578eea01743b8809b0eee08a4083800b283e005c52b8a3f06460b6c14f820718a20f0412b429f838a19bc3ba805d0ee2026c3bb8229020e002ca0f85f32976397c49e80890bd6040c2a1425789620714337877500ba1dc404d87770452041c005941f0be652ec00b82a503b20dcc3258f87264a465a114c46b0962071401e866f00ba005c3eb946d1012126401f80fd053e17ac0c881972466116c59741c58bee07143eb8017038a08a433885f884531dd400b81c508d6026c114877f127e2dac4a288eb0abe19c402e94bb292610cc12b8a371b4a293a12bc3cd1aea261452b89db147d08a62af81c508d6026c338805d002e268c2c5898514ae28fc16d81ed064608a4a5d8a81079a274a114c55f00ba0714235809b1346005c2c58a57147e07b416d8c590fae2a020e2c5f70eea017400b877101360dbc5618ac514ae28fc55f93d705b608a202ecfa1002e095c3fa8e19003a0d3a00bc4b10eea1dc404d801700ba1a74038866f0e7d017600b87711f421dd4083809b038a330c2c2805d098612c400b8fd5297e3c9433786011159130e00b8257898612c20e2c5cf00bb12c400b8fa1297e150c29f80b509e201f433790b700ba1cfc1d08256802f1dc404d84b1297e1dd42de8ddb1a920e6c1a481c5020e) (ReplayFast.packedGroup 6 0xe0c00983e915562ddc5528b43147502de00987b5002e032c3b38df10ec6040c05b8d230b6a05a422791cb23f901be02082530136004c3d483888067005c0658117002600cc5478041288a026a019c979002601bc54981231a420d24a228a9b0ed2026c0198a9728d61bd451c80a30f32254c4a88955192a2464790814302e6002c0c5c58b11622e5400b80cb1e9e3d442e18b650fd615d41af86ff108505ce00983492485028e2e785d117ba002a019c01302460d24690806f288a026c54d8a93002e032c41a8033152a28e450f86b1065e0b8c1e980a31de905b62e989c482c7005c11280ca8247005c065811794a20894037c013002e032c1298fd51802348c5288a1f07a60c9403740a389ca31ec0058773153100ce0098017019637c4a5f83ca802700cc00980cc80c3210c09b403380c2045c03081630a5600cc0918653002e032c05194a503a1028e03081630066041c09186530316152c051416382e6048e030811702da026c01980610316004c00b80cb020e1efc0b18767063e44441718c510246506c1088cbd142d058e030816282db005c06582e3137200cc3b7806108d6041c0c5801322223144321821102d900ce3b681f1002e032c0e280610ece0c7c08b9111177a1dcc019800a83e3018400981170f7d07160c58013002e032c0e28a030ee6002c2e881f1038a0184501818b002e032c235865304422a9c37a821e8443005c0c580610ee611ac00585d12412254c64d934483e3026c5ed80411cae29f20e2c061248a045c33b41bb802e032c1718237207e0d941ba830480c301845908061037619bc92281c503e1087e1118aaa826f04dc2c48576838b19bc00b876d0ec61e2482741bb80c211ac0c581bb0316005c06581c515fa254c4a88955118e22c448c8b79043e1dcc00582230b0e0882111ca7d151e3c9c51d42218ba214442a58b8b1bde07747ca8a9502622094359421f9ae6152ca1d41f18a9e062a0e2c0610eda005c0658061297e062c009876f001617440e2891316d61e7c4ad41c596f2462c34f8da92875064e3498b050d210186030866f038a005c04d80130f7e30244dc819303e24bb42c2821f0ee62f5210fc66f0a661dcc12c41f1802e032c0d2c945127e326c5b5945e8327005c0c5800b0b1617446054061838a064a019c09b0316162c4dc8013002e032c908806100662e8a0c9c0132749062e0d2818b020a0d3c009818b0326087c04d8013002e4f8c0f88ac5147e2a040658a930eda2b0c08388df1a82309c4a98abf0d3a11d4827421f802e032c1718013147e2a040f88ac50586062c1a0941b1bb907c608b81a5031604141a7846b038b273404d41a5834a38640098a3f03162a4c0228a810682005c065811713b233d44a98bed0511069600b80cb00262a041e3818b147e0d044c28abf038a2b045e08117158a27641618cf512a625544ac8c9512321f745f28c810e5a0fd47fd86b3099a069439441c580262afc00b80cb15020f1c51f8f99158a350456187670eda1efa0c9d4711525064603a89508317004c0668013031611ac14e8a81147e0b0c512801701960d2c0c9803d078e386455f82e3065208346a08ac30ee6002c0cd8c9b254603c40928db90322150a0cdc88512a63fec1fa8bb3035e1cc20c9c013144a062c0c98a93158228fc235829d1502005c06586f519ea254c23a92448327004c0c5846b053a258c560418b8026289404d8041154603340b9c01313fd05b671d8a3882c7290c5428329002e032c91c811715ae0b0c0098ac102c63bb47958a5b1452138c1114163802e032c171941a822f11ac04d80410026005c065811714fa2a8c51d852b154e361c92a4119825e0da208bc013022d033600b91bc8027094c0208119002e032c53e8a3b0026294c06688831dda2aac7d082648027046412980411476005c0658a7d06fa0f1c4be82ed151e004c5108341008a058c55583a505864f045d583f1110a220c4438bed172a24646418ba31b1214140e48aa903ea1dcc414800b0b2e1a320b1c11904a6010451d8a7d002628841a0801701960df41e3897d139a2ddc2958aa7154a002c97186e904224acc64d8705128222144a986bb035e26c208cc1190f621d9c18f8162823304640b6800a823302d48b68769232611442d38f25187e005c08c85dd0ee6062a0b6c01704a61dec2af811913721de40b18017019602d408c816d09e242dc0338e7922b24f1c3378e2905c618d4579876118f905b600b80cb04a601e47948a3314a2293c8fa8a5f008a0b0c1e383f1110a22045f68b6b190633d410386eb1a163c320b1c7b10ece2ddc7d080170196094c17183d31dea040c5ca85850b6a4514a5f82b108ba4ad400b80cb05c61dec5d191b1259a28dc30e8211080a21fa08bc0170196045c0b189b8822f005c065811702c752fc002411788d6005c06582e307a63bd45ca86350b0a4b34a0e846b0136005c5d180ca820714d429981170c6902e60228f4880bb076c139401d977608fa00bc0170eea007405c915b0eea017400b816324ea02e40b68a8506522b54380870324c611ac00e84310fbe026c08180711a6a1244431888312a23bd48148daf23820b9c2e785430a7e03c418d81731622251c3bf85850a6a14cc821942682e718e431b822107ea3fec45e843a82db1dd402e801702c649d405c8103003a))))) (q (q (q (ReplayFast.packedGroup 6 0x8a417482eb916221b42e887010e061a0c340850f0b1a13d43b2812f0af61d641b642e991fe22c44368223078e094c2e8821f0d561aa430f82290f42254c174869900c208f42c6813706c60d84216818e85d322c44368223078e094c2e8821f0d56187c11486890a4e3e5427e856b06da0bac17482fc89fb094c2e88223078e21b429388b106ae15d427e8efa8a4f1d642b8836c80c31a642b9823d0a2e0182287c7010e061a042bb812f025a23da08cc6830232208222fc8b110da3e5409693c4885b1aa435585c309ea187c1b283670d1208ec11e812f10861fac3b2843908be10b2281c3c70a0614164a88c788a070b7443688b106ca464425a823d0a2e210a27ec4a105d20102279c8b109e6122c2b944f3916222cc5c582e9108513ae10f81d10d3e058a1b4c21f0d420742194c07120c9068e275813e82fb0f14097836906ce0fc41f9825d047a1d6417581a302fa0bf42bd40b191623b6449082e705fa02c2165c32d065209520c0c181059502c63ac80b080031a8400044e38abe172226dc55f0ef113362af85ea892b157c2e5401b8abe006a0a2c55f028904fe2af8494801704fc00544c38b5e002a25fc5b3001504ee09d800a897b16c400544b78bc2002a258c5dd0015128e2d6800a892316ac00544878b52002a240c5a7001511fe3b7800a88eb1dcc005446d803e119c33441478ede051a19cc3cd12190c4659e8310864f0c9c19c420d87b20832160cd2f058111ae0338b0688b73f9c4f3408d811a309222cd3c9189110fe03285e88877019470344339cf2143a218d3690375004600880c48817144420544058d4610fa200c027105d0cde256833687631ebc1d843e5805626da118c34704610f8e36893fa8797453c10f43bfa53a12821decfbf043d0e9e8f384a08713375c12a436f885e4452080c10104450d7e6f3825486ab160c00543538e9a1d2416781c480df4b4c037419183222752009c0131e850d4600985ee869f004c4a1406b802601aa0a3c013028d09ee009827a8093004c024434d80263eaa1a5c01323090d260098ea28647004c58140878026021a190c01328090c3600993fc8607004c9f243018026449a17fc01325cd0b66009911885a7004c94142b5802615f2158c01308b10aae0098f88853f004c8bd429d802632aa144c01322a50a0e009911684e7004c4de42658026379212cc0131c05095e009835484ab004c524425380262b1a114c0131331088e0098a8a8443004c3e0421f80262b7a0fbc01306a107c6009835283a3004c57141c580261ef20ddc01315cd063e0098a9c8317004c5564187802629820b9c013145d05ae009867a82d3004c56c416380262b42099c0130cf9045e00986788217004c24340b18ae615e40c180b0820f298c2c58a56820703848a488ac81db004c5738a7915a64f6452540d780260ad2066d0651ada29b2065c1330aed02d60098c9517621d7c584409b9a6a1d7c49788ff0d26291456689e914b901be06b80bc80971b7448840418026266453b8adf026204b417e403380262a145448a8b24f62f0a00bc0130f760b02009c0b5002601bc1a48769002e00cc0b986768067033400b801300de01047ea8ac10066026c0258aed2821026e00b801300de0104a228fd51172042a025c01300de0d2402584c117c1012e009806f00823f540668017158200cc8219410802f004c0378041069251143b4804b002e032ca5f8e191bc21e441e989d501d2197c233866312a2038443681bb03be07dc034900901361de425b80a39dd21a6a04dc04100de004c1a48e19002e52fc6f080e90f22119c07087690cc6032c1e9804b13aa254443681bb03be07dc0349009217e4afa025c0b50082004c0378349002e032c2e7809b0ed214fc2a194450ba2028c00580ed08ce198c3b98933020e1b841e98afd00962544299886d217e06ec323409b8082173c2a180f1002e032c03780131faa033456094bf020602d451f8a25065e341c64d895310ce24646f084db02ea0f4c1718ac5157e511404d86b1130a2d1477a8b950a521dfc498816b0b2a165c47b41038026436c03740cd816a004c0378fd50066005c0658651019a045c33b810301462b1423a895316dd040e08180b5002601bc7ea8033163202d401980cd0ca2045c33b806f00263f5408186f50f32254c2ac847482870ebc091c3b51859045e009935b00dd040e009806f0692040c3b480b5019a194433b829d002601bc7ea8143144a259437a809b022e028c00587990246507a0a1c651016a010403780132976280c33b40cd802601bc0208fd5019a2f3c50b803d1fc1045e05a804100de42b40b991fa819b004c0378fd50066156451f40b5802634840374041802601bc690801300de511406686530136045c0208aa50d6202d48be8aa3002e032c66781070ee628345ff8186822f033432980b500de00cc00980170206026c020897d1546045c922866f147614ac553800b284a1bd40c385470247254c4a886b7192a3c840c54117819a302403741038026511403740cd933602d60098fd500df005c0668253016a01048db81031f4201ba081c0b508d6026c020816314a502de0c78794816b02dc009806f0fae02d406640b780de004c00b80cb0fea0012037c0cd00de040c05b8aa6820701bc05b8103002e1c7c8db410380de005c065825314a6) (q (ReplayFast.packedGroup 6 0xb6c357862f04521a741e680c50086274c41881e10392326c742816918ee2c3c0a981f3104e261a0edc2230b6e317c3b885331f5e1144a2e8f6d1e66061c12a91e302d105f6016814100c20da40dd85b71e4a14cc228817d1eda22b40fd829c82fb050401683690376018410f81d105a63e9c4a988590446326c4ac87dd12a222c44368c950c5e063c1148187069e0b6c65c8c451f5e02fc3b8847f09420ddc8c88eed06ca008417d817d015a08f41f58290805b0504030869d005a0da40dd80fb8b6e437c589402d82820184016869d028203ec0308ced02d21edc0ed81730462193c0c3825500d60b6c0f081bf0a6614dc85180bf260a0bdc1e0885515fe2c3a0edcced02d2087c29b80bf061e061c16d83250c9e078412a82f7167e346a07dc14100c21a740ed845101f605a43db821f002607dc12a82111a3623ec47c886912aa192c112829300d20a1413c8531233a061c03582db161e0f0420b8413037e07c213cc7b704f206dc0df8173065e38b425082450e42005439b92790c210a4e0de85b904f3105c30a83c116f508963db82d10e8e428c9b98dd083ef19140f0816908a2113c3db821f04aa084468d88fb107607dc3a5871d055e105c20981bd037e1c640f841f785660b441168069063e037403540fb889e1edc33688c1036e07dc2dc90a30a621c6416893bd007a106c07d81f083ef23040db87b721ca18520edc0610282114404981bb21aa061c1d484a100ea254443189d50b9e34440358d068283018434e830109d616dc62f811907aa2c4c2848e7b0a6647a427792fb176a1c4c5cf411998be16dc29980df8ee216dc3d58535017e037c073843f1ed9037e2508375069e354c27e845510aa10bc57f934280df2bb42278aed2086130427183f902ce07ec03740b78cda0504324407f816e062a030c10b00fe058c10f869d00c206ec1b481190942037c0bfc01302d244cc12a414787a6350a06fce850942037c0fd800481bf12843368c171c86046c334800502fe037c38c411980c206ec1b4811900fe058c34e81470b9a19b474283a90236305c0a58e4303ee3a1433693bd03b64eac034813906e507de334817f011203bc02e837282ff1c441a990e2828f087c00981470bed0076149801c828f05a431282531ace254c64a8c8904a9046e227864880c31dc403084a104e6410c00240618942046403f8163043e0ed40c3806102d2046c001825480c312f40a3895312a2325403041479ace094a030c78b0dfa189412984bd0ba2355c12d85bf0b0a1a7403081d105a209541758ea880c323fc45882290d46051c3448060823301fc0b1821f044609e40dd842d02e604640b480131886254c4a88c9b192a21b43b884a102fe0ed4112818682ff063c31282292086061c32a8c3d253611840bf4119885a05cc13c81bb00fe058c08c821f0ee211ac0c3822304a608a434e84a106ee13842c28d57097a170412d85d10a061a8c0e8866d0c9200f429881f71fa1138623f826504461284235818706ee0f1c129834f13aa125c4a8820710da0d9411b85351e4a14cc32e914d01b511ae07383b50a6909e603f811904a6087c114869d06d21abc35684e10b0a16742e18803085a088c28e821f02c608a4235818704f205a43128c4312a62234965804284f305cc3bd81c50b9a19b47428ea904f248a2270c36900fe058c08c869d08d6061c12a82230452273a235c77b038a088c10f805b04aa05a400982d30596350a02dce850b9a19b402d43038ee206ea08cc2730232062c181807f02c61a7413d82db030e039c3b881bb06d2071457684511a06191402dc1fd00b5117e35286a3098d0d6e02c89090d850c0e085827b04e6462416d818685d719b468d816885d30c0c29742039676063a03fc07f0233094c05bc54b031d01fe31783010ee209ec31784eb05d2062c18087ad0d3a087c22f81190f2a355c16885850ee2128423f82650d561aa430f82530452080c0c38f77016e0c7c1e9807f0f46254c4a8886d116223fc030888d0d12149a03fc3d305a21eb434e86eb05d61d2c431846b00fd080e31784eb06020ba43d6869d043e04643ca858503161dc4250847f04ca1aac354822909c20e0426382030d06143c41083d311aa04bc439836c840708a43b884a10702170c17687ad0f2a355c168858508fe099410f861f06b6080c43689510a710d6e23f823d06b21fac77d42038942087c1018489164a241448188af12aa15dc1ad87a2840708a42e184c70942087c31783d306da04c40978729050e080c0e387eb05fa2c94a41857289c31eb434e87950b0a1dc4250847f04ca1aac354861f04521384341850f0e1e272208cc18b0ee2128423f826504a608a41ba8793075e061c16e852b0d06272443888af04aa07b416e86ab0d52187c287858d098e0f4c08c850510dd14ae16e86ab0d52187c270c22907a61382282c8eb10b218ec3f882f888bf18bc18084eb03160ba43b884a108fe099410f86ab0d52187c12982290d3a05a4009850506ea0ebc0c382dd08bd13863d18efb12a2145c436836709c20d9222fc99707a6254477d845f10da396428c84c715ea0d92282c7ad0f2a355c2df862f05a21eb408b8ea885d318bc18082e908fd13f60c3834f20ed10b6082827285d318bc18082e906c71dc425042e984a6088c2828223078e094c10f86ab0d52) (ReplayFast.packedGroup 6 0x61a243c1bf0b7633fa149c5bf0525118635f88d88477128410f802d0d2608ec348822903261224020837b1e82012222fc775187a087a227c39b06e6006c2fb444b890e042486a82d10d96044c20d44498d2e1a4c380848c885b08f41b6440b8b22515a10ac3d90e0e08545b34403a0ba2bbc63243fba83e17da1fccd6907f2189c3e543f99ad2195c32a821513850fae8368799021a1e6a0b2d2fb02c90f0e2e78165a1c205921d1c47500590d9e8c3865a86bf1bec5c7435ba0ae17da1a9d2fb225d0676280819d1be90cf63ba84a0858b1bec16243258eea293218bc03f1a2d0c0e25f85348603174423a42eb8bee1282174c39d073e42da134c5d50ba61e5c39682691c7a11240c042938a6606fc3d7910285230bb419e835e84f303842788e2b048642da131c51108fd08961b78cec839314441e387a312a222c420584f282ff19b493f8e8482fb30a4483414188ae2ed47f1853703fa420a084c487094601a2058c66d1181023e022832f046501862588614805b023c2fb808f060601840a08109043e08a43578369005a023c1ab818b0a2201c42c88255032a20440be869d0162230420183228163087c1ab85110b2209541148169042202c447a8c3c82fb08a433682eb02d202c447a4141821205041b480610f6e0954016818b043e1dec288808f0d3a05240be81690c4a05fc034850903922e240c782db030e154c1cd8173176e4bec81e41f78aa605ca0bfc14900ce0b4424a817f039306fc191417f8f6e4b0482d871d0e42005439b92790c2d05f60a4836900c204243db8071011e1a7433688c1036e05f4225806882fb0424030836900e21a7433688c1036e1edc67690e521d505061b480610f6e01c410f82290d3a1bac009866d11821d2c3a4817505a21424410806902920652084c02d0316164410f836900e21444047835704521a7411182d305960424009868119da10dc0a0819520e20e444a28889118e054c29741418e06208438b85d92059042616982230b221abc28882290d3a042483d879b02d20e444a9895119da06544638c9b11623b6421b88110a5e00ec17e901282131abc114822305a641ec3cd839112a2065440880b0811f087c08481bb0d5a1abc13d84a1005a062c11483d3011e16440e4895302fa0e1c57e89d51766065438185d90e51023e0848301011e01840a084a1005a087c34e84b102fe1edc3368ced118206dc875846d08a504ee09d8354825b0bac12a410984f61284016818b043e04240b1834d08fe0f4c288888d12a61d6c43986ab0d5208a40fb836d06ca053c09781118222131a084c77b011e01840a0871f04f61284016818b043e08a434e862f08fe14441e98225021205cc0df8263025a127425784ad16260ec418f82790d0e07de446895303ed09e61e985110452487c1b68131025e2bf44a98951118e326c7638ed90a5e0c5c3e384fe84c71a7412d826f04c635541b2829710da173c76241098942023c03083d30d3a05043bd847f0c5e1c7c13d802d0316087c1148109025a096c13782631aaa0d94a40886f030e216484841098d3a01840478141044a12841e9802d031611fc288827b095e12b412a832f15fa254c4638c9b0a5e042418b42258dd6004c3368fb283ef1a0c57e412d8a220d6c2c9812d039221bc468836d0d1215e20a0c08f00c21a74275836903760504a4083af1aaa16ec0fe919d0c9e0c141a38d2e82831284047806106d206ec1e9802d031611fc28887af043e074435186a504f608a40c381f710aa01ac0a041f790d64b14315862d0d0e0fea0a0c3d30d461a9434e8ebf08be05041ba87950b0a07244a98e6083931444763888d0c5a1a1c3428843290d050628882f5019205f47638141111905f643789530391023e13d84a1005a062c10f822904460f0c0be8187069e0ddc04784eb03a218bc35286a3054e3e9c628895310b23b1c75f802312c1023e0be834f030e128411183c3043e023c18081bb0c5e01d444189510376088c114883111ba2164026408f88fe00b40c585110942088c0be818706ee0f0c13d821f04aa07dc10181691e660784047885510d64fdc96242038c4a43da0fbc25503161444250822306ee058c1a692ea82fb128411183c304f600b40c58061043e08a434e817d0602058c1a684eb0f5611fc35486ab0a222234424886f12a6239c46181c906ea1e542c281f703c2080a0fbc511061602fc17441c986ce0d94097812d0d0608ec26387a30bae1ca20bec4a1043e1a740be81f71d0a072412a41f78942088c1e1827b005a062c03085ed043e074435286a31f4e254c4ac8c9b1d8e1f742508223078609ec114825505960b0c81481f682fb128411183c304f600b40c580610bda087c1148255059605f40e886a50d460b0c1538fa718a2254c4ac820919363b1c3ee81f7a67e249c7fd83f5138e131c40e87c301e64b3a0bec2550942087c0be81c984460f0c0b482ff1936254c46e417d80c218c40e481fb02fa4b4c26d81f38962150a0e4c66d08d905f60168322828318b43e1402d80c21a740a0817d039200b43368e8502364c8c0fd80e1206100b60e4817d005a050403081f304f607dc0fe81fb21463c9445641f7853a0e841d18dd083e700b40b4822304aa0b2c1088169043e0b4c0098b1a8393087c34e8061028200b40be81db0376088c0c382b5069e))) (q (q (ReplayFast.packedGroup 6 0x2b745238a5f0c3e07b431d8b73175d0dde2db904301f50d8660a8360822b29bc5268a73053e29a43af851f02290dbe56e8ad71bf6291a075c0eb14e90d8e554911b14a50d86a3d8aa8822b1a7c08a4333973a2c4a196c17b09a503ee2db800329024024299845508ce39ea011c00301f6008c80e41438286000a16bd23d0d250b0637f868b116509965538a3b22724b0c5d3423b8af21a3c1b64203879a24bc49688b30c3a09920f5c70b2109048e2fd85da8057187c35581eb0c7100a60158027005241044b640038246080c001810a84734e1463142038246000c6d141d3979208ea091c76d03a60b4c001818b0446048c10f82c10ee20b2c250827b08fe144411c81690406095211cc00303161eac36981c908fe14443ca83750ee2128411182291e6618c40f081871a5a2154435888b258a01046ad83650c5a18ac09882390d1e27ac2eb837e8583074c00182838ee209ec23f821f0316058c0168d15031d074e3b681d284cb2dac57f81af04433fd442f41d382020b2c110847f0ee2000c3af9111125e24b41328b6b15fe1d5c0d7917f17664cfc18a8ff525561f7c00381d30e564bdc079862b0f950996888892f125a2dac5a7917f0a224b8495542218ee2444409187ab00060884369866d19da305c191903506a60dbc60c424b96d62bfc8bf8b530629088623f800302021c7c196875f065a1944497892d16d62bfc8bf8d4b176606bc11087571fea217c30f8fba8443088428888b305c60efa110c86d155229a438182e30e5622cc2cc856f085908661e68bc283bf12c429f41cf94ea26549d782e32032073a0edc3f51a1a0fca0e7c7f3116504564978935125a2f2447f844712322dac4fe811482471db4091413785a61e6a097c14f0af1012e02587088247000c1de8771025e1bbc0918223094233d44aa8919005a320412a412f80061ee40e841238dde048c2a88d0914f5048e37780031a1229f208acc7f1f4e1bbc4988189024503ae5388a73226e28d201cc2df0665000e01c800301bf1dc400283a681bb305406e4041825e429a010c0210f9d008e3208442800703ac2db80030eda008c10f85350a6603945e38c5f03b6037a011c00301d616dc29a80e5178e317c3b88039077209d4a2e8375017e44443b68d2300d6008c7928f3301b6077c7aa8207093d008e01c87710b6e14d40728bc718be354c299806b08aa008c2178a4d0a8a03c43af8b011a0d008e3b880391a4601ac05f80e5178e317c1ba8f54800700e4035811504460b4c0c3876d05b60744114821f005a0a9c7d38c5112a625444ac885911fe1f744b3877108fe128472c83771d2a000c0118021008204c46df87ce822b1db407585b70ee2444401c8533086e14d405f806b026e114460a8d4b250e173c0bd850d022a150a09bcd2300d60a0c14f875f1eaa24b41bb92f316d63e9c54340eb826e1eac2db80391f5e10fc0e786d30f2a05bc6078cfb04963ccc28380ea839f16dc29987ab077610bc73d41378072073c1698faf04321db40c3817304462ccc09b42198072061c111837706c5073e3b680391f5e1dc488882d7026f4a1c942817b0b9e134a091c01d165500e601c8f6d0b7e410c13980391eda121c01c8f6d0b7e3ebc299878d0581046660f863e80b71d642bc403980b612f42db803905960464082877102461d7c8888b6282472a0451f8a6d07921b1a08cc05b0b6e09ca02dc76d00b503765368ef319e902d625d843280b7040401c904300b63ebc5858533016a1dc473d842f08aa12ec87c898b0b9e4ffc67c40b59f5e03a485b81fd0539016e821827280731db410f805b04460f3406e81d11f4e254c47580b50b6e00b410f803902c5037602d80b509e22f1c08c40b584a602d425e82231aea254c475805b005a087c0b1827315da10dc6a240b5816a088c1e682cb0ee2099413d8d4b19ca254a05ac253043e088c1e6805b069a00b411482cb0b9e1e744a9895112b2326c45888ff0fba1dc423f827b0942125c8218173035a400c62e83f506f20dec6bb87a50d2e073c1b0813680b71db410f805b03a2088c16583cd1f4e254c4ac8c9b0fba037405a877104f6344a05ac3cd043e07447d38953076a3ebc97d8f2504f2038410382190169037611182cb04a61dc411084a102460dd47b68c5d0c6605ca02dc22305961b4c0ed877104a609ec23f8d75092e09544a98211192a05a4096846b00b602dc38c82570f1a0372243c7ab087d0b2e165927b04450a4e2db802d0d3a2c4c1498fb087af174466843b3811628520c9c18b0a2219fc0168229108e223477d890311a20f5c34981930b2612d20e4c1c902d2355436d85b70f560ecc799866d19da07e40bf836f0cd10ece3b8827b092216dc0c585110cfe00b40b1834d047b2124473823b8342063a0e4c65104c6088c37e8625092216dc0c585111aaa096c2c2867f005a08a41d9888d10de2404348938309161dc425083c7039208f42ec823a8763193c697830a84c705a41d882630b6e0c8a131c26307671dc413d4263876205cc37e82630ee21b4c2509481030e095419d814684c70ecc24382630315121e0b183b10dfa19fc0168533086e457c5fc43b382c619fc016862518da10dc299830c87631eac3128487076609541ea818b0dfa0ec43ca86d302c6522c963818687630f540c581bf09220ec428883471946) (ReplayFast.packedGroup 6 0xfb479d419382ba18e4924826b0fb103ee167801480c301ac030409fa62e11c40a14061800603ec4a8891510c6027c0b181bb00c20744358818b030e08a40c9894511d6231c0dc82db203241b4067814309ea116c2cf84450a2a03242974193800606ec11490590326072616d901920da050a0dcc39303de3b8a0c9c8991fde13d20a1c76506be2f4c70740fb8006027c0b181bb00c20744358818b030e2e5403a905705d5027e6d1809f01f5049e465848f014e17642bd409f9f6a01ac03090c90ebe24bc5ca80c300ea1ee41df86b106b50186030810b1b460186035809f02c60184186818b02d2061c16d82550c3a07b45b08fdd11ce148442440cf872a16840678e80822b0e4c0f78c8e81f72a94529806b00062abc4be85ed0ebe24bc03a89ad1b0229a2075c3951eae338206fc61d10f217ec4ef40c3800645ba030c09f0316061c191830d00d6058c16d818f04aa07b405b80610eaa14842158b3a80c3058c12a81ed05b6063c06f8061069902de00181bb045202da030c003031e0b6c12a81ed01be00f40dd87b7037e030c2c2859100c1030e00186210c4606ec16d80c303da03ac75588e711de23c457f87db16fa14bc68e893b017e0dd4250811f176e03c407f8c8d002a081c38a40eb8d7610040e640df9f8e2cea061c1ed0d7a0e4c69940b785a6276c111409f80060c8c05b897d14a62a94557806b0ebe24bc4968bc9172a2f3403a8b6b15fe22645348a3b251200f41939015175e027c58e84b30bf602fc53e8375098e1ca43db81bf0992047c5db90fe816f000c864806b0aa22a7c54a8979147207b4720892f17922e545e6934f1132416480a9235098e0f944bf4093873e0d8a011c00315062b4c0388af88007024c00180df01f61ebc011814306f1024e0018023075e037c07d86d32902355416881fd01860ec2011c00301be03ec05b802301260452011c0df01f602dc01185b7086902de00180df08fe1ebc3b8876d016e03ac0e8822904aa061c10f84a103160a9c16e8511024e16146aa825b1ffe0f4c0b48323037e063c23485cf03261e8c315862d12a22dac43688b1080a210c11d4127816e03ac0c3806b064603ec0dc8b9d0006049c06f41b981be000c0df80eb01f61db410f825503a21ebc3b884a105ba11fc0c585111ffe05a41e982a70f2a2c4c1ba84692206173c32787a303c25132093c7af087502de06f876d016e087c13181c9024d02de3b883bf03724a5c07d86d3016e1db41de82590aa237ec54b41b981be000c19181bf01f61b4c231412781be000c07d86d3162614243d787950cda47bc3a992fb08120a5a07dc0df024e1db40dc8255043e08040e8823d0b6e410c3b88173094209ec1e9832f059a03ec0b4423d8506080606f812708fe1db40dc821f069a00b40b187710402062c13d8511047906e606f812701d606e4100c003075e16dc62f9039178e1b6407483fd04020c2a12ccdfb154d06e606f812701d6000ca458322824f037c09385b70eda1dc40dc8255030e058c12c834d094207b416e833b03a211fc3fe8ef711ce23c45b588fd16fa14d41538785017e2cac2b682f906b21e8a19dc00301be16dc3b884a105ba09540f6876d005a0f540b9833b0a6a02fc46741b98006037c09380eb07aa06e4149ce3f144d06e6093800301be03ac1ea93d10b6e1dc40dc8535017e14cc69184370526285c2ae8a388527000c3b681ed05ee216c5888eab0c76187c14941b9824e037c00180eb07aa0f82093c76d024e03ac0b1818b030e0d34075802d0371049e3b6812708fe4a5c7dd8771077a348c06f8003064606fc082806b0e3e0fa430f92b903da0ddc4be8a69007a2a3c1da83b91066218c7168d07041203c42cc811f109e02fc5d7885b162200ac31d847b1f490ee60f6861f17922f34015863b1a5a0bdc2208381081a4b2a1dac8b31092218c42a8d071da60bda1bfc0f30fd10dee380848917ae4a9c34840df86f6000c06f83af1eee09ca1bdcda3021502de05b8c2119d90dde28881ed0c3e14b21b7c68d008a21447d242638006098c10f43638296105a141c0eb0eda0a0a0dcc2db031e2cd423f41278316087c0168163030e0b6c0c78d1508fd038e1a381b901c6049a0a3c3591f4d03ae0a3836301d6368c00183af1eed0d8e3b88147020a03ac0358d230ebe24bc4968b6b15fe0d8c3b6922f0ba211fa1b1ca6d20320d861e9800715f90cce8c48da2853f29bc53487c514cd051e13980eb81d6045400187af0ee2051c0df829f077e01e486491b6853f0d84001414781d60c8c08ac0030f5e16dc299843b08a20cca075c76d022a000c3d78d35239a051c075806b053e1d7c49a892d123223e45b58363037e4a94668837b0b9e349430a436380d61d7c4978bc91a6a0d8c2aa8a29174e285a14fcacf15ba2b5c5238aab258e297a075c147022a000c3d7877101d60dbc1bb829e86c30d1c39e429f9bb21d7c1b0892d0aaa2dac50d8e611455051e08a91cd0ee203ac1b78079053e01ac691923f251e051c519429f8b6e000c3d7948120861a746ec8f231a7e334208ac76d053e0de403587b90ebe24b45b58771022a398491f437b8dde31fc7d385cf0782186420b84f7100d0d8e1b18aa486f3000c3d7832306ef0d1c0df873c853f16dc7d787710a6602fc21b837700d60de414f923f00f24f2a1bcc06b159e)) (q (ReplayFast.packedGroup 6 0xc54f4107805200ac0838221231a2bc43af81270b16165c4978935125a26145ca891916d62bfc80284f5039108860838202839b0fac396410780a200a40158061039a4b4408341cd80520144093802b0ebe24bc5ca900509d224b457f8b6b0a7a262452084c72712083480c8728824f1adc2ca8cbe820f1d7c4978b95200a13a44968aff16d624d448c8bc90a7a17b428e86b115e2036c7f38595135a13d4263884d01da060439385fb06bd03b6453875f125e2f247f3892d16d624d45d088b103da27a495788cd0eaa1d5c41281270e51014600180290ebe2a7c028892d28c206a2028c00315a624bc5e4871f15c21164377847700a1036e3af892f172a4014274893512322f2429e92d10d622bc47f385950d1a13d42e18851116e224c0238d5d1c1e1cbc0f682c481a70c5c0f940298006041c014802b01da2b4c54180db01a501361e6804c81b7000c06d8ad281db041c0308029005603b40e68029020e000c07691ba840b000c72940ed8bda00ac030851d01da08143af8cbf125e2f245ca8fe715f222643c08a37202a15fa102c0610bda147435e86bb0bee3ca46918ce1131e03ac01387d881db000c546802b0bee03b2101c003237507a62fb8a74820f00a40158107000629045698151034f17dc5374107820e0184014802b034e073606d851d0ebe32fc4978bc9172a3f9c44c8781029a0e541c487d90b8607b42ab88931ab906ae9ce8d5c834f000c0028029005647440d3843108ea4f220d3c0030ebe24bc5e6899d07d211d457086a905b621ea0a6d05d202a28fa083c0610052120408387b7023312c429f85430c221f2430a84670a1206f422a89830a75041e01494b080af2a2485a88308053000c015802915a6015c0838a8301a71f5457c405380a607a415e897305f60fdc17081b11002034a083c00314822b3c569875f02a232fc4978a6f0b162e5455f878106ea2a540bd80a90aba289a054c7b7037e2edc1a9405780062b4c0388a4102a201163ba8a6e805300ac0308029008a14743af8cbf125e162c5e480751fce26b402b8a350eea291202dc7b709f64bea02bccbf0b2e1d7c4978bc91fce16545ca8899098e13d44968aff16d624d45d088b1179a07b44f492af0eaa20942fd8baf0eca029c2eb901b19a1011600180290056292c8e884310ebe04643aa87570c3e188c310892f086e232c65b805b008a080c5464045817e1d7c4968b6b125e21b41f480570089016e0018441153d015e001875f125a2bfc5b5865100c2096c6988ac90ba217ec63387ee808b000c0ac899d0d1a131c422887d0f860e6405383d306da1e6c14a8240805300ac02280570ca21d7c4978bb117922f3401484830ebe24b457f8b6b146e0c9c08340578006011401580610a3a267452591d1151a1d7c076892f125a24dc49c835717922f344588b6b11c61f740d7805b0152069c02b81ab0126174411a40a980062a349d4906280b7015425684af094a18ec82087550c4618848098579102a029c3e5405780061d7c4968b6b035e24e43ee892f11622f345e4899d00ae069c1c58c4b190a0bcc31d80a9029a054c3ac82df00b60fcc2ba8421079e175c4fd41a7800606bc4ce891d098e208496c871680af000c4ce809300ad0116015865100c20fa43af892f125a2f245e68b6b15fe00a4022807100ea0c9c08381438eea28d2083c6bd0ebe24bc5ca84e90d761a3442882c90b8613d4353892d15fe2dac49a8ba103da08b458e85fb04121df43b287eb0bae1fba022c0030ebe24bc5e48bcd00524744001875f125e2f345d78b1d02b209bc4968b6b15fe17ec1938a4b126a2e841f48651008a1aa4570885f0eea4792022c003179a2f2428e891d0d1a170c30f88511f4a2a7c4668045007221ec1dc88488127056c0ae82fa80af11842d24037837a024a015c00314b225b453180610a3a28cc3af892f126a24b45ca891916d600ac3588af103721e040ae803712de349c5fe85f113dd00de0018a6315e228cc3af892f172a1ac43c0815d12da06e44968b6b20da2bfc49a891910da2f2401b85ed0b363fe46c980050e56228c449826b034e357201bc15d0d62064c3ab861f0c4640640a18813107e21dc45d85a300ae09041cb83d3006e341a015c02b020e073400282018bee29320e6c00314c629643af892f172a1e0465f8bc912da018428e85ed032611d478741078006298c06dc47500e103561e99019044100ae0018a590ebe24b45b5892f172a2f244b68a630ca200ac527928b080e25bc08381af02f62ecc2e2835314a20a1c42f87290c3e3194263402b8006297c52c8a330ebe24d45d0892f172a2f244b68a6300c20fa406a8cbf0f0216142ca859714a2073412d826b0a5200ac5c08267040a18fc5268a5d040e375412884370e1643cc50c80db0a7507360e688a281ab000c52c8a330ebe298c03080710d7a1aec06a820119c108d614d8557076d080600183e912da298c5288201070e0c92100c7fb039b15741e440d5800628cc4b68a630a3a1df42cb85c314a2200c2ae80d507921dd443a41b995e21ac43af892f172a1e040ae892d16d614f43ff943d0b2a06e445184c7262e06bc39441b98ebe24d45d08919125e2f2413582bf0c7e1cbc11a847913f1041e001875f125a2dac52b8ce9126e238c4978b9514c6041c2e883d7170e257c670829b0096) (ReplayFast.packedGroup 6 0x79c475888d1a8a02ac211800d1bf22062037c775004600142504003800601ba16cc00309b50b3600184e28593000c24a42c580064dba00bc003002d0afe0018ea6857b000c9d4400f8006003a158c00306950aae00183488537000c630429780064f2214ac003276d0a1e00193be8507000c96d426b800647e2133c0032155098e00192dc84b3000c16c425180064752123c0030561090600182aa847f000c8f2423d8006476a11dc003233508d6001899c845b000c57041c5800607120ddc003037508860018a8c842f000c531420f800628c2105c003155d076e0018ae4837b000c56d419d80062b2206fc00315a5026e0018a4a80a3000c53c40459aca32944a88f1b24ad00ae35e832a8047000c0288ad314b200a45658023159e1d7c497807514de00043ba8acc8047000c0288ad301364594541802b0bda00a45658a59131201148958d35159a01c40118947127e252c4818b6b0fba1a448348d6508e2135439585db091615b401c88488137000c04d805115a600a4022912b1a6a2b3403880de81f30dcc03e854281bf1d7c6688cbf125e158c92c4045800601445698a590ebe24bc03a8044813700ac014806100ef12043db81df0962185430887c9037a141c5da8457210614ea015c00300a22b4c015916515062afc0018ad309a23382015c051157e000c1f4805115a61c7c0148acb14b226243af892f125a24dc5ca8b6b11c63664846802b07ae17442c58d6d08fa359c38389f3095217f42ad87d28057000c0288ad30ebe00ac52c405180060144014807721563c743af892f172a026c56d8ad700ea50f42fb936e819717ec4f0409b800600a403b80510ebe24bc5e48bb9125a2dac49a88f91e3a42ac30e887901364a0467480cb0a264ea43cd40cb972a22646cc89de8137000c028807700521d7c4968b6b126a23e4495861d10f224644978f1d21560fa404d851315ca334457485d50e521b74425889d05b62e9c459819d084d026e001875f125a2dac49a88f9125e2f245dc8aff172a42ac44c8d9901bd01de04d807701f2032a0d5c6bb0353166c65f40f98ebe24bc5e4802917721d7c49a88f9125a2dac497861d17922e540a18aff05b603ac06f40cb80a2295c03b80290ebe24bc5e48bb9172a026c0658f510b3a103c52640cb8c3a1d7c4978bc9172a050c4968b6b126a23e452b8d930dcd01de04d8cd90352018428e802900a2296c560871f0ebe24b45b58aff064e2e5444c898d20ba366435f88b100ea13d448584c7102201dc28d875f125a2dac453883d11fe2f243aa823f0196091c3538a0120be112433a889e81972e5444c898d20ba366435f88b100ea13d448584c7102201dc28d882d0b86200c0d582170ebe24b457f880b0eb20c64057855b01f101de3af892d16d617441eb895f0a32162c14d870909ae01dc06541ab8eb2076c46541a98052014452d8ac1131a1c7c3af892f125a2e5403a905d1b32226453884f5121617dc5b585d112be162c12387ee804b155c012409b80061c7c028802914c62b6c0d481ab013617da0edc55b2595026e001875f125e24d447c892d16d624ac30e88791592359c6c9809a8357000c56d875f125e2f245e681a90eb2430c49a88f9125a2dac495861d10f22bfc4368ac914f23644364807b102e21148f28e2d1a0e23745c3821307cd026e28b809a8353000c56d875f125e18747ed41a780ea17dc53241578ebe24b45b5893511f224ac49790110c3a2f245ca814312721f740ab88bd07a2171459681da82af187443c892b0dce01ec1c8885102ae33820a4d29314cd050e35e878104d618e2076c75f125a2dac49a88f9125e03b41c38ca081db2e54294861d10f2277c06dc3d312b9016e6cf85b9037a0e7c02d87408137000c5e68bc90c3a267436e872b121200e445990c30fd6079c3608b388127045c07d405180c2147401485ed00a2026c33f81a70ebe24bc5e48b95179a2ee40a18093083e291c0f68b61086e24b457f8b6b126a23e406d84810a65036e5e48b9511322ee427480de8127226456b8a430d622bc40f6901501261f64263853d01da036a0a1c0290ebe24bc03a80610292050c5ca8075179a2f240f683350eea29920a4c75f125e2e5444c8bc9177224b45b5893511f217b428e87b70352187443c90110356045c07d869d1b3e32fc59c878102921f640f382ef122d06ae5ca889902ea06dc2f289df0c2a13a424040fb8f6e1c343a4874b0a0e03ea0d4c75f125e01d43ba8a70834f026c0d3832481831d7c4968b6b0182131c1c88ca0834f00a452d814d8ebe24b45198aff2869026e02880290bda018428e809b00e234d43af89e9125e25a44d68a44813701c40148a5b14ba28cc759875f220a334404d892f125a083c1058bc9172a23fc5b590c112361e04594879b06b222aa028c00300522b6c30e8a4b0ebe10c4497893517922f3447c814d00a23a9c5d34051800619fc56d8a4b23a22d842568a630e3e06a4001899d00a23a4448e414d80062b6c30e91811911041e16e8b7e80a30e0472d402b925e01d40d3402984424634110802b005201443af892f172a40145e4810700c214743588af1029a3f9c3c0857f072a170c4498557035508860288107005200ac2f6847500061d7c4978b95200a2f2438f80610a3a45748bb82bb28aa0e542bf89ef09563c8c6cd8ed68393)))) (q (q (ReplayFast.packedGroup 6 0x1edc045800d0ebe17944978615172a16142dc90a30f061b8c1688375018a215c0a0854080230044089c4a1030e06ec03a886305ba05a471182548023004407d403b85ba08d4082943510c62f3443686ff1a5a0bd46ad81e30262086c40d4021a1460b442dc86e300421d4c3a5871d0076183415781f1083103ee02881bd0ebe24b457f943501350046008808d94b60534526403ba14600ec9de811b0ea6139c96985ff176a1502008c0110b0a00140468f2919c102362c28271011903e62dc8b2e811b1edc2c2800d14e20efc2dc90a30ebe338437182d106ea0314046811301cb07c420d40c58f6e06fc20b8a350782348c8e14011807e0034317871f018a00444b6821714b6293405bca4f078e1d7c645892f125a24e42e2859500832e545b587dd016e4192008c0c5007e004411a81bd0442014411e82dd0ebe24bc496886d16d60a1c0208e6927ba37342b7813105821caa008c0c501f23ca401f8535017e348c88882f51d0221545be8b6b10d6352c2b2856117e61d6c538897100222992062c03f000a00343db80c5149a29443af892d16d64adc29a85331e4a20dc5da8451027e039468040c5807e001400680c500a2072407d81238aa2082a07dc7b70a6a14cc7928837176a114409f80e501f608b208ac55d041d03ee0de8dfb01350316002803f018a03e601583be818b1edc00685350a663c9441b80bf08a2005409f80c502920b741c18f5481cb1b14386869b219647c2062c7b7016606fc0278e9d0c364ef412187370d3602343af403f800a00fc006866d01a612c419190e103e61734240807d06aa11d427640c381a60c8a00cc66d067e1b1498a8018807f17dc002803f030e12840dd85ed015701d44a8886305ba0f4c15082d4807f00fc05592b8816f418c46e89f28157001401f80ab00de17b423a83bf00ea25448aa807512a2218c16e911117663fd409140af94ca1b1c51a40ab807e4ae401f8077000a1edc258803f007a0c8c1df81bf05ba01d41c1861510c6161474080bf0612047a046c92f126a01d447c903a80ef030c105403f800a00fc03b85f70376088c0c382290902128416e83c71cde26d203bc5f7007e00142408535017e348c888807714b6470c519407784823ca46918f54807f01dc00240218d8a03ea002c03f021600fc12980ab0376162c0c38229001a0084328862f011a173412985d10376001404b84a1005a0ea4a0f84e50dd625443ce83c10b9a19b460b8665210a142c2398069054a0dcc09e8139275502361118c39128a252c42c87dd009900fe055808d033a295c01f8a81071a2614010800d147e025c3af8ac319c224bc49682b70b2e2e545b58717032a132a046cda3040a003401085cd015600fc0e2866d182e023428587510dd6507c34e817f26a102ae002809f8bee0e9a01fcda3000a003401f8020812f0cfc4928eb0807f00f42e6866d04e60e9c60b83a91e06052c01f85f70a8613340cb81b306e6047c49280e5165d01be15e825880c3346c50b402180420184085405984220312010c061030e01bc1ab816904a608a40dd851d0eea0b6c10f802d00261894a0f809712a6254464d888d172a23fc6cc83711e8a0084349869100b220f42148f1b103202bc18c4097a83e189416d908d1b2623740c883d90d9200844a2894710b22234481851b0d26007412f839305e500866cc8371004101be12984a1037601bc00982d480df0c040374061800a0e9c3ba806115822b0c51f80970ebd01861d387750ebe24d447c83cb0aae0e2468d8a96807726ac9a3402b80ea3362010cf45098d0036011818702c606ec0158223056a00340e886b115f604544a28947127e252c4758859193624645b587dd013e0b4c27e803b21ea054c22d400d8056008c0dd82b5044600342f6818702c608a4030851d0e3e03e425080ab0ca20b4c05b82db018a010c41889d311d6326c0f3803b0eea00b410f834d0c6e26b448788830846008208cc7390c2502ae01181690376058c0c3802b056a1c7c0068061044606ec11482d3016e0b6c10a80c500860ce44e98213015607bc08c85170fd61f0c42782c71fe6220c5ca878109d21aec26341198902070207cc2dd00ea0f1c44189510f3a3fcc3cd89d308e2279414781ed03de1b3a054c277073a09f430180f881433e6c1b9402b87d2008c00685ed030e058c0dd822900c21474015802d043e04544d6891512a202840e882a718fe3e9c3938e0f099e0624146810d0e52063c4258f9d030213d40f68395191d0286030851d0046061c114800d0bda058c0dd821f135a20cc0168115069a0fa438f80a102f604640d284a104aa07b46d2818f191e2c441ba8395128e02a469481730b2a0dba0d2c023030e06ec0d2900c82331edc03084810231028628e8187045217b40dd821f135a254447a802d02d201dc00988dd187a21e45b8892b1aca1764050872b107e0b6c1e98d691e361fac16b402b8056008c0c38163067a06ec1c18c8f03da0952015c023030e058c0dd822908ea095419e81ed00ea25dc1e9883312a2165c3ce879b176600ac2ec8eeb0ec90b7e3ba821e832320846d6872880df06440dd400d8046094c037802d043e0d340068023030e058c0dd82df128a23ac6d2825485bf008c0dd8d6d0bed00360118253030e058c0dd822900c21474250832105ba0e0c8068c8f128a) (q (ReplayFast.packedGroup 6 0xfea011c2d509410026035802500ee0014012875f125a08ec00480290046072402c801b02290096035802507c20204012800900de008a012c025001200a40118075010625b4528875f0ffe293400d92b6810701d4040c02500f31d7c497892d172a2f345b58aff200a13a460d906d0bf600e203ac1050ebe01d451983c9040101d6002802300f206fc03a85f7077d01d625884810a6602d43094025800a00940028075001200a401192410f72006e0df817b009e0ba401e814b06a6018c122808906e6006c0a280bb02bd01d60028a5f004617b405581e880df0c8c258800509020cb429a4059a8c217dc0284023840601ac0118e4680a73fe43b28f5b09e9008e011875e808f0b6c03a8e76804724bc4968b95179a01d45b58aff0046401460d85fb064e12cc04f80398a7a049c47b4023800a5002004c0050012085c148875f125a2bfc49a88f9013606f415f8cd10b9e08441b38c8c801301ac02c80230bda0fa4002806f12da296c3af8f0d00022f0c4978935125a33445ca88b1123223e45b581890072049c29e81351ad21d9439587eb115241ac00484f51912165c3138ce1091e04ba004c75f125a2dac09a8729116a212c3b288a90e5624d447c8d690fd6049c48c892f1162000402981810b2e1cb46708047029e0fe42bc8009091d01be02c803900de0b6c3af81270a7a03ac497892d172a2dac57f900520da032a037c03900b21d7c4978b9509d240144968b6b179a049c37a853d0f32176416d8135114a23da01cc5f7007101768028fef20b213d201cc03900b2008c3af892f125a2e545e6807516d62bfc8028b5914e228d402e84e9024e13d46918211238632340c28e69041a1d9202ec75f125e01d45388a35125a2dac49a88f90bda1bd45e18cd10312348c108820d03a9014e37a906d00a501660028ad714be0a443af893511f201645238d1b2969009661a8a2c804709cc01282170522008c04d8005037a1d7c49a88f903b636ec116808105b624b457f82110632470c0c28b6b125e2f340ce8235057e42348368d6919121d9431387c7014a2ebc0b58e4e804b04141f4806b000a009452b898513b22b045628a3f215e33443af8bc305b61fe40c48935125a0f6407588f916d6196c26c87e7024e176a012c06b000a00947868a5b14be334426f8bc3126a0174496402580d600940378a4305b61d7c10680eb125a1fe45b58d931ff2278435b81a880df01ac3af86f5178624d44968cd100bb246447c8b6b0ba6175437a85570bea2bac134872b0422226c0f2402580d6001456b8a470ebe0b6c10891c3126a24b43fc83db07b22e8447c8b6b09b21cac44887e1004a08ca02cca7502a2291a029c4f51246073201fc1bd1786076a01cc06b011900ae537924d14d90016035800480232e547a88d910dcd00160068011007e0014015803906461794044866d036a03fc0b28541013200f40ec811f210a36cc0b881190c2900e6006866d182e1c4400a9363275619949d0800d0cda00e436a84531c9500e600680378cda08943a6402b8cda305c2e690e1005602242f283530a8606640c68083012e00dc02e81f9214640c403482d902de028201bc66d1d0a03e43a0402b8cda438460b8711002a2c9c9d5809705b200ac01b86e30dae05e201bc66d05524e8433382ad1d0a1d340ff827f0c160282015c66d182e00549d087110166047407e40118056061c008822302d208a40dd805904a900865e88798802300ac0b48187002200fc01082db006e0d4416f403791ea0954108845e80430034002803f00221edc0158169030e08a40dd803b05d21dd410f802d002600dc2c285b92146008437182d1007223d4096403984b618945ca8bcd11fe1e1c9c18691072a08dc242848b050a170c01c81e10c8a2c5417b403785d200ec3db8535106e14cc00a814b08a20b3c9ea803717ce0282015c02b0022014c3af892d16d61dd4759928b0f35014e0158053131a06f4542875f1762498c41840538056004401f8005001a01bc029875f125a2dac4978bcd17621dd4045838d20d2129c18992711061014e2f68105016e014c2c88b99071a338205bc04f04b61dd48e7838d0ebe3384497892d0b2a2f345b584a720d20302045cf67143901b60608765095a12944098c9080a729f44be8a3b071a1b1c670892f125a24e42ca8bcd16d61f7483481af00a60302015c011007e001401583df007601b41914085841e15740e4406d8bca06dc3db80ff207a18540cf850902ce0b2201dc5e5036e1edc036861520fe416a015c011000a003401581c902460724174803b21460b44042811480570044002802b06461edc0df82f1059e2edc9608375093633fa015c0050f6e0034174803b0b72428c37182d10ebe24b45b5808501ca18348a886eb0f360f0401540858f6e06fca488bb7082e005497d808480770ba43db88370a6a00540a582cf27aa00ae0f884128023044c01d801102ea00fc045802b046a085c0de8221047a0b743af892f125a2f3443686ff16d630ec083829527ba39a40e5813113f500ae045803b007e0034317871f005625b405b8a5a805700ac045c03b00a229344b88a650ebe2ec48888830807702340088005007e022c01d802b00ed00ee0db87b70a3a00ac0de85e50c2a428c168803b06ea215c2a1403b8392026c01d811481170efc0288a71036e) (ReplayFast.packedGroup 6 0x30f446e8879050101668eb8a73150e264400640278002015c2409043004e002202bc01100ae4444004862f0ebe24b45b588dd0f3611d495587df001a2a1a02bca71150a48ec2328ac080a700040df834702490136191803f8ebe24b45b580db020a00fa020c5ed008500fe4968aff16d60d844974011802200cea31875e8053000427890b700ce0eac0fe87b70dc60b447f18285043a467413c830f25f62cbc298883717521d12013c4b109023c9429a853f0766115a008c3bf0022002200dc001068e2e12008c001074e13c485b81fd07562d7c0a4400d97861d7c645892f125a24e40068b9516d61f7483288dd20c612bc4f9400d878e1712004c01b001a00a4888800915962a0c53789890081002600680292222006c0048011131a00fc5424011801a00a4004875f125e24d44968bc9172a23e45b58aff177214a40138011008500268888a7112e22994004875f256615244978935125a171447c8b6b202e1b9a006c01b037a014406f800d041618742f682e30ebe24bc49688b30a22010a014c0290bda00cc5658a6f13121d7c497892d16d62bfc013804387a60b8c5b58aff00862752019c01b0066179a021cff51766010a019c0290bda006c30e841f0ebe24bc49a892d179223e45b58aff177224ac43c804d01da014c01983d3039d00ce2f6875f125e2f245dc901101da00cc0388045808a0c8a029d30b05c60f72026c01b077d011600084b10f6e06fc1a3844b0c29010e80c85da80832a945e1875f191624bc49689390b8a167c020403f954e0df43af8c8b125e24b449c85c50b3e2e545b587dd0a52373467a8471162e0fc2019c75f125e2f2430e8b95028624b465f878121820e1c2bf843d098e148c0be40298036368a011c2670a9a09aa00dc01b037a014404d823f2531006e3af892f17922ee44968aff16d624d447c886d172a006c01991111a96008c01f802700524ad41be85651ab5008e0008481208614cc21b802314e228d45378a65143624ac2a480f504d900ce3af892f17922ee44968aff16d6006c02180330ffe036c0138a43240e0f241718afd1c5a341c2eb8ff50096082407987651cb21f1a019c00100860fa44968b6b126a23e45d0892f17920b145388a3514de00cc38f8231125639a41088f7b02ea286c448808f14cd010e4968b6b125e2f242408533086e008c49a88f908ea40ea01fc92f17922ee44968b6b126a23e45388a3514de2994808892b1ef60302019c001126a23e427882c514e228d468d8a731b3e024a014c975150a03b4541402781b603b4734920b05c60f4c71680070dfe0272011c4750045009626e828f0bb5008e0388d350c6e44ac57e401b801a006c3af892f17922ee44968aff16d624d447c8023159650d45204023972a14a40118ac1240e06ac7a88d9105c63fd42e988f680472e542948011286a28fa00dc0010ebe24bc5e48bb9125a2dac49a88f914e228d45368a6f1ef6364c84689df0b3a33841ba839114ca3ddc74d400d80a2067411f875f125e24b45b58aff0f3636442ad800680130b14538897114de1c7c0ab400585da00060358005003607440048223030e08a40dd80010ca20b4c00682db008620c43178859193601344418881172a2dac57c8c39200a4c5c5d990190d6e056c47b401b80d6002400d8a4f000a297c51982c30ebe24b45b5931712721f744978b95042e25b494585c520fa2ecc3ce83f5117a014c01c85da8037006c004834f000a076c3af892d16d608841e68fa7045a1dd411d401b804a17dc00d8009069e00143af802317621bb2012cd230012444400d838d069e1d7c7aa8bb1004e20c2011c01b071a00241a7875f19c224bc49689390b2e2e545e68b6b0fba40142538471262e00e200dc009069e0014544807900120d3c3af81a7125d000600280090052006c004834f004a008c0008033131a362c241403380120d3c10c401b80120d3c0128023000a26546c5801a800300241a78025004600145428a8900660004938807908e900a60dd8229030e088c15a81d102d21bd41698339008641ec05f85250b0a14d40c540258012001415e803e804700240028a5b25162f0c52f401b8012001402b400980d6002412a8045004600340148025000a07440c382290376063c02c801b031616449b3877506d2087c010905710ca30144a389191de2489415c810d09ea0b6c067401b800a00240dd817b00361dd4174814b06d2087c0f8805d0b9e0cb429f85432062119c03e8dd304920dca02ec005001207440dd8d8324da161415985350822104c304832c80b3002400288e1008b00140048288804700240028045054e17dc0048022808b00942f68009030e06ec3ba80ab094100a60048045031600140e88169030e00a412a818f0bee06ec2c885110dea08a416d8211041a033c5c48c510c4e18a41ed80590bae1d94024805d019225144638c950a5e11bc32d40598376164437a82290f320aac010895307261adc64a84c70dee1ca2023c4770a5d01160148357001200140e881690dea061c11481bb031e0b6c2fb877506d2087c312828b008a339c6618c051a3225142ec83d90a3232541fc872a808b189437a85850b2e165429a80bf129e0e4c263883d008a15844468b9a8053002400281d102d21bd4011c187004606ea012c009000a061c12981bb008e12843ba8369054e))) (q (q (ReplayFast.packedGroup 6 0xce00080e7000e14d457684c1059a340c22a806302a900360008007001a07248c48122801b0004003839b00b20034021803d037e01441a38307206e109406c80652312049407f8145098a1dd404080330b2215440208cbe806700cc3af892d16d609948ab8d0480d724d447c8a39152e346c54c40598002001c8c4807700020034003918900a21ee402c85910aa201045788a9480b300144be8a3b154a00cc0dc40518bee001a021c0010666001a006c03d0002001c8c4839b1b4606fc3db8053176e03fc1784007801a001c019855100830cc451c4033866228ea015c00121aa52ac034400f800206fc1f1930f01c60484780844c801b001c6ec8001000e0c7c007400b84420d0c04d40098f6e12040ef8837176a14ca003c00700660142003c00700121d7c497800d00f21644005802b118a14440ee8072801b001c004875f125a2dac005847504721544a444009801a002401f82d9001a001c004866d0139005e0e282a2800f002c0208043000e1d7c65f892f0b0a2e5402c400780d6010c020800b000e1a840158a890b0a162c00b80dc80d7002c33f800700861d7c4978b95197e16140208059802e01aa003c00100860034004875f125a2bfc5b58bb1125e01040058087020a444404b917f1a962e1c83687230bb2066c0038a6480870004020800d001219b403a85cd00d203a40439031000501063ea84750082002c006800916d216140009043010d01060008009001a19b403a85cd00d203a4181400b80b2002c3af804100f2164465f83bf008619fc04040438ebe24bc2c888c50a2207744968aff16d61ffc04b4041801601643af892d125e2e54021877f0f02057423a83e9126a2464041804100dd010e005875f125a01bc2f6847500864652041c00514ea29a453994390dde41ac8f940818f721a841de40738ffe0efa037cda300b3003400d8001001a021c004400b8012003402c803f00de0b64000866d00ea042492e800a80df368c02cc009001a01362e6866d00ea01a401e804c801719b4258846d00e601641aa800b0dc50166336864900ea1edc05884b7036e01bc8758068809b00040718086807f19b403a833f012207aa013c533086e3514149400d804e01c401f80590ebe32fc0ae892f126a24b45e48b9512322daca2a800d1a9a020497494890dde31fc28e828320d631ac392856313dd00360138071007e32fc3af804d001a164403c400d807e009c026875f125e2e544968b6b11fe02245e483e900820032026c08b0a3a00fc01380590ebe24bc5e48b9507d200341c2807128aa32fc2c28009009a17b42bf813321c214cc24e8454809b00040138071007e32fc2c290430a3a1d7c4978bc9172a0fa40069455125a2dac02c808313aa070c7db816c807f009c01f804d19b202060388bc9172a1e046a6808106fa29ec54181a114f90206537861f053d013601382d90002147401f802700e21d7c65f892f125a16145e48b9516d6410ca2a87811a9a013453780810c3e17b40c9404d804e01c43af892f172a1e0465f871f009902065328a6f14da45fc6a5896f0b361c0c430403f804e0fa43af892f172a2f240068009010200fc19140738f6e11b427685090972185c0db88c0807f01cc01f85850142034c2589178814301c43af892f172a1e041c28387179251544968b6b223e488c131861f0f8a064c924809f9b22044204ec0c31b450206040808b804e0b62041c02700e2013465f40818faa000428e83e90e3e009c03882bb0f021614821875f125e2f24006804d870a009c038875f125e2f24a2a892d15fe2dac0ae80090ca2022c026920b0086364c38087030b364d52026c75f125e2f2430f81930bda09ca006c07128aa0aec3c0815d14e629bc30f92490019009e026808108ea1d7c4978b95004e4bb42c28591002e01e64be8078802f00048218535002e14ca040c009009a1c7c23a867f0ca244443af892d16d62bfc080917f1a962ecc0d785cf0096150c14c80f106350136026875f125e2e5423a8081013a020a040c04d0ebe24b457f8b6b08ea19fc28e8097000a1d7c040897114de06e451a409d8ebe24b457f8b6b08ea19fc04b8081925a2bfc0404097801219440458a74809b11d404b804d077d025e00080971b3e1b2c07483ad206209ca04bc7d5012d02660008099013a16d486a40978012025c008878306ea09cc04ec0010e161edc04c90a305a2075c8a185ff1a0a040a04bc0090e3e11d433f85850b1602643af892d16d62bfc04b409980021c2c0bd85350a663aec34d82a50cd643cc72480e1097600bc8654097801219440458a6c811b0eb4000408b85c6035203cc07914d1022615d91771a7a447c1288f7d028e235a041ca6919e2415a040c7ff021e341a03cc7ff155501d6991800080df042425b813a80d703346b68a8080bb410c00040598ebe2e5c8bb402b94ea322c5444027a5da00ac2c58ac515022fbc55f401180020d1c007400d800a29bc0a188a2801303ec0048a71152e157452183c90ebd0026008911100120164013862f0ebe003449a896917422fea013c97100b200448888027015e28d4533892d238615244fa8b6b0eae1d6417282e706221c1c0d789c280b300448888a6505c6470c51b4057878a4182013c057004e179a02bc0570bda11d400880090c5e1d7c49a892d11f22dac8aa80590c4a) (ReplayFast.packedGroup 6 0x2402d8061005a004ca0f82530052011401c805f0086020a014c00b000e002402d8061005a004ca0f802904a501863ba8045800e002c02d84a1008a062c2c8806104462e8c4a2825519360bfa030c00704aa016c022818b094205a4030818f007a001c10881f700c7002c3db8037037e014c07880ff063a0bc443182cf172a494c20d4061800e042c022c00709420184022822319ea254c64d800704460bfc12a4061800e004c02282230012095436286eb0942016c030803900ce010c7f1808304ea1a6c8d581a30a7d0186005800704a6000c2e8916b02e5011600384a1001200a400d827b04a601140b9405b8bee001c12a8169094211d410f8013226501160038255065e05a410883e90e3e0f4c6f18c5110ce326c38287071742254c6c8807b031e214405c40238016009c2cf85a109e90026003800b004e01140118009044605a40b1861d05a61dd410f802d00262374602939100af254c4a885970ace22345ca8ed905ce25bc17e40458bee008e003800b04aa0024111804502e60d040b181691782008c2f684a1078e0df417f80d710c6326c5ca886d110a254c5d18d5b00ae15a44f6404f8016484c8324045800e008c2f684a10012058c082800b000e088c0b4825517820f1c1be82cb05fe1ba44318c9b0e0a21b444283ef1ab5008e00380270016002411184a1078e0df40b481630c3a094c085825525662f0401181731f1645ac0d68341110a220c44488eb172a49244304023800e1284003800b04aa017417f8585241900260038023031605a40b1800904aa063c3ba821f005a06844738b3d1a35008e0228009000e002c05d816902c6095402a87b70c3a008c10f802d0026346c47a8bc911fe417c500869303c210dc11b806f0a66428c89680a902960ffc6da4009800e0954004804f03161444250804502d2058c30e827b07a608444598db710c60cbc18e817301e200f4029404f800e011405d817309421edc0b481630c3a09ec05083d304aa084443f8867174223e468d8c89043e1bac6cf818f022e023c159874a808b002c003800902c6094c2c585d1008a1dd40274051992e1e62027c00704a601fc00384a10012094c0b4825504f6013c0b9807700ba023426082cc808b001c005821f00263af2004c0070012014412a800702d2058c0c58045043e00b468d81d311e9002600480518bee001c1298051000e01fa028c00704f61284129816904aa013c0088172809f001c005802702c6085410883d3065e21fc628886319361c145e48b9512a63dec82e8f511b2223da013c0070451002e0dd8007800e002c6ec4007804e002c043800680671b8c0584007800e1d7c019855d00d500e605090b6806724d447c800b145201845154027804e002c042402780160c8c0038071001637643af8cbf125e16145e480271f61008e02d803b012500362ec83db0f39001e3ba800680170144011800d001600cc0ed8221020a1d7c4968bb116d6026c1618221057a4c5c6ba819a8047001c01180650bee018c027800d006649ec65f875f0b220a6c497892d15562e545b58781071e003453e897d0071018e0038033004601940278775010100e60d7839120da00e2011cda300c6000c03980070046017426184bf0112010c03440238066008c09980730a6a14dc23684c308a9008e6d18023001a00cc03980030a6a49ec0b584bf0b0a32fc34e809c8047018c01980228003038c00040c5889e0002061d3cf0001000e00180008183040c00040bb8462000205bc121000102ce1f18000815f038400040ab9c560002052ccad000102862788000813b1c640004097a4ba0002043c0870001001600288a2812331ec000408ba3120002044cd030001020e14e800080f34354000407795da0002039c0e7000101be182800080db00140fa405f8742000202ac39b0001010e0fe8000808307ec0004037868e0002019c037000e00cc036804f00ed00de0008033007a010c336804100aa4974000866d182e11b40b283170932036438993a102c21b8c01b4055800219b499180e7206101060008033008619b49918007001a005c34e86d5206e0c7c6d18041197d010e0288007006618bc38f806d009e003493d875f125a2bfc5b5893511f2010c53e897d14762a3c5538055035e04d41089029161e1d5c173805e80871544021404f8002039c576804f08a246fa036c051006600040018da280ab0f3453e4043800a1d7c4968b6b125e22c45ca88c517620034082800706ae14442c881dd20ae3fc41378043035e41c402a8bb3117e27cc2f184ad094a14bc80980a701a101563af892f172a41c44968b6b035e415c7f8826f0a22164446281dd1162001c1ab83cf24c639a40364043800a24bc5ca90571fe209bc2888591118a07744968b6b11622ec40038357150a010c4d781351cd201542ec876510ee0e5a019c06500ee0004006806501be002c3af892f1792001c07380330a6a2bb42da84371a0607843ba82970c750196031800d24f61d7c49c87dd125a2dac4978b95006617b40038051081e003408285910b2e0a6c2ca897d154a25bc0d786bf098e0f345fe881f0f3606c41154063801a49ec3af892f172a001c02cc05d0b0a103a021c00504de001c1ab8a7d150a228c28881351cd226bc0ac814f0bb214bc2bc83370ec900ce6d1803300a1010600085852085)) (q (ReplayFast.packedGroup 6 0x5c1ab83e91b12339c0ae8595000a096c01c401780020b64008400d8012000400380030026002c013800f00220a9c0b1834d001a088c1698137180a015c9c9400d8002001c004800b001e004c00b816300220a9c1f4818f003225144a3893f11d624644818b6b20be383c9128b2b001a1e6c0e584f904ba007200cc007001e000400480270026002c00b834d02c600441538d2922ee165c2ca800520d63be40a140178012001c00080030016003c009834d02c600441538e6107a60d746028567272500462fb80090002001c00580130006003c01382a7094209ec73083d312a625444aa8c0519362e5448c8f4f1b120e1c008818b00463b1c2cf89a50b86229c12a818f199e2d1491284f9091a1d949c8862d0f9603dc18e82271a0d004600480010016001c00780270026000c15383d31cc225445ca8d89070e3d3c4aa8919180a14740c78c4713de333a007c001000e087a001c00100160024003836880031dd4009800b004e001c250801104aa09ec1e9800104460b2c1be82c3211e08347c688851106220411b8c9b172a21b45b59029199231c46ad8bb3203203c41038129015a1cec05580490316107405780bc8003003c01e801100023c04001400f802a021c0084003802a000c00b800f007a00440df803700a6000407f93870056006400f8041018601bc61091a1097647a434d824f25f5006600a806701fe4e1c05b940709261982007c015007a00440078086802f0054008801b010d000e003801104a611d40c7854b0ab2062c001817280231dd400380270016004c0b186b104aa19fc25080110316063c18684750a22164482b8017128a24fc3ab86210c4600d45a288eb118e21ac2eb85d90d6a3b84297872900f6012405380c7098e21149b38b5b0f2e0db2008c00b0026001c250816304aa004411183c706fa0b2c1d240118026001c0058009002a11d409984a102c61ac412a846d002200640b98253065e05eca3080c111ce24fc3bf85850a6610dc05a863f005e078409540198026002c97e943c802b001c009816904aa084400a82cb04460b4c37a836b18a5005e003800b0026058c0c5830d0b2230ca00ac0070026002c0b486f500b6005c10f8625002a095200bc009000e091c0c7816b016600f400b818b0a96094c191800f806e003a00bc007003600e40b9855904a5005668d8051192a2e6a009c009000e0742004c0090052021c00580070026062c00b80190b220024014866d012e005411183c31eca00ec0164019800e00542f6801704460024014866d01a617dc23a89b9094200b40124017802a0024014866d00ea004c60b846d012e005c00c82d900aa052c326813d01de00ca00cc015005200243ba80188053002c003803105a6004c111818b005216440b1830d007e3d943bf8c050bae17644a288eb1936010c6a2821e8087001c0098009061a00c40b186510e3e19fc02582cb1b2a1d5c31b403f800e002c0188013044600a40b1802d0d4e0b2c01d85d70bb21dd4003800b0062088c009818b0052164400486510e3e128413d82b11746012c4a28c9b1b2900ee003800b0316164472b833c8063001c00580310026062c01485910a220c8c01b80150f6e06fc186803b017e14bc46389450f0e0dd4a488415059e00f497782f0807706fc01b91088063004c1918007005a002400a870b0d3a1dd4250803d0052004c0c5805300c603fc10382f10e2a19aca0391ef219614248d54025801620e48548e631e26060c0124029800e005c111816300260c3423a802d069a013c1754017802a005c0098322802f12c43db8037037e40f430a8509021201e41689490802b001c08580138026002433680750072001c005801504a6088c00980090cda01d40148d7512a2139434e80168053001c005801505a6088c0048013059600a401685f7094209ec125893f20c900a600480130eea00fa00ac009009a004e00580070062071c00a82d3005226e401d82230026058c3ba818f04ae087c016834d06f602444a88ef5026e2ff40d7875905ce1c0c2e780490a7e122c21c845d1a8a1fdc4774031806200a40048095018100ee2fb8012802b00c40048013005205ec01d814b002a028402180c1049a0312021c467261a1512018c02904e5004e003802902e6128412a801304460d0413d80070016088c1e3837d00123bd45ca886d20ca0ca45d183650d3a1c2c2c282370145004e00987b7005200c416c80a10012367c04c4031896212040f9853526661852009c00704aa094c250802902e6058c13d80130016009c19783d30ba227544a9895119362e5418a8c6f20ba14a47a8820901e6131c2e187eb104a37ba009c0070016009c014817304aa0cbc25083d304f6058c28e801308ea087c1a6818f080600c44a288eb193622346a28c6f0d9a108c07983448063002c19783d30a523d44018895311d6326c446905f1a8a31bc211837e8063009c04f40298016001c014816300ee01643ba8437128a087c016937c8053001c0148223094209ec165800b078e01740bb8ef48053022c0084013800e0e8a004c007004e002c02d8061005a004c0b4821f0c4a002412a802903161644288804506ae18bc0c782111712346c17282e711ea23ec4628b9511fe20ec3c386930d220984242848b137e00c43e1852f1082208c23d8b3100da08ba014c00b000e) (ReplayFast.packedGroup 3 0x10012001c009800f004e000c00582a7002200140c585110b22415c0108c05128a251c49f85d70bb20f64463891916d606443b2818f04aa3bc44328f9d098e0034315862d0f8e031c023400d8002002400380130016003c0018005054e00440c58591180a0f4c12a9057128e24647788903004217642eb840b0d260b9400e400580020024003800300260a9c12a80050446333409b4005801a25445ca8004801b002c00480010006004c0078007002a00341538011283e094c00d80170f3631fc1e085cf007214fc2a1846700fa02946e94005801200040018027001e002c0098007001a0a9c008941f04a6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2474028 : (runProg 6 (evenMask 217) (s2474028,get4 s2474028 0) p2474028).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1470 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1808 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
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
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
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
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h44 h52 h58 h59 h61 h63 h64 h84 h91 h100 h105 h107 h122 h125 h127
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2474028 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3413,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z894 u84 84),Z4002,(R Z894 u84 84),(R Z894 u84 84)⟩,Z1620,Z2464⟩,⟨⟨(R u71 Z303 71),Z3614,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1102 70),Z4094,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1852,Z2703⟩,⟨⟨(R u107 Z513 107),Z3805,(R u107 Z513 107),(R u107 Z513 107)⟩,Z1309,Z2028,(R u63 Z2820 63)⟩,⟨⟨(R u7 Z700 7),Z3921,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1487,(R u125 Z2316 125),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3483,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z952,Z4021,Z952,Z952⟩,(R u1 Z1647 1),(R u57 Z2496 57)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3654,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u71 Z1144 71),Z4114,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u6 Z1912 6),Z2755⟩,⟨⟨(R Z576 u108 108),Z3835,(R Z576 u108 108),(R Z576 u108 108)⟩,(R u27 Z1376 27),(R u44 Z2121 44),Z2862⟩,⟨⟨Z739,Z3940,Z739,Z739⟩,Z1512,Z2348,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3521,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1027 u5 5),(R Z4041 u84 84),(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1705,Z2579⟩,⟨⟨Z422,Z3706,Z422,Z422⟩,⟨Z1178,Z4141,Z1178,Z1178⟩,(R u70 Z1949 70),Z2777⟩,⟨⟨Z618,Z3874,Z618,Z618⟩,Z1392,(R (R u107 (R Z2218 u105 105) 107) u108 108),Z2899⟩,⟨⟨Z786,Z3962,Z786,Z786⟩,Z1534,Z2374,(R Z3315 u127 127)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3572,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u6 Z1065 6),Z4060,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1749,Z2627⟩,⟨⟨Z457,Z3758,Z457,Z457⟩,⟨(R u57 Z1226 57),Z4160,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u71 Z1988 71),Z2800⟩,⟨⟨(R u70 Z661 70),Z3901,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1436,Z2277,Z3096⟩,⟨⟨Z845,(R Z3982 u84 84),Z845,Z845⟩,(R (R Z1582 u91 91) u127 127),Z2412,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3422,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u27 Z900 27),Z4006,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1627,Z2471⟩,⟨⟨(R u71 Z311 71),Z3619,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u7 Z1113 7),Z4098,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1866,Z2710⟩,⟨⟨(R u44 Z531 44),Z3817,(R u44 Z531 44),(R u44 Z531 44)⟩,(R (R Z1319 u89 89) u122 122),Z2051,Z2829⟩,⟨⟨(R u7 Z706 7),Z3925,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1492,Z2331,(R u125 Z3186 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3495,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z963,Z4026,Z963,Z963⟩,(R u1 Z1658 1),(R u57 Z2503 57)⟩,⟨⟨(R u1 Z376 1),Z3663,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u71 Z1152 71),Z4118,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u6 Z1921 6),Z2759⟩,⟨⟨Z580,Z3841,Z580,Z580⟩,(R u27 Z1380 27),(R u44 Z2128 44),(R Z2882 u52 52)⟩,⟨⟨Z751,(R Z3945 u84 84),Z751,Z751⟩,Z1517,Z2357,Z3303⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3534,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1035,(R Z4045 u84 84),Z1035,Z1035⟩,Z1716,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z431,Z3712,Z431,Z431⟩,⟨Z1187,Z4145,Z1187,Z1187⟩,Z1958,Z2782⟩,⟨⟨Z633,Z3878,Z633,Z633⟩,Z1414,(R (R u107 (R Z2222 u105 105) 107) u123 123),Z2906⟩,⟨⟨(R u1 Z795 1),Z3968,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u27 Z1539 27),Z2379,Z3320⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3579,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u6 Z1073 6),Z4079,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u107 Z1789 107),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z466,Z3776,Z466,Z466⟩,(R u57 Z1234 57),(R u71 Z1997 71),Z2804⟩,⟨⟨(R u70 Z670 70),(R Z3905 u84 84),(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1452 u61 61),Z2283,(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨Z856,Z3988,Z856,Z856⟩,Z1587,(R u107 Z2421 107),Z3376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3441,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u27 Z907 27),Z4010,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1634,(R Z2482 u108 108)⟩,⟨⟨Z315,Z3633,Z315,Z315⟩,⟨(R u7 Z1122 7),(R Z4104 u100 100),(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1880,(R Z2721 u61 61)⟩,⟨⟨(R u44 Z540 44),Z3825,(R u44 Z540 44),(R u44 Z540 44)⟩,(R u27 Z1336 27),(R u57 Z2070 57),Z2838⟩,⟨⟨(R u71 Z721 71),Z3929,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1497,Z2335,(R u125 Z3193 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3508,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z975 u52 52),Z4030,(R Z975 u52 52),(R Z975 u52 52)⟩,(R u65 Z1673 65),Z2547⟩,⟨⟨(R u1 Z385 1),Z3680,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1158,Z4132,Z1158,Z1158⟩,Z1926,Z2764⟩,⟨⟨Z599,Z3860,Z599,Z599⟩,(R u27 Z1384 27),Z2161,Z2887⟩,⟨⟨Z761,Z3951,Z761,Z761⟩,Z1522,Z2361,Z3307⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3550,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1048,(R Z4051 u100 100),Z1048,Z1048⟩,Z1736,Z2594⟩,⟨⟨Z442,Z3737,Z442,Z442⟩,⟨Z1204,Z4150,Z1204,Z1204⟩,(R u7 Z1968 7),Z2786⟩,⟨⟨(R u6 Z642 6),Z3882,(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R Z1423 u84 84) u91 91),(R u44 Z2237 44),Z2910⟩,⟨⟨(R u1 Z806 1),Z3972,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u63 Z1544 63),(R u63 Z2385 63),Z3327⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3595,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1079,Z4084,Z1079,Z1079⟩,Z1803,Z2678⟩,⟨⟨Z474,Z3783,Z474,Z474⟩,Z1277,(R u71 Z2003 71),Z2809⟩,⟨⟨(R u70 Z677 70),Z3911,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u125 Z1474 125),Z2294,(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨Z866,(R Z3992 u100 100),Z866,Z866⟩,(R Z1609 u64 64),Z2437,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3456,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z937,Z4016,Z937,Z937⟩,Z1638,(R Z2486 u108 108)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3644,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u7 Z1129 7),(R Z4108 u100 100),(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1902 u69 69),(R Z2726 u61 61)⟩,⟨⟨Z559,Z3829,Z559,Z559⟩,(R (R u27 Z1346 27) u59 59),(R u57 Z2083 57),(R Z2856 u127 127)⟩,⟨⟨(R u71 Z729 71),Z3933,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1505,Z2341,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3514,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1013,(R (R Z4036 u84 84) u100 100),Z1013,Z1013⟩,Z1696,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u65 Z399 65),Z3696,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1170,Z4136,Z1170,Z1170⟩,(R u70 Z1941 70),Z2768⟩,⟨⟨Z609,Z3864,Z609,Z609⟩,Z1388,(R (R Z2168 u105 105) u122 122),Z2893⟩,⟨⟨Z777,(R Z3956 u100 100),Z777,Z777⟩,Z1528,Z2368,(R Z3311 u127 127)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3566,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z1056 u69 69),Z4056,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1744,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z450,Z3746,Z450,Z450⟩,⟨(R Z1215 u84 84),Z4155,(R Z1215 u84 84),(R Z1215 u84 84)⟩,(R u7 Z1976 7),Z2793⟩,⟨⟨(R u6 Z650 6),Z3886,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1430,(R u44 Z2241 44),(R u57 Z2928 57)⟩,⟨⟨(R u65 Z821 65),Z3976,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u63 (R u27 Z1552 27) 63),(R u63 Z2398 63),Z3335⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3601,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u70 Z1095 70),Z4088,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1812,(R (R Z2697 u84 84) u100 100)⟩,⟨⟨(R Z496 u43 43),Z3789,(R Z496 u43 43),(R Z496 u43 43)⟩,(R Z1294 u58 58),Z2017,(R u63 Z2814 63)⟩,⟨⟨(R u7 Z691 7),(R Z3915 u100 100),(R u7 Z691 7),(R u7 Z691 7)⟩,Z1483,(R Z2301 u61 61),(R (R u125 Z3155 125) u127 127)⟩,⟨⟨Z878,Z3998,Z878,Z878⟩,Z1614,(R u44 Z2446 44),Z3390⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3415,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z895 u84 84),Z4003,(R Z895 u84 84),(R Z895 u84 84)⟩,Z1621,Z2465⟩,⟨⟨(R u71 Z308 71),Z3615,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1103 70),Z4095,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1857,Z2704⟩,⟨⟨(R Z521 u91 91),Z3806,(R Z521 u91 91),(R Z521 u91 91)⟩,Z1312,Z2033,(R u63 Z2821 63)⟩,⟨⟨(R u7 Z701 7),Z3922,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1488,(R Z2324 u105 105),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨Z35,Z3488,Z35,Z35⟩,⟨Z953,Z4023,Z953,Z953⟩,(R u1 Z1649 1),(R u57 Z2497 57)⟩,⟨⟨Z368,Z3656,Z368,Z368⟩,⟨(R u71 Z1146 71),Z4115,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u6 Z1914 6),Z2756⟩,⟨⟨(R Z577 u108 108),Z3837,(R Z577 u108 108),(R Z577 u108 108)⟩,(R u27 Z1377 27),Z2122,Z2863⟩,⟨⟨Z742,Z3942,Z742,Z742⟩,Z1513,Z2351,(R u63 (R (R Z3237 u59 59) u61 61) 63)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3522,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1031,(R Z4042 u84 84),Z1031,Z1031⟩,Z1707,Z2580⟩,⟨⟨Z424,Z3707,Z424,Z424⟩,⟨Z1181,Z4142,Z1181,Z1181⟩,(R u70 Z1950 70),Z2779⟩,⟨⟨(R Z627 u69 69),Z3875,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1393,(R (R (R u107 (R Z2219 u105 105) 107) u108 108) u123 123),Z2901⟩,⟨⟨Z787,Z3963,Z787,Z787⟩,(R u27 Z1535 27),Z2376,Z3317⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3574,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u6 Z1067 6),Z4061,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1752,Z2630⟩,⟨⟨Z459,Z3762,Z459,Z459⟩,⟨(R u57 (R u27 Z1229 27) 57),Z4162,(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,(R u71 Z1991 71),Z2801⟩,⟨⟨(R u70 Z664 70),Z3902,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1445,Z2278,(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨Z847,Z3983,Z847,Z847⟩,(R (R Z1583 u91 91) u127 127),(R u107 Z2413 107),Z3372⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3424,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z902,Z4007,Z902,Z902⟩,Z1629,Z2475⟩,⟨⟨(R u71 Z312 71),Z3620,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u7 Z1116 7),Z4099,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1869,Z2712⟩,⟨⟨Z532,Z3820,Z532,Z532⟩,(R (R Z1320 u89 89) u122 122),(R Z2059 u100 100),Z2833⟩,⟨⟨(R u71 Z714 71),Z3926,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1493,Z2332,(R u125 Z3187 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3498,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z972,Z4027,Z972,Z972⟩,(R u1 Z1659 1),(R u57 Z2505 57)⟩,⟨⟨(R u1 Z377 1),Z3668,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u71 Z1153 71),Z4119,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u6 Z1923 6),Z2760⟩,⟨⟨Z587,Z3854,Z587,Z587⟩,(R u27 Z1381 27),(R u44 Z2130 44),(R Z2883 u64 64)⟩,⟨⟨Z755,(R Z3946 u84 84),Z755,Z755⟩,Z1518,Z2358,Z3304⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3545,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1037,(R Z4046 u84 84),Z1037,Z1037⟩,Z1724,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z433,Z3713,Z433,Z433⟩,⟨Z1189,Z4147,Z1189,Z1189⟩,(R u7 Z1962 7),Z2783⟩,⟨⟨(R u6 Z635 6),Z3879,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1417,(R u44 Z2234 44),Z2907⟩,⟨⟨(R u1 Z798 1),Z3969,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u27 Z1540 27),Z2380,Z3321⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3589,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u6 Z1074 6),Z4081,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R Z1795 u100 100),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z468,Z3778,Z468,Z468⟩,(R u57 Z1235 57),(R u71 Z1999 71),Z2806⟩,⟨⟨(R u70 Z673 70),(R Z3906 u84 84),(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1453 u61 61),Z2285,(R (R Z3104 u108 108) u122 122)⟩,⟨⟨Z858,Z3989,Z858,Z858⟩,Z1589,(R Z2432 u127 127),Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3443,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u27 Z913 27),Z4011,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1635,(R Z2483 u108 108)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3635,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u7 Z1124 7),(R Z4105 u100 100),(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1884,(R Z2722 u61 61)⟩,⟨⟨(R u44 Z543 44),Z3826,(R u44 Z543 44),(R u44 Z543 44)⟩,(R u27 Z1339 27),(R u57 Z2072 57),Z2839⟩,⟨⟨(R u71 Z723 71),Z3930,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1499,Z2336,(R u125 Z3194 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3509,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z976 u52 52),(R Z4032 u84 84),(R Z976 u52 52),(R Z976 u52 52)⟩,(R u65 Z1679 65),Z2548⟩,⟨⟨(R u1 Z386 1),Z3684,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1163,Z4133,Z1163,Z1163⟩,(R u70 Z1935 70),Z2765⟩,⟨⟨(R Z601 u5 5),Z3861,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u27 Z1385 27),(R (R (R Z2164 u105 105) u108 108) u122 122),Z2888⟩,⟨⟨Z771,Z3952,Z771,Z771⟩,Z1523,Z2362,Z3308⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3551,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z1051 u69 69),Z4052,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1741 u100 100),Z2607⟩,⟨⟨Z443,Z3739,Z443,Z443⟩,⟨(R Z1210 u84 84),Z4151,(R Z1210 u84 84),(R Z1210 u84 84)⟩,(R u7 Z1971 7),Z2790⟩,⟨⟨(R u6 Z644 6),Z3883,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R Z1425 u84 84) u91 91),(R u44 Z2238 44),Z2911⟩,⟨⟨(R u1 Z808 1),Z3973,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u63 (R u27 Z1547 27) 63),(R u63 Z2390 63),Z3328⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3596,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u70 Z1089 70),Z4085,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u44 Z1804 44),Z2684⟩,⟨⟨(R u27 Z477 27),Z3784,(R u27 Z477 27),(R u27 Z477 27)⟩,(R Z1291 u58 58),(R u71 Z2004 71),Z2810⟩,⟨⟨(R u70 Z679 70),Z3912,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1475 u89 89),(R Z2297 u61 61),(R u125 (R u121 Z3148 121) 125)⟩,⟨⟨Z868,Z3993,Z868,Z868⟩,(R Z1610 u64 64),Z2439,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3469,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z945 u84 84) u91 91),Z4018,(R (R Z945 u84 84) u91 91),(R (R Z945 u84 84) u91 91)⟩,Z1639,(R Z2487 u108 108)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3645,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u7 Z1130 7),(R Z4109 u100 100),(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1903 u69 69),(R Z2749 u113 113)⟩,⟨⟨Z565,Z3830,Z565,Z565⟩,(R (R u27 Z1347 27) u59 59),(R Z2086 u43 43),(R Z2857 u127 127)⟩,⟨⟨(R u71 Z730 71),Z3934,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1508,Z2343,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3515,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1019,(R Z4037 u84 84),Z1019,Z1019⟩,Z1699,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R u65 Z405 65),Z3697,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1172,Z4137,Z1172,Z1172⟩,(R u70 Z1944 70),Z2770⟩,⟨⟨Z610,Z3866,Z610,Z610⟩,Z1389,(R (R Z2169 u108 108) u122 122),Z2895⟩,⟨⟨Z778,Z3957,Z778,Z778⟩,Z1531,Z2369,(R Z3312 u127 127)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3568,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1057,Z4057,Z1057,Z1057⟩,(R Z1745 u100 100),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z451,Z3749,Z451,Z451⟩,⟨(R u57 (R u27 Z1220 27) 57),Z4156,(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,(R u7 Z1977 7),Z2794⟩,⟨⟨(R u6 Z651 6),Z3896,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1431,(R u44 Z2242 44),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u65 Z824 65),Z3979,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u63 (R u27 Z1553 27) 63),(R Z2404 u43 43),Z3337⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3602,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z1097 70),(R Z4090 u100 100),(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u44 Z1814 44),(R (R Z2698 u84 84) u100 100)⟩,⟨⟨Z501,Z3792,Z501,Z501⟩,(R Z1295 u58 58),Z2019,(R u63 Z2815 63)⟩,⟨⟨(R u7 Z694 7),(R Z3916 u100 100),(R u7 Z694 7),(R u7 Z694 7)⟩,Z1484,(R Z2302 u61 61),Z3158⟩,⟨⟨Z880,Z3999,Z880,Z880⟩,Z1617,(R u44 Z2448 44),Z3403⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3417,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z897 u84 84),Z4004,(R Z897 u84 84),(R Z897 u84 84)⟩,Z1624,Z2469⟩,⟨⟨(R u71 Z309 71),Z3616,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1105,Z4096,Z1105,Z1105⟩,Z1860,Z2706⟩,⟨⟨Z527,Z3808,Z527,Z527⟩,(R (R Z1317 u89 89) u122 122),Z2034,(R u63 Z2823 63)⟩,⟨⟨(R u7 Z703 7),Z3923,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1490,Z2329,(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3489,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z954,Z4024,Z954,Z954⟩,(R u1 Z1653 1),(R u57 Z2499 57)⟩,⟨⟨(R u1 Z370 1),Z3658,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u71 Z1148 71),Z4116,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u6 Z1915 6),Z2757⟩,⟨⟨(R Z578 u108 108),Z3839,(R Z578 u108 108),(R Z578 u108 108)⟩,(R u27 Z1378 27),Z2124,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z745,Z3943,Z745,Z745⟩,Z1514,Z2355,Z3301⟩⟩,⟨⟨⟨Z161,Z3524,Z161,Z161⟩,⟨Z1032,(R Z4043 u84 84),Z1032,Z1032⟩,Z1710,Z2583⟩,⟨⟨Z425,Z3708,Z425,Z425⟩,⟨Z1184,Z4143,Z1184,Z1184⟩,(R u70 Z1951 70),Z2780⟩,⟨⟨(R Z628 u69 69),Z3876,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1395,(R (R (R u107 (R Z2220 u105 105) 107) u108 108) u123 123),Z2902⟩,⟨⟨Z789,Z3965,Z789,Z789⟩,Z1537,Z2377,Z3318⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3575,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1069 6),Z4077,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1768 u43 43),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z460,Z3763,Z460,Z460⟩,⟨(R u57 (R u27 Z1231 27) 57),Z4163,(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,(R u71 Z1993 71),Z2802⟩,⟨⟨(R u70 Z667 70),Z3903,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1450 u61 61),Z2280,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z849,Z3984,Z849,Z849⟩,(R (R Z1585 u91 91) u127 127),(R u107 Z2415 107),Z3373⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3425,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u27 Z903 27),Z4008,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1632,Z2476⟩,⟨⟨(R u71 Z313 71),Z3625,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u7 Z1118 7),Z4100,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1874 u5 5),Z2713⟩,⟨⟨(R u44 Z534 44),Z3823,(R u44 Z534 44),(R u44 Z534 44)⟩,(R Z1321 u122 122),(R Z2060 u100 100),Z2835⟩,⟨⟨(R u71 Z717 71),Z3927,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1494,Z2333,(R u125 Z3188 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3500,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z973 u52 52),Z4028,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1661,(R u57 Z2506 57)⟩,⟨⟨(R u1 Z379 1),Z3670,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u71 Z1155 71),Z4120,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u6 Z1924 6),Z2761⟩,⟨⟨Z590,Z3858,Z590,Z590⟩,(R u27 Z1382 27),(R u44 Z2132 44),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z758,Z3947,Z758,Z758⟩,Z1519,Z2359,Z3305⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3546,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1041,Z4049,Z1041,Z1041⟩,Z1725,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z437,Z3733,Z437,Z437⟩,⟨Z1191,Z4148,Z1191,Z1191⟩,(R u7 Z1965 7),Z2784⟩,⟨⟨(R u6 Z638 6),Z3880,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1420,(R u44 Z2235 44),Z2908⟩,⟨⟨(R u1 Z802 1),Z3970,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u63 (R u27 Z1541 27) 63),Z2381,Z3323⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3591,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u6 Z1076 6),Z4082,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1800,Z2674⟩,⟨⟨Z469,Z3780,Z469,Z469⟩,Z1269,(R u71 Z2000 71),Z2807⟩,⟨⟨(R u70 Z674 70),Z3907,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1454 u61 61),Z2287,(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨Z860,Z3990,Z860,Z860⟩,Z1590,Z2435,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3445,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u27 Z916 27),Z4012,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1636,(R Z2484 u108 108)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3641,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u7 Z1126 7),(R Z4106 u100 100),(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1900 u69 69),(R Z2724 u61 61)⟩,⟨⟨Z554,Z3827,Z554,Z554⟩,(R (R u27 Z1344 27) u59 59),(R u57 Z2074 57),Z2844⟩,⟨⟨(R u71 Z726 71),Z3931,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1500,Z2337,(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3510,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z977 u52 52),(R Z4034 u84 84),(R Z977 u52 52),(R Z977 u52 52)⟩,(R (R Z1687 u105 105) u113 113),Z2560⟩,⟨⟨Z391,Z3689,Z391,Z391⟩,⟨Z1164,Z4134,Z1164,Z1164⟩,(R u70 Z1938 70),Z2766⟩,⟨⟨(R Z602 u5 5),Z3862,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1386,(R (R (R Z2166 u105 105) u108 108) u122 122),Z2889⟩,⟨⟨Z772,Z3953,Z772,Z772⟩,Z1525,Z2366,Z3309⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3563,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z1053 u69 69),Z4054,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z1742 u100 100),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z447,Z3741,Z447,Z447⟩,⟨(R Z1212 u84 84),Z4153,(R Z1212 u84 84),(R Z1212 u84 84)⟩,(R u7 Z1973 7),Z2791⟩,⟨⟨(R u6 Z647 6),Z3884,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R Z1426 u84 84) u91 91),(R u44 Z2239 44),(R u57 Z2926 57)⟩,⟨⟨(R u1 Z811 1),Z3974,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u63 Z1549 63),(R u63 Z2392 63),Z3331⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3598,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u70 Z1091 70),Z4086,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u44 Z1808 44),(R Z2694 u100 100)⟩,⟨⟨(R u27 Z480 27),Z3786,(R u27 Z480 27),(R u27 Z480 27)⟩,(R Z1292 u58 58),Z2005,(R u63 Z2811 63)⟩,⟨⟨Z686,Z3913,Z686,Z686⟩,Z1481,(R Z2299 u61 61),(R u125 (R u121 Z3149 121) 125)⟩,⟨⟨Z870,Z3994,Z870,Z870⟩,(R Z1612 u64 64),(R u44 Z2440 44),Z3386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3470,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z947 u84 84),Z4019,(R Z947 u84 84),(R Z947 u84 84)⟩,Z1640,(R u57 Z2490 57)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3651,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u71 Z1139 71),(R Z4110 u100 100),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1905,Z2753⟩,⟨⟨Z574,Z3832,Z574,Z574⟩,(R (R u27 Z1348 27) u59 59),Z2117,(R Z2858 u127 127)⟩,⟨⟨(R u71 Z732 71),Z3935,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1509,Z2345,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3517,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1022,(R Z4039 u84 84),Z1022,Z1022⟩,Z1701,(R Z2566 u58 58)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3701,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1174,Z4138,Z1174,Z1174⟩,(R u70 Z1946 70),Z2771⟩,⟨⟨Z612,Z3868,Z612,Z612⟩,Z1390,(R u107 Z2214 107),Z2896⟩,⟨⟨Z781,Z3958,Z781,Z781⟩,Z1532,Z2371,(R Z3313 u127 127)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3569,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u6 Z1060 6),Z4058,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1746,(R Z2620 u59 59)⟩,⟨⟨Z453,Z3756,Z453,Z453⟩,⟨(R u57 Z1223 57),Z4158,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u7 Z1978 7),Z2796⟩,⟨⟨(R u6 Z653 6),Z3897,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1433,(R u44 Z2243 44),Z3052⟩,⟨⟨(R u65 Z830 65),Z3980,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1562,(R u107 Z2409 107),Z3339⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3603,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1099 70),Z4091,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u44 Z1817 44),(R (R Z2699 u84 84) u100 100)⟩,⟨⟨(R u107 Z504 107),Z3801,(R u107 Z504 107),(R u107 Z504 107)⟩,Z1306,Z2023,(R u63 Z2817 63)⟩,⟨⟨(R u7 Z695 7),Z3917,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1485,(R u125 Z2305 125),Z3178⟩,⟨⟨Z889,Z4000,Z889,Z889⟩,Z1618,(R Z2459 u64 64),Z3408⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3418,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z898,Z4005,Z898,Z898⟩,Z1625,Z2470⟩,⟨⟨(R u71 Z310 71),Z3617,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1110,Z4097,Z1110,Z1110⟩,Z1864,Z2707⟩,⟨⟨Z528,Z3816,Z528,Z528⟩,(R (R Z1318 u89 89) u122 122),Z2045,(R u63 Z2824 63)⟩,⟨⟨(R u7 Z704 7),Z3924,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1491,Z2330,(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3491,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z956,Z4025,Z956,Z956⟩,(R u1 Z1655 1),(R u57 Z2502 57)⟩,⟨⟨(R u1 Z373 1),Z3661,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u71 Z1150 71),Z4117,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u6 Z1920 6),Z2758⟩,⟨⟨(R Z579 u108 108),Z3840,(R Z579 u108 108),(R Z579 u108 108)⟩,(R u27 Z1379 27),Z2126,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z749,Z3944,Z749,Z749⟩,Z1516,Z2356,Z3302⟩⟩,⟨⟨⟨Z163,Z3531,Z163,Z163⟩,⟨Z1034,(R Z4044 u84 84),Z1034,Z1034⟩,Z1715,Z2586⟩,⟨⟨Z428,Z3710,Z428,Z428⟩,⟨Z1186,Z4144,Z1186,Z1186⟩,Z1952,Z2781⟩,⟨⟨(R Z630 u69 69),Z3877,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1413,(R (R (R u107 Z2221 107) u108 108) u123 123),Z2904⟩,⟨⟨Z792,Z3967,Z792,Z792⟩,(R u63 Z1538 63),Z2378,Z3319⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3577,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u6 Z1071 6),(R Z4078 u100 100),(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u107 Z1786 107),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z463,Z3775,Z463,Z463⟩,⟨(R u57 (R u27 Z1232 27) 57),Z4165,(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,(R u71 Z1994 71),Z2803⟩,⟨⟨(R u70 Z668 70),Z3904,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1451 u61 61),Z2281,(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨Z854,Z3987,Z854,Z854⟩,(R (R Z1586 u91 91) u127 127),(R u107 Z2419 107),Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3427,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z905,Z4009,Z905,Z905⟩,Z1633,Z2477⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3629,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u7 Z1120 7),(R Z4102 u100 100),(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1875 u5 5),Z2719⟩,⟨⟨(R u44 Z537 44),Z3824,(R u44 Z537 44),(R u44 Z537 44)⟩,(R u27 Z1327 27),(R Z2063 u100 100),Z2836⟩,⟨⟨(R u71 Z720 71),Z3928,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1496,Z2334,(R u125 Z3192 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3505,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z974 u52 52),Z4029,(R Z974 u52 52),(R Z974 u52 52)⟩,(R u65 Z1670 65),Z2541⟩,⟨⟨(R u1 Z383 1),Z3671,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u71 Z1156 71),Z4121,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u6 Z1925 6),Z2762⟩,⟨⟨Z596,Z3859,Z596,Z596⟩,(R u27 Z1383 27),(R Z2142 u58 58),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z760,Z3948,Z760,Z760⟩,Z1520,Z2360,Z3306⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3547,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1043,Z4050,Z1043,Z1043⟩,Z1727,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z440,Z3735,Z440,Z440⟩,⟨Z1198,Z4149,Z1198,Z1198⟩,(R u7 Z1967 7),Z2785⟩,⟨⟨(R u6 Z641 6),Z3881,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R Z1422 u84 84) u91 91),(R u44 Z2236 44),Z2909⟩,⟨⟨(R u1 Z804 1),Z3971,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u63 Z1543 63),Z2382,Z3325⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3593,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u6 Z1077 6),Z4083,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u44 Z1801 44),Z2675⟩,⟨⟨Z472,Z3782,Z472,Z472⟩,Z1274,(R u71 Z2002 71),(R u63 Z2808 63)⟩,⟨⟨(R u70 Z676 70),Z3908,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u125 Z1470 125),Z2289,(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨Z863,(R Z3991 u100 100),Z863,Z863⟩,Z1598,(R u44 Z2436 44),Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3446,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z921,(R Z4015 u84 84),Z921,Z921⟩,Z1637,Z2485⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3642,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u7 Z1127 7),(R Z4107 u100 100),(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1901 u69 69),(R Z2725 u61 61)⟩,⟨⟨Z556,Z3828,Z556,Z556⟩,(R (R u27 Z1345 27) u59 59),(R u57 Z2081 57),Z2845⟩,⟨⟨(R u71 Z727 71),Z3932,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1502,Z2339,(R u63 Z3231 63)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3512,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1004,(R Z4035 u84 84),Z1004,Z1004⟩,Z1693,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R u65 Z396 65),Z3690,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1168,Z4135,Z1168,Z1168⟩,(R u70 Z1940 70),Z2767⟩,⟨⟨Z607,Z3863,Z607,Z607⟩,Z1387,(R (R (R Z2167 u105 105) u108 108) u122 122),Z2891⟩,⟨⟨Z775,(R Z3955 u100 100),Z775,Z775⟩,Z1526,Z2367,Z3310⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3564,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z1055 u69 69),Z4055,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R Z1743 u100 100),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z448,Z3743,Z448,Z448⟩,⟨(R Z1214 u84 84),Z4154,(R Z1214 u84 84),(R Z1214 u84 84)⟩,(R u7 Z1974 7),Z2792⟩,⟨⟨(R u6 Z648 6),Z3885,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1428,(R u44 Z2240 44),(R u57 Z2927 57)⟩,⟨⟨Z814,Z3975,Z814,Z814⟩,(R u63 Z1550 63),(R u63 Z2396 63),Z3333⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3599,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u70 Z1093 70),Z4087,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u44 Z1810 44),(R (R Z2696 u84 84) u100 100)⟩,⟨⟨(R u27 Z486 27),Z3787,(R u27 Z486 27),(R u27 Z486 27)⟩,(R Z1293 u58 58),Z2011,Z2812⟩,⟨⟨(R u7 Z688 7),Z3914,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1482,(R Z2300 u61 61),(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨Z876,Z3997,Z876,Z876⟩,(R Z1613 u64 64),(R u44 Z2442 44),Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3472,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z949 u84 84) u91 91),(R Z4020 u100 100),(R (R Z949 u84 84) u91 91),(R (R Z949 u84 84) u91 91)⟩,(R u1 Z1644 1),(R u57 Z2493 57)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3652,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z1142 71),(R Z4111 u100 100),(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u6 Z1909 6),Z2754⟩,⟨⟨(R Z575 u108 108),Z3833,(R Z575 u108 108),(R Z575 u108 108)⟩,Z1375,(R u44 Z2119 44),Z2859⟩,⟨⟨Z735,Z3936,Z735,Z735⟩,Z1510,Z2346,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3519,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1025 u5 5),(R Z4040 u84 84),(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1704,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z421,Z3703,Z421,Z421⟩,⟨Z1176,Z4140,Z1176,Z1176⟩,(R u70 Z1947 70),Z2776⟩,⟨⟨Z613,Z3873,Z613,Z613⟩,Z1391,(R (R (R u107 (R Z2217 u105 105) 107) u108 108) u123 123),Z2897⟩,⟨⟨Z784,Z3961,Z784,Z784⟩,Z1533,Z2372,(R Z3314 u127 127)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3570,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u6 Z1063 6),Z4059,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1747,Z2626⟩,⟨⟨Z454,Z3757,Z454,Z454⟩,⟨(R u57 Z1225 57),Z4159,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1979,Z2797⟩,⟨⟨Z656,Z3900,Z656,Z656⟩,Z1434,Z2276,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R (R Z840 u89 89) u113 113),(R Z3981 u84 84),(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1563,Z2410,Z3341⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3613,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1100 70),Z4093,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1822 u52 52),Z2700⟩,⟨⟨(R u107 Z507 107),Z3803,(R u107 Z507 107),(R u107 Z507 107)⟩,Z1307,Z2025,Z2819⟩,⟨⟨(R u7 Z697 7),Z3918,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1486,(R u125 Z2312 125),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z892 u84 84),Z4001,(R Z892 u84 84),(R Z892 u84 84)⟩,Z1619,Z2463,Z3412⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474028 ok2474028)
