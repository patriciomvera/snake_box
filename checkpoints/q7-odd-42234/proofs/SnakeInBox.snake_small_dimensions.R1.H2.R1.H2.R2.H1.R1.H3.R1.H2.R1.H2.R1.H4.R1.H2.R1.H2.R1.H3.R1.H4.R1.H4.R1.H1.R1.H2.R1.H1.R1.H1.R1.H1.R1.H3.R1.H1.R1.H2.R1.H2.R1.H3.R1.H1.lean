import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s2454613 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 141303956185305) (lf 155655) (lf 155655)) (node (lf 99517413499043) (lf 15301910628) (lf 99517413499043) (lf 99517413499043)) (lf 1441185969645944864) (lf 53332690001951)) (node (node (lf 1433759) (lf 3490067) (lf 1433759) (lf 1433759)) (node (lf 102816082665643) (lf 16643981329) (lf 102816082665643) (lf 102816082665643)) (lf 7896134315035445444742) (lf 130307497681093)) (node (node (lf 118208171532435) (lf 3457347) (lf 118208171532435) (lf 118208171532435)) (node (lf 11879702697) (lf 128657088397396) (lf 11879702697) (lf 11879702697)) (lf 14027432139) (lf 136904835899561)) (node (node (lf 4228128799) (lf 3391851) (lf 4228128799) (lf 4228128799)) (lf 105016045559979) (lf 12617996332616565440534) (lf 16040911023))) (node (node (node (lf 303109) (lf 210015244501054) (lf 303109) (lf 303109)) (node (lf 56628003282983) (lf 12080021511) (lf 56628003282983) (lf 56628003282983)) (lf 15235326147) (lf 140202699612319)) (node (node (lf 3422724115) (lf 3408159) (lf 3422724115) (lf 3422724115)) (node (lf 3020251173) (lf 139648178307096) (lf 3020251173) (lf 3020251173)) (lf 119310502125765) (lf 61029808365607)) (node (node (lf 119309428007063) (lf 3440975) (lf 119309428007063) (lf 119309428007063)) (node (lf 12550824099) (lf 15301640288) (lf 12550824099) (lf 12550824099)) (lf 100949364644900102929465414) (lf 131407546245323)) (node (node (lf 12819095703) (lf 3539315) (lf 12819095703) (lf 12819095703)) (lf 4094124085) (lf 1108007568553853078) (lf 16040927441))) (node (node (node (lf 40134926082057) (lf 17249067257) (lf 40134926082057) (lf 40134926082057)) (node (lf 57727112241189) (lf 15435874311) (lf 57727112241189) (lf 57727112241189)) (lf 125907571876035) (lf 6778806307)) (node (node (lf 46732801122323) (lf 3244331) (lf 46732801122323) (lf 46732801122323)) (node (lf 12684992677) (lf 117659824472116) (lf 12684992677) (lf 12684992677)) (lf 7969930299079227113608) (lf 9076870068535266394310)) (node (node (lf 10404368998033204142098) (lf 3473751) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 103915996995733) (lf 12396644407632502292496) (lf 59930565189709)) (node (node (lf 88521156264080) (lf 3539325) (lf 88521156264080) (lf 88521156264080)) (lf 103916332548268) (lf 1794139) (lf 1153052362330144944))) (node (node (node (lf 1417373) (lf 3178761) (lf 1417373) (lf 1417373)) (node (lf 128104447402121) (lf 13422362641) (lf 128104447402121) (lf 128104447402121)) (lf 47834058006599) (lf 8634112179769926238370)) (node (node (lf 117110136316053) (lf 3473719) (lf 117110136316053) (lf 117110136316053)) (node (lf 11879702695) (lf 136351925076026) (lf 11879702695) (lf 11879702695)) (lf 129207314784459) (lf 66527500509225)) (node (node (lf 237595) (lf 3260771) (lf 237595) (lf 237595)) (lf 1396149972701069334) (lf 5704933445) (lf 69826438324327)) (node (node (lf 12013887651) (lf 11275378728) (lf 12013887651) (lf 12013887651)) (lf 8523341883) (lf 745557) (lf 17114783975)))) (node (node (node (node (lf 548899) (lf 1153058410315186392) (lf 548899) (lf 548899)) (node (lf 125905692598437) (lf 15704563818) (lf 125905692598437) (lf 125905692598437)) (lf 175926021586976) (lf 69825364451415)) (node (node (lf 1187857) (lf 3277077) (lf 1187857) (lf 1187857)) (node (lf 129205167038635) (lf 92369177608216) (lf 129205167038635) (lf 129205167038635)) (lf 8486466157489704943750) (lf 130307766132901)) (node (node (lf 963857191810515078) (lf 3342661) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 434227) (lf 14362083414) (lf 434227) (lf 434227)) (lf 15906513101) (lf 15638012073)) (node (node (lf 6375596059) (lf 3309933) (lf 6375596059) (lf 6375596059)) (lf 103916399583387) (lf 12617996332616565440534) (lf 131407411994831))) (node (node (node (lf 1351813) (lf 141304358953151) (lf 1351813) (lf 1351813)) (node (lf 88859811084653856798556166) (lf 13422362631) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1017924579749298371) (lf 1004422578034032798)) (node (node (lf 5570224147) (lf 3178789) (lf 5570224147) (lf 5570224147)) (node (lf 4094042157) (lf 116559507521576) (lf 4094042157) (lf 4094042157)) (lf 114912455614601) (lf 108202919607636519910162470)) (node (node (lf 119309428007049) (lf 3162451) (lf 119309428007049) (lf 119309428007049)) (node (lf 33538661834789) (lf 17046683744) (lf 33538661834789) (lf 33538661834789)) (lf 16040730831) (lf 130307900137643)) (node (node (lf 1318945) (lf 3424633) (lf 1318945) (lf 1318945)) (lf 33539064504349) (lf 136903762043081) (lf 16040730801))) (node (node (node (lf 110512261243017) (lf 3195139) (lf 110512261243017) (lf 110512261243017)) (node (lf 10920688686960707141640) (lf 16643981319) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 117111747322053) (lf 7181459523)) (node (node (lf 46732801187861) (lf 3211569) (lf 46732801187861) (lf 46732801187861)) (node (lf 1433647) (lf 126455917625396) (lf 1433647) (lf 1433647)) (lf 8560262142083443753096) (lf 9076870068535266164902)) (node (node (lf 102814874558611) (lf 3178845) (lf 102814874558611) (lf 102814874558611)) (lf 103915996881045) (lf 941365585509941392) (lf 7315693645)) (node (node (lf 3422855203) (lf 3441023) (lf 3422855203) (lf 3422855203)) (lf 1564735) (lf 6107586587) (lf 1153051262549885104))) (node (node (node (lf 253969) (lf 3195149) (lf 253969) (lf 253969)) (node (lf 128105521225897) (lf 14362001425) (lf 128105521225897) (lf 128105521225897)) (lf 56630687883331) (lf 55531981545509)) (node (node (lf 7822230220957683957892) (lf 3391803) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12819226795) (lf 119860189937736) (lf 12819226795) (lf 12819226795)) (lf 129207314768067) (lf 128108608659657)) (node (node (lf 237589) (lf 3424613) (lf 237589) (lf 237589)) (lf 136901614182553) (lf 119311307415701) (lf 69826438324271)) (node (node (lf 29139809902627) (lf 12483338298) (lf 29139809902627) (lf 29139809902627)) (lf 8523341855) (lf 794709) (lf 2039929)))) (node (node (node (node (lf 1597575) (lf 9445854497302006923448) (lf 1597575) (lf 1597575)) (node (lf 8412490009117514285188) (lf 17046741118) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 5033730115) (lf 69825364418639)) (node (node (lf 663569) (lf 3424537) (lf 663569) (lf 663569)) (node (lf 129205167022243) (lf 116558433779736) (lf 129205167022243) (lf 129205167022243)) (lf 44535120437257) (lf 1062977070778040484)) (node (node (lf 1261025489527685140) (lf 3424585) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 483379) (lf 136353804124246) (lf 483379) (lf 483379)) (lf 5436465223) (lf 61030211084331)) (node (node (lf 86441664369572614550798358) (lf 3244399) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 102816351084699) (lf 119311441649815) (lf 140203773452495))) (node (node (node (lf 188423) (lf 140204310388927) (lf 188423) (lf 188423)) (node (lf 127005338427555) (lf 14362001415) (lf 127005338427555) (lf 127005338427555)) (lf 55531042021443) (lf 6510338129)) (node (node (lf 10403094675) (lf 3375401) (lf 10403094675) (lf 10403094675)) (node (lf 7315365933) (lf 125355600674856) (lf 7315365933) (lf 7315365933)) (lf 128107132035269) (lf 128108608643271)) (node (node (lf 7969822186296669536392) (lf 3375445) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1387141674136125460) (lf 139653278580836) (lf 1387141674136125460) (lf 1387141674136125460)) (lf 14966972615) (lf 129207851638955)) (node (node (lf 2214830105) (lf 3539321) (lf 2214830105) (lf 2214830105)) (lf 4094074909) (lf 119311307448473) (lf 17248919761))) (node (node (node (lf 237585) (lf 3326211) (lf 237585) (lf 237585)) (node (lf 10920940892388331913224) (lf 10200743953) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 7822338331541218279556) (lf 15772459235)) (node (node (lf 86321931657363) (lf 3391797) (lf 86321931657363) (lf 86321931657363)) (node (lf 7449485359) (lf 109963645616186) (lf 7449485359) (lf 7449485359)) (lf 58829979607107) (lf 57731273498697)) (node (node (lf 120407194820755) (lf 3162463) (lf 120407194820755) (lf 120407194820755)) (lf 846776247694688404) (lf 5704933395) (lf 15906726093)) (node (node (lf 6644129827) (lf 1105925) (lf 6644129827) (lf 6644129827)) (lf 8523341883) (lf 14899962058) (lf 203416228479026))) (node (node (node (lf 647199) (lf 3326221) (lf 647199) (lf 647199)) (node (lf 8560118005452542083208) (lf 786449) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 118210990497987) (lf 59930162274341)) (node (node (lf 47830836387863) (lf 3375425) (lf 47830836387863) (lf 47830836387863)) (node (lf 16040583343) (lf 128656283091016) (lf 16040583343) (lf 16040583343)) (lf 1679437) (lf 15638257833)) (node (node (lf 12684861595) (lf 3359079) (lf 12684861595) (lf 12684861595)) (lf 136351858360472) (lf 118761551593620) (lf 13503516619794991923246)) (node (node (lf 55528357437477) (lf 14228168788) (lf 55528357437477) (lf 55528357437477)) (lf 139650796044462) (lf 696397) (lf 25233924200)))) (node (node (node (node (lf 873787397950718084) (lf 2089087) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1368103) (lf 10200743943) (lf 1368103) (lf 1368103)) (lf 6644359235) (lf 122610245099727)) (node (node (lf 1712273) (lf 3162395) (lf 1712273) (lf 1712273)) (node (lf 1053944578930204834) (lf 125354526933016) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 12101532526851584983048) (lf 1892455)) (node (node (lf 101715094462613) (lf 3162443) (lf 101715094462613) (lf 101715094462613)) (node (lf 3959840787) (lf 126458467762266) (lf 3959840787) (lf 3959840787)) (lf 7449731147) (lf 13355938164705535475754)) (node (node (lf 14966595743) (lf 3359091) (lf 14966595743) (lf 14966595743)) (lf 855787295844155546) (lf 999917878962077846) (lf 17248936173))) (node (node (node (lf 1237127) (lf 1153061708850118846) (lf 1237127) (lf 1237127)) (node (lf 1035923583015338118) (lf 786439) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 97926090784102505085681668) (lf 1859683)) (node (node (lf 12013756563) (lf 3506473) (lf 12013756563) (lf 12013756563)) (node (lf 15906218155) (lf 139649252048936) (lf 15906218155) (lf 15906218155)) (lf 128106595131529) (lf 131407143526599)) (node (node (lf 50031738724379) (lf 3490133) (lf 50031738724379) (lf 50031738724379)) (node (lf 103916265447603) (lf 136355146301546) (lf 103916265447603) (lf 103916265447603)) (lf 1712209) (lf 1062978719843958954)) (node (node (lf 88521357631641) (lf 3391869) (lf 88521357631641) (lf 88521357631641)) (lf 4094074925) (lf 977398781112287384) (lf 17248886961))) (node (node (node (lf 9887797121271134814212) (lf 3482023) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 128104447402149) (lf 12080021521) (lf 128104447402149) (lf 128104447402149)) (lf 8412670172896167501956) (lf 15504007363)) (node (node (lf 117108525670547) (lf 3522869) (lf 117108525670547) (lf 117108525670547)) (node (lf 4228243495) (lf 12483035194) (lf 4228243495) (lf 4228243495)) (lf 120410416455883) (lf 57731273269289)) (node (node (lf 981871590655615122) (lf 3375457) (lf 981871590655615122) (lf 981871590655615122)) (lf 170428463464486) (lf 6107586627) (lf 15906676941)) (node (node (lf 15235063971) (lf 1187973) (lf 15235063971) (lf 15235063971)) (lf 8523341871) (lf 14698496154) (lf 16510632114))) (node (node (node (lf 1695889) (lf 3260687) (lf 1695889) (lf 1695889)) (node (lf 58827831894059) (lf 15435874321) (lf 58827831894059) (lf 58827831894059)) (lf 127008023060679) (lf 13134568224772871192612)) (node (node (lf 84023517438318590189256710) (lf 3506497) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3288703017) (lf 119860995244116) (lf 3288703017) (lf 3288703017)) (lf 7315497035) (lf 16712016101)) (node (node (lf 846764701413228692) (lf 3506535) (lf 846764701413228692) (lf 846764701413228692)) (lf 11584834534455804051482) (lf 52232641470487) (lf 16040943823)) (node (node (lf 88255274378863047984037892) (lf 14630821978) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 4228358193) (lf 53332690034775) (lf 141303956299961))))) (node (node (node (node (node (lf 548871) (lf 141303956185273) (lf 548871) (lf 548871)) (node (lf 125905692565667) (lf 15435874309) (lf 125905692565667) (lf 125905692565667)) (lf 175926021685296) (lf 69825498701903)) (node (node (lf 1695903) (lf 3178773) (lf 1695903) (lf 1695903)) (node (lf 129204361732267) (lf 16644186232) (lf 129204361732267) (lf 129204361732267)) (lf 8486430125394151096454) (lf 130307497681061)) (node (node (lf 711652314142883974) (lf 3490115) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 11879686313) (lf 136353669906516) (lf 11879686313) (lf 11879686313)) (lf 13758980293) (lf 128108474212521)) (node (node (lf 6375612447) (lf 3441003) (lf 6375612447) (lf 6375612447)) (lf 105016045559963) (lf 1540282755446358038) (lf 17114718415))) (node (node (node (lf 565253) (lf 1720444884026638398) (lf 565253) (lf 565253)) (node (lf 6912548903) (lf 12080701492) (lf 6912548903) (lf 6912548903)) (lf 13624729795) (lf 140202699579599)) (node (node (lf 5570207763) (lf 3490079) (lf 5570207763) (lf 5570207763)) (node (lf 4094009387) (lf 98967321215016) (lf 4094009387) (lf 4094009387)) (lf 128106595147973) (lf 61029808136231)) (node (node (lf 101715094446217) (lf 3178833) (lf 101715094446217) (lf 101715094446217)) (node (lf 12550824083) (lf 15435874400) (lf 12550824083) (lf 12550824083)) (lf 14027448523) (lf 131407546245291)) (node (node (lf 14966579351) (lf 3252619) (lf 14966579351) (lf 14966579351)) (lf 4094124077) (lf 119311441764553) (lf 16040927409))) (node (node (node (lf 79790579942186610048679940) (lf 17249059064) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 26940786663433) (lf 15436144742) (lf 26940786663433) (lf 26940786663433)) (lf 117111747289283) (lf 7181492323)) (node (node (lf 29139004497941) (lf 3260715) (lf 29139004497941) (lf 29139004497941)) (node (lf 15906218149) (lf 119858847760436) (lf 15906218149) (lf 15906218149)) (lf 8560226109437932765320) (lf 9076870068535266394278)) (node (node (lf 87421711769747) (lf 3490135) (lf 87421711769747) (lf 87421711769747)) (lf 99517816152213) (lf 14027448525) (lf 59930565189677)) (node (node (lf 1335331) (lf 3359103) (lf 1335331) (lf 1335331)) (lf 103916332548252) (lf 6376087627) (lf 1071986469257216176))) (node (node (node (lf 1679517) (lf 3211529) (lf 1679517) (lf 1679517)) (node (lf 101716705222821) (lf 13422960712) (lf 101716705222821) (lf 101716705222821)) (lf 56630151028807) (lf 1876069)) (node (node (lf 117110136348821) (lf 3506487) (lf 117110136348821) (lf 117110136348821)) (node (lf 12819243183) (lf 139650460008506) (lf 12819243183) (lf 12819243183)) (lf 120410416439491) (lf 13282196222757233557544)) (node (node (lf 4093911069) (lf 3342691) (lf 4093911069) (lf 4093911069)) (lf 101716973658265) (lf 5704933397) (lf 61030076833871)) (node (node (lf 15235113123) (lf 12080021509) (lf 15235113123) (lf 15235113123)) (lf 69823216705583) (lf 745549) (lf 17114783959)))) (node (node (node (node (lf 9518817198302440767492) (lf 1153058410315186360) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125906229469349) (lf 16643981317) (lf 125906229469349) (lf 125906229469349)) (lf 175925887369248) (lf 52232909938719)) (node (node (lf 139273) (lf 3227927) (lf 139273) (lf 139273)) (node (lf 102816082649251) (lf 98966247473176) (lf 102816082649251) (lf 102816082649251)) (lf 1646665) (lf 128108474179749)) (node (node (lf 1253401) (lf 3342663) (lf 1253401) (lf 1253401)) (node (lf 3959857203) (lf 125358687682646) (lf 3959857203) (lf 3959857203)) (lf 15906480325) (lf 136904835670185)) (node (node (lf 4228112407) (lf 3342701) (lf 4228112407) (lf 4228112407)) (lf 105015911276715) (lf 122610110881991) (lf 131407411994799))) (node (node (node (lf 1613957) (lf 141304358887647) (lf 1613957) (lf 1613957)) (node (lf 96218610196643) (lf 13422878792) (lf 96218610196643) (lf 96218610196643)) (lf 1613893) (lf 1144036915530088606)) (node (node (lf 5570256915) (lf 3227941) (lf 5570256915) (lf 5570256915)) (node (lf 7315267629) (lf 117659019165736) (lf 7315267629) (lf 7315267629)) (lf 128107668906183) (lf 13208337187768711561254)) (node (node (lf 6789122479188201341064) (lf 3195219) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 29140480991253) (lf 126459138850916) (lf 29140480991253) (lf 29140480991253)) (lf 13893198023) (lf 131407411962059)) (node (node (lf 2214846489) (lf 3449251) (lf 2214846489) (lf 2214846489)) (lf 4094124085) (lf 119311441666201) (lf 17248919785))) (node (node (node (lf 6198790635083801870468) (lf 3219847) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 10920940892388331929636) (lf 16644104312) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 125907840344261) (lf 7181459491)) (node (node (lf 83418980732527781374738436) (lf 3244337) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3288719403) (lf 128654940913716) (lf 3288719403) (lf 3288719403)) (lf 1663051) (lf 9076870067985174806694)) (node (node (lf 120407060603027) (lf 3195229) (lf 120407060603027) (lf 120407060603027)) (lf 846777897163571364) (lf 5839167571) (lf 7315693613)) (node (node (lf 6644080675) (lf 3473791) (lf 6644080675) (lf 6644080675)) (lf 516155) (lf 52232909905947) (lf 811091))) (node (node (node (lf 385041) (lf 3244301) (lf 385041) (lf 385041)) (node (lf 6789194545579406164104) (lf 14362484822) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 56630687948871) (lf 59930430971973)) (node (node (lf 1237015) (lf 3440955) (lf 1237015) (lf 1237015)) (node (lf 16040452267) (lf 13422559304) (lf 16040452267) (lf 16040452267)) (lf 981897982156300482) (lf 128108608659625)) (node (node (lf 499741) (lf 3457381) (lf 499741) (lf 499741)) (lf 101716906541208) (lf 14497259716) (lf 69826438291535)) (node (node (lf 55528088969251) (lf 13422362629) (lf 55528088969251) (lf 55528088969251)) (lf 140200551866543) (lf 6510256157) (lf 25233924200)))) (node (node (node (node (lf 1335443) (lf 1153058409375531192) (lf 1335443) (lf 1335443)) (node (lf 8412526037914533249156) (lf 1187847) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 5570601027) (lf 69825364418591)) (node (node (lf 1187977) (lf 3473689) (lf 1187977) (lf 1187977)) (node (lf 837765199746654370) (lf 117657945423896) (lf 837765199746654370) (lf 837765199746654370)) (lf 57729796874249) (lf 1044961022799544484)) (node (node (lf 1261021641035644936) (lf 3457353) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 417827) (lf 139652339056726) (lf 417827) (lf 417827)) (lf 7449747535) (lf 59930565173291)) (node (node (lf 10805829787) (lf 3285391) (lf 10805829787) (lf 10805829787)) (lf 7010609527555859234970) (lf 122609976533143) (lf 140203773452463))) (node (node (node (lf 319495) (lf 140204310257855) (lf 319495) (lf 319495)) (node (lf 783718705347707014) (lf 14362402902) (lf 783718705347707014) (lf 783718705347707014)) (lf 55530505183301) (lf 6510338081)) (node (node (lf 12013707411) (lf 3408169) (lf 12013707411) (lf 12013707411)) (node (lf 11879686315) (lf 126455112319016) (lf 11879686315) (lf 11879686315)) (lf 114912455598217) (lf 128108608643239)) (node (node (lf 7969822190145161576584) (lf 3391829) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1387137825643986964) (lf 128658296356966) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 16040714439) (lf 1071986469458690250)) (node (node (lf 6509830173) (lf 3187075) (lf 6509830173) (lf 6509830173)) (lf 499765) (lf 136903762026649) (lf 17248919729))) (node (node (node (lf 368657) (lf 3350935) (lf 368657) (lf 368657)) (node (lf 97318121824421) (lf 10201735192) (lf 97318121824421) (lf 97318121824421)) (lf 8412634141899923931268) (lf 15369789635)) (node (node (lf 99516071190675) (lf 3424565) (lf 99516071190675) (lf 99516071190675)) (node (lf 3154468903) (lf 116560715481146) (lf 3154468903) (lf 3154468903)) (lf 12175256455500821782594) (lf 57731273498665)) (node (node (lf 120409073901723) (lf 3244383) (lf 120409073901723) (lf 120409073901723)) (lf 846777897163456660) (lf 6107619411) (lf 15906726061)) (node (node (lf 11208532131) (lf 1089543) (lf 11208532131) (lf 11208532131)) (lf 516143) (lf 122060489179290) (lf 2023651))) (node (node (node (lf 9961593105864873607174) (lf 3162383) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8560118009301034123400) (lf 1187936) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 127007083520195) (lf 13134568226422340206660)) (node (node (lf 5838675991) (lf 3408193) (lf 5838675991) (lf 5838675991)) (node (lf 8781505959783715651750) (lf 136352864600136) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 5436448843) (lf 136904835915977)) (node (node (lf 10805813397) (lf 3408231) (lf 10805813397) (lf 10805813397)) (lf 1531963) (lf 14295793812) (lf 13503584176538449985582)) (node (node (lf 55528894308389) (lf 14362001413) (lf 55528894308389) (lf 55528894308389)) (lf 139650796044446) (lf 696349) (lf 25233924200)))) (node (node (node (node (lf 1089541) (lf 69826438225983) (lf 1089541) (lf 1089541)) (node (lf 2751782947) (lf 10201653272) (lf 2751782947) (lf 2751782947)) (lf 97322144410151951708749891) (lf 140202699612375)) (node (node (lf 1204243) (lf 3195163) (lf 1204243) (lf 1204243)) (node (lf 1053944579064422562) (lf 126454038577176) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 12101532530700077023240) (lf 61029942616135)) (node (node (lf 119307280507029) (lf 3195211) (lf 119307280507029) (lf 119307280507029)) (node (lf 12550840499) (lf 128657491050586) (lf 12550840499) (lf 12550840499)) (lf 6375989319) (lf 13355938164705535279146)) (node (node (lf 10671579287) (lf 3391859) (lf 10671579287) (lf 10671579287)) (lf 846779546229620890) (lf 1108007568621101206) (lf 16040960209))) (node (node (node (lf 1368199) (lf 1153061708849987774) (lf 1368199) (lf 1368199)) (node (lf 1384489) (lf 1106016) (lf 1384489) (lf 1384489)) (lf 97926681115943859833552900) (lf 6913040483)) (node (node (lf 801725406134829203) (lf 3522857) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 11879686309) (lf 102266661453876) (lf 11879686309) (lf 11879686309)) (lf 128107668971721) (lf 131407143526567)) (node (node (lf 50031738740763) (lf 3359063) (lf 50031738740763) (lf 50031738740763)) (node (lf 101716973740197) (lf 139653681234026) (lf 101716973740197) (lf 101716973740197)) (lf 53331750412361) (lf 1071985919098699946)) (node (node (lf 725166411895472272) (lf 3416479) (lf 725166411895472272) (lf 725166411895472272)) (lf 4094074909) (lf 1117012018962530456) (lf 15638077617))) (node (node (node (lf 1286289) (lf 3514795) (lf 1286289) (lf 1286289)) (node (lf 101716705222823) (lf 12080783412) (lf 101716705222823) (lf 101716705222823)) (lf 1630279) (lf 15504007331)) (node (node (lf 117110136283283) (lf 3359031) (lf 117110136283283) (lf 117110136283283)) (node (lf 7449468967) (lf 125356808634426) (lf 7449468967) (lf 7449468967)) (lf 129206509478091) (lf 66527500738633)) (node (node (lf 1286173) (lf 3440993) (lf 1286173) (lf 1286173)) (lf 170428463464470) (lf 6107586579) (lf 15906676909)) (node (node (lf 11476983971) (lf 10200743941) (lf 11476983971) (lf 11476983971)) (lf 8523341855) (lf 122060489179290) (lf 17114800375))) (node (node (node (lf 1302663) (lf 3293455) (lf 1302663) (lf 1302663)) (node (lf 58827831861283) (lf 15436226662) (lf 58827831861283) (lf 58827831861283)) (lf 127007486173379) (lf 13134568226422339960868)) (node (node (lf 87421443301523) (lf 3522881) (lf 87421443301523) (lf 87421443301523)) (node (lf 11215841098488869093392) (lf 14227865684) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 663629) (lf 15638241481)) (node (node (lf 1302559) (lf 3539303) (lf 1302559) (lf 1302559)) (lf 11584834534455803985946) (lf 47834326425623) (lf 16040943791)) (node (node (lf 95119098552483) (lf 786437) (lf 95119098552483) (lf 95119098552483)) (lf 4228358177) (lf 69825498701915) (lf 136905775456473))))) (node (node (node (node (node (lf 286739) (lf 141303956054201) (lf 286739) (lf 286739)) (node (lf 125906229436579) (lf 15436128358) (lf 125906229436579) (lf 125906229436579)) (lf 175926021685280) (lf 69825498701855)) (node (node (lf 1695919) (lf 3195157) (lf 1695919) (lf 1695919)) (node (lf 102815948431523) (lf 17046683665) (lf 102815948431523) (lf 102815948431523)) (lf 8486466154191170060422) (lf 125909316706469)) (node (node (lf 963853893275631750) (lf 3178821) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 797232803100295312) (lf 139652204838996) (lf 797232803100295312) (lf 797232803100295312)) (lf 15906480331) (lf 16712016073)) (node (node (lf 2080595991) (lf 3457387) (lf 2080595991) (lf 2080595991)) (lf 103916399648939) (lf 1540278906820018198) (lf 17114718383))) (node (node (node (lf 1122437) (lf 1720444884026638398) (lf 1122437) (lf 1122437)) (node (lf 6912532515) (lf 12482723847) (lf 6912532515) (lf 6912532515)) (lf 15235342531) (lf 140202699579551)) (node (node (lf 1812127763) (lf 3178785) (lf 1812127763) (lf 1812127763)) (node (lf 7315234859) (lf 102265856147496) (lf 7315234859) (lf 7315234859)) (lf 110514274869385) (lf 13208364209916567371846)) (node (node (lf 119307280490633) (lf 3211601) (lf 119307280490633) (lf 119307280490633)) (node (lf 837768498751226002) (lf 15704342624) (lf 837768498751226002) (lf 837768498751226002)) (lf 14027448519) (lf 130307900334283)) (node (node (lf 14966841503) (lf 3375481) (lf 14966841503) (lf 14966841503)) (lf 499771) (lf 136903762043093) (lf 17248936145))) (node (node (node (lf 79791760533807327459983364) (lf 3162371) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 57727649128485) (lf 15704342535) (lf 57727649128485) (lf 57727649128485)) (lf 125907840311491) (lf 6913024067)) (node (node (lf 46731190542357) (lf 3309867) (lf 46731190542357) (lf 46731190542357)) (node (lf 15906349229) (lf 12080382004) (lf 15906349229) (lf 15906349229)) (lf 8560262138234951729288) (lf 8781695141208057757862)) (node (node (lf 102815008792731) (lf 3539287) (lf 102815008792731) (lf 102815008792731)) (lf 103916265447589) (lf 14027448521) (lf 7315742797)) (node (node (lf 2617548835) (lf 3383707) (lf 2617548835) (lf 2617548835)) (lf 103916332482716) (lf 6376087579) (lf 1153052362329948336))) (node (node (node (lf 1679533) (lf 3227913) (lf 1679533) (lf 1679533)) (node (lf 128105521160357) (lf 14227767313) (lf 128105521160357) (lf 128105521160357)) (lf 56630687899719) (lf 57731139264549)) (node (node (lf 6641530511650192507012) (lf 3522871) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16040468655) (lf 116561655005256) (lf 16040468655) (lf 16040468655)) (lf 129206509461699) (lf 15638257893)) (node (node (lf 270365) (lf 3375461) (lf 270365) (lf 270365)) (lf 136901614280873) (lf 46734814781461) (lf 61030076833839)) (node (node (lf 8338730055520019054755) (lf 12080685108) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 69823216705567) (lf 745501) (lf 16577781975)))) (node (node (node (node (lf 1204359) (lf 1153058410315055288) (lf 1204359) (lf 1204359)) (node (lf 125906229502117) (lf 16644087928) (lf 125906229502117) (lf 125906229502117)) (lf 1597507) (lf 69825364451407)) (node (node (lf 270353) (lf 3375385) (lf 270353) (lf 270353)) (node (lf 129204361715875) (lf 102264782405656) (lf 129204361715875) (lf 129204361715875)) (lf 40136939708425) (lf 130307497435301)) (node (node (lf 18143619768341) (lf 3375433) (lf 18143619768341) (lf 18143619768341)) (node (lf 3557187619) (lf 126458199326806) (lf 3557187619) (lf 3557187619)) (lf 1062963875027697860) (lf 9150634525732254580904)) (node (node (lf 6375596055) (lf 3162479) (lf 6375596055) (lf 6375596055)) (lf 105015911276699) (lf 135804653084887) (lf 140203773485263))) (node (node (node (lf 1105927) (lf 141304358756543) (lf 1105927) (lf 1105927)) (node (lf 127004935774371) (lf 14227767303) (lf 127004935774371) (lf 127004935774371)) (lf 55530236715075) (lf 1144036915530023070)) (node (node (lf 82814444134824463330082835) (lf 3309861) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 4094009381) (lf 119858042454056) (lf 4094009381) (lf 4094009381)) (lf 119310502125705) (lf 13208364209916567142438)) (node (node (lf 7969714099905612644488) (lf 3227987) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 33538661720085) (lf 128658162139236) (lf 33538661720085) (lf 33538661720085)) (lf 14966972619) (lf 131407411962027)) (node (node (lf 53328528793625) (lf 3473785) (lf 53328528793625) (lf 53328528793625)) (lf 4094124077) (lf 136903762043033) (lf 15906709713))) (node (node (node (lf 7379382255801213173892) (lf 3227907) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 10920940888539839889416) (lf 17046683655) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 125908377215173) (lf 106993846205060452603936802)) (node (node (lf 83418980840616371454885892) (lf 3309873) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 3288719399) (lf 136351522422836) (lf 3288719399) (lf 3288719399)) (lf 58829979623499) (lf 1908841)) (node (node (lf 120409073885339) (lf 3277149) (lf 120409073885339) (lf 120409073885339)) (lf 846777897163571348) (lf 6107603027) (lf 13429720636300764741676)) (node (node (lf 2886000675) (lf 3506559) (lf 2886000675) (lf 2886000675)) (lf 4228341807) (lf 12765570287405265141786) (lf 811059))) (node (node (node (lf 647185) (lf 3260685) (lf 647185) (lf 647185)) (node (lf 8560118009301034123428) (lf 14630469649) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 98531217821735768159698950) (lf 59930430971941)) (node (node (lf 1677910035) (lf 3522875) (lf 1677910035) (lf 1677910035)) (node (lf 12819226791) (lf 125357748158536) (lf 12819226791) (lf 12819226791)) (lf 1053955576194228418) (lf 16712016103)) (node (node (lf 10805813403) (lf 3506533) (lf 10805813403) (lf 10805813403)) (lf 136351858458792) (lf 118761551593620) (lf 69826438291503)) (node (node (lf 55528894275619) (lf 13422862408) (lf 55528894275619) (lf 55528894275619)) (lf 140200551866527) (lf 794701) (lf 25233924200)))) (node (node (node (node (lf 1597587) (lf 892989) (lf 1597587) (lf 1597587)) (node (lf 8412526040113556504708) (lf 1105937) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 5033746499) (lf 105784551419033653416149022)) (node (node (lf 1319057) (lf 3490073) (lf 1319057) (lf 1319057)) (node (lf 1053937981860438178) (lf 119856968712216) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 12101532530700077023300) (lf 1062975421309026468)) (node (node (lf 1261025489527685128) (lf 3490121) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 417811) (lf 14630518874) (lf 417811) (lf 417811)) (lf 5302214727) (lf 61030076801067)) (node (node (lf 10805829783) (lf 3309935) (lf 10805829783) (lf 10805829783)) (lf 855787295844221098) (lf 135804653068439) (lf 9372022478413690945710))) (node (node (node (lf 581639) (lf 140203773386943) (lf 581639) (lf 581639)) (node (lf 1035920284480454790) (lf 14630469639) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 55531042054213) (lf 6510223393)) (node (node (lf 10403111059) (lf 3424553) (lf 10403111059) (lf 10403111059)) (node (lf 11611234469) (lf 128654135607336) (lf 11611234469) (lf 11611234469)) (lf 128107668906181) (lf 135805726957799)) (node (node (lf 7969822190145161560200) (lf 3424597) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 11363464594523139899412) (lf 136354877866086) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 16040845519) (lf 1071986469458690218)) (node (node (lf 6509830169) (lf 3219847) (lf 6509830169) (lf 6509830169)) (lf 499757) (lf 136903761928345) (lf 15906513073))) (node (node (node (lf 630801) (lf 3416479) (lf 630801) (lf 630801)) (node (lf 101716168335525) (lf 11274616849) (lf 101716168335525) (lf 101716168335525)) (lf 8412670170696942895236) (lf 15369789603)) (node (node (lf 117108257235091) (lf 3473717) (lf 117108257235091) (lf 117108257235091)) (node (lf 4228243499) (lf 117660227125306) (lf 4228243499) (lf 4228243499)) (lf 12175328513094859710530) (lf 66527500755017)) (node (node (lf 120409073868947) (lf 3318163) (lf 120409073868947) (lf 120409073868947)) (lf 3422871575) (lf 5839151171) (lf 130307900350669)) (node (node (lf 11476967587) (lf 1187845) (lf 11476967587) (lf 11476967587)) (lf 516127) (lf 14899962010) (lf 2023603))) (node (node (node (lf 1302673) (lf 3211535) (lf 1302673) (lf 1302673)) (node (lf 8560118009301034107016) (lf 15301640209) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 118211393167559) (lf 13134568226422340206628)) (node (node (lf 5838659603) (lf 3440961) (lf 5838659603) (lf 5838659603)) (node (lf 1450033) (lf 139651399532616) (lf 1450033) (lf 1450033)) (lf 5167996997) (lf 136904835915945)) (node (node (lf 12684894365) (lf 3424615) (lf 12684894365) (lf 12684894365)) (lf 94902964506261946789871642) (lf 118761551593620) (lf 16040943847)) (node (node (lf 55528894341157) (lf 14362386518) (lf 55528894341157) (lf 55528894341157)) (lf 1144019321196232862) (lf 12839366270349736509468) (lf 141303956300009)))) (node (node (node (node (lf 73733) (lf 210015244632158) (lf 73733) (lf 73733)) (node (lf 56627600613411) (lf 11274616839) (lf 56627600613411) (lf 56627600613411)) (lf 13356277955) (lf 122610245099679)) (node (node (lf 1543675923) (lf 3244315) (lf 1543675923) (lf 1543675923)) (node (lf 1417261) (lf 128653061865496) (lf 1417261) (lf 1417261)) (lf 12101532530700077006856) (lf 61029942616103)) (node (node (lf 101715094462601) (lf 3293515) (lf 101715094462601) (lf 101715094462601)) (node (lf 12148170915) (lf 136354072559706) (lf 12148170915) (lf 12148170915)) (lf 7449731143) (lf 13355929156955920744490)) (node (node (lf 12819095707) (lf 3424627) (lf 12819095707) (lf 12819095707)) (lf 855786745484361882) (lf 1108004270018969750) (lf 16040960177))) (node (node (node (lf 1630343) (lf 1153061708313116862) (lf 1630343) (lf 1630343)) (node (lf 26940786663461) (lf 15301640199) (lf 26940786663461) (lf 26940786663461)) (lf 112713432342723) (lf 7181475939)) (node (node (lf 1220629) (lf 3162411) (lf 1220629) (lf 1220629)) (node (lf 12685025453) (lf 109963242962996) (lf 12685025453) (lf 12685025453)) (lf 119311039013001) (lf 131407143297191)) (node (node (lf 50031738707987) (lf 3408215) (lf 50031738707987) (lf 50031738707987)) (node (lf 101716973740181) (lf 139654620758136) (lf 101716973740181) (lf 101716973740181)) (lf 53331750395977) (lf 1941613)) (node (node (lf 88521290514576) (lf 3441021) (lf 88521290514576) (lf 88521290514576)) (lf 103916399665325) (lf 1117012018962432152) (lf 17248690353))) (node (node (node (lf 1417361) (lf 3547567) (lf 1417361) (lf 1417361)) (node (lf 101716168335497) (lf 12482723857) (lf 101716168335497) (lf 101716168335497)) (lf 47833655337027) (lf 15772442819)) (node (node (lf 99516339658901) (lf 3408183) (lf 99516339658901) (lf 99516339658901)) (node (lf 7449600047) (lf 126456320278586) (lf 7449600047) (lf 7449600047)) (lf 120410282221763) (lf 66527500738601)) (node (node (lf 2214830107) (lf 3490145) (lf 2214830107) (lf 2214830107)) (lf 170427658059798) (lf 102157552558725185994768402) (lf 1067481769849749676)) (node (node (lf 12013854883) (lf 10201636888) (lf 12013854883) (lf 12013854883)) (lf 4228341807) (lf 6510305365) (lf 16712130791))) (node (node (node (lf 1433735) (lf 3326223) (lf 1433735) (lf 1433735)) (node (lf 10994520702001000833058) (lf 15704342545) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 127008023044291) (lf 130307766132963)) (node (node (lf 118207768879251) (lf 3547567) (lf 118207768879251) (lf 118207768879251)) (node (lf 97318524526761) (lf 125358553464916) (lf 97318524526761) (lf 97318524526761)) (lf 630853) (lf 15638241449)) (node (node (lf 2214846491) (lf 3211625) (lf 2214846491) (lf 2214846491)) (lf 11584825526706189451290) (lf 52232641372183) (lf 17114718439)) (node (node (lf 99517145063587) (lf 1089632) (lf 99517145063587) (lf 99517145063587)) (lf 4228259873) (lf 53332690001999) (lf 136905775456441))))) (node (node (node (node (node (lf 548883) (lf 136904835801273) (lf 548883) (lf 548883)) (node (lf 99517413531813) (lf 15704342533) (lf 99517413531813) (lf 99517413531813)) (lf 1441185969645944864) (lf 52232909938767)) (node (node (lf 927837191354318982) (lf 3227925) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129204227498147) (lf 17046839422) (lf 129204227498147) (lf 129204227498147)) (lf 8486466157489772093574) (lf 130307766132933)) (node (node (lf 963857191877664902) (lf 3227973) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 1466419) (lf 119861129461846) (lf 1466419) (lf 1466419)) (lf 14027432133) (lf 16712016041)) (node (node (lf 4228112411) (lf 3195245) (lf 4228112411) (lf 4228112411)) (lf 103916399648923) (lf 1540282755446259734) (lf 140203773485287))) (node (node (node (lf 1220741) (lf 141304358953183) (lf 1220741) (lf 1220741)) (node (lf 6912598055) (lf 12483354682) (lf 6912598055) (lf 6912598055)) (lf 15235375299) (lf 1144036915530088654)) (node (node (lf 3422740499) (lf 3277089) (lf 3422740499) (lf 3422740499)) (node (lf 3288703013) (lf 109962437656616) (lf 3288703013) (lf 3288703013)) (lf 119311039013063) (lf 13208364209916567371814)) (node (node (lf 119309428007061) (lf 3342673) (lf 119309428007061) (lf 119309428007061)) (node (lf 1482805) (lf 16643981408) (lf 1482805) (lf 1482805)) (lf 14966989007) (lf 130307900334251)) (node (node (lf 8191210140627843104918) (lf 3408249) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 33539064504365) (lf 119311441764505) (lf 17248936113))) (node (node (node (lf 79791760605864921497911300) (lf 3187075) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 57727649128457) (lf 15704580202) (lf 57727649128457) (lf 57727649128457)) (lf 125908377182403) (lf 6913024035)) (node (node (lf 46732801155093) (lf 3178801) (lf 46732801155093) (lf 46732801155093)) (node (lf 8707709976289488486564) (lf 125356405981236) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 8560262142083443769480) (lf 9076843046387410583718)) (node (node (lf 120407194837147) (lf 3391835) (lf 120407194837147) (lf 120407194837147)) (lf 103916265447573) (lf 14027432137) (lf 7315742765)) (node (node (lf 2885984291) (lf 3408255) (lf 2885984291) (lf 2885984291)) (lf 103915929829532) (lf 6107586635) (lf 1153052362061512880))) (node (node (node (lf 918828892453732484) (lf 3178765) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128104447385737) (lf 14228267092) (lf 128104447385737) (lf 128104447385737)) (lf 56630151012419) (lf 59930162520101)) (node (node (lf 7822122132367603810436) (lf 3359035) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11745452199) (lf 117661166649416) (lf 11745452199) (lf 11745452199)) (lf 129207314800843) (lf 136904835916005)) (node (node (lf 4093878293) (lf 3391845) (lf 4093878293) (lf 4093878293)) (lf 136901614280857) (lf 1531270608053633044) (lf 69826438324303)) (node (node (lf 1351717) (lf 12482723845) (lf 1351717) (lf 1351717)) (lf 8523341871) (lf 6510256205) (lf 1144050661371723990)))) (node (node (node (node (lf 1335431) (lf 1121531562716496056) (lf 1335431) (lf 1335431)) (node (lf 6641602578041397330052) (lf 17046683653) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 4765294659) (lf 69825364451359)) (node (node (lf 401425) (lf 3408153) (lf 401425) (lf 401425)) (node (lf 129205167055019) (lf 109961363914776) (lf 129205167055019) (lf 129205167055019)) (lf 57729796874309) (lf 1062977070778040516)) (node (node (lf 10330320810210796666888) (lf 3408201) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 3557187603) (lf 128657222615126) (lf 3557187603) (lf 3557187603)) (lf 1695823) (lf 1925227)) (node (node (lf 6375858207) (lf 3211631) (lf 6375858207) (lf 6375858207)) (lf 105015911211163) (lf 122610110881943) (lf 140203773485231))) (node (node (node (lf 73735) (lf 140204310388959) (lf 73735) (lf 73735)) (node (lf 127005338443943) (lf 14228185172) (lf 127005338443943) (lf 127005338443943)) (lf 55530505150531) (lf 1144036915261587614)) (node (node (lf 10134659219) (lf 3162407) (lf 10134659219) (lf 10134659219)) (node (lf 7315234853) (lf 11275075624) (lf 7315234853) (lf 7315234853)) (lf 119311039013061) (lf 13208364209366475784230)) (node (node (lf 7969822190145161576596) (lf 3277139) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1387141674136125476) (lf 136354743648356) (lf 1387141674136125476) (lf 1387141674136125476)) (lf 16040714443) (lf 131407411765419)) (node (node (lf 6509830175) (lf 3506553) (lf 6509830175) (lf 6509830175)) (lf 4094074925) (lf 136903762026697) (lf 15906709681))) (node (node (node (lf 7379454313395251101828) (lf 3260675) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 10920940892388331929608) (lf 17046757502) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 125908377247941) (lf 15504023779)) (node (node (lf 83418980840616371656237060) (lf 3375413) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 4228259887) (lf 139650057355316) (lf 4228259887) (lf 4228259887)) (lf 58829979639883) (lf 66527500755045)) (node (node (lf 102815008776339) (lf 3342685) (lf 102815008776339) (lf 102815008776339)) (lf 828761849185206420) (lf 5704933443) (lf 15906726117)) (node (node (lf 3422871587) (lf 3539327) (lf 3422871587) (lf 3422871587)) (lf 4228341791) (lf 122610245001371) (lf 679987))) (node (node (node (lf 385055) (lf 3293453) (lf 385055) (lf 385055)) (node (lf 8560081976655523119240) (lf 14630920282) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 113812943986883) (lf 57731139018789)) (node (node (lf 2080579607) (lf 3350935) (lf 2080579607) (lf 2080579607)) (node (lf 16040452263) (lf 126457259802696) (lf 16040452263) (lf 16040452263)) (lf 1053962173398221003) (lf 15638257865)) (node (node (lf 10537361557) (lf 3539301) (lf 10537361557) (lf 10537361557)) (lf 136351858458776) (lf 14497259668) (lf 13503584176538450182190)) (node (node (lf 29140078370853) (lf 14227767301) (lf 29140078370853) (lf 29140078370853)) (lf 105015844126878) (lf 794653) (lf 3080313)))) (node (node (node (node (lf 1597603) (lf 25502253116) (lf 1597603) (lf 1597603)) (node (lf 8412526040113757855876) (lf 1187975) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 5570617411) (lf 105785658228184424664121374)) (node (node (lf 1450129) (lf 3522841) (lf 1450129) (lf 1450129)) (node (lf 1053944579064430763) (lf 10201333784) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 12101424440460528091144) (lf 1062977070777794724)) (node (node (lf 1261025489527668744) (lf 3539273) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 3959840803) (lf 125358956118106) (lf 3959840803) (lf 3959840803)) (lf 6375989323) (lf 13355938164705535475786)) (node (node (lf 12819112095) (lf 3482023) (lf 12819112095) (lf 12819112095)) (lf 855787295844221082) (lf 1108007568621101254) (lf 16040960233))) (node (node (node (lf 1122439) (lf 1153061708850118878) (lf 1122439) (lf 1122439)) (node (lf 1035923583082487942) (lf 14630838362) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 55531042086981) (lf 1585320401457250336)) (node (node (lf 12013723795) (lf 3457321) (lf 12013723795) (lf 12013723795)) (node (lf 12684992683) (lf 136350717116456) (lf 12684992683) (lf 12684992683)) (lf 119310502109321) (lf 128108608413863)) (node (node (lf 1269787) (lf 3473749) (lf 1269787) (lf 1269787)) (node (lf 1387141674136010772) (lf 139653412798566) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 8781650092566125297862) (lf 1071986469458493610)) (node (node (lf 87046200935750735069642768) (lf 3375485) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 499741) (lf 1117012018962530504) (lf 17248886993))) (node (node (node (lf 368669) (lf 3449251) (lf 368669) (lf 368669)) (node (lf 92919941079177) (lf 11275477032) (lf 92919941079177) (lf 92919941079177)) (lf 8412670172895966150788) (lf 15772475619)) (node (node (lf 99516339626131) (lf 3506485) (lf 99516339626131) (lf 99516339626131)) (node (lf 7449468971) (lf 119859250413626) (lf 7449468971) (lf 7449468971)) (lf 12175328519692063703115) (lf 66527500754985)) (node (node (lf 837756402579759250) (lf 3342687) (lf 837756402579759250) (lf 837756402579759250)) (lf 4228177943) (lf 5839151123) (lf 130307900350637)) (node (node (lf 12013838499) (lf 1089553) (lf 12013838499) (lf 12013838499)) (lf 1040447) (lf 122060489179290) (lf 1859763))) (node (node (node (lf 1433745) (lf 3244303) (lf 1433745) (lf 1433745)) (node (lf 1400875) (lf 15302008932) (lf 1400875) (lf 1400875)) (lf 127007486189767) (lf 13134550210374361710628)) (node (node (lf 5838725143) (lf 3473729) (lf 5838725143) (lf 5838725143)) (node (lf 3288719401) (lf 117661971955796) (lf 3288719401) (lf 3288719401)) (lf 630859) (lf 128108608430249)) (node (node (lf 12684861589) (lf 3457383) (lf 12684861589) (lf 12684861589)) (lf 11584834534455804051498) (lf 1761367) (lf 17114718443)) (node (node (lf 88253503491431971867082756) (lf 14630469637) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 139650795946142) (lf 1826911) (lf 141303956299993)))) (node (node (node (node (lf 172037) (lf 210015244632126) (lf 172037) (lf 172037)) (node (lf 3154452519) (lf 11275395112) (lf 3154452519) (lf 3154452519)) (lf 13624713411) (lf 140202699612367)) (node (node (lf 1812111379) (lf 3277083) (lf 1812111379) (lf 1812111379)) (node (lf 3288703019) (lf 136349643374616) (lf 3288703019) (lf 3288703019)) (lf 114912455614661) (lf 57731273252903)) (node (node (lf 119307280507017) (lf 3342667) (lf 119307280507017) (lf 119307280507017)) (node (lf 12148170899) (lf 139652607492186) (lf 12148170899) (lf 12148170899)) (lf 7449862223) (lf 13355938164155175485482)) (node (node (lf 14966579355) (lf 3473779) (lf 14966579355) (lf 14966579355)) (lf 1548349) (lf 9076798002144061472918) (lf 17248936169))) (node (node (node (lf 1122313) (lf 1148553160883421374) (lf 1122313) (lf 1122313)) (node (lf 22542605918217) (lf 15301927012) (lf 22542605918217) (lf 22542605918217)) (lf 117111478853827) (lf 6778806339)) (node (node (lf 29138736029715) (lf 3195179) (lf 29138736029715) (lf 29138736029715)) (node (lf 15906250925) (lf 116560312827956) (lf 15906250925) (lf 15906250925)) (lf 8560262142083443769540) (lf 135805189808295)) (node (node (lf 10404224882845128286226) (lf 3424599) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 103915996995749) (lf 12396576851988690042896) (lf 7315742821)) (node (node (lf 88521290481808) (lf 3473789) (lf 88521290481808) (lf 88521290481808)) (lf 103916399665309) (lf 1117012018828214424) (lf 1153052362330144976))) (node (node (node (lf 1679505) (lf 3383707) (lf 1679505) (lf 1679505)) (node (lf 128105521160359) (lf 12483436602) (lf 128105521160359) (lf 128105521160359)) (lf 56629748359235) (lf 15772442787)) (node (node (lf 117108525703317) (lf 3424567) (lf 117108525703317) (lf 117108525703317)) (node (lf 11879702699) (lf 128655343566906) (lf 11879702699) (lf 11879702699)) (lf 129206375243971) (lf 57731139051561)) (node (node (lf 1946378261) (lf 3514795) (lf 1946378261) (lf 1946378261)) (lf 170428463366166) (lf 1744981) (lf 1957999)) (node (node (lf 15235080355) (lf 11274616837) (lf 15235080355) (lf 15235080355)) (lf 4228341791) (lf 794715) (lf 16712130775))) (node (node (node (lf 1695879) (lf 3424531) (lf 1695879) (lf 1695879)) (node (lf 10994736874783114616866) (lf 15704662122) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 127008023109831) (lf 128108474425541)) (node (node (lf 118208171548823) (lf 3359043) (lf 118208171548823) (lf 118208171548823)) (node (lf 11879702701) (lf 126458065109076) (lf 11879702701) (lf 11879702701)) (lf 893005) (lf 136904835899593)) (node (node (lf 2214846487) (lf 3359083) (lf 2214846487) (lf 2214846487)) (lf 11584834533905444192282) (lf 1540282755446358086) (lf 16040911055)) (node (node (lf 125905424130211) (lf 15301640197) (lf 125905424130211) (lf 125905424130211)) (lf 4094042145) (lf 69825498701911) (lf 136905775325369))))))
set_option maxRecDepth 524288 in
private def p2454613 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x341c5bd8a0f0fb624de40685b313de31ec49b8d0190b225ac6804d079016204c3ed8a0f07ae341a684cc8f17ee2dee63e89db07ae341c6828b7a9a0f16cc5bdc9ef13f631ec5bd8cbe9907320c1264d0581c215ba647c9f30fbe31f44ed83670b5a323c4074d0397a22592680c6cd0dda1be466bcd011405323e38389df0d9a008400e8c8f0dda1be41268a0319ae27fa680cccb13fd33fe3e98cfd84161bf43484cfb88ca1a9267cc6510fb133de06d8155017533d65058cf38042007c622c309188933c610586fd19df19443a7869097fb1b5c3708bfc99db0e941bc4951936625425fecbfd1405314e1118c5299d7008400e8c53049a280c370847913d531f663e8a0b003e00743f789af10b62254614487d92ae214e039885310f931f60798c7c99cf0eac1bc4cd98fae1cd2648c1b5022d31f64f98c7d13f616946734c7d81d627cc66c801f003a31f442c8893185131f63ef88090d9a167422d8023003a22dc489849913d6324463e4ce9883a120a66cc9f30fbe03ac66c8a0f13f633945e58ce78bd227ba672c61b0bbe27da66cc3d719b1338e3b5881c99c30c241994cd997ee336466fc9ef0bd227ea66ec5f70c6d336e2fb882099b327cc3ef80eb003e00745e585f71042270c42f888d185330a408b4cd7997a332a66ac1550739334e3ac80669177217445d4cd18e9e1f0a45ac9ab1169333e60f8964999b1c1c4074ccb804600846064cc9889a1a3a663cb4911a5331631d86a4998718ec3554cc198f627ba65fc5ff104132f665588b299771e4441b4cb988f21b0265bc89510b626bc3f74cb585da021a659c85712b52dee5bd89c2996332bc4794c7d80420074366870b18f932be4dd88d0995b1b543f84c918fbe16a46488808995726ec4b34ca996c222c2653c9af194b257c44a4ca38fbe2f2a650cc930fd9327e3828808993b1d843574c9b889215aa64cc8db138a23c2648cbd91921325e42b89a8913326cc44c4c95873e1012649c9a9135623d2647c6ed0e0e323c5014c9194061c2c647c22313bd32363858c2c991706941fb4c899042147c40f4c8786360e5a642c073028221d444dc9b51135320e11186ed140532062bf851d103931fe42f89c3104131f612689de98f7008c00f8c7698f31be44044c778a96159a63ac859116d31ce30c8c7189ce176a637c4430ad531b63be883898d7269c634c9bb1371319e60f88ce98cb16944074c638b4a20325f4c023003e2fa2630c6ed1011317e2d4880898bb008400f830906660d6462dcb61119d31663838c2c98af17ec4104c558bee166a629c6d718a3008400e8c4f97c60932605cc0b116d313630e85a09897301446d4c498ebe1b0a623c9c3103d31161998c43987a2342620c33311b3217446c4c3f926630f642a8c3b934e1fba61cc85b127130de22d859c986b159c4b58997126d30ce49c8c3192be235a617c9bb126530b61b2880e98572e2446a4c29836a27ea613c3a506ed30765ed89eb183a008c00e86c708b630965f284989847207c610c9a5183f27144e14c1d8c72193c60b89fe98371a9460ccbd11349305e0118021182b19dc609cba70fe1304630d85a0981f118c3524c0d8c7619da605c9971359302640f8c079386301642f8c03934a1fba5f8c6d717e2280a600c37711cf217c4734bff8042007c1994bfd93d62fee23c8be697c72f8c45b4bf9889a13225efc6e71011245642d891497b71f940118021003e2f6c23c89a717ce21544f7893312ce159c3e5867717bd2fde4208a0e97eb11ac2bf851f0d492fce49f89ab13912fc636687e50dba1b844ff89eb0c9e2fbe23c86c697b72f645ed4bed8c861f425f5c4650931181e2a9860708d615fa5f4c54d0acd2f9e2d1859c97cb244c5f1c859135a1fc25f0c85f134a1fc25efc9ff0c9e1ba43634bdd8fe22e965d288d097b71fcc5054bd98fca11e42d4859c97af227c461c99311852f5618583ab065d2f4e184822306661aac4678bd1938a25c25e7c4350ced2f3631d8674979716942cd410d8612270c4e4885f10ae233c47888df06621014086835a979324644d98904978f1a4c348850b0eb6019a5e2c6930d22142c2284bb18a662ec25e1c7930a66021a5e0c2910e752efe11686f50d8d2ef63ba873a97771f743ec4bb98c7a1cfc38b4bb78c7a1cfc5ab8717176b26dc5d9c9c512fd2ec61788086975f1f6c4208836975b196c00c4bab870e17525d4c783106d2e9e4b38ba59376269a5d1c0f701ea2e625d0ca97018e2b125cfc3590d4e2e764708b9b932e25da5ccc225044e2d365a6800a972f0cbc5cac1e70d292e4e3f183ed0c4a20fa5c8c0bd06652e3e1cb8b8d834a17525c5c1550ba92e2642c896a970f03cc1ad4b8584460d625c1ca970b6a2baa5c0c3970faa20e25bfc85511a20cc25bec7e10cae1f625bdc85f12612da600581f516d12de639a873b058a14140334b778eee1cd25bac87516e701645b8c84b10d12dbe422800a96db1974274873896d7002c5b4c05916cf21144d9886696cb0d645b1c9a516c3271446d4b5f90e626cc4914b5d89ce2d6e30f85d096b30f8440f4b578766205a5aac4790b2d2d4e21a8aea96a311bc5a7c4e308512d360398849136a21d25a5c87500e52d2642b89bc968f26644e289a4968b108420f8732968708b43634b4181c215c259fc027016205bc0ab807500cd) (ReplayFast.packedGroup 6 0x34d606383309a67130c5314d3180e61dc443d895513292d9e5b3800a9a5f30ac33a4919936624621e1c41f0a06115a1e0c3c300c20f0268ec0b70205345628485070d1d34363c08ceb84621b0a672c47f1a39337e3f28c83802e11f436086c70f0208ca63ec7810f8d31763be8a7a98a7017402f80990eba1f2261fcaf50dbe2cc260bc64f0d252fc6020811697d72c4c2d28b0497d32fa457786df15652fa636886d3154d2f6e2cd84a70b41244e23b86c0916f1df4360459f98fa276c00d89d113aa167c5ed804f01d620444ef89eb0dc22fa44f98d1913de33cc4f180e117e204ac0d48021003a1fc44d68859116e008c489849908b62fac501824d043226a442b88f5134a217c4e1835719d61014365839f0fae0d325f8c81117e2167c4ef8bdb13d62fa44f98cf313c60084370801d0fe226b442c88b704a2008c489849908b6127429c8beb14060bd41268219134e21544b389a510be270c63e89db19d61b243e28c1719c92fa6408859f13be2f6c4f586e118fa276c0758023003a1fcc4d289a7135a217c42a8859138624cc489849908b630744f78be913ee314c2d04c1d8b4e16725edc81117b634325fec6ef0d852f6e408859f13be31f44ed8021003a2f6c4f98c3f13de16c40708c5d0fe226944d389ad10be215442c89c312ce22dc126822314061bbc6414bdb9022167c4ef80eb004200745fe87f1183a26b4501885917b622dc10c824c97fb31f44ed85ab0b3e277c40880eb0d9a2ff436e86d713de27fc501864f08f21fbc36089a70f0221544998d14983b20442cf89df004200745f2c223189d167e4088d0d18fa276c1b18c1d13e6167c4f58bf1102230fc4f780e1187e27bc0118021003a1fbc5f289a5134e26b4501885f10aa21644e1896712261bc466f89ff0db619ec24e873d0a7233ac3df4cdf93a2006c327820b069e1a4c18f831d088e006260ecc7d13b6337c60e4c258bee343a60ecd2f183a20442cf80eb184a16722cfc59f1a5f278c679881099cb1cf433d89fe8b3f31f44ed8ce50b62167a672cc7d13b603ac0248363026203842cfc9ef0b3e27cc4088c3f987e31ea2cfcc7d13b60d8c02480eb13aa16ac099813102e634bc672859e9a5f34c463e89db01d601241b185ab026203844f7881101a634bc42a89a70fd534be23c8a031266259c68a8ccb010227fc3818d2e9a6331f44ed80eb0b5616743668c7d13b603ac02483630b5604c406981331a5e06642cd4d2f93aa274400d847508e2021c00c81fd045609c2612c9eb08b634bc501847d184a27ac00d86cd0db627fc327820b178934be36a8c249a5b2724695cc970fd53096011801d184934864cb891297cb2fac36a8be49a3b1dfc3604bf190222fc4686ccf313c5314637886c2982f1b34010801d06c6277c12682230dca280a5f8cbf10d9a204463e89db0046007468687f3134e26b442a88591266244c68e8c7b13de16c44f58beb0932280c22d86e50f3e1bc44ff89df182e314431c82190d95347668e8d0c9a33346463d4bf19a1a2fc44088c7d13b634743f789a5134e26b442f885510b2236c4e189331372244c63d89ef01c216c44fd89eb17d634845014d298efa1b0a690cd21060e1f5c18d89e71a46283c3be8d278d860f2c692c21906b1348e1f08cbe9a430d341cf8d11141e205c3ec8b7d0c9e347e503873f13fd2fae011801d0daa2faa68ecc7d13b627cc66fc5a719bd346e61789a69a3324e468bc7ed10b626ba68ac9d513a22fa44fb859d0b36187429880869a1b204463e89db0fde26944d3885f10aa270c4998d0d18f634144f74c8399d6320a686c0eb13e630744f78be913ee166c629c61b0bee343c5074c1d98fa34144ed4bf1902231f44ed8023003a0d8c4ef8bf118a61fbc50189a5134e26b442f885510b2270c499891319d630744f98c7b13de16c46864c1d902231f44ed85ab183a1b844f54bf1902231f44ed836313be008c00e8c530fde280c4d289a7135a217c42a8859138624cc4b388b712262fc44f98c7b13de03846758c831a1b27ac370849918a2116c10c86c899d71d7c3be8a0f19830f5c40f4c83804600845fb89ff0dba19dc628863904321b0a5f8c81101d630745f8821919d6167260ec81101d6314410c8c1c98bb1b744ff8bf7889a15c25bdc367101925ae1b3880a926f31ec4f948d1983e26da408ca0b17ee2dec4f18c7d13b6008400f881113e6317449b87dd14060c2419988d111aa235c42a885910b622cc4b589391982204c3668ccb13fe1bfc38089eb1a1a277a49bcc7d13b62dec4f1881113e6317449b880a98bb008400f836913be0c2419988d111ae215442d88b31272320c66088090fba1f6c5018a0f04460f5c62e4cc18b663302680c777175d20465bd89e318fa276c010801f0b5a1f7c68a8811061234041994d158fbe31f44ed85ad16f6278c010801f06d2277c184833311a2215445988091907008400e86cd190533960cc81bc97ef282c6728bf713f5344e382880e97ef2dec4f18021003e0c2419988cf10be270c5fb8d118bfe343a672ca0b19ca27ca680cd0111a9339663e89db0b5a2dec4f180eb0042007c1848333119e217c4e189fb0fbe166c2fb8d0f19ca283a687c3d710413436010801d04461b641264d0b8bfe32fc684cbf30afd341e4d5893e991f271449d4b7b991e31f44ed83671a12)) (q (ReplayFast.packedGroup 6 0x16bc2d28a6314d6259c40087c3108224c24bfc1ad0c6d259e02f805d0cc61d7453f863d0132025c62987c50dda1d7c433ccfb14f5215602f805d0cc61d7453f863d1aee2a1c6cb863d13aa026404b80890d9a1f0c3af87ef134a269c42f885512fe270c4b389b917721c6440e86791b12104427a82a30b86145c0b5805909a624644334d7794fe18f43318d970d9a1b3c6bb4b478fa22d1c3f84d338132024c36686df1a65369e3f78da5934a368e42f89c31a1d30f661e89669b4313b42e84c118fc630426cccc43066d365e60986749b1f1cfc53f48fb939e101442ec85d11f5359e1118a5696931d8435249318ebe236e54384018bfe207211fca7f03ce08fc42a888f11ba23cc46d8a831ace2d2452b81f314b6100418d834f017a363c53589311b42294a498c5b31b0d100631e81e71692295c0f98a5b14be100405e8d8f14d6365c52985b30b6a299c531854b086a159c498885f133235b26cbca5714be100405e8d8f1b4229aa6c7c5a90b5a29cc5318a531ae706d45f8440183ce0254049834f06a60c1c1cf83cb06b60d64075823d025610046cb8a529acf236c6b98a8296cf0c441ad4b49812e024c383827492672d244b448db987a08fa44ac6cf0fd5216623286aa908f1d84353423f94fe26e46c7823e908b0d64337c23d080508fe4998a83108e19bc52b86dd1b0e07cc52d81eb03e226e44cd896703ce29fc31e8a1313aa022411f8a5301c216c41a88a631ace155c5b3423f92662a0c423866f14ae1b743f889af10b622544d2885f11b6361c2af81f314b607ac4cd81e714fe18f450989d51b460d441838d670aaa155c079835d0016366411f88591089366e219867296cf18f439f86731b1210b45b38d9a9b4719bc52b884712662a0c36e87f1135e216c44a80bd1b4303cc6cc4d9f8aaa2dba6cec5f70ba1366e31e873f076e19cc27e80589b3304446cbc1b514e5365607981129b2703cc6c8c3cb06b5363e1cf8d889b1b17a45334847908e29aa6c5c42b0ae5362639f88169af7088c35548478cde295c4998a830dba07ac0f8896714fe18f450989d501121cfc339842b1af6294c6c385a314c629cc0208433085a17bc3f98059135e219c42d8573108e225405e8845022603b40054d8794ce36062f48a729af716ac2d38a631a82299a623c3d7188d35be18e831f00311d0631e8741086e19ca499c66f14ae07cc52d899b12ce24cc0f38a7f0c7a35bc6b98d7b14d616a453186df1af935ee53f8d7b14ce16bc53186df1b01361608a8d8391b627144464d8194fe35fe31e8d7d8e7e19ca6bdc63d0a96359c2b380bd069d35ce40288071ae535de6ad8a7a9ae7198c69d4d6f8cde295c0f581f1133629fc31e8a1313aa02246b78a6b1ae6298c2d78a6714e610dc218854b0bd601644338847108a002c18a87d09ae735bc338866f14ae07cc52d81eb03e226e44cd81e70cc6025c219842d1ae620144038c529ae729cc5358d771ae535e63ed87d89ae729fc31e8d729aef284c4ea80890aae35d60058845108e219c2f780589ae7359c1a58d71873e205a6b6c3110fa1359e18387d08cdf079c04b80930cde29ec6b38a830dea09bc13a8219100a0d9452d83091ad935be2d485a514c610d45334d6d8cc6026404b8d5b0f8e2a1c3af83d71ad70d6446f8d6990ae272440f4d678cde29ec33186f11ab62a1c04c809700be01743f789a510be270c1eb881f0ebe35626b2c1b101860442424c9b51091358e04c80930dee11e42614d6183662dd65ba80729abf116c2c24d5d81e616126adc099012e017c02e877d1ab31d743e14d57855a0a9c2054859822a211c0d8888301991c7e079835c8d530c241ad466f9266079c33786a910b113e638f871909f2134a425c73f16ad1aa653f8d57100a2a0c3f589a510be25c44b3863d0cc6026404b809300be01743ae873f109619cc531842b0e12130c13787c308b608643af86a89a9b1d84660484b900a2a0c3f589af10b622544d4885711ea269442f8971047626e44b3863d14262754044873f102e19cc6a084fd076e0ed42168a6700b2353443388690eca1d8c423884b10e6232403982fb14e606bc1ea84089aaf26e431e8097012609ac13a821910021c243cf8a8314c61fac4d2885f12e21a9c355876108ca2a1c53587e314e61cfc2ef881714de0e7c1d983a50c36175452d8a5f107e0e341a54d5586ca09d242cc93314fe19bc39f88589aa72f844b84c7781860cc2337c1e7012e024c36686cf0da219bc13a8a8314c60d942d785a90b6a296c5338a6b14a6031c63b485992ce29fc31e88590ce5352e0da863690b329fc31e81e70856352c531843514ce216454187f1135e216c44a89a510be25c421686630132025c02f805d1a9a1d7c3ae87c49aa30e842024d4d8d4a1a9c232848d08c629ac2d38a7314a635346a7c1b50229353650989d5011203b40778b9890b3026404b80930b4a16cc3838a6b14a61f1c137827508ca1d7c10c83650d52296c4bb830901e62164470835c9a971a6404c8097012601e403b8a170e121f1c13784c30ebe086422d86a912e2217c4d287f1150616a411c801709113526137875f04321a9a6a3c6f70d81351643380589a7f17dc2fd8d3e9a871e543e14d418db610d43394d3f8ba229ba5b7c84716dd34f6232857e9a77025c6294d39937a34de42b89a90fdd) (ReplayFast.packedGroup 6 0x2612782cef50fdd095e12b84c29e0734e46c44f01809204d2672c7e519c932e63f28cb89dff301c2004efd8e52176277dc32f11a726ac4694ef98fca1f62775c60915f126064dd898090eb1f6c41c48698bde1d9c0398875136a21a477587470e8a016277bc7550e66140c3474ef59372269a779c19f072d3bc63a8875300cd21ce43980729ddf0ae414a4ea188ca3a826eec4651bb93bb624d849d081e10ea775c81707760ee42f680589dd30b7416d83589dcf0fa4772c60510413b8e06183bb06613b860b483309dbf1f3c1ae486f80b225544374edd8c123b6e2a9857e9db30c24079835d1b66161a76bcc6912792126424800a96e301645b888c899b333641ca4ed580b210e443589079346241a769c2cf059a0d62768c28f07293b3e05e83309d9b1f3c42a4ecb8e1616d44094ec9816205bc0744ec783aa0852762c04902553b0e0ee81db07293b063eb86510caa0a541ca4ebf809216d40994ebd81e62a424dcc9bb1372205a75dc5b5101d3ae611286470d4d3ade3b0881c96bf2d7c0394eb585220e52759c4710b393ac6385880e9d5f079c1974dc38fbe370a756c7df101d3aae23885969d53186c41f4ea7832605b40dd4ea19d421a92752c701101525de4cb875f12ee1ab2751c55315f13a863e585849d3f112c3474b79873a0e540b88b7899a71d6c6694e9d8cea19ec31f843892eb26ac4ba86a697970c441f0837887e706840d28bca87e30fcc04083f09d371b5423287eb1b5a161a74cc3e90c26208274bc7cd1c8a207a6b4cd6912e93a5624085250a661f0a749c2eb05293a4636787ed18321aaa747c34f069605dc0734e8d874a2b7a5e2cbc500561a4a745c5090a913a261888e8787960d62742c70712cd3a0e4cd87d0973f088c3218b9e9d0307fc3484cb5807632d273fc7851cfb0fac41c4e7b86021e143e34c9f8fbe16a464f4e798df21a5a73bc32706d539d62d2856e9cd307cc7348dce9ce7292c0434e7183421682737c7db0fc62c42736c015002e0c926d7c63b0c7a2cca6b6cd6d1b5e2152735ccbd049921ce4d988729cd330ac1974e67883e13b2732cb1d0b5e2ba2681c6a51a0619ca731c7d11b5e15fa730c027005615ca4c6c9b31319397e0f783af061a0cba72ec30b065d396e1848b869cb31f6c42088089caf1c147194dfb8132024c22d84651bf535be4ec8a171add39563ba86c099a3026404b877519a12fe62d78bf8926b26ac49a4969935625a2623c9c5188d22464d588909c8b39144e54e538e62176a6e6c63b0da63732488c9ab122138e62d18e389ca31f14727c75f1981393632187611b7d392e4de88df06b5392661187ea91cb23f44724e4787ae3022722cb9b0d49390e07585a09c831cc41ce4e3f80ea016c71ec0b902ad38ee4ec8a171ade1f6271cc7e516a938de232857f0d4a38d65cd89409c6702640498a1700f2131c264843f091138c66968820864b0c943ec4e2f9a5a2072716c9c91a1d386636687071c3131863ee8c609c5729ec3b08a7e9c5336ec40e4e278132025c39e873f0f861dd453f4e25845a1b0a70ec6cd0daa3872711c75f103d388618d8cf89c3f1b9c3614bf98dfe2fe270ecbf914c5386e6d287f297f302640498bf89c33359c3534e178fc6165a70ac31f0fb1384e37d8cc89c231be43e44c318c9e082c3758692927324e461883309c1f1f8c41b4e0d8c7a19d2705c6eb0d1d38261ab86ac9c0f0d6c5d1835890ef21dc03948678ebe1df46f388669c0b11942c24e0388ca306e60d87ea9c031b943474dff8aa617e442a4be18dfa295a49dc93b0daa2f824aec95f12b937f603a8a1701c2036c0814df79bee29ea6fdc4c114c52ed65da87189bf313a45b683910bb537de3278a769bc3025404983670b6637826fac55310a937ce39e86909be320bc3994def81d602ea6f6c70914ad37ae53f87770f8937a636687f09bcf1df43bb8a7b0c8629fa631c7df18c535ee31d8d7a9bcb01d450b8119015e040a6f1c9c111b20cba6f0c0e10269377e3f78a829bbb190c3524c3781d630da6edc309065d35de22d8d769bb302f46e94dd781b60d426eac36d01c20dc26e9c42b0ae137466d887d89b9f07cc5e64dcd83e619da396c72d0739372e2d68b7a9b931bb43e34dc78e7a19ca6e2c099012611e437985a9098d370e2d4880e9b83031c1994dbf84461a9a6dec9c911bf26ac46f4dbb939236e64d589749b6f07cc1978c2b179d36d632b87329b67250c4af88e29b63004c00a86609b5f24f44dd899a996702640498079142e017c4ec848908ae130a5d6ca1713b219645d649a9996626a2602cc05127536b664789a49b571b843f8485b90aa250c07983cb0622216c471835a9b530c241984d179a2e250a4e1c9c30661363e21384ea9aef1d7c3524c5398b60d6a4e1cc8f119d24fe3af881c90af24fc42b89719392344242ac0f30b05123e11f8a7f091e215452949318db6304c5e748558c7a1cfc6c08a670b6616c45418a630db6365a247c23f0cc6026404b805f00ba363c3ae8855150624c4366848f0f91259e1b2880a891f259c53586cd14e6026404b87c310821d7c54381b5091d259e539885f8b4a3632247ca7f047e18f42ff881d1386217c4ac89650c6e19e42f4848f14ce16bc531493194fe18f411f8a7300be0174331875d0132025c33a896510be25c44e185e914ce))) (q (q (ReplayFast.packedGroup 6 0x271a485c00b12153dde56185f91581319e1e88a0d18ce20827bac89b16953dce2a985829ee31fbc7b7c9a5183e3c6a7b5cf6b1eda2c543048b089edb17ec2ff8b069ed72ca458985f9163d3da618883589ecf0a0c39b4f65964e177c58e4f638a4e14c42634f6187963d7e1d284029ebb0a445bc4f5b95be3d661e583789eaf12bc25a87c29eab26644aa8f0313253d4e07985869ea32ca47a7c5df163d3d3659886dd15713d2e6698067089e1a527a4c2eb05de07927a3c2310d953d161488ef10e693d0e77887329e831bec3474f3f810a14b479ec73b13ba0a4a79dc6ef0d813ce6298852d08513cde01e80390b393cd60d181069e6714c424348478c86211a798cb250bbe2c6a795cf2b1e5f2cec39f8b309e5b067c0ab4f2b96763c745984f2980f201d43174f27891e29da792cdaf1af93c8e59d8b311e430e946c44f1f9326255478ec63d0ce53c6e1f088209af72cc455c8d7b166d3c56040862e9d07197c315c31d0fb1189e31580830c4d39a603f807b0c5d34763cf87ab0e65337e32e87d89907068c0844bbf8cb21b02527c31d0fb207641a54a4b869a0d4c18e8210809f024c0274a479642177c58b4a4381e62a5251fc5df161128ee00b81e109d61cea51bc9c5102e0eac5628a338bbe2b0a517c2b30e6928ae4a185df13392826009831f1411289e0318156944700f401d86ca943f18ec50dc223142f24ac355857b8af60d7250ac69513af07544eb4a0d83e62f52504c0db140b0d3c1a682c1042128060bf887293f31bcc40749f583e60cba4f6c651088e27a6274842893c31bfc40749dd8e660ae439d49d9836a102a4ebc2b5041d274e18883cb04460d644e8cc990805271656c89bb8bbe2b5a4dac1f1179926ce1848f1493571b4c73449a38cb2337a4d0c659190500664fa8018933f27c44d1499d93fa26824ccca0d133d265e508899c932728244cc498793da265a4b1c9e5132525864ee898692bf28144b14955940225824a5c9e112bd251e4f48954928727e44a548ef8fba2efa043c9d9128d00de4eb8942804b009401b402d93a600b200dc01b11dd00a60148d1c809f0094027404b804a012a026c0250099011604580448087022c02140478116011a022c02f0089010e0178042808f00bc02340118022021a007c00f010d00360068086803328cc00c49a3945e00624d0ca3b0031267e5258018933b293c00c4999948e00624cbca2b0031264e5118018930f286c00c4963948600624b0ca3f0031257e50f801892ab289c00c494b946e00624a3ca170031250e50a801880fb01f400c407b80f6006201ec03d003100ee01d8018806f00dc00c402d805a0062477c9d1003101fe03f8018807300e400c405991de0162005c8ef001501ce4aa8072923b255448e48ff932623fa436c99310d921464c98850909f264c427488193462202426c9a3109922ae4d188aa9117268c44548879346221a432c9a310c9228e4da88a2925f26d44c3492d936a252a48dc9b5123522fe4da88be910b26d444248a19366228245ec9b3117922be4d988ae924326ac49040ad935602b2495c9bb1d05240e4dd894691d326ec47448fd938a240a43dc9c510f523b647e88ec912f23f444b487f92be21fa0c8c95f032121c64af88709253257c4a1441b932e106a3e8c9a10fa124864ce87d0920726643e84901933e1f42326c9630c9923fe4b0864c8abb24bc2ae48a392561572450c9290ab92206496855c8a432484290441b9202106a43fc903083521ee47f841a8323228c0c8487991420642056c87f015921c644080ac80e721ec039486d90f201ca02cc87100b121ae435805890a321b402c400b90a2002a427c84f00152136426800a9783197c5e04db78dbe36da681c63b1a05337e0088cde990700446414ba380622e8a5ccc03317313bde3f78b269d2b00f474a4dd181723742748c63b1d213b2e3288ef69caf16bc72b4c9d8c863272763c3691d9531b63f08c6c9d7f0da475f4dcf8da6373a686c65b1a192f0e01e8bc281f300c407c4bbd8cae2ef217dc08f05f506de04681b68197007c06540cd803e03320fbc02103ed07e601081f8845300cc114446d806a11b221cc023087110ee011843a977f196c5df4045803a0112021c01d0085033e00f80ce8a8302442a0453f812214fa023c01d008d3a2e37f8dc29a3b0ad476343f38fbe0fca674c0991d1533463728cd097f700f4674454980723472244c7e517f5121e01e8488890300f42404485807a1212241c03d090d115601e8482805700ac22a404f806e013a072c0990a91009e01380e481cf009c07340e9804e03a2182c097060906fe04a81be809700dc02541c1812a0702026c037009906ee04a81ba976300f45d841038072040a083c039020d041601c8104846f00ec11b4233807608ca084c039021111460158450842f00a410b41bd812a06f211ac03b046908e601d823888af00ac22b44538056114a22cc02b08b108560148214842300a410842138052084a107c029041d3a9e04a8ea69d93009c7644e678a06399a1e1c02b07853c66380880e9e2f0d7c1ad82190f9e357c3644f158f9a0c4c0fb86749e2706d42024f1180ca0f1a787c4e70ba12fb623f86ca933726ec4cd8bec9e1b14d429387c68a531f0429487c89e17301c65f4f0989ce195c3c487329e0f139c29b4985932e) (ReplayFast.packedGroup 6 0x41f45348a7514f21b9c7e940018bde0c2c1d588170bda300400088211392271c4e6889111a623a44ae8bff06620de404f8f8716e601c443540018fd20c2c1d585ff18a6000453487df0b4a39d481480bd16fd314e4088c5317fd000630283ab102e30042f685ef061641ec42880010062227c1ad814111ba4176474837899eb170418583ab19ea26f44db88d3192e239c60f8bff1cba0e9c198837906ee32fc40f882103d2027c16b86050282227444f88871186032c13f871512422204001907d0fde2a0267ac5c106160eac40b85ed1802417467a908280e34144492888700e133d667a9080a10720844e489c7139a224446988e912ba2ffc198837916e6214404f9051124a2224038c071030a05f40658637022a010429f5081a0ee41ec83fc7ef149141e683c902b8bde29944f785c106160eac81588211392271c46988df11d20d6c1bc81850bda4142815ca2d14ca27bc2e0830b0bfe41ec83e8af718d240ac548507d8c06181418583ab20f626f44db88d311ce307c198837906ee207c05f8fe6a0f7180c302830b0756205c2f68c0116e621bc5a5898920f6207c4e489c711a623a48288378a0f70c2c1d5876905ae0ddc3a688eb11a62832600c30b18013e3e7c780caa0f329944f785c116061fbc83bc30b0756269c4d28caf11d2307c2f78379104217b43029050a0eb41c406550739266205a838c09d0aae160a837c005019541b63b08b34a0d714ec31b5069817a39d2833c5a50b662a4a832c71304fd30a600f801d1851418e27080e4a0c3113434b505f8ade2c0a82ec30b07562a045328feb14ea022c04887ef134e26b46578d21066202f42b9842b089a2984370849ca0b7235c6528112a0b311342b550579cba0e9c0f48b6aa0ab155c0528582a0a7111c2b5505186160e9c1988851013e227c0a0504f9d9e15ba825c0050012157277bcef7208b17a45944ef787a217a45578ef7208a0c2c1d5904b104227244e388d31a0e23a41988a0d06f2031c2b18b21030a2a5c2c18c791611412e18583ab0312184c1bc8b0911d6234c1988a0d018e2c8463c8a96a08b3bdc55785c1209629c44fd830b07564134822881ea09b0c2c1d587690eda0b5c5928b2306ee195c37688eb11da234c4e08e5d141a205c0f38df31641412e5578a7113f628e42e0830b0756412464490459392271c46988e91ff60e9c1bc85f1208a22646a2504986160eac4368873113e412440b85f10be63514600c3a7054a30044675049861626f44db88d311ce41141bc4ef7955e0c2c1d58b271fd62c8477b89a7134a31a44748c1f102e0ddc40f873d0e2209dc3af90350e6a2c92823c71504fd41161858ffb066203040a0504397362402640c6111901410628e857e9a1318446848ce2a07f1f74365503d8c7a2b2a062c0c5022d40ee3778cb8a073190431f8848a06f17fc80150358c9e194459190338ec22c9261cc3a107a20c2c46788d7195e239c60f8c3911e60de41bb881f10421014201818905ae147c0ae82f910e62d2c42988a51a8a226c4ab81b702821854063855709fa159a818c635093940be3278fa108fa2f12816c1db052540ae3ef85ad205323744e3835b104231560758c54a04f03240608d4510d62dbc432821d008a0932804c3a1201140462da9010a04b152c58950238b5611e42ce50218116023c128501f86f2407609b85d4a0370b4416d824aa0330b5c5ba50178bce2d2a80acc9711d53df61ad8ee91efa03e2809c6570e693e262d48f8897af05045eb827ea0231bfc404500f8fbe317a806c5b51f11402e2d484c8a013031c789900799620cc2802c65f050e1cd2801c54b0b0540061d08fff835e10127fec0f315113fee18583a901920cc27fcc011001a00ea7fac4471fe93fde45f8b4a9fdb193c3a78fec9feb1d3c34a4ff38ca21d5c34a4ff1808212727f7c64f1fdb1b943484feb83e61b745ee8e5c9fd307cc33d4fa9939e21744e388e91392234c18583d107423ea27f3c2d719093e9e04f8fa69fcb14b47334fe38bd60de27f0c769103d17ae47689ce8bcf17ac2f38b72874f0c2c1d3456586661f2c2b2867698f31f7c2d68c789fbf34844494fdd8a9e15445b74fdb8bee3f660758ca29faf156c4264fd58b4a3182236c40f08d93f4e2d287df10113f4653c8a4116e937660f98dd89f9f1b845764dd9995632bc33b8dd906653f363b08b589f9719247e4c55912553f1e110821d16993f161d08330920b06b443989049f871d847174f6f9ede1fb27e0c6930d1e0b0c1074fbf9a2a03927dec7ed16690e9e1d38fbb83de0cba7dcc9191a893ede1e88f689f6b005c0e98bc49f6721744e74fb19e360f841118dbd1ed13ebe1118f689f5b0bdc5ba4fab8df21a427d4c33106f23c4c202815d013e05f47d3c1410196221c44e4fa587c20d6a7d1c53309013e8632786e70fba1b027cfc6e50d813e76327868e9f371494072484586163c6c4e489cf11a6237c42e83d10742211472e4f9987ca0f8c5ba4f9798862832427c0cb109e22227c4c7dd1f113e5636686749f27272418889209f2304f45b54f8f910e21aa7c6c6ed10153e2e4ca87709f131bcc4044f878122023431b4f85861224aa7c1cb21161617e458b4a6f94de0044006800f12853e0647e8c029eff1fbc58e4f758fb620ea09fcf75027d3df644588769ef7271c78d4f799256)) (q (ReplayFast.packedGroup 6 0xf442ef8fa9104232fc2fb8aab194603ac1ad8b610c6623c42024fa98abe3ea2000c00300020f442f485df20562be27d3ccc7066100061d580030616157c85f85fb0c0a0f4486185ef000226f44db88d311ce0cc47d38378a18717ec2af80011382217480c50c18ed6118c7228ce2a17f157c1e885df1f52208285ec5550afd42ee1d585ef102e17b43a58d44a17316b475650b78a9615fa4fcc5b513f12d562d48b5498ef31dc1d38b72a16b425473a50b38bee1752858c5af20b142be73a90ada12a1752453c8a70ba1000e4218002a1571d3c34750a9910e032a853c9d70e7142964eb8690a147310c1bc50a187a2427e1d08f12a13b197c3ec509b8082126284cc19f0175229e0cf85d890db21b4453509789f618da84ac16f0162009a770cee10fdd424e0b78572a1230c2c1d08f1306f2423e47488f288db010424d846d093942365b18f6887530c2c1d4508b8dd232e2770c9af12ba3e1a1d4c3a91dc1422627f8b72a013116c24d4fdf8fde031c4d38caf1f8931de18583a918ed33b61e8830b201128ce13b8734935326a43f7400380062b145198003159e2b142e08fdf1392271c46f8c6911d20c441f08ced210f0eb440b82a506ed33b61f085ef0bda29644f18d4511320c441ad8c4319d941f629d846109353f7e0018acf20f62afc83e8ac51e3617dc2ff86330c622b043ef85a519463f4c73a8597101a15ac07586cd017a116c08c842b09462a2c55e81111fbe1252842c74b13693e961888fa4a1030f4480c507d80062b346038003159a2b3c83d8abf158a41f48408f1aa10703640bc508195461fbc4d68c75134e23a463485c114b228844f185f70c0a180c2ff8ac10bda17bc1f0881f21022d2c44d8b73075a205c152837b86ee0dec18c8140a1031db48408ac90dc238e455e508185a21db416d8ac9049e38e40208abca0fb2a2c566907b157e2b1478d8aa30bee17fc56085a706220f843f789a516c20d6c7b480eb0446166c3f28ac8a0f717a456250778a02039280cc3a51e25211652d800d0022003c4b1400380063d440018845155e177c556484580060c2c1d58845162a0f4483b88cf11ce406283bc3d120ee41e457d830b075639741d38331141a079c0f480bd164204f44db8c1f10421be47e98f6a827b2c5453889fb14720c2c1d58373146e1cf427f85e510d639d47b58b091042154c4e489c7124223a431c83790d2204f4373884d0c8a2c8a83cc5e1162941de58a8b2707560c2c3f789a7134a23a480ccc1f06f217144104fe78c9e332263cd0350d21211600183d10bde177c4fb8a3514da41dc3f78b1d108a233c46c8c1f138241ec41048458bbe29b451a89f70bde3bdc2af8a0d162e211454a907d1042271c6348000908b177c42289b7183e32fc63c8b06908b177c5368a3513ee17bc83d884488772dcc435890708753bde2ef8b7f8bd22be2001cef700062ae45428a0f1652170418583ab079617bc5bf88cf11b22d8447389c106f20ddc40b82a50bda33d6428889f06b6310e0c280a502812dfe582866b167a17bc18583ab06622dfc4de89b71382237c473885d06f23c4c04f80cb110622641ad818502812dfe1d5830b066202f42f78a85149a283c40b85ed1cea15bc2b98b130b6616bc2158aa115ea02fc02090570aaa11745bf83a710de231472e81e906160de41bb905100de06248328e628cd7310c1d5830b066202f41d38b051fd62cc42f78a85141e17b469b857310d623ac226888706f21fbc57a9051013e26bc0c2817d019632940208114887732145a5853b08c2125c2bf849b0cd6104c21d44978a76118424b4c85831e17f45a54c538a761252600c63b0da619da5bfc8eb1222341c24b86310afd106669c83ab0bde205c2f68c4307562c147f58b31061634dc4758a85149a283c72e83a7066207a4435886f017a221c4628573085611343f78af5134e26b43708d2116fe032c82b80410932106420b892a96ff027c051837d12560b5483240039dee17040018aaf07a2001e53889fb14720c2c1d58007164e253c4de89b711a6239c60f833106f2207c4108c8902be027c82681891909253e18583ab102e13fc60088ff02c205a41bc89498662234c475400794e227ec18583ab000e25244db88e7183e0de40c4882092930c2c1d5881709fe300469b88ff11d605841bc48ff8bea21444a640079a720eac7f58a7113f60c2c40b8d3711d6001c0b4871598860cc2003c4ff06160eac2fa8949129e253444c8059074e0a943a388cf11b20df44d881410fda001400380ab0dae23fc47e40039dee17041e880030e2a2aa244ec00f12951c564ef8a5506160eac2f78715104227244e388d318d223a472e833106f20ddc15081c7013e17b4435886f10a222ac462889f03f205046c4806f04fd1c562f78a1d14aa0c2c1d586050c061c544de89b711a6239c60f833106f20ddc40f809f1fcd1c562ff8aab0c0618142fb85ef143a277c52a830b0756205c2f686310e2a1fbc55b87df0b4a39d47e9856b0b2e02f4366842b08b6128c1988aa711aa348424a47158616269c4d28caf11d2307c72e8377103e0abc80c4071801e2662001d0790b820c2c1d585ef19ea00044de89b711a6239c60f8bff1cba0e9c1988a0d06f20ddc65f881f104207a404f82d70c0a050444e889f110e230c065827f0ec21c5449088810006) (ReplayFast.packedGroup 6 0xd74879835b0e961d24368869f044a0f54432804701862dcc6a28b4b022602fc5b785550836145c2c440c3818606c408748658766218c4328b73119606c417d840a8c9b2cdc31d866306122a145268ab9044607cc3698c0112ca25bc5e88b61117635ec353835d049a11942358ee901ee03cc326511186120c9c3ee8b370ffa1fe43ea87d322220da455c8223222a0ecc19788d5119e31d45cd8b6106b20f241e58ae322422cc431d89ab0da61cf412586a705ea448e3af87c0a2431a4c7e0820313ae0e541ce8171078d447e0798aa0a22b079c0f98693166144463ff8aa122221f7c58980f30fba2cdc3fe9119222a15ac582511d87962b8a88dc7d5072e0e7415b83c6a2330c2488bc3b3066144562a588cf11ae323c65285850226116c232803f098a2bd2889c397056e0e72888c0bd018e15c458242d385a6073413e510f990e0e6c1748eeea21b082c348510b876607cc88350d98c7243643394e4b87ae0c247258b56a2130d6c87983d510e5441e4b488d30cea44163e6832ea20713d421c4fff9ffe19ca880ca73001e00344ce4b6983da2da272ac6571ca943fe1dc874b102d43f6320830d125543ee01a8b7321e943e60cd8102a1ef196432d8992a1eb146c0c78b4aa1e70d6c16c835ca1e3155422e8584a1df02fc1878330a1db012426250eb8d121a2c2864f3d8fae3cf2874c6dd0fd9439e2248948a1cb003c0088038a1c7183467150e18e260df286fc7750d8543762aa8848a1b716742988bfaa1b310ac2b550d7889e380286ac0910116127453050d38c1a20724a7c42b129d43460638714974b2e9419842a1838e0a8413f50cf839607e26f9c1e71be5433616b8b4aa19323ac4e490c8a197225c4a250c986ee1c4440f50c791da270243ec54b1551185643e861497bf1f745ef50c5884614ac2404c339866159a857c46515c9422e05e85669fff2e244804b3f83e609324f2d02103e629d2337c03500621612326c873008b218402245d389fa2daa005c00b0c99091e327908a80070dcc1238acf15462b1400189e50bee17ec30286030bfe2b0c560866f0fbe17a455f85a51cea328c2b58597015e42bc07f80df0232055c85d85d30a562fea337c7df07a22964510866f0b52207c2cb847915921d843b68acb169629644f183730bde17b42f485d10baa2dcc55f84e1053a2cfc73a49e587a20e945628aa3104227244e389cf11be2444634885d102e17a439e8abf0cde2af48408a8b0b6615ac2b7842b01aa037c4f28ffea187119485fc6a50f9615fa4f2ca5b13ca1b3436f86d9158e2b243278691088e113c4b1820300cd42ee3ee86ed101d3ffe20284031ed218d4121849c8cdf271c63485e9157e17b41d288170bde273c42e89c91b72237c4b483d114b2278c38290b10b5e2b1c2b58d890e9610ac5658b731ffe42ec56486d30c76300433786a6a1771c143ba90ba9fff0f4452c8a210ebe42ec564876b0eda3ffc5a550bb8fba195c36182191ed142962f785ed1a8942461578816a0cb1d1c40b5051836a1022826c647043a1a9a7f3d0a50e693c8e2b58d73883e31de2818452942342542b9443b87a23c4a20cc6e91fcd091e0008ab908322cf41d58a85141e2ca4185843b166207cc50688d5119e235c46c8caf1712239c652895d138223cc2f788171e4642ec39e8899117a28441238aa094232ca42f48b05142216cc2b7856b01aa10ac6008b370fba1dd432b87d9168a1cd40f08a22848f2ca42f48b05141e17b4542874b16e629340da901913b20f341e78b4b048e2fac2d785fd20d62bd2123cb290bd22c143a585df0ade15ac05e842b022e04441238c430cee0df4320906488772ae420c8b3d07562ca463b88d5119e235c46c8caf1a42323c65289c111e617bc40b8b290bd22c1439e8a87142210ec55085b30ade15ac06a80df088e113c4cb80670caa080c7d5443b965217a458290b115ea17b41d58ab9150a293450780411ae62fac80c89d9079a0f3c17c843a9ae72ca42f48b0521622bd42b780bd1ae531de5948c77209317a45824c77a0922ae420c8b3d07560c2c2af8a85149a283c594904d0b662fac55085f90c0217f477185ed18ee41445a583cd212141361d5830b209d412655c8419167a0eac1858331017a19ac57a855f074e198c5428a4d141e2ca481585b317d62a8477180bf0bda21bc82b89890aaa11742bf8e63127a1924634874d102d40ae05e856e8cd716bc5fb4419965217a42ef84190cd53fee232849498f3166c0758d9098cf21944354c39836a032a5c8c45d2179253e05e85729293168c2b540f9813a03e22e2c1e7172104f62d3856e800f0b3c12740018616000c0008a3913f629c455783ab07a2001c57d813d1042322440f904d129217144de89b71382234c473885d1ff60de4202818910db21b40db45c587a227ec538813d103e0eac51c88170bc21cf461c8a0d17aa2c840f386f918f104f61d5830b1392271c4e788d311d221747fd8379080a17842f8817d20a1001e1e883ab0abe04f400385c10b8a3daa09ec55f07a20eac53889fb0616208463389c9138e2c844698c6906622f541d3894f017a079c0f485c1027925261d5830b1a6a233c47383790312178482441d183a241922e2c30b0b8a39d41bc80bd12913ea6469833093c316d44f0400180023ea42f48aa89f5300041d580030616)))) (q (q (q (ReplayFast.packedGroup 6 0x1b245df80fd0cb600ea09fc5cd030e058409f523d8de248ee11786c29b371d246cd52399c7212240d18102a46f18cc8a15213863a0c7c9095235903e32248e282d116953cf618f86570faa0c74511831b1e7a108c36086cb24671bc411952318046008433d522f80b2262c3a6522d8cce4412895d12b0ba948ae529800f002200344b0522986120d62913c177004d4896911835906b6088c0798a9aa4472c347d78ad4a443025c049826f100e09aa872c42b0ae606d43f789af194a02f48fc50bd881e42f24f8c9f121c91d564f887549ff327c47fc4f4b93e23d2a7a2c9f11e893d764f88f5c80fb27c403e4e6993e239a27a1c9f11e8501ee4f8807a807327c401c407f93e201fa01dc9f100753cde4f88f36807b27c401e4a2393e2288a669c9f119a52de64f88b789de327c47784e8f93e23a3a5e3c9f1178d019e4f88066a43f24ac2f784130bda17a476a521d8a16114a90dc609103948662d88026a42f16c4096521393e21f5490952158a0613aa8acc2b722b1484e2d28f36a42305c40ab520f8c862482906c2b50525482e1848bdca413195c3f086ca96d30d341a88365042110de21b843116d1481e4f8803b007a1b34367895f240b195c3ba86c4a4072fd423484d710fd480631d81f1136a47fc90051fd8b0a146c2c149b5979a26d48fe52019f8e2d2c12582ab16e547fe110901b0d4d060e0c1811083e307c48fec1eb16d547ee0f6830d066547e607981109a37346c2b34c338a96031c61951f78cae1e2c8a851f58f0e20e28f9c74b23e30ed440b4c35937a2d5a619c6df086a30d461951ef88ca47b62a985f90afd47ae22a85a0a3d30be40f8824aa3ab01048ea51e787420c2c4d551e5a0b63c128f1c60f104147863088ce2a3b7154c8ed4c3383e630cc3e68bcea3bf1d8440f51dd885a18fc33b51db8c12160a8ecc1b50221475e3af8734a3ab117c24c51d387b62dd28e8c6091041473e2a985f90b054736420880aa397152c2c251c98ba214d439951c78f1a187c41f51c58302060c41051c3907e1e7c41d51c19a722d5a8dfc817237b31a447942cd85b20b328ddc1cf038a0cba166c2cd0805154618a8551125546e62888540a36f02745b54f1791be341c78b51b5879231b28d9c1530ba946c621b8fbb89fe19ca1d7c3af1f7546be1f58394a35b0ebc19791ab854e100a8d4c77d107d469e1cf8396a34b0ec40d99142992b217464a51a38b4e15c28d0cc670085467e28d86a4a33b0a3c39d519b85e20fda8ccc28f07d60e728cbc3b307ae0c244e489cf11a6237c42e832f06b208f48cac3b30805464e18483d501ee0d6a8c8c3b3065d463e30884610afd454e1eb830922a546361d984049aa30f2c6a8518b90e6462646382fa832b065408451878dea203a8c2c821191218528c1c5fd20d5460640688090e0e0daa8bfc3d7205145f6089917b9b060d72619c1f30dbe30ca7d3cfa7102d45e63c082e70d8545de3b38872a2eb0fa41ad9173831a20828b8c74909fa3fa28b7c3e901de0d6a8b6c7ef1b5b36b42c2516b8dfa1a5a28cc51909a71044269516991ca0d728b3c0f70b0545962d085a308a9458e31085d0a2c323f44d2515f8ba228aa8aec5a7020540061e790009dcb0f9477241638812058c201515b82d605942025159870a0a4a8abc3ab1e0945561f391539dd2207a8a8c28f0e69453e1eb8358988f311c4d2514d8eea40ea5eecbdd065d452e3bf86c2a2931b740f98d96a28f06940cf8398a28b06d48a1c405228334dc47a513f9fba22a40fb513d8d8244ee3638781046544e631f864116dd30ce21a8bcf06661f2c619513786d2203289ac1f30da62f4a899c8e90baa04dc5e549c38a96031c4e18854a26304d409881950379398604283ee93fb1aac0788fc693e339844f885e913f944be21b843116d544b647e89b6a25714b42ec5129833206f2706c1f51c191d563ab875500cd449e111864506ba03d4426512586ce4486070834ca223018c030875ca0b70e7c1a84fe78b0a359671a86aa87fb088c07984650db201046ae8941128a31d444b88e5049e04541fe835e927311a42358b4c91971614495893c90c303642b74589829a1762061c0c3166244442158309064e1f7459b87df16261ff43ff87d310c22bd4232858906d22ae411186d9119625cc432869e91971ab4355875f0c862cec3a78fe68b130ecc2328309064e2a840798589160a219449e85851ea6154c2fb8b1f215a15ba432c3b3195e413a430d11101862cc4226869fa08a2c12326c9bd102d16262a580c71272159a061d11108560c243ee8b370fbe2c4c3ff8a85149a18ec326836915420ecc07988cb066223544678b8916c2323c1ae80c30ce61b4434f8af520b6218488488bb1651030e3ee87df16264444215864d06d22a84079830907661ffc59b80c311960cc44678b6121e632bc47988d7194a323c0fa81ed04762a145268a0f0e92219482d8af508ca35746b285570b11416e3ee87df16264444215864d0476122c023905aa22b1074243505b8fba1f7c5899111085619341b48aa101e60c241d9905b0661232e05e80c70ade2c1245dc5fd1ea51626494863b0e9221ac6a2884d0aaa11a42c4887f0a2e4424087c92b11b9030e58980f3076608ec59b863b08560c245428a4d141e0cbc46a88cf11ae32bc5c48b61191e329447986790cee) (ReplayFast.packedGroup 6 0x37dc715c8430f8937de1e487d70c72284c04489d50e7a1c9c40b86730cea0e7c0b582ad09fa0e547cc8a5e9a871a0c5418a870bee026404b807700f2193c3288e2b14f61e5440e89c9192e1fac36686d514c648843e146bb8d062a0c6a18a630d761b5436d8df69c57193c3288e2a9ab3026404b805f24f219fc34087c29a87356433e8099012e01dc03c927d14ee193c37d92211a8549f65398d5914fe017402f86630e7e1d7435c927d21b2363293ec68318262a0a35cc6831506026404b80930d9a1b3c3e184c70d7229ea6acc6831506195c3288a7b14ee1b3c35dc67d150e1a0c54185f71c3519f635d805f00ba3b0453d867d14c648843ae865d0cbe021c3418a8314ee1b3c39e85f70c721fac4d389a5195631a464786730856391453590bd1ab229ca910c0990126194c37d8681098613242c58f329d83017402f86570c9e1d7233ecec10d76488404c80970cfa1f1c3af868315061b542fb87eb135a26945cd8c8f218649ce7228a6a9d831aec39e8683150601dc02e87ab105a1c9453d86d50fd6269c6349221102e0e7c1d28ec114bd48863418a7309161aec02e805f0eba49e42f4865f0cba299c0438e4523db15ac5d6c57301aa16f2392c6570c9e356a35dd1ed0e4a1aec36685f71c8a3604533856b0ae61a0c5418a6b0fd6269464789a7195e02f4245807700ea01e42de80e101aa21145d68a7b1a7a1f3c88b51ed8e4a1aec3668683150601dc03a807914c61bec377870914ee29ec52b8e451b0229ac533856b0ae616c47938a5314e61fac32f865d134e021c65580db108a07cc8728c009c8b01dc03a80790c3638de53785df14e5356627e848b011201dc03a89d500f217a42f78a67087215cc06d8909108a43fc02c4725884210ac3418a830c72017c3928a772506114c35d86cd0dde1c2425a8a7b14ae15bc44a89a7195619cc33b873f03e629fc52d865f01b6021a392c67f0d77026404b87c310561f22341c099012601e493e86bb14ee193c32886530d06298c2d486ff090e130c34087248d071a0c539485f8bc229ba341d27d0d06217c53546838d7629dc32786510df21c943418a7f14f649f431c8099012e024c2328d590f8e20144208275150e295c3b084010db239126acc6bb14ee193c53d84650aee194437c87250d021a0c39e848b0caa194c043927d0c7201dc03a80790ebe1e646ac884516ae26f46dc86a50d5e1b6410c92849ab31f4c4b585b91967036c2b947258132025c03b80790f861f2442087948d7749f431c807700ea01e402f86630d7632cc53d8d870b4a16bc9448a6b14c629cc05e8f2708ca197c32e808701b621143928d590e0e295c0f98bd28e4b01e403b80751b0e017c93e866325123c9c32f865d010e036c42280b1196629ec2d78a630b4a29ac2328a730e4a48842ec896514de323c8f64d598132025c3e1875f0eee1a945438d3f9736272c2004d338a9638da659c6bb0cc649f431c807900be195c32c86ed14fe08fc6ad8d5909da1cfc543875f0cea259460f8a731a7e207235dc66324fa017c65985af14c649e436886bb14f532ce366866324fa0264049805f25061aec53d86d114c616a465946bb8d9a198c93e87d3012e024c32b865b1ab21aec35c8d3314ae49cc40282729ab3026404b805d00be3562659ccb3084a130a910ca7b0cbe01741938663042a49f403b873d1b9e295c11c9220a51316bc93c8572a50b488452b527d9b02299c2b5927d0132025c03b807910824a1453b864f0ca219fc3408d42a50b49f45398841150e3604533856b084215bc02f866308a61c149428bad1c4e4a22942c05f1b02299c2b584210cc6114c382927d14e62104543856f0132025c03b805d00f2395c9429289010e197c3ae8d42a51301dc03a807901aa036c5298845036a0ecc5ab83d7250f46f420252858fa6026404b807500f21cf439f87c314fe1cac32f8087016202bc2ec862d0b354a0e2108456a50305542ec527f847209ba70ccd691c3149f653987d31012017c37c870524f215ac6c64deb8132025c39e873f1bd549ee3bb8a7ea4f310842295277995624f293ac421243949ce02e8e85042a4882938c92b11ba2e1a937c5531ef24742936c0b70fb149a63f4857724d649a41b68a730bd2341453352698aee49a4935c095012601d49325269a4c62a1c03b807500f20d8c4228099012e1df43e192678e7a4702364c7d30d91498e9318da6a4cb04cc09a80af02112f866478c1f1426026404b808913aa119469e8587217e1f2c2ab85550ebe1d843b588210d5629fc0c5874f1f8e2f843e152638bfe29ca6fdc07700ea01e4533854b0afe37ec1e185dd0ba229ba930c2dd1271497e116826ea4bb19dc3e68332a22b131c88a84c89a5f1b7c0f98d2f1419496e18d8394a3eb1f848fa457b8f9e15ea63bcb4518ed49665718e4d15bd495e1488738a49f0d3c1a58177249d495618d834b24a70ef41df8066a4a30c7432a834f06961a4434981770a16493e162806699df1b34677524d87d60a3c3c7924b907e49263e98734a48f1bd461649fd97a2323c85f857f0b0e1dac3e585550aae27f285fcbd1191e42fa4c5c36506ce012a324c2af065601646a2892b1316199c0e5874d0c922dba922c5b90096130a921c61d248305442ea4fd78b4a15aa2acc5591fad48fe18d91208b9b1f9423c84892076)) (q (ReplayFast.packedGroup 6 0x496c52f4fad9032026404b875f0ec21f0c3e28a7b0dda210a6e2c07500ee01e453985df14de123c52b8de314b61fe41eb8819086e026404b89750f861f14399884309d21fd471d47f9891e295c1eb8a730cc6284c044805d13aa017c39e875d0ff22a0c3f789a7134a26c46348c1f10ba205c7738d0f191205ac2f68633076a3eb420447f9891e295c39e8de314b629cc1eb897500ea01dc03c85df14de20641fb8663086e026404b805f0ff21f1c38285e914ce37146b784530fb24a163fd856a9bc707cc1848c358766378c5ab47f980ea01dc03c8a730e7a177c53788190ff20c7461a8817136e307c6888d0f1c8f29ac2fb87df250930d61cf83a51d6a297a4bac75f0eea207c53d89c90c761b4c11189748ff310dc3cc8dc51ade30d43fc87d89b8b10dc02d801509d2174439d85d91e523cb41c88dc18fbe1f6261aca73010e28246c6448f8cc610dc04c8097012601dc02e805f091e1d7c6e28a830e0e1f0c39e875d186a296c1b282731c8e08e479e8bba986b0f5c6e08c349c8f025c049827503a609ca6e2ca730fde269460f8d1114e6123c3af87ef134a307c5b089a719561fa41eb8819142602244ea8a6b1b8a29ec31d86cf0ed61db4723870914c6366c7738d0f10e648dc1da83b71a894a7e03a805b253e004c1488156a53f01dc02e808702aa0a4a94ec5fb1a1d3f6621184549c8f026404b8dfb90861f1a6e2c4370fca1bc43618219229e350e18387d8891f123c7238a82891f0f5c40f870707ae025c04980771392237c6838dfb1fb2370452d836504ea09cc0fe82391a8629ac6e2848f14cd370646f88d3012e024c18492291b824a7410c8a6714d609bc2e28e749fb3237c38383d714e601dc03a80790bee17fc2fd8a6b14de4a1442283091b820d6c7ec8a66a53b025c049830924522e1c10c8a5306d209ca6e2cde114a63b345c3448f9a0e1c1c2a58dc10afe296c22d8c2d1caa123a6a1c66314e637146a18d8c9b83237c469809701260c24914821904de09cc0f383691b82294a6fdcd070e0e20643318a7300ea01e43ef87dd14d618bc53d85ff0c764a743688a631cae299c2a588551bf616d4529529d8fba29ec3ef8a6b1b72341c04c80970126430c35286a714c6116c10c84c70ffe09ca6a1c097012601dc02e805f1fae169473a8453002e10742ce8de51bfa203c10a86f51a854a6e2ff8b871b663d4a94cc0bd0662038452d4b7196e20bea94bcde114a54a562a986091a794a4e3f18a6aa52320840c58582a4d71f7c9354dc98132025c3be8dc8a51f1b9c405528d88ca27f4486495786362eea429c85312ae185a820c51f208132066478c1f19014a2e1028350a5130f643b6881ea50b10dc2ea87d9063638fa93ec39f1e09459605c8e3f204f0c840434ec1874a205a71bc3b5080538ce18d83509bdb0f5c5c34d5989d217426a4c3111b21236e212845490bf109424346bb8556100a35cc949090d1a0e1e48f128cfb0264049844d098519260aa839a886f10dc33e86831506017c6c08a670ad6192453b92790d761b3c53d8ec10d711aee3418a831826017c21b8d8114ce15ac33e864924f229dc210842b0d761f4c31c807700ea01e433b86730e7e29fc32b865f010e02bc06d859b108a38cc0f98dec8c9315ac210868315061f4c03c864f20b229ec22a8e1d0b2e1fac53589ad17361922392c73f0ce91aee21b8a730ade3632324c6831506193c53d8639089a298c36a84650d4a1d7c6ac443780ea01dc03c867d00be10dc328865309da174471b44378cfa1a0c541807700ea017403c8a770d761c9432b865f0cba29ec04388950136269c657885f108a085446d8d4914ce17c421b8a6b0c92294c06385e114de2e2c52f830b1f8919263e985ab01fa47aa21bc683150622544d38c6921fe32bc6179165018e1a0c5418895134e30bc6578c6921fe4594064854b135a31d4509808913aa192421a8431086e4a148138a568c9303246558639142602244ea86730c9219da8b2c54b142602244ea91fb0ace17cc8974d4980f201dc03a885f108a0174392865f042a236c3418a8314ee195c53d8895134e1974043867d0ae602c405785d514de45946a48a6aa2cb197432b87d322c9352631c85531f09236e53b868315061c9432b8a7b112a26b45cd89a719561aec31c8099012e024c02f842b24f219cc33b84b50e7a07cc52b8d490f85217e53b868315061c9432b8a7b112a269460f89a71956197432f80870d7618e404c809700be49f442f8573085649e433984b50b461cf45398a6b0f861d7c3bb88da90bf197432f808714ee195c53d927d0cfa1f5c03b807500ba016c03c805f14ce4a0c944821110bd4a2693e867d0fae01dc03a805d00b601e494281e710bf0d441e28b8b10bd4a163418a83112a26b45cd89a7195618e404c80970126365c5e7873d14c61c242618d770f8549f633e807700ea01e405880db0baa217c5335221843a21326fbccaf1ac70eec0b483369a8708e413547258d7629dc3418a830c7229fc11f873f1b2d1aee53b868315061b343678a7b0cae1c944218d3a8cfb1a0c541863900ea01e402f867d0d76350c53b8df70cae29fc11f873f1b2e1b6c36e8a6314ae18bc2d192831ac537de3418a830cfa2a1c6a18a770bee026404b8a7b0d9e22544d389a5195631a460f881d1042338c3af876114fe) (ReplayFast.packedGroup 6 0x356e04a8a770df2236469dce59150e29cc52b809514ee2fe45318a53008201dc03a8079036a39dc52d8ce1111a307c94e8d0f1a22391c5374ce1822e045405e80f31cea29aa46cc07700ea01e46f085b3108a2d5c1d989bd11a615bc1849298847f49ac4074095812a2a1c6ad88411ab608fc5298a7311b216cc6c648d994e636346ba807900ee01d483988451a76356c3838a57012a2a1c6e48a7b1b9e25bc46c81f30ade02f467050739ab608fc5298a731bc236326bacd751ab602544208a869e0307541084d5b9ab63c0411f8a53086e41cc39f8a7f21ca34743cf87ab0cc629cc94385e92062299c63b92938b6215ba943c23f14a629cc0708d8ca06329cc2f48a6701c215ca6adc07700ea01e442290e520e62a0c1d9928703e6295c3848a630ce2356c3f989b110ba26b469087490e9608fc539808913aa17bc4378b73119a218c694804320614a1e6ad8a830fe6269c65787490e9608fc539808913aa37dc197833710a20c3c2f48889019549ee5ab8844a4d30a4439a50e5a0e602545438099012e1cf439f927b0f8541ce5418d5b0fd6269c6348817012a2a1c5418d5b0fd6269c6348ec114be0ecc52d831b20e5356e541823f14a60254543866314e61b3436786db14f6298c3f08d5b1caa11e453592690b623632780cf010d9a34ea780ca831e021fcc6ba89a718d23b0452f831b012a2a1c839d07314f61f8421b87d8a0e7269c6558a73047e294c5e681e71e0a0e7c2f48a671f2b03841a84f019aea01dc03a80791deb211472bc3b31bd73bd43f545bb8766442c32644c986c616c40708f00847f16ec6ba84c914f608fc5c489ad112a2a0c04a8a8700ee01d403c8deb1cae0ecc4224e578fb610dc94387d89bd716ec6ba9073047d35d604a8deb150d16ee11f8b89135a132453d8095150e22544208a82847f132453d863b012a2a1c539823f0b76210454186cf0fd626c442e8d7514be389e1e590189aeb361c04a8a87047e132453d863b0b76210454186cf14e610dc6ba8a5b182a0c6c3ec90e5252535d61d9920a8b7702545438deb1f2a34ea11fc1e7099229ec0858095150e29cc5098089036a08fc3ea87e30fb629ac54180f30d9e1fac4d289af1362323c652885d0222355c05e85bb14b60d3c1a88371073e08ec8a1840b1a520b3c1ea88c710e634de23588ba8b7708fc5398095150e1f8c3ed84c914f62a0c3678a6b1b0e18ec71390e50ce508fe04a8a870992361c53981b5086e022403b807513aa01e411f87d9250e21140f981f503da0ecc6ba85ed0bde2dcc4648d2911ea234c2dd840d22ca175472285f71a0e29ac69b8a831722395c5314d7594e601dc03a80791ae94a1e53981b50636297c1d283cb250e205a11fc095150e08fc3bb843700ee017403c805f0e7a1cd43998e2714b63c9c275801719be0c6c1494f27886e13a471d4e27812a2a1c6f58841150629cc33687eb136221743a4874b036a02244ea81f3076617bc35c4d43836a0ecc694c40508160b3c17d46b9880a102c5b982cf11920bea11fc23f14fe1cfc6c384c914f618ec3318099012601e47138a631a8634a469d86cd0d7219ca694c73f099229ec31d8095150e210454186cf1a5219ca713ca7f0e7e198c6c384c914f618ec368867308563c9a6bac5df14dd1ae621586b9098134ee04a8a870cc6026404b87c70eee34ea694c42b14e617a4533894921ca29aa2ddca73142602244ea83b321de35d2264ce2714c61bbc94f8d291c4e298c04a8a870fc2042c331877d086e0264049805f0d8232e423985bb08ae13226a1c43f1e4d34a694f8a831c4e298c6948095150e1f8421b92b10fde26945b08d4306b94ad6184835ca53f02546e48a869e4f3c9c2b551e9a53e1752713d2b51a520254543810b0cc6025c04980770efa372454187f3134e26946558c6916c247a452b86f11ab6389c8f892b703ce09d41b78f3d16f94ade509808913aa19ec33a91dd102e10cc3e68641076e0d746a280ed16dd47a695a8095150e372454187f3135e32944d68c7514e606d4694804123d2045408b824d013a07cc6c08a73011227542f685ef10a2222406652b5812a2a1c36d8a831b9321046e44d29812a2a1c3f0843704324ad43668d28a56b02545438a73256a298c10c87e1086e4adc36586c308b61bc43768a571506086c10f80410fe226b44d78d21194a126c24c853b085a353c509808913aa03bc0768b4ca57319040e28674a56f02543be8a86a56b10dc04a8a8704322ff2959cf5314d52ff63f0877d17f94ac607580f3091229aa957c76d103e0b647d652ad995619ca654c35d19520932955c015004d4aa62a588fca54f16cc85d52a585560ac420552a385520bea835c60320d54a8631e8d969f5b18ec3534e198bfe38ba6e2c73f0c7a362433a8975873e079c1a547f983a60842247c3d70c761b4c1118d690d4d02562478a5707ae29cc40c8099012e01dc03a80790ff2371439f8a7f12ea1f0c3e286cd1086200437687f510061c1453d8a630c76088c70c876b0eda02544e4929d1a22343c5378a6b0bee17447ec8596812b0f5c5098095012602244ea88df1b72453c1af86ab06260c54075845f0266213452980ef10ed38663768e1914f537163fc848f14ae0f5c03b881900ea0fdc6f18a5b1b8a29fc31e8fad103e271c6348981102e1c641cf83a504ee))) (q (q (ReplayFast.packedGroup 6 0x2d8437e8a5704460c241ac83c9135a2e6c8a78a8701261d7c6f386a681271f8c539855f107e186c77b405b80b6361a044c6f91cb101761d58fa680b70aa4541805d047e294c02d88d9150d016e04a8a7705522a0c02d805d011215cc223807900ee01d44d088450e0210dc04b80930fb61f645fc808704720c8c1378a5f03ce2f546638b5697f3025453b8097012607fc0ee826e80b70aa4541805d047e268421b805b004e2fe40598d78847f025453b8701047d2fe6543807900ee01d402e82a915062684422805b004e00546aa8bf891b301e403b80751342211404a8a770e0223646b7c3b31a770f5c0868d0e9343025453b8701012e024c4d04bf994a629cc05e809514ee0aa45418bf914c6022453d8437064e42543ec87df14d60c2469d846525363e9c52f83c9234d22de3018ce2855334e403c807700ea49ec154805d012a29dc1058d6f116e33460708c4586c60d3a45bc8b70ad6025453b8a73055222dc0448a7b1c3a294c3f5856f017a26bc65289a5183e10dc03c844d17f637f40da811101e638ec53585990fc617dc6878a86916f0aa46b7809514ee017410588b70ad2479245bc09514ee01741058437116d0aa602e809514ee10dc02d8015088e0aa42b585730b4e009c10588b78dfa1a4a154c09514ee111c3f4805d086e15ac2b982a90416038434987030b790aa604a8a77088e15cc2b58015011229ec03b807500b601e442280270b62298c36a8e568113017404a8a7701120aa400a8447116e2a0c03c807700ea025453b8c31108a10dc37588ef8d26079c2b980bd188922de7eb88ee85530aa43f0808900ba025453b86eb086e01e46688481116d334602e82a919a2021c3f084371bc237245414de19cea377e05987d89b930aa43f789a718d21f8421b8b571c76296a668c09514ee1bac04b809303fe497a5a1c48116850aa604a8a77150e0aa402e8cd10dd637244de8d5b192e23646ef4dc980f201dc03a927a9ab7368c4db4d55a2ca34ec52f8323204d34ee539807700ea01e44bc83e1136e177c60f8a6f21662082668c09514ee35bc2238c3085532a1c02e809514ee1bac04b80930552297c33e8a8311b23c6c4e38c6912f2296c4d0c20b1aa925e61d588168cfb0e9478242a9950e022402e82a90cfa29ac4779263150523be04a8a7700f225e42b98447010e12044774979812a29dc02d89790b6615a4618802692f31f7404a8a770dd6016c6ba8c2d06d2009a33ec4371df10aa621b8ef900ea01e431782a8847f16cc1b4823e855329cc03b807500f2177c5c58a6e8113017404a8a7700ee01d403c8bf9089a2a0c61891c11089017e6348b5680bb025453b8a73086e01dc03a807900be295c02e86cd011229ec1548a830dc2298c33e847919a211cc27685df14de17442ec8f2922ca13063f087d88553295c02e808914f6372454387dd0d9a10dc46c82a904321b0c363875f08b620744e48d071ab616cc2d292b314a50aa602e86cd14ae022453d809514ee2fe46e48a8711b21f7421b807700f213043af8fa10d8608cc00b84811a1e16944e488df0551236653985f70bfe29ac73a85a51d5a379465144c194ae01740448a7b1b922a1c40e89c911be341c15485b30b4a294c5358de11ea50aa652b805d011229ec04a8a771b922a1c366807700ea01e46ba8d3b06ce2114125c3d72451022604a8a770dae1b645418bf914c5017652b8a73142602244ea88d9150625e453d82230fda269c4d689a518d231d45cd8b6100ba130435586ad102e1f34323824b0bda17bc1ae835916e621ac0c59127055229ac3f18a86898329cc3f689a5191e2d8460f89ad173631d44d38c690446284c04489d5098229ac3f18a871dce205c2f685ef04962dcc154881d103e0f9c87a42a9942602243b6876b1695092e15682a90495130622d809514ee29cc5098099012602244ea857b08ca298c22684c10b62294c42a80f30c020d741af87cd06260c5493086a680bb2364541897914f629cc52b87ed134a2d844d68b9b134e31a4111843700ee01d403c88170fb2177c1838a6f06b20f2402e8a7f0c86211c4cd86a70d562a1c2bd875f24e620fa02ec4370fb2268404a8a77086e017419183210636021c1078ff49c7f269c6fdcc691d8125e64bc8a870efa01dc4bc8a870fc210dc04a8a770fb231246d0c6e50d8531260ee82329343297c71f83ab0bb23c9c52d497991b201d403b807914e6177c5378a830fda269460f809514ee1b944bc809514ee33443728a7300f2017c200881d14d617dc3f289a11b4125e640c8099012e1d7c6fd48d994ae025453b8a73086e23645298d5b0b4a29ac4bc8a7b0dce1f74624845b0d8e1b0410c875f1b922a1c2ff84011392237c6838de18af621526c6c1d30465312652b8d5b12f229ec3ee809514ee1b9c2d28a6b14e62fe453188d914a6010421b8dc9150e17fc6c6849908561a4c0f38f531282341c63a89c9049a100410c8c489b1b29cc2ff890d191e3d4a4bcc5a512f229aa670d16912f525e604a8a770df22fe4531846511b2294c0208a730132025c0da8d8d150e21043e3875f1bce1a944bc8ca519c1363653981b508ca0104509808913aa17fc4fe888d121a045c4a784989ab729cc04a8a7717f2298c46c8a531ab635d453d86f91cb23ab45438a6b0bfe11946878bf31ea535d637387dd101d) (ReplayFast.packedGroup 6 0x4b3e3bc877b00194b36966865d0cbe252a966c7330e720bac3bc889ca5970354949498b93162ac436b8b2a93171b3c36e8ab280b7016c4c5524f80b6493a92ac05b24a9491602d9244a4a3016c928475580b61d527a5c05b1e953d1602d8f449ebb016c7ae4f4380b63d0a007c05b001d003602d800c8023016c0084cd380b6334a5bcc05b16f13bc602d8ef09787016c5e14bc780b62f1a025c05b0095013602d804c9763016c5d8406780b6019a7c0c54b1f012d9636b822316ca1fb2964c6cf03ea2f34158832ea58f1bbc3bf92c588ee1b12961c05b00f20034008800f007a1b12960c63b0d9e19ca392c63d0e494afe1608214a57b196c32c8998a577194c32a899880e3016c00880709ce7016c30f86211ce5397e4248e5f16e54ade2858572a567016c105910d0d26142c92752b18b263cd294fcbd116c2459494cc7cd06b94a5e1118b22a4a7016c9295287a10246f4760527b8cb2196c4a552758b2e16842d58102913b016c008889ca4e7082c1a7526b8a5e1742931c59b1de702bc0814eed834a3bca735ce6b1801241677689050c6d4986231853b0935497e3ea87d70d8e2efc17782329047208c6dd8faca4af1ce439982eb052548f602d800f001a00444a351e58e66479439b520d8fa620c439952098796381a8f4c05b0eee3d0c39b883923cb197c8d3c2e90525461e3ee9186a2cb088c36c86aa9c6b38d42c350998fae068c84c51618a56108c2755159802e139414a51038fba1bd43614bef8dee2fba87cc3230642258a87bc793107d38460cd8e10a1eb18ec6a0494d8c7a362439f87690cea366c0b582ad10a22dcc4a68b4b0c0a183c2fa50e5829a0e6a86bc2890e69421623a8596a0f31d845654d618e123582457c8af115141ce111822503ed40c64d8885d22b540be10c8faca05b152c18891608203040403d50278a4641da811c9c716b10d861f0831106c13fe607d807a9feb000c55d4fd985660c127e8cb591f8f23447604f47845a09c271dc4351c753cfe16083949e53351445e827c9e4f11943b08d029e4b3b044688f1a9cef1d842474e5189d21202723c4650e7e340a722c4651c771b446814e1d86222aea70ccadb03e62a92708c0b502ad38365458e27157527c602d800d13e137f657f8de78bd22c8a6f2cef720f22bea6f0c28b072937261e185d09b0f05dc1e34d818a96398c3e8846b08d223947034d798c461e3441b4d67898a131c28384569ac301241394d5585de01e602d8078943f1b4c50f4001864e00024e1c309138531763738c5c998f1c3c79247438e863832364c05b02de019a362c6c90d8907c601081f0927300d449c40019032000265ac0331f8d3176123902e94771f5c51d4bf994063f425f2c75921ad2f8629a8f3e9693190c5a44a878da64212541c781247929fe01a90f494f71f9481149f98fba27e253bc65b1e8d29ce32f925694d71e1c9044a678822440a061c7db0185074615281d094c70b9c8164a5f8a563f62340c68124e9295e0f09158942707549064913816a43e2433c65721ed10de02d800f001a00444af423f9226025204bc4771e75025602d800d0022003c511409381aa02ea043c05b196901e60078ff880eb0c444cd405b812a29dc03a8a630df6016c39e807514c6025453b84370d1e36042268a6680ef004c1028e8e80eb021c541823f086e025453b86f90d22079c03b807500f2024c4e488d3012e211404cc3b31bb5025e0438a83047e284c4208a870126273c42e83d714e6016c40a85e9080a299c0da92968127021c541823f1426210454380970132025453b86f91c9e1f0a043c23f0132025c3f480870d9a297c42187c8810f219c53587eb14fe1f8c4d28b61047e025453b84370132025c3ec8307010e1f0c37e86e514ae29ec11183590792391441f408790ce29ac53f87e3086e122c04987eb134e1f6418389ad173608fc04a8a7700ee01d403c875f0efa379c3bb8a7b17f61a9c733892b17c21e7c41586910b4217440eb80b714de021c2a6844714cd2f8611f809514ee026404b87c90dfa359a53fc7eb134a307c3f4823f0132025c54388431ca1219e3f48a73047e026404b8867150e210c3e287c90ebe1b3470c4867847e025453b8099012e297c3f589ad134a2e6c64788670f861b9453d846517c229fc3554be194be1fac4d68b9b012a29dc04b823f0132219c3e186fd14ae1b941118a7a94ff025453b8097047e02643e186e514f6024c539843700ee01d403c87cb0c8634f453f85f70bf22d1439a91e914dd297e11f8099012e1b3436a8c5d0f85296e19087d894a706bc6b04a13812a29dc04c80971c2127563f187d893430cbc19b8991861e032a46cc74516e9094602082508b8b25ac2dc40938126025453b8437047e1a3a049c09514ee024c37c8a828127025453b86e5012629ac53d84650d9a025453b84370dfa08fc52b85c50d2a079c3f98223142627544d689a518ea2e6c5b08c8f0d561ab43e587cd0c86191c820901b0ee6449c4c845c594e6025453b85ff0fe626b44d28b9b17c10aa62c38bf3197d024e04a8a770df21b9453d86fd14ae1b340498a5b2062025453b8437047e1a540f38a8314a601045f24093812a29dc37c8a830d9a1fc44d38caf047e10dc184809314ce1a542e28572847f1cf402d4093812a29dc37c8a830d9a1b9453d87f1134a)) (q (ReplayFast.packedGroup 6 0x4f769ed8821277e27244b49386a7b72cc45678ab9166e3cbc9ecc309076626aa401c01710064f4a9ebc201058d4f4e38287c50a0e114a401c8030fea293a9e5d3a9269a399c2e885f727a2003c1f583c908561b349e593b50fe24ecc4d28c7f1e554f2e9d4934d27a2003c32d93c907d6399c2e8842b03ce17dc1e486cd0de24f069e08b2f167a2ce44108ccf0e494ea69a693a927a2003c17482f127961954226844f0e6a399c2e8800f27a60fc29eac58b09014f4e17182f1105a03943e253d1834a4f3e0ce85d4a7974f0c9e553cd9f6642029c7c9bf1d814dd69af937510424e3c4e453cb81024ea400993cb096a15bc9d29330a797020400b801308a6018c0ab9330a787197c9dd53a9a69a005c9d493c30caa1a2c9e4800f02a606942eb8e6709c24e4a9e4c32105da4f1e14581e4a78b0fac1f6800ea7874ea49a6801708560f0c01585d10dde1c140d2800f07d61c2436683c914e64ed42fb93c19c624df6598937d27594efe5588b2b165a477c6dd8e4ca75b43a455c53a9a75a1bec9d453bd8fe62b829ddc2f105d21cd29dccab9166e2d9459e53b791d2339a9d4c01708ae0f0c03193a8a76b4e0459e53b392ca2e2460f89ad10424ec63f68b3ca75f0b8c178882d0f894eb600b845100c6140c9d4d3a9275706940ce85d6a753004c0ab85d8a74f02141fa53a582de055a42ccb13166e216457a534da69a4e8e042808307dd4e8625a856ea73f0c2c67341dd8fc21b2c0ee87d89a37346c3f5539d8c861a9a9cdcb2315ba2b2484f8a9aa7332c043218afea52f4a5c557539795aa152c5695395896a128c2cb53938df611429c8d35515f94dde30f85d6a69b0214190912b071e4d3432a868b0dfa1b949b0534d802e4d3438284530a064dda9c5d125271a4e2c9af938f92d236e433b9384a71b2bd455c8b3b16622c4c59b8aa108ca331c11180f3253e25929c5c9c910414e264b48db9270a4e1e9af9382a70b2cb45858b2b15da11945a453838cee331c56581f3156949de57a8b13166e119479592770b0d4de63f58b391afe2cba9a6d34d26f24daa9c0cb39165e2cd48ef8ccf198d4dfe59e87eb26fb2e9c795506da0da2ce29bdcb2d0ec22caa9bcd12b029a020c00b861f16b613642958453096a12e43848e1700ce06f42b78dd524ca42541009254a6bb02149b7534da6f24dac37d861f0f064d749a65373a6e62b3a9bcc3c326ef2d6c9b55375982a2cc29b9cb3d15722cc49b8c1f318294dbe1828e2aa6db2cf455c8b311e5e4524567536b810a020c1fb536984464b8296ec36525b94d9e1b2834aa6af4d5c5855365964617fc58653638cb62eea9b0c23703c94d7e6d78b2d0c862caa9aec68b0caa0c8404280170fb217442ea87e509b20e3c22881e50e0608da9adcb110bfe2c9a9acc63d22914d5e2ff8b20a6ab17a4590535386960d441b180e6a6a318f460a534f86122d929a6c68b0caa0c8400b84510a06141c2eb8537071e121435b81e4a69723744d387eb153e396c5884cbb8fc232ea9a4c4af0a0e11429a3c7e50b394d160a6817707354cfe40c800d00221f543e9875f0ec2264c5bc933f05124d04033534397320d629a0c14d0fbe1f542ea861d0b2a1634006807126820fdc1cb5341801a00941cf925302ea05dc422856f025a0c244cf90d124554cfe14487d300c64cf603384e11e854cee18d87350ea23bc4872d25321c94ce617683f68213066c05a81089aa71b3c6a98faca66f0f741ef8b4aa66b193c2ce859b0a62236a999c2210eca1a9a984c00f26114cc68958e670bb11c562b980bd0e294cbe3e287bf05be0acc37e83049e8f07f47a3532d8dfa4aca995c31911f94ca63c3883ea64f1f6418e831f00794c963eb834ea647193c375932183fe2f128d0c5a71a09218e0d981b52341010e4318042a63f03848d1531d81fa168298dc64f0dd61b0a7c8c1391f214bde23c92f68b9b1bbc2e65319875625e4863d0c706f142162d19084a62f07b45b752c58dee1e449624c518efa314298ac4e90e654c4e23e803ca61706d45945307a60e4c2a988c65b0d961dfc3c0800ea61f11f4365530d85c61f12985c1a50a6a0bc4984c00d0022265a983c535034a0bc400740c58362031215fc7c70f7e0afc1825305915621aa981c4e924ad4c0623e847f001a00f297fc011001a003c00c46b1a586025435885a0a37312648dc849ca5fb2bb46c48af0a5f7196c32c8038a5f301043f98ca70225313e0208c4ea5ef1bdc36252f58a4a1202979c04f0b6e04c2978c77b25df0c043e152ed83ba075c13752eb863e0c744cb51778ed245da6d6c54b1b5a1faa8dbc7b90f560b1a844ce751fae05dc2858066915f17542e8814d047b1384033422987660b34201832f235a08f411488af03f11a861eb86a10c8a46da155c3b311ea26f44e49195080a2d5c155923502ca4222974ccb1065d4b9e3ef85a50b2d4b962d787051cb146de1d98309103e27244e389cf11a6237c634885d06b20d6c5ab91ad066246ec0b484ff236d4b8e0ff8692a5c31d847148846a5bf28cc1bb52dd83fa0d2a7d1c6c31f461b1a96dca3f160d4b661e58376a5af0a3400752d58d961b0c37484809a630d2c6ea8350976b18f46c4873f17691aee40f8c891a6113265648aff15662a6c2648aee85630ac435d51ab855a46aa969c3130436453a968c2850729) (ReplayFast.packedGroup 6 0x39267398dc18022003c006899312aa1cfc6098f1c944f18e4365935e90070c447c043f587921b344018dc107ea289c33f868b2776392422393d127265084a0e807f2851508645785d505120e0c39a941b8f460b1a9c9d393106a20cc39a838b0fb14e4e45785d505120e3439a883119f1392651386fb1c9206941fa8dc1144e19fc9dd939310060f243669411250614d40089428a727289c33f83f51b82392441a88330e6a0e2c67c4e49a726289a61ed25306a1289e724941b27a20fd461e8a27283a370440183c90d9a508421f87051c6150869e8941d0bee0f246b992830bb21d7c29a9307071e004439c8987284e18e43e98657086e20944e48db919f6502c97f4e49a8364f441fa8c3d144e50746e08803085620b441a861b0c3e2d1494193fd010e4fdc6b98a6b096a10dc4aa863b284a25541e49422944f30f42fb83f51b82200c1e4842b05e20fac17493bb144e4a0c31c87d702aa13846b9839b24a61c1436687091c922cf45668ab726e7465c6874e498fe2269460f882126e530f6a0d93d107ea370440183c9085635645c588af0baa174403e895500fe0a241c18d73096a12c4a158e490e6a18e43828071284630f4a104e49932e01f403f83c90d9a1d7c3828e4900e150ae4018dc107ea2e2c6ac807d00fe4f442ea8383007a22bc144803b0ba210ac3668a6b086e18ec5bb87d30e5620dca108b89135a1fc46808998a8431b3433b81e7236d506e1fa8dc110060f241e193ab250217445139283106a14d400885f70d9a00ac3829420a5071cdc1c785d8944f0bc45a2807c87eb289c941844710064f446e0867f27760fd45f083c90d9a506ca14c6f9284f0034718541ba7a23704513867f2776200c1fa8be1105a20d439a93f705260acc3e243f5a7761754787815700c2469c39a877707e94a0e6e08a270cfe4eec401941b034a2f840089282a8373704513867f10063564941c6fb18ed3c3e787800c98ef5044a0d8450944f4a0c9e883f51006370451393d125062d74008800d12aa021c01e8a6b086e18ec1e4842b275e20d441693f718ee12d4a1194258e0a2662a11c011220200343668c150fd626c442e87c50e120bd44a581f3108a3414828896098ef31dca118452a75f17442ea8d7327ca4e82941c8031b82289c9e882f11cc231dc25a84b10ade4f942ea93af07e1289e1e193ab1cc2289c2e88be10a6a4a0ca11c06523c9289e1e18a270bb1506e03292569cc30bc47b391e49b83200c6e08e610cfe0f24366941b088e4cc4a0c8155071a1f6441986f91c63265c2fb8e311331507e6dd91dea837200c6e0868b1cc2507ca0d5421933238c44cb541ba83640fc1fb541f810a0ba41718e672502176403e8383029a1114a06541d801a14b4940541ba07e0faca0c861f27d550665c59417a8121742114d1bb0451375e18f8dd6a1372bc455a8b33161e426c54e541586164c62a09c5a10b2e16b4489525995ba496455254118a06107c22853938ba2140c20f9392a447488c5554e619cc20fc2a07cae1159a0c2c1bc540d858e019a84dc46521354fce59e8b3915e62c4459a91df08ca4f066dd8b48985330a44ed4e619cc220d481f861f27ee20b498683eea7174e5c56a885515194dd64cf93398bd2267281fc0831cce4eaa7bcc6431ef2477a78fc6431f0139862ea85d1033a39847334dc19e3e4fcc401933102aa50242e885f707060e340a6838f27a20f24215940d07ee466c99c808505c601f420e843f0886108403382c71b824dd481f81e70d9a1c1c9c58212a6eb079c2fb86cd26ea17dc36686f127814dd69ba93b4a783079c9e04dc1a7ee3704715540d8ba21b341f58b5b106600444c989550c7a1cfc3398b89135a1f6433087eb0dda39caa05c5a51e6d5026733841f00fd386670c8abaa807500c2eb5079a0f22b22793cb2f16722bcc5888b350e7e3c9aa03cb3116262bd47978b372803119468153fd89464fea9f9cf1f27a24fcc1fa82f105c64ff40429400a80b4cc4a01d3e50add50069fb862f0f8a210c73a93e526614ffe56d8b3116422a649e6d3cd1e354ff60428e670ba14fee20e8480a6b31cfc9ac53f5a7ee1f144008842a7e73c7c998819d27ca4fd430f8835105a4fdc9868011001a055c03193f2a7f30d8c1a653f78962141c07253f59e3e4cc40ce93e50ba2140c20f93f3a742114a9e5c7b90e12084c1e082c6a7672cc459d863d26e53c7e40193cb27663c7c1e193ab27861c14383802b08b2004421080650bb2174429a838d0fea0c143e24f1f9e3e0f2421586cd1b9217dc9bc53f18fd64fbe5d38cc69e3f0f0c9d5842b0d9a2d6c008800d0056264c4aa873f1e3e2e244d687eb0e0a01c29d9d3cb0786200c1e482f107d60b8c2ec85d102aa0e349d9807ca7db237c35453b388424f0c21585f70d9a1f143fa9379a7663cac41089c9192e4de23fac7f50fb14f2e40193cb07864eac1fa83c316b6289c9bb93eb80224fa600693e7933e17a48804a27802200345138456a7970f0c9e585d0a7cb02c49d253e391da1f429e5c2e305e24f0c3e2882d07e14f0e258850708b14ea628387c4a69b018c03283c490074d349e8800f27524f2c9e18802a797195434593c890074ea49a693d1001e0fac99883831cce17442fb832105c60bc41e4842b27964d8c40193dd8d9a1c1c9ee53e192d219ca9efc3b3158d))))) (q (q (q (q (ReplayFast.packedGroup 6 0x237c47554b7a60a07daa5ac1691a3552ce04a8a7714452e965d287eca96302bc01c54af86e22812a56c73305d61ce2a55cb5915b552a678d8adca94f08ac0f254a586622b1aa51c1fb03c952860de9216a93f1e3c1418734a937054403d53298fc24ca2a47c83f28ee1742a45c207069552064bc8ac484cb0d341328350a8db152c7ff546ba8d64cc4a36856ea8ef14bc7335437856e0d42a1ad46b266215bc31093e4a7eb0f447d789c8a79717ac1bb4f6f87560df26eac59d015e3cda629c3e116c91ace32f92d70e69064e62986b303265154384806300ca140c01594710bb252644538f2d00264b3c39b82930ade021418093f48a9f229c2708081097217540d180bb27964dba25cc14702a24f2c033419398a61acca4b86ef094612e425a86cd0a9e3dbc3af88a707861cac2b78dd5032617dc30e9437293d064e2ea816f016238440c9859902661f9ca1a80269edf153c35994970dde12c425a8c531ede1124a40856e9edf020422b806526dd153e35994970dde153c3af877b259e1de4007889d086e01c44aa82231aa5153e35994970dde314c25184b507ea1b342a784490ade4ebca4c85f709ce3dbca4d865f0e62522ca49823500ce0bfc179454f8856115c1e180630ba217643998f2d0bee04dc71e8e110c721f4c32f809b0b3a523c2a78e1d1a1e27244e3892128ee4e5aa4fc00315c238bc571548188561b34a4085f71ede000c5708adb154a386456e87ed293b2e9c600549b8e6a3dbc96b949b0506524aa4dc0670526036403e4f6f81c6036c0339005132e251c7b78998a9331744a3685d8a92f35cc38687751b69524e006889d247a01c442290159f2e2552629cc530e1212c425a86b30eee40543e987330e6a13841e1856f2902209c3e282df1fb152062ea93af0d9202c49e5d00500f5405662984b50e120fd435994810eee20e480a87d7060e347439a83c303c215bc059905ea02b0fd435991c30c421ddc41c8c530e12520425a86cd0fb218e432f948b29264054224856f00ce4f949e587310bb1405621583c30e6e176413b8137202a525659394238bd22c0a80ac7ef134e23a470e9015290e508aa49d48f0ade341406d8961133a251c4cc9491836a0e941e59142a91f115c1e18065269a1764108948da7ca0d42a45c06308ae15bc07180d91c3a417e4af894b128e2664703c3cb16c9314e1fa86b329021ddc21586cd1ae6114c01594710e1a1ccc39b85d922c6018c2fb861b0c721f5c13b81371e5a4f9404d856f0b7a4d349fc8e1d20be282c5248a8115c22bcc5938b35162211941e594871cc623ac2aa88df1222314c703505f8fd6269c4d689a5195632bc4748d21191e435482f54899a7a2b7282fce1d20be521e1e5837ea0bf38744f38a2515b62b4456a8ad915762b7482f92c917225216112948396de429270ec3091c395206377865723ea35cc68e547f961e2c949de8cbe8a9f2a145078a4d16622b8c59e8b3715722c1418882230fe2269c4d689a5195624ac5cd8b610cee153c6bd8fad06b207ac424851d266d51b60cf93e4999f15ec35546b38d6651b42fb842b0d9a333c37893b4999f17dc366937d032b06545708b2f16721cfc78d8ccf1e3906569bc87ed134e32ac0ca537da6fa2cf2a3ec62f010a14d49b753b5a6fe4ed43f589a7134a32ac60f8821032b0f84a3e4135826a28240ca8130a8fb2b6c6bf8adea8f72b845978b3915e62adc566863d0e7e34baa3ccadb15be386431e8676a8ef23a41d28bcaa8eb0f4456d547387a22b72a38cd730ba151be3f889ad134a2e6c60f8b6124b2343c1e89365244632fc8ef8b24a77b0f4456f53b595c20f849da534b8dde4ef2359d34b096a0fd43594e498c3e18847245405801a055a359c6b30d9a51b4310940508564ef2a36cdc928d717449d780831ccd51a633081e3001e077c3c288390f720bca80acadb165e2b1c18583a50fd640541be53bda8ce4ef49c85467960251962f48b24a77b1cfc6638b89135a4e3c9de534b87ea1acc6b984530e1a018c28385d916b6458c2e88157001a1e1418087c5104e37426becd7d0796417e5708adb15a22b5456e84651d2135f66be8c970fd6417a6bec8eb11ea51849cf934b15b62b7c6558d7c8d671bbc3f0877d1ae6114c41c883f00c601942ec87b90c42187c0ab8e3d0026003414c82f30d661f629a8c1f326a1518e46f8c970fe63da457054619c1a2b12a28d2e70fbe51442ce5445863651129c9c6f92725517e17482e3058d5096210841f0e724eec5a2838f0bb60694a12545d8fca165aa2dc3eb0c3e0042a2cc2890e71515e1f583ed0022187c3c18536a8ab1bf43848452a8a72c3c2ff8b24a8a318644f8544f8fca1f64a26c32306423cdaa25cb33269e2ad2a24c76917f14ee656783092771511e4898598a88b0c8410954218fae197ca1054438e721cd4273875f103e4c22a20c61b287a2ec47074f078c3e1e34783543f801a211421b889d269e2662a1ec61b1c2d30f618d8c3ca87706844f8543988022b52a1bc7e7286b1f64741831f00f550ce0018ae2a8631f5418e831f1e6d50be03e93eaa85b2c0458291df15fd4e9e04193a6984330846d5542b95aa03cc546542995d63fec59154258a6a0042a11ce191829508605d807a9f5f237c64b87ed15c22adc7d78b34a61b0bc498652a18e7e4a829c9c70508a5) (ReplayFast.packedGroup 6 0x5416007878506364f1c17087c52a07209c3ec53f1a7e2264aa80d2af16e953fe5868aab1cee2c3aa7ccaff155239dc58054e787ae4e026cec6f90d163fbc6ce53c7a78e003a6cec68b0cfe02cc1fa83c325020c6c36686fb0dfa114403180650a0e53e46ce94ff0ba21864a7387951e9201f2a73c843265e4dbc3e294e700f953fe34f94dd26b64d943f589a5183e3534a334d9da5024cf4539875f1332265c6ce8e2ea7e70f5c9f954fd8bee38baa7cce5f0df61144283868b0cfe02cc94087d90ba220bc30f8827285e1f14997800f29cf0b840f2546f8eee4cf21e1c31b0a060f0c929868b072a321c61e81550d920a241429408a80b51d49df40b381661bb405994e728de501438293931ae6018c03294f70b4a1fec2e885d9114e3cb431780131ba202143bc94f8a9f727246dc92589e2b021478a54e1a9c250e4a3f8d0f0ec24d92a7cc2930e6d53dea4c856ea9c327244e789691b72217492c94e1198e0f849df54f5a32e3302a79d4992662399c04193e4a9e32b24a77ccb5154550161fa80b328de5012a76cb2b1566283456454058fb61c149c98841238635cc03185d91072188430f87852809539e059946f0e0a00aaa37c6f9016551261a8834b06ce039a9e5c5d9114e38f2812ccb51551380e5758b091646380c5924cb584463a22610c7e3287a3aa4299845498330e941d98aba87bf16343ec43dda7963c6a0c9ccb50d5502ce059819308561b3461086fb0dca1bf4a73902507ba53a4215902507ba30648d083df15ba2ccc5778ab316462a6c3f583e10622269c4d689a518d223a46908c1f16c217bc8438ff116b245d4644853d289130660018c1887bf10ac81283dd29ca1d843f589ad134a2e6c60f8b5924b10f765428a0f149a2b8c59e8b3715722bd459480032342088c18887eb15422d944d68041189e0f7c1ee8c751a424984127849d169617bc153853d16e54096a75946f204953ae59e8b3b166e2ae457a8b130c8652fe23294bea9cf064c37e86e50df6308405986cd0d3e539ca74cae116722adc59a87611c9a36ec5ac54e78d3e50446ce93f5a9ce2b749fa94a8a9cf3f0ca72cadf18a62ad2a5fd4bf0fe1538e5918fcd15b1538656f8b2521022a72701c6431c05537e1e88ad082cb059420554dda9b23ef43f58b3915e62c0c58894db8ec2190c69954d9934a307c40e94670ec237f29dec821277a1d84a3954d789f63fc2a6ac0bd06a102d605a803898331fb460c9258a99b2b642f48ad2a6b74d6c59e540d88022b62812cae107c24fca63bd025160922064408876984331dc0c9867f239202cc37e86fb184131de0c9867f18ee472422780b30d164fdc37e86e5010208dc45386fb0d9a210ca69875f0f461cbca0685d50bee1874a66540d82a2503403d83c1063a0792610d3f71842210ca694c218ebe1dec967800f247a4c2444e8071130e30845ac54d3a65e1cd2a66d4cd287227246838db9192e1fac5798b3521862c42a66cb3d0fd653344d2543996b250e456c4c7783261bec33f941118ee1ccc39c8779114e4b5aa06c4b9028e1cbca0651c989ce4722629c31118a5534696b81e4a99f2b642ff8ad4a99b38bc59b8b1315ea119485f54c98baa176430f8e66a9130df41bb9463830e05029cacb2319f62baa96cc04d06de09aa8b1cb0d10aa2a6a059ce5f01650b561be837905aa09fa82fc14700cd3fee83d8abe9cbf188404191630baa140c733877709710a6e006814b293e019a0d4cbff13c502e623290bf134902ce9ca80b916ba4fdc0c9868b0cfe1ddc39a80b303521754413932e83531ddc39a86b3298e53247a540b38172064c33f87770e6a09dc9ca8b5d0d66113437e804f0dca1a2c1fa842b0d9a1f648e18ea9060e17dc82f809b01660c7c05b800d0ade0db4164949f0b7a04ac7a581a902b60a6c5708ab7166a2b3411183cb1aa2518c47a429b8fe6269c4d689a5135e32bc4748d2116c2323c4ae90d521c20a6c4f38a2515a22a9456c8abb172217b48c191931cbe2d2a14dc3a525b102e60c99395089a1bf4027933127ca15bc345867f07ea0a6c30d861f0b7a4fdc05c87d5104e20bc08487c51ff65222a5fc9ad297b2e6c8b254899e960bfca024ffb82e205b41a88f5986da04aa05cc6fd009e1b949f287d91c7a02e40b6810902560c1c1b6831d20bd0a6e22686fd0dca4cc409b868b0cfe10ac36685d1291e399ca5e87d50fc6021411b94bf1e96055c009829b236e0e7c7ac88ed95c22ce45798ab7166a2c44188864308ca0f2c8b2837911da25ea7acc7eb1e0a269c4d689a511d234845cd8b61191e3fec3e587cf21c23d645688aa515ba488e2329164a1c32b541e592229ff753347fd94cf0c624384a448ad0a99f438456c4ffba1c22b447fd8adca1c323a41888f5b21c224aaa66cad5161e01d458653e7801e4f9aa65caff15ee34f457254c9a93e5012a63c061029601f414954c59f0e29c2a61cb09298317a457b4df19be21742a17c61f285d52fe733808500c2052c14b81e5281152f673394770c3e20f29cad39503261a2c33f86cd0df61b9437e941108a216dc02785d10bb2526403185070bee187c09b94051c7a38443c287d9104e1f1417a934d037a0d4409694bb15c22adc59a83a513a552ee70e87eb134e26944d888e9191e21749c594610796339a9cac61b0fc617449ca9410a973)) (q (ReplayFast.packedGroup 6 0x2e2c3668bab1e1226643f989a5183e01f433f87350eee265c1eb94429f8708ac1794f2795661d8455a4e5f8166525c7f288a70bee346472f8fc30642070c84d83f508561b349b687092a1e0e54145800f0c324dfc79387eb2a1a4d7c3f589a7135a32ac5cd9385102a19caa87d36d28aa019413480b3292e3f949fe85d8aa1b269c4d689a518d234845cd8c8f102e43549c2873f0e9629145998a07161e2bc45928e9b172234f485280a916dd51f6598950b16754db672f909b04d202cca4b8fe50bb205342fb8d191f860c849af83f50d9a1c349b6947d072a0a1403384492a0b53643f59494a8fb4d7c9b685f708560e7ca3e95032a162ce2a4bcd191cbe02cc7e1832121364d7c13483f508561b34a38936f0e120a141ca839f292e4db2a81c7f3134e32ac9af938328f953769c38b2aa92f1ff4a8593d29cbf3f0c84d80b307ea53240a98e5f0e1235cc5ad800f0f0a0a2c115830105e5397e0598fc32136346413483f50d9a1c342588e5f29920534190842b1c921e141458395078e0bfc17987c503be540a72fc0b306420fd4a47936f0fa60a1479f8e5ea7e32ce4a858b2e9f87346405986cd283217dc7f292811332257c4c98fc30166426ca0c8fe5250201f421586cd1c9143468688b3ca137346433f868b21361bf472f80b306421f649f88fe5114e1f9c190861927ee210ca86542f8bee1864a6e869ea7fb05341e350d1959e2c14550830921a1397e05983210fb2397c9f8861f104e4fdca8653f1864217449b78e67050a02149b0536f8ba217542819221829a019a84dc68b0cfe346405982690d9a50642fb8fe525021764453899912c6257c4c9814d0dfa1bec4a5898721363f0e7e18996a13726643218037003600b42fb861b061200644ce87ef08ca50bc4d68e631e962e6c2f785570aaa0a7435585ed244221aa68ccd190dca426a86ec1530739426e37786f1292d3ffe2fb941d108a4c249b9889c9a331b9405986ef28e235cc45386cd04d21bc4940936f1a32114c03282170642426c30c850f038617dc278842b26fe4de47ff8acb14fa291450393d307d20f9c1dd83b916e93ffe9f88a0b14922a045888acd165e0c241f483e70e7e18f47ff8b4b0aae43729f8c7eb134e26b47178cab18d2348486a8d7f07d21da44ff8a3d158e21a459053d396722cb45658ab5277f07cc9054d19885634629b7c6ef1ae64a0421586cd0fc22d6c3be861b27fa392453b807ca6a314c429a86caa51b0c8484dc65b278e08c40074f09850a07926cecb3715722bd458983fd154134664cc896312aa252c9a88992988f09641794c219a3227ba35acc470fd5115e6a68aee87bf260438c43c385220e72134c3c301660c6c13483df08ae12d42b488070ff6114c1a787d900ca0764383821088af09a437683c30ade036c68280b304d20f7c1fa87051ae651c42ec845718421ad47344c218fbe186422a89130b391ad6134842b01660f0c1ef8d0507ea1c14a3885f71ae6115c539870708a60194453831b0d9a18bc0428535271a1ad40f18395073e1ff4a7f950b128329f45228af11666281c54e8ab5251a426a3fec3d7277d1ad6383831b0fea0c149e944578bee229c2b780db1a0a0c6c3ed8c210c3e1f6431c8457130e257c4b080190cc211947a989411736459438392cc88af1f6c539946887bf0c6c33f868b089e1f643fe925484d302cc1e1831b07ea10ac22b84b50ad236746b9845328e2176494080650a0e09a478483df00fa0a541ca839f1ea90f7e453831b0cb60f7c3ec84c10b7a1ad4317808526de07f46224f09914e3c2432b8b7d07be18ba134c5f706361b3438693f126be09a40f381fd133230544aa42698e1a17dc366834f188a09a42de861b1c564dfc9f9c75f1c5e539a9f8c31b14e6266401e803912aa257c31d8c1503ce0d4462283890b7a1cdc60893c38ebe4d767178996a67f1d7c7174d9d8d1628062278c3c88af02cc1e183f508561b342b780e301b6115c3728d9d1ae6114ca3888a700ca141c3789497267e196c95e807d14014cfe378831b0fb21304a2786b526ba18ba6cec31b085611249298067072a321c14282890502054c4cc8a0180fe370222bc3c30ade036c07180bd1a0a02cc1fa842b0d9a28049e185030892229c2e885f708ae266403e895500fe25844af8895134a307c6ce8e6926123cdc99f881c9b3b257c03f807d130e30846ce92fe88af02cc1e186cd08560fd4682856f01c6036c05e8a012786140c2e885f70892013438688a708ae29cc5ad861926fe1b3470d93f2a7870c6c9298067072a0a14144899927e22552500c31b0d9a19fc345844d089e1bf47a59253053a0e5414282891332261c016801b006e26744b0895f1296264c3f9864300824be44d689af1a422e6c65290a524c24ccc50081169b3b03cc74d4457863607f4007828b04560c041ca834704d50f7e1ef85d08787367401587051b3a00ac3778d9d01664f0c01583f507864a0418d842b0d9a1c249ba8a732a0a115c2e888a70bee1864007828b072a0e7c9be947d28ce542e66389331b1151f6597937b1c5d115e940845726ea0194539950b28fa1742a86c00f278e3d2417087c4aa17020c04087958f2a4dbaa82cd9d07ea02cc1e186cd08564a049ba8a7326be4f0c5ad8e5f0ba254240f395050fa651a2a84d391182a5252a83c5e9164d) (ReplayFast.packedGroup 6 0xc1c1ac867f11da3c1478e8e8c91db205439f8f5a8cff0f2c56d41338f0a005c366868b0882111c37286fd026620e43dc8de08267013c2db81370faa0d44084836d026652ec57088ed07562b320cac42b016603a420f842107d219fc3668e5f0de24df42fb81949cbf17dc21586cd276935fe57183a528f919fe22385f70d9a1b9437e869f27ea525217ed3bd10390bae55f81f3155103a6059841f0bb2053421083e905d6186c453861f00224fdc33f841d002a0fd421586cd0f0a44a417e86ef0de21f84365821905ce042472f84c10b6e4e440278307063603a40968d7f16722bcc5818ab7159a18f41d98db69aff35fca334e5f8de231b420f85d9029a10842218067087a0e1c2604d7f8fd6269c4d28cab16c235fc5858a99158e03cc95a443d9cbe46da17ec67f0bee108421586cd26be0bf4a8481e71ffe10f49c8949521a31fac9f78d169fff1e14033828105fe1f147ff82c685fb19fc3c28421087e110c386806705fa1f142ca8fff904e0e1c3ec467f888a019c140868b0f0a0bfc3e282c7104e0e1c33f4ec3a4a60e5272fd44507290bae42182ea9c8f00446f0c23505e5345e5788d1716022ccc5878c418a9634f22cac281188e0b1a175c0b3083e10841f485d9114e17dc21586cd0b2a0bac378937d07ae4de24e1c011060a2f4a175c0b3083e1764453842107d216540a683f513860c6c175843d00ce494c1ca828105662f4c00842eb863617dc1fa842b0d9a1c34620801106020bac1ca839f24a64fc4a3e85071bc1270e059841f0bb2229c21083e90b2a10ac36689c30e124ecc2fb950329cd270e059841f0bb2229c21083e90b2a05342fb842b0d9a1c349bf89c3073e4fc4620801127ee0c046f0d33f0f893106a178bd308860c0c03349c38d9a10ac2ca937f0e1a05342fb83f51386019c2838443285e004418093f30f89270e2fb830317a6004414089c3058d2f4e29385350f890bae14082eb2752019a4e1c6cd04b24fcc1794595829a17dc00a86cd0d16110422386e50dfa11140278067285e004414082ff058e0e7c929838701d219fc9fb862f22521f142c68595025a1d7c8688e2f103a2b348cb8ab692df27243218db919f50fa645391c9295a0042059c3e90166397a33fc67f0fb112c63ed88411cfd09a658789c3153902ce25880b304d20fa44b78fe50bb20534788939292df12c41f480b304d20fd44b7941926de0c84968496f88563f9494088a712de187c30d8bd3064237840074bd39326006436686f90e0a1bb44208955130e257c43a873f08ca1d7c681496f9fca229c2fb842b0d9a1be438287070dda4e4c01584f11d860c841ca828b03c6003c3ec850f0c321fec2b780bd17a62acc5648b2b29ba07cc4b7830918812f4e5e98ac7159e2af45658ac120f2391a5e9cfff21f24e245e989c91d6e2ad287cca85141e293459d947d24ee2c4ca0385ef077203dc3b28b7497a74d7c9c489c9103a4dec3b081f315e22c3c2328bd29fff2c94594929725c13b0e376870725021b344c9899712be4da44a544b187d212c472fc5d10a064e4a52bcf371cd112c61fa80b31d86295c1f480b30df21c146b985d907121cdc3bb84b09a330e4439c4bab8e720e443ec4a5787ea02cc75a83e909621f6c2a7c8410eee20e2258c3e90df202cc3828d7325021c1c134807f00fa51c44538ffe87d30fd40598e5f17563b0c2fb86cd14ae0fa4a2a8503250217644cc83890e6e1d7c3bb935c87d3295c1fa80b31cbe2eac76183e91a3209a4366870d0962153a761ca730b9e0f0a2a7c39f0a9e3904940899912c6252c9df89549c831f5c2e78e408a9f10ac84d85031d86426c2e785f728360e74144828f0e5e019c0bb936d0a9e507252bc3e9175617dc72f8d1901660fd421586cd1d6a295ca2a87090a064a044538999003600dc03e895f130e255403f87ed135a26946908c1f191e343c4cb861b25fe26742328e9b17223a4424a853b174524fea37933d127e4c2275ac3211d69295e1f48bab1cbe02cc13483f508561b3452b86390fae0e541cb8eed0e620554966899912c64dc44aa4a579a320fa45d58e5f016609a41fa86cd0856295c761cf4926d9295e2fb842b2786173c1cb832326d90fa637e868b0cfe2eac72f8d19016609a41fa86cd14ae1bec1f4832105223b0c0f243e9a3924d0422a85f72786173ca0883970faa0c8c87c8999007200b400d803712be252c4cb89871c62088c1f483e71c5e1dac4398e69183a26744b090a503de313a9e1d2810e664f0c4cc53418bee1ddc310861b1e921acc00c899912be252c4c384650fd626b44d28b9b191e45943e58d3c94af19fc5d58e5f01660fd43668a572136140c2e783c32136173c2fb941b073a4d0414481a300f6019ca21c1770175506e19183851332265c99f8734a683426c2e791c919f20e74144828f00ce50749a08e68a13717641c4873894af19fc8e480b30eee18847a487350d664fdc03e8a5719f2209ca6943c386420f0a7a4c621064605548cc941c975717442819455213609a472f80b3115e0a242ea81530ba2139c68c83f508561b345d5839519b25114a0d4bab97162eac160936d0cbe3d747a4800ea6db26644b1895512be252c3f981f32939492e3bb924aa13702cc72f88af051219fc39a868b2836397c05985d109ce17540a988af051219fc39a8d550d16))) (q (q (ReplayFast.packedGroup 6 0x1fac0c989a7134a29e45208a0316662b246348c1f103a208416e93f31645064e3f589ad134a2e6c60f8c8f103a2084671876114fa281c5788b0f156a2e442328e9b032634f2832c3b920c92fc63ca85f70df61bf405986cd0c3218745f8831b26d24be498f855f0bee198c3f589ad134a26bc6908c1f194a257440e8821298a0b749de87670ec229045018ab315de2c8c54d85ed008224142b980bd0c6a045a9dec56b0ae6163406d87d90ca619544c953698d9a1bf43ca85f712de4be25f8cbf125f32cd455b936916712fc6a828bf114f229045018ab315de2ccc5648b23086e0b243f88e2f134e26946348c1f10d220840c5856b0ae6169c05e92f915352fc6a8286630abe1fac4d689a5135e348460f8ca512ba20744108ce3298a0b743b08a45140e2bc455a8b250bda15ac2b985a7017a2a740208bf10c6a2412611c74716d525bea6c87ea8f2b1bec37e80b30d9a308c3ca94eb166e2ae459d8643167a1fac4d68b9b266626945b089a715ea157c2e085770446459422d846308be220498f8b8b15424ef45ca8c4e91032cdc55c8223149a2a1456793b906124ad44cd818b015222023cacc230df61bf4059879512de380e2b5857301c216f24b7c6cd1c062cd45798b3916222c9c3b0896f0801380e36687eb134e26946348c1f1c0629e45208a0316662b249b28b2318fe20743b493f387b621a2701c7eb134a323c60f89ad173617442658e0314fa281c5788b0f156a2c9465f85ff08ca478474d8d3d1722064e0c587cb0aae064a701c7eb134e260432187610e2e1d1c70153bf8eda21ca701c7eb134a307c4d68b9b0ec22d2442391df0e8a380c9df881d05b229a44f985ef21f51e5661186fb01664fdc5c594050baa17442b9879527e550162ea85d10ae6297c9de8695041a081436484dd12bd1e5637d8c2301664fdc98f86cd0dfa1fcc3ca8af1156a2a741118c4f03ce1a5432986551716264a3cac9ad17364fdc3668b4908b62e2c05986fd277a1a542ea85d1029a1e529fbcc23016617549fa80b314214fd62d3856aa7e74aec34a820d040a1b2426e8998a7df13f4a6b53dd89c601fa9e5c4e300214ed65578e4d1649308e37d86fd0d9a4ed4a7593b50df61b346118b3516062bcc59c8b1126b6536a9e1c5ff1339308e36686fd0df64ed46114e939d264cba9dfc4011c054ed637d86fd01661b345c585d10baa297c0a693b50f2a1a549dec7d3271216823cac20d040a019c26c84dd0a0201f43ca53b58d3e4ef459a8ab716722b343b094f49f7b1fcc4d28c97183e4ed26d5cc8707360ba414a4c2387ae308c5998aff161a3ef42a585f3134a26c470d8c1f1902217430985f1103e1da45fc83b505623c12611cc2315e22c3c55a84651b562d944d687cd29794ef63f989a5183e325c1eb93b5903e41e49d991df14f2290450182aaa76729f45228a0705554ea659a8ab716722b348cb91dea7270b041e3538d85820e629c4c6530caa00e29becb3516922ce29bcc01102a6176a9b8d3571a1d4db6a028b309b9b2cd455b8b2f1b9a2b329aec3b315994d2e2ff8af6a6831f7c2d0533f87a244727acc04f1eb1308e3f5876118454b465558b0d161e088c9ce52cd84462aa2761cc3d06360ad476152a98c7633ea93bc77716893ffe32186aa9fd300f401c85989c6b37742328e34870f21041c34f2d95a22a9c65a8aee9cbf26945b08cb481d352fc00c40b3816603a420f85d09bc316cc68249c3a6be270a6bfc6190c3a0042619c31b0fb1270e4b48db90ce64e1222cc4591e3a2b2a22ccf1d1fd22ad21facaf1156a2c3c5658b0118662a721c3c7db1bc103a6059841f08420fa41c380e90e0a1c1c37686f90bee005c00a842b0d9a0fd422c806300ca4d349e58f2d0422532434f944905fa000c4e4896928f10fd61fa80b3083e03a421083e9070e1bb438386f908561b344e185b30b4a20043fd8d7f1bc3187c31088390f0a00426bfd4e11afd270e07480b3083e10841f483870df251aa1c3c0e90dda1be42fb80b30842107c21588a707d243e41c389c30ff61f6418d8de10d3d270e07486f90e0a0e1c22c80650166107c45390f90bb2053421083e90dda17dc20e83f508561a7c4e187df0b3a244c6f0831b0fea2dea6f0c3d727b9270e37687070df2005c366862f010a0a544e18de106361fd21c3c0b301d2107c45390f90bb2053421083e90dda1c1c38286f907ea10ac366844300ce0e1c2d985a51cbe4e321c3c0b3083e17640a6844300ce108407488a721f20fa437687070e0a1be420e83f508561b341c38e5f1ffd43e630f84b100213ffe9c68d0527b50e1e3ef94510fb20bfc1408387288a0b1a72fc8190dda1c1c38286f90bee1b343178e5f0636494c3fa839505662f4a72fd3891c5937861e3839527b64d7c18387fd270653e4a7f92a912c903a6059841f01d217426bec73f1e490986908948c832b307c64782fd15ea2c4c59b8c771a7904ce38f8a9081d3065430f80b3083e229c008861b002e10841f480e9002a17647968061053205b40319211293217dc20e83f508561b340998261087e4d2a130c785026e10ac36684590abe3784378830126be0bcc10c825904be09841a98109025616f46be4de1826e10ac366870d0fc21b2c10c8de115c22ce4597873f271e2e2478e4de188561b343f589a7134a32ac4748b610fb2) (ReplayFast.packedGroup 6 0x1c92a0ecdbf15611e864c087a11771506e564884b16553ebe26e807c9d432b743b08ade9c130c449cf8d91030a02945cc4e07930a272a6f7c5b11681314e32286a489571684255859a97bb269c6348c97075625e439e91d6942311947048ea087cf28442ea419383261a1c36686fd0df6381c328874f07ce2b8c55c8af517ba1a540f3820d040a495c27084e900ce4bac4cb814b01ae1f6405d80eb166e1f9c188822301fa32a40208aa097bb2cf43a786870d9a2b3c57183ab0616194434a81e717b90f9e703874f0ca21bec37e81930d0e1b341f3869503ce0834102925709c213a40338c53156e2bcc5708999063e052c06b87d9017603ac59a87e70622088c07e8a9f008232a2629c68707ce381c3a786510d2a08340c982050df61bf436681e724ae13a427080671f5e314c4a5831107c20c7c0a580d70fd602ec4d280eb16c20d6a629d25709c2019c27481e71f5e1fb44d28b6118a6257c7d2831f0296035c6f74c53a4ae138403384e903ce314c7d7540781c615ca7d7cad115ba2a944a3831f0296035c11187ed0fb202ec4d687e718ea03f4126804115190f9e0c98e070e9e1bf436683e7159a2b8418583ab0ca20f447d791d791d627241bb881f04ee475a1f3c1931c0e1d3c37e86870d9a0f9a893c3ab06160dda7e6c3b317492e563239126800f088400343e78fe6269460f8b9507ce2b725cac6511f9a2d621f3ce1d0fe6269c65781a9134a2d844d68b9b0ca2289452e8aa51576088c5b2835d07ce2e547e6c75f142a1cd25cace2f0d4e41343568a7f0c8a212404e8b950665381e0c986fd1f9a381c57141b183622dd2703cb3715722cf41888e069f9b064c37e86cd29d21fac4d389ad134a325c6348b9b183e49647e6940716660c441f083a52192205aa03ce4d29c91a1e34380b29f9b2acc7e68ab49f7b04dca0746899dfa0e6a0c9c1930d121d3c37e875919a61b349d48fbd187a4954a02c0dd06e13ef62fb873d1f7a4ee43f68e1b134e017c56753b987ae2cf29d4c14d0ba93ef69dc8fbd27514ef68e08ace9c8f1f4c8e186fb1c8e18e437e86cd27794f7674d900315fd4ef630d85f71c0652543f589ad134a530c5cd8c8f071237f42328d3d0d56152c9664e478caa194c37e8e4717a64d3e30f90ea97a70fb41f5800d17a543ae5c5807e9c8f1f4c37d86fd0d9a470c30f86210ca61f5c723815522260e5c1e380631e3f13b49404e478caa194c03e807090571fac7238dfd134a323c966882b1d2742dca614e478fd6345c4d68b9b1bfa190c355882ba98611941c4cae50bd22baa074c3091e3d02e637d86fd032602cc36686950172081407483eb07da0e243ddd41d17150e265ad807081d302cc34a80b9040a083418d86fb032620ac92987bb0f6e143407487d9104e1752074d25309b208140aa8153071203a23ddc1930f760e7474985010bb11eee0aa815307122d6c074c6fb0dfa1b3411a80710f0a01f417984dd0f7643aa038c011086e01c444e89f11326261c01e8643182203a2415c31b1b560e540aa814d052a2d6c033807d0fb2137421487e3090502e605986950dfa064c4eb80b9041e0c84723934f27260534415839ca6ef0c2455e922315454d3e107801313ae4d3c1f5838317a60c149bb87830a461f129a7c321073a05349c94e47864250141ca882b90521f6205cc6fd13ae079c37d81930d9a0aec16082030c9208d45ad8bd31c624fdc05c819f10560bcc72388451ce60ecc9de4bd387920fac1f68bd296b74f745ad4bd3886e01c49a7889c8173275c32486cd1c620e549fb819f0faa17dc5e9861b1cfe20e421b807100224bfc3af87f10172261a5d4c61f17515016190839b072a05341f593c500ce0c143c185430f894d3e9a78844a7ef0e543ea91c2a7e7194437e879f13ae1cd29ded20b12c531fe60f8c7f26ca477ca29538d86420e741798153001d19261918648a6d3512c5654e47841e0aec4eb8e3102a6391a8f5d253072d2d462388428927f17542e8814d09ba019a3d0c4cb0ba11e565a8807e832702cc36686fd0df6064c32891c917e21e549848b37167a2bd40a987a10bee069430e83c316261fac23289a5191e42fc69e875f18ee1cd414486951c06083a3d0c65123922fc48d993088f2b064c3288bf123921bf40598795127e45440a981a5078647ac18d8c8722261e828f5c1a50d2a38c64eb938d041d24fe3ca81930ca21bf405986cd23d60c6c34a820d040a24fc77687a1877e494c99e84e10f42143249fc5f70ca22fc48e48011001a38c41e487eb134a307c49f814d077e321a8f5c651142a1cd43af94fc8f2b064c3288bf123921e548d99151801a01c23cac1930ca202cc3ca8695041a22ba714c54b1c091e563ca819297e31dec8a847958d9a1bf4059879492df3cfc10747958fd6269460f8794920b297c2d04881802227c48f547958ca21a544eb8e4f0e69064e0c986fb15ea1bf459d879501661b3434f94eb0abe2cdc3218ab9167a29345078a850bee198c2e085770c321874594930905921fac4d389ad134a26bc63a8d2117362d844ae85ed044645949ce851d08be1d7c440931f15420104482824f0a720bd471541938f2a17dc37d80b30d9a2fc40c98e291c0617dc4b752f98e8e47c20c9cbf10f2a17dc37d86fd0d9a064c714cb3515e62ce458887611c5237720c9c6cd0bee)) (q (ReplayFast.packedGroup 6 0x27ec57d8a711472267431d94d7086a070c6a08bcf0e9607dc89f88ad296a21ba981c0170cba4c0aa22cad913ce289452e951715b94b3e3bd86b29c4702cc9ec870f0bee064c366829d288a27fc53a8adb1642180c3f589a7134a31a460f85ef259e388c56389790bda48ba711cadb147a29d44ff8065053a17b49d295091c4535de32e84e9085235dc7a154458bee4f64a2280b3075e1c2436685d52a3a54840588572aa43356418180612a420f04a8f551d8ba20c0c03293a5040e380c3af872f0ae64c7c3f582c7068e01344d689a504d62e6c60f951ca88b4f642fb86cd0fd6269460f92cf9ab20ebc18180650e12548c2ea85d102a2139c9679444aa4753349ba90050ebe2d62a90c07b02ae1752a8fc1fb050e0b1aa8ec219103e3eb4a3955058cba13a44ee54d9863e54129ecc5f727b21d4c45753d98bee064ca3c93d9171617542e894d912a929ce2708a72a7b317dca3c83af0d9a4f645c585d50ba2257ca6cc15309ce4c529ecc5f7115e0a249ec85f7115e0a74a3c8b8b133a00b400d80370c0618143f589a7135a2694a6b8b9b183e17bca8054798cba13a48e48bf126f151160728e2aa1cb0c6c8728066a05f4014a51875f205d4f6632f81fb064240140f2875f1aa708646a953158cbe2fc40074909877a0c0c1448207058d0ebe1d79315075e242439e8ab703262cbc59a870d1de252549d093d915991a2618d92530d1124261d7890926294df659a8b390ec22a045058fb9103a36ec9be5315956e2cd40c98b2f1cee2ce24bfce571332197498a4909921225fa7aec15506462e2c639839d0c3a0a3c0064e578cbe0c847ae497f83260ebc55b8b2f159a07cc9ae897e98270f64a3c497f9502292450593b91bb6234c1554909875e064c0598b2f166a2adc38686cd182637bc54f8b2712122b8472b93cc924f01645b9892712fd4f0e3b5846b0d4925fe5a5853f12fd395e4a4935a921334b431d95130792395c41089c9139a273c4b48d0712ba21745438b271bde2a7c2af8a811416122c0da8405076e25245889097102a01644848672a43f42f421c4e57a7861d7c2474c13875e52524c8ca7302aa2662442ca87126647ca1d7c1930e1a1b3490f944518260ebc39e8ef12742395c56343af8326304c5588b2b147a29d4a22855f243e1c3c3668b212a3a2b1c3f689a7134a26c46348caf183e21742f794d91c5e338c410876d07b62d2c5ab83b3110a24bc2f6874d03de0be41d7833713b22642a6cc1930d9a304ca8e8ac70fda26c442e89a5183e269c634800315b62c8451e8a7513fe53645ab83d90c6617b495294e496a319742748b50aa3b1b340c98c13243e5114059870d1bde1fac4d8885d134a307c54c8b211a5a420456d951307925364410551b9576452455253a1a80e038c9d04c139826386aa8cd40700cd544e18d925329f9304e0c9870d243e511469685f718264d942d195130ea61754364856eaa27064c386921f288a34b46098b232a262b74a3983a5246d544e36687eb134a307ca894d2d8ea213842a384490a19304e90f94450bee1b3469687530baa1b24609863b1b8e15caa8bc9a7135a269463494d71736307c8f992af29c934b63668d2d0d9a1fac059921f288a1b34a8983d70c7626b45cd94bf134e32ac66589b110ba325c40f875f2a2a545c00182ab1575545e2fb93a4aa2b02340478408a74b17546ac8cb30ae612e49d2551387ae536605981930e1a487ca22881f0ebe4f0e2fb8d59171622bc4a4900527865362a22d4451c371b3470d5511801a2272a87c5110d49543627085470a1954262f78f98aa0b02c41a8550385be1cdaa7ec397072a0534a6d54f5a9ae51e2a75c81f0eda2d2c4398b73118e0bec0b154459bfa5114a74caa9297b17a455754458d9a1faca2294bc93d319744f45445a88a539e53285e914e151164d38cab150e535c36689ad1736538431d94bf199626945b08c1f0b82539457d947d288953963018605169617bc5b954e184421db47d654dd8446093aa6dc28900cd5366144900516da0062a6bccab0e9213f496054bf806a00cc355547d8c76269c65591b1134a307c4d68b9b255e332c40d818f1f5a1a94019851b28fa1852a5ec193272152ee65a8adaa93b0f6440f549789c2143271bc2f91c6d487e366921f1c35371e366842b1b8e02caa46c2b51e0151e62f991d2a43f487c5998193165a4d7c38686cd0fd6269c4d28c1f156a1b34a3c85f7164a17fc58789ad17362ad4a468ab50d9a168c4d28b61135a2e6c11186ab06be116c0758598a91b1b3440d8dbea8fb184c5a585f316e551e66558b01135a2e6c95789a516c22a1c5038a4514fa17042f99479288b322411186ab06be15f40c69444a8f32c045038a7d10361a942f890faa43f064c90f8ab3165651e41eb88211392325c874547996564d7c36685c10fd6269c39f8a0314f232ac63489810e4a331c6c482ad03d613f40b5886f00b2231448f945517721c743b483a504f9515628b84d29f7320744e3898118d227244b48725198e36245dc84fd055a05ac28a8fb909a5514e4d389ad134a32ac6348b9b183e1c946638d8916924abc8ef82ad09fa05ac87d5451995631a46e2544b8762101290fc6cd0fe6269460f8d4c921342f44848438865332ac634874327061c946c484fd02d60ca490f88fea88b405c30a542f83e6) (ReplayFast.packedGroup 6 0x3ad41cd819d029a514e77892ce9323060c4c88b3ca88b0c841cd542785be1f12615c6771856376a9e0c3090c7607cc726856512e54e061748396a6fb0c2c47e52d991ca0d7a921c281072940be00891008acb32ac657856512553ee66d883230fb1386e45e82d28d1351d48ef455da502267a1d7c32b1a350a3656c830b1589061657385ff15d5060e0c986cd0b82060c0c28e1b26fa2cba13fc9eb14c22bc43b0881d1f724f020c2c18303260ebc38486cd051a386c5058a4915022cd45978af30c764304593868915c209fc58884651e3627244e389691a0e36e463488e91a56371c6cd90c30b0e06342f78e030eda2dcc5668b4b030a4e7a13fce1b0d122b8459386cd075e1c245798183166a064c597863b21822a045248a0b051a157c38785c10aee3c6c4e489c712d236e463488e91a56371c6cd818d0bde21bc42888c504fe2b342b98cb301c652646bb84e100ce3bc44cc82870cbe0c74817427f913e0c2c9cf9127124202ac0a0855d00de002413f4d2b995631a46cd85788d13386c59386cd075e1c245798183166a064c597863b21822a045248a0b051a34ac4e489c712d2341c6dc8c691b8e366c8e986891622380c8618d3d17222b343b685570bde43fc4358d45109a21cc0e1817b13321eec78a8b8a8d131b3470d8b3503262cbc31d8d2b139236e44b48dc723a61a247ae899927024f62344ce1b0d121de43bd91511c5706948d9468987920ebc0c9828d1c3634ac4e38c690d9a2cd4597863b139236e44b48dc723a61c2496c899902aa2e2c921928118e6509c27080e506021a247158acd27db1cf45ab4d2b9c360a340c183af0e12064c40e88210ebe0f249ec815506462e2c7ae8f150f7634ac0d180930b7a15aa9ecce5712fe2664778858989d216229e3cd071b72330c5c88ba30b0d4efe9dc8820a76f2e8c355538187861e5c9a9c153259d4b6632f829117820c847a2873509ce018439e88af179a18740f38087278d474e27485891aed386e0c18e1a9f5b02440458a6908ca126a6a0c4651ea534ae0598d730b123bc2344c9090d1126463668d2a8d13544c8728067071e501c34480b2851b0a34a4a494d8be607b46a28fdd11fa24ce19585668af30634a84428d83264e446fe81830d9a18ec14690c10fd6269c4d689a5135e32ac63494d7183e25744108b9b103a0b74a628ccb297e15e457d85ef23e6474a2bcc6cd0c76430449887eb0042269c4d689a519562e6c60f8d41255e52fc410874b29e90a361d787090711060e0c983af0e121b342e08183165e2bcc1468b390af2253458147438e8624cc87f494d966a1d844a689c72772207a2bccb3516721d84597873f1502292421a85e91c764e0466394010a36063c4b2861517a20b64423428d8306064c5978b350c7617dc1d793531f5a2b342bc8ae1061626442ea8d590ba204dc27084e700ce051c0a5915113321dec180828d1f864b3c1e4873d2631264659a829d164e180c5668ae106162a045248a0b0bee17b42ea950914fe04dc9db89c68af32b345408a49141617dc38488af0ea60c0c059947913220e7c160830927720aac9f688d311be24842bc833124522c4405e821923464b627d6d3530bee0ebc38481931f5a1744a3884e12a313eb60c183af0bee4efc5708193165e2cd4366829d164e17b42f786050c062a045248a0b14fe35144e488731b721db41138faca77f242445753538306525287ac309205124263a9890894ff180c30285ef2a1235149df881e93230a24324951f133108f64c885da8307064c1d787090d9a170411e935f030629d4595937b15da2cb43f589a7135a26944c08b9b183e211c5a491df05b2146c53f845f117e246c27c83e105a61d1c1518f04830743d411e8193075e1b340c187eaa27f0ef4103831b0695060e9af89a71956371c38486cd030506363a583ad102d060e4d28c1f135a2e6c4d38c69129a29f45228a071666535c9578183159643fc0c64183934e31a411d8573017a03848f98182929b31a4655855f0bee1cfc3d092310ec21d9c53c8a41129a2bba0c6d4e5227d060e4d8885d135e32944d28c1f134e29f45228a0716660f5c54e94d7191253ac0c68182a1eb08f40c983af0e121b342e090f514ea28f4595937b15da2cb457e87eb135a26945cd8c1f108e2d246ee91df05b2146c0c785e90c2943d611e86cd0fd643d42f4913f96462c944fd8a7128a543d657f8b0114ca27bca294e239716018418d83bd040e4d4a5eec07f09d908f62fb83af0e12064c11e8ef117ba388c9c84bdd847a3bc439e93d90bee064c1d787090d9a2f74711c5d50ba205bc6b9857297bb056c3f589a7195648c44d28c1f135a2e6c6349445102e0eb41c48bdd164643d457d4bdd8c0618142f485ed15fe28b45329500847b4f642fb81931c464c0c11e85d50ba21384033814702964b3c4aa423d9c4602cc2fb823d0baa174427086c90ae508f636687eb27b2388c98185f7075e1c2411d86cd296a533411e89a5183e26b45cd89a718d24dd432f92cf02f62f7430185ef0bd217b457f8a2d14ca27bc55f92af10e643fc6a24bdd934e31a42e08b2315f629c489f830b21fe51f45ee54b59c464f642fb83af296a08f62ea85d1029608f2a5ac6cd0e120c9c4d39303047644fc2f48aff145a29944f79516a59f197c8e492cf001d44fe6558b2315d6)))) (q (q (q (ReplayFast.packedGroup 6 0x20cc457538b87da42bc41b8ba90bee516c00691e9a5fe10dc4cf8c41130d3c0636681330e7a3c048f452838baa188441982f3001d47a63f589a718d2451676094cca15f186c7074f018ea21d4c778831b077e4394780924f280a0d42149d46f2a12019a12cc621107904ce0c187770d9a4a0c099806300c24c0c12c873505261c243f589a5191e45142dfd37501ae531c9ba831f0baa02ec2fb861b01d6530c8018587215e2bfa149c1830eee096439a9283026601849818f01052616fc009831d06e23a3a2dfd375063e16fa149c13300c2060c3bb82590e6a4a0c98180630d9a0a4c8a2d2cf0c42397e25c85d4856f1fb44d38c69298630844d28c8f135a2e6c47489af299a25341889086852703740308293298e01f42ea831f0bee186c05d80eb0fd626945b08c8f2986400c57f902515a50966941813300c24c0c0c187770fa61f5c32f8b5d056e1c249ba80d7029617542ec80bb0c42186c398800d060241dc41682f304b2549c08342b7856e4dd42dfc0d7295d0ade03082110e1a060c36680dd2a020d449ba81710fd6175405d89a7135a26942fb80eb17362d8464790e12006160c57e8aff15521f3c50f4133a50602cc0c1813328de019c3e984e1292e1edc8f441338d9a060c15b87eb135e32944d28c8f16c226b45cd89a725061ddc2e0829d200a53643e9865d1cbe2d749ba8709040e0c0c46d85bf287a45148e185f70c42003414182f304324e2c61494c3129a0c440995145a6ea0a742e083c9078a0034a2f839f2a422bec8a28a90aa431fac4d78ca51852269464789ad1736269c4a694c2a9b31ddc802952a9cbf060c3bb9005053a1b343f589a725061f5c32e85c126ea1fc41b889ad134a26bc5028b9b16c2323c05885d50bee186c9c590e12a42409457f43c58c424f3a15bd2830306397c15b946f00ce0f143eb84e129324fe215bc777200a081ca9391c90e6a1ccca4f82b729b1549e1b1865d264a034c9ba4e5fa506549c57e8aff15a62aa472f90e8aa4f060c3bb80b30e1a54340339005053a4a0ca93952ba3921cd4399949f056e0ad4a6cc4e926ea536400695298c421752a31c83328c5549e36681830e1a1fac4d789a5191e2d844d68b9b134e17043e9865d2a024384a90cc2f18f625362a5866f2722379c2f494cd14e22532941c1830eee0c6ca90806300c20534a8990e523320fb494182910f7654962749374aa43060ca9189092a41548e059877728de019c3e984e1292e4a0c3db8838aa4302cc386950d00ce060c3bb900505120ef49d68b6d26e954761f693c5002200344cf55179612406456a550f81fa00e2a84c7d309c247a2a80c61b0b563fa407e84aaa8fb20dc3e9883d241a4eec39a84e928c7175425c838f07dd50c606f9292a7db52642b953d791f6477a9d6c2890c914dfe17381db04714d4e0aa807ea65716c42b551d381be15ba77ec14d1dfa4392755c4d909ba121a492c9dd115d216663488170be624ac1da886b039207de45581f68e570a440f2458d8faa3aaca18419386160eac5ea833103da0a8405182d528c6449a0c1c183124a1c2457a819316621b3459b863b167a2ca43f589a71956366c6e389b110ba26b45cd8c6904761cac5078a850d3e157c2c68ae30bde0e94760873d1e5e1d2c4358b73110e232442c8acf0616350c4958ba51323028c06548599c0615cc659861d01c626422c6c6cd0306064c598872b0bee24943848af5167a2ca43f589a7166e18ec65588431b8e269464789ad173632bc6348a4d141e2a142c68acf076643fc8e98b1310b234f45c891bb0aae520a8e9c3b31b122cec30c861d26120c043bd828f27da41de3e290770e6d163636687090d3e380c59885f715ea2cf459487eb135e257431d869f194a26b45cd931f154206d431b856b0ae632cc2c680bd022e12449bf91d31d06265a901c76317453b566fb8ed4932335dc9678996924b064c386848b03062ae439585f716622cdc31d8b3d141e2a143668991275a256c4d389ad195632bc5cd8dc7150e2ca4824853f154237bc2d88acf076607cc19b80bd0ad914fe0da85ed0bde18dc5b989250a7e144ca87506f8b6234124a6c63b12560c5c18c8cab236217cc6a28919129a2dbc66392029fd73f749958b6e9e531d947944d538ea229ca4a6c4310ac224ac18c831716dd1e8e1428201236d1cae0c1819316622cf459b8991137a1e8c1cf8d8916763fac9a6894d0782205c39e8d590ba202cc97593a50ae632cc3af872f0e560d244cb8d5303c93fae1cf8d89167622bc3a99479171617549a9899693070c8478447a3932226f447a88eb0306064c5988b3d141e2a14366898315c60e947608d890e7a3cbc3a4874b129a157c2ea8137165217bc6a2886b16e622f444388c90f462b3c7f5830b174a350c83782d48f47174427085d51ab202cc9d287a30e5e15cc65986c927ae265a4a6c19303062cc44c889bd15c63b043a58749074a23ac59b863b167a29345078a850d9a170458285f31a8a21ac44c88ab28fa1c3457a823b086a24c43f589a7134a30bca7a894d03ed53d60028317038e5222a75c37d079e0502a3ec7091572397c9d64983830651f40c98183132226f4797881702d60ed459d837313062cc459b863b167a283c54286cd0ba2132c5948bb90e3a365c2f68765296b071c794547d971635644cb82910642) (ReplayFast.packedGroup 6 0x2e440f6816920e22daa12cc8af106e0a249244193830604c40c9898f1cbe0fa431092cf0c3e17dc2cf8777215e02cc831870929264b3c10983c107d201f412c8efd052509661e0877704b2517c41c50638d9a1c3407287eb0f8a269c4d289af060231a46578c8f12ba53148804e5f8306263c2cf877728f9263e0c980b30262060c3bb86cd0f6e263c1e08e5f0e1a418c2fb861f0c42186c41692cf0fd6269c4d289af18d232bc647895d298a0fa4a4b9101188f01f462380671d9303642b94c478f723b241418c46a2034404006923d108a10dc97f8987005a255400d8bd5172234f487f90a5234b07b42ab8b6ea0c7263c3db81930166060c6f8c7771ab21754a4b8df09cbf060c098898f0782064c05987091cbe187c31092cf04260fa4a498f079a5a01f476480671dfb052c06c856d02f216c40df4ec9850646da72fc1931a5a263c05981830eee3564729c5d51be312e44fad3e50ae5263e0c181310d9a253411d8709131e17dc310861b259e1fac4d389ad134a26bc6348caf1736323c4ae94c51e920fa44c38963133a257c0168955003600642328d3d07660c2487f863b17221aac2ab832f038a520a4c7c777115e4934a3c829d200a0a2439a8737249618e43e984e707920fb488087eb108a10dc44092ff001a46944d389ad134a26c467983b3130e00dc4aa8cab17362d8442e8cfb1b3648a420182db16e1253609881830d9a1fcc77e89a7115e32bc7a483e90c424b3c4b1895512960ecc4fa426784ce187c072459f80c6019414942678eee20dc41e87d3241a4724831419383061ddc133898f03261c242cf861f0c424b3c1f49375001a0c043e2907701ca0a0c03182928b3f1ddc41b883d0fa6483439a93bb09c20f16274946284cf263c0c987090262060c36685c10fd6269c4d689a5135e31a46578b9b191e25741c48267078a17dc310861b104e531496794c317224f74018859f07d24dd404d94cd27220e9440b874b129a2afc57d8bd5262e42921f4c65d09d20fa21e2c77723861f4c8e4873309c213a42ea84b905364b3c9ba426783061edc0598777105a525c6ac82671cbe4b3a133c183105a1b3409881930e12263c3dc88291ab21edc05994970fd6269c4d8885d195e0f041e291a726ea021417484550baa3b240a58e1100ce06f460882c70b6e079c133812d299a2f54a30498f83261c240c187770d9a37c43f589a5191e263c72b8839107a1f4c30f862117e24faa4c7c77707d60fb4967898f271537c63bb898f1be2395ca91814d287a0a3c457861f0c423d249d04df187d60fb441692cf28f2309e3dd9374984305547298648931f1ddc802828916da1cd439b84e70f5e0fac1f693e8856f4b3457f419382621b343f989a7195e37c44d28b6103061ddc2e09283032642bc41c83c9299a53b47b482b72599064e366818302621c346f887f3134e3c1c059950d00ce4a0c98188e90eee1ee40c99375259e197c3108735238609dc1e48e1d184e53320c9c15b0fe626945b089ad1736269c65788190136052c5ae85d90baa188430d882d001a530c0c987310fb20c1c8f441938fe6269ca618c21059226b45cd8caf0e1e170439a82f30c720864a6694ed297e1a9c355851d0ee611a44c7889b117e212418b94cd11d232bc6349391074a205c4958f810e96064c55f52838fe626945b087e321c238744d68b9b134e32bc8f4d4cd272253b431d8f81143e2aa26f8c1310d9a1fcc4d38caf1e0e060c3bb9523029a37c48f4861f2506060ca0291e91e92188430f8777275a20b41cf943d051e0044422889d12aa27d618489f4a87b1cd43eb839ca80b4b3c1f683c2a75b060c3bb91e90c3e18847a4882d19b20a3c9d0c01126e937c63bb87d31be21cd42ea84e905223d249ba528397a620e28f4c183238631c45e94f0783063bf43bb900504260f047838259175220dc41c862128be4faa12cc777200a01943e98df123921cd4a4f84e928c60964a494f0783063bf41e08777200a084c03291b705063c1c8d3861f0c420044a4951a79ab2470c9ba93cf1e1d3c1e3bb87d3104e47246ac85d50972524a77ec1830eee40141448b6d0e6a1cdc27387af07920fac1f6943e8f5f1f4c72091c28263060c3bb81310f5e1eac77887530ea242bc071940727423bf42b786811ae6114c386873b0bb2005c8d38171107250f42de47af826202cc3d794070e1202cc0c18f0700ca1384a9193ec9e0f1ddc03389091c06186c9d247af82621c3469687af1e034e8403347af830604c438680b31bd226bc4ae89ad173634b43bb86cd053a40143d78def1a5a122c3bb857319664e94a4c85f709d253144b0801b133a257c4aa863b0a7d1ebe8028def2a26494c14493ad07920fac1f68b6d16b622744a487f112be00644b080f304460d4e4d28b6106bd0996006801123d104ce3ea834c82631b340c1877702661eac85787eb134a323c4d38c690ea21d4c77887ad0f5e1cf478087090b6e50141c48817073e04c400b831d03fa197c2428f0704ca20e441b8621010e5342132c1fd063a0d44927949902de097c39492828263536485794c304ca20e441b91a70bee18849ee80eb026206fc0bc85cf02961cec32e937482630d8c1a9813084cb1f5413294d981ae5494a4c543d8faa03749fc435384ce0d4aa02c7090eee0c6c0a6951321ca4664148938ba716)) (q (ReplayFast.packedGroup 6 0x26b45cd89a718d24d7c36694c51c52506c2ca89ff276f2bb45858cfb08ca2e4474d92218ec64eda2cac6cd134e31a4059837327ba132c28685d90b2a4882a02cb990d55165638686cd1b121cfc1cf85951de938a64d7895d298a269464789ad1736269c634935f165a2ccc5658a45140e2c945788b0f08ca43fc5c88d3d0d56155ca424e23802a13b208fc183074e04c49af811f1c4638a46f49467272226c442e89a71956060c9fbc6cd198e008c839c4fd18d2362465586cd0e4a0ab40b5839f0e7e26041b987a10ba2132c38e8277038e0b5c13e93f7118a0f24a8a886e9c530c6c384879f0f5602cc3668de91bde269c4d78371195631a46528a091c5215cc05e91e91b8a4e82714cb930fc6040c2554e23823e1c240c183a70f3e04c4366826b2722060c09883a70f3e047c38486cd04d624143f989a718d232ac175c73f0e4a2d5c83d82ea84d724143f989a516c226b45cd89a706e64d7c135884b14372cac5588b0b158e0c2450d484b8ba2132c3f989a7130231a4655935f2706506c6c4873f0e4a1e84425802309fa05ac38e82ad0eca2964a5a490595960ecc9e9426b8fc63aa48428bd2823f060c1d3879f0f5602cc3dc813126be1b34386826b064e047c6f48e23134e26b44d28cab18d22e6c48294671c520e24a618cc71b121c946cd8023086a05ac1568aff14ca21ac23288ab20e61aaa714cc8f16562bb457e8b0b08ca152c71493af8d560d5447e490597261f8c75485d50ba20fac1c7888109b2439208fc183023e380a135c70d03060e9c3cf87b906e604c49af86cd22ba519c08f85d109964f749c8411f97162e4c3f18ea90baa17441f5838d14be241444087d90b2e040c5ad8121023e07640ef826aa2bb060c36683a70fda26945b089ad1736269c6348b8b06e604c49af85d50ba2054c2658a5f22ba4ebc9ee89ff14ea28f45958aed16422c2c5638cfb23262d5c2f787650ec621cc2f687471a894f763f689ad1736269c4c08c6919564f745648abd14b2278c5628ac11b36362439f85ef08ca0ed438e8d451c361aaa9eec7ed134e31a442553af8e1a08ec9af88190d9a2cb45998acb14fa281c5928af107661fac4d389ad136232ac6348d21173621746cd90ff161e17bc95484651a8a2dcc355898d11920b6c694877310c649828aec7e3120a45742cb53ad8eca21ca9d0cb211616469c54c51e9a3d22c3a9c5c5550aae2e62529d35f165a2ccc5658a7d148a281c5928af1231a366c914822714a54df63f190af09562ea48e1878528754c5e5958afd18822c2a941cae515ce2af4925c54b26f9469656e8ad515a24e5c69e50c38ebe1e1421b800f001a004497f898725522552831c61b0fc642bc5d491c30f0a492c44048ed86220de21d3c1310d9a492436687eb25061c2424588ed0bee060c831924d0abe04c49af86cd0b82269c4d689af195631a45cd895d074e41bca6291a50d9a430a941c8ed0bee060c831924d0abe04c49af86cd0b821fac4d38cab18d20e9c70180b31b8e1cf47608ada91db060c831924d02621b3494187eb0e124d7c4d389ad134a26bc655898117362d8465288ed20de4c5c59594bb15614c5e92685d1099617543668dc70ae602f49f2819d107a1d7c9688bb923d123b663488e9195e23b425a9434a5071b343f589a718d232bc47485d11ae6380c476524d8c361f8c8578ba923861e1492594410b462202925c61b0342067448285daa0c704c43669063249348343f550639bd2269c634855f0306418c30d85f702621eac059935f0d9a17041d38e0309161c246f787eb134e26b44d78cab17362574a6290c3234b27fc5958adb16422cb454c8ec10e8e14fa861d4c521863c8472ecb33140e2c9455a8e5d1539430e4f38add15b22a945468e5d950e14fa1d3d35f0d9a430c24587090fe6269c4d28caf191e39744ff8a75147a2ac456d8b2116162b1c1d383a117aa17bc2f6830b066207a46a2892b20e2367a72eccaf19564e0c8d28ec1074a1cfc3388e5d15954696655938300462aec52e832915bd430e3f589a7135a26944d789b1131e32bc5cd8c8f12ba217440a84ff298a4bf48d289ff147a2cac56d8b2116162b1c59690010bde430c3a38b730ec61d945a551a58e7e1d2c5998acb148a281c56f8b25161e34f45ea90a517224692831c13120c637a4906c9a7220331a480a5063a0c6060c3d580b302621b34a0385d51bd232cc2e885730ad638444d389a5135e055c05e80e1120a32ac6348b61194a06742de91c30e121f541b890e1220247a46e28b2b196a2ac28f4cb25153a469e0da91f8a2032b6c6e28adea0c71eac05981311bd2269c6348caf11d223b480ad4cd27223b0439f946693eb0e84185871491db175409b8573017a23b44a6cec1129923b670e881511da5292482c7e3095624120c9d1990faa39fa098c1931de227d40a681830eee1d4c39e81310d9a22bc5ae85d90c423d242748ef51dfb0fac72b807c93eb064c39e81310d9a27d272fcec115b62b7431d951a93eb1fac4c7c9a718d23b044d38c69129b2d5c55d489d8baa051c9d78258897712ec2b54293801a48f44229015113909664fa85d4832704c40c187770d9a263c8578193129a1c241f482590bee18847a492cf0fd6261c01b896312be00b44aa801b0032269c4d283b3061218ec6558caf191e0cbc5d292c91b36) (ReplayFast.packedGroup 6 0x18045cc426b9de24722109c83d0b2a1ddc4b9826b1671010e08f8b272846047c57083a5166a2cbc31d81830d9a010ca858d89137a26dc46f8d071b72239c109832916220a9c42c85958d9a20f43af8cfb0d4e2bcc1118709156d0a9e6dc8d0711be2b8465a8ab7054e17dc425421380861b3408f8b2f15c20e946c489bd136e239c6dc8d0711be542c59a81830f3e084c1e2859510b317dc50b884b96222a0450586cd0e122bcc2328ddd085a330c90185868b2b2b841d283cb0622407a1e2c7e31d51084e02186cd023e2cbc57083a51b1226f44e0885d136e239c4698c692a1610ac5938183079220b410982a70e1a2adc5068acd1bde2412153c3c908562b841d287090baa380c7de4213830620b441483c910962b82021c11f164e2b845978b351502292450581830d9a2ce43bb821306522c441e285f7054e20e43e983cb062212ec46e890f127a25cc65a8ab70e122bcc2328d3d1722330c2c38f530aae08945d188490086498225dc3a518d223a476083770e7a28ca153c11f030639cc30f85f706522c443bb8b27165e2cd45408a4914161b3417182e909762374479893d12e632d455b870915e641dc2328d3d17221cf477885ed1986155c9c7815b044a2e245b78f61179a0a9c6a244bb823e060c73982e905c6187c3bb8b35165e18ec6558c691b8e3b0439e930d097641da1e2c777107a20dc44e87d31de21cd439993bb0b3e0f12109c183023e2ce43bb8b35165e18ec36687ab016616544b98a1b0c42186c4168e73259e21643868213280e35dc529ccb300f9084e3d58621259e02cc1e0821307d23c1a42ccb110f721eac366870915e61194661821905e60a0c98188589437047c59c87ab030602cc3db8df0942f32d455b484b90962b3498f8905a0322a7a425c8f311ba427c1858a9f0b4e31e22cac7ab01661edc3bb8ae1074a32bc47483e9292e16544258621105a39cc967899910b22adc5068cb3159921663db87ab0166525c3848e030782311a425c3e901661ddc72945958c361f8c75485d5274a0f247de457d96022c3c3f5902d15bd14fe4d28b61135a2e6c4d382230622285a1d3c311125615542ab8ba31732180474d426b8f421d7c41e422194f23eb4530413189fa0ab40b588ff0ac2216208fc183074e09ac08f831b02624d7c36687eb134e26bc6558c6913022574110853f272217dca6286210c3e170428c83eb28b64f14613453f8442047c1d3813126be4e440c186cd0fd626c442e89a719564fda175c5e91611088608f813128cd047e0c1811f074e09ac18d832902624d7c36682210a7e17dc17587090fd6269c4d689a5135e2e6c5b08c8f12ba53142be89ff16562ac4585822326661aac2bd899b0b060c4c18a859485d71b343f589a7135a26944d78cab1736323c4ae82eb298a27fc9db8b2a8a7f08840c1811f074e09ac18d832902624d7c366853f0e121fac2be89a7135a26944ff8a7516562ac45858b9b16c24ccc1118dbf0d561d7c2bd883d13360f24189831506be165607b89388afb1b343f589a7195631a46e38def06e2371229fd4711c050bae6e38e028443060c08f826b065204c49af86cd165a2ccc53e8a45140e2c9458787eb134e26b44d78cab173632944ae8dc71c06122c3848def156a397454e8a870c0217f40da85ed0bde15cc5b980bd16960444110857d0d5509ae09886cd04d6345c175443d801e00444aa42eb8d9a060c08f826b05d617dc194813114350bae21e870904d604c436682ea887b1b343f58183023e0ca4098843d134e31a413583a702624d7c9c8859528350ca630d937d20c509ae36681310306047c5298709249a157c3f989a7134a323c245826b0bee3b544d7895d135a2e6c634935f0b82506c19489ff14ea2c845638b570e7a1d1c059853f26562a62194c7f3135e25744d28c8f0652269a135c6cd14a61c243f989ad1736060c1d3837302624d7c135875f120a212ca0e8b2a94a7060c08f924d074e04c49af86cd22ba17dc52987eb135e25742fb94c5134a323c4d68b9b134e32bc634941b297e38a44ff8aed16422c2c5638b9108ca34f41d98b570d56155c3a391bb290538a63f589af12ba17dca6286210c3e269c4c08c691956170439f8ef507d639fc3ea851894a738a43f54595936221744d38cab03061b346638ccb20e510f63f589b110ba26945b089ad1736269c6348cab165a2ccc5658b2515e22c3c954875f21fe20f41e48e290bfa294a08fc3a702624d7c0c186cd0b82047c2fb882d0b2a0c6c21e87eb134e26bc6558c6913022574a629467272214666638d890e7e1c9401184fd073e05ac15683951a8a09dc48c87190a321c7221ec31b0306209c416861b0c42187c3d580b30f6e1f64a3484270022380c28687091e02494c140843c8b2b060c08f861b0bee04c436685951436345e38482eba8ce1fac4d38c6919560bac9c84a1b8fd6269464789a718d2345c1c4931721a21cfc21a8b57157d16560c1811f105a186c310861f0bee1eac3dc879f0f6e0e9c098935f0d9a17042af8de9134e26b44d289af17362d84647895d0b2a122c3848a1b1daa0ca66348cab26be506c9c18d89199613f40b58c691b1232ac39282ad27065314194886b1582241c90f4ed599564d7c5968b33159629f45038ab5161e4e0c54385bb03e642f43a48ed48b2b26bc4ae89a5191e))) (q (q (ReplayFast.packedGroup 6 0x1cfc3b08d030d1310ac7eb44f39bfa010c37c8b9d0e0a1a7c714935f0e0e1b3463c9015136e307c34484f315e2537c8ef44f389e65192344c689165913ce21a87df0e7e1d846638e3b12ca25b401a845b08c6117c5e88bb3122a165c4238bb90e3217a42d681cd155e27ec56c84f3152d31e663c838926be34ac5988b0b17ae4d5c6994d2b886a1a7ca33873f0ec25004a614c79a6be2bec57b8ad313de29945168ae515fa2c145e685ff080243044e38d2b18f138a65698b0115fa2c145e6873f1fa1248e56f825f1569150639f8cc71a0625943b08bd11af513ce7f88feb09e6248c2a04df1802a040a6e3c3e115a536062cb8d7794be174268bcb130ec22c3a63cd35f19f625cc5cd8cab1396207ca1684351e55311e83c8ace984f2bc43b08af497af4dec5984bcd96021d845824b9d808621043ed8f75106e1e5c0598213008621043ed883706521c1c37c87050d9a1d7ca618b9d26be2f3418894cc973b4d7c56e8b9d16652f365e6854b17464e5a5e6c9010fa22e6c4728cfb1e592e8e572826515512e765958aff161a2bbc39f8435062251b2519c3112086459250dc311074a3b041e590c6942f2acc55a864315522aac9258aa2942b2ccc65a8ab492ff018c276494f961e2e1c54e492595b22b548d38a8c913b0b040b8806690b321145ea923c907b100c20282cb02fa2f5a2bec4fd1f750a6e563863b1591064e359829b00f9060e27389dc81730c4490440718fc64212021c0430172064c0c180712929060e0c1804310b2064e02180b9166a060c0c98687164e508c37d8af30c362c442328ae10dfa2adc2be8b390c86097a415c64304c9064e0c980b929291e7e65a8b34832702e459a818300861a1c0c98b390c862b8437d8af30dfa2adc3cf832910551e7e05c8183166a010c34381931672190c57086fb15e61bf455b879f10570994588479f83061e7c02186870fc6084c754426588ca097e65a8b9d22c9064e37d86510eee1d3c15b8695107a0f1470193f28173010c37e86fb03061b3412f889d0bee187c310861b00e21fac4d28c8f10561bec3a78193262a0992038c1830c36188430f86fb0dfa1a1c2be892500e202e4669856b0ae6037c2de407183061bec37e86cd0fa6195473f8070924b060c34387ab105a391c05c4071801a01c244ec043113a097a482cb8b00f522760c1885991da216437d86fd0d0e1b3405c86551c8e22745c583eb07da01c2476d3a919a52276329865521d5216632887770e9e1cd42dfc289115d167e32891c884bf060c12f80430df6186c2fb86fd0d0e1b342df88591056099e32887770e9e167c13394d28afb186c32887770e9e15f439a45bf8306097c02186fb0c3617dc37e86870d9a1eac3cf85bf1056010c36681830d0e1bf437d825f10b3186c3f58e03134a2d844c78e1d102a1c54a788aba8b7f186c310861f0ca21cd439986b309d215f43f59375134a0034647828328de16fc50a457d9c06285212fc0430df61bf434381830d9a097c8e187d30fc6216441e875f0f2e1ddc44e883d0eee1f8c2be489d8d2a1fac4d28b611e5a26b45cd92d1134e32bc0f38e031c3a15cc05e83331596377456448598306097c8e187e300861bf43668859113a15f647687eb134e530c47494cd0baa0c4409b857d109523b61e594cc913b060c12f91c30306010c34386fb0fc61f4c3d586951c0638740f386cd0fd6269c657889d0ae602f419983cb1575227636680430fd626945b089a711d232bc34387d30f561a540f386fd1c3a17542b98137017a212c19994ef1575216602186870306097c8e187d30f561a543cf87350e660ad40ea84e928de531c2ea484b95ba0e94476457d934a2d844d3857d0f6e152c4cd47b795a64b347b4457d8afa2ad43e68b648f5f21141d5923c856f1ddc3a7811e84bf1b3402186fd04be1fac4d28b61079253341888359252e17a415b425f80861a1c109c5d50ae606749f2411f8ca24eec39a8a130d29010e08f81830086084c739819316720fac30d8b110bee2cd4597863b15021b342e087af06361464447949504be02cc285875d24a6490a3d7cb2f16721cfc59a86cd159a4d745ab93f1137a341c6dc910b10962ada0c9c7af0f563bc40a681928f5f0a3c3c283eb17e21ebc39b423d9ce61e141f58f4927b1084e08f818300862cd4597863b15021b342e0823d23861f543f18e6f1716084c3d5879f01662c9c4bf8b390a32223ca11825f823e2c9c12f8309159a380c6f78573153e02f48d34519995631a44c0851884bf047c5938b350d9a1edc2b98e031bde02f43848a9f156e06d4079822322f647e211ec11f0306010c1f583ed22a21e0c11e8ba90fa61f54a4a818307d60fb48a887a310b20c245668b8b0baa17445ad814d070613640338201069634c412f8f0890b3060c1f583ed22a21b345c585d50ba22d6c0a68383071e136403387b704024d84784825f06951ede5978b390e7e2b349ae93f1129e3e9a3d1c4e7124908f608f8b2728461eac059818310521edc08f804307d60fb48a88b2f166a08f442c830706122b34a0387d9113a19843d1806709b217423d1c3bd0f452276213842528ad21661f583ed22a21eac11e8b390e7e2e2c2ea85d116b605341c1838f09b2019c8db87a303f62b349ae89ab156d08f62739479047916561888d80842718ec10942a78aae) (ReplayFast.packedGroup 6 0x17b47298cbf1e4a0a944e388e9224d44ce8998ad915aa4e5c5718ad122bb0f5c49151338006397486490258ca21d3c3478691282208240ff92568b8b1f6c72c88410b89285646f89210c862852673c14b0175121ea66827f14fe418c243902519ce16d41b3880f0fa61f5495985d5026e17a45948aaf074a2f2ca5c8cb499cf09fc53f9063090e409486385e916122ca42a583a50796339c6c983110c72190c46f8b250e9e475a812cad315f62bdc58283d1197e272446f910b0b6a0d9c40787d30faa4acc812510b9fd62b4a243d4cd20c629fc13f800321a216d41b480491d8e203c3e98e5d21921d3c6ac859f0d22121c10484c70f4a1ef439a8a631ac1432670e83a521d6205ca6185e928ce152c59483cb0c86248486450eb937a26dc60f84f318ee483c59d4e5d95f6397457b50d1a17a431c2f48ef5851a0e944fd8a3914e22b1477a8b28a18f17a454b50bd95f62bdc5828abf15220f448508fb3197d27861b389e0a1474e8c41f508582f2065c0df50738fb2075c3484feb87963faa831c8411eea2ebc3c29043a79e0fba816c841279e3dd27f5cafb15ee2a4480c8fe39932364a6c8c3111b213ef646f8311179624841bb8c4303a2089c1b04fbb874a0c2c7a44d938622364a780c63b11ba238446f892b173627242aa85572786330c74c8b989deb0f447a44a7f94fe21047ba87db17522ebc3c2827f1cb2240440583c90ebe340477a83651e013ea6188810f19693c066fe935f202a26f44db88df1b7243843db854b11fa0c445528dbf0da62b6a77aca7f10823dd43ed8ba9175e1e1413f8e5912021d7c680935f1dea4052480c7db0b5222040ce81a11202176a77ace1d07de3bd40ce84cb0bb53bd64de89bf12422614737854b16162ee45874e6f95fa2ee45804a7f9cde37f453f89fb147229c457d8ad916520f441d28ef5158a0a340018f4906d22a5a77acb2906ca2abc65a913311b929fe77a8e6f1e0217a453f8b049e031f7c1b385410baa16a4489859a9c1338245694ef59cde37f477a89fb147229c45908afb15b22ca4584863b07a2152c7808ac5051a3e4e49082aa9e030d9c7804ef59f2617a477a4f9386ca0d9c76ad4cd0bd23822737ced51cdd364615588df1b213d260638f099f520aaa783c6d12a1539be7378ad916522c8c590863b074a2bec584854b0baa04dc18893e317953c0654b8ce7862224ac46e8dec94ff2b4c4f78a65145a2bf455f830b07a2175409b8ce7263223a43a4874b138e29fc78d4ef5a0922b4c57b8abf06160e941e88cbf138e23a480f4e6f9daa39ba44ece3b069a0d3c9a6889c9dab09fc3ef880f0b521502754cf931e3539bea6694c31cbb175409b8e469ca727bc5328d4511322c14a6185ff1e36271c47489c91a0e0f4472985b51aed394ea618389299611943e790a30b0d391e2f48b0507960c4468883a51fc538ee058816f01cd38a61b4880e9c132c141e58a910f6e32648404db796422ca45578e77164935f6188912c9aef2c1457b8b9d152134ce5698afd15ee18ec5d14d2f96422bec5948ac5155e2c9436993c09a571b64558491596422b64575863b122933b656d8ac716622bf45908ced153127464e892289a170f2c7044d0395a62afc8f38aa898f300344aa494185da08e2480ca5f268118ae32a862a8af352ac5984077863a01da21ec2bb057a0d42219c00d087909fe02187050df21c1c027827f1a0210cc56e8ab3166e24042bc9365000604d4a5483e10622272446f9224920337f4219c27f008634043828707009e1be4366843315ea2b8c480857916261194a198b13157204d46bd831104462a844bd80f322d12406021827f1a021a7c219c27f008634043828707009e1be4219857912022b6c9ab8003026a4ffa480c7070df21c1431d894115aa2a945688ad908ca17fc4808d0e9283013c001813518f225045758185279a2a3a63ccb0915562a4c8408bb3993232d24a0c3d108ca25045448aaf06224a6a5cec5ff279904d607083670b6604d2519cdbd06bd27f66ae80f325b225124b6caab15820c2c6db494188ca18ec12f484783a600ea219c0430e0a10cc42394cd0c761c1c1c48915128253042a58ba292830f44a60892388ca342a48acaaf16122bec232854b146524066dd916490fb21f4555484780861c142a04801800653322a0cd770fbe504c2ea443380861be49c8427f80861c1c37c87050d9a4d7c5ce843310021eac059827f15ba2acc5958b23166e2ccc577873f074a34bc760950b1592270421a885d15fe42045a08a9a89e751fc3b0943888672e7402186f90e0e1b34279827f15ba2acc5958b23166e2ccc39f843326ca35f2219c7df0b4a10cc56483ab03e625e488389bc88672dec9438a9a84ff13cc5ce80430df24d7c38387050d9a4db413f8b3b1e5e15e45898b2915c62bd42328a85149a283c55c8d7b0a820c444b98b9b086610b44808cab0aae17bc4da45799aee4b9a13fc6cd00861c1437c8707173a13cc9b6935f0b82211c13f891515be2c3c59285ff2182000c6f08b0f0bfe119455a8a7d148a281c54e894113fa10cc4b289b7150e15e42f78cbf1a8a27246838db90b0e53840788872922b170436680430e0a1be43838b9d09e64db49af884704fe1cfc3b08fd1122909fe0c2827e922b2b5467d8b9b13965032423d2e708b6211c4918af0908f)) (q (ReplayFast.packedGroup 6 0x391e1d28b05090e17dc57b8f1b138e23a463489c913de2bec53285c123e6205c2f784ff10de35144628899074a237c58283d1145a27bc57d8e4706223ef462183771b3e07341b04ba38fb62bdc4208e851fd617ac5d1426984d2525250bc6a1229d0a9640480c3102509a698c82a51bfa533413486430c761f2c1938a1700061c1c8688ebf27224094a3250d1864e434250bcad315ee2bec5828003217a0f4475f892315c909a699f86210c3e17dca6688410fb6190c31d863904d2285c3c28f6305c64d549a1c6f9202233a63e38ce90f81285e42087db001a00440078993142e2552134d341074a09a46819354a68317a4817533f8c42187c31d863927322bf46998d038fb6340c7b142a5854a37f299ac855154134ce00680111a653d8e420878510713afe2da80490e163d8c31781a303323afa875c563066143260068011001e261a745c3691d4934ce007899e909f376c19881ed109d0a9615293189a171944681c74f277525b657383a112d92e0e15e87c48bd71c142da8e58854b53342fb830b054a17aca61854b124217a44e48f1b165117ae18585f70b822c145328af715f627bc78d8f2507a213fc2f789c9138e248463488e90aae4e7c84381371a8a176444c852d028205ec31742a5854a187c31083270bd621043ed877710722e0c50b8d0b061623f42f489b7119e40bc5908b57141a0b8c39e8aaf0e0e1f025c1cd0b074a0c2c47e85e9119e3a2a2f5c8410fb61ddc41c8feb07de0b8c2f58a17a022099a2f5cafd0bd61c1c3828d328bd71f043e3873d19d23b1c68142a586160c9c50b90eb202a000c37c90d106d2432418590eb202a0c9c5ab873d000617045828bcd054a17ac78c81370fa617647f2868e942f17dc3ed8841142e1be472c933529860e94185854b11fa17a473188cf08ca34d45c153358df2202c57b8feb20220da45d152838aaa11a47314e8b9a6a2a5a50bc30b202a26f44db88d311be36e44908a171a17152ca614a1791ce21041938a6515ee27bc5808afd141a155450b8e8b1d8e4a0c23286d12552330c3b18d0aa667227c6215323855e376a98cc48729293ef61f08fbc9e930ecc7a449b58da626d2434c76910d1284636a8a10a62f0124a504863811a218a627c6e1189d1ac63f286b0a5531b4495453158cba50826bcc7e31af14c361ad80f701ea4d0a900c6d32401249e7c38926936b48c44da5307a8d615aa29fc6d70a7d1a8601986a0a5bb1b742dd5235811e48d274ed2311d394b663e69376a53f198c9c34e6b8da639aa677c20b19dd34262358d08936748c44d94dab863636aa431c01d10c5077632d81dc8d6327c4358529b84464a7a930c6cf255d475636c91d4a21f0c6c887525f8da65382761c0651d85495e3ef9412a4a3005c991524d8c864cca925c01724bd0176185805c9dfb1e3c77e4f6f86163dba90fc1a528b5485618e92dca1130b148444c518fc23142907c7d3266943de3f090f697df1f945f74f458cbe3d12904c373267d13d627a9454a3af14c49ea5159810a4562269c4f509a52f963278be4a39b20d49835123883e48521e7c3cf035e450a850c08d011e102a43fc92910fe15fc2fe84d69fd31d94113939c9dab17fc75b459f8e9e167a04fc09f05a93af65758abd21422a3a2f5c3d116b217ac9cf4e8b95ee364c5484e098a56131a697cd2f164536463e4852901c929fe44c814092033af457b480192022022243c27f14fe121c3ef8e8b1daa20146c888410b3603ac400805b06ca0d9c7048dfc9b2335646c84e099c123fa45718adf154a0f5c1118a3323bd3fa677a85e9249938267048afa9dab09fc53f88011d16016c24387df101216a48bd8901243e0d941b38dfd1dea3b5492588df22453bd65948aa1223a2ae45d9901890033a2c77a880510013bd613f8a7f1fd2409424387df101216b4480869f1bfa3bd45698afb24122a42480c7df1c1e3dd45d4878512013fa624387df0b5209fc4048801908220026c8c59b0ca21d3c3ec8691016e075c7f448019d16121c3ef859b01d636441b488009b231a7c77a8ad313de29945168abf1b8e3642745c27f14fe121c74591d7239a45ec75685ad009a483c56c8b29249b2c94a7189c911be492e59191a5248732d4557521f95a22b7c5718add234a2a941eb86d929f6477a907c27f14fe121c75685ad1d16475c8e6917b0bd22b4c57f8afb15222c14904cb01074a0f440da93d6a3af121c13f8ead0b5a475c8e68ef58bd22b6477a8a96a407355413951d7890e29fc13f8ead0b5a3a2c5698aff15f62a441d281b5239a2c1481283d127ae2c028e6c48704fe1f7c8e64d9f8aae367a831c20524a140968129062a34b082c1b29169a4a244ce13a8271060208e2891c3d1074a23d44de89c908063b0440f82f50e7a448a415ca9d151e20ac54450a783ce376a831c6510e9e1a3c3489411214d3eee1b488129cbb1d6c3474e5387a23eea279c7b319fd121e6fe913320c6121c53f827f22f6394c56c8ad515c617fc2798bf32349394e13f8a7f090e44cc8318e5c832b2bec57b8b0515ca0e941e885ff09e6248c0ca89c70f9e26dc47485ef0bda421c7294e5da2f639742f48b090a960c448b4517b8ca21d3c3478691282208341029256a267121c8318a7f04fe44ca8b4cb2909e62c944cd89c6854b0e9457d8af7160a2afc1e885ff0bde) (q (ReplayFast.packedGroup 6 0x13e418d8c2104d61f6c77e88411a02337c5d4862127d1308618d865f0522491499d8779001e054c1cd8d5324a509ae27c87e9032a0c6c13587d322ba1cac78a87e9032a13e418d826b0fa645743dd872b034a3904940472b82aa308439585da84d713e422287e9032a0c6c922909b04d605543dd8e9f26724d0487293d1190d4d0692a84e12501426e3f4819509f2491418d8365121209ac3dd934126ce49543a884e121354d060aa831b26724d041a48eed115d4d060aa80bb1e6a2e2a99cc0d301f602ea135c7e9032a13e4922826b26e949163bd828f267509ae27484f90fd20654453801107ee09ac0319512a2bb337c6bb807d00f6340a7c9cefd001e4f147c950e582aa0c6c929834709c202ec79a85da9d3f523410882c10c911cae2709252888b1fa40ca84f9088a1f6c7fd84b110822ea461986530caa2414006872a920b1884482472b8caa194c99c455d8eb23a7a225c6510636081439544458fd2065427c831b22ba1be4222844b0aba1954922815521ca444c3ad820d077a4f44a2f87baa48b19543299374a1cb0c6c5c581551e6a36ac1a380ba8abb40d42ae8017040a2f1c03183bf029a4394643828b07ee020c27693aa8abb40d42ae8e96a06b01841068bc69d2f494c033814d1b55112e22284f922ba1be43f4819520c63a5c2ae87d30ca6203c2dc93410896151c10592451e662e2c01e4e978636494c92a834d041a38ec6d5455d8eb24dda222c4f922ba1be43f4819506ce434483187591d2e2bfc57d8b05160234444e48db9088a1a3c34b87d3041627849668ae508ca3272222c503088a157274bd0450a961fa40ca84f921a21d6437c836720c6457418d93770fa6203c4f0937926fa2c8c5929035155e2bac1eb84650db23a5c7bc537d9bfa152c1eb892307114de637c820b234a049462253778d1e140c222928126e94db62a384c2a683495499fc759089639e28aec7e9032a13e418d86510df242ac3a78bf10d2208148ae951324a650941fb8eed1209457622584e1088a4a044cf899d132e261c4af854b22b943461b390d0a6471c041b292b2a1a30c6c9299255069a083406e80669c8f1a540598690909f1f6c2588841175225f497f44f9a98613e46f3884f0fd20654723875f21a24c8c59487db096221045d78ba90c4240ba991c75f0df21d8481a8b250e9e167c3488bf10e661cd481782b502a62e8c99e832323663bb40d19442a2d30f2443ac84110e9391e72389c921a21fa40ca8cc116521f6c8b45319a2260a52629c46918a5391e27c907b1c8e13e43f4819522f71f6c2f49169896221045d4897d205d43e63ed84b110822ea44be922aa04b1f6c81250d18bd213e2855c6f904d1391e46f84f90a9617a44fd8a3914e22ca450bc309142e391a812c4b110822ea4422897d8c421b8e1f6883a89f3213c3f4819515fe2afc57d8ffb160a25c47fd83b30df2234c27c8bcd0ca21d3c853869089f32bec7fd8b05080213e48cb8aa889f33fec5828401138e31a42f685ef16ae234c33184f90dc60ecc99146e3847636e468385ff145a29944f787e916e621bc6a2897d13121b8c3a684651a7a32741128d9e89f33fec5828401138e31a42f685ef16ae26046dc88d30bfe0ecc53289ef0cc60dcc2e0932310de01644628989123e1d3432192e116924f0c169846909f13fee3ed84b110822ea475f8d330c423dd27f5c035006200cc7f34fbd87da3e4a7d8cc791f2610cc77ecefd064605548cc4f9382a60f0c7c94c7987d64f141f6801118f13e4e04086211f262412714c5b50e1638a27c9c4e926f13bf63c7828f1dfa1974274873a9d7f0faca8e4d7789ce1de466f8bc100fd213e7fd8d77109d3aee1918eed2226361c05d484f8d3e530c75d8aff15fa18ec1d98afb145a29944f783091a220f5c723810d0bde27242aa855711a6213a75dd3911bfa152c31d85e913f628e45388e469d53208440e83c90ebe395a723c30907ae3e4a6bec7051d7535de3f481950fb6285625888411752285431090f9001a4f9a681d3411a652e8e274829100f5285642084b11eea4f141f693ea922b03dc07a8b4c89e7082c8b44387836a364c6c191f8832b0654a4a42698ca242aa0cacdfd299a0e1c13484870bee13cc7fd81950c764d5437c86430c72245488685e916523ec455749158e7a1d3c7928b3a89e7190c24385f70c3e188427985c590821f6c74286430c72171448a8b0f1a064bfa48ac8410fb61be44b587cb0c722454681885b1539245642d922a8b8b18ec3e6863926be2ac433f8777196a12ec46e44f38c720a6c5658d0310890e1e6fe94cd04d20e1c27945959c4e2a4a1c3c487070e17dca61854b1d5241121c3c841090e18843ed907b1d0a24541c388410fb63a142e286f916162ac41328aec870f121c382861f0c4221043ed8e85103217dc50a8f63070e003400783cb006e00b400d859525fd28568e68ba2922b285433185e91229285642087db0e0a28543bb883917470fbc17187c10e7a3b044de8d7d11be152c8704a158cc640544de88df21c2152c1888a1489e709a455f8ba3032b2bec24385c11c8e2bf437c81950ca245ec3a7859f0d1e1a44317844b088208141068d770346066403d806706ce16d4068812e832b1be458285f71e36272446f8f151fd60d9c65a9063155208e475f820b04da065478c84f31025) (ReplayFast.packedGroup 6 0x18c78853eb8dda1f7460b868f04aa1e644054bb1a71a021c5d886c29c0f1c5c703881ea7d30c849b153b59716031437687dd27824ed43bf86c108f601fc1908bbaa7b72bdc6888afaa783196432d9374a76b031437687dd276a34348d9800ea76b2e2c06286ed0fba4ed201dc03b007a1b1a9dac5d10baa054c9c6842300792d3e23d8b4e890f00440078486a753196432d8486a727021404193cb0ba1492e1848ac6a1bb11cc92542318d8608c40ed90dd25854e363638d550d814e26297852b0d814e062ed8155071a34ac3ec4c27984e2bba9bcc321271a0e541ce82bd27f93d268cd8f4907ed4dce3218718a67f137428652b19afe1924190807ca487194c32a807c9a57194c32a807e8f2b3a043ca844100fd33561918cd497d32fa46958aeca34b09dc179519d96162bb4595922315610fd61fa8b2c9a5734ac5955135904223464688816a0170af41cd4f79860a0acc15e83949ebb0b0c10a40c381862b3a7a4c2e30f8d3c6600b8fc09deb2e2c1458281127e01f2759ce5d0d1e14140334801a38a1012135c3691e31031613587df018a186c420832910012f365e68afe9d63281c5228a7d16e934be4ff8a3d14ea2dd2243c03d00721682073c7df0b523ac2062c0c5090e17dc0738d2e9d1f36f46874d2f8d3e37f468789c911be2d442f48d2e9ab73bd45714d2f9b8e1eda5a8d24315b1039e073826b018a121c2fb87df0e0e30b42a083650b520134279869f1a1e2d445e7d101138d2d4668789cf10ba2d4457d8a911c4e2b4a5a8c04d09e63a0c89981e71bfa17a4590863b179d039e13580c5090e17dc07385412866000c7fa93731549150638393a481cf1a7c7a48d0f139e21742f49378818b0314382826b0b52039c3ef880f0a820c6c02d83670fb22d44922847508e21cac9ea8fb90cc217dc30e800f03b234bc1cf92530a8e402c2158d5b166e2ae459d8b310da6542a697c31b289205346bf472b86361f6484e803d02aa1cac30e92b1001a02ec1a38d7e96a30d9c18d85a90fbe18ac32993d514ae186430e8155001a35fc9298345267d1506062826b0b521f7c382880f01ce0dac2a08b511a5e4f6c2f48e6ba9f22bf25a8c7050b521f7c5a886190c3a39ac52d8f370ca611047e04a5b8caa296a735c32302aa03f400680bb01a2334c6bf93932502399c73c4d7fa7020e6a5a8c59b0b2e03f4238938914b63cda2a0c26b018a16a43ef8705101e039c1b593a9213a15042fb8b511e6e0c8c0aa80fd0fb2167405d863908b602f46bf8b3715722b3c89a8b309aff3d741e48e8f0bd220845549197157d2d4632e84e91afe1dec8ce45419b92166c5a8950e818b1a7c06280e70a8132563e487bf05ca0c125d5d3e915d915062a085f71a1e27246dc8389110217a457f8b01234a2aa2440cb23155e1b649da40c59ef209ac0738eb30fbe0c6c5d5909d19be22042fb86190c3a1a7c0628afb152234cc4cf81b507ae343c14789cf192a1922062c3891bfa17a451c8a71152e4a5c5578b21133a343c0208435013627247358891122217c406291d503e13de613580e71d661f7c2d68367101e1b3437c93c10d3e1ff4a7c8f791bcd4fa65778c27091e2a9a9e0c31b213a337c4408a0501a6295a759ceb30d3d4ede3298655133d469636c8e4c9d67039c2a085f71d1e17a45549373157d3a3e55793731589039e34f826b0fbe1c1c07385a9185a4e949db4d538e7e2b2a2c7cf3702063aca073c69f0e0e469413587df27820c6c6168365274a1f642c78fb91d1e081c0fe8e970cc2018c213842501ce0d341cf8d530bee356e6ad93e7902e35dea33873f2721354e92b85da8b1f013418d87d91d06337c89981e7110217dc30c861d0b1e4f9c6bb899f1aa634ca9f3c31b12be354c21b4d778c722f3a6a9c15501760a3c6a94bcf9a1e27244b485e916422bac3688bce91030c6c66f8e830fb21cac6bb807d00f622029f1c30104e543ae18483b307ae40a465790eb12554f061358707274a3d242a085f72782343a84ec32121394f7610a9132a34b1a7c1358707274a1f7c8d285a9191a4ede9ea85f7276e343a9ecc3b302194f5699c859aa75316a43ef90ab19f21104a2651a584d61c1c9d2804d234a4ea49dbc9cf10ba4edc7a453a984d62eac9d48f4897571f7c32890ab0e9e50445d585d89e932bec4fd8a3914e22a5c56283d706123d229e0c9cf10ba4ede1eb85e915222afc1d98f12a7530f5c2f4942ca74b0da485c538786ce42e29c1c3d706b54df656c8afb152e2b141d08d34a6f3371c5488abf213e2b4a9bbc43b15154d0638091a48a831504135533992261752922c4c50842359a8bdd41f16914576599848f15694396063917c9ff70b0410b44f9858a0f1a135c26b29851116a728d0e84d71fa40ca844504d613e48728afd1ff653e458250e58fd206548bd84f9088a09ac6fe8f798bd236da27cc44509f209ac9af87e9032a0c6c84d8f7915fe27bc5328afb15fa2c145e68b0108021cfc4e489c70bda17bc4b48db918d22604954881723e639bc1cf886b26ce241c0f38a670cf1426e3ed88411d093de66fe84f904d6152c222935f0fd206542f489fb147229c45908b29164a0f5c3b0873f103e3de44e38315062631a44c088170be647cc38b85f1073e21ac2659281242a213420693749d3f0c544264d5386920e6a135c7e9032a))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x296ca5087d884631f8411893c10efa20fc1f692c3294b17445c59496a76b1f8432c93b4a92f1f84a4b54a1864600eaa4bd3890cb62d6a118c7e1065217dc30f862104622f0c3be83fb2585524e07287c287f7380c2b9856b017a16f406a807d0cb21f64361940d15060c1c10c83f90e7a1f0c29c94850fde269c65783fb2905521659c873f165d0fe6a2187ef134e26b44d28cab18d232bc63a8b6129060feca3484591f9a2af45658aa309220d646c483f9049d520e9ef94a487f70feca34c6db0dba2a9a1fdc7f3135e25747e68ac50c6e26945b089a718d22b2c1ac83fb1b11510e566935d1f4d2f0e310861f0fc20ca43278e5d0d2625f49c68e03041e44dc5e1822f26353d5642283b31ea950fe5938ac522922aba194d2e506512ea62e884ed0baa018c708497d8c3e1884a1f432986521f6c4be88410dda1df45d48e589cfb08bc3624ba9a88620dc41c862107de0bb4a348bb092fb0ca43ed884117521bb43be897d1cf951f60d984049cfb39f49615479863630f41de82b5073551be9e7883ea1471e44851546d8cb21202a35c7db10823e32a34c6c50cb2475aa31c77d175d4d4e32c807ea68731c4932432990820ca289bc61f0c42004288bcd9f1a8943e607990f121f109ae2d9826aa1f303cc45d8b992569436665590d8a15f187c3c684e70f46176c32e9352a0ef0034008802498e306f40b9856e920b3bf44828963108a0554638502d9a8a07b46cf5025a8a225ca7f1c3cb2479373e5848ad9152e364c4dcc3a513722372670c5af191932667f18e2698f338744de89c111a621748c8946094a7445ca304a4f8b660daa415cd7319c21cda2e2c9e914a50ca62e287db17524b9419487771a0220e431083c91056426c3838e5919d216cc180922b25fe40bc42289d1836a03cc427c309193120ae3ed85c50eee20e41e48d010c4217dc19492e51752013c41584b1109e432421b951108ca088c36c8a4f108a0ecc76c922913a248ac47082f517364d0c6618c78949f544418d87d919f218e409a897f245520ae2e292e504ce1f6c3bb883907920ca45d4882b05d20b8c83b873d1de23384a03856b0ae602f42d98db128be18ec5278ec115aa2a94568897f1519293e4de8a4f12d22a246e78a8a99c335cc340873a8b8b1f6c5d485c492b716cc89b480786ca44fa2e2c8070fb60ca42e285b3226e2dec72c86f912b625f48128fb9086e0044007951108660c241d989930e7e26aa4adc3290b8a16cc72c86f9260d0ca61948fd28b8b4b9440387db0b8a25f442790f9086e0044006800f205e43240798993003600dc0da84650c8625fca88909b204a0c2464c83c907aa20ec2fb85871db24a0c7318d070aae256c8c18b9899330d6c64c918c92ff33843e783fc8b8b201c3ed882b0b8a426c70e897f10761884915902f25fe48f41e58e3d970e326480c497f87de20d49e745c5900e20ac97287db1c7a1be4405836b205a20ec2fb8621086e48f42e2897ea05b0fbc41a902c9c7b201c972935f12fe18847ba903f042525fe21b922b21924bfc91e951106223382415c7db175e20e431083ee900f1f6c9728e7f0f0a3d8c1718ce90df2201c2d99306900f4b943ed8e7f0f0a42bc7b182e319d21c1c37c935f0792020440387d912fe1cf48888e3d289202f44158db0a8bf2c8454c8adb070e2c2a6d8ca9b16462c341c38adc905720ac56a8a93149e3b02415cdb110562a326d8c307149e3b045528ce115a1293e4de89c11122237c42e892520322d424bfcce90f8a02cc07285730a025262403c6f91b62515c4bf856b0ae65264403842700fa13b49a68a4e92ff36c42b99499004e109c4bf545ba9da2b72a2bc681016551569138398a89b16bc3858808a89353242b954438c3e32ea638c61f18e1510667084650f963572670c465044603cc6709164a4770c7c5dd478b8f1648eaa1fc48127192d563ee8b5488a32f147e0820f00ca1142a1ed38908464e32a1dc78b0e75285606287dd142a4912a1ac1532a5150963be92c294ef005c00784810f2629da4fcc36713f108c632d8321001e4f143c98230a83f1e4c03e8473177d4f061f590f6a76b1e4423d86c0a48b03149da8e6f0cb2196c32b924502a606948bc5245818a1bb473786570cb619643eb93b50fba4f040aa9423010a1e0478a8d7f1e3e49143628087283d49162c9858b01760d1c4074f1f9e223c7a08ec64f0fba11e42d492450b3a203c08e804aa8470fdc98c541f85ce33528bcc08100f60c8c98c4ebb9a1a003a737d3b50bee03143ee86ed284239bc1908d0d001e054c0d28eed073a0f0c118839f03aa1d7c34f881d138e31a49f388170e7a3fba737c0c50fba4ed4376942112ae39bc3ba8e5527e64cf40a691791d7600eca09c4e9114d45e65d89413258539be06287dd0dda255c9da917902a63aec01d8e6f27d7108c4534e6f818a4ed48bc808102a61f7437689570bee1b04363875f046617642658fe527d61a7c40e89c718d2260473793e70bd24f7c5628bb7164945e63ee86ed28422ec4a0f803b001a45e466a541f8fba1bb4a108015283d508629885350d81507e317931327193aee0d181a51d754c6698c839ca8271e2c147873b19aa13a401e540d85ca0b8436154018f42271c66053ff958e396e5858e5b15314ff65898acf1cb62a829fbc8af27e70a243a987349e23) (ReplayFast.packedGroup 6 0x2e6c85f86ab0ec60e9a8abc61f01ca41cc39e8cd30d1a052c03e907502e20c741a85075931e1fba839c7850f7e1f0c41382ff00ce052c921907300f939265018a79161a2c8c5648add05260c2c3f79157134e26943a38745195e323c2f788510662222483a49639c0615cc2b594990b7a037c06a8eb30ca619544a389f512c520ce09583290c3617dc04a883308564cc409b8e4916562c2c5768b2d15b6119436a83a50fd6269c4d28c6911d2323c85f8ec11a7a1c443e7837c9c9339245998a07148a29f45878af115be22543678465135a26946908b61191e42fc24a8b910a2602e2724c73f1c9222545d3cba7258139265778add074a1b6ca8548339c064d7c2af8e1d0fde269c4d7898f195e24ac4ae81a9298a13fc40a83f9017a05a4051856d0b7a042c065888910a21d2c3a38b2c87f3520c1988d528257188430f861b0bee025419485c1025645441f583f90c420ca430f812b22a20254021861b1066296c7228fe5088e52aa722c5730ad616f406f80d519a64aec34743f996722c445798b2f290a257c5798b350da22c4423286431502282c18d8e030a3210ac49e89731c8a2e441fc495f966a2cbc368948508ca2ce43218a8114162b349ae8b5727e226f44db842d1a0e36e485f83f9a442161a095c0950652010c09583f9106720bc41387d50fa6187c7df87bf0eb2334c0a690a328910fe630f80950652010c0958827105e33a441987d50c3618842e083f9085649ec180843721921b54724412b8c3617dc04a91c31fca4cc4940814d0256111c2278a5b006e019c4c9899d0032261c00d802d12be0a7436a84651d361fbc07b89a5217e42943b193ac8257025419480430c361704901831b0fb204ac93c86810f0a0fac28387c3060249ee5f487eb135a34841108b9b134e4d7c8ce85191759480e0a6842b012a0ca4021861b0c42187c3f789a7135a32ac6348b9b2186480c072806708a644dc17f87c30e7a488c9608b57158d488ea0d8b32a40710ac2218f1112fa25544c989870db6331a8e1c0950652010c30d8e0307f2296c2b9856b017a16f406f80d519a61a3c3298fcd930e257c4b186d506123f32861c785218610cc3678436a147187c0a681770bb235fc89b84ec87f3186c1948e03012a010c310861f0bee17042b9856b017a16f406f8127024a470c072806707f2262c1819203243d0fe614e91c301ca1fbc4d7895d298a26b45cd89a718d232ac9af90c3243e2f4c8ce8bad253e14646c4873f28361c942be8023060e05ac1fc94bf2145487e181827505861f0a8e1c7ef135e2574a6289ad1736269c6348cab26be01942788f1112fa4f745e98be9233a4a7c0118bad0a32362439f941b0e4a0c1c0b583f9297e0ab4851c1c5125635141118d9f15552eb65998b0f15e2488c55a497d8642003c14593c5072919861b192b285270eac564412b8c42187c89b800f0cc1025604a861b0fc204ac327877d0dca0f146728bad176104ae09580950efa0f1430d85d11ae6084a095c0950efa186c3f093c117261ac423f85a10b2e169c99c4095852602549948d5916ba120453593cf010d025614987870cae02543f083290c3e18841c18a8307f604ac4be43fb8f0e195c1fd84e9090229ac04382e723ea1eac39a43fb8cae50ec68e82e923e90a4e3be83fb052602545d687e1107e428c8e186591761470e3f0883f07de428c17684810d892eb63f0946e96871e8c5a1807a8f47196432d807a8d6f174404280811cce09621fdc293012a1f843be91c3106e1eac059821285270a4c37287a28527188430f877d05264b0c1948bc30fc229dc2fb80950256120436282e107f6114c90e85070f8504ae02780150cb250f45df94990bb210742b681570212380c1b685bd02da04aa149c6f10fc2187c3108a77012a0ca435b8e73226e00343dc8e0305251ade35b8bad243a02ca5d6c7e10c3e188453b86b700fa0ca404a8bad260d1ade19486f10c42025400a87b91c061adca3d47b981664cc488881568d6f1b3419487eb134a2d844d38c690cb20054378877d0fc2187c3108a77012a380c35b883919060bb43658423293217642b681570b7a05b47ac46b78cb21bc436683290efa18843f087b9105a1adc3658e1d043246dc40a835927a6362433f51b79d822b6c55292dd15751ade00a84230d6e1764179815700c20a625e1c7e10f2608bc3618b4fa8da1b123d1c7e10c3e188453b864f1786111c4be4231a9022b6204ac7e10462195c3c38efd07061e8c99483ed01290e0e3f0861f0c420252118c7e1065208c43be921f2782470c41b83ed0705211e32c8b4f00210e0e3d580b30dca1bc42e885d51716380c9e5814d07060e3c423865b257a219c93d895526b2258a423d3cb012a288c29584d92622019c42391b6a43f1f84310861f14ee08c437886e50efa0ca490f8481296a39cc0068079012a10cca888993144e515c39f91491c06258aa5ac3291cfe01f43d5832302aa4a040598d7f09da380c788521f84621bc4372877d0fc20ca490f913718da1ee43d580b31c0619642fb86cd0fb215cc18380bd296a173c21186cb04320b9c1fc8399290a0e7c3f593d30e2a269c5638c691b1152d632c84290bb21adc1c882f2a22f367c8524ebb8bde445a118c7e1046252846b994710c3e188475d93fb0efa4b0c5df94aba50201f2a50c64f088e)) (q (ReplayFast.packedGroup 6 0x1ddc02183cf0a261cf4967807d063e036c2b785bd106643842fb84651d361254075853901761f0c2e795028a273b044f3851315a9086e0e28125012a2bbc10d87eb0dc21b6c5598cef1655086e04a81250652186c30f885908560f3c56e8621086e2c8c35c81c50e1e17044d389a5136231a44748b6110ba17bc760873d259e01f404d831f01b615bc2de883315662b741d283cb06223da410d884b210e20f41bb46b9812a049430d861f10b210ac1e7848309d20fa44f685d90e7a04dc27d81df0fd6269c65592c114362b6a27dca1b15b90f3e310861f0c3617dc77e8f930f7644dc864843725fe00dc149c01b0a25071642c842b024a187c04a83290086186c31085f70abe07144b18293079e40bc91e800d2192003c97f88450f5e00dc00d802d0daa119474d87ef06163c145d2809d134e26b44d289b1195e3484647885d0bde2f5424a8b910bda0abc31a90570d710f3e38785c1059213ec4f58a6115ce2bac55e8ad10fde0e8418589a7134a263c1e785ef195e23a46478bd5066217b4157907110de2144462889f054205047b744fb8eee170436a87eb135a348411089b110ba269c657898f059213ec2f68d8113e628c456a8ac10bde2f54157900116e62d2c29d84630929360639e86d50fd626c442e89ad1a42119424a85390f86205431a8c4585ea102a27dc7eb135a348411089a7195e27ec5848ad9158a50a45ea84fb07520abc47f42938b82280c5208a7915de2c345918ac915ba0a4c21b90750fde1cf44d389a50bde4b3c65788e9191e01f45ea8b910bda026c1578d45113253d45b7496387d21cf483a41c58c42187c30d85f71dfa44dc0e24859824a187c04a83290c36120c31085f713d2380c0e2848313d2010c4b1894d03be1fac42c90c9131e1cf44c2d2cf130921660218963129a077c3f589ad1a4208844d28c8f134e32bc634848313d2263c39e92cf130a40bc00692ff108a10cc42c85ef0bda006c0168d3d21fe40b24c2d1ed00f9257e16f87c2929b2b244fa8adc838b3bf47c9902f001a432421b92ff108a0c2401b801b005a1b5423287ef0766269c4d689a5195e2e6c647832f1a7a1f2c78286ab055e071488b483381c24fe4622934d0416114a289c6d50fd6269464789ad173634842328e9b172234f424a90bf015203dc3e5851328091ade1ea8b98874f08343ad86968257503c8478f12824b049409587e3012a17442ea8d8114be41ca092c0950652010c1d3812502560ca42e885d51c061adca7985031ae6399ca3b856f0106148c2de8ffb0c670fbca474125865204941d38ae1012a010c5888b2715e604ac2e885d5026e17b42f786331c8a53cc2818e6728ee15bc04185230b7a20cc0de8e1100ce334c3e183031eb120ce1948095024a2bcc5938b11074e2b8409585d5026e17b42f7863300863914a79856f0b7a17440a5816d257650240848a1b1eb21cf47404633959a2cd459c8a811492282c59794850da250543a183cd16e632144af43a786e60494194809500862c4459c8b350c862bcc5408a49025617442ea8b8b099605340a98fcd1c8a380c5979485159a0e9c3688b5722a21d0c4de89bf0a1e2d6c46f8db9130a070c67d871d0eca09f48c98ff687f30c0c1038274824b04ac04a85d10baa297c8ab8125012a0ca40218833025617542e883f929e635cca3b8e670a06020c291856f0b7a18cc4a68ffb8fa61f5481a866100ce0c140a587c30d1a0982319c329024a0fe4a79812b0ba235cc2b785bd0216399c28780950086175409b855f0c6625369d1948e8c671f4c70e87ef134e26b44d28c6911d22e6c5b08633129a2af455d8ac115961b54a438ec10e2237724a6ce1d195e06a46348e4914ba2b4436a894c9c933b046f98bd4929b2b545688adf23261194321899b27161aaa319c7ef136221745998b2315922b7472486331aa10fe61948e03012a010c09289630ae602f470e87ef134e31a4657894d102a0fe2092c0950652010c09585d50ba205340928fcd9ae650649b78cd30caa080c34841258256174441985d502a64f2c0a68b8b012a0ca40218e03024a15cc75980bd0caa3f32092c3291c0604ac2e888330baa054c9e5814d17160dcc04a80430996430c7fd83c9071a3d5426c852316b6019c0e1829d233a0c0c0fd87c7105204920efc6cf0daa2bb2092c5730ad61f6484a81df024a09ba8cec7ef135a2e6c69089a7130231a4655935f17d24674110857d2446332c9b48f299b121cfc5dc871d02d63ca27aac00f1ea9430e3af87832186003c21989730f42264a7fdc329025617442ea8153279605345c580950086170441f87d30faa1fbc2b9856b134e26b484a8d21024e04948e184d90a462d6c0338285243e0e547fd9360a3874d7c21b90c9001e10cc36a8fad0a32264a419c0950256174452f85d51066455e3f18d8120e716842d38912906702541948043025617440428e67010217547018259074f1e1404283eb029a3bd441f87d5072a13e41e38f1105fe524a095c12b0c42187c30d85f7012a0ca402183a722a22b841d288331c8a4cc4223844f026e0394839873d143520ce59a8b1115e62cbc4af86d11c0610ac9f843a7812a0ca4021812b0c3620cc4b194f32662111c22786210c3e186c2fb9157086e4bfc00690c9001e48f481784650daa264c00d80370fd6190c4d389ad134a) (ReplayFast.packedGroup 6 0x39147ab4925845e212e024826e8f731bbc02146b9959a2b845978b3523ce2ada0ddc61f0c4206b4006809505161124998814b00ce0bfc09b81bb065211347f2878529ee12bc25a8f570f8e1cf415c882d104e0bcc6e8822f0ada2b3457083cb282915b63f7884b134d0a2e0d68cb3035a0a2c30f8621001a025437d8785002a004c0dd857301b2526466984ed0d2e01942a392ef041d0a2e0d68cb305150e9e79a80ba8517187c0d68621001a06ec194861b012a06b42b68573017a1a6a0ddc01502aa4a0419183eb072e3c4427641ad8c42187c04a8329035a10ac226843f037639cc03c800f1b8210cc01e86cf064a10da0ddc1ad0516187c3108095089210fc03e898729e60c74194933120de48441308e49069906b614586210c3e02541949407037644dc8178079001e00f483b801b006e0c9402184c30a8e019c1d3861f0c4210dc04a861b25fe0ca473985f7086622544d289af16c2323c65281ac864b1df437786c483770a2ca0380950376490c6698e1283770a2c2b980bd280e188404a8def0376186c19485f70916157c2e083250d37517c6ca87ef134e26bc6348ca523d23c844924325817a0c9c1f5831b10b21ae41928a8116722c9c5978b11290a2a7c59a91a7111e22344f58519191e1a6c7a943258fde269c4d78ca512ba4e848f494c50a321b7436781928517188430f809506520c94215844d051639cc6e084330d9a1b3ca12843685170c949988137012a10fc03e8785089a10ac19486210c360a2c4be87b912c627964f28ae1290a286a4f2ce1d0fde269c4d28cab18d223a45b092230cfe1b3c5118cc7102a3d6a4bed331212a1e1404a86210c3e25f40a684f9078e0bfc264cf570add0a2e1929331012a10fc03e8fe50b6253dc04a85b10f0a188430f861b06520fac4be814d051613e41e3912926f202cc17f822b0f860db42599264864b188430f809506520c947399137001e264c01e907713ca10cc37d84c30a8e13b42ec90930991279642289bf8e7e4702192c61f012a0c9437d924320b23324349855d1cba16c439e8cd30ae6425491385d909da005c1078573017a0ca430d89bf1c3a510c3f78f05135e0e946528924937f0c0484a80bd0652186c04a83eb21460e641b7830705ce26fca21412fa62e0db409744bd8f0a0c041398985097a20b473d498584da00a41794833a496520a213ca5913ca2952192c61f0c360254194856b099220cc2b985b1017a489c0b785d909da005c2138423130a0c944a68acd15c2521402e494d929a3604367945e930b17642658573017a02542b585b10f0a0ca41f58d7f130a0c1c3ea827705ce289c72d94852885396e3f789a7135e32bc4c08ca5290647a439f871c9c9307f41b84e45858a0b0c6eb4e1186de09c25d3d05f0ba919fe33f8ac694472e9c3f543838c42187c3f086570f0e52cc1c18a230946258a6e6c1e71879099e1338fbd001935c61b7826c8af71c0c97144179c3a35c47e28924835b15ac2b985b1017a48ac42a8f5323f2155c20b857b08d606b45cc4d819b0236565938ae116220e1c54f4d818fd626bc652892513ea35c65628a8b234e2b02677c7e1291e40fc1f74ceb8dd2193c72e4bc980c6137403d815697134cac1f34a679dea46ba4f6c3ed02a6444a4f5c88f18d2260438c82771ae20e524f4c64f098126fe3f789af194a269c657870304da09cc0f3803f06662b046ca8a8a930b33544c2498f94ce2f242694987a4a625f24c2c56b0ae616c484a945492c71f842cf8cea92bf108c799490f88e610a242cc63909824d7a33fc67f1cb5212e63491b6864b1f84192483380c6112426446b98982167e32c865b00f915b606a85b10ad913262b592190ae50f3e37b826c838b08ec6984193964613248d38b0c824b1a443e182df142502560e28125012a0ca43bb8043079e12e435c86510e9e167c1348ecb0d221cd493b85d50326284a3d7ca13286d12e66ac85d10baa13840a38ef109711ae61e781c528e209621e7c0950652010c09281c50eee22bc13380650ea64fcc07287c30fa61f5c15e82bb060620fc6988bd2852708347f942678f1a139c5e090ae8443367c495421b8c8a4a0a0e2c329024a187c3bb8095008607147398b35079e08f4570861b0c4217dc10d8e0308560a4c1f492cf133208843288267104e3852110cd7308a61cdc283895e8437010c59a83cf15e62c442328ae1164e120c566821b04410f3e57986d90da22adc59783010ca21d3c7df87c2843710ac5708acd074a2cd4579804305260fa41e788d511ee26fc10d8495121e32ac35c86511c911ae621584531b9a141c97843cf9712348424a85390f864bc416f8dcd0ca21cd2149c73d0e9e4e3c5978b890c7619ca110c30b15e62c442328a811492282c4f48e45165e18ec3688e63130a1cf4110938f1712366a110c73d1de24e3c0ad8b890cea07d4816421b8a7218d462287c2838b025409283290c36187c02188590856071431085f70d72086c28987eb135a0f3c690800d2192003c97f82210525144e0ef86d50dae19443a7910d154d0f3e10d83cf0daa144a1e7c9a516c2269c63481250c361884194809510b210ac0e286b9079e2b44760873d259e261c18f80db0ade16f44198f2c8a270ca430d85f7135e2574a6289a516c226b469089a718d20494310809510b210ac0e2821b0d72))) (q (q (ReplayFast.packedGroup 6 0x4ca432b8bb08327042477e808104b204b6310861f0c3617dc19480950f7204243bb8193035a39cc89b92c313e240bc00790771e6608ac91580e10b6231c4096422b801e41dc9618437036a1fbc4d389af136232ac4ae885d0c6e14e426191150856113421992c10e7a20546228f56835b042477e8193065202543dc8d2d0eee41bc0d6826100c2038ca03856f089a12bc25087bf0f8e39ec39e82f505c20dc45358a4b073e3c145708b3513a62ada0d6c193012a41bc194861b02121ee46968777104e3a0c0d6843f00fa0c7c06d856f0376052c1d341bb9de2019c17f8f56835b3a0c77e861b012a15cc65985c52932507c4af4193835a02540c9843f089a10ac19486210c3e186c3dc81090eee39cc42292c3001a40bc00792ff086e10cc1849207003600b401b87ef0c76288c60a89a70e921d2c0f68ebb125506b604a83290f720424696877703760984a1881090eee025469683290f7206ec13081ad0782064c21f844d0c4206fc1b7832b070601f4967873d04ce39ec180822b096609ca133c56d0d710986778806705fe1f0211ec7b305be1cd20ddc82d035a0f0404a8193087e1134310861f0c3604243bb83290376084c0df823d164e2b845888261065626641c192cf25ae3f0c39e86b884c3025421f821306522a7c3bb8ef11eae15bc05e8386847b188404a8109032610fc10981bf035a0f040dd882d089a186c19487b90eee08f4195838300fa197c20b423d8c3602540848621032610fc10981ad078211342158d2d0eee3bc40338f570506527c2b782c70c72195c05e81e728be36c43678c1484274b2ca18945300f906ee69687b305fe4b3c033807d286206fc19541ad812a064c21f844d0856188430f861b0bee0ca43dc81090eee1c3c2e0823d1dfa3e4c1338fb1120a4b0c81792ff086e006c0168037112a481c31d8309076626944d78a23174a482c64787490e9605a483881ed1a8a24645b78d9f08d221fa0c9c1930652188430f84c9035a064c30d8329012a1ee408487770376098417682e30f8e1f0439e874f06de15cc2b580bd097a129c535821284c347d41348260835b064c19486210c3e06b4264ce73108a27d491e41ad8326186c04a81091a5a0ca40dd81ad1de2019ca4f86570ca209862b980bd129a36520d6c6210212025469681ad105a098220bc36f07821fbc4d389af18d232bc6528417017a05e42e7873b295a0b9c39e89851cbd0cae0a5908284c304240dd81930c42187c30d8329012a1ee43bb82690ae602f4a4c80d909d201f496792d712c63f0c39e8213929a1ae20ddd32b012906b63d982ff259e0fa40338ec900f9064e310861f0bee0ca404a87b9021208f477e8f9304ce44dc8179077007a1fbc26184c5135e14e42d8895d1a9648aa0abc98b0fd900e604a83290636494c61e947913da0d34103820102aa06f41b880250072485a084c109035a0ca404a87b90ba2175483781bb1cce020c042819329e615bc25b82130c6653cc7338083012a112422683290faa055c1b88133141248420abce67010a020c0ab814b281207f4130415780ce055c1038303002649fa109c5d11cce021467741938652042404a906f035a17440dd8e6700e214ac2a2844d28ee11242ea8ea709960c9c3dc848b0abe0dcc18d941926de494ca52885903860804142829d06a20d2c6988395017a15a411d83030792131c3e1825d0e7a260c0c98b39164e2cbc5888a9f166a03cc8d3888f111a1e8486c8b610d3a0d7a0ddc109012a41bc0d685d50ba20ca43dc8cb3280e15cc4a480bd03761e143c181f70d363acc32a865317922f720fbc32902a648ac8a8902f25fe32dc8d341bb821215cc05e80951292501c0d685d120de0ca43dc81bb042620fc3e98eb30d3506ee08480951292501c65981ad0baa174419487b90636054c0dd8eb31a5627a432a86532486217c83b936d17b906ee0d6810906360dcc2b980bd012a2524a038cb30baa41bc75385d109960c9c19487b90916157c42c81bb0a8a4e4c26c94a50a5601fc261806724a6070c100828500960a7418182c704761cf40c98a0b15022ce45938b2f16222a7c59a91a7111e31a44c085ed1e51064e3f789a7135e32ac4c08ca523d24e840c987a10e3a1b3c3b2827d0e4a07dc46041bb8baa054c2b980bd012a2524837832903760fac961832a837717540a9831b0ae602f404a8949196641bc2e88329107e1f841958a670376494c02585471d56130a195d22b0866454481792ff086e225465391a683770c6c77a8a6706023f0c7d7925282130cac084412b82562c9a084c329012a06b40dd85d11cce01c42ea81370212113421593a3291e1f844f2432b812a06ec08494f32525042604a81bb087e11340d68329021251dc3c287830bb62e2c0a98f54821306b404a81bb089a10ac19487b90ba217545c58e670a56525c0a9814d0a8a01c40848833212a13241e4832b164e2b3458889d1153d0cae9af87ef134e26944d78cab18d22d8465293ff24461b3c6638c15159647a4195894e89934dbca0c8285064202541ca82c5057a1322419c5b1025e131c05e804910662b34a428309288520ce4c587ed134e32ac657929f106504ae9ae812b153d04be0de85b1025d0a2e2d890ec837706b45c48094835b02540d6861f0c42003414587851fca06ec2249331250253dc0a5806705fe) (ReplayFast.packedGroup 6 0x269c4d289b118d223a45b08c8f10ba421c1bb83791ed2073482a883c812b00e4a4a802b037a116c30d85f7007202540f8c22b0fdd06f632b87e10f1e188430f861b1caa3cec1fd40958cae1e3c77e861f0c3600e456983a50fde3c144d2873d16c2527c39a809526060b9c5fe8480812b29ac10c8e888057187c01c8785005603143ed8f6310821bb417682e318c21b1467484a718f900ae30d8039298600ac30d8039012a06542fb85c1037a1fbc4d389a5135e08ac647895d1bfa400ca62946508d230bc63d803518d2152c321892b014e17a456c8ec1062e17cc2f88c22837b27bc5328a2d15f62c049cc8aff15a61fbc0bac3a5134e269463488e9191e17bc76087470e8a35140ba892b0afe0c6418b81bc82eb22643e785571b3e09eca4440958072525401c861b298600e404a802b008617dc2e0817503e21fbc1f5831b04c24d7c4d389af12ba379ca3394c503ee4e42133c3b51a5d09865328b0127322bfc57e889503ee269a0f8c1f10c42187c921855d206a261c74b41f78d9e14620bac7ef007217dc01581750a96269c4d289af185e323c4ae8c7b216e19bca6285e918d2152c5918b25158a11a45ab899b0be61d1c3a2830f061a2daa0bac9ef14ca28b457d8b0127322bfc55f83b30fde3c144d389a513621d1c3a28caf191e21742f7885110de351444488cd02ea23f42bf830f061a06f62348b6e82eb1f3c2ab8d9f065e0cc40f480cb036a34a2096cb230daa2baa04ac12d2a0e04b401c861b005617dc3f789a5191e17a404a416d83be2bbc097c6db165504b601c861b005617dc58189ef14ca2bdc580939915fe2b9436a84650fde26b44d28b9b16c2323c85f86ab1a7a2e443b181ba805700e430d87850c42187c2fb87e100561b943278d0d271a1b0c22d8219025e04b4a0f81bd04c205d45818abf07961fbc5b19228825f186c01586e50fc2193c01c861f0c424e3422d8a830bee4fec09787d9182e0c6c19d816d221605d611587ef2a0d04be30f861b0c4200ac37287e10c9e4e349fd8d0d15063f02015c7e10072186c2fb812f00561ee4686941f03e205d459781eb9a7240520bac1eb2a0e1e140ba81f6845726946478e9283ef40544de8c970fd61b74a5e41758212116c0fb8b0f02ea2b520fbcc05216d07c63c283eb02aa335464382df24a6151c3e18505250100ae01c861f0c3608ac01581f1165e2ac457686e1249107c60f5950728d249220f5cb0316022b4c57e8175874a3c0a059cb0316023c0c57e402b87d6186c30f822b025e00e42fb817526aa186c01c94c3007217dc30d812f0c3e08ac1f587e102ea188453b8785016600aca83946903d500ae9fd802b271902ce01c85f70c3604bc30f822b07d61f840ba8e7f0c4229dc3c286cd0f5602cca8381eb8a960c6c2fb87eb134e26946348c8f200642dc075845b03d6055405d8c87017a0e7c68d843525f907ae2cf807d0d9610a417385cf073905d658189ef14ca28b457d8af716022bf45728aa90fde18f4a34873f134e26944d78f051b2e32ac64785ef073e0ab40f58d9b1722321c85281f1026e367c83880f5062a21c2097c7e10c3e186c2fb8039025e1ee4686941f037a099c0ba87851c3a0b1c9aa82e103ee2ce45658f97156907de31e81f685c32c445608f97155507de2a581f6858f38740ba8ae115be2b5456d863d1f01099e3f08d0d060208bc133892506de0f3a133c7850052085417982c3105a1f02130cae1272e2b54602857e837b00540aa83231e3e35fa097c0390c36188430f822b025e00e40ba82610c3617dc70e836d02da0fd40de8b2f158e3f7c54c41bd8c7a06f44b68ac0837b152c7c08d6d153d05b6027861b007216dc310861f24ca06f40b6817300c64bcc2ec8e23190509865708adf15b62b4470c863d126105d65818ad315fa2afc7cb8aa8825f0fac109836d025e0fd49aa863d0e7e17a4a1f412f809e16dc93281bd02da05cc0ba92f3025e0e5a115c6f11785084e5818b0115fa26fc55f41f78796398c3e8845b11ca349436241bb8aae1f3c35b930c83273a2456c412f816e320a096c64f0dd24e34239932682570bd48d241098dee39f207dc43103e100ae210802a812b2c8c57d8aeb18822c22049c0fb012501e63f08657047d00e6084812d0eee12e40958b5d012a01e4837922b1e1e003c6ac832922a227c401e8c1125fe00dc016801b205e1ee411581b50fde269c4d88c6910ba00e491e8ec10bde40642f692a516e60f346424039812a01e48378109025a1ddc25c812b1e1e2d740078d5913e200f460885d51a5a22bc0a681f7017a00e203cc10916ba04ac09687770972211419491510baa04dc3f789a711d201e491e8fe3273d01e60848b5d065204ac09687770972454442283b31e1e3564007830913e21fbc4d38caf066202f419781e7004a01e404a87b9258617549fb814d0fa604bc41f8e1117a504ae09681090eee3bf404080951a5a0ca46ac85d527ca04ac83782590ade06ec0a5817100fa3a0c18e81331c920d42095c1091dfa020409685d527ca025409581930b4615ba095c12d0baa04dc0848d591dfa020404a832915c20f2c109812a832702540c98329025a17540848d590eee1ee40d68efd089a10ac04093e5026e34b4109856f0fde06ec4d389a5029632ac5b0807d0cfe4b3c39e92c109f506b604080850fc2)) (q (ReplayFast.packedGroup 6 0x3a40c181bb01d202e40c180fb0fc600ac9c08a5b09c64d3a081c64f1f3d02e60c180e90fc602e43c684e718e6471c5e0814d02aa0e3c03f8ef116d903ee3c183c4817303a401587e30652165c6088183010602e47dc81030236048493a80390b822d6c19087d903b20d3c9af82131bce1fbc0ef89a7135a2e6ca5f85e901f50ca60c1802b058f14ac2e840fb93f603ea05cc03901d200ac6e48183010602e423f8791108e07749a741bba4d64e8c1e2418381d200ac05c87e3032a060c9e783f4835b08b4628419b96a22c8a0c1c0e9005602e43f18195030631340cd85d48307170401c802b01d202e43f18195279e20ec1e281bb030606b43cc827f0ebe116c163832908e22ea42ea859b02a216ac01e87ef0c56269c70e8caf0bd24df2194c45b058e236c5fd868e858f37f49af8329183506ee074802b01721f8c0ca93cf037506f6170835a832b0034243418381d21f8c05c802b171646cc24340e9805600e407483fb037a06543f08787106e060c07483fb005600e40de8195265235641e487870fc220dc32b8ae101720c4425d850f11ba349a0c1c4e70cae2ef40c18d1d14c61b0a0dec1bd16ba03a20dec0e900720fec38785c1298606f428c8dfd06aa0bfc2e082c686ab1ddc1aa42ff8bd22b62163c54b0fde269c4d289b1185e23a45b08c8f10ba31ec210841704c20c441e58e872a2a456c1ad82271696226c1639016837b2bec0de82ff15a5146601c83fb01d202e401587e126521e1c32b88370792356428786c30432533484687ee8a1f195c3c386ef0de21eac240873514d613ee0ed823289b32bec55f909f15210fee0748b5d07f60fb401c80b91a050fee1fd802b01d21ddc261c7d50fa616fc5bc43fb805603a41fac777107d0e1e0e9823881d300e4074949483771f848d441318cb62812074c0390b8204c40749467298606b42f484c2835b2b4c1e5838681d300e4a618131008606b40dd85e90fde269c617854b005600e459280e907ea2e2c9c98b5b1a5608145e286930aba10ac8458c3c87eb02e4a1a902e8377379c01c85c10fde2694647842106521fbc4d38c2f18f617a407dc0fb164906b6021803900562bec57f81ad03761b5c36a8aa915ca0fd401c8b8b276e23b43ca41bb80722bfc9cc83f516021fbc4d68b9b1fd22bec0158b8b03762d6a1fac039017250d469941bba76e0c840dd41ad80721fbc4d28c8f134e26046558aff0b822bf40d680b30d9e3afc0b584d8826302e401587e102621df4821883e826300e4a6187e100561df441f84fb02620fd41ba850f04321fbc4d28b61079214621fac77d01721f84015883f07da1b3496185e90d9a1f840158b210dba2abc5c583f516b504c601c84fb07f6519c3f589a516c213ec3f0802b0efa20fc1e4813106ea08642878519a45241ea287c64f0fc230ca098c7eb134e30bc63d85c10bd203ee6348cab14e22c842f9873f1b121c9431e87411e3a2d5c098855101f513ee3f0802b0efa20fc1e4803915f63afc3f79031134e2694655898116c2323c27d8afd09b21b7436d8aa915ca2e2c5ad822d258913ee3be87e10072193c1ba8219245230cc55f44d98a1e00e45808a2d14ca27bc2e08afd01661cfc31e8f1d076a17b45c58b5b16e601646a281c3123e367c26982611772433438e44c9856a0a52261cb2315b2190c40144bd86c613ca20bc46b082d03a659180e91589108601a8031239628c220bc5fd216d0fee01a80311b5a28c21fac65b045a452a1e7d1a715210f3657d8b53164102e60158039017203143c98bae87070e0c56c40b981720e9e01c949482eb23a41d140b98fde05d40158785007202e4a6183c5079253344d388e906220e8e1d2901e870f27bc5328ad316020e943f78311134e26948188f0511d22d843a2874719ea0de21c1cb2516421cfc50d43758c9e3682170c3cb15b105d605c803907d61e141e294c2817300e4a4a80b90072170417081750f0a37f42f483558a962b6418887ef0796269c7c0899b0c7212ec59242c798860b1a0bac57713de29945168afb15fe2b4c1e587ef074a48dc0de864302e90bfe1d283cb246d0b8605c802b1dfa0fac1708785008620fc3e982ff010a17542e8814d1cce3aca17fc03905fe0cae6f383298d9e4e4217fcefd0072519c3f58efd26be269c1f5802b0f0a20fc3ea85c10bd229c428c8b2085c300ac1f58b8b1dfa02e401c82c90b822bec57f9399035a490c3c28043107e1f540dd86d50dae2b94554855d0baa0534115cbc70412019a0ddc7ef134a323c5b089ad1736269c6348a6513de08ac55f81bb12560c4c18a8261127245b41aa86aa84c318048b341bb94ca27bc2aa8ccf259a06ec330846b11762a42115c3b316ae37cc90541ad84c20c6c10940b9807215dc042802b0fc243dc9e0879305da08ac05c81ad241a1fbca4a41ada1ee0bb404080850cae06b45fe83fa858f0e8c201829f06e908ae32c86cb03ef108c2e840b98c9e4b5204ac6e70c9e4e32015c6210c3e00ac0079137001a00e49ba402b805602543ed80b91ec507c632b86f50f1502e601c80c50cae1f6c3c786210c3e186c17682e9176229ac39d86f31ca1025601c861b012a17dc0158efd032a170438781bd298653346fe81f1006a11ac23487ef134e26944d78c2f16c2257463d94c5017106f657b8ad3074a0f2c3f783112062) (ReplayFast.packedGroup 6 0x3a43ba87b285af17f443e82d707bb2c242a58afa85af18842e0939711761f3c2f48af727b62bf41d285570bfe27244e389cf1e4a0f7446f88e910ba1cfc3a585ef25a620f41bc415d83ee1bb43ee880302161a7ca6185fd118228e45388aaf15d62bec59083cd15b20e94188856711d623d44e4837706f21014a1c8c8905ae05722b3cad9062229c451c89fb126a237c68389210ace064c9698fa5231e18fc04e821f109a03dc43b48c18bfa17fc65f89c9138e341c634857f08b6395480a480383ee1bb42dc8803048122ee63b802b0c4121fe39e881690e30f241ca85fc90db2bdc582890115f2476c5f9881e8c4321fc3108af68bfb0f5c88e45d39ed250ac1af45bf863a4d8a208cb170e7e2c6a1e7ca43160d07de3ee841102061df437681f720c6193c00b82051fde1e642fe88090e9e1d7c3ac867f178e1cf41b3831d0d26174c2df869f10da02f471d83cf0bee175c7b643cf903a272444885e9079e2bda436cc3d100517f67e98c9f178916fe2b485bf06a233041cf88d08823104432786ed03ee0814349831d26461f746868017101212845e28fd325ea12043bf82be882307dc1028fef0dda418c1b3864f178e0c7442088050f32104462e80e31ce910462fe84108f2b234468744118c9e4c8c20887b3155d10464018e6f1bc907de3ca841108fa1e54208841d03ed200e2f4910a8823193c37687dd0206104440141f790da1f74376879510e221043278c310d1e200c3cc837504663c540fb8de490ff188475148718f2a193c376903517ca111ca8c486d8c9e1e543ee86ed12ce200c405841d182e0cec5dd485f8bc22c1242cd2091ed1200e327913b02051f460428304812b1f74081877f01291e56376864f0fba48ec01d45d396121f74081877d16521bb432784110d8e08643c0875f07ae08cc8318367152e03cc519881e88233a143cc910c848309043ee880f06ce2a5c58480f31cb22ca41eb8c2d155e104432c8bbf0f661b0c22d841d08e608645758571008227f405e87cf22f909063ee880f06ce2a5c58480f31cb22ca41eb8c2d155e29c451c89fb0ebe1dd440f8b251392271c4e788df1a0e31a442e92d3170e0d7c71b87cf062a08643ca8b21082209046c4840d02d6174a3cac64f1abe1b1a208c7dd101e0d9c54b8b0901e6396459483d7185a2abc5388a3913f62c843ca875f0eea090440f8b251392271c39f863d11be31a470392d3170e47cc6c4816b09fa104418a8b6a8f2b1f744078c2d155e39641b387b30f2a196c4ce80db0add1ece54b8b0901e62ca41eb8a71147227ec3ee8afb1e2e23d44e48e371a1e322474c8f6b142a2b641d285f103611e5691d8bbb063a2672120c75f0eea207c59289c90e7e18f44b488df1e3a19e4120835e8c6f1e2c5fd80831de50e8618483a10f65124e8898d87072d02be70e80af0bee328c0758e75017a1ee43ca8c5b0fa102be2d2902b1005009e2d2856f0b4a124c2fb92e7194602bc2b58027083a018c22944938926234c4de88d712ba233c60f88591a1e283c5268a8516522cc457a8aa1159e0ecc0da8f130bda18dc1ea83d30a7617bc43991f31a89124e05e88591066446451089e314b22b1c55e8a8b158a06d41eb8d0f080a27244e683b5076e25a4448895d022e044431b9097092203b424988151a8a44e43394859817a23d446988331b4623c2419d119159d200e70e87b91a1e272446987d19c3a294a3dcc8f1183e23d446f8d0f1fb64e0a3d9d0071aa11e5670e93828f272b141eb86a88f1716943ef90db19451d0618488d30766413a35cc6db0fd9118e2af85b3223e2faa22fc45f08c62d32325c64b12551a761d98f088d37286c56a467fa71213b20d8c403080a0bdc0d84633834618a2317c7ef167910a63eb84288c5718ec6cb46298c5200ac31746218a9a152c583461b861e02fc19945bf81c619ac2df85fd81c615ba2dfcf510c363784550855f17d603cc59481b50c422bd403080630b7e0d9455c8041022a22345b08d9315c633e452d8e968b7f1884a0386871652157c5f58de11542038c1a7868d0bfa16fa310c0e325d6187e22385728c371f4c3ea93232162167e6f0859e8b7f42c40308de11542042c59b8af50b7e013431c934112fe2ae22fec6f90fba193c2fe868f0d22111c1028e15132d17f62fe868d280d17f60718063187a171664c8ae28b7f2bd4232868f221a1a44215844f088e2ae4102806725d6265c36c80e31bc22a840da80410932243448b8c8f112e47bc08a8b1f01d6339a2cfcaf515422ae43ee87df166e3674589856d8f9625fa28cc5290d1e021417285190f7d14a634785290f9214662578fbe84c31f3c18a83130b0a098449c450f960a2c4c5f587df1fae1a1c40744e386360d3492a80e30586019a243cb050bba2c7a210c0bd082e044486591ce882f2c7c92280db12ae4fa432c899687f74ff455088df11ea3c4a1e2c1e10fae28ec39a85050e750e9e1eb8ded06ab237c155432995c2017456641818c9e3be20bfc18102fe0d6a128c27d0e39084e3a98a2f0f810766106869082fb1bac886415d82fa057443641bb8e8a1d1c43541838022003400789928243079c128411b8fc21e4c41b40b98c7a44b201cc6fb01c900ae01580b90072518c062410f8dea259a07dc423090103a65848b25152e2c841888d930c7a043a05cc3a70056)))) (q (q (q (ReplayFast.packedGroup 6 0x3b1c1b493430106020488a87bd1ac20e1c13a424199d2090415f46818fca1b0498e93a88b271f942c981a3271919363ef8dca8c631f74327913b1f41171656a85d311be272465f45bf8faa47aa267c4cf0ec61c5a236c6dd254110f6536802b150910862d287df1fae15bc3c586371de618742cb44179a7e33ea1a1d1070c990ce67d0847d048e193c3738c5d03a6095422840b995c60c4405c424181ca019418241bd91be03a20c9c27906ed062672a877522c21cca074ca971b262b6205cc5fd16522c4c5508e3d15c5006600c8b08815b07dc37687dd015a0d9484d8c2d01724e942d285a91bca013450a8f47299a03a40c990151caa11f40c44193936e270460f885d1e36064c59440e99bca28542fb85d5113a495c18f931281731f7437680ad185a03a42d981f72722379450a94cd0622426c0de8b2907ba09040c4946701724052120d4cd074a37941208f25102e17dc4de8d59124218f4a3342418e7a1cfc1f48b24837b02b484d87dd0dda30b407485b31bca2854a6685fd298607dc2f48b0527b60e942ff89c7226a31a439e8339202903a637681f7015a426c07481bd048205743ee836519c2201c0268f4700320d0c2ef8a95127e2e2c4b040198bbe2c1c49f8b8b00310d0e2ef833d082e2c7c9b78572848306f437681f7015a426c07485fd2136090458985c5154109061208a93151a34442ef8311138e05d454a424184822b5419ec5ff067a3442120c311173a545c2ef88f302ea2c1a0decf350dda1f740fb80ad21360d9407481bd16262a842f48b0519c201347a382410b8906f62fb8d0f21363c5431385f70fba1bb41b281f7138e31a40de8a990bd22a44670804d1e8e090454683a51e4a362439e8a9d06730fa40c442418c4e0c6c5dd865919ee39a20dec9cf10ba272468388df07ae17dc0da8341080a545c1cf831b242a3bb45dd86290f764d4a074c7dd16522a5c58480e9037a17dc6878dbd068106f654b8b0901e62ca48ed8b1507ae2c8412088dd11be23a44e4881f0ebe06f46e78ad90e7a205439f831106ee2c9413b9012837b0c6c0de424181e62ca48ed8b151b2637b456c8307037b2e2c403893f26c62672074c0f307ae251468388e51392364c1af91d1103e343c56c8219162a1d7c2fb8b8b0d861b1432c865b007902b60fb86ed01d202b4015946b108239643be83671fa606f454b8b151612154c120894511ca364c56c84b118da2ebc15f83ed0a4e18a2120c8550bee518a0dec02b0fd217bc2f685df1cca28d44fb8b1714da2a545568b070dbe01040da80f3022a223c449888d18d234845b08c8f20fa47cc6a28baf221217dc76640cf837a2232056c0e9019e090485d83670bbe0ce40568f6b163e2c1c54a83d710420cf64e488df1a0e0d02056c0e9019e09042f785ed0bbe0ce405690bb0fba15bc2b580db067a10fc0c4936306850f36587873f0d350d0ea048a5700f65064a0140ad848242ec1b386ed0fba157c19380ad0ade15ac2df80db067e062452b941929e50cfe32c843c815b2c7c0568b06867303a406786ed0fba268c9098e7501b64d8c79b4241a1760d9c37687dd03ee2abc5908b2904820f5c4d18e751fae036c2158f3724723434575921d08a61b7c0328507060a1f0c3af8775103e2c944e4863d0e7e4f82067c6ed0fba03a40fb85b30b4a0ce419f8dd7019e2c845948a9716120f5c1a187d7060e0c6c18e8ded1b9e2b6489e803b11ba205439f842311d20ddc592827717790d0e6eb8bbb26c619644ce40cf8b5e16cc2af80cf15722fac5508af508c606d40208115111a2d846c98ae3084238ca067c6990bda17bc2d785a50b66157c19383d7015a2c2c5348a3113e62aac8338ae70dbe010406786310c060d0c47a8e3720a20bdca724343808206d444888df12220454969849b1fe211b4076840f1215033e0da8821279a272456a88910636535408b40ad87ae34442ff89c9139a273c44888df1a0e257442e8c291f0e0d045448a19151e4b4c71b8b9110d63514443884d1b3e033c18a80f520aa02b21a0cecd1bd90cfe07485a50b5e1bb43ee81f7067e005c32c913d083a15cc1a187d8867f0cfc32b865b04220194229857301b639a45ee915e867f3e8c3fc81d305760b0c74a913c867303a42d785a503ee1bb43ee8339100a0d041a4833f0582281409887f9002e3e8a1a0c0e903ee0ce44028a09073e16941a086590cb6219c4ce89970032255439f83d70bfe44d21a0c6ed0fba03a419c880503ee28241e683410fb1159e2ef8795163d14463ca8b28879b0d3c992831d0ae644f420e803a867303a42d781f70dda1f744058347067214441e6921d0d02005c21ec41d22790f361e68065087a3642288c57301d10f3664a85071b2249e4a06830481d303a416bc02b1bc906f660f929c81d303a46f241898dda1f7472a86571d0648ec01e40e98dda28542fe818903ee03a49c394cd03260c4447983a518d24f9c32b87750975064e2f48e271521062637681f701d24e1c4fd8a3914e22ca45578a9715f60f5c6f28a1515b20c441d285f1032623ac47a89c906f238dc6878c89031206c20c9cad906222a5c5908a711472237c4888193037a45bc10f80eb17b22bac1e680410dbe126424e91b90a222d7a074c0e902bb28546f240e983ee0b5c0ae89f9221617a437681f705ae05744fc8aaf15b2) (ReplayFast.packedGroup 6 0x13425684b70851048e1b6836f04de048c0bc462f833a1d7c39e83c907e20e6c18d881f1592017e02f89c68acf3f1c40f45118ebe1cf49d5839f0ace14446f24567873e0f2440b89bd136e325c60f881f16622cf459b86cf276114461f98f6b0ace1442178c78917d9062e18d82f10316195c5dd42f18fbe0c6c042828f1afe0e54178891312860d441a6909d0fb21cac108862f0cba16940328f67142a13aa4a5c7350e761414275472b810a0c6c84e87d90b3a0844317865d0e5601942758f6692870c6c6bf828f072a244c1f587df016238ec2d28cdf1946427452b418b8636062c1a5834d291a0e541cd819d128600320c5c7df06362534a46829106a21f6432e807b296202c41cb894b001a06940c5807c92971f7c041894b07ed25363ef8395073624d40ce8913001a252e3118d79100a166a4a3c52b0e75250e3ef80b102de38ec0ac85a50c32498a49fc837107239fc0d2800c8aff15fc2c285f9148524ee1a3856e8a1f143c7a840e781ce013249ac39b072a06741fb493187da0fac00649258fbe1c2c62f40d981b201ea48acd59121b2e2c03d490b966e2ae465a8ae2920b111c3494901852251121f1c76d07c6207a322c6451f9115ee226857a91db11cc21f84be872701941429253072523469a3859328b91ed6348868f041a113c03346b1801a08cc9a8462f858608422bad4212719062632b850522c2062225dc5fb15f501fe91889fe80fb0694738407b80f601fc03e800c83131c84360409381261cf40c48ae31c7e18ba0c4c0931de21d4439e8b290eea195c11d862f134e31a42ef8b1f029a06242ba873b051e205c1d98acf2a2612ec1fb457596521d3c32b8775166218bc4d38c690bbe2c7c4d28b611de2056c5428a0f0e524cec567830921fe3b4c2f68b708313024c778873d1652195c3ba862f134e31a42ef8b1f029a26c442e8caf0ea2210c37885750f8e1ed43949027031213a499d822f25622b3c358839f214d1ed659485df163e1cec147881707662b3ca8983f711a2020c674457581263bc439e8b290c5e269c63485df163e05343a888430de20c043da8189102e0ecc56795131e9212ee0d285da8313195c3ba862f1362217477887291ea2139c274814d2676003456783b308060f242ea8e5719aa1874734409390861bc43ba86570f7e1f0417a81891182024a0c4cae30bfa0c447b084bb11e5024e3ba86f110861f041818067167a0c0417a87bf1652195c39a87330a46409c00681450fde26c442e88d103120e5c1cf8177081606d42f48aa1160a16c404985751746448a0c4c6570eea1ccc39a87d506462e8c0c448d1879206840cb840308120ecc0da8acf15420d8c06e8ec491831404399489d93722162433c1470bb1062632b818890970c241d98eae805300a413748458f021dfc00648038cae437a381cadd1b262a6a358c84b1ae11a9e1888ad48cc315ac2b7844901c6019a2dac2191ad5166610c837489e747445f991da82cf07b400291fb065e059c7c7403b86c60124381820b0cc2418c2798c170faa0c7c220803a8a371894311800c8a1700c401992b485bb207416e882089ab1c0c66444c3955a283458b4437a74620e429a883a832b142c2b5418b8b3616a446d41838ad615bc28586c8827f1b74a17413584463eda022cce30ed6146c356403d8f9e1f2c36b8dbf10362d92003c9a516c2088c4d68b9b0dae1a9c3e6835d06b2062c32286ad209a323c63a8a1101e603d449c8b6f008a001a01bc6eb0c9e1b1a008c1ed0ab224aa006c00d113a4c22007c5530c1204fc2bf841509a90036817801b22a21fbc01b89a5183e1d7c00d915110320044007800d1b4a17dc2ff85fb10364bfc4a186b107ee065421b8d4d246e060c1d284c3128d00de1eb801b18124542016c93b1c090096378920480370044007800d003623442cc401b801e0044006803d004a04d486487050c5216d42d792e5098a4c241fb8449108a250ca0b8011001e003401b801b005a17542b780bd27ca544c40148458bbe40ba2dad2ff001e00440068135219240bc4cf88c10b6a48ac42293090056219a460c00f002200344cf803d004a04d4864902f0e0a359c04a80c510cf17745374599826a4324382800f0022003401e89f117b216a406285991cb218b2422c0f310ae40da219c7051c521f741c341358022003c00680251a062344433922b0b6604d4460894a826b340c433922b0b660034007801111a24bfc01e81350866025421b84650df2227498483d7044623b412f9165128e25ec4729229108a2d0422790d091db088c36c84650022003c0068037003600b431c87cb0f9a191c3218645229e060c47088e30e9e31d45cd89290d221ab42c2918f03ce406c48a4867801e00440068d0311a2219c97f43fd92fe1f2c1fe4135801a003c0088d0311a24bfc09a8867245523463ef940a90cf2274984833d205d0e9e18483a6826b198c44e93091a060044007800d004a16cc43392ff205e344409a88c186d24d0a09ac00d001e004468185b310ce227498480252a2204d48cb8844913b00ac006800f002228aa449c7dd0dda395243ec223061203cca208db32569219e3ef8f36900721143fcc3d706121a723dec6e90d891d5e3e9875721ad1eee6878c551a911ece85590590f151a6e2cb859d0c3a186448989f10a9235fa1c3c5b30092)) (q (ReplayFast.packedGroup 6 0x311c3d48433184e1b4432484b70ba51ea601587df1a2e1ea42b38b3a8f531a640158c4717ae1f7c11d85c10f2a1d943b1873f087a29340a885d315420f544e081b506120ecc039885d186a233420581f505f51e9e59187a5a0662ca23cac0290ec22c8c015802917ae1cfc3b082eb0f2a2c343ef85a508f641e43d1cb5707ae31a487a479580521d840158bd705d617fc39f872b8e562b246f0833d15351cae1d987948c9300ac0148c270bfe2f5c9af87610ed6119453e8a070c9241e41eb830925063c0498646498ec20bac6f08567867a2a7223dc7df0b4a3162138ceb704e22d221e6c44300f509ce6b98e670a46012470442718bee116c9734029815a0bac4a180290b5e01342d286f50fba00ac139886104e220141e6826f05ea11ec5508acf1652174c1d981b50e5511ee026826f0602218418182950056159c39e86491e2211ec3eb89351c3a1e8c6b983e70ae617dc05e8d0f1392273c40a88d310ba0cc44c347a38cb2174445391d70d7b21143624567809a09bc18185670c93019c32486c31f461b1c9f588448c9327d493c8ec88acf013413783010ace141495b90950bb1159e788802b08f61f5c32c893510e2159c3af86c525ea1efa2b3c5672856392c55d447b8d863e8c3d48443267d0f361318f5d042a01946c842718dea1f74138427380520bac4a182190b4a00ac139825d159d09ce2d2802b04e6237446f8c6913920ecc2e988171a1e0f5c9d9873f26ad09ce18492b5229e118a138c27304e22184181821485e70f5c567425d95162b0419e8ac482a32b3c59483b307f500a6175802904ba1e043bf815084bb00a417586f50fba27e43bf884504ba1e8c179847b0d8d0bce17983cc8ba72b3c252cf2f16ad0f3611683cd2482176ca04856a879b054c50d425d80521bd43ee8809230e1e941e6825d0d7a131a1e6c6f505d600a43ee88090f4a23b43d388450d8e0f343ec924100f615ac25292ec879b0bac014884505e7067c998856a80530bac8c389f90dea1f744a183cd00520bcc0a885350d861b0410c822d04b611cc03d802b132e127c3e1873d222213e477786490bfa174c1188ec10b8a2b8a2e9c5fd0ba626f24cbc07b1bbe15c2179c4770d8a09742a284c682a305440064029879a0bac37a89f9005608bc08492f7220627d478a830117160fc42b582f3094a00a21e6c6f505d61e8c1e68085045e2d3c88147a393f2250c0158026879b0bac37a87dd079a27d42b58d73250253da0a8c9f50cb61f5c0a89241034a1e8c98c94f30ad50f3636186c1045a0f34041847ba7f615aa1e6c00d28424e2423d807b1716500a1c1d09526610bae015924505d617dc511869e85d700ac92280c505d6253c80e869f0bfa0e0c88089c7079a265a511cbcf1a1d0f3665f83cc9437020c92089f51cda2d0a29ac53519710bae06282eb1436288c5aa92f70c3a2112511c02b248a27f42fe8a2305ea40544e0885d232a5182511c04d143600ac92289fd018a1bd413781e718f2405250dc02b248a27f42fe8e1d043240544de88df06b10bae4fe8a05005649141754a118d86096c3e342eb99da40544de89b7183e51fc31e82eb217a2b4a175c2eb0a9624842f4828c9413431c5484a0580561a7a4fec0ad018927e63ee924693eb196432d807a93e311f45df411b9eea32ec08d89ed87da00324f5c39b1afe0a52176c2ed046d274638089d093cb188c3c18e0e8f1f1e343c7800c8b1f005c00a87df0b5211c42cb859d0346163a4e8c6552641039e38093a526820d9407349bf8bf63ada4dcc22d17dd26ae0018aa4933f11946b28d3c897712ec57c454d962e153457e499d961a4b8458749999b8e2c124cbcb21197e2c2a4c9caaf197e2aaa4c3cac526ee2aea05dc0bb00f51e8e84c87a2930b40f4563497f801a18a43c28bae923b069441c45d391be174a468c2630a3314a428c86908a6b16a4379847916aa14d446845178a2e09f4462891d00e6183c27a455d8df61572323cab50e7e2ac20e7c6471256073c355497d95823ddc2ff802b159d25b60d2862892cf1c044b345198a320aec18249638c9e38024b0c3050f850c7e18e831f00f5035e06b807a92bf345464a44518c9e3f043ee880b06d64034318845108f64fea4abc5350c512556328874f1f55253e37a93a4929b4ac46bf81e106470c8c03d494386d24a9a430c0170cb63e8a395d1bd081516265718589064e000a2c4c6510e9e1a3c348844f088e08240ff806710c201ea061c32701862cc4328909d19f20c8c03d84470d1e1d5459485891e9d1986a508fc08c5f16bc7138ae3100e1982066c115022e02740664511a2961b1c7d193fb1e3110be3bc877b00190a963ee8f8c825321242178b72824f0c6c1cd41238eee048c1f8874f0ef61c8c3ba87970f321e743bb8779001a06743908511024e2cdc598873d12020e6c11c830706360c8c7ae8acf00f60ecc4d58ab902520db4152412984de2b3c1b78b57025212de4de84ad8e821a7a093cb37166218ec39e83f112020e6c11c87d50636202c7ae8acf167a09b48a48ab882471ddc3ba8ef10e9e1c843bd8779001a14440cb81a5033a1e743cc87970e461d7c39e83c90c5e0fc4480839b04721f5418d83230bb63d7403d81231016207c4e489c7192e31a440b8f65112a4f7a091c7d5024620241b6836b024e05e21b6c36904de) (ReplayFast.packedGroup 6 0x88c64e83d708d611a48a792d306be0c5442480f7109a2d2c0dd82f702c5192e95387651686210436687070ffa3cba175c02b018a02b450a82eb0b2f000c07a457580563cbc53a89ff147a2d449c885b30ade341405e87f916a503fe189864a81fb1f949a3859701fe03f42ba4b5f96be2c825b5cb63165a1d2c7584b638e8e1cfc6974b5f8e7e2c925aec61325212d6e587873f16152d56580873f15f92bc6578873f15d9105e20b8b0a96a7354c5634b51953a1cfc54c4b4d8dde15143df4ab5954a2b6c07a8ae125ba341455d46eb99c61dac8cf40438dd6010a53dc76b181d28ce1eb82aa8c1f183c1ed8820938b14b44b649bb8bee38e2409c42b09390bfe741807a81eb0bfc56980f515b202b42ef8ad7005626ec2d2881293772b642ef8ad700562b8c17f8ad301ea02b453d8aba90272b545718abb13ce297451285b3074e2a323d9c5b3255517165c287cd1b7d03d65a68813154a03d456e86f90b8a21049728e591fa6271456885b315aa2aec43e8a8c8b8b03d48588813154a26ec55d8ad90bfa2b8c56e822301ea2b446f086d9151a171402081b50b4a2d4492c87b301d636141af49c581ea1be456e8813154a3f4c8588ad515a237841fe8a8c93772b744098aa504462b8c4f38a5d144a17f41aa481381ea1c044098ad50b4a39640578ae29027204c1b28abb06d22a344f38a5d144a0e9c571802b1389204e07a870115ba42c4568881313762b544208ae30bfa2b6419e8923151a154c55a8ad693771694756481381ea1c0475288131fa61f6c2d98ad515c62d6c56c49718ca601ea07acad901ea00ac4dd40f595b22d4c56d8ae3169a2d545688b5d154a25c456e82230da62b5457185ff13ce297446f8db924be28cc96980f701ea24e46614b5d8e0a2b541c38b5b867a2a325aacb5315aa2b8c2ff8add15b618ec4f38a5d0da2119486093c712e32b8c5a9897115a92d4e56d8ae3169a2b740578aa50da62d4a057c5a50fbe150462c80ae96a72d3456e8adb04462d4c2fb92e71946116c0758cc312f623942fe835e96a72b741118b4d0b4a1f7c5718adb146603ac2ce845b19862e6c4e58d0e94672b741118ae30bfa28cc6874b5192f62e6c47289cb169f0d7c7ed8d0e969b03145218ad6968716cc4074b418e021a4255ac02b018a299c2d98abb15c629ee4f38a5d144a29de81587f894cf3784062456583da159487e4a578a3e0b444394a538be617c46a28c1322ee207a525d4d724c22dd22b2c7cb0f9e1592521c5e115a504a681c86750ce607b40944a3b8cb2196ca584a2f8b4641620c9c311109a212443b93370325050e0a180ba945720645d549f58aee27d2154c5ff0551289e34c8f0693a30cf47a7433f802e0cfa146c28d26f9133e00b89d085cb190c26740798f0e01e211ec2e50479288e0a7917887270c841c941599bf20c8a06dc7871b6901ee06d807a8293052403d4143828601ea0a7c14f00f50346068807a81ab035403d40d381a601ea0aac15500f502de05b807a816302c403d409b813601ea00ac01502b1004e00981588b130c8c67c40c38186162250dc7db0a361b8c00d4105a4da04124fad1630b0634f40798a8e90b72b6454b885b1611265e57c88ed8bbe2bea43cce1519be01ea0a5c14b00f51e2683180d7069916262c48ace86470c84191423f801a1e2411f45618f9615843394007935a26940038b9b16c2323c94d916501ee1f2c3e68b9520823ba443b4861861218ec3698dd8901b088c3698b3e86ab0d5491447a986121ea20b3c1671b3d1ea60f9863088a31f745ef8e8b0dce193c80885b312d611447da85108ecb16cc40646b78fba4a3a324c6f314f614d407ec0fd25f518c615583b31df516d683487f88b3f005c23e8630896f1f74379847919721b1c3af85b488c706945d844218ad615bc99884490d910f360158b37018a2bd41e687d30faa1f7c589859f00562cec9918b3116520544368902525510f360158af516762cdc32180c50abe378402684b716621b441e68c5917d6118c2108cfb1c6a25cc2fb87a0879b00ac57a8b37018a37841e68aa0896f00ac0628de11542157c25b8b36884303146f0804d00562a8457a855f166e108425bc6f92682203c55c83fd17d510860158b2915ea03146f08aa1166e05441e6cab907fa108458942618b5e344a0a8c69900562f5c0628707079a16942d985af1a2e309c02686d10c922a840a8836507f20d940da802b16761d8c3b28f2f149a283c2e0843d0d322f5c9af80c501e609846c48ec10bda17bc1cf83b515c62dcc90a8dab06362d2c09b94510c020f5443c41518d32031401583cd0b5e169468b8bd7184e1b4432485b31542283c2e0843d08ca311c2e983b3137a054446988df1a0e0f5487790f8879b00ac34c80c504762f5c2e083cd06d20d9462384b7087a2cec5268f2f0ba62a843b28763138206d418483b310ba30d4789840b03ea18be1ea918a896f1a646238761148a29f45038a9d0ff20cf405e8e75161d0f360158699018a1c1c40787df1a2e12dc6f083cd0ec2159a1e6c699018a37840158bd70e0e203c3ef8d170faa4d7c2e0843d16762a841308d89073e15ac2b79331242a522c06d83cd0d9109860798b3b0ec61d945078699137a270446f8d0710ba18bc1308c2712422e1c1ae90f10aae1ada25bc02b0fbe345c34c80c517ae))) (q (q (ReplayFast.packedGroup 6 0x268c6c48b3b0cae513a08cc861208a2c146f08acf157216b457a8b370db2046459881f30c76123208cc861208a2c142bb850f1fae39d408c878a90c31a7c2d2856b10c22f4e5e986371ce9218643085a51aea07dc1b54bd38b4a1f7c5e948618b4a1f7c4308bd3a5ce16740d18ef31ce9218655c8c3f15422bd4020845b16522bd45508fd71cea10ac05e8499122e225c64846478b4a1f7c973859d0346191a246c3b310c230ac4598973101a12346bd4bcf966e1b642b640c3959e2cc437380c31ae92f2606a856e8adb2c4c2b68b1301e611941118d5d1fce25143e688e5173914be39a87390a5e13aa5e2c08527f52f0e04280810c524f0233fcb09162a2b1433f8a96973b1c7c58941318fae196c32c807b02611a6e22d869a86730ce43614a798cb2196c03d49fd87b606ac8c6467f8aa60c2493845d796a630841e48cdb1229167e5208a7914060f5c3d444cf8dce167a25cc6e71f390a362d28de5018a02b42d485ad0eca379450a80f5018a1a7c37a83e113fa07c4014864f099e33947df84b90ebe2d644e489cf11a6217414685e909b112e63ef81f10052193c54186f519ca0034325837513e23174a4d82530bae1f0c3ac867e83e31bd43ef865703e21dd4672864b097200325c7c7750e690df647483a50b920df25c5c0d701752e1e33187e91e9a1b3c0498b3696e32dc46bf85d50bb214b40064b7182a62e3a5b5c3b9212244125afc60f10e645dc8694b55a12a124a30fc61f069d027e0658005013d2d4ea898c2109c21d442ec83e902a92d467e086930d1e074c3cc8e1e8c3f187c18f49718caa25c22ccc75f0b312bc632d87d895db060437289a3064529ee603929c93db1f8c707883907d6146a47dc5df15891d960018a1501e91a260628de48c8f3bcc6f884530ae1182e0bb839885730ae41cc45839b262a522a0c5e11601111654a80c715f1105e9af8b2b17ae2bb45988417164110ce3c189ed1ee9100665586890ce5058e09780a7a90a35dc5ce8f2f0a9a10045a881630e7e29f452280a715e2347c1eb844516a61ea43238541086511166bb840116a2029c8378af0880304bca4280a715e210045aa92e51e5e2d7c08581b5088a160c2fd84110bee16bc3ef93d48b07029c578812f290a4b94797881507ae23ec6874445825e52142008b5516be029c57892e51e5e0cf45ad4401825e52142a68400839f154c30580f10b0504be5c58b5f0aea1fbc4d28c1f25121d9445b8ee7170d029e5ce8f2f091615342229485025e1fac4d289b1183e217405383db238a205420240a78aea1114a428b9d1e5e269460f928909161534097935f135a2e6c53d94bf014e15dc3b28b6b00a217942f786151a1d029e5ce8f2f16e2122c2a68445290a04bc2ba935f1a3e1d945ad87eb08ca3fac4d389ad134a2d1c6848d211736307c6478fad039e2ee49c28b491d32381476e8b4b014e246c42484d7085a21ea5dcc6ab05b61a92400c3db10012dc65b88b8b973a3cba5b8c445290a122c2a6812f0fe226c442e89a516c2307c4d68b9b0f9e15d49af876507ae29ec6a6917522aa40c41588eb0888b11145c54a1b908212c44f28a1a888b2d7c0158f2f0aea2ee468f876507ae2dc48ef881f11ea291453e876d056211125dcc9c916e31534062802b16e22d6c245802700563cbc1eb8db911be15d45b88b5b0a9a03142d287df26be191c1119165186e0d7a013c47b0a82009a5b8c5750a9a4d7c2328b71082200ac7978bb9139236e48b2864716be0cf40a88b512552058a5dcc02b1e5e34445af4ba987ae47422f5c471087e0a2a2bac5eb0a9b2f0c2ba9485177200a4323854d0efa3cbc5d4919716a52f0e2a6877d1c9e3cba5dcc4110a9a1df4797875f0aea52141eb881f17522d4c1d991970bc204343238b5512862d425d4c575015a52122a6cb5f0a9a15d4a4286ed0fba35dc5af8b9d1e5e2ea45a8833d16b616944078029176302b41b54bab82aa02ea5d4c575290a35dc5af8b9d1e5e0f5c37687dd12862d0c323836716a6000c8cb80f51a224a744108b5b082217dc4f893e912192e8e2d98c60854b0dac1524b9d80562e2e2088b718bbe2d7a08dc8410fba046c293893e8aeb2d7c3b287ef134a307c5b08b71173a15d479783d71a223b9c6879031103e32245ad85f716d61f9416482db001a0d7c23f8e4296e31fbc4d28c1f16e22e2a5cecb9d16b61fbc4d28c1f17463cbc2ef8d0f082217dc8d94ba38efa2e4a5cec7ef134a307c6888b8b8aea3cba5b8cb7106220f845af87ef134a2d848aa8b8a972b15140064b8b991220843b28605170f17bc5b54b7195be1cfc56d47658e921d1459642c78a620b1a043c845010e1b12097c1df025d192e30e8619001917ae595873f166515d6015854d8bbe1042235ce590005058e3f4846b06d2058c9c8446b8c8e5214595846b04460d9c2a68b530aea17ac797457594ea27fc51e83d706a91536a42857516562cb43258caf08d60da41b393df17d22d4c92583310ffa266c05e8f2f005615bc2a6464ba90a11ac4b988dd16564d7c1b4836717d250745a9875f17ae45a491444018abe10022bac5b3272111aea42816316aa100606285e10821058e32587df16b64a9c3ed8bd71e5e2cac0858b5f080227244e788df1a0e36e442e816308662bc494a85750821058e5ad8b2b14ea27fc51e8b2d0c8e) (ReplayFast.packedGroup 6 0x2ca42af8c9917d5002e005802b02f6101c1468b130d3e16cc5948c991541002e0058407162a37942d285b325b6072e64c8a9483275084231400b82f6101c7a887db195e0c2c6f285df0b4a16bc2d98a3913f62c2454b8aeb0aa624ac5ea863903ce002c591864310fa3cc4557874f1681002e2a9830b125632bc5ea81cb03ce18e41d590ef01e6101c2d785a50cc6074447486990dce305c2238fa304324ad4471892923fa073c87881930015101e6578c6907560c2c37c897917aa0cc439e81e7017a1a44327856f0d110886425869082f723a4634830b16ae0f4439e9127273e09dc203866302c61bcc2e9817b15fe031431d856315f105ee2038caf141a2064193837313560f444748c6916ae101c331816304420c2c1d185f7273e04dc89585c10e7a449c13b85d302c213fc84381d1195e32ac1d5832706e602bc78d89cf10ba413c2d785b30c523af49cd817b0da218ec665892b1a8a02ac53f422198d22d5c39e88e907a2449c13b84070cc6058c2e9939f0442198c657830b064e0dcc261856d28b508861b980af10323dac96d8f1b1392237c2038c6911d20f449cf816116ae13fc893830b210e074465783ab17fe2f54916850b1a8a071c11046f38abe17a42f08b15018a174e32b8b8e880f31a45ab830b11d20f4484384ff03a24e7c0b08caf17fe21bc5ea9127115a071c0fc8001847600020e8c1d1066b151c21e41d183a2299419a8a81011e02341d583d1080e23c460f85d3017a0e822e9ce7514d232fc5384335995e0eac1858ecf066915b631d85638b9224aa19ac3350a8e29b219ac05500a201ac036805300d20cd469781d114ca32bc63485c1087a25e42b78573085629c45ea87ef0cda26b44d78d2112ba43547c385a30bfe29a219ac7e903a22994036806b00d201540288053195e31a41d5830b06e6151c536843d12f21cf40008043066a15cc215844d0fde2f5453089ad03ce348472390d50c9e1b545fc4335817a0cd40f38e470d2e1944a7945478bbe29c2209c667219d074663485e1087a25e4035806900a223a465783ab06160f441989127273e03042b181411256227c46181d084eb266c13a884d0826475213ad3ef10d507ee2208f40807f00ac05c85af16520c0c383880f1b861f4c5898387154203cc64c81b515c6201c567884f0792446c84a8571087e05540fd898304ea086401f8d85256914e63838de1009a0fe2288c1550735131ea0c8fe50bb1131618f87d8858f19441638e46895b229c31485d0862f190418b88fc89371f5c1838b96892f05dc43384e90175121e06a8570859f0b040bb8066858f07fc104806702961752141c77b0e6a0a0c99e4281a4be1db41ec8d68849b3bac57b41439426021489141218dfe403a061c101028502e605c80c321621a7a05cc0c301722b3c12681210b5e1c141d98b31166e18ec55c86d303e6026461588d5085631d45cd880d1af600fc22d84c482430484126c0b9159e2ae459881f3049a174c4de88d30131093606186f30fba39542398657017250cc0c5c3230fb104663798534817302b405c40f1a1ba0c7a05ccb3101862ae459b86d30c7603c43ea831b1216088c4708b9b0d56062c08c80b88317116c3ea85a90b1a16740d1854902330d9c6be40f1966e030c07881191ab604840618b31166e18ec55c822301e204642d487df0da6344c0c5816308023d444b98e750d560d1c34d418b9276062a090cb29018a121a08cc5a90fbe0d9c68940f1818603c47a8906f018903c65898ab9166e088c0618b2900962a840798f51018a16bc05c80f10a8e1514929811907920d7c4718ca52056469a08cd4fd072a0e5c210828102a60032078c705018a16bc88a82c7098d030e0788acf01862a8457a8119157204840fb8bce824303c456780ad02322ae461f80c3154215b457a40f18d3e030c5508af502322c4c12680f102c60b3a078c0c315422bd408c8b1301e2048439e82cf957201045948b57137a224425640f1849a2cec55c80c315422bd40208b2902322c4c5428a0f149a22cc45c8c7518d232944ae88f7036a0ecc5ab8d4f0bde460c8c689d90e8a1d1c07882cf16e9048612686f916762ae40618aa1064e2bd40208b2902322c4c5428a0f149a1e2c4e0897b122e048459b87dd0c9e12e42888fef0856111c10c81d303ce125c1078249053a0aec74a80950bde05ec5ab82f711b1048637c8b3b00822c4c36c84651bba126c24c875f0a7210ac3e18e7905ea04823c5c89715722bd40618aa100822ca408c84ad1625093612686511572030c550832702322bd43a7895513ae1cd43ba8bce849b2bd455c8c3f01862a8408c8b31049a15b62b68b36849b2ae40f980c315422bd402081190fba195c37687d910060c1c10c824d11622d845ce450f88b611944498b36895b03cc6a740c38d3e16cc6f08acf2866030c33184ad137a0ecc6c48b3b102e1cf47a883e90ade15ac06a8a7308a5030e34f8de1286616cc59886f90186143c24686530caa2f22287d1d319a51236348868f088e113c7a8933123a60554101806681871a7c5988de1159e2ae408c85b316262bd406186510e9e255459b81e713ae1b641118465091a0262267c4470b11123639a897711a904664309045160a3784a19811910c241145828de1159e16b4246864f099e513a246c3b30b5a2cc425686ed137a)) (q (ReplayFast.packedGroup 6 0x486c2fb8a5d236629b21d4c35704760c1432786e90d8e3cec3c08d8c812b1ba432787dd012a1b1c0408d8c86af11e4534847308ee193c048855d09da0d5c3ee87e115022a141d489a929890ea62fb86090ba229b21abc357150229c485885e914c90d5e1ab841919a6193c226847914d211cc374830504760ea45428bfd03a63f0406b8572875329c42ff8ee086af299423c8a690a96116c327830503ce023c04587ef135a269463a8c1f191e09242c2821906ea2ff43af8a8506ae207a182c05300da0154035805100d20244758830514b20ea4540813f07f629d209fc1f30dba04fc65e902087f70ea4540830514b20f369338fee87831b748108c75135a43a21d4c091060a2964029806d00aa01ac02880691d620e0c1d0c3b3237e42821c1c06d00d601a402a80510e7a2d8c32786e70d210c16182832d815a2a02182c05300aa01a4035806d00a20e0c697832d21d226bc4d88ca510ba02f4045808d022e2944a8a80e114ca17841824383865a02f4045808d0c9e1b943f789af194a2f1c08b80dd14a10cb63f789b110ba416c850430587ae10f216fc42b21a9085e5388a85298a17fc1468a688123195c10b8a81012229d43a78fef03ce093c3708a611c2629943f785e1136210f442e83d72a29093e18287ec8123023c10b8a8101161b7404890e9135a31d4127821910060b7c3f08a84842f02b410b832d1fda29d2196ca590476198c19687dd15021b748748c0b084d0cb6048880304320cb41d98c7511ee4282196c1f3011e022c12442178cae08ec4eb832d042e0b0c5c7437d8e9e174a196c23b13ae0244134868d0ba50c16605902085bf023c04687ed136221741eb8408854f1cd43e0821305be0c12048c0910dda2a02048c2a70d9a023c0458de9135a31d4690824f04321b3432b808b01221dd437786cb20122982153c6e50d9a1f743f28a8114d20a9c3778a60854f014c02a806900d601b40288d2f0476022c04887f1135a26bc63a8d21194a109c24e842b086a29942b9808d017a03848fc8a5083b319440ec41878cae453205cc5e50bc621ba055c965136e19d440b81e7073e4d9a01fc69f017202ac383803f1676061c4a193a506d22cdc66687d3070e2bd46828acf07660c247a8856b0ade10aca7980bd144e3e9c598873d0919061e01f80b901562ca4550818713f20d9423d8f5116260f3464c8421227e2b8a0c3c0ab007e3d442b583830add00fe7a880b901562ca42b780bd030e2b8ca7b84e109d20a9c55081b507422b3c071806713f20d9401f8538854f37848e980d507823bc403383032a3d061e055856f0172061c550836923a6333477887d30faa0fa48e48bf101aa006c14881d182a64f441ce4187815615bc05e80b91652061c3e987df1626469c4478caf22322b3c071880716a622bc8e6933c830f02e4055810b017a2ca462c909d159e425448a83b30bb220cc2748caf031623cc3418e4081572ca405c869f0abe16cc2d78beb15422bd40c387dd0dea074456780ab19322744571802927d22454401850f0bee086476c41d1815a061e34f85b303a2061c56741d181721c1c34f85af0b6601341b283f91652157c5f58aa10bbe2c7c2d283cd19322b8c4578b531e2a322a0c3cb3715422ca45078a850abe16942d78beb15ea05844ac88f1119e223404c8aa116520c9c05c823b149a2a140da91a71aae460c19683fb08160f4c317416188ca03cc5b08c8f256a35748788d411a6e0a9a055c69f0b66157c5f585a501562bd459483270e020ecc1fd83d51542274464c8ae307660c241938a0f150a050459b81611066376c05e81e70ae615b42239331029a055432a8bc682c3119446788d716c2323c65290f9017e469a0a0c7dd0c9e528425c86930e7a079c61a40ab8b5e1a7a000c3270022000c0b0823b002200042b1802103a223a463483ab06162ca42ef8979055e13fc4288413113e24ac0a080ab000a071ca754161995e0ea20a0c56311d2449c9cf81c70b9202aa000cc6912f213fc2b182af00420744474830b07a2449c9cf81c702c221bc4c481411256172400080aa82830abc33387130e9902ae2b18c6912f20abc1d584ff03a2008443788c510d622ac428889f11d20c2c0fc8d8905aa02ac0a0806f030e0df22b6c74f080d158e6578bd4880f1944723437d8542449a13ac65116ed028e2268572813f02f42af8715014610ac226856f01962ba408587ef0b7a26b42bb8d21114200248ea81f8802300ac6348011148e25e427f873d03a232bc185809f0bbe179451c89fb17aa079c157886b245e3fbc591899b06fa09ec2ac409f805600446348b150bde27dc1d5897909fe07446578bd5055e351444c886b110e21bc456830b0662079c51a800b1eca3794523855f0e7a23a4a7a8fef03f248bc58c86d713361fcc05189ad0e2a032c690844d04ea2ba2008c02b001607444748caf18d20eac1858011163a27dc58a8a0d0bde25e487f8d8909fe17a45b9886f10d62324462888717aa0cc4336809f0fda324c6a1401183a231a44bc90ff0bbe13fc2f28a3913f621ac65783ab06162f5491680108017101c231800b11d231a44bc873d0986058a209c2af260a104a261c7db10824b94680877710720f240d2912704ee1cdc415852d1fae25fa203c40708c737940bd8a050056101e65783ab0616413c0bd85b31542) (ReplayFast.packedGroup 6 0x39c0638a31019e29040178031006a28e40bd8a4d0056210451a8ba30aa60b7c50c8581128a225c6a7417b818e28c451c8031006a17fc42b858681cf28b42f48a38818f033c520802f006200d40638a3d01ce3e24514817b143207c450e86df049228b421a8499122e225c6a78a388493033c52080e71fa907c60bd8a19019e290407387dd006600bc018810f0dea28847e98357145905ee0678a4101ce3e2451480c7147a00cc01780310b5a1934510830903e205ec50e41f18dea3eea0bdc6df03e632a2073ca3901ce16942f48a2c81cf031c0678a41108202b45268a21065a28d40738a1d03e200a2073c0c7147a033c52080ad0dda08ec07386df1452370c324836a81cf210452680c7147a033c52080ad14421bb43ee8033005e2cfc2dd88b30aea05ec3ba865701ea27c4a2740c781ce28d41248a21018e2934196c50b11be272494e8a38818f092406380cf14821b9c32787dd10821df47e9833881cf033c52081f71442142c46e800b01ea0cb450a40c7819e290407380cf14821b9c3ee8c65066a28d450a8a252172286451680c7061600cc017803122f90cd60678a4114721b9c3ee8c650bba28b2124c0cf03ee2902073c1f71441033e07380cf049228c419a8383147a1b443698a29124a28721c1c2491462039c06783350d9a3f4c51687df006600bc0188121101228a42d686d9143228744b38a2106af0c248724335849228c407387df019e00cc01a83570c72190c31d8a45147a1d3c19a86ad0ebe1be44aa87c11016234440443619072383c9dd851a86af52fc19ac97b11ca092451880e7006600c41ae835f062203d41eb8a1b1499039e19a8a19149200cc01a8e91147a1fbc4d28b610d3200cc01880e70d9a1b5436b92b514522874510804909790cd65248a3900a700bc01881b500a5039e019803106ad033e0738a2d019e29240198031066a29341eb8c4b06bd0d5e4d689a517362d8494c94be866b00ac19a40e7819e29240738a21049228c40198031006a3a4451e8357135a26945cd8b6106be35241ae83d7144a1f3452686ab0fc630cc36a89711452168c5fb4357819e41fa073c0cf1492312c28540cf86ae210452680cf147a092451887df006600d45108a3901ce1d84522836119861b443698a29143a16a46464361949a00cc018897b173623944e5838306c228921c1c5d7253a28d2073c63b006600d435789731736272c5ac881f103a03d41e485f70bf628d43d08b531489033e1c180cf01ce20641248a310fbe00cc01a86f9000603d41d08c9d148a1d3c134895513ae194439c841f0b110e86510897b11ca142a067c0cf0707210452640cf94721a640678a35018a378450c824914621f7c0198031006a0f5c1af88e111be2e6c47a8c9d2102291471080f4819f1be41248a31005e00c49c38a19019e353a073c24914621a641ab80e714410d5e1248a310d320cb451680c5066b178451a432d8b4a142c184886511b90c163378929135e41fa124c249146a177c51c42df8bf228e2124c02b149a28e442b802b149a28e42ff8031006a161a10bc6550ca6121a0c7c3131d3d04fe0a580ba81e325f4562409585220a240a7814509be019a048c0f516b2002c4e3408f815a2b0a046c83b106e0fb43c1897e808f03cc1ae835f0f9e063c42a401d80a20074633804680ab014400e802f16e901462a3843d00aa0144534833d14e1022e079806d87ae13ca02aca5129ce015454085b31a0a296481583b3214232c488c405180a2295402a8a8100da0d9452c830906d229441d9809511ea234c1988d35017a39d4532406d80aa2a043ef805114aa539c035c70718c9015602a91412a2901a60a4806680ab0f5c19a4053996e0452028c06900d6014c036805100aa02345fc809115021b5c5f1806900d6014c036805100aa02345fc808f0116024454086d729b902561d990a08123024452c8095214254541cf83a50792297418d83d7150a1f6c50d8841107620e47768956812b01a4035805300da014402a808d17f2023c04588f511e223e445a8c1f12ba025436686d90da6298453a80f11cb22a1409f81e70446092209fc06900d6014c036805100aa02345fc89551a9a3ac2078c2170b5e0b5a04ac8b500d201ac029806d00a201540468bf9011e022ca6e409180d201ac029806d00a201540468bf904760c9c1d990a111ea22d40488d2f0da6109a048c09514fa0ecc85088f5116a01a4035805300da014402a808d17f225540f390210db2024453040958766428447a8911116a01a4035805300da014402a808d17f20e8439e8b630122298436c902103ce0b7c73c4091a1621a22046c06d00d601a402a805100a602447588095060e023452c80f115020ecc1d090a1070623d40f38efa81e3023452c80f1079a023452c8095060e079c1d992e9214103c60468a5900a601b402a806b00a201a40488eb1027e34ba046c32d012a0c6c52e80f1011e02341e58ca10811093e21f856a81e3025411d86cd0dc203c45304095812a093c540830503ce014c02a806900d601b402883c11a5d093e048805300aa01a4035806d00a202547588b63015a0e8452c4095812a2a043278bba812b025453086e1060a079c1274095860a079c11d808f01160d5c04a8a8107521f843f28a8514d21fbc4d689a518ea307c12482190f7a1d7c422881d16b2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x102e028802f29c9101e02886a087f7014401786ba879b01440179336874300bc0288f908557014401782aa870f00bc0289176870700bc2ac4357805e48d219cc051005e480219ac051005e26d2196c05112710bf602890fa85bf00bc7ee42c780a2179a161c051005e3e62160c05111fd0ad601780511ef90a5e017805119090a1e0178848850b00bc4264283805e2dba13bc02f00a22d2a139c02f00a221da136c051005e21ca039c02f00a201ca101c05110a10806028886e80b3014402c41e580a221aa0e8c05116e5059e0288d44827f01440178868812301445cc405d8fba03143ea87d300ba16bc0488c9b027e059c2b5856f087e038c03d80671de20a1c100828326c1059e3ee80c500ba16bc09f87db0122326c01f87d50fa615ac2b7843f01c601ec0338ef1050e308480294a301ea17f43af8219062235aa09fc7dd0fbe1f6c062805d027e07443858387005e01443ed803f0fbe059c4fd8b09074e2a5a0b3c051005e1f6c01f85af2162157c3ef87dd02ce27cc53b416780a200bc1d983d7061234442ff833d139244d44ed8a991536234c46f87490e96285c2f781671a890746385803f15822b141c38151867a2a2a09fc7dd018a01742d7856f012242c43ed87d5000603d4139842f02a64f44249409180ba02443ee80c50b5e1084032856b0ade4cc421f94f30162494c142820105bd02463ef87dd018a017485881630e0a16bc21087db01220e1c0018ab5027e09dc2b5413f8e0a1f7406285af0fb61f543e980850a8a4dac11b8f79222604fc25f843f02aa0a1479f8982827f1514237853302aa1f0c161898281231f7c3ee80c500ba42c40b1935f0b5e1f6c01f8091137a26dc4b48c1f1a1e17dc9b29357215a15c421586730da60f5c40f899302a21e92048c7d5102e0e7c60c83570add0176048805d0eb6017404887d31c8e080c15d813f0fba03140e886872662111c058856f0fee14a202ec13f01221f7406287d300ba391c0e886872662113c22380670d92052c2b781ff0fee146202ec091027e09b43ef87dd018a1cf402e9331089e111c3468067029605340f282779cce12b20f2c7db007e03d41f08e1d026e1f743ea87d3010a0a5c0f28219282a311c6b5405d8e7a024409f826d0fbe1f7406287db007e1f542b9856b017a16cc1f390950bee3c542ec912b001a141427681a5002e4c6407a82fd1832273c02e885d130d09b63ee80c504da09dc2ec93310a0a546213bc7df0fba03143e981830ff61ffc8318277280e15cc75980b1095a3ce42e842778faa113c346924e84db1f7406287d31c8e08140e886872662111c0a587b483a31f4c942868e827f02443ef87dd018a1f543e9874f080e07441f491c9095a1384033826d01c6081409f814b0c661752136c7df0fba0314048874f0fa607448e484ad09c20fa420382c700ce1f6c1078597115e05344b683c283a302443a784070fb61f54104820d056a080c1608b6d0a22165a048c7df04da09dc3bc84ad04da09dc21787d50e5e074404842bd9b764aa2048c26d04ee35cc3bc809100ca03943a987dd018a03d42b587db0faa1fdc3fd87ff0f920c0c15d82bd0696000a048c26d04ee10bc3af87df0fba03143ed803f0faa229c2708d730e5e0cd40338ba7280e037c9a285f701ea024478d8ac1157a2b241d489c884ef09b43ef87dd018a1f4c1398277095a174439993ed065a2f8213bc7d304da09dc99e87dd018a1f6c01f827301ea0f848138d73066a15aca0380df0fee1fec1f387bf0bee1cf41d2913484ef1f543e9875313ba1cd481382b30f8a1fd43e142738fba03143ea87d327e64cf40a685d916e205dc19a426d8fba1f6c01f827304da2c8c5758b21164a119436883d722f509ce3ef87dd0fb600fc5868b0f1616345c13985f7280109ce3ee87df161a2c2c57386d116b61f6c68b8b0f26be00fc3ea899d1d6e088c4e38c1f155631a44c087a1015636249b98f15073e306413b893484db014401787db007e17fc3ee935f0fbe03143ea816306721b345f4823b1a1e27244e3896918d20e841c18a6706d23b0440b80f50bde17b41cf93df0ad610ac1398679095a079c01082ad010a351449a937f04da0c0c14a81c3296e367c7c243c1867a2a3a1d4cdb91a0e35049548a98874316cc1c1c33d151e2a6c3688a988673058c3ed803f0bfe1f749af87df018a1f5420b83391a1e27244e38c1f138631a4055842b102e0e7c2b9856b0b660d5c60c43398fb61f7c3ee8417067203d40b187db007e17fc3ee935f0fbe03143ea8d0f07ae27244e3913512d236e44e18c69073e2eb42158b710ae615ac3ff85b31b8a42521abd09516e10ce63ed8163007e17fc79243358ae615bc2d78d72865b005c90e42c78faa0b1c10481ff0c66173c03380d901750c1637c8cd30f690b7e3ed87d50fa624d49e4925a85471b6467d42499592167c55941f1a8d23f3c55840fd80a200bc23280070fe1039e1888ae0819f52a459b40a98e7614b44a540538cb2196c080403380a200bc474831116b23c6c1f08fa522aa45d428f8f7d00e602a405288c512562f2c1bf82a3208d00c618f8788805f039c0178a49019e142c5108a39006600c40298a1906be0f5c526802b146a03f48d08a30819f23944d880ce82f7154c8b640fd8aa600bc18240cf805e41fa063c6f7006b11e42d580fc805f) (ReplayFast.packedGroup 6 0x2ab44fb93cd110a0a040b0c6030c0a17b42f78248822b00fc08a8ac302422c5c02a8aad13ee0f5c25f4115807e043c57c80ad1632058458d81150397378454a416180aa2ab40908e77162d045618d803f021e2be40458cdf1d0601ec19e8e75160d043e2af8de480ab379402a8a95011f1c1c0c940558116023c7428ac3021e2c640908b170116023ca268ae9162a042c4fb87071fa617b42f78b07079e06d40b0884f136e256444683d307aa47cc8c180550229043e045808f162a042c08786f515863f4c58383cf036a0cf401f91b5109d023e04581cb15863384085808f074e2c1c222cbd31fad0e9e0e58ac3213615d2047c08f0397072c58389f710820e9c01f41cb93ee39d405e884108f600fa0c9c08b06d22d0a090c1210326210401f4193811627dc0c98aad07ae072c0fb8ac30437465c1aa8599103d072e58c84450396064c5568de10939072e6f281cb03ee086c56141cb9bca2a540c98aad1632072c24ec49d158515364eb896e893b27dc19dc3d704460d520e5cb1910321be404583d70aea2c1c2d28c6503961f5c18f833b1209072e0c98aad0446022c0e588df1b720d7c0758cf90b3a2c6c22d8c9c8397022c4e481ca8327064c222caf90bd22c520c9c193011609ac026821b158615349a0421b952a27dc1d3849d160d064e04589f71c52064c561847b017a19ac2224193811633846f2412183262a54090821b0aea2c1a10dc08b0df2048414688088397477c67c8b1a8327072c0c98b188397022c7458aad024200fc1eb89f704460d5456186f912d5048637c8121160e3f4c6f24121824210cc58a821b039510ce04580f5096210cc41b421b8df239642d98de483272f7c2d684508243022c090864f0dce064c6364121963217dc04586f90436048428d86230f0a3d8c1718ce884372c5437c8e590e2a2c6c321808b13ee2c1c3ad8ae908ca1e04556909b1d162b0c54a83cf0612058476c83b31196086c4db8225102e17bc2ab8783850616aa3c0cb0704460ff436c899f152a16cc31047799cca2be238ac74f0ca2022c38a877706c11c56680874f0ca2022c3bb87148eb72c548588b7e8e2b20e44e287328e27021404086288a731f3c5e88c8f0a71142e28581668b2740ec71c84890dde1dfc2c94703951e2b9c64c8aea848321045d782410a4e0afa2a7c22301162e148a783c90a9e00fa380cae90bf22baa37bd1470c5901c631180708de702143c189608d97082c8b546bb863a2bc2356c07b0add1a862c08a988d3b3fe405d4693810a1f64624914a8d1b111c191415182a22b02343ca97161203cc3c946838cb2243a337c0e106c6082c30f4649992a36443e880e48b23164405d41e3889e078a318c5df163118be57386d91619179e327808b16a1153610589f906ca30c42b4861e8a93037c0bc44ed83461522263c155098d07be329865501a5078e3ac8696810707bc1dc920a80bb283c5018761140d010e040815300ba005c0f1804306362e3498c404383c6017400b81530086131c2b54043a366010c2d988a703c601740418e670ae6185403092aa8573343c01f404383c6054c04080430c9617520f1d41300b9010e015804302a642cc0b181e3180e4ef441091c105e5078e59e859f290a4ee49ae913480bb054c2ea805d064606940d182b9114d01761918153236606941ce8a2303c613b402e87d889db0c8c8d981a502a60e7451181e31dda18742fb87d900560e7c02187e70a9a205c4de89b7192e307c3f793bf1679125e6c48b2e8087054c0418e2b00860c8c317839d0fa6175445381a3057213b4511850503aa391a15cc153072e444c27083c3092e019a021c0430e9e0fa2021c4470ca6005c2f38e2b02a6020498c831b008618542ea40439cba010c15c4615802e020414a85731b0e451a2f3c1530102017452d85e70baa229c0d286150ae618bc26e84e900ce0a540bb91468c5f296c2c48a228c2b111c2c493308bcf01740a985e7088e0c8c2c4903f2225179e02e8a5b02a638ac88987d70636397438082b99c621a5416282b88baf103403d45cf82aa1762080c101017516ae3a3874502cd167e5938b1126b617e40158b1c8b0b06cc0d78a7f02cd15b64d28c8f135a2e6c29cd3af0b09022e2b6805d0fb600fc3ee808b13f62c54591855307ae167c2d585391589022e2cf85df0b56022c2d987db00ba00fc4fb8ac30b6b40ac23d45ab9bc2022a2cfc05d1bc9022e045805d152a177c54b408b8ada1f6c02e803f011615d22c0c33d164115d64e88b148adb01743ef92da8ac72c6469e8ae88ab303a458445478e062c322a2c3c115cd0ec61d8947c8a730aac46f84268a670a0c0b3424984da059a0c7c249165502e64f9847b158100be017818e80a3014405c416180a20582294c051245d146601780511465145e01780512309143e017805116bd04a6028802f0251142e028802f14ad13ce028802f149512fe028802f0f510d56017805106a912f6028802f0c61001e0178051000d12b6017805114a5127601780510b69126601780510a2d117e017805108bd003e028802f001d12360178051225d11ee01780510ff111de01780510d3906c6017805103610e9e028802f074d11be02894b6887b00bc0288852837701440dd4435805e367a213c02f00a2285a20cc02f00a2394a20bc02f124d104e028802f0c29)) (q (ReplayFast.packedGroup 6 0xc9c2b7856b017a10fc1918b55079220844e488d32231082601f83b3064e02bc137803f01161c2c057858f06460bb41e4936b07e60bbc21093d50bee44d439e816304124182177c62d0b363bcc2b7426f8b1e0c8c04590b1213a0bb44a0936b07e600342178301051e0bbc385808b257e422413787c3095212cc6ea857085df14446bf86f7016a166a176cb550add002e01f800b138e343a138c973138e09c2175c1ab07b64f5a13fc3d706a9096630790e304d903ee9c480fa846f02741ad42358e6a3f643e2421b861245fa02dc235046e0bb41778e568097012c02d927283ef21040458437123a25fa08ec259018a07dc0a8410f8bd2157c087827f1589043e0878705043616a472c803f07ae27ec2af808b064e11ec1848355174238a494b811d096d086e2af86890abe37942af80c90056285401f80ad01ea118c562410f93f6157c1758ac504362a5c1d1803f021e28541b443a38abe0b5a10dc55f05ae00fc22885ad05d62b144fd808b07ae0c248758355097a1e8c203866716462c841758ac513f6022c1d18419007e11444a78aaf07ae086a228c2eb158a157c0648451142a03d4231c4631ef511462f08054883321040ec845087470bac2af83a303b216e404443a38abe057401f8ac5152e27ec1b4c41901e90bae2af827f815a1a220e0c1730381044e1ad8d83022509960a7839684b31bfc062864f0a69084e17384fa83b32104376877d18c2064c5d789e50c4a162c0434193908231b20c2c08107da4c620a0c31d251503c69f4808b0c9e1b9c33040c981e205644208f6a81830304064853281e3022c015803f028203d40c28707032602b4078800b11ba271c1258b5904321d7c401931b0f2a12720c9c02b030a1c1c0a080f5007e03140c981d901e2002c46e88f30d0e09fc2ca41d9830a1c1c0628193028203d404585f719c201349a081d91d0635642ea9471293609620ecc02b007e12740b187951fa106160a080f5062200ac01f84c3000602b49b28cb511ba23a41e885f7074505d63a981d88283022c015803f142a05d40c293650dda02b4078830904260504014421381e20564376803f0116130c10994a10bcd084e18483b307ae4d5c0b184bf003e3e9a0c2c02b007e0f5c0458a1502ea127402185f70ec2477c4e387a126ae1be452d81851bc20c6c61981070ca625c45d54185811603c4326919716860da426141758bee427448a4159811617dc1328185093a34047b5817501ea285440485af02b105d60c2849d0bee34047b5803f06e60f4410983110ebe50e40ba89c6842717dc0c2849d1a0200fc1e88f6b04ca022c3f4831105d6130c74280f10016084c46e88f3138e03149b28fa51d1245d4644895b1022089c139868708f6222c13f8e2701f10bae2fb8185093a34041d2803f04ca022c109936513a632d417a88dd05d61f02109c3730cae200c109821914c63edc2e988dd05d71cf46fd41858bee06147b5808d01ea0c441d284a700aa0bac26194630a9e190c65a88dd11d20de42e58fa8811b022c04644a787923dd20c2c2eb09860994045802b007e0f5c25380f1101202b49b291df139236e40628e4d0b5e1b640c244a7805600fc1eb82eb098609940458327232e129c8ef936510162e8c1b544a780561d92175c575005600fc2cc80f507a2022c742870f04ca19ac06282eb0c9e2f7c35b8e8b0c9a16e440f875f0206129c508466b8aea00ac01f859901ea0f440458e850e1e0994a26895b1016193440f91df0ebe1e549b28be50206193c7cd8a108b3315d4015803f01163a1438782650bee2854021944d12b60f5c2cc80850c9a207c8ef879526ca528452d8847121919361eb89c911be1a1c13f897d27b22a4a2ccc3d7009a1c3c006830119d21d7c4228d55103e31fc13789c9119e079c46f809912fa1a1a2bac08b0bee3dac2ba808d01e915d602a808b1d0a09941b9880b06d2177c5848ac501d2002c46e454f964609fc58644c3955e09fc555449d964a2c3c13fc5ff0bf200fc015805484cb127401f82650bfe3dac04585f70dda1c1438386f904fe0314585815929fd1276132802b0bbe0152132c08b0bee099437687050e0e1be40468b23011617dc7b58a151b6e056602188af213a10bc3a982892a0a056439b8511204e2e0a132c5f704ca3dac376827e84cb03d43768b2304ca2c8c2fb86431a022c92132cb090e0a1c1c5758265155d10ce7f4832c874f2cf457a8b3715422ae41118c4e842f113410b8e1285171c24145425f84022332090c3b3066e441405e8dd30ced04561da92a51e0901561d38055155a048458b825f1586045420885ba822b0154556825f1586048458b81f3022a21041d38b1501161ddc680843301ea39fc49f8527057e0c2404c86ed119e2c645b0854e886728342dd88cf1dee1cf447384c284bf10cc07a85750e0a2ba40908b17015a2c6431d811510822c5402a8aad093a097c54a84650c9a2c1a219c5750e0a2ba40908b17015a2c6431d811510820154556808b06e639fc21985f70a362c1c1fe878116f62a522bac121162e02b458c863b022a210458a8055155a022c3f4896b10122a5424e80f50866286c2fb87810bd21de224ecbb31c4d0e9e0908055022a2ab458b86df15d2072e9728de4822b2c5402a811501ea000c0878af9039600fc0908b17015a2c6408a80f500aa) (ReplayFast.packedGroup 6 0xa3c53742f1962e194426a4231886a22a20eec747075a3c120e2c0550fe22c72054c0bd01c2469c54a401380aa2c743f789a718d202a4009865f038a2c5c0ee8ad705224f1452d878d17821d5c39a850500ce1cf4118881716ae0e7c0a08ac283bb26945b089a700aa2c7405480130792077458c865f00220c445618b6506b60c741028aad13aa33441e741c5934a2d844d38055163a02a400983c903ba2c6432f863b038a2b5c0088ac3063a275458383110a7e0d6c55683cf03fa33420e2c055163a077458c86cf136221744d38c690152004c1e4865f03862c544fb832105224f143c6873520620da439e88170c562d5c2f6839f03ce11bc0e28ac28153004c1e481dd1632197c58a8055163a27dc58f80a90522044c4d389ad134a31a45cd8c1f103e3aa4644875f0c0a3d1439a815b0e7a1d3c40b8b170d9e13cc156862a833f2c5402a8b1d1e162c1a054c3f10027077458c8b1500aa2c744fb80a9162e1b3c3f689a7135a26946348b9b183e004c58f88b7033e2b5c0c68ee503c317bc279419f963e393c72b4013833e004c02a8b1d0fc62c1c3ea80a9162e077458c86cf0fda26945b0863b15ae095c29f8ac3155a07f466885828027004c1fa80a9162e077458c8b1f05e2015458e86cf0fda269460f8b15116e26b45cd89a718d227dc87f80010bde2b5c27986051d5102a60ee8b190cbe015458e80a915ae095c561831d040a129c3f789a519fa2d8465a8aac815302a40cfc7771cad02a632f801701522b5c75a83c302e21d5407680650a220f1a054cb1f00aa2c7461d8055163a077458c865f00022b0c05487ed134a2d843a78cfd026a2ab2054c1dd1632015458e86cd09861b3c2898aad09662c5a009c0a91d6a0f0c0cf8171002502a605483c515ae20bc2aa86268153077458c865f002e395c0548ad703aa07842aa8627104e13ba2aac055163a17dc3f18f71163d13be02a8b1d15ae2c1c3f78555134e26b44d2873300022e6c5b0852d09d60c44561912309de1a5470187bf162e1c2450f8aac8aab1cf456b80550cfa2c720f0c65f002e02a40f087d8878b2b5c02a8b1d0fde269c00082f19d062b0a0eec2f10f0e197c5be81dd03c2251c1e242f18d32197c387801700aa2c7458f82f107921fbc4d28c1f10423dac3f2818b0aaa2b5a178cb1f00aa15c456b8b1d0eea1fbc4d28b150cbe307c5b08d231f6e2c1c10c87e505e20f143ec45718eea395a2aac31107c2015458e8b151ee21fbc30289a5183e2d848aa83fa830b067c0c2412f80aa2c7458b8b1b025e3c72088c1ab01de044229ad2f9095914be0b18ec08a23494c2278695069215ca1f4c14f085d093e12783e884631b240bb80e3120208c2284c24f0d590d5636b87f0825726c442e89a516c2269c47483cb06220e947448f6106ee0864095423184622b0a114c3b306aa0c2411444fb8aae24aa076d4db0a5d02567d2916f01da0242034c28f0512025400684db22b201a2277c5091181135e5838a95079e3b7c42a44c380aa2c7437086d70dba2ba458c8087162d12fe3a481d0896f18ec37584f28077082c198803a874703bc13642cf87aa09da14cd2b906260d6212bc3730463044c56b8001134d075e0da8a9483a7015458e8b1723ba2ba431f8677081e2c1c2aa85b1162a1fc44d28c8f0afd05be4d28c8f135a2e6c5fa846909ae21ea089c0551efd028e58b802b1661021e374864f19921d3c0e984b3089a30c4374864f20b216bc6758cc90e7a334c0eb82570faa021c08980a3072e08c2051c16f014508c614c84b682271ba43278cc904ae1f8482c85af0faa074c66981d702b6113461884b3047616c45178c1703ce33ac39e848b1712028c2fb8f15017a036414a88470c2a0e8c4388e1d0976205c4bc8231075a17b45608a8b003a03cc08940878dd2193c66482570fc21f546698be503a612cc2268c3120b216c46758c1701460364239890f059e021c27781a517110b3e9d39159059d12ee4de89b711be307c41093fc84af1ba43278cc903a6334c259825708e60364051425783a61ba42268c170c9e332408180370f36095a0ebc1770145074e374864f20b216c42d78a2f089a305c0f38cc90e7a122c5f2874f097608140ea81d303ae2ff425f82cf8ae64254167839a897f000ca1994cf074512ee374864f1992334c22694071f810e8e5708ae315762b7c56a8a8d15b2279c1d144b79eca1fbc78289a7073e31a41ca8a36896719542bd43e98ad615bc22480d900cd047e02183e9064605541ce912b051e003205bc9d50fc620fc39a838b0e6a1ccc08f81e114be111c05b85a089530c7c43c449b8d1a126a253c73d0eaa3c14071905a893b1f841ba446381160bfc2b744518cae30ca10bc5b1042d10de3f189e51cfe003428d86e2844f089c1e9835882ff26c442e89a516c20f540bf840486a71b5c11183530fd905961db8164866307bc992409d8612269c6578331136221744d28b61235a1aa478981e5013a42a220cc3d7082f301c91b8d0e8333066489481bf02e616cc2b7440796320ee62ef8b2287471fbc4d389af1e0a3bfc6fb895d07721da43b385ed082d0da636782b1235618aa180c9c90573237c104c5df0d0d002e01f83b3021e082400582b9088a032215cc10f076600fc10482b90e822722104c0c5152212ec69d400b807e0824064800b01ea))) (q (q (ReplayFast.packedGroup 6 0x3e60098113134a307c6608b15002607142ff81331586044c4d28c1f1dce02a458c9289116e09cc445826d118e22a44d8885d16c2269c657881b0612092c3548b85235a089417d81f908120ccc0da80f8838b044c4d28c1f1a1e004a054c01307ae004c58a81331586044c4d28c1f104217dc65f8b07191226c442e83b11dce2d844d68d21134e32bc0548ad713ee0c248a986a9235a09b413b80eb02ce07141638af8838b1f9402a8b1d162a38e42d08ae908b611f429e8323030213f458b86db092904ce02a8b1d0266300a0cfc11502c309b40b085ef212e059a099c013183e0f5c0098133152a208440f8b15036a015458e801313ee1fbc91b89b1076a217420482d102c1028605082368267379400983d72342067a090c3d106ae0ffc44d81d1053e0dea019cc89062200cc00282b4819b0f4460392371e35027e1d284168027027c56180a915ae0c6c00940a980aa2c7458a89f7074a1fbc78284ff0149004e6f280cd013e2b0c58f8b1513aa2c1c08989af194a02a404f8ac300262c5c6f28b1f15ae27a458c80cd13aa2c1c619812124a6113c2b9412180aa2c744fb813306a2082c556837109860482066c013162e027c5618de50c9e2c6408989b110ba26b45cd86530caa1f4c31c8b1512e2033454a8e2715ae15cc097c9710d0a2802066c055163a27dc3378aad0986088c355845b019a2c1c090c0fd15d216c45fb40cdaa1e3072052c3110796269c4d289b111d22d8442e8d4906ee0de42028403053e02942c2401d8f9619a468d40139bca015458e809f1586007455690e90dba269c655801301c203341cf83a515ae0c6c09783511632079c6c58c00819b027c561801301c2015458e801d155a43a44d38c690dba198c58f89f7102e1cf4208906f234215cc5748b071ae6036c07e8b188027015458e8b15003a2ab487489b110ba26bc65289a5191e2d84009809f1586157c4fb8a95036a045409089d9080a17bc2f682f703ca074444380cd0082090c57485090b462c1c14b84d68243015458e8b15003a2ab487489b110ba06d408a89af12ba32944d38cab0dba004c04f8ac30abe2c7c4fb839f074a0edc56b831b025e2c6431d85ed102a07943158673120e079c09083510bae10e20d6c0e127f1007604f8ac300aa2c740d68b190d9e074c56b831b162a07144d8885d135e2574652823b00262c7c2f785ed03ae10ac0908573017a038454a81b5022e045400e41d780aa2c7436781c5134e32ac960874b03ad048658a8055091610ac2b98e03017a0384090807b0fc6275454a80eb084a06d408b85a1092233720ebc9f7162a17bc2f681d11192015458e86cf03a62b5c18d81c5136221744d38cab0c7608ec9608677102a079c6948cd103ad074e58a81c5136221744d68d21134e31a411d89f70bde3b041d285ed0e9607444648d29036a218c31a8a9501c241bc2b9881315d106b611d8055163a027c58a89f7035a1ae436d89a7134a26c46558c6911d22d8442e812f15ae0f2c18885ef1ec2421c76982fb0bda097a097cb1f0fc2027c561866306361144260812f14f2362a0d6c23b1586157c02a8b1d162a27dc574906f152a06d43f789af1362329442e81150bde17b40f2801d110e0332009cb1f00aa2c7400984c30d9e2ab458c816f8cb606b2009c6630026104458d809f15860c740e18055162a27dc0e285ed134e17bc6558c6928a23c74392881708560ab42b9846f01c208ec1b84121962a02f407091d91529027e02a8b1d162a2c7c1d98de50abe027c0908f050bde17b40e98055163a2c5409087ef134a323c4d68b9b134e32bc1d98f050e7a17b42f78b1b04ae2b5c193877702de083c042828f07d6336439b87351e22363a0b7cb1b00aa2c7409086d5162a1fbc4d38caf0bda17bc1d98f051bca157c4fb809d01320f2415783f503ca01640b385290fc6247c31d81ed0ce205bc583420f80aa2c7436a8699091627dc2fb851b160e158c5c884650f961f3c2ab86ab065e46ec157853283a7015458e8b150fde269c657873d192e2c6c1d9825715ae2c7c4fb8b190fc2036c8fb84cb0612026404e817f055e0f241e9820103a20fd413b89950bee146c29d8b0708c21dbc29041219bca2c6c00983b304ae2b5c1938ae90226269c6348caf16ae1cf4107877702422c643f086570dde025c06d91f7047e1b041f6847322c23c441904121962a015458e8de516362ba408989a718d217bc4fb85ed162e43fc02c891f040223340f2890702ce2d5c39e89b110ba32bc6558013044218ec0e98aad1a861c2454a85b1024207b4338816f160e17ac5e4416f886a05bc5a382f1861e0a120e9cb1715d2157c0f98c01024210e42d181d2841f0c9c328844d0936135434a8cf9041e153441887568443015458e84c30d9e0bc4556409f82260ecc1108b19078a2c5c6f28055163a2c544fb89a7136231a442e8b570bde17b439e87470402233404f86d50dae2ba4694821703ad027e58a89a718d227dc2f78b570e8e06ec45588870b560ecc1108b19078a32bc4d28643162e37941d98055163a0c249059119013e23f21e2c055163a1b3c6c48c6b0389088638783b300aa2c7411084111e090886372864f0766015458e87ef1e0a269c39e8caf04410d6e1ad860304ed0eb63f286c086b7269c4d28c69183e04fc40e43219d6a0c8c1cb8395029e) (ReplayFast.packedGroup 6 0x9c08c8489147639d2013c15d0dea16940458027294215aa014c7e901aa006c01b802902ba250c036825c806f05744a180c900c600fc082825d00c600fc064815d01160c2471688df1a0e453c10c931b006e211422d80431dba0012082cac11ade2a4a036c15d1286006c0028163047e01b410c89b7183e26f406486f501161fa418492db0aa6248431c86c30ebe207406ac06303a501b600d800502c608fc0648063137a237c01f84bb229e0c24179406381161bb43be9463108212c449f811b057e51ac3e3853104b61b12030c657051e47dc0c4943a8037057400d808b213a01841f480610116337c32e839100c61ce420f909300c2022c66f83910cba018c39c841f0636083a031cef1003601840a2842e80c3022c84e801b01aa064c66f831b00c21c8c3908399058a018c221844700ce08540bb8bbd0ef61e643ce87970ade08e4405836d149d018e2b9856b02ee1eca030c08b01aa006c0c98cdf00c2018c2b9844300da019a031c08b01aa006c0c9806119be0c6c95585b300c60a24637806680c7197439c841f0ad5018604580d50036064c32e909d00c2048c06f8173023e041403141238116035400d81930246107c2b9412380361ddc045806101aa006c0c9865d0ade16cc84e8739033a001466f831b0ebe00fc7b583011039018e3bb8627034e10ba030c01b01aa022c84e806100c605240c940638b4a15ac031843f088e10748e9864680c30184045909d0036035409180671cea053c0c1819386461cb40c541838246019c2218fd6829f02c466f865d09be3462091c061011642742d280d5051215ac73a826f00db1f5c191841f28b101862d2801b01aa1c8c84483991de201840c1401b82460a2403683230036169405c819500ce15ac21f8447083a191c09ec0df027902e65a2856a8037048c0368391070a0c8c3eb808b01aa395c0ce828f051202e43998b4509be1394033801b0ad616cc08281a30c4e069c0b98572817301b4191814f083a048c14780b900360e443eb808b01aa395c0ce85730ad616bc2d98483020a07040d381930c4d053e091828f0172006c394873d00da0e441c2832306361f5c04580d51cae067414484290886019c0a781b90a91053e002808b020a053c8c0856f108205cc31381a6829f022c2b48179033220fc01f823f057226f205cc0b900da0c8c0a7841d0ae5053e091872900da0e441c2831b0116035472b819d029e068e4208b80829f00fc002873d0116189c29b823f0f621eb44de880911be16cc10440b982461ca403683230636022c06a8e57033a02f439e87d7000a022c7a180df034614c40a7883f01722c4a0d1c08b085215a48c088410f62189c29b414f8116116c298883f007e3b7476b823e80db022c06a8e5702460a2466f87d919f2053c1cb806d0d5a15ac1278f1124f101b604580d51cae337c0a7806d050e02ea036c5a50116035472b8123033a001466f8257051203ac08381a3107e00fc0368018850f0bfc249414f8116035472b87d90cae337c0588123051205240338e75051e053c0068731033a15bc2b985af0a0e121429b88750c4d06761478289008622bc006852d2256173c1c88cde8247035472b808b02460674137ccdf01620e720cec12301aa1f5c18d83230e76107c2b585b3255642543054123811615bc2b985af099e20aa06ac0d5071e022c1c68cdf024605540588149033a0a1c778873704de09c6891857284df4dac2968bae81ab0354091c08b2139035604580d519be19741c5812307e60a1c39d841f1fad048e04580d519be0e2c32e826f0e76048c39c426f81aa09c413780050792107c27282970ad600fc2d980c90602208214bc3ed07d6006a06ac27104de022c191818b01aa1cc41cd82971e2213ac2968d0081ab0a5c420829707da0fac00680d50116062c191827113da20dc293829f07360a24393808b04ae041c05d80d900ce14342b49180853f0a5c1f680d5064609c41c0873709f2036412b810701750a5e9b5808b031618e4138826f0792095c14b85a507e60bba06ac08b031618e4138826f07920a1c1f981a1262a035414bc0050bbe19fa138c08b0636337c84e8c331c420bfc05d81a104e20a1c14b828907022da214bc1270e6e4adc92942878f1e466a138c731024e494c281857284df00ac02183f704de0ba4093925309c21762137c08b213a00ac9b585d50bb213a40c582570cae022c021802b0c5211142d2826f06d6098212bc5b31791092e5928b231612190c9ca4237a6be058c5908b2516462abc36982368487494c271423f8bbe205c1d98ac4846f10041384221835e0f6c202420f8ad61ecc2b941d781ea2b820e9c03f1679071626884cd0a6504ce45e891904fa134c38d41139cae0c6c5bc874f0a221ccc0348c8681f30ecc3f78f050bde17b44d28c970e8e307c15581d11dce0f641ad40a98e9e194439a8e130e66409c99740558cbe49a2009c32d061e13ea002c0130226269460f8d0f00aa2c740548b1901f21b3c58a801302662b0c08989a5183e3b9c94488b704ee269c2ff81c5000a002487e85651145071658a801300aa2c740548b1901f21b3c31d81331586044c4d28c1f1dce4a2445b827704da26c442e89ad1736269c6578cab13ee07140e983b10afa059a0e9c3d700250716367863b25920da40fa830f10363054143840f1989)) (q (ReplayFast.packedGroup 6 0x1fa4046804329fe012c0e94043811a00dc3f4804315ce041c97281d28087023401b808f0192006c014866302c6010c0138daf0da2018c01f83d7020a31fc18d80aa811b006c014866302c6010c0138daf011a023c08686d108ca046401f83d722f6159c5924119806e032401580052136154c11f89b70a72398a086c08d011e00dc064801b0052198c0b180270fd2041c0e9802b000a4b9484d8553047e3b5c4fa4107811e00dc064801b0052198c0b1808b07ae041c89a8ce107660972046c0370192006c014866302c6010c0138daf011a043401f8db707ae344451585df226a27242d785ed0bde00141d983b512d215ac215843f098e19e433981c300421b4c237410d8056001497285df15d5023600d80290086009c3688465011a00ac002855301e2043449e897323de4a5c661410d8da2198c0b18daf1956177c4cd8cc71b362abc18a842d0bca0cd2078c5df16490236021846500521b44245801b004e36bc3318037007e36dc1eb8d1122f627246dc8bac8087006c0138b3300521cfc01b8b0d0a9e2c8c021872b007d010e013802b0c6100a601387e90052074c01584070fd200a40e9802b000a010c044c5df1641010e01b87e90052074c420815900864b940158005004e006c04485b3009a018c2a989f5127a02349a08f310bbe266c1848ac4811b02242d9884101161be440584b1006e0234972801b04820dac4ab88350636046c0c28eed1d86195410283bf1e95018e01b804b80564b6a021c7e900520b5c0e9402987ae04644e489cf11a6237c6838db910ba018c078802900860c241d9919724522ffc04c91ad04520434112842703f216d411890668087006c0b1873d07ae00dc013808b15922b04562815104d6085c55192d9170900a608c89c911be341c03180f10036058c858801b00c6058c01381191392237c68380f11bc201349a0831b006e022c08d8107008604644e48db9004e237c683806301e2006c0b18881000a18c46dc8027003622046f08d07103200dc01491ef1a2e012a083c54515d500a66dc8d070db200a444040f18036058c08783d7103200dc0138a1513de2bfc310824d084e2afca65801b004e2f3450a803701162784436406387ae04644e38c69139236e40878027006e006c0318b57020e03c450a8af913de2c0457f8af72732205c9378eb91c0e17941da8315038903c600d8119138e31a45ab8063139236e401b8027011603c43fe8ac719c24e12078c119138e31a45ab810700c627246dc804b1b72237c1eb8037004e022c5648ac50b8a05441358aa28097009c01b801b0636378408d804b268242c4968824b067a0f040788ddd1535041e0878819006e009c00d808b179a2f5c83c811b063637843d385df000a010e02187d914b6041c3298baa823300dc0648d0e81e3378454e4063938e31a408783d71032009c01b801b102e05ac1da8063142a2f3457c89ef16022bdc9cc8e070bc6134493780d5805e0792031c9c718d2205c1da816b073e2d5c4c089c91b720f5c01b80f10636449406a85af019204641a680630237038c4b88304823300dc0138365023218bc55541199a0e237c1eb89f506821f3c5448b85153503c640c8027006e006c1b98c4715922b2c5638ac113c6190c9b990b11c0e2af427b846502ce386c64e40d58636449406a90530d5a19540a080e30609035601b80638d422c2a01bc0270036022c01b935f00c6286c01f816301aa16940788bd70ffa2ac459583d70d9a088c40f87a318ca27245638367148e39d46dc83470d361aba078c0d50b4a006c01b8a1b007e018c013808b01e20464599818f07ae1da43b3831b02361b345f49387046e2a6c2ef81b5000a10849ea829d077a17dc3258d0f1afe27342f785ed026e2fe407781908237018c00d8a1b007e009c08c8037031e03542d2816326be022c20089c71a1e17dc65192e71cea3f5c68280e30c6e498c48984490a120fcc1c980668233018c00d8a1b007e009c0788f2701aa00dc0b1935f04461b4c1eb840111ba271c5a740f181e203542d2801b006e058c0138a1b007e018c9af83d7091e457440f8e0713be27244e384f71fae16d44b48c69130210ac40b91f30e3219e40b581c708dd03c606a85a5003600dc0b18027143600fc031935f031e2acc1eb881f1392271c4e78fd71a0a25a4200885d08562a6c33c824520a208da06ac01b006e043c0138a1b007e39ac031c0d5004e00dc0ae801b02c616949af808b011e316450d8acb188e00fc17980631c0e001426590b50bb103560ae85a5004e023c50d800a80db543c907403782ba1694829808b14b600da031c03f0b4a022c3d188fa806f169401b94b10add00de2d280270116328c2ce853120b21152013c0270e7a00dc327815d011612e4223818a806f009c00d8162804f00dc056802701e2057201bc0630dda009c0ae801b011600dc002804327d203540368c650c5224340ae8063006e0014021808b0036009c37693e901aa01b46328629168602b419f83e680db057401380ad00da1bb4045880502320cfc2b54119804e02b41b5815d00da2014021808b00361bb403193e901aa0034422832302aa25342ea848717763c4478a85cd24f1035604286930fae19640aa942280db2e8c15240378b82291c05685df158a009c6f18aae80532a246ff8aaa804f02b40ae802900c6) (ReplayFast.packedGroup 6 0x1e6378823314d5009e04680ed23ee1ddc02a80db0cae1f8401580970dde3cec03c847312624584191802710f23c4207bc0d31d8903d607d86c081db023406d87770cae1cd43f0802b01da298c17381db00ca45849198e54802300ac00285df15b2004456240ed8016023406d86570fc200b40158bfd14d6314440184230a561b342408f65005600143f589a7195e03b42ef8a4715b22abc5068ac481db0c7c4ea40d180163d92064c02b018a0012046c08d0e7a00ac00280c50117002c04540c59a7202e6760808f8bbe2b62046c7511de21cf4016877700560014055808d0fc62e4c21b87ab011e018632b8060811b02ac3a88ef10e7a00b40158005011a195c047408d81563bc43a8873d005a00ac002808d011f1fbc4d38cab18d208fc2ef8de5148e038c591863b0d9e373433a408d81561ddc01580050fc22f0c04686c108b6023c498883f0bee3014056cedb147d023e3bb802b0fc22f0c046818917821b0422d80ab1de200149da83230292379496d80d9017603ac0bd408d8fc21ddc37887ab106e24fc41c81a50a5a2f04358408b8bbe2c9a030c06119ca0032034c51b105a3b42027cbb90ee500b6056808d051e1ddc3a786510e6600b41f6800d09ca148c9978829031500b600580ad017202343bb874f00aa19443998069011e00b413486950df61bf40278e31190e0d141df83492262044c2db402d815a02e404687770e9e0154328873300d202ac01592772246140c19180ed0a5a034499480bb0fde03ac4d28c8f017202ac047802b000a379496d808b0aa63dcc2fc8701005a2c8a05cc02b1bca002c05c87d5011a1ddc3a780ad00aa19443998069011e384c05485bd105215ac1cb82ed0a06494a05cc00b0eee1d3c0568651011e0b5c70985bd01721622056c6510eee1d3c399808d005602b437d8691028609a2056c6510eee1d3c399808d204e049437e86cd0eee19443a78733011e02b405780aa816f00ac00292db0aa6177c5918d3d15d502be01580af0009023e32887770e9e1ccc01580b7011e021489193f505ad023e3bb874f011a1944399808f0fc600ac28d883f018a448c15b40c58fc61ddc41f874f011a194439993a3011f1f8c5c98055051e003428d808e816f1d3c3bb86510fc61ccc046802b018a20fc68580b707da0e3c1c0800d037e139429584db0b4203b47798178816f1f8c3bb80c5107e342c3a786510e66023450986910d2a3fb437d80b7282103163a787770ca21f8c1b080ab0e66023401580050a36188c147823d05ce448c24e80c50df609a2062d0270f861b3437e80af8fd626945b085df033502b63f081030dca03ea055c00b00563d92047c4e50a56543c2d0408d8e9e09d2045c74f042d01ae0b1823e8097002c59c8b2f26ba542a021c1631e0900fe21592ac804f0c8c132401b8e6a01a4399400b8086006c07a8027000600fc087801b01ea009c045800b157e00041e888f3138e136478d80c90b5a086a005c00b128600fc00d80af00d5002e00d8027011a1a24021803f0096023c70e806b0b4a1ee40058e0c80d7009c046801b01ea032408381508097010c013801b0b2d010e01b808c804f02b43448de1004e010c045909b051a3162013c043004e013402580ad003603d4035803f01924d040b18f2480d7426c021406380560012021c08d006e02b4013804300d5009e0138327011a018c01f90b1023a0412031c02b0395009e013804b015a006c07a808b0056031401f8ce10b5e058c2fe80ab062237ec814404b815a1a24056804b021a022c670806301574b94035c0c90155018e02585af011604340318cdf08c5009e013808c80c70c7c2c6847109da2f9a025c06300d6012c0458e85023501ae02580ad18c60d94021404b821a02b44208119009601ac021404b908200fc086804b003603d4420803f015a0324086804d02364d0408f89c711d231a44e488df011a0f4438183111bda17b42f7908713b607442a38d0708ca0ea42c3876b0eda03dc13b411f80363c6c07a411b819202b408680ab807e006c2fe80aa823300fc00d80ad06ca010c2fe80c901573a3c055410d815a37843444105821e265a046c08d021a2abc4fd801b01ea043c1d28afb020a046c01f83d102322c8c02190b1252e0c444e987b9164235ac17c8405113a1dac0d58749036104660868119011a042c5d8411ba5ca07640214119821e2bec08c8b23021a2abc046808b04c22bac02183fd16110466086801b01ea02b4a35800280d7022c035410d820a006c0878afb0b4a1c1c72c80af007d041e78d8001138d04165848105005600142a9808d0216006c064885a820b2c24046810b003603d401f80c91e3606f44e4408d952e043c57d8105011a2c8c6f0810f15f616cc00d80f50dda11aa082ca97021e023c57d408d8d32006c04688dd0335023654b810f15f6006c07a80011bc22b12021c10f00862bec0628ef6808715dc021808c8157006c07a8311244a3e947fe90e0811b006c07a84451bc2000a025ca93003603d41d28b09019210ec7d98f1a8087010c02585a50056001472c87070bbe2aba031c01b01163404420877703ee02a441c85a50a360ba4415856a808708ec00d80f5006e2c240218a971bc2066c562800111b9010e0858444806f00ac013402983aa132200dc01b02b9009e2ef8004803700a401b80270036)))) (q (q (q (ReplayFast.packedGroup 6 0x1a411e80ab016e025c39e808d102a09140288087046f3fbc5f286e5046d09160e981b5048303d49eb423d816e08f4038c5e900e108f6053804f0dfa1cf407382290473082c67e812f0d2d08c61a6834b1c7600a210dc21b00e2029c02780970e7a039c1848313062a01bc33780e10e8e1d1410b80850156074c0468239263e08c211cc44f187a1a2c11bc20d0c9108c605b80b500f2044c68885ef139207946838b91050908ae07089d5025e468a114c30900dd086e2f480b6842b132c0d8420f903e1da41044029824e35fc01442099dce06be6448276833301bc05a881f191206643b481af2896059a0cccee7070e207a01ac6ef0069064e0cc8193001907de6d4806e83bf025c028800b057a3b520edc713034d07661c181e4835f06cc0d78248814f198c05341d58f22040c29281370dca40d437941cd8fe6269c634852e83971b3c3f689a718d201aa0e2c6430ec6303a0e1c8fb00c507061da81d0837f08bc35e406b80c6005c03541bd8f9a14e2003c465000d006e02a801a82f31f940bc40158b8200520dcc5c10c4d00162ec80048363174400241a78baa00120d1d49b000905560aa80048297052c0024147828e00120a6c14d0009054e0a98004833b137400241998c3a00120cac4e70009064e30c8004832313a4002418f89c200120c5cbd1275d04a69188128831304ac6bd41858dfa08aa060c01f0181060e011848c82fb0084237417b80ca51e20bcc659261d05ce3bf8b4c8263193c098415d8d9a144a01dc363007505663be849c82a333cc05a414f970e074a0a2c65b1371050e3f289f08127005c04941378c9e05f2096c12d016d04ae7a681d2824b176c00241238bd22afa08fc44d265504760e6883c823702343df41198cae0eb2005c00b20d9044e005859e821f002c24b410d801652ba083c00b074d039e00580e68127002c049410580160ca2059c00b016503ee005879e81eb002c9dc40ed80164d72074c00b1c05036e0058d3081ab002c1b840d180162ada05bc00b164d02d60058a0a812f002c59c409180160dba046c00b108502160058af280fb002c2de407980162c42038c00b160501be0058acc80d3002c54f406180161f9a028c00b1669013e0058b2e805b07f4a53402b80165252013cee705ba09b200bc02b1bca009c030802d00560014027840d01564b6c2a985df0bca178c52389fb16461b3c31d8895168e269c6558017155e2a1c06a40178eee00b4046802700c2013c055865d24ee1ccc0158423148e00142ef8b23112a269464786cf25b6154c31d8b4709be139400b805105162a5c6fa802b25b600142ef8b610bee03a4184801b126223ec2df883e80a300ac59192db0c762bac2328538809f002c0158f6500a200ac002802d004e01841dc808d0eee1fbc4d389ad134a2e6c64792db0c0e23ec01580050aa631a440c870f0bbe17942f18a47002243fc4fd86cf0c7643f402a81e502ce026c142898d009d01460158005005a009c03083b9011a1ddc18f805101a201a4070906f19a2077c0f387eb134e26946558c8f005602dc2b98f8308563032034c02b000a00b403080270772034496d85530bbe291c4fd8a970d9e18ec44a8b47135a26945cd8b61191e2fd40e780f3062a15b41898469065a02441e9835e80a3002c0158f65005600141dc88190e1e262c3f589a7135a26946558c751736323c66b92db0aa6181c2ef85e50bc6291c557863b150e2d1c02881e5132a013c03483190136015456c404f88d2013c6294069850a0ce4826806f0ee5018616b807900c20c6c3bb808d00aa2e4c3f1802d19be0bfc03486ad0ae6114c6b9882b0a0e0a3c28d800d107e14dc1c7859080d301542d1850880c31ddc03c84370156018411d8027005a30ec0158005077200ac0028c69047e32bc40c870f00d2177c2f285e3148e27ec562874b245a0c2402881e5132a01f2034ccab0fc600ac00288190e1e0e7c1d993df076e0ed44f1829b0e921b3c02881e5132a01f41838313005e01a4237883f0cee47744988431157a01c455f407d8d9e1fb44d28b61135a2e6c49582270706089475c8e910a3a1dca03cc02d004e0184055823b0056001452387ef134e26944d88cab18d22d8442e83b90d9e335c05c80370e962b641708051074a0c444668403044e0bea030c08d0eee00ac030808501021acc03c828f0e6a1cdc3eb865d233202c41388de480f31ddc03c8061004e00b4015800500163d942ef815702562b6203cc00b00c202140468777004e00b401583eb27760b8c730865d224613ac28087c30e1a25246f2406180161f8c013802d0eee146c41f806100f200340d0807d09561c3203ec7e30eee146c41f806100f200340d0808d005601f48b080650a02258203ec7e30eee20fc4988027011a1ccc39b91e511b60acc5ed87c280f3002c013808d005a1ddc23a852b0a4a1c3439b87c305661bca030c7e30eee146c41f808d00c201f402a8b931262168403c865d016a52c4a8781bf012e1cdc29b83810512150c0bc8066812f01e43eb808d0eee148c39887c320161bca03cc08d0eee1ccc9f9807880fb1f8c3bb851b107e01f41f740798a461bca030c027005a002c386851b0056385c2d18de4804f02343bb802b0fc203b402a91f7004e2e4c980807900c1009e046877701da015432b91f701b61f8401380f5218a) (ReplayFast.packedGroup 6 0xacc36787ed134e32bc0b281f31ac50ace36787ed134e31a431d8cab055a269460f89ad1736325c25b83db0555097e3a882b282cb1b3c3f689a5183e26b45cd92af134e535c31d8cab18d20ab44d8885d02ca47141ed903104be0b1a0b2c6cf0c761bac9578165096d0ab63a58817055a19d215ec6cf0fda269460f89ad1736269c2f2825998d20634367863b0dd6535c27982c323c50766657899b1dc607620b2c26d23120592107c7ed134a307c12c85e502cd01ae18a8313065900860108d3900d506a65b08c1f0f75008601081a916622ca41078af50d72269c6558c69195e17bc15e809309490af659890ff0db6283c55c81f322e247740f282bd2321083e0d480210916083c049831c841f06a45948a0f1662008400e855f157204ac0f990e9134e32ac63490ff0bde45c40f28907041e3a720c1c1830f7d0aee2fe87ef02a2325c155417385761dd432b8173048a006c02a81a701b218cc05d42b9a99e343a11ac3d91fc1083e04681bf8e7a058c32b87750e6a1ccc15386ef204e509c11a40538de2164c71c84790912014c0df819283f3177c59441a98fde008400fc9a7192e007a0c1d0270e65007e6578519003e44620a7cc8f183e154c304921b19022d7416e82b88267164c24485a303f102ce3078387293a143a010c02104762b3c563801d11f60bcc05986db157a301c68789bb05d102ce56389e30fda269c4d29031195631a460f8b6123e6343c40f8c890bee1d7c09982991d822aec0d3814d029e15f40be867480432b1c55190e9134a2d8460f89a718d232ac36e8acf13c600742af88fb05e647cc68792d3103e322481885f70ebe04cc40b8ec11832069c0a6814f0afa00840e8820912fa02cc16482f6829f18e44c28ef1003504ce5b08c1f0d32058c39f874902ce26343b882c922aa09c470e40b38fda269c63491f30bda278c2f7816703a2269460f8ee7130232ac565845905fe083c1c383d9026500860b586750afa0ab4160401d805602cc9c8814f20f600742f482b6803b1fbc4d38caf18d243fc00e8cab0042060a00ec7cd0039053e0a780b3957e27bc3f780b3192e005c28c8b04829f4e443f789a718d201ac3f789a7195e31a483d814f21fe0b440d4801d05be060a0a7c7ef134e32bc634907b16ae43fc0b18187029e00747c094c2829f1fbc4d38c2f030e24dc64b87cd030614640a7418383061fba168c7ef134e1f343e782d105bf1b3c6f3401d8c8218fc2f8801c85a332ac6178c690aca24ac87f85f305a105a61dd8169174909960a68ef104c9060e4d385650fd6269c63490ff195617cc8d8816705be2d1c1878183075e305218ec16323810c3636d8ae4860f1fbc182cc970a310c069ef8f0481670ecc05942ff8c061d9c71741098f8e04245ca42f99646266c59242f7832609c2178ca791df109c613881a702a6003210fc7d5064611cc6a341f9947615ba060c1d1040209ec13b88ad06b2087c0fc401d81820ccc332801c84630c6c06a823082f7244ca58817b1b5501d65928b2300ea2b62011c64300450bbe3678b2281ff1dd407f42eda2ea145a174cac512fa343a173cb23180e353207fc7e506e9008e4d3892b135a2e6c4d281bd0aa203fc21940218046007c010925d13c505460a889e285c703d440f42d1861e060c4998676859f1bc411a42c788124a8c20242c591ba1d7c47492de857f22f40b342bd861a0bc215dc19104e90ae60398f8a856f2c8436d8aea851b30940d8427f84fe0a3440d8da68567063c002826584ca054c21742a58fde0a7e4d28c1f04fe0a3440d8d0e853b1bc4116429b87ae31fa116c22d0d89037e0a6828b0ae615ac06f807c836715cc6b9800482ef3c8c0d8417182ee05c414585728243269c4d289af136223a460f8ca510ba30a4201840502424c2c55041219042207c64491c505a2104c0da81b302422a3214bc7e50d750a3690d881d0bf62c22145c0051fca069a144c58116150a1e1f68014850b2ca43d386b484ff315c8e88b0881970284065427b87a60b3a13cc9b110ba0ec404e4275887e1a0a138c195036109be0c7873884d723a47e585e30ab617240f2828504f60dfa132c14d04c23d140aa426183221974399425d8cb63892125c47f0495095e0009022849b193c705424b8a4e1a02122c73327e6063c0334241814e07fc09d423d8ce619ec32082ad02f9051e0a381a6846f124c05d413b82aa069a09cc8eb13920de41bb813b02721c4413c8167104a1834136409b813602ac0e94233869a0d4410580d483ab04dc32787e10dca3fbc0ac877d0d1e0814119810303aa50343e1849f1f7d08a610c827e8137026c015421b84461c7a0ffc6551d01029e32984470d1d026e053804f1032086c05b8097016a1cf43a38745011a20542f781e502ce221c04d81b503fe01bc11b823c83ff02dc0da8819012e07fc05e8573089a0214114832f03ce3fbc11ec24100a108a60da88d7195e2574479906b13fa3c4c10bc3d904d907fe05a847a8137157c04b804f016a01a411e806f013601443218229139224844c8847a813701a410b8819011a157c05a864f17ca1b947f7868f1b22111c15d864903fe026c065847a845308a48ef423d842e021440c808d012e19bc11b80d100a2002c36c80f5173d08e637e8238846f021c09b82368453206407a421b814e013c10d82290056)) (q (ReplayFast.packedGroup 6 0x1cc3f789a5183e020c07680de81071fbc4d28c1f134e036400082b880e700745f2864f030a1b943f28ce51506064c0a3800c80db178c0b3405f83ce2f1a025c37d13ae3fb2009c6e50c9e009c4774003800600ac001869f0026007e56289fb060d004e00e80030cc617a43f789b110ba269460f89a7195e31a455f89ef15fe2d5c2f788b7076603e49448ee70bda09b42948883022a0abc0da89a08007007400180b500de074c028801306760342009c051016e074c00781d7002601e400f80970136017c76a401f80c20282009c08d03a628bc009809b00162d5c4db8c1f05c5004e37e874f04d2029c227804a801f00041e889c7197e01ca001c01d003e000c59b8b29141e2b3c55c83b306aa1b5c4d389ad134a17bc2f68c69195e2e6c6478b570e7a003c5898013167649342d5806d15ea11940e28fff04da087430084351a7901b622686fb20c215cc0f380bd1b31004e5ab873d141e0234331870f0ca202a42948e130ebe2dac67d8af4801f269c6348b57134a2d844d68b9b195e2cdc55c86d70766283c3318a2f15ea0c2404c808302fe07a429481c50181000e00f80030abe007433180bf00da1fbc4d389ad134a2e6c60f810f16462b144fd8b09155e4a2474c800f0dae190c3b08b49209a004a087cc1f053603b604680ec80db007c0368b23158a27ec557830506a901b600f8003017e00743f7808d134a307c0768a2f134a307c4d38c69192e343c0a8810108ae043c0368ac8821f269c63485ed134a307c4d68b9b0c861d848ef86d50d4a0bcc9ce85ef20ca0b6417e41018a322b2a076c0a90ebe1dec40e85f70bf609c205fcc1908322b62036c5ef166641942f680bf02cd007e00e808d00da007c5678ac515823bfc3af80a920f1007e03687ef134e32bc634801d0dfa007c594800107662d5c57185df0e7a09040ff80a709360554002852d0c5218cc0d2823681431bf43a78cf9014e0c8a036c08d003a1bf451780a1157a2b3c5628ac9195a269460f80d900da35341348aca81b32b1455d8c190199028600e8a2f0abe198c00f8b371652283c57a86d5195a0c241d9920b02d226b478282af0bda2e6c0e882790a52071413d406d945e113c223804b00da334c2ef802680db28bc227844700961bf46c8830300ce29ec013404b86461bf4328874f030606140ff842f02920364080401f803e1fba013c14d0515008637e8cd3030a07fc036401d804202dc01b804b011a008407681d3016e01bc027801d004e02844e38c690002043c40b81d7012e1cf42ef812902e5028600e8021009e074c0258027027e074c05b8ee7011a03b4037857700e6075c0948b57137a270446988df10ba343c30180f503ee0b8c18480a11e260ad2094c73d0136061c065402781da02dc03780b50abe014436980271392271c4e788d318d2217487f85ed0bde205c09482030cda2324444832f066e34a41878c38804f009c09fc1131a1d009e05b8ee700a222dc368863b01da01bc2af857700e6009c5ab89bd12d204fc04b800b137e477c5db8bb507b2263c13b8679117e07d40f6827c827f01bc05b857700e6075c09f8d0e804f15dc03981d7016a009c04d404b811a008407681d3016e01bc02780b5003a012c089807902be01440cc89c718d20004087881703ae025c39e85df02e7195c3ba80cb037e087c0b9419980f2074c05b80f5197d057e31d8d0f1392271c4e78db918d221749e18129044209dc1ec876d059a208a025c08d004203b40e980b700de012c0af89c70331057e0278c690002043c0eb815f012d066601080b7011a012c2bb81d300de013c03981d702be026c04b8b570e86270442e85ed01ea06620afc7e5016a061c065873d0b76034437882291005032e3ba865723ee1ccc0c19027059d01ce77380b5061600045ac83d11e362374479851f213e11dc05082b48097008407681d300de013c00e855f00a201cc1b980cb0136025c005804b16ae0d0c3a18bb7176a26f44db81ed1b72307c95784991d6d032e076806f016a157c0af89c9138e273c46988df18d2217487f85ed0bde080c44480f503ee3c4c065415f83a622dc773815f0b762d5c1a189bd138207d46dc885d255e09b446382fb01ea46520afc1d3016a009e013813f8bee17ec13281a6804f1d243a588b7004e17bc0b34129a1fe17b42f781d080e701bc0eb80730ec2095a082c387293a09b205fcee7027e207440f8603042d027675b92e1138e0b4c1ef40738c7601bc05a81d7061600041d58973138e1bac9578ee504e601cc13b8887118a027405f8817020a0d0c4de89b7054224844738f6f02be264205fc5ef00ad027603781d7075602d42f78057102e04141a189bd017e07d44b4812880af1d2c25f40218042027400b81630601003e6348b5709fe00044818caf134a26c464b8c1f191e217415591e11d324a2413b826d123624b449788a50e9a015c95282af0bea06dc30d800e813b00849ef8b2108322cc2010c021013a018c1dc81cb013b008404e8b2315922cdc1d98418813b008400e855f0d9e1fb44d38cab18d2335c0f98acf165200042f785ed094a2b8c2ef8265000a069c0c88195064602740c9800d0c6606941e18236813b269c0008ae307660a3c1ce83c9013907ce36787ed134a307c4d68b9b134e31a4655863b03e62b1415682c19dce0ace2f784b683e7) (ReplayFast.packedGroup 6 0x14bc000808f0fde269460f8091135e32945b0800f010e17f404a906f012615646148cbf00bd02563f789a5183e02444d38c69011a003c0df8ec081230ae4571408f8266003a03ac6ef0eea0df43a7826904261ef424f811a80bf1fbc4d28b61183e269c6348b1316122c2c353818d1dca17b42f783e122aa07440d7400f80ea003c031805f0bbe04b202fc00f002e023c04c805e811f003c03187ef134e177c04a40758122003c00b87ed135e3294614800f00c61fb44d3808f18d2177c2f28b2505c201d405c8747062209aa04cc063145e01ba048c0010132017c007801700c61fb44d389a516c2323c1dc8091234219bc04a90e123de3cb204fd32d00010266000805f007602bc00740959612154c03a409185ae003a041cec11485017e007801702c6003c031805d00be1b3c33e8adc80bf19f456d405d8fda269c2ef8c690a5e2b6200ec0010e9e194413084c4801f007434f808d003a003c041805d00be1b5ca74808d001e1fbc4d389a518d2307c8a28cc10e7a024202fc00f003a0234041805d0fda269c4d28c69183e2d848a28cc10e7a017c048c0010ebe33c437e910d19fe1b2c75087bf0ca64d240d4405f833617a402f405d80021fbc4d389a518d2307c8a294390e7a1d7c3b0947f0ca233c439a8733054e4cbc37d9026803b0004007801d166e2b8c59485fd062252445b28aa10cde2ae200ec00f010617f400e86cd00ba28bc22682690fde269460f91df28fd017600080830daa05746138c08803b020c2fe808d001e198c3f689a5183e207c3af80a91d42017400e408395ba51cc04f8b2280e724dc4f7400380062bbc3708ab280bf2bfc4cc87b68023000403381750526069c25184b5288d003e007801115c5015e18c828280232cc459b86cf0fda269c655863b0afa0e945078b2900e60292007c00f16561fbca3a89ff00222b6a00ec7ed0023269c4d289b100be31a460f885d1d82477c15884ff0a51003e0078a0315ba51cc1d287ef22863c144d289b100be015c60f885d06ae100a007c6cf0fda269460f863b135a2e6c4d38cab18d20ab466b800f003a00445848e99096e017e1e89030803b1b3c3f689a5183e18ec4d68b9b134e32ac63482ad19ae003c56a8e99096e17bc56c400f810615dc2fe801d16562cc456d8afd074a0c4420b87ef0bc2003a00ec5fd0106007459b8b0515c618ec36783a5062217843f689a7134a26c48188cab18d223a42a88b6110ba0ab46c4837706f204747b4401d8bfa020c02f801d14062bfc0488094803b017c2fe80830aee1b3c3f689a7135a26946558c691736307c5b08cd7031a498400e8011012a026202fc5fd15ba279c367805f0fda22141a989a7135a26948188b9b183e45cc25b409993320c441764095874a1fb44d389a5136240c42f88c69183e21740c68f1b16b22004285840281231b3c6fe403388563caa00ec01d057a438c2bc831107c23edc01986450129020e04181571316269c4d689a519562e6c60f8cd7012201cc56e8ae3154a2b6456d90e3150e3b9c0f040919316055c4d38cab19ae26945b089ad1736024404c8b371652028c55c81890c760c442f685ef150e36fc5c281d10a3a0f3204cc98b02ae269c6558cd7134a2d8460f89ad17360264595813515610266634818d01322c8c06785ed0bde3b9418891550c06092204ccc69031a004409a8aae8123262c0ab89a71956335c4d28c1f135a2e6c56e8ae3154a2b6456d8a870581020e11d805f012201cc0414091800205b483780990d9e024459b40999642524454c4091874a0334591408380020e942fe85770fda269c63491a11d8213fc09040738fda269c4d689a50bbe17945cd8c1f164627ec59482591641017e56e89e715c6059456d404d864e0002010c5e30bca059c1d088bd05a9007e2fb801e803b0f948f140118bde3b9425b4001800202ac00081c3003a00843be87e102b2040c10c845b00221fbc4d28c8f16c2018c1848359079220fc2fb80ac802300843f789a7003a1b94000877d0286193c008832313a9008600081c3002e018c01087ef134e0c242ef8b090aa60be2010c00100c601bc00081c3002e018c00e855f004228bc07887ef02a2269c4d689a517362d841dc8c69061208fc2f285ab0e8a1d1c00180731fd207641128eb906ba1d8c1d140218042007400080910fc6070c37e805f009a1fbc4d38caf0022296c425913280bf28bc00e40218002018c0378021021600040e1801700c600742af805f01e20ee4039c0030fe6269c6348caf047e17941848bff0376266c4438991223100860008063004201be2f088ec8043007408f85a727ea113c223813d0041017e22693f4809702cc0364027845e4f8a00fc981042a1c5a007c3d1134a05fc60f83e30a2d000e36b86d5154d000600080b70bbe000405b81d300de02d400e80030dca193c00781d701ea0c2425e81e71fda305c0138bc68003000400f8b288003177c00080732091004e3ba82a68003000400e80030dca193c043804b00e62b3c55c943315ea1b841d9920b0026017a039c01d0006000402580730fde269464b8c1f02a20ba407c810080e70074001800115da0aec7fa40018002412400081230fde325c0a8851880030074001864f17ca06140398acf01260ecc78287ef0e7a269c1268001004e2b8a039c01d00062f943278185010e))) (q (q (ReplayFast.packedGroup 6 0x1d7c01c8bcd0bd21e9a01cc74f0ca200e204fc00106c6082c198809e81931784063caa90dae2bfa062cba915ed02ee55786d7164500ee002811f001e01bc000808d00760c6c05d874f0ca2029c13281fb0072034c34e842e8177000418d80c50ca619540f7815501763fe4a8781db2845031600086fb0aba40d49298067029a03740a08daa817f262c2f085e313de2aa457e8aff006b2214140820e800b001403780050bbe2ca400cc00123420a92002c019006a07c404680050fd6269c4d28cab18d2260460f8b610d3e030405f81bf27ce519c02cc05927210016000800f003200d40f887eb134e26946558c1f234203a42158d73036200142fb82651a1e3caa01ac03500861a7a01ac019018a01bc06380350549031e0ab89a5183e015c13f40c5811a006402180c1037e3c1405c87ef134e26946558c691302307c5b0939128ce016436e94e880b318f40b5800f06e648c478e857d055a0164100891f118a0f5c68786b509ea0a643b482508183262c06080c50bd20a12062c00f014e0122060c7eb134e32ac66b89a5183e26b45cd8aa915fa2bec57f8ee7110a0aca021d06f0001009e2f080428033009c0fc80c1004e01bc0008363001e0c6c02b8cd1227e06e40fe80190187177c15b4019801e1fac4d28019183e2ea2060c027000241bc0374043861a2bf2013c23b004e010c34f80bf012201340b187eb1bd6269c4d28cab16c20edc1da939128ce0f5c14c863d0e4a15f40be40bf801e029c0488048814f000413280c2809300043f589a5183e003c132831b014e049c6bf8c870792322c1fb881f024a06843af80c4808700041b1800f063644841cf925304be010a013c00120de1a7c000870906c601241fc906f001e0c6c05f80c10172058c19580271e8e0a5493e8934817300040078265018600040078265063602e40938d7f190e322c1fb812503421cbc062c73103221ca402f8244818300048378afb0106031c9a58da6817f0004026906f047602fc3f589a7134a32ac6348b610182058c9c885f30be2519c8f983d7053205f439240c18002003c13280c101870a44480865f24a61d4413740c18002003c132906f06c60c6c0538d7f190e322c1fb8197024a06840c880f6817f0004837823b13de2bf457d87f102ca269457f8c1f018e344457b40b98002003c929825f001d029e00087eb134e31a4007839f24a6097c9f3408395fe1b3c57e4073800237ac4ba8d96801b00043f286f10286097418f80d3001a4d349fc400d8de201cc3e387bf060600343ae40738496039202fcb8b000101764228bbe80731ccc39a82a7031e065401c932e80af468400040218002164c01a805300e5003e007802100ae0174064805680bb000439e81d480af029c05c87ef134e31a4041800f00be0084053805701721fbc64b805c8173029c05c8d39228902e6010805f014e003c02b873d12c650443f789a7134a23a460f8b610bfa0a345078ae316762c140ee83a50e8a0c445b383790be602be1019332815b02344af8648814f029c0628001001e00845f286e5010e017c39e8137011a1922053c001001e008402f86e5010e015c5f2806701c615cc22387ef134e31a403a820502823fbc1cf887e81332ae43708af480bb13fc2f0881516022c144f78ad313321d1c188813880af1b94043877506fa3fb41348a63142603fc5e286c4804300840b1805f00ae0264031802100b9029605983b500d902860008f1d085603a204cc02102c6017c04c80578cfa015a04cc02102c61fb44d389a5195631a460f807f102e3a3404c8021039902665718adb15b202566608d0f23e617b43b4840a81234e4436d838880af2b4436d8ada8043026400b80950e1e017c05081f10fda269c4d689a518d223a46478091141e2b8c5988af516260e9476085530e960c5c010863f085a11745c885c3083500862f285e302ce015c0104091802e017c04a8099014207c43f689a50e1e17f404840a1802e1c3c00780930bfa300c048c00f0d32307c5b091d101222b5204cc099002e025438787ef134a307c5b085e101410266007809500be02940f880170bfa1c3c0fc87ed134a307c62b8098814b00043f280170eea195c3788ce5100609740a1808d19d20c7c03d825b04a60d3a006c0011de21f943ba86570de22a0c672825d02863cf400680d7018502860078699160a024456940998fda269460f8b61001e1a640488ad8812b02640078063011e025204cc00f00c6017c378802501321bc43ba86570fca04640a18a8304ba4c040c981a3034d0096000877501423bc43a980e30ae64874415841d14c60092050c001011e1dd432b87330e6a0984862831f053a009403d822f0f5e298a048c31107c245548ba83fa811f00043f287750cae3a0c25481790286064437882131779021e000864f206901d60a5828a80bf017c031806f00be005c031800f010e058c062407381aa04c202fc001001e1bbc2fe805f011e1fbc4d389a5136230bc6348c1f10ba01cc8a280910e7a02643278137206a157403a80670d3e519c0ad8c89074a16ac400810481331fbc4d38c69228a1cf44d28c1f012226c442e85fd011a003c80a87750f820bd47af408f80be003c37787e508f2061c0f5864f048e1b1c3af82190fde269460f8b6119822164571405f801e021c04787ef134e26946348c1f0122) (ReplayFast.packedGroup 6 0x3c00287e50092051c003848921ce19640828000801300d40b180090fd637ac4d389a51956307c03f816b0066178c2f083b5160a2c040598166806700d40b180091bd61fac4d38c69195626945b08c1f1302519c02c869e8013003c0728019006a058c00280090fda269c6348817073e0354076814d017a26bc65289a5183e4e8408c803f16750026004803502c61fac6f589a7134a32ac60f807f0bbe179459280a51651002600c823b006a003c00480490fd6269c6558055006603a2004c23b006a058c00c80530fe2269c6558c6900fe01545988009167501560b187f1134e32ac03f89a5183e31a401f937100133c7431e84fd001100fe5928d11161d00d601a806f006a00fc0074035801e006432b877527e6001401a80d5014e001406a800f01ca1ccc02a810d042201ec26f8100817f195c00780050dde004c06a80a6806b028c00780e5003200d4049829f0fe1028e007811f006d01ce0a986ef258e1af4946847302a901263f280e5000e05340a3865902aa06ca01ac6570fca04d409f4019806a018c0378035002e058c00c8005001e055c4d38c69102e0e7c6558cd7135e32944d68b9b18ea260403185e50bc64d7c07283b501aa036c0e8807301da079c54c8ab116562cb405e91ff05ca044413b4035803200d4007804926be058c00c800501ca1fc44d389a5183e028c9af816316562cc4596937b003f007c75b40a381aa01ca024c0190092028c05f885e8147012434f804900320302024c00f0e1e00640ab89a5009200dc051814e814f1d4408e40a38032055c4d38cab19ae269460f89ad173632ac2ef85e516122c845578b291d322a1c25b403781ca097c1328105006e048a024c00f01fa006401ac157134e32ac66b85df0bc62c8c5908aaf006a2ca201bd48d01b5006600c82d700924d7c0b1801904761fc44d389a5195631a460f8cd7102e0134051816b0ac217c41568d97006e2d1a024c019047601243f889a71956335c2f080a3960a2bf40b28afe8093003c00c803f814e012434f4019807e018c00c815104760014051935f0fe2269c4d689a50bc617946558c6913022e6c647881702362a645958b0b165a073c30383b51fd234ba08dc5e50bc619d4156811b0392071c47e85530b8e1c7458740a3802e00fe00c81510476028c01f404d965605a4598403f800a1fc44d38cab19ae31a49af82850bda002454c82891661002640b816b0abe0014156804d0cea00fc0f2811b00fa241c004848b0871028e387801902a208ec08f87f1134e26942f185e5195631a460f814f19ae205c0ac83b516622c4c0f2863b0aa622ac4d9892a8033054411d80a3002e003c07289d50c72018c3f889a7134a177c2f185e5195631a44c08b61102e335c1dc8b21164a0ed433a82e50031028e0ae80a30bbe0a1201fc7ed134e00fc2b540a3a6be15dc0a8855f04761fc44d389a51956307c66b815f1656028c0b4cd4d1659057e634881702d632ac33a82ad0afa046c101904b039224aa0aec1510476003c07e87f1134e26946558c69183e178c2f28cd7102e05745958b3121c6183c944826682bb177c1dc8165165105460b1801702a105660b2809e829f2c340a78b3682a31fb44d38cab19ae269460f815102b22cdc94e8b2282b31fb411d81f9134a307c0b2929d164105460b1811f801e0014072811504be09940828067072e038c84240fd81ca097c13281051afe0bda04fcba9161500de0e4811a8033074408d827b0531001e07287d8800b0014031806f0032003c0728007013e0014070803702b22f0c5f28d8d021500de00280630772001c08f800f01ca027c0018019006e27ec5578b0901fa2baa01bc037000900060bd8000829b0bc4000414b84620002026c04d047900a60148000829308e40004147852e00020a0c233000100b60168000827f21e4000413d99e20002097c12f000104e62848000826f29e400041358d760002086c10d000104c60a08000806300c4000412d82ea0002094c9710001049e30f800081af035c000407b80f60002092c7b50001048e0938000824304dc000411d8486000208dc04d02f90466a288000822b242400040e981d20002087cdab0001042e61e800081b7036c000407780ee0002082d2530001040e91f80008203495400040ff990e000207ccc310001038e071800081c3038400040f786960002078c351000103b61a6800081cb0c6c00040df877e000206ec20d00010366102800081a7081c00040998416000201dc1fd000100e61b18000803300040028063001e001c18d822b00dd001e002806300de0004002801702c6003c031831b000e3c141cf8f9503ce177c0448aaf08da2c92003c001001e0c6c93e81ac800b0004007831b000a027c01d80191652001c32786e5010e02b42ef80d2800f000400c8a0f166e00ec57a800f0636001404f80990fda2ae40038b1300ae1a7a00cc001000a003c18d809f007600e4001864f0d9a021c056801901a500e601c8019803201ba02dc0010636194402d844b10f100e6000803b001e0c6c002809f0072193c3729035015a034e000874f19a60efc0a680dd0282443a067ce210001033658680cd0a962d72066cc1f161a2bfc599854b190214d201cc0010072001400787eb134a0184710829a80730004007831b000a027c3f689a5183e023402b83d7103e)) (q (ReplayFast.packedGroup 6 0x240f88003011a02fa003c00300121b34002800f01ca001c32780870132048400c813d178e1d6406f810b1c7600440b789ea8023001c001864f00121b3404c8bc7001e04843ac810b0032001471d80df027a021c0089251021d004600780070006048439e80990eb2042c32780090d9a2f1c07c813d0032110406b8145005d001e004800700c601bc061800f0006001c00b81630fc205bc07287d9026e3c141cf81390ae603b407884a104aa0c92003c0070022009c0b187ef1e0a26942f085e5076a307c4f78b0500962c02013c0110006001c00480930052061c01340298fde269460f80c50bba00a2008c0070012024405c8163000e3c141cf8011005f00143f789af194a30a44d28c8f183e3c1434f94671412530c19e8e9901e60ed457d83dd23fa12b2008c00300121b3400787e5028a11e4008815300ba0552003c0070012177c15b85df000604cc014c2a51651001e0518163000e3c141cf8003001e028c0088153108a000400486cd000a0394046807d02ee1c4c31485311e1a24d411683030529001e00180090d9a003c072808d1e0a0e7c0088153108a001c2b780ed01e215cc25782630f8d001e001800f026e038c003802901a600ec0338155033a09d2014c003001e054c42280090d9a039407b80730d7e096c084401181ca35fc07f8c8b034d000e01480630012004400180c88023003c014801100320b5a016c0090d9a00140078651025a1d3c2ae81fb020a019c06a8030805300a40018009018e17a405d4029802204f400187ef134a307c01a94670d3e17a4173400380220024366800f0032000c011c44d0ae60056071812919a60492008c00900220cac04140118022018c00485df05de0222008c01100121fbc4d389a518d2307c02686cf14062cdc599809516450046004816d1316028c00880090fde0ee44d286cf183e027c5984011801e045407280110cbe0a44016893521ce0412008c5a3049d002600482d700210026011800f0012006400a8009001e0414227803f005e011200ac00f0012004400280d5007a018c072814101b6038c06c801500520a1c058401580c603941ca8397052a02c40408014808b00240078105089e1574074403f801e004400480e513aa04bc017c1290ae5008e00b8011808a004401180050fda26bc6528c29134a307c4d38c690bca217c2a080b300da16ac8f84011807e1fb44d38045160a17cc0088009001e03940c088bb1626008c59d8005154226bc6528c29136221744d28c8f16c226042f48047266a03cc6d691fd087a185c87983d312a625443e6802f06be16ac20a82db0e2d01160048045002100fe008800900460114004800f01ca060400287ed135e329461489a5183e00fc11a80551612343c57d86130c2217cc02940558fda269460f8235000a26bc65280091852269c634800f1dce0bfc2f6827704da01540a5839f1bd617bc2d540558dca193c04c8121178e1cf40ad81c1102d0116002800f01ca1b9400c803397ca021c06a810500ce038c076402380120044009c64f0dca04f43a7808d002500463f689b110ba26bc65289a7185e002400280110abe00cc49b8055008a2cdc5508b3b162622ec0238022808b1fb44d38c2f126e157c4d28c8f183e31a402280cd0fda269c6178937134a2d8460f8059161e0f5c6f680f3103e06f4351835e80b31fb44d28c1f046a17cc4d68b9b0c86477c37583db00a501560198009001e010603080ce806700443f689b110ba26bc65289ad1736269c4c08009000a01040198a0f166e2a8459d86430be63fa42a8804700a61d8c60d8eb90a2a119c3c1871680a709b413b85ab1e0a17c40e04047800a003c07281ab07aa04440238404806715dc3f689b110ba26bc4ae8ca5134a307c0048005001e03942f08045006608d41eb85e900a500ce0028c29008a003c0728b3307ae4a2401980538a2e20040888047873e02f40a04045800a2a6c6a68a9c8083003c2f0801b8e9e19445f882f680231fb44d28c1f002200d400d80110fda26946478b61135a2e6c0048005001e00640228041141e2cdc5508ab916764934111821b1ffe011c035404180c21fb44d28c1f0012003c68785f70c120102022cb0d1a2e4b42020c00714b6194c09d401b80221fb44d28c1f003600d201ec06501ba040201acb0507ae50b200dc7ed135e32940048005001e28bc00c80d500362a8455c8b2915ea041c0da804103ce045c05e8126803700143f689af194a30a44d8885d12ba269460f8d0f006a3b9c301801b15360f5c5598b33036a38dc11a8160803700143f689af194a30a44d8885d12ba269460f89ad173600cc00d403585ce2c92019d289116e06d4773819e80372a747268a888033026437e814903c6334c071810a80230024007813d00320024328874f027a1fb44d8885d135e32944d28b61183e26b45cd8005001e0394614803315fe2c145488aa92512035496683d700ee4b4c687914f008a207c8188e3706a617dc01e87cd062a1d7c07580ef0316006c139827708be00bc0e88ae5081a13c42f1805f002100ce00487ed134a307c00780fd03f2023472780a88033018402d400980320b5c00440198012018c00c8005001e039400b877d02c61fc44d389a5195631a44c085df102e0224592839f023218f439280d503ce08ec0b786f101e2046c0a1807a8003) (q (ReplayFast.packedGroup 5 0x5c409840078006004c002c0010156000400381d3000a01a400180b7067a01e42ef80210091001e00080b703ae074c0028069000632642ef928700f2023c04d4005800202ac00080b70bbe0004003808d016e001406881d3009e000c0218049037e00dc0428079012e1b7c68889c912d20282003c001000a074c0eb83d1074a023400181bf1d8244d44db81130fca169c0d44005800200e40e9800300860234002810300ae03d41cf8113226a1cf4065809a800b000402180b70006075c00289c718d214bc2ef8024800b00040e981d707a2023405b8003197e01e4727800c800700040558001011600140008007001e01e400181d300a2006406880090016025c04d86430022021415189731736272c00f40118df6008a005c003000e003c02040098002000c0e9875f0022002a003c0010006074c0eb8007027a034400b875f00122d6200bc00103ae001c001800f00c20072008c08d0151003e000802b0002074c00180110036002c04b80510032034417189c91b72003c72640118002075c003800103a6075c1e883a500060144328874f027a034407380fb04460b146b5400f8db228bc042400380060004045400380060016000802a800700040e98005000601e40078069067a02da007c001009e038402180b70366021413281de8007000405b85df0002003c034801101a2013c0e980510502221436980b7000a0dcc07e800100060144027863b03a6025c04d800b002e0bac302816b013a17b415f40178002074c005809b012e0144027863b000617bc2f6820103a2231413b86030139004600080b70bbe000411d800f00d202dc0da800500a2013c31d80f501fa000400181d300a2025c04d800b27ae477c0b583b5138e273c2f6820113022174466871908120b2c163400f800202dc02b8070800b00040288005005500264e488df01f5001e00081d30136002c7e840058002074c05b804f000a0004001806903ae0f440738e27250e23d447884ff0e9617bc46f8c1f03a2089c10440058002000c0eb81d3016e177c1e883a5009e010c04285ed00ae01e40898cbf08ca248c79285ef138e0aa43e7874b015e4172001c0b50003004416b80070006000400280090d9a021c008864f001e0394056873d0e9e06040174005802e0004001864f0aba003c0828011000e00140a540178002001c01640118002001c00180090d9a001400780e50065000600380010022018a000c0070012005c0008007002300242ef8b210dba2aba000c0070022058c004812b0006003c07280011e0a1fbc1cf89a501b6307ca46937110e21b744c94011800e00240088017a9d21b749c84011800e) (ReplayFast.packedGroup 1 0x1005600040558001016e177c001800517ca1b940438067002a15cc223800700ea))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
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
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h27 h28 h32 h44 h46 h58 h59 h61 h62 h64 h91 h105 h112 h120 h122 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u110 := (R u46 Z2329 46)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2454613 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3095,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z876,Z3926,Z876,Z876⟩,(R u32 (R Z1608 u28 28) 32),Z2389⟩,⟨⟨(R u71 Z311 71),Z3408,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1032,Z4009,Z1032,Z1032⟩,Z1794,Z2573⟩,⟨⟨Z513,Z3627,Z513,Z513⟩,⟨(R u120 Z1196 120),Z4118,(R u120 Z1196 120),(R u120 Z1196 120)⟩,(R u70 Z1935 70),Z2688⟩,⟨⟨(R u7 Z694 7),Z3803,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1456,(R Z2192 u44 44),(R u120 Z2839 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z905,Z3947,Z905,Z905⟩,(R u65 Z1676 65),Z2424⟩,⟨⟨(R u1 Z376 1),Z3462,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1063 6),Z4031,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1827,Z2607⟩,⟨⟨Z563,Z3683,Z563,Z563⟩,⟨(R u121 Z1260 121),(R Z4140 u112 112),(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1979,Z2729⟩,⟨⟨(R u71 Z729 71),Z3841,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u32 Z1482 32),(R Z2222 u105 105),(R u120 Z2891 120)⟩⟩,⟨⟨⟨Z161,(R u120 Z3295 120),Z161,Z161⟩,⟨Z955,Z3967,Z955,Z955⟩,Z1722,(R u57 Z2497 57)⟩,⟨⟨Z431,Z3521,Z431,Z431⟩,⟨(R u70 Z1100 70),Z4053,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1847,Z2641⟩,⟨⟨(R Z602 u5 5),Z3721,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1301,(R Z2035 u56 56),Z2759⟩,⟨⟨(R (R Z791 u96 96) u112 112),Z3879,(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,(R (R Z1529 u96 96) u126 126),Z2276,(R u120 Z2907 120)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3351,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z987,Z3991,Z987,Z987⟩,Z1751,Z2537⟩,⟨⟨Z463,Z3577,Z463,Z463⟩,⟨(R u71 Z1142 71),Z4087,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1886,Z2667⟩,⟨⟨(R u46 (R u6 Z642 6) 46),Z3771,(R u46 (R u6 Z642 6) 46),(R u46 (R u6 Z642 6) 46)⟩,(R (R u27 Z1348 27) u59 59),(R u46 Z2122 46),Z2817⟩,⟨⟨(R u65 Z835 65),Z3906,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u27 Z1547 27),(R u62 (R u46 Z2335 46) 62),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3099 u122 122),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z884,Z3930,Z884,Z884⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),Z2394⟩,⟨⟨Z315,Z3417,Z315,Z315⟩,⟨Z1039,Z4015,Z1039,Z1039⟩,Z1798,Z2580⟩,⟨⟨(R Z526 u91 91),Z3641,(R Z526 u91 91),(R Z526 u91 91)⟩,⟨(R u57 (R u27 Z1220 27) 57),(R Z4124 u112 112),(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,(R u70 Z1947 70),(R u120 Z2692 120)⟩,⟨⟨(R u7 Z701 7),Z3816,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1462,(R Z2196 u59 59),Z2844⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3244,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z921,Z3955,Z921,Z921⟩,(R Z1687 u105 105),(R Z2430 u112 112)⟩,⟨⟨(R u1 Z383 1),Z3488,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1071 6),Z4037,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1832,Z2617⟩,⟨⟨Z573,Z3697,Z573,Z573⟩,⟨Z1274,(R Z4146 u112 112),Z1274,Z1274⟩,(R u71 Z1994 71),Z2736⟩,⟨⟨Z739,Z3860,Z739,Z739⟩,Z1487,Z2257,(R u120 Z2895 120)⟩⟩,⟨⟨⟨Z187,Z3319,Z187,Z187⟩,⟨(R Z972 u28 28),Z3973,(R Z972 u28 28),(R Z972 u28 28)⟩,Z1730,(R u57 Z2505 57)⟩,⟨⟨Z440,Z3546,Z440,Z440⟩,⟨Z1110,Z4057,Z1110,Z1110⟩,Z1851,Z2645⟩,⟨⟨Z612,Z3742,Z612,Z612⟩,Z1312,(R Z2059 u112 112),(R u62 Z2770 62)⟩,⟨⟨(R u1 Z800 1),Z3883,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1534,(R u46 Z2283 46),(R u120 Z2911 120)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3373,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z995,Z3995,Z995,Z995⟩,Z1760,Z2551⟩,⟨⟨Z472,Z3591,Z472,Z472⟩,⟨(R u71 Z1150 71),Z4104,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1895,Z2676⟩,⟨⟨(R u46 (R u6 Z651 6) 46),Z3778,(R u46 (R u6 Z651 6) 46),(R u46 (R u6 Z651 6) 46)⟩,Z1421,Z2158,Z2821⟩,⟨⟨Z847,Z3912,Z847,Z847⟩,(R u27 Z1553 27),(R u62 (R u46 Z2341 46) 62),Z3052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3103,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z894,Z3938,Z894,Z894⟩,(R u1 Z1647 1),Z2399⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3434,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1048,Z4021,Z1048,Z1048⟩,Z1812,(R Z2589 u122 122)⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3654,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,⟨(R u57 (R u27 Z1229 27) 57),Z4129,(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,(R u7 Z1965 7),Z2704⟩,⟨⟨Z709,Z3821,Z709,Z709⟩,Z1471,Z2205,Z2849⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3255,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z937,Z3959,Z937,Z937⟩,Z1701,(R u46 Z2437 46)⟩,⟨⟨(R u65 Z399 65),Z3508,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1077 6),Z4041,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1837,Z2623⟩,⟨⟨Z577,Z3707,Z577,Z577⟩,⟨(R (R Z1292 u28 28) u58 58),Z4152,(R (R Z1292 u28 28) u58 58),(R (R Z1292 u28 28) u58 58)⟩,(R u71 Z2002 71),Z2745⟩,⟨⟨(R u32 Z751 32),Z3864,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u32 Z1493 32),Z2264,(R u120 Z2899 120)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3327,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z977 u28 28),Z3979,(R Z977 u28 28),(R Z977 u28 28)⟩,Z1741,(R u121 Z2519 121)⟩,⟨⟨Z448,Z3564,Z448,Z448⟩,⟨(R u7 Z1120 7),Z4078,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1869,Z2650⟩,⟨⟨Z619,Z3750,Z619,Z619⟩,(R Z1320 u122 122),(R u57 Z2074 57),(R u120 Z2782 120)⟩,⟨⟨(R u1 Z811 1),Z3896,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u32 Z1538 32),(R (R (R Z2323 u105 105) u110 110) u125 125),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3380,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1001,(R Z3999 u112 112),Z1001,Z1001⟩,Z1774,Z2560⟩,⟨⟨Z481,Z3614,Z481,Z481⟩,⟨(R u71 Z1156 71),Z4108,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1905,(R u120 Z2680 120)⟩,⟨⟨(R u70 Z667 70),Z3784,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R Z1426 u91 91) u96 96),(R (R Z2167 u105 105) u122 122),(R Z2829 u56 56)⟩,⟨⟨Z858,Z3918,Z858,Z858⟩,(R (R Z1582 u91 91) u96 96),(R u62 (R u46 Z2346 46) 62),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3211,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z898,Z3943,Z898,Z898⟩,(R u1 Z1656 1),Z2419⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3441,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1055 u69 69),Z4025,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R Z1823 u44 44),Z2594⟩,⟨⟨Z556,Z3661,Z556,Z556⟩,⟨(R u57 Z1235 57),Z4134,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u7 Z1974 7),(R Z2722 u61 61)⟩,⟨⟨(R u71 Z721 71),Z3833,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1478 u125 125),(R Z2218 u105 105),(R u120 Z2887 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3259 u125 125),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z950 u91 91),(R Z3963 u112 112),(R Z950 u91 91),(R Z950 u91 91)⟩,Z1715,Z2488⟩,⟨⟨(R u65 Z411 65),Z3514,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1093 70),Z4047,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1841,Z2632⟩,⟨⟨Z590,Z3713,Z590,Z590⟩,⟨Z1296,Z4159,Z1296,Z1296⟩,Z2011,(R Z2751 u125 125)⟩,⟨⟨Z766,Z3874,Z766,Z766⟩,(R u62 Z1499 62),(R Z2271 u112 112),(R u120 Z2903 120)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3335,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z981,Z3983,Z981,Z981⟩,Z1745,(R u121 Z2528 121)⟩,⟨⟨Z454,Z3570,Z454,Z454⟩,⟨(R u7 Z1127 7),(R Z4082 u112 112),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1880,Z2657⟩,⟨⟨(R Z628 u69 69),Z3758,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R (R u27 Z1344 27) u28 28) u59 59),(R u57 Z2081 57),(R u120 Z2791 120)⟩,⟨⟨(R u65 Z828 65),Z3902,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u32 Z1543 32),(R (R (R Z2327 u105 105) u110 110) u125 125),(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3386,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1019,Z4003,Z1019,Z1019⟩,Z1780,(R Z2566 u58 58)⟩,⟨⟨Z496,Z3618,Z496,Z496⟩,⟨(R u32 Z1174 32),Z4114,(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R u6 Z1915 6),(R u120 Z2684 120)⟩,⟨⟨(R Z682 u110 110),Z3791,(R Z682 u110 110),(R Z682 u110 110)⟩,(R Z1451 u61 61),Z2183,(R u120 Z2835 120)⟩,⟨⟨Z868,Z3922,Z868,Z868⟩,(R u32 Z1589 32),Z2383,Z3085⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3096,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z878,Z3927,Z878,Z878⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),Z2390⟩,⟨⟨(R u71 Z312 71),Z3412,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1034,Z4010,Z1034,Z1034⟩,Z1795,Z2574⟩,⟨⟨(R Z521 u91 91),Z3629,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨(R u120 Z1202 120),Z4120,(R u120 Z1202 120),(R u120 Z1202 120)⟩,(R u70 Z1938 70),Z2689⟩,⟨⟨(R u7 Z695 7),Z3805,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1457,(R (R Z2193 u44 44) u59 59),(R u120 Z2840 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R Z3236 u59 59) u64 64),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u27 Z907 27),Z3948,(R u27 Z907 27),(R u27 Z907 27)⟩,(R u65 Z1679 65),Z2425⟩,⟨⟨(R u1 Z377 1),Z3465,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1065 6),Z4032,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1828,Z2613⟩,⟨⟨Z567,Z3689,Z567,Z567⟩,⟨(R u121 Z1261 121),(R Z4141 u112 112),(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u71 Z1988 71),Z2730⟩,⟨⟨(R u71 Z730 71),Z3854,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u32 Z1483 32),Z2251,(R u120 Z2892 120)⟩⟩,⟨⟨⟨Z162,(R (R (R Z3313 u96 96) u112 112) u126 126),Z162,Z162⟩,⟨Z957,Z3968,Z957,Z957⟩,Z1724,(R u57 Z2499 57)⟩,⟨⟨Z433,Z3522,Z433,Z433⟩,⟨(R u70 Z1102 70),Z4054,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1848,Z2642⟩,⟨⟨Z607,Z3722,Z607,Z607⟩,Z1303,(R u120 Z2040 120),Z2760⟩,⟨⟨Z792,Z3880,Z792,Z792⟩,(R (R Z1530 u96 96) u126 126),(R u46 Z2278 46),(R u120 Z2908 120)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3352,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z988,Z3992,Z988,Z988⟩,Z1752,Z2541⟩,⟨⟨Z466,Z3578,Z466,Z466⟩,⟨(R u71 Z1144 71),Z4089,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1889,(R Z2673 u56 56)⟩,⟨⟨(R u6 Z647 6),Z3774,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1415,(R u46 Z2124 46),Z2818⟩,⟨⟨(R u65 Z837 65),Z3907,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1549,(R u62 (R u46 Z2337 46) 62),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3100 u122 122),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z886,Z3933,Z886,Z886⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2395⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3425,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1041,Z4016,Z1041,Z1041⟩,Z1799,Z2583⟩,⟨⟨Z527,Z3651,Z527,Z527⟩,⟨(R u57 Z1223 57),Z4125,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u70 Z1950 70),Z2693⟩,⟨⟨(R u7 Z703 7),Z3817,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1465,Z2201,Z2845⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3245,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z925,Z3956,Z925,Z925⟩,Z1693,(R Z2431 u112 112)⟩,⟨⟨(R u1 Z386 1),Z3491,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1073 6),Z4038,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1833,(R Z2618 u59 59)⟩,⟨⟨Z574,Z3699,Z574,Z574⟩,⟨Z1277,Z4147,Z1277,Z1277⟩,(R u71 Z1997 71),Z2738⟩,⟨⟨(R u32 Z745 32),Z3861,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u62 Z1488 62),Z2258,(R u120 Z2896 120)⟩⟩,⟨⟨⟨Z188,Z3320,Z188,Z188⟩,⟨(R Z973 u28 28),Z3974,(R Z973 u28 28),(R Z973 u28 28)⟩,Z1731,(R u57 Z2506 57)⟩,⟨⟨Z443,Z3547,Z443,Z443⟩,⟨(R u7 Z1113 7),Z4058,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1852,Z2646⟩,⟨⟨Z613,Z3743,Z613,Z613⟩,(R Z1317 u122 122),(R u57 Z2067 57),(R u62 Z2771 62)⟩,⟨⟨(R u1 Z802 1),Z3884,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u32 (R u27 Z1535 27) 32),Z2289,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3375,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z998,Z3996,Z998,Z998⟩,Z1763,Z2553⟩,⟨⟨Z474,Z3593,Z474,Z474⟩,⟨(R u71 Z1152 71),(R Z4105 u112 112),(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1900 u69 69),Z2677⟩,⟨⟨(R u46 (R u6 Z653 6) 46),Z3780,(R u46 (R u6 Z653 6) 46),(R u46 (R u6 Z653 6) 46)⟩,(R (R Z1422 u91 91) u96 96),(R (R (R Z2164 u105 105) u110 110) u122 122),Z2823⟩,⟨⟨Z849,Z3915,Z849,Z849⟩,Z1575,(R u46 Z2342 46),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3104 u122 122),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z895,Z3940,Z895,Z895⟩,(R u1 Z1649 1),Z2401⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3436,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1051 u69 69),Z4022,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1818,(R Z2591 u122 122)⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3656,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,⟨(R u57 (R u27 Z1231 27) 57),Z4131,(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,(R u7 Z1968 7),Z2707⟩,⟨⟨(R u71 Z714 71),Z3823,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1475,Z2214,Z2850⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3256,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z945 u91 91),Z3960,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1705,(R u46 Z2439 46)⟩,⟨⟨(R u65 Z402 65),Z3509,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1086 70),Z4042,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1838,Z2624⟩,⟨⟨Z578,Z3708,Z578,Z578⟩,⟨(R (R Z1293 u28 28) u58 58),Z4153,(R (R Z1293 u28 28) u58 58),(R (R Z1293 u28 28) u58 58)⟩,(R u71 Z2003 71),(R Z2747 u125 125)⟩,⟨⟨(R u32 Z755 32),Z3866,(R u32 Z755 32),(R u32 Z755 32)⟩,(R u62 (R u32 Z1494 32) 62),Z2265,(R u120 Z2900 120)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3328,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z978,Z3980,Z978,Z978⟩,Z1742,(R u121 Z2522 121)⟩,⟨⟨Z450,Z3566,Z450,Z450⟩,⟨(R u7 Z1122 7),Z4079,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1874 u5 5),Z2651⟩,⟨⟨Z622,Z3753,Z622,Z622⟩,(R Z1321 u122 122),(R u57 Z2076 57),(R u120 Z2783 120)⟩,⟨⟨(R u65 Z821 65),Z3897,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u32 (R u27 Z1539 27) 32),(R (R Z2324 u105 105) u110 110),(R u121 Z2936 121)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3382,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1002,(R Z4000 u112 112),Z1002,Z1002⟩,Z1775,(R Z2562 u58 58)⟩,⟨⟨(R u27 Z484 27),Z3615,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨Z1158,Z4110,Z1158,Z1158⟩,(R u6 Z1909 6),Z2681⟩,⟨⟨(R u70 Z670 70),Z3786,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1428,(R (R (R Z2168 u105 105) u110 110) u122 122),(R Z2830 u56 56)⟩,⟨⟨Z860,Z3919,Z860,Z860⟩,(R (R Z1583 u91 91) u96 96),(R u62 (R u46 Z2348 46) 62),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3231,Z35,Z35⟩,⟨(R u27 Z900 27),Z3944,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1661,Z2420⟩,⟨⟨Z368,Z3443,Z368,Z368⟩,⟨(R Z1056 u69 69),Z4026,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R Z1824 u44 44),Z2600⟩,⟨⟨Z557,Z3663,Z557,Z557⟩,⟨(R u121 Z1249 121),Z4135,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u7 Z1976 7),(R Z2724 u61 61)⟩,⟨⟨(R u71 Z723 71),Z3835,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1479 u125 125),(R Z2219 u105 105),(R u120 Z2888 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3260 u125 125),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z951,(R Z3964 u112 112),Z951,Z951⟩,Z1718,(R u57 Z2490 57)⟩,⟨⟨(R Z417 u105 105),Z3515,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u70 Z1095 70),Z4049,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1842,Z2633⟩,⟨⟨Z596,Z3716,Z596,Z596⟩,⟨Z1297,Z4161,Z1297,Z1297⟩,Z2016,(R Z2752 u125 125)⟩,⟨⟨(R Z787 u112 112),Z3875,(R Z787 u112 112),(R Z787 u112 112)⟩,(R u62 Z1500 62),(R Z2272 u112 112),(R u120 Z2904 120)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3337,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z982,Z3984,Z982,Z982⟩,Z1746,(R u121 Z2529 121)⟩,⟨⟨Z457,Z3572,Z457,Z457⟩,⟨(R u7 Z1129 7),Z4083,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1881,Z2661⟩,⟨⟨Z633,Z3760,Z633,Z633⟩,(R (R (R u27 Z1345 27) u28 28) u59 59),(R u57 Z2083 57),(R u120 Z2792 120)⟩,⟨⟨(R u65 Z830 65),Z3903,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u32 Z1544 32),(R (R Z2328 u105 105) u125 125),(R u121 Z3026 121)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3388,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1022,Z4004,Z1022,Z1022⟩,Z1784,(R Z2567 u58 58)⟩,⟨⟨Z501,Z3619,Z501,Z501⟩,⟨(R Z1186 u56 56),(R Z4115 u112 112),(R Z1186 u56 56),(R Z1186 u56 56)⟩,(R u46 (R u6 Z1920 6) 46),(R u120 Z2685 120)⟩,⟨⟨Z686,Z3792,Z686,Z686⟩,(R Z1452 u61 61),Z2185,(R u120 Z2836 120)⟩,⟨⟨Z872,(R Z3923 u112 112),Z872,Z872⟩,(R u32 Z1590 32),Z2385,Z3086⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3097,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z880,Z3928,Z880,Z880⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),Z2392⟩,⟨⟨(R u71 Z313 71),Z3413,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1035,Z4013,Z1035,Z1035⟩,Z1796,Z2577⟩,⟨⟨(R Z524 u91 91),Z3632,(R Z524 u91 91),(R Z524 u91 91)⟩,⟨(R Z1210 u96 96),Z4122,(R Z1210 u96 96),(R Z1210 u96 96)⟩,(R u70 Z1941 70),(R u120 Z2690 120)⟩,⟨⟨(R u7 Z697 7),Z3806,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1459,(R (R Z2194 u44 44) u59 59),(R u120 Z2841 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z3237 u59 59) u61 61),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u27 Z913 27),Z3951,(R u27 Z913 27),(R u27 Z913 27)⟩,(R u65 Z1682 65),Z2427⟩,⟨⟨(R u1 Z379 1),Z3469,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1067 6),Z4034,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1829,(R Z2615 u59 59)⟩,⟨⟨Z568,Z3690,Z568,Z568⟩,⟨(R Z1263 u91 91),(R Z4142 u112 112),(R Z1263 u91 91),(R Z1263 u91 91)⟩,(R u71 Z1991 71),Z2732⟩,⟨⟨(R u71 Z732 71),Z3858,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u62 (R u32 Z1485 32) 62),Z2252,(R u120 Z2893 120)⟩⟩,⟨⟨⟨Z163,Z3317,Z163,Z163⟩,⟨Z964,Z3969,Z964,Z964⟩,Z1725,(R u57 Z2502 57)⟩,⟨⟨Z434,Z3524,Z434,Z434⟩,⟨(R u70 Z1103 70),(R Z4055 u112 112),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1849,Z2643⟩,⟨⟨Z609,Z3724,Z609,Z609⟩,Z1306,(R u120 Z2043 120),(R u62 Z2761 62)⟩,⟨⟨(R u1 Z795 1),Z3881,(R u1 Z795 1),(R u1 Z795 1)⟩,(R (R Z1531 u96 96) u126 126),(R u46 Z2280 46),(R u120 Z2909 120)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3353,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z992,Z3993,Z992,Z992⟩,Z1754,Z2545⟩,⟨⟨Z468,Z3579,Z468,Z468⟩,⟨(R u71 Z1146 71),Z4102,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1890,(R u120 Z2674 120)⟩,⟨⟨(R u46 (R u6 Z648 6) 46),Z3775,(R u46 (R u6 Z648 6) 46),(R u46 (R u6 Z648 6) 46)⟩,Z1416,Z2126,Z2819⟩,⟨⟨Z840,Z3908,Z840,Z840⟩,Z1550,(R u62 (R u46 Z2339 46) 62),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3101 u122 122),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z889,Z3934,Z889,Z889⟩,Z1640,Z2396⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3432,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1043,Z4018,Z1043,Z1043⟩,Z1803,Z2586⟩,⟨⟨Z528,Z3652,Z528,Z528⟩,⟨(R u57 Z1225 57),Z4126,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R Z1952 u110 110),Z2697⟩,⟨⟨(R u7 Z704 7),Z3818,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1466,Z2202,Z2846⟩⟩,⟨⟨⟨Z88,Z3247,Z88,Z88⟩,⟨Z928,Z3957,Z928,Z928⟩,Z1696,(R Z2432 u112 112)⟩,⟨⟨Z391,Z3495,Z391,Z391⟩,⟨(R u6 Z1074 6),Z4039,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1834,(R Z2619 u59 59)⟩,⟨⟨Z575,Z3701,Z575,Z575⟩,⟨Z1286,Z4148,Z1286,Z1286⟩,(R u71 Z1999 71),Z2739⟩,⟨⟨Z746,Z3862,Z746,Z746⟩,(R u62 Z1490 62),Z2259,(R u120 Z2897 120)⟩⟩,⟨⟨⟨Z189,Z3321,Z189,Z189⟩,⟨(R Z975 u28 28),Z3977,(R Z975 u28 28),(R Z975 u28 28)⟩,Z1733,Z2511⟩,⟨⟨Z446,Z3550,Z446,Z446⟩,⟨(R u7 Z1116 7),Z4060,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1860,Z2647⟩,⟨⟨Z616,Z3746,Z616,Z616⟩,(R Z1318 u122 122),(R u57 Z2070 57),(R Z2776 u56 56)⟩,⟨⟨(R u1 Z804 1),Z3885,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u32 Z1536 32),(R Z2302 u61 61),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3376,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z999,Z3997,Z999,Z999⟩,Z1772,Z2554⟩,⟨⟨(R u27 Z477 27),Z3596,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R u71 Z1153 71),Z4106,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1901 u69 69),(R u120 Z2678 120)⟩,⟨⟨(R u70 Z661 70),Z3782,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1423 u91 91) u96 96),(R (R Z2165 u105 105) u110 110),Z2824⟩,⟨⟨Z854,Z3916,Z854,Z854⟩,Z1576,(R u62 (R u46 Z2343 46) 62),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u62 (R u46 Z3178 46) 62),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z896,Z3941,Z896,Z896⟩,(R u1 Z1653 1),Z2404⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3437,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1053 u69 69),Z4023,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z1820 u44 44),(R Z2592 u122 122)⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3658,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,⟨(R u57 (R u27 Z1232 27) 57),(R Z4132 u112 112),(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,(R u7 Z1971 7),Z2713⟩,⟨⟨(R u71 Z717 71),Z3824,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1476 u125 125),Z2215,Z2858⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3257,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z948 u91 91),Z3961,(R Z948 u91 91),(R Z948 u91 91)⟩,Z1707,(R u46 Z2450 46)⟩,⟨⟨(R u65 Z405 65),Z3510,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1089 70),Z4043,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1839,Z2625⟩,⟨⟨Z579,Z3710,Z579,Z579⟩,⟨(R Z1294 u58 58),Z4155,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u71 Z2004 71),(R Z2748 u125 125)⟩,⟨⟨(R u32 Z758 32),Z3868,(R u32 Z758 32),(R u32 Z758 32)⟩,(R u62 (R u32 Z1496 32) 62),Z2269,(R u120 Z2901 120)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3331,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z979,Z3981,Z979,Z979⟩,Z1743,(R u121 Z2523 121)⟩,⟨⟨Z451,Z3568,Z451,Z451⟩,⟨(R u7 Z1124 7),Z4080,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1875 u5 5),Z2655⟩,⟨⟨Z625,Z3756,Z625,Z625⟩,(R u27 Z1336 27),(R u57 Z2078 57),Z2785⟩,⟨⟨(R u65 Z824 65),Z3900,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u32 (R u27 Z1540 27) 32),(R (R (R Z2325 u105 105) u110 110) u125 125),(R u121 Z2938 121)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3384,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1003,Z4001,Z1003,Z1003⟩,Z1777,(R Z2563 u58 58)⟩,⟨⟨(R u27 Z490 27),Z3616,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨Z1163,Z4112,Z1163,Z1163⟩,(R u6 Z1912 6),Z2682⟩,⟨⟨(R u70 Z673 70),Z3787,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1449,(R (R Z2169 u110 110) u122 122),(R u120 Z2833 120)⟩,⟨⟨Z863,Z3920,Z863,Z863⟩,(R Z1584 u96 96),(R u46 Z2351 46),Z3083⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z902,Z3945,Z902,Z902⟩,(R u65 Z1670 65),Z2421⟩,⟨⟨(R u1 Z370 1),Z3445,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1057,Z4027,Z1057,Z1057⟩,(R Z1825 u44 44),Z2601⟩,⟨⟨Z561,Z3668,Z561,Z561⟩,⟨(R u121 Z1251 121),Z4137,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u7 Z1977 7),(R Z2725 u61 61)⟩,⟨⟨(R u71 Z726 71),Z3837,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1480 u125 125),(R Z2220 u105 105),(R u120 Z2889 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3261 u125 125),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z952,Z3965,Z952,Z952⟩,Z1720,(R u57 Z2493 57)⟩,⟨⟨Z421,Z3517,Z421,Z421⟩,⟨(R u70 Z1097 70),Z4051,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1843,Z2639⟩,⟨⟨Z599,Z3718,Z599,Z599⟩,⟨Z1298,Z4166,Z1298,Z1298⟩,Z2022,Z2753⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z3876,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,Z1512,(R Z2274 u112 112),(R u120 Z2905 120)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3339,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z985,Z3987,Z985,Z985⟩,Z1748,(R u121 Z2531 121)⟩,⟨⟨Z459,Z3574,Z459,Z459⟩,⟨(R u7 Z1130 7),Z4084,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1883,Z2662⟩,⟨⟨(R u6 Z635 6),Z3762,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R (R u27 Z1346 27) u28 28) u59 59),Z2086,(R Z2804 u126 126)⟩,⟨⟨(R u65 Z832 65),Z3904,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u27 Z1545 27),(R u46 Z2330 46),(R u121 Z3027 121)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3390,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1025 u5 5),Z4005,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1786,Z2568⟩,⟨⟨Z504,Z3620,Z504,Z504⟩,⟨Z1190,Z4116,Z1190,Z1190⟩,(R u46 (R u6 Z1923 6) 46),(R u120 Z2686 120)⟩,⟨⟨(R u7 Z688 7),Z3794,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1453 u61 61),Z2188,(R u120 Z2837 120)⟩,⟨⟨Z873,(R Z3924 u112 112),Z873,Z873⟩,(R u32 Z1595 32),Z2387,Z3087⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3098,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z882,Z3929,Z882,Z882⟩,(R (R u32 Z1611 32) u64 64),Z2393⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3415,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1037,Z4014,Z1037,Z1037⟩,Z1797,Z2579⟩,⟨⟨(R Z525 u91 91),Z3635,(R Z525 u91 91),(R Z525 u91 91)⟩,⟨Z1216,Z4123,Z1216,Z1216⟩,(R u70 Z1944 70),(R u120 Z2691 120)⟩,⟨⟨(R u7 Z700 7),Z3811,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1460,(R (R Z2195 u44 44) u59 59),Z2843⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3243,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u27 Z916 27),Z3952,(R u27 Z916 27),(R u27 Z916 27)⟩,(R u65 Z1685 65),(R Z2429 u112 112)⟩,⟨⟨(R u1 Z382 1),Z3472,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1069 6),Z4036,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1830,(R Z2616 u59 59)⟩,⟨⟨Z569,Z3696,Z569,Z569⟩,⟨Z1269,(R Z4144 u112 112),Z1269,Z1269⟩,(R u71 Z1993 71),Z2733⟩,⟨⟨Z735,Z3859,Z735,Z735⟩,Z1486,Z2253,(R u120 Z2894 120)⟩⟩,⟨⟨⟨Z164,Z3318,Z164,Z164⟩,⟨Z970,Z3970,Z970,Z970⟩,Z1727,(R u57 Z2503 57)⟩,⟨⟨Z437,Z3545,Z437,Z437⟩,⟨Z1105,Z4056,Z1105,Z1105⟩,Z1850,Z2644⟩,⟨⟨Z610,Z3735,Z610,Z610⟩,Z1307,(R u120 Z2049 120),(R u62 Z2762 62)⟩,⟨⟨(R u1 Z798 1),Z3882,(R u1 Z798 1),(R u1 Z798 1)⟩,(R (R Z1533 u96 96) u126 126),(R u46 Z2281 46),(R u120 Z2910 120)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3372,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z993,Z3994,Z993,Z993⟩,Z1758,Z2548⟩,⟨⟨Z469,Z3589,Z469,Z469⟩,⟨(R u71 Z1148 71),Z4103,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1892,Z2675⟩,⟨⟨(R u6 Z650 6),Z3776,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1417,(R (R Z2141 u44 44) u58 58),Z2820⟩,⟨⟨Z845,Z3911,Z845,Z845⟩,(R u27 Z1552 27),(R u46 Z2340 46),(R Z3050 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3102 u122 122),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z892,Z3937,Z892,Z892⟩,(R u1 Z1644 1),Z2398⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3433,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1045,Z4020,Z1045,Z1045⟩,Z1811,(R Z2588 u122 122)⟩,⟨⟨(R Z548 u28 28),Z3653,(R Z548 u28 28),(R Z548 u28 28)⟩,⟨(R u57 Z1226 57),Z4127,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1958,Z2700⟩,⟨⟨(R u7 Z706 7),Z3820,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1468,Z2203,Z2847⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3254,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z931,Z3958,Z931,Z931⟩,Z1699,(R Z2433 u112 112)⟩,⟨⟨(R u65 Z396 65),Z3498,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1076 6),(R Z4040 u112 112),(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1836,(R Z2620 u59 59)⟩,⟨⟨Z576,Z3703,Z576,Z576⟩,⟨(R (R Z1291 u28 28) u58 58),Z4150,(R (R Z1291 u28 28) u58 58),(R (R Z1291 u28 28) u58 58)⟩,(R u71 Z2000 71),Z2742⟩,⟨⟨(R u32 Z749 32),Z3863,(R u32 Z749 32),(R u32 Z749 32)⟩,(R u32 Z1492 32),Z2263,(R u120 Z2898 120)⟩⟩,⟨⟨⟨Z190,Z3323,Z190,Z190⟩,⟨(R Z976 u28 28),Z3978,(R Z976 u28 28),(R Z976 u28 28)⟩,Z1736,(R u121 Z2516 121)⟩,⟨⟨Z447,Z3563,Z447,Z447⟩,⟨(R u7 Z1118 7),Z4062,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1866,Z2649⟩,⟨⟨Z618,Z3749,Z618,Z618⟩,(R Z1319 u122 122),(R u57 Z2072 57),(R u120 Z2780 120)⟩,⟨⟨(R u1 Z806 1),Z3886,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u32 Z1537 32),Z2317,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3378,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1000,Z3998,Z1000,Z1000⟩,Z1773,Z2557⟩,⟨⟨(R u27 Z480 27),Z3613,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨(R u71 Z1155 71),Z4107,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1902 u69 69),(R u120 Z2679 120)⟩,⟨⟨(R u70 Z664 70),Z3783,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R Z1424 u91 91) u96 96),(R (R (R Z2166 u105 105) u110 110) u122 122),(R Z2828 u56 56)⟩,⟨⟨Z856,Z3917,Z856,Z856⟩,(R (R Z1581 u91 91) u96 96),(R u62 (R u46 Z2345 46) 62),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z897,Z3942,Z897,Z897⟩,(R u1 Z1655 1),Z2406⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3439,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1054 u69 69),(R Z4024 u112 112),(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R Z1821 u44 44),(R Z2593 u122 122)⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3660,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,⟨(R u57 Z1234 57),Z4133,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u7 Z1973 7),(R Z2721 u61 61)⟩,⟨⟨(R u71 Z720 71),Z3830,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1477 u125 125),(R Z2217 u105 105),(R u120 Z2886 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3258 u125 125),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z949 u91 91),Z3962,(R Z949 u91 91),(R Z949 u91 91)⟩,Z1710,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u65 Z408 65),Z3512,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1091 70),Z4045,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1840,Z2630⟩,⟨⟨Z580,Z3712,Z580,Z580⟩,⟨(R (R Z1295 u28 28) u58 58),Z4157,(R (R Z1295 u28 28) u58 58),(R (R Z1295 u28 28) u58 58)⟩,Z2005,(R Z2750 u125 125)⟩,⟨⟨Z761,Z3873,Z761,Z761⟩,(R u62 (R u32 Z1497 32) 62),(R Z2270 u112 112),(R u120 Z2902 120)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3333,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z980,Z3982,Z980,Z980⟩,Z1744,(R u121 Z2525 121)⟩,⟨⟨Z453,Z3569,Z453,Z453⟩,⟨(R u7 Z1126 7),Z4081,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1876 u5 5),Z2656⟩,⟨⟨(R Z627 u69 69),Z3757,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u27 Z1339 27),(R u57 Z2080 57),Z2786⟩,⟨⟨(R u65 Z826 65),Z3901,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u32 (R u27 Z1541 27) 32),(R (R Z2326 u110 110) u125 125),(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3385,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1004,Z4002,Z1004,Z1004⟩,Z1778,(R Z2565 u58 58)⟩,⟨⟨(R u27 Z493 27),Z3617,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨(R u32 Z1168 32),Z4113,(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R u46 (R u6 Z1914 6) 46),Z2683⟩,⟨⟨(R u70 Z676 70),Z3789,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1450 u61 61),Z2170,(R u120 Z2834 120)⟩,⟨⟨Z866,Z3921,Z866,Z866⟩,(R (R Z1585 u91 91) u96 96),Z2382,Z3084⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u27 Z903 27),Z3946,(R u27 Z903 27),(R u27 Z903 27)⟩,(R u65 Z1673 65),Z2422⟩,⟨⟨(R u1 Z373 1),Z3446,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1060 6),Z4029,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1826,Z2604⟩,⟨⟨Z562,Z3670,Z562,Z562⟩,⟨(R u121 Z1252 121),Z4139,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u7 Z1978 7),(R Z2726 u61 61)⟩,⟨⟨(R u71 Z727 71),Z3839,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1481,Z2221,(R u120 Z2890 120)⟩⟩,⟨⟨⟨Z141,(R Z3263 u125 125),Z141,Z141⟩,⟨Z954,Z3966,Z954,Z954⟩,Z1721,(R u57 Z2496 57)⟩,⟨⟨Z424,Z3519,Z424,Z424⟩,⟨(R u70 Z1099 70),Z4052,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1846,Z2640⟩,⟨⟨(R Z601 u5 5),Z3719,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1300,(R Z2034 u56 56),(R u62 Z2758 62)⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z3877,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,Z1513,(R Z2275 u112 112),(R u120 Z2906 120)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3341,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z986,Z3988,Z986,Z986⟩,Z1749,(R u121 Z2532 121)⟩,⟨⟨Z460,Z3575,Z460,Z460⟩,⟨(R u71 Z1139 71),Z4085,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1884,Z2663⟩,⟨⟨(R u6 Z638 6),Z3763,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R (R u27 Z1347 27) u28 28) u59 59),Z2117,Z2806⟩,⟨⟨(R u65 Z834 65),Z3905,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u27 Z1546 27),(R u62 (R u46 Z2332 46) 62),(R u121 Z3028 121)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3405,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1027 u5 5),Z4006,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1789,Z2570⟩,⟨⟨Z507,Z3621,Z507,Z507⟩,⟨(R u120 Z1193 120),Z4117,(R u120 Z1193 120),(R u120 Z1193 120)⟩,(R u46 (R u6 Z1925 6) 46),Z2687⟩,⟨⟨(R u7 Z691 7),Z3801,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1454 u61 61),(R (R Z2191 u44 44) u59 59),(R u120 Z2838 120)⟩,⟨⟨Z875,Z3925,Z875,Z875⟩,(R u32 Z1601 32),Z2388,Z3088⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2454613 ok2454613)
