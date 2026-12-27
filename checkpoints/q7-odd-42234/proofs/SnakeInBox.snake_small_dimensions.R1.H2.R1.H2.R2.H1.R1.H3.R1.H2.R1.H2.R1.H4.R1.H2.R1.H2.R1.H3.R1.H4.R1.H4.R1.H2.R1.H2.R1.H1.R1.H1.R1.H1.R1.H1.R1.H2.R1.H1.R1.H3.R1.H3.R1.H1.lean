import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s2446676 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3227975) (lf 286739) (lf 286739)) (lf 11611234467) (lf 11953868503918762827842) (lf 59930162520133)) (node (node (lf 117110136316053) (lf 3416479) (lf 117110136316053) (lf 117110136316053)) (lf 106114751783081) (lf 6241755211) (lf 16980484269)) (node (node (lf 2214830101) (lf 136352327729216) (lf 2214830101) (lf 2214830101)) (lf 1531963) (lf 14698602707) (lf 140754200477928)) (node (lf 12013838499) (lf 4362592287) (lf 51133398294557) (lf 3260687))) (node (node (node (lf 630813) (lf 3359063) (lf 630813) (lf 630813)) (lf 7315365933) (lf 1026937276964864197) (lf 1044961022799544484)) (node (node (lf 118208171548823) (lf 109961363914776) (lf 118208171548823) (lf 118208171548823)) (lf 483379) (lf 15906480325) (lf 1974385)) (node (node (lf 8117414157133615939732) (lf 125358687682646) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 846779546229620890) (lf 121510330785941) (lf 140754468831452)) (node (lf 95119098552483) (lf 11806208975238779502624) (lf 139103053766813) (lf 3277089))) (node (node (node (lf 1543675923) (lf 3514795) (lf 1543675923) (lf 1543675923)) (lf 7449485359) (lf 44535120437257) (lf 1117020815994978472)) (node (node (lf 101715094462613) (lf 1376296) (lf 101715094462613) (lf 101715094462613)) (lf 103915996995733) (lf 16040730831) (lf 132507057856689)) (node (node (lf 10671579287) (lf 2064508) (lf 10671579287) (lf 10671579287)) (lf 68723839311901) (lf 1108007568553951430) (lf 17249018097)) (node (lf 2751782947) (lf 106115288670369) (lf 14967070935) (lf 3211569))) (node (node (node (lf 46730922074131) (lf 3359091) (lf 46730922074131) (lf 46730922074131)) (lf 16040583343) (lf 1663051) (lf 62129722662989)) (node (node (lf 102815008792731) (lf 109963645616186) (lf 102815008792731) (lf 102815008792731)) (lf 170428463366166) (lf 16174948557) (lf 2023603)) (node (lf 12953329823) (lf 139101174472877) (lf 122610379350171) (lf 3449251)) (node (lf 128105521160357) (lf 15235326147) (lf 17248690337) (lf 3440955)))) (node (node (node (node (lf 1335443) (lf 3195211) (lf 1335443) (lf 1335443)) (lf 12550791339) (lf 125907571876035) (lf 1603340847750594628)) (node (node (lf 954862087250813074) (lf 3539325) (lf 954862087250813074) (lf 954862087250813074)) (lf 132503030833321) (lf 7315529805) (lf 139104396091597)) (node (node (lf 6241361941) (lf 125357748158536) (lf 6241361941) (lf 6241361941)) (lf 11584834533905444192282) (lf 14698569875) (lf 1153058410315186360)) (node (lf 12013887651) (lf 516143) (lf 68725718556701) (lf 3277077))) (node (node (node (lf 1679517) (lf 3539287) (lf 1679517) (lf 1679517)) (lf 15906218155) (lf 1468220762757857351) (lf 132506789388489)) (node (node (lf 117658348617879) (lf 125354526933016) (lf 117658348617879) (lf 117658348617879)) (lf 12148170915) (lf 5436465223) (lf 1657386792662171696)) (node (node (lf 4228128799) (lf 138552827412566) (lf 4228128799) (lf 4228128799)) (lf 35738222026797) (lf 120960574963860) (lf 7449862207)) (node (lf 125905692565667) (lf 106115691421857) (lf 16980353229) (lf 3309861))) (node (node (node (lf 5570256915) (lf 3457381) (lf 5570256915) (lf 5570256915)) (lf 4228243495) (lf 114912455614661) (lf 16040960171)) (node (node (lf 101715631349897) (lf 102266661453876) (lf 101715631349897) (lf 101715631349897)) (lf 101716973625493) (lf 14966972615) (lf 9445818464107210014928)) (node (lf 14966579351) (lf 106115557187765) (lf 1108007568553853078) (lf 1157563659344281792)) (node (lf 11275657378) (lf 9445602264933595480224) (lf 14967038111) (lf 3424565))) (node (node (node (lf 46732801155093) (lf 3252619) (lf 46732801155093) (lf 46732801155093)) (lf 62125695688745) (lf 120410416455883) (lf 68726792429645)) (node (node (lf 120409073885339) (lf 125356808634426) (lf 120409073885339) (lf 120409073885339)) (lf 101716973658265) (lf 5839167571) (lf 135255098540210)) (node (lf 12953329817) (lf 7084401006900703232156) (lf 122610245066955) (lf 3383707)) (node (lf 6789194545579406164104) (lf 15235375299) (lf 1153043565163184288) (lf 3350935)))) (node (node (node (node (lf 1122313) (lf 3342673) (lf 1122313) (lf 1122313)) (lf 3020251173) (lf 117111747322053) (lf 128108474425541)) (node (node (lf 1677910035) (lf 3441023) (lf 1677910035) (lf 1677910035)) (lf 1080961229026328744) (lf 14027432139) (lf 9298240007367613317292)) (node (node (lf 12684861595) (lf 117661971955796) (lf 12684861595) (lf 12684861595)) (lf 103916399583387) (lf 51132995624981) (lf 208915598770268)) (node (lf 29139809902627) (lf 105565935583406) (lf 14832853205) (lf 3522841))) (node (node (node (lf 647199) (lf 3490139) (lf 647199) (lf 647199)) (lf 12684992677) (lf 118211393167559) (lf 128108474212521)) (node (node (lf 18143619768329) (lf 138548666662936) (lf 18143619768329) (lf 18143619768329)) (lf 837768498751226002) (lf 6375989323) (lf 141303419363565)) (node (node (lf 6375596059) (lf 136354072559706) (lf 6375596059) (lf 6375596059)) (lf 33539064504349) (lf 1761367) (lf 210014103650366)) (node (lf 125906229469349) (lf 141300197744825) (lf 9298154428528259072156) (lf 3424553))) (node (node (node (lf 14161191059) (lf 3211631) (lf 14161191059) (lf 14161191059)) (lf 11879702695) (lf 128106595147913) (lf 15235375275)) (node (node (lf 828746454143238280) (lf 117659824472116) (lf 828746454143238280) (lf 828746454143238280)) (lf 828761849185206420) (lf 1712209) (lf 9445818464106941382832)) (node (lf 35736342749209) (lf 103916399665325) (lf 52233044189211) (lf 3219847)) (node (lf 26940786663461) (lf 5033730115) (lf 17248805085) (lf 3359031))) (node (node (node (lf 86321931657363) (lf 3449251) (lf 86321931657363) (lf 86321931657363)) (lf 62126769446957) (lf 14698520779) (lf 16175177957)) (node (node (lf 120409073868947) (lf 138550948364346) (lf 120409073868947) (lf 120409073868947)) (lf 136902151184553) (lf 6107619411) (lf 3080313)) (node (lf 2885984291) (lf 9298010295745849426076) (lf 999920078253867210) (lf 3195149)) (node (lf 8560118009301034123400) (lf 55530236715075) (lf 6778806339) (lf 3522881)))) (node (node (node (node (lf 110512261243017) (lf 3424597) (lf 110512261243017) (lf 110512261243017)) (lf 4094042157) (lf 954875284611965122) (lf 128108474179749)) (node (node (lf 5838659603) (lf 92369177608216) (lf 5838659603) (lf 5838659603)) (lf 434227) (lf 14027432133) (lf 1648379043718479918)) (node (node (lf 14832378013) (lf 131955623329876) (lf 14832378013) (lf 14832378013)) (lf 102816351084699) (lf 1531274456545771540) (lf 141304224653533)) (node (lf 55528894308389) (lf 1581121) (lf 121510733455565) (lf 3277083))) (node (node (node (lf 1695903) (lf 3342685) (lf 1695903) (lf 1695903)) (lf 1433647) (lf 117661570236615) (lf 136904835670185)) (node (node (lf 1261025489527685128) (lf 116559507521576) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 1387141674136125476) (lf 7449862223) (lf 132507192074449)) (node (node (lf 10805829787) (lf 136354743648356) (lf 10805829787) (lf 10805829787)) (lf 35738221977645) (lf 1540278906820018198) (lf 141304224751809)) (node (lf 1026919682362613922) (lf 106115557171361) (lf 6376087583) (lf 3244331))) (node (node (node (lf 12013756563) (lf 3408241) (lf 12013756563) (lf 12013756563)) (lf 12819226795) (lf 936859236700815496) (lf 129757540335786)) (node (node (lf 50031738724379) (lf 131953475846196) (lf 50031738724379) (lf 50031738724379)) (lf 4228177943) (lf 114912858317001) (lf 679987)) (node (lf 106113677910173) (lf 139100906021021) (lf 12765561280206010400794) (lf 3293443)) (node (lf 1333091880732491784) (lf 97322144410151951708749891) (lf 17248805025) (lf 3506487))) (node (node (node (lf 117108525670547) (lf 3187075) (lf 117108525670547) (lf 117108525670547)) (lf 11216124835161333678124) (lf 981897982156300482) (lf 16980484325)) (node (node (lf 2214830107) (lf 119859653066816) (lf 2214830107) (lf 2214830107)) (lf 1116998273120764072) (lf 14430150867) (lf 3080313)) (node (lf 6644097059) (lf 4362592315) (lf 999919527894007962) (lf 3326221)) (node (lf 96218878664867) (lf 46734412161093) (lf 15369789603) (lf 3227973))))) (node (node (node (node (node (lf 548883) (lf 3342663) (lf 548883) (lf 548883)) (lf 12550774955) (lf 11953940561512800755778) (lf 59930162520101)) (node (node (lf 117110136348821) (lf 3441021) (lf 117110136348821) (lf 117110136348821)) (lf 132503030849705) (lf 7315497035) (lf 139104396091621)) (node (node (lf 4093911069) (lf 138551351017536) (lf 4093911069) (lf 4093911069)) (lf 11584834534455804051498) (lf 14430134467) (lf 1153058410315186360)) (node (lf 15235063971) (lf 516155) (lf 68725718605901) (lf 3293455))) (node (node (node (lf 630829) (lf 3408215) (lf 630829) (lf 630829)) (lf 11879686315) (lf 1630279) (lf 1062975421309026468)) (node (node (lf 118208171532435) (lf 116558433779736) (lf 118208171532435) (lf 118208171532435)) (lf 417827) (lf 15906611405) (lf 62129856946225)) (node (node (lf 1302559) (lf 1753174) (lf 1302559) (lf 1302559)) (lf 855786745484361882) (lf 117112149942421) (lf 140754468831420)) (node (lf 99517145063587) (lf 1441187619047604256) (lf 14832804045) (lf 3178789))) (node (node (node (lf 1812111379) (lf 3375461) (lf 1812111379) (lf 1812111379)) (lf 3154468903) (lf 1477224663142154308) (lf 1117024664621220008)) (node (node (lf 101715631349911) (lf 131952670539816) (lf 101715631349911) (lf 101715631349911)) (lf 99517816152213) (lf 13893198023) (lf 132507057660081)) (node (node (lf 12819095707) (lf 136355548954736) (lf 12819095707) (lf 12819095707)) (lf 68723570810925) (lf 999917328870719638) (lf 141303956250817)) (node (lf 3154452519) (lf 7121298999747529801888) (lf 14967070927) (lf 3309873))) (node (node (node (lf 46732801122323) (lf 3391859) (lf 46732801122323) (lf 46732801122323)) (lf 8781505959783715651750) (lf 50033081278531) (lf 62129722662957)) (node (node (lf 120407194837147) (lf 116560715481146) (lf 120407194837147) (lf 120407194837147)) (lf 106115288703145) (lf 16174948553) (lf 1859795)) (node (lf 106113677893785) (lf 139101174472861) (lf 121510733439179) (lf 3482023)) (node (lf 128104447385737) (lf 13624729795) (lf 140752388325584) (lf 3522875)))) (node (node (node (node (lf 1597587) (lf 3342667) (lf 1597587) (lf 1597587)) (lf 12550758563) (lf 117111747289283) (lf 1603340847750594596)) (node (node (lf 954862087519248530) (lf 3359103) (lf 954862087519248530) (lf 954862087519248530)) (lf 132504104607917) (lf 6241755205) (lf 139104396091565)) (node (node (lf 6241624093) (lf 1638472) (lf 6241624093) (lf 6241624093)) (lf 105016045559979) (lf 8043744303020015894674) (lf 140754200363192)) (node (lf 15235113123) (lf 516127) (lf 12839352759550854397980) (lf 3227927))) (node (node (node (lf 1679533) (lf 3359067) (lf 1679533) (lf 1679533)) (lf 11879686309) (lf 1468220762757849154) (lf 132506789388457)) (node (node (lf 117658348609682) (lf 1245208) (lf 117658348609682) (lf 117658348609682)) (lf 12148170899) (lf 6376005711) (lf 1657386792661942320)) (node (node (lf 6375612447) (lf 125358956118106) (lf 6375612447) (lf 6375612447)) (lf 35738222026781) (lf 117112082825364) (lf 25636487262)) (node (lf 125906229436579) (lf 141300197744829) (lf 16980353181) (lf 3162407))) (node (node (node (lf 10134659219) (lf 3309933) (lf 10134659219) (lf 10134659219)) (lf 7449468967) (lf 128106595147973) (lf 15906463915)) (node (node (lf 6789122479188201341064) (lf 105565196386356) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 103915996881045) (lf 16040714439) (lf 9445818464107210014896)) (node (lf 14966841503) (lf 106115557187757) (lf 9076798001593970114710) (lf 3162371)) (node (lf 11678318759) (lf 9445602264933327044768) (lf 122610245099727) (lf 3473717))) (node (node (node (lf 46732801187861) (lf 3375481) (lf 46732801187861) (lf 46732801187861)) (lf 62126769446959) (lf 13893214411) (lf 68726792429613)) (node (node (lf 102815008776339) (lf 1523770) (lf 102815008776339) (lf 102815008776339)) (lf 136901614280873) (lf 6107603027) (lf 16712130775)) (node (lf 864779649745649816) (lf 9298023808194401697964) (lf 122610245066907) (lf 3178761)) (node (lf 8560118009301034123428) (lf 8338874188302428700867) (lf 140752388227232) (lf 3375425)))) (node (node (node (node (lf 40134926082057) (lf 3277139) (lf 40134926082057) (lf 40134926082057)) (lf 4094009387) (lf 125907840344261) (lf 125909316706469)) (node (node (lf 47830433718291) (lf 3473791) (lf 47830433718291) (lf 47830433718291)) (lf 1080969475564880044) (lf 13758980293) (lf 1957999)) (node (node (lf 14832345243) (lf 119860995244116) (lf 14832345243) (lf 14832345243)) (lf 105015911276715) (lf 46734814781461) (lf 208915598770236)) (node (lf 55528894275619) (lf 105565935583390) (lf 14832853197) (lf 3162395))) (node (node (node (lf 647215) (lf 3178845) (lf 647215) (lf 647215)) (lf 15906218149) (lf 118211393151171) (lf 136905372803273)) (node (node (lf 18143619751945) (lf 98967321215016) (lf 18143619751945) (lf 18143619751945)) (lf 1482805) (lf 7449731147) (lf 132507192107217)) (node (node (lf 4228112407) (lf 138553095848026) (lf 4228112407) (lf 4228112407)) (lf 68723570860085) (lf 52232641470487) (lf 210014103650366)) (node (lf 125906229502117) (lf 106115691323553) (lf 1826911) (lf 3457321))) (node (node (node (lf 10403111059) (lf 3285391) (lf 10403111059) (lf 10403111059)) (lf 12819243183) (lf 128107132035269) (lf 130857723248842)) (node (node (lf 828750302635278472) (lf 119858847760436) (lf 828750302635278472) (lf 828750302635278472)) (lf 846776247694688404) (lf 62127843418185) (lf 9445818463007429755056)) (node (lf 35736342732825) (lf 103916399665309) (lf 51133398278171) (lf 3227907)) (node (lf 26940786647049) (lf 5570601027) (lf 14967087265) (lf 3408183))) (node (node (node (lf 99516071190675) (lf 3473785) (lf 99516071190675) (lf 99516071190675)) (lf 62126769446953) (lf 13893198019) (lf 16980517101)) (node (node (lf 837756402579759250) (lf 109964048269376) (lf 837756402579759250) (lf 837756402579759250)) (lf 136902151184537) (lf 6107586627) (lf 3080313)) (node (lf 3422855203) (lf 9298023808193998979228) (lf 999920078253867162) (lf 3244301)) (node (lf 8560118009301034107016) (lf 46734412128323) (lf 6778806307) (lf 3547567)))) (node (node (node (node (lf 11275534473) (lf 3473749) (lf 11275534473) (lf 11275534473)) (lf 7315267629) (lf 1026932878649893058) (lf 130307497435301)) (node (node (lf 5838725143) (lf 98966247473176) (lf 5838725143) (lf 5838725143)) (lf 3959857203) (lf 14832771277) (lf 16175194319)) (node (node (lf 12684861589) (lf 136353669906516) (lf 12684861589) (lf 12684861589)) (lf 855787295844221098) (lf 1531270608053633044) (lf 141304224653501)) (node (lf 55528894341157) (lf 35738356260913) (lf 139103053766869) (lf 3178785))) (node (node (node (lf 1695919) (lf 3211615) (lf 1695919) (lf 1695919)) (lf 3288719403) (lf 117661570228418) (lf 1117024664621449416)) (node (node (lf 1261025489527668744) (lf 117659019165736) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 1387141674136125460) (lf 14027448523) (lf 132507192074417)) (node (node (lf 10805829783) (lf 138553766936676) (lf 10805829783) (lf 10805829783)) (lf 35738221977629) (lf 1540282755446259734) (lf 17249050865)) (node (lf 1026919682631049378) (lf 106115557105825) (lf 6376054863) (lf 3260715))) (node (node (node (lf 7748434236364146507923) (lf 3441009) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16040452267) (lf 1044945627757707400) (lf 130857051963562)) (node (node (lf 50031738707987) (lf 136351522422836) (lf 50031738707987) (lf 50031738707987)) (lf 170428463464486) (lf 14027448521) (lf 203416228479026)) (node (lf 10805829789) (lf 106115557138605) (lf 12765570287405265141786) (lf 3326211)) (node (lf 128104447402149) (lf 13356277955) (lf 17248788689) (lf 3522871))) (node (node (node (lf 117110136283283) (lf 3219847) (lf 117110136283283) (lf 117110136283283)) (lf 11216124835161333661736) (lf 1679437) (lf 15906676941)) (node (node (lf 1946378261) (lf 125357211287616) (lf 1946378261) (lf 1946378261)) (lf 1116998273120764056) (lf 14698586323) (lf 141303956300009)) (node (lf 6644129827) (lf 4362592287) (lf 1810525) (lf 3162383)) (node (lf 102816082665643) (lf 55530505183301) (lf 1859779) (lf 3342661))))) (node (node (node (node (node (lf 548899) (lf 3457353) (lf 548899) (lf 548899)) (lf 102816082649251) (lf 112713432342723) (lf 55531981545509)) (node (node (lf 810733705035423890) (lf 3473789) (lf 810733705035423890) (lf 810733705035423890)) (lf 132504104607919) (lf 5436448837) (lf 132507057823949)) (node (node (lf 6241394717) (lf 116561655005256) (lf 6241394717) (lf 6241394717)) (lf 11584834534455804051482) (lf 14430134419) (lf 140754200477880)) (node (lf 11476983971) (lf 4228341807) (lf 68725718605853) (lf 3326223))) (node (node (node (lf 147339658756124) (lf 3424599) (lf 147339658756124) (lf 147339658756124)) (lf 11611234469) (lf 47834058006599) (lf 1062977070777794724)) (node (node (lf 86871620378770) (lf 117657945423896) (lf 86871620378770) (lf 86871620378770)) (lf 3959840803) (lf 8707854109071898132676) (lf 62129856716849)) (node (node (lf 2214846491) (lf 131955757547606) (lf 2214846491) (lf 2214846491)) (lf 1548349) (lf 121510330671253) (lf 140754468700348)) (node (lf 125905424130211) (lf 1441187618913386528) (lf 16980353237) (lf 3195173))) (node (node (node (lf 3422724115) (lf 3391845) (lf 3422724115) (lf 3422724115)) (lf 4228243499) (lf 1477220814650114056) (lf 16040960227)) (node (node (lf 101715631349909) (lf 136350717116456) (lf 101715631349909) (lf 101715631349909)) (lf 103916265447589) (lf 14966972619) (lf 141303419314385)) (node (node (lf 14966579355) (lf 138554572243056) (lf 14966579355) (lf 14966579355)) (lf 68723570810909) (lf 1108007568553951382) (lf 17249018049)) (node (lf 1324083581899038754) (lf 9445602264933595545776) (lf 14967070879) (lf 3375413))) (node (node (node (lf 29139004497941) (lf 3424627) (lf 29139004497941) (lf 29139004497941)) (lf 1450033) (lf 1486230763086635074) (lf 68727060930637)) (node (node (lf 102814874558611) (lf 117660227125306) (lf 102814874558611) (lf 102814874558611)) (lf 106115288703129) (lf 1080978823360118984) (lf 1859763)) (node (lf 10805813401) (lf 139100905971885) (lf 121510733439131) (lf 3514795)) (node (lf 101716705222793) (lf 14161600707) (lf 122060556337312) (lf 3195197)))) (node (node (node (node (lf 1597603) (lf 3178833) (lf 1597603) (lf 1597603)) (lf 837765199746654370) (lf 125907840311491) (lf 1603336999258325028)) (node (node (lf 954862087519273109) (lf 3383707) (lf 954862087519273109) (lf 954862087519273109)) (lf 132504104607913) (lf 7315497029) (lf 139104127590605)) (node (node (lf 10805813403) (lf 131954818023496) (lf 10805813403) (lf 10805813403)) (lf 105016045559963) (lf 1744981) (lf 2072701)) (node (lf 8338730055520019054755) (lf 106115691405487) (lf 12839492372788972978204) (lf 3277079))) (node (node (node (lf 13691617436) (lf 3391835) (lf 13691617436) (lf 13691617436)) (lf 12685025453) (lf 113812943986883) (lf 136904835899593)) (node (node (lf 1253401) (lf 131951596797976) (lf 1253401) (lf 1253401)) (lf 12550824099) (lf 7449747535) (lf 1657386792527724592)) (node (node (lf 2080595991) (lf 1785946) (lf 2080595991) (lf 2080595991)) (lf 68723839311931) (lf 990909030104334484) (lf 25636487230)) (node (lf 99517413531813) (lf 106115691389105) (lf 139103053717709) (lf 3227943))) (node (node (node (lf 10403094675) (lf 3342701) (lf 10403094675) (lf 10403094675)) (lf 7449600047) (lf 128107132035271) (lf 16040878251)) (node (node (lf 720660063086346376) (lf 109963242962996) (lf 720660063086346376) (lf 720660063086346376)) (lf 846777897163571364) (lf 16040845519) (lf 8892402629997261095088)) (node (lf 8191210140627843104918) (lf 106115557187741) (lf 1794139) (lf 3187075)) (node (lf 11678310562) (lf 9445602263833815416992) (lf 122610245099679) (lf 3506485))) (node (node (node (lf 10182836931263069331474) (lf 3408249) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 35737416605737) (lf 120410282221763) (lf 13429734148748914294828)) (node (node (lf 120407194820755) (lf 131953878499386) (lf 120407194820755) (lf 120407194820755)) (lf 136901614280857) (lf 5704933443) (lf 16645021910)) (node (lf 1335331) (lf 9298023808194401697948) (lf 122610245001371) (lf 3227913)) (node (lf 8560081976655523119240) (lf 1613893) (lf 140752254009504) (lf 3408193)))) (node (node (node (node (lf 145138219417609) (lf 3375445) (lf 145138219417609) (lf 145138219417609)) (lf 7315234859) (lf 125908377215173) (lf 130307766132933)) (node (node (lf 47830836387863) (lf 3506559) (lf 47830836387863) (lf 47830836387863)) (lf 1080969475564880040) (lf 14832738507) (lf 7584211023)) (node (node (lf 10805813397) (lf 125358553464916) (lf 10805813397) (lf 10805813397)) (lf 105015911276699) (lf 51132995510293) (lf 208915598639164)) (node (lf 29140078370853) (lf 105565935485086) (lf 16980353243) (lf 3195163))) (node (node (node (lf 148439304618014) (lf 3195229) (lf 148439304618014) (lf 148439304618014)) (lf 15906349229) (lf 113263121064130) (lf 136905372803241)) (node (node (lf 1261025489527685140) (lf 102265856147496) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 33538661834773) (lf 6375989319) (lf 132507192107185)) (node (node (lf 6375596055) (lf 1867876) (lf 6375596055) (lf 6375596055)) (lf 68723570860077) (lf 1540282755446358086) (lf 141304224751857)) (node (lf 810742502202319010) (lf 141300197744801) (lf 6376087639) (lf 3162411))) (node (node (node (lf 12013723795) (lf 3309935) (lf 12013723795) (lf 12013723795)) (lf 16040468655) (lf 128106595131529) (lf 130857723248810)) (node (node (lf 828750302635262088) (lf 125356405981236) (lf 828750302635262088) (lf 828750302635262088)) (lf 846777897163456660) (lf 1513254010252525640) (lf 811091)) (node (lf 1297054836638056472) (lf 139100906021045) (lf 12765570287955625001034) (lf 3260675)) (node (lf 1333091880732508196) (lf 6644342851) (lf 17248805073) (lf 3424567))) (node (node (node (lf 117108257235091) (lf 3506553) (lf 117108257235091) (lf 117108257235091)) (lf 11215908654132681343016) (lf 14698537163) (lf 16175177933)) (node (node (lf 981871590655615122) (lf 116561118134336) (lf 981871590655615122) (lf 981871590655615122)) (lf 136901614182553) (lf 6107586579) (lf 3080313)) (node (lf 6644080675) (lf 1564735) (lf 999920078253801626) (lf 3260685)) (node (lf 1400875) (lf 55530505150531) (lf 1876195) (lf 3391811)))) (node (node (node (node (lf 13423018121) (lf 3490133) (lf 13423018121) (lf 13423018121)) (lf 4094009381) (lf 1026937276696404162) (lf 1062977070778040516)) (node (node (lf 10256777031044749778962) (lf 102264782405656) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 3557187619) (lf 15906513101) (lf 16175194287)) (node (node (lf 14832345237) (lf 138552693194836) (lf 14832345237) (lf 14832345237)) (lf 855787295844221082) (lf 12544200348022960848916) (lf 141304224522429)) (node (lf 10773132750418941878306) (lf 1441187619047702576) (lf 121510733455517) (lf 3211553))) (node (node (node (lf 13825851550) (lf 3318163) (lf 13825851550) (lf 13825851550)) (lf 3288719399) (lf 1646665) (lf 1117024664621449384)) (node (node (lf 88520954929301) (lf 119858042454056) (lf 88520954929301) (lf 88520954929301)) (lf 1387137825643986964) (lf 14027448519) (lf 141303419347177)) (node (node (lf 12819112095) (lf 1966192) (lf 12819112095) (lf 12819112095)) (lf 68723839311925) (lf 12617996332616565440534) (lf 141304224686273)) (node (lf 1026919682631073957) (lf 141300197728433) (lf 6376054815) (lf 3309867))) (node (node (node (lf 1220629) (lf 3457393) (lf 1220629) (lf 1220629)) (lf 12819226791) (lf 1044949476249747592) (lf 1941613)) (node (node (lf 10404224882845128286226) (lf 138550545711156) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 170428463464470) (lf 16174948559) (lf 2023651)) (node (lf 106113677910169) (lf 106115557138589) (lf 122610379350227) (lf 3350935)) (node (lf 128105521160359) (lf 13624713411) (lf 14832771233) (lf 3359035))) (node (node (node (lf 99516339658901) (lf 3375485) (lf 99516339658901) (lf 99516339658901)) (lf 106114751783085) (lf 5436448843) (lf 15906676909)) (node (node (lf 4093878299) (lf 1572928) (lf 4093878299) (lf 4093878299)) (lf 1116994424494424216) (lf 14295916739) (lf 136905775456441)) (node (lf 11208532131) (lf 532543) (lf 51133398294605) (lf 3211535)) (node (lf 11745468587) (lf 55531042054213) (lf 1859747) (lf 3162439))))) (node (node (node (node (node (lf 141841429446674) (lf 3162443) (lf 141841429446674) (lf 141841429446674)) (lf 11745452195) (lf 117111478853827) (lf 59930162274341)) (node (node (lf 954848893111279762) (lf 3506557) (lf 954848893111279762) (lf 954848893111279762)) (lf 106114751766697) (lf 6241787981) (lf 132507057823917)) (node (node (lf 4093878293) (lf 117661166649416) (lf 4093878293) (lf 4093878293)) (lf 11584825526706189451290) (lf 14698569923) (lf 136905708339384)) (node (lf 12013854883) (lf 4228341791) (lf 68725718556749) (lf 3227925))) (node (node (node (lf 1417373) (lf 3490135) (lf 1417373) (lf 1417373)) (lf 12684992683) (lf 1468216364308684866) (lf 136905372803301)) (node (node (lf 117657945956498) (lf 119856968712216) (lf 117657945956498) (lf 117657945956498)) (lf 12550840499) (lf 1695823) (lf 1657386792662171728)) (node (node (lf 2214846487) (lf 136353804124246) (lf 2214846487) (lf 2214846487)) (lf 35738222026805) (lf 120960574963908) (lf 139104060407996)) (node (lf 99517413499043) (lf 106115691421881) (lf 14832803997) (lf 3227941))) (node (node (node (lf 1812127763) (lf 3424613) (lf 1812127763) (lf 1812127763)) (lf 7449468971) (lf 1477224663142137864) (lf 16040960203)) (node (node (lf 101715094446217) (lf 138549740404776) (lf 101715094446217) (lf 101715094446217)) (lf 103916265447573) (lf 16040714443) (lf 132506789224625)) (node (node (lf 12819095703) (lf 138555109113976) (lf 12819095703) (lf 12819095703)) (lf 95507501207548606221221916) (lf 1108003719927611542) (lf 17248952513)) (node (lf 96218610196643) (lf 9445602264933595545760) (lf 14967038159) (lf 3391797))) (node (node (node (lf 46731190542357) (lf 3473779) (lf 46731190542357) (lf 46731190542357)) (lf 35737416622121) (lf 113813212455107) (lf 68727060930605)) (node (node (lf 120407060603027) (lf 119859250413626) (lf 120407060603027) (lf 120407060603027)) (lf 136902151184565) (lf 1728595) (lf 1728691)) (node (lf 12953329821) (lf 139100905971869) (lf 121510733373595) (lf 3547567)) (node (lf 128104984289417) (lf 15235342531) (lf 140752388325536) (lf 3277117)))) (node (node (node (node (lf 13020446866) (lf 3211601) (lf 13020446866) (lf 13020446866)) (lf 1417261) (lf 125908377182403) (lf 1603340847750348836)) (node (node (lf 1237015) (lf 3408255) (lf 1237015) (lf 1237015)) (lf 864788446912544936) (lf 7315628109) (lf 139104127590573)) (node (node (lf 10537361557) (lf 138551887888456) (lf 10537361557) (lf 10537361557)) (lf 103916399648923) (lf 51132995625029) (lf 68726792364093)) (node (lf 1351717) (lf 106115691405471) (lf 12839492372788570325020) (lf 3490073))) (node (node (node (lf 385055) (lf 3440987) (lf 385055) (lf 385055)) (lf 15906250925) (lf 118210990497987) (lf 136904835899561)) (node (node (lf 18143619768341) (lf 136349643374616) (lf 18143619768341) (lf 18143619768341)) (lf 12550824083) (lf 5302214727) (lf 132507192107241)) (node (node (lf 4228112411) (lf 131956025983066) (lf 4228112411) (lf 4228112411)) (lf 33539064504365) (lf 120960574849172) (lf 25636356158)) (node (lf 125905692598437) (lf 106115691389089) (lf 139103053717661) (lf 3309863))) (node (node (node (lf 12013707411) (lf 3162479) (lf 12013707411) (lf 12013707411)) (lf 11879702699) (lf 114912455614601) (lf 16040681643)) (node (node (lf 828750302635278484) (lf 116560312827956) (lf 828750302635278484) (lf 828750302635278484)) (lf 846777897163571348) (lf 8781650092566125297862) (lf 9445818464107209818288)) (node (lf 1318945) (lf 139101174472891) (lf 52233044189259) (lf 3195139)) (node (lf 1384489) (lf 1597507) (lf 1004422578034032798) (lf 3522869))) (node (node (node (lf 10182981046451145187346) (lf 3424633) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 62125695672361) (lf 13758980291) (lf 13429788193594314162220)) (node (node (lf 120409073901723) (lf 136351925076026) (lf 120409073901723) (lf 120409073901723)) (lf 106115288604825) (lf 5704933395) (lf 2039929)) (node (lf 2617548835) (lf 9298023808194401632412) (lf 120410684874907) (lf 3178765)) (node (lf 8560118005452542083208) (lf 46734143692867) (lf 1859683) (lf 3440961)))) (node (node (node (node (lf 145140367032329) (lf 3391829) (lf 145140367032329) (lf 145140367032329)) (lf 3288703013) (lf 125908377247941) (lf 130307766132901)) (node (node (lf 5838675991) (lf 3539327) (lf 5838675991) (lf 5838675991)) (lf 1466419) (lf 15906480331) (lf 7584210991)) (node (node (lf 12684894365) (lf 1736788) (lf 12684894365) (lf 12684894365)) (lf 105015911211163) (lf 1531274456545771588) (lf 1711436585126035516)) (node (lf 55528357437477) (lf 105015844126878) (lf 14832853149) (lf 3244315))) (node (node (node (lf 1433759) (lf 3277149) (lf 1433759) (lf 1433759)) (lf 8707709976289488486564) (lf 117661167575234) (lf 132506789159081)) (node (node (lf 1261021641035644936) (lf 105564391079976) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 29140480991253) (lf 7449731143) (lf 141303419363561)) (node (node (lf 6375858207) (lf 131956697071716) (lf 6375858207) (lf 6375858207)) (lf 68723570860061) (lf 1540282755446358038) (lf 17249050873)) (node (lf 1026915284316102818) (lf 106115557171377) (lf 6376087631) (lf 3195179))) (node (node (node (lf 14161207443) (lf 3375473) (lf 14161207443) (lf 14161207443)) (lf 11745452199) (lf 1044949476249747652) (lf 130857723052202)) (node (node (lf 1269787) (lf 1474612) (lf 1269787) (lf 1269787)) (lf 4228276247) (lf 1513271052884099148) (lf 811059)) (node (lf 1297071879269629980) (lf 139100906021037) (lf 12765570287955625000986) (lf 3285391)) (node (lf 1333091880732508168) (lf 5033746499) (lf 14966988961) (lf 3473719))) (node (node (node (lf 99516339626131) (lf 3539321) (lf 99516339626131) (lf 99516339626131)) (lf 11216124826914795126824) (lf 14698504387) (lf 16175177901)) (node (node (lf 1286173) (lf 117660629778496) (lf 1286173) (lf 1286173)) (lf 864792845361676440) (lf 102157552558725185994768402) (lf 3080313)) (node (lf 2886000675) (lf 4362592315) (lf 990912328639266970) (lf 3293453)) (node (lf 1342097980676988962) (lf 55531042021443) (lf 15369789635) (lf 3195205)))) (node (node (node (node (lf 13423149193) (lf 3539285) (lf 13423149193) (lf 13423149193)) (lf 7315234853) (lf 1026937276964839618) (lf 1062977070778040484)) (node (node (lf 118207768879251) (lf 105563317338136) (lf 118207768879251) (lf 118207768879251)) (lf 3557187603) (lf 14832738501) (lf 131957436039342)) (node (node (lf 14832607389) (lf 119861129461846) (lf 14832607389) (lf 14832607389)) (lf 855787295844155546) (lf 1531274456545656852) (lf 139104127525053)) (node (lf 10773348923201055662114) (lf 1441187619047702560) (lf 139103053766861) (lf 3244321))) (node (node (node (lf 1204243) (lf 3342687) (lf 1204243) (lf 1204243)) (lf 4228259887) (lf 40136939708425) (lf 1080992018976014504)) (node (node (lf 84122774184073) (lf 125355600674856) (lf 84122774184073) (lf 84122774184073)) (lf 1387141674136010772) (lf 14966989007) (lf 132507057856721)) (node (node (lf 14966595743) (lf 2031736) (lf 14966595743) (lf 14966595743)) (lf 68723839311917) (lf 122609976533143) (lf 17249050817)) (node (lf 1368103) (lf 141300197728417) (lf 12913148743045081579550) (lf 3178801))) (node (node (node (lf 29138736029715) (lf 3482023) (lf 29138736029715) (lf 29138736029715)) (lf 16040452263) (lf 1044949476249731208) (lf 68727060930661)) (node (node (lf 10404368998033204142098) (lf 105565599039546) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 170427658059798) (lf 14027432137) (lf 2023635)) (node (lf 10805829785) (lf 139101174472885) (lf 122610379350219) (lf 3416479)) (node (lf 101716705222821) (lf 14161584323) (lf 17248788641) (lf 3391803))) (node (node (node (lf 117108525703317) (lf 3391869) (lf 117108525703317) (lf 117108525703317)) (lf 132503030849709) (lf 5167996997) (lf 16980484301)) (node (node (lf 6241361947) (lf 131954281152576) (lf 6241361947) (lf 6241361947)) (lf 1116998273120665752) (lf 14295916691) (lf 141303956185273)) (node (lf 11476967587) (lf 4362592303) (lf 68725718605909) (lf 3244303)) (node (lf 102815948431523) (lf 55531042086981) (lf 1876069) (lf 3211591))))))
set_option maxRecDepth 524288 in
private def p2446676 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2c261fe8b07902e145a410c815111a20842da8ac6949f293c3954ad3812e2b1c1be8ad305b9142e004800d0a152c163e88814960718a4369477f8efe00d2580c693144921be2bd886e95ff27845464afd8dce11dc4b283190af12bee2bd871495f30ccc38a4af7811e016a57ac6f10cba21ba579c6f30cbe21ba578c32513f527864f0887e911722243e782b890af222c446885695df1a7c3294aed81020352575c7c70e292ba638887c70e552b9e43786f2933717f44cd4ae585320ae2571c05d15c50be617c808105fd2b8e1f6852a95c319341914adf93b60df43984add8d261caa56dc06905792b661be8a5115af0b6c56ac8910fab21c43ea4a8f951e1bda3b4c6f510d61da44458a5095a7209c42087d895a30dd43974acf864a1c523b2c765103a2ad2566c4e9145e14da565ca4d10d52b262748ac7812e14da562c299057528be51788269587205404b8769104214da55dcabb05752b0613986a8957f15ec2f44abd89d2145a55dca4d0f892ae628480f2956f0bac3814ab589d21462559c98f0c152ac62ca87248fe3225c1cf87678ece1fc2557c09705420b724a7c94f108d0fee1fd8608955b025c555c37705b92aa639d8720954f19743934aa589da13bc4b1443f8a7210fc05b4aa382a6019405a474f90f61d3a4b5c96b00692a8614c82dc953f019415d4a0980d2282254ec29b064e0ae23b7c76f00492a6e2d985e890df25444374a9989d22a5e0348518952b0ff4304474d86ea0c6a3a5c74d0e952a4e1ba832507912a463788069151f21d44eb8518951b0cf438a4a8b80d20aea503c501140d2a2601a86990f0620f442a480790f2201a1b6c3dd0926107a1b5c36d004e0daa543c4fb0ae527f639e8a8513ba1a244fe4a858e4a1c8c2d78a1e95071da444589589473138451c49dd86c62772540c49d0932187253fca7f0b521a343904a7f940629ea53ec1670b56179a53dc7210e4616ac4ee4a79893e106253bc49f083d29ce539868b0d1225cc0168a7586c61c92539c7210e460d844b94a71802602ea537c13b028e0f224b9c5a112e529b6177816901a529ae04080d094d3171c2f14a678102033a532c169019d298e36982550d9129860e381ee94bf1d84378480590be201252ec5d901a5296e20a852e94b308c40164a5786fa1cb252ac2ed0e09294e38887c7938621f23afc75f0f8e26a2528c37d0e5d293e4d98534904b21c44124a4d911a20823f2c87b0fc9292e2fa86e8949306c431585f50ce2187a516c4ab1459291e29282d293d70b8c4f5483f854e0d241664785907e1d7601a875d0f0929163728654944714045114a4387b610d2520c299057928fe1aa8726947b03c419146858d0a00b23d8c8710f6128ee32e871294731a143694a1f8d12287a51bc94f0f9128d64a788189467097401e4a31944e1fb2517c76510ea1bd2516c4ad0e5528ae178870494530b9c3824a2791021f1a512c9db0e55288e2e0854494431bac38248459102211250fc68b00591e3e420878e93471bac4d14a1d8c661c0250dc5a31433104429347618ec221ba3c9c8790f25285e31c89ca942b1cbc25c872c94270a9c18e477d806a037c3be879590f61e52506ca0d0f89271637a89c50e5d284629a84b70e55283e34a872a941b1da4445872e9417105c0164a0989d2146a3d9c32d0e291d8e3b187b2940f172c23a8578940b102c2934a038d1e00b2500c2f10e0527fe3e2876911161caa4fec5ad0e4127ee37b871513f321b44fbc88110fd27d637589f38e8a1c024f8c9c30f8927be173870293db16cc2a249eb851a0f324f2c4fb13c927a63dd82b893cf11dc2bc49e58b2215ca3e7c7670f9d278e28d8817902e27863af89df90da1bd24eec3610059276e4e286f493b31bdc43688810f8e0af24ebc7651039275639c87049093146c424885f1035274e40e89d190821f324e7c881102d2736375870693970bac38347cb8c1a26043e549c98df2271e39689c590d6270e446888a938318344c7c98f0ded26fe437887110b51d5e3ab80de937b201442f887293771d343da81f68f5b21a43d649b986061f763b487dc936f21ac37b49b58cf21c8a4d9c82510e222424d8c2e70e861c0a4d7c5c90bd520064348800935b00d43be87518ea21edc0fb498d89f2151a3ddc6f7131a1f1a3abc7990eae1eec0fb49ab8e821c024d4c29b06660ae24d3c3fd0c1926961ad802c932712544c949a389f215124d0c299111622443b487610f8a1fac3ea82bb073e02bc16e499f8c42187c250868700592676310861f094210624cdc20b0cb5266624b82290059265e1028322932b125c2bb4993892e1c824c8c6e7061e15ca4c7c845131b2204436498b80ba14624c4c0550dd1261e18e814b0ae52616078857293070e3c18e49818ec621224bfc09705b925f61fe851692f7128c32949798ebe1f1c15d497780c614624bac6230c3a18bc0da4961800e066c4b049738b3e00b24b8c35912b925be32a865b046a125c016496d84ba06324b5c77d12d300943b8c7510ee1259e3a680630e971d2c00349658bf611dc32c4963800e2586012874b10f21dba4afc86b0fa322343e8495d8d0219fc016495b854e0d2418e495987061cb24abc65f12ab0cf438949538efa00d24a8c711129f1d84441494d8db61bcc430888d10d5252e1f083dd0ca525262818505001d) (ReplayFast.packedGroup 6 0x3186120824b03a90f561ea882689db035c18243f389da0fcc28b478b85ba2e3c3c5809c98bf145c2f783ed0c4531761fe860e98b7270c5f04b1b80d22c6a62cc62d0e0129d62d08a7498af0bcc5104c558bfa080432a4c5389d214da628c29b0662313e03582ba989b004c0eb4a83950621aa625c5f50cfa188a624c013088d311e0cc860e8efb091c3be4b4d8e4a1c845a6857294f7301c2cf85a114f531166208304969f166c3928721046a13ec5a78c45023600b44c98577009a2f8a622c4fb0b3614a2621c57d180931063f18896985b0a6c6164513857a1b54289860c987f13b4277874a987b16cc04789a289eb13d43a94c3b86f22712337c66f004a213261cc39d166a07446004c378dd61c02571c845144e183457182bc986b251c619c9db17bd30c6310861d046606d2617c8c51846250a616c32f1857065415c4c2993661caa613c767112d3096313861e984709cc1ce4c218c5a242a60fc2f30e151e5e3c38796983b0e0c16e4c1b911e1caa60cc4fd081e0faa60bc2690d5530561c3838512d5304e03787550f11304644882a10db5303e60385af0b5a29ee4ae8a7a981b0a6c4134c0b85e61c12601cc0301b930261fb8426980f1c84392836312b91e2e3c5877e895f209c4474007895e109c0038802980b0ffc28b4a0d86f228344314c038f2a254a431c32710c5300615082da97ff07f432b4bfd897e132422e4bfb84162d525fcc08306ba0b3a29dc0970a752fde00981d897eb1a140168bf3882e188a5f8c25b04be06325f7cbdf11dd2fb61058b9b0ca92fae5cd865297d300ec262865b107a08325f3c14901512f96264843a97c32f7c5f04be3828a03ca5f0ca5111bd2f7e1c1872e97bb17f45edc2a90dd12f6635b86bd0ca52f5e27e85fb0dd12f56208845897a7101c22c4bd1829202aa5e7c2a90dd2060c1664bc7859e0b5415481b6914f025c4534bc58a5604742934a7f855613fc3744a73852208bc1118654911b0f74205887a90d300241558868910328dc389487b8ca620f434848798caa188c41ac17f106921c60cc89a890d301ec433c2d1059e08c40db486589f611dc238855f0836149a431c29b03320ae2430c3770739214e23b83ea908318b4383483d8ca608a432d4835844a06d2418c299178d20b639f8a7e8fd3093c5e240258fd20092003c7e9000d00d641e80348eb320f43ac477590a61dd23adc8530eb51d5642987548ea721a43a947a790d21e9a3c5c8690f151e1e43487868edb21a43b6482b90f620d2404c87b10111ede43d87b68f4b21ec3d247b590f21ed23d5c8790f551b6e43886da904f220443143d991020f62409c88110591f7e44087de8f0322343c047f3911a20aa3f1c7f30fc51e463f987908feb210441847839082209a36dc8650db51e0643086da8ef3219c36d44f7902613da1ecc7f507b100d63c180348eeb1e0401a40258ef200923b9c77300491d6e3ba8024800f1d6c00347598eb2001a3aac755000d1d4e3a980068e7b1cf45394ba78bea2e9a5e6c2f516f528063178a0096eb0bd45ba4a7d8e7e29f25bec73916f92f2e173883e96c30b8c5b04bc98c5e1c1a5e3c6d7054606743054bc584460a4a5e1c02b06e52f0623a8570977f11d432c4bbd89b211625ddc7430c6a1c2a5dcc34f15612ede5cd86ce976b133425f86d097671b2c26086d2976311d42674baf87121cb25d6c01901a92eae15c87c990e21f225d4c5b512252e9e33d8653092618725d2c14506392e8e278891097431a745cfc69b00792e76101802c973719d433b802c973325743914b9784060c6a5cac1090e291dee3bd80349727127c3114b91868a1c525c7c24d04960b6a5c6c065068a0aea5c5c10905751dde012883d0eed2e262da84f10a69297e4f0871290b7297c42d4b878dce0c725c2c6cb093a1b425c1c28d0c6e2d623a7c74f000d1dc613a80250ee21f02522ca4506351fe643487f897030c9418d4b7f8db22b1a3fbc87b0fed2df61a7872296f718e43854b79809a043c0454b77830e061418d4b758032034a5b9c09711452dc64d98ac696df1f1c389487f910221fc3894b6d844a0c6a5b5ca230a8a141407a47098c721c225b4c20b06352d9e36f854296cb10bc2a34b63854e0c6a5b0c1b1107d2d7e217854096bb11cc1f54b5b89e2244a5acc74709c61b425abc4130c392d56191831b022225ba342c6870d091ff643c87fc96a7182c30785f108012d46150838306092d3e27d859b0e4a2a1c5a6c571046a0e4e088899300590e461c9803707212d2e1c58b498b7a1cba5a3c5af0b5a00b25a2c5a90b5600b25a1c02900560da25a0c2d1059a046c0434b3f85420ddc16d4ab78c6a2ada431c8630db52cf60d2861e96771bac50e4b398c4e189259bc4f90a511dee43c877a909f21e44274b3585360ae2599c2730d59221e16486208ecb01a43b2888692a3197c4a8481990e220624a8c3fd0a2e254440c484790e2211a598c37d16552cbe3a18a28965b19442bc4b2b85322a34594c883164f1f5416e47db8fe61f6a592c37d13912c8e549872c964319441914b1f80b203ca58ec6930ca92c6e1fe851e96330f0c1ba872c962f1a4c3964b15854e292a589c9e10f6528be517853490bf224c355885d90be2172588c7370e012c3e15586e8961b11e432c49d189f2150240ec81d13a20aea585c3790e59)) (q (ReplayFast.packedGroup 6 0x28543e38c86987301a405b49b98e8a302a425c0d9070630e4199829b188a0ccc14d8af90e26161c2c489b90eee25a4425866d10e21f143ee89c306060c143968a150262091c4a94c3986660a6c61c8c45910621f43e487dd138626a46168cca987324641998af9190e16d46428924964f02e4498c79110510366199829b01b20ccc14d83830e5e224444789f70fbe2be43898c95060a03fc247877710961f24438866c8fc716e42db833305362be467285510b06161418289690fc6254c44b8384916f22dc0988135060a2c9c3f048b786660a6c3c98c71188a0e123dac33305361f744e18305070a28540988c728f63197c3534269891e090e3bb8cbe81b30e0c3978891111e1ec43e489f70fbe2be43898ce506060c1433280ff05360ccc4d482bb032225a43b7875b101e1ed43c481f7005e00cc1348ced048631c426a81d70afe004c06c47518b06161460a436190fa1fcc2aa417b8fc6222206cc0db01b201ba07dc9311872231c46180fb0b661cdc14d830106c222dc6878379064e22f42db85b90b6a22ec68988b909d631443e28a270fba270c3c087ed06060e140bd839d12a609c43a84c51864e0de414d82bb18a201a40318cf70faa1e2c16e872d013a225c3c687670eea09ac1ce4cf786f21fbc448839f070a32b23cdc1690bcd03ee4618361116e0c9c1bc829b0e5e223c3ef83050606225c3b388910f920aec59a839f073a017407d8171029e04941358c3b117201a40aa879b0f56071456c4c3b8e6e169429785290bda179c36f84bf09321c0422984e4987324c414d8c3919fa33dc4a2890306f20c9c61d4cf7927a1cdc2d983011a1e344451387ed19ed344e39b85a514fa268c68980bd0bcd344e39b85a514fa268c2f3804b022a0212688c92d0b7216dc616829b11fa0de41938cbb166a1fb43f581910fbe270c18183851359343e2ca85e70e421c9408b823506d1343659b852b0b46342e2258d0987b6106a67fccff12a5340e27d85910a511e163c285be99ff31a43c04c3999fe340c61c4d078bce17b425f84e49a07309c47e4c39987223fa67fc93119fb0d844a04cf393a6146a1b0c74506c133c63a28362926324c44604c2f8e7e0d8660385ab06c124c6498829b185d30ee6798cba8ef326043bc4385870a30d634b872c94071a345014a7d8b4a2cda498cc3b126225042d98a7d06c3301c5cc836116892fbe2d28724926330ec6788c3505360c0467e8c33115e05a45f78891111e211c3e48d03124e303c48d8d05126213ac67f86da9a0b16542e085e69a0730cc14d8c0f123613a44228a27104e33fe1b18cfe9a031354012881099ff24e40cc85f10be620b414d8c2d18a20af44b3c9670edd20b61ff8661188d0d8e4da8363105933f614d8c3307061cbc44887c9181e246c0348a8b057a0c940cc89b5127133c6619894298770a6c6788c2f987633f467f890106f230ba67fc6f310ee1d9c67bc38319ed33f614d894311fe0de419386f310da21ac51387df138630b46658a9c98770c0461d8c2712021bcc67dcc5b10d5309e1bc8cbb184e1cba61dc943187623fa67cc47109c933de65d88fc99eb1bcc49f4c2f985e0c9c679c7ef0fda1fac3e487df138630b459a8ccb860a332c1814cf18e7e2502677c59109f631da617c901064e30ba676c69704d2217a675c3370e2933a63338ce784de1ab2672c33519c7199c3894ce1866a1c4a42fc85f0e59337e2938cdd87ba336e249841a8fef1fdc4b4819716a533661928b5099af32ac2964b938bea2e4c2fa86230c3e1adc314894b08313356275851699a71054668c4f90a4d32b66568154999f05ec0fb4c85853615ec2a88b37060a01746424ccd8f920aea665ca150e5a064409882471359332613a86ac998f187c311862d083128de51b82ba998b10542954cc3944e3192660c9f718c932fe425866c98730de4193872f1122225c3e487d50ece30e265ec08f18a532ee1938c2299730de43974cb797c615da657ccaf0ae132d6338861c9967049c16e4cb18bfa1ba2240c5570902156a657c1450aed32b63ba87a09957043c02680849953043c2964ca78fbe1fb2652c95d0e4d328614d8ca08efb0a6c15d83050606018c098877c994719e43934ca186622e2a64fc48f12d132760c882bc993719e43114a9f85360cc454f4c998606325e0fa8654992b0cd438982150605305e34b8c1699270e0c5574c91811e30761508c1c991f13e42954c8d8f8e1cba096c12d008e037a645c133025202e2644c24503ed321e14d833315f21c4c24789b9106e03fc0848305190b0aec3e487e0906f162c3ad883699070424640c7bb057531fe0c68037039526e614d89b898fb05c410881f6929f253c3894c7b8bea188a63cc7cd0f1e02da63bc4150a4d31d6207852698e30a6c61682bb0eb6010c3cc80de89ef000400284f68f270a6c1998c73142a224444787c913ee1f7c6288c2d15f20c142c38c710f261dba639c29b06661dd43bd879918e62be438985870b121dbc4dccc2d042a26e43e24c738536220c43e87c90fba0c14638c29b18a20aec03180de92ef13bc4bb4a118b7628421f9c77b07e6254a637c067017531b639287230d1e25ca635c04105b90fce3b783f30e9d31a62f985f10e9d319e2fa861e98cb1f4c44782dd0e5e27b604789ec90871e04421860a98c70ff428b86d5134d) (ReplayFast.packedGroup 6 0x35966b28ada9c630df44bf4e2f88ee15c2716c3fd138138ae1f384349c530f9c21d4e278cba1a8c3938325073938963398aa89c4703c41904b95944e27dc1a28b95057d260632f89809c4315fc3884e1f87c2107a70ec0f10aed26063048981110a1c4270dc3e1083538664138e178fa625fa257c4f1095e36da4c4c0571311327614e8c9c9c2b13f463a4e1381a6035402580aa9c2302042944e0f88ba34c422f4e0d88760f9c1f186529c1719ec206865309960faa66dc94b19b5382644b87670739329e005808690c30ddc1508861194e0c0a703c20b0cb137fe16882cd023637fa702c2a7059a380e1a883530059380615485f905a20b3430f8621023612846ffc235005925b62fe8647046625b45aa4dfd84120c6c13086549bf70c842b686589bf308fc61a43378e221c5433283370edd37de370831d0646047c113802c912b0bac176801a8feb1fd444a4df58bf2188a27ac4a3023e00b2279c4f309e937ce08680f49be304340794def9bde16ac5a28a1f06ae1c8a601c55b0aaa04bc07f8c029bdf1c943908359143d37b64ae83670e4937ae27185e287f719a41fd4de98dd6356a6f3c72d142a36c412089529bcb138c3a385ec9bc7180c68b4de180f6020c07a4d4589f6351454342db85320b6a1f2c45f07ca116a6efc11b0109377649182dd012e22aa6edc2d100a22d026ecc27112d5375e08f8113063d3756250841a9ba716d43954dd1892611e26e7c5a515513736112820c9b9704541e44dc9822603d24f4c29913d132fe2558cbe95a70b3c16982eb036d25862748ad28a730ffc1fb8960896b14e425a85369b5b14dc6d680b49b8f064c14e82bc9b8b025c05a484980d221226e1c635135533ce35985e890930ff44248cf29b830ce40cd82be9b7f16e43974065868a019415f4dbb89e236ea679c19919e61b5c4d34dbd87e217c43064dbb8b6a14da6dcc38112d536de2da872e9b6b15c46d9c4cd0ca536c6094812b0e5d36be0348da69aaf0e743898c9b93ee1fb226bc1610bc908f6124823d073912a62fa8c9a888b111c22284a909ad1f5e1fe8d57152902e600987d30fae1f644e788050f1e1e0c55e8c490172314c2bd84d11b5b053c54d4dab86aa0b4a6d4c57f0e29369e275857f0a3130ae19c8c2a9b4b0ce415c8217842e0e723d6c7ad0efd368e10889629b431e9c0cf4d9f8fda27dc54647ad8f5a07126cec2610729366e19e837d0532224444b8d998f921f543b382b905b607446274c8d8afe16d46468a8c9b2f16d456c4c4f867a0e7229ac33b189d10962dd84250a6936563978a150f0910fe03484e9103a0aec3e287cd149a1e3c21f4d938c6a0bda6c8c37d18c9208627588211531363e36e87009b1b1d0c319870a9b171d143854afb864a2bea6c4c4b30ab5361e1c582dd026a1cba623c669188e122c3884d8580860372671c34319c533262438cc895971bd456585389b0713ec2964d818b0e1c42695c09700d234aa3f3c75b0fce0d1a6bfc349063535f612a82909af71a542dd87309af31cfc5584d778746040c1ce4d75890a121c55e4d739ae20e7c0828101156935c60858107156935be1358b8f0d5103ee2dd80fa9adb0ccc52f4d6b87122e3c3964d69841219526b3c37d05b535864fb8d610e213596302851a9ac7145415e4d61939e209c30085169abf05a41e64d5d83322aca6adc745145121fe43f8c648e9717c42f9874a99e706641fe89a7057a1b546794d5985ea1c126abc6d50a3535562f885f312c5354e49880b69103220415d4d5191061c4a63ccc790579353e068815f015535361398860957713a40348abb158d352e2da8a509a932f9422c4d4787fe0fdc4b14d45898a15da6a1c67d0cf600b26a0c081059d34fe319845e87cb0f9425e843a9a7b0d941b3802c9a771c8c390861f023e296269cc35706b22d1c01684a10e412d3e5a7859b0e4a1c841ab83591a6f12840164d3581d215da40ec4e900d2207428d4d3389c61172698c3db087534be27185ec8f970a643e582b89a5b044c1904d2b85ba25e64bc87d29a531b8418e8323044e0dca693c31d044e0c8a594c0971651216e42d86a69a4b04e42f24d238362187a690c5ef0dc630b43044d1f86fa0a6459489548fef13543fb880e85bf0b7416f837b0ef53476389871106820cfc2438d009a37211c3e48d198c16345e36b82b890cb13ec6818591195615cc4328576987716943908725046a30ec016849d0bc617b41dc8d15827e05aa61dc117023630ea3bcc7790c11344e33e867b059a0b44688c11b005925860c989609a1f0d0c335871299fb17cc14e882699ef0ccc2bf89d38576274c28c4ced85ca20fa665c141014932fe09b895285bf0b7412482de990f017c14f82ba990b14a4295811f141531ce30b8619094931c62088cd098a305a406a4a6989ba29a2622c5470992290a616c3ed0a4d293e2da8920935b13842f649a989d6155a45bc04b0109212e14586ce8fc71cec39247b5806623020bac069190103ee34a8425149d03660ba819e806703ec06c884b070600ca3c9c0ff106d00ce3f18333053600cc4d487e30f6a1f143c947b595f215fc3da47938fc62be42c48587066615fc14d88b6806700c401985b70f251f8e199829b188a1f8c4d4c88310fa1f243ee89c3135230b41818305070a064409889ac8fc71f8c6434c458b6e))) (q (q (ReplayFast.packedGroup 6 0x141c7174f738dc6151c2a284c91c5526b63a389ac9ee3126424f85ec8d170d9434587229b570a9c6d54f6f8dba2fac5cd8cda9edb2af428b84eb123d2d9e01689a516cd3dae4f089569ed3127c4d24f6789c617aa7b2c62b1dd13d8e02e80d49ec31b941684f5f834a26727aec1ad05a93d6e7858e109eb30204647417b82f60c127abc52b178a02127aac5d10a4d3d4e14081e899ef01a446f8cf712053d462f685c709c93d3e27285ec9e9b094c3674f4b899a052c130803c98df054c6374f498da21b24117828e9e8f1e9c3b94f4588ee3b527a1c22b05993d0678585289e7f00b420b85269e7b08ac1484f3b9db214a279cc1ab05a131ce16882cf10ce31cc4d24f37836637fc3114f3588621522766c5c51d993cce1288290841b128c39c820d079204640168229063e0c6c09c82af0b2a03d2106c4a3045e00b46eb824f0ce60a420c5c6570ca6062c1064acb89d22b2a5b3c07d059d15265b385489e6315fc2ac4d37807211d407a49a586ba269264fcb3719a2046c69b47a38f4615ca627c4fb150e1e8e2b880e908e200b211ec33d047a0e7415c8da503a207143d1819e84370cf43f788831122313c1cf8955151a086c6f38105193d3cbe2838f2d8a12003a518c39d14620ae2795c6eb13a134561ab8b96950b17b468a85e28d132a1434487230e4216b469e4f29834a1882607c739181d3c9e4fb87b29e4b068c1664f238e4a1c84344c6891a793c863a287049e3f06ac3114e4b8de61d46436886b13ee270c1c28e4b0ea21a542db872a8ea30e1c67287510ef60cda725c86b13860e1443689f719ca1cbc50a85b90ef6254c72583369e3b006c22c4207840e00f278dc1f50319373e3398dce97e73c6c1b2836717e53c6e37382d31e2e148450187269e33082c19146c58bca1b142f34f178dce020c1694f15869a0d2c0164f138e4e3c461ac8f0f86ae00b25f9c6e3005a280c5f94f0d8dc6266c32a8971046a125c3484f0b89f2248a784c20b001d0be616682f905a537be39d8dee9e0f1cb450a8a88842f087410b4f05854607046b34f0383fe0c6a780c69d00793bfe2fe800e9dfb01d42944efb84421f9a6e4c3210636050c6e44ef989d225322cec59d0b3200b277bc6e709fa13fc77ac2d11de7068c0074ef18102045c08c8d410dce14a2777c11101e93bb611982d29dd71b8c25084a30a593ba60d88d230c4212846ff4ee786fa23fa29fc53f17cd3b9636e86df1da13b8e2f385eb0936139259dc74116753b864ed8db682ef1bd41bb817699e7257432a46b18d6233ca76fc1131d393b7676d854509f214140434edb809602925d2c14b17493b662d185a700593b5e2cc85769dab1964329825b04193b4e32986570bfa09641064ded9bda1c8253dc73914f53b4620a8c770c3a18845e284a3046600b25ddc2f117753b3e26183e308f13b36238802d0b2e038c2b94ecb834a2fc2764c2af1d8f0ab40074e9d82823a72762c3fd08853b0e07483209d83080c32a47ab938636da3d1c7ab0f45300619f8271073926ee0b485ea82ef21dc3b3886b0fa221b43ef89f7065a0a843d98e3719ca30041828303091e03fc3b7823d02ee26ea6c2c5590aaa04c46c24ebf8c6e1b4a051c0a3001d3af640c8abc9d77051c02d4e599cb2079400d4df18282014c6f84eb989ca178a3e3c7110f8e294275bc223051d2ede2eb8167176d3ad61fe89809d672c2c3e38e369d6311dc23880e901e200b44b6800e9d5f170c01e4ead91923aae71b8ea98f8e32e2259c9c30fe61cbc3958555049a12cc5444ea78c66138c6c685e305e60bc400d8d3f08ba0f6c53b4ea58c66115a751c2a111913a86474819911693a7e476865f11d13a7602980f29d37046c1b94dad853213a404b806912fe1f4c3ec89cf0f1e1e0c28c857b1b593a6621d8e9788b6117424c841e9c17097c01e4033839e00ca67bc4eb19ed119e2fd846695770a6455d4e07821e00b267bc29b19ed1ed615987b4972719c45c9446788ce382a446c3e11119001e1eb800697d313345f44ccf8bfa381a10ac215199d30662fb8c189ca7130c7294dcd82fe3732665c05319953a560da8622869f0d3c3924e938b662f7a748c38318012d0600481ab16813a1674287269d1f0ab43744e8d80be0af2745c18f13d13a2641a831a858714b416186e89d0f00240424e85864a27a24d8c62713613a0e4b48cbe9d030ccc4404e7f865a353273ec0811cf70ba41684e7986661c4a73bc2e3059939d61be82da9ce727dc4aa4e7189d225420e9cc5d03a6111a64dc32d1c6e326c6a64187830e0732737c17f036d39b60c7851f00ba0b52735c20b0ca939a604082d29ccf0ba40408bac9ccb0cfc3894e63855a0c6a730c29912fd397e00580849cbb315c0524e5b95d61cb272ccd3f1a62117272bc6630edd39560cc829911170cf444589549ca70f8c21a4e518ce61c82727c105073d393615386e8958b0cf45624e4b8b0a160c4b4488d881e223229bc72f026614da724c3411c8f162438a4e458b0e0fe428b4dd99b362942135c26b1bb1205e40b8abc880735842014e4386f22dc43974e418a0e1ba24bcc069067a0a644bc8e30975f1a5c5d74e3f867e199c52f4e3d84321ab204ac0950b7a14da508ca4d138628424c2c509130938ee0d582d29c7328d46d34e37865a1c4a71ac33f073938ce25584b90d4d) (ReplayFast.packedGroup 6 0x3792819c333060d40c6025800ea05f17f41038654a05b409c294502b995e11c407190258b8a2a1a071c0e301da4092814d02300594096812802ca04f15c480f8576a04b3154007502380f2003a751c2991d4540862ba8d2501e5407e0a28fa095bb270c56e4d4f870623c2434c0d510d2353a80ec5750bca04e47e45015a02a23a280dccdd0836127c2b850198b3629da80bc2850d9d40561bb88faa0270b9c1675011893e164420f4fe98c4e18cc20d4fb184b2094c11b40859f6202141f083dd0a0e19647d6894b062e15e40a58fe8a003080c32c4085810a1644800500f99961522805c6e50bfa3fca801c92911ba39844584efd854e3bf2800c0851f62127c53b8a790c2218a42cb802d1fc73eb410186550cb211d434f4fb1810a127c7d886110c323eb47f1900b20013f8e0068fe319b540067d886111f5a021480084fb0ac629e432986291f3e1a7a800c0850b2202147d886111f5a15ec1f68a79089618c4314900d072e051c2a486ed20064002806c55f0ca6133434f500b8b22331a66dc50719b5400e3748bdd2005336e005847719b540262cb802ca00f24742748928a00b0aa4801c2ab001d40067d48fff9ff23f3c3da8817119d3ff648e881712513fee08e811f05a53e7e01c8f9e9ff3238c7c88b0687630ebc1d885ea9fef06340074fdb91c61ed44674fb1810a3ec42af8fdb02960e5a7d8c0850b223ec25dfc201007a17f45df4ff586660cb44654ff380b6003a7f8c8e90f6623ea67ac76119e93fae4d282ce9e9b09847a64fdd8e86212a7d8ca770a0e0db40058cdb99b615e26ecc5eb075e1c1266dc113028603ca042c08519b637643088fad1fba103c7d88fed1fb2003a7eecdd90c223eb466d80851fe2052c7ec8fdd1fcf10240074fdd9fe2052c66d8dd90c223eb47eb8fea9dfb380c1694dd99fba3ec466d8ff11bb23f640428efd1fcb101c0074efd9f6233747f54dd99fe216cc7ee84fb19b602141ba8261071a09647d68fe51fce1b94078847119ba0c842298efd064a380c2948079005a0d5c5428dd90c6618e44a0872f111e27dc38988c30cbe23ec46a8d9b117d230e46188ff1b3623626ecc7490c6e25044e288db118a37644804ff199b602147f7ce2f1fdb26140074fdd99b602141b68fa51c3a3f747f28feb9fce3fa6266803c9fcf194c32b86e3062e15da7f2c2611296003a7eec5710aea1b8c18b865899b7336c3088fad010a3f747f1cbe91fbf052c01e4fdd99b618447d680851c5e3f4c0078bc18a122f0401e4fd38286003c28485729da73f5c7ee841899b7336c0428ed31f620e5a7dfc4fb1f8e15ca66dc0851da63ec427d826104b2094c7ed894b19b611c400784531dfa14a47d0807b00f22a1c01685b31fbe18e40dc82371f7e2a1439b8fd29f7f1d147df4fe1999a22427efc375138a24fa769c36d1f4a3f6c01e8f2f0ae22fa42668e1f00563b4a7eec02b1da93f6e1308bff1da53f6601e84c51c3b142470e4fd789260f7420c4fd5934a0b4a7e9c07b00f20dac11b802c9fa323c43da88dc9f9f23943da88d09f9b3e444728ac711393f2e14d832706093a8675088c89f9313ec2ba8fc79f4214a27e2c2e9059d3f0e3ea8aa09f831bec3744fbf875217b27dec1111d393e860268fa09f77014c6658fa101a93ee638283af0bd93ede229849908413ed6014802b06dd3ece22583db08393e2647d833d11a932de0d38236810b021465b8fb11f1200f27d8c14b02862a1a7d7c27311f53e262fe8fac996f02140068cb71f1217e430c8fa3007a03bc0a5857508e2082c20c86550c521a7a7d1c2ad04ba3e66102818c9f133e6465bc00d00123e243718611083e0db40148cb70ae13e260428fa308a63eb47c4803c9f5b098412c86549f571bd47d4c8c511de00cc46d4fa78e8e1b3a7d1c00d083a10642fc86190052124c7d18fa58296050c2ba4fa3801200f451980f304b215dc373818c9f43043c0794085807202147cfc03b072d32ee46088eb11fa32ec46b4f9d923213a44924f9b93ba1c9a7c8c8e509d2238a69bc44b0a8102167ce8084875b0ec41d686ce876b0b946a04085810a13ec5e040858b8602147cc800d0c521064249862b0c3217e4156803b1f3615d2042c2ad007634dc1da8d45062e02142fc86190c5e3e42042c0851f3b1314667479b85d63c9222ac2eb059902161568d37076a13ec6a2830d01d20c5c01d8039001a00242b884690986106c0168f2b08aa18e42948f9d0306069c37480850df61e6c1ca4f9d807600e411b8295075a0ecc5e58e1301093e6e18b8f909f330db46674f918396063269bc2ad007234dc2fc8619076a351420a8417062e0c34074818d005a3df411b82870c850ed62e18f9108a60ed46674f91801a10642498cce9a6f00347c88d45199e11a42b684bb08360ed62f185e5076a34da7c8c5c3001a107c24c8f910bc617941da87489f2f170c2b84f958dda1ba27c9c2cd05a60ba40434f919f2211a47894f918aea0c343934f8f88a6178a69bc469001a00247c6857301d234da7c6c4fb083e18b478987489f170d640164f898b8a3e1e09e85e49f0b121c41b4f8381d2046c1904f81805a11c45f54f7f854e195433a8b9b1d87380c7614f7d84ba0e527bdc14100a602aa7bcc9410afe24b21b8c02900560dc27bbc0d51792007a4ddc74713753dd615783229c5f)) (q (ReplayFast.packedGroup 6 0x1b8c83949978a12003c31484130dce01640428b6d0b8617142b5899700792db622986e700b202142f285e31f1a0efc0b38f029627016404282a71626406c24f85250b3a380c5b68efca0ef332c2a3501b9626406c681807b0106021427d805920f241dc66e9056a0ef0a9c83b5079854e184430c84170dd21bf47025075854e0d241da4f039e0600b280dcb1300b2021480cc4fb0a5241d403d8e1120f2406466e8641003a406c65785c3001e0a9c0d1803d040a071c141831b058e07a280cc4fb0a52020c1538411203141e683a807b01060a9c31d90778822380c016831b03fe003a83ac083054e105c80cce03172e00b2589c059010a406453b8b1314f141ce01e81c71f31418e0c7860e9f5703bc7d5501980b2021480c8e1d20ad3e667cc803ca0af333c007502d8ca6414434f4b138c320a9c2098e0316254066153849306da380c30c8b138636284c77e82031c0d016602c8ff9162640647fe4f4389f640b25f1c6e10dfa418c11882ce962701645898d031ff2404427d8be30c6631ca5f1cb131a063fe480884fb17c631ce66e902697c7016431c904d1626104402c8d03010a020c0168be305ce26943a28d5b078a1b847a14be380b22c4c681807b010613ec7fc90111c22114c54286fb20ad2c4e58980591ff2107431c863320992c4e02c8ff9083a18e420f802b00520db47db8a7717c63ed48398b13030606da5f1c63905ce1d146ad8f8f0dbe1b84813857718e600245f1507394ee0db420f802b00523ed458981b702fe19627fec7370e413fe67fc85911ff9418e37086fd05a13ff67fe80590c5e189c826c8eb1fff1ed446b4ffd9ff2105c02c86191ffa0b9c4d282cd0dc2356a7fecff909f6016431386111ffa2bba7e4c4e5007212fc7e44aefa0a22b745774ffd80b21844313862d1ff2105c27d847509ca3ff437d85291c22020c5424ffd94fe415a7fcc0590c5a189c3088a7920992c4e5898d2505a614248134863926a230447e886311ad349616982cd05da021a589c6e70aee32bc58f405980b2165402c8d25162618a47fc4ea99d521eca589c93f00b234945898ff98b2229e269bc4350a912c4e24f857b0c320fb422584150c622c4c2808ff91ffe17044d28ffd1a6e152408e86e100960b3406080869fff3f4437a886d13ee23ac57c88d69ffb140424f85c11faa1b8469b4ff988a6112c2bd87491ffa17047fc8549023a012c04380bd0bd53ff6379886d13ee3ef47e84ff98a02114c22585c11a6e152437082d105fe030c2f54b139ffa3ffc7fc8b1320c641cc02e86f110da273c28f8916a0e740147ea506391ea205c47b4fbd8e2a3ea67fa9059119132ee82586f310ee1d9c7d48cbb11693ea63da88cb1a9a22ca65dc8df18470df461140599a4a01643938cbb0c223ea4315904d082e24fc47584fb0e4e417456e84351f7a3a4e37686f30dd221ac83189c31d2615ca838ccb911f93ea6390872719761cec3214cbb8c62104c3148d3d13ba3ea437988770ece412c7698cbaa0df1b1c1e5506d899210d24dec6f1137a3122835c5010b8215c273bc9a51ced414e2808453089617042f2854902ce3a742b9504b91da1ed446c405380a6003a7d5c5c50ae93c0636f8cae9da723ac1bc88fc80b33eac69286111da63c0402c4fab9a4a3b4c20b80e300b13c0627d8add1e0214a4829803c81c7171454380e302721adc35c85e89da7349402c86290c223f5c20c8ed30ca619645ec84990d36081c67dc5c50aea04e42f440599a4a184402c904d082e13ec67d904b150e170437686e91f5613ec2e086ed0dd216cc56e9057056240bc3498a25127d415e5ee800ea09713ec7e34fc39f862242820c07f0a513eae02785289b6b01fc79d4cfb89f6417256ec4751b69135e0fe827d046d016667d8d250c62114c30884d720d63e5c02c85b30b821bb43748add0556412c7d54add8b6641047d582b110d62b7481750418552003a02ccf971a4a105430885732082415c37680590dd141ae67d845309ae349420a86190c221b9c2848f2d20d211d42e190570ae9410620990410a02112c30c86110ae634dc2a486e100a6003c834c2071fed33ee69286310e9218447c785b30b8a17042e186ed20d21ba48028cfb1f5541a62b49067a0a200f26d9c4751b6541966508836a09b3f5c20c8ed30ca6196482880290012413401c869ea0c7044458f4fbd8b823ef2830c27310c1417e01680831e753ef628085731f7a1522820c501007241042e68572a0bb3e5c2e290410ae53e5e23a8f969fef19547058ff689af171426b40df860604bc06f505b9246322656388aa860f0c1c6448304a0b30cf446f505781e600a4086841908a617926e5c11b1b954156073800ea09f01a44f150219e8e06727e6c9e302122c1a7d7cfaf117d390e7e688ef124e246c48088af09d2390a7e6c9b7138629345ef8fcc9a4b349437184fb0a1229dc20f8fb706da00a401586530cb23b5482685c5204141360798207099a15d2692d011209a171480d857308a63492826d04f127e16cc8265053a0a211c4817865503fa40a2828c65304b61962827d0110ae23efc1b6504d8de2412e43590499386411e5ef88eaa08b071c0c650439252247446e8a091161410601b869f01c540fe01b869ea07b07f432a503b81da003a81cc1ad05993abe2e28eaea06f0df446f503582c2) (ReplayFast.packedGroup 6 0x42dc7178a838af2044c6a14879927e2bdc83e8879218623ac54186f09923185c6894a83928221ac4e18a83208e12e4394869310d61f444e1886d0fbe27dc1508c95192219746a1867d0e2203dc858893d0d2e245c2c38d8712d53246150886b0fa221b43ef85f518f6188c32a8653036606ac0fa847106123cbc007802d01ae0aac03b8c9100b52bde83e8af71d4617d4378838311ae250443689f70ec20ccc73c90cd8cba2c7257bd07d11d521e649f90c310f219c42fa8623036641f40d58ed508ee2bdc3768b0f9e5e2c3c00750b189f642c257bced508e200b4280847711d61bcc43587d1001e307415580e700ee2bda858c083216133d6073857290f341f43388879128e236c477829b066617d41c18cf5163b1f8444883030e5a07d458e4879a0fa19c431590c310f1432e199829b060521e637a886b138623ac2fa89590d2621e204ec0ad0139432627d85911c21430e30a8058a0fb15746a1867d0cf641f449f80e90dea21ac4e1900921923c54861864b08ee0c84763ce231d8d43260748749217a16cc86081171f01431e1be8902a18b0e3401e50c39c3a15dc37385071e120c82860c7a30aea1b9c3258320a17f045c2f450bd9f1a1cba85dc4fb0a4d42e61a590ab84520c6a84dc4fb213541f6338855c950f16745434ff78b2a1c9a711c2af1c453f7e51f81b312e531ee28390b68abb17d42ae8c7b1b663fdc7d68fde9fef36cc81684770ada15a42af84711e323fdc83e4c7b8bea157463d85070a12415c23a856f1e5e082c78c86551f5a1a7a63dc0590aba31ec2fa90b72156415c85c847108ea082c0d486550f4600b434f8fad1bad42ae15780f1214226142bc8fe31f5a11c423a802d215600f285cc059001e42de23b83eb0ca6132c81650b5999e082c0c684750caa097c34f50b394a61cb2858c59d0a5942be21783eaa15b141c236c5730ae203a4236802ca14303c44c28d2720113e0680485e69c3f178c1df85e48abb17d46b490a30c560164850803d01de052c2e68f191c3e0a9c5098d270ab9387e0a58623106a387c0da455d86a6380c7c084710d721294376855d0dd12d9e1728b66a143428449f50ab828e42aa850c5f500b2428431181b303560a9c8568f2f0dda292a856c501214942ae08e805aa14317d46b490a30c56016485049c786ea1a4c4e350a18bea1bc48508622a1531a4c62a50a1906a195432c8693138e0dd401e90a101de429e3738322a14320d4850803c9ad31a746b450a58f4640262c99008a14711d434d8652a14303bc70f8ecca1030e34840509f83663bf284ec4fb00b2426e2c88526a133212c016509384620dca843c4dd07613fe6280857901e207fc0fd800f086603ca70fc231063d0c462fb85f9001d03ce283803d01de15e2042c917102e248a02cc311093e421c042841f0a0e01642cb836d0af2002c7db8e1f1ff203cc01c81390bd62f648164ff98622127c84380851c3e0db42cb9092972700e409d8ee28c231bec7714085810a3fe41ee850700b215e40058311022603cc01c8611205a02147fc83dd0a0e01642bc800b0622044c0798139210e18645c9894b0d7217aa2b2c6e70aca349a84bce03054e3492815c6eb0a81021602c8311093e0214815802d01d2047c18e86e7055a0abc2bc909588ee003a815c6110622021484a8409205542568438fd70c224002849d001005941e677e82a7044a41e2815d0010ace40ac8398d26a1230a2c78a8236a11f189c3198420a11b089c32c508b9e2a0c7a844c3c90dfe0f0a843c5910621016602c83e10622157c8288eaea0570ab40ff832280b30c440428059205641cc24f85611bee157419189970406167453b5085854e0d24173831b049e0f12841c4e91091420614283c8a0ff1b8418d4f0f8e4e102c78750799c060c6a188c31107ba0f8456e506986fa2402833ca5111f53bfe47b88f516432b2444f4b13897e13343674add8a0e32bc56e9066932f18443744311932e016483f8311130a15c42b987a3132203bc1188475001e17f483443119dfe3ff483f808500b240ac7818311010a016481589971626124c2b68b2106da3c542949073023634a43744311810a01648158eff132e2c4c308862d06223f5c83984930ada0c8c5258f15040634a408d8c849fb30c6432c4effa0fe021402c8eff205641e44cb8fd8a057333c2b68f189fb33f647818b218dca15b45904fd986220db4188856d20e60c8c104864f001e40ac7ec507f80b2021483f8b69855a2da283fceff00b2021483f50799dfe265c02c80850c22186456e90790c56420418884931fef0c442b68f1920e60c8c1018209005a046c0078ff71fb14206840907da0fa40b283cc6190c223bfc02c808520f241fc840c2ad04162ddc0c6507f9e0641f62b69073063941e63088eff132e016404290790c520c44249856d1fae3c6483983110ada0c8c101907b805a046c29443118aee0c4432c50798c223bfc4cb8059010a190c22984131e222b74816856d20f23c661568f18a0f341e43708323040600b41a681170e9217b27fbc14900b53bfe4cb8059010a26142b885730f4611d41018eff1d8e0c6a77fc20301de26144c882311dfe3fda83cc00f055e1ba2839c2af001d3c0e70e800e932f13ec4cb836d1e05406e3a385e29f1b0df447e499789f6265c7eb8f038a12415c02c4b6d8dce)))) (q (q (q (ReplayFast.packedGroup 6 0x87438940b1927e276c05880e3208d02c6427855d016218dc27d85912176016466e8d35173527ae78a824a909f24fc071855d016218dc35089eb121624d448b894111ae1bc4436887310d621144e789f7100a270c6878e470e561cbc1268af90ede213c34c84ad896e12b47624af987f61b547224aa5856e146a4f5c9eb01c602c4378886b13861cbc1ba8ed313c20a341718747134a0f124f5c0e30de221ac4e1872f06ea099c4f0c67500b242ba071c0e3127d271e28f851700d62a92428c677202d1af60af8fa089af19ac67041fd8e523982071c0e30cee1afc35e85b31d25038e07181fc83b717f485181da86d700342fd8f4483fb01642d990af201200b40fe850919e907f62d990091c5e0164857802d001e07f435b86b90bc507f62fe90a3205e056c36241db807a1a7481740ed8e8e27aa071c9c70b66157405880ed127623a410786a101c62454378886d10d627dc4e181db11aa2be473c8e470b0e090a0edc0e311d20a240ed8e2f178223ec8768b0b2152003a0edc57b159e3fc43a390e913d503b64e385b301da038e27d802b0b22279471780e31f8d03b64a089e110a2271c05886f121c60a2401385b30c6e1534436886b108a289c3ef90f521e614242b985711f2e035c74e80ed007a394c5d081fd0caa17bc36e854b03b63a8c3c08f9119b2083c26b818f0c1a182c246850f20ca233a0edc36b046e076c66d50f38b6638bc14490f30e8e003c2fe8c5521461ae434e90ef0bd143ce1b590f3001d43d67178289004e3ef438a832521e6003c28485730ae23e5c74e80ed1ca600f45d081fd09ae1954751818f0bde1b743c0854b1f222be44668e2d119d43ce0d08201046d438e2d98bc121e61bc25e0c1ad0512009c01582e30e8e26948718d5f09ae0b545e08086a1e721ac4e185b31c5e43b40078c550d2643c6769872ca1db06b414485090ae63e5c02680ed007a2e840fe86551ec2077466dc39104c521464e380b10af621444a089e10af60a242d98fbd0e2a1d1c19286f110da43b42fd847719b6428c82883c921df058401e50ed8af63ef414490e9139e0a242bd8fbd0e8e1c541928d5f0b6618dc1e483cd03c2135c1cb8f9f14de10d42a48923122e235c54c88aaa1d305842ee8ba11f4d357e1778d5e90a3278405889c7128206b41448acf10a208dc2fd81fd214643a2875c1310f0921460d682890b662b3c11b820103fa003c28488510af211d4874c03d21c6439e47590e58f6623f2871c74702c227aa428c2ab10a1271e2d989c70cee2e6c07486f110da27dc4a0865d0e221c4c2bd8325218142fe0749009217e4302870c471199d42861ba83229d770abc8508ebb0079437e57884710cb142462fd8477214635a40794ec381d215e2578c2a71d8600b24e3c0590b6602c485786f115e240240168e2f130a1e8c074800f0dc6271a578c6f110d6270c4a090af04060a244b28af1130a003c0d08c5521221a4c86dcf8d0e592bc610189650af62bc24e3c20b1e32271c32a50d78dc6158c8004af195e208dc71181a1001d42be27090d6a02f0d441448203035a08da7c5cd3d0e4936e607882af2142281c19185cd041200f25fdc5fd055a2fea675cccf16d211c478a4cb7855e4282630c8830436313e1bf8db895271f2410d40b1816224fa3b4c59d189d1cf61008cb6816717ec23b90ae816302c405986770d7a1afc5cd859d0bda045468140b3a13a02c62ae8641016202cc378886b13861cf439740b392821da447e87470de221b443580b318c227dc4e1865d0d821abc3978713176e2a4a630c74709c621ac05989c30b8a170c395803d0d26405a604c6f310d6270c85e4b9d849634547c54afb9a7a1c9a428c04d05a520ee2c48cea8b7f1a74142838d176e0f22133ce03054e092e18e831b01d22e72058ce2521aa157432088c1128202c4378423f98c21cb411f824903a902c62d980b3016223f2059c86b138621b44fb84e301661d1c86d86930d761a6c34e872d007a0dd40b083c915f617a2059c67500b2435a058c86b0fa2270c43689f7108a245c21e86a10a9a0e647248e65016214c47c6872d142a092c0178b8f0b7e1b5c059883a849721ac3e889c310da21143c286991b0e214436b80b3a16225a2058c86d13ee399448b8e4910ee1d9c43589c310e61d8c4e789230b7616f4274808512d243443ce87ff04ce0dfc1d1872d02aa092c0eb80b30162278c6048aca810b245c1ff8587010939963358e6490a717ec42950dd891e182286dc4e30e8e436433b884aa1b300b40b38f80a1af19d423885930949393e43b876710da27dc1a08e4f0e2943562ae89349c4b16547124e3588e21292136c26d1c69434e24687109c8f0d14723501989f616442938407203139be1128e6e9b7339246dc50d18b7a254c4b490cf8b1235c438a50b187fe19a4304473d8e7a3e3283ec74702d23d9a7fbc1391e6f04340b54e93a012178a65dc02b1e6d25ce270802c90f342c47fb455d927e430c43c86790bea188c83e8c7b0aba32ec0d281af1daa25cc6518471005a04444b9800f0a123b342b985c11d2623aa65dd0c310f219e42fa862320fa15746178cba9fef06cc4b98ca2997719e47fb8325197642c611886790bea06ac69e84711da9157643c86790ab941f643c86830b2a2aa2689c5890b0e1dba2a1c5010b82150a57bc5f508ee) (ReplayFast.packedGroup 6 0x2a0c1b54ab38bea2aca73bc4751079390e23a887a9c7b25bc113836e9c6704f40a380d29b07360c7f84df18ae637c42f24d838e221c5474f865f065a23fa6b2c2e31fd534861ad903892f711c44bd4d05850e0f0a664c02909462ae264bc91d12522a6446e4b2d8bea428a56ec1391f41163647e88eb065a1632559c6551b9a188a429cb9b2145168619689f70fbe38dc181865d192d163615083048abb059c2f4453984061132276c5fb08ee2b72236c6e301e22cb4711444d8caa1b94191444b8dc20b3a1cdc50710a5086604f800e8267018c29c40b3a04e360a042c08521a902c64ae85a112e21c92042c93f026611b4058855d0c760214059859512ba03dc46b88ab0de621b4422865d0e1a153410c891709f6340c84d8c2f1a4232ac08d811500f2101c4f284ed001e17041568f9484331bcc4368a27139e01a410c86d50dae359210cc6f310da273c4228ab30c12066c1ff8539004a16344bb40b380b211b409980850aba02c431d88d711561bcc43685950166248c51389cf0736426c48b8a0909d23c4c475829b181a181456d40b38896016423680850aba02c431d850101663e6c2388e3515de15dc22686dd20ed02ce2ae80b10c76112c23680590a0202cc1cd85c120ba15cc79b85e5089a086265ec2031c45167e2cf8f110e45095e12b818503991cc64488730973b303460d4b1d92b22392236c55d016218f431d808508da0bbc00c85950e7e05a42f38d050b8a384a236c46d127d1df62cf872088db11b41928133010a153458e895d12e21a9c3be4b1d8aba02c431d846d064a112c09980850a9a01641cd8f1121361df647e88d7122e3b4c475829b0de63204436886b00d6289c3ef89c316161cbc50a877c906711c4788446d889604cc0428ca502ca1c9c23684ed91fa235c76988eb064e0a6c3798c8110da01743ef84ed02411a9e03f8d0288db009c07490c10b663022225c595010907761bc832705362c72099c93f010a04cc1af8d78826702142ae80b10c7604cc6818083089504ce2ae8133016218f431d808508da1bc443589c30b2a112c35381dd03463b4c797872f0b6638bc82a857283bb390c2d98e2f200a38bc0148afb06ce0b3416981dd00ee043c00785750bfa192c0c646a78b2a00a457d8367004e0a9c0748b9d15e2430412c8eae88db11b4225c59512ba0164225872688db0ba403e81651759112e2ca8ded1a7a1c6c1cdc4df1c6904ce042855d016218ec31e85010b2a41ac2e0857307360db4099439ba192426c22582199996150a099c5010b823e442ca857320d602cc2388d3d15f61a044ae8e0701ce3bcc169412b835a00b2071c2b70c19024e7ac8093080e4012049cf591c223da41da40858aba24d41cd80b10aba24fc31d863d127a250432f812b0432024c37888d7128224f432f854d10da21ac4fb89c3149a1c443898d0f1cf21cac397857b064a042c47586930d2e1a541ba8bfb01c622ac042850d106e11ec12590bb055e3f92071c2ef02d2006406a80d3078640c41408eaf1c5d024e49f86f10aba02c431e839b0c7624fc4a0893d0cbe04ac10c892310da21ac4fb89c3149a1c44389872b0e5e042c34b869506ea11b445580852032411a042c923122e02146298133012625ac4a98c6901c511b617190c902d2006448b8cbd01a508662e0821911ae1bd44a0886d10d627dc4e187111cf21cac397857b11d61a4c7178375202d08662e0894108da1bc4436886b13ee270c388872b0e5e15ec1ba906b06da4192095c941127a0e6421e81cf0a9a04ac37889230b7a16ec32f886d10e621ac4fb885d13861c44389810b04321a5c3bd87bf10661a9c286858b00463322353c9230b7616f432f887310ba21ac4e1886d13ee1c4438982190d2e1dec40689cf122e021486884d51c7904ae09586f088db39dc236412b8a62250449e865f0a9a21b4439886b13ee21744e187d10e221c4c71982190d2e1ca409587851f8e235a10cc10b0d521a9c39682191bf2121c741412b85c6250449e865f10da27dc38983250e2215ec439885d1c6621d43c7886b0fa2270c42285010a6216cc2a686971f2e1e148358573024604d40958471007a11b448b90a91156361c05a86d70a2a1822854c28102d2006406a83c3071a3e827a9c1c71ea5414e012858d9072163273bc411213511b62c884fb1f2239dc84d846d20a5419634985010166411c80bcbfb1b72003a7e3c13515413e4e105818c873702c43a4855d127e18ec1cd8f930b2213ec8648d030a4e020c2298a8487370e6c2d98c09127d0e6e058855d127e0e6c7c9c93d126a250446b8f6b11f939961be821a873702c43a4855d127e18ec21e863d127a24d44a0891711fa2bcc2bd858707363e4c7e3439b8cbe245c378892310da21cc43584e9139e27dc42e89c3142239943898d1d0d4e1ab434b839b21a21cba7c9c985054e140423685731e8a03a47018f929fdb045408b82ce9f8f14042f385e3089a150c6f885729f231b845af900488db06b40d1900908da3fb27a2c59309be178a78ec67521c1133e1568320894b096418e446988d2133c2524e9d850a1a745db4ab98ae22ae42ba44cf8d5e133a712c1fb063533d62cd8e5099c305a478e4cdb97361a745ff4cd99e2a0e341e44513908a289c289882697830b8c0d681e8909f0adc4f140b19c4a02c2071c66b1566)) (q (ReplayFast.packedGroup 6 0x1cfc1b14b4d827237ca596c3dd1ba113d611a84f4962f19e4633499d8ce22cb202ac09500aa1cdc2ca8b4d12f71b7c38044498bea19e430e8cc90c3d0cbe1bc8b0b18823f2a158c91111ea10fc45140d196e6244202ac0d1065e1bac28080550bea25ec7c886e880ab0cbc28086eb0a8a034404a85410bea25ec374805505620604310861f089219f48048df086d70cc40d881f303de0a040e6432f812a0dac19785a185ce362a198c1ab1c010cbe1b580950a9a3a8c60f85a111e2247449488dd1162025c6a78c1d1a561f4c1978331139e2a643f6d0430916414a2d0c92311d6235c04a8c1f122e3a8c19983831a5622aa1b5c94111d623f404a80d1133a3acc2fa836b070624f446082a11cfe1fb43f585a113862c5a1b5c5f505d60dac77486e1142d3ace04a8da31a452aae176870a933b267406888eb11fa02545554e59831e2b92555cff50bea3a8c48b88d7146a3b4c3da88ab1556086c17a808f0f922b9415d818f00ba187c06781651a85267606880951b462672556c2f50e1526764ce89aa946b0de4556499d8dbe1b74338899d146a187430f8419106a25926d1c74109c61c0438585eb0bc61b7464b81652012267c342822b0da50dae2fa836a9a4717d4338861d0c3e3f5c0d981ab1da926762fa86710c3a187c7eb81af034a3b521b5c1b11dd2348c4ce86e70cfa0daa664cfd7184341446e686588b1b316c43e40d181a225020bdc7410e16332464b40d1812a05ec4fa88eb126a05ec29880d10a9a24f447e865f1c6e21f44e187dd1da624f485e858d070a28548754aab85422aaa60fc745183d05ee0bd874501a20254385837785ce0bc4826417b926a23ac48b80d1184224f447e89231216197c27483fd1ce238dc2c485871106211c40c8c5d0c12146c36b85f10be638dc43e87dd065a0ddc0bd83030086368a610c0d1012a308449e88fd0cbe38dc44487671cfe230417a80190e16326c5ba87069937176c64d845e96eb1b7c2b8857306da3dec00c8b750bc2117a610c0d1127a23f449188ab0cbe0cb438988830faa10fa556c32d05362ae221fc2a11559034604a87411842245c0688ea705ce0bc417989f51d463964474892111aa22a44848097066610fa72cc92311ae23044559083121503463a08095186e0342722c5eb0bc604646aac13b02d503464758c21122e23f44918377054213a46aa897f11560bb417a80d09aab0cb43e987d513ee209c2f790cd0e2533ee3ea821a99931d042718f670bc6032469f8c9b88ba0f6c8084c978e82138c2f585e3023240240b580391cb231b633b86d298431d0404a870a8f2732543c9830496371b6c10d4aab84361f545554ab980d229d6666821a810f0134087808693170bd4383481d852e1b644c582ce8f0723cc58d889e81cf0d7408e844a817331b43be8d3c812b021404a80b90e6e16545588721046a039c1b48779822e179a073cab10b2a29d44ee8993093a33ec55c40b9812a021439b859515621c8469e8497093a33ec6644095812a2c3c05c80950b22426c64b8cdd00b212847e4901c812b245c04a88d7017223ac04280e7126a1bee31787b481cf250447580b9127a021432f8e791106211c40c87b50c72242c4bd83fd18ba248c304819b09d239c4722851b0b12018c6aa40958172250448b88eb127a021415083830ef2430c3168c210df625ec49180e709d203dc55980fb115625fc3e987d90faa273c4fb8783112239146728095070a25aa3bcc8eb0172021440e86390ef225ec4914779922e24d404280b911d6250440e863912160ff449e865f054213a473887790af603ec2f885f3193623f4759817b1d5638dc34b813111061dfc40c87530086146a64dc0850c7202e43a28d5b0dbe28d47cb8eb8903b250449e89350cbe18fc460881d193623f264bc5912136114c2f289e502723efa11dc1930475324628085711ca6150263dc039207d2f6e64b88b09683128c3484b0fa186426a56ec5f917b5039e8618d4301ce2b7237dc62d0dba1b7c37086fd0df632ec80485710bc612ec24884e495ef0aa45a04ab385da01f40b28f7681cf02142fa862f0c5a007c86186df0dc21bf457b8cbb1922188c0d58ed508ea11c4559802d006e003c7f6807701ce384c054805a95bb17d43118c7b03562c3a559c69f15652a4e115822d05a528d6014802b08e2164c5418ab8903b1d141738d5b1e8a1b7437090d9134a0b3411282330456195432c83c5079a098423a90ee81732b744a080850c6602e44bd88eb11ae0ccc14d80850c4e24d4319890b122e0ff431a8923103a22ac7e380d191ae23ac47e8ed31526218a05cc0850c4e24d4319890b122e0ff44a08635118223ac00f874112f6248c1c180b905da3f1c52a86df146a15ec2b985e71ef6057c7d080d0946b2af451a90e6817323ac15089231156025c05c8ddc90d3020417688689f8f1d043198635003e0bcc0b480d30bd6384c0a3906e9f3705a40698e13028e0f1a0bec17d001d3e5600580a495bb13ec2c889e50d8a2b742944f698706238a4bdc6eb0a02288c2a08e5312f51df6346877c9dbf13844d2497b8ae23b7c2bc413380d604ca2b1c6e30ac625ec43d417b85420cb471b837702f53cde34781a90c451d5e0d9862284770e741cf823b024a1d5a779c48b21b93a0e26584c707d6003a541d0091d9a15c21b5c4771c5e) (ReplayFast.packedGroup 6 0x14242838f1917f62da42b78693064a415c32e871310fa270c86d446d928232c474182af01e232dc4c286e906ea15ec2369043064a43ac02e805b011e1c5444187d51542235a741c00f0bf611dc7178593084221ec1cd8e8308713a3e396888f13ee235c4aa88fc862317d418885972012350c86b90011fc63a3c23b8cb7001d0c464c28e2f062243b4074856f1a86415a876c3110dce3dfc71784190bea02342ba847509ca158c1ca8fad094a350c08b85e499f336c41cf45638bea3c641338d270646192c4ba43119c5e2614188408d81de023436e86df0dc215cc2c990091bee14e67f1820309ea0c82046c539007200dc34f859f01e62ac467c8fa50ac6164c2cb90091962080c0078e231d76380c0464fa581e603bc4c28fa50ae63b5c73f86e71e1a0c8267cc59f156203cc29c8941007200dc34f8cf90af6158c8048cb10406003c7118ebb00e60c9402e90ea99f304f401c8fa519f21792875c8d721c70a6451b50dd91061f2457288d6956303cc0778cb71e32003a079c037007203ca29cc039006e1a7c0778f7f1562056c09e8d430a7200b286cc2f517912ac601c80370d3e03bc2fa8f7f09ca17942cb90091a86080c7f1844c8b3f1cdc2ca8ab10b3e3c4424e85e2a1ab00a40138690a1a31bac28085410a8a10c42178cb10a02003c8188db9071a3aea866c8dd0532237456d88b0a19707340f8420d8e7208341a7423b966a36947e5823b060514fe31a90a2858f140415386e91962003c07890430b9a14fc01e805b058e1292747c5f91d1d12962528320a18715142a0809f085e0c461888e8f001d42fe36986c904aa0a3a85dc3e7217540ce819865696cb003c0528b64a177140481547838f0623ea658c2ad196141e628085410a8a394c83c4ab985322ae24e6c2ed139940de16e8c1d206d42a631c90a385ea2732842c62f05d63042841c29915ad41e66658578a0ef2bac85e4373846a0dca058c0b10b3d41c62fa8aef20ba15da56bcad70e5928de51b8714a0df39bc18d506588ea403679785769eff3dfc806505d81d2350a806cf2f2019412617988409eff19ec8704f1d854e17f4105903f1efe1a6c01e80ef06423c74701504381e21b8c23690330af140fe34e82091efd40ce2388e02932b1a445a08994a04f17d415381ab1f2540761769018a01b17d433d847120a240b4577900d08ce15e407890569dd318bc1758ee8a0330a9c7018e05059e06cc03e802ca02f19ec5784fdf8bea19e47ef8feb8c46016430f4fc98c4e2e727ccc0e906451df63be8f108b3f167c390498b8c72262a079c47701e53c2623b865a9d871cbc39583751d531a4c5fd4b1b85320df458d4e418bf63902429c4751d86214a73fc4771e113256316870a94f701542e285c314f60b9c3a285b3192a00f448b8923126a250449e84e90cbe411c448888f104a27dc563871311560c940b48d23879a094c1e34c9580aa17142e182e70e8a076e01e82850d3a3a741e689a513c22e1205cc8eb00aa170c2d988d703b602e447e894106f23aa4755872f0af6197444b8767192a24f42fa84ed205a11c466381b1196b39fc46040b98e6e02e264ac0550b86189c6918acf8e82138c38588951c1d076e46b88fd03b625042ca87371bd9076e48b893500aa248c27485c50b663aa4755857b0b0e162432e865f0cd61dbc49e81db09da003c01f874b159d30460d8833103df07cc0f7825103992e762fa8cb4959f23ac60890468e130bac384481d939e27dc4138acf103908567cc8b9d11d617bc2e185c50b66085453d8941066632547e4893d0f6a3fac389865d0cbe40b449a8fd70c5e18727f5d04910f93f2649189170b663f2264ac7451fd61ed45bdc2f116f51e4e0b48e12842b1b5c2e185b3056608542ca873715621c84192823516860da408b8e51122e41c43da88910f922a2c4558bcd1e9d085636b85c30b8a16cc2a68793007a23f44a082391da63aa4755872f0b0e162444789f70fbe325486587770f7a0852606ca6300792e767cc85c50b66245c49188eb09d230344479071173a29ec4a04b9d922e248c27488eb06662e747e4cfc920232aec4554b9d91d60ccc14d878110fa3034447893d1cf22e7438a8e4719c61cbc24786951829402e31a8aac9feb0bdc3854feb9f9218cc7f2c4e317763f4e00d8e0e9f93307c0b482f31f7e18d400f8e1294c71d0431984e314c53f1e54588a89f770a0c7dd4793853623d448e83271d520de47558cb9091e223c4fb87df0f253efe1798d8c98272b9415d819318253eee31a86ca9f33015449f4f9182be179a798c5971a8534ae035851895730cf455c433799ca0cda61dc73718752df614c8d2a841b08345be496d855a25b2765c5fb1d953c8e2758f30993f13d464f468b8e761a2c5a28f229d7703c475d4f77804e42fa670c5d719c13d9e7e38c1e9eb705047dd4f0d84163c3238fc8411eed083638f820c9d63192c7584bb78bb22eda753c7431d4d25b6105896c80670acc0194e9d8bb23a7279cc38d21093cde01590789daf052c7e94ecb8dc6402a759c2ad1f313a0614d8e809d4b1b9c7c84cdb804e336a049c4f901252f061438bc09c030a6c819479b85521e6a64fc235193d37ce36e8f729be314c47ad4dd18bf23b2a6c5c4fb1dad33262718ea497db17f45f64c678bf23cda620c59b21752dce1548f3886c7))) (q (q (ReplayFast.packedGroup 6 0x1afc6e1839504cd370e70182a701de2584190820320112666153874113320e5465b81870bc61b3c2c98597201234a6119909693331d046e180ef054e061c5098d2706461b3c1a9900913323eaa141c08d1d5e056c3a082831a521ae41ca8dc3827a17aa694c283011a3abc3a08395027a17ac13e808d1bde3abc0ad8283072a051c07786bf12c215ec8048941040619542f786e51d960c8402e8325173e438c4674b9f957225ec1fe871521c6220c75e88d092f7248447d897b11a92ae648388f3119a25ee2748b1a92c303bc4c28fab0ae639fc3718654850702347578563011a03441418961051e08bc1168223148925864b084dd0079258675787410d9e10767bb8b9a85073abc558415b84fa02340ad8283072a03cc78e841d1dae003c85790091c0632f2141c08d0e82056c15380d1030e0a0c2b1cab1173d0a0e5c2826682b7034404687411fea034400f808d1bde1d0438089410dbe056c1ba839501de057c0a38573019a15ec2cb9009011632f45cd8325045a1b2c3498e5a82b71b840ad8187851e088c116831a82b71b84558803d09ba2ecc2f1900909ea42aa068c08d0e8218d40c3808d1bde1d0431a8aad02b616cc2e185c5007a0a0c00e856306ea36747be82591f762e140f6865d04661c0401686e101d20c84192896111ea247446780d11a3d258655d8ab915ee23f44b088aa8ac718d46f787410ac61c020ddc2330375158e14186350dc2158c7dd8b851a521b84104832282b702343a08635155a00740ad8037050625ec17581f103e63df40e381ad196e003c80490ac92f702340ad8283006e1d0431a8aad003a370c6ce8f7d1f7607b4119900912f61e8a6e1c08d02b61d0431a8aad003a37bc6e187009bf70ebc85385729b870a0c31a86e10ac63eec5c28b871a5303a401683731c492e1e36f8df70ae5158e01b803b04b6382c191831b03da03a4849415b811a1d0431a815b030f0bac385415b811a1d0431a8aad003a37bc0ad8395007a13742b1859720120a245d9822904660dcc0f681870635056e046815b027a1d045c386771f012e1e046815b06ea03bc3a08635155a00745c386df0dc22a0c14482030d960c84349823103da06fc84188d6970f370c0464ab991ee234455c88a495ef0a6446b4abb9252247446e8b7d1161056e07787410c6a2ab46f78cb7014e05340ad8d290e0129ce12986d08ba71b84380427d811a09f42e285c3007a19c42fa8d688ac717a47fb816b0ae6045c5c3427d84fa02321d7c985040a07ec856800e84fb1d047e48671212229e420c84e10bc5079e1f08418811b1bbc04682150172235c53d86ef042a02e446b82e70e8a01542e285c314ca007457b90850bea079c13e83af04a63eb41e681671a850ebe2fa83c7078a059c12a824f1a86195213ec3970d3e29cc1e241e78bea26941ad84710cf63b52046c08d0b8617141d7874503ce174c2c99009007a09f466c41e7811a170c2e283af0e8a10e42d98563007a245c1c68f39124613a40f388ab158e208c4e788d714122aec1f6832504120e6c5b48b819c46003a0f3c745183e0bcc0b48e130c7e079c1e54a65983e0bcc0b48e130c5e007a3bec2f30f25158e1d787451efe3c542b182a717960b9c5b08f3903663cf4167802d022a0f322b1c3af011a158c7bf85c50b861b8486289ea8ac70ebc3a28f7f1e2a17d40468a01003e157c2b1856908ee15ae76486e88ac73dfc78a85f50b863874838902d011215ac6a181670241157e3a282f31f350ebe04685c50b8616cc1d7857b0ac216542af803d128241dc2b18325054e12922afc3af201202342cb855f0bb317d41018d430cb117566ac863f0e010ebe1d7808d0b8a170c2d980b1007a245c1048941217a248c2b1889109d20a9c4128ac711560bb42ea86dd0bb2380c5788e05046637ea2ecc2a7005611c486f865b0cba36745c0877c8bab02342d983af0162245c4a08563124613a485e8891104a2b1c45582ed054e1714720841d14aa17542ec87071c2618fc0f184551c0a0c9471a865d0ef9158e85e888f13ee235c47e893512ae24f2058c73701610ebe1d786e10dbe1b742ba808d0b8a16cc7bf90711fae15b42b183951f5a129432e83250efb42f444789f70e2625022bac7370efa1c921d7c08d0b8a0ebc5258cb120e20abc84a43af8a0e14242b58569001e266c6ce8f1886230bcc532408d811a167c18883af128215ec2c990091e2a32f42ba838f071a00f470f86e30bfa3a0a70fc3751fc6390c6d6c65d0d2642ca2bad009197a2da42b28e82875f245c0468745130a38bc00782ad1c3e0dd41c7838d007a11d42ba899b061a13042f48169075e021c45582cf124636b446b4e1f930a38bc00782ad13d633ac5b4849d1c3d415e14c8a8a862302343a28f7f06223c3423a8eb89e1b38bc4c2905720ba15d2188cf7f0bea165c8048d4304063f8c8008567211502362cf808d06223c3437086df0dba42942c99009040642d46ce83951fc614e4758887aa16b1b8436e824b1bee13d42b38658a14b26142b88f970f463a0c01e896d1bfa08c485a4f0d86221b8436f86dd011a167c78683951f5a19f48524f0d9efe32dc125826708da003c78c80e91a86424c663446d88ee38bc80484f520010c46046859f0622250423686e30dce141c284800f0416436c6ce83950cb63c342b784a4a1b7) (ReplayFast.packedGroup 6 0xc8402e865f064a438c46c41d181a20dd402c854d04b609f413b81d081e703440ed8295128217d41ba80f304c209647d6865b0cba19f46a18477201203a41d98325130a1c4c2d988830f461f247978fa31cb2235a079c5f5072a072c01c85c501de03cc34f82830cba19f48048a831e1a430476b86e70c960c940c68713031e437214ac54d01a20dd40ed8059037209f42fa829504c209647d6865b0cba19f46a18477201203a416d85730b6626641d9cec709490b6e01b803b1e5e06945b642958bea1534068837503b601640dc827d072a00e42e280ef01e61a7c141865d0cfa40245418fab1dae4304373864b034a0c940c681bf0e26220c3ea82db11ad0a0e2e28fe32012258213ec9291206237445882831cc20cec19c87d3139e1fb45ed41b980320bd4719839500760e6a068c0d100b2096c48b81d1064a248c27481b904120a542d98b691c4642f40078891111e259441289f70cba2b1c13e88b0852b0164068825b196e06e4104892303a20c945b4831b001e0a5c7178afd0af6197414a890311622f6c5828e3083a3248c48b88ab1f1a2df446b40d1837200dc01d81d100b202c41cd89411f1a0ebc2d980d0875f25047c690bd118624d432f898504ef23f419e88d681a3082465b80d116d20c6c00786e508ee38bc57e865b0af636b2068ccb7041203442c9900909ea42d42b2896504ed034665b8e2f1322003c06885fd17e22fea1cdc63900322ab417a8e0f0bc2384a141c90306fa2aea0dcc0590372096c046803d0b8611d465b839b001e2da478c8283199d0e6e23a85c300b2096c2fd8e2f08da15ec2c990090496400414b865d12820a5649188ab1f1a2ca438841b983a20164058839b039625047c68295011a00f42e18cb703720ab45b4820b0bfa03440c641b989b6170c00781b9085a17ec7178bb108da15ec8048693040608dc396865d14a50e6e31c8019155a0bd464d87071d5e2dd213bccb1001d096e39b85950e4a0d6478884df1509074602c862d03b6096c02c827703a109f613e895511a22b2444d427d964223da13bc20904ee3cbc13e82e1001d09f62fa8477081242dc798907084ef0ab46e88bfa84b702340e8803b0bea082412d825f04ee09f4170c2af147909de13b8b6884fb3f9c618425b841217d45aa82af04b509de15680d11d65096e10485f517f6196c61881e787ba003a0edc5950ae90746046803d0b8611d478685970bb240220adc621186220d473140d1906a3e64849408d8b8a2ac202cc6ef011a1d0402c821500aa02e446b85c30b8a0b9c0ed4059811a034402c82a717960d2417382cf02b607440438321177639ba0e8cc1f0abe18d400f415b8e820b9c0ad838f179626c453281b30dbe021c80485771fae3f220adc34912b60f1c0b4808680b30344046874102b60e3c1c6803d1d5e137434d841d00b213742e186d105160ecc80485e882b702340e8869d011a03440e8815b007610e41cd82850e822e143688f1519b2175c2ee8701075e41fa0adc2850e82189c0ad8a3904b63c542e9831a83a302340e88eaf0ac5074604680d103ce074202cc4dd0e823f7402c9009215a17a421b816708d200b20f3c9e113d61b943738eaf10a62ac401e41d18e823abc558803d09ba1074364415b8e82189c5dd815b09c23c540f386cb03a20a2c41a8e630369079e2708f150d0e1a14361900902ce03a46e5812083a3189c59c81e70c3d056e36886c905161a1480481670bd90346046815b0d3a02343a0827d01a207440ad827704a60964170903f1e3a27842fd8e0317010b865c286cb1c062bc471180271a5109de01d8439073609fc70184e104ed09fe1538a13063603a40788e6f1a4909de01d84390e821aba0e8c15b011a1a740ad80d1011a37bc13e87410d4209fc2d9844d06ea094c12e825912821afc397888f13ee108448b8239006e00ec817865512ca17bc36e800f0e0a388c17b8325015a2614397888f13ee1c5424788970ece22443ea8847157225ec4d385890cd623f41ce839f12d21e743e0815504ee049c0e882e0884300ec21c865d0e260c9471189e10842382a35fcdef128216cc00f87410da21b2c2eb865d1fea1c0437086bf1c462666192898596de1cba226c15b007610e4046827d0e820e6c22687008d7f2f440668b790116046c252444d8dc21b741048b54873708244f0839b211e113407889988d5f1b44364824f073719d45cd842101d23dd44cc427f82b602346f7827d0e821abc13f82591282370c7db86bf007610e401b902f07361954797800f0bde1b9407889851c4615ec1928917173e017402d808f11fa2cc446b4dc3883a3d3213fc6af02b600ec21c80d1011a09f465b827f1f6e266213fc7410bc640240fd827f0d9e098c27a8dc28d5f056c01d843901a2007c046827d0e821abc27084211bf6094c12e86cb173619dc70585970a121e8a705c03700760e6c33b800f037a17f47594dfb8d5e138401b8def0e8232dc0558dfb0b2e177404580cd1fe937ee1d78dfb01d200b413f86cb04c60dcc6e1cb77039126665fd839b001d1abe3a086d104fe3a4a141c0e906e5056e068827d011a1d04757815b05060a9c4cc86b90d5e0e5465b85e30b26165c701906f212d1abe35780590d7200e45588439027a3c744f0839b0bca380c0078cbd2011266604680d105063abc0ad899909c2)) (q (ReplayFast.packedGroup 6 0x2f040164a09a00a3bd23c9c15d01260dac3188fb301420bbc00c8bad00fa291c202903103463d4c01e85c71411057617787931cce020477b815d0a563844055849f14791e4e17780190f260dac31c808f05de00640ae8bad00fa29942118917127e2b2c4914a65828e291c5329031080a137c22c4a65828e291c0a48631001a2822530c4eb09d2247a504c4df08b229dc2f2436b85de00645048039014205741b58e6714c2003474c4a6185de28240ae8bad00fa028400c80391c1e07bc0d684df005928261778a0902d22eb2504c2ef00320204039807d017a29848188a0908b610bc0554a61801a068c1988a61007a02ac2188e96941340c420289a5005a0a1c5044a47934a34140164a3d85563592504d0cb007600dc14081f114660f0a4f0c9a51eba00b24d8c00b0155267614f8e8c93231c8424e85ec92f7130426685ea92c30b9c5fc495b8c5a3b9206ac08305da3bc406a493186be1ce439148f38e6e1c8c39088c38b5234f2437c33d04e6367c1ce4863867a0df4546821b1b322222429c37d19f638c23f6c11b14051e8e0948cb2824b06cc30f40f9824a03e465647978cca36023b2cd1d16651b4613981c3195a0e8a361cffb1a491afe3cb806c866f339468983368d5f21bc37a468780ba3f122f0c1b105d20b322ebc18f00ba36aa2e9c3fd13c5167e1508d608aeb09ac4b483290739159619489688ac739c4479456184e6231a2afc90d152a24da29cc299190111b614586ca88d30f2406283c4889b0bf41e141eb83d62352225c4f51dd910de3188f28885b250446b8d6d11d510860d58df483d740540f5441d8366312a0bbc93d02ee23aa0f6c01d03d90f9e2fc81a90c3d0ebe501802d0e4e08c430f417791fa05dc4a0439b9a721c921a7cf1506350b861538efd06a2089419042db867a438a14ac5f51da10a0e03a852a84ff13d41198a4684fb218c4754277969e310212dcfaf07390956575872a842b1c4438a865f1f11083646a81eb9242398445441e58192006a0edc2030cee19520e8c029178506e601d817b80720e520adc4a51d7504ce39c834e81a30a6446a40b988263c42046c7412015015602c86eb0b820154046874518ae434483c408d80b2170402a86eb0a0240ac04682a70dd20f9c15386e917ba410c007408d80b2170402a86eb0a021514815891711ae0234218842f011e1404658800f206236e415780f1013e3aec14c8375094a0b7419287d3144e02c682b88aa811b01642e080550a0240ac729857901e21bac64890091ff2167c658800f2176259432d865d0d2625047c68e8e80b31bbc02c808d042a02e446b874505ce325453d408d80b202c40468d8d1f7e18cc27182e71fca170c75383b101a10236058874500b22dec04682a717960d241738f391e7a32541e682cf1cde05a40438320811b02c43a28bb900b202341c7838d007a170c26d85e30bd60ec42bd900902d21c1436e81330cba3f8a099c13311ad03ce3a28b7b183e3f4a046c0b111ae245c046815b0b66170c01e820905c203cc05586e106360c8c1928b790622404449140f381621d1402c8b7b041a02340ad85c3007a08240bd865d05c216cc07988d7122e1c14179801b026615ec0dc86e50dce0ab400784770aee196c18782552112053c0e8842319c20fb4455892309d22b0c50441d191ae22ac491809700d213a429e89311b8906e64f58e4109be12846a4417b85c233ac4b2800e82b70164058874516f6083446b8cb71e8a3c544f58b690dc2003c3828e2f15fa0bcc2bd865d0267245c4a0892311561d9438840f38e8a2dec60f870100361b7c37089eb0b26137c7cb8e0e81a31d1431687010dc21b745bd8f451e2a2e1c0ad831b01d2102441a802d2172331a058c05901621d04319870b01a22b3c55585c3192d034602c80b10c661d0427180f301a205ec2e28d9d14e60e52068c6331b46171406840f380b202c431987410e021c2c271808d01a205ec2e18e0f01e63fd40648d2f0b2615846fb40f38c66079401e869d0da103464ce8671181902c606880f3016206e409981d11c061a440138cbd1a5107462c984711f5638746ce83951336096400785fb0cb504ce15381330bfa17ec00780f12086170c2e2803d1b3a096481984a4837317d47bf81330cfa402457882090c963eac1ca41339f5a3f8c0dc90df072a40242848e7f1f5503ce07980d103a209fc19283551c060d442c9894108e238740ed865d1f1a04cc38985b310fa42b44e1800f1d521cb20edc4711c3a4384276800e83a303447bf826681e7034415380590c72285c17586dd0dbe1c2c774873701e60a9c0dc81d104c2094c12e825903d6196c0d684710d2107461ca80390b8a03bc34f8fa50a722a0a0dccfad1fc60e5480485c50f4503ce0688059142e1b74175891701e61b7c133808d0056164c23887a31f2e40b42bb85b307361974043844b064a04ce7c6898481e718e4175870b0e6e24a42748a170dbe099c046802b0b261e8c7cb85b3073642f45b888b081a3016406881d1037203cc05889171282248c27483af0266076c46b88fd12aa0cf444187c915ca24d40cc88c083b719747d685ef12f623f432f8b1b11b104ce2d98395007203bc0a3869f1f4a15ec804820303b61c4446b88fd11060a6419e88190f92220415c8abd026624d20edc65d0caa17bc3728ecb12f6) (q (ReplayFast.packedGroup 6 0x308441a8b2d098e19526e8c20b0bea18745b68b2d199d1ade0888f18855f17d46588a4b18620abc207800e827f1ae435b85ed027e178a657cecd195d0cee6e082bd1b8e0afc14f833b1a8d0d861b087109b931fbc4418c011c922f0a467c0971979229e46988cb11a2233c2da857f0f8d1ac64538d1f11f10fd63a783f512d11a6e339869b12811a7615383208d371a7434d803d0d2619741ba90b3027a052c2bd86b097b739cc4474b6d8dc60b1e32a84c70cb105ee0bd8b6d0dd60a9c01d8209094a0c6c1308ccb17b60b4c16782c71b8b1b8c281850117ff195432d849708f10b1e01d82a719621ba42a381b71b3e17ec163802b08f22ffa5edc2a7094a332c01b804d021e021c5ed85c1134505ee5b686eb054e0c1c737820b05a6252437485fb001e40c4026831d02f600f40a5854496db1bac1538bcb06920b9c73782cf063635b4190838d007a01340878087199603d427c8b6d0a8d29ae1768a6a93ab0bcc4ea48c39bda230c64b4c758e6e250215bc2b70a390c1e190831b02860e52108cdb90a5231d4811413380aa245c49688210af604cc7bc4131870a285418283030262084418389529b870cf447e49e79c723882283c50713cd133e10584ce8abb1d1c2ae443789fe13f400786e3082a10da6dcced91e7d282e30f861d0366282a6d6c0831b57169c2944da38cbe38826cfc233036d36663738dda93df1d144f74d818dc20b326b6c38f063535461c7803c97f324cc2da892894eb0b8c5fc89a514e9352637385269a6724a447289250ea2247a694c5b509e22dc65b88bde9a4b15fc57f4d1d8cea13843644d139e2a0e3c1e44cfb8542239256acad51b6d33ae4e187d117be14cc60e49ed93da30725dcc019177133860408b7c997b36dc4d98dba996f01f41b74c1185d200643188c10816716740594cb38e56093439743078f6e1d3c06d830697c717240524887872e280c2d583590e49210636f8aab1c2202045f18ed88bb718b4420841512b6316444a845f0bb631dc29786e3110d275e2fa86790f9b1c8430e849f1a750a2661787cd051223f23e6c737192e0c9482b87cd13ae143402a890b07fa01a428d84eb12590a2639b8c97064a282414c8a8b0f8a270c056850d056630bc02a88eb19663944339863309c62d147fa82890da532ce39b87b50c721c043758379125a32b66db8922992f1c9462fc5ab17313116250852698830ff445046c38e6e1b0a61ec6eb0a061512614c61b0a5d2f4629385290942381a361c3550e4a2f44361859b00a92f461aa872517a20a9c0048b99181b009c08e8ad28d870d54391872509462f441538dc904522d1c01686c3023a05fc5694bdb854e03d4252839514252f56719839497a30d544da4bc38f2e25a25e0c9cf18be209a149c22f05252826504839696a31564241871084270c245a8821303ed2ef64fd857b13592ee6271863708b92ec614c8ada941325c45044b9f9b7616d461448538532214a5c3c37d05320a02420c95b10812e163198d32970301fc0b280cc96ff137c5ea4b7d8b4a14a25bcc5a518ed2dde013820319e52dd636e8b6f8cfa3b025b6c4c9086241e256cc52b093e2cda4b3c11f0b6120b6139819906fa294414c8ad9112228c40e088470f921b6c19c833b105a0af42f8896696bf1bac52a46118dd6307c0b48f670efa00e4308484d9c1e00e45fe87898bc617ac08c816a8cdb1d145bd440389ea047c2fd8623093e0f74846802c86d713f4207852d09ea188a15ac9f7139e13ac6d487110a2e0884083848d0ede1d6c01287890ff62134336840300da0ad41b588268807000c02284028cdb273c2758517091a0ff43364b5b8006010c79189a9096312c42324b4f89422772594c14901a52c8668d8d5096370614153839516ee0c8c1a980f48acb0cac2b24b0596fe38c257ec7d50f152bc6190831b02863672563c37506363b4a530cac714c22442575cda70a362b3e48783fd12752b2e1be88f8958f29845ad4ac3920615fc47a4717865a1c5a55dca73148600e476d48819d0241644404ab99a4e3a6c18e4ab18b86136c2f1439b8b4a0e6a541ca5106fa3f0a53dc7eb13861fbc3ea8be1187a40da523c4f90a8e15040a48a4694cb299476d4a6d809629b45394a75a07200b2539c4f90dd631144d14a6d89f2291c532c0390292290c7954a479db60294294800b0b5a106a025c4f90dd614ac7ab804b0016268c8368546850713fc1414a3d8cc2395a504c7250d022d123c9c18f057d1d0e0cc865f1a3513663a18a1c88b31b9c281817d05991146228801e87c3171c79a43978e461c841ab8b4486d71d2c3364281867a29d20aec747079902f637286e707d5027e04f801914d9027e05e815d0142027c1b58639010a116407a82ef003213641cb828104ba07a45e081a3005a003c202846f085e0f841f54397807a0e5c2188349054e0c84101820b005a003c2028bbc89b3028404f82ef0a06003c0d18f5319da0e5a22cc2ef00fa058c5d643e182ba140c21780a100321b7437283e116be116425f8a331782137c5b340bd82ba028404f82ef00321e4c26c842f08b2137c17780bd175a058c4f040bd85de01f405e8a4689b3401400781a31ea600f4218845909b22694166479382ba028404f82ef00321e4c05e8163141200f44f08405001e068c7a94a09807628240068405039a) (ReplayFast.packedGroup 6 0x119e7f78f2f08ea15e408980f1005a119c007450589d2284222cc3250f25094e0b485e484a31b54388850f0c1106161298f3c82fb1b8c3738503129205f421a8549014200f43398bf1034606ac31f417d92920bb40be86e7030a08040bf820b05a232dc16641858dce1b8c128818d034618fa0bec03b007214144a485030dce01540be8185163611647da8dff16d90aae00f82838dd60bcc0b4877d1652184206ac08105da007c06a8aed14d604ec141894f015621a415584171a822964168494f89f2253c5af428394d60bb4576813b05063d640554a3199ba22346ea8652941b0d2441f8f391e7a0f324fec037060d268614c89a092e32fbc1ab8971168e1c8234cc08f1b7500be01780310d3127761be8c8c9343066444e484385320664421494f85da38442ef8aec913b086c19e8baa834306840f947439f1a370c4c24735929e183a344c37d119516a608d823105960da213bc73704ee015229fc737110d097612e81ca84a31b9c371818d0c2e2db20f0c1bd015a13e4280850312921bac29882510a7e35640f0893511ae24b448b893d0e8a1cdc63a88fd1ef20cf483b895706fa2e1c14c8e5b0b6e16e4441806315f909461288689013a24f439b809d11ae16a43da8a09116916a647e88d70e6e027439a88870b511cd614c837d0f6a1cd41928c968e6b09cc5188a091d411a2612888d7118213e4280891711fa25047bc83c18532218a1d8c29906fa28c21b1c957067a1d0c4414251837a081e3a28c5683c318bc12841bd8a02140c37581e113ea1d1438282f1040e02743138363086a0ec42e4803d078206f4015847919b50f0601e89490dce1b8c5f88672876302743a289f509f2140428285491cba04ec36285eb09c21b1c4b38a6e86c713e428085050072171c26e80a50a9217ac2f184cb0782059c2d884a30d9d081e0f086eb0e8a1c1417889f5040e0d8c31f420783c21d141d886eb0e0a0bc410389f4876300e40b085c91dc5081e31f850109f2141428186e70dc6029410385491ca610d425e83b10bd6178c1dc8167169a29e42d8831d0946308431142078c7e140427c850512921b9c27386e30b66171c01e82070ce61a4c5f8892d1fa23f6c2bf86890c2e15542308c208d13204c60d45a98f6a23aa1b8c3710772259c7a74207840a0e341918eef0635078637581e116221c1c17b84f90a062524128868883c31cd42e385c9007a252437386e30dd616a431781c70d121cdc38281e1040e06322d4c6eb0b5221263a0868e8b531cd42e385c90c7e16a427c850109ce21242808505129219cc7a58f191dde2da239ac4f90a021414281894909ce1bac39a82f70e0a1d0439b8849113a152472984350996266a44ec0a51996051c78c4735913a1414281862f0c6a1a2439b87350a922e4c05246899156235c27c89170a02139c344489d89f21404281894909ce1bac588870705ee094448b88d711561a2634488fd06fa22743c6c9490dce1b8c396820b0d2637140dc8b548d13245c45588d700d21a244a08dc30f1a438a44ec0691122268440c8dc315d624ca424cfd11fb61a243f0878d1f7a220c40c8a9711ad1f8644d87b511391e362bf88d3146a239a39ac435097a00e43c4468f8e02364c382468991ea227c4658cf711f119ce4a482071b8916a62d4868f14061a3404e8737168a1c9408b8f510bcd16a637184f90a061cdc7fe87230b522d141188cc6876f140c006800b0dd610bc2a0854702922d92128c5f91ebd07b60708ba5063a051c2a441df813a30ec382409d813a245c4fe809d122e077c33984f90f19077e04e81ed122e19cc12886330c6a007c0ef88690d9a0eda339c7350ce6027434489168ce7027412881ed0c66077c48b8a6d0d9a19ca04ecc2f01391f2e49a87cb121502760f6863312161a2c04e47cb91ae230442488aa813b09441db892d013a036e2da8922813b077c0f6863504a224b41db873511ae24d447e88c11f1a0a641fe8def033216e4475849b04fa0c9c3f087c50f960c143e885f101b602723e6c92d09d6245a3c6c1ed03be1cd43758b5f0e0a0edc2d989a313a20304294852b0b5a342a3aac5410a8e291c0a48edb0a551c0e278892c8ce730bc1dbc1df126a07b431a88d711fa23046f78a0d11d502761be86eb0a623c1455087050eaa0bdc3c6809c84a31cd467a8054845b36dc46841ed8ce61cd439085a9076e1bac54087350e421c8c08f81df005a34f44ee8f11044e08c41168ed30da61b2c5d986930b2a138c12881ed0936224439986cd924616d44964683949e24aa24dc7c904f907b604681ec84a309440e6800d16190ede39a870083bf1cd431386830d9a1f3436e87030e421c8c08f822d076e00b424f849b1672077c85f47cd8d06189c39a87cc8d9b1a0c31387350da61b343138a818e6a363a366ca811a75094612f82510d950466771802902323ae20aec16902b90ef636683bd0d9124c60b485ec8e73310445141e78552079a1d0c14f0741100e39c835f180e24c45cc8681080537b66f68c9709ea23ca556c73715591fd63fa855480ef01dc00741258d1e04926fac6dd0dc23ba2612c6eb129239320f3c2a70556079c76a4bc78bea19c46124709878e0f3412982908807047417380e70e122f1a1d9c5f50cf226d4390811f005a08c42018cc683130ecc252818920e5376e2fa861d0c3e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3d2004c00901e9029600480a4815700240554621917a15fc45c4569958623e2284cd4316d9121626d843108ad113e275857d07f22c1a21bc4eb0afa121458343b180fe169c52d437180b619e432e80b302320a541b889410c5e0ec460f844e8763245c46b88ab00d2279c4964371823218bc0e780b31a8619e432e85ff13ea0dc4373894902da250446b83b1041615a447e8bdb0f190ec646b8ea31da63ea447e87131116220c43e88890f92270c3b38da5073e0e740cf87a51bcd0dc633c894101660464375862f21460dc41db83e51d4627d432e83b087cb3b2452543b19da63ea443f4371823218bc14a867913ea428c37580b30cf619742fa83710c42063c1f288d70762292a1f2c8dd123a431c866829919850ec614b888b11f90dc6375841900160f6c8158be30a8d0a5608c862f0166350c14a83712146012c53985a714ca2cda1b8c3b10cfa350c6da83b102320a54059805b0cfa350c33d86790ce219743be85a7042214a45e8805d0236133c4a08ea3110214241b884f111a10ec608c86df17920bc486c84f909ce02cc02d86790cba25041b8c37111a223dc1be864a86e30dc42da86b111a50dc685e8891104a416a14ac62f086e0a52086c117021a133a0b1c05d1b4d046632e805b0cf21adc08c8163128218b43a289f50e02256c49689231b6e223c4fb8e21122d058e35b867900b602cc33e8d430cf619c432e89410efa059c3a288d70f6a24b448b88eb1c423c54441870910320bcc6d788aa823304640b1879307ca0dd435b80b300b6350c33c86710e8a27d40b387e10cfa19ec33885f51e2a2da41e48c31052235f41278fd70cb504663c983e506ea1adc059805b0cfa350c33d86790ce2197408c8f1502ce4224148824f0e8a375c3bc411986ea1d141b8816721120a4401d84e5023217b42d9857b076225021b8c74512ce045c43483cb06e217b425f85e690d30a4401d8f4e82c71e4c00f83750d6e350c0b182f30e8a0f1c08d8c508f271adc3168c1f0c5a0f941ba86b70166016c33c86710f261bac43487e19ed2353c7ff87e11f9e2324473857f104121a63708d430cf617d478a8b69063a30c40728fe68f2718b44f943e58d6e1e4c316895b082a0a5482484f900360f923c9c6b71a8619ec338877d8e8a169c3bcc1671a0d1ade33c865d00b602cc3088f8d128223f446b864b9a3e0cf404789850c2f16cc4d186cc8c23250447e88d70532230413388628ad30dd435b8ac68ac3230447e8d4d11d5143e2628b2c8a13234c74088e6814f2624053442d8af614ba108c5a7042106362fa81ab204e2fec7d181ca831306ac0c6415b94fe2f5c00740b382b617d4059867b1c06016c6a186790cba0624612842d089d141e2da846786fa23da227c94111fa245c7bc86cd0f8d10b604185a718523bf20c4c2a70bea082c0d58b691f460c1a0adc5f501660a9c774867b1c06350c33882e717963fb40c440b39a8619ec059808302b6258417389a50dce0b5430d85a70a590ec6529904682b702cc02d8d430cf23b4c041865d0b4e14bc59b8dad1282186c78b83250d9a2612059c0b30cf2016c338865d085a0ec4317815a876311341d88706889b0bac5e4442d8cf6269417380b30cfa350c33889ef0c5e185c16a81150e8a1c221d8c2e702b725040ad82679ef2245a0adc711111223f43b3893d196a23aa059c6e100b6350c33d86790ce219740ad8dff0dc23fb46fa80b3134a06263a28185879a06141e340b38dd602ca0adc6eb0cf2016c32e82e70167250447586cd1d5623f202dc089127e02cc33c805b0cba10b208fd009195d02ce33e805b02b602cc27d811f011217d40c4800f0dda2b720c4c6ed14fd056e08f8917124619c433c8d4301ee016c044893d127e1bd4436886b138627dc2748a1111d625041c2879719ca25ac60a8b48823f19f48048d430a0241ac2e0811f0ae611dc82a411f811219f4804805b1a8619ec33c86710bea140483585c11f2e3b343258573007a381c088810d0bce1d2408f86e102b6062413381ab2099099e0c68fd504ba3ccc2264189834a41120adc5e70e922d9c2f284e5209a0bbc5d6411f8a0217042b98add0a8a332c64885410bca113c7ad82ef209902ce27d8477081e02ca073c4e9145d022633e900901120024284821100a902266a180e7011201540418d0281cf19f433d8e071a060152044c08909f60152044c67d2012350c2b985b30b8201543538d031a86045402e867d20123e5c02d867b0cf219c432e808918ee13942f6874500f2237475688ca80f3411c14c8ed3112222043ea900280b719f46a180e901ce016c02a84fb0b3a1a9c681821100f2377c267405b823e17142e18d4301d219f4804803d04ce11dc76482090bea191c5aa8a330cf6062478a83251f0615a42e080e70cf219c42d9815b128a23744a3890308ce016c0078eb3031e06942b083b088cf24a40478acd1a062472133d00d1e323d2c4cd415b8cba11dc3258ec906460c841ba8998823f350c074815b099e047c33c86710cfa2a1c02a867b1e2a1d243bc415b9a8603a42838ec90cfa3fbc233800f09ea0474284815a81cf350c074867d0cf6380c28784cf0c96039c2bc85071e59039e6a180e90cf6380c26782a7094a2e9401e8f2f140e099c8328a4b01ce0b9c376450f8bea405c86f42678bea36cc33d81b904cd) (ReplayFast.packedGroup 6 0x3d224d0c4e30e8218cc426c01b186e2132369c4e30e82298c0c386d29323244448f88bb0afe218a4c4c745140125464838929122225444904987801e0b3a4bac4f9166e2a5c29548b7902a29346dd47e9964e36ea1cdc7370e0a16941cd8bef1322077a3ddc4f10532386239ac8fd1f1a268238fc7371411140e28186eb2056151c2e48f948d6f1adc25285730aee131401e46b781de261a1b5c2e514cd0b4616881b3190a14ac167840f20090b46168836b05a9177e34a85b714490dae372836b200912f65a38365097916be2fc8988897b16bc5a38a03036612f416986e5200a14262078622897b2d1c0d985af140614943118c6713110dbe3dd82be852700ac3468e94840f29340bec0971b75030e27c800b018605f410385d10b46169c4d18f2b116e342429542078186002c6688b37040e0f6c20d80291d0e40c4539420780162cdc27c86eb2056151c2e48eda83d30d8c460417d89f2002c375817d2056151c2e481311db629b20becc3702fa13e4686417d80162aec061800b0095030e37580c3186e1c14175863e826313e4375902b0a8e172476d8f95083614aa061c4f900161bac061902b0a8e17242e88edb166d030e39b86eb1ab6002c06189cb026215ec2d1817d031b380c0bd417d89f21bac4758ed312820a8447e8f2718c904c66688abb166d030e27c800b01863d5429585272136168c76784f91b5a3b6437f86eb1ab6007476e8039006e18fc21a81ad001a07340f4869f05261fa432b40c389f2002c68583db0b46126480280c30b8e38ac7e040c389f236b43758d5b134635542f2400b8dd6002c52a82ed139a030c27c8e111eb202042ef85d10b461c7c6858f2a8187002c3758a550e6e0bb4103893d02624364559801f00aa05f4475894106e217d40c680c306de06ac0d98219005a11bc25e869311fa195c460832d03ea418225ec94121e2223c4fb8b1a86df081c00586eb14aa1cdc0988ab300aa05f4769894106e20dbc17685f5031a0b3431190051fae252c1ed90512056171c34f436f864a0dbc0d98c4b044e3f5c32b869304ce396a0c6c6e70a0625240d582cd1f6a331a0bec6eb21b20a9c37585f5149625240d5820b031a2fc4284869e826304c400586eb14aa1cdc103891711fa242c63a893500aa2734375893d07fa197c13387c7130216cc2f7817d1c9904c647586eb0016295439b82a1122e0154103893d11fa242c1bc8c75065a12f449a892d1636099c1fe865f0be617c443e90770e6a270c3ee8130897b24d41338eb480171bac00584bd0e6e175225ec9410016081c46b81e1127a1bac47e84bd0c23197c49a44bd85320df4660895480171bac86c800b0dd62c444fa81e1209a12f42e08c910b22015225ec2af0c21002e37590d9003e078400587370e8a1bfc061808f03c212f446b86eb11fa25048268b310af638541f244bd9282235c02a88fd06fa099c59540c394ba1512005c6eb21b2007c0f0870518ae030c51185450a8e37cc2e38e53148610d400684bd001605940628c8f0d6e25d4800904c8d6f280c308400b819a17b408e800b1db2413435b9000897b139424e802b12e9030e375870503c2030c5a785b31dc617ac25e902a969f235c62b808f05322d3685e88910faa3e3416e4b498b0a1dca59cc02d1db2178c24c852696533e5421a4aaf8cbe38da44cc32d110622243ea8767127a0e741398aaf11312c6e49689170f6623f2586c08d12792646788852f018a26423d9c57f0f652bf63da88ca90af215c6e942b58afe0ad256ec3410b0a27ea54bc49f1c350e061c08cf8950f1d1c14684e31d7d2a062c28b9094ff212c76c4a798b8e172401e4a6d8b462cda535c28b1db114de2de8536828329ac0a0800894d7014c0a080f482672504375892311ae19741b88a6b0d9a1d0c3a28a6d0d222d04250849d14de04cc49888aa94df1b7c2934a6d8dd61b3449186e1004e08d411490b9064235b41ba8f7b01ea0024397804d11220c443ea8e61115529ae1b889410dc21b7c02a909b1a061644250805d1f2e1a445c38235045223f41258d6d2189296e3b78a3d0336183a52cc49f0835294e1fe86d513822a540cc819b032630fc3b5876f091e122428f844700d20052527cdb102ad27e637889f91c8d291e14c8d86946b0a641a28b8b13f528ce2dc83810e5d28be3028d6291871cdc4614a0f8c3e282c0d981ab0311281e5ee800e93df16ec50749e78232376a4e8c627135526664ad8c58931317dc00742ab97763efc1558c0a930b13ec681909b0b2231ca4b0c73703bd253e39b85a50dbe149c3928b4f0e4123763a0870a8a27064c2898cfc9193046c4ae488ba00a0b4a331c663032e3172018c4eb0aae15545ad80dd00621192440c1af168921fe5f981ab00f521a62c48067151d1f8637a886d13ee161c86988168673198c19c819b1a311e4e1c08b488f1b1a5c1bf872c856b273c15a8da68efb0a7c03182bc8a271b5436c85128ef31ebc0e243f598d2182c304819307e91ac66a18a0a8c9714a470a807489ff139425e85c713a1084603d86e8831301ec108408b8552062203dc4fd0115003e03d800e81cb039400740eb81d6003a038c071001d01d603a800e80e701cc00740f181e2003a027c04f001d0146028800e811713fc007404d809a003a02bc057001d00fe01f800e8017002c04540f58016)) (q (ReplayFast.packedGroup 6 0x87c1998715091e012451388711942090a07fc75f13ee39e410f83330e2a123c4c88b4881b3014c2a54049944e0ccc59a80490fbe27dc19986a119c61c5473c848f0b0a1ddc3de82450aa61ea414d88270066036206fc5f51fd501264fb86a11cf2197c67183330e2a1f7c3af8033009203fc700824502e236843dc404993ee39e432f83330e2a123c67187df05361d6c3bb89830f321ea43de8827033e0914024817101bd26464fb83330e2a161473c848f0fbe0a6c4c889be848b0ccc14d83051c02091463e49bf9306209a4d0c9190cbe24524ccc9150afe24aa4c8c55309e605c47004983843e3d1c06c442d8c4e274436e86df1b56267a06cc60301b10f562168a8c87a70f4c1ea4967850a1d1c0b4815d079613d47a649038056009c2d848f992d2120c2468d850a3923ce2038e5f0a55226666c803c912b1494168488581de260a42fc38d20a211c44f5484d87a21192419c6f1137e1ab23e6c5f500b63faa152c5f3054a1e02398c75b0ee61e643a983d11b09040e2c880ef204902ee08181070175163600685fd019108c61188d1088fb3cbc078857710661ada201c58d1b0504ce47b81331dfd0e5e39585070e59079e34188a915922482097c11900aa079c49e891712821f347bc892d126a197c097847e83cf24f408c8917072e23f402a843d12823de4460892d126a16e42db865f08fe220c442887d103221743f98ac116661a5c3bd8953101a13541ff847d1e461f340f34397823237a43a2805508060e5c48b88eb0d9a24f44a08bdf111e27dc24dc93508ff197c7bc871086631c44097c36110fa1fcc2ab865f0e2221f44e1888310321cac3978cb30d2a04bc4a9880903ce11fc1fb846483cf260428e804318d1046602a80b30e6217d431682e70662046430f861d0366104c20481e7134a126c01647318c5a1cc2059c0b310991cc61b885f50e61215e45688ff087e2492283c507159507d65d48910816717d408c862d0c3e18740d981ab10be104c0168409037202cc70180e5142502ce42b80b30bea0464316861d10be006c0fa86550996130422e485f80aa2cb481641f591d607d44a088fd127a0cb483088c090af18b42fa884d0232015430f861d0826102480e80c91842373401d8b2c909b17d4316811900aa1cc630f861d106a104c20480c8816718b439b8cf101651c5e2fa8b170cf2308430e8b2d0826102401d8dcd01911b4e27e85290a4e01fc4ae8f0e8c430204168453d818229ca24dc077202510ee36f8b75031236e220fc1611a250e5e51486e105ce2f2c79c8349141a39bc809869d1ada05a40438de1007a164455842c98286002212ac2a702b6082c4b784ce8193195432c84c708f102ce06380b301920e5c479904c826716d447c40c98e021b8436f86dd0166032426d84df0e16031c09980552136340c203805d11fa250412a827f970e235a12acdad0592003c016822998aa07a65f8869e8267031c49e87010dd61b7405980c909b61c2c0998693128223f47068653125a3e3449188c1165a36dc22d8d9b112a235a099c0c909a204cc47c88bd159609cc42f41338e021bac06484d103d2240c463892904e604ca0f4c7010dd61b7c36e80b30192136c26f870b03d2235c17688950452248c2da8dd31122209417688ab1592245a114cdad124622ac01685b51ba613c404b8891169a2094150853d11d6108c22d8223965a40020f4c7010dd6088c4cc892311fa374c6cd81e9117d088e1148dd311fa0cf46cd8222845323dc14c8990844722ec31085b504a904ce42b86aa8167031c0598aab0e02088c099904c84471c7c82640b38192137c06380b30e023fd436e86e10dd63e2c08c81e58cba1a444918027046608a411a82d3158e079418d8af1060e0c847d1883d006e013475880f483cb23ac4a088fd113238da059c01b0192136c26f80c70e023fd436e86e10dd602cc22d843b07c6046400684f50af619746068d9f005a0b4c1148ca7158e1694491883d15e223ac4a088fd11321c5a059c6e109ea137c0f280b3192e107c13f8b4083cb13d40068409080e30346cf8ca705a5032642680c7127a2aac06481e50af6088c4a0837111ae23f40f4837d10de22fa0f2c1e50e15088e385849b03cb178c2f681e50445126e06484f518bd032638580c90bd6079422e8701030e130c26586d281931c2c111801b112a03242f680c709360e5c826449b893613144bd87010da71b74329449b928215ec2d987010dba1b8485e888f13ee3ef438a83251bfa2e9401e422397fa061e38086eb1c1d031e319874109c6126c063802b094242fa063c49b018e268431987410e16138c0c38d2f0bc603240af816517fa2e1401e83db14c61a1420f41878936031c319874113422aac271809d1676287402a86dd0dc2259c2d8802702ca42fc2f58671083e088c0068be900762ed40dc8186844716cc2e78037174a3d243498222893733243a084e30c661c2c4d08d3f019217ac26485b30bda031c5558b3b143a01545f28e290dc2173c0068037029605146188f490d26088c36986751bed088e769849b0e61031e4d086330e821c2c2718a1d0dbe088c29580c71a7d088e3a08a1d0dbe1b743198c3713421c2c27184070822272c5c280c70192340c79d85eb04461ad601d80370b9d088e7a4897b08f231b435a82230cb1272e698803b0996) (ReplayFast.packedGroup 6 0x17aa0ebc3491ad9061666784950b19060e76c8b3681270a8447740858cb613145ff401185ca004410981690126027c37781d70b8202141b58ea5134a08140c18543059e0b3405f818508b6326c1b6906a83af0b940088213049e05a4049809f0dde075c1a482a7041e094c48185d1040a25dc31e8b410de621ac4e18dfd05220f0c1ba838f0e5a00f4349848506da194a129c01103ae0d24153816904ca137c2f286f310d6270c1294265849e0044172821303ae024c80c89170de621b44fb8941093624f2129c5b30b92171c397803d04121d32109c16911f23792107c24f02d2024c04f82e513322022102cea50661075e0088531015a075a0fac1410a8d060e0088531015a10bc80281d7110a060a0ebc6f310da21ac4e187d111d60a844ac8bdf0706062c6c384b9000300043c5418b8fbe0a844ac8bdf070630746b58d8709721e2c01a80470f7a084a0c1c2a7069210bc218803d071a12945b1820501e103f60c180730bee06da02bc803084d004604f81690022093c107802b09be062c3a380fd04a616cc35a829103ae20fc02b41d785ca1bd443581d713860d2456883c281fb062c3a3824f041e11ec008816905ca0acc2bd85a30dea075c18086f510d6270c436881313ee0e644a08a6113f61c4413281f512263bec07e855684cb27ec391891f124a3bec5d780fd0ab226a20c5c24f041e137c015801102d2027c17289310b46062c38486f50692075a0c5c2e50022093c10784df04ca28044988495094605a47b885eb0056062c1de845712f638a45f282d5801a3b520c5c26505ca259c127820f09be24c40b485eb092a128c015818b17421aec0a583ca84cb0b944b3824f041e137c0b485eb1262128c2d1802b0022027c3778349078e0e3c01e84cd0d921bb4314834905ca33b40db850b179d093e39f835e841f26941da801102d2027c172843d041e138c6f28a0112060a9c5b3420f85ca1bd443689f703ae40641078911123e24944948da31241083e37a886b138621cc42e886d13ee273c5308b4b122e141410788bd126624bc49587e1219e2ebc32f877b101a1dbc26a8ce6841f270c5a58a4d0b6a36ec16b808f1276058c06741d790d6270c43689f7139e34cc0eb808f019e01741078f691b6e244a107c7d11386141410788e71b4e23c2107cb4b05422f7c6b585b517f21dec19b892e83af29343e88c1d1b76239a008c16900220dac4d28d7920fa432404f843d0dea21ac4e187d1041e075c5a58cfb1b0d083e0b48011041e10f404f90c906d641f44d28d79049e00f426d85e50af61bd443689f7139e0b9480c82d500ba09944948ab512390b5615382d5019e39bc7bd832084cb40242bd803d0e22197423a8bbf0666435c0788578849f269409181d7054e22120ebc6f510d6270c439885d10da27dc4e781d711e2239445a88e311da2ebc28287e10eba254c40884d5219e10120ebc7d113861f7c2a682e5054230746b5838303ae3a42107c01102d20dac17289a5049e08e437a886b0fa2270c43687df0a9a23ac1508c1d1d220e0c6c381d7811e28546ca80cf0eea00d4675807d0f321ef43c0802d02f2083c0fb812d86060c2407e812c802316cc2e185c5007a00446178c3311e20d241c6820916c5004617285c30b8a00f44b381691c2600442d990c9013e1bbc37a886d10d627dc4e18bdf0e561cbc34981d7064a26941a487131d3e02145d341d786ea1bd44398763049e0f0c47288b511c6099456682d903ad093e1c68b63049e0f0a4b3c16909c6259c6f247238dea21b44e787e11ae23bea1dac83f07691016674896886bf0d7c04f82e502d21c8a1b5c4df0b261792198c16905ca0b3416781b3035601cc5b389490bee101421784df07d612542f240ab8afe13ac32f833080af05a40498081076a0dac1ad814913623cec05580568e471a2c39183cd045e1c22500c1690e8e37944dd83c711f23e7c0a585ce907f40143738081107d26664818708901305a417285e7101224c42e384df007a269469149778dba1b8c16690c3179e06da47cc4e31376259c53c484d82d23792404c5c91f2103ce3a080550b22340c2718d2f156204540798a848ab316dc2dc86f310da27dc7108da9044215fc2758813139e254c40488f90042041c07e851d109a156247cc79509d6204c4e788f885af29346298099138614143978cb305ae33fa070c20b040603ac070846f005922de4bb8099116d158e1be90c70ac623ea4abcecf10f515a610a856912ae26621cbc055072d27ae2c38c04939b21b443589f713862c8c38949cb809231924d6c5a31359222e25e852d082e103c69e888a937f16bc296499581ca00b24c1c983132339f40d1807a9307020473e81ad1e7521e60348a708e2f101c2934125962e21e409286790c3a308438b84931fae2d1c57d48799fbe21e2438c737192d20fe203852a8f7337e413a475fa07617142b94553a00a29d22a5c2e502b9144602489de80b7016c4ca820306410cce2fd847709da4004804424585c620fa10fc21f0b0a160c3bb421f8e2a1c441a086690eed06be36f8a1a834300b476c8a188313187430f8417034a06bc0c4802c82e318e417a86a7003201d40d0802c81ff11dc7644049944e27dc19987150092328414d875f13ee0ccc38a8e79091e260c413821f144e0aec28880ff106d01263af89f71cf2))) (q (q (ReplayFast.packedGroup 6 0xcc4a0853f11d504ae49a811f94c21b3448b88fd105a2302044c09d011202de0a5893481132f1c1b886270e82016c36e861d011208ac85f81b509c2003420c40898e82189c0a486ca80b7047c02d808912b617fc02c809d0e821bac3708941124624b4366890b09e22bdc46b812b05562eec45588c1012e004c6dd87e916e220a40a788eb0f221f6c4d68f15016e25fc02e83751d1210b2095c8fd1f1a294444888970f921f543b38d67113a05bc11e411f8112016c36f86dd1b5a0812044c05b0e82016437580891082248c49688ab012e047c7c68cbc823f016c044811f11821d0442088ab0dd6248c04b8059125a1b842d0812b0c66404c485805d0026354c6dd412b8dbe36b402d874100b21bac4d2835b135a2ce4079816107762c4c2e7411f8c6a0bac46e408980b602743a080890af6047c04682ab049d047e04485a70b463b6402d809d00b21d0437586df1282248c49a892d0d9a2bdc46b88ab10a613c404b88fd17760a2c00d88c1023e0664485801316e21fa463c88eb029e0174689852b17423dba08fc7410c66138c5c28b590996061a044c6eb1246016c36f852900ba02243a0811f055623f208fc6df0a5232ac02e811f11ae22ac04b812b105236ea095c2990dc21f3c3ed82bb05ba30741928375063a23aa08fc0591259037e4948b8711a1022604e827f1281016e02c86eb0dbe016c06f86cd11fa42f41be888f13ee022446b812b053215ec294805d05022502044c05b0dd6016436690bd112220943ea88fd12461b7c0448e11160a22aa044c171023e016c06f86eb00b2022436690bd111e27dc2bd8ed90a4a250402c86dd1b063cdc0dc822282e3047c02d80df0dd6016436690bd111e27dc44887d511fa248c37086df0dba29bc295857b1db204ac04088ab087e23ac1a8820302bf37f4183412b91ae2a344a0411f80b6037c37580590d9a197408f857b11fa1f1c4a0411f8112037c86a80f3046a08cc32e86eb00b21b3402d86e10dbe149c0958e1108aa047a095c8d70e862502079c6df1db2311401640df8dbe2df439b85a50e42232439240898dbe02245be87370b4a26d43f6872081131b74044862f06e20622044c6eb1246016c02c80df0112016437086df0dba36b46dc802b197606cc207820f059a089c06440df80b61b7c36e86fd01be36b435840df80b2022646b894100f33e3447e88c1125a366c6db405b80b21bac02d82e705e20bcc0448923125a22ac03c8fff012e1a4c4758cbd08760dd45fd408980b60bc4460805b129e0b9c46b86eb12460bcc45580970532016449e8941126a24b432f819909e2210c59085f30be20d141a18089104636ea044c199108a27dc5138c47057a1dcc02f875280f3248c49688ab012e2e7a02dc05b039e1d1438580790c7e06bc3758059129e1b3449187450dbe1b7449e8941126a24b432f84f1011221ec3498c7b15d2057c2bd8f8f0a4d022636f846106c215ec293850f1f1d01e602d81cf00b21bac4ad801f0506248c49686cd11561c0c04b8dbb16e22e7c41288eb0d262244761843a80b723043a2870b00b2253c3758b7b0c5e2504366893d126a24b432f805b0d2631ec3958ae902be224c2bd885d0bc613443d8405b8dd6248c27880590d9a1b745188a6f0af63b641b084611079016637580591a06017484d82650dbe1b74079808900b604ac46b829900f22bbc06f8cdd11d619b447e81dd064e333203cc08901e61bac13286df1f2e016484d82770dc21284348823500f21a7c323826104963d0a03cc0f304ee0224375805921361284348822f046a197402d812b11ae340c02e82650dc21b7c36e8a31111a19b40b88cab13ca1adc2d9807882571bac02c909b0dc21b7c6d682eb03ca12840958dfe83cb0bac37580590dbe36b407982651f2e340c13b86e10dba42742768aef0b42003c23881a30f3638140f48e3c80b7022407986eb04ca1b7c7cb80592136340c13b86e10dba016c6d690c9023e13b4577800f08e200b40d38228823f1bac37086dd094200b411a82331b020b9c0f2405b811203cc37582650dbe3e5c02c909b1a0609dc37086dd11ae1ed44758103007a08247c180df094200b411a805b04963ac4130887a81bf1bac13286df1f2e0164081803d041203cc68182770dc21b742768aef1f5a37f442f865508e22ae411881e90099022607986eb04ca1b7c7cb80592136340c37086dd01122c3c20b818901be283c41a82310caa1a7c6fe904c81e71bac02c909b04ca1b740798089161e385420b8bc70312283c41a811e81e71bac02c8253011a18d446e80f305d62192129c6eb00b2426c12986a7018e05247b742538dd6016484d82650dbe3e5c69886dd00362e144328cdd1b5a3c045d08bea841f1b8420b861b1bfd047e37586df0dba032432a826517421d7c1f3811e829305245d042058c4e1a1450540c7811a3efc063415f899a173a0a4c01f05061d04375809d0d261b7401c815f041e081437e81490bd6179c359826504a62f1c30e8835165a1962132c59100b1094e04e87410bce15ec127c14b01a1084e46888bb11ee0f0449440d191aa034447d88bf10c624ea0a5c8d711821cd44a041498dda007c141815f0dc216cc2e2814b029205140668ab91da61ccc44887c913ce09f2102c15f0e82034c102870a841f057c3a082ed1556034c102c6b90292) (ReplayFast.packedGroup 6 0x220c4fb81e1103209743c1419580b22122003c0b1000e01644e8800b042626240f0812f125a15fc0ca8fbd1d463b4c66042138162001c02c89d100160784826819580b227442fa83710ad609fc2814007825e24b40ca80071245065602c898921b2033a003c12f11ae143438688c10532001c03c412f8a1a0152058c50d0162046602a892c81631c34058827d00b22744286812f0232262c316854d0afe033c1db819500b21c3428680b113a2046413e812f1316235c44187c911fa0a0c45541959f7a1c441f2865d0489034640a88191386372450a878d1466254a067c54d01a2232c46880cf1135034606888a513ba227a068c57f00d20b6c41088f68163143438680550162065409780d10cda084c46b80ab925a15fc49e80ab11061c4432f8921104222a2055c7c9104a079c05585b5114a22ec0cc8bb084270bd4068c70d0a1a02c40ca812f00aa24b42bf805901a224f410a888310fa1f2441289c304be262c496850d042604ca12fc93d0a1a235432f88a684270cf46a5905711490346386850d016206540978055125a24f42bf870d042603442da80aa825f016450b812e81632cec386850d05120154496857f053619b446b88fd151a0cf444187c90161097614c8d90816342a405841cb8392072c12e825f17f50a6e386850d0512235c02a893d118224d405b847f03321d144418c570f922ec4455428980b2285c59d812e84ef17d4612820b204e195412f81ca800b00142328d84848b37444a4423b911e27dc87241df80d20ad20dec941037a230c46b41bd876625040de88eb013a016437d8b10837b09141d9894107aa0f9c39b805903be23ac193829b06f20e641f381bd115224547e380690f8a270c3ee8fcb047609dc496423b89d6274c2a89066837b23ac0de83e7051222aa0dec1bd064e0a6c1bc839907ce228c48882b10fa61f643ea8097144e1f7c3c787ef197a2a8c643823a837b245c1f38327053606f454588aa837b016415983e7037a0a6c1bc8cc287671c7c4a0424592821c7c4a083d5048a30bc4a042458e6e37b41f388cb113e1cdc64b8b43048a0ecc47a828911f50f9e04e83e70e6e01642ea43e78e6e016404e8d5914aa221c82643d592821cdc02c8b110c720f5452a88d7013a1ed438f88ea87ab250417bcc2f0e6e01643828b110c7237b417b40eb81d60c721e5ca331966254a0e1c69703862b5a1e1c0591e4106563198194878318d40ca43bd8e9618321ddc1b917fd0e8602c8b0f13e509f6316827c86df11e432b42a9855238ea1b6c06300d6258a07fc7590ef1023627d859b194a03a469a80ff01190dae2198b5c83cb079402e86e30a42188c393818f064a0dba1b0c5ad168e166c100858c86bf1b8c294433180f614a2188c19913b10c2619e82bf1a2e017430683ed07a90bd602c89b885e73e9c26e84e1083e00f216cc65f04e6355a16bc2a7059e0b34737869d13fa021c087800901ea01ca155c0591ab50a4634a895284c333441308b3685070cf482b427f87c609fa140c059089909fe219902c84fb01644f940bd817a3b22133c2a71afd09960478b4d0b663912130ca6514e5094e24f8d0b0261093e02c82a704160842125c32d10c1088e1768222848b01644b0423d8bea1ac2118c2e91eb908a60078528844702043108b7300f5086638c904112b9083e32e9062840b3ec471241e58a5e14ac5a38c6700f507763738990835f01644e8419580b226aa066c2190199064604185af0eae00b20c3c6e31e3e01ea0b8c5a90c4505be03f8120829717f432c41498bee17e4039411f832a0d0c4f440fb83460912069ce030949031e0858836816713ec20783e4811b13ec35b4089835633b202dc8d109e2234a02cc089185e02cc02c80890e8a016c3758923125a245c4a0826715ee235c41088ab183e001c4608b7b011a18bc485893d1ce224d2003c1cf125a245c4918267104222ac0b482f30d9a298445b80c7102a207c52687f30f9e36ec5c48555011e0c44069805d003e0af421e8191000d031e0e78c1f05e6099c4a089170d9a24b43a28a611b4e145c02e83ed18a2114400f8cc9192a24f4055893481670224375805900b6298437080b3018e03ec00f811f0292052c6448823139e24b44a088ab1b4e2dc402e88eb0692404a0a5c6eb1245052602c86eb0d99047e141808881f7031c02d808901661bac02c8a610dc21b7477489230d9a242c4a08267126a0ff455e8815103229344418c8908fe2c32063c05b122d02ce173866d1b1a04ba044c0890dd6016402d88fd1f1a03ec45580c7127a052439b8bcd016624d408f8ded11ad0526375892300b224b448b893d1b6e223c4fb86e10dba250423f8c8d126a235c774811881f71bac02c892d119e248a044c6eb00b20224491892d1f1a233c45540cf86fa025c4bc8cbd11a50226044808d127a0bd4375805900b6298437086dd124624b4485891711fa3e3407d8cbd1b6e023c04d8891112e20643b380cf126a18bc7748aad11ae32344a040cf922e24b41fe8abd0a36099c2be858100ba21c413580cf064a0e82044c0ad00b60164375808905da04ac350809d1282248c49689171f1a36dc15a888e825724f400f8923125a1b3447e8f8d118209cc65e90bd011e225c0698767029e0e8a044c05b00b21bac044893d11ae04ac491892d122e23f47c688c1191a)) (q (ReplayFast.packedGroup 6 0x1f9a09bc09b05ba04dc56641a98dea21ac50887e112d506361568f9283131ed4459417b80f6149c2948411205104ee03d8228811b25c42cd808d1d9211f2099d00502b504a62c18128811b166c046871b09d904be70a85290a4e01d403f84170bf20eba095c48d048504a6417888316a1046643b876710d61f441bd87a3073d03461ce81290749033e523877a816f1dec19f876e813b05541d2406582923d8201cc065007224fa032c09d0cba24d40cc857b00ca3a144a04065891e1bcc4368a27108a066419e866b0572345c15f829d053e18340848d470ee6245c3c3875300de0fc4032890a813b02dc2bd89350332033c68d888301a2289c43687130de60272068c1991a2e357472a809d927e02744a040cf864a0cf43f18940816f00e414c857b127a24fc37a886d10e62114513885d185602dc49a819906c60c445728941064a033c5538b32819f042424380250ede20e42c7877d0a2a0ef205bc93d127e1bd443b87670af6308c192833d1946250201cc399007206f2059c28b1a2501960598935033210f428686f310da21144fb8a271a1e311c032899d004a1dbc3a587fb0c1a100414c83d2816702dc4a08cef019e168c2d38ed90166105405682b30a2223ac2fa8c4b040606a4064807b11e5033e05b89410166105405682b318ee14bc6a486e300f632ac3118e8702fe046c28880ce816f169405b40cf864223aa05bc0b3082a079463b40b38cf202cc32e82b3128202dc02e8e8111d6197405b8cab15ce1bcc2bd886d18ee27dc03d8713064a133a05bc4150d5e14ba059c3b11a8502c620a8629173902967888ca311022c5a051c28d1abd023e01c88fc80f3082c5b481d10b1900e601b82b30e1a00e449a80b707822e1c49e805d0cbe340c68f8743011e185a01cc037007218bc14a85f5031100e601b81af0f6a23ac01c893d11823e345c3886f00f201742bd8f4080730164059909a806f245c003c0b10a1a016400380370072356c49e800b014a034201cc50d00aa24b42bf80a5006e001c0678da901460c9417382eb1b0605ec01c40cf814a143402a80cf1259028e05280b10e1a143402a892d09d6001c2bf80a30bde207444786e500b236a419285fd0bf60b3c02e808720622bac40a8781054223ac50983751b6e3dcc49140a58bea028e05182ab000d028e286811901460294067c883103224d405884eb0afe25f448540a58afe001c0588037014a002c05180591b52360c1928e4d02f61e6c4a440a58146143405280cf01a30154058850d125a29842bf812b11ee2484483837d0cbe0ff471090b30f8e260444186970d2a16e436b85f30be203443ea877f0ea631ac28e412b925a15fc02c800705da1c1c01b80b10e1a16d4201812b111e158c6db412b854e15fc28689f7102636a44d4832501ae0b5c16684a51426078c5ea40cf814a028c058870d0a1a04bc4968a610afe25442da85630e5e32f44488097103222a439c8f6c814b00dc49e40a3800e02c428680370502015405182ed001604aa051c8fd006e143402a892d007224f42868055125a001c14080a311d61ecc19688890ece1582051c37104ed00e627589230b6a32244d990bc806f01644e88059000e1d0452a80b1019e1b8c0998f73006e029401c85c91c5640aa01bc0070e8204cc0c680cf0dca1b8c2868055125a016452a80b10e1a332c0e480a3007600dc7158edb0a820b4c2d983251b5221f44e18c5b0e5e082485040a38e8204ec26e80a283931d0402c8a5519962adc0e4870513561b9402a82c51cde06dc19080270456240c1c88a850d72137413180a39c5600f428180a2826702c402c80070e8229540c6850d00aa24b455b870d03c21974099821309a208e4367828f004e240c542418d800e016459740cf800e016459780cf09c2085426e803d0246134409980070a1a0154496857f09d601643a08a55156e063447581e7111e27dc2cf8ff083cf3b4c50a90f111d6079c1208247049623f20f3c6a1151104ce003850d00aa24b402c874114aa02c40f081e7026622443668cb2819f085411c80070e8201642868055125a295455b80b10276078432e80ce8473001c3a080590e02143402a892d14aa02c434986b902760e5c0f081e7112104ee11c80390b9217ac09d8c3d1a6d08e601e85c70f11085601b8ba1000e016459780370076001c02c874114aa02c41098215129208e42d9902b1652151211cc00700b208e47268be08473143402a892d0afe001c02c8e4d047623aa10ac0370076003405284350ce6151a109c0b100b2001c3a08a550a1a015435a8239006e24b40f0813309a21e22099c00701621d0402c850d00aa24b42bf8a5503ce220c4488da9072e0884109866912160ff47b688151036293440281330886392451984b712d5084e341906683cf24b42bf84eb0162143440c88250a32145c0f387390c0219ac03080670db60a8c6a341e18afe13ac71088831032209428b81e707fa242a067c6551d6e1b3a055c03d09ba171c4dd400780b2033c3a28c0b019e1d1402c8a2b03c2033c00380b10a1a235c02a80ab0c7e27d20f0c12f125a001c27580cf01622eec3e540cf80b2033c3a0868f019e1d04003870d201602da067c8d7000e02c4386850d127a033c00580550ad221f44e186cd2179033e286893d00aa02c4386850d00b224b42b4857f019e) (q (ReplayFast.packedGroup 6 0x14c349805d1cbe149417a909b0239021632e805917ae0a9c042895d0a52017472f89b9054e250402c8cb10152014c34980df011e3fbc2d98102810b045418c80510109045602c805300a207d408a8649063e08d427a8527081641ea08ac05900a2014c0fa8bd7022a04f4295840b028200b209ec05900a2014c0fa811517ae0a9c098c05d1cbe01645eb82a70152014c349839b066626e408ec0df011f24b42da89ff011e06f41538ac511ad023e02c89b9037a0a9c04788ca822b0164028805303ea2f5c15385fb1b56046c08e807f022a0c7c104864f01ca00f48168059027e27cc0ca40e5899a13042f240a980a6014402c84f9196202a409880e503e904c627c8bc5004e00a4203840f07b636d409840a98152016427c8cb100a6014409e802d15b205ec0e881f59d922b842b541d1827a00b42058ed919a105ee0268bd70bf611bc7ec41418dca3b241ee9000827b016402884f9015202f41a5835706a20a6a05ec20306360c7c3728ec9200225941f181f48153016427c8cb100a6014432286490c8e327c108856b063e02145cd8d43015202f421780c28153101c0614085804e375c5e8405380a201645fd807b00a6080c10480a90dca3b2404280c9027a00b45e283db14f2150209ec4a31889021602980a91d921b940288bfb040601ec04280c98ca6252c2378bc50059021602c839b00a6197406480a9054e01640288bfb010a250436681038e86235a06fc0df11ed032602980a91d920a9c0288bfb040601ec60780591db227cc3a289b90a4e14a472f888d12961b046e540a980b201445fd8053040601ec5eb82111496032418e813d0276149c0bd8e1b0152074408187451ee104f602982031db1040e02c83b9077e1c12064c05304063b6402c805117f608445eb808d809a0d7a042c2090406040c3b4859d007a13146a28f0306323902029c05117f6016402980850dca3c24764408597ae03c4191405380a22fec02c8053010a2f5c0268322810b02140288bfb00f61b94764865b07ba149a042c05300a201642bd8dd7010a00b4046823512ba2e6c6a1831b063e250437282a7028232ac32d8957137226340478689027902365fd8a450caa380c7888f150dca17ec0268ab880a7023402980858946125432b405380a202346eb8bfb00f6014c6078f15063629147648b9b010902360288bfb0661014e0288bfb00f6016401680530ad633cc0ed8085911a14aa029c051005a3cdc3728d150535014602c8051062a0c5c0a18bd7010a03c4026821101ca014c6ce835f011a25742d681b906dd023602981b900a6014418b8059062a2f5c042807b01e2013407281431b3a0844186808d0cae3bac016823305a60a6a046c479165a1254296405380b2014418a8085042217bc5eb80f1125a01ec5258053009a0c341ba81e72026023446b828f124502361f08974810b0164028831517ae0c5c65885fd09f60b2401480c9011a303c042869b06e24352042c0591962023427d805105920c540f38113021a17f45eb83171336021425d85e4811b014418b8059196213ec18a8bd70bfa050c6ce83ba80a301640468051196217f410584cf030a08a42c68ccf03163eb45b684911e963e1c01e4229811a01442678185041617f4127834d07563c541d4896f093a08a2127c051011a082c2fe800d03722ffc6ce869b18f5061610584f5030904f6230892d011e234402d85b50fea36da028c051015301641cd40518152014414d40a980b204f405483ab074e1c1209ec1e700b22f5c2fd84730626196c7a584c10e8a3762054c08d071e079c03d805100b23b242b583210bde080c09e8ff305ea060c054413d925a0dd48188075027a12fc76c80590e8a3ee209ec9a311ae22ac3dd892280a301641538bd7027a0d2480984cf00a2281a09ec08d0d8601641ba82590dc601ec12784cf064a380c1a982550d263d2c6ce813d0e5a223c4fb82ad030a333c24885e4855b28ec4a0425980b20a9c5eb8cb11c9a2c545038ff3028e09646ce82ad04060c2c56942ad8d3a195c7758e0284b3194434e8e03092a124c296408d80b213ec0818cb1055a0e5404682590d3a380c2388d8a855b13ec0f3906508ea16642ce85791e2a080c7a583210dca39da046c05909f632c4046829b92820a5604788d680f30dcc03c418d8bfa0632147c299095d0a265a3817a845708ac7a042838a5a222c20b861b15f5062e2fe8e6a808b01146354001942a0a84000818a850317c4215427f8dc612f420b89be84fb1b5430289e284ef17dc2844263853e1d4a095c3350255097e1a482a705a60b3c17181b681b317f42fd8651098a130c06c869c84bb04e41e441ab8cf20d840d58afb082e12a2125cb691e3205140888008848f36c41d1424584062d120aacfcd00d6181c19d4119956a370428d848b07ee1dbc3a9829f0a6902be014807f0a5e1b4c20d404190d61f44550829910ee1d9c4368a27108a0e7c15d8119015e01040aa83f50f3905ee03d871702f508ee03d8717027508e610485f516a908ae369807484533d2c2f44215853235aa109c4e30c521b22070c2090406038401e846b08e62652067c0cf0edd079e1c68d5082970a3417183c481e7168c01586df01e6149c249814a83c701ec502813a81db05a44d68aed134a03b41da801e83c30e143bd833683930a340ae41af820e) (ReplayFast.packedGroup 6 0xac21d9c24b0281043626e800d1d922fb44cd820b021a0d342628d2d0bd10ec68028f25001d0eae37285fd0bf6261a1d4c2290cb1051615c8141028a2c7a1d3c0e9074a2fb407843a5845e17ec32943a18dca17ec07883208537080c80081e70536422a1cdcbaf0e5632fc39643978bea05a41b881e7072e0d2c682439782d20c8c1ca82291e2a01c40164395a0a2333c01e822304c205021b8c24b05b2333c1b842918d2e0a421bbc3770ca50dee32981db06ef08a401642758c12183c2f9821d2041048634b827480e303a42678121044601c411782b886e700b407482b086e30c8c111836f849609740a0436b8bca139425d80e50cad0d8e6dc807f03050d861a5834d1b710d4e1148140867703a415c4335849e07d463b41f983ce0c72045c00f1b5a022c0fc8db885f7095417d433381e20ac2191c25304b200b218fc45d0996383a18cc74709ba131c2ae9098862f137412e85e8862b03ac1e3431384aa28fa187c4e316050c363158747051a058451c8d1281af096c06b82b0861714bc293805d0dc621fc311872708b2025217fc32711d50bf616782d3036204e217dc22302810be62fc8b3c85ef17dc207861c84cb09dc007423384ca08cc01e42f58282407c15c42f18c3a188c318883485db1bc443689cf095635d421b878485d7059412c85e485cf23dc77c88f484f71ee413d42e189f21d52064c5fb01910b7636b8a2e85b713ac575404b8316012a0e8c87f03a10b6601385d885af15342e742c98a9a16c2004c54d001103d62a680f4858b153423c42b98aee24b2158c573125903c6078892c855b415449642ab8b3224b214dc56712590a562b6892c81d303a449640ef81de24b2147c56f12590a0e2cd892c84cb173449642618b8a24b212ec5c31259096e2e0892c84b3165c49642558b2a24b2129c5931259093e2c8892c849711d449642338b9624b2117c477125908a6238892c84473cbc49642118a0224b20fac4fb125900c62bf8030819313f406441c38712070a0ebc57f16b501de802807682ef05dc03c41d1897a0a0a0decd6d13f906de01582e081db0b9407641958bf60daa092c5f50249062615381d6830b0b8c4f0418189f23312070c20b01c105ee2d68c70811717e404541418ae224b2049c579125901de01680771faa35940db4007800e024a09fc00720d104f600382f88273001c17f4131800e1d2208ec0071189045600389008207001c17d40eb800e0bf206fc0071285035600389468187001c49340a9800e246a04ac00711b5023e00388ae811b001c3764085800e190a03cc007127d019e003863a80b7001c49c4059800e190202ac1a32089013e03d800f02762964295404d9d9203aa025c65501c2194a005c5170a32019c6a3400780160aac003403781221d3a003c00700aa00dc21e800b00b20e844dc8864800f013c003891700161d1401b843d009a23ac02c8a21181630dc03c82f10096168c129840f1fd23ffa027c08d125a002c02688eb009e234402d82f50b6a2dc444d404f837a24b4005804d11d601640248823124613c42da8c0b191100de0278037000e241201bc04f0016016401b89d505ed00de01b8940809f013c042408d8e8a002a042c085120e13e4005804d11d601640de8de91d4623341c189ca810b002c02688eb00b2013c0de89b91ab6228475188cd0706012470b404f8016016426c804f009a0dda027c3c30017002c01b81bc80170134475805900161d043808705011e0bb47698085009e1f544488bdf0b660254366404f809a23ac1508ddc8017002c027808f00b2285c22680c31245013e005804d00b2023c50b844d130a013447581bd00b2002c047844d11fa24b41bc8db7111e27dc49e8aaf1269002e02688eb00b202a447e800b011a412c0c485f501aa13ec68185910f9a38543748181009d0356139804d11d606f41968379125a38246db408d801623f405488c1127a088c298804d11d606f41968379054235343f787d51bb9002e04680d50016249206ac08d01aa002c45d40d5809a23ac15081bd11fa0cb46a68a7b124502a6046804d11d6030c05488f715fa035444f8d29009a261449640a9927a0234061804d11d606f41bc832d015224b406f88bb05b2248206fc32d06f216d46db8eab112e197c3b3825a815301344c2808d837a023447e804d11d624f4196837911820b6449a408f852a06f2046c1bd0bb60a52005c08509f2013447580590186002c2fa808d1b5a36e401584ff0d62107453982a104c2099437f8894811b013482640858e82288402c8b3b09f2013447581bd05420e0c632807913ee15ec873407989f214a4668853d04c1014e14c8c12800f001c0de404d837a001c026891680a30264634404d80a2013403d8f1909f62da40888009027206141258059073617942f3874500a6380c24e8491199d014e78c8b69022201e2026c05300a201646588115010a3b242b5804d0c9a0c6c046839b1db20d2c79b829a811b01646588115010a02342b54085822a014402c8bd70bf60c64042865907ba023c6eb8ca8811f045402c8bd7063217ec042865907ba0a9c098852a810b045402c8bd7061e0c6405480530d26014432e80851bae128c4ae802d045e023c06f8d030e8a097407a40df928215ec6818ae90a0e42ca047c051022a01645eb8319010a375c153895d0152))))) (q (q (q (ReplayFast.packedGroup 6 0x1c2d288cb11b21a2446886f310da21ac43b87df13861d9c0478d7b03ea2df450c807f194a0c94788839f11d63a8c3c680f9060900ce6e7803280830c946404033806e001c2d28103022a04fc04a804111d600cc0618f0b166e334403f8ca512ba0da45a18227025e38542fa8655058e196434982c501ae0cba019c0070206025408a8037027e010447583270532037c01985f5008e1b9c0fa807b1b6e365c2da888f037e309c3ef811d0606069478d4047800e16946518b430cf217d470a832705322df4141805d00ea080432a86931fc243c2019c09511d60c9c14c80df00b600cc02381f500f636dc6cb85b5095e05b44488893150617c43e487d510ba026407f8de31add011e2d28b7d0a4e017466e82bb05ea1eac3e240418b4a1b4c02380c309f22cdc668804100fe01d4079841a808f045400385a5008e328c33c80411e2207d420b8db713e20c2a023c5a50da6025414c80ad0a1a016c0578ca512ba0c9478880471b6e16d42578891112e2a0c2f887c90ece026402982bb02020e7a081c0370b4a001c08d853109f22cdc668807f194a25740818b4306d2089c0978e150bea196416382c509ca096c2f286bd056104be66e8e1b0cb1046e2d28037023604bc769815302d70b040fa4153800e16946518b430cf217d470a8b7d050601d410086550d26053e4ed90f0825f19e4651800700823c440fa807b1e16105c0c5869303ca232c2da8ade82371bcc43587d1138621b401b80ad0b4a046c7698be10e5a16cc0978db70b720004472412f83ea337c0a0411b8b4a02bc3698ca512ba3c4402381030b6a3b0c03d807516f9040e2d28ca51e223c2c11580f3841603cc658408f8d1208b2023c229076a333c03a40418a4e04bc20b86151e2500de2d2803700821cec2718a850bda045c3f1404180f200dc00385a5008229f402e808f1d46235c47e82ff1901010601b800700822de420a867903ca235a020c0070de621ac02388770ece1f444e1886d144e211401b85a502063b4c0ee81eb21e2054c6db88d111ee239419c8e27064e2a7c0204103811e14a47a0807b01cb16d4761408f9956023c08d83571d0e0a22047cca5099e009c1444047938600dc2d2800703ea149c5be840719560ae4158824b0b66098401e8be1011e3b2425240379b9e01e42d280e5006e13e453e8527008e328c2fa86791c2a105c08d802d044e196416382c4808f017400386f310d6270c02383250a72235a023c00709f2149c00e8103194a1c9c6ea800d07b606ec17086e100ce07bc46b90bd0f6a16cc475854903da3b6a01bc0e50b4a00dc65183250cf217d400386f510d6270c43687df008e3a8c76990f11b6e1a4c64c88e4808f1bd443b876710d6270c0a74037800e039401b83250dea21dc3b3886b0fa2270c0a78ed303d607746db804711a223dc01180210cc201020a7c3251e2211ec02384670b6a42f2023c1531b6e083c50a815111ed00de00386f510d629343e889c310da204c513884501ca1694652872701ee197402380371da5043e269885a806f03dc01b804706ea2da41984047841a054c6db820f138a1cb446888f70b720a4419c8aa101220fd201bc0f700ba32ac2679023079e00dc1ba86891dce0c7414b82bb057a087423384f11ba616d46dd894d0a6e0a4483385f30e9e25a40238480806f08340a98db7041e271439688d10b720a446e380371541039600385a503ea1bd443589c301ca328c2fa8679011e2f8487885b30d260ac432a8111044e0da2072c0070dea21ac4e181f50b4a03940478be10b660ac40a08cab0725039637a886b138607d42d28725194a03945f085b30562043c0a040e583ea0cec0748cdd1eaa0ac2047c1f50b4a3c441db89931a72335c15c4007800e074469e85ad02d637c404788f70df221ac4e18355010207a42da8be0811f074469e85ad02d606ac040817106aa0c94047852f06be2aa466e8ed30ca61a4c81680e521e2053c3f8436586f223b20a8c39d02a20e7a0a9cdb7114905460a88152841f36dc492416b83a20d54769836706ca001c107816b03420b067708f0a82d707441078dcf1a7a19fc2d6817106ce0d5400383c114fa16a4160816a87833b4c37c886b138632b2107cd3d0b5a0d540fa822905ea07a62d683b483a3169410781e9107e0204169818f03a2001c393852f0cba0fb41ddc27f126907a62d281e884ff263c307420f8b4a328c393808f03d3329404183c10661023e0408ce1011e14ba0eec85711d906ae04083ba82e334f41aa887f0d1a105c13f81710a59023e1ef8dd4800f04540d5805b1b9e037c2d2813f000e020467081dd166e14bc37381f5023a030c1f68db704e6224444b88470ece0e741928727041e39a2003c13f0b4a045404781e904760f041aa836506ce001c0d08f0b03ea2b5471843c1801a4014652808305a60b3c0d1813883d3023c09f85a51b9e06ac1e08083194a25741aa8d3d058216a40b580c3012e32f40fa822905e905ae27c852703c633742fe865303d231ec0b580e4878329f40618097197a07d45be43bf97ae281c16941ab897a328c0d581e31a790eee208852e83bb077467043b982d226b20a9c15304d50ede0fa83b519560ae415884931ea90ed60fa8528850700b45a3852902361c9a087c28303ea3294651810f0727337429642358e421c9411a81410726) (ReplayFast.packedGroup 6 0x4fc01a8c7b1b3a015c08186790012328c5b48b450b56252468a86e1017900262fa8f1106b2104c14980091e31023e39388810c3d015e2fa86790c622d5c05240519aea3402001c07913b6000c1c88ed3002e01148788be10d2616cc65685f50cf219543298255011e08a412582271a7a00b406182f1022e0444817817f0562053458b86df014e114c17540358bea19e45bb8655168a0bc405c8ca2800723f400b81030602011421e8007006a014449184eb0dea16d4436886b01ce204c4e185050f261cbc3c6800280a33b9c4ed820e806b05c4081401780f223f400b8035000e24f4379886b13863b4c87889350de621ac4e18a150f1a1f4429888eb122e0a846c38100802f00d40798045127a10f42988935000e1bcc43589c3217a295c379886d0bbe21ac4e1878d14661dfc400895310ee1d9c3e88a27122e1ca4214801711ae0a6428980d70a6a2a8473a813518d2024436840178e521bcc43589c30f1a177c519877b10ee1d9c1538355002e23041398d77147a054a00bc5df0de621ac4e1878d14661dfc3b681cf002e0acc27589530f4a1bcc43a878f10e621744368845026e16046378a8f0d0e22aa01ac07900ae053c02b800700a2245449089db126e1a5c34a88e9202a23ec3c98cb9052200d43d788fb0de221b443b89cf0ece04646b9857482331bc443587d110e6217443689cf09d223ec07b82ed16660a8459f882702f20712028c057000e046447a88ff11ee237c27486f110d6270c526853705221bc443587d111ee0a8460e805105cd046602b804512461bc443589c3000e245c21e8793208e24f414887a50b761a5c3bd87290de221dc3b3887310ba21b44e788451ae628f408c813682030a440808d94826f1dec4068a3d026e0ffc176827f0c1217cc0b5405780f2015c47e40f7891a123c55e40d789d6273c4228827008e0fdc1ec860d0a9e0ada02bcb25127a035c07b81551269000e3ae800300ad0556378886b13861a5c34a892311ae13a43788793023221b43bd8a3d144e055207bc007122d035e06b80f702da248207bc93d02f6035c1538045087a03dc51f8b451a2a248c1ba8ee081ef19744ae89db01ee1a5c34a8a330ef6054e27586f310da21cc4e7885d02a60ffc2be827f0bae14720bdc0d7000e05c6488816d93b6352a06bc35504aa0c4c06b8ca50c9203a434e40d786aa0a9c12a8313194a1a0407480d7094a2e9412e803c82d720cc599827103390466378886d108a289c19c886b1386273c27486970d2a144c3c982910efe1dec08c806b00c60fd20a9c80d02a504fe1538355147e09140af413593861f4450a878d14661eb473a411d908a273c4138aa5134d0116022807881ff134c24786ac80ff095403f822915f5011647e837d008903e6130803c808b001c02289c90bea19e434986530caa3f5c254861d031e08945a28ca301f223ac04286f1036221b446b8a27153903e61928a3f13d2235a061c5f50cf20e9407f8223055a0ac2022c9c90186001c48b8045126a1bc443589c3023a21ac4e180f90fa22f8409a813f183a238209fc86b138636c443b876710e6201443688450a621a541d1816b0ffe1ff409f416b8d4a1a8c7628281152904fe3b5886b138621dc3b38873100a21b44e78845048e0ff435286a304e6111c54a87d7002a0184634410189d61bcc43b876710da273c09f85650aea0e7c2c08101151d054e51e8136827f13ac621413789aa09ac356411d8d2a1a5c3bd82910a62242c37988770ece21b442283fd1b2a13ac2278fcd12d228f410b8c5c808b001c0618917126a1bc443589c3008a1e4c491409b8b7a026c56640458de221dc3b3886b0fa2270c43689cf108a1a5c34a829112161dec02283fd0ef63654275844f1f9a09ac4b48a5b147a0e743318274808b13a46b985d3147a01146348a9481ff25741bb40d784aa03fc114822f1e2200b402f80e9099d030e00380d711da030c33c84490bea1bc4436886b144e270c58586930ca63f5c254818f153a236408dc1b10109030e06b836511da001c38689190de221ac4e18a15161621dc3b387d110da21144e28c1d018604d454440d79dce035a08ac20b009903fe4cd82fa81af001c37a886b1386035c396869301fd040e2fa867906e20954047839504523c4207fc5f50cf22ddc3298b451fae328c51f84a9064a3a2c46c40d792321bd443589c30e1a035c3968937121a1bd443b876710d61f444e18873100a21b4422870d018603e42568a8881f328cc079c25b04aa084403f82b1045203a47888ca4818724dc4868241171e35dc36b86d901862c2206bc90d123224dc1fe86f510ee1d9c4358a4d0fa2270c43689cf108a24947ce84251ae6205c06186d7016a1cb2061c937121a38b42af8ef3042e19ba05ac137171e2a22057cc691299023e12a872680ff096c12a80758422050202fc2230665014e02f80910169011e14e82628007000c1eb8c02808317ec2378652806f08a415c8033874e03bc5d040078b4a00dc01980070e76138c2f68165143e1c82003c033006e001c2d28b3719a2101c03a807f02f600b427c805312ba17f410086590caa0b1c162825b056231ec7d0400780f200cc01b80070b4a011c0478ea31da605ac2d28b7d00ba01fc0208ca4811f014c0fa807b1e1616d44ed8ec280a725c450c82191e25011e01b8033015a)) (q (ReplayFast.packedGroup 6 0x1d6c3cc821f10aa1dcc4b48a27067a378c0248813108a1bcc184886b10ee1d840c989c30ece086c279838106fe209c4b5829f008e16dc01740c78dea0404435402f8de62894435802f138603741e584630ab502a67d382f309c2082478a8a44814719ac389821d0c15014e1c18dbe806700e414687470232005446b86f510da012401988eb03ea093c004801917420ac415c8bb704ba08a444c40338232235c01c8015009223ac05188ab13ee2a046878a2707321a84379886b10ea040c4e1878f121600cc78580a9018e1c442c1875b0ede1e843a58a4f00a5031e33486030ede26743a540a9908a0fec3b98299104e13cc0c98ae281471d1c05183b91e29025652687d103fa14ea037c059008900e608c88d70de621b44fb8845144e005428680391a1e24f4460865f15e606646238095106e1dbc2ef80e7022100e6379886d13ee005403788fd118200e454640458e8e2e8436486cb09ba0112037c6f310da21ac4e188730ec60e6435089f71a1e0124422850d118223ac0cc8c47047e02a40fa824f001204dc5d0890b1b7a2e5406389690ee619743e08787008e062c1d28279062200fc5fb806e815302a406641378e8e07d412780091bd6379412e8e9d007904d6236802c822f045c76c85a30cee0a2c09a90e91a262e8209ac4e314fe045a096c39b0d5504764b487c102390496332858315cd047613d811d0d51039e40386f310da211443589c310e61d8c40981991aba08fc6de86d50dae1d2c073877a82431f444e1838313da1cba08eca4705210446379886d13ee338c540887310ba21142ef8f6b0cbe2bcc2c1877712d21dcc3e1880f0ff213545a987b10d5a066409040c78dea21b44fb87130e22343c0634101949a270c27885b51ba6284429b8cb31511037e026803c81ab1d1c2df8a78819b2b9c2c286f310da160c4fb8d0f0ede25a443587d1138621cc3b18813144e06646ae823f0daa1d2c5238a4112a6010c2db8d89144902a633586f310da27dc54086690eee1f0c13c877312d221ac3e889c310e61d8c0cc81d513d2291c0e0870f12a613cc2db84b2812b042408582be80c7059c06640238216197c02d86d70be6361c03187950f6e1f94415858b004607dc1a38383025a3072035caf30cbe1bcc43689f70e26042c43589c30bbe1d442c1806b0fce1dbc3c68a330ef501ae37988730ec621744368845043a09bc30786ad03b211043fb405b8216182c779821d106d0116142803c806729344e184f11b6e374c29b8425049a2a2200ac04500b602a400a80df00661f4c42c888f0002035432f80950532361c5d7806b00c604044418847103204444b483f509de27aa088c3430336346a080cd0f1785018e4a98291145a1ec2019c001008a016c06a801501be02a404a89f70f2e197c3888e47108a094451389cf00660b740314045808a245a073c31108ca010c2dc855a81c71bcc3b08e64808b235c49a80450231014637a887310ba21b44e7886b09d214140288c1701e5011637a886d139e289c4fb8d0f02221b5c36a85f30be227ac0224015802a01e2035c3450b1201ac51b4033908a273c4fb8513104e343c723829f1a8e038c28d4015802a245a010c345190627ea00ac015126900660748b9b0065005635088d70032046448583fd0de2005443686d50be617c442289cf13ee174c57c8d0f06d900563788e2d10da21cc0cc8193033621144e7811d100a1b645298c3f00421dac40689c7088a042c0ba80148033235c073812502321bcc3b0810109c6230431b80191772117c2178a771cca213447e412591ae039c092811882231bdc436851302210496379886d10d61d844fb8d0f0202138c46089230c6e00643f08505063e31845c188fc81cf235c07381198002250208bc4e31bd617b474e8a7881cf1bc443689f71a1e273c4fc851302221b5436b89eb1ac2039c45541118de221b44fb8d0f108a27e4858876f187e253414f8d47109e2702081c747150e0a345c1865d17361a4c5d08159139903be07786f08203066437a886d108a27dc51385131a1e391c623877d0ede351c1de40f38dea21ac52689c30a6e06a2077c2b510d9017e0a0822f00bd039e073876e819b0d3406640e78dea21b451389cf00d2371c61f851b05ba2534434829d053e351a06bd0e9079103360f383c8818717d414d824b05b102f6108823301730ecc15880ef007902be10881410562394c80740a797ce3fca052c24918990006617800080c7146c52d80630e9502662758ba281231bd443589c3070a1f446c383831866256460e8d950522026429980ae808b0db413e82bc806b270c3e88034800f13ac2c08d2a800301e447e8001000e011434586a11bde3b4c751808f936e01fe4e187d1146600d2022c73b04aa084412d8234806b35ac78340078dea001c0008ed310d6270c656873b04aa394200bcd6b1511002607782610561001e6f78000800716d4619400180f20024000904d000200247518045002e000c2fa8679000e18c417c808f162e275c30e832516861c742d48409075e045c01a8057922e235c0ba88aa806b00640664001808a005c00180090cf23b4c2988007024a01fc31886f310da21ac43b89cf13861f443b3893d21e2177c82385610d2e23f448b85b911d62304195832912d63c140008c1d0afa02441f940098006005c02286790bea) (ReplayFast.packedGroup 6 0x12c4018401599162712000c11911ae02c402380391246012400a80b10002023414c802100e21bcc460886b023e070c4e189ef169625ac33287e115ce245c2bd81f518ee0132038c0b1002a0a640108039124601240388a250b7a16ec04a80a112d6199c1a18a5e8143005433287e1122e07d41278c77021e242a04ac9db175d01c614c89230d2e1a5403888ab0dea21b443589f7144e270c3e8809519c62e345a5897f084625ac1ba87e10142245c76480b3845e3062050c69317f608e42fa822316aa02bc02bc203064500e60588039008f0a6437981250bbe0084436886b13ee270c3e88ce3175e033a01cc5310092005405880010422096c14c80470de62304436886b023e070c4fb8a2713861f4451a8a471b2a0dd42fa8039122e1e5c059896b05220e6c253885b0cba40b4114822f1d923c5418d80e10639011e14c8531002a02c41cc81cf018e028402b8917068a0d0c37a816f10da21cc435838b071227dc42e89c30f2e02cc1488046818f012403880148167338c3cb8e4712d102c6000893c815f00241b7803c814313e41278c77015d01c61778169072e19f46a18323069a01c2034c5bd070e1cba031c21106a5013604282ae808f25a43b8812c80671a1409a40079ba62c72000c07901be000435080c71245000646b80330002001c06f40338002059c09f84f900661a24379886b13861cb434985f50ce2062c0ed804680670004019404b891a0cfc1214047830636e406490228067046447e8f8d0dea1d8410d40078232245c69288fc8003235c0b380df0d4201340008119000e1bd44368033027e0c3437a886b1386007c023838f061a05843a386710096035c0318a9a808f05843a383b901660502003c0df0002046435080070dea21b4019c91702aa248a003c00102ce04fc0a7813f0dea21ac4e185f50ce22e84025803303b6194c2d98ed908d60c62000c04d0732059c06f813f0bfe001c091830d071e172401d80010142037405c805b01a21bd403484eb10da21d4548904f144e1e3c2c083ef193a011c43c40a1827e0c340b087470bfe1a8437a886d10e627dc4028a81016202840318abe8163273c0ef8da68143241445c88a313f62b9c1a18243091a12246244063871e05843a384e11e2a0c52000c5c902c21d1c05089bb0bce05342708113000100ee2e481610e8e26b42f38a6b1a25001e026839902ce037c09f85ff00c602e406a80d109d61bdc4368875139e289c3c7800700760374034904f07de02c402d88790026327461c8127008f055c0bd80470f3d00ee055803b006503562988f0b06c20352031c16701be03ac0ac86f510da273c4558daf122d00ce5d08747007a079c14280630d0a00ca0acc74702d202ac142908119b20c945de40eb8a621d1c09f8f0b06c202c40ac85a71db21a1414586f310d6270c0ae80eb0bba3e9c349872d06ea05d20aec74702d2057484083c9007a29e484341598a623c2c1b0874714d23d0401e81e7050a11a40ba40d58e8e17d433880d502b205e45d08d690bc61b1c17940b18c560562026c119027e059c06f817702fe0e3c09f830d02c218a43a380b10dea21b44fb8da91c420c9432e83c905162da402681b508121892058c0b10e8e24442da86711602084a0bfc1610e8e138c4d7417b8dee21d43c7886d144e01a48278adb05760fe410e89690eee1e743d4815710f2067a0bcc5a70d0a3b643a385f51742212c26e903d007903ae07583cc82ef18a40ac417581d60f120b8c48f106d05be37a886b13861f4452382151b29037e03c88d701be059c09f85f50ce200641b88d69007a046447e86f515fe1d842bd821b00120dd478c822281bf059c09f80c38bea19c400c837103ce037c78c8ba10446002412980c30645059e0b3807882db1d1c31484e30ce20564187816104c20a2c0b6404993be012446b416d864617a20b3c8d702ce0462057c24f04b602ba0b5c2611741059e37a886d0093012447541598ce201120aac9cf0afe2a6415a40df80323c6432a865306f60e94104824b069a037a0a9c019012608bc1258ec903f1012e33885f50e56012c397414f811a053a025cec306ea1a4c0ed804b036a09dc5fa8ec9069a0c720a7c62b0ce2053c17b8ec8829f18ac3388a4b05f201ea0a0ced902d20ee478a802d17023dec0b7401b89c6379481a884d1bd6059c00d82d709922e6c5e9814081af1d1c76c828b0696035a0a0c7471bd6138c6f29035109a2f940b38ba100362dfc84c413f802a01e2000c001059104de0008ac28263000416d411d80022b3a088c001200d040e000817681cf000409840dd800222c2068c0011239033600089448173000448740a9800224a204ec0011275016e00088c6807f034404e4015802a24d201cc24f006e02e41178229041200fa01bc1f5049e0502019c747015100be1558675006d005600a8039023200bc01988d6807f3b241a7403380021434379886d108a012447589f71a1e21ac4e1887310ba073c49e8f6b0cbe2bcc47e8713021600cc41b805b1f0a11ec2f787b10d5a1a4c13d887b0f7e08bc125874b03ce2fec01f4033927a2bcc379886d13ee197c389810b1ed6343c43587d1138621cc42e81cf024a0472017c0330232277c46b88fd002a14344fb8d0f12aa2a34334802f106e04245c3402f91ae23f4350801513ee343c4aa86691502))) (q (q (ReplayFast.packedGroup 6 0xb3c2f0901900560b3407e808900e602640b486f110d6270c000802900060d2415382cd1a8637f40208f3d0d262c62006c001000641d4172802700460274068800d09d605a4008801f01723d8c2e9400d8002000c83a800d004e008c068809d00b60b941a4816900221bc405c811d10da21cc42289cf10ba201401a8e6d18c500d605c80cd01a2198c001857b006a414c0848fcd0fae139c088865d015e096c031820906d500d633084d303a603fa011c001001a009c0019075073202b400880230066019c02688b900d62452011c93500020034001801120ea0e6401186f110da242c1cc805d0b1201344e7884515f20ff41cc8003060224f432f8a5f18ba00d413a4023922a24643798af30cbe21b4439886b108a27dc3ef885d13861f44389804d0045009e013811880d3273c4fb807e804f0004006809f000641d448b8399015a009c01980678afe13ac00183010de22bcc583886d12120fe44e789f700fe199c71040278002027c006800320ea1bc443689f7139e245c0e780671216009c49190cf011d009e00082e506920a9c12d8015004e012410181ad050e08c41c783211b0207cc05f8b6a80bb27ec573822100060c0433483fd00f90036000800305ca0d2404a8099001a007c37c81690e8e152c84083c7071e02ac054805d00d102660008003012a1a8483a82e5069202b4006801f0dee21ac4e181690e8e152c84083c706ea0e3c055806901de36dc48840958002000c17283490391024e1328000812313e46dc408f809a1bc443689f7108a24f449a879707fa197c13a8a5e80a700041b7824b04b2094c029809280bb21b443589cf149a1a6402e406980020a141458087064601a476f901a810f097407c405d800203b40b480d1019601740984039800202041548038810b13a4079407d809a1bcc43689cf13f606bc28f406980021d1c172854b02d20a141458317078e00f40a382610196406c03e897280a7021c0c24023975e008a01bc0010446068c6cc4035832e1f9a019c0ef1231005e7b28000801b004400040038232000c00688eb1c9624f2001c00d00063b4c47588fd05421a84047400d801a000c081400d800223ac150800d122e000c76986a1002e17fc52488c10066270c3e8809521e2285405a403391fa23ac43e87eb21ce20ec71b826d04d1003600080170a1a292400186f510ee1d9c43689f711d623f476988c121ce38dc01a826d02e1000e0018118800f000427c8dad047a00340488084800723ac0298003000d00360008417005617d433d800d030e0682003c8eb00a6001c00b808d00661bd4436886b13ee270c01b891700d214140f0893c80670cd4059400d8002282c08d8622800f014c47580170bfe1a84006800701321bd443689cf13ee245c2bf883b1c4236a40958516800f000400b86f510d6270c04680070d2600cc014835d0106169c154807b0a5a103c8028fd50c261ba2019c0010e8e028420b840f0066401430c8fd50a46265a050c0010d0a061c05085af0a5502860008685030e188c0d98ed905850036000801700a623ac379886d10d6023401b80a10166245c27485f5001a19c40148027014a10841118ed50dd208bc802400d800217d434280b1001a10847eb84190932127c329816b203502c600085f5044602c4374802d052e40140d98bc1045e15ec0a240b38002093c0fa85f517ba0dbc0998439016502860b6801680a723ac379886d10d627dc4e187d1014202ec02990470b6e0a844ac8d6b122e1dec19b8a8881771bcc4358531012902c601585f51a8608a476a40a59fae0b5420c40a1800223ac00b84f91b5a36e401581b306b6022c04880010de621ac050808504790246000841519a602440c040a1800213e41718d810241022e00084f91b5a36e4015835b03661d1c342828b04ee08dc80282571faa022c2d7819114f2267c2928a6921de1b1204dc57f1b523884275822100fe12345834091832215ec57a403586f2393a00bc935002e0294050801711d6248c48b809b05420e0c37a8091006a21aa050c0170142029647580038006248a050c001002e07d41278e1111d6248c45586f512be324a038c23b0001005e08c8017126900de1c182a113861f440388bde802f005c29888eb122e1bd4436886b139e27dc04a84d7006e1d4415a409591d60e0c15089c30fa2411c038cd6b142a01c203fc04d1b5206bc6d340719b0e1e1201bc4eb0afe369c15280610015005e08c80710de621ac3e889c3006e23ac3a88053208e0a844ac85b7002d00de00084f90a62093c12d8f410a4e00dc0318cdd0562417c11d8ea51f42069c10085fd18fd01c608c86f310d623ac0388751012a0a841c1807e812b00044e184f91b5a23f4823893d05c61d1c09085b316721b84690407191d61bcc435887713861d9c2988071065a32e41c08b0b06f20e7425c82410f0901c6000824f04b600dc031822f0aa623f2026c2b3000301e408c88d701c6000447e404986962e5a01cc07b0c95000600080788063129405740158422096c191806306e5004e37a88750f1e21cc3b1886d13ee00e4009801501761c54082810914e1005643589c313de004c018801512d221ac4e188730ec60a444a9872d1bf2029200ac6f510ea1e3c2de8014808f24940be88ac8073199c1378713043a2fda018c66509a62b9c24589bc8043) (ReplayFast.packedGroup 6 0x1d9c00588ab1246245c27490cf004e161c04b84b511fa00c452f833f0ee61dbc3d382df106224d2018c00911561c3c1be81511279009e48b86f110da27dc4e790cf09d221ac4e1800306021c444fd80f7013a08845088c4f010a30d449e4005805600340048003060222ac48b86f310da21ac4e789f71026270c013857f09d6369c00b8da90e2233544348061067e1234012875b1f1a1cc44058799142a0012013c02b0de621b44fb800300fa08440138a5f0e220c942bd80bd0412096c035805500bd009e05980028017003435080270de621b44e789f7122e15fc2758da90e22088415a80171b4e33547248061091a090c00582a31ac100ae00180290012003448b802b073201f400b8037015e021c191805303ce012200bc6f110da27dc2bf80170e2100a61c6820901a9005e275857f00060c0437889fb160e21b4110848d00d1003600b800d001222ac4918ae70de6297c2bd886b064a29340be800300fa07d40468bd7196203c40184017926a000c0068ae70af61bcc43689f70e2600cc085884509f214340e780290b06005a014c9f70e260c942bd80030a62073c03e80bd0052129410485ef15e2196c02a829500bd00ce03e80dd01da02fa014c9f70e26042c422860b01463bcc05d875b09ee05cc4134017985a03fa006c611127a0034379886b002e00760808922802f1bcc43589c3000602ac32e801711fa0df439686931db2062c06480e0802f13e400180ab001201f4033802b051a037405f80df01fa03ec6b4840b08de0fac0e68195085e079c00e80eb17b207c2006c0271279002608c80090052000c040800d15ce15ec01c852f082e0262006c0810052000c03e8ae70af61bcc297886d07da27dc389832501ea063c1dd40098012005c4918917001a1bc443689f70f2e00a452f89cf1ae221ac52689c309d223f428285370f1a02da00bc017127900a60148009001a248c2da8c0880530024006801700ae248c48b86f109d223f4436886b13ee270c7248793127a199c3c681a88013000c00b805b0052010c0068ae70de615ec43689f70e260c94020807d04b60844004801f0562039c2f3849701d2034c01680c500ba0222014c0ad0006003400b805b0cba002402180330cca00a4379886d102600d44fd8221122e13ac0364035801a005c056857f0b06161409b870f123222e437a866704e621dc3ad87670f4200fa014c00300b61974021807d005200d407280d300ca0294311840d1fae333c039400980fa096c073800904a60c8c04c80d300ba081405083070182035c0ff85490c460f6c03940098422096c03e801f056200242f385e301d2124425d809901a600b401e80c500ba07ec05c823680b702d402d80a900822b9a05ac0a900b6005c4d0857f09d602b401986650cce1bd44fd886d102601b202dc003001a02cc5738017001a039c108825b000601f42bd801f0012179c2f18165092212ec04c802d007a07ec18d8f7d00be016c0c640b380fa197400a820300ea01ac0af40a9801a000c03e808101a2015c59b8c8f09f2060c2d18075016a028473780b3015204bc0a18d9d080e195432b86dd01b20b12081c07d03ea1ba2036c0ad151e041c012877310161e1c0eb806c80d717f41d0404d809a01aa07fc04d04e900061df800081fb0eac00040fb8762000207cc2fd000101de03b800080ab015400040f59cd20002079ca4900010196032800081b3036400040ed83c60002075c14b00010396608800081c7281c00040e18276000206fc25f0001037607d800081af052400040d584ce0002069d019000103464c18000819f062400040cd85a20002007c00f000101ce0398000819736b400040c78d3a000205fca75000102ee026902081732a4c00040b588960002059c1b7000102c681380008157214400040a99e6e0002052ce7b0001028677e8000813f04f4000409d809a3bea04cce03000102564338000811f2d84000408381060002040c08100010226169800080fb0a9c000406d809a01b203ac3510001019e1a4800080c70b2c000405d8366000202dc1a7000100d60d8800080570b8c000402985d2000200bc119000200d400182a70052005c2ff86a10056010c027c08d00020a9c2fa81cb204e056a021c00101023d6427c8363082e427a01ac003005200d404680010022088c58a4035800600a4379886b138600d439686930bea076c00a403580060dd400082a70032349c00a401780020ba40d88065002d00ae48b804d0de621b440989f7139e1d8400680ad00060c04275857f1c4236a411088fd1c92090c094848d090614746c280430d7d00a608c802b0d4200a401a402b8002003401580030102016c00082a71db20d442258a9304061cf4183815f009e0fa466d405b800202040018e110a5e01ec66e83df1baa333a02bc001049e07d4708402b806a00ac000800d006a02040008003054e1bcc43589c300ae3b642d385a306a2080c18d8307037a0c840dc8cdb01ea0b1202bc00300e203947a040418afe245a01ac001000601044fd8325003200d40114041800615ec011c001054e00640088022806b015c34e402b8d4200a605686f110da0ad448b402780060004153885100320044191802384460ae4057822901a5007e12d80748023000400c820b099e17f470186750751003608c800105ca000c1538349001a)) (q (ReplayFast.packedGroup 5 0x245c6d48e21044201fa006c07d044602c410581cb038e003c0478099060d001e00586f310ee1d9c43589c310da00042ff800d000e42f42dc85b70022004c4fb89cf11fe2464724857f1b5238840258cd48023003400586f310d6270c00390bd0b6e16e443b876700020044009c12511fa2b743c68f8d180225aa008c5f500063b9c39680130d262dba003c00d0de621b44fb89cf00060c041cc80070136245a003c0010006023c0058006801f17d433d83a88017003c00586f3000221b44fb89cf0012000c03e80111b520c940b180f8802713e40658090801f000400180f3001e013c48b400f922e000433880f3001600240018139039602c427c80cb019a024c02e80908017002c00183990d42000406186f310da27dc4e78003060215fc2758da901de2b9c66a8869091a0272005c9170002022c002c003011e013a000c1190002003c0058001000a143449e88c1009a24d2000c00b001a248c0008917002a23f400488ab000a1bc443689cf13ee433c49e88c11c7e004c02840158016000400689230de2000c014806710d6270c013857b015e088c5b484cf06ea0a3c3968693133500060058003000a003400080091156248c378886d13ee21ac4e188fd10e6217449e88c1126a197c4f780130ec900060fa807d00ce023408180011cde01aa006c00300fa0844006801504b602cc03a820315ce01ac2bd815f017a007c4b6805e801b1bc443689f7000601f40338029017a15ec388865d002a012410181e700d60b1a005c00d002e006400486f1001621ac45182071221006600180118032008c0088322802f0034007800300320054008c0750406031a007c00b122d00363508003000a003c379886b001a007403e81f5005e006404c8011018d00360078003000a01f427c80cb1736072c00b857b166e149c00685fd031a082c6b48063060d005e00280090272000c03e8ae713f6197419280fd1bfa0c1c008ce6f013d003e00280030052019c03e8017011a2f5c0108ba1007a0044573865d031601ec0078001012a037c73780490cae12ec1d64011800600a403e808d17ae008401e8ba1002215ec3a3801b00b201140868d1d0cee01da010c067019e0e3c08a4011800601f45eb8067001207d400c801102a6038c0534017800a000c00b8ae70cba008200bc57b002d008601d806f0e8e045a00bc4f90a62000c2938f4101062e6c0068bed0416033c5d0400d81da01c40168203025d002e275857f00060c04378801713f62c1c4368341067e273c4fb88131b4e1c4424680250eb6202c3cc8d8507a20082002c02b001a073c00480050de221b44358877108a273c4fb87d1149a) (q (ReplayFast.packedGroup 1 0x270c000800300fa001c0468a4b001a001406d90bc800b000c000807d000e0234525800d00161bcc4358a4d0012011c092886d13ee273c1808399000a) (ReplayFast.packedGroup 0 0x1e408c86f310d6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2446676 : (runProg 6 (evenMask 217) (s2446676,get4 s2446676 0) p2446676).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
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
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h28 h44 h51 h52 h53 h58 h59 h61 h63 h64 h91 h108 h112 h115 h122 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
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
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3927 u51 51) u115 115)
  have u66 := (R (R Z3928 u51 51) u115 115)
  have u3 := (R (R Z3967 u51 51) u115 115)
  have u67 := (R (R Z3968 u51 51) u115 115)
  have u8 := (R (R Z4003 u51 51) u115 115)
  have u72 := (R (R Z4004 u51 51) u115 115)
  have u117 := (R (R (R Z4153 u51 51) u53 53) u115 115)
  have good : Claims4 f s2446676 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3645,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u117 Z1037 117),(R Z1715 u2 2),Z2547⟩,⟨⟨Z463,Z3875,Z463,Z463⟩,Z1194,(R u6 Z1914 6),(R u117 Z2788 117)⟩,⟨⟨(R u6 Z644 6),Z4099,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1428,(R u121 Z2102 121),(R (R Z3099 u108 108) u122 122)⟩,⟨(R u65 Z826 65),(R u63 Z1544 63),Z2336,Z3386⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3716,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u6 Z1077 6),(R Z1745 u66 66),(R Z2591 u122 122)⟩,⟨⟨Z507,Z4020,Z507,Z507⟩,(R u57 (R u27 Z1229 27) 57),(R u70 Z1950 70),Z2859⟩,⟨⟨Z682,Z4125,Z682,Z682⟩,(R Z1479 u125 125),Z2150,(R (R Z3205 u122 122) u125 125)⟩,⟨Z872,(R Z1611 u64 64),Z2365,Z3472⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3763,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1120 7),Z1812,(R Z2697 u115 115)⟩,⟨⟨Z556,(R (R Z4042 u51 51) u115 115),Z556,Z556⟩,Z1301,(R u71 Z1994 71),Z2898⟩,⟨⟨(R u71 Z723 71),(R (R Z4156 u51 51) u115 115),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1497,(R Z2217 u108 108),(R u112 Z3307 112)⟩,⟨(R u27 Z900 27),Z1630,(R u112 Z2409 112),Z3546⟩⟩,⟨⟨⟨Z425,Z3833,Z425,Z425⟩,(R u71 Z1156 71),Z1852,Z2765⟩,⟨⟨Z609,Z4078,Z609,Z609⟩,(R (R (R u27 Z1347 27) u28 28) u59 59),(R u112 Z2051 112),(R u121 Z2938 121)⟩,⟨(R u112 Z775 112),Z1522,Z2306,Z3333⟩,⟨Z992,(R u65 Z1676 65),(R u112 Z2481 112),Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3663,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u117 Z1045 117),Z1722,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R Z471 u66 66),Z3879,(R Z471 u66 66),(R Z471 u66 66)⟩,Z1202,(R u6 Z1921 6),Z2793⟩,⟨⟨(R u6 Z651 6),Z4106,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1454 u61 61),(R u121 Z2109 121),(R Z3103 u108 108)⟩,⟨(R u65 Z835 65),(R u63 (R u27 Z1552 27) 63),Z2348,Z3417⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3724,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1093 70),(R (R Z1771 u3 3) u51 51),Z2685⟩,⟨⟨(R (R Z525 u67 67) u91 91),Z4025,(R (R Z525 u67 67) u91 91),(R (R Z525 u67 67) u91 91)⟩,(R u121 Z1251 121),(R u7 Z1965 7),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u7 Z694 7),Z4130,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1483,(R (R Z2166 u108 108) u122 122),(R u63 Z3231 63)⟩,⟨Z878,Z1616,(R u112 Z2369 112),Z3495⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3780,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u7 Z1127 7),Z1826,(R u117 Z2730 117)⟩,⟨⟨Z570,Z4049,Z570,Z570⟩,Z1309,(R u71 Z2002 71),Z2906⟩,⟨(R u71 Z730 71),Z1508,(R Z2221 u108 108),(R Z3312 u127 127)⟩,⟨(R (R (R Z948 u67 67) u91 91) u115 115),Z1637,(R u112 Z2415 112),Z3566⟩⟩,⟨⟨⟨Z437,Z3854,Z437,Z437⟩,Z1170,Z1880,Z2770⟩,⟨⟨Z616,Z4083,Z616,Z616⟩,Z1415,(R u57 Z2067 57),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨(R u112 Z784 112),Z1528,Z2313,Z3341⟩,⟨Z998,(R u65 Z1685 65),(R u112 Z2485 112),Z3613⟩⟩⟩,⟨⟨⟨⟨Z141,Z3696,Z141,Z141⟩,(R u6 Z1063 6),Z1730,Z2570⟩,⟨⟨(R u27 Z477 27),Z3883,(R u27 Z477 27),(R u27 Z477 27)⟩,(R Z1212 u72 72),(R u70 Z1935 70),Z2805⟩,⟨⟨(R u70 Z667 70),Z4113,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1462,Z2124,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨Z847,(R (R Z1582 u91 91) u127 127),(R u112 Z2356 112),Z3439⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3739,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u70 Z1100 70),Z1777,Z2689⟩,⟨⟨Z532,Z4030,Z532,Z532⟩,(R Z1263 u91 91),(R u7 Z1973 7),Z2887⟩,⟨⟨(R u7 Z701 7),Z4137,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1487,Z2170,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨Z886,Z1620,Z2380,Z3510⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3820,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u71 Z1142 71),Z1835,(R u117 Z2745 117)⟩,⟨⟨(R Z577 u108 108),Z4053,(R Z577 u108 108),(R Z577 u108 108)⟩,(R Z1319 u122 122),Z2011,Z2910⟩,⟨Z745,Z1512,Z2280,Z3320⟩,⟨Z952,(R u1 Z1647 1),(R u112 Z2464 112),Z3572⟩⟩,⟨⟨⟨Z448,Z3861,Z448,Z448⟩,Z1178,(R u117 Z1886 117),(R u117 Z2780 117)⟩,⟨⟨Z625,Z4088,Z625,Z625⟩,Z1419,(R u57 Z2076 57),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨(R u1 Z798 1),Z1532,(R Z2323 u125 125),Z3373⟩,⟨Z1002,Z1696,(R u57 Z2496 57),Z3619⟩⟩⟩,⟨⟨⟨⟨Z187,Z3710,Z187,Z187⟩,(R u6 Z1071 6),(R Z1741 u66 66),Z2583⟩,⟨⟨(R u27 Z490 27),Z4015,(R u27 Z490 27),(R u27 Z490 27)⟩,(R u57 (R u27 Z1220 27) 57),(R u70 Z1944 70),(R (R Z2829 u51 51) u53 53)⟩,⟨⟨(R u70 Z674 70),Z4119,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1471,(R (R Z2140 u44 44) u58 58),Z3198⟩,⟨Z860,Z1587,Z2360,Z3446⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3749,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1110,(R (R Z1797 u67 67) u115 115),Z2693⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z4037,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,(R (R Z1291 u28 28) u58 58),(R u7 Z1978 7),Z2891⟩,⟨⟨(R u71 Z714 71),Z4150,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1492,(R (R Z2194 u44 44) u59 59),Z3303⟩,⟨(R Z895 u66 66),Z1625,(R u63 Z2398 63),Z3521⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3827,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u71 Z1150 71),(R Z1847 u108 108),(R (R u117 Z2751 117) u125 125)⟩,⟨⟨Z590,Z4059,Z590,Z590⟩,(R u27 Z1339 27),Z2038,(R u57 Z2928 57)⟩,⟨Z768,Z1517,(R Z2301 u61 61),Z3325⟩,⟨(R (R Z977 u28 28) u52 52),Z1661,(R u112 Z2471 112),Z3578⟩⟩,⟨⟨⟨Z454,Z3866,Z454,Z454⟩,(R Z1187 u8 8),(R Z1900 u69 69),(R u117 Z2784 117)⟩,⟨⟨(R u6 Z635 6),Z4093,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1423 u91 91),(R u121 Z2093 121),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨(R u1 Z808 1),(R u63 Z1538 63),(R Z2328 u125 125),Z3380⟩,⟨Z1031,Z1704,(R u121 Z2523 121),Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3651,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u117 Z1039 117),(R Z1716 u2 2),Z2548⟩,⟨⟨Z466,Z3876,Z466,Z466⟩,Z1196,(R u6 Z1915 6),Z2790⟩,⟨⟨(R u6 Z647 6),Z4100,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1450 u61 61),(R u121 Z2104 121),(R Z3100 u122 122)⟩,⟨(R u65 Z828 65),(R u63 (R u27 Z1547 27) 63),Z2337,Z3388⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3718,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u70 Z1086 70),Z1746,(R Z2592 u122 122)⟩,⟨⟨Z513,Z4021,Z513,Z513⟩,(R u57 (R u27 Z1231 27) 57),(R u70 Z1951 70),Z2863⟩,⟨⟨Z686,(R (R Z4126 u51 51) u115 115),Z686,Z686⟩,(R Z1480 u125 125),Z2152,(R (R Z3206 u122 122) u125 125)⟩,⟨Z873,(R (R Z1612 u28 28) u64 64),(R u112 Z2366 112),Z3488⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3775,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1122 7),(R (R Z1820 u44 44) u52 52),(R Z2698 u115 115)⟩,⟨⟨Z559,Z4044,Z559,Z559⟩,Z1303,(R u71 Z1997 71),Z2901⟩,⟨⟨(R u71 Z726 71),Z4162,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1499,(R Z2218 u108 108),Z3308⟩,⟨(R u27 Z903 27),Z1634,(R u112 Z2410 112),Z3550⟩⟩,⟨⟨⟨Z431,Z3835,Z431,Z431⟩,Z1158,Z1863,Z2766⟩,⟨⟨Z610,Z4079,Z610,Z610⟩,Z1412,(R u112 Z2054 112),(R u121 Z2942 121)⟩,⟨Z777,Z1523,Z2307,Z3335⟩,⟨Z993,(R u65 Z1679 65),(R u112 (R Z2482 u108 108) 112),Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3670,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u117 Z1048 117),Z1724,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R Z472 u66 66),Z3880,(R Z472 u66 66),(R Z472 u66 66)⟩,Z1204,(R u6 Z1923 6),Z2794⟩,⟨⟨(R u6 Z653 6),(R (R Z4107 u51 51) u115 115),(R u6 Z653 6),(R u6 Z653 6)⟩,Z1456,Z2112,(R (R Z3104 u108 108) u122 122)⟩,⟨(R u65 Z837 65),(R u63 (R u27 Z1553 27) 63),(R Z2351 u48 48),Z3425⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3733,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1095 70),(R (R Z1772 u3 3) u51 51),Z2686⟩,⟨⟨(R (R Z526 u67 67) u91 91),(R (R Z4026 u51 51) u115 115),(R (R Z526 u67 67) u91 91),(R (R Z526 u67 67) u91 91)⟩,(R u121 Z1252 121),(R u7 Z1967 7),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u7 Z695 7),Z4133,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1484,(R (R Z2167 u108 108) u122 122),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨Z880,Z1617,(R u112 Z2371 112),Z3498⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3816,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1129 7),Z1828,(R u117 Z2736 117)⟩,⟨⟨Z574,Z4050,Z574,Z574⟩,Z1312,(R u71 Z2003 71),Z2907⟩,⟨(R u71 Z732 71),Z1509,Z2222,Z3317⟩,⟨(R (R (R Z949 u67 67) u91 91) u115 115),Z1638,Z2419,Z3568⟩⟩,⟨⟨⟨Z440,Z3858,Z440,Z440⟩,Z1172,(R u117 Z1881 117),Z2771⟩,⟨⟨Z618,(R (R Z4084 u51 51) u115 115),Z618,Z618⟩,Z1416,(R u57 Z2070 57),(R u121 Z3028 121)⟩,⟨(R Z786 u72 72),Z1529,Z2315,Z3351⟩,⟨Z999,Z1687,(R u112 (R Z2486 u108 108) 112),Z3614⟩⟩⟩,⟨⟨⟨⟨Z161,Z3703,Z161,Z161⟩,(R u6 Z1065 6),Z1731,Z2577⟩,⟨⟨Z478,Z3884,Z478,Z478⟩,(R Z1213 u72 72),(R u70 Z1938 70),Z2806⟩,⟨⟨(R u70 Z668 70),Z4114,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1465,Z2126,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨Z854,(R (R Z1583 u91 91) u127 127),(R u112 Z2357 112),Z3441⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3742,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u70 Z1102 70),Z1783,Z2690⟩,⟨⟨Z538,Z4032,Z538,Z538⟩,Z1269,(R u7 Z1974 7),Z2888⟩,⟨⟨(R u7 Z703 7),Z4138,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1488,Z2183,(R u63 (R (R Z3237 u59 59) u61 61) 63)⟩,⟨Z889,Z1621,Z2382,Z3512⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3823,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1144 71),Z1837,(R (R u117 Z2747 117) u125 125)⟩,⟨⟨(R Z578 u108 108),Z4054,(R Z578 u108 108),(R Z578 u108 108)⟩,(R Z1320 u122 122),Z2023,Z2911⟩,⟨Z751,Z1513,Z2283,Z3321⟩,⟨Z963,(R u1 Z1649 1),(R u112 Z2465 112),Z3574⟩⟩,⟨⟨⟨Z450,Z3862,Z450,Z450⟩,Z1181,(R u117 Z1890 117),(R u117 Z2781 117)⟩,⟨⟨(R Z627 u69 69),Z4090,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1420,(R u57 Z2081 57),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨(R u1 Z800 1),Z1533,(R Z2325 u125 125),Z3375⟩,⟨Z1003,Z1698,(R u57 Z2497 57),Z3620⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3712,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u6 Z1073 6),(R Z1742 u66 66),Z2586⟩,⟨⟨(R u27 Z493 27),Z4016,(R u27 Z493 27),(R u27 Z493 27)⟩,(R u57 Z1223 57),(R u70 Z1946 70),(R u117 Z2835 117)⟩,⟨⟨(R u70 Z676 70),Z4120,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1476 u125 125),(R (R Z2141 u44 44) u58 58),Z3199⟩,⟨Z863,Z1589,Z2361,Z3469⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3752,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1113 7),(R (R Z1798 u67 67) u115 115),(R Z2694 u115 115)⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z4038,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,(R (R Z1292 u28 28) u58 58),(R u71 Z1988 71),Z2892⟩,⟨⟨(R u71 Z717 71),Z4151,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1493,(R (R Z2195 u44 44) u59 59),(R u112 Z3304 112)⟩,⟨(R Z896 u66 66),Z1627,(R u63 Z2399 63),Z3522⟩⟩,⟨⟨⟨Z417,Z3828,Z417,Z417⟩,(R u71 Z1152 71),(R Z1849 u108 108),(R (R u117 Z2752 117) u125 125)⟩,⟨⟨Z599,Z4060,Z599,Z599⟩,(R (R (R u27 Z1344 27) u28 28) u59 59),(R u112 Z2042 112),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨(R u112 Z769 112),Z1518,(R Z2302 u61 61),Z3327⟩,⟨Z981,(R u65 Z1670 65),(R u112 Z2475 112),Z3579⟩⟩,⟨⟨⟨Z457,Z3868,Z457,Z457⟩,(R Z1189 u8 8),Z1905,(R u117 Z2785 117)⟩,⟨⟨(R u6 Z638 6),Z4095,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1424 u91 91),(R u121 Z2096 121),Z3083⟩,⟨(R u1 Z811 1),(R u27 Z1540 27),Z2329,Z3382⟩,⟨Z1032,Z1705,(R u121 (R u117 Z2531 117) 121),Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3656,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1041,Z1720,Z2551⟩,⟨⟨(R Z468 u66 66),Z3877,(R Z468 u66 66),(R Z468 u66 66)⟩,Z1198,(R u6 Z1918 6),Z2791⟩,⟨⟨(R u6 Z648 6),Z4102,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1451 u61 61),(R u121 Z2106 121),(R (R Z3101 u108 108) u122 122)⟩,⟨(R u65 Z830 65),(R u63 Z1549 63),Z2339,Z3390⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3719,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u70 Z1089 70),Z1751,(R Z2593 u122 122)⟩,⟨⟨(R (R Z521 u67 67) u91 91),Z4022,(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,(R u57 Z1234 57),Z1952,Z2869⟩,⟨⟨(R u7 Z688 7),Z4128,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1481,Z2161,(R (R Z3207 u122 122) u125 125)⟩,⟨Z875,(R (R Z1613 u28 28) u64 64),(R u112 Z2367 112),Z3489⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3776,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u7 Z1124 7),(R (R Z1823 u44 44) u52 52),(R u117 Z2727 117)⟩,⟨⟨Z565,Z4045,Z565,Z565⟩,Z1306,(R u71 Z1999 71),Z2902⟩,⟨⟨(R u71 Z727 71),Z4163,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1500,(R Z2219 u108 108),(R u112 Z3309 112)⟩,⟨(R (R Z921 u3 3) u51 51),Z1635,(R u112 Z2412 112),Z3563⟩⟩,⟨⟨⟨Z433,Z3837,Z433,Z433⟩,Z1163,(R (R Z1875 u5 5) u53 53),Z2767⟩,⟨⟨Z612,Z4080,Z612,Z612⟩,Z1413,(R Z2060 u72 72),(R u121 Z2943 121)⟩,⟨(R u112 Z778 112),Z1525,Z2309,Z3337⟩,⟨Z994,(R u65 Z1681 65),(R u112 (R Z2483 u108 108) 112),Z3599⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3689,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1051 u69 69),Z1725,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R Z473 u66 66),Z3881,(R Z473 u66 66),(R Z473 u66 66)⟩,Z1207,(R u6 Z1924 6),Z2796⟩,⟨⟨(R u70 Z661 70),Z4109,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1457,Z2117,Z3158⟩,⟨Z840,Z1562,(R Z2353 u48 48),Z3427⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3735,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u70 Z1097 70),Z1773,Z2687⟩,⟨⟨Z527,Z4028,Z527,Z527⟩,(R u121 Z1260 121),(R u7 Z1968 7),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u7 Z697 7),(R (R Z4134 u51 51) u115 115),(R u7 Z697 7),(R u7 Z697 7)⟩,Z1485,(R Z2168 u122 122),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨Z882,Z1618,Z2372,Z3501⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3817,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u7 Z1130 7),Z1831,(R u117 Z2739 117)⟩,⟨⟨(R Z575 u108 108),Z4051,(R Z575 u108 108),(R Z575 u108 108)⟩,(R Z1317 u122 122),(R u71 Z2004 71),Z2908⟩,⟨Z735,Z1510,Z2276,Z3318⟩,⟨(R (R (R Z950 u67 67) u91 91) u115 115),Z1639,Z2421,Z3569⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3859,(R Z442 u2 2),(R Z442 u2 2)⟩,Z1174,Z1883,(R Z2776 u53 53)⟩,⟨⟨Z619,Z4086,Z619,Z619⟩,Z1417,(R u57 Z2072 57),(R (R (R Z3050 u91 91) u115 115) u127 127)⟩,⟨Z792,Z1530,Z2317,Z3353⟩,⟨Z1000,Z1693,(R u112 (R Z2487 u108 108) 112),Z3615⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3707,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,(R u6 Z1067 6),Z1733,Z2579⟩,⟨⟨Z481,Z3885,Z481,Z481⟩,(R Z1214 u72 72),(R u70 Z1940 70),(R u63 Z2814 63)⟩,⟨⟨(R u70 Z670 70),Z4116,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1466,Z2135,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨Z856,(R (R Z1585 u91 91) u127 127),(R u112 Z2358 112),Z3443⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3743,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u70 Z1103 70),(R (R Z1795 u67 67) u115 115),Z2691⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z4034,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,Z1275,(R u7 Z1976 7),Z2889⟩,⟨⟨(R u7 Z704 7),(R (R Z4147 u51 51) u115 115),(R u7 Z704 7),(R u7 Z704 7)⟩,Z1490,(R (R Z2191 u44 44) u59 59),Z3301⟩,⟨(R Z892 u66 66),Z1623,(R u63 Z2394 63),Z3517⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3824,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u71 Z1146 71),Z1841,(R (R u117 Z2748 117) u125 125)⟩,⟨⟨(R Z579 u108 108),Z4056,(R Z579 u108 108),(R Z579 u108 108)⟩,(R Z1321 u122 122),(R (R Z2033 u8 8) u48 48),(R u57 Z2926 57)⟩,⟨(R (R Z761 u8 8) u48 48),Z1514,(R Z2297 u61 61),Z3323⟩,⟨(R (R Z973 u28 28) u52 52),(R u1 Z1650 1),(R u112 Z2469 112),Z3575⟩⟩,⟨⟨⟨Z451,Z3863,Z451,Z451⟩,(R Z1184 u8 8),(R u117 Z1892 117),(R u117 Z2782 117)⟩,⟨⟨(R Z628 u69 69),Z4091,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1421,(R u57 Z2083 57),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨(R u1 Z802 1),Z1534,(R Z2326 u125 125),Z3376⟩,⟨Z1004,Z1699,(R u121 (R u117 Z2519 117) 121),Z3623⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3713,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u6 Z1074 6),(R Z1743 u66 66),(R Z2588 u122 122)⟩,⟨⟨(R Z496 u3 3),Z4018,(R Z496 u3 3),(R Z496 u3 3)⟩,(R u57 Z1225 57),(R u70 Z1947 70),(R u117 Z2836 117)⟩,⟨⟨(R u70 Z677 70),Z4121,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1477 u125 125),(R Z2142 u58 58),Z3200⟩,⟨(R Z866 u2 2),(R (R Z1609 u28 28) u64 64),Z2362,Z3470⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3756,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u7 Z1116 7),Z1799,(R Z2695 u115 115)⟩,⟨⟨Z554,Z4039,Z554,Z554⟩,(R (R Z1293 u28 28) u58 58),(R u71 Z1991 71),Z2896⟩,⟨⟨(R u71 Z720 71),(R (R Z4154 u51 51) u115 115),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1494,(R Z2196 u59 59),Z3305⟩,⟨(R Z897 u66 66),Z1628,(R u63 Z2401 63),Z3524⟩⟩,⟨⟨⟨Z421,Z3829,Z421,Z421⟩,(R u71 Z1153 71),(R Z1850 u108 108),Z2753⟩,⟨⟨(R Z601 u5 5),Z4061,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R (R u27 Z1345 27) u28 28) u59 59),(R u112 Z2045 112),(R u121 Z2936 121)⟩,⟨Z771,Z1519,Z2303,Z3328⟩,⟨Z986,(R u65 Z1673 65),(R u112 Z2476 112),Z3589⟩⟩,⟨⟨⟨Z459,Z3873,Z459,Z459⟩,Z1191,(R u6 Z1909 6),(R u117 Z2786 117)⟩,⟨⟨(R u6 Z641 6),(R (R Z4096 u51 51) u115 115),(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1425 u91 91),(R u121 Z2098 121),Z3087⟩,⟨(R u65 Z821 65),(R u63 (R u27 Z1541 27) 63),Z2334,Z3384⟩,⟨(R u117 Z1034 117),Z1707,(R u121 (R u117 Z2532 117) 121),Z3642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3661,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u117 Z1043 117),Z1721,Z2560⟩,⟨⟨(R Z469 u66 66),Z3878,(R Z469 u66 66),(R Z469 u66 66)⟩,Z1200,(R u6 Z1920 6),Z2792⟩,⟨⟨(R u6 Z650 6),Z4103,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1453 u61 61),(R u121 Z2107 121),(R (R Z3102 u108 108) u122 122)⟩,⟨(R u65 Z832 65),(R u63 Z1550 63),Z2346,Z3415⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3722,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1091 70),(R (R Z1769 u3 3) u51 51),Z2684⟩,⟨⟨(R (R Z524 u67 67) u91 91),Z4023,(R (R Z524 u67 67) u91 91),(R (R Z524 u67 67) u91 91)⟩,(R u121 Z1249 121),Z1958,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u7 Z691 7),Z4129,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1482,(R (R Z2164 u108 108) u122 122),(R (R Z3209 u122 122) u125 125)⟩,⟨Z876,Z1614,(R u112 Z2368 112),Z3491⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3778,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1126 7),(R (R Z1825 u44 44) u52 52),(R u117 Z2729 117)⟩,⟨⟨Z567,Z4046,Z567,Z567⟩,Z1307,(R u71 Z2000 71),Z2904⟩,⟨⟨(R u71 Z729 71),Z4165,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1502,(R Z2220 u108 108),(R u112 Z3310 112)⟩,⟨Z925,Z1636,(R u112 Z2413 112),Z3564⟩⟩,⟨⟨⟨Z434,Z3839,Z434,Z434⟩,Z1168,Z1879,Z2768⟩,⟨⟨Z613,Z4081,Z613,Z613⟩,Z1414,Z2064,(R u121 Z2944 121)⟩,⟨(R u112 Z781 112),Z1526,Z2311,Z3339⟩,⟨Z996,(R u65 Z1682 65),(R u112 (R Z2484 u108 108) 112),Z3602⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3690,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z1057,Z1727,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z474,Z3882,Z474,Z474⟩,(R Z1210 u72 72),(R u6 Z1925 6),Z2797⟩,⟨⟨(R u70 Z664 70),Z4111,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1460,Z2122,Z3178⟩,⟨Z845,Z1563,(R Z2355 u48 48),Z3437⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3737,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1099 70),Z1774,Z2688⟩,⟨⟨Z528,Z4029,Z528,Z528⟩,(R u121 Z1261 121),(R u7 Z1971 7),Z2886⟩,⟨⟨(R u7 Z700 7),Z4136,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1486,(R (R Z2169 u108 108) u122 122),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,⟨Z884,Z1619,Z2374,Z3505⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3818,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u71 Z1139 71),Z1832,(R u117 Z2742 117)⟩,⟨⟨(R Z576 u108 108),Z4052,(R Z576 u108 108),(R Z576 u108 108)⟩,(R Z1318 u122 122),Z2005,Z2909⟩,⟨Z739,Z1511,Z2278,Z3319⟩,⟨Z951,Z1640,(R Z2434 u127 127),Z3570⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3860,(R Z443 u2 2),(R Z443 u2 2)⟩,Z1176,(R u117 Z1884 117),(R Z2777 u53 53)⟩,⟨⟨Z622,Z4087,Z622,Z622⟩,Z1418,(R u57 Z2074 57),Z3052⟩,⟨(R u1 Z795 1),Z1531,Z2320,Z3372⟩,⟨Z1001,Z1695,Z2488,Z3616⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z3708,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,(R u6 Z1069 6),Z1736,Z2580⟩,⟨⟨(R u27 Z484 27),Z3886,(R u27 Z484 27),(R u27 Z484 27)⟩,Z1216,(R u70 Z1941 70),(R u63 Z2815 63)⟩,⟨⟨(R u70 Z673 70),(R (R Z4117 u51 51) u115 115),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1468,(R (R Z2138 u44 44) u58 58),(R (R Z3182 u61 61) u64 64)⟩,⟨Z858,(R (R Z1586 u91 91) u127 127),(R u112 Z2359 112),Z3445⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3746,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1105,(R (R Z1796 u67 67) u115 115),Z2692⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z4035,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,Z1277,(R u7 Z1977 7),Z2890⟩,⟨⟨(R u7 Z706 7),Z4149,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1491,(R (R Z2193 u44 44) u59 59),(R u112 Z3302 112)⟩,⟨(R Z894 u66 66),Z1624,(R u63 Z2396 63),Z3519⟩⟩,⟨⟨⟨(R u65 Z409 65),Z3826,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u71 Z1148 71),(R Z1846 u108 108),(R (R u117 Z2750 117) u125 125)⟩,⟨⟨Z580,(R (R Z4057 u51 51) u115 115),Z580,Z580⟩,(R u27 Z1334 27),(R (R Z2035 u8 8) u48 48),(R u57 Z2927 57)⟩,⟨(R (R Z763 u8 8) u48 48),Z1516,(R Z2299 u61 61),Z3324⟩,⟨(R (R Z976 u28 28) u52 52),(R u1 Z1653 1),(R u112 Z2470 112),Z3577⟩⟩,⟨⟨⟨Z453,Z3864,Z453,Z453⟩,(R Z1186 u8 8),(R u117 Z1895 117),(R u117 Z2783 117)⟩,⟨⟨Z633,Z4092,Z633,Z633⟩,(R Z1422 u91 91),Z2086,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨(R u1 Z804 1),(R u27 Z1535 27),(R Z2327 u125 125),Z3378⟩,⟨(R (R Z1027 u5 5) u53 53),Z1701,(R u121 Z2522 121),Z3633⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3715,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u6 Z1076 6),(R Z1744 u66 66),(R Z2589 u122 122)⟩,⟨⟨Z504,Z4019,Z504,Z504⟩,(R u57 Z1226 57),(R u70 Z1949 70),(R (R Z2857 u115 115) u127 127)⟩,⟨⟨(R u70 Z679 70),Z4123,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1478 u125 125),(R (R Z2143 u44 44) u58 58),Z3204⟩,⟨(R Z868 u2 2),(R (R Z1610 u28 28) u64 64),Z2363,Z3471⟩⟩,⟨⟨⟨Z368,Z3757,Z368,Z368⟩,(R u7 Z1118 7),Z1803,(R Z2696 u115 115)⟩,⟨⟨Z555,Z4041,Z555,Z555⟩,(R (R Z1295 u28 28) u58 58),(R u71 Z1993 71),Z2897⟩,⟨⟨(R u71 Z721 71),(R (R Z4155 u51 51) u115 115),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1496,Z2214,(R u112 Z3306 112)⟩,⟨Z898,Z1629,(R Z2404 u48 48),Z3545⟩⟩,⟨⟨⟨Z424,Z3830,Z424,Z424⟩,(R u71 Z1155 71),(R Z1851 u108 108),Z2764⟩,⟨⟨(R Z602 u5 5),Z4077,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R (R u27 Z1346 27) u28 28) u59 59),(R u112 Z2048 112),(R u121 Z2937 121)⟩,⟨(R u112 Z772 112),Z1520,Z2304,Z3331⟩,⟨Z988,(R u65 Z1675 65),(R u112 Z2477 112),Z3591⟩⟩,⟨⟨⟨Z460,Z3874,Z460,Z460⟩,Z1193,(R u6 Z1912 6),(R u117 Z2787 117)⟩,⟨⟨(R u6 Z642 6),Z4098,(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1426 u91 91),(R u121 Z2100 121),Z3096⟩,⟨(R u65 Z824 65),(R u63 Z1543 63),Z2335,Z3385⟩,⟨Z1035,Z1710,Z2541,Z3644⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2446676 ok2446676)
