import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2223041 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3211601) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 125905692565667) (lf 4228341815) (lf 139103053717709)) (node (node (lf 1433735) (lf 14630469639) (lf 1433735) (lf 1433735)) (lf 102816082665643) (lf 127007083520195) (lf 1062977070778040484)) (node (node (lf 118208171548823) (lf 102266661453876) (lf 118208171548823) (lf 118208171548823)) (lf 97318323159184) (lf 14832738507) (lf 8389501029)) (node (node (lf 12684894365) (lf 16913465468) (lf 12684894365) (lf 12684894365)) (lf 136901614280857) (lf 122060287959190) (lf 16980484285))) (node (node (node (lf 1122437) (lf 1187973) (lf 1122437) (lf 1122437)) (lf 56628003266595) (lf 5570617411) (lf 122610245099679)) (node (node (lf 1543675923) (lf 12080021521) (lf 1543675923) (lf 1543675923)) (lf 3020251173) (lf 40136872591368) (lf 127008828350631)) (node (node (lf 88520954929301) (lf 126456051843126) (lf 88520954929301) (lf 88520954929301)) (lf 12550856883) (lf 16040730831) (lf 1135037413930598572)) (node (lf 12819095707) (lf 105015911276715) (lf 14564368537) (lf 3293449))) (node (node (node (lf 110512261243017) (lf 14362386518) (lf 110512261243017) (lf 110512261243017)) (lf 6715398561535624495238) (lf 55530505183301) (lf 6778806307)) (node (node (lf 46730922074131) (lf 15704342545) (lf 46730922074131) (lf 46730922074131)) (lf 15906218149) (lf 1663051) (lf 136904835670185)) (node (node (lf 50031738724379) (lf 125357748158536) (lf 50031738724379) (lf 50031738724379)) (lf 103916265447573) (lf 6107603027) (lf 7449927759)) (node (lf 3422855203) (lf 68723570860077) (lf 122610379350219) (lf 3244315))) (node (node (node (lf 1417349) (lf 10200743943) (lf 1417349) (lf 1417349)) (lf 128104984289445) (lf 8412634141899923931268) (lf 1876069)) (node (node (lf 7822122132367603810436) (lf 128653061865496) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 16040468655) (lf 129207314768067) (lf 131407411765419)) (node (node (lf 981886983818403986) (lf 16644751446) (lf 981886983818403986) (lf 981886983818403986)) (lf 105015777091735) (lf 119311307415701) (lf 679987)) (node (lf 8338730055520019054755) (lf 139100905971869) (lf 12839352759550854397980) (lf 3195179)))) (node (node (node (node (lf 1204359) (lf 3342685) (lf 1204359) (lf 1204359)) (lf 125906229469349) (lf 105015844192414) (lf 6376087639)) (node (node (lf 1695919) (lf 15435874311) (lf 1695919) (lf 1695919)) (lf 129205167038635) (lf 118211393151171) (lf 1892455)) (node (node (lf 118209782210711) (lf 119858847760436) (lf 118209782210711) (lf 118209782210711)) (lf 3557187619) (lf 14832738501) (lf 8389500973)) (node (lf 14832607389) (lf 1116994424494424216) (lf 14564384981) (lf 2064632))) (node (node (node (lf 73735) (lf 11275378728) (lf 73735) (lf 73735)) (lf 88859811084653856798556166) (lf 13624713411) (lf 1827025)) (node (node (lf 3422773267) (lf 12482723857) (lf 3422773267) (lf 3422773267)) (lf 7315267629) (lf 110514274869385) (lf 1044962122311188646)) (node (node (lf 88520954912905) (lf 109963645616186) (lf 88520954912905) (lf 88520954912905)) (lf 12550824083) (lf 14966972615) (lf 1957999)) (node (lf 14966841503) (lf 855787295844221098) (lf 16711885001) (lf 3260685))) (node (node (node (lf 237585) (lf 15301910628) (lf 237585) (lf 237585)) (lf 8486322024707295297670) (lf 97926681079912863791333380) (lf 7181459523)) (node (node (lf 46732801187861) (lf 16912449553) (lf 46732801187861) (lf 46732801187861)) (lf 3288719403) (lf 12175256455500821782594) (lf 1117020816129196200)) (node (node (lf 10404368998033204142098) (lf 138551887888456) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 846777897163571348) (lf 5839151171) (lf 131407344877774)) (node (lf 6644097059) (lf 8389107765) (lf 122060556427418) (lf 3211553))) (node (node (node (lf 1679533) (lf 12080021511) (lf 1679533) (lf 1679533)) (lf 6789194545579406164104) (lf 1630279) (lf 55531914428452)) (node (node (lf 30238247673875) (lf 100066832859176) (lf 30238247673875) (lf 30238247673875)) (lf 12819226791) (lf 1679437) (lf 1071986469458493610)) (node (node (lf 6241361947) (lf 128657491050586) (lf 6241361947) (lf 6241361947)) (lf 855785096552530070) (lf 118761551593620) (lf 16712016089)) (node (lf 55528894275619) (lf 1135011022429847708) (lf 16980353243) (lf 3277117)))) (node (node (node (node (lf 1597587) (lf 3285391) (lf 1597587) (lf 1597587)) (lf 8412526037914533249156) (lf 4161241120) (lf 6376054863)) (node (node (lf 270353) (lf 2031623) (lf 270353) (lf 270353)) (lf 129205167022243) (lf 7896134315035445444742) (lf 56631426072614)) (node (node (lf 7896026205551489900678) (lf 16644472884) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 3691405331) (lf 1695823) (lf 139104127639781)) (node (lf 2214846487) (lf 279256166205636634) (lf 14564384969) (lf 3219847))) (node (node (node (lf 1122439) (lf 12214902838) (lf 1122439) (lf 1122439)) (lf 127004935774371) (lf 15235375299) (lf 1810593)) (node (node (lf 10403094675) (lf 14228267092) (lf 10403094675) (lf 10403094675)) (lf 11879686315) (lf 119310502109321) (lf 128108608659657)) (node (node (lf 7969714099905612644488) (lf 125356808634426) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 33538661834773) (lf 1712209) (lf 909415)) (node (lf 2214830105) (lf 855786745484361882) (lf 1794139) (lf 3211535))) (node (node (node (lf 630789) (lf 15704563818) (lf 630789) (lf 630789)) (lf 22542538801160) (lf 117111747289283) (lf 15369789635)) (node (node (lf 99516339626131) (lf 100065759117336) (lf 99516339626131) (lf 99516339626131)) (lf 3154468903) (lf 120410416455883) (lf 495455339820105802)) (node (node (lf 120407060603027) (lf 126458065109076) (lf 120407060603027) (lf 120407060603027)) (lf 1499191) (lf 1744981) (lf 7449976881)) (node (lf 11476967587) (lf 68723570810909) (lf 1810525) (lf 3227941))) (node (node (node (lf 647185) (lf 12482723847) (lf 647185) (lf 647185)) (lf 8560118009301034107016) (lf 56630151028807) (lf 128108474425541)) (node (node (lf 47832447000599) (lf 117659019165736) (lf 47832447000599) (lf 47832447000599)) (lf 1450033) (lf 5436448837) (lf 7315742821)) (node (node (lf 4093878293) (lf 128658162139236) (lf 4093878293) (lf 4093878293)) (lf 101717107974313) (lf 47834326425623) (lf 136904768684216)) (node (lf 55528894341157) (lf 4228341807) (lf 121510733455517) (lf 3162439)))) (node (node (node (node (lf 73733) (lf 1105925) (lf 73733) (lf 73733)) (lf 56627600613411) (lf 1597507) (lf 14967070879)) (node (node (lf 1319057) (lf 10200743953) (lf 1319057) (lf 1319057)) (lf 1053944578930204834) (lf 1646665) (lf 128108608643239)) (node (node (lf 18143619768329) (lf 116560447045686) (lf 18143619768329) (lf 18143619768329)) (lf 12282405043) (lf 5302214727) (lf 139104127639725)) (node (lf 10805829787) (lf 105016045559963) (lf 119311441666201) (lf 3326211))) (node (node (node (lf 1122313) (lf 13422862408) (lf 1122313) (lf 1122313)) (lf 100617059360931) (lf 55530236715075) (lf 1859683)) (node (node (lf 12013756563) (lf 15301640209) (lf 12013756563) (lf 12013756563)) (lf 11879686309) (lf 8560226109437932765320) (lf 128108608430249)) (node (node (lf 7969822190145161560200) (lf 138550948364346) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 29140413874196) (lf 14027448521) (lf 909359)) (node (lf 725166411895472272) (lf 4094124061) (lf 423388948615282762) (lf 3326223))) (node (node (node (lf 1286289) (lf 16912523388) (lf 1286289) (lf 1286289)) (lf 128104447402149) (lf 125907840344261) (lf 15504007331)) (node (node (lf 117108525703317) (lf 117657945423896) (lf 117108525703317) (lf 117108525703317)) (lf 4058562945784431853606) (lf 129207314784459) (lf 131407546245323)) (node (node (lf 120409073901723) (lf 119861129461846) (lf 120409073901723) (lf 120409073901723)) (lf 34088551759894) (lf 50583239802900) (lf 7382630448)) (node (lf 12013854883) (lf 139100906021045) (lf 68725718605901) (lf 3211559))) (node (node (node (lf 1302673) (lf 14227767303) (lf 1302673) (lf 1302673)) (lf 58827831894059) (lf 98530627489893313900199942) (lf 130307766132901)) (node (node (lf 47832447049751) (lf 128654135607336) (lf 47832447049751) (lf 47832447049751)) (lf 401449) (lf 7315497029) (lf 68726792478821)) (node (node (lf 10537361557) (lf 16644882534) (lf 10537361557) (lf 10537361557)) (lf 136901614297257) (lf 51682885550102) (lf 8389492796)) (node (lf 95119098552483) (lf 4228309023) (lf 16980353237) (lf 3195211))))) (node (node (node (node (node (lf 1204357) (lf 3244369) (lf 1204357) (lf 1204357)) (lf 125906229436579) (lf 105015911309487) (lf 139103053717661)) (node (node (lf 1695879) (lf 14630838362) (lf 1695879) (lf 1695879)) (lf 129204361732267) (lf 118211393167559) (lf 1044961022799544484)) (node (node (lf 118209782161559) (lf 109963242962996) (lf 118209782161559) (lf 118209782161559)) (lf 1466419) (lf 15906480331) (lf 7315693645)) (node (lf 14832378013) (lf 136901614182553) (lf 118761685827734) (lf 16980353213))) (node (node (node (lf 1220741) (lf 10200743941) (lf 1220741) (lf 1220741)) (lf 56628540137507) (lf 6644392003) (lf 1004422578034032798)) (node (node (lf 1812111379) (lf 12080783412) (lf 1812111379) (lf 1812111379)) (lf 4094009387) (lf 43985364615176) (lf 131407143297191)) (node (node (lf 101715094462613) (lf 128655075131446) (lf 101715094462613) (lf 101715094462613)) (lf 12282388643) (lf 13893198023) (lf 1067481769849749676)) (node (lf 14966579355) (lf 105015911276699) (lf 136903762026697) (lf 3178765))) (node (node (node (lf 6198790635083801870468) (lf 14630469637) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 8486285992611741450374) (lf 55531042054213) (lf 7181492323)) (node (node (lf 46732801122323) (lf 15704662122) (lf 46732801122323) (lf 46732801122323)) (lf 15906349229) (lf 58829979623499) (lf 1117020816129425608)) (node (node (lf 50031738740763) (lf 126457259802696) (lf 50031738740763) (lf 50031738740763)) (lf 101716973625493) (lf 5704933443) (lf 7449927727)) (node (lf 6644080675) (lf 68723570860061) (lf 121510733373595) (lf 3277083))) (node (node (node (lf 1679493) (lf 10201653272) (lf 1679493) (lf 1679493)) (lf 128105521160357) (lf 8412670170696942895236) (lf 59930162520101)) (node (node (lf 7822230220957683957892) (lf 16644243480) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 11745452199) (lf 981897982156300482) (lf 129207851638955)) (node (node (lf 1286173) (lf 138552827412566) (lf 1286173) (lf 1286173)) (lf 101717107859607) (lf 121510330671253) (lf 6577340466)) (node (lf 1351717) (lf 851282596235411612) (lf 12839492372788972978204) (lf 3244331)))) (node (node (node (node (lf 1335431) (lf 3318163) (lf 1335431) (lf 1335431)) (lf 125906229502117) (lf 105015844126878) (lf 52232909938719)) (node (node (lf 927837191354318982) (lf 15436144742) (lf 927837191354318982) (lf 927837191354318982)) (lf 102816082649251) (lf 127007486173379) (lf 56631493189671)) (node (node (lf 6715326495144419672198) (lf 125356405981236) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 3557187603) (lf 15906480325) (lf 68726792429645)) (node (lf 8117414157133615939732) (lf 1531963) (lf 119311441764553) (lf 3162371))) (node (node (node (lf 188423) (lf 12080021509) (lf 188423) (lf 188423)) (lf 88859811120685952352403462) (lf 15235326147) (lf 1826977)) (node (node (lf 5570256915) (lf 12483436602) (lf 5570256915) (lf 5570256915)) (lf 4094009381) (lf 128107668906183) (lf 1071984270166769830)) (node (node (lf 101715631349909) (lf 116560715481146) (lf 101715631349909) (lf 101715631349909)) (lf 6863008549520194945170) (lf 16040714439) (lf 7449960551)) (node (lf 8191210140627843104918) (lf 855787295844221082) (lf 14564270233) (lf 3293453))) (node (node (node (lf 368657) (lf 15435874309) (lf 368657) (lf 368657)) (lf 1384489) (lf 112713432342723) (lf 7181459491)) (node (node (lf 83418980732527781374738436) (lf 16912621692) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 3288719399) (lf 12175328513094859710530) (lf 1117020815994978472)) (node (node (lf 102815008792731) (lf 117661971955796) (lf 102815008792731) (lf 102815008792731)) (lf 828761849185206420) (lf 5839151123) (lf 131407344877742)) (node (lf 3422904355) (lf 8389107757) (lf 999920078253801626) (lf 3277089))) (node (node (node (lf 918828892453732484) (lf 12080701492) (lf 918828892453732484) (lf 918828892453732484)) (lf 8560081976655523119240) (lf 47833655337027) (lf 486444291670442020)) (node (node (lf 47830433718291) (lf 102265856147496) (lf 47830433718291) (lf 47830433718291)) (lf 16040452263) (lf 5167996997) (lf 1062978719843958954)) (node (node (lf 2214830101) (lf 16644784218) (lf 2214830101) (lf 2214830101)) (lf 828762948696850582) (lf 120960574849172) (lf 16712016057)) (node (lf 29140078370853) (lf 1135011022027194524) (lf 14832853149) (lf 3350935)))) (node (node (node (node (lf 1597603) (lf 3252619) (lf 1597603) (lf 1597603)) (lf 8412526040113556504708) (lf 34088887386144) (lf 6376054815)) (node (node (lf 401425) (lf 2031751) (lf 401425) (lf 401425)) (lf 837765199746654370) (lf 8486430125394151096454) (lf 60480052314150)) (node (node (lf 7896026205551422750854) (lf 138550545711156) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 3959840803) (lf 5436465227) (lf 130307900350669)) (node (lf 4228128799) (lf 279256166205571098) (lf 16711885015) (lf 3227907))) (node (node (node (lf 1237127) (lf 12482723845) (lf 1237127) (lf 1237127)) (lf 100617059377319) (lf 1017924579749298371) (lf 1777873)) (node (node (lf 12013707411) (lf 14362001425) (lf 12013707411) (lf 12013707411)) (lf 11611234469) (lf 128106595131529) (lf 128108608659625)) (node (node (lf 7969822190145161576596) (lf 126456320278586) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 29140480991253) (lf 5436465225) (lf 7449927759)) (node (lf 10625473221738958618640) (lf 1548349) (lf 51133398278219) (lf 3244303))) (node (node (node (lf 368669) (lf 2031621) (lf 368669) (lf 368669)) (lf 26391030841352) (lf 125907840311491) (lf 15369789603)) (node (node (lf 117108525670547) (lf 102264782405656) (lf 117108525670547) (lf 117108525670547)) (lf 4228243495) (lf 129206509478091) (lf 495455339820105770)) (node (node (lf 120409073885339) (lf 128657088397396) (lf 120409073885339) (lf 120409073885339)) (lf 34088551858214) (lf 51132995624981) (lf 7382859856)) (node (lf 12013838499) (lf 95509714816837451367415836) (lf 51133398294605) (lf 3309861))) (node (node (node (lf 385055) (lf 12483354682) (lf 385055) (lf 385055)) (lf 1400875) (lf 56630687899719) (lf 128108474425509)) (node (node (lf 30238650327059) (lf 119858042454056) (lf 30238650327059) (lf 30238650327059)) (lf 401455) (lf 6241787981) (lf 8389501035)) (node (node (lf 6241361941) (lf 16644866148) (lf 6241361941) (lf 6241361941)) (lf 101717107974297) (lf 51682885648454) (lf 2072701)) (node (lf 88253503491431971867082756) (lf 4228341791) (lf 139103053766861) (lf 3211591)))) (node (node (node (node (lf 172037) (lf 1089543) (lf 172037) (lf 172037)) (lf 30239724216359) (lf 4765294659) (lf 14967038159)) (node (node (lf 1450129) (lf 10201735192) (lf 1450129) (lf 1450129)) (lf 1053944579064422562) (lf 44535120453701) (lf 131407277777063)) (node (node (lf 13745371906056) (lf 117659958689846) (lf 13745371906056) (lf 13745371906056)) (lf 12550840499) (lf 6375989319) (lf 139104127590605)) (node (lf 10805829783) (lf 103916399648939) (lf 136903762043033) (lf 3350935))) (node (node (node (lf 40134926082057) (lf 14227767301) (lf 40134926082057) (lf 40134926082057)) (lf 127005338427555) (lf 55530505150531) (lf 6913040483)) (node (node (lf 801725406134829203) (lf 15302008932) (lf 801725406134829203) (lf 801725406134829203)) (lf 12685025453) (lf 8560262138234951729288) (lf 136904835899593)) (node (node (lf 1269787) (lf 116561655005256) (lf 1269787) (lf 1269787)) (lf 270245118056103956) (lf 14027432137) (lf 7449960551)) (node (lf 1335331) (lf 8389107771) (lf 423388948615282714) (lf 3277077))) (node (node (node (lf 1417361) (lf 1187847) (lf 1417361) (lf 1417361)) (lf 101716168335497) (lf 125908377215173) (lf 15772442819)) (node (node (lf 117110136316053) (lf 119856968712216) (lf 117110136316053) (lf 117110136316053)) (lf 11879702699) (lf 120410416439491) (lf 131407546245291)) (node (node (lf 120409073868947) (lf 125358687682646) (lf 120409073868947) (lf 120409073868947)) (lf 279253416822489110) (lf 46734747664404) (lf 7248412720)) (node (lf 15235080355) (lf 139100906021037) (lf 68725718605853) (lf 3227943))) (node (node (node (lf 1433745) (lf 14228185172) (lf 1433745) (lf 1433745)) (lf 58827831861283) (lf 98531217785703672605851654) (lf 128108474179749)) (node (node (lf 100615582834835) (lf 16644374568) (lf 100615582834835) (lf 100615582834835)) (lf 97318524526761) (lf 7315628109) (lf 59930565189709)) (node (node (lf 12684861595) (lf 138553901154406) (lf 12684861595) (lf 12684861595)) (lf 136901614297241) (lf 423386199232135190) (lf 8389361724)) (node (lf 99517145063587) (lf 516151) (lf 14832803997) (lf 3244363))))) (node (node (node (node (node (lf 1335429) (lf 3342673) (lf 1335429) (lf 1335429)) (lf 99517413531813) (lf 105015911309471) (lf 9298154428528259072156)) (node (node (lf 1433759) (lf 15301640199) (lf 1433759) (lf 1433759)) (lf 102815948431523) (lf 127007486189767) (lf 1062975421309026468)) (node (node (lf 118208171532435) (lf 116560312827956) (lf 118208171532435) (lf 118208171532435)) (lf 3691421747) (lf 14027432133) (lf 7315693613)) (node (lf 12684861589) (lf 833265998702641304) (lf 999917878962077846) (lf 139104060407996))) (node (node (node (lf 1351813) (lf 10201636888) (lf 1351813) (lf 1351813)) (lf 56628540203047) (lf 3615931174303144902723) (lf 1827037)) (node (node (lf 3422724115) (lf 12214255633) (lf 3422724115) (lf 3422724115)) (lf 7315234859) (lf 114912455614661) (lf 1071984270166999238)) (node (node (lf 101715631349911) (lf 16644489270) (lf 101715631349911) (lf 101715631349911)) (lf 12282388627) (lf 14966972619) (lf 1135037413930401964)) (node (lf 12819095703) (lf 105015911211163) (lf 119311307448473) (lf 3195149))) (node (node (node (lf 7379382255801213173892) (lf 14630821978) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 8486322021408760414342) (lf 55531042086981) (lf 6913024067)) (node (node (lf 46731190542357) (lf 2031633) (lf 46731190542357) (lf 46731190542357)) (lf 8707709976289488486564) (lf 58829979639883) (lf 1117020816129425576)) (node (node (lf 50031738707987) (lf 128656283091016) (lf 50031738707987) (lf 50031738707987)) (lf 103915996881045) (lf 5704933395) (lf 131407411994831)) (node (lf 2886000675) (lf 4094074925) (lf 122610245001371) (lf 3293467))) (node (node (node (lf 1417373) (lf 11274616839) (lf 1417373) (lf 1417373)) (lf 128104447385737) (lf 8412670172895966150788) (lf 59380406698052)) (node (node (lf 7822230220957885309060) (lf 138548666662936) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 12819226795) (lf 1053955576194228418) (lf 1071986469458690250)) (node (node (lf 2214830107) (lf 125358956118106) (lf 2214830107) (lf 2214830107)) (lf 105015642742935) (lf 120960776315076) (lf 1859763)) (node (lf 29139809902627) (lf 1135011022429913260) (lf 14832853205) (lf 3309867)))) (node (node (node (node (lf 1597575) (lf 3195245) (lf 1597575) (lf 1597575)) (lf 6641602578041397330052) (lf 105015575691422) (lf 6376087631)) (node (node (lf 1187857) (lf 15704342535) (lf 1187857) (lf 1187857)) (lf 129204361715875) (lf 127008023044291) (lf 60480052543558)) (node (node (lf 7895918115861830975622) (lf 126455917625396) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 3959873587) (lf 15906611405) (lf 68726792429613)) (node (lf 1302559) (lf 33539064487979) (lf 136903762043093) (lf 3187075))) (node (node (node (lf 319495) (lf 12080685108) (lf 319495) (lf 319495)) (lf 96218610196643) (lf 13624729795) (lf 1810649)) (node (node (lf 3025491222364862709779) (lf 13422960712) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 7315234853) (lf 128107132035269) (lf 1071983720075411622)) (node (node (lf 119307280490633) (lf 117660227125306) (lf 119307280490633) (lf 119307280490633)) (lf 1482805) (lf 16040845519) (lf 909419)) (node (lf 1318945) (lf 855787295844155546) (lf 16711884953) (lf 3326221))) (node (node (node (lf 630801) (lf 15436128358) (lf 630801) (lf 630801)) (lf 26940786663461) (lf 117111478853827) (lf 15504023779)) (node (node (lf 99516071190675) (lf 92369177608216) (lf 99516071190675) (lf 99516071190675)) (lf 4228259887) (lf 12175328519692063703115) (lf 1925227)) (node (node (lf 120407194837147) (lf 119860995244116) (lf 120407194837147) (lf 120407194837147)) (lf 846776247694688404) (lf 6107586627) (lf 131407344681134)) (node (lf 6644129827) (lf 8389107741) (lf 120960977551514) (lf 3178789))) (node (node (node (lf 253969) (lf 12214255623) (lf 253969) (lf 253969)) (lf 8560118005452542083208) (lf 56629748359235) (lf 59380406452260)) (node (node (lf 30238650343447) (lf 109962437656616) (lf 30238650343447) (lf 30238650343447)) (lf 16040583343) (lf 6241755211) (lf 1071985919098699946)) (node (node (lf 4093911069) (lf 138553095848026) (lf 4093911069) (lf 4093911069)) (lf 855785096552431766) (lf 990910679573102740) (lf 16711884985)) (node (lf 55528357437477) (lf 1564735) (lf 121510733455565) (lf 3178821)))) (node (node (node (node (lf 873787397950718084) (lf 3187075) (lf 873787397950718084) (lf 873787397950718084)) (lf 1368103) (lf 4161142816) (lf 14967070935)) (node (node (lf 663569) (lf 16912449543) (lf 663569) (lf 663569)) (lf 1053937981860438178) (lf 8486466157489772093574) (lf 495452590436827174)) (node (node (lf 1253401) (lf 102266795671606) (lf 1253401) (lf 1253401)) (lf 3959840787) (lf 5436465223) (lf 130307900350637)) (node (lf 2080595991) (lf 105016045559987) (lf 14564384921) (lf 3260675))) (node (node (node (lf 1368199) (lf 12483338298) (lf 1368199) (lf 1368199)) (lf 127005338443943) (lf 1613893) (lf 1712289)) (node (node (lf 10403111059) (lf 14362484822) (lf 10403111059) (lf 10403111059)) (lf 12684992683) (lf 8560262142083443769540) (lf 136904835915977)) (node (node (lf 7969822186296669536392) (lf 128655343566906) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 32988906012708) (lf 5436448841) (lf 7449927727)) (node (lf 10805829785) (lf 4094124085) (lf 51133398278171) (lf 3260687))) (node (node (node (lf 630829) (lf 2031749) (lf 630829) (lf 630829)) (lf 26391030824968) (lf 125908377182403) (lf 15772475619)) (node (node (lf 117110136283283) (lf 109961363914776) (lf 117110136283283) (lf 117110136283283)) (lf 7449468967) (lf 120410282221763) (lf 495455339819909162)) (node (node (lf 102815008776339) (lf 16644735060) (lf 102815008776339) (lf 102815008776339)) (lf 34088551858198) (lf 46734814781461) (lf 7382859824)) (node (lf 15235063971) (lf 103916399665325) (lf 68725718605909) (lf 3326245))) (node (node (node (lf 647215) (lf 13422362631) (lf 647215) (lf 647215)) (lf 32438747504683) (lf 56630687883331) (lf 130307497681093)) (node (node (lf 47830836371475) (lf 125355600674856) (lf 47830836371475) (lf 47830836371475)) (lf 3288703017) (lf 7315529805) (lf 7315742797)) (node (node (lf 6241624093) (lf 138553766936676) (lf 6241624093) (lf 6241624093)) (lf 136901614297269) (lf 51682885648406) (lf 68726792364093)) (node (lf 88255274378863047984037892) (lf 516155) (lf 139103053766813) (lf 3342663)))) (node (node (node (node (lf 303109) (lf 1187845) (lf 303109) (lf 303109)) (lf 56628003282983) (lf 5033730115) (lf 14967038111)) (node (node (lf 1712273) (lf 11274616849) (lf 1712273) (lf 1712273)) (lf 1417261) (lf 44535120453641) (lf 128108608413863)) (node (node (lf 17593863946248) (lf 119858981978166) (lf 17593863946248) (lf 17593863946248)) (lf 12148170915) (lf 14027448523) (lf 139104127590573)) (node (lf 12819112095) (lf 103916399648923) (lf 14564368585) (lf 3178761))) (node (node (node (lf 79790579942186610048679940) (lf 14228168788) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 127005875298467) (lf 55531042021443) (lf 7181475939)) (node (node (lf 1220629) (lf 15435874321) (lf 1220629) (lf 1220629)) (lf 15906250925) (lf 8560262142083443769480) (lf 136904835899561)) (node (node (lf 32437673631771) (lf 117661166649416) (lf 32437673631771) (lf 32437673631771)) (lf 32988905898004) (lf 941365585509941392) (lf 61030076833871)) (node (lf 2617548835) (lf 33539064504349) (lf 414381199000682522) (lf 3162395))) (node (node (node (lf 1679505) (lf 1105937) (lf 1679505) (lf 1679505)) (lf 128105521160359) (lf 125908377247941) (lf 15772442787)) (node (node (lf 117110136348821) (lf 125354526933016) (lf 117110136348821) (lf 117110136348821)) (lf 11879702695) (lf 129206509461699) (lf 130307900137643)) (node (node (lf 837756402579759250) (lf 126458199326806) (lf 837756402579759250) (lf 837756402579759250)) (lf 101717107957911) (lf 414377900465750036) (lf 811091)) (node (lf 12013887651) (lf 139100906021021) (lf 68725718556749) (lf 3309863))) (node (node (node (lf 1695889) (lf 14362001415) (lf 1695889) (lf 1695889)) (lf 10994520702001000833058) (lf 113812943986883) (lf 130307497435301)) (node (node (lf 118207768879251) (lf 138549740404776) (lf 118207768879251) (lf 118207768879251)) (lf 97318457409680) (lf 3984911095072614334532) (lf 68726792478797)) (node (node (lf 14832345243) (lf 16644915306) (lf 14832345243) (lf 14832345243)) (lf 101716973658265) (lf 122609976533143) (lf 68726725247036)) (node (lf 125905424130211) (lf 516143) (lf 16980353229) (lf 3293515))))) (node (node (node (node (node (lf 1597573) (lf 3277149) (lf 1597573) (lf 1597573)) (lf 125905692598437) (lf 105015844192430) (lf 1826911)) (node (node (lf 1695903) (lf 15301927012) (lf 1695903) (lf 1695903)) (lf 129204227498147) (lf 127008023060679) (lf 1062977070777794724)) (node (node (lf 118209782145171) (lf 117659824472116) (lf 118209782145171) (lf 118209782145171)) (lf 3959857203) (lf 15906513101) (lf 8389501005)) (node (lf 14832345237) (lf 1116994424628641944) (lf 122060220711062) (lf 2072825))) (node (node (node (lf 1613957) (lf 11274616837) (lf 1613957) (lf 1613957)) (lf 88858040197222780681601030) (lf 13356277955) (lf 1827033)) (node (node (lf 1812127763) (lf 12215001142) (lf 1812127763) (lf 1812127763)) (lf 3288703013) (lf 128106595147973) (lf 1071984270166999206)) (node (node (lf 101715094462601) (lf 138550679928886) (lf 101715094462601) (lf 101715094462601)) (lf 12550824099) (lf 16040714443) (lf 1135037413527748780)) (node (lf 14966579351) (lf 102816351084699) (lf 136903762026649) (lf 3244301))) (node (node (node (lf 7379454313395251101828) (lf 15301640197) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 8486322024707362447494) (lf 97926090784102505085681668) (lf 6913024035)) (node (node (lf 46732801155093) (lf 2031761) (lf 46732801155093) (lf 46732801155093)) (lf 1433647) (lf 58829979607107) (lf 1049465172316979368)) (node (node (lf 10404224882845128286226) (lf 16644636744) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 846777897163571364) (lf 6107619411) (lf 131407411994799)) (node (lf 3422871587) (lf 4094074909) (lf 122060556427466) (lf 3178785))) (node (node (node (lf 1679517) (lf 11275395112) (lf 1679517) (lf 1679517)) (lf 128105521225897) (lf 8412670172896167501956) (lf 59380406698020)) (node (node (lf 1237015) (lf 98967321215016) (lf 1237015) (lf 1237015)) (lf 16040452267) (lf 1053962173398212802) (lf 1071986469458690218)) (node (node (lf 1946378261) (lf 126458467762266) (lf 1946378261) (lf 1946378261)) (lf 855785096552530086) (lf 120960776315028) (lf 1851570)) (node (lf 55528088969251) (lf 1135011022429913244) (lf 14832853197) (lf 3277107)))) (node (node (node (node (lf 1335443) (lf 3309933) (lf 1335443) (lf 1335443)) (lf 8412490009117514285188) (lf 4161241136) (lf 6376087583)) (node (node (lf 139273) (lf 15704580202) (lf 139273) (lf 139273)) (lf 129205167055019) (lf 127008023109831) (lf 60480052543526)) (node (node (lf 7896026202252887867526) (lf 128654940913716) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 3691405347) (lf 8707854109071898132676) (lf 110016824868412175078228012)) (node (lf 2214846491) (lf 279256166205636650) (lf 119311441764505) (lf 3195139))) (node (node (node (lf 581639) (lf 12214255621) (lf 581639) (lf 581639)) (lf 100616656707747) (lf 15235342531) (lf 1810641)) (node (node (lf 10134659219) (lf 14227767313) (lf 10134659219) (lf 10134659219)) (lf 7315365933) (lf 128107668906181) (lf 136904835916005)) (node (node (lf 119309428007061) (lf 119859250413626) (lf 119309428007061) (lf 119309428007061)) (lf 33538661834789) (lf 8781650092566125297862) (lf 7449960495)) (node (lf 2214846489) (lf 846779546229620890) (lf 136903761928345) (lf 3162383))) (node (node (node (lf 368645) (lf 15704342533) (lf 368645) (lf 368645)) (lf 26391030841380) (lf 125907571876035) (lf 15772459235)) (node (node (lf 117108257235091) (lf 98966247473176) (lf 117108257235091) (lf 117108257235091)) (lf 7449485359) (lf 113813212455107) (lf 59930565173291)) (node (node (lf 102814874558611) (lf 125358553464916) (lf 102814874558611) (lf 102814874558611)) (lf 846777897163456660) (lf 6107586579) (lf 131407076245678)) (node (lf 11208532131) (lf 68723570810925) (lf 122060489179290) (lf 3195173))) (node (node (node (lf 385041) (lf 12214919222) (lf 385041) (lf 385041)) (lf 8560118009301034123400) (lf 47834058006599) (lf 130307766132963)) (node (node (lf 47830836387863) (lf 116559507521576) (lf 47830836387863) (lf 47830836387863)) (lf 8781505959783715651750) (lf 7315497035) (lf 1941613)) (node (node (lf 6241394717) (lf 126459138850916) (lf 6241394717) (lf 6241394717)) (lf 855784546461073558) (lf 1761367) (lf 136904835801273)) (node (lf 55528894308389) (lf 4228341815) (lf 139103053766869) (lf 3342661)))) (node (node (node (node (lf 1089541) (lf 3219847) (lf 1089541) (lf 1089541)) (lf 30239321546787) (lf 4026925088) (lf 14967070927)) (node (node (lf 1187977) (lf 16912539772) (lf 1187977) (lf 1187977)) (lf 1053944579064430763) (lf 8486466157489704943750) (lf 128108608643271)) (node (node (lf 18143619768341) (lf 109963377180726) (lf 18143619768341) (lf 18143619768341)) (lf 92484965266054652776169490) (lf 7449747535) (lf 139104127639757)) (node (lf 3468267126628559306774) (lf 105016045559979) (lf 136903762043081) (lf 3293443))) (node (node (node (lf 1630343) (lf 13422362629) (lf 1630343) (lf 1630343)) (lf 127005875314855) (lf 46734143692867) (lf 999920078052524192)) (node (node (lf 12013723795) (lf 14630920282) (lf 12013723795) (lf 12013723795)) (lf 15906218155) (lf 7969930299079227113608) (lf 136904835915945)) (node (node (lf 7969822190145161576584) (lf 16644522042) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 32988906012692) (lf 12396576851988690042896) (lf 909391)) (node (lf 10805813401) (lf 4094124077) (lf 50033349713947) (lf 3293455))) (node (node (node (lf 9887797121271134814212) (lf 16912449541) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 101716168335525) (lf 117111747322053) (lf 15504007363)) (node (node (lf 99516339658901) (lf 116558433779736) (lf 99516339658901) (lf 99516339658901)) (lf 7449600047) (lf 129206375243971) (lf 495454789460115498)) (node (node (lf 120407194820755) (lf 138552693194836) (lf 120407194820755) (lf 120407194820755)) (lf 30239925518358) (lf 50583239802948) (lf 60480387940400)) (node (lf 11476983971) (lf 103916399665309) (lf 51133398294557) (lf 3162407))) (node (node (node (lf 9961593105864873607174) (lf 13422878792) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 58827831877675) (lf 56630687948871) (lf 130307766132933)) (node (node (lf 47832446984211) (lf 126455112319016) (lf 47832446984211) (lf 47832446984211)) (lf 401453) (lf 6241755205) (lf 7315742765)) (node (node (lf 10805813403) (lf 128658296356966) (lf 10805813403) (lf 10805813403)) (lf 101717107875993) (lf 47834259308566) (lf 8389492828)) (node (lf 88255274414894044026257412) (lf 4228309039) (lf 14832804045) (lf 3162443)))) (node (node (node (node (lf 565253) (lf 1089553) (lf 565253) (lf 565253)) (lf 56628540153895) (lf 5033746499) (lf 122610245099727)) (node (node (lf 1204243) (lf 11275477032) (lf 1204243) (lf 1204243)) (lf 3288703019) (lf 44535120437257) (lf 131407143526599)) (node (node (lf 17593863929864) (lf 125356540198966) (lf 17593863929864) (lf 17593863929864)) (lf 12148170899) (lf 14027448519) (lf 1135037413930598604)) (node (lf 10671579287) (lf 103916399583387) (lf 16711885013) (lf 3211529))) (node (node (node (lf 79791760533807327459983364) (lf 14362001413) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 127005875364007) (lf 46734412161093) (lf 6778806339)) (node (node (lf 29138736029715) (lf 15436226662) (lf 29138736029715) (lf 29138736029715)) (lf 12684992677) (lf 8560262142083443753096) (lf 128108474212521)) (node (node (lf 50029859676187) (lf 119860189937736) (lf 50029859676187) (lf 50029859676187)) (lf 101716973740181) (lf 5839167571) (lf 61030076833839)) (node (lf 2885984291) (lf 68723570860085) (lf 423388398255423514) (lf 3195163))) (node (node (node (lf 1286277) (lf 1187975) (lf 1286277) (lf 1286277)) (lf 128104447402121) (lf 7822338331541218279556) (lf 8634112179769926238370)) (node (node (lf 6641530511650192507012) (lf 126454038577176) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12819243183) (lf 129207314800843) (lf 131407411962027)) (node (node (lf 981871590655615122) (lf 128657222615126) (lf 981871590655615122) (lf 981871590655615122)) (lf 105015777091751) (lf 121510599237829) (lf 811059)) (node (lf 15235113123) (lf 139100905971885) (lf 68725718556701) (lf 3162411))) (node (node (node (lf 1302663) (lf 14362402902) (lf 1302663) (lf 1302663)) (lf 10994736874783114616866) (lf 118210990497987) (lf 1062977070778040516)) (node (node (lf 100615985504407) (lf 100067638165556) (lf 100615985504407) (lf 100615985504407)) (lf 97318457376912) (lf 13758980293) (lf 68726792478765)) (node (node (lf 10805813397) (lf 138554169589866) (lf 10805813397) (lf 10805813397)) (lf 136901614280873) (lf 122060287959238) (lf 16980484317)) (node (lf 99517413499043) (lf 516127) (lf 16980353181) (lf 3178833))))))
set_option maxRecDepth 524288 in
private def p2223041 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8f41b74b3f80ce01943914409834a06a43fb4407881202142034b3d8ebe1a3259dc405138d2ce6301860100d52cde2fe85ff00d52cd6033806907c52cce1a58347030a0382598c3bb1269273e4e78b2f804e1a0a596c30d07de0d4a595c1fd0d01288601a8a209653008c0138568964f0c1c1828914964b16342b34b23834a161a590c63b0c7a25da3d7c8150f5d2c7e21484e4963b0c1c19a4b1b81ce15da58cc30513692c5e37c8776962b0be43ad49e58b462792589c3a70ecd2c4629f8b0f8886155a586c3210ecd2b662e887768c0b18142f48ad896171b8c2e74b0985f21052583c58b13312c16321873b15492c0e00880b515192c0637183b095ff02e40ae4afd8c9a2be257dc011091a042c2c34af986321d9a57bc63b0e02297257ac7290dcd2bbe31c89c515de22fa302c05900ba2bd4572860495eb17e456c4af3913e1b0425e4ad991962b6445d85d115e31c043bb4aef8e621a3256ccae5119617445028ad911552bb61908aeb8c9a1d9a574c6af0d4d279635d89e495cf298c45f4ae58f0e231a4f2c09d012e2792571c31f0ecd2b8632682090d661a0a56fc6f10c7a199a56ec6b30cfd2b6e3af83528f671ecc03b4ad995a6298446188a315af193c56ac31b0ecd2b4e379877695a300440ad8a8c959f026404b83810b4e2b12566c1e30ccd2b2e1df877a95930ecc3bd4ac78e9e1b92562c0db02712b0e04c809702062b061bd8136957f1cac321868c93e3039c4f84abd860a0cd255cc0bd15712aee06a834c957310d42b44ab7953e1d9a55ac1ef13a51b7e36f83b0956709343aa4ab18d5e1d3a557c6ef0cc92ab604e80971557121c35a859709792aa62cb8770954f031c19c4aa5843e1a3a551c3fb06a52a861da8390953f003c008865e938b217c410865713892a7617c8252953703c42ba4a9985f21d5254bc53f0aad2a5604d809706f22962549c37906d52a4629f8558951f08f43564a8d89ca173a545c37506320d1a537ca6f118d2a2617c8416888311043324a878a921e32542c3ef06a92a0e37c87789503087c34846fb8c7a1bec222866494df230c31e8a7b14de29fe2d488ac90b7216c40e808d018203144d14a7d8c7a29ee378866494f300043ec878f902e1e3a3d2c7a500ed29de1558a75854e103a539c4690aed29c6078857694df110c2cf88b094db0fe407c8a6b860a0d52504c0c7141129a618383b50669299e11b836e8f471e8c02b4a658a7e031c2ac49a786161e363c689a694c711cc2b94a6187921dea52fc0c7066d2976221866484f709dc13d85bb0b7205040a284c70986268a1f3c42909fe11921f2c3e700ca0f9252dc0b70215296611b826e8a0f141c282867e94af142422f4a558a121192529c64d0d0526be2fa89ae94a3163c2c14a4f845e0daa526c6ef0cfd292e31285669493116c2b64a478c7208543534a4588b615a2521c6550d4928f609b8a118c561602128c85304a220ac3c38a1110ad094651e8251104629061c085ad0ee128f600e8019147a209c51fc2f904a928f635e86b7108e28c44254a3b8c8628e6239868c84a3094442947b98c9e1d9a3cdc0770f361ee241bc3bf0721094641b80f101ce20bc3c38857142220ac4ec8375042a094251bc7650dcd27e62138492906f20fc2c9883f01ce20dc4fc883a946b0dd43b84837907e039c3fb858308d228d441b801f0032128251ac01f003a121c42587870c4a215c2b2845b108e18ec380866a9467056c1d84a31803e00744f44a2f88b619fa516c731145718ec3464a298c761cc43474a27846e1a9a512c4870d49288e11b89f494430ba404549f993f2210c50fc6150b01287624385848d2b1cec34a4a1b88ae15923dec8150f79286636089ee942f06a42064a1586360eaa3dfc8170f7d284e1ec83aa9423007400d83c90679094600e8019141a20ec2cf8771142209444134a11846e1af4360884b108e20dc2398a0f8c761a42506c01f00362822505c45d00d5282629f855a940f0c641ba8368940b0eec3bd4a038c3e137c2e74a018c2a17224ffc4510ac927f638e806a93f716343b849f9803e006c4ee49f78bca17224fac31906e20daa4f9c4a113e311a42c149ef86fe1dc24f6c3c909d527ae238868c93d318ec33447db90261f6a4f3c01d00360ce24edc48713b5279622d84be93c7121c35449e188d21a324efc5d10b7127762a0855a93b7162c2c149d986320dd41b549d7860e0efc19a49d5888619a24e9c63b0ccd27462a087628fef16342c044eb860a0cdc208811706a90b26164827c8893107427584c908921fdc40a87ec939f1a0c340850b08bd271e29589c6939b0a4437649cb8c7a1bc436949c98c7a1be436849c785da022a4e2c6590029270e28185cc93830e742e449bf8ca61d9a4dec0f901ee264a4ddc0bd0ab126e61d581a90b9126de0ad85c8936b03c41aa49b3843e0d4a4d8c6550ecd26be2f9806a935b0f744d047b18dce1bb4161850300d51e963d8879180ae1e443d249ab8e561a3a4d4c78d0186269e3c58000934b196c27086ea9347000402b878b102a1e8a4d0c7190e2e01aa4cfc76513112676380899b87921de24ccc4870afd265e23e899589b610ca4c9c223044a264600080770f1e205c3d8498f8f6201da4c6c42b08521b924c5c1030b05262611b86a8930f0104136498581b615a24c1c2090d05) (ReplayFast.packedGroup 6 0x307632487629837197414386e6983314fc2ba4c178a7e1d8a60ac307077a304e064833698230034004803497f31a0c33f81cf17f1303e32787150d0930360f7866c9817149458f4c09857e08325edc5d317b5155619c875d0aaa19a22a7c54f0f25301e45e88890f492ae63348ab9067130160818580980719242a687629803087410c899097ff0ed419b4bfd8b1e15925fdc6830cfe2fe6160820c97ef2fac47d4bf582060da25f9c1eb0669094e12a8253037a08aa5f8c2f90eb12fbe21a81e314a52fb629f8a6297d70be42074be98c861d8a5f3c52b09212f9632686af0d492f8e22a84328f77193433f40cb81961e543dd48b7828a268a3f5c8b7001a002400587ea97c30c1c3b14bdf8646090a5eec02f0a3211ec00087f497b711142ab4bd98f7e263a43bc3b510ed2f5e186835285070a0c3744bd587de0eec2074bd385221c825e8c2e705d607825e7c23b0d592f3604485250dda21741494bcb806e00cc2c14bc9834e04424d5c64313552f1e39586d0978b068c0ae4bc396422f0637c8664977f205c4058bbd8c7a1992597c025165d2eee012802306952ee632e8bb7863a1d9a5dac65b0ecd2ece22684b69763195c3524baf863a1d9c0ea8346975b0d241a7831d041d011e04b804697571bcc3808970975305742e64ba791b603c448e4ba58ad2061c2b24ba3820e0da25d0c42908a2224a445c00f063e222a5cfcacb0eee2e76380890a9737019c0ae4ac3804a008c1a74897806e00d435648938dca2174393485983a22162447c8cf06f623fa445c0d5110f0d2c1a482bf041d220e27084d90b8211842b2487f8b4621ee35a877090ef0c1c439c1ef066921be1f7840e90d7193c22a886789c210ca431c5a310bf1aec3b8485d8dca0adc376485985660832426c30d07de26ca00ac8410029211641e886a907320c4433482190b2218a40cc85510bd205e428885c902b20e440c4813905a205a408c8251029203642688129017212440847fd905220323fcc83510151fae42287fc8fcf20843fc42db903e1faa018c0210061023e00b87e681170b6c56140478042011a021c021008501160108044807f023c01f403d811e00f201fc029007d00f6014803c801b0034045400b8016022a004c0090115005643f801490d721ec00a486790de0052431c8970029217e449801490bb223c00a481990ee005240bc86b0029205643180149027222c00a4811910e0052406c8670029202e43980148ffb220c00a47f990be00523f5c85d00290206040801480ff01fc00a4037806e005201ac035002900c601880148fcf206400a408381060052019c0330029015e3f5805680031fac00047d58fd61f5203bc80b00ed1e5e40587968fc3202c3fe47a190161e823e2c80b0f891ea640887a88f3320443cc479590221e523c9c8130f251f4640987d08fbf205c40647d7902e1fe23e7c8170fc11ede40b87ce8f6b20543ef47ad902a1f5a18bc7e7062d01de3db80768f531ed403b40578f5a015a3d3c7a700ad1e663d4805680031e6400047978f2e00023cac79500011e4e3c98000939b19744e649bd805626f24c9c02d13252ade05c8ab695f7003457d478b803a1e2a5ccc72b14751a563218694967700dc59d4b4186462d025b0c38316c1284e18d8a12836702440d940cb8036032a0fbc01d03ed07ce00e81f283eb00740fa4229805a08a2113c02d044d08ae016822a88f300bc23c447b805e11ea224c01f0891111e00f84468a6f025429b403f803200fa01ec01900792e5635d8aa89587026c5ca4a958b362b0a4fcc03713f1295e0138a5694b71adc54a4a55804e295229ec03314b5125e01b8496892300dc2484495806e1252249c0370925118e0138462808f00c40234301813a14f206fc02301bd038601180e081c7008c07142ff81360bfa164c09b060106e604c81b8808700c402140458062011214fc29f0591271e01b89c6821700cc085410d80660432088c0330221043e019810e848f00d41234241806a0902089c0330225117e013845e81cb008c07242fd81360bf2122c0350489092601a8248848700d41214465804e1192230c02708c1119e013846684270094109420f804a083a108c02504210836012820c96cb008c5b24b1f89fe2c7a1f3c02707cd2e5e35e877094e70d641aa82150ec229cc355478b8c761914323800103ea1e2c40a87cc972b0ac417e4b9386422d125c8c06907d52e3e24786ac971b1aa410a83529717137c32a87450dc92e26243859109692e1e3038636970b16442bf4b83808204e25c0c21508d21aa25bfc60912992df622c868696f7068c1d54b7985120ea23d7c7af00ed2dde15b829485af0b5c16a835296eb05cc19b47ab80ae202c3d54b738c12151c2b94b718eba19925b7c6f30ef12db6234857e8f1f1e3c0004a37946e0ea2166c2cd05960d4a5b5c28f07512da605e833696cf1d8454d4b65816205e40714b6383b2075c1d44b61808216bc09b4b5f81e2235a5aec2b307512d6e11186470d1d2d6614883a896af11fc2c14b55889e19fa5a9c47f0afd2d4633387550d1e078c178821504d12d3e2348b4e968f2d1c3464b4f8a6212da5a6c3b30ef12d2e38087789693151c4a64b478eba15da3d8c4590cfd1c861d883a902f61ec238fc71f00d21c823f8c8150fe12d1611b836696870c3420083909683)) (q (ReplayFast.packedGroup 6 0xa541d741e583d60792609c3c71825350e0018005000e20626a0c0230042000c09a81391a7f066c0894d3b8d6e1dc241ec007000a000c40c878710620c140038005000620841e48d3b0b3e20f269dc003000a001c4108d3b1a7b17445304d3b879220c41828027004615b441eca5f107934e61fd83549a6f07bc19c4d358e5a272a658c2410d590f3e1e78cb08fd31e643f44cc5800e001400188450b3e3312699c5dd0eed34c616887ae883b10742644a918a8215620b6c41502da103a0b8c4f109e62a5a0b7c171082205bc0b58a9082e305d40b88a9085af0bcc16b875488df18442374d1787761de2597c0c3066d2b0e01380251a2d210614786e6906b068c1d6405f800e00140018819108220b441a8ac30636018402f878707d120d63b58841105a0c6c41a8765000e00140018b2f10921e1c4108d2f87762d2a696c63f0c821e32420c003000a001c4208d2b8f0e2082694c06100420094689c26d04e20b7417e424f85f2093a420c84110e72674424484190e621046898765000e00140318003004a324c35786bd0dde20343fe8d2785f2349639887549a430f2419a4d1b8b261dc2439c765165e21244208d13107a0c0c00380050006346c06388250b361dc41c187fd079221ca68dc30319db0f2419b4b298ed218da420c0050006001c4208813165220f46768811018e0c0c19b8003000e00143c3882110820f244094ced800a000c003884110261e1c4108d1b07920e0c3fe87650ed62cbc424870119d9346e2d680050006001c42088130f0e20840118021027204d43b881b502260c8441a8d210b6921063c388411a362092420c841063220c418d8835060603c45424d2385f221ba594c59f1651348635e86b710920aac4064d1f8a7e2a6a68ec6c10ee1346e030805f06360e041f48ac29a33111421e89a29a2f1bbc38086851091345629285cc9a2716345944d118b12159a687c7150e2601aa686c3811a17036c1a44d0988e629c2683c47508ee2642682c3df07c201aa681c1530b993406213849699ff0adc1d74cfd87560ad41d84cfb833218da67cc2d1038a09f25bbca15075e0b945bb4cf784121a0267ac3c919db07bc67645178e020be428b875a99e70f340d8841699e30d541ab83f90f5d145e3808cef0a2e2a62677c7790eee0f341e584f3198133b63338ceb8ebe0cd2441cccd0bca31742e488830b9933a61ba89d906ce02bc202810c95671904184876294630dd41b342ab8e6218ec38089d30cca28c45148ab30eee1de466382ab037a13dc0ba87ab0fa6266c0f94ce7833e042a672c6570cb2205a1abc35505a60d5a671c54908d615da670c23706f209b205fc0bf06160cda505c5670ad206245054cdf8cf219ec2874cdd88ae328a66dc00b001a00ca64dc5830a5227e25fbc60912b52b2e2a085ba913b02bc06f45b597ee320c1fa85b511f61544413889d077e0c1c565877907820e3c1c885d50bba177c37787010de609cc47987990f5623d464d88f899b306fc150827e8b6b209c44e83bf060e2b2c3bc83c1071e0e44383870102d21eac2f087d30b6a1d8c0e681f5066911be237857299af070c0fa4cd58e62331a5fbcbf719061e1c47e4cd385e6103a668c4a7199f109c2304ccd8bca159a665c42d0a46124256fc1ef15bd332630e861b1821331e04a80930eb127f638d89fc998b008c013883d0bf215b2661c5f90acd330629b8057100932fe2df85b9028a05042e989a2935326a43d14cbd888a1c0c6064c598c9a31625fbc3f517ed32ee26c83009973164465bc5f9187d32d6063855a933316444cc4bf7876a2fda659c4730d1a1d742b94c5f8646317a1e0c3c119631c243bc4ab394521c0455989d28433191c10c868e995f10a4656c4ff08c131363588c4c995709fc1c74ca98b462912653c5410aad32462358c90994b116c651c58b0ac9328632686c8993f163c2b34c9d8bde159a3d4c7a90365326e3e187e50c9e269437584d91926078c19d80c30aa605243b180730d9f07343674c998a6e1d5a64bc5af10bd325627f85cc99271a0434286bb08bd32462a48572991f0bd43848754991b1abc3b84c8b81ce3062644c53f0ae5321e35a8a2490f716bc43d4ac18206166c5604c858b2e2662641c3f519030ed45f54c7f978a173263ec5a3187d31ee5928c5d0b9131e629184e498c7318c2e34c778d0a31d642c86ea98e70c943b34c7192fa18f44b94c6f8a6a1bd43a94c6d864631ae32e876698d30c8c4df4c678b7613b42df4c6580761282631c1a30b991ea63d487ca98c308fc3564c5f84720d9a62ec1790162037a62dc1790ad50ef618383bc98b31ac45124b758e221e121dec3bd16e9315e388868498ab09cc3734c5387821de4152838e98a30c345424c4f91460024006800b102531363268a2e989706540538148900f17840b483908bc317843cc88069893002c3fe4c4780162062622c0a10a9615d2621c0bd164931062c685a711b11b3e367827e987f116c2b241e583ca268a61ec4550ac930ee2cd8c04987318442b94c378e62243261ac72d121d30ce0738354818b031408f4c318c8218fc3c74c2f886a1a0a616c64f0d0130ae0eb82928b3316642438582985308f42478c1085ab0e4409d85c8859f0b3c16a824e984f0ecc09d8390984b229c44d8a951169308e221866c98431cb44b84c1f8a86) (ReplayFast.packedGroup 6 0x22b26edcdd7114d376602e8af89baf0fec4da4dd589c2171a4c4c6b31311374e35686a504ba1b2a6e8c4c10b8d373e58688aa9b9b0c8402e87669b8f110c53e4dc5869602bc4d14dc1885e124a6ddc42f092d0aa6154840e8ea31bbc3a887851b5b0ecc2074b8786de09741b44af382b60eba577c6f90ccd29fe2ec877694bb041c2c3405d80ba231a350c7010cc901763508a7f14ba22ec32688bf0c9e017403e865109ca1a84302807b00f2167c2c988b1116a14fc23985730c4e171c6dd4a6f8baa1dda52ec9c50d42195453749c59b9622fa350c605013a026c04b807b00f2016c03e805d14ba22c42b2856708562e1c45d846115de195432c89c50d6a230c06a84bd189e084c350826b15be227a577c05d0c0a2974458856508562e1c23088bb0ace02f421a809d012e01ec03c807d117e2bbc32e87e701aa313c6d68a2d03de2bca577cb87117e230c54f872b170e22ec378805d0c0a297445885650856118404e809715de2a64579c46915e52e1e3028a5d116215942158567013a026403d807900fa0174326864f0ca631f445f849309ca1f9c45680b1015e17342c187eb116a151c5c38a6294bb371445d8dc11b8e22b431c8a5c9b971e1c15588ca9b8f01742a88dc51b92371c45d4dc9885611926e3c09d012e12fc25b869708d228b445f4dc19b8a22ec3808dc09b8b194c32887e700ba01f432784e51186181403d80790f0e232c37987770ef217541dd87eb1156370e0ad85cc9b831e1c4654dbf885611826dec42b105936ee30487ea9b73151c3b14db78bd21e223cac30f042e2a8a18bc795062d36d609c8137015e044a526c435149a1dda6d9cad5115536c604e8099170d36be06d85669b5b19a43af83389b5712f468084be9b531f741134da78e26114c372852b0865369618d83191b470eec48a4da187b20c6c1d44d9f8de21b42656c98d1959367648a8b051269366e17c83f5081d36661b5806106d1365e0c38a57002203826cac2910dd5363e1a58347030a363a6c9c31b068e0f5e1ea83d700d5364618e865306960d1c3408683030a142c6c7c2c300d5363619383291071362e1d785c50dd5362635b89ee87871ddc3bd870707861e8a6c3c37f0702010a6c2c6530d09360e32786551b03247c15589209aff16342b2454f8a1a0624035454d8a9a153a6bec637033616126bdcceb0cd135e611a86a69aef229c0058009001a20e26b6c6510ca620e268ac01f003a19b2687c0d501ba057a682cd150b91336e44d800b001a00244084cc9860a0d4a662c2f70f49000e0018d049853000c6644c118006336a4fec00313f92f4e0018d0e9417000c5054bcb800630a259cc00318212cde0018bd28103000c040407f800601fa019c0030065020e0018082806b000c01a4b3380062f2a01bc003006d225e0018896935f000c59c49ad80062cda390c0030e41268e0018b329343000c4d7406b800601aa439c0031341212600189ac908306240be83ac905b142c230481f8006207a414c4ff09c5209615d82fc903f16345e5477d82f6057228dc2b305250b3e00187290e62225c40641e786920d341bf820e80bf1954356402187921df200bc5770a3615d2003c21d059e1a3a002c1ed03ce268a001c021000e0014001805f002e35b4412481b8caa1d1c4204017800e0014001805f0042005c416470d8e1a0f2c3bc40178006001c002801710e620846628818804b067c0864017818e00944248d75018e20a440d80170ab5206e012884903de1d8419c4017818e0094424882903de017c196811504960e24222843d0672207c0038005002e000c3b0881b0ab21e8c2ef8d2a905320a400380050006008402f8379103135d61e281f1067935ce2a38d718c12298a6b7c21501ce0dba305c0ef0c15065e0a183f3032d182e3058c189adb0dec40c4d6b8c5a17226a5c03b1a9520b641683751031354e12182eb1aa534a62a38d289a6f07bc69b875f13a935a621c863f0cd1206e40d801706160c243c64d4b88da128202fc007000a000c40c8007000a000c69580050006001c02f881310e700944394d298c1215d2670c5ad02692eee2d484ba80bf017c5dd4ac38d6e338242ac237168a018c13448518b8e14b4372406385be0bf2030c2e9048500966a58024804f18e43474025800e000c002885500c21abc4068d290ffa20845618027004a018c342864f10a235963958a9880c7018402f866f0ecd0186030802700c6009434386830c9e1c92694c02106f21af469442d385a635926b3c1c7037a0cd26b2c2cb081d315e3278c569ac70c442a287629ac302844d14ac3800e00140018ac29abf0f641a6483181e20d62010c83107f60082561c6f30e022b0c40b864f109135762ea877a8043008442a40238a8217542ac4021804220b402f8023000e0014001802506960d341bf83b317d61ff26adc473043e3566398869297e70f145f94a75878a29d419a4d57846a1aaa2c7c58f0ad1350614783b0907b1f440fa4021800600140038d4b10420f2441e88251a8200542ca8831060a008c01083fb06aa039c09881ad082135563c388189aa70b8c3734d518fb608a26a1c2ed081935060038005000620f44128d430ade16b46a083830ffa20c46a588211a9f0f241fd8305066a0d4c1268d469a9b17545304d4b8f0e350a6a4c21b06a5351e1e4840e9a8b))) (q (q (ReplayFast.packedGroup 6 0x363a727c57d17910f5e02c83d69c9b0b0c160834e9c97195c32c87fc9c93016443986e6989301640068c489bbb01641b586a91bba1a9a723c17d1bdd39162c08e43815e042a5bdc1a916f5390631d8e3f83de19a271ec7650d522ec471dc2eb048138e62b3856b0b3a118271bc0590bee17ec0354e35864a003c4ec8375015e221a719c5ed0b990a4e37586e505ce0a4a718c6e50dd21974717c2e5052538b602c845b187e19fc3418ba50a1a0b040354e2b8a4610b427144dd8026137414a4e2980b2136403585eb029a1722713c6b70d4d278e35c89e29c4b041c1b74e2383fa2f426f7c19f1bdd38860bf81b89c3f1bcc4874e1d8352386270dc3bb120138660d085c89c2f054c1d74e15890615fa709c0411b6938461dd8d5c9c1f1eb43e64e0d87960bdc2074e0b8fa207da082c10500fd38260d280ba9c0f1004186835a9c0b110c701c6a10eba2c3a700cd17120137fe118826c9bfb164c2bf4dfb813e1e3213fc1cb04fd2f0631e8bc09bf311cc5154df792020c3447f4df58a0213926d3c93111d6369c4994df3926207bc4754df18e0224c26f7c0b502b937b63808a6112152bde482890d15ee240a6f5c059001230426f4c63b0cc9379e11983669bcb06141f54de380b2002c00680091041378625d84bd0a0a11926efc6ef0dca2eaa6eec1a5138d37661758b389b7b04242c04b3980b22ce26d3c7011569133e32d84ce97871b345e14ba3864a2e8a3a5c05902f201aa3a4c74901121d2a65fc541197d001600e80049a0f00bc6834c01805a3002267c4cf1b4d33a61908ce8974310ac5d04c079096301a6cfc63d1b3d2f7620f8bdc979b14b45e64bcf8cb22f3a6cac65d1b291b3e2c48cc2854b0a943674be38ca22f8a615c2e31855016e291805a8ceb19d46de451b83a2146a673c0b519cd339632a8ce49b9f12ec28f84be9b9b01640058009001a20326e5cb0f122d009605a80249b170164004800d0016225a612c8fb046e25e2510c05914412ce60058b3896e308343424ae586f6325a567c3c915792a0e193876694f3166c52dc3810ee127ce0e786a893cb0c64081837306d5278600780de93470c644d18dc5001e3662465c3bf066d231e1dd8d2291771af445d48c386fa0d2a45fc3bf0ef122ee2d388b587061dc2458c3fb199122b619087b89157076412048a783a2083a3f4c3d90f090f4e3f483d29147278425b489f8b4a159a44dc2910dcd207611783668fcf2dc42ab46058c8206f4333411994f2089a04ec01101bd026631d868e812f0c64518408d8df218f454186670766078c1a3407d839e083a03dc7050f4501e631d8aa480bb1cb454c405b885a124a02cc08d103a2b94465809711620164456859d118e279445d8517113e267450c88a280b3231c57288cb00b222ac1dd8605012e22c42cf83f500ba22d46bf843500b6229c1868c2506aa1044073811913e5016e02c88ab07ea2b9446583bb00b5017602c88ab07ea2b9446583bb00ba016e6e780971162167c52d8379117e2e5c02d405d80b222ac04c8605013a025c458859f0c6e2b94465807d00f215bc3118ccd017a0eec03d88a7061a017419b8c4e80bb229c5678dd711350166463805d00b21f9c6ec88b48fcf181404b88b1118e2b94465807b00f201f459280bd1b9a229c6ee805d15a9016e6e588ba80b32b94465807d00f601e404b88b111362b3c62783c900b2016c1f580990c0a02742cf863700ba26744cd88bb0dde1bcc4618c250ade188c6668565017a033c22a83370fce0c0c1488d8a984b01f403d8079012e22c444d8acf189e181445a8c25164a0c145b44ddd989e376e1e48305066d37663b383030642376a5d0c45517412d1e2398b469b671d3c3734cc5801e05723f5c3cd0137177c3bd4097918e026404d85ad012e2b9446585510c0a027431b8607198a0e0409b80e70fd6306445a4cc580f601e403e8c4f198a0dec1c188a71a9e227a662c099012e016409c8137015e038a54ac37b0ee11fae04c8605013a026c2d686370c0e2b94465807b00f201f454a8615081a1fac2ea8d5d14c2281456583b3114622ac09d8a1497bf06cc20a485b85e6331221bc36917be0db204dc4370a7e226c57288cb00ba231c04d88a7138a228c42d83bb1b65216e1fd805d0ef21bbc38088bb10b633dc6e7cbeb113d216e42d86bb115927161828dd68137231c03c807b00fa2b9446589c50baa1fac2e8889b013622fc52d8dd9189e16d4455832113362b94465807d00f601e462785b511560f2402c805b07d6227c17c805d013a0264377870111761abc6e786f30d021db446188591b1618da6e7cae511961abc3b885a9115a00ec3bc805d0dde1a040f1825481372b9446588c70e620aac45d809b1bb2017403d807900fa313c2da8dce813710dc04d809706f21af45cb826f0b5208544568db188e61a4a573c0c706792ab607786130ae9271655688ad15ce231c35d86b5138a22ea573c4370a7e027404b88c70c0a16a46d884bd08d215ca556c4370a7e2b94465805d161e231c45d885b149928fe01d8a3e90b718143b486af1b622b9a21bc89b15ca232c04e809900f601e403e88b50c0a231c2c986370c2a1fac2ea8541155a22ec2a085d51bba1aec35786bd115a22fc44f87310046155c10c8c8f087e10dc42d4ddd80ba29365268556955b372c45f8aad161e) (ReplayFast.packedGroup 6 0x258c79ecb1911c93cee78485669e6f16042bf8deb020e122401b4edf9dbe38742058f350c4e3b1c7848ccc9e6b022458f85c69e57109c2484f29816a043278cc97f0e7625ea786c37d06913b7e78683e71e323cd478683e71e162ea479b8edf1e523cac79cc617001932c635b8cb09e5710d479584629e533cdc1908f2908c61ad432f8b0c9e6f10d47794f359e1a0f9c5d485cd02b60e8c799c0811e5310ac3b34f0d87ce3c2c786840a973700340048b9b08c93c361f385cd1e5202147788f0d0d6a2adc798c77d0f093cbe0bd8dee9e1b10d47864f2b8d6a1b0478e4f0981623c22794c3e70b9a171c0428ef1096612bc1748435080e1e2435a86c11dce18541a88a7b1e263ca41d98da506ea276471a8349021a04847954f2d861a14fc5f44f2b816a043478481389e272eac3bc4ef188c6119c0088b9a9dbb12b4282846687d3019c03483e8894f129c213846297533b7470e800b17523cac7898ef09e57194c33d8f1e9de32ea476383990f0a0c9c21a8ef11db62ebc7738f2914f725d453d897e9e532eac33287791e470f244854baf8ed62eba778cba91d8e0e643c284351de22ea4790c3271db52ea676e8ba91c3a002c17282ed1e42194c3738f23163e189c2e34f27929225fc4bd8b9912c53c964918eff11d13c867898ba9010a3c842578f23801e159c7848ec69e430214009800f08c2019c0ae8ec69e372eac78d89749e27197478a4ba99dba004c5d48f130ca619ec78f800b02b206a42e58b1f09b20a4422f86e70d621d3a78fc32705d23c5e14581e09e272ea476e8013086a0f9c2318d950b8e06a400584031e263c5c3608f191e3b3b9c63f866517563c6e378897e9e2f3c5c78cc7850732173278bcd951de13c4e35a8f0d92e629f44be4c7f91ea25bc4b88b05123d2ea6009800f175219c423283e700ce31fc2e34ba99dba3c345d4867b0d7e1aec7898b1f1e2a002c0d48f151c32002a78ac2ed05ca1b9a789c5c70352002c51082e503c20c74788c8fb126e320c4884ba9802611941f3806717513c3e3798d169e1b004c22f806709fe2ea65d48f0b835206842e54ba9801e2ea2783c0871e0d3c260bc815c9dbb021c76e8f078112102a782c4af0acd20de18388369e072434483890f1732240a780c8f7126632044864eff85f21cac7454efd826a04dc0bf80e29df7190c3474ef992a6190c4a84ef7925a14fc4954ef592e2256c4b78b9912813bce4be897317822602778c97d12e62f0c4c04eef8c2e171a76ec327137e185c76e4e6986fe39a2776c37f068d3b761938edd1a0a0e640a983a50026171c268846100d61b0477681d50ecd39064ba897b11fa39044894eed81120bfc1624eeb848e0782774ca7d12ed3b9e59089710c8625ba772c2ab12153b7630b8edd0f113b8e4bf8ee194fa25d276fc3e70b8d3b7676e84d11cc53b762e583990f093b6e32c87669db3194c54142cf859e1cc43968ce510193b5e4c983529dab0aac4054e1787ae385a769c1a5033e0ec2768c19f016a044a767c97b0baa259a766c139172e011a765c64d1d93160c2c085291b811cfe10e873f0d1d357e18d8d5e9d8f341458f85cc9d8b2a5c2ab854112b137fe0fd8dfe9d8716747564ec18ece0c7418f80369d7f1d941a54ebd8c9a1acc75dc1fd139d3ae618f831d1d193ade102834e9d6b193435986a6916f050445b458f81b6163a759c0fb07113ac619283231aa93abe3798a989d5b19343588e2c9d5700d41b74ea9864601fa753c58b1c293a962b48ba501bd3a8e119836c9d43189c750499f8d7212044cf4ea18c4a159274fc62d0b8d3a3624680369677123c59d8403080a3a3274ecdd90d5126263268988818b06c40624e9b8e8e1d146f54e998fa21e9a74bc4e105253a5618c837116893a4e246848f001200da748c18103713a3e006800900160052746ce5d1b161a5c2c34e8b8de61d52744c23f1796161a17ec26f04da0ae417e4e8786320dc46f34e8580d611742b24e8380ce05fc18086369d03189c2b34e7f9c6e159a73ec20b1b1e1a1273dc4830b0938a630c8e289c1f06f416882a11c1d39e60ec81d304d539de11b836a9ceb17242e3815309b201aa739c59f0acd39c61e482d3081e0cd453a824d1c1f08a470781f482e70fec32281729cdf0dec1bc80429cdb16342bf4b7987b62de26b0c6c10b460de43b8417387920c141a9835514c2266c53a83371ace05cc27d8d60852f0ad414b4e6b83fa1a0a734c1fb068d2f9e3538be70d51399e3b1838d0da50a36146800a9ccb1ab435386b10921398e3c28e6187ba397e1ed806a855f130c3d242a9855e0aa244fc2850751153e067889e80b301642a74d8780b2361a6c7c0591b1d364e02c8d929b2301646c8400380b2000a614c0591851304602c8c1093fb01644fe4bd380b22f4a505c05914152f2e02c8bca966f016459b400b80b2002a004c0590011003602c800c935f01644d74b3b80b22cea4d6c05913591c8602c8720934301644d0404380b2010a022c0590089271e02c89c680d70164035487380b221ca424c0591091397602c8b390012003400580370d5517c602c85f10bda01aa0c1c0db0306159a09ec7a7027a1eca577c63d15dd396e1bb8bf49cb3194432988189caf0b041a64c4780b200346234e5580b226bc3924e538a1614342b54e5180b2082467b86830a16)) (q (ReplayFast.packedGroup 6 0x258c4ab8913141223927ddc1f903c10536042874f02993ee6042874e9d530c947544fb78caa2e2c52a846507ce01a43758c63051a0a4a794c5cb0c6e06640ae4c11982208cc1b3836f06ee3ca27dac205068d3ece30a857e9f630aac48f4ba997523b1c7d185669f5f0fec48a4fad8b0602bc5994c1b8cba0a3437341578c3217220a6c14d02ae306c0354eb386de0d9c75980329f57160c3b381070cba00ca7d4c5c71f46173260dcc1b00fd37de5938df69f4f0da41b38033047237aa7d2cec7193a3e8e0d18f089f431d9c34c836e982300246088b3906dd34fe49c8401124d222e09c888b1a7e04d27cfc5c717520f9a7cec3f512613e661fa89329e7332bc23085090b8d3c061fa89389dd307bc4894e198bde2952656c00902b92ea62e3854f010e2c7a55bc067156d101e70c877b162e2cc21cac4070a122ea4780842908563ba46568f390cf60e527bec7310e5a25da79cc4070bca2ea47808ee9195a10ac7be84070a1210d423386c10d6a004c7cc85d11e722ac27cdc6170a5d2ac67738ab09e732c341ed840d1f2e3ce43b34f99934201ac0a981891a8a3c72780cf7d1752101c2848f011f3219c433d86af19263e2c2f84f019efa2ea47cc86710d5e1af4586876706520c9c7804f99880e3e3e28485e508c93ce618d8f8e872b17ac035876707460e542e78f391f2f0b9416f82c49a8b100c1908d449dd310ac21486eb1e2a26341d285cf03523ba27cac2890dd53e4e2068cad835232b27c8c76706520c9c5994f8f864e08427c6c97d15a6260264ac31b19293e2e78a82891f131b9c37584df0e9d3e1e0d28dea9f0b25f447d8979160a24927c1c6f312453e065308f749eff25f447d8eff12f13df66db84068b831704372852d0e9d3dee3b38bb9063e01fa40fc01109c2207a5d4cba90c4a101a7bcc5eb00d53dde4ab853f12c5360e18e831f16652ea62038d8317513dd6569890e9ee728843564ba9880e17945d44f7186e23d127b7c92d01e2234a5d4cba90cf619c42038509192636da7b6c1e101013da649585b512093d961b98f449dd314b40064e19940a24c25d4c4070bca2ea26c1c0110852207a55bcab702b92ac678d8ab0995b021c0d08b1f0b9d2ea6203862517512f06774896e97530f9c2038a550022207e40f85ce95631ddc53d481f82fa06840ae440797522f04203881f0ce23c5455884551c3a360c7b38083195a1abc3a786e707421d9a6c1c5c907461ee2558cbc1103e19c478a84071752360c0d48f6715621aec22788189563360c0d484071782207c3388f1517523d647b4852d001a2ac46564d839782207c3388f150cf6101c5d48dd5136e171c70c808309b2324c6234c9587ae0d3240fc407103e1e141ed83dd07323254035481f9eda38742038f6f1b063d9c5e08ba9103e1134405808310423d9435a8f709ecb020c623481f9c3a3d9c6578f690b9a1ca429683a5001a1bac40a8cad0c7219546e68a39103e3a3a6c1cf6d080e2f045d4843505da0b942018f1510363d947b4876502b6136465783af095e0ecc1eb856701a601ac1ed87890d8239043bc87011b06242c6a788f49edf38742038bc1175237544db8e750b92171c040880b01060a241cc8caf0f0a378c7b786e70caa3dc61558dcc9edf02040418f6b188d3db62038bc117520f9c7858dc30b8e3d947b4852d001a118c04188191ed71ad43a74f698dd20e942e64f6585da26340404407880e38745e086711e6b3c542054cad801220625cdcf591ed2117a203c4071c3a102a2a7c5c70b9232bc7848f04880f2ea45e08b9b05da0b9416f8f151eca2634656876509b20204257854f0ace035420386c104221e1c79a44078ace035405e84070f0a0ecc5e6c93712220c1c19b4407979a101a718c97313020aac4bc4bcd815e035416f82e505d20dac79a826307112e6e1f38f0b1eca2e6c2e38bcd0a5a37240348e3097370f9c5cd85cc9ed301a41494f6585da0a0c7184f0190723b7e40b8c198ffa2c144064bc197522f0433d8c191e023b7c7b2840c9e03022417282df163e370c2e680810732054c2298f009ecf00242928dc29ecb19c45864f63936e3d242e34e719ace39c255dc31f15753d3e29f8f4e9ec325fc493897b160a23f2796cf611e5a241a7b0cb270b6a3d7e49a8ef717d224ca796c90111fe243c4828f2d12193d762c3857f0b36339a7adc74d1b153d6627f842908bd306676f8bc10ce2101c2058089163e30643c285cd02f631cc0ae4f57926e2444183839098333b7c2058ba9080e2f043388c1908aa31cc0404f3581aa034c1f28f01858a01aa60ccf350c0e3b7c20582e9080e2f0433d83ed0f121abc35e86bb0c2a30647808f51927216d44894f019ea23d5429f85731e063c0423985b512513d5649685b5120d30664ec83750632039c1a383b318323d4e4ab896312922fb44bd4c1998323d464a98f0f1255306660c87791e9f1bcc4af4f4d863237141b54f359dbe3cd42054f4b92fa251c4b08b9912f13cce4a9894b12762e644a84edf810e2c7c7854aa1860e2a8205cc7670b92171c05c8f4897833b7c5d48ec702b63d242e383990f0a0e8c70e8bc11e6610325e0c4350806185c0068de3102e2f044054f49963e10a40414f479d1a160a7a2c319069537ce6f989009e6f162479b4f438cca3bd279dcf3b0b953d064938f3f9226) (ReplayFast.packedGroup 6 0x40be150867115062e2a816c15307d540ae2e385c909fe054c035502587f6248a5c5c2a11ec6302c8134aff85420e5457f8b8b103640941938291001605641d85029854239d41ed8784a04f370c40c502595fe0a8432a881920470ca43b350219ece313c6bb8de31a9e3122809c32910312bfe80982a11d8e056c7908afea03f1cb43aa501d8a5214b4356501b850a0ea41ed878895ff10d457f5019864e405e32c8f170476002a809c2a10ce23b1c0ad9012a02b0a140f050138ece40361938edc9fd709641774ee99dd223f276ec081010601fc7ad4bc187f624825aec95f14122382544c3c916dd295e54488f894ab0a441d844a785420e5418d84a714aa14242b185f107ae2d7464a4a558542129c809900b063610d42cf8ccd01aa29543b38edb14ae339252ac4a72026167c66680d501ba0e547f582a120161fa452a8caf1e72318c30b8fff008a1fa418d8d9500160a2c1d4834506821d9c3638f1b03b609a41788f7d0ea9295618d8a5495ff205c52bca7d1015295622b83d700d60ea41428ffe894f0a8418d8395094e142452a8a5707ae19ec35d83a9142a0d340ad874b050a2062253c2a1072a2bfc21a900d08ca118c76e84a700d2404c36086b51b861fa48078fff1b2a3b9c3a48f9b1daa0a2c1648f7d17820bbc10a868ea0270a843f48788a0230fec492500f82b218642e54db1928a25dc6d8895e9e2f3c5c005500d8542402e18d9000a013365404190038dca3f043a74aff863613fc1f383d70cf60ea450a8c9502b61d2c14482851e910a86150878715fd3ffe040808300fe3b527f8c97b12ea23f44938f8f8e6201e26d3c2ab12612bfe1508aff01723e3c2cf8ccd1b4e1ad47944fd38b6a242a7e8c23f06cd369e1508aff0b3e333405c8f8f1b4e3ca66578fa89b4f02e41508aff0b3e33347c7900701720a843608f2915fe115c2cf8ccd1f1e0e547e98eef1daa3f440a68ac71b4d3f463b58fd118be1d947e2cf9f1b313ca61508aff0b3e333406a80b91f1e115c8038fd31dde2ee40408ed495ff3ca415080b908c61ad4360846500ce0f9c52a839515fe3f146fb851d1ed2327431c8c171ea93f168048aff8ed62bfc1b48def0b993ca615080b908c61ad436084af08ca01a403383e71dba29541ca83e91e523ffc0ea820e9e5329541f3846500d2019c1f482c91ffe083c0e881cf001e1bac7e28f290e92185c1778ed481730a843c38ff10bca02e20a6cdf712f623f44938d3f136502e605c8ff108ba0a8435d86bd0d5e19c40a6900320133d8456381dca00f3ea47638b1f200b021c7845003854219c435e80b91fa1077647589331dfe24d20a6c851092605342c68fb2829b167c7e888510ace05342e486070ece02cc19581dd0dce1ca47aa8ac7125232cc4994ac78b6a2434473884d11fd02e67f882a10d5e19c405c851d158d3fd64918977109a23e2563c67b1d8e318c7d490011fb2159c3b7834e8a3b3f044288ac681730a84338867b0d5e3fc457c86bd1fea2c7c04385250a3a02e480185610ede0d2a801c5671b5e03740dc8636a00319c43b34ff595c62ee47fa4fff95fe3ea41a64da79b4e24027fec1d30ecd3fee47a884d123d3fe618c83751e8a1d9c0ea88869fef251458288ec9feb1ff43fc8839109a20327f9c84d12313fc6150867b0ce2324c03386bb14ae3d6457f87669f6f0d341a3838101c12bfe2e68c6315fd0a866db82a09e5f1dec1dd8a6112013ac61dd83c912012ade3bd87770de62cc2150c2a1156e1e243c28ff1076624dc758845d1d8e000c09d8911060e3cba758c6711eb23ac2797c3f507213ac62e68c631f6d327630a85c685432adc3c4867105421acc47d89370f0a0ecc5cd8d2312492e6e758876685432adc3c487851fe20ecc3388ff304962e6c22e88510006124c7978891126e251c4bc891112c21cc418383f508e628e47ab838f0eba04ec2e486070c4e15ec64e80a7017a0cec150878a9fe71e143648ff18d7e11640018f109fdf03c46284fed86ce048c1b74feb8b4236ba7f4cb391bd60db27f3c529092502e618e80b89fcb24d44d589329fc724d42da890e9fc302d40194fdf834e067c2e54fdd81b2159a428c4df10a13f6e1468f6c829b05347844fc386320dc41a343bd877a1782797c6150b123cba5cdcf5908be2e6c37286eb1f82019c0078fc3010e1d3a7ecc17b15fd3f5e30a8f2f8b923cbc2c24fd5810e053431085c89fa33f443b34fd39dde18640a685c89fa30c8c19287f90b6a204a777c4df1ddd3db63738dd91eda1d3a7dbc17b1f6d3f3e4ae8a9b11bd3f3648b8a6312413f2e4a88fc99296298c49d4fb795fe1d9a70cce9903e533ee17c88f4979f0c344924bcd9b162f3c44b4ab78f12386455b8c63195e12bc256861919f6172255bc7891c322adc7db87850a9e0ecc3138ccd017a3ea426c800317993f1e0048c469f6f2adc3c48e19072a119423183e71f6e019c25784b30b8e17347d486c515fe37bc30386170c2a30443158fa582623e864b089551f8e24927cfc0af00652ade3c48e19072a3e7c30b8b1f0b9a3ea47d284651f422ada7d2c6271f493e86232846300ce01a425784b30d722bfc0ae8def001e1e147d0862b07c604c41c388869f8f347c4714fc58c323ca27e1c15d051a14b42e54fc18dca0b9c3754ed58012378c6e6800b1da93efe11681e09f7b)))) (q (q (q (ReplayFast.packedGroup 6 0x408620284030015337e7d284d50c52337a80dcbeb11f1405e2f48784a0270c9c1d882ef02b2002a579c32915e5402e3f4820b1341400627084330dca14ac8014feb8be215aa6dbc31b02b636dc4db4fe588fe10ca7d2c5c90b8e054c26a806a9f1b2afc4bf4dd18ba237427bfc15b136e33f47bc4997932e020a6c6c3211b192dae78a8b6a9ef3179c7bc4f6d8bca15927a4c20b1929372652e8dc89c63136c0064dc9872a161a6dbc5cf0a020f5c558ca15075e0b9414a477d872a1d9a232c2bf07d5101e2e7815b050a0a0401b848905f50e56328865300650a6e4bc8abf12f9091605c829b048a14242f28bc485f700340ac85ce853736dc12240b9848a17a455882fb048a142405c846705361b042328013002237241f3877d0ba20e542e785eb1bde057404380852006090c3b5836d080e3d82558c2fb048a142405c8dc907ce174421a85eb00d63e545584c478792244214dce31017309142f482450a121df433d8c47017210a47a486bd0026004433885d10b9e05f46f7815d00d6021c042900304860a6c17f82c507ca276455b8f609e9309142f48f489df723c44ae895f1236087c77d4f49988e02e4214877d0b9e0044122817d02ba021c33885d120063e32623c67b0ce20bec3be82450a12311c35d8c931eb2004421385cf02fa01ac7ca8f6b0bd237f47a44f6b87ae0c6c7db4f498ba23d0e7c08f26988f09142f4877d048a14241ca8f4300d6054c0c4884107560c9c19485cf1e92138426f828f00fe311a7a1c395048a19c47a1844f04ce1afc7bf89809e87091417d8f590ce23e5480585d11f022602798c8ef043e246278eca61121d3bc6102834a94f7325418d82b314f5099e7ca82890b86137c1338cfd1f4a0eb26d8c037006616126b2c5cf04ce33f41948f48978b1abc35a8466975324a44768943109a245a44fc2e7113d1df6312824485f717941224267864e0a141d8424584ce0044214842b05f609142e342fb8f0a17346318767073a1df2122cdb104ce10a421582a105f60e545d48eeb085210d41228bc50d821ad47d48f1d1ff235925e2c0851de21732122ceeb085610a40098011089e1af430a86af0e9217345e2806505320b241778215048a3f9457c85b51e052ea622a859f17513bce296874c9dd7185c30c800c9b63099c214842b05420e5417d8615086a36c436086bd0d6e3c6c7738f429b6310a46318617001a18542e68153085610d46d887670636359678d8d651dd625d26b2cd65177a243a775c9711512242a6d8c42b0026113c3578453161a1d24122806b1efa0a0417782f11e4e1d54379897711f2248c10f8db09cbf0b8416e86ac9acb2ef460688f885f7099c21485c704ce10a400882fb0f1217346318f3090a325545f6896085f70bec133842b08521734428878498230fec47f4aff8f0a114472f4851873a1d9a17dc267085210ac150843505f621447794a7b87ae0ea2428c42b0d662c348058911130223ec6a7892485f738c4133842908560a843a485cd02a6318c1ca844f08a61b2430b806b001a0bec428839d2001227e17186ac90a30a047f582c48ffb3ba44ba44a794762582150cc6310a23f04006426784ce0a84253843515fe227c1d987fd0b8e17247b1902b13822c7c1cf8edb07b60afc0448a7b1e721b047898e4094f719c435e8b128ffb099c3c382a104ce227c57f8c0b0b9a0e741d987fd1db610d48008ee71e2629ea5dfc9231717257c68f88e096272c3477547fd9816370c41087fd1e25227e57f826705420e543c28b131ec640ac193889e8ffb205c37986af0d7a20346b287fc96272e2c6058dc3086a205c41086f3177e370c33886af0d7a2c4a5c5c3270752077c3b34b13901a1ff45868b0510712bfe13382a115fe2e2c4db85c70b9239d481489c102b20e7c15f84df05422c4c32e90171fb52c4e26f808116261b9c3388f6a9717099c3c38aff072a0a8480d8b8b1822370c7b68f6b8caa3ffa608cb8b072a0a8480d82670a4a2c0465786b51f4a1d9a5c5c3950542406c13386710d5e21447d287b895ff099c150839516b21e1457f89b70b8e39d40408083051228dc589c74f1ed61abc6574aff872a0a845ac826715fe2e2c6e185cd1ffe195458986ea9717171465783ab0d6a0ca47ff4aff872a0a845ac8267094e19c435786bd10a22c3428e85c507560eb4194828f00fe4082133c26715fe0a841ca8b8b2036404c6088b011b8617340408083073e1d3c3744c119eda13fc6085013872a0a841338b8b2036404c5809026a0272bfc13388512006099c1ca82a11716406c2e290130755406e6ca85c514a92c063b285c516012d661938b5898233db42e28a5510a23e941d88289051e01ac0c2881918223d9a7d2c329073636ce0408db29edb17341cf86ea94ab0c9c52a4c11834e02ea5c5c26715fe0a841ca89b70b8e172473a902909be0a245c58c11051205644db89c1057e3db432e8ffe9717099c1508e75051226dc1ca8b8b18230ea41938818971727043dc44af9dd219a2133d02f05422e2c1ca901b1816318c818878505420e542538aff205e2e2c80d8c0b0b9a054c3618c6320620f6c0358457073e12cc25787490d8a0c9c00780e30c0e185c30a800b182208b476882ef04ce3bf40dc8fa4a0630c9c21a8ee31e260ecc1d4828b0c2e002a80dc327203640aa7d2ced11f49) (ReplayFast.packedGroup 6 0xa82210c15b16162bca165c6e70eca0ec212ec0651fd504f607e803282331cd404c82cb0ea902e60c881b2815702ac09e8972815702ac210825d0f1204f436185e916a21084471825d122225543c485e9027a02ac4be86f112f21cc431d889110a61b141258b1712c2199421e80b9023132761838bfe823314fc4d5901f17d2347c16583090616046205cc97d12f21cc430380b90b8d2c5e64e80b98982367a055c9790e62097448884210f1204f4362824b0d863364377871901562c5c2ce8aaf096602e258bc96110e6058c37788e3118a214c3b985b112aa18ec3328445018e29946ba85e281571b344888615162e24dc1da80aa99b31e242f4897904ba04f4362824b0d86091482886cd0f0a0ecc73080aa96a316746668aaf1343317476348a385122bca3f3c2e303ae0922210c42112fa1bc44bc8f7d027a1b0c36280410b5602e23f0c22f04d1108612e8789027a1b0c4bc89110fce1f82055c63b12222244429893707ea0c1c3b18a29145a10847ab838f0156071416887970fba1f941138cd915791f9e2d587810bd218ec1229051155e39844aa8937060e1d8c516853f08d23f5c4b047e192f21cc409e86c30d8a01042d587e10dde02e23f0d0170f1117ce15f82bb04d113c626c8e60883b036466640b98ea614c431d87310172228a14dc8730f09097609e86c50b62092c196825d05360dc43c485f312fa1bc44bc87310c7610741ec86670da2078c2608fa91e89107609e86c50fce3f0a14dc97d0de225e4398863b124a4044332866705362d6c368875309e229dc28a81f3083a1f843e947e792fa1bc482b45f392fa1bc44bc87310c76224442985b10ba217bc2f989a112aa000c1028fc3124a1f9c6b186fb05362d6c368841b0f261d4c28a87fb083909765a889790c761e2409e86c30d8a17a4829806700ca3d2c78286ef0172199c7c281e304b92d4609e86c30d8a01041be89790e6218ec3c48fa112fa1bc45a8505792f2415631d8acc9f434154829425d87c23f0c7d086071baa097418f831d1aa909766ea80671e960f841a3834d04ba03440bc8d550b96197436e81e0a0a717a4439824520a61e1282ac5ab06fa035c0db8b82a0a717a4001878120a314ec1e8504f8f0a3c3406b88729f0b164430a8b530bd2172464e8f8509b2000c7a5871910e61d2c0a8834d03f636c2404ce4d0be1178e02b88090bc5360e32e81e096a72d4c6c1504d8556255a825c2ab12c540561939014a09311d42125047864e0eba822c2e50755410e763856a8aab15543b15041801e038281fca9f204500f63cf803ca07b370c422481d8646207281dc3d5040a0c6c1a34e97921e0efc49a44a38026196c74b403d807a128a81cc65b09c221727bfc4d91b2938261948f7f1c12002270bc31b1c2e01aa81bcf791ce9280e0ad83291efe280c1d88621051e002259bc65d064e2cda81ac3291efd3f963a084770d1909fe1c9827f07213e1632d84e11fc93c162f88feb01ba3c12733c31b07ae399a7b8c3151a0d3db60488093082931260048c489e97000c3c24e6787560ea40a98e6690cf196c4334e7d843a1d0c04c4e67851201aa72cc5e70a1d3746017802d0d212c5e4d08e7487a31364287409b87a2026a557c59d1ed902e621a8aaf0171229e15988a682ef06640bb81b893eb23d4552891e93932c5c6e889c8937f399c5b74851820e11fc01b45f580d239f213bc0d50ad5099e13b85f4827b1e247b38267027a193c388868512f226fc35f81fd040e251c14989a109b22dd4035818502f615ac42885c8937f23ec49b8711202e0fd413b8c81122117d610589a116e909de15f87110c9e080c00184d9052504f64be8267126e25e42fa83511efa0fd414d89ab042a04f4488831904ee08247b88af9137e27d43288f9e84ef1e2447d82f90eaa1bbc6d69016827b23144488853060e2a841da8c81071e23ec16881c504ee1afc11389470fb631bc238813c8beb3df413387891ece25e449b8f8512fa249418684010d7e190c4a38f4b05361a3c5ad8c6f08da11c411290351cb21bbc4fe86d10bea130464e4e598412231444888530b621a1472c809f0f261fec26486d10dee04f41c883b3202d40d649b88c510a62444500c30d15422a140ca80a71325099e3c4826713fa17d40a98711206a1afc5008f4aa06b1e2413389fd07ba054c3888f7d0dde25e44be86431f0a0c841d782730da540ce2ef85dd0f4540c632784e1200237540bec5cf02fa2f4a7e2c0fb0065363e18c8685069619443298fc48cf319e43898d8ea057035c1a74f898c8a1a326a9cd53205608e47c444ab8b0e12ac2c0502f8c9e2be27f5c0dd1fd540ae0eb8d52a0530efc183838ea04f0c6457c86510ca619cc7e28ebe9ecf19dc05c4eb39e4e337e4cd8f0290333d9c4db44a7929211cc4b14267848a1e24253864f0d0a400413389a116ea0f7403584d91b864022133c64f057e3e2c1338b74894f1e247be88190eca1944329897912fa396466f86bf128e17a44db8615094d337e4be89790bd21fa447d85e9136e185c30c89ab00122c1410a892508063aca40cc789048a1a144bc90270d7e07f4103894713421e141ee806b19be20644db8ea110a3181c30a8850a04f25f44bc8789048a1a143a486c911f6402c42c85e90f0a0f741ed82c900d60834582853b039e249428784d12026)) (q (ReplayFast.packedGroup 6 0xdd44df4e4d9a6225426cec19b0371201e62988069b1f0dd41bf8ff09a6341344a74bc3861a1d8a57bc53f17c12aee546834906960fa480d4aaf857e01aa546c0b102f20382532c59b11692976181876113760d22500ca9911cd05360558787029922fe0838d98895b0ed427541dd8de201720a6c1dd015605347b38ff28333231c490414d829a0664486814d126602ac45f84ad12dd22fe0a6897b12661c0445f4199829a25ec055819912ee3df43798a010d7a153a500c0ab029a25ec0cc897712a225bc50086c11286110c5e14a01829a25ec0cc89771efa1bcc2a7ca9911ed06660a6893301560664490830d080207747b386bb1ef625745468cad136a237a0eec14d126605744bd4199829a25ec499902f02bb34bc4b7414d82ba02ac0a686bb20c90576055814d1ece3fcc055814d0d7a05747a8815d015605347b386bb0d7a3da47aa8199095a077447589290e62193c1e48a3915321bbc34281e319d512b635e85b489571cc451c41998a7e240461b88e7120620ac43488a107760fd468b8a0508e62cf438487070bbe1d8c3d38577043219141c880a70f250536055814d0956179455784ad165227dc0cc854e8957053425580aa92e30fbc50044ab8bca3fcc2a78caf18c5053625580ab14ca1b0452e85e7029912ae0558a650d8212ac78d89711bfa11a48398a2d12e925c62f682ab12e225045cc895a895702ac53286c10956354c0a6c467029929960ae89be94bb02ac53285c90b8e016c7ae44ab9baa02ac36084ab14ba29962f682ab129e25044ad853f1a6129766ea85c70ece016c32e858714ba00ca0a6c14d0ba23c6c0ae80ab137e1b0483287770bd926fe7a88da705563f4a40fc5ad0c6204ca3b4c0871f7117d64a48df912c50536055814d0d8217440ae90651e5e17b64ba894912c612de3988df889570c8c1928ffe886f2bdc485427794ca239212ec50d0e4d0536055876b02ba09740a682ab1b1d097636380ab0b52179c317825d0eca196c32e8d991ffe03ec723804309be12dc083849684bb1d9c19183251ffe207c2708e4711260db4175843682bb02ac25582771ece1da4055876b095617c413b8f670156082c60785ed0d7641b45db825d0d7a17d455d80d5137e19440ae8685092a1bbc5f184c1178e36725dbc653176d2aee1058ebf1c9a1a12546cf6717a62eba4dfc07f01060204546427781562aec255902701560dfc3608277195e3ce412285c708a21c9c2b18e4c84ef02ac360906d06fe09747fd89bf04ee0c7c06a8ef10be13fee433815d09292aee25580ab0d8e409c5dc8ff3086a091422b844d0dde1c9c16182c1157637a44054d8f9ff624c24dfcbb91ffd17d625580ab06ea0c644df8f670d7a19bc2fa85f10ed31da42b2466f8ce619bc6c749bf815612ac4df90278e3e405e1228ff38bca3cd62cf8564937f0c641ba8bb920d22ed43608f391ffe09dc06a85f1040a3d12264cff3125512ae2648f35015612ac35e89bf1bfa11a455f8d9d9fea24d24dfc0ab09561af41ba902689933cd405584ab0d763c9c79a80ab09561af435d8f670b62132483089bf1b3a23aa4dfcf7d1df62e647fa44c99efa132449d8929127a251429f86430de626fa264cf7d06ea405c818892d107e21f44a588f112be190c4df85450a862afc10c8bc718de1e4c23887fb099140c62398d17157e24d280bc3190dde1bcc6c7895312be080c7a784731636366279ac0ab09561aec7b3902f1ef63cd45d7895712c625244938bd30a7e11cc5388cad11c93dee327906320623dec3b3859b1d8214f42c34f35895602ac35d902f1ece2ebc5e986ef1e6a345c4944f358d7632b468b892d1dee245468488d2995b0e042d680d7036e3b325d7c64f0d0a400410582030526137c5d78ae301012ebe3a78cac89573cd405584ab0d821da483144ab81561b1c2cb84ab0afe2d4c723848308fe1d9c3b590750cba405c5d750759f3e221a79acf3512c625d405587311bf2252436088fd20ea3c6c02e897ea0eb02ac8348ff09e6b3cd478d90739a2e369a79ac2ab129e256c29f80ab1e6a1b04838c9411a6311cc531846f0c261cc449888b9110a211c7ce83bb1a2e281459e87090e0e177c3d186931a620e3a79ac931015623d44269069123d354e26c85e70b8d28c618c8d5313b228c40d28f349fe73fcc477506f83c602f47a2488b81b60e042d3888aa0db1634831506b839e00d2834c37517720c647fc87671b32196c7cf50678022042a832c59320c7287c2bf805b1c8d41864768945160a245a82fc73b12a5391e2e38e470b9d3dc61898f70a0bb03dc1aa4c17982e258282dc71d04021a1282cca9911d5415e29384e4a0a7257c4da88e082bb021c00884db02ba173a828cb750b92406e15f817b00d5405e1f484e49fd71de4379901a9faf14ac293843301052c0e38a8b0290bb21747bc85c696073de471485c6816b02d458185cf0a0217227d4c2b3134905f62708dd502fa128a656c64f19592f1e3218bc690bb137c42e4fa1833a069409b4f858b9218dc6f781b719cd3c163bb877b077637c266cc00900161c0440546c39be21dda2a7c54f0d8529964ab896314ca244a62acc5512f11b0e36185c8995b1b9c28d868498ab21344924b518776345c1c786ef18a92c5e07c8d069617266c4824a8d995a003454646c39e1215aa150c65b09c2) (ReplayFast.packedGroup 6 0x81c0fe84bd067601ac01880bd02a2062a04dc6470c8a18ec3af832d12ea3e7445c8885108e2e7c1df809b18a63e1254ac62b1b6915160b98aa28a87150c4a8895d15ee24ca2a1c14d0c0e150c4968ef712561e1c2a28bed1251151649c83c9065a369c35d87631bee2a2444c8935152a234a2a1c787060e16c44038af7116620fc43e8963140a0fd41da85dd0bbe1d8c2a285430aa6314c1c7833b0f4e06fc3c94807860e22bc41d8957076a28141fa8d1709f6201a7bdc009001a002c40a40cb957a0cdc0f480ca829b04cc4bc814d065a3f3c2f48f7b0c76190c4b9897d0e6a2dd459a90509f9f04cc7bd8fcf13013f562f58bd29f9f04cc4bc893712aa224446288530fd6191c32283c1076a0c1c5308f858bba2cbe3d18b2f0f193dee0998955126e0c1c60b4f5f8e0a07c44e94c4b8802312a7aac3c914bd2c4e1938b1287870f041e14ed78e5a3aba45fc00f117d19be338866e9dab0ca476a4e25864a3892677c35501f203dc76b4b139db62c4a04ac09519dd38260ad8e0882e700b40b94c3988ee30e245fc325117d19be326866e9dab1d948064ab186362ac2766c00d1da93a0e0c38e82992f325c7664b7786362dda110c647044133660068cd894f701a453d4f2d8ac6401a78bc3271e2d3af60098ebc8e7f190c39f4e3d802638f2465c307119510762d0841c9cd30c747344a8f8cb22a3a72ac50d1ca9388e3298e22979708fc5e54f258ca6416a26ec08909b9365e2b18d969e1f0e747ec4829885220a202cc2c300b130b60488093082d1cd63888c2c84431cd4110868e9b231cd4169868e96fb193c388867f1ef61a02099c78702652d7e1fa8aa096a71e045be8002950b10c432f48519f9e24823becffb12950cae281872284ff165c2c088510afd074e5af894a8267053413f81331bfa164c23487710b02039c0e9837506fe0cac327906516a61d9a195cf7d0656314449384a59e4a2482195c933122a23ac10f869283a704cc13f814d0b261dc42c081d306ba041c3be41d38266164c2c080e704fe05343b88dfd150a193c8328767016e0cac0e986830d02129438a8f791f092a166fb8d9107063d447f18a850de6266c4804d919b2224e44898f011bf7239425689269b2337dc5428901151224d2542cd17150a3e0a6b5c927109a23f26a9c92b12a2252c46b89191e6203c47034abb84123f0a543c54b150d05f61018d9082670534099893912f6258c0be8adb1576249a56dcfef109a239447e85ad13dd05f6099896312ae24e40a68913060e0ed40be889914be23920bec93912260ed418389570a7e25ec44a892707de41746418763163a29d43c54133829a04cc0be8abb86ea0c6444c877105ab2aec6b5417d84fe04cc0a682d5126624ac4968ef7122a1cc41fd881102fa23ac55bc21f15b62a92408c7310fd621c44548833156e24d42ee86f316de2fa432186d307960c4418787ab0f461f943c68cf908ea1a5216ac14d04fe04cc408817d05a930be49088c711ed0b561dd82d507ea0c345f588e885ab0fd41dd82d482fb05f4411c5a9143120468308823077b41b468b86ef1f060c343b18fd50c7233da099c27f029a04cc44c904d077a234c49589010792204454ac64f018e2824617833c90232dbc49a43bd829a09fc0998899209a0ef43278c7310222434482882b10d22284467853f1a2e281437787070e1217442ef867f0d021e8c6ea84351026156c0dd81d101821e3437584750c8a130421248118c9e31cc44c83070b6a0de43b887670c5a0c8c6ea88451fea204244cc5ad15290ef61dd906120e20ef4411cf4f1a2d0ef6183906d0b6a0de43b885ad17d2354a099c27f1bee3c3c0998833115224cc4388ef712023cb448a41338776193c0a68133077a246c4838d170dde1a040f18abc82670eec3278df712a224344908f390b6a237c62885ad0706039c55e833703c602f43408133036e2f4a1dec64f1bee05342d883bd0a7e208c4158869114223fc4268d17140a239c37787070e1217442ef87630d0237543d186450c8e07f46fd8812904716c41de853f1bee05347fa882285ab28142e882d4904716d47aa88d11046218444c8f2d82e61d8a1dec3bb107622bc482877b1a2e13ec38483bc9e1f37dc7af8f2d20363c3c4af501b829a3d5480d50719e1e243a836cf0f12ed41867878952a037406c8308ffaa0c7238475788cca0c3243479c88dea09b252c49689071e72236263ac67f0d023d6463a501b9bee406c818c901122a2714469501b87763fec80d88ff14be234280dc53f1fde2fa44704ffb92323fbc46b417d8c9e05f27fac0c711953f563b186431fe93ee610189ce82fb082467b89cf0e2a05f27bdcf591ecf3f0428d86ea9b1f0e0464b4c2f83c630ba6a9ca5f11c126fe1c18c9684ff09fc4df8dfd08d225d4516897a937f09fc4ab89630a7e25ec4ba863b127205342f68be10b52244c6c7877084ff26fc7b38d2f108e22e44a783bb1f3a281468b85d10bbe17743778bab0de61c246ea8eef1aa61eac7ea8cd90b921f94163813b04fd26fe7268f7b12de256c29f89bf0b5241c24dfc53f12de24c41dd88b9108e05342d88f9d1a2e281438387090bbe1e643d587c30fca312c4df891e98970c345a18763071e312c15282251c0d3dee6978f679b4e24ca7aac5ad11693ce61dd8ef1860e297a4dfc77106f2))) (q (q (ReplayFast.packedGroup 6 0x3a0c071904b936e179c56850498b5a41140da8159206a2f242d69045008e17242e787671db217ac7ac831b01c62fec3b58138a08b0e0c5cb503d810e02143a781590c9e133c18086370bd63de45e982891f160b2a80dc1590642101467e8f7902ad403603383eaa01724347728912a00f417c4a84fe9909e223446087a49ebb244c493830512262a9c4724d1d8b2e3472703c10306f6381c5fa4e4f88163fa26b5cd6b127133be18d876718d600dc0ad8c930c42393c00480bb068230ee82283ae81fb16042bf80fd08fe0e545418b32886310c42178f5c9387270c37448bf86361d9c61d8375117e268c0ea80330ca23fe44538a8d19dd3fee07e85829f9304246f54b579666042c5ab4f5d9eba173a635c32718d527b646b895713da24127c2c57f0b023e142418fc89feb1b045324fe38d7a0dfc45e4fdb93b228845034fd996720bf27e7c3791a393f266738df58b9e37d42e44adf92fe244c56f88fc9bc312ec2158de09bcf0c842018de69f6323dc3788a989f3b25dc03c88f89f331e142878e609f270c144674f89830a039260cc329064e205c60c8d8c9f0b15fc2c0842d19ce173a7b8c403080a3b3276fc57f00b6171a751c2c307d50976161825c949f040c5274e138a16119a61dc3211876040c1bd8bf50c3e40846cc4e0794420daa019c033006a0daa28ec64f0a3a17346dbc15317a535b61048eec9a630c443c94cef868a0eba655c94f12a607744774c9382b610842e789c389b20f5a12ec72704ba270a5e4c6530ca23b7c6b64baf80ce01943924ba9863636dc0ad8bc915620d0405d4adb87ae01ac0a98ab0953f0c6c1eb8d930692082c5468ab0946313fc2298509207917061c08a30899f193c38984d91f82400c28e85c1099e173c0ad900895271af41bf8e5094630c6c1eb8d930692082c06b806a916b3e4c34348b38c9e1c44805883f8d0a0914340481181f60e5458647ef99fa0a523f6c3f705e610523e2c32106cd1e764938ae5129111d623a8f8883d71e743d1803f03d609523bec1530761151618285450331111e48c8f311161106e1908a92800f2ad4382870305f218ec3348007145a3f9420d84470fda1fbc3d7805707fe0f1c207468b860a0fec6774573953e31ca255c2f30ea90ef62d783918d8222d219dc4e105f50ba627086ec83330c143b140d18266186430380d1125a24cc4808ef7125605243c3893917da24a40cc8375173d0666303892d0e622fb449486bb0b522454408864f1536234c1c0862b1b6a0664020875f11d60a9610f8aa283331d8c1818e51154a23aa0a4c7871266369c49c40d18266185c2b982e90f0e03444bd8a051a2e1744377906d0c9e0a8480184d91926082447b8a310331034609986170c0e12ac32180d106ea2e7c0a48d3117da40bc4af414986ea2e7c3ae8fc881a312ac099875f0c2e18641fa877d01a222cc41f89631d1e281468b83bb0fd6314c16385dd06760e3a068c6070c861d7430b8bed077a05240688adb124d03461fa80d082931aec35e8ba881a31d7c629875d0c72181c2d88a051a2e0eec3f58b510ba21774377838f07221d3c15090030d0204ec16384d90416080c152806b01021f943da80d1013e0c7c05d87c501ce05242bd806d0d161e8c703882e877b25144bf86bb077912ae09986170c0e32ac1ba8b9f095634c45f689630776345c5b786ef175e257a698c9490776345c5b786ef128a2ebe5d7864f1eb2400a255c94b095624ea655c1330c0e185c3be8cab12c6246c1dd8d1716de2134377895f11e2193c680c6bd19ed32ae655864f0a7e2fb45e18763105e22944368927122e0c541898a051a2e1fac1e086bb0bba1bbc3d3867f20061e4c21a84c1209132ae29f8bc3124e3e0c68b477d8efa1324645c5ad18971af44f74b9f8b52217a174c2e902ba1e1c4bd42e98ae61e1c1748543a096256a174c1331056185c30c85b10a7e0ba431c875f0c7619143238ee712ea22e442388850776281468b83f50ba217742ef86ef0542314c3d387a30f261ef43da809f1896202c48f9069063a07ec7ed42e9905614fc09986170c32181c5cf876317da0c5418982e910ae22544ba89490e6228b42d4847708ea28643c788fd10020be454c87590e0614da174c3751d9a0eec789854305d2322c4ec4b9f978629767d8892690571e1c69845738266185c30c882b114224344828c4f058e0fd42b9875f0c86191c3c389130776281468b87090bba177c3d187b5195515ce09986190c2e313c1638907121a181c52e89050a7e22844158bc311fe2fb44818ae50ae6233a52ec90d12160aac3c389128ae71d8c2b98aad1ee122f6104817d109709c413682dd0491150e743831906d2317c5da9074879f1d8c5648a5c829b0ddc751409b829a150c3af809b126619143238787127224ac454883310e20f244cd87eb14c20f3c27d8b2e900f18ec3ae895b14c6250204dc7870ebe185c30c85b1100e026c42588bd1b9a25ec1638f99140a345c2ee85df18a640a419dc7ab0fca0a9204dc5b10c0e201c3ae86390c2e18ec321809b0b6a0cec35e8b9f12c62fb44a44b9f9a2e1bbc33f8f592006257c53189448677256c5f68940813716c4403832d07ca1d7c31c86170c3216a42da86c10c561894314809b06760ed452f88e515ca0e0c709433b877e345c377867f0d021164680844f03c6) (ReplayFast.packedGroup 6 0x40d408680d106dd08b62d48fcf06420dec1b380d18486073c0eb81db1625026e00a85a90d761e1c124822d0086034404480850e4236ac3178629136e026c14540d1845a09243c380150d760b6c2f08247021e034430b903508c9178680d85c3206a185c004451d8a7218da16dc2490c9e2c3416d422d84921e1c00a86bb0b523f3c4068085022214740ba832902b602ec7c48c3a82eb05d43288653010105d6042808902ea020411681fd1e2d05d62d8844f0cfe29743778f791f4a1c9430384e901c21de43bb8175132e20ec45783cb0bc1265e4cd88ff120e347c4674813921a2a244bb451d851e204c28e88159466020228ec64f09c2113c8008fd50a39204e1938e23166d203600a85a91f9e09243c386bb05b6043c0688617206a265c406881503fa2ebc409868316c6116480a806a932f19443298082902b2cac4064813975e3a8a406c997089e020a087c619021d0b6e1f580d10c2e0b6a1f5c619067509263c380150d762b941248815101a0224390828b00220ca40ad8c3b19fa0ec41f580671ef21394409428b979228c4193828b07520ec43be81531d461a02390c0890c9e0a3c39082eb150a28c4519c32914652a165428b5894632fec22780808e430a3c3278721065228c2542c3270efa3c5a518c28f0c9e2cdc3768bfb08520202406cae5048e1aec3c388151462185c81a846505b7137c16d85eb011a3de2232cbc908ca2a54406844f08b219f45428082901b1a0c5fd885910192a5633f8681089e216460c83a888cb2a54341867f175e119254ac44f08b23064041877d0d022a1680a87248efb21643be84649463313c6e68d771892268e1fd8845860a26ca40ac61902b20cec81a815717923de46b28a5c84932b9435d85a900820e0c12480851b6a18ac81a81131df9092617e824903fa2d8c412827090270e7c2e6480d864e0ea2403c31b142a0ea40a9815b114e3eda3bac951088e2412339c1531d45118e1608f6a886f3cf448943d180262fea070c92707f63d02068ce8f1aee336c4e28c4e813740d42e14015802a023e04d80d0802b005431280e0811b193c1448bd30dd5005607086170c32181c00a808d07a21e1c7668e4d1e3617b4793849519be023c29f831b076630ec54d815302b610847db83810b5a1dc431586c704ca36d21e8c0e10c0e005404687871c9a06d421b84950a7e17b454d8421070216b418d8619176a118c314862b0ee236d436382651dda364c1d983d10dde023a21bc5ed1c9a125429f8437060a1d8c40385c1933a25ba046c01501c2181c19086730f0e3c6c24a81b519be0dd42e0808d1de9106e1908379083628841b44673864200540708617176a1e1c7b88b0d160219746e18ffe8b83254c4bb8bed1289023e3bc8f52802b1e1c07086070b82011400a808f1e663df43398fe31df614fc7e6885114c63fda339cf271e663d0c66f877516de2efa047cad7011d0056070880d0b82189c00a837513461dc43398b0c802b03843c388ad101a3c9c7be85c10c32185c781906313361bbc409876b01c2203478183210c2e3b643b38651002a13946e18cba802b01a41068687086a3d645188dc314120052409c3211db21d9c6cc8651004a37ac2e684031876139467e900c901b0de43138b968b831e1c07086190b5a17048228047101a3c9c40983811529204e781899b15123e0c408cd4f11f120362d6837b0c56204409b45c18f0e193c26785c1161a023e3dc8c6b0a3a0ca4270808e8a87297433f850300d512562a1895c8843237c15588dc85b737544db864f201236dc2e5417384163daa047c813108a208441c8815011e203400a82db0e6211cc29f819902e61a4a0eac4e11baa3de402c8f9481c31e1c07081b508423c6c789877707661744759831b136e17242e381531f6e1d9c0ea8a84884306d46358495065226dc3b385d11592108224acfff0cb613846ea85e708ce224c4338fd709292a7e4cd843685970c845da8c6b1ffe056c81a85cf09be3dc2070cdb30bce0b2c0708e83153e10340448ad11ef217443c38ed9197619443b3831b074638242e786bd1eb2297254fcdb30bce17443c382cb1db23d0c1ba85c1153d3a0e6d98f790ba20b2c3c390351db2170c65d86510ece0c6c70486bd040e1a043778eb29c133d8475986f31e3936ce4db82cb1db236cc5868651197536ce1658ed91ec617240a985c7136e03840898cbb0ca2136c26a8fa50ece0c0452e831b0d7a2ca45b28047037216b43b581349977205c40a880d173200522e1ced906422c3432883951d550b2e3278cbb0bd63de45e98f9505123e2c76c84df0b861384165903501021d3a65dcdd5136e193c77785c91cea3b643dc83a70e2a36ca52ec683058219fa070c78702b203840da8a5d17561ddc2e885c882af05640ab4a5d81c2021c04287870356297474185e70bd63de463582891ffe2bcc70483d701c929763c3833b035603840da85ad14ba17447bc8c6b05123ffc5648af294bb06740438f0b197618da2f6ca5d124106d62f6897a81c31e1c80d8159010e06d407081ab18d601fc81ec3290f710cee0d58159206a295403f41ab810a021c19d40e19e4e055c2e885e70bd63de4530877b15a2038478183b30636082c1a6410f82b240d408781ab0c621722741c1590b9106d604385ad036a40f4822804720923e840d283810262)) (q (ReplayFast.packedGroup 6 0x10be140808515aa0b7411a8bfb0e3e084416284079e1e1d9a121c72d1289023e04781ab864e3b6c013408f804e090c35786b70f0e023c81b81ab080e26dc451800900b2206a203c4070e521d1c6f18c490837336454c4407912e138444942438f0e009c047903703560cec81a8243006a1c54270800d0e8e224a0d5c1ab204601fa1f5c06717210f5631e872d0da10e5614283ae867705cc51089c70d4d0bae176874c85971cb46cf4035806a00dc35442bb8b8e17240ac8173085a00da145c48b1329090e81a833b103600340058037048509de35486a505d61d32123c6b7046a1aa2121ce9d1799077e2408e3c83ab1d3465841778e5a254a0b9c6a91bb21a92099c5270a461a92090c6a70a561aa2088ced50ecd043e22c8e6081fb026c6f5841a81370de46f3408f80d2179c73a4027802a185409985930b0237f43c3802706361d9c217808f0906286445f809b0bda3fc407e8c7f1efa27247ce40fd86361d9c5dc8c931ffd026e3b387b9016a2f22047c61502660c6c6fe85931dbe016c2f385eb1ef2173c1eb815b1f6e07fc01b4027802a185409987870b2616046fe80272016023c241847f01361d2481f8037064e1d9c0ef81db1da637ac07e840302163fd408740fd864e404c1d483b1057640b204dc0e718d60b2c7ff85ed14060c141f68354811f005430a81330f0e37f423480270b263b7c2e8808f1f023c6403e408f802a18540998dfd00b6173c0ad85931dbe3de42038787004e11a463582cb1ffe10c44d286ed0dde1ca454f807d92f628ac4ba40278c2a37f42c98ed9004e03f423f827f1f0a40f401b40279db218543c38dfd0b26160476f805b0ba217ac7bc808d0b9e056c6d88395084e2c3452e86bd1f023d8200ac08f004e044403e8121013600543c38f610bda31fc7be8f9d05563ec200ac02700fa048404d8111002a1e1c0ea8baf02ee0f5c3928173056e2bca0bbc015004e044403e8121013607542f385031b8605da0eac6bb0636090c3298bc91b1e2e7c0ad8ba907aa082c61d88b481371e1c0ea809b048e0f5c39380651146118a123c5e709b2403c6e18d43081a27341728fff0cb61bb204dc1d50636026c32e865b1ffe056c64986170c323b346a182e5138630ea0eac64f099e026c38a8f791c2e0a3c36e900f0819048603e8111004e048440383b307b20f5c7f88f130bce3fc40ea86ef0ef1075626c8dc31efe0a847ff412180fa0444013801502420752121c6810cfe080c105845915b508b632186d283ab0c6c6c78b9f02ee003c0ad8cfd175105de18d8bc90ecd04862678e6680fb044401380150b521e1c1ba901b10be01f42018f710c2e14e483487491e36091c07d837506363c4c3bb83b30ba20d1c1a488190c6e41ac674812113b103ee4ba88fd03ba25fa03ec0150b520dd43b8885f0f0e0c6c1b38369100e0f5c1ea85e70a7601f46e2834b01f6048459486171d9a3e9c121844b09aa1c7c72c4111804e208c00a409b9e2a3e2c2068f790c3239d2013c015004e05dc04d81d502221e1c1168e4c813704440bb809a822305dc01383ed002a16a435d8787022205d413b8f810ba2055c206877510260224172828b0ef20ecc5798bc91462004c78f849705fe08040a9806b0a76116425a428b9f06387c3798f4f109e23042a242778c9e0fac327827682eb25ec4938913108a23f2088c787002a1aec0bb802703aa03841458f810ba2055c206811105ca05d4194815b15e63e2405d428b804e05dc3c3801503aa0384327828b07d70bb41728f150dda1bbc5e984e102a62d3417fcc3b15e60c9c040428b8c9e009c0bb8277881a18645818f8b1ef2055a0eac5a900820e0c7d0840d011207520bbc027002a16a420284031f9e1e1c13b801505161e1c2d48fcf0086009c20184050d7622b41f5804308ca1ddc2e8881905fe185c29c84bd0c6e148c0bb85ca85ff003417f44659c3e119429c84bf086a1bcc5ae895288cb003400580091512205a1f5c97b12fe378c29c84bd08d22afa17fc00b18920b6e1678a98851700542d48fcf004e100c2028ae50f0e09de76686170596043e78d8f7d021e09263bc83c91401043e4bd897512262ad447e409b8f0e0922013c10f0f0e009c04d8249892a17b4124842107f62c64772890c821f043c0428089004e026c00a87871c9a0754116c4950a7e17b47f8822d0e020aac3bc83c9121908b64b788471172151448541d58b521b0402083831b5618d46da410f802a07543c38027013616a41168749021e3b3430b8539206a091c7ff832704ee0eac1d48177050a3de431b427787663a4431b85d10bda1dec124c3fb1e7d091e29c847d1c623e6a116c1d50f0e026c1f58ecd0c2e137c81a822d1ffe2d6452a86731b2908b626f86170f0e196c6ea85d11ef23e54377877704ed0756013809b002a1e1c72685ed077a091c7f884950a7e07547738f1b1efa1d8c1828a0083ab0bfc1f58ecd0c2e40d40ea832716b20a4432e877d03c1075630b8fff0422196c6ea81d50ba23de414482c501a31bbc3bb4027813600542d48fcf01a20214116878704863df401385730219009e1218f1b0b523f3c190836f161a0854013424386420a3c5da83b102b631ac040422d86420dec3c3836706d2317c10a80fb1ffe2ed45868f1b1efa009e013854e81a316a47e78321045a1e1c80d8ecd0c2e) (q (ReplayFast.packedGroup 6 0x1a66730869907552c462e88d7e872b0c9c1ca4b0b8b1a326c3fb4b03810e069c4fc8e6c95e7390c08585670022180423040af8ad23a9405780110fee3f9c2c1454f8b4e153a03dc70300f5274e0e78be68d330ca434c42a793a61d5430282a7049a3862577c61b1cf52b7e3b18ab3067a0c2c3c683c70f452b6e325876295a3343406d87830006115c2b64ac98caa1adc2184a9fa0de156a099c13309c92a564bc89ab12f92a162a0853f12b12a0e32686b10cfd2a0606e8a7180ca167c73f418381ba0dd451a8f45069219ec0c4856c827303741c085a7030604e242ec64d0d5e048442e4a5587922faa523c1d90eca048435387470db2318c00544a38c9e2f4c342820b04060a4c280806a83273ea42514191832606441aa4a3385f205b45ef47d58a6e07cc3ea88049463082c34047a98d6633da0c7c18f02ca1ea2501c7071a6527363b989c99e361dda4e1c2f904361ea420a49c18ec6291c1a949a58c9a3b0245ac42d09210d6e073835a878737044fc867e87830f0481983c283af075c12043578f4e1e8c3c988b501ee0d5a4cbc659110d26561048b531f850ace1598294932708241be8346930b0bdc37b8754928b331c50687550ea605c442d48bf846e3ad217ac6f705ea1d5245ac7af0f1a03dc00b48a3817a357a44bc6590462048243dc947088625ca1dbcf6d10b61e441db840e90bf0edc3c8485d8c9a3992232c6550d6e11922e7c6b91aad148e29185ce90471c04489482193d225d240fc0591cad206635f8e6a902f1ac43268a5c8a47148c2168df4902b080c6c2481392fe18f44ba480d8cae1964040480b921e2dbc48948098416303a399c47301e229c46718b470eba1d842a587330d2226d41fc8992900f194c10086808ffb27f40358785057e1a023f7c37d1ca11df63268133163e19fc5d785428eeb195c32c807e8e432a6447e46ab8cee091234fc97f1b3e25d234cc3271aa919d632684551db21d9c19480348ce710b45d846358cae1d9a2f0c3231db50bf611b82fc8b8b23f449c8c811225170e3b284328ae7193c716454f819e15a2281c5a71b5e036c1c088090b4e0e044c282450ee1133e2d18a18896b32bc3748caf0cea1bb224bc37f2075121633a824488fb11545fd446788e62a02232c7471af1118e2488172841b273c5fd820d00d2117a218c23706f237745a2442f92c63fbc472425b8242121429c825a88371cb44af8b111289101e47589351d5e24e21f3c133085a05ca1afc6b7046e0de471380350d52271c216836d05fe391a108c0270422091217fc6270ee10a2e3a386ec85030e0443d41ab99f6103a047c027011e06ac32b86590caa0a2c0ac81a90501049e32684870b2e37842c18771024e010a145c08f0c2e009c17f86b703561d941af815b001230ec01381ab0c9a19541d987871e360a2a1afc64d0cb2195c6728e4b03ba202a17fc0270356195432c8657011e185430b82ff09220d7c51082eb0d550d7e1af8e5d0d5602041718a3286bf3bcc173881485ff009c04781ab0c52189430b864d0caa196432b87650b521dc43c382ff0d3e00dc72e815b1b8630ec60584e5097e361c1f542ff897a12d401883e71b850a06042807f06520a02162c3fb124d0976294852d0d4906ae3c381aa8423142c5e241ab804e3c8401382110d5e1adc0d5808f058a0d7c40d8747051e1bb42e284e104ba0bfa1afc6191b16378c624872908350b1601382110d5e1adc56a80fb02233c4c7918111121e07744734111822203ea145c77901f50a063f783b08423009c56a81ab011e185430c817306760a2c16282bb042228cc2e18037084e2fec33f86ef0502038417dc5ad20890a063038627208a0a02162c747051e1bb451984e1006d0a2e30c8eeb001200d2108c0270356023c30c833b02e62b547ad82bb146600dc213842d059e0a2c108871f1e36023c07d87771e2617441d985cd058a054c03586290a1d0a2e013808f0c3206ac7ad809b05150b3e17082dd0d4d0aee17182e70d4d0a2e0478f1b15aa185430386270ee20e0c0708281932e2c2a0d5c08f004e022480e85290a5a1a9435b8767161a22aa047c027011e195432687870cb2195c0d5904b19ca208440582cf139106ae3c38027011e19543268f1b0cb2195c04380890106056c81a89b70b9e10342e885270a460a0435b86991c6a06ac3bb87fc85031aac1af862d0ee106ae0d581d595be25d20d5cf131e460444577890e82233c6c4cd408f8356023a071c48f1bf9023e013808f03aa1e1c07186af0e3e0914145811081c71e1c013808f15aa022404381210266171c2e785e71ef2056c5b2808301c6122c21986a50a420a0458682408503174411b81130862038412d8467040e0346068868084b716a425e825b0ee1075626f874510b9023e541808e81c73a346fe408f8f0e009c047904b1dba038c35b86af15aa084438f8f1b05761d9c19080fb03aa05641d38f5b15b23e942e382c5085a397a0ead04b1dba1adc3578ad504221e1c38f85cf0b9210b47bc81d505023e5c1d642bb8f0e009c04786af0d6e0ecc3b389c10ba21dec07d40e3811e1e1c013827715aa412c74680370576109c21685eb1ef20bec2e780e3010a0cec2178a5d0f0e1c7c78d80270d4e0b847bc82810ba22b5420383a9058a0c841088ed108621ddc07044318706207a203c085080d) (ReplayFast.packedGroup 6 0x2d5e00980111a3a165c23f83790afe160c0d38b569c77194c75d4dd98d7a29947f1837f1bb138d611889e295f73bcc3a6808715f5326e18c831f1d1a326a157c4c5055d22d632a82e518c222d41454e3192ca15044a74e278afe160c57981a71c8615a2712c91b0a8e2472711c9090a82241270bc3f5125d382647c88ed173223c205dc0bb00fd32164ae860912cd2fde5fb89649893165c35a8487190a14b465d46918c8e1d8c0e3869091af312446b4c9b99361a926fac37d205537ae35882769983144c6604de581e234a2689c045158319341bf82090f5209c415e8d129423166c56081031421344e1048d129bc7004c3298fb89bc3193410487a913fa1e048154dd1863a0c7c03f4dcd8ba216ea677c0d706e60d22518c71d1461339e1c085ad191924ee2d48593127635cc4a548bd8d7a22f45cb868309620112194c32900fd2b7e2d18572956b193c63587b917f60ca422a807e8ceb19d45fd43d182421aa45f38f2b07a113e60f7863b156a19a46ba833909f210f43b08ade8cd71ae41bc83f78b521dc200bc701136a005c55687eb14061c343af830f06221e4468c898f07ee19aa63bc77b0baa2d2c4b24c4f810e31da5c7c90914de241221dc78f08761e425a3c31b075d0ac637385270dd50a0e3a28b8e81030c6c14189b101010a0e18d8089051e30ec1d4840305da339c158834d069231ac3b38c4f041e2d1c32d858d00d20a0c04784e2989f022418d8c6b0ece160c1078b470cb633bc03484e305050ac618d8c3b051e0ea42018ce7010a02c40bc8a8d056218543fb4081863602041a38349114e0ea41d781a11b9a002a040c31b06ea370c4538291069a1d9c32d807f1f3e02c41d58dd1001606a462780809ba3021c2064dcd816205e4546815f0b1a187c8348e4495cf0f245734d41880635024d3c5a70702036c09a4943891e097473647fb974240e42f88d7e84f718ec21e8445003e15045148731145a1d8c6e881c7159616e466380a90a321e4c3f187fb09961bc480f89cb04f60a7a197c1c70c76174c2eb82a70f4e34643ed86691c320cbc4a142a79ebe1c141534943838e38641828d91044d070669d85410886092c330878710ae232444a88e512f61cc431d87630cca19a403e81c10e0a1c0c23689430bae01ec4d38e1892871d8c18184430cc2373480586690aba078c05e88c2928325244a082ab1285376668e80449b9b1d8c4ea83330ab935166a283aa9b870ebc1d481a1081936de2cf8d9f0ace30f4069c0d300fd26de6ea89b700fd36ce5da807e9b630c641ba866f0ecd07e61489046801b07e40068fba97a3196411d8bd10d4d36ae32b848d1b4715fc30d8cbb8b0632ec2bf4d9f9c6e3a126c9c567103e39526c6c6810cfe082c22e806a9b1703742fd8566810719345758ae30105361639688e0968f0b041074083968e020a68acd15108d35e63a3800a9aef1a9412c86ac9ae33e845104d659d1a1ab40408a2096471a9c090874c81070c747a3408183522c8a03fc07f010602040054d5b9852161a6abc60912d935562e987a29a670dcc5fa4d2b81b61fbe2d08cc2806b0df402086bf04121fbc0be88bd14a60c7c22780349a1322fc64982371312271c0d2836b091a3aa267bc5411ae133c630e810a99d32a745c084a099c32f345e4840e99b71aec431845b1b0e12fc3178c7c99b323e41bc892298ef02242064c4f8b02165c6e04c498886235259cc37506912cce28585648ff315942b3850b0e950b6e69d8c8d114d0ac618d815f1876103450a40379f421032019cc631fc500c6388864f18ed0036158826a80173f1c004c00b001200346958deb0066313c7ed8d7707f6002c004800d006e1dcc0188c4905b61fe46588dcd10731cc455b47f985b637ac0198c4f1fb635dc3b9803118922ccc74786af0d7637346ad8f7a85b71dcc0188c49001600240068cd905b500c60198c4f001a002c004803106fe3f6435e86b71ffd00ce5998e8f001a002c00480311bd61e1c6f187f9006635dc1828ddb1bae02f466d838319c11fe63c38de3001600240068deb167231242da82f90ff2353c41c8d8d06de0fb46a3403386f200ca1f9c14307e62a82599c593001a00240058b3288cf119c3ae8d0880670034005800900660c847274cb78b3a32da60ec065051239222a4c549183933962b485091649338e0738b52943b164450e4cdf86323942653cbbf194e25b265dc57d034e05ca4d4c2f903de0fec1828aa3081e085c3b183c5078e32f419c863f13512d1e18c831d0a7a3a345a34c87890e2aac643852104ed32c63268be5193738ec3544c939312123411b86b30c9a048445f8e25006a0c8c5a08e231f910fde3d18cf107ee0c14187835904363862631c379172d1cf6262873d0da12ede22a856b00b21a12251cae3176e2b545998455094630f2355c6ab1fe5317e2cf8ccc90bf0ee442f4c198caa2b52607c31d1db51dd632c8775101a020c72e4b6796ce375a5e6cda3124d2d2648c894b03a634a44a64a8596922a144a54bc987ea3eba5e2cbd71ede0d6237cc96512da1be44b44ba7974e25625dfc949088625d25d4c3fb12392d265428b48972318742c9858096cb240c465892896c72c2c4fc80871c852d7667e8de507552d4e1fd8a6a968f069c2bf4af38b0615fc0d38af281bf019c03480df001e084a589cb031c85)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15415348518ade214268ec0d51f5533be182905c9503004c68e473d8c861cf2527c323149d0c7618e8a80933f0c646774325864235020b0c3191a65057e4cf80d58646057a03fc0d500fd053e0a7807e82ab055403f4107820e01fa067c0cf00fd0336066807e82b7056c03f40b3816601fa05bc0b700fd02c6058807e82bf0c9403f409f813e01fa008c01102bd003e007816099e3003c0af410b801e042a5b0c8fd147e2522524c8f30baa23ba389c0d90bf6292222fc3e517a61c4437784c9164e235422f8cf1122625ec4b6895712c618245f689490b52318c162892716a63d0407381b716c1117e59386bd0b26318c3888a650992117c5ab832917921c4c49c8dfb12251c4e37783e509922354678445f964e1af42c988d50e22318c1f28a6509921c4c377864f08be1a0c0f18adf19e3266c5c74adf9eba255a22fc59308be00442138dfd19e2160a46acb270d7a13245e98adf11aa29942c680af18c62c2c2fd8b131a21235659388bb164e2b7c26483e50e2a2f4c38886ef0bf6167c54985670ff2318c05e818503f22b146fb8ced11aa35942a389069acb35944cd89069acb21443048d539336242256fc6bd15bd2c9e38886ef164e25ec39887209a1724242da892e964f2c9c3278b0d09921bbc758877898e72c9c38884c90c9e31cc5868f5099771bbc4cd4c738dde31cc4a88d2711dd31ce37783e514de23cc69389669887167c5d24bc191e626cc4b34b278e221bbc2648aaf955e05d459388e91a4e2482593c99b1c8e2432571caaf02ea2b8c47f8a5511d12b8e3bb885d1c7a391a557cbc10e620fec54c88e8826b02f4073813491ab2424465892e90a321447e6857514c603c446a4a938bf636da540c20303c1269e5718db2917b1db431b488b953223f44778a6f11e519e6767877689932b5c2648a8117a5132638883e50dde193c33c831911161af4264488b917a269c68d87710c5616b444548bd86fe082462188bc8cf31c441f286ef0c9e2a4c4d386791526269c68d8b9f155e2b164b1897b12da35cc4a44aaf9526269c3b885ad1a362be44454a4791e6236c51f893e9117354c3bb85d511163b3a4d3c375099318ac3bb885d09921754445cd2711e5217676789508c5735ac4bd459b98e631b403f415182a201fa20ec1fd1f7d0f9638887890e2a3de42cd8bd30e22193c20e81510b922b8c3b380b30c560f940c5441d8e2a3de4327841d00fe37542708eeb1b6e009c35782bb0515107642e841d063a1ee242ec7151ef21c4c327874b18be009c3578a470ecd107638a8f7917a617342e48eef1c521b6430a800b18d22174013841d1116317a42ec01304762172445c0bd0b361c44377888b1c02244a445cb27179233b47a0459b9116166c047488b97a6054c38a8f790b9a1c444c086ef09c21b741938b4d075d166e5e981530e2a17c42e684e106531ee4193c3270651132e2df8c670995153e3b2836b03b6366218fc63915a904e609c806a8227036c1c085a7008e04e456289a70336153c2cd811311160c7c22e8d0b155e0d2a2a7c9a70702169c562819b0a9e163c0894c9b81b63d9263dc103161531267508c04962f32bc5d0882d0dc9283e31d8db9061e0c441ac8b17141d2bbe190837b0b5e040c6998d9915de40825d6c3e11759310e2d68b9697471954586459b8702166c5c6cdaf0c622b121a2c3450d2e3fea5b2c9431f22123465d4afb94c2376c2e88c42944b004c2468cb093c71ad42438b8c912f0dec2cd8c051316123c44b81a913c61d9470348979746225a4f1c59b1316123c60281a91c0e271c19183251ac9268619d812104ba0d9474448979d1a15f45a0481383520cea093c6b5024e04ca3a6c1e3158519ae2f885650ace3b1c22b874a87cf02d43c3871f202e1e1c05a82d507ce0dfc1bc900b0bda0c1462f8ff3017a10d46768ee287cf02d42cf877086bf17942cf861514ca27bc63d42e188d239b216ac0b50b3e0b52086c6b706f2043216ac0b51b12091c62f8ff30bca2682123c5a704270e0c69d40b5816a0e0c01385ad1a7504ce6248a24821b2b0c52c82b9042502d60998027011e1e1c05a810d0cd63c6c12382e105aa0d7a170c81312723ddc5e1892685ab37dc7aa8e00848f0b54472410d816a1e1c78d8133011e043470082e106be091c16a435f9a2e24aa170cd1712610b5668b88d2848f031c5b28443018e2824465892c821b3c6c4ba881312ae2efc33240b5821a009c2c98615143e038c05a410d804e0434123801305aa023c09987871e362f247a08f131336386a16ac027068a1adc047835f144e021c042874c848f004c1a286b71d1a0f9c12386a9046e2bea086c027068a1e1c78d81330d6e01fc44b82310d4e1d3417082eb010a009c03f8231068a1adc086859313c6287c022810b06f209ba086c02700fe023c0868b4117923d0468b9031125904ce16a837f004e362435b86270b5218b40228dff00fe171c26a813285ab0dfc0138d89011e1e1c18f862705a912462488276901b16a40224775863a326a339c3791a750d1632b865900fd04ce1a286730eea04ca1f3c48d17610d16293874d20ae021440683e6857f061415f834507c5392e1d78c3b0529391e34488e7186e0fec55b4e3d860a0d4434483fb02ea0d4c1e48f31043e1dec2ea88f29c770fec2074d1d8d7a38ea384c7091a49) (ReplayFast.packedGroup 6 0x1abc203405d925224c402e892b08860c8c3508e288d870de468444318f0e24e402e8ef7125624a40418149161e24c4357881686470174495832312620524357875d0c72020c3c38a4d1271064e1f2859b03261a02191c017122a052419186b50b521e1c51a8939133a2402191c05d125624a4221875d0106155a010c6b70862060c44c83230632011408640179c52052400b805d12561ad449486af1262110c0418e02802f1b0c0a487871272005c010864d02661e1c3618939002e008468d81490c9a234c02e892b010624a4526805d125605243b08f5512020dfc20388ea804301744958083029224c46f88021120238f47028928802f017449586c311a624b47b783511dee1e1c49c8083029220cc45488711792005c49888178c9a2932361c6c31482240238ac45b18fa205c71b459b8caa166a02ec05d12021b0e714808314c10fa6140811280bb1e1c0a483e906fe23ac49c86c30d5e193457386ef18921c5402e893498930fa40a489390d8619343578ae717de1a0c22e859f1b1601aa5f7c59f0686082c33e8bc59c6e15b2573c6811b1a082c1018a9281a319343578a3f03c60342361c0831e090fe61fc8635835e10521f4c1490106167c64687870d8624e207ac3190bc21d9c32b807e8107174407a892b0b3e159431a814901ea24ac2cf808315ce1e1c51a86af0d6a24a418c867311d611841f48a8b1a1a078c63d463581062b9c0a483190c692e0618c89b095cf052407a892b0b3e020c2e889010f0e24e44ce8931187a261e06a8aea925f2f2c1b7408381ea24ac2e88149122a1e1c49c8bc9010624046ed80bd1a2229ac7b78d4f048e23aa041c14901ea24ac2cf85d1130e36bc041814901ea24ac2cf8d89130e17446d78e3d11a635fc21a891511d61e1c49c88a910e224c46f88caf1ad624bc2ed85d90cca19b43af863f000a03a469c4987829203d4495859f1b1223ac3c38939106622a44c3849919b6145c4984a1f977201fa4c3c92d122a052407a892b0b3e362447589290226234c7b7803b1a5224bc66680bd023524ce2d3809c8aeb1ad4099418382be2b2207ac551029220cc4548871030603d435a82810b521e1c51a88d3127224545e485d5125e1ccc4968ef71ede005c4988bc50aee19345c040f5925205240c180f50b26362447589330aea24c2499c149030603d42c98929088624cc3c389390baa24bc30a80e30afe12346e0874c926705240c185931b56374453e89b1126903d60a481830ba203d46c486b70b5a189c3c38d131272175449783e70caa37543a6cdd10ecd03d64948149030623ac07a85758d5e339c4698407807619346748bef147d03d6475892d0aa23bdc41988a910e224c422187871272177c2ee8df108de07b433290590f221e8c39c898f1a5a184c07a8574847b03042ad41838292060c3578931120226747144183920205240c1892d0b261e1c6d589390baa24bc50f80e7047a24545e48a6a847b052406a81070212196411e84310d4e1ca474d84068307261c2d681831c52234c022903112020524499874d15cd261e0c1853f0ade24040a48833115221c43c389390bbe17744c38899122a2f246fb8e5f0332348410a81bd0c722f9c536841914ea0d5a4c3c1490f0e24e446990310ee20de44994183829216a43c389390baa24bc399892d030622644698fcf126724045048ae7086a078c5298df28e67121c7d94183920224545e48df7199234847aa821503c6234c6a788eb0706261a0a4c1831256009c4978ceb02921ccc35d89330b521cc46248a35122a2f2455b89ef11d51cce0c18027125e24ac3998ceb8baa38a2399c183004e24bc49587330766357471447338e66312418c83751252060c013892f029224cc5458d6d03c6080c4758d99147e234c0818d7312593126480878714c224e2399c7331b4e23ac17c89151266087c4948183125620cc45488710f0e24e43988aa30e121a4c188830f0fd6280c3d1846d0f191cce49989151252052446980450e663f8c475803b043e2a72399c8d312021e1c7328eb11271060e0a48e7511aa193c0c186bb145d060e0a48e6712661ccc4758e750c9e23544948c49125a060c675883f1ae624ba675c1e30cf6226463dca3f11a5060e624892d1252060c480878712723ac40a48e750c9e235449987310d0a078c6758a389893167c7338e7f18f6312273fc183029239d4733859f015e193c22a8e7b81aa1d9a0c1c1491cea193c733859f12660c6466d8a35030624a4355892f1ae6128c4964e7592661cc43c38733080d39ae0838b0a9ccf1ccc47589151cce24cc10f81490b3e336c494811311a600ec54e4e6792661ccc47589151346240272fc91517923322399c73306fe24043c389391d62397c1c188d31ccb24545e484ea8e67052435e89fb125a218c49489331cbe245441988a91b4e1ccc4694e5f829239762cf8c629cb3194403f4e57961615a272acf67107d39462d387709b4f24cc71485ad07062e5c6d3455581aa1ee20f4c1e90aaa2aca727cdd1069907b638281ed184538f62cb8a1900862aac24386291bf938a63c389389c37081c4d645558eba1d842aa4e018fba08a221dcc310cce19940f4843a9bf7195c32c8f9e9b831a5c6e04db397a636326b5c589143e18542f28fdf1e7535960d38e9a9a830c0428f861b0afd34ce2ca8c04854f)) (q (ReplayFast.packedGroup 6 0x2c2c5c88e93016620b46bf84350f0e0a94485891311d629f400b881b121d0a963fb8b911afe109c68880bd0f0e0a941c282ff0d2e234c2c98f90854b1e1c5e5836f07da100c2e288cb002d083608082051a2235fc3c385931bfa160c12f861b0c3a019c0c2800b1c8636fc106877106ba1d9a106c0bd0ed6083435b8de72016327400b420d98ba02f43638c61113e1d1c17583ad03aa083400b425f813a27847d6420d919623aa102c5931b160404022820d1bfa160c30d861d0c4a3a840058d111c860dd418c8a35040a1b1c11f8fd11bf624c4356420584663a1c16f8269040a07ec0358451020d08363c385930202083451a89ef04be0a942e885f705b60c7c1eb8080863f164c3c389ef065a3c6c4478ee710e203ea16dc017140a18aa152cd7f16c6344212fc593041a36ac6e882a504be3442152c5931b5637442fb84610ad2097e76d807e841b164c08080450ed6083475085690aca38dc12f8741054a03d436342a586323ed42f98233045e3cda12fc5930fee039c71b87871c8a021c6e0825f0d8e125c00b8c510bd9097e246874c841b040466884270bee14146e8820d0c3637043b3420d8b26362c3fb8d9d165104062c980fd070229e40808daf0b1e036c31886250bee325c6688e6c820303f453c85930f0e0e04080904519ce32b40238027041a005c12f862b0382193c51e82a50406082c33d813d00d6135c219846905b61cc461742db8c5624b43498f3107761dec6ae8a49118e2472152c0fd0b261e1c080904519ce009c023820d002e097c31581c108be0a941c0864f068e1a146e88f59131a109c7e08dfd0c361d3a152c3b30ef6292442e884d1269097e1c08103140e27947838d70841b339c2c990450f0e28440138ad703cb3d840e0cf7d0222292442e82f90382175479889ab12a507067458968822312941fd8f7d0eee1bcc4bb8ab711f1040607e8a790f0e040408886b7183203ec088889701fa29e435b8593020207040f28c19195507960478af1149217540ee8c1912d10706047831b0702253c4b285d50eee35743778bab0766206c1a382db1b850446080808f01fa0c6c53c8787070204543638e4d1282070408889650baa31dc3bb83b3175639a47868bb501990446221831f0d41040600b810101fa1e1c1c08a790d8e39340138115128204440e0c7870b2625d40e0896c82230eec63b410181fa29e41c086b7008e225c35b80170f0e164c0808cfb12ea2f5448f410182020be469788fc82032f242078bcd18a2039c51e40fd8f0e04940f281010d6e044407e900b0bda0c144f383fb0b2608344ce8f6d04be25ba07ec5930e8234cc30d80fc84bf29842a28afb1bb6154c726420d92ea25ec51684690b06052407385ed058a29aa088c12503ca040435b900b002e04444ba8857119225244bd8a2d08d211c42368149145225c42f64111802e04940f281010d6e402c1c185931d6204442f68741020605246998a3d00b6186c12f8dc106da271c6ef8d168223266c3808afb004e31dc4a74101824a234c0f281250d8e225c2c98345008e08344198a3d0202229408885931f223a6c3b3848d0d5a0c0c15248a5923e267447f48338b2604940f286c7068a225c10688a5123e1c0441948a58b2604940f286c7068a225c10681110b263e443b3848d060615fc2c1861d1d361ab4152c2151545083648989271f221234671858283cb04942c9878714ca2264469820d1fe2079407d420d8b2604943c3889914ca234c10682a50556229448688e703ca2abe0ee890e914b08344cd42a59216266c4ba420d9e36079480585ed02ea1c0447a89a312dd07966d586551f2104962c9904503ca2264152864d1b4636ac2478507041a04943128e370b02039c080813d0016201c100823b0dde406457487291402005c4528c5111d122965e48c81002d04963c385930ee219346d58da3091e22648228b25024a02f406c80cf0c3a367c0058807040208ec3778bd120322ba4181872914022f2400b8ced190223f2106c1e50b26411444c82a50c9a36ac1068ffd139d10660c283ac824b164c2c0812511790a962c9878714820a9430a8edf0bca009a152c2a515c61bbc563864f18e90a9655a8ac7155d07962c99045008e1e1c3b58a3d0206079435789eb0b2605d4520899b14c22b1c2e88c3d065107963578175004e2b8c5208ac706521ee420c830303ca0a920bac2c502e9079638381e4854b243447382a511fd079656d88e9114a20bc436891907920cdc19a80c90186079256dc02714c229244d1885c958f3d8470f8f830de623e44d1897694832b1c00b49eb921a391c47f4935923a175448c493185da3e1a496c9671c222542283c507060124ae4bd877312ee2174569492991b6031c4a64901811e2e3a475cd2f1215234e00b8f511a5e3f4a447c90b13de28d463f48718cca1ddc21a8b10906704541c1838111d233d444748178c363a9a3a0c61d1b7914262848dbe8c4316341bd8375015d0d96547810706ca195c356461f8c42187c00544f3861e2b6a0cfc4f3033e33c2279cfe1033e004221dc95314de25a2218c589091e15fa0f8c7a300f607c4336403d80aa13ec279843b181a00f20a4c595131501763a089ea802f1e1c49c805d002e24540a486b5010616a451a8f2e80bb005c48a8149125210c444b88d30b2619cc475805d0647) (ReplayFast.packedGroup 6 0x25a42ea8952912f1ddc7c18ad31716254a04bc6bb0c56025c0ef87b88f4b2dfc4a5462b8b5228d204bc64f164e1aec340867f0416080c315845900d6113c627809707ae053c50a409783b21e1c3278b270d761a0433f820b040618ac02180970dce14ac29085a9097918ae01388292005025e00b8027185638bc04b862b07761e945248a048f4b0be44378ce083b3363c3d286bb15ca1e1c15781d909020ca4426c0171ea20eec42641d98c9e32c435481d91db51e963c382af0e7f193c35d8b27004e1a0433f885908b2113c43342f58e7e0bd43d2451b8c9e1cd43888f670cfe20a422c844f0112146c43341df8632077c6e8488f8ace159406c887315fd19ee06d85528047357433d802290d7115419448678dce1bac29384e2909b0fd42da8beb11cd20461d4879d880a100c00543918112021431142c786a2243460889b311cd0abe1638551055e0e44163855115ca26fc3ce828110221bcc31a86f315122e3a3cec02703810e462d7896d004e023c14083911ea10b1e57285af058e255c66d886307063ab40ba42c795ca16bc1638cdb10c60e0c3ce881192462044487479d90c60e0c2d78ae51512336c75689ea858f254c3798d17002e266c6c78900855f213415785d515a50abe6c7884d0aa215042d88ae50b5e1aec24c879d10ae22544648913060a0b141a98215183e1d8c5f48a75182629ac31c864b1256278c591896307220b1c53680f70b6a1e346aa82ae909b25fc2ea877b0792363c48748239b6228d2077c0ef01d62642284c93d12962c3c4ad443b86f6394220dc7650cb2195c03f899687f3164c646433f8b1a2c9428485688487189468841778a822fa2068cc5f067e020e42e876680ef1cb43c3897f00ee03440bb85a7010626741fc8c2081a301dc396878712fe3df40688083048632344ce8c2084871cb43c3897f048601dc068808311f20dec8128a548107020c52d8c3487f301dc041872d1efa1ca43268ce715d2226461a821512464094664424380ee1544396878712fe03448228f1b07ce10ea068c5ad00ef1cb43c3897f1efa020c0688177109a01dc47c8d890b52164c6898c2107ce106c2ea882280ef020c7be872d109a03440bb8d851182223439b87390d120fe41a88a350b52164c121895f007614fc55682f900ee1f7412943f98e5a248c39c87370f0e25fc6c280d102ee409417c83f919e638345018fe8909b03440bb872d1b0a1e1c4bf8c35109a17544b4808f002e3a5c778484d986a1cb43c38a6112fd0346396878712fe213478e872d109a1e1c4bf89c90e5a020c7be859f0ee20dfc47c884d1b0a1e1c4bf8cdb01a2090a426c0831efa1cb42cf87711b0a1e1c4bf87370e7221341ba837f1246409447c82f91c1a103c67983f91fd22cc42ec831b12d21d9c62f885d8cae196403f484d8106167c3b88d85186a1cb43c3897f07923df4041872913363c4c377864d189a2ba4340824304ae078c51f88f8906711a45b948238e5a25a2386ca9f0cd1020e3c3872d1efa1abc0418f1b0e3e25fc80b8635811e345c00b40839efa1abc35b872d18423c6c4bf88f912d2267417c87370e72243c3bb8d2f0ef21c3421d85db0bb2020c1d98fe906360ffc68686351b0919c625286710ad11fee2cf90170ee103d607a8ff88e9b0c845da874c8f771cc44bd474d961a31b44db815b064a1734682800b1c3a2c0234bc5931bfa160c30e90668d2b1abc3dd467b817a19ea108c6550ece37443ba84e1091a08442e1467b87661602301c603187617242e685250015180e0ac89b88bef1ae452c42af855e16f42dc81470c1a2f622f9cc5d16b9154e1a5820b141615a41a484551ba10d2e1a58553069d163e35c8a268b030c6459c45538eca2edc6e843f7935e0f7c1fb44a58ca639621fbc603135e27f410583f7069a1d946e8846588aa1a121fbc9af0416180c4fe85630d0a3c9472c435d80d21c6c5b84345864e1d9a03cc911070a239c1a2835d07ee241c60880790e5211944848c350caa1d9c2528017011e0c9c2c6848d0ff621ac5798866894b1d9c181878716a2244a233c08f002d11961c2834511ce0fdc483835d08ca163464680de88cb16c4483835d120624147118593191a242c3c389130baa2c3a1fbc8cf07ee241446788ff06ba03c4694859f121232344418aaf12150fde47f80f10aa234a4484808f18a2005a1aec6b507ed0d161c2834506ba2e7c481435d921a233c47388ff08ce241c61b8078868b243447f88e71f1e242a191c6c70ee101e647388ff00f2243c1a284690646243410f8694864701e41a2890f119e239c243890303ba0c8c4854079870a01e42c98c8d121628043c3882280f33044473890d11fe087c03c835312160c0c3dc434591ce23fc4878345160a24321a2c90f070a239c0ee890b172a1abc3268cb1144a27ec4f989ce863f087c73e8a0e85b70f245b783c912a635744b442a58b02080663481070ca22c32006c2010ca60114085808713f21abc6468681070a0af473c823100190836103826a81bf04042c9820501be18942fb85fb0fee39b444e8ccf0ad1037e1028787020201142c98d7f1a2202f462e820d084e1184033806901be0fac4f08f9f16162e4474982a50d6e19cc23282351e3609ac031808b075a005c6fb8d1717fe244a152cd7f041a109c6888101040a118403389e11f3e))) (q (q (ReplayFast.packedGroup 6 0xa402484f8912b00a40248d189123012401489a8831f00a4024818e911b012470c4357805201241ab43b780520eda444c0490052270a442c02912890f0602483c0910300a4543487d8052012459740cb8052032a0f5c04903d51a2e024868a800f012401480068a8b01242a2485b8052012442d45e38092178a43cc029009222da43ac0291a590f4e02483d28a9b00a42a6400580520124002486d8052012465f48698092341a28bc0490a2d21960148c308f2f00a43cb4001805200023c7c0290f1d1e4e01487928f1b00a43c64861805201244c747b3805201243d947af809200a43d7479b805201243cd479980921e623d5c0490f55015e02480568f4f01243d3479180921e423d1c0490f451e2e0248c008d8700a43c54623809226f22bcc52d0c4500562f28014862f00a418b44a19c6e3442221cbcf126d0fe61418d78805b37442d280db114900ae30d861d001500a644883f910da00ac43a802d005216a4221886914321b0a221c02d11610fe64988889005621d435a83f90b521e1c51a8673112a21a404a899b0e0222121fcc931111200ac43a86b50b4628d4434802b10ea1e1c44a899d14c22214017c5d118f900ae22183f910fa00a4017802b0c1222047f98435094100ae1fc887d005600bc2bc46c3953a2192221c029005e21e4361844311091b0e49888890d86218444688690d5e00b444c88b110d9223649888890d86339c43046c38932045402288791262222436188850d5e22344348ac1080e2192446c0290056031c08d46c390f200a4017844287f30fe44428931111200a401787870b2622544ce86c310d21ad4102887510f2110e22184a08d870fe4442802d005626744348a35132221b21fcc9311112193435783f9134e1b0c432876d0f0e1d046d58da3112a26845e580d50d4e0dbc3948e9b15321bcc44649a790da00b4015899187f60d624b8c7750ecd0fe649883f91111257e30d8d32926b0ddc527458b8b162912498c02d005e3562278c6530ca213c2496c30f1a6122d6783840b05da22d2495c319046e3a541b88a231bba37ec1a4473b8e762afc20f86d092030a4414481550296135c03548cb810a021c4088dc28c5717543158958912738ac44948c99aae258a233c16908ce23144ce87ea918b37b43bb48c18d06109c4e748b99b96247a459d00b099e2502454c3f70ad6117422a80031c9d2286252856a812312943414071829e01aa037c2b70ff101b60f98668809b1afc66f404b8a360352024c06d00de012c0388049009a024466a8c068a3711342b24093891a1a5a048c8c5012201dc6634091812222e44648655185a3db41d983bb07da0fec4548b591b4a269a048c8a11172232404980910792105a133c73504ce28c4388867f1ece146c27f8f59135e3d2a133c8b304cd22e63c388c4915f042474d48a5889a15a2385c655091a1ab42bf8d650b0517664b68b7312c50f361e685db0bb21eaa1e6c77b0eee0f3438587aa913f01ac71b8a1a911719fc340845d03fa081c549806a90cf199c3bc81e307663bb2423c1fd040e36da41fc4e1064d1cce2c88732906f041c05d48138c9e20fa3f5c94f0baa2592292c89110a6264227dc2ad1d321faa209c5250dd10efe12e881282d3266c53084fb07ea20dc0b4830718a6104c1df9029066e006c3d587d313ae06fc641870103e9104e1df809101260fd420940218caa00823f5c66319ad018618c89e500c22fd239fc44d013a15a22afcbb500fd154e2b1855f0aa5069e58389db034e042a33cc10306de08fc33c800a82af17940ab46798b2a1d02278c0cf0ad10b6e009865d10cd077e0ad85cd09e2180a03ec07d0d6a077c16d89b100ed18ae5d4891d174e29ca16dc07d012a0a0471e86b50c56126409982db0cf222bc41d88ef0a2e253a33cc6790e02222a33ccbf711ba247c68f895a85b704cc0478017179234bc1dd81aa82672394493896301e234a44b68fef08cd01f604a8499004e393416d86790266215c44a88c911fa25d44b6897b00fa0be454c8e7d0eb21c0c38285150a6e1ffc40087af0f22175c09f8aca82671fac5018133117225944b7884719f638c42ea87090eb233042dc46799c9a1eec398873e85b7181c04a8e4d004e079416d86790e7f04cc4b74679812a393401387310556259447a85d50cf217b410f8aa30ebe27d233cca05002e009c5778c770eee0ecc0408f1a85b716a404a897b12ea2db451641e5892a2fdc642860903b30aac4b6413385561c0433c409784f629f204ac6bb012a025c0ec864f02661cfa0ecc787012e02540ec859700861aec03b889f004e079416d88fd12f60be47c68469109b12f4298875883cb2294489409783b2025402187870d76025c426808f03ca0b6c452c9051212387c53741e592da258c7de8b73086a11a45dd4097812e1aec32781e5004e023c0c941e5812a1e1c0f280171ea23da42da8e11121107963278b0d012f02540ec8385173d02560ec80430f0e1aec3158097012a009c047889f002e2f240f2842f124d07961dd8fea812b025c35d87870c560764021809503ca227e35d864d190d025635d87870c56076404a896d112f249c4b18de511c9025604b80770932225c3d2889f11e6256442189690c221bcc17c80950ead227e30485d515a6257a44bc09703b21aec3158897113e292403b8eae913f) (ReplayFast.packedGroup 6 0x2802006c0b318d202cc0e1810105c227ec2c68927058a02dc3fb8e6d01ce042c23480870336188428388bd1c6e2974403800d0ac636243ba881e816f27ec02286250c36187416e800b05760b3c11d831d070a39e420e40b383860404170858d016e18945928c3d01661d9a05bc1c302020b844fd87f7016e0de41ba847d020d02de73684690fee039c0e1810105c2163449382c50c4236ac7cf80b71a2212845358913103e2b9a310c97b0f762cf41aa42e193f6070c327864d0c4225fc4bd82dd0c4a0b8455f41c38d7618ac2cb81c308b638b42b48ea10ca2194c7cf87f6838718ac35d8aa90cc2215c4ab8095049626fc1bc837f124e0b1448983050d0602b433a85410bae174c53a8f5d0f4e1f440fa81c30ec51a0e39980268ceb1aec3158aa9012a0de4493837f12260c144ab89bf11ca031c05685410aba3d7421a81e30d0618be31c87628c5719d4317862b012a26fc16284b11e8119d638a862a8c5f18ac38a8b9f06f20252315c62b173e0de417dce6f05f518ae31583bd1b1e05d2315c92712c6239407885a90266336c5a9891285c7138c37441d785c6075a301c651085219fa2f0c3e51ca9177e790864d0d5e19d2258c2090d6e27bc5608a53069612c409645dd818603244a244c98f2e380220dc31b0d5e1ad435b808f0ece121442e841b0ede15a216dc5ef0536054c681883f0c050ae630089af0bde0a1c16d426f86ee3f141b5426d84da0ae413744bf86ee2e0a10fc96b03b3087c0ec801711e6385c3c3896d09130eec5f5421f843e24243c38488843f02b410f89650f0e25b41558c1912cd09c618d8349068e229c5a388cb151a05e467880110199087e05687870df2076447980771531087639b886083b31e1c4b680ad12ca1c0410f821d04e2259c35b894d0bbe17744218489121207646c488db0b2616a44ac8a85127e0114556846f10b6308c3aa81e30e522b0c3154489815a25944ce896c84e309c44b642dd9afe250c592410d8bc2043210fc0ad12ca167c3c3896d0e020aac4b38d891aa5087610e821e84e302b4155896483b316b405689651b121e1c0ec8966843f1e1c4b6421d815a2bc44b241f7885a1222096c6bd15020dfc1048c4b04e201140968ce711863afc1a78dd11a021a0c161845309921c920c7c455068902b605681f70e5201dc398864f12ce1abc67386a71132242410a891d17523322056c1f705ba12fc4b3821f15ca0dec49f810112b211cc3498215015a0fb43e28e16815b1e1c4b682dd11e60be425f896703ee087c572893f0202256451c870908e61a4c10e82150ebe1d7423a8219022a210c3ac8a991a8e103c20a816d09ea14cc48483b3031e1e8c4ec85810f1a039c05e80ac897f07dc16e88f30f0e25b43578ce7113224246a7891c85f7025435d85a308b6147c25f862f1afd07de3c382dd11e6236c17d821f12ce1cc417c896d1086086454c8c8f1d1633cc38389690f56193c3e981f7065a2c3468541f78cc224240fb8375147e2e7c49f421f92ce1cc4479891d1752087c3478bc085f70b7447988db0d5e0bec04a8407127d0bee357864d05ba0bec3408c4d03c6291a17dc59f191a1abc32682dd11e60be43c3896d0dde0bec1c288251b1636ca412c96900ee3a2a17dc59f191a1e1c4b683751aa50b764e989c515020bec4848929008a09c610486bd06fe09b413882dd15822094545884a92530bec645890885f70bec4e2894d13a624fc35e878712da236c02289291bb624741bc8d1b12b233b479c801701360bf44b3873108e62cf24e2ce5d13a622ec022878712da2714484834b1fc5271646d891d138a2bec4ac49d38f0e25b41de89d31212281448e8ddb017a32a44944a0586f22e7a4e9c37f173d1226244900285b3071c0e582d88fb71ecc3ed8226932319344e9868084a72644129494396262c2a11ac943046208d4614800b020a1fda501cb6111c9157e5dc855e940316343108c631402194422a8af9015d280606a81071b31147e22d84bb097e147c6dd8e2c8cf72c0c58544b38b4e0e0433d41398702394422b84b3027127d63b4840a901f1eac407870e805b168c0168ad08c4327d422a862093eb18846348e6a93e7036c4d7878313e5204e1f2881293e70df475b49d780fe159a4e4c2151659118e044808508c5271e3bf8fdd10e51db63b68568821b04346b0804493870e3c13986ea841b0af410649bd81aa0d8c05d434b841236241bf8ae10ac20d2a4dcc68519421a1a4dbc2bf0d091a3632187310d1a14645e340ab85820b0c1f280ab08aa3744796834c815717942b58ff3094a02ac52e49a980ee26a24d9c6510ca6033230fc1a102f60e6466245238c3e148c73649a98e5a25f24d3c45506523b1a4d0c36b042a0262148c2911b0526463ed87b2931f241c2a38908928b1e343d141d383a634a2498c0f1138a34a448448ed865e28a20f2c1e514c520e61fd873110722adc4784839907223b209bc0e7026e06b420a48ed91e623b467b88ee925b258c6ed89068d1f1d7c34748df9a9e23da45bc8f111e623dc6b988ec914b23dc15588f4879b25744b38de511bd00a6014892c809301241e645258092149227dc04909f50bd6014804905e900f60148049007903be014804901dd07c602481f0863f012418f42a780920a9a42fc04910bd0cbe0148049065d01ee024807a89f3)) (q (ReplayFast.packedGroup 6 0x840f2897a826b0404062410b802a042c1908f508217244c006897501f63ba40068975129223f40038957177e215c65e86691ad207b432085dd1a6d03ee00a80c5016a00cc0ec8949000e255c564897b19ee04044b140c5800e255c01981d90a8200345df88e5018a32d448940ef845e0a42062c0b5002a0c640628ac9021600540068007006607641ba89570a822efc7a280ed817a156a062c01506ea001c4ab803303b215040068bbf12ea25ec31d870c816b00344bf800712ae2efc7704033801a25d40038015008e00cc774808f002e03b44894047808e009a019c007004e00540068033008f008405a4033802a0c640038027001a26c407d40158066005449380070b26225c4b6808f085e005a019c5ad002b00540198047042623f2023c927001a001c4ab8bbf12ea215c02380c5112103b64ab8bbf076a35ea062c00d12ea07bc3ae8668808f00544938007122603144b6804702023dda023c007011e005c1c0824b008e00344ab8bbf0ab604d462840c5802a244c1c0824b008e0404162896305f204dc69440338066001c4ab800d002a2efc1258e41001a0e041914015924e00340038957177e25244ba88e5002a25ec01381d90a8203b418880ef007627a46a580c5000a174c2ab40ef802a00ca076c00d000e255c01381d90a8225d44bd80b38c761d8a019c00712ae009c0ec8541001a25d44bd863b124e215c3dd87631ac623b46534015924e23941628949000e255c0068bbf12ea215c00a89131b1203ec47e8655006607640598ad5127102ce2a0830d1a9203bc059860f035e03b40cb40ef8e6e14cc5e18a3f0cc61d4a059c54110c2274411e88648067003400380fb042204ca00ac92711ca0b140038015011e12b400b4015801a001c4ab88e5018e2efc4ee81d8800f001c00680150066163405986b70ce636ac06f81a7160e276c7cf8a4a816700cc00a8007008602cc070cb070c522aaa059c00d01bd00ce00680b3002a038407a803281c302cc2cf8963002a001c472800d124e03ec078865501de1ad4694896d01c2220a077c655000e167c4b18771070a038656a8927000e23947f780168167167c4b18015000e23946c486731226249c1628b18802b005400680e1093202ca070c0e111fa00344ba897b002a39f40ec863b0f76001c47288571456086409c89631fca11d40778d28827300344a085a3000e038447e82f91fe2010c3dd846915321d6478d85311766347208ec16d00af14dc02b880481c300540ec800d12ea25ec31d87bb01c212642d18d611166249c16283051b72258c53589f11455038600a800d0167037c5624015801a00544a080b301c21c7c3fd8ff106ea0752070c00d002a25040598ff3089a10d462f8a1f1c8102ce00384cf1ac21b04162835f1e810056006897512f61eec24c80df0be9001e0068007048e0ef408081b4800f00540708f51064200344ba80e11dd2244c059801506f610ec2d38551000e30144c5810317ea14a41b5811b83522882003c97b11fa00344b186c7001a25d442b8499000d0386059897b002a0dec2d3800d0a060c6406d8c9b03b2221c0ff81cf13ca27644b188c901ce151c2bd84a702722f12059c01506f610ec2d386b5008e2e34019c00d11a62e8c0ea4015802a00347f84015924e0fa4489830511fa005400689751dd2169c07d82f91ea2195471d8345078e00344ba885715720ce43ae80bd0ace15a42e884351742303434d86ef00f61c2c122887503b2232405185ba802b249c47e85a7001a25d472882c50702244c7748305002a258c422897b157221dc31c8b65127100567288381124e244c182800d12ea0b1447e885705f2171407d81751c760f1c00a81d90a8e2a8c6dc8b53042e18fc07b89c10f1a1ca403d8a98802b19547f985e502ae3bbc1a2842702e500360e1800d002a1abc32680330166339c44c88bb07a22fe422a846311561d9a059c0150d5e070c4a488e50236003400a80330b3e32341bc834b01c100ce00a864d0d5e070c4a48033011e02cc472811d03261df420388fd06f219cc17f8e9e823b02cc4728033011e005c00689631fde249a059c033011e005467385ad208a3d42019c033001a258c4ab80150c9a1abc4648c8908d21aa410a80b3124e04cc6648ce7122502ce0e18949001a258c4ab88c9191211a400a86af1132262408d88e4806700543268f01161a0b1200ac97b006600340e180b308be193c006811d002a317c35582a110261fec1a1876711160c9c7a8411d8386003456240b392f6258c4a48957004e33dc0ec403392fe070c00684a7157d003600681c3129204042c988e500661abc3268dab139e078c059811b880e23f2059cc6318962b7a019c1c3020223940228593001a255c4bd802703b21504059824b18c600cc49382c512260c142758763078a2a9c53580e90d8502ce0068957038625244bd87bb0202239433088fd007602cc19680c511fa0be442b8a0304321c843ac82ad09ea382c3d340c18236047454e80c1035e1e2a059c1c3020223944a488fd007600344ab8913018e02cc073811a8167070c00689570b260404472802703b2150448980c701663b2c2c18469038625ec080800d1f1a31cc342810b83c6280a059c4350ab500362c681c30202003435786bd01660b740ba8f610bf619c425140b3801a1abc0e1810118d2) (q (ReplayFast.packedGroup 6 0x317c3a68f288267037c2cf8127824e179404041278ee612540ec854716a609442a240c5815a2eac4cd40ad879201f42cf80ad049622ec6318b97018a045e35e88d50c9e222a062ca8919b2409427588e0815b01f41e4832d018a045c2da8017022202b445680771512213c47c82f9026634943838f810eb2295c6a385db07fe0ff43cc87a71fd21f0c3e5860d0a2606cc10c854d0b7e02fc0a34117818a23dc0b48017115a01dc7578976818b031409a41118b3e17947f989a7187a3b640ad40c580fa0f242cf80c501f717443bd40c58b6a005c61e8327010223a477f87b9124502066ed80bd0acd01f6011802712a201f404084470102008c477832d1dfe3da445689528103008c4a686bd0102246449d8c628103008c41d832d0ee60fec2a28a8514ca27b203ec023006f1dcc726402380fa154407d80c50eca008c2d6838102021dc408880810cba196c32a80cd004e1b1c75f803704b209ba040c0fb00460e0406287650aa2020408b802707ce196432b80cd132d045e0b381d881032eac2a88d17002e023c3f589cc80470314011808103b2154404780170caa044409b4081818a008c32a8111175629ba011c551004e07640118551004e07642ea811101f601f46ae89cd022e0ecc1bf8f050102049a099c2f70e11045e2a8802703b2150407d85d5018a18e41e741118aa20314326802703b204441d98d5c8223031432886530c9a1d9407d8d6d02220dd42a78f9f0b010446062864d0221031607d8551018a045c2c9813303b2009c0478d89002e084409b41338baa03ec0628ad51e09045e09980c501f61dcc2a881170b5a0e0401b8027011e34ec0c1891f179a2d2a0c1c551011e005c69788c711e905d624488f0806f076401b895b02cf1c04537413981420d5201bc1d90baa16b407d83810ee21824782831b0baa15446ae8acb076604ec1388347187628541328036822f031403e8551022e076454285d50a1222e469480f111ba235c76241379756345a08bc551011e005c06281171a5e247a08bc551011e005c062830d1a2e1c0446e8dd712b5031607d807d0266044435785510ee604b44b880c4820b0cec15d83ac818b01f409981110d5e03ec2a88773025a378c65888c103c6339c062893d11b228fc47840c5826601f407d811119ce1abc2a88773025a378c65888c103c614fc08281d9011e031400b8bc9022e0c343b18d39141a414c1e0864b0c9203dc3c6410582660444357810482672be407d4023804603ea088c551004e07642ea877301f601f4096811115ae384400b41278a821544093895d1072246a093c60910a1045e48b88d1147e23a2082c5410baa2932071c61b01c503ee07d810501f6242c2a887010c6a2e3a082c55108cd03ee07d81d90baa3e04082813300fa049c08080fb03b2175409b8f2e820b049c2c9855102722e5c03e8a810d7a03ec0ec864d1b56368c08b86a302ce0fe40828b9082cf17547c0413980fa049c2c98101026604e41c28c8c827301f409387730aa203ec09981011482070409bc64f08be0d140fb8696826b237c490413381f607642ea8d4d1eea193c5868f2e824f03ec0ec85d50a8201f40938903120e182454b8777086a1bbc34a8a631219049e6a681d8822f19343578eb517ca095c46040fb8aa2023c758801700fa03143b98169101501f63b985510b5203ec04a8fcf077a01f408b81d9011e1a0c00b8169120e233c7f788fe822f1dcc2d480fb0aa201f404a8fcf077a175408b8b571e5e2b4c1948f1c822f16c46a68907119e24c447f40fb8ee615442d4807d01f6005c47580fb021705a400b40fb8ee615442d4807d011e07642ea88c480fb286403e40c5804e193404780c48147028c0b38146818b0f942f08f590d2902d63c3800680430c1c5af87630a8216dc1658952802b164c6198582801b174c21f8535098613f2003c0150042165c05a8fcf002a00842cb80b51432244c00389570d0607642a0800d12ea249c1628305016625ec31789e2816b008400a8007024e001c00a807d122600344ba8ee911fa255c010868303b2150442b897b15662084023cf5f197a10f42ee84f88043001c010808f12c600540068047016a01f47a840b5800e023c69f8927002a16a450c83bd086d011e047804700fa234a010c963001a1764010873708ee145428c897b0d3e02d45f888fc816b00540038183077a04ca010c00d12ea001c4ab896303b202d47bb88c90066176423480150932215c01087910e0a0bdc062897b0d6a03ec23d87f10ffe32643948a4300ed03ee0038957001a03ec4ba4021801a25d4003895712c6076405a8f77119200cc2ec801509321fcc0108705018a11ec07dc43d0c7e1992062c8570e620a9c51440b5888a174c54b40338bae15640b385ba80431fcc4b181d91a52039c2ec80071eee255c006897510ae1e8c01988e50042249c16280f701f221d442d8bc303320f4c20740338f462ab4075885b10c221d439c83fd0ec60b6444a855b022e1052010c0071eee005424c8957001a25d41bd85af004225ec23d8673050210f431f84ae804318ec39887630606268200ac00712ae00344ba885712922efc00a803303b21504062837b00420c6407d88fd0202258c46481ed152e174c2eb87a30e1a156c6228874804325240038957026a258c08580b5006607642a08015001a) (ReplayFast.packedGroup 6 0x43605681110135002607a8e6f06f60dd405687870642026c3b385a30cd6019439f80090ca6193452286bb02b617cc28f84030a45002605680f501360dd41bd85a30cd6019400489e118bd002607a837506f6026c2d180ad0cd6019439f8e6f06421d9c0ab865f02b61ad467e840306c2002405d8d050ac6373a07ac0ad0f0e026c07a88630b46409c3b840f5813602b419087670b3e3fcc242877081df091c08640ad816a026c2cf80ad01ea19cc09a80ef11ea08ec54c41358136167c3578a350ce6177a07ac09b0b3e01f407a8c63026a30dc47388ad05f2387c3aa41358136167c6318375146a19bc58640f5813601f40568773043e242c4b7873101ea23d454c9069175503d64b78d611166037c6b9849481df2e8c5d540ad8cc2026c2cf877306421c040568673026a402c24b8e3701de3b9c43340ef86422ed44eb81fb01dd02b638086610ee603d44528135015a2a6207ac7010cc2026c07a824904772e8c4d440ada01641a44d4409b813602b40038023064208ec11e8ad71c9908f619089b1013508ee48289b1026904b603e89048137026c05680070046254c76b88ee8137026c056c7730169026e05680070046026c1bc8e4d0ce61adc17e8899101902b604d8c63000e008c2d480ad025a2412056c6bd18c60de444c85a9015a011417e40298c7a0f544e586670b66131c0df8763053e00a43f14219802e24da10bc4c709862512109c9af012908460f18c56840b2dac37586e71b86149c40842038e5e12aa0ffc3c7066d05562b588a908ba19f47a541398cba226a089c8690616044a097c103064230142c3848d16762fd41b78b41025e26f40aa8bca814b029409c41f787ee117445041ed9b8a2e1a0f2c0e718a1077e328846483b30c2c3c941d591021f320e7c7110572080c7a5845d18ad070e14489ac83833ae42bf41b980ce168406c856d111e118204ac51b012906d61ec892a834f146c4eb419b8b3a189461f4137879233241828e708227152c3b14071851e0a24480800b09a6137403840fd951e0d946ad40e393fe275a06dc02b1a6500d635f8209026e337c01a40d38c0a0c3c1a940d18d7e15ca057c3ad05760a52055c5b511cd02562b2856708ae034c03540918bde036c19381de80ff22a42b084a50d0900b605a802d00fe3602016c02d11fe01fc3c3807d124d00b6016809500fe03f406889170122246c4908d7303b2167c62f86ab0222362c2528ae70156367a048c78701fa0254474858d012202bc3388ad5179a2f245f540af8f0e249c03f80fd005a025406882dd0ba216340578a4108aa0ca45698922812303f4016809513f60e1407e807f005a025406880910cf62c2c29e82dd1b2e117447480e304160d3464a83b31b362452071ce3701f902464fd858d015e15a41a1809081a3010c35d88630b46116c28f84bb070a11fc76084a5148901fe07e807f0d5e044c06f80d080ff044c068807f010e00b407181a701f624642c680930c3a08145c88d8b1ba219345738507033636cc6cf8d93117a158c52e41a79a360342071c095005a03441c28d1a80ff025401680b5004624642cf811301a2024c06f80e30d5e1934646800b070a1dd46c58ae71b662fbc6c98bd100fd03460898917016a008c48c80d10d5e247c380899d11fe069c7f985e518be106c79441a7805a234448d809511d200ec17c86891c4a2a642378aad0e72094a068c02d11a2246c05a809511d20be4068891d0c12101c51f8d291922247c67980eb000a1c0453f40d1805a025405a80231232167c3b880d10709044e05a80231232167c016809511d220bc24c887f070a336c28b891e81b717bc16d87810541025604a80b5004624642cf8d8911fe036c4ce891e81b7025435b80b5004624642cf8d8911fe193465d888a812b03f405a859f0ee617b4625807d11fd00b601681a711fd00b607e84b3012a0fa4089802d0bd9025607e84b3123e036c04a876b0b4e34ec490863b1b5e15a44f984350d42249a0d3c0950ed603f42d381a7191a04d20d3c91f0f0e2674493409581fa169c04a8770807318ec398866904aa28b43ac843500722d3a07ec91901f7008c05a40958f0e249c2d38383070223fc4ce891f01f60254157871317a503ee1c1838111fe1e1c493899d123e169c1e481350c9a03ec61e80fd07a2118c1208cbb1321065e61e85670aca033c06c845d0ca61ff204ac095145e116c278419382ee25520c1c20913fa000c6fa41678f4e06f441e40198032007412a413793663afa09ac07d016904ce7308b751c361cd2093c4c30ba616e2062c59f18c60bec431407d815a170409980c5015a01f42cf877302ce04d409385ec826b01f406281330b6a005c3b980ad02ce125409b8193026a250209bc07d0b3e02b409985b5002e03140b38321176a31ac0c18773092a065c4fb81371281065e190832d0ee60c9469e8567019e034c5ae8405001606e428e419398d60c845da83c90b3e0cb43b98183064a34f42b385650e9a034c5ae8457080a01ac3bc800b0af20a243778412830702c469e856682cf16d400b859f065a037c40b8c6b02ce0c843a0827f0016381c1928c5d0485059e3b985ed1a7a0202099c0ad079201f42cf877302663f3c1de85ed08420fec275413380fa031405687731282037c24a81330bda04d609a81379ae6076209ac5e51fe6))))) (q (q (q (ReplayFast.packedGroup 6 0xa476c80b11fc2162c72b402980521bbc041864d0122063c34a4083805201645d580b480930c14065402980b2021c01480b500ee0922014c09100b21e1c18d80070b3e0124014821f01063332024c6ef175619343578ae6805316c4004802d010e02441f4878700b201dc2cf800700921ddc2e880ad012a026c014864d0d5e30f45f3821507f60d6407888cd05f2029a014c009005a0e2c02c80870f0e001c04880770eee0fec0248d150b62174405680a7153233ec01488f8815b1e1c00380ad0122167c004808707d2016461e864d0d5e275c12e80b7092102b65a680090122037c1c88a170b3e28540d18d0f0acd012602c8787012200242d8808707d2167c0038cdb1c7a1ad44e687790ba20ecc0d3865900920e441df825d1646002c0eb883480931e1c00380590122002401680870b3e336c3bc83cb07f627342e881a7037601dc1c580a705f233ec41388f91a6a01243f2829e814f1d5c20a8531035a02b204dc05900ee021c04a8a9911e102560488009010e0fa40498e6d134a037a043c091010e167c6c4408781221e1c04380950aea2c1c4ed8dfb0c4a2c9204ac0910b1a1adc12380590012011406f80930c9a08d4445810d041a1c92043c7870122091c00486b700b200b42cf80870c9a3b0c4458045175e367c106821515460c1448388cf07f620c2043c00900b2024403b8095043e167c3c38007048e00b45d589cd0ef217441d980870c721d942b380bd18ba24b41d7827301361b4c48740878012016404880950f0e001c5d58779076627342e8821f0b3e091c35b802d0ace159405e8c5d125a151c30480871c42029c2138bb1035205ca043c087010a09dc5918469042a15ec55180f11f25029e35b80a701120412053c6b700b20024591800b081a08c412d80af00d2118204ac09100b2044416a409181f602d4004802d011e087c053805912a601dc3798a89120a362454c88ee80b302440968009005a01641fd80b50d12198401181370129029e05a80230b26029a096c09115ae016405a80f5804604b2053c5ad03a6252a048c0b5004601644a7809112a2267404acc191209024605a802300b220aa03cc30516a606645518251039216ec2dc80a7032a108c3c987c1014607fc0a34059812231ac02c807906520d140588655012a1e1c71b8a7b01e902566358059026a01e602c8091176a196c1d380790dd610a404a884118b5025602c8bb5074e196c03c86eb08520c6c2cf81870ad101e602c8bb5074e02443778079108221cc56c800680f32ed418d80790b3e159c05e817f013901e602c83a70122167c0ce4059812a02440d08bb5063601e436d83ad05860164424815708a2115439341578ad615940c2893280f3024404a81a1176a01e40ed815708a2067c03541db812202540d08079176a0c6c0c3c0bd013a2ed40bfc0950e521e1c05a85a706360c0c004802d1bb605fc1639045201505fe05a82470bbe2e741244079812202540d08bb506360c0c32d8009005a29c405e8185030e03640bf83ad0f0a1b840038c43084e15840d490031546085435486b71bb601e20d4c52d0a4218da0d0c3270dbe0d120cfc765064e10a47ca419d80ca21043fc410d8a1a2cca04ac10d012a0c9c3b28289033a1b944c684d7188601aa0cec095064e0674213819f1e69067608686dd012a0c9c3b28be30b86113405a8773162d02560488b37021a0a245da87670f7206741d5819f0b3e275c2b280951b7e1e1c1f5419f821a0a2471b419d821a0a2471b8091166e2ed409ac0b11ce504360488b37021a04d43b282e9064d04d65da815b076104360488b37021a04d45da80b1076104d609a810d01221d9418d83270dda10a42b285a7013a317420c4135821a02f40488009005a174442081a100d60674161887317a60ea41d680070eca0c6c0cf8c5d0dda224c5288134833b2cdc51b86e707ae39843b2865b01622d72086c19d021a068628685010dd10436048819d108204320cec5670ad6168c43584b4821b04341a28e491742055e2cf8568821b02440358a7b0eca19543278b7901e90246004809107460e940d08bb518d6056c058814f0f72350c0ab810d10e6180462782e2821b0024627810c82af159c2b585a3096904360048091074a0e8c5da8c6b02b602c40a781a11a861d9c32a87b9073204343748e5300d60b041a680f4821b138c41485010ad5026e1828db8812300240868bb50cb60e8404884091a861bb4214842d1afe189473640918f0e04345da83a10cb6002400380910dda1bac6a186ef010e06740d4859f0eee17442b2844d08a20c040564091800e043404d8091001200b4214859f0aca15a42e880bd026b130410f8ddb120e263c30485b8821b1e1c1a286550652026c07ac025000d02ee2c68ce4815b167c31b409b86362ed40048c6b15aa2b5c50f80bb034a026c6a180ad05120e5c0f340ad968e1ba472983d681371b8c5a383d70a0213fc2b540918012055c206809105ca2d1c1eb84d91c6502466358091000e17942e684e106520d1432a802580fa402a004c09b015a00242f2874c801302b404d83210f0e03d41ba837b026a17cc0048cfd0be2410a004c0ad0f0e0c8404d87670012043407a837b06ea04d42f9833f004a0dbc0ed815b08561db209ac0f506ea02b41bd809b02ae100c005813518ba317a09ac5e51a09) (ReplayFast.packedGroup 6 0x92611b8b22848f0ecc1da8abb011d09163298b2a84870ecc1e487850135090637b86f50f4500265a38c3b001102160428009119508f61ec8da114262a341a4834d06e2229a11dc1d71f46076a11acc0b163e40140ea42338cb2195c06742318b4a286a111c223098e16e2111c76315960c4c43c4221814e1bc403b421f8de6029a106c4790fe61fd43c782210f35014e33f86850d7e2162028c75509ea1d62023c59100563854005403d80a200f200fc01f008d013e029804e805b04e401641ff8c3610c2046c0650119003e2d8800e83eb16c467840118b6200420f5c5b109c5079e2d884e683b7173410f41d78b8e087a0eac5c9043d056e0ad821e82a3054410f41d389b6087a0a9c153043d05660ac821e83a317bc10f41cd89aa087a0ddc619043d06ae30b821e8353185410f41a38bd6087a0d0c5e9043d067e2f3821e833b137c10f419b89a2087a0cac4e1043d064e26c821e807b13dc01e404f809e0a9a00cc01903d500ce2a08032831f167444f415587ee0552093c541024d003637a800c83130bb44fa401b80361772030c37300c1061e1be8de082ff007c44a401d803a22320bac02b1e6d05ce3278266809b0dc40264169803a13ea0afc32110210576329841c82af1954141414d8ca6206209bc655051500d61be8034826b180466e412d8cb238d2092c64d0f51046e3cb8da880c7010435c8062821b396c08d810c822f172c10f4063846e057c2fb826d00c62d12088c1031a6605240158233029a043417282ed0eca035421686ec821b040c1bb836a821719443298106800f001c0c94105800e26e2080c007088503ee003852481eb001c63840ef800e21ea070c00718a9037e0038c1681a3001c80840cb800e311a062c0071ead02ee0038f10816f001c61240b5800e374a058c007070d02be0038388815b001c47d40ab800e214a053c00712f9027600389248137001c4c04095800e251a049c00712c102460038954811f001c4884087800e238a041c0070d910206003897880ef001c4b94071800e1b2a02cc0070d8900de0038a94805f14ec25c402d8dce01c43724029800e214c49b897d028a050410b4027800e1e22012c00715362582011c7311965005e03280d7175900561868b43071e07343c9887904ea1eca003c0b500461dcc0038017002a00940148905004e12c4697894e804f02d4011802712a2087c49d80b500461dcc6258e4c805302d4003810a804b005405a802300ee23ba00ac59f000e005c05a8029005e00dc758801518c61af445d802d00b205a45ea82f1004a0114040864d0126222c11a820d04d638dc4234081805200bc01b80b5000e005c00a81691d621dcc08b880a804b1dcc068880a802b00a40178037000e0094077802d179237dc02c80df090e005202cc0b5000e005c0b48906806f167c05a87731b12133c62580df092900be014859f000e00bc2678c4b006e001c00b80b50b3e00a40178c4b1b12133c10f8773128235cc0ae402f805202d4003801700b200940778247005d0166014859f016a001c00b8c63117600be0168bc91bee05a44da88ce8053001c00b802900ee02aa014c02900b200bc03b84b30ade001c00b859f119a020451a8fef0059020635786ab116d01de0038017016a0eec6cd402980ee001c00b80b5005205a4473407d8c9a36ac73d4029800e005c05a802f02d2241c05a8ed70052243a03bc05900ee001c00b80b5077600bc03e88f100522dbc47c407d800e005c01688c7016901de2cf882280b3001c00b80b507760fd468b8701035500de66685e51e523fca017c0b5005e00dc43f8007002e0eec1fa8beb114900de003803706ea2f240168381002e02d403b805902e901de0038017006e0dd40168d87005e02d407088c7114901664638fef119900de01780b50ee6001c4694025816a1dcc012402f8b3e02d466d8ec300fa03144f540298b26037c080864f0052362c6cf902f1b66202435782dd0ed6154a014c007002e02d42da8eb11b36239a004c1d10565001e0048007055602d2004c00700b200a44bb86f11642198405a878700fa402c18d81dd10ce23da003c0b5001200b41fd802f000e00dc03b830514c20f246a78cc913ce2b3c53a81370ba213ac111854503ea02040ea8c4080ef016470f4037805e001c02c8bab00ee020a003c0591756008c004802d000e00a4047883b12a22a143d28545120a3f2c04780070012363c5a4402f801200b40118029000e016401b802f011e253441d895312a2252c77c87770ef236e45ad86d10bb60f2c1888216805f0164004899b000e00a40178c7f1216133c77a402f80b2266c01b8029000e020c781802f0eed020e088859f001200b41fd8007005201642598c4b19b60f3455b8e08806f016403b4007806e001c014805901063b9c00480b518fe2eac4384007810600dc0148787000e037c24c807d116500de041802901f600dc05a4083810600a402c8009005a021c05a802312a23be447790071549021e041802900121e1c6ec80f5000d020e04180130ca2115404384b311762fec35d8124810f163404184550ad22e943288ad50139020e76c8083064e163402c80871f3e159c04880650312392a048c0871f3e02ec0358f49010e3e7c2c685670ba200a402c8787000e01f47ba40878b1a00a43fb85830a52066c24940838b1a)) (q (ReplayFast.packedGroup 6 0x2dc0ff803b00e502de761864d0d12030405680b70d6604840f040c18f0a092c039c64d17362bf46348c0903bd00ee45f82eb1925000637780cb0442087c04d80a70dee00ec04980730182020432186f506a202ac0a3879d043209140008784828f1bbc0658221043e026c053803b012601cc060874901021cac32186f506a2051c0d087850002086473083db02d22e6404a416988b214ec28784c1039a05a413986d682d30c841d8815902b6002c0a6823905920bba000c0810e56190c049853f0156037c5f08b99062a0c4c04780950006116429d850f135611d47f284c100021e5c36b88050fba09e429b8bf1044d051e3778221043e026c05386f70076024c29f8073018202043958643015618245f4830317da02540a3878503ce08640b483150626175c0d1824083cf39843f484590a76143c0f380130ca2180c35f835c828f02ac2e885fd02d22b2c10c813b1cc20eaa060c6ef0196088410f809b007601cc06081e1028e0804634864d15fa0d72100c64d08a639ea0f0c64d13121acc795867e828f26a401d80930dde032c110821f0136030404a864d028e1a1433f81e30d6602b40f081a10f0a3d2c73080ba83c30be43ac8b73093a09520a3c03b0dde032c11080730182193479589890401040e0d081fd03b61d9c3c281bb1e1d03063268a83089e39ea039c221043e026c06586ef0112040c039864d0d622a0c0f0845901820e2c37780bb1462000c4d6878480e726a4053803b0206088410f809b01021d241268539012614fc03985d10342189430485b9098220cc29740738432190c29f86f701561bbc3c287e91cc2023c22c8f990982066c3048be906120c2c2dc85bf0dae175c12087bd0f6a051c039827c849b029c0408643135200ec0818539012614fc37b821f0136088405586ef049a037c5f08313011e3d2c22c850f08ea13040cd860910d9093605380810c8600ec04986f7043e026c05582458ba2068430481688207032c110803b0205081e2eb85568207022408181e10c9a08065868afd017507f60d081d683c3193435982488207024c04a80a700c32e64040403b8aa2088406580a70dde00ec30d80611b92040c4c48081020a2c342bf8587043207847ac8685041207f40478107060e001c0e941e18e9218cc29741058b220912081c0a70076018430d8b85014e032c110821f013600ec030861b011215443778201020a10d47ac820703c2023c126810304af32d4043424d8c36161a0f0cdc903c2161a103c54103ad078605680950206021c2a883190fd2081c6e283630f0a0c64001829708a60784083420783c628fa082c095015a1bbc08281e30b0e040c12b42018c3637244d68201020a078c105808f02922c340438219018e0c1c19c4201834215042e884350aad042e2e88a9103410186234848f021500ee11080cb0dde018401d820104b637041268749092627e404180130d0a098c1308259040e2c341b6829902120bbc005424d88d2324c246869d01aa0dbc1b38679020e02bc40a84350499096e04a83c30c9a324c2468681015a03540f1867904af28fc04342519fa20942100c469014e121c085cabf0101030658682188077088401d80c10c9a37aa060c7490196088401d85910b06042c586821907ea095a01dc061019608840538095040202b4133825b00760524043403b8196020403080a7015600ec55f847108da00dc6b780c084cf0c64190808f1906086212dcaeb044108060a4820084a33f241b4420193120204043855113560854132808f048e0864190820106dd091e1238ef080c3032c4d48551014e1bd411083ed0f3a0bac10c825104ae096c0408061135605241238215010e0994778808e84cb08241b88f4c80c3020404a8abf08e202ac05682f9010602ec0308087082a05b40d782f484b719343568365151e31846ad42579352029c37a86f70442032c05586ef0932164462c8081157e091405682f90eb2145408e42458d7e09142c1810b16aa041a128c469157e02042468986849b02b404a8c65010d088e6348fac834711d43c6419f82b607520b4c541024e088a0b3c5410156088c565821902760eba0b2c657091a10ca074c19f034601aa065c09d02ce023c18280e901a2029c0b2809101561bbc065809b0342090c37b86f506a6307c60982508197023c18280ab0dfe1bf406588b11bb6307c6b380c910f9059e07481670dde03cc10f809a81e706843f440e982ce0594048809d014e02ac3778541043e026c11080d101d2023c3f485d1135a17f410589bb192903a62a084f30dea1bdc18288b114d61d8c6018c13003609043c883390f1a1f240b4824d01e603a45ef4253885a31e20b3c10104320594048809d014e02ac1f78167011e0ed437b86f506a6307c60a82519ace21f20b3c221013a08641f7810102ca024405386ef043e026c37b86f5183e059c09280810c86001c06f81a103521e1461381d482cf027410c83ef020202ac05682f90f2a34e4437816d082a217c3d187c90f1a03a405c416584420274377821f013617e406882510aca11747a582210dde087c04d85f9014e034404e82510aca117437a86f70cc2023c4588cc3017a1e1404780ab07663984208840f018a0cf417c816502cd09462fc85890b42024c0438fef163208643f4808e82fb0d241a68209016101861b9817d00c1) (ReplayFast.packedGroup 6 0x55416082bd0a7206ac0eb863704a604ac09484bd0fc20162011c565089a115c0328c5d031d0046012800f0bf2004401482190126023c04a80231ae62dcc641808108d22624056402384320fd404783b5012602540628c83027602b40ed81d51996181c4c48023010100a610c83f5004a023c1da8307012617e401485a10fde159406c8caf047636e431c80f510e6270a014c077004a08641fa808f076a0c1c0498095010e00a42a38b731b720fcc05f846f08d6190466980fa80530094034802900e5004604980950bf20044576808101fe35cc07140118126025403b80110fde01fc022c4b70101004603b8093011e025404380111ae6151c040846f17462ab45868001014e196432b8a7d203e027c21c82f3156603ea008c5f903a601143c28b3f002103fe2d0819681c717e40e98b750f0a07ec069c15313f9022607f88b480ff08cc586406f8f0a01bc0af40698bf20094034807f166a0f8c43982b5046a15ac75081ce80ff06140bd856b195e076a034c5f900d232bc0bc822480d308ec74081d6808b17e40e98089053500a62fc80250c4e08740fd401186420044034850b0ad631744f08d4480230c8403582b7075e057c4658c5d1c72004403f400f80520114069800f0bf2327c651844d019e036409a806b0b420124439865d050e1bac37382b103d606a458381d50ed23c22007c0450bf2034c64f80291946113406780d9017a04d42d0816b01c6003c117416b80d60c9c730828502aa0ea40d48c4f09ca075a069c0d3004a023c01480450b4217e43f78049017a084a069c025011e0274182809301a200a402285a10bf226a41a98a6b01ee30fc0538549015601dc07a81dd13961d8c16881c50ae228b426440498462271c7314029804a023c02280d10bf2168404e80290092023c10c83b5060a2da43f740498b4217e444780490126327c63580ce809302742d080250bf2065c2d085f9111e023c18280ab022a154403b81b9053621cc1d98e61044236e45a9863f01ee012419b816b082100a618280ab014e00041a98a7501a6038c10c8c03076a2d7c6418d6705a600a40a28bc70991034e053800101a62ff40cb843502d32ef403b40d3814e0d5400080930a92065c04a807702d2080c0698174846b32bc6df86ea8443064c1108d95019d065e2b2819708ba19dc7314045808a167401285f9013a0344043808f046a024c3678c5d04b201941224259994a328c2268135031e09162568218846b023c1828dd7010d08be0128ca51946113409a808f031e084e6fb8bff0431063e7308327043e33fc3c2406598ba01940c283db13c2084a032c29b03f2019410940738bf215946618c5d031d01162fc802501a208bc367858918ba0114039808f010e13ac04e4073804a023c1d983b500e60862022c565004a023c043809d008a1e141d984ea845f0094047809d010e2c6404940738bf216242b2845d187a1a641938c4f15d630ec039421d83ae317410e40898112054c65782259d4207520fdc1d5031e3a820e9c5f9044a39820e7cc5d03a906c62078411035f06bc0d840e381c6159a0c7c1db181607520aac285072a232c0fa40e3847608d42b240dd8ec216f205bc5051a8101fe0e980b6808b20b42138e26804b0094022807f07b2000c3c1815501ba024c04a8b81010235cc0c9823b0441037618c855f0d9d01fe0128045063217e43c2829b16ea1c6438b80dd069a0d241b8820f002638e2022c5f91a56009403f83df07c2063c012807f039e03d403b83df014e025402280e301260004053831903ba02b41b88667048a078c42a40e3808a073c03b83d900060c643678589057e0d04071822f03ef077405641cf80060f6438d845d03ee26dc2b5407f839e03d403b8001014e077403f80ac839f26a400081a7957602c654c80ac80ff2b347e140259a5600942fc807f0b3a069c058815587be0f840c740b18026374414d80dd069a0d240fd80b080ff021c01285f900fe02740aa80dd05360f6400181cf012603c469481930475073e2c48bb901c505562fc86cf012603c4694825919850096053807f00ee0b2c69585f90982027404381550126375c3b080250c0e18240eb41558002029c03b85890aca10d45de407f87ee096c5ba871102aa073c1ec8003057e01fc071425b814e027465b8d2b012a021c12d80931bae2e641818aeb0101096e1fb86cf0b1203742b289fd08ba3d2a117c22f103a0dac13481a505be102a12cc56b195e189c0eb424d8f2e1f72122cf7d1bf2020202ec63b00b9090657a8bf0836306c442d4225844231740ed81d509fe3a82110c5670ad6189c27f81d6843f1c8c03589af0ace06143c241d185d63dca0bcc1d105362dd40bc821d995e15aa0cec19d03ad086e2008bc30c7e2f5c628821b02e908060c986ea83ff1d0c112809883cf193456e41e19f82002c0dd81d68183067404680c083bf1ce410e40e98caa1d1407441a38dca064c035413780160a3409b417581f203dc07d41698a661cdc3a94147832a076a090c48f0242097410a835b0b0d03a60ce86e48197054c0ea40c181d2067405bc1ab03ad026e3c6807a8113054c0ed40738056124c1808d7d0015000637780cb0442087c04d8001012217e403980b719721624367874118d230f40ba8fad0112124a05bc0811352029c0498cb714760252039c5f90f0a))) (q (q (ReplayFast.packedGroup 6 0x29426440458a8200f62e88556805b0034002801d002a003c04888731c260f845c086ef0a82086432a80ef013a00b403880ad15321ca44e486a6805b19544d88dd1091a059436c8d77016a03b41a7401d8342033c0d4812b181e07540ca815110e50056006800500ee003c04880ef0252306400d80118caa003c190801d002a02bc40d8139005a00ac1d5812f1cc20f740728011106d0076201879d0e8a123c07e81568037023c2a0809d03320c1431f86410a82156c07f8a750035001603b800f012203bc04a80ab001a024c00283ed01a20ffc1fa83fd04320c845bc89ad0242023c022853f01b2182423787af006603fc0f840158caa0c84439884916b20eac1d4814b029e1b6c147800b09161a9405a8b9300e1001604a809300ee01140078091012a024c29f807701de02ac00680cb08de00f46948b73040e11ac2ad80ff014200140478ab30215001604980911a5214fc2ad80a1152e174403b80ff16e611ac002878507662e0410c80ab020202746dc80f90029001619686ef0cca308c320800514ee007201ec00f001a025404880ef00ee024c065810d017600f43818705001e0244049808f0a7e02ac3b9855b0192178c2ab403d8cca031400780950122024c065808f0caa14fc2ad80c9007a022406a819502050316062800f012a024404980cb03421bbc439866502c605ec01e8089028e0352062c00f012a024404980cb018a0182044c08f012a024c29f8a090ab6021c064803d046e0ddc73b808906cd03160d088730432023c1da808f0a7e282404381b70ab602f40c5813b018900f631f8641011e02ac04e8b1919de1e3454b803d03e104360d0800f012a024407780770126032c10c8655021a0ecc3c0800301d2064c1008fc104e6002c0dd811702760e4a086c1a1001e025404880ef00ee024c065806105361bbc0868b81043202b429f846f013a1994320821a821b14fc3328641184629dc1258163065a078c00e81f31bea14d43db80870ea62ab40ef40cb8a7e02ac065808f01b218245b9803308d62acc2ad80ff188a042e3c681f081b319540d0810d021606ec0d58c1d01b2002c1ee8153051e30ec3768195064d032e29f831b07b22a5c2ad85d1017a1e14065834c826b16543278f5908a61b947e090031b2a04f4015852b0b0904ae0d080cf03263d2a094c1a90219049618c8371041207b2084c0cf032a1552034c0690fd102be3a3874504a2002c33c80af0212299a090c32107b208f44cf829a82171d1c3a2810b0376002a08fc88510b61c1402bc0570eb104360d0865502163074060410b8e8e1d140058159022e064c36c8e6281c701ec07140ff8a822f6a071c53710b61d6a06cc8730345034e0d480c1834207f40c981951cc201ac0cf815303f101ce32787110182068403081e103263982033c1a90342033c0ea819302a6398414d400d801a029a030c1a10f090036033800d00c21cb4007821907ea08640008a99015a01cc0698081006e2afc003821508d20c1c0a48265011d034e32686b3117e324c176824880e708640008101013a001c040807303c60824534808e800f001c5e3809f8982033a039c64d0d660484460827680cf0034030872d001e000404a8091012614fc23780b1012a024c5cc8081001e0244033898908d2332c6448b730c0e07f2033c6b30c9a003c0488101013a027c6eb8983024a021c285818280c3003c00080d30121003600780610002029c4d4806700e6036404780a713520254000800d064226a404a80a7000231bc3a9898515d6020404a80910a82029c01b8007157e071c236849b0036156a006c08f0122150405580d1013a0c14003835309e600346098a7505ae2a646a887a681b30c6c1ec800f034e02442a08095015600343a98755153214cc0568993010e05f40d780bd023e127c2ad40d381de05a2067c1a903f9032e37781e3184502fe3c289ad0bfe0552039c1a9034201cc3c281d703aa39841ee839d073e3d640ac819b039a2bac005819f0ca605740418542816f058411e409f8a7e1cb404780ab01a20274182854909e605bc53a8a6d14d60d5c0ba8171059a1d5a030c0950126003c04880a70a7e11bc0008061011e027c04a8093014e1cb405b8a3b010102de5768066813f034404e83050a9213cc53582d702e901ce06589fc80c3019c0078093135202540538061012a024429f80a708de000405580730c122a64019901f015a003442d818700ff2ab4043407380020f64079806f0e3a2ac475e80b080df034c0794069935a042c10588a280cf003c03b80a7012a371c0484065a0822a345bb406383c61cd2025c30903b100ee1f88cd28053012404340258c7e1322011c7030881004632d84d70dc9003e0078011004617e42c485651316109c06a874112be002c36780cf04723fb42018c05021a009405d402380221b3c2fc85890aca003c3a080251c42008c65b8c3d016e035431b87b90056186c0148493044500a6326823f007602bc1b583670afa0742011c025001e004436785890e82388401486cf18ba17e42c485650e820c840118b0d016e10ac6df863700ce00ac4f0889d04be100c192892f0cbd01261bb80628023003c008859d004a330c01180298432023c18383b516d2023a011c5f90b3a15942268457198632dc0258e610f0a008c02480d9019e01fc0c7821f00de) (ReplayFast.packedGroup 6 0xe2c004800506360f640068031010228a40278a290126182429f80b3038e18ec7f2847514560cb405586cd0ee600ec01b818d07fe182c043803d013a0c5c4cf80a91b9a0a6a01ec5ab012602ac1a8831f015a413c1be80410c6236d201dc3fd05e636440b6805107a500de434886101521f5c26540318126003430483d90636001432a801b0dde1dfc54c80ad209e1ae4495803a8033003c03b838b0012001439880810caa036401b8091012614fc0478ab30e62020439c8729093200c41ff8a6d0c1602742c780ad05f207bc65e816d049e00643d6822a8063024c30480910a7e02ac24c8033006100de002800901261ca4398808101b2195460e89ad001e024403b849907b2006c14d86ef006d00ee0438b67013900de0b183d90c1214fc055838b00620ffc3058087133e035c04e8d5f01f2078c1aa875f0ccd00c639c873703be1ebc3df8011088a174c63380a30ab900b60c9850e80431d64028811c801b0f6418d81a101e60a6c38c8153018230ec5bd81ab001500260078009001a029c03b80f5043200b404782cb0042027a016c00f000a03d403b89a90122029c0008499065a0b2c0ee86fb005a199a017c02b133100b64e58753130a144c0df87d4801b0024007800d012203d4049808f15ee0862006c009001e003477380ab0002029c0488077010208640ee873b01be046401b830d00470c4c18a811a801b00240028499001e1a2405580a7012201dc07a8093043214fc16581dd015a1d8c0808313062a288c5ee8b1a80130004002800d001200b4773802300ee023c0538081001e0244055824b006e001c0f481190cca0c141858227087a0932016c0150047029c0fb8076802b121c2c88999025a1ae430e802b1b56160c2e783271fc2041c1738d4307610026000800f000a00340048f7d1dce15bc1c58499014e02043468abf0e7611e43f980370da626143e78cf880130f6418d8015167e00246af834700ca048c2cc4009802a2cfc1ec831b00120b04042806b065614ec28580cf171207d435c820e803b0c6c05b40158fd218944cc400d801a003c000838b014e26a403b80f5011e024c048853f0156199421e87631566012c4e587550fc60a7a006c00f001a0004053809100ee024c04081dd015a00543f480f30ba2182404b4015967e41541ec831b1abe0d1c1be8064801b0f6418d800f001a1fa407985d1135a0a740538091135201dc07a80930c12049c4e5827302cd0036002800f135201dc07a8093012214fc05380ab0d120f6424c81dd059602b43b186b9001a272c0da8087039602740788d6317ba15da008c7ff01c5003635c831b06fa3c3402083471bfe002416080cd0e961204225802e800b003c0068091000a1c443278011002a024c00e8b7d0432020c1fa8023011e0c1c1da8a5f071e021c13981110dd602747ac82111579008e008801d04320fd4002800f001a2df404180150126193c3888091025608242a08c57086a3d643728189004600f45ba40238e22193c375827304320ecc1ef838f0526040449a8124803b003c006800500220054049864f0e22006c047801d135a18b4312808d00b615fa00ec09100e615043888b750486398400e8435026a095a00ec64f18ae078c55e8b0d0139006e18d83d90fd2070c102401581021cc404a8711012202ac29f8d7308e601cc0308b7d04320ecc2378a6301060fd4309824b167a28e434886450aee1a4c1c7862305a21f6a008c00d000a003c008801516fa1acc05682f901761c4400d8b750c5a00b200dc21907ea36b200ac00f1832006c7ac801515da034200dc64f0e221bac04689ad15d60e6c5ba401580e6193c3888c570cfe079c018885905621b9c34d80150bfa18b438581ea802b1c440f3808f015a0be4121840e80230034002800f002203441fa8ba30431004604880950126193c388801116fa1acc05d80ad05f200545b9801b152e17446d68b74803702b417c84350936202458a8759135a1d4200ac219034203a40308f4b07660f841ef8193052604dc0dd886f022e02746f7861f1681004629f871100e618245b9803308d211ac034808f00222a5c2e885d3048600544c48beb015900560478d29015602741828199199203e453a81c906ad00463278711086a126c62b81e710b209040564005801e024404a800d00ee001400a83ed01a20ffc1fa83fd04320c845bc89ad01a60484047801101021cc431d8a2b13a211c42368309061603ea00ac00500ee003c04880ef012a02ac006801501020074047803b034206a40ea813b16be086400d8022807718ec39885410ec6275404c830b066607bc197855c8047068406780d3035207540ce819507b60a240ac800b02b60c9c1d482ed1835007603b8015010218ec3988005001e024407780950156003400e82191bd227540118099145a01743778705037a0854236812b0a821d8c080831513ca1e4c04387a7077206c200ec31b07b2006c07987e9017e26b43168289168e081432d8fe11d91006e3778de8802b001403b800f012203bc006801504320074047803b003602ea01dc1a10352075409d8aa08037023c2a0801b0222095a016c6550f0a18940e08766803b00540028077001e0244077800d005a2e0400e8219001e02440558101013a01143c283b30076348c056403b8a82092c34483530ec6156c320863f0076)) (q (ReplayFast.packedGroup 6 0x3635f8994800700340048005001e0244049853f002208641fa8013003202040018015011e0ed41838c83163a2f845af8a75028a1b0a00ac7310c9e1b3410c83f5015619843b9804d015a0be4693816d00a20aa440740038e2208640d08061002e0ecc001808f003a02ea009c21907ea003c04880930a7e02ac00080a71352004c0408643045a2a645f080df015a023c1c680351576103c2088087000630e427481ae8027003c0488afd0432023c05d8247005100460078091012614fc055800d0012198400284990ee6005436687110c9e01cc008801f0036182404080ad011e004c39882f91a4e1d6427a8475004214dc28885130e9e16fc09d8324802b0e2c0078091012614fc055800d0012001424c8001014e26a45768081004618246938be9015a00540938bc7045a1cf404784c703960c2c3c687970ffe1f9429b829f0ead008e053800f13522bb404086430002024c04886610ee6037c5e38a99015a0054047853f0156126461c844914122a5c2ad808709da02f406483310b5612fc2f181ad05ee105a010c80110061f7c0258bf30e1d007e32787110d7e1ec4099401d963a1afc03140198e222a0c227859a802b0f6455d400d80121984002800f0122024c068809d001a08640808015014e00643048aa31b72347c0438c5101ee007404783b5190629d458e838f0d86383a00ec21902e600d435880e101590066004864f0e2200140d08061002e000c04780bb16321afc04387350ffa16ac02082bf0302338c09840178a76116401640158a7e02ac00a808f183e13cc6288fef01f203dc043878d006a1f1c51980ac801b003c048853f013a0344055800907160034388864f00e6004400d86090102023c5a980790332191c322830501ee175c2e98a75128900361c5809d01a2003c04880ab001200143b98001014e26a400a808f001a18240938d1f010e00d405682f902da103c20a83d305461b4c36a875f098a2a8c0c88888802b14fc279830514da29ac4588b190a921d8c60980f70f1a1e5c32187c70fba005c0d98b090451004e3278711183a1b9c4d68053021e2dd2008c0090c9e1c4400d80050d622a0c39a8459089e3984099832710b20812006c1a106360f6403780f3075630ec5bb871b142e313c00984e5022d002603b800f012202ac0028009001a16442b78499002a0d4400c80810e6218ec0088219145a28a42348215009e00842a08be10ec6023c4f2801d04960be402c80431099007618a85410e6228a4516832f0049004603b8019010218ec048849900ce150400e808f0ec618ec1848011003e38fa008c351015602b40888087018e28a418583090a821cc47af8a2d065e00bc2ae80110fb6183c13d401580ee003c0488005001a164400480d1013a005410c81010046020431d876318a228b42a080e708d206a42c240238202086404e8353042a07940154015813a01dc007809101560014004800d0ade1264033854100460054040863b1f1e07fc5168a2916b61d8c6b1832f009e0c1401780310c1e16e4565827b083e04fc04d8664806318ec3d7820d0f9a10f4036401580120034033800500ee027400780910a8202ac00a8c19015a224404740238e521cc40408c190046023c10a88b0804b00bc012860f02862b2a017c60d0a3216e2012c31506261f6c10682f3083e00dc0a080dc804306a42bf401980320094010402b943a008c012c7470055008e243805e804300644578a1c8033195400c401d803a101420180468033121c630802e80230bcc16983c7006d003600682190022024c00780910a7e01dc0558009000a12640108023003201d4022402384320fd403b80ab015a0be454c8759081e05b43778705076600dc03087850c22144c4ef401986a2024c048853f00ee02ac1258019010218ec514847500461d8a00cc24b07ea024c04880ab0caa1ae411b80490d5200c42348c890c2221843d78018804308641fa80ab020202741a987631a72375c0e4863b0c7e03dc432879f0f9200fc00b84c905f22a643318254802f0bcc3f6816d017100460068009000a1ca439887370e72020432a821907ea024c00780910a7e01dc05584990042163c05d80ad06320be4207816d076600440188373002e0d1c4538e4880231ebc008807b02e21d6a010c101013a1d8c69c86410c7e05d200cc7b70a7e05bc03d83b700aa1114332855b0cda190443280c303e5003600480050932003c055809100ee024c29f8019001a023c01280810c7628a423a8fe50d1601140108ab301be00cc18585ab0f1e1f6411382f903de00e2010c08f001e02443668499004100c604880930a7e01fa010c0ab0126020431d8fe5008a11d43458a291ebe14fc559803101be0ffc185878f0fb2089c17c8020804b0064006808f001e01dc004800501b20244049853f156600cc08a8689093200ec03a802506a2012405682f903de093c12a822b007e1e843ee40338126182404880871a5200cc0638a0901d635d40bf40258a7e02ac068809d14d63324448819901ee009201dc093012202ac24c803b07fe29b4305809d010e012405682f9153205b401e403b893202ac049860900760242022c3fd05e605b43aa803d8e0a00da01dc0ff0066047a01bc05100ad00c643087d70f6618ec29f8ab30ec6044c025843d084a199427784cc801b0064007809100ee) (q (ReplayFast.packedGroup 3 0xc2418584c5098606c41e383c5042d00360008731001a02c2005c00300120014007809d002e0204005808f060a268c05686bf000e1c4432787350022078c1d98334800f000400380a68017005c004800500161c44327801b043205cc07086bf0159002e00b8081013a001400185910012003c00080a7000e2c14080800b0159005e0018009002e001200ec5910d6201f200cc735020a00447b3847f09062cd40f540178b221ac4243864d1b4500561908e5b0806036a009c1a9054900463c28e1b0d01002e18d83d9001e1afc01a820902fa2a345098b471876313c50b808b0fce002c13581a50b0a12a40a68b770d0d) (ReplayFast.packedGroup 2 0x9c00780050012000c00580010c9e2be40038b0d0175001e388864f15f2042435f801f0031000600e80810e621644000800d011e001c10c80110161001e18380068023029c000809100260054043801107fe0ff40bb830906162f1c39e84c701f50046053864300021cc405580070da2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2223041 : (runProg 6 (evenMask 217) (s2223041,get4 s2223041 0) p2223041).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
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
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h32 h44 h48 h52 h56 h58 h59 h61 h63 h105 h112 h122 h123 h125 h128 h191
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u191 := posOk (f:=f) (i:=191) ((endpointIff z 62 (by decide)).mpr h191)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u64 := (R u128 Z3264 128)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u214 := (R u191 Z3885 191)
  have u5 := Z3893
  have u69 := Z3894
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3403 u207 207)
  have u140 := (R Z3432 u206 206)
  have u143 := (R Z3465 u213 213)
  have u148 := (R Z3508 u206 206)
  have u151 := (R Z3540 u211 211)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u161 := (R Z3623 u207 207)
  have u164 := (R Z3652 u206 206)
  have u166 := (R Z3671 u206 206)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u178 := (R Z3775 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have good : Claims4 f s2223041 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3690,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z878,(R u63 Z1547 63),Z2372⟩,⟨⟨(R u71 Z309 71),Z3961,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1032,Z1775,(R Z2589 u122 122)⟩,⟨⟨Z507,Z4049,Z507,Z507⟩,(R (R Z1215 u96 96) u120 120),(R u70 Z1940 70),(R u56 Z2764 56)⟩,⟨⟨(R u70 Z673 70),(R Z4165 u60 60),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1417,(R (R Z2219 u105 105) u123 123),(R u128 Z3199 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3902,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z911,(R u1 Z1655 1),Z2421⟩,⟨⟨(R u1 Z370 1),Z3983,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u6 Z1063 6),(R (R (R Z1823 u44 44) u52 52) u164 164),Z2636⟩,⟨⟨Z554,Z4071,Z554,Z554⟩,(R u121 Z1255 121),(R u71 Z1994 71),(R Z2801 u120 120)⟩,⟨(R u71 Z726 71),Z1465,(R u112 Z2262 112),Z3357⟩⟩,⟨⟨⟨Z187,Z3920,Z187,Z187⟩,Z945,Z1705,(R u57 Z2497 57)⟩,⟨⟨Z425,Z4005,Z425,Z425⟩,(R u70 Z1102 70),Z1852,Z2693⟩,⟨⟨Z590,Z4106,Z590,Z590⟩,Z1307,(R u57 Z2070 57),(R u63 Z2823 63)⟩,⟨(R u1 Z800 1),Z1490,Z2304,Z3445⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3943,(R u70 Z275 70),(R u70 Z275 70)⟩,Z990,Z1742,Z2541⟩,⟨⟨Z469,Z4027,Z469,Z469⟩,(R u71 Z1146 71),Z1895,Z2742⟩,⟨⟨(R Z631 u69 69),(R Z4129 u60 60),(R Z631 u69 69),(R Z631 u69 69)⟩,Z1354,Z2158,(R u57 Z2928 57)⟩,⟨Z840,Z1526,(R Z2351 u48 48),Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3749,(R u65 Z25 65),(R u65 Z25 65)⟩,Z886,(R (R Z1583 u96 96) u127 127),(R u63 Z2394 63)⟩,⟨⟨(R u71 Z313 71),Z3967,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1039,Z1783,Z2594⟩,⟨⟨Z519,Z4054,Z519,Z519⟩,(R u57 Z1225 57),(R u70 Z1949 70),(R u56 Z2768 56)⟩,⟨(R u70 Z679 70),(R Z1427 u96 96),(R u112 Z2250 112),(R u128 (R (R (R Z3312 u96 96) u120 120) u127 127) 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3906,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z921,(R u65 Z1673 65),(R u128 (R u112 Z2469 112) 128)⟩,⟨⟨(R u1 Z385 1),Z3987,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u6 Z1073 6),Z1829,(R Z2644 u123 123)⟩,⟨⟨Z564,Z4078,Z564,Z564⟩,(R u121 Z1261 121),(R u71 Z2002 71),Z2806⟩,⟨(R u71 Z732 71),(R Z1476 u125 125),(R u112 Z2266 112),Z3376⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3926,(R u6 Z255 6),(R u6 Z255 6)⟩,Z950,Z1716,(R u57 Z2505 57)⟩,⟨⟨Z440,Z4011,Z440,Z440⟩,(R u7 Z1113 7),(R Z1874 u5 5),(R Z2698 u120 120)⟩,⟨⟨(R Z602 u5 5),Z4111,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1318 u122 122),(R u57 Z2078 57),(R (R Z2853 u120 120) u127 127)⟩,⟨(R u1 Z808 1),(R u32 Z1494 32),(R (R Z2325 u105 105) u125 125),Z3470⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3947,(R u70 Z279 70),(R u70 Z279 70)⟩,Z998,Z1746,(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨⟨Z477,Z4033,Z477,Z477⟩,(R u71 Z1153 71),Z1905,(R Z2750 u125 125)⟩,⟨⟨(R u6 Z642 6),Z4135,(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1371 u123 123),(R (R Z2167 u105 105) u122 122),(R u128 Z3095 128)⟩,⟨Z854,(R Z1531 u96 96),(R u112 Z2358 112),Z3602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3823,(R u65 Z32 65),(R u65 Z32 65)⟩,Z895,(R (R (R u32 (R Z1610 u28 28) 32) u64 64) u160 160),(R u63 Z2399 63)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z3973 u60 60),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1048,Z1794,(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨Z525,(R Z4060 u60 60),Z525,Z525⟩,(R u57 Z1232 57),Z1958,Z2784⟩,⟨(R u7 Z691 7),(R (R Z1451 u61 61) u157 157),(R u112 Z2254 112),Z3320⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3910,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z928,(R u65 Z1685 65),(R u128 (R u112 Z2477 112) 128)⟩,⟨⟨(R u65 Z399 65),Z3994,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u70 Z1086 70),Z1840,Z2676⟩,⟨⟨Z575,Z4083,Z575,Z575⟩,Z1275,Z2011,(R u63 (R u56 Z2811 56) 63)⟩,⟨(R u32 Z751 32),(R Z1480 u125 125),Z2276,Z3384⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3930,(R u6 Z260 6),(R u6 Z260 6)⟩,(R (R (R Z975 u28 28) u52 52) u148 148),Z1724,(R u121 Z2522 121)⟩,⟨⟨Z453,Z4017,Z453,Z453⟩,(R u7 Z1122 7),Z1880,(R (R Z2721 u61 61) u181 181)⟩,⟨⟨Z613,Z4117,Z613,Z613⟩,Z1322,Z2117,(R u56 Z2863 56)⟩,⟨(R u65 Z824 65),Z1500,Z2329,Z3491⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3951,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1003,Z1752,Z2570⟩,⟨⟨Z484,Z4038,Z484,Z484⟩,Z1163,(R u6 Z1918 6),(R u56 Z2754 56)⟩,⟨⟨(R u6 Z650 6),Z4148,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1403,Z2185,(R (R Z3102 u122 122) u123 123)⟩,⟨Z863,(R u32 Z1536 32),Z2362,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3896,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z902,Z1640,(R u112 Z2412 112)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3979,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1055 u69 69),Z1799,Z2624⟩,⟨⟨Z532,Z4066,Z532,Z532⟩,(R u121 Z1246 121),(R u7 Z1971 7),Z2788⟩,⟨(R u71 Z714 71),Z1457,Z2258,Z3327⟩⟩,⟨⟨⟨Z141,Z3916,Z141,Z141⟩,Z935,Z1696,Z2488⟩,⟨⟨(R u65 Z411 65),Z4001,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u70 Z1095 70),Z1848,Z2683⟩,⟨⟨Z579,Z4088,Z579,Z579⟩,(R (R (R Z1293 u28 28) u58 58) u154 154),(R u112 Z2042 112),(R u63 (R u56 Z2815 56) 63)⟩,⟨(R Z786 u96 96),(R u32 Z1484 32),(R (R Z2297 u61 61) u173 173),Z3390⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3936,(R u70 Z271 70),(R u70 Z271 70)⟩,Z981,Z1731,(R u121 Z2529 121)⟩,⟨⟨Z460,Z4022,Z460,Z460⟩,(R Z1132 u151 151),Z1886,Z2729⟩,⟨⟨Z622,Z4123,Z622,Z622⟩,(R (R (R Z1347 u28 28) u59 59) u155 155),(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184)⟩,⟨(R u65 Z832 65),Z1514,Z2337,Z3500⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3957,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1019,Z1768,Z2580⟩,⟨⟨Z493,Z4043,Z493,Z493⟩,(R u56 (R u32 Z1181 32) 56),(R u6 Z1924 6),Z2758⟩,⟨⟨(R u70 Z664 70),(R Z4155 u60 60),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1410,(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z872,(R u32 Z1540 32),(R u112 Z2367 112),Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3691,(R u65 Z21 65),(R u65 Z21 65)⟩,Z880,Z1571,Z2374⟩,⟨⟨(R u71 Z310 71),Z3962,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1034,Z1777,(R Z2591 u122 122)⟩,⟨⟨Z510,Z4051,Z510,Z510⟩,Z1216,(R u70 Z1941 70),(R u56 Z2765 56)⟩,⟨(R u70 Z674 70),Z1421,(R (R Z2220 u105 105) u123 123),(R u128 Z3200 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3903,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z913,(R u1 Z1659 1),(R Z2434 u127 127)⟩,⟨⟨(R u1 Z373 1),Z3984,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u6 Z1065 6),(R (R (R Z1825 u44 44) u52 52) u164 164),Z2639⟩,⟨⟨Z556,Z4072,Z556,Z556⟩,(R u121 Z1257 121),(R u71 Z1997 71),(R Z2802 u120 120)⟩,⟨(R u71 Z727 71),Z1466,Z2263,Z3372⟩⟩,⟨⟨⟨Z188,Z3921,Z188,Z188⟩,Z947,Z1707,(R u57 Z2499 57)⟩,⟨⟨Z431,Z4006,Z431,Z431⟩,(R u70 Z1103 70),Z1860,(R Z2694 u120 120)⟩,⟨⟨Z596,Z4107,Z596,Z596⟩,Z1309,(R u57 Z2072 57),(R u63 Z2824 63)⟩,⟨(R u1 Z802 1),Z1491,Z2311,Z3446⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3944,(R u70 Z276 70),(R u70 Z276 70)⟩,Z992,Z1743,Z2548⟩,⟨⟨Z472,(R Z4029 u60 60),Z472,Z472⟩,(R u71 Z1148 71),(R Z1900 u69 69),Z2745⟩,⟨⟨Z633,Z4130,Z633,Z633⟩,Z1356,Z2161,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨Z845,(R Z1528 u96 96),(R Z2353 u48 48),Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3756,(R u65 Z26 65),(R u65 Z26 65)⟩,Z889,(R (R Z1584 u96 96) u127 127),Z2395⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3968,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1041,Z1784,Z2610⟩,⟨⟨Z521,Z4056,Z521,Z521⟩,(R u57 Z1226 57),(R u70 Z1950 70),Z2770⟩,⟨Z682,Z1428,Z2251,Z3317⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3907,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z924,(R u65 Z1676 65),(R u128 (R u112 Z2471 112) 128)⟩,⟨⟨(R u1 Z386 1),Z3988,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u6 Z1074 6),Z1833,(R Z2645 u123 123)⟩,⟨⟨Z565,Z4079,Z565,Z565⟩,Z1263,(R u71 Z2003 71),(R u56 Z2807 56)⟩,⟨Z735,(R Z1477 u125 125),(R u112 Z2267 112),Z3378⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3927,(R u6 Z256 6),(R u6 Z256 6)⟩,Z951,Z1720,(R u57 Z2506 57)⟩,⟨⟨Z443,Z4012,Z443,Z443⟩,(R u7 Z1116 7),(R Z1875 u5 5),(R Z2699 u120 120)⟩,⟨⟨Z609,Z4113,Z609,Z609⟩,(R Z1319 u122 122),(R u57 Z2080 57),(R (R Z2854 u120 120) u127 127)⟩,⟨(R u1 Z809 1),(R u32 Z1496 32),(R Z2326 u125 125),Z3472⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3948,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1000,Z1748,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨Z478,Z4034,Z478,Z478⟩,(R u71 Z1155 71),(R u6 Z1912 6),(R Z2751 u125 125)⟩,⟨⟨(R u6 Z644 6),(R Z4137 u60 60),(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1372 u123 123),(R (R Z2168 u105 105) u122 122),(R u128 Z3096 128)⟩,⟨Z856,(R Z1533 u96 96),(R u112 Z2359 112),Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3854,(R u65 Z33 65),(R u65 Z33 65)⟩,Z896,(R (R (R u32 Z1611 32) u64 64) u160 160),(R u63 Z2401 63)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R Z3974 u60 60),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R Z1051 u69 69),Z1795,(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨Z526,Z4061,Z526,Z526⟩,(R u57 Z1234 57),(R u7 Z1962 7),Z2785⟩,⟨(R u7 Z694 7),(R (R Z1452 u61 61) u157 157),(R u112 Z2255 112),Z3321⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3911,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z929,(R Z1687 u105 105),(R u128 (R u112 Z2478 112) 128)⟩,⟨⟨(R u65 Z402 65),Z3995,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u70 Z1089 70),Z1841,Z2677⟩,⟨⟨Z576,Z4084,Z576,Z576⟩,Z1277,(R u56 Z2017 56),(R u56 Z2812 56)⟩,⟨(R Z761 u48 48),Z1481,Z2281,Z3385⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z3933 u60 60),(R u6 Z261 6),(R u6 Z261 6)⟩,(R (R (R Z976 u28 28) u52 52) u148 148),Z1725,(R u121 Z2523 121)⟩,⟨⟨Z454,Z4018,Z454,Z454⟩,(R u7 Z1127 7),Z1881,(R (R Z2722 u61 61) u181 181)⟩,⟨⟨Z616,Z4118,Z616,Z616⟩,(R (R (R Z1344 u28 28) u59 59) u155 155),Z2124,(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184)⟩,⟨(R u65 Z826 65),Z1506,Z2334,Z3495⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3952,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1004,Z1754,Z2571⟩,⟨⟨Z486,Z4039,Z486,Z486⟩,(R u56 (R u32 Z1172 32) 56),(R u6 Z1920 6),(R u56 Z2755 56)⟩,⟨⟨(R u6 Z651 6),(R Z4150 u60 60),(R u6 Z651 6),(R u6 Z651 6)⟩,Z1404,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3158⟩,⟨Z866,(R u32 Z1537 32),Z2363,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3897,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z903,(R u1 Z1644 1),(R u112 Z2413 112)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3980,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R Z1056 u69 69),Z1800,Z2627⟩,⟨⟨(R (R (R Z551 u28 28) u44 44) u140 140),Z4067,(R (R (R Z551 u28 28) u44 44) u140 140),(R (R (R Z551 u28 28) u44 44) u140 140)⟩,(R u121 Z1249 121),(R u7 Z1976 7),Z2796⟩,⟨(R u71 Z717 71),Z1459,Z2259,Z3328⟩⟩,⟨⟨⟨Z161,Z3917,Z161,Z161⟩,Z937,Z1699,(R u57 Z2490 57)⟩,⟨⟨(R Z417 u105 105),Z4002,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u70 Z1097 70),Z1849,Z2687⟩,⟨⟨Z580,Z4102,Z580,Z580⟩,(R (R Z1294 u58 58) u154 154),(R u112 Z2048 112),(R u63 Z2817 63)⟩,⟨Z792,(R u32 Z1485 32),(R (R Z2299 u61 61) u173 173),Z3417⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3940,(R u70 Z272 70),(R u70 Z272 70)⟩,Z985,Z1733,(R u121 Z2531 121)⟩,⟨⟨Z463,Z4023,Z463,Z463⟩,(R u71 Z1139 71),Z1889,Z2730⟩,⟨⟨Z625,Z4125,Z625,Z625⟩,(R (R Z1348 u59 59) u155 155),(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184)⟩,⟨(R u65 Z834 65),Z1516,Z2339,Z3501⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3958,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1022,Z1769,Z2583⟩,⟨⟨Z503,(R Z4045 u60 60),Z503,Z503⟩,Z1190,(R u6 Z1925 6),Z2759⟩,⟨⟨(R u70 Z667 70),Z4156,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1411,(R (R Z2196 u59 59) u171 171),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z873,(R u63 (R u32 Z1541 32) 63),(R u112 Z2368 112),Z3665⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3696,(R u65 Z22 65),(R u65 Z22 65)⟩,Z882,Z1572,Z2380⟩,⟨⟨(R u71 Z311 71),Z3965,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1035,Z1778,(R Z2592 u122 122)⟩,⟨⟨Z513,Z4052,Z513,Z513⟩,(R u57 Z1220 57),(R u70 Z1944 70),(R u56 Z2766 56)⟩,⟨(R u70 Z676 70),(R Z1422 u96 96),(R Z2221 u123 123),(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3904,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z916,(R Z1661 u161 161),(R u128 (R u112 Z2464 112) 128)⟩,⟨⟨(R u1 Z376 1),Z3985,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u6 Z1067 6),Z1826,(R Z2641 u123 123)⟩,⟨⟨Z559,(R Z4074 u60 60),Z559,Z559⟩,(R u121 Z1258 121),(R u71 Z1999 71),(R Z2803 u120 120)⟩,⟨(R u71 Z729 71),Z1468,Z2264,Z3373⟩⟩,⟨⟨⟨Z189,Z3922,Z189,Z189⟩,Z948,Z1710,(R u57 Z2502 57)⟩,⟨⟨Z434,(R Z4009 u60 60),Z434,Z434⟩,Z1105,Z1866,(R Z2695 u120 120)⟩,⟨⟨Z599,Z4108,Z599,Z599⟩,Z1312,(R u57 Z2074 57),Z2844⟩,⟨(R u1 Z804 1),(R u32 Z1492 32),Z2317,Z3447⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3945,(R u70 Z277 70),(R u70 Z277 70)⟩,Z993,Z1744,(R (R (R Z2562 u52 52) u58 58) u178 178)⟩,⟨⟨Z473,Z4030,Z473,Z473⟩,(R u71 Z1150 71),(R Z1901 u69 69),(R Z2747 u125 125)⟩,⟨⟨(R u6 Z635 6),Z4133,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1365,(R (R Z2164 u105 105) u122 122),(R u121 Z2943 121)⟩,⟨Z847,(R Z1529 u96 96),(R u112 Z2356 112),Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3811,(R u65 Z27 65),(R u65 Z27 65)⟩,Z892,(R (R Z1585 u96 96) u127 127),(R u63 Z2396 63)⟩,⟨⟨Z315,Z3969,Z315,Z315⟩,Z1043,Z1786,(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨⟨Z522,Z4057,Z522,Z522⟩,(R u57 Z1229 57),(R u70 Z1951 70),Z2771⟩,⟨Z686,Z1433,Z2252,Z3318⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3908,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z925,(R u65 Z1679 65),(R u128 (R u112 Z2473 112) 128)⟩,⟨⟨(R Z391 u137 137),Z3992,(R Z391 u137 137),(R Z391 u137 137)⟩,(R u6 Z1076 6),Z1837,(R Z2646 u123 123)⟩,⟨⟨Z568,Z4080,Z568,Z568⟩,Z1269,(R u71 Z2004 71),(R u63 (R u56 Z2808 56) 63)⟩,⟨Z739,(R Z1478 u125 125),(R u112 Z2268 112),Z3380⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3928,(R u6 Z257 6),(R u6 Z257 6)⟩,Z952,Z1721,(R u121 Z2516 121)⟩,⟨⟨Z450,Z4015,Z450,Z450⟩,(R u7 Z1118 7),(R Z1876 u5 5),Z2700⟩,⟨⟨Z610,Z4114,Z610,Z610⟩,(R Z1320 u122 122),(R u57 Z2081 57),(R (R Z2856 u120 120) u127 127)⟩,⟨(R u1 Z811 1),(R u32 Z1497 32),(R (R Z2327 u105 105) u125 125),Z3488⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3949,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1001,Z1749,(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨Z480,Z4036,Z480,Z480⟩,(R u71 Z1156 71),(R u6 Z1914 6),(R Z2752 u125 125)⟩,⟨⟨(R u6 Z647 6),Z4138,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1373 u123 123),(R Z2169 u122 122),(R u128 Z3097 128)⟩,⟨Z858,Z1534,Z2360,Z3632⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3866,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z898,(R (R (R u32 (R Z1612 u28 28) 32) u64 64) u160 160),(R u112 Z2409 112)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3975,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R Z1053 u69 69),Z1797,(R (R Z2620 u59 59) u179 179)⟩,⟨⟨Z527,Z4063,Z527,Z527⟩,(R u57 Z1235 57),(R u7 Z1965 7),Z2786⟩,⟨(R u7 Z697 7),Z1455,(R u112 Z2256 112),Z3323⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3912,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z931,Z1693,(R u128 (R u112 Z2481 112) 128)⟩,⟨⟨(R u65 Z405 65),Z3996,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u70 Z1091 70),Z1846,Z2681⟩,⟨⟨Z577,Z4085,Z577,Z577⟩,(R (R (R Z1291 u28 28) u58 58) u154 154),(R u56 Z2023 56),(R u56 Z2813 56)⟩,⟨(R u112 Z772 112),(R u32 Z1482 32),Z2283,Z3386⟩⟩,⟨⟨⟨(R u6 Z263 6),(R Z3934 u60 60),(R u6 Z263 6),(R u6 Z263 6)⟩,(R (R (R Z977 u28 28) u52 52) u148 148),Z1727,(R u121 Z2525 121)⟩,⟨⟨Z457,Z4020,Z457,Z457⟩,(R u7 Z1129 7),Z1883,(R (R Z2724 u61 61) u181 181)⟩,⟨⟨Z618,(R Z4120 u60 60),Z618,Z618⟩,(R (R (R Z1345 u28 28) u59 59) u155 155),Z2126,(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184)⟩,⟨(R u65 Z828 65),Z1512,Z2335,Z3496⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3955,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1006,Z1760,Z2573⟩,⟨⟨Z487,Z4041,Z487,Z487⟩,(R u56 Z1176 56),(R u6 Z1921 6),(R u56 Z2756 56)⟩,⟨⟨(R u6 Z653 6),Z4151,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1405,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3178⟩,⟨Z868,(R u63 (R u32 Z1538 32) 63),Z2365,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3900,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z905,(R u1 Z1647 1),(R u112 Z2415 112)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3981,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1057,Z1806,Z2630⟩,⟨⟨(R (R (R Z552 u28 28) u44 44) u140 140),Z4068,(R (R (R Z552 u28 28) u44 44) u140 140),(R (R (R Z552 u28 28) u44 44) u140 140)⟩,(R u121 Z1251 121),(R u71 Z1988 71),Z2797⟩,⟨(R u71 Z720 71),Z1460,(R u112 Z2260 112),Z3351⟩⟩,⟨⟨⟨Z162,Z3918,Z162,Z162⟩,Z939,Z1701,(R u57 Z2493 57)⟩,⟨⟨Z421,Z4003,Z421,Z421⟩,(R u70 Z1099 70),Z1850,Z2688⟩,⟨⟨Z583,Z4103,Z583,Z583⟩,(R (R (R Z1295 u28 28) u58 58) u154 154),(R Z2060 u120 120),Z2818⟩,⟨(R u1 Z795 1),Z1487,(R (R Z2301 u61 61) u173 173),Z3441⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3941,(R u70 Z273 70),(R u70 Z273 70)⟩,Z986,Z1736,(R u121 Z2532 121)⟩,⟨⟨Z466,Z4025,Z466,Z466⟩,(R u71 Z1142 71),Z1890,Z2736⟩,⟨⟨(R Z627 u69 69),Z4126,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1351,(R (R Z2142 u58 58) u170 170),(R u57 Z2926 57)⟩,⟨(R u65 Z835 65),Z1517,Z2346,Z3505⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3959,(R u71 Z303 71),(R u71 Z303 71)⟩,(R Z1025 u5 5),Z1773,Z2586⟩,⟨⟨Z504,Z4046,Z504,Z504⟩,(R (R Z1213 u96 96) u120 120),(R Z1926 u166 166),Z2761⟩,⟨⟨(R u70 Z668 70),(R Z4159 u60 60),(R u70 Z668 70),(R u70 Z668 70)⟩,Z1415,Z2214,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z875,(R u63 (R u32 Z1543 32) 63),(R u112 Z2369 112),Z3668⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3746,(R u65 Z23 65),(R u65 Z23 65)⟩,Z884,(R (R Z1582 u96 96) u127 127),Z2382⟩,⟨⟨(R u71 Z312 71),Z3966,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1037,Z1780,(R Z2593 u122 122)⟩,⟨⟨Z516,Z4053,Z516,Z516⟩,(R u57 Z1223 57),(R u70 Z1947 70),(R u56 Z2767 56)⟩,⟨(R u70 Z677 70),(R Z1426 u96 96),(R (R Z2222 u105 105) u123 123),(R u128 (R u112 Z3302 112) 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3905,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z919,(R u65 Z1670 65),(R u128 (R u112 Z2467 112) 128)⟩,⟨⟨(R u1 Z379 1),Z3986,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u6 Z1069 6),Z1828,(R Z2642 u123 123)⟩,⟨⟨Z561,Z4075,Z561,Z561⟩,(R u121 Z1260 121),(R u71 Z2000 71),(R Z2805 u120 120)⟩,⟨(R u71 Z730 71),Z1471,Z2265,Z3375⟩⟩,⟨⟨⟨Z190,Z3925,Z190,Z190⟩,Z949,Z1715,(R u57 Z2503 57)⟩,⟨⟨Z437,(R Z4010 u60 60),Z437,Z437⟩,Z1110,Z1869,(R Z2696 u120 120)⟩,⟨⟨(R Z601 u5 5),(R Z4110 u60 60),(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1317 u122 122),(R u57 Z2076 57),Z2845⟩,⟨(R u1 Z806 1),(R u32 Z1493 32),(R (R Z2323 u105 105) u125 125),Z3469⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3946,(R u70 Z278 70),(R u70 Z278 70)⟩,Z995,Z1745,(R (R (R Z2563 u52 52) u58 58) u178 178)⟩,⟨⟨Z474,Z4032,Z474,Z474⟩,(R u71 Z1152 71),(R Z1904 u69 69),(R Z2748 u125 125)⟩,⟨⟨(R u6 Z638 6),Z4134,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1370 u123 123),(R (R Z2166 u105 105) u122 122),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨Z849,(R Z1530 u96 96),(R u112 Z2357 112),Z3559⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3816,(R u65 Z31 65),(R u65 Z31 65)⟩,Z894,(R (R (R u32 (R Z1609 u28 28) 32) u64 64) u160 160),(R u63 Z2398 63)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3970,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1045,Z1789,(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨Z524,Z4058,Z524,Z524⟩,(R u57 Z1231 57),Z1952,Z2778⟩,⟨(R u7 Z688 7),(R (R Z1450 u61 61) u157 157),Z2253,Z3319⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3909,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z926,(R u65 Z1682 65),(R u128 (R u112 Z2475 112) 128)⟩,⟨⟨(R u65 Z396 65),Z3993,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u6 Z1077 6),Z1839,Z2675⟩,⟨⟨Z569,Z4081,Z569,Z569⟩,Z1274,Z2005,(R u56 Z2810 56)⟩,⟨(R u32 Z745 32),(R Z1479 u125 125),Z2269,Z3382⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3929,(R u6 Z259 6),(R u6 Z259 6)⟩,(R (R (R Z973 u28 28) u52 52) u148 148),Z1722,(R u121 Z2519 121)⟩,⟨⟨Z451,Z4016,Z451,Z451⟩,(R u7 Z1120 7),Z1879,Z2707⟩,⟨⟨Z612,Z4116,Z612,Z612⟩,(R Z1321 u122 122),(R u57 Z2083 57),(R (R Z2857 u120 120) u127 127)⟩,⟨(R u65 Z821 65),Z1499,(R (R Z2328 u105 105) u125 125),Z3489⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3950,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1002,Z1751,Z2568⟩,⟨⟨Z481,Z4037,Z481,Z481⟩,Z1158,(R u6 Z1915 6),Z2753⟩,⟨⟨(R u6 Z648 6),Z4147,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1374 u123 123),Z2170,Z3098⟩,⟨Z860,(R u32 Z1535 32),Z2361,Z3641⟩⟩⟩,⟨⟨⟨⟨Z35,Z3868,Z35,Z35⟩,Z900,(R (R (R u32 (R Z1613 u28 28) 32) u64 64) u160 160),(R u112 Z2410 112)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3976,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R Z1054 u69 69),Z1798,Z2623⟩,⟨⟨Z528,Z4065,Z528,Z528⟩,Z1237,(R u7 Z1968 7),Z2787⟩,⟨(R Z709 u143 143),Z1456,Z2257,Z3325⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3915,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z933,Z1695,(R u112 Z2483 112)⟩,⟨⟨(R u65 Z408 65),Z3998,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u70 Z1093 70),Z1847,Z2682⟩,⟨⟨Z578,(R Z4087 u60 60),Z578,Z578⟩,(R (R (R Z1292 u28 28) u58 58) u154 154),(R Z2033 u48 48),(R u63 (R u56 Z2814 56) 63)⟩,⟨(R u112 Z778 112),(R u32 Z1483 32),Z2294,Z3388⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3935,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z979,Z1730,(R u121 Z2528 121)⟩,⟨⟨Z459,Z4021,Z459,Z459⟩,(R u7 Z1130 7),Z1884,(R (R Z2726 u61 61) u181 181)⟩,⟨⟨Z619,Z4121,Z619,Z619⟩,(R (R (R Z1346 u28 28) u59 59) u155 155),(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R u56 Z2883 56) u64 64) u184 184)⟩,⟨(R u65 Z830 65),Z1513,Z2336,Z3498⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3956,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1013,Z1763,Z2579⟩,⟨⟨Z490,Z4042,Z490,Z490⟩,(R u56 (R u32 Z1178 32) 56),(R u6 Z1923 6),(R u56 Z2757 56)⟩,⟨⟨(R u70 Z661 70),Z4153,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1409,(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z870,(R u32 Z1539 32),(R u112 Z2366 112),Z3661⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3901,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z907,(R u1 Z1653 1),Z2419⟩,⟨⟨Z368,Z3982,Z368,Z368⟩,(R u6 Z1060 6),Z1812,Z2632⟩,⟨⟨(R (R (R Z553 u28 28) u44 44) u140 140),Z4070,(R (R (R Z553 u28 28) u44 44) u140 140),(R (R (R Z553 u28 28) u44 44) u140 140)⟩,(R u121 Z1252 121),(R u71 Z1991 71),(R Z2800 u120 120)⟩,⟨(R u71 Z723 71),Z1462,(R u112 Z2261 112),Z3352⟩⟩,⟨⟨⟨Z163,Z3919,Z163,Z163⟩,Z942,Z1704,(R u57 Z2496 57)⟩,⟨⟨Z424,Z4004,Z424,Z424⟩,(R u70 Z1100 70),Z1851,Z2689⟩,⟨⟨Z584,Z4104,Z584,Z584⟩,Z1298,(R u57 Z2067 57),Z2819⟩,⟨(R u1 Z798 1),Z1488,(R (R Z2302 u61 61) u173 173),Z3443⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3942,(R u70 Z274 70),(R u70 Z274 70)⟩,Z987,Z1741,Z2537⟩,⟨⟨Z468,Z4026,Z468,Z468⟩,(R u71 Z1144 71),Z1892,Z2739⟩,⟨⟨(R Z628 u69 69),Z4127,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1353,Z2154,(R u57 Z2927 57)⟩,⟨(R u65 Z837 65),Z1525,Z2348,Z3517⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3960,(R u71 Z308 71),(R u71 Z308 71)⟩,(R Z1027 u5 5),Z1774,(R Z2588 u122 122)⟩,⟨⟨Z506,Z4048,Z506,Z506⟩,(R (R Z1214 u96 96) u120 120),(R u70 Z1938 70),Z2762⟩,⟨⟨(R u70 Z670 70),Z4160,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1416,(R (R Z2217 u105 105) u123 123),(R u128 Z3198 128)⟩,⟨Z876,(R u63 (R u32 Z1544 32) 63),(R u112 Z2371 112),Z3689⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2223041 ok2223041)
