import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s2094715 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3178833) (lf 286739) (lf 286739)) (lf 56628540153895) (lf 954875284611965060) (lf 130307497435301)) (node (node (lf 1433735) (lf 10200743943) (lf 1433735) (lf 1433735)) (lf 15906349229) (lf 7315497029) (lf 1062978719843958954)) (node (node (lf 84023517438318590189256710) (lf 98966247473176) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 105015777091751) (lf 990910679573217428) (lf 62129789599792)) (node (node (lf 14832345243) (lf 15034024008) (lf 14832345243) (lf 14832345243)) (lf 33539064504365) (lf 14832853205) (lf 3219847))) (node (node (node (lf 1105927) (lf 3211631) (lf 1105927) (lf 1105927)) (lf 26940786663433) (lf 118211393167559) (lf 131407277777095)) (node (node (lf 1543675923) (lf 14630469639) (lf 1543675923) (lf 1543675923)) (lf 16040452267) (lf 7449747535) (lf 15906726061)) (node (node (lf 13745439023113) (lf 117659019165736) (lf 13745439023113) (lf 13745439023113)) (lf 3825655849) (lf 9076770979996205891734) (lf 17114783959)) (node (node (lf 6375858207) (lf 119861129461846) (lf 6375858207) (lf 6375858207)) (lf 4228341791) (lf 69825364451407) (lf 3211535))) (node (node (node (lf 7379382255801213173892) (lf 11275378728) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 8560118009301034123428) (lf 119310502125765) (lf 132506789404873)) (node (node (lf 46731190509587) (lf 10200743953) (lf 46731190509587) (lf 46731190509587)) (lf 1080961229026328720) (lf 1712209) (lf 69826572574767)) (node (node (lf 7969714099905612644488) (lf 125356405981236) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 101717107974297) (lf 123709622395033) (lf 876603)) (node (node (lf 123705863954585) (lf 15436873830) (lf 123705863954585) (lf 123705863954585)) (lf 140200551833759) (lf 122610245099679) (lf 3178785))) (node (node (node (lf 1679493) (lf 1835141) (lf 1679493) (lf 1679493)) (lf 3288703013) (lf 8560262142083443753096) (lf 9150666052578913616040)) (node (node (lf 117110136316053) (lf 14630920282) (lf 117110136316053) (lf 117110136316053)) (lf 32988905898004) (lf 14430134419) (lf 140203773485231)) (node (node (lf 120407194820755) (lf 136351656640566) (lf 120407194820755) (lf 120407194820755)) (lf 103916399648939) (lf 122610245001371) (lf 17114718431)) (node (node (lf 55528894341157) (lf 139653681234026) (lf 55528894341157) (lf 55528894341157)) (lf 1613893) (lf 8302034753247350751392) (lf 3178801)))) (node (node (node (node (lf 1204357) (lf 3342673) (lf 1204357) (lf 1204357)) (lf 88859811084653856798556166) (lf 1630279) (lf 1062975421309026468)) (node (node (lf 1695919) (lf 12080021511) (lf 1695919) (lf 1695919)) (lf 3288719399) (lf 14832738507) (lf 62129722712141)) (node (node (lf 100615985504407) (lf 116558433779736) (lf 100615985504407) (lf 100615985504407)) (lf 135801968320663) (lf 1761367) (lf 16175177961)) (node (node (lf 12684861589) (lf 131954818023496) (lf 12684861589) (lf 12684861589)) (lf 11658617006051033448476) (lf 123709890928845) (lf 3326211))) (node (node (node (lf 581639) (lf 3162491) (lf 581639) (lf 581639)) (lf 252227970163589128) (lf 963883583378350214) (lf 135805726941351)) (node (node (lf 10403094675) (lf 15301640199) (lf 10403094675) (lf 10403094675)) (lf 8781505959783715651750) (lf 7449862223) (lf 15906676941)) (node (node (lf 252215324504653832) (lf 126455112319016) (lf 252215324504653832) (lf 252215324504653832)) (lf 66524279136281) (lf 119311441764553) (lf 16577650871)) (node (node (lf 14966595743) (lf 128657222615126) (lf 14966595743) (lf 14966595743)) (lf 8523341879) (lf 12913288357382577569822) (lf 3326223))) (node (node (node (lf 630801) (lf 12214902838) (lf 630801) (lf 630801)) (lf 8560118009301034107016) (lf 128107668906183) (lf 128108608430249)) (node (node (lf 46732801155093) (lf 12080021521) (lf 46732801155093) (lf 46732801155093)) (lf 12550840499) (lf 12396716465226540220432) (lf 69826438291503)) (node (node (lf 1269787) (lf 136351522422836) (lf 1269787) (lf 1269787)) (lf 101716973658265) (lf 9150593986187708924056) (lf 1941693)) (node (node (lf 1008894837821472912) (lf 17047486590) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 1144019321196232862) (lf 140202699579551) (lf 3178789))) (node (node (node (lf 918828892453732484) (lf 15436128358) (lf 918828892453732484) (lf 918828892453732484)) (lf 7315234853) (lf 129206509478091) (lf 131407546245323)) (node (node (lf 7822230220957683957892) (lf 15302008932) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 103916265447573) (lf 51132995510293) (lf 9372026984762366017710)) (node (node (lf 981871590655615122) (lf 117660227125306) (lf 981871590655615122) (lf 981871590655615122)) (lf 105015911276699) (lf 999920078253801626) (lf 2089209)) (node (lf 125905692598437) (lf 55530505150531) (lf 128658297356515) (lf 3309887)))) (node (node (node (node (lf 73733) (lf 3162463) (lf 73733) (lf 73733)) (lf 127005875314855) (lf 56630151028807) (lf 7382818886)) (node (node (lf 270353) (lf 12482723847) (lf 270353) (lf 270353)) (lf 7449468967) (lf 15906513101) (lf 62129722662957)) (node (node (lf 118208171532435) (lf 128653061865496) (lf 118208171532435) (lf 118208171532435)) (lf 9076626847213796245654) (lf 5839044630) (lf 2023635)) (node (node (lf 1302559) (lf 119860995244116) (lf 1302559) (lf 1302559)) (lf 12685107373) (lf 15101304989) (lf 3227913))) (node (node (node (lf 1630343) (lf 3342715) (lf 1630343) (lf 1630343)) (lf 128104447402149) (lf 44535120453701) (lf 8781695141208057757862)) (node (node (lf 12013723795) (lf 15704342535) (lf 12013723795) (lf 12013723795)) (lf 7583703087) (lf 16040730831) (lf 62129856929895)) (node (node (lf 119307280507017) (lf 139649252048936) (lf 119307280507017) (lf 119307280507017)) (lf 66524279119913) (lf 123709622509721) (lf 16712016089)) (node (node (lf 12819095703) (lf 15034171482) (lf 12819095703) (lf 12819095703)) (lf 69823216672799) (lf 123710025195679) (lf 3162391))) (node (node (node (lf 630813) (lf 13422862408) (lf 630813) (lf 630813)) (lf 129205167038635) (lf 128107668906181) (lf 136904835899561)) (node (node (lf 86321931657363) (lf 12482723857) (lf 86321931657363) (lf 86321931657363)) (lf 12550824083) (lf 8855378520966094717072) (lf 132507192090799)) (node (node (lf 10404224882845128286226) (lf 116560447045686) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1116994424628641944) (lf 423388948615217178) (lf 8523735135)) (node (node (lf 23092294615075) (lf 136354743648356) (lf 23092294615075) (lf 23092294615075)) (lf 4228259873) (lf 15101321437) (lf 3162407))) (node (node (node (lf 385055) (lf 16107217008) (lf 385055) (lf 385055)) (lf 11611234469) (lf 128656686547147) (lf 130307900137643)) (node (node (lf 30238650343447) (lf 15704662122) (lf 30238650343447) (lf 30238650343447)) (lf 828761849185206420) (lf 50583239688212) (lf 1974385)) (node (node (lf 4093911069) (lf 126456320278586) (lf 4093911069) (lf 4093911069)) (lf 855787295844221082) (lf 51133398294605) (lf 2040049)) (node (lf 1026915284316102788) (lf 55531042054213) (lf 7248584740) (lf 3293509)))) (node (node (node (node (lf 1122437) (lf 3195245) (lf 1122437) (lf 1122437)) (lf 1035927981531652230) (lf 56630687883331) (lf 131407277777123)) (node (node (lf 1319057) (lf 14227767303) (lf 1319057) (lf 1319057)) (lf 12819243183) (lf 8707854109071898132676) (lf 15906726117)) (node (node (lf 7895918115861830975622) (lf 98967321215016) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 3825655861) (lf 122609976533143) (lf 1728691)) (node (node (lf 6375612447) (lf 128657088397396) (lf 6375612447) (lf 6375612447)) (lf 851282596235411612) (lf 1826911) (lf 3260685))) (node (node (node (lf 79791760533807327459983364) (lf 1187845) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 128105521160357) (lf 40136872591368) (lf 132506789404901)) (node (node (lf 7748434236364146507923) (lf 16643981319) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 7583703081) (lf 14966972615) (lf 69826572574823)) (node (node (lf 119307280490633) (lf 116560312827956) (lf 119307280490633) (lf 119307280490633)) (lf 8120639513) (lf 123709622493337) (lf 1040491)) (node (node (lf 1318945) (lf 131956025983066) (lf 1318945) (lf 1318945)) (lf 140200551866551) (lf 140202833862863) (lf 3162395))) (node (node (node (lf 1417361) (lf 14362386518) (lf 1417361) (lf 1417361)) (lf 128655344107691) (lf 7969930299079227113608) (lf 9150666052579048063176)) (node (node (lf 117108525670547) (lf 14227767313) (lf 117108525670547) (lf 117108525670547)) (lf 33538661720085) (lf 14430150867) (lf 140203773485287)) (node (node (lf 102814874558611) (lf 125356540198966) (lf 102814874558611) (lf 102814874558611)) (lf 279256166205571098) (lf 121510733439179) (lf 69826371108926)) (node (node (lf 55528894275619) (lf 136354877866086) (lf 55528894275619) (lf 55528894275619)) (lf 34088618950688) (lf 15101305049) (lf 3326247))) (node (node (node (lf 1302673) (lf 17046741118) (lf 1302673) (lf 1302673)) (lf 12685025453) (lf 5436448837) (lf 129207851638955)) (node (node (lf 47830836371475) (lf 16644186232) (lf 47830836371475) (lf 47830836371475)) (lf 34088619008038) (lf 119311307415701) (lf 62129722499121)) (node (node (lf 6241624093) (lf 139650460008506) (lf 6241624093) (lf 6241624093)) (lf 1548349) (lf 123709890977997) (lf 139654621692128)) (node (lf 30239321546787) (lf 117111747322053) (lf 128108474425541) (lf 3227975))))) (node (node (node (node (node (lf 548883) (lf 3211601) (lf 548883) (lf 548883)) (lf 56628540137507) (lf 1026932878649892996) (lf 1062977070778040516)) (node (node (lf 1695879) (lf 10201653272) (lf 1695879) (lf 1695879)) (lf 8707709976289488486564) (lf 7315628109) (lf 1071985919098699946)) (node (node (lf 87421443301523) (lf 100065759117336) (lf 87421443301523) (lf 87421443301523)) (lf 105015777091735) (lf 972894631594852500) (lf 62129655382064)) (node (node (lf 10805813397) (lf 125357748158536) (lf 10805813397) (lf 10805813397)) (lf 33539064504349) (lf 121510733455517) (lf 3227907))) (node (node (node (lf 73735) (lf 3285391) (lf 73735) (lf 73735)) (lf 26940786647049) (lf 127007486189767) (lf 131407277777063)) (node (node (lf 1812111379) (lf 14630838362) (lf 1812111379) (lf 1812111379)) (lf 12819226791) (lf 5302214727) (lf 16175177957)) (node (node (lf 18143619768329) (lf 119858042454056) (lf 18143619768329) (lf 18143619768329)) (lf 3825655833) (lf 9076798002144061472918) (lf 17114783927)) (node (node (lf 10805829787) (lf 15034138710) (lf 10805829787) (lf 10805829787)) (lf 8523341883) (lf 69825364418639) (lf 3244303))) (node (node (node (lf 7379454313395251101828) (lf 12080021509) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 8560081976655523119240) (lf 128106595147973) (lf 132506789404841)) (node (node (lf 46732801122323) (lf 10201735192) (lf 46732801122323) (lf 46732801122323)) (lf 1080961229026295952) (lf 62127843434569) (lf 69826438324327)) (node (node (lf 7969822186296669536392) (lf 126455917625396) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 136901614297269) (lf 9150593986187843240136) (lf 745531)) (node (node (lf 123705863938201) (lf 15705309290) (lf 123705863938201) (lf 123705863938201)) (lf 860289795624386718) (lf 140202699612367) (lf 3211553))) (node (node (node (lf 1417373) (lf 15301640197) (lf 1417373) (lf 1417373)) (lf 4094042157) (lf 1663051) (lf 1925227)) (node (node (lf 117110136348821) (lf 1835025) (lf 117110136348821) (lf 117110136348821)) (lf 270246767524872212) (lf 14698569875) (lf 140203773452495)) (node (node (lf 120409073901723) (lf 139650191573046) (lf 120409073901723) (lf 120409073901723)) (lf 103916399648923) (lf 120410684874907) (lf 17114718399)) (node (node (lf 88253503491431971867082756) (lf 136355548954736) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 46734143692867) (lf 15504023779) (lf 3211569)))) (node (node (node (node (lf 1204359) (lf 3195229) (lf 1204359) (lf 1204359)) (lf 88859811120685952352403462) (lf 47833655337027) (lf 1062977070777794724)) (node (node (lf 927837191354318982) (lf 12080701492) (lf 927837191354318982) (lf 927837191354318982)) (lf 4228259887) (lf 15906480331) (lf 62129722712109)) (node (node (lf 118208171548823) (lf 119856968712216) (lf 118208171548823) (lf 118208171548823)) (lf 7010591510958326464662) (lf 52232641372183) (lf 16175177937)) (node (node (lf 14832345237) (lf 136352864600136) (lf 14832345237) (lf 14832345237)) (lf 103916399665325) (lf 15101305045) (lf 3350935))) (node (node (node (lf 1122439) (lf 3187075) (lf 1122439) (lf 1122439)) (lf 252227970163572744) (lf 1035941177416278150) (lf 131407143297191)) (node (node (lf 12013707411) (lf 15301927012) (lf 12013707411) (lf 12013707411)) (lf 1450033) (lf 14027448523) (lf 15906676909)) (node (node (lf 252219172996694024) (lf 128654135607336) (lf 252219172996694024) (lf 252219172996694024)) (lf 3825639465) (lf 136903762043093) (lf 9372063017957162926262)) (node (node (lf 10671579287) (lf 131955757547606) (lf 10671579287) (lf 10671579287)) (lf 8523341871) (lf 123710025195735) (lf 3178773))) (node (node (node (lf 237573) (lf 12482723845) (lf 237573) (lf 237573)) (lf 1400875) (lf 119310502125705) (lf 132506789388489)) (node (node (lf 46732801187861) (lf 12080783412) (lf 46732801187861) (lf 46732801187861)) (lf 12148170899) (lf 123709085573321) (lf 110621361574202983892762670)) (node (node (lf 50029725442067) (lf 139650057355316) (lf 50029725442067) (lf 50029725442067)) (lf 136901614280873) (lf 1794139) (lf 1810621)) (node (node (lf 1008894837687255184) (lf 126459138850916) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 1144019320927797406) (lf 8265145767599913156766) (lf 3195173))) (node (node (node (lf 253969) (lf 15704342533) (lf 253969) (lf 253969)) (lf 7315365933) (lf 129207314784459) (lf 131407546245291)) (node (node (lf 1237015) (lf 15435874321) (lf 1237015) (lf 1237015)) (lf 103915996881045) (lf 6174711876) (lf 8855513644349823500462)) (node (node (lf 981886983952629915) (lf 119859250413626) (lf 981886983952629915) (lf 981886983952629915)) (lf 105015911211163) (lf 990912328639266970) (lf 2089201)) (node (lf 125906229469349) (lf 55531042021443) (lf 1876069) (lf 3326271)))) (node (node (node (node (lf 172037) (lf 3318163) (lf 172037) (lf 172037)) (lf 127005875364007) (lf 56630687899719) (lf 7382818854)) (node (node (lf 401425) (lf 12483354682) (lf 401425) (lf 401425)) (lf 7449600047) (lf 14832738501) (lf 13429734148749316948012)) (node (node (lf 118209782145171) (lf 131951596797976) (lf 118209782145171) (lf 118209782145171)) (lf 9076653869361651826838) (lf 51682885550102) (lf 2023603)) (node (node (lf 2214846491) (lf 15034122324) (lf 2214846491) (lf 2214846491)) (lf 12685107357) (lf 14832804045) (lf 3178765))) (node (node (node (lf 1122313) (lf 1105925) (lf 1122313) (lf 1122313)) (lf 101716168335497) (lf 40136939708425) (lf 9076843046387410583718)) (node (node (lf 14161207443) (lf 15704580202) (lf 14161207443) (lf 14161207443)) (lf 3288703017) (lf 13893198023) (lf 69826572574827)) (node (node (lf 119309428007063) (lf 100067638165556) (lf 119309428007063) (lf 119309428007063)) (lf 66524279119897) (lf 119311441666201) (lf 16712016057)) (node (node (lf 14966579351) (lf 125358956118106) (lf 14966579351) (lf 14966579351)) (lf 96114251522628260181950494) (lf 123710025162959) (lf 3211543))) (node (node (node (lf 630829) (lf 14227767301) (lf 630829) (lf 630829)) (lf 129205167055019) (lf 119310502109321) (lf 128108474212521)) (node (node (lf 99516071190675) (lf 12483436602) (lf 99516071190675) (lf 99516071190675)) (lf 837769598330101906) (lf 8855446076609906966672) (lf 140203907735783)) (node (node (lf 10404368998033204142098) (lf 117659958689846) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1116994424494424216) (lf 122610379350227) (lf 8523735103)) (node (node (lf 1351717) (lf 139653278580836) (lf 1351717) (lf 1351717)) (lf 34088887451696) (lf 15101321433) (lf 3211559))) (node (node (node (lf 647199) (lf 16643981317) (lf 647199) (lf 647199)) (lf 12684992683) (lf 128657491869899) (lf 131407411962059)) (node (node (lf 47830836387863) (lf 16107044881) (lf 47830836387863) (lf 47830836387863)) (lf 846776247694688404) (lf 50583239688212) (lf 62129856946257)) (node (node (lf 6241394717) (lf 128655343566906) (lf 6241394717) (lf 6241394717)) (lf 855787295844155546) (lf 51133398294557) (lf 2040033)) (node (lf 1026919682631049348) (lf 55531042086981) (lf 6778552356) (lf 3342661)))) (node (node (node (node (lf 1220741) (lf 3309933) (lf 1220741) (lf 1220741)) (lf 1384489) (lf 56630687948871) (lf 128108608643271)) (node (node (lf 1450129) (lf 14228185172) (lf 1450129) (lf 1450129)) (lf 16040468655) (lf 1695823) (lf 130307900350669)) (node (node (lf 7896026205551422750854) (lf 100066832859176) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 31339772813353) (lf 9076798002144061571270) (lf 135255098540210)) (node (node (lf 6375596059) (lf 131955623329876) (lf 6375596059) (lf 6375596059)) (lf 1564735) (lf 52232909938767) (lf 3293453))) (node (node (node (lf 79791760605864921497911300) (lf 1089553) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 128104447385737) (lf 43985364631560) (lf 136904835916005)) (node (node (lf 1220629) (lf 16644104312) (lf 1220629) (lf 1220629)) (lf 91882494582086001678942224) (lf 16040714439) (lf 62129856897103)) (node (node (lf 119309428007061) (lf 117659824472116) (lf 119309428007061) (lf 119309428007061)) (lf 66524279021593) (lf 119311307448473) (lf 1040475)) (node (node (lf 2214846489) (lf 136354072559706) (lf 2214846489) (lf 2214846489)) (lf 140200551866543) (lf 140202833862815) (lf 3195163))) (node (node (node (lf 1679505) (lf 14630469637) (lf 1679505) (lf 1679505)) (lf 1417261) (lf 8560226109437932765320) (lf 9150666052579048063144)) (node (node (lf 117110136283283) (lf 14228267092) (lf 117110136283283) (lf 117110136283283)) (lf 32989107363876) (lf 14698586323) (lf 131407411994831)) (node (node (lf 120407060603027) (lf 126456051843126) (lf 120407060603027) (lf 120407060603027)) (lf 105016045559987) (lf 121510733439131) (lf 17114783983)) (node (node (lf 29140078370853) (lf 139653412798566) (lf 29140078370853) (lf 29140078370853)) (lf 32989107322912) (lf 15101304993) (lf 3162411))) (node (node (node (lf 1433745) (lf 1187847) (lf 1433745) (lf 1433745)) (lf 15906250925) (lf 6241787981) (lf 1071986469458690250)) (node (node (lf 47832446984211) (lf 17046683665) (lf 47832446984211) (lf 47832446984211)) (lf 34088619008022) (lf 121510330671253) (lf 62129789829200)) (node (node (lf 10805813403) (lf 116561655005256) (lf 10805813403) (lf 10805813403)) (lf 4094124085) (lf 15101305051) (lf 3162371)) (node (lf 56627600613411) (lf 125907840344261) (lf 130307497681093) (lf 3293511))))) (node (node (node (node (node (lf 548899) (lf 3244369) (lf 548899) (lf 548899)) (lf 56628540203047) (lf 1026937276696404100) (lf 1062977070778040484)) (node (node (lf 1433759) (lf 11274616839) (lf 1433759) (lf 1433759)) (lf 1433647) (lf 14027432139) (lf 1941613)) (node (node (lf 100615582834835) (lf 102264782405656) (lf 100615582834835) (lf 100615582834835)) (lf 135802505339063) (lf 990909030104334484) (lf 16175194349)) (node (node (lf 12684894365) (lf 126457259802696) (lf 12684894365) (lf 12684894365)) (lf 4094074925) (lf 14832853197) (lf 3260675))) (node (node (node (lf 188423) (lf 3342703) (lf 188423) (lf 188423)) (lf 252227970163589156) (lf 127008023060679) (lf 128108608413863)) (node (node (lf 14295127719955) (lf 1835015) (lf 14295127719955) (lf 14295127719955)) (lf 16040452263) (lf 6375989319) (lf 16175177933)) (node (node (lf 18143619751945) (lf 15033761832) (lf 18143619751945) (lf 18143619751945)) (lf 8120639543) (lf 9076798001593970114710) (lf 16577781975)) (node (node (lf 10805829783) (lf 125358687682646) (lf 10805829783) (lf 10805829783)) (lf 4228309039) (lf 69825364418591) (lf 3260687))) (node (node (node (lf 237585) (lf 12080685108) (lf 237585) (lf 237585)) (lf 8560118005452542083208) (lf 110514274869385) (lf 136904835915977)) (node (node (lf 29139004497941) (lf 11274616849) (lf 29139004497941) (lf 29139004497941)) (lf 1080961228892078224) (lf 62127843418185) (lf 61030076833839)) (node (node (lf 7969822190145161576584) (lf 128654940913716) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 101717107875993) (lf 9150593986187843240088) (lf 1702429935492874298)) (node (node (lf 725166411895472272) (lf 16107962480) (lf 725166411895472272) (lf 725166411895472272)) (lf 1144019321196298414) (lf 140202699612319) (lf 3277089))) (node (node (node (lf 1679517) (lf 15301910628) (lf 1679517) (lf 1679517)) (lf 7315267629) (lf 12175328519692063703115) (lf 7449976939)) (node (node (lf 6641530511650192507012) (lf 1835153) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 103915996995733) (lf 981902380739747986) (lf 140203773452463)) (node (node (lf 120409073868947) (lf 109963645616186) (lf 120409073868947) (lf 120409073868947)) (lf 103916399583387) (lf 999920078253867210) (lf 17114587327)) (node (node (lf 88255274378863047984037892) (lf 139654083887216) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 55530236715075) (lf 15772459235) (lf 3178809)))) (node (node (node (node (lf 9798992004) (lf 3277149) (lf 9798992004) (lf 9798992004)) (lf 100617059377319) (lf 56629748359235) (lf 1892455)) (node (node (lf 1187857) (lf 12214255623) (lf 1187857) (lf 1187857)) (lf 7449485359) (lf 14027432133) (lf 59930565189709)) (node (node (lf 118209782161559) (lf 15033630744) (lf 118209782161559) (lf 118209782161559)) (lf 9076653869361651925158) (lf 6308945990) (lf 8892402629997261095088)) (node (node (lf 14832607389) (lf 139651399532616) (lf 14832607389) (lf 14832607389)) (lf 103916399665309) (lf 123709890928797) (lf 3178761))) (node (node (node (lf 1237127) (lf 3195259) (lf 1237127) (lf 1237127)) (lf 101716168335525) (lf 1035945575865442438) (lf 9076870068535266394310)) (node (node (lf 14161191059) (lf 15435874311) (lf 14161191059) (lf 14161191059)) (lf 3288719401) (lf 14027448519) (lf 8855504637150434525356)) (node (node (lf 252219172996677640) (lf 131952670539816) (lf 252219172996677640) (lf 252219172996677640)) (lf 3825639449) (lf 119311441764505) (lf 2039929)) (node (node (lf 12819095707) (lf 136353804124246) (lf 12819095707) (lf 12819095707)) (lf 8523341855) (lf 123710025195727) (lf 3195157))) (node (node (node (lf 368645) (lf 12483338298) (lf 368645) (lf 368645)) (lf 10994736874783114616866) (lf 128106595147913) (lf 132506789388457)) (node (node (lf 83417800140907063963435012) (lf 12214255633) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 12550856883) (lf 123709085556937) (lf 132507192090855)) (node (node (lf 50031738724379) (lf 102266795671606) (lf 50031738724379) (lf 50031738724379)) (lf 1116994424628740264) (lf 6376104027) (lf 15839494332)) (node (node (lf 2617548835) (lf 128658162139236) (lf 2617548835) (lf 2617548835)) (lf 4228358193) (lf 9371954918370892693662) (lf 3227941))) (node (node (node (lf 385041) (lf 15704563818) (lf 385041) (lf 385041)) (lf 3984766962290204688420) (lf 129207314800843) (lf 130307900334283)) (node (node (lf 30238247673875) (lf 15436226662) (lf 30238247673875) (lf 30238247673875)) (lf 846777897163571364) (lf 6174711828) (lf 9372026984762365821102)) (node (node (lf 1286173) (lf 15033909306) (lf 1286173) (lf 1286173)) (lf 102816351084699) (lf 999919527894007962) (lf 2089185)) (node (lf 125906229502117) (lf 46734412161093) (lf 59930162274341) (lf 3350935)))) (node (node (node (node (lf 303109) (lf 3342687) (lf 303109) (lf 303109)) (lf 819750800968704134) (lf 47834057990211) (lf 6912786470)) (node (node (lf 663569) (lf 13422362631) (lf 663569) (lf 663569)) (lf 11879702699) (lf 15906480325) (lf 13429720636300764741676)) (node (node (lf 118209782210711) (lf 136349643374616) (lf 118209782210711) (lf 118209782210711)) (lf 9076653868811560468630) (lf 119311441649815) (lf 1859795)) (node (node (lf 2214846487) (lf 125358553464916) (lf 2214846487) (lf 2214846487)) (lf 12685058221) (lf 14832803997) (lf 3195149))) (node (node (node (lf 40134926082057) (lf 1089543) (lf 40134926082057) (lf 40134926082057)) (lf 128105521160359) (lf 44535120437257) (lf 9076870068535266164902)) (node (node (lf 12013756563) (lf 16107044871) (lf 12013756563) (lf 12013756563)) (lf 62125695672361) (lf 14966972619) (lf 62129856929871)) (node (node (lf 101715631349909) (lf 102266661453876) (lf 101715631349909) (lf 101715631349909)) (lf 3825541145) (lf 123709622493385) (lf 16711884985)) (node (node (lf 14966841503) (lf 126458467762266) (lf 14966841503) (lf 14966841503)) (lf 105015911309487) (lf 140202833862871) (lf 3227927))) (node (node (node (lf 9887797121271134814212) (lf 14228168788) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 102266259734699) (lf 128106595131529) (lf 132506789159081)) (node (node (lf 117108257235091) (lf 13422362641) (lf 117108257235091) (lf 117108257235091)) (lf 1482805) (lf 8855446076609906933904) (lf 132507192058063)) (node (node (lf 102815008792731) (lf 119858981978166) (lf 102815008792731) (lf 102815008792731)) (lf 1531963) (lf 122610379350219) (lf 8523604031)) (node (node (lf 29139809902627) (lf 128658296356966) (lf 29139809902627) (lf 29139809902627)) (lf 34088887451680) (lf 15101321425) (lf 3227943))) (node (node (node (lf 647215) (lf 16644087928) (lf 647215) (lf 647215)) (lf 15906218155) (lf 1679437) (lf 131407411962027)) (node (node (lf 47832447000599) (lf 16107315312) (lf 47832447000599) (lf 47832447000599)) (lf 846777897163456660) (lf 119311307530437) (lf 62129856946225)) (node (node (lf 4093878293) (lf 131953878499386) (lf 4093878293) (lf 4093878293)) (lf 846779546229620890) (lf 1567303803656044572) (lf 1974497)) (node (lf 1368103) (lf 97926090784102505085681668) (lf 59380406452260) (lf 3162439)))) (node (node (node (node (lf 1351813) (lf 3342701) (lf 1351813) (lf 1351813)) (lf 26940786663461) (lf 98530627489893313900199942) (lf 128108608643239)) (node (node (lf 1712273) (lf 14362001415) (lf 1712273) (lf 1712273)) (lf 11745452199) (lf 5436465223) (lf 130307900350637)) (node (node (lf 1253401) (lf 102265856147496) (lf 1253401) (lf 1253401)) (lf 31339772813337) (lf 8191327264458147414166) (lf 17114800375)) (node (node (lf 4228112407) (lf 136353669906516) (lf 4228112407) (lf 4228112407)) (lf 4228341815) (lf 69825364451415) (lf 3326221))) (node (node (node (lf 110512261243017) (lf 1187973) (lf 110512261243017) (lf 110512261243017)) (lf 128105521160329) (lf 43985364615176) (lf 128108608659657)) (node (node (lf 29138736029715) (lf 17046683655) (lf 29138736029715) (lf 29138736029715)) (lf 97318524526761) (lf 16040845519) (lf 62129856897071)) (node (node (lf 101715631349897) (lf 119858847760436) (lf 101715631349897) (lf 101715631349897)) (lf 94300641405253634983526424) (lf 136903762026649) (lf 1040443)) (node (node (lf 2214830105) (lf 139652607492186) (lf 2214830105) (lf 2214830105)) (lf 140200551866527) (lf 122610245099727) (lf 3244315))) (node (node (node (lf 1286277) (lf 14630821978) (lf 1286277) (lf 1286277)) (lf 3288703019) (lf 8560262138234951729288) (lf 9150634525732254580904)) (node (node (lf 99516339658901) (lf 14362484822) (lf 99516339658901) (lf 99516339658901)) (lf 32989107363860) (lf 14295916691) (lf 131407411994799)) (node (node (lf 120409073885339) (lf 128655075131446) (lf 120409073885339) (lf 120409073885339)) (lf 105016045559979) (lf 121510733373595) (lf 17114783967)) (node (node (lf 55528357437477) (lf 131957099724906) (lf 55528357437477) (lf 55528357437477)) (lf 4765294659) (lf 15101272273) (lf 3244331))) (node (node (node (lf 1695889) (lf 1105937) (lf 1695889) (lf 1695889)) (lf 12684992677) (lf 7315529805) (lf 1071986469458690218)) (node (node (lf 47832447049751) (lf 17046839422) (lf 47832447049751) (lf 47832447049751)) (lf 30790016876566) (lf 990910679573217476) (lf 62129789829168)) (node (node (lf 10537361557) (lf 117661166649416) (lf 10537361557) (lf 10537361557)) (lf 4094124077) (lf 123709890977949) (lf 3187075)) (node (lf 30239724216359) (lf 125908377215173) (lf 130307766132933) (lf 3342663))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3260753) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 88858040197222780681601030) (lf 1026937276964839556) (lf 1044961022799544484)) (node (node (lf 1695903) (lf 11275395112) (lf 1695903) (lf 1695903)) (lf 3288719403) (lf 13758980293) (lf 62129722712165)) (node (node (lf 118207768879251) (lf 109961363914776) (lf 118207768879251) (lf 118207768879251)) (lf 105015642742935) (lf 990910679573102740) (lf 16175194345)) (node (node (lf 14832378013) (lf 128656283091016) (lf 14832378013) (lf 14832378013)) (lf 4094074909) (lf 14832853149) (lf 3318163))) (node (node (node (lf 319495) (lf 3252619) (lf 319495) (lf 319495)) (lf 252224121671548936) (lf 127008023109831) (lf 131407143526567)) (node (node (lf 10134659219) (lf 1835143) (lf 10134659219) (lf 10134659219)) (lf 16040583343) (lf 7449731143) (lf 16175177901)) (node (node (lf 252219172996694036) (lf 125355600674856) (lf 252219172996694036) (lf 252219172996694036)) (lf 66524279136297) (lf 123709622509781) (lf 16577781943)) (node (node (lf 12819112095) (lf 126458199326806) (lf 12819112095) (lf 12819112095)) (lf 4228309023) (lf 12913148743045081579550) (lf 3293455))) (node (node (node (lf 368657) (lf 12214255621) (lf 368657) (lf 368657)) (lf 8560118009301034123400) (lf 128107132035271) (lf 136904835915945)) (node (node (lf 46731190542357) (lf 11275477032) (lf 46731190542357) (lf 46731190542357)) (lf 12282405043) (lf 12396576851988690042896) (lf 69826438291535)) (node (node (lf 7969822190145161560200) (lf 131953475846196) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 136901614297241) (lf 9150593986187843141784) (lf 1941725)) (node (node (lf 1008894837821505680) (lf 16644833400) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 1144019321196298398) (lf 140202699579599) (lf 3293473))) (node (node (node (lf 1679533) (lf 15435874309) (lf 1679533) (lf 1679533)) (lf 4094009381) (lf 120410416455883) (lf 61030211084363)) (node (node (lf 7822122132367603810436) (lf 15301640209) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 103916265447589) (lf 1744981) (lf 9372026984762366017742)) (node (node (lf 837756402579759250) (lf 116560715481146) (lf 837756402579759250) (lf 837756402579759250)) (lf 105015911276715) (lf 999920078253867162) (lf 1148553160883421374)) (node (node (lf 99517413531813) (lf 139654620758136) (lf 99517413531813) (lf 99517413531813)) (lf 46734412128323) (lf 15772475619) (lf 3277117)))) (node (node (node (node (lf 1089541) (lf 3342685) (lf 1089541) (lf 1089541)) (lf 127005338443943) (lf 47834058006599) (lf 61029808136231)) (node (node (lf 139273) (lf 12214919222) (lf 139273) (lf 139273)) (lf 4228243495) (lf 14832771277) (lf 62129722662989)) (node (node (lf 100615985488019) (lf 125354526933016) (lf 100615985488019) (lf 100615985488019)) (lf 9076653869361651925142) (lf 6308945942) (lf 2023651)) (node (node (lf 8117414157133615939732) (lf 117661971955796) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 12685107381) (lf 15101305037) (lf 3211529))) (node (node (node (lf 1368199) (lf 3219847) (lf 1368199) (lf 1368199)) (lf 92919941079177) (lf 1646665) (lf 9076870068535266394278)) (node (node (lf 10403111059) (lf 15436144742) (lf 10403111059) (lf 10403111059)) (lf 62125695688745) (lf 14966989007) (lf 1957999)) (node (node (lf 101715094462613) (lf 136350717116456) (lf 101715094462613) (lf 101715094462613)) (lf 8120639541) (lf 123709622509769) (lf 16712130793)) (node (node (lf 14966579355) (lf 139652339056726) (lf 14966579355) (lf 14966579355)) (lf 69823216672815) (lf 140202833862875) (lf 3227925))) (node (node (node (lf 368669) (lf 13422362629) (lf 368669) (lf 368669)) (lf 129204361732267) (lf 128107132035269) (lf 136904835899593)) (node (node (lf 83418980732527781374738436) (lf 12215001142) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 12282388627) (lf 132506252353737) (lf 132507192090831)) (node (node (lf 50031738707987) (lf 109963377180726) (lf 50031738707987) (lf 50031738707987)) (lf 1116994424628740248) (lf 6241869851) (lf 2089087)) (node (node (lf 2885984291) (lf 131956697071716) (lf 2885984291) (lf 2885984291)) (lf 4228358177) (lf 9371950412022486253726) (lf 3309861))) (node (node (node (lf 647185) (lf 16107044869) (lf 647185) (lf 647185)) (lf 11879686315) (lf 119860593524939) (lf 130307900334251)) (node (node (lf 47830433718291) (lf 15704342545) (lf 47830433718291) (lf 47830433718291)) (lf 846777897163571348) (lf 5704810516) (lf 9372026984762097385646)) (node (node (lf 2214830101) (lf 125356808634426) (lf 2214830101) (lf 2214830101)) (lf 855787295844221098) (lf 1810525) (lf 17114734817)) (node (lf 810742502202318980) (lf 55530505183301) (lf 7248584772) (lf 3195205)))) (node (node (node (node (lf 565253) (lf 3178861) (lf 565253) (lf 565253)) (lf 1035923583082487942) (lf 56630151012419) (lf 60480052314150)) (node (node (lf 1187977) (lf 13422878792) (lf 1187977) (lf 1187977)) (lf 11879702695) (lf 15906611405) (lf 16175177963)) (node (node (lf 6715326495144419672198) (lf 139648178307096) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1515577) (lf 122609976631447) (lf 1859763)) (node (node (lf 4228128799) (lf 126458065109076) (lf 4228128799) (lf 4228128799)) (lf 12685058205) (lf 8265136760400524181660) (lf 3244301))) (node (node (node (lf 79790579942186610048679940) (lf 1106053) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 128104984289445) (lf 43985364631620) (lf 9076870067985174806694)) (node (node (lf 14161240211) (lf 16107233392) (lf 14161240211) (lf 14161240211)) (lf 7583703085) (lf 16040714443) (lf 62129856929839)) (node (node (lf 101715094446217) (lf 109963242962996) (lf 101715094446217) (lf 101715094446217)) (lf 8120639529) (lf 136904298930389) (lf 1121531562716496056)) (node (node (lf 8191210140627843104918) (lf 128657491050586) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105015911309471) (lf 123710025162911) (lf 3277079))) (node (node (node (lf 1286289) (lf 14362001413) (lf 1286289) (lf 1286289)) (lf 128654538801323) (lf 8560262142083443769540) (lf 136904835670185)) (node (node (lf 99516339626131) (lf 13422960712) (lf 99516339626131) (lf 99516339626131)) (lf 31339638464533) (lf 8855446076609772716176) (lf 132507192058031)) (node (node (lf 120407194837147) (lf 15033876534) (lf 120407194837147) (lf 120407194837147)) (lf 4228358203) (lf 122610379350171) (lf 69826438225983)) (node (node (lf 55528088969251) (lf 131956831289446) (lf 55528088969251) (lf 55528088969251)) (lf 34088887386144) (lf 15101321377) (lf 3309863))) (node (node (node (lf 9961593105864873607174) (lf 17046683653) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11879686309) (lf 7315497035) (lf 131407411765419)) (node (node (lf 30238650327059) (lf 16643981329) (lf 30238650327059) (lf 30238650327059)) (lf 1499191) (lf 121510599237829) (lf 62129856716849)) (node (node (lf 6241361941) (lf 136351925076026) (lf 6241361941) (lf 6241361941)) (lf 855786745484361882) (lf 123709890978005) (lf 16712081633)) (node (lf 25841275035683) (lf 97926681079912863791333380) (lf 59380406452260) (lf 3211591)))) (node (node (node (node (lf 1613957) (lf 3162479) (lf 1613957) (lf 1613957)) (lf 22542605918217) (lf 98531217785703672605851654) (lf 135805726957799)) (node (node (lf 1204243) (lf 14362402902) (lf 1204243) (lf 1204243)) (lf 12819226795) (lf 6376005711) (lf 15906726093)) (node (node (lf 18143619768341) (lf 116559507521576) (lf 18143619768341) (lf 18143619768341)) (lf 66524279136309) (lf 9076798002144061571222) (lf 17114783975)) (node (node (lf 6375596055) (lf 139652204838996) (lf 6375596055) (lf 6375596055)) (lf 4228341807) (lf 52232909938719) (lf 3162383))) (node (node (node (lf 6198790635083801870468) (lf 10201636888) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 6789194545579406164104) (lf 114912455614661) (lf 128108608659625)) (node (node (lf 46730922074131) (lf 17046757502) (lf 46730922074131) (lf 46730922074131)) (lf 132503030833321) (lf 8781650092566125297862) (lf 69826572574799)) (node (node (lf 6789122479188201341064) (lf 15033860148) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101717107974313) (lf 136904298930377) (lf 876635)) (node (node (lf 10625473221738958618640) (lf 15302656100) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 140200551833775) (lf 140202699612375) (lf 3277083))) (node (node (node (lf 1417349) (lf 1835013) (lf 1417349) (lf 1417349)) (lf 3020251173) (lf 8560262142083443769480) (lf 9150666052579047833768)) (node (node (lf 117108525703317) (lf 14630469649) (lf 117108525703317) (lf 117108525703317)) (lf 30789882642452) (lf 14698602707) (lf 140203773485263)) (node (node (lf 102815008776339) (lf 131953610063926) (lf 102815008776339) (lf 102815008776339)) (lf 105016045559963) (lf 122610245066955) (lf 17114783935)) (node (node (lf 55528894308389) (lf 136355146301546) (lf 55528894308389) (lf 55528894308389)) (lf 40686628405315) (lf 15101272225) (lf 3309867))) (node (node (node (lf 1302663) (lf 1187975) (lf 1302663) (lf 1302663)) (lf 15906218149) (lf 6241755205) (lf 1071986469458493610)) (node (node (lf 84022336846697872777953286) (lf 92369177608216) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 279253966913847318) (lf 8117540287063797563540) (lf 508967238280806448)) (node (node (lf 12684861595) (lf 119860189937736) (lf 12684861595) (lf 12684861595)) (lf 4094124061) (lf 121510733455565) (lf 3195139)) (node (lf 56628003282983) (lf 125908377247941) (lf 128108474179749) (lf 3195211))))))
set_option maxRecDepth 524288 in
private def p2094715 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9b41cd83bd0772022c4ab849b0966003404f87690ed6271c4e2832509d60fac1f986750d22015417c879303ea1df431b877b1382080c003426d943e074412888e510c21224034818106da161c4d8816d0ade19dc231825304960d5445388e310be0dc43b3876b0592166425a89c5127e022c27684eb0322030c1f9855102a21ee43be879300aa1a441c281e1056e09b21b6c7130ebe0dc21b3c371036a159a119c1650acd074650f8253049623944538861146608cc38a871913ee28b44d8873b13920db433d8685140e1a6434b89bf138a0d9c1b883bd0772022c4ab800d015a13744c981d1130215361f885ee83a3264c24d839b137e05b4342873b1392268c51c854d0ed2271c0e889c1084619ac1f585ee9473264c4df86850e8e1da40c789c703720c9427685f107aa074c16c82f3127d28c607a82fa94530fc42754a0184020be233ac9a311c6229442f89c7064a0bec17c85f101f603f40fa81cd000e18dc3bf8a39138119ae1cd88e3114a217c3b28769097e271c260832505f60be42f785f10e0603ec0e683f3056e28621b3c861114e0d9c119436d90c2229c1198a2d13621cec4e487191466239451483bd06e20d9e05b800c8467229c43083670466272439d8a09136108ce1b38a3311ca229c43082330e9a281c0ac800c8467287c1b3836d046619d4247c75b0e3508ce50f825111ca21840c0806906d6281c249848f06da094c453867b0e1e179c0068767138202bc0af87690116271c25c85c71402268c4ab8315061e07d410b82350466185422d841313010d9e50f8a33146215b44d8873b13920d9c3a3866b114e239450f8a33146215b44d8873b13920d9c2b7825110c219ec3878717001a1da43b389c707360ee44ab832505f603ac05c80bb031601a42c984ed132519ae45388e5146628c42b689b10e7627244308a29077a28fa1b3c36706e21c4c3a6866b0ecd0d9e1b3875f0e9a19bc38d4a31943e094451889b10e7627243b28a33114e218451fca2f06e128c647288a710c215ac518858700d128ee2e285c3011528ce51989c9143e0d741b2836106f2094c4728861071e28d449f8a3b147d290e06182dc947f1da451f4a418e3e179c38d4a3f938e0cbc1bc82dd017628fc387875b0cf528fe47288a710c21c6c33a800d0ece02e42cc80eb0366022c2e3850f134528ee49f88e5114e1c5433d86af14521b640c88a3b138128f618b8319061e255a51dc861114e27dc4d1871111c6229442f8769138e0cbc309861105b607d420d8419039a003404f80b3000e0c543bf895714731e0410289fa942f001c0f08a169467287c1b2825111ca229c430873b13620e4c0348a318b0a15ac516c4e30019287e4728861143e28b438a871706ea28c451989c90e7626c41c983910ad628de2c28068946728c450f8a2d0e2e0dd41bb88e5114e21841de8a29146a19fa518ca1f145a1c5c1ba837711ca229c4308a2b13920ef41dd808b08d228ca516ca1f114e218451888a711ca28b44e48a37145219f44308a34946f28b44e48a1f114e21841de8a2f06ed28d61c98a0694670e4c1c88068945b287c47288a710c21cec4d88a2d145628c61ba8a2f85a20032515c393145528b63408a070726161c1ba87190ad5287e45388611412287a513c67d0d060a042458068943f289c0bf88e510c2281c50f4a2782922394453886111c6229442f8a0f013e059405782d1016e0564054815f13620dbc39d839b145a27241dc83bb140e255c0458a270cfa126c23484b3096a118c38785e50bce14943a689bf1382268c2b785970ed2271c19282f905f61544101820501fa03d42858077121a1e843c0877f000e0f7c1f283e1130214ec2814a2d835a23944538861054e022c36f84b71392289c39d89b102ba281a50fca2711ca229c430837906be05fc1b18391071e01a449f8469143e057c0064a1f93621cec4e488e5114e022c0b486e1016e19f42f289bf0ed61da44e289c7065e0b6c16e81df03c2287c4924a2b91ca218439d89b1072211ac0344a2791ca229c430867f001a05940af89b10e7628a44e44a1f90c223944d8873f1386281c39d89c9114e05a40578a1f144e19fc514c6e10dbe022a513c0bb08ea239445388e310be1224234848701161b8433e82a90e1e0aac282831507a60f6c4c98957074e05bc0648055037e1e54512c82f0f85287e05d847511ca229c47188a510be07d450f848908d2121c0458285041e08344e089570c260be428286bb074e264c03b80cb14471e84510c0550f021e5250fc6810cfe179c357861313812876358861294371dec0034a19800e285e02a877b142b20ac3c94a1180ee131c508879e942705945074a1190562002507c8a710c20032506c4090a19282e2458470941305940064a078d421a7c0344a0588da170c2b24a03884a146a500c49b0cf6229c430800d0bce270433f824b0bca1c5c2cc85c70b86268c4d881d1937e027c47188a510be0c94287850d01ea03f420c890d0e8625b40e889ff840608144fec00700ee1dfc41787a083a3027c47188a510be0be4309829300ee1e843c0877f000e07440e981d9127e0e3c06982f293f71e8403b49f9868a05124fbc4e1001927d6086852093e7084431949f193d627b419281eb13df0cdc48d49ed862e0bb44f5c325065e24ca4f4c01b015205f40b3807900d1) (ReplayFast.packedGroup 6 0x734288843108661c0c37d812902560984146816f0412015450a87d08f2b0f840e9809d0136025c121824903ea1e541f888d70a8214bc22d88c311ba10243f7c0f50a211e86133826107b51e5646d83170a72149c46188dd0f0f03d417e478191e22a9c47a86870d62086c0e9887b1072026c04b808d0bde184c30886fb0dfa07d40e683dd08f210c424e8261047e1e5418b88cb03c60d2419f87c90f961f3c46188cf0efa1e043c38ab10ef61e3c3f8800700760fd405f81288f2b086c43d88390136025c04686130c221bec37e81f507ba11e4218849d047e0c5c3d087810efe1e543f7800700aa0fd406082dd02f213b23d0c28910f602343d087d30fee01dc103841d15730e9c07e82fa954f2a9c4784ab7818a0b7255ac0c909dd2ace1bd83d4956321ec41c808d01da03c44ff4aaf865e2ab61bd82da95571ce44784aa991ea2a9e3b58a9a954b235c551c6870a992a861088314953f1e4c02a4a9d83be284a54dc73911f92a661238211119d2a5e06484ec94371df450d4a9588261432549c0c905b9295e26f8a569523121c2034a8f89b6159a546c0b1022d2a2e10882469513124c2004a878926101a542c5e30c0d2a0e26f856d0aca1494057858702cd28de2c38a369503108c3164a4f8a5a293a53fc1f505f129f62f3862c94f707d41884a49857208aa42fca4510c517d62fa88770eda217a2fac01500261cf439d87391096216c4358a49002e00541c78a5110a616043a686850d3217d44314a3b9476210a512ca25101529d61cb839514e929e6209861094ef179438d4a758d4a01a2408c82b10211ea640a878b80ee1e2c3d44a7382ca15b2530c4df14c129c60b2837694df0ff430146a78d4a1a9a536c6b90c2129ae528885294d31ae43094a67842218ba532c4250c59298e151808a94c316ac28f46a78d4e01a252fc3f909f91ee641587b894bb06d41e547bb905e1eea52dc38f06e12966175860894af16f4236856c94ab16ac2b34a538d5601a2526c7211499294600b801309dd293e26c8520949b136429385b50a3d292e2e0852494930b7c4214a47858e0cfc1884a45802e00542f94a3f8b7e149251ec4110c211f5641387d49477005400982de943f109450f4a3987fa1182519c41b0a1a12a430847f9904e1fe2517c59b08361432516c4090c21287e26c85290a41284e1f885f29413181c302849508010dae25d836a93ef13bc2f988a781761c760e982f286d70a9c04541d1891609d40344187830e270c39f89b11426061c4e1871d03a21cfc4d888a710c20daa38ec18713861cfc4d88a13030e270c453873f13622184516818713861ce44e488610e7e26c40e888a70ed216fc4d189c70b3215ac38e874d06f20e3c49f832f05ba02ec28780eb145e02e4006471d830e270c39c89c90e7e26c42e18a0a8ceb0804309436d8e320d8c2b3436b945a159a0e8c1d105a2283a136c3e109d507460c389c30e7e26c42c288e510c2161c0348391114e0744504837083a307440c389c30e7e26c42c288e510c2161c03483910e72272445383bb147609b4509837486cf03f407d89fe84db0dac516856c83a3061c4e1873f1362161447288610b0e01a41c88581132615bc39c89c9114e15642ae837107360ee44ab800d0ed2271c19282fb01d602e40e5c0bb09d9061e47288a710c2287c128825303a20d9c4e4818701160ef41b6871303961224034839302aa0dc20e5c36713920db439189570396287c0e886750e3a271c4c989a304da26fc33c867104a22394430874d06f20e4c1c78069127e0c9424389f69457074c16d436d86ce272447288a7143e094c0c3808b077a072c4c981d10cea268c13689bf0cee19e43388767147606cc1b6874d06f20d841c7846f127e121c51e89f785b627c60e9860886db0d9c4e488e5114e287c129818701160ef40e886770ece16640e586751346143c0d981a9035e264c13689bf0cf219c412888610ade1d2c27584ed06e20f8405d82cd05921824301895703de03d411c823b027e24320c3c1cb13260d9c4e48a1f03a219d44d1826d137e19dc33c867104a22394453886108d212cc034800d07260564168874d06da0dc438d856f030e062c3b4839b077202cc4e3895713e213ac1f086090c060bec17c80f503ea243431b89c10402249411c823b027d19d633b867904a6239445388610e4227dc335808b096612d4292800d01621c6a335c721077a17243b341cb83a2287c12888e510c2072c244859500d1072e1b389c9143e074433c867104a6094447288a710c21d341b0836506ba0e4c006806909ba11a4243871b011614143ae80a701aa072c0db436783a2287c129825111ca229c430873b145626c4236846b145a0034045806902ca0b442c3836684db287c0e8825304a22394453886104da0de41b0836507260e3c0068069127e11a4045866b0e221c744e3832f05ba02ec06480b902062432335c8e5114e287c12981d104a22184136839300d211a4045819108ea003404f838f127e0d741b083790cee238c452885f0ece16640d98a3d0a1e143416e82db019603240ec81e100aa1e4c3ca877d0f021dec3cf87b10f86001c07f81bf082a0f541d2807684db287c0e8867104da1d32231c0bb05bd09b62848a1f03a219dc33c825304a22394453886111c6229442f856f091201a40b6818106da)) (q (ReplayFast.packedGroup 6 0xc42164429806210a2215c0310855101600f8404808700ac02144d7813a135a269c09d09a5134604e84d081cb006c07240e78036039a074c01b01d10b0e04d82c2858b026c16241c5813207120e4c099039100fe015803e808300ac020436b80620daa08bc02d022d04660168118842b00bc10a411b805a046a200c01f08010b0604d82c0838f02640e34219805e086210bc02f042d101e00f84068807007c20141f3803a07ca0f8c01d03e107be00e81ee972f121c2384a91803e2a4239bc6510e6d09be13782c0972b0b341e34b9388da15925c8c4270c6d2e3e236867a971b11b42f386db0cf52e2e212852f08ad2e262cc85e0970f00f40a34a658e4a29925c2c7250e352e0e1fd860a970306bc1b84b7f84a20dba3cfc79f00ed2df613a825696f70a4c14882f88f370154409879a96f31674286477f8efe001a145c28b05120be25bbc25306dd2dd605d82dc96e71a1c4cc4b71807a04fa5b7c27106dd2db6357876696d70a741bb4b698e7226625b3c27103e52d96388851c96c70b241b74b6187c217ca515c37914552d762df87669137226c5ae4b5f89be1c6a5aec85500192d6e1fd8602944f0ddc1b7817f144d2d663428702816f02dc34647f590561fd25abc21d0be10f1e108830c878b019403186ac86270f1c04283c486170c4c389830a94cf1c9c5334b55876e0daa5a9c5950b2601a25a8c58f0b2201a25a7c49d0a192d36032806707312d2e0da83c896930bc4176818901cd2826504801f0c0d2d1e1ce82f894c700bc5314b458036007c2814b439176022a3cfc82b0f3d29d64328a7512812d0600d801f0a09207e415881e967f076c59ec38505b52cee03b80ff0f4a208c3db4b3987720c5259bc3f1086d2cd60fa861496670ae43814afd813a025c204841315f92cc62bd85968cf319e42b64b2f85720f62596c0af0ef92cae33c837696531ae435988ed0bce23c2593c3a911f92c9605a81669647178c590c2c70e352c7e166871a963b1abc33e4b1b8b2e2c062bd88e48b2f015c02d88e11632165c3b68b009633162c4724b1783be0b7a43fc09d012e21fc03e842d08bd0b4e169871a962b05044614a39813a025c51c4b138e5e1c6a588c43504552c3e390851a961b136428d4b0b8bc607ac31f860695f32be44784b098c7e180a583c2fb06ce0be23d1c7a300ed2c1607a8b0388261442580c73b11f91e4e19d8793118d2bfe0b2877c95fb116446b4afb87c217ba57cc21f15ef1a1c2f84af582ca2b62579c7210a3d2bc60e985f095df0b241b84aed8d621842575c35105e1293e0868a4e95d30f842814ae783be17c2572c73d11a528b6516845895c71a142f74ae181920b7a56fc1df05b52b762f3867a95b7080c3094ad990fe20f40064ad7828a230a56ac5d111c92b3e0ef85f2958f0ae41144ac18eda165a55ec0f50a1d2a6615c86fc947f138c0b34a1587e213ba4fbc3790e991e5653c88ec8f27026c04b831706522a623c0c781043e17c23c0c8f10d0e2aa23bec4710ad91dee3908a3e8d1b17a438d464788e215aa10fc8f10c8e231c3c0821e87cb08741e9421f8c8e231c3ca81df1196074c478821f11860384567421f8c8e231c0ef88cb03a623c45678a150c8e231c10f83170f2a075c0ee88f110f620e404680bb157a03bc4fb812d037a239429a88d707ca001c3bd877d0f2601543468abf87de17ba1f2c3e5081610e24fbc647118e27dc3ca4abd862e04a44fbc03511ae14fe29a88e4843f1e5429f88f9142a142432388c703be232c0e989f711860cec56a82ed05ea0b1c05d88cf01ea0bf410f8128954f03d455249f78132025c03c887f01c20bc409f82cb058e046a3cac53f11f2191c46381df1196074c4788057107a236c563879511ca27dc55382f105da0fc405d837911ae13b42a088c301ce0cec04f8ac093ef23c432388c703ba075c0ef88cb11b62b1c3ca81d310f620e4046807d00b6015c41e8abf11862af42b78ad505e627dc07383eb013e02b4054800708e21dec3be879300aa15cc2b588e0957b2b1c27584ed07d62af256ac8f10c8e231c3c0c1df0f02232a560c1d703ba21ec41c808d07d613a4003877b0efa1e4c02a81bd15812afe09d8abe95a715bc3a64a15942a2372568c6870eea23d2567c79505e52b36342874c95971d2c1794ac990fe20f45644ac3817613ba552c39d05f528564788a1511b62b0c47288f50a5e2a92564c2cb00192b1e3468ac587e617ba561c77511c92b061ed822302592aee02b883d05da0bd416580e68a7f14fc47885ef0d0e2aea553c79509de02ec178453f954e235c29f88e4957f1e041794abd90f620e404680bf018e286255dc77111e92a9e1f888db0a6e23923c0c38f0f011e5616487818e82234a323c1d30136025c3c088ed0f2a23e4323873504911e563ca88f11552288e34385ee8f2b1e0447681d310f620e404d8097011a17b455388f50f2a233c1088243047e192418b833f068a235c46588c30a9a0fbc1f281d903c2236c50a88dd14462ac402a87930efa1dec00380bd0a2210ce2198128956306f40628126944721ec41c808d01de001c3bd877d0f260154062838705b9285629388e48f2b1e54472477f905e1dfa3fbca2300ed1fc618b82fc8f2b17b4476821b0f2a192446b854d07de236c29c85271186237419480f505fa03d443d8839011a) (ReplayFast.packedGroup 6 0x1d0c4b64c99830e25b264bc8e50016283a50bc1d9142d325639085c70dc61d9a649c1ab022d324625281a113f5323e17d828f05f932362058510991702f416e4c898ca600f422e4adf86622b7a643c6cd0c5d321600d801f0a0d320e1f084fc99030254047843d11a931fe05380e484bf073c12f824c98fb03240944c578186315a63dc2b107a531e61968a9298ef136c2bb85008f531ea42d34c7586f20b6a639c1df15ed1f1e0f281bf0f8e1f3a638c801098d31be01180271152077c1134c6d812a024c3804a538d52294a635cbeb03be239a634c3ed086d319e2f28699003a007c3044c658036007c42a858b0a0d318e2c58c6189b2140262fc029004a144262ec4c700aa202262dc3f30d1e2f5a60ec5e31839280e2978a02851b0a34148822898b31cf44a54c5781fe143a62ac1fb0c25314e243840298a31cf44e44c4f8f221e5a626c98d152a276a625c1490ad931263258400988f11ac622c6810cf60a8412a4c4396ea30da620c40b0a1930fe3a089e0987b0ff461dc4d90a5213f261cc52d0a0130de26d85810a01308e61181be986b121c2b54c338c0a18243278400986319ec617c7470ac92f0e1bd8bc2984b30942b24c2d89c60b3c38d4a4f8e52293a615c6390bc61a8c3024c29898a1a2437d4c2786f22b32612c1af0ad5308e3cc87c49843084c31b4c1f82fa02a40724c1d8c7a299260dc6990e9930660ea82de956f1a64304438387062ada60bc3ed08793056465800b105d304e5e68612982313642814c0f821a1ca41874c0d833a065c0954c0b8142143a604c3fd09f9301e253850c97f71e7c5fd89fa980b0fcc3fb4c03928e1ae44a14c01928a1acc4a34bff818e04b25fec3f108712fee54f83e70efd2fe62f2860497ef032c0618a9f0f2e286c5fac79103f600e41134bf3873a258a5f8c2cf106d2fbe29984250a412fb62138bdc97d7023c049822a97d30a34148822497cf030c27643e787ce13aa5e7c729179d2f961f885f697c7219434c86a310da1acc4384be187062f7e06582dc97bb002c0174bdb8bca1a743044bd9806a10f25ebc1df0bed2f5625a8b96976f15c45db41db8662076a5e9c69300aa20724fac72913e92f4647588ad0fed2f3e086851e979b07fc0fd89fc97970dec16e4bc985720f4a1c0c10d061d076e1c081db05b5082e1158229039a082a5e3c4ef05be0f840e98a84978b0c8417c4bc385720cac1e94bc1897610a25dfc717061d053e0a78a18977b1ebc3cb48e189062a7a1fbc8e100162062003c3f7000e1fca5ddc74313792ee63da87a2976f0fcc2754bb5866e0cbc48c4bb397660c9c19889329767246418f891a912f0dec44b4bb18e7a1cec4b54baf849e19fa5d6cbad12360cec4814bad86520c9c47f4bab80fe020c2e54ba9806200b429044d5895e13525d3c4b908592e960d78166974717bc4144ba1897a1bbc04285cc973f007400d82f0973b020c03f85cc97371c1c384867a96cf06cc08c4043812e010a56ac90b01ea255245fc2cb09ba1c6a457cad50afe22ba45dc113061d22de0328166916700c40178636915f15542c1888f00d122ae17882ef114709f40f8489f880613f244bc32b15bd224e1ce832107a5223e33d82750d05222e13881ee910f0e741908a00801b21c4006488390b2222a43ec849110d217643a8882906f21e443e483390da20ca418c851106120be422882e905b20fc416482b90d220aa414c8651051209e420882690472134411481990ba2062045c83d0115204e41d8812805700640154021906a00823f6c00f0fd90a5600e8b6684df0a5413740438032010a01fc019007d010600c80408073023c01c4037811e00da01dc08f007500e60118038806f008c01b403b804600ea045c8370115002e005808a801b22dc006488b913e0032443c88f0019220e45d800c90fb22fc006483391660032418c897001920be445800c905b220c006482b915e0032414c8ab0019209e443800c9047224c006481991460032409c87d00190206040800c80ff01fc006403180620032017c02f001900ae015800c8043008400647ed90660032041c083001900b6016800c80ab1fb402a40078fda001a3f5c7ed0fd51f663f687d880ef204c03b47fb90261fea3e3c8130f8d1e6641187988f13208c3c4478590461e12403c823100d1e0e41387828f9b209c3e647b5904e1ed23d7c8270f5d1e4641387908e8b20bc3a2480b905e20623ffc82f10151f6e41787fe8f9720bc3e547ad905e1eb23d2c82b0f491f4641587da8f6320ac3e847a790561ec23a2c82d0e891e9641487448f3b20c43a240778f4e01da3ccc7a500ed01563ce80548f2f1e5c02a47898f320152003c789000d1e163c280068f071e0c0034367804a0d9a4ffc02713fd02de05a80b6965b138c5964aff89c62bfa53ac6a314e92ac61968ab097331ac453c4b5580622d525cac72717290f1e39383c694b70b2452d4b238e4e2c8a080c02502010aee04982ba837f02440df40cf8026033a0f1c01503c5079600a81e481ff009407f4209804e0822103c027040d082e013820a883b00a420e441f8052107a1fbc01707ed0fd600b83f4898f02542634039802200e201bc011006d132604a84c88077004401d40cd80260332137c09b04dd2a2600f8a88950f007c5434a8d805a2a3250fc725143d135604e84d4885b))) (q (q (ReplayFast.packedGroup 6 0x147c28e8725081229b44154d1f853a19f268ec2a70795344612983bb06ed0a2e3b9828a99fb095c1ba4c1786322ae2145c28b19e12f7e1c38bde8edf1dbc4384be38b46103c286428b85aa212418c83a91a3e215400482fb01d6006c648883f00320a2c2ef813f069a086c2ec80fd0a8221443ba800d0f6e2f8c1588cfd19892f8e683883b106a003c4fd879f0f1a1f0401b81bf07aa0e145108d09182d0a2e68f8855001221242848c91107e0c6441d8835003600640078d1109ca1db443c83a905f6341c07580fd028206e41ea83d906f20e14145857b0eea1d3400686850f6e27ec5108d090df62b145f14d1185aa324441f85091a3a0d3410d8d1f10aa21242848c91107e0c6441d88350036006400780091a220504075811b1a42323c17e850f0a2206441bc84a505ba0b6c3d180c3039a1f5465782089a23212400481b9156634444114ab386320e745594d118372212418c8d2306f234441ea4d23992220fc0e081b91a3e215442483190b4201740048d2307aa0bec68383d9070a03f4145876d10f234941b8836f02d215ec2eb85650e9a19c46734d2590f2348c2d0883b106a0174007806100120f2c044829f06ea05a42bd87750bae15943a6800d08e21a143db8c1b13f621945628a209a4734444244d219092142418c85a1001203ac08d81ab05f606c41ce83711045347e648883f09ce319268ec01b003200240a18147034a046a27fc01f0036149c26c84fe9a230ea46784cbd8b562984292852f08122ff44284c918012212418c88611a3a15bc6488387070a0de441d88350036003c3a6876d10f20ea417d82f901ea03b44418c6110aa032416f81cd1a2213bc23f8cbc992320ec41a801b001e0024549889b190a318429a885910a203d464582db05f6323c17e8511191a2af40e6877f1921347668d8a9710a9346e4308009003e006c68d881909b615dc2824d1b99de346639d88789a2f1dac43c4d158a562d12689c2150c6d3446432869919cd343e14e825687630ec407882fa9a1b0fbc23d843699ff007c00e864d0c1533ee00f801b19ef160467ac4db0a091f9e3c487e698cb002444d853918c933b631f8a84968b13645a245378012226c29b8c6499d71fe420f4cd988361842665c0fd0a1d32ee5cf88448b4316844304cb981d6043466c4cb5866603245e545a18012168443e82cd109a1db46614a438ade13b23dbc6bf0b461d622d0ccf719f6218467a88550f6e341c2d0417187b205c41e947b7801233940068cf719d633ec4308cf510aa0be40fa8717003e006400e87b70df61c0c15582b91082090c52188650c1218fc34c882b0d6221b2521cac50f6f0024672800d0e2e007c00e86850d1e32ea2d0c00919ca003467b8ceb19fe32e467d82fb10c233b465a883b106a003c3c48a9f0f6e20343cf8cf119722184686800919ee33ec17d8ced19ea215452187590e7a168c2d08823020215d41648cca9a1b0024672800d0d7e33c267fc2b116f61c02675c00919ee218467a885519f60be4672800d0e2e007c00e8ceb0562331467f83d30d0a21441bc86090e9a21942b78a2899d732e40048cf719f60bec4308ced19ea215465a80eb19ca00343898719107620d40078d0d1106147c675852f105a214426284c313f628840de80c707aa04b40bc843509e5343665c8cf719f60bec4308ced19ea215465a883b106a003c6838d09153e1e7c685c49f169d342623c847b09d5341e68183d51a0b05cc0b784ec9a0705e40ba84ec99d71c4c38c8cea99db03ac3898719001203f40788cec9a0314cc28f4cff83ea017c00c801d050a07f410282c1108221a4324824299fb309c1e94cb599f6002467b8ce5001a0adc65a83d299f70ea46778878997333bc43c85990012333c67b8ce50e26006c00c83a90ef21cec17d85d70ba620640758cb9028e29844168abd10b133e61b0825499ef0024667832510b933be3b68860996b00241be8385196933161588b7b0df9290e4308009148620b4677887d058e20bc05e8cc5059a2f2c4264a43998a0024677887d058e20bc166884d0e32007c00d837b19ee140c5214cf7801233bc43e82c7105e0b34426837b198a14e4521ca4310a933be677886099eb1c64679c01f0036162c2824cef99de33c63b6887899df218466283a905f61c4c38c801b0032002407580fb01da220c41f85310a3e175c0a04ced910620fc675c5310a3d33a6510819f13f5339e39c886c99cb1dd44304b3d83c22cf2662c009199e217419783251989338e129867c997303ac17b8ccf003600640a08cb9069d33861d482f899bf13a416f4cdd884a21a266dc1b9027d3366287885899af017c00c801d048a092414b82c099ab0b741bc8ae30e99334e15c822499a3080411247778eee21c2449c2b91125333e3b98860999b167443c4ccb952e20ba664c6970cf5331e39d8818998b21f4163884499871cf443c4cc197ce07840ec80cb197f0fcc65ec3eb143132ee304886499730b2439e884c996f12d42b54cb5908a0b2441141a98352071a630c52718c11a760f085f08d371a7434d8068996703841774cb186f20bca657c419083627f2656c395072e01a21e7c3cf024d32ae13a83749953077c4984ca786e209cc1bb4ca5834617825becaef06ea0a7c5be4ca383d61812650c2b90e01327e64185ee993b0ee41b74c9b830e) (ReplayFast.packedGroup 6 0x6cc65c808b0b8e2d9a183c0090de2319c41580ed00be006c00c801d0736212411f81f5060e29a443c83b9109a0dec54983d5107e06e45b84c6781da168402f8019003a2afa5fdc0eb024d2f963b68ccc8bb71cec67842d78772208a0d2c009062e0b5c44d81a510ba2e7c29ec32f105d069618b8009173e20bc0d2832d1059069602e801b003214f40a38143190a06942ed81c6956f03b42d0830f01d60434581885885af002418b8b9f105e0b5c195882685af2adc43a831705ae1dc466b4b9f8b422e7a16bc28b10ca002418b85a10cae21441f88a13173e20bc16b84ee956f0c5c2d0801b003a2ada575c0ed0b420c2c18781f50e4629a443c43d781da006c00c839b060e336c1eb43e581da1c9c2d083110c6e03ac204842707c92afe10883c7109208fa55bc32f150b0bc44224a118aca12f433d486d8dbe170c3b3484985320b0241ec3b90ecd1be61df83c101150a2e1458ccf10e914de1518216899314dc43043e58a222162145c3e510d2007400f8a85001218e42f186090516209c37c80090d0a003415c86fd10c21acc67843e580120a2c41388490e5a03b42d0801f0036006400e860d107a003415c84c90d0a1824305870f0bca197c436842f0d621a2438086110c26130424e840903ea07fc22c8a1106f20bcc41783e5061a0c540998352942320ec41a83db07a6065c50844c980120a2c413883d001a0ae463384c8907b20f468b4a75842e0c52470c0ed0b420c3418a810d06a50f96076839b0e7221e41dc884d06f60f9455748498b420c5c1988cba907b002439c86f998ce20ca264c86d0d621bf2145c009099220bc197828a899303b42d0801b003a0cfc178428b80121be441585a100360074264837905e620bc1c2837b18ce21b4145800d0d62184c0fa800910da208c2f588e11092073416f80ed0b42002439c873f1079212610d80ed05ee2124530c7d3040d238643680ed0b42017c14282570e72327443c484983ea0024411821b01da16843e581e50e721cfc16f883d90f2206439183b919f60c3442a8345019220b239ac28f0e691f8e0e682da8e6b0a241e944c98516319c264886c8df3007c00e8cec8993002400680ed0b421d0439c873f104621e440c83b91a621c8c67d882f10aa2a4c41f8345061e335c5ca810d0ca620ac42c8b9910a10d2e2f28ab685171a8c67f40ed8b4220f400d801d0516211437c887101da2194179834b108229d467f434b80120d2c4158d3310922984500434b81da219437c8871003e007431c8a8481db002437c88711a662124530828b108a006400e8cb107a60aac264883117ca216407686550fc609240fa83491a5d03b65308d3300120d2c65883d5099220c45f2885901da0f4c55f8265104e1cd4156885515d6238441f854110c12386699884914c220ec41a800f01ea06ec55e82ff0a2212940fc879f11c22fea5f2c34b16af14bc43040ed9a662124004834b14c20bec07680fb107e14cc4414aeb94c234cc6834abf801213244188a611a6632c41e982ab0df221c469b81f50fc62d5c41347358e6a0d2c14588450b42006c00e853b15d51f8e00c801d0caa090a264c4c917ca2afc3f14be5996213245308d3307a609842f847e394c234cc65883d3099234dc14483d50df220ec0078d3902e628843f18d350576215410e8be489932984699884905f220ec69d8483001e29846998cb107a609941ea81731442200c3f186f9051234d415d885504420fc421e8439093a132269dca611a6621240048cb107a609941ea828b108a168400d801d1a6e34e41f7847d087a088442082f1069220b409182fa9a7300246588d3714c234cc1ea83d3145234d444d4d379092298469982f89a6b20ec0078d3514421f8c2d0801b003a0a2c42282f10df21cd41a582890576086c1a8853910c134d61a581bd10c214e441f4cb185162c2e42285a10036007465846f990c2002469988490696298414588450b42007c00d801d05e20bcc1bc82fb07a60f5415c8841069220b407a81231106149c297885510a234d44348b0b10ca0fc42a686f9087934d61a58a6100122184424828b108a34cc17d85a10036007417882f306f20f4c15c8841069220b407a88830a4e21541ea811f0a5e214407681bd056e0be4101883b106a003c27684ef08fe0f8c50c4d33801221241458845073a34c4411473586960a2c42285a10036007439a82f09a63168400d801d168934be41680f505fd0d2e14588451092168400d8009003a0d2c1ce8823168b0e3c179434b8696298614588450b420c5c5cf4777907620d400786150c26129c4fd8a210a3b0fcc2f78447890613aa1a5c44710ea0d2c43044478e5a212417d82f903ea03ac14588450b42006c00c8009003a0bc4179837907aa0f4c0dc82ab028220b41a880f5023e090c4418861168a21541c78a43109a111c26f851c888f0024223851d8e862062223c01f003a16ac530851d0bc21c3c39287750e92111c304865886970a2c42285a10036002400e82f105e60d2c1bc882707a60ae43bb4d2d870a0b6c695c26107a534a606180a49a4f33ec40c4d2586f20dc2608c52d1821348e3b588709a43094c1bb4c918a5a2d12145c86100120a2c441876d10f232442d58cc6992321243b688790752324441f80090516220c29883190eea003417d80eb1a42137c6634d218012)) (q (ReplayFast.packedGroup 6 0x219200cc00901da017c00c833f105e0d14416801b10aa003e1458865034a032400f8bdf09da13bc14588651076003c1f98789101a21842ed8574803f0e140f082e28037006c430401d8856149200dc0090b1613fc64288590a6a21446938be51529006600c84c9001203b402f8019068e20b41a186f88033031c18188590c1a0024430801d105a006c2868a950812006200ec86103f6319200dc8610012031c18188590c1a017c2d0801b003a04741a982f306f208840dd81bd05ae102420980199062006429a8855003e139216bc0c7051621940048827060621645198711034a03b42d0883b106a003c30a851103ea07fc07580ef13f60c545e6839b07a60acc10e8a2107d217ca110c0c70b42006c00e805f023a0d4c17983790e220c0c42c81a501da0f541cd82210c2a14440fa80eb0629088600481a50b42006c00e805f023a0d4c179837907aa06841ed8861104e0c0c42c8a330c1a1024209850b106204ac00c82210a6a184c2328854818f218400482d71032031c679889a818f0a2c4328009104e031c0ef88451a622382063c28b10ca002441385f307d60fcc50981fb105a0c0c42c81a5107620d40078a3306120f5c3098477018e2fa427689fb0ae628821ebc30310b20c240048827146620ec41a800f03fe2f343cf80ef10022a7428884c710f2183c6508d22861303cc18440c7818e089c112812107be0c262cf850e83f70a2c4328009104e017c0d281fb01d90b5e14588650012209c02f81a501da0f9442a801f03f70d044178ae703be0c2200fc30310b20a2c432854b0012209c0d2882d003e07ec30982d7099e0f5c0eb822505721dd443842d7851621940d28009104e152c41681fb08ee0c0c42c86130d5e007c519850f05ae11940de8777099f1b2435e876f10f111de15981dd044911961818859051621940048827034a20ec41a800f024e04ac06380bf07be0f64112829303ae32ba1efc28b10ca20ec41a800f05660ab41118c050be50b5e2cc80ed001206ec2d281a110f20f54391876714ea0b5a0fdc01f060621640048827146606940ff81fb07ae143c1ef81bb034204ac11083d887bf07fc0fd83d70516219441d8835001e27ec65787ff017e13b4277812707e606f42ba43d7907620d400783d6803f0c0c42c828b10ca00244138a33107620d400785110c2a184407980ef03fe2f344fd83eb07be1f6c2f784770cce119200cc28b003e006426746f9904e069437c882e87cb15dc5a04303860603b4004882700be0694698882f07ca21d41a38d15108220b21f2c28b10ca002441383031a6220bc0ef805f034a1cb4573835319222154184c5f3061212041f2484190aa1be6064828b162e2192181c84d0e7a21e4004805f01da209c37c8a7b108a0d04416828b10ca210442a84df0e5201742df830310c214bc4288035197a04540b385d90acd29ee426828b112e2192181c4df01da1ca42df8b0f0a3e10241818b6d0c2129d61bd8b0a8df3002440c86f911c1133e22c845d099e196a420c5a1003e006c00e884091c31d0c426484189b22b2c28246f98012206407686f90772346237cc00900ba183437c81691a6220bc004882700be0694145886501da168416a81df10820d1c68a882d10aa032469282e2908303b4394860d0b4223845b582168df303b439485a1010a045453a44af822a0c521ebc0f301de32ba183c217054a347a02fc5a10036002400e830719ca003466b882715d6017c42883d71509017e004830719ca003466b882715d603b42d0884110f229f442c805f0812144453d80eb10d20c3c21186f880bf002400682b90516219400f801900c2116c22e84c10e06328434286870d5e20cc02f85dd09a5017e076805f011212bc25587670cfe0ee412a4a7d803e006453e8b5708b929f607685a10012102421084250df220ac59a830c908300241838ce5001a335c4138aeb14fa10244208a6d19ba220a53ec2b90516219400f80190012116c260870319421a1c35786b9106629f4434484180120c1c672800d19ae209c57580ed0b421024536851110d203ac211830f156e2102575c0ed003e006400487230e521c9c43c885910561ae453684131942102441884c108b521064268009173e20bc1bd8307199e21741458865034a006400e839b15be210412482ab07a51be637c80ec956f03b41db83b501150f5e18380091a362154145886501da006400e83f1061221041228211049220ac1558a1309de032416c883f07ae2ada53dc0ed0b42144430a80eb14f52a762ce850e860f00742d0801b150a0694004828b10ca346c42a8835001e0c1c4388a9d10821954321885110560fc42f78a1304d2076427780c30192032c575847d09060f9c21e8a1b0f1a00da575c83b106a003c5108a9f0f1e286c01b840d08712a7614588650012077c18488310c8220ac2f983f307cb0fac145886503be20ec41a800f05be2cfc0648bf686130a2c54e8864860f06940048ccf0516219407685a10de20c1c413865b03be0ae463988970e4e0894419882303ea179c18683b7076a022c36d83e4860f1bc40d28009199e346c42a828b01da168402f801f00320074633882b0cb20c1c5758309061a08fc391872905560b0443c8089010a1ae421681190e022184260854108b10c26076800903ea0834184861314d21abc43c87670b32) (ReplayFast.packedGroup 6 0x32458a45978c06016c2008ad909ba036c2808c370b2d1e4e04c80970f252c060a38145014e046a31ac70f0c692bf603d807900fa143c54e8acb16020fda575c7270e3528e658d8acb0a1e21fc51c8afd15d52b5e18b833b15ad2bf607588ed0c92231c58d8acb11d2027404c809715fa230c0a08b0b07c2283422c4b0b817601ec03c807d09de236c0708acf18292bf64768b1b159623a404e809700b603d44678a0d08b2101c393873911e2179c32488c707c22b642f981df117e232a575cb1b1596027404b8a0d08bd2b2e04e80990b3217844724a3990fe23b404e80970c7a28e422f846111b610241f0809d013214342cc88e50bc229ee2b784ea8f270c5c0a28793118521fe43d809d012e023441c8ab714f62a5446b887f11b6143c28684090832106c57e845f07c2194c32584ef118e23d460586b90eb20674609487f8c1a142443f864b07fa23d457e8a6c956f239403c807b00fa16741fb80990b3202742bd85e094f723a453d88e49527016402d874d151e27a41c78c1e950b1cec1fb4a7d81c2140253dc72d013a026404b8b1b0eea178447a85990d7229a453687590812104c57e83a911ae0f8422f85f3039a18342f5887b013a02640468b1b0eea178447a865b0b321ae45348a6d04361d64111841b075601dc3eb820694eb0e3c5b14a53862214dc1874a3785e20bb40c48a36871b0e2c1c68068946f0a0403448258f16209251ac2d110f90636389837106ee06341398068944f138c2e081610acd2866271887c892f125c0c68068942f0b246594a0b841e18ba503c8cf001621f2470c017002a17da459c4db196e2a3a457c0b316cd21e6461800b105921d618c82f881cb062407248719232250c4998887126921a650089a690cb0bc405686a690c30adc3fb485989ba2b62004c009195921560048a528d37002434d485180122fb2426c00917b902060048080908b00245ce4841801222ba03fc00900fd00b6004802c81070024041402f801200ba018c009006120fe00488b2907700245d4483580122d4a3edc00916a11be60048a268d4f00245a444e580121a9a267c009146d074600481d080d3002403444918012281a232c0091469108e66084ec85cb002427288290062133c21182e50d0a00ac57d845b09221be2211c009005e00c43898717099e18cc415883108ca217421187710ed2220c00688370b43104c53644cf899e1cc42d04777892a100a3b7c4030a09168642e8465899e139441485a108c91c2e0068a231065133e1728719099e13f427283e115c620a237cc00909ca20a417280830e16134c3b985d508ca2172333cb991055139627286670012020c17286990d5211c456c8a53099e1c4c38c807f175214040be856b17561db42e7466789ca16862e98a0e89cb002426782e50d52020c34c847110661c642b285a088cb00242f58719099e0b9456c84e50cce281c34f84030a0a13f4004802d0e261c6401885250e5a133c06f817d0a8e159c3b684648ccf002438c808310661cfc40c8a0b0ac9176e29d80e489cb1c6426782e50d0a327c29a8a0e899f1d1c172c2e50b16283a211c0090e261c6427242e5899e2064172876908450b96004885d0e9a1c641728505010214ac38b8083099e153c34088330b431cfc40c454f890e11ba295c27319f113fe13c82c0899f00243a6807f099e283c3b985d310ba31dc172c37901760b94417832f05b913962958ba8899f1c642b3836d099305fc0b34465998e20da211c73b106d0f961388254868713b444d42d7863e0b6a0fdc34300121a5c006802f006220dc0fd887d05ae1abc35c882b07bf179c393863685af0b5c41b41fb801220dc56c8a0700fe020417b83cb0e7a07ec41143d78bce1c7c31b43478592208c1a1873d106d0d0e3b68a0e8607179c180c7250c6d0b5e0048ad90e7a208c164838f05161a643508a0705ae1d6439d8599103205741ba8671146e15a216bc009071e0b24017802d07360ea452d887d02fa0c2c179833f03e10a2e39c8832844716941d6875883f7296c39d815d103107761f983eb142d05ce2f386cd0c6103b628884a50a1d022e079850f0332049a030c5f103ba075c0308703044604b4094817301de2862030c06102e6049c09680ef04461e0c37e88050441018602a879710121e0c26380ef093a144202fc1dd03ae286202ec3331525006e19980c9003213bc1f583f315260b7c68181e10f121e5c40687830aea03bc2a780a48033076416f400f81ea049a004ccef10f2339c004828b10ca03b402f800f107e0d044178345104e077c1a3885d155e208c00c88690e4e179c00d8301156e1b6c31b862f084612cc664866080370024145886501da017c007883f068220bc1a2882703be0d1c42e8aaf10460064434805d00361a145c681a500c2022a0d2c5e70dba338a030c0ed001e20fc00481a500be0d1c42e828b10ca0d144138341105e077c55788230b42058c63a837080bb0024145886501da017c007883f068220bc1a2882703be0d1c42e81a5155e208c00c88690bce1c9c2d0805d00c20b5c1b88169010e0424237831503ea089415c81fa85af0024076805f001e20fc0d2828b10ca0d144138341105e077c63a400f801e2114698884d19de330a110c4a1098d003e004800f1a36226a0fdc8710d2e1b3433d40c78356046200dc28b15ce)))) (q (q (q (ReplayFast.packedGroup 6 0x25c46b801d11da179c55188f0812f026c00e88ed00b6216429f8407013a025c230861b08b1026e472801d11da179c42c88e9043e17c400e88ed0bce23c442c8ad111d10076472801d16361db43ba81f881170bc405386a6803b1664045885911d2102c47c860d0a7e236c58d87150e1e01f404d88d70a9a1a143a683790856149428d801d0a6205e456c88c30c22184c19c840d08221eca00ec08b0c1a14fc205807d0a92007456c41798eea1db447a8b2911f9026e0458b1b159614bc472408b90b223a429f88db10f6023441c88dd1466022c46b8a130a9a0fc42098a9504d213ac27786110c2a14446868177052233a2045c07d0c1a10b442c853f11ba016c2038b1b0e2a027404b807b00f2116c22c808b01d6143c2cc820b153a23943b688fc8117102c47c8099012e022c18b8ad906720cbc461887f1195022e42c88e90a7e236c46e8b1b011a20e4045809b0d0a1d341bc817911960e3c46989fd1a0e0f4c132889f09d617cc241821f0f2e015433187cd103a1a4c3c082b90c2607340f1489f81362c6c342874d06f214fc46d838f11a627f41e982651a0e227a4fec7170e1e0e6c1ce8315119d227e29f88db10b223a41f98b1b0d0a1d341c788d30816183404c8097011a20e402a881d0e821cf434988fd0de21db456c865b0a8a0d2443fc0d3027d05e658d86850e9a0de40bc82da8fe309941e9417990b223a429f88db0bda13bc06488c30a82239204dc85911d214fc46d87170e1e21ec046807b00f220e403e85ef0be20fcc1f58ad9013e21fc18a88cf013605e460a409b90b223a456c809f03a6102c29f88db0c1a21ec04688390136231c32d805f0ed62c9c683409b881614fc46e8a330136025c0468839047e0d244618545157a03d43b688fd0b4a27fc3f8487f90b223a456c809f03a614fc46d83eb07e621ec04688390736227c465887f118e341c02f487f8136025c03d8079047e0cfc43f83ca913f14fc46d885911d221ec046883902f3108c0ee84e902f20b7243fc53f08160d243b6854481172164474853f11b628cc3068b1b0e2e1c3c43d808d00f620e40fa8613042e086432a8231046a23d418786bd07362b64683809f0f0217c404585ef03ba0bc4465408b813e2164474853f11b6341c38b887b011a20e405d84ed09de11fc0ee88cb01a60bb44618379011621841e947818d0a1bd43a6837907a514fe20588f910b223a458d871500f601e403e878107c214fc28080bb15b2035406d88c3182a0ccc66a47ef862a08d4187453f80b621643c0853f08051e06472887f10b223a42058715163613f428287810bce23b402c8ad901b607cc06a88c3014e1c5c387809b012e14d429388d711ba104c30a87ef03ea233c1218353062121fe42c88e916361c5427e87810bce102c47285350eea19620fcc1f911e9216647285e511e21db454d47b3813e023441c81070226230c46789ff074e06ec1ea479382ca0dd200ec7150e1e14cc083801c88c703542a3440b8ee6239215ac54d11ad07e647e8b290e7223c439e81f911a5082e1fb8567015e2b620fccad90e2e1c5403d807900fa1d6439d839b07ee0594595856a83ef0ea43ac40f382ca15aa077ca7f0c5d015e51c88d700ae2adc620405788162bf4075887f11da118c31f88c713fa07e431c88f51472235c43d8099012e023403d8079107201f402b80bb0142050446180f3006a2f8c07787d5113e1e0c60a81f7018a03243cf820b11b60ad458c8507153e0f842628bd8855f0b3442c871a81df28e446b887f11da102c231863911ea2bf4075863f118e27f402b8ab717c6025c04c80bb0282230c01a80f3014221ec04687a303ee1eca02bc79308162bf4075887f11da118c31f88c713fa07e431c88f51472235c43d8099012e01ec03c8057107201f439c88f1055e227c60a8c190f06027c07782dd11861cec1bc814107ee03a42c08c1a913f1f5446780eb10f620e456b88c301de00d43c181f70572082a157ca3911ae21fc476840b08c618e447a8be315fa03ac31f88c713fa07e4467887b011a227c3d98c1911962b5c46180f3006a1e8c0fbc2af03ee08a256bc099012e0d040a2489f90f6023407c87a30d820eac3ac47b395fa03ac43f88ed0816118c31f88c713fa21ec41c877f0f66227a4fec099012e2b5a44fca3911ae21fc476840b08c618e447a8be303f218fc4638afd10f6023444f80f3006a1e8c36082af0eb20a3c114489f81fe06740ca8b2e83f321fc476840b08c618e447a863f118e2bf451c88d710f6023441c80fd01f607e444f8c4117c60ebc4fe489f95fa03ac04b809901ea230c0a080bb0f272b2c2b78b1909da236a0fcc32703f10ebe1d786c10eb107e60fc8ce088c72bf451c88d711d22c6c44f80eb0132025c1f884ef161602ec4658141118603d446782c70e7a284c46981d31689102e43f88ed0816179c555440b9472235c43f88ed15fa03ac3c9846311d22c6c565840b113f236c03d807900fa016c39d83f709b6227a58ac3650e99102e075887b0132025c046883907e2143427584ef0812102c05d81771816050446180f50242233c21e872708f618cc0fa8211118e017c113446388c6165e34c8aaa88c728e443f88ed15fa03ac3c9807b00f201f4301860507c2074c2cb8c151616236c231807b00f201f461b8a849617026404b84ef0176) (ReplayFast.packedGroup 6 0x6c23580690afa055c2b34af582260c52572c6e50ecd27ce0d589f295b31ce44a541c583060712566c1b515992b5e39d894a95a318f43174acd835a159a565c15d06e92b26210851a95770ca44994ab78e722512555c3c1077e3052554c2010406078a54dca9f198a1e7a549c11100fd2a1639e8934950303d44804a7f82ca0202531c48908e1292618c8aa4947325bc0ef891c941306c41e149fd8ada15940c0816693e702bc0b349e98036002c01644858956121426948fd841a0c3247cc03d028523d6125868288bb117422f848d080d23c6152884c9177045428f484d8036213202cc4d900b10c7618e8a308dd30b3c45d4635803605f403446318c6a18c2373c6e701121ba202fc01500bd077600a81dc91db00a465748e9804e2f32472c86717a123761958b3e91b71c945f748bb8e5222ea1ebc6d907ad235e2938c6291a70a7412a48cf896610aa2fdc5fb0eed232e0578c92918f006c005882a91872a0444f40c7815e031a44fc01b001620fa43fc01b14c521ee391871a90c30f84277485986320b6a41cc9f705b520961bc82d6902b1c8426c871a8fcf1ac437d47c7858e1ca40868a528f670b1c394810d06820c423cac1ef0c111dee070834905e11dbe38f871a8eaf0ea443a46a784ce098c1124693871e1d321c4c7e7071116a629d85008b2f0384282453f81c20bca254c0eb093f137c3bd4411839a17c217fc8250d950ad634386fa8467100c283421f859a137c394871a83f31a4454f401b803623920bcc6c10e0102761d483231461026e3948b1e813300d45634097864a0bfa046c2b110c101f606681bf0332302a03dc78b102a16a203cc4a9180d0186271823280b700d419a8a4880b31c6427080e705e5015e24f84a90df5006e04e809916621dcc3ba876d11f2015c47e85990bc2006c46e85310a4e230c46d805b11d2165c02c874c80b71dd43b988f90eda23f404c8b31013a015c2cc85e10036237429888c30a5e235c29388db003a087c02cc37900ba232c1c78ae4803b1a142a6401b81322cc404e877311f21db43ba80570b32178447e88f5003a01ec03c805900fa016c2ce83f7012e23a457c801b11b614e4547853509b6159420181f90a0a1a143a48671183e27a45648a750e360f2c1828af105d9006e3b988f90eda1dd402b807900f601f447e88f50b46169400d821f06f21cf4469838f182a0cbc030811d0eaa026a030c77311f201f403d80790eda23f400d821f0e7a234c1c78c1506f20174461401b80c21dcc47c8099166202743b6877500ae16642f088fd00f201ec03e859d07ee025c47486850e920ad42a088c309ce21ec04688390be2074c2088abb003613b2030c77311f21db43ba805711fa01e403d807d0b3a0fdc04b88e90d0a17c43b988f901322cc404e876d0eea015c2cc85e111ea23f403c807b00fa16741fb809711d21a143a482b50a82230c19c842f10f6023441c81d3082213bc27683f307d601844638179119e0cfc00dc01b1829104605d80c911962b24179440b8c7e27ca1e8c2b907b50b9e1738a08855f18dc31682350cc1087e598874c83f30264598809d0bc2016c29a84db15261dba04bcb3100ae166404b88db151e23f439e8af511a505e61d48a30812f015c47e88f515562cc447e8c1b06f2025c467832507520f4c1ea82b70572066419283790bd601ec03c807d0e7a234c1c78ce1182a1f8c02e82db17be1f1a04bc8fd15ca2cc460d83790cc617ac04c809d0b32178443d808d00f601e403e838f182a0cbc02e88c30a62150446e88d70b4a168c04b809b07360eac4fd879f10161f040bc83db0572231c1a28b950f2905e61e881bf0dfa013c0288694813721ec04683d307aa341c1588c22812f168c2d2887b011a1d5c36083d51a0e308a02bc8fd166201ec03c807d013623a40bc83ab07520e8c1d688cf11a61ce44788c1b06f20e3c60a832f03f2025c46d811d10f6023403d807900fa1cec16e83f700ae14c42a088dd11ae315c5f18bb880af027404c80570bc1025e04e809900f601e403e8539012d07e603d807900fa230c02e88db0e760b741fb80bb09b6140463088dd055e23b429a8a9511ad05e647e809b11d2007403d807900fa1ce43ac88f10e7a1cec357869911a60fdc33e857b18362b641b284e30ace174c02bc5ab00ae237204dc8f500f601e403e809b0ba605e4467832507520ebc3ac873b0d721afc17d8ce107ee23b407581f9118603d446e852f0a4e137c39288d711b614941f8854d08121bcc21b41f990f6023441c85310a8214e446e88d711b603f407d8c41142627ec0e6877e82f323d404d85d30bd621ec04682f702f223740fc83ab075a087c08e85410a72235c46d8be30a1e0fc43d184ef0f6a302c07f421f843e2372157c01d0e4e0aba10fc50f01d60e8c469839b163601ec03c807d0e761d4c1fb821f0e222bd42b3421f859a2c6c3968315061e07d430988ed0422231c1a98a9904170e3c56641f98e5a23d400e87590d5e1ae4286850f11da1024393862d0c6e07d410888c70cc20cdc15c854107b208a409188c282f3026c58d85310a5e149c46188d711b60ce40bc87590f0215320bcc729003a01ec03c807d0746234c166873b16be0fda04dcb1b013a026403d807900fa025e2f0805711ba16ac542401d803a23b42f388f1155214fc46d885911d2)) (q (ReplayFast.packedGroup 6 0xfec68a85990eca361c1e54d8f80c235d42b24d8d81122e5c6c5c0f30101362600584b501e5361e2fc821f1ae603cc0418d870c721c9c6bd40f389c603ca6c3c88310622a544154d8593c226344f289db173226ba6c1ccaf0e7a2c7a6bdc6ed113d3006600894a9ae7121c2004d398a3e35cc69c492192ee1cf44f3486992a621a44904d619ac230fa6bbc73d12d135866a185f91aee136c3b28d7b0e4635826bbc7651aed36064b48abd120935fe0438b971a8135f662889789aef35dc6bd84e31ab201fc1e14d7b8ace15940d68b971af302241e14d779a8617fc2fc83c10e46358438c84e3005e00ac0168d75062215a469f816700ca05fc0bd840118660bcc228865302820d4a6b0c71b0ace159405a8d749a87350c6b08d0d19dd35d60418b969ac3350c6aa84db19de34fc61b845118a63582178c2c705e128e651c89349ae7044c0184d71888610a26b7c0af023135b64b9896f144625d26a8c34905dd350e5488d411a86354468a87651ade1dcc6b64d6f9a862a446a883e11ade34543b28d410ef216b46b48d4e9adf350c5488d150eca35446a087751adb35b41e54d2f930e34bc4ea4d6d952210142288d6d09be138c4224d6d8ad605944228729107535ae005800c9ad3002c1454d519a862a446ac8d509ac70cbc18c89609a87358c61f8a911a82359c45b8d429acf170c2b28d6589c6020a45bc00b116e101a6b1ca911ab235862b28765187d357e0bf89f2987f30fc6aec73d0e7225ca61fcc3f12f134fe0548d3e9ab702bc0164d5989c602026abc5210b9935560da81ad151d354e38a8d518e9a0d7c2b54d4f93a6278451189e49a9b1ce44ee4d499a92267455a89149a932ed416e89c11a9203246a5c9511402247a6a4c8ff1402240a6a3c97712ce01744824d45854e0a7c33e4d438eca15a26a0c1b5035a15a269fc17d02cd34f622885009a77250c49d8945173224da69cc4df0e52146a69bc92912e22f0c4a14d3592ee1d044ef4183828605140c180e89a671ac433a4d3189be2c3a697ca95135134ae2e185689a4f1ce44ef4d239a46252a692c5f313a5348e4988acf13a5313662689ae9a3f1ce44ea4d1b8e72273268cc2ed05e60d240734d17934a26ac51189a89a2b15a4686c35f0e99340e4a389451446250267fc39300d133ee18b831f0622281a67cc7250a4127fe4ff82f899e7019423584910cf52b2e1c68aca823706ac057811a8e6f051c39b804299e316dc2d98cae968b0b245a24cef89b622cc5cb856a9493279c18f86f106f21de455982dd149202ec08f8c770a72245a676cb750a0933a636c876699c7338c38d4ce78e2e0bc2672c5e30c5a18dc31f821482231384088852499c70b2c018452d975614b453e4c118a5a30440708501092620d40048cdd83ce0bd23f4c7e9076530460708c1099b718dc31885e30cc1053e2f1863f0c5d05360a6814e97930cdc5e44c63884a318a66bc17f02d53356016849e999f04141a94ccd859e0b9265bc5c90b8e33341098cb70e2e00c431b4cb7842632da666c2cf0016084c57a4cc9805e0c52564c5291591331e1068314998708341854cc18ba6174427e4cb9995a172465c4cbd8782043c18a4cbb878204241854cb9995a171c0054cb7862a2bd401644af878212ba5aac42716aa0ed41db8c848817178c2054cb1822600b2657c00b106d0ace13382b304552ffe0de8bfe995b044c270852499471b7436d89e8993f1f343cb462b8b920454315852509c201fa64ec2c7067e0f1a649c00b11053246163833f16c932165c0889f0c361c542924c75848e091413b82c098d31b7c3b348fd858e0cfc47e4c6780d20ffc27e4c6580ca060c26885e086770cec01a812898c719243184c578a7216242804c418842148a60cc043028604fc2ef854295f316c457c4c1384aa19fa603cd0918d12d9610887270621148e5b2852297ef2fdc2b34c0589b62a3c5fbc56502ba11ac0344bef89c620aa5bfc39116fd2fb619c832512052f9619c891097bb1d0439f896a97b31c9c1df8ae4978318bc5e0863297a319242144bcd90aa1d320b4c375035a05a25dcc31107952eae26c84dd11052ea638c80e305e52e7e3a687f187260e44034426b84d61fc2133c2671a552b6656c8944973b1b3c368800a892f03542d4401b8036125a0c6c01b0319002600d800890ab006c42a469b80361a6a428c01b10a1002e00d800a96ab006c5aa47db80361f6a37cc01b0df1139600d84e4899f006c26741d18036074201fc01b007d010600d804086d7006c1b54069803601a2248c01b0921119600d84649703006c426800b006218c25b8c6970cfd160e00d85830afe01a25b6c4dd00592cd613e81f2949b13641668721149a16d42938113022a1d9c28d84bb13d22cd4150837702fe05a21c0c34507012dae1968c8a96c709fc1794b438036170c2e28b42906b006c41a4a37803607ac6518607092a28da5abc3a913c90e3600d838c96a7006c248867c96a3146c2928533022d2d2600d839307220d7c03484cf08d615a25a0c4b7167f137c2b6849f0aca06060c089f2966b0eec1b782a10ecd2cc60da8b80965f0a9410a458d8a02141429a84028b13006c2c4858d00d12ca62bf856a964f006c00581fa963f006c005882296372bf433f4b19873a2c2e1928b0695fb0a7c12a44618c16118401e81ee95f3) (ReplayFast.packedGroup 6 0x36641948237184a314c228844f11661de42d88ca50acd22ce6cc8237184a2a446298451186e17146f942379b320ca461a82371166373c6b0874d1a7a0de42e985ad18ee02ec6fb818908d6314c034800908aa09e413e82731652196c6c08b53014e1c3c38b87ef124235fc24b8bed1b1936064788d91047d2ca66cc8d610e9a08dc4598d3d0ba631dc6fb846b001216b41bc8b291bf2002c60a885d104e2b7c4144d61846e22cc6e78d99065230d4203840515223584032806708a211542b2856b1bee196c59289f30b3216b42d58c450e1e37742eb814115021cf44d78a8792c62af448b4a819b022532459c2371b320ca461a8de10cb2196c228845508862a1c3a683f9186e34f41bc8009017634fc0c48779073222cc2df875d0ec209e41398b530e2e029c3f78a811292358c16e4a819afe125c00582a903ea2fb44ab82dd05fa2a0449d4d7f90fa383441740a7814e00b2543cd99080e2a4403280670aca15ac6fb8b2513e6166454381490b8616fc6bf8c450dc21c3c33f8def0e9a092c1bc81c70282255c32e8d809bc308dc6cc8329186a2e346b08b290cc234f422884431bda380c2e642379b32378411b88b78b5e30fa162c351115508de6cc8de1065208dc32c84511bce101c54880650ad630fc16281668c3b1d0448842c58eba02da11bc32907c208dc6ae8d4e84b31ce44ae42379b3237841948c350b8616fc38f8b970ad637dc162874d186e05fc22885470ec22c946e884030cc21c6c1078067169a09641a482a9046e339a162c71f080e101445b806500ce19243728b25058a0964154861d0e35385633d82a10d0137e62f386dd0cfa093c6fc85009c270c7c19989029c231cf44b74dcf9b9e16bc6e985650ace11442278a910bc2068c69e4e0f8e7a25d25d0c73d12e12a1e543840715220194033856b184a27cc622870f0a422e842e6867f011209525d7c6e1175d383618f82dc9c1702143774e098dc2093c33e4e079bf63742702c2cf00fd2ca63248b8d0bce358462984031ba619ec59480650dba06bc6e84e039c0633a638f8ce89c07179c5c685c50ec20f5c38f867d053a227a700cdf30a0137b62f38b8d0e4a370c50f85c113d2328c33e8637049e234a6b0c5e7080e2a446b04ddd9bba35be106830d062a0d146b74de38dca083c31b4dcd8ece2e6c2b24d2383ce0bb25cecdcd19de37942804b9b896e2e5a194cc351bda36643b58b9b065236f432a8065090e10146e9856b1bee30943a68149174a02bc5928c3706f22d345ce8de30ba619fc1258d231aaf1cf44b64d2392f2258c32ec39d06b10ca66f6865d0c82110c2288c351b321dac1f0874d0e0e1dd46ab83f9186e00246fb8df303120e64236827316a61c3c38b8dfd0b9a211404281b301aa085c18a8d2318a20ca46ffc3a91299355e6cc84071522019403385650ad6309433d8c13174a02bc38780891aad2e6e38a84db15222e6a6fec521014e20ea6fdc16100fd333e18a830d199e00b26fcc06904aa03640404dd9996237626fbc5651bca15aa32ecc530cba1b3456e4df591a60c526f9c5671a7a02a403f4df19a7e0bca6f7ca911afe19fc2b5829d13e60c526f6c76b187d37ae38c8711062a0c341a088ae9bd300b41874de799de30dc6f2c1af1a7d378e6f1865d067e3504118830a9bc71c9c38d861d062937862b28dcd1521377e39e89769bbb002c016884d0629376e39486e91075376639485209baf1ca46634dd5864a358c4994dd398a6100c24985649ba3002c0b34dcf8aee2a1a6e6c5651a7a372e0438b968d871b0c35c86b313a91b0e4eb86c313b929ce53980829b930a7c14c828299fb0ed41668cfc9b8f15ec3bc4dc589d626544cd8a231331370e392851a9b830b345754dbf84a21a026dec64d0caa100a6ddc7250e360b4441d4db993aa24ac500895c9b2b1c5c6ca4d318b7e34c26a9c2c91aa536de6a282510cfa1a0423686ee9b6b138c2b78db09a2717e438f8b8d0c7e1b646b88d129b671c8c38d82cf1b6313ac44d4daf864e28026d6c71b059601fa6d5c723164136a62be80689b4f21fc31b4da185e60bb41a080e69a830cfc1784c359a8230d269dcd3b128d30d66d08c349b4b13ac4b34da392ce1cf44cf4da18af615bc1f08d9f89d6264a6cec34105e10ca66288969129a24144bb83291461366e0d881ad00fe0b3c05c4d998b022a1a6cac0b900fd35564f9856c9a83160461a4d15859e020a61acd151a8230d42fc835d98360e441c9835d00d2121c3404d53871a0bca61acd411aa6136c3a6839107260d7c61a80689aa7350468a8a911aa61a041ae874c9a8334546a085f91a8a36646aa8d951a8a2a3c5c9816702fe1d326cccd151a8217e46a28d99036a36526cccd151a8217e46a2839b1b26194c327864b1b2e2e4c413885d001a306c1bc8bc89727138c5c9800a9b2f06b403f84e30acd364e6b98d610801350668a8d411aaa364c69e8d958eca0f2269ec4db0aca159c6298d3f1a79364e68a8d411aaa136c6a28d4318a61c3c38b808108a2140469f8a8f0eca136c28080a701b602ec151874d06f20c4c1888d91862e36366c3873d05ba24d26c3c2dd129535065488d411a8635fc6b28565097a101c0338b1a9aff2a4445b856b080e1c546b0c0671889350e1538baf163534566a18d7f1ac236343a6835f07220e4c6778069090e))) (q (q (ReplayFast.packedGroup 6 0x60e034811987221d32074c63d0c7e010c058802b0bf2370431c8b6f080235cc03280f30ad6159407485990232060c38d87250ef2174c2eb834d028e20b44418abd10f9060e3898b5682331dbc1b1874c80572dbc1f084db09c600ac08c84050cae2b3a08cc4db0056191427184df0e321c4438a8c350ca2193c6b981190cf600bc418802d17de220c41386af062a104c50c82010c2d046638a802b09b617fc619806509be19143278d730ca2138c38c871116de30d43b487310e661dcc4e180e9008604646e781830ca904660e3873702321956187873913b626344d78963160a245a322c63b0c8a1012015c4e309b62dbc1f0802b080a306432a8acf905e20a45678826983302c43a68c1909b600ac54884e30e2a364c33d86810c961d846d04d938056138c6bdc3e10e171c2c4144c1989b600ac20284e30e321c445b78c350c921d341bc882710ba20bc0178829199e077c16b8a1896af0204041807f1af500ae60c802a8a872d5c4af402b89b600ac2288d7309be364c2a14da58752256a6c9c4df09c61c546c9402b983200aa6d0c3650ad1306626d8b6f09c618f4200806501d218fc26f87190e2230d41f0889b105e00bc0168ccf09de0d340648c19105900ae26d8da109be35cc27187150056364e3ba876d0c9620c46c98bee999b3334006402b89b62dbc2718da10802019407483e10056226c417802d00fe13bc06481c7028220b26d1c9a90e7226ba6d0c0b107f62e7a5b7c0b1186a0b246d18da1092613ec2c1838d16de354a6d1c0b1186a0f846d0856f09260e3457781651b61368634980b09b2700344418ccd973220ca325c08303ab19ec70a86ee816330d41f080b10c962a046cc874d0e5e1cc4399877303aa2d34203840309b630dc32b86451bee380425a8ccd10e2314469bc96f159e2472666cddb0b9a38140d98a5283ab02c45408d990e621d340048487199a2a046cc80b10e9a0e5c004848703aa0e54399864b080a195c69b8df7115534de38a8c45187d333626d8df70a012c4e109830c950302c42fc8a8109b6160458987310a022fc605582e4950302c432785f90c96364c61f4a2592f2276c498888712c5284626d8df719de2e5c0438d3e9253221c49946f792ba2754443892a8c971da405842c3939624a444b8942846f15543b38b9b0dc219dc161828283ab1c642b58c25164902c611b80b10b022a243258dc7046e02c42c08a890ca618f42b785ff0bf20f840ea84eb133907562c384cf0b0215bc6d281d5176a36d46d984eb132e247c4a88329140113ce3a0899883ab0e540ea86f7017613cc4cb891f110e254237bc2f3059636c20eac723058e2c842718da0816302c461f80b112421bdc11b863f0c7202c43a681d50bf21d341bc8d9309b60ffc0048a251492383c39e8a11123929263938ccd0e35289626d897913ca252c524896317e22baa508c94d07522f2237bc23701621d340ea85f907c228943268d9307fe248426d874d0ef228442158a8100120de437b8b898e7a25944b889750b4225a237bc9e513b626344d7894b1ae2104c16e80bb186e10e421b8539122e04941ed86f70c2128963a681d50cbe1dd46f741d586f20f842a584510886113c1fe863d0ca60fec32580090ef235244908da303aa383c51286b91bda34da512ce0f176a1cf448e8969126a13ac55a81770572088c65083db1a1206fc512857483ab2ed46d188fb10ee25e44f289db126226bc4a58bc309de0b6c15c83a1073e030c0ea83db11da06e45c4850c9be721344f4830a9a6727944f089db126234cc4b14def98a225b25f9cbf312f1292e26f8a4a9bdb0e8c4b84dcf8366373a6f4c1ab0a49378639e89669b9f06ac2b4417b82f62c92508c46d142135c6197894a9abf0b1c19f82ec950316ac2938a809a9316ac540c4df0ace357c29147ab8cfa020437740b18eda02c464f455f92ea1d044ee452b8ace15ac2e18b968163157c11b874d06f21db43b585ff0bf230d41f08a051bc216642df875d0ec235c438d867b0cfa380c243826f04e614ac004806911a60a14040816d0312061404f82cf01622a04200865f09ce352408e8dcf1baa255c4d18c81127e317c287850d05ba03f406787ab0f3e106c207898495030f84228845507fa194c5404de18abe281411b874d0bf2159c2b2817f090e01a47048e069a9301041a7823e950321c40a08d471a920ca44598a81125e2764443896095030174481889311fd157e3b6874d1502157c64f4dcf931627646c8ca95135936363a0896899931c643888cc8993f25b43a089c28abf136c38882370bf230d44368d930c7a194c1fd8009193e19ec2af8766993f138c38c87111ab223c458f88c7104e333c64f4d819816033232ec96d0cba255a1e8c92507a22712132c70104ca1bea6bfcdfb0acd3586005815b1c1201a2652c34d027d21a64b48953073a21a264fc88714312ca66a389349503138c03f48b7993e078a459c39d12bd0ca61ce895082ef13bc0bb84ea846f08dc271807f0651187615c8926865308dc26d840700ce2a4438a8c45046e136c5488d9909c6101c03281670ad222dc61f823709b62a446cc84e3080e01940b385690b32101422a84510e9a137c38c87110e2a0ca461a83e10ec2071c5a6883f0c3a039c1748de91601187632d8d170a1e03ac0a087ef1502255c55e861c846f) (ReplayFast.packedGroup 6 0x9c30a4a91899e2fda540c46b0931156e26d85350ab502c61f08ae301611eae13881f08d470e1c1ea431399ea14ec60f428b866e0ce447f4105820a279c32683130bca1a64145860912f2074c11d8aaf12950d6e06d8cf486270414189865306b6361461f84df020a0a2c42a858702ba159c2d589c8862704141ad89e512620ae44ed89e10d621bf43428a8084772bbc59541058d46377c3268acf0d32179430481d306b61a8c548865303d607a411d8239188a133c2358c1b00d20de43bc8189030a0c4c67a873d10462ca4082813e862711ac034817f06f2133c18987ab09c6159c2d58b889523193456786990bca18241ad86a315212cae0f684cf18352a4634c8a9104fa07bc577c27d0d3217946238008959f1a8c61f4a919b8e1d3241cc31710722eb2202c73d080929561648b7c8d470a2c42a858702ba0d6c34c86a30ca6347c3618739130e061c53c89a909be2952351c28b06b61a6434286c30e72277454c892a86b71934351828b06b62a442f2860903da133c6228c1b08d60022548c6a315030a2c61f435b8d460a2c3268c3f0d4617941ad860894330414016483981ba0bd241bc5250892147a397c4db01c62862383c15b0acd19c60de87f68c9b17f4058464b97ee15a438c867106e9060e0c189e686c7160c54743619b120182145c02b051617943048a3506b60d842678c1b072601a423580f30c950d862f2827d1b6e0d8460d435b8bca1934383888b0cf90a2e548828b106e0d6c3298dc70ef201842cc85ab18990d6e1ad828b106e059438b870f1522371c3bc86930e9a01841c885ad0b6234cc5678b2a86b70a2c4f38a91005618240e98a3512960d6c32981e91b0a133c10f874d104a258a1adc28b13ce00ac3048a9112621de451a894b0662074c2bd88388517349c548877906b615ec329828b00c216642d5872e86b70d6c548802b0cbe1de438b870f0d8615ec349874d07260e4403484cd09320d8c2cc856115de1d641cd8b2a86c71c54030856706be0d8a1adca91005618241ad89d91502194c0f4898b099e1de442e80610b3216ac6c8435b8056182451a81d315221b0c54081e9046208e426787790e9a0de45b7839b06be0d6c5bb85990eb12dde0308d970ace0204016871117712dbe3d582d109c6018438d85990b561cac18580eb0a1e2d5e39c89a88f57020c03f8081105e37cc3d54a918eea27243ba8a9096570ddc6878cce95df2ed439c834d1b712b3e1da8cae95231ce44e14a818056182451a888b03de09f4145879385a21e4a51ac69303da133a50cc5830a090d8e38b870f005a20ac0178827062a0d8a4f7c4db0b0614142ed84fc880f222c20381ee908b002c42e46eb8bf22fda373c2cd146917fe6a28b768bf315e46d4455b8aee13f22a9c4fd0a0a03842a344bf805a1492249caef06ea0a7c12b440784fa0dca015c02b0b02124c203802b0b0202c4249863d0801113e68d89d2816300ac2498845080e02c4540444387462fca202c9730e7225e211bc043194902c637389ef0bfe17e40158c35099e0e44202865301622dfc6df8713046d02c661a802b099e113c05885530aba110a227c7190ab6329a221c6e7080a27bc42280b1186a15b40b284430e261d9c04180810dd5110e2278443005617e405884930ade123c25f8a90880b211420246e793de17e442280b10056124c2b78c35099e1004221844f06c21b9c50c8a9187c22bfc6d84a19897e15642ae855293df2114015849318910e366a982c904e20e32422c58100550d866df82510aba11b4653836106e5155e018802d0a45154e2b68ca705a235d2202ca89005502c601585570aa6124c2b78c3507c202c40c68d990b0210141688db090770b2438d482d899237c2399c39d12dd1cc63938c208e5f34bc39c8c4c8e171984322c71f1bc50e361c6836e83070ea44b040e9864a27ba015c02b0162060c0748d8e880b17e438d41838c8a03a63a680e9005602c41c9839100d21da439787310ee6121c079883b108903a60c180e9005602c461a84050e661d34385873701e615ac040808306ca19fc3b086ee8e6702c40c1802b0e9a1ccc6de84870ad60d94383867e8e671d3461a80b103061014399802b16de0de4385870f0e2e1cdc079885d105e00bc016882710520c540ef87ab85ae21f239bc7170ac22caa1b0c2d106c21eaa399c183183617e40c1802b01621c2e32b84870fe1195e2b5865586ca1a02328c3fb0fe1193e2e282d102ca34446c444058c8a060a1b1c67510f9060e01580b11b1e2f54079883306c602c401581830ed6363c5ea80f31af50d361d4895c830700ac0588d8f17aa03cc41981830ed60d8a0c1c0b10056363c5ea80f310660d8c01580b11b1e03a429585bf02ca0574441800d105620cc5cc883107f6060a074c0e9069a179c01580b116de30d432886170c9e192420282e50e3519462f387130c3e1d345bf867b0726121c034464f87c2185c5674645805602c408c8bf68c2f0b4438d434d805603a405881a50bce370430b863d0c7e010c31c8b8d16de306c3bc8391069a2fdc2cc85d30bae16ac2d88d89140e324c5808abd1059185e61a871f0db22d7468940e981622dbc07486170c82190c62980f307c22b3a30bc0e90162185c67781651af5185e07480b107c22a44079870a86c71ce441b40e9816203a467783ff02ba)) (q (ReplayFast.packedGroup 6 0x1c84564492992522462578c19f00f52b2e244856c951f2a3c67a81ad1a7d1cbe3978a8e956f17946a2867d07ca1822522c76b0095256e2368d1290bb1c845ae483d8e4620f23becdd10ef91e7627485f28e5f34fc67a46798e2a059433c87928e3b018c397455b820e00b222ac54508b10a2635e861305121bf2082c2df01af17b4277404b80961c72058c0c303b9012e082804b13a6276c5b789e5117a23ec32c842f0cb6086c05889e10d0e1ac406b855b129617c451186130df6076423c86fd15da0ac41ee84548ab727844f289d30f3a156c1f08a228f3b30fc1e289d313ca2784343838f059217c40e98b2681af27843588687117a23ec217802b0ab6267c06b894b0be2288c30986fb03b20fcc1f586fd15da0ac422ac49d098e20043d887f50f3e081c60b841c81af15ec3498c3e8163012c08289d316de279c45e887711f619642a5866308aa1a14248816d01ae252c6b885f103c202c42f7855b133e10141f980c300aa0b741bd879c81af04145b786590096279c22a84910d0a15ec06b89d288ab27942bd802b1af62e244a58d710ab6267c4e988bd10ee23ec2a5845512f20dec5578be1167a361c061840503ba1a3c407c055101e15d42754147832a06fa025c04b020a2dbc32d865913a21de40a38d1a9057133422c4147828e2504415890f066615ec4e589cf0d721cf44b784550d0a124435084650dfa057432585990bae1d640c783cd16e920ae4e789cb0af61ae401e85410e7a25bc22a869f09221a84232815d0386192c2cc85ab0b5a16c40fb8b01068a256222ac57b005635ec5cf41479b262b2c708404b8096349c5b781470ef110162f881dd0bdd051e0258b6f080a25240a381050cb21154248882b0a6a31dc06c885c905712440b68685122a23dc439854b133a17bc1f9832d01922a5c00f8d0e88ab15ec0258b6f020a19640158d7b1b421d32025c04b1a3e012c5b78af1020a19642028779092205b44a18867115a23ac342854b00a2265c29a8c7701b220aa028c5f10bde07844ad404b820a2dbc32d8659085e1014578868508aa2adc6a686c304362914022804b00a217c42f786fd0df62b3c5368a6903b20a2424e84c707ba20043d887f50f3e081c20e8325074e2c1a22ac71d16de041432c840515e21a14248816d08aa10bc67f8a458d7229142f885ef18da1bec53681e108f22dda67fc54b11e621bc45a80b10be217bc2ad81e11336256e1f981dd00aa33fc5f34455928e300c49f8843119210bc6a389390a6a156c22a895a9a8f17c42f786fd0df629b41f9826116ef127462e4af1828e10140828b6f0cb200ac5788d470ef2156c55b874d06f22ddc02e8b689a8f2bc40a384050ade160455b8b77152e2da25bbc73912212bc60828b6f0cb210140a3802b15e22ddc6bd877896ef1de42ad874d06f21fc4542873d1a8d28b614e8218828f2dbc0a387788bab14ec27e4147828e347c0828b6f0cb215042ea865b028e353401e8b770d0e28b439e84cd0fe225ca2eacb6f0ef2051c6a48d1f0d0a2dbc0a38b771a99051e0828b6f0cb2051c2ea87790e9215ec0158d7b1b431fc46ef4d498af61d322d4c4db0b51051e5b787791b4a17540a3868508ca36820a3c10516de19642a08da50baa2bc432d803d080a00ac6bd87f1174235241cc81c30312051c0a0834501d636a639e89351b3225326a4c6b904f209f45228c6d14d229b40fa8409047e35241a2873d126a25a44a68c0508320ea41b38cd89b4b1754578810516de196405887790e9235ec3f88e0e8bab2dbc2ea87789b330ea466c45d595e210140828b6f0cb2196c6cc8d970e9a1a142ea8da197422dde0828b6f0cb2150432d803d12b71ae437d84c11459175634281c300c605b40328541007a0574325818f0b3216ac2d685b10176037c2ea8b01062e0d14516895b1286265c6d289a7075e0b7c0f087b709da305c2f7847f11c928b635c80b114592c060a28b0113d20b341da8b769b33251c6cb874d0d0a17c42f781e11c1e070c0b6886f11e6152c0ae818f0176037c4cd83f31a1e13b26cbc4910e992df6197894295e315ec38e440596de1de40828b6f0cb21014058855a880b15ec0828b6f0cb62bc4202838f187d10163a68685078a17c40e9840505922c9e68c816516f92bc60828b6f0cb215ec6c9806517121a1406bcaf100ca2e2406b82cb03f5035e0328b89072e0bcc06b81fa959715ec0328b89072e018c164815d171a2b2c325829f0b5a16c45934d938af612440158d899b121d326c8c541069203740e18b869b1315ec00487491af713345404d2f9a5e1d326bac38f0d2634be6a880dd09211c765b787788c6b11ac0048b890d0a1a842f886350e39344e4478bf69a1f015467fc80f0ae9336618f82fa994b0cbc4804c998e7a241253ec53b14f92dbe3ba8b6f13913136384874c98930a7c1b84a3f8aca28fc2b446178bd2185a623c4db09f91e3e3c78c18988b0cbc6764c3586f60cbc1e944a7894e128459b438b8716079c16482ec98671f8c1034c21810611c260cc03708792b2e1648acb00d10d8e0b18ca706c530163638cd897ef160c6024039807208aa5f7c09101260f625dcc00b104d2eb624e8610971b2ddc5bf8cfe971300243a64b7786e20dbc0ae8ae296df1dd4595c73d1931155e28f81130aad2bbe24185ee95c709440344acf8052) (q (ReplayFast.packedGroup 6 0x32166f38c4698cb359469c4b558e522d525d9c6e5196d28464f48c848317062c632483990722eca1c6c067071913ee27d8a108c571c546ca46298c5218aa608c4d918212cfe2df8b3e949b0ee452648f58c1a23d2327c64f00c12c4e3938b1299731c8465c4cbd8e4632f224bc4dd092d280e3928a0295a3178c56844af8e4212ba296c5090a590e06394838095cb1c7c5724af58e522bd2428c21310a1110e1aa8442988f16046234cad8e5232b2205c727081522be2da8cf082f7068c0bd45178a2e22ba00dc2810035349e048809307b52fe634c8bf8986b30d44e34d198d7a1cd43094cd18d7627ea364c3ab0d921d62362c6c518f308143094c358ee630d2553c5e50d32180c553860498970dec42c4c359aae1da46be4b83805e00b41884b758e922e0c0044b5d931e242451f8950967b2cf43a6817f07312cf624586ac910f255c4438924964f07ac6af4b0b88fe343a577c37b18f12a9e6b98a939c2a0f943404a81863e1d9a531c56714c615b251fc323154d039e054817d01cd012e0258769147d29664a086871289044e0898a52948b1cf44b24a3f80961dcc6f749d795022e22494c0871c1523d636186b113c1223e1f8898c906f0194033846b0af2349c51f47e1801620a23e6c1d30f0b02ec178475b85da074c509467789be147c28d88cf030315940c0856c839f13b4058c0cb0161012e0e7804b0eda271a326c4cf0e8e07b430441e58572079231accf50e3a215452c874c8ac7275c4af88871259156642a874d0c1209f41cc453d92ba26a45188910891f07ac6a041cf80961db40e744558b021cba211c74110650f9e1ca8d48839f073c64f43438e8225b2194c3c50e990c7e0438d7886271c8c17ac3bf0ecd079661a893e839f29140e7865b0d32179432686090476222c34081e50ab2306c13e81ee850f306c2b3827d02fe01a20f2ca45039e196c02585e50d322e3c326860903a608ec445867d0dc207945da848f1c0a0a1c557892912850a1e4b88975123a0ae466841e5982a2abc58f41cf839e193434c85e519fe182426781d303d6306c1cc817f0ace138c4118aaf105d073e025876d0096073c36f86e103ca138c03f8c9683cb012c0e781e50ace15943ad86730cd21c6c3a680b500fe132211ec313188d079602581cf0ade1604267823d1af60e543ad896d03ce079418b82ed05ea0b2c05d834283cb291432c804b0dbe1b8454986af03ca36b4126c673164d079600588c703ca36c46498a071052226c40987ed0c260bec1f58a3306cd08f63a584cf0d4216042b781cf0a9608f44b682871baa0c7c194839d074224cc5f3824c863f0c7c49f42878b02012c3ad87630b0e15bc143848f059e108c417431f986a0dec55782ab03a60a0c125867718960d62143c7170ce635543f7423d839e012c3ad86e10dbe29145498658839f012c0e787150e22138c3b3823d050e07ec15dcb8908d619ea143c31f1baa08f41cd871512da0a1c248874905750a1e6a2828686af11fc577431f847a0e6c38a83bf050e12443a484e312da14f415dc4e3105e1c541bd83d505ba06e405d818f0292158c47a8358850f1d3433e825584e6095211ec715099e156444741e5873a281a0e7c04b167a291432c821b0c6a073c0f2823d0ace15942358b890922056c0fd423d8096133c2c285870e8e1d2c0f3802b050e021c269842d00fe0b2c17982ed01a608f422a428783ce0a1c3b3870f0e2638245b7800b1a310a1e6e483c283cb1c8441b8b5d141200b416580af16be159c2b6866d099e1d2c0f38dc8839f012c59e8a450cb225b46ea8d9303ca1c3c618846d08d60aec2b38dfb0292198c1438c1512660a141ce81ce850f0524331828706520d5c5f082dd01860e744ac888d119a281c202868516e90a1e1bd8c35039e0a1c1ac42bb9baa28ec2a5856f099e1d1c3a58e090576064403f809f049b0c7c499839d04990c7e1268aaf06520e745ef84eb12b2223446681dc8577002c4638c151926281c41488130042226c18f8db083cb37542a5866312da1d9c1cd81e507860644566856f099e1d1c3a5807f013e093651d8b0b03a624fc5f7825b186a0dec15583d505ba0a0c0b7824b06b2054c3df878913822b3c4c984eb07ce0fcc3c2895904060be20f2c39b14760a146d085670292073e51d8b0b127e099c5f78c3506f60f5416e835902de073c12687df0fba1f443cd87cd0fc2079415d868f0bde0fcc1f489971132263c4a88a33163136861cd84cf0e8e1d2c6e481d316150c7e519831e96172fbc55789411286222449c893b126617cc51983eb1615364e390883716ba03ac6c3c39b15570bec4ab463580962cf43918767077e0f0455582c71af6159c2b28b930c6a20a26bdc4cf0e9635260f38d5e95571c8c3b383c1077e25b45558a05192d2aae391876707820efc1cd856f0e8e3524555800b08472abc6d88829102600843f6842311353526236856d0cfe0524125835906f624fa6a3c08313d12cf626d8581167a159a69ec97112ea25944b48b9912e534c63e181be971f1b7c5c74d278bf22be42b24b4189762d02596c0af165a344e2b684890acd2a4e41b8a9313d1334648e8cd1129933fe0f48bda96ef10846984b759ac202025b7c46d111d2c1e34d8ab6863f0fac211831f05b60d5c5834b3d9bf62c02593cdfb0ad92c0669e872e9593) (ReplayFast.packedGroup 6 0x4e402185bf02ae136c0d441578db2179c2df8e1712b619ac50841398086055c09c82810e3e16fc2c085e309b61c6c2b28567173602d439780311bd10a0638f85e309b61c6c2df8e048273055c02181390b02217438f85e309b61c6c2df8567057e06b405a8083142104e62c08138841f16fc38f8427150232b45ec41578b021c7c02185bf09b6159c0ab856518a61cbc0d58a270062292a0abc04302ae16fc38f84db041e1b8c43f84be841f16fc70b866b1702160470141578b02010c2df871f09b615942b38c530272055c3108de91601055e2df820e8273136c2df871f00c212fa021c1570b02010c09c828119d21b642f3871f09b62814547842905a618b2140c04309b6290436c85e70e3e2104712883f05a602ac67a4157808604e426d81570353374c6748581151d055e02186d90bce1c7c2e1828102ae388436c85e708520f5c14e87090cf9055e2e185c50086179c36c82810ed210a438f870b1c0d010e3b6852b0bc606a402181390e3e1da426d85810aca055c7008b968a571db42c0813900861da426d856518a6154c26d856518a6159c3b58455167a021c033847089572ed416e41a98b0206a4169871f09b6178c38d80430272159c05a846380fe1cba169c5fd0055055e26d85670aa61cbc0ab8558857f136c2b28089010a2e5c39741a98ed616043b681a8841f1c7c547876683531da426d80430aca314c2a9856702721c7c6238cf7151e151c054813b02fa2cf43b380670c321df416940438ed60afc7128581057e010c2e285c31c31010e3b485af027232142a385c308520afc37280810c6203540fa820f042633dc295804302360f840ad81a9027e0c5c6b68363968e255a15fc5810ed216bc38f85c30b8a04e426d82bf1686002c3b082810e2e388c2a98cf5105e37dc3268ced08e20de4245874c857f16bc09c8769057e178c7118b9d0102118c67a42bf8e3e136c38d82e5015602d429541398e3e04e42f386d91a220a044ad8ce9077a227a140c71f0b86171444f41398b020a0409c84db0aca159c030871f05ca1dbc30c8c210ece122c68642818e3e136c14085e30e360b44172428182720a043bb802a850316bc2e285c3192e1da42d784db0b0202040b2852b08c613f209cc71f09b604e44138dd302721c7c2e185c517aa10a470385e30afe03cc70d41398e3e27cc70b836302721b4c3b383bd1702380c5c084db0b06020c0b2856d095612cc3188215057e1c341408df882731c7c6ef876d02710d8e70b871f05ee20f41dc82cd0dc60d8c59c4ddf89b6209e2f18df30e3504e64f98e170ed2136c2c08c470ace33dc03085530a8e058c09d813901061f8460a8ddf1066209c0064e258e3e178c71049f3988e1da42d785470b02170c2e284db0a0a035470d4181830211c4531806513e538862e185c51c4137ce1688e088aff15fc2014cbb841e18c2639ca07192621e451f8b1e904f31cc4134a818dc62a025eccc2113f91df65ec86e30c4632ec3be42bd8b8617143b28df3041a0c2c18682cf16cd0a6e6ef88f10535093e12782bd05510b0e16189709c4717ec015452b89b614ac67a4a0b8dba282a710c4291c0d387e018802f0102382431885e70dd9387617c895e9c37020470cc7611701385e1dd8ae49be30a846f84e0d8a1a26aa653cca706ed2bfe4d28959063a243a565c9af1296258c18e89168cab19544cd487f82ca01845658afe86d7381c43f836b0c5d382e15386ec9c1300bc01886328cab1acc4cc455d8b0a1fc42678587092209442ae436d86da1c645c6869f08d61d3432a856886db1c6c548836d0d421d32703c63311e218b2702c2d1097d380e03080829c0312dc259862c9bf712dc5394df984ea1e4a6f8c08114e30b4453841f384fe07ca0c6c711031a159a6bec2c918911a6e2f282510d361a0252bc6070c06122c034486d8ee635f2303c60704fe180a1b4c4df14ee21b41b48a569bdf21ac45888ef0fed37b643188a911ce1fda25fc031097d221e443896c989331241ba4b838ab6147a089c1131705379e08a89e89b6f137c28d851f119e36da2b1c56312e9378e1d482fa95df25b44c9890d15de24fa69cc9bf138a260455189c297432e84707873d1a71377e4268c749bb718444e04dd58d0e2a626e8c319064224626e7c74d09321fc252cca59128d372618c82fa9b8f25644ae868712bd36f62c384cf151221540f4860a9b6736cc6dcc739069936de465856c85370a6c1234db58e961fc423580f28abb15746df4db38d861d62325c15d0c9528d62f28699146a182401586048abb15741b94b39909a27a450386e71671329e65382569b630ae44984da591ba1a526d0c3a505620f626cac4190c21364e50c830e9afb1cb40c38c348e8b1d144fd4d7b87520c644ff4d798bd230b2688c08105a205946884d6f81620b6a6b0c1eb052f092412282970431355e51f89148aab15542678747175d330e1a28cc29aab056c0c74d398d7207dc4a64cfb801620c234ec6910d392e7626d8b9c99e3058467d435d8d320d72326c9e919e118d63268634990b16046424c658e5231925d9c3bf176528463928a1098230d2460848f58de223d265ec2cf19792bd61678af493ff0bec07e80fb13fd2a6e4708a9a973b2e7427e4cfb971e3582678c84d19f5044e1678112847b160411e44938592124a65bc0851add)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1dac015402f919231ac462402b8eda00bc02180a707f200ac06780b509b616046bf80c6819f00ac02180a707f200bc2e280b5018f036c02185811712002424b81c91aaa124205ac02b0086029c1fc802f0b0207ec5c4402b8056283c02180a707f20ff41f0802f0ed2136c2c085671afe193c24b8b01016a02a40ad8b93148230dc24886e10a52114c67881a90e1e0bd2015c02f0b86283c2e2800b0dc234442df80a700861da42c08497047a031c4e383fd0b020f844f581e50d0a1d340158379035224fc2298c42818f1da44e38a0f02ce170c2e2800b077e0b3c39187690b7e00bc05386e1047a010c1fe8581092e344414283e10cc610bc26d80cf176a0d4c667830f03ea03ac063856b0cda1d341bc82c3159e184c4b689bf0be6093c49f81df070623fa127cbb50bea238c2f785f3127e077c47f82811259033e02180a707fa00bc50785c30b8a002c370823d0b7e160424b8167077e0b3c39182f71a220a1404f83f907c2198c21784db09ce086c0728ddd057a0834075856b062e093c33680690e9a05b41bc89c112da26fc56785f511c617bc2f98269127e07640678613040e1f4c510877f0d1e36544d540cf84d217d416e80cf138a0a06134868f0d762a7c3cb87d10f3e1e4412f803b025630340c98358819f244c067868f177906a61a789c713d60794342874d06f22cd414b8871035234da11ec04309b61c7c2f38a41015630dc22084510c5906a616d81a910d2077c48d8a3f11fd07962f781a989922502053c581014d006e00d8b6282cf1c8c61640a7814e00bc26d8a050ace06a438e835b02ce118c0b18c9682cf021468881668353029c15480428273358c4f5894881cb0efc66340b79c262aec48040a78b8a170c2df802f00861da426d8581188e33dc29d81391bee11ac05380b70e3a12445c440b7816e17942ac8189183502de5d3848506ca02dc39180e4816f02dc4bb89611aae26b2072cbf10e3619cc336874d031203941cc87650016083412740b792da0a0449f40a797e22902017c76d008607941fe802f014e02dc1fc84fb09b616042b385651b9606a20f2c0b7014e00bc2c0835b00fe115205bc769014e34d4021823d07fa029c27d83e1005e1da426d85810ace30dc2b282bf0b5214a42298451172e2cf4043806302ce079405b8723069e340c10c8d6d099231d42b18a230ded079611e84db005e16042b28b971736010c05384fb186e114422083fd07c21c7c3188dcd15020e6c1088d6d0e8227740f2892a86c318f42f18606847b160402184db005e08f2154c4db047b17541b040a7814e00bc26d85811b1d029e01780a709b61604349856506b6122c61040a78b02136c017856702ba01840218d8f047900be2c080a7005e0aa2194c5e30edd00be2df804309b6302429d83fd06b62d9c38e85c50b8618d442a87650eba1c5c0408693005e0c5463942a989b6029c02183fd19ea302429d8c1f0ad6170c0c384710d520ca20d4cb89078a1ab45928278814f1da44e387610b0217142e180a70352002c2118b1e8353010c0d4808105960d6c06d83f919de056c0348279971200245b141a9814e010c26d81a9092e116c1f083f909f633bc28080b502b6114422980690b7e031c3b482790e460efc1878cb706a509e65f6834f1a06345c26485ef0d0a371c3a6837904f209f4139876515be0aa412481f50f0e23fa264c9590e662bfa22dc5c309b633d46fb847109160ca65a6874c8353029c2e281a9065233ba0d4c5c3008606a405384db19ea11c46fb43658cb600fc22d41a980ca0fe411e40a78b8a170c2df85990086136c053800b19261f841b2800d10661a1c5d181a914fa2af443c41a987c217142e1800b0086136c11e8065035108f626d84fd0bb633d2053c23d0776010c349874d0eba0de43f8839107260fe44f78cf705a2125c53880bb014e0a7418a8bed05ba24fa11ec3bb047a29fc52d423d8b86010c11e84711b1508f626d83f9091608f42b5436b83da2f6a1b0c4db0ace307c67a40af8c2a0d9c58140438992010c1b0804b015e136c2c08d7f06d513261b080af02332fdc2c086a102310dae26d858108aa374c1ff828717f10d9659c8723140d0d8602185990b7e16bc0d5c98113822a544d141398eba1d843b285810b8a136c688836105ca1c6c5c687370d3e19fc58a856a815f1db405740f39396260c53c89a4815f16043b5836b0086136c0798565119e159c09c87210a4a02bc0d58d46827304e464f435f90aa01a43a6827d0c0904e6079836b09b6159c2b2804300c205740b182e506ca04e43af835f0e361d3442a85e882730dbc3f8846702710d961b281d10e990dae04484db01e615945cb856719ee02a404040f38ed603ca0d4c5c302ba191a079c58101e5055e1a48a3681e716bc0798c9e8273231c0ab8c9281e704e42d784d50b7e010c3b4876503522f540798833001a220c33388308353136c67a84fd0a8e037c06a88551b9e0b940408561194d04e62c081390b8a010c0d48cef0eba02dc194c4c906522e920d4c1390b5e16fc021876909b6154c0d48d3d1a760a061bd8c4482731d7409c41a9931626b44ef89e31732276209cc0430b7e17142e18139118e324c0058157999a33ea09cc4db0086185c0404043808604e40ab85bf0352160467485e70e3e136c5028567151e06b4169836a8353) (ReplayFast.packedGroup 6 0x109c24f80eb192a0e6c0c08bed15550606213849f02cf041c04141338e4200ac2a4867682230394067806109be1c840f28111030204cc56681a902ce06c424f842b043215bc0d6802b15de36b40e5862a8223039403084df0e42033c0f28237022200b452542378302018442e86af0812376a10cc10b1a01060607280cf00c204cc0b384df0e4207940158ce90db206c4566849f0ade16143a3842508022adc0b0c993137e28a44c04133819e018407287210266137c0f2818114c6127c0b0803083cb002c25f41678e42137c548825107221e4c25f413380c2039426f887f0e4212fa030c061138d03be6b784ea818f1af463c4061818e03bc03085e50d322e3a030c0c700c203bc0158993053225b452880e5019e04cc3b5854b11c627144df844b127e07841978be100a21a3c2f6880e82671b7c236835b063e345404381670e2a04cc502856d0cfe1d2c69f83e505e5059e23686df010e2dbc3418167099e0f944168d2a834f074c62540ef9346031c06780ef034e1abc0f28c970c2607d465e8a0e83cb0394067813d118e079438a824c83cb059c03f41a781ca033c39187670782325a09ec72319d21b642f383c1113d03be06380ef0db201840d3874f0a9604f44ab41a780561b64357885311b222644b38951132e184420d836281df06a407789570a961d3c030813d827a2702081c201045103be06381a90206033c03083c3034e28241cd89570bce1c7c19280ef064a2fbc68385e70e3e1dac2a5832514a225b44e281e5147e07d448686370852112422686490282249405d889309da13bc1be8b0a8207031c072876b00c200ac0678ce90ece1c3c38887130206325a09ec23705860c9421141038096086403f8d7f02c215bc2c3874b16a60f9413789ed027a13b405d80b905e6040c577413d932e259c4a8839d16ba352c0818241048604f40db418d8dbe1142098c55d06d90186063818d0dbe033c09880e5019e018464b418d81ca063406380cf192e11462368d651ace2a443a382510cfd018603f80611b6a19e42ae429b8f2e2a7c3c1829b01f6323a225c96d155e24fa211c20505f10f4654c8c2717910eee0f58b751abd095e138825686cf08141d282f886271fec3e742a9856e1a2c37e42a398da294437e86fb1a1202320c6c163077a1d9c3888d130319053e108814e85371e7c50d80fb01d90a6601480250a222272140c73312b108f63e18a97037d05ee1f684ea82b7099c2f84131877a325a08bc0bb1689010e015876b0085033e3b489c701ca02241b3876b019e1b84189811702b621741cd82a305321c8426f8081026204cc6a1846b01ca270439084df0096255c443832505f603ac24f851f085614cc225824704860d3c0f384cf1711056e15489a2826719b461741318dc21d9c14f823d1a89045e072876b019e1b84572829f05020202067c089010a03940ad80cf077e0c4c4788af50101033e1b3855f13860d9c0ad80cf01ca045c3a08971129a0c940bd41178e420e6c3b387410d5e012c39084df010a02244b8894d15da19d4204891d093e146c5968117026204cc14d423792da0e744ab417b95da0bec20484a8819f056c39084df06ce021404480e500562b9437283bf05460604531849f0a3e34fc212854902f6157c06783bb138505ee2f1814f0e36338c0bd823687771d044b28aa312dd056e1b382a902b50e0e3e581e2855306a41548367186a0a14072874f0a960e0c37083130587317c52889c111c625b4161850d0a2228cc5784383993e0d9e1dd80e51be20eec68880890ece1c4443f808086c7365458c435b8ece1c3c3888c308687106420d83670a1d0a06271828084bb0df41e9825d06b10bd65f7808d14420df41e942bf8d2217c215ec37d14410aa60728ae5053e1b9470b808109c60d0c4e182818bce19f411ecb530e8e1c1a01cc2b90071039607285c30b8a325a0fdcc15148e2ee20d5c025167503963b4876b0b7e268c063802b0b7e08f40d481fb0bca344461a871705520efc15f85990b8610b4387850f01d6039432d87170e1e143c075830f035625b4140835a83f706a411e82f5018e0aa40fd85991a2216fc61a82bd13460efc0158d1106b7143c075802905ee238c14289c1127e106c197837b15de0b7402e8cc318160f440ca8b3a85a71a645fc82d30c110bd60638d1112d90aa615f85bf1346152c3a785990b7e0a1406386631a2230d447182a914a20b0e01489c112ae106c20c8b18857f16642df82bd8a1a268a154c89112e225a44a6850d0a1e106c07e874485030d042a2803f08b907ee2aa87230dc20aec61681fa847b1dac14085bf018e34444bb85e70e3e1b842e182bd04260efc1ef823d13a20afc49782a9112e252215fc0c704261b841ef85e70e3e18bc2df85c317a10af62df8d1112ee16644d685e712c214341ce840907ae19140fa8bc5125d0a0606385e70b7e1b846888599050225d4706840907ae1cc40fa88b312be0c9470e42818b7e0a044d142a99bd636aa140c0c70bce1c7c3708d110b32143420483d70e6219146ac81f5053a2d4c33e80630d321d240f8871b107e20e41658281168e2564499889712350a0648e8a3919a5093e19282f8847b2b4421441e586c625b20d4c02b1325056e6c689a8819f13cc4b340c7830e327a05ac6491975029e4c4854d139d010e69c89928057)) (q (ReplayFast.packedGroup 6 0x1c6443244e391c2218a26ac71305d912fe36e800a868f18b4118863681a7034c03f42cb89c601fa06dc9b3136e2bdc4dc408181b601fe03f808081070b2c1a340818106020400544a98a0e141426c8546892f1b5c36a800a8817179c64340738a1e143407f8073083d0f7658d876687af0d0460743d181c20f0629c849e87170cfc1c588350d250b963bf82c187ba13ba0abc349007a194c0ab8d610e260b2c704427b804a009c17e888c84ab0f04005417381120f2a0b4c7590e761ae44dc416184fe07c209ec423137a046639f89e0819f1ddc283403185920e3c0b48a7480432dcc4ca400b909a0034657800b0062033c1eb88c6801b00343f080cf118e35a42f3802100161cf439d8823103228d464b82d303de15ec1c88c1a801b35a4005884d13d2033c4638161095221140108bb9066e204c3f6817319f6046444d8255097e1cec2cc8819192e0a546498d070b4609ec366800d1532328409e826b18b909ee64b80cf118e179c00584d50e2220fa12ac00b019e231c6b485e7109a1d3c01886af07be13d208ccd69019e231c2f3800b109a1d3c01882e502321abc1ef84f282e717ac6b480cf118e179c005884d095200843a78031085e05cc44d82e502321abc1ef86310cc21a5c39d867b103211ac24b41199ad2002c39e84bf0e76208c2cc8119103105ce2178021177235a406788c70016204c3f683f102e61abc366800d0e7628a454c868f0d2205dc6874173895200842f58d69019e231c2f3800b109a1d3c01883df0c6220fc1e586610e261a5c39d84eb0cfa19ec40c856f08d631345c6825482c30e8c411839b075221f437387270629033e0678caf02c21d540b980cf097e32ba0b9c161019e1d4c6574161992e1dd400580cf195e1cec40c857b095221140108bb9001a1ae41e8413184f60b02010c021195e033e3b68c968043002c0b9800d026221f464b803113d221340108739019e0f7c46386b9097e1cf42cc873b10462064373816116fe332437541618af61d3c1e4800b006221341ef88c70d7212fc2cc8b490e9a1244350864a8043002c0b9813110fa325c25488450e9e086c01888130fda00844f4884d0d5e1bb4377873d097e179c393840b1046166439d816110521b9c40c832f062a15ec5a48dc10e9a136c3428051113505ce3ba8c968263325c09888c702e61dd46b54173875212a442283250016204c01086b9097e0bec39d819f0c22184c252850b040a1ea2098cc9702e604c46b4800b0e9e0bdc2f384f5907e1c4c279c73b103233cc24b44d580161cf425f88230b3211c437541318e9e0bdc1e584d500161abc30c861f0dda1cf425f88230b321cec098881889ab1d3c0058031109a18c470f86af0dda1c4438987250e7a12fc64988230b3216745bf86eb103105ce0058031109a05cc6b444c9871e2c9a25fc74f13d221340058d830eb21cec39c839b07522064067887d0dce2e34664831500ca1a7c2c2846b0e1e195c2ae8d96815f28bc20980ae82e7190c0b944a98ee6325a1ebc02b07ae0fdc39f80ce893f162c2804497801632bc39e882307961cec5c68818890314d42c58c0888e3018c1288b5288cf0ea417d875901d6166430884090a450a5629784250a4508fe14a826f047d118e1638a3688bb1c9428c81b31c0d116e597863288ab084431f87250bc62bd4704445397561402228c8df005623ea15ec37f0579113659589c888970dd41b781ad1a39110e5f984431bfd112656a89a0888f0ea44aa442989ea13e46cd41a3830a068c0e344238e721cec4db440197622eec4bc43c39a4601a20fcc68f03f10e760f6806885c7074c171426187ba107210ec5f10dfa1044130821d116d0db62d98c4086d30fe428343638e7627921adc7cd09dd0ab61e983d5055a19c218fc4ef133d0b0e034885516b509362e5802b0b9909062f1863d0c0508de3b989c8843f1c143a6420f89f205f460f849113ad07f62f18b8483f7065c0ca82fa83cb2b9c49541a9805606a46ae802b0e8225e20d4cd5d13c106364cf888f13a50606191891482cf07b4302416193d221340fd413d9a12039437d413399d20efc09e41118a5e10aa072c481088d033e005883280c3015c5a786fa80a32f7c028404b857207f461183d880571db43b4802b138d010e31484ae8057044403084df01ca010c0b08167168200ac23685e5186100ae0728061022205840b380870e42033c0158a831972119c610402b81ca0184088804302c2059c0c0804b09be3194390802b084212cc28a81330aca34546de87471512294c305834103a6112a0c0c0870e42137c213820f08ce2a0a0b3c4df1bf620f20b0c0430222018439080e502ce0da40b0416796820c7c42e41618222018439080e5010e137c0678181093e146c07581610a662fb44658a8d1b0e329a0b0c06101ca04440218181093e033c0b081670351060626f84b314e5058639084270dc63392021c11100c2039426f802b008611b4502818d167e15bc210816080870444030872101ca021c26f80cf0302010c0f2821f096632e4041421f9af227f20f2c043030201842f4821e8087044403080e5010e033c0218b4107862172021c1810222021c030872109be039402181a90842185c5a841a98e4200ac2a48db68087044403080430a662dda0c0c11100c2033c2138181197233520c0c0610222) (ReplayFast.packedGroup 6 0x12863248a6686530b44194444b906a0e5441a81ed010216721d8c08105e50ace03386a90f2900d601a82b3127900d601a894310da252448c802b073236bc49942b3855a2b5a01ac035055b1db449f403595ae24f401a8933120200ac04e894a806b24ec392886d129224644998dd1127a00ac4a5844b0732240436786d10bce2d7c01a89370a5e24fa01ac6af1192210c444803519c22dec1d882b303ea0c04204843b08720b442508479126a27ec15e82ac8da324f40158ad88d9f24f449d802b15b2137c015894b0bce36ec542444b92661d3c1cc8daf1286240439d873d15b224f449a85e70eb228c42cc893b09be2a44238825107220b4422546c781023182083c715020d1a8e2f38dba8d170b441b746838d7a3342333c90b0192264210cc72109f6199c10c800a8cf328640a146778e5216dc45d464b868232ca27dc5c709f518560ca83d48b5316cc2db800a8a4317042de800a88f71c942904467868a04341678b6486af1c3c5df42d3953e07e40f085f68577014c241847b0afe2f5c3c742878a6227d2110c6c71479077604085048353214418a40a9884a137c2d58dc280e70204247405180a2015e0d480a880a307745d8877312ee083c02b893500a225bc2f2823b05a501465d8857b00a21dcc4bb820f00ae24d45c4846b12ce088427583e107e21264266896480af259c39d832f00e50146028877312ed014602b876d12f22ec434c896f0d3e1a1410789670442014449a8009058e17c445384ec80a30cbc0284057892205b434c896f0d2e1a144a6877312ee0c943b689750bde17c44a688d1112225e4221820f0576378c1338967033e015c1f98a9a84430d5c42588d1044205dc2f985ef04d20a1c687422187c20fc41108935065e119a110c9650ade212c46887750eda25d44bc8bb10e7608840b684911b11088668785750d220adc40687030dfa201c110446780e60a1e39d81dd8eda25e2039cbdf109623444b5802b0af630fc143896f0a3a014468781e119be17ca028c02b187e15ec143896f12f22f7c468889117ce13ac0ee85f10d0a0b2c039883700a1041635c846680a32ec42bd873d0ee625dc5c489350e9e30fc19785a912de1dd44ba8bdf0d3a212c46888910e76014434781051a1e27dc07740738e7a0cbc3ba897517be1a7442588d111221cec5d885990bae16ac2e982bb12d22534287805101d61a3c0828d0f18160324514890500e62594325891c8b5315ec143c5e505a628ac60d420f8e7a1d3c61f8bb109b616044b685a90e9a083c30a85e505a60ffc14382eb0ba6127a30ac5810e9a0de426d86791bee19dc235832f0c2919e62c084db0b1a127c2e988368cef02ec6fb82dd08d618565c48934841f160426d8cf7188e330429c85dd041e159a2d4c58109b61a1434c86a112de16a42f783e1188e174c39742bb92da1dd41d48759057624d44b68bb10af61d3c61f832505ee25d45d083af0bce19e44b78da90d3a1afc1d4884b11a2224433b87d30fae18543c080f7032a1a8c2bf467985a6306c0e988248cef1ae41d48ce10f0210445738208857725b45d8857b0e9e30fc19282f710962344448877512ea110c5d081f70bce1abc35f82bb0d0a1a64248896f02da17c42f78de319c2099c1f084110e3a259c65f83f301ee2a6a339c2110e4e0b3c18a459d81060bca0f4c1e90fb5042e2db810b052901ce62d833103be2b9c50985f30d2207e41f5859d0f4e1fd4039457f8be217bc0ec857e8ce31cf44a644d181aa127a256c4d1095a16cc586466d8a622f3a025c32100950ab619a82ac843b014c10e420f8b02083a255c2d5095519ae2708dfc8b970b1c2e5466789b22b22330c02b14991576166855c87af0b1c1eb41598db22b7203fc15900fd057e0af807e81a3034403f40d581aa01fa055c0ab00fd02b6056807e813f027c03f4657866a334a327c3b9005602a2290c4e10a411936270883a8ae3138428d417b8ae205ea325c03d13f1191e2cf8cca8c8b1cf44b54399873224ca321c5e50e360b3e167807e8c6b22fc03f40b3816601fa315ca0b0c5517e6374807e8b5317e42d441118a3e0444292416582ca01fa171c74d0c160de4171462b80161b6c461436d8a5e0db2314c70f0e2e294a30dc0e11b39041e03f861b020e33e21ccc3a912950bae0c4827d05d60e62310cc99122d187e36f86e1001518664df861793861a1c4e245fd928e17f44a0415582aa2cc41b881b10a45043e1d1896a817302e403f402d821e00b2054cbdd12e61d0c4db403185920e3c5a28375015205f4018461591a2224403b45fd926e2a8c49c45db8bce2baa22dc45b0c59016602c809a8bab36fc23884b70a9d1736270809a8b9703741a082ee8b7700ac56041678d56059a2dcc5b90b75172625e824c873b0e7417645bb8b76002a2e2c2d11891170e0d9800a8b7f153c25b867c85a30b4403f45af8d9e1b4400545a995f230922cec79717ea32fa2c3c32b162d07f627081fc8b0b1aec5d686fa82e7021c0b9458389c2147a2bfc77f07d228822b6c2c906e9158e38a85618cfa12dc340455f8db62e42245c67d0d06122c23744e189c201fa2aec3b51a41155604380890791087634e86910439151667e83708a570dd41b781ad0795145657689b689f7172400540d981b201fa26ec4dd00fd117667c845d1b8513d62c48c6689e7))) (q (q (ReplayFast.packedGroup 6 0x8c45e802b1142009c33087431121008e01383271172008c0128029012e221462f889d17562294293812b110202a444a833b01762ba421c40a9959e22b405486068257009c2938677159e22b43938a4f06360434428800b059e0c541da8200812f2b3c456812b1922222404b8881068a2d941668200812f0c9c45c8097112a0cbc0138023004a00a4452843902520f8405d8227113a2de467b88a0844f235c013412b99620a6204bc097044e04ac1948a1911010ca644e83271172009c011802500520ce4452853516f204a445080bb18ed04ae04b889d159e22b41678027004600940148b65062e0d14440873b114a228429a85770a2604a40958599017606e421f85e0844f2b3c456864904221c9c31985e707c9025e56788ad004e32c450f4027864e22e456788ad0046009444c8329044e221421d88810672229414c8129077a1c9405d8889004e2234108848f067e0b1c6488c9d115204542058895084a0ecc63187090b66125c7054027864e22e419488bd004e009404b443b844e221419488bd064e22e456788ad004e009414c8467111a025e1d480968817008c0148bfc87cb1ce4458422785320c9c45c8337159e22b40138023044e074c1f2888918de2b1c61588b487cb0ca445e820107ca22340118027044e074c19488bd004a102c1eb8881022e04a2205cacf115a1c941da83b70016109c65884e10a4a16f430343e5804e009417e43bd8046009463e43b389c2280a194c76d11490c9e3b988a4863716cc336422989c229da100c73d1121040e31e85e3084a299422b84b109c2117204ac3bd02be0dc2049c085010e0dbc295409180ce234a008c02f0022313c01d408f805e004401187f6805f00bc31d406f8e2a2f02036c53909a10116225850507fe00242ce402f805e01145f7404780fe01a2017c02f11f61db4471402f805e0ea4466402f812623cc471802f008d01262108570808b0114471402f805e31b2022c045064a2332022c04506722302022c317008a0cbc464402f8d5e00bc462808f012a1acc35c88ef11d6084439385e70c6e299c204864908762352022c04909ba0112035c65308c5012601788c5058e0244022c0d30089011e3b688fa808b00bc462806f00da01ac0248045008e123c6f6810311b21c3446a41038a8200f433c409181c21dec0f38c56805f024c048806b00da011c0378045009200bc18d88e481271dd4471409191f602443b588f281230c9c47b806b00da011c0378045009200bc4728093011e0cdc08182290402232419388f7066e2fac0e982c7064e23dc19b808f0122349c1bc82f305da02ec1a084d482070c9c47b833700d601b4023806f008a012401788e50126024404a8beb03be1c0459981031a4e0f64358837b0d2a0ecc3f5881c864f16fc035806d008e01bc0228049005e23943b8831b91e61ae4636420184022332081c06b00da011c0378045009200bc4728093011e0c6c081402f8816232419383e50e32011c037804900da0114035802f1bde024c04a845111e631ac3808d270d660dec47d832911a111461f2876b0eea314416888d088170f9401782c900ad0c9e1f2863b06620c9c46482c711990f9631d83e503a60cdc5f543e588a2232443688f70662011c037804900da0114035802f1bde086c049808f012a102c31788f318d6178c31e88d5045207d421d8c8108120f8430486850dfe1abc35983e519b5102e20588f30c5f0cc4023806f009201b4022806b185637b40ef8bea88170cc463585e3081516fe3b488fa88a318ec19b85bf0176011c037804900da0114035802f1bde023c048812d118219041768341119a2fbc1d4873f08a116fe19b870a89ab04b4460440b812602545f581d316b218121f2c71f11f50d762f386f6805f00bc47385e70c721a6430183e106ba08ec349856f089613ac46c423b97f208ec0b386990c062a4c1f284871ae620d45c4423b946a08ea1aec21b0c7200bc473886d0bce1a643018bf90b7e222c2a5802b0cfa1a0422886cd090e1cf43bc88d10af60b441ae8b8c805f18ec396840b11e617ac31c85e70436024c04783371a4e0de4636802f17d608a435781d303ea18bc389872709aa0bcc069835088171dc447b876b11f60cdc31c8093011e024411483d903ea0ea4205872711991c361f88c808c7318e431dc8f70ee6238a31cc3370c72086c0178beb03a618ec041870b85e619061bc8d268c7702ec5f5808f0c72086c0178047009201ac036806f008a37b4048812d1182038446c80d7012602542a688d50c821c0c47946398c7a235431c863b11e6179c049808f012a2fac21e81d307c22d64304463b8c760cdc47b47098bce18dc65183108c0f1cec450454f80d2162452f40a98a5e02a2267c24b0a9d09b601585e30e1215ec3bc8639099e09b43034709805608da136c02b0b02267c2b7826c8b2f137422585968e0f038c42a42bf89b604f201cc1df06620afc3cb879100711c16393810d062a084c005853109c219da2dfc5e517f21a6444586030a9f16fc34043e58bca2fe434c8a930c06153c1fd808907ca1ba237bc6cd0cf91bb606988aa8dd709cc33f46e98cfa1a0425b846e86df0dbc1db83b500151b9e04480850b9d1b5e38b808111551b564dc86b3136d0d6e1ad85f28da723d44ed443f887e141a368c64915151b3e2cd859f0f45) (ReplayFast.packedGroup 6 0xcc0e981b506a602b40a041b58682296c0738b448097054c07e804b137103f637589bb064a0cdc19789551246327449e404b8c1a06cc4d0800d0b321cf439c896b136e06d44c8850d0a1e10243968955088e0ebc0fb8a3101fa1edc68383e5065233843ea87c503ea012c0df8631124608241ec863f039a1bd42f889b2836b1cf44b585e7036626846e085d312aa111c24f8a3101aa242a0d9c7750b6a26f432289b90b6a26f42d481530366255439482cd036a0c5412f8253005106d60fa821314d226d20d9c5b5137a0ea42d985a9001a16640fb81b504a61b520a9c00d0b320e6c0a98089053e1dd43b289bd036625540dac1f702d21b544da85e7091506ce1da864482a706d41cd85b907ee2d2c1e584b50972054c0c9c7751371054e1668355001a1664378815301b71bac4dd8317066e0cbc19c8923127a242c1c782ed03a607ac0f387db1a5e036a0a9c6f10dd626ec4de885b0e7205a44db89b507be179c0fa82110cf6248c34284910d322ccc5e4816d13661a9c2f78ae708f20e22006c4bd06b20032095c93d014625aa006c6eb13761d842e889bd0802108c0068325066e0cbc19c8955124624f448582cd1ae900363b08775137226f42118401097a1abc2cc81f712aa0b34095819302a61bbc00689230bce06bc0d98b3114b6101c18a83790e9224f431182db0c0a077c4d9412b8e521c9c494812a86b30a9c0da800a82bf2b8c374404784a609440af800b08d2011a18dc5a90cd9055e32981eb0ebe118c0ab42f981f6115a172c3a708150a9620882f884db36543098611039a115c2288c1714c102f616682f71246199c1a28381172a26844da86b90c26301405e425f9ab60dda0c9c2cd054a15746ad831482a71bc416684bd027a054c37786e70aba356c6eb4153897a084436e85c3062902f60e686b081470d54051810f137a1db44d840a38dd626ec55781d3065e0dec16e826d06aa34b41ea83d31786248c158874100ae02f44d985e517f21a641a5863f0ca626d44bf80a3099e0d62051c16f0326028c0a987bf0f760ca42b88a3c817b06e40b7837b10b6076405e825f06b2064c05181530f7a1efc3dc843f064e07e41f485ee817b1bac4dd80bb065e216c3ef87dd0fa20c6c0fc85ef07e60fa41f78991087e25fc05080bd154a242c4aa853b0e1109b61aa826d08010b0638086fd04d211f413d426d8ed626e206cc32515721172030c07900c102de4ed802b1369008e0d0850e80070364217899f0006008c136863d0bc61c9460e842509be18cc15285210a4a232c2b3402392c6245c4d780f51296032411b89e7016e18345658c8f150e03b428881a107ca1fe4160841e8007252c06c899f122e032411b89e712c602dc43b860d085e26f41fe89af01ea2a1c1848c8f01da1444011840b0ff2107c001800505c90ff631e85e30e4a3074212863303ea0a9417e80eb139222bc14a436192c225444998903196a253206cc63d0bc613741fe836114de215441a80d90a091e0e5d5851101ea24323bfc4dd09fa14041fc80d900d118e626e86388efb137404080448ef701dc3f447738eda255a3b8c5e71075165e1ff85968edf0e9c0fd83d4832f0f4c0cb83da8ed309ec698475f81a6339a3aec7f1183607a45fc474584d6056a0e0c945019224420a2c0a105f504260e08109028917f62fe89448e6f24ac3428a988e672ecc27d473189c22902397c33b10111cb62f38dc08e3b05c402ac4c700aa202210ac29d042915fe06180cb0afd1c4e59b86f30a9917562ea8cfe832b0654287470d81aa1402198c331162d1c2e51189c484ef0d1450c8310848f091413b82468e130d145c345378a6204341eb87b30a462d5429b46ff8be2074c1d846f78d7e102a375c77313611b3e27085248d9b0224042824c8d630f943ea820687930f2436f825482270b3c08946838dd62c6a1e4c929079119e618d881b0d29198626c8c388c830b1c325463b8692337231cc0810a0118be07083490a7600f453e8b6d028518ae2ad814084ab0efc12a4627877a31c2303c2eb0c11173e1fc8c3a86af36ac39183570ece0c5419f8627042d053e393814e8b7f184c4ed459d95b6115c308457f8876089a2bbc3bd044d00e655485f2805f00bc01c4023804600bc36742bb804600bc15d42d3805e0b4a2b8c023005e1a0a2afc02f004615fa10ec02f04390b9601182e4857b00bc15e41f9805e07e2057c02f015d0bfe017802305fd1356011802f197d0d0e01783428537008c017829a85eb008c17a407b804600bc03d404b805e008c02540ef805e008c07742a380460a8a268c02f13fd06ae01781aa800f008c00344bf805e2f4a258c02f1af50236011802f011902c601780230161125e0178d0e880b00bc011840488cf00bc01187a8829b008c017814c88bb00bc0118a9a871300bc1c4405f804600bc02f41cf805e008c0e74457805e23b2228c0230efd10fe01187828877008c50d440b804600bc4fd43e5804600bc3d143bd805e008c3cf433b804600bc3c54329804600bc3cc4077804600bc03b4327805e1e2218dc02f0f3501560178054853300bc3cb427b805e2882113c02f153d080601788e8825712f42e740a98c92179c31540978e4a157c25f402581060092014c739136d009e3a18978804b034c1774023864e22e4011888d064a09ea011c299114a)) (q (ReplayFast.packedGroup 6 0x242c073805f14b60e6c3a280d90be216141528383081503660c986850d0e1a4c4db80bf84a21f6a056c1d303ce17c43ed820a80fb001c0c980010e1e1c542f280ad0a35017e0dd80f1024d0076025800700020ecc4bf805f13660fc453d876d02fa0074025405f83d618fc3b68bf90279001e087893d00be26cc3b689bd000e11d4004804b0e72057c4db405f800e012c0c9868f1589001e37589bb021e24f406e8007066e248c192895500be1a144d985f103a61d246af400780be1a1437589bb009626840c980dd1366043c49e800710b6341c03080bf124601f42f881d304ce125c06c84ed0f0a255205fc04b1342064c06e805f0d0a01840038d071366216c59980bd8be21534133805480fb2684003810f127a0cfc1a480bd12a9017e06d804b1342064c06e89b3021e001c42d8d07033a15bc3ed84eb09da096c1f5827b05321f0c3d7817912460ae41ec807d017e049402f822a82f3012c4d0856f09da02ec087893d0fb60e542c7817903ce357c6a9895515aa2a944b5419d821e24f43b6817d8d2610020bcc56f0fb613b41ca80bb0c75036e37589bb021e24f40c986f1064a255416380db028725ac3b6873d13790376087893d0dd626ec0258143062e0c9419b833912aa248c485848f03d61d7c05d80dd10aa21843044143821e24f43b689bd000e012c4d0819310b61edc39c8d07136e1a642f28143011a0f4c1bc815f983615bc3ed84eb07c20daa0a1c22308021abc34984710fb5043e00386eb1376012c4d0819310b60cbc6838179021e26cc0af858f0d521db43a689bd06f21edc1ea83d3011a16940ca410f82f2043c4aa86eb13760cbc02580070326268468380a309ce216c34e8227092e13ac2768a97039e0fc405d866715ee25fc01787a50a82248c3db83450e1200f40a181b901d60f6428785a5011905e6025847502be14744d9415f814625ac3f8876d137a1ce44db8c1b0d3217942c8815e821f1bac4dd832f0096001c0c989a11a0e372460b831d021e34240be81470f821db44de87b7077a0ac40bc417d8dd626ec0c980a312d6043c23a87f10096268419780071a5a372407d8c171a0e0f646d082b912461db44de87b70e72102c4db817d18361a642f285d50fb505f642d89b30d1e157a087c04b0dd626ec0c989a1065e001c696831d182e341c42d827b0f8606fc1ec808d0f6e003205eca311215008e0ce8022800f0e6c3b689bd088e043c16680070fb62dfc09e400782fa24f43b689bd021e0eb41d584470096064c0d5885b03c20de43a483910fe20e4c23a8007136602f434e80df00df125c077400788ea012c4d080070bc63704037863f0c7a0acc4bf83e117c613ac0bb840b0ffe15d2003c5eb08ea24f40c98001136a1ae46ca81ef0572315465083db098206e42f08a790096216c4bf854112162ad45b5800683df24f4025819309ce248c2d0897f07f6133432982e30cce1504230406f8bc61c9c30282c303de084403741e18eda1d3434280bd183604f205ec17d127a1db44de810f075a0eac22381ab073602f44d941b39a121c0a0bec76d137a043c1d683ab088e012c0c9839b0de20e3c52d81b30e9a1a140f089b5193a248c54c86d50d32365c0b0817d16890786342804b0326268435c80610df60ef4684880114f2131a0d9c56f0fb613b405d838c83571bac4dd81930de20c941978955127a1db416389bd01b6043a077c0ef09d9037e0bb80cb0bda0b7a05ec04b03262684273885b00c217c41de81df017a037a0c5c4e10cd905be5ef851d02a6007c27681cf01de17c41c284be803f13a400f849682a713ac2f981e1092d037e276801f09de11fc5ef8226815b102428a404b801a1cf44b580df12aa1d3c4c880ad136a04f4166804a815b02b44bf89910eea26e42c580df12aa1ae45368a790812268429387290cd63182095c2b917ae077c5888b3281bf26442c58739136e05bc49e80df092204aa06fc153132205bc49e80e311ae26842c580ad01be0274485416f8dd626ec1d48193064a054c4d98739136e26442c586f105ee02b4000885b01461a746e4896b01d6047c6cb80df0892149c0828c610a4626d4213818a81bf019429c80df0465047e6e483790fe20f5416e876f08ea047c0b7876882a71bac4dd83251322054c49e80a312d61ce42c589b70bca1a6460d83790fe20b6c1ff89f082a726442c58739136e1a64095c693176103f637589bb12aa0c9422386b903ee184417d81050a162682056c991015a14d407e812b0b121dfa095c06700c6162c6cb8b89072204aa07ec0ad0d42162429a877e815b1db409e404b89ba176a000c775000200363b689bc800326e42cc800d136a1ae40fb895505ee00344da81b3134216644dc86b914f225fc3a7815300962644308850f0802106c07586130d92088c166833b03ea036c404830b015a000460586b109da13bc650847f098d02b620d841905ee216c0d58457040207344918ae1067e24f2025c1530b1614d41678739136e2ec45bf877e801b26e40d989a102a600342cc804b0e2a1c4438c80ad0a1a03f4204893d0c5a18dc1a3823505da0e3c5d840fd8a1a143c20480eb0c5a18dc3f781f50eae2552056c7190e221c540a980fd0dd606cc4d0800d0b32248c15c873d0e7225ac4db86f909ba174c2eb850d0a1e1024075863703ea08545638225061e) (ReplayFast.packedGroup 6 0xc3c19f8216808f1db427d84e10e461d9c12a883d1962149457984210966088434183dd0116034c31d402d808e193c016409984aa1c8c1d7842719621b3a016c76d008e00b43b58618804300844cd402d855a0b1c391802d0682364a016c2ad0d0a1db459184dd005a09041fd83e1171215bc6cf402d855a1a143b582c70eda2c8c2f18c9d0e4602cc01681430ece0cc428b81f5061e0c5c4c08925138a0264486402d855a1c8c3428b230bc60b1c05986e50dc6002c311802d062902ce26e82c70c062a24059874d05ce0c3a048c2c7068228645b2817c80871c8c1d78c950ece2b94021800a808f0ab434286d90bce02441dc804714b502462f386d90cfa056439182c703161c6c398846b04aa04cc23080911bd511ae2f386d90cfa056439184b518d211a457e8b890c6a018c2dd436f89c2236a190c6030c12194c44540e981d2097c19082c282fb178c0be423f8dfa11f438040498a5e16a4024800a809f150401e845919121334265823f0fe20dba026c04f009909e60338278808b1374022446380c61a6a230c54b08dd115e2a5847282d7152c0b540018ad60002229c567000105960b2800082bb0574000416382c60002224c5810001111e2e08000887f16c400044238b5a000220fc5ab0001106e2be8000883315ec00044078af20002200c46d00010ff62de800087ef11ac00042cb859600021e4c4df0001087626d8000809b013410e42c1802a0b02153c2a707910fd625684d6864714d42a740458896011202fc32300bd044e39481128027004c2bf4277859e09da1f4c01709a906062e3818080970d04025423b8bca08ea035c33f00d5025e2f3809686df0b341b7421989b208621efc5e30dad055e1a48156879f164c2e743c796fa07821e1cd7101f90ebe38f8732873b2f9414f438d976a0b0a1c1c4e1050d084601e864904210e062b28000848f15a4000421184220b3c368824710920f1a1b5c4e10cda16a410682cf0e5204341a2831086cb1ce414f414b81c6052a1b0c86d06c104e6436813886b321b425442c590da0b121a9c86d06c9060e436818286a321b42a9434f90da358a1a3c86d16510cee4368920866321b466d42af90da0aba17cc86d06a10b8e4368352858721b449742bb90da21ca152c86d0ef10a7e43689de84cf21b41a7425f90da258211bc86d13c508d6436898a846721b42a3422990da26b2110c86d0a910856436899c841721b44a4420590da2452100c86d0e5507be436865e83c321b44ec41b990da19620d5c86d13a10676436865a8327179c215402b8e421364015833f058e32c404080b9061e0bbc0d68cd6830310842998b0e8297140428285290eed03064368bed0302258201cc2050406064c17c841b08320cec1de87f310121f2426386fb04ca07e401c814b07ea03040524193818e1672023c67d008e19ea0c5c02b000105f638b86ec82f303f40158743000104f638b813c82eb094434541698c3e34720a1c62501660c5209ec66f00fe0dd2093c08d06320f6c6d083850aed04464368976821f020402240fd846e279a078c8350efd03762ff86810cfa14ac25b836e81b3077c573833105b605d40fc40a38be21e8426a408b86821f1a022c505008a0ffc3008b8880fb14a4229404b858e00242e583c280630d0416380090b960e7200ec71508960ffc0ee400d81161fba003c0e11aa100064d8876d0dd626ec025800d127a0cbc00384e7000200744aa803101b226d403e818b014606e4485866717f50366018800700020eca03ec07d000e00c429789bd003a25540c9804b001a24f4000885b0d72062c4858a97156a15bc23f85e1092e130413240a38a5e1ca42c1407d8dd626ec006893d00ba012a018c00d127a012c37589bb006201761978bde8063012c4bf8193001a24f4051896b003a255416680070e52216c01489b300fa036418a805d006103661cd803080531a74014405d8dd626ec025800d127a0cbc00384e701d604344858667079e017203ec193001a24f4051896b003a255416689bd000e1bc40fa807d0daa184c0fe89b480fb1ca4114403192fe1bac4dd800d127a028c4b5801d12aa0b340038729137a012c197885b0e7234b44db802900f900764de86eb1376064c025800d127a0cbc00385090de20bdc1d48d2d17be0bec00e89b501fa0d9c0b4852f033e25fc1108466803b012c006893d014625ac003800110b60ecc4bf8029003a26ca014c3f1156a13bc27580c30576125a00ec2d103f9003637589bb003a248c19b803112aa00a400689b50eda26f42238a0080fb08a44d940298eda1002006c07d0052003203ec00700b31c9406c4031803a248c0c9800700021db44de8401071e14dc01889b301ba26d435c8a990d0a1a4c2c887db0bb207b403e805881bb1db40038401137a036c0144031803a248c3b68401137a064c00386f1006226d406d89b70daa375206dc72901b313843b84031803a248c3b68401071e26f41638193000e1ae45368a9908121a1434380d90d2626dc1b785630bb2376200ec0070096139c000801d006207ac3b680db058e0cfc394818b1abe022c279838f061e155408840db832600744da80310eda26f407e8739136e100434c85d90d2500c64d98143003a26d410d82d50dd626ec0c9804b09ce0b241c780ad168a00c46af82ed017625544f68349018e)))) (q (q (q (ReplayFast.packedGroup 6 0x162c64d844881170b1c04582f303a617c44df41298e76046204fc2f303ce0b12007c00f1836027c3b68179013e1db4296812909ba0d42094c00f1836095a067c2c705e602ae177833f02c1027e007808598361d3434b82a51b2e038c03284dd0b19003e007876d0e9a02141638641013e20542fd835900e60b1c26c80430e4602aa04fc4dd058e21ec2fd8350810b021402b4091813e11aa042c00f0e9a0b2404284d90122205204fc9c3130227144e08aed08621f9a042c00f0e9a1dac039876d0056027c3428133017626fc0428afb06a102165d5898112ae2434235878301ea10ca02fc48d07e9003e007874d041a1a14163805f0dfe274a02fc73b043a1d34106877703b9003e0d1808500561d343ba8685041a033c117896313a6245c43b898d13ca353c4f089af01ea0fbc57b8aa503a625e45a280bb001e04a402f81bd086a1bec38186b50119033e0708539019d08be6dc8426841b1c1c02241a380e61d34342820d13a617bc2f883e103a6068a106c4dd010a01cc3a682a509ca0d44629820c810b021411784d90a4e09de27e82578eee1d32117c8d701c62f32042c07309b21d341528685010a13941f08c530392083602b873b077d07262f789d283470214152835117521392042c4d90a0a13f407185270419011e1638731010a011a0bcc74d1b2e1ddc0718358803b00241c784dd0d520ffc00e86070a09052e1c7805682671ddc1ac41138a6a18e2087c5d318a60e02086c4d9029501fe1c782c9012a365c0e480e300fe063a04fc0e10592044c003827903e102462fd81dc80e7112c26e810e80570c5c0bc82c70122027c2c9813309ba00ac040810c80570c5c0bc85f900e604cc145817903460ee401541a3845e068a126c5af16e108be03981330516024404f806502f20e2c106c4e50549068e03981330672188209fc73b122d043608682330a0104ce0488593013e01940bc82c7062e186c07081330c8214b410684dd0a0a121c50c80b9034604fc117827706161c8c6cd855502d609341c04245866e24c2106c0910b2e05e416380e1062e22aa04fc09f09ba0f4208ec73b1b09027e039809f0672047204fc09100ca019c18b817900e60a2c26e83230082027c3ba82c7157e1df402081b90492091410684fe823b01cc14584dd013e0e3c2c581d305d607ac2828b61121d027e3ba858b012201940398179058e0c5c32082ed1b2e074c1ce828b03d60ce44898af7121d02460398179058e0c5c004864105de0bb4071806903ce0a2a039c17900e6095c30d864104fa07c412b80e102f2190430d827d106a1984114839702660474039809101d60b1c17b82d5043618bc26e833d0fca1e9c04f80b901fe06440b5818b0781095e18b8179040a0cd416184dd07ce20d41638081021a140412b818b0eda0bc41194249808206e41244369858e137443d4257866a0b0c0bc807304ae08a424784a884af03f40bc847d00e7095c102833500e60b0a048c17901220f7c1618335040a186c07086410a7609f4004883506d10f7e18b817901220b1c1f3883509ba0204086c2ef0a0a0fe4004409182f20b1c11a810d07be0b0c26e887b08523044048822916060782214c179021a062c21483df058605e41f388350c721db411943df82f2086c19a82050c36228c320410d82f20b1c18b848b04521ca426c848f0e3612a416183df0c520cd408682048953112426c81790e520b1c18b80810a0a314c6588381062208340d6448f82f210a604082f189b20b1c18b82f105de09f41c78397106a140428285f9196210a40b580b8891703f423ec73b0783020410e84490a1203f40bc82c7062e0bbc13c85010a0a0e3c0048c53092a00041c081af0ba617243668c1306c905e623e80c1062e0f04088848b02f111f606084dd07a211f2245c0c1062e0f04244831701820f0414e4489864a19c223ec32512ad0f061c78a16824b02ec09283c1122d11e6498888b163a328215ac6f10cc61ad46c282b50df632844e98685084224c2239c1bd011911be10e846d183e00042298487198111b610e85010a0a174c243838085cb0e94172446b93861c2c4df44638d5a118a055c0ab0d19118e03488350a0206243a643739c16369a0e8c00103a20dca22ac3271019109e39c853c8843178c584441b9c2a002c165843f0701101e200846305d10ff636086f687bb19ec1fb806881a30574068818e85d30ba4165840108460e021dfc15d00010ebe36989e4829f053c7058454855b106415643578e522c4c6f3830e8663059422943158e760872174c407083601a2173c4190d250a7e17782f303d60be204cc29f06ca03f439f818a8087026402142ad85960e0214ec73d0221095e2cb803084ab13845c142218ada312412b4217871e29d452d80e705de0bcc19f87aa81af032419680d715c106b622383fd001505f60d7816a82b30e046f2800082870d9407e4133859a0e3c3254113871e0b2429f408b8eda1862016c02d055a04cc34280850e46022a042c723077e23f40428089058e062c37084e11962044c18a829d14ea19fc2308065091205ac3a682e9017104ce3b5802d055a1a140c580470eda185c059c73f1399022e16384e10d19011e27d8723058e062c02384d9010232c405c83570a4a06b412a83b90ec612cc0b5806307b9011e39182c7008e187c3b184af022a) (ReplayFast.packedGroup 6 0x19e2c585df0bba174c033403590be0f0c4f289af122e276c02383091a321dec01a40678e9a0e4c3f88c1f09f231fc2ae8dcf08d2002c1db81b68083005c0008007003a162c342849108ca010460f850507c206f2020c6850e5a2b5c166855d06e204c40f9813d0e3604fc1b183050666092439d898d0122274a00ec58b008a01f46cb4017800e162c00b8041003a0afc641401780ae001c000858b059a0afc033874d0bba011456c801d002e0f84282832f0e9a1fc423a8379000e307c27c8dcf08ae022424d8ca7073600d2033c3c50002162c0038749001d00d61b18085027d003e166800f00ce12542828c1f0a89003e166806904ea0dd460f858c80031db42c580010a72137438640018eea001c01a800f0a6a001c09c858b0002235c02180bb00fe018c39d8087129501fe61e8c3b07c20072015c7f105a2118c655874c8003020400785350b160004031802a80031cec000406380c60e4407840639b2e018c07840018102003c29a858b000e087424f8c1f0002114c200843f001601fc02285c48103003c29a8007025201062c5821d09fa127c60f817c801f1dd4003800f006b060c07e80350e76010a01ac0070416097c102831d0451003e2c5800f0102022c26c88d70a4e13f401a8c1b0bca1a641ff818900d209cc340856108c100d626c84fd01760104003826701260de42018b35169a1a8c0dc8297095600d2049c4d904ed024609589308117020400780070272162c2fa808b18360de439d894b122e26344b189af1596322c07a804705fa323417287e308a1022e00381390bea003c045873b1296274c48b89e512c626bc0158acb0d3a0c2402380f5074a1fc41de8ab108ea089a045c0070102198c007858b1b2e1d340b686850e7604e44a589d3122e26344f28963135e2b2c34e8b050612011c1d2845d05fe131437d4087979625e2040c129001f001c2c58043001e02040438c1a8103001c0218081010f011403f4081801e001c021858b1b2e01f403fc20f005501f610e83bf02ba314c6608452801f001c007804500ad003e00780070086162c3a68855005a05746ae802a805b0874229817d1981003e0038043001e00b4022c58b08de1fc2007c0070086162c3a6800f005b110c0158739005a26a2021c21d0b16235c20f8c1f08a5003e6d1800f126e253c483898d01ea3662007c03f08de1ab412d83c50d0a087409c800f005a0e6c1cc81d1183e33b40878500805b00b401fc945122225744f080f5069a3362007c4e3001e00b639c8aca801f0e642a183cd070e1bf438187530d6a13144b1827b05c9001e003876d00e5001e00380090b26003c296802d072a0e3c01f82a502d61a7c2c9821d07ee0e0400086cd035e16bc609402d800e00242c9800f0a7218e200ec73b1a9d003e00380090b26007416a8045058e003c0c5876b0eda01f41e7802d0102010c048407d800e00242c9800f008a01f41fc81dd0e2a0da203ec007001e1db403e400f80fe003c0bc407f800e002403f83f90b260e3c10e850502b20fdc02b407f800e011403f808b0296020639484d9058e0e5c1c780810e3632c404380b88117001c1c78009072a0114163808b00fe015c39484d90d4a164c1fb83811962111c0d6824d1a8637d203fc00f00fd022e152800f800e0e3c0b5800f000d02161e983d5037611ca023c73b131a26bc207859b0a19003e1c7800f00ad0116022804700e501fe003807d8012164c119863880e7326c0c540478eda01160228179008a00fc152800700120e3c2c98379043a0fdc1c08001035e0524126824b0cb90116003803f001e00242c9838f0d8e1cec015c9170056258a007c0090b260e3c10e83f702b2003a01fc14b000d00ae4bc8a3f135d003e2c9846c800f00ac0078073007e0384320853b01060114179800703a61eac023818b0ed61db403e88350b2a164c26e87470a060f8403f8181043211845d7407f831601fc3a185f312dd01fe04a856d038e046c0a085f30066273c493861d045501f601f80e1008a003c04180470eda0bcc0e9853b0e9a141c34283e10bee26fa023c03f0106001c03980e1008a0bcc3d5864100fa162c22488350b261d1c152809306ba1cec512403f80e6003c03f858b106a164c26e844b0e8e02141638d490bb600fc045876b008e06741d882710166027c1a984f708bd027e21684b3013d02ce2698485013f1b7c33f408b80fe162c0bc8448810b058403fc0730e9a365c60d80e3019e01f43b680731b2e038c3a68685183600ac03f84dd021a14143b983e101060bcc0e985f7121e26941408a3080fb0214039c00f00fa062c039808b01c214ec041853f03a6137428183e10be602ca045c07d0eda01cc3b580810116020403e80730ed6003c09984dd0e9a14141fc809f0d5901f6007807d01c214ec041853f00e6074c0c9844909ba044c281419380fa003c041853f03a60384039853b14fa141c10e811387c21cec692407d80fa1124007811302f101f6040800f0326142403e4193801e02040c980730e9a087c62680cf034506f639d81c88347137428085050882020c17982ef05f208b431882010d19064e08982a482fb00045ea845282f31cec4e441138b16044a0b5c73b004d024e1648b7f04a2024c0b984610499021e0be816b0a4a021c0c941618102112c099c835013f020c04f400f801e)) (q (ReplayFast.packedGroup 6 0xa4062843f0846252c1c9815d1afa002a028c05101650036163833f03d60032053c7290792190a028c04301260142043c05f0d25014602883a3014e010c000808712ce25bc0898964810f022c04340d58fb6107c1e4806708a60fdc0ae8068813b1ca436e86db06ae002c38282e3022a2a82043c3a907560e8c1d6839b0ea6021c04e896f12d2212c0868964813b000404e80d5109e260c4be894f0e76106405c89851466038449b832f021f2f7c079c51d01e90386166838f042e172c6cb40d5813a043c1668b7f0fb6044c39d80f301731b7436d80e101a9027604e894f0e760b345bf804105d2059421f855d001502760878113134a2f8c39d83bd0172168404e41138e760052087c95912a6211c086c3f117c605dc071c3bd03f20a8a043c00112f6263c6f08a790e76021c4cb80410dba1b6c070c43f001502762f3885f139626141f8854d02ee07e2043c98f12ce25444cb8727059a179c05c8b79153a102407582af061d01460218051012602ca028c09d00a21cf43ac80e112dd014602180a7013a038c086873d0eb21cec0438050821b1cf439d851d00a2106400a884f12fa1edc11180f502da341c248832f0d2624da07ac2a3011a1a44078c0550e01005628e83f11452153450981770aea1a4400a8454810f166404340e3800237843ac80e18e76166402040d58dba1b6c0058163048e0fdc3348b9e813b010c04e80d1811602ca067c6f50a9902de0fc809f898e0234381409d8002010c05380b70d721abc04e809f1396179c39d80b91c21027e02180a7000202dc04e86b90d5e027c059c73d00a1027e39d809f0172179c4c2409d8002027406780b31c21033e33880d11aed02ce1fe8a4509120fc43ff84eb0e76341c28e8574813b1ae435780cf139626944ac85e70e7611c420c80c507260274059890e819f033c04f897d01a2253a04fc73b07e229ac275851d1426027c2a640d18b4a332a067c6c10d7e0ff41de80d1109e253c1928d070a3a033a068c0d1062e04e41c782c90eb503461de8a6b1a0e07e42a640b7816e378435786b9132e179c4a8873b0171033e0fc815b04f5031624883dc81730b34020843f0846002c12983b50df102de05b808b1bc102de35c89970d5e263c39d8de10832179c020843f08460274005890904a606945a984650167070c06840a79c1e000402180931312266c43789cf07e21cec514851d1426029c04fc17704d2125a04ac04b0b1e34ba049c73b0123179434c84070832021420d83f70fe1022e39d8089883e021e20c83c900ce114c1fb815d0fe2365a021c04300ad021620c874c8103167c0ca407d85962c82033c41f08320f241c04043808601f44f0873b00cd01f639f807c80ff0f5c10b407d8086019e20f804188320102021c14300ce010c000807d12960f0c4f0873f13c227944c6807f1b0a26bc4cf8877010201b44b1408180ba2ae40408c290552049c13d84970479020635b866506520f9403d87c50f222af40df812707da34245998c1880ff26bc4c6840f098610dc1f082b480fb1cec03e8b570d861ce44c38a7913a901f602185e30002019c20c8ad90e720cbc435898713ba26644d4805d00fa1d341bc87f105b611d40e986090c0a0f8431f84eb1256237424b407d8002266402e8be3065e106434288550e9201b40ae834d12ba00fc6968ab9198a070c6f7818f07da2b0a036c2cb0101019e021806713c21cfc031c38f00c500d601a82e680cf0e3c021873b00c70b9c355885502ba124a02fc7db148607b408b40438002010c0a185fd065e017c39d8739147627344c389dd13322f7c014405f831a353a021c001008615bc20c8dc50e760632022c0e714a9010e000844f071e1d3434285ef031a1ce44c3854d133101061658330805b1abc53c4017873e31ea003c38703f10006000807300022724003829d000e083a007c7251705001e0c380018eda1dd400788d701aa003c46b858b0a4e136427e80010cee1ca400381c5002e120402f82cf0bc229dc2d485b3005a10ac335402d8e52178c109814f05c60c44186851906e5005e0038001001e235c29384d90cee071400b80430176001c39d807c80570ce4652401791ae307c2c5852709b213f433b8729059a005c04d805f0806178403285a918fe19ac1da855d035217a2007c4dd001d00761a28210801f003c00380170676003c29a849f000e005c05d807e802f162c29a849f0902035427e83f900c6307c015400f802e03f418a8007002e03f4000829d01fa162c00780850e7600b2007c06d01fa1cec2c58045003a1d341e2800e802f13742c5808500ce01040448001002e021c2f2858b1492306c1bc8007129621dc1e189e5135e263448b80b719da104c16e83e1018a10e421b81250242130c26283d507b6144c0d0808c8113019c107408780ae019e2c58067010b14e438640678002005c040858b000e00b408e869918360e443f8839307fe13d403385048103178c6e0402d8b16011460d874d005a00d60ae8854802f13740368035002e0874020c20f004d005e0038035002e2d342018040802f005c2c58d9700ca020405d858c810300d4003807f841e01f64a583c3010d010601a858b000e01f44a583c3008225e203ec035041d01061bd8cec806b13740038017003a0d5400082f70b161cb4020874d06f21fc423a873b0069) (ReplayFast.packedGroup 6 0x6d42a1834d12361acc54c401b871e0b243ed801b01a60112028c685000235340218b5714d6014439c87b7139a24ac19b8b331a0e342405e40518caa2a6448f4047900202da021c38f059200040218045168a088439d816480870b240698d50806f0b241c78693017e0372006c037001a03f4021873b0e7a02240884037801a08d4114823701fa00dc2d081e0806f003407e8043002a02ca016c013092e13b200ac73b001f179c20c8041017210fc2118471018a002c1c9815d0b890036021800100a2267c00a802d006e0e6c023805b001e0174553844303de1ca41b58917001a035202ec3790bca1a644cf838f12962ad448b805d0696180c0e981ef10b20dac4b1405d8a6217946b9867b1c2a07542ad85a90976148a007c00f08860b3c0fe400f8002267c02d8699034a0e3c2d4894b156a245c29884e1001d011e0168043002a179434c805113ca26341f0834b0c06074c02381d30bca0f84301863f048a24c415c822b086a11e404181fc806f00b40218015000201444cf89e5131a00dc02d805d12f21d0c2f28699000210641e48067083e00a42298d7302fe156202ec001133e016c1bc8bc9126221dc0488177071e05ec4a583c3156a0f4c1ea8917056e0dac19389630f8a051c6e4405b94f6306a01bc02d008600542f2869900a227944c683e10696180c0e98037008f07bc0f58cff12961f6c2708aaf183625e41bc809b05ae258a01bc3e10696074c000899f07da1a642f588770cc6017c2108979048a24c415c8bc9045605c41be84350cf21c0a016c015000201444cf89e5131a21dc02189af008e276c54a8b030826067c603802d00b60c7c2758177086e10e405081210ade130c60d808d06f201743c687c1006e06fc19b83da80bb1e9c1de83a501fd016e016839b000201444cf89af131a27940218015008e276c58180eb0bca1a6443b83e107c60d2c30181ef047208c4185844312c602bc048402d80a226bc00089e5131a010c00a804713b6179434c805b1ae600b433d405b80a226bc000899f13ca26340218015008e276c2098c0716062a540cf85e50d3221dc1a5860303a607bc0f58cff12960f0c3ed805d155e306c4bc83790122023c1e94047935e00044cf898d0cc6183404e802301862a9c4bc84430c7e0e7c1228931057202ac27581770ade306c1bc83db01b601f402383bd08160bfc3e082c100b606fa03ec001154e18fc498897910ee01f424b81db1295036e26284830e0501f639385e500f902ae0618979013a179434c83e101560d2c20c81d315262abc1fb8b891295030e4d78001133e263404e80230d3221dc048817b015613ac0bb856f18361a4c1bc894b07862ad4023808d07b606fc3e087c3077a0a4c16082da815726bc4c680230c1a1a6433183e1069610840e982451262011c15c822504560a3c21a82ff0e010276000899f013a2a9c4bc863f12622f245e1837902be252a04ec9af00021a644cf898d10ee02440bd805f09d605dc2b78c1b0d260de41e183d507a6011c040808c80bf179434c8001133e0f841a5842103a6091449882b9179208ac1bc84351836017c23c40298832019c1fb8b88802b014401489790002274c4cf89e5002a2632047c047011900563a1801480530004028818d13a6267c4f2898d0086023c08a860d0bce04341cd80290e4a02245db80ab059a036c04e894b0df22ad412984e10636245a055c001133e05dc50a850910ee258c3268325074a0e9c4a582d3156a030c3d387b10202284c17e81cd03be0822014c10d011e00040c689d3133e263443b89af063e28a40bb8023017615bc0148bb701c6258c055894b07861a7455a8047064e02343e28a13037e0b641ed40e3874a011c071410d800206344e9898d0226043208ac9d313ca26344ed81c90c22184c348868f142610340e981cd142a02ec0098b451295044e000899f0bce1c940448bb70226036c4a58ab5122e284c1b58ca8822700044cf8177142a142443b8963064a0514326894b1b920b4c55a87a70202284c16c876e821b023c1aa8001031a274c4cf898d10ee26bc18f8a2902ee29e405d856f13b600a45db810d12c602ac4a583c30d3a2ad419387c514260b641ea8081037d04365db8325008e191c04682a307a61a441c482d9142500a605c8028811f00040c689d3133e263443b84a7011e0e6c06784e103921a443478713081205dc13d82e512c60b341438917042e035655a894a819f0a4c4cf8877135e05dc01183bd03f217ba047c98d0002267c4e984a7031a035408680cf13b6072435e86910d1e1bd43798713087a10242708287122e0ce40b883d90376023a067c001133e285406d894b0786033c50982d907a50436000818d13a6267c4c689af022626344e98001133e28a42b7818d063e02ec0bb89af01aa129c35788770cc618340148bb7021a01c415880ab12960f0c34e8ab50ed20f62055c2cd071e1a4c0558b44821b1b2c17f8821103e0c242cf87ad05a6360206ac001133e274c253835510ee258c192810d01aa276c0e487450d1e1bd438983d302e2183c43a838881ab258c19286af0002267c43b86630c1a179c39284710c9a03544a58bb700ba0b4c5bd881f0d9504364e9899f135e05dc086811393b6072420986f3166d043619284a70d5e198c306802901c3191c5bd82fe8053179c23888770082))) (q (q (ReplayFast.packedGroup 6 0x207c68382bd03f206ca00bc99f112e252c16382b910ee0e7c148828d002e2fa468383d908ee0de40e981d705da0bcc1a080bb122e0c7c276812307d60fcc1f48497029a029200cc8770886258c6838ab916f61d14015400f800a03f400d800f0786091419c832505920e3c48b809512c5003e1aa80050002274c4f289af133e21dc00d8663001a10bc00f803912c6003c4ed85bf1466013400c8931057207fc0198051008100664d7899f009a28cc4b1835510ee10bc10d80691296016c020851d17be09ec11387d30f4a081c2cf83090032143c48b80bb01d615041a288f880b70ac439a8387006501063bd8d070055003e00089e5133e21dc006842f001e1c9c0208bb700b603d424d859b00c203b4286868501d612740d28ca1001624c41db867280b7064402780a91b6100e6000800d003600144f289d3003e26bc4cf8877085e016c4ed85bf0c2236540638adb14660d0c026851d15720a6c03d8bdf0071016e1aa800113ca267c43b800d085e179c0078647176e010407a859b00c203b4286868503f203ec2518415006e1ee421d894b02a2076400c879d0aa1010600785e70002267c0b68573092213b401b80cb1295007e1aa89af133e21dc331842f00f201044b1805b13b61af403a894b003e01a45db89310572013c1de877b1a0e011a03ac6bd135e267c03c88770d3a2f7c28e802b044e1e942cf804f0a1e1bd407c840480d30e3c0568d5e80b71abc1aa80fd10ee198c30685e7001e12845db89310572013c17f829305222fa46838bc908ee077c1c4404f804602041ec404190ee01044ed86bd0a3a2ae41de804702da2f7c683849112960e6c34982c916fe1f6a020c6630c1a03840074005800a02ca010c0c11b2203a200acd0703f22b1417a4005800a08a400a80210081011634880328083082c0008215035608dc15d801b001a1cec00781e100820cb4195820505863014006801b0e760c5c1a78541007a0424027832b04460112027c2850d92002c2cc84010559011634e831900ee00ac3eb838701960b840ec820714d1010639d800f03c2301415d842f0446043a019c23f01e100ae20583bd04f607e45624015800a08dc00d86b9002a0782002c01b0cc600cc02080450042001443189a512820cbc39d8223001e272c5ef8c050546039433c8385000f09a416d400580420114020803300360034217802b10ae24ec197873b17be003c4d386110c26001403a8585094a12740fc81f70eb2328438087b1079a30ca002c6130c22001c03883ad0eb2066c0cf819919b234a41ec8405057207e43d887f5040e001420e40078c26001c36482890b4e20440fc4007800e119c0fb402b801a10bc0008a6b0e76088c007851d00b60c5c01583c702722ed43088c0514d2102407a81f502ee0f84027405b801e10640008a6b001a10bc02d8943180a03d40b68d0702ee12441cd839907c20b345bf806900fb133402fc3f70931016e34e8bdf053203d424b87b50b4603b454b8be703ee03fa022c0410066006c006842f0002214c4ca898f004224e4197869d0e76088c00789970c2630146ca84b1000e0eac1588701047e1c72003c3bd01b21ac420880070fc50106019801b001a1ae40108041008a00544e540458d7e1ae4217873b0ea21d4c00789a710ce300c1e38d070d3a143428e815305320fac6754041800200544cb40338036198c000886f1336273c0108947065e1cec0b7402180361cec00fc38f059210646cb815d0082312459884230015006e02b800d085e000400d8509004227844cf89e513a61a1c00f894b15ce353c49883f300ba1b4c4ed86fb0c221614022401f8042006c284800d085e000416a801f13b6279436989e113a61a1c2f88d4f0b7e07340268dd50c2216140f1831304c10086006801b0a5e000402d803300be02640108a59065e353439c89cd13aa29b4082840912ba035c1c1891080bf0004006801b00b600cc297842f1a9a0d9402f821b0d8614245b48739139a27544a2832f0be2184c0ec82890bde29b42c2810507d6107410387d90ff900ce297842500ba017c04c802114b22ed46a68739139a24ac15c81df19a608ac0fa803300fa1abc65084c116c2116203ec6310602041c0e082de80bf1ce44e681e512890176212852f076616dc2d4847b016a0b446ad8cb1054234741bb405b80b61a1439d82e680b70004006801b003e1b0c6a68509085e000439c8999139a27542f786fb14da16141f9804584c2131c3fc8804803f0e3c164801f00b62d141768045025e0dba02dc01f078a09fc03484cd092a2e2c32481f080870b2403f401f8d2617441d9401b801a000400d801f008627844f2868713a5010e00d8001001a007c04c8a59065e00846a68d1b14a21a14348868f01be1cec20c849713ee03ba00fc143008621dc4f0899f13a6252c1e18d4f0be20fcc05884ed0e7e2f7c00f40518046341a021cb571a9a10bc68d805116d21bf437d822305623424021405194d61954600832f0d3a1cec28e8bdf0be217bc24b81ce80870184313401b80361a4c173856f00021cec4f0899f13ca274c57b81d303962d1200dc1430002006c342838f0592003402189e113ca274c4d78af703a62d1417685ef008a04d409d813707c20d244988b330982178422c85991419010e0008685071e0b24021805107360ea453a87ab05da) (ReplayFast.packedGroup 6 0xa40728b3280131a644bc88770832021400c83790012252c5ef82db03a62fe41a5865307c224c427581db092e03946848b328037007400d402180ae007e0008007133e26bc4f28003000a17ac006842f003e00843318699001e021c4ed8015129628bc357802312620ae454c8ca1047e131c401880b1b49008e2f286990ca62d6c3ae4021933e26bc08c801f93ca21dc217809100da27841d789db15da287451982a9003e0ac415c89310992252c5ef80290fce1a143448085011a0de401180210c2a143a014cd0900a9008649888770a1601ec0cd81991a520f54136837905be2b8404280bb122e21542a081c30e11007e11f87010066131c683880100460a3c1de4007800e02ca00ec5e50d3218f4393824117f20fec5498e0108c1006e16782cb0bb5001e002809301661cec0028003003635342f5806d0d861ce443589a913aa088c602801d15b22f7c151868501ca021433c8379000d00761c78087164e1cda00dc00116d1000e002800d000604e4060815701d1000e001801381fa004c0594019899a0fec02f401381fa00140498142800700140068003002600644b1801b0c7a194c512401b92f208ec5fc81a7129500660598013800a000c2f286990cc617ac006842f0002024401b800f0026276c4cf89e5135e258c4a58bdf15720d9c51783bd1002205c00a86af0546039434a84c704c900562f2869908e219f43ed83210ca2306a009c00301260012007c0050bca1a6401b800d0c7a09045fc83fb0fe21d74168888b01b9000e02b8005001e21dc4f089e5135e258c00186d313b62bb43098a330d8a0d0c39f896300c601ec60b894a8007003c4f0873f000a003431e8001133e1064009806310aa1d244a5800302ba070c0c780bb178d003e000800f0d86347c5ab8db314d636542d187390eaa13444ae400f8e7600142f1800d0c7a000420c800f002621543a4816d02ba1ce456c886b133226a41a68d2d007e070c0c780bb09da13bc23f8496802702143288240801f0e3c0b3803509250016002801501f90016007800500360ce400980d1048a0dac48b4013801e0c9400d8005001a258c09c802109221cec01440118792107c28d400f802200340028013001e25e42978743002f1ca41e4841f0aad004e007801112f2003400d80050a5e258c5528b4701d607d400b801313b6184420485230e86107a009c29500261b742d44017801a006c0028001001e00444bc8963168e07d4552844313a6267c43b8017085e1abc5bd801313b6080c35d874308320f2420f845302921e0412e85ef0be200640fd876f01ee0dfc0514019881600ac3e58be11551004e2128302802302cc007c00d0036001400080170112003c43b899f13a600744ed801300221844204801912960e0c48b80d7152e007c5db85850df61bf42b98b6b079a02f2008c9db13a6267c43b8089085e1aec35e801912961a745ef802b002224c42c38c5b019200ba008c21b06d6245c0dd80c9025a2edc008401f81ae2a5c2b984048027003c4e9801d13b6006c0028001133e21dc00680170a5e10bc4b180c7003e16fc308867515b601342048931005a252c5ef8013006600ac1558191074e0bec08f80eb01ee0db41f48405001617cc342825303a60a0c3ed874c8027184456d8585082e1a14347801305be0b742f6837915a613c2016c001133e0b241c780ad168a0bb405d834901ce296c6248a43079605546cb401f801e274c006801b000a000400b801d13b6258c063899f10ee10bc35d801f00560e9c0fd876f049e0bec1ec8263040603dc37a83e90bdd007e000899f0a5e05b45ef8491129600dc349838f09c21c3c3ed85d10a3e094412a88cb0ad9007600789d30002267c006801b000a005c21285e700b201744a5893103be334c0fa83010d5e025c54c810b01ae245a00cc72900860edc1da8048802f279400ac0b3001f0014045801a800b006c0068001000a03f44cf89d3001e0c5c1e1824506720c9448b89630a82007401e804b0b1e133434f835b07c2007a007c00f000a00044e989e5135e267c00d800d002a005c03080ed0d221a3c07580191a163284498802d1466276a016c01d1922245c06b894a803325e443b844312c6341c51f80fb04f60a643e187af0e86051c24b8ab3019a13b200bc01b000a274c007801512f200044f289af133e21dc006842f002e00640c880710742341c01d89310082276c2df8d950e8a01144a5837b0e861f8c28e802c808b0bdc19f835b07c20fcc13d87d3040e1d0c20884190d0a01f45c440418e4e02a201dca990572011200cc877085e03cc5f081771a0e00e44a583e107360e7c15c83e512621e4464e803b13b62ffc308891708121504025803d1055005e43b844312c6341c55c80f2802b25e400089e5135e267c43b800d085e01e400c801713b61af400a8931057200e401583a107b206640ca403986fe34141ed402b877a00ac0298046802b25e44cf8877002a0e8468387450072252c1bd87430a3a01ba01cc33f06b60fcc3a18419092e1e0427685f10176074c6a040158436005c4ed86bd135e267c03c8877085e15c41f283bd0f22005401d80cf07c20fcc023816d17c22ffc248894b122e1504025803d0b1e133400fc49908b211a42164017935e267c03c86af10ee198c30685e7094224c415c801705fe1b2c1d081971042)) (q (ReplayFast.packedGroup 4 0x1b6c5fc801107f61184549400980ae001e0018005001a001c34c85e5001e00dc00a8929001217340b440098046002460d81750fb500262f287f107f60aca003c003001a14bc0038129002d001e00680030a5e00140038019027200240744019800e006c00c8d328037001c0018005001a194c00c89e113b60ebc30884090e7e14bc20c83c9083e019c00884530e1e057452b83fb06bd00666a68007001a000c2978d1f020a0962005c74d03d21812003c00d0006001c002400985920e3c000865302ae07ac14f80e714b615b4624817314ba09bc516800b048606c4291844514aa182a003c63d084a178c392805d08b5000e0048003016603f2001c00d000a000c004800700ae007400d85e50d320c5c00c828b006201941fd830714320c2c1538b06803b0f0c1978a848033194c1dd4009800e001400680090d3217940118037071a2ed4195820a8013050c0038003000a00241978ad880130c5c1c784c9004a0a2a003c009000e03f2004c003000a00342178001000e21dc4cf89e5135e007c4bc80210036276c0048a2f003a24c415c80190072013c54c8ca1047e00cc13584c7073e1cba00ec5e50ca601ac5fc894b03a62ab200cc6bd145e0ae401c804f077a1f04400801900a60df404f83db04d206fc11586570246183c2884019844e) (q (ReplayFast.packedGroup 2 0x9a000c0070006001400684430012003c00080b312c6276c6d7893080030044003800d000a000c00485e50d3214bc000865300162fe41bc8b4d0e960bac0e9835f030a00541a3836105ae316200ac03d0c55004600680050006001c004800f0476194c0598a24801f179434c852f183a18f421287250206) (ReplayFast.packedGroup 0 0xc039800080071db4000c44d0eea004c0018005000e000400480a70166)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2094715 : (runProg 6 (evenMask 217) (s2094715,get4 s2094715 0) p2094715).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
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
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1432 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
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
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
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
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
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
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h32 h44 h48 h52 h58 h59 h61 h81 h97 h122 h126 h128 h188
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u125 := (R u61 Z3105 61)
  have u62 := (R u126 Z3158 126)
  have u64 := (R u128 Z3264 128)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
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
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s2094715 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3689,(R u1 Z15 1),(R u1 Z15 1)⟩,Z907,(R Z1741 u97 97),Z2586⟩,⟨⟨(R u71 Z309 71),Z3943,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u70 Z1103 70),(R u6 Z1924 6),(R Z2751 u125 125)⟩,⟨⟨Z496,Z4016,Z496,Z496⟩,Z1353,(R Z2166 u122 122),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨(R u70 Z668 70),(R Z4105 u48 48),(R u70 Z668 70),(R u70 Z668 70)⟩,Z1486,(R u126 Z2361 126),Z3320⟩⟩,⟨⟨⟨Z88,Z3820,Z88,Z88⟩,Z957,Z1777,Z2626⟩,⟨⟨(R u1 Z370 1),Z3961,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1152 71),(R u7 Z1968 7),(R u126 Z2788 126)⟩,⟨⟨Z529,Z4038,Z529,Z529⟩,(R u32 Z1380 32),Z2220,(R u121 Z3037 121)⟩,⟨⟨(R u7 Z706 7),Z4123,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u32 Z1537 32),Z2396,Z3384⟩⟩,⟨⟨⟨Z189,Z3906,Z189,Z189⟩,Z999,Z1827,Z2679⟩,⟨⟨Z428,Z3979,Z428,Z428⟩,(R Z1213 u96 96),Z2011,Z2815⟩,⟨⟨Z575,Z4056,Z575,Z575⟩,Z1404,Z2267,(R u61 (R u57 Z3123 57) 61)⟩,⟨⟨Z772,(R Z4141 u48 48),Z772,Z772⟩,Z1579,Z2421,Z3469⟩⟩,⟨⟨⟨(R u70 Z276 70),(R Z3924 u48 48),(R u70 Z276 70),(R u70 Z276 70)⟩,(R u6 Z1069 6),Z1851,Z2699⟩,⟨⟨Z463,Z3998,Z463,Z463⟩,(R (R (R Z1294 u25 25) u58 58) u154 154),(R u121 Z2106 121),Z2847⟩,⟨⟨Z619,Z4074,Z619,Z619⟩,Z1459,Z2317,(R u128 Z3245 128)⟩,⟨⟨Z863,Z4161,Z863,Z863⟩,Z1693,Z2483,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3696,(R u65 Z21 65),(R u65 Z21 65)⟩,Z921,Z1746,(R Z2592 u122 122)⟩,⟨⟨(R u71 Z313 71),Z3947,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1116 7),(R u70 Z1940 70),Z2756⟩,⟨⟨Z506,Z4021,Z506,Z506⟩,Z1368,Z2170,(R u128 Z2896 128)⟩,⟨⟨(R u70 Z676 70),Z4109,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1506 u62 62),Z2366,Z3327⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3865,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R Z976 u52 52) u148 148),(R Z1794 u97 97),Z2638⟩,⟨⟨(R u65 Z399 65),Z3965,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1158,(R u7 Z1978 7),(R u126 Z2796 126)⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z4042,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,Z1385,Z2251,(R u121 Z3041 121)⟩,⟨⟨(R u71 Z721 71),Z4127,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u32 Z1541 32),(R Z2406 u48 48),Z3390⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3910,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1003,Z1833,Z2683⟩,⟨⟨Z437,Z3983,Z437,Z437⟩,(R u121 Z1249 121),(R Z2035 u48 48),Z2824⟩,⟨⟨Z580,Z4060,Z580,Z580⟩,Z1415,Z2275,(R u128 (R u126 Z3199 126) 128)⟩,⟨⟨(R Z790 u96 96),(R Z4146 u48 48),(R Z790 u96 96),(R Z790 u96 96)⟩,(R Z1584 u96 96),Z2427,Z3488⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3928,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u6 Z1076 6),Z1881,Z2729⟩,⟨⟨Z472,Z4002,Z472,Z472⟩,Z1307,Z2135,Z2854⟩,⟨⟨(R Z628 u69 69),Z4080,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1466,(R Z2326 u125 125),(R u128 (R u126 Z3291 126) 128)⟩,⟨Z884,Z1699,(R (R Z2537 u81 81) u97 97),Z3611⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3750,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z933,Z1752,(R (R (R (R Z2615 u49 49) u52 52) u59 59) u179 179)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3951,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u7 Z1129 7),(R u70 Z1947 70),Z2766⟩,⟨⟨Z513,Z4027,Z513,Z513⟩,Z1372,(R (R (R (R Z2194 u41 41) u44 44) u59 59) u171 171),(R u121 Z2937 121)⟩,⟨⟨Z686,Z4114,Z686,Z686⟩,(R u126 Z1516 126),(R u126 Z2371 126),Z3353⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3872,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z981,Z1800,Z2643⟩,⟨⟨(R u65 Z408 65),Z3969,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u32 Z1172 32),(R u71 Z1994 71),Z2807⟩,⟨⟨Z562,Z4047,Z562,Z562⟩,Z1390,Z2256,(R u128 Z3095 128)⟩,⟨⟨(R u71 Z729 71),(R Z4132 u48 48),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1553,Z2412,Z3422⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3916,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1039,Z1839,Z2688⟩,⟨⟨Z448,Z3987,Z448,Z448⟩,(R u121 Z1261 121),Z2060,Z2836⟩,⟨⟨(R Z601 u5 5),Z4066,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1426 u96 96),(R (R Z2298 u41 41) u173 173),(R u61 Z3225 61)⟩,⟨⟨(R (R (R Z814 u25 25) u49 49) u145 145),Z4150,(R (R (R Z814 u25 25) u49 49) u145 145),(R (R (R Z814 u25 25) u49 49) u145 145)⟩,(R u32 Z1595 32),(R u128 Z2464 128),Z3498⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3932,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1089 70),(R (R Z1901 u69 69) u97 97),Z2736⟩,⟨⟨Z480,Z4006,Z480,Z480⟩,(R Z1319 u122 122),(R (R (R Z2142 u41 41) u58 58) u170 170),Z2859⟩,⟨⟨(R u6 Z647 6),Z4084,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1477 u125 125),Z2334,(R u128 (R u126 Z3301 126) 128)⟩,⟨(R Z894 u81 81),Z1707,(R (R (R (R Z2563 u49 49) u52 52) u58 58) u178 178),Z3639⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3811,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R Z950 u81 81),Z1760,Z2621⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3957,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u71 Z1144 71),Z1952,(R u126 Z2784 126)⟩,⟨⟨Z522,Z4032,Z522,Z522⟩,(R u32 Z1376 32),Z2214,(R u121 Z2944 121)⟩,⟨⟨(R u7 Z695 7),Z4118,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1528 u96 96),Z2382,Z3376⟩⟩,⟨⟨⟨Z163,Z3900,Z163,Z163⟩,Z992,(R (R (R Z1823 u44 44) u52 52) u164 164),Z2674⟩,⟨⟨Z417,Z3973,Z417,Z417⟩,(R u32 Z1181 32),(R u71 Z2002 71),Z2811⟩,⟨⟨Z568,Z4052,Z568,Z568⟩,(R u32 Z1394 32),Z2262,(R u61 (R u57 Z3116 57) 61)⟩,⟨⟨Z739,Z4136,Z739,Z739⟩,Z1573,Z2416,Z3441⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3920,(R u70 Z272 70),(R u70 Z272 70)⟩,(R (R Z1055 u69 69) u81 81),Z1847,Z2694⟩,⟨⟨Z454,Z3993,Z454,Z454⟩,Z1286,(R u121 Z2093 121),Z2843⟩,⟨⟨Z612,Z4070,Z612,Z612⟩,(R (R Z1449 u25 25) u157 157),Z2307,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨⟨Z854,Z4155,Z854,Z854⟩,(R (R (R u32 Z1612 32) u64 64) u160 160),(R u128 Z2473 128),Z3506⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3938,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u70 Z1097 70),(R u6 Z1918 6),Z2745⟩,⟨⟨Z487,Z4010,Z487,Z487⟩,(R (R (R Z1344 u25 25) u59 59) u155 155),Z2158,Z2875⟩,⟨⟨(R u6 Z653 6),Z4089,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1481,Z2357,(R u128 (R Z3315 u96 96) 128)⟩,⟨Z900,Z1730,Z2570,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3690,(R u1 Z16 1),(R u1 Z16 1)⟩,Z913,(R Z1742 u97 97),(R Z2588 u122 122)⟩,⟨⟨(R u71 Z310 71),Z3944,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1105,(R u6 Z1925 6),(R Z2752 u125 125)⟩,⟨⟨Z501,Z4017,Z501,Z501⟩,Z1354,(R Z2167 u122 122),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨(R u70 Z670 70),Z4106,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1487,Z2362,Z3321⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3823,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z963,Z1778,Z2627⟩,⟨⟨(R u1 Z373 1),Z3962,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1153 71),(R u7 Z1971 7),(R u126 Z2790 126)⟩,⟨⟨Z532,Z4039,Z532,Z532⟩,(R u32 Z1381 32),Z2221,(R u121 Z3038 121)⟩,⟨⟨(R u71 Z714 71),(R Z4124 u48 48),(R u71 Z714 71),(R u71 Z714 71)⟩,(R u32 Z1538 32),Z2399,Z3385⟩⟩,⟨⟨⟨Z190,Z3907,Z190,Z190⟩,Z1000,Z1828,Z2680⟩,⟨⟨Z431,Z3980,Z431,Z431⟩,(R Z1214 u96 96),Z2017,Z2817⟩,⟨⟨Z577,Z4057,Z577,Z577⟩,Z1405,Z2270,(R u61 (R u57 Z3124 57) 61)⟩,⟨⟨Z778,(R Z4142 u48 48),Z778,Z778⟩,(R Z1581 u96 96),Z2422,Z3470⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3925,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u6 Z1071 6),Z1852,Z2700⟩,⟨⟨Z466,(R Z3999 u48 48),Z466,Z466⟩,(R (R Z1295 u58 58) u154 154),(R u121 Z2109 121),Z2849⟩,⟨⟨Z622,Z4076,Z622,Z622⟩,Z1460,Z2320,(R u128 Z3246 128)⟩,⟨⟨Z866,Z4162,Z866,Z866⟩,Z1695,(R u121 Z2516 121),Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3743,(R u65 Z25 65),(R u65 Z25 65)⟩,Z924,Z1748,(R Z2593 u122 122)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3948,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u7 Z1118 7),(R u70 Z1941 70),Z2757⟩,⟨⟨Z507,Z4023,Z507,Z507⟩,Z1369,Z2188,(R u128 Z2899 128)⟩,⟨⟨(R u70 Z677 70),Z4110,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1512,(R u126 Z2367 126),Z3328⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3866,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R Z977 u52 52) u148 148),(R Z1795 u97 97),Z2639⟩,⟨⟨(R u65 Z402 65),Z3966,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1163,(R u71 Z1988 71),(R u126 Z2797 126)⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z4043,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,(R u32 Z1386 32),Z2252,Z3050⟩,⟨⟨(R u71 Z723 71),Z4128,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u32 Z1543 32),Z2409,Z3412⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3911,(R u6 Z258 6),(R u6 Z258 6)⟩,Z1004,Z1834,Z2685⟩,⟨⟨Z440,Z3984,Z440,Z440⟩,(R u121 Z1252 121),Z2042,Z2832⟩,⟨⟨Z587,Z4062,Z587,Z587⟩,Z1416,Z2276,(R u128 (R u126 Z3200 126) 128)⟩,⟨⟨(R Z791 u96 96),Z4147,(R Z791 u96 96),(R Z791 u96 96)⟩,(R Z1585 u96 96),Z2430,Z3489⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3929,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u6 Z1077 6),Z1886,Z2730⟩,⟨⟨Z474,Z4003,Z474,Z474⟩,Z1312,(R (R (R (R Z2138 u41 41) u44 44) u58 58) u170 170),Z2855⟩,⟨⟨(R Z630 u69 69),Z4081,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1468,(R Z2327 u125 125),(R u128 (R u126 Z3292 126) 128)⟩,⟨Z886,Z1701,Z2541,Z3612⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3756,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z942,Z1754,(R (R (R (R Z2616 u49 49) u52 52) u59 59) u179 179)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3952,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u7 Z1130 7),(R u70 Z1949 70),(R Z2777 u62 62)⟩,⟨⟨Z516,Z4028,Z516,Z516⟩,Z1373,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z2938 121)⟩,⟨⟨(R u7 Z688 7),(R Z4115 u48 48),(R u7 Z688 7),(R u7 Z688 7)⟩,(R u126 Z1517 126),(R u126 Z2372 126),Z3372⟩⟩,⟨⟨⟨Z141,Z3896,Z141,Z141⟩,Z985,Z1803,Z2644⟩,⟨⟨(R u65 Z409 65),Z3970,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u32 Z1174 32),(R u71 Z1997 71),Z2808⟩,⟨⟨Z563,Z4048,Z563,Z563⟩,Z1391,Z2258,(R u128 Z3096 128)⟩,⟨⟨(R u71 Z730 71),Z4133,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1560,Z2413,Z3424⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3917,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1045,Z1840,Z2689⟩,⟨⟨Z450,Z3988,Z450,Z450⟩,(R Z1263 u81 81),Z2061,Z2837⟩,⟨⟨(R Z602 u5 5),Z4067,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1427 u96 96),Z2303,(R u61 Z3226 61)⟩,⟨⟨Z845,Z4152,Z845,Z845⟩,(R (R (R u32 Z1609 32) u64 64) u160 160),(R u128 Z2467 128),Z3500⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3933,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u70 Z1091 70),(R (R Z1904 u69 69) u97 97),Z2738⟩,⟨⟨Z481,Z4007,Z481,Z481⟩,(R Z1320 u122 122),(R (R (R Z2143 u44 44) u58 58) u170 170),Z2862⟩,⟨⟨(R u6 Z648 6),Z4085,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1478 u125 125),Z2336,(R u128 (R u126 Z3302 126) 128)⟩,⟨(R Z896 u81 81),Z1710,(R (R (R (R Z2565 u49 49) u52 52) u58 58) u178 178),Z3641⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3816,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z951,Z1763,Z2623⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3958,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u71 Z1146 71),Z1958,Z2785⟩,⟨⟨Z526,Z4033,Z526,Z526⟩,Z1377,Z2217,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨(R u7 Z701 7),Z4119,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1534,Z2393,Z3378⟩⟩,⟨⟨⟨Z164,Z3901,Z164,Z164⟩,Z993,(R (R (R Z1824 u44 44) u52 52) u164 164),Z2675⟩,⟨⟨Z421,Z3974,Z421,Z421⟩,Z1186,(R u71 Z2003 71),Z2812⟩,⟨⟨Z569,Z4053,Z569,Z569⟩,Z1395,Z2264,(R u61 (R u57 Z3117 57) 61)⟩,⟨⟨(R u32 Z745 32),Z4137,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1575,Z2418,Z3443⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3921,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1057,Z1848,Z2695⟩,⟨⟨Z457,Z3994,Z457,Z457⟩,(R (R (R Z1291 u25 25) u58 58) u154 154),(R u121 Z2096 121),Z2844⟩,⟨⟨Z613,Z4071,Z613,Z613⟩,Z1455,Z2309,(R u128 Z3242 128)⟩,⟨⟨Z856,Z4157,Z856,Z856⟩,(R (R (R u32 Z1613 32) u64 64) u160 160),(R u128 Z2477 128),Z3517⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3940,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u70 Z1099 70),(R u6 Z1920 6),(R Z2747 u125 125)⟩,⟨⟨Z490,Z4013,Z490,Z490⟩,(R (R (R Z1345 u25 25) u59 59) u155 155),Z2161,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨(R u70 Z661 70),Z4102,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u32 Z1482 32),(R u126 Z2358 126),Z3317⟩,⟨Z902,Z1731,Z2573,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3691,(R u1 Z17 1),(R u1 Z17 1)⟩,Z916,(R Z1743 u97 97),(R Z2589 u122 122)⟩,⟨⟨(R u71 Z311 71),Z3945,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1110,(R u70 Z1935 70),Z2753⟩,⟨⟨Z503,Z4018,Z503,Z503⟩,Z1355,(R Z2168 u122 122),(R u128 Z2887 128)⟩,⟨⟨(R u70 Z673 70),Z4107,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u32 Z1492 32),(R u126 Z2363 126),Z3323⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3825,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R Z973 u52 52) u148 148),Z1780,Z2630⟩,⟨⟨(R (R (R Z391 u25 25) u41 41) u137 137),(R Z3963 u48 48),(R (R (R Z391 u25 25) u41 41) u137 137),(R (R (R Z391 u25 25) u41 41) u137 137)⟩,(R u71 Z1155 71),(R u7 Z1976 7),(R u126 Z2793 126)⟩,⟨⟨Z538,(R Z4040 u48 48),Z538,Z538⟩,(R u32 Z1382 32),Z2222,(R u121 Z3039 121)⟩,⟨⟨(R u71 Z717 71),Z4125,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u32 Z1539 32),Z2401,Z3386⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3908,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1001,Z1829,Z2681⟩,⟨⟨Z433,Z3981,Z433,Z433⟩,(R Z1215 u96 96),Z2023,Z2819⟩,⟨⟨Z578,Z4058,Z578,Z578⟩,Z1409,Z2272,(R (R u61 Z3129 61) u62 62)⟩,⟨⟨(R Z786 u96 96),(R Z4143 u48 48),(R Z786 u96 96),(R Z786 u96 96)⟩,(R Z1582 u96 96),Z2424,Z3472⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3926,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u6 Z1073 6),(R Z1876 u5 5),(R u61 Z2702 61)⟩,⟨⟨Z468,(R Z4000 u48 48),Z468,Z468⟩,Z1301,(R Z2112 u97 97),Z2850⟩,⟨⟨Z625,Z4078,Z625,Z625⟩,Z1462,(R Z2323 u125 125),(R u128 Z3247 128)⟩,⟨⟨Z868,Z4164,Z868,Z868⟩,Z1696,(R u121 Z2519 121),Z3581⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3746,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z929,Z1749,Z2594⟩,⟨⟨Z315,Z3949,Z315,Z315⟩,(R u7 Z1120 7),(R u70 Z1944 70),Z2759⟩,⟨⟨Z510,(R Z4024 u48 48),Z510,Z510⟩,Z1370,(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171),Z2908⟩,⟨⟨(R u70 Z679 70),Z4112,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1513,Z2368,Z3351⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3867,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z979,(R Z1798 u97 97),Z2641⟩,⟨⟨(R u65 Z403 65),Z3967,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u32 Z1168 32),(R u71 Z1991 71),Z2802⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z4044,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,(R u32 Z1387 32),Z2253,Z3052⟩,⟨⟨(R u71 Z726 71),Z4129,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u32 Z1544 32),Z2410,Z3413⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3912,(R u6 Z259 6),(R u6 Z259 6)⟩,(R Z1027 u5 5),Z1835,Z2686⟩,⟨⟨Z442,Z3985,Z442,Z442⟩,(R u121 Z1255 121),Z2048,Z2833⟩,⟨⟨Z590,Z4063,Z590,Z590⟩,(R Z1423 u96 96),(R u61 Z2279 61),(R u126 (R (R Z3209 u122 122) u125 125) 126)⟩,⟨⟨(R u1 Z795 1),Z4148,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u32 Z1589 32),Z2433,Z3491⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3930,(R u7 Z286 7),(R u7 Z286 7)⟩,(R Z1079 u150 150),Z1892,Z2732⟩,⟨⟨Z477,Z4004,Z477,Z477⟩,(R Z1317 u122 122),(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170),Z2856⟩,⟨⟨Z633,(R Z4082 u48 48),Z633,Z633⟩,Z1471,(R Z2328 u125 125),(R u128 (R u126 Z3293 126) 128)⟩,⟨Z889,Z1704,Z2560,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3757,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R Z945 u81 81),Z1757,(R (R (R (R Z2618 u49 49) u52 52) u59 59) u179 179)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3955,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u71 Z1139 71),(R u70 Z1950 70),(R Z2778 u62 62)⟩,⟨⟨Z519,Z4029,Z519,Z519⟩,Z1374,Z2205,(R u121 Z2942 121)⟩,⟨⟨(R u7 Z691 7),Z4116,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u126 Z1525 126),(R u126 Z2374 126),Z3373⟩⟩,⟨⟨⟨Z161,Z3897,Z161,Z161⟩,Z986,Z1812,Z2645⟩,⟨⟨(R u65 Z411 65),Z3971,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1176,(R u71 Z1999 71),Z2809⟩,⟨⟨Z565,Z4049,Z565,Z565⟩,(R u32 Z1392 32),Z2260,(R u128 Z3097 128)⟩,⟨⟨(R u71 Z732 71),Z4134,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1571,Z2414,Z3425⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3918,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R (R Z1051 u69 69) u81 81),Z1841,Z2692⟩,⟨⟨Z451,Z3991,Z451,Z451⟩,Z1269,Z2062,Z2838⟩,⟨⟨Z609,Z4068,Z609,Z609⟩,Z1428,Z2304,(R u61 Z3227 61)⟩,⟨⟨Z847,Z4153,Z847,Z847⟩,(R (R (R u32 Z1610 32) u64 64) u160 160),(R u128 Z2469 128),Z3501⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3934,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u70 Z1093 70),Z1905,Z2739⟩,⟨⟨Z484,Z4008,Z484,Z484⟩,(R Z1321 u122 122),Z2145,Z2863⟩,⟨⟨(R u6 Z650 6),Z4086,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1479 u125 125),(R (R Z2353 u48 48) u62 62),(R u128 (R u126 Z3304 126) 128)⟩,⟨Z898,Z1715,(R (R (R Z2566 u49 49) u58 58) u178 178),Z3642⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3817,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z952,Z1768,Z2624⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3959,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u71 Z1148 71),(R u7 Z1965 7),Z2786⟩,⟨⟨Z527,Z4034,Z527,Z527⟩,Z1378,Z2218,(R u121 Z3026 121)⟩,⟨⟨(R u7 Z703 7),Z4120,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u32 Z1535 32),Z2394,Z3380⟩⟩,⟨⟨⟨Z187,Z3902,Z187,Z187⟩,Z997,(R (R (R Z1825 u44 44) u52 52) u164 164),Z2676⟩,⟨⟨Z424,Z3977,Z424,Z424⟩,Z1190,(R u71 Z2004 71),Z2813⟩,⟨⟨Z570,Z4054,Z570,Z570⟩,Z1399,Z2265,(R u61 (R u57 Z3118 57) 61)⟩,⟨⟨(R u32 Z751 32),Z4139,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1576,Z2419,Z3445⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3922,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u6 Z1060 6),Z1849,Z2697⟩,⟨⟨Z459,Z3996,Z459,Z459⟩,(R (R (R Z1292 u25 25) u58 58) u154 154),(R u121 Z2100 121),Z2845⟩,⟨⟨Z616,Z4072,Z616,Z616⟩,Z1456,Z2311,(R u128 Z3243 128)⟩,⟨⟨Z858,Z4158,Z858,Z858⟩,(R u1 Z1644 1),(R u128 Z2478 128),Z3521⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3941,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u70 Z1100 70),(R u6 Z1921 6),(R Z2748 u125 125)⟩,⟨⟨Z493,Z4014,Z493,Z493⟩,(R (R (R Z1346 u25 25) u59 59) u155 155),(R Z2164 u122 122),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨(R u70 Z664 70),Z4103,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u32 Z1483 32),Z2359,Z3318⟩,⟨Z903,Z1733,Z2579,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3692,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z919,(R Z1744 u97 97),(R Z2591 u122 122)⟩,⟨⟨(R u71 Z312 71),Z3946,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1113 7),(R u70 Z1938 70),Z2754⟩,⟨⟨Z504,Z4020,Z504,Z504⟩,Z1365,(R Z2169 u122 122),(R u128 Z2890 128)⟩,⟨⟨(R u70 Z674 70),Z4108,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u32 Z1493 32),(R u126 Z2365 126),Z3326⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3854,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R Z975 u52 52) u148 148),Z1789,Z2633⟩,⟨⟨(R u65 Z396 65),(R Z3964 u48 48),(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1156 71),(R u7 Z1977 7),(R u126 Z2794 126)⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z4041,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,Z1384,Z2250,(R u121 Z3040 121)⟩,⟨⟨(R u71 Z720 71),Z4126,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u32 Z1540 32),(R Z2404 u48 48),Z3388⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3909,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1002,Z1831,Z2682⟩,⟨⟨Z434,Z3982,Z434,Z434⟩,(R u121 Z1246 121),(R Z2033 u48 48),Z2823⟩,⟨⟨Z579,Z4059,Z579,Z579⟩,Z1411,Z2274,(R u128 (R u126 Z3198 126) 128)⟩,⟨⟨(R Z789 u96 96),(R Z4144 u48 48),(R Z789 u96 96),(R Z789 u96 96)⟩,(R Z1583 u96 96),Z2425,Z3473⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3927,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u6 Z1074 6),Z1880,Z2703⟩,⟨⟨Z469,Z4001,Z469,Z469⟩,Z1306,Z2117,Z2853⟩,⟨⟨(R Z627 u69 69),Z4079,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1465,(R Z2325 u125 125),(R Z3263 u125 125)⟩,⟨⟨Z882,Z4166,Z882,Z882⟩,Z1698,(R u121 Z2525 121),Z3602⟩⟩⟩,⟨⟨⟨⟨Z35,Z3749,Z35,Z35⟩,Z931,Z1751,Z2613⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3950,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u7 Z1127 7),(R u70 Z1946 70),Z2765⟩,⟨⟨Z512,Z4025,Z512,Z512⟩,Z1371,(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171),(R u121 Z2936 121)⟩,⟨⟨Z682,Z4113,Z682,Z682⟩,(R u126 Z1514 126),(R u126 Z2369 126),Z3352⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3868,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z980,Z1799,Z2642⟩,⟨⟨(R u65 Z405 65),Z3968,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1170,(R u71 Z1993 71),Z2806⟩,⟨⟨Z556,Z4045,Z556,Z556⟩,(R u32 Z1388 32),Z2254,(R u128 Z3083 128)⟩,⟨⟨(R u71 Z727 71),Z4131,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1552,Z2411,Z3415⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3915,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1034,Z1837,Z2687⟩,⟨⟨Z443,Z3986,Z443,Z443⟩,(R u121 Z1258 121),Z2054,Z2835⟩,⟨⟨Z599,Z4065,Z599,Z599⟩,(R Z1424 u96 96),(R u61 Z2286 61),Z3211⟩,⟨⟨(R u1 Z798 1),Z4149,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u32 Z1590 32),Z2434,Z3495⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3931,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u70 Z1086 70),(R (R Z1900 u69 69) u97 97),Z2733⟩,⟨⟨Z478,Z4005,Z478,Z478⟩,(R Z1318 u122 122),(R (R (R (R Z2141 u41 41) u44 44) u58 58) u170 170),Z2857⟩,⟨⟨(R u6 Z644 6),Z4083,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1476 u125 125),Z2329,(R u128 Z3298 128)⟩,⟨(R Z892 u81 81),Z1705,(R (R (R (R Z2562 u49 49) u52 52) u58 58) u178 178),Z3633⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3810,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R Z947 u81 81),Z1758,(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3956,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u71 Z1142 71),(R u70 Z1951 70),(R u126 Z2781 126)⟩,⟨⟨Z521,Z4031,Z521,Z521⟩,Z1375,Z2209,(R u121 Z2943 121)⟩,⟨⟨(R u7 Z694 7),Z4117,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u126 Z1526 126),Z2377,Z3375⟩⟩,⟨⟨⟨Z162,Z3898,Z162,Z162⟩,Z990,(R (R (R Z1820 u44 44) u52 52) u164 164),Z2646⟩,⟨⟨(R u65 Z412 65),Z3972,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u32 Z1178 32),(R u71 Z2000 71),Z2810⟩,⟨⟨Z567,Z4051,Z567,Z567⟩,(R u32 Z1393 32),Z2261,(R Z3102 u122 122)⟩,⟨⟨Z735,Z4135,Z735,Z735⟩,Z1572,Z2415,Z3427⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3919,(R u70 Z271 70),(R u70 Z271 70)⟩,(R (R Z1053 u69 69) u81 81),Z1846,Z2693⟩,⟨⟨Z453,Z3992,Z453,Z453⟩,Z1283,Z2063,Z2839⟩,⟨⟨Z610,(R Z4069 u48 48),Z610,Z610⟩,(R u61 Z1432 61),Z2306,Z3231⟩,⟨⟨Z849,Z4154,Z849,Z849⟩,(R (R (R u32 Z1611 32) u64 64) u160 160),(R u128 Z2471 128),Z3505⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3937,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u70 Z1095 70),(R u6 Z1915 6),Z2742⟩,⟨⟨Z486,Z4009,Z486,Z486⟩,Z1322,Z2154,Z2869⟩,⟨⟨(R u6 Z651 6),Z4087,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1480 u125 125),Z2356,(R u128 Z3307 128)⟩,⟨Z899,Z1716,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3644⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3818,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z954,Z1769,Z2625⟩,⟨⟨Z368,Z3960,Z368,Z368⟩,(R u71 Z1150 71),(R u7 Z1967 7),(R u126 Z2787 126)⟩,⟨⟨Z528,Z4037,Z528,Z528⟩,Z1379,Z2219,(R u121 Z3036 121)⟩,⟨⟨(R u7 Z704 7),Z4122,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u32 Z1536 32),Z2395,Z3382⟩⟩,⟨⟨⟨Z188,Z3904,Z188,Z188⟩,Z998,Z1826,Z2677⟩,⟨⟨Z425,Z3978,Z425,Z425⟩,Z1202,Z2005,Z2814⟩,⟨⟨Z574,(R Z4055 u48 48),Z574,Z574⟩,Z1403,Z2266,(R u61 (R u57 Z3122 57) 61)⟩,⟨⟨(R Z761 u48 48),(R Z4140 u48 48),(R Z761 u48 48),(R Z761 u48 48)⟩,Z1578,Z2420,Z3446⟩⟩,⟨⟨⟨(R u70 Z275 70),(R Z3923 u48 48),(R u70 Z275 70),(R u70 Z275 70)⟩,(R u6 Z1063 6),Z1850,Z2698⟩,⟨⟨Z460,Z3997,Z460,Z460⟩,(R (R (R Z1293 u25 25) u58 58) u154 154),(R u121 Z2102 121),Z2846⟩,⟨⟨Z618,Z4073,Z618,Z618⟩,Z1457,Z2313,(R u128 Z3244 128)⟩,⟨⟨Z860,Z4159,Z860,Z860⟩,(R (R (R Z1661 u41 41) u49 49) u161 161),(R u128 Z2480 128),Z3524⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3942,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u70 Z1102 70),(R u6 Z1923 6),(R Z2750 u125 125)⟩,⟨⟨Z495,Z4015,Z495,Z495⟩,(R (R Z1347 u59 59) u155 155),Z2165,(R (R Z2882 u52 52) u184 184)⟩,⟨⟨(R u70 Z667 70),Z4104,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u32 Z1484 32),Z2360,Z3319⟩,⟨Z905,Z1736,Z2583,Z3663⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2094715 ok2094715)
