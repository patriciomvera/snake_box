import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2456281 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 141303419117745) (lf 286739) (lf 286739)) (node (lf 89464347826477860678582280) (lf 3252619) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 47834058006599) (lf 68725987057741)) (node (node (lf 99516071190675) (lf 140203773386943) (lf 99516071190675) (lf 99516071190675)) (node (lf 12819243183) (lf 139650057355316) (lf 12819243183) (lf 12819243183)) (lf 129206509461699) (lf 9371954918371161194702)) (node (node (lf 102814874558611) (lf 3162395) (lf 102814874558611) (lf 102814874558611)) (node (lf 12416508055) (lf 128658296356966) (lf 12416508055) (lf 12416508055)) (lf 1080978823360118984) (lf 128108608643271)) (node (node (lf 88521290514584) (lf 3211601) (lf 88521290514584) (lf 88521290514584)) (lf 139100906021045) (lf 999917878962176150) (lf 925803))) (node (node (node (lf 13423149193) (lf 15168323762) (lf 13423149193) (lf 13423149193)) (node (lf 8560118009301034123428) (lf 3539325) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 127008023044291) (lf 123709890928845)) (node (node (lf 47830836387863) (lf 1157564759124410592) (lf 47830836387863) (lf 47830836387863)) (node (lf 97318457409704) (lf 1785946) (lf 97318457409704) (lf 97318457409704)) (lf 761933) (lf 141302345490653)) (node (node (lf 2214830101) (lf 3227943) (lf 2214830101) (lf 2214830101)) (lf 12416622745) (lf 14698586323) (lf 8121032807)) (node (node (lf 15235063971) (lf 3391835) (lf 15235063971) (lf 15235063971)) (lf 12819325087) (lf 123709622493337) (lf 62129856929895))) (node (node (node (lf 1204243) (lf 1153058409375531192) (lf 1204243) (lf 1204243)) (node (lf 129205167055019) (lf 126454038577176) (lf 129205167055019) (lf 129205167055019)) (lf 128106595147973) (lf 69825498701915)) (node (node (lf 18143619768341) (lf 3482023) (lf 18143619768341) (lf 18143619768341)) (node (lf 1466531) (lf 138551887888456) (lf 1466531) (lf 1466531)) (lf 7449731143) (lf 843875)) (node (node (lf 14832607389) (lf 3424565) (lf 14832607389) (lf 14832607389)) (lf 34638576115739) (lf 1531270608053633044) (lf 62129453998121)) (node (node (lf 95119098552483) (lf 3391845) (lf 95119098552483) (lf 95119098552483)) (lf 13356277955) (lf 104576584825608357357961290) (lf 140203907735787))) (node (node (node (lf 12013723795) (lf 17181941948) (lf 12013723795) (lf 12013723795)) (node (lf 11879686309) (lf 131952670539816) (lf 11879686309) (lf 11879686309)) (lf 8560226109437932765320) (lf 123710025195735)) (node (node (lf 119307280490633) (lf 3260687) (lf 119307280490633) (lf 119307280490633)) (node (lf 11363464594523139899412) (lf 136353804124246) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 53331750395977) (lf 7047241765)) (node (node (lf 14966595743) (lf 3342661) (lf 14966595743) (lf 14966595743)) (lf 855787295844221082) (lf 52232641372183) (lf 1117024664621220008)) (node (node (lf 127004935774371) (lf 3342701) (lf 127004935774371) (lf 127004935774371)) (lf 5167980613) (lf 999920078253867162) (lf 9372026984762366017710)))) (node (node (node (node (lf 1335443) (lf 1153054011731607728) (lf 1335443) (lf 1335443)) (node (lf 128104447402149) (lf 3449251) (lf 128104447402149) (lf 128104447402149)) (lf 56630687948871) (lf 105180088500219139439820828)) (node (node (lf 117110136283283) (lf 1153061708313116862) (lf 117110136283283) (lf 117110136283283)) (node (lf 16040452267) (lf 117660227125306) (lf 16040452267) (lf 16040452267)) (lf 1053955576194228418) (lf 9371954918370892693662)) (node (node (lf 120407194820755) (lf 3440925) (lf 120407194820755) (lf 120407194820755)) (node (lf 12819161239) (lf 139653412798566) (lf 12819161239) (lf 12819161239)) (lf 1728595) (lf 128108608413863)) (node (node (lf 1335331) (lf 3391829) (lf 1335331) (lf 1335331)) (lf 139100905971869) (lf 123709622509781) (lf 876589))) (node (node (node (lf 147339658756124) (lf 25233924152) (lf 147339658756124) (lf 147339658756124)) (node (lf 8560118009301034107016) (lf 3441023) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1035945575462789314) (lf 139103322218653)) (node (node (lf 87421443301523) (lf 3162371) (lf 87421443301523) (lf 87421443301523)) (node (lf 1466419) (lf 1966192) (lf 1466419) (lf 1466419)) (lf 14027432133) (lf 141302345490593)) (node (node (lf 6241361941) (lf 3424553) (lf 6241361941) (lf 6241361941)) (lf 16711622809) (lf 14430134467) (lf 62129454243913)) (node (node (lf 12013887651) (lf 3277149) (lf 12013887651) (lf 12013887651)) (lf 17114325167) (lf 136904298930377) (lf 62129856897071))) (node (node (node (lf 5570207763) (lf 8389615675) (lf 5570207763) (lf 5570207763)) (node (lf 1053944579064430763) (lf 138548666662936) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 128107668906183) (lf 53332690001951)) (node (node (lf 18143619751945) (lf 3178761) (lf 18143619751945) (lf 18143619751945)) (node (lf 1482805) (lf 123159530176596) (lf 1482805) (lf 1482805)) (lf 14966989007) (lf 7181492323)) (node (node (lf 2214846487) (lf 3359035) (lf 2214846487) (lf 2214846487)) (lf 94905178124558541550600218) (lf 121510599237781) (lf 132506789404841)) (node (node (lf 94569275629730) (lf 3359079) (lf 94569275629730) (lf 94569275629730)) (lf 13624729795) (lf 104576584816600607743361050) (lf 132507192058063))) (node (node (node (lf 7748434236364146507923) (lf 2089087) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1433647) (lf 102266661453876) (lf 1433647) (lf 1433647)) (lf 1663051) (lf 123710025162959)) (node (node (lf 7969822190145161576596) (lf 3178773) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 103916265447589) (lf 126458467762266) (lf 103916265447589) (lf 103916265447589)) (lf 12396716465226540220488) (lf 860229)) (node (node (lf 12819095703) (lf 3342663) (lf 12819095703) (lf 12819095703)) (lf 1548349) (lf 1540278906820018198) (lf 61030076801099)) (node (node (lf 11745419427) (lf 3285391) (lf 11745419427) (lf 11745419427)) (lf 112713432342723) (lf 1810525) (lf 9372022478413690945710)))) (node (node (node (node (lf 1122313) (lf 1007667) (lf 1122313) (lf 1122313)) (node (lf 128105521160359) (lf 3187075) (lf 128105521160359) (lf 128105521160359)) (lf 113812943986883) (lf 123709890977997)) (node (node (lf 117110136348821) (lf 141304359002337) (lf 117110136348821) (lf 117110136348821)) (node (lf 8781505959783715651750) (lf 128655343566906) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 5436448843) (lf 53332690051105)) (node (node (lf 981871590655615122) (lf 3277089) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 104465954029718) (lf 139653681234026) (lf 104465954029718) (lf 104465954029718)) (lf 5704933395) (lf 131407143297191)) (node (node (lf 3422871587) (lf 3539285) (lf 3422871587) (lf 3422871587)) (lf 1135011022429847708) (lf 123709622509769) (lf 925773))) (node (node (node (lf 13691617436) (lf 141303956185273) (lf 13691617436) (lf 13691617436)) (node (lf 10994736881380318609451) (lf 98966247473176) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 44535120453701) (lf 8265136760400524181660)) (node (node (lf 118208171548823) (lf 3227907) (lf 118208171548823) (lf 118208171548823)) (node (lf 3959840803) (lf 116561655005256) (lf 3959840803) (lf 3959840803)) (lf 1695823) (lf 141302345441441)) (node (node (lf 10537361557) (lf 3244331) (lf 10537361557) (lf 10537361557)) (lf 136901614182553) (lf 8043744303020015894674) (lf 8121098345)) (node (node (lf 29139809902627) (lf 3318163) (lf 29139809902627) (lf 29139809902627)) (lf 4765294659) (lf 8265118743802991411352) (lf 61030076833839))) (node (node (node (lf 3422773267) (lf 8255266907) (lf 3422773267) (lf 3422773267)) (node (lf 3020251173) (lf 1376296) (lf 3020251173) (lf 3020251173)) (lf 128107132035269) (lf 69825364451415)) (node (node (lf 10330428900450345582600) (lf 3195149) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 33538661834773) (lf 136353669906516) (lf 33538661834773) (lf 33538661834773)) (lf 16040714443) (lf 7181459491)) (node (node (lf 4228112411) (lf 3277117) (lf 4228112411) (lf 4228112411)) (lf 105016045559963) (lf 8117540287063797563540) (lf 136905372803273)) (node (node (lf 1368103) (lf 3506535) (lf 1368103) (lf 1368103)) (lf 15235375299) (lf 122610379350171) (lf 140203773485287))) (node (node (node (lf 46731190509587) (lf 1720444884832075870) (lf 46731190509587) (lf 46731190509587)) (node (lf 3154468903) (lf 117659824472116) (lf 3154468903) (lf 3154468903)) (lf 12175256455500821782594) (lf 140202833862815)) (node (node (lf 1269787) (lf 3162391) (lf 1269787) (lf 1269787)) (node (lf 846777897163571348) (lf 138553095848026) (lf 846777897163571348) (lf 846777897163571348)) (lf 123709085573321) (lf 1892455)) (node (node (lf 1318945) (lf 3457353) (lf 1318945) (lf 1318945)) (lf 68723570860077) (lf 119311441748119) (lf 131407411962027)) (node (node (lf 1035923583082487970) (lf 3457393) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 954875284611965122) (lf 53332555816989) (lf 13577312605488242360368)))) (node (node (node (node (lf 145140367032329) (lf 1666398938913718322) (lf 145140367032329) (lf 145140367032329)) (node (lf 128104447385737) (lf 3416479) (lf 128104447385737) (lf 128104447385737)) (lf 127007486189767) (lf 139103053766869)) (node (node (lf 954862087519248530) (lf 141304224751857) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 97318524526761) (lf 139650460008506) (lf 97318524526761) (lf 97318524526761)) (lf 6241787981) (lf 12986944728738600452128)) (node (node (lf 2214830107) (lf 3227941) (lf 2214830107) (lf 2214830107)) (node (lf 66524279119913) (lf 138555109113976) (lf 66524279119913) (lf 66524279119913)) (lf 6107586627) (lf 1071984270166769830)) (node (node (lf 87650737709102135901454371) (lf 3473751) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 69823216705567) (lf 119311441666201) (lf 1024077))) (node (node (node (lf 1433759) (lf 140754200363192) (lf 1433759) (lf 1433759)) (node (lf 129204227498147) (lf 116558433779736) (lf 129204227498147) (lf 129204227498147)) (lf 12101532530700077023240) (lf 9298167940976408625308)) (node (node (lf 14429642899) (lf 3326211) (lf 14429642899) (lf 14429642899)) (node (lf 12550840499) (lf 126457259802696) (lf 12550840499) (lf 12550840499)) (lf 7449747535) (lf 9445746397716005126304)) (node (node (lf 12684894365) (lf 3309873) (lf 12684894365) (lf 12684894365)) (lf 34638710399003) (lf 46734814781461) (lf 8121032745)) (node (node (lf 3020234789) (lf 3440993) (lf 3020234789) (lf 3020234789)) (lf 5033746499) (lf 9150593986187708924056) (lf 69826438291503))) (node (node (node (lf 10403094675) (lf 8389369917) (lf 10403094675) (lf 10403094675)) (node (lf 499757) (lf 119858042454056) (lf 499757) (lf 499757)) (lf 119311039013001) (lf 69825364418639)) (node (node (lf 101715631349911) (lf 3326221) (lf 101715631349911) (lf 101715631349911)) (node (lf 33538661720085) (lf 123159664394326) (lf 33538661720085) (lf 33538661720085)) (lf 8781650092566125297862) (lf 15772442819)) (node (node (lf 6375858207) (lf 3309887) (lf 6375858207) (lf 6375858207)) (lf 105015911276699) (lf 990910679573102740) (lf 1117024664621465800)) (node (node (lf 1324083581899038754) (lf 3178861) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 4899512387) (lf 122610245066907) (lf 140203773485231))) (node (node (node (lf 46732801155093) (lf 14093884496544365527102) (lf 46732801155093) (lf 46732801155093)) (node (lf 7449468967) (lf 128654940913716) (lf 7449468967) (lf 7449468967)) (lf 120410282221763) (lf 140202699612367)) (node (node (lf 10404224882845128286226) (lf 3408153) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12416606375) (lf 131956428636256) (lf 12416606375) (lf 12416606375)) (lf 132505178579145) (lf 13208337187768711561254)) (node (node (lf 1297089471455674396) (lf 3244363) (lf 1297089471455674396) (lf 1297089471455674396)) (lf 11658617006051033448476) (lf 122609976631447) (lf 130857656139946)) (node (node (lf 31339370061833) (lf 3424627) (lf 31339370061833) (lf 31339370061833)) (lf 116561924391109) (lf 68725718605853) (lf 141303419363537))))) (node (node (node (node (node (lf 548883) (lf 1153054011731804368) (lf 548883) (lf 548883)) (node (lf 89464347826477860678565896) (lf 3375481) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 56630151028807) (lf 68725987057693)) (node (node (lf 117108257235091) (lf 140754603065566) (lf 117108257235091) (lf 117108257235091)) (node (lf 16040468655) (lf 1523770) (lf 16040468655) (lf 16040468655)) (lf 129207314800843) (lf 8265145767599913156766)) (node (node (lf 120407060603027) (lf 3195163) (lf 120407060603027) (lf 120407060603027)) (node (lf 12819259559) (lf 131956831289446) (lf 12819259559) (lf 12819259559)) (lf 1080987069898670284) (lf 128108608643239)) (node (node (lf 123156108132508) (lf 3342673) (lf 123156108132508) (lf 123156108132508)) (lf 139100906021037) (lf 972895731106496662) (lf 8389533803))) (node (node (node (lf 368669) (lf 2039929) (lf 368669) (lf 368669)) (node (lf 8560081976655523119240) (lf 3359103) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 127008023109831) (lf 139103322218709)) (node (node (lf 47830836371475) (lf 1157564759124345056) (lf 47830836371475) (lf 47830836371475)) (node (lf 131953275027628) (lf 1835104) (lf 131953275027628) (lf 131953275027628)) (lf 14027432139) (lf 123710025179345)) (node (node (lf 4093911069) (lf 3309863) (lf 4093911069) (lf 4093911069)) (lf 16711622837) (lf 14295916739) (lf 7047274569)) (node (node (lf 11476983971) (lf 3440987) (lf 11476983971) (lf 11476983971)) (lf 17114325179) (lf 136903762026697) (lf 69826572574827))) (node (node (node (lf 1543675923) (lf 8523849851) (lf 1543675923) (lf 1543675923)) (node (lf 129205167022243) (lf 128653061865496) (lf 129205167022243) (lf 129205167022243)) (lf 110514274869385) (lf 53332690034719)) (node (node (lf 18143619768329) (lf 3514795) (lf 18143619768329) (lf 18143619768329)) (node (lf 1466515) (lf 139651399532616) (lf 1466515) (lf 1466515)) (lf 7449862223) (lf 876643)) (node (node (lf 8117414157133615939732) (lf 3473717) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 94902964506261946789871642) (lf 1531274456545656852) (lf 66527500509225)) (node (node (lf 99517145063587) (lf 3424613) (lf 99517145063587) (lf 99517145063587)) (lf 13624713411) (lf 104575551798932480008470554) (lf 132507192090831))) (node (node (node (lf 14161207443) (lf 140754468700348) (lf 14161207443) (lf 14161207443)) (node (lf 12685025453) (lf 136350717116456) (lf 12685025453) (lf 12685025453)) (lf 8560262138234951729288) (lf 123710025195727)) (node (node (lf 119309428007061) (lf 3293455) (lf 119309428007061) (lf 119309428007061)) (node (lf 11363464596172608667668) (lf 138552827412566) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 62127843418185) (lf 811077)) (node (node (lf 10671579287) (lf 3162439) (lf 10671579287) (lf 10671579287)) (lf 855787295844155546) (lf 1540282755446358086) (lf 1925227)) (node (node (lf 11745435815) (lf 3162479) (lf 11745435815) (lf 11745435815)) (lf 5704851525) (lf 999920078253801626) (lf 8855513644349823500462)))) (node (node (node (node (lf 1597587) (lf 1153054011328954544) (lf 1597587) (lf 1597587)) (node (lf 101716705222823) (lf 3473785) (lf 101716705222823) (lf 101716705222823)) (lf 12027664488512367419458) (lf 105181121531399715726917660)) (node (node (lf 99516339658901) (lf 140203706269886) (lf 99516339658901) (lf 99516339658901)) (node (lf 12819226791) (lf 119859250413626) (lf 12819226791) (lf 12819226791)) (lf 1053962173398221003) (lf 9371950412022486253726)) (node (node (lf 120409073901723) (lf 3178785) (lf 120409073901723) (lf 120409073901723)) (node (lf 104465954128038) (lf 131957099724906) (lf 104465954128038) (lf 104465954128038)) (lf 5839167571) (lf 131407143526599)) (node (node (lf 2617548835) (lf 3424597) (lf 2617548835) (lf 2617548835)) (lf 851282596235411612) (lf 119311441764553) (lf 8389484621))) (node (node (node (lf 1417373) (lf 206716307046456) (lf 1417373) (lf 1417373)) (node (lf 1400875) (lf 3473791) (lf 1400875) (lf 1400875)) (lf 1035945575865450695) (lf 139103053717709)) (node (node (lf 10268893331) (lf 3187075) (lf 10268893331) (lf 10268893331)) (node (lf 3959857203) (lf 2031736) (lf 3959857203) (lf 3959857203)) (lf 14832771277) (lf 123709890961617)) (node (node (lf 6241624093) (lf 3457321) (lf 6241624093) (lf 6241624093)) (lf 101716973658265) (lf 14430134419) (lf 62129454243881)) (node (node (lf 15235113123) (lf 3342685) (lf 15235113123) (lf 15235113123)) (lf 17114325151) (lf 123709622395033) (lf 69826572574799))) (node (node (node (lf 1812127763) (lf 8523833451) (lf 1812127763) (lf 1812127763)) (node (lf 1053944578930204834) (lf 139648178307096) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 119310502125705) (lf 69825498701903)) (node (node (lf 10330428900450345598996) (lf 3211529) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 33538930286643) (lf 126458065109076) (lf 33538930286643) (lf 33538930286643)) (lf 16040730831) (lf 6913024067)) (node (node (lf 4228128799) (lf 3391803) (lf 4228128799) (lf 4228128799)) (lf 94905178115550791936065562) (lf 119311307415701) (lf 136904835915977)) (node (node (lf 98967322140834) (lf 3408231) (lf 98967322140834) (lf 98967322140834)) (lf 14161600707) (lf 104576584825607806998102042) (lf 132507192058031))) (node (node (node (lf 1220629) (lf 69827243663455) (lf 1220629) (lf 1220629)) (node (lf 3288719399) (lf 1474612) (lf 3288719399) (lf 3288719399)) (lf 58829979623499) (lf 140202833862871)) (node (node (lf 7969822186296669536392) (lf 3195157) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 103916265447573) (lf 128657491050586) (lf 103916265447573) (lf 103916265447573)) (lf 12396716473473078771788) (lf 7046996005)) (node (node (lf 14966579351) (lf 3375433) (lf 14966579351) (lf 14966579351)) (lf 33539064504365) (lf 1540282755446259734) (lf 61030076801067)) (node (node (lf 127005338427555) (lf 3309935) (lf 127005338427555) (lf 127005338427555)) (lf 117111478853827) (lf 53332555817045) (lf 1974385)))) (node (node (node (node (lf 40134926082057) (lf 811091) (lf 40134926082057) (lf 40134926082057)) (node (lf 128104447402121) (lf 3219847) (lf 128104447402121) (lf 128104447402121)) (lf 118210990497987) (lf 139103322218715)) (node (node (lf 810733705035423890) (lf 141304358969585) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 62125695688745) (lf 131953878499386) (lf 62125695688745) (lf 62125695688745)) (lf 5167996997) (lf 53332555735073)) (node (node (lf 981886983952629915) (lf 3359011) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 104465551376534) (lf 136355548954736) (lf 104465551376534) (lf 104465551376534)) (lf 6107619411) (lf 1071984270166999238)) (node (node (lf 6644097059) (lf 3359063) (lf 6644097059) (lf 6644097059)) (lf 1135011022027194524) (lf 136904298930391) (lf 925741))) (node (node (node (lf 385055) (lf 141303956054201) (lf 385055) (lf 385055)) (node (lf 102816082665643) (lf 102264782405656) (lf 102816082665643) (lf 102816082665643)) (lf 12101532530700077023300) (lf 9298167940976811344028)) (node (node (lf 14429659287) (lf 3252619) (lf 14429659287) (lf 14429659287)) (node (lf 3959840787) (lf 117661166649416) (lf 3959840787) (lf 3959840787)) (lf 5436465227) (lf 9445746397716005191888)) (node (node (lf 12684861595) (lf 3309867) (lf 12684861595) (lf 12684861595)) (lf 1116994424494424216) (lf 1744981) (lf 7584161865)) (node (node (lf 2751766563) (lf 3342687) (lf 2751766563) (lf 2751766563)) (lf 5033730115) (lf 9150593986187843240088) (lf 69826438324303))) (node (node (node (lf 5570256915) (lf 8255266875) (lf 5570256915) (lf 5570256915)) (node (lf 368683) (lf 109962437656616) (lf 368683) (lf 368683)) (lf 128107668906181) (lf 52232909938719)) (node (node (lf 88520954929301) (lf 3244301) (lf 88520954929301) (lf 88520954929301)) (node (lf 29140480991253) (lf 138552693194836) (lf 29140480991253) (lf 29140480991253)) (lf 14966972615) (lf 15772475619)) (node (node (lf 6375596059) (lf 3309885) (lf 6375596059) (lf 6375596059)) (lf 103916399648939) (lf 990910679573217428) (lf 136905372803241)) (node (node (lf 56627600613411) (lf 3539303) (lf 56627600613411) (lf 56627600613411)) (lf 8338874188302428700867) (lf 121510733439179) (lf 131407411994831))) (node (node (node (lf 46732801122323) (lf 1720444884832075838) (lf 46732801122323) (lf 46732801122323)) (node (lf 4228243499) (lf 119858847760436) (lf 4228243499) (lf 4228243499)) (lf 12175328513094859710530) (lf 122610245099727)) (node (node (lf 50031738724379) (lf 3227927) (lf 50031738724379) (lf 50031738724379)) (node (lf 828761849185206420) (lf 139652607492186) (lf 828761849185206420) (lf 828761849185206420)) (lf 132505178595529) (lf 61029808365639)) (node (node (lf 53328528793625) (lf 3490121) (lf 53328528793625) (lf 53328528793625)) (lf 68723570860061) (lf 122610110881991) (lf 131407411765419)) (node (node (lf 1384489) (lf 3482023) (lf 1384489) (lf 1384489)) (lf 112163609419970) (lf 51133398294605) (lf 141303419363561)))) (node (node (node (node (lf 110512261243017) (lf 1859795) (lf 110512261243017) (lf 110512261243017)) (node (lf 101716705222793) (lf 3441021) (lf 101716705222793) (lf 101716705222793)) (lf 127008023060679) (lf 121510733455517)) (node (node (lf 954862087519273109) (lf 141304224751841) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 132503030849709) (lf 1638472) (lf 132503030849709) (lf 132503030849709)) (lf 663629) (lf 1585320401457250336)) (node (node (lf 1946378261) (lf 3309861) (lf 1946378261) (lf 1946378261)) (node (lf 66524279119897) (lf 139654620758136) (lf 66524279119897) (lf 66524279119897)) (lf 6107586579) (lf 1071983720075411622)) (node (node (lf 11208532131) (lf 3490135) (lf 11208532131) (lf 11208532131)) (lf 1432179320012783646) (lf 136903762043033) (lf 1024045))) (node (node (node (lf 1695903) (lf 140754200232120) (lf 1695903) (lf 1695903)) (node (lf 129205167038635) (lf 117657945423896) (lf 129205167038635) (lf 129205167038635)) (lf 12101532530700077006856) (lf 1826911)) (node (node (lf 14429708439) (lf 3350935) (lf 14429708439) (lf 14429708439)) (node (lf 12148170915) (lf 128656283091016) (lf 12148170915) (lf 12148170915)) (lf 5302214727) (lf 9445746397715736690848)) (node (node (lf 14832378013) (lf 3277107) (lf 14832378013) (lf 14832378013)) (lf 33539064487979) (lf 51132995510293) (lf 7047028777)) (node (node (lf 3557105701) (lf 3490145) (lf 3557105701) (lf 3557105701)) (lf 5570617411) (lf 1794139) (lf 110620845065368920025317422))) (node (node (node (lf 12013707411) (lf 1711436586065559612) (lf 12013707411) (lf 12013707411)) (node (lf 11879686315) (lf 123156577386536) (lf 11879686315) (lf 11879686315)) (lf 128107668906121) (lf 69825364418591)) (node (node (lf 101715094462601) (lf 3162383) (lf 101715094462601) (lf 101715094462601)) (node (lf 11363464596172608782372) (lf 126458199326806) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 1712209) (lf 15772442787)) (node (node (lf 10805829787) (lf 3350935) (lf 10805829787) (lf 10805829787)) (lf 105015911211163) (lf 1761367) (lf 1117024664621465768)) (node (node (lf 1324114368627269666) (lf 3195245) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 46734412128323) (lf 122610245001371) (lf 140203773452495))) (node (node (node (lf 46732801187861) (lf 141304358887647) (lf 46732801187861) (lf 46732801187861)) (node (lf 7449600047) (lf 131953475846196) (lf 7449600047) (lf 7449600047)) (lf 129206375243971) (lf 140202699612319)) (node (node (lf 10404368998033204142098) (lf 3424537) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12416606359) (lf 136354475212896) (lf 12416606359) (lf 12416606359)) (lf 132506252353741) (lf 13208364209916567142438)) (node (node (lf 123705863954589) (lf 3260747) (lf 123705863954589) (lf 123705863954589)) (lf 11658900734477227884572) (lf 118211661586583) (lf 130857655943338)) (node (node (lf 89462576903014139050622984) (lf 3473779) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 1630279) (lf 53332555767885) (lf 141303419363505))))) (node (node (node (node (node (lf 548899) (lf 1153054011731804336) (lf 548899) (lf 548899)) (node (lf 97318121824421) (lf 3408249) (lf 97318121824421) (lf 97318121824421)) (lf 56630687899719) (lf 68725718556749)) (node (node (lf 99516339626131) (lf 140754603065534) (lf 99516339626131) (lf 99516339626131)) (node (lf 11745452199) (lf 109963645616186) (lf 11745452199) (lf 11745452199)) (lf 129207314768067) (lf 9371954918371161194654)) (node (node (lf 120409073885339) (lf 3244315) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819259543) (lf 136354877866086) (lf 12819259543) (lf 12819259543)) (lf 1080987069898670280) (lf 131407277777095)) (node (node (lf 123156108132504) (lf 3227987) (lf 123156108132504) (lf 123156108132504)) (lf 139100906021021) (lf 999917878962077846) (lf 1024107))) (node (node (node (lf 630813) (lf 25233924200) (lf 630813) (lf 630813)) (node (lf 8560118005452542083208) (lf 3383707) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 963883583378350274) (lf 123709890928797)) (node (node (lf 1252017190694215698) (lf 1157564758855909600) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 131953275027624) (lf 1884262) (lf 131953275027624) (lf 131953275027624)) (lf 13758980293) (lf 141302345490649)) (node (node (lf 6241394717) (lf 3326247) (lf 6241394717) (lf 6241394717)) (lf 12416524441) (lf 14295916691) (lf 7047274537)) (node (node (lf 12013854883) (lf 3490139) (lf 12013854883) (lf 12013854883)) (lf 140200551866543) (lf 119311307448473) (lf 69826572574823))) (node (node (node (lf 1812111379) (lf 8389615723) (lf 1812111379) (lf 1812111379)) (node (lf 837765199746654370) (lf 131951596797976) (lf 837765199746654370) (lf 837765199746654370)) (lf 119311039013063) (lf 53332690001999)) (node (node (lf 31338296188951) (lf 3547567) (lf 31338296188951) (lf 31338296188951)) (node (lf 12550824099) (lf 117661971955796) (lf 12550824099) (lf 12550824099)) (lf 14027448523) (lf 811075)) (node (node (lf 1302559) (lf 3506485) (lf 1302559) (lf 1302559)) (lf 94905178124558541550665770) (lf 121510330785941) (lf 136905372803303)) (node (node (lf 99517413499043) (lf 3457381) (lf 99517413499043) (lf 99517413499043)) (lf 14161584323) (lf 104576584825608357357961242) (lf 132507192090799))) (node (node (node (lf 12013756563) (lf 16980345020) (lf 12013756563) (lf 12013756563)) (node (lf 12684992677) (lf 138549740404776) (lf 12684992677) (lf 12684992677)) (lf 8560262142083443769480) (lf 140202833862875)) (node (node (lf 6789122479188201341064) (lf 3326223) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 103915996995733) (lf 139652339056726) (lf 103915996995733) (lf 103915996995733)) (lf 62128917192781) (lf 811045)) (node (node (lf 12819095707) (lf 3211591) (lf 12819095707) (lf 12819095707)) (lf 846779546229620890) (lf 12617996332616565440534) (lf 7449960523)) (node (node (lf 127005338443943) (lf 3211631) (lf 127005338443943) (lf 127005338443943)) (lf 5704884293) (lf 990912328639266970) (lf 9372026984762365821102)))) (node (node (node (node (lf 1597603) (lf 1007715) (lf 1597603) (lf 1597603)) (node (lf 128104984289447) (lf 3506553) (lf 128104984289447) (lf 128104984289447)) (lf 12027736546106405347394) (lf 105181121517887267174711324)) (node (node (lf 117108525703317) (lf 141304359002361) (lf 117108525703317) (lf 117108525703317)) (node (lf 16040452263) (lf 123157785346106) (lf 16040452263) (lf 16040452263)) (lf 1053962173398212802) (lf 1843297)) (node (node (lf 120409073868947) (lf 3211553) (lf 120409073868947) (lf 120409073868947)) (node (lf 104465954128022) (lf 136355146301546) (lf 104465954128022) (lf 104465954128022)) (lf 6107603027) (lf 131407143526567)) (node (node (lf 2885984291) (lf 3473749) (lf 2885984291) (lf 2885984291)) (lf 1135011022429913260) (lf 136903762043093) (lf 8389484589))) (node (node (node (lf 1679517) (lf 206716307046456) (lf 1679517) (lf 1679517)) (node (lf 58827831861283) (lf 3506559) (lf 58827831861283) (lf 58827831861283)) (lf 1035945575865442498) (lf 139103053717661)) (node (node (lf 118207768879251) (lf 3195139) (lf 118207768879251) (lf 118207768879251)) (node (lf 3557187619) (lf 2064508) (lf 3557187619) (lf 3557187619)) (lf 14832738501) (lf 141302345474265)) (node (node (lf 85837127663781805736280084) (lf 3162411) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 136901614280873) (lf 14698569923) (lf 66527500755017)) (node (node (lf 8338730055520019054755) (lf 3162463) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1144019321196232862) (lf 136904298930329) (lf 69826572574767))) (node (node (node (lf 3422740499) (lf 8523833435) (lf 3422740499) (lf 3422740499)) (node (lf 1053944579064422562) (lf 98967321215016) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 128106595147913) (lf 69825498701855)) (node (node (lf 10330428896601853558792) (lf 3227913) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 31339638579237) (lf 128657088397396) (lf 31339638579237) (lf 31339638579237)) (lf 13893198023) (lf 6913024035)) (node (node (lf 6375612447) (lf 3440955) (lf 6375612447) (lf 6375612447)) (lf 94905178124557991190806554) (lf 121510330671253) (lf 136904835915945)) (node (node (lf 98967590576290) (lf 3424615) (lf 98967590576290) (lf 98967590576290)) (lf 15235342531) (lf 122610379350227) (lf 140203907735759))) (node (node (node (lf 29138736029715) (lf 69827243532351) (lf 29138736029715) (lf 29138736029715)) (node (lf 4228259887) (lf 109963242962996) (lf 4228259887) (lf 4228259887)) (lf 50033081278531) (lf 123710025162911)) (node (node (lf 7969822190145161576584) (lf 3227925) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 103915996881045) (lf 131956025983066) (lf 103915996881045) (lf 103915996881045)) (lf 114912858317001) (lf 565285)) (node (node (lf 14966841503) (lf 3408201) (lf 14966841503) (lf 14966841503)) (lf 33539064504349) (lf 12617996332616565440534) (lf 109412288176132714901618730)) (node (node (lf 15503515811) (lf 3342703) (lf 15503515811) (lf 15503515811)) (lf 117111747289283) (lf 53332555817037) (lf 7584211025)))) (node (node (node (node (lf 145138219417609) (lf 811059) (lf 145138219417609) (lf 145138219417609)) (node (lf 128104984289445) (lf 3375485) (lf 128104984289445) (lf 128104984289445)) (lf 127007083520195) (lf 123709890977949)) (node (node (lf 954848893111279762) (lf 141304358969569) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 62125695672361) (lf 136351925076026) (lf 62125695672361) (lf 62125695672361)) (lf 630859) (lf 1585320401457348688)) (node (node (lf 981886983818403986) (lf 3522851) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1515577) (lf 138554572243056) (lf 1515577) (lf 1515577)) (lf 5839151171) (lf 1071984270166999206)) (node (node (lf 3422904355) (lf 3408215) (lf 3422904355) (lf 3422904355)) (lf 1564735) (lf 123709622509721) (lf 8389533773))) (node (node (node (lf 647199) (lf 136904835801273) (lf 647199) (lf 647199)) (node (lf 129204361732267) (lf 1245208) (lf 129204361732267) (lf 129204361732267)) (lf 12101424440460528091144) (lf 9298167940976811278492)) (node (node (lf 10671546515) (lf 3260675) (lf 10671546515) (lf 10671546515)) (node (lf 11289668610479358230546) (lf 119860189937736) (lf 11289668610479358230546) (lf 11289668610479358230546)) (lf 5436465223) (lf 8302034753247350751392)) (node (node (lf 14832345243) (lf 3178801) (lf 14832345243) (lf 14832345243)) (lf 1531963) (lf 51132995625029) (lf 7584161833)) (node (node (lf 3557072931) (lf 3375457) (lf 3557072931) (lf 3557072931)) (lf 5570601027) (lf 9150562459341049888920) (lf 69826438324271))) (node (node (node (lf 82814444134824463330082835) (lf 8255135803) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 401453) (lf 116559507521576) (lf 401453) (lf 401453)) (lf 119310502109321) (lf 69825364451407)) (node (node (lf 101715094462613) (lf 3260685) (lf 101715094462613) (lf 101715094462613)) (node (lf 33538930286613) (lf 139652204838996) (lf 33538930286613) (lf 33538930286613)) (lf 16040714439) (lf 15504007363)) (node (node (lf 4228112407) (lf 3162431) (lf 4228112407) (lf 4228112407)) (lf 103916399648923) (lf 972894631594852500) (lf 132506789159081)) (node (node (lf 56628003282983) (lf 3391851) (lf 56628003282983) (lf 56628003282983)) (lf 1613893) (lf 121510733439131) (lf 131407411994799))) (node (node (node (lf 29139004497941) (lf 1720444884831944766) (lf 29139004497941) (lf 29139004497941)) (node (lf 7449468971) (lf 123157382692916) (lf 7449468971) (lf 7449468971)) (lf 120410416455883) (lf 140202699612375)) (node (node (lf 50031738740763) (lf 3277079) (lf 50031738740763) (lf 50031738740763)) (node (lf 846776247694688404) (lf 126458870415456) (lf 846776247694688404) (lf 846776247694688404)) (lf 132506252353743) (lf 13208364209916567371846)) (node (node (lf 53328528777241) (lf 3162443) (lf 53328528777241) (lf 53328528777241)) (lf 68723570810925) (lf 122610110881943) (lf 129207851638955)) (node (node (lf 31339370061863) (lf 3359091) (lf 31339370061863) (lf 31339370061863)) (lf 116561655931074) (lf 68725718605909) (lf 132507192074449)))) (node (node (node (node (lf 11275534473) (lf 1859763) (lf 11275534473) (lf 11275534473)) (node (lf 128105521225897) (lf 3473789) (lf 128105521225897) (lf 128105521225897)) (lf 118211393151171) (lf 139103053766861)) (node (node (lf 1237015) (lf 141304224686305) (lf 1237015) (lf 1237015)) (node (lf 132503030849705) (lf 1736788) (lf 132503030849705) (lf 132503030849705)) (lf 6241755205) (lf 1585320401323032608)) (node (node (lf 4093878299) (lf 3162407) (lf 4093878299) (lf 4093878299)) (node (lf 66524279021593) (lf 139654889193596) (lf 66524279021593) (lf 66524279021593)) (lf 102157552558725185994768402) (lf 1908841)) (node (node (lf 11476967587) (lf 3539287) (lf 11476967587) (lf 11476967587)) (lf 1432213954964602910) (lf 123709622493385) (lf 13429788193594112835628))) (node (node (node (lf 1695919) (lf 136904768684216) (lf 1695919) (lf 1695919)) (node (lf 102816082649251) (lf 119856968712216) (lf 102816082649251) (lf 102816082649251)) (lf 114912455614661) (lf 53332690034775)) (node (node (lf 963857191877664914) (lf 3416479) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 12148170899) (lf 131954818023496) (lf 12148170899) (lf 12148170899)) (lf 7449731147) (lf 9445746396616225063072)) (node (node (lf 12684861589) (lf 3375413) (lf 12684861589) (lf 12684861589)) (lf 33539064487963) (lf 1531274456545771588) (lf 66528037642313)) (node (node (lf 3557138469) (lf 3514795) (lf 3557138469) (lf 3557138469)) (lf 6644359235) (lf 52233044189267) (lf 110621361578709332567638062))) (node (node (node (lf 14161191059) (lf 141304224522429) (lf 14161191059) (lf 14161191059)) (node (lf 11611234469) (lf 126455112319016) (lf 11611234469) (lf 11611234469)) (lf 8560262142083443769540) (lf 105784551419033653416149022)) (node (node (lf 119307280507017) (lf 3211535) (lf 119307280507017) (lf 119307280507017)) (node (lf 11363464596172608782356) (lf 128657222615126) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 53331750412361) (lf 1053968771877191842)) (node (node (lf 10805829783) (lf 3547567) (lf 10805829783) (lf 10805829783)) (lf 102816351084699) (lf 52232641470535) (lf 1080992019110232232)) (node (node (lf 96218610196643) (lf 3244397) (lf 96218610196643) (lf 96218610196643)) (lf 5704818755) (lf 120410684874907) (lf 140203773452463))) (node (node (node (lf 10182836931263069331474) (lf 141304358887615) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 11879702699) (lf 136351522422836) (lf 11879702699) (lf 11879702699)) (lf 129207314784459) (lf 140202699579599)) (node (node (lf 102815008792731) (lf 3490073) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819308711) (lf 138553498501216) (lf 12819308711) (lf 12819308711)) (lf 132506252353737) (lf 13208364209366475784230)) (node (node (lf 123705863954585) (lf 3342667) (lf 123705863954585) (lf 123705863954585)) (lf 103916399665325) (lf 122609976533143) (lf 129207784521898)) (node (node (lf 89464347826477860678582308) (lf 3506547) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 47833655337027) (lf 68725987057749) (lf 141303419314385))))) (node (node (node (node (node (lf 141841429446674) (lf 1085498367650955440) (lf 141841429446674) (lf 141841429446674)) (node (lf 92919941079177) (lf 3424633) (lf 92919941079177) (lf 92919941079177)) (lf 56630687883331) (lf 68725718556701)) (node (node (lf 117108525670547) (lf 140754602934462) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819226795) (lf 116560715481146) (lf 12819226795) (lf 12819226795)) (lf 981897982156300482) (lf 9371954918371161129118)) (node (node (lf 102815008776339) (lf 3277083) (lf 102815008776339) (lf 102815008776339)) (node (lf 12013854871) (lf 138553901154406) (lf 12013854871) (lf 12013854871)) (lf 1080987069898653896) (lf 131407277777063)) (node (node (lf 123156108116120) (lf 3375445) (lf 123156108116120) (lf 123156108116120)) (lf 139100905971885) (lf 999917328870719638) (lf 876621))) (node (node (node (lf 630829) (lf 206716307046456) (lf 630829) (lf 630829)) (node (lf 8560118009301034123400) (lf 3408255) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1035941177416278210) (lf 139103322218701)) (node (node (lf 1252047977422446610) (lf 1157563659344281824) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 131953275011240) (lf 1917034) (lf 131953275011240) (lf 131953275011240)) (lf 14832738507) (lf 141302345490641)) (node (node (lf 4093878293) (lf 3408169) (lf 4093878293) (lf 4093878293)) (lf 16711622825) (lf 14698602707) (lf 66528037642343)) (node (node (lf 15235080355) (lf 3539291) (lf 15235080355) (lf 15235080355)) (lf 140200551866527) (lf 136903762026649) (lf 62129856897103))) (node (node (node (lf 3422724115) (lf 8389615707) (lf 3422724115) (lf 3422724115)) (node (lf 1053937981860438178) (lf 136349643374616) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 114912455614601) (lf 69825498701911)) (node (node (lf 31337759301641) (lf 3383707) (lf 31337759301641) (lf 31337759301641)) (node (lf 12550824083) (lf 119860995244116) (lf 12550824083) (lf 12550824083)) (lf 14027448519) (lf 811043)) (node (node (lf 2214846491) (lf 3522869) (lf 2214846491) (lf 2214846491)) (lf 94905178124558541550665754) (lf 121510599237829) (lf 132506789404873)) (node (node (lf 99517413531813) (lf 3506533) (lf 99517413531813) (lf 99517413531813)) (lf 15235326147) (lf 104576584825608357357895706) (lf 140203907735783))) (node (node (node (lf 14161240211) (lf 140754468700348) (lf 14161240211) (lf 14161240211)) (node (lf 846773498580123812) (lf 139649252048936) (lf 846773498580123812) (lf 846773498580123812)) (lf 8560262142083443753096) (lf 123710025195679)) (node (node (lf 7969714099905612644488) (lf 3522835) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 99517816152213) (lf 123159932829786) (lf 99517816152213) (lf 99517816152213)) (lf 62128917192777) (lf 6644342821)) (node (node (lf 14966579355) (lf 3227975) (lf 14966579355) (lf 14966579355)) (lf 855786745484361882) (lf 1540282755446358038) (lf 7181459499)) (node (node (lf 15503532199) (lf 3244399) (lf 15503532199) (lf 15503532199)) (lf 11953868503918762827842) (lf 999919527894007962) (lf 9372026984762097385646)))) (node (node (node (node (lf 13020446866) (lf 1007699) (lf 13020446866) (lf 13020446866)) (node (lf 101716168335497) (lf 3539321) (lf 101716168335497) (lf 101716168335497)) (lf 12027736550504854511682) (lf 123709890978005)) (node (node (lf 117110136316053) (lf 141304359002353) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040583343) (lf 126456320278586) (lf 16040583343) (lf 16040583343)) (lf 1679437) (lf 53332690051153)) (node (node (lf 837756402579759250) (lf 3244321) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 101167016493206) (lf 138554169589866) (lf 101167016493206) (lf 101167016493206)) (lf 5704933443) (lf 127008828350631)) (node (node (lf 2886000675) (lf 3490133) (lf 2886000675) (lf 2886000675)) (lf 1135011022429913244) (lf 119311441764505) (lf 1024113))) (node (node (node (lf 1679533) (lf 141303956185305) (lf 1679533) (lf 1679533)) (node (lf 10994736874783114616866) (lf 92369177608216) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1646665) (lf 9298167940976811344076)) (node (node (lf 10671562903) (lf 3219847) (lf 10671562903) (lf 10671562903)) (node (lf 3557187603) (lf 2080894) (lf 3557187603) (lf 3557187603)) (lf 990906280989769924) (lf 141302345441489)) (node (node (lf 10805813403) (lf 3195179) (lf 10805813403) (lf 10805813403)) (lf 136901614280857) (lf 14698569875) (lf 57731273269289)) (node (node (lf 1351717) (lf 3277151) (lf 1351717) (lf 1351717)) (lf 1597507) (lf 136903761928345) (lf 69826438324327))) (node (node (node (lf 5570224147) (lf 8523833403) (lf 5570224147) (lf 5570224147)) (node (lf 1417261) (lf 102265856147496) (lf 1417261) (lf 1417261)) (lf 119311039013061) (lf 52232909938767)) (node (node (lf 10330428900450345598984) (lf 3178765) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 31339638579221) (lf 131955623329876) (lf 31339638579221) (lf 31339638579221)) (lf 14966972619) (lf 7181459523)) (node (node (lf 2080595991) (lf 3522875) (lf 2080595991) (lf 2080595991)) (lf 105016045559979) (lf 990910679573217476) (lf 128108608430249)) (node (node (lf 98967590600869) (lf 3457383) (lf 98967590600869) (lf 98967590600869)) (lf 14161633475) (lf 122610379350219) (lf 140203907735727))) (node (node (node (lf 46730922074131) (lf 69826438225983) (lf 46730922074131) (lf 46730922074131)) (node (lf 7449485359) (lf 116560312827956) (lf 7449485359) (lf 7449485359)) (lf 58829979607107) (lf 140202833862863)) (node (node (lf 7969822190145161560200) (lf 3277077) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 846777897163571364) (lf 136354072559706) (lf 846777897163571364) (lf 846777897163571364)) (lf 132505178595533) (lf 1603338648525766692)) (node (node (lf 8191210140627843104918) (lf 3424585) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723570860085) (lf 119311441748167) (lf 131407411962059)) (node (node (lf 15503581351) (lf 3441009) (lf 15503581351) (lf 15503581351)) (lf 117111747322053) (lf 68725987057755) (lf 7584210993)))) (node (node (node (node (lf 145140366901257) (lf 679987) (lf 145140366901257) (lf 145140366901257)) (node (lf 128105521160357) (lf 3391869) (lf 128105521160357) (lf 128105521160357)) (lf 118211393167559) (lf 121510733455565)) (node (node (lf 954862087250813074) (lf 141304358904033) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1369155862660497452) (lf 138550948364346) (lf 1369155862660497452) (lf 1369155862660497452)) (lf 5436448837) (lf 1585320401457348640)) (node (node (lf 1286173) (lf 3178789) (lf 1286173) (lf 1286173)) (node (lf 31339638497305) (lf 139654083887216) (lf 31339638497305) (lf 31339638497305)) (lf 5839151123) (lf 1044962122311188646)) (node (node (lf 6644129827) (lf 3424599) (lf 6644129827) (lf 6644129827)) (lf 69823216705583) (lf 136903762043081) (lf 8389533741))) (node (node (node (lf 148439304618014) (lf 140754200363224) (lf 148439304618014) (lf 148439304618014)) (node (lf 102815948431523) (lf 109961363914776) (lf 102815948431523) (lf 102815948431523)) (lf 12101532526851584983048) (lf 9298154428528259072156)) (node (node (lf 118208171532435) (lf 3293443) (lf 118208171532435) (lf 118208171532435)) (node (lf 1482931) (lf 123158724870216) (lf 1482931) (lf 1482931)) (lf 6376005711) (lf 9445746397716005191840)) (node (node (lf 10805813397) (lf 3211569) (lf 10805813397) (lf 10805813397)) (lf 34638710399027) (lf 51132995624981) (lf 8121032777)) (node (node (lf 29140078370853) (lf 3408225) (lf 29140078370853) (lf 29140078370853)) (lf 6644342851) (lf 9150593986187843141784) (lf 69826438291535))) (node (node (node (lf 10134659219) (lf 2072701) (lf 10134659219) (lf 10134659219)) (node (lf 368677) (lf 117659019165736) (lf 368677) (lf 368677)) (lf 128106595131529) (lf 69825364451359)) (node (node (lf 119307280507029) (lf 3293453) (lf 119307280507029) (lf 119307280507029)) (node (lf 31339638464533) (lf 119861129461846) (lf 31339638464533) (lf 31339638464533)) (lf 16040845519) (lf 15504007331)) (node (node (lf 6375596055) (lf 3277119) (lf 6375596055) (lf 6375596055)) (lf 103916399583387) (lf 990909030104334484) (lf 136904835670185)) (node (node (lf 56628003266595) (lf 3457387) (lf 56628003266595) (lf 56628003266595)) (lf 46734143692867) (lf 121510733373595) (lf 140203773485263))) (node (node (node (lf 46731190542357) (lf 1720444884026638398) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228243495) (lf 126455917625396) (lf 4228243495) (lf 4228243495)) (lf 129206509478091) (lf 122610245099679)) (node (node (lf 50031738707987) (lf 3326231) (lf 50031738707987) (lf 50031738707987)) (node (lf 846777897163456660) (lf 128657893703776) (lf 846777897163456660) (lf 846777897163456660)) (lf 123709085556937) (lf 13208364209916567371814)) (node (node (lf 1297054836638056472) (lf 3195211) (lf 1297054836638056472) (lf 1297054836638056472)) (lf 68723570810909) (lf 122609976631495) (lf 130857656139978)) (node (node (lf 31339370061861) (lf 3391859) (lf 31339370061861) (lf 31339370061861)) (lf 116561924366530) (lf 51133398294557) (lf 132507192074417)))) (node (node (node (node (lf 13423018121) (lf 1728691) (lf 13423018121) (lf 13423018121)) (node (lf 6789194545579406164104) (lf 3506557) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 127007486173379) (lf 139103053766813)) (node (node (lf 47830433718291) (lf 141303956250849) (lf 47830433718291) (lf 47830433718291)) (node (lf 132503030833321) (lf 1753174) (lf 132503030833321) (lf 132503030833321)) (lf 630853) (lf 123710025212121)) (node (node (lf 6241361947) (lf 3211559) (lf 6241361947) (lf 6241361947)) (lf 12416622761) (lf 14430150867) (lf 7584161895)) (node (node (lf 12013838499) (lf 3359067) (lf 12013838499) (lf 12013838499)) (lf 12819325103) (lf 136904298930389) (lf 1957999))) (node (node (node (lf 13825851550) (lf 1153058409375531192) (lf 13825851550) (lf 13825851550)) (node (lf 129204361715875) (lf 123155503644696) (lf 129204361715875) (lf 129204361715875)) (lf 119310502125765) (lf 53332690034767)) (node (node (lf 1253401) (lf 3449251) (lf 1253401) (lf 1253401)) (node (lf 1532083) (lf 136352864600136) (lf 1532083) (lf 1532083)) (lf 6375989319) (lf 1859683)) (node (node (lf 14832345237) (lf 3391797) (lf 14832345237) (lf 14832345237)) (lf 34638576115755) (lf 1531274456545771540) (lf 66528037642281)) (node (node (lf 10773132750418941878306) (lf 3375461) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 6644392003) (lf 51133398278171) (lf 132507192090855))) (node (node (node (lf 10403111059) (lf 17181941980) (lf 10403111059) (lf 10403111059)) (node (lf 12684992683) (lf 128654135607336) (lf 12684992683) (lf 12684992683)) (lf 7969930299079227113608) (lf 105785658228184424664121374)) (node (node (lf 101715631349909) (lf 3244303) (lf 101715631349909) (lf 101715631349909)) (node (lf 11363446580124630417428) (lf 131955757547606) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 62128917192783) (lf 860259)) (node (node (lf 12819112095) (lf 3227973) (lf 12819112095) (lf 12819112095)) (lf 855787295844221098) (lf 47834326425623) (lf 1117020816129196200)) (node (node (lf 11342766243) (lf 3309933) (lf 11342766243) (lf 11342766243)) (lf 46734412161093) (lf 999920078253867210) (lf 9372026984762366017742))) (node (node (node (lf 10182981046451145187346) (lf 141304358756543) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 11879702695) (lf 138550545711156) (lf 11879702695) (lf 11879702695)) (lf 120410416439491) (lf 140202699579551)) (node (node (lf 120407194837147) (lf 3522841) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819308695) (lf 139653010145376) (lf 12819308695) (lf 12819308695)) (lf 1008921229322191048) (lf 131407277777123)) (node (node (lf 123705863938201) (lf 3178833) (lf 123705863938201) (lf 123705863938201)) (lf 103916399665309) (lf 999917878962176198) (lf 1071985919098699946)) (node (node (lf 89464347826474012186542088) (lf 3539315) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 56629748359235) (lf 53332555767837) (lf 141303419314353))))))
set_option maxRecDepth 524288 in
private def p2456281 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xda3b6c03711be22cc49081d888e31db424a847093932724691c8c714062092690c07505b9313e03c8c4e9a3f1d3c3894d1d83ce0c4a467c8cf0051346e61c88289a33142c68bc0790a7d345618d882891570abc454c8ab1151344e20285629a23209403c8d0f941a230c29f4d0d80f20b72624c5271891342e01b87bb11c626c44f54975942225d21c7c3c3094a0fda1c6c38f00560e32684c19b06020bca683c5210bc134160f382269a0707ac38b4d018a4e147c31b4cff8f9607ac38a4cfd9796121a66ec42319b90fc625683f099f712b41fb4cf999f21ccc39a8a5281a30c5c00980d099f32af439d8a6099ef33dc55c873b14b933de391872514a533d62c084450b0d2dd630f8b74997f1064389493f997e24fa61bc58f186d33ce3e3880299e307440ff4cef975a2092676c80b0506200a675ca05104933a60ef830e99cf207c1864ce5945222fc412497193e625c2671c1c719c30adc1794cdf8cd2105c2c24cdd8f921c4a66dc2b9170533660e8871a99af07b41874cd58c7a1a5a669cc1114093346194883a999f0cbc41d4ccd865e20e2665c6d30e2533266088542998f07441874cc598062852661c59b107933063e08bba997f28644934cbd8c8e321c65dcbeb0ac5265e5048996997328944c94a23944621c24abc037073623844f48956996f0e1c4304cb58d921c9c659c4050de932c62908820995f18644324c7391e2284448544b7896e31ca4d9c62310cd26b650889ac91cb26cc45dc03711762392656c36f068d32ae273869a99532724512896a994f144c31e85c4994b20743bc4ca3821a179a637c52718dd26264c48a19136d328640b8540993f0f042134c9d8f6e21c264dc323107932661c08864992f04341b34929941224a264ac16d05160eb2649cc1b17a12cee59d894099231e94647c6c10de9323636086f899171b043d2871f0ded32260f38714974b0afc5d24c878c8e21d2642c67d19071f6c4414c8188361c4a63fc1e7183d31f64388c7b980626d2614c8851852221a5bec28b007d288e5be8a2298f31d1441b4c77864620ea63ac64b0d3631ce25c887098e3286449f4c6f8cc216024e0ca19138123f64de88fc980f2cac3d28c0698db1d4441b4c6b8836161237ec7af0df931a61f7854e917f22fc503490194222402633c757181d319643a84c310e5318e15c836098c300dc07d88dd1207284c4814c5f8ac613044384c5d8f5621c262dc38106c1316615f830c98af0da44304c5589ea2022629ca0b17521bda628c89d10bd313e285854092570adc191830c918323044954c4d9122217a625c819127a28944fa4c498ce6120c2f34c4787da153a622c8c7144621c2621c7c7110931062108586987f18ac42f4c3d905630ee42d8c39940a285e50c8a16986f147c2c14c358b2e20da45ec8bd139530ce3208874986319ac2c04c2f8cee161a616c38110c1251e29089469857309416d49478c1e1782462c8c5128d30a633f8c278f9e00fa611cc231311309649f8c23917a28144144c219056281450c893f05bd307e15b831f061d30762a088c39186263a60dc541138b27144f9898c98330b7c60bc98f182b26f44a24c1392da304650c8988981f0cb441e4c0d85be1bbc605cb9712853026311854e980f21cc602ca03180728945114c018dea2ffe5ea8a0297fb19d42c34bfb8bde216a5fcc4030de92fde4b889f314152fd651188c7140620a25f9ca0112412fc61a28949918e25225f7c41b17c125ce461897297db188c42f4beb932e28245144be988361c5a5f3c8df12cf28044b34be58d922062327c5130c9e10242b14be387f61bd25f0c51f0b16160a5efca0310552f764158bab975624fa5edc2b706460c3a5ecc745113e20da5ebc2ab06de0b6a5eaca2513912f4e256803097a30f8c3774bcf828218d4253877c979b22542d6883a9797129c42f4bc98a3e16342c04bc789aa2ef25e2c7dd09aa00fa5e1c2430efd2f060f0874d0e2d2efe3df877e977b0a3c01f4bbb9126220a5dcc6c30ed92ede40f83550bc12ed6119836297670e9c5d8c3a5007d2ebe3e6888f11052eb64e08bab943228125d4c9f3139d2e9e035853e974b0e8c1b04ba3874e19fc4454ba18a4a20825c6c8cf17192e7e0a08360973b0d840b685e0973704342f04b99899e00fa5cbc8c113892e564078b9387c614f25c8c5670a7e2e3e5be8992971b1e4c0144b8b8746222a5c4c2bf06c12e1e33d8b858cf200fa5c1c6d310412e06456800696ff01cc29f4b7d918e261a5bdc1d106252d4600381bd16a12de62f28b778a5e14b40074b758c3a00c25b9c38516e30e0c0184b6f858a2db6163800e96d70afc1af4b69911a221a5b3c47d00612d963ec8b638fae00fa5b0c8dd16bf00a445788d096bb1e8437b48a99152001a5adc6d9090a1df25acc6d916af1b6c0074b5580f62d4e0038b51805222a450888ce969f236c508897e969b0e0c4324b4b890619e42ef4b29903a2ca25a4c41b0afd2d1e1f18ab6968b10445a1c47f07a52d060038037115a284c46e4b3f91ba00da59ec78f15f12cee45f8a1a967327d45128a02966f0f1c1e18776966b0c940764b338a522cc6295800e965f078438b4b2d8166160a595c727104d2ca60f38716964f1c3c1894b2583860bca591c08f0aa92c863938824963f2c7c582871f16252c7e39087311605) (q (ReplayFast.packedGroup 6 0x236401448d391a600a245cc8d50051001e45c8006916f22dc00348b5916a001a458c8b1000d2f0e36d8bc29c8720a457d4d8980ca36226a5c52f1a9534263608e42996b0b0468447a18f4232d237ec6c90df939561608e5498b70ae462d4cff8dae33fa681c6d71a052efe3698bbe97831b5c5e04ebb908621ca741c25d1d05385e2528e169d73096c1514eb7857e395a75ac1410c723ace01783929d63120c2ef4be588461c6a4fbca1913ee2f92757c4830eed3ab640284cb10153aae24186d30fa61dda503ca291412281c69f4ea9803611924f9c48309b1275e4f989d693ab22fc41449419412250246eca1913a923464218e990f6600dc46e8a1311a21e343c580289d4f059c1b04ea58a262b12751c06d01953a8611d835e9d3f04a442d48db91b600da74ec4770eed3a6e33588869d33180c74bc37710b53a5632688749d2701d41bb82dc9d2304a416e48d7805226c446b4e8f8ca2144c2b14e8d903e0d82745c5ef158d22b64568006939f282c4f989cf140a28644fb86c10dea2064744c3bb08153296652835e92bf28044af4e878eae20e2742c05902620262741c19d03993a060d281a306bd39fe2f486969cfb09741af4e7b8f0a2b3273cc4f70d6939de3d78870969f13a45a780369bc319046f04e7584860d7a739c3d50ddd379e1638de69ce319d44454e6f8a4e2082736c1710d3539ae3c08acc9cd31d5c6c14e678eae20f2732cacf0f1e2b4a731c48107a539862898ac69cbf13e44034e5d8da61de272dc2850ef136260338d8892c728444b14e598f1e2b3a72bc1e7061539560f683129ca705a40b68bc89ca31cb420288251ada15aa6fdca1b1372180c6fd885a9a9b1b5c6a64e4f902220546fc88729ad70afc410835f06ca0e846b54e4d884a131c26a88069c970e845e34c2b902230aa724c62d0c5600c2314c6270c5200c2723c02d005e0e2a673c3290166339c076844d1c8e20ea673c137030605840af8ce70b01391e2c18585103e0c34187887f192939160b683ac9c871c844138bff0df138f617982ef027a025271ac2a9104138863a98d54985338d44498c291c7a0a043e78893110619ac71a8e2f1c422022720c9f7103138fe1f18ab49c7b38d471dc3ab007d38e63e78e37874a221271ac67d175d38ce5438a85151638c62868b929c5f165c6364e2d83760f8c4e24e2b84c60e2a714c2811009389e1d4803e9c4b0a044044e238a3e16342a94e2189fe12ac42f4e1f875619fc4434e1d82d2161a70dc5e10bc60f3c2444e198d821b0c58048bd903222f437a48db9422236a70bc3c3091135ce40c8d730ac5348e453888293c728444f149939a46264a70ac2ab05b5271629e89c50ddd304e38f83e30866304c29e4e138182354a708c88d1105383e44988369c1b210c6a04e0b83a21be2704c5d31041381e121877c931728244c5853c9c0b28244c54e03890a1dda2b0c5610871270e50489c29c030bfc41d48fb941223ea6fccdf9145537fe3ba85e692df28244b74daf8b1636ba6b0c3fb1ac137f63f987769bf7048c34b4df997521bd26fbc307104137d642588729be71dd41b34df18586043a6f7c7d1110537b615f88209ac335843bb4deb8f3e1de26f4c3e30a85379e02f83609bcb06ec16f4de3911e1f1c4414de1909a365a6efc4051bbb158c37a8ddb975226626eccc0510e1375e38f8c911af621d26eacd7b10e1374e0f087149ba31e7c3bb4dcf86d230ea6e6c3950615372e1fd8cba9b9330144134dc787aa36fa4f8c9f313e137162028dc389ce10ca6e0c2b9104136fe4128cd30a7936f62028d7f1b42158a60ac51f0afd263e4c78c1505b936ee3d28405197621c2298c009001a14c246fc8df006d36e62028568980330044124db7987220926dac03711c227a447a80a49b6700dc47089e9122205da6d8c2b7104126ee4de89ba9b5f147c5a44d4b801604346a54dad8f82222a6d5c3fb1b5302742b54da7903a1dda6d2c84906de216a6d1c3a31109368665c89b49b3f1f9c3bb4d9d811e03ba6cdccc510b536663d287271b2f33944384d95865203b26c9c7a10d921bd26c5c06b1b15364662b82da9b1f022417a4d8d816630da6c5c3d50aa936266ba88209b0f06ec3774d858b36333a6afc84b1abd2f9e5f380369b07165c41e4d8180f20b7a6bfc4e70d2935f640c86f7117b22f44fb4a23944614fa6bdca29139b28244e64c23984614fa6bcc6d30eed35de05980ec9aeb002400586dc9ae7265450c89f6971f142c20283e30ac62e3c29e4d7186d2216a6b7c1bb05c5231e4c988c7136a1a5a5c8c50b172135b665c8a029ad7019c08840e781ce0bfc0774d698a1614f26b3c4e71acb18f434a4d63834220826b0c79f0de9357e3d188709abb14bc0874d5b87f611826acc327061d33be39b8cef17a1355e1b488649aab0cb441c4d538a1614fa6a8c1730d352ce640c8b391055353e0f6871a9a9b07b438b4d4b8912179a6a4c88f10c1351e447885e9a8b10146a1c7af0de9350632388709a630c8c6984d3f8e42209269ec4050df134ee38e88249a731ebc37b4d378e72209269ac3d907fa10da699c515115134c615b82ee9a5f0adc17a4d2d8bfe34ae287851116a534a60358ce09a4f1d1444c88389a4b0b944324b81911a217a5b0c61910bd24863cf8806915b284c45648af915e0f745c048b396c2) (ReplayFast.packedGroup 6 0x257436286c70d86217c2f48f398b8a170407b88b112f23d342b14e3f9e9e3c2471f8ae514ae2b5c5388ad910ea06ec28685eb1e76289a71fcf4f0a163ce45798ae714b229cc5788875037628a45138f351c0a0c5418b8a3d10be20ec2f485af1c7e14f279cc50b1e722a0453a88750bd628a45138a2d1c0a265c4ae89bb0a7a354c2b185670b823d5634b83e307ca0f7409080431ea93ce679c887515fe3c7c5334f398556142c5148a271c0a265c473895d0ac63ce42f585c109763cf279ccafd14b606ec79c4f41910e3d027a9c78116293d067848f41151a2a1c54c8a6915162a242f58f0d0a1a25d4608895d1c6614f46a985c50b8210bc1ee807b00e63d444898cb9145a26d443a88710d2e052c25e827b1e333c6407c4f518ac6159c7a8814f130a03e415688b1120925d65438a8d1516143478685eb132a26dc51385630ace1a5434b887510e212d40a4827b117623544b48983120e3d4c2e289a31c0a38cc29e8975085e0f943d284e89ea70524025811901f125d65438a8b0a1a2a342f58e330a7a10bc1ee840c8acb03cc07a8995136e1a5434b8491096605dc639890b121a15944ba8b5f07723d4a7abc32910713d067a78f4114d53d5625d8f51130a0ac4458897911a63d4e3c484729ea31b043638f3e9e9f213c42a8af29e833d0454e4f4d897612542394f4b872e36d27a0caa11e8229427a4c2c103e13d1e4c28a269e833c2454f8f1f15453ce61558c1118e2261436086c50d8e2bd47a0831510721d2c55b83e31e713d0615582df1c2a01ec039836906d622c443188d30bd23cc278fc50d055617ac7a08995136e158c2b386950d2e12d40a48f1f062e31cc2e289a31c0a3cf44734c73829203cc07b817718e6029278fc4b5037614347a386c50d8e3cf44c38991129e23142e285c11c2a03cc07b84911e3d3cf636386c50d8214f46a983e300e63cf27a3c1bb0a1a0aac47389091032268c46188c50b8a17046a98e1501e6124403c836b1e8b05dc7a1c8b912213d062f5850d055630444ae89850a7a354c2e285c10d821b1436386c307c60f9403d807900e603d479f8563197226d434a8697096625ee0bb847312f6244279fc4bb1e7b103400389689e770aac60889851e6a14f4360831507c62b6c559874b10713ce629e8f378bd2217a79ac2ab182231c44c282df1c2a1b14363807b00e60dac45488cf1e6717ec798c3e50a793cbe23988b112f13cb653a8f2b94e618f45384f2995922b1c31e8ac49e4f1b043618f230c7a3c9657a87d115ed3c8e56e87d115b53c5e3628f169e4328fc78d8a3c9ddf3c2458d8aff14ce2a645728eef15aa2bcc54081bb0a26209442a85eb06320aac5028dbf182231c44ae898507ca0f7429f82db0b8a1b1c022811b1e3f0dac5a94f1d921605da78dc50d0bd61a5434b84b711aa24440bb81190242171429f8e0513453c664818b3e9e2b0c645378a7514e61ce42f5850d104a37845028a03141a30444ae8cb9180626ec2e2887501ea0e5c78a4f178d8e2d0278aca6f14ea29cc53885eb0a1a158c29f86970b8a159c2608121008a030459f88eb00f93c4e28985669e231a5c63a85fb11653c3e528831914d53c36427884d15153c267848f0b15ce194456c4f0b8c82191c56b4f0995fe2b9431e8af29e0f08d43bd4f058aaa0f042c14f038cfa3c0633f803e9dff132426984649dfb003c1e685829df7294477cc73515513bde27284df11653bd62278453100d3bce18e801304053bc657f85ef15e53bbe39c8a669ddb0a2414681ac9dd707ac38d4ee98f0a2c32773c2430ef13b9626787769dc71d1c3894ee1909221145484edf8992141276ec4d308593b6e423884515d534e63648d389db32bdc2f78aea9daf059c0874ed58f0a2c42769c78f0f0a2c2a768c4e7002610e2767c68109ae1a1c01c816b0fce1c142c14ecd89ae1f9c765c0390d111a1636d82bb10411a06342803b0d013b260b585829d8f21244218a989d8b148c761c6d910413b060b580bc9d7f0fbc22f4ebd87d6117a75cc6d50e25390617882f705760722673c00d0352121c3bf4c91974218d42a74ba18aaa04fc2a74a25857a2e8250cc0b90619284e42388491515284612d877893eb002415e89f494131c5438d84490ec12806016810e93ff1cfc41349fd83762f5a4fdc71f14b927e62e7877693eb02244f4c2f305e209940e449db8a42121423e85cf07e6153a4dec5a313631d2c41e44438b4a20f428f80b319ce2f8407584430aa9269616082c3001d268624283d2933f1c7c648495b84fa3ae2014c95b0051001e4ad800691ef256c47b492592b6249201bc9b1006d22de4d888b691ab27a446a48b993d222e245ac9e9116925ee4f4897a8a3b280428e48b1940222c248cca01123123ce50088f291db280447648cd940223324cdca1313b525de5098976925f284c49748eb942623aa4aaca1112a924b6508892c923b284448e48f1942223c2473ca0911cd261650c8e4092bb28644d0494b9432252a471ca2511c5236651288d8929f28944cf419992ba066202ac95d00a924ee4ae894e91ff257447f4915937a2692489c9bd133520664ff8818921327f440c48e793f22062471c9f5103123864fd88188a3b261428e42b592760ad20ccc915033123664898198825b2424096405591ce015201bc8e3006d235647080368053))) (q (q (ReplayFast.packedGroup 6 0x14d461a8a3d0b3620dc41d871d062a303261ac1bb062e0b7c4a18945172e23f437780d10e3a30d455a498b9542262c5554fbf8b061604210841d0d0e00e40f8498b9e9e21d41cb839905562a7428685eb13153c862f5850d05560c5c03c8d17130e26444a788c50b8a0ce416e498b83763efc2cd85971f823c8451b89b907c6262a7e0c31718313efe41d83151eba306603c8c191a2d3ede51689bb144e25745148e0505563edc5688aef0a1a17ac32088e7000f345c2e285c101e603dc07a83bf0d861b1c4568007121a25f40bb8699092212cc2394fb79f6e2a827dec5e91afd3eee287851111513ee62fd8f8e9f6f28a47028fb5062a0c5c41d859b0b2e28e451b8b938a1a17ac5c94fb583763ece514894118af315c70a4fb19afe2ac27d7c59b19a131e65518c7914d53ea628d88b098f32abc2b28a5118f20c641558739104e28147d48aac9f5b1bbc59f8fab893e2d7a7d4c1bb063231c46c84fa78f3a00a44f04c799e0a31e438e8fa315553c163208aa098f33d3c7d38aad15563d3c55281bb0556156c2c68fa31e4a31e441d8a9b1552139c782896d144e21d44388399072e1eac7ae801311be10e421d89670762103a782c3150b1a147c6388d8b05be1afc0358e230aaa18ac1f983c11e0a305476783010e353e9e5568aab0d821bc40dd82ab0a3e16347d1883b062a362c4938a2710ea21c464e8f8107320e5c3d287511eba2a6c00988db0406217c49a8e49049e0a5a7d2c78114c13e8e2c688369f4306ec6c54f9f8ea21e0458b4d8b938231c43778d8b05bd3e7628f858f1f3702cc2c04f998a3226127cbc1d503a62d027cacc5705b93e4e2c7854e9bb337644134f918bda3e3e27086949f1b36bc5f78c8109ae05ac3434f8b960a3da452e4f8981660c327c3c36b036e0b6a7c2ce4910bd3e0e28d851901ea2d027c0cf7310e13dfe4c4853c98fb1e9463e8d7e9efb05043184f7b97d621c27bcc0790bd614fa7bbca2710e13dd626a84249ee72a947b8c7a515513d9e2d2845c92eb131c27f45658d020cd44ba85651ece2a7a7b5cb3f0f0e2d7a7b3ca6b1e123d3c5518f671ed62a827b7c399072e22ca7b5c2ab0a26238c5018f6b16363da45334f6b8556144c4c28a271212244c4718a0310ea21c41ca879f1ed6298c69f8829104a35cc2b38a5d062a1c741fd809d0e263db640e830c9ed714cc0dd8f658556144c4c28a2710ea242448a891311c624f44da8f651ae53da618c88289ecf2a8c7848f4f155e2a8452888130a6606ec5558319105228145018a0d18e2257465c8c031376158c2b38f2910e93d9679485669ec72bdc36189848acb3c242b28a9e9ec3030434b45658aca2a827afc74510713d7641d8329146915962b28aa29eb728d47aac5a719a115962b28a6a91d303dc5a9456594a23d3c2b288e90556144c7aa8985144e3d427aacf391ea321d45574f398d861b1c36285131452289c4cb895d1e7123a62f4885f155915960dd82ab0a2614cc7a788e911c624244c28d73136a24f44898915144e159c79485651e6e2c722b2c1bb0556144c2e285c10d2e0ce417080c10ac93cb647688d29e5305541cb88710982235446d88ef12223ca42e2869701e63cb2794c2ab0be217b4467836b05c23854021831700fd23a655686c70d8a06ec15585130a663d3c7948c7112ba3d442e280f301ee0ce41708e15062e01fc45488e89ea317a40dd886306d238547a0c315062e20ec2d38a349e5b0ce40bb83171c293ca636186c50d82144c7a78995136e289c2b1856702aa3cdc34a84b5155e0e5c4388e33006e35fc4f587ba9e4f168c792c74b106d38ce1cb887109822f9c20649759e820e544ba8e3315053c7e4ae85c51ea21702777c8f3014938ce7778f291e3e3c8c7968e3315ce2b5c2858f589c671434719863d15c23d3452b4f1f9e4a21544298af11e3e2baa792cf2d05563d545718ad715b2384428685eb1e4e238c4c38f249eab2a8c31e8aa09ddf3bbc791c85515413c7e7088f15851e1f5c71d4eef9dde3c5452a8ac7158a29bc568851305560c644148a05130a3c8c4414f159e2a2b8452b8ad714e22b6418c81bb0a1a3c7a78ac50b1c663c545268a7d14e61ce44128a05140628346088cb91376158c7aa85669e2b142c78a8f5994b22bbc7a6c1bb06323c7e4148f3514093c56155850b0bd63c7c5318f1511c624244da8a031226245434b8d150ace31cc2e24f159e3e3c544414e3394b62bec53a8319055620a450289851c66220a777ceef15393c8e36086c315961f445664eef9dde2b8c56b8a7115b2384428682ab0bd63c944c388e30d821b0c7914f258a7e14f403c83e31476390c5594eef95422a8c53585eb0a160aac78f8a651c223c5448488c31ddd3c5636086c314ba1f4452f4eef8a1614fc29e807907c628bc5298e438b5e334271fc53b05c138ce36086c31e4925d678489751e9e38fc77788751452289c5168e05132e22fc4dd8e331e2a3d3428985630ace3d5452a8e4315a13d564ae85eb0a7e17047aa853c9e9b2b847218a569e770aac4c24f1594b22bbc721cf15105138ce52d8afb1e2a390a4bacf09151a2a1c54c8a6915162a242f58f0d10ea25d42868a29182225744cb8e331ad2354c2e285c1085e0f7403d80731ea138fe7848f4f1c7e2b545638ac514de2b4c43a8513055628a4513899711ce) (ReplayFast.packedGroup 6 0x16bc802883f11ce1c7429c46cf94a20e5c1cc85bb202a2bec18c882906320aac1b78a051406285c638894b1b4a3cd470a8fc905ba12840d880730a6e233c46988b111c6240449686cf01f608bc1a550159fe6404e2fe8da5143e26ec50a8c0314362504702839707320aac1b78e151f92262c16e81b100e640461ed8fd38c963f4a1edc8db07b62cfa29ac53514d5403e3618a78a01b29ec3d28a7680e3236c59f8f591ff6308c29e83e507ba233c03888aca0171d1c64050098b323e6a803c8db167e3d648038ffb1845401e03b806f07b7233c1ed88ac915f401447186ef056222ba802c6c70d8a22b2801c6471f9514d629a8aa2a0031ebc57b4fff9aa612742a04ffd95f21e8c57b45358a6a2ab27fdc50f0a2222b27fac04b014d1a4e4a288fd1186250c4b88b9700f2004c1f18fe501a21a4c21d4f4b8346091272ec3991e9531e6293859b1f3514d663c85351fea39727fcc07b00e6233c46988a9119a3fde0e9801703fd3fd64278aae9b8f17a46e34e5d9cba2aba79ec50b15c9397672e8f3d1fea3c3c5314fed81663fb27facf3d1cba3fce18c8aaa9fe3149c7f585871fdf19cc01f4fed8b32106c2c14feb884600fa7f4c8bb11be25a447980a500e610347ebc3e30a813c467eb81771e2109be1558829140a31c416f807900e6262c7e48a0d1376280c6018a0b1182252c43988750c9a192c1378fd111b62cfc464890b126a233c4818f5902ee03ec34e834d09c213940c78017052e07ea137c26f04ea09e40fd834d03fa03ec3a189051fcf233400b4fe587c61cec29e881317a13f8e137827903f93f7613a88b29fa320a45028c111fa13f6e0da8829140a31c47e4894b05563f747f182d91fb53f8e4148a051822308c2a18fbb07ca233a7e8c8db11be2cfc4678f5907b63f744584f3d9cba16ec5288f3d1fa218ec326864b0c8e2aac54f85271fc221bc4148a0518e23f244a582ab10c2217c1b485e9068e0d147ee8c609fc320a45028c7113163f2450689bb18220aac439839711b6237c59f890b119e3d641ed8fdd116206c416f8079146a05dc059869d0b0213847efc59915353f76288807318450f6e28783db0a793f6e1a38c6106893f4679e82ab10ea0e641cb8aab105228145068c7113763f244c58f111fae3f440bb4fd79216243446d8f591fa712dc34a4fd180f20b7c0d88fd29e7b28a445f8829155539761558a511cba0c5418b8f3c9f6b26dc6bf4f3d946a3f447ae85af10722a7c54d86471e7a26e479b8b8f1afe2a943a28aa89e7b142c702899711ce158c2008f371e7939765288fb503763f5c31d886f066a1e7c155886110be0da4723861f1c2a0e2c49e826304be25241a380f11fb61e7c55487a30f4a2a9c72e8aa49fb7201440487450ea213fc26285e70ef6142470c88e29faf29440dd8fd69fb3165c7924fd78f3e0cd4430885f06d217a430f8e15071624f44a2824f04c6300c46189bb10ea0e641cb8fd7146a3f447ae85af153e2a6c1f18d689faf1a5c34a817509b63bdc4048aa89fab1e945524fd390c2217c1b485e900f20b744a288c31376345c2a186970d2a3eec0ba8497119d3f0655387a315513ed65288fb50c9a192c3238fd31f663f026f4c0791bd13f06439839705562a7c46a8b3f1fa223d442f80790bd22dd416f8fc1049e251428888c311fa029c2a180cb02ea0f945af4fd3837629427daca511f6a21c27e8ca350b363d727e7c59708cd3f3636d82390ef13f2e28585669f930aac1b6807b05b9273e4e78ad29f8f0b7408d8346939f191c571864b0c9a18ec5328b190a420c644148a0518e23cd450588c113820aac0dd873917ba0db44e7879f1ed63e545878b070da620846d78ac11f3a0b041618a49001e004c2108cd999b207fa4e7c73915c6280c6018a0b118221cc1cb8b3f11b622ec5af893512d23e743c8829714923bcc56089cf1b5e2c1a7e2c01308753f0e369882105823ede1618fad9c06003a7cac1bb0d821ee47d64f6b8f6a3daa34cc1770d313e1e3c08b1297bb06ec39c8bdd1c2931e629a8c791559183601489ab0c1931e65b08a9c98c309d46304565899e385a29aca6b18f214d42b28afb1e9e2b9c5648a5b0632143415581bb0e72209c5028c1118e2261479a82df0d8a1b1c03d80731152233c7a6c5f31e61315e3df87128acb31e429a8ac915ce143452d8afd0aca315c7d78a3f00f23d344a288c31e6e14fa7a6c2ab1f29315e18a83171076166c51f48f995ea1e9457c453598f215947a7853514ce2b54579850d11f23d3458d48f995aa17ac2868a67055606ec7e08faf149514d663c85651e9e294429a88f90c82315c5634f598bfe17ec5af4f358632262e1558f8691f3294418c88f91052280c5068c031376262c62bc3191052281463889c110460aac0dd87391eb230d616f8539902614e4377498b90ea0e5c1cc8f211e3523e6528831915a620a45028c71063206ec62b45358a6a2ab2003ca29144e28b470288e712ba26ec00345359e9e3edc4c58641158e2bbc32082ab037614d447c8fc11f8523e629a86410d223f0c0dd82ab062e01e479a82df11f224f406888e3156a1b042cb8f2515d114d6320863b0556142429a8c351f873ebc51e4c3583760c5c03c82df128625145d488c30a860f8c55a85971e4a38bc2bf8ae915da30361fd899e8a6b204c0dd86910a6e)) (q (ReplayFast.packedGroup 6 0x25ec36888a89e2f294482d80c3066a14d47638319062e3c5c8228ae715f628fc7aa905f159221d42fa8f5aa08b0cd4763905315de28f4832905f1d1641127adccc51b493c5e82d83170632030c15583350a6a3b1c1cc83971eb62b9c57d8a3f1eaa417c56485f50a1a369450d8a1511ce253c60185c10b8a21c425e80f71e2d3d6e82d8317018614d48308f5b20c541967aa8a3ca0c73fcc82d4fbf8a3e02cc188830d05820b0c7df800ea0c30cd47638e8b1b4a286c50a8a1f129e300c4dd8aa10c8221c454e86411c0a0e64155850d11ce17042e284bd0ed20efc079897b8a7a1a5c34a849712f5417e7d78f089d1717f4745505b94a2416c551505d86de2f7457d505b8186416c29a403590ea289c50b8034a0b727f44628a211b4a17bc5504f1d9fa61a5c46d81211e39416628f8554a0af19047e98695167e2d7c45684910a32170282ac13b01dd346e5778d1b184a275482150538bde1904822cda5198a21d281cd013158e2b4481bc5ef204940d618c831716363d5452550259a363692061c0c3155d10d659f84dd080210d437484389fbb05540a580ce886b1374200843493531b0439286ee8187030c55146098c1224fe45c89a88d9f06dc4c58255127e080a1ddcc2505b9030e367853501860eec5284fc78b4e20ea5f8c2ab140a280c638894b180638541a2887304ae3f721ddc2ab06de0cd47638a9d17e20c6418b8fc710ea28a45138941132e252c1a38345142e16ec155836f066a3b1c6d28e990c02094c5558f5d077640da7e3c647207241145234bf19302241201ac03513030aac1b78fc6920b16ec155836f1302286c50a89411292300c16e834710ea011432680fb120a23b4829807e930316ec01ac2ab06de36943008bf1204a21d45148a27145a23ec4a0894b1376385416e8347068a2d7c46788b90362011481a8981125a23bc0198035029e051c03f822f0f061a6c067801309d10eee46788b911a62404477903d00fe03ec170814f036215ac2b383bb11613f1e74c8a1b142a25044a48fc6a047408c5144e939d322cec74950538c961934155836f204a286c50a89411292300c16e8347068a21cc0368c60a04b192c32682ab06de36943008bf116be2cfc81288731452289c4a0894b206a0d1a5f8c2ab17e14146796807ea09f2b4418c904b90520aac1b78a051406285c638894b1806369474c834710ea180432690348187030c5284f8f8c023e3a61bc58f186d3d062b58563009e0292751c39707320aac1b78f41105228145018a0d142e31c44a58c0311fa369474c8e1505ba180412b806d1d4622e44678871120e24b446880fb069606d41174f4186de20a45028a03141a285c6388c031376369474c8e150c02095c48e40c38d9e0cd429a8ec70186412c7a08a9ca09b010c28b8566923b2d7c48e8b3ea09714d419a8ec70d9e3fcc0615049921a2cfc0bb84dd0d3530de059830d186e0b04161854f0782003a823c779050a00fa822c63b0c8e3e7457040c39f16408c06150399eba40de2c685a7147524763258fd3096e18047a2869a8ecf1d9c11740c38b7625344dc8a1b145240744a1893d128a2e5c46088fd206e3694300836f1d3216ec75188711972369430085e91d3216ec7fa84b7193a13043d5869b153a14841cb839906de1e6c06141fb903a1c52061c2ab119e235c4698901123a24e414b81bb20722a7c2b58563013e030c28a80fb03f622c40c7834aa07316347d1854f0e3a0f540fe90390ddd3fd61cb8399208a2cfa751c39707320aac32586470d22235459f890711ea2d7c129834b01f63fd475150379436369430085e91d3225341cb8399206e40b4822cda50c023a648185037872e0e64155836f0c76192c3238b3f208a28e463c8ac4a03b286c8214f8ba03a408c2dd9043118a283c4a188c1127a28a44a6836f1b4a18042f48e99072e0e644148ad1208e21c44688b0d0f3628a4438879f129a0e5c1cc85bb05562d7c45c8b3f120e32747c586d30ef208ac1a580fb206e014c4715047872e0e64155836f0c76192c59f904596be094c1a580f11a0d410e514894d1b4a180474c839707320aac1b78e15131640d40d88b5f11ae0d2c59f89330c9608bc4688870a0770e5c1cc903aa08338544c5903f83622d4a81ec5170096159a81dc829140a31c44c58b5f167e192c81650398326076a81bcb5f1172247c49b8b3f120e32743d580fb052e00040dd86df03b607f281ac2ab13160b7445c80452067241c07d50318f362d7a816ca29137224348168b3ea05f309479a502d896e05dc34d46cf8d9e2aba815c14b0d2d40a62fe90279b4a40768118a1a8d9f14d419a8ec70d9e4074551502585560dbc13a8345129a408e4a089fc8ed70aac50d8a151282239c4a48347068a065c3b5822f004606dc07d902180e60b825f8c98b04a62fc449e501f98f22a7a80ec5fd1b4a285460188750c961934439836f055625241a28275068e286c4a08e050b7620fc46a8b3f120e03ec03d82e10a7e06347fd501b80f60b82808c1b120212dfe170853f03623fea41fc51116fd1b3e19a85351d8e1b3c41f8aa291c32ea44704c5f8cb2317a80cc4c10ac5405e32c8cbb193920fe41f8a50a02b06d47fd483f8bfa369450f89bb142a300c50d8941072e0e64155836f20260c5418b8a3503760b840398e0513863f4c59f8fe51536) (ReplayFast.packedGroup 6 0x28a418c89d4825b04b4551503b858240d636d8820814f004c06880cf00da029a818c71b1cbb1f4c4d3c7d5007d251607985c4825b04b4555493b8a2624ec427887507320e5c43887ab11aa24440bb85131e2e25dc4758d5f055639744a2802706d606dc170807f000603dc8268473132a25742e5493b855617c41b680f30b8a1de44d3822b12760d2a72ec51307320e5c46a89111e2e213c8308b5f137226dc2f6899712ba17142b380f71cb927ae36985210c3240bc816882105860b044f5800ea05b1b4c2908619104240b42ef412d818604b44504fe1802610da7e1c16700d13dae3d98f6a9f7f01ac6f24c61a0ce1792096c12d14a127ae77284850d12273e0b385e48d333bdc34c43398b1e3efa096c12d139e318419c89eb15420c644278875072e0e647b48a05141a22fc63889bb206240ec2f68f1b8d2e3f4c6d949eb8a42213c43a8319072e0e647b48a05141a22fc63889bb206240ec4f588d5122205dc24cc69b09321a5a4f5cfc310e10ce618c884f10ea0e5c68a8fe1140a282c5068c7112ba25c44dd8d211e3627ac55090351e2e2d7c2f68695092217042e383391f0606c470a50358d0221c42588c9d0d0e05ac81a8a9b17de2a9281ac74300263bc24f5c521109e21d468a8319140a31c469089c11fc20e5c1cc887113d63f0e3cf8c9d0f662a947e18aa6a05b0b0c1608fdb890a003a794c1ef0e3538ce04e80cc98eb027c4568515130a0ef42b14c618632213c4e78875025a14cc63a8e3318c22a844148513140a280c5068c7112ba32e44dd85630ace06ec7944e338632213c43a88711a2a3f845028a0b141a31c44b889bb1a422a847198a9b0e86004c7788f911edd38ce4278875017e0e542178e33153e147c2c58c150b02105c20980bb0172003c1608333007e3e560f4830a9c6734545018cb9140a213c43a839910e20aac28989850ac61b143798e329e370c6468a8a0518e2348450689bb1fc2213c4388f9510e931d618c884f10e221d415585210c32341c78d8d151fc228145068c71137634848328c751f2b1eac1cb83991dee3c5c7ed869498eb213c43a8d15141a26ec18c8a0518e234845018cb9141625c44e08fe1072e0e6443882ab205a2a7c4f584c118ea15ac060903493d700dc4f587391f2a3dac3dd506782620164049502d909e162c54d87430026419c7788f6e9e370c644278875072e0e6443882ab146a20a47f08a051416283445f8c7112e226ec83285a515361d0c818903b205a3c6c270890b0d2a236c24e84c1086540c64278875072e0e64155836d1d223c7416e4f1b96be05dc270869a939f2aac320812d0a66213c78d89cf15e13c6e5289031063620a45028641025a41a4550894b0c76213c15586191a0e03c478d50699fc20c6c4148a0518e2282c4b8864115420c6c69082ab20ca191c54f858b0c76186468385210c962a6c7b79067817e1d0c00984e1087210ec1fd83d50b0e155c05c813101254196290861920c7154c03590359aae0b72818cf1102593a461558e909e37355c1a34f118c8e18ec630ca3515df3e7454f412d825a2a8a523cd5709270aac16e8347068a01cc0a98c6087b70e5c1cc8c11109e3c5c72e83db11be23545af800512ce26bc32e850b0ad2261429e86cd07be1032096c12d1e0a29447888a9d109e21d4790903115dd09be4bb850d1e3626e44db8e0511ce257429e85c1076e124c239412d825a09bc5289035148d3f7e3cf8fde948f291c54e4e9186da3a42830c1771dee1a6a523c5ff148e2aaa4a2c84f10e21e9443a8399127a251465c88e31376158c34d83bd09ce38ca523c84f10ea0e5c1cc8fe1148d09be1378a50a0bf3c3c414505b9eb22cfa822cf171fb712845af426f953a2aac32585bb1fc23d6478b826e9f5708bc1a6412d825a3eac5288a9d109e21d41cb83991fb62aaa803c1b105bd3f6e4278d15200e28344dd8fd29f5716ec42782ab0c9a192c81a8a6314aa0c6c68a8079140a304463885431f920b7416f836b1f563f6c4394fab8c963eac78b5035a06a2a72690c2ab06da348281acaab206301e418b82ab1a2a28146388de4a023213c1558c1118e220fc4c5901105bd401e03c8317055634547f08a05182231c416f81b1200d04b6528812d1e232a747888aaaa05f149c059830d0622395416181ef001e3fc42108c2e9fbf08ac3bc4f11909e21d41cb83991fc23f7c523cf69141a26ec788412d953a04b45234f5b8a4e3e6a523c5bb155609be18c884f037609ba096ca47025a3d6a523c8bf1ed22aaa096c6471fbe291c0968ae09fbf0c644148bab1f9104b6293807b06da0e5431d80b30b0216640108fdf0a4e02cc2c38117061a0b04161809901ca05c409680f10bce40a61e4800e9eb726e47ad8aab1fc30c648174f5b8c8e3d6c54f4fdf862a21bc325864d0c76213c7f08aaa9eb70e5c325864d0c763c5c46d8b5f121605dc34e84e1146a149c0598fdf0b013c5e1cc8397167d3bc625b84c10871030e0618a6a92f7021c0a146d190ea0e5c1cc885b0d2a3f4c1b8849b116514d68188b3e8967128c27f40f587320e5c59f879916bd030e29a80c31e2e299c07a8ad5206a299c778902681eb3bc46d28a1f137628544a78a1b1c0a2bcc57f82ab066a3b1c814850d06320c5c4738b1b1496417c2e085c501e603dc07a83bf0d2e1a540bb84b31216)))) (q (q (q (ReplayFast.packedGroup 6 0x21c46af8399072e3c843d5826f167d07d61eb88bd15522a7451a81f50c76191c80f41f5946a28b44dd8a2b13e228a44e6899712de250449489c3144e213c15589ef0d320c544d881f51536139c3a08d7f0fe217a40fc81f710ca10ec1b48e3e83eb0c5421781f51216137c5528c8b0d82375c0e989850a16143c7fd8965081526c651a87ab0f5a1e94552890b00422a6c2738d7f0d3617fc0b88db302923f2c54f80b30b3603b2485c5af13611a6651689bb145627c4513894b1452265c4a0884f0556262c7e4869912162a6c27387411afe1a6c3f885e91eb20a4c8248865028e3be61b48346921728a44a0898b139a24a44e182ab12151a6651a87ab0f5a1a6477c80211536139c34d817102923f2c54f8d958166166c6ca4ef98f4a2a946f2c5af0e963366194883c93df28d442782ab072a0e641cb83291bca27bc66c84df09ce2cfc54d85af107a1d2c5528c8b0d82074c736cffb1309336651a81f515361d046bf87f10bfe0a5466c41f58b5e20f438e874b0fe22a940fa8c8a93df28d43d587a511aa22ec55288f5122225a48178a9f0a163d044f78985077b0ef42064de5872e0e64155898b1f92242c54d8d7f19b33d64824490b946a0ca421785af107a1c743a58aa503761b043c8899f05be1bbc1d88ff88d332cfc46a8f5912221a6245ecaa9117a18ec323901f146922f642782ab10ea21c41ca8399072e22f43d587a5153a28d454d8aa511b6237c194902f121623cc54f850b13de26e4702899711ce3f2c7a083bd1fd127be273869b209a05da1ebc2ab062e2aa41eb8a2912821b3e54e80791bc90f5e4278cd90d9e21d4643887318ca19343d687a5153a2a6c45d801309ce1d044b489ef128625c47e2843907ae103a4f7c079062e0aac6f246cf87320e5c54e8a9b09ce1d04367864b10de3c5c77c874109ce01e418b89b913de1fc414a8f590d3a05d48088b5f12da39b2367c74109ce004c18b884f10e21eac78b86cf1df325044b784431cdb0f7c7e246cf8e8226e46bf86cf1eb1336642782ab117a21d464388730c761e9454f8aa50a4e27562cb8b48917b213c54e89d50c76192c323886f1e2e2a7c29385970b0215fc05c83fb0826106c0078aa503120b043958ffb10421afc45e49d590e2357c3cf87a5154e2a94369874b0e2a1c4c0f684150c1b41a400743398c1a0ce4556493b929e26d2221c3171a42262c5af4339825a030c4ea8339113228a45548a2d1376213c1558335154228d42d3864112820ca422180211536139c49d806b03763362221c329137a110c5528a9f0a261b044734cd985c20da47de8864927739b40774339818604b444c8aa913aa14cc4278aa1146a190443a88711abe0e543cf87a506522a9c55283390da624ec54f49d5818604b444c831719b228a45168941137634844c58aa11e222a843208aa9062e28a44a0898b1a420aac51689bb145627c44b78ef91536004c273874113aa1a6c7c884390fe2147c0b98b5f05262a7c2008b3e9df3289c18b884f0556168c77c871d0e963d9277ccaa9144e0c5c42782ab1df23ce47b2caa503761b044c285091b153ce65508641062e28a44a08533109e06ec3c08e15154e0da436988651f1a17a454f8f391ec93c46320889915521e7c3d587ad0f461e945538aa51aae26f454d84e70d363e440b988b29def131c2814cd999b2213c782887499b30c5c44c884f07320e5c5508aa90c82357c4388aa70f3e1eac3d28f17154a1b4c6ab89bd1536004c3a08ef709ce250c460897108720fec0dd8cd89def1d0432083171a42262c5af8ef71f2226e44b783e187c23f126abc6d310621c5417c81ed13d7208476289cf8a4a003a306caad13d61484096884f0556030c44c8619139e21cc5148a2d128226ec5548d570b7614cc15583171a42262c788858d0b462a7c54d86470c1a35fa788c31720c9273e061812d1132148430c83351552273c3d187a50b4e0ca45538aa50aa626f4816808d0106276c5f8ced70bc9273e4e78aa893d704b406189eb145225045f88aad062e148415586191aaf28d42d3855300d606ec6ab82e097e3030c09689eb145225bc4a08aad072e0e6429082ab113218645548bf1146a169c8314bf18a42186439a898b0556348477b886506d20b7403585530aae168c1ea8fc51535273e30c85210f3e1e8c4e749eb872a213c8098f1117e22ab4438879f11322aa41948d5f0f4a2a9c4f58aa4a027213c05f8bf10c76191c5568a9f0c323a8a7c5c3c108820fca751ce2320ce341a5f8cbf11a3718645564bf190e21e7c2908aad11322aa46af89cf8f4a2a9c55286d3205a208416182c1001e3b9424285e502ce419c71186889303273c2ef412d825a2aaa482c1bb05c104b6096890514b60c6482e4905920a0c64528490597ea04b44828981206e29624c0c84f0b763a8c43a8c650c9a20a4427898106de281450b8da50c022fc2482c12d1f16213c4828d1b20a6413a7c5c5fd2049346e427903920263e2a482c12d109e41b432089051a36412a482c533109e3e2c4c08533109e3e2c482506d8a66213c43a8f8b206e346a835c5ff00f6354a834c52f20c30b0c41049458be225127a1c6970d2a05240bb84e51e85275618b8a2d137628a44b7894109ce3f1434a83d50bd23efc2ab412d825a2754555504d89ce35fc092869a8c1b128430649d594a2) (ReplayFast.packedGroup 6 0x1d9e44d8f5d155206ec44d884f05560c5c7d983170e6a06ec44d88710f4a2a947928a9b00262fb454e807905be250c46087ef04051cfe4e689971f291b3e60b85408ac3101455844e390e2357c3d28b00814f029c52843db8cda19a401f40a793de0f6c0538aac8927262c7e48ef08887213c1cb87ad10e50f86311851f0aa50f6e4f78aad1fe60f6c2498aa887b72aac7f9884f155227fc5028a0318e2300c79a887510e21eac5ee41938c26217a0bcc20303fe09ac14b40d18052260a053cff3014e2aa40688aab0c76213c346873f13fe28145058a03182231c44a58ba91972300c4c5819318ca21cc54d8a350f5a05e454f85951f3a2a747e483db0cae3d6c55043db91aa2cfc4d7865d0a1a2d7c1ef85f30a7905e6155884f0ca22a843098179153a3f2452341938c760e544378a3503262a7c2ca80b31f36161440f852b0a520fec189800f03a207b47fc4193946a0aac638868d0ca20f6c5508a9d02f3168483240d195523fcc555884f0d1a1cfc4ff8a051416280c5068c7112e2300c47e898b1a4205e463288730f5a2a6c2218a9f09c6034454e41798e7e213c54d80130ac20f82053cff3109e1a345548aab13fe029c5018a351972300c43a88711abe0e541cc83970f3e1e943d58aa7154a235447a817907f63d0454f85950166108472a89a5001e0c4c29581ef0b0219b47f541798da6064a053c84f13fe28145058a03141a2a6c46089711972300c47e887510e20e641cb87ab1e2e235447a8911014d034603c80d1029a2354488817889c7004c31d85890a3e30542c083fb013a10e406784e3029a1d9a2b0c4b7097e10e2221cd210026262c427865b0cb20f8443987ad11aa2cfc488844302f2138c2b080ce87c33dbc27183e083271d8438940a798e21cfc18c82ab00263484221817909c6033c053843918ea157c0d88985032607fa249c493118a283c7de449395521b3c606863b109e124c7f387a5146a2a9454f85ab1f55124e55486cf181a213c2498fe790e628a445f8fbc8927194432c865b15521b3c606842f109e0aac3d187ad15423fd42498fbd93fe2aaa249ca051416280c608894b11822aac7de8a9d11be3f9c2494c0d8c760e544378aab146a0c6439f88270b5628145058c7117523cd46068a9f1f3602cc40f83130b0a07441fd841b1ff31bec5524c0d904e280c65c8a0518e20aac346865107b63fe455046cf95520c5c60687350d9e3fa64138aaa8d9f213c5028a0318e2300c63288730f5a1b3c32b8b3f0f22110a367c31705562a847fa86ce981b0c5c31d82ab15561cfc4138a05141630446388ba91e6a34847ff8a9f181a2a74061807906d20b7c0d890091e2e41147f450098caa2a843098864981b16446d78c15181a2a927ffcd21055619643289045154234647fcca9d1feb16748324fab883602cc2c24493967e24bc4818f3506320aac2858fc90926238c5af8fff05560b6403981ff01f6064c7d543db8ca219646388c1105563f24822883f07b53fa67fd8d10969316445a44fbd8e7e2aa25eecbdd06da1e447b74f95880a3e3637a88130ac53d963a2883c9e731e5c7908795119d3c86301837310b53c761608f949e2326e46fd8f8f119d384e4cb8e051c263f2a778c79116bd3a8e29390089d271b340e986f69c7f153c6ebc3c31aaf12941f949ef93de29aa686c5e1188b419c2ab4b7f8f1e2c5a34cc69908652cee34a814d0d392886286853c93df001c55748bd87fa10d23b5c51f0b16153a3b3c443167d09d62c78552840309b410041978a4218642a9412d832e1d9a003c007154500d657c878f15f9001e528800706de04b442782ab006a22f48298a9d0bfa369450a894918060d1c43a8c6510e6054c1558a1512920d1413a83471436250401b88d5167e24cc483876b0a223fec07d81b12035241659d8da4917b0dbc42782ab07320e5c54e85fd1b4a286c50a8a1f1c0a250460189bb018628d47e98f1716fe3c7431d86410c8e407c55043398ea220f2061c3171a1900d60038857025a030c45180350c761904323833887af147c2908f0886732a8454f8f9d146a3a8c18b85e9204d00d61b7884f055600d419c905310ea28a45138941142e28d45508da50b4e14842f4855300d6241219cc36f109e0aac1cc8397146a169c194883d0e3a1d143a88aa5153606ec36080f511b60f5c50d89c31282239c37782e107aa01ac284855481eb1edc2018df9193900d6299884f062e03d4829803481eb213c15583171d260dbc1cc839701ea2a842f788bd1b4903d618b884f0b7627bc07a902310e103d642782ab062e3a4c1b780f5107a16342d18a9f15360ce450d8a1f1282265c4dd82dd13163e3c0368f6f2082130421ac5150ac50ce60098317086a24f44a08c030e760ce221acda50c02213c009839707320c5c80e844312de10d207ac745154a1e6c3db80f493df27f4427893d188a1e7c1cb8399109e24f44628c03144223447fa8aa7193a355c55249b18bde369245eca1b142a287c4a0894f180626ec16e8bd7131601b40d890568d3332e44b543d79b4a3a64300879b119d0ce64278a1b2086250c4b88ef11fe9001e0038a5084df03ac07681370305001e09680c30672001c55641f9813a3f2a0fbc50b0ac507d605a830c800f22640fa8aa9109e0aac54e8aa10c8214342f580070bd6190442782ab10ea)) (q (ReplayFast.packedGroup 6 0x45f618790d1061945ee0058094a2f30ae4177917786fa0dfc01851758c8e21c42b184c1081945ce1d287d9111545c642d879506e6233a7c6cbd519723e328b7c32d065e00728b5c51f22d545b62978677021217828b5c58d0a9d3ea628c8fa8a2d30ae4827411b92ba21342e08bdd10ea12f40a88045023609ec46a88df167e241c458900501f20ac44c25167909a19044128a05140628346f08dbf12ba300c4dd83e507c62f7443a8fd30d2a054413d8b4ea2cb217c31491638706218278cc5cb0b82054408f8f18a2c3241c07c515f8a1a2ce28aec9c312824094377515b89fa1674359515983ca1c528abc36f06ea0e6c4aa88cea2ab3e3c34a869709ba048c45951538e2a1c4c20a81ed001d45463729024a0bb148482e8d06a29f018c760514d89ca17ec898514b8bfe1a5a8a4c81f06160c3c0b480bca087119c8218462812f017404b5147827a024a1f8c45307e14516179805d1c7910d61d88434a287050409a8362a28321343288870a27f1694049513d84c60a8a89dc133021d44e63cf871aa26f0974122513587c636fa899c6d30e3544c6323869496a30f941ee8b50a14b09dc852512f8d8244b48978f97167e07f412a8b5ea25f07547f186f6a25b06e40d98b52a25706d415682dea2531d4488651278b523c92669ccd30a814496285912380f2443a890c0bb061924164828bd6a23f1b4c3ea908ca23b18ec2b5511b8fa2221288cc88f110943160098fc5218a10da88bc163017944560b18110a22719446af51118e923222887c73b07c6306c367510d8b5220da885c4052213144c31e8562a20f027418951058e4a10147f0c3e31fc1440e32b8874a20302ec18950ff86ee01d417150fd8cb2327287dc1f1051a396a87cc5f51b7d43be28990ee8d9f06ec367881517a143de3d78df487b30f6436286eea1eb136c23050f38f9e0e7c44550f1813a331a877c6510acd43b627a8802a1d7232400a50e9909a194443a50e7911e221a872c5130c7a159a871c5fd1ad13ece3a68fb2a1c3142c4c250df83ce395c86b821ea1bb177c86dc4d70eed43663eb8679111505360a5814d10e9435e14082a2a1ab222c3f98886a1a702cc2ca8c6ea1a30a2c0f850cf851a07c2866c2af1309432e0b581f10625432648f81d8a18f06440c582daa18b12d427550c387020bd2860c5f5217f211c42d50bd8a1a17d429f50bb89ce1fc202ac07300a942e64468860a16f1f0445350598b1e416285ac24106cd42ce25f86f4a16309043bf50af84820e941b350ad9136064a855c8971105100632c84010ac542a63d18df4a14f1d3441e50a5915a3ef24c7c079131e3462349c0790d251b3e0dd873b0d9d428e7fd8b3ea1431ecc46d509f9ada15a2375c9091032261446188c5140a150416f86eb1055427630c909b8a42155a84cc641109a21d42e2839501e20d824a8c37b1172254281bc3e3206d40ae324902a86f322e44a88378a12f161c2c584269e73212479c509591c6280a74ac84f07323a52849c8911105424609581271aa539fe0b88e7ea11f1994443508d84821de2845c7bf20151b8e60889850dc614f2844c4e902ea1a72843c66f175d245e7dd8917037d421636286c711511a4e0dd869305bd1b3e1f18bd105be204c36750838b364206198883a9b2323146c8507f8f361b143638b52a0fb1ae441786b4a0f710146c9507981de03ac0ae81829b7b142c6de507785f21c5277bc4631dee119a181c3030e3541d63a58424a0e71f3c838c3a9110941be03d906d87ca0f745a9506591c62852831c6c91bb9417626785e4a0af05840c15053865e413e04782f0a09715a46edcddb0df14126202872f00261be46548438a08b1d4423350438796131c2165041880e10245a0503f870e0e240184bd390c2217c1c3838917a53e161c18f84a07314347bc50378a1601e44c78540a05f0f04216502d86c2097c1b3502782b61ad2812c81505b5408e29088e50c1e419c2f089db0bc9407e0b08180a03b0e8c1af501b8d8e0ab44734b51836a2d426e6c1d11b99315e3698c56a0271b1c808c2ad13094026191830a9fff2d7c7de4ff586de17d460bc2dd182e14fa7f3c67d0fb6222a7ebc6d51f7f1b5c0074fbd897e056459f4fb383ce0c9c1124fab80da0abc16e4b5d8d922d727adc3ef0ed53bc632a8c9c98eb1efc38a4c0d8b06134c64f4bdd8a1a17125d5c0570125291e44e8bec936722744d94a0f913a064a4ffc0791a2a26be5d582dc84a30634128822e91f71cf441240a7814e23d63c78aa8814f029c52848af91862422066c50b14a9029e05389ef019a2ab444d88af0b26064c47a8a9e915f2aa444d863b109e064c47a891111f6250c49e8b97129e300c2218aa1153e195432b8b3f03761cd43c08977135e2a742868791115e000c07b84731e6e17224d7c89b0c460f845e489af01a61ada4d7c89b0c460f845e486b700ae04dc0494911862e3d7247dc8f5113623ec54e82ab03760b7c03c8f5c91f70aac54f8fbf07c123d63288aa091cb148430785528ecf1e0456e465d8a16124e03c8fd6876f239432e40cd814e27bc556884f15521d9c2d6859f0b2616a451a8a9d153e2a6c18b80790a160334514887510e21eac78b83e30d9e124a066c0130a1601e418b82ab1c0a23ec4a088e70a82033416f8d2113160f7c1db809f207d1fbe1e484cd0849) (ReplayFast.packedGroup 6 0x186c30b8030a5cb207c291852505e64b8e0e1800ea5c3023c09c813b209e207c2a952cf8642023c96752df84ca073296ec3251f114b6e33d803ea5b3221496bd22906254b5635b86bb09561402969c89f1c5d4b465fa90e8a59f413c17992cd84ca4b2e0a08390a593209450689bb1406300c5028a170c8e142c2fe8e0d10863a6434b8d111fa621d40a6827b1b654b1e3a5846108ba16bc00e522d861e1c5c9168714a58b1344961c5270bce2ff42ef92c1826a494295fc3a506be0a244454ea782da3a9a95ec40309ba10e234cc6990ad130c62c98c30a577154c2ab859d07e54ae6310862500614ad643b8d7b23b947ae3d291eb19154ace30b85e49e473c8c58e884715e53c8e421884d15e13c36791885f255621841c3903f0702129c7868a9925664ad495b881d0db2221c442800f09ae1f6401f8fc302d60bac18652b78efa1ddc1448244a56b4acc79188610702217c9558f0d153240fc25383871c921b6c3be877705121f5c01f88870d0a19fc29852b39e4621841c0885f25563c3454c8387207e129c78a92ae9e47217c9558f22a55f1ddc957877aa5631f043bb877b110a4abe36d92ad850e0912955c61d207e218245acba91456274448987a50c8e22d46894fc3903a206c0b58fc2a55313341e48486890300342408246a54f11f4018861501fe17825f4c74f17d14a9605c8312a5471094950c00b01794a7e3ee888aa2cf1c846f085eb0a1a1e948b3525182c6494294ec13703014a660b69298a5371cdc1f18432a53305942f05297820a0d9294ac23b0ef14a4e1408806a523105c2bf5265a4ca29ea947c7af14f14a3660190e8a5174a0453d52898756389a943c08700d14a1633792838f9a220a940c78114f149fe1158266a4fb0a6c404527b83a2477293cc6c3167149de05b800ea26305a403450458bfa191c5c7850b108628a45138a2d1c0a265c50b89bb1ad2354c2b1885b22620f9409384090f36034210dd0450436007293ac80324e7131425952718152003a937c5010d6549b64f78a68a4d7096c15052698b2615fa933c1ef0e2949963c78a7e832b065411752638cb621d40aa856ca4c3300c4a7887510e2170413d84bd1a15497e2418485084949763c28a78a4b7129c24452598376293a92bc5e70bbe04d40875255805618e2929c78f1525494602f810ea49f221c9168882a49b1ccc6e1c3e31b85492e391871f15793a2e7458ac90bea2b9a924c50f036a2d52923c4c50946140a922c38f0bce177c09a84ad0c71490e0f1830aa483060c0c28137003603aa91fc13d072548f61938367034607c291dc2870ef148d61d49234a47319f491bc7d7110548d63ec8884a467142c38f840507c6139c34c8d12a4630a3c3f1522f88c6119425483f6a45b05a45e3522b8f1e2b7a914c28d007d489e05d85809feb03c41b34693862e1a4a50cc50d1fe927fe18d89fe814f21a405340078592001a3f0c2c314311f7e09880308c671f7c01e87e08c5f18bc01686329e3f144c78f491d908624728abc37722ad1b3e39d86ce8d271cec3494ff585563fd2053c2c9014d001e4348006a44b1cb46ef47a18e5a1e82673c81d19cd3c864248f20986f147c61b494590aa251279fc3b91e7d3b9626b8ee49de71d0c7794d438d92350a77ec81b1df941ee394907a9de321347784eeb8dae3baa703c6db1c0d40763e8913287c316241f04253857e4072096c25302593d2e1428f4aa39f13348e75137833a44da911c7831605488623184c708cd487e3c78b029ea73d4c5874cbf997e00fa90ec7d10ef1445e02f91169f0f3e1c586521b86460bc290cc2c51041485e28f8820a42b05348aa5213982235a2908c06d05bd483e1e78486a41b191c6af520b857e0e8c18552098ad62fac6435207856e02cc190830ea40b0024049505b8f52416a901c2b71c7a46d4004917ca403192c64e51ff811e47f619582f2a3f70cc441e51f9833a07225f1cbe308bd47de2d2855297fb149c5fe51f583be0c2a8f9c009033638f28f8c7b91d7609dc8ee51ef893e25420cfc30f033e07326e7cdcf104947b60058092a3d735ec43b51e99b3621ca8f3c833061947962d38f64a08b41148178464a3c70f946df51e18942126c34e51df817201a28eec6c10ded476e15b9008a3b30c2c8ebc19b0391475615f8e6ea3a728a44cb8fcaa3a308a4113819b0399473e1e484268e7f1cfc51451cd8a26194468951cb8012043a8e4c875238f05542b351c58a1636fa8e1c60710b5470630283df0a793d261868f49062146fe1fd9132a37b068c1b351bb8a5a208280cc4c32031317e65c8c0318bd2e6e2978b9aa37328a443851b7890a177a8dac2f300ae38f2650c31b13fe01e465051b382e61a5a8d8c3cd084d46be1e6842ca35b0c4c108830ca35720948d4cbad0ddd1e864e487a0a34f3a4c45451a5821a0d928d1c8ed00f93a7e6388a1706ee0b8c6158e9ea313300c8c451a1810616da090c12101a30344274519f939a1bd28cecba9145638328cdc63b0a16377a8ccc5af0b46026a8cbc3c707ed465608685e4a32732e46895191878e0fca7a3c5131e8e43a2803c2ad200d463e65c8c0308021eac45ac80f10e10ad645a82b4a31b1094389518b966e0fca8c4c313072a21d28c3c08f0aa54616232902f08cd460e3a99181864e20e28bfc38105720d7a6abcb371aad))) (q (q (ReplayFast.packedGroup 6 0x4d1c0d681d11daa28ac5d486f725922c1a515ca2b155a21144394ed59daa2c72a1bc6790f9a4fcaa16c5e50bbe0d44331867909ae50b2a1ad1ab163150ce8d58b1aa8632c6c533942f837646aaa16c03d28572194a13c2a127ef228440452c995ea2c145658a7725922b6a9a3c2ef05ea0c8404a4f53858a4fdc7a98521282641741a88865020a0d6c1d194270ce6133c3318e07282e1d5c1f793470061505e7699416a6530cb499454179582505c58a5429865a0bbaa13c2c527ee3d4c290905d06a204141ad800d0bbe11d41f980310eae4d1e6b19346a84b2c74571864715f9508e57a864715b5507e58b8adf0c8e2be29a3c03d268d505e58e8ae3161e2bf458388b520f5418e58b8b0316164ad43d79062a8172c5c5818dd516154ad6581840515793d4e9fb83a3058a00341ca871d07ee0e3c1fa802f0952381c229845708821d2c3ab8633282e18eca05881b1da63d4c64c8865039e0d3c0d681d11f3e507c95a542190963752a0fd1eb283b1e0458052b596062c2c3d792b49f3f3e7c1fa484590862114588541b8bfa36faa0bce070c6613629fbd3f720ba0d44a0b848328115066570864715f5505e9fb905d06a221949fa541599ca21d2a09c6d710414fde1d1838f1c0e4fdca08c66327e2503e452885ea81b077c0d6540b9c0e17941a8940990ca4fc2a03c2ef05ea0cac04a54058d8646aaa01cacd0f022b3aa00c76715bd4fde9fb93ffa7fe11d498c53ff8bc64ff61a88864a7f700343ac83f50dae32c29fcc70903594fde1c793f59c0e4fc29f9c5df0a420fdc1fa84a9088213629f8ced31ea54fbe589878f16314fb61c28030a7d700c423e8776a52f45dc94b497382d2058c1b34433880a142c219897312114f7e39093df23b946de29691b6a7d3134c8d8524997a220fc2a192490a79430e15c90c29f3f0e3c1fb877709522c447cf8464a7cf148482e8e170bc90eee2ab806b07754f966ab8776a7c735a429e850d15ad4f8611c877ca7bf2ffc41553dd8566238a9edc7d111154f6640e82f2a7af4c142c79186a7ab163c82c808f0aa612b4724903f27a7071c17b53d19196005282cc08f20b123a607988e8a6cb106c9b253cf9e0636ba9e6c88f265d4f2e0558332a74b0eac338888aa747059c15f83671d4e097c1235359a6b24e0e33e938310fe21ec780867f0cfa4f240f793a5103a0b049d153a583de0c4c9d2857d1dd54f26161803f03de4a929c1d3590cfa19fc9c193af9c4e22129c1d3590fba3c0a9acd38326b24f229c1d38b27060ea41d58feaa7074e2c161888b0e224a929acd38311164a7c9ad8e55274e4d64007538387520eac43e93831fd6003c36a93af06121c6a9e4cc85278f4a2444353c5816616542c28e9b11060eac5e34901920203e29e1c285062544663e79118a523162c94853c183c60c4a9dfc5551742024a9decf032777078c18853b98aae035c2a753b38d4a4eca9dbc74f082a2ca29dac32527554ece350854ea76319bc8494e7b9cf62b4a9d7c03f083a4d629d6c3ab016a0c4a975c7db25d54eae1d593a9815e0c4298bd31715bd286603c8a8314322ab29d3c421001d4d6e05d935aa74b4404952935b1fae4e8e9cd800ea2030eac88053a188464e7e1cf939d874200fa6c5cd8b14094e6e210871aa7332fbc9cbc0b91fad3af66d7858b09923af29cad38d162d4e4e35286a310114e4634f885ea71f135c0b68bbca71b1e04588538b817214ac2c353898f921f2c01f49199232234a598c67f01760eac01c8e550e224d645988586a70f121495b5385856e0c7c72b538383da1b5c01f87db17c94e060f7937f9fd6161a9bec8a7110d4dee3e7934ca6f30da417b53778f1e2c1a9bac227044a098415153738fae222a9b8c2b7063e490a9b7ce3d012a4db601581c8a6d71e1455d53698f062af29b3c71503de32fa9b2c74f0e314d8e2638424a6c3168495c8552a6bf07bc9aec3a906154d6e3ed87dd007d4d6678185290b0d4d5e07580e5025e060c3588882a54f199c95353558f8a0a7440353538a1635ca9a8c77b0eee06ac12250a18f6a4282912c7af0d92489284fc50b213e20929a7ce39110a4d363e6803ea697079c1875349807a00c49a29347854a099a9a2c7ff04cd4d0e0468030a67f4cfc2f053418a42341c99fc5df020a2d9a99ec81b0eed33366668ccf0b5e1d7299dc329064e007299cc58d18293a861c18ea0a66f1d5c2d19335864e20f280fc6bd203e1aca545c85310a22a2a999d14903be003a998c5a30ea2383a997c86110be18ac81f4f7f8bd60f8c7bf8d648493097c124532d87524a7a995c34d06920ac4159837306e22d4a6eac7af1baa34e2994c1c305dd3dd638a8f750e2d4c9e0b5816d1ca94c9611f803ea647207c0e2838705e94c863ee88848d6f1ff435b531f86ca0594088531d873e00fa98dc63b09a621c438d87af15b54c665b98864a62f1e3c571531590361de2989c88f1a8e4c4643083831c914c3e3c28ae2a61b1e0456f530b8f0a2b72984c89d22c94c1e40d87db1116134c38d53058a3e2a7a981c111006205941c19301846e0d7a97fc35b25594bf63e192fb8f8a00fa5fdc5bb14262fea97cc08323ed4bde390873914b94bd639c8a64a5e709641bc52f18a16425441452ef837a096416d52ed8e8e1f24975c4190e314ba657890e9163935de1928d76a5cf) (ReplayFast.packedGroup 6 0x2c5c58487a115c9363e15e8d8ea96b2a3c3d28a92a9672a5458d80a714f952c60448087071a099c01854af953e2a6c552907b1551517e67294389fd327bc54c46a9954e43dc55243598d523fa426293e7021a0d64a2f54ad914220243ac545f8a42517aa33c3c3001d3fa6354946f0a420e5438e946710ca4f9c42f94590266065c087925108a620bc0328dd70bbe18ec43f9481075a0a2c1878315155e21d451488bf1fd1496692c8a68a9571624a55528fa51e29da515c71d145552ae2c08c15007e02e420e800ea8cf519c9f854a988825282a53c3271075529605c800ea8cf1aa4a379467075a0a3c14094a5007a529c9c993e728b22392a53d4950d1220244508e2328b24f9aa52c6a90a4200f4a51ce170bbd52861e08424a93f017c05e549d961e1ebc583549ba92a202441788a0a8cf1aa49f3816528ce19e4440887f0cca5254a4cc03f050220249f8549786560bc2a4ac451095213faa33c6a927ce0594a2c85210bbe12941e19466a9271ffc3aa81cb071a099aa48c1cb04cd523e6018cb910ea4d26407884b15764d24580548d96221b0c9f9548ba8fa1794a44c10d001d1aa63549487871e13145bb85e5021a0d64a2fc00f078e2082354c4c50d52517aa42c9ef29072a443c08a92a8bf0e3ca2883ad071e00fc8d4c67916ee177a500ca29117e46a2354c38f098a2ddc2f286a900722804a2f874b28ff3624a31d13b10c9517e01c838f098a2ddc2f286a90bbe518ca408a0108a618ec140828f007a51a45f883950e3a51fca2f5481a902213c4258a90a9032a644298b10a8bf517c9ca547f90122274344858324a204cc432546390fe217a354c38f098a2ddc2f285df0d524fc2a2cc05928a93b867708a9710a62c3a354c0391402115c2298281051e51a41ea88090e8e1d543a886a89ea33b544f7945914d11aa638e839510fe50d4a31863b28ea3b544508f51056e21d433086a9035e28a445f8827062a51fc07689e900b238f2a3fc05f017a5154077547d8a5e003aa3dc5830d1151e601c803d28da15d434454778f1e2c4aa3ad4351e1e209c50289c1287e2ab2500c3f507f2002c500546988a212a41fc531d805a00bc1c84bf188820f041fa44c5a8d213145f8946f263951a62628bf128de51a401f54738ae61092a38cac1161e2c1c57187a1162951be0b681651a0d51b617f88a3107551ae3c28b00a7ef0a0414793f6a8d351a436d923aa8d300e45f88521001a00249f3810f28aa00b4a33d44f07e5518611e81aca83b0e9c01f4bf197e213141c7941d02da4c72a2fc875145222fca2ec8251f0d50762f1810b26394b26a0e8b02908b2114a304bf1801a0024964881b07ee0e3c0168bf10bbd516e763884f152d50e643a8873283e1e94a11523b851e48ea964c4c528b611442208453001a0f541fb838f28a200b496481af005e002438e803f021e0a3c2f187770c7651742f285271dd61a24a2f87570ea2073c63b889b28c638641ca9465287221d2a32cb7f1639517ea2f886510be22743ad81c31c8d517e0d7871d28bd518e7639461a2f22c72a2fce19235650d27a8ce190c761c7437789bf18063d42a2ec009021e178c01f8281051e21fc404885f27e1516e00683f4a5934b24a28c16d02ca178a964c009007e2df408782870bca207c0d644c5898a4b24a28845300761484004905d28aa154aa2cc007152e1e145485457a8a6494e4f79252a8ab04c4087545393de2a5aa28c03b098a4b24006800907e600b4087905c9a7b2b945848d3d1585513e2298552995b0aac6564cd399a62092a26c0eb01da04dc04c544b8d921bdaa24cacf0a162b7aa23c5270afd51165668dd51595510e544850b150d510622984410afd4d266898adca593131401e803b001a00241fb838f005a043c1d68f538cf2178a6a2c63b14574d2476a44c5945641741a888650a423d4c006839507aa1c7426287510e8a0fcc01784a50952381ca1b85df0c7635140d78ed522f2510470c92c89a8b14842ef867309ae18ec703905d06a221941628d44a88328a443a4d458e8a38643a98751007a0e5438e82a1101220c41778ed522f221d451489c3139a50fc5608ae3161e3514583543f9c321bbc3c2943d94f206ec52f44c5945641741a88865072a1c741d184c50c76133c7038ed522f24d26a0a9434a3532094a1a51799086212c58744c59ea628ac82e835110ca0e8c082835b0a4200341ea871d0bbe11d424184d1098a0fcc01884530e8e1d548bc86b3269206bc0e294351e1e38648d48826a2f300c400683f3252221941ca88a11012098476a943522f250eea1a942b1406300ca188b0f21ee2c1aa18c785154d45e68bc8315286220b2a1acb0d0f0a2c62a18ca0318062a9c42590f7284621d2a16c8970d6528ae7a9800d14561d441fa542b9e1e20b2a0dcb1b163a2b54a0d8afe94573d4c01e800d07aa1c741fb838f07ea00bc2548e070e8e1d54a16881b286e28ac33184d72856073c64c9426a857135c01e942b0c7638641628395069e06b40e8942719324fcc9ff8825161a508458253ff9406300c43a884b154d4fcea188a80945700347a9838f286e1c741ea83f7005a00bc25483f50e8e1d54a1685271036381c70c8453072a4ffc2f193f306b60d443cf87f30d6628ac0d79433286a2114439943994524b264e186ee945738641628009072a)) (q (ReplayFast.packedGroup 6 0x1ffc33d8679021e37c4004803f2a4f092c148870310415336a6687a50f462c02a66cb030f5e2c2a1accd7f1535039e07394b706b10fc633184d886b3549c1ac84ad07e254940738f8b07ee0fcc29092e708a21d2c11d952b2a121b6ca66952d89064e7aa66c77b051e533426b8ca39946003aa95c3a5074e54a64f9803e9fdf3fbc99c552786b212b41f895252a260fdaa8cc2b92a3154963a883f2aa470a1c1408266aa2718649f8550ba80650048e28f86970b0e945c2550184761df21f8c0e707e252de1e394b6a877136401f43f186b2542ca8084ad2876547c1f880e70e3a3e2c1f9874f0c32183c1ca839f2a262abc9f788251406300ca1c952190862ab2a8fc75507e5544656e864715ed50eea1d83592a161864a8880e6aa3b2dbc410551b858a003aa88c521057e1d6c41086d327e150ee1ac84ad07e61d1c22895012a164b9c30c854d0c1e039c38e88a11c4a5444a1d5519858a072aa8bc81d0db6538aa1dc395074250ec11d9515807e4bf4241877aa87750ec76a551387423fbca235511a5ce0ae48bb84c504ba0714a87d48906c927ce33c87d713e5543633a9446898b0ae4262550b99f60d62a84d23b0476541e3bc877d09061f9aa82c35b0bcd540e0b4803ea2c7458c5ba55018746039aa7fc5cf0eee135c3f343f18a8e0fc2a7dc5e9288e51e6a3c82b729ba2294a7d54fd952a369453e4c3b98762092a67c52d299d53ee9558638a9e7208434294f2a99f002c24294cea9f3185401854f795a6142c57154f5857653ce15e800ea933381445f9498a9df2b4454a8b0d15c22c1453e850b1ad21b2415588aea9bb04fc0a082f4a9ab0c7c67053f7884e00ec26393f6a0f72c3c5608ae3160e41ec58a54d39be2179aa3cd4b328db27bc54394431b7d517e0d6800e9a8b2a1c56a80a714dd28061908ce081cf039c1ac8a010b9e52fc6a2543382da2e126a2c16d29ba0eb2500ca0101ce0d642568f8b07aa3514229845708a25354290860f0a9a186497383eb29a653d4a79943328be3f341d6923b297e003ca3694eea86750cca2fc28f075950ce1ca871d13e63f34a3c8b7d050248eca5f800f22661afc40e85d70eb601a417f821f035e50cca2d945f27dd53d630c860f0a421d449fb94f3a07653c60b48165001e0b0c03454d386b2039c6a28451095a3e2ca6954ef903a175c03454e986de29aaa71c069001d534e1d583a916c651e64f9803e9a8b12b4a6983f89403039c1ac8a0102da173c3398a2ba97e00fa500c359095a3e2c5008453288d280629384ad07f2151c2bf40e786b2351430780e7140205b4a718a2b140205b41ac80e71a8a18642a3860f0a4212b47c586730b0600fca3c8359095a3e2c6a285210a8e28ac2c1875123220c146584a2b940218ec07383591a8a1864770839514554fde9fb83ac9c4b0a3c7124a0181ce0d646a286190a8e183c50094e90ea21d5c7a894eb914631da500c3591a8a18649f88d4529d2114407383590e3a0f5430c860f25ce15343a387551daa0e544509475056e2802a74c359095a3514a69c5211bae534c1f954e783ce1c6a500cee1140220241308263053e0bd47a84a018f3e280443954df835e1bbaa43d2510bcd039e1ac8d450c32183c0738679292a521a073cd450a420d64073800b0786533a073cd450a42539c1ac92e70c32151c2a6861b0c1e12b41f984570882511ca6f94e929d61d443ab874b01cd53b66c4810e81cf060c15280e7134a208436e8d75034e06ac0d080bd04ce2f6c1c654eb8bd25394a758d230fb613446ba94cea9d71c743a387cd0dba220c0d581a10ffe099c1b48ee1286a20945028a1710b62ab2a74c03f29cf00ec0b28e170bcd53964d28820a9bf0d646a286190c36183c290803d00720a3c70b85e7021e220c6c4874b0e8e229a6a2c359095a0e3c5f88cfb232e0fe4005852d08a6355c6a294df0bcd538e34494e1807a0eb2a6fd4dd02da14b41d6861302da00f43448e6f060a160aa6ec6792511535e4e38b971186282ca4cc82515a235a45704d4586b212b41fc8cfb28d20e3c1ca871d1dc25264a6b94db1a8953561c794d4a9b71d449f854d995a62b8c8e28b18a9af0e3c1ac94d599f614b4a69c00b299f355c2f354998016355c29685e7290f05b443f88810cf252626abc13502ca043a262d17705e90d66a43946f1aae534ca6a94b906b21314a6783eb001d533e6eb94cea9ab0e7c6ab54d39aae0d6426294d1a36e2e6c0075487a90e355aa67d38f299553363a8874b0fcd532e3bb877b10360d6c2f24eb18a5e3ac401f54c382ca003c29785e09aaf355c2628359298651bc1d684c506b2530ca378d570a4253265a5803ea98b14842ef85e11bae5164a274d57898a0d64a61946f0a4200f41478287050248eca5f8b371aae2074369847d001e114c220845125f2154ca2c808900ae021c6838be10c760ea434494c50eae072c80f889b29615316290855300ae0224035828b072a1c74a62886510be22741b4830f062a2aac5958827140a280c6388c0310ea204442794c785ba29a2595ca9916122c5c5408b2b055626baa62c05701120a04143828b061e52c410b8332a9870e3ca2894bf007e2ddc2ef8ee509ae465ca60c02f255d52fe1478f07255d52f66bd90f6a9772e6ca3385dea97300fc2679194a96f0afc8dd51958a5e46523d0cb111586) (ReplayFast.packedGroup 6 0x114cab283f7071e00b4a7685e4854f214c521424b849656eca998a95281d092eadd95332a7a2a5407386790cea385c2f29577054e21940cb885f0266114c2db887b1be200fc1f9876127f620840f2802f1c8e092c1958291042a4f62153d4a907ee0fd401f802d005e1d3c3ee8df1054e3baca9355938cce564aae2c67b2b89571e2fe8af4ab8b4f2c2f155c3821e4c9426b85e2ab831ddc144877cab7f00fc36987d529261de411a95810aa556f6a9886652a6e177c2f0845308a20e3c35a815b298956ee54a9586ab7333ec1fb838f005a00bc2f2898124a23b5c00485831d9a1a24adbc77b007a0912adad2e72b67173c01f95b18fb23c1aad7c1e3052156b6a49800eab57071ca6a55a9838206b2ad3c0390fce55c2ab5c5df0906154ca62956b2b4b00e43f355a3942e56863c7959f9526369453d559d8fb208d43bc559b8212003aaccc74f1d561b4caca8dd707e654dc3bb92b30faa059c01f5047a7b61b4c755911b0cf621ec823901cab2f1b4c755857f0cee00fc72e87790e3608d47a555958da63aac67d83f7071e00bc3be8981264a4adaac9c5e30d6a056c0875591807e527e0f1830b06260c94a4f558f8fba079438d558d9116432c2ef558b838e0bbaac4c6611829550eaa19434ab0f23d4556558585e2085c17a553f8576504aa97d52f27ce558c2a950cb89a2385a6eac25f05e92a560738dd5152a54cca3d90cb2a3e1d5401684a52a6e1794abb898110ca3b5c02f8df12aaa391aa3dc81b0a42217c1c78dfca1973754aba87470882114c0738a952a66351c42f88650fe62274a3d83ef032e40fcabb956b027a0e2c2418fcd04be1de440e957d0d1200e4865547baa660fdc1c7802d005e177c2f2898126a23b5c02f803d28f52a566ea83d50e3a2a5440d881f0a4214bc67d83f707ea0e3c01787470eaa1ddc3be8dfd256e1f043e1819d264a5614333953eab0b2eb4016931d268d560e1b7834aaafb160ca4dc057001d524e36d8f49a64a1de254ad4931baa0f5438e8f49095a33ec2a692e72a620fcca8f84510e8e526cabe879f152a1dbca798bac952b4f8400781090bce18ec0b58a95057a01a29f0c6db27c155f6a4d88a12ae23f34404800f04b61de405a9516a937228497e880904b60a6c3bd8483007d3d26a498dd51e92547c3aa802d005e12941fa95370bca55dc4c08ed700124bf43bd82450aa600f414e9393293555c607f81092af54f2e0b181090626068c00752fb86260c2c9e5800e9e93524c6ea95750e8e110422980e70e3a55c41f78553134a55e47a492fb0f3e1fccac186672af92a564f78a95152e2a647878ec71bb1560e38e953f2afb2aacab0c8251406300c6a0caaf153e2a8ca2d8d40a5f70f5438e956b0cce55f45d6c9ef152a293c92c8a8f1e1e209c5d689a89e933754aba84530882524c3a389a52af2039cab885532aee120c1f78451298a1a2497d957d2b060e3436d87752ac2072c018934504ce1af480f829b01a6037c7a455838ef24c94ac08235007d5606018957f810e003aabec091011255eeaab8030aaf3160c41080b916ad55de2ef95630bc955d66eb875f2ae71efc6bc557187ee0e3c016802f0bbe17940b38df124a24bf43bd956f9e960c4aa49cdd5292612b47c583f308a227cc0738cfb25ce55b63e090d50cf6173c783803eaad717843ef80592aaf3f340075493934a039c6ea90d50cf61f04442955708a61d545a588210db65584ab383ef0aa600c4a2c85e52ad21dd4a4955698112003aab3c38f007e1dec2f282852a89558601683f70aa6023404880870666556aaabc0e71baa1f046eb83f30eee1dec2f2802d005e20747a59545a4a20c4aa17cd13151d509e5718b071a262b026eac0e707aa1c74a1794812aae207c29085270a5e33ec1fb83f528d20e3c01684530e8e1d54a13885f10ca227472395450bc62abc6ea81d12a8f207c189830b0642453aaa2d25129020c4c0e88aaf1bab55145868afb160a2b843238dd4aa8b20945058ba9154e34e45525427805e00b4a13863b1daa551433386632a8e556e185800f03d200faaa2c63b2902003c7a89547061a0c2c0e89544a84f178c087803b0072056c3f486b5284d555ea95953318a254aca99953d2aae1d1ca1787550e3a54ccaad9561155555969f381972ac7059ca2c55618c7652044128a031806557e438955d954e1ebc552555b953227bc432903f071212942f28d891dad55662038562aaaf54aca99953d01ce375c1f985e5005a219476b92511c8e01640329555aaa61d7c18f94d504120c42aa9c8210e060c4aaa8c3111d820184185554f817a0c32aa1d4812a8555360f78312aa8f551ca1a554b8ce619dc3f09549807e3c740075547a9020c54aa1d543104d5516a228cb500d655145868dd516095516669850b26174c2c57155439406300c4388aa70f5e55063c28b06aa7f114c22886b2aa7b177ca97838eaa772a4492c86c30ddd54e62c48c6eaa6f375c1f984ad0bbd54aea188aaca85f039c1ea871d2a56148429390d519f60fd46a387470eaa2e1c5bb8e19103e3c740f483132862453c58c8a65064250baa9ac1bb14fd54ce30c8cfaaa63183c67d552f8bbe531401d8e16aa57039ca9590d50cf619e4a7286dd035600fc0d387cf110a1ffc148542fa85e29faa95c7470f8e375c1f983f5110a222c016802f2566))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7a40d6533d8cca50b27cfc7c127d53b36703800e84971ddcae087e681bf039c125960f01be54cc42f8865105e20c444c889b1f3e391c1fb83f30a42065ca9787570e9655dc09e956b099e00c4aa58ecd0d123f344d2816b22f93e7e12580df2a66217c4178865207e12947cf85212aee065a7cfc0df2a66092c4328389207e12941c3885f11362264418882f2c1e039c38e83f517e2115c3ab874b2c0a24ac804809d24a207448eb85e30bca57b431d8ecd10364cf4a408e1928163e7ca66944509c628a44cb89cd0dee53b476bd00315b5037eb07824b2c32037c76b87450e9a515c3a58dd707e600b425696050e9a1484aa4854b106a504c4f454ebaba602f276bc0df04965864290960f29d61d44a928dd7005a00bc25695490b1a177c2f289811dae1a240048d89007a1f0cb094ecb807a3b2aa75c0df04965864b0794eb1bae0fcc016802f095a1484aa4858d0bbe17944c08ecd1dae1a2400495b71b11584e122877aaa931484abb8552a9d7092c3ab960f01be515cb0780df0496114ca7540df8496586429095310b3e239406f874b2b4d1af60f7830a81bf092cb0c859f11ca54c4aa49525113e00b425486bd1076037c80f5549849658642cf88e52a621484aa495a79bae55daaa4c24b08a258642cf88e52a62039cad38087026e1af435a88310cc6199caa455a7849658642cf88e52a62585cb07824b0eae58641f784510b3e2394a98852101ce569cae4803f0b3e584ca728f1d103a5876a4d917cac371a140075619ac1e092c1fa87510eae5864a2b824b07ea114c1fb802d071e51a467d80e72c26581418695d324a2178c2f286630a5e556ab0cc24b07ea1d5c07383f7005e0adc191900923ae4c7417756178a4255dc9f38e172c2b00eca2c4d9fab8243746cf561390620ca480f561186460bbab07d60f049622345b08cfb10bd583e556824b01ce23d444990d5184f221433d8679184d338615b832319c220840d089e8ac1b06ecb05c50b1389582658a85fd15f1571eae38b06ac0f0bd4177832f0129581640f85e5130237c2847c895211d580e1fd8d42ac033b1c42d55ff9d8e57eaafeca9d238a2a7aafdd5f710b557e6a868e7109aa109a6e2cb0715c62c5457e8dc5158157dea748a82abeb3b4c83d55f3815e00faaf8c5270cc2177aaf7c84f1f0157b615b8f89240557ae18580d5062557a63d78bff1965579e2d09186a1c72c3c56e8af721c62b32af2c5812bc7134c2134bf7904a2fdc7e255e1862a0bdaaefd4cd1bb15776297953cabb72a4c0538a7aabb3017c0074c2f8a4e30baaebca97151a17f4543541b9e7a506aae9c16b2ba55066a0c8b1aabab058c2c347a18f422c6aae9c1630bc53cf679e8ad4ab9f199c683957102b61fcc3fa86b8a7974f2cae78312a1bb120c86e55d1a64a517aae7c16b0bc5436e24190daab9b2a343238a88ab970adc18f82ee8d1f1a3c3f855a7ab92199cad385e0ab93120c33185dea8bf1de4914945eab8b2a745568aa321c62a7aae1c5e10bca19e470b55bf82a203eaa9ec03f2a7a003aadec88b2196178aaddc2550fe1313e5648ad914ea313c51f55b986960d1c139822eab33203465955978ee608e42f1959381fe00c2ac1c8492b0554f640f81e90625549e5658ac51a262ac2a76caf716ba2bd29fdc81f1dda2dda813c103001d2a5603c8cd284972a54add953304961484297885f07ee0fd4a34838f005a114c8139593114a409cadd824b103614841c793fb0efa54cc40f80e72b89246648c81bea98f334c0948dbea7f756eca99824b0a5e1484a34838f07ee00b41fa8453204e564c0078a9527f6503a84ad09510494fee01c803b071e039c33d85e31116058c72a87e2a04f092c29083f7005e00b41c7852f103656eca9990270eee1df4ae192b6a04f56ec1258521071e54cc29783f7005a043c2f18bf110ca207c54a80e7204e198c72393fb0eb60c7caad53fb8a4e14bc59592292a8d409eadd953310be2a5445295bb049614841c795330a5e0fdc016810f0bc618ec42f8bf10a4e207c2848a9501ce19e443d8b2b1f0e1d6c38e8825140632e4a008567013a46b2595c03f1dd6003a125d5bb2a662a5412589811bae114c228885f1656229433390270bc12caeadd9533049626041c78dd708a6065c01d8e1708fa219422b903f1f162a54073867b208e17843ad815b02c62cd483349af935e209a125d5bb2a662a54073871d04964fecade952710ca217ca6283690d4a18ec33188e500d655dc09e847d1bae00c481f845704c6099412f953d0eb653b43cf9229043e0c545558b2b104e37645028811109e31c4a635595904246b4ab3c6db293554f6add95332a4e092c9fd94c510be1a94472957708fa198cadf552784964fecadd9533152a039c1fb838f2b2a00b42ef85e50eb637c4a54c6630cc256429fdc24b2b7654cc54a80e727f61d643ad8453088252a443283ef032e217ca62903f28b204f4452838b20ba21ec12f94eda9261de440e949b235952a6a9983f7071e00b42ef85e51be256e433c803f0fb2559a9fdc24b2b7654cc54a80e71d565654acc8761298a114c2209597208e1a22125d5bb2a662a54073953d0496198c70b85e529520fdc01f93fb005a00bc3ad925110ca0e2c18f93baa9535594352885ea7f70fdc0168df124a2554a125d5bb2a6654f454a824b0eb2) (ReplayFast.packedGroup 6 0x3c5f894b8a69317947a9c3570ef90876162821c97e305ac0344b578cf60b1c08690af297129f6027809901be039c5cd85df0bc24cfc241823b14fa546c1af4a7d8476042c5cd8bb704ca2d5ca2f48c385422022027cbf1118650b4a08809901be039c38e94610c7615942f28981009e29f43aa83f510ca3e141ab87f30ffe3ba401f8673155e2aac4128a03180632e4aae934910e13ba60ee829094fb013ca3088c3285a083438e88650c760f541b4948d1b0e29f45868a631ea62c126c3ce19285628144e08ee9109629e46c38a5e9dd350ac50289c11c324c6c94786ef037629743d78a5e809f026406f94610aca260431d8bf1118650b4a0882c50312039c38e884528f61d54a54835f047a00fc33986632bd2013c77454a997e251eca8f802f041a037c04c94610aca17940828392809f209450188bf19721e143cd8b0115ba2aec57b8e51117a344c788804f115151ee10688c30e3a0f54a3a546197e250b406f9411058a026407395370bbe17849e5845308a20e3c865810b020a08dc1af838304c6202445086b5030220842a981a72bd52fc606f809901ce230ca08942d17e215942f2898127e21d6c16294a9281d515e0ef830b042e06b2a22d4cd10e150b6a1680df0132504410680e7288a351cae18105058a2e1c3e7823d06be0e4c14d8291034e2082a22c09901ce5632a16c0df0132570c0859411058a230c073875b0eb2114c220950d17e219e4ac84bf1858a2fc49e5541181be0264a5d93f58aca522a9f9c2c528594f2e2ef85e1094a0414018531b9e1e3762983c10b06cd46e63a387492ae9457616388209187026446180df21c71b4c6f648c38132037c46187471bae4654aa948c38132037c46193e7021a554a823c4d309ae1c6a73ec6d724312fc611b835f07064fc2461c09901be08341fb83f5071e2fc4017874f232a26042ef81cf1186003ca0882c50dae515c4e3c1eb007d230e33c89c7103a230a4e3c00f0dae515c3838b2a9187546c410409981be1484297838f1d9a14841fb820d11860fd422b8453005a0e3c2978527103e039c73e885f1062226c4e38099030603bcaa74e7d8a42230ca6d83f4938f574c18648c38a5e148440f80df041a039c1ea871d07ee0fd4a34838f17e200bc82388c310be21941b489c71a8e51ec3aa93090fe6073c0078e7d02160d9c0d193ca9cfb149c73e8e1927e6298c53e8b05161a50647a9c1bb1fe61ebc425915d237139f629388251406207c284881b1ea613642ec83670346441c73e4f53903e206ca1649c781be14841c7852f1d9a411c3ad80df118614845f8838f28d214bc10680e7001e271ca07863329da0fc498d803f1d06085457dc2090521271e40f852f208e037c461800f0eb62194290838f1036039c7a989c7035a085c90549c783be1d6a461c521071e14bc06f8ecd01ce037c82393070a420fdc017820d07ea1d540e7852708a600b45f8838f28d20f5438e947d27ea386457d93f9287e271c461878521c54fe6a9a8a64a7eb0e4ca3053078a424fd2823c52107ee00bc5f8838f28d20fd406f820d0e8e1d3c0e795bd10ca411ca0794ed0a5e206c00794450cc64fe2823c52107ee00bc10683f50e9e073c5f8838f0a5e037c0739047260e003aadec52107ea1d1c9fac38f0a5e4fd406f5555ac122b3a9fcd555103e206c2f184d906ae4fe2aaac81f10361c1c26b81ad06ae178a983c81f103656f4aaa8e81260e515aaaac81f10363d4c1b381ad0bb21c1c4455461a9da207c40d83611d021764a2b86b30fe60fc298dc81f1036586273ec63b180632e42b38add15ca212c98d421d84860d9a106c0df01ce0ae4b02820d095a153497391771cfa1312106d6050a42037c15c820d043a114c2a588351bae0bcc41091950342003a10ed6050a42154c04480df041a0ae407396211bae54dc10e867328c1087610680df2c0a14848c380e70aa658846eb808929d624aa106c0df19325814290820d08a6152c6eb83f32a6e46542549555043a003c29082b928254b8e0e191fc843b0ae43af8ecd25c61d7c31d871d05e647f418a821d0b6e19d4a568ed5108a1e7c6ec9434aaab5814290820d08a6037c2a58dd7232a0ae407395e70b1253acaaa420d81be5814290855301120834aa9cfbf1bd950de3c08aa6841b581429085530112003c06f96050a42039c64c91870aa6024404495532c3e12942ef83ef003e1d7c4c084a92c460ae40e19629286e19cc26b94eb041a0bbc10e94ac841b1d7c17594ad041a0c42b0fc2b92c3d554eb0285210aa602248c380df0572039cb1296270e8e375caf894eb2aa5589e07380df2c0a589429085530112589c6eb87612a6e2604331800f05721b5c0e181e128ad589629085530112461cb1296271bae1d7c00f95371302198c00796298572070c01f823d03ba0a741af82eb043d589e29085532c43022404882b92c41589604480912c470ae43ac962187de587e8bb803106be08dc007560599f65812af4cb19163a2c1c5718b0f1582209436495e8ac3300fc0ee9456ac2717f456655bd821619ecade560581be32641c79195001e381ca9555b784fe202257dc6ef2356535c5688b190bfa2beaab5d1f111654fd69fa800ea9db042c33385e29ea70d5c11e95bd1ea64b6aa30c92b0646574caad5457a8c200faa22cb2b27f600faa16c03f047a)) (q (ReplayFast.packedGroup 6 0x2b046598b06a6fb183c30c937ca68f039c10685cd21a90836027861901ce08343ac83eb01be2eb49f8420d809e151c2e684ad041a3e2ca2350db846650ea106c04f0c32183c973854d0bd21c7410683eb0ebe436ca1895e8a1b70f1c1e18b3716b654043cf825d29aa3ec6b0c9561283108360278619095a039c1ea871d01be0834a8f8bad28e9309e2f39605205a0b1ca334bada5ce08ec5d6881d0db652248164bada5ce1df42eb941a96db1d2c1fc4ae18ea20fe239fc25f0ef91736570804f0ba2173c25680e70e7e173433086750ce619dc5b68bad0eae1d2c8cb803f0496309c73782b72909309e9f88bb516e92eb65b6804f095a0fe25cbcfb115912db602785d101ce4b9c5cb83eb16d92e5e027861915c2173439f85cf095a3e2c8c88bad2ae924165308b15152629ec52281bb062e24122e6c73f15c2013c2e684ad0bd2039c1ea871d184e50f45ba8619111a2f4c430838304be583c5ad83c7268e208415483f90eae500470c945d1cd635a42858987131a2e5ca9d90db10a6238aa2eca61159e583453d543d984e19ec33c873f009e173c256943d232e2eb401f543d8e7e309c02792e70cf619e42e7803f2b624fc26c3d50127e1309e39f8ae1009e17442e684ad01ce309c5ba86130c32361c76583c707f21d5c3a594ff283636c4a4250dba87a2712613c73f15c2013c2568c271d96436c8cb83f90e9653fc9f850db8e7e4fc4613804f25ce361c1f5873f0c7617a459b8b5b0f3e08ec7f7cd41145a26ec55188f5158235fc58a4d87809e17440738b6c984f1cfc02785cf2a620f1caa98badab824fc25b6cb6d01bd1cfe570804f0b9e173431d84ad01ce0f5438e87510ea61d147c5919107f2153430c860f175a1cfc33b8fef2b8237b4670884528c63b525d6c893184d1cfe0278ae1095a1d441fc860f0c3215343a991910b9a1cfc6f68ce11ea11cfe0278ae1095a1d441fc860f0c324b9c2a687532a4a1d142e6863b0e3a2cdc5ad879f047633844f78d41150a2a2439f8a8e95c3436c6c3867501ce013c2e88bad16ea584cad78bb515c20f1c1e0871d1f0e5204a2e863b104a280c601939510e21e7c794545d8c7651745018c03288a4e52a08c289050a1c6a9a3c6790cf64c8401f4d87809e587c57090db0bd20f5438e950a96370a14a084ae1a1b64d1c073804f0ba22eb45ba961315c256bc5da94810c26587c1e3863b095a0f5438e83f90e8e1d546c38b1b28c6525615b8e6e9b0f520431d8aaf1c320f546c3955f1452270c45f86ef104e06bca764bb587062ed2570d347009e2eb430f8b752c3e436cb0985d1095a17a40738ae0a68f013c5d6861316ea19e433d888f292a00fc3e7927c95c3002c31d83d50e3a0fe43a38e1928365204aa18ad115c253bcb05903f035e0adc9a35543a90220945018c032abe2b948e28ad4975b436c9f8804f095a587cb118639028204fc01590db2c2600342e8863b01ce0f5438e96270cea0fe476a87470eaa07245c48bad2bc2550ab13c04f2c3e436cb12c5e907aa588638e9620ac47013cb0f90db0bd20f5438e86612c4350c4a6c561fa1b6013ca3cc6192a55506e15f902ca1b7584c1e3800d009e173c25683d50e3a2cdc5ad90db2b821e7caa995af007e19ecb0f941b256e44dc015825f0c72526412583f90e9e12b42f483d528f152666fe8860a83719ec31d85e904762dd4a0d94d9108621c4a4c8a28ac3f584c02785cf078e570486d803f0cf62cdc3cf8b5b0c7617a438e92e70c3208ec76282b72c332ab476395ff1436285445f8c03104a21c458d5613809e039c06f84ad07ee17449738b6dac0a2db48165605858a08dc1b355ed865253aaae8c78515ed553eaa78a7eab7b167c35b55af8ce619dc01f55758cee3fbaaa9c6630cce00faaa7cac115a6299457e8693149152bea578aa6a96f584c57b51259576297c56e8a79159a44945215463aabe27bc51489c32a751ade35b86b497e30ccc186404f809e0f0c296800b17e252dc2f2898128c554d655395198f022aa2a76c3152bd952ee6018cb92abe2b0c5728b091e7a344aa5bc04f07860f1c04c952aa9530a74ad7548d807e1f2c794547b8fba3ca2a30ca6f037629525b8c86507da2dc2a2fd58f0ec14d269a49344a82309fc13353cba2ee0d7a9a4d51906bd4c062858d12a4bb497453f50dd84662bec1334bf1a96e013a53ec4c909ae202204cc52d13024374ae0803e809f013c04c80df14fa2fc498085df279612941c1952527e14c065f88a7d009e026406f80e70aca46542f283552692217c41888212602003a588cb0116222aec56e8af71616533445a8cb2a7eb224c71c534994fa4fc453e80df041a02640278bf10aca17940828eb32a494c060d3830a97e329f404c80df01ce2fc4a5d93cb058a4c025f8d3f5058a0d7c0d58dec94fb026406f8a7d17e22e6c2ef85e1267e2edc08582650906003c36d95d097e3039c06f85db2916039c06f85db013237cc5b5cb6d104129f604c80df01ce29f499f823b16d529f607380df1cea5044a45435d8efa0d74410404f809e026406f80e714fa176ca30945f269212945f8546181ce037c0278a7d0bb6522c02780e701be29f4a0885db9c0e176c10e545fa91637ce40e85db1be550b640e83129ceb0b1473a54118bb62db41b04bf1a692176c10e8b6d06ce08ec1208031027a) (ReplayFast.packedGroup 6 0x9dc7ff80371f9225641cd5575a136169483355618c1e456aaa1c0b90826003aa9dc089213554c643086131149547e01d86671c355446432847d207d5436430826516e9542e3038605119d541e2d28b22a9f702ac00754f98d961bd2591c521164553b687d94ed03d2541aa77c587089216024a6c8bf06de2532622d48f25ce3112a0cc521012250627efc1030bc110de45d8983086d25364a68a29068a3f7c43954ed834643eaa6fc36f05560d12275c319063a28c2100c1d5040110de21b8439092e13aaa6bc5210c1e579aa4cd4cd10e5523e9738d06a90b52e45cd43f787ee46a2941c679250551d61b085d121a951b68b1885ea8cf212c6cb54639806523ca1190f72a21469616391a4a8bb0afc1b25453890a0f4c3bb84d5049550f67038243035a120c3bc828d0fcd50669738556a82f104c1e950d3a1a628d29e5c52d269317842ef810508f200c292ac10d173640b41b085e725ce3fbc0a084a70c71485629092e70aae44fc2a74b45968a003a8dcc50b1b7143761ca879f21b9465e40f8366a1bb280c6018a0b175221cc75d880d2831436e3e2908c9fdf1844a7c4fb1a39e161a6c3c4830f861dda613c60f0a9d0dd61ba885a975b21d4438827b0bd24b9c42d8697049e48525b6c54f0aae023c2db4935a05a4b9a46cc8db126a0a5a319c7af1bb917360d882ad03a623621fbc47f001d0d7623f803e81cf00bc92a40df98c60d941438246809f013c256820d01be17345b686190e8a039c1ae93db27e10d7610680df0e96013c2568b6d0b9a0d741f98f8b2672183c30c87450bd20fdc59b879f1fde507c3c7942487ef1d149f8435d841a037c02784ad16da14843a591911bae17342f386190e8a0d7206fc20d0b9a013c25685e901ce0f5438e80df27b643541fb86192a660fe429694412a150fde073820d0b9a037c9ed888b21961f6c382888721aa4a7c02785e907ee4b0c319860f114d0fde5b48cfb0a420fda5b4c52d07ef00fc08585e681bf083402783f70c3212b41fc874f0e8e114c3098b6901be0f0430f852d0b9a0f0c2f392510016043c6178b750bd20f5438e950b16b60974a7d4b69809e0fdc30c8b75041a173425685e901ce0f5438e8cc51f160e3c8cb83f92a02114c3a3857f2a150fde10685cd009e12b42f480e70e3a3e2c1fb80df001614b41e185e7026a49440878c2f2a562cdc8dc879f0c66183c1f58761270a3ec2319c3d50e3a50f21fbc04f0b9a039c1fb852125ce18cc2eb8c268c670fdc290820d0b9a013c97385e7021a18cc6c383c71f7d18ce1fb8521041a013c2568747232237b21fbc04f095a08342e6838f232e0fe41fb87470a5a4f2a106c5cd01ce2eb43198b69175a18cc2e6820d009e12b41fc83f70a5a1d5c570838f0bce184c30f800b232e039c86d9251021e00ec125892b2909436e106804f095a0fdc29691971bd918ce106804f095a0fe42298f8b0bd20f5438e86332a1a57f45554633841a0e3c02784ad07ee14b42e68bad0bce187c00583f908a6465c7c585e907aa1c74319857f021e00ec86d824b2a15436e106838f009e12b41fb852d0b9a2eb42f3800b0c3e18cc08780390c263e2c1fc84530afe2dd48cb85e921b62d6c12f9498a1b70fe43aa83f7001a0f5438e8e19049a535c86d8bd3207e537c9a250dba90251b4a774633841a0e3c02784ad07ee14b42e68bad0bce2dd4a3491971f16039c1c195010216436c3ad863309b200fc14c90dca1b708341c7804f095a0fdc29685cd175a179c0858b7507060fe4a348f8b01ce1d5443087f321b64d225d6d417041a013c25683f9175a1d5c1fb852d001a002c2299469071e173407392450bce1854928810f0072056c0f886bb10620c42a0bc20d009e12b45d68ae107ee14b48cb838f0b9a4f2e92286151b0e00c25d6c20d009e12b41fb852d00160fe42299469071e3e2c2e685e901ce0f5438e92450bce1854a0b8bad2796043c0ad86bb112e50f6afe93eea8371f3c4445417809e12b410683f70a5a17349228615071e179c00583f908a651a48cb8f8b0bd20f549e5810f0afe00ec0ad86bb2c4237f412553cb841a013c25693cb232e0e3c1fb852d0b9a491430a80312a0258929e5c04f095a08348cb91d482bb057496a4b1b963607c28b9c25f10c13d463f1888a998b207c2ea902c99532b242738ab0975b3a6c356950c88a345dc15c960687e313d41f8420d8b9a013c25685e901ce0f5438e85210a8e186c2a692e70c32183c1068bad110e435444588310f3e3e2c99c84512c1e002c1e183eb0bce1d74928810f007600e40ad87e301d22d6c00f825f04b6097417b821f03a233145718ac1160e4d1c6548dc4998b487c8ee95a3139511462e6804f095a3e2c5d680e721aa18649738521198a1144a0d93f1021645cca944cc59bae46442f3835d86ba4fc25d6c20d0b9a013c2568f8b2672183c66286190c3614845d680df00160f0c1e383eb0bce043c01d824b282d2eb60278cc50c32039c9f892e7175a08ec5ad4cc5841a173402784ad0ea21d4c8c88dd70c1e186430d852101ce179c6628ded24a224ac7a8537d898a0ae412e93ca998b08343a88dd70b9a013c2568f8b26721d4c8c895250c1e186497385470bd22cdca808dfd0f3e31dc66253478d8232ca662d4531d8e57ec6628d40841b013c2e680e7041a4d1c9be541995c6))) (q (q (ReplayFast.packedGroup 6 0x515627d9622a82f0df414f9416a89f090c00754178476071c13353ed807e042c816948e9c071b647015341aa0a1dea98dc527021a0b1c92a8c4906ce4a6633b915b848200fa773c6db1dcd260e163925489d300a45af898309d135463db84090de913a659f84e91aa1451e044961a802f005c55550d3a3ba07441854ceb92961e6c46b8b5f12662cfc0a98349032a0d1a613d2e7268100de36c8485282d005e3af8ceb002e180c29080370c32217c0278865123a153c3b5909b113a16948338333228e178482e800900ae1a24765929903e20c42090d2e70a425064048944e806f2a946758017184e04843af86030fd61c74a90842f21a650ac98d8a05140628343db87b9142e300c4dd8aa314d62ab474c8799006d434ea908825140a280c50b8c03193a21d41ca8aad21121e643cd8aa311562a0a866c5e925ce216c11d83691949422615c91770045309e02789590ebd04860908aa48c0711f427c83ef0c2e12ba090d52114a21c74412871d14162ea4b158a05141a26ec50b875f19d6005c31d8121085e1fac5568aa30f361e6430142559a0e46dca9d909b2ae251520dcd17705720e5401141218a421674307894722b61adcae491b70fe604bc0ad804f0302524c2a880278106003a00bcaa5002e33ac3af802714a2283c027853b085e1c740dc8a9d1546204440786c10ec61fac4128a05141628346088c71175226ec79982550bd2048434a87b7096a1bd212ac8570fd624743608f0f14d64bbc0dd8255235504862f48b750a7e1a5c34a824f024106e654e853b085e20945018c0310e21ee44128a05141a270463889bb037114ee23e84f90c3a12ba0dccc9d0fd62a8c84485e90bf617fc48e8c27037209644d4853b1e1e0b8c53550898d2e1a540a688db12fe126c2744fe388fa13e42574eef80463a849f6491da07e2192013c02714a100de3cd8c26804f009c00b875f085e1fac38e803715a62b2442188251416280c50688bf0f322ea460189bb1bf61e6cb158c9d184d22ae7908f6e806f548401b469194fe4fe497789a904ab0f7445540378e3a209400b80370632009c5568a031806281450689bb142e22fc3cc960d154500de01380170ebe10bc38e803680e3016417a40378d82209c5018cb9140a37643dc87b7180621d401b8a0d1376285c45f8aad15461e64866960c804f005c013831d0d821c7469d8a051416280c5d48c03197258ac5568843153a327443a90d3153e3f2c2858155130a237c0268eee804f005c38e80710cc2548454e882714162ea4b1586c1140632e46018c9d004e21d2038cceb0ebe005c54e95210e3a209c5058ba92c561b045018cb91806327443a960f004f00dc54f402386c20d7c0829628802f1d7c48e8aa514a2283c38e8023002e209a011c31d2c5d005e54e871d14162ea4b1586c1140a270450688fd11823044507842f00e2008c01381b904aa26a410183dd1546191c325864d225e236c46f85111192259c00b840b00de1bd429f886b0d22261402680ca80e31c745078070923b2474552426d9fc63aec136827703f93a8e0279622923b33ac3af842f0fd61c747518a5514ca589c52d864b0c9a20942fe8a051416280c5068a170f322ea460189bb23e21e6c59f88db123a2d7c4bf9088ac4f295438e88251406300c38e8a0b175247c45028799142e304434688430c7616ec3cd96212c1e3194b058a56ac1f164463780bb25fa583a751c71d104a589c31d875f0fd61c74b16831d2c6658c4a128ea3149158c65058ba92c561e6cb1856338c762b2451c86471d462b12b18ca050f32210c50689bb1406300c50b8c110c7610bc2dd891d2c4258c4632960b15b12476421864b0c9a17f446d891d10b625fc09184e90d3958c67518a3eac5f18ec5518a350c8e3a8c54f562d8fd62ab4502879b0f32210c38e8a0b175258ac50689bb142e10bcb168ac90c07192c3268b3f11b62d7c4bf860309d2216c091869cac5b1e6c38e8071885e01c455149a18db22682b07c527288e58942c0407194162ea4b1586c1140a3044323864b0c9a01c4b0788deac4f1c74412875f19d6589c556562b83aa1ee48ee54d995a60f9425094d8ac4f2a7450287991406300c38e8a0b175247c43cd8843142e304434685bb2c4221cc632879f2c16587cb138a9eac5308ec0185627828a18ec2c8944718de589620b8413017256b2b11c47d28cf184425750cd8d8228144e087990f36282c5d48a170376470c3778b5f119e234c1ee896528ce3eec86688b0ac431b0450287991406300c5058ba923e2285c608886f02b21bd425f961f9086582c1db561996ea4cfab09c47d095d470e1bb91c2ac1f259ca334c2780522d7c4c18b3f09d2053434d49598a421674613439b84ba47e201bcfcb25e2142c0aa804d0ac600dc820895905620e6ab06c5fd1bf61b44979885a99d733ac553560b8cb62cfcb028b5e80e3193403856058c0e424442d5467800a074c20586f899d72a943af871d14a233ac803c7af28cd33ae6758e19085e20945058a031752300c69c8d4321ee1ebc4258159097e23740ea803711be25644b3839b1d12401c4c24e89897e1574744500785660cfc7cb83b9177122ae18c879d13b2277c46b807b200e22ac16f55e982b657860978180ab4713f42c886b29fff350c25f8d39104e28145018c7118061e243c390f702b2) (ReplayFast.packedGroup 6 0x150c29e807b1a55070611d91a5038105ee0bd88451c32005c3aa81f30e3a16ec2da8b07161e2b04a4e882507ff28145058a0311ba2ea46018d391a8643dc13b84bf1f7a0ffc0ac88df12ee2fcc238818f03b116d60bd94308a6b14842a742d986fa071c15c82ee837f071cae5417b8ee6013c16c945b0ec618ec00b875503e61fac38e81bf02f62c1c5608ad3152e1b0467788251406095c29a82c9055606d424d88e31f7612844ec879c8a6b2b4c5608b070d8233bc4128a0504ae282c5d4894b18220f8c54b87630fd616ec29a8afd0c9619341a28f33298e3e9a1a2c8170a22245c0c5818d23ba21bc3dc834d068a235408e90328a6b2b4c5608b070d8233bc12b87630fd616ec3469455281a00c425081171f4d06fe29092e7291e177c23e87df213505ee38e882505b21dcc94b945b0c76005c3aa81f30e3a28145058a03142e2ea4601817b0b6a3aec2f495d716ce280c6018a0b1752281450b800f0db6246c0a281bf0c963c842fe8601159647c429a41bf940a16ec57a8ac9037e0aac3cd962112993aee42d82591d7516d694b804f0c7651547f780310b6a045c3468a031806282c5d48a050c761c747ef800f123603fc2f085090a4e47f415593f791c64a9e3608aa4a3fb285c6088a7714de29c43cc91f10cb21e6cb054fdf9406300c5058ba90b762a1c547800f0f361e648f8891b119e58840a28c6511b505ee3b982d90c76005c0bd91fd1fbe2d9e29785e10bbe040c5b34fdf8e3a1d541648a05252e18ec0f981bf1fbe17f454e4fdf940a285c38e8755252e516c42d8369001e3f7c48d80ff0bc2149c953491b8db6361c4ee41bf93822bd455b8ac9001e1b043cc83e303122f443cd81bf122e246c9c3d4c711ad47f600b82d928b61dcc5028a17252e18ec2f491fd10b60af41b4938708fa00c410bc13f042e53729c3c2bd0a5e179c02c9584842f085c1785297801a1b649c351fd85b2516c5028a170bd2216c00b8369001e070c15d94dd1fbf0aec0e1940682f7013c31d94551fde00c40bd85b58a5e3f7a0bdc63b1fde46dc027945500621d5494b800f02f61fcc3fa86b30d7205fc2da417b8db6361c15d81c30eaa524c0bd86b70b6a022c8fe52a7abfa2a6c1f18a9ca52f3fbc8db85272be2572495390dd801e277601f87c529251dce02782d928b618ec00b87550e3a277429090dd0ee62c1ca1286c1104a282c5018ba91806358494b800f01720b0c2c393f723594a5e36d82391f9a1e7c4398395134a515a92ac00f011253526b0c6d9090a35841e947738c760b644ee90dd009e005c3aa871d252e341c3b9960f00b2426a75dcebb10b51dce29085df053e00bc12a81c716da1e7c3b9909b20b2209413382eb003e282c10f8ba924a94a5e31d82d913ba4374127945b002e1c742f49297104a28145058a03142e2ea460196011d771e64a82864b0c9a3aec6d283732ad629daa82ca8d1b4a29d275dca691d762a3a94bc71d104a281450b81c70bd235c4ae550dd8a4200bc3078947236e573ca2c92ba93bb18ec4ee80170eaa039c8db829f005e4a5c86e800ea52f1b6c11c89a52a09437629785e10bbe042424192fd252d27764ee82d9002e437414f802b0c76587c29785e12b9249440848065007e08d41c682670412085c187561f8c76583e8db829f071a070600781c10472099a86ec71d104a282c5d4863b236e1c7486e800f0db608e415d8fcd2b521e7c92ac1d123ba2a9286ec1c70a5e178402c94d493bb093c16c8763002e1d540f987eb0e3a17a486e849b1b6e495224dcb0715822b4c53f86c107c633bc4128dbf036a281450585110a1e22c47dd8c1112e2277446485430f3a01e424d547d802a10ea92ac5e92bfd437638e8db70b761c7400b81f30eaa0b64a2d824f0d1a0b24a0681c7053e35c492a82670db208d46c390dca81b2c1c5608ad3152e1b041f18cef104a47146df8a051416205c4a58ba9122e062c0c691dd10de130c3dc834d02a60eda92ac1c70d1a0a7c127945b0c7616ec6b88267047208d4007852f00e2179c24190dd807e05145528825153a282c5d48a03180647c45028c110f32587cb108c6480e30af40384ca388fa381a16cc0170eaa0b64651863b184e08eca06863b184e0a7c01785212c46003c08682c724aa179c24188a109fe20241d092fc9d773a64ab54ca38a4218ecb11860f128e57245cd810b2c1e003a16cc71d002e1d5431d90dd104a28144e08c11142e282c5d482d91406300cb118ca3267e149ca128ebb048651f275dc81f10361de43be879f0bba3aec93dc39506cd328e31d962324f6090c120947d2c4e328c31c5627827e04142f38483001e44c61639255226200fa93dc63b2c46589c93d8638ac4f04140a0945c8a7314e423e877cac471b642428d8721b62da2651c47d19454a5e27f94aca4f711f4703877d2912206c2f3453985724a5c01842d981ce505c8db8b9b24f62ae45658b072b8e29dc1f18b950a7a216c2a182d90a7149ee11d800f0db60b147e695a90f3e49eaa82c1df2b51437602794550c76005c3aa871d2a0a3fbc01891b717364cfc082881b0a4e20940078243043a43743bc55058c7608ec14f8b5b2a0a2e6c007940d8db60704162940cac1f1b6c86d803eaa0b08ec5ad85e92a0a2ab2a90c81b0ba6540224dc015093610eaa82c8431b9e099c8d281c1001d)) (q (ReplayFast.packedGroup 6 0x2194a93898508fa2a6c81f930107c633bc538901585a6334a4ecc8251406300c438879f1fbe1d8c2ef847d123a2a74475c8251406300c43a8c9d0d82281442b87eb15063c5c475899b202a276454d5015956e29d45d683e30fbd3f7e8db8b9b1e233b9c00741b9954a20945018c03140a30442f481b910d623564278a85172a2a1a435c61316ea093c2f4876310ae1fac43a8c9d15362a0c78b8aa3153a0326475899b0191062e0c58aaa8fbf27044c290150ddd062e0bd818b002d07065ba861d0381062e31d818b0987013c29086191a0e177c43291b710be426c23e87f30fbe55c41c1945883171c743aa804f0316130c507942289871c744128a0b17522814608876310ae1d543f586c1141e2534261880f10d62a8c9a38ac507c633bc79987bba98e2352261c6c1141e1c744128a050eaa1eec261881b0a12217c43289850fe637f43bc847d04be24740188385175a191c6cbca89055629c25d6ca8d055629d24a6cab30c8e2ada261c8250d82280c6018a0b175218ec3b188570fd6177c2618a9b08fa21cc37a91dd268e247454e827714e22b646778fbd037a23ac4cd894c8f77283c3aa871d16ea1eec40d85d31bfa45cc3be47bb8bd21eec54d864715920f8c8e241b996ea54840dc418b8c76149c0c586191a0e177c2a7909b08fa163c48e906683172a9431d8825140a3044293876310ae1fac36081b90316203c4278a85150e0f8c6778b95298e278625088d584ae3e9a0c5c6c1104a282c5d48a031806156c2dd8a0f1536130c43986f523ba056413b8a9d097e0edc1f18cef0316095c59f8ffb1eb236fa261ca9b0d821d8c42b87eb09861ee4551864d153a33bc12b88d511762cfc7ac88ef13c203224ecc6c119de095c4a6cf5901911eee4128a9b0c761b040dc8a0b1752280c60185e90f7621cc37a91dd02b209dc25f8a9d07c633bc6df818b21451eee5ba829f0bd21b043b185bb10de130c3dc87bb0c9a2dd412785e910ae1fac46a88bb167e23bc4f08a9d01931b044128a0b140a28344dd897118220f8c6778dbf0a861e742888ffb004a13848f081b50876032403e47bb904a28144a58a8d15920edc1f18cef02a636fc0d78817068e0d341b4927e838340fc0df41b9ac4658641c1829f038105ee0dc9435037205ec38e8845129a51ac38e88450f752536a4e8d968f77339443887af154d12e616091f483732aac38e8ce5129a12e4a2d817b1d4606e400b871d104a28344dd8a05142e21d41ca8763154a2ab410689d90f76148415b909b1d8a56524eccaad175a2a8a4a6c4b928b605ec0dc80170e3a20945528aad17e621c43cf8763041a25343ddcc9d14d61eec541494d8c1e14842a7909b012200c412a829f272512e638e8ce513b212e40dc817b002e1d5438e8f11160e1b044128a0b14062ea465c820d1fbe40cc4079427129a4c6c007821d0216246a4a6c9d91e2205ec38e8825140632e400b8755037212e458386c1041a282c5d48fdf2066203ca138a0d13760e5443b879f129a3b9c00788a1021a2e6c8b69195189252e423e8e2589fe38924a6cafd0eaa17a49738695053e2532819c52110e221d43cf83951dce003c08682c713064c6c81683611d964b9ca42816b250e0e4a7efc5211ac13c464ec8ea3037205ec00b871d104a281445f820d1fbe2a94421887110ea09ec64e879b10862a8c78888db02aa394454f4fdf908621d41ca931b10e21e7c50b90cd1dce14d41ca800f057e46b42ba91b6897306e400b82b9282e12e4973847d1c0e465475dcec5001d27660dc817b002e1c746728aad0c1e083438e85350b1220945028a0b17522a9450b884310ea1b043cc879b0e3a0e54421860f0a4257245f9868d0a6616ec15f802306d2216c30481170062358481695cf2b2112e6a0b8031041a50620dcc1b91555126e0f1803e83731d8c0bd80170eaa1fac38e81b9093612e23ddc2ab06de28145018a1718e2252c3cc8c031b4a1e6c43a8f171ede24bc094811f05c206d4adc44b995722b2c5838a77108620945028a0b1406285c4b88c030f36470c438887504f61e6446789e30f76130425c929a89371d8c3aa81f30fd61c743608ebb15822b4c53f83e319de06f40da849b09421e744ec89df1f764e1a75dc7550e3a20945028a0315362a743cc8a171822210c36083e319de095c53591c3036a233c7dd88e311570b4c2a041b9955a2a940dc945b059205ec38e86c11d4603d47ef8825140a280c50688bf142e1e6460189bb10ea3aec5648a870f3622aa75dc8750f32285c3cd960d1d762a327efcea30372516c0bd871d17e63f7c018811719ca1b0407a88750f321e6c7b78a829fbf3394127945b0d8203d443a8a83153a20945028a170f323aee7b7860706e65802751c0170eaa2a6a5f9c4fb1d4506e63b180170eaa1fac38e8bf3160e2b0456986c107c633bc4128257140a30440dc880f172a531c2508fa683731c7400b875517e62b045698825141a26ec5018c03160e1b0467782570ec605ec3f580f510e206e43dc8afd1f721e744ec89df11b6235c0a6914a97e705ec5f98a9c83731c744128a031806083443a945503712fce38e8843059220945028a03141a22fc50b8799180626ec1068875072a4224b06945515452d9e48d800e929b136ca56417b82f62aaa48bd1dd0ee709dc439460187c6270460892488b6b) (ReplayFast.packedGroup 6 0x4294a4c5163904e0c6c51a4fffa99a3ffc5674e89802e116c8ae81c11a721d64217871d0bd218649648e89251543363c08a429fff2914585831b1a2a212c5058dd917523ffa744caa91a7e28146388a0b14062ea4601899f146a2a7418d80791a2244ac4078ffb09c62594744445b954a005c3ac8d3903824574027845b22c64334a075163a81e2564432836916e628d45358a830556477a22dd15d038234e438e845b104a281430c85e9146a458c53551df93fe2a728b1ca9d1822346454f4be38476469222dcd390c26005c3ac871d114a458c5548be308b611244128a0b14062ea46018c8b03a2477c31d95ef1505477e69c8613002e22943ac804f0a4e00dc5ba875b10c247849c594ef05f640d40074be3802e070469c86190eb2013c293803722ba187c04d8b7517c619cc2e885cf27c2092c40e914ba3be003a5f1c0170eb22f8c226944697c7005c3ad8759009e149c01b871d1a72184c4528aa92492452c5ba861d10c2098c10f831517c6209a924c52703be5294a774f77909e3cec7bb4be38a4e282c5d4899f17c60fec28184c90afd3cee4278f3aa3fb1e0454851f78b4a153a8aec0172a6a457455551f596e6187442f51878a4247da8aec017230e22948ae885f1a7147861328263043d461e00b87590b5647848c3915d0eb6006c0e08d390e3a013c8668b73154a47d41c5817f027a0c9407751f5904a098c1328a0b1752322c0e88325043d478600b8aa8a38b11f45b94be38e3a1b043d2820d17c5461e69c886522bb34e400b87590eb61c745ba914b22ba098c192801b043e2aa455281d11392322a8aec0172a6234e28a5c0171a72184c452950c838334e400b875b229622940e0885ea297005ca9a80170eb234e4309804f10ca184c81f90cd89ee584a819c527056e3e6c9038f890ce619dc5be5007a556217a7dcc06b26f13ba631d8f9a9d471f8425c800e935700a44d5860a9cef14b429793329ac3090c0d64d5d8db606b269cc0172b0d34b69bb8b02999304dc09c82f097af0aac1b78bd705ba06d412880492b7256fca6f4c35809201fa259c80909661dea507c5a5230d27867dd93dd1151277e1fd8c8c8a7307240d0819d0a71005e00b8aae91d70b141b2486d84fa20223efc28706c11eee15588e28c03261c68c43ff8bc254dc1ff45db8bbe35742f144e184660d7a1ffd06721350d4e0dc8a04868b1f1478341b9938231c461a898483173324502417b9aea457200bcaab0316005c31d871d154a20945018c0313b22a9a00bc0171549032615581b50c0234b44c2401783160324a40871d002e38640f98ea302f616ec41287af1406300c1ff89d882f7062c55340c9954a05ec38e80170eaa062c0648b9b03720d141a985211a0e177c42f810b0fe61ffc432838316e60d5c1a8934908ea003c774803e86a7401c70c88570fd62b346778825140a28344dd8257193229e49848af71f721e7430089df0bfe235a1a2c71d200e2aea0dcc17b0e3a005c3aa818b01922e6c70c81f30b7606e42908d070bbe4c240828dd70a9e426c64c8093104a163c5058a03129a518c5d4886d10de4d1c1ff8adc83731d540f987eb0e3a16ec0dc9309104a0d1442584e0868b215c57b8acd19de095c2ed85ff0bf63e9a0dccabb141e20945058a0317521e2460181b8819338640f985bb0bd218745ba86130c32093c41287df2902280c6018a0510ae07cc3f585bb06a60d144ec8875193a2aec57b8acd1522032478b435398222ae45808acb0f0e0f8c67786010a8606bc53b806b29a90d165018c0314162ea40dc87bb14162ea44b88a0507c633bc6df84e1102e252c57b8a9106a6192c32682c906891f7e4128e19141a26ec5018c03140a304447585db13b22aec57b8acd1f720f8c67786010a8606bc3ef8a7893b3212c73b48eb98222ae45808acb0f0e0f8c67786010a8606bc53b87df80d613122edca031806282c5d48a05182206e42ed884b172a2b322edca0b1752280c60181b90bb61eee2708acc8bb7282c502897118220f8c67785431b7e06bc035881721860d4c270c7af07fd0d4e60883e30a862bdc53c860100f21f7c27088cb28f906e655d8ab7156243dc6a18d390c8e192c326878704ee22ec46d88cf12d2102c74483dd298d062e555818b02f6005c1a981b889872dd42e785d109850d4e552871d0eaa1eec02786c106a61484432885f21361ff43f9813d104a282c5018ba918063584b0980310706097c3bc881d0bb623564278a828bb721d41ca959486a71b043b188570eaa1fac38e83530bb6203c4278a85150e0f8c67794c713c236fa2edc75506a61c743dd804f0bb6235454e891d0ec623aa2edc7550e3a1eec62843538e3a1eec4128a031806276443b83950bb60d4c3f9885e86a70d4c7778ea1005a11f481993ea93b31e7c4ec802d005e11f49f58bc3206746547efc6d9001d27661a98eef299605b4242891b02da003c1cf94b891ab11f425787fd10bd0d4e40e877906a62192435cb7310cd1eee2f48b750c32173c2e88825140a280c6088c03098623544358aa489870e0c11d9501103a0d920dcc18b02f6005c552871d0eaa130c0dc876310ae1fac3608a0f104a28344dd89d9101e213c5518fdf150a2a1c1f18cef1f721eea7efc85f0fe63f7a4ecc825140632e46018a050d8206e4438879f13b2206c28485270eee)))) (q (q (q (ReplayFast.packedGroup 6 0x2a94afd880f1a25026636c8485013121ae00b886b0756246a435c01710fe0484447889710d60ea47bb49a197a22b4a435c7c101ce3824a67800f255e4ab4297847d0bae1de4018881d027e3d0a090c0170f820484447886b1112130c6a3486b911e21aa090c071002e1f04090888510d70e944d041218f82225c090886b14563ffc08289e5211128ae3e08eb5194a27961208b8721a921ae44b83a5074e21fc48d962310d65214007486b9d6a003c29782c710421a4640d810d1bfe469229dc071002e28ac29d8b751a8d14ee00b87c10a764a0c44188850cf6389a29dc71d002e01c43af853b10d628ac0278fe300624a5c3e087eb112e1ffc348800f123619ec481c3ab21a91a4608b8869008214bc0818b4b0bca178433d867510fe00fc348877520c11a46787942b140a2a7c1348a0b175231c44e087630b761de414886bf03a24294aeb8aa50dee1be426087bd080e2794481892f115a0ac45eb8ad314ca53643484bd7abae252c6388849130a4bc43cd8bd714dd4296a158a05142e2ab47d5d5fb1f3f2124541486b80e214ec51580170f8238244358fab026a04fc7cf88849c131b6c3bc8777035238227d5c01700e214ec51592970f8221ac09a813f1f3e436486a867b0b9e00fc6fe877b050a207497d4f9fa52e003c29787c1255a1de440e8f4380d205a41d4951490d701c4515853b252e005c3e08f9f0062207423e92af0ef63d2c97d453b80e228ac3af804f002e3d0c447853b16ea21aa7a1c0711456005c3e08fab1ffe04146d180171e8619ec33c87c110fe456c844c779103a0d9a7d5c0170f823fbc75a8da3002e1f04844802d08fa328c7cf877b103620747d59474a113005c7a1887f0b9e008c40e8dfc9e87005c1d190d49457005c3e082551e86223c9418883110a19ec51585cf1a8d3d0e00b82550f823f340e5838d1e864a0c44188850cf6548c01f4f43802e3d0c0738255071a1f047e681cb268a08d45c38f77a36e435400794c31d61095600b81218f8208ec3bc877b074637cc86a407180e2013c090825509c700aca0c4255809e148400b8255005e11f430b8fff09c5095601881c70f823f340df825f16b64952090c0710ebe180c12a81210061095600b80710ebe013c30187c11eee095484488832506429212ac6030a421f042ab8b4b2a760954abb867b090a4372844c7fd002e1f047e6804f21124364ab650a58cf656ca844c75f0a42005c43f90d1299e003c0448555057a4eb41d484492a513dde1d1908893430e9c8ae48c38cea220a2b0d1870061085e29689a080e3085c00b871d22c601c4015929711861d544128a0319723ddc2b080090576070c18f8e3c8ac3003c04285609eef00ac94b808b0ac20aec9714561a04e003c5bb82bd0bc201a431d8675013a2a7c7e5856b0ac22b2a461c0170f8249fc3bc8d8722c601c40159297009e3ddc46190a5123619ec8ef50a5803a1d7c01592ad2149230e038802b002e1f0493f877923f2230a93fd16300e200ac94b8217009e3ddc00b87c110361b6c5a5927f0eaa003c08185e10bca19ec3ba803f053a12cc43f9370a4ff005c3af9287003a49fa943c02b0392230e0458a0080e3458c10b804f002e01c4018847d2c261ff49584071802e01c410b87c11f9a4a1c40d86d925fe2d2c46190d50cf64dc401f52878f823f3494352ff8ebe007400b87c11f9a3ddc10b804f10361b645a5927fa14a230e4618e26a14b005c86a88851ce23b743fe90a4918719eca614071a2c6085c00b88c324fe01c47cf80310722206c40e847d2aee525a038c7c11f9a071c97f8d870ef21ddcace825f00e14bfe19586d9218e4f6293fc0170f82013c10b875f1fc600c47e6927f250f361c3bc87772b3a097c12e8071890a003c2978071007e19ec2f0527f903a1b640078081064227a2924c5fd1545458e00b916306fe04145d25163842e005c7ff823b06fa094a7ffc04f0f8200c423e961329961ff44424217802e085c461c88f200d085e7bb80e7002e230c3af8fff252e458c0a092490576085a924c141001e0af410b516381ce1f047cf86390db611f4957877b26e209127ffc2b91ffe050410b4fff81ce1f047cf863910361b6c23e877b04823ffc1d38fab22bb4a0c01f4e41815a003a461cf7701ce005c3e087551c82230c8ae91631b0e1ddc2e791dfa51243528aec0e7002e18e48ae918788fa4ac2461c75501ce005c29c88c322ba04d40a08ba4a2bb1ff43aa801d01ce013c00b87c11f3e18e440d86db0db211f43bd8fab21aa39c476e90a58b66117a720c7551eee005c85280e722ba04fc0a083211c81458e40e86db039253728aec0e7252e3e7c1c8881d0db6072417a90c78102003a852c0171eee1d540738539214a230e15c94dd01ce1f0431c84f91c72230a852c7551eee039c29c82b9002e1f04a6e8f9f0c72206c36d847d0ef609047d58fffa1b24b6c86a4fab90fe4bfc2f34f77802e3d0e44b87c11d1319944414d39811a461a59dc791119e44ac16f8fbb0dda15024ffcf431f9525663d487ed16762cfa2dac7910b69005e00b8aae89c755dc84d445b8a163dda00bc017155507068338552802f45740e08d39002e1d6438e804f08b63a24964940f12b24a2c432836922c63ffc5028a0b140630446388ba91806267c6458a350636431c7d58a9d13fe328440883dd09c6) (ReplayFast.packedGroup 6 0x220a825c92b013a412a804d43510360adca768bdb201205a46e2d23b0759191657e8ae30a161b0458a8ac107c6101427392331b8a304c322864912da25ac4e08bd517a24d1c12b905a9a5306bc6944f7790d24c5c732878f2c122af4a0f8b8e99d750d41918ccd19d521665528d072a5633045578aad2a56341c66088591eee14843a99455a8aa2a0aa4ec58d2725521e2909434a8ab50d44f748599a0e1d44a95945527ba3304a2d948715061d4454d8a9d153e1b0444f87630ea61c74202850b202e52b4a4e885914a152b62d68cd0a90f54ac68394550ea24f7444f8753220b31dc19194350b5a33ae297852d290e480a42cc50b07c61c74882896d12d630445ea8cb90f3235a49a3962b1a26181c42c886f19d552765188a2f055606ec4719499937e2f42649c3e305e20bbc03581af1925521e8a494758336003aa2acd070ea2515454d946b154532f62028cbca8d72a7454f85fd2831515e5448a87150a2a34aeb9418819b033452b54559a0e54ac6608753287e51064f78a82a87f149ca1a53938a4e4e4c2c0543586461a1415b8ce1104245f436c949aa833191c5c7540f809e153aa06c3e3287d3dde290860f128e167cade8f770aa5501e04e892b14fd412e825856903a2265418582a913094f762c9852718de4e4e2bf91cf25814a3e9478a80a70f2aec3d78ac2a6f32b343d78ad4a6ef550458053579106221c92a9230a50f57c494392c18bbe4b042f3424983be56a41248860a6932dd42e993e0a68b46dcacd85e09a0f341c5555333953a29ac6c08a34a59f134424451ad8c3204828c3c3a91115456e1d5888a88ff00ec005847f021e179a683c0712a6a01c4683875a9cef099409980309c13184c6264d07802e341c3ec87d722b638248d6900710fa149c18f91871ced46b600b915b1a0e38248d6852f0a5a207c40d87d90fae217c432887d1c8e00fc007959728ad46b6297852d16ea174c9f0800e9c13341c70491b70bbe1dbca7250e1aaea14d2704c0171a0e1f643eb8e091c76221a704cd07254e456c38e882514162ea400b887d009e187c3cf8e0910422a944d286f507f6085a704c81d0ede521c8d64d3b817600fa683c01722b6341c4458d3b10360ea41d588650ef2477c992825f048934ee40d85d30eed341e00b915b1a0e401c97f888b16964a22683c01722b601c43ac8d3b140a3824683888b259e2a0c5528a9d14d62a7c36082ab21c1382600b915b1a0e01c43ac871d1106382497f95110bbd4bfe5ba92e390ba06fa704c88b07560ea4a64888b07560ea42f48e09299e00fc4078483001e179c02f8059153a29ac6888a3500360c949ab52cfa88200dca7780b9060a003c36d8e6e9a0f148430c8d068fc713443f152c589aa13441e9800ea56300ec01c87e2a50f1ab4637527f82fe1ad292ac4d52589095612a8886a493221c8fcc28f1c75477e3eb8eaea33f1f5c9f84255851e149c12a8bc7258a00fa8add15b1559461e01f80af056e46b28b1c77904be0e428adc07111e943760af816901d9341e2ef847d1a0e46dcab89060a14b11f4ab85061a98a04827ffc88f16c13f8e1d490d49f3f0e9c00789838a5e260a7bbc15b28b13d0e09983909d13129c2f34e279092537a6ffc2b7259d2f5e683909b02ca51625abc2c712052bee8cf8a1a94570a1c3bd85cf10bd27b64478a2a80e301c455549e787560ea48ae49e58b6e155249ac8530f7524961d1934e9207174449a48c3a13627a417981c525cd1126a5b8b0e80e3005c03884490cf219ec435c03f0752446228ec853154d112600b84490a3915865658ac5268e2ac2259c52709651476941888321aa1f3c71d44b38cea230c94190d50f9e00fc12ac67502d2059412a85e68893005c447807180e254aa12ad4ef1f61048629085e128b2155a038c12108922d8412a801700e20484224851d13ca19ec332867909661f04027886b0eaa00fc48d81cb071a0264290800f12062f5c2b04903871a1f04a91888490d71d7c27f8809053a00fa28ec01714561126090804f00e2005c3e0888f0ffa09541c684490ebe147433c867b10fe246c4f280992c2600fc007886b0062021c84d486b8ffe2d5c11a8afa8a3b09543fe81210a42013c00b87c10a3a46dc2f0961310d5147638e82550892005c3af81f3111e1ff409087c125ce3f346ff8903104a282c5d48a030a661d8c3f588690b7600fc25889f31b0e0fec1e6800f0d7e10a4020855b154a1bd437c82790f7a27b44f3892503b200140c8851d11c63e7c5564dff802e36b61d48dac8893005c447807104aa0e3444b8121009e1d5422486790cf6246c0e589e5013200fc3018521001e2d5c0188bd78206021c2a881430b4a06125abc2352689279633d86792b691126090860304aa148402780170f8211248db85e110d755c4a2c909a8893005c86a812125ce005c447807104aa0e343aa87c11f9a072c9a282350ffa533c0078e3b0a42013c4f984830892179c02c85548a770e8c6d642558242148400b825525ce4cfc5ab8099169619ec86e44b3805a00bc2b04121802e1f0443581210a761d544f28a2b0cf219ec01f829d101212cc27f8235230d28ae3e0888293cb005c3e08e8910d7048429d875500e2005c38e888f112e20945028a03142e32e454d886b21aa18ec33a8a9f145627949248a9c94572c1c9808ad293cb)) (q (ReplayFast.packedGroup 6 0x51026e1c80b1d5a13fa12ac1c9111a416c0e4888d110e38441d58bc7032620e499d8f57106e4d4c12a8e09246216c426584611702187c6e15353839238444468887051e4a0c71d52cf926a24f212ac88326ae221c91c87d904a9275e4eb8a9c9dc3220c44392830f9e095250eca1d0e5e1ca45304a1d957a1cac52949d7954a2a8c5578ee10bfa57fc50e8a15143e275c60189bb1fa6557c553864d0d921ebc5358a83180637d449a83970a1e2cfc965c9771ff608b423852819aae0da4b004d338a2e34ca936c89f1a0d45262d69148a3fb16b466c51e18d7257842f1514986622102891d5c1226e1df281bc5af065e20f271ec14302be06120e4caad039223d2683c3231071086e56d8a7714ba29047d88ab88393072444f81930436164c41b421b839238f454e819306460c9c1948d07288629a45278a331e86086a683c1c9113e064c41b8e3d039216a41918329153a0c546838a6a84372a142d4889f09fa1aec359813b030200ec10d880a9f63142c7a1c317224538f60e48193113e20e2683c2ab29d22a7c51a9037153507260e48aac8c8b2c1c58a871f0b3616bc3224c938b2e4cec23341c991ea0724449928324922eea12ac5270b2e00fc0b281691f62179a0e4cc9315462ab412a81c903262a7441e85fd0b2e166c6834255954a095455648599e76289a12ac1c9153a17f436082551505072655281c91c7a216273bc09505e20bcc98e8e769c7b064c41e859b0a4e38f242ccaad0392064c41e8859182638f615b85e1104202549ec82f119c2071c7a14c13856e14bc296914928ea38f242cc5af10b22aba04ac059026202520e4caa503922a8a124c59b23f507260c982490392166c2cb85e91826341e8f08a6a982707242cd85971a0e20cc07392cb1825355e1548817174f2e9c1784c13856e0bc409f809500164e2c05c87e1084e2f6c145803b0759072668381c903260926649883c8393064c4198249150616c42f48a9d03921b0412acaaf28b629ac1558d571559072607392cb056e0bc4177813f012a18e4004800b00ae12b425581c917b624ac103828b08c20eb401d842c849316bc12a85af0bd22a7460982a9102e0aac1248a711502506453642498b5e039c96585e905e20bbc03580d7027e020429f8bdb0c72261c0cd84ad1972003c12494310a5a532a8f0ca9d155a3b1cafd8a1b1c0a37a654d8de91469355eafd8a1b11ce34f62858a9e98272a746098a9d10b22b8ca128b8f1581341e0c9883919270c8c193944098272c7479e8ac31d8e271636083e319252166a358a9a84ab515c54c4249a84a509a0c9cd0710b2064c2908b610c3220bca0741938326092412a42a7880a139c60942499a0e2164446885f1a0e2164446888707561d4c708828f0c3a2dd48f09231255613446ab85e71036207c1248b7684ab064c42c8d071c22223469e875d110e0eac7218bc7003a49b491884d109962e0430e92ab1aae179c296953304aa20d422f425583262164683888d1a7a38449368aa923fa216468381931c221e7c44689c51a7a1d74721926d110e2aa491884d1170218749558e1904aa1c745528e6b1aae179c8a481d10a1217a437b89cb18220a9c94052ab9b122c42153c2ab0a7e261403c82a6a4db3c5444351e1851e2d8a6e1ccfb0a5a11fa69ec8591a0e064c4468887198f2ebc9444b11801614bc96785e6938b2164683819312d722349558b808d3302e48be443395262c5c5818acf109e1b044e241939a0e21648568d0724da0c9c3ab8193162221642198c79272620bc42f85e916ea2abc5528a9d003e2a6c1f1886123c2074464589cb1822150c5358079146910ce683926d0eae0c9c0c98b11154a1c7436088b515322a045728ac31e7a2b5457f82ab080a0f8c2738dc3182610cc34c896b0bd2520404e8bd5236e34f44d28cc6a4db2c446838859215a5102831c9ef151d064e68381930ea62aa24e2cadf283e4ad49a94193954a2c446838193138a1d44a8649c59a0e31e458888590e3a1d749ee889910be17a44e24c93915e14f24e2c6c113de49b45438a4f150a49645468a3307c61a4c40b89c48327341c0c987511551064e42c8d070eba22640c98d0710b21d7444c8b1110be17a46494e2d95022b0c5338f3d1c59324e7f489ef15122a1c542941915192c465528d072a521d5c42c95210e3a55ac8318c93215a38643c08b109927418ca94956b10b2341c80392ff065a1d5c38e95710d82401c44d82b715ca2b0c79e8ad515fe0f8c20284e70d32324c04e903f071224ac23e9530aae3401c44d88b4aadb584c48e48b58f4a2a6c54f8aa3116a4d1a831d5292ad6341c196875720c555ae683875710b24e4c4179006a0c71b0468388592a422b3c5498b17109e2af415b871d28922b7c95a8c93209640fc1c4861d2a6211f45e5889b20c554c6a2885daaa5354a4a1b9530a467226c9195541959a2b748018af6aa63341c42c9521155154a6683885920134024a90c899200d23864708cb290b32164ac35511a36e149c2ef8821239e1b6c9c5800eaa1b576c58b55058bce1ddc032810f29bf00ecad254d9963652fc18954cb842e11fc21554c9856e208423f83d125124b04495505ba0b6221aa62c5210c1e167c2a74ce3aa76022467192e6a0c72b7ca24941f20c552e6a4d89e8a96f098413182f4a46716a463b505b9e2a) (ReplayFast.packedGroup 6 0x1214a274b5d91264fd4435d41d110d07e65418a6b03f221ac8568b0690d703243338663007e1e3c3c28b0316ba2c020fcca6b215a0324331866703f22b8c01f93170f0a227c4358adc83f31b040fc4ced9092213c58e41f999da032433186670c7634f47438aad2bde28a44cb8323007e3b4c549828b03f22f6a743c0c90cca519269ecced0192199431d889f0646341ca5691830e3a1d448829203035e2ab4a5d949926d533b685680c90cce198c01f8e7b1cca2d7644f886b8f8a21ac8824a93a6e20adc1868f1d29722ddc761476795562a943608aa501921d9c5ae8a8914d22a1c5468ced152634f47658a991c8a476c49581d1013a400c4cc8ba9191534f619180c90cf219ec01f83a926e23c748ed8b77051a22144468a97286a3b4a676c32315122a1c54694432a422a5caeb8d3d1d962a647638e451256027480189951822285c940898496bb1d9c54e8a9f19da2d740648ecb1c8a29ac495809d0a1618ec2b38997145257bc5574d71932e400a5aecb5d111a401c5354d57865a3a1a5aec0c90cf619e4676863b1aae2b8c53f803f162a142c19183a91e3a4dc48ed892b16ee29940e8809d0e56159c4cc8ba916ba50d45874d5799da48ac064867b0cf218ec5358aa30646142c42485fd007e0ea4495809d0ace26546088a17130a35c46ab4ced819233b482595212ac9412e7658e4514d624ac0b5803f0992135c556892b23b60adc1918849153e142c9538a9b080a1c8c82552a78ea220f42d791b5033607c4102880699db34f40644a2ba6e250d245ac32527751d9e0618aaa886728ac88c40c3a54e2a9454180c3215a10cc06186650cc6199c31d8a9d153e142c1558aad109224244899301007e2a6c45a876716fd22d644f875109fa33b2435c29d2a85030e95380c3154921661d4845b91261f3c44240c3950621ac54e80c308b51d9e42c95ee88b72abc55487a508b5030e219886b153a22d431d86790cf6030c9678adf15c6223401f92350ecd4b3e28582ab0652561c4468e431eae1c743ae92cf080a37743cf93aea59f142c01f83a9246a078c55d831110a602744c289951f95030e21988b50cf619e454e8aad111a21841b48a9f111a0aac2858a35007e55ac91a8a51154e4b3c061556b864e46042d8883aa3031d5c8c0486b90d62a0a79bcf37171d21ae45a886b05922ab4ab2c9ef2ab322648c1486b886622d433d867910d62ab2aa5c893230522d645a8a829a7b19e433d889320e600fa45aca9d1a7a22d2aa1c753100922d645a8aa2aa6714542038d729d5316ac27e8ea893cf279c443553180f617fc29f552f9e661e4c5af8f592a5301ec29f411b8a1a046a468c7b511a152eea4094baa93f1484a4f51718f2e45c2a1cc8692871511eaa59446a60700249814f47909a3d1aa8bc89b17d9304e2938c128d33002434c54738c3251caa86c68d000d4e8e0b693a2a68f1c8c9a3540f8db2503a9eac32b27a901561578054a75b0b0c9d652a585864a92a55c7d10da6446c64288830cfe52aaa82c89d29d332dc314885ea99f1f4444a94c391061b4c337888502da52ae91d803ea25f1c948974b3b8f262cea930c84d24c1527ea97854ea65721249955171909245c2898c10d226135064348d409eff142c7bf5303a60604528c7c659231d405e20490168d330b0c34c50e18c32438206fc2b901bd51d601c949ea8e7559429a546b8a3e52aa9d1c039274547c639091f083af1b340eb4b4596ee2d12a2dc7252c554df6017937ca8af1534b0b542782da530aa07c81b2a2d4fee29695dc9d7b105c75e4c33909a30ca9eac51f27a935962f58d64a58719d496140558a2201527f8c1ef1fe134e630d8d38a0670c8481953d78fb23c4201bc52d006d173636685cca78b0aacac153538b125622994d4cf236d32b64248cac970b05b45c252ff85764ca297cc52525f1353e36b8d4ea523147c94852b38e4220aa925c55b27ad453e33593c4a0cb1484959505b83de3faa29ac6190a6940de40d93faa013134ca394481807a12022bcc579229d324e5af88cf167e075c45448b5855617f442490651b49176e4678fd111521924aac443381922aaa12ac4b903be0ea49ba41d78f52075c37b41c98c8e2762022c0452b7103260c981c920b64d4c8568433019209548038527056e50d497f951084ab149c2cb8581107a4b048b79247071e119a064ca83154a416c0e49353032642b412a84330bb6509c55489ef153a0c9c54d8aa3116a03241ca8ea28193032453548b58a4e1b648db84851cde187ca8240c98f4a1b043c887930e3e213c4398a29144e270c0648bd08bb7149c85685970b0220f49609247071e324a219d05b03924d4c12a9427206e064c21990072012503c8db886507ea40fc1c4956d08fa176c01d8504886710cc552924b116910ce2198a7aa06f064ca2b90372013515c0e49353200e095419182b71826402497f85e10bbe025423e903f05e1515ea13905b154a2aa454187a50d822a74535845b95462a7c323845aa84f095455750f587f643d2a12c02f1239506643281330715503e197885d16ea4bfc15b883d05de0bc40e280d722f94f762cb85812a8615fa9abc71f116910ce54982ab08650a9e56a82a7162d4d4e82d9534854f2b945848aff1e7a0a9c561469394f6291455e869314c1416e12a81c91132548442f86132306))) (q (q (ReplayFast.packedGroup 6 0x3a1c29382bf23aa0c8c99d86911aae05ec20b8413001e4e7c0d5835f1b3e3ad42be85df248a12242518fce8d230afc01a8527206a3b0c9ee800f16fe56ba102c96b006a08143484b599016200c14182a0840b149c15c8b590646480c670839b012a0812348c691041a3a1ca954691841a3a1c01a82bf1d86149c81a86910cee19cc15f803f16fe003a348c035057e3b0c8ea8527206a544475a8691001d42ee5698a492a9e29fc5328ac1102e3d0a224c85b0f0a112285cc72317a140d6162903492d700d4106896b2ab254aa822c46508c612a42814cc3865e330a515ca2b17b540862cb8a1c9ccf307c515cb7d125508361069534943b0c9c733420d945600d42939455006a28ac06486770ce60c9c106849b8aea126c1878311103a0b0416183ad050e0a3c822800e841b0c9c01a8a2b019218ec41e8aaf15522a0c552884f0e3a149c3d286c110e228a44e6820d0dea0fec10b85832af20c14a234741943a2c0c52e874115713e7e12383629eef04fc04d4efd8bce496c2f04ed18bbe136430e85069b3f3bf40d383129aaf118c1e3922e99d72a94a108aa6945728aca9a4ce9857e0e7c9214ca3a97a350a624c865095e2dca5bfc10d0a4e2d6405c839f00d20d8409e809a945700d4515885716fe1b6436d800f26360434624939e98f309940e74b91848653b470387790e3e120c14787e696ff28ac01a852716fe48645c84be38506089a5c8c52716d52dfe42b8d9e96f302cc6744a2b806a28ac5564b59857e31e41948f890ce64e7a515d1d528da20745ac810d145631241b292990d212d762cb8757106d28ae42e8b7308fa46524b5c2bf23aa0c9c76186db001e1f8408680b907423124457cb7d061d14e62cd852718f202cc8ea86732362160a228c8af1a2d02a62418b7880ab474c4ec403590461d9c02a803516ba14e42284035806a02a456e930f006a02a456e80552a424c32054c03500aa208c3b3896b262e208c054876692d725ac76886d917c525aea9086db234d00d602a80352a422dfa06fc8931c4100d601a88230ece015406f845188a24fc2322c3a3097111461c090b881bf00d49f880df10461d9c02a82b907023264004861f16ea0714b0340df806a037c9f8420585da0d9206fc035040a208c3b38055057211446ba838101be0414b03839b22fe0e54a018c990bd2206c191917d19c202740358b91283e354c4c3938d1972300ca668df52a8108164118767040a0152228c8230ece0154322896a81bf0ae406f8365005e00ac1cd845092d70ae41918ded22fa14b4a5c464590461d9c102c38105724084a14403590461d9c02a8035015302a415c86db0486436c3bc87c3007e042c1b28ca322ed02a602a90bb103650d485d8055006a1b6440d88230ece003c054839f145502a605492fd065a1b6415c803f09060814a1493d929361dec1a7892a840b02a401f810d1036120c2f384c925fa1d4c19686d905721914178949b100e08145ed4645815200fc08684830bce132497e87532a2a201c1a7820523b502a61d080b51255020604080a900d100d601a805510461d9c29cc96b26810a9e9eb803e806b208c3b380550a721b6436d8be3114633ac7328035065a355c41d85b10c8a17f41538f77243d2f8e1c08f9f17c6003a29cc8230ece015415c90bb287a208c3b380552176070c0e28538a34f090c00482b9070245fc97f8365020a581ca848538a177208c3b38ed100a9367e29684851b3e514cae094ff24893b4615c8ed0a043071c7cfcb7519313b468348ec3001d383633d8f9e93a71ca485d499d96ee37b24a9c63b1715231681682468e3f0afc18545ff880e53e21bdc4051da1066633d83a7110d028e2978dec80ab29ac54e8e0d28862dfc42b88230ece0cd45528a9f155e2a8c5548f730e3e142c323935714a206ec05189b914524534438887710221e4c02a807b0bfe54c434b89910246231202ac1bb0c8e1b042858ddd080e10245af88d7119e254c1bd8055167e516c0ea82731396274c0cc8c71204222a202ac15502a2400c4cc899d175201548d340a38e3e191c360850b1bba101c2048e05132e27343c987912a5e54c4801945b1d26234c59f80a311614d5e54f8aa51c1a2aa454e8aa328862abc7b9864726ae2dfc4118767293228a49068877289e2a9aaa1c5ff02eb05d434b48c5918a0b82a4cc997293152ee608952ea933400c3d2809d0e3e27348ee81d128cb0afc6ac544f8eae0e5415f8327107a3a84777830d061616bc5ba847d2ba602f40f19484a8872dfc41187671ae32234a364b7f9c1a208c3b3833528862ab401a8b7f1ae23992a21ce0d10461d9c9a093f0a50300fc1d392cea15f4a04163810d215d4f5e01c867b254e3e7a8fdc5af0eae47ea9a0d02b17664b3c01f87d904824a040869088a59f00e433d810b1306087400792a7890a2da2940c7d904824f5c36c9045890a1dfa815c67921b2120c3eb8bc316ee4d026b8d21f0f1e35c498b4e0d90461d9c7068e87913251b2706caad153e3a1c5578a9d0fd6208c3b3833515462a946b8c5fd108638348228c87205605546b889b8a47b0b1c753902d247e01a2915c2bf061a48f41894e0d8a16210c80b9045190e383413d8956a3770c34189832703e1412e438879f1dcd3b0e36c91ba867316bc19c4e8790461d9c5aed3f511264a0c96d8b5c9a7b) (ReplayFast.packedGroup 6 0x3f5a5dbc03517363f5a282c0c90a091a4e3498af897231e8c56645dd9ffa2bfa282cc0f006a2e6c5f985050e962e4440f852d001e07ac3f28d71206e0d7c1c1917f039d07ae38a81eb03464c1c01f4505806a2fcc5cd8505176e207c296842507ea003c62a87e51d1a17746244c558e362cac0d19306981f2f3401a444b907a112c1134b919042177c2f08b9116dd2fce5db881f1dde11f44328f530bc52ede4108bb710c92f361938eb697230f240858ae18e2e48a438949c389a2133438947f78e2a135438b40c98fee2dd2061c32f179900d601a80c30cca03241d1908e8baf034c01f45d1a70e2ae229cc89f0ea64522069c32719d1030e01a80c30cc2032406986610a4e49a496991cf0bce227c2c991d50a7246c4af484f50d75034e01a80c30cc2032425993f10a4e3bb2061c0351046034c061417ba0662922069c03502f616a4069889f18d90fc60af86ba81a7465c2eb803502f648cc2e880d3273e4fc415c94351d862b82069c03502f616a4191883d05720c2c18683f122ee0df430884f723ae46d417980ab01a641f4331955b07d211e4a33486389664fc22ebc5d7006a05ec1d0839f1386218c01f866327e20e841cf803f057e3b0c7768ae1890614bc76649c382f600d42d48a1d0bae0e7c1d094ad0652226c01f866327e23bb440d8b9116ed175e01a817b0bae270c43193f1007200f415f82411d860d9c0868ee1206a003a431c5a91136184c431838516e613dc80f49c3857e52b4194889b061a3c74055800f1d864fc22ebc5a9143a0afc2eb84b30ba200fc33184f1130602f49158313020a57a40f88e8107261ad40d387f7998a37b22ebc5a9143a0afca56832911360c2c0f881a729da4fc22e8c667181d07e61638c9682f700d441180c303f200d444f91970bae05ea1f8c2b918c60d7c082810d0736581a0bdc3f103f200d444f817b05120a3c14689c282f70fc41cf817a8ac3227c402417b8ac20fc401e842b03f200d444f8ae109b61a8c41b871d0fee386431d83f1007200f48cb81f9006a227c15f94ad1076174418a817b1d820c4c0e88bf316122b945618a672092292a5f9d1252842086c5654ae18ac20fc401e842b03f200d444f88030fee00e401e889f057e52b42e8817b1d8256dc18947f784822fcc5709089021a1fda4e1c2bf295a0c4c3f4d11706cd15861f8839f0fd21c741f8803d085607e401a930913063154a3487f703f200d4984884513060fc401c803d232e227c15f94ad1f6202f49fd83131bda0a140f486dd07a20d7c2ef83690bd24dac42d8a1b139a270c56593790ac1270e4e1940c98ab00e444f8e6724fa3fba3f4c3f103f21fa401a49d780620a6c40247f79dce085c00747e980724c2444f82bf295a0e7c4c180bd06261f0e13f880487e3465c0fc8035113e0fc42ebc2b9006a52b488283231826480c6f681a113ad0fc601a81f92612465caa991e907e21fdc3fa879f0fd20e5438e889f057e52b46078fb1007e13443e191e11c3217a430886151fde4aac0c080bd0d7620d4187917d0336068c133836923a638b456a43f1806a07e48cb955323d200d4984889f057e52b4607803f09ea202415082630056096c0c0836520fa175c2ea83f11bda0f3421447e9806a07e498491972aa647a444f898318aa1fd43f48e671fde331415f94ad1bda02f418981a703e1315601a81f9232e554c62a4e679cce16b43594c55806a4c2444f82bf181e469c62a803ea3d307e401a889f1a0e07e401a9309232e47a47d8889f181e20e418a803f09ea200c3e1878522493ec65718ad3158229fc5328fb1149147a60fc8035113e52b28e9c84323d1469e150825b04c60d7a3f4c03b1aea1fa28cbc1f9006a455e44f9182a1733fbc9e54e8d9ae2465c2f04e678d7257a40c085e102723a326b8cb9b047a08cc9e5800e8ba315e49fd41f9806a208c2e880c3818607e22e8c0351cce198c6b885d11fde0afc9cf902ca16316b4840875d106d35c66b893f1216200d26b8c2bf006a399c3318ec3273e35c46f986db291542c644d91f510c535c601a8e670cc60afc6f690691d8617646b842018402455a819c78f14893f3e7f7933e9ccf00d425993f1057e00d42598ec31dda14bc733939f09063b32733c52f001e399c10e4eed857e3b0c81a800f021a260ca9685e69dc3207caad953d0652445a733c5dd1d9935c69cf8d709aeb34f408589831ae308740074d3d807200ec9534c0f821600e415f83a124560d9c816898306c202bc7f793cb29d6003c69e81a32a3e476c01683928967226ca364035806a081433a8c0f112612cc7708836981f00d41028675019235c46078035040a19d40648d711aea367e01f90af27e135d601d8ba3074e4b3c9584c0fa0564fc25bfc78f1579275e4f488211aea4dba4d0c4852b8125ae0e78eec915f02cc19488af1f11126e14e81e3044d083658386c121710816106849b2a4200d410280c90cee19cc31d832312d6275ca408e1916fe480c0d78a2b0aea20f438e87511342557c76a49a19452270ca1889a115352dfe2cd903293af00d41068205019219cc33b943f12d71d4c60785751ccd126e10285bb093625ac102820d2ab2510224dc035040a032410694410cee19cc3a98327093620f24b5c9d715591f7e3ef83648d231b6424295af0f8a42c2102c035040a165c1068751107a)) (q (ReplayFast.packedGroup 6 0x222c0c98be321b213442f38d8924ad2f8e01f922917c50a6611a829905212c8e2d3832f1646352e027883c9a7b1e3c5564c6788b6223444993f096c7168c633445b88b648d45b1888721b24b6a5b1d235075650cc5b1888299ff375c3bd4cc9842e54ec007445b88b64a0c6644cdd8b4e420222dc45b094738ec96d888688b7337466493311c721f3c22d828119fe20142908809009e13fc2ab84a32aed33fe30b8e2499bb148430794c50cca528a664cb6127e1331629095c321351cae33c8c8286f71cac1bd4c978faa4562636c42515c131560f38327245a395a5f9c89b106d2ec64e183c915c12e469b789e888ff1f543bf40c98bce177c09a847e814700d405180c9007619ec1d3810b03324f6c847888d17220b141b083671a96068c8ed4b9182160e9c33d803900763834353852d057217846a580e71f3d032605180c911264fd48ae4b6b801a00fc21287dd1dd5242e44693f090c70cbc485444b865a112a0f5c6d7058a00fc5d987dd03d5032605180c90cf200d4431888d133b00fc462c3a52641218e05180c90cf2367a351c7dd001e105475c40c9814600d43d180c90d4600fa297ccc90305032601a80c90a5e3f5c064852f006a028c3d1803f014600d43ed8b77001e0fd470892448a5f00d405187a3001214bc0868b9b007e179c3ed848308ea384466247a3874a4a7a351c7db1c222fca2ecc4ab0a0515863ed841f0e2503260518035112a19948478c831761028e01a80c901461b5436b86d30ac2042c0b684b28ac315842ec8e87006a1d1405186d70daa032435186731fae00fc1cf93c88d471a24765800f09a6132426b94850e32039c0f382a1100d158601a85d90e8a028c36a80c90cc2198c2b09553084a1f2c34fc1ef0e31036e40d841b0b2e355c2c1883d01b600722ecc03518da028a2b0c0350192028c351869f0cc61b4c36b86d5103a16a441b883d1136003c01f810d232a1f7c2b2848908ce45bc67d44b38072003c16386a6850733fc01f427f9086366c43840a3819200d40518745047a09fc67f9327007d09fe01a80c901461d1411e8e8716ee370413f87bf252a4fac08282830f463eb2141cb45050600fa13fc0350192028c9d18745047a2d1413f800f007e1a840fc427f8e8a08f4005803f10c61f2c13f8560847b134c26b87128147032401a84b30146267400682c5282639bc2ec823d007205b410e87e503d641d462a423d807e08f41b38b45051e1d2c2128eea90c71a249d38ae08f4705ac0b6923c8d4f23141b342838faa09043bf81f91fb509fe141827f0e291a8e35186a7106d1a8614282890e291a7e34f86a1106d12ce0648035208e37b40f68b76819300d406484b30f461b4c40d8b6b17823f5a3d1c03509661b4c3d144b3819200d4259886316d71d1444f87c921d9269e5b58a7a90c700d406484b3134e218a5b5cacf289229145308f4315792aee5c88ace934f1f4c75744b3819200d42598745113e269c4ce800d19fe00fc0858efd0a4e20dc2d484251a99269e44f87450f7e315c94a8fcf2172149c41b85a9084912ce25987a390c603222eacabd0f462aea259c03501921754259939f134d10f621e86b4934f35d44d345d596ee00d45db8d3d16d5032601a85d51d0e032440d86d70da63f5c0868b9b1782179c073803d08ea325a5e0c10d17822e6a064c0350baa1d1466e80c903da1fda6a5ceb51c3633ee0168eb299bb00d42ea874516ee03243e489c30e26179c20f94888193175406480350e8a0e845a24cc581ce325e31c8247028246922eac5d5006a31b636995349687433452245d5968626742ea803517e74fc424187d317851756064899d006a0b144108b43181e2fcc1a885d510c92fce5f985e2981f13442668d4e97e70b1430e8b7516e608de11b836497833a246a54b4595c22df45e3871496874e7c06443f9851e1f92064c03501921d1474389831686149c7eb8cdd1cfa0fe25a1c0c91d0e260c01a87451fae2d0c01d803d0f921fdc65f8713083e003c16281e10e8a469c7264b439d0e00d43a283f9058a33fc0f5803f0f7e042c816836106ce068c5a1802d0282386a5a1d1db07250fe67438983006a1d14607800f0a5a14141fc83c916d2179c3e581050e2a18e413f84ab100d14162ef85e1021640a457043f99d0e039c01a87450e2e1c4c00787cb245214b4123810b1b823ad41b143f5883e2d0a064c0350192149c1fa83f9130649147eb8b451d5614125a2c0350192149c1fc89831fae49141fa8c0f0a0b4864073800f274e0f4c25386392286504412343f9806a03241fa85270c3a2dcc28284230afe161c2cb8de71fae0fe2282c61d23aa1b4c5f943f58a4e2e6c7eb8dec819300d4064881d0daa1b5c007810d13062e6c8168b748193141401e803b006a0fd43a58419197e132c63680c913062d140068bc119f64b1a5a2cb77248a2d12064c0c918db141401a83f508322e6c7168c9687eb141401a83f51d564fc41fcc035007a00ec30e8b7507f2331441082c5058e2dbc962841f06ba3b421fac5051c5a0fd401a850518da4fc2716c03d007614b41ae85de87eb14141fa8e2d26c613346244e2d8a0a2e6c01a8c9796de003c0f68d4f1caa0c2c26895ec98db2e6c3e991b71e21141628293f1006a303e6ba8bb7a23e00fa4d3c9a71dcd141601a85050da62edc30e8bf39a96) (ReplayFast.packedGroup 6 0x38c0fa888a84671b549334199833207ee7ff952a8333544c5c3867903f61b5421281990fba1a7a0fdc1990cf619e4086852118da2b845d883c12aee42749f84199aa2619e433d803f0cf219ec5b58665021a07040cc86d5009e527c00791a1213506669f887dd021a51cc794852120120f041e495772139043608686d30fa242bc5c38eaf283a4f6a086cb1103f6066429086790cf62dac08692e70b9e08cc01f83a516ae003a119c7c70daa2e145c3823305360a44027870907a5043633d867916d619940fd819907ea00fc6a381c10a42003c163810d232a013c3ef848916da33ea1fac5210daa37b20ccc1fb009e07ec5b487a30a42066430789470bbe2e6c085835d07ea4fc20ccc1992a2607045b487a303f614842f08b9b02161bfe1fa8d230fb600fa1fad51b10421bfc9fe888a83332da43d181c10a421b541fa803f0332042c2b085e096d307ec027867b0cf200fc0e0867b0cf22dac3328521074a4c842b08b69001e04346628de7a342153a5b4c1c10cca0e94990856103f61d8476f86d52b1e0f2462488a68ac3186445341fb8a4207ec6f387a32a6e375c2b08b689bcf07ec33c867b0aca07aca508ae10daa379ca4541fb83f62c421fbc5df17360fda633c29f100d158636a856096231e8c5c583a3057e1f6c9f643f793861b5c1fb41fb8382148433c867b0cca07ec3e38b11007e21fc633909b0a9e16dc15f81ef2bd5389639b873914a5319e97386170536267627f880683f726740fd8534933b070433c867b0cca229c4ce41fb838219942db93f10c3219e433d81eb0cca14842ab80831dbe003c36a8bb1189107060fd81c10e9614844de8c670da61f4483b8b8283f7070429081fb0cea2f2499c84230842389471687d117064f6c030800f1ca6524a716d2c109123bf401692509c4b070433a93390842108c2908e7d1c4a2f040074e25838214845c19035215e0b1c6cf800f170e4a9a636c6790cf631b26f3c6172322013c5704d4b8f8e4fc25f1c1e50e312c4671b803e93070ae4262837d04ba0d92485c3c91d7124164498f5e88b71f1c5dd41fb8382148474081fb0da61f447db8b82849b12146d341fb83f60704290824d1bae116c48286790cf6528448586172a9200fc4198c4492174644a3d8b86920b375c6f395370daa03249448821110e0be4418871688b7375c29081c11d0237b436a91910c2e522a126c323064e0ca40e0845b049a20cc3958c4525b638940e0424d8a42070474081cb0a6a153c2aa93bf0c2e419c1618057049a19e433d803f07525532126c00b0a423bf4588803d1776093415294b088b70c8c19481c107460afc22d88330e560664716445b8a4214d42a793bf1206260a0fdc5210382116c74081fb1bae352c2a393e70bbe26048d491171c9a528441c8ae110fe3db20fdc5210382116c482801f12162f8c33c867b1c9a20e443f887b007e07bc0fd86bc9c9b19ec33c882f1c5b00fc622c3a926412f8e29081c11d024cb47168839111a224c72682a517c6138c4fa94c9001d2f8e1c68e671889242e0e08521107a15545f1890b0cf219ec7608a2b277d3a0616094129ccf0934a4842a7854e495a726c1e726e938b60e0882f1c4b1cac9e34be38382148441e8ba10aaa242c9df82b72992504c007490b858641a402b8703061d24161d18ded057e1b5c186935f222e1a9a22dc1c10b4e3d547b2890a854f0d74607800e83eb4cb43ed8707275600fa0e0c52108b6223444981c10cea07d49ee903b27e107d60e0867526721634290949d074637b41e695f88383116c449888d112a14840fa85a3266e319c153943517c60ca4418933b0382386c5a585e91a7a241270dd02f208907065f1933b08b620c419481f5266e148463394352076072c2d193bf0382118c0058edc97c7116c44a81f50a424cdc63394352076168c41e8be30cf621fc43d8d9b1c36013c2aa93bf0586015c1864e1b9c360fac22b800f010603ba70dc5210a9e15544fc80831fbd338e88b831297c7064c5c58ded2416069c86741f583ea116c4468aac83eb1484633903b08b6223415381f5064e20cc19181cb071a2f8c33c867b10f6276caa492e70c2e27e440e86d92322003c2aa803f00ae53625f1c45b111a0c8c290903b064e072c44988331c360a9c0e09537236e17a458dc78f120907060e0852108b62234153838d112615549df906720d2179c3b787751116099c1d482a483eb319c70d85212076116c44682a71126389441e81f50cf221fc43d8e0d085650d458d8dd70a8e2cdc2f2800f222e0b0c8be4b1b871a072c10b800f058645f4185805721362c6c97341f588b6224c290888d18ce0a9c70d8e25107a40ec44a825503ea50d4622802f0056141ca65842913e6003c161906922fa4b0405a876f230e00fa0fac45b1126148444682a71c36389441e8255207607d415b8ce31d75095629095370a8e46da0fac45b1126148444682a71c36389400f8255112a3114017802b0a0e532c21489f325122f8c4d281f5001d38963ae8e0d0325386e290845b111a0a9c44985a7065220f43ae81930cf219ec43f887b13b600fcaa481e305324b9a153c3a3215e40d486c82a6988b14846224e0d8cf219ec43f803f03c655426f3c3c12a6d367e29086790fae120c75785e70db252226cdc183026e04ec2a941c18a42523c97381c097c7)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x9540e080d50106008c1ce87ff169a00fc37fc08301aa07042908d23056e40ec76294f3001e1dbc08485e6873b148430c91b72a6e2db2011c2550ffe03540418c2706fa00bc15c8023074e00fc139c7d709062f0c6cf42558ffe020c06a810d13b6279c13993930b1e2c443cf87d7007e34b41488825140a282c50b8c7113e22ea41ce80d5021a020c9c9858f04aa1bfc201c5211a190e76148814514fe2bf45608b15152e292418d8d2109ce56ec4e986c127be1e4437a826b119e100c46d427393b6279c04187ff0a4221a45a68b110f3e00fc0a28b7b052220945028a0b142e252c5c28bb1157a2adc5368a851e7236944aa85e90bc203c465693c504e60e725d8c79f052220945058ba90f1e4d1c56f4ba3a68e2b625c2cba915824d1c5714b7b821a276c4f38d2c96d3177c85285e0969b020c06a810d0a422d2c24180c90c2e10a428389f29623276c4f381c10106348a4f3c08301aa148430c87e320764d124edc0d50106309c49087ff13b61f5c94049db838203540418c271a46248630c8b4c8fff070404180d5215e1f6401c8d230fc7148430c91ad236e54da380c6cb2a651bfe2f495a0810707040418aaa87ef375c1f9877b09520fda35cc1d119191586857803e8107035433c866501061f0408681c100e2158433a867b0c760264552803f15361cb44128a0b14062ea465c891b001e2a7c2028e511a26027440986f907520b0c5bd4561a5ce185c2e784ff0aa31dec12d880687eb246c1fa800e87ef09f440343f58a42379c84d40838382020c555435d8b9e3c1a041c0830cf219ec0e08665114e00fc91a80d481071864041885e82630c84186408381aa21ec43f86650cea18ec08681c10262020c2db89da81070354086863b0cea21fc43d813108fa12146eb909d01060234abd413195362a9454f872d104a280c65c8a0b175210147288d13013a204c37c81d11b4e0c4a06ac3f5021a1484098860f0bbe473c9a980d485231c9c3968abc81ab0fd40988291038203545868b190f062c4c44b89e681ab14841fa81310c1e177c148810d01aa0d7444b855109ea385c5eb888686bb51c4553936928e2488c39683f71049035608683f502620d7406a82b90a42183c2ef856106fa2e2c95f87e28ac30fd409880d529ae251c88b82b9020a042c290860f0bbe00c423a8b8b07464b5a1aec9470216148430785df112e154427d84f509120d741d2941a8aa3225c4a3860f267a1ae42d095e881ab14840e083f50262183c4a385df02160afc5c583a309a2432c914830b2b220c4c19980d50b421542098c13103822aaa282c3a3110d04c6a188d1b02610a9e26d892082630fd408685210bbe17848e782a70262161c0b1937b1716375c09041318a420fd42ef8dd702620fd45eb81c1054e3ffc2908b6d021a04c41fa85e10242426c2a7906701c638649d5888b03a21e7c9bb8d3f0e42314a098c2a70a420fd409885e102164d345c542a78262043429083f50bbe473c2f081c1054e161c0b1803f09a2348c5c58dd7235904c6098852107ea177c01e8e17007243cc0904131838204c4453852107ea177c01e8e17007204841d28886826300f429083f50bbe385c01c85e1213a14d4090813100b20e946b8917f0126038c01c803d171648a490543f583f60fd21fbca0b175257d21fac675054f04340e08b1f1f0e20940ccca0b175252ba086c10d03320a9c3698d870cea4f6c91d8e3a854f04340cc82a70cea0fd4307823287eb4f6c3698521169617845eb8165009e2d12153c7d10da619d43d18eaf174600fa0fad35b0b0d066608681990f8e39c41d5810d07ea06643e38e7107ee185c0fa8521054e00fc27f850525250a9e33a803d08464e2c15345058c2e141436a870109124b0a282ce7116fa186c33a85210e36108477e8df1242d0fde0cc83f5021a1f1c73886750a42177c6eb8bd687eb043433a8b1083d7042477e4199aa264fc408686750a4217840f585df1bae04840b1916d185e10840078fd703ea066473782bb0ffd07ae08681f5033219d429083f50fb62f047eb95130bc2141408581ea87eb19d43d181c10a422e8c691803f0c320fda0fac6750a4254e44a3935302c6108c2108bc51c5a2ecc7384199aa26043433a85210bbe17846eb819903ea1c14aea906083eb19d41fa41998a4219d42f085df03821e8c5cd810b06ba1bfa086c521033204343078665128e2d2c8db93db02ca10945be901c821b0664369810d0a4207d49ed93292a6e15846c38425203a0eac5be4561a7b62f5c119c7d1110607042b041f583321f443698679170e07d45b4823318d92da63e886d316d212142128b6b9cb640725b4c6d308fe37f4143911a83eb19e433d8b6b03321b4c3e88b87038207d4212800b1f5907d6a2f8ae083330664086852103ea183c14885df1bae2f5c4438b57912e4fc20fad479038207d40cc810d0a42177c6eb8b6d0ffe2f5c6a5888a93cb1cc458a47ff8a42177c6eb85e10382378c84e91ad283201ac01d802f09121b541e4882105522ca467c928b10ca0da47c3869f9e1e26ba0fac199021a070429081f50f8e3ffc86a87491106225c3ff804f17ae4b9c7f183ab007e0a9c34f8009071a399a34fcdff011227920fad51303ea0a449f843f597ae222a148c89116c107d69f881c10a4206642ef8dd7021a14d484e8bd70b6e) (ReplayFast.packedGroup 6 0x3ac43eb80c925cd08ce011803707de033c04180d5021a1ffa06ac0cf004600dc1f78083038219e433d803f0fb2043406a40cf887e033c107808303821484119876f1a4508ce0e0843f019e1bfc041414780460fbc041852104664f6c36987d1169651bc0a3443f819e083c00480830a4218649a28eb106871f648c341d9803646120a3cb7d168a3e2c38d40cf810619e433d803f0382033c24e405b8cf219ec01f87d9004614843698b8313f2016c21f8552819f0704555820f20d21afc33c867b007e0ea416181c1010600dc3ec845300462c7c30c92f9215e09a400483eb07aa1d8c2178825140a282c4e08c711752051c787833325f60c340e8809d10ca0da455286f715061bbc0678a6b0376348451740cf904a283447e8f0f140a252c4e086ef14d606ec1558a2f019e29820a3c023006e0704041820f0cf219ec01f87d908a62c7c33a861925f241a435f923507520b0c857826900820fbc1ea8763085e14cc0f981e51c1a078c04e8315053200c4432811706d22a94541882514162ea450688fd140a252c63889c10dde095c53581b5028e47740ec891f16be22b43c885ff15bd051e12b82ab05ba248455480cf84ae1e443d388cf11a624b446d88cd04a200640678fdd028e0d0a490ca4500fe1e447964453804614843698b8300b6065c21fc43f08a61c4a0d2c1a501051476ac9948e841f008c041803707d606962908a08806f020c01181c10a42069428e92e70c2e186411989212a0e00dc00580890aaa162c107827313a61f5c06449d38a0610b40904273811256aa107c521215e09cc89840379242020c0118521041e00dcb0d420f80462484a838083034a1474119861725ce070429089d30326255428189db08ba152410749dba35e36c2107c21708c2048400781c70db60aec11c82f3041e06b24e9c61901062676857899c9243276c04181a50a3a14844e989210edf1f5c01f81090bce1dbc83449db8382069428e86191a45274e28e8521010606944e981c1046618642f489db0f3e279c1fd8217141340ec00749e7963e279c4128b19160a53f43608afa93cf282c5d48c8f1a59276e28e808325ce380caab49d38106069428e89210c322676139928092ab00ec24192569243020c30c87ff83821bfe3ec8d228a3b06940418521236e1474a9d961a8a3b069424b8022834b06942e792e7010656c45c3449d914e48d20d2cb8701061f6433a81a5093a148484d957707ea491c24280230a9e16940e0867b0cf20484ad6805b00ae07961d493c0834b2e1c24e80830fa21b4c01181c10a42153c84d8b832aee016c242800f03ca0694504449d8cf619e42b08082873b04f4432410f80b6003a041c0230106043c1f793f1021b186448e4083a7e2043c08680830a4218642f091ad093a148430c909d2a763f5c1ce410f83823e1c9f886ff021a020c29086190bc2177c70b9419007600ac0878d890dfe148404186190bbe432c011810d28ae065c229843f0bc203c438c958d072a079c7878829290628144a5851d251621941558ef88dff544c37f47e3899a0f2477e46ff8106008c29085e121c24fc224ed2b10dfd125e29091f708050e961d284e0821b4fc408683ff8c323262086d51301064fc40118b9b021a4c6206ac3a9114e2212041d5130cf619e401f802301aa020ca9d83ef123a4fc2041d3f1010619ec011947307fe0fac9f38453087e003c681947e87ff148401180d516c221fc50780830cea3b0484d9577056e0c4c41081e907a2003a1fac3c91db90e766928820858f127424b869483cb1d3c0f286a30dae1c5212ac6c3161d07e620a83d281ab020c01180d525f207e49f3806504a9096e35f882084ab19d488b81c107520c34a3a833283f3002c33c8521213655dc24493f11c8e219206ac0830cf603549f3913b28110356011909b01aa04f4a0441218eb60074230410d805a0fbc06a40838cf619e4041803e81ab14842a7913f2135020e9f883a5004632644328b7307060e141f792150106427400482c703f2526c9e1408380160fac90a90e11769008e0e08aab01060354011810d0f8242aa086c52101aa008c3078083236e251c0868109001e1a1404180230a4203543078b4b0bbe11f42808947021a056c35a85a1236e0ffa086c08300461484307825502420352011c08301aa04340e080230f8201c41fa839d0a4200ec29d92e70c2e3f3427f880704b6098c1308b5b1b1e003a1cec3f500460e7406a87c101061ffc973892101933f34290803d09060324007877b1b4e022489b8dd487eb008c1ce810d038201c406a87c101060fd4738932912aa109c3f1816917f925563e085211696120c97392c3098e15423f1c0d501061f0473887e3007d0fd606a80230f82020c1fa888a8a7746dc5b443f5875614ec06a8023073a14841fa8721104a281450b8921169617a47d5492180460e7408681c100e200fc06a87c101061f8c44547ff8a4204868db953702411f8e2909329050254dc5eb861713390fd629d81c101aa020c011839d021a148455c8a77151e1cdc4128a05142e36942f491b72a6e0fd237fc165111514ee06a8083004627b4556439d81aa020c29d42558106035461390af04e6248494040238106035429087ff04aa008c1ce86850fc61bfc06a80830a421a143f181c1007e229c91c47e38a4218649a287e2873b)) (q (ReplayFast.packedGroup 6 0x113a3b3c071007e0eac0c98e710f3e020437f876713da01c401f8b1f01762ff41fd882514162ea43b78413134a0c4c0e88ff88edf020403881930dfe1d9c738879f13da2c7c01f80bb17fa0fec011882514162ea43b7897102111dbe6478aca8ecf020403887e30dfd0426551810915511bfe0c9808100e200fc05d8bfd07f61bfc73887670f3e3864552872118011d9e9ac81928dff149c0b48165028e2ff22d9c0bb185d064e01186090dfe064c3b38eab0c121bfc040802303261d9c03887e283271bfc30481930b664364073881b23bd039e24187d700462d2c07392ae8c9303ec0c6834a8c071e5ca8591708b6702040388609032638ec227c88b216e221a0c9c0810c121bfc0c989ed004616cc58f8a9d153e209450689bb140632e45058ba9140a30440408071089e12c42858aa30c062a9453586c11e661e4c83591df103625545a580410bd235a468889ff07ba192464945b38c123aac0c9444f8fae120c44588832652269401d91df10362d2c2f3877b10ba516489b82f483272a7c0388e3b0c1202044f680710fc62c7c412844f14162ea437f87ff0f3e064c429876f085a246c4d2879f13da008c9a391dd03a24eb4189800f015e16cc48f9247071e117454d491fa5824d24ae9491b80e200fa3b7c82514162ea4285876f07f6323a429c08100e21f8c55247ff810201c471d888a8fc738ec9ed476fa36e371c10b46ff8c1201c404086ff074643646ba803e8dff182403880810dfd1a8e3eb86a28dff0e8c15f90d91d423bbc01f8b7508fa042c2f146a389062f0c5bb96190cf708ec3bd46798d861cc484a4675954e1b240814609a8621822306c6d713d118265568071010250dc301caa921ce176e5d78e3a8ac309741234131856e02bc09845518562278229dc3e319a50f7e1ef88b28a3b114c58984998e6e2af2229c7310e662afa219cb47159101c6038808100464cb401a43f597523232084d24d153501c60408109010201c41a193f080e30fd40408071155202041a1943680e31f3c038888f1c521f3c447888887eb0204996408790a61b0c6b94081970e02040438023006a1b4c3ec86790cea07bc79487150e962684212438d8bfa28145018a0d117e304465c89bb1bf6354c0fb8fcb0d2a1a5c25a838c810f008c33a8081215e09a431d84530ece10cc2278aa51a7e2a0c5568849154617f454f8a051406283445f8087182232e44dd8dfb08120fd46a94433810210cc04090af0cea008c22987670cf218ec227851d103a1b6436d91af163e20940078a051416280c0208c1111822ea465c83a915462a7c5418aa503ee3f2c9808409080e027454d830d03ca0c54528875b093214ec53544998a163ccc8358499225d14ee19085b3003a355a28ec081215e1f6433d86792926567494b860c893320945018cb91f9602745028c1120d607dc20493010a1628344dd8a0b118231c413481490142126451a88b514a23cd45af85db119606c47fb449d862a4eec78744338fb2223c21944539556020436987d908a6209438e926688a7113c33a8a9f0102280c65c86d30fb218ec0fb83fb16d5113e0118a9c87eb3f2c34b838d829203046d941c18bfa57ea081ca83126a29aa06ac721019f1cdc55c4087940632e40fb8a9e8107111c4034081aa6a0ea488c952a80d31d3c5f1405b99522b3a01bcaf515922adc9808ad88047008c01b805b0cca225cab0405b806e02043e0805b22b602040e08023006e033c03480830f824b9c01f84f309061542041c52101022d2c034805b006e1f0429d803e80d3016c01b8dad0101016e33d8679007e020401b80870102020c0e08023006e033c30187c10a42016c4eb809109c6154c227880280b719ec29080830046283c0c281c10cea020485782690c7600dc06786030f823ffc3f5842f0a6616ec43f8685071a0f541f5800f057a0224512805b0aa61afc22780d5022e1474081836900d202749aa8a93062a2aac97b8829140a280c5068a1719722a0c5528aad1092216c4dd91ab04ae1e643048a9f146a15ac20484e8871b148434290af0cea008c2ab953b199255dc35183f48107020401b8b870106021e97385cf0689020e33d8023006e020404383eb0ac206147ff8453071a127429080830a3a2822041c1c1004600dc040867b010e0fac2b086030f821484018891b1dea56740078553103a015c0414561a5f22d9a24ec6030536246c018800f1a72061428e4087806e020404392e70b9e0d145c340878cf619e401f8087246a0202043c67b0cf200fc43f80371ffe114c1c6867b0046020430187c1093a021c018891b046a099ca5481ca8a3b040c4bd40878102114c33d80370a42155cabb8087090a2d9a24ec5210536246c04c8031001e021c2ab44538cf619e42b08080887f1c84111822903a20c5437b8bff256507ae00581ea84e74bdc4134233853e099a107c4f3100507ae0f5803e83f734fc55241a583ce4baa0a3c7e30bcd0436123825282131f3c8c340d580620a6c77a40cf8e8e01c2041c3a9010503261d481e905820c4a05bc3250036126a041c1e517e102060fd8037806e199401189470b3a020402c88e48103020c01b86650c1e46dc0d240378106008c290803707de033c06a8147041e0af4044810d133a064c11980c90076042428e85e1010201a42a380b71c3609cc00e40c9807e) (ReplayFast.packedGroup 6 0x89c04e9117108a1fec38c83fb2012051c78480d72ba23b54904930a818b2d2c5518f650b1a2a7c1648b4b00be3d944828d2723ca26f42c684e3056e3c247918aad146a29445578a9b1542004c461873b1f1e144c34b8175023a24a44b789971a6a43bc04e809f018a0c3c8968cf0823b268c50d8a290b821714368811c918726e44da8997180621d41ca892b013a43bc55044e39eca47943a28b4b1216138c3e487cb1186003401f82b713ea16344f485491735230e4fa8fd7137a16344fa8b87001d138e29089f509c654fc00744e38a42163436a8eb90782107c27188c30d0632c415c94d2918727d42c682b717361524461490b93ea3d942c689bd0e8a2dec4858fbf138646325bdcd270f7e54aa02fc323056e017c5bd89f51fae32c45c64b9ba9d651444954b8d8646349c5a58aa115462e162f78aac96f70c8c02f91e5137a007c3a28c9b0b1a349c48282b70bd22d2c9c28c5503ce4d2c24d839502d21b4c7eb809d075a4e24a4287191e120fec06b87851db1035e57192e917d615aa02fc3231a4e241415b8745193617a45a589f3170a166c431852d01ae31549a58b7b00be3f5a296c81b0a5a2ddc5c3c1ed1ee9035e4f980a3056e0c8c64d8ce101ae0c3c4958b8703de05941d64b8793e6028c15b83230bd20c3c49581ef1c8a17825c2cb4b0646349c4f980a3120a0adc3a28c9b0bd239dc6098b7b170e2e142ba86771fe20c3a5c3cb4b0bd20c8c15b8d2713e6028c73b8c130bc1015e4f4805717212e1615b83231d9639148ed892b03da52e40058ec096f74d2c2f085e50aea133c4964b6b98ae108436994f288672b24219853c96d33cf4011892096971d149364921969624845624b6795e21e145754b57a17a15045a6c3e315812d2e4908e6096632ab42fa8a9c962300f41504afda05a48fc1b044958272056c0c1411d9086216c24a811d25e5024e2c68093266917fe3208d7e81272c4444d888d0b1a147c3ab88310e9a024c0598f9d0bfe2c142698ba10a6a415c3438d951ca6084c1884237858a08da049c74d16221d5c2c6809322d62bec9718e4881272c444188093056e2bf4724885d2b152bf62c6851f162222343ab88310e9a2c1405c80bb15fa15fc15b889b1c460244598903f168f562c0184b3187da013c64c800f0d0e12e401e8e4495fb3e2c1e08c9f001e18ac01e84b919320eb2049c7570e9a2c1405c8afd26723e2c016862b0126388a57ec51f0b1a1d5c6eb8b310e9a2c1405d8b111062226c4468afd1d9e1a1c01e8b470aa618ac1f98b372a692d1e05c801f012600b401583f323220a8c00681cd1bee087a598c1970c323182582c58d0a3e2c12588c58d294d2c166068bc895fb1d4c44c8fa295f7147c2aa93bf00ae002c5e495e30b052afe3c88b8c9527226ca564a07a04a2f424fcc0b328991fe60f38be88a4b1554233881b0a3e14943fc9153208505d62f8817493e73a2c5788afd0bd62b4a4f6c87f2779279e226802093c31cdc8af49db913645924bdc74d1071082658185eb0c7a2e3c8fd8abc81df0adc194808f0b4e47fc41e820904320c2c4bd80ee93af414c047885d207e0fbc2ac49d38da626b63a68c54933b429c0f3934b0e9a03749ba497ba1ba14ba4aac5eb27c5251e6948540925b05ac341491f917625a42858fcb0ac636d4001840c8d13207440f83d287d30fa401f8411123d1a0e34180230d11005e0118016924314342858ad6923f13b423047e38c7a1f8a48dc1c303be0892429c31b055e48423f1ca05140628346088cb9137635a4884869507aa43d23cbc1af22461afc377476f8996135c35d472b808e049c5a946ff81220cbc2d392e101dd199644d94e88cbf189c81f4603903a539a2ffc58f1659128e43d887d02dd01862bf85830cfa19fc030800f007e1f6467340e78fae1f442134081a1220b72038ca0713b1008e04080710cca22544418023006a1cac924408180e2199404080e70bfe1f5c7048b190946220a2ffc5ff00e219940408883110e1f6471d45ff81ce01c44488b190947225ca3b40e7810201c433280e7246e128a2a8ca111009128e04080e7246a128a073c071112e2aa404080e7090640ac03886ff0962008c34688690b7617fc54f8a83153a15445528727164228145018a171972180c4d68797153613c44f983fb213e197c0fb46ff80e2199429392868bff01c44488aac8aa300f403886650dfd039e03888971552020407380710cca0d0c44893410d5a008c5568a9f15062a74552803f10921c9c9d28b210f3e28145058a03142e2ea430185ff0ede20542a8476f80462a745908a050a162124360898481cf01c433283430d5a34ec07346ada7b60ea43f140e780e219946378bfd0b221ab48db8426810302043b780e710ae4a0c9f8476f81021dbc25147ff94a20c7451a4797a60246e432fc1570cbd039e0738aac8edf01c433280810ecf0ea444346098fba220a073ce0900e10206038889116ad01c60738081004600d430480710dff3aac3f146a38e9a3552227c3c90849039e0738aaa83272cc4880410982163bf2073c6a30102064c22792551ce2042429380e72a551a8e084844f01020e8c5c588870f9a229a084c44f032602045d780230dfe120c35192c307f6105c2118b1f104a282c4b8810915391bfe2278081175e54d2227c071010200fc37f87670756))) (q (q (ReplayFast.packedGroup 6 0x36f45524209814618bc02d889915da2be41048ade933b0cc44ce4b5d8f4a45024c4cacf159a309c219c9d31595016e051862f2ab22a8c051862f1312420c02d8b5d08660ffc2f48b8f157a2ad45368a370a1a357a6baca9b171f2a846068aa89313016c21985e913122b648c08327156e25ec5c78af4931346044c4874d12f620dc19885b09313016c051898915d22c0c56d8c1915712626051805b086617a454d8b8f15ae26246b8cd7f15bd357e68b8c11136f26dc1ac4bd5990a2f5202dc05b064e25ea5eac88726423c0202dc4332302016c5588ac90bd22b2c5ea9402984f2ac45638ac9158a24846b38da11a252f560518ac7064e20ec34a89b9136a265c601910b158a2f541ca83a3184e2b525eac2bf09720c343f08571001e1b646f64433953a18ec2828aaf01462a842868641109a028c7848b5d0bd2460c15f832715f225ec41c843315ea1c744c387a518062f544398dcd23b9355e95a8c8c9aab00b467d911506c1352e15b832322fa00e40b481f123b523ae12188ea9a731ee41cb88728d971b2c7cc4d35912e4a1222ec41507d61172696c6d5084215fc3348d298b061ccc2bf4625812218942a94d27847a2b8265dc81f2289114e22988248fef4e9c38d8cbb16f91f9638a87f70fc934962c38581083616e265dc16d1c3912662898cba88a7114c24c4d238ab2155c28f85b681ff03fc2f24b3b82562cea690c1e70e9231d268dc3db0b0d106620c8ee298eb1b4c63a4d119476295c5598f43158934363988ace9a074abc4454cf386423e225e2c5ab00362f12482c9050d6533c63a38cf299cf023c664c5a1173533168748beb21dd32ee3288cbb21d1330e0da800122560b6c093905085b30c7c16c8e49193132d6427885519632abc654c02315410ec64568ffb076215020d2c3a90756069401f4c6f80363e6c0598d7702c24902636c737104931ae438827b10e9318601f866f246d18ce328863298a7381450d90c09897164c5f94c2f98964cca616c77b0ef220241e884f5090d15167248545264530ae1f18a36984f21dc613887487ff0ffc6164c27909a1e945764c1989ce3dfa511c2b90702309a1ffc899111a226c15c838115462abc55483ff065e45a417880a3153a01ac55085eb0c8214344268c191afe2a6c4318f7314450ffe1ff8aa1185617a464c4c27a63e45fa1ffc38111362a8c4468aaf11322aa41ff8c2698570e0444d8aa3111a2abc44c8aa9184e0ae4320884d185e30646bf8a9b1856289c4ae85c518a603c454f836501260e6cb084c538b4628746294c2b911a2abc44c8aa90572357c43a8c2b154e0e54410904b18b6019c291800e98a7213432082b91452289c4cb895d21de171404e80f106462f6c4958365137a068c8684c2f911a2abc426889b154619041c088991552309c15c85090a26146c28c8a9f0126208400e8a511df630ac5148a2d139a26ec1ac8a9f15520ae42178c2f154a3dcc4cf8c8b1d260fec0e888ad2672476c4b28ea7073e102c258803e985f163420d874b1b5e3bfc8224c2b9552357c4388aa70da63dca613c2b901462a7455085eb0c8214346068a9b184e1a5426d8c2b130e300c4a79098985714f429f83d500d60bc48b788311066119a613c50d0bd6306615c89b7136a25746019098981b17ac5ffcd7f1313262471849e79eea0f2c38b42139986166c29792070166084c4f3858492a30b7c16d812704b225425fec80d102230ac8d582df024e09648f74bf1858e14f232fc891189a197c43049f790a227da5f1c89122c92f5e28986511e32158c1dc8472979317ac2868c18978b13f43aa8464978343bc3288f7a976b144c42686511b752ec627b8ebe9737188c2a94b8d8c4621925c3cc0503912dae5b5883a96f70cb402f4b6b907a1d4c4514a678b2231aa4adce8312b6087a4fac6211cf125be56a85fd16390476402811d10051cce2be816b15c11a8e11e8ec915c117fe35185eb0a1a361439983e30bfe14f45258c110c823ed2399cfd91535046e426811b10e117fe2f5850d0e660f8c273853d131a30444b889b71f8a17fc533452f865e0adc6ca8f8902be14ba494c74d056e31fc9cb8c5492171acc35d89058276060239fd3050aa50f0e0a086d9095a0f0c39f803080fb285c60888470a1a430429e8259024e127c46788b911de241403e82d1210a2612482c0470dc523968ce8cb29187167c47246d18646017a08ec4ff005e0a82062c02b0c69017e5a5890500be2a8c0628f05155d03166938aad018a50c4293874516d503164828b4b00be2a8c54f8647155d017e0628a9d16962a8c4828aaf00be349c55682c9108604744c38c111c0a300c4db8a1b057b37ec368411d823a2a7c3a2805f1eca349c0628aad1086165c4858543118601ac5138a1710b60da417882bb057a50c49d38c5692170f8c54d48c39986150c0358875072a0adc4958e5723b61f8465a8b90823b349c556874500be031408e88632862315c1fd8a9b153a07dc1f18845a426265208ecb4b1546017c4828d27018a2ab41648a35155e2a74421811d0d2e550c7098a1b14521b4642d86d10e771e6497944e3a5da00fa08ec9b5180626dc50b82b71086216c6438369072a0bbc72b91db01af24ac0cd8056818b03148f289bd003e3d942c687451072349c4828b4b056e4e1462a81e726960e5440d86d30daa) (ReplayFast.packedGroup 6 0x2864550489996664c9498a45db8a5614a42ed867f0cfa15e4a9e45db8a3e207c443888b111a224c44a85db0616440419390bb16ca3b4a2edc8871126176c446888b233e14a440f8427245202ec8f385848bb72ccc40f85db17aa3f9c44c929f007e07b488048998a5614a42bb867f10f62caa2edcb330bb621f438bd2890846353a2edcc85251115c6952800e897719044ec447f94822ba457a8f7914ed0bee0f08be883832ab47638a9d03822a8a10dc6d3050e3ca4227847e83d71b4c88d8def02da3b9434140c38186226410d81eb18ee163454e41eb8976226410d8faf018607ac3a88745153a163428f883b05f62bea25dc0c309762a7210dc0c3156a37540f587510e8a1d4c38e889904364c2442f84bb15922ac45638acb158a18f436084051bba1e7c6c4802f179612ac40482a104fa21643bd937884372a0c0618a9d1baa2a840f58745154a07ac3a28ab510aa15c410d8a9f11321c742ed90730e2e28f43138baf0c76344c48986c114d62e461558908947b101435583ab0f3e1f048738e190c76377238bd0871c761c5a2edc1eb0ea6086c44c8bed13dd124e2028ddb1a25086e44c932e829f124c51740c3829e07ac44c90730186176c86a40c3829e226483980c30ae230a42998ab503d61d443a287530c7602e42d88c7704363442061c14f113228f42998899018652b46ea889914e721847238d888187053c2998899196e217c0618c291baa07ac3a990730542362425588090f9a189c8fc8130947b141419482bf07460c340b5934e8ae307ac3a88a9a829f07ac3a88a9b1baa2a842998a3d03d61d143a98899029e29cc1918c77056e480c34c8b910342066c5ed857110412b5e2d68cce829f07ac3a28899147a361405f8ab51baa52b47848aaf15ae17ac0a78a9e95af2bd479b8ad8947b07ac3a98a51156a14cc44c8a3d1f5e1f2a51ecab51baa07ac3a28753113228f4539cc0b155d28f656b8a5915d229cc1f18f43037628f44d494ad137e3c248c9414f909a0f8c29e8987129e2f7465c8c03080243bc81e814f1b75302e0f5874511322a7c3288f371549086e79b821a956b07ac3a28dd51be21d4c490850911323ebc55a8dcd06460adc90186991ac62e4255acdd51be222644908faf1bfa07ac3a88ab50ea637fc40b88130e3a0c5c0dd8e0317a2302c6c04e039be22a7255acab50a1a2ac26ffca590a1a29526feca390a1a28f26f8cdf10b1a142444c81eb0e8a1d447aa8c7715f612ec41d82fb960a0bec43088211c8e46426fbcadb28422b726f8cdd5153e144c5504a5d94a6295c6898a5c9bcf244c68943f587ea26626eac1eb0e8a22645b0cb61006912ee44c84bb10c13736539850d14dd34466888a709523421c38b90731c752a2e80786c3000e2a42405ca4f055629323e5ca3514d63d0c54e4717a23202e487346ab910a05b44414627807e1a0c3e78bba888b28d45288f43153502d605a800e85f32a2c548885515d5081619682f083d707ac44c885f10c2050441c88370c4e00c4131880b0d56370c2d184451b12008c102871705f220846a68b7683d7226442f88610282206c41b8627006240fc131880b100a3ab43558dc30b4646642228d890046081462b93890f963f5c7e181ea8c4f22640a0802f0c4e18ac2558b5900aa38841c547c3851a1f0a4eac5970e96106c4ea84d71a511c1644a866b11061c142c24dc7a5aa00b409d926e9b7b3e9452f4dbb98d636d2615cc2b147136b63148c989b4f48e491a8e1f007d36865388f2b0c8e008c5404d9f8b2632526c7c08b20a9362642f8f7d10c1359e0458d669ae343ec1894d6786420bc268cc023112218c2042c085001d02e633780b89943135c3414c95912a20da63dc7d11b4d30fe323809d241102e6338803e8157079c3a48e57269605a491693891fae1b5c38c80b9015630fc9b1801f18ce07341124c3f83ce1d2438c92ed007e0a74041849a984f0c949d44beb801a1b5c7ba4be5907a20ec3a888a29677104c5964213856e0ca47c49207192a084a376cd15140a31c4608807906361cc43c986ed19a6328440b8b3a8ddb01e418d912b0dda214c171812b20d92e5e15c8364971f206c594c77909a21df255dc7d317c925e628f943491cf206c8bb82eb0aa612b42aa462f873e42d225dcb73113230fa225c03b29c1017e02f88630eae0adc63f938503ce46d40b481c7075a435c147844b0e3110ce594934a80b71b041ee83e5139a14344268c8b0f4a267c47388710322289c4ae8bdd0b82014425d88b112f21e0423940559546028c317805b11320154219888d155e3c148108d74933b2c0c5ff8ab8931338c455e44339592028c563862f00b6223456a8641109a226456780550bd226244da8c0310e22aec3d282bf08652626564864120422e5a02ac0a30c5e016c446889907fe17a402a8aaf14d62a745508a9f131228a47028d19146926268a090e9072a2f347b9420993122aca02ac2090662028c317805b111a3c2444c85e9057e034c8fd899d00aa2b3c6138aca80ab3c245c7805515da2be458b8abd160607245f591cc971f1d8c7848ad715b22b945598851288a262663d8d7080ab2a8c02a8ae915722c246b38c7b2225015615f8dbd1586015404e9465061a07441ca91ea8413028c317805b111a3c2444c85e9057e034c8fd8989133a082454f8aa31536)) (q (ReplayFast.packedGroup 6 0x22445484a999c6e2a6417cce0105f138de54b8cdf0046284a54cc8d519da2a62716c80f0942478a040c81100f60202714c1e702220c4a70fcb33240e37bc0f183da9c3b165c3a58c9a9c3719b40588a66984701dc6114e138f3247c44594e0d8c7615f489c88709c1319340a686969c0719348d9407d982201f485e4e0180465202637c3250b3231ba6ffc80f1026205c0dc4ced912231846764dfd8172221a6f8c16b1cb9140628084c70cd230526f7c5951f3510c6218853c9bbb223444247038e0607b46bcc101104114be161852e887f1b0421f405fa66e017a030c02300c111268bc84488d3f0b2434f43f78f8a0fda68dc9a52af1208e5998d1a88a7208c2294d55a9ea52e2294c5291aa934e64278d388a5b149c2964b7985822de2259c1070965333e599957c93f3148466742bb857627e26b3c2b71acd34b62948d2c99e72ccc9ee4c138a42304a317c2bf0c5d273e15b8cf2822b1f446bc4111a76e2692080c523139d003e080800e820f041c007406580ca003a033c067001d017602e800e80b30164007406380c6003a020c041001d002e00581108013002408a4ddb8012044205ec0090179296652c85f514a937565988aa09b9b224447f90929b8f112c1d6828f113136ee01e80390d060d0a59ac01b16691ca63948f949aeb21c4af794b488ff11fc5654d639542143454e4d559e0615fa630d2350756318268bc89519db221c44287d9017128965128eba92df25bc57f4a09a0d2282266fcced1d8e2a5a629c50b18bd0b2e2fa8817184642f41658c52944700fc3e98cbe827f164466f4089827e392430c808904ba288a642c55b0d1a18f4642941e99af1ce493c4699903a0c3c0d3917c871b280c1c68c0318d5048e091812b0d2d14be059832900421a64297944c999f023430d85528c671b243194c8580462bb2640c08f1401312e2d3883c985754049734bc78046225457685ef15f122be90583a3112a221c44286710cde48a23fbca2710e91f8618680ed01d643740468182815b02b47eb42c3865202cc161881f19ae2cca161c3290b363e6c59684230fc205b4161881d115d1f863f08c2a8587166c59684231f3605b44578bc705820b0c3fb4c2ba74e15f472a4c2982da2d124eac77910fa476a06dc41b01b6353459989d49837023c83c4be58b462f92605caf520022bfa595cbe9148a168c00f858d0e9a2caa5f5d3890e312c963a6832716492fa62d38331214d27564ea8c80977b1d341938e691d02007c592cfb3164a3412595c32703ce3ecc6828beb164b09840e64aeb920a54aa55ac023155d291619390a69483079c38c49f9865a2c924d6c4211d71264609e826505da0e2a482caa7018654622bdc57b00461822201c63b0bbe375c2014609954e212c557457b8af6030c5f486090f2b214455346098f022baa2edc88719061824a0e457b9db629045874577a622217a295c243171d0f7e5c7803e82f705ec599881f06520f7c5bc802087bf166c28f852b065227e2149c29307be3f120bdc5770bb6147c293817b155e2a7455086411ae905ee0bd8aa28aef05ec2ed851f1666149c2848aa3153a030c5578aad1e0a030c53589f315422ad406189f31e46261c702894f143617045ea84691c0e50c2106cc7910c107765248ad318562b020bdc5930a3e149c295852902f615e4336866903ba312c41e8327041907760bd86690cda00fc2bc8b33103e15dc0ee8d588aef05ec334866d0af2147c293852b0a5221fc2bb80c32a7a4e7c50c45778eba05ec334866d0af215dc295852916662cac9c78e54841b2b1c9cf953c82f7164c2ed8b33103605ec0f6820d0e8a15ec3ca939f08462aec605889b27e115ee3a28b3303da164c40f8e55061615ec05d88311a9e30a447fc76f099624123cac745166607b42c9881f08961e0c418830f0af602ec5de8d4e8f0730a435bc15f25a908360bd82011666147c2938c4b1a9a15ec72a93a1158d080640f881b135905ee2c9801f0a3e2ccc40f850910361adc44f889b04020c9c0ef895b035a399493281af02f601e447a8ac1169a306c10642018a4e176c28f8ac70402291452487830f2a290a100c5270a3e176c563887f04022ab23cac5270a5614a4599881f10363212100c5271666147c2958529103e206c1008acf0f06321456642018a4e147c7918a6b0e82142403c8aa915362a845528aaf14a23dcc59880130a7e261c4c689911c0a300c46088ff143621cc3ca90c11fba0802642c2431c0e1de45c791cf090e1f9c1478d550b092b1e50c887f946a29ac18b8a508d6f164c294883b064e21fc2c280bb158e30a4061851f0b2620ec19388370a5221fc2c280bb158e30a418a85271666206c35b802b039e4fcc50c4c2b94fe3d0c53246b783021adc35d84fb0c6d30a696a8dc703012b1e2c9883718522b1c3594c298b2620dc6158181185130ae09d8c298d762b1e27a875c90ff109c263803b1215176e28f85270a12176c43f8ac70b2619ac441928909aa302a563c5090a4e147c2ed887f158e0e8c5394c0b9c0216125f4caed10a22c2a563c5270a3e27cc28485db074629ac5638e0514792b1e50d8bd5155921fe446889510fa21fc4f98ac714362ab45c58bd5942657ea563c895111a27cc7028a6b153a2ad629f853d00f230aa520c85115e128f654e8d171469286654e8a3514d6) (ReplayFast.packedGroup 6 0x3b0c2908ded20765344a44862f0bca417401f94271be5085e0278a090842085a3eec6d329291f3e3e787df0bc22e642f247cf82162e72148c2911326344a3c1c81f0a9d1dbe3a78d048e0b419c57e46b78c7a191c65846a18a264252022c07f00020112338cb5d1af6322a300c74f1911176e42687ab0caa37622bdc405153514d6350926b100d13d615b921a87e31c6c18987db1c750b8e61282e286eb18f47b090e4866317bc1ba432d817221aa0eed1ed240a333a06cc5f911a5035e06c84f501ae225419687c70fba1f6c0ee80b9007e00ec35b432d89ea035c44a8c95065a221c14783310f9a1fd41f8803e8663225406b80d909ea0cc43c1803b11fd0cb606c84f501721f3c44a80d7107614d464a40d989ea0cb405c87d90f9e03642ed928a81b3008c06c857b1242225427a832d01721f643e78bed27e115ee300889501ae20ec18a84f5065a02e43ec87dd0af61f3c3388a8305562aa49f8885f0c4652b40dd8e1911c61e0454e893d1b02290a300cef909ea0cb405c87d90f9e36f2196c4f5065a035c44a91291e4a180463080d7112a48c495894ad1b9919c64ed8601912a44a463093f0865b2254443415d851e540a06cc4f501ae2254335883b02ba0cb401d84f1027e1dbc06c890a865b19ac44a93c682bb225406b84f51b3e1804335832d0fba1f6c382815d007d0cb644a80d709ea367c300883b0cd61d74196817b1862493c93446018cd61f3c3e687f5007e1aec0af8e9a89eb035c44a8c770c0219c444a80d7004631843a08c95107652b419384f50752222431d866b29b64c2c5b385131c3215ec9bb89091bce2a6a27ac0b91d760eac01f890b09ea13c43ae4601912a1d0444a8c610c022a0c155925c8fd3220c83880b88ce322543388741a7621aac9d74671a99e035c5ec93f08c0322541d188af0a0a221474d83290ce218022edc89501ae31da02ec82113d232ec02e936d22f5035e2ed80d7112a0ea41d580b9190600fa337c6c107c630745c845db8b262a7c2ed8a8301ae21a42c9859f16d216a444a8c61075215ec05c866f0186220c3cf8741064e20e4332871d15364a2c70c82ab11c24b223a0c0d7075202e444a866f11061e7c0618c610af6176c54188690b26167c5b485a90cca1d045528a9b0fd21b2455347e991c20aac535466f912a3184a9545db8746035e2c985ad112a345c06b85db110a3c1444392b10c0302e43378289057e1fa496c40d79a2e50c406b87eb15063c0468b88690b26167c5b485a9004607743008a5920f62c3c5788ac1139627444fb840512260aaca03856894b3225477e460183ba225477e8b0683bb225446240d7912a035c0ee88c5160507762d48abd0b3e2b3c68b8b0b1e022254364872327e23774443879f2335035e68b80c301ae50c458740d781ae07740618b071a2e50c20eec8951885035e061859f0b5a008c78386f10d92164c2cf85ad0b52345c30081f3018621a45b480d728620772300c0c315063c042d688690b26167c5b480231e0e552c0618a6514aa28bc52c8f11126a1802788ca4d01af480c8ed82b701ad3c1e18a832314313c0668b94311e013c1644a93f51bf93c062c9889515c63bf69c88886918b4c846fe45db912a176c46280b89df316a43ab8c949ddf1d3464440a7814e29aa776c6d3057e37b488f81011c0e090c607939f007e25cc72a4eeb8daa5292772c7cd10d5194e28986530142159a770c32b183503ae00d891b09fa16ac75484670782431ca7d80ea9dbf19a49484edb8cda489a76cc4ad232109e637c82790de93b4e190904e89f700b427d84ad203d3b460b3922a9203009c07541238c7a17bc5028a03141a285c65c89bb10b609644ae85130ace048c34b89850b8a052402688cf067a240274bc5f91d2d2ce62898b389d9f5224a714ecd912e38e405c88829d9714341f190f89d93353ca5283090daa1c6a520c74914810c0e40e83029d8f07bca168f2881074e245be871880d3079c97681110e8e395c9a58169007e4e24140849b010601a2622c745112631143e3845b1886200c1d584c9007d3b0626a88029a4f17d403e40b1864a3b02056cb2f0b0615fc05880ad1a4d2cbe40d8b2f16653b060598433269610844d24ebf8cb6472275dc0b911113ae66028c329bb73ae40b18dda9d7357640b1800a9d6b1624211857e9d6712b41f94eb1993a1edc8594eafa45a0c2a61cc8251872470a756c59516593a363db8bf89d17354c29e883f20dd3a260aa8874977b226c893492992522ef20f5d4ab03d53a1e3a68c551cc247f416082b7003e2c926cecc6b12ad2fa62cf8bd894131b4c50449bd864626f415b8be90b4e3d540478c8120a6008407582650dfe367405780310306226c98e4e7d86460adc1858bdb02d24a82738c323056e07b47384e79856e39de74088210daa55a2738c30b17b639be0b480bc9ccf416c1894e618222274a72dd4f51041317632c8c5c9a0f22346834e53913e44a2297c59b0a5d31866308d169c9b52945824caf93b228a44cb89cd0ad643c437e48c78bde18f4463910a92db1014289896d132a15a432780a1086d27e61938b6a80b719042f5850d16ba28a4702805b0a7914d6193875c8663225485841978b4e27e41988caf0c3214d40cb954913220e2c02782630452006c6eb4b23964600d271bc1b51bfe404a700d4831523)))) (q (q (q (ReplayFast.packedGroup 6 0x3d1a713caa30d6e2a7a6f8ce07094e2e626eac30f1cde0c2a27dc54f09f60fca6d2cbdb23b652b47374da197b6476c1d580bc9b3720e441d85970eb936566ed85829427284c42d4d6b98d637ec78d4d0fa1224bca1c6c84307190946a7a881f0b4a023c12841a5834a04441854599a7124d9a056c74f083616640564c3780f21b3a614d0731e052fee3348dee96f30c945bc4b6191362d8202ec323103e206c02e805722f92d9e56285eb15b1086e22583ad051e086a579cb77204e538a578c80d0ded2bb66d08a7481fb090c11d810701fa11ec0184ae780762d0252cc7d313861dda4f9d2750eed279e4ae85c108d204524d8c71314b22bc2488c02f1e9523be15f89d28c0b181479848b79036279a196c8971d9a38e43e6832c9083003c01847e98eee21843c1cbcb16e51b9620b91b50afe070c599465d8e6e20aa2dfc6270b7d192642588748c4f47fc0e181008b7f023c8ff81c726c116b64d283eb0f0514e605d8b048a6f008437f44d78a3e169c7ce8d9502c2366a260d51716cd0fde1f5854e86df20942f5850d1a1d0d1e12f862885c302ec72e425187d61552115c6d308421c6c2bf8df10b0504b6369903081f71cb441240d99d26074c64684c1081501fe369908a80a708ec1b2404580624ae46344033848a2abc50b8849008a470c019404580a6285c424836f10b617a4022894b18e20aac019811f1d220d1c9e2831506360e540c68a35153a30dc06c8a9e8067285c424836f10b61284022825712960aac45c86e5120e261407d839900fe00cc000864881f7285c424836f10b601144a58e27195a06342df803280a7013c5554033808a285c12b884906de216c25088d7126622e4483894b05561e14adc805301f600cc0a8825081b3095c4a588490f0a1b94adc89851266145c28a88b680ff011450b825710920dbc42d84a104560362036d5d90b0d012607280e90b560082022cc7105560dbc1708a171092216c0948e15009e011429b804900da01fc18d8aaa80db285c424836f10b61284477879b1171011663882ab06de0b8450b884910b604a42508985008a01b483f4045855650c43b18c7106de0b8450b884906de216c09484a112960aac3cd90131172235c48388ef12660114adc85f5142e21248e1836f10b6252c155853700e6261407d81511c4e32b429c812c8457285c424836f10b6252c155822b07ed09461288e26848b091447a43f78dca2612122d431038208f644b87c10fd108ae2df8fa9031a4f120e0c023142e21241b7885703822b9c444885a8383285c1b7833517f62a8a027c23d142e50c412280d71296013c424836f10b617a4115878f038108ae06b8893266233043e08885072a05b4713822b0ef633fc267916b0c4d013e122804f142e0dbc1fb8af321822b521fbc245142e215c06b89f2848b008c11ec04f155d08be11e8c2883832be44d88aec809f23d402781c1113e167c638915714a224444fe404f9546285c1b7833517f62a8450b943110920dbc42d85e911ea070463882ab066a148404c822f05c201ac2ab8e230aa6013c2d183f31bae0fdca9b802d005e35ac832898109ae472c1228cfe845f285c424836f10b617a404c81c10a421e6c3b184a11d320cd45fd894b055606d446b88b91266241cadc903b008203ec0198399045e389a29cc03301f507066d2803510d231c450b8c1106de215c15582c9066a070454e878f15521d1444f85ad10820c5416e89fd00f2294429c8a348b5b16a42c985ad15362a7c32e8a349b4b285c42b8dd51b4927ce4f98da48a7314e447a4e3b8da63a1a708c5f9187937ce5998fec9bcf0adc90390d11f1137364128a05182220fc6df953120d9371e1f591ed0aa936f60e382b705e6367e7629568831740fc17782f5062a01ac0c5882889bf137c31f86949b0305d404f8c929af70db4adc4d6b93021a0c2ef4d178d8e0ac447143c38aa615541e183f28b6b30442da40ff96ee050409e80ff090a538a670c0b3062639540f78ce1007d341635e95f3061933862ca8b331db5337e01385549733003436d8b98999f099409e8030992b2ddca4485e5238a1f3a641c7c50ef208d49f54c61a3e6371c8ed4c319e46028c66f4c2f96ee2082292c2bf0a4a119c83384f315fa18bc9ce446387f6118a612c62d1c920e0c15f823b1d8a2d046b58365171e1b6c02c85548a6b14d43bc4c1d8a46154c2a7808d16e125b6369951c928710144a18c71175209e44b64c1b913e31da5f6c0270aa52e166f682bf1d8a04041218b99171e2e1202ec323056e39c402e4b9d84be1dea5ccc7790efa13442434b8599f62d025b3d10d0e962a0c06b8f4f062a390c5528d6314a229ac36081bb055630ba5a0d39f06bd0286050809f16812d761fd88448f4700f401c86830f452c2e0d29384908b21140fb4af19c2230a46ee4abd948a3bbc0f38abd0b62207406e8d588e3338446ee888d075205b441c803f05fa134c38c4abd9f663bbc0f383271a0a2074185826121ad29662698e10948755a417849d18a3e16347118ed90aa9271e44688369327206c59987130e2a108c4e349898daa1b5cab449478652312a485c3fb1d1d23fea52858291c3147c43548af938230444a386ee912b17ac4c44493957a2c0c576849315bd22265c28aa08dff0cbc2d386ff1835124e289849290d739e467047f5857e) (ReplayFast.packedGroup 6 0x23d403e889f0ed214cc49449db80fa52b44e2c89f11e924a601a80a317b21d142c994310da61efc63a8c570aa23d2c92f8bbe91071b643bc476980fa394c47a47178d2a2a7c26d8d5b03ed19be4a78bdc8b5f1c5c2118b331d92161a19cc7d117064f6c38b8b3280fb01f419c8c4511e90ce619c83bf00f90ce619c8323062a01f42d785330046215c47a89251431017602e943486730ce42d785330cde16c441c875111e916be33785af15360ce4713807d00462a84423850d154617f471889871c0a253c50d85c50f1e2aa44928a830ed20cf44e28aa48ed3008c85f8aa0856b23a415a466f91ea01f4492807d112631dc011853310ae552c6688ac6867301f419c83bf912623d219cc07d1b4e50c2100c201058624a203ec8f50a66215c03e8aa1006a028c3688a83110627ba03ec8f50fd62a8c55788570a6630c42fe85bb0a1a190403e83350672300c4a7887510e231ac74a85c10b8a12f407b8341167e238c3b483bf24c21b3445643399546215c2998c310bfa261c50a885b17aa0da415b833880fb2a8c55786410a1a215c2998c310bfa2a0c33782bf130e285442d836900fa29ac19cc323174d01f655185fd155e285442b85331862216c12c89b5130e190428688f5207228f474c832906722a6c8e0807d0d2e289c0a68f448cdf300c4a788750cde21c244dc6411806253c43a8c6b240217140a889568cdf31ac2e085c502a212f44ab46659c06236a2d4caf5156e2ed456c4137826e061a260c59318ed053e0a78a5285832ab44ed8aad098242b43328a9301862aa454d801f286e29ac51a80d7155e2a0c42795171ac62a7403c8f4314a20b043378aa4898316a4556923317e61d5c44d883b177a2d844ed84c0823726544cb8c11145235a429f83dd0235332e0838360964b1e7c665953492f7077c6ae42c193a60b045924883806a0c9c575897b1a4238ec45140ff857e1fd407f85211d864b9c97e903b0476220a73ece7d1aa938be15f858d0ea2326c71789f9003a147c76885251d861fd481d854d294a3b3a61fcafb1d8a39320e6c3270ab6375477f8225039a2f6c8ed8395187d2d3e25b8b4e9a630f9c3774cd982da2df242cc5af19b10e9e06b8859074d275601182b7286a275469882f308b604f41d1920b125607c46ed821c93ab50d440d839b13aa37060cd81f088b7206c15b80231a620bcc09e931d22c60e443eb825f241e1df208ec0d70f8e116c642811c960b224c62145398a3e163406b802327e22c143eb87d9007e3c0c29c933922d62bec8e791b1018a1a146e092b6960b4fc406b8023160a3cf428f858d095a129c57d85550eee1a1436c95689e7b462c5d04e6388ae15625aac1331bb501ce0398b54910f521c01a48838ef6522424187678c5e00fa1d3c88711060e9c3e687669bd7206c6f5934697472adc5d18af4883b10747314f3983da0e54af54f37a01a450211bc62b1c9218645b99303046d3cd63158e490c3208e45cc4c2186323082798c81b0aa53b863cf8c8e9c870c94a7d830e9b1f006c1958d8f1dc123ce47988de9b17362c4134c218e7206ec610415b82b6058c076490180360c94721803124420fac77f81df29f6240277fc22504c2089a721c3ef09da119a0b0ceff125a1a0c0b080ec81d71d540754c379c861d747ab492591260cd442c8924862f0c5c61b4f2d8646227c5a58f1515ae480a795cee71af13b462d182bf1d8a147c03f8d1b2076105c67994a50d0e00e41d08ed093af1eac59f45378b4e3d544eb85369e4b236c55f4ee584023a045924b05a2d6388c58293e5166e559a5d0c51f0b1a45ac5d086348e5327344cb8728924b2a0c9fa8ee5110521661d18859124a05ac7684f238a0a330491a88831e0a221a78ec52b16651a263448b6e990b00f401c8682927714c434247c9928a24ec0ba4733a01636bc5f787470f921cca249cc8509253c6e3428d9e9e2b167c60d4f059e2a3c126eac2c11ba93c464d294a522f92eeeab48d4b254104764498bbb023a13244014f078572090c6bc4c2b985611ca5cecb9d255d3c16a6f83ac93af09444eb4f01abd6156277ec9a5062515162a281008cfb19f494842758a3e09d2062c02f01893be60e194d49ddf0adc7694ed986564f4a766c6231931338e1d18ce317493aeeab485529d4f1b4c753486b90d639c40804ea78fa61dfa530c8b729c91386a9184e08ecf1a0c3b3803e93f7023c19592e5141d07e636a81f88c4f207c313473594c21cd44fd4a6194c21c945814c2b92ee2cfa45bc1010a3e07b445b4b1196b2370c58884fe8603269418094e2930316942ac49038db61df2386cdb11eda222c189831f0e1a07c2084c2bf021200fa244d1770fbd03fe24480ff0a42121436c8c2b1301122607f800d021600e415f810987421a9a07fc10b01fe523c5b783a1205903fe0848b6f0a4205b40b5890301fe2602084c52116de00ec084816d12062604244802d02160d9c25981a31d4e148408593e70aae05ac0b68ebb05d60c4275dc52102164f9c2a7855702d605b490280e3062103fe0858361205a11f410e80ff006135761218d5c8f1b09745ad89a504ca2d04a87848327c11e2e3c6878b119d3a6e2e585c71f5217c44694e419c8216026b5c9b91ad53a4e23d87769d230bb417582289d0f030c3608b029cdf1b04565491997a2095c48c4e398d82)) (q (ReplayFast.packedGroup 6 0x529474a8a8884670e0c11d823287ef39241fb48cb942a1cfa268c77d0ef213445a042578e6e203c40695311e660f8c6778b9504ae2a540dd8f591f4e232c273947c988b0adc18791f322f9210682082af108130fe15f8ded17061b5c36a84b3294a4e041894c3181660c045998e552742353a180c0b3057e3e6c2c3842127423e241898e5501c60c04083905a985f0adc81f8d67168d1b9e40986e719a530b615c83210746359c5d28ddb0619306eab486d91b611ef613c87bd191d2fce0479496877721941b483ba97d721945eccca5047639225dfc7c1111e368a4ffc2af116123465028a03142e300c46888708ddb41ac4ff45b587c61b0439088fb09ce33bc5028a0b037606f40da89710b6a10ec3768f5927a12e5e13b895692b31e9c4ac406d8db61b643ba84cf099a01b45cb4bbd8db21dda07ec0fd0eed010e02188ac976b27246c94baf88462faa5d3c253171609047814b9f813a395211bc62d046d2e663e88ee696c3223c6214b55856e1b4c66d8b3303da090c55d8b409697071c6d64b0182aa05647e54a938f4a280c6018a0b175256645494ae983a244020ffc1ff1bdd2b5e6df86ef037a26aa563c7890f0e233a549c7a518ba101465986fb0d9a1db2494c8db21d610da1fbc10107ee24a253ec4fd112e33c2529c0272ad20cca515c10107ee249a50cc32118b602548614a15983a009a509c2bf16822d541b348418a2e2612240d5d9062503f6120823b01fa00fc23b848110811fde01987f693fb040462389268bfb17f46db8a1293f71b047588e1293f316946c789fa866316943aa833093b702e44534379824e0de2146c35f06ce0e146ed4289857e0a24146862f06be2d5418947cd998e439a332c3a3057e1f34650892d02ce19924e5cb0900462ba24e1c2c51ac125268338ccf06c9125e31d8f0925ce125a4a1c309245924f63be877929be134491449298202153c2a983ef2b01249e0808eba91ff28344dd81d51fa6255a472cb6f1929236645f81d51ad5231eadd8b5e91871b0464682790ed90af642189b9143628a415e489f856e2e0a3c1ca7d175d1cbe3c187768ccb4e8c8de83128c67378c3e38c431482134c94445f38702352227dc59108361d1c6a68d2d166623fa1d3c7d91e050cc648080b7007d093623585f30b81080e63781ff96f22cca0eaca0d1376280c6018e08838348043d98b0081eb1c142a981c10aa9013e0e988f5000e013c07a8a9e838312b431a8135173d03d603e8a9d2662215c5f285a3059227e419489ef150638bca18404f80fa2a7442b81d3000e23d49988be5062a2a9455788430b4610bc3f58aa30d6e013c4fc832914a228d43608725037603d45148a2d128227344dd879b21fe516c6a8879909d103d654186b7154a3274635887513b2255c55380ff154222242898e03113626d2027c857059227e44f74007954a01f454e81d30592215c54d80070b1a389c54f840501ea2abc42181c11542075454189ef009e2654513856b10ea3504aaf809d064e0e543cf830d049a26920eac0f503a62a8c0e08aa1155e2a6c552807d153a001c2c68a9f080a389c47a81d51a26204c07f82bf154e1ebc65788e5064e1cbc52841d5954a265c51489d901fe2a9a0e0c0f5155e210c0e9807d153a001c2c68a9f1c4e169c51a8a9b154a2a8c289910b118e32f480b8995132e05cc0278a291b3903d603e8a9d000e163454f81d3153623d45528aa30046224c550910b132a07041d38a82800f2a6c47a800700462a8442394311126330431d8da7154a1b040118aa1153e144c2028d7305562494541400783fe294454d8aa503a62a8c42b8aaf1086080c55088890c82001c54f85132216231c65e89951332265c0a58a17175226e4198885b28b64552003c1ff03a6215c557800715062a6c010820315422a8c44480f500fa2a74164851f206a0afc26b8c3e81eb074c5518641154a210c528872f00fa2a745538ceb09761b243d781d5145a03d4472827f13762a7c1bb84d70f16199451a420383fe074c5578007150623d403e8a9d01fe50c20ffc8f503a6215c3a98e0f13f1074e47a80d7155e2a94306859f0d1a1fac44f91831ca620ec7ae8a51153633dc18a8013040618cca18859f113e20ec18a81bb0d8252b472980d7155e210c164902309f62a84541804f055627f449389cb127a07fc746945b1292238c0e98f83195918ce00986c10c65080e44f91831ca62a6c528859f1eba004c41d83150d821fac06b8aaf0d1a080c319c5090a3e14840808a9f1542194420289431bbe18cc4fe879f154e3b9c5414203913e460c7298a9b14a2167c7ae801310760c540dd86c10fd6035c55782c928621e6c27d8a83009e0e5c1cc89271396080c74688d88c43090c73a8cfb173113ee15f8ec51186227ca56859f1bda13ec31092b9232208ec2aa906706ce0d941d0826325fa30b2461c60f298a230c29087f52b4d183603e8a9c889f270c22745938dae1b54863860c80fb01f447a44c1856e086c61781ed23b51116120927a80fb130403e8445113e2b5c7108b4b0a6624a42c98f2d056e0c8c6e08bdb1b4a015a494c445183601f2260c44500fa227c2608039007a01f4222889f15ae388429982b7064628ac05e80568ed31de4935880881db05f405780ec888b29ac49488f500fa227c8c189db154214343b484449253) (ReplayFast.packedGroup 6 0xb0406180a315420a341ca83a3006e2abc784818509323f5495a428d8186015467c885705820ffc0518aa1057e37745578f09030a0a34151871f06523f544d342a391f2015405181d103e209043bc86bf1faa124a146caa1030a21345e0809d061a0c4c19481d1134e19c455242898146026c1f4809700ce215c16080c300aa0afc3cf828903e20a8c01b83130e3e0a3419487710b6220844e3806329be4a8201bc8570582030c051892115420e541d18aaf1e1221dc0c28a290932265c95a80372a4e016c55242a381460a8c144c39f05110a8e02a806710b2007404d885705821e7c05183e9012e0ffc55081f105460e541d083a31c9600fc5578f09099621dc2308a2907aa3814627895515390a8e15f82a306250fa6298903a8547028c144805500ce216400e80970136030c15f9117051a08741b0877108f62dcc41080630af20f141f4904329be20cc282409780ce028c04d885705822a8415f8b830da614c404b84ed155e1a0442682a31bca16a43cf8cad10ae0b0403382bf17061b4c051809b0a62025c2768681155e0a8c6f285a90fa6015400e80c3061a0c4c38890451066217c4308b73095612b496345a9857e499c3898cbf082a041c031836102de0e140c344ed8da61f444d842a390ae0b04051853112420ffc0618055154221a4784818509da16a415183290bb217ac54e45d994ea2b2452d8ab71e8628fa151c2bf05460c322d4caa30d2a2aa42738a9a89db213406189b9136a265c6018e8f10e209261fd8b24830b2b7c56c8ac516ce2ffc55940978da6019c1d08a591689019e04d82bf04922e0c3698067012e0ca40c283a1073e00fc3e987e8830b1b4c15f830b10c21c1c39740978136092415f8b8300ce215c160874b0da6028c49083ff00aa2a842d88d111076025c88d8aaf109a2184397879f0e0e441c5e0414387961c240318312812f028c490885705822a841ca83a1073e0e8c17e803f155e3c243e990e91b9644ca033c0550e96008405185310da6248442b82c107fe030c55082bf111a20c44178aaf1e121a0442682a3061e0c343838709072a0e845be929504de344404b818521d2289c4ae80671d3a00c2033c02d070a141c26c8469079e170403385e902850a8e3698063079e0a8c0578e5d0eed0a8e04e884d1a2237445e042498146026c02a8aa104921b6c151888d10622abc34c847b013a0e542d442a384921b6436d881b0186015442b82c107fe028c61b885f1eee0a8c276809d0136028c550839507462abc2d4ccc5153d13b642f88570582028c02a824910361b6c36c83ff018630dc7bb82a3013a17a404d892115420afc1468771110a2abc7848a9d153e046c2b342a390be0afca71813510c218c41a8835717960c4c3bd828903e1092606180550146026c490885705820ffc55082bf104214c4151917d065213b41ca83a3155e2134a1c8a291c0a11fc1248aa889db0afc6b842a38146026c29880c300aa1d7442b82c100c60f2c1e282a308f60ca441a933b10624a8422f885f00761762151c0a3013614c403180c300aa0e841518c37254111ee02a80a3057e0a3438f824103e10a8e0518aa1111a2abc426809b10ae0b0404e80c3072a50e45148aa9132e092457a8ed71595092654e8a9f00b62a8a104c50d0c8231f45368d5f146d026e06195350136165c06d80a3041237b481a86d919e6529468d8417049200e41d081072455092642b82c1007e1a1c44692348413030c78e8b3304863b9c9cf8df105122e043f3409b995e0ffc0bd8ded00aa215c160852f01460afc5c18bcd206a1b641048833294a21846c483851796026ca71835106ae0c4c867877a841340d436c8f1080ab0c9c0698cbd10ae030c1ff82c100aa217c104882f054639a4124801f10ca11561c1913d23a10a8e65e85a923f6325488b809d10ae0b0402a88ef01462e04657885f041220bc54e83ff0186034c1938aa1057e1d5c1ca84b91d420d8415191d116e6115422c84ed189200fc23d80b48eaf2abc6628adf15b21d5c56d4c95997a16a442b82c100aa32bc42f8209105e0ffc06180d3064e0afc18683a10bae13b6432838316e644f48e884ed08ee115462445a9997a215c160805511de2e040518f09195e217c104882f153a2abc1ff80c301a60c9c15f85b1192a0afc06e937506123a8415191d0841332f442b82c100aa23bc5c08a9d014632bc55780c3064e2a8415f883d143a1c745e68f09192a027410485a915f1082642b82c101862a842f5899d04120e5418581d119823a1c2498ade998317ac4268c7d0f4a2f0455942098bd62134a1c8cc504113256550884d064e356418681d1072a50e45148997006e17ac55491eb13392f361ff817b1bda40d436c94a52bca346a477c32701462a8415f88ef0402079c5e6934b24160e5404e8aaf198a32545624cbd8c1a2ab2657c0c3192a500a3abcaaf064e1d5c6c1805b153d32b604e8ca597822a7a38bc5eb228228a45168e05132e26ec6b483d50e2d036e3a5820101b5325603e8c6f920a2ab2394ca290e522a7a62ec0c315512d4e237846b16a5285641481b50376294450a8a0327ee280c60185190a3622b45578c478c8230cc4388aa50f6e3c5c5414a159406300c5028d2103ce1d245578641186631ac4388395154e1e7c36187b30e2a261440e86d70daa144c7d4831311be))) (q (q (ReplayFast.packedGroup 6 0x17c3ee8aa1040a52ac2ff8a9c84930d8c02f809311c1046e2c68c7680bf2a7c1608cbd01862aa41608a9d07261d2c1ff8037023645bc00e8839111a017a08dc34f15421d2c2ad82c11242046c6838aae823708142f5874b01861adc2ad811b051a09242b143ff81862aa44318393869e2a8416082051536306454e437b903a164a1a7c55b006e008c368832306f6218c15b9587120a401c1a786d313a614b42608021105e4374098437b86460d8c609834e86c71b44ac3434f913e2412160c2c10da600dc4de855b056e39c451242c1806e26f41608b7b2a690b062ad886a823b1d1408e42a5856e27a45dd917c84cf2f6c6d08e7c848f019c049858d16d508160338aa2839700dca20419d911a27ba09ac9470b4e019c01b86ff011e320401084f5259a398a086c0231542019c5518a51154a2a6c5358a9f000e442c5568999018622344b88aa91eaa0dec51a40ff911a019c01b8a7281af03145358007155a22346d3953481a70c8c4468d9a818b030c556807d153a030c062851f155a50d4a1840c594d6030c0038aac80cf0b0403e8a9d018a3c5403382c0818b23d416040a3833a158204dca9d0bd62a8a02cc23b06be0d8c40e8b6f2a022d6c1e48d9480ab153c64884a70eed00de01b805515d61fd430c80ff2b0d015615f80590746026c19380d30c8a0c3402a86a71bb600ac099810c80ab2a840518aad00b201541d182bf01360c9c186809d006e191406b8ec5012e576405a8e27174a2d941b48885018a1e3c5e340c5908e216c50d89971e262a7a051c059014600da04dc059006e026c051c88d0aed026e01b80a30202026c02c83a301ae0afc0628135028203d48ed892b1bb60d9c14281f117061a9a09ac3a3057e094c5d281351bb60c4c14281f11706091a051c09b00b20e8c06b8037057e08dc051952a81eb05041c940a39cea1b6c1218bce813701641d182bf1702028c04d8ee704862d944b9892b0c41026e01b8059057e028c7628b810746035c0808d7901362e0ca1a870501ea388c2ab85a31b7646440f88cfb19c5028e02c8b812a55026e08085a717d9016602c8aad018600dc04d8eed2a69026e02c8aad01860b045508aaf109a00dc15f81cb0b1a3c244828577013617a442e8e4904763a841b2839501e250e4513895d0b8a144c54f409b80b22ab443280370396163402c8aad0582026c13382bf120a3b142148577105e20cc2d3801f0d0204045578b73040a45f404e9117016a526c051862f007e155c3cf847709521362102c3ff0186034c22a41cb80b22ab448280370396016455682c10136099c15f8d7915422abc42682050c5646446124205806e0afc7628327107a1c74069809304ce35e435f81010186154c2a7949b10ca46eca328395069e0744a1c8cff14521e7c4e686f71549072e02c8aad0582026c133803702020ffc0618aa1155e213415f81cb0eba251c43f89051d8a08145e68e490aa601ac833949b0c5e21948dd8369072a50e4514894114d635bc5284267806e0afc1ff80c3266e168c0e583f7120a08161c1823b04ce1384152409b81360afc02c8205064e0c2c9cf8c6f0a5640ea23dc35b18f22192102c09b00b22ab41ff80c3040a31e4a9a835b8db6270a151d04b2889081601b82bf046e219204dc059155a030c1608aa1006e0afc0e881ed034e068c0ef882107ae147c49e809b155a030c557884d281637dc33892c881372ab40618734812f147c15f8ec5206a529202cc8572b0e50c404d809710ae00dc15f8ec5040a2e1436d805919f60d6c1f78dd709523934340842905460d7c1b082412bb246ea151c3a1073e0a8a1adc059006e081442b8b850db6206c15f8ec50136025c249835b19be153c07a8afb0956129c1d0839f0d0210a4151435b90ae025c102849300b233ec01b8b850db6206c15f8ec5013616342d386810852007c1ad855720ce1c143178365074200fc3ba877108fd0d6e01b85a70b1a00bc15f8ec50956129c2a4847b29c60d6c193883510662d621adc2bf22fa0c348c1875323a20d6c3fd877a88f7445c05a862f05474bf4a1d4059806e081442b8b850db6206c15f8ec5012e2abc04d8aa1109a0a8c713847b0926324402c85a7003e132c2ab8635026a0504a718361013a0e54662887505122b62265c037057e3b14abf949b006245f411d829f0ea625241144059806e324415f8ec5064e20d44198dc31622098c062823b06ca01642ab4493806e2f942d1875106524cec292883688f700dc1028857170a206c15f8ec5012e0fcca928be5266e168c4a3933b01ea0e841cf92fd007e13cc2328807255219ec15042a3806e0afc762809b012e215c7688e4d1741081604b8857006e0c8c5f282a3006e0afc762809b012e206c36d9147286a27441028681085245dc23d80b50bae4bf423b847f89de136223dc2bf12560fa61a894e2854700dc15f88211e0e2e3c9cf8a1312550a26514899721ca2a7a0e9d0ef153d028e550884d1949026e01b8eed2861025e4e280370b3e31dc033ca6b03a62fa447a4037806e32f202ac3a3160a249201bccaf0146026c42b82c1018601545508067012e0fa4144803710b20a8c6ee8aaf1e1200745518a9d1ee60a32151c05507fe007442b82c1014624840618aa1072a0e8c5578f09109a21d45148e0508fe3dc454e8aa3051b1c5c54f403790ae) (ReplayFast.packedGroup 6 0x2a8448286d314123aac21085b315c1016e01b8a8300ce008402f804f000e0b0c100853301b6017403e8aad040a14342f5805b1abe1e7c3208719155d017653d82ab0d25016e10285eb0a1a008443f853300be00dc54182ab146a28f454d8a5119f201e45e48d5f131a139c60b81b70c7e190c4f889710fe20db4149404f953a01540278aa5000e50dc28f858d0da62e0ca72842104560c1c2c1404f8126016c02786f1153a001c217802102f6030c02f805c81870c9c059859b1f3627b441d409380b60c9c00382471539016e0108067006e2a0c4f7804f085e1bc4003802101ad013e02f804f00b62ab4049933716fd024e010805b006e2ab402f820500ce494c0118aa10bde2a6c58d800700ce251c26b844d1b19016e00380930186001c4468da715d5015602f8aa8809f001c02f8021006e2b3c5588597143a3514027888d1b4e39aa027c05f1cc9001e0038a9d009e2a9454f807d155a001c02780351542081402f8aa90042016c07f8aae809f001c54e800700ce015402f8021006e034c19480c5155e030c3a681e7148a2af477280dd009e0c441fd870b09aa10941ca822f07f24ca45508f0909320612062c05f00fa2ab403380c481a7015400380670b622914033807d155a017c06180c5911a07aca9a4055800e01545508023153a01f455689051cc2030a02ac00700ce026c0038a9d1bca001c3068aad018a223455780070b76248401b8a8310aa1d2c02a82ab00be008451a80a70222114435f8c54818b3794003874b00aa460454f803715060aac010887f040a017c3068aad0b76248442a86b7146a294451e80a70f92263c5e48987155e0dac0d8894f09da17142e08aa701ee2d4a02ac02114d5013e193874d0865001e0108a6b00be2aa401b8a8300aa013c062933700be00841028067000e33740698aaf1146065c5508f0b043257ba069c04f000e337499b80d2800f00dc5418055009e4cdc102800700462a8454f8a9b0a26215488589130d822e42003c055009e031499b805f004200dc5418aaf000e213c06f8aa10c32148454d84030235037e01b8a83155e213c02f82050c820732069c20500ce00dc5418023154222345568e270bde00cc4db4055809e0314552404f80aa034c7aa802100ce00dc5418a6b009e067455640d380aa008401b8a8310fe2a7c65a8aa514d62944155804f155a030c0118aa1111a144c36081bb1b22206202ac055018700dc5418067004227ba02ac05f00aa04d4793405580be015409a8f5480ab030c010806700aa206c40f81010e06375441881eb01a6217c1068e4922e606b202ac0c30046019c57586d30fa22e0c0f58c7b111a20bc6eb805481a7017c9f840c3916e2bac36987d117061c4c2278c7a80bf0b0402f80c311261d149988fa32a960472061c0371506008403389ef01862ab403e8a9d00be03160108b2a80bf030c160805f000f00845569337000e29aa02fc06700be00840e5405f85824cc444980c50b1a460c02f40c585824cc47078753018a017e010810c80bb024c29c4057848e0172010caeb01be0b0402b832300be037c010806700ba034c09ac88d2b0d034e41d8da70b61017601a8aa100ce026c102803515422abc32080371506215454e8d75145228b470289bb06b2225202bc2b7064600dc541805f01be00d45508855004208140338cbd0186015c490805d230222345578f091aea28a470289cd0512027460f892b03a2078c1d6816501a62084a07806b026a2a7c29f8acb0ce22b3a09acaa10bd62b2c6458ace81a7206c65d81c71e9624f202ec0351276017202bc02101be017c1918cbd01860adc01b8e6901a63114a1a80bb18c2015a06fc02100be00dc06f8b630b4609441918c77193604d41528751103637540d181e90ef23c1449580bd29be22344ea42518a3e04d606f8b6300be50d206fc05f01be04d40498978826b017c552820500be037c061932f111a00dc5418aaf109e019c15b8ec5026a31740e6c11b153504d631d8f0b07ae54dc8a3909c82371e943948d7481bf046c010805f006e04d406f8323286a0a94133819b08b5037e55680df11e904d608d813504a23884ac3411b823604d602f8067026a228c19181cd048e03120e6ca9f006e2a0c5568849026a2abc02f80671c4e228c0108251051a28a44e68753003e08145528a9b080a1c8c35c81cc851b017c43a8aa5153e2a6c1ca84050e4624ac8ed809d03a20fd42b54251955a019c713805f155e0b241028aa5110e2a842f78a9f1536442c4cb82bc843328a44cb8a9f22162a6a109c2e71b3d04d61df8aac81df128c5b2402180ce00dc19780ef026a1bfc62585a7011e3f1c44682130042086415d82f702024c741e14213811e169c1978c4b00ce1bfc01b825108ae413c17992cd0ab104d60778cbd111a0cbc0338d8500be030c6668037042604d46ee813116c9084e4468f22826b32140b68881007e133ca608c2e81df04d402f8b23154247ec0338037042603bc490828d0583030c65e428d80ce08145578641006e2a0c4278aa91aea061451489972a4e17ac02d899c826b017c0338037051a221c09a8537286a24ec40d90fb1a9637148ed4135955a04d4306428d806e019c10942499d3617b42e3405f80be31741b1405f86c6241402f83631c3a092410287dd15420a344468aaf0c822a746068a9a851b)) (q (ReplayFast.packedGroup 6 0x149c48e89ef02f64d5414e8223051a13fa144c81d01320cd43e2802f08fa4abc24085e484cf56bc3e286770ce6524c011866104ce207436c86d3002e0a22146c4591a350a26a5281d90f862014140831284cf0214ad787c50ef2504400b827d100a008c33081d8800f001c5294263800e348a128c0071a49091e003851c8243001c0904017800e005a11ec00716d908be00393ee8457001ca594219800e1e8210bc0071fe5084e0038332841b001c5314209800e2292102c007161908060038b1283b3001c45041cd800e2c620e5c007114d06de00385b68363001c2dc41a7800e2b420d2c0070eb106760038760832f001c3ad4185800e1d7a0bcc007163d021604280fe82d70d745ba413b8cee19ccad787c529261a440bc40ff800e2aaa042c0070ae615f41fd95af0f8a198433986770a4e156c042816b00fe104c00b80ff053a04eca499355088e05ec0f1822282f73a0c96f877b0b9e219209dc00700261984ad7855b0a4e19dc33983fb0afa15cc042816b00fe104c07f829d002e1f1409d40ff82f6001c00b80130f8a18eca4980ff103a0614120948906ce0a0409d418593de024c7f4906314d2293c7b483191a12280c0e8918881ff004c4f792f70126320cae090db01fe173c8318a69149e4964579873f1ed20c6436082a906a62a1a0bdc7c5292605e4009944082f3130c472416b82d610842938a0882d719cc09a95af239e5702042d5af010a1b644d040858afa56bc3e286730cee05aca49808482d7001cad787c50ce6320c3698135002e05ac1a2877b006209f472f416b800e56bc64186d3002e1f14330801308fa173c018891d053604ea042d4f5010904ee4508804810b021457941358da646c208dcf130a26013481e8909122a1712087c1012ad2249c7598554821b4bdca1540ff821e208207eca0d18d9004e00380df00262aaa06fcd49111e217c06f8bbf0f82008c0a0838b04c6097c3c187790db233f43bd40df911e2efc3e08cb710c2217c81f8885094e4aba009c0231542024c00980df155a222407f82c9021a2a94360872102362a7c07e8d3e82371f045c58ba71e060da403b8f0f1879043600987c112a61b4c01180df11122ab400980930f822a8408d8513153e422c54d87370219046e3e080130da64a5408d80ff0592008c06f8889047a024c5508ee7026a2a6c63689e7140904d6080873308323b8c3d18bb3007e1054445810702d6034c5b7923f29c5046e07f802301be222411e8aad01262a846b18a9d023a2a6c09a8aa500fe389c08d41358d821c8484a8c3b05a20b2a08dc02301be22246b18a9d023a2a6c03f811a823b1cdc89a411b81be2a740118d6301fe2224556809315422a7c3cd811508d217044d18e0520363a2a07fc02301be222411e8aad00260cd404987c1154229ac15c80ff154a1b4c08d8e27153e144c7738a25153a1e6408a84690b82268c48a8e05143e343c42d411b8da6422c54d8c6d140a30447188a9d0a3e336a07fc02311122ab419a80930e4203fc086cdcf174d016e02d924a81ff1c847138c3b1a7e22fc6fd873a81fb1e6409140df847a2a8a009c093047a008c5518aad15062224009882501be28145018d63153a304468b8dbf0bfa14fc30286e307ba0dc439540138fd608f40098aa50e3a1ce463a81e714a1037e3f5823d00262a940118aa311122ab44128a05142e2f54011823d154622240498a0512ba045423486d300462a8415b889f242e142471385c08027008c551888915062ab40498aa10e4203f428485130a3614646b180df104e30f450583692bee0dcc1b882b70f3223045d48ed31d8a233c5af8a35228e258c454893705e20bd418f81af14a20364009817881fb1c843608a831546008c55088690ec603f454e80df104e30f45028a0b14060dcc1b8879912ba26145d48d17119e0acc19e89e3115217241dc846d0f79037e39086c10de22a8c0118aa1062a037c54d8c6d1876280c1b495f7056e32e476282f122164c148a340fd8e421b044128dbf0bfa425450283e507ba0cec19e833712964caa06fc31501be28d418d831d187629ac5288369056e572c17881c30425037e0118aa101be037461d82a906d2413cafb40df816636347ce820308263c0c0648f1081bb1a8454f40db8eaa076206bc2bf2bd61c12069cb6f1995024e0498aa1108e2ab2062c0fd0ef1030e003911b13b64f6a049c023155a210c557407d9ada34fa03bc241073e52a2033c84d0b95017e00d8755064a008c27e85ab017203b435d86b308ce04ec25683310c6d017629e853f00ee41b2028c05108de11ac15a405ba0b212b45f991ff27aa45dc96640579e1e0c5402780558e422a92027c71d03ce1cdc0d28a9a806f147c6f682bf006a538ca448107007e0e7c1868313278207bc1428b41006e425c2c04037800e1a1c2c488e7066500d615f81a7273e0c4a010c1751edd001e0108067006e2a0c00380550b2e28744f7804f0a66016c01a807d155a008407f4055809e0814299805b006a2a842f5803715062154003802100ce015c552852f00aa082406b8aae80af013c03e8aad000e0c9c299805b006a017c01080ff00ad016e0108a6b000e0b0c51a80070042013c29980db02f60b0c100807d155a016c02e8aa10a1a2a6c3e58a5080bb085c482405b800e0084027853301b605ec03e8aad00b6) (ReplayFast.packedGroup 6 0x2a7c0598b791666363407d8587103a0afc5418177196a11a41338023010a557c55742679542358c04d85c08467036c55180a915361cb44128a031972282c5d4910b1f2a08cc55087b7156903ee535831b146a2a8c78792dd04ce0e5407d423381b629ac55180a915361cb44128a031972300c5058ba906361014728910b1a262a8440788130a2e008c13c8aaf1d1236d20cfd2dd19b2099a0a5c0db002229ac0548a9b0e5a20945018c03140a1bc418d8a351e1e0c548e7814b09a610ac8d88177057e33a414e92dc82ef2a0c65a8033155a05dc557888f185105deaaf8dd110e1052e06d801114d62a8c0548a9b0e5a20945018c03063628d4787831502ee2ab43e68aaf13b22a9c0a58a83196a04ec74a8871072a05843cf8a9f0eee20747c4414b95461cb44128a03180627645538a0d137632e419a8e07033e1a5434b84dd02962a84a688b750f1a08ca0a5c72d1bc230cc3dc814b12ad067e55185e929a22a848858aef013505de06d801114d62a8c0548a9b0e5a20945018c03140a0c6c42b803301262a0c0b58aaf11b227642f48889154e412ca68416b802654aa06dca6b01522a6c396882514162ea45028a1718221bc418d8a351e1e0c5431d8e271f3a02cc5bc8b33153a161c1fd91cf02d6036c0498aad187657ec16a82bf0a7e0c3c4098e0a81b702a4378863b14d6389c18d8a3501663c3c5bc8b330b0e473c1fd801115462a6c396882514162ea43e68aaf0c822a8400b85df16ea187414f89751dc2201a008ca6b154602a454d872d104a282c4b8831b146a3c3c55480db01662de459980110c763e742c38a9d07f649320b5c5e9013604be2ef8aa0802329ac18d8a3501522a6c55480db01662a8c273872d104a28344dd8a0b12e21bc47878315195635fc0b885e9025e0fec8e78439002235dc072858f0ae63a1404d81398bc62a82097ca6b01522a6c5518aa90e5a209450689bb19563c3c0f9831b141627c44b88d7f024a04bc0a580db1406300c3788a351b1a03ec04d826715420afc011816a825f139c0bb890d121e233400a92bd087636cc16387a9118d036e551872d104a28344dd8a031972282c5d48a9f1c4e39447ca904d19561ea43d381491b6502a63788a6b063628d45518f0f062a080c00d8a9f1c4e02a438e80170eaa2a845548513104a28145018a0d182232e44dd87930ace027406d85a5166a1f8473f85ac81b72a8c54e809b0dd902a67878a6b063628d41018315033e07440f180a9013a02bc01f8e27153e1bc455180db15522c845058a03175232e414990e5196102a60cf81d114d63c3c18d8a350406389c54f801b15460c5415d803b04de169454e80a915522c845058ba905262abc0118aa101361f8a054c2bb14d63c3c0cf81df09e60c6c51a8203153e006c18a803b04de169454e850b1c4e34fc5028a030152304465c8cb503ee2a0c1fd82bf08c20f546b485410bd2026c0358aa101ca2ddc0c1812f02721f3a054c315007609bc2d28a9d0a1628145018c11197207dc1fd846107aa35a42a085e9013601ac1678aa101ca238c0c1812f0d9202a455342bb833e3c3c0f1803f03a229ac18d8a350406389c54f86f1062a0aec55487271642282c5018ba918060b0c1498aaf00462a84186851305520afc5418cb50d824252149caa90e4e1bc47b9829285870e5494483a102d705ac55742bb9e1e29ac18d8a3504062a7c02b8aad1a7e281401982bb05830e8454142bb955a0c540198c5915050ad61ca83a10fee2a0a0cfca6b063628d418a8f0f056a006c1128eff033d0ad615a80b704061bc404e80af007e036e279807d1c4e2a7c7e580db0b4a2a7215ac01b1dfe089c1018e27153e2aa49ba90d7164200f445a8a03013a32e47e5856b153a0fec2d29044854b1d3c146849b09c50a760b684d3007d03ee78781e3062a02cc5bc8b3305362a942c38f032b5e03ec5578eb915410a6e0f3934b062220744d2842127364e3c2c3429395e236620a3c5e71541015e7878315063628d40578057154a079c690874908664d2c9d5831107f6207c557839502ca05b406fc499028e2a8202bc31b146a02bc01d83150526008c55080df00ae223c94493ab0a262a9c355830d03a22144364879f055235f2149c6f1063628d4057855b1c4e2a8c0a280391e1e0c5455781611536056c2d28a9d0a161b0469f9167140a280c5508f3b18062a0c0e483a1154e3db414941618e5a03ec2028a0319723e347a087b70f7223ca0adc755016e006c14d8aa304062a7c0b08e271a7e280c5068cb91376036c26d84f30d3600fc0b880af21ba056c0b740db80361d5406d846500760fec6d4826e85371d5405b801b01da13f4754889d1d8200fa149c2bf1b0e00fc1d0830c851b079c088876f1dfe435c72b428781662de45998def1d5a0f6c0f188b504ce0a1c147881d134a0f243bf405f8eaa02dc44b805e81571d245208c89079a207405542898b0e131c67a842684cf02cc192830e8447207436b81ef0daa05ea0b5d5ef296a21da09dc84f10e9026605988b4810b099c042813b1505021601186612b5e1f14133816b010a0a143bd847d123a078c4f74085ab5e1f14133816b013219dc3399493010a48ec2b8417ba94a0c4a042d5af0f8a19dc3398267292605ac29382890da6005c01186612b5e1f14133816b013219dc3399493010a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8cc1488db90c76055c1a18a93155d012e5548727146a0b3c54f8825140a282c50189711752300c65c8233052236e4138803f009619643278cb08097055c4a58a350096232400a84390fda32cc37d880d0d9a07443b693b504ee21cc557427182ae252c258804b1192005421c87ed191d012e04e88f111b602943d48279055e012c37d880d03a209c413b8311069a21cc54183a3155d08ce40985130dea32a43d28aae802f29ac18d8a351e1e013c00883150466005c16642cf87b607fa166c5ab003603b401f82cf059a2aba167caa9059e1f5ca1b42cf95520b3455781a71a790b365528aa90e4e27244cf4233802229ac18d8a350b560c54787801b01da013c5528aa907f602c454f846d07a60b3c1198475059a117c278803f03c6256cac386230a9e0b442ac881b2b524d0a23ac80f0a2615746cc8cb0859b0b3c1ea8a6b063628d4787801b00220fec11982cd15510b5e65a87ba859b013c55286c10e4e004453591ab0f1e0b3455690950c4632d44328b7315050b3e0278aa50d822aa40088a6b063628d418a8f0f059e013c552872707f602c44128a0b175228144e08a9f153a142c22d8093196a2a0c5f18aaf1ee61bdc0e8847507aa334c16b86ee88eb16ac00d845f09ee13c44ad8b7305250b3e0278aa50e4e3c3c0088a6b063628d41fd80b1153e2a7428585ab062a006c07682ab059e2a0c66983d508be1e3c3c084f709e22ab45538b73007e090414943d380223c3c0278aa514d60c6c51a8aa90b560fec0588a9f080e1c9c00686c108ea2a74412850b140a2704608879308f2116c80982af059a3a2c45886ef0f02128446983d5154e17dc36c8339067a0f4a23cc00d0d1a024c65a8e2d10ae2a0c5f18aaf0c12213436c8339067a0f4c1ea94c715ad11d600683eb02023024ac3446d816216ac39382a9057e2a0c65a86c108b616b43118d3c88b72a7c54e850b2129116618f8dbc81b31c9406c4457855a330a1c6c647071911562868b56818b3b9c0624451911e18ca126c85104990bde17f82f6851b19a4146444f8b761a2a226c5bb0d0d00262dd8008801716ec00544498b76122a21dc5bb090d10ce2dd848c822716ec089442b8b761a0220fc5e5154110762f08aa08833522455044038c2e2a821ffc61b15410fe630f8aa0820b0414550410b82162a821fac5d315410f9630c8aa0879311e455043c38c3a2a821dfc67715410e4e3338aa086e3198c550436d8cc22a821b5c61515410d8e3098aa086bb184455043598c1e2a821a9c48315410d3e3398aa0868b11d4550433d890a2a8219dc47d15410ce65bb8aa0866f149c55043338a422a82198c85701263a62197c8570126216a194c84d17ad048e423812281b3001406c4291885e0a42030c81f00c10c9e42b844886470be4aaf431d911e1e0a183c5a512010a3e1478f04860b148c6e342fb8a02141a022c59d0089008e0118c2c849b143412642f7860a250a179d38306710b9e4d28e4285ab1d0c5fb42d18202337a165c3211bcd03ae19080ea858f1b4c51142c5805e260a161c3db28d50aee1908c2e856b0b144bd42a58db2107214ec74f16150a6e36a939a85270afc5a0428d8a3e3ad2137c31f1235099e5bc8e1e848b1b4c55d42378b3a27d2119c59d176102de3aa80b6844f1b4c64b40a9864a02a2106c62b1eb507361628236834f22443a041778dae0bea0b6cd0d034d052e4f281cc825b4bd40e640fb9e1e083206dcf0d0125005e7878a6b063628d40088aa901b60a1c54f81e3009e2a9418a8017057e2a0c07d8aaf00462a841d48ced0686144c1888aad0c76027412289950ad9005e7878a6b063628d40088aa901b60a1c54f81e30036013c5528727062a4d745578f7306160e541408e4f044e005c71c8aa081f72aa43938f730d82300206dc0db07f6037e0278aa50e4e2ed455340db809e2a945538727176a3c3c0088a6b063628d40588a9f009e2a9455386c903c609a418a8b211406036c55780231542482c289810281b7300c20486c913b243dc32d855d126a255a058cb7916663ab2027ca6b063628d40088f0f062a015c0278a9a80af006c2d580ed00ad013e18a8f0f002229ac18d8a35009e2abc0548a9f03ce02c40578c2702da05949a583950742207c4d280db155234843a4843307f6037a06dc39511f6280c60190a921d22a9c9948aa081630c54787801114d60c6c51a804f155e02c45539519271202aa058c315063628d4054842f009e079c6908aa911f628145018cb901622a0c15f8eb719d24d2c096803f1c961fbc20f8bc329f502c654f81e7066a00cc556821b1cae0c444d2809d1cba43bc8998aa107f6184c88e91b6809f02a454f81e700462a84027920b0a262a0c1558cb5104a425450286c300662a9c6768aac80af079c00d82a480233c3c18a8a6b06362a8c51a8011154a079c02b8aa9010a2a6c47d8a03180632e40548a9f1c4e02c455780231542482c289910915060fec1558cb5203a19e455340b181522a7c0f3920d154e02c404e80af1cba46fc2b540b183ce4d2c18882bf072a04ec54140a981662de4599829a810b006c3a7828c80af3c3c5358011154a079c18d8a35062a34843a480ab01621f1c9c48a9f1c4e2abc3048c2700ae0ad4556401194d602a454d872d0de20c6c51a8f0f104a2814501895d1806004406d814b0466) (ReplayFast.packedGroup 6 0x10641b2447d8b2a0f6c599847d1c81121e3d689d6890b1b4c3e9847089071ddc19d803088470f9443242a790e20a9c34a42458cd2108c122857f03c22cca240c031020a107223fc35306e204ba23ec5951a5911e619d812e88eb1e943938b21180242546cc8a0b0a1e142c28884bf0c9a2ea411a447186a61dda236c105083d119e289884d228231ac75f917520322f9a22fc58b0ed6416420d8daf003a117c25584c90a050d0e31e8d80817b02f472a40f38bee03cc1a1853c88130d8c20444618d7a34ec186443988321072213c8971a6a41cc9448dfc879719b42b786b486d716141e5842686bb0d741b5803088230d8c64c4007934a001cb0e41e5934a52940f28f030b0d102e6c695e31f39050e134814288130ce409743d383ce1f921e7c51f1f250ea6104885e869b223c3e686651b450d0e3378986814700e40518ae6812b0e048bf8c5b012a0bc417a831f07350a0e59f897710961b0c5dc8471000a0ee46a186fd0e4a1db20aed38518fe1d240f3844b01760574141829b29490c761df834f007d0c1e36a8193294a094217ec16702250b3e0979563083d0b362b28e172c2a1072165c565094a375c865841d123a3bd40998e2a857737b4148c6d70daa009a145c5a518d109e636b951c840b1a9c642841c821337b461f86d704461b541a784190211059615f83811da5050615f851f165a02cc5938dec81df50c470c8ca910d203bc56d8add15c61c8442887870f124f343e68d4916d22b145b3863b070234fc6df8205151103bea188e1901de05940a0952a840b28141ee8204828332a428993cd0f9a351c31d85f30bd20be40a08acd150e2b243c48825212a281415882b312ba17044a28b528283351c6a487cd0282415c44785e90c7641cc654851303222092138c40707ba2112102c95d130a2f7415888e883230c8415b8a051406304465c8d530ace01ac04e8a01061e03941038dc082cb32a438e87210e6e4bdc3748b0715ea2ae415d801b279a223c6a38bd30c7a12ac56585e916ba1182077c055146a2a8c4128a0d1376280c65c8a0b175228143f58ca921ca442404f8aa70f0e1e24552863d02ea233c289910b0812101c4fb84e90f6222a40c891dc818b02e40628a6b02ca03ba0f5c06f20d905960b2953503970ea49b88039007a0adc65487d92926226441086d9294a3c44189828522fe1dec21d802d094e044c43282eb29c505969f88da7068619ac0e540ef818a02e453595872a6a002678182b71952369c004851f1d8a40ec8a394a529c61c342c3816525120e8c43e84cd022600ac681400999da369c15b8ca903d61f5c5b2887d220204c405d830d063e37040f88a19001a1b6c0d1877d087600b40c3800901dd07ae6768f03056e222c5c5928903d6206c5c78b330eee44dc11c84770062537448e41eb91164a245c582b72076208436c94a50b0e160420b84cd03622e7468182cb218e3b62062c01302b654aa05cca6b018a07ac94483a9040a2aa405c943684d34a243ed93830b5d0816228888f063a32dc1504201840a1e04100423f912223120f5c0c501722d84a9a40639baa018c18741938dae1b5415b832129f64d2c1bd4143a7063f9c445929f032600fa062d52b017329ac15b86d30fa21de405c926707523ca411f8143170502e63e886d3002602e40618da30746031462d81ca81871b4c3e88779022a004c15b8ca903d6072c41082f3079e030c94486ad08762444aa340c38da61f443bc8115056e133c9b98477181e4ab448e8a250056346205cc6d30fa21de408a8013056e09a49d280b9018600fc5c584cd181e4ab489b871b04be0bf417742698fa22244a6140a5896a144c206896512d225dc47b80a5207a17142e18851092211ca11ac40b12ca25a445681d7117508ce33e820d17662dcc5f54217995219f4106858b25120fdc4458f032b6208d4441843a83ff139c65585bd0d39056e4478c290f99055e289829081bf49c401f40698e8e0adc058830f06160bdc36a80691aa902c636b81ed1d5d0266009943080bf1cdc29d404f8e92079c5d7404b8b220f6c372803e802f481c14589ce800329ac008804f1e1e0c6c5528a35002e012c0008a9f050e07fc05982cf154e18ec335836d016e127442886c9155e2a6c1ca87af0e5a37e443c400180223c3c0278aa514d60c6c51a80170096085c18a855b01322a6c3aa801b178a16ac27e8467230a13542088edd02b6319c1ea805f155e000405880df060e4ae493f40df953a2cc442240b181622a7403e81f6800312c451a8bc5099a135427e87550ca202c454e850b0e420002058c5ab060e0d6493f40018cb628d402588251416280c5d48cb91a8615a455380010d7e1dda04cc0111e1e013c5528a6b063628d400b804b042e1cb43f5868d104a282c50189711752300c65c8099155e02c440788131d6209e4494865b1d123942058c72d1a2636e420081570002203449487b90ee61bea000c6f904f21db40008db4813332a40098513065a19d2025c3fb01622f142bd8a9e802f29ac18d8a35009e2a947878011002e2a6c02583fb080a02c454f404b802e2a6c0278aa515521c9c535831b146a085c7878011062a012c01e80df153e0264143839525122a9c6518aae81bf0c5453580111e1e085c18d804f154a005c54d804b04d22aa439380df104a282c5018ba91972)) (q (ReplayFast.packedGroup 6 0x15541f594f505ea0714a528be10b02538c20b81670899046e4328e4907ca17a4010800b171a03fc0b282b7296e2abc4148a03180632dc10482ed154e046c3a386c3109a28145018a0d12ba300c4dd8495026a2a7c4378513054e17144718341151904d68a088710c822b6208cc41f0aca1072005c16501fe2e3401080910232083401881bf10ca153400e8135039a09cc5018c03056e0f9428f800b104104d62c58135032e3bda0e6c9890e6504d62c5851f0836117c4c4874f0939046e2808aa28233008407f8165023221941f28e490c5615142a68549037e00741668aaf023620a45018c03197204d454f874708c63a3a08dc0ff0232008443285e907ca39240df8aaf0c5615142a68549003a0b340b281cd2ad20bb4416871d02364bda176ca05140625746018a9f0a26213424a8651072a17140788c62859b0adc77b8e77032d04d67138322823711740fc84f30891046601080ff02ca188c2ce8a2b1d9a01b44d982ed1df620b4051ca03180612949ca406d86660b3c166854e80433bbc036802110ca3cd431182b705e63b140db810e80db3bbc010932f10ca188c1048e491e6a151431683e50146046415b82f5144a3b1412e94a529c601b4089c2fd0226161c01d813480db0adc573829300da0a0208cce490a8a18ac31181b70aaa46446eb9501224634ba051c02110ca3cd42a28c1a80430084028d3cd2a69008677788651c92093c2a2862b07ca188c2f480ff02ca06fc712882d004246446f6811880430594432862301fe39240df8e25105a280c60182b7049e151431683e50bd200842aa82f5036e071408c8ded058a028c028850482332a8c557808985f228344dd8a03180619040ea8aa710e23dac0ba8a3480a30adc17a81c51bda0b149be80a30daa57641ca839f1fd6161c31d805118662aba028caf70c922bfa010c0ff02ca21943118e49037e38944168a031806093c2a283e50bd2014401089890017002c5518501155d002e2a482b70a8a18b41f281cd011255a417783cd182a160c9d182ff0016318a010c16510ca188c07f8e49037e3894416824f0a8a0f942f48ded155e2a8c17c8a0d1376280c6018c330c823f4c54d8a3515063e44010405182ca03fc712882d141a26ec5018cb914162ea4502895d059239e470c851d0a422a7c34b851321ca2a9c52e814910a2335c08d85c10b8a11ac02881191172345c8b045218c7a1904572451d98162e8a283cab71bd62bd2282c00b0db91406320832289ff1e247b744f59b9213a67e0887085f712a417d44a5954e2a7c8898aa8892b30cc8748ad8874b023c27f42f3856e0026179800883970adc28f8f1b07c100260e58008868b0adc2c58ec5228e346ca528417006e538c17e858085db070cae542e793fa00c216cc33b059d0896762914705e9087e33e83a517663c0c9e78f508343189c6734165862a0adc07f8501044a18ac0b287ff09de087c9e682d9034213b4ab48ec52a690b6610f82c90189087e0b2850105b20b9c106801f062a03fc3ff84ef0c5600b415b8865104213a41a2885f043e3be42ab83ed294a3a8ca7194f102250a0697e877a843f0adc176821f050255a41e884af0ffa200474843458a0218ac11283a885b303fc0b282d90ffd0b9e18a80ff02ca1ffc15b82250a0218ac27781a105ce129424a8395061a00b404e925100fa0b3c1a2892d0839129615b8e57269626243a782f6892b389c5418aaf154a32d4390941480fb389c54f8aa500fa3c4a173c62b036e13b44fe41a189ea06dc2a941658a0218ac11282b7062a32040478eef02ca13bc0e1855707da53eca71849501ca081c17341658a0218ac04784ff01fe089464081af02ca00bc15b831523ae38940d093cd01fa155c1ea84a509c22814a0289c10f2e2a9a07ec333260a0f5c187830b013a0e547898cc5122603f456144ff87de26020d0cc81056e023c18a89e90342208428082b7062a320401791d707360ccc982830f061602741ca8cc5155e4a245c79534844b140401782b7062a188ca828b8d07020894640808f0b4216fc673924b035e475c77d873f1e621564199830b07aa12941f79123072a197c0ce88b71c321bbc10c928d137d08965c683812a0a188c280802f005a03fc18a87ff09de011411281af1322155c12383d5094a54648d58aa70d7e448a112c501005a00bc18a80ff0ffe13bc022801f171a541415b90df003e069427f822503c644f2280c0ff056e0c5481f8eef05e20bbc0488031038e1ffa10ac803101208540c244ff803e069411444f585e2155c1f7903e89df147c080862709db077c6ea44e987ca147c15b831527aa007c4328381207e13a42ab8ef91bae0fb4a52812f061e078c18e44e9856e2644167821f079255a210fc1df043e12e2140c2b70a960fb44fe8ea303be087e187821f02d20a041d644e790ca0cec81f44e395362a0c39b884f2829138607f8c6d15351376104932e89af1b043d38bf889ab05648e344cb83da3752263c3330986419c20f841d094a4eca261c3330aa6155c35284a5025d130642686411bb10e760188e49073a154a1d3c67f1e0619f42c595b1074e524c1fb41f987d607e2253cdd70aad128e1a9812e893b1a8c2bf4221843e08843aa801e8937207436d86d91485126619d877c89271244773841889230cf45de448d8dae374a245c81d0db2) (ReplayFast.packedGroup 6 0x4f460e81a2827b091c10c94cd19ca4504a0040218c46007c2d0854f057e33240df839306e200fc1cf886516e60fb401381e92bd5007e12388251406300c65c801f00420ccc080930502672abc46a813d1d1e19443cf83fb1a9e35d2010c01f02ca091c00588251406300c3118021171a391c099855725762cdc3cf813d155d04ce0358132827b450454f4133955e007c54f81650042091c4128a031972281446a8e8f02662a6c2028aa4826732e4601800b17061b4ca7282a9075e2a7c2898e8f0ca245048778c5f130a0fec5358c6b0f3e1b1c61080a10c0628ba010c6230016108c0898e470716097c42f81cb0aae4ecc0104113827a04cc2ab8dd7083d007e0b28247001620945018c030226007c40d8101260a090c3bc879f22822aba00fc00b02ca044c19a8247104a280c6018a0512ba31c431190e302ea21941b48b73070a123c557884d046e007c03591ed1756481402081a50a9e375c254824b253a1ad431d8f8084970e543b1803b028a092c7b6831505ba205c54f884d1972300c74786512282317c95a8c6b090e25dc19441a58aee188c35886af0d4a0b3200fc00b02ca044c871862310ca2abc1c2855716e2375c7038247104a280c6018175034a0afc65c8237072a007ca71809d03a5007e6eb8e0725be0afc00f911706ae33fc3be879f1eda4504189821315b6082c21f423784ba0c6c11b42cd90ca0e145b990670a962eac3178c4908ee00fc165c3a102dd08de11b90e9109a301c56d417595023cdc53841138c46044c4324165848e002c4128a031972300c50281650596060a0b2c0a306660592051c247014620920b2c6230016217c352817502c90b2e165939528022134328914121de3a3c2898c6b0baa40641fe901301422d0a165c2cb14e10a8e1998101260a2abc874884d0ca243bc1ca8b9f05450b2e5408a79222629ea14ec62304ea1dac1f58027011a0834018851f039a1b6c11c877d0ef22ca421d836d1b5e1074a6f9458840f2fd425241cd85164c620e5cdd723221df20dfc3331c7e04ba0d1ce07004d068642681a10aa61cfc080865120950686432813d070648141fb41838c460ccc2a78b9b0303419c08c4175825e419c25341658666107408c93b28227188c5b984c71f090396199862307c20db4010d0670839002e0b280ff001640fc1c383890c56044c04783a5004232a49e682470cbe20b45028a03138232e415b8c81064206bc072809d02ea43945514175a60a36c42ab86bf1ce50396186830f0756475c0c1820701c90086005903f0c5603fc089924b074a02fc1c3838102ca2abc5418cb5153e2a6c39b882d1406300c0108aa31c4e321c74a8161072a0adc6408321154a4e148ec402181fe0594005903f0c56044c9258a9f074a2a6c39b882d1406300c1c08a83155e023c2d081a1004227f47988c51033a19440068a612bdd044e1648113018a002c089865f279a32a481f848f070203fc0b28a3515462a7c55488290e62282c5018a0d175232e44dd910921ca194ca9a80c3154a1b0432784070f260d0a08dcefb053a05e2089c00b207e0e0407f81650236044c1068175155e28d45518a83196a2a7c713882925a20e641cb8513140a280c68b8c5f12ba32e459f910921ca027c05090050772238c033c34100cd05d608d800b207e044c10683ef0c560e0407f81650666155c167833b079255a4a9f8aaf154e2a8c54f8aa5170e20a2089c11b001640fc247838101fe05940e581811052280c5068c031376044c54d8aaf154e28d45518a830e6e30cc32084c102ea1ecc27f41138a3e0adc1c4838120763b148a38821294a044ca7141818396147c0c082b7001640fc3158389070e0e0407f81651052282c5018ba91806073454d8aaf154e1cdc0df8395034655745528323289618ec0e89545083906fe27186a90c7606fc253812e83470e0481f8387056e073428f8821034618ac0df82230aae0c74165812e839b147c410862b06761b6c762812f294a0efc18e8281297e55ba0e5c11b001640fc315838101fe05940db89fd0312068c4148a03180632e454d8aaf146a2a8c5418cb5153e389c24a83970a26439462f88bd0141068e315833300da0b642a9418189ba046e15b800b207e18ac1c48387030208341f7859d008a046c4fe855910363b14a8282eb00c607b40d1893c83035414005838101fe05941238181105a282c5018ba9180632e40e58a9b155e28d45548a83196a2a7c8c784430a2643bc7478d1707fa02820e5c00b207e18ac1c083330042073416783c92ad254fca574181801640fc315824707120e0407f81650a3e16240e5854f1db60be42548181272a1ad431d84f484bb28ec8748a4a846f2c5c8748ade839b40fc315838106660cec1678020837f0b9473b406d866601b42a9411ba07e18ac1c4838707de167402284f713fa0ccc00684af0866133c01d8181046d008631584c3265d002e777800b004221943118e490c56151415b81bf1706007408d93cd05e620840cb822504ba0b340e681210a8e11920e6d1af099a0732166c503248e07363eb877a8237059407f88650c46002c15b8545170639240df82731406300c502895d1e6a18b41f285e900420d1454f8aaf0a26213432881350b821e7c234877b04ba0892028cc0f1d4d002e0288eef0042002c5c6886507ca39242a2811b0b16))) (q (q (ReplayFast.packedGroup 6 0x115c46f8fa9020502864268c6b146a2a7c0e98513117a404c0504021811a007c00580e101fe00444148a0318062a9c4268a6b140a270454d86c3026a1e7c076810d004202aa05ec12b1ed502ae39b85530aae06dc1ea86ef037602f419280aa80430234070801f001603fc00888291406300c54d873701da213453581350f3e0434035802105222194888882106d20aa434f40e181c204dc55740e187ca0234086801f0016217c4328e4702260e2c715825f04ca072c2ab854f059e06dc19e80e101c6009c36d87790fe608a4a20413781fe007c04683e500da06dc086800b002220a45028a031382300c09b855707aa375c08c812f02ce18ec3418ca10646134c52089ef1516496471286ee826f002c00f801107ca01b42a58137064629ac1488e35077504de1f28aed2b9a0aac1dd40df87ca21347248383003e002c0088bf5026a12543cf839517b1023655780ff011a0f9472483830bd2007c005801117ea12541ca884d026a21bc4148a0512ba2a7c28985c501e22e22046c10d003e002c046886516e60e1407f8133085600444148a031972037c57f8ac315ca442c8718b0881bf00444148a03180604cc4268495026a0e543cf8ee7027a2dbc09b85530aae06dc6eb84a919fe55cc12083570852538c26c80de826f3b9c0138136827b1b647494137836e04dc83391ed1756153c0b78dd7095233fcab98241085250ea099c33b083e0396249810b25f9023607f8aaf0016007c00888291406300c5058ba9140a2704046842b109a04d424a879f10de0e5409985530aae06dc1ea8dd7017e21941b48b7307da12a40b2851d1c3203940e085d1027a1cdc37782d3154e2ce425d8ada82cb0afc6f686d7096653ec18981ef0e1e50ea099c01f001600444148a031806023424a884d026a21bc5058ba900d604cc05f886506d20aec28e81c1027904ce035801f001600444148a031806023424a8395109a04d4437827b0f3e282c5d48a0512ba31c419a81b720ce153c15f836106d22dcc1c283ed240a2eac3538041007a5284763851d01ca070455382dd0eca205c78c408d803e0434046886516e604cc2a98557036e375c08c8b71095204bc1a88355021610648048c851942353c0b291a7030a201a0b2c325097104ce00f886506d2002c0358133017e05946eb8119025e042c31d8c85007e12c415d813d81aa00444148a031972300c5028c710c123764635928f154e0b744ec8817055e2b6c75f813c82cb04cc008882914162ea4501854f2772038c15d9463072a0c440e8816501aa33aa0b2c94d284621bc39b91dc827b36d42b34133836e419c08c854e811b041408c85570a9e02340db410d803e002c5578209021a04f41f28e490266218412f80ff109a00445fa8135092a1e7c43787790da635d2099c133040104f600f83a882670044103410d803e08242bb4021909a008454f401f8c46313400f40ed9052280c60180a30645039653c8a6d14e229dc2898651244902f652b880b1671028e3288a9e803f291c00f4021800220a45018cb9180628146388513146a19448778c5f153622f46358a6b2256028200fc01f004202cc31185890a3e153c59683c1134a3b6c5fd803f07c2009c0f4830f062a57ac1cf8f9b033e002c051829d05f208ac0768aae8147327c0ce82911689008600f83e10b12147c76d929d00160394311854f0042028c76f85ad07d600fc099863b01fe2abc000884d01da2eaca52802b021a05e405e4133887a15fa086c41b02ee1b5c4b58d4e81db147c5f7858102f218ec05ec827180a35d2051c00b003e0f842c4851f1db64a7401080e50c46153c17d86b50c760f6c07f82470016147c557884d000213d44138dd914061e7c6018cff1aea0a14031cb8305362692010c3e120ce188c2c4851f0a9e3b6c15f813d1bda0bec1e391910d6a00b41ed9205175607741cf862f1cce1b7200fc0ff0016059408083331036007c311930500c602f4557859d11aa194401080a302f235d451488bf104e043418a801b097203b4225828f2925028e32885ad03da05d40428f0f28563764501879f180644cc38a90e90882028a010c65111aa008205ec06302ca4c140058101066602f44148a03180632e4099406382ca007c0318aaf260a002c080833310361674311884d0ca2060c8258243145222fc0d1810d00360c940768ce907bd068e00581ed08f60216192808483071944426859d004300840bc94cd00023762010c5ad004228a445f8175104e50ac18a808482eb1c7477d8325016100860f685ad004245042ac879f1a9e110438a406382ca4c1408083330c46007c2ce85ad00162abc05e88291406300c4268651209602f403181792bbd02f618a84ed1e1d018e006881b03da018c109874f07a600e41cf80bc82cb03fc00f813d0c4616742a783eb173616b45578165011a009c02295351706219436d8239132224f40d64165801623540ba818317062a7c32881648307129451488bf000220a20bac8d51736002c8338623030610745c1863b02cb35d451488bf03f504f6311859d0a9e0fbc98c401f803e03fa051c3951e01007e123801f0666040498288251406300c65c82a302650086328884d288a3ce4874401f803e1684311800b1992153c0468dd700420b3c05188651c8e0e2c12f81ca8043188c00f85a10a9e375c66480210576) (ReplayFast.packedGroup 6 0x3fc00f8003262632a454f8a9b1c4e2aa40ab8aa521c650da001caaf004210bc005801f005603fc199884d07ae040440f8011260a000c41489ef1406300c65c88751e260e540ef9106805703fc01580210016007c008804d009e028c5358a8313de018c51488bf104e3454390806c80c72a0c1558aa3109a162c438879f00c62a947b987210d8228546c5406397de36bc20d8fed273202ec6a78d1f089a529400e8ebc809f00ac46a806300420134005801f002200ac0278a29117e209c5358a831a2a1c844f7806d946a02b4552404f863a18ec1f2876b07d6162c2a9806d10ea0e5468d85ad009e40ec2be93c1000d018e010804d07ca162c2a9800b083a3e6c833404d8016007c008802b004210bc4148a051406300c65c804d109a29ac24a8135154609ec5418a9f05560e6488485132032261446f86c112ce0ef2026c02b11aa002c00f801110522814638802b1406300c1f28e2714d6008465c804d10ea013c55286c110ca0da464e8a83153e0aac78b82d71c2a1c0428b81b51159013e5c189a5067a07e2026c01f00160be4713887510e20c8c1ca879f15062a7c7e089ef148236ac714402b955e002c00f8021085e0cd401583d701fe000e199884d020206242848011260a20a45028a0312ba300c65c8c5f18d621d44388ebf1d1e3c4c59f88df000622b44b3804d081a1bcc4c2402b955e03fc005801f00222fd4027808d0c820084031820d16e6162c426800b186621c41ca879f00562f640e681a0805708345b9858b00160afc6f6835f03560fdc01580890dba2cec182408d803e2a8a044ceeb17dd018e027884d0016007c0088021085e10ac4148a031806125409a8aa300c615dc06f8209039a06844328b73070a0fbc27c8187059a155a031c829140632e46018a0512ba0cd40318a9f04f621bc65c8c0312ba21342898e8f09aa317c46f8967000645d437990131081000e00183b91e31018e13d886f14e229e40e487b3109a144c233800308de3c62027c021003e002c1f28063039a013c2c5876b0302154a027c01f0042018c0058011009e20a415f8089072a4ffa044c06307ca002c2118b73070a0fbc145855720ce4814102406387ca15dc104886502662dca027c3e5001621941c18b7307de125a010c00b003e008455780ff0666213428f810100224c144148a03180632e409a8e8f0f3e2a6c1fd84051a9e2a92013cebf12ad008655780ff009e213401380210016007c42b801101462a8c5358a831536138439b82ab2a1a28145018a0d0982138c6388c0313761e7c7c880890ec6018c6ba8c470fd6266c977879c80c7079c03140898732280c6018a0518e21304a8682ab109a13a41918aa7142a02a43c48e15017a0222027c0ff1536002c00f80110042009c1f2808d009e18ec18e8a83196a138c39b89ef1bb20e540f1879f05322194089838a809f002c00f8011063a18ec1f282f900da15d42b988291406300c191887510e20e543cf8ec6804f009c55740379bda1b5c070402781fe00dc00f85770412009c42680210ab6002c008804f0b1e0284055871d0e42033c3df89ad12d902ae2bb88271bb2280c3cf8c031dce21d4465839510ba2f62050c58f1dd1013e005801f002200dc2bb8209004e213419a8021105228145018a0d18e2257460189bb015631ac43a887120960e543cf8beb06d22dcc42e848f027a2dbc0208aa3012e0c4c18682130422082c15388070be2136c254869b0aae05340358a6b22560b8c0de88b9119e241c46d80f9097a092201bc0ff0016007c0088bf5004200dc2c780ab004e213443a83951bda3e74596814127d100de055800b003e0044013884d004220a45018c0310ea21c41ca804f1bda00dc07690671536002c00f8011105221345018c0310ea31ac19a873714d6038c6f682bf109a002c00f80111052280c6018875072a154c0508575061a0c4c0f3821281db0afc1b381ab27461a9c01e844c806f0084005801f004e02ac42680111052280c601887110ea0e540278ded057e31ac19a8c3f251e174439b80370142038e2f488fe81432134005801f002220a45018c0310e21afc43a8395140a25742ab83d5078e46ac36e81b5037a2a9c3b281ab1fea092201bc2bf20ce00dc1b381ab0d4d013e60585dd01420afc6f68c3f0dae1a9c36a81672bb200fc186804f042503866f68c3f0daa0e7c1d094a526fd02ae00f8027014719045514037857e419c01e839f0fbe088c8d883851756161a013caaf003e008400583e5011a0efc18e8037004e03fa01bc3e50aee09041048281006b0cec98c40278c12002c00f802107ca02341a7802704ea154c2ab85751bae11b45b88036804f00841f28035079e21945b983ed004e09e420540358016007c1f2808d0c7600444148a03180621d41ca831d069e419c08c841f0a9e15d415f8ded02124f0401a83d1000d028660582231bd902360df841d025e163c8338dd704c5008655780ff021a0084070884d011a007c005801114d620a45028a03141a31c46018cb9137604d424a8a9b04f621bc5518f910142285416d82df06d2049c43285e91c923f4c0ea824f1165028615488171b2e0aac5c1942e80430384426808d003e002c29980ff002229ac4148a05140628346388c03197226ec0518135154e31ac3d98a9b0d861e2401085e9014202fc5518f9103aa)) (q (ReplayFast.packedGroup 6 0x9ea128482804303fc19a95350d1a000c42b8a9d15522a7c398850b104a28145058a03182231c45d48c031972009c8a0802108222a940008a6b0d821e4c9ef8d51011a2ff40408e2d036a26ac745408d8a1621cc75f8b96804f000c54e8aa90e6220945018cb91806142c19a8f730f561eb4010884d004e43a2044c49f094235a2032c7311551013615c804c80bf01e4719403580be03fa010c6d306c6008401a839306e24a54241803f070a041412087df0efe0cf45b7405f80be2aba027c36309ce013a031c38116a9017ea9a8a9b00062a7455488fb1406300c39e868d10ae0f8c056806301122a0c221839900be21c404680cf153e2a0c1cc88fb1406300c2218a0b17521cf434683b700ca135c552408d91f6280c601844307c61cf4064405f87322aa40018a9d11f6280c42b868d015a0f8c5028c111ee61eac437848700862a7c03280a10a1a03cc3c98f6e808732e428588bd1f96017c68b80428113018c1ca88570d1a000c54e8aa9015a0f8c47d8a031972300c5058ba912e21cf419a82bf1d4218a464c800114d60224438808d0c76056406e8957153e09dc0698c8b0a1a2a9454a80bd01bd022619a8aa900062a743cf8f730f561eb4369895701121de4580850d04822a7c54a83db01bf30c451a40cf8a1a033a06ed141268e0084552406390ae1a340018a9d155202b41f188fb1406300c39e80dd10e6319443a8f730f5a018c0328a9e80c7143432b8062815b23ec5028c110e7a213405640dd80062a741f18aa911f6280c65c8c03140a304439e868d10ae142c8c790e9298e02b44398ebf0f5a3c92069c62906da0cdc027841d0676041401840bd8faa1f4c230803f19c2084c05d8d1c80cb0db41b18337009e107481d8b83067a019201ac7d50fa602f401a40c98a160322067d4c70caa3c92064d18f00c502f61c9803e815b38b440783e3172a531c3058793127d00861b186d3006a4a5401040358faa1f4c01f810b006a04e2055c84f153102862868f4c81134a54010839306e2423401f402186c6022419d833d16e600c4010810511d502366ec84b7097e4a6a044cbc3081101d61b18035009d018ea638f2480c3143432a8f6f0bee308a027c36d06c60cdc097404d939e0252010c3390871007e5b0928909e633c2005c2ad13fd000e07f804f0016007c0088021000629ac654853315062a8c5528cb505561c84360882701ba28145058a0d02b631c44a586cb130a2ea44dd8aa925de54d43b18061153607fc3c884d700c6075c22b81730099018e1558fa911d224c46bd88d280c3147c81d858b00c2085c20987d90a51018628f8ca9041a162c33e806108760fdc1d395b10b0249dc01f40618cfa32a4106843b0b16147c36d8821035201843bf83fb1dc1013e001804f0fa2002c00f8011004229ac6548075105228145018c7112ba32e45418a9f1546389c65a82ab0a26018c8849013130a04041fd86c517060454301846914a2172c2e0898b0bda23a2027c003009e01d628f806d82864e0c13489a5111610840fa404f80420be4005801f0022000c4148a05140632e4027800d0dae5394284930500c62eb47b14063801a269436b8ca9221243941fd809d019201b2027c1010016007c010800314d632a4027888f0f9a310c3e3928909a60c0c12d8a9f002220a450282f90a2626141558a82809f5004005801f002220a45018021000629ac654851315062a9c36182d68043018c02780210202147c40f881b0006007c03a8243001a4c4c00583a31dce094c10e8b650fae2dcc0b1842d07de381c189830d248e077c10981971ecd01d6121921c80db07b41f8404f809e03fa02cc7ef1785013e0108101009e090c00f80032626091c40d800b1952004498288271416280c5d48cb900da44241fd8059153637ac552406d84862e642834059a03a1f440f0819d0e25013e07f804f003e008428f80032626091c00580110332209a027c0ff0016007c00880032626091c4138a03197200849828101286e32a457c90e5013a0e8c72a402180060084027820d0b1619f45b98bb300b215dc119903510f62d942bf841301a501661068b730cfa162c9898ca9073a112410f8b6f07d6104c344404f80064c4c00580212a6a013c2c7855b0aee40d44658e490c5a18ac42e823b00b2072c5d982a505a1013e1d18ded057e40d404b8ec51eda0c4c10981e303ca3c0c0738b8a809b146c36088df19263ea403a912a804303fc0108a9e805706d48d5402180064c4c01081790016007c0088829009e2034026802b154632a45018cb921ca02742898563141a26ec5058ba900da0afc1d183131b7640ec18681f1064a2a943278793080e28d43298791068501b6001804f0f2a32a2010c0031952013c4288811101a013400f800b002220a45018cb914d6008455190e5013a28148718731057e0e8c714830d0426297c2d28fa0809f000c027801f001600444148a05009a29ac0158aa31952280c65c90e5013a144c2b18a0d1376404c03182bf07460c4c81d8ec503a20104552840727be22b445489590be22afa031c003262654d2027c01f001600444148a031972000c65485130056158c53580211546439404e8a0512ba10bc3d190e3057e013c12d9010809f1bc465482bf1bda0e8c72a86d50d4e01040788f3f0b9501360019313155100ae00f8e268043) (ReplayFast.packedGroup 6 0x31ac54e8aa3154e026c1268b930d2a07545a7407180c2028455380711549028603180190142138469b882901462942050caa70d86182400c8aa300062a7403080630fd628145018a0d180626ec324887118d60e543cf87b300862a7c05480a1002227bc05381e70e6e4d9454d4043980631ac65c8c110a163afc80181f7130a3ccc59f895705660ac40218db507622d3c060869a81530cdc030884b0c9221c41ca879f01920c740f782230536383477e40a1866e0adc050882104460c72051c31501560042030c0190146000c030864b0c9a02a470c8a9d0c122a9c55287af0e4234fc6008a051416280c46e8ba91806512c35482771f7a255c141833f045a39b2056d207016607444ef8586815302b419b80610c9618ec00c8003153a182455386c3017a00444148a051406237460180a91bea00dc06481031e2e143c96540a9953a00444148a03140a31c45358aa70d861934325863b0f6a2cfc01b80c9020654341558ffb015206d499940c9806e2a0a05ec3370032000c05040ad8032389a055c1e700d10286a9f82b7060e208204ec3c308f1018e03180fe811b106c6a78df280c7018c00c8209155e000c42b8179153a2a8c5548f73154a20948b38a051416280c00e8c711752300c0088a6b191602346ec95ef10ee203c5fe8277297606d40dd90c8811b16d44128a050f26282c5d48c8b1406300c4f88c7118221b04325864d011a203c4278bfd2a6206d47928dcd04d61a3a046c64d0c9621cc23a82770556255a031c0612a6a1b4c3b1801904122abc0018857153a2aa43988825140a282c5018c1118e225c460180631bc200740088a6b013a0234438884f04ae2ff454d81bb0ff22942046c019155e000c0308a9d15521cc40318de110ae54d43b18209003a0044535809d066e1b4c31d864b01422a0c04683010faa1f4c69d825081431cc44128a031806110c053409d8e6220945018cb91806282c4b88a0518e230447138a9f10e221dc801884f04ae2ff41ca809d153606ec7148a5080c7018400c8003153a2aa439888251406300ca9a86d304122abc3cf87ab0f5a02840318011014e2a0c046884d0bd623fc61940a794d62a744128a0318062814638884f1d2a54341558fc91c6e02a47e881bd2665018e0508aa900322abc3d5806100062a7439888251406300c502895d2a6a082442f80db00c600742f48a830c8214346198bdd0b8236fc78b8d1701ee0ecc45640a19552006455787ad0f561e7c0308003153a1cc44128a0d1376280c65c8c03141623045028c71182254d436986f10412215c7138a9f0a1607dc8a683fb22661c4c0e881e7033a294421780a10022029c535906b03762ff40fe8ebf052a22ca050c50b104a28344dd8a031972300c42f80db003a17a475f836f06ea247a046d29509060fe41c2886680c30064551401d90c2217c1e1903e803303fc5578019003a021ca82889d00c24c240558aa5150629ac00087210d824acc1558a05037230446388e371e7606f40dd8fc90a1a142c7dd88cf14a20d8c54f84a1050e0db4ad18de880c30064030801c810f000c54e405f8f0e1e247e48d2a804b0abc83688ab0ddd007655780190006017c70c8025003a2a745538aa50a1a1c84a82800102062f7a042c00b11a501d63908ada80cf14342fb9528804b009400c405f8032000c98482f9004a017c27d8067153a2a9c5358a8300022a6c36182ab13c1017e00c802526120be40018067153a2a9c5358a8300022a7c28686c302060aac3288a0319ae1bac043865d14a201e41fd805f1535019ea82801880c31efc3698779113a217c1a3886080bf2f1451a404f8e921da2026c6c3159900d60858393083900961b18c50803b4c2400cc0ff006a54d400c80670ab610bc0018aa9004a0c5454e8aaf0002017c0278aa51ee6007454186c10a1a21344128d99180242545028a0b097e195c15988af17520f7411a401d80be164402680851c960e7c1ed858506120072012caa9006a54d400c80670b22156c3468003104e282c5018ba918062a74557805f154a3dcc360899f19161e4c1fd8075150602ac22195ef10e63ac431d83990b0a0edc79280b3004a018451a4075904e280c601833500ea21342ed887310e205645cb4081866e0db42bf405f80be02043ea83da8103017c1708a6680bf1b4c040401d8b22013402f8085240e0e7c0cb801d0fce13c42324085809a02141cf83da810b0afc02683a1073e00fc09f84f1082e02cc17f84d900960e3c09040818836353c7948b3307b62d22033c5910e3a05e477d841b0da609145978d2880330064557405f87022d2cae54019803203fa010c6d30e9e079c0888eae803300840559535006a000c0338a9d15522a7c541850b0e6220945058a031752300c65c8c531a2e4504438887308863afc31d839511b6006455286c1191e4104159845a803323241b18003153a2aa43988825141a23f4040805f00020064053405f8faa1f4c01f889f02620ce472a911709ce04e200cc42f03e602149c28e29003228d402f8a6a80cf1e7c01080ab2a6a00d42178003153a2aa454f8a831ee6142c3d287ab0f5a1cc44128a03180632e475f88db117625a4033808195521b4c3008081014d019e4128a031972300c502895d153e2a74285865121d23a3c1de840d08b60ee403340818da60d8c0138117157d)))) (q (q (q (ReplayFast.packedGroup 6 0x2fc01b8a051a4e0214043c36d066e37ba042c00314fe02fc69387bf00f2019e2428491084a26946a7806680f31efc36987471dc631d420a81ed134a019e19c8b8280bf349c502405786da0cdc2c040439c361d1c7f69389132500de41288291a6e1cdc18a8a4d00ae29b200cc0ff0032004c00e8ca9065a004c535850d2862000c030825514922a5c18d807905561baa00cc01901fd00760018e7a8033000c0218019003a28e45698d15140a1e140198acd00c62a1a00ec4fb006e348400e8e251056281403189c100be00cc92c8a4f14662a146ff8f4280c71efc3698d2121c64a5459981cf03da0d6a02fc00314922b0418b8a64806f13ec033943100c2000c5878a49169a2b0418d80790e6e197402f8a05152e30442a084550a120db401b40198006010c27d855b0de21a343f58a7f14de28c4536873707c6209450589710f32018c69086d30f7e293400c82d5218a0fec25a897f1e52353c4b18823081e0ebca52404381fe2a7403e8a6b155e00044148a051a4201b4019821300861efc36987471dc631d4933841503da0b1c4d280b505820c3203ed43100db000c5564043800601847d88e25187200744128a031972300c50588c1140a3044021814f0f36181468881bb119e3afc62f826d11b5019e0018ed480c7000c92e40618006024a02fc6c3105628146388e3700be3cea021c0cd037637fa020c84d026900be00b8dc1240d007e19b831d003d00b62f4841c8047194c4ab401f89461074085803e803b13ac07d4019946229347f08a6c80131434752400381fe00240118011003229ac654800310ae00744148a05140630446388cb9010e14340338aa301362a94799883f0a7a007c3608b5107ba2aa416b8793010a254200fc019001229ac6088ca900ce1434009815b0f9a38641a6863b05f226141558bad055e365c54785eb172609c478f401d810e000c00c8009004600445358ca9003a223c00984510f2a007c712882b140a304403380a1154d007601686f1002229ac6548829140a280c5068c1112ba32e44dd95350fa22a8c04d8a3d17262a6c0468e27153e1a5c00e90e4805b21a4284806d16d1009e03982df0dc21b9a011c0ff003200240008a91004e05e44158019001229ac6768be31c020aac0138e1915220be46548003140a261428694028013002407f401d829217ac29e853f0c7a44248728d6506ea10d421880a480130adc00c802f0012018c030801919521434021802f002600b400e8a05182214fc50689bb140632e44ae80231b76010404a88551c4e2a7c03e869717ba0dd463940958a1a2814608853f141a26ec5018cb9151218f466a837502e206445194063805a2a8a030c043004600b400c802f00261d8c1648ca910d2000c5648acf02da2a1c4128a05140628344ae89bb018a137c65c885516d22b1468b863d2212329c34a85c101ee13941dc8f2e808700b400c8ca90006026a020c0190046030a017c019005a54d40ad82c9017203ba011c2b70032000c1c083a300460252016c65f0031009e0d3823f0fb64a2200ec4530236209200cc0ff155e007403180610ec61fac00c8003153a2a8c04d802722ce34dc5528d2114a1009e320850d109a28145018a0d03aa30444ae8c0324c226ec054853d0b8231ac77883b31855007607f806100c6006400180bd153a2abc5518a83109e03045528d3f1406300c74a8d39003a004453582ab01590076001801900c6018405e8a8301822a943608d3f14162ea43908aaf109e280c6018eb1141a26ec5028aa3153a1fac15b8027062a00741ca802d10e2010c3cf8a9f0922028c75187fe805b0e5443790d2803b009c18a82b700c2007400c8063017a2a0c0608aa51a7e280c6018a0b17521c84557884f10e650543cf863b1c4e027405183f9078621745a387fe804f0adc0318061017a2a0c55780191546000c0608aa51a7e280c6018e951a721b045058ba90e42213c75888df12ce2cfc50689bb140a304454e87eb005a0e54017887100861e7c54f8491066e028c3428a35294a550c1868313063e07445288c8d01560fec7fd8587014e009a017c395056e389c43780c8805b0adc001801900c6018405e8a8301822a943608d3f14162ea43908aaf109e280c6018eb115463a5454e8873282a1e7c31d8e270922027419b80a30bd20fe41e186850062529402085870b020a241fd81b11a1253bc0e88807183e0984528818b07ba3e5a013c91d067600bc05e802726a20a143bd4027923a0cec017802d056e124401393510db605ec64240c9a7be0cdc0e8868510420c4c36c94a4813b2474016809d1036009a060c7bf0da634843bb89ef0676227c1fa891c817b039405e83c3067604cc7038338817b18bc15f8b7311d60d841b28339074208ec01f803106a60fe423640ad8d821c844148a03180628149008e3721464252055c0d9036633ba054c5fb17e1018603080fe814f17a41fc83c30a7a14fc018824f03d501860308aae81432b1c3c48c110d8638dc05040a3866e02b400b831c81433eec4c282af20da1504169940480e314442878a0b175228144e088cf225a258c7dd8bd101b1018600c800300e2018454e8aa3013614348b388251a6e2a944148a51002202846198a291c0a1ba429e40a1872a4e12030c071109a018403187eb0032000c5028a03141a30444ae8c031376) (ReplayFast.packedGroup 6 0x762019c003158100ae0018638805301841a4402780c20d2a00ac003072100461998359025d002e0018027001601340018aad005600440059431167a01846548721104e281450b86c114162ea42f787990f1e567c42d812306d22b7c15f8ba70f3e2d9457491dc8023000c0b5800b8006561c0138aa5005600445578a6b00062ab40308721104e280c6018a0b17521b047588a0d13761fac299879b0f3200a400c814d00160054326869b153e01cc068400b805214cc28f800a80531c844138a05142e0cc4551400b954601840018721104e281436089c10f361e64014897d11ae24cc46988ed1406300c5058ba90032233c01980791d622574638864d1bb221d44ec8aa715061e7c1ca81510462412c15f800b0146029c52880e500ee0d8481680f5003d002e030800300662a0c15f8985014a002c07283af15fa452a053c0610a3217bc23985c68147205c61080a31869029603085ef1135028e0dd85cd1352214c1da88a8802b1b04390801515b1028618e809d86a6051a031c403026500ae015805f91ea01b2015c07b00550136583921f00060264583402b80da00ac47a4015802a017c40b804c802b1e3c3cc879b002900ae036802b0022027455780610e42209c5018c03140a018c199835914d600cc3c28a83154e00d4072841d083e18ec1b8833d10ea00fc5b7844480c7018439088271406300c5058ba90d823ac45028a170f3632e404d8a6b15061e140318e97154e2a7c70981450cae4bf48258077058502760138aa48137018439088271406300c5058ba9005a0dcc708402d80c21e6c39086c11d621e647098f6f220500ae557806d14d601f447a802704e6281497b8a031806282c5d488c100222a940158a510006162428f879900f21fac50b879b006627040dd89a907aa2a0c016801916be051449b92fd052e3b9c0fe82c303a20e7c06b855480571e643f5879b0d1a14cc52881bb1d3e2a7c00ac6c1002a00ac026406380c21b042898985055e018a011c02321d1009e04d809d004e0264554409d804e000c0b58b1481371e3c036402780da1e3c0134085890a2eda013caa9004e021204ad4310da61efc3bc877701261d1c939886d0ed1024e3bc8551100a09f4150408580da004419994310da61efc24894e4804f01b401380851551023656f808980c232e460185130ca2450462f8ebf18d6342a032ccb91806144c03284d521d1009e5578a6b002214cc03694310f32022477d87391c4a1b7c414807f14ae1efc3698123004e296a044c6f100c21e6c3cc8827140a285c74b88d312be235c49c89231406300c50588c118e2270452881bb04da0a5c0fe81db000a115c3638ef31a610216690943080cb300c01290a1228100de3df86d3004f13f43a38534804b018465c8c030a2643a48a08ebf080209ec685401180060044117800300223994008802500da01940008026804b000c0089264803301844fd401181fe2a7400c8011004a29ac03680270e6e2a6a013c829140a3044638879b006e205401340258032004454e8019105228146388c1114d60214036879b004a009c02a8036810b018400c8829140a31c46088a6b00da1e6ca18807f010a009c9788a9e810b01840018829140a304403f8a1723861e6c15682af20da571201bc061006e20a2012c061000620a45028a1723861e6c6088815102e0ab4157802520da1c84ae3853c804f204c36386c50c0a009a03dc01300f9006600c80fe80f301843dc8916804b01844e08c11142e38dc4c2879b23860092016c0611d2e0ddc1b68337187a0394016401580c21c844128a0b1752280c60191f11d621e6c4b88405009a145428b8c8d102e01cc70988db086e3e5c02f88c906360052039c0610cb650540aa8e508033006454e406380c2404c8f88a170f361e64019895d0ca23a5c87488cf1c263c6445483b924c500ae28a85170055017e0308377187a04a44d7402b8052233c4b088a907ce00aa026c0610e4220945058ba91406300c8f88eb1140a1e6c65c8c71212a404c75f82af2082384c2b488c31b6a06ec18c90fe80870cdc1b6859109fa1ad4af4841c803329ac000801900da01540214037940a38dc01b404380c2209c5028e37154a1b0401bc0610f3630e43cc88cf1f764254157906d202a46aa00ec05f1049006607f8061003200746548a6b00260cb444b800114fa00dc558804d150e1cdc1558b39229e2b1201bc01d14fa29ac000832d002632a4286809900062c3c12a8a97158224d4501865c803b000c01b8ad315aa29bc0008019003a20a45028033150e010c0318ac4808700044148a051a42280c65c8c031416230405f80851562000c030873715a629bc3cd8c7114aa51843cc8e9f04da115c4678d3308023afc46d4037806e000400c8079008601f403d8e2510562814039803318e22704021807b00c62a1492c95f7140d01ce001806118e230444e08ac11c6e01ca03dc7bf0e92089c246847c80e7000c53293f90d9e2f447f283d9204a128412c807280f301ec000807900fa00646908e25105628143df80bf1a4e019a03cc07b00fa006405f8d2100f2017c82f407b800600dc000807d163a2b8ca7b80030ec61fac690812d14ca4fe44158a05140627046088c7119720214560910f17a201ec8a8808904b23e9a042c7bf0da601e44858ee2806f000c53f807d0032)) (q (ReplayFast.packedGroup 6 0x2a46a9860511a6011c8d14017802250c400ac0010006039463183950742018401f863b013900460008825140a285c001836922ee035c19385e9026500366088a170095000e03688f50132000c02f4005800212ac254823c800700040138315000a005c00c80030ffe00540368193017e2abc15b800d1c4a0044a1887bf08e2341410d817d015e0c3c02481ed0922431a006c00103260adc18a87470b561664058817d015e03a4863841518ae01f2001c001002e009c18a8005003201b454f8aaf0ffe0adc016808f1dde32044f480b5000600340f6806901fa0fcc11e402d94a22a8c54e838d1a6d006600082b70e92027c0f3938518fe112c91681690106064c951401780020adc0028027062a00643ff8f89002e481c2258e4503da2ccc0598c41018900660ae80008023001437887eb017a20945028a03142e03c46938ac5156201940124005804e0c5407b80050ffe2abc0088a9f002a01b455292f7104a28145018c030156285c6088a83153a1e6c69c80f30f320374459401580020adc0478eef190216844f480b504ca000c0cd93610062010c199817f09fa0c2c35a80391c89004600082b7005e005c4e780b30b2a280417783db075a057c86e85810b0a022c05a803b088e028c1e5400580da00440028aa5155e1c844128a051416280c5d48c031822285c5418a9f153a1e6c07980dd00310016552872101ee2abc5528011002a2a940f9882514162ea40168a9b01ea20945018c0314162ea4502894b142e27045418a9d0d822f443cc879b00de3a3400c89191ede00140c6806102a64caa016c0570b222a9cb01808080232a9439080f7155e2a940088015904a28145058a03142e2ea4601802d150500460008027062a005415b85bf06b2011454d88251406300c50589710d1a1fac0138a83153e28d469c80f30f0a02ac2028437154e031c008863b1ca1011600084ef056e16fc2ce8a2b0c4a077c0e18045053e088200ac00109de0adc2df85891db6189407d82ef002a0a7c11081df03c60b0a01bc05b0001002e00e8acb158a2ac4328800a804f01b4a1888f500262abc01b806700ba0304712882714061fac3b180270de2022202ec067006e03047128827140a01dc05e8a0318221e6c54e805d1a4d02f65428ecb150d01de0098037004e348405e8077155d02f6000851f0f7e1b4c2c4828d1db652342108f49021d01de01b8e25104e1fac03380270de201dc551402595622b540128ac480cf019c47a40a586660292033c0270f7e02f401b8066812b013404a40c58002273c90381ed16fa431ca7840c19a42009a05ec001004e0cdc3df86d30922396a010c001063e008205cc78f018100de01b88f4811b023458b40a5913e000201ec0010672070c65d4039807a00e4227408981122a7a04dc00125720e940184037804e026ca188037013f00040f3831f00d1026e07a80270172013401394310e8e1b4c3df8d2124ce201450882a0810f00042ce831f09da13bc22c86250089010e00085a1011e3bbcaf38559016a0f141f9402981ea0312013c06d11ea00a421380268053009c07a80c50002004c0774027804e01b2008c00106660d64008833d0676451c95d4027955e2a940218721104e28145058a03142e2ea4601879b004e2a0c54f80f3003201bc54e402780021c844138a0318061b045058ba901b647c4502879b141a23f44a580431506026c07183330f0a2a7c0798b3f003224bc1b980d10bd204a408f81251546579c51a80cb013e00a440b855f017a009c0c78c8c805332e44a586c1014a037c0ca904100521bd4437856280e300042ce8a2a80df181c1b9832e809703d486083792179010e0368aaf154a04040218a832862017c04d8a9d0e42209c3cc86c10f36156c0258057019e17a40688a5115360dcc038811c80af0cdc2c88edb0102015c97e9624809700043908827140a3044360831f00962a6c06783e319de17a42a181af1f720342025c001063e021c19b82b70b221d5427e8edb00ae4d54025405d8a1a17d485e80df00de0172080c06d105228145058a031752300c5528721154a2abc3cd8a8301c62a8a021c04300d903ee00081c703864ae417340f98e422c22021ca8300862abc04d8aa4808703dc000851f0b120d642a795e706da00446eb804311e903de0368aa515062abc55187211a7e28145058a031752300c3cd80e281eb0b240004073866e0db41ae8073090100d601a847f007d03ce32d8399027501ce19b8478801701cc0b0400181fe0004005402d805a03c61b985f92c01038e50b8f211d2a006205dc3a122410196032878a807700ec3368edb01760daa070c62f007e0e4c0be80af0595033e19b836d08fe04bc8e7833d0b0e02ec4ee94a4814f0e3454f40938f7e024a03bc5ef141a26ec5018c03117e190403b80cf01c2029c68580e3057903b61ff803081cf00d4072847f0ecd002e00580fe809f1efc369911f0eee27cc939804e80c30184a0a40e380c22342070c06103a9037e0308d1681bb0184b0240db80c23ac206cc0611d7d000e00192cc81af018461d40d3800625ba068c0611879033e0308c6a819b000c59840c98006052a061c0031cc903060019554817b0184adc40b580064c72056c003025902ae03090fc8153018437140a780c23f4a052c0611309028e0018d0080ef0184438404d8006) (ReplayFast.packedGroup 5 0xbc013804300c60394020803106c200ec1ff8e3c800b0014036405d805e1b4c3e88f2a80af00bca9a80730476009402b84d080b70214a9a4005800a23d202bc6db0915001603d800480030d14000404f844a0002025c49b000101260878000808f451c00040458c4a0002021d417000101068bb800080770244000403785e20002017c2b9000100961be8000803b0ba4000401b863e0002004c35d002d0016036801b001200143f58037000200ec71280bf0006010401786f1104a007406b8a0306d250c43c28b55004900be01d802e8083033401dc0010642000c15c808f0b42320477789e90736099495c85591bae240ca18401b806e00240028003003600bc0008c811dde09941bf809a806f000c004943101ca0064070833906e20272016c73914a9006e00d8000802f006419c80e68013001405f80091c4a005c01680368073013ca18402d800a0024000808f1c4a000c15c832119023bbc4f4839b06d2066c06b80fd0bd250c42ab8dd71205005e0028009005a2abc7128016805b0014000808f00060ae419089e9003250c2004caaf000a00240008003005a00bc00dc7470326006a017c0bf25ee00da016c0010642000c15c808f19023bbc4f4836922ee066c1d280690bd24bdc06b4009800a0004001832100121c7497b837b003716641d081308013000c0048017a862000c00880190671002e0538aa28013000404783330b4a283c2aa83ff08060fac01884c5038a1064162400580da000400b80bf00060ae400285bf0012002c5618ad50e6e0072005c02d0002000c15c85bf017e099c00d800a801300bc002c009009a005c05f802d000a00de00e8a9c800b0004016800300360ae43138c811dde00dc1b49177000a209406b8a0b0bde08545d4879f17450026000801713f210bc05f80030036080c54e801d1a4e01d44ca8a2701f2002424a80410ca2036480c827b0e42247a00bc01700d900be0758000802f005c0019431004f000415c941701ca00641ae8339083e00d419d84888037000419587491d6e31fc0c982f6803300040728018802f005c001801b155e009ca18402d80020cac00182b90e3a035475b81e7032648b2013c0031a4203540088339002b00040e182b48023000c072862f0022005200dc001011e189c7778ef922ee018c201855702320fb420c4019848623ac36d849922ed005e00089f90eaa006c101809f016e09bc19c8a9d002e006439089ca80330134a1880010006039400c8c63074200fc97e820e80330004001836922ee13e400180e5067604cc40181470bd21e7c31d827e802f03d405f8825140a304450b801715ca034c5b480dd0f36))) (q (q (ReplayFast.packedGroup 4 0x20940068a0b140628e456a8e6f15962b145d48c0319723544011400780060394003801700220d72003c00300320ce4003400f8002003c009c00d1539003e00180e5001e01cc008c02504765172007c337000f2abc0088001800600040098043005e0ccc03180e5008251741cd804e8003000c28f8015000e1624022851f00060014017903b00023b1402440078026013400180150a3e0014017903b012e3b1400394e3001e041c00092fd030a200c14484c90899005628f802f00c6039402087df28ba007c11d80ec802750c400a8ca9001a00a400a80131cb10056a18805f002a010c00d8029000a000c01e802700222aba00ac0370052030c001800d003633a401780bb007e00545998031003e041420c82a5095a015c0154037807600a4001802f003620945028c11142e2a7485e90c100d60da401b403b80060394018c337005e006c05d862f014200fa006c50d0bea000c19a882501ae36fc5028259093e0032014c78f286200c4654801316061e64360802915be2094505812317522be40098adf1606000c002801b2416021c0e88d56806300c4a18803b008720945058a031752300c65c800500060cd45578a35153e2a94778802380f2008a01dc0030a3e00bc00d80151bda025c36c804b061a011c1f44031a8622aa41998003000a) (ReplayFast.packedGroup 3 0x1c65440018006003c000805d2861004604c800fa862003c0088007001e0044001800100b6447c08583a1171208741b4833901ae17a401a80b880230044a18400d800600bc00686d3000a27ac12181ed099601441ad801d052500460088003005e00040068763001e0004378882514061e3c0464011814a0002007d4310022004c007800100061b4c3df929500120252008c00300021efc0078011002a00bc00686d313d601646a740158da61efc94a92b91dce01c2008c003009a00e436987470125003e6908000801b1b4c28f8e8113d5000647a8099000250c2003c00d0185000602f8001001e001c0028003066a)) (q (ReplayFast.packedGroup 2 0x27c0194003801a000477d8099286200340008aaf1c4a3bec005800500fe001c01687ff00060024414400da862003400082470042002a006d4311a42002a003c00d0015000e4148a051822000400180070bea1ba4510400b80aa0002004c00b1539001e0048025005e03940298008800301b40088001001e) (ReplayFast.packedGroup 0 0x1fe000400180c90016000c00080ad0e6e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2456281 : (runProg 6 (evenMask 217) (s2456281,get4 s2456281 0) p2456281).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z968 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1322 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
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
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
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
  intro h32 h44 h54 h58 h59 h64 h91 h96 h114 h122 h123 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3913 u32 32) u96 96)
  have u66 := (R (R Z3914 u32 32) u96 96)
  have u3 := (R (R Z3953 u32 32) u96 96)
  have u67 := (R (R Z3954 u32 32) u96 96)
  have u8 := (R (R Z3989 u32 32) u96 96)
  have u72 := (R (R Z3990 u32 32) u96 96)
  have u50 := (R (R (R Z4095 u32 32) u96 96) u114 114)
  have good : Claims4 f s2456281 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2905,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z976,Z3854,Z976,Z976⟩,Z1751,Z2343⟩,⟨⟨Z450,Z3257,Z450,Z450⟩,⟨(R u71 Z1144 71),Z4062,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1890,Z2429⟩,⟨⟨Z612,Z3441,Z612,Z612⟩,⟨(R u91 Z1356 91),Z4153,(R u91 Z1356 91),(R u91 Z1356 91)⟩,(R Z2060 u72 72),Z2623⟩,⟨⟨(R (R Z786 u72 72) u96 96),Z3690,(R (R Z786 u72 72) u96 96),(R (R Z786 u72 72) u96 96)⟩,Z1514,(R Z2219 u123 123),(R u54 (R u50 Z2754 50) 54)⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨Z999,Z3879,Z999,Z999⟩,Z1786,Z2366⟩,⟨⟨Z481,(R Z3313 u96 96),Z481,Z481⟩,⟨(R (R Z1210 u72 72) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z1210 u72 72) u96 96),(R (R Z1210 u72 72) u96 96)⟩,(R u54 (R u6 Z1925 6) 54),Z2464⟩,⟨⟨(R u6 Z644 6),Z3501,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u91 Z1404 91),(R u121 Z2096 121),(R u50 Z2649 50)⟩,⟨⟨(R u65 Z828 65),Z3735,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u91 Z1572 91),Z2262,Z2807⟩⟩,⟨⟨⟨Z368,(R Z3104 u122 122),Z368,Z368⟩,⟨Z1045,Z4026,Z1045,Z1045⟩,Z1828,Z2385⟩,⟨⟨Z528,Z3335,Z528,Z528⟩,⟨(R u121 (R u91 Z1257 91) 121),Z4111,(R u121 (R u91 Z1257 91) 121),(R u121 (R u91 Z1257 91) 121)⟩,(R u7 Z1977 7),(R u57 (R u50 Z2490 50) 57)⟩,⟨⟨(R u70 Z679 70),Z3566,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1440,(R (R Z2141 u44 44) u58 58),Z2666⟩,⟨⟨Z872,Z3776,Z872,Z872⟩,(R u65 Z1670 65),Z2297,Z2834⟩⟩,⟨⟨⟨(R u65 Z408 65),(R (R (R Z3206 u118 118) u122 122) u125 125),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1095 70),Z4044,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1848,Z2409⟩,⟨⟨Z568,Z3386,Z568,Z568⟩,⟨(R Z1294 u58 58),Z4129,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z2022,(R u50 Z2545 50)⟩,⟨⟨(R u71 Z721 71),Z3641,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1477 u125 125),Z2188,(R Z2699 u114 114)⟩,⟨⟨Z928,Z3817,Z928,Z928⟩,(R u50 Z1705 50),(R Z2325 u125 125),Z2854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z2909 u118 118),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z981,Z3861,Z981,Z981⟩,Z1763,Z2351⟩,⟨⟨Z457,(R Z3262 u123 123),Z457,Z457⟩,⟨(R u71 Z1152 71),Z4080,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1901 u69 69),Z2433⟩,⟨⟨Z619,Z3454,Z619,Z619⟩,⟨(R u91 Z1365 91),Z4157,(R u91 Z1365 91),(R u91 Z1365 91)⟩,Z2064,Z2630⟩,⟨⟨Z792,Z3708,Z792,Z792⟩,Z1526,Z2250,(R u54 (R u50 Z2760 50) 54)⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z1003,Z3883,Z1003,Z1003⟩,(R Z1796 u67 67),Z2371⟩,⟨⟨Z501,Z3317,Z501,Z501⟩,⟨Z1216,(R (R Z4098 u32 32) u96 96),Z1216,Z1216⟩,(R u70 Z1944 70),Z2471⟩,⟨⟨(R u6 Z651 6),Z3510,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u91 Z1411 91),(R u121 Z2104 121),Z2653⟩,⟨⟨(R u65 Z835 65),Z3746,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u91 Z1578 91),Z2266,Z2813⟩⟩,⟨⟨⟨(R u1 Z377 1),(R u57 Z3112 57),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R Z1054 u69 69),Z4030,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1833,Z2389⟩,⟨⟨Z538,Z3351,Z538,Z538⟩,⟨Z1269,Z4115,Z1269,Z1269⟩,(R u71 Z1993 71),(R u57 Z2499 57)⟩,⟨⟨(R u7 Z691 7),Z3589,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1452,Z2156,Z2680⟩,⟨⟨(R (R Z894 u66 66) u114 114),Z3784,(R (R Z894 u66 66) u114 114),(R (R Z894 u66 66) u114 114)⟩,(R u65 Z1679 65),Z2301,Z2838⟩⟩,⟨⟨⟨Z417,Z3211,Z417,Z417⟩,⟨Z1110,Z4049,Z1110,Z1110⟩,Z1852,Z2413⟩,⟨⟨Z576,Z3412,Z576,Z576⟩,⟨Z1306,Z4134,Z1306,Z1306⟩,(R Z2034 u8 8),(R u54 (R u50 Z2553 50) 54)⟩,⟨⟨(R u71 Z729 71),Z3651,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1481,(R (R Z2194 u44 44) u59 59),Z2712⟩,⟨⟨(R u91 Z935 91),Z3823,(R u91 Z935 91),(R u91 Z935 91)⟩,Z1720,Z2329,Z2858⟩⟩⟩,⟨⟨⟨⟨Z141,(R u57 Z2925 57),Z141,Z141⟩,⟨Z986,Z3866,Z986,Z986⟩,Z1773,Z2357⟩,⟨⟨Z466,Z3293,Z466,Z466⟩,⟨Z1158,Z4085,Z1158,Z1158⟩,(R u6 Z1909 6),Z2439⟩,⟨⟨(R Z628 u69 69),Z3472,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R (R u91 Z1373 91) u123 123),Z4161,(R (R u91 Z1373 91) u123 123),(R (R u91 Z1373 91) u123 123)⟩,(R u57 Z2074 57),Z2639⟩,⟨⟨(R u1 Z806 1),Z3715,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1531 u96 96),Z2254,(R u54 (R u50 Z2765 50) 54)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3096,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R Z1028 u5 5),Z4016,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1800,Z2377⟩,⟨⟨Z507,Z3321,Z507,Z507⟩,⟨(R u57 Z1234 57),Z4102,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1958,Z2480⟩,⟨⟨(R u70 Z664 70),Z3521,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1421,Z2112,(R u50 Z2658 50)⟩,⟨⟨Z847,Z3756,Z847,Z847⟩,(R u1 Z1644 1),Z2271,Z2819⟩⟩,⟨⟨⟨(R u1 Z385 1),(R u57 Z3122 57),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1063 6),(R (R Z4035 u32 32) u96 96),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1837,Z2394⟩,⟨⟨(R Z553 u44 44),Z3373,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1275,Z4120,Z1275,Z1275⟩,(R u71 Z2000 71),(R u57 Z2506 57)⟩,⟨⟨(R u7 Z700 7),Z3602,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1457,Z2165,Z2690⟩,⟨⟨Z898,Z3791,Z898,Z898⟩,(R u65 Z1685 65),Z2306,Z2843⟩⟩,⟨⟨⟨Z428,(R (R Z3232 u59 59) u64 64),Z428,Z428⟩,⟨(R u7 Z1122 7),Z4053,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1874 u5 5),Z2418⟩,⟨⟨Z580,Z3422,Z580,Z580⟩,⟨(R Z1318 u122 122),Z4138,(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z2042,Z2594⟩,⟨⟨Z739,Z3656,Z739,Z739⟩,Z1490,Z2200,Z2739⟩,⟨⟨(R Z947 u67 67),Z3829,(R Z947 u67 67),(R Z947 u67 67)⟩,(R Z1741 u66 66),Z2333,(R Z2884 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R u57 Z2929 57) u58 58) u59 59),(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨Z993,Z3875,Z993,Z993⟩,Z1778,Z2361⟩,⟨⟨(R Z472 u66 66),Z3301,(R Z472 u66 66),(R Z472 u66 66)⟩,⟨Z1190,Z4089,Z1190,Z1190⟩,(R u6 Z1920 6),(R Z2459 u64 64)⟩,⟨⟨(R u6 Z635 6),Z3491,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1390,Z4165,Z1390,Z1390⟩,(R u57 Z2081 57),(R Z2645 u123 123)⟩,⟨⟨Z814,Z3721,Z814,Z814⟩,Z1550,Z2258,(R u54 (R u50 Z2770 50) 54)⟩⟩,⟨⟨⟨(R u71 Z311 71),(R (R Z3100 u122 122) u123 123),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1037,Z4021,Z1037,Z1037⟩,(R Z1824 u44 44),Z2381⟩,⟨⟨(R u91 Z516 91),Z3327,(R u91 Z516 91),(R u91 Z516 91)⟩,⟨(R u121 Z1249 121),Z4107,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u7 Z1968 7),Z2485⟩,⟨⟨(R u70 Z673 70),Z3550,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1431,Z2126,(R u50 Z2662 50)⟩,⟨⟨(R u50 Z858 50),Z3760,(R u50 Z858 50),(R u50 Z858 50)⟩,(R u1 Z1653 1),Z2275,Z2824⟩⟩,⟨⟨⟨(R u65 Z399 65),(R u54 Z3178 54),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u54 (R u6 Z1077 6) 54),Z4039,(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,Z1843,Z2399⟩,⟨⟨Z559,Z3380,Z559,Z559⟩,⟨Z1286,Z4124,Z1286,Z1286⟩,Z2005,(R u121 Z2531 121)⟩,⟨⟨(R u7 Z706 7),Z3611,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1466,(R Z2169 u122 122),(R Z2694 u114 114)⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z3810,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,(R u50 Z1696 50),Z2315,Z2847⟩⟩,⟨⟨⟨Z437,(R Z3237 u59 59),Z437,Z437⟩,⟨(R u7 Z1129 7),Z4058,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1883,Z2422⟩,⟨⟨(R Z601 u5 5),Z3433,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u91 Z1350 91),Z4143,(R u91 Z1350 91),(R u91 Z1350 91)⟩,Z2049,(R Z2618 u59 59)⟩,⟨⟨(R (R Z763 u8 8) u32 32),Z3665,(R (R Z763 u8 8) u32 32),(R (R Z763 u8 8) u32 32)⟩,(R Z1502 u32 32),Z2209,(R (R Z2748 u118 118) u125 125)⟩,⟨⟨Z968,Z3837,Z968,Z968⟩,(R (R Z1745 u66 66) u114 114),Z2339,Z2893⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z2906 u118 118),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z977,Z3858,Z977,Z977⟩,Z1752,Z2345⟩,⟨⟨Z451,(R (R Z3258 u123 123) u125 125),Z451,Z451⟩,⟨(R u71 Z1146 71),(R (R Z4077 u32 32) u96 96),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1892,Z2430⟩,⟨⟨Z613,Z3443,Z613,Z613⟩,⟨(R u91 Z1359 91),Z4154,(R u91 Z1359 91),(R u91 Z1359 91)⟩,(R Z2061 u72 72),Z2624⟩,⟨⟨(R (R Z789 u72 72) u96 96),Z3696,(R (R Z789 u72 72) u96 96),(R (R Z789 u72 72) u96 96)⟩,Z1516,(R Z2220 u123 123),(R u54 Z2755 54)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3052,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1000,Z3880,Z1000,Z1000⟩,Z1789,Z2367⟩,⟨⟨Z487,(R Z3314 u96 96),Z487,Z487⟩,⟨(R (R Z1213 u72 72) u96 96),(R (R Z4094 u32 32) u96 96),(R (R Z1213 u72 72) u96 96),(R (R Z1213 u72 72) u96 96)⟩,(R u70 Z1935 70),Z2466⟩,⟨⟨(R u6 Z647 6),Z3505,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u91 Z1405 91),(R u121 Z2098 121),(R u50 Z2650 50)⟩,⟨⟨(R u65 Z830 65),Z3737,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u91 Z1573 91),Z2263,Z2808⟩⟩,⟨⟨⟨(R u1 Z370 1),(R u57 Z3106 57),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1048,Z4027,Z1048,Z1048⟩,Z1829,Z2386⟩,⟨⟨Z532,Z3337,Z532,Z532⟩,⟨(R u121 (R u91 Z1258 91) 121),Z4112,(R u121 (R u91 Z1258 91) 121),(R u121 (R u91 Z1258 91) 121)⟩,(R u7 Z1978 7),(R u57 (R u50 Z2493 50) 57)⟩,⟨⟨Z682,Z3568,Z682,Z682⟩,Z1449,(R (R Z2143 u44 44) u58 58),Z2667⟩,⟨⟨Z873,Z3778,Z873,Z873⟩,(R u65 Z1673 65),Z2298,Z2835⟩⟩,⟨⟨⟨(R u65 Z409 65),(R (R Z3207 u122 122) u125 125),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u70 Z1097 70),Z4045,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1849,Z2410⟩,⟨⟨Z569,Z3388,Z569,Z569⟩,⟨(R Z1295 u58 58),Z4130,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z2023,(R u54 (R u50 Z2547 50) 54)⟩,⟨⟨(R u71 Z723 71),Z3642,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1478 u125 125),(R (R Z2191 u44 44) u59 59),Z2700⟩,⟨⟨(R u91 Z929 91),Z3818,(R u91 Z929 91),(R u91 Z929 91)⟩,(R u50 Z1707 50),(R Z2326 u125 125),Z2855⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z2911 u118 118),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z982,Z3862,Z982,Z982⟩,(R Z1768 u3 3),Z2353⟩,⟨⟨Z459,(R (R Z3263 u123 123) u125 125),Z459,Z459⟩,⟨(R u71 Z1153 71),Z4081,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1902 u69 69),Z2434⟩,⟨⟨Z622,Z3469,Z622,Z622⟩,⟨(R (R u91 Z1370 91) u123 123),Z4158,(R (R u91 Z1370 91) u123 123),(R (R u91 Z1370 91) u123 123)⟩,(R u57 Z2067 57),Z2632⟩,⟨⟨(R u1 Z795 1),Z3710,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1528 u96 96),Z2251,(R u54 Z2761 54)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R (R Z3076 u44 44) u58 58) u59 59),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1004,Z3884,Z1004,Z1004⟩,(R Z1797 u67 67),Z2372⟩,⟨⟨(R u91 Z503 91),Z3318,(R u91 Z503 91),(R u91 Z503 91)⟩,⟨(R u57 Z1223 57),(R (R Z4099 u32 32) u96 96),(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u70 Z1946 70),Z2472⟩,⟨⟨(R u6 Z653 6),Z3512,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1415,(R u121 Z2106 121),Z2654⟩,⟨⟨(R u65 Z837 65),Z3749,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u91 Z1579 91),Z2267,Z2814⟩⟩,⟨⟨⟨(R u1 Z379 1),(R u57 Z3116 57),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1055 u69 69),Z4031,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1834,Z2390⟩,⟨⟨(R Z550 u44 44),Z3352,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨Z1270,Z4117,Z1270,Z1270⟩,(R u71 Z1994 71),(R u57 Z2502 57)⟩,⟨⟨(R u7 Z694 7),Z3591,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1453,Z2158,Z2681⟩,⟨⟨(R (R Z895 u66 66) u114 114),Z3786,(R (R Z895 u66 66) u114 114),(R (R Z895 u66 66) u114 114)⟩,(R u65 Z1681 65),Z2302,Z2839⟩⟩,⟨⟨⟨Z421,Z3225,Z421,Z421⟩,⟨(R u7 Z1116 7),(R (R Z4050 u32 32) u96 96),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1860,Z2414⟩,⟨⟨Z577,Z3413,Z577,Z577⟩,⟨Z1307,Z4135,Z1307,Z1307⟩,(R Z2035 u8 8),(R u50 Z2557 50)⟩,⟨⟨(R u71 Z730 71),Z3652,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1486,(R (R Z2195 u44 44) u59 59),Z2713⟩,⟨⟨Z937,Z3824,Z937,Z937⟩,Z1721,Z2330,Z2859⟩⟩⟩,⟨⟨⟨⟨Z161,(R u57 Z2926 57),Z161,Z161⟩,⟨Z987,Z3868,Z987,Z987⟩,Z1774,Z2358⟩,⟨⟨(R Z468 u66 66),Z3295,(R Z468 u66 66),(R Z468 u66 66)⟩,⟨Z1170,Z4086,Z1170,Z1170⟩,(R u6 Z1912 6),Z2450⟩,⟨⟨(R Z630 u69 69),Z3477,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R (R u91 Z1374 91) u123 123),Z4162,(R (R u91 Z1374 91) u123 123),(R (R u91 Z1374 91) u123 123)⟩,(R u57 Z2076 57),(R Z2641 u123 123)⟩,⟨⟨(R u1 Z808 1),Z3716,(R u1 Z808 1),(R u1 Z808 1)⟩,(R Z1533 u96 96),Z2255,(R u54 (R u50 Z2766 50) 54)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3097,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1032,Z4018,Z1032,Z1032⟩,(R Z1820 u44 44),Z2378⟩,⟨⟨(R u91 Z510 91),Z3322,(R u91 Z510 91),(R u91 Z510 91)⟩,⟨(R u57 Z1235 57),Z4103,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u7 Z1962 7),Z2482⟩,⟨⟨(R u70 Z667 70),Z3524,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1427 u96 96),Z2117,(R u50 Z2659 50)⟩,⟨⟨(R u50 Z849 50),Z3757,(R u50 Z849 50),(R u50 Z849 50)⟩,(R u1 Z1647 1),Z2272,Z2820⟩⟩,⟨⟨⟨(R u1 Z386 1),(R u57 Z3123 57),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u54 (R u6 Z1067 6) 54),Z4036,(R u54 (R u6 Z1067 6) 54),(R u54 (R u6 Z1067 6) 54)⟩,Z1839,Z2395⟩,⟨⟨Z554,Z3375,Z554,Z554⟩,⟨Z1277,Z4121,Z1277,Z1277⟩,(R u71 Z2002 71),(R u121 Z2525 121)⟩,⟨⟨(R u7 Z701 7),Z3603,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1459,(R Z2166 u122 122),Z2691⟩,⟨⟨Z902,Z3792,Z902,Z902⟩,Z1687,Z2307,Z2844⟩⟩,⟨⟨⟨Z431,(R (R Z3233 u59 59) u64 64),Z431,Z431⟩,⟨(R u7 Z1124 7),Z4054,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1875 u5 5),Z2419⟩,⟨⟨Z590,Z3425,Z590,Z590⟩,⟨(R Z1319 u122 122),Z4139,(R Z1319 u122 122),(R Z1319 u122 122)⟩,Z2043,Z2606⟩,⟨⟨Z746,Z3658,Z746,Z746⟩,Z1491,Z2201,Z2742⟩,⟨⟨Z951,Z3830,Z951,Z951⟩,(R (R Z1742 u66 66) u114 114),Z2334,Z2890⟩⟩⟩,⟨⟨⟨⟨Z187,(R u121 Z2942 121),Z187,Z187⟩,⟨Z994,Z3876,Z994,Z994⟩,Z1780,Z2362⟩,⟨⟨(R Z473 u66 66),Z3302,(R Z473 u66 66),(R Z473 u66 66)⟩,⟨Z1193,(R (R Z4090 u32 32) u96 96),Z1193,Z1193⟩,(R u54 (R u6 Z1921 6) 54),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u6 Z638 6),Z3495,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1391,Z4166,Z1391,Z1391⟩,(R u57 Z2083 57),(R Z2646 u123 123)⟩,⟨⟨(R u65 Z821 65),Z3722,(R u65 Z821 65),(R u65 Z821 65)⟩,(R (R Z1555 u27 27) u32 32),Z2259,(R u54 (R u50 Z2771 50) 54)⟩⟩,⟨⟨⟨(R u71 Z312 71),(R (R Z3101 u122 122) u123 123),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1039,Z4022,Z1039,Z1039⟩,(R Z1825 u44 44),Z2382⟩,⟨⟨(R u91 Z519 91),Z3328,(R u91 Z519 91),(R u91 Z519 91)⟩,⟨(R u121 Z1251 121),Z4108,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u7 Z1971 7),Z2486⟩,⟨⟨(R u70 Z674 70),Z3559,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1433,Z2135,(R u50 Z2663 50)⟩,⟨⟨(R u50 Z860 50),Z3762,(R u50 Z860 50),(R u50 Z860 50)⟩,(R u1 Z1655 1),Z2276,Z2829⟩⟩,⟨⟨⟨(R u65 Z402 65),(R (R Z3181 u58 58) u64 64),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1086 70),Z4040,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1845,Z2401⟩,⟨⟨Z561,Z3382,Z561,Z561⟩,⟨(R Z1291 u58 58),Z4126,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z2011,(R u121 Z2532 121)⟩,⟨⟨(R u71 Z714 71),Z3613,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1468,Z2170,(R Z2695 u114 114)⟩,⟨⟨(R (R Z924 u3 3) u27 27),Z3811,(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,Z1698,Z2317,Z2849⟩⟩,⟨⟨⟨Z440,Z3245,Z440,Z440⟩,⟨(R u7 Z1130 7),Z4059,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1884,Z2424⟩,⟨⟨(R Z602 u5 5),Z3434,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u91 Z1351 91),Z4144,(R u91 Z1351 91),(R u91 Z1351 91)⟩,Z2051,(R Z2619 u59 59)⟩,⟨⟨Z769,Z3666,Z769,Z769⟩,(R Z1505 u32 32),Z2211,(R (R Z2750 u118 118) u125 125)⟩,⟨⟨Z972,Z3839,Z972,Z972⟩,Z1746,Z2340,Z2894⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z2907 u118 118),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z978,Z3859,Z978,Z978⟩,Z1754,Z2346⟩,⟨⟨Z453,(R (R Z3259 u123 123) u125 125),Z453,Z453⟩,⟨(R u71 Z1148 71),Z4078,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1895,Z2431⟩,⟨⟨Z616,Z3445,Z616,Z616⟩,⟨(R u91 Z1360 91),Z4155,(R u91 Z1360 91),(R u91 Z1360 91)⟩,(R Z2062 u72 72),Z2626⟩,⟨⟨(R (R Z790 u72 72) u96 96),Z3701,(R (R Z790 u72 72) u96 96),(R (R Z790 u72 72) u96 96)⟩,Z1517,(R Z2221 u123 123),(R u54 (R u50 Z2758 50) 54)⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1001,Z3881,Z1001,Z1001⟩,(R Z1794 u67 67),Z2368⟩,⟨⟨(R (R Z495 u3 3) u27 27),(R Z3315 u96 96),(R (R Z495 u3 3) u27 27),(R (R Z495 u3 3) u27 27)⟩,⟨(R (R Z1214 u72 72) u96 96),(R (R Z4096 u32 32) u96 96),(R (R Z1214 u72 72) u96 96),(R (R Z1214 u72 72) u96 96)⟩,(R u70 Z1938 70),Z2467⟩,⟨⟨(R u6 Z648 6),Z3506,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u91 Z1409 91),(R u121 Z2100 121),(R u50 Z2651 50)⟩,⟨⟨(R u65 Z832 65),Z3739,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1575,Z2264,Z2811⟩⟩,⟨⟨⟨(R u1 Z373 1),(R u57 Z3110 57),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1051 u69 69),Z4028,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1830,Z2387⟩,⟨⟨Z533,Z3339,Z533,Z533⟩,⟨(R u121 Z1260 121),Z4113,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u71 Z1988 71),(R u57 (R u50 Z2496 50) 57)⟩,⟨⟨Z686,Z3569,Z686,Z686⟩,Z1450,Z2150,Z2678⟩,⟨⟨Z876,Z3780,Z876,Z876⟩,(R u65 Z1675 65),Z2299,Z2836⟩⟩,⟨⟨⟨(R u65 Z411 65),(R (R (R Z3209 u118 118) u122 122) u125 125),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1100 70),Z4046,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1850,Z2411⟩,⟨⟨Z574,Z3390,Z574,Z574⟩,⟨Z1301,Z4131,Z1301,Z1301⟩,Z2025,(R u54 (R u50 Z2548 50) 54)⟩,⟨⟨(R u71 Z726 71),Z3644,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1479 u125 125),(R Z2192 u44 44),(R u54 Z2703 54)⟩,⟨⟨Z931,Z3820,Z931,Z931⟩,(R u50 Z1710 50),(R Z2327 u125 125),Z2856⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u57 Z2923 57),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z984,Z3863,Z984,Z984⟩,(R Z1769 u3 3),Z2354⟩,⟨⟨Z460,Z3291,Z460,Z460⟩,⟨(R u71 Z1155 71),Z4082,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1904 u69 69),Z2435⟩,⟨⟨Z625,Z3470,Z625,Z625⟩,⟨(R (R u91 Z1371 91) u123 123),Z4159,(R (R u91 Z1371 91) u123 123),(R (R u91 Z1371 91) u123 123)⟩,(R u57 Z2070 57),Z2633⟩,⟨⟨(R u1 Z798 1),Z3712,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1529 u96 96),Z2252,(R u54 Z2762 54)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R (R Z3077 u44 44) u59 59) u64 64),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1022,Z3885,Z1022,Z1022⟩,(R Z1798 u67 67),Z2374⟩,⟨⟨Z504,Z3319,Z504,Z504⟩,⟨(R u57 Z1225 57),(R (R Z4100 u32 32) u96 96),(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u70 Z1949 70),Z2473⟩,⟨⟨Z656,Z3517,Z656,Z656⟩,Z1416,(R u121 Z2107 121),Z2655⟩,⟨⟨Z840,Z3750,Z840,Z840⟩,(R Z1584 u96 96),Z2268,Z2815⟩⟩,⟨⟨⟨(R u1 Z382 1),(R u57 Z3117 57),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R Z1056 u69 69),Z4032,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1835,Z2392⟩,⟨⟨(R Z551 u44 44),Z3353,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1271,Z4118,Z1271,Z1271⟩,(R u71 Z1997 71),(R u57 Z2503 57)⟩,⟨⟨(R u7 Z695 7),Z3593,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1454,Z2161,Z2682⟩,⟨⟨(R (R Z896 u66 66) u114 114),Z3787,(R (R Z896 u66 66) u114 114),(R (R Z896 u66 66) u114 114)⟩,(R u65 Z1682 65),Z2303,Z2840⟩⟩,⟨⟨⟨Z424,Z3227,Z424,Z424⟩,⟨(R u7 Z1118 7),Z4051,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1863,Z2415⟩,⟨⟨Z578,Z3415,Z578,Z578⟩,⟨Z1312,Z4136,Z1312,Z1312⟩,Z2038,(R u54 (R u50 Z2560 50) 54)⟩,⟨⟨(R u71 Z732 71),Z3653,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1487,(R Z2196 u59 59),Z2726⟩,⟨⟨(R u91 Z939 91),Z3825,(R u91 Z939 91),(R u91 Z939 91)⟩,Z1724,Z2331,(R u54 Z2862 54)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),(R u57 Z2927 57),(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨Z990,Z3873,Z990,Z990⟩,Z1775,Z2359⟩,⟨⟨(R Z469 u66 66),Z3296,(R Z469 u66 66),(R Z469 u66 66)⟩,⟨Z1176,Z4087,Z1176,Z1176⟩,(R u54 (R u6 Z1915 6) 54),(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R Z631 u69 69),Z3486,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1375,Z4163,Z1375,Z1375⟩,(R u57 Z2078 57),(R Z2642 u123 123)⟩,⟨⟨(R u1 Z809 1),Z3718,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1534,Z2256,(R u54 Z2767 54)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3098,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1034,(R (R Z4019 u32 32) u96 96),Z1034,Z1034⟩,(R Z1821 u44 44),Z2379⟩,⟨⟨(R u91 Z512 91),Z3323,(R u91 Z512 91),(R u91 Z512 91)⟩,⟨(R Z1237 u27 27),Z4104,(R Z1237 u27 27),(R Z1237 u27 27)⟩,(R u7 Z1965 7),Z2483⟩,⟨⟨(R u70 Z668 70),Z3545,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1428,Z2122,(R u50 Z2660 50)⟩,⟨⟨(R u50 Z854 50),Z3758,(R u50 Z854 50),(R u50 Z854 50)⟩,(R u1 Z1649 1),Z2273,Z2821⟩⟩,⟨⟨⟨Z391,(R u57 Z3124 57),Z391,Z391⟩,⟨(R u54 (R u6 Z1073 6) 54),Z4037,(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,Z1840,Z2396⟩,⟨⟨Z556,Z3376,Z556,Z556⟩,⟨Z1281,Z4122,Z1281,Z1281⟩,(R u71 Z2003 71),(R u121 Z2528 121)⟩,⟨⟨(R u7 Z703 7),Z3606,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1460,(R Z2167 u122 122),Z2692⟩,⟨⟨Z905,Z3803,Z905,Z905⟩,Z1693,Z2309,Z2845⟩⟩,⟨⟨⟨Z433,(R (R Z3234 u59 59) u64 64),Z433,Z433⟩,⟨(R u7 Z1126 7),Z4055,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1880,Z2420⟩,⟨⟨Z596,Z3427,Z596,Z596⟩,⟨(R Z1320 u122 122),Z4141,(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z2045,(R Z2615 u59 59)⟩,⟨⟨Z752,Z3661,Z752,Z752⟩,Z1499,Z2203,Z2745⟩,⟨⟨Z956,Z3833,Z956,Z956⟩,(R (R Z1743 u66 66) u114 114),Z2335,Z2891⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R u121 Z2943 121),(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z995,Z3877,Z995,Z995⟩,Z1783,Z2363⟩,⟨⟨Z474,Z3304,Z474,Z474⟩,⟨Z1196,(R (R Z4091 u32 32) u96 96),Z1196,Z1196⟩,(R u6 Z1923 6),(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R u6 Z641 6),Z3498,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1395,Z4167,Z1395,Z1395⟩,Z2086,Z2647⟩,⟨⟨(R u65 Z824 65),Z3724,(R u65 Z824 65),(R u65 Z824 65)⟩,(R (R Z1559 u27 27) u32 32),Z2260,(R u54 Z2777 54)⟩⟩,⟨⟨⟨(R u71 Z313 71),(R (R Z3102 u122 122) u123 123),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1041,Z4023,Z1041,Z1041⟩,Z1826,Z2383⟩,⟨⟨(R Z522 u67 67),Z3331,(R Z522 u67 67),(R Z522 u67 67)⟩,⟨(R u121 Z1252 121),Z4109,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u7 Z1974 7),Z2487⟩,⟨⟨(R u70 Z676 70),Z3563,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1434,(R (R Z2138 u44 44) u58 58),Z2664⟩,⟨⟨(R u50 Z863 50),Z3763,(R u50 Z863 50),(R u50 Z863 50)⟩,(R u1 Z1656 1),Z2277,Z2830⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3200,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u70 Z1089 70),Z4042,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1846,Z2404⟩,⟨⟨Z562,Z3384,Z562,Z562⟩,⟨(R Z1292 u58 58),Z4127,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z2016,(R Z2537 u114 114)⟩,⟨⟨(R u71 Z717 71),Z3620,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1471,Z2181,(R Z2696 u114 114)⟩,⟨⟨Z925,Z3813,Z925,Z925⟩,(R u50 Z1701 50),Z2320,Z2850⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3246,(R Z442 u2 2),(R Z442 u2 2)⟩,⟨(R u71 Z1139 71),Z4060,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1886,Z2425⟩,⟨⟨Z609,Z3437,Z609,Z609⟩,⟨(R u91 Z1353 91),Z4145,(R u91 Z1353 91),(R u91 Z1353 91)⟩,Z2054,(R Z2620 u59 59)⟩,⟨⟨Z772,Z3670,Z772,Z772⟩,Z1512,Z2214,(R (R Z2751 u118 118) u125 125)⟩,⟨⟨Z973,Z3840,Z973,Z973⟩,Z1748,Z2341,Z2902⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R Z2908 u118 118),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z980,Z3860,Z980,Z980⟩,Z1760,Z2348⟩,⟨⟨Z454,(R (R Z3260 u123 123) u125 125),Z454,Z454⟩,⟨(R u71 Z1150 71),Z4079,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1900 u69 69),Z2432⟩,⟨⟨Z618,Z3446,Z618,Z618⟩,⟨(R u91 Z1362 91),Z4156,(R u91 Z1362 91),(R u91 Z1362 91)⟩,(R Z2063 u72 72),Z2627⟩,⟨⟨(R (R Z791 u72 72) u96 96),Z3707,(R (R Z791 u72 72) u96 96),(R (R Z791 u72 72) u96 96)⟩,Z1525,(R Z2222 u123 123),(R u54 (R u50 Z2759 50) 54)⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R (R Z3074 u58 58) u59 59) u64 64),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1002,Z3882,Z1002,Z1002⟩,(R Z1795 u67 67),Z2369⟩,⟨⟨(R (R Z500 u3 3) u27 27),(R Z3316 u96 96),(R (R Z500 u3 3) u27 27),(R (R Z500 u3 3) u27 27)⟩,⟨(R (R Z1215 u72 72) u96 96),(R (R Z4097 u32 32) u96 96),(R (R Z1215 u72 72) u96 96),(R (R Z1215 u72 72) u96 96)⟩,(R u70 Z1940 70),Z2469⟩,⟨⟨(R u6 Z650 6),Z3509,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u91 Z1410 91),(R u121 Z2102 121),Z2652⟩,⟨⟨(R u65 Z834 65),Z3741,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1576,Z2265,Z2812⟩⟩,⟨⟨⟨(R u1 Z376 1),(R u57 Z3111 57),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R Z1053 u69 69),Z4029,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1832,Z2388⟩,⟨⟨Z535,Z3341,Z535,Z535⟩,⟨(R u121 Z1261 121),Z4114,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u71 Z1991 71),(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨(R u7 Z688 7),Z3570,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1451,Z2154,Z2679⟩,⟨⟨Z882,Z3782,Z882,Z882⟩,(R u65 Z1676 65),Z2300,Z2837⟩⟩,⟨⟨⟨(R u65 Z412 65),(R (R Z3210 u118 118) u122 122),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R Z1105 u118 118),Z4047,(R Z1105 u118 118),(R Z1105 u118 118)⟩,Z1851,Z2412⟩,⟨⟨Z575,Z3410,Z575,Z575⟩,⟨Z1303,Z4132,Z1303,Z1303⟩,Z2028,(R u50 Z2551 50)⟩,⟨⟨(R u71 Z727 71),Z3645,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1480 u125 125),(R (R Z2193 u44 44) u59 59),(R u54 Z2707 54)⟩,⟨⟨(R u91 Z933 91),Z3821,(R u91 Z933 91),(R u91 Z933 91)⟩,(R Z1715 u2 2),(R Z2328 u125 125),Z2857⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u57 Z2924 57),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z985,Z3864,Z985,Z985⟩,(R Z1772 u3 3),Z2356⟩,⟨⟨Z463,Z3292,Z463,Z463⟩,⟨(R u71 Z1156 71),Z4084,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1905,Z2437⟩,⟨⟨(R Z627 u69 69),Z3471,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R (R u91 Z1372 91) u123 123),Z4160,(R (R u91 Z1372 91) u123 123),(R (R u91 Z1372 91) u123 123)⟩,(R u57 Z2072 57),Z2636⟩,⟨⟨(R u1 Z804 1),Z3713,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1530 u96 96),Z2253,(R u54 (R u50 Z2764 50) 54)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3095,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1027 u5 5),Z4015,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1799,Z2376⟩,⟨⟨(R u91 Z506 91),Z3320,(R u91 Z506 91),(R u91 Z506 91)⟩,⟨(R u57 Z1226 57),(R (R Z4101 u32 32) u96 96),(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R Z1952 u118 118),Z2478⟩,⟨⟨(R u70 Z661 70),Z3519,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1417,(R u121 Z2109 121),Z2657⟩,⟨⟨Z845,Z3754,Z845,Z845⟩,Z1640,Z2269,Z2817⟩⟩,⟨⟨⟨(R u1 Z383 1),(R u57 Z3118 57),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1057,Z4034,Z1057,Z1057⟩,Z1836,Z2393⟩,⟨⟨(R Z552 u44 44),Z3372,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1272,Z4119,Z1272,Z1272⟩,(R u71 Z1999 71),(R u57 Z2505 57)⟩,⟨⟨(R u7 Z697 7),Z3596,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1456,(R Z2164 u122 122),Z2683⟩,⟨⟨(R (R Z897 u66 66) u114 114),Z3789,(R (R Z897 u66 66) u114 114),(R (R Z897 u66 66) u114 114)⟩,(R u65 Z1684 65),Z2304,Z2841⟩⟩,⟨⟨⟨Z425,Z3231,Z425,Z425⟩,⟨(R u7 Z1120 7),Z4052,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1869,Z2416⟩,⟨⟨Z579,Z3417,Z579,Z579⟩,⟨(R Z1317 u122 122),Z4137,(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z2040,(R (R u50 Z2565 50) u58 58)⟩,⟨⟨Z735,Z3654,Z735,Z735⟩,Z1488,Z2198,Z2738⟩,⟨⟨(R u91 Z942 91),Z3828,(R u91 Z942 91),(R u91 Z942 91)⟩,Z1730,Z2332,(R u54 Z2863 54)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R u57 Z2928 57),(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z992,Z3874,Z992,Z992⟩,Z1777,Z2360⟩,⟨⟨(R Z471 u66 66),Z3298,(R Z471 u66 66),(R Z471 u66 66)⟩,⟨(R (R Z1187 u8 8) u32 32),Z4088,(R (R Z1187 u8 8) u32 32),(R (R Z1187 u8 8) u32 32)⟩,(R u6 Z1918 6),(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z633,Z3488,Z633,Z633⟩,⟨Z1389,Z4164,Z1389,Z1389⟩,(R u57 Z2080 57),(R Z2644 u123 123)⟩,⟨⟨(R u1 Z811 1),Z3719,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1549,Z2257,(R u54 Z2768 54)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R Z3099 u122 122) u123 123),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z1035,Z4020,Z1035,Z1035⟩,(R Z1823 u44 44),Z2380⟩,⟨⟨Z513,Z3325,Z513,Z513⟩,⟨(R u121 (R u91 Z1246 91) 121),Z4105,(R u121 (R u91 Z1246 91) 121),(R u121 (R u91 Z1246 91) 121)⟩,(R u7 Z1967 7),Z2484⟩,⟨⟨(R u70 Z670 70),Z3546,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1429,Z2124,(R u50 Z2661 50)⟩,⟨⟨Z856,Z3759,Z856,Z856⟩,(R u1 Z1650 1),Z2274,Z2823⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3158,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u54 (R u6 Z1076 6) 54),Z4038,(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,Z1841,Z2398⟩,⟨⟨Z557,Z3378,Z557,Z557⟩,⟨Z1283,Z4123,Z1283,Z1283⟩,(R u71 Z2004 71),(R u121 Z2529 121)⟩,⟨⟨(R u7 Z704 7),Z3610,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1462,(R Z2168 u122 122),Z2693⟩,⟨⟨Z911,Z3806,Z911,Z911⟩,Z1695,Z2311,Z2846⟩⟩,⟨⟨⟨Z434,(R (R Z3236 u59 59) u64 64),Z434,Z434⟩,⟨(R u7 Z1127 7),Z4057,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1881,Z2421⟩,⟨⟨Z599,Z3430,Z599,Z599⟩,⟨(R Z1321 u122 122),Z4142,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z2048,(R Z2616 u59 59)⟩,⟨⟨(R (R Z760 u8 8) u32 32),Z3663,(R (R Z760 u8 8) u32 32),(R (R Z760 u8 8) u32 32)⟩,Z1500,Z2207,(R (R Z2747 u118 118) u125 125)⟩,⟨⟨Z962,Z3835,Z962,Z962⟩,(R (R Z1744 u66 66) u114 114),Z2336,Z2892⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R u121 Z2944 121),(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z998,Z3878,Z998,Z998⟩,Z1784,Z2365⟩,⟨⟨Z478,Z3307,Z478,Z478⟩,⟨Z1202,(R (R Z4092 u32 32) u96 96),Z1202,Z1202⟩,(R u54 (R u6 Z1924 6) 54),Z2462⟩,⟨⟨(R u6 Z642 6),Z3500,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u91 Z1403 91),(R u121 Z2093 121),(R u50 Z2648 50)⟩,⟨⟨(R u65 Z826 65),Z3733,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u91 Z1571 91),Z2261,Z2806⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R Z3103 u123 123),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z1043,Z4024,Z1043,Z1043⟩,Z1827,Z2384⟩,⟨⟨Z527,Z3333,Z527,Z527⟩,⟨(R u121 (R u91 Z1255 91) 121),Z4110,(R u121 (R u91 Z1255 91) 121),(R u121 (R u91 Z1255 91) 121)⟩,(R u7 Z1976 7),Z2488⟩,⟨⟨(R u70 Z677 70),Z3564,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1439,(R (R Z2140 u44 44) u58 58),Z2665⟩,⟨⟨(R Z866 u2 2),Z3775,(R Z866 u2 2),(R Z866 u2 2)⟩,(R u1 Z1659 1),Z2283,Z2833⟩⟩,⟨⟨⟨(R u65 Z405 65),(R (R (R Z3205 u118 118) u122 122) u125 125),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1091 70),Z4043,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1847,Z2406⟩,⟨⟨Z565,Z3385,Z565,Z565⟩,⟨(R Z1293 u58 58),Z4128,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z2019,(R u54 (R u50 Z2542 50) 54)⟩,⟨⟨(R u71 Z720 71),Z3635,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1476 u125 125),Z2185,(R Z2697 u114 114)⟩,⟨⟨(R u91 Z926 91),Z3816,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1704,(R Z2323 u125 125),Z2853⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3247,(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R u71 Z1142 71),Z4061,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1889,Z2427⟩,⟨⟨Z610,Z3439,Z610,Z610⟩,⟨(R u91 Z1354 91),Z4146,(R u91 Z1354 91),(R u91 Z1354 91)⟩,(R Z2059 u72 72),Z2621⟩,⟨⟨Z778,Z3689,Z778,Z778⟩,Z1513,(R Z2217 u123 123),(R Z2752 u125 125)⟩,⟨⟨Z975,Z3841,Z975,Z975⟩,Z1749,Z2342,Z2903⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2456281 ok2456281)
