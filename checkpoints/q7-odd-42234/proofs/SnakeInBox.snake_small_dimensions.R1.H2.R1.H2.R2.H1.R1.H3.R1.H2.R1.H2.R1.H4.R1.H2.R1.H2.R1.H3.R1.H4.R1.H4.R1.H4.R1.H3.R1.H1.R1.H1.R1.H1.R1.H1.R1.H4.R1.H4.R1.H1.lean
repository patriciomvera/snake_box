import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s2471399 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 140754200232120) (lf 155655) (lf 155655)) (node (lf 11208532131) (lf 109963645616186) (lf 11208532131) (lf 11208532131)) (lf 139101174472885) (lf 136903762026697)) (node (node (lf 1302673) (lf 3178785) (lf 1302673) (lf 1302673)) (node (lf 97318121824421) (lf 131956697071716) (lf 97318121824421) (lf 97318121824421)) (lf 13624729795) (lf 9298154428528259072156)) (node (node (lf 5838675991) (lf 14228168788) (lf 5838675991) (lf 5838675991)) (lf 35737416605737) (lf 119311039013063) (lf 7047258211)) (node (node (lf 10805813403) (lf 13422960712) (lf 10805813403) (lf 10805813403)) (lf 35737953542185) (lf 132505178595529) (lf 8389484621))) (node (node (node (lf 1089541) (lf 140754468700348) (lf 1089541) (lf 1089541)) (node (lf 125905424130211) (lf 125357211287616) (lf 125905424130211) (lf 125905424130211)) (lf 4362592287) (lf 51133398212635)) (node (node (lf 1319057) (lf 3260721) (lf 1319057) (lf 1319057)) (lf 32438747488291) (lf 117111747289283) (lf 123710025195735)) (node (node (lf 31338296188951) (lf 16644087928) (lf 31338296188951) (lf 31338296188951)) (lf 8855301943827497287824) (lf 981897982156300482) (lf 468430992672604198)) (node (node (lf 2080595991) (lf 16107315312) (lf 2080595991) (lf 2080595991)) (lf 136901614280857) (lf 6107586627) (lf 7584211023))) (node (node (node (lf 1630343) (lf 3187075) (lf 1630343) (lf 1630343)) (node (lf 56627600613411) (lf 117661971955796) (lf 56627600613411) (lf 56627600613411)) (lf 292768064666533920) (lf 68725718605909)) (node (node (lf 84672462880915) (lf 3178833) (lf 84672462880915) (lf 84672462880915)) (lf 4094042157) (lf 56630687899719) (lf 53332622835744)) (node (node (lf 7969822190145161576596) (lf 13422878792) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 270246767524986916) (lf 14832738501) (lf 62129454243881)) (node (node (lf 1318945) (lf 128653061865496) (lf 1318945) (lf 1318945)) (lf 279255615845777434) (lf 118761551593620) (lf 1080995317913600174))) (node (node (node (lf 1679505) (lf 3211535) (lf 1679505) (lf 1679505)) (node (lf 1384489) (lf 138552827412566) (lf 1384489) (lf 1384489)) (lf 7121298999747529801888) (lf 123709890977949)) (node (node (lf 99516339626131) (lf 1187845) (lf 99516339626131) (lf 99516339626131)) (lf 4228243495) (lf 8486466157489704943750) (lf 8302034753247350751392)) (node (node (lf 102815008776339) (lf 16107233392) (lf 102815008776339) (lf 102815008776339)) (lf 34088618967078) (lf 16040714439) (lf 1925227)) (node (node (lf 123708011454621) (lf 136350717116456) (lf 123708011454621) (lf 123708011454621)) (lf 68723839311901) (lf 118761685827734) (lf 140753663295664)))) (node (node (node (node (lf 548899) (lf 2072763) (lf 548899) (lf 548899)) (node (lf 1351717) (lf 123157785346106) (lf 1351717) (lf 1351717)) (lf 139100905971869) (lf 123709622395033)) (node (node (lf 1433735) (lf 3227941) (lf 1433735) (lf 1433735)) (node (lf 101716168335497) (lf 131956831289446) (lf 101716168335497) (lf 101716168335497)) (lf 55530236715075) (lf 53332690034767)) (node (node (lf 87421443301523) (lf 14630821978) (lf 87421443301523) (lf 87421443301523)) (lf 91880723694654925561987088) (lf 936859236700815496) (lf 7047258149)) (node (node (lf 10805813397) (lf 14362484822) (lf 10805813397) (lf 10805813397)) (lf 66524279119913) (lf 132506252353741) (lf 7584129069))) (node (node (node (lf 565253) (lf 141304224686305) (lf 565253) (lf 565253)) (node (lf 99517413531813) (lf 136352327729216) (lf 99517413531813) (lf 99517413531813)) (lf 4228341791) (lf 423388948615217178)) (node (node (lf 1543675923) (lf 3309885) (lf 1543675923) (lf 1543675923)) (lf 10994736874783114616866) (lf 125907840344261) (lf 123710025162911)) (node (node (lf 252219172996694024) (lf 1187975) (lf 252219172996694024) (lf 252219172996694024)) (lf 3557187619) (lf 5167996997) (lf 15973802182)) (node (node (lf 6375858207) (lf 16912621692) (lf 6375858207) (lf 6375858207)) (lf 136901614182553) (lf 46734814781461) (lf 7449960495))) (node (node (node (lf 79791760533807327459983364) (lf 3260675) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3154436131) (lf 126458065109076) (lf 3154436131) (lf 3154436131)) (lf 106115691421857) (lf 53332555767885)) (node (node (lf 46732801122323) (lf 3342685) (lf 46732801122323) (lf 46732801122323)) (lf 499757) (lf 98531217785703672605851654) (lf 141302345490653)) (node (node (lf 1269787) (lf 14362402902) (lf 1269787) (lf 1269787)) (lf 270246767524872212) (lf 5436465223) (lf 66528037642341)) (node (node (lf 53330676293663) (lf 98967321215016) (lf 53330676293663) (lf 53330676293663)) (lf 35738222026797) (lf 52232641470487) (lf 7583965233))) (node (node (node (lf 1679517) (lf 3178773) (lf 1679517) (lf 1679517)) (node (lf 57727112241189) (lf 128657491050586) (lf 57727112241189) (lf 57727112241189)) (lf 9445602264933327044768) (lf 139103053766813)) (node (node (lf 117108525703317) (lf 10201636888) (lf 117108525703317) (lf 117108525703317)) (lf 16040468655) (lf 57729796874311) (lf 9445746396616225063072)) (node (node (lf 981886983952629915) (lf 16912539772) (lf 981886983952629915) (lf 981886983952629915)) (lf 34088216215574) (lf 53331750412361) (lf 7181459499)) (node (node (lf 8265006124671624773776) (lf 109963242962996) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 95509714816837451367415836) (lf 119311441764553) (lf 6577340466)))) (node (node (node (node (lf 1597573) (lf 138554170359994) (lf 1597573) (lf 1597573)) (node (lf 29140078370853) (lf 131953878499386) (lf 29140078370853) (lf 29140078370853)) (lf 9298023808194401632412) (lf 8265118743802991411352)) (node (node (lf 1695919) (lf 3227943) (lf 1695919) (lf 1695919)) (node (lf 828759099802173604) (lf 136355146301546) (lf 828759099802173604) (lf 828759099802173604)) (lf 55530505183301) (lf 53332690001951)) (node (node (lf 711652314142883974) (lf 15301910628) (lf 711652314142883974) (lf 711652314142883974)) (lf 132504104607919) (lf 1663051) (lf 1876132)) (node (node (lf 14832345237) (lf 15033573472) (lf 14832345237) (lf 14832345237)) (lf 66524816023577) (lf 8855446076609906966672) (lf 8389435437))) (node (node (node (lf 1613957) (lf 141303956250817) (lf 1613957) (lf 1613957)) (node (lf 6641602578041397330052) (lf 119860189937736) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 106115691405471) (lf 14832853195)) (node (node (lf 1812127763) (lf 3342661) (lf 1812127763) (lf 1812127763)) (lf 837765199746654370) (lf 8412634141899923931268) (lf 1008928926440472734)) (node (node (lf 119307280507029) (lf 11275395112) (lf 119307280507029) (lf 119307280507029)) (lf 417811) (lf 663629) (lf 130857387475110)) (node (node (lf 14966595743) (lf 105563317338136) (lf 14966595743) (lf 14966595743)) (lf 1116998273120665752) (lf 414377900465750036) (lf 132507192090831))) (node (node (node (lf 7379382255801213173892) (lf 3227913) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 88859811084653856798556166) (lf 138552693194836) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 106115557171377) (lf 68725987057693)) (node (node (lf 46732801187861) (lf 3228009) (lf 46732801187861) (lf 46732801187861)) (lf 12684992677) (lf 118211393167559) (lf 141302345490593)) (node (node (lf 50031738707987) (lf 15033491552) (lf 50031738707987) (lf 50031738707987)) (lf 103915996881045) (lf 4058707078566841499718) (lf 66527500738601)) (node (node (lf 53330676293657) (lf 116559507521576) (lf 53330676293657) (lf 53330676293657)) (lf 33539064504349) (lf 47834259308566) (lf 141303419363505))) (node (node (node (lf 385041) (lf 3326229) (lf 385041) (lf 385041)) (node (lf 57727649128485) (lf 125359358771296) (lf 57727649128485) (lf 57727649128485)) (lf 5033730115) (lf 139103322218701)) (node (node (lf 7822122132367603810436) (lf 12080685108) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 16040452263) (lf 360328107062231048) (lf 6778806307)) (node (node (lf 4093878299) (lf 11275477032) (lf 4093878299) (lf 4093878299)) (lf 3825639449) (lf 62127843418185) (lf 130857655943338)) (node (node (lf 2617548835) (lf 123157382692916) (lf 2617548835) (lf 2617548835)) (lf 139101174472891) (lf 136904298930391) (lf 991288)))) (node (node (node (node (lf 1335443) (lf 17249050845) (lf 1335443) (lf 1335443)) (node (lf 88253503491431971867082756) (lf 116561118134336) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 4362592315) (lf 9150593986187708924056)) (node (node (lf 270353) (lf 3260715) (lf 270353) (lf 270353)) (node (lf 828759099802157192) (lf 138555109113976) (lf 828759099802157192) (lf 828759099802157192)) (lf 97926681115943859833552900) (lf 6376087631)) (node (node (lf 1253401) (lf 15704563818) (lf 1253401) (lf 1253401)) (lf 132504104607913) (lf 58829979607107) (lf 1892455)) (node (node (lf 2214846491) (lf 15436226662) (lf 2214846491) (lf 2214846491)) (lf 106115288703129) (lf 5704933395) (lf 62129856929895))) (node (node (node (lf 581639) (lf 1157563659344150720) (lf 581639) (lf 581639)) (node (lf 8412526040113757855876) (lf 128656283091016) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 105015844126878) (lf 53332555817037)) (node (node (lf 3025491222364862709779) (lf 3162443) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 3288703019) (lf 47833655337027) (lf 53332555735073)) (node (node (lf 119307817394325) (lf 12483354682) (lf 119307817394325) (lf 119307817394325)) (lf 33538661834773) (lf 14027432139) (lf 57731273498697)) (node (node (lf 12819095703) (lf 119856968712216) (lf 12819095703) (lf 12819095703)) (lf 279256166205636650) (lf 119311307415701) (lf 131407411994831))) (node (node (node (lf 630801) (lf 3260685) (lf 630801) (lf 630801)) (node (lf 127005338427555) (lf 126458199326806) (lf 127005338427555) (lf 127005338427555)) (lf 141300197728417) (lf 105181121517887267174711324)) (node (node (lf 83418980840616371656237060) (lf 3252619) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (lf 3288719399) (lf 127008023044291) (lf 141302345474257)) (node (node (lf 102815008792731) (lf 15436144742) (lf 102815008792731) (lf 102815008792731)) (lf 103366241058964) (lf 16040730831) (lf 62129453998121)) (node (node (lf 106113677910169) (lf 125355600674856) (lf 106113677910169) (lf 106113677910169)) (lf 35738221977645) (lf 119311441649815) (lf 140753663541424))) (node (node (node (lf 385055) (lf 3162395) (lf 385055) (lf 385055)) (node (lf 3837138962656239321096) (lf 136354475212896) (lf 3837138962656239321096) (lf 3837138962656239321096)) (lf 6644392003) (lf 9298167940976811344076)) (node (node (lf 1677910035) (lf 12885991488) (lf 1677910035) (lf 1677910035)) (lf 62125695688749) (lf 468418346611146760) (lf 7181459523)) (node (node (lf 6241394717) (lf 12483436602) (lf 6241394717) (lf 6241394717)) (lf 8120705081) (lf 101553901283135817486237712) (lf 7584178221)) (node (node (lf 3422871587) (lf 131953475846196) (lf 3422871587) (lf 3422871587)) (lf 139100906021037) (lf 136903762043033) (lf 17181909208))))) (node (node (node (node (node (lf 286727) (lf 140754200232120) (lf 286727) (lf 286727)) (node (lf 11476967587) (lf 116560715481146) (lf 11476967587) (lf 11476967587)) (lf 139101174472877) (lf 119311307448473)) (node (node (lf 1433745) (lf 3211553) (lf 1433745) (lf 1433745)) (node (lf 101716168335525) (lf 136354743648356) (lf 101716168335525) (lf 101716168335525)) (lf 111063963566275) (lf 9298167940976408625308)) (node (node (lf 5838659603) (lf 14362001413) (lf 5838659603) (lf 5838659603)) (lf 62125695672361) (lf 114912455614601) (lf 6778806341)) (node (node (lf 10537361557) (lf 14227767313) (lf 10537361557) (lf 10537361557)) (lf 35737953542169) (lf 132506252353743) (lf 8389484589))) (node (node (node (lf 73733) (lf 141304224751857) (lf 73733) (lf 73733)) (node (lf 99517413499043) (lf 126456722931776) (lf 99517413499043) (lf 99517413499043)) (lf 532543) (lf 50033349713947)) (node (node (lf 1450129) (lf 3309873) (lf 1450129) (lf 1450129)) (lf 58827026554915) (lf 125907840311491) (lf 123710025195727)) (node (node (lf 18143619751945) (lf 16912449541) (lf 18143619751945) (lf 18143619751945)) (lf 8855301943827363070096) (lf 1053955576194228418) (lf 495453140528185382)) (node (node (lf 4228112411) (lf 16643981329) (lf 4228112411) (lf 4228112411)) (lf 106115288604825) (lf 6107586579) (lf 7584210991))) (node (node (node (lf 1122313) (lf 3195139) (lf 1122313) (lf 1122313)) (node (lf 3154452519) (lf 119860995244116) (lf 3154452519) (lf 3154452519)) (lf 292768064666468384) (lf 51133398294557)) (node (node (lf 1220629) (lf 3211601) (lf 1220629) (lf 1220629)) (lf 401453) (lf 47834057990211) (lf 53332488618016)) (node (node (lf 7969822186296669536392) (lf 14227767303) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 270246767524986900) (lf 990906280989769924) (lf 66527500755017)) (node (node (lf 35736342749213) (lf 131951596797976) (lf 35736342749213) (lf 35736342749213)) (lf 855787295844155546) (lf 120960574849172) (lf 1076488969238724782))) (node (node (node (lf 1286277) (lf 3244303) (lf 1286277) (lf 1286277)) (node (lf 26940786663461) (lf 123159932829786) (lf 26940786663461) (lf 26940786663461)) (lf 9445602264933595545776) (lf 121510733455565)) (node (node (lf 117108525670547) (lf 1089553) (lf 117108525670547) (lf 117108525670547)) (lf 4058562945784431853606) (lf 1646665) (lf 9445746397716005191840)) (node (node (lf 120407194820755) (lf 16643981319) (lf 120407194820755) (lf 120407194820755)) (lf 34088618967062) (lf 16040845519) (lf 7449960523)) (node (node (lf 123708011454617) (lf 138549740404776) (lf 123708011454617) (lf 123708011454617)) (lf 68723570810925) (lf 999917878962077846) (lf 811091)))) (node (node (node (node (lf 9518817198302440767492) (lf 1925339) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 29139809902627) (lf 125356808634426) (lf 29139809902627) (lf 29139809902627)) (lf 7084401006900703232156) (lf 136904298930329)) (node (node (lf 1695879) (lf 3309861) (lf 1695879) (lf 1695879)) (node (lf 101716705222821) (lf 136354877866086) (lf 101716705222821) (lf 101716705222821)) (lf 46734412128323) (lf 6510338139)) (node (node (lf 118207768879251) (lf 15033171973) (lf 118207768879251) (lf 118207768879251)) (lf 91882494582086001678942224) (lf 972888033719779464) (lf 6778560549)) (node (node (lf 12684894365) (lf 14630469649) (lf 12684894365) (lf 12684894365)) (lf 66524279119897) (lf 132506252353737) (lf 8389533773))) (node (node (node (lf 1122437) (lf 141304224686273) (lf 1122437) (lf 1122437)) (node (lf 125905692598437) (lf 138551351017536) (lf 125905692598437) (lf 125905692598437)) (lf 516143) (lf 414381199000682522)) (node (node (lf 1812111379) (lf 3350935) (lf 1812111379) (lf 1812111379)) (lf 102815948431523) (lf 125908377215173) (lf 122610245099727)) (node (node (lf 252219172996677640) (lf 10200743943) (lf 252219172996677640) (lf 252219172996677640)) (lf 3557187603) (lf 630859) (lf 15973802150)) (node (node (lf 10805829787) (lf 92369177608216) (lf 10805829787) (lf 10805829787)) (lf 864792845361676440) (lf 50583239802948) (lf 7449927759))) (node (node (node (lf 79791760605864921497911300) (lf 3293443) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 56628003266595) (lf 128657088397396) (lf 56628003266595) (lf 56628003266595)) (lf 106115691389089) (lf 68725987057749)) (node (node (lf 29139004497941) (lf 3318163) (lf 29139004497941) (lf 29139004497941)) (lf 11611234469) (lf 113812943986883) (lf 123710025179345)) (node (node (lf 50029859676187) (lf 14630469639) (lf 50029859676187) (lf 50029859676187)) (lf 103916265447589) (lf 5302214727) (lf 62129454227529)) (node (node (lf 35736342732825) (lf 102265856147496) (lf 35736342732825) (lf 35736342732825)) (lf 35738222026781) (lf 47834326425623) (lf 62129454063665))) (node (node (node (lf 1679533) (lf 3227925) (lf 1679533) (lf 1679533)) (node (lf 26940786663433) (lf 131956025983066) (lf 26940786663433) (lf 26940786663433)) (lf 9445602263833815416992) (lf 123709890928845)) (node (node (lf 117110136316053) (lf 11274616837) (lf 117110136316053) (lf 117110136316053)) (lf 11745452199) (lf 57729796874309) (lf 6913040483)) (node (node (lf 1286173) (lf 10200743953) (lf 1286173) (lf 1286173)) (lf 1515577) (lf 62127843434569) (lf 7181262891)) (node (node (lf 8265006124671624741008) (lf 116560312827956) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 106115557187765) (lf 136903762043093) (lf 2039929)))) (node (node (node (node (lf 1204359) (lf 2072701) (lf 1204359) (lf 1204359)) (node (lf 55528357437477) (lf 136351925076026) (lf 55528357437477) (lf 55528357437477)) (lf 9298010295745849426076) (lf 9150593986187843240088)) (node (node (lf 927837191354318982) (lf 3309863) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 792726454291169416) (lf 138554169589866) (lf 792726454291169416) (lf 792726454291169416)) (lf 55531042054213) (lf 6510338127)) (node (node (lf 963853893275631750) (lf 15435874309) (lf 963853893275631750) (lf 963853893275631750)) (lf 106114751766697) (lf 50033081294923) (lf 15369535652)) (node (node (lf 14832607389) (lf 15301640209) (lf 14832607389) (lf 14832607389)) (lf 66524279021593) (lf 5839167571) (lf 13429734147099646853164))) (node (node (node (lf 73735) (lf 141303956119745) (lf 73735) (lf 73735)) (node (lf 8412490009117514285188) (lf 123158724870216) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 105565935583406) (lf 999920078253801626)) (node (node (lf 5570224147) (lf 3162439) (lf 5570224147) (lf 5570224147)) (lf 1053937981860438178) (lf 8412670172895966150788) (lf 1004422578034032798)) (node (node (lf 101715631349911) (lf 12080021511) (lf 101715631349911) (lf 101715631349911)) (lf 3959840803) (lf 6241755205) (lf 130857387475110)) (node (node (lf 10671579287) (lf 109961363914776) (lf 10671579287) (lf 10671579287)) (lf 1531963) (lf 50583239688212) (lf 132507192090799))) (node (node (node (lf 7379454313395251101828) (lf 3178765) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 96218610196643) (lf 119861129461846) (lf 96218610196643) (lf 96218610196643)) (lf 141300197728441) (lf 68725718556749)) (node (node (lf 83417800140907063963435012) (lf 3309933) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 846773498580123812) (lf 127007486189767) (lf 123709890961617)) (node (node (lf 10404224882845128286226) (lf 15301640199) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 103366442524836) (lf 14027448523) (lf 57731139051561)) (node (node (lf 87045020344130017658339344) (lf 117659019165736) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 68723570860085) (lf 51682885550102) (lf 132507191877809))) (node (node (node (lf 647185) (lf 3162391) (lf 647185) (lf 647185)) (node (lf 57728185999397) (lf 126458870415456) (lf 57728185999397) (lf 57728185999397)) (lf 5570601027) (lf 139103322218653)) (node (node (lf 7822230220957683957892) (lf 12482723845) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 16040583343) (lf 3837283095438648967176) (lf 7181492323)) (node (node (lf 6241361947) (lf 12080021521) (lf 6241361947) (lf 6241361947)) (lf 8120639541) (lf 62128917192781) (lf 7584178277)) (node (node (lf 2885984291) (lf 125356405981236) (lf 2885984291) (lf 2885984291)) (lf 103916399665325) (lf 123709622509721) (lf 8121024568)))) (node (node (node (node (lf 1597587) (lf 17249050813) (lf 1597587) (lf 1597587)) (node (lf 88255274378863047984037892) (lf 117660629778496) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 35738356244511) (lf 1794139)) (node (node (lf 401425) (lf 3309867) (lf 401425) (lf 401425)) (lf 1400875) (lf 112713432342723) (lf 6376087583)) (node (node (lf 18143619768341) (lf 16107044869) (lf 18143619768341) (lf 18143619768341)) (lf 7084346957107568115856) (lf 12175256455500821782594) (lf 56631493189671)) (node (node (lf 2214846487) (lf 15704342545) (lf 2214846487) (lf 2214846487)) (lf 136902151184565) (lf 6107619411) (lf 7584211051))) (node (node (node (lf 1122439) (lf 1157563658807279808) (lf 1122439) (lf 1122439)) (node (lf 1368103) (lf 131954818023496) (lf 1368103) (lf 1368103)) (lf 1581121) (lf 68725987057755)) (node (node (lf 10134659219) (lf 3195211) (lf 10134659219) (lf 10134659219)) (lf 3020251173) (lf 56629748359235) (lf 53332622934096)) (node (node (lf 119309428007061) (lf 12885426183) (lf 119309428007061) (lf 119309428007061)) (lf 33538930286613) (lf 13758980293) (lf 57731273498665)) (node (node (lf 14966579351) (lf 123155503644696) (lf 14966579351) (lf 14966579351)) (lf 279256166205636634) (lf 121510330671253) (lf 131407411994799))) (node (node (node (lf 9887797121271134814212) (lf 3293453) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 783718705347707014) (lf 128657222615126) (lf 783718705347707014) (lf 783718705347707014)) (lf 106115288670369) (lf 123709890978005)) (node (node (lf 86321931657363) (lf 3187075) (lf 86321931657363) (lf 86321931657363)) (lf 4228259887) (lf 127008023109831) (lf 123709622460577)) (node (node (lf 120407194837147) (lf 15704342535) (lf 120407194837147) (lf 120407194837147)) (lf 846777897163456660) (lf 13893198023) (lf 66527500509225)) (node (node (lf 123705863954585) (lf 126455112319016) (lf 123705863954585) (lf 123705863954585)) (lf 35738221977629) (lf 122609976533143) (lf 132507124760752))) (node (node (node (lf 647199) (lf 3195163) (lf 647199) (lf 647199)) (node (lf 3837174991453258285064) (lf 138553498501216) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 3615931174303144902723) (lf 8265136760400524181660)) (node (node (lf 47830433718291) (lf 13422362629) (lf 47830433718291) (lf 47830433718291)) (lf 35737416622121) (lf 114912455614661) (lf 7181459491)) (node (node (lf 4093878293) (lf 12885426193) (lf 4093878293) (lf 4093878293)) (lf 3825541145) (lf 101553901350691461298487312) (lf 8389484645)) (node (node (lf 6644097059) (lf 136351522422836) (lf 6644097059) (lf 6644097059)) (lf 139100906021021) (lf 123709622493385) (lf 17181909176))))) (node (node (node (node (node (lf 286739) (lf 2072811) (lf 286739) (lf 286739)) (node (lf 11476983971) (lf 117660227125306) (lf 11476983971) (lf 11476983971)) (lf 139101174472861) (lf 136903762026649)) (node (node (lf 1695889) (lf 3277089) (lf 1695889) (lf 1695889)) (node (lf 92919941079177) (lf 138553766936676) (lf 92919941079177) (lf 92919941079177)) (lf 1613893) (lf 1826911)) (node (node (lf 5838725143) (lf 14362386518) (lf 5838725143) (lf 5838725143)) (lf 62126769446957) (lf 119311039013061) (lf 6778806309)) (node (node (lf 12684861595) (lf 14228267092) (lf 12684861595) (lf 12684861595)) (lf 66524816023605) (lf 123709085556937) (lf 8389533797))) (node (node (node (lf 172037) (lf 141304224751841) (lf 172037) (lf 172037)) (node (lf 125905692565667) (lf 128655746220096) (lf 125905692565667) (lf 125905692565667)) (lf 516155) (lf 423388948615282762)) (node (node (lf 1712273) (lf 3211577) (lf 1712273) (lf 1712273)) (lf 58827831894059) (lf 125908377182403) (lf 123710025195679)) (node (node (lf 252219172996694036) (lf 16912523388) (lf 252219172996694036) (lf 252219172996694036)) (lf 434227) (lf 1679437) (lf 495452590436827174)) (node (node (lf 6375596059) (lf 16644186232) (lf 6375596059) (lf 6375596059)) (lf 136902151184553) (lf 1744981) (lf 7449960551))) (node (node (node (lf 40134926082057) (lf 3219847) (lf 40134926082057) (lf 40134926082057)) (node (lf 56628003282983) (lf 123159530176596) (lf 56628003282983) (lf 56628003282983)) (lf 292768064398032928) (lf 68725718605901)) (node (node (lf 29138736029715) (lf 3342673) (lf 29138736029715) (lf 29138736029715)) (lf 4094009381) (lf 56630687883331) (lf 123710025212121)) (node (node (lf 7969822190145161576584) (lf 14228185172) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 252230719546621972) (lf 1695823) (lf 66527500754985)) (node (node (lf 35736342749209) (lf 136349643374616) (lf 35736342749209) (lf 35736342749209)) (lf 1548349) (lf 990910679573102740) (lf 1974385))) (node (node (node (lf 1679493) (lf 3260687) (lf 1679493) (lf 1679493)) (node (lf 31338833174565) (lf 125358956118106) (lf 31338833174565) (lf 31338833174565)) (lf 9445602264933595545760) (lf 139103053766869)) (node (node (lf 117110136283283) (lf 1187973) (lf 117110136283283) (lf 117110136283283)) (lf 11879702695) (lf 44535120453701) (lf 9445746397716005126304)) (node (node (lf 837756402579759250) (lf 16644104312) (lf 837756402579759250) (lf 837756402579759250)) (lf 30789681332246) (lf 1712209) (lf 7449960491)) (node (node (lf 7084274890716363292816) (lf 102266661453876) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 68723570810909) (lf 122060220711062) (lf 811059)))) (node (node (node (node (lf 1204357) (lf 1925307) (lf 1204357) (lf 1204357)) (node (lf 55528088969251) (lf 126456320278586) (lf 55528088969251) (lf 55528088969251)) (lf 9298023808194401697964) (lf 136903761928345)) (node (node (lf 1433759) (lf 3162407) (lf 1433759) (lf 1433759)) (node (lf 101716705222793) (lf 138553901154406) (lf 101716705222793) (lf 101716705222793)) (lf 55531042021443) (lf 53332690001999)) (node (node (lf 118208171548823) (lf 15033475168) (lf 118208171548823) (lf 118208171548823)) (lf 106114751783081) (lf 972891882211819656) (lf 468429893160960036)) (node (node (lf 14832378013) (lf 14630920282) (lf 14832378013) (lf 14832378013)) (lf 35737953443865) (lf 8265082710607389065360) (lf 8389533741))) (node (node (node (lf 1220741) (lf 141304224555201) (lf 1220741) (lf 1220741)) (node (lf 125906229469349) (lf 116561655005256) (lf 125906229469349) (lf 125906229469349)) (lf 516127) (lf 423388398255423514)) (node (node (lf 3422724115) (lf 3178821) (lf 3422724115) (lf 3422724115)) (lf 129204227498147) (lf 125908377247941) (lf 122610245099679)) (node (node (lf 88520954929301) (lf 10201653272) (lf 88520954929301) (lf 88520954929301)) (lf 483379) (lf 5436448837) (lf 130857387475110)) (node (node (lf 10805829783) (lf 98966247473176) (lf 10805829783) (lf 10805829783)) (lf 1116998273120764072) (lf 50583239802900) (lf 7449927727))) (node (node (node (lf 110512261243017) (lf 3326211) (lf 110512261243017) (lf 110512261243017)) (node (lf 6912532515) (lf 131955623329876) (lf 6912532515) (lf 6912532515)) (lf 141300197744825) (lf 53332555767837)) (node (node (lf 46731190542357) (lf 3228003) (lf 46731190542357) (lf 46731190542357)) (lf 11879686309) (lf 118210990497987) (lf 123710025179297)) (node (node (lf 50031738724379) (lf 14630838362) (lf 50031738724379) (lf 50031738724379)) (lf 103916265447573) (lf 6375989323) (lf 62129454227497)) (node (node (lf 53328528777241) (lf 105564391079976) (lf 53328528777241) (lf 53328528777241)) (lf 68723839311931) (lf 51682885648454) (lf 508967238012370992))) (node (node (node (lf 918828892453732484) (lf 3277077) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 57727649128487) (lf 136354072559706) (lf 57727649128487) (lf 57727649128487)) (lf 1597507) (lf 139103322218709)) (node (node (lf 117110136348821) (lf 11275378728) (lf 117110136348821) (lf 117110136348821)) (lf 16040452267) (lf 44535120437257) (lf 7181475939)) (node (node (lf 2214830107) (lf 10201735192) (lf 2214830107) (lf 2214830107)) (lf 4362543157) (lf 62128917192783) (lf 58830516477995)) (node (node (lf 8265006124671490523280) (lf 117659824472116) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 106115557187757) (lf 119311441764505) (lf 991336)))) (node (node (node (node (lf 1335431) (lf 8389369917) (lf 1335431) (lf 1335431)) (node (lf 55528894308389) (lf 138550948364346) (lf 55528894308389) (lf 55528894308389)) (lf 9298023808193998979228) (lf 9150562459341049888920)) (node (node (lf 1187857) (lf 3162411) (lf 1187857) (lf 1187857)) (node (lf 828755251310133384) (lf 136355548954736) (lf 828755251310133384) (lf 828755251310133384)) (lf 55531042086981) (lf 6510338079)) (node (node (lf 963857191877664902) (lf 15436128358) (lf 963857191877664902) (lf 963857191877664902)) (lf 132503030833321) (lf 58829979623499) (lf 15369535652)) (node (node (lf 8117414157133615939732) (lf 15302008932) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 94300641436780481642561560) (lf 6107603027) (lf 13429788193593710182444))) (node (node (node (lf 188423) (lf 141303419248833) (lf 188423) (lf 188423)) (node (lf 8412526037914533249156) (lf 125357748158536) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 105565935583390) (lf 1810525)) (node (node (lf 3422773267) (lf 3211591) (lf 3422773267) (lf 3422773267)) (lf 1053944578930204834) (lf 1630279) (lf 1843297)) (node (node (lf 119307817394327) (lf 12080701492) (lf 119307817394327) (lf 119307817394327)) (lf 3959840787) (lf 630853) (lf 62129454243941)) (node (node (lf 12819095707) (lf 116558433779736) (lf 12819095707) (lf 12819095707)) (lf 33539064422427) (lf 121510599237829) (lf 132507192058063))) (node (node (node (lf 237585) (lf 3195149) (lf 237585) (lf 237585)) (node (lf 127004935774371) (lf 123159664394326) (lf 127004935774371) (lf 127004935774371)) (lf 106115557105825) (lf 68725718556701)) (node (node (lf 83418980732527781374738436) (lf 3342701) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1433647) (lf 127008023060679) (lf 141302345474265)) (node (node (lf 10404368998033204142098) (lf 15301927012) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 103366442524820) (lf 14027448519) (lf 66528037642313)) (node (node (lf 87046200935750735069642768) (lf 119858042454056) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 68723570860077) (lf 423386199232135190) (lf 141303419117745))) (node (node (node (lf 253959) (lf 3211543) (lf 253959) (lf 253959)) (node (lf 2066251531580122365960) (lf 128657893703776) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 6644342851) (lf 139103053717709)) (node (node (lf 7822230220957885309060) (lf 12483338298) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 8781505959783715651750) (lf 468414498119122952) (lf 6913024067)) (node (node (lf 2214830101) (lf 12080783412) (lf 2214830101) (lf 2214830101)) (lf 4362543145) (lf 62128917192777) (lf 8389533803)) (node (node (lf 6644080675) (lf 126455917625396) (lf 6644080675) (lf 6644080675)) (lf 103916399665309) (lf 136903762043081) (lf 8121024568)))) (node (node (node (node (lf 1597603) (lf 16980353213) (lf 1597603) (lf 1597603)) (node (lf 88255274414894044026257412) (lf 119859653066816) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 4362592315) (lf 52233044189211)) (node (node (lf 663569) (lf 3178801) (lf 663569) (lf 663569)) (lf 32438747504683) (lf 117111478853827) (lf 6376054863)) (node (node (lf 31337759301653) (lf 16107217008) (lf 31337759301653) (lf 31337759301653)) (lf 8855234388183685070992) (lf 12175328513094859710530) (lf 495453140528414790)) (node (node (lf 4228128799) (lf 15704662122) (lf 4228128799) (lf 4228128799)) (lf 101716973658265) (lf 5839151171) (lf 7584211047))) (node (node (node (lf 1237127) (lf 1157561459784024256) (lf 1237127) (lf 1237127)) (node (lf 25841275035683) (lf 136352864600136) (lf 25841275035683) (lf 25841275035683)) (lf 35738222010401) (lf 53332555816989)) (node (node (lf 10403094675) (lf 3244363) (lf 10403094675) (lf 10403094675)) (lf 368683) (lf 47834058006599) (lf 53332622934048)) (node (node (lf 6789122479188201341064) (lf 12886007872) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 31339638464533) (lf 14027432133) (lf 66528037642343)) (node (node (lf 14966841503) (lf 125354526933016) (lf 14966841503) (lf 14966841503)) (lf 279256166205571098) (lf 120960776315076) (lf 1080995317913796814))) (node (node (node (lf 1286289) (lf 3326221) (lf 1286289) (lf 1286289)) (node (lf 1035920284480454790) (lf 131955757547606) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 141300197695665) (lf 123709890977997)) (node (node (lf 99516071190675) (lf 3219847) (lf 99516071190675) (lf 99516071190675)) (lf 3154468903) (lf 7896134315035445444742) (lf 141302345375905)) (node (node (lf 102814874558611) (lf 15704580202) (lf 102814874558611) (lf 102814874558611)) (lf 3825623063) (lf 16040714443) (lf 108807751456828358694338600)) (node (node (lf 123708011454623) (lf 128654135607336) (lf 123708011454623) (lf 123708011454623)) (lf 68723839311925) (lf 122060287959238) (lf 1153054011731607728))) (node (node (node (lf 647215) (lf 3244315) (lf 647215) (lf 647215)) (node (lf 3837174995301750325256) (lf 126459138850916) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 13356277955) (lf 9298167940976811344028)) (node (node (lf 2080579607) (lf 13422862408) (lf 2080579607) (lf 2080579607)) (lf 62125695688745) (lf 119310502125765) (lf 106993846205060452603936802)) (node (node (lf 6241361941) (lf 12886089792) (lf 6241361941) (lf 6241361941)) (lf 8120639529) (lf 114912858317001) (lf 7181475917)) (node (node (lf 6644129827) (lf 138550545711156) (lf 6644129827) (lf 6644129827)) (lf 106115557138605) (lf 136904298930389) (lf 140754200232120))))) (node (node (node (node (node (lf 548883) (lf 2072795) (lf 548883) (lf 548883)) (node (lf 93469629776035) (lf 119859250413626) (lf 93469629776035) (lf 93469629776035)) (lf 139100905971885) (lf 136904298930377)) (node (node (lf 1302663) (lf 3178789) (lf 1302663) (lf 1302663)) (node (lf 101716705222823) (lf 128658296356966) (lf 101716705222823) (lf 101716705222823)) (lf 46734143692867) (lf 53332690034775)) (node (node (lf 84023517438318590189256710) (lf 14630469637) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 62126769446953) (lf 972891882211819716) (lf 55531981545509)) (node (node (lf 14832345243) (lf 14362001425) (lf 14832345243) (lf 14832345243)) (lf 31339638497305) (lf 132505178579145) (lf 7584129101))) (node (node (node (lf 303109) (lf 141304224751809) (lf 303109) (lf 303109)) (node (lf 125906229436579) (lf 131954281152576) (lf 125906229436579) (lf 125906229436579)) (lf 4228341807) (lf 423388948615282714)) (node (node (lf 1204243) (lf 3277117) (lf 1204243) (lf 1204243)) (lf 58827831861283) (lf 117111747322053) (lf 123710025162959)) (node (node (lf 252215324504653832) (lf 1187847) (lf 252215324504653832) (lf 252215324504653832)) (lf 3959857203) (lf 5436448843) (lf 131407143297191)) (node (node (lf 6375596055) (lf 16912449553) (lf 6375596055) (lf 6375596055)) (lf 136902151184537) (lf 51132995624981) (lf 7449960527))) (node (node (node (lf 79790579942186610048679940) (lf 3227907) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 6912548903) (lf 125358553464916) (lf 6912548903) (lf 6912548903)) (lf 292766964886405152) (lf 68725718605853)) (node (node (lf 46730922074131) (lf 3277149) (lf 46730922074131) (lf 46730922074131)) (lf 368677) (lf 56630687948871) (lf 123710025212113)) (node (node (lf 7969822190145161560200) (lf 14362001415) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 270245118056103956) (lf 5436465227) (lf 57731273269289)) (node (node (lf 53328528793625) (lf 138548666662936) (lf 53328528793625) (lf 53328528793625)) (lf 35738222026805) (lf 1761367) (lf 7584211025))) (node (node (node (lf 1417373) (lf 3293455) (lf 1417373) (lf 1417373)) (node (lf 22542605918217) (lf 126458467762266) (lf 22542605918217) (lf 22542605918217)) (lf 9445602264933595480224) (lf 121510733455517)) (node (node (lf 99516339658901) (lf 10200743941) (lf 99516339658901) (lf 99516339658901)) (lf 12819243183) (lf 57729259987013) (lf 9445746397715736690848)) (node (node (lf 981871590655615122) (lf 16912449543) (lf 981871590655615122) (lf 981871590655615122)) (lf 34088618868758) (lf 53331750412365) (lf 7181459531)) (node (node (lf 8264866511433774596240) (lf 105565196386356) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 95507501207548606221221916) (lf 123709622509781) (lf 679987)))) (node (node (node (node (lf 1335429) (lf 1794235) (lf 1335429) (lf 1335429)) (node (lf 55528894275619) (lf 128655343566906) (lf 55528894275619) (lf 55528894275619)) (lf 9298023808194401697948) (lf 9150593986187843240136)) (node (node (lf 1695903) (lf 3211559) (lf 1695903) (lf 1695903)) (node (lf 6789194545579406164104) (lf 131957099724906) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 46734412161093) (lf 6510338135)) (node (node (lf 118208171532435) (lf 15301640197) (lf 118208171532435) (lf 118208171532435)) (lf 132503030849705) (lf 972891882211803272) (lf 1876164)) (node (node (lf 12684861589) (lf 15033171985) (lf 12684861589) (lf 12684861589)) (lf 66524816023593) (lf 8855378520966094717072) (lf 8389435469))) (node (node (node (lf 1351813) (lf 141303956250849) (lf 1351813) (lf 1351813)) (node (lf 125906229502117) (lf 117661166649416) (lf 125906229502117) (lf 125906229502117)) (lf 106115691405487) (lf 14967087323)) (node (node (lf 5570207763) (lf 3227973) (lf 5570207763) (lf 5570207763)) (lf 129204361715875) (lf 7822338331541218279556) (lf 1008928926708908190)) (node (node (lf 101715094462613) (lf 11274616839) (lf 101715094462613) (lf 101715094462613)) (lf 417827) (lf 6241787981) (lf 15503769766)) (node (node (lf 12819112095) (lf 102264782405656) (lf 12819112095) (lf 12819112095)) (lf 1116994424494424216) (lf 46734747664404) (lf 132507192090855))) (node (node (node (lf 6198790635083801870468) (lf 3211529) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 6912598055) (lf 136353669906516) (lf 6912598055) (lf 6912598055)) (lf 141300197744817) (lf 68725987057741)) (node (node (lf 46732801155093) (lf 3178857) (lf 46732801155093) (lf 46732801155093)) (lf 12685025453) (lf 127007083520195) (lf 141302345490641)) (node (node (lf 50031738740763) (lf 15033171975) (lf 50031738740763) (lf 50031738740763)) (lf 101716973625493) (lf 6375989319) (lf 66527500738633)) (node (node (lf 53330676293661) (lf 109962437656616) (lf 53330676293661) (lf 53330676293661)) (lf 33539064504365) (lf 51682885648406) (lf 141303419363537))) (node (node (node (lf 253969) (lf 3293461) (lf 253969) (lf 253969)) (node (lf 31339370061861) (lf 138553095848026) (lf 31339370061861) (lf 31339370061861)) (lf 4765294659) (lf 123709890928797)) (node (node (lf 6641530511650192507012) (lf 12080021509) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12819226791) (lf 468418346611163204) (lf 6778806339)) (node (node (lf 1946378261) (lf 11274616849) (lf 1946378261) (lf 1946378261)) (lf 3825639465) (lf 53331750395977) (lf 495454789460115498)) (node (node (lf 1335331) (lf 119858847760436) (lf 1335331) (lf 1335331)) (lf 106115557187741) (lf 123709622509769) (lf 8121024568)))) (node (node (node (node (lf 1597575) (lf 8389361724) (lf 1597575) (lf 1597575)) (node (lf 55528894341157) (lf 109964048269376) (lf 55528894341157) (lf 55528894341157)) (lf 1564735) (lf 9150593986187843141784)) (node (node (lf 139273) (lf 3244331) (lf 139273) (lf 139273)) (node (lf 828759099802173576) (lf 138554572243056) (lf 828759099802173576) (lf 828759099802173576)) (lf 97926681079912863791333380) (lf 6376087639)) (node (node (lf 963857191810515078) (lf 15704342533) (lf 963857191810515078) (lf 963857191810515078)) (lf 132504104607917) (lf 58829979639883) (lf 15369535652)) (node (node (lf 1302559) (lf 15435874321) (lf 1302559) (lf 1302559)) (lf 106115288703145) (lf 5704933443) (lf 1957999))) (node (node (node (lf 319495) (lf 1157563659344281824) (lf 319495) (lf 319495)) (node (lf 8412526040113556504708) (lf 126457259802696) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 105565935485086) (lf 53332555817045)) (node (node (lf 5570256915) (lf 3342663) (lf 5570256915) (lf 5570256915)) (lf 1417261) (lf 43435608825923) (lf 53332690051105)) (node (node (lf 101715631349909) (lf 12482723847) (lf 101715631349909) (lf 101715631349909)) (lf 1482805) (lf 761933) (lf 66527500755045)) (node (node (lf 14966579355) (lf 117657945423896) (lf 14966579355) (lf 14966579355)) (lf 32439015923739) (lf 121510599237781) (lf 132507192058031))) (node (node (node (lf 368657) (lf 3244301) (lf 368657) (lf 368657)) (node (lf 127005338443943) (lf 125358687682646) (lf 127005338443943) (lf 127005338443943)) (lf 141300197728433) (lf 105180088500219139439820828)) (node (node (lf 83418980840616371454885892) (lf 3285391) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 3288719403) (lf 127007486173379) (lf 123709890961569)) (node (node (lf 87421711769747) (lf 15435874311) (lf 87421711769747) (lf 87421711769747)) (lf 101167217803412) (lf 14966989007) (lf 66528037642281)) (node (node (lf 87046201075363972919820304) (lf 123156577386536) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 68723570860061) (lf 122610110881991) (lf 140753663541456))) (node (node (node (lf 385031) (lf 3277079) (lf 385031) (lf 385031)) (node (lf 3837174995301750325284) (lf 131956428636256) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 6644359235) (lf 139103053717661)) (node (node (lf 1237015) (lf 12885426181) (lf 1237015) (lf 1237015)) (lf 1450033) (lf 468418346611163144) (lf 6913024035)) (node (node (lf 4093911069) (lf 12482723857) (lf 4093911069) (lf 4093911069)) (lf 4362543129) (lf 101553310987325458780586000) (lf 7584178253)) (node (node (lf 2886000675) (lf 128654940913716) (lf 2886000675) (lf 2886000675)) (lf 139100906021045) (lf 119311441666201) (lf 141303956054201)))) (node (node (node (node (lf 873787397950718084) (lf 141304224522429) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 99517145063587) (lf 123158187999296) (lf 99517145063587) (lf 99517145063587)) (lf 4362592303) (lf 51133398278171)) (node (node (lf 1187977) (lf 3211569) (lf 1187977) (lf 1187977)) (lf 58827831877675) (lf 125907571876035) (lf 6376054815)) (node (node (lf 18143619768329) (lf 16643981317) (lf 18143619768329) (lf 18143619768329)) (lf 8855301943827497320592) (lf 120410416455883) (lf 495453140528414758)) (node (node (lf 6375612447) (lf 16107044881) (lf 6375612447) (lf 6375612447)) (lf 136901614280873) (lf 5839151123) (lf 62129856897103))) (node (node (node (lf 1368199) (lf 3162371) (lf 1368199) (lf 1368199)) (node (lf 2751782947) (lf 138551887888456) (lf 2751782947) (lf 2751782947)) (lf 292768064666533936) (lf 51133398294605)) (node (node (lf 10403111059) (lf 3342667) (lf 10403111059) (lf 10403111059)) (lf 3288703013) (lf 56630151028807) (lf 436900847076114464)) (node (node (lf 7969714099905612644488) (lf 13422362631) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 33538661720085) (lf 14832771277) (lf 62129454243913)) (node (node (lf 8191210140627843104918) (lf 126454038577176) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 270248416591036442) (lf 120960776315028) (lf 1080995317913796782))) (node (node (node (lf 1417361) (lf 3162383) (lf 1417361) (lf 1417361)) (node (lf 1035923583015338118) (lf 136353804124246) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 141300197630113) (lf 139103322218715)) (node (node (lf 117108257235091) (lf 1089543) (lf 117108257235091) (lf 117108257235091)) (lf 4228243499) (lf 8486430125394151096454) (lf 9445746397716005191888)) (node (node (lf 120407060603027) (lf 16107044871) (lf 120407060603027) (lf 120407060603027)) (lf 3825524759) (lf 14966972615) (lf 108807751488355205353373736)) (node (node (lf 106113677893785) (lf 131952670539816) (lf 106113677893785) (lf 106113677893785)) (lf 68723839311917) (lf 122060287959190) (lf 1153054011731607728))) (node (node (node (lf 9961593105864873607174) (lf 3277083) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 3837174995301750308872) (lf 128658162139236) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 13624713411) (lf 9298167940976811278492)) (node (node (lf 47830836387863) (lf 14227767301) (lf 47830836387863) (lf 47830836387863)) (lf 62126769446959) (lf 110514274869385) (lf 1876069)) (node (node (lf 6241624093) (lf 13422362641) (lf 6241624093) (lf 6241624093)) (lf 8120639513) (lf 123709085573321) (lf 7181475885)) (node (node (lf 3615787041520735256611) (lf 105565599039546) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 106115557138589) (lf 123709622493337) (lf 16711876792))))))
set_option maxRecDepth 524288 in
private def p2471399 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12d42e84c3182021742617c32506c5146e3b7852b0a3530b60e48421088930ae3d2871e98530e7c14c4c2781960d0a5acc0cf16b130961e3844098470e1419383c70681308660c899c983f214c02d4c1d86d61fca60dc0a501461f8260cc7731341305e3ba89a0982b164c609c0cf0b5930461c587f0981f12d42428508958f21045634c0d882e0f142334c0b89821732604c3dd102d301e0678342980b0a7c15386270c4a05340a885190a2a2b12601c0cf042a0e1c1a248b991b622e2207c47f0a7612ca206c40f00ce1032600c5890fc12cce2028b3297ff14f43874bfd8f6e09643954bfb83c219cc3714bf98eb21d0451e84d515152ee626d8bb897ef15042574bf5803a1364394872f0f6e096a5f9ca710be2295a5f8cbef146617c45174bef8bea181c52a4bed8a8212ca5f0cbe117da273c3a68a3497db1d643a589d897d71edc3ef4be9814202944c489910be21b9a5f0cbe115012f9e017803111fa1d4c389891097cb0e1c5f1c04502552f8651d875313bd2f7e5ef8a370ea6276a5efc7390e76273a5eec8070d1629b25edc1ad0372119a5ecc3a317af078c0a24bd58c121b9a5e9c40106a92f462698728979f17b42f04bcd8d4e1b7a574c7b715d12f2e26a85e0979308b41ab4bc7883211025e2c31908c52f0e1c287f097831f8417487d6977f08843884bbd86f21fba5ddc25305292ee63da8728976f1d543f94bb5894a1c3a5d9c2270e212ec611d836096fb2df448b4baf896a08ec3984bad895617025d5c3a10ff92ea61d087fa974f23fc5ae890297430dac3fd4b81923e2e841b58b1f11ce1ffc2fc8b8112052e8648f8ba116ca23ba5d2c68f0b992e8e116829497432e8458f88e707421ffc5c0c60517012e864818b1f11ce2e7e1d08b9d8bf21ffa5cdc30704fd2e66260871c96cb009c0128b64972f0f341dd4b95872e2d8259ec39716792e4e336882096ab00a40128b5497230fac1a94b8f872e0c642304b1f963e247c5c6c37f0fe12c7e0808b1e96d70f4c1dd4b418aea1b0258fc903163e2dac5a08b8b86d61ff25b5cb6d0be217ac48588ff16d60ddc47b4b6b805200945b54b6d86d61ffa58fc903163e2d062f588ff0be2242c0148025168216ca58fcb1f0ff12cae23e84de963f240c0148025163e2cac2f885eb121623fc21188f716d7209c5aa89229657240c07b8029004a2cac47b8833104e242c4918b6d1062246c419890b0052008c2f084b516d623ec2ba84f096d7178425a84d516d6244a595c423163f240c07b8029004a2c7c47b8833104e20c4485892312362cac2f58b6c96eb1a142f24b2b965623ec2ba80290046178425a84f0965700a40128b2b16db2d5447f4b65864a0d12595cb0309aa244c3ce8b64963f240c0128023163e17c4595890a963f240c07b8b1f11fe2db45ba890a96db00940118b2b83a204aa58fc90301ee00940118aef0bc212d458f88fb02560744485882f123600a401184f50eb22cac4754b1f804a008c09581d11216209441786c91246246c2de84ab163d2dae3ce8b6d0e461d045b54b65960612d45b68b6497131e745c3c6eb0e392e162608b838dd61c825c0cb5d11fd2dfe375879d0e6a1c7a5bec77b121d2dee26a872896f30bbc0494b7787361ff25bacb4b120e2dce35085de96e3162c3f04b6f880220825b6cb0309aa244c1238b6b91d62da61d287fe96cf1e943924b6586c21f943924b63894e16f243cc8db10f121ee46e887a8f9311143e486c096c30c642344b5f86961c425aec029004a2d625adc4ad00d92d662c985ae96af0f3440b44a1894216f25aac64b0b652d4e1d287fa96a317c45a7c8330ff12d362f587fc969700a40128b04969317ac3fc4b478bd61ffa5a2c39b0ff52d0e2fa87f8968318dc3258907100e248a59fc6ad0bc92cf618c846a96771e5c3954b39874a2cde18c8296966b17c457e4b33880601b2598c8270ff92cbe25a85e0965b0e7c3ff4b2b83a2242c2f887ff0ff20e7c41288ef12460f745764b2989561c5a593c22d0e212c961f58b23845a0d4a590c4b50e5d2c7e3c2890e963b18ec40b4b1b897e1c7258cc6eb0e19224646c8890962f0c9c58ac027004a0d12589c4d516052c4625a8b02961f12ac2874b0d8c021fe2585c39b161320c43fd4b078de61fa2582c5950b5d2c0e2f485e09603165447f4aff880211aa57ec82f0ff12bee26a872e95f321fc44cc8d711312bde19383d306812bd637a8af38b3a1fa2578c4930e192bbe2f585de95db0c941a1844102360d8a573c56115cd2bae12a872e95d31ed40494ae785e6024a572c5cf020226ea571c10502062aea570c9bb019e27c256fc0c30b592b76061834495ab214c56a4adb82020d8a56cc4930b552b5e123836095ab1e2402d4ad3819216b2568c861159f016c422c84510a92b363cc871e95971dcc53a4ac990820324563c83f00152b16005805b107e236c4294ac391b620fa560c85f11b6230255fc4d50bb92af62498a32957709341278ab9801601fc42188dd10c12ade430807e956b1e1453b4ab386f2289a558c73d0fdd2abe3a487ee955b013414a4aab89561c3a554c3790fe12a9e39e87ec954b08b43894aa393ea1cf44fc4aa194921cf45264a9f81da03ac036896d06ee25f254ec37306f2279a54dca9b15062a2c39a8a9495372a6c53e873d15012a6e39b87491511) (q (ReplayFast.packedGroup 6 0x32244d2883312fa20bc4d089a90c6a33de5ab8775199625e2644cbe918c2018402e898d0d8a0294050867f0dce26242cd869719ee20d44be85cf0fe203dc6444cf797d23184030805d0d0226843f68cf58eaa32fe587898098c320646304cb3814a027c39e8cb30a1932de26c85dc98c331845f4898d0d8a0294050805d00c218d437389910cf632fc4d08b0f192e2602587c0a5013e2c3a64bc68b194d31f625a85cc98c331844028083010a1f02630cbe9131a029405180a1013e017403086350e1e1f84411882b105226944be89910cf61a2c2dd86bd03a231f44b64be98d8a01740308c610d6a1b5464b898917d2179c2f785f30d0232dc36a80a50146020c04288050fc21f0265bc9a512da0dfc4c087f30eaa32dc4d04c97992e2694630860b12da2634679c59b19e31a5c60c4cef901225e257fc0a301420e6c57f4ced8fca0d82675c36315c60d82431c86300fd325e4c68697192d335e2608c30992f1fc4630898d0c6a325c336898506fe25b430489810b3616ac2e684e70fd9325e1b58c610daa0174030863513521a042ff8cd112da0e444be4c61931a028404f805d00c2264433d867f18c2325c66b813d06d618144d285ed1312180c4c086350b361a1c2e687f509d21aea66bc99112da335c4d285eb131233a62cd8ce78d0e306266bc96d0b6a264431a868b19ae17a44c08c1112ea028c0508ca70d7a26840e8897d105610042358b3d06d6339663b897099c720ac3ee4cd793221a2c3f589890c2e166c052809f0b9a12d42844c9781ee325c34585ed1312166c2e74c978d160204494811512da18d42f485eb1302269464b8c5f1056329c4d04c97934a25b4404881d192e317a664cc7f12d93316050809f074218146694c938b363062645c3d3102d2b0e0058ac311011b166458c9319ae1b146628b4d134933163628cd7199226a4649863519aa338c66885ed198a25f2362ccd7199226a464986850c6a0dac5a489a51836268467186c50bd22644653898099c7306c4d08785132a0294051809f0fde1f844d08755161e2602670c79d19bf091c3914c4b8dd6312a66ec7851341336e3f2871e99b30204494812f0176044266bc08501021b2431786ae99ab028404f836b06e60dfc4ba896d0bda334e075814699a3028c0508c8708d5333e3f889a498f3029404f874f18f133363ba899c999720344ce4cc99926021404086650cda1aba3ccc799198f1bcc38e4cc598ba25b2597c0f7165d330e19283409983030c24285c0997f029405187dc9927018402e8c930c5e19ea65ec2150e1932ee2fc8baa997325d41168298996f029405187da996b029405188230fbd32ce26a89989963029404f8caf89aa17d42864cad8bea1ffa655c0cf068932a6123871e994f15d435d4c938d8a1b2464987f9134932960678ca3892616ca650c6eb193f0c943f44c9d88460d8264cc7731931326e10a8340993320144ce4c93992625d464ac3730fe1324e3648c951925325e05180a10106020421c8466992b1fc405180a106d60de457f897c9927322c030805d0d061a843404c9182ea1af2647c24712e132362c98c0a99170214040862f0d653226050809f06d60e440a2896c990f0f1440b4c8587d610e258cc2151631320e1238c81860e09f263fc1d10d7931f661a814698f70e4c63b4c798a1e260263bc75b0fe531d6387899498e7164c60c4c71864a0d0a637c50d130131b62c985aa98d715d4634c6870d75306608085ce8277030c60c896d18d2261409d85f90c1a26244c088418b26124c2d7413b933a210460c896d18d2261437689a5027626443048c6a827726944ce8841183225b463489850dda04ec4c485f718d726043a78af082771ad44d28c1912da31a42e3860f183225b463489850b26030c09d86ff014a028c04f892900be23943f687510e6e316c4b88999052e080411b80dd003e133c28484850b5d31a63028603134a2604633c74f0fd931961cf87fa98c7164c2d64c6180c201746304b4183a22d02630c5b70cf530664ce877b0ee626a44d08c19104620ac4d28c5f92fa31761c887f0983330644ce4c5b8146027c3a8829912e131663d2871c98af0744022838d02553156196836298a71cdc3f64c518ea21fb261bc36104c610fa420cc41134a30dc4b88751183a210261dc489097213d2429c59d158d21064208c41134a30dc4b88751041208544ba8c3b10a5313e0808c4788320d8a622c1d1178d30fe40386b2987703ac1ab4853988a25b2420c99d186e25c4109820d042a25d46208c470efa21043bd89a913221dcc4d08829183121064c285930b8e082435a861310821c2c2d548418dda164c49388e1012a192c32689a900b6214c420883f187630fc1a9848d07ee002c4bc83350fd130ee09d8c3b06b1311e61b8971188226943a88989183a311a626c82b1041312e1238720988f30dc4b8821512ea08341098209133a249c4708095188e25b42fb85ed0be626044c2899109261df41ab80c30b6616bc3268c498b2e16645624c47986e25c462089a50ea231161c987f49887208c3fd4c41933a1dec3b989a9187a268261fc5930b5e030c1ab4c3d814a028c41187e098770fdc4bc8c39865a1fa261bc209133a028c04f8c37134a0a643fb8c199836306261bc2090146027c14c8c3586d61fc2421c8dd10852b46568807e9867) (ReplayFast.packedGroup 6 0x35d44c28901101e290c5a98a4f1b920fbc1f6806d15422dec3948a41096a36ca6d8c6970b992a8655083191b6137264048a511b920c646bc4dc990c2118c6e3c36b074a35526e2c23b1b41366e6a18a469aab1fc452748619aaa218418c8a4d1aea366c5278749148e361e6c3872a9b37218418c8d9a9aab218418c8a4d1aea2a846aa8a4e90c335d46bd8a4f10c228b43a78dbf948e36ae3f88d4786d60dcc6d5486190c20fc4229845914a2351c6bc4db19a8a2a82430cdbf10c220d4522880f0e52290c25a84d50d1636c452048619b7e37141d18397136a21844f54dc59b7e35ec4a2898508c220243958729106e095c26981dd0125370e34b8a429b8308ac3884dbf9af6293c6ba8aa1105620d45288c35148a11840e0880f14861a2c31d86bc9aff0c942548d7f0e2d35564138d5490c31cac394823b09aa368452048559b721e9c03f886111ba21543c1878100b536f62c486e490bf217c03f4d4b8982352a663c4c1198d35d66cf8d749b7713dc27c846f093136e632883e5102d36de06583e5068536d60be834290b7016c465885a9b671a5c6d8c59b0b9936be31d8a429b5b1b6c3f04dab964a27aa6d4c70f090a13ba6d3c2f7053136960d884689b4734fc5234da1864a04041b883649b3f0e946cecd7b0ff5366e4138d99949a35566aa8a509b2f07842334d958dd6291a44fca4b108b1dd452848439086002a184c30900b6211444f48af91b222ba16dc2db05b20d826c9c2090e2d364606183429b1f1f9c60c48018c1a20026c6c0bd030603ca6c5c203046d3626026813c9b0f0a043884d8589fa1c3a6c1c4b50e513606026860d028935fe10483409afb04044da4d7b901229444188d799aaa29326bbc60d0ffd35d63f68a4e9ae71ebc6b8c77b149535be12686f70e3d35b625487169ad7161c3f04ac1958201fa6b4c809106d359e24f870e9acb0bdc11d82969ac720245284d5d9aba29326b0c7731495352e6a5871c9abf29144168d5d8f0a29426adc7e30e3d35665268d5786321f626aac80d1aa71dd45254d51949a353e6a08a509a9b166c5214d4b8fc617426a4c8350b161f7a6a3c985120211841f783ed00da35162c387da9a8712a4387489d80fe217c44e48b391b622ca6a0c785148d34fe3c28a4c9a7b0cb421283ba886b06e40de8aee886710d404684329a77275c53b8a09060e107421f4d3989ba15542b087da9a6f0f0c40682ed056534d633b867500d919ce338867300d934ce34686c10a921732698c06900d6102a697c7370fdd34b61ab8353031e03c2695ca0f079a2892694c0310e25349e1968d2588320d82691c4e50d7534862498a3096f300fc5bc4d1f805a00c42e04d1d940628045038d1b8b2a2b6268cc2e70fb9345e2f585be9a2b06e42f24d118dd61bb4543485f91b6217a687c47f0a4533de53686011461332601680310b8531be19383408dab1a0440586d4983702940518c178f5e1f6a587c601161d1b5636a8cd500ba018431a8c1713521fe460d882f10622644341897d0d1e30244ba8cc51991306e4ce86d519ee305e66a8681014a027c31a865f0cca26444c287f90b26208c4d0868f0b9a329c25a8c6e8dab318466a805d00c218d460d86d513221a0c302896d182e20c44be868f18fd305e63089a9182e267260dcc61133a306c67bc9a10eea26a266ac681100e33dc66a89a51312017403085eb0be21a0a67bc9a90d0218d467b8975101e322c4bc4d0d90621fe267bc68119ee196c4c88cd5134a33144b68d0d1352343c6888d1390622dda688c97d03a20ddc4078979079a1102687c9a10ffe0dac1cd839f12fa25c40e88307088933de3628cd5134a26a405280a100ba018431a8cf70d0532f6375873b197933564c48c6119a933fe2f48abe99ab1fc467f86c5014a028402e806119aa0dfc341896d0be61b9a67fccff0fe134362128d089a171bcc3d28ca899ff33fc4d0805d00c233541bc8683106a25f2684c80f12f132fe39b8743132a26042f48cbe9a0b08b41474cff98c226a434087751016267267dc3a308c13186403868097d315d40e886c28d031b1405280a100ba01845f48c610cf61a0440c86e698f31d243f64c6198c2265467f89a517d21b1447280611a0a33ec4c485dd09b213542588c790fd9341e10a834499f733fc4d28cfb0cda26444c686870b3631844ca8be9014a027c2e687ed096a1d3c637449d814a027c49480850a1a143c24e84e09a0b33fc4d2899918c2314c4ca4cff99fe2fa43fc4cff903233ea5c4c735171133ee630899517d21b1405280a100ba01844d4867f0dce33ec66e8835105e25f41bc89a499f71b140528be901420174030867f0dce318467f89a519f626a463089950f0a1cdc4d08d039332340605280a30ef61f6c3d7899c99ff26a467ecce5132933ee36280a517d2028402e80610cfe1b9c4d48c61132a1fbc67ac9a519cb20bc66e4c8984aa1caa630cbe918c20174030867f0d0226a464486c50c6a33ec4d28ce5133233f465fc743197d339605280a10dce26a42ee84d5130233d4672897499eb029405086e71812322c4be8979106a332e66589a099cb269467a883512fa0de45938ce499eb26944d08cf519fb33543f74cfb814a028467bc6e7105e20cc4be8cf71341332e3ba8cca99f320344bc4c898d8a02945f480a100ba0184630867f0dce))) (q (q (ReplayFast.packedGroup 6 0x37661bf837d1355375e17682f1040d019603280630cfe33226eac041007a17826e9cae514a937460e886be98571bcc6154dab9b562a3c3bd8a809a5300bc6944dcf8aea373602284f69b9700bc01683569b93022c04386b09b8f1d343ab8a8280a7027c0294dbf86ea0ddc4d54dab8eea1e1453f4d9f8f0a2a0a6cec1011371366e6c6867f0b7936362e081910b79255600c89549af7322c4b4c78513e52596020803f0e65172e37582470fd21c842e583649273080c49c49618eae1fba4aec36b074231144e14959842a2bda4aac0e512a30d5c1aa82d10465253625885bc92930c9c1c08c9a928b10641ba843e928318043ff493d83a20e342234939859608c249ac32d08320dd456b401f923a007a498c905127924b64808938925323e449a4925924a24c248cc90d12592396490892891bb246446e48db91fa236a46cc8f111b1235e47488d691a3245446848cd92222332465c8ed119522ee47a88ba9157242445548a191ca228201dc02b0075024e0178d7a80a700ac029404f8056013a028c02b00a1012604b8048808f025c023404b812e012a024c0330091011e0198046809700cc0254017802e024a00ac0150125004e0098092803f258400f493d9292007a49cc945003d24d649e801e926325a400f492d92a2007a494c965003d23764ae801e91b7250400f48d9926a007a46bc92d003d23464ac801e919b255400f48cb9262007a45dc939003d22ae4a6801e914324a400f40898112007a043c087003d0106020801e807f00fc00f403b8076007a045c08b003d00f601e801e80b722ac02d400b9156002a438c8ab10e101fe465807e9097232c425486f919621ba42cc8d710b1213646b884c9093235c424489591ae228237ec8d90df9211e46c8846911b2364468488991b22222435c8d910d5214646c885090e7237445d486791b62252432c8db1119217646d88728dfb233437e407f90ce01fa42cc86500fd016e42e805a90af215c02d484d90b2016a005c84d0015212e425800a909321240054847908e002a576c37115d92fd600b8bf495c700d45714abb806e2aea69cc0411a712a7e0168a9e907f009c41f449d8c0212725b3c6f316cd362e1d488009b030ea46c04bf98eae2fe25fdc82d17f52d961b98b64820f00d4083430b81360c2a0e9c09903a5075e04c81d683ab02640ea40d5804a035206bc02501ad0876013821c8433009c10c421b804e086a128c03704a1132601c84c8892f00a424b4499805212622bbc09d0aed01260118048808f008c02340d9804a03622bdc09d0af515e604e85788097008c02540d3804a034a6bdc2cb1b1535661cd8b9095ff209c57f4b2b80822caa5fbc03117ed2fb60188bec89c3010427044dd8082137226fc04109bd014e01d80528b1b02942c64591814a16422c7c0a50b1d03be01680ee81e300b407840f3805a03ca18ec0a306390c6e051831a8643028c190432381460c8a0f2c0a103c907ae05081ea809f00ec02741ed814207b2028c03b00a1079e05081e695cf01045734111807a044208ac03d0229044e01e811284b700fc12d4117807a045a257c031095d03d601680f4863f028c18f4239805e08e20f4c0a103d1097601f825c84bf00fc12f44b3806212ca258c031096108de0178236846700bc1194235805e08d2118c02f0461343e0168d8c964b14ec687440f8062103a398c36706c608ec3f38c330e6120fe37586f50dee002c10d883f11b6221a574c1d107061102430c04d0289010e4308945130a10bc218809300863564592831915d21f7c6a3c5550e512c966e38a4d1b3a20245278d5910c225144c2842f0862024c20b8a510f0a291c5928d4713d61fbc19287551ad2134c51646158dca1b7c0f186149ab321846ac8319008625144c2842f0862357c0494d638ac6155c3ef4d5f8fb215643f04d59949229346cf8a4f1ac62ac43c28d47148d010e6ac8a4710c2357c0218985128a10c45748d7b149e10bc049872909a6319c5164d5f9af6293c6d58d5e9b332ec43954d6997621cba6afca4d148e357c6bd86b51ad135d660c89b48087010c5278dbf0086293c227cc531491010e5248861089a113c2178417128a20c44138833149a29445228785148e2c943ff89eb1aea28b42ba873f0e1e1c44242822109f2097c02182969aeb0c94656860d148226d46b9c37115b5355623e872e90c321845168d751aaa293c3a78dbe9aab2d4c4308a2d1aea35545238d599af636ac5274d558e9e1d2c527883114992a861d28b0890c321845a98aa107d627ac52783731aa9354e6a98a4c954321845a98aa106d63552550c86108c60c644048d9890c32a844308d75130a24046e483f107de0fb4528806d1ab2366c52787491ae629326e4cd59149e372461a8a4f130a2514550886115d20c6423081d9136a0dfc6aa4dc99ab2293c6ba8a4d0e9236fe5238d471aa9356655083a51062209c4198a51148a368c59287ff1ab227aa6bfc04d028d356619285f50c1a29044da868f02020dc41b285d31a6f08ec5904aa1954229246ba8b53149e1cdc6df4aa1949235d44c289011af6293c39b8a471a8e2a841e283eb07de0fb44f58d7f00d92a865248d751af6293c39b8a4710c225144c289010e1e1c4424f84a90456088400f806d02ba34da430cd7510c22a845168b53149e1d546ac4aa190c2) (ReplayFast.packedGroup 6 0x3a161c08c6f1d0708243884e819c6a374a73dc307070210fa424c3271bde21244e98a531cf6398c50d4e7b928e261c4818327100a296c73d85a30b4239fc52c87f90ff638d4300836b136e10941b18361145e39d607e823b047e39d273fc327084a39f61b78ad69cf7251c4c38903160e1fa452c86f90df61fe43fd8e350c020dac4db8a2f1cf310941b1836101fa03e411d8e758486211c395872f10c61e5c25a85170ad21542424c3270b4a21244ea8e75143a10741c08e77878e0d0c1dd8ae9088205b4055819902aa0354435887c9ceb1fec71a836b1b3a39ce21283629cb7091c5b34849864e16942cd884911d624bc72d89cd083a0f1c3f485cd07720eec574847703fa05340a88ac710d20354737c36d0685396e71a8915983226aa424c59b064e169448a841d07020f1c3f48c6f068617342e783bb15d2009c10580a9007211dc0a688489c9321a406a49159c92396c37986f90df6245469487f90ff618147378c3d0e1e12b42da882116660eaa738c56109b939be3b0859b0b9a166c3f585a5007212d4394872f05e21f042a285cf1c522e0408188b71cdb30644e149159c921bcc48a899914461c3c25687f9166616d44104e5b9cb639a461e870f1a5212b43fc85b5104220145998a249cd715943cb87d69cb7166c3f585cd0b9e38a401c84b5170239ac3ac8575097a130465386c11cb618f431c819b0e521e5c3e682fd06062b42735ce6b1556285a735ce6b0c022c3c25588030a160e9c0274e6b900a28e2734c805151d396e4028a869ca31c1c72d8e511cc3272473089fa9ccf37dc3f84e658eae1fb2730c70f095627a4716c75b0fd922de0058ac7116e21a42648ca70c7a18e47168211183d39467288a5f1c7a274a728ce511bea2782728cdef1ca238f43f18e410de60c9c2e68425096a2a2c397823b06de0d82721c4a50905348e2aa858c8e0f37bc1d987071a4627644f98a5714ca0c9c2cd8e43150639845108e63883a0e0461bc3c7186e31ba730ce351cbf30644de4e5d85fa1f32721ce3d13b1348e1d987071a46390c72dc9fd1cb32a6472bce3d13c5390e7218e5594be274c71e89ec9c87390c4e48e5398a227ea721ce431ca33924727c9d51c9b38f45364e4b8852109c5684e49864e391e2cd87e89c8b20145344e438dda38043768e3d1c8320145484e3f93ae29e471ec3890fe1348e2d28def1a4629844e98903130e251c52989ed14aa0854193880514b61bb43f485a30b4210941b7836106c631bc1a2823f07a20f3c4238ac710ae21a431c80d51c3b046c35e4d238b4a348c483894b13aa27bc5378215064e201453486ed0fd216742cf842506de0d841b18c6f068a08fc08083d110930354424886c9a47166c6918e1c9c770f144104d238b36348c4fe8c390dda38e640289f69c6305445624d238b360c9c69189e30fd21bb4700c80513b9348e193859b0fd638c43f486ed0de21bbc2cd85cd0b9e189c3128039170205447008d229c63166c2d28e291c62173a71bc805144938d63028e0e9c6720144e04e318fd62e0410a83270b3618f431c836f1832040c637834501aa0f3c717c86b10ad38b6193863d0c72307c1e7834718de02a41c380d49c5715d427b4e29813a02643604e1d94f638744f84e278dda1fa2708c6271c221892712ca7114ae1a1c532498d931a005c00980151155388e2e68e099c121aea710c4971c3f002c4584e0988ee15242d685ab019213942968e089c270c9c3f44dfb96ba164c6fd4e0f874e1ff26fdc6370c4a152c70747078e0e37ea68ec773152d1c1e6f787071412280c4798937141627945038a050c6e165468e85ab18c6189c31284e3091a03440648e118b9a173c70681a10fd2054c194884710f91c1e6f7870713d627c44f988ef126625cc4f789ed0c6e16542d586270c4a124c24a848d029a05442e6854b1c1a1fa41998847117a215c3bf851c9c1b1bac3788e108e0f0c9c3838a4714822944521859b0fd21bb4705c8051495348e2a5852b0a391c1e1938def0e0e243c4a98a7114ae299431b859b0fd216ac631862508ea032429485cd1a46152c704c497115a22cc56386f70991348e69185cc8e0f0c9c70485951c1a275c4b788eb125e18dc3f485ab0e0e382a706c5951bde38347098a7b1c3b0c9c3f48e1b8dda38664028a749c1f1bc437786eb007216ac63184930192383a70bc1d31c2b21344424e138c6e165419387e9169616ac63186250dd61bbc378849301921734708c0390a96383e264800b116d383610a859514aa251c4c389031c172e847034e0994c62754529836f0b2608544c5894b120e381e19387e9068a31bc37786f101a203241e78ac7183e381632484950b55380e28e8e01908e22f26ffc6eb0fd137f65228a430d0e29026fdcdef1bea293c48f8a7913c2258c5418a6d1426297c4fd86370b2a0c9c6f887e918c61bbc37886270d7a02ac0b780cf158e053c44081d29bf321ec55b4873956e21cc28e4df79bee0e3c1c289c89bef27341c489e69beb1fc46f9c37d06e627226f8c3c7129137be6f78a630d2e29526f7c68b0d1e294a5eecbdd14f137b619683609bd7170423e85e09bd329e431d8a6c9bcf155c2af850c9bcb10641e6843e9bc7247c53c896313462a544e286bd0d7607340e38de18ae615b45684ddf8a0a1f6a6eec0ed07fe0d526edc1010ba5)) (q (ReplayFast.packedGroup 6 0xc9c20e83c707760ee41a1843f0156055416b8df88e0f11cc3838e59900e396276dc1b108cd39de00b8013007d232602284f88e0f11cc30d880713c60dbc52883271692298435b8a2b084a0d8c71a8101138d1ade193841d1ced196602d88c90cb111ce23986b713d627c44f786370b2a1c1c4f98e039d6e16aa383c32d0d1624cc47786370b2a1fa42d586ef0de21bb431386250d7612540a885471c051ade35b87071c7d21263d787288e0f11cc35b8a4514c616544eb87071db6212276fc2a507813b6e1b583870ffa17e44dd484994f60c9c70589bb019e16b431a88489ca729cc3ce8a769c0f085470346b788e61c1c7298edb0d6d3b763268649159d3a9e1938ea68b530d143f185a90e193b6e71e8e528d6f1adc5288a6f153218dc2ca8c13138e382e2fc87f89893082c1088c488d6f0c9c35b8a4f14da165431b868b15871fa431287671c81002e23c8df10dda1bc4421800b110622fc0e986bf0a4e151c28e46b795861a2c521898b1296241c19387f90ff617e42fa836b137228c4067834506862f94105821107a21adc60985b31daa123c60f4ac39586290c7058a651316252c48383270ff217e42fa89b914620e1c067834506860824105821107a239e460f8ed51db316bc76bc4850e253b562cb8599158d39e6324856e9c17382c3768e449ceb17e47074e0b842a1fe42fa8a310ea62bc2561cac31c16165431b8c130ff217e47194ac39cc61fe42fc85f517422b0a72acca713852b0e1938ec3162a39542ca86370fd2189c60986bd0df605340a8814f12562b0c0e94e55864e2c547148ec3128626d45168e550fd22c1c37d8e79149139564a18e29064e168c72a8a49084a0d8c73a8dec9cc70c9c7314ed38b2a3b4631b8ad89ca7278c4ea868b13a218dc2ca8e531c013b3e06789aa9ca724bc475896f064e1fa476186fb180a189c312814d02a2053c28a8517108e215c43183cf084e0ee2694c0f715dd11ce694870708e627cc4e48b491ca53b3676187e91d77168c4234e8d871e1fba239cd290e0e11cc7468ebb1d9a0e247574ecd950a201453f4ecb883a0f1c21f8c6f04c637b275dcebb16922a6275dcb491c813a362398e0113c511ce694870708e627647468b4913c21d3c39b89cf1d76276a746ce8d16922782764c77313bd3b1e07b8e729d1b37cc3f744739a521c1c746847316922a0c39d8753147a3aec5454ec5932e255c56844739d1a3b1410a86ed064e1fa4386847306de0d1405782150dda1c34014877f0efa0c9c6608c6f0bd60f444b189a310ae211c153823f03fd3b165a48a829d5f1d443f74e8d9d1a3abc3a887451d7629f2750c21519813a3675787511c9b1d6c51a4cc18e1a33041a24d298e0e3a8469486851c9a275c53c89f107123b1467f8e8c9d8b29e41c48c77146539863888e61143d39366948ea10d16275472689ee9d871be4760c5a10fd13afe122824115713aae1e383429cc308246114d299d4234a44eb8a7913e20e247304e8d94e63a163a287ee9cc31fbc3ad8aab146534a675087071a5227f44f18a9907123a343f7875b0eae28fc54b8cff16262ee47554d299cc234a474289e114da268c4b1891f064e39045838aab147a39562d085a30de61e94193874718561c741228241097e211c72a8ac710c610a41dd83d1079e307c75ec6390add3a163f687450e862aac4e7456f8ade1aea694cd2917860f1c74289e09d73308c138843e9a533ae46948ebb99fe2c4c5bd85631d5706ec3574d299a5237d44d28a3d14523aec54a85750d7618d4755870e9d7734a45dc870f1d6a12b43f08b33062e34d44104eb9951638f44ed4eb7890a1c3a75acbff0b193ace4f08e7b15293ac6183843e9d5f0e243f74ead8b7a3aae41084ad16653aa63f68a6c9d4f0f3c752c21106813a8e3f68a90915b22cc4564ea196921c1a72ac5a30b42053c55c4e3b860e1f32711ca8f0aea28e2438c7e90c4a189c58386f50a4e151c0a6851d1172307a424ce3b06851c1e6f787070dfe21244388a5114de29ec4fe89671246298431b83271c13164c71187e890e321c472a88711c1227244fd8e9f86fa1fc2704cdef10e2393c71f83270dfe166c3f485cd00723a7c3f8838913a223ac7044e9f8072293c48f8e098c6e3822438cdef10e2290452989ed14aa16541938637100a296c745c7e9186f1d9c31248718dfe37bc4028c3713ee27ac4f889ef0b2618dc2d685ab0b9a173c31286270d761af4054846f0a2a0534272811b092e034c43888b0986f0c9c4028def186e166c7458a75160e29cc3fd85cd096a1cbc11d836b1d3b10946f64c37864e290c4ea85930ff60dac61b89b9019e3a6e2d783451b2712146c94c3786d60c9c1d38a1d084a30da745c327100a166c7458b071cfe2772745cdef0b361fac37f85cd0b9e12d45c08e8b1d331ca439782f11d2f096c74ac2010e213a2e01c83271d162922749cc0b14653a460678e8f8c6e16b2745c6371c121fa2728c637194d21263838def1ca221245378a610b363a2a746ce7f15193a2e60c87f90c0a271a744c2471bd93a1e6058a3e909337bc42489c913e227bc4f6859b1d0e279c20e85cd0b9e25cc49988ef0ff21fec302860106d626b44f481d101fe12f435e8445088218f431c82c105f62b42743cc191d0338d44d648499bde21244eb8a6314aa166c7408a1f078e) (ReplayFast.packedGroup 6 0xd0c15f814d02a20b5c18580d510de228a7cac7550e92273c7c9caab13b13ae61e38eb8963316f4793848516322a0a7c8c3810d6d3e3e2ba8ca702f21b02648c32707a236d464883429f1b109456d46598a6e19626e3c7591b8e2aac51e4f8b829a189a7c4c327068e035400381510a3a18b27c3c04509e93e160db80c09f07074c7c0c859110914be360852f0d793dfe0c180bd01dd3df65ee8a989eef201c4ea4f75807200cc715893e9b6b0c9c6da4f6d8de21bbc29b8ac49c9f1a2c7274db587a236d27afc80714a13d661058344984f0c9c1e88c269d03202c5484709813a0264361447388e61c244e489f11eb227ac7b689ef0c763a047af4f6d8e1211cc7ac89eb12e623bc4f889c90c363db4740864f0ca20cb42128f7b183e21e47bb837b1eea0d8a7bbc32d084a3dec4d686051eed3dee1ea8f79857a0ee27bbc9ad084a1944327897311de307c43c87fd065a0dac1d3836313ce06845cb4f75834220541dd4e5d8f4639727b9c429084e2ada740cb571d022d244f68f71884a0cb41bd8ada9d033a044f34e73865a39ca7b7c41d1ec93db638484731ebf3d647af89ea9ed70e4c3f84f5f93f627247af87ec9ed3180c7934f5f8ea21d6c4f98aab13d13d664e48f5906f63da44fd8f5913e2192c4b988ef139226b41ba89e7102e0f541eb8e751ebd3da66f98f589ecf14e42c64f65879a3d860e884409eb327c44e487f113f610943258973126623bc40b83d507ae3d647b086bd0d7614c460f832d06c637b408d823f1daa16b27b1c9750026005c00a88d89ec327c44e487f113f63d64325881707ae0f542128973126623bc34a8693065a0d8c6f680f9047e090c2454f59935a192c40b83d707aa2d5c4b988ef1eb23d7e4f6868f0b2631b42e786bd0a6a21347aec8851eb7066c0e94f5996ae39d44f34f55901627da384c70908e63d641b78f549b5f192c6d74f558e1211cc7aa8f5993ae3d4c4ea4f5588e63d541e98c6f12b208243888a709eab1c2423984251ea61fc45368f531eaa16947944f57831a051a7aacf531e32290a7a9c63b191506860d080b102a906a60d4868d156d382e375873b0e191c26705861b08e61c244eb842506de3d464c7890b1e9f0c9c1e98c8b0a6e3a9c7a6cf3f02e60eea7a3c327191614dc7538db71e7f195c42688c68e13382c30d832708e60f4c2128f3f13a225bc4758f4706d6322c6dc83bb0772193c15e885710d6222438489e11e960dc44d54f4b8c0a1ff2384c38b0e121fb27a4c01511951c2615e8f4901aa0d1c0f987089e93001405583470e131c2410d4f4791d625bc19383d31b7231bc1a18c8b07760ee415d81f30156193c42b885b109a222444d887f043605543bd807905513cfe1b78f3e9e8700544724f3f9e86186c6dc8b651e5336e419383d31916193c7538f29162a31bc1a183bb0772082c0558e29159e215c42d8f469e53322c31a832707a61a3c58a8f29130e364468b4f299b723cfa5b2c61b064e0f4c645864f1d4e3ca45b28f489e8f38fc461886b11363d1a5b2cf3f16ca247a7a4cb1518de0d0c1dd83b9159e307c426820b015638fc461886710da3d1e03c807b0342066406a82a90eea1b0409480450af13d163f889629e870dbc7a0cdb9130623fc30d832707a60d8c64583bb0342193c71f4f3f8d2a0c9c1e98c8b0c9e38fc1dd4e2f9c5e03522b7c64f0add3cf6054859f0b9d3cee06185be9e730c5c3f04f378f4a2a2a79ac883156e074c799c5690d813cc62b48ab69e5f030c68b4f2d8bd618144db4f2b8ed20aa258fc02500462c7c0934f298fe2268a793c4ab0b793c966378ea71e47082c5624f1f8b3e02c42e74f1d894a16f271fc3271d4e0d0c42680ab10fe0552699c1d31a65382e193847307a6109478c890b131e275c71f8f1d00f2382c1c08387143e26ec73a8a550b263c7a705c32707a63c8c1a18c8b0776033c2d381a11376173c7058a549e470c9c1e98f21834a0eea78ec9d70c363c7278fc7e919160ee432986550ed207f415e885b11360aa278ec90b131e0dbc784c32707a63b947538c8b0776194c7848879183d3c6e4058a749e33192c6454f1781a20d1a784c3271dca0d0c064815495a7166456947078d3a1732245c85f09162ada239c4730e0e3c2278ac6ed13ed3c4e4fc879d13e93c464fb879b13f13c3e066812a9e13201c4fe448b983e122c4214f038d1e3baa383c4730e0e201c53d4ecb94ee1e6c53a47078e0e3c0c4f18ecb1e12271a786cedd18263c2e2cb859910853c2678482151d062a12784c387019e0c9c1a24f07847e217c55b8863108e307c76e848a856308141584ecb93c60dbc4f18f071d9628aa783c7f115323c161d387fa9e07201c2394f01878e2ba25e5c5f71795122e2cb848b0b553bfe13887f1145109c67538ee5064e2c5420e83c71dd210fc1dd83b918de0d0c17d827103e603243f6815512c621f443f884711323bb415444e589ca1b0277ec79d14452be60aa8af905513bee540879b14fd3be6512879b144d3bde3768a5a9deb241473a88e89de7041c1b14ef18c1a1fe2777ce291c2e1af2776c5970df21fa2775c5930b9d3ba61e381c908813b8608089aa912b3b94193841d078e3b8421f83bb077231bc1a1807d015607cc0aa887d10fe222444a884d04361e1c1854ee78b261fa2772c32707a23b8e06883429dc3)))) (q (q (ReplayFast.packedGroup 6 0xeec1dc878b0eea1e140b98f3f10ae216c02d8a710c3e21ac44d88bf0fd207f4154807d0e22082457b83871f112c663c28a7084e3275c1d988271046287c1e383811a75002e0058b1904e23c644e842719632002c11e84731ea639844ef8831139a16941384e619ea639664ea87751016277272bc78513b12c66005823d08e62c642128e5710623c647a98a1914860e047a04e579916192c6d78e4f949a1dd44058a4a9c6f0e1c6034e159306380632587089633002c11e85a5084a3d4c58c4b1b8f562c6a6fac59d0b9932463c289bc96770094013834684cf2bbc68b80bb04cd2c661b78f28912b02746f046b78f0a28d232cc78514f913ce3c2879d14f9002e11e832708e6002c4f18827139a107427989d10cb21a1434789d31e0226ac2fc85df01ee0db41b14659904e27341e3841d125e23ac4b78327077219644ea85950c6e30147004659939a24bc475896f0c360db419383c7083a0ee46378ee905762252279c5a5001611cc11e89e3104e273449788eb1f2a13cc4ea8327078e10741dd8151029a0ee41b68c9d18de0d0c16e81f705763242279c5a50c3609c61b686b6801708f42398659167629440058e631455002e4918967064e20c454b827114de1a2c2ca863709e61fa44e38d5b0c4a189c65383a702a2053c51f800b1c1232b4530427190622a5c49189a712ce2c641b78270963310ec49189a712ce0c9c27989c71bea381c51f85750eb2329c73c87cd0d82193417e8303159e3cd4214819b1631381e1d38d769beb1e6c6f1c80b152536ee2c985cc89e7248c4d38967064e0e1c0678c27068a082410a84f31dae2a1259dc8271046201c59d8dc7064e286450e868b0b2a18dc3f486250ece38da59dc327149a29ac4af891b133e289c34585950c6e10741e383b9180a39a258cc36f06c52afe11d8dec916f17d455f4659864e169432c8b3b12ce248c53788b7145610741e3838118de0d0c75383b907763e5421f820b029a054417d8c90916f196459d8a6f047a11cc58c8831152e1a2c49189a7064e0e1c6138ea71b7622dc51f4dbb870e0c9c21283631cfe03dc0808a8d16262982624c387184e3a9c5674b3b8b4a08f42398827104631246dd8b3b1b8f107463ec3c71cf52cee2d28827104636ec1938a1d11ee25ec4d8868b0c0a10941b7836306c239fc75380f70476288c63e8053142e15d43ac8dc704c62cec3e64dc781ee0c9c1a28c6f018602a41e8813f01aa070443686bf0c72213263ec68b1626286c2cd8c7d0e5d36ee1938a6b12be246c513841d078e0e04220843f068631bc1dd83b91d4e073c17d80ab0416324606a886910ce2b1c76182a8989311cc11e8823104e3e5450e868b144e25ec1c38ea7184e0c9c58a8c49142e22de3ac88b698933e545138f95155628843b98e3696cb071c5684659847a1694239861b084a201c7c88a2b1062196458cc9c71587181445ac3a70ffd196654b89a70c361694193838706c60d8407b8101048e29845468aef16261a1451f8ca71d4e0c9c58a8db50cb1122e3008f2684cf17ac68b85bd1efe03bc23e863300d2202c2ad8522847b08f46fa89e106de29e41338f19149d099e53c89e104ce3d4c53642679b7216942128b64847b11cc11e8a7b13ae29e41c487ef0ea21d5c5388a771056398211ecdf513c20dbc11e8df5149e2a6419382671c9e29b42ca86371585099e239823d1bea278454c8a4f04ce268c4b1891f04e31a4c34a8ee51d4e0c9c2128361047e090c55b8edd15a6122a133c9e104e2099a437c1a1077509c64f08a4f0c363bfc4158a951dca0c9c4378a4f13c2186c1388ee51d4e268c48f8327116a28f465385751dba1b0444181d30852066c1b148b5938a1c6430d82711dca3a9c4d18963123e0c9c2718dbb14be164c70385930b9a38243f48edd08ee220c45a8b19099121be4d18963123e033c1a28209042a2a0c76b84f38b6616bc3248c48847b08f47be8e57047a1a2c71e8f76847b396443789e1153208f4133ce7f151508f64f08473047a20ac51483c7070237c46378e83150508f611e89c513c20c9c239883d152a371c6488a5f0bda378c6dd8053147a15d4212836106c603dc2ef85e1096a157c35781b1027e030c1a28209042a099c5418ed709e5378e1b789e09b773b1c5e54c91887632445364d5b8c7a3e2a699ca910dda2a0a648c3270b361fa438c89a3123e173423b836f0b3617342e78ea7192221c431c8acf110622d458c84c90aea3d6c3604b1980f634ca438c6bd0d76066c0e985731c2908f653689e108e63e54514882b047a21c45454b1196221c72438c327070e309c7538a950f3a36ec3a081191346247c45b8a3d0bd22c6431a8de30d7609146ad88709b772a543a089a312c6247c52f859b0b9e1fa407d80ff0dee1bd47ac8ac705fa307c2b987cc847b2a544f083871d4e309c53689a3123e169419387191b8e08f46dd88b7147936ee7638b12916f0e1c2d280450aea3af446486bb10ae121431a88af0b8636ec0618d06847b2a541c38ea7184e268c4b1891f064e297c2cd85cf0fd2173407d80ff08ee3d6403e82fd116e082c11e82769eb32a541c381191346258c48f8de31bc218e43608c1f02363d645634f95883a3c02437ce571cb230442d284731c7a27544378f950fd921be19389df105627346fb841d078e308c1dd83b9087e) (q (ReplayFast.packedGroup 6 0x1ae413781d70d0a11cc49089a51f62297c1e88a4f06de268c4b1891f064e20144038a9114da1a6434d85951dda1fa43bc8ee50df61ddc7258acf10ae211c55b81511dbd2fee55b877718910f4633685e707a22fec37186df1f5616f40f180ef0a7a006c2584e41806600dc4a9821504f51db604e809b0f990f462f38eac83af09bc2398a3d1d1a297c0eb8a830ee611cc72041d79346247c21d86b5100a2a443bc877707a217cc2f389c5149e0e1c6138045019e31245f281271106066c0eb43d1900a2a443bb880714da0c9c76189a312c6247c7c58fb3149e16543f486fb07a23e8460f8e4b0eda2b1c0a883c09f6726944908eac9f5f06243744f8b934a24844038a6d100a2a444d18963123e145c7568a4f0b2a3e8475cc6fb0fd13ab63368eac9d1b11cc51e89a312c6247c1938805100e2a44536879b0b361fa476187790df61ddc2a883d11c96307c56381510ad715ac1e043d1864e0f440a683bf0ad71db431645518ad612f428b85508d8b1b147d74bf9805a00c4480866d0b891b1605080a50d8a1ba256eca9514760e2463b484b95ba3e2c4258a951f1228a2425cf8b12c23e2c513841d10963a3256ec26f1d721a1456e847315323ec452f85ef100a2a442ee84b517f213545458c598de631627d8c697100e29b27d7c0a1014a1b9a484c80712113eb64038a529f5719b42df4fa9807200d42e84fa3900e252a7cfc80713152b763428a971f3629741938add149a17bc4028a8f100e177453584d50b2a2c1c5444add8cda3e0456e8cff1502121465e8a889f371a5c7cb4eb9957e3ae435c832704de3e6c23989c503c618247cf8a5f1f46293c7d48a6d0b2a20145488b0715162dec26a872f05e21f04353857f0dcd3ea632f86a10dc53e7e23983271f3e293c2c989a312c6247c3f48805100e2a445368eed0df61de43b38fa09f4f15dc7d2c05b11893e86316862502a2053431f8ac49e2f0c9c1e88f1695932b2460f4f9b864e09bc08c83871f3626940278ea7184e3e8452f85ef1f46293c403880514da2a442ca8b0715162dec26a872f0a1a0bc42bf87c09f473e04720877315053e864d18963123e0e1c7cf8a4f019e30542c98eeb068a16bc3f480fb041611d42998ac49f3f39044038a6d0b361fa43768f9d95562a0a7cdc38712c13e662cd8f97900e29aa7c8cf8b1f223e244b08a289f1310747c44f91952a289c51d875b1d192afe55f826e9f170e241c08a289f130f1c7584f818bde19b47934f7d9be22992795c8071c893ae671e8a949d67033c6834de18bf6196c7934abf884a1ae44168abf07121fbc1c4875710952afe51483c71d65212e54a8eb9144d1ae654c8a9708e70e244b0426f88e6002c6f08f2b109620c44f3841d079a27c44e48b570c6a192c4f5826f13d222bc4d686050b7a16fc24280df01d22afc35c4f5b89821c743f185cc957f25d4478875313e61c4425284ad11b2089403646b98ffe0dac220843f1bda1ae413584f8915f0e347b7426f9062279c5ab864b13d6193c31a83cd19c210744b988ef091618044f985bd0ef61e4424289f7159e09bc45789f50e761bac705871f04c6099421f48af8f5e22ba137c41d12e624cc3cb88af13ea1eac3d68e0b156e0724220826f088522be4a0872b06d62afa425cf2b1bc2002c4b9893311de27c44e489f910961a1434a86930d1e27b445789e90eb215d472e8f3590be3ca63c68ce10f16307a670c65107ae205a457c5f50bba12d426a89f50e823382425c4731bc2204c41d843b001627e479589f11392212c3ac85750f1a3ca43e688ef12e61e2c3c288af05fa15d44998f8f194e1b0456788151e6a066469e4f2993f227c4425879b1e5227da5b2c575194e15bc360865116c93ca6653863b101627ba457c5750eb201144648ca709ee11bc328864b093312644578856909725cc49988ef13d210947be8f290f1a0cb47c089f50482091c3c287230e3e3d6c6f6836908ee0dec65689ed020a040c263884b1086222c4278ab7043a012417e82789f030cb47c4836b074e3d6c1b189ad04763e027c4c94113d6192c6bd8cad0e1e27b42428c6c9e5310943a089f51e520dac1d38f5b135a08ec19683631f031cbc08084d513d93df63cb879d13ea2dec395872913da08ec25a8f5b128236ec4f54f5b86d637b2794c9411aee32b44f589ad13da38e63258e1d98c638747754de1801627c423989fd1e56209c41189f91e5227244f389f106ea27241838de10eb215d471c87cc9bc310744e48307088a072421f83c907963d644b9893311de27a471c8f5b13d637843a089f5065a327411d872f15f612d46dd89ec9eb727a41838973126623bc7ad8de18f9a15cc6f08acf109e0124121827c9eb71d3455589f29eb30e340e8844484831bdc120871e9c731e6c71c4f518b7a3d0623f853b09613cae00589fb1be6002c3f889fa9e53201c34589ee9dff1be43c94ee98972173276bc4851d8f16542d54e7b8df2211a69dc4b91be92b762f485bc8ccb082456e42718bda16fa11ec6650b7d002e239823d0016275c1388a7b1a7620c473d8a1e9cff3e040ea4e7b870237c45388e799d062bda69dc00b08e608f41388a7b13ae29dc2128d3b148a322c32087751e36298a734c1fd1e5534ee1b78d3b0b4a0f4c7a88e6199161876193861d077534ee2d283d3131e242c1938c8b1ef6) (ReplayFast.packedGroup 6 0x442774c36305c20d9276fc59d09721742195c0c506560d0a5adc5bf0b82064c5ad4ecd809a142a566c6f315993ab600a801700793a9e0f181469cc31ebc3954e59805a00c42e24bcd8b062f3271fc5e11893157c5954b3b895a1c3a58bc09d012e13e44bf48778d2e295a42ec5890dd11bf62ca86268aa302ec0774477862e1f720fec8291725075e13781d700ee277c21281fd1916190472c41fd91d625bc35a855113c221740fe447383e60aec15441fd93a224bc475896f07a60c9c645878d07720eec31a81730f161e1479f884d10b6215c30f815110da222c3f481fd0436211c57b834708ee030c2398d17023a174c4e9455191d625bc35a83d3064e322c3c683b907761e2c3c28173109a216c79f886d1116187c3f481fd04360d041a3838b08e50a8625e85cc84d307d410d420b9cae277a03bc1d7064e09bc35a826900ee1544212820b0c1617f42f886070542239c1c38b1485430c9c1e98c490dfa0e1c49589b5136e26cc59d869f0d2e0a8237ec32707a6312437e83d3064e322c3208e37136e1a7c784420b86de082a42ec3d3064e322c3c6887707761e2c0b98f3e841738fc1058c8b162e0f4c320832710b9082e58b820b1c7f1fe44198f8912f5367e3a0879d0ed9082e35a820a9717033c0934b3b8d3a38dc4db46fd864e0f4c62489b514821a5c7a3461d906638d22a8c077084a267c48d895f0aa20dbc1e98c8b0ca61954753885b11a618744ac87928c3b0c9c776834301923c922a8c36f0d6a267c48d820b87a6322c30e8f4e80ef0f4c19386fd0c1617f42f88607171631242128b3b19161e341dc83bb0f161dd40b9884d10fe01dc1c389b5136e19042a84077864e0f4c59d817310b6226c42b8af70686082c05582a900f201dc71f88470c82187c5208ee9145931264b58e3713052e2e4af891b133e270c5268a5d1d5a28ea37ec3d3064e1bf46e3842519161e341dc83bb0f161dd4624836f171531265a7897a97170c9c1e98af7041605cc59d885b11360aa416e8dec8dfb0f4c19386b512be246c4cf842519163dec1dc83bb06de05cc29b885b11a6215c1e9832712b22bdc1a18793041602ac3b488471d9a3bb479f42a18b260f4c1938c8b0f1a195432987850eea213442b8acf10fe2adc3f483b907760a840aa81a1000e174426086fc90ef0f4c730485d9e423c2242cc775152115460d08eea84d3075c134836f15ee258410487111b3d11ce0a8814d01a909a654a838915ee10946f682690fdd075e13781d70aa2278c4ef885d10b217c423989d290b31a145c589cd100e0db44ea86990d361a5c4e98f8b13a20f1c20e892f12de0c9c1a180cf01920d8c083887710b20bfc21f4b8b904a0c9c2128b8b104a1a1407b8c490bbe274a624c6850d2e04044ea89ab0cbe078c371485d864e31244e683c710ba182c2fe89ab13a222061c18c0690bb31244e683c7083a0c9c1dd86b506da0d0c2208edf018605bc05581991f56274406781d5110221747794edf93be31244e683c7083a0c9c1dd83b9125e1ad41a18c6f088210fc061816f015607cc15d819905fe3eac4e88593019e1fa40ea883f110221941288c9c9893312430585fd0be226ac4e88c7313a53126193842518922d444e94c49904a31245c5cb8b06c5312641281011c1e26aa2e4c59313a115460eb826f0aa2172476f8c491cc617c44038f771b8e286a7c5c8250cda3eac5778f8b025a1b8a7c5c8250cda3eac57786e3017606240774f81884a3a227bbc6971b8e2872624c327144e0f1c731860b0bfa270c71b8a4c8b9317246244f2b88fa12c2624c83318921fe273dc65b0b7d312649189a712ce182c2fe85f10c0e271c5288a611d5a28fa2e4c5c918912fee3b98a5a8b932d3c2f8860b064e201473d8387084a2c542e48987128e3eb452d86990d362fec1218dec9cf726dc34b88071371172634f869d0d2e3e7c795842506c637b401a85c90206090c11f88631cf61fa2624cb4f0be23e6c52e455183ae09bc2a88c491dbf2a5c6e38a2a989331246e388f712f624ec731860b0bfa17c430389b11432286c50b8ead808a164c0678387064e1fa42d78127068a309c753848f08ea03ec7914e8d8dc61ba42ab858e9cc720943fc4c499cc6289a2a8c1d704de31242a888330ff2182c2fe85f1138e29446398a609083033c4204551900e1542736c595160d15464028833064e1fe45a887fb0c160dac58a8ea70aa23eb452d8987128e26dc761842506c637b4613877701f208fc5624551864e20cc3fd836b162a1fe4305880515ba39b43cd8e8d0eb21db421283631bda00d408181051b3a090c11f8ec30aa22ae2746c36b1f1a26ca736cf2b1ccf324c4e04c49952e31245a88a5c9c9717f43fe4c4990663e643fd83a71cd92b7641983d18c0e1fe20ebc1d713c2399c0eb89df13c20f444e7884b8eaa1fb21e8c1d713c609bc4ef89e107a21a1442589d30bde20144ee85dd096a13544ed873d18b1212e4f184738d2e3dda1e8c9df064e09bc1e889d308e6212c4e84abf8d521a9c73b484b8bde201440389dd13aa165458389db16f6135439782f10f821ae635385dc88e73e0440289d90ee627721e8c32707a227442c98c7913b23bac3f88c1101ee0dac4d581e30c121c3c0a08485018616ba1e8c807100a27544ee859b0fd21bb47c941d790963e444258abf15ba))) (q (q (ReplayFast.packedGroup 6 0x30ec42343f791ea23e42118011001a003c01588f1005a00bc1ab83a111ae0d641e2806311d211040e8890d0be217f44828c731201018e01588f1005a00bc1ac83c5001a003c0088063065a22ec1fb8925102e00ac478800d001e0044031832d11760fdc49286351cb2240432088ab00220034007832d1ed90fde016802f07ee0d62031c06311ea108c47c406380c623a601588f106d6372a136c641102d06a641187f880c700ac47888f511f200b4008800f001a00bc0d4892100c60d5c1ac890d07420f147b088d683530d8401588f111ea23e4016802f06b20f1421f826d0fe901962ca86410b59018e01588f111ea23e40168011001e0034017835706b20e7c1e288cb087e0c1c57e891c805723d447c802d00560044007800d06da0c940d488e91fd6108c031836301ee04fc0e08c2500ca22ea031c00d0022003c1928063120a3fac48681a911d223d447c8ea51786248430289011bf622ac211836d005a00ac1b180f7027a07046128f6d901e22ea752c8f511f20db4008800f001a3fc4031890511ea23e421181a911d20c941b680310022003c006802f0c0a18341d4890111fa232c5f3836302061c4c4888493042a05d47528f6c97630c941b68bb080cb0044007800d1012203c49280651156400c4805001860e3ee62ba87cc9d4b0f647524bc587b20d0415f843e80c70044007800d035223a403185f91789018e47a81a911d23fac800810d00c600b4015813f1f72177a803c5ed0b81400647a88f903520db480088f511f2108c7f5806303d206a4474832506da00b4015813f200b03dc1b1500191d20044007800d0bf23fc27f9c88904353fae47a88f9001a003c0089001124a0f740d488e91fd624c42f9832506da00b4015842306c603dc09f81c108813fae008800f001a06a44748ff30b8e182c7f583a9119623d447c9001124a3c8e1ee8423064a0db41a0836104c63c8a801c641181140060d488e91fe63ffe3058e629ffb107c12183609e470f7421f4ee3864a0db4210810506c508461088f2291db0f6c771426d85ee08ec015802f04da0a4c4764ff38022003c0068bc4984b0db420c8c249edb238c46f802118da3db43864feb805a00ac0068143028e347e0d6811697f312344234bc591ca23d45e188f883530044007800d0352304447241a9864a23d447c836d0022003c0068bc5124a17140d4892c8b8b0f7460341a991ea23e45fc8421083e00340078011178a24941ee85c5121a0db468f8ff30c02241447e8101064a238c46f802106560d041b28edf03e2210c0d48ab7097a376a5fcc8f511f200340078011178a24941ee85c515d224325e2c00d0022003c5fc85c5121a23d447c8f0117892fe647a88f90022003c00684191789171619288f511f20db42e28bf9019e0d0c47a8ffd11f1171619288f511f20db4008800f001a24941ee85c50bfa40022e2c00d001e00444928fff120a00c401685c50c6a30547f545c591ea23e41ee832506da00c401685c52003301c4804fff8be2347c48080cf064a23d447c836d06863ff6008800f001a0f741e38bc512493efe1ee832511012f1640488ba91eb0044007800d11ea3efc5e24ffb8be2177a7fac2471b4130360e082f718193efe0178ff51f7d3fe63478e089fef20c44014ff5801e003400888f50ef6203446e4fe18f4e217a7eec0ab02a53bd621680fd06c533263a787ee978b202449248a7909a229a484c82b178923d666488f50022003c00688e5124a003c00680111fc2325446c48f5801a003c0088cc9124a3f8446c8fdd121a242477a837111ea24c4748892d1fe717ac68f4fe98b2a304a77ac00d001e004466489251fba24344848827005e23a477a8fe90c1a181447e89010c6e3f047df4909801a003c0088cc91212249247ac8f51fdf10947f6c32d15b53fa6016802b001a0e9c73a81470286076408b4fdd801e00340088fe111b23fa47ee88270ff13f7647a8425065a0044007800d1fd92fe6008800f001a24b42fe8bf8999323d46648fef1fba23c27efcfdf0fe13fbe008800f001a3fa47f78ff18fe223927f7cfe9084a0cb4008800f001a2d3c7f6c5f10c16241456d88d69fd717044964fe9805a00ac1b5837106e623a44908ea78c163a9a664c8f50022003c006890d1fba23646648c8a9fbb00b4008800f001a00bc7ee83571fcf30d44724fe5820a173a7f1c84d114e0f9a784c0cf1e113f76016802f1fb93f86016802f08020d627efc36b06e6372c4784fdd87360d5a0bcc44502ee10fa0bacfdd088205e40ba8c629fbb05fc0bd8c6285431a741504fdb84ae0c3417a4cc98022003c00686350c9633244964fd98f5e2dea7ebc7e90e0616aa7eac5f11fa720cc5bb4fd19daa221c10c4fcf8e521cbc3db825a9f9b1bbc3788ac69f970ea43fe4fc98f221bbc3788ac49f8f0c1c4a24fc589821e627e1c147028606b40f44fc18b262b627dfc71112213ef63c2801e9f7712542468ac49bf71a3c2c988df004218dc70487e91bf617327dcc1b103d13ede2f385be9f6b03ac1aa4fb389823ec63a387209f5b13142638ab89f3f101c204806c9d2316547484f9b819e16ba7ccc58b0a193e4e23e84e09f231a346ed4f8b87c2072c2234f898fca0d027bbc1b103c93d3e4c88015002624627a3c6f106521fa2790c5eb0bb93c261e9834297230e645c84ef38366) (ReplayFast.packedGroup 6 0xcb46698e6f1ec5334e21d805f00c2331454f8c3f12d90e4660e89850142027c1b58391070a25b44ba85ff19a5332e82289a50cbe26a4362882f1995411e0428083010230744c2896d198a3d8c34089891a2e0c946c850459552406a821c3dd18e14106407898ca07f166c81ec6971815406e362897d1066269441a8cd59096268262ec01902c91b1660e89850d8a17f44d285ff20351a0660e89850cb61a0260ecc1d18ba02940508083010202142c98595131233544c685f30d421b8260ecc5d183a182c30489a513024076051809f0106020404287ed0fe21d3c3ad836b132a25c414c822d199b0dcc7b14c1d999a25f462e865f1352028404f8083010202143628833106a26944d0901d19aa317c4c686410b5a030c0a383a3183a1d5c4b8503b87c240e632a8816891f194c24785aa999b333467ccaa9134933360508c5d0c16027c32f89a90b4a1b5405286e10d0a40e41d0814501ee33347758988999b317430586c5105e268432f89a919f2333281cc083010202147b1903707523c8c4b850378142027c02e8147028a02ec0794cf981421b540528c5d0c161b8432f89a90106020404286a1131a19045ab8cf89a6b0bfc69a4ce59fae125a62ec96d18ba2e344d24c5d99ca31744b680a501421b54372868518e540d660c896c98bb33944b6865f1352020c040808518ba19044c6901b134a20cc417897d134240cc4ba9035079a342281ac42306ee1e144ca8b271d6225c2819c377064a30fa67ac22706b132e63ac8b9b808a0e345cd4c5d8cbe26a44b680a3013e31744198835134a26843c289950fe23dac608836b197225c262ec65f135225b44be9033132a317467a503399ca40c62c98e0299cb197c4d480a50142020c04080851312335480d89a50be21b84350898d19ca2654815c5950c82380a672c65f135233948154bb787be10fa32fc65f104a26944148bb6987f108c56d465f814a028432f86e50d8a02040429031134a17c461f50318cbe029405086e50d8a020404288070d6617cc80dcb8d12d932ce64c89a098bf02940508cb30dc1197e32f8680976f20b44be89a118be25b41bc8bb699671a8480d4bb7976e262480e86090fea1d544c04bb78be62edc4c08cb30fdd317e4168c5e924f0d5c05d8926a05f071c35e502d858610fa7d2cfa50af140ae2f886c4a053028c04f823b048e25c41d28296a04f0d3c38850258142027c0409018a0471374394502184761cba80fc68f194d40762e3901b8fe2028404f808106d60dfc4b69019828a051c05d8116a02f03ac2df50158a1a3e4c2875013905a20d466eccdd135140466858a0ea01f06445fb801b01e140361a9900b87e60fd40365009902e1e2c1eb8c1e9fe30e7c1d0804e9d7717ac2de41ab8b423aea0c0c633101e06ac0c081649fd716543f44fe784ae1caa7efc56f0d761af42b4817715a13e7e67f8b13037604427c4c82b1edb0c643f04d259456349450a4f618b1620d43744f0d80620cbc4234ead80b623543c94ea58e0a3e2273bc96d002a005c00988d69cb30c941b683609bf715cc324854e9beb073c32686bc9bab372c1b08363048e04044df4dcb94b23a245024dc98146027c1494d35860a2b42696c46f1be900360068f9e957f003455f4bc3801a3ab25adc00d16b52dbe0068e76811300340444b33801a3722043c00d010d00f6006803c81170034045403f801a00fa558c00d1ba90106006804092cb00344b24961801a34d2339c00d0ce5249e0068d2c91f30034599406d801a01b210bc927012a2384025c0cf03a2244410b812b1e1a213c02548e58c0604fa46ec18502c91cce3ab8749119608b4466435f91f2209c472882d1786003448c801f010e00fc01e80410112022c403880511561abc46e87c10bca1ccc49888d10e7a2ac42bd835f185523e60068bc3003e0224045896106d60e6c47288050f82259447c496192c22f0c2008b6f001a007c0208089007622841a98355059a064418e8d3500da08b45f6853f0a121fec46d884b11c925860068961010e0224683444b8802112c0c4835492c32f0c00f840108c60dac1cd839711ca25844654d07901210e2682c18d03cd2f0e5e1839b1fcd2f0e00688a110561004043808917860c6418b882106a60d54119819100da2f9e2a0870e978720ac20088090872118a490c3971a0924761aa8359073e08ca2a7c68f0d75084e2e8854f0b9d0836109820d15892446107832906890496080812491eb033c47a490d8c0e3fda47ac75311e9241641283d0842f0f6410b8348920313042cd86870b9923f635685de84ef0c0410982768d3f011434f48f995622342471c59b11c523d610a8d070fca2bc2478c2f7087d23a611d829491c71a5c2e748df8b061f5a34fc4bb09e91a76161827e8af7166c34385ce87ef192c63642e1904e1fea031c6070a1500862c985d0801f0b84007401183f207c41a0400f85b210fa006c011001e00340108fdf11c900c619885990fd100be2a4857a805b02a4562402b890e2b12010c8f511f2108c008800d001e00ac478802d005e0d5c1d088d706b20f1403188e9004224c42f88f61121900861fb88f511f2108c008800d001e00ac478802d005e0d5c1d088d7073e232c03188e911c6237c018802102021a3c34e869f121a181c47e8be7008a1c4c488836706c608fc121833110c6)) (q (ReplayFast.packedGroup 6 0x3b7405280a3202620c43f0501398ea01842719013095e3b742428391132226842ba9025133a1dd44d4882716a638d44b8896d0eb22322812c085010626841c889910aea02044058805131a3e444d450138722264476e8083010202148098831104e26844d4901b8aea1dd44ce880b1f222632809c01d0142265476e805f0ff61c441cd8b5304613e46345863b0d753cce1b9834284d709ac1b34edda03a2692715c085003a080426e872e9b9308043974c75814231d2694c7e51939342640289a89a0700640774d01864a327267ec0cf06e20d0a66ec3cd1f8d33660428083010230a47b183a512fa0f74669c42315d930a605089950146027c6144cd181d6332e1ce8356985308b46144cb5845a0e5c1a94c8f9a2e02ec5774c8588463962630d04112f1316e36a812b0252030c0808d171311229e4188e0e87d3229c1f44c4181d6170a610c01901e52abe20c8c54929b0e7430180eb1afd197e2638f90893b0c941b2413b803a1372050c0850106020424e8f6301422694608896d0fda127405089a5027625f437f805f0ea225c41d1865f18b5127624e89a9014226943c289a118a6340a24ec13b12fa10046308821100a20ac61040a1893a32d44c286d5027625f437f805d00c20284557894d0b7e332c66c4aaf814204ec4be8c4115fe2aba620ccb5130a17ac4c4860512da028409d897d010602040428f63188212d46428b5312e20e1c080832520420d92642c13b199625f2620c0a1027625f46658cb5130a0e444c8860512da028424e8981027625f45a989710ea601146208c851c562682642c0a501461ebc3ef40a1893a32d44c286d5027625f437f80830102017c042806119a2334c4c48cdd0c0a25b40508019003612c42e180e5191e3d8a050ccfd014602840418081073611a4642846a99fb18146698081131225b404286d50106017c02e80611ec603bc2e184b1003a323e11b89990106097c6d08dc9191d33e61928d7299bb127437f813b12fa32d44c28cd10daa0174030894d0b7e336671a8b7701dd253600d894c99a71b5402e80611a2e17ac75d8e7516ee12c400d80ee99a304ec4be88271062337224eccb5130a04ec4be8cd119a626843c289a9104e1272669c831093b2d0c24e4cd1996a2614300813b12fa1fe4665c827155d32d66658999155e332c4cc8cd1196a1ebc6204cd1827625f44138b5312e20214041808115fe3d8c05180a119a211ac1f881d712f1334610a836b074e25b41928caa9997020c040813b12fa33444d488271996028c0508cd308d211ac1f8843899a70e944b890290e763072668c13b12fa0e444c88083010202143c2864b134220c4668836b07360e941d38f6312e225b41928eb2999704ec4be80a501461e5c3ce89a110621f7265fc6050ffd32ce16182c9088d326629b85310d85317e3498f328cbf197c11b4c1d8dd61c7a557c9a90f0a34044d04681840208ca09dc13b12e20dd43408eaf13491f263c3885f02f22b52340c681187a32ca340c13b12e2029405189a90f0a1dec4d0899d0d021f6a362c2fb10bd1a063cb87af13321996375873b1951197e051809f0532080414b42178902137a09dccf9042e268421180a3013e020c557865f12ea0e7c14c8297043e097c34089890d8a04ec4c2465f8daa028c04f836d064a396432f87c9047626144c482930cca345a557c423072226440418081010a1a14347868b131226345578f6306da0c9432f83631a522612557c3911322319459688230bd6203c4d4898512f22a7e3258b568f93028c04f836d064a396456d823b12da0ea414b46c5998a25b41bb8d8f15b504ee050809f0b26197c60c85cd0b9e25d44b684b501ee2cb41cf8849027604f2340c6ff072226446588681130a197c4ba8c65165a208c2fc89a912da192c63f465f8146027c1b683251cb208ec149829704120ea4655896c842f085c4d28379155d085e3e2839108761bfc32f86c5042e25b41d485f9206e2eac64c883a842f1b1437f865f130a108c1c889910106020404287c90d0a1a2c4c683770722264410b85750e96124c27784b50bca03dc1b1832d1a11085e1c8899104c2260410b85f5165a25d23e4c377072226440e884230f911b1637f865f130a0e444c889890d1e164c81a86ff0cbe26141c889911312164c130809511c204641d490250c1a26042ba874b092616ac27c80470f123b74427465f8f8a0e444c8865f130215d434089890d8a25b430283a920491b1634786b383a21b02340c6d500c23aec2f58d17096211f42f08cd90ffd197e36a842308760e440418081010a18045968f630ff21ffc1b6832510760ea44b68adb1312345c66c8aef100e1aba1c8cc1d130a0e444c086c50d02269432f89a9161e33f2340c681183a26141c889810bf61b1479389950d660de4809897c8d6730744c28391130217ec34080a1014a1b84042808118be1acc54f84d5133232fc3fa4a9f983a26141c889810bf6029404f850c8723406c54f89a507221fc254fc65f1352406c6658979079a1b143408c1d130a17f441789a1083a334c4c48ebb1a2e12141968a9f1bca411c1b1844101ee047c2f084b509ea1f2c2784a9f8876020c040805f010a018454f836d1ec539be662896c99a7332c4bc901b01421a040528c1d130a17f4370865f1352021404085c70d6639ec06183cd0106) (ReplayFast.packedGroup 6 0x3d22829c775150d41462ef904f81760442826c4bf0ad213da825c2f104b5412600d8019096601ac11b504780ba19ac337806ca08b017400a8013002e22ea820c68f18153ec61238fb0a06f0e947fb50358ab6120429050298442375a63ac1b318e940960c481e49c5738ac4fc501d8f4a27da80dc04d203138ae71589f29fbb20d46ab4fa1879a09b2432cfa113f10f7e4328886860b0f7c182843e843b222410e4fc583c61b9a7d6c77513ed3e963158625034a3f727d0c77313ed3e0e08780869ecf192c3478c8d0b2631b463185cd102e153c24a817b098e1e447d24f0da02a0a3602e828d009d154e2a98f669de7109419683689dbb04240434ec584de279275fc0b502a539be12a82949cd317c42ee4e2b8f0a27f2708c55f010938363d2866497af182c1d38bd697db01742c586071fee1b7c1d383a5009e143c286847d17d934763bd89f29a131dec4fb4cef865a279266cc36d188d33565138ccf8f0a2882662ca0b042a272a661ca1119631e145054c75817e0592630c9e7135a279462dc3771edd2f0e02e8013178530fe6d78a450c82298a341c53f0d0530f62a985390b2130a608685de97a3017400a8017002624925bcc4e116df142c286853d09652c3e52b878514b92bfe02682989353013414b49a585e2020e02e8082814b029454245cb8e76172a03bc26100ed002e19b800a8f7f0ddc61f47bd80ba060c036467d8f7a02443df46798cf201a433e49a18b3638424cec5951f4121c6714887093331f94786420d804e08324cac0391f59075e19b81d6932300dc75f498981323e0a4c2c9131d8917161c185c488f311e470649818e7e3f124bec7b71fcd25d62f38faa92e30af473442b185d60ac210bc55b042d25b605f8ef292d32a1c3ba8a8892cb1e1454448d180ba0054009801711a124a64b489f88723017400a8013002e24a2052cd1d152502865e8809f80ba004c00b801512c9021602e8b78810700545b7408194a23c0c530405d8142265474180a5135202140418081013e3d8c02e88e1078e33ba052c05d010a020c040809f1ec602844ca83dd0e220824470405d810a020c040809f1ec6029402e837112d90176052836b00ba26041c88d771349029604280830102027c7b180a1132a01744c08391134a2c3c4c2897d014a0e9c4b683250e22082465540a5872226944be80a505c226a2052c05d014a2602450c64b18250e4604280830102027c64a8f62813f0e444d2809f01422654593837d12e10e4604f836b00ba26046568989072225f457f88a113510e46614897106ea027e02e8981013e25f46678aff073626a4052ccad1142262204fcccf00ba26040508995161e26441c889851332027c2fa860d1312316c4b6409f985225c412380a1132a01744c08b0f130a029404f850f0a1a121425a87210de625d4684899c872326444cc8c2912e202844ca8eb70721264602e89811962262463a8d7718c10e46050899500ba26045878985072226443a08247134230f44d4864b0b561f9c64e48a180ba260405089950e1e2284255898498eb26241d08c6192da02844ca805d13022c3c4c28c5b872226444bcc1011e0525d61c889910c96020c04080850b562d5c2ca8c60914302844ca839113221b56325903081471a2c35e405d81422654388820912f226a476e897d01060204042805d1ec601861ee88e080bb25d44c288a11dba25f480e89a5185225c41ba805d0daa028c05287db0f2e31d424285ab00c21f8c654899892eb3b744be901d134a30a44b8837507222644662896d03a2011462d48a19dba25f480e89a5185225c41ba8423072226444bc89a9102a192c220898503a239ba36ac0a1132a40744d28711041225e44d48edd12fa0e444c888a1102a192c4c288e112ea30a436a89710e8e2662470c36d1985228680e89a51dba25f44bc89a9114230244ba8c2912e20e34470896c914340744d28edd12fa25e44d48c0912ea30a44b8874700c2266236ad01d134a02844ca8711044e30a436a8c7509c6020c04284a51142039468b8c2389ba306e12d872e80c325e44d4839113223b744be8c09102e0f84470896d03a20182470d01d134a25e44d48edd12fa30244ba8817078a31d42428cc50742261406bc355012b030c2d94061812a23844bc89a90142265402e8c1b133a1e0c3c0884d10da40744d28975185225c4388822718ea138c0418061008a04ac09480a901ae169412d8d55095d25e676e897d0142265402e8c3d134a020c0408085101225e43f6875b0e2225c41048b2718463d8a02ecc7509c60e444c88083010202144d0902519aa269402e899916561cfc3ce8cd91352201c4c686af0d163d6c790898899b326841c8899101060204042901a80bf1a2c31d8ca680bb02844ca8c75204a129476e84e30722020c04080850daa1c4402e883b100a201c3e086af0e521cac26e8201191e228202ec05d0142265481287110daa31d425284e30106021441087f90ff62d244d4860509ba38ac4b6872f19b2096a02ec0a1132a40943888c75094a3b7427183910106017c02e8085206a40a43fd87c10696201420a5035903620ea277c4c109dd40a6042872916921372812c391132226842ba8985072226440418081010a40a44d48775133a202c8125029872226440418081010a201c812c98d20271a2c31b86ba9dbb))))) (q (q (q (ReplayFast.packedGroup 6 0x3ccc4fc51cb94c229444fe8b59138d47260b18086a38f2ef451051c584520d4a8e1c6a10bb9470655a8a70a37f157459251bd884627fa8ddc1dd1ec146e61e983bea36f178405d8ab099df0c9467751b5884a285268fc14712aa347c0a151b39416107451051b1942a107451551af842a27f28d6d18b102e1dec6955169945645a44fe4c6198c227c28d5d1ab0f3a1e6c54351ab95121e9454751a987360d528d3c37313e5469652d868f14e93bde77b8a56a2ab45544fe51a383722f0a8d0c26f2089467e5098c8b13f546761be8e84a3371984036519994a2164c530519799163eb28caca05020226ba864c3fd2191464e50181d713d546461968b06a31f330c50a4fbd802a3ef28c6c3d3079a279a7decbd100263ef28c5ca0b23132d5c5104d1985e6346258ccb1914f5461e50a8a2b151a461649a89e2a30737643f85181a0160d628bfc9df144e3c8c4fc517d86fe26f2131c01104c5444e8899118a2f72a4c5468d0b13c545e640b864b1aa5450e8bc914313d945e619281d722ef283c8888b071419450e4f289f713d6450c4fa51758de63eca808ca0d2022272a23fc53b08fe12ba63acc750c6545ce0eb89fa9b97372c4e9517194ee29cc53a8acd13ad45be1fe8358a2db284c4fd8327077545ae50a81d713f945a678089c6a2cf03840604b1f963e239a8b2d111140a28045068cd7135d458e5128775144d45868888a05183226ba8afc327078e0eea8aecfad03ae42c27d9c2471f65456e592847f0115456666289e4a2a7454c319501da03a27d28abc9fd14c2455667c89c6a2a7449c2df5151941628844ec8a71115e26f28a7d099150d453623e84dca2972a4c3d28a8ca2930e741aa51479f7a2492566c2471599451654e836d1451449e05e9126a2870cb48a0c593160d44fe42c8a98882301a40358410a27b28841ee89f2a277088c16951399512277c4e18ff514b944de2eb84dca26b0c1c51051338ef62a1a898d0f115111f7641a87dca25f29fc4ec8d0b14f944b60de81b50c6544ae50a8a0b22531dec5075127830605924c0c98113f1099e1338f20a24b09bc50a4b6b864e2daa4c0c9f513da27dc4c089e8908b292c4228a4ca2472a443ba8a98a243050c0a2818901e5447e379871ea23b29cc5068a2313ea3c044df511b9422289c4fc8a771e02270a88cca4d0b26297288bca4b0de6292288ac77514e9416e82d89d6a2271dd42c98a5aa22328142c98a02a21f02440478438a21b209c86c510b900e4362875d0eb148d44262608c589f6b0e647da510795222a0c3bd8a989e6f3cdc548510594fe1e9453e5071873e41c287cca3f21f22a5a881c39f06a532f65428a8d13c632f44fe510194c21a3c53d50eda1da295a87fca730d1e296287eca5d0d1e29da87dc9db20e626fa87cca611526260454650f794ba43cc2e650f5951230ac54750f39512130451d50f18ee62a1a688cd1114fe1bcc53e485990b22a52877ca5f0d1e29e2876c68f14e143ae3258a70a1d30d4c1ac839d01e1439e5658a70a1cb291c52587731499438e52b90e197f6297286fc9c121bb1dcc4de50db93fa3eb67d689f8a1b336ac05250d795062a543c28a98a1ab1414869c53d095d434655d83609f7b3ef446650cf836602fc08b50cd951a190453350cb80d201ac2094fc5906a3f12864c22d072e0d6a42ec83510b9431e63685ab0b2a294a862c49b0a1214e424150c380da0ff484050c1843e39ba5eac58b17a942fe0618146a17b17b480b50bb8bda401c07585bf0a82258400690b984520d6a803c0eb200d38c60a68e30a16f135439650b5881e1422837d06f14b542ce4e38a971b9e29ea858ca0f0eea2842857c5c11b1a03ba856ca511ae335c452350ab861a0a3a854ca5d20d6295a853c3dd088142964d2872e9e1f072c78750a38f761ee45e150a18f6a1edc5e1509f8b120034410509d9112215a84dc77513b942663bd8a7ca12f136426d8013008124c600b8013002a24c2017c4f5005e13e284ac7851519424e14b8295059a0c7a848c06d095a16f2847c77b14710c76166831ca11b155426e508b863634e2844c5ff208e16fa83ad07514b5421e1178714a10b13442f143df861e1f6a16ec1f105ba0aec1ef508394ca291c52b85950b993f863d48fe0a103039c1aa507f8c8218aa1fec3ff07fa01b283ec0e900d9098e1ee800f087e0d045e2826307bf09441ef821a805b108c37a802ca0f71fa437a8ceaa0f320c45a1507786fe0de44d84f778dd23ddc36f4c698c6e31a2016c3dd06da0c941b0836318122f141a1801102fa14dc01650758eea2972839c3071eb141c610f83529ce31cac738872ea0df1dec52b42af855e00521fdc77514b50fb61f783ed00d90fe61fd83f900d941b628a8ad0a0d71e1453050698ef6296a816c2c92059419e1ba832f047e3272832d06513b21d1453e50658e6e1d444ed4ff194f218dc536405d80ba3fc2806c05d2019003602e800c957f017455f4b5b80ba2d6a00ac05d0029004e02e8012802f017400b496180ba2582339c05d0ce523e602e88f8809f0174027405180ba0142573c05d15cd01b602e806ca0c70b247f1466380ba199c331806ca0c3062c7da505f85a208da7a1c05d002e3d0a82ec423144d416e1238a72a0b320bc5a1500b80ba402a82bc2d10326104282ac0e707320d527a4c05d002e) (q (ReplayFast.packedGroup 6 0x69c1bd84bf05fa26229a6ca8f1a16277a9a5c77514714d265228a411eb71a3c7ad5347a3aa254299ec2cd059e0d6297fc01325fd35769a38d5d26794d1e21d8d5d121e2a045238a7121d643b452b8593102e1e341eb8c1925cd35768358d5d0f0a246c4cf8f6714ed487e90f8a0ca68b29544e98a1b115e26da68fc0eb0742181468f5223864e488a4a4c9d3143625244f65343842a2bc29a0c35304122bc299fc201007d4cf68759188a543285c9508b56a66f286499b8a1aa67728145018a01266e28222e4c5c913a54ce6212837b1d114cde3478c8ca66b006c0885333884a280a998c7a514b54cbe3d28a38a65b28544f1893514554266543909915194cae50c893513a14ca616682d108cd4c9e2c483fca64b0dbc4fd532382060d8a990cee714bd4c7e50c89e7195626c298eca89144e24d44ef531b94b62b6c4e0531994ea07444e05317849a3f4257cc2d1030a01b216bc43f08820b5c0cc8af8a62b47944f65313835e06e40a25311a316205c6618785079a289a987d11918714c361898460a61729445308c1513f94c2649a8a8aa60f091c4e5530594064a1c6f650459ec60f4c82253038c96205a980c38912b14b662cf92d8a59f265c967897ea5ff005400b88cca5f74bec51a42238b8625441ab82230cc54bf691c8a92824b28ac53d8a61024a271a97ad2f514b54bee53e8a47191a295a97cca0d140a28048888c0aa5ef46b4875877b24714bd65128a75138204960e88124a5e7078437252c1947e4a8c96052f18d7a2b2a977ca6123b64bb650d8b5714094bae085803ca5d32d5c50452e790e23baa0eac19b03a94b962c98e12a5c71dcc4e052e18ee6283a855c7ed21ad094e12990aaa5bf203c50a52dd86fe270a84aca89212a29f20c5c18903160d5296dc9af13622d5c4e352d9849a2b1a80bc603202d3b6e0de8eda8807100c4104f4f802e3d3a96bc3ed085e119a2d4c5a90fd10a3e1cb8229051d4b56504832713e14b4e517868f14654b465c18d3b15c72b8c2e952cf813a025c4c384c109ed4b362608ddaa5970c641cb883507fa118a964c9f707a6283a963c3a303c611aa962cb5714454b0e41a81dd16794b065008b57142d2466496864b123144ee156913aa57f026404d8444a57b09bc5054f4980263d222a1c5870a854aee1f08816848b09143d68c1c976f00e401b872086030c045db503987ca40e295cc80715192f5641a81e317a94ade65489d8a56b133402052b392d22a32958ca0d0f4a283a957c37f13594ab632a8653183d426e1be909b13bd4aae1b989e8a5530dcc4f552a787a60c9c1dc52a587120e4c4d641cb83962b42951ca3f254328b43258a32a53f0c944f48fb313914a7651f84c114c14a6e0478436a533094c04152978eea492a94ac6df08b21b82861c39921853d0e0098f42a33719748cd4fc58be63f12931c42f24c54a4e1f18816a52308bc8c0528f93ae342c53a528d8f0a4402945ca2907ba27ea88fc9d314b2296c123911ea427484c5095289948a15d45165287848e2742942c9f718122892941c9db248a37525ccc6eb17314a069388a70a4ff010401e85e2a1eb277c544824721e949f63b98a46a4f728046538a08a0d741ac52e52799402273c51b8935142d449e53d8acb94122d5c50f491d94e22b2c53b416582ca449c46e8067123949de50a8a6114a249d61968ee6a4e743b4938c77b14e949a693489fca4df181480b526d8ac61f02935c6a30d4a005a934ca5113c62a1460189c6a4cf423c51a5239a47229d2932ca3913ba27dc52588f51381498e1888466a4c31dec505525f9442289492ec773144d496e4f5821513a149661ee8c9aa4af108c51452559436286463989b0a4a70de41be89cca4a31dec875524f93f229745269243182a270a926ca5b18e62702684cd0913e52cce5588b32a497108c5125249864a2c1a8d7d1af13c5491e41a8614a48b108c5115243a42e2932920c82f21b148fe211923d944248ee3bd8a24a473192c525523794b2274c7068a5aa46b29244e88e0d149548ce13791ff24021dcc5055231951a2a1454b89e3245f1e74332512f8ef644ba916c80b21b148ae0eb89f5139226b4914c24706f610941b052278f3a1c8a912ca25150e24d44ee522387a638da63acc750bbd48863058fd2a43f29f44ed8a231be227d290ec659151144e689c89f8a43728e456689ce96332c6453b5219a3a229228edd1db14c1485e54b864b14ed47468e88a8ca42b0d641a983a101e1484e5ab8a28a423205c8c689e5241f30244ff51e3a31a478c4f2520d902e34ac3ba8a1116ae289a905ca0f152629d451289dd115e2702904ca01083a285a903c5ff202d48162af84dea407030c1ac5025a04a1b8a900ca1103ae27e28ffca0f03ae27da8fec0bf007945768ae916aa3f72854504864b140547e650691f7883a288a8fac1bb036618ca77ecefd144d104e1678412a3e742241d851f18772068c0aa51ef94e62e6451951ed94b230644df51eb94b647a660c89c0a3cf270458389be85870b0c3e642a9877e0eec16f82a8a3cb28148ed8c8aa3c70f744ff51e1940a286c20c8dcaa3bf29245208c0b14594776714898ea3b729543258a40a3b3205435e4219a13a086289ad13513b1475e12781031329475605d803ca3a7106450c4d619ac2291a8e8c64b14e5473e1298206a39b) (ReplayFast.packedGroup 6 0x48929c7c3a90ff534ae10b938f272a34ac8fd93a1a222380a9cfc64b2062286a695d38f272a34ac52a859318721bcc78d4d2b9016192c97788170b2646446955395a6fa3d94501538fa71e4e4e8fd9210a71f09bc9bc9384a71733bc90892ef228248e29c2d37f270a4e2c9c4d2d527114e2e325938aa713463450f888113e14e164dd8a9f13614dfe5228a1913d63e544da537d874235da9bcc3a91aed3d968e98a19136a0ddc4a4ca4514323d944da4217842e25249bc8e69096a17c45428a8d15fa2e2454b5379929229445308593151a2a14375922d987228524a4c94924594dce1d087fe99b30cb466c537190664dbe3058e0ea6bf0cb469e87e9077206844b8824f1de549a630591689e130c9c4404c4f865a0ddc6274c9b896a15942834949842e20bc934836b26be25245f6839b074a0e9c5a88cef1936282c4f98f091379326e677933b193627944e589af20be280264dd36f13da326c4e9533b93ea276c4df905f146d252610b882f12923c362f887f89293085c934836b1292282c88889ff1e1a0e841d489e519de49644e54f0d940a28344d78cd71402181c7864949a4d20dac4a48a2314b210641968adb137e0e841d4921e929349a44a48a2108320cb499d83a9126a276299dc36b14ae2b6c4de4949a4d24d7c9b88a1b079a4cec1d083a912914cee1968a1b079a4cec4db5371a6fa4d7a9b6ccef0fd13c36417858b0dce1b7c0c681e5011e3c343f0533ba67622041cf89eca6bf202c6b8505f870e23d26d6c319052e0a64100905f1b5a11aa99dd33913a523a610488e8a4d349a410b5337a4ea27b2951c36d06e226c2934c82f0ff53d367bd8f4c9cd727d49cc89be98974b945304217a45a39ac10b8af1189629ec5228a09143e0f3493489f125aa09bc44083a9137549a61cf880b1c19312e10b8e6b189628545428a2b236249a44fe912525433c041d489c6a4d30e7c4f1873b2741312e10b8e6b18960dac1cf91332312282c4e5866510164ac28c4c64b16ae109474489cca2674e245014217842e15e653d8a71101649c210bc579042e39ac8998a15145646c44fe8f01173a271a899c2171cd6312e9c28af98c9648422bcce6b0af22bc690c92c4842f085c546892794fa202c89942179cd6312c2bc87ff0bea17e44058d11082218cc10b85e5124e082485692f7150a28fc437c73915e110469a2835506ae104457c4579a66e4624325938480fb23fc4c1805b118a216c4518c1f10f228648ed868f083a21bc271860d26f226d413081d10d82110c2bc807d061521be8ed92a323be13043f3886f0ba5462673587c50ffe462430692a126752e5e3258a1923a60cb45cb4e6b90622c2c584836b074a0e9c9b08e6b14f629c450489f112b2275a735ccef1cd61fe49b685f524d2192c9af4e6ba6da4dc4325937289df124c39c8b991cd613ba9a2c0bd030603c2625d345106218d49bf8c4b224d4dfe31a92c4a62f17e48b4c3a90ffd312e9bf9345106218d48b485dd0ffe12d498b8a0b272a0e7c4e5873b18954c5e8b487ff268a20c431a939322d21ffc9a288310c6a0e7c40591ad150a278c39d917aa2d34e3c9bf85f9268a20c431a9169268a20c431a931723162a1298bd34510624dfc2fa85f9270a0cdc31a86eb273e248c4b38a2b147e271c2498739065a0ddc2d593a104c22bc464e82c7262d4e86405917aa73f4d14418863516ae4e7256fc7e715be0d529cec77b2737202c5125385901642b29bfc7c5268a20c431a938523134e0c9bf918927054e163e2934510624e1431a938326fe1ffc1d083a904dd4e1631a9383270a4dfa9ccc3270b894e2e9cb921127154e5e4fe8b5713cd4e1631a9384a72b4e449c9c26f075245a29c1d38314054e469088a14994b285c65289b0a717298460a89c6a5434e0c950937794c244046468a3ea68b18d49bb92c50c6a1f143fd93450ff217e49c5938f942a282c3bd938d9016283a9c5d12727160e7c8b4c425242245a29c5d38b13c64ce44e3538b96ae273499c89b0a713474c9825345a58a4e2c9629389224e09bc1d09344a70b4e0c96293850c1a46229c5c8f312ee28145018a1514163d9c5045389a24e4b149c193851b1646268c48a61270f44049bdcc73138d46268c48b5726f6286a9c2d2c527064a8499bca850dd649da950d2a1153e4cda9c1ca5127032d5c50c537f91e625dc9bf8a049c1b29c44eb8e0d14e94b1650692c515194dfe50a8f6714154d169bc9345150a29849bec6eb24e94d169a28b5722a24dee47b897b1ecd4de652889d1136a22bc50c53778c6a1fec1cd83a5074e4dcc5a1935ea6eb14fc3f04c9b87a6326a9afc26f26be282a9b9d36d04de44444f28c13135d4dc65308cef150a4dbe3758ee6a6db09bc501536b9a1e04f29b4c74713b14c7698e8a10a6cf0f1c5765365a0ba446a9b1ca21141627cc5388f9513794d861378a0ca6bf09bc7628a03139628044d7849318061f9c2d5535da5c2282a9adca71245e275a829ca891016414a9acc24726af130439153558f0a075c4f953538f3a2a5a9a8ca1514f6271c51589fd269f46c4780530ba616271a9a6c65b0bfa16f29a5c4c10b2630c2995d32b1405069e0d38fd5269a1dd49128a0e834f4d349a591ab269a1dd49a68a0f12b6277497e8a7516ae205c7118425065a091c1eb83691bda1c8c3e68ca70d86))) (q (q (ReplayFast.packedGroup 6 0x270c87e8c189ae7290450c8c4f13692f1e3f08d5f0b192e5e2498a00842f35f452041a7972e069c73485f1096a1fe43ff85df105e0dac07b8217073e202c8d58e73141a35cc5084217972e069c2f885df01ee1fe441787ff16a2202c1b582170752457210bc217142a28ac4fe91b126ce271a10bce732161069e5cb81a7042e0e6c1d29361178e1fe42ee8831096a4804137879d1ae7272c1238cd98e821c8a5e3c1a7042e2e5c1d2839b0bea25a6405936104de283c50092b113961bcc6d34217972e069c10b87f70bbe03dc4b4839f06d62bc473989ff1396108c1238366842f2e5c3fc85f5034e25a41cf880b042e2a3451f917b0e8e278a10bc21712d2069c5cb87f90bea202c91c839f06d62bc49e79225226525a60d38bc70fee25a25e3c1a706d62e5c3fc85f926a235cc5018a45143226d48c68c4492d325a450a8a7b145627f489291b1254125a60d38b970bbe03dc4b483a91d8a09bc562d1fb241d25a66b98a03143233644f541a7972e085c3ff8cad0ff617e40288ac5178e20c440581a7151a2a5c51f873f230a45ea0d3c7fb178e20c4405896910162e5c10b8bc7158a1fec41887ff0bf232b40289185034e4f469e887470e7e277a9e8ca3b0e82273a8c2cbb3045a0a6414a830d04bd2f1e5628217178e28545158a8d164e46125e3c217158a2f1c50493cf943e29cc59392c5926a275a5e3c217172e32b4562880b178e48e65009011941a2c9c4e5874720212f1e10b8b970ffe17e46568051158a2f1c32592c5042e2e5c3ff85f9195a0144562880b178e48963258b27244a1bcc3d28b57142e27346d3c74719512f1e5018a45143226d41e6841d03a211041c689d1088608b46d34ac5972e1fec3ff85f9195a2f1c418880b235648e45468a5113fa2a5c4e38a3f0e7e2a3454986f3142a0c9c4d3896712460dc43bb87791dda00c47728d6f158948e63fd8bc71062202c91c91972713445453b5197a162192c8cb5239978e1fec4188e4e978f2e5c3ff85f9178e4d446b9caf914124e244dd4bc7972e1ffc2fc8a511406291450c89eb136a46340e88383178d2e5e5cb8d7324724f364198b44a77f280c5248a41136a4a1c0808ef2a47335cc5cb839b24722a345288a612202164c6058a3f14a2164c60c8d77138d48e691c93bf279729743ba93c99016296a9e3c74113ad4efe10b8b971ae648e496c93bf0daa28229dfc217172e35cc91c92d9277e1b5453953bf842e2e5c6b9839b24724b649df93c1023210ec3ce92e71aee28cc593873f0982416c39152d987364b629e2c74119514b6696c8a4090a7167c42952e78f1a192c3478b5519c24b9a9e0c593278228244d793c38d1e30629e0c593278243fc8f653c1865a164c3f486d51376109408085d10e360da29dfc6d514ed4b665018a4911fe260c5228a4d26661a3c1968f2925b24d246bb8a2ca6931e7439f9348a5b3250c47f89b51bb6040460c84c525b20da291ccb97161635ca90cd219191539ae3ba92389ae72e5c73593711ae64ef650a8a6113fa271c9dbc3711fdd45de123849c9ae74dc4677880b1ae6290450289ed136e3fe61e98cfc9ae733bc8bb937119de3fe44fa89bf084a35ca7fcd3712772164c6778ff9160e27da7fcc59326e210946b993a49cd733bc7358a8d14a229842c98b071bc539ae10b86ff1cd6202c6779177276e4ef44898957149248647fc8a72a77b354c2c98b0725fa465a9ddca5914ba274c3a0911e9cd733bc10b86ff101639ac4898957149248645398a591ff33fe44fa53b993d64ed69998cf9136939ae67793b51cd54ede8ed8c8b13d94ed65cb9165954209ba695cb250e1d2e5e5cb8d2b142a2a345308a2b22ca313c49a89c713c64ebe3058b2ca64728fc66b89c6a2cb34ac5309165145628544fe83c7064e29442c98a8d12ce10641b6932300ee1fa46378bc5107d45965cb882f1a5627f45288a8d145628541e38f09138e4cb4889c60b1f9534ae10b8b971a5645948898a0d13fe28443ce8423164e272c9d5c741272b091c1ba8ced99da32a2889c217172e34ac8b2880b1aa6444c9a5c969065a2c9c9ca5165905e33ac8a1916525074a0c5118a19143626c49a58a16a5072c9c6df91e127560cb494153ab989e24d44d551438c162eaa5acc0cf16b2364c1a44d2b901634aa8a0c8e7125625ac01687e89a5733bc69591769cd744445838a0e9a5733bc6958a231432286c8a08a249a574ebc8a18b9720ea49a49d58e6b1a554ebe5cb882f19de372c9d78a0d1492288c4fa918d110226fc9d9c60b0ff1372e6778a41140a286c4f6918d083222041b689b70c163f2c6e553b1a5460ddc4d653af99de20bc3fd87f906d6182c40593ab13fe28644d889e7231a301a9d5ccef27564eb64f29033135d4eae6958593189e4e9658389c09a5727ac4da810119b133ae41783d0972f2e5c50a8a8d14a229ec5308593220246c48208a3f0b9a13142638593134e259c491832d183233ac4e3836b1aed2e5e5788d2b172e2824502868f25f12e5e10b8d2b172d01f65228a41143228b41e6841d0d1e41043f3938319c215bc7bd807c972f202c5cb93a714aa164c19693a4a75303741aa53a78c962d5c9cf53a5960e29d29d1d18d148a28644f59383083a1944327807d057a4a9a5cbca45270618d45cb81490c6611fc3874ccb845a332a9cac7e90de6) (ReplayFast.packedGroup 6 0x360693a8d63900e069c35286a31ebe42b46a8882f0f6636949954d5d93ea36044f6927513d501f603e8a4f14be2a2c53c8d5d0dd62a0c40386d51531357603e8a1314be49d45274599845a2ecc263c299052a0b9412f407d8b3201f426387e30fca201c6ae8a73149229648e88a8d1fae0fdc75b8a7c9abb01f42cc84c7100e1bcc6f1859900fa131c6b18e810dd635745028a0314121b545054d5d900e1bcc6ae93c925b21b5478d4e818b3201f45858d629b031bcc7aa44c7898e292452c859318722832263cd63100e2c2c2638a05276a280a263c8071616069c3428e8114c2294453d8923134e2a5c9a985932082131c51f8081183217340828103138e131455d8d810e3e1d044f14e8196164f2c585927525b138e641887d69ac710ec0d3868513ca27b44f88d6313f2201c4f589fd1c724b9a6b1cd6304dd01f603e9218932f1bc47e68847183e21f41e481a11a7901f64cb87e30b321bcc03e8a0513ca283c80d8a11034e1a14899880523f501f64cb85991d02201c03e907b2716298283dc6eb24f641ec50f939f145541ee375927b0fca1f8c59392c5084a4e9c49189a712ce278c263837520f549ee5428a21153e29c2740c9eb100e3a024cbc997243329245398a23141a2a7c95c49978b32265c4f2901b1422444450281a70d0a44cc40391faa3671e1450a5133a4f630649be89aea03728145018a0912ee23cc3e28807142a47ec7b393a114153a1e56689cc932f1664743899695bf1fa46438ade9d0f069c4038e810d0a406c9be8e8726ed406e743937b14c13a1e93a938a9d0327c44fe864b272d265e2cc89eb100e01f603e91331aa101f60d3861b0f8a294450c8f65074224d44e88d8100fa1ffa2ccc0fb1426293c52f859315163a0470940fba64203ec2cc8997141a1bcc9c649978d0a265c7438a5914921a1490c4e87866e1bcc80d8e86a2831bac3f18a57181628d280dd371101649327c9c1d71af70e944014ac583c6182c80c4997900e1f9435186a50d6a186c5628d7b1226265c4688a23151a0b548fc8b570ca619547bd92a710b6226c4b84d7b8c361a1435a8ac50de635ec4058a5b1b97323451c4d7b8dd6186c34286b5158a0cdc20687e50fc61a8c352860725ca075c6e586d10d921b3c6bd8f9314560f1c44089c70752406a7c9c3d30e1e1c442548f93093e082411582210a1a0d1c036803b0186057c0ca4d7b8dee1bd437587e5066e2a148d98a211326254c4878a811af60f4c81c8f7b0ca64f626e5c607066e200c6c5836b25f245046e58a60a2834dec1e98b59228226c297cca8507a6387a972c607066e20bc40192e50c0e20bc401858b17821f843888015059a0a2c11852e586d61bac3f28a851442264c487802d805a327290cd37118e626fa2ccc5992222327a7a6cc8d1401166640385989dcf0eac4014599864e03ec19b85991d0e3d347738a60a3cb04044d94f4d87a60cdc2cc8e87064e4dc4773832719fa26da749c04f20293a1e5209371277136b61d28dad206d166619386b50c362b1497289871206251c50d8a6116ae10741e386530caa1fa42cc85970b4e3dec1dc834710ae07cc4234bc1905e162c5e04e1f944222044de4da5861e1f62562c3271432260c47f8a51078e2d5c20e85371e9903ee9908ac5100e03ec5069219151903ee3798807271a47943f186eb066e09bc6d286f70dea1f9434280fb1b024bec70f86d51d25387e3f18e8681f74be407d93c114f503ee19b8f191246259c4e38c0b1c1219248e58f03092e03ec70f4da58d0a29049c991de9ac720c41d283191ac61ac40de8da4a5f32a148758c8a958b2b145248a0d14e63c6495c4ac5a6420cdc56292f9262a201c53052f9a5f24d249d18807276b164c50a91fb1c06330a9d1d2e526934be419b8a4d269228b48c993939b024ed297cc8070d0a4e4c5028a0323f630544d793d325f14e4e19b93a327254f4e1d3860d1fed4e8e1d3883104de0c646b186b1037a4f4a9c9c337100e4e4c97291e5a3ca29829c9d3b914813d7e00980171ebd3606306804d1bce1ac40dd81b11b01236e0098017002a236a7afc01512592b165628f5f100e28527afcf5f158a201c6254f5f958a3d7a9c2c823271d2b164098ac5270a4b948f25385a70a368c50c836d1cf14e1640983372726202c9c2538b9026476c5ab8a1aa70b1f14409833704de4e141d4938b10260cdc30d93a30ffd4c860d38a8b1d024c829eec31304562bfa990c1a7149e284c1939320a7b712a403653d9983e215c563888901920d0c1a3838104354f5e43f81a09d031bcc74053d581a219342d653d383b211a29afc42526bd21563d48854a0131e3480453cf8d6a002a82ac3ff20a92e6639c8b98959b1d0456650bb873a42ea83fc59520fd43461b1810502064342025c38300953f7e7148fde9b5b20d46d6402d806e00b294fc7e5253d1c1e1c38caa898f131c3834fd1804e3f427dec0171f792fb64188bec8d3f1d1c34f4077866e01da122c73b04890a3e189828ea3730c9c8dc53b188764ec2201c82b0805451619b9144a26f157c89b500f8b76403a57fc3a315fd111e04c809b088d4ac634881c90d794a861858442a47302ac15452259eca29420d3c807034d48269048a33142e27a478089b2a41f0f1c470515d883a457a899ca19126a2c9c4e850b19ada00326bed11914ba)) (q (ReplayFast.packedGroup 6 0x1c44387823100d612ba9fcca61189e271a9fbca0114221d644e553f58e1e43629f9cded14214b6696c8a24a7e328645168b4113694d2e9a589f2a7df44d421f5141a2821fea9f6cbfd00294fae2118a2aa7d327f46428a2aa7cf157c2b18728a27b205c3c2913ca7cb0ba4172872a8d971b2c36787f885db0bac176872aa7c727cc52b8cf913794c8e9918a4ca697291c9a58e1ea7c328ec3cd8a38a7bf1c9c3ed53cb943e39644f853c9a5c6270a94dc09125352b9e889808515ce1caa9e2d1010b9a29829dfc03f00821cba9d1c82716a54e4e6a1806ca6d333f44dd5361a762327284cd099148d4d2e19289f29b4b36944f5532f8e5e1ca417887c0a6471e6c52551138e5e2694394455b8aba156c3944d5d8e5615843974927875226a2366d32f146d069e417911281f701f407d86a1101e069a07dc07d0fd61b3440780fb124e3574571c83307362b8a749c8330c0e35ec9b88e92a5f332444e352998f0a19944ef5265951a2a5c4f18acd1525486e5468a2b13fa278c95c90f7864a2b5a3d9c80d21b11b3603e87eb0f66203c07d89270d9a35725efcbdf21ee28d287cd26514fd36b64178dad2226014287bd36914f93d7e17287d89b9739dc7a492ff11b63d7c82f8f628f6701f43f5880f01f6249c6ae8dcb0f66201c8c74dcb80fa1fac07d89271aba069c342880726e2014499593bf101643e483a859321ee1dd46e54d5d9aba2792562c3a71589372e5258dcb150d465e028829899fb0c9467e4c919922270a899c77525093fe639f8c5892d329849918a8c8d570c443ec407d95e201f44b49079101e069c355921a92d32bc47fc8aa1101e2c2c4b44ff99016442c407880b00fa069c35686ab0d0a2bc44039133074a1ffc2fc8051265621147fc8209052a4a642634ff999de4b047d6919714123fe44dd521b8bea32b4703839b074a48049b0826f009e1e744e58591048e1d0425a8722a2674b9c8b8921b149244cc52552f1922e256c4cd8ad0a58b243c4a9899315a12366020803d0bc9235e49688cb119a235c9d388d8a58327f419289fd138e46261b88caaa24b12bc3874fd184be0a5a578c80f034e1a1403e9125100e3f445cf8af123124ccc9a49304a3134cb496089ff143e26c44e6837b23114b0699692c50c964b0496d52c5a58a2822960c1d125e13f468928807066e01f44078261165a4c5c1cf85f500a216644058d1125ee4b045288a8d142a28ac4b3914b150a4e8c4378c390e720f246b78fd090df2a3454286eb10dd449603e880f100e4d2c98b912504de3b1497c8f2313954d2e9a893932422192c9a55235a46a291a68ec64b1a394f063f087d705d20c6a947ca7313ae1d1c94753b9951a278c51f914b1b4d4ed64f493af8e8e342a9d3c3251805494640b925125f94e8e53d89c7145607441bb842308813476942877b1442302468e9284a74327043bd89bca73f26d452889eb272f0f745765393948a287c53d89bb1f7e27c28fcc7d1052d1f2e0e886c10f9611122c8c50d0a1614f42c850fb94e6288c8fc90faa717291c9438b7ea6f7201c41d537786c639cc8de535f9412291450f89bb13e20f1c440534ba66628644da89eb1e02280a9a4ca1906ee26d2995c39f0b3148269048a00a643280480089caa62b020c84952f984de27fa973d3d11512276c3ac8a36a43743d48bd864b24354b965118c2b14494b6653a8a8f14722d044e052b986da0dd44e44c2f86da30ba941c22b0e2d49ee0228b8aa437329c90d8a36a433288c4e68d0b1449475e23e870ea3a30ba414b5069901641a28a0c3a70c2144ce9438c2aa20708b48814bf98fd216ac198832f17f141ee8a5907aa13343b463989bca12b0cc4423507b951a2a1433289e2a0d7037408480c0a0a708bc388500da01640341aa822f01ce01b203ec7eb101e01f27dcc73f1f7138861948e20a037192c60442ff883e0bfc22250118aea34d43e64f4d97fe16426e7c4c11b9d00b6192836d005a327a740c9d107024a1c6804e398c9a07360e686bc839307243604de386da3b8c72c836323ae17326d2ca1918122942366c1a70d460e6c419880310161b343658da506221f7e23482f30fbd36963e18e388f67069c40386850f664254403839b215235442c98da5228230e26d2c83315c7181c40147b3900e069c35286a310662b8c46887b321312b8e0d386a315c6069c351880710661a946d28a6114ae24c483487b386221ecc3ec4da5834e1a8c6d2868524ea1bac6468a3495c736945238a2d14821a1426087390dd623fc4c18c39163616745718b82924f069c3528927141a27948888a031bc63a043428a0513fe28443ce8c8d1402181c60c89af0742450c36890191e9a01343f289cb1eab091c1ba8c9c9e9b2c9c9e289ca9d03069c6f186a31b4a280440590109bc7069c50186a30d0a201c5068a05142a330c6d28f4c924f357449388071d022a346f190529d033a046f186f30fc6202c9a58a929d033a0493a8a1b126a2c9c4e94e819ae64ebc9954de3834e1a8c41791432506369641786070b16200c02e90149ac7181c3ff49279ac6292452c8593124e2a344028d819a2230e26b1c807034e1a8c3528d631436298452b893120d61dec4178a5b0f66369449a89d29ac7358c30d85931b021f943758a21150a264c48783cd16ae107432986551ef6307c43c886726bd) (ReplayFast.packedGroup 6 0x94e10f8253002904b62f086b0821301341d180bf0286037407584e1022e0d7c200886103b220dc2658017061a201c08489a905de2422084c0bf009a0e8c0a180dd01d6138408b835f10c207642658017061a133426784b517b20424042842f1bde2484493812c826f420c54d945f1d45042605f8861009a0e8c0a180dd01d6138408b835f03b2132c00b830d099a133c25a840117b2202409b88271bde0424116812d953604b2084c04d074602fc0a180dd01d613840844837809a0e8c05f814301ba03ac270811706be20dc4a6c06d11b308a41898afe906f126c28544e18746039c0ef8d7e851f0a3c03644b3901e202433c41358262521c2d641318b2a164c5294117843e042620090e8817f042405f83a3009a045c047810d03b246144a68131003a2de2098c117017e0e8c0ec8d7f23aa013408480e70262142c240808f021a4054263822900da14fc8fa81b906a216145c784b5129a46145968a9b215620246f7812d900a51f208bc109017e0e8c026812d2902461459681351786134408b801917a6097c14b840f863242aa09ac0bf290204241d1804d061a2bfc14b821f09c2042c26685db11b104b608480bf0746013407580dd01ce04b409a91d50262142c2668116826b007410f8bb31776005408b84d116dd04c68ea849b07fa01b41899484821302fc1d1804d291e04245e184d32902143406e855916f6045a084c3a3009a430405f8109037207640438d7f099e039c286850b0a7a0ff4986806c817f0e8c0269489218202fc0478ddf291a0ff205fc04d07465224a478131026a17dc30186090c1a2f0c26980bf07fa103c234835a881f0ff4a478bc309a6432408b801b17a612cc23585090b0220da05fd489009a02fc207548f84ae0c3414b548d821241840434ddf826252241d1804d218204d41ad9483178604240dc808708c2133c234c2810e5d103e269857d0a1102fe098948921920e8c02690c1026a180c304860d0936150401e947b017e2f4c1aa840f078a0faca46829704ae10e423488372142377aa46c319061a52345e193e70c65432686484a915495236a468a85152e31e454c548d987e205aa44c04d074604c48c2860d291252341ad8401215552361d1860d026252241168bd32155522609a83a3009a0c644d48aff04025214a4483fca9170e8c5e95489845a04c430683a3009a2f4c8558587043e08b45e990ab06321f6c14b82f104bd521e61f863714dd52167e89483812202341868297010a1182a40c3a3009a35fc286850b03be14f4a3fc3fd217201b2270c25f01220234270547d9d46420ca2fc77328bd42ae54d90aa89c3138400d81168f731ee486c547b821207646c45061899e4312390c0ed07421814830814685d3224c387809105d21c843eb48938e1e357c3f087218a0a3ad2346c7e706620cbc2e886911329130e39f872080ff09444478893108601fc2ce868d09861732a3cc3dd1d6151de59389faa8eb2e344df44998a5a1262a2bd457149d51a64d8832d28d151ce1bb89c4a8e30554154546f8c6a2d5aa36cb27144139fe0cc816d1cfd51ae3c0878310ad51a656d8a1aa8cf295450f8c4f1375506697b9418a3ef47dc88e52ad82aa07cc1df50098f1a4ab48045455840a096a90bca45143227ac78089b4a1372bfc100825e933321142c9945528d2517c90b94670fe216ac4cc909aa8d351543ba8aa7150d5156a2a8a8ca8cf32544fc546586e627e2109c857183e211c10981031dd1518e0aa83bea8c329cc6298a7093331214552417582ea164c7028791091a213442b886d13320d8c56d810301a5517e688930e8e4b0b2c15944c58e4a0d842628998804300e401a8021128d084e42f8ac70206084a3abc7550eae273aa2ec1d11365516e3b98a38a8b3507c54a942195021d3c51d541fa842507c51e5457947a124c5414abd948a2af453854218e9250822ccc04d0b3151565538a96a8a70cb47eb545186f22882a27c7111fcb08ac03646918d223f9285acc3d2169513695f8d35159e0f2421f544b87922b3aa24d2530fe1511ea138a37288b1d3c53e5225a44a280a281c5030fb5510e3768c38a8830d845d78dbaa61f4c3c508543fa8362822a1ed289149950ee8a6870ea87329cc5228a33191a295209bc467026e118aa1bcd0508cd50d627d87daa5eb1dec97a4cb199622852a19ca85170e2a32a18d145153a27ea957c373255d5016a028a2090c30e8c4304533952e27e41e98a108a5b14cc29686baa85f2a4c3768a84a85b27e43a489f2a033013c284445388a6116480c4b85947e29845c28a849dbf214c3f44d4b8fce0eea3cfceb50fb51c86260810118623b7c6a587e30fce167c3cf872115b6108455d542b862a08a414c5429862e2f1aa0cd41913f9509e39b87431469104e232841308d150961128710a847425c3944d2b8ab634aaa10c7551469507e3a58a82a83b0c4c230828305a5506e6938a1ea83328548af8a2aa82f0c543ed4cfb83b233eaa0ac74f0ea2273aa09c4810e51502654b9409144d504651589e3150a28546f889fc83d318148b4418983d206240c685bea3a34c544d291d0a81f18149b9540d944e333c515540b8c022cb2a04c9c314ee316c50854078c0a3f2aa02c9bd1416313c52b54039f6613043f18c309b9f1d046e754018dd63eca9ffc7bb1fcd4ff626e9112a7f7)))) (q (q (ReplayFast.packedGroup 6 0x1a0c2f587ff074a285c11e8a2b11ee24ec4bd856f0d7a307c0e3809f08563f7a341c63b101e287204fc5eb0ffe0e9447b893b16920dac1b1836101ee03e411d8aef0bc23f3456382930abe1fa423687d1061e168426f809f0d5a2872266c23d0bd61ffc1b583a5018611640288c7107ba29ec4e381d1064a108c1a2844504120bdc14984c78476327222cc9fd13ce26b44f881d108464764220431fa6a233bc630834307ba0f4c4ff423d969220642669317169217ac3ff8825098e08f4028836b165a209c22c8ebb1a2e201c341845f08fa136c258806900d603bc64786af011a0c7c149823b10121c766778c9d06c210944ff445f8bc217740dd845e8d070a0c3418d5509611a0e034806b01de006411b44cd8bd6133425684a50d06345c388822b044201b40718ab08d0737044b044c7a62e2d2426384cd0956132c40c8d170a0312fc82744cd9d764a0c4b044c7a62e17ac59687ff098e2d241b58825104e11643418b0315de12d434288051a22202433d8501099a46ac061811b0b7e236431a91f70d7a1c7453b873514e1133646c91f7099a27cc5c489f891b328445058b89141913362808cef23ee13345108b89144d1ee60dd904e8d0703dc2f58b2d0ffe0dac5a48827101219ee6779376898f17ac263457d93e2147c50f4523a0ba289c61789f88a3f108c6174501937e26f45c489c289c3471403644cd87063aaa265c5eb0995131e22984c7099738fc57744c78bd6117c25fc08f0376126e5958f2088bf413c08885bf003619d4258445990462d22229c5c1215e02ec00d8aef240a178211ecf9f162633fc05d810f047a1abc6f38563051242da227c78715a9107e2fe8e62881f00741afc2011ce10bee25d84bf1571073631e81cc84ef1a44081884710c6107c12182fb04ee05e442b435b9fe2293a194ca4714ca18dc538430d987e29bc53d863714a10bae4f98a651d2229c2165c3251fd50a067e68efe84bf3d1c1948eb90f25094e1ee83428397186c3068605147629342498637218d04e650289e51b4226ba09bc55b0a45045e21f844105f6072a084d3dd27b502fe02683a3291e00fc18c8b3715fe020c0ec80bf00ce0b2c168822b283a11ac98981b90c0604f4079904902121c9c2809416821314243e78728817f013401f831907462cdc57f8255017e01b411b81091ace4cfa084c3a301b651ea05fc06b0b0e08dc25493df0a1100fe1d1804d017e0bac08b948f21822364036810906322cdc57f81370106076409e80dd007e133c99f41378b0e1ed43ed41098212180c09b88d9017e045c02683a3291e182409c80dd28f6004c8648d8909a642d4129829704be0fac15882810ee24362140c04d022e0e8ca47813901ba51ec00990c9026e1ee212fc3a3275204e2129c45506a904e609b82eb11b201b408b83a3009a430409c84a90936451a09cc137022e0e8c02690c1154a451c17588d900da01348308116826f0bac46c806d022e0e8c02690c10212094c140948b01ba0d7c267849b0a11045e096825305d604242fb86030c1218341d1804d02720c4c036948b01ba045c1af82810936142425a8aa5100e20144048def026d04e609683a317a62bfc10f83a3009a0a5c0968401021204e4a41825e8503100430485050a0230f41aa848301ba0d7a129c40105d604243018609100e31347c4853f0cf504b61d1812d01860a0418c825313510a0602683a3230a042430690aa84a70d5409680c304a60a0405f83a31b1201348c281090c1a116409a82f10fb242aa129c0bf074636241ad845515fd04b608485f70c06182430683a3009a04b425a918504a6297c52c8c5314ad094e1298a4f153229e43258c6284a7094c2278a4684a751840c0c68f1b7504b61758253025a0244084860d074601348c2818085d702fc1d180e703be3622129c3a3009a461404681090c1a060620781358746013484d8296825b04242fb86030c1218341d1804d025a0374009918528fe0c340098297134a0bac6a28135216a203c86b90a90ee22662096c04d0746094c096803f0302020c5d18fbc830302fc02683a3027a0c34a41835115fd00fe1d1804d285600fc036412d809a0e8c12981090bee180c304860d02724614a3f812d007e04d2096c6090bee1ac4301804d007e42d48a3849b030214fc284403f8746013418c85871352142424d803e821302fc1d1804d02862f64270886101ba0764096845304a6117c08484c70212114c05f886103b201341d1814301d62c9ca47801716dd131e80a850b0b2214f4a15806c821302fc430804d0746050c06e8bd909c203ac084812d08a60764129845f0082133c24084cb0382405426391850aca08a403685871bde1b0458c44cb83021a0c80a445f8bc6133493f4453825a02fc842845f025a01341d180bf0286037443084e108a6132c189806d0afa147c28785410301132e05f804d0746050c06e84e1052e2bfc100803f0452132c862806c88bf138402684d30a1a15f44a64453812202fc43081d9074601344908d8b08a6117c8388fd09243042405f804d0746050c06e80eb01862f644908b27026924861d1804d0632160414b8aff0a1a0804265803e826b2c6454d87ed026a293a096c04d1bce04b2484ca65106f1e14535412d817e21840ec804d0746050c06e8bd90d62094c95a804d017e21840ec8bd90259) (q (ReplayFast.packedGroup 6 0x13e25ddc80b24a12e3e424942f18712b0658580f1022a044c5cf87c513ae29145388a7b171e203c2e4865314120cb44dd8a1f06ee29c44c7894f287e3bd411d824315f628cc55e80450ea613d427c802f0a922b025c7cb0b01e229ec08a8a71061a172254fca45157a16aa2e4c175159506465ab8a0902eb1dec4068a74822703c408a8113101e2024186819102ea29544dd8a4526fa2af463641758322044c4078115101203c41868b0302ea295c52089b726fa2b64517417596160454089880f01e237bc40481910b9203c4186811516060cdc2118a9f125625ac47389b5137a271c6df8c6d02ea16b254fc0f1061a045458183a126fa014c2e785cd0d7a03dc25a81c1109204f40618beb177642b22e4ca2b1362288450c8a1b26fa285c24983f68323044c407880901e20c345858def0232064463f9254832303c4089880f160637bc5c7411381e20454585819102264df42e4880718860dac54f4b8f9832295254fca9f1bde1b5c5c78c1914092e3e6f78c19065a30e477b87af1b312a7e6f786d7135e26d44de89b713720cb472386ed28821ebc4e045c996160454078819102264df49128b8f0b9226bc4d88a9f138d2e3e585811501e20644089937d129b519c50445c9a7864bba0c8c6d70b922c0c4038191069729542c98a4483234664581861b22221f9c0c88a191482291c1e683750b3e2d5c1dc877b0f22194483382d7077506462c992ee822703c408a8b0b02260e8462192ef0322275c5198a4514e22af4504832d143e0dd44c7894f12161fa42d7943f20ce39cc15086ef0152090c423810510c5064634785cd096a212497b942f2459044e0788115161618440d4879f25de426408984b510921a3c8b0944323d5044e0c0922481e32c2c417914318ca1fe43fd85fd01e2006c1a5819102250fd634b8dba822720bc63280f1003a044c3d7894c822720bc3fc85fd16163194078801d1f9e2fcc4079143166a0454219834b09ae120400d8113129a1edc00b83f50292056c5c783c524292fce08a882f22862cd463287f90c0e17f4078801d1f9e12d435a8bf2929b1cac12d93e50fb10d2e078882f18ca00747e784d7096a450c59a801b02261fec1b587f90bfa181c35a811516160d2c1a78233267a1f643f087b70f5e1b2c36986db002e20844a6880f17e72c0c5f989c7186229825f9cb0317b2306c5f98c311379306e60d8a531b3a174260dc641211e124c863494d88661b5c0df8149129a50bc5c78c1b1845253636b894d171e308c60d927514c1308e5029111232a174260dc3cd28d1253650c8a5114060f345c740f1905e1fe43038b35129a03c46e4882f18ca2cd43fc86071f9e253626e908d129903c64178c6501e23f3a5ecca41042e238c5214b03960604c45204b8f9a7a44aa078c849105e1fec1b58b3522862c2c397823b040a03c440783f30daf10948de43f58d4a18cc36b81be87e737b48ca836681e3045441787f90bfa2c2c8a18c650ff600640c88b3506d6181c40883f301864d1407883f5082e2f645c74beb94ca29bc3bd8a6897b304c42d785ad174619041b38bd39b3a294a5ddc0650b5e2e8e51f849315092e3e10b836687e70d648c083f3171d06460c88359080e00345c7c589278106461a680f1032220825bcc423143904565d98114929b1ed43eb4115822a25348eb8728929b253408a4b038262353257fc9b714aa31fc50d44599456190450c4115964e116408a87f91f9e2c0c300860715fd2c0e84684dd1242096c6ae4aff964e04547e787f9175211646c2861092434f945f54521943207444da4115905e208c22c93bf164e414c5858115011e0234290815715fe41ac07b81b904b61cac39787af09ba0acc3878aab07ea13f491289210ffe0dac7398f031409148608a808d011e1164593905300da1c3c2548c22822b11649df8b2720a62c2c0c28521022a01b438784a9160645325b7c091063514863958d5d0f6e004a0c2c7290f6a444a08ad3bf01c201a44118459164e1c9c0c283a104b6045404882ed018205740af85210ee220420c2c0e1164e414c5858355030a03045b7937d02292dbe26e8b038122422a22cd3bf1772116458191130026269426a93e516dd0fd61fa83c296df1f6c3ec882f1d692c0e5938ab9811a096a22cd3bf16161cac39787b7212e043c2eb870f08b2121455c4aff82ae459a2ebc6a91ff5116638784d517722e7c593905316163ad49e088230bae11643ff45d7821e17ac3fb85d7095e01a40f681bf02c2104255cc10f173e10cc21a81bd036a202440785df018217c41868ab9148a298c56ac5951c052ae606185b31432290c4da899983a2028a4a6c70f0f6e2c9c23e8c1a92431fe441787ff074226ec52a81010736287c211836b15b60d9c3f388d9847630cc397479f8ff220bc0d487ff0736287c1d0836b14f629c426689bb14aa0404211872b04760d9a266c7af24e111663888bb9044e0d3c9df84592226004c26a87b727ca1e7a22cc10f1f0a177a18fc72b0fb64f9412d42c589962cac047904e81df17ac18f80c30b7e02ee31a9210813f17ac04f85bf0b821504258801b08fa37ac08881bb0bb9027e2f5809f0d0a3c8457780bb215e03bc23e80690961027e11e85eb0ffe0dac1d28b4901860c7c41d805108b2133451589b11442287c1928911068a0d0c6db8209058a) (ReplayFast.packedGroup 6 0x49405c816d235a212425a819116ae36ec50c41918b8e44442e6416d824a045405c8817078a0d54061880d18c635c20b2c115188602e409280f11616171c84c80d90b8e059492a8681136a0fdc2c9870315bd05962e389bb0696306205cc7ff188603c408a8b0b197e17ac05c8a1f14e226ec53d8a55084604041bb877b14ea1ebc39840b98ffe17ac621812501e22c2c05c8def22021a3c50d8b57101e281205cc7ff0bd632fc621812501e22c2c57f80b901b309ac4e340b9961603c409287ff0ff632fc2f5894100a202e408a833723ba1af435d881702ee14c406c8b5703a226bc4de877b101a4c6206cc8f704660ecc83140b98ffe17ac4a08cbf18860494078811516160cdc3f581650172287c538819114f502e66f785a502262bfc6f7859b063e36fc06c86250c4e1af435d852702da02e218fc59b183226c2111ca1f1376313c50441658ffe32fc621812501e20454585863102ca1ebc111801d063d09ae1358a2a863f25044a880c3101e1a0a111c9410bd625549df840f063e321c1a9416592aa17ac4a081650e561ca499f913709ba0d4c0478357101e23742db863282cb17ac00e87290e5611f426b8ab90d62255411185b7101e059431946318ffe17ac4a086312826156c8114631822a25047a08cbf188603c458587af101e1a0c06186310b851a0e90586830ef64542341c9c713c629ec5158c57147d15e652a8a610c76294a092c0f1022a00bc1cf8b2d188604942f5857921d60c34405877b25f915e6078802f073e310c59681250bd60c3440791fb065a2c2c36b93170bea01444e38a7b14560ddc0e88a2b1a4a35942224125805e0e7c6218b2d01e204540928605061a203c8fd857923324f1425a8b8e8af300bc1cf8c43165a049430280f1061a203c585811510164bda092cb0b022a03c4017839f188615e40928abd16661e7c3418a2a9667271c31d880f13712af6530863b101e294a135d1010d010496585811501e200bc1cf8c430af204948ed92250c964e1a092cc65073e310c08a8b0b28160144119826b137a271c31d8125137109ae13588c5940a1e7e347868084d7313c52b8a610c7641a452942339362286c4ff868f02023bcc6ed823b096a47e439641258ef6202c4e040d9938e29ec5378ce914c100be31a802f118a2c2c06c87ff06d60e840928233138e278c51581d104d6345c06180e50c9f3e7c5f18a3e84d707442118a61020211141358128846718d401780d9024a1ffc1d08b0b01e218ec119864f1bde294c4dc86811439193e31a802f01b208cc3ff83a1161603c4462811519ed13368ad8b33010e203c8a942338c6a00bc06c81250c761ffc1d08b0b118a04545fa8d171d7603940768ab11f3e2ff47a084b1177201ac29e93ed06361f6c3d78beb101e1ab463a41258ffe0e8458580f1118a04545388a7b0f3e2fd468b8ebb01ca2ac47cf8bfd096201ac29e831b099a1f6a06ccb0b01e218d401788c5022a18142f58601024a08cc18f80d90bd618142bc40d98c7617ac30280d91362273450d8a1d06f604044078e7313fd03663028dbf0c9e194430085eb0c0a169419b80b913a63cb4517804503a2480c09540b988461a3c58f8e290d0226ac49589b320ce0c0469d8857183e21ac423885301b20cc40818f1f01711a066c787be863f271c4f18a7b1456298451f81d106ee01140808128846700bc2f586010c0a2c2c0788635118a0454340801d1f9e08cc25a84d700d6163418f87af0af22af44e38a2b14c20ddc5d284230fce2b6a55ec6050bd615e43f5863b022618142f5880f18651a06738868104020b3469c8fce824b00bc30085eb022a2af43fb812506a20b444a886811a8b00747384125961603c431a802f118a18142f58abd0fee04541ab80c3024a35142bcc9bb14aa15e408088e314c5351631d85eb0c0a1fac0898cf7901e202c619d4050ef6482a089c9b9143a0ddc0894125938e28ac1bb8124957b00bc30080f116161fec1a68abd1865323e23e8fce957b2af4035933d178d30ce01786350b852af69e0853d178e4f9418d48c59616310c41188c5080e0d3400693c10a7a170a462c8231041044e67b8a53137228744ea8d9d008a0744094402f8c6a2c2c01781130ad22e7c4038c43104620241b58821078a06a431b89b9143a311450341a9943226d46228a02805f03c408a8a71148a275c4c7890b0f8a044c2b485c7173e201c0d488051376298c2fa8bf114ea18fc3218abd008a1d4c3bf805b118a00ba560c1130ad206a42fa8c4306d604544048807173e03c45858c33158229145318595153d30ce5108a19143a346c50b4ac1958226d44de89b91a3626ca560c1d118661b5c4cc894b120e29944c58a0713aa28c41968753092616ac6f690671dea232478582431e6115a60898b9f01e22c2c5608569061a2fcc078830d022a2c2c6478a21143228742ca8d45109248ea6a2c4d515b2285a647c0f1061a04545cf8c8f137a2d5c3bd89af101a2702647cb9f1b7e03c418681d1184630ce0518a429847108c60dc1d10d8b2d5481d86bd0d861c24222853119661a2c3498695183e252c36289d497e7271c515899914dd15a65608b0b01e204540898b9f101e202c97b89a71246259c4e389e3145629445428a15285e0ddc833832d0fd23a7477a8f0b0476090c57d8ab7147e2e8c2b480450ea6))) (q (q (ReplayFast.packedGroup 6 0x24660b28013002a005c55e89310082061446884c111760e447d8824706ea34a2466c015002e004c020818511a2059455e8931119a500c7a448cd82ca22ec1c8879f1e9e20bc2fe8803073e40cc7b144ef8c0a1fe20b2c015002e004c4968ac5119a124c2778823105e2f4448c8ec7115603ec4078165208a205a277cacb131a005c00a8013158a2334496849312aa23442ca85ab09de18dc4988b351e9d2b2e00a801700260104041872f01f52b16271870f002a005c009892d0082061407d898d11762b147b18b2715962f443208ed69597208c38784af0a7a01ac9e04ac5802a005c0098041030a03ec4c6892d11760cdc56286350c8224944118809104234c48924ac5802a005c009892d0082061407d8ad5131922ee0418017002a004c01d8b3911762c2c7b148bb866e005400b88bb1596203c4c68ae916662b149fd92fe958b236c00a8017002624b42ca833700761bfc2498dcb158a3d3c5c7c6370b552cce57488db002a005c0098acb125a3d2419b803b17862ccc466905f1cee0e9c2fc91209667005400b93fa95d322ec565880f131a005400b8013125a010401d88b127a63d3c3578e770c6e305449885f524fd2b2e4188e351cee004c00a8017157a24c47a480411fea3f3c4684ac98c02343245dc015002e004c45d8955084a3d241b7832515ae234255ec5eb1561255600a801700260104041872e9163181c7cc473386da410a327c7f10c9e2aa41c8464f8fda0dac00b8015002600ec041837d11962cdc14a801f0e6633322b4c39f01710b0616082db101e4d4459682c105b6203c9a880fb0ad2144e41d87f885b729ec1868bf285830b6c4aa85130ffe0b0432785be8a27278c51589c7084629ec8398a9685b72cb42898a7b116228ac21189fd0ff220ec3ff83ab05b630bc07b8ab98e1e2aac26545138a262a343ff83a90ff20b6c41d4513a2d22a1437589fd145629ec4e3935107664fa4126824f101e0c9421189a712ce248c53782330fd2147c57680b3035603f41ec83db10fa218c42b81530c72144c3144955951a2ae44aa8a8d15261bcc55593b895732a3483d8955901a4cb244ec5c10a82345a160ca7b116217ac3ff89c70c6a28ac16d82c1009e0eac5fa85c1022a15042588cff195e1a142b28dd085b7271c550839f14560b6c2f58b35058229ec2df935103a218d440782330d790b6e55089550bfa0362160c64f073e27f41928aa1145625f4130836b138e1f144d38967166a2ee453d8bd103a2065c211851f01ee2c4c5748445147e0b0416d830b18be22724aac7f9116220bc53d464f86d6271c06189e30c9e03944aa464f93c60dac4e380c3157203c45858a7b145622c40e8864e9573278c1b589c712ab0eac4188b490ff229843008101147e2546022812691bb12d46ed48b18d6a036606c8a608b3314f42a086e48217288c39b87431442166450b403d821a042c9f6803c90f7176c0dd911286074f9c88981bb0bc10bf61c08307042a108c1928c9d087e08fc3f483d907b61e1c1a286ef159107364f486b5136648244078e911461048e31b8b4318ca048c64b8a34838f03342d641238c6e165456c87c516862f8431b8cbb1366273c34586bd0d7607342b9856d127e25fc47d837b038e18dc2ca85ab0b5a12340638123041a09fc13d830305fa3c1a398c12515811c0e41386e78f0a29ba36fc4d5195e2dec2ac932e8c631ca4825872e8b932f2c5bd810d2141079680a808f1bce1b7c373818d03c9121e2b0850c85033cbc095425f9066181c6bd40078b2a09b42d582c902f614d460f884d00b621b445888d5090e001c069833904be0a043f44007800e02b467244878b2a16ac29a8493090e1e4c12f80d3015a02ac3f4876720fd097e2d5853515a6097c563454d800e02ac83f86fd0a9a14722dbcd170b8212b433f45278f3a1cfc7ad431f8bfa39ea0c8c12501e2045458581910b9229c20c8cb0b022a049405c8165101e0e84078880d0322204c5f5868b0ef609ac35e4191944226f44cc8a6482eb33a44de416582ca049408a8b0b0a4d059605c8b0b07420dac09280f1022a2b2c0b289b116ae26ba0b2c1650d1628745ab8a0682cb46b43d7872b04763a7406bc6bd03a227fa05cc12501e22c2c621816502ea449c05c82330d16287418f8a06817306444058b0b024a310c05c811502ea03c43ff8165224e2e7c2fa93830d2a1a4c2db8a85147e2e8c54980d7142a46c44b389a7194616ac31887e7156e1ac615283b881af0f1406b46838796512a318c87b138e28548d889671246186c06380cd02aa16ac3f38f0b054e0f022dbc115161604940ba8527901646b218fc12516ad064662180f102ca2c2c0928175224e1a3c0788c4302ca4404585812525da05d60b28c4301e20454407880d032205d453d42338d1629ba0c8c68b17d5059605c812501e22c2c0b28191148a28645208b9f18fe26d20c8c165188604940788b0b032208cc50f92e902eb03c408a817514e109ae98c8a2484672c2c08a80f1024a310c0b281910466295c976880f218e124c517937d15fd08ce585811501e204943ff8c4302ca06445cf85f504d616cc061823284d709ac2498a2118fe26f2135ca1718fe26ca119cc8706a9064653d8a2b14c22e7c63f89c682db203c5374165822a310c05c812502ca4df40b68a51174631b20b6cb0b022a) (ReplayFast.packedGroup 6 0x21a7f8c401007513ee27d90d29fa31c3c3fd83ab1de218c49fd84d722993f3e3ac90009f7b0e847d7c60b0ffd3e7e1d090809f3316f459286329f0b17f457e4f7d9aba50ec3974f63a2821fe27adc9c31e9f33cc52e4f49837a005a45ec0e9032616fa0fcc4db27ce3c8205ac6eb091a1254014859516fe2e243f48bb703f21bf431280b50a96211c45e87730a3908660fc87350dd618fc32187891f761c340fc832504313d0e3c28a649a3f1a2c68f8f358dce29aa798ca3b0d6e28fa785c6e714c93c1e65680509dff2a246538a369d8328ec68d8a809beb246c513895f14d626861928ec71bea147c704848d0206124c4d04e519436279c60a89b0839b0bac72881cc85d70bac4de4e519d8227e472889ee9d83124c72a80cf0b653a8e4f48c8d13d939de0c3806c9c7f17f46c485bf1e3a038e07180869c6703ec5248c1510124332717c325231137ae34a8f349bcf2914521943d1f21377e82d8c808317062c0f34d2986ea34a4654402b8b2a01942d5848f019a031c0154dd7906a4bca6e8c80b206a1dc237ac6f51d81372e849808d23a137269098a98855f005c12c82af0f760bd26d8c2591bae1caa6ccc4d91b1f17743538d8a855701ac155900b0785362e2f0887b0bb9362682390909b0b005c6bdc6a90bbe06b43704d659a9a3556388870f045e12b40364d4d81da19bc2df4d378f362702698d3e7222534963458a449a3f29c43458a649a2b10c400b44e189c21fb267bc72b1aba1f02676cc750fe231e496e4ce58bca177c26a8618999b06f468a4c75a2fa1fc262bc8271689310e3cd8a9481130c641484087810e0222270d41f2841022e1cb8ddd07fa1382044c08b0112005a61bc7af00d61f6c29c880d17c61dc2619c5890fad2ff63d78d5697e70fb4218846697c70ac47304bd18c162bf25e1ca4f0c8229b25b8c7b70f6a005a5b0c69714dd2ba65748b03193d2cce31f8c1e95d31bb47198c73100a3bda565ca0d1446313c4df4ac5936e274c5178a4120be295a55eca650e9a2752558ca850e9a278a54eca6b13f229dc54b863b181121c634b86b523ba166c6ad879b065a10941e088710c7218843b786f90df61de471848718ef221c24c6cb071445042e08587f092ab18240268f98925b006c85749259f5e3dda2e4c20104b5042e9298a9d20ee17240858a2b100a202440390bb144a27fc50e8a1b124a166c61c492798ce285a2e4ca190b92042c51545c9a4a62a744028809100e28944ff8a1d124a0cb47f5410b8fda494c54e907706d6042c5938a210e9e1d2450b8a270b92286c4968927065a0d744ff880f1263238c50e492d8fc61bb4512880b1092287425a8db0924f172450d8b271442391c9ce8a1c924b1bb4a36420f841e0014488834102f638ba48cc63b0fc630da472c035006e127246dc3a316c11b6634b8c8c89571d646408d3709e9122e4a084ab161a017428786d90915235e2f88e6291a328747be89d4919b397c52b41eb83d60652465c39b166122ee24989b2915727046498a688fab26fc52c8a4912f229ca361c57518d1193e026850e8bc717ac26a8cff0723379c2c84185945e30644d94083a8b628d2020c673104100ee4168820803f0c6441a8b70802f004c3278f42802b1d0c3f640138bc60e4421180150026005c041801f008200ec7a483750c6223443ce81658e82050e1238cec8077050c7b185e30106005c00a801300760e7c98a414382ca24c42f18391030a3d3c00b8015002600ec5e186c3104a2f443ea83250e661efc0618e770752182c0a147d5830a3d3c361882517a2178c1c88f231e911b0e0c28f4f0d864ecc73b46c38bc60e44211816519f224c22f1c5e3030a2d3c7a745e3802e005400993bf02ca24c400a8017002606147a785fd125a164c30388db11a203ec81e898c830b061446d86b50bc605944988083002a005c00980410076164c49686010b21178e0b289310d1e061446d86b502ca24c40418015002e004c020803b0b22183460c8e76830b059449880150026005c041801f12aa149c4684165830a05942f88f4f0bf239dc2fa88db002a005c0098abd125a020c00f895501f626342ca863717d20e441708bd10f0a380c97f418582ca17c47a780150026005c041801f0bea236c2ba85f91cee2af44968185072207444aa80fb131a133631b86c2830b05942fc85f50026005400b8abd074a0e6c9fd88d682cb005c00980151561020e00b80150026020c55e85e28107005400b8013008200ec0b288db11623d3c45d839112620614300850b010622ac0c487d5101613323eac017002a004c01d8bc30b7623943cf8e768107005c00a8013030a059446d803b0082180428584ab11623d3c28685651262020c6748f911cee249468f8809234106164988015002e004c020803b02ca236c4588f4f125a061430689791ced061600a8017002624b4020803b02ca236c4588f4f0a1a06142b280fb18d22632041c16511b6005400b8013008200ec04188cb0bc624c44668e770c1a362c49387d50a19178e0b288db002a005c0098041007622c45e1808315f617d407d86af0bc5233600a80170026232c49680410076059446d88b112f23d3a465c015002e004c020803b02ca236c4588f4f11760e443008abd0a1a24c42b2868f26f21acc73b4165802e00540098165119a39dc48c81e91195)) (q (ReplayFast.packedGroup 6 0x27045348e9113ed030640493a3262e235c11e802f01821ca48388b2719de1c4410488070dae446c9af901301e9030698b823d0e2208b446b8cef26be00bc11e88d7262e13543888209045a030426d872b00a2372c1b580f519de4c7c2668cab13f227a4403810e899b26b490789ae821f15d467781d1195613344f740f5a6fe280a060c4d5047a1364388822d04122efc043931711ae00bc12b8283212e0b843ff810f100e202436b8cef22363d5438784af00d24d7c07a90230182404c0a4915f13d5404e9048575202626e471789eea047281c50189af1f1b3a444f24f558be2287c2fa8a171432201c50e85950c6e16ac68d84850e1e2882773c82f0be203c47734af99456286457c8a1e9def145c8364ed1981627b26cec36f06c936067d989ec9a4b4cec53e46718ce223e2671c31119c533161238c9c980727bc5cbc3251ea92e3e6928a42932328c42ca8a2c919b29942ca8a46904727542ca89d089cb26d42ca89b888bf29646158a5a88a303fc4c843298bba178422f81bb209e170213bc809141506a64028d10805f11444118807101220143fd87f906d606a42f585fd0c0a00bc5a98c651bde044c36b88f519de19ec98d84e51b39044e36b8a0514aa26dc4f68f01143500be40388230ff206a42f585fd1bde181430087fb06d6201440484510fd60ca41cd88f5022609dc91b802f15fd09de2cd8ae50b36408c36b827719d226ba13bc59b065a3064473892b12d626cc4d8875306c6419c1508d3b1d7a09da089c11314c50ca640388230ff206a42f585fd1bde181422888cd065223d652b89bd19262992466c9ef13da324c4d6432988a2201441187f9035217ac30288070bfa37bc19487e31dee1bb48f4432988a2208c3fc81a90bd6181440385fd0ff60ca4404860106d6201467788cd198a422c47a48cd99de233451789d30ea6085447ac70d068a121406185c312c219d4a1448cd99de3e344dc89c109cb166c713432990461fe40d486050bfa18042f58451100a20244038def09ca0ca495e44e584de28142cd8a06865309bc84889e513fe33145028a09135e280484581d10e1a13942e641a990461fe43fd88051012201c22881a90c160e842fc9385257a2c0c13788f513c906a641187f9100a20244038451065223342f881a918ca1cc491a873109222e5c5c78a0a972f1cc42488b8f172e2e3c5628a08971f16546c0449193aa26e4503933914cd06a641187f9119a17c419487fb100a2024403845103522e3c3f38eab092229944ea89b91806290a248c36b0fce2c543f185951306250c5238a4b13a2280c51689b524b61d4c022877f0e1a09ec6138491047e06ac42b4b8f99de2e3c5238e2714952e3e1758ed1137a26ec4278b8e9da33b445388e9113e53b4682493a713e23b444f4504993ae3b444e742eb94ca27544f789b9274e290a0d4c7fb06d62d4c17581a9136a26e44dd884f158b16545c741a98dae2b1475581a90b2a298c50e8f01140d06a650c8a4514060f1c0d44eab93de16544f54ac585d62b144f28f1518712b165628a1f14322ba67488a1c958b33bc47a83c720921fa247aca0f0dda327a466c8cd100e2c0c41187fb06d6202422888f516a633bc36b907f1fea2b145748a41140a033c7554ae9960633c47c68a06958b201c4da89bd136e26e434b8ae891eb233419488230ff60dac402845121f223d44d689b5137a26ac4d986ed0ea64d0a47ac4510652233456288230ff60dac40488f519de3e32562cac513d923d64f28a031416272c47a8a00919b201c581832910461fe43088805101211440788c651a2230e45028a0b13962804a008a0c8653208c3fc88051012201c22885f507a22c0c6f7832918ca1cc446687d5213226bc19693a4a1332c0c60c92368653208c1e887f90bea2014404880708a237bc581936d16063bdc78a91e90dda291c4de83291829424e047808d0f85424678a86ed0016283a847ca1d083a281a845c9cb0ea62802842c9dd139e44244e950818182021a824cf1526961bb451289c11102292a7fad46913fd3c5678a89f285d70bac5234877a092299a369cd110fd111a643b8a6488a3208c3fc90810da61c44166870f090a208c403880510123fd43fd828b04620ba400e8451104218d42da8bf70bea11a458185ab2107280c88b8c38a1031b4c38882cd0e1e208c2fe867310423fd43fd828b08a208c49e0801d21a91b4e41187e1100e1c4410488091fea1fec3fc836b11262cd42fe860b0da62c0c41083c519de0d0483fc9ad13de33c44f64f5f85e23d7a174c89305d21c4283dcc7f13cd41c62fa84d5116e158c6c5506b8d062ada834c1e3106a11aa22bc7db08ae1f5a7d3c9dd1eb31dec4ec48bb83c620ac1cc840108d60c5c3398ff0909f22ec4da4573883a3d62024c37508320c1c63492b10ada15cca26884f156e012412182748a8f151c7d350618d1e27b2695c3a705c125b64b68d2b233618ca825c7ff0ff617c441d4f5781ce3d5a1c8c3910bb916462fa8caf09aa2dec2ac8590a0932b5c4ea504597d2280281ed45d142d408e4ea86871229405663f8a26a00312d45cf8a5d176643cc7fdcb270c6111a6388870f0ff20f4427e88930e5e11a41668e9504610ba617482cd06353fd65938b0b10461fe482988d511260ba418d48d5905219cc84f93c08f2b23543ca40e181c2) (ReplayFast.packedGroup 6 0x193c36683db14ee131c88c8a4d21fa27e49be8a3b14ba04644af891b0926072c63685af14d619344078a111e7a034c4348fcd1871193e1ed937313f1131ea0789f887b70f6c1d38cbf1a8a0f6c4138a970d9a20cc53b8a5d149a0fdc2638a810926381c51d44c79a8a209c4198a4d0d9a29dc54b86d514b90f6e19b86cd144e0f6c54084c7149a193c53586dd0c16398c8018a968dbb29745358a4d150229dc31b90308c9f3514407920107521ffc305937a898f289c3668605064a1ffc1b584c709732aac7be43db89721b34526864f152e289c0f489df0702085452e811912be246c19288e107b6201c5358e470a3e1bbc3788103158e39241a2464f83d20cdc8bf44b9944e0cdc6a284b9090a124c51d860d132e2a5c41d900314d6203c90083a90c9e013436e90bf0e65265e19b8d450d9a2974412937914ee43f4900800b101e29ac31b8df489731b3452e8593144e0cdc6a2899f12be246c2d585af02fa03246d28a97104a29dc702863714d6203c5089201064e4de40c08a3b09721fa44cb8f029b4b0cdc6a288130c8220ec535860b101e45a49004d458d9a3c145138d5d150235141b583a90742277c4fc8325042a318454b88091422289c6f889f89a8b1b347828d5d15023d2c4008a4d1476124c6d28a970ffa182c6a24da58d9a3c146ae8a811e9629344008a3b09262974401860b07ee29da470c21511c135763fc938f1de218145d48fd11d2a3df2366cb9f0d99351653b8ac51f2d1b3636683a717391b362fc87ff07521b32630c3dd06812bce26c8d8a8d9b277c4fc8a270d9a2a0410a88e124020f744048a96925b302439986351e5d1b364fc86cd24011f3e00e84d90c611b36388820910121b34470471d89aa35a2366c3dd152d15fe0de8ae6839b4c5c0e645339016442a0e6c57f066e293435a89c3039a0b8454b92431d2229ac4078533102d073652689c3066e1ad451393651f7e203c54b8a6b01ea32b40e6457f8d6a0cdc1d483a51386289c2bf84ff149a4d944078e9114d515fe8198a5c89ff08f40b1426b81d63f0a07fc71901f609ac30085eb01fe4cc2135c8070f2e442c27f87ff07520e7c1608719203a0dac3d2826b2496429c51241ed989617f40f640ff81761b3440391052296442c6888c4b0f4a1eac3d6899b122e15fc80e80ff138218144538a2524960c941b68af321a115fe3d287972216312ca0789c10f3e289427fc8311aad03fe260868f1b721e443c785d301fe4bc218ac5eb16590a5625e8b6482c717ac5a487ff074a20ea05dc80721223fd462581e90176180402885fd0bd6201c0b18d45052a1fdc86c84ff21b2014414983150afe0362317cb710e5915fe33187cb1ce21cbc23e85c3101e030c97a940489ff0a2c11bc23700d62f1a14ac7fb052a20ea0b1c0bb189607a411d87cb02c50a5e68084fe852b0a5c14a8d45062a08da0b1c5eb0bfa058c133832526c213fe4d88a1b09af040424e42678846279a0b1c361064a279c4d689ed0f3e27c205dc16318961fe43ff83a506d62cb40f4880703da20ec3da80bb04ce135c397892d1ce1135e11d880f0e3902ee0b187f9100e1ffc1d281ed10761f3c05d82890e4e143205dcc4b02c61fe440387ff074a07b441d87d103d20b041b58b2d0e5e203c05d85bd0b7e13fc061880f05260824677834518c107b63fc88072481058e62587ff074a201c3fc81e909ae3f9c2bf80170e561ca412a8287099e021c0b181ed0cb61a947cc41ed8ff2201c41d9435010e058c2de85c11b1a47540f6880f0c5e10cc0df457f89a61cb4144850d0afe160441d44d79896099c7f384d684cf2cb40f4809f0d42196c13344d798961fe43ff83a5100e2cb40f48d5d10761cac394828709ae023c26e892da29a24b226bc01709ae34e26aec31f269a196c7bf8f410c6649ac9f386a527f9312e07d8c4b1fce426c07d801727ce03ec78a8ff5101e426c00b9269221615a440386d718962ee46ae87290ab6426411d84b51b49426e78a83a91f5e3c5447e8ff5101e201c97b909a9b4b052431986351b4a4f2c0c092eea1331b5ca0c4c4b9fea3c5407d880f100e442c0d3856916e2312c47ec5f9021a23f2625d2f7189541c68388b7a9feb201c55090d89e2b442c550880f21323c548858807166a4bdc9a84f15a132203c4038cef213e3fd44f28f15266d3fd636b8cef21363fd484fca1914821efc4da4ff599de3fd42e293a09feb4a8c7fa509ba85e49da625d42f14a2285462589fca13303ec40390918ad24362682c46b08c606bc682508b84de41b65078a09142227fc4e58a010f363f3a824ca03135e28244bc8a04a0271364394440b831e0b441a8840a9eab1dd45344f138f8a32740eb930682871c644f389c91e26108c0a141cd8c6e1a2c0e64dcb904a436262cca19182626c2574ca751b96292a272ca4b160e292207ac23d01824e8c98b88d710123c1c07a810f99de4d7a07ad3172746030478387cb101203d411e802f01f61394741810e8f974ec495189e6821f043c4d88ae913cd043e087867b94d6270c266ce9113f1043e81184cd08323c0408789e889cb030478380f527464c5c46b8805005e08f436b911b01f632b41b585f519de19ec7aa80f70bbe178434284b5223a2c1c62c84e50b2a1f2c50e4f07a62e4cac1cf8f0681eb4c5c11e93a311ae03d27aaca751b97)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c6e3f2871b06c91f262c7808f0aae40923e0c32519891d764038a150d9f1dd49c646b9900a4d722a6c1ad209d06662fa8b2d009e2d0c65784d507221b3c734417b91e6165431b85ad102e05ec2d5853512ee0b2460f88790c4e02ac0a981990d7914763878a0a891b1ad4017848d141628542ca8a090c76380a246c02f142a1654504863b0b5601942d288f312ee1ae4702848d13fe1dec81d8791183e21e445c85950c4e18942a6815300f61472380c68b1412416434b8a048d73280c0c880fb140e10ec3208595066e23cc4bb88170f1e418c0bd85ac8d63300447c8711104208ac33946638d2a40ba003c00700c916a63f187e70b510f261838c2d0f910cee42f844e860703a438784ad094a21c403641698e22355411780ed0b7e19dc3318810823f0cb4423884310c63dcc35841078d722a5408f81071506516454d816914be0cb41818a6d1016201c89143038e02391a0b4c4d515f615ac11d8a79065a10941b08ef301ee2f2c2f289c50d0a34c40908b3f06b61af2083c11f149e1ae454a810713c21d043ac8a8b147a05a419d8805100e414c5488a6d27261654034816b065a10943f48eed0df60c0c1e48a5f09aa2ecc31843c9923e258c4d1869718e627148618a291f8e0dd469383c904863bdc4ce456b89aa17bc6c7433b823e2a6489f880b14da2f0c56a8a4e82d345cc35c4107823e293c35c810702d220144058a991786427a0b4cb2715162a4437986b913f644fc19388071fd629b2083c2610dfe047c52786b90766247c4b189a30e32041c39787290476095c196842506c23bcc59380f713f605a4548932f24da44fc77685450bca201c52f8b0314da1a5c723810502061bec4238ac710c6233c152875d07720cec6dd84e70b5d05a6402880b15322f0c8cf4107823e1ae41d98107100a202c54c8bc3164e467a083ca910e32098408f8a4f0d72247c4b18bbf02d2171c26c8711014e0824116832d084a27ec7768e2f227e201c53685951c261bec4218875111e0c0c0838ef30476094416a8cf686071a6c0a7856a82d312d452f83f52131047e54a8f9d147a516439f87591516278408f8a3d02d212d43e090910606297a4bacd8910e3509406f47c194be202c181cdb314d905a635c842514be0ecc48f8963152a1cbc575823b164e27ec7798cf91cb203dc08289c506062a44997913f02d2151440385ff14da29e487785751f1e21c436082a513110c0e402880b15321c445da919f0456037c8448de882d31ae41d9932f227e023c2ad88071c86037c2df90810cee05a208fca951f3a28f43ac89e10e7e2a2ca2c86b915e6047c3e083030bb91f0635c842509b613643e0872b1fce08ec12a80171bda3e0c2ef8b27036e27ec840837101be27123e0cb270f8240a404686b9065a27ec89f88072142177c357897501c637046c450a181ee4bac1b183711389047e35c8425152a28f42f385ed14f227142ba8b2713f60c9c89f8bdd06e20d8411d8e730d821cbc08f84b51d6e13c2579c75913c220144058a9915e6179c6f4909f991651da579c73f15161d644f08bbf101629b44028a9927fe2bcc2f085df09b2425c35481b714f242040438f5313f52bce57990a328452bce0478af31f053e765558f9ca137055c8404f9d9f3a2a4440290d69f3b3e7454a509994da4246403913e9f3b1dcc7ce46b9952a284c404880d224515562c785550d7140c653d8575152d045e1c681169da33b444fa44c386ee130a80ed1f714193d9e3c28f669e0b171c7824c8f8d1e174a270c7eb09c12b061c09478803b007464747318ad22b020b0c7451a1503962b48730810f0394043415d82ba021a0abc157010d03ce0b0808681b7036c04340df81be021a06ec0dd010d02f605e8086814f029c043401b803603ca0b3c01b02cd006600c8166822300640884b9b952e278c5158b9b147d40064da89b904da271a7fac9d50c82274222cc45914391a1e5378a7b0d0e29827e8d2c114a13cbe343857518d61b0431d8f2e9f3329ac5338a310a4e294a7cbca8d14de28fc81f8a609cab034c4e14df5936626ec6fa8e549eff2b5c5334f5b8c8230527a5ca9701a627e44e18a271f7e293279eca1d0b2a2862797ca7b145607444e34a9d953a289a782d1ed0b9e302c8f24ea18cde38fa74acdbf13620dec4e64e7d844e081a4a4ca511292280a370c6e10fee1b92724d0fb151115ce18385729beb26ec34589b89b4b43345244d4594c230644e341cb88d6072c23249979eb629aa470c5b31b2638ba36ecef11c0e20ea263ca011412149c502415f82be021a173c221239d073635a90fc83970b9c18e417f82ee05fc35e40d381a62a242638a3b0dba03ec53581cb0bf2182c52e890114ed072e4cb80d30dba03ec5358a4d098e28ec54481cb104e209482e8a770db22b1452e8493039a2a044fc8f0711c1072e0698a8910060dac1d483a1074e277c51382470395265e06986dd01f629ac5268a970c82165408c899f12be246c00385ac839b0c940e68e7d13bd2386404931c8dbb07a4a0784c701a62a249e89201101a43d2366c3a70c0a2cc2327c3250dd60dbc39d8ea0898f381c263425d84020972263d37913be034c5448247144e417472c937d13f10f6e1ba832524b1072e68089f881a70f6c4fc8fbd07b629dc0698a81098e29344fc937d0d9a2974800818081a7) (q (ReplayFast.packedGroup 6 0x272c0bd8a050b4a444424980d71412450c4d7821301e228444bb89370b5e05f4169432191722852169c045197230ec46485710419084e06385ae82f72794504817b140a17c446b8a150c82281c5b980f716a227fc36b8c2e82f705ec109860b05a627fc41989e5135e033c08089e506e228045a9895113950b4e109860b2759084e0bd85930b8e279406b88f312ee24dc7318a150caa194c5a789ff0dae33bc346836d18c208ec0f88e711dc611b45e2821282f705ec56e89fe82f7181c731817b1429086626a91c282f710ec4f286d719de0db472c8c610b8a08ec10489af1e46272c1d48aac81af130c50180fb140e086406b86410c6e28544828a0881af130c07d8a0705a6035c504817b135e26644ff40d785a627fc0bd89af01ae086450686070f3a0c8436b837702ca2cb44e5432185a60864303817b0ba10b4e10c8add02f6130c07d8a0905a60e6c81142d38986280c0bd89af1412086407d8cad140a37bc70e417b85a64dc40bd8a0885a708644ff888f1002272c5cb8a0c81af130c07d8a07140623cc4bb8937142200bc50a864101ae046400340d78986280c4d782d301f6281c0178a150c820864380832120f2035a190c4c3140626bc07d8a0704321c046398a0485a733ac10cc32113fe086424689e519de0db41698a11005e28548f184bb9d060d02169c4bb14120b4c500448d8976282450084c3140603ec503868b055a123450844bb9402130c07d8a071406283425d86d9140912ee19089ff098e49a44e583750c16283457e8a11097627946778f1289770c844ff84c724d2272c3058afd14220dd4506824714021d1c2618a0311e625dc49b8cbb104a28543ce8c9d0f1a1c8c198832f20761e2c60f84bb158d131e506832113fe280410c89af00a20ddc26385f115fa284439f85d12656272c0228c828ba326bc4f287f9104a1ae48f18a14898f28042618a03141a03ec5038595098d0c8650084c3140603ec5038595141a0c845a89371098f28148ca84c10ba10c861908a11098603ec5038a03141205ec4d78b0b1f190c862638a0902f60c82263c83326de0c865068a010642281426084c3140603ec5038595186226ba190ca010986280c10c82d3141220cc7ea85f116a639d44f289cb135e0e1c0678cef008a1c1c093820901ee17842ef8c490e290b4e2618a0301f6281c156c637192d081e15682d3040e0b9419044c3898608645068995142218742638aab13fe272c1ba8741048e2804a0789af008a3202263c61d141a130c4e5899514221d04123839b128228042638fd5140a1e749ab44c78c3a0e6c4a08995142228345048af30bd6131a579c61d07361ffa30ec21915562bcc5048a0d0986272c4ca8a1113ca2e5c4ff861d135e1d0450084c70aea17ac229848511912bce50684c3139627945cb89ff0c3a26bc1b782470bfa20cc5868a012806281455cc453099603dc24e461d82f6187450449958986272c4ca89e51a4e20c44ff83750dae28341238219281e0fcc5798ab89a4f283426189cb16922c345028a01281e500c4d74995941a130c4e582470d1a20c45a48a0510ea26bca018b0d140121d630288a68d1b27fc36b8e588987130c1cf89e50d1a281411e8a15074a478c1d489af0d7327fc36b8aec8d1b130c1cf8cef075226bc1d287bf13fd130e506894114021fec5a38a05098620c441789ff14121e7c82089af0b3621d450344c3968e28143fd894114022834479897714221a34504883324d227fc26189ae8d1b25042e38a11098e2832228c4cb0b8108666988a050d7208642288a090bfa20bc3469037034e200c4ff89af073e40cc4f2468d8d721144504882f043217f4698802f142a28344e58247132a1a3440189ff0dae3c8c1b589e507420fca4caca0d141634c450286eb1f662802346c82f10060dac12393d31fa6465424e89e488a334c450586b9043211445008e3913962834123873b140a23cc4bb82450d1a4f4c4ff8d2720ce0414081899517051a361238a0511e625dc4d7919506f61a341b24e398c02281481b81e913fe1e7c4d744519a6228143478a0d14161bac47989770e72130458d92d0816717342e98b8301661142698ca0b0d7200bc50a8219141a03bc4e5873b1a6103be2f5802f262e2cb455087cb166a03ba698ca0d048e08642f58a0b1a6203dc2f084b5170534c635c8a0d0432091c2f58d2710622ddc3fe8cef06d60d92693ca0d048e27fc36b837506cd2fe625a85e115e703dc1b346b99986285435c8a109537201497048cf8d1618dc2ca8735016a16aa10cca0d01f6281c4678a0b140626bc54d85950dd623cc4bb89371a4e08640178af3142a27fc320903b0f221e3c5fc8856843326bc501859514161bac4798977126e284439a879d245e1fa40188b7f1ade08642d685ab019a1e247dd4d27941a1654375936c95e73f541cd8a05121a1b645004aeb9826279254dca09141a1bac47989370d1618dc2ca8bf9006221f437e8e390cc6054a06bc0d71411233e07d8a03140e16545068a0b0dd6233c64f8b9f13c9233e5028a0d1416280c07d8a070db228042ca86eb193e20069be89e482f70e9c5848a111586280c07d8a070c6e0e9c3458ca714022004413817b1429131e35a84c69173201c503488f90ea281c9348a09141a4de498b8a011202281243ac3a9197e03ea438d40f01f5) (ReplayFast.packedGroup 6 0x35c14a824316a228244d78a1102f6280c388822d13ca3a443ae8a0681af0a245a88a090486284406b8295067e28042ba89af13964fdc02283c91766131c31843c982f61c441048295135e280c71789e4867f32b42c883a5009d0a2606b833f20e20a2414a8a1504860cfc1e4904b135e05ec50181391402380c0bd8a0313fe090c50880d70fce17144f2839f08da272a1e4c24319850cfe0bd8a032222090c1448a15142204e43c28e0314150a2614a8289140a465440388e3140d0a2619f82950486035c46b83c90bea13541c8804f05122bea1e4c29511ae28244ff8243142226bc09c9044867f0a544d789ff048628440bd81390ffe1fec4128a09209217d482242958486284409c829513ca2e7c1d0937d140a1ffc500860b203e282214ac295142a34ac19f80d720e20a5450a93171ffe0cdc121880521150cfe0bd8a03027228141e4860d14020cfc7e08a0a87931ffc1d487f9066e090c1e4833f82f6280c50289ff052a285409c80d711e624dc6ae8807104a281c6f789a114110a561218cc302f6280c14a9371074e28245ce86d514090a56192833713fe478c1b684ba8487090c686817b067e17d488881390c1a26bc501829513fe2c2c575433f82f60cfc30585f904860fce4188f62848700bc50a81390486035a19fc9af14020a544ff817b14062c2c4f280cf02f6280c09c85b31946121428e4295805e285409c80d70876090e0c8921082f70a544ff817b13ca090c01783f284870a544ff82431412107c21042439422090c19f829513fe26bc09c8aab20890cfe14a817b02724e4419f829513fe090c4d7823d140a107c3cf8a08867f05ec4e59159067e0a544ff842182f627941f9c13907e50cfe12189af052a27fc0178a11197228043008e63067d0a5612189af052a209c4038a070ae22d245048ce914090a56121817b142a130c508857108420e944a08b47052a2802210c4210ae22aac2aa45718bfa2d3a2aac4c3142a28045088a090aea090c4d789cb008a4fdc06b817b052a17ac0fc8d8b098f12d427b44c381ae1084121817b13ca20c456487fb16923df41b5919508df08ec24e442182f6285412180d7141632c450888310ff62d241b58cef232a0d9411d8e6122510f265058a11236620944029232848705ec4f281390792381c4ff83f30792381c4ff8b0d03d2272c0178825142228241838aab1416090c3a6856d0f421f321e4c605116a05ec4f2813913fe0f241f9cc0914290f2601783f303d220148364243884607a44e5802f142205ec4f2836f19de23cc4bb89371416327412183c887e727fc302817b13ca0fcc7318a1487e704e4604417ba81e0fcc20f817a87e7035c0bd80f1142a330c169c7111aaa08bc1138ea0849310840e2844482f705ec1cd89ff00ba035c1248a11005e064450a4249935e282409c80d70f8a1e7c50285e3208905ee0bd80d71282280405c8a11141215d409c8b470a9e28120bdc5fd0ffd04e609c817b140618d412488251066285436b89ff05a6279439980c31f6e30bc8ca8f2303d2272a169c13902f6280c2fe8d4d1aaa05ec50181390bfa2bf41698248867717f457e8198864317f47e98ebb1a9a3ddc29e8554849305ec5018139039317f43fc413982f6280c06b81c91422049412485eb027109260e48a11005e28540bd8a0301ae04944f286350ff216fc41880c30e6627fa09cc02f142a035c30286010492283c09c8e608493035c93081391ef9072650482490a6e0722124c6510c7a0c820e4c17b140607244ff833b142a209c58681c913fe05ec501833b142a209c71a89af1412201c503868b100a283c12489cb0f8a23cc4bb8a0127ee15d402288c909ee11bc3b9877909310cee504863b0d9e281a124c1c913fe05ec50183a5128207a41708a1514021f1427f8a05135e28244798977126e46543478d3b0ba6173c25e87e70b3e1e3442b8b65108e10ac1248368852b46545028a090d1e26bc4798977126e279467783711dd2174c3c68294827308ec09c41c98f8a28240bd8a030392280419d89af067e0fcc4e5433f941226bc3e280d704c2013c2f188c4867705ec501894106d610ec0f4937d1396279467786d7060e30b419d856d0f421f343a68aab14150cee0bd8a0303d2272c18388f312ee24dc21f83d9159e3ff455b41c9941205ec501857506760cfc0f486050392035c27187c527ee4c843d1879711e625dc49b8213156e282c56787ff0e561c4415b83a1040208c219fc17b140628243e289af067e0fce27f88c4867f23cc4bb89cb071a011418381d1025632e449e8cb3067e20541f4433b89c61f1450487a106764fdc990433b94121a4c2ba81e90d6626ba0bdc5a502f61ad431b88b923f5072634a81c884271d2c80887a3067505ee2d280d7141205ec109937d0c0e398c5968fd3142a3a5436b8641140e08645029111232a23641f942139412084c4198b4502f5084e50080d7141205ec0788a1113fe084c2f88b2d1396131c2618a0a898f035c0bd8a0901e2284426380d701e22a6c50844c7942a1dcc3208a0f1016281a109c0d7141205ec078821318ca20945938a150c8214cc5034213940227fc06b8a0902f603c450889cb27ee084c261cfbd135e12ae7418cb8891b12d4318446d871a01142558d931971084e4ff80d7141205ec078821305a720948c742139416))) (q (q (ReplayFast.packedGroup 6 0x2fac34586970c824a0483785c517da3f549338d091b5a05fc7d3905f274106fe4098dab025a441c0e981311a2210f494085c50bfa40dc7d3864f037d10f6409812d220e36ac418868f169241ba096c1d3087a1fb440981d30262419439b87f118ea04b48d3443da84e1fb20e9c131229d06fe3678d0882ff124c9e983a70b2a069c0298ea7018616c2098c8131b5605fc8838131037e48f441881d327424dc4277868c83a7204c0bf91071b5606fc91e8b0b1a120c9409880bb04ca3e9c21e8d711d6613120dfc81302fe441c09880bb1f4e074c0df443d9b56204c0bf91071f0a2c2c418826f16921ae406b4421901e035a098c81317d6108491e81312742204c0bf91071b5620c421e8f8516924a04674906e887b204c0bf91071b562c2c6848371064a35c426280cf0c821654655870b0b6104c6409817f220e36ac5f58421247a2c2c684832510624dc42778e751ae20c3426281311fad1086409817f220e108c0e98d0907ba3c8c1368aed1f4e35c40f493a083a7204c6d5817f0322441a0dfcf231a1105fe0bf819b955248f20bfc8131b56221404787f102fe09941bf9267017e4e820bfc8131b5605fc4428c670fe21fb48d3843d06d609941bf906f03a6126439384e882ff36ac0bf9281106a194c3eb417f8d6a22146d58813111e2fac0bf86350c9635c40cd906f0d5a404c67f92670c3a1084458863282ff204c4478beb0d6a1fc4442808f102636ac132837f06324e843ed81d9017e154c2c692670a7e05fc8fa912d20de1ab480981bf116332248e4488f902636ac3f8826506321f6c2b28f90910b36ac2aa819b20de2214933861d1b562dc439484db12fa005a30ec8130c3922166d58555033641bc5b88b7a8337204c64a819b0fe23424933826506fe00fc9d0486f8f1e1e0453f443d8eb627646d587f11552469c91e819b06324b0c41a843c9003509ca2247018fb2357c3e146b9a0de204c080880f11c62faa262c6b927420e9c26246b98b8a35c46d58b0b0d7243ac6098d088d7336ac34688cc8b8b1714409800727421ae46b880fb17d61c04684875d819e0192380c6b901f6233400393a114fa36ac7ea839b20de243466b92668d9f3f541cd906f121a3ecc93346b9800e36ac2fe9037009e3e9c9d08a7d10622d24837940324ce162c4588e930ac21f5a359c7e9065e00aa262cdab000e32fc05c8d090ffe182c8758c0916122882003c7eb0232264c48789531b561f1440984c5034e0ea465f8d7101f643ac0038bea898b3e9c409910714fa131412383a707423424510923f1cb11aae3208006898b29f440991071a223e9c6d59105098a4f4c5ef8ca8898b441453e8fa71026091c8838cbf1ae203ec5f586411a2209944c9890f12a629fc510923f102e0f845ce946b098a41ba346c0fb01ca203c625865584de035a329c8131b561714883858b24ce20d46ab861d84ca31dc7d34555906a2dc446f85548b8b17146d5883526e215c49d0861d07a2499a30ecd711b5603c4684906f1026138c6d6861d0486203c7ad8bea8c3b488c7d345c59b5620d440985d10c3a136c2aa86530bb217143fc91068b8b36ac41a861d09b615542e88653021a1712329c8130bbe175c2f985c5220d18764098dab0ba239a488385dd0be617122e8c8350d4e1aa42aa45c5971a4e822aacb710d56005a28dc32f1d7113a610f8088898714fc2c644999b564e8401e84d91326243c4a987c510260dac98b910706f2469c51080dd03b242040a091c90bda17cc5f5830d000e35c201ec4d909b600f20e9d3a11b56074c0868b7120261cb412a92ea83a74e84409849903a6441a24cc5f90bc1074e9d0836b1b560de48d38a210632074c41a9069087b4c9c3f041d396ea36ac18c93a1179e43ac9408d711326243c4a98dab0f8a204c0038beb0d762cfc2b2819d96e21f6a0cdc7f106f24a04633890f02fe194426191dd14fe51ac42887831a76192c24c84e310261fb4a138a7d12a618ec29b87f104ca09846d58a21063231d408c804703a6065c5b887db0aca1b04278819d033612d42e7872d0fce0a8e11d836883a71e0c426888500b622fc60f8d3b1fc2074c3608c5f09d215542e687e310a60a8c28d417f8fe2130c94087ed18ce205c8ee856f0d761af4274890f059210f40bf85d3109a04847ae45558a3a29fc3c892f08a3b1e0c3bd92c48987171c347927284cb09947d384c306fa441a263c6091ec1130e2aa8265098e130c1b590d927a620c405c8e7524ce503c6b880fb17d619048a180b901f62c0c2d584930a3915561328fa706de342228ece2525f509964f1826506de27f2132c9e3098e130c1b590d906fa441c9e9940f106202e45ef8a5119762a3451f8b8504ca21ba263c4c713c60dd451544c79f4e131c1ba8a20898f3e9c3bd83751449130e26189e306f6271a261cfa706f64e820d9c83507fa119423181e1062e01b20b3c167036600620b3d1fd0366059a25dc5410961108618c8d570fb620d42a9429583c620d446d42899e7219ca0bdc8351ed904e679c904681af0a2406b84211689035e0bd8a03052a26bc06b8a05027230544f24421852a035c8ca8a05051205ec50188331e0628221e4c5f516861354419839116d2013a06bc0d714160a2414a89af048605ec50183c913ca4e9c4e583a505c2463a1e4c2431422315c8d940d78512) (ReplayFast.packedGroup 6 0x10040e5835284a73bdc315862502a61a646fc411b81ae0c9c19b8a271caa0dac1298523023630922fbc357045e2d6c1aa45db81aa001491c45d781f6288ca07940b1d2a27341238e9d0841136e4d88ddb0982285a266ca1b0d1e287c40789ff099a28642c984db0ffe182c4d88c310acf04042a8c4b520423bca26dc36b07423fbc4d844cd8d1e287c40789ff0bfa503c59689b11d2a3fba258c4cd080f258420384b0899b1c3c26680ed095a414c03644cd8b7e170c256800d06aa20843fb810b145112c64b0822f06b2258411785bb0e290d3631d9292855f1a2431c85670d750aae5e585f709aa2dec08685dd0ac64292133c26f084108964f392b9044a26b44f3810111c627bc4078aaf01ad08964f689c904ce27dc15584b5044a396c4fa422584ce0aac4fb89ad13ce272411284d513f227a43b9846d13e5099e1d589ad04ce279c4e482af044a27e483989f1058b17c43ff42af93ce4ae413389c913ea091c1b0880d19dd0aae1d589c913ee0aac4fa8cad27690aae4fb822513f21dcc74c89f2844b0eac4d689e72572099c0178ee70ffe27f44f885eb03a227ac137864b01ae203c362420794d6133472a419b9eaa29aa0a1c12f0be2050c5a4819b0d9219ac3378aef1e42154479585c08337050c5a48825025e3aec7db820708fa12c40348d0323aa132c2eb909703364ffc86c419b82862d24412819a840f04bc7db85f11cd21784354904e83371ecc0f64143969217c409781431cd2178435486c9209e3eda0a1c8250be23f4c0978b2d0286066c31a8207101a372a103c0d7230e2d5ca06419b9d760b147db41438be21ffc6cc84db02863aec7db84b1069e021c29e8db11b09050e2f88d99165a1ffc4128d4d1fa604bc32d86c90cd6411c57784b102ce17041a6834f010e414421a82ab040e2042097cb9f025d04ce94b91ab0eea289454393ab13b904be09788d7262e1ecc0cd80d2825f034c2f891690ff2050c6cc812f02661b2482385df284a4baa099c5f11b32345c0748974825f17c43ff80d322d2050c6cc8d8f09b6126409787f911ae2d4402993fb0e2224e411283230b1e35ec57382af102204cc36885db027e3084687818f078504ce2f885df02661b82097c5f10d422dcc099812f0dc239ec2c7cbf70e1d050e2f887ff06d6235c5a892e7028620342c745c5a7d6486a2c7d2651f5a1dd44ee8a87172e28920a1c0d703ae050c4fa453f8c8e215a277c80921b113a617991a2898b27a46c089c889332ffc2c7448786de0dec4d6428d87b60244046828c87b73a5c7be433984761caa015c64100550a36a1d9112848726e40678a4283db48040cdc0d726aa45aa0bfc1d713cd04c64178e4a800f204c0cd9107026207b49d0800702fe499c096923d048634241ed93791f4d090e409819b220e07b49d0817f26fa499a0f6c8130336441c6d581ed1ae20a344179281025a48f40e883390d162fac4078c5b04850ce60bf92671026066c88386010ffe0dac940812d247a1af440a923f08810a36409819b220e36ac0bf9267023204b491e813116920794837879f250107b608c817f24ce36ac409819b220e04c40f685f5067220bc2c58bc110061f843eb828d090e1f0a19cc8130336441c096923d0262169407d8beb0c82266494041ed9026066c8838dab20de0ce441781ec867341bc09688130336441c098811902fe499c6d581e503db25e494041e58b16181c3f08803051a07920e9c39d04d5066e096819a82ff04b491e881301fe441c271813110022ef207fc4e3025a48f440980ff20de05fc5f581ed03a634241ee83390b2a35c424c88168673342419281310da5074e07f906f03a617ac19c41d3965a138c07f906f102605fc5f581ed06721264096923d2576074a24cc1310c6a18ec68b8ebb25020b1426587b91cd1074e0e98fa7048e04b491e81ed27420ddc437849914fe1e44332923f0f5a1eac97880fd06cd126609884e317be44ba19cc81302fe2fac6b8864116fa16540f693a115b2264c0988d1112a629fc3c186b283db204c0bf8beb01fe41bc0988dab000e17e40f68d091756503c4178d711da64a020f6c131000e04b491e81ed0e1601820f6c1d30262001c39c80ff20de34443868215262e3e9a0bfc13101f603fc83784e302fe07b404f417f825a204c91f81d301fe41bc09880fb0bd634447d38265048e2fe47d8409f862a4c5c04f40ff825a48f40e981311a22204c260817f17d63ec47d381ed25021e7c07f93a11732001a0bfc1d3098204c4688817f1f623e9a0bfc17f2502166c0e984c11b56069c61893a082ff24040e9412d83a612649338813025a441c19c84c50bd641bc3028051274205fc6848dab280636847d3823b1671131624c817f1a12204c0969107067236ac41881d3026240dc7d38265048e13148378e7515711316409812d220e0ce46d58831206e3e9c24c926703a6500c71a93a08933204c096910706722b246d5417f8672204c09691071b560e6c0bf92670c023fda0bfcdab102604b4883833902fe21d49d0417f83a636ac409812d220e0ce421e906f098205fc6ed443d8bd6344a19cc813025a441c19c839b1ae204c407d8beb0b2a19046888ade86733424409812d220e04c407d8beb1ae234442ca8641102e1fa419c8064837f097c6d6417f9b56204c096910702621a140df8d7101f6)) (q (ReplayFast.packedGroup 6 0x290216ac17f009203ec40680d71d2a461c36b839105aa4c721c8c9cd1d12288a16ac3cd1f8e3fd45ab417fa6fa01241298d7706d6034c40680d722d605fc8c682d480932024024432398da121435d8c9b1b750bd66368b5d1bf634b45698e211c110ad657f86bd0d7617342b284b50a1212142d585208093012406b825d920a09ba024c8070e22359c4049053100a089c15a939308124df407091a906aa0c8c1b58905086608240b580d709c609744cb8b031bde374c58f8d7324aa0084024863714a630644dc425d809e17d41c8859109a2097433e82f5002e1c867c1909a809337bc71486bd15fe074448a8049137117de07585f68363030c0d8813e8e1703848d446d383a20e3409446d1873620ea35cc5eb1a1919ee40680068a5b162429645d5901a035a296c66b1eed112e419826e85ab10740eb8eb11391094e16a82530a5a381c069937926fa1dd4225452d8c1a29bc407937d09ef45a48b5444b944a27dc79189dc85ab034c555889e84a7094c35a86dc84a7034c225877526fa112c2ca860d14f6248c4b389a713fa4dc41928a2b27d60db41b0823b1dda1fa45838bc511da30bc37d92b30e3a33dc530916905aa3b8c08181d7158e2ccc129444b94ea2a4c9b88641144a205c1ee937d13ed0cee4198b5283cf209c1cd840108c611ac0d7844b03cd0ce640480d6860b3d5453742ef945e26dc5a08a1a8493092472a8011152e201c35c8f4f0492004454b88d71d96201c35c82ef264618dc3458e5501a6405462b867a85df09240088a97100e1ae48d588d71d961a2c54787a70f523954069899f1236257c5a48b4709fe209c1b5804f07563be42f1880927c2035c75e832d12ba3bd4835401180224c8c1248e5505de3c440678305101e019435c43059caa049406b42ef80224c8c12491ab0f2e36ac395823b05de3be4182880f20561ae2182ce5506ee41749f942ef8f2e46ac6d5872b0492004406993cd07363b2c5d98b2704b602349f282ef031611841e2917881972a3c376930e8023004477c85710196092472a8a5d21fa46ac3cb8d831bb5032e0088ef90ae23b2c1248a8f1caa267c48d895f168e0dac1cd8f11064a3bd442a40119026092406991ab0876004478880cb0ff220ec1828a5d06760b4c0a14305849210ec065905d23561ffc1b58e550f2e040418286b90b361a5c1b38baf0ba90c1640780cb0ffe0dac08dce7301ad032e1248e550bd617f452e879f1d95004621d881304920cdc00885fd153a20ec407811b0ff500461248e5507060f7421d8a8f0f52267c48d91ab0e320c14130905d0e663964065801104a22244a354305887609243ff833701a60eaa124c33904920c149918cbf0c0a1fe41d386d110750c163cd852d14b60c143ff879b06722a4c27b852d14b6092418286d313ba0e9c77c924b15811b4e9b98f108da309249b88ef90f3646ac3cb8fbd0e563c4411d924b1cb114b63cd84f713ba092419c8a93173e17e47888f23116a3be227bc24907522e74124879b14b645a4182c5a504921e6c19c860d0c164f8476592fd203d09263cd8339152614b412489dd164e1b4a124c79b09ee29d429693cd1df21e8c3d08339152634dc925838d060e09247c583050da114b629693230f3613dc53a8d3706722a4c788870b0c8229a440780d725923c2477c883316a647fa385c79b06722a4c942879b09ee29d441987f90f3613dc53a8d371e2214b499185f1182a296a369c7851df514b63cd84f714ea17f43ff85711df234dc3cd8339152646ac3cb8dab15561cac38893e10506082465c89dc89ef1e6c19c8a9309ee3c4469b86b50f421e8c29692fd0cc6205c1f283e30da31e2c978452d9a6e0ce429690d90f3627748d587970e522aac25a93e11c461d646e6452d9a6e14b477c86b50f360ce4549899b122e256c3d087a3074a13fc4a08a5b27c21a3c3c68b6489ef34dc3cd833915261b4471184f713ba3e445348b2722151b462968ef907361ffc35a879b067217d43008a5b25fa1f1c2a744f79a6e4f843ac80450f36388c9f091ab0f2e360c27b452d8f3610ec29689dd249641ca296c3390d6a10ec41d879b152631947888fbf26462d243cf8a5a86731e6c3688ef90a5a107c76583391a6e492c3cf8a5b20e613fc4ee4339a35614b43688ef90f2e32fc1b583a11e220c9419c8c9c8a5b201c35c87a10f461e6c99186d31ffe3b2c3858a5b0c6e1a2c2ca899b12b62b14471852d1a5a041443986248e174c8c40386b923561b4c7ff8ecb0c6e1a2c3cb8b7b194e4f82369c8070d724c8c3688ef90f361b4c4128ecb26321a2c31b86bc8da734dc40386b9264616543cd86d314b61a5c8f546d38ff21b4477c88070d7217c45a18ecb27c218dc5f446d1900e1ae43cd82e118ae0e9c7888d370da24c8c3698a5b16a23a4476546d38b2a1a5c8f446d1904e0b841d388070d72107c5a48def1cce296a367ccf114b91ae6535879b14d11ace31b8ec08d1b1dcc96c46899caa29ac53b8ce914b9194e0418a3a831318140c480df027d193e2fe8fd28c3b287431d8a2a84d70e84302872104d5148e9a98a8c824b0f4c67e407d902617ac2f8807d248639ac2f885eb0c3901f62f585f10bf2148c61f807d024a099a291cc3f101e035c21285230c9e2a84087864b242d193e40992431cd618764058c3e8a472c9c4058f148397) (ReplayFast.packedGroup 6 0xf4c193834315ee0cdc4ac8ecf24b50e0e41987fa863709b452342e590664dc41e9832704862e841a142d790260a1e1868c8a841f0c9c20e8c09254e2dac14d83830cae1bfc003867d050e083c52480fb0dd61614521420f8cae1bfc003880b18121074953829b0706195c37f8007050e2dac21d820f0dfe0c9c19b83b311a2164490f420f87060ecc0778f851812204c6f785790cae302420e8b6b02e614dc95383271ef614a41e9820f06d62c5457b8ea511ca307c0f98ede841f107495383830cae1bfc003867d07a61dec6048b6b02e614dc1938f7b087614a41d98cbf06da088c58f86811e3e083c7a982d6850f10ec40983b30f5e39844248771101612046e8855b00d630dc29c82e50fae0c6c4178287061a03bc4a084dc8cfb10ec1e983270b4a3c64440826d10160f4c40988d114c6069c800465787061f14604841d16d605cc29b83271ef614a41b68b1515ee216c10488d30f261d842e6c711000d13f6604841d16d605cc29b832700161fa435a861f0cad0e0e604841d16d605cc29b92a7064e3dec29483d309fa0094055885b10ae307c445889b10d621e42e6870b0f0a19f4637838301aa3e842d3815500f225c43f4467d83e619f410d470b949a220472a467d883a0cdc1d9826118fa48022e6cc090a6e10745b58173064e3dec29483d3254e13f4012885710d6216c4458c1f0156030c31a85a51a2e03541c18af703e601dc10d82690f0a257c76f8a5c89fb0d0c1a383810706009c0f98e5510b61e1427e45298a5225ec04d809907a6107422145298a52260c64a89a30cfa17343858af68e4f40dc1d283190c0a18048cb470b84122a844b782150dbf1c444c9467d933e14a44c18c9513461e144c98e7906de0dc44b781e912d517364188e3506e225aa2c8c6eb0b0b187c3f4454b8f0a267a294cc8b0c96263c294854b134515de1b789588a970264092896b26e230944bd452987a60c9c29485a71e6514a6294832707a619043f4854b01920d1c10487051db2264a2a5c3270fd201c403780550a9621f444b815512e246e22a5c3270fd2015c1e9888904d20dcc63742698e0a09a2294c64100e201bc02a83d3064e0e242128343254e2dac06485a702aa1fa443f889912e1125e1c383d3064e2bdc1048e37065625646138f251286254c63d8b29127d11e6188883503c61f7a23ac4750c4a36ec29484790a96125c45684c8812b121404a4547880e310227ec88b043511c6426885710fe211c2388fa489e727544f78077140d052e168818f00d9032e1038063019620ec0a5830d09e617d465d82c1281a354458c92f91d2a308a279c14b019637bc186820700c650346a88b1921521e7c97c84218c1a0c8a0a5c207019620ec031880f26fa2d0c21094088197018c0a5937d033213cc5408997101e202c06544f38296018c9be8199040e0fec2108d41099b1e14234c469137a31cc52b442187f63a5440780d70dae13343c283cd27dd0fee51589c714c204044718a6f189e10820a5c6b5040e018c27180fb281a35441fd84fd09e6151c4918967134e278c5428a6f151a2ac4a198307048a1f343c387890a9215dc46088c310be2b3c321814b0df9151e81d878b0f0a264c5328a7d13b2243c89a88cd0c821d043c687cd0a8e1892279c4f30a4513f66a8940d01f629ac54b864116ae035c27e880d049113f654489df0cca2a021fdc0631aa2081ca0680fb07f6257c48d899f13be2a045358a9715121e4434d86990c821e3c122885f2576307a1fdc06307f619640318207281a1e743c289d90e820dd41238c9d0fca4ada1fdc0632461081e5718206863b1bac56f42539a3e2c620f3c1e70802072c1a9818b011a0c72103c39b0ffe1834656820700c6315c6be8253251a43b2129c80b061a2c0c6be8253018646a41e288171a89094e1868b030b5a353a103c06318ae4362031c049056a16141298063073632b41038ae31bde2c0c1fd8d7d0eea47aa1fdca51138e29bc530869718e5081e03182b507362ecc024858501f61ffc31884fd27e9018e15a83fb00921614129804f056a164436f806315ba081a2c8c0490b0a17345288a6f151a16542c845cd80920ad42e688330b0a094c103cd5315d21dd41038a768b9b01242c28253009e2d0c0318fad03ae035c581832523ce173452c8b0714b517361928e330202238c5838a688b2327f49248a9287f7203c1fd80d68b0b0ad42c28bb30e221c3c11784a9093e0ff4385806c8b0b0ad42ea83fb84de112c1e842d581ae33bc915406394de298498591cb1b660c3424284b500c50ad616a817f044a075c06b880f101a012416a817f0756013c6b182b485ab05fc02780491d2a0b541fd80fb101e1b7c06b86d70a4213349fc83cd0eea10fc18389dc899b03ec26692548a43270c5138c4f14b90fee16a804902fe013c1fd86df0b0a1484932813314d51616932813314991486815926487f701240bf83fb14de143e530843399e6271a1fdc17f132e0b542198f550d2e0fea219c2d502fe265c3ba924d14950ad641d830d05b62d0c5818def056a44546be42d5809205fc02782d50866164440585d501b23d9418684d19606380a219cbb3101a035c0bf804f0c0e10cc16a8d630c62133c2698b5f204e0d64268822f00da055c00b87bb05da3742268ce95210203dc73944338b0a12a428744099b86)))) (q (q (ReplayFast.packedGroup 6 0x36e4057802707a6205c29b82c70a52213443f8d3d034212020bdc0af037e0e0c0bd8209042a109a0bdc1bf070627141b88383037e27141e98327065636dc0bd80af0a5234f421292a703e60aec4f0831912c620d41048d57003e014414989a5032e0e2c3c784278e222a0a1c5c027109a215c172887f108e1fa42d0815487071ad41e9881704d20dcc1a3cdb506370c9c29480af004e0f4c40b853705ca1fa4163885b11361ad41a185a71e7e0b7c30f80031286125c1544269815e0b1c1e988170a6e009c08e8529064e4c04212838916d60d0c6da8ead0636169c13442df815e0b1c1e988170a6e009c294857f0a7d05ee2c1808f106a02bc10481bf07a60ecc0bd88170c6a357c3eb83170f62158c2ae8561000e375c1a3871700da128c254861505be18cc62e91fd0bc90b7e1e98813182240020bdc583106a06fc1e98327138a05ec5278e3705bd05ee0df817b015d0b7e7b689e082f7160c41a820902f6278410a8a8305be0d1e2c188351abe1c5c18b84ad208e375c036417b8b0605ea16fc5630fad0af609e81410c12014a134c61f1e7d02be294811d07a6205c29b8327068e009413486ff02fa0af475680af05bd0c6e19382df8fd210943b492a6857b0c9c2c840af864e0f4c1a3881702fa31bc29485a7015e0b7c15e8f7b077e068c30f815510fa21ac1c142df815e169c0be8537004a2134436838284d30c9c1e98347102e05f40128c6f04d2169c057838307a6205c29b8529064e21a44368879109a0af47bd83bf0852187c0aa4269864e0f4c1a3881702fa14dc0128c6f037e14a43f48269071603144b18fc9150509a619380070ec20f4c1a38c6f037e0cdc13491a7150509a61e9881702fa14dc0128529064e1e447a3884d10b621fc436889b0bb60aa4320831a823b06fc29483d3064e205c3ba878d0a6e109c2d284590c36191c1348c6f068e0094061884d10b621b444d85db071604746f4879b11c6297a134c45907a61f143ba878d102e14dc2948647004e216c44d82df0c3e222c19387e900ee09a222cc4270b4a0f4c40b85370f1a14a419b84590f72009c3d18261071209bc6da87bb8d6a3cfa3d1c4590f721e141e988170f1a1dd43e14459837e1e141e98817084e169429b878d0eea14a4193891f15061c441048c6f068e05f4426885b10da226c22c44278a5206fc3e3891f0f8a293c804886710f240e43d183d3102e0c9c03b87bb084e0d1a3e3c7a30f8a1e143c683d30eea205c3dc80770f871eec0b991b905be07cc7f988968f77009c3c283d3102e14dc3c687750a520c9c426885b05ca21fc445889b0fd2086c16f80b703e647c218dd03907a6205c19385a701921fa40aa81a306351ee61e988170a6e1e343ba8529064e31bc1a3838b004a05f4426885b10fe21b444d85db084f169c06487e90636109c214897128c50c6e9538b6b063625c23d1c3d3037e1f1440b85370f1a1dd429483270c3609b43238bc311fe250c426885b10ae21b444d80770afe31bc1a3838b0bb515fe1e988170c8e14dc29483270afe1e8a239c473254d0b7e1e98327077646e416f84728f470b943f4479b8c6a3edc5e145798a520f4c40b86470af251aa24bc5a50f060f4c3bd88170c6a14dc35a8529064e2c5457b83431b6a3cfc061946b1d8616fc44485ff0af2000c4958497043515e629b852907a60c9c2bc857f0fd115e637d87830af11c9e523864114c919f63758a568caf17cc614413b8fae1f6439587290b06162c9f2813b04b518760df8a6d13aa4c0453245799d861da42bc457f8c3e06ac0f991b88af338c41df42e5858e4274134420fa7ce15fa0dfc2e5041e20cc0df85790bfa3e4a107c579037e0b942fe820f144e1e145108b6d1cf115e61728f85037d0b96172820f0af2287c41881bf10ea2d244dd93b714a915e62bc8e8305ca15e41e988170c6a06fc1938c6f068e030c1b58941066e170c2df84ad0c0a1f2c4188bc70632002a2bcc3d3102e14dc6dc82e50f8a14a419380070ec215e44878ead0b2310947bd4579800e1d841e988170a6e36e458e82e5037e083c29487910a72241c50e885b109a226c43685790412085439389d48af316941e9832718de11641a345399016001a240c3711ce50b9629483d3102e14dc17287850f221dec53b8e5512362c74328885b109a226c43f8d3d084a0dc49538af7065611cc18dc07902a90b9640983d3102e083c1728a1f144e0c6c30e42e5902606fc19b82e5090210940058ac302c64f8a240c3d30e220824637848106e23952240c1bf07a61c441048c6f064e0d1c01288170ca214dc2d285290eea1e34794884d10ce21b422cc3710bb50b961e98a710e222b0c10489bb06e231ba0dfc3d305ae0b940df84591e32120453b84dd8eea3c6a240c8310ff60e9c9b44459837e0b9416b83d31026291422c86ff177511661e98a470e220824637836b0ff620c4405917887070dc406a41bf85ca0b5c07d8833070606fc5238add16a62d4414641bf87060b9419b86ff0f0a29349b881bf136a12041c389d087070b941c183d3064e0dac1d283a715ee0d0c2408209019e1c444de42e585ae083c409833707662be450c83d3064e0b94513831b8eea4e6a172c82f0ff62f441b58c0713610b5e107881305ae116464542d785ae0f4c172937107060dac1d28af704121204388831a8903) (q (ReplayFast.packedGroup 6 0x4ac4b783431346026c04c836b074a25ec2118444871f23e40fe438b8cd621721c4c4070b8612b4006835887072dc41ef8016868f0c641d189a886871fc41a1837912f50d0e1a1837312e50d0e1a1837f12d50d0e095896f007e25fc3f6812b12de1d3c5938992867b18d440b4239964e08e20bec0eb19a208a4844412b82fa268c037807100ae01cc02a8059025646744c242e5900a092213ccaab00c505f60be899f00de01c402b807300aa01640958d9f130905f60be897b106201bc038805700e6015402c812b130a026413c897305ca25fc3a392cf1cea1ae44b58983019e2f92172c06f00e2015c039805500b204ac4c293d320f225ac1b78987020245da13cc17d161625ea11ac68f0d8105f61ba823482f712942a3412b825605ec4d1805700b201bc038807300aa09e20bdc17b00ae0164037807100e6015409592c500ae01cc02c807100aa01bc978877b134e00bc3b9899e825705ec0be897f05ca268c095899f04921d643b6412b85ca268c0178115134e25cc1a1833d02562f447c28b3512f625ac4c1898707ba2d6219ec2e513460cf41a1c11512e60dac1c087fb106225ea19ec02f134e0a6408a8973005e269c686832b92f60c6e1ee844685cb05f4716897e82fb0b940be82610e521cbc17885c885cb0984172899f1556018c73289a285cb13544c382e5134633ac017898f134e2aac36a898285cb05f46a184cf1c7a25cc117822700da03843f8836b071e0d541ff897a83472484050417d82fa25cc17289a30712015c039805900e20154037871103450b9602b807300b201c402a806f02f64bc417289a7005e0c6a172c05700e60164038805500de05ec17292f08257025c04c93711f0a25ac4c180cf02550b96039807100de016402a87110a3905f60be89a302f60b944cf802f0322269a172c05700e60164038805500de0b94978431b933e0b963b986de82fb05ec0be85cd134d0b7e203882082fb05f43f8427998a24b120bec36b071e0d4c200897a82f720144d3817d02f609e416f87ed13450b7e1cd93cd05771ffc14cc98f23ba1c24347807d130d09e60bd817d04f2268c9e6829884f305ec0be87510eb6264c4bf8d4320a6430c7b5896a82f725ec0bd89a3071e1fc213ac23b1cc105ee402817d134e01cc038806f00b2015402b8191133e08e413a8805134e05f40c8899f131e25ec130827912fe014c15d898304d625ac5f4863b02f50aee40289a704ea38044c7427984f2263a14cc805134e05f40c8899f131e1d343ac899312fe09e65558e1484eb25ec13a836b071a1ffc305896a84eb25ec11ac423257d05f640289a700e601c4037805900aa015c11a899f02fa08e63c292c482fb05f43884235846a098411bce6105da515211ac05700b201bc038807300aa09a496289731cc208ec10a809b012e09d413c838107120e1c3a9897b134625ac9e9897e82fb0984039807100de016402a8057127208dc962823504720804035817d133e1ebc6e8872c84d30864387423792e6098449c870f0432098440681d712ed08663d7880b0ee214ec81a884883e720244bb417d900a05f20d1ceaf258905f63c289a682f7202c4c5417394de36cc530411d873241a205bc06d208e2d8a057c8250ff501e63878711095a08841158ea100d901de402883a80eb039441d8c64800b0e9441883191672319414c8201046d000e2f782188003000c03a83d30002205c19b93cf1bee002c134834680070f4c0df8001102e098400191451b69000e00083d3102e14dc05782c7004e14a4193884d05ca21fc3f480770852107449d82df00060014956407787a6205c05792a716d607cc30f800280eb06fc00083d3102e14dc05782c7004e0474294832712c628a420e92a716d607cc0b9885b109a307c46988c700ea1fa430f8ed50006098427e4075858e1c143b48792800306fc08e800112c605ec05780270a520f4c40b82c70a6e01d421292a703e601dc13082151d5a1da4057802707a6205c29b82c70a52307c19383370af21fa41378ed50f7501de1e988170a6e02bc16380270a52215c0df8963064e0b942bf80030fd101d60df811d152a0f4c4098327066e0ecc0b5865102e636d453c83bb06d620d40f18417082500061e9881700020dcc6da400187a6205c29b80af058e009c2948327109a215c42d887f1112226c03b800b04c20b943f4800105be000c00281f307720efc2148154800702bc16383d3102e14dc294802710b6226c42b8889109a21fc193821b0ef60aa405b815500f2068c2394001800201d4001894f04362c743bd947080ef02bc01383d3102e14dc1638529109a21fc60f807702f60c9c19b86b5106a078c13482e506361fa46f988db082e4a9c5b581f3016e187c79f815500ea3b5203bc3d3015e0474193833712be01dc16f82bb14ee05f481c831b067a47320bec11d066e0f4c40b8537015e0b1c0138529064e3cfc0be91cc8577047419b83d3102e14dc05782c702f604640138529064e3c646dc884d10b621b444d82bb0ef6176c8e642bb84121c44540417b823a06fc0bd8a951822270a0bdc0af04121c4415d83d302f6205c19583430c9630444dd4343982226d2195c0070ec20aec1e988170a6e02bc16380270a520c9c2d28373068636d4426885b10da226c60885da857706fc0bd83d3102e27146f48a790c36) (ReplayFast.packedGroup 6 0x8e41458953125e0c6c2f885eb129e250c9d38933073602e44af877312b6202c091894a863708e45bb8933051608e45a1893f12a61d4c162892b070e3902162c239006e00d42fc8cbb12660c947e58d9d125d08e611c82c51f450b861bb8128858b08e4413893b005e00544ab803505c224fc18d819905890c6e170893f0472209c49d803526fa0b12170c239104e24ec017895f0516254c01b80330e960b844959317125e0dd464042e184720b844a7868b104e24ec0178b4112bd08e64b382390636257a195c63518110c6e418893b002a255c0c8838512650ba670383c884730a2c11c42e18516254c417882506350b1628f893285170a2c1b582e105160e6c49d836b006e00d4195428b806e00d4145894b101e3bcc49b428b8ffe17c44a78b9d12562d1c4a18cad127e0a2c31b8595002a255c74885ab1266121408a8aa512be1d64497428b8ffe17c4656894f002a255c49f8033007213d47ba848512be1c4c0178b09017208244b3893b00c224ca00ac015128e0d0c162828b1692250c019803516861fec3fc893f06d617e43a3892b125e31945c58932851700544a38343058a00dc01c8bb70de61bac4ad89530e461e5c3ce895f0e222cd43ec87fb0ff20a2c1748b0b16862d24387871108fe24e43b8434392c6111c495837f08b20dfc6978953164e0d0a223c0370072111c1b9837906fa24cc49d892f007e2c9c4a994271705111e22384599d0a24ba223c0371a5e254c01a849d08532c9c49943bf8b161f5a1a1cc1112650b1616289630fda0d0c1df8933058a258c3a187450e6e24fc4978953045a0e5c59184139ada0ff21a1c2c508260d0a213c5e91759104e49d83df86f2258a1dfc2c512c60dcc1a1cf45058b00dc162895306862dfc4af4343868620c449d8385806a147a1a1c2c512a600544a38037007224cc5c187390e7624fc49785f516590c6e4b3878512bd0b1618d82c5125e00544a3803700720d0c4af8b3504de035c5b3880d12b50d0e01b803907090c6e162892f006e00e418d8967005e0efa18dc2c5125e00dc01c831b07be192c1a1894286370b14497803700720c6c1efc94f105e0efe4af83858f3a336218dc7190636252c07d8343802a251c01b8035168e0dac1cd893b0657108c1b3431b8d160b144978015128e00cc01a8b9f12560c6c1cd86d312750c6e00a8947173e24ac162892f006e32b449f8747194e30ac4af895b1062203449d88af126d0b1600a89470e320b147838932858b00544a380f512ce1c64162894301f6252c320831b12762d4441883a5129e257c656868b194e24fa18dc0f51812259a162cb4706d6239211ac0550c76205c3128627059214ac0b88eac802b08d401a8039002a323c4a74015858a258c18d895f002a24fc3f687f10e8a1cdc4978953003e2c9c49d838512650c6e1628963006e00e439e9226858b1c6401b803901f60aec2fe865b058a257c3ce87230e6a1cfc4a98f27127d0b1607d865b02620dac162920705c3239449942c581f604c41b5831f018600cc01a812712550aee4a7868f053300d401c85d28473259c3c289528043171c01042359296166c7d441f3865e4252095ca1f14ee377c4eb409da0c227c204dca6b005e29b204cc30d1606026402183251fae11a204cc0d7037e4ef204bcb6114c101d689e87850e4d01ce8cc93c480e3329c35b406f94c21a1c6dd8a5080b3287c5508a7680af38aca058f3080470154011803315a1015602b805500b201bc03880730686268c03a809b134e04ac4c580fb046a17f404b897f1bc207cc17040978256262c1a189a300ea03ec11a934d090a02644c3806f00e2015c039805500b2261404b809d098213c211ac099130e263c34791dc83e70d0c57e89a2825704ac04c8cf3130d04ae1a189a3025625bc4b583a903e63ebc4c741f38132261c1a189a300ea25ac0f980fb1316260c04e8c6883e70d0c4d1812b03d225ba04cc343134604ac4b78099046a25ec11c839f12e60a644d38c2503e50a66095896f0686268c11c839f12e60dac11a832a84730d0c4d18b470472263c03a83431346260c07d898b0c6e1c2211cc343058a268a11ac343134604ac4b7833b046a269c095896f0686268c1d283430576268a11ac12b12de0d0c4d183a500e601c4037805900aa015c07a823d100e2cc465692c51306262c2f8897f1da6263a03ac343134604ac4b7807512e615a44cf809b134e01cc038806f00b2015402b823880eb026c4d3812b12de0d0c4d1823512f60e9403a8571057501d604d89a70686268c4c180751316203c0df897680eb01d44c3823512f6026c4d38343134602743208c1512d64dc4634898e846b026c11a89a680eb026c4d3812b12de0d0c4d18075131e17c459689730532260c0f485710f960caa14cc343134604ac4b78075131e17c459689730136269c5a8931712f63efc4b540758136269c1a189a30d6a0a641a189a3025625bc03a8b6912f50b862a592c480eb026c4d3812b12de0d0c4d18075165a25cc11ac36d063501d621d86b5134e0d0c4d1812b12de17e42f5896b130601d47df8972813704ac4b78343134601cc038806f00b2015402b802f133e026c05782e1131e0efc4c18235130e03d465692c512fe124c3a58b16846b026404e8234877f25ec4c7812b12de0d0c4d181e909fe25ac3cf89868137))) (q (q (ReplayFast.packedGroup 6 0x22e64d88cc5137d22d65cd89c6916306f4708430996fe0b0c1848fb8897f12fc26546af8c0a0e842fb426b9a2635dc029826a89371abc24d430985b20c2240fc0eb12c2207c1ce90b8915b021c2df489f812202349fe489b969208f45a388270755226674a941a82eb05d453244f589ea279a2bec2a70e2513d627a89ec8a8726ec52a81010af9129e33a84a70a85225e4108961062e341244ac6830b4d223e0758cca91174f045e38b6f0b1922164e18a5d19d229aa43fc9bf19d2299a439c873146521f6517874714b121ce3a38a728f2b1fe441782c086af08b4596839f154a16e41ab405b80b61e522f2c2490bc921be6298c748c2b2a441b989f68bcb310c54845178f060d6e3c0853e82ef145c4048a130d6a2f74536835b0ede28f428c81770666329c31084250781145e35a8bdd0df21bec1ad817714790d6e3b98a8314da1ad4555870f149e0d6c76b417794da29e42ba877515321de43bb891f1012284c389886d0a2e21bc31e8d5b0fce168c35f85e502ee18541dd486f8a7e10942e68335078121b63168629035618f42a548699be64c944f04863844e2e4242fca630f3e28721a6c371064a3bd41a688170d7210ac127836090b7180430289b31376239c31d859b0d2236e41a68ebd1ddd176e5338a3110ea13046ed89b88b23176c2c8485794ce302c518485595962962429c497145d21364f6859b13dd211e6ca8a488cfb19f452c427d960609f452989ed136e1904609483f84c24b9c41f9138857f292452c8da5182a4dc44df427d8d2e28c466b89b884f7091c022837b04f609f46b782bf0055210e52c8a5d107f1e740f948238736097c48680ca9007173429f4801936a290466b8a2c8fcb085c47147df820240cc47189ee8f8f15fc29f46d981a64b9c3e3879d0fbe108c36c47df943627349ac8a168db31e7436c89d3048e34a236cc6d90f3a4eaa3e3c05314b2299c511924513b60dd418388e301ee05140e084448db327544e786d913a11c9e39383de8f87274c4e48cf9135504c61cf81308f77288c79189da8e47274c4ea89db207e273a38dca5914ce33cc4df41f3848e1c7c6b787230fc61f947828903145e26dc1bd83611dea1c6c21580f905f5005600a81f280ab015475647b980aa385a238c01500aa11c217ac01505e91aae00a80550d55047e00a8055023d084e00a8055042502ce02a80b28d070154341444f80aa113a3d8c01500aa37aa108c055002a084217dc01500aa0bea015c01500aa00aa03fc01500aa01fa08bc01500aa045a17ec055002a0bf23d1c01500aa39fa3cdc05520111e4e02a946a8edb0054429475180aa378a3a6c01500aa4f62184c0550611012e00a8055009500b602a802c8e7b005402a8d348e2f01547f14713802a0154718470d802a3f32384c01500aa3f8236fc0551ecd1b4e02a906287d301541f441ab802a06aa35cc0151fbd083600a805504191ade02a8f288d63005402a899c8d0f005402a8b648c3f005476a4615802a01547b945ef802a26222f4c0151129179600a88428bb7005442345cd802a2b1a2d3c01500aa2ada2c8c01500aa218a2bfc055002a217a2bcc0551099157602a885a80b7015402d454b80aa215a2a3c055159d14fe02a8c1e8a7700547044529802a20fa28ec01500aa301227ec055157513d63cf89ac84170dec10544c7943e1a3c50d4497942e1e7c4d94473a59a2e644de445993c62b5c546444793da286c6048a60885327a451f8c09142d0f7e4f98a2118122a121e4d4151c9a27621c2ca8514a250bc5d1870c86cb182480c4343a08e3eda18dce5519e629aa170ce5514ba339c53b42c5865a284a15dca1315162a0c3758c38853303741aa426594d6190452641578fe20df40ab42398d4e1aa400b415784720e641aa80c3007e0a640ab8265104627544e882bb00ca16b44eb89e30c6a3fc2132c8071016099215dc9d113aa208c747429984720e641a9822f1a86430a11cc2391a860ff211cc03f0802278c1fe8f5913ba08e43f6428b83c6131a11cc9d90e9241944ef87af0b0e115a0abc60301d63ed41fe84a70b81048e0718157032900ce5e38821062e258200ac01512c600cc5c6892a80730c643584033806624bc00a8963007224fc3f887ed0e9e254c00a896306e610a201cc033125e00544b187f1007224ec01f8373126500e600a83de806700544b180330fe100de26a85ef0a1900d618b8672806700541be89628043414c8614015804224fc0198035002a24ec01b825f15c615c49b8892f1266250c495836f171500de4a780151276008449f803712660e6c4a08239128500de0918947129e1a3c00a893b007200dc6dd89428473048c4a3868f007236ea01bc123128e00dc5618da112550056010893f006e00d400a894f047224ac9be8933064a0db41b24239806600d40e882e0802b00544ab8021127e00dc01986071cc60e14499937d01e22cb46df895f125e032c640848b0e9a254a010c0210246251c019803905161a5c347894b129e4d3424284f5004208e43a5875912a601e4497428b82460a644a342398246251c010895f1f0a0aea010c123128e00844a14123806600e4145895304722d0c49f8123125e1d4c1628943092613d2162c2391691048e09182c5125608e4019803518ca24cc5a487cb1716250a091c23916a60b14495801512ae) (ReplayFast.packedGroup 6 0x1aea025c04b1372030453293791462124c98b90c688df29ac0608f0a84971fac125404b8fd6012c537824b8136090e060824314c9012e02589ef018229941258a67063b15a441b424b809627bc1258a31165a17d42d28b03073e030418e8a648497012c4f780c114ca241c1b38a6b154231942b48a1d105e299c53187910e721e3c0e884930cc6317c2d985ab018e03342cb853f0b9a15fc3d6824b18390d9e0608f428097033c0608a650096328c51842d78136090e3b98e448097090c53793a3143a090c53784e3018229941308907182a294c46b804b14c5090e60a8a53195a0e94103c81707ba28720cdc9090183081c0608165143a209c53788310335081e16b8b270182059450e883314c6090c34982d70736081c6568a31106229ac2ba80d7104e29bc48389d50eb239743d84243848603040b28a1d1066298c16b839b040e32b45188827061a20c46538a6a840f03040b28a1d048620c41b38b27040d0d9e0608165143a20cc6f7882704860c34531883114d6329c51842d781ae03040b28a1d104e090c53782d713dd090e0608165143a20c44198aab14c62b0c1b385eb14a63e64121835717662f4c31884b5191d090e0608165143a20cc531883115560d9c2f58f990fee2b0c02889b913de090ca4786c501ae20345e98cf706e211ba362c0c102ca287441384f3837e29ba121c0c102ca28744138831048629ba1b3c0c102ca2874413883114de2da43ff839b048713cc0cdc80d033505960b28a6f048627543a08a6b06ce0454362436786ce090c4ea8a6710ee215c5cf8c0290ef0d9c12189d50d5e300a42bc0c102ca29bc1b3874114d620bc5298def061a2c0c604885726fa27ba3a0c43b018205943e2883b06ce090c4ea816514de3ef4362cf2313dd0d9e060843b048627544dc838d06ce20bc53586c514ce1e744ea874116f2091c66d88768d8b03041b3882f14d61b1412189d51372018c2368a308d8b0d9c121843b07a317f43ff82d307550d9e0b28a6f0876030441d86c506ce04541e889ee86cf1b144dc8a6708762de442f8a530bd6090c4ea8247071a24d41b380d701ee20342f08a69096a2d9a362c9b914c60594521830d02ca29bc12189d5071a074421d8b790d89090e1218b2713dd090e4508a4302ca29bc12191690c16406c53142439142059453782430e6522860f4816514de0f441ab89ee87a326e4819892d14a505960b28b27018210ec0b28809211e209453187eb0136275483989b926fa28c415a8fce82cb03044128a630fd6026c21d816501ea275415a83391f9e28c219cc0f5005e076a15ac02f05c9059601782e502ca299c060882514a627bc53182b5067207a4581843b16f20c941b68ba5096a35a219cc0c1104a298c182c79f13710ad6060882514c600bc3f5809b087627547e78a3103b72aac15a416593de05945cb89d482cb1c6406088251bde294c531879f13724de40f48b0310ad03060ed8a1d08460c140608a6702ca0ce407a8c6517a630bc4f741658182299c18289b903b62874537816514d61fec1ad89ef073e27541e88a5310be500c1f1cceb14610f463fd81db143a0c14537835b13de0e7c3fc89b906ee108c5a485f100fa290c60d8a6286b726e4819873314a62d24121416583b6287453780c114ce0c144dc837708461e740b289d518ca4e5c4f740c1860a26e40ed8a1d0ff60304529879f14c60f44518835b14de1f7c0c8839f07c629aa1adc3051372076c50e80c114a60ddc4048fef01ad030618289b903b628743f58b4314620d6c04d80c107c711b44ea435b83b61fe42f88a631692290c5a18a31060a26e450e8a6f061a3efc4f7819117d229aa182c1db06b60c14533435ba71e27540ed8a1d0846091c72c8ba913dd0ce638c8a1d13aa0dd446d8338860b1fe42fc8d5c83b71fac0ed8a6b01362c2c4f7830507a20f8a182c7fb074e26e41ad8a6716a627543f58a31060a500c5a48a5283b70d6c5338b5313aa1fac3e288d314620c1471a89b903b60e6c3278b4d14c6373c52941db83b61fac5a987c511a60c1471a88a091a72c3403148a193de2d4c4ea89b9070e0d6c53382470fd628c418294030bfa2ae452941db8fd62d4c3e28a6303b627bc1ad83e31f322d24182c3051142299a182ca3114da2d4c4ea871911b226e4469837b060a236c06b430594da2c2c5358809101a0c1246dc32d084a21da46cc3a71cea1ff45818a530c1637bc60548d3946229b45a989d51372234ca018a5291a729b45a988d301ae2d4413748d394da28c45a989d50e8e091c61588d1901a29a21f1cb0d1de22d0c521830d07c626e2450ca6d06b72d4c3fd8b4506d60e9c4f789b911a209bc06b880906b62c345a18a43061a0f8e60a8a5286b72d143fd83a7137227bc1ad8b4914a637147be435b94de2d4c5a287fb06d60e9c4688a6313de26e44838a43061a3d8c40b87cf07ca0f8c40693fb14d207bc450861f06b523464f789b913aa2b742b88b511462090c5e9895083b729b4404802f09e504fe0ed8edd027d00ce555803286bf0d7c38848cd86f62b5a01dc8f9007523265bd8cff16261ed443d403390562cec47c838f0065231e4d98a3318b6285a462ca8d14e626fc4ed88af1445230e08087bf12612306598836b1fdd1b462f58b470da21fe2280c501099522fe0fc825504ae2afc00b8f8315dd)) (q (ReplayFast.packedGroup 6 0x1ffa0facb2d1fa106b6040812f138e01442f8816514a22a3407d804b0b2a06b41308b6926564fac51587cb13fa0c9457687e907b232ac61780f90a5106b60b28a51010228fc5468523025e271c2f886ff13c601140d683371fa628ac1c68f0f13c62a5c5158307147e1cfc49188b504821f341638531043a152a0d6c081025e271c51f89e3008a059452889fd070e033c0d680f7024d06b62f885e1096a278c0408a3f152e2a3439f852319bd05960b2857103ea2a5c0408a3f0bd605945b489e30eb22d1c561839b035a20348bd41f5810228fc8188a970bd605945b489e30eb207e46c584b51b5106b654b89e30eb217ac16a81f91b1612d485941658bd6144c0b28081025e2d1c0fa8aef0222023c0d684990dc2509482341f596922d1c36486a70d520d9c00b82ed04b239f417383aa82cb02040978b49168e01442f581650d921a9c3548d171e3a38fc00b8087236e137c9f283ab045622fc149416595de03dc51593eb185e0b4c4fe4081955602045a185f5048609e441d8a2b195a0dac37f892314a2018c1309379073e4fac4fe83250006059417585950c8618fc5e292c10a96222410d81f50fd1000e00180fa85d70204656827900c60e7c4fe8a5126f2271c06785f5048628ac0b285950b62364c96042d7a0e22bc213cc0810bea090c9f5879526fa27f4192937913c602042fa8243145632b41b58cc504971c745464081810233ac1258081022a2aac37f82d7220229ec4fe832514a22984491826f04f214ea16bc08126f22a8406c4081955629840319379138e040416b8add010229ea16bd3eb164e455a13cd2df061909ae407934f01ad092e125937926fa381c2e2426793fa28ac1b587c0849729844e3810107f62b7453d82430c020202121cd0d16d209e2103c80d142907960889335268d07367be870f094a227c74b41a79dca14fa0cdcb5304dd0346068819b1616069a0cdcdef03364694068826715421dd487e41c98f0a2a72068c1c91bdd032606480d1100507260e688131076203c06b81c9032207920e4c80f01ae07240f2c1bf013907260e480fb03d2502c028932b0a71072640780d7098e0734409883b039209bc0c8893521fd074e5558006839b07340cd91a4839b37bc0e681c9034e074c04e87f9032243fc07d8d0b0c021d1c96941d3839a0cdc13341cd98ca4e3c26384230a861a3c8309397136d07264eb868f13a5069e0d38a770eea066c53a41a7839a1dd43478a5b0337202c6f74131809a0e747ab81d28183134c2c0850c81373aa4025c04b018202cc531809b157a069c535409b8336035c02589d5018229943f58131013629bc0e48a1d03ca27bc10a8327070231820f2c0b314c6012c0988a6b039228740cd80d713aa03c449a8a6683931fac098809b14d607240598a63018229940f28a43040e27bc1cd80f11046299c51886eb2681081e0cd80d70fd604c404d84f283cb1fac04d8a6f0336035c0598a63009627540608a650c9e15dc4f741c9818229941258a6f106e02cc53181c903ca20cc8a1819b009603c424841e5849629bc0cd80d70096030430e89ee8393030453287eb05ae012c4ea8a1d06ea066c06b832d211e02cc53180c114ca29bc206878514d603c47bf41a7809627540608a650ea60f8a059c6b50096066c06b826f026229ac07f8a430d6a012c05989b90c0a0e8413540b38fd604c404d8a6f0336035c02589d5016622bc50e40b3818229943f58131013629bc535819114ce012c4ea873b0dd603fc52186b5120e2b2421e8a3114a637bc02284c1163630ec059419b8fd604c404d8a6f11a203043bd8a648263030453282430dcd03fe12580c114ca29bc41b80ff14a61ad42d28a6f061a0304532813113de302460a8a1d13724f4c69083f6826303fc52986b50b4a29bc18680c114ca241c39886df14cd03fe53785a50d6a0c340608a650096275407f8a1d181227bc237873114ce19943d2881714d20f342ea40ff94de030453288370d6a29bc2d2830d0096030483c8831146239d417587310922203407f404b849603045328a6f106e066c533813100960c3453780c10ad2069c4f789b9039201f43038a531b5a40cc50e41c98336299c2b489ef0262012c18681a7105e29bc81b835b1439066e098804b061a29bc52180c114ca1e14535882f034e31944dc89ef019e066c529807d206e07220cdc13100960c3453780c114ca1e14535882f034e1c642e3819b1462097c0f2419b8262290c025830d14de0304532878514d6069c4dc882f18ca21044f74131860a066c10389ef281604640258635063a04c452983679d76140468b4131840e27bc18e81312816171c35a8def10be176c7cc431d840e27bc1cf8b4714a60c745378809104e035c6278a1c863b030418e8a64840f04c435a820714a60d9c418885e86cf03041038a5302622994535879f0e062872103c04b0c6a08f468b8a6f01860d9c535883103931ccc50e41318182299453181c9105e209479a404b8096290c09894071372066e5a487f90ff6294c2fe83a510bd04c609889ef033600bc418820714dd066e0258a43033629bc412823d104e298c5298a1d0f3e0c160f489b88263012c521831518ca012c521839f14a6165c0988831197e298c1828a1c8b2f31940608a6514d6165c41286e68b2f29ac0258a43281628c453185751bde) (ReplayFast.packedGroup 6 0x836040937313f9008e5308a970ea629ec81891011cba1e2470284f90d223e3c01140a5814a278c094c129165a27f2094c05714a203ec0258595007a2a146508a8c814b015c528803d01022e8c13093731979020601e805714a22e8c51f8a85138e02045158377014a2a3407d804b0b2a099c1988129008a382c34f8f0f041a18fc2d54129807a015c5288ba3138e029409489fd165a278a133c03d00ae294407d804b0b2a2a14103cdff151904a602b8a51019e04a206cc433009502964e38081145628fc02b8a51007a2a1406c89fd01ca2cb454b80a513c605b4025820703cb165461c8705197105b601e805701ca05b206cc9c701024fac51580d9101e4d9c06b40d9807a015c52889c7019e2e8c06c408196d20202094c05714a203ec06ccb050095020651f803d150a020454b874b00ae29445d189e3008a4e9c4fe8fd3206213e2040c05714a200f454290371a26278c9d389fc80af015c040803d150a03644f181290ea628fc3008ac90f29036602b8aa101b104a602b80d9161604a44fe40d980ae3e1404087950bd60362094c03d150a085404089c700ae20c45648b49147e01144e38a6102020c9419b837b025209fc1a08c0d22ad0596386844e80af00f402b816503ca058c838814283cb05942f58057010200f402781e504ce09ae2f18cff0d9632ba0f2c03d02ca015c040804f04ea050c51f9031152e2ac44f185eb138e09ac1cd82790bba17840dd81e484d745ac40789fd064a00f454291af13c602044e3837b04d509e625a8dcc84eb2b742f1426b952e00f40b28a3f028629ec1a282330186345c31a8ca682cb02044e3803d150a2984135827513c609e432789fd235e121c0808325068a030c18f816484f300f40528a61101a28ac04089c7189e035a13ac26b0bfa298404089c7165a15c44fe93eb19f109ae53080570102271c53d81010312203c0b2418981ae1544647416591c6012a02bc03d24620594025803d150a2a5c54687350dd6148c0c48a2b04d6138c300805727d60c947238a61185e2cbc5c3426b83120594040803d1f2e17ac133c143058106261308165009600f45428a97151a1cd4291892308760e944a08a3f1f2e050c53d903104a6329c31e8639061105b640580a482cb00f4299408183d2278c302803d150a2b0c65f8a2b27d60dac1d089fd235e0c940408a6121ee2a348388a3f0ea633046f88207285d020665f83a10c0a00f43fc8ac306d6020454b882f04de28544f18a2b13fa0c940b68cc51c8e32745468275285d020601e87c528222034052403d810200f40b28a2b0312099c1358fbd13fa3df49f58bb084d70624135816507a2062403c826b84d6271c13c880f01ae00f45308165189e28aa135c279101e09ac0c48fbd0c1613da13cc27902ca00f45308a5104ce062451580971b7612d4397823b07f639647de89fc84f305949f5426b82ca4fac0c4826717a203c401e915684cf062401e8081151a09ac549826715fa3e14305919912d109ae4058081007a3e5a133c081007a4a7451f8ff9152d06260b2803d01b2059401e8a7b145629840408a3f0846099c4fe818913c607a48cc8073208212d45468bb10e5d099e0b28a7b007a29840408a3f17521abc41d9199022a4104546418982ca098401e808103122a346ae883b0e1e0074120c89f07b506264fe832502ca28ac1ba826108461c6422c4165807a29840408a3f04d6278c0b28571279a4dc452889fd090e06244e3416582ca012c01e8a61010229ec13383f310ea0902133c03d14c2020451f8a7b02ca012c1338a9684d70594025803d14c2020451f8aa106762a5c53d826783ea2b0c120cce9138d05960b28ac3138e00f4530810104820d5c4fe848125bd09060b28ac3138e00f453089e306f6203c06b91b51fd9059601e8a61010228fc5288165067620cc9e6937113c61fec4fe89c706d60626080927a82cb03ec528803d14c229ec0b289fd1766060425a8ffa82cb020451f803d01f60fcc8188a97220229ec40780d72332294421d81d716d2184408c80d7064e020451f803d14c20a8437f8923236a060429d84b50c92193439787290d821a4411d87970bde1ee417c829d05c500f60b28241022a00f40c48d0d0bd61c441048fd0831305941208115007a271c4fe8b3514f606240d8c26b145506260b28b35007a271c120811513fa29ec059818914a206b61868fe88313059401e85eb0f2900f60b28241022a27f404081ad00a62cd453d85f9173a34341b5870f14560c94242803d0166327428f823b01ee1cac5b88711158a0824528834503622bba01ec7cf0bf234345dc811500a62cd447e8d8b27da00f40c493fa848306b44f18165151a09042fc8b9f173a229c1334241835a278c0b289c7048220c45858b4913fa294412cc3251d061c1a120c22b02c906b60b29317154206b4115cb350f2a17ac07d82da835b059459a8aa1262e04543ca85eb26a2203c16d4165835a08ac98b8241101e0594593935082cb02040b2822b0482203c8da80d7262e01445288b27074a271c4fe8371258223a46f64241810228fc54b8165035a07d2115c1ad045617e45ce87f9074e20ea115ca97010228fc4f18759035a40c44e380451d6e13e20faca7b061a08cc65341ad82ca2a5c0408a3f025e17c44e381ad16a21c44515820903ea11b44f1421d8756))))) (q (q (q (ReplayFast.packedGroup 6 0x61407d804b187e16542d28a9e830b169453880e5156905ce068943882df1f14094c81320562c6206cc6410b2a2b842d640af946640fc52a40819376169407d804b0c821f14040806304862fbc60a881713e20f1465a40819466169407d804b0b2a19043c28a7114e61cfc4dd890b0f8a394c2d68ae1164e09ec4eb4057a3ce1dd451c8a8704f6277201ec005005e209401e8fff00ae10ec05d80af01b2020433685fd0b7a16fc492853d0f9102060408825100e26440258fff0d6a1fe446b8bf10d2e0612040cfff0102201c75588d720fd020641287fb073e0dac40288070096035c20e8fff0fd60cb41b08aaf1702020486f80f9025229fc52581e513b904a676187790eee49f421d85950ee61fa489a81fb02f2200a040c7eb06d6035c4028aaf170210741968361100e012c21d8fff02521fa40fd816f138226d476187790eee02020b7c0d7100a0cb41cf88070876230c017824911ae4eec23689d28253201c46b8b0281b302bc01e8005005e27e406c8a4d11ae04a20b6c32d0b2a389a094c02f1caa201c02585950d9d03664128807005e3ffc336832106362972057c0bb00ae001401e80d9100e035c1e38327083a10ec7ff86b5083e04a45818805015e0dac8ae8d7311020ee422089b3138226dc15282a10f4504a606b802f01ea075a06cc0570176035c1e38327000a209406c81290cda17f43fe85bf06d63642094c0d7078e0c9c21d8fff0252387c523412981ae2014403804b064e10ec7ff81291c8e1bb446189c08253235c5fd40d980ae02ec06b83c7064e001401e8805005e2a044038a8f00961bb438581431c8e297205dc8090009015e0028809000a235c02b40b58be240142f04057800a201c02b841f1605015e002803d01ae015c03993cd1ffe02d44f989bd276e295a05ac02f100a0cec04b80b5100e012c34b8fff1e0902d652d8a5d13a62b3452c409786760a32039d3cd0dfe201c025880501ae3ffc0178073028617f4677802f21c2166c3f486ed11822702039c6ff005e201487288051ffe00bc9e486ff005e2014329880700961654017880509263e6c4324057900e3ffc4d8804b00e6015c51084b11e7a235c6788a1a8103035c38980810ed60a94358862b0d361a6432187c68103035c36b83c080af201402b8a2480e73ffc0178a27100a2894039877301ae279c19389b11442020479e8a19019e02bc1b58e9a810320945c940739ffe26c41e28073083e2862039ccfd13cd015e017925c807b24140024023944a289c7438a22800b00140118ceb000a02044e3805700e64de401e407380e6001434288b72201015e039800500ae41c48cc403d800a02044e3860d14f6008c02b807301ca27f4528803d14c2002c50a880f061a0c8a01ec02300ae01cc07289fd000a00f47ec942f193d02060408a7b0046015c03980e513fa29440d881ad009502060118057000a29449e98831138e2d0c5308ceb220231ca039c005004633ac02b808114c203ec53d8233061a01ca040c05701f629440258595007a2a1454686eb0fd20c9400285f5004627f46898b9f0455008e002805714a200f45428a97004602040528a8d01f6094c04b873500960c344f180cb235e02d470540a585d220ec5a14097800a008c2fa81288103001401185f501022cb44fe825f1456015c52880030096165401e8a8527d60c941b68dff0495020602b8a5100460014001804b0b2a00f454289e3019627f41b78325040e00145a1871d10664faa011c08100ae008c4078a61000a025c065916a812f203c8da80050c0e2cb49bc91548103015c8cc800522021b746a24073800a015c5288c730842271a011c0a50046381c002402394562a5c01e817300461e842a4807313c62ac471d4073800a4de41fd4023807a2a1402b8a5114c2012c0399199012e01bc54b8789004501ce24a863f18d901be32185ad02de189a011ca610096238c515805723322a5c01e8a85124614fc9f58103020a1c3439e8c390fd2327c1f4835d087d001601e805714a22e8c51f8a85010200144f180730c1617e4530919900de03ec05d80e50542008a05dc06f101e035c04080730c160014137406f810201cc30585f92202015c530803d150a28fc00289e30ea629440378c8d096a2a340c480e5235e21241c240738102015c03985f1233202ec04b8d448177015c52889c7000a278c04080730be2466401e8a3f14c2335c5468a85274e05b44fe4073807a2a1402b8a51000a278c4e393a713fa01cc07d880b01ca4362039c03d150a28fc02b8a5100960c3468d4005947e015c01e807300a2036405d82db000a06260fa8a968177015c01e80ba81b301cc040803d00ae17c42878a6f0177202c62540a581b22982039c081147e015c528860b0bf229848808073191a2a32039c0810c1617e488080572332298453d803d14a22e8c51f8a85124601cc54b903118d229bc40780d7031230e4081870d1f1e113a039c0572332029442484b500e5029602b8a51007a02ec18685aa81030204052916913c50296052803d00ae294451f8a8512461d4c106821504ce09d4515838504f20bf454b42799cc208ec1b78d0084eb02041d38ff704ea203c0408a97147e015c0fa88331c1d09d610682610102035c13a8a2b074e035c19b844b0ff909d601e8df11509099e01e8a85042a0dbc02b85a914a1) (q (ReplayFast.packedGroup 6 0x204c00a860702e6090c57e85a501963d2c32092110eea203494241ad901a3eb20bac61b02ea279c4f687df135905d60ba9003136105d63208c09182a286a0b9c01519d6204c2d280150c0e032c71588130b4a005430380cb0cf605cc06b81ed22d232449cc8cd482e7204c2d280150c0e032c33d825f03d9032e59680ca81ff181c5969059019500a601480250b6103664069162814b28dc8c88a388133013c02e8bc8812b26ac7b789cc810305d452b40718c962d540d640158b4a020400a80ff101e035c07d864b00e203941378aa1242101c6040801501fe202c40780d71026192c40b83c507a63eb490693f5073602541aa40158b2a005404080558c96380a00ac015013214e4025807101021a2c2ca843b0c96001c40b86250c4e14ac3b081710592015468d88fb146e157437588a90fd230e419283e680e3020429c804b013200540388831000e2a843d78e610fae3d7c2a9825b040a1dc2038c68b0c9601c43594099802a020432580a50132012a052c5a5102e03ec40791e301ca4c4204cc64b000e1d8440b82c90b2a1a2c31286270a5605c402a8d1b142e2d5c0634055946a243c6538054802b00540408099014a03643e285a501f6012c34585950c9605cc21d8b0b22ca01bc8638b4b0b5a09b429a86d3019e1aaa0b9c0150102026405280d90f8a169407d804b0d1605cc32585a5169649540d6c6bd03a21aaa0b9c5a501f6012c34588130c9618349be8323088d00560408099014a03643e285a501f6012c2fa81ad0dfe090c656836b02e62e7c34585950c9609b43128627059214ac0b88015144623dc4f392490469005634583dd084623bc4e489f515ae08d400a854a82e7204c2fa81ad048632b404c8081014a03643e2817306d6169407d804b0c96072406b86d7118a2d5c19689b103d723344e641c98dfe1a2c2ca864b076609b4312862703920b24295817111ce26ac02a854b1172005628c80148393165403785ab169631fc29a86d2835b17d40408099014a03642d280fb102606b40e490790e4d07263258d130cf6462a0d6c081013202940d685f501b2204c0e48d0d118a031a0e4c0a50b4a03ec02585950dd630e406341ad81b2192c9e98b9f0cf6484206cc5a501f6012c34588130c96018c0658e2b064a036408c80d31cae0dbc32c8785048e3314487881706c21e343c583e5085610b43dc85e90d7d036640985950c96304c97c40a5814a026440985a501b236ac065880d03d9036605280990b4a039413780c78cf6035a052c0a5013202042d2864b00c6039483c916501ae203c26840a58132020440985a50c96029403180e5018e1b5422340c789aa3a62052c81301b2135406380a481b3026404088130b4a192c06c93110196203c0e483de81b3204c2d2864b01ca111c908880f00960fd425a80c79092001a04cc1ad03ea03640f580c7013220346d5409983ea16940f5880f035a0cdc063881327a6026206cd37901b107d604081eb101e012c2ca81ad018e192c2fa81f51d2230240fd90371446328451041fba6f232420fac1ad066e031c0408813014a3f645508d1c83d706140d6c0c70b4a02049bc81ad01f6203c06b907101a207ac55080e509e907ae3258b0f0b2631cca2989bc835b4de406381ad15420e9465685a5099a35f20d6c04b26f20204325881303d631940d6883a83d71a2c83d89ac835b02040259379018e16940728b2d073e17d42ca864b0b4a1f5456f86eb08d1031e04085a526f2031c5508173035a07d40f5804a83eb0b5c07d811509e907ae9bc864b0d1609b463f83c5220626b20d6caa10b4a26c44f380e501f63c1c58180d11832286a0b9c0810b4a192c06c82d70096165480d8c5881b30cdc040864b01b1031e9bc88130102192c063883b1686319427a80d998123942063d3790102090c1d285f501a2138c2d2881302de493c06380d882df2c8c55284a907f9036636a89ec818f1bfc32580c7019e0bd44db40c78c96031c63189b6818f192c47040818b4a031c06c8a7702de05cc4f8806326f226ec570832506e21ccc50f8081067e0d2c74d417382de031c06c85a51026032c632822d073e2c8c209883a82df470406cc173065a035c06380d9195a05bc4f8839f0b4a039453981ad101a38320d6c173065a035c40985a5018e03640b789f101ca03ec33c907920a6350c805806d173e32b43878711093e089c1a7815d0e4207aa0b9c5a5018e03640b789f101ca32b41cf905b20f2287c211836b06c105be06380d920f2287c2118cad06d60cdc39983251cb22b849bc871d20b503662d280d901f630fc063816f27a635dc50f83a1181227c20b7ca550b4a0d2c0688ae481b3036450f816f0b4a03940b989f081b305bc02580c727a62c2c06c416f8b4a203c072812981ae06fc4f840c7835a031c09483a7161229dc0b781b19016012a0d6c0c702520e9c5849388825306b453b812909ba012a094c129035b031c0d68b0b13e106b60d6875d137506b60c4804a818f031c4f88a1f02e606264078185837e035a0b9d0030095031e50f8a33102606140638115164e29dc4eb883b175212ac4dd40c7830a169407d804b02de287c539817300a216944dd80fb009630fc37f8a3312164cac1bb89d700cb01147878595091e01942d5881716ae031c164847100aa0cbc58341738b4a2e7c0b941858b4a) (ReplayFast.packedGroup 6 0x3c32174cb4310620ba2096c80f16062904096830919d64f4c6fe8d74861320345258a4d051b20243ba8004825b010c4068a4b051a291c3b98a4d025a00bc0024305807a000c2f8860b0fca2902181ca190c6e287a17ec8e30bfa040442d89ac85f717ac44e42f9900e0bd6003800485db064c20a42eb94ea29cc52a86f323dd061e01791308307060c0c38d1685cf28645268a45145a2fa44da42e39606477a157c0d71425047e28c8515100502b608f82af0e2502a605680a885b70bec3cc42d781d64522163c7770a7d07c60f8821a85831db444342bf895a1c541a885c2851f179c6c4427f86b20d5411691f284c70f7472c832504c509f641a8dbd007509662178d148097012c12c427b86320e5c231427982ba092a13ac78f0a8d099e25088ac84cb0d442df409b83c617fc1c583fd1f69012e0258a6d01360df44ea409b84ca026c5938a64813709940258a6d01361d3c518804b14da0de41bf8a1d007e26e2098c03f0c0604c480b4265809629b41b989ee84bf0c64834425980961fc453642538746036c09e41258f9625249a880030f961fc4092424f80060012125c3c305da0aca121c2211cdd08d60eb89c884670c6461b808a845712147c342258f1a1a1a10ecf8504de175210acfd9000d083618185be840f2a645c689c6840b1c4411788d483f739b452741f5960206aa0e3c5830b1220d496583fd167a06bc0f08085051d04964e28a13149e04944fd41b1862e2fca0c4c3251dd105d628a863f0c4904ee18c92c68267078c33685ff0716100c83e85be81b31ffc1b5800301660f740328c090c6a16fc061904281670364059813b143604cc9bc81748267000c50c80b314462aac51089cd0e7604ca0bac337000628645558941075619ec077413b8196000c50c80b31446287c4a0836b064a04ec4e680031432288c2e58aab144104ee192868f11ee4de44d8810115ea3bd424e8c190cbe167c27e40b38166288c50b89cd0e8e04ce065800b01ae203490c40b3942e000c50c8a23019607a44d880b30c6a0d9c06892cd143502ce0658a1f026602cc0018a19064a032c50f8a1701b207a44d88a23066e1f2c47b813b01a2286c9088da1101a2b6c1278a25085a205c3c186b88277203c0774133800628640658a2303d226c450b88f7143e18ec345834c81b3289c40980031432288c0658a1f281a20ec5558a170a4e2d2450d40cb81963e14099813b03ae036406b413b8266032c2fe881315fa01e4a064133819617f419580f19e761cca065c003143203ec5248e81000623fc19b8813084600b45819317273d019666989b48023302450c40038022000c9e680148007000c03285390095019632080cb00060192054c0a906c50196003880d2621000e0658011002a169459380651f7a2ecc31884b50006270c078911918622972078c0cb002a00447de85a50e2208bc078804b04ca2b52001c01100ca1c4411780151f7a000c078902b009503c62f8880b16e61a844b64003800600445938711041200547de80f1143628bc4db8cb913a503c600a80111f7a2c9c74a85932056012c407880b01ae1b5c19687e926ee2d7498d879b0df61be408185cc80cb004400185a501962c9c00a80fb25ce019430583a1025e1b62032c5a501f6012c008800301962c9c03289cd1362285c51188f71dfa09ea032c003019600442d28b2701f6012c74a86410dfe03c44ef89c31476246c0328a8881e3169407d804b0022032c5938133101a3e8406b40cb8022169400a80f101f6012c2ca86411c06004400a882f168a004400a80f10b4a03ec02586410b2a001c40680d728a6462a03ac0170b061a9c7e24011802a015c419936f002a015c4198b5300ea0044063c92903ae031a03ac01100ae10ec065813b0766012c320859504da0b2403a8c9f11de27cc4d6878f038e1c5a0b9c5350b5501d600a80cb009609b41648011000e015c0018dad106601d469286eb0dee243c51a802b137901d657e87af00e904ee02586410b2a000c06b8c8b13e62b644f440cb802214e203ac5f10275015e00a805700ea20bc065801517a201d60088173102616947a581890b4a01d20b9c011102638ac00a8bd1002a20bc02b80cb8ff217c40ba81b080af001c008c8130b4a0054065804b0c8205cc2f88afd00220cec7a59133002a004419d80cb0096190440692108023000c0b980150be22bf40978011012e0872008c015000605cc2f880cb00962bf409782d5101a00440fa86410b2a00a49738fad064a015a0fac6410b2a00a497389c31476277c13d8a8882e7032c0258595000600540fd828d02e62bf430581f50d2e3c120fac173002a2bf430580cb009607ec4f689d304b226da0b9c0030196012c0fd828d02e64b9c0fa41fb802a0cec934817482e7032c001828d02e507d602586410006204c00a89d3088e20cc9b78a590b4a09f442141c981a644e20b9c00300a6012c3208813002a07240fa8c15207e238c0b9842901ee2f5a0fac0150b4a204c15f87ba839327a481f89f482e726dc4d9903f137d032e00a80030b4a03ec04b80cb101e035c1468b35025e075c112409796a2025a065c0150676203c06b80cb17a22cd40fa40cb901e035c4058813037e436a001c8130b4a0054303817315fa018c121937901960724025880f0006035c0fac1bf13ce27b462789ac8393))) (q (q (ReplayFast.packedGroup 6 0x10c00c8015002620345128a23016600140178e87144d010e00c8325002a004c008880d013e203c5818043131a2892021c09f03ea010a04fc09900320cdc00a8013002202ec3028809000a02cc550809e817702ec002880d100e012c00a8011017a286c2cd8013144628949248018817b0e9459840bb803200540098b6901650266009803d0032032c2b8803d0006004c00c832500222034032c80f1606139200cc015003200f4001806513ce286405d940f013102ee00c803d000600540328a190bfa2cb44f34099802a01944d88019007a000c50c85fd13ce004c5118011143620344e68247101e012c2cd8cd725ca285c39d848b1441019600c803d00064dc4032857113d5019601e80031026004c008864f101e2c0c52488231001006600c802f000a000c0098011101a01945508b0b13ee27d44f586f315921312032c011003200bc00280d1000600540098a1b1446279c50c80650bae503c26d4065802a287c0098a230022286c00c804b00ca240450b4065805e00140018015143220340e94019802a203400c8a27051a289200cc80900323564032822d052d01961cd80650ffd019e0018d7880cb203486c8067101e20340088013000a034400182491bce503c03240678c02018a032c7230e364b9c0f9406184061c9200cc00500060044009880d1c5627ac5558980802b006437f880d002a203400c86ff09dd00b694c803c803302ec2118099003201941928c0906da0f747918e59162a01845e282630c6a2bb4126802d043603c41608f2c80cb203400384230876004400989f513da3eb47c289f109ea07a455589c925724a7c56b4019813220340038aab0876026440680070d5e004c008805126563a54032824925ce019c88f80d1003101964068007002610ec04c86af00a24cac0088f8501b2203c0098099101a001c7c2928f0d5e0044025806510fe2962032c0131f0a203494786af002202f4480933100c903664298a32817b1d1c17e928e8133000c0088013101e23fc5248b03081200b44f591df101e00449be8bd880cf203c2fe84230022004c40686af165a122c38d93952109019621d801300222034357806501324cac555911f05d61e7c24b8067198e26fa033ca7f0d5e2702032c0ed1aa900662118f050d021f9c4d58ad7137d00464068011002a202400887b2802b00bc17a40118032004400a804301ea093a00ac0110032004c406806500ce00bc83c801480cf07d400c830880cb0064406806480230064406801100cb00f42f8800315fa354a008c06500ce004400c8013101a02f40178015800a00545258a4913a228b49438747185502f64078809000a0c3400182e680cb004400c801301ea3c1c002800313d628641ee806480cf004400c80130bea019c07a8f07000a000c06c89ea80cf32b41b580110032203c0258013101a0eac40480ff000a0c3400188ff149629244e88a19171e33143c188170fce0cbc19883e100af047c312401180ae381c008405780ce02ea008c019017a17e48b4880f26fa0124002830d00ae00444f540bd8bf245a457e937102fe04ba024c02f0091019e2fc9169000600640098a49250e27445168013000629243a3880d1856292a00ccbb5017a509400c8b3b00d9006605e880f00262aac00c85eb00ce363426584bf022207a445e80e900a616fc1a1818d0936051c1d3929b0786080c38840bd803217ac009880d017a47547c184270b8216fc09680670cce064c337849b01220acc1e18437169211345a3412d817a475417d806d252202f48ea880f25d604b42f58b4711360eac2b885b6825b17ac009880d047a2da400285b701962cd47d640bd8bd6004c57785e10abe2aac26f40198bd6004c00c80bd23fa109c22840198306203c0b38019036e2bba009c12d00260c740a582e915561c3c38884ad094a24e412085eb03f20f0c12d94250f7a39dc2df425b8296004c18e82e9025a1c4449c8aab0e1e129412081f9078620245a4880f02ba096a0fcc1f9086a2b9a12dc5eb02ce02f457785b70d9216fa118c89f04b5052e406814b000e02ea0a5c31d002604b4555870f0e2212b4252814b05a208c41f683f906be0bb468b431d825a20344048005063a0b4c003431d90120014406819127120c7418fc80f00950c7630d812d101200140c8940f0da2203406888850eea22ac52d42fd935633a44e9422b81a2324c52a4013825a2034009880906ae0bd2009c12d03d2004c21d857127460e945508b470ffe027e407880d000a034402582fd20e9004e404822b20e204b40098f8500f2050a009c12d169217ac41d809f16762ee4407897d1b36004c252944f177e0c6e0718720860b1aec35e8575207908ae096822b00f20ba2115c80f10120014406822b000d0ba640482978cf60012115c04b025a07a425c823b0456295467989ba84571f2c14b84f484034b8c72a412d825a07d600180ba825b02ec409812d14322034525880f03ea0c343ba8a4d01ca30244f541f5901e012c1828afd1af104b64068a4b11fe203c025804313a204b41748a2d061200bc0728bf5000a27ac192831b148a2e3c18682010ea6291c9fd81ef102e1e0c3c083e50a9624640fa87e8840304b4184802f000a0ba44188e75136a03940218bf5145a27444068a4b0ef6291c9fd871104021cbc25a822b0e1d0c6e09683091062) (ReplayFast.packedGroup 6 0x39402580490d1e4fc431b83048223171c0888d5d005e034c9be809f01ca012c02488051ac21b0c0414111813e171c01780e51606012c024868f0022035c6d984b51ab6201499785450ab6027c2e3937d01ca012c6d984b516060124394872f05e2238c08287eb170200bc06983a110360d4c1aa8f9f0b92103c06180dd164e08a4241806d090a14942d78a19145a084c523410f8d821af431b928881cb027c072810f01a600b42e38807000a20ec0018d5d1a81043e2e3809f0022035c6b980030177201c002409f81fe02ec299809e8177027c008940f005a0d5c08a880b100e0014a0487752415027e008940f009200b406b804b013e03fc05d8aab100a0014a048f2f118d02ee04f8805015f012c02480050c760044988409fa81e027c024868f0b8e23d402580ff1926080204fc04b0b36012434785c706ae0454555824918320bf44d88e551f9e26ca024c02d0022012408c894d013e02bc02481190756004406b832d005a02bc4eb8a1f021e29dc024838d022e0444093823b15f628cc23680ba824f00b405780490022035c08c8898822f416c64e41118bd60444002802d0022043c53b880514ea1dcc0b48a708223004406b802d015e275c50f810f14ee0c1c024838d1bc9043e0168a1f015e275c00880d7021e24d4539410f815e027c0248119075603fe01780d98322001204fc02d0022036404f8a5481b300b450f8049015e275c06c8cad146603fc5a38a4500060014017846d14ed03fe01680af13ae01246568a33008a287c1c680f110e604aa06cc01101ae00b450f841d009202bc4eb838d121629c406c8a730e7609140788a771ca60c1c5c487cd088a05e42278549038a15fa078ccad00310366016801101ae287c20e8049015e275c1c680d913e20f1c21f830714ee00bc0028b470006291206cc02d14e2287c0578049023202e40cc8a770ee629d405d8077169902ee4eb8a710022035c3b98a751466291440580ba818b1e1400240bb83ca012a057c02d015e03145a38a450006001405d80c70197165403740bb805a02bc05d80c5168e291400180051c3629c2063c0111872035a062c04902320e7c008802d015e0314002823d021d031601680af0022000c52280ef005a470405dc0af005a004406b80f5000a000c52285eb165a00044f840af805a2954008809f80920464111406f900e012a024c0bb005a0124017880512390126016809f017626ec024801101ae287c20e81e90696291448586ff100a2c9c4038a7525aa27c40258def00de0f1c7098eed07721bec0ba829f0e99027e024802d262e26ea024c02d00ca00b44dd83a1173a00b405d802f0092395452a809f100e2ecc025848d1b65027e53887731c310126016809f137602ec062804901f6012c5398b9f015d031601680bb005e39549ad8a72813f00b44dd940f013d02ee002802d1376000c52286050022035c000937313e102d6156804a803300bc0028003005a004406b80191432291407d8daf16ad00660178005005a027ca078019144629cc4ed89bf002222bc06b40b3829e0ef200cc02d0031027e016806580221952016c03d000600b4032809980f227ac04c8191164e368a04cc03d000603ec524804b165a17c43038a41207e28b203cc03d00cf00440c240658022035c01e8003005a01940df89ea80cb00b401e800313a2004406b8a19079a1074409806501fe019c4da838d00f23ac45264079805a00f400189d11432019440980ff00ce26d41c6801101ae10740c893051491019e097882f22850196016803d0006004406b8fbd1ae5010e00880d7065a37547398ee123c100b67c2802d00f200b403280670bfa004402187ff0dae33bc1b580990286135405a4099807a004406b81bf13d9019e2fe8b2c80cb17f40168b2d005a17f401e801101ae1ffc0f486d719de0dac0df8adb135900b62fe801101ae01940169201046a0c1c00880d7007a0f3420e8b6d087d00b6169802c80cb00b42fe801101ae075c6b289e6805b00f466a802d00ca004406b803d079a10743c293ee805b00b40a180d301310196032805d144d019601e8ccf00ca00f2016c03d10262aac016940d00cb01741ba8e5680bb39541c689de805b2504033801101ae019436b805d07422aac01e8e551236277c5408a27079a02641358a8908820c0401681c526221eac29b81168133004429080d680cf004406b8aab007a204ca068cdd1cad019655580c70079010e01e8813019638aa00cc01101ae0064a07826e803300bc00883670c6a4b6c00880d7084a0cb40f5802f000a00560088b5701ad004e50d89b706ee004406b8a1b079a311452a4011901a004c0088043002a2024002800300ce00645208a5913a62b24123887d08bd006600a80671062004404c8809000a03440018043002600644ed89d1159238d44e792cd1355006600a80671062004404c8809000a0344001801900260dbc032891314922b2471a8a37137e011408081271bb634ec06284bd06de0c9424e8ef5031208fc2c84065803220240028003064a004c008880d00ca00540338831101a2b2471a809f138245d44d9409f848e00641b784d680cf02640218013101a027c0338a73278e45c204fc0110026010c00c83370391019e404800500ce18ec18f406781322024002880d002203440338007194e1dd45558a38802b)) (q (ReplayFast.packedGroup 6 0x274008801519de012427a8c9d03d24de411d89eb1d4636ec59089f480871d4403f4023802a019402180130022012401680d70dae008c00280f5262e1f2c9b1921700fa23dc4f38a171362124c0678ca50b5e33f448886490c3e0f3c0d3407d8022035c0168049002633bc02180650dae008c002931700324d9490b80f526c601f447789e9135a2fa407f864d0c921a4c34a821280fb004406b802d0092004c02180650dae008c00293170032485c07a93631e02213c56285330095008e00880d700ca004c001802280ef001411e826e80cb00640168015047a20ec5a4405d80020012021c013005a004406b826f0086006401684fe8087004436b802d0026035c137931700ba010c092833926c50176009802d0022035c13793170f961b5c677871c80870044016801301ae1b5c67780fb0096407490b86eb1fd500a638980828033004406b8013005a09bc01780050006004406b80130032008e00089ea803307a4008802f000a03bc00980490022035c00084f4802b00b40328013805a004406b8029002600bc0028019000601da009c015074235dc00a8029009200b400c80fb0096004c31b8a49173e28b45818a411bfa302a009c029003203ec009801101ae008c4c880a4804700a400c80fb009600540698c9700910066a078015803200a402e839f002a010c0118b47015d010e00a80190022035c0178b2d062a001403e811480472c9c00c4015803201740118005005e0052011c02900320174028932b0026001a00cc02900ba008c00c8042804702540028003002600a4024802d0022035c422883b013e02d45a6836b0dae0cb41b08023048e316c4d540b58052010a04fc029005a004472440958022035c1968e950026201c02e8029005e4b9c1248049005a1b5c87a8361004603947248043048e0d9c4d589cf0c6a2fa202ec09500ba00a41cf940b164608b407d90b1013d025602e8095005e2aac05a409583b6017602e802914fa004c17a80290026061a02ec013012a012c02e859500523444063409580260be202ec61b002600a4008805d073e502c6568b0321050176014801300ba27644ee80951d91017600886d71d2a004474480d68027004c02e8805016b00140938003269102be07d804b009200b4057868b0c6e0c0c4da8a4d03a2043a057c04901f6012c345802d015e0c1435940af949a4a2435d409f805a004408b80d68027004ca05805d00522aac04f8095805e004436b802d000a035c1968e950092231456b8094813f201440580ae8027201400940158022035c028802900924cac429852110aa1e7400a847305dd0056024802d0022035c34786930d2a131c8768903022226da009c0150026319405a40158026004406b8029169a0dac1cf86d70722202c00a804a80270174016883b013e2d1c002805d005a004c00880d7000a00a401680d100ba014405a932b0092036420e88c7065a1efc2b78ce11ef6239c2a38855098211cc2e987ab0f5a04142d340d989b6288a05ac02900ba010e00886d71d2a010a04fc01100520dac1cf80190dae010a02ec02d0022035c02e86af1016045c02e8029164e1abc9be8049005e034c04f8a490f3a02d204fc011009200a402e937d164e202c01780d300961a2c31b8ca724f10176014805d10e24de406c802f01e22e7c04f40f1a80e207c937409f80962c0c04f40d9809200a4438804b0d164de41d080050ffe000c2fc860505c5027e024868b01a6477c97d8637119e3bfa02ec01101ae00b4014805d000a000ca07807781f628641868b5680bb0044014807701ae00b41d08049005e503c06980fb00962c0c6f78c3900ba19f431b8ca711c6318c35e927901ee030c0e0860d028101de01683a1005232ec078807680bb4e2c524402981b20ad404f80d9005e00a407a8b9f0332201c02e80e58092012c345802d016a18dc6fa8305202902d605a8a4c810721b431c862880bb004440285eb02d100a604f80d9005e012401480d3144e39540cc81d11476020c11e805d13be0114403804b0d16405431a8280810700a406c802f013e034c0cc8a4d0092201c359804a8053027c06c80490022035c072812b26fa4c5c041880b009602d431b8028816b28645168fcf13a100a63458595194e1bf461c80291ab628d40a881648107201c6b080b5010504ae06c812b100e012c04f802f03320394024802d24be1a2c087830503a218dc4da412b900a0362072c0d9100a036404f823d005e503c0cc8049005a201c025868b17c2020c2ba87cd0d1a44d204fc09f143603640178a5d01ca274c024812b136e4df451782e51f9d04ae50d8049005e2974008857301ad04463c3837703a20bfc44a8c4481ff0ddc0e88ef50d8214bc17f8c450ada2252072c09f01b200bc593880521c5036604f8049005a001400180e501b22904068940f01fe0bbc52e40d981b2044200ac005009218ec00a4127800a000c016801101ae474c4a44111800a000c016801101ae20ec3fc8b4900fa4e02072d37d01ca03fc0cc40e5800a000c04f802d14822c3407f883a813f00b400880d7013e03940888117800a0c3408ac003270104462e3809f005a00bc0728b0300960b842e3809f0222039458180490d1e35d404f811509c6171c00880d701ca012c58180490d1e1c643f5863711c62e040818c3908ea2b1208ac09f0222) (ReplayFast.packedGroup 6 0x6600a803d0026008c001864f18ae00141cd8b4701a24b3400c403d8026008c001864f18ae00141cd8b4701a200f400a8019008a1d1c0178a5d120629542ba8e5d209a089200cc019005e004c01180030c9e0e6c00a8e551376149c03140198032000a01ec0130046000c1cd803d00ba018e79687fe80bb00f40178e550026008c001864f002a503c29389ba807b005400980230006193c03189d7005e277c2ba88eb09c64f4401e87e300921e7458d871f00ba1f34161800505b21a1a031c03d0046000c1ab806500c6010e01180130086000a033c023000600bc1ab853280cb008c009800306ae00bc32780150b3613040258807005a2c62031c02f00ba42a201ec03d0026008c001839b00ba2d1c01780030046274c1ab90a880bb004c62b80228093004c01180030c9e0e6c0248807104e2d346f740498026008c001864f073600145a380d0807b00542e380130046000c327903f1816012c06880ba805f004c5858022805b040464740038046004c024801300462c2c0118013005a000c00a84e31c9e379a001c0130046004406b803d1faa488400189b5005e2744999832d042e0dec1b1402f807a000c04c40238022017401e8023000600bc009883300f10176009801101ae0194011805c805f008c017805d800a000c0334059845626ea011c0590026008c0f493a30ae20174002402380c600bc0028023043a001a031c01100c64802039cd051041018e011801509c60164009801100c601dc40388050d9a01cc02590e70ee6296c67489c080ef0314031c0230022018c53f880503d9018e3ba802300b2004c002803d100e1b340408a7080b3008c00a84e30026004406b85eb1a1a050c03b80230022035c00a84e3002617ac6868143102609bc00985eb1a1a058a011c023002a138c009801101ae025c02c883100c613fc137406380260164413800500462b0c00a84e3012e017606880230022035c00089ed135a159c6ed40598026008c00a84e316a62d240e6402380b2004c41887f90026008c07d80591542004406b85fd04dd0166011880b0046016407d8571002501660118059100e0014008812880b3008c4038005002a138c00880d700b206fc4c040598046004c35a80fb00222b0c27f82d48047008c02c805d13d6004c0318067000a00bc9d1880513a2005427192e7049232a4524406780ce27aa031c6b50022035c88b8805050e001202ec05d00b2012c00a801101ae018c0028f5313da27d4426904080c7004406b842500ba012c02c868b002a138c009802f0d9a1c6c41f93a30f85017602c86b50bd6012c009801101ae017436680051ea62da4762405d8022016435a804b0bd60054271801301ae114c26580f716d201740028f531d89017600880d700262cc41b58e7280b3008c02c805d148a006400880d7084a17ac96a89f1002a138c4dd845306e24014265405d8be2008c02e8063002620cc00887c500f32d4c8c9406380462bf4526405d802620cc5a440598096005402c807913da213434b8ed080b3018c00a89f114e6295453a84c100b21e6400880d714ee00bc02e405994e600542718013087621cc39f805913ad018e025801300c601e44f6884d26e21a5c60c89ac80c7004406b89f1100a0172011c01300060014413803d0022066c06b40158022035c0118063002a28b4001803d000a004c032d3a304dd018e0098015004628b4024c003005b315c0024023802a004c00880d700462b740168063161609ba016c01101ae004c70383a5274632b40028003136a085c240816f13d5008e00a8023005a00140018a47002a000c00880d7002600044f5839b017234fa016c0130022035c48293a318ae09ba011c02d0092008c0d480fb1606031a024c02d01f62c0c00880d7005e00140018847187100b6009801101ae17d401690371a2633ac137402d802617d400880d7004602f4465825c804700140018d50802b008c00a8a2f002600b4021c39b168d00b600880d713d2004c016882700b900b600880d713d200b400a8a2f00262d341d2800a805b005451780130022035c01e8fd500590056009801101ae00540118a33007a193c016c00113d1008e009801115922aac5868941104e0e941cd81ec802b005400ccac300250056009801101ae005400c8ac90c02008c403880515562cc41b584250096004406b832d0d6a171c344931b19d24372011c01315922aac002801101ae4be4080820b1ce5006600a89cf136604041bd80110235005600880d7065a1a3c0098aa1074a25044d98a3b11f604042bd804b100e00142128c8f1de6173c2cf859d0d6e338443c88b30eda09340fb84c9078201ec0aa40138086008c50d80151362040400989e70022120406b40158086005400c81e91431006602480230086286c00880d7005a006451380150026279c9bc8a170aea131c3608f8f0dae046447b8cef0b2637ec34882a10f7217bc1e7829d0771010e032836d002600446778c9d0476010c06b83c708320054011802d022623c403e4043809201941b6801101ae0f1c20c801504c2004c67787eb0d1e39cc5c0810502063274000800f077200140fb88070096166c021407d8022035c1d48291041231ba032c015004600640098049005a27e404e806527624de44f481e90aea27ac0018005100e1aec31b804a80cb004c01189ed005a)))) (q (q (q (ReplayFast.packedGroup 6 0x35606a82af014e076a06ac0af1f2a02e202dc7c5016a0354164805a83af0b7c15f800c81ab02bc0f38c44814f02bc00980b9013a02d400a87830f0207ac40a86510a9621ac05381d103ce0792053c05f03ae019c5558813010202bc2d28b3b0e221c3c5e384a5059a222c11080a701aa1cca0f5c015015e004c02f81d71812019a0ebc8130102075a0f4caab00f9079e08c802283af2aac59381d681af035c40b41d78e222cec0eb41e581b211020edc80900fd075e117888a83a71de4163405787d6218c14c900d09461c3a02ac105063e0414404801300be015404e807f017218ec3c1832500ce0cc419787e7016a1a2c6aa816b00ad015600981050fce017c05c80711012015403f40138dfe0064009814c819720ac1f881cf1f1220843da84c28027027437f80190196004a0e7c82b1aad032e37680cb187102ce153824d03fd004e37f80191012041437f81c300260064415809d039e208431a8809055e01bc063877f0efa1bb405c80b5084a02cc0e987e90ed6075a059c4250165073e40482af00de0f142008067064e1dfc3be86ed016a10943f485a1077615f41dc40138dfe0064009806e839b019c0898c7080271bfc00c80710026053640482ae802702bc20e80b9013a1dfc3be80b5002602ce34587a70f521d943b1814d0c7a151c2d3814f0c5a1f9c1e0401381661bfc00c8819015e10741d980b90d1602743bf877d0ee61bb405a80130ede074c15282a70c7a020c2ae83b7076a228c0e681cf00fa405c0328c4503a20e349504013815e107405c868b013a1dfc37680b50ed6075c6ad80130c420f0419a8333023d004e05c868b015e10740eb83b30c4e004c3f440b3815e027437f81c300321dfc3be86ed017202d440480c700de0abc20e80b3104218d40a681d30ed630e40ebc7e70c460f020e9c76f0c4a0a9c2d08028829b1e9c3d487630c52053c0a687c6816702bc40482af00de031c05c83c5103a0734006841d0efe1df405a81d70a7e074c3b280b30e11074e3bf80b50efa10740eb855d11461dcc37681d300fa405c25380650a2231140e8876f071a110c152830a83af356c0a68d4a83a71dfc37681cf0fce0cd4199811f0ede0edc31641cf8efa1dfc2a585470dda0ee41dd876b054a0a9c0a787130356169c24484b708f5073605782af083a1dfc3be86ed016a019c19381c90b0a457a0e4c41d064e0ee48af851d054e16843894013855e0ccc00941c58eae277c3ad8a3a8387027404a877300bd067e20d814f077a0eec21f844105720a9c3f383350386067c08f862c808b146c5838331023e01120dfd2af052a04420dbc37906ea02ea0d4c07100f202e431b8c6c808b1f9c022402f8ca200ba0d3c61b0cfd069630d881080974724025415f82be012a0cdc66700950666334804a82b7056c02541938d5a012a0c8c6a500950636351804a83131a8402541878cc2012a0c2c65d0095060e32d804a820f201c083417f8c762d5a034c0690a5903268e3805e816f17ec05b4025804a03220bbc3650a0d009e013821082eb2acc04a416f8d52195a0b3d42d00cd0596955807c82c7469c02f4155a55201c20a5caa300cd050e23e84fa8217042c057412f9be602ea096c49f1d9904ae319804a82531f6c3eb83110101049e43794748007000c79b41258006081a08dc00304fd045e00181fa822b000c30a4113800650c2088c00310d1043e00190ee820f000c0bb410580060b12081c00319c903fe00182ba81f7000c69940f58006041a078c0031b9103be001945681cb000c98440d98006495a06bc0032515034e001924681a3000c8b640cf8006467a063c00317b90316001860e817b000c1d840bb8006278205cc00314f102d6001891e815f000c51440a5800620f204fc0030c2502760018a908133000c1d6409780060eba04ac00315290206001883880ff000c54c407d800628f203dc0030c2d01e60018a5e80ef000c30c40718006293a033c00313f5019600189c480c7000c545405f80062a0a02cc00314f22a6402c868b009101660018a4f0c962d5c15787c500e20c7a024c80b00950116312862b034a3afa021c9fd0c7627c2017c1cf0d7900b604388ad09761702008c0112179008e001907728e628a200cc003220d005600188588027000c48f8a13152205440a6811e8023401c2a082d719a242ec8059056800b000c60c8a5e8007004c0018011100a001400c804b0046503c021864f00b200b40178011100a012400280190096005431d8ce9194e3952016c02f0026000c00888050046193c00280190096010c00a8a5500be2972008c023005a31940168011005e43640118003281e00bc009864f0736079a016c011005e443400940118032004402288108033008c0018011281e010c009864f01ae00644dd8a5500ce3dc44eb4019901600bc021802d14ba395401180030032012417c835717662374318402d802a15d401180030032503c021880b05f20d5c5d98631096a36a43ac89d3005a26aa00cc01900c6012a00cc019005e2a240328a7d00ee001440290f080ef00640328a7d005e2592032c0190086296400980230006193c5398015005e2a2402280050c7631aa031c0190086296401180030022035ca0789bf00c60d5c7b889da80c700640178807243a001202ecf510ee1011600180230026209c01ec40105bd) (ReplayFast.packedGroup 6 0x411c2dd944f1aaa0c5ca12805308d604fc04b40558aaa077404688350dc61ba476d85d10fa60c6484685c90e59011e004800d095a0e3c03f802787fa019c1f68001055d00360098009003203ec0e1866d03fa20240378105001a04cc01d85891c8e01e42f383290b7a4a542af823916561edc671400d80de07f400680258bce17fc00ec07919e60192006c66d105216fc061801d01d601a4006401d878a0732009c0090bf62aac00c81c3105219b40fe858b0b7e063c05b82cf0fc1002e6af8eb48013004c02f800b00ce2ecc004401b803a1c3a004c09d001201c401282af004e02e400d8015012a179403f80c700de165403780b50a3a041a00dc013001201c402d8025004e017c00d870f090a0154023870f17722c940d287cf0c6213540a18bf7014e064c025812a80ab017c3878485004e3b1c037404798da01e2013c0b90c9618dc037807e804b002403880b901320184009805f0e1e121400485ab00e1002e02d8013013a0154004801b00160abc038809901720094345831e804b01dc03880b91dda1fa437d8061066e02ec03880b91826019415581110f9e01f402393d50b562b4c2d686bb09da009c01284eb0d3901de03880b901aa018632581da8017006c005404780be1494892401b8026017c00480710172027405a8b2700ce006c00a809500fe1de43bb8047015e2024063806f055e18dc1e381c8808f006c00a807f029a027400d80950026002402d801500fe018402f871104121c3c2428dc1177e1ddc3bc8b2700ce01c402a80b51e2e152c42880771c5e024405a854b10a2025413080b900ca011c1d1948f009a01f42ba84f1096a4cba03bc20900e2098405c8e2f008e01c4104805f1c5e01942428cf704760a141b480f7016601dc03e40b3893e4e4c052c1df04a501de04a857501ea13e2030c809084a0aba00dc01300be016c059800900e2015404e80cf003601e4087805f164e019c05c80b500c201fc325853a80c31c3c0e78f890f6a3ad4282806f0c6e0c8a00dc41700e202e421282af01961c3c388880900fe192c00d8d43093e0fb4052401b84aa020c5dc801706322c9c0308283050a034426c8d8b00ee33ec0ec810d07de006c09e40d181e6321c1e140cb81722bec065807f0c962b5418f40cf80be020c593806700e202e4067864b01a2035605c80b500f2043c29d40d18172192c18c805f164e019c5dc80170f06098405a8817078a0f4c1f282af0f2610c44448cfb00ca0dc471781f106c1033e18c805f00fe073c7c4882b0e1e224c3da806f090a050c6c581a88167016c009805f001202cc6c382f7015e017c59380670e321f4406c811304c610fc03f83c5078e208425982ae8167004c02f800900b6015405987e101021c44104805f015e2c9c033811306820f1c0a640b380be2c9c3878143022603646b440838f6e095c187872d0fb6050c387405b80aa0024059831f0026017c02a80090106018c03880b9013a016c03f864b164e033a059c09d022e018a041c083055e027403186f3001201c402a87e90133165418f40838176027403186f3001201c402a80b9016a39b4212824700de01fc3258b07102e342c1b083d704e6145c059861e80b739b403740098026017c04e805b001201fc00a8083055e0264031807f01aa2c9c06840d58176342c3a381e881330abc03f8b3b0132022c068c00100cd026638882af0132089c137409996760abc04c807904de35548298ddd21860dac7f7806481332aac5dc8eb5176a18c413780a706363552041c00900fe005402d801300be01540418aab16761c441f68bb501322ee412c8eb5014a0344388942504064fb403681590785034631880a7011a03cc03083c2814f2dc40949096814b3704a278bbf04f102665da8b3b07da2aac04c8dc10632513c5df8d3902ba038c1259081082e10c407b82a30c5d02663878711155602648a6840f0c61026604887b50b921caa041c0090026015404e8003063e018c379807f00be02e458386f50b36168c03c808301762aac6d3807c8107018c379877500be02d459380671b72145c3c985cd111a07bc6e08bb50132029404180650e1e17b406f84ad0b7e39dc84040a584c201f43af8b10813318ec3458063016a4754975842700ca0d3403e40838c761a2c03180b50699002640480088053329c03e400980b60274009805f01720abc01980950bca01bc34580090eee1de4083876b00510026009805f013a016c01985e5012a1de404c84ad090a0abc03780f501721a2c555807d016a00242d086f90a32029405d8dc100da05ac23d810703a612dc04182a5029e15fa052c0b9155601f405a85190df21684004868b0aea1de472e847b096e020c6ad814f0afe074a04cc70f00bd00a605a8029020d016e009805f0172029c03f805b00ca0264031806f10120abc05284070cea19dc033944f001502960528f6900f90296480817b00f1026602d8065014e01fc009805f00aa027440480a51556034433a8677289e1c3c02985bb0b6a02647e14029854e00a2068c06f018e02bc15780a500ce0f1c20e8aab02260ee4068902d054e03540bdc5ed0419035603e80b9016a01e469d8ebd0e250296555888f01d605ec203838904e2089c1188e7080b7029c03f801300be02e406a80671012101c0eb82af014a079c057841d03a211041e58c9900b5)) (q (ReplayFast.packedGroup 6 0x25c98189fc812f0c6483489f11056313423586350382028c037400986e6044c00489fd11f2044c415811106323e246b5853d02ca319c3878162801305541b98009260627c2004c15506e6005408981bf106a078c04689fd04da205c31a800904b2432c3f68373022600c40b2883502221d0c3a78d5713ea058c5b8870f289e056c0c8847f025502460268d7f10c2090c8ea84cf0259020e00b8b71010604a459d858c808320b496383130081023641a88f907e219c42c4910f1a323d2413e4061880a4e4a02dd3dd272501561a3831905e204d43da80be80970c640488581033a04d2023c1d916e101163c2816280634abc0888113037e2f544aa88b1068d0066a3280191096059200cc0190aae05542b286b5187a00c408892af009a05541b58c690d1e153c360863503824dac0954019a8ca006401acc7902c500c61b985c701ee4184775402b809a127c0528108804f0134a4784851b7612d42848019011e156405040198d6a3d3200ad2af00ce0dc4032400f809603cc0d2400d906a162c6a187e1006a00ea004c583031a1b92001c003063e000c0ed800d00e2165400183b30012027405a80150f06190400c80470a2e21e400781dd0aaa0112007c09d001a000c1d980710b2a001c00a87830c82003c02380b50a2e21e400c800900aa15540cb851b004e019401580790d2e189c31281530ece00c2015c16f0aa9009e03880b5004e00ac03e4027906a162c3f083170aaa0464013843107da01b42328159012e409c67a824a80ab02741d985950c8202d4022c04500c5011e00c80150012003c00680710c821654001816b008e0154036805b0b120274031883501761f843eb83112126005c2b185610b3205dc9d7807c80b7016c038405580e21654035831700aa016e0f18065019a16b40384055906a4b5c380404782d600540048019106a000c2aa81dd008e06c403640478032002400a8007001e009e2aa81dd011a20d4388870f1a86172425185990ba239c200cc00f001a01c404e800700060ecc05781b701b202bc32087830b2a02d440b83e10e1e145c28d848510f216c4054811f1f49003e0078079002a001c00680710c82000c0048019164e020c5dc801701ae20d418c81dd18022fca00cc015000e003403886410b2a000c1d98009013a018c00c88350632007c600870107da498c03081e11fc900663c180b5015e205c1f0851710f20112007c007001a027434b80710c8216545938067064a3a2a001c09d008e01fc3c08783020a0abc0068071016a1094009804700fe006408282af001a027400187e90df21bec3b4842500e202d41e083b902e220543878517090a173405585b08007011c03f8019001e00240138835020a0034038859300f20624001805b0e1e02641df91bf00a902660c4805b020a11fc02a406987fa16247e2405580c606241578425106a1c4403481e300ca02640c28c010256115422d934500aa0d540334099884a513c03bc8cd017501a641a859900da0c5c99487d905e61c0202dc8350e1e15ac2aa81dd0b32513c3e784ae8007002400680710b2601e40c487e3008e01fc00c800f004e0414157809d016a05ac0c38dd70a2e162c30f80030e1e155423f815b0255000e04e82a7084a000c02d812b02920f0202dc5110edd0156157814916d5011e157842500de04140068071013a02d4023801305923de2023c00d00e201bc2ca853702e5009e157801500fe0034038806f013a025408280b5084a1ddc3bc80138b2a3bb43f486fb0ed21c4c1e0400f801e019c1578013000201fa009c06f001a01c42ca82af001e019c70982af015e003c03383c70832041404e87690771003e082800d00e2003c00c80fb1fd601ba007c711055e02bc20c8105001a01c400486b5013a02d411680bb036e003c04a87790eee0c1c1b0823f1dda4ddc4a28179088a1a0c29f88830b9a03e40ea400f845a02ec157800f01ca02ba007c0af045a06dc113822f055e00340388009040a01fc1e6801b001e01f46a1806d01c22abc07b9081102e19040af400f855e08b40048205003602bc03f83cd036e089c00780dd002500960c485de80272abc07b9081029234f2007c4e3001208b405781b7055e0034032800f0f9e01e40808aae801f081405e841100ca1c3c23f80af036e0abc20c810517ee0d8c0808079034a0624095400d8012003401380af001e2cec3888b27176a414c11381b7010e0d0c08d908900f2402c0328101055e0414623400f80120034013800f002601fc057806702260c947418c60802707f4404806f004a3eac2058710801f009c057800d0012005403f8047001e20240b4400f801a009c00a807f0012027404a80d9015e011c37f801300fa02d40338113064a32146178fab0186202403780f5055e0f1c8af8dc70772003c1a4819f01620a9c16d82dc808f179c2ff807900ca313c0a64027801a0024013801500fe19b459d803a804f0034387800d00260024256838f00fe011c013807d0bfe01942f380790b6a16e42568055062e01b40f081950202016c2aa88e302b5015641a8d5f0fc21b6c233846b04b20dac7f782ae808f00340048013008e015402d807c80c320d409d83191aae014438082f10525016e256883500b60c646ab944f0e020bcc6cb405b80c602749d780ba80ab12b425288350e2215540ee80550cde) (ReplayFast.packedGroup 6 0x202020c00b00fd00f60058a2a8077002c4e34039801628fa01bc00b150900d600589e280671e4413a40318bce36643d7884927fe322484b82391f06177a015c035000d009e00387af1fb9005e41a80170b1604e200bc5fb051646ec0278b71018235241888016801b0124003400b8016023c013882d00760034050802b011e009c416803b007a003404c8805013a1004404810500de01c42ca8b0700c6019467880790ad600c402186728063023c0138ff100750036047803b0802009c015800d1fe219cc18b822f023a010200dc01b0b1d00ae4028003004e00ac037808f0016026445d80330062291c4de89d9072616546788a5700aa1fca018c08f004e00ac4028099101222ec037800b1bb23abc018402b8056009c01b80990072002c0478133014a1fca01cc08f0cda20b400583c9007217ec8dd4055a0ca15ac1e44037900a02cc4028003006e01ba01cd06507922dc42c581a2806f002c01b89d913ba27244e886ed059500de004805b13e629fc13b8027001610940b08a7d006e00e402a4037804e002c02789bd0fda0f242c58cf9006e295a02dc0091d5d00e6047882d0516162c1444027900a000c01c803b013230d40134039900a000c037800b00723a7c4eb89d11d6e2b1201cc809100a01bc0058e9f13b200c64ee89d102da272a013c08f080220ac7da8896801702c40058039004d002e40480b1004e023c00f803100a20184004800b0056016c52b8cc9145d0186047882b08022cf413d81c703ba3464683405b80de1a5c2cd88050162009c0188cef0fd247a43768e5e806300c404740278162009c01dc0090fe200aa013c08f105610041cb8b3d04f620240d78027011e0c644158d6b00b623e40394033811e10040fe400b811e02c44158319011200ec4028f890072002c02d80330185002e047882b001500ce0588089007600e40478f8910560c646af8d5700662dc46e08eb500c202f201cc08f105600e2044c08f105610041cb827b167a20240d7882106a608a4339818b007e009a01dc08f016220ac01d805b011102fea2387ec807702fc01d80b101122014061c08f063220ac6b588f91aae1c04410909305e650da044c8050076022205fc03b0162023c00f88050113000ca238088817b2f6c76d8102807700ec0588003011e20ac5fe40b38132000a058c099005502b61cc81df01ce051a055c4a502bd0266055803b011e055c04c80968157460c04cc09919da023c054c03b02ae1382052d2a5025d02861cc81e30395026601d808f080232d204bc1c50fd900f601e808e81272aa450c40919442314c511408f900a000c554810a811b039405d408980121fba041ccf300f101561e487f48097099c036404586f2249c5104043845e010638a900f06b100ee00487f0806b212461b8d23182d00c60f18041011a0a52013c82b0892443c21c882109863462004c009004e00ae4028002804f002403f806700020abc004801480330abc00ac80d0005004e0248002801300640b28055004e00641b9801313ca00ac01d8009078a044400a811306d60c64018825919f62dc400b808304ae3f6c0498088806304440898319009600ea013c009078a044400a811306d6097c1b9801313ca00ac0d689fc80330dcc088802b13fa00ec00a811306d6010ca32801913e2024402240198226044400a803b0086519400c8155155600d200cc373002a044401d82ab13da4184089804328ca00ac4fe836b0c961e140b1802718d9004e0888373005627f401d801500620554009808f02ca013415589ed012e27c432580190302303c636409780260262048c1e30c120242047c01300ab212ca324013822200ec00a8113008605940098c6702c5004e01d8113002a0dcc088802b13fa00c40aa8009078a0dac18c90690086059402a804b07aa0cb421288ef010633ec10781b50e1e3ad423f8c17199a045426c878117ee004c095405593e2192c4f687ed0302139c636404b8f6a351c3ed4043817e023c025403182220ecc015803b00120f1400a811306d6010c02a8163014200c202ac31920d22cec5558bb50e1e513c5df81df01d2118488780830372048c2da8140808751941b9884b02ca2aac021402b8226044400a8009078a0dcc1b5802b012e27e2021c1670fd900ae3e2802a80770dcc4fa803b154e519201dc37313ea00241e280150222044c1b583190fda1d0c39b816502c6013402a93dd026a520c3ed81df0b0e01b2018cc6702c900260048373002a044408987ed008600ec0b181670e9e00c40b2403b8bfe2ed45df803b01be27f419e85be8143013430180c1017d010e1b989f1014227f43f6800911de044413088170086194418f804919de279408a8007084a34f43c9851715560ee4448887902ca0a9415381a10e86094477940a186e623bc03788051012045467789e51d86109469e83b9029e054414f82a70159016e02a8d56807719b42ff85bd095a00ea004c3730012519405089fd0057212c0b287ed002a0444026837302260dac0a5816700b60aac9ee824300c2077c4f6870f093e00ac06d80f7219e238c0cc819480b751941b980150222044c3aa816700b60592050c155102e19041b988130012012486d4099802a044c0f1811106e651941b5884b02ca18243f6814b0122059a004c15502220dcc00a811306d60c64004906913e2))) (q (q (ReplayFast.packedGroup 6 0x460078003101a00440098023001e007c015d02b00e1008e00782af0046003c057801101420232011c00f00222aac00980630046003c03c86970b36302c03e4023801e0abc008808f00ca003c00880a101760dec7c080628023003c00a800f00220abc015800f011a02ba008c00f003e0044038802b015e0abc02a83cd04da0122008c00f002600cc007801300560154008808500ca1d8403185e700ce008c017807d001e0104031805f0e7202bc157841d0dd603fc58d85a30b42029a017c00f0082007c08280af055e10741e680b7056e013c1b0824d0dea0222008c00f005602bc02a806300b2004400780bb01ca0aba008c00f01720044007801f00ca02bc62d82ae8023003c00f8041055e02bc05c817f083a0f3402f808100fa1e3c0088079021e1304820802f191e1f9c3c880bd077500ae0078015001e004c01c800f002600ac019c0790b3603fa015c00f006601fc03282af00c6041421280770056012a019c00f00be01bc406800f002600cc01cc0710b2a03fa019c00f055e004c03180330176041407f92290b36019403c8051000201142a0805a8067007c020800f055e017c00980b90c7610ec0318261020a03fc21285a30b421e3c6708791006614fc45285cd049a37b41b480390242028a037c00f00de007a02ac00f0005004e00780128083003c05a401f8082003e007801f00a9003e00f91830142003a01ec03d0131022e2f38067051d000685e8000810304c4000407f8136000203ad087000101a667a800080cf35340004057a2de0002029c3fd000101468038000808f430c0004045a0aa000201fcbb3000100f60768000807703ac000403980fe0e5201bc355000100d6117800080570e5c00040218732000200fc0210142007ca2440278002060c9034021801e007c01e87f0801f001c406800e803f000400f839900ae003a00fc0a9003e029401c401f800200fc01b8001007e1fb401a9446801f1fc400f925300022c9c3f8801f007a003c0ba802102ea1d24a2840218f0a032200fc01f0fe23764007801f014a025a00fc0a1001e1384000800f02ae33b2007c0010fe2003c9298b270fe2003c033802124a6008c00f8044804300043f8800f24a6019c0108b270089008600087f124a600f4011837f0f8a0aac0988b27174e4bdc02486ab0125003e00080670fe20dac00780271bb2055c015809b03c600ec0268bb300421ed45b880470b122f9c38780d3094606ec06e82bc808f00040f181b300da13a407382bc804320d46198021000100ee00087f1004e0142015c001004e1fc46ec815700a6019c1b5800f0056031405687ed079201345d9806d0e1e2ffc25180dd0532051c0238456805700043f8836b00722ecc59d83fd0155009e00780670fe20dac0158069007602840134069800220d418c803f01360a5412f83fd0b121f649ba8b71037a034a015c067014200ac01b80358162001a015c00100ce028400787f106d6055c01d802b013e01a43d7803480d31fc4003803a806b00d418c85030e5100d60008319186e2cdca1582b11ba20864285402b800202841198006801f00043f8836b005637640ab8053006a003c41a81e30be601d2007c0010fe200ac6ec815700ce01a404780b300c2003a034c0010fe200ac028cdd902ae00e61e487ec806b0df401a402b8002019c18c8039005620d42b58051038e1f82015c7f1007200ec03380a1063200ac3f880390076019c05082148073019c3f8836b00d2000401f80a1010200de01b8c670071020600080a1063200fc015406780021fc40339253164e0202042c17d000100f61bc803c81031fc41bc809080230044000403b86fe00ea03ac145021a01d4188846b078a0ff419e885c8097000418c88350bce353402580810522443c04281dd0716022a034c001052a097c03481bd08720ff42c4847880d30004034825e80cf00043f880bf1bb2055c03387ec817f0004593812702ae02fa05ec57927ad010e021888a813b057c840813702564f9c43d81bb27f9021e00084ad07fa129407685b9010e01b4113913b06a6117422d8e8c803700041cc85ff0bed003e000870f08fe2ecc0508bb90c621f3c00d8eb50016003c0c9812a80f7000459d83fd009a01b40768cf5164e02740cd85c306aa16fc252839902be01ec84085d90c6102ce0268be304d1022632386450a7e022403940b18f5e0c647ee8c370fb6348c424403184660002016c001006200b433583fc805b00043d788350bce00c4823831708ee44ec3638cb7005900c601887af0bce16f47a082370ee100c618c80311772305c61b858c809b414c000401f8002162c304839d009a255486080c1099e0e0c06e813e802f007c00b40ab976a0a62053c32d1bda0d8c07e84fc814b055c00040a1964e000204ec0990002060c0f083ff01da06542e18cf5015502666aa800080cf019c51b875b13b5023e00083990bda17da044c3350b99012e0008229043e411c025408180020c641cb85e7259609ec5ca85890cd609940ee8bcd0fba2694148407f866e0002039c6450c8e14fc389886705510026020878500bd0006004800080cf1d143a189ce80332c7402440018fe20064000806680df1dec04e400180020102005c00b014d003e005800e80c3002c0d2405b8016069a02cc00b00b101560058124809f002c07840438016) (ReplayFast.packedGroup 4 0x3c00f8041001a000403887c5000a01e447181010d55001600f800f00220004038800d0c82000c7ec80ef1d8d00060078001009a001c04580790016166c01e8697000a4224032400b800200440268007208e2cec036803d1556002c2e184a5007e0272005c011000220340594007800e00040268b3b155602840214007801e0044000804d155601ec003801b01160072003c00f002200045558b3b009a01ec0238065010600440008aab007a2cec0298069014201340368bb90f9e18c475a831b001500060078015001e000403282af0032004c05781050042003c00f80af083a0f3400885e71192001c5ab83b90f5e18d414d805c8027003c0008065002e01e46798012802f006441a80010046018400880170059008e2f38189030600947db854d0dc5008662780788033003c00c80bb01720abc000806500be0414009801f00820dec212836118aa1e3c3c88ce1047e03e429f854b03561c3461c4019803e003c05c82af000201940118c5b015d00060078003101a003c00f80410032009c01080af00be0abc1e68105000201e47238b570dda1bbc378879100e5000600f946f00010036006801e8033003c00a800f003e008405c80af055e0f3400c80068043003c00f807f0172008401d80130c76205c1e280368047003c00880310005)) (q (ReplayFast.packedGroup 2 0x3374057400180120124000800f003e01c432085951c060012000c00f00020014555801b00ca33cc03c808b00d600d403a8057201e021a004c01f0006003c05c80490c761a2c014800f003e0014555802a800f0284002c003001e0022001c001001e0252000c00f00220004026800304d2398440682b08003) (ReplayFast.packedGroup 0 0xaa2034001801f001e0abc00380bb0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471399 : (runProg 6 (evenMask 217) (s2471399,get4 s2471399 0) p2471399).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H1 := by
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
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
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
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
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
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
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
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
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
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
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
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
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
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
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
  intro h27 h44 h54 h58 h59 h63 h64 h91 h116 h122 h125 h191
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u191 := posOk (f:=f) (i:=191) ((endpointIff z 62 (by decide)).mpr h191)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u63 Z3211 63)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u5 := Z3893
  have u69 := Z3894
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u137 := (R Z3403 u207 207)
  have u140 := (R Z3432 u206 206)
  have u145 := (R Z3479 u207 207)
  have u148 := (R Z3508 u206 206)
  have u151 := (R Z3540 u211 211)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u161 := (R Z3623 u207 207)
  have u164 := (R Z3652 u206 206)
  have u167 := (R Z3684 u211 211)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u178 := (R Z3775 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2471399 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3103 u116 116) u123 123),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z821 65),Z4078,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1520,Z2263⟩,⟨⟨(R u71 Z301 71),Z3469,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z978,Z4149,Z978,Z978⟩,(R u65 Z1679 65),Z2380⟩,⟨⟨(R u27 Z484 27),Z3918,(R u27 Z484 27),(R u27 Z484 27)⟩,Z1174,Z1830,(R u54 Z2542 54)⟩,⟨⟨(R u70 Z661 70),Z3992,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1386,Z2043,(R u54 Z2761 54)⟩⟩,⟨⟨⟨Z35,(R (R Z3210 u118 118) u122 122),Z35,Z35⟩,⟨Z875,Z4095,Z875,Z875⟩,(R u27 Z1540 27),Z2285⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3548,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1015,Z1724,Z2409⟩,⟨⟨Z533,Z3934,Z533,Z533⟩,Z1214,(R Z1900 u69 69),(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R u7 Z697 7),Z4008,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1417,(R u57 Z2081 57),(R u63 Z2814 63)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3318,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z902,Z4113,Z902,Z902⟩,(R (R Z1610 u64 64) u160 160),Z2335⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3689,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u6 Z1071 6),Z1754,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨Z576,Z3956,Z576,Z576⟩,(R (R Z1291 u58 58) u154 154),(R u70 Z1949 70),Z2654⟩,⟨⟨Z739,Z4027,Z739,Z739⟩,(R (R Z1454 u61 61) u157 157),(R (R Z2167 u105 105) u122 122),(R Z2856 u127 127)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3384,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z951,Z4130,Z951,Z951⟩,Z1634,Z2359⟩,⟨⟨Z453,Z3900,Z453,Z453⟩,(R u7 Z1127 7),Z1798,Z2483⟩,⟨⟨Z618,Z3972,Z618,Z618⟩,(R (R (R u27 Z1344 27) u59 59) u155 155),(R u71 Z2003 71),Z2700⟩,⟨⟨Z781,Z4045,Z781,Z781⟩,Z1497,(R (R Z2220 u105 105) u123 123),(R (R Z2911 u116 116) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u125 (R u121 Z3138 121) 125),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z845,Z4082,Z845,Z845⟩,Z1526,Z2267⟩,⟨⟨(R u71 Z309 71),Z3491,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z985,Z4154,Z985,Z985⟩,Z1696,Z2384⟩,⟨⟨Z501,Z3922,Z501,Z501⟩,Z1184,(R Z1848 u116 116),(R u54 Z2554 54)⟩,⟨⟨(R u70 Z670 70),Z3996,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1390,Z2051,(R u54 Z2766 54)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3304,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z882,Z4099,Z882,Z882⟩,(R u63 Z1550 63),(R (R Z2300 u61 61) u173 173)⟩,⟨⟨(R u1 Z370 1),Z3603,(R u1 Z370 1),(R u1 Z370 1)⟩,(R Z1027 u5 5),Z1731,Z2415⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3942,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,(R u57 Z1225 57),(R u6 Z1912 6),(R (R (R Z2641 u113 113) u116 116) u123 123)⟩,⟨⟨(R u7 Z706 7),Z4012,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1421,Z2126,(R u63 Z2821 63)⟩⟩,⟨⟨⟨Z163,Z3323,Z163,Z163⟩,⟨(R u27 Z909 27),Z4117,(R u27 Z909 27),(R u27 Z909 27)⟩,Z1616,Z2340⟩,⟨⟨Z431,Z3749,Z431,Z431⟩,(R u54 (R u6 Z1077 6) 54),Z1769,Z2464⟩,⟨⟨Z580,Z3960,Z580,Z580⟩,(R (R Z1295 u58 58) u154 154),(R u7 Z1965 7),Z2658⟩,⟨⟨Z749,Z4032,Z749,Z749⟩,Z1483,Z2183,(R u54 Z2875 54)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3412,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z955,Z4135,Z955,Z955⟩,Z1638,Z2365⟩,⟨⟨Z460,Z3904,Z460,Z460⟩,(R u71 Z1146 71),Z1805,Z2487⟩,⟨⟨(R Z630 u69 69),Z3976,(R Z630 u69 69),(R Z630 u69 69)⟩,(R (R (R u27 Z1348 27) u59 59) u155 155),Z2016,(R u54 Z2707 54)⟩,⟨⟨Z789,Z4051,Z789,Z789⟩,Z1506,Z2251,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R u125 Z3155 125) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z856,Z4086,Z856,Z856⟩,Z1531,Z2271⟩,⟨⟨(R u71 Z313 71),Z3501,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z999 u116 116),Z4159,(R Z999 u116 116),(R Z999 u116 116)⟩,Z1705,Z2389⟩,⟨⟨(R Z521 u91 91),Z3926,(R Z521 u91 91),(R Z521 u91 91)⟩,Z1198,Z1852,(R (R (R (R Z2589 u113 113) u116 116) u118 118) u122 122)⟩,⟨⟨(R u70 Z677 70),Z4000,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1394,Z2061,(R u54 Z2771 54)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3308,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z892,Z4104,Z892,Z892⟩,Z1563,(R u125 Z2310 125)⟩,⟨⟨(R u1 Z379 1),Z3641,(R u1 Z379 1),(R u1 Z379 1)⟩,(R Z1051 u69 69),Z1742,(R Z2433 u127 127)⟩,⟨⟨Z557,Z3946,Z557,Z557⟩,(R u57 (R u27 Z1232 27) 57),(R u54 (R u6 Z1921 6) 54),(R (R Z2645 u116 116) u123 123)⟩,⟨⟨(R u71 Z721 71),Z4019,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1426 u91 91),(R (R Z2142 u58 58) u170 170),Z2835⟩⟩,⟨⟨⟨Z189,Z3353,Z189,Z189⟩,⟨Z921,Z4121,Z921,Z921⟩,Z1624,Z2345⟩,⟨⟨Z440,Z3795,Z440,Z440⟩,(R u70 Z1100 70),Z1777,Z2471⟩,⟨⟨Z599,Z3964,Z599,Z599⟩,Z1312,(R Z1979 u167 167),Z2662⟩,⟨⟨Z758,Z4037,Z758,Z758⟩,Z1487,(R (R (R Z2194 u44 44) u59 59) u171 171),Z2894⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3420,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z964,Z4140,Z964,Z964⟩,(R u1 Z1647 1),Z2369⟩,⟨⟨Z469,Z3908,Z469,Z469⟩,(R u71 Z1155 71),(R (R Z1821 u44 44) u164 164),(R u57 Z2497 57)⟩,⟨⟨(R u6 Z641 6),Z3982,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u27 Z1378 27),Z2023,(R (R Z2749 u113 113) u118 118)⟩,⟨⟨(R u1 Z795 1),Z4055,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1511,Z2255,(R (R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64) u188 188)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u125 Z3187 125),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z866,Z4091,Z866,Z866⟩,(R u27 Z1535 27),Z2275⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3522,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1003 u116 116),Z4165,(R Z1003 u116 116),(R Z1003 u116 116)⟩,Z1718,(R u63 Z2396 63)⟩,⟨⟨Z527,Z3930,Z527,Z527⟩,Z1207,Z1869,Z2594⟩,⟨⟨(R u7 Z688 7),Z4004,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1413,(R u57 Z2074 57),Z2807⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3313 u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z897,Z4108,Z897,Z897⟩,(R (R Z1586 u91 91) u127 127),Z2331⟩,⟨⟨(R Z391 u137 137),Z3661,(R Z391 u137 137),(R Z391 u137 137)⟩,(R u6 Z1060 6),Z1748,Z2450⟩,⟨⟨Z566,Z3952,Z566,Z566⟩,Z1275,(R u70 Z1935 70),Z2650⟩,⟨⟨(R u71 Z729 71),Z4023,(R u71 Z729 71),(R u71 Z729 71)⟩,(R (R Z1450 u61 61) u157 157),Z2158,Z2844⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3376,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z937,Z4126,Z937,Z937⟩,Z1629,Z2354⟩,⟨⟨Z447,Z3854,Z447,Z447⟩,(R u7 Z1116 7),Z1786,Z2475⟩,⟨⟨Z609,Z3968,Z609,Z609⟩,(R (R Z1320 u89 89) u122 122),(R u71 Z1994 71),Z2666⟩,⟨⟨Z771,Z4041,Z771,Z771⟩,Z1492,Z2205,(R (R Z2907 u116 116) u118 118)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3441,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z974 u148 148),Z4144,(R Z974 u148 148),(R Z974 u148 148)⟩,(R u1 Z1659 1),Z2376⟩,⟨⟨(R u27 Z477 27),Z3914,(R u27 Z477 27),(R u27 Z477 27)⟩,Z1167,(R (R Z1825 u44 44) u164 164),(R u57 Z2505 57)⟩,⟨⟨(R u6 Z648 6),Z3988,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u27 Z1382 27),Z2034,(R u54 Z2757 54)⟩,⟨⟨(R u1 Z806 1),Z4059,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1516,Z2259,(R (R (R Z3099 u116 116) u122 122) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z3104 u116 116) u122 122),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z824 65),Z4079,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1522,Z2264⟩,⟨⟨(R u71 Z302 71),Z3470,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z979,Z4150,Z979,Z979⟩,(R (R Z1687 u105 105) u113 113),Z2381⟩,⟨⟨(R u27 Z490 27),Z3919,(R u27 Z490 27),(R u27 Z490 27)⟩,Z1176,Z1832,(R u54 Z2547 54)⟩,⟨⟨(R u70 Z664 70),Z3993,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1387,Z2045,(R u54 Z2762 54)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3301,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z876,Z4096,Z876,Z876⟩,(R u63 (R u27 Z1541 27) 63),Z2294⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3550,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1017,Z1725,Z2410⟩,⟨⟨Z538,Z3935,Z538,Z538⟩,Z1215,(R Z1901 u69 69),(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R u7 Z700 7),Z4009,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1418,(R u57 Z2083 57),(R u63 Z2815 63)⟩⟩,⟨⟨⟨Z141,Z3319,Z141,Z141⟩,⟨(R u27 Z903 27),Z4114,(R u27 Z903 27),(R u27 Z903 27)⟩,(R (R Z1611 u64 64) u160 160),Z2336⟩,⟨⟨Z421,Z3690,Z421,Z421⟩,(R u54 (R u6 Z1073 6) 54),Z1757,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨Z577,Z3957,Z577,Z577⟩,(R (R Z1292 u58 58) u154 154),(R Z1952 u118 118),Z2655⟩,⟨⟨Z742,Z4028,Z742,Z742⟩,(R Z1475 u89 89),(R (R Z2168 u105 105) u122 122),(R Z2858 u127 127)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3385,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z952,Z4132,Z952,Z952⟩,Z1635,Z2360⟩,⟨⟨Z454,Z3901,Z454,Z454⟩,(R Z1132 u151 151),Z1799,Z2484⟩,⟨⟨Z619,Z3973,Z619,Z619⟩,(R (R (R u27 Z1345 27) u59 59) u155 155),(R u71 Z2004 71),(R u54 Z2703 54)⟩,⟨⟨Z784,Z4046,Z784,Z784⟩,Z1499,(R Z2221 u123 123),(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u125 (R u121 Z3148 121) 125),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z847,Z4083,Z847,Z847⟩,Z1528,Z2268⟩,⟨⟨(R u71 Z310 71),Z3495,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z988,Z4155,Z988,Z988⟩,Z1698,(R u63 Z2385 63)⟩,⟨⟨Z504,Z3923,Z504,Z504⟩,Z1186,(R Z1849 u116 116),(R u54 Z2560 54)⟩,⟨⟨(R u70 Z673 70),Z3997,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1391,Z2054,(R u54 Z2767 54)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3305,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z884,Z4100,Z884,Z884⟩,(R u63 (R u27 Z1552 27) 63),(R (R Z2301 u61 61) u173 173)⟩,⟨⟨(R u1 Z373 1),Z3613,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1035,Z1733,Z2419⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3943,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,(R u57 Z1226 57),(R u54 (R u6 Z1915 6) 54),(R (R (R Z2642 u113 113) u116 116) u123 123)⟩,⟨⟨(R u71 Z714 71),Z4015,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1422 u91 91),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u63 Z2823 63)⟩⟩,⟨⟨⟨Z164,Z3325,Z164,Z164⟩,⟨Z911,Z4118,Z911,Z911⟩,Z1619,Z2341⟩,⟨⟨Z433,Z3756,Z433,Z433⟩,(R u70 Z1089 70),Z1773,Z2466⟩,⟨⟨Z584,Z3961,Z584,Z584⟩,Z1306,(R u7 Z1971 7),Z2659⟩,⟨⟨Z751,Z4034,Z751,Z751⟩,Z1484,Z2185,Z2878⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3415,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z957,Z4136,Z957,Z957⟩,Z1639,Z2366⟩,⟨⟨Z463,Z3905,Z463,Z463⟩,(R u71 Z1148 71),Z1811,(R u57 Z2490 57)⟩,⟨⟨Z633,Z3979,Z633,Z633⟩,Z1375,Z2017,(R u54 Z2710 54)⟩,⟨⟨Z790,Z4052,Z790,Z790⟩,Z1508,Z2252,Z3052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3158,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z858,Z4087,Z858,Z858⟩,Z1532,Z2272⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3505,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1000 u116 116),Z4160,(R Z1000 u116 116),(R Z1000 u116 116)⟩,Z1707,(R u63 Z2390 63)⟩,⟨⟨(R Z524 u91 91),Z3927,(R Z524 u91 91),(R Z524 u91 91)⟩,Z1200,Z1854,(R (R (R Z2591 u113 113) u116 116) u122 122)⟩,⟨⟨(R u70 Z679 70),Z4001,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1395,(R u57 Z2067 57),(R u54 Z2776 54)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3309,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z894,Z4105,Z894,Z894⟩,(R (R Z1582 u91 91) u127 127),(R Z2324 u105 105)⟩,⟨⟨(R u1 Z383 1),Z3642,(R u1 Z383 1),(R u1 Z383 1)⟩,(R Z1053 u69 69),Z1744,(R Z2434 u127 127)⟩,⟨⟨Z559,Z3947,Z559,Z559⟩,(R u57 Z1234 57),(R u6 Z1923 6),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u71 Z723 71),Z4020,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1428,(R (R (R Z2143 u44 44) u58 58) u170 170),Z2836⟩⟩,⟨⟨⟨Z190,Z3372,Z190,Z190⟩,⟨Z925,Z4123,Z925,Z925⟩,Z1626,Z2346⟩,⟨⟨Z442,Z3816,Z442,Z442⟩,(R Z1105 u118 118),Z1778,Z2472⟩,⟨⟨(R Z601 u5 5),Z3965,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1317 u89 89) u122 122),(R u71 Z1988 71),Z2663⟩,⟨⟨Z760,Z4038,Z760,Z760⟩,Z1488,(R (R (R Z2195 u44 44) u59 59) u171 171),Z2895⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3422,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z966,Z4141,Z966,Z966⟩,(R u1 Z1649 1),Z2371⟩,⟨⟨Z472,Z3911,Z472,Z472⟩,(R u71 Z1156 71),(R Z1822 u164 164),(R u57 Z2499 57)⟩,⟨⟨(R u6 Z642 6),Z3983,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u27 Z1379 27),Z2025,(R u54 Z2754 54)⟩,⟨⟨(R u1 Z798 1),Z4056,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1512,Z2256,(R (R (R (R Z3076 u44 44) u58 58) u59 59) u188 188)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u125 Z3188 125),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z868,Z4092,Z868,Z868⟩,Z1537,Z2276⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3524,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1004,Z1720,(R u63 Z2398 63)⟩,⟨⟨Z528,Z3931,Z528,Z528⟩,Z1210,(R Z1874 u5 5),Z2610⟩,⟨⟨(R u7 Z691 7),Z4005,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1414,(R u57 Z2076 57),(R u63 Z2808 63)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3314 u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z898,Z4109,Z898,Z898⟩,Z1587,Z2332⟩,⟨⟨(R u65 Z396 65),Z3663,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u6 Z1063 6),Z1749,(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨Z569,Z3953,Z569,Z569⟩,Z1281,(R u70 Z1938 70),Z2651⟩,⟨⟨(R u71 Z730 71),Z4024,(R u71 Z730 71),(R u71 Z730 71)⟩,(R (R Z1451 u61 61) u157 157),Z2161,Z2845⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3378,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z945 u91 91),Z4127,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1630,Z2356⟩,⟨⟨Z448,Z3866,Z448,Z448⟩,(R u7 Z1118 7),Z1789,Z2479⟩,⟨⟨Z610,Z3969,Z610,Z610⟩,(R Z1321 u122 122),(R u71 Z1997 71),Z2667⟩,⟨⟨Z772,Z4042,Z772,Z772⟩,Z1493,Z2214,(R (R Z2908 u116 116) u118 118)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3443,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z975 u148 148),Z4145,(R Z975 u148 148),(R Z975 u148 148)⟩,(R Z1661 u161 161),Z2377⟩,⟨⟨Z478,Z3915,Z478,Z478⟩,Z1168,Z1826,(R u57 Z2506 57)⟩,⟨⟨(R u6 Z650 6),Z3989,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u27 Z1383 27),Z2035,(R u54 Z2758 54)⟩,⟨⟨(R u1 Z808 1),Z4060,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1517,Z2260,(R (R (R Z3100 u116 116) u122 122) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u125 (R u121 Z3136 121) 125),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z830 65),Z4080,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1523,Z2265⟩,⟨⟨(R u71 Z303 71),Z3472,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z980,Z4151,Z980,Z980⟩,Z1693,Z2382⟩,⟨⟨(R u27 Z493 27),Z3920,(R u27 Z493 27),(R u27 Z493 27)⟩,Z1178,Z1836,(R u54 Z2548 54)⟩,⟨⟨(R u70 Z667 70),Z3994,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1388,Z2048,(R u54 Z2764 54)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3302,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z878,Z4097,Z878,Z878⟩,(R u63 (R u27 Z1547 27) 63),(R (R Z2297 u61 61) u173 173)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3582,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1019,Z1727,Z2412⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3936,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,(R u57 (R u27 Z1220 27) 57),Z1905,(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R u7 Z701 7),Z4010,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1419,Z2117,(R u63 Z2817 63)⟩⟩,⟨⟨⟨Z161,Z3320,Z161,Z161⟩,⟨Z905,Z4115,Z905,Z905⟩,(R (R Z1612 u64 64) u160 160),Z2337⟩,⟨⟨Z424,Z3696,Z424,Z424⟩,(R u6 Z1074 6),Z1760,Z2462⟩,⟨⟨Z578,Z3958,Z578,Z578⟩,(R (R Z1293 u58 58) u154 154),Z1958,Z2656⟩,⟨⟨Z745,Z4029,Z745,Z745⟩,Z1481,(R Z2169 u122 122),Z2859⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3386,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z953,Z4133,Z953,Z953⟩,Z1636,Z2361⟩,⟨⟨Z457,Z3902,Z457,Z457⟩,(R u71 Z1142 71),Z1800,Z2485⟩,⟨⟨(R Z627 u69 69),Z3974,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R (R u27 Z1346 27) u59 59) u155 155),Z2011,(R u54 Z2704 54)⟩,⟨⟨Z786,Z4049,Z786,Z786⟩,Z1500,(R (R Z2222 u105 105) u123 123),(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u125 (R u121 Z3149 121) 125),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z849,Z4084,Z849,Z849⟩,Z1529,Z2269⟩,⟨⟨(R u71 Z311 71),Z3498,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z994,Z4156,Z994,Z994⟩,Z1701,Z2387⟩,⟨⟨Z507,Z3924,Z507,Z507⟩,Z1194,(R Z1850 u116 116),(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u70 Z674 70),Z3998,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1392,Z2059,(R u54 Z2768 54)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3306,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z886,Z4102,Z886,Z886⟩,(R u63 (R u27 Z1553 27) 63),(R (R Z2302 u61 61) u173 173)⟩,⟨⟨(R u1 Z376 1),Z3632,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1037,Z1736,Z2421⟩,⟨⟨Z554,Z3944,Z554,Z554⟩,(R u57 (R u27 Z1229 27) 57),(R u6 Z1918 6),(R (R Z2643 u113 113) u116 116)⟩,⟨⟨(R u71 Z717 71),Z4016,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1423 u91 91),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u63 Z2824 63)⟩⟩,⟨⟨⟨Z187,Z3327,Z187,Z187⟩,⟨(R u27 Z913 27),Z4119,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1620,Z2342⟩,⟨⟨Z434,Z3769,Z434,Z434⟩,(R u70 Z1095 70),Z1774,Z2468⟩,⟨⟨Z590,Z3962,Z590,Z590⟩,Z1307,(R u7 Z1973 7),Z2660⟩,⟨⟨Z752,Z4035,Z752,Z752⟩,Z1485,(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R Z2884 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3417,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z958,Z4137,Z958,Z958⟩,Z1640,Z2367⟩,⟨⟨Z466,Z3906,Z466,Z466⟩,(R u71 Z1152 71),Z1812,(R u57 Z2493 57)⟩,⟨⟨(R u6 Z635 6),Z3980,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u27 Z1376 27),Z2019,Z2719⟩,⟨⟨Z791,Z4053,Z791,Z791⟩,Z1509,Z2253,(R (R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64) u188 188)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u54 Z3178 54),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z860,Z4088,Z860,Z860⟩,Z1533,Z2273⟩,⟨⟨Z315,Z3517,Z315,Z315⟩,⟨(R Z1001 u116 116),Z4162,(R Z1001 u116 116),(R Z1001 u116 116)⟩,Z1710,(R u63 Z2392 63)⟩,⟨⟨(R Z525 u91 91),Z3928,(R Z525 u91 91),(R Z525 u91 91)⟩,Z1202,Z1860,(R (R (R Z2592 u113 113) u118 118) u122 122)⟩,⟨⟨Z682,Z4002,Z682,Z682⟩,Z1401,(R u57 Z2070 57),(R u54 Z2779 54)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3310,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z895,Z4106,Z895,Z895⟩,(R (R Z1583 u91 91) u127 127),Z2329⟩,⟨⟨(R u1 Z385 1),Z3644,(R u1 Z385 1),(R u1 Z385 1)⟩,(R Z1055 u69 69),Z1746,Z2435⟩,⟨⟨Z560,Z3948,Z560,Z560⟩,(R u57 Z1235 57),(R u54 (R u6 Z1924 6) 54),Z2648⟩,⟨⟨(R u71 Z726 71),Z4021,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1436,Z2154,Z2838⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3373,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z928,Z4124,Z928,Z928⟩,Z1627,Z2348⟩,⟨⟨Z443,Z3817,Z443,Z443⟩,Z1110,Z1780,Z2473⟩,⟨⟨(R Z602 u5 5),Z3966,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1318 u89 89) u122 122),(R u71 Z1991 71),Z2664⟩,⟨⟨Z761,Z4039,Z761,Z761⟩,Z1490,(R (R Z2196 u59 59) u171 171),Z2905⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3424,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R Z972 u148 148),Z4142,(R Z972 u148 148),(R Z972 u148 148)⟩,(R u1 Z1650 1),Z2372⟩,⟨⟨Z473,Z3912,Z473,Z473⟩,Z1158,(R (R Z1823 u44 44) u164 164),(R u57 Z2502 57)⟩,⟨⟨(R u6 Z644 6),Z3984,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u27 Z1380 27),Z2028,(R u54 Z2755 54)⟩,⟨⟨(R u1 Z802 1),Z4057,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1513,Z2257,(R (R (R (R Z3077 u44 44) u59 59) u64 64) u188 188)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u125 Z3194 125),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z870,Z4093,Z870,Z870⟩,(R u63 Z1538 63),Z2280⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3545,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1006,Z1721,(R u63 Z2399 63)⟩,⟨⟨Z530,Z3932,Z530,Z530⟩,Z1212,(R Z1875 u5 5),(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R u7 Z694 7),Z4006,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1415,(R u57 Z2078 57),(R u63 Z2811 63)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3315 u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z899,Z4110,Z899,Z899⟩,Z1599,Z2333⟩,⟨⟨(R u65 Z399 65),Z3665,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u54 (R u6 Z1067 6) 54),Z1751,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨Z574,Z3954,Z574,Z574⟩,Z1283,(R u70 Z1944 70),Z2652⟩,⟨⟨(R u71 Z732 71),Z4025,(R u71 Z732 71),(R u71 Z732 71)⟩,(R (R Z1452 u61 61) u157 157),(R (R Z2164 u105 105) u122 122),(R Z2853 u127 127)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3380,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z948 u91 91),Z4128,(R Z948 u91 91),(R Z948 u91 91)⟩,Z1631,Z2357⟩,⟨⟨Z450,Z3868,Z450,Z450⟩,(R u7 Z1122 7),Z1794,Z2481⟩,⟨⟨Z612,Z3970,Z612,Z612⟩,(R u27 Z1325 27),(R u71 Z2000 71),Z2671⟩,⟨⟨Z775,Z4043,Z775,Z775⟩,Z1494,(R (R Z2217 u105 105) u123 123),(R Z2909 u118 118)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3445,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z976 u148 148),Z4147,(R Z976 u148 148),(R Z976 u148 148)⟩,(R u65 Z1670 65),Z2378⟩,⟨⟨(R u27 Z480 27),Z3916,(R u27 Z480 27),(R u27 Z480 27)⟩,Z1170,Z1827,Z2511⟩,⟨⟨(R u6 Z651 6),Z3990,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u27 Z1384 27),Z2038,(R u54 Z2759 54)⟩,⟨⟨(R u1 Z811 1),Z4061,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1518,Z2261,(R (R Z3101 u122 122) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u125 (R u121 Z3137 121) 125),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z840 u89 89) u113 113),Z4081,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1525,Z2266⟩,⟨⟨(R u71 Z308 71),Z3488,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z982,Z4153,Z982,Z982⟩,Z1695,Z2383⟩,⟨⟨Z496,Z3921,Z496,Z496⟩,Z1181,(R Z1846 u116 116),Z2551⟩,⟨⟨(R u70 Z668 70),Z3995,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1389,Z2049,(R u54 Z2765 54)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3303,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z880,Z4098,Z880,Z880⟩,(R u63 Z1549 63),(R (R Z2299 u61 61) u173 173)⟩,⟨⟨Z368,Z3602,Z368,Z368⟩,Z1022,Z1730,Z2413⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3940,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,(R u57 Z1223 57),(R u6 Z1909 6),Z2639⟩,⟨⟨(R u7 Z704 7),Z4011,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1420,Z2124,(R u63 Z2820 63)⟩⟩,⟨⟨⟨Z162,Z3321,Z162,Z162⟩,⟨(R u27 Z907 27),Z4116,(R u27 Z907 27),(R u27 Z907 27)⟩,(R (R Z1613 u64 64) u160 160),Z2339⟩,⟨⟨Z425,Z3746,Z425,Z425⟩,(R u54 (R u6 Z1076 6) 54),Z1763,Z2463⟩,⟨⟨Z579,Z3959,Z579,Z579⟩,(R (R Z1294 u58 58) u154 154),(R u7 Z1962 7),Z2657⟩,⟨⟨Z746,Z4030,Z746,Z746⟩,Z1482,Z2170,(R u54 Z2862 54)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3388,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z954,Z4134,Z954,Z954⟩,Z1637,Z2362⟩,⟨⟨Z459,Z3903,Z459,Z459⟩,(R u71 Z1144 71),Z1802,Z2486⟩,⟨⟨(R Z628 u69 69),Z3975,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R (R u27 Z1347 27) u59 59) u155 155),Z2013,(R u54 Z2706 54)⟩,⟨⟨Z787,Z4050,Z787,Z787⟩,Z1502,Z2250,(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u125 (R u121 Z3150 121) 125),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z854,Z4085,Z854,Z854⟩,Z1530,Z2270⟩,⟨⟨(R u71 Z312 71),Z3500,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z998,Z4158,Z998,Z998⟩,Z1704,(R u63 Z2388 63)⟩,⟨⟨Z513,Z3925,Z513,Z513⟩,Z1196,(R Z1851 u116 116),(R (R (R (R Z2588 u113 113) u116 116) u118 118) u122 122)⟩,⟨⟨(R u70 Z676 70),Z3999,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1393,Z2060,(R u54 Z2770 54)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3307,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z889,Z4103,Z889,Z889⟩,Z1562,(R u125 Z2305 125)⟩,⟨⟨(R u1 Z377 1),Z3635,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1043,Z1741,(R Z2432 u127 127)⟩,⟨⟨Z556,Z3945,Z556,Z556⟩,(R u57 (R u27 Z1231 27) 57),(R u6 Z1920 6),(R (R (R Z2644 u113 113) u116 116) u123 123)⟩,⟨⟨(R u71 Z720 71),Z4018,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1425 u91 91),(R (R (R Z2141 u44 44) u58 58) u170 170),Z2833⟩⟩,⟨⟨⟨Z188,Z3352,Z188,Z188⟩,⟨(R u27 Z916 27),Z4120,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1622,Z2343⟩,⟨⟨Z437,Z3793,Z437,Z437⟩,(R u70 Z1097 70),Z1775,Z2469⟩,⟨⟨Z596,Z3963,Z596,Z596⟩,Z1309,(R u7 Z1976 7),Z2661⟩,⟨⟨Z755,Z4036,Z755,Z755⟩,Z1486,(R (R (R Z2193 u44 44) u59 59) u171 171),Z2893⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3418,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z962,Z4138,Z962,Z962⟩,(R u1 Z1644 1),Z2368⟩,⟨⟨Z468,Z3907,Z468,Z468⟩,(R u71 Z1153 71),(R (R Z1820 u44 44) u164 164),(R u57 Z2496 57)⟩,⟨⟨(R u6 Z638 6),Z3981,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u27 Z1377 27),Z2022,(R (R Z2726 u61 61) u181 181)⟩,⟨⟨Z792,Z4054,Z792,Z792⟩,Z1510,Z2254,(R (R (R (R Z3074 u58 58) u59 59) u64 64) u188 188)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z863,Z4090,Z863,Z863⟩,Z1534,Z2274⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3521,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1002 u116 116),Z4163,(R Z1002 u116 116),(R Z1002 u116 116)⟩,Z1716,(R u63 Z2394 63)⟩,⟨⟨(R Z526 u91 91),Z3929,(R Z526 u91 91),(R Z526 u91 91)⟩,Z1204,Z1866,(R (R (R Z2593 u116 116) u118 118) u122 122)⟩,⟨⟨Z686,Z4003,Z686,Z686⟩,Z1412,(R u57 Z2072 57),Z2806⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3311 u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z896,Z4107,Z896,Z896⟩,(R (R Z1585 u91 91) u127 127),Z2330⟩,⟨⟨(R u1 Z386 1),Z3651,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1057,Z1747,Z2439⟩,⟨⟨Z565,Z3951,Z565,Z565⟩,Z1269,(R u54 (R u6 Z1925 6) 54),Z2649⟩,⟨⟨(R u71 Z727 71),Z4022,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1445,Z2156,Z2839⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3375,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z931,Z4125,Z931,Z931⟩,Z1628,Z2351⟩,⟨⟨Z446,Z3823,Z446,Z446⟩,(R u7 Z1113 7),Z1784,Z2474⟩,⟨⟨Z607,Z3967,Z607,Z607⟩,(R (R Z1319 u89 89) u122 122),(R u71 Z1993 71),Z2665⟩,⟨⟨Z763,Z4040,Z763,Z763⟩,Z1491,Z2201,(R (R Z2906 u116 116) u118 118)⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3427,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R Z973 u148 148),Z4143,(R Z973 u148 148),(R Z973 u148 148)⟩,(R u1 Z1656 1),Z2374⟩,⟨⟨Z474,Z3913,Z474,Z474⟩,Z1163,(R (R Z1824 u44 44) u164 164),(R u57 Z2503 57)⟩,⟨⟨(R u6 Z647 6),Z3987,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u27 Z1381 27),Z2033,(R u54 Z2756 54)⟩,⟨⟨(R u1 Z804 1),Z4058,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1514,Z2258,Z3097⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3200,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z873,Z4094,Z873,Z873⟩,(R u27 Z1539 27),Z2283⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3546,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1013,Z1722,(R u63 Z2401 63)⟩,⟨⟨Z532,Z3933,Z532,Z532⟩,Z1213,Z1880,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R u7 Z695 7),Z4007,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1416,(R u57 Z2080 57),Z2812⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3317,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u27 Z900 27),Z4111,(R u27 Z900 27),(R u27 Z900 27)⟩,(R (R Z1609 u64 64) u160 160),Z2334⟩,⟨⟨(R u65 Z405 65),Z3670,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u6 Z1069 6),Z1752,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨Z575,Z3955,Z575,Z575⟩,Z1286,(R u70 Z1946 70),Z2653⟩,⟨⟨Z735,Z4026,Z735,Z735⟩,(R (R Z1453 u61 61) u157 157),(R (R Z2166 u105 105) u122 122),(R Z2854 u127 127)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3382,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z950 u91 91),Z4129,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1633,Z2358⟩,⟨⟨Z451,Z3897,Z451,Z451⟩,(R u7 Z1124 7),Z1795,Z2482⟩,⟨⟨Z613,Z3971,Z613,Z613⟩,(R u27 Z1330 27),(R u71 Z2002 71),Z2673⟩,⟨⟨Z777,Z4044,Z777,Z777⟩,Z1496,(R (R Z2219 u105 105) u123 123),(R Z2910 u116 116)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3446,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z977 u148 148),Z4148,(R Z977 u148 148),(R Z977 u148 148)⟩,(R u65 Z1673 65),Z2379⟩,⟨⟨Z481,Z3917,Z481,Z481⟩,Z1172,Z1829,Z2541⟩,⟨⟨(R u6 Z653 6),Z3991,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u27 Z1385 27),Z2042,(R u54 Z2760 54)⟩,⟨⟨(R Z814 u145 145),Z4077,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1519,Z2262,(R (R (R Z3102 u116 116) u122 122) u123 123)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471399 ok2471399)
