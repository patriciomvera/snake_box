import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s1821666 : Store4 := (node (node (node (node (node (lf 286739) (lf 170428463464470) (lf 14564384981) (lf 3326211)) (node (lf 1261056275651919880) (lf 8523341855) (lf 1004422578034032798) (lf 3457353)) (node (lf 99517413499043) (lf 99135754527527676485877828) (lf 131407411962059) (lf 3473789)) (node (lf 12684992677) (lf 16040714443) (lf 62129454063665) (lf 131955757547606))) (node (node (lf 13691617436) (lf 103916399583387) (lf 999920078253801626) (lf 3227925)) (node (lf 120409073868947) (lf 5033730115) (lf 15772475619) (lf 3539287)) (node (lf 127005338427555) (lf 58829979623499) (lf 68727060930605) (lf 1376296)) (node (lf 16040452267) (lf 131955422773452) (lf 958563) (lf 138553901154406))) (node (node (lf 10403111059) (lf 33539064504349) (lf 121510733455565) (lf 3375413)) (node (lf 1302559) (lf 117111747289283) (lf 131407277777095) (lf 3424615)) (node (lf 8560118009301034123400) (lf 1053962173398221003) (lf 62129856929895) (lf 139650057355316)) (node (lf 97318457409704) (lf 119311307415701) (lf 15571026104) (lf 97318457409704))) (node (node (lf 98966516703378) (lf 139100905971885) (lf 6376087583) (lf 3522875)) (node (lf 11208532131) (lf 118210990497987) (lf 15638257833) (lf 3506545)) (node (lf 837765199746654370) (lf 15906513101) (lf 132507192058031) (lf 128656283091016)) (node (lf 1482805) (lf 122060287959238) (lf 69826438225983) (lf 1482805)))) (node (node (node (lf 1597587) (lf 12416622761) (lf 1794139) (lf 3547567)) (node (lf 50031738724379) (lf 140200551866543) (lf 6376104025) (lf 3211601)) (node (lf 98967590576290) (lf 128106595147973) (lf 1071986469458690250) (lf 3383707)) (node (lf 1433647) (lf 8781650092566125297862) (lf 13577312605488242360368) (lf 126458467762266))) (node (node (lf 148439304618014) (lf 102816351084699) (lf 6241869909) (lf 3490073)) (node (lf 1946378261) (lf 13356277955) (lf 15772442787) (lf 3490139)) (node (lf 1384489) (lf 12175328513094859710530) (lf 132507057873101) (lf 138549740404776)) (node (lf 8781505959783715651750) (lf 6107603027) (lf 811059) (lf 139653681234026))) (node (node (lf 1220629) (lf 4094074925) (lf 139103053766813) (lf 3506485)) (node (lf 14966595743) (lf 116561924366530) (lf 1071984270166999206) (lf 3359083)) (node (lf 58827831877675) (lf 7315497035) (lf 62129856897103) (lf 119859250413626)) (node (lf 434227) (lf 118761551593620) (lf 1711436585663037532) (lf 434227))) (node (node (lf 188435) (lf 1135011022429913244) (lf 8523604047) (lf 3440961)) (node (lf 11476983971) (lf 127008023060679) (lf 1080992019110232232) (lf 3424627)) (node (lf 7315234859) (lf 8707854109071898132676) (lf 131407411994831) (lf 117661971955796)) (node (lf 103916265447603) (lf 1777753) (lf 1720444884026638398) (lf 103916265447603)))) (node (node (node (lf 4899282953) (lf 11584834534455804051498) (lf 12765570287955625000986) (lf 3195149)) (node (lf 10404368998033204142098) (lf 139650796044446) (lf 193520355442768) (lf 3473749)) (node (lf 56628003282983) (lf 128107132035269) (lf 1071985919098699946) (lf 3506559)) (node (lf 7449468971) (lf 5436448841) (lf 132507191877809) (lf 139652607492186))) (node (node (lf 13825851550) (lf 846779546229620890) (lf 51133398294557) (lf 3244315)) (node (lf 14832345243) (lf 15235342531) (lf 61029808365607) (lf 3408225)) (node (lf 128104447402149) (lf 129206375243971) (lf 139104396091597) (lf 116560312827956)) (node (lf 7583703087) (lf 5839151123) (lf 1851570) (lf 7583703087))) (node (node (lf 5704491029) (lf 8389107741) (lf 995415378645057692) (lf 3424567)) (node (lf 12819095703) (lf 56630151028807) (lf 1908841) (lf 3309933)) (node (lf 129204361732267) (lf 7315497029) (lf 69826438324271) (lf 131953878499386)) (node (lf 417827) (lf 52232641372183) (lf 14020088509751603462204) (lf 417827))) (node (node (lf 5838725143) (lf 516155) (lf 122610245099727) (lf 3547567)) (node (lf 15235113123) (lf 963883583378350274) (lf 59930564976683) (lf 3252619)) (node (lf 7315365933) (lf 6375989323) (lf 140203773452495) (lf 128657088397396)) (node (lf 101716973625493) (lf 5973401673) (lf 17114710206) (lf 101716973625493)))) (node (node (node (lf 147339658756124) (lf 105016045559979) (lf 121510733373595) (lf 3326221)) (node (lf 120409073885339) (lf 21475344444) (lf 6913024067) (lf 3408215)) (node (lf 6912598055) (lf 8560226109437932765320) (lf 62129722712109) (lf 109962437656616)) (node (lf 12819243183) (lf 12396716465226540220488) (lf 8892402629997261095088) (lf 2064508))) (node (node (lf 5570224147) (lf 4094124077) (lf 8389369933) (lf 3375401)) (node (lf 12684861589) (lf 46734143692867) (lf 13208364209916567142438) (lf 3514795)) (node (lf 128105521160357) (lf 129207314800843) (lf 1080994218401956012) (lf 126455917625396)) (node (lf 7583703081) (lf 102762974726248130400632852) (lf 15638143161) (lf 7583703081))) (node (node (lf 99516339626131) (lf 103916399665309) (lf 1826911) (lf 3359035)) (node (lf 1319068) (lf 12027664488512367419458) (lf 62129453998121) (lf 3408241)) (node (lf 102816082649251) (lf 14832738507) (lf 132507192090831) (lf 117661166649416)) (node (lf 12148170899) (lf 12617996333166656798742) (lf 16980476092) (lf 12148170899))) (node (node (lf 14362591383) (lf 516143) (lf 140202699612319) (lf 3211591)) (node (lf 29140078338083) (lf 1035945575865442498) (lf 131407546245323) (lf 3375485)) (node (lf 15906218155) (lf 14966989007) (lf 8855513644349823500462) (lf 119861129461846)) (node (lf 828761849185206420) (lf 729173) (lf 3187075) (lf 828761849185206420))))) (node (node (node (node (lf 548899) (lf 170427658059798) (lf 14564384969) (lf 3416479)) (node (lf 153937533648904) (lf 8523341883) (lf 1144036915530088606) (lf 3490121)) (node (lf 99517413531813) (lf 99135754527523827993837576) (lf 131407411962027) (lf 3506557)) (node (lf 15906218149) (lf 14966972615) (lf 13577312605488510992464) (lf 138552827412566))) (node (node (lf 385055) (lf 105015911276715) (lf 120960977551514) (lf 3375385)) (node (lf 837756402579759250) (lf 5033746499) (lf 15504007363) (lf 3359067)) (node (lf 95668787273890) (lf 58829979639883) (lf 13429734148749316948012) (lf 126455112319016)) (node (lf 12819226791) (lf 131955422773448) (lf 958547) (lf 139653412798566))) (node (node (lf 12013723795) (lf 68723570860085) (lf 139103053766869) (lf 3391797)) (node (lf 2080595991) (lf 117111747322053) (lf 131407277777063) (lf 3457383)) (node (lf 8560118009301034107016) (lf 1053962173398212802) (lf 69826572574827) (lf 109963645616186)) (node (lf 131953275027628) (lf 121510330671253) (lf 2072701) (lf 131953275027628))) (node (node (lf 116558702747794) (lf 139100905971869) (lf 6376054863) (lf 3350935)) (node (lf 11476967587) (lf 127007083520195) (lf 16175145161) (lf 3539313)) (node (lf 1053937981860438178) (lf 14832738501) (lf 140203907735759) (lf 131954818023496)) (node (lf 11363716799950764785700) (lf 122060287959190) (lf 210015244632158) (lf 11363716799950764785700)))) (node (node (node (lf 1597603) (lf 12416614568) (lf 52233044189259) (lf 3383707)) (node (lf 50031738740763) (lf 140200551866527) (lf 6376104017) (lf 3375445)) (node (lf 98967590600869) (lf 119311039013063) (lf 1071986469458690218) (lf 3408255)) (node (lf 3288719403) (lf 1712209) (lf 13577312604388730732592) (lf 128657491050586))) (node (node (lf 1433759) (lf 855787295844221098) (lf 8389369947) (lf 3522841)) (node (lf 4093878299) (lf 13624713411) (lf 1053968771877191842) (lf 3539291)) (node (lf 26940786663461) (lf 120410416455883) (lf 132507057873069) (lf 139649252048936)) (node (lf 1450033) (lf 5704933443) (lf 679987) (lf 138554572243056))) (node (node (lf 3556941843) (lf 4094074909) (lf 139103053717709) (lf 3522869)) (node (lf 10671579287) (lf 116561924391109) (lf 1044962122311188646) (lf 3391851)) (node (lf 58827831861283) (lf 5436448837) (lf 69826572574767) (lf 1523770)) (node (lf 3959857203) (lf 120960574849172) (lf 1711436585663037500) (lf 3959857203))) (node (node (lf 253975) (lf 1135011022429847708) (lf 8523603999) (lf 3473729)) (node (lf 12013854883) (lf 127007486173379) (lf 1925227) (lf 3473779)) (node (lf 3288703013) (lf 1695823) (lf 131407411994799) (lf 119860995244116)) (node (lf 101716973740181) (lf 5973401685) (lf 1720444884026638398) (lf 101716973740181)))) (node (node (node (lf 145140367032329) (lf 11584834534455804051482) (lf 12765561280206010400794) (lf 3244301)) (node (lf 102815008792731) (lf 139650795946142) (lf 193520221225040) (lf 3490133)) (node (lf 6912548903) (lf 128107668906181) (lf 1941613) (lf 3539327)) (node (lf 4228243495) (lf 62127843418185) (lf 132507057856721) (lf 1884262))) (node (node (lf 1543675923) (lf 855786745484361882) (lf 6241820749) (lf 3277083)) (node (lf 10805813397) (lf 15235375299) (lf 13208364209916567371846) (lf 3440993)) (node (lf 101716705222823) (lf 129207314784459) (lf 139104396091565) (lf 117659824472116)) (node (lf 3288703017) (lf 1744981) (lf 8389566549) (lf 3288703017))) (node (node (lf 5704687637) (lf 68723570810925) (lf 1135028616763703452) (lf 3473719)) (node (lf 14966579351) (lf 56630687899719) (lf 62129454243913) (lf 3342701)) (node (lf 102815948431523) (lf 7315628109) (lf 69826438291535) (lf 138550948364346)) (node (lf 417811) (lf 12617996333166656897094) (lf 14020088509751603462204) (lf 417811))) (node (node (lf 118208171532435) (lf 4228341807) (lf 140202699612375) (lf 3178821)) (node (lf 8338730055520019054755) (lf 1035941177416278210) (lf 13355938164705535475786) (lf 3449251)) (node (lf 11879686315) (lf 7449731147) (lf 140203773452463) (lf 131955623329876)) (node (lf 103915996881045) (lf 729175) (lf 17114579134) (lf 103915996881045)))) (node (node (node (lf 1417373) (lf 105016045559963) (lf 122610245001371) (lf 3162383)) (node (lf 102815008776339) (lf 21475344432) (lf 6913024035) (lf 3424599)) (node (lf 10847144907794660253730) (lf 8560262138234951729288) (lf 68726792478797) (lf 116559507521576)) (node (lf 16040468655) (lf 132505178595529) (lf 1085498367919390896) (lf 2080894))) (node (node (lf 10134659219) (lf 4094124061) (lf 8389369885) (lf 3162411)) (node (lf 14832345237) (lf 46734412161093) (lf 13208364209366475784230) (lf 3539297)) (node (lf 6789194545579406164104) (lf 129207314768067) (lf 1135037413930401964) (lf 128654940913716)) (node (lf 97318524526761) (lf 102762974726248130400518164) (lf 1900760) (lf 97318524526761))) (node (node (lf 117108525670547) (lf 139100906021045) (lf 6376087639) (lf 3391803)) (node (lf 2885984291) (lf 12027736546106405347394) (lf 16175145191) (lf 3441009)) (node (lf 129204361715875) (lf 15906480331) (lf 132507192090799) (lf 119860189937736)) (node (lf 12550824099) (lf 122610110881991) (lf 16980345020) (lf 12550824099))) (node (node (lf 1543675913) (lf 516127) (lf 140202699579599) (lf 3227975)) (node (lf 29140078370853) (lf 1646665) (lf 131407546245291) (lf 3391869)) (node (lf 11879686309) (lf 16040730831) (lf 9372026984762365821102) (lf 1753174)) (node (lf 846776247694688404) (lf 5973385289) (lf 3195139) (lf 846776247694688404))))) (node (node (node (node (lf 141841429446674) (lf 170428463366166) (lf 14564368585) (lf 3449251)) (node (lf 153937533632520) (lf 69823216705567) (lf 1144036915530023070) (lf 3162443)) (node (lf 94569275629730) (lf 99135754527527676485877768) (lf 131407411765419) (lf 3539325)) (node (lf 15906349229) (lf 16040714439) (lf 13577312605488510992432) (lf 139652339056726))) (node (node (lf 647199) (lf 105015911276699) (lf 122060489179290) (lf 3408153)) (node (lf 981871590655615122) (lf 6644359235) (lf 15504007331) (lf 3391835)) (node (lf 126455515512999) (lf 58829979607107) (lf 13429788191944845393964) (lf 128654135607336)) (node (lf 16040452263) (lf 131955422757064) (lf 958515) (lf 131957099724906))) (node (node (lf 12013756563) (lf 68723570860077) (lf 121510733455517) (lf 3424565)) (node (lf 6375596059) (lf 112163609419970) (lf 128108608413863) (lf 3506535)) (node (lf 1400875) (lf 1679437) (lf 62129856929839) (lf 116560715481146)) (node (lf 131953275027624) (lf 120960776315076) (lf 68727329366077) (lf 131953275027624))) (node (node (lf 116560313417877) (lf 851282596235411612) (lf 8523604055) (lf 3375425)) (node (lf 12013838499) (lf 118211393167559) (lf 16175145129) (lf 3359091)) (node (lf 1417261) (lf 15906480325) (lf 140203907735727) (lf 138551887888456)) (node (lf 11363716799950764785684) (lf 118761685827734) (lf 210015244632126) (lf 11363716799950764785684)))) (node (node (node (lf 13020446866) (lf 1531963) (lf 52232909840411) (lf 3227913)) (node (lf 50031738707987) (lf 105015844126878) (lf 1585318752055656528) (lf 3391829)) (node (lf 1368103) (lf 128107668906183) (lf 1071986469458493610) (lf 3441023)) (node (lf 7449485359) (lf 5436465225) (lf 132507192107241) (lf 131956025983066))) (node (node (lf 1695903) (lf 855787295844221082) (lf 6241869853) (lf 3162395)) (node (lf 10537361557) (lf 15235326147) (lf 1892455) (lf 3318163)) (node (lf 57727112241189) (lf 129206509478091) (lf 139104127639757) (lf 102266661453876)) (node (lf 3288719401) (lf 5704933395) (lf 1666395640378834994) (lf 139654083887216))) (node (node (lf 5704425491) (lf 8389107765) (lf 139103053717661) (lf 3359031)) (node (lf 12819095707) (lf 1630279) (lf 1071984270166769830) (lf 3441003)) (node (lf 10994736874783114616866) (lf 6241787981) (lf 69826438324327) (lf 126456320278586)) (node (lf 3557187619) (lf 1761367) (lf 1711436585662906428) (lf 3557187619))) (node (node (lf 712727) (lf 1135011022027194524) (lf 69825364451415) (lf 3506497)) (node (lf 15235080355) (lf 127008023044291) (lf 61030211084363) (lf 3506547)) (node (lf 4094042157) (lf 5436465223) (lf 140203773485263) (lf 1736788)) (node (lf 99517816152213) (lf 48934106603593) (lf 140203773386943) (lf 99517816152213)))) (node (node (node (lf 1376393) (lf 11584825526706189451290) (lf 122610379350219) (lf 3260685)) (node (lf 120407194837147) (lf 1144019321196232862) (lf 1859683) (lf 3539285)) (node (lf 56628003266595) (lf 119310502109321) (lf 68727060930667) (lf 98967321215016)) (node (lf 11879702699) (lf 7583965261) (lf 1085498367919587536) (lf 1917034))) (node (node (lf 1812111379) (lf 1548349) (lf 8389369941) (lf 3227941)) (node (lf 12684894365) (lf 1017924579749298371) (lf 13208364209916567371814) (lf 3473761)) (node (lf 101716168335497) (lf 120410416439491) (lf 1135039063399416012) (lf 119858847760436)) (node (lf 62125695672361) (lf 102762974726248130400632900) (lf 8389566517) (lf 62125695672361))) (node (node (lf 46732801187861) (lf 68723570810909) (lf 1135028616763637916) (lf 3506487)) (node (lf 14966841503) (lf 56630687883331) (lf 62129454243881) (lf 3285391)) (node (lf 129204227498147) (lf 14027432139) (lf 132507192090855) (lf 139650460008506)) (node (lf 12550840499) (lf 12617996333166656897046) (lf 139104127525053) (lf 12550840499))) (node (node (lf 10604437650) (lf 4228341791) (lf 122610245099679) (lf 3342661)) (node (lf 1351717) (lf 1035945575462789314) (lf 13355938164705535475754) (lf 3187075)) (node (lf 11611234469) (lf 14027448523) (lf 9372026984762366017742) (lf 138552693194836)) (node (lf 846777897163571364) (lf 5973401673) (lf 140203706269886) (lf 846777897163571364)))) (node (node (node (lf 1679517) (lf 103916399648939) (lf 122060556427466) (lf 3211535)) (node (lf 120407194820755) (lf 21475328048) (lf 7181459523) (lf 3473751)) (node (lf 127004935774371) (lf 8560262142083443769480) (lf 68726792478765) (lf 117659019165736)) (node (lf 11745452199) (lf 132505178579145) (lf 1085498367650955440) (lf 128658296356966))) (node (node (lf 10403094675) (lf 8389107771) (lf 68725718556749) (lf 3260715)) (node (lf 14832607389) (lf 1459208065542299714) (lf 131407277777123) (lf 3359079)) (node (lf 8560081976655523119240) (lf 981897982156300482) (lf 1135039063399170220) (lf 131953475846196)) (node (lf 132503030849705) (lf 121510599237829) (lf 1900728) (lf 132503030849705))) (node (node (lf 117110136283283) (lf 139100906021037) (lf 6376087631) (lf 3440955)) (node (lf 2886000675) (lf 12027736550504854511682) (lf 132506789404841) (lf 3457393)) (node (lf 129205167055019) (lf 14027432133) (lf 140203907735783) (lf 1638472)) (node (lf 12550824083) (lf 119311441649815) (lf 139104060407996) (lf 12550824083))) (node (node (lf 153933104447496) (lf 1040447) (lf 140202699579551) (lf 3375433)) (node (lf 1315075283132653602) (lf 44535120453701) (lf 130307900334251) (lf 3416479)) (node (lf 12685025453) (lf 13893198023) (lf 9372026984762097385646) (lf 126458199326806)) (node (lf 846777897163456660) (lf 729161) (lf 3219847) (lf 846777897163456660))))) (node (node (node (node (lf 1335443) (lf 1396149972701069334) (lf 119311374647496) (lf 3514795)) (node (lf 1269787) (lf 8523341855) (lf 1144036915261587614) (lf 3195211)) (node (lf 98967322140834) (lf 99135754527527676485861384) (lf 129207851638955) (lf 3359103)) (node (lf 8707709976289488486564) (lf 16040845519) (lf 13577312605488510795824) (lf 1785946))) (node (node (lf 647215) (lf 105015911211163) (lf 1810525) (lf 3424537)) (node (lf 1286173) (lf 6644392003) (lf 15772442819) (lf 3440987)) (node (lf 126455515504802) (lf 12175256455500821782594) (lf 139104396091627) (lf 131952670539816)) (node (lf 16040583343) (lf 5839167571) (lf 811091) (lf 138554169589866))) (node (node (lf 801725406134829203) (lf 68723570860061) (lf 139103053766861) (lf 3473717)) (node (lf 6375596055) (lf 116561655931074) (lf 1071984270166999238) (lf 3539303)) (node (lf 58827026571307) (lf 5167996997) (lf 69826572574823) (lf 117660227125306)) (node (lf 1466419) (lf 120960776315028) (lf 68726792364093) (lf 1466419))) (node (node (lf 1237015) (lf 1135011022429913260) (lf 6376054815) (lf 3408193)) (node (lf 15235063971) (lf 127007486189767) (lf 15638012073) (lf 3391859)) (node (lf 3020251173) (lf 15906611405) (lf 140203773485287) (lf 139651399532616)) (node (lf 11363716796102272647188) (lf 122060220711062) (lf 210015244501054) (lf 11363716796102272647188)))) (node (node (node (lf 1122313) (lf 34638710399019) (lf 12765570287955625001034) (lf 3178765)) (node (lf 10404224882845128286226) (lf 139650796044462) (lf 193520355475544) (lf 3424597)) (node (lf 56627600613411) (lf 119310502125705) (lf 1062978719843958954) (lf 3473791)) (node (lf 3154468903) (lf 7583965263) (lf 132507192107185) (lf 138553095848026))) (node (node (lf 1695919) (lf 855787295844155546) (lf 68725718605909) (lf 3195163)) (node (lf 12684861595) (lf 13624729795) (lf 57731273482279) (lf 3375457)) (node (lf 10920940892388331929636) (lf 120410282221763) (lf 139104127639725) (lf 109963242962996)) (node (lf 62125695688745) (lf 6107619411) (lf 1859763) (lf 139654889193596))) (node (node (lf 46732801122323) (lf 8389107757) (lf 1135028616763703500) (lf 3408183)) (node (lf 14966579355) (lf 56629748359235) (lf 1071983720075411622) (lf 3457387)) (node (lf 102816082665643) (lf 7315529805) (lf 61030076833839) (lf 128655343566906)) (node (lf 483379) (lf 52232641470487) (lf 1711436585126035516) (lf 483379))) (node (node (lf 5838659603) (lf 1564735) (lf 69825364418639) (lf 3522881)) (node (lf 12013887651) (lf 127008023109831) (lf 61030211084331) (lf 3539315)) (node (lf 7315267629) (lf 5302214727) (lf 140203773485231) (lf 126458065109076)) (node (lf 103916265447573) (lf 5973401685) (lf 17114710238) (lf 103916265447573)))) (node (node (node (lf 1638537) (lf 105016045559987) (lf 122610379350171) (lf 3293453)) (node (lf 102814874558611) (lf 175926021685296) (lf 7181492323) (lf 3359063)) (node (lf 6912532515) (lf 7969930299079227113608) (lf 62129722712141) (lf 102265856147496)) (node (lf 11879702695) (lf 7583965257) (lf 1085498367919587504) (lf 1966192))) (node (node (lf 1812127763) (lf 4094124085) (lf 6241820701) (lf 3211559)) (node (lf 14832378013) (lf 1613893) (lf 13208337187768711561254) (lf 3490145)) (node (lf 101716705222821) (lf 129206509461699) (lf 1135039063399415980) (lf 1474612)) (node (lf 7583703085) (lf 102762089264516544363790356) (lf 7852433461) (lf 7583703085))) (node (node (lf 10182981059645553156114) (lf 103916399665325) (lf 1135028616360984732) (lf 3522871)) (node (lf 8191210140627843104918) (lf 56630687948871) (lf 57731273269289) (lf 3375473)) (node (lf 129205167038635) (lf 13758980293) (lf 140203907735787) (lf 116561655005256)) (node (lf 12148170915) (lf 12617969311018801217558) (lf 16980476124) (lf 12148170915))) (node (node (lf 14362534034) (lf 8523341883) (lf 140202699612367) (lf 3162439)) (node (lf 29139809902627) (lf 1035945575865450695) (lf 131407546245347) (lf 3219847)) (node (lf 12684992683) (lf 14027448519) (lf 9372026984762366017710) (lf 139652204838996)) (node (lf 846777897163571348) (lf 5973385289) (lf 3162371) (lf 846777897163571348)))) (node (node (node (lf 1679533) (lf 103916399648923) (lf 122060556427418) (lf 3260687)) (node (lf 120409073901723) (lf 1597507) (lf 7181459491) (lf 3490135)) (node (lf 127005338443943) (lf 1663051) (lf 68727060930637) (lf 119858042454056)) (node (lf 12819226795) (lf 114912791199944) (lf 1085497268139327664) (lf 131956831289446))) (node (node (lf 12013707411) (lf 33539064504365) (lf 68725718556701) (lf 3309867)) (node (lf 8117414157133615939732) (lf 117111478853827) (lf 128108608643271) (lf 3408231)) (node (lf 8560118005452542083208) (lf 1053955576194228418) (lf 1957999) (lf 138550545711156)) (node (lf 132503030833321) (lf 121510599237781) (lf 1769656) (lf 132503030833321))) (node (node (lf 117110136348821) (lf 139100906021021) (lf 8523604059) (lf 3506491)) (node (lf 6644097059) (lf 113812943986883) (lf 15638257865) (lf 3482023)) (node (lf 129205167022243) (lf 14832771277) (lf 132507192058063) (lf 126457259802696)) (node (lf 837768498751226002) (lf 122609976533143) (lf 2089087) (lf 837768498751226002))) (node (node (lf 153937533648916) (lf 8523341871) (lf 1144036915530088654) (lf 3424585)) (node (lf 99517145063587) (lf 40136939708425) (lf 130307900137643) (lf 3441021)) (node (lf 15906250925) (lf 14966972619) (lf 1974385) (lf 128657222615126)) (node (lf 170428463464486) (lf 119311441764553) (lf 3227907) (lf 170428463464486))))))
set_option maxRecDepth 524288 in
private def p1821666 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x175c2c688510b76097c05783e9080210143a5877b0eba072c169896711be0ebc3c387e3083d237e2d688df07a525862ae85a30b4a1e642eb85db0b1a25942db879312c21db42dd8851080a0fa412f80af0eba1d2c169896707a61a7c35c86551169259e22c845b083e1e1a4b2c5db0bae258e439873692c31dec3cc85d70bb6163442885bb04c610044afc73712bb16dc3b6495b8396078a4acc93907a5255e3fb81fe92ab07243f349538372162a433c5c910ce0ed2347c6f30d1d25462b385ee8c4f1bcc3134945928a1c3a4a7c507084925360e489491261252e07384aa8cff1bcc33f49498dfe1944100494780ba07da32bc6710cad25163fa84b29287141c1194941808a028a49fc041045924f62ae85ee92770f4c25989398fea1a7249bc2f30012002c158893583be16c2499c92f0cd523ce1f888f2926309342da85cc925f1b7c36e469385a60e5c18046498d2619240f2492d8a8e0b4c43e85e2925701b446e827d11ca0802494c20100e207fa493c85d091d1ade35c86b6924b14542e448c980120284464492386761f1c11484249243237448fc919091d247611a85cc9237090c2e6491990f21aba48bc8170df124562c187078e0e244e38486d6922315f4284490f83aa08b2486c8870b99242e44385e292131bec35849078a82125c259482b80ce20aa482c1c903c5240e13785f08c0f181c35b49018a7e17c247fc05d03f523f647085b091f7140c11948f987f2123a0f3c05303cd23de08984b491eb0fdc479c3970919180e08985ad096a180c37348f184fa21fc477c1ff11db1c34328c6f30ca123ae38688e98de61b02473c4a10a11181e45c86070dc1239634f86b90ca9238e0ff86e70dfa193a470c007001212aa46fc6990dfa1b9a43dc87b1199237603683d491b71a2c305c06d0c161a5c1ea48d591aa079246cc1b90b09235e1d383b491ab21e432048d38a86178a468c2cd0631233e10485bc919b0e9c1dc48cb867e1072464c33f0849231e25585b08cdf0a64304c6090cdd231619f84229187153425948c188ca178a45fc3a7086a0ee443385d0917b073c10048bb872e160a45cc3970b1522de2a684b4916b01b4459c271040122c621382b7079522be26d85bc8c9b193438486228bf71bdc2fd486b90d617d2308c611005122b616683d6915701b41eb48a980da080a3e0c2d3072e160c36b87090f81229e0e48200914b08dc14c460f8c1e00622fcc053077117de2fc85f691470b4c1e948a180a607920a4c149029610442078089011a0c9419087c48d0b1bd4342426985560d5c164426784d2006c133489f8bb617642268850913b1be430587070f79226e02180749133158409084c8911b0bbc4464897898e132c2b08122912b0d8c16448938f2e1d7426c872091231e1420087768fb311243ec488f85ce131a404c56110111a0636f8680911b157c263488b85062192444c5c9110f208c37c48858aae17ba441c6ff0b912206232887f84fa179a43ec81b07a51a6e379869a90f71f6c1e948798e121a5a439c26304c221ca43bc2d3096521d61e181fa90e714c40104871872e124233ec6bd0e1219f2437c0a108491a3634686fd0d6121b615482f28aa7154c2f1486b88b21242434c0a10465214629888508c0b181432248678c0a1a3a432c4650bcd218e23d88618ae217ba42fc2e9098d217641186ae906317c441885f290b7068c01848598856123a42bc4db0b7521562db881490a7199c321c6fd0c85214629980208c531ae4314484f89c616ea426c64d10971c24332462d8dea18b2424c23505310eee2738824876f0edc2d183ba8c3b00a4048861d0c5f1bdc31748478676108a422c23d0b99210e2d688418c821c24372483f88e20ce4212483d8aba17c237dc6fd0df520ee20085c0907310042df48378f861902301c6030d7d20d622c83e2906711d41f3464b8c12192a418c47d105f1594018482d8c0e1a4a415c2cd07c920a634986498d721922413c6fd0d19209610485c090471c24383482188e60f9a40fc42b0b99207610886598c161962341c6070d05206e34d86f30e1919ee378867a90330ffc1f2463d8daa18f240bc7090d7920561d485ac90070d64401481388020f8a1a3c7070c16199414c432785420d1c19382bd0d0a1bd43394811870a2012407c573070a00c2406c15f0a21202e08e84e1099520262af8030900f155428846c98e121b22402c1a700611eee2da87ba8c730d6c211412f825e1af4384863890070d6c2eb4801843e107a3ffc14f045d1ff6145828900611fee2b185ee80e301c403787f28ff307fc25a87f78ca61fd636f86c28fe7045c08c87b78f6e00123f8c04907711fbe145847d0be91fb606c80d68fd702f411647e98142107a3f3c06d04011f9608981fe8fb71f6c34b47e388f21f8623b80308fbf12842d847dd8c061a341dc47db8c161a2a3ecc44700411f5e12f87be8fab097c12e80208fa7076c3e8c1dd00191f3e2858511030a0d6c01047cd866600823e5c56f0ada00c2308c61d0bfb00642fe86108f93150425a45f78bee00123e3c4a70676143a3e2c005003217dc37a860e8f871c2432647c18d7a12ca3dfc52f0a5a00823dec2830bc91eee12685ca8f730ba41f042df85be0cd415a47b7805217ec37b861c8f6b187401446058c0a1bfa3d9c2ad055614223d8c0ad0041) (q (ReplayFast.packedGroup 6 0x283630487129417277c141811311da27e2504c2d31275281e0dc8296940b0a0c1004a038e16178a374c38505e11b2604687c48cef137c2dd436d8ef6116c3c342a58d6e0f4c152848c85fb1db41f5877a85b706e43744005857a001433a42a5854a0db41dc83b5009e0bf41a582da8ce319c4364814909e90b6e15e86730cee17dc24d82da94031a9438549ff8e6a116c399462f8c5e1ed24fdc9fb13fb117c232877893f71e1422d879093f3073c0ff415182a214324fbc3c905520f924fac47b12c127ce1bc8383063914de0af8536871f0e541c7861093e301b41ec49ef8242133a4f6c9b70a1127ae017837f0a221bac0b049e987060dfc15a49e781a601e24f2c38305f122de24b88b693c7150427949e1819e028a4e7c9cf0f2d277e14185e693bb0e1c2be89db8056121a241c4a903ae16c223fc483005a11fa4ecc4a70b61275e15f831693ab128c26349d383ae16c407381f493a307dc0fe81d70209273e28a8794939b10ac3c349cb939211541e249c9879202ec1e248bf83b216c237bc4410ded1bf615582c10df91bd600381d90de91c2600e80a28dfb1424375853c8def105422286eb00411bd602e86f383f207dc0c081048de30cec1998415058a0f12377c271052d1bb619d82b48dd714240bc85108dd3073c138811303fe1b9e42682968dab0fcc46e46b987d622fa331c195139100663318018800b198c00240298daa00a2300c6d50c0117fe37885fe8c6b1bc431a46218de21882306c6f10c191a1e37b86868c771bd431d461f8de6187a352c6fd0dcd1a8e37e86a48cb71bf432d46198e121862338c7090d45198633886608c5719c431546a98d721aa234fc6b90d3d16b637785ac8dcb1bb42d6461f8dd216b230cc6e50b59185637585ac8053187c01440198c320062309c6130031180630a8018800b180400245ff8bfe0012406c4a9101922fe2d988be91fb011447e42558b6a095248dc5b5123522662528898900f1284403480b894a202a4d2c175134925ae1ab896a915b0814100810d0b5622b426649c982e6070a4e3c0bd08ae271600f826c93870e1c1bc859c9383165c1bd859e937f0ce425085690a1126f619c83888dbf217424846cf8dbe1b3a4ddc4ff0845191637986448d971bf436549b9819e08b24dbc5290a5600824dac1570455186e30d80288d5b05e40b14255887609542e64287850e11ac2f3461780321ab430b49b388da0ebc1e9409b813600324d8c5150b9526be215876a935b165c1b0859c922b0e5c48a88c08dbb1b7436f86b493571bec34c49a9910e24922fdc5fb0009269e2d588dc934b038c08449a381d603a411549a1885617224cfc175045526762a685e29337057c1154999870e00c24cbc5150ee124fe0ee893e932b0b841f0499388e617d2489c5830d7b244c35e4991875e1daa4c7c5850b961f3e37d86d88a6f08cc11580af0f9d14d629a801f0a6d19de37a8676931b073c14182129317007400d85389313110c2ed884b883e10740c280af10060082148c0d101aa204a147c29100560a3a34bc8dd0532212c34b4987922a1ef24bdc06d07ea0f5a4a2c9450bc91b0636086f30e1a17924bcc2f106ee0e142cc4975889a112c0104963803a007c1324957872e150426985150b0524de1f588d691c707e40fa80b900c5215611e874e90630d841cf4815839e09c40ff46c389ca233a2eac97d106225f44b288550aca06644bc84e510aa06642b285ef12fa25944bc845903121ff413788150baa261436146e78dce16b2361c4d112ea1e1c3c9874b0e42166c42881cf0226149c4b180a703fe1e542ed889f0c9e194c24b84270eda1bf436f83a90cb61a9436184110292103c25a808b04220dcc19082390c2121564be885500611fe624b87f890ab11f42f7853f01a222144be87fd04de26144b2893707ce0b3417982b10b62071c47185d903d216f4272885491c714fc2c685bd041221563c9875d0f2a1c8424b84d70226255c259481592fa11cc2f985ef110a159401880cd01a2107c21283e7088e25ea2eac98512fa25940f085d508e617cc2f787fd0aca00c406889368bab25f441889850baa25f43fe88e3102a0fa420085db084e1e4c3c387950e9625743b683a9092e072c02983b90d161c243728854930b25f42ae893d10ae136c2f8847d13070f6c42d84cc8bab25f429385570bb217c43fe85d4930315944bfc2890be125f623d87fa91c720542ec852710ae16ec272858d0bde17c4239889f04de238a4b2c403109d20562ea85650ac6155c40a896508e6111c2f98031019a034421283e712f70abc19f4965902a02f42ea85630aca259400f803108fa17cc068881308a1259640a80bd03c209924b0c47d006120562ea81c90b86175c0c2853112c22054239841f108302bc01048158b8625942ab855d046a1e4c3c3879500a6125c40a884103c917562f785f108f611f42ea85bb08060a340cc89798b2e1674298839e8bab17c42f7847b08fa11cc26d84e309ca25d4137828d0332166c2ea852712ce25dc471c95d03921e4c3ca876d0f0e1c84089849711c620524bbc401078d25d62c9839f06be175a4b9c0310ffa11f42f9497181a20f9a49bc93707cd25be004800b126925b605784228c371bd430d496b85560cfa4b4c4050eb5259e05c885092cb25842b285570aba1e4c3ca876d092e) (ReplayFast.packedGroup 6 0xa5a424c60910912a3e0d38292951b05741448232825704ac545c24d052d03e612480f903c52a2613888a4950f125c3724a85849a16d402984351507079432286ff12612a06231838c94ff13941054a7d80a60fbc1424a7b8f861aba302c5b50c0a172a53cc123099d281e01a808e84a7094c5034a77887a172253ac83703c929ce32b820294e31f0c101434d84de11642fa434b86960d3446b4a6f88b623ca536c15d0a1529ae13e81fe94d30354067822e94cf06e43774a6585a6241a46ac5b7074e0fbc02988d511b9298e1f7892a94c30e9c451891911e91a36346848e8c33186437c47db87d60e9c46e87db0bf1297e1bf842294bb21f414c406f82261264101806f0bfd14ee00e801b0a75296e03682d30022290c4bd4a5985aa0b5c3db4a5784c2098c0104a5586ca175a529c96d0886176c2eb825d04be29461b28020949f08b40bb8232949b08f416d46ad921e08c40cf86ac929309f40e489490f7528c62508a309053079441483b89497032c03a4a498946129400641938402064c10147c9892e1f22523c3e5070621b2522c3a90821290e0418a418c561a8251fc6610e0928f641686e494770614132458b8d36162a51cc5e311a6151c3ce4a3785760c02519c5430bc9162e1f882d3087312cc2d383d2848f0914123860f0872147c2e442478876091c2e641b5836a162a122c245140f14842e54a05822627e2087c49b021e12d24d7c2ab12b70d5c162491b89120f2a484c27705311836306861290fb182435d481d872a0d442c147b988860f1a368c64503c9181630281e48d13246c484848c8c8f10ac48d463f80220c1c18282b905b9187620187b88c2f08dc50345e193c2108a2a8c48912ed145e15483090589122e245841c885b10b42a843938726145c2c14553895216c22a8c0890821152e19d800c8a47033c023448b819e108a244c0ad007a01821ccc0ad0795079e10981918cb6199a0b4c1cb0bc1059e12285cb02d20842011c0230e6d04b60e78a0481fb09dc06d40f786aa0e7a06dc23d0531008e011879a805310d44d74023804604b414187870856117c48d88870bcd009606180370121008e3cd8029081204b414180230e36072c1218553004a179c386870b0c8a1bec32d895b123608440b380db087203f430940258aa6072c121846b08d2152c232871d08b2072c121891b084e1224245840112ee28841e283e10092134415b82cd0612079438c86470d020c02011c76d0812154c01186f9104615442f340238aa6072c121891b0b96109c21c81910a46179c386870b0e22189c322865b0d6e256c0f28213042203dc02483c707d217f430b81e70d1218fc01180250186053428a83988a47148c2a9c1cb0486154a1ccc491010600441cc455384aa1bfc37c86450cb228da2a8c46908d6072c12185230a971bfc37c86450cb2208c0f2821304221794025861c8a4711a423581cb0486246c2e58439032217f430b87b50da2148c2f2870d0e16191432d81e70425148e2a8854b0a4506460e5819087631c0c35b848e806700cc1d883d4871b0e3424842418c2e1b4429141e78396079c0f28601006a18cc04840298f3604b414180288323079c0b4881d0c8100a620481cb048610d448d86ff0df2191432c8823042608442f285e7032211ac23480290c66072c12081e5009e0242237c46f10fa154a096c12d0e6d289e39e85470e71214e39d85430e7920d602880848c93109c11a85da8c7b1194317412d825a1e6231ac64f0e1608042f38067106904b65198a27025a1e6a2f0c2370c6912761d38784850b1924466418b88e200c2096c12d03161c8211fc4030ced062e0c589df08b208fc425844910a2127211fc5d9046a178411f86430cce0a6211fc5d9046a072c450418b83160a1411f449d8f7e06be3cb85430f29062e20481ae825b1ef4096846908d61c3432282410812062a096c7210bc61c3432281e7025a0a142f1823f8e26182445241e7847e03ec4ad412d850604b20d7c70d0e16196c3898609093904b62f1870d0c8a072c0968235114104b639085e30e1a19140e585db0bb211240f3870d0c8a090432881af025a27e20d7c70f125e144c42887970b0a160c0d7838e893b191412081cb04ee08dc14b895b03ca084c10881ad036603dc02780910c6218cc31e814d0bfe0eac24e861e8c6b014c14c885303c9055625481550a1518be1d383d48483072c120805503c903f631a80fc83171c4c304870b0cb61c3432281cb04ee08dc109821103ca0a5c01a8091031618ba51bc1e50152084a183c011060d28ce513879914661db230ec1910c39212e2ed884b0bad28d63df85d8946708344b6498986fe25aa4b6c4430bb6175c0c2898912da02e40108803084600f44f0496d830a110c1e383cb080a0d941628021055625b2518c555098d28be2a387bc945b09dc4524a2b872e0ff424645f987f217e2514c45900ce204a513c7370f36289c390444d8bb2176c22687be8da700643694a278f0e117c4ef870d0e261914328860904ee08dc14b895b025627e2512c45f0f0d288e1cb85430b05288620085ba943f06e414e48b7822622da50ec08b0f6d286e3d283970ec10a961f583a70e1a1c44347869b054a187a50cc6b70919197632e86a70292084250bc0bd08a128561e98a13923223ca508c3eb07e21d5a507c81b0bc5))) (q (ReplayFast.packedGroup 6 0x1e543c988b70e4130060ed85b096631e14598877697ff2b64229838897fb1a2c41185e70f352fee23b841d070217ba5fcc5b30ed92fde4e786fb0f752fd60ea848897e7008419989ec97e307542858529136e2dce12c8b7297df11144bb41118222153c25a4bed84c214cc2ec4beb94be25ac2114be991ae0ed41d4877896c703fc5b14be78ace17d25f2c5af03f11b2604486c897c7068c0914a3f84862c9451f821297c310a42fc43ff8aca17c2172c3ff05c92f7e1e489c900c12ea62b88ba897bb0bb4006467b8cf6184a5edc6b709212f6617684ce97af06642cd4bd5870e03544024bd38b3a16540bf81c0931f06e44c74bd1847a036c33386fb103d2f3e05d8062979b128c006437786ee0bc251bc0eb01ca04f21a5c34b146d29464bb8ad1017229423e6c41f083a02643e64bcb849a2f263348298978f194430f849912512f1620083e0936b09744da4873913e21cc5e1484f880a213a5e1c5d90bae2f062258a56977f06e414d4bbd81fe07d25ddc5db10e6175a5dcc909141a2c3a374c4c90dd2132a0adc15b00612ede2b985f0976b0c843084bb384ba25d25d8c15304552ebe2da8736975b15642ad8030956708c411580cd15652eae04c802097530b9c2664ba7888a11040104ba5875e116c4514ba3830204225d0ca570bb22e7e0c181fa973b11642f94b9b86ca0d9c1e54b9987be279a4a2c5a10a8e134c4a24b97920e1fdc1004b95817a09aa5c9c185030607f256ac4df15a92e463df850a962b16cc58a47cf8f9e160a5c7c381084a208420e8b8d81622d5a5c5c03b00e926e606a89b8971316bc26589d5170f06940914b8587e2228a5c1c441084517a613e85e89703143c28481a102c12dfe284850d0952067c0b04b7d888e112452b8a34959b2b342eb4b7b8fea1c3c2a388c09273044c26b84b687b30b4c1fa8a6512720f62291c5af01a6148a5bcc37d055e0cf25bbc1db00192dd62b985f496af032c5ab4b73813208c2172c2e507c12dc62a6873a875b0eb43524a078826103c0628a0680e701cc0064b6f81a2011a103c283039e081a5b6c90b0b912dae2e48b69910e21fa5b3c7bd16cb221c5804b63823a04fa5b0c88713bd2d7e0e7872c96bb0d6419f46198c321722560c72d047a2b025adc0d105192d6600d845696af01040514b3b8be62cec2f74b558e5a2d4e13880da96a315bc0184b4f82b208aa5a6c375084a1074058835f08ad0dd61ba835507412d2e1348425083a02c41b184568d1b0fe434685f89693014c03f4b47817209b25a2c3a707d6237c2d682d705aa195c4944b4388f615b42f74b418ade17c259fc1a70af12cf61f581c900da014c3f3864d00fd29d653a87e6967703444084aa5834a00c252dc3f514b523562ef8b3a8aef16dc552457583922352229c575005e15da227c44f003a114a1d6c5a9075918fe1fd863e8d2f0fcc34b4b3b83c2008a53ec5b714f91f6e2db87da82d316dc0b446fd855a1bf2540c3f11501094e2da8252967316d455645f98b6e17e259bc5b7114127ae1c389ea9187125c4614a6589a6299259ac54d0bc913762b084dc952716cc54949ef894a27ba56cc4a915b12ac62b38ab0961b0df45864a4b8082292a447c88f00612cce11a804903ed2cc621a8936965f117c215848c965b11944694b2b800e0182511c4d914452ca611e8a66964f09f41a3887e964b16d412185ca964709f45624b2181d6048a539ca730d8d2c7e0718104963b096c2ee48bd84e222f258dc1c904052c660048060962f24342f24b15886a17220b7c16f02e20a721c6c46907192c4e08580f28c7b0fac31e4b1181c204120d6c1ad0c352c3e22f887e961b0abc1794b0b8a4e175a584c69b0e1a2202583c46507e61f9c47289f0960b16d412681c903c92c0e1d7846d114510fe2d98251087e173221ec5b3087a0aec1da41b7836206da580c23d0b952bfe03181fa95fb093c14b4afb83aa07ea57cc27d0fcd2bde19d841c95eb208c2f34af385620bca17cc2b105f12bc6086813c95df02841184aed849a0792433c5150b66219a575c7f50e1e2302574c40500c92b9e493887e95cb10d44924ae3855a0b22570c0a108452b7e2d98957086a1b6437d892495bb0ab41624adb855a2ae24adc9a30245010e02185b08ddf1ecc4ad419184e2073c377819104212b660af850e95af07540fa825984ae0964010487989c2209221cc81710f210e256ac01506312b4e354871094130fd45044ad188020f12567c367017a008212fc5db0bae097c4284acd8f7e098c2ed44dd89ba047c2644acb83ae2b260ec800c875b0eb40e885fe958f017402f80a494bf297c20f4ac5839207fa561c0b900c12b0638a87390e7a0b6c3964a058efa28143a34abf827a2af62dc813a836f06dc3084abb817a02c41174ab986ca0b1255bc35706792ad605780a2956702c40524ab18942133a557c1f703f608240824987872e261a556c24d0ba52aae036807e94db12842b58a6c9553159c2f8430380220c0a553c3af08da0f52181c2cf06052a9621a8a850b5617e2551c46d0bcd2a861d7845b07a92a7e21a88d6953b10741c38508953715b423b85f495331bec33343ad83a60eb435247c585721f12456c6510d3622b254bc3ef11b92a562d9842f0b992a4e1d4842f07712a460dc83970b1103ee12480fb03c505ae12481e302d6) (q (ReplayFast.packedGroup 6 0xc42df826f033e06642cd8c6b0012002c15f82ad0b62133c0ef820909d131ae62c82c509ce137c65184ab01ce061c11a8ca70b9e329437f85a50ca231aa653c7530f421eac16d8728994b2fec333874b0f2e2ca43904ca38b62328c45f820a994700340eb820a993b0c2464e800905561c2264ecc3719420c242228363058a327465184df0bde0e0421288fd01452fee62c8bfa9947328401847098e121092650c02d019a25ac2124c9d861230dc222802f005625ac21280a309be23f261bc30906c622545718c3700160024641c5d918db295c49a4c3786120d8c1658ae3112a30941348c37084e138c26f879918b22fe41378c578b921be4411879b1816179261bcbf900121c24137842508b203542f6847308ee216c2678c0518ad2fee37d85c90f311c2605880cd01451bbe12c81fa861331b462e86ef19420c24649870917f632744d78c82861332846368c5d0dde1c2401781a7051230dc4d7831306120f1c5c58819090d3286377870917f6327e57b8c998fd20032636cc6d0ddd320e5ea8c369873138c26f857c986f143411384228ddf320c5fd87091872317464d8c99001200c452f8387187630dc3774c9997f61c2461c8c5d1932327615f800c993326bc21180a3003a006c56e8b808ddf1bbc64c82c49937107420f89af187630da641cbfb0e1230e40d38c970f661bbc199800d06260f1c02e8199033e175c64184e7020d30e61348c39192e00c420e89eb070e2b8c64cc01f16fd325e0d3815116fd23ae4758b34992b1fa44c3841c992700c41bf8ae091ff076447f4c918f4e1e8445b8728991f323c3ba85b70e7d323e2da85b30e61323652583e6990b0e941c4485390a61d02502ca050e39320e02e805b04ce061c0104c79839608dc1094c638e7a1ce4397873b15be1cc251fc02f05191c263848bfb18c62faa4c3c2ab00191c262eb870918ba2fec51f8c85052a31e462e8295005e121c4bb8c8318b213444c3879a990f24bc6434c8b804632265d78798990f1d743ca872114461e5a5b8cb710e71321651f8c5d052a00bc0d3819918e6166a641c309057e2064640c03b001931fe02e800c98fb0c2463b4c7b8e961e6c62dcc5b13bd31e6017896b083931de15482f098a71e9c2a687a0947f1c245fd8beb019a314c22c84770bda11cc42d8c730062033461d826f0332166c51f82a9057e0ab42678c758f2e1d743ca879307b21dea51fc087001a01141e388fd0b721384379873703921e643a589cf147d31ce188835d073d314e3848beb019a30ec20e83570556314a53cc4e114f131c62118c6f814200323e4c1130f911c263848c6d84d22fec2118c6381420894626c00d055a16c2384c70904d230e414a826917fa00c2384c26908463134015870909be23f455a85dc989b00ac1348bfb08461c2420e826f09a2318c6264c3b807a30ea631c02b0e121164137847309be318a635c7e70ef5318e5fc8c0511fa315c156800c98af16c40e387930ef62d143b64c5597f21e6c2f3870b0df61e644e78c288b97273c2e54709858e0b2c004870884d7007400f826a984b0c2415482c697f72fec62e803118ae31545fd8c2518ba00c41448beb043617744b5841d08b202640ed8199033e069c1378c0918c631a62688c4b09ca1e644e78baf0f36319e2f3870b0df6172c632c24d0e6d318e604800b18c62ef427482c3004204040c34c6389c6166c1ae82c498ab2fec62e8c55006131863b287a70f421e0c3d583d980da0f6262fc3db05e1317606a80cd083d316e50680fc98b3273c3cc49878e961e5c3ca875d0a86261a62acc5518af12a46214c5580563094005800717d6028c61d801d18a730dc1624c5182b203ca627c28b006130966128bfb001609bc2688269058e2b641848c4f01aa00c41448c4d89be3132627cad904de1344210809f0062069c14489ef189b139c625c79b18931c843c98795166a311e47588b6988b179c2f28c0d0a8e303a621c1a7033e142a612c00b059209a400e8c2497f32fe43cc4c25984a30e606a80cd0841309600380a308452fee5fd8c2518720c4c016800714be30ec1e34c418f3230fe5d78c3d80461d2a61dc0ad014530e60168bfb0016001c162801d0146297a61bc313078d30d635e895698671ce4399873b14ca1cba618c4cf01d616c2617c497096930b63a383a70e8930ae189830907c130965fd802f005a002c00382c904d200740518c25052930a62e48c27886a1db2612c47708412fee5fd800b09c60b141ab8bfd083a11c426d845915b2138c13784d10f36307c611c70d0bcd30863868c1f91d2305e3ca877b0f261d7416988c298171e542a6879297fb11dc20e4bfb83b62ff46048a5f043602641138bfb182e1164238837f15b2307427382c3181600825dec20917792ffe3b28bff0f5530763cb879b14721c34474879518371dec3c98a650eb9306610481f4982f076c52f821b0132089c005841d06560b1401084e71817300c6054c158f5e11943c14c138f363046232877a981f11943be4c0d8f5a11943c04c0b805e07140c34c09894a16c2603c7a30efa1c8c3ce8b2d141a2efa5ffc7af0f061e9c3d08b7b14c92ff65fd800b056e13441648269058e0d7456c830909be139c5ff847117fa175c3cc4bfd88b209bc5fe4c058f2a125c3c94c0381ce16c25fecbf917fa2cc42f3870d11d2) (ReplayFast.packedGroup 6 0x337462583c700ba00340b08c4b02020f1c628886f135e085c56c8cdf09ca33ce2688cf18f36312613e8c4899df07542d84cdf89d20bce10485be842f116424583c700ba0bcc23b800d15b2085c63a4c5180ba017c6284cdd98120032628c1d5058609640108bb10019312e44a816104d22b8458e84d1058e138c27384df001a2b64615cc5917f21e4c3cc87970e421e54613854103722fec66f4c2598a200c2188c509198215f20b0c1610622175a0b0c4bd184a05842708c4109be26bc162801d06c633742708ce1078216e460486f29447288c3ca4161984a12f461584e3198a26bc00e801f06c63384200841d0846122c4f08487000e23f4017855902c1276e01789da960f073c5834c2b984a12f461589af058a007400f8363189530763cd8c111839312e6708401083a108c24589dd13c2121c0038c4b11f905860b0850c99c32ffc1e34c2b897a139c3cc8c7b1856338463d8c0f19db338c3a54c2b88b230aa670cce10f5d3136241800c984b0b1c26f84e306260b2400e8c2504d2225425e841d0846313447e89e099d71d2c1418c4899d3245c4924ce78f5e1d543a085b5004524466608295122133863aa87a30f5a293439544bd8202339c67084df135e0b1400e836319ba16c425e85f099cf25b444a85d699c304046708ce7135e0b14437801d170611e423b89e100622d0447e4ce78f3204042738ce50be620be2f8847908ee20ba672c74b0f26338e3cb8a4d0e411d3e2418c7e87b31d0c3a687510e8e0f643a74ce1856e225416482c704d230941898cb519c2338c5fc876d0f32264c37f868f126e1dea671c26b003a337400f85b117fe07ec0738aae99c31db421a879899bf1b642c24a1194221d641fb876899bb108c245894096c32d84422489d913a211240ac1131029264e2e6823d12621cb2179ccb513260e1417946938f421e0c3d586930ec9336e11e824d0e5929c6538868a90ab17342e488550a2a21143a84cd98e9e03f43d34a9f8f4e1dfc54f87708ac7179c2b1854d1959335e1c182f2808301040064cd584e21d52669c753086a1d12656c2770e99127624e8776953b1ef4656429586722a720adc15b0a162a9414a4cd1883e108c23b896a999f23743bf4ccd8e8e09c45024b858ede1da45c2875699971614664c1b90e41331e2548c80998314240d0850e99671ef43a54c6998ae151c4ef875098af277c3a64c4d912a0b24134801d003e108c2458b5713c2001c1f289dd090e312e286802f02c12666015857c86130c245f58999078d311664083e4987312a40ad850a97ff10744cc842296bf07245af49bd8efe158c4324999819e30ea4a5c2770e9521be4d782c506c610723cec2770ea5158e13b874e8623110c44a4309883a326c016896a842f0ffc01841558ea6229439f41398272151c2a1879c82731e7c2a687a482030554080899919420ab415482ab001600241848363084e09bc43783c3077a110c5d382bf042e316418881390062062c2b18bff18ae31340ea8bae8ac729e42d88387129504e60d381a3099e13a42b181390b7d158e13786ef198631a410d84590849085e0aa8101055a0c244378ba71332328415482ab0ac60a4c27281990b6232e410b45638512158c3f085ef06f600c2437c1550202266465082ad05560c241b182cb09ce137c268831104de312a188c7e119810406080830906c633140aa842704de145c16482c508862e9c18884df02ae26f465985af095221bc20a8419178a08c411a825919121e643cd890d188921be28681a718720e1c437800c937b0a2414589bd0061062e0c58bc492970894212410186120d8c6628155084e0b2416283c308862e9c27384df18b204046448cc712961e6418f85c9118f301438086cf0f2a1e5c4f18792820307543778101118d331e62c826f1912315c3cc494b851207146638cb9129616c265cc1d51971331e10b85b10956054c3fe818708ee086c2124cc589c60b12661c19f0332061a4ccc2ad0556143c62187b3044e109406a89988fc30a243f04cc1884a08942d84cbf82ae143a2b1c289051600c423b8563071132f6232877e994303546504cbb8fa616c265cc1db020d32de2d784a9194526f623b856d137932d623983e08ddf07543774cb39886055c285850f067215f210bc223042e061a658c0d5006132be20a8509070e15f2656c8c10e8d32ae4268bbe95832b0439f4ca583ea07f40ec8062959316c42418ac88e13002419d8708992f1ddc346874098fb0354238885b0062069c2674c73817602f40fd4c6b80da1d1a619cc330e7930de3d387650f061e8453287aa8a03069c2f7429581e600320aacc370612055420a8c9701aa0a5406a87e082ab31f461b830918e631ac1e18443174e0afc28084e7194a00b401580d1019a30e40aa800d008e07646204c3f804630fc3a94ca5974e0a540d38155194a0a52280c309186e31cc63582bf0626139c2f781a7051a16fc066820b084a120c2808ca9917e0032653c237194d32966218c97001a01e42d78419008d328e023800c98d709a46358894993b21143a54c7d986e0c2463e80d5082a11c464b803098fb0c241b1851718fa0c4c1f04c7d86c60b2c1de83e097af069c5eb4c37986e0a3a639c363135e0b14635c0090e1130de1848c3708862e9c1de8363084e327406a85ed08e611dc63e885b18e6)))) (q (q (ReplayFast.packedGroup 6 0x304434946598f061ebc2328bf6842b071c10a86590e162ad637d8c9c8cb32a7455a42158b9a1be44118659153a08543aa4c21991230846738993110e2a72614cba7185216bc2548c6f149d30a665f841918512ad611e8754930f10940988a4f03ba261a511c4df059520be27182ca85e703b420b841506c60404268882f05e611cc238847514462ad427384df15c600c41888c1f18561ffc3ec4c2b89a230aa55aca2301da0d8c1654a2381da105c0808ba714460afc62a4a2381da0ef4179847506c6145c16283e513bb002403a44bd8f361e5c5fd86d90e42288c3ae42f381da0d8c4ee82f30fb2176412e84bd0012002c1568c6c85e7277423c8477105e03b420a836309a20bcc57182cb09ce137c0188cc118550bce4ee8101156a20bc4ee80ed174e0ef40808417082a31d425e800900160ab415f85b109d20bcc0ef4c9991e61e5a63aca4f0b5e32fc63182bf0fa5318e22c8c7493bb20bc076836313ba1f642218c9913b60ab416584e709be32bc6794b4f92be30f24eec82f01da11641b189db18c60b2457182cb09ce137c4ee8caf169d318e4ed80ed06c6145c4178ba71932002c1568c6319d6274453c4ceb81da2e9c64c82bf105e116421387b30f8e14fc0ab8cdd8f362a7438886b718f61d943c188f30f55318e0768ba719320afc41784d113ba318c65cc1a90f253266076841702023152631c0ed082a1ecc286815702c131560b08c2982621f44527482f81da0d8c08084e3198a0b2c00483bd078620bc614847500ea27da614c4e509b6134467880ed06c6138c1658ba709ca331426d8459084e1ecc3e3853f02ae1e6c5fbca9d0e1a1c4432886b7199a2fdc60dc7430e3220543af4bf787e2123a5f7c1a1033a133a55ac47708f22edc01847ff84ba1ffa098c1db02a608ca076c0ed00120aac15685e10262107233eca7909d117862ee8423091616c410f8ab48263178407682ab055a056c08084d1026211dc23c80310cfa0afc2738c988cfb11cc22c8bb718e904c609885e108b203b415582ad02b619f43cd894b18a919f61558009057e19f254fc47108ea00c24e8c3870af519f6211848b17fe0c244f08ab517de16e400d8c2913a23102098c0ed0556108c04c848b0bc20ab40ad8101056e1344098847708e600c465c8cdd09ce1384508867d153e33bc6314a9f942219f45fb86bf17f231643cb87bb0dfe1a3c60d8a9e99bb134464c8bb709d132e622c82ad05520afc1608021029e138463a4c9989be30aa648c93b0a870b4c3ae413181da0aac2f08459055a056c0988bf918b21e6c3cb87990f2a309c2a18b6c9853138460e4bb18a861e5a5a7c2ad0552002c53c879b09a230dc386870b11d21bec6488c5917f230a2098c0ed0556108c04c848b0bc21164156815b0552002c08082bf026200c41c3847114f23072229cbf908b216c40ea8453133721fc3cd44538e161bec3cc87970f2a267c39b4131855a0aa415f82c10042053c27081bb08a604c411a82591761053e0a784e90b62087c65c81870336065c26745e181da0aac5a784e30012266c165801d0bc1266e08080ed05560ab40ad8b4f09b6138c22c84d119321004417899a993303b415582ad02b62d3c1844c2180461d4a4cdc99b0f35307e675879a982f1e6c2688cea969f136c27280ed055a0aac245815b169e33ca5d5cc270b992d3e23b89810061266e6108562918f1d741fd876c900309c43a545638ac6178a2e5c25904550a561d388a28263053c0988186842f0de41c3859a82b7122c14a8cc1006103b60b0821702b62d3c11a80ed083a32545d58801063e0d5c604825d198a322462c8799118e172a076c5d701d906a63bd87970f362dec60b40ed82c22d3c0ad89890846088410f80990916085c0808c991812266c23b80310b6203b46028981191208d426881a9058e139c66e85f083533014644823509a2307c27382c3004205f40d48cdd8f3214fc2e586ff11d21e4c625c8f70e41307e4e282c4933705845a7815b1312108c10f8217046a3264604845913362ec6644879b0272178c38586fb0b961e624cdc15b02c2085c4c484230132122c570845909a2138c26d82c70f362ec4238899a976301844bb8486969f056c0b08217020217745a78c951756076c5d84b4f93122b842458c1f08ee00340ed8b4f0061307e4c484230132122c22c8c1f1932076c4d1822b02a60564078802100620e0c1c38471099e322462c8c1d05861e646258c28993326246384c1f9312122c22c84d109c6136c63881db0456056401884710f36266e60f870d1816178a0adc161133632643f4841d083e1f34400809f03020ce400684a902b53266080816119ba31c4080816119ba250c3e885b093370584080899b19ea326267cc2290a1d33d60808161133633d46384cf78a1e08a42d84cf588361f441164cdf8aae17c266ecad908360c4a4a1c5af0836250a4cdc1db13350c4e0ed831298a307042cd4c4b8df2208c3cd8c378272178a5d5c41d083e0d5c5d54c2587060e1c267412183b6129461281210061301e3d1879f04fa301a349c7a30e561d9c52d87848cfb1a4c33e8c36826304c40d4499f849a26c2189c15f0465085e0b0810103aa312c10b836307862e9c12c899f0ddd085e625816103aa085c18983c10b7226bc0fc85b115c2039c006421782c2312c0ea83c700ba) (q (ReplayFast.packedGroup 6 0x3061cb83f10e96134435f86c511d21bec34186b70db6327412a82450602162440e84270bfa06c464d8a8101821ed262ecc5d19351fce13887f296f72c1c3cb458b960e13443cb875d0f361dec6088c1b11822dec2c5870c994f329c3a94d19883e10745868c8c9837306c3cb4999805a2662626c7530eea1ebc39f879d02d1311e1b3853c94fb1ddc53e87849837151c3cd48ff91d2306c3494215987617ca051cb0700f623fc62384e7041231346a18483041234642738c29042a028c0064c4791fe139c03d8b0709a2311c69e81a8988f08242738b07188e31364d7886f01da1074160853d07862e4a623c4e71a7a082461480a3189a085666281d900ba08545d340a38dda028c17b48ff80f62c1c2748c4711fe350e2f985ef066a2cfa47fc4831a8603b416182bf0a7a06140c188ff0019350e2418405078a0f2402e800d0e1217ca623c07b09a2311c60f4cbd880a16fa623cb0709d2311c07682c3057e14f40c2818311fe3132623cb0709d210141e4805d090600344ec81eb0b7d22763d28727188e32f203dc79900f63464583874b0f2e1e6c2a38bf91a321e6c613889c9a332c1c402c5f3171e17bc68c8b431009338e0bd817d03f51f3e3e785c8931f263c38d407b8f322c1c2688ce309ce28445fc875d0f2e1db4613877b05a60e9c1cb8c9d0dfe1a3c33f869b07720c1403d83d699c71d2c5838ce2965b28443ae87970eda309c6088a610ef526a63cb8795184e1dec4d48b2c989730443bd83eb074e305e4ef870d0d362372583c793182e22143cd879909c6312c69e875d0e961dec1698283160d34f62008d3c9a831a7c3724d3d9a7a0f8a625cbf909ca309c390874b193a1bfc3288814982f312c2728c169a7f0a0c3a24d3d87c22c345c64b7196e21d02605cc0b0f35312e27284d10bde14fc3c98c050e9634ec6254c1b8ca223a460d4d278ea61d9469387289a771b1c32b8d1a983721dc60d4d398886212a5c7c5ef0be62e3c59f4b8d883a2e342124d3787020cfa69ac79f1a6720543934d31803a0cfa51fc7e70efd0cd60168a3e814700b4004833501461092420c181108134be661828c98ab0e141c08c549a5b00b401585789a5706140fd4b8f870a2e3a4f1c49713c534a62f981a71a3220445c780309a4308f43a54c9b99363482693c2d31a4b20543fb89389a470a2c673800c91530d6421242ad8ede0ab44544c3b883e0f2c0668c3a9a43107c61d83ca8dd70ce43754295852a1d72179c41705e50a563c9876d052a1dea68fc4731a2630bc2f985650062346623980d1019a34642124d1d984e327268dc8150e4134661868b589a2f0a2468ac5370019056e253833b02b5253e050894f15dd30a600d8c289a2711cc2f740db8f06036c3a34d118886176c2eb825b14ae0d941ad8bff07952cd61a38b349a1f1efc2248d0d8fae176a685c15715dd09fe13f838e937702644dd8b72994b040c6524b7d96fa2b32375c6eb19b9342667d8ba6932b265456540f78b3603dc2864cf58a5233d2683c1db046134160cf822c97d7110c44f8b0b0bae21444b380af17d60f2a681c9b70ab60542680c8e119ff07742d84cfd84ba055c65f85af046133ce2958cf299f7095c08181d503e933de253833b0dd533d61998ad897f702ec0104b6f83ba2fec5b7803096e707545b9802099e7095c0df81570206061a678c0a103ba2fec41f823308ea33ae0ae80308a6f12a40ed853699cf07745fd4cdd974e1f32376c4a70dd92c7e234846b0f6a17f421d82510b992bf61998368836706cc57e417582ea2c7a662c05d079522ce3d28a1b0b051fce0e78c791166030c01b87f2997b1ef43a84cb98d9e1c3a4c7c23d131d0c361f3830d07c5321e63a8ba7123530a602f8c2898f7090c0e5821098eb2e9c20f4c6d867e2b8262ac2b5001930be23b87fa985709743ec4c0f90462bd46078b3519792bbe0ee8aee86230cec15a8509070a0c42444c8890bc930a65d383ca9843107c20e8099065e00825fdc0a10fd2293c1168425174e02f41ac845685bf0b7c0064b59961a0f9a33ec4410ddd0bce5278ba682c30cd4018414f803e2d62080c90f0462067c0b140ed85e604042f9816109be03b41b18a23088a26bc1798425029e0b1400480a3005600b456e800b0a2e2f1422184db084e19f43d9853f1826337233ec4db097b138426f857b0cf9053e0b080ed06c6288c26f8add135e0bcc21282c50016110c5d383c30a2e138426d8427020233dc0a785cb18b229e44178c890ae212f2571cc870e0120be018809f084909a6608887e82c30bcc08085f317f60bcc0b080ed06c60b2c16484e7105e09a4212844900122b8c2688c21014600b41888c1e98430584076836305962fec27382690fb22b8c2688cbf19e12fee0b082f316952fde1418cd48d271c743be877f022630ba32cc3970ead0ab6089871a82c30bcc08085f302c1085608181f882c30bcc07683630a2e2f1410a844509a219640b0800905560ab415f8425014600b41888cb88cb30bcc07683630a2e2f1410a8443174e0f0c21381010b96322432c879b17f61c2c6098c368cb32e9c61481570f8d085627284d1042a33c22e5c6ef03aa05d42e5421589c626bc1798425010e03b41b18517178a139456e8cc508862e9c1e184270f661f1c65f853f028a05dc0ba8c2103f6196410a85a318f6) (ReplayFast.packedGroup 6 0x1eac3b286b90f4d2cf61d3843512412a3612c802101320402540ca0b0201299616989388fe316cc3f846bd8d7a2362494c419045d244e01884790be516160e68a9b006600c22c0ca4f02c515d6125838e836309e40d8829a85030e5c14042d78dce097a140c1b70b1109fe23c828b0be509262488581053a0a6c124824b050209fa16ac58512660a72013c737183e009c3b6879b0f26304460d82d50e1a17a216ac77b07d60e9c3c986510d360f4c16b82d5039209f44944027804e1db43bd85750e6d1ae62a0839714ca134c4894575967a15d41378b9c88cf175c61585d8804f1cdc60f80270f321e6c3b684350f261dec60d8931110e2302013c799183e257c5e384090eda1dec6138797074e0fac1268463139e1e5459c88670dfe009c35c446397fa118a013c7970f2a267c3808703125e1b3c35b8467004d118e3fe80330062073654081dd01422a32019c09f0626320a013c69b0f263014193861f004e118c0e68032990700ac23c8d2318fb0cec4174a818ade057454084a718bf0cec2884bfd88ee2a6c19c856d17fa10940a78c47044e1432019c3d300662962193c7970f2a273c4ab832713c531760a78c46983f2f1c60f8c4f84be111c22487d510a2176261fc1dd1372293c5a38046983f1cdc3cc877b0eda307c3cd83a71822309c3464c358bce178c137853f0a6d30ce015809f083e10941ac89c7029e115c11880bb16de30cc19f800b02c530ce19d815f001930c63b487750eee22044438930983f2f1c0a1c981185e050c603c4790061050e4c08c4f0be504fe0a1813f032e049a326c8b50c9a2aaa5a0cb4100612f1e3a5876d07ae11645e3877a97ef082427385bc978f0fac5dec3a7123b237447288b48fe3209c37d86a5123a1fc25d2c3eb086a16cc1d8884491fb349c3c148318b3a20c42cb4649846e23f22bac5750c921f6a5d0c5410ee101be24d806e8a5f14bc67e449785da125a3e4c4d50f912de62538cb694a320145284aa98ace344c2508aa910c617bc23e885b099e00c40cf851118860d6c5bc42a58b6e0a92184c309078926ee4dd802096df02845b747f18b4a1fc21e7c4ad079d0a162db828486970fb41a54a6187ee2982237c2d708dd04060ea8100971312946184b59803e2e82181c4d706051ab60ea86ac8b97007c2e54497894631f2088c49702212d261fc8b48959f002c5c44ab78036340a540c56f1a2d29f664987e88e131c2457b47e181aa1f82531c1d7177929460c28a50945b0ea45f0498f87e22e92468c443078922861c18c5e913b0aac55b4805830a2b3a233c467091d045608a84b487af20145ac8b7d07ad1a2611a85130bb914e645a876888730d6c29c43d788720f5c03d8805119e1a242dd84031126307a40ec7ad0f3e04e444e46898d12301a402c3d70d251b9e22384490fb221442ec817d0d2d10e65ac858b00f610e44b285bd1096082c22384490fb206fc42886978b3e27041cf443996b2162c5af83d700f61b9c5fb858b109610e4516895f084e11243ec8851037e17642cb82350a7e20143998741074e119434b480594fa1794386864511411b9e3a28747185a1d542328a6287af2d6440e86e716b201ec2dd881d150217bc2f981a704de2f1c2b6828d019a263c213844708920e8451a823512be2d7c20383d7100a1d14468872c87af257c40283d718652016402873298671da43988bed914a21344aa4bc79a8620765ac85ef0be6069c14680cd10392e3e0368768903b30bc442884b084a111c224881d067e214400582b319052a062f78b8f0be62d0c2b78a8094eb17bc2f98c2f0aca2a0249bc9370eed281650284d709a61c9a502c76309aa1c6249bc7410f5e28143aa48d180a629d2122c77d0f021c7426a824487af0e9c1f5806d116a193c32a88270c521a7c49b808307ae0adc00788d0945b1da43bb873104ee28b4506886497270cd42fa4b8d909a22d60e788b496b32d643cc4b7b8e0a18245a94b5997f2309c64e8b578e0a1824583cb530e952a062018031019a03445ac842481fb2114382860901f91b463688bca90832a143a041f9941607dc0fc826b1081282e01e80ad00c51fc60e385ab0fe207da502c1cb1509265e3c18c150fb506a626b872080f701ec4b681a8900b1d1c0b48768835320140d485f304de1cdc3a581690ed9263e2f785d709f2108247ec2db0e41207647e881c92bb082c20385be903b002469b8424900b01ec0d4858b0dcf2df46a146db888e1f6452b81830bb106a60d486938e961cdc3cd876d04ee05a221cc7370f36257446a430d947a0ed20d4c07b09a20c3427384390f26162c5be81a8861b0c343c944398412139c03d8d19088e11243ec8a5719490c3603d858b09d21a4c344830d08062e341f082af06fa0cfc00e844716ae107a0fac183172610e40fa469396fa01ea344c74b0e421e6c6088a0a8b172fb43ec8bba887300fc031407b80f61e4a1e7c73d0e5e30cc61a873a848b1a4c3fb8a048183265c4c740a38dce2b1203dcb07018220140518c8900f6139c61f407b80f634f4060c799160e03042738cec81831e6403d858b014632242688b7b0e961d7439b877b05a6072c1f883971002091406088770b4e0f3c64e8427083e326c06685f2879f1bfc37c8bc708c610e2122c8010e96072c29f85490bea31742138c9d129a1a2437f83cf178d))) (q (ReplayFast.packedGroup 6 0x313443f870b0e261bec3048993086a17a20a0c00f00c60f5c23a847102622c2c3ec8415156e00c2031c13100c62594007408183aa16c42a9800d0142020423a8b990062011c0f780ff9a0a08c2031c79b0262313c2bb8063028207542d8849509ae0ac422c887f0e1a23a407f875c8563003c68081d50b62313c68c8311029e0ac425580e701e2238c5b985b906ce0d7c16bc59f0b2a066c0e042b185660ac448640ff85ae1dbc3b880ff0e35135e3d087290eca314c3d384d711ee09f44754577801e05040ea855313b220fc22c847108ea1e6c018800d04fa21fc0ae871310922bba16bc8c7086a2b9a0a0c131189e15dc3b640ff89ae22da031c00f026225943cd813109ca0b5c00788cd03aa08242d881411a02238c08180ff151a12ac00e82b30562018c0fb823511b6243422c8b6912232fe45d5490d991a109246dc7a111b61e9a0a0c01703aa16c424189d9028120fe0ea89d9090616c4040800c8283003467880a1010220fc23a885b006206f40a048cd919a04c2477c6fb0c69236e13e8b34919b1db427282d70aed154e0ed85528aef1e64292c4350a4a1bfc34785770e6d1496498873686230f841f18b0d06210c760e48a84826304c4292831d0eaa33543d187ad0e5632ac40a431d8a4a04c41eb84590a5a1c3438986510c12233436988da86370c7418d835d0741236e6568bbf0e45233669a87508da7346c3a545258262003c292840307761a4a31cc27d040117a669f8731114a1d12296cc690bd1149609883d708b21e6c29287730cb21d5c3a289df07fa1b7a292c52518ae1e7c3af871107ee0e5c5ed45258f2e151c1fc875d19660e5c36f426d8da61492098c00f04da04c42968403049118be502879f0e4613643af452d84da14b409f4559884a2d7420f452d84da04c43e682498ab21db2098c26d1a0209243cd813f001e100c3c983e90262116429645cb94361242296c7970f2a1d741cb862e8263003c2018d011a32111c22487d90a5a1f5403182cd026114b609c87930f2e1d7413e84d30c7104c62018017191a0f9c03a802b01a208bc09885cb134a198c0938abe874b10741c4844707490926136800f0a5a116423a807507ca0b3409f879b027230dc38687110e2623a435b8609119a20943b68139180a1e4c3cb873709660fe412448cd980a134425987928a5b0f8c2968a4b00ea109420f802d16b9219e44987970f2a1d7439088d30e0e2a42360c4e90b7518e63c987950d82230a317c49110ba2672032c0b900c917862f085dd065e1f52296c3e107c60abc188ca4b084909b6007826d03aa120c2d889d90a5a003467880a1010220fc23a8031151e0574577825904ae0ccc31c850c84db1db44af800f0c5e170c21a826d094e12a4006879b0622253c4e387e88623028441f845908ea0c44018823502ba2bba136c62f04da003a420c18302151fc620187cd89ce16ea188c90d10fd09b665d85c306760c442898c5d15ee108c22c8a9f0132057428881a704da08ac0e387cd108109b60c2826c8fb7061431c47cd96d22c52337c365059518be3cc84679a1e119a305c929197d174e47785e488c728f42fc440988ca1f6a143c465186d003e007877a804f09f4143887f0f6a2c7c2fe870504a219ba007c76d001e2f1c0a18026864f09fc0184027804e003c2c583eb0f361e646088b3c801f1db43cb8327001e2f1c01384630f262fe439087990f2a1f2421a8ce8864f009c3b68409064e298a204c0270412003c5e381d5064e30640fb810315010c9e0078bc7004e118c5fc8409046a0c9a1b8c7e918420032193c3a718b21e4c3cb87990f2a0fac21a85d310ce1c0449786cf13c60c9c1b889208ab31e5c3c987990eba2b7c3ca446383aa096c2ec85db13161f6436d817915de2bfa0f9c69b052904fe3c987970f361c8426a8c48801f2f1c0138463027e050c007413f83aa12a40af860b17e21564018809f046233d412c400f804e2f1c0ea8bfb185602044ed8463178e009c0ea858b17f6003c6158bf9027e2eb404080a1052600c453e8a4f045a0de44028c50827f020422c81d51372035429182fd046a250c0248ae1084e233459640818142253c4888424801f009c2318bc703aa33cc61580a1001e276c0ae842506662dca007cbc7004e0754231858b17f630ac050820909ca17041f48bf9001e0a4c53e8ce7045a109c22c8235165a02045f280491199020624a81f3008e019c1d3862f0d321fc43cc400f978e009c0ea84630b1630ac050820909ca17041f48cf317f200b43e689bb080e04fc56b8049073a0c54007852906662bf4212842708b223343bb8b8f04fa2bd43118080919b0e9c46d88cc90f70e9c43d4b2d8eee1dd448688808f9b075401689bb03e62bbc4dc87cc9377028402389e716dd182e2ad815d17e1118e5e380270c162df4231460b978e009c0ea8bfb094e12a42968bf9001a1db405083eb13761e6458e84350c162cb44a7890f13b626e41494b2d8142075412c81ef0666011c4f384248c170e9c5f28ad700920ccc46684250d1611643054b1d82ea04140c08aee93772fdc3cc879b165a1e4a296c25b0a5a342c006452d8fb22c7429689ba97f72f1c677802692230ccc12c46398a7a311c31c47cd814207543e68ce7084a08641998bfb03ed0c4619d8911062233046578b4a985727640064c1f8f42) (q (ReplayFast.packedGroup 6 0x136c098836111320584007810b09b60d840ed8c4f084204c222bc01d13890d86007810b09b60d842af8943098e10941758c6e86c3042c6278131001e136c20c80d1013e33bc1b08425083e071c0ee8427001a0abc4198447854a1e6a16fc45702c602f4577410b821600bc016829302610b2e0178161805a0a4a0a9c1530461042e007810b09420b2c50080a1024322a4464410b82c2003c22384e105be12f40ed800b001e33bc1b081210216007c0a788ca897b003c22384e105be05840ed800f19de0d840188121108229b2223c13105be076c0b0800f084310641b0ccef18650b7e0b0800f08421e6c09882e705be027c050885b099e2f7426142df801e04c41b0842105ce109420f8359067e0abc16f84bc8843058409884210142089c0068af718ba1f1a210c1610262109420f83590676317422b8c43017621221b0c1610262003c20c8361034a027c6778577084a0abc3e94361813e0d8220cc95b10b62044264436199de107c21289c706b20cec22b800d0176077407f8b6e82c3003c50d8131001e0e940b042e7834e15ea124c4f3197217920b0ccff02c216c4112841f084a1124124800d055e12f40d382df8346133a124c9230019058600685b104920894224842512460abc0d24131801e058426d8c4f19ce0b7c524888d074a04c216fc161189e339c00784db14920b7c2af84c705d6300400642df989e339c00784db0262076c44c8031013e08b416f80bd083d0b7e03b87ec8263313c673800f09b604c4006824905be0abc41784250ac202642648457032e0d9c1af85988493107420f809f12b60abc006413199ce092409889b685bf313c0a7800f09b6132c2638561154a058c04f8cef138e08ba165ca49001d058600782cb05ce05846738c5d169629241b089bf05bd0e960ed8c0886c3003c165816119ce29245a582e718ba092416fcc01029e00345ee82b506b2115c55d8bef02c5058600782cb05ce111c3ea82df05de0f841f38403127e29240b042df888e0b7c2508a0485bf1f64223860b0b6223240ed87d305be2f744c3841903490b9e3f4841f14920b7e2d881db17ba3232165c00f059616bc25184a5001a028467387e9149e1f62165c8c1005e00b400782cb09be0b9c447837b06c20e9467382df0016202c44a8ad485bf2d2c16f43a586c2109c00788c1005e0b2c26f8935021a0b9c49b880b0b62071c0ee81d505be257c17e82b7054a1ddc3c288d700da29c2152c76d0ef6304439b82a504d10d86460800f0596137c4a1841c859723040078361084205845fc8a7482c3003c017802d088e0b2c2d881db03ba1f4c62a82eb02c20e92210c9bf0c1631721b0c8c108420d845fc800f118224ac53a44c397f226a2210c02f005a058420e4361801e230449587e90fa600341b0837d0842130c12d8a63116d130e26184e1098a268a261c935021a04743cd8a3d10a630440e488f086c31fa4006800f10160d8412d88b686c323043f4800f0fa6003453e880b06c2130c1c084211347176c12e822116250d8646087e9001e003426789a30faa0cac1c483610bad29f600787e911820034405892b098e14fc3cd8a3d9822219a495c7e90ad22bdc68a48c1801e23046738a49118224ac62e8bf9147a29d63cd89a993521e62532cc310e6128f60078249849229b4018492b9182003c51e892b09be06941718cba834b132c26381a50af524ae2d881c7125528f6673800f04922bdc00685370ad600c2460c00f1182286e2508a01088e28164648a489403003c3f48a48929f0b8c56744198fb2182c15a84190ffe12f2460c84b0c1616c44a781c7088e1f5445b8427137623024f1c27d0ba526ee3ca8bb10f3524ae3b68a110ef60e9c495494f801e278c4a7800f09c226ec2d8860b0fa60b8c50084cb023e20ba305c4470faa1f6422487bf02ae182a4ddc00f09c226ea495c77b0f36304449549bb8b62107420f89bb0fa5253e007894f13c7128452488c9088e1fa24a7c00f09c2253c21384490b62071c0ed81dd03aa003449189e314031f641578419098e1ffc2bd49e3801e1384417811f099214fc460c7370eda1dec3cd8c11054a2302491c7bf1245253e27087e9129e107420f89bb855e027c4adc4cb154a131a4a7c2f1101600324a1c38106fa131a49bc4470faa256a49ac4c9070a132a482c2970356061c07a89049253135446c490f865e0da2486c0ff15de2dda475c1c91401238e29f888890d3077443441a983521d7246dc8e9119b1dec3ae879314ca1c8245bc1d5121e08ac04c80a102ea2bfa0d4c1a90f2521265b7800c907f082c2de47ef838205cc0be822a8f4f060c08446e783922cda2f4c1c90e6d135e0e48a8287af1e0c3d0876514b61ca2124c033013e339c189800c806700ac0168c7c801f003c03184730066100c65a8b3b07c500ce007806308e600cc68f8a750b7500ce007806308e60f5c26b85e9001e018c23983d709ae00cc01881cd049100ce01687ef051600cc69645e997fa09222bbc02d1865135e23985ef08ce17cc13f8b3f10220e0448642b191d223da0a0c553001904c604c854b0849018e09881410b16018c1eb845917f21e6c43f870b0df634743cc4141801e018c1eb847108b204c4158814112ca135c37384e5169d135e2ed85d712c621440578423067e0c46004800b056624d2158cc8f126e) (ReplayFast.packedGroup 6 0x33140064309974e105437b83bf0a1a16bc0c18d2a8287050c050884f0aae17c41ff8c2f0612067c0cc80f70a562e9c0c583c507960fa43f641c596022ce4396418b935e2b6c28840a1814200b40178477185e17cc2f78d3904de204429f837b0702062c20e8425084e2e9c1aa82250436089c62c85350b6207142bc8c8909120f6420283cf183e1e0a1e7c3cf049a2ce437f87050c8a18244824579841233ea0e2cd390a6a07140c380e7095600542bc840513ad15e63c98c590c5e30143bd875d0f821e9435c839f0e4d0d560508477185e350a050c0a106aa15e460385ee86ab0d541ffcd1f14410d56050832706a90e7e26185ab14b50d56050830906aa1b0c4898311851a17b40668425062215621aac0a1061214fc5f5884f180a06a43d0803108f217cc03d826f194230ec2138441073e1e4c3ff88ff0cd2202c289859f035632742e28296861317bc2f88479051902860508beb109e26042b28d1307fe066441884e500561ee42d887db06120fa41aa853b128217843f6c0490e9619343bd43559062166c076839f07960d545ff47db97d630143ed87a08f732fac2728c050f4223840f887b90fda1f6e2138441073e2f5c2898c050fb6202e69085ce8fff1bfc38288ff0c122d4c3a647ed878a0f2c5ff85b90566003419f826b13a51ee64708beb180a1e8464487b9084e11041cf8bd70a26236c33486ff155a2d523edc8db0dfd1e8647e87a08f730f2c5ff8061056634c20f8cadb01d9028605085ef0be2344c144896d0a6a318c20285bb0b7e0f642738309041607bc0f88cc3174d0f662dd87b90aaa0f22050c1a1034e0f642c080a10b621f6c20285bb0b7e14d40768bdf03d60f223f4c24d03c502860d381a107b216042f984730142182c3edc1a70be611cc63140a185f2005429a8c63080a0c6c076831701420f122c0c4431a22176c5298ac307950f662f9847308b221a44b688e10b6222fc01f80450b02178421383d90c1710143e643d987b231841e785b513261c143048a888bc333441e54581841616fc2de840509d10f3e1e787388aef11dc430456b8b6a2a0a2aac53501d9131626182d30b4e25ea261c2d3022601b453989388983003c26280ec897b1d1c3a28c2d152d125e2b585108837011c13f841a888f002c01882f10ae627ba098c1310e6d106e023841b08ee003c01884218ae625fa20dc00f008e0bac430803085d70a245ba410b99920a5a050c35f074102662b882eb098d019643087fc808f003c0858099094612942508047013e03540d2404780ca313c00784db0132128425284a30b5e042c52480a1083600bc2b089db01fe111c02384cd10b61082023c3df07b6011c0f785c0888f115c4e38c6c80cb111c03244538ca2229a223c00f09be026427084a10216116422342e790062b82032c00f0132129425185af02160b9c1c1800d0062121c05083df07b603fc02385c103de0192223c79b1376219a173c00f0132128425284a30b5e042c173802f001a028420dc2930abd0b9e20d885b05ce133220dc41b006213340068421833a21a220dc9d1034221a400641a5805615da0a7c17504610266085800f034a136c62782a50132002c0ed88990062027c06a89b90626053a1e9c69907a5053e67789c708ae231204cc00f0216069426d82a5189e1164677814f0aaa28c409084c9059a2fcc0868099083611d43f4800d06760b8c24585091422109c28984210f0a12743a087af07a626ac59c4421991e21fc386870b0ca21bec2e48420883710642618030829f003c0d28cef189e042c20d802b013e1fa40068447055e122c0a789c702c629a2223c00f0216069462784db19de116426384cb0a7e04343cd85e30e1a1c2c32886fb08423194488442196461cfa20dc4db054a106420d800d006212f4434441b89b60a940048580854b0e0c1c384c6834b003c1d2800f08a633fc210810b19de16c40e3841b005611d404f80d5001a0a942bd81a514f20abc2458427088d0a963058846834b114c0858421083611d40078cff001a16c40e38cef08b2069416682e3055e28442458427054a1e1424e87ad142a1d9a20dc00f021633fc2c0800d0062121c5ee849717de106c3ff822f0fb213043ea441b801e33fc20b841b0bc20ad4262c36514451306197842288a7003c1d2800f19de108408584c508a61f6c018809f0fd2003419d848b18ba142407684c10dd91f6e536856b02ba144420d833b0fb62432229c453021516062438bdd12b51316210810b001e13142c0848712b610646788bdc8b031314677810b013e1fa4006833b09163174284853f001e16ec23a858105c6101a3f4c0d301aa30fa2c0c47508b20cec376848b056e109c5328581132e1cfa2c0cc8f0b02166663285cc8b031bfc37c868f1046178c59844c58842042c00781a5098a00ac4ed84bd083221a45ee44c599de323c210810b08b200c404f80d50f3621fc38586fb098a15de3e9855f8b0208ca262cc59055e1e6424584270b91130e2b5815d0a2221a42a541978336065c26444bd833a068426444218216003c0178c2507060e1c26384e1164216c21b0c70d0ca20cae39b82df92aa1dea0b0c78512aa1d02098c76d0bd22cda090c1570a56142a085c00f0216313c09884a50942292405087e9024210940a7802f06560b7a090c0a102421fa2098c00f0216))))) (q (q (q (ReplayFast.packedGroup 6 0x1bae3b684290f0d00a6014878f08521dd2368c7370f0e0ea4214868c890f093436842b58b5e0ad2240c481007e121a228c36708a11b6e1d386db07710e9e1d483a70ef11b6e01484290f1d17860e08195033208aa097c113025e23da2acc3a90f2101fe024855900fe290455045598f221784023451f82c219445e441e390fe221c4c9412b849a16d413e893117961c1432286510c12078c0958a6a830f10040c38ad0818303043b9447988361d2a233c6e70e59110628d851d0c250c4628f8a76807f110401f800f12a21104378831108f217ca188c03f001e119c26f83110de211042f985ef0aba03340168ca1169a156418b831909462b5426581350b79119e01f841b088217cc00785ef0aba1d2c0e7826f0dd5112627088ce818303043ba437598e62bfa188c03f001e11042f785f30ace1bc423c84410be61bc406686ed04de00fc00785ef0ace218449e841b08ce212c65083110ab210943ec84490db600241ba826115fe071c3758bf715a91bae20385bb09c21e5c375877a8de300fc007844110c2119c01846ed807e11042f9800f0bde159c40780cd062d1bae3908cab0fcd19364998bbe8a972dec42244d7813e156223cc0d1019a0c5c41040e981d2048a23bc8a50e6111ce25286f288cf110401f8467001d111e37d884487270e4c1404441807e11cc17e803f08e6106c22084590e962ef43bd4441807e1db21ecc6590ee507162ed81c50bad0df602d83ca813b002404e8030862f0c5c212429d8f2e332414e4215842a1cda193c805173d0c5e1be82af0ab10bae69680cd0be90b7e07885b084ff0b8c15a4267892a16c210ac80105bd077648d841e839b0e5c2a0858282b3076c01881590ffa08aa0e2c98b1475027604e855883570c5c26640a194ce1c6204cc4a3013100fe01f84050cee02820c5c84d053500fe01f8473020f204c59d8bc4807f028408384a10ace06ac0e2847708f200fc0188c7717de062c28541c58ace12845f384d70e120bc455884c71712068c53c403f820e06ac05087df0ace128423b84790dee111c1e58bff007e152a0d5c0a10fbe154c0e681dd035600343f18c7c820f028413f826704fe085408380a10aee0bac0e2886f0012002c25185b1159e08240ef42eb842a15dc13f89af014211dc23c8c77064e3384018857307b109fe050827f10ae08544d780a10aee1104175886f094602644174441842a15dc05083a5135e11dc23c8c77064e2b84220457781da294c29a4441979a256a193c44108862b7429a80ed12b509fe0508215135e041c2dc83bd0aee09fc5708c771492256a10ac0a1064e0854133c4db0aba0f642dd4215842a0f2419381070142099c26b83ff17be1224004855887ff07ac02e85b118122f32133c215078a109c468832701421164210813b18b2224c1334215864e041c05083e90b7215dc4b68c5902760f642b983ff084e00c423c821487b315dc2f785f108f20a340d183d908310ffe1ff87988bc333bc2aac05d1491108627085ba820f041c05088af084216f44b685548843041c05085bf077a0e942108c94820f02841bd810687ff202c38187050d6e18241ff839709250ffe5a98742820f16fc19383e907fe0c9c05088af020e109c2218c59027617bc29f87991126202c3808585925e332a26bc5711725119e2b985ee862f128c1784107820e16fa133c79910161c043818705125e1adc3048317037222e45948742820f028423b847906f6111c22c8327020e30a437a89e10fc6003468880a1094615cc1f48bb70346133c1578423084e31643cc83b11015041e1f480a108ee11e42238107006225b45db82670a6a34bc5d383fe827704ec3d54327864e108605084210fc50f6626684a311410c9e05082eb0aee0c9a1bdc4e10b790ce637a8a48862f1c7447987188613093426b41c5855221ba0d5c4770ada0ce43758425094e31ba0c3c9af19c1050e20283ba82771e043a880e5971a2d4a050c0e50142119c2c2831701410396050896d06f60c2407285f30bde09bc2b7828d019a109420f8c75027613e428284271912099c0a181ab030e03d464e8b5f0dfe1c1432286090fd22d520a1cc8902862ad4333414395162d52072c0a108ee11e45a081430c16039209dc7530e7e2fb43c140e5814217b423c828d06f6279c0a1833510b6067c0cc801701ca0c240e283d907d2005c184837b028617842de813b0212060c07683fe8bc30fa400b830906f6050c05085b9027a04240c1801f0f8e0b141ffc7ed07950f6620b86f7077e16bc2538ca2838b25b464486f10a1a144c0c583c50792109c02481c50ea61d943c183f10c9907160e28b5f0dfe1c14322860907432bb45aa40e5895230e42d886f7031628dc0728abd07890c261bd814301422fdc10488cf0b7e01ec23b847905ee0c245a041438142050c2338585062f0be43f085ee85f315b43fe414385f2050c4b68ac119ca329a17cc37b01420c5c00a82f886f728842398d290bdd0c5e2f985f1153611e45a842f98142120c4b68143066a0dec20285bb00f611e42f6828d033e0be41e283c70dfa31fa17ccba70882105437b83a10a1a16bc17c8317100a060c43a437b866a0bdc0a180a109d216ec18485ef0e1215bc437828d16b630ec56480cd077e2de2184c48308f217b4146819f06120dec1e7c9af031614321bdc6ed06ab) (q (ReplayFast.packedGroup 6 0x1f1406385ab07520f9c3ad878d00ce22dc53d8200818f0bfc34a8827105a18ac30486b1076e16dc3138b49018e0a6c14c8493036205b42ba46278f3e1e940e48a86876f1cf445b872e85ff17e439c873d0e6a1cbc39d84d3072e118442086b30d6a189c474892f120e0e4c41a805105fe0eda45bc39710811f163f888c68eab106c44a405b80b60032395c87f0f461cac40a87548db71a6c34783a714221b6c5c2443d8b660ea41fd8a93076a10f4028804d0f8922a60af8d0687bf0f941ef83e09133060c08248978dba161a44aca250f3522461ec848c8af7132449a857a911f03544b84095812a108a443c9fb05fa219a43bcbff17ea108a43acaa310362a9a437c363017a1152436c4e111a91f3e1cb842b0f9d1b4e32886d290d32e843b948678ef624743a54861866a17c41c385f2909b0d941e2484987c6100c579484787e624823d8c78b07e60ebc49043758f3e21c43af425b878a0f1c1b287b081c7096c2ed837501c600fc356c443008d0dd612d85d90bb60d9c0ea800702f228d401086ad007a2d620bcc01b01762aba071c25b0bb2176c1b381d5156605e44ba802106ea02ec0718aae863727cc18d484187fa124a41bc45f13bd20ce13085d89063150449448218f7e1772158c1130bca174c38685a9056112e64ac84b8901f2a9c2368a0e8c7b01b4584863c873f0e7c2d38a5a8fff07246a044c58226072403684c50cf7239458d44878b6a09f40e48486887f10fc23ac209115d11c61f083e508ea11c45258031113603fa31fc3c906c625da0bdc78307e605ea1efc3df01a6256a182c98b08a106d611f875d072e10a446381b50d62124a0dac23f0eba0e5c16e8aa90f2a11243908429118e15fc44984ad079a1a8c182845d0ffe124c35986b50cfe24bc183863f036a0aec33d47ff847e1d742248721002210a4463805109261acc3138084860b00441cb8429075228ac20786b30d6a0c8419186270cfe24bc31f8679036a20d42fe41b58a3206d216ec429075208fc46384490afe224c25683cd0eba1e6c390839708be004451586b30d621abc33f86a310460c1c182840f05760ae41b782dd0cf21a1c46983288e2f01fc407467d970e132a2f0ca190e210e362748a2086ab151c26983f1036611942d3892c83672bac43b40278366116449e80270f3506ce013879b007e1e1c26d807f115e06cc1aa85bb07d2157410489a10a26165c2ca838b091a1ac4351838d07520ec63b6839194421dea1c6c5cd046a10440438c9d03aa08c40b985e086ab16ec1f483b083670fcc013807f091e1acc34d86f5031b1e6c01f878681b7006c22a405d93b232a2013c8af0412170c2ef843f004e101442b402780fe22bc10485c30bbe10fc013805d0eba1e1c1fe87fe80bb33bc25181d5181200341aa805d163a19f2013c8af0412170c2ef843f00fe1fa441086f90e061c1406d88230d6e18243a1871707fa0a6c0d98493071a17940c68391004d208603f8c9c81b7177c3f486f90e0a1bec411860910ca073c2ef87e90b86036c20086348e53168c46e43718f0610ac3bc435583aa16c45248cc5135e2b8203fc6c300fd07b6213878308560dc43bc417b8f5e30540bd887e80ff109c26d8821177601fc01f85bb109e28841f481ed007e27320f6c7290f1e1d943c186f5002201b4521407f884e208403f84db078e0f14070805d001a07a6251883681c3075c604408387e607b203fc82103d2038420283e907660d5439588910ece1bc400880830c461f0c45a875500fe2bea1aac40107d21dec0f6c88108ca05ee38686510d36269c57c40e19042100420284db084e038400584a3112e0aa41e581ed0b61038621380e1094a041400f82c506a903863748b1101c205ec0c18979112d07a6410840509b616f40f781e9106620c455c8adb001620de1548896906320c400f8ce30d2d20ce4108427079520c616b835d0d2e2b740cb81c09043208421f858b0dd520be3bb874517721daa410c427007e2eec014480f887e215c1f4858b0a971e1c3ff879a887f152c014880f0f3600a45fc876d04fa0fe40d6834f961e1e1a0d6c70b0e221c4c37d86b70c1210fc2e4848f09260a6c1a7816f08be11a4235860f035a1c7a407c7750f5e1e3c405c3f90fff117c3f6c927161d152e20d87ed0f321d2c5fc854a8fdb106c669879916a6199c11e86fb1221053e0ea825f04b617644288c730162053a24ec49d007e0e9a3edc26f04561fa21d3c7db074e1da23f4c27d19a91f9e4fc8c6b04091f8e03687788fc32a4c3cc47db874e26422e7c23d0b9d1f0627288248f6f09343024453949e2d1c11643a190fe09f4229870c82ab2d7c0aa84591026019c3e08993084e25dc02486390f6e20dc1d047c18f821bfa0aac40102aa01241e3842703c51e761e383c906c60b1400482a913ee01d406983e082ab2d7c31c887f0e1a19141d0879d02a90e865af83a08c73199441186690ca221fc51486388f8319443db470987ca0f8406987088f731cfc5c547b796be18e23a8c27d0bc9076e200875082a7076c0a9475388021d4a3d0c4010c1628842df84e104121d4601d87510ea7291c409475188021c2439fc02d01a621b45e24709971601d41e3800908960b1237bc4e5144100ee1e48bdf007600244098cd707c91bd603683f315411bc61d9806d11211bb616782d10f6d) (ReplayFast.packedGroup 6 0x1254602888d09ba00c409886410f8608040ff8067021a035c1ed84ca87a3062c5af85ad0c9604c21b0c17904be05242dd83e917d61bdc4fd8866829316ec1f481791776097c04e85db12ce08d429885270a26052442782b787962ae456e896e84ff1ccc4ff891c8293177c2ea849d031600fc4308b5f06160d0429f855d180a16b4372864b0cae1a7c0ca8539029209bc2f986e708b22374399414996be062c2d68657029210a439a87e3114d0656233874482932d7c0c585ad0dca1a7c32b861f0d9a1a9c3bd88ab04020f440a44179813a14cc4ba82b70b1e05e42ea85f10bde0d040cc84810382031c4304179813a14cc4ba87d904fe05e4063835e82f3027429385330fb209fc4ba819502f2109c2f48c05074e1cdc0c584630ed9065604e853312ea0adc4288717038206640ca8abb169d09fe0bc809d0a6625d43ec842706c209fa15bc09d0a6625d43ec842702f209fc06382b706be0d8644a83b686bf0e9c44342b7813a149c29987d912ea09fc063817916be16ec1f4818b084e144c2ef85d5056e127418583410a7e157460286a50b5a185430f864f0d32198436786a70292116446985f304de080451f87e318d613cc2068c78829312f466788bd09ea05243f143418be203542f7430b806212042b285ee856f270c3fd42ad81aa17c213fc179107d07a61b085ea82f316ec1f4809d0a6625d43ec8527100a109c428853101c61b0c18585df0baa218424e840702f20d042d781d703b2003415681e904fd0ab660281c7031616b43728657105a1a7c66682ad17d222ac15b82cd05690c2e1f484270a9509962ac877682f331cc601817883bf08240fb40eb8da61e4a04ec35f0bae176405e85bb04ca008452b87d502fa167c2cb89c10a7e1a5c20184050616231401f806314621584265809d0b6203ac0ef409d821a00fc04e87e908b21e6c2f5870d0ca21f9a1afc5d70bb202f42dd82650042295c0be859f0b2e270434b840515d20c2c462803f00c628c440485611492148c04e4265817a007c225835f05ae031c361826485d3100c26f82e90c3a0e1c1ef420f837216842a0883105aa1b6437186cb0c1213d41078bbe88d719f4263446984ee20dc506829a886f181c45b430188b624820c5c95f17f210dc2c583010eba1e4c071874b17ee3324400818b1a3510de180875d12be2fe407184690f3600fc21b44698eda0c043ae895f0b1615fc18dc4df0c7a1dec20182e90776005418d44518bb611442ec44378b4619dc11f83e906da219a131c2630ae90c063b683010ef60fb417d895f0b1615fc2d184370f3600fc3c3836d0dd60e5c530848d0f261ac435a84490d4624bc3908893081e0c7c4a988c10a2614fc27688e70f2910de5fc876d12be038c4a5858b06021dec1f68c11072e1b7c43243018b161db4180879b12be2fe4071874b072e0fdc2a487870dda109c219843708d21b7c4ef446997f2162c4af80e312961d2c2bf85a508b211a423585e1083e06dc2f280870e161c3c32d892f04261a242c346ed8eda257c5fc80e30e960c043cd858b072e0fdc2a487870afe252c2f085e50e2219fe35b88b68bc32df40d74549906e117c21485e086031db42c58bf912be06d43c982fb118e00fc3c380e310021db42148300836b00fc0da87868603162c269876d12be2fe4071874b0b4a16841cb88b70d661aec328867f11d2182445e81ff05360a640d8806b00d2045c11d86ed09660c042a482bb036d234e39989ff08ca00fc3a0431b86360f82468c4d90e0d232e569840e91930354240458b8b161e5a42bc92713bd162e3b68bf912be162c42b89650ef60db41f580e30b46219a42bc76d12be2fe42c586eb0eba0fdc42b85d50a95215e203875d17f2257c42b879301c61d2c2c587870b4a168436187211a361944261870d0ef62c3c2ea879a918b175c50b85d880b3016400648c189b22a4245fc51309e9223e2f985f11a5a21261c384809083239437a470795221c1c3de46a994ba22da32fc6a90cbd1f462d0824881df243407f80ef0fa120ce00584a50dd10c560ea8230861f1fdc47b4141841604f400b830f062a0ad2082cb650bc902060ea80810fbe20ca040c1d5005e057407f822b034e292c0a081fb03ee154c2d88081020a22642538401003e054420d833c810300bc0ea85530b620f940828899094e020400f833d02a105060ea80ff007a27640a0483383aa20cc0ba815f03f616c4253800d190200f4116884100620354424888e908300b45a18292906708ac1188627019a2d0c018481191d621fa3f6c5ef0be2260465847e184b207bc1e3836307911f163ea844b04bd1e46509898e83eb07d4419475587521e1a368c6b30d621a3c37d87e116662a52313c2310456033414940f98c6218cc2ff80f90c010ede27285d50b760fa41db876b0fda1dda1dbc4e50b760fa42ea8ae7076d031e3b680c70836113c07186d08b6f1a343994575931617621dbc7910752325a1b5c86306d50e4e43187fd06d717cc5db896085ff15bc4fa416d8dba1232063c41b089e038c2138459018e1cc43b5845d08be118422d87770ed217bc2f987fd0fe217544318b430a7e09bc3ab87730ede1dc426988b70d6a1aec49786090726092c14c40c788b2106c22780e3084e1d542f785f30a7e069c137828b006220441b585710ff615b41b684590fe2))) (q (ReplayFast.packedGroup 6 0xecc16e41db80a2076a19fc18b0db5097e1f9825e863700e444742eb819e0baa184c5b506110c461f98aaa860b16cc18843018b662b920d2c09b03490bc623a8716814b16d44cf40978ace239a006c09700190116022800c807b00f400640098012029203bc00900ed001e00380a480eb001c03a40c183161dbc3a2886901810b9e3c7845b0f050a5622d8870837b03943a481bd08560ebc180409181221dba143c27d0f5d010e021807684d31d6c215826187e60c020fec27117a1078e3c1877d0e8e293438e41d992421d620e6c18b0eea1dac5e8874483871e7c3a687890e4606e423441bf97de125a0dec3fd0e8506ee1e6845b181a00fc3c641ab935e1bf455c85088273113412e87d712ea175a09bc0d508310416173870480f701840238087007e316429a81ab09a2139c07681050f2e3224104879b02721d7445d86d710460a1c51c877b08b22b44684807a820b00fc0438c59026e06ec3bd8ad1084e172437f87010df223a44978823020a1ea43d687a3039a1d9a082cc5902721d7445988bb0f3e267408288c28377316460281bb02721d740d989150f3d06ae043803f037a082439b804718b228840bd877b00da06aa0dec04700c228842e08405007e30720ddc7a9052a1eb20d5c949051d066e13e8c66826f021c3cc410588b20b345e2406189c2233c03040638b5e251c5244061808e1084202840109c2021c01f826910660dec03081370f36018400b813d037a20cc0df8163174e00fc0bd8c89020a144c0d58457033616bc3138b5f037626bc64383cb08b2012443f81e30e1a1c4c2e386450c12079403141bb8946107424588a1101213320d5cba70355041600b813d037e2e9c6448105035700840d584c90dd2132c40482af091506ae5248add06f9041600b813d037e2e9c0de810506b62e6c2448b82820b115c01f819b0b5e128c31387db020a14fc26683770b2904160828c6b12921cb20cdc4c90dd21644160890e826f04dc3d38109003e1a5a030c03f02f620cc644801718b2066c09e89a51746042400f801b00c216bc0d5862703f9018601f817b1912132437484cb0a7e002415480610796109c3cd8c590b921be44118c110bc506ae01f89db005e05ec64485af09462b743ed82f103ba0984266842711c5066e0dd8197838600bc0cd81ab032d06ee3318c59007e05ec644801f037605f42bd85af15ba189c3ed8b5f02760764130833f0f6e1c2c02486fb0796109c42a42698842011c0868401007e09a415b874084d3100401f83050ca21c34134879a860b072458d8a6b0de10ba613e8740856f020c39942618e821ebc126851e82070ba442f4047807e011c081869283fb1e6c4dd8b670e950766429874116ce1cb2081c449001d021e13280870fb20adc13083050206082460c81fd03b22f3a0fac2610b7207d2182c2650072003c15b803f008e1db4182831b0f3501be0eb806e856f00fc13282b6860b00fc182434b9266230219fca3313790c163cb874b0f361d7444989bb0e0e1c82043c03904ca00fc02385d70bb6061421c8423010e212c22c82350f361d2c43f870b0cb62632173c60905390ade023869285630bb44ea42958ece1ae43d1426584ca25b2147c03f0f35099601f86ad0836176c3ea82e70b01019603285f284bf124448c88dc834708c407f8162824b068c09242158a8e278a100c4ad0e2a1d04513827d0561076e41a84310fba18920a7c5bb14fe16fa098c7ab116e1d9205ac1c5060a04c2048c78917c21ce2037c1d917ba11aa02ac323176900e601c887300aa1db201cc0550072138c26d84e50e6e1c843ae87930eda076c262877a80ab0ecc04880b50072138c26d84e500aa175403780550baa0ecc01c84e309ca053c4ae41958be61fec145830a826317644b188c480df0db4098405580aa038c05a803909b613943cd87930e961e1c0378d1a80ab02d444a805481f7082c2df4091816a03ec048417988be1daa0a4c71f07521c6a07dc03909c6136c27280b5015e1dec43981da81f30f841f2870901a62e2c1e440af8b56169c1d7875b0e3e130c3c44055816a00e426d84e500aa175439b87210f0e1e4c3cd811304fa2b14037c6510e1a2c3a02ac03909c61d7402a80af016a00e426d84e50e961dec3c387931a36195434f898e80ab1db401c84e30eba03e412f84270072138c508818b09b6139426887370bd21c843bd8793052a0b4c34c869d0d4221ec41386430d021fd432b8055069603ec466806f0c2504c63b6874b0ef61d743c983ed1a36239445140f98072136c27184e50eda1d743bd83ed0e421d2c14a879311ca205205ac03909b62fac00740af8f8a227a04ec77b10ce0ebc3c340918f0e0ea43b64039807205e45dd883e80c724243964039813a05e42ed89671776097c29880390c160ada01cc09d10a205e42ed825f0292149c5dd80af0a62018c44a817904be2eec04e88510bb605243f480b50a4e14c4057806304ca0d7c5af8235014e0edc0988201042a00e413285a316be1c3438586450cb606544c6882f085210cc06183ab0e6a03e404842158bce0992098c7e90ca2308a031c0630846107c1bf833f094625ba05ac1790bb6097c2dd8bbb046a02d42018405042a190409842158f86085205ac09d10a205e42ed825f02921fa414785270b762eec5af80b5015e08d41b0840707a2) (q (ReplayFast.packedGroup 6 0x6f64ec8c7e836b32544c48422835f122c240841c835b34342eb41778c02184c31985ff0542281a04ac0bd0172025419d8ca28247002c25481228217062c3cd810b00521e643b6889510fe09f41fc81ac826b0ec43cd410b8f36003c20d84df026a08fc09d810b0fbe06ba085c79b02ee106c3a587e90ea21c4c304823d021505de3ba82870f06179403683ef0e1a203c328878f116a11e209bc8b50f0104d64a78aca824b10045e283e501a60c0a079c1770a1901760ea89d9026a01740af8537024a03ca003c0cd000d04d60ea84a90fc231fc0fd41238a16143c1c0833c80c710e43bd89bb007e018c04cc9cd04c21e1a031c53f036a10fc21c80630f3226ec2f785bb0be2101406a85bd090200bc1c182a5175202641bc84a5024604d44308319018e295416440858bde04dc2f8406388721dec3cb8063137600fc21c853f036a10fc0ff8085014b1d94173839e810b26ec01f87870a7e06d43cb843f1376018c01f8269014a0fc422d842b010a1ec42208924814b1bfc34d806d07ea0f541a688ac810b0fc414a40638a7e06d43cb843f087226ec0ff803f035e168c24e8307075e1d6c3c7878b07e20e5c3f18085037a1c7c03186ff0e0622b435b826f10d5018e05289b10e6a08d4104806319dd0c1e3bf87590f060dc4492867f0e0507fe01f85ef0b7617c422c83e904de0354240838310c21334071810d080e0c1c2d581ff0caa1adc23383af10e21d62233c3e910e225a2183c77b0f0e119418386a10de911961cf872e860f195c4aa429b8a2a2682042c7970a7e06e4008866d12060a6a008c01109b20ff41cb86290d061adc0428307116e01244584463870617ba225c2cd08e110f645b87608263209c34786b10dfe172409841b3880225dc0d983c8858b0d8c1624439887e06d429f89bb0b7617bc2f8834110c6260a186cb291532173a0e9c3f5182d06d621f84df0eba14fc4dd843d075a1d2c0e7853f137617c42f7843d13ea0eb41a0844b061a074c25185af13de138421c847318fe1e5c0da876c887310e429f89bb0be217bc21e89f5075a0d04225830d03a616bc4f784e10e96137c137845909a216e423180f916b22abc11a846519921e5a232c8c7052e199c335866d0cb624bc35b82110b961e5c27788b888c716e40f58b8b0b6212fc1f2444b887214fc4dd843d075a138422580fb880203ea225c087016910f621c89bb0a7e0d042f784810ef610f429f85f104de021c3c38841065510f60718860887310e421e44418d661a6c394443d8f2e10fc21e84e109a21c8462c8799139a06e421b875c887f1e5c3c985410f2910f63cb879509be15043c94439807e26ea217c37f0a21108612186e6882712842d88acb00de0cec17684c105690fee2008c2687db1224229435b93920d6c1e443d185a60fd44f843ad8bde17c414489f4873f0e5c12f437d8fee1f920f9c7390e2a177c39e84d503e50d6e58c8b2b18890c3625f828c86072e2c4ee82c507910a36176837c840b072413e88ef0f75080605c822e83e7080439c41d3866a0a3442d8573099d032e0f986fe818b30143c98c0b0eba032c3cd4047808e1db44e780c5109e1d72023c9cf008e0ecc0078787075210bc062875d12ca1dec218884683670d8c56e40c5939e0e7c3bd82050f0e03140e983a90365074e39b824d175e011c60289cf068e06ce3b68401029d03161cf877b139e06cc20086c3018906ce4e787c103a608143c3842b0365074e02382fb035208143c3839f0ef6273c2d181d30f3604440edc1fd0e95074e0238c4883671e5402382fb03521c841028787073e1dec2108c05139e31243cd81110e96200440a823d039e3494328835b0cb904464c0897d12e503163908011084208143c38047180a0fb40c5876d075210bc1fd81db0f2a1474220860f03a60ae406283ad0d7d031610287870eda10bc210818b07520fb4390801107f6076c0238c050f2a14741e886a705f606a449c88f702220b4427681b3081e031420941d387f60c341da81d103a61a442fb868106050816023803f0f36081413e8c0b0bc908163868047001e0e7c3bd89cf0dee00fc3cd827d11d21944210839f0ef6011c0078401180a1c840898939105608121cfc39f0f0e0ede01f80830f350e7e21083b7073e1c821dbc3af08420b4c0238c05139e25ec34c86c3076d10ce36187208863119422d818c8843011c3c943478392210c3734047939e011c2ae879b0a7e09f42f284210e6e09341a34421808e14fc4e7855d0f3609f42f287130c12009c2e28298881b31bc6514047881a273c26d85130b2a0e2c2e1879b139e136c0238737087e28841d8c0830ef5011e4e781e1008e1d741fe83b10f0e0184204c20b115d011e2e189cf047e0eac3bd876d008e00a420443b1939e136c59786b30d1e1a6c51686f5076110364e784db0a2600fc3c38595083210343a5441980ca0de43f6440d939e136c072827117a21dec510818a87db146c3ca43df91da222a1edc633140d0f46347861f03a210f21dbcbaf0bd21a92023c03f001e0bc420d8047188106ce3ca851d0c21032e0d9877a80830104065800680830104065800884c30ebc13043ab880a19da081c4df02050df656585b086f71f942d488f686ef116c48f898e86c311345e08acc82ab100401c87c102a90d7e24f84f486b70b3422c83e085bb) (ReplayFast.packedGroup 6 0x62c28984eb0b86099409c85d70f0e1d2c4ba813d02ca09b2000c5c300de062c043818100020c6c13780690a262f0c2ec85d700aa0a943ca87870ef61cdc11a84270e96146422d80890f2501ae1be87c880d301bc0c08001063609bc043803900c6170c18b804480af0dd436e88ba808b062c2d185a1054a1e1c3bd845b0f2628243ae860b0e4219346654001830200040c5810708fa11ec4fa808700720eb414481a100aa29444c58159045e08ac004804480ab062c2ec80139766175a000c5c300720004152818b0f421c840dc80870f0e1e540c0810708b2018c18b874b038a109c009873709e208dc0c840138b4616840dd8cca800306040c5810713ea062403787a10072288427482fb08b20f340438063062e07840718bc30e96144c52885db084e25d40b280010b421e7c393830f1a65000618b81970f261e5418b818b076616942d185a1064a0c8c19081d30ce209c4311813d0026184c02a80690c4201ac000805700f9074e2d185a111b206ee33886d6832f1e243c5820f0e3d06060c581810f421e6c043803900c601bc18b85a10f0e1c8422f8c370e1a23a414341818f36021c4fd803900de30dc386869b0ef6021c1b9417d94d2121208ac31b00720d3459f8340811316942d1865d11d20224208865f18f102261908325062e168404586c9011201542a78114827b169411d808903ce0a62034c5fd0c2619e42ff82d900d22e5a07cc47b05c9036e00f80da80df03e4037818b09be138426d8c89027a0fa4200877b04ca1e1c0be845b0272027209ec13d0b7d05fe3ae834b14cd05f63908baf054a3224031817d0a261d742ec8235118224cc50f417d862e1d74664839707fa10dc205832e827b01bc07c84e1041503e60c5806f09c203e42dc833909b6137c677818b080204f20b6cc7f078d04663cd877b0b461d2c3ae8c1103a503e603784db09be062c08c80e3027a03e41c8828c827b1d2c2d1813d0f0206ec3b183f1123904f63ae80838b46020a08cc06f09b6138426f831700231e5c00887988107020c3bd40118eba1c84008818a80df01bc2dd401180220e5c370866d12a6171414e406f80de046403f811d831610043bd8797076e02960c584010ef610142d1809901490466644806f80de04360c58a210ef616f41d5801702da00e4105811d0f4e05f42ed8185027a04341bd811900f504f60cb813c82fb062c221897506f605fc578416d8316175c2ec844312ea0dec0c0817d15e2082a037c18b0756233c1c885b100de233c1c885b11596075c23582a9031605b41e581eb0b7905b61c885b1031605b40f583bf0b8105b60c5831f0702233c1c885b11596075c23582a907920fa40c583611786144c01c8063084e0c5c2d1836d02d907660dc8436837706ec3c0416d807207643cb839702da22ea1c8c18b0b5e12942518c7f07222d644ba439183160f2c55c85d6805f00bc2d88b2112690e06071818b0886021c20e83810942120c4f54381888606ba1bdc73706e601b433d43738dea1e1a1b8c6f5125e1a721a6c481006214042f9432f912e124218bc32f09a2062c01c83170316170c15285a30f421dec1a6825f8eba020e1cb80830f36097c1a9c03f06d90d36305818a865f134464488cf04c313440c58261062f224c20285ba84c33224268818b00fe213c0d4407f831601fc1c8818d810609840c6431398e61152179c083108e1d04215803f0e6909a60e584d904d21d620e5c78103961e32159c789039710ac13040a5879a029208ec11d106506d62d185a106e60dbc49d417b81a6226a04fc4a90a1d025663781b480670e8c29a8368805700ac04f8095001600cc0bd81d50abe035421282b30b6105ee01980870066027c0158313007e0bcc22c879b191205ec0e5848b084e2da40d241cb80660254016841512d6072a189c02b013e00cc179803f0f36322404a841f062e109c22280770f32011c0d286f901b2035c1378889181e14fc03184db13a90bce54f8317178900ce04a80330676129c2458ba702ae32fc0c28a6883970f2c197801b1631069602385c8812b027c04a841f088631d401f87d3149e06940ab81cb04ae322411a80d1084e1e6c1488553194601243cc85cd0df2208c4408294812b06943e980d501a60bcc04a848a834b1f4c04f802d09ae035411982df0349025604f822d149e0ccc189809500410cbe005802b174e058c24583cb14d20cbc3ea8b4686571de43b48a2d0e650c1e041875886071ccc1d7873485cf170c15242c9902e1f0c1bd42a58f2e00e43cc42958f06121c399428791ee1e4a141c75f0efa1e2403683f5101d0956386869b07a1094e38886b7193104ae39b85e90e4204ac3cc424797aa0702091cad906b2048a0e0c59b17ae0702121c5f10466033c424420790461f0c395407389461294039404180820f920ffca73096d072e015862682cf00a43aa85f8810b13842b384a1098e118c04240138c1a004a0a6c2bf0789046609c896c822f14340a289030421009637d80250c8e1e1a012c28f0df616d412185cd164a0d4c12a80250afe196c0e5804709d609041418166804b07fc37d85b50486177c2e6843b103e196c3c98797183626c412982470c5a18ec121820d19662634141870d004a31ec3288207022e04640a641ff8b6a07fc0f0828310da288419583df0ef507fe3b686430841)))) (q (q (ReplayFast.packedGroup 6 0x220a02cc4a9094e0164034833482cf22141bc837f0aae17c4361850d042e05cc0e04131815600fc3c381110e9604c42ab85f104de16cc5e84131815604443a58017007e1e1c1d484350b66301402381cf0c31047e00b879280e70dcc3bd4017802e00ce21a818d0ef5005e055803f0f0e0ea42e183b3089e10d42d9816f09c20214023823f118e005c03982ef05da0b1c1a189850262149401983b9041221e45b18acb00920f740ef8ca304b207e2039c5250156047c2b98571006205bc4fa83e700e608fc01f878719de05a43a5411f82de13841d980ab047e231c0428047007e1e1c1d485c3089e10d42d982b1098e13344c282c7092a16bc08f80630a6a04c44fa81a50f2e0ee40b385f507ce1c0438180490e6e2d6c36786b703be10f412c84f3063e0da41c5849282df02ac11f89851552018c21a85b3008e224c0d2870102571e5c085c92f020d02a63cb87cf0eb900d601a80a9011d040e031890b034902ae08183b3086a02ac3c3841b16ae042a055c16f086a1c2c37d810b01561e1a085c5b30766106c64e40ab886a1e6c2d9870b0df6069427585cd0b9205c438886b70d460ea422f840f08220d24055875d11ea0902081c79b086a16cc1d9812b001e1e1c22f8b6102561e6c1d9800f0f0e117c3a58b69076604ac00787870f362a5411a84350b660694081845f05fa0c7408582b70bce30d40ea826f0fb608b40ab8a0b155d042e21a89268207040c09589650f360ecc00787870b86042c39b845f075210d4346412b82061e6c2e183b3086a05d4085812a82eb1e6c2e183b3086a0bc4095416f961e1e6a081c3b30f3605bc007841b00c212843a58103189505be3c3879b086a202a0a5c57f00c609c421483b303160ea445b86a90d661ac435a8235047208ec34786cb125e0ed41dc88c105720aec02687250c2617fc2ec814b093e22fa0b4c1690766062c1388bd1054905a61d98271118e05a439b875d02cb0ecc0c58271039e10a41d488b70d521acc35b823904761a3c1da83b905720aec0268613089217fc3c9849b0dc9056643e8bbe827b1d6438e84d903b10406028804d08520ea44d0884502de0d443a5817703a207542d884950dc9014e39b8237041a2d7c463876d03160ea402986eb105103a605980d881cf067407440dd8d8a1a7c36a4055880200fc2898c5901ba15b42b7803113ea01545e28ad100762c3457980db090633bc5c040dd98b2144c01f80e701ba10041b1835900760f242848483094e31fa06ec0dd15ba06aa03fc1d5020207dc11580ad007a0a2c004402789b601fc013412f80021f4208ec06513f504660ea84df09c2106c2d881f10aaa0ce42dc83c8822f0d4c609410791b222ec38c40f594be1202079c5d913161142073cad112ee1d4c0d586fd198d01f6568807d12ed03762008ad113921152052c53f0bdd027e5df84d505921992046c2b50fa502264e683770f0d020e072875880fb1ee43a9407593be28a40964045807e27343ae818b0b6206cc45b86b5125e255c3ca84830379000600080451911015639f8752808b0154022818b0f2e1c8410481430eba20e4041406f86c6145c0924055808a000402a405f8b4616d439988d305e501562198c88808b00040378317008a0154031805d8b421e5c3c98c590d7a23da02ac045000201bc18b818b00aa213c3c981130b4a01743638657102a080c3a5811100da1dea02ec793022604a4644818b0b4223dc25b853f059a17bc2f880d5119a1004092811107ca007c13580751716226c55740558f26044c2d285a10f36302c1878a6a808b0114094800100de0c5c18f818b0b4a168464487930226015432786530cb61fd447b84b70a7e0b3402e852b0a5226dc02f806900fa221442785f110c20494464407d991201a43a5818b0b4a168c3cd827d00fa16bc5658511056a051415f8211024a08f41eb407d991201a40c5807d100a29441e38405023101f655781fb01ce05d4288406983aa203412c8aae80bb062c2d285090a1a16bc25384a9028a05d463f81fb0de608d4034879b04fa08443a5815d00ba1bbc10c87ef0b7226b2034c2350a1a169408b85f104321d2a02ac1130fca29ac1378cdf0f350116000806f062e0c7c0c585a50b4232243cb81b9008a1e4c08982150f3600fc05280550a1e027c28685af094e31fc29f83c7079204bc1b180f5062501562d28113042a1e6c01f87990a263224094818b139a0c340c6874b0ef62944040404580021e5c0dc8c89028a0154677874b008a1e6202ac12902ea05143cb81b91912062c2d784a7095231fc0fd86f3046a06443a5811d0fc1011611e81908003170c152806f0002062c02280550f3609bc2f985f10ade27d43bd81390e9609d4139844d046a116429f84eb062e168c2d0879314120fcc3ae81b51276182c3da82a319921a1c16a8349065101560c580010272252a022c06f0f2601a403e818b0002170c037831704ca04e422687870e9608d404485e50f3617c42f9856f13ea01540224089862e16942d0870d0e1623a432d84b509660844109836f0546063c06e808d143901f629f85470be21e6a034c0550316170c037831704ca01a43cd85470bca011438787a10b0901a60c58001089a04e413285c300de0c5c18f8069068201f45288335069901f60798b7e80d3062c29f85ed020e011202ac3490002) (q (ReplayFast.packedGroup 6 0x1cdc0e4856a8243033401985370b6212544ec80ff0f0e055c006803d04420084557816102a225d41b18c89022e0f241f4812082a300cc29b85b113b200f40668157001a00840b08221155e13f424a80ff0f0e0f1c2ee83e91912045c090c77b0e6e0ebc3ff88dc81ff05740ab802b19ba2e9c018837f14be31c411489d8819b00cc29b80cd01de16bc62f87d281df27646378232819b00cc29b80cd01de03c64ec803d046503be066803303aa1f4c58c84890401033607880cd06ce0d6428640cd806603c455d8021019a32ec5c881210dfa11541e540cd806600842d789b508aa03c2019c1390066089c2a9822513b200f4066815b01e2003463780ef08aa0cb45cd850c81e30f1c1e58405079d03be0198227044a27642a98c6f007a0034066815b0f32086c3fe879b01de14342898b9b0042060c0fd8c89112a066a077c33d113a0d641e540338aa6054401989d9094e088c07784010522056c28882ab055e0d6a077c1390066276411184a702a203bc3c3879901e21444287853f02b6144c145879b0ea21c2c37d8c89134103c63cc803302a203bc3c3826f05560cdc3fe879b01e20f141e4842700920c7c3c383090e660c0c23688cb154503c63cd879907d2045c2f3871101a31adc42c403382a203bc3c3826f0fa632ec0198507046204e43cc8457067a0dfc215879901a20124640830910261ccc469830305e503460788798806703bc01981390516058c3e98151075a0342078cca300ce253439b40d18f0e1e6403c8ca3085601242f48c650ad61cda019c16319761f4c16580330a5e25d4078803101a22de402d87bf1042086428640f1833e03fc3eb850c80670b2c3e9815101de09bc3cc80f108020a4401940f18f0e1e6c08b80f1085624c415b4163997612843e9815101de09bc29f850302b608c41458999046a1e6c01c879919121e1c2158b1682c3100431f415183aa27642a98cef0e9e328c068815102b605840ab8219155d058618a850d173609620adc7cb151d0546283831504b20d641ab83ca81df00fc015829301de067c18a825906662e0a077c02b007e09bc1658293151e03bc20f8423067632ec250802b090201f4200815a81df00fc3cd81390f32109c5d38cf7197603bc5d784a1046a20142e681510df2105441185e7022e10041f08b0d02b71f341058cbc81131dec3c980890eb9054e152879309aa1c820a6c6fb0d4610ac4d085a30002103a0a3cbaf0f362b8c4d04007800e2a8a098c4a709fa0034118410b82161e5a002c0050f31047e58c83ca8217042c387411584960792082c499096217dc2c183950c1d03560a680d4820305340b640f18dfe1be432888230bce058206ac3c5078e0b0c02d8020815700ac0ad87d318de08cc52f8cea8103218408a406990ee0cec2508af7079627ac15481bf006101660e4819280330fb41e38019079101363cd824d03c2000c02687cd00b2116408b83e1007601f415482c480b3000c126879b009a266c386870b0c8a1bec4988427078e0124582404d801e05e45934033806212141f18b8b14960f1c1e4886f01fd00661b1845501621faa00bc0250e1621fa003c81b136500163b680038006001c3cb40038a4a02ac01f8787000600143ae83f7002e05943a54017815600fc3c385250006001410481d5086a0ecc2e188c70da222dc3ae4005806602ac00280070a4a00fc3c384350b6607f43a58081046a04142e640058f2a005c3c9800315be1d72001c5b3086a000c2e687050c12149401984030776001c14e400387f2093c12880ab003200fc3c38461086a000c34a88270009000e055824f04a208f417d803f0f0e0064230845d075210d42d983b9076a013400186ab0d46001630486b1092606c41c74003875210d400187010e061b3c35b8493072a180400283da80070ea421a83050602180430781770c661a140018329140d00661fc8525015600fc3c383a9086a16cc47c86b30d621aec35b868f0df61a8c30483b902020ed2002c2a1057a001433986750d0a186c00c83290a8a051c290835e802b0acc3be400b8dfe1a6c03940078a4a005c05586c3000e138c4b2801500d207540ca898100b226e406a825904ae17c4121839d05ae155c0b183650016279418c40698a4a001c4b281170d86005c034874a81972184156830a80d310d42d980690dfe2112034c651174a333202cc981032a138c185884907362f4a003c3b30262284400b8117015600fc3c3811f00b2301403480070e9501a61d485b30ef6073c2a188de800f016409880ab0a4a07540ca8981000e090c2f88849019e0b7c2af4007826202ac0ca852503aa1b0c01f8059008e005c1d98a11022e10d42d985c30bda1fb41bc80690b6203c40a982470a76001c1188235019617420a9c01b04ae001c0a94069826202ac0ca85ed0fda0de429281d500b21b0c00b803f0f0e01a400f816700921bbc67188990b35059e60283b314220ea421a85b307721a2c40b88cc80d304c405581950bda1fb41bc80d50a4a075402c8047022e1b0c00b803f086a16cc1d985c3038214ec0348049067e16c437f84ab0ba2002411a81a280d314940ea8047022e10d42d98aaf046a174438186b711f1016609881170156149400b803f086a16cc1d985c3110a155c2f880d506160dfc0b385130a5626dc2948059090627ac0348049067e) (ReplayFast.packedGroup 6 0x1f5c3df80310b621efc0d680b10fae00e400384fb045e069c17c801d006600b41c38385003500ce27d84f90fa6002420d857d02fa00ca00ec0090836001c3df81ad01621f5c27d822f05f21e6c137853f01c627ec0f440078fa60a7c0e387bf001200343eb803101c6106c00e8007003e17c42f78223085e1ff2003c01d0fa600343eb8009035a031c3df80b1007a00c4071841b099e0abc288815d044617c4003401d8fa600343eb8009035a031c3df80b1007a00c41d68bd9003900f60738be3045d007601c80090836071c3df80a70a26038c00e403385da187433782b4806316bc098401d8f36225443f870d0e161c3c38986a3125e18243b687970c8a1e1c0c583a90c3e1cdc3c987870316126c375827d074223c4208816b006e12bc0824007853e1e6c3c380070bd2007a003c01d059a0b8c508877b04fa001a00fc9fb074e1e6c43f82fd0e1a1a3c328869b01220cac53583d508de01c200eca79098d006e44d83e6801b00343eb87bf115202c40d6400d8012106c0af81230bad0026006805b0aa60074004809b0f9604d2004c01d0066276425382290012143c155801b15760e6200dc01d13b208a425380090a1e0aac19885530062075408f813908a9002600e89d904520754006805b0a7e00cc289800915760d9c3df8c890f32109c08b845516da0a3a004c9d903aa007400483cb015a2c62004c5130582006c3df89d903aa322400e8553001a016c29f8033022e00240158849193d00263cc87870012033c4d085f30df2007c3cd401b80b6007400d8093175a04e429e401d8aa6016c01980d113b2075400e84fb09f208bc0c288050fae00f416080210a7a042405c88070ab6163c2c683c7024e05042de403d879602e458c401d8066016c06889d90aa6007401e804107920f2c09c804280830b040208020808710141f48031001a045c4ec805b0a7e109c1de8455066202341c282f70ace1e6c49385e2807b00cc02d80d1003a02f2018c0ff0f8d007e41185e2803b00cc02d80d113b207542538553001a007c05c80bb016608bc05585dd00860574282803d057e1e6401889cd003900c608b853f0f3611fc06b80310ad2178c141877b04aa1d7201ec03300b603444ec800d011a27241c2840505ee00c42b380d4803f00cc02d80d1003e0aac2828abb0795007e019805b01a22764253800d0a1e087400f8405007a025c3e5856d05ee0ad41de80bf019217ca01ec00d0066016c06884a7003e154c28780ff0f0e1e6c1f4853f0ef601b4407401f8aa600cc02d80d1094e143c07f801b13b20754006853f13920f1c15f842712ea02dc08b801f003a1e6c23f80d7175a178c3bd82530eb9007664487990f0e155c00e401f801a01da00ec7970b321c0c35b877b14de1d72006c05b0066154c00f801d001a034200ec40113920074069401f8112154c02d8033003e00840b0803d019a03463e988fb1975033600f802102c202f64ec81d5163100f601e89d9094e0cc467c401f8112154c200803302ae007c1e2897701e201062d787d3055632fa00fc03308020224020825d02ae007c05e8a4f0fa61f1c22a40bd80661004044804104ba055c00f8553043e03bc22a404182ae08ac11785af0fa632fc3e382af00810226200805b006613dc06884fb14a233bc65d822f011200843df8551017a12241e440bd88020aa41f0841701b5022600d8abb04b5016e066815700b616bc3e98089080202f406880211392034e15f82a9024903461b3884c817b14243d9833113920082044c0cd00b608a43e985af006614dc07f815d02ae022428487b306620cdc0108031008617c423f80d7016e02cc1e540898272016c3e980d1055203340ae80bd006208a40ea85af006614dc07f815701120f2c1e2840505ee010c58c80e901ae007423f883d0a79022602d87d301a20aa4066815d017a00c411485af006614dc07f815706ce02240108405016e0bdc02180d708fe20f462340d1819a13fc289805b0fa607542d780330a6e03fc15a82bf01a604e43cc81ab0f0e03440a740d588fe035a068c3e9022e2684068870281a7016c0ea8139191102f606684ff00b61f4c0ea80330a6e03fc0ab80bd01aa036415a8baf057e0b0406940d985520f2c4ba8c8881ab02f4289805b0fa603340ab803301aa0aa41c183cb0bea109c4ba879b0f32045c5b540d5819a13fc02d87d30b5e00cc29b80ff056a0afc16080d30b8606ac2f8879b0f0e144c23f838913420e2c2c987030b761adc1f48b2e81a71e6401c85f108fe321205ec139019a13fc289805b0fa607542d780330a6e03fc3cc80bd0dfa27a42fa879b13fa32240cd40bd8f32012428985af0f0e27b405d8c8901a60e0c05e85f5052a1e12069c2b50782053a05ec2cd05520e0c1e285f507d21e6c4d989ab134102261e289cb06ce0d64284405b806614dc2d884a1011227640668157017a035403e82f5078e320402d83c515ba0d74090850701fe05742f8847f01b20e2406b8030817b04e4019853713b2048405e8ca30e9e114a05ec401022e00cc29b80cd01fe1e1c1f4815700ce01e406985f50f3602f413e8874817b07b457340898066048411685370b62128406680ff02ae02f44ba80210f320d8c0a8816107920fa4202808882b70ebc6a083d482a30334019815712ea1e64090822d084e08d44ec80490e9e))) (q (ReplayFast.packedGroup 6 0x1c03d808718b2018c54e83ab0e1e224c095403787e610c41e68035800e0272018c039004f009c3cc402f807e1e1c1d780070e9600e43cc8117004a0f4a016c0070e96073c33286391046003c1a7400d80721e64001876d001a1e4a015c89518b500361e6800900190076003874b025a01b4666400d8f36001c3a581cf0c7200e43cc8007160d0026004877b007e001c200800b001a1e8403e80db0036311c05d83c308aa00ec1ac84830e9e129c5c0400980121dec00e8719003f100441c8a21041201f4037803a803b0074200801f0f421b0200fc01d007e1e1c3cc842b0f32018c62c801f09a61e5a00fc0070e96173c380892f005d007620085bb09ca1c8200cc0070101002600c800908b2045c4098bc500ce0b340898129000e1d2c0e78c05035207fa00cc0090252003408b40098252001c3a58009001600343c082db03c608d4226400d88021b04005c007110a155c0658b430be210044fa819f03320f3c07b89c9136d0026094800700121e6401c806300160c6c1378244801704a401c838c8013001c3a5803f0f0e205400e864e800f00243c98019001a1e6c01f87870016001c00f8039109e1e6408b877b008e1d740a68699131d007e00c800d0f3600fc00f8799001602643bd401f807e1e1c0058009000e038c18d826f0f2e1e543bd85e9075e01ac390860b04bd0066006879b007e002c004800703161e4c3b680030f32038c18d826f180a1dec1b685e9168900361d8800b8012001c602800b001a00e408887990f36011c00c840118163124390879304fa1344130811311121794102883b084e1c3439b89cd12ee23a40f7844b09750066006801380720012006c00b001a1e6407180fb003100360038063001600242e18013007e1e1c3ca87970e421e4c00684d500b9006620d87870316002c00480070f2e00643cc80030ee21dbc006871a80331db40058009000e038c0c5841b0f0e0ea42e1815300c630143c987370392180c39040138012002c003813e8017004c3d080090016001c03d87870f32007c200801919121e5c3c981d50776011200cc0130f421e64005800700f61e1c00c804713421cdc38286090e021b3c49780130f420024005800700f61e1c3cc801f00c6011c2008c0503aa0eec2bc88250036134445984f5028a00ac11a829904de08cc1758ac6805708240038a6300fd007e00380630f32011c00f879a801700640048013000e1e843cc8047080230143e0811119121cec5b8879b05d2002c44482490f0e109c18f85510845006600987a10f32100400480190222013200cc00700f61e1c00987a10f3207240f0804708020934005860500920f2400d80130f42100407c82bf0ffa1f4c00c40138eda000c3cc80c701c6106c0048007180a176c11a87370f0e0ea40c58346801b0a6c48b87c8801700243cd8401000e08145b8801e8013002c0048513000e011c2ec87988017001c00480470f32144c009800c8013002c0048409001600340038063005a00ac043878707561dec1b8803080671a6c37a402f91761e5a015c00d075600246448799000e018c0058893005600fc05487868057002c0168799022e001c29a800919121e6c08184270056051c3c3402b8012002c006800700560e9401783cb03ba122407a402f812a26bc07684a3005e06ba016c02d0f0e001c043823f001232243cc8063001600340188a210db215dc37d8ad1084e1662016c393005900c644981070f2d00b600683ab0f36001c031800b1126117c08585e2803f117c0a68a02801300340ea80090f0e00ac08c85b1074a28842aa84a300f21032004c0e300121e643cd800708be21fc385801d808e0532004c00b001a038c3cc81d5007e1e1c004802d003a10ac0038063022e072c00f85150f621dfa00fc1cb0856053409e86990db20ebc00f8269020d00b60718007007e1e1c3cc823f008e045c0a6869900e5007e37a871c803b16c42aa801a8017138446784e1001a2884005401b88021e72005c00700c2006c003879900be1e1c023800b1341006e00380870f0e00e400687a109c20eac2dd810d07d2006c3bd83af003a119439e401d8392001c0438787025212b403686f502b61a84133862b0cae1f4c02c8b1b053e037c08d86370bf6012c188401b88b20472006c76d001a0e4c032845900061e64071841b0f0e10a41d485b70f0e10a41d48846801b1db400187990f36038c20d87870752062c106842908be00b439b400989b6157449e89810fda10645e988af0b3a0e0c09984cc800f001c0048004800f006c004800d003e1e6c00e800701c600e40d685d9018e08d443f841b041a1c4c30487970f0e062c13e829703721c540a4802c803f0eb417c82ff0be5006e22c801f00361e6a00fc00908362892006c00d003b109c0d6400d8012003406381ac801b001c004841b001a00743c980971006231200ec01f003a002420d83a70f0e062c106879b005b072443f83a1102223c4386870b01be19143518411081e00dc06182a70bfe18c401a8115011d007e0718736801b0074004841b000e038c39b85d9046a003200ec009083611644fd801b8bde0be42f9400d8eda00e43cb81c9095a0e9c2e1818b02a600343cd801f0e42151c24c8602801b1e5c0e4877b0e4233241f58113050a028c027826f04f609e448084b914b203740874007801a) (q (ReplayFast.packedGroup 6 0x4600187930f2e001c3a5823704e2003400186170cd21994328882300ea05fc3cd8aa900c500363f8823f0002001c3a580030f2e1e4c32487368017000439b4003800600e401f803d0016136c0018a21022e16ec1f4803f0069000e01c80070e960004645879b00721e6400180070e9600040068731004a09dc3338476801b1e6c00380390f3200045af801102aa18e42da8b548017001c01c87990002004c005879b001a2d7c00884010c7201345aa40118002001c3a58117002e0ada006c00b007200040038c408017004c01c87990002001c3a5803f0f0e213c00583e90802020c0088009075e0b4c017827e801700e43cc803f0f0e10ac009884f0002001c66d85bb175e139400580470ba203ac37f40058316018c3cc8c5900061f3c3ab400180560014003874b0076003410480150032018c602807b0f0e007401087a110761e6402a84d10856173c380892f0d9e22cc279800101510086006802b003201ec375876d001a00ac00c807b0f0e00ec463802708c211740c5820900c6000c3cc8263119e16fc0fa802109a20d143cb83a90eba22dc35986b50d1e24bc1dc80510501009e006803b003200ac03d88c7004e233c268878700c600a421384290bae0f643b985130b061b8435b8036805300ac01d801900c6231c006820900f6009c46784d10eda16fc13181f500420d143c380070e961d743cb83a9072e23d435886b50d4624bc522840f085a16243ca808b064606da013c7870f3231640148003029a1ac4448401d9072010200cc6c30019005600686c30056001400a80070f36003408b85630e221adc386869b007601ec3c3875d07fa1dec5818374802b003401d802b007e1e1c36180150f32045c2158c59029a1ac424783f307fa1d6200ac02b001a1b0c0318005007600fc3c38209119e16fc26883e9080e2f0c289877b086200543af80570f3d00566028431075e3242008c0e50ef9003601d800500221e6400c800d003a00fc00a8005007600443cc8019001a001c3a5801d007e1e1c2158031022e002405780330daa1a9c34c840f0002111a00ec005007606a4002802b0076006400680c4803300443cc8003007600ac00280070e9618bc06080190f3600740e7863916a500760138019800a1e4c0088799000a001c001802b007618bc0608799007e1e1c21580070e9600241e6843101061e4409d4011807600ac00280390c5e004400c83cd0f260024003874b039e00e40318271003a044c16487f90dae1d8446087a4803b231c04387870072001c3a5871b0e32052c3934011800e1d2c0e7802b010e1e1c01d8005007218bc031879b0fd2207422f85d30022070c00e8207022601f43578719084e22da01dc0050f262fdc01d80430f0d00ee0158005000e1d2c01f800f010e1e6c0a184050f32011c3f4803b039e18e431a8cd90df615340978b0080871c84021818b109e00140158c0500c6011447b84d50f2d01160038d3b0e95010e0038801000e1d2c0e7802b000a1f9432786530df61fd4021879908562112021cc050b8600e4031815311ed00ae015876d07f20014015804317ee003c01e87870072012c0228459173a0294137879305ce027c39040458852001c3a580450e461e7c138815911f1011621480070e960114359848e8097001c3a587870f361fa422f85e7038601143864043800a00ac0078787008600f4003874b04e210a40b48793008a19a435982e7177e22dc38c40458ca2346a021c02b0ed901060078787000e1d2c3cd804108be231c214877304ee00dc42e85e68083003c3c3879b08be231c00389270a5900c60c580070e96211438186b705fa045c247402b800a00ac0a1803106c200ee0038799022e00ec01f8787109e10ac09d81e3075e00cc35386ff081e000464e403b822e0072018c02b080a00c4565899505c205ec40c403180561014241810113b21d3c1e483610062036c193803f01da00ea018c007172a2aba015c361005600c40058799007e1e1c2158117000a001c3a58793010604ec3c88008806300ac08b8007000a1e6c01382090b7e1b0c3bd83e90a5a1d7438886b70f2e0d541ba402b800a20e45108209001a13a2013c117000a00763cd801d11da21fa008c78708be231c003874b002210a442b4011804e1dca002c011007200143cb40278eae234438d4005804e00140088039047e231c01880870f0e1124015879b06d603cc13782350dd601043ae80870f0e001c0a5874a80831aa43ab402b800a177c01540318892009c00284130f0e2aa4015c2dd0ed9009e002823f10720ffc00d4005800a1dea008c0050ef6010c27084d1004e00c4003879900821e6c0158045002232742138d1d000e061a022c0070e961bfc37c865110461ef403a841300c500ae3cd800700561d2a020c03f00821e1a021c03b007e288401e4041807a1e6421580070e9601042d1800116a6001c3a586690cce194435188bd1452103a020c799000e076a01ec7990006001c3a58271039900ee3cc80070e961e6c2dd8a2107f6062c07e4031847e1e64001800507561da2002c005079a00c417e83a70862001c43340378922123c2148658800b00c40028b7d010d00c60188037007e1e6c0038431079a1d2c01d84a101c216c44ef8acb0e1a1c4432886b7026e00f421388f307560c1a01ec33b091601a201dc03f0f36) (ReplayFast.packedGroup 3 0x400580070e96000c328827112a9000e003800b0e9609c433488a480031dec00080070e96002400184ad001e1e1c006805280071e4c004818b000600443cb80050002001c61e4005802200340018893155200fc3c38009001a000c0008007016a0012008c0090002001c3498009007e021401e803f0012000c0008007016900260068011095a007c003874b002200341e684ad00121e6c138840100022d7c001802303e600b431a82370cb61e5c517821501421c344a2865105a20b3c3f940118016004439080070e9609c4200800d00022d7c3d08799004a18d43cd803f0f0e10ac18480490035))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1821666 : (runProg 6 (evenMask 217) (s1821666,get4 s1821666 0) p1821666).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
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
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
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
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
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
  intro h50 h59 h60 h61 h64 h76 h91 h96 h105 h112 h114 h122 h123 h125 h128
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3925 u50 50) u114 114)
  have u66 := (R (R Z3926 u50 50) u114 114)
  have u3 := (R (R Z3965 u50 50) u114 114)
  have u67 := (R (R Z3966 u50 50) u114 114)
  have u8 := (R (R Z4001 u50 50) u114 114)
  have u72 := (R (R Z4002 u50 50) u114 114)
  have u12 := (R (R (R Z4025 u50 50) u76 76) u114 114)
  have u27 := (R (R (R Z4070 u50 50) u91 91) u114 114)
  have u32 := (R (R (R Z4095 u50 50) u96 96) u114 114)
  have u48 := (R (R (R Z4140 u50 50) u112 112) u114 114)
  have u124 := (R (R (R Z4150 u50 50) u60 60) u114 114)
  have u16 := (R u48 (R u32 (R u12 Z758 12) 32) 48)
  have u28 := (R u32 (R u27 (R u12 Z1381 12) 27) 32)
  have good : Claims4 f s1821666 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R u27 Z1345 27) u28 28) u59 59),(R u124 Z2252 124),Z3327⟩,⟨(R (R u12 Z551 12) u28 28),(R u32 Z1544 32),(R Z2430 u112 112),Z3656⟩,⟨Z876,Z1820,Z2738,Z3877⟩,⟨(R u70 Z1100 70),(R u71 Z2000 71),Z2878,Z4128⟩⟩,⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z1462,(R Z2326 u125 125),Z3415⟩,⟨Z625,(R u1 Z1647 1),(R u121 Z2525 121),Z3724⟩,⟨Z937,Z1860,Z2768,(R (R Z4041 u50 50) u114 114)⟩,⟨(R u71 Z1152 71),(R (R Z2061 u72 72) u112 112),(R u57 Z2916 57),Z4156⟩⟩,⟨⟨(R u65 Z405 65),Z1487,Z2360,Z3563⟩,⟨Z686,Z1724,Z2626,Z3787⟩,⟨Z1002,(R Z1902 u69 69),Z2807,Z4062⟩,⟨(R (R Z1210 u72 72) u96 96),Z2158,(R u124 (R (R Z3102 u122 122) u123 123) 124),(R (R Z1210 u72 72) u96 96)⟩⟩,⟨⟨(R (R Z468 u66 66) u76 76),Z1525,(R u48 Z2386 48),Z3596⟩,⟨(R u65 Z821 65),Z1774,(R u124 Z2682 124),Z3831⟩,⟨(R Z1051 u69 69),(R u70 Z1947 70),Z2839,Z4108⟩,⟨Z1269,(R (R Z2217 u105 105) u123 123),Z3231,Z1269⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u124 Z1416 124),Z2276,Z3339⟩,⟨Z590,Z1575,(R u48 Z2436 48),Z3690⟩,⟨(R (R Z896 u66 66) u114 114),Z1828,(R Z2747 u125 125),Z3881⟩,⟨Z1110,Z2005,(R Z2884 u64 64),Z4134⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z1471,(R u48 Z2330 48),Z3437⟩,⟨(R u6 Z638 6),(R u65 Z1670 65),(R u121 Z2532 121),Z3739⟩,⟨Z951,(R Z1875 u5 5),Z2782,Z4046⟩,⟨Z1158,(R u57 Z2070 57),(R u57 Z2927 57),Z4161⟩⟩,⟨⟨Z421,(R u32 Z1492 32),Z2365,Z3569⟩,⟨(R u71 Z721 71),(R (R Z1744 u66 66) u114 114),(R Z2642 u123 123),Z3801⟩,⟨Z1013,(R u6 Z1915 6),Z2812,Z4081⟩,⟨(R u57 (R u27 Z1220 27) 57),(R (R Z2167 u105 105) u122 122),(R (R Z3179 u61 61) u64 64),(R u57 (R u27 Z1220 27) 57)⟩⟩,⟨⟨(R u27 (R u12 Z477 12) 27),(R Z1530 u96 96),(R u48 Z2390 48),Z3616⟩,⟨(R u65 Z830 65),Z1780,(R Z2696 u114 114),Z3837⟩,⟨(R u6 Z1067 6),Z1952,Z2844,Z4113⟩,⟨Z1296,Z2223,(R (R Z3236 u59 59) u64 64),Z1296⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z1450 u61 61),(R Z2299 u61 61),Z3373⟩,⟨(R Z602 u5 5),(R (R Z1583 u91 91) u96 96),(R (R u48 (R Z2460 u16 16) 48) u64 64),Z3712⟩,⟨Z905,Z1837,(R Z2752 u125 125),Z3885⟩,⟨(R u7 Z1126 7),(R u48 Z2022 48),Z2895,Z4139⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R Z1479 u125 125),Z2336,Z3445⟩,⟨(R u70 Z668 70),(R u65 Z1682 65),Z2607,Z3759⟩,⟨Z981,Z1884,Z2793,Z4052⟩,⟨(R u32 Z1172 32),(R u57 Z2080 57),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),(R u32 Z1172 32)⟩⟩,⟨⟨(R u12 Z434 12),(R u32 Z1497 32),(R Z2377 u112 112),Z3575⟩,⟨(R u71 Z729 71),Z1752,Z2647,Z3816⟩,⟨Z1034,(R u6 Z1924 6),Z2821,Z4086⟩,⟨(R u57 (R u27 Z1231 27) 57),Z2188,(R Z3183 u61 61),(R u57 (R u27 Z1231 27) 57)⟩⟩,⟨⟨(R u27 Z493 27),(R u32 (R u27 Z1535 27) 32),Z2419,Z3620⟩,⟨(R u65 Z837 65),(R Z1794 u67 67),Z2710,Z3854⟩,⟨(R u6 Z1077 6),(R u7 Z1973 7),Z2849,Z4118⟩,⟨Z1309,(R u48 Z2228 48),(R (R (R Z3259 u123 123) u125 125) u128 128),Z1309⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z1456,Z2311,Z3380⟩,⟨Z616,(R (R u32 (R (R Z1610 u16 16) u28 28) 32) u64 64),(R u57 Z2502 57),Z3718⟩,⟨(R u27 Z916 27),Z1848,Z2757,Z4036⟩,⟨(R u71 Z1144 71),(R Z2034 u8 8),Z2908,(R (R Z4151 u50 50) u114 114)⟩⟩,⟨⟨(R u1 Z383 1),(R u32 Z1483 32),(R u48 Z2343 48),Z3508⟩,⟨(R u70 Z676 70),Z1695,(R Z2619 u59 59),Z3763⟩,⟨Z992,Z1892,(R Z2802 u114 114),Z4057⟩,⟨(R u32 Z1181 32),Z2140,(R u124 Z3098 124),(R u32 Z1181 32)⟩⟩,⟨⟨Z453,Z1513,Z2382,Z3589⟩,⟨(R (R (R (R Z791 u72 72) u76 76) u96 96) u112 112),(R Z1768 u3 3),Z2666,Z3827⟩,⟨Z1041,(R u70 Z1940 70),Z2835,Z4103⟩,⟨(R u121 Z1252 121),(R Z2195 u59 59),(R (R (R Z3206 u122 122) u125 125) u128 128),(R u121 Z1252 121)⟩⟩,⟨⟨(R (R (R Z525 u67 67) u76 76) u91 91),(R u32 (R u27 Z1539 27) 32),Z2424,Z3644⟩,⟨Z850,(R Z1798 u67 67),Z2729,Z3873⟩,⟨(R u70 Z1093 70),(R u71 Z1993 71),Z2855,Z4123⟩,⟨(R Z1319 u122 122),(R u48 (R u12 Z2236 12) 48),Z3318,(R Z1319 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R u27 Z1346 27) u28 28) u59 59),(R u124 Z2257 124),Z3331⟩,⟨(R (R (R u12 Z552 12) u16 16) u28 28),(R u27 Z1547 27),(R Z2431 u112 112),Z3658⟩,⟨Z882,Z1823,Z2739,Z3878⟩,⟨(R u70 Z1102 70),(R u71 Z2002 71),(R Z2880 u64 64),Z4130⟩⟩,⟨⟨(R u7 Z295 7),Z1465,(R (R Z2327 u105 105) u125 125),Z3432⟩,⟨(R Z627 u69 69),(R u1 Z1653 1),(R u121 Z2528 121),Z3733⟩,⟨(R (R Z945 u67 67) u91 91),Z1866,(R Z2776 u50 50),Z4042⟩,⟨(R u71 Z1153 71),(R (R Z2062 u72 72) u112 112),(R u57 Z2917 57),Z4157⟩⟩,⟨⟨(R u65 Z408 65),Z1488,Z2361,Z3564⟩,⟨(R u7 Z697 7),Z1730,Z2627,Z3789⟩,⟨Z1003,(R Z1904 u69 69),Z2808,Z4078⟩,⟨(R (R Z1213 u72 72) u96 96),Z2161,Z3158,(R (R Z1213 u72 72) u96 96)⟩⟩,⟨⟨(R (R Z469 u66 66) u76 76),Z1526,(R u48 Z2387 48),Z3613⟩,⟨(R u65 Z824 65),Z1775,(R u124 Z2690 124),Z3832⟩,⟨(R Z1053 u69 69),(R u70 Z1949 70),Z2840,Z4109⟩,⟨(R Z1291 u28 28),(R (R Z2219 u105 105) u123 123),(R (R (R Z3232 u59 59) u61 61) u64 64),(R Z1291 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z1422 u76 76) u91 91) u96 96),Z2278,Z3341⟩,⟨Z596,Z1576,(R u48 Z2437 48),Z3707⟩,⟨(R (R Z897 u66 66) u114 114),Z1830,(R Z2748 u125 125),Z3882⟩,⟨(R u7 Z1113 7),Z2011,(R Z2885 u64 64),Z4135⟩⟩,⟨⟨(R u71 Z311 71),(R Z1476 u125 125),(R u48 Z2332 48),Z3439⟩,⟨(R u6 Z641 6),(R u65 Z1673 65),(R Z2537 u114 114),Z3741⟩,⟨Z952,Z1880,Z2783,Z4047⟩,⟨Z1163,(R u57 Z2072 57),(R u57 Z2928 57),Z4163⟩⟩,⟨⟨(R u12 Z424 12),(R u32 Z1493 32),Z2372,Z3570⟩,⟨(R u71 Z723 71),(R (R Z1745 u66 66) u114 114),(R Z2644 u123 123),Z3803⟩,⟨Z1022,(R u6 Z1918 6),Z2815,(R (R Z4083 u50 50) u114 114)⟩,⟨(R u57 Z1223 57),(R (R Z2168 u105 105) u122 122),(R (R Z3180 u61 61) u64 64),(R u57 Z1223 57)⟩⟩,⟨⟨(R u27 (R u12 Z480 12) 27),(R Z1531 u96 96),(R u48 Z2392 48),Z3617⟩,⟨(R u65 Z832 65),Z1784,Z2700,Z3839⟩,⟨(R u6 Z1069 6),Z1958,Z2845,Z4114⟩,⟨Z1298,(R u48 Z2224 48),(R (R Z3237 u59 59) u61 61),Z1298⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),(R Z1451 u61 61),(R Z2301 u61 61),Z3375⟩,⟨Z609,(R (R Z1585 u91 91) u96 96),(R (R u48 (R Z2461 u16 16) 48) u64 64),Z3713⟩,⟨(R u27 Z907 27),Z1839,Z2753,Z3886⟩,⟨(R u7 Z1127 7),Z2023,Z2897,(R (R Z4147 u50 50) u114 114)⟩⟩,⟨⟨(R u1 Z370 1),(R Z1480 u125 125),(R u48 Z2340 48),Z3446⟩,⟨(R u70 Z670 70),(R u65 Z1685 65),(R Z2615 u59 59),Z3760⟩,⟨Z982,Z1886,Z2794,Z4053⟩,⟨(R u32 Z1174 32),Z2117,(R u57 Z2952 57),(R u32 Z1174 32)⟩⟩,⟨⟨(R u12 Z437 12),Z1499,(R Z2378 u112 112),Z3577⟩,⟨(R u71 Z730 71),Z1754,Z2653,Z3817⟩,⟨Z1035,(R u6 Z1925 6),Z2823,Z4088⟩,⟨(R u57 (R u27 Z1232 27) 57),(R Z2191 u59 59),(R Z3184 u64 64),(R u57 (R u27 Z1232 27) 57)⟩⟩,⟨⟨Z513,(R u32 Z1536 32),Z2420,Z3632⟩,⟨Z840,(R Z1795 u67 67),(R Z2721 u61 61),Z3861⟩,⟨(R u70 Z1086 70),(R u7 Z1974 7),Z2850,Z4119⟩,⟨Z1312,(R u48 (R u12 Z2230 12) 48),(R (R (R Z3260 u123 123) u125 125) u128 128),Z1312⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z1457,Z2317,Z3382⟩,⟨Z618,(R (R u32 (R (R Z1612 u16 16) u28 28) 32) u64 64),(R u57 Z2503 57),Z3719⟩,⟨(R Z921 u3 3),Z1849,Z2761,Z4037⟩,⟨(R u71 Z1146 71),Z2043,(R Z2909 u128 128),(R (R Z4152 u50 50) u114 114)⟩⟩,⟨⟨(R u65 Z396 65),(R u32 Z1484 32),(R u48 Z2345 48),Z3517⟩,⟨(R u70 Z677 70),Z1704,(R Z2620 u59 59),Z3764⟩,⟨Z998,Z1895,(R Z2804 u114 114),Z4058⟩,⟨Z1190,Z2143,(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128),Z1190⟩⟩,⟨⟨Z454,Z1514,(R u48 Z2383 48),Z3591⟩,⟨(R u1 Z798 1),(R Z1769 u3 3),(R u124 Z2678 124),Z3828⟩,⟨Z1043,(R u70 Z1941 70),Z2836,Z4104⟩,⟨(R u121 Z1260 121),Z2201,(R (R (R Z3207 u122 122) u125 125) u128 128),(R u121 Z1260 121)⟩⟩,⟨⟨(R u12 Z529 12),(R u32 (R u27 Z1540 27) 32),Z2425,Z3645⟩,⟨Z856,Z1799,Z2730,Z3874⟩,⟨(R u70 Z1095 70),(R u71 Z1994 71),Z2856,(R (R Z4125 u50 50) u114 114)⟩,⟨(R Z1320 u122 122),(R u12 Z2238 12),Z3319,(R Z1320 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R u27 Z1347 27) u28 28) u59 59),(R u124 Z2263 124),Z3333⟩,⟨(R (R (R u12 Z553 12) u16 16) u28 28),Z1550,(R Z2432 u112 112),Z3661⟩,⟨(R (R Z894 u66 66) u114 114),Z1824,Z2742,Z3879⟩,⟨(R u70 Z1103 70),(R u71 Z2003 71),(R Z2881 u64 64),Z4131⟩⟩,⟨⟨(R u7 Z296 7),Z1466,(R (R Z2328 u105 105) u125 125),Z3433⟩,⟨(R Z628 u69 69),(R u1 Z1656 1),(R u121 Z2529 121),Z3735⟩,⟨(R (R Z949 u67 67) u91 91),Z1869,(R Z2778 u50 50),Z4043⟩,⟨(R u71 Z1155 71),(R (R Z2063 u72 72) u112 112),(R u57 Z2918 57),Z4158⟩⟩,⟨⟨(R u65 Z411 65),Z1490,Z2362,Z3566⟩,⟨(R u7 Z701 7),(R (R Z1742 u66 66) u114 114),Z2630,Z3791⟩,⟨Z1004,Z1905,Z2810,Z4079⟩,⟨(R (R Z1214 u72 72) u96 96),(R (R Z2164 u105 105) u122 122),Z3176,(R (R Z1214 u72 72) u96 96)⟩⟩,⟨⟨(R (R Z473 u66 66) u76 76),(R Z1528 u96 96),(R u48 Z2388 48),Z3614⟩,⟨(R u65 Z826 65),Z1777,(R u124 Z2691 124),Z3833⟩,⟨Z1057,(R u70 Z1950 70),Z2841,Z4111⟩,⟨(R Z1292 u28 28),(R (R Z2220 u105 105) u123 123),(R (R (R Z3233 u59 59) u61 61) u64 64),(R Z1292 u28 28)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z1428,Z2291,Z3353⟩,⟨Z599,(R (R Z1581 u91 91) u96 96),(R (R u48 Z2456 48) u64 64),Z3708⟩,⟨Z898,Z1833,(R Z2750 u125 125),Z3883⟩,⟨(R u7 Z1120 7),(R u48 Z2016 48),Z2886,Z4136⟩⟩,⟨⟨(R u71 Z312 71),(R Z1477 u125 125),(R u48 Z2333 48),Z3441⟩,⟨(R u70 Z664 70),(R u65 Z1676 65),Z2594,Z3756⟩,⟨Z955,Z1881,Z2787,Z4049⟩,⟨(R u32 Z1168 32),(R u57 Z2074 57),(R (R (R u57 Z2929 57) u59 59) u61 61),Z4164⟩⟩,⟨⟨(R u12 Z425 12),(R u32 Z1494 32),Z2374,Z3572⟩,⟨(R u71 Z726 71),Z1746,(R Z2645 u123 123),Z3805⟩,⟨(R Z1027 u5 5),(R u6 Z1920 6),Z2817,Z4084⟩,⟨(R u57 Z1225 57),Z2170,(R (R Z3181 u61 61) u64 64),(R u57 Z1225 57)⟩⟩,⟨⟨(R u27 (R u12 Z484 12) 27),(R Z1533 u96 96),Z2394,Z3618⟩,⟨(R u65 Z834 65),Z1786,Z2703,Z3840⟩,⟨(R u6 Z1071 6),(R u7 Z1965 7),Z2846,(R (R Z4116 u50 50) u114 114)⟩,⟨Z1303,Z2225,Z3257,Z1303⟩⟩⟩,⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76),(R Z1453 u61 61),Z2304,Z3376⟩,⟨Z610,(R Z1586 u91 91),Z2488,Z3715⟩,⟨Z911,Z1840,Z2755,Z4032⟩,⟨(R u71 Z1139 71),(R u48 Z2025 48),(R Z2906 u128 128),(R (R Z4148 u50 50) u114 114)⟩⟩,⟨⟨(R u1 Z373 1),Z1481,(R u48 Z2341 48),Z3491⟩,⟨(R u70 Z673 70),(R Z1687 u105 105),(R Z2616 u59 59),Z3761⟩,⟨Z985,Z1889,(R Z2800 u114 114),Z4054⟩,⟨Z1176,Z2138,(R u57 Z2953 57),Z1176⟩⟩,⟨⟨Z440,Z1500,(R Z2379 u112 112),Z3578⟩,⟨(R u71 Z732 71),Z1760,Z2654,Z3823⟩,⟨Z1037,(R u70 Z1935 70),Z2833,Z4089⟩,⟨(R u121 Z1249 121),(R Z2193 u59 59),Z3204,(R u121 Z1249 121)⟩⟩,⟨⟨(R (R (R Z521 u67 67) u76 76) u91 91),(R u32 Z1537 32),Z2421,Z3641⟩,⟨Z845,(R Z1796 u67 67),(R Z2722 u61 61),Z3866⟩,⟨(R u70 Z1089 70),(R u71 Z1988 71),Z2853,Z4121⟩,⟨(R Z1317 u122 122),(R u12 Z2232 12),(R (R Z3263 u123 123) u125 125),(R Z1317 u122 122)⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),Z1459,(R (R Z2323 u105 105) u125 125),Z3384⟩,⟨Z619,(R (R u32 (R (R Z1613 u16 16) u28 28) 32) u64 64),(R u57 Z2505 57),Z3721⟩,⟨Z928,Z1850,Z2762,Z4038⟩,⟨(R u71 Z1148 71),Z2049,(R Z2910 u128 128),Z4153⟩⟩,⟨⟨(R u65 Z399 65),(R u32 Z1485 32),Z2346,Z3522⟩,⟨(R u70 Z679 70),(R (R Z1716 u2 2) u50 50),Z2621,Z3784⟩,⟨Z1000,(R Z1900 u69 69),(R Z2805 u114 114),Z4059⟩,⟨Z1196,Z2154,(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128),Z1196⟩⟩,⟨⟨Z457,Z1516,(R u48 Z2384 48),Z3593⟩,⟨(R u1 Z804 1),(R Z1772 u3 3),Z2680,Z3829⟩,⟨Z1045,(R u70 Z1944 70),Z2837,(R (R Z4106 u50 50) u114 114)⟩,⟨(R u121 Z1261 121),Z2205,(R (R Z3209 u122 122) u125 125),(R u121 Z1261 121)⟩⟩,⟨⟨(R (R (R u12 Z548 12) u16 16) u28 28),(R u32 (R u27 Z1541 27) 32),Z2427,Z3652⟩,⟨(R (R Z868 u2 2) u50 50),Z1800,Z2733,Z3875⟩,⟨(R u70 Z1097 70),(R u71 Z1997 71),Z2857,Z4126⟩,⟨(R Z1321 u122 122),(R u48 (R u12 Z2241 12) 48),Z3320,(R Z1321 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R u27 Z1348 27) u59 59),(R (R Z2271 u76 76) u112 112),Z3337⟩,⟨Z580,(R u27 Z1553 27),(R Z2433 u112 112),Z3663⟩,⟨(R (R Z895 u66 66) u114 114),Z1825,Z2745,Z3880⟩,⟨Z1105,(R u71 Z2004 71),(R Z2883 u64 64),(R (R Z4133 u50 50) u114 114)⟩⟩,⟨⟨(R u7 Z297 7),Z1468,Z2329,Z3434⟩,⟨Z633,(R u1 Z1659 1),(R u121 Z2531 121),Z3737⟩,⟨(R (R Z950 u67 67) u91 91),(R Z1874 u5 5),Z2781,Z4044⟩,⟨(R u71 Z1156 71),(R u57 Z2067 57),(R u57 Z2926 57),Z4160⟩⟩,⟨⟨(R Z417 u105 105),Z1491,Z2363,Z3568⟩,⟨(R u7 Z704 7),(R (R Z1743 u66 66) u114 114),(R Z2641 u123 123),Z3792⟩,⟨Z1008,(R u6 Z1912 6),Z2811,Z4080⟩,⟨Z1216,(R (R Z2166 u105 105) u122 122),Z3178,Z1216⟩⟩,⟨⟨Z474,(R Z1529 u96 96),(R u48 Z2389 48),Z3615⟩,⟨(R u65 Z828 65),Z1778,(R u124 Z2693 124),Z3835⟩,⟨(R u6 Z1063 6),(R u70 Z1951 70),Z2843,Z4112⟩,⟨(R Z1293 u28 28),(R (R Z2222 u105 105) u123 123),(R (R (R Z3234 u59 59) u61 61) u64 64),(R Z1293 u28 28)⟩⟩⟩,⟨⟨⟨Z141,Z1430,(R Z2297 u61 61),Z3372⟩,⟨(R Z601 u5 5),(R (R Z1582 u91 91) u96 96),(R (R u48 (R Z2458 u16 16) 48) u64 64),Z3710⟩,⟨Z902,Z1834,(R Z2751 u125 125),Z3884⟩,⟨(R u7 Z1122 7),(R u48 Z2019 48),Z2889,Z4138⟩⟩,⟨⟨(R u71 Z313 71),(R Z1478 u125 125),Z2335,Z3443⟩,⟨(R u70 Z667 70),(R u65 Z1679 65),Z2598,Z3758⟩,⟨(R Z973 u28 28),Z1883,Z2788,Z4051⟩,⟨Z1170,(R u57 Z2076 57),(R u121 Z2943 121),Z4167⟩⟩,⟨⟨Z431,(R u32 Z1496 32),(R Z2376 u112 112),Z3574⟩,⟨(R u71 Z727 71),Z1749,(R Z2646 u123 123),Z3806⟩,⟨Z1032,(R u6 Z1921 6),Z2819,Z4085⟩,⟨(R u57 (R u27 Z1229 27) 57),Z2183,(R (R Z3182 u61 61) u64 64),(R u57 (R u27 Z1229 27) 57)⟩⟩,⟨⟨(R u27 Z490 27),Z1534,Z2399,Z3619⟩,⟨(R u65 Z835 65),Z1789,Z2704,Z3841⟩,⟨(R u6 Z1073 6),(R u7 Z1971 7),Z2847,Z4117⟩,⟨Z1307,(R u12 Z2227 12),(R (R (R Z3258 u123 123) u125 125) u128 128),Z1307⟩⟩⟩,⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76),Z1455,Z2306,Z3378⟩,⟨Z612,(R (R u32 (R Z1609 u28 28) 32) u64 64),(R u57 Z2499 57),Z3716⟩,⟨(R u27 Z913 27),Z1847,Z2756,Z4034⟩,⟨(R u71 Z1142 71),(R u48 Z2028 48),(R Z2907 u128 128),(R (R Z4149 u50 50) u114 114)⟩⟩,⟨⟨(R u1 Z379 1),(R u32 Z1482 32),(R u48 Z2342 48),Z3500⟩,⟨(R u70 Z674 70),Z1693,(R Z2618 u59 59),Z3762⟩,⟨Z988,Z1890,(R Z2801 u114 114),(R (R Z4056 u50 50) u114 114)⟩,⟨(R u32 Z1178 32),Z2139,(R u57 Z2956 57),(R u32 Z1178 32)⟩⟩,⟨⟨(R Z446 u2 2),Z1512,(R Z2381 u112 112),Z3579⟩,⟨Z735,Z1763,Z2657,Z3826⟩,⟨Z1039,(R u70 Z1938 70),Z2834,Z4102⟩,⟨(R u121 Z1251 121),(R Z2194 u59 59),(R (R (R Z3205 u122 122) u125 125) u128 128),(R u121 Z1251 121)⟩⟩,⟨⟨(R (R (R Z524 u67 67) u76 76) u91 91),(R u32 Z1538 32),Z2422,Z3642⟩,⟨Z847,(R Z1797 u67 67),Z2727,Z3868⟩,⟨(R u70 Z1091 70),(R u71 Z1991 71),Z2854,Z4122⟩,⟨(R Z1318 u122 122),(R u48 Z2234 48),Z3317,(R Z1318 u122 122)⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),Z1460,(R (R Z2325 u105 105) u125 125),Z3386⟩,⟨Z622,Z1640,(R u57 Z2506 57),Z3722⟩,⟨Z931,Z1852,Z2767,Z4039⟩,⟨(R u71 Z1150 71),(R (R Z2059 u72 72) u112 112),(R Z2911 u128 128),Z4154⟩⟩,⟨⟨(R u65 Z402 65),Z1486,Z2348,Z3524⟩,⟨Z682,Z1721,Z2623,Z3786⟩,⟨Z1001,(R Z1901 u69 69),Z2806,Z4061⟩,⟨Z1202,Z2156,(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128),Z1202⟩⟩,⟨⟨Z466,Z1517,(R u48 Z2385 48),Z3595⟩,⟨(R u1 Z808 1),Z1773,(R u124 Z2681 124),Z3830⟩,⟨Z1048,(R u70 Z1946 70),Z2838,Z4107⟩,⟨(R Z1263 u91 91),Z2214,Z3211,(R Z1263 u91 91)⟩⟩,⟨⟨(R (R (R u12 Z550 12) u16 16) u28 28),(R u32 Z1543 32),(R Z2429 u112 112),Z3654⟩,⟨Z873,Z1803,Z2736,Z3876⟩,⟨(R u70 Z1099 70),(R u71 Z1999 71),Z2859,Z4127⟩,⟨(R (R (R u27 Z1344 27) u28 28) u59 59),Z2251,Z3321,(R (R (R u27 Z1344 27) u28 28) u59 59)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1821666 ok1821666)
