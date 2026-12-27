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
private def s1835610 : Store4 := (node (node (node (node (node (lf 141841429446674) (lf 105016045559963) (lf 68725718605909) (lf 3506487)) (node (lf 102815008776339) (lf 4765294659) (lf 1071984270166999206) (lf 3449251)) (node (lf 94569275629730) (lf 1663051) (lf 110620845065368920025317422) (lf 119861129461846)) (node (lf 11879702699) (lf 6107586627) (lf 16980476124) (lf 11879702699))) (node (node (lf 1433759) (lf 68723570860085) (lf 1135028616360984732) (lf 3490121)) (node (lf 10805813397) (lf 117111747289283) (lf 1080992019110232232) (lf 98967321215016)) (node (lf 1384489) (lf 7315497035) (lf 140203773452463) (lf 2064508)) (node (lf 11879702701) (lf 120960574849172) (lf 3162371) (lf 11879702701))) (node (node (lf 3557007381) (lf 12685058205) (lf 140202699579551) (lf 3440987)) (node (lf 10805829787) (lf 113812943986883) (lf 1071985919098699946) (lf 119858847760436)) (node (lf 102815948431523) (lf 5302214727) (lf 132507057856689) (lf 102815948431523)) (node (lf 12550824099) (lf 48934106603593) (lf 3162383) (lf 12550824099))) (node (node (lf 10604437650) (lf 17114325151) (lf 7181459523) (lf 3195245)) (node (lf 2885984291) (lf 44535120453701) (lf 1135039063399415980) (lf 117661166649416)) (node (lf 11611234469) (lf 5436448841) (lf 8389566549) (lf 11611234469)) (node (lf 1396149973103820822) (lf 12765570287955625000986) (lf 3457321) (lf 1396149973103820822)))) (node (node (node (lf 13020446866) (lf 105015911276715) (lf 68725718556749) (lf 3440955)) (node (lf 837756402579759250) (lf 13624713411) (lf 1908841) (lf 3391869)) (node (lf 1368103) (lf 12175328513094859710530) (lf 132507192090799) (lf 131955757547606)) (node (lf 11745452199) (lf 102762974726248130400632900) (lf 2089087) (lf 11745452199))) (node (node (lf 1812111379) (lf 68723570810909) (lf 6376087583) (lf 3391829)) (node (lf 14832345237) (lf 116561924366530) (lf 13355938164705535475786) (lf 117659019165736)) (node (lf 89464347826477860678582280) (lf 14027432139) (lf 9372026984762365821102) (lf 138553901154406)) (node (lf 16174686381) (lf 12617996333166656897046) (lf 3227907) (lf 16174686381))) (node (node (lf 117108525670547) (lf 139100905971885) (lf 1144036915530023070) (lf 3408225)) (node (lf 10671579287) (lf 127007486189767) (lf 68726792478765) (lf 131953475846196)) (node (lf 129204361715875) (lf 14966989007) (lf 1085498367919390896) (lf 129204361715875)) (node (lf 93091568025198314593337380) (lf 5973401673) (lf 3293455) (lf 93091568025198314593337380))) (node (node (lf 10330573028832359645192) (lf 12819341497) (lf 15772442819) (lf 3375473)) (node (lf 11476983971) (lf 99135754527527676485861384) (lf 62129856929895) (lf 128656283091016)) (node (lf 12685025453) (lf 132505178595529) (lf 1900760) (lf 12685025453)) (node (lf 3825639465) (lf 121510733373595) (lf 3309867) (lf 3825639465)))) (node (node (node (lf 147339658756124) (lf 855787295844221098) (lf 139103053766861) (lf 3178821)) (node (lf 4093878299) (lf 15235375299) (lf 62129453998121) (lf 3506557)) (node (lf 6912548903) (lf 129207314784459) (lf 140203907735759) (lf 126458467762266)) (node (lf 16040452263) (lf 102762974726248130400518164) (lf 1720444884026638398) (lf 16040452263))) (node (node (lf 12013707411) (lf 12685107357) (lf 69825364451415) (lf 3359063)) (node (lf 2214846491) (lf 47834058006599) (lf 130307900334251) (lf 128654135607336)) (node (lf 8560118009301034123428) (lf 14027432133) (lf 13577312605488510992464) (lf 139653681234026)) (node (lf 434227) (lf 122610110881943) (lf 3514795) (lf 434227))) (node (node (lf 116558702747794) (lf 4228341791) (lf 1585318752055656528) (lf 3514795)) (node (lf 14966579351) (lf 127008023044291) (lf 139104396091627) (lf 116560715481146)) (node (lf 1053937981860438178) (lf 16040714443) (lf 958547) (lf 1053937981860438178)) (node (lf 846777897163571364) (lf 729161) (lf 3490073) (lf 846777897163571364))) (node (node (lf 50031738740763) (lf 12685090977) (lf 13208364209916567371846) (lf 3482023)) (node (lf 15235113123) (lf 114912455614601) (lf 69826572574823) (lf 117661971955796)) (node (lf 15906349229) (lf 131955422773448) (lf 15571026104) (lf 15906349229)) (node (lf 1515701) (lf 999920078253801626) (lf 3424565) (lf 1515701)))) (node (node (node (lf 13691617436) (lf 855786745484361882) (lf 1135028616763703500) (lf 3375433)) (node (lf 10805813403) (lf 46734412161093) (lf 15638257833) (lf 3408255)) (node (lf 127005338427555) (lf 129207314768067) (lf 131407411994799) (lf 139652607492186)) (node (lf 62125695688745) (lf 121510330671253) (lf 17114710206) (lf 62125695688745))) (node (node (lf 801725406134829203) (lf 139100906021045) (lf 122610245099679) (lf 3490135)) (node (lf 4228112411) (lf 56630687948871) (lf 1071986469458690250) (lf 102266661453876)) (node (lf 1400875) (lf 15906480325) (lf 132507192107241) (lf 1400875)) (node (lf 417811) (lf 118761685827734) (lf 3195149) (lf 417811))) (node (node (lf 712727) (lf 12819325103) (lf 1859683) (lf 3457383)) (node (lf 270367) (lf 1035945575462789314) (lf 139104127639725) (lf 131953878499386)) (node (lf 7315267629) (lf 8781650092566125297862) (lf 679987) (lf 7315267629)) (node (lf 846777897163456660) (lf 14564368585) (lf 3277083) (lf 846777897163456660))) (node (node (lf 102815008792731) (lf 104466222612640) (lf 131407277777123) (lf 3473779)) (node (lf 1315075283132653602) (lf 7969930299079227113608) (lf 61030076833839) (lf 128657088397396)) (node (lf 7449485359) (lf 5704933395) (lf 1711436585662906428) (lf 7449485359)) (node (lf 34638710399003) (lf 6241869909) (lf 3359031) (lf 34638710399003))))) (node (node (node (node (lf 1335443) (lf 103916399648939) (lf 8389369941) (lf 3522871)) (node (lf 120407194820755) (lf 5033730115) (lf 1044962122311188646) (lf 3187075)) (node (lf 98967322140834) (lf 58829979623499) (lf 132507192090855) (lf 1753174)) (node (lf 11879702695) (lf 6107586579) (lf 16980476092) (lf 11879702695))) (node (node (lf 1695903) (lf 68723570860077) (lf 1826911) (lf 3195211)) (node (lf 12684894365) (lf 117111747322053) (lf 1925227) (lf 102265856147496)) (node (lf 26940786663461) (lf 5436448837) (lf 9372026984762366017742) (lf 2080894)) (node (lf 11879702697) (lf 1761367) (lf 3187075) (lf 11879702697))) (node (node (lf 5704687637) (lf 16980091061) (lf 1144036915530088654) (lf 3490139)) (node (lf 10805829783) (lf 118210990497987) (lf 1941613) (lf 1474612)) (node (lf 129204227498147) (lf 7449731147) (lf 132507057660081) (lf 129204227498147)) (node (lf 12550824083) (lf 5973401685) (lf 3211535) (lf 12550824083))) (node (node (lf 14362534034) (lf 140200551866543) (lf 15772475619) (lf 3309933)) (node (lf 11476967587) (lf 48933166964805) (lf 1080994218401956012) (lf 119860189937736)) (node (lf 12684992683) (lf 7583965261) (lf 8389566517) (lf 12684992683)) (node (lf 1396146674166186006) (lf 12765570287405265141786) (lf 3522857) (lf 1396146674166186006)))) (node (node (node (lf 4899282953) (lf 105015911276699) (lf 121510733455565) (lf 3522875)) (node (lf 981871590655615122) (lf 15235326147) (lf 62129454243913) (lf 3416479)) (node (lf 2751782947) (lf 120410416455883) (lf 140203907735783) (lf 138552827412566)) (node (lf 12819226795) (lf 102762089264516544363790356) (lf 210015244632158) (lf 12819226795))) (node (node (lf 1812127763) (lf 11658617006051033448476) (lf 8523604055) (lf 3424597)) (node (lf 14832607389) (lf 116561924391109) (lf 131407546245347) (lf 119858042454056)) (node (lf 128104447402149) (lf 13758980293) (lf 9372026984762097385646) (lf 139653412798566)) (node (lf 16174686377) (lf 12617969311018801217558) (lf 3416479) (lf 16174686377))) (node (node (lf 117110136283283) (lf 139100905971869) (lf 1144036915261587614) (lf 3440993)) (node (lf 12819095707) (lf 127008023060679) (lf 68727060930637) (lf 138550545711156)) (node (lf 129205167055019) (lf 16040730831) (lf 1085498367650955440) (lf 129205167055019)) (node (lf 93091568025198314593337364) (lf 5973385289) (lf 3375385) (lf 93091568025198314593337364))) (node (node (lf 10330573028833030750216) (lf 12819308721) (lf 15772442787) (lf 3408241)) (node (lf 12013854883) (lf 128106595147973) (lf 69826572574827) (lf 131954818023496)) (node (lf 15906250925) (lf 132505178579145) (lf 1900728) (lf 15906250925)) (node (lf 466997) (lf 122610245001371) (lf 3178801) (lf 466997)))) (node (node (node (lf 1417373) (lf 855787295844221082) (lf 139103053766813) (lf 3162439)) (node (lf 6241361947) (lf 1017924579749298371) (lf 16175145191) (lf 3539325)) (node (lf 6912532515) (lf 120410416439491) (lf 140203907735727) (lf 128657491050586)) (node (lf 16040583343) (lf 121510599237829) (lf 1720444884026638398) (lf 16040583343))) (node (node (lf 10403111059) (lf 16980091067) (lf 69825364418639) (lf 3408215)) (node (lf 2214846487) (lf 56630151028807) (lf 131407411962027) (lf 131952670539816)) (node (lf 8560118005452542083208) (lf 14832771277) (lf 13577312605488510992432) (lf 138554572243056)) (node (lf 3959857203) (lf 119311441649815) (lf 3547567) (lf 3959857203))) (node (node (lf 116560313417877) (lf 8523341883) (lf 1585318752055656480) (lf 3359079)) (node (lf 14966841503) (lf 127008023109831) (lf 132507057873101) (lf 117660227125306)) (node (lf 3020251173) (lf 14966972615) (lf 958515) (lf 3020251173)) (node (lf 846777897163571348) (lf 119311441764553) (lf 3522841) (lf 846777897163571348))) (node (node (lf 50031738707987) (lf 12416589985) (lf 13208364209916567371814) (lf 3359091)) (node (lf 8338730055520019054755) (lf 128107668906183) (lf 69826572574799) (lf 119860995244116)) (node (lf 8707709976289488486564) (lf 5839167571) (lf 2072701) (lf 8707709976289488486564)) (node (lf 12416622761) (lf 120960977551514) (lf 3473717) (lf 12416622761)))) (node (node (node (lf 385055) (lf 1548349) (lf 995415378645057692) (lf 3408201)) (node (lf 10537361557) (lf 1459208065542299714) (lf 16175145161) (lf 3441023)) (node (lf 95668787273890) (lf 981897982156300482) (lf 140203773485263) (lf 1884262)) (node (lf 62125695672361) (lf 120960776315076) (lf 17114579134) (lf 62125695672361))) (node (node (lf 1220629) (lf 139100906021037) (lf 140202699612367) (lf 3539287)) (node (lf 4228112407) (lf 12027664488512367419458) (lf 1071986469458690218) (lf 109963242962996)) (node (lf 10994736874783114616866) (lf 15906611405) (lf 132507192107185) (lf 10994736874783114616866)) (node (lf 12550840499) (lf 122060220711062) (lf 3244301) (lf 12550840499))) (node (node (lf 5838659603) (lf 12819325087) (lf 7181492323) (lf 3506535)) (node (lf 270365) (lf 1035945575865450695) (lf 139104396091597) (lf 138550948364346)) (node (lf 7315234853) (lf 1712209) (lf 1666395640378834994) (lf 7315234853)) (node (lf 3825524759) (lf 119311374647496) (lf 3440927) (lf 3825524759))) (node (node (lf 120407194837147) (lf 104466222547104) (lf 128108608643271) (lf 3506547)) (node (lf 99517145063587) (lf 8560226109437932765320) (lf 69826438324303) (lf 131955623329876)) (node (lf 7449468971) (lf 6107619411) (lf 1711436585126035516) (lf 7449468971)) (node (lf 11584834534455804051498) (lf 6241869901) (lf 3408183) (lf 11584834534455804051498))))) (node (node (node (node (lf 1597587) (lf 103916399648923) (lf 8389369933) (lf 3359035)) (node (lf 120409073901723) (lf 6644359235) (lf 1071984270166769830) (lf 3219847)) (node (lf 98967590576290) (lf 58829979639883) (lf 140203907735787) (lf 126458199326806)) (node (lf 12819243183) (lf 1744981) (lf 16980345020) (lf 12819243183))) (node (node (lf 1695919) (lf 68723570860061) (lf 6376087639) (lf 3211601)) (node (lf 14832378013) (lf 112163609419970) (lf 61030076801099) (lf 109962437656616)) (node (lf 57727112241189) (lf 7315497029) (lf 9372026984762366017710) (lf 128658296356966)) (node (lf 16174686383) (lf 47834326425623) (lf 3195139) (lf 16174686383))) (node (node (lf 46732801187861) (lf 16980091053) (lf 1004422578034032798) (lf 3318163)) (node (lf 12819112095) (lf 127007083520195) (lf 68727060930667) (lf 126455917625396)) (node (lf 129205167038635) (lf 14027448523) (lf 1085498367919587536) (lf 129205167038635)) (node (lf 837768498751226002) (lf 5973401673) (lf 3244303) (lf 837768498751226002))) (node (node (lf 14362591383) (lf 140200551866527) (lf 15504007363) (lf 3285391)) (node (lf 12013838499) (lf 99135754527527676485877828) (lf 1135039063399170220) (lf 1638472)) (node (lf 15906218155) (lf 7583965257) (lf 7852433461) (lf 15906218155)) (node (lf 1396149972701069334) (lf 122610379350219) (lf 3162411) (lf 1396149972701069334)))) (node (node (node (lf 1376393) (lf 105015911211163) (lf 139103053766869) (lf 3277117)) (node (lf 1286173) (lf 13624729795) (lf 62129454243881) (lf 3441021)) (node (lf 56627600613411) (lf 120410282221763) (lf 132507192058063) (lf 139652339056726)) (node (lf 16040452267) (lf 102762974726248130400632852) (lf 210015244632126) (lf 16040452267))) (node (node (lf 10134659219) (lf 12685107381) (lf 8523604047) (lf 3490133)) (node (lf 8117414157133615939732) (lf 1630279) (lf 131407546245323) (lf 1376296)) (node (lf 128104984289445) (lf 14832738507) (lf 9372022478413690945710) (lf 131957099724906)) (node (lf 1080961229026328744) (lf 12617996333166656798742) (lf 3449251) (lf 1080961229026328744))) (node (node (lf 117110136348821) (lf 9298010295745849426076) (lf 6376104025) (lf 3473761)) (node (lf 14966579355) (lf 118211393151171) (lf 68727060930605) (lf 139650057355316)) (node (lf 129205167022243) (lf 13893198023) (lf 1085497268139327664) (lf 129205167022243)) (node (lf 93091568007182266614972436) (lf 729173) (lf 3408153) (lf 93091568007182266614972436))) (node (node (lf 1269787) (lf 12819243169) (lf 1053968771877191842) (lf 3441009)) (node (lf 15235080355) (lf 110514274869385) (lf 62129856929871) (lf 138551887888456)) (node (lf 12684992677) (lf 114912791199944) (lf 1769656) (lf 12684992677)) (node (lf 466985) (lf 122060556427466) (lf 3375413) (lf 466985)))) (node (node (node (lf 1679517) (lf 855787295844155546) (lf 139103053717709) (lf 3211591)) (node (lf 4093911069) (lf 1613893) (lf 132506789404873) (lf 3359103)) (node (lf 6912598055) (lf 129206509461699) (lf 140203773485287) (lf 131956025983066)) (node (lf 8781505959783715651750) (lf 121510599237781) (lf 140203773386943) (lf 8781505959783715651750))) (node (node (lf 12013723795) (lf 103916399665325) (lf 122610245099727) (lf 3424599)) (node (lf 4228128799) (lf 56630687899719) (lf 131407411765419) (lf 138549740404776)) (node (lf 8560118009301034123400) (lf 15906513101) (lf 111225344864161882050265136) (lf 139654083887216)) (node (lf 483379) (lf 122060287959238) (lf 3383707) (lf 483379))) (node (node (lf 1237015) (lf 69823216705567) (lf 1585318751787155488) (lf 3408231)) (node (lf 8191210140627843104918) (lf 963883583378350274) (lf 132507057873069) (lf 1523770)) (node (lf 7315234859) (lf 16040714439) (lf 811091) (lf 7315234859)) (node (lf 828761849185206420) (lf 14564384981) (lf 3162395) (lf 828761849185206420))) (node (node (lf 10404224882845128286226) (lf 855787295642878112) (lf 13208337187768711561254) (lf 3391859)) (node (lf 29139809902627) (lf 128107132035269) (lf 69826572574767) (lf 1736788)) (node (lf 3288719399) (lf 6107603027) (lf 1711436585663037532) (lf 3288719399)) (node (lf 1515689) (lf 122060489179290) (lf 3506485) (lf 1515689)))) (node (node (node (lf 647199) (lf 33539064504365) (lf 1135028616763703452) (lf 3424585)) (node (lf 12684861595) (lf 112713432342723) (lf 16175145129) (lf 3473791)) (node (lf 126455112851618) (lf 1053955576194228418) (lf 140203773485231) (lf 1917034)) (node (lf 1369155862660497452) (lf 120960776315028) (lf 140203706269886) (lf 1369155862660497452))) (node (node (lf 3556941843) (lf 139100906021021) (lf 140202699612319) (lf 3359067)) (node (lf 6375596055) (lf 12027736546106405347394) (lf 1071986469458493610) (lf 116560312827956)) (node (lf 102816082665643) (lf 8707854109071898132676) (lf 132507192074417) (lf 102816082665643)) (node (lf 12148170915) (lf 1777753) (lf 3260685) (lf 12148170915))) (node (node (lf 5838725143) (lf 17114325179) (lf 6913024067) (lf 3539303)) (node (lf 10805829789) (lf 1035945575865442498) (lf 139104396091565) (lf 139650460008506)) (node (lf 7315365933) (lf 5436465225) (lf 1859763) (lf 7315365933)) (node (lf 4228276247) (lf 1794139) (lf 3227941) (lf 4228276247))) (node (node (lf 102814874558611) (lf 104465954111648) (lf 131407277777095) (lf 3539315)) (node (lf 99517413499043) (lf 8560262138234951729288) (lf 69826438324271) (lf 138552693194836)) (node (lf 4228243495) (lf 5839151171) (lf 14020088509751603462204) (lf 4228243495)) (node (lf 11584834534455804051482) (lf 8389369947) (lf 3424567) (lf 11584834534455804051482))))) (node (node (node (node (lf 1597603) (lf 103916399583387) (lf 8389369885) (lf 3391803)) (node (lf 120409073868947) (lf 13356277955) (lf 1071983720075411622) (lf 3375485)) (node (lf 98967590600869) (lf 58829979607107) (lf 132507192090831) (lf 128657222615126)) (node (lf 16040468655) (lf 48933972369429) (lf 139104060407996) (lf 16040468655))) (node (node (lf 13825851550) (lf 68723570810925) (lf 8523604059) (lf 3375445)) (node (lf 12684861589) (lf 116561655931074) (lf 61030076801067) (lf 116559507521576)) (node (lf 89464347826474012186542088) (lf 7315628109) (lf 8855513644349823500462) (lf 131956831289446)) (node (lf 11879686313) (lf 12617996333166656897094) (lf 3219847) (lf 11879686313))) (node (node (lf 99516339626131) (lf 16980091037) (lf 1144036915530088606) (lf 3375457)) (node (lf 14966595743) (lf 118211393167559) (lf 68726792478797) (lf 128654940913716)) (node (lf 102816082649251) (lf 14027448519) (lf 1085498367919587504) (lf 102816082649251)) (node (lf 1482805) (lf 729175) (lf 3260687) (lf 1482805))) (node (node (lf 2214780949) (lf 1144019321196232862) (lf 15504007331) (lf 3309935)) (node (lf 15235063971) (lf 99135754527527676485877768) (lf 1957999) (lf 126457259802696)) (node (lf 11879686309) (lf 12396716465226540220488) (lf 15638143161) (lf 11879686309)) (node (lf 1515577) (lf 122610379350171) (lf 3260715) (lf 1515577)))) (node (node (node (lf 1638537) (lf 102816351084699) (lf 121510733455517) (lf 3547567)) (node (lf 1946378261) (lf 15235342531) (lf 57731273269289) (lf 3473789)) (node (lf 3154452519) (lf 129206375243971) (lf 132507192058031) (lf 1785946)) (node (lf 12819226791) (lf 102762974726246480931749908) (lf 210015244501054) (lf 12819226791))) (node (node (lf 10403094675) (lf 12685107373) (lf 8523603999) (lf 3539285)) (node (lf 1302559) (lf 47833655337027) (lf 131407546245291) (lf 126455112319016)) (node (lf 6789194545579406164104) (lf 15906480331) (lf 1974385) (lf 138554169589866)) (node (lf 1466419) (lf 122610110881991) (lf 3482023) (lf 1466419))) (node (node (lf 98966516703378) (lf 1564735) (lf 6376104017) (lf 3490145)) (node (lf 12819095703) (lf 127007486173379) (lf 13429734148749316948012) (lf 109963645616186)) (node (lf 837765199746654370) (lf 14966972619) (lf 958563) (lf 837765199746654370)) (node (lf 93091568025196665124454420) (lf 5973385289) (lf 3424537) (lf 93091568025196665124454420))) (node (node (lf 50031738724379) (lf 12685090993) (lf 1892455) (lf 3457393)) (node (lf 12013887651) (lf 119311039013063) (lf 62129856929839) (lf 139651399532616)) (node (lf 15906218149) (lf 131955422773452) (lf 15571026104) (lf 15906218149)) (node (lf 3825639465) (lf 122060556427418) (lf 3391797) (lf 3825639465)))) (node (node (node (lf 1679533) (lf 846779546229620890) (lf 139103053717661) (lf 3227975)) (node (lf 6241394717) (lf 46734143692867) (lf 15638257865) (lf 3383707)) (node (lf 127005338443943) (lf 129207314800843) (lf 131407411994831) (lf 138553095848026)) (node (lf 1450033) (lf 119311307415701) (lf 17114710238) (lf 1450033))) (node (node (lf 12013756563) (lf 103916399665309) (lf 140202699612375) (lf 3473751)) (node (lf 2080595991) (lf 56630687883331) (lf 129207851638955) (lf 139649252048936)) (node (lf 8560118009301034107016) (lf 14832738501) (lf 13577312605488242360368) (lf 139654889193596)) (node (lf 417827) (lf 122060287959190) (lf 3178765) (lf 417827))) (node (node (lf 253975) (lf 8523341855) (lf 1585317652275527712) (lf 3424615)) (node (lf 1318945) (lf 1035941177416278210) (lf 139104127639757) (lf 126456320278586)) (node (lf 3288703013) (lf 16040845519) (lf 811059) (lf 3288703013)) (node (lf 846776247694688404) (lf 14564384969) (lf 3195163) (lf 846776247694688404))) (node (node (lf 10404368998033204142098) (lf 104466222612656) (lf 13208364209916567142438) (lf 3424627)) (node (lf 29140078370853) (lf 128107668906181) (lf 69826438324327) (lf 126458065109076)) (node (lf 4228259887) (lf 5704933443) (lf 1711436585663037500) (lf 4228259887)) (node (lf 1531963) (lf 1810525) (lf 3522869) (lf 1531963)))) (node (node (node (lf 148439304618014) (lf 33539064504349) (lf 1135028616763637916) (lf 3457353)) (node (lf 14832345243) (lf 117111478853827) (lf 15638012073) (lf 3506559)) (node (lf 126455515504802) (lf 1053962173263995074) (lf 140203773452495) (lf 1966192)) (node (lf 97318524526761) (lf 118761551593620) (lf 140203706269886) (lf 97318524526761))) (node (node (lf 46732801122323) (lf 12685058221) (lf 140202699579599) (lf 3391835)) (node (lf 86441664369572614550798358) (lf 12027736550504854511682) (lf 1062978719843958954) (lf 117659824472116)) (node (lf 129204361732267) (lf 5436465223) (lf 132507057856721) (lf 129204361732267)) (node (lf 12148170899) (lf 5973401685) (lf 3293453) (lf 12148170899))) (node (node (lf 118208171532435) (lf 17114325167) (lf 6913024035) (lf 3457387)) (node (lf 10805821596) (lf 1646665) (lf 1135039063399416012) (lf 116561655005256)) (node (lf 11879686315) (lf 7583965263) (lf 1851570) (lf 11879686315)) (node (lf 1396149973103820838) (lf 12765570287955625001034) (lf 3375401) (lf 1396149973103820838))) (node (node (lf 120409073885339) (lf 103366442483872) (lf 1071984270166999238) (lf 3252619)) (node (lf 99517413531813) (lf 8560262142083443769480) (lf 69826438291535) (lf 139652204838996)) (node (lf 7449600047) (lf 5839151123) (lf 139104127525053) (lf 7449600047)) (node (lf 105016045559987) (lf 6241869853) (lf 3473719) (lf 105016045559987))))))
set_option maxRecDepth 524288 in
private def p1835610 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x193246fc0c704f923760d8805903d6078c41a83ac91b71a2431948d9814a006246bc7ef10d116962d2800082ef05dc0ba81de91ab08cc2c148d381d603a410848d187fa15d2467c16104212336089845f08e5232e24f8848919313dc2c548c7829a0842462c357004d230e16183b4917f0ab445f48c18182026406f48bf86b60be242fc5310ca7217c32948bd86f61bca3adc6890cd5138610c8211013a1d6a26fc4df002e1382309c6830c2522ee0da825303f922e600a801309c522de2068585116b0fbc1f68171013a1dfc00c48b3819e034c3c548b190c21d12457c05907920eaa32bc6570d021a6c2c648ad882e105400c48ab86ca13a424584c50a6122a61df882c866b0cd41b648a7893a20923d5c89f0f56097c45346758cea156a453c89f112d22961d787c90909228e28988a184c6166244fc43f0a2122761eb87c29137110401348998b36225e1308026912b0f541ce489386661522448c0270eee11042cd488f813a0fca2e0c6830b812236144831c9063156c41883a691171b0c2b286f4839306cc0e4488990ee0e9a443c1b10edd22162ba87d5071118ae340862a8b9f1a042e7488191021a7230ec6810c39220e02581d28c07183c30148818cb211c243fc4b7043121f601b808890f7142c2cb4879874e11c443bc6590c6d21d60e2855e90830f1442048739076162a438c6710cdd1e8615a836505c918b631687a1039521be27882b50fcf1f9c2c5405b83c2016c0ef45c58b8a007a436c56704f91f2e3e5845290d7163c41e81e08c9f19443274869898a15d2433c21b0af12196110857890c712e42ae82128fcb1f94323478f8f1e1a1a430c5310d2b1a5442fc6970cd1217629584b890b706ec10948598fde15e242bc7ef0b152156344864890a713a4428c45b08e1213e12781de90570ab4415484d9066157a425c4b30431185e30b801e90930f5c2b7484780860732422c11108e5210e1e5884186ca11422d5c1110ab611cc2d58674907f077c41ec69b0bfb1a042fe483b8d3620e63408656906f118c25c48358c72194430048338006001423648318c661a2c33a482f8aca2042318c059075116d631380590b6a18c41d448299052072a416c373071120ae273847090531f942f6482789d6162a412c1f30ad5208e1b9838c904311b42af481f89ee11c240ec42b0b15206e1b28530903313dc23945f9892615aa2e5c5f90d2e172a2d2c6850b491d4e3a9801e902f01641d5481580b2078a409c10908e516de2db801090230dcc2d1c043071916862d185a08ccf0ad41d345c98086072a280c01f0a0217243228666901f0a2419582a88f6f203c3d384db0f6d203e2c28583082e1d22406c5790d0e16d434a8744901700d403047a7848e1e9a404c50f02321202403c5970b3609843c447f585a61fd2402c00705a211fc241850f0235200e19b82a890031c7c37284910d591ffe287854a8fef1fdc35986a5004e122c28f86ae8fef1ffc248848f0fee1c9a3ffc6eb004e123428f86e68ffb1fe426e84db0eca00643fdc2470b091fe62c08583048a1d9620987648fef147c01347858a1e1e1230fc6710c3d1fd6286847e8fe7094c3e947f188b2042424047ef8f361a1a3f6c5050b2d1fae34685748fd310ac3e987e78f260e9a31ac6810c691f9634b86308fc70ad423847e1837608b40e847df844207f230cc6530d2e18623eec08707e918a6314868b0c911f6e14382d68fb313fc2c547d7810e08622f1c2430b0916ce2d985e28e93136c3a445ad8b5a17c23eac5ad0c551f4e215858e8fa310fc3e7c51f0b2d1f362c587cb8f36191a3d5c5990f56166a3e4c18f004d1d9e3b386948f8f124c2b447c583e215b22f7c68b0bdd1d2626e80188bbf1d242ef45d18ca217423e1c49b0ad1175634185d48723127c3ce438b871615441c845e1803e01dc2e185d78d0a175a2d7c5af0bc11f062ad85ed0d2e19ca3dfc4350f7b0c5c1fa47bb89321ee60fa856a8f6f10542c046898d161a223dac3d50add1ece1ea856c8f630f5c2b447af84ba1d1a2d5c5ab0ca917de2d985f68f5b07d40d581348f5711043d4c513004d1e9e12280188b6316c431647a5839a1e8e31687a18ca217d23cfc68b0c511e760f9856e8f371a5c34a4799886e0eea3cbc3fd0af11e560fd86058b6a1812310c5b10c411e4e31a86810d351e460f8856a8c2f171433f861687a70f4c1dc45e78cca179a3c7c6970ca51e3619b8018847f08fc00c477f865a1dfa3c5c3d5076d1e261aa87828f0f053426047858a1a009a3c1c193004d1e0619783f28eff0cbc2c0477d840a0fba3bdc13d04291dde1328263004d1446288859680b7017402d87768ef317fc32cc6710cb11dde08981150e7f1cfc000477580760e323b9c2650882167a3b8c08707dd1dbe02c81e08edb04440ef476b8ece18c23b4c43b004d1d9e2da86268ecb104400c4763847a135a3b0c23d047600623afc1c10ebb070c004475b897613040b8832f00311d6618880188eaf14743aac51b004d1d4e2e185a78022169c2dc475189d211ca2d0c5a100011d3e2348319097d1d36234846b00111d2e00080110b421a0c2db47498d2e17e226bc4d909ae00623a3c1bb045a084a3a2c2530b191d0e16583b48e830c4c149473f803e169434285c28e7b170c00f45ad8b5a1a3239dc28b051212e239cc09b0031) (ReplayFast.packedGroup 6 0x10b421781b3044221942bb8405007e169c2df873d0cc6087c2c6869b0d32170c303804503f9087e27e84f5099d00fe0d9803e843b10141b041cf8b7e198c267417b81ea1d2a022c1b3043a072c2d480290bb201da00fc7230246094c00f403f843a05543ca85ec803f0f740d982210806219434686870b8618143cd81fd03f616342c787d302f6108c217842d008a0ef41e581cf0d521a9400f85d9076a00fc16581e70d5e15c4278849b0d65073e34683dd044207a40bd85c30366072410e81cb007e03d41c385d90b8e179c253813a808b100c43286870f36163c216842f0b1a08840d9860503f605ec0fe868d0b8618ac1ee8379003e1cf42ec8077008a073c1c680e10b4900fe0d9821f039600fc03b437986f200fc1c645bb8cb216ea091c1230d8524fe1fb821b0b09048e09187208b4b0ddc1bc85a4925f035c0cb827e839b03a40a74123925e048c0e6493d84aa135c3fc412382461c8a49dc3730e1918b6316882292730eec49bc435004d048e09181e90d59211e1b286e48247211c091493587ae1842423c7f904aa1ff426b81258e3e13ac38e41238d5a048c217842b108e1d1434d869d0b8621c410f821d0392086c2c2858308260492423c7450d5a03dc091842b085e1a6c34e85c310e2087c3fc812504ab104c3fd41258ffa24d4381880109121ec2091c6ad0366162c34d85c3043a24dc42382550b161a6c0d986990c0e17f43fc81230b0a086c0fe80b703c1048e0d9858b0d361a7c327869d10e220e42fe83f708260a1409284c30e061ff426b871f0e3a210c29986e502460f5c40c86110e35087610e80f7039124de129858b0d36170c0d989370436172249bc6ad0b161a6c2e181b30b0a160c20988470d36170c10f85fd126e0496092890a926f1a74438893589861d2438f81998a6614c40cc835e828711ac0a184ba8bbb0dcc1d4421f8366087c02281ca81f3177407c49338396023c0fe42e980160ba2497c1cd0e4224bc37a45e182f6178245ac585116a1602498c4d70b0524be0fb888e916f0d3c446488f881a16142c08171116e223c05380190efe0fcc01788fa911f05c4206839d07420f6419c82a500320a2444741cd839a1b0a0fcc50308fd073639181cd0d5a24bc496870f0b1e1bd41fc8375036607bc02185a30c4e18bc30785f707c207e40e547a580861e942d1492f925e1c3a2d0c37706f21682497c69b0c561bd41ba83f90b45184e1b283d108a1168e1e685a2839b1b0c0e68612882f160c2c2841709ad184e390833f0e39073635687230c260734496c4270e1d247e1b284eb0a6107360e6848905c70f542b441cd87aa23e42b4869b0d3a1a7c2e185fd10e2193c0e686e5092e247c38d41cd8ada079c0d9891f0e361f1c38f836509d614dc129890b07a20784091845500ce0732170c2e305c21142230c46107030e0431f43fb87f60d861b084509257044440c49298e5a0d943744285877e0dcc34d869f0c5618d414285c6924f13c43e68842924b1f944204923877e0f1436f49218f26162a48fc8f904a607a4088883d1215247615a88789237094c0f049198d32162a48bc35505a924561a3836c8c27243439187030e1e0dec47c869b0c6a1992039c0730e95184624b8568867f091c20b841509ae1e9c2c143238e06109438742858c9e0e9c142845085371bd41df8702850b0a1419f838d071200fc170832305350af62eb8074848f16042c2824709ad0a6e14d86110c26168422f82bc922723e4488c63f0d31175e2eb873c921b2434487c42708561c02486c70d084a1c62485c1b503bd04fe09f84bc92130e7c14383b8920f10fc44d44e180120a3c1dc4363829a13821afc36306be1d4a482c0590759240e06380de9203046424348ff804a0d3c2608673029d23f624a847e9033116c40c44a989d212a247dc0cd01111a2e345871e91f3094c2c748f786ae14ac47ac0210895111e23581bd0abd110e2238023088523ce234855e900b20d40f1469783a607640de81008d17131438e468587fa1c3a341c681083e0e6a340c39f01520e6a33dc289054219ea33cc003037e19e233fc8650d8519f600a8088874b0e940f1467b897219cc2724679809619de0ea81d302da040233ac319052519ce25c8165098119961e386308cc31194402401f8cca007a2d4c6650b51000633f80008bbb19fc2ee46518d0a1982311c6850c45179634185e48b8f1a042e3463f8d1619d231ec68b0c7d181e34586068b7b1a5c2de460f8d2e18f2305c60f0c15174e30785d28c87194432146398ca218e22adc67d0ab5176e33d855a8b8f19dc2ad45bd8ce6156a2ddc6790ab502fe2ed80be803f171c00f40118b7600422d4c5bd002100062d480008f0f11ac3c3484d806e2132322c5630c8923962b188e490cb158c432480988ce20223f0c1f10fc12236195888c91e30d5c1a4854a91c7151c1a5854c8ce30c5c23185170971197e18b83588be319c432f45c38d0217c22dcc09904f113ee47284fb003e170c34285b911c61324263801091df033410948ed89a6135400c48eb828a0842474c2d306b117062e0801e91cf05940a84851856a2142472c407045215e2471c5770aea08a411384050021238612b842f0b1d19160208229039516fe00886450b7d0206040800890c313142bb46f387fa1bca337c36510c22072326c66f0ce2)) (q (ReplayFast.packedGroup 6 0x1a642c945018f36183c2c7858b07be05fc1a185008d7306d435c49d9865a0c724ebc3730b7b16f42ba49d587ea0fb404f808893a7004c21049d180660222443c59b110e165a178c51d004d0bb617682f10679156e0a382108573203c1fa83ed013e0cdc21042b786e60efc418855b05720adc301805a887f10fc4e7c51b0b2d273628e85989397064c2934887819e1e22414c191004d16ae24685aa8a4b16244e54523836220a220ec1eb110d106629180250a490f0e20c80150839019e1e180669397071c00d47a58aca1e922d4c1b30b5118b62b2862c8ed715943b5482983d620a233dc28b0cf5089e2b182268b4715942d14077878a01da0f7c56503dd23fe1ab88fe903f116c40f48538916214a4e4c4f70b1925462b089509203119c480498988d626224b5c51512d507360c481cc934f0d344d34625806618924e3c2330b09271610d803b03a522a620188a89387109c1fe8450938310ac41349bf875a1e4c3e949bd8006013a427c603109e166248fc491123d251611089448fb3010c0f581ca885b10b43ec49bb8ac608842bb49b981d6046a1d2c3a50c6126de306865c936b038c08049b384ba16624d8c1b103c5177e0f185df024d26be3e2804e935b0014027485590aa15d24d5c42b06e6100c1d389a991b615d24d3c28d05ad269621583c70ede20d448249a386f610c433344098ac2102414c8388934301440eb499f86320fb24cec28f05ad0b7614782dc9337021c10b4885898a158444249998cb21a7440e499785160aa24cac08707e5264e2b088ab080619ac344886893230a2c152498f851625e24b0c63f0bf61dba488c37b122225824c6c8d30235262e01a855e874b15641d2444d8e7611324c4c14d097d08de11a823700311e7624c879c905f0f0c41743e387aa0e6a15ec33b01560062049c3e307be02e404982bc847b16142c0823d0e91087610e827901ba006210ec1a904ed025610e845108a60d7404a8752930f1f444c08985804e11044c1c2610b352606290825f0b3125fe0de81bf00111f9e3f383ee92fb029c027445f8e0a117c369497b8156027c10a497986720a924bbc4310b1525d604e808892e7090c052858492e3028413d496f814a037a4b6c09f011525ae231848692d3074c0eb81f3020122c61b288b08ae312742b8496788c6146449949658a2a16624b1c37b08620ea24b0c4310b1d257e1bd8425075125761f6895b86ae12e24acc51b12af10ec2cf4955878618c24a9c561080215e24a8c37508020e324a7c3650a6d25362018864929711ec2af4949829613020bdc14b04c6086207bc0f702f518b602183c30c5920461ba85650786204421885b48b9701a42e581e2928f126c2b849458ac610bc2bb44a78236120212bc11b090d089e11384a680af095c02b81e0928710242ba466383aa09a40eb460d8c06078a2d4c3750cc508ae2d4860d0455198e02186628b5713a422d85aa8bc3061c0d64433886617824a0c425108124ce0a584ba9237034c066821490a70ad442948298aca0dcc1e18043105218c23f2c3730cce1f94421488184ba166a42dc49f0add16f62de86868ed70efc1b986310ed6168a3f3c34f07e51e8e1d5887708e91e5630c82e68493092412580188f1b160c2c0824904961e323a8c88f081a16142c0823b047a1d2e19c80188e87084c0b182188de7216c10b818b11cd07e623181f88cc71594110840103961e8c1c6462581920182302c46508ce00220bec1e102fa078a2f9c45b0ea117b628184808bd30ee41a987da8bcf06a42a445e189e60ac43f345dd8d0e183c1ef45d98c161a4a2dfc5b10bb516b641c84cd8c6a13322d2c58b104e13c439244f588b618fa266c3c5056a11c42aa83a688ab133422a85b7080a132c2ba4455880e08942bc421f86ca0f44309821d08aa101c10f44cd8446129e266857680cf18d431585dd00ce208a22fc1111215043622f810d08e5113e144844d86560a921c3c0e107410abe157838683df07bc2e4442f8b5a072a1fdc4ff056622043ec438786fa0e9a1bcc19b099a14ca1b3c3fd10c90d8638f84f10e350ca61b983a685cb0f5c3a142cb88aa0fec10fc0d90ea50726070889482ab0a1c17582a481eb03d41f6412387fe048a04bc3c506ca210404b845482a711ac2af412380de0f8207cc319001103d606683f281c3026c017804e816f026c1d040b1844615dc0aa81fa80ef0d7415882e68037006c3614045836a246a015c32906d9006e00d8722803f100c379401b8036048c129870f07fa109c43287ef0b1d007605b802b00ed006e391801f07ba048c129801b0d4e07ac00e403f8f661aa200ec1b304420de400e858f0d361a642e186890c0e072443281fb02a6038420280f9002100761bc81b3044210bc21682cb08561aa421181b3044221941fb844d089e0f5444a82e307360ed401d8489052a0ab417581cb0d4a17cc30f82e4803707bc37a83dd06f2006c343879b06c2163a00dc37903660884432857707ee101401f821f0b1e1a6c34c869f0b9e170c303864f0392072c0fe81fb01ea00ec1ce83bd0b4e16fc02286250bd2006c00e80b7016204ec2628366843f087c1bcc1b304420de21b3c45500d6002c1b3437991ca1a3434385c30c0a24ca1b0c42d085e06cc110821f05971a3434385c30c0a1e6c0e581fd03f6163401e85e0843f) (ReplayFast.packedGroup 6 0x2a7e22783f301120054009899113e111362268a9f05492a8e1f683ef089e299452f4aa1861607f45318a79004a064c09f873b089a002417b82eb073a299401683ef07a6097c2254a63901e298c09f802707da23fc1ab8997153f005c4f6413f832604fc4f649c99076272254ec7710cfa0fb254dc027069e265254cc72f0e5224ac35a4a918e621cdc37f86ef0e6a264c3954a8f951e1bf42b286ca951f158c2b086bc950318941dd445f88be1aa253ac565003507f60fe830b15021762458c4f70b2519f6144800883fb160433e8a79061607f4548826714ea29e41338025089622545478a77091222c43914a9390e22a4a54bc01b152b28343904a938dca1c74356891f0e3d2a460fe8a7904ce00940c9818515121522547c2eb053e0f4c546c02d00112a2e0258008928b1b644a286c894eb009444683ec83fb19f418585d9019629d4211843b0b2a10dc3e48a89004e032c532824f030a15240fe8287053e0a2c24383ad8e3e1b9438e871b075a1c0a0fec06d001200dc1ce884d0ace126433b86c303621c8436a868b03f92a2617a833106d929d633e85d9019629941f6832b051229d212bc49904ad2a1e1f98a85810e00222f9c1110be519f633e8a83901e0c2c1f98a81810e082c480c0090516157a33ec67d101e298c133880f1152009a33ec80f07e62404010867d092e21344ba858692030084407830b07e619f41f6824f09122a044804a65805e2992540c0210cfa0bdc211824f086e125c5198a3d109a0adc1458008856f157c2b681af03ce1c6c38182b70de929fe51987230b1e1a6434487210d1629522bbc68b0aed19f615382ab000a19f21f8c2eb050e0a9a185c3f1061629e453ec259004d0fc61858a7907e2009a1d6c059075929ee1d782d494f3034c06583ee94ef1a2c39048b18daa1c7c38e86e509d622c21f8c3f108d629b21f8c02107e2001c00185d90112299400a8a7594be0a92539c14701e52946132802687e329441858007049e122440782a713120bac1f880d3004e098c480c49714e50fc64c4824f09120fc404280270326098c4808a73893e29c63918a6f8d5a1c6c38e89c9107624aa523c58f0b1a29142788a4694db064c0c584ba94a3001c154880f002a2942519ca330e4129465288a6381a6032c1f84a51800602241f9430b8616294453182f70046000c3f38a65073929ae3908a69941a299e00d86d494cb026c0444a6380460c2c0038003054a005404487e694c31cdc39788190e51297e17b839c8ca7194c4554a5d8d8a1afc36388530d75296e22d847294b31be422d86f694af1b4c1b986d094a30c2c0128023000e000c154880f002a0224528826694ab15d4529c4030de9294621d83f086170c2c003849b054a0cac45483ed086a124c21189890936093c2448723149a293e34d858e949b20e451bc71d0e061c6c37282b5103d28d638e84f70e3522a621d83ec861707044548a410fce01fc51a80030616108c21a834f131228dc52140fb83e603ea51fc6ed147e1cca521c71f0e46169434d88390e3a1c0c38d88530dc90c2e0e088a90fce01fc003800307da0c2c1528a3785ee0e7451b8a4294971c8c524c42b0e05291e2158704948b1cd4215870894871f840274a4188ce157a51fc7370e161cbc39489e910a528e639a872710321cb2454ca35000e0a5424482a9101e0a9c198898905d6125c24f8a39086a22a42c087209153108c12788a8947b1c7422d871a946f039c2af48a9946628dc454858f0d3620e438e871b12561ab251dc1c10abd22a638688a90dfd28e64c4841906b128de313879b0b1e1c8a51ac43b07da0d442cb4a338ac21bd2518c1bb01c1278e0dd84bb09a623b411b89e2945f103c44a40bd802a005c126406b81b2114c05e806a874b18cc2fd83a48bb31f9c44683f280e7017c1dd406f80de01ca0c7c18f023507f611089bb0bb207f2516c3f90b4528ae28985989453003c0974a27873e1a040274a078a3e281a512c2d10011288e0d4890304f528861ab80d30f05287e1a582f8943b0c644f842418482037a0b3c1670359286e19d8a1b04f6029400c81651182085250dc33b02d6006404f897b042606040e081ad09a2054246cc1f504ee09e40d388d8943309842cc423f848208fa3a5c89507c6029c3a5475987de0fb403f875880b717f42e3845d00b5285e1ea83b491d708ec47547c387b21f0a439c4970ad5206627b8873103103ee07d81d0922f120448b8482829305240134a158a421662509c231045e0062181c3030ea5284611d88ac941f05041084a0d8ac61b0a505c5070a12009a115c15d045525b610b8211019625b2504c07f0031125624a850d140f0b242424a05881e102c00c4a0386f610943334a018492160c0b781d693ff158c29249fd82e205bc0ec49fb89ae12ea3adc75b0a611e661a883f50f320fb44fcc09f13a123be016806086bb034c47742b385660d7417349f78322046a4fac3c50ccd27ce20583f293e312fc25c818d029d27be03180d493db12e425e846b13d7062c0a749e98cb21a74278881c90ef044424784748ae307d42b843ad856a0f2442988770759279e0e080088b3f14842cf49d1819227424f2c4010ae9278e03f821693c3033c01c48558a96151c1ad84c310aa11421a2c3450055079612981b503c9277e42b857493bb0f5c4d349db8c7e))) (q (q (ReplayFast.packedGroup 6 0x2ab4502414387e20bdc1ce885d07e20a8c17b839d009a006402582eb017a21440a184471201050e00488f70285269636a85250d85255e0fa856c911b111c00443f1854e125c24d82f7055200541f8880f100602f41f683f313a2213447d478f8daa1d161298a6e8db71e3c43446cb8d721b6c39487330d6a1b2c3ee811109e21d140f4883e90bb23142ec888d0046299223cc1ed13490bc654d81a110b902f607e82f1017a125c22782a5002a0cdc43e855f08f21662178c88f1006160205ec0fd091202f455e8abf05ee127c2b681f10b36166421e843b12ae0fdc39086d50e361c7c33f868d10720bc438e85f30d59255e2cd843b087a255c2cc4abf889e0a942f8801513e610f421d88fb004e27344264abd8b361ea62cc843d08761ea2545c44715152aee37485f30d49255e1ce88c505e2255a05ec0fd05520a9c00a801705ee126c24f87c50b36166405e843d0bc2037c13d492392461b841e586f09573100c3994ab788061ca243ec3f301ea21f23d0c7290e161ccc3d086ec92bb0d4c16b40338066002249dc93b0dfd1b6636c858a83430c5c4ae4149834205ca079c14901e5256e18b895a813b027443e40f3897620a40794ab587de0fcc21d888c956718c43824a9f8c621c1a0acc53702b214c251fc6d3147e21922dcc09d0b7127d637b86f113ea1b7a4b8c0a712e128fe20186f092af223451f8956953712e40c684be94c71d1436a46d994c613c447c86d894c723e436b49d190060aa44078015002e0fcc07a89d111f6000c1dc88f70896291e25e8025029d21461f68317073a2a8c42880210a5520ee0d1827683ff07fc2ec883b073928fe1a8888c92032a341dc48c587da20ec1f9485187de1ce4017814300111ae60d886b89077033453247dd84a61b6a32fc2530da917c622782a5066e0fb22cac40d10050bd6460827a83ff0fb45518023111907f609f858d107607f209fc13f09e213ac39241fd8b1a1a7443885370e4e1bac38488510e5904fe39384f70e5903f609f80fd118a2a7c14582870512001c00281fd07ee093c32f840d053e07fc53b82f504b2009c55a85f1147e165448081bb141917c612b855f06ae17c20ffc13f01fa07f432f8a050732001c24e822f03fe2aa4081876983e2074a0ffc1fd0cbe281409f80fd0352001c00281ff1201197e09f80fd118a2a7c145828903fa0cdc155849f092e122417a824f14e10bd63b48ab281fb03f40fe833714da04fc1fb824f02aa0aa4152840d140a0bd424b81450cbe2a6c2ae846b0fba0f941f48a17042e086c11b8a950e421c8c42c8a468fbb12f40c98a6306ae1f74004465f84c6099432f8026956b24dc50b45f184160fd207ec1fd066e29b409f83f705520a941cc840d140a125c07e825d156912a651e868f0be21c7438f84a90e3503f60dd830b01fa208255aca77049e2a542ca8720955306ec5544a6d89360a92462c28b051212fc536873b041a0fd406988c48ed3098c3b44ab387ea082c2af4ab1828a12fa54fc0d3153d2abe3af855e95530704081465f8876146c32f4aa5886e0ed2185c1bb06152a6e5368145097612fc18b852a83ff08240ff81729507034c0134a7587ca12e41ab852a8dbb1b7437f8a750d9929e637087070e0a264c38441d7815202ac0eb4a5d80462a0a397ca5d0d910ade39786ed0e161ca4429873284cf064c2cb40f381e6002209fc2b703fa29e41f2813f01a6099c069876894f329e415b81fd15522a6c1cc840d140a0a7c552849f155e008c01080cf0196298c0a18009007206fc5354a69803629a436d4aaf940a099c0c98143155e099a552c1fd056e2aa417a833702aa098412f8aa4955f29b409f800900ca15741f48038955700e40044aa58eaa197c0134a9b901e2a944014a79856e07f453c80d307ca10d409f802694f307f419b815514f20bdc1da4a79866e0aac1c983b4856f29e455580d315362aac06981fd14f20adc502840d07320cdc21a87c9004e064c5578ab1053e127c535897f03e208fc0e94ab182aa264415284870abe001400384a1038a07d407f823f03b12abe555843501a607f415b802703262a242f38a04955729e40fe82b7140a10341cc833715560a7c24f8a6b03e208fc33c8aad83b203f40044aab83fa2aa619b844f054a2a96002844c94f329e4069843b04be009a53cc1fd14f20014144844c94f30adc54f81fd081e0cdc1528a79154a125c2cb835107ea21340444a5f94ee297a552ca9f004d113622683f4953f008c065888d07e929e60fe82b7081e0094010888d07ea022424b884c856f07f419b8803132e29e415b4a9b88962a0e012826694f3001c002858310eb092443a42b783fa0cdc15582f7132e200c1f8880f056e0fdc24d84970e4229dc519824f0b2b15d4343879b0e4628d42c642b794660014226824f07ea108c0698595086e10ec3e48487147a0ada416c62b105a1c0a52fc6890aea1c82226c09f01960222185c23703ad07f65418a79089a2aa452f8a9b03fa0c2c552844f153d297e5548a8314f211340fe80250326098c52f844f05ee0bac1ce88ef07a6112a554c44d03fa0c2c553c99f15431dc40044a839506113254fca2114bd298e24d84970a55297e25e820d07e51136550830b03fa298c53c8aa3153e001401387e706ae299452f844c953f0c2c0fe8a6314f22a7c552c29f0011) (ReplayFast.packedGroup 6 0xa7c3ae466b81320e4c05e8439066e055415283b90bc3001403044eb8e461c7c52f866b029f1ab40a786e48553284c10a40bd81320cdc15484eb0eca160c11d80bd000a001c145887489d70aa407e87a901320cdc27584210026029405585e1055513ae15480fd09d61ea41548099140a0e4c07e83e707ca1dec05e8005000e0a2c14f855f0942290c0e2478d90821c7a3bdc7430aba2ac43bd829f0ebd1dee21183ac8553026419b82a9081a0aac24f88d50f1a10664458a6685531ea404c8423066e21743bd82a9132e0aac24f849711ee29d420c477b90ba026419b81550f5228144428007051621e43bd81ff04ad1dee04c8a05110a0a2c07e874f12b6058c0af877a90f302645028885053e1ea424488f710f223ee469871a910b02641f380fd0eb921e604c83e50e7612f40a281428ebb050c073c0e70eba1d0a3d4c0fd0f52026419b849b05561034502840f0726127407e88790f8a29aa43cca1314451dee22580c704f516e60c68189090d13ae21d843d142a009a095c23b0ef5039e0e0814104310266073800505120a2c095809907d9052612b84a08257161c1f980f50abe08144ba40998b72039c144828b0342001407e812b02922ad421d843d11f625d40138013013213ac2f0c49f04f617842cc44eb886e108c50a83ac829304ac2dc842301ce0a2414581a1029213aa333c7230cbe29c2275c7230cbe29fa0a4c289000a0a7c0a442b7886a10e401341ff86ae14a20a4c3f301ea23140ff88fb12ea28bc2b38013141e1a5c535412b81ce0a241f9807f01ea16e4211828b034203f414a8489025610ec21b8599004e067c50a84e7147a13ac0a4849f0dea248c15b8a7906e6221443c829d856a1b920a4c0070206128414e814889d70a7c15084a114262304333412b81ce0a242dc8423051606840958a3314ee1c8c38f87210e3a294c27589de941f12644e84a0989d61c7a20cc28b050e001c12b8723091229bc34d869910721a2454c8a7714662952095c0e705120fcc03f80f50b72108c14581a1050e001c07e829f0256009c1ab843504ae27420cfc1bb045a07c443f412b85160a1c14f82a1003205cc24c819f083204ac10d8237141d05ce09e84a10abe08145548173030e060c243487f8422060413b41499426052400c45b981fa039c00282890516068443f8493093a126c2dc82ab002a23ec55a88cf8e462146244878e8b7321442b383f30b7223ea43fc0e705160a2407e83f310fe157c1028567118209e243fc4930936039c144828b034203d44678287000a122443f8061077126be529857890ff1c8c211887e919f10ec45180268efb25c44d743cf8dca0f3c37a4667834609ea2bbc27b034a009a2adc237042112a61178149827a0522195c3730ccd04ae09e812b02e50bde1a483570a91068607a81a11536009a079c6c90e121bec467876a81cf050c17b80f30ab6086c07383ed153a28243be83010656290411d8a6d152a29dc39084a90aed039e2c080e691a71c0c38f872313d228da073c1430ab603cc45b83f3040e081403f80f505ee03f45508a4111a610ec013855f01ce03b451e88a3152a086c2448a29054e127c5268598945328f454a821b091228a424f82a3003205a40ca8a4d8e42139c2bb868d10721c6c42286ac945312840d181f51451234e0a1855b01e622dc1f9820505ee086c5508a410846234c507ca950e4604fc2c586990d1215dc39048d381e6050c17b88b707e601fc07a89950846122424d8493054e1c8c469843510fd234e02788950895156e079814305ee03f42c3855b153a28240e08a0e8ab722dc4ca80f511a610ec00481c10ab6009a469c8b707e601fc07a8423149a2a840e088d3042205040a380f10032009c1a98357086a121c54a8a7713a20a8c3908a7314a92a8645b8a86949b22dc07a84230912126c2498a87038208440a38027086a1c8c43fca4d0d3628d42c540f382862a8443f877107da0fbc3ac877d010a05b418b800908d603ca43fc0fd02862ab454380fd02862ab443f875d0abd2a860a180fd118e2adc5504abd841e12fa55bc0fd0286231c55b8a86957312fc107855e956f0fac3ae8212955b26241f5880e90ff15741f5887e918f0704463480f8382203a539c6870f361c8c537c13f0b1528261f683ef065628223d0c35306ae121a2cac1c108ce165408c80268c3304fc42b42b78f42186415b412b82560652467cab90df5203e0a6821885ef050c07e81bb101e0bdc19b8399140a08dc467830a85ef203c0a181bb14de0bdc1cb8567089e07542af899501ce0022537c80f073a012c0048143148e039c3f04a478376157a521c1f30ad923d65208008901f200c0a180fd101e26541548015001208b40dd821101c62682442c7270dee1c9455b88848b2b29cc01343f189722a6c2954143828616542c04143817a0fc40a1849911ea29aa4d2ca95134923d624b844f054a005419b887d093221441cb8567148219da0a7c91f0e39050e1f880bd0286126c536844f002a005c19b885107aa0fb41f980f511f6112c001884d004a141c0a7485d804a23d223cc1b508f1050e1f880bd0286113c1528015002e0cdc42e49d18e462924521485d90a20f541f683f301ea23dc47d844b0006291c426414f829e12f2428c8c50739050e05e849f14d60fc4151849f03e208fc33c81430732)) (q (ReplayFast.packedGroup 6 0x3c13084e714aa25bc1fb8a050cfe069c346827f1072204c0b4405b82f2122438f86e50e461c0c52480e5103a27a4266869a809b05e4026878315110136026849f00e6012c54a817902861ae4244871f0daa1bd437287230e0603941b9825307820ad4531869b0866016a0a1c3ef07da269c540407380e60fdc0a141d993fe1b0a0a1c04b152a05e40a1849f0099050e53b87210aea1a3c38f86e50dbe1c72039c073009903be39984f10e6d03960a1871e80e7127c0258179018207642d7856701ca076c499846b001203bc18b89a7065a01cc00c896f004e02ac0d1827e81df27e41fa83bb013e23044ce824d14ba09e2072c00f03b624cc2af80e5001227c401a816281cb03bc0728a2f01d612fc1a8812f030e14aa0edc33b09c9076639088d70e45050e2788722809b29ac025c1db02f21d1424f81f3009601340a18a5f0b35050e0ed874503e6102c50280ff0ada08fc1ca81d880971d1424f81db02f2122402587e911a5012e0f9849f02f2012c026c44f0be202641f682a109ca0e644fe404b893e1fa40f9804d101a223439681bf0096050c502480d8cea022416d474583e21d123caca630e451d160ed817909420f642b64471827e13a439844578f2a11c20edc7211512290c0bc86d50e3e1c8c2788a3303b6127c37281f302f21c7c5218723091216bc5318a53077a203434e869f06ca086c438864f0a6e24bc22b41db82f2290c391848903b61d12521c1790f07166c3cc8597148610fc3c142f3951a19da0edc4a107ae0ed4161854905e6111c54680bc80b718d441c805b0756076c23b475b8eb615d2544c7210daa05e45448a77147a28cc37a8703036a275a544ca890e461d562cd859704be09843aa4a8988f21b5246bc9230dca1c7c37a8a5314921f9438148978e3e1c74529870311ae270223cc6f514921c0c1df837311f21a6c31a863082f31c6c44b87ed0e461c8424d81790fd2127437286d50d5a1c0c15a825308f11fa61ea85ae8c0318e42ed45d1856a1fa22d7ca89076d05e6519849d093614bc37286f514a60f2c24486ad0daa002c12981b5022207b448585fb0bfe18042fe86890c0e16bc30f85d10c9e1a6c0588129056601ac073817914c5225e44b849d119d2a4e12986d095130ed44d389f889ef1ba427b86ee94ff28d439148978b36199c2cb8513112d1e662cb87990b351676539859c8f331e644e549f987da27e41fa49d78806275a18ec351063929e63b787068113008c002831301120fd2539c0230042149a3ccc3550f3129c618b867294ab2a8c52a4a6d86760fb2532c265110a002252fc3ef0742032c5324a5587de29941d0414991da0522526ca4d0dc903f61f380fc949b1c6c37a832b0e0528a621b8a290cce166c2898027148710dc06780cb07ea0bcc0b14a3984c628de1b18008834311a418c81a0945f11ac25d80ef0abd0136009804c945310dc2cb459d84c210f42ce4a0f828a283c3a78008849310342c285810472092419c832f118a0e82511c4d7082628763b18584941f051427548c38eca069c13b416982da05a40974235846a28122a4c8c312fd00ae2a4802b097923ee26988fa93c3070410b49d38316084a4daca1304b209ea4cdc83312b7070c2af4235846a03fc0dd81d09267001c2348a1c925311a418c867291f70c444c44181838606044f0802682e711a418c814902e614f247bc087038606043df8219087222ae0a5802686c711ac0e08362910b070c0c04879940a1d6233ac4690ce905860b089b490eb0d94377472d80960e82207c72d125214c2179c3bb05e60eda026c04d081d07ee11081b303f51ea6117816504211b7e43888aa8cd728141f74667887614422f5c0270bcf082c18983f48b8308ec3b244eb8386266a1f8c319052612e41aa83f0881f28141d0419d87de0fb403f830d0031060604387710e86084c1fa8a0501560cb421041738a1224ca0b1c9a70775052618b8507097103f63a18a0481cf17042f5819c8183005c4e940bd83e219da04cc0bd01fa166c073849701320cdc0c0840f089e02f41fa8173054a001404480c10042008c4c8800702aa281407e81490e9e058c0af827a8293124c24c84970a5205220b9c0e701320cdc0c084971322113c05e83f5054a001c2068a050732055424c849307ee03f455c8173061629dc12b853d152a147c275455b95261a3a29ec027010a0fd2073c7f901ce02f415c43e58d521c14383811114b50a2e1b286de83ab044435340e7817a03f42cd80e6828703fc0ea40e7817a026419b8155142e0f94207848901ce050c002828905160a7c1fa808900460fc447d40e7817a026419b8155142e0f942068a0507320fdc07e830b152a039c3918a5f0d32292c53740e7940a039c0a2874e87cb02f404c833714da001424d844f140a103c07e83f507ca14f4044802300422a2429685e686170c2c0dd81610ab514f60d48a1305e90f9624d844f017a0fd404c8337132229b450280fd0e761d3c54d85070a7a058c01380c104f5039e50280e70aba11ac542874281cf2ac41f480e68303125c155412b89360aaa05ec09907ce0f9419b80fd09121ea405e8437086a10e43358875093e125c4cb802707e2199c0c0812b0ec9060621080a5015625ec0c0827a90eb19ac04c877b866e0aaa3aec6b30e4e044451c466b81320f9c07e8a050cd6) (q (ReplayFast.packedGroup 6 0x15a2283c9c9103d10be38d871d0cae207a029c0a700a50fa64218abb0dcd0aae1da83b7051a05b631283f4820f05b4083417182e21e02142c3390555090651185c084630fa4558406780ce1c0a0cfc27f04b625ba0b3c83f0b1904de2178578811316fc2d140678482019c09b81bb0fc208b4044825d114e058410840898dea04dc0f88241037608b40e9803b00ce1ff451983bf02ce1c8420188230c4e1e6c53f808882cf08b43f0850701e6040426a8a0e826f019c120813700ce1ff437a872108061b0c391812d88561daa079c49d0f71019e12080670fc208b40f880f304ba15ac0cf8277025a059a079c71b00ce093437a83bf03e209040dd822d03a600ec51980f30806208c313879b0e46039440e40f380ce0934390406784820a14033825d0b3616742cc843b0a4e061c2c886f514ee09742cd8423147a03cc362872d0e5103ce445823101e607d436d423184ba09dc13e823101bd1cb60d8872c8b23097411989c70822147646c857e80cf0a14445806714ee1bd439084030aea1a1c3cd88c10e45019e37a8241138e1fe43b2816b050a1c8c4e383f71116230c0fa857f049e10ac1df85910a3a019c34d48c3877e271c1fb823304ee09fc12780d70a3b10ac3e58590850b090449e851d127a1bd439087230e361c7c215840309e2207436181b1050907560ea8818918310ac53748b5862e0fca36dc6ad0e421c742f984030db522363b8887f833a002217cc20707e60be42af48678e3e1c6c39086e513261c722c8c42b027e1642283c1bb08d6053443389e30a0e009c042821711f608da433c5090296278a42fc161020205b4275478189ca076c3c042f186320bc41f88a9b14ea0ae22d7c5610b5d0fa61f4821490a7122c4a7484d8e860542409c43d04ca166a06dc0db08a52036274836510a6122c42f45c18b0217042c1451d841a1ddc403802702f714740e1808702f5201e042880f004210f4532860b863214f228ec51d0296182c234880586321302106c43b12b20c5c28d88a907ea03040ed820d0979200e06081da847b08f420884130ec21d242c1452d8b1e162c12784e706c504de4518667026e10f40134137914629442cd4133836a244a08fc1370266060c08f42418a5a090223cc11103da016440242418d861b5412084790e450906098843b087a07c4013825f0b32061c13e824104ed1f960f9849f0ad516be3cf86890c7e219c2d747df83ea216a3bac2710ad914b609887750e361f9436a854f0fbe200c211852d0e1a1c2438584f110ae28fa296c52d0de9200e0e3880309361fa400d48038ffa108c491872114a6293411088db0af11fa60fa81ab11e2112c06988de8a5b1c84529852c8fbf10ec21e87de8fcb24f451e47df804e097c2cc851d14791f663cc8026866b152c19a85468eeb04c438186d50dea108c0d983730aca0a6c3ba479984be27323c1c3f3109a25d23bac63f0c6618c23a5c0270e8b097c51547378a4624fc3b541c5800a001c0e244fd8aca1f6227dc4fd09f51cbe2b089aa8aff15fc46a45f3891a17ca238c52f08e1153615e854c850b1594142472d8ac2275a0c0c087030116be2a985ae80e711bc03945d1878a1742379c3cb0fc91b7e15e88c28d9f096443f457f8afe286a351c01714011a4e0dd86f2833f09640cf430b802e0c2a329c56113c90cae1e0832a8c17147451c447188de11c207dc1bd01f515360b8874a89f30dd451644e3878a280a236c35314f50276102809c857b05c415e445f89f2045452d444d876e27741dd42f9852211b20b1c32f09c504c609888b502c504c60b1824d05f2058c02584190eca1fe40b5816f08221e9c0fa88c308be04c21b6c54d11c60db217cc163127a058c025860b0ad6166c2cb89cb0ff209a41a88a6d0b0a0be4226460b8ffa058a067c04b0ad217c42cb87990b3610fc28e80ce8be3165c2cd86670a26033a2e4c5c9091e122c35945c98dd61234352452d90ca1f54417405b8e0a1c24354848d00b513360c9852c88af029406a41638e4213342cd824f08ae079c0f881f514661bd452986d50d7219fc34685c30bfa1c6c48581110d4208842e440cf87ae009c06580cf02c60fd22ddc1f103ea29a2028c02f013601422d7c1af0ab21dd40e944cd88ae07c40fa8a6a88670e64219842087330cec1cc4457809615aa219c0ab014a09fa1ccc3330a990d2e24786ac81132074391404b8096223c044412f8da61a8c36782b506ca002c22b408981121274097849f0f0607d41cc42f9909a0c72044c433094204bc025859b0b2e1fe44038255127a09844e5835106960fb43b2857f02d613342b3800d05f2022440144cd81be09fa219c7fd00950e661ed856c863b001418e83f4825f012c2198399093e050c2d78567001e1d9420887f90f4e069c0b788c3025e117e13f8a5d018a1f22219c399093e1c6c49186d50dca1c8c37a870304a610ca1ccc399083110ce1b985d08733012c126c7f903e2095412181798bc61d940b789fd03a200c4028404b80961c6a0b4c56304421f7c30586930af101ce36486bb0e5e194c363405b87ca1de422f404d8b761f8a025c17900b61e0c0258a95009a127c534404d809a1fa402dc1790096016c24f804d14d60f643aa88070b36165c26f89cb001a026450f405b8e42013402d81790942012c36a8755147a12240fa859b0b2e) (ReplayFast.packedGroup 6 0x4140ca802305a601841dd4195805608940158117020a22140d381950572088c10683ee832b2214015806710060fb44cf84ad146d04160158117110a069c082819d032a07520e8c2cf0e81069e302802a833b0674015811703a90676082802b022e200c03341178f7615fa082c02b034e04140e889c703a904163b8802b07da0fbc0428231004e04143af88f4820b04144e3819d051a08bc08b82111552137c25442318ee2267c3ac822f118e0022112c1c11481088e0608009144a0a4c196842112f616e40a8420d8abe07045128a8083ab28cc0df41958ce2065440141d18ee2145c4cf8a36837f1c8c44b872080cf019c4b38026822f126408b8482834f00ac3b88604833f1c745048722832b10443b087650826135c0a2823083171bd4381872314920ca20bdc483105211fa0b9c48106aa120a0b1c4f70dcd054e2918702828f0dbc27589e682630dcc4aa412b83861f5a08ec6e506961c6a082c771028e04f443f40ff83ea20ea07dc0a104fd02760d884fc80ff06c4361406780ce0214442880f0011019e01080230c1500ae033802b086e01fc1eb8aa5110e0eda03fc067005610dc03f8a290be215a203fc067005610dc098807f013a019c0158437026201fc07d802702f616fa07dc0230ee609944038a72813b08342df407f886e165c120859b1026272c3c4835102a500ae033807f0262108c015809d07ae227451e80fb0dea29dc51985bb119615bc244811c81f7019c04e83d700fe00ac12687df0ad212243c786dc813b00ac03f809d0ffa03cc07f88cf0f210276015806700fe04c421c85bf0ff2093412a8903013a1d9415e816b04fe07d420c409d8b0a09140b187828057019c03f813108460e8c49e802b07ae227451986f50b76232c2b7848914d61c84223809d0abe19dc22c803b0e460f3437a840314661b6434c86890e3615e42ba86d5044a088c0b9402b927a019c03f8131087210d407d80f301fe07c422387910f8a0ebc013802b0aba06fc00483190cea2a6c19c812a805723cc33b8509034a002402388ed120600ac0c5827c81ff28cc53340fb927a28cc033807f026210e421a842307461bd401385bb020a111c1e7809d0abe03fc22c84910cee00ec390840301f61c6c2bc85750daa0894111872302e7100c36c81330d361a7c1bb862b1072193c1c583250b4e16dc30a85a10226233423a84ff05c20aea04ec55d037e027400440ff8346111c21188f300121c8420180fb0af215d410d84c303a6074402380ff1206006413a8311032627b2082c93d00fe04c421183cf0d861bd4390840301f6219436a40fb8d0e1a443cd864f0db2114443a8734813b0c64178880310fa005400984e480ff019c04e842300fe0f5c0b9810501f6227451986f5147a29dc08e84890ad104763ae811d080606042ba872b0d6e1a3423888391089060630c8574823b1ca435a811114c10276033807f07ae05cc155407f80ce03ec082817300fe108c04e84391336018421a8721033e047415b8259034a06040ca8335034e25bc4da833b1125069e12c81a70406083c13b83f30ace269c1dc41a79336157c17c84e10ace1b3a0c0c25909ce06340c0821b05ea08520cfc1c1004e157c12c81a5028e03b40ca821109ce086c0c0c7230cae162a0a1c1c3010e009c01c805306dd02762488a9114de1a6c34f88390c9e0fa437b81d50df101fe0c0810500ce050c060817301f6266c04e80070382157c078819f049e096c12c8061004e11341dd834707ea0ab43c4807f08420cec2a284890e361c8c283871c833f1c8410882190436284c15e8a8106660ab416b83550a8a122438d8a3d0e460bfc346883908ea207c08886b0813b0024147855f013a096c12c85ea813b002429e896f00c211341dd83f5059a02742bb4181820a16fc0b9c067020a05cc0c0819f0846047c00482b708d20c640a58a9b098228cc21986f483030f5c1da83b7058e0b0c08f8009151a23dc12c818082e7041403381a702e60a440cf811f0011067e21c843514fa23da0b9c0670db6047c0cf84d302e600220d3c1051466019c37a81a7084610d421c86de834f041408f83f0833f019c0d38142820b03ec033893d0afe266c12d8259020a0f5c49b859c820b019c07d857f04b624f44cd806104b204141568938820b1ff407d84910afe093c49e8723027e10ba07dc06703ea067c082822d01f6232c0798a330b7e1cb41f8478184b629f2082c067033e2a3c0fa88cb020a03cc2df872d80ce10e421a8423033e1bd436fc11f004e09640a588f7001211a418c874f098210ce26184e70e42100c4ef8722820b019c0fa88cb033e050c08285bf03561274219453d80460084042853d02a20cb4154410580ce067c0fa88cb0286030408f800f07e2127408243f180ce0ae40a1880307e2002436dc8f7010e096c12c87bf004d0fc614783f0834f108407cc07f01f20fd20cfc1f50ff208cc4e387650dbe069c0cf457f8afe271a32bc7ef05fd0dbe4e98216852311a418c82b70a122522147c291051e054a17fca33135d054e54083f4823f07040a94105820a047a155c3b5076e0aac163865682db0ed41db89a702d90bf617f82fd06620dba248c5c90e4e1abc24886e687d31d7454c840307d1195e31285c187ea27641f745bf90ce1bd22cec3b70556189403083f507de008c4ec45278942))))) (q (q (q (ReplayFast.packedGroup 6 0xfe438b40b58486160a059c0b5016607820eac4cb1285074631f87f103bd062e1de86111245062624c88248233075c4d04037823200dc015818b0f9e06220e1c6390755069e0f580a2834702142e0419d8e52219436240c18182076c499418b887610f40c4c027006e2604015417b85161bea0b4c3f5069a0a342e040d981b20d7a078c0f10abd050e1c383ee82830d9427485308107020c2e041378f16221c50b41358cf21812097c3d90721033e28d877680e7113c25e844f131e130202dc40d049216143a8897d0741013e1ec87de806f00dc027843b0f9d013e01b89810232009a01bc143026a046401b8459009e009421d88810b36165c067804b049e139c28d83510f2215ac2b488a907ea1ae40f381f5077a0f641fb806d00b61fdc03987290d6a04ac37640738d7201cc36b81690d8901ce35c8073025e1acc09586ea825f05a4097404f809e00dc08c80270f3220ca051c563026d013e08c804f087622040a0404f809e00dc0a181350232009c12f80a30b3616640068423086e061c16e83ad07b20bf43be817a82871644447404f8e9a00de08c855f006e000c0e0804f004e10ec0a0c59706a22752027c119006e05042af81c1111e06f4001813504be166c2cc8423086e061c0c48971009d05063cc80270876273a01bc55f0232050401b8143031610ec3f3859708160c720c5c1190282157c01b81430386223c0188005026a009c2e0825f084610dc2cc8187031305ec2b483d9075905ee0bd84df013105ee1d0839f12de21b20a1c799004e10ec3de41418232050421d8009062622044ea414182321f640a040ff82560ad42aa88ae814707d412f80ff0346166c13e80a31205050609a8119004e097c004859b084610dc1d6829f07b21f1451341358232199c3a5412b856a04440f68059136e21da08cc43d1305045e36986d114ae2552043c5190981019e01c88130072019c21d802b004e14844504067805600e403387cf004d019e131859e80a71f3c3bb40398056019c01c846508ce118c029808501a6041a029c02b00a6124c01c846700ce03cc3c885690c0a021c21a83b10285021e225885d07b6046c24a4053805600e4231855d00ce014c24c8497025610d43028087004e09641b78117043629dc39181190e4104ae0158053093200e4231846708ca019c42e800910be1f840d387f90466239c2754053805600e4231846708ca019c095843500a60ebc2b4412b805600e42338067089621741a98357090a04163dd811a81f31dfc4ca405380a61f2407c848480a7014c013848500120624095405383fe063409580088073019c029802b0072124c21c87e901a6021401081050a06203c2534105805600e4029802100ce10e404280d309261fa40828a3b020f008412641058926001c08d8483058a0f6c3e340538056019c01c849302e2014c404802680a700ac01c849304c900e6033810501a60214083880f0056045c01c84970abe070c0048319026a03d423e80c103b612e201cc067020a10e4083802b01a6045c011842300a600e415682d5051a03d406081db0972139c0a0403980ce041421c80531246034c0428107101e00ac08b8747151e0344211847f09ce1bd409a8009038604ac01c835d096a00ec10d80f507ee062c0a3870d0e6a05ec377418b8e661c2c376817b904618a4420413586320a4c3bd80f480a7019c08280d3010a041c407874701a204d400481c30072014c1ae414790b2162a0a0c9230e46162c0c5869a826b041c18c8067020a00ac069811701ea03040ed84b909ce0fdc04287470872108c1628293052a1bd409a870d0ed61b3209ac29b0b162a3c416869a820f019c08284390056034c04281170e8e069a082c105127a019c0158147020e067401341078056019c082893d020e051c013893d028e126408d87a0820f05c40a38026820b019c0158105022e271c12c83e7004e07fc0a0835304ae05c2082c02b044a00ac08284df013229dc24b849900ce1c8c39081070ebe002404381d5086a009c1b7821b0233156c17f4107800a07440138107144a112a083c2590b720a4c1f5830d05510416015806702e20414013823d048205ec5238271000e07042ca8119043208441f383eb1426137c08381f5026a0bb41538371067909c6015826580ce05c40828027047a04ac132417186a60d5c23f414792ce14640a584c107d60c640b8814684cb112c512817a849b1d7c122c84d043109060c38183090108f60c4818d090108c634d85fd04471b0c20e8702841b205437841bf8dfe20bc3864195828a135425d406780560654012806708ca119c2318009010e1dc41fa832d037e03042108151015613aa0dfc19500ce00ac23384650012021c1fa8771065a118c012876109d6239c46a419d862e06720d3ca8f037d067628b878680cf28ec0334141838210443b287610282085a033c067032a256c2af85e7001106563c08066820b05ec3e48789090103e60c9852880cf00ac0828493047a221407c86050fea089403340f9820a08f4442802b0926181407c850d08fe0b3c51d8008831718d40c540f9847a2214015849300ce07044048027010a084c2b5827113dd019e11e88850056124c033800901f2030429e817b004e0b140d2850f066903e61f683ef010a05ec146800880cf221403380f911d904160158117110a) (ReplayFast.packedGroup 6 0x18c4319863b0f3e180c361882f1526074202fc191022e150c29d8749014a027c26e88ad0eca13441fb84db113a15ac2b4879101e60694135857f02c2198402f846d090a11fc076811a82c31ae437a86c3147a05e438783750111017e330831f11d2009c06a83b300be0b7208bc0f30322045c3d58161035e0bbe013823d0a26165a0d7c749014a0af4130827a82c323c42884117832213440b0879109ba22b43a480a5057a136c08b827b05de29742b481af07b50bbe2668334835f09ec4da81db004e23c44cd806107760d1c3c4854a822f134451e856909ba22b40bc8749014a1d9415e83f709b60f5c0f0890d0e46003408b827b136a076c127802706d2152c273835513b60bec0d789970abd05863c8856903221d2405284dd115a1d9415e83f704f6093c0b083d70f560bbc27387230dea104c36183910b260cbe3b385a285df0cd401282d30fea1214233811a82c30ef41ed81610a960bbc47e848508ce063a0b0c24f09ce142c4868161046308c42c94117947a05e435c85c70bb61a6c31c829b022e2acc54f816104a622c20c8c5810b061e9c2b5826f0731060e0c881830a8d0c7619d82bd0761095618e847e81b3114c06c845083ff16140ff85828497092c1f5417982f21b944458a33086e14bc0e9832f04aa1c8a0e9c243048e02d449884d903a509564458a3302f21b9421d80e30fca21443c841798dea05e438183c1086e154412a8723006e1c3c191826306ca1bcc228871b0c96192431a863d074e0f7c15683011466222c07184370a5e0cbc05a84d90399095637a81790e060f044458a3301c61b5421b855104aa1c3c218835f0e36062421e86ac88370b7c1ed425580561fe449e818909861c7421986ac82f30b7c4458a33086e14bc37a843f03e2090c20d82990e1e1fe412a8178883700ac1c88263083510fe21b852f06260cba21ec05903da18c441a804481d703ac5204437886e1c7a21dc1f110e510e624d8790886f222c51980fb914e1e440f882430b06090c3a484dd0a8203ec34b4047808e0022219c9c10d2a247a197c03714660c9444542c78b361664539825986ae08f20d6c83504e1061613c827f030a06b20e9c0a903e21f9434b41c38386176a0dfc00708ce245a0b0c1bf0d99052625d84c1065e0c6a028c1bb0fc208b40f8816103a60844183821704b2009c017809b00a2189404583d507720524163442f8b2e16644518a8288432494271441b8e361c8c38f89270dc9104e1ba870e8573192c324862b0d120ae44e2895287ff1c7c34f864f07e3210c37243eb9172160a1f4c7d10eee166c50a889a87871934228435d80ce0f0c07183f70dea07d411988d5067623643dd841b049e0974052827f032e06ac1ae83e90e321b041c8871509e2163c34e887110a61b8c465876b0e010fa603383c311aa0cec11988d904ba0e4437a80670786038c3dd88d5067608cc46c824f04ba07d420d80a504fe06ac1ae83e90c5613e436143e98d361c8c072859286bb1c44362872b084e163c1ae869a879f284c28e43b7884e277a1d8c2130f52027c00c4049809200221d7c6350c56078449181d713e90eb632987d512a10eae0a689e087030ff42ee88d082df11741c0410182de04020e6c4630a2a07344b54391925a1c8a183c25b042101ee03d83f283b7284c12d827a837f0aec38685b5037d05263df8317086a0fb404f851708c619c4339814909ae076a0dcc4630bd906de4628a3107e5025621388e102fe0252049c1b7037200041838092839b0734260417f8b1605fc2c7438b8932149219cc36507fa1d6a026c37b009908e619c839a82330e6c1ce83390e71038e11c85850232038c01b8387881a00e208cc2390b06161419d81bb0006046449880190d2600bc3514119802602a44b440e38472160c2c2833b037625b40b288ad0032046405480e312d10dde0f880b50486178c1bb82790b360294481437784c2097c4b7827f02d606b21b9c3f906ea1e921b8c88908ed0dbe4b1843112410d7e1bd843110dd0d7631584f8869706c43004341893a1eb207fc11103d206c402c80ff066720d44d842c786a60b1c0b64329873e0cdc44a43258bc602d445c81fe85330fe41ba8935079e0624297880108de0e8c37287230d5a0d94213800b0c26192c32486470c3a18f43cd82e905ce0f7c14c829706820afc30a8623104e0c2218ec9f709050c4e3cc843f13090bfe278848b078a0bf4215855510dd0bf64cc87e285f31bd4171870285eb1c8c01b870e85e3004c20f42ed8436051a170c5510c610b76302847e85af1c2c1fe8700859b0fdc38583fd111a1c020dec1bd14810b062498790857724ec01b81e0854f046c24241e1854e078437842b992a21c82153c1e11179090612087fe845715d42bc8321012208aa149c39d073e0cdc1528005050e242403080d1076909d61dc83b501a209d213ec27d11dd0a2e1ea828a851f0f54147429187aa013c171856d093207cc145c02d05160a3e2f4878a85170f5413a827d804603443ed8a1684eb23bc030839d000a1054152402d873e289c01680050f1625741dc427180b20f1c4af42658cea20ac49440db87fe036a131c6f507f21c3a00fc01f0e2e0fe437e4257833e1e52126c55d0525092616182c1047b111401b844a83ff0cec20d41d783c2075c1c641e186ea0dcc38041d7803e)) (q (ReplayFast.packedGroup 6 0x1c0c15a81bf1209036e1ea87c480d706fc34580c900820d3437a802b0e1e100415382f90dca0f2c38e8791114e1224356841700160cbc2e6861b0c92195403582b301b6117c20c432f854e0be437286f5079607c4020802b0e1e0dd42008a3d0b5d0be615384390d150a9e15387230d861bd4020802b0e1e10040df868b0f561dac38142a78d861bd4020802b0e1e0dd420081bf01921c7419788c8837f01040df8723054e00ac49642a7837e1c8c34580410986109c215870f0e06227417183d50132072e3e2802c837f00dc387868b084a04b63d587028193010438d405383621f0404e40418f76072c34585730082142c391878509261e443e18a9705c61f1c36a8703077a10ac064404180a61a2c24984c30a8a0d6c02086d50e461a2c217812d0f7606fa096c5730d1624d420887030dea0a9c00f812c837f1a2c24986e507a20be4387806705c617e4381842b037d0be634584931386192c315863509f209c417c442f85821b0a029c68b0926130c2a2805300821b52029c053069210ba020c68b09260104218c7910d85104e0428746869b131c38e41ef86a60d341f640418d1607bc24980410dea00ac218870e8083112c0e385730082114c38740418ac6112c20b81b30d1607bc24d86e507a21ab400584930912071c209870307aa00b414780550ac61c7438d84c70222177c4d885cb0bf6010401e846101ed10c634581ef09361b942258417079616a20f7c44b082e071c226803703de1c3c2188437088a1c0a229c037152d11362b9844b038e2a5a225c0f30d15111637283d10b520b8c37a443f8f861a2a21bc68b0f861bd41e685a888630ff436182210366283434584130dca1f0c31686f4882706cc1bd871d0e36138c27a863283df1a2c02f87210d5a104c36187030366088424982e30dea100c0f785f5087e16c42d14413874617e40f884c30926017c54b850b082628641774117822e0b5641e87f2837f1a2c24984c301921e1421885450a8e00941a3826b04de263424240c98d160324391870300b2105c24987910d86008c12d8437000e06fc23382d5021211fc4d884e70bfa1a6c40e443780421a2c249811b020e119412a8481055a139c48287931039072e37a84370dca0f2c34584930f2201fc21f8a530d86283438e84c9008607ac2d186270c5e1e7c3cd85f70c92072c11086d50192019c39180950e1d10fe3458573054e058221bca530dea1a2c24987910d8624d438184370ed50a9e01b802b0582019c1538a6a886f10ac07c832288631e1401381a50a8d106638e84c90ea50bf617e8702882f07b435644138a1615141a4887a8193142c4d9403380660324001403380660324002441187b21842207c97f0abd0fae1ea823c879f0d943994299870a0a621e0c56309f50ebe0bc83ae83af0e140eb40898aca02221dbc05f058d0ece21589be8763017c1bb42f392fe0bca0e6c5150399045e0da811683ab15840ea41078102041a045c3bf0e5d01f628a8836801301f400440318062002201ac035001100be0178008800b00140454063800a018a001c003011501860018060874f1afc380804307590e66382848d0d510e1e4c5806286e307c40c240878b72021a195c3a3084a0cac52241cd88c619cc0e6432b806e1c5218fc3fd076d08d620b823b0ec622b42c04141940a0e6c1ce85d905461ce209fc7bb054e00e401b8a7709be0dc4244849f0132050438f8a9503e61c8c09f86e5103619a43cd88c10b4a1c0c21183e3046a012a0a0c037007229dc195828b0e060f8c1fb85750d1a1a3c343883910e21e6c18f87310e6a1cac0a086ee863f29dc09f86e5081e206c39388c9063e207a145ca77147a0a2c09f86e505fa19bc393437183ea0a9c3dd82e30ade0f6401b89d086bf1c7c17f871a85171cc41458734865700e4390431f88460ab450b43038aba220c30242dd8f0a1212041c08307ea19f451342a78f7600aa041c0050046020a13cc0c704f1016e01282a680730b7420887650ff21e9c0b582fb03e2016c01587bb006e00e420c42fb84fe09dc062896e85bb016c015803700721eec2f1841885171bbc406872a80b7016c44740f9806e1c8a02dc037070e019c2c2876101f2016a13ac707035a29e2029c0530b35077e4e388d504ba0cec1e741d18d4216ac363418b8df21c4c27c86c681f70c14181405f81f6017a095c12b0d7d017e0c5805f0936124c24e86c30d5a1b9438d86f5051603fc381418b81f607443fe83910315074602f874503a2009c1c2851108461eac24d83db0f8a062a0e8c05f1432098429c859b016a108c0c541af8e0a206438341ab876a0ee413a80d111de0e7a0c8c5590aaa0dec37186ab02561c420c5c7fd00be126c249849d09121b0c03f86ad0dca1c6c08881e903161c8c3d587b70e06078437a83c1056a0cac1b8863b09ce213a0c5c05f09261c6c24e86ad03d204440c581df049e094c2bf86d48317017c24484930e36127435687fd0e1e17ec2ff879f0cb224ac38e833f09f21bd20b0c70f06ea1bd208bc2530edd017e0c8874900be1fea076c5fd149d017e0c881170a76017c2cc826b0ad5017e08b81ab0322134426e876500be22b4076879107ee01fc51e81e10d8605e404486f481db064426e876500be22b408b853b07ee17e4160818b03ce24340f0826b0afe1c0c39186b902f2) (q (ReplayFast.packedGroup 6 0xf540ed81bb026a04920b5c0c50bc605ac456413592fe159c24c813507aa26044dc823f090e28642cb82cf07d508fe4bf847d0a3e093407e82a104c208fc13c859a83b705e409a855e824b1c8c38185510daa1ab43728a4905c1048e3c88a95018605e42b9805f05c61c0c2088083098600e419f81250dca05a431b887110360afa07dc0c30aa2190433681230a6a05d40cd80fb0e39068e195870882e71c7c1b283c310350096012855f137205ca0c0c6c302d20164199416984e21c3a083c27110e218da07ec23d004e099c2cd40c3818612240bc805f01fa15cc15f81070dca122c3dd871a82a300dc1914107809e05e2061c489152a209406140fd90020f642b440c3952a07c424481790ade0f6408e85f910010216370848f0e09020e0bc85810b0610543d3407b950a0602010c2b702d2285a003c07b000e0214010803704b6104c07e82450aba05441f7866b02d21034205822f055205940af81070186020c1dd827703ea0f642b3836d04aa0a2c381410784b602140a883ef08160aa4083866a82a303f412d841300f6001c04281a303020e840a880131359068e063825b010a281420582a9020f057c0ed40fd84b601ec042831901ea27cc5028145055103c6007857480f7021403d866b0ebe096c3a1407b81e21d7c06980d101fa01ec07a40f18ebe021401181a301a60864078810680f7021410987430622203c03d801882a3001c0108a0502a203d448d830d14250c9627887cd0c250c6e1bd863f0c6609c20abc6bf054a1aea073c15701cd0a9624782a4857f1c7c02f87208387064407f82b50d6201641e4845b03850a9615a811100b20f240f688af0f4618ec2ab860c8507211438d427f8dce1c14388805907920dba132c69b0c6a0d02111c69f0c9e1e32098c989065a04c20fdc0cd04b1079601b8324806700cc1dc41dd8ab210ac3e981dd0751061613f816b030906ce11681bb11021b3c483413b8d9207443624139902e1c0a08ac3c711b9044e14f839a81631c7c282831301610076344801d06ce1c3a058c5970b32093c06981fb047a04e41a784bc803b03e43448563044215e44dd832711ca007429786070366003c25181cf04a602c200ec2230d12158c11085890af2101c3cb86070e361c7c0728861044e11542ea85e5044207dc53188bb04a61a6c00e81fb0bfa079408981150275088e2b1824b038e094c1c582e304460b54381424b8dea17bc04e424390720992115ca0501fa1d0c312878a83af0a7c4d6839e83032a7445b83f282e303d411e83ec82c328742c0407b8156029c03d8319155504c6003846b02e1043634d80bd8c6a243c098870280df1c8c3c88489092e00ac0c086f5003e02f40eb83910e421c7c01581c702f21c3c38d86ad02c213c40a3858b04361a6c34c869d0ed218ac41c86890c7a21c401d810d03aa0f841ef8379071e08ac141806e83af0f5c39181bb12fe152436a82c3084623e41dc869b00aa17f420b80448303090c0e9824b03fd02f63c88497005607840bc87230dea060438183bf121a1c0c39186310c6618d43cf869b03ae1b6429680bc830324340bc8a77003e0604390428187b21f120e5c3d50f8e072a065c3d5142e0ee406882a48007032c001419f838e27fc3654171897612fc1a8831a81bf0e641f240c583e2090c13b827f018a25cc06f410589ce0afc2008383024a067c2cb859901a608f40128171140e119c082412588021eec37286ad057e10c4400840108de1c7c09281c70e461c7401b837107a213bc276870f152a0a04390437187060dc4381438388020afc273819f0ad2165c2cc8a190fa22292170c3c9087907ce01c83b103e60c942f182cb01690afe20084e7033e165c15f8981120d0afe15f819f09ce165c24c870305c20dc62738599049e00e40d6c70f035a088a13ac6c70d621c4c0f481b104e90ba61bd81eb03622582173c271106a1dba165c8ad057a0b2a170c24b0486240c2c2858306e207c4165c16b05f50afe1c182be817b00ec0dd80bc857f1c7415f8720812f0f44212809705950afe20084990d5a0f0437284010e3e13b4277870f07a20afc0bc8a0d0f8a0ff41ea870306462104325863505c10afe23784890503002c1b283fd10d21a34348861d0c9e0b9c17489410c260a0415f84290c2d100638f871b09d21c721e0c71f0e3a125c274871a870700dc0cf40ef81de1ca204ec22101390d361b289c285fb118c207428b90020a2a14ac2e905ce0a54156868105fa0e7a1a0c2b507922412197c7790ed90bf64d689bd12010be623d82f8854b23bc2f082a5073d0be6168840e854f029c10a412b8d7604ac35041bf8d1a1a6c47083c082df0ff41bd8381094a16f2084ca3d0e3629fc37282fd0e4503de451889f1121032645386ac80d710ac21282f4801f032417c86e500d603dc1ea8703056a003c1de82a70d8606fc34580ff11ba1ab4084834081ef0be437282a70d862834035868b0192010451e834d098615c43568417023a04440d8832f0e060b8c016800b01320a3c38780551362177c2fd85ef0c7e05bc322838301ed0cbe34585710d5a0be437282a70d8603fc06442f9887e01aa153c06b0d1607c415386e507b2251a153c06b01b61c0c1e481f1054e18dc32c856b0d1601ac06480db0e060ad40208a3d0912127423a81110d590a9e064806b01b6) (ReplayFast.packedGroup 6 0x22e047808b012303ec20187030ed61b0a047c08b070a1e443e2849707b5022e4c3803480eb03ac0c7406f8e3e0ce4372406d924e1c6a014c029011e01d201ac03501161c3c0498723084e0dd4201856100da1a6434f86890c7a193c2ba80f10af20f7c1f08321094602440ae806e80db1c8c2138375080615842c7858b11f2093c27386d5012a189c315860f0d1a0f7c1f0857501e215e4180806d0986028a04ac723084e162c04a83608147086c431409588061c8c213858b146a128c470817f06ea158429786e50e360f2c204842d07121cf414b86230ca20c241ef83810c86133c348815d0af1024e391808b0e1e109c1ba80350806158423780950a5e028c34686870f36183c1ef8301017a003c47088f9063e163c0bf8501068612942e280930b8d02f6249872308c603cc28181f9037212e426989150482046c3c3819a8147124c2ba80f1098603cc28181b90a8a060c1a2811b01d212f204ac0950e46109c05e858b02fe028c38f84030ac215e42ba815d09e6075436188e111ca1d4a051c723084e100c0518690812b1c8c2138375080607c416080bd0b1e093c04a86870c1e0f8403687470cbd025639184030ac215cc2bc857502ba109c2c786e5079602541298139057102f620183fe8147193c1f8871e813b041442b80f081170e1403386d5005600d42b984030ac21b9404586990d3e1a24125864f01e21b0c23182c10e3e210c21180c1081d022e1c280670daa15cc04586c3129a1a342e1809c81171c8c03386d511f2108c01582c104ae030417e406f8dca210c0e74035870a022c01580a308860714037849b0e461c3c21384030ac21e4400d829b0daa04342c5858f09ce093c42a81a9034a02f42ba89530986086c2a2803506d60da4139821d004d02f605e868c806b15d407884c3118e15141b583690032009c03c80d50426018c01a40a3838a022c44e806f8e460e14015870f00de1b0c0d8842706ea100c0f583cd0086168c1b983ad0146189c3cf815b04521e6c32480d90e3d022e49a8497038a1c8c2b983850806158407d808b036601bc23189a500ce05bc16482c50316162c29684e7090205240a5811a83170e1439181c5011615cc03789a500ce04320b7c46304aa11fc24181c101d2139c28b882905da0c1a045c0fb092e0714391838508061584160801b05361b54033870f011607e400780f1074e1a34343862b0c6a1e6c0c5858b03ba05ba045c2ad05920b1404584c3001e259c0dc85030236118c07481488117022c1d341c5893e1ee20d9c561070a225a0d6c49f03ea21220cdc8f90da903660bf80d883330fdc40840d187aa072c02e856880c30ed41dc80d100c1011616a8044830f0f6442d406180c2178417941858f660b8c0b3c1f50941055638486c904e2054600e86328183019c060899e827306ec36a413780d61c1209ac06b0d5104be035870681f7054452540ef8fce08f2072c583117207fa05dc7550f221f1406483d90942259413080bb07d503260f887af110206cc0fd89b281070f8c0418894818709343af40bb869e0d4c0e6408d83da1db2027c57302f20f642a9856d0c22013c15f871d03ce1ab412980fa810709f414740518106014454a405d866e05540654051811a014402e81790d5a04bc05d80830e4102ee38d871f0aa21b941e880bb0e060ad417f81390e4618d401b864b06461a1430940bb81b605e2046c0510106032454a40518106017402881790aa21f0c046871b0e060a94372408d818605e2028c121010601740bc8551011a039439481ed0222014438582a501761bb2028c55306261c8c0778167152a01443ee40e5811a0484041805d0aa604d418987230e36044454a80e503da059c12980510da904d602e871b0ac60484041805d02f204d405dc3d9017504d62a9854f025612843c840c387aa02ee3e28a94811b1c7c2a780c3020a04d442288390cda197430186550d12044404181790aa62a5453b85310a66065c0cd813703da1db40f1824f00aa02ec02c8199080e1c0c046857b0f16240c10d827a826f05e41e782810dd904d602e871a824b06ec3c3823712d1020e041833f02f103ee38d832f0be5020e02e80fb024a0edc127803902f2020c0b581ad0e05049607d805f02f204dc483808304be153445c85991206061c13d41239422160207dc17901f60a44391803900be041402e80c30a9e1c3c356842714de1a6c41c828281f71c8c01c890d00be0174537869b0c6a1c0c01c8168817f246c22440b3802e0bc2038c5510a9e247202ec12502462a542498499092e05e405980710ada079c02e8703129606aa02eca950106130c0bc833f00721ab450682bf0aa60e8c0b4805d0dca18dc31d89c7063a077c4388603049e1c8c48f8a7880e3048c09284930932125c03840b38246124c0928a950106126424b807102f22a5419f80b3038a05e44bc88b9073e26f4018405d952a05e419f81050d5a283415f884700b902ce0bc8a95067e00e43568a0d057e1d7c46a857f03be130c45c824f04b61c8c4d6880b12121c0c372843304e901c654a8179067e04143568a0d057e159c1ea87030dca0d9402e88d50466271c2bf818504da0bea02eca95007205e40b486350c76180c0f681810e1e109419f85530daa020c26180fb00e2017412880b3017d0496091830102f21f1424b85670932)))) (q (q (ReplayFast.packedGroup 6 0xe5c03180a581f6139c391844301aa009c28b858b04fe1c0c13286e480fb012403280d311e60054061868106aa0f6416d80270a2a037200bc04900ca034c00b8289096a25ec1d040178092019406988f308d2005425f8203002e0f64052807d0eae146c16d824d072602b4063859a814b0054024806501a611a400b811f097e036404ac70f0e460ef4273870300e701641b74017823e012403280d308d212fc06c801509ce1a041ce829f07ee029407d801700c61c8c22180d51416162c38182230dc9018e03e85050ada059c2b4401780c600560328049023e005c00a800901a500561ea8681002a032a00bc095023e01940248017003203ac03980b301a71d7c4258aae8167005c00c80eb015723cc0dd89ac80e700bc4798469061e2af200bc095023e0f540248145002e0e6c44a80d3006715743af82891561005e02483d5012a00cc11d8145002e01cc3a1875f0e9e107a039c04907aa0254019823b028a005c08f820500e6107a019c145042208542ae875f15621d3c1468032812b0f540328049095603c4257854d148e2abc10a80950032135c0e480ab01c20e7a055c3d5050e0ed41f380b2812b004c4bd811880cb01940a280950aba1d7c05583d501d203c400c868101970a7c14380ca81e30cec11c40e989721cec18786810031037622180d48157019404a820f04061d7c0dd855d00920d8c06c870f0296051419f89b30e4203ec22180ab077a0e1c06e89ad0142035401383150972130c54a87030d0a03a206ec0950aba01241b18065028a03643af83871366110c107814b01ba0e8407884b9061e0c5400c8457004d03c6024836301ba0e841fb80950aba01940a280d90ebe080c0dd80ab077a0cfc39080fb0e1e130c54a870301d30dec4d4863081bb01241b18065028a036404a855d0ebe080c0dd80ab077a26cc221833f0e4203ec391820f0e1e052c15083930cf60a24143873b00322a5405680dd004e0d641ad85430a7e03a41bd86310c6a192c4e140e9859a2152055c33f01d20a8433d873b015600641ce80a50ad2150413d40e987361a0c19d832d097102ae19f82a10cf61cec00c89710a8215a204ac04906c6019406c814b028a23cc2af8463096e03a410980ab01e20e6c1ce809513220cc4546808305b226cc3ba844306b2035401340f1846a0f54024836300ca03642af80e908b203da055c04901d2084c1b1855f08b2019406c8145015622b400c80f101d603de38780490e8e2a5438186c303620c6a078c06500920514456872101d2084c1fb821b11e600ec54586c30362069a074c06500920d8c2af845911e603643878145001200bc103801912d203ac07888ad066e2a5407d839f077a03a2078c04906c6157c479802f00ca0514004801901d6081c4b484b108b20364387839d0b0e0ef454a80fb01d31c0c361837b069618c206cc14b028a001c43c8a05004e0d3c3f38a87041e23ca032c04906c60194039855d100a1d7a039c8f3150a0862032c04906c6019403980d391e600bc10c407380ca01240dd875f135a0384153406580ca01cc19d832d097901ce024806512f600640398aaf13f6065433d841f074101ce02480190aba23ac20f8065873a0e841ec807280930124105811f0abe11644798a850e1e00240178201049e0cfc12e876901a61c8c54a86c300ca1c0a069c89501d6107a032c1b11221012608f80d901a61c3c127833f04b609740788aaf0092116413487b300ca110c07440f184ba1c8c19f87210f020364069870f11e611a418a8209098212fc27384c3141a0c7a024c25d0e46034c19f878101b2093c3af8aaf042e11640a284b1096e012455580550d860e440d881eb10d503ae1ea832880931c3c1278049151a0064074834906a603c41ca80ea81e30cf41cb80eb9202110a074c721141a1e2c36182e90e0503660dd88f3045a2a2c3b440d38f0222d418b840b140a0fd450981451442085c2ae8a7080a31a2431e83fd11a2154402883de81a32834391855b11a1030623484b10012085a03fc07f0e41000e0018210817b26b41d040b193021f3c44c40a3845a06ec4b4409582260e6c1ce82a300920062049c00703421d7c54282190fce22aa048c0d10105021e0db831908c6267c1d088ff050e021c013408b836205f203fc0350de9011e152871a806b00d4023871e806b024401a83130e3a022c38d807f13261b9203fc09100fe0f5c3e240038006085a048c07f006a1f1401b808b01261b541c283db0fca1c0c38d81b50d5a11e40b4404780fe10e41c280911246022c07d8035006e1c3c04a8047147a028c04986d481470dd42b08703036a0a744184093806a032403f4047812203ec01a807f114e022c01b84030ac20e142b987ed0a0a166406982ef069e024c26184d511da134c023844711fe049401d83af0fd5011e2ae846b08d20404023866281271fb41a785050b3212e425e82f708d6057c06489ea812300d4189803501ee1b5404580370e1e0dd42018561147a003c0da85bc80ff024c0488035012a01fc372871f1326028a03fc07f035a024203fc0950122024c01a80370e1e0dd42b0807f0d5a1c7c2d580a386261c7204ac08b0e35024e01a809101161b0c04a81b1012502561898a3c812700d429780370e1e0dd420185610b8e182434680f70daa08842be84c30162003a047c1690e05) (ReplayFast.packedGroup 6 0x5c0d88013000a001c35786b10d4e1f0c35281c3068200dc39186350041001e0008003003e1c8407d8035002e0034009800503ee07a400387250dee1f0c37383c50016016400880370e4600842e7863500d22414157803d056217f40f481b11362015c045810b0e7d008634d81bf1039004602c870f03220ff413886330c7618f42e9860307c20f7c034841d011602e401483050bad001e00681e9003e1c842b180350362004c00180050222001c03381e114b218fc2fd820c800f00043e18111001a07a4001801f0e4203ec2b180170362004c00283c700b2045407f81e3074a1ba42fe84f50d36064401b872302c62072000c00301f6005c0098005020a001c3918a6f0d3620e438f80df003e1c8400380050006004c39180fb14de1a64344800d11ca0084202801f0e4200140018013000e1c8c07d8a6f0d321a2400682270d3617f42b18017036228f435685c703d20dfc1be80590022078c08580008043007c39080050006001c39180fb001a158c04e401f802e00340098003000a017c01c81df0afe0414391890d049e1c7c2c9869b0bfa20e420e80de802f008400681c7000600144ab801f01e6001c391813f002d007e0fa89c705962352006c00d00be1c8401a801300060014079801f0d8e1b1435e86a108b61f0c0ab85590255007e0018013000a03243c8848909360422006c005020a000c0038723001a00e4071870f0d7e25dc024869a801b001c00286c3001a008c09f870e801b07c400f856f0026000c39080fb000a001c244875d020a1c8c537869b10720f9400f869d10e218d40068025001e008c26f85310e1e02641e388bf1209009600984a0803f1c8401a80070006004c00286f50e060f6414540078006004c002825d058d000e00380030013017c03f40078006227400980908007001408280250026000c1ea83d702f2019c08e80090e4229dc00f80350df605ec3ad4003804a004c00280070072038c11989c70afe235407288ad116622e40c28165005e075c0018820800f1c8401a86f5004e008c3878007000a00bc01982ab028210d415b822f027a1e041084033800e00bc009808302da08ac21a8780805f004c0dd875f10160ee416182870059009e0098881030a1104013875f101609241dc402793662204483818d04ba032410c821101c203ac509402580420f544ab4023800a0414390800f00461c8a010c6f5006a1c841ae80e300ce004c0028a3d0b0a086c361870f06ea05e40294013802600842618005001e160c3904013800a008400787210986048c0094021804a1c3c0108013000e1e1411284930f761f0c013854b066a0d1c02d4027802617e400384930f7606940d4826b04de26340138a0503de0b72012c02f0042017c54a8721004a15d4346863507ba124c00982e3011d00961ee802100be1a1439040218f76004c00281050042009401c870f08221c0c0838032809318d4138403390021b9440d871e804b004c208802f152a1c8400281050f762004012803700de1c3a012c7bb00421c8407d800509be00bc54a8723013a0fdc01280d10e1d009601787bb002600140038225004a0e840a180e101dd009603d844f013211940128170804300cc3878935005e1eec00982250206001401c84df000e0f5400a80e111de00841dc84a905a2281403d839a80670fa4002802f0f7600cc390893501a100ce009841100260f543dd857f03560b4c3c0402f802606ec11681f10606157a011c42700a2246200cc633011d005e002872101f604142c586990d121c3c00b87070d7e1c2416b856310d1005e1de8072802b0f5414940138dea00d4390805f0013019c002823301c90016004800500fd002646a80090ec6135c00a855f09ae058404f876300be006425782150326033c017801700460d5c1aa8012802f12bc256875f000a019c29580bf002d00be00280670032135c0b0809f0ec612bc10a80cf0e46093c27380e3121a08c200cc4d702c200141ae80090ec600543af857f04121e0418a84c0802f0b441728285049900562ae80c08027202c1dd400980121d8c26b83ab013e0582004c00500ce05340988580800b005403284e70092047c00b80050ebe2abc004802f150a020425987570422004c1fb821b0e46243400c8033082a1c8454a814680671d8420f40198616028a009c11f000a005c017839d002a2a1403280810eae0252002c017009223cc234820f000a12fc144801312f602da009c01711e6083c2348005097e0a24187811f00fa06ec05e8235083d001600b88f3041e06ec00a806509ce0124261800512f60cec26b8a950e420fdc07d841f13be03e2002c8f30376005c00283a1013626b2002c4c30542004c26b88f303762a5400b811f002a0194273804901f600140038259154d0016390870f000a0334468859b0d0e018c391401380ca005c0098079141608d4272401780ca012406988f30376005c2578215057a006415082a880330e8405389ac802f012403280d311e6047c00b809300320e7c1d08235014100661508033003102861ec83bd00fa005407d8469070e23cc03284e700920fdc1c9841f061e2a6c061835505b6145439180a501ae1f2c2c54093809201940698017015501f606c874e80c71e6c2c54017809201940698469023e005400b80a70152028410a8093070e052c25a807d053e)) (q (ReplayFast.packedGroup 6 0x400682df002600dc391800f0daa23e434e869f10e2193c22883f7000a00e4390800b006e008416f8723000604fc020814e800b002400380010006118c2af81bd000a25fa001c0030e350036001871b000e00241ea81f10f6a1e74006400f8012001c06d80fa8007002c01082df08de000c09084a10f22001a001c009000e07c4001800f002200dc387837b007d0046010800f00161acc1b282df0b92000c2aa846f0e460044278858b07f61a6c34e869f107216b4438864f08e6005c29b81590e4205d410f400f800615542378021001e1c8c0088019002e1c0c39080150e1e0ff4192800b0e3d005600381f100121ed4244800b0e4611bc01082df000204fc00a80830db22a2c02e8a0504861a6a00cc00f0e46002c01082ff0e3d003e003800903e200dc387837b0f661c0a001c46f0012008416f800f0005005e0058007001207c401082df00021b5419f8791018a1ecc24481970e12094c1b281fc8023108c003800903e2000407d87b500960e42007c0010daa00443918253001d004601b870f002e1c841fe83a301f6002c0088020802f001c00580250011003e2e880208017001c004802100021b5406d88a7001600dc3918253002e003c00c85d10d51006600b800f0042001c00480db054a1c0a00bc00b006e0024391800703e217e445380db00021b54357870503da045a007c00b006e0024010872300021b5412980070f8a0ef445380db001e1aa415a80590765003e2ac800b006e002439180010daa094c00380db01f603b4046400b800e07c42fc871b0012001c06d870300161c8c38780070f8a0ef401089a30c6a1a6c004800701b61c8c07d80010335002e387800703e217e401088a7025a0dec02386ac8013008416f80070dea00d439087c507b6017c004831303c9002601082df000e1bd401a87210f8a0f6c01c870f00be1c8c131871f07220a640114007800e002c00487bb02f2007a004c00b00fe001c01b80090016261c0588423001e039437a821b02a61b0a007c0070162261c3dd84630a2a259450c80750f4203f2004c0090017001c3dd80010daa002c02f8a95001e1c3c01b801a801f1b0c1ee800b00be1c8400780010daa007400c400b8e3e105c356800f00021b54361800b0e3a0cfc390801d14d618cc01b808e8017008416f880100021b542518105001628340ec84c506720bd2005c00f0e06008439080390e1e0d94047800b0c6e18d40c088710c3e192c087815900ee025a007c00700420b7c00086d507aa1f1c0078721067e0a440828801130e1c8c129858d0d360afc356861d06ca009a007c02105be001c1ea87c70002283400b80370e1e0c4c3dd856d002a003c08288010d72079c01d802100020ce44a24017800e283400086d5002e006a013c3d107aa00840058294802f12641714007800e009c0798039006e005a013c027000e00ac01082df0309009e00380370e4600841af8702800f009c37a870f00420b7c0008007002600a402f833f020a28f435c871f0e36000c245806b00e20132014c02105be000c003870f0e420ff407d802105be000436a837b0cca18cc31a8689003a192c0ce894102ae055407986a0800f0f5401082df000e0b8a013c0350e42017c38f8027005200b4189838512ae106c010402d80420f2c38783f9070a05e41ba8001147a1ae42ed85b1071a010c3614029804e1c3c1fc80350e42017c1c2817906ea008416f8001094215a435c83db0e360c4c0e88a3d0111009e38783f90e46109c011c035004201b415f40218dca008c0108027093e126c014837700fd00a60108023005e009c24f807f0d8605e42c482bb005a000436a81b508461d54014402f8042008c013849b0626125c51e83d70f8a127c00086d5036a00dc387817900fe039410d86f506ea014c09d40278f621e4400086d5036a16240bc82bb004e00bc39084230ad61d540fa8028805f162415d8791004e1c84218802d8dea1cdc381402980be108c0d18135025e02c42d58136804f0a6c00086d5006a03ec37886bd02a218c2011c021004600840bc80010daa1eec21d801a8047008c391802b0e1e01fc37a80270e0628f40e9824703321b0a013c02b121a078439180010daa05e4099402387ae05e400086d512ae1f1400d402180421b94011870307b21f143e1893507b2009c361872300021b543ef819e804f1c8c00086d5067e0a44027801a80471c0c1ec87df0d5a0f643e187c500021ae4208856d03ce0c4c38d8a3d020a15a424488450222197430181e300aa0f4c16182eb0d020e7c4de8031104100861d180010daa008437283d9004e00e419f856d0822079c014824f04a6008a014c70f00021b540da82e6804f0f6400086d50e42009c01b870f0f8a0ff433f868d0c6a05a2013c0010daa1c8c02c8417008900860fa8020804b0cfc0f94023876e1c8a010c1870dc9007e0008a66802f00045354013878e0f44370401188421c7a006c2f900c1001618c80f5010d000e00180050e05001e041805d005900160c283d50ad2127435640038e060f5409080910a4d00060028013000600340d88017003e1c8401a80fb000214bc00386f10e0a1c1c35487c3022202140f486e107a2002c0d78723110226cc273825914b602bc32d865d0c4216cc30182b30252049c0bb80e6800f0004001801f0e4203ec0068563006a) (q (ReplayFast.packedGroup 2 0xcfc00780010daa094c2c7869f0c9e1c84002870f00420ff43c6400d80160024008833f001e000436a82530b1e1a7c3278721000a1c3c006802105be1c24009834c8023000c0038189001a008416f801300160414002870f001e2004008872114ee0ff40b94011800e00240b580b4800b002c38f802106ca) (ReplayFast.packedGroup 0 0x70012002c001801100021c8c3dd80ba8003003400580090022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1835610 : (runProg 6 (evenMask 217) (s1835610,get4 s1835610 0) p1835610).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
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
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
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
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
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
  have u32 := (R u96 Z1587 96)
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
  have u48 := (R (R (R Z4140 u50 50) u112 112) u114 114)
  have u124 := (R (R (R Z4150 u50 50) u60 60) u114 114)
  have good : Claims4 f s1835610 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z1457,Z2335,Z3578⟩,⟨Z618,(R u1 Z1644 1),(R Z2642 u123 123),Z3861⟩,⟨(R (R Z894 u66 66) u114 114),Z1852,Z2829,Z4123⟩,⟨(R u71 Z1139 71),(R u57 Z2081 57),(R (R (R Z3205 u122 122) u125 125) u128 128),(R u71 Z1139 71)⟩⟩,⟨⟨(R u71 Z311 71),Z1488,(R Z2381 u112 112),Z3658⟩,⟨(R u70 Z670 70),Z1724,(R Z2696 u114 114),Z4032⟩,⟨Z951,(R u6 Z1915 6),Z2850,(R (R Z4151 u50 50) u114 114)⟩,⟨(R u96 Z1191 96),(R (R Z2168 u105 105) u122 122),Z3317,(R u96 Z1191 96)⟩⟩,⟨⟨(R u12 Z433 12),(R u96 Z1519 96),Z2427,Z3737⟩,⟨(R u71 Z714 71),Z1773,(R Z2752 u125 125),Z4054⟩,⟨Z1035,(R u7 Z1971 7),Z2898,Z1035⟩,⟨(R u121 Z1260 121),Z2225,Z3382,(R u121 Z1260 121)⟩⟩,⟨⟨(R (R (R Z521 u67 67) u76 76) u91 91),(R u96 Z1570 96),(R u57 Z2505 57),Z3811⟩,⟨(R u1 Z798 1),Z1800,(R Z2801 u114 114),Z4103⟩,⟨(R u70 Z1089 70),(R u48 Z2022 48),(R u57 Z2952 57),(R u70 Z1089 70)⟩,⟨(R (R u27 Z1345 27) u59 59),(R Z2299 u61 61),Z3512,(R (R u27 Z1345 27) u59 59)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z1465,Z2346,Z3593⟩,⟨(R Z627 u69 69),(R u65 Z1673 65),Z2647,Z3874⟩,⟨Z898,(R Z1875 u5 5),Z2836,Z4128⟩,⟨(R u71 Z1148 71),Z2138,Z3211,(R u71 Z1148 71)⟩⟩,⟨⟨(R u1 Z373 1),Z1500,(R u48 Z2386 48),Z3708⟩,⟨(R u70 Z677 70),(R (R Z1744 u66 66) u114 114),(R Z2721 u61 61),Z4038⟩,⟨Z976,(R u70 Z1935 70),Z2856,Z4156⟩,⟨(R u96 Z1204 96),(R Z2193 u59 59),Z3321,(R u96 Z1204 96)⟩⟩,⟨⟨Z454,Z1525,(R Z2432 u112 112),Z3759⟩,⟨(R u71 Z723 71),Z1778,Z2762,Z4059⟩,⟨Z1043,(R u71 Z1993 71),(R Z2909 u128 128),Z1043⟩,⟨Z1291,(R u12 Z2232 12),Z3388,Z1291⟩⟩,⟨⟨(R u12 Z551 12),(R u96 Z1614 96),(R u121 Z2531 121),Z3826⟩,⟨(R u65 Z830 65),Z1825,Z2807,Z4108⟩,⟨(R u70 Z1097 70),Z2043,(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128),(R u70 Z1097 70)⟩,⟨(R u27 Z1377 27),Z2311,Z3524,(R u27 Z1377 27)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R Z1476 u125 125),Z2363,Z3632⟩,⟨(R u6 Z641 6),(R u65 Z1685 65),Z2666,Z3878⟩,⟨(R u27 Z907 27),Z1886,Z2840,Z4134⟩,⟨(R u71 Z1155 71),Z2143,(R (R Z3236 u59 59) u64 64),(R u71 Z1155 71)⟩⟩,⟨⟨(R u65 Z402 65),(R u96 Z1510 96),Z2394,Z3716⟩,⟨(R u7 Z688 7),Z1751,Z2733,Z4043⟩,⟨Z999,(R u70 Z1944 70),(R Z2880 u64 64),Z4161⟩,⟨(R u57 (R u27 Z1220 27) 57),Z2203,Z3337,(R u57 (R u27 Z1220 27) 57)⟩⟩,⟨⟨(R (R Z469 u66 66) u76 76),(R u27 Z1546 27),(R (R u48 Z2456 48) u64 64),Z3763⟩,⟨(R u71 Z730 71),Z1786,Z2781,Z4079⟩,⟨(R Z1053 u69 69),(R u71 Z2000 71),(R u57 Z2917 57),(R Z1053 u69 69)⟩,⟨(R Z1317 u122 122),(R u48 (R u12 Z2241 12) 48),Z3437,(R Z1317 u122 122)⟩⟩,⟨⟨Z596,(R u96 Z1625 96),(R Z2615 u59 59),Z3830⟩,⟨(R u65 Z837 65),Z1832,Z2811,Z4113⟩,⟨(R u70 Z1103 70),(R (R Z2062 u72 72) u112 112),(R (R u124 (R Z3103 u123 123) 124) u128 128),(R u70 Z1103 70)⟩,⟨(R u124 (R u96 Z1414 96) 124),(R Z2326 u125 125),Z3566,(R u124 (R u96 Z1414 96) 124)⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R Z1480 u125 125),(R Z2376 u112 112),Z3652⟩,⟨(R u70 Z661 70),Z1704,(R u124 Z2682 124),Z3882⟩,⟨Z937,Z1895,Z2845,Z4139⟩,⟨Z1170,Z2161,(R (R (R Z3259 u123 123) u125 125) u128 128),Z1170⟩⟩,⟨⟨(R Z417 u105 105),Z1514,Z2421,Z3722⟩,⟨(R u7 Z700 7),Z1763,(R Z2747 u125 125),Z4049⟩,⟨Z1004,(R u70 Z1950 70),Z2886,Z1004⟩,⟨(R u57 (R u27 Z1232 27) 57),(R (R Z2220 u105 105) u123 123),Z3373,(R u57 (R u27 Z1232 27) 57)⟩⟩,⟨⟨(R u27 (R u12 Z484 12) 27),(R u96 Z1562 96),Z2488,Z3789⟩,⟨(R u48 (R u12 Z746 12) 48),(R Z1796 u67 67),Z2788,Z4086⟩,⟨(R u6 Z1073 6),Z2005,(R u57 Z2928 57),(R u6 Z1073 6)⟩,⟨(R Z1321 u122 122),(R u124 Z2263 124),Z3446,(R Z1321 u122 122)⟩⟩,⟨⟨Z609,(R (R u96 Z1636 96) u128 128),Z2621,Z3839⟩,⟨(R (R Z868 u2 2) u50 50),Z1847,Z2819,Z4118⟩,⟨(R u7 Z1120 7),(R u57 Z2074 57),(R (R Z3181 u61 61) u64 64),(R u7 Z1120 7)⟩,⟨Z1431,(R u48 Z2330 48),Z3572,Z1431⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1459,(R u48 Z2341 48),Z3579⟩,⟨Z619,(R u1 Z1647 1),(R Z2644 u123 123),Z3866⟩,⟨(R (R Z895 u66 66) u114 114),Z1860,Z2833,(R (R Z4125 u50 50) u114 114)⟩,⟨(R u71 Z1142 71),(R u57 Z2083 57),(R (R (R Z3206 u122 122) u125 125) u128 128),(R u71 Z1142 71)⟩⟩,⟨⟨(R u71 Z312 71),Z1490,Z2382,Z3663⟩,⟨(R u70 Z673 70),Z1730,Z2700,Z4034⟩,⟨Z952,(R u6 Z1918 6),Z2853,(R (R Z4152 u50 50) u114 114)⟩,⟨(R u96 Z1194 96),Z2170,Z3318,(R u96 Z1194 96)⟩⟩,⟨⟨(R u12 Z437 12),(R u96 Z1520 96),(R Z2429 u112 112),Z3739⟩,⟨(R u71 Z717 71),Z1774,Z2753,(R (R Z4056 u50 50) u114 114)⟩,⟨Z1037,(R u7 Z1974 7),Z2901,Z1037⟩,⟨(R u121 Z1261 121),(R u12 Z2227 12),Z3384,(R u121 Z1261 121)⟩⟩,⟨⟨(R (R (R Z524 u67 67) u76 76) u91 91),Z1575,(R u121 Z2525 121),Z3816⟩,⟨(R u65 Z824 65),Z1801,(R Z2802 u114 114),Z4104⟩,⟨(R u70 Z1091 70),(R u48 Z2025 48),(R u57 Z2953 57),(R u70 Z1091 70)⟩,⟨(R (R u27 Z1346 27) u59 59),(R Z2302 u61 61),Z3515,(R (R u27 Z1346 27) u59 59)⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z1466,Z2360,Z3596⟩,⟨(R Z628 u69 69),(R u65 Z1676 65),Z2653,Z3875⟩,⟨(R u27 Z900 27),Z1880,Z2837,Z4130⟩,⟨(R u71 Z1150 71),Z2139,(R (R (R Z3232 u59 59) u61 61) u64 64),(R u71 Z1150 71)⟩⟩,⟨⟨(R u1 Z379 1),(R Z1502 u32 32),(R u48 Z2388 48),Z3710⟩,⟨(R u70 Z679 70),(R (R Z1745 u66 66) u114 114),Z2727,Z4039⟩,⟨Z981,(R u70 Z1938 70),Z2857,Z4157⟩,⟨(R u96 Z1207 96),(R Z2194 u59 59),Z3331,(R u96 Z1207 96)⟩⟩,⟨⟨Z457,Z1526,(R Z2433 u112 112),Z3760⟩,⟨(R u71 Z726 71),Z1780,Z2767,Z4061⟩,⟨Z1045,(R u71 Z1994 71),(R Z2910 u128 128),Z1045⟩,⟨Z1292,(R u48 Z2234 48),Z3432,Z1292⟩⟩,⟨⟨(R u12 Z552 12),(R u96 Z1618 96),(R u121 Z2532 121),Z3827⟩,⟨(R u65 Z832 65),Z1828,Z2808,Z4109⟩,⟨(R u70 Z1099 70),Z2049,(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128),(R u70 Z1099 70)⟩,⟨(R u27 (R u12 Z1378 12) 27),Z2317,Z3545,(R u27 (R u12 Z1378 12) 27)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z1477 u125 125),Z2365,Z3642⟩,⟨(R u6 Z642 6),(R Z1687 u105 105),(R u124 Z2678 124),Z3879⟩,⟨(R u27 Z913 27),Z1889,Z2841,Z4135⟩,⟨(R u71 Z1156 71),Z2154,(R (R Z3237 u59 59) u61 61),(R u71 Z1156 71)⟩⟩,⟨⟨(R u65 Z405 65),(R u96 Z1511 96),Z2399,Z3718⟩,⟨(R u7 Z691 7),Z1752,Z2739,Z4044⟩,⟨Z1001,(R u70 Z1946 70),(R Z2881 u64 64),Z4163⟩,⟨(R u57 Z1223 57),Z2205,Z3339,(R u57 Z1223 57)⟩⟩,⟨⟨(R (R Z473 u66 66) u76 76),(R u27 Z1547 27),(R (R u48 Z2458 48) u64 64),Z3784⟩,⟨(R u71 Z732 71),Z1789,Z2782,Z4080⟩,⟨(R u6 Z1063 6),(R u71 Z2002 71),(R u57 Z2918 57),(R u6 Z1063 6)⟩,⟨(R Z1318 u122 122),Z2251,Z3439,(R Z1318 u122 122)⟩⟩,⟨⟨Z599,(R u96 Z1630 96),(R Z2616 u59 59),Z3833⟩,⟨Z840,Z1833,Z2814,Z4114⟩,⟨Z1105,(R u57 Z2067 57),Z3158,Z1105⟩,⟨(R u124 Z1416 124),(R (R Z2327 u105 105) u125 125),Z3568,(R u124 Z1416 124)⟩⟩⟩,⟨⟨⟨(R u7 Z295 7),Z1481,(R Z2377 u112 112),Z3653⟩,⟨(R u70 Z664 70),(R (R Z1716 u2 2) u50 50),(R u124 Z2690 124),Z3883⟩,⟨(R (R Z945 u67 67) u91 91),(R Z1900 u69 69),Z2846,(R (R Z4147 u50 50) u114 114)⟩,⟨Z1176,(R (R Z2164 u105 105) u122 122),(R (R (R Z3260 u123 123) u125 125) u128 128),Z1176⟩⟩,⟨⟨Z421,Z1516,Z2422,Z3724⟩,⟨(R u7 Z703 7),(R Z1768 u3 3),(R Z2748 u125 125),Z4051⟩,⟨(R Z1027 u5 5),(R u70 Z1951 70),Z2889,(R Z1027 u5 5)⟩,⟨(R u121 Z1249 121),(R (R Z2222 u105 105) u123 123),Z3375,(R u121 Z1249 121)⟩⟩,⟨⟨(R u27 Z490 27),(R u96 Z1563 96),(R u57 Z2499 57),Z3791⟩,⟨(R u48 (R u12 Z752 12) 48),(R Z1797 u67 67),Z2793,Z4088⟩,⟨(R u6 Z1076 6),Z2011,(R (R (R u57 Z2929 57) u59 59) u61 61),(R u6 Z1076 6)⟩,⟨(R u27 Z1330 27),(R (R Z2271 u76 76) u112 112),Z3463,(R u27 Z1330 27)⟩⟩,⟨⟨Z610,(R (R u96 Z1637 96) u128 128),Z2623,Z3840⟩,⟨Z873,Z1848,Z2820,Z4119⟩,⟨(R u7 Z1126 7),(R u57 Z2076 57),(R (R Z3182 u61 61) u64 64),(R u7 Z1126 7)⟩,⟨(R Z1450 u61 61),(R u48 Z2331 48),Z3574,(R Z1450 u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z1460,(R u48 Z2343 48),Z3589⟩,⟨Z622,(R u1 Z1656 1),(R Z2645 u123 123),Z3868⟩,⟨(R (R Z896 u66 66) u114 114),Z1866,Z2834,Z4126⟩,⟨(R u71 Z1144 71),Z2117,(R (R (R Z3207 u122 122) u125 125) u128 128),(R u71 Z1144 71)⟩⟩,⟨⟨(R u71 Z313 71),Z1491,(R u48 Z2383 48),Z3690⟩,⟨(R u70 Z674 70),(R (R Z1742 u66 66) u114 114),Z2712,Z4036⟩,⟨Z955,(R u6 Z1924 6),Z2854,Z4153⟩,⟨(R u96 Z1198 96),Z2185,Z3319,(R u96 Z1198 96)⟩⟩,⟨⟨Z440,(R u96 Z1522 96),(R Z2430 u112 112),Z3756⟩,⟨(R u71 Z720 71),Z1775,Z2755,Z4057⟩,⟨Z1039,(R u71 Z1988 71),(R Z2906 u128 128),Z1039⟩,⟨(R Z1263 u91 91),(R u48 Z2228 48),Z3385,(R Z1263 u91 91)⟩⟩,⟨⟨(R (R (R Z525 u67 67) u76 76) u91 91),Z1576,(R u121 Z2528 121),Z3823⟩,⟨(R u65 Z826 65),Z1820,(R Z2805 u114 114),(R (R Z4106 u50 50) u114 114)⟩,⟨(R u70 Z1093 70),(R u48 Z2028 48),(R u57 Z2956 57),(R u70 Z1093 70)⟩,⟨(R (R u27 Z1348 27) u59 59),Z2304,Z3517,(R (R u27 Z1348 27) u59 59)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76),Z1468,Z2361,Z3602⟩,⟨Z633,(R u65 Z1679 65),Z2654,Z3876⟩,⟨Z902,Z1883,Z2838,Z4131⟩,⟨(R u71 Z1152 71),Z2140,(R (R (R Z3233 u59 59) u61 61) u64 64),(R u71 Z1152 71)⟩⟩,⟨⟨(R u65 Z396 65),(R u96 Z1508 96),(R u48 Z2390 48),Z3713⟩,⟨Z682,Z1746,Z2729,(R (R Z4041 u50 50) u114 114)⟩,⟨Z990,(R u70 Z1940 70),Z2858,Z4158⟩,⟨(R Z1212 u72 72),(R Z2195 u59 59),Z3333,(R Z1212 u72 72)⟩⟩,⟨⟨Z466,Z1532,(R u48 Z2436 48),Z3761⟩,⟨(R u71 Z727 71),Z1783,Z2768,Z4062⟩,⟨Z1048,(R u71 Z1997 71),(R Z2911 u128 128),Z1048⟩,⟨Z1293,(R u48 (R u12 Z2236 12) 48),Z3433,Z1293⟩⟩,⟨⟨Z580,(R u96 Z1621 96),(R Z2537 u114 114),Z3828⟩,⟨(R u65 Z834 65),Z1829,Z2809,Z4111⟩,⟨(R u70 Z1100 70),(R (R Z2059 u72 72) u112 112),(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128),(R u70 Z1100 70)⟩,⟨(R u27 (R u12 Z1383 12) 27),(R (R Z2323 u105 105) u125 125),Z3563,(R u27 (R u12 Z1383 12) 27)⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z1478 u125 125),Z2372,Z3644⟩,⟨(R u6 Z647 6),Z1693,Z2679,Z3880⟩,⟨(R u27 Z916 27),Z1890,Z2843,Z4136⟩,⟨Z1158,Z2156,Z3257,Z1158⟩⟩,⟨⟨(R u65 Z408 65),Z1512,Z2419,Z3719⟩,⟨(R u7 Z694 7),Z1754,Z2742,Z4046⟩,⟨Z1002,(R u70 Z1947 70),Z2882,Z4164⟩,⟨(R u57 (R u27 Z1229 27) 57),(R (R Z2217 u105 105) u123 123),Z3341,(R u57 (R u27 Z1229 27) 57)⟩⟩,⟨⟨Z474,Z1550,(R (R u48 Z2460 48) u64 64),Z3786⟩,⟨Z735,(R Z1794 u67 67),Z2783,(R (R Z4083 u50 50) u114 114)⟩,⟨(R u6 Z1067 6),(R u71 Z2003 71),(R u57 Z2926 57),(R u6 Z1067 6)⟩,⟨(R Z1319 u122 122),(R u124 Z2252 124),Z3441,(R Z1319 u122 122)⟩⟩,⟨⟨(R Z601 u5 5),(R u96 Z1634 96),(R Z2618 u59 59),Z3835⟩,⟨Z847,Z1837,Z2815,(R (R Z4116 u50 50) u114 114)⟩,⟨(R u7 Z1116 7),(R u57 Z2070 57),(R (R Z3179 u61 61) u64 64),(R u7 Z1116 7)⟩,⟨(R u124 (R u96 Z1419 96) 124),(R (R Z2328 u105 105) u125 125),Z3569,(R u124 (R u96 Z1419 96) 124)⟩⟩⟩,⟨⟨⟨(R u7 Z296 7),Z1486,(R Z2378 u112 112),Z3654⟩,⟨(R u70 Z667 70),Z1720,(R u124 Z2691 124),Z3884⟩,⟨(R (R Z948 u67 67) u91 91),(R Z1901 u69 69),Z2847,(R (R Z4148 u50 50) u114 114)⟩,⟨(R (R Z1187 u8 8) u32 32),(R (R Z2166 u105 105) u122 122),(R (R Z3262 u123 123) u128 128),(R (R Z1187 u8 8) u32 32)⟩⟩,⟨⟨(R u12 Z424 12),Z1517,Z2424,Z3733⟩,⟨(R u7 Z704 7),(R Z1769 u3 3),(R Z2750 u125 125),Z4052⟩,⟨Z1032,Z1952,Z2892,Z1032⟩,⟨(R u121 Z1251 121),Z2223,Z3376,(R u121 Z1251 121)⟩⟩,⟨⟨(R u27 Z493 27),(R u96 Z1564 96),(R u57 Z2502 57),Z3792⟩,⟨(R u96 Z768 96),(R Z1798 u67 67),Z2794,Z4089⟩,⟨(R u6 Z1077 6),(R u48 Z2016 48),(R u121 Z2943 121),(R u6 Z1077 6)⟩,⟨(R u27 Z1334 27),Z2276,Z3491,(R u27 Z1334 27)⟩⟩,⟨⟨Z612,(R (R u96 Z1638 96) u128 128),Z2626,Z3841⟩,⟨Z876,Z1849,Z2821,Z4121⟩,⟨(R u7 Z1127 7),(R u57 Z2078 57),(R Z3183 u61 61),(R u7 Z1127 7)⟩,⟨(R Z1451 u61 61),(R u48 Z2332 48),Z3575,(R Z1451 u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z1462,(R u48 Z2345 48),Z3591⟩,⟨Z625,(R u65 Z1670 65),(R Z2646 u123 123),Z3873⟩,⟨(R (R Z897 u66 66) u114 114),Z1869,Z2835,Z4127⟩,⟨(R u71 Z1146 71),Z2121,(R (R Z3209 u122 122) u125 125),(R u71 Z1146 71)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1499,(R u48 Z2385 48),Z3707⟩,⟨(R u70 Z676 70),(R (R Z1743 u66 66) u114 114),Z2713,Z4037⟩,⟨Z975,(R u6 Z1925 6),Z2855,Z4154⟩,⟨(R u96 Z1200 96),(R Z2191 u59 59),Z3320,(R u96 Z1200 96)⟩⟩,⟨⟨Z453,(R u96 Z1523 96),(R Z2431 u112 112),Z3758⟩,⟨(R u71 Z721 71),Z1777,Z2761,Z4058⟩,⟨Z1041,(R u71 Z1991 71),(R Z2907 u128 128),Z1041⟩,⟨Z1269,(R u48 (R u12 Z2230 12) 48),Z3386,Z1269⟩⟩,⟨⟨(R u12 Z528 12),(R Z1586 u91 91),(R u121 Z2529 121),Z3824⟩,⟨(R u65 Z828 65),Z1824,Z2806,Z4107⟩,⟨(R u70 Z1095 70),(R Z2034 u8 8),(R u124 Z3098 124),(R u70 Z1095 70)⟩,⟨Z1375,Z2306,Z3522,Z1375⟩⟩⟩,⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76),Z1471,Z2362,Z3620⟩,⟨(R u6 Z638 6),(R u65 Z1682 65),Z2657,Z3877⟩,⟨(R u27 Z903 27),Z1884,Z2839,(R (R Z4133 u50 50) u114 114)⟩,⟨(R u71 Z1153 71),Z2142,(R (R (R Z3234 u59 59) u61 61) u64 64),(R u71 Z1153 71)⟩⟩,⟨⟨(R u65 Z399 65),(R u96 Z1509 96),(R u48 Z2392 48),Z3715⟩,⟨Z686,Z1748,Z2730,Z4042⟩,⟨Z998,(R u70 Z1941 70),Z2859,Z4160⟩,⟨Z1216,Z2201,Z3335,Z1216⟩⟩,⟨⟨(R (R Z468 u66 66) u76 76),Z1534,(R u48 Z2437 48),Z3762⟩,⟨(R u71 Z729 71),Z1784,(R Z2776 u50 50),Z4078⟩,⟨(R Z1051 u69 69),(R u71 Z1999 71),(R u57 Z2916 57),(R Z1051 u69 69)⟩,⟨Z1294,(R u12 Z2238 12),Z3434,Z1294⟩⟩,⟨⟨Z590,(R u96 Z1624 96),Z2594,Z3829⟩,⟨(R u65 Z835 65),Z1830,Z2810,Z4112⟩,⟨(R u70 Z1102 70),(R (R Z2061 u72 72) u112 112),(R u124 (R (R Z3102 u122 122) u123 123) 124),(R u70 Z1102 70)⟩,⟨(R u12 Z1389 12),(R (R Z2325 u105 105) u125 125),Z3564,(R u12 Z1389 12)⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z1479 u125 125),Z2374,Z3645⟩,⟨(R u6 Z648 6),Z1695,(R u124 Z2681 124),Z3881⟩,⟨Z931,Z1892,Z2844,Z4138⟩,⟨Z1163,Z2158,(R (R (R Z3258 u123 123) u125 125) u128 128),Z1163⟩⟩,⟨⟨(R u65 Z411 65),Z1513,Z2420,Z3721⟩,⟨(R u7 Z697 7),Z1760,Z2745,Z4047⟩,⟨Z1003,(R u70 Z1949 70),(R Z2884 u64 64),Z4167⟩,⟨(R u57 (R u27 Z1231 27) 57),(R (R Z2219 u105 105) u123 123),Z3372,(R u57 (R u27 Z1231 27) 57)⟩⟩,⟨⟨(R u27 (R u12 Z480 12) 27),(R u27 Z1553 27),(R (R u48 Z2461 48) u64 64),Z3787⟩,⟨Z739,(R Z1795 u67 67),Z2787,Z4084⟩,⟨(R u6 Z1069 6),(R u71 Z2004 71),(R u57 Z2927 57),(R u6 Z1069 6)⟩,⟨(R Z1320 u122 122),(R u124 Z2257 124),Z3443,(R Z1320 u122 122)⟩⟩,⟨⟨(R Z602 u5 5),(R (R u96 Z1635 96) u128 128),(R Z2619 u59 59),Z3837⟩,⟨Z856,Z1839,Z2817,Z4117⟩,⟨(R u7 Z1118 7),(R u57 Z2072 57),(R (R Z3180 u61 61) u64 64),(R u7 Z1118 7)⟩,⟨Z1428,Z2329,Z3570,Z1428⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z1487,(R Z2379 u112 112),Z3656⟩,⟨(R u70 Z668 70),Z1721,(R u124 Z2693 124),Z3885⟩,⟨(R (R Z950 u67 67) u91 91),(R Z1903 u69 69),Z2849,(R (R Z4149 u50 50) u114 114)⟩,⟨Z1190,(R (R Z2167 u105 105) u122 122),(R (R Z3263 u123 123) u125 125),Z1190⟩⟩,⟨⟨Z431,(R u96 Z1518 96),Z2425,Z3735⟩,⟨Z709,(R Z1772 u3 3),(R Z2751 u125 125),Z4053⟩,⟨Z1034,(R u7 Z1965 7),Z2897,Z1034⟩,⟨(R u121 Z1252 121),(R u48 Z2224 48),Z3378,(R u121 Z1252 121)⟩⟩,⟨⟨Z513,(R u96 Z1569 96),(R u57 Z2503 57),Z3806⟩,⟨(R (R (R Z787 u72 72) u76 76) u112 112),Z1799,(R Z2800 u114 114),Z4102⟩,⟨(R u70 Z1086 70),(R u48 Z2019 48),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),(R u70 Z1086 70)⟩,⟨(R (R u27 Z1344 27) u59 59),(R Z2297 u61 61),Z3508,(R (R u27 Z1344 27) u59 59)⟩⟩,⟨⟨Z616,(R (R u96 Z1639 96) u128 128),(R Z2641 u123 123),Z3854⟩,⟨Z882,Z1850,Z2823,Z4122⟩,⟨(R u7 Z1130 7),(R u57 Z2080 57),Z3204,(R u7 Z1130 7)⟩,⟨Z1455,(R u48 Z2333 48),Z3577,Z1455⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1835610 ok1835610)
