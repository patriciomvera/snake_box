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
private def s1835613 : Store4 := (node (node (node (node (node (lf 548883) (lf 106115288703145) (lf 729173) (lf 3178765)) (node (lf 120409073868947) (lf 8523358271) (lf 140202699612367) (lf 3260747)) (node (lf 56627600613411) (lf 127007486189767) (lf 62129722712109) (lf 3539325)) (node (lf 7449485359) (lf 5302214727) (lf 132507192107217) (lf 1736788))) (node (node (lf 13691617436) (lf 103366643761306) (lf 122610379350219) (lf 3162395)) (node (lf 12684894365) (lf 1144019871287591070) (lf 7181459523) (lf 3391835)) (node (lf 26940786663433) (lf 119311039013063) (lf 1080994218401956012) (lf 126455112319016)) (node (lf 35737416622121) (lf 5436465225) (lf 8389566517) (lf 131956025983066))) (node (node (lf 3556941843) (lf 68723839311901) (lf 6241820749) (lf 3359031)) (node (lf 14966595743) (lf 869299194305052832) (lf 1908841) (lf 3506535)) (node (lf 10994736874783114616866) (lf 12175328513094859710530) (lf 69826438291535) (lf 139650057355316)) (node (lf 434227) (lf 1794263) (lf 139104127525053) (lf 139654083887216))) (node (node (lf 14362534034) (lf 139101174472885) (lf 1826911) (lf 3473729)) (node (lf 3422871587) (lf 1459208065542299714) (lf 59930565173323) (lf 3359091)) (node (lf 7315234853) (lf 7315628109) (lf 140203773452495) (lf 126456722931776)) (node (lf 1396149973103820838) (lf 1540282755513507862) (lf 140203706269886) (lf 1396149973103820838)))) (node (node (node (lf 1597587) (lf 105565532881064) (lf 14564384969) (lf 3293453)) (node (lf 1946378261) (lf 8523341871) (lf 1004422578034032798) (lf 3391829)) (node (lf 56628003266595) (lf 127008023109831) (lf 68727060930605) (lf 3441023)) (node (lf 7449600047) (lf 14027448523) (lf 132507057660081) (lf 138552693194836))) (node (node (lf 1433759) (lf 35738222026797) (lf 121510733373595) (lf 3440927)) (node (lf 14832607389) (lf 35738222010401) (lf 13208364209916567371814) (lf 3318163)) (node (lf 128104984289445) (lf 128107668906181) (lf 62129856929895) (lf 139649252048936)) (node (lf 62125695672361) (lf 7583965261) (lf 1900728) (lf 1917034))) (node (node (lf 5704491029) (lf 95509714816837451367415836) (lf 8389369885) (lf 3506487)) (node (lf 8191210140627843104918) (lf 5033730115) (lf 62129453998121) (lf 3457387)) (node (lf 102816082649251) (lf 129207314768067) (lf 132507192090831) (lf 117660227125306)) (node (lf 417827) (lf 1794195) (lf 139104060407996) (lf 417827))) (node (node (lf 10330573028832359645192) (lf 139100905971869) (lf 6376087583) (lf 3178821)) (node (lf 11476983971) (lf 1630279) (lf 13355938164705535475754) (lf 3506547)) (node (lf 12684992683) (lf 14832738507) (lf 8855513644349823500462) (lf 139650862661696)) (node (lf 1396149972701069334) (lf 122610110881991) (lf 3219847) (lf 1396149972701069334)))) (node (node (node (lf 4899282953) (lf 11584834534455804051482) (lf 52233044189259) (lf 3244303)) (node (lf 6241394717) (lf 140200686117051) (lf 1585318752055656528) (lf 3539285)) (node (lf 127005338443943) (lf 44535120453701) (lf 132507057873101) (lf 98967321215016)) (node (lf 16040468655) (lf 13893198023) (lf 1085498367919390896) (lf 126458199326806))) (node (node (lf 1543675923) (lf 33539064504349) (lf 999920078253801626) (lf 3162411)) (node (lf 6375612447) (lf 11806208974138999439392) (lf 131407277777063) (lf 3473761)) (node (lf 8560118009301034123428) (lf 8560262138234951729288) (lf 69826572574823) (lf 116560312827956)) (node (lf 132504104607919) (lf 132505178579145) (lf 2072701) (lf 128658296356966))) (node (node (lf 116558702747794) (lf 139101174472891) (lf 139103053766861) (lf 3440955)) (node (lf 4362346525) (lf 13356277955) (lf 15638257865) (lf 3285391)) (node (lf 1053937981860438178) (lf 1679437) (lf 132507192058031) (lf 131953878499386)) (node (lf 93091568025198314593337364) (lf 12544200349672429617172) (lf 210015244501054) (lf 93091568025198314593337364))) (node (node (lf 50031738724379) (lf 9298023808193998979228) (lf 8523604047) (lf 3227975)) (node (lf 29140078370853) (lf 56630151028807) (lf 130857723322570) (lf 3187075)) (node (lf 15906250925) (lf 15906513101) (lf 1974385) (lf 1638472)) (node (lf 466997) (lf 1777753) (lf 3416479) (lf 466997)))) (node (node (node (lf 147339658756124) (lf 105015911211163) (lf 12765570287955624935450) (lf 3408153)) (node (lf 10537361557) (lf 140200551866527) (lf 1585317652275527712) (lf 3473751)) (node (lf 126455515504802) (lf 99135754527527676485877768) (lf 139104396091597) (lf 116559507521576)) (node (lf 12819226791) (lf 16040714439) (lf 958515) (lf 139652339056726))) (node (node (lf 10403094675) (lf 35738221977645) (lf 8389369947) (lf 3391797)) (node (lf 6375596055) (lf 106115557171377) (lf 130857454854310) (lf 3359079)) (node (lf 58827026571307) (lf 58829979623499) (lf 69826438324327) (lf 126455917625396)) (node (lf 132504104607913) (lf 1761493) (lf 1711436585662906428) (lf 131957099724906))) (node (node (lf 712727) (lf 139100906021037) (lf 1135028616763703500) (lf 3350935)) (node (lf 10805821596) (lf 1663171) (lf 15638012073) (lf 3441009)) (node (lf 7315234859) (lf 5436448837) (lf 131407411994831) (lf 116561118134336)) (node (lf 103366442524820) (lf 14564368581) (lf 17114710238) (lf 103366442524820))) (node (node (lf 10404368998033204142098) (lf 35738356244511) (lf 69825364418639) (lf 3457353)) (node (lf 94569275629730) (lf 56630687948871) (lf 130857655943338) (lf 3416479)) (node (lf 1433647) (lf 8707854109071898132676) (lf 13577312605488510795824) (lf 138551887888456)) (node (lf 35737953542185) (lf 5973401673) (lf 3547567) (lf 35737953542185))))) (node (node (node (node (lf 548899) (lf 12953526453) (lf 5973385289) (lf 3195149)) (node (lf 837756402579759250) (lf 4228341791) (lf 140202699612319) (lf 3391821)) (node (lf 3154452519) (lf 127008023060679) (lf 68726792478797) (lf 3359103)) (node (lf 3154468903) (lf 6375989323) (lf 132507192107185) (lf 126458065109076))) (node (node (lf 647199) (lf 104466155389082) (lf 122610379350171) (lf 3195163)) (node (lf 14832378013) (lf 1144019321196232862) (lf 7181459491) (lf 3440987)) (node (lf 89464347826474012186542088) (lf 114912455614601) (lf 1135037413930401964) (lf 128654135607336)) (node (lf 62125695688745) (lf 7583965263) (lf 7852433461) (lf 138553095848026))) (node (node (lf 5704425491) (lf 68723570810925) (lf 8389369941) (lf 3408183)) (node (lf 12819095707) (lf 869299194036617376) (lf 62129454243913) (lf 3539303)) (node (lf 102815948431523) (lf 120410416455883) (lf 110620845065368920025317422) (lf 105565599039546)) (node (lf 3959857203) (lf 1761475) (lf 16980476124) (lf 139654889193596))) (node (node (lf 2214780949) (lf 139101174472877) (lf 6376087639) (lf 3506497)) (node (lf 6644097059) (lf 116561655931074) (lf 61030076801099) (lf 3391859)) (node (lf 7315365933) (lf 100344827939109294114947140) (lf 140203773452463) (lf 128655746220096)) (node (lf 1396149973103820822) (lf 1540279456911376406) (lf 3162371) (lf 1396149973103820822)))) (node (node (node (lf 1597603) (lf 1531963) (lf 14564368585) (lf 3326221)) (node (lf 4093878299) (lf 8523341855) (lf 1144036915261587614) (lf 3424597)) (node (lf 6912532515) (lf 963883583378350274) (lf 13429734148749316948012) (lf 3473791)) (node (lf 11879702699) (lf 14027448519) (lf 1085498367919587536) (lf 139652204838996))) (node (node (lf 1695903) (lf 35738222026781) (lf 14967070923) (lf 3375401)) (node (lf 1302559) (lf 11806208975238779568176) (lf 13208337187768711561254) (lf 3375457)) (node (lf 101716168319113) (lf 119311039013001) (lf 69826572574827) (lf 102266661453876)) (node (lf 62126769446957) (lf 7583965257) (lf 1769656) (lf 1966192))) (node (node (lf 5704687637) (lf 106115557187765) (lf 68725718556749) (lf 3522871)) (node (lf 1318945) (lf 5033746499) (lf 16175145191) (lf 3195245)) (node (lf 129205167055019) (lf 981897982156300482) (lf 132507192090799) (lf 1523770)) (node (lf 417811) (lf 981902380739608722) (lf 2089087) (lf 417811))) (node (node (lf 10330573028833030750216) (lf 7084401006900703232156) (lf 6376054863) (lf 3342661)) (node (lf 93469629776035) (lf 47833655337027) (lf 13355938164705535279146) (lf 3539315)) (node (lf 15906218155) (lf 15906480331) (lf 9372026984762365821102) (lf 116561655005256)) (node (lf 1515577) (lf 119311441649815) (lf 3227907) (lf 1515577)))) (node (node (node (lf 145140367032329) (lf 11584834533905444192282) (lf 51133398212635) (lf 3293455)) (node (lf 4093878293) (lf 140200686117039) (lf 12986931216839938277408) (lf 3359063)) (node (lf 127005338427555) (lf 40136939708425) (lf 132507057873069) (lf 102265856147496)) (node (lf 11745452199) (lf 14966972619) (lf 1085498367650955440) (lf 128657222615126))) (node (node (lf 1812111379) (lf 68723570860085) (lf 1810525) (lf 3260715)) (node (lf 2080595991) (lf 106115691421881) (lf 128108608413863) (lf 3490145)) (node (lf 8560081976655523119240) (lf 8560262142083443769480) (lf 62129856897103) (lf 117659824472116)) (node (lf 106114751766697) (lf 114912791199944) (lf 68727329366077) (lf 131956831289446))) (node (node (lf 1237015) (lf 103916399665325) (lf 139103053766813) (lf 3506491)) (node (lf 270365) (lf 13624713411) (lf 15638257833) (lf 3309935)) (node (lf 1053944579064430763) (lf 5436448843) (lf 140203907735759) (lf 138550948364346)) (node (lf 93091568007182266614972436) (lf 12544308438262711230484) (lf 1720444884026638398) (lf 93091568007182266614972436))) (node (node (lf 50031738740763) (lf 1564735) (lf 8523603999) (lf 3342663)) (node (lf 99517145063587) (lf 56630687899719) (lf 130857723322538) (lf 3219847)) (node (lf 12684992677) (lf 14832738501) (lf 13577312605488510992464) (lf 126457259802696)) (node (lf 4362543145) (lf 5973401685) (lf 3449251) (lf 4362543145)))) (node (node (node (lf 1417373) (lf 104466222637226) (lf 1558297154291458074) (lf 3424537)) (node (lf 12684861595) (lf 864796144299262110) (lf 7181492323) (lf 3490135)) (node (lf 1384489) (lf 99135754527527676485861384) (lf 139104396091565) (lf 117659019165736)) (node (lf 16040452263) (lf 16040845519) (lf 811059) (lf 1785946))) (node (node (lf 1220755) (lf 35738221977629) (lf 6241869853) (lf 3424565)) (node (lf 86441664369572614550798358) (lf 106115557171361) (lf 127558852591782) (lf 3408231)) (node (lf 32438613270563) (lf 58829979639883) (lf 61030076833839) (lf 128654940913716)) (node (lf 864788446912544936) (lf 1794261) (lf 1711436585126035516) (lf 138554169589866))) (node (node (lf 5838659603) (lf 139100906021021) (lf 995415378645057692) (lf 3375425)) (node (lf 12886220956) (lf 1613893) (lf 1080992019110232232) (lf 3457393)) (node (lf 3288703013) (lf 6241787981) (lf 131407411994799) (lf 117660629778496)) (node (lf 101167217803412) (lf 14564368533) (lf 17114710206) (lf 101167217803412))) (node (node (lf 102815008792731) (lf 69823350956091) (lf 122610245099727) (lf 3490121)) (node (lf 98967590600869) (lf 12027736546106405347394) (lf 1941613) (lf 3441021)) (node (lf 3288719403) (lf 1695823) (lf 13577312605488242360368) (lf 139651399532616)) (node (lf 4362543157) (lf 729175) (lf 3383707) (lf 4362543157))))) (node (node (node (node (lf 141841429446674) (lf 12416622761) (lf 729161) (lf 3244301)) (node (lf 981871590655615122) (lf 8523341883) (lf 140202699579599) (lf 3244369)) (node (lf 56628003282983) (lf 127007486173379) (lf 68726792478765) (lf 3383707)) (node (lf 7449468971) (lf 7449731147) (lf 132507057856721) (lf 128657088397396))) (node (node (lf 647215) (lf 1548349) (lf 14832853195) (lf 3244315)) (node (lf 12684861589) (lf 1581121) (lf 1892455) (lf 3490139)) (node (lf 89464347826477860678582280) (lf 119310502125705) (lf 1135039063399170220) (lf 131952670539816)) (node (lf 62126769446959) (lf 5436448841) (lf 15638143161) (lf 139652607492186))) (node (node (lf 46732801122323) (lf 68723570810909) (lf 6241820701) (lf 3424567)) (node (lf 14966579355) (lf 869298094524989600) (lf 62129454243881) (lf 3359083)) (node (lf 129204227498147) (lf 129207314784459) (lf 132507192090855) (lf 109963645616186)) (node (lf 3557187619) (lf 1761427) (lf 16980476092) (lf 3557187619))) (node (node (lf 1543675913) (lf 139101174472861) (lf 6376087631) (lf 3522881)) (node (lf 11208532131) (lf 116561924366530) (lf 61030076801067) (lf 3424627)) (node (lf 11879686315) (lf 14027432139) (lf 9372026984762366017742) (lf 131954281152576)) (node (lf 1396146674166186006) (lf 12617996333166656798742) (lf 3187075) (lf 1396146674166186006)))) (node (node (node (lf 13020446866) (lf 34638710399003) (lf 119311374647496) (lf 3162383)) (node (lf 6241361947) (lf 106115691405487) (lf 6376071201) (lf 3473749)) (node (lf 6912598055) (lf 1035945575865442498) (lf 13429788191944845393964) (lf 3506559)) (node (lf 11879702695) (lf 14966989007) (lf 1085498367919587504) (lf 119861129461846))) (node (node (lf 1695919) (lf 68723839311931) (lf 14967070875) (lf 3457321)) (node (lf 2214846487) (lf 11806208975238779568160) (lf 13208364209916567142438) (lf 3408225)) (node (lf 128105521160357) (lf 7969930299079227113608) (lf 62129856929871) (lf 105565196386356)) (node (lf 62126769446953) (lf 12396716465226540220488) (lf 15571026104) (lf 2064508))) (node (node (lf 46732801187861) (lf 106115557187757) (lf 68725718556701) (lf 3359035)) (node (lf 270367) (lf 6644359235) (lf 132506789404873) (lf 3309933)) (node (lf 129205167022243) (lf 1053955576194228418) (lf 140203907735783) (lf 126456320278586)) (node (lf 1482805) (lf 1744981) (lf 210015244632158) (lf 1482805))) (node (node (lf 10330573028833030733832) (lf 9298023808194401632412) (lf 8523604055) (lf 3162439)) (node (lf 1351717) (lf 56629748359235) (lf 131407546245323) (lf 3252619)) (node (lf 11879686309) (lf 14027432133) (lf 9372026984762097385646) (lf 117661166649416)) (node (lf 4362543157) (lf 14967038151) (lf 3326211) (lf 4362543157)))) (node (node (node (lf 1376393) (lf 105016045559963) (lf 52232909840411) (lf 3326223)) (node (lf 6241361941) (lf 140200686117023) (lf 1585318752055656480) (lf 3408215)) (node (lf 95668787273890) (lf 99135754527527676485877828) (lf 139104127639757) (lf 105564391079976)) (node (lf 12819226795) (lf 16040714443) (lf 1085497268139327664) (lf 131955757547606))) (node (node (lf 1812127763) (lf 68723570860077) (lf 6241869909) (lf 3178801)) (node (lf 4228112411) (lf 106115691389105) (lf 131407143297191) (lf 3514795)) (node (lf 8560118009301034123400) (lf 8560262142083443753096) (lf 69826572574799) (lf 119858847760436)) (node (lf 132503030833321) (lf 131955422773452) (lf 1711436585663037532) (lf 138553901154406))) (node (node (lf 188435) (lf 103916399665309) (lf 139103053717709) (lf 3522875)) (node (lf 4362346525) (lf 13624729795) (lf 16175145161) (lf 3375473)) (node (lf 1417261) (lf 5167996997) (lf 140203907735727) (lf 139650460008506)) (node (lf 103916265447589) (lf 12544308438262509764628) (lf 1720444884026638398) (lf 103916265447589))) (node (node (lf 50031738707987) (lf 4362592315) (lf 69825364451415) (lf 3408201)) (node (lf 99517413499043) (lf 47834057990211) (lf 1071986469458493610) (lf 3375485)) (node (lf 15906218149) (lf 15906480325) (lf 13577312605488510992432) (lf 128656283091016)) (node (lf 532537) (lf 48934106603593) (lf 3482023) (lf 532537)))) (node (node (node (lf 1679517) (lf 104466222637210) (lf 1558296054712582170) (lf 3490073)) (node (lf 14832345243) (lf 1144019871287689390) (lf 6913024067) (lf 3539287)) (node (lf 26940786663461) (lf 128106595147973) (lf 1135039063399416012) (lf 119858042454056)) (node (lf 16040583343) (lf 8781650092566125297862) (lf 203417436569650) (lf 126458467762266))) (node (node (lf 1237139) (lf 68723839311925) (lf 68725718605909) (lf 3506485)) (node (lf 10805829787) (lf 869299194305118384) (lf 1071984270166769830) (lf 3424615)) (node (lf 58827831877675) (lf 58829979607107) (lf 69826438324303) (lf 131953475846196)) (node (lf 1080961229026328744) (lf 1745091) (lf 14020088509751603462204) (lf 139653681234026))) (node (node (lf 5838725143) (lf 106115557138605) (lf 1135028616763703452) (lf 3408193)) (node (lf 1335331) (lf 46734143692867) (lf 1925227) (lf 3482023)) (node (lf 4094042157) (lf 7315529805) (lf 140203773485263) (lf 119859653066816)) (node (lf 103366241058964) (lf 1761367) (lf 17114579134) (lf 103366241058964))) (node (node (lf 120409073885339) (lf 4362592303) (lf 140202699612375) (lf 3162443)) (node (lf 1368103) (lf 12027736550504854511682) (lf 68727060930667) (lf 3473789)) (node (lf 3288719399) (lf 5436465227) (lf 13577312604388730732592) (lf 117661971955796)) (node (lf 3825639465) (lf 5973401673) (lf 3178761) (lf 3825639465))))) (node (node (node (node (lf 1335443) (lf 12953526441) (lf 14564384981) (lf 3260685)) (node (lf 1286173) (lf 69823216705567) (lf 140202699579551) (lf 3375445)) (node (lf 6912548903) (lf 127008023044291) (lf 68727060930637) (lf 3408255)) (node (lf 4228243495) (lf 7449862223) (lf 132507057856689) (lf 131955623329876))) (node (node (lf 148439304618014) (lf 35738222026805) (lf 14832853147) (lf 3277083)) (node (lf 14832345237) (lf 35738356162593) (lf 13208364209916567371846) (lf 3539291)) (node (lf 101716705222823) (lf 128107132035269) (lf 1957999) (lf 138549740404776)) (node (lf 35737416605737) (lf 62127843418185) (lf 1900760) (lf 1884262))) (node (node (lf 3557007381) (lf 95507501207548606221221916) (lf 8389369933) (lf 3473719)) (node (lf 14966841503) (lf 4765294659) (lf 57731273269289) (lf 3391851)) (node (lf 129205167038635) (lf 129207314800843) (lf 140203907735787) (lf 116560715481146)) (node (lf 483379) (lf 1794243) (lf 16980345020) (lf 483379))) (node (node (lf 10330573028833030750228) (lf 139100905971885) (lf 8523604059) (lf 3547567)) (node (lf 11476967587) (lf 116561924391109) (lf 13355938164705535475786) (lf 3473779)) (node (lf 11611234469) (lf 13758980293) (lf 9372026984762366017710) (lf 138551351017536)) (node (lf 1396149973103722518) (lf 14564384967) (lf 3195139) (lf 1396149973103722518)))) (node (node (node (lf 1122313) (lf 11584834534455804051498) (lf 1794139) (lf 3211535)) (node (lf 4093911069) (lf 106115691405471) (lf 6241787937) (lf 3490133)) (node (lf 127004935774371) (lf 1646665) (lf 139104396091627) (lf 3539327)) (node (lf 12819243183) (lf 16040730831) (lf 8892402629997261095088) (lf 1753174))) (node (node (lf 13825851550) (lf 33539064504365) (lf 14698504347) (lf 3522857)) (node (lf 4228128799) (lf 11806208975238511067168) (lf 131407277777095) (lf 3440993)) (node (lf 101716705222793) (lf 8560226109437932765320) (lf 62129856929839) (lf 109963242962996)) (node (lf 11216124835161333678124) (lf 132505178595529) (lf 15571026104) (lf 2080894))) (node (node (lf 117110136348821) (lf 106115557187741) (lf 139103053766869) (lf 3391803)) (node (lf 4362346527) (lf 6644392003) (lf 132506789404841) (lf 3342701)) (node (lf 837765199746654370) (lf 1053962173263995074) (lf 132507192058063) (lf 128655343566906)) (node (lf 93091568025198314593337380) (lf 12544308438262711230532) (lf 210015244632126) (lf 93091568025198314593337380))) (node (node (lf 1269787) (lf 9298010295745849426076) (lf 6376054815) (lf 3211591)) (node (lf 29139809902627) (lf 47834058006599) (lf 131407546245291) (lf 3449251)) (node (lf 12685025453) (lf 14832771277) (lf 9372022478413690945710) (lf 119860189937736)) (node (lf 3825639465) (lf 999917878962077846) (lf 3350935) (lf 3825639465)))) (node (node (node (lf 1638537) (lf 103916399583387) (lf 1558297154291458122) (lf 3375385)) (node (lf 10805813403) (lf 140200551866543) (lf 1585318751787155488) (lf 3424599)) (node (lf 126455515512999) (lf 99135754527523827993837576) (lf 139104127639725) (lf 109962437656616)) (node (lf 16040452267) (lf 14966972615) (lf 958563) (lf 138552827412566))) (node (node (lf 10134659219) (lf 68723570860061) (lf 6241869901) (lf 3375413)) (node (lf 6375596059) (lf 106115691323553) (lf 130857454854342) (lf 3539297)) (node (lf 1400875) (lf 1663051) (lf 69826572574767) (lf 1474612)) (node (lf 132504104607917) (lf 131955422773448) (lf 1711436585663037500) (lf 139653412798566))) (node (node (lf 253975) (lf 139100906021045) (lf 139103053717661) (lf 3277117)) (node (lf 532513) (lf 1630403) (lf 16175145129) (lf 3408241)) (node (lf 3020251173) (lf 7315497035) (lf 140203773485287) (lf 109964048269376)) (node (lf 103366442524836) (lf 14832836821) (lf 140203773386943) (lf 103366442524836))) (node (node (lf 10404224882845128286226) (lf 35738356244527) (lf 69825364451407) (lf 3424585)) (node (lf 99517413531813) (lf 56630687883331) (lf 129758144315562) (lf 3391869)) (node (lf 15906349229) (lf 15906611405) (lf 111225344864161882050265136) (lf 131954818023496)) (node (lf 466985) (lf 5973401685) (lf 3514795) (lf 466985)))) (node (node (node (lf 1679533) (lf 855787295844155546) (lf 1558297154224209946) (lf 3522841)) (node (lf 10805813397) (lf 1144019871287689374) (lf 6913024035) (lf 3359067)) (node (lf 57727112241189) (lf 110514274869385) (lf 1135039063399415980) (lf 1376296)) (node (lf 1450033) (lf 1712209) (lf 8389566549) (lf 128657491050586))) (node (node (lf 1220629) (lf 68723839311917) (lf 51133398294557) (lf 3522869)) (node (lf 12819112095) (lf 869299194305118368) (lf 130857387475110) (lf 3457383)) (node (lf 58827831861283) (lf 12175256455500821782594) (lf 69826438324271) (lf 138550545711156)) (node (lf 1080969475564880044) (lf 1745043) (lf 14020088509751603462204) (lf 138554572243056))) (node (node (lf 10604437650) (lf 106115557138589) (lf 1135028616360984732) (lf 3440961)) (node (lf 2886000675) (lf 46734412161093) (lf 61030211084363) (lf 3506545)) (node (lf 7315267629) (lf 7315497029) (lf 140203773485231) (lf 1572928)) (node (lf 4228276247) (lf 1540282755513507910) (lf 140203706269886) (lf 4228276247))) (node (node (lf 120409073901723) (lf 4362592287) (lf 122610245099679) (lf 3195211)) (node (lf 2751782947) (lf 127007083520195) (lf 62129722712141) (lf 3506557)) (node (lf 4228259887) (lf 5436465223) (lf 132507192107241) (lf 119860995244116)) (node (lf 4362543145) (lf 5973385289) (lf 3227913) (lf 4362543145))))))
set_option maxRecDepth 524288 in
private def p1835613 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7422c0c5811271232e2ec85db090a121c465893b0b4e102414d818f127b16342c98519076524ee2ed85d9090a121c46584cb09aa135c2c282730536063c2c8850f0772233649481c10f4e1ea43af871f020e126c2ce81ed119916162c2893987660dbc2e148cb852600ba1a6c02f100e121c2ee42d988620b641a648a7914e232c463460d8de2183249bc40b0edd24d649685470a9a1e9c3d487810936170c2bf884b0b4e096c1f8840708161d2c3c7877103860bcc49a89318b3a232c1ef492d8a9a16643d685c30b8e15fc28c89310b461e9c49687810b4e16a4425882b08160fc40f5825b0ebe1dc43a582f3126a0f7c34d86b50c9222b249ac46312670eec3cd49318b8e170c497c8690e6d24b63c787ad0b86171c2bf884b0b4e09a4203892b8e6e24a62d18780924f070c0e7492592260f7a491c1c10fed24860d6857c923f08942de491d8b6a246e43083ce8d171bbc34549198aae176230dc6ef0c3519de37786768c97199c32549178a9a176248ac3df094e244e3ff86989223095c14d4661904a198246bc3f911ad243e45885cc921b08f42d085b8904b1b7436d468f8d1e20940e8490b84f6173a484c53105e6241e43885cc920b01640fa88c70502233c0f143cb800e002c1e5490383c61ff40f046118c22009a480c85709291ace35a86b291ff13f42da48fd81ae231c47b849491f708942dc48f9846616e247bc86d0d5523d640486f491e715cc381c70311e31c1436a48ef90fe16e2476c87f0b9923ae37b86ac91d314a424d84a691cf09cc0f045f78bee1aca320c6410d720784254827311cb149c2ed4817902e009a471c4090b59238620088df81ae125246ec04b03a5236e08384a891b30ffc46bc3ab092117c6083859d095217c437148d5850221d4469c1e111a31c24322c6ef0c8922c638486bd8dde1af22fbc8b10bee1b7a467c69b0d6a1922466c1e10dc61be432148cb8d2a1be4371486f90de0f4a464c5a30bc9231e02c83e08bf71a1c02c85fb0d260f82461c8c303a123160d68574918721b431b48c18a56173245fc3c9010522f6174832e90cf08142d4466581ae219a2fcc5f90cc922ee29c84a6917311b42e648b788860f4c43085bc916b071c0f148b3875615ca458c3ab0af922be29c84a8915b016413a81e29157132c2d448a98c821c1430b48a7838e1672023c0d1008e019a3edc7db004d229602c83e2914701640f248a18382078a300c6010031179602583d28bc717942f146d385e60f7a309c04b03a1150e01385430c261aa4369489f827a04fc20d841700e201d419e83390fa919f6378867c85a70b4c1b382e4907322744158519107122762e385c508ae212a415c2651055226e2a88113097122662ec85dd052a202a442c3091109225e0058307112b12dc25d855102290dce1b982e491271eac3b884c90e3d22462a88592911f098c28d85190fd20084446c2650b8d098e2e185c504c61fa2445c799080e1e2a3f4c4530fd122261ca83890b25221e18084b6901b154440646798dba19e2442c54f096d220e142885e910303f425c487f903e1bd243ec5470bb121ee27d857890f31bec2da487788da21d614085d090e711b442f887190360f7a34bc6ef0d2d21be3f983de90db1c14349486984d2099c434486b85e6129a434c5190041185612581d68bdf009c2f7861490cf0eac24b462b8c56048a344c6890df21ab22a0c5410b992196040822290c709842e3462f8bf218ba425c51910951f1e3e3863a90c31f1c345485f88da174242ec48510b715842ec48598b9a215e40f86aa905b176c41685dc90ab066401747ef8fde1c0a429c4cb0b4d21462d1859c909f18e432e484d840616aa31cc6f90c71212e28d80208c3b1ad430e484989aa169a423c641108b1c1432d46218de21882421c4d910410e1e2e883870b9d188e37986228c5b08b42dc45f58bea18b2420c59d107f18dc38286e0907b134c41dc2070b5120e622a85c28def1be437b4837880e16aa41ac4090b4d20ce3e9863690630a443e745f18be21aea31fc5f90c7d20be10381b9026920b62438555005d20ae1318020905317dc347482783a61a3c412c6b50c79208e37c8688904308142d6481f8e0a1c0a40ec4390b7119362fd864c8cf717dc33d481b8d2e1bbc3844819840616a240bc6110ce31bb433846338da218ca40ac1c30466073a404c7050d71097612e80208be70da4404435583821c0c38485fb0be618dc32d864503a20ab403181e2867f0b241aa833f05c219f4378866890170e6440548138ac60e640174811829a13e2407c10f09a612ea406c54f005d1b1638286c49017067401747cb8b421f2a404c36b0b85201e14c8297005d20162a985d88ffb017402d87fc9007078425488018c8e1ffe36e86be8ffb042c08685e78bce00123fdc03f07a51fe606d80c88fef01640f147f5820e07823f9c7ef0d251fc62f8868907a51fbe2fd86868fdb0f243f5c3c700191fa622880208fcf096c3e847e584b6096401047e389e613e40bb836b00411f8603e87d08fbf157c3eec55d005d1f6e30785e9803217a430147d98a5212a22f1c5e300091f5e1a484f68fab001400c85e30de218023e9c7050c811f4628b851500411f3e125821c8f9b0a142e747cb847a16da2f3c0270bce1bcc30747c98c1e009a3e3c5f30df51f161e183c50019) (ReplayFast.packedGroup 6 0x270e4e1879a938f09ec4e2c22712d9270e384868b0f0210d44cc49c1875610142484999880217920e9c7370f5e26640e989c10e3d115e2e285c708ae1f42367c0190d9d27063d6879b0f52119c20386f30b562644384870f03d61d7c30186450bf209ec11382ab124e04744c141d38e3e1ebc4cc81d3137f119c3cd49bd875614ac2b941d383a613044d2c4070b4d074e20386f30b4e1c24385870d0c06191441286b303a61dc426889a50f4d074e2d581eb038626943d388530f560eac295857b050a260c20281e3023a125c03181d2886f10dc1d2c3a5092126ee0d682aa937306b437049b7820e22ba4dac0730bcd26ce1a0867d0c010dfe1f987090e1a1a2c34b837f0c5126c63598490935f1944351889f041d2166298885911b126b6054845a935723dc46b49a987e60fe43b5481b903617324d3c5f90e1d2696379828503de041c468898293470bcc48a49a1850a078a4cfc7070b9926761cc830a93370e2c1d94999930a1ebc3c786f30e121a5c35a4997834615ea4cac0750fa9264e26885a6932319b422b84550fa220ac2e246d18f1e118c3cd437f8d660f7c166849086231e041f9878e85f706b4368400585c2001433542cd859a0dfc1e983cf008a0c441ac82fa8d8b199c362889f09d1263e31180768cdb170c2e382650fa10bee17086690cda178c24f82fa931b1bcc4c5c5810e0d262639a84630e65188e31187c8930b26144c3c46708da1e324c2c79908c61e924c1c1c703c12606242893892ff0e341cb833292fb053428f497b87520e8c3ed4979809e097c0ec43e580b20f92060c0c101b125de0cb819b01d525d608984be92e705344b384f292e300b41c984f90dca053a266c4cd096d25be1c683b6916f0e5c18648af893622ba37cc6f30df11c1629484e68df321d43a146ed8dda1eaa379c2850ba11bc61cd856d0052122a377c8cf03c91bb627e87a88dd710e43cd46e991f21cda373c27503e60aaa372c4f102d613e2370c0d703fe0ac2368c1c704ea07cc08381e10d97211c15546b587f6231a32cc3f3116d006632c8018800b196400245ed8da217b2340c6d10d0117ae37685ea8bff1bb42ff46a18de61b2a33fc6f30cfd18c637886308c531bbc31445818df216021b1c6f906c51a7e37c86a08c9f1be4327460b8e0a182a333c7050d3d195633386548c3f199c30f46a58d6a1a9234dc6b50d351676375859c8d071ba42ce46298dca1672305c6e10b39181e373859c86c71a0c1b140bb8c5202ea00cc60b0031181630280188bdb181c00c40058bda00122f5c5eb00090d560f88354916f167c45b49618b422582023c1fb008d23e62d088f8902b168440a4615840618524b6c0d703f60ab24afc0a908be1b7600f82708d930e6c1c685928d8f16341c785948c770d1c2ac84f08c1f1b7436446038dde18ea29ec6f90d8d009e4b0853d004e183c379860312be1414281801892d7027410e4969818a08724b3c5110a2600824b2c14704350c26184839c8c1b1834013496382d605424b0c449048a16e24afc5b70b6a0914121844700311aa614584730ba1182600c86a90c11257627e85b692b710e43bf48f3875623cc45c46db8db61b74358495981820b0a4abc1c100b207c40f288cf07c9255637b869492a7028c010495190fe23fa0bfc17f02fa07824a7c2510b892536074821a929710e42da494989b2238a4a3c5390b9925160a6821a927b13f43c2492f8c2e01aa05ec2e9125d025e05e809701b124be1cf832c91e315cc35cc8f10d7124462ba85b7119b1bdc36b451f8446086c04d87e28a3b147400f851e8cdb1bc43364845838e0a14108429f803a006c290429d853e00a414e469383ea035c46382ad108a1a4a465c05907fa0f8a19ac30b07160e642c7412d88ae1154010412b825a04ac19a485188d6125c1bf83de905b007400f826a90070eac29484c309fa15ca371c3f3079d02960ed81d7014a014235fc3710765190613089108b0b07cc2a9c1c704ea07820a9c4d710cd021e49a882d126a20fc0a98555031e24f426b8153031e15542ec8935107e24f4230829302f2201c13983c10aa6250c04345818dc61672043c4c10b0a1e6c3af87a70e961c7c2c8884b038e07cc083850f125e021c0f087a90b8e190c323849b08661be436e864f0d421afc20d889f082e12a4039820f070a0ce411487da82a724d440382730aa6250c41f802f090e0a542ec887d0a4e1604465815309821d7c3d387a90e961c7c0ff81c7020e18ae24d880282a7250c2a988cb022e24d4017848710fa20fc2d481eb0412214428d87a70ee21ea43a5871f02a61f140e381070022126c26380eb0c8203b4382862a9197135c2d482050e6d21462e2859504ce06ea2a9c935105a250c4658935100e23342a983f1080e171c21987a70f521d2c49487810936070c02583d30d0e1c143708850928724d42a6891710a6132c2ed848712830fa442a84bc919724d42a385db100e232a49fc55512770a5c2ed4935890a2012466c5530b8a143c42985a709ae15fc2ec85db090a121c44e802f04e60a4c466483f881221222a9c3c1107e02a42a9801f0772116a2a9c83f0152232c2aa8553039a09ac49a8939890e00ba49ac5530aaa24b62ee8295005d20fe46581c10b62170c2bf892d0b5207ac2d889350a8e153411287a70f52012c24d859d107e)) (q (ReplayFast.packedGroup 6 0x12541d0808f0fb52a2e42e8181151300bc2438387852a17720c0c5630526176a058c5cf070e02c40c087c894c329840e485ea8d130fcc2d1804d01aa1a241e9468186821a043134a87838207b40f040d581aa111424a49fb8f2227ec3a44a8583561f6a541c0a9013a087a540c4750b99053e0b3814e94ff080c1624a7d84c2028c2e34a7b8146036253cc09d010929de0ec81dd040a03e253ac23d0b7d29ce02c8066902b135c2d747c78f8e205251ac55b146929c62ab85da862f004418b4a6f88ea0f82536c0d700cd0c5e176831694d7110c4cc4a6988ea1742533c46307c1299622183ce816302bc05885d0837f063c0df4a63919e0f8a530c1cb0b011f5616e87d494bf0fdc4634a5d8b3e10f42dc4a5b887a0f4a52cc1ad04730eac2bd40f1847203c40e7415782ae1f5252bc4cf097129560ce82a094a7052c14b8222823b0474528c23d0555293e0e081ed04fe01740f14a4d89a616b2525c49b0d05292611e85a10096110c0e886030df62432523c4d70411291602583f70d1d17962d183f70bca11d42fd4a4389aa16ba520c5a113ee16da51fc115097d27fe01980768487090c4ff428b8516015c0f146578bda195a51ec44b0b6920ce41981d09477192c0f242478bda195c1234a198096286251cc529093617c250ac19103790d6e1ac835b079d11e623c8a14946f118c46b4a35829613ca519c28103c11b9e0d686e694630bcc47448c38b460fdc02588c3118d24161fb8904945f1b4c47b88d8945b1a2424a4a2b89a20c2a514c2910bb9289e26c85ac944b182c37a47f387e6231c3f98998944727e41564913820e12740f2805b0bd5148e00e801b0a4517d61f1891309550a9e083805905e6131c00888cb0d321a742fa861f0c96049403582a703cd288617b82f90bcd287e133826900412876325859c82d308740b48222943708b417d4963843a08840ca89629433168c119843d0d1d061e0f1818703c91f6624d87d8942f151425c4a158a6a0bbc4834a1380d6284630f869c941f1bd43338416941b19543804a0b90521a0a504c1fb0c25281e0bb826a940b0b7c18a4a038a56173a500c49b0b01111e1fc86d2846f132c2d641ff83fe249a11ac235046e180422385070b6908de22482370b7115f60d4857c846b08d44ffc5090b6d018e34b868b07c2018c1e949fd83fe035c15749fb820e260a080c49f020212a24fcc5f90d6d0bae17583de812b035404a84948f8f1f1c47c41fd83fa184a4fbc7c703a127d61dc83bb130927ce0d485090ae927c647c88eb092127be21c88f893db1eac29887a6909f07ec42749eb80220c6c18c82dd05f927a613d85d0886f125c21b80cd0fb50efe1df800c93cb10ec4f249e787f20eac46b8091092d0e9e1d384ff0ae52796038841a93c70844327865c93970d842f4484f8386213a0acc2350b6e056410749a187420bbc18c40ef81de1cda4adc1c71341249e13d86328d9b0d941d94633845a182606b82ac81df03bc3d7411f8886256a077c0ef023e0a143cd843908ce23e443f85d089cb02cc01a807881df03bc4e543a58dfe1acc24a4231888e0e92018c03107c108be30486cd0a15061601a83e081df1ebc08f8285038608cc22188f90dea193440f8211041e173c2e8885f08e603bc1e0871a81df1bec207823303de061430181c3124e08bc11880ef0c4e18a431984e5028108c60e1823103a2011403c49e18ffe181a4efc47910e2150208fc11f0e6d277639d852b0e79276e024806c93b310cc11285c6939b11b41f0411f823e1eb20e9c0e9029d047e4e6811f03a5275e44687d104c5047e08f87ae909f089c42749d584ea1da2347c68f07a5047e08f81ef0e3d068e1d58770823f047c0d1871e93a710244c9417b90961f440bd41a393a6068c143846d13a30f043c7428791ba17420d1c9d303460a1c4e849d384c6223444787d109431eac29587a88347103c250417b8ec614ac3b2411f8e3e047c239846d02f61f34384870b0c062094118822f124e089411385c70b8a114c0d1875e82f71f3438f80f1023e11b423884730e121c2c3018825046205ec13181a3111b114c44641a3911e068c3c78893098220d246ec27b0ebd05ee38486030462103c0bd875e823f1c7c0e185cd0e12180c11789d311ba0a1c2e6870903861c1c327864513a2098c08f85c7044a084405981e2823f070c2e687090e1a1acc38588250d7a1914219845306fe047c27d878f111e1f443d587a911b215d43b8811d081222bc4c987a693a31c3c2fc89d10ebd08be11780f1124d274e14289d289431c24383864f0e1e17e4250875e93a7173438486030386274c112861293a71c7c2e687090c06070c2e385c508a623743848603046219144e9811f823e260a4e9c70b104a068e27d884b0f5615d42b981a312f512863018231038609ec11382ab124e0744108820f0342069c077804500f218943138633028217ac2508628909f012c4b6884f03a1274611389cf819e0ab2118c1c3046201340e8417b8e1e17e4383864f0e12180c0e1827b044e084410781d1055600cc03c817b0c450c6e008831a939b074c4e5c3bb0f0127263e885c483a7074c39b420d8a8a12da0e9c7af03a6083438f49c3888a11042f4420d938626fc3cd85d10f0210d40e181fd0096266434386910cce18fc20d820d03a1209e02588271331) (q (ReplayFast.packedGroup 6 0x2a5c13984c1086201fc017819d052e25d45bac4d90f5e154638f87a70f52154445889b696b306740ca84f2810711ec5bc83270652002c16d82e505a62ddc00e8b75003e00bc0ce84f10106136407d884d0539020e0038083086200bc0c7819d08fa16442e18b5896b72d6c3d64b7980160b8a5bacb7516ef031c061843096eb00bc42a819501d52dce3d68b2516e303bc3a5447b877611ea5b7c49b09512dae3c2849b0f0511ee23d802d0056002c00382e505a600740418b6b05452db6221878096d71204218447b877611ea45dc7a90f1e1e9c3b882f311752da63d485390f4d11ee23d800b09aa0b8a23dc3bb08f52cce1028b3296cf08140eb4b658f8611b43cb4b638f5e2d86236878e96bf1f04236879496ab1edc3b087910e421ec457289a716692ba63e087b3115e1ee223dcb5500160b6c26082e505a60b8c1b68a97063a134426c845d08f62ba42e187ac95d311841398ae896bb1ea424d87a695d32d6c5ae8ae90ba21c2435e87a90f4e26dc38f4ae98f322ba43c5445d952e11741ce4b5d8d0e207c2e887ae96ab0eec2408b5505b60b4c54b83c116b31eb41888b5896b7167c3c04b598f561e04221891d0f512d5e3be87950f26110c48e4b5596aa0d0c3f285c896ab10c410a85c884b7096c0104b5389e614444b38b07952a2c1a137c01d003e09ba5a8c0cd092a02e40354105820a14ec2544b4f84ce146c2e24b4d8d2a231a4cac07113292d2e0cc811496930b4c1974a0d941a08425a3c43513312d162aa85da94af153452b4307860e0032338c6710c09276e0c7859081a303444ed4b438b26162c0b881ba922306b44884b4184be036259fc22d0c66197437b881c94a305b40de4a0587160c2a4e5c377012f272c16080a3004205ac04b821e93970ddc0b8896b0041254e10382bd057e06cc4a9435b86b628123e5c2950bb5097621e841c8163097c12e4091847a197c37d870914a20ab43e5890d02be02c404889ca967b1914314849d12052cee27c86e503a5259612c896490d322744348b389093102c4244b398b8a170c59bc455143d243e26885a8915f14e448788ae966b06b44fe4b3381e6075a598c5c710d2170a4cec4b9133a12ea597c5630bb52cb6127824d00412cae19c87da9653204427987e702ee0dac2924b2784b204b2592c5a10e6d091e0b1824694f3088410d80c314f12c8e10d821d028e01f40104b2188c61b4a58fca1f0b8a05d40ee4b1d88c2177258dc7c105021d921e2c5a11245017e1e2805e951f13445474b1984b6096410a80210fd20d1421848cd919a15ca4b4c0c712d12c5e14082850ece18543a943a185e20e8418c4b1583360452589c2810ba52c4603080c8961f11442298a1f139108c611885c2961b1ffc385853111712c2e08384c709552056103881485ab0e4416a834a8bc3158c2f04b09887a16d2583c07d04412986530858093ff107420b80b713fd2b3e2c9858d073e13ec5678490825f04bc00a46cd87121b320f4c285038e07a2582c8ed0b692c0e485887f15692c0643f89e88a87207c33385d10b9a105c0c483850a852bfe0e3872a95fb0fcc2318490944b28942da445f8036117a191c1f504ea18ca18fc31f06460de257dc38906ca0ed2516c40101ae28b44cc4a6d809607ec5364af987e624c42ce82f905ee192c4814485890a15742ec4af78abe176a57ac19d0ad122a60f683f30382016402580d70fee22a4033483390661fda535c19b005d28e62628a38854f0ff415349238b962bd2461c5a314d5159e0e088c28acb07c4491445d8aca00b42b3445988b2007422e42cd8b2e0b32530c59b14c127ae20189ea8d270fec34942a783e60a9a031c3f700c52bd60e680ee904f168c4134aaf8a522aba50cc1c3143129162d18a448fe7168c3f948c383e2230a427c5a3109d29260fd8a48848716841214a758b4229d2078c1f901e126662d1899893430fe44d041fd8b4607f24b8c39b12e122ee24d88ba9463130c51845518a72173a088c5510221296e2cf8a5a95e7155c25f41d38326074a0a7c0e7029d221e443802e95e31e243e189cd0f2d2bbe12885c695db071c5004aeb844a00fc0ec4ae988861b8a573c46708721242572c46d1181239e32588e70bb526f626489bc95c7012c0f881d095c308b4373454188e2150256fc5a1046616da56ec281150d2b6e51d86c295b3039c07c465784ae1722124c65704912b5e0a684f2916b09d445a4ad58522176a569c1c103c92b4647785ce959f23ac2da4acd88da110c1ef89550b692b2e0af816305612b2607d80ea939b0fcc4e64ac781ca03e2562c1a10c192b0e23388749583143c2e14abf8d2e1c2443b4abd88da0fec3fb88cf07c92aee23a86d29573167c120844d889a16e2225c59f08960b7c1e74a85834a2a1255bc2a101d2088a55ac22d0b6d2ace02881dc956306b41584aaf8986126c5464aad903e1742555c0810441247627e859f12392aa63ff870b11712a9e43a8aa581ae2402551c44311fd2a862cf880308861b5c37b88fe953f160432187f6953b253408a4a9b84ae086a54cc755136e1d3a54bc14d09ed2a56129825500412a4e102801495231034547c015065d23261fb88c8951b0ff44d1498f86ee02a4010408d883e105c05a808d131d133e2e385c304b6212a118c7d104d2171a088c4cf022212e2047c2310922) (ReplayFast.packedGroup 6 0xbcc4394a6594ca135c5e54c13850a1d1a608cb690f5d299626b84c10bba2fe42ec85270aaa00bc14a87a716ba1d2c53285df8d86192c60244259816177a0a2c7e9084a145c0a24c0f88862892506c1c7045a2ad413a8a0c981b1fdc3c94b8380562e0a605c02b005215a2382c49b0e0930263b887a70da61e3a603cb6d1725301638f85850ebd300e14b8c0192fa00325fec47d0bb1177e14a84830bbd1f5e0a38bfd0fae00325ffc7e70b8d2ff60a38aaa83671fa40d982bc961f2c3c1184bfb829a03aa56cc51115b12c8e07c80e7139d182e0e1860a917f22fc2184b078c96079a56cc345152d273e4b2834509ed2596583802084b72c8c4b2825a889b091422642498bd209244e787c882cf059c56c4911845a24425ecc2330386083a58dc5d10b9a2c6c2988bd897f312044024635952e0534075834709e6066c2b641af8c1a18d40d7445f803e117a5fbc21d044206540a84bf582e609c23ecc7d90df9020e1dd8b8f01052fce14289d497e31c6c3c88793020e2dba5f7c42702d12fb61d5876a97d71bdc5c94ae98e4a1ecc0838ae897d3235c3d54be792562dc2041c3c701052f961cd856a970f2e1c3b14be3922a2f8617987708a5714ac3d54bdd8496080c5edc21b03160af255ecabd0f5d2f2e3d7871389821c4a5d6cb6d0b712e363b884030f012dd65d6874a8a7314e42e64b0d8ba22c344608b1a96ab21d43af4b0d90ea1d8a570c73d0f2a1e1c5e587f291771e3c3d587af161a22ea532c8db0e3d25de2a385da88bb085c27b42e797561732169c07f0445053e1cb839b097d020e0a783bb07920b4c57085c301050b465aa87b681070f041dd8bdb12ee2d74172801f171a0b8c26c80fb09aa0b4416982e70792053c04182db16f200343d68a65043a01fc22e4a65947e08942db86fb06221a2c31481c114c925de1dd82e309b21354172801f17b62e3404180fb079225dc0064b558f662f645aa445d843a2534216845d16e925de2ee85db090225dc2b44bdb89a20b8a5ecc2810ec12d5e5ab879697972f2c3c34bd3847a2572558c7b90ec62ac43914bbf829a088a5c6c3bb171915463af82810aa12ec6079810f16e92e361b9814f01060b4c1e4865709820b94171801d09aa1364268800d152e2ec41258b8c9763086c0738ab2971b2de45ad87a70f5a1eac38f875f0f522db429481ad171a2f4a5bacb75005d2b8654b800c829f2ec40a74abd91ba1542137ca3f04dd053e1dd814e8f77071c55e426f8e96248c39b426d840e16aa0a7c14f05c6134426c84d504de1ebc57f8bdd17b61d2a0a7c2e309a2136426a82e504de130400f82d304da080c3d7814f03ae03e407384f70e271d2c1428550829f2d6c112814f16f21eec5d585b70df61bd435e881f0f9a1c4a0a7c203177e13dc1e4814f014909b600f801d04da2d6c5ec80f901ce13dc3d787bb0aa22b841428bd497bf23d447f4bdd95fe1d4c3da87bf0e4e1cfc5da81070a621f340f788d297b70f1439e87390e22041c29881f7050a234c3e64abd83ee2af25ecc3c9156509be1378bb187760dcc2e1426f877609ba50aca1b0ebd0ca613a876084df020c16d82e505c60b4c00e801f0652135426c83c1176221342ee85db04de120c50a80d905812ec65eb8bb116b61e043d68b890df61a2c371878e97632f5c00f8b5b07922ec407c80e709ee2b843d64bd78f02110c3d64bd38dae15d24d4c9a90eda0ffc3be4bc7978e1e5a5e5c4430f7d2ec600e8ab304da080c0524b01960218b22c2c1070b092e262dc8b950e5624343a148b1972a2f2c39547bb971222c43dd45398ba22ec429c8bd293ab27543aa4bd58ea6110c3a34bd38e9a09ec3b04bd1918e1e4a0afc57b02be15ca5e7c71b0f2a2ac43ad4bcd8e922f1c47c4a6594ca1cc25e5c23d0e8527ee3a4875b04ea27ea223c7830efa111c3b54bc992ee1fb25e3c4430ef92f162ba8b7b96f61c7a5e1c02f12ea00325e0c2750eb12efe278819709ed2ef63e6874a97772eec29886f30ea12eee379874c97730a043a14145828a13da57fc1c115fd2ede17b83de976b0a143a94bb3850a1d2a3ddc7530f6a1eec29c87cc91bb23743a54bb18e9e09ec3b14baf889e0dca5d6c2750ebd2eae5d585310a561ec25d5c7b30a721ee25d4c8d90ead2e9e10181d8974b051c27b4ba396b2051c27984f7068e15b25d0c0c7005d2e7e4238b34884310842eb84f0973b1e2c3a08a2d0ed12e6e05380a903b90a8e01582a2973301643a44b97833a17625cac233045a1cb25c9c74b0c5a1d7a4edc19d13b52e4607a800c81070eec0414ae1971a19743a5875f0f562b8438f4b8d96f22e32151c02d0545020e0418b8f878e0dca5c6c6f70b6a1eb25c5ca9503b92e263dd87b5136e1c9a54cca990f12168c39f4a998b42167c39847138e9a2a6438949dd93ba1d024fdc9fb0e352e1e3ad87570ec228c43b24b858386089c1084b83805a0a6a3ecc8250fb12e060778a3f964a1eb23ecc7710f521c7c4de87aa806f00dc00641ff83fe27a2193c4d3147d0c7608387d88107020c3f642e7864e0db4173426d803a007c13642d1863a0b441714b7f8ebe08f439b4b7d87d20c2a5bdc1ad0ebd07fe4d381fe96f31bb43d640838776020a5bac14901d511ee14c802e8107020c23d800b04e6130416982e3152e0c745bc80c7005e0a5c2688b7496f3)))) (q (q (ReplayFast.packedGroup 6 0x2e3a0d5c1ab0ebd263e2b389d90fe506ae0d587aa925314a43c2453f8b462b8a0d5c5a30355009e29f80269227127c48949058b3e2b322e0c5c1129d0c76262831c890f155c5fe8a7110ba17642438855097e00bc0ca84f916b20dac16a4157838e055a1bfc5a306fd22fe2cf8c0e911b172c58647fb8b321fea365c1ed0d9522262d1868e90e70fe4439435b87ea0d6a3a1c3ff145d1cae17c89de8dc70a345ed46d3829a2ca22e0c5c113951b1e00f8b1e8d1311143444317898e0c5a309c5a31411182e1468bdc889b16842264105893604122b7c40114d914862cf8b0888df10d457e43b387ea1b4a1c4c55f18050cae1fc8b20861b082c5f942d1872e2df2159c177131d0a8e23780cf0929042608484a8813314ec0868b6e80cb0a8c04c8b0f00c90a8e159809900ca275c61441b3915a1e3a099c77d115a1d62098c7950eca2d7c349412f86d61482032c12f00c9046660d874080cb026403285a70b52170c2e38177078e0f0408c829f0a4217cc1ba8371117e00ac1868131105a08145484131840e2a42097c09902320acc032812f10ce308c09885a70812224c55e4131969e0b42097c2b3013201940978be70fd2098c0b8817508a220ac10381b3054604c2097c2b31851046604c8065025e2b0428785c50fd224f41c4816f0b1a152c2ca8173111e16a42d38209065604cc0a281188713114422987e9109617140b781b4825f0f0409741b58b2a1b1c1d9412f813224f457f82b3111e01943058bf3127a04bc494888f036a271a097c5c30b8e212c28c83c7013616a42d382e508620b64206888907220e24097832e836b24ac447843308a61fa442581b50b8a1634363822502e6149c2b7819b026207ac30987330e5a1d0423686928c27306c2e787090c06184a305c7470e921d0c3aa846d12090ace04c80650b52182c1598b0f04062852159c09900ca169c30583c10bb217740ce82730566275c2ae829b018630d4219845108a60ed44e4822512562bfc20689c3111a1d1c371872a938724ac57f888d13861b8c007872c911b223439949c38efa1d6439889c5108e1592159c09900ca169c30583c10b5217742ec8a1515ea081c44c82b3071e005420685c7065e0f1c5d7460b8132223c49e887d010e01942d481eb0bba09cc57f8a1d12562d7455a8a9f0c16270c3ad4a9f953e1cca305cb5d044e182c31b8a08956b1df44e18730943b1d1c3a4874311521caa4e1ca1d0ac922f602c877c90a3214426384c30e4921463bb84c50e2d20ce47c886111911b8e02581f1106518764688564801f0fcc06b805903ea22b432186491046187434d86e300d60f8c16d800f117906ae11381c307e6035c02581fb109e2824347827904ee18dc31e863910da1acc32e885105621f240d589c2941b07b40e18b8913e21bec2358b3c938f1df43ac878b0e6209ec4e389a710bd246e2cf891b1711193642388ac82af2ad437a864d045a09d4506820f0066055a456c1c703ea22b24c1c2f3160d02663d68099187217741398c2f03d6080c1038b5b0f022db43a58aff0dd21bec30186450f4e260c08387110466184a61ccc390f5930ee38085f9064530e65ad8b6d172630de38085f90ebe0c8c3a54c338eb22f0461b49278c5a1c042fc892681330f0404c4bcb82e6008204cc7ad16da30cc5e540518072026402847fb8ff6076261bc1f50c652f2e3a58b5b0f5a2f2c3d74c33985e080c1038b72985b0ddc6164c2f80ca16a2616c36f0b29309e263871e917722e43d7406587760192446c7490efa213c3ad4065985a22ec2ee827300ca1cdc3a58781109e1d7a032c06509b20f041038c2e80cb019445d8c33111a28542ee85d9033a0a6c0618c27186b17642e184ed0861309e03288bb1866223450a8453139208943a587ab0f4e1d7c5c7c2fb0e3d0cb62d2832c911b30cc26d88bb00ca17742ec8263113222344eb829515ea0e541c78c270fd217040b88c350b4a00545c7832c986b03641624c33985a019445d84d5010e223c618c209185f10342d54c2d80ca22ec49e8b0f18462852613c5dd0b860a7c6134c2b88a21fa450f81750b8922ee1e088ba85470b1415180bf10a922ee45d84d90f4e26a43a587710f5e1e3c142887298531d7c3a587370f5e1e0413d884e92531cdc3d789291245309650583ce91772f9c03284c1184a13641e087a7127a2c3c45d4c25984a1e9a613cb77117d30960328c2307822d3a611c263040609844318c218fd2075e0ba81d6969f1d2c3af871f0f5e2d840e3810703e6235249ecb4f0fd22cc2032c0650f4d1eee49e87ba8d971b2c54349e193c221aa1e2c3c50e6d307e3df85310f85306660c87aa983b0ddc2924c1b8f1629143cc4c198a621eba50ac5dd0bb22e0c57a406587760f04032491182da05bc0ee48cd919a16d23ddc71912221d62032c7ad0e961eec0328b7916ba2d6c3c081c7181d019660c87bb0982285426c89a916b61ebc3b887ab0f022db43c782f307561f745c986fb0d1619dc34b83d3063201941f14a158e961eec60c87af0f561c7c50a87dd8bba176414982950fb9306660b874a92a31eac3d48b6d0f1e25445724c178f0230565b0878f07e61bcc532c7090d2e231a3ddc7a714ca21f43d784d50782135c3b8874b0e3e1e3c17982850f752c1e08388cb00b207dc583869c97971d7c5b08b0090e7) (q (ReplayFast.packedGroup 6 0x1ebc5b083de923b12ec53584b6873312e41cc84ba9237159c3c748fb8382262a478ca5f0eb5234e46987708d731e3c3b887a70d721c7a10aca95042a0acc1b584308103087410d807d0102059c55948d3984e1e9a43fc5d110fe16da461c2090b5122fe56887ae91771fac11148a18f161e642b387408fd70f240a487ea911f027c162453f838214fa43dc1c10e6d214600e801b0a491f5e147828d005d1c162ca858b032206ea378cb5b17590db63af844306da1bec34588c30e6d0db6486873686670704524433186660cc41b683b48ba730143a5428797760a1c5dc85d28d9f07d43ac450d8d9e143235fc8510f661c8426487728cb3224c3d587a90ee21c7c460870314b118d60f681f30e21182e2e483790fc917060f688a0804b0f0401245bf82e603ea2b4c17501f5147e204847b89b2169a138c17704e1087e10f8ba4804b00943c7442591a6173a032c9f70b71018e5058998804b00940328063084a1854125847b0522054c0b3821a88f71e0421280250406019412581d9007e018c4478b5b07e611ec3d6844307a61a1c40f8c11117511ee1258615033204a407c85130fad1096031806508f60094031888f0f021eb422187370f5e0d2623687f28253135c41d4063804a019403186150496080c1a482910b52182c15e812914a10d263d3802500c6308c3c083f30406019412581d9007e2d6c1a4844307a61a1c40f87af183222e21a4c02500c6308c3d64063804a01941a480630522177421285db090215a40c8837f0f022de414885dd08c22d742df87390a3e1ed22dfc92b0b822b8410385be8b830a4415e82c3049e036228fc1c1117d0dfe14880f78b822bba031c3491256018c5bc87810f5a110c2da86f5103e03dc3d740638f02009403283490f5e2bbc219892b0b8209cc23683f30a3e0dfc031870886ff11b4480851e869301941a4802513ae1e043d687af0f4e1eac23684430a6222e439b81c106fd03de23682e6804b1e3c3c080f700ca11ec01280f7127a045e1f9875f0f5e1eb45b0887a81ef1e043d580f7022e019401286350f4e2d6c2dfc71f0f5a1ea418e844317bd0cfe3b180d7156103de012878101ee0cfc59940f7804a081408b8065067e2d9c0ec80f70d7d0cfe08b8065004a18d45ad840f044a2de43d3875f0f561eb43d483f3088616fc48e86fd104a183c382833f070623f231ac2570b8a171c14f87e9185605ac5558ab281eb001c22987e901ea2aca28fc46d0a3d15463d387ab0f5e1c7c26285508a3f2eac2e9411780ca009408b87ed033305340cc8b530a9200bc03f822115b22a520ccc54b02962d4a08bc0650692019401287ed029a23c4378863501d6196408b81990336147a32cc78109f62d9c102822503b600fc32c87ac8de3019401287ed11e22d6c0a680f301ea2c8c4b284fb183a0dac40885270de210c403f8a55128a08943d685b70dea207c45d48f1829a001c12b8a9b1666088403e87d115662e8c591487b888623f235fc05117ed1ae61798b0a8c27167c30944298d72231210fc429043d08e62618238891f10cc15582af044a123c43d85c882d305a40a84575847625ea0d2c27d034a0aba17cc3ab05f111ae2368b1285f32a142bd42f789060a642ee42b18aea198415840258e6e1afc01287810f5e1e9c3af8b6118320bdc3848b1285ef1e3c1f987a70c8a1a5c1ef82f905ee11aa454c0d3092911ae0e0828103da240a012c0250f021e3c3af846b0e6d200e29483ab1462130c478446b9152263c1398b1c804b1cdc35f80250f5a1ebc3c084430f4e1e3c3af8c19121a21fc45c40258f5a1afc4958065081e1e043c7875f16da1eac1f9823d06921bb43d48a75123a1bec0128658869323ec1a440258f561ea45e986fd0dfe209430786b3054600921a4c807071200bc1a4808114a50e2603f81c5977e1fb2012c6970f4e2d7419f8629004a11ac0e288028693157c0a58389069213e247dc3470aba20443f6480387be00c4510433f8f561ea43768803067e1c1222fc45f18391afe03286bf11db133c22884530fca212c2e246bf8e6e1eb43c086bf0f5e1d7c5b08b6d145920ce2e885cd04e6149c4be47fb8efa1d643c4878b10ee21fc48646bf80ca11ee49f8bf908f6120c017447b927e11ec2ee4157838e2632032c15700ca1afa377c10703ee016437740658e6e1d2c0328c170f5d019603284810906080c01782930bb606441618b4105791afe3a5878100ca118435f878e8f8f081426c85a88d7f1d7c1f98689918e233c456461390461bdc2c088fb0ff50e961f984430b3e18b406b83a48843081c51341ab8c261d7a0abc06513961e9c0d584210e96165c0ab81ab0d7e118434487990f2a1e5c29888ed17991a2634487808d7f07343e384d50d7e03ba3e3c88f08c226a43d68b6d181208cc4aa85b88d7f081c0dc86c90916031c4ac46898f5a2db441941ab82ae073461441578902120c0d581568843275c5ae41ab805e0a4c2ed855f16b9055e3c081570f1e06ac3a541578f02120c240846108421d2c0178b450f5a055c3c743598b261afc2c64157888607345ca83f304e6127c24e859b0b2e2d743af8b5903da283427d8689123629043e3835902ad10865ae85471582143c21085da939701943c7874b0f0211840e185a30622272a4ecc29315ed272e2c08b4c938f0a4c5a249c3844e) (ReplayFast.packedGroup 6 0x52401480c7177e15ac1698a2b0a55052601781490446087c0ce84d1061625d20d0c6f5032f207c5aa419389160c1c48e416982d2088a0c8c191031a12e20b9c193032e12e2098c05b004a053c016802b0fda10b455b40f38e121914075c73701ab15943c740a591461df2040c78b11921e6203ec78110f606aa02dc02501d6132c04087ed0016226c02d802b0a9e221444384b7140a0a842c982b5081a16ba02dc07d004a03ac26587ed1136002c476808104e6082c10f828f00fe0f0409880d5061602940798a9504a608541a883b10376016c25a858e80b708940e680dd0972149c02d40f3800e08840738ab3003a2e6c16c40a5800e081407980a481ab073406e84cb041612dc40784bb0a4e03a41108225152a0d4402dc7af0b9e1c24383870d0e1e1a5c37b86b30bf21bc45b287970f121c9c3b38af1033203541ef81f30556016c0d081a70492180417a85e282631fb404080eb11da0094265821f051e0f0403f807d02e608840748130833309343c44131899612e429384bb05d20c44098417392be0b640a2c01d0db901f63f680eb11da0094265808104e606642a2820d029a25cc09a84b905d213cc03e821f01fa13ec110828f044a0f043d78a9902e61fec0a283f1046e07ac12685b510fe1c042fc846d091a0ab43ad424d87e61e5a0a2c14516c221fa0a2c1450f2d05ce54c8bc702e61e241f9814482e711b443f414596ca1cfc3b383df119e2a1a098c9650ebd03ae07580250fda04c41e08217026b0d1c09a41439532277a09ac559102104c63f6813115de109c0764131810203ac08cc02d00560a82076c4510fd21f940a1822081d704d45ad80eb0f5e1eb41e0895081d7009407684d109a61fb40058007010205341e0856900fe088436984b101d605cc07d8215139d03b604087ed026a09cc012821f051e01fc1e085a903d603b412684b9021e03a41108b5b16f21eb411285b702621bd4380881f0bf20cfc501876913761ca2076c025043e01fc1478273029a08840768b77056613da076c225029a00942d481eb0b4e0fc41e08345152a1b4c293814505d212d4075851501da11ac08b84430231051625d880f01fa05142e787090c8a21ec0f0421f923a215440584b8826b020401283c90fda002c1e08135049a087c268830b178612fc03f80e904421f9422885f30861087e04080250fda04d412684b910aa0a3c03f821e849b06742b5421f804a02043f683c104e603f408780e90442089412b821f028b1f043b4874105c61ca209acb19028a05342e487e1044102061e0808111da0f2401284cb026a00ac016854f0732221c25b8305071600344a6824d0b260ae42d4424d844a0ba43d789a902f61bc437d869712a905ee5b287970ece2afc1ef41358792009426581350fda226c017807f043a16a415d8b10826b0f2401284cb0fda226c169802f0a8a01fc10e8135003a02a416c413580c21fe2040c3c1004a020407b8135049a05ec10b424d849a020407b8216849b04d4012808101ee117c1c441358102009409a87eb15de085a09ac08115de0f2401283c70ab6003428e825b09a2272c16984b50ad606445e481971176086c217824b165a093418f80fb040e04d212dc08115de156c28e83c707920edc185898a822f2d943cb85670e7d02061e0825b005a00ac012808109a20c04443838f022e1fb4005880f06e62a3a08bc25b004a00b4015808109a2221c1c78559073203f418083c9078e00344078a8f05b60b941ba83430cae169c1f88b57022e1e021a1c7af043f1cdc0e0821e85c706b4365421f8ebe2d8431a88d48103096c012808102f621c410bcb5b13bd05ee31d821f08bd02061e3808116b6009412d87eb13bd0206012825b0fd60f2400682e3068628141c8860b086205ec12b8b33010105ee0bd84d30966085a0bdc39901fa043c2d481eb0f5e0a7c32c89dd02f62d840e088d486870f240068025101e0d0c12b80808687096c1e48025001a2634407834309620e5421882178b8e096410b8ac88687096c1e48025001a12fc4a687e506860e741b885c2931b00941e4825b001a203c3f584b70a4e1ebc32cc75f16c219623f5c3c90ab20f1c600425b84b61fac22f8b5b131a277e3d789510f591fee3fd8730931b00941c4c389146a00ba3f5c25b079200942ad898d09a216a44e582ff001a0b4c2b58bc911761fac03e821b03aa2fd24e5c4bb096e066c2b5498d931a0f1c185498d876e096c2ad851d07920f1c4c5c025001a0b8c295856b11761fac5e4807d085e086c1bc8bca8ab70f240128389078e00342ad897c8ad30c2c5e1855b8ab600ba12dc87104b5114e140842484b7114c01283c904b615a426883c7001a0b4c2b587eb1792086c12c8a9b01f50b4e25c811301d20b4c0174569804a096c1e48453076e0f1c18582e3001a14ac2b588bb0fd62f24217860b153615a2295c4bf178603a4169445d8f5214ac3d7445390e2117210fc4510fca1fa422987d1028e087a22ec02509a60f2412d83c7001a203c08782e90972149c2b580290fd62ec410d82250622259428a4119823207043a0845d0e65046608c845d104e1cca4b2c78f08ba1eba28ac7590eb61da4396846d0acd11ae3be878b08bb11b423543258b5a0c9409a425b84b614541a285c908ba10c24acc5170b9121c65f787e888d721c423549558f1e))) (q (ReplayFast.packedGroup 6 0x8840b2811c83cf169c1f881e70dfd11ee3d7800f0f3511ce45582050b62172c1c384730816214a239c4cb1032019c45582050b62172c1c383bb084d11c61128142884f1d7c3b8879b01ae1014241433590ae2b0a11bc6f90e1a079e359816d892a035c3af41218f2e10e43c6406782a610cc265881908e22cc4033800f1156169c42481eb134a0fc4090800f0dd5048639387670f461de43cb80d7085a004402c8a1280cf10cc2388b3109962064033823703d605b4393876707721f0c06b828116ca1e5c55683fb00b2217c32d86170e120abc03586450242079a0b6c471087205b4265881907761e943c6875d03ab0fec239416d877211c2033c4cb103210cc2388b3107e2101c20581d502da0cd420583f1079a11ec3b4872911161dec21381f501ae004403586170fa622b43aa806703b911ee21c847b07761d7223dc40707e21e3c239c87708da299219ac7270ece1f0c5b287970ef22c5c06b81f500220164556892e82db11c4203840b09960ef44ce8ac701ca05b40ba83351129075611284cb0b52075426585a903d611c440c843316620eec4fa8407091210e43d2847b08e512263b387c30f2e2c5c349447387e224dc3d2878d0eba1c7402c8011155a035c497447188e20e1c49e83e288e310cc0078b31023d065e1c3885307e224f426588190ebe1e6c06b87af08ce12540cb86aa870f132c40c8387023e12243d784cb10321d7c0fa811f16b61e0414080d708020d74561879a86bb1c1c386870f0dee1acc2fc8ab90b6a125424c82af06ba2b2c233847108e61804562871c89131d9c3c487c30f46035c200848388ce240456143878996206409884890f5a1d2c5ad8483070e1da2241cb5b09061d7a244c4cb103204c45ea87ad088612243ac865d045a1bdc3784489888630ca0c9c4cf04ae17144258b9b013a064a241c1f5124d1206139821b061b27541868bb888ff01643c6447d94b61eb223dc2810eb911ae46f875a83230644448445f89ae2082123c5b50b720d5c045824680ff21d4140807f0e1110ee3e68bb90b9d10c626b89a4885b01641fd8a66884f0f3402c888a85db0bb417885e6884710ec45443e38f0210d43cd411f823e1e8c21a8788877f1cdc3cd843514590ed6244800f09150e9e1bb845a873b0f4c08f84350f450e461de83be839f080c4bc411d8376062c0c7821a815f09842e24067807e02bc0338a1114cd02be3d283bb00b5024611e85a10502243404887010c0619142fc81cf023a28ca056c0af015a078a099c1330f0d0c7e098874a85c7140c282860485a7141c51e41ab9102078207ac3f1132626a2007c3c105a606ac07a83bb0262009418f85dd0bb209cc1c887ed17ae13442d481eb0a9a1d7c12d8b5b001e0b8c60387010bf218cc3a5400f8a9a1e042688993101e0c84007874a87230eec09882d3063e17740d580250bb215343a581c704e60e421ccc4d310cd0b8e3a9827505c504ce3dd8788825f2e6c55940f587820b4c09983bb004a0c7c2ec855710b6177448b83c707920034407812f08a203d45d783b5151e0e6207ac7e904ce03d21ccc3bb004a0b4c0d583c9078e0034099880f18610e463af840d0b4e16ac26981eb0f560e443c742d38776009418f885b05a600ba099c3bb02620ba418f88990bba00942ec855710260f0425785a707e2216c1e3830b02660c8413989170e96003c219812f8b86171c0978b76801f16a40f581c7001e24ac3e387ab0f1e1d7c1c8c71f173e1fda007c00f0ebd0e3e3308b34801f003c3c741338efa1d1c45e8a6302650e2634d83e2870f30ec31643738f6a23e439c43718eb2271439843478a5e265a1a1c2750e9d0b4e18f83bb05a6009219fc6f70c5a2bb43b14327874e0be2191cafb16910c7e2408483005e0eec18f818100490c7e1dd847d06220eec23e813108c20c1e3a5878f0d121d7a182cbed0f0d05de2e381770b850bde3d5871f16f61b843af40d581aa1cda17ac0d703ea29ca066c0cd12f503565ba80d482ef0a7c503412f82ee04ba172c7570dce1c5a171c7970e4e1d4c0d688ad05b3211c4fe42d38ac6176212dc7bf04b61d9215dc9c10ee106ce191865f0c8a06ca146c40b1085096e3ca8751049b193419142498aba201a10bc40b08f501962d08064842b0bcc46541c585e6041c0fb805915b62c2a0d5c483070d05ce3a48a5f0e8d04d647887588263016c17b813080fb01f439b413180b604c42408025005e158c49d4131804a016c098885b005d04c614b85e0822f2dec15540ed90b6201a03fc6450b81016e02d8461004a04c403f84cb11da052440c8a9901da11fc06387ed12d20b4c11285271142045c5b68142822f045c3c440ed804a016c03f84cb029203b444d802e81db009403f84cb02e501fe02d80ed00fe031c0e28134828723bc2e6413580b603b423f80c700fe04c407b87cf028503b602d802501da0f1c1e483c1001a04d4245419382ce08820bdc115029d03b6098805b004a05ec07b8aef051a108c0178be501da0e5c193814882f70f0410b417380b6052410f802f02e621940c9413180b611840128131099623b40a487ed113600bc23f807f018e25a411182d3044a03a429384bb05d205ec3d741998d2a0f7a0bdc5cd0e0e1bdc378819902f5069e140876682930e5c1cd84b68263016c012813107921fb400583c1085a) (q (ReplayFast.packedGroup 6 0x2043a0425f8a1e097c3d6428f9002236a12fc5470a8a143c4b384ed0a961524017825f018613bc3d3828f04420a72147c0bf0b0609cc14782c507862bfc3a584930df619140f587f5040e1c7a249c4fb15be1cda1e1c583017e29fa12fc52705662ddc11283c304aa097c14e43c3947e09cc3d686eb117d08e6279839509ed067611c802d0296086c0ce83c307820dae27984f906d60d2a11cc47d047205343e242398436088411c80c3090a00ba23ec6150496080c0b381d904420ee4028445991f621d220cc5d90bb624fc5d043bf8fca115426743ad93560caa1bec7a70f5e1eac42c877083af075c25743538d5e1ab434586f708fa2bac52e42a38f561c3435982a191b21dc211cc2210436030c15040b98eae1d0c3b040478546124403b837d0d01004e02381310866116401c823901720efc22d84d7023610cc098845900720bd4009806b945a1cca009c13108b200e40fa83110ae210cc2b787350586016421680d70e821a5434e86970b4e1a7c30f86af081a01ac249830f0832004c39d85ff0d0a105c1a9833b075915be21987f28833143c2a385c50b160ec43f242f58eb61fcc3964047826210cc22c8039047202e41df845b09ae046c10587310eb21dfc3be81ed03820c4445e88c701ae1a5434e86970b4e1a7c30f864b0d5e103417a806b008e293c0c38493061e010400985fd0c42183403b837d0831116e26b85a707e2021c3af8aa717390efe3c080b9047204c422c80390866116c28f856f077e1cb22b7c7ab1332208c3568a2d1751116e3c080b9047204c422c803908660c4422d45618c861a545db890288b7116c3998a2d0eb512ce14f85c488b7263c47e872c864f217419343d190ba201c193c5dd165e24e2189c55f1301057636d8490817308e40988459007210cc23080b90e621d643bf846508ce11a4231878b0efa17642ee88070a3e021c42e84850a4e09cc3b587870f061e1426185e10d621adc41285f9064e08ec4b640b988c208e40988459007210cc22d85d90bba149c0ce8273053200bc1bd8561100a1574368851f0ba60c4c34888231052187c2fc86ad07a2168c25985e903ea15bc06b80b9055e25b424c81a502ba15d22f4c5a30ec21d8c24d81c100c512ce3d987b90382292a1e8c73d0e5a1784397431393321ce439e87350e5a1cbc39d84c3075611a40fa84b30d5e1ac430d86bd104a23a419380d100920c4c1e845e1875612ca2e9c51f1719116e098858e847304c422c803908661e041038251129e0ddc4a9883d08b609cc14880a3058a067c0dc85d30bc21e9439a858f0f4214c42e8870b104a08e43b789490fe61e322f0c13108b2253c1bb825112a60a442c787810262116401c883d129e0ddc128895304e60a44103845b01460b140dc85d30bc21a2c5a387368bc31c243d78c190ba9174e3ce87390f6e119c2e88347868e1c222e4c4671609111e3db87690e5216143aa439d8d2e1a2c4d4839d088d1486290886114b517062cf840314b60f3c225804900861f522dbc14d044116be21c8a0f129505ee0bd802e81f305d407c41d38aae074c57945798db615e22c7c9bf0f5d15f618284908ad70a3c10d420189a608042d440818f3217ec0404569930a0c44183456784060c1a047c4670d520624047408d8392072c2f5833d0119156e3b4800f0eb9074e0e984f8831317340c485d08a9f134c491452b875610e446645158c8a174a27fc9290f0d113e5c185db0736177212bc3fb11f9039e3d986650ee500e612b85c70072039c007844f00b500e612b85c50b8e0ddc003816b139200844b180390d8d05ae00d80a714ed039e12b85c50b8e0ddc53c816b025a008409780a701ce29da275c97f06610b5e4ce82d709750a4e10180af04c2218c14982bf0bba028c0604293852a0a4c53d82c502e206f2259c0d7080a1262258c46713d112be13385c4895b10d4413448d924a12b21c3ca6f08ea206a1b1c47512110d1e3458b468587016455f89cc8577135c4174215820e07bc02c82150427233c5694179870e04f610288aa81a7218c05780cb853e0e9a036c9d30ee20eac1c184870f520e6438f8435171a15c4449806d0cea1ab436b831b05761264246834705be11a423280d30fb501b64e9877107560e0c24387a907321c7c21a8b8d0ae2224c25283dd0c9e1a7c29e84af08c211a4232806d0962126406580d70ebe080c514874b027a19dc36c848d068e1f6c19c82df09fe0d8a09ec571063627ac16f866f0ce617a42f781550a0204f40bc852f037a13ac27482c3082a166c139821289631abc3588677104a0c6c4f5848d05be19c2036c9d30ee20e6438f8011086a2e34069804909321abc30d806c895f00441d584351382105c35786b106720cec30d8677104a27ac337848d0bd2034c024806d83ee01b2246c5010af90e0e21a89d3171a0e642b88893094a0f743b887af0e3e0eac233801113821abc35686ab0cee1a7c40f831b0632105c16f82dd07020bf4337867f11820d020cbc067032d097658a84ba80030004019825d08360e0c1a0448b93621c32244c9d9090a2a22239c3f908da24220f3caa910d5047608e8461122e11cc3d7411d88e61ebc007879b0996206403388ab03ce169c1f8854d040a252c27d858d0b160e7c24886ad0d3e0472241c78102cb26943c7411d8b72089420d806f1726) (ReplayFast.packedGroup 6 0xa143fb405380a6020459885a90152212c2e382650411014e054884b0102171c13284cf0b4e2cc411280530812102c050863700f902863e980d480a702a442580810b8e099426780cf061a0a7428785a70b5207ac5988aff0142026c11280f5081a05ac5ae8885022200bc03e86370fa6078c0f0805301fa03241f484ba82d7015457f859d0c7e01f207ac0a9109602042e38265099e033c2d383f1077610c44c28306819f169c1f88081099e02a442585c704ca003c04380ce81471ccc4c486890e590206054851b025a02042c180a3010e176c2ec826b0b520ad40c783b50376004c22740a3810202a428d812d0fd2028c07a8013037215a207ac0a90a1e146c09680f502d610cc43d82ae81eb02a428d87e9014604b40408583109610cc455819701ea05cc0dd818f03162a0c5f3417383d6261415a80f70f1e1ebc57f88c70d2a1a74411864b0e6e232460981aa814702a404085890b06212c051809d0a3604b43f4850f0866146441f85a90b4e05ac0b9812903620ad407b82c1112e09a416884b685832bfc157c7810e6e2d7402a806284d3225c1a78309005e03241f584b682e705ac054851b025a1fa4219826902d6230a040c0a90a3604b43f4843302d60204009812902e615a4134c58f08b505ce054850f0a361fa40968081002605ac2d48aff0252169c1f881eb00aa10cc27d808704d20aa413585270a9a2d742c0859d0c0e18a432186950caa183c351817308c20fbc2ee827303c61d7c606847f1732139c20a8b8482e704d40b98bd1116a13a444f847e84d7176c06385d8810305ac2d480a90102021c134826b055300bc1da85550bb109ae42580a30566082414a82c084d31b2440240818152143c040816b0a3604b442580a30fd20acc2d48209058209cc43d87af16ba01542c087071822163c2ea419b818e176a040c16b0b52169c054884b0146146c09687e9056610cc10482c104e6020420480870336149c3d787810e6e163c2ea81b58fde26620cdc88506b102061f8840d0102164c19084cc810309cc293854d130a020407985d482d7169c2d481eb0152146c09687e90a1e0acc42588190072054c0cd808702d5066e219819702d610240cd8427038e1d520cdcb5d061a01542ce864b088e066c23385ff0f39066e5ae80550b3a192c22386290e120c3460885d482d70f2c0b5416f8a2a1e9a054c5c30b8a02a42d485a70336008450f882b02de16540da840b064217a401287ed101e08220cdc5a90152007c616845506de0ae4382801302a609aa0c6c19b031a163204bc3770566025a070c49f0b020384255425d84ba12da11bc27b0962269c4fe413b8bee1782066c0d703ea12ba02fc46311f9015e24a80cd092101564958b5b00ae017c11b80550ee21e9c3af80390e961f1c38f8b7b16ea0b64602405f80ae01543b8892b16b600e402f87af001e04ea02fc78100aa1dc449580570ebe08dc2b884d105861e3c20483031086005402f420196c20c1a0c2c5c7074e171209dc99313a60fc4067c6d1060d029e13484b280af24ac5ad82370ae201e42a580570f5d01e6130866d014e272202bc92b16b601543b885ef00721f1c389881880ab1e0402a878f07ea0c3c49582370ae2015c3d7800f0f361b441f183ab0e8612443d386af0d5a1ac41cc86970d3e209438f889307be105c174833700f21d7c49085d309f6149c26f84f10f5101e65ad892b007208dc2b8854b015e145c0e9405796b61e04100892b0072015c46e875f046e01543c783f508f21d2c5b083ab10be0abc38487070e161c343878441088a1a5c32788250d6617e41758497019e2a1403c822905521f6c29b848e80f31664108820f030a01e431286270bd604ec2f6420192562d6c01c805711ba08dc02a878f081e29a438686b307c628da02bc78100aa1e3c1fa892b16b600e43a5823700ae1e6c23a83630f4e0804198871e80db0c3c2064057804a098c4eb820109f61ea42b7871e80ab0c3c4958b5b046e15c43c0805500da080c130805707061e6c1318c210b8d01b611b878100aa1ebc3af892b16b600e43a583ab07fe01b4176c3c10f350abe24589e880db12c423384350915015e012858f07c60df202ac781046e2d6c49584eb00ae1e9c3af830f171a003c3cd803916ea1e0421a805480af003c036879a80ab07d411b84c30f0224ac5ad80390e9616642cb83ab01ae178435786b70c8a19dc35e85f9116a078415782ad034a015c02a810b04560bb425383150a660b7c54244eb846e15c4244854a87df1ccc4c4846d001e1d02198c05903ee231c467895a80bf13ac19883ef0056017a276c4c909d917fe3fa871c8bfb035c3ab45fb818e0ed211bc2370f5517be101890e8acf1d9455289e8846f1e045ad892b127a08dc26a883f0f1e1b441f980390ace16a211bc78112562d6c49e83e300721dc41ff85ef010e1ebc2c782371032161e10182610b8a09844258587111e07622f7c40d0ee22d6c49588530f4e00e43a5893d0f3616642cb8153109a1c7c3af8c050c8a0714384878f1586021c3d745e98b8626b42e245d3899229622bac4fb09d115be57287031379152e0078b5b01a624aa2a4c5dd0bb6302c1cdc39b07690afe467842c837b0afc162818f0379029e0538ba689db2964381890a895f288c2f044938d4a194a1c4c3890d050f0e005899c8103))))) (q (q (q (ReplayFast.packedGroup 6 0x1e3c4d28054833f140c3d4405b8dda067c265805b0f0200940fe879a80b7016c0e685b1068606e43cd43438b421bb40cf84d50ee2132c1c5826683fb1bb40cf84d50ee2016c1fa83ff1431067e02d83f5039a067c00781fd0f360fac1f784510f1d06e60078b80833f16c402d81cd1701016e0cf87af08b61e3c0dc875f06861e6c1dc805a8373067c3d7845b0f1e1bb426b84fb037220542ca89a507e20e7c3c0805b08861e6c23389f0833f1bb40cf81290ebd067e007879b0dda135c11981c304160d0c0cf878e868707ec229419f801e1e6c2d0881d0dea199c37d84390dda13ec2318629082e2d74270854d14ae163407e819f06861b2a22dc46d050a187437944538dda135c1f784518ee2101450c89a50f01109e42486ec87df1bb44248781080228621f5c4390e6e08cc0e18b250dda0e2c3b88849148a1e021c5c1c30f521e9c1958a010d2907f6376804d0f5a1c7c1c587370f1e070c11984cb134a1e0422181fd0c7a20a44cc438b87ba1e3c15c88ab040613ec265804d170215341f787cb05510ae6126875e80fb01f415ac8d1110500ae37684cb09f600a440684270b161634016838b056a0ae454e84bc80531bb41f587af0f1e01641fa84cb10321cdc015802900160f0c18580fd096e2b4c29386450e1222e2014c0290dda132c08a825d09720ba4293890688631e04218877107fe1bb4265881910f62db439b8b250f52141402581f113321a1c3488823103e18fc35681d104661d2c1f581310f5e023c3cd443196da1e0437684cb10321cdc4e9878f08621fca223c62713fd1116345862903921702220cb2510f6160221fc00f004a0214098805b16e510c623681e30da1109e406802f0362163220ac7a90a0a1f6a0f3c1e70f1d0fd60fb871e87df15342c5838d122d0fae2a68ad487d3102c4c943e78fea166c46d423188ae2cdc11840238836105c000807700460d021e4c4a309d10f1e20383b487070f341c140278b42009a068c04901a10e7602a839c80c7168c03143bf8b962c6a0d5c3fb03550ece0268548874f013414941d38aae074a03ec1c700f90b4e2cf82d2832f167c551413d87e62412042c13d032d00ee2ab84f0801b00ec006400980120212030c00900c1001e0038084826701543c1874709fe04ca1bec7330f1a012c29043778f46118c3cb40a981521e0a0d3c1a70f850dbe3c884c50e350d8e06b876686b722cc4628756807b00f403043598ede1d5c1a7c43900bf0fec02f4321840606f218ac275167d0c260fa81f70e290c0e3cb87910e921c6c50d875a85cb0b943a242d98ec21d6c38a89830ead0b4602a87890efe1d1c59f8758846f1ecc3a6879d0e421d840d68236858700bc2ac888685830f7423182c116bd074e37281d28583003c3d04259887217220bdc45704b21f9c09685c280a7155c538891900a609ac14b817b076a0e4c408421f818e087a134c2690e01099e1dc878e83f32de45ae81f917561dc40f388f30f6509963d584730f4d07e63de81f90f81098e1dd805a84031cb40ea873280b7098c094800f00b60804614426384c604bc5bc800f00b601543d687af0ebe1174581874a84c720f40124201873200920ebc2670b4a075a097c20107761fa41318267025d098e131800f07760992131c20108a21fa4131882b02e20abc10183bb004a20f4007805b17cd0abe16282bd017e29ea097c3c707922e44097420187760094007805b040220f44318be684030eec007805b07820c4410087ae84d317e417b426580b630a20fcc77b10061eda0f1c00f0f5d07161dd813081db03b42ee41ab892e064e47b88c6831f1c4451c873a831714c4229409183f202420bbc7c5101e0f9c52640d181a210fc3f8861882e7169c52385aa819f23ac52e40cb82ee032c06740d581aa1e120b5c1f503e21cb206ac79f168e1cea054c79d168e1ce2043c33b1655014e5388919018e113c1da404d80a621a40268780810307143994053809a014c26a84cb09ae1cdc38f87710f4e1e041dc82150f1d013602680810152163c06a404d80a6161c026408180a601344e38081005e0f344028461010e1354206884d01a90206029804d04d60a542bf85dd015e118406a404d879a02a402984d50996135c02680870102013404383cd00a6135426b8193186104462ee880505320aa2067c5c5105a17a2040c6d1019d013602680390152014c26584d70f5e1e9c3a5879b0ebe0204602404d8152163c02640f5841216aa078c791115e1e4a06ac04d00a6135426584d709821cdc43d871f0ee21e9c08381ef01aa1ebc04388390f1e1e041fa82f30766123434e852711cd035602984cb0f4e135c38f81ef020e03540f08273050a03dc3a540d580a6130426587a709ae1c7c054879b0c86191c41187ff136e1ea44c88b470f01013605480530996135c02680870e6e1c7c3af879b0f4e1ebc0838281150e020632287091585013602984d50ee2013404080a900a6132c26b874b0f1e1e6c3d38c050c921a6c195404d8f02014c26a877101aa133c219805309aa26a402a84cb09ae130439b887b0e3e1e3c3af87a7181207bc17986950d321a7443788230c7219e43ff864b009a0d6c07886b91226181206ac0530996135426b80cf8f021dc43c783f50e3e1d2c3af8c090f4e233c2c240a980a6132c050c3bb004902061df889c80fb) (ReplayFast.packedGroup 6 0x1bdc07589ef0f35042e2ec85db04e6031c5ec83b5026e0e4c27a40eb83c61bdc2d082330b722b7c1b0896101d615c432781c300521374117828502b103ae07586f70b4208cc2e585b90892207432787a70f5630644ae8243046a1884318823304162ef442282850e1213945ec864503d2042c086814081d7168413081cd050a153c4d280eb056a1e3a130c7810c720a220a1c3a308ca124208bcbff0b85044e2f686050c4e17ac16489fe807b002c0a4401b828601543d7801b023e00f44e987ad0ebe1e042c7830916360a0420080d706b900f60a181b30f5d006e0a187af004a04c426889d304b60a7408b852709421fb425c803d01d2044c59d84f305860d14217842b0a4a032400d80da848f1c240d3c697130e297c3c741178f5e069c18481310e960c3421d870f0bf21d7c1168116834f1e243b381a70f2e173c02c83f70e120e1c32287a3115a0c7a0a1c7af10321304268802504c21e0408f858f0f5a1eac01282a5039a01543cd87a70e3e14c40a185cd044a1c24383870b174e1a2c35e86f70d3e209401f810105a6106c20b89f307aa091c164899484c3098403c80a703090af6061800685730e440a687e30b6d052627984f7072a0d2a06cc36f17e102fe1018261057a0b1405f8a7d01b100b6293802d05720afc22e85d90bb6031c0a483b4843f176410f85da833f1de41bb8363033d0bf61f889370cca1d72178c4fd12950b8e1cb85d8858f206439b42bf857200b4293845d0b4e17642ed826b10ba25020c9c3fd066105ce09783a7040a034c43180c1015d00b615c852708ba176c2ec802d130206040e4826b07da05ca07ac40701e900b60c9845d0a4e176c13585d909a60ed43c7802d0a4e176c139812f05771e6c15f80ea853710b446787f6818304b4159829a805b00b401c80a70c82113c06085c70b8a0c84101829b82e20aba0c9c29b0f52064c3d642a7880a118c4f3843683270ae4269871f054e1dc415d82b90f5614b4297879b080a0b1c02a8b25109a10e4203878f0da2064c46b42c7894a130400883ab087223fc37d86ff0cee1acc18c831b146e270416382e305f90aee3d582b9054e134c260871f16f21eb437582bb0ebd0b8e2348816857706b409d877085731eac3d385290f510a9e3d587a909a214a43d3429b801e117214bcc1f0f690a26119853e847b0eac57341f9880e2db20f3c89303f1072e231846d0ab507262ec85db052e26020cfc3ab035505e640087f481031cbc040871082e72e0c14d88550ac612fa013c6fb0e121aa40134105887216bc2718a24816f2d743d38c110ee2079c3d7402980521e0437680b710921dc2014c6ed00520f34012879b087a02dc3b880170ebe20fc3c7805b04ad02de144878f016e1cdc00b875f047a2c940148b5d0dda00ac3c0840702e502de144878f0dda04142038153016d0416376845f016e0a2413340d1927e24d41a640b78e3e004400b875f03ea05e4153879b00522d740cf80550f0210f420180d10f521414171860103920b7405b8a610d7502de153879b0f0210f40bc8055033e1c7c00880170ebe07d420180d100522d743d48505088a1a8c18788d31616236c08282f109be105420b80b7083907262018c25079e07240e5868d0bc619e418b42a793a20a260bc80170ebe0a24153871e851305e4179802916ba1bb4465869502a611020dac1530e3d016e236846308f5005e0bc82b90ee2016c1a184070f1e0bcc00b83f1036a1cdc14486ed042a255c38f80fd05750d0e02d82670dda205438f82b90ee206d439b821502f10ae6213805a836b016c3768203036a1dc42058a42836b016c04c878f07fa080c0da86990ffe16a4376805b02f202643c782f300522d7426084d70956041c38f41b582f2016c04c878f05e60a241f24099880e213202dc2890dda05e4014819f0f0200943cd843d00b606d43b883ff0f5220640a984c10e3e0fd400882b90c3219d435686bb16a20e84211809908290ae602d81b50ee21e041ff8203005200943cd843d16ba184a0dac05b0dda135440c405b836a1ebc39b8781005200943cd843d05121bb402d87f30f1d06d639b8781005200943cd843d051205e43d481b5128d0a2601482890f5e0ae401289be857327d4144c00f0f361bb423181b980b61e3a0bcc0290f4d016e4e38935151100ae0e088410a7d00a602d875f02f2098c21886ed0b6200ac2a687af101a132c40c884917022694429874b0f1e0fc4236802882f31bb4015854d0f5e203405585270996067c3cd805b0ebe206439b81790df61c242e685cf150211dc144878f082a2694226878082f31bb4265869708622694216878e80b71bb4015854d0f5e149c14085cf00b62c9439b823d06a9016e01585270dda15343d782810b9e1c3c2fc88ab023a07ac2d98608805706e437684cb09f6162c1cf805b0e9616c43d786ed099600ac39b8179103226940d9c75f03aa1e3a015c6ed039a0ae43b8840503661e6c131802b041222aa15cc5b10dda274c1f4878f0f0210fc08f834880571bb42658771080a06cc3cd8131134a22ac3c7846d005506ce37684cb15ce1abc3458697168e10b4241405b837216c437684cb00b61cdc0bc8819134a06cc3af41b98dda132c27d800f0f36162c0fe874b037222aa0fec0ed071a10620dcc1eb0dda132c02d873710321d7c15c8275167e)) (q (ReplayFast.packedGroup 6 0x30441478a32809f02b40f982a5023601c402e8165066e01542cc8597147e1e9c05886430c8e193c3ff88db0a4e13c4289851112ce013c06f80e510fa176c22783b90bf503963d78281147e037c3a5859901ca0894107813709f103960ee816709f1037e4088a9514ed02c608387f5146609cc4bb87ae815b01c402e87ab0f4e16640f9810703161ebc00787ad054a0154375835504cd01c62d8829d00ba01c402a80ad0162037c3d782730bba176c2af89810f1e26443af817b0e9609e413b8457044a118429384dd02ca165c39b87a7151a07ec06b83fb0ee20c6c48a82170f920b2c5bd867f05620d5c1a040df80aa01c44c8817b11b902c61188054815b0154038823100ba1e9c05880e500aa01c44c885b100ba05941dd817b08ae1e6c3a5822501be173c3d785db0bba157c4c080ad0275037e0b285990b2e1c2438386bd0c9e12a4253820f04220e04165818301be01d44da40e58a4e14c42ed87ae816302b402a8071132216c402e8165077603943d785310161039602a807102f60eec4c885b100ba0594072826b07722e0c1ac40e580aa149c058c3b9027502b61ab80710e6e01544c8875f03f613ec26e85b1077605ec2e1879b0e9604b406b80ad02aa1432038c5b100ba015409780b103520ecc139810902fa13ec59c85c50b86039414e87a90f361e3c39b822508661d2c28084630f4e01c43af417982f20c720bec10900ba02c40d483b304e604bc026802d0b62059409d417181ce1b6c459413b80aa165c14e879b0f1e118c3d3875f151a1dc410b871f071e2f12084c05d016206a41d98273025e015418f80bf05761e3a072c0550b8a02ee59385c2816301541dc87af025e2614026805d05ce1c2434b878f025e0da2043c3b3009a0d6457a826a80e316644d786bd00e2106c2498b8480e30ce419e81650b2e01cc4ca8071010e14ec08440ad8b3208ac03889e30559025e2cb89a280bb02c4072805509a2134c2658a3f00ba025c1f884070f1e0eec3cd80ad08c605ec1834097812e16aa056c71f164a0a7451f802d015a13ec3b885c50ebe08942e98661137102b60b287710ebe2dec1d5840501ae04ec208834e812f0394058805d09a6082202ec0b101ca132c26984d100aa02b42d581eb04ce28fc18f84fb00aa2644097871f164a0a742cc83dd06d201743b886990d3a2bbc04b837f104a192c13987af137a3032056c0e50162132c26984d10159017651f8055132200b438f8b25053a068c02e40ad947e01544c8802d0e3e2c9414e85a5080e1e3c3b883ab00ba253c1288aef01ee06f415b82ae80bb28fc097805506d21a5c34e864b03ee084c3cd8463132216643a5831f09f605f4039805d050602b405d40b181ca0cdc17e84d10b4a134c26580b1033d02fe05f886302e204b2058c055080e073c1ec83d707b6218c0ec81db0162092c0b38193063214742ab87e2863313dc1bc831912de216a0cfc0e505fa132c2688363007207140cf87aa86c70154203836285fb0bf42d541938f5e1e3c3a5871f0ee22d840c943638e960d8c3ca82c10eca1ddc1fc868886c707543b842fd8406039426584d10f561dc40d481d58f1e06ae1d581aa83530ee402a40e58b4e03940d485a900ce080c02a84070f1e1eac0cf800f03aa1eba0cfc055080e1e3c205819f05cb1bac1aa41a981ca28fa0bec1650d461b644f2857702fa06a404387a885830b043ca42d78f5605761d5815d1165039602a83b90776169c20582d701fa03942d4881903d61e3c109c73706d2016410940e580aa0ee42d3840b0642230c02a83b90b4e102c190839105ae039407e83db07ae00e40ee82250462170c27d804d005a1d2c02a840b0f560c2402a83b902ca0bf40e585530c8e1914412865f11660b9217ec30900aa0ee41dd816505fa1d743ab83630eb50bf602a83b9077609d434980d705fa2f3a1b4c42d0f350d8e4598361885a209434c4359876a00bc5cb85dc85fb01542cc85970cbe197432d86630c8a193c3598c0d04220bf420986c4869f15e424b433186621c520b2c16509820154026834f00aa16c414e83b90f1e0d643b884c307561e9c41e81ab8ebe075406b87af03560d7600786d086b3085c02a4165898228fc43384c100aa05941a7c8930816169a0b2ca3f069e130402a80671092234a033c20300aa019c0b283558ebe075402f847a869f130402a85ad0816234c455889286430c841c8434b869213241ac876c86931e541a787a0868b0d3c3ce43438eda131c3c843318eae13243b2419f87ba067a190c10f07850c7e02a85c30b8a1154415431b8b2e0e141c0891486330edc28e8378862f00a42da41d583aa1d7a171c69f0dee015408f88ff0b6a16e420d84170a12141c04582cb070226ca162c78d0efa2d1c39942c38b620a7215fc73304861cba0d7c8090fa60f9a0adc15b035d090e2638242853b1eac02687ac85130854179872300b20ff424d838884870bcc083805907fa07dc46585f50d3a166c51d41cb83961d6a048c73710f61d7c38f80910f5908d654b8369007906ee2c889db0375088e2ed8223043f03141cd41e989f20e4c1b540d3801e034a0efc46d10be077c1f041bd858a05c40de41e38bb617645ac89808387092c51486e31301056639e818f0e710506452878e821b134c2ab84b705c6087a085c7ab0ebe151c244810a81d7) (q (ReplayFast.packedGroup 6 0xd5c26e808b02c6015a042c7af08ce110c2cf85cd0a4e0214343868b0cce1bec20b85b5062e0cdc27d84f0810b1ebc23385cd13da110c3d784670b9a2da426e86a90312167c2b887710f4e0ffc2258541079e1f2416e867f0d420d0420b85af0d4a142c37f81630b7101963d7807b0f36119c032801b0886167c25280850ae2023c37d86f5103e199c20b8337012600a435486f304b217440c48543070a138c308808d0c51024e26587af025215141068a1709e214444cd8191022a20440de408f899616d418b84fb0252151450b858b031a1b3408a80e909e9021604287af08ce03542e68189011e1eac221859f0b7216d40b1853505a61cdc35489610fb5023e3d784670886024c37f40858f5e119c1e684430406021406a85d104e6023c37a8667083601bc3e78bb2811f1ebc221859f0b6216e42da81630ee20ffc1a9808e81ab110c15140938d66024615087aa80f70f34098874b004a006c221877101221c1c38682610d661cdc04287ab00f62362048c7af079a04c43a586f300f70f0409d406580360f3422180650f3604c461b807a80cb01943d7846716a9019622187070dee01ec032879a80f7167c1e681311725019622187af0b3e1c1c37b831709ba16e42da81630e1a1acc34f8467082e106c1ab808b00af1dc446c822e80371ebc221859f079a0244012879b08ce006c02b8b010ebd015e00d80910f5e0f34012879b08ce1d2c0d083cd012200943cd87af14ba0894221859f062e006c02b84670622024c03282010ba220cc1398481043a051c0288a7680370f34048802500ae06a400d84d50f5e1e6c23384430b3e206407783110e96091c2e685d10a4e09cc56781b70362035452e822500f503560d386fa80f716d427d858b07620ebc010802f00f60872032c443079a1c2438686970d66237c09a40578352024441f801b8f5e0f34012879b0b62006c39b81c108ce110c0f8840100962664256852100ca1a1c4118161048a207c35680570f5502464e9809109a206a43d785b1079a110c2cf813b01aa070c00d826f0262041418082ff027a1734419852709720dac0a58114827b0f343d781a901aa16c400d826f0262091a082c25d096e12ec07485270ab229ac238856a81ab04ec26881a90f5e0f34221859f010a03bc188874b02621e6c09e820d00520c5c1be86fb0dea1a2c34b881f01aa17340ef8104827b0ba418082ff027a13ec0148a35142e151408a80e906d504f609e837c812306a43d785b1079a110c0da801b012106d63d785b1079a110c0428090835306a40da809309b220ea0e1c59f079a25420dac3cd036a04c43cd81a9068e274c3d783cd036a04c43cd846709b2070c58d820711c5070e3d78467081220545aa41b583521ebc1e6874b04c21c1c0da81c308ce0bb20e1c74b0de61eba0dac1a90f5e0f34130870702761bca0d4c3cd0f5e06a4098874b078230520d4c4d90f5e0f343cd84670352081c47182470ba209cc0e181b50e6d070e3d78467037b1bcc3a541b58f9e092c0288ba683531e6c26c87af0886219c233872d066a2382049c1cd088604ec19982f480af062402b40018b3e208c37b869f08960f3c2dc88ff05ba024c30286010bd619f4000413f8ae200b413a8435079a01542f080cd0d5e1ab43588225045208ac345853d104a0f3c1e985d305ba0b7c02187230c0a17ac2e2813f094615d206ec0dd03ea0f3402a8275167e0a7206ec3cd04ea2e3442787370ee20f3402a8275038e10d42f080cd0d5e1acc114822b0d160f3c1e982dd05be010c30283990bd61e9c24f868280bf27e459a40238092010c21a805f01ae07d44a5862d15960d7c089860101ba000c310867d0f8a04ec3ca88ff0045036e39b822702d6082c57f8b8d0f02015402583e30d1d027e04f80da834710cc2f2419f8ec61d943b08715038e05e20c9c2b512b5062e2058a2683071b0434d86b482fb20dc4d2820709b5059e3ca873d085a0476075869480cf132c45580670239059602d879082ab016c38d414180b61e4a09dc35d16c504de1ad88b30e2d04b62e2829f030902063ee8819109a042420584db14e20a5404083c68237051c53b4109840620c451481c3043e2b52072c5270bb102b60fa8b35098a06bc32d408187260e5c0e9407189fa057202ec76d049a1d5a027c071147e020402e804f00aa1eac38f8205051a1dc441b81d480bb0204027805d00aa1c7c14680ad00e21eb2056c7a70f561dc420280ad0f1e0bcc23981410f5e1a5c00786af0da21bac4e040ad81320152040c04f00e206d451f404f80e2017402780810ebe015442480ad0f4e1e3c1218770815b042402a4081809e046c038805d00aa02b404087670f6a07dc083812d0f2e090c0728778825b166424487af052e109451f847d17690206027875f015a046c038805d0b32020424487af0f4e041c51f8c1903ee1094142847d0e95020602e87a70b42046c038805d00aa0204072c40b01c902062cc85970102136c40c4109880e03964268a3e815b165c0b2802d015a236c361864b020e01542cc81f703ca016413340ad80ba1e9a027c07100ba059402780ad005a02c62cb87ab0f4e2de421488da815b013c0f9805d02ca015405688490f4e041c0f9859901621b0c325858503ca1d2c06880590f1d02c608d80550b2e0ee435c40ad8f4e041c2cc85970f5e) (ReplayFast.packedGroup 6 0xc945fd840b0255024e1dd83910b6e0534006879b09f61f9c3d680930522093c3d787e3147e149c12c4093872216dc3f384fb07720534005800d07761e6c1388093100e15740f4887d10a1024e3d6813b0f5e20cc03087068123097c428408d829a0acc11a400d877a02341258ba70b6e0032046c3bb0f3600e43d6827307220ee42db822504aa0ae4293808705321ebc2e787070dee1a7c0458a97066e04ec375841681171eb427d86eb0b75021e3ef8a54810b2fec2df895901f501d614e87a7098a1c7a030c6f70d3e10e44a5804f082d014659287af0fb2252a023c96b0309010e3f287e70be613c2002c0050f5900fe11d81d0806f060442d892c800f25145df80c50136001a011c0010f59006e2278086803307040c34009841603ac38386f8800b00043c0400384861e9a000c00100121eaa000c0010036003c3cd809300060064102800509121d7c22183cd0b622e341a985e10ee10066000801b000a12240048093001e1e6c221859f0ebe0c2418a874b033a089413485b8800b1ea404587a700062a843b840038002024c204884d0ebe167c22180030b721c042fc809300021024426884300120bda001c401047e0904049801b0002102442680191086003c3cd84690886035c18480030d22208c00240038002102404988430036213418480d7047e0904116830f001e1e6c00c846908ca110c2cf83d3079e010c00186a70d3e00162fc86ad093206944bd40038886000c37e86ff0c1e1acc24c83a90bda0014223400388860b4c0cb85ed0c02044c313867d00060d044ff40198126006400d81090ebe100400d8009001e1e6c221859f11c21abc35686b70d161bdc34f85f907a6008c1e7402f866e2a5a00cc4010e96000400480930116006c221859f0032122440c884d005a1304204802f00520572017c7730eea071c27e849b144900663a5801b001e1e6c221859f005e23642488143075200dc37d86fd0dea1a2c3078667079e105c20d89e500ea01cc002c2c905c20014334866b0cfa183400c83410a5e04e428483c8806f110c2cf8b92805f167c5f586ac80030234049801b109a003c04580010e960f3420687c70f1e1e9c0e3871f0dde0da2000c0090f5600bc049801b021204ec0458443000202e43ad40018036022c007800100630d143c84001801200bc04580310d7e0f344d485b1003604ec007879b0886167c01b808511b208fc35786ad0d7a0e7417180e1000100de017877080630f3401789a9001216c4049801b0276003c3cd8443040a0d4c048402f818e00bc00480930036042409d800f0f36110c2cf83cd09ba0f2c1888031006e0f4c1e7803f05b6076453b81dd1526007c0a3817509ea2bec16a832d064500de00d800f0d0e21b4047402f8036031c2af855d005e0a641e6800f01260f2c26e810902761e6c0188969043600dc08d4031879a0c4410584430b3e089454a85b906a21bec37a86ff0d161a5c33386b307a60f3c09a8417083611ac04a80310592011a01bc09f00a203240308036818f006c00784430b3e0c5c37d8697011d0026049808b0036054c00484d5107e005440c80d5022224fc0688969018e2a5412985db04460ec4382854702a20dd400588b7065d0356049801b001220fc09d84d510320f34188815301161d2c06a887d0a8e037e227819b05510356221859f01aa1bec316875b0ec6229c24d876081ab0c241e686450d2e27ec1d2813481a324fc08884d505520e6c1d78b4280130f3406889a9011604ec06a80df16ba03a4004874a81d3167c3c781c717c224c2004c0df01a2006c00783cd022224fc00485db073603141e581688013034400d800f079a0f2c068801b0222175c20c838d0126037c0a9808b0012007c074803f1716244407c859081d32d741e689a90886167c1e9868710121ae2004c0d1003604442eb8419071a031c13980930212037c014813b02a6022c22185b10376148c004809300360424014813b0116110c2cf8a77044a16f416c86ff0d662382004c00f0b3e0f342d8803f001a0e7400486fb123e2fda06fc0d10276006c049808b001e110c2cf83cd0b6221f42a385db018e0aa41c980e909f6144c28883cb12e2037c01f839d10f103a643e83930a8e13c2068c01b0126054c007879b01a21d2c07484890a8e0c242ed82730b3e2cfc3af40e9803603443a5808b0886167c5ae8029038e2892067c1ef0e29024e06780930036035407487710f562a843d4848906d903a60748093081210841b640e981aa024c067801b0b3e21ec38f87ab14721ea4244848516fe1d7c17d874b0392157c1a640d581161e9a067c01b0126022c39b859f088603540e080ce81ab003c3cd8b5d091221f42a38461130207240f185db032a22c427d84f90b7a0cdc50740cf803615c4221859f0c52194437d890d01a21d2c11985bd09f6042c014408f86d21e3a045c08f0116024e09d84430f1e1fcc39b408f81160f340478819109a1344206408f8116023622183550f1d022e045883d06da08140bb408b80362a2c00d89d31286121c01684430b3e00a444983170dfa1eac412813681130f2c5a5406580ca1eaa042c443019e236203dc3f307be0b3423740658a561dc202bc8590f4d00ce019808900ed006e00d807b0f3601943d784670886167c04287070e1a1bdc34f86b30b6a0c5c2dc84170836)))) (q (q (ReplayFast.packedGroup 6 0x4ec2d081c1000e0fec10a8b4d14021dd2011c01d0f5a001c006800b003e00fc3d7813b05ce005438485a103822d74314401d803e004c00a800b001a001c026812f06fe03dc01687af130a09cc3d585d50e12191435e856501b1004e01e875f003a004c3c08aef0045007600a81cd007a00340038039008e1d7c094803f0f5e098c00e40478072102c01e800d0016001c0268043040e2bbc060894e80871d6c0e587630ec21d945578756807300f4136875e802b005402687ad0002002c006801f025200e439c87310e22212415f4039801a002c00381091032130426a80b6803f00f43af4015807a1d7c003802d001a00fc3d78015025e00e43cd8733150201143844015807e001c39b8015003e098c3cd40158406010c2d6800b001a1eb409d8007007e1304574802d0f5e0b9c38486bd17e2010c38588250d2e00540238029003e14742b9879b01060fec05e83e4808f002c26d40438f5a000401f800d0016001c3c0878f0816079a01fc00d0016001c1488548807b002c3d3803f007a1ebc007879b001a001c021804d10921eb409d878f00521dc403086950655010e01f803d0f5e003c15280430f5a0034172878e80870a94006800b000e00e41d982730f561ea43c7873710f607b40bc871f042e06ac3b8403f807a1ebc007800d0016001c02a87a70f0200043d68039076609cc5ae878f0e6e1b4443d81ed15f100f615281b3001b0ee40068017809a0012006c017007a00343d6803901ea010a006c03d000e00b400b800b0b6200fc007879b0ebe1ea43d5871f0f4e003426280b0808704c43cd8055002e002c00387ab00861eb400087850f06003438c4043802e002c003803900aa16c403a802d16ba1e9c39b81c10be21c7a01fc00b002e00f40038550807b001c01a812f04a20ee409640358f5a00041dc8780803f001c01687ad005200d43d7401787721e0400087ad002600e4005800716ba171c112873700aa00aa006c2f111ea0c72005c00d001613ec00380290b8a1eb2006c007001600a43d684fb01760032005c00b007a1e6a005c00b002e013451f87ad003e16d437d8697081e132c00689a5011d007e2078017009a1bac3d64017803e0034003802d002e00fc097879b07d21e3c1b08042808b1a5c216404391261dc445987aa807f00341f4800b147e1eb4003802d003e224c01f800f00ca1e6a01fc01f0f5a001c005803d00a21e6a01ec3bb0019005e1dc800c801700e43d680070016042410187af115600b40e2879b002e00d62338061133d002e00689330072002c3d680670f5e001c233888d0e0e00a4030400b803e003401c87ad001e1e6c005803d077210e4003802d027600fc1a4803509fa095c3c940358692018434a86d7006a0d2c09b403f86621d5c3b18765080a01c201ec039000e003c3cd87ad13a600a409d806100771a540474035885a1c6a00ec0070f5a04ec01685cd0e0e1bdc3cd801d0f261ccc3ca81210b4223fa00ec3f1003900be2488495075617f200fc00d07d200341dc84d3064100363c080010f5a00341bf83d101da118400087ad007204c43cd843505ea1e6c21a806b0f3610d412b400d8f0200043d6804d0262001c0068251025900363af878100021eb43d7803902621e6c02a820b086a119c01a87368017132c2a68917127e10640fe8b431156164c1cb81270979001e00580070009002e00f8007001a00ec3d7802f0016253c01c804d022e17140098225007a17342938042807b04c4105870f0bf21eac3af879b00aa0a0431a82ab035a00d4388403b8392092418985dc803f118401d801f0f5d00ee0038131137d0036006802f8866045a006c007001a004c08b400d8016001c098800d005e1e9c01d85f30bd100be01e802f000e04c43cd805504161ebc01a800b129e1d7a01ac1c103da21d403f845911aa1c2438380e30c061a7c20d8417006a02cc16785eb0c4a00cc01f8076807b00e439b400d805e001c098800b129e00e439b85c5044a0032017c007026211844c2801f8bb209242ee400d8f0201343d581c1094a16c402a8075003e1ebc006871f0a6212742f8401f8f5607043af878f0e3e2dec0f683f3020e2224365804504e609fc13e88e5091a28840c181008017001c01c81170866002c3f387d10f8a004c04e8131008e0884277801f15aa014c2ec8461100e0dec139879b00aa1e0443d875f0f1e1cdc3d3871f03da0fcc3fa8b3d15f2158432486af10461a6c03d401f82621ebc4c2827301e61742006c9850f5e0efc188816b0e121a2c322869701520b1400f83e10e561ff2005c00b0fce1f442db809d022d002e0038131029a08d42e1400782f60ee409d83bb0f36002c1c88bbf128a01bc1128007001a149c2ee87af0b9a1c1c37b869f011600bc20f401f9466079402c875a803b01641c3400d801625f41c8400b8722002c1de821907760af400e8149001a264404883b9001a0a441dd87af00161e6c0378811066e261420f869f0e0e20ca006c00b04320eec1de82bd003a0524061808706d607a408c887d02f62142005c273077600341c8814d0b6e0ee40468093007a2a5c56b8b590472007c1b383650a4e1f5c40381450f5e01344c287ab037e15b42ea87090e161914412800b010a03f425a8a8f012a070456e80cf03c10256396872f0ba61c42005c3b90016203c08784d30616) (q (ReplayFast.packedGroup 6 0x1eac00c8013003f001c5b84019803a006c0048893090e003c3cd83b90036002400980070196006200ec3b90026001c61483b9001e0434020800f0772002400980070195006e3af851f13a6004c003874b00121eac3d389c30e6d002e009873680130024026800f0082002c26589a50276169c1f8801e80131ebc02687ad0002001c3a5801300121cc43ac80eb04f619741b840098f5e013400487ac801701343d6801700161ebc004c3b90026001c3a5813b0012080200ac00716e5002e00b804d0f5a004c003874b001e212400583f1080e017400a826705e60074051400b809a1eb4007879b0872005c00980071162169c59284d7001600a42de816f0df5006602a802d0f5a2de4000852b0ed5004e00c83b9002600cc13183e30f02004c019801b04c61e6c01a8b8d0ebe009c234846500aa081401680010f5a029c43385ab03ae008426083510f561dc42f086af0d621a2c41283d300920be2013c013006a006c0198263171a00bc43384c10f3600b40188433086a170c182878709f615cc06b86df0d66009a018c033006a006c0168b8d00260814131802f10ce13043c085ab014e075c01083510f36001c3a587710f560eac46c86ad0d621a7c412841b082e27942bd87a900e60cec542402f8f361eb45bc811f00020184356857c8037054c00940198026054c01980190036001c3d78013027614e438686b30e121af434b8035170e098c3cd8771080a1e3c55d80e68037004c01a80330032003c3cd81530086006c3d6813b08722de403086ad01ae1254011c3fb080a1db200dc0330026054c0168019006a010c10288670b5613041f8840d167213ec3c7805b00361dcc0b887b280372d7402d8be2802b1d8412687908027006400987ad002a006c011800f005e00c43b0402f8066004c3d680150036001c3a58023001e1e6c21c803f0276099c02286b50d461a5420b804f067d008e00c803511a600640198035002a006c05b401580261eb400080350066006400386bf02660ee401780190f4e004c3d68019000e000401980350d7e04cc3d6800f0f3610e4003874b04ce0f7402d805d075a096a009c03500660064003874b009a1afc18481c7002a004c1ee87a704ce015401187630e2a28e43b24023800e1d2c0e3804d005a09d40118107035e18ac36a87750ba61ee2011cb8d025e1e6c02680070e961c6438b813f0e490056019812f0f3600d400c804d005a1ebc23380230772005201ac0190f4e1f1c01c80350f3500e600c80a0806b1c7c01a8055109200640198b5d005a00e446d84c50f5500e600385df0e9500d60038b750612001c3a581c7081e00cc00c87f50c86191c37b87ff008e1eb401a80390872006c316819e808f2d742d8804d005a01d446d403380661e0420080190066011c3e3802500821e6c026805300a2118458e80e504e61e9c3af82c3015a1c7a028c435000e1d2c02887610e421ecc194805f11c1014621a80070e960144357816c80a7001c3a5879b0f5e0c3423385d1046e014438440478ebe006401980250f36011c02080070e9609d421a80dd0f4e014432f86af05862cd42f0871680a31914602404780661e02020c7ad006a0004367403f80aa0004003874b0eb218b437f86b301ae0c4409d849480670064019828d077208c401cc0070f5a04ec01c800f0f36212421c825b0606011435186fb082e013c5c9403982760052019c231006600e400587ad001e1e6c21c813b0032001c3a587a700ba096c1d68266807b0eb43d54039806604ec00380190f5e00bc10285ab02a61d7c3c783f1050e1dc438686b30f5611cc0734033803220dc4d282050036136a017c13b003200563d780070612005446886f880471e6c2338b8d000e1d2c2e6870d0d66008c21a802f0acd008e01987868033006402680230f5500ce3ac876b09da1c62011c0330046006402689d3171a00f4097879b073200e43d78327025a09cc112875f07c600fc3b8812f0f36001c09f874a807f03343b540398046172c01c403d8066008c1e0879b090e00e61c1878080670ee4011c0230f1d0066011878f0066134c3d6803907821ebc00380190e9500e6007803309a600e2019c399061200cc00789a5006900e618483b9006b1eb400080070e962f0416840338f5a0004003874b0f5e169c4d281f900aa249c3ac4027892e125421a8bec80470fec02d83dd003f001c183401d800e1d2c02687ad027603ac0cc401b809a00d200cc75f0e3e163c0ff4015800e1d2c4ad805913f5004e003801a801b0ee409d400b800e21f42a383b901bd001e003800b001a00f400a81c10026007c00e87ad000204ec011857100321df43c887930e362124083834303de1db4202801101e21ebc5148ad50a4e0e6c5b780ab0d821b0c33d862f0c960e84092812302fe056a00cc023003a1eb400a85a10002004c0e0800b000e0064390871910920a2438b40198046003400e87ad0276000400a800b000e082c0f780390f621e0c424877307f2004402c8033001e1ebc013861b0d2e01a41f282eb00820bbc32281ef03822b4c145801901fe179a013c709004e22e2019c0590f3610e421686950d3a1a7c30f864b0836105c0348565003202d4019833b0c4500e600a81ef003a1eb42d080010382002c0068007020e00e45b585810c86029201cc02310920054006801d0f5a) (ReplayFast.packedGroup 5 0x1eb4426840d009a004424480d28023002c1878009000a1e0400087ad109a1034097879b009a1ebc1f187ab0b1e0e0c00c4005801200540088005107a015400f40058022001400a8009001e005c0088a8b006e118400d812d0f02089448d87368037002400a8037151620f400780110aae29c41358089029e0d6200bc01700230054004883d000e1d2c008804d147e006c3cd800f01dd006e39b840f002201343d683b9000e1d2c075803a80231eac1fa871f07720024003874b0e6e00443d489910f5a03ac5b98695001e023a008c00b061e224c003874b09ba00b40088b25078a13f4295847a80230ee43c7800b0f5a04bc3cd83ab011e004434c86970426209433c86af0206057c4d082a6802b002400d801d025204bc0078014803b007400d80250012002c187817c803b006c00787af001609943c7401b80361e04005830f0012001c1dc8023003a01344c8802d16ba2bfc3d587a704ce130c02d809713c1007613383b90f361eb421c813b0012002c18780070e961ad434a86970dee03ac3578373146e0afc0b381290e21006e00087ad009a1eac00d8009003a008424483cd001209b4036800a8043002c1ff879b086a0f3402a800716ba2bfc341882907a6012c39b401d80361e6c21a800900021eb402683cd00aa002c187800709b6169c57f840d0f4e12240c78b5d00c5006e3cd84350f5e119c00cc0010016015c14e400b8ee2002400c800b0036136426a801d0526001200ec00b0032008400d84d9000a1cdc02a8027000e1d2c0e3800908c21f7400e40218016006400d84d5001212242688b5d0812213426c80070e96071c0078055000a04b411287810056056200dc83500122064003874b038e015400d80210f5a11842d487dd040e0072010c0091032006c3d68021004f1e044c7878e80430b1c004401d809a002423082c102aa050401b8a3902c9006e18880070e96000409d877d0e62047446340198016006400580550012001c3a5883d0bde03ba00cc0190f5e0024012879b000a1e0400d878f16ba01e433681a30e6d006e01289850f5e001c3a5805502ad0066004840900aa001c3a5826d109a03ba005c26707ba0024003874b00321dc4205801b025e26442d583e903d600741398285001500763cd80070e96071c14d401b88160024003874b0f5a006c007879b109a10e437486fb0d2e0da200dc0070e961ebc02c83f50325006600482070031004e4c8817280170ecc3d740098ebe002400580070e96004c32282750ac900660c587708027001c005874b04ea197c4e240098f1e1d7c00980070e960ee400484a5004a006c06d40098f4e0ee402a8009003a))) (q (ReplayFast.packedGroup 3 0x34000400f801e1e3c008c3b90001003e003874b001e1ebc1428010801f003c3cd80130f5a10e41ee813b000600f40054013800a0024001801300010046439800a8007002400280010016001c3a5809902a6000c00787af050a004400a88730e350056008800b000a0024000809904861e3a008c003001e00043d78009000a080c45581530132001c3a587210f2207dc03e40038012001410188ab0f4e0024000800501321e3c00187af0f360024002884d07e2002c55d86970e120024000800501321ebc09d80070379000e0048005040622ac00581530022000c38f401183720022000c00b061e002400287810002) (q (ReplayFast.packedGroup 2 0xa142e8870d0d661eb4009879b001610e45f4401180060024000801513220034003874b050a174438686b30f5a004c3cd801100160c3c3ca802304790056007800507320044005830f0046000c01680130f36003444980150f5a2de421c82d6802b00140008009017e02ba009c3bb0001003e00787a6801b) (ReplayFast.packedGroup 1 0x2400280010006003c00a80070f5e20f404040078022000c0048001002a264400680070e96))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1835613 : (runProg 6 (evenMask 217) (s1835613,get4 s1835613 0) p1835613).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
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
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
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
  intro h50 h59 h60 h61 h64 h76 h91 h105 h112 h114 h122 h123 h125 h128
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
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
  have u41 := (R u105 Z2064 105)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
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
  have good : Claims4 f s1835613 := ⟨⟨⟨⟨⟨(R u1 Z16 1),Z1412,(R u48 (R u12 Z2236 12) 48),Z3372⟩,⟨Z625,(R u27 Z1541 27),Z2422,Z3666⟩,⟨Z902,Z1778,Z2757,Z3879⟩,⟨(R u7 Z1120 7),(R u7 Z1971 7),Z2888,(R (R Z4116 u50 50) u114 114)⟩⟩,⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R Z1479 u89 89) u125 125),Z2304,Z3441⟩,⟨(R u70 Z673 70),(R Z1585 u91 91),(R u57 Z2505 57),Z3735⟩,⟨Z957,Z1830,(R Z2802 u114 114),Z4042⟩,⟨Z1168,(R u48 Z2016 48),(R u57 Z2953 57),Z4136⟩⟩,⟨⟨(R u12 Z424 12),Z1497,(R u48 Z2340 48),Z3572⟩,⟨(R u71 Z721 71),(R Z1637 u128 128),Z2647,Z3791⟩,⟨(R Z1027 u5 5),(R Z1875 u5 5),Z2823,Z4062⟩,⟨(R u57 (R u27 Z1220 27) 57),(R u121 (R u105 Z2102 105) 121),Z3204,Z4164⟩⟩,⟨⟨(R (R (R Z524 u67 67) u76 76) u91 91),Z1520,Z2382,Z3617⟩,⟨(R u1 Z806 1),(R (R Z1716 u2 2) u50 50),Z2706,Z3833⟩,⟨(R u6 Z1076 6),(R u6 Z1925 6),Z2849,Z4096⟩,⟨(R (R u27 Z1344 27) u59 59),(R (R Z2193 u41 41) u59 59),(R (R Z3263 u123 123) u125 125),(R (R u27 Z1344 27) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1422 u76 76) u91 91),(R u124 Z2257 124),Z3378⟩,⟨(R u6 Z638 6),(R u27 Z1552 27),(R Z2430 u112 112),Z3708⟩,⟨Z911,Z1789,Z2768,Z3883⟩,⟨(R u7 Z1130 7),(R u71 Z1988 71),Z2901,Z4121⟩⟩,⟨⟨(R u71 Z311 71),Z1483,Z2311,Z3463⟩,⟨(R u70 Z679 70),Z1599,(R Z2616 u59 59),Z3756⟩,⟨Z990,Z1839,Z2807,Z4047⟩,⟨Z1176,(R u48 Z2025 48),(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128),(R (R Z4148 u50 50) u114 114)⟩⟩,⟨⟨(R u12 Z434 12),Z1506,(R u48 Z2345 48),Z3578⟩,⟨Z735,(R u1 Z1647 1),Z2666,Z3806⟩,⟨Z1041,Z1895,Z2835,Z4080⟩,⟨(R u57 (R u27 Z1231 27) 57),(R u121 (R u105 Z2109 105) 121),(R (R Z3209 u122 122) u125 125),(R u57 (R u27 Z1231 27) 57)⟩⟩,⟨⟨(R u12 Z551 12),Z1526,(R u48 Z2386 48),Z3632⟩,⟨(R u65 Z830 65),Z1746,(R Z2722 u61 61),Z3840⟩,⟨(R u70 Z1091 70),(R u70 Z1940 70),Z2855,Z4101⟩,⟨(R (R u27 Z1348 27) u59 59),Z2201,Z3320,(R (R u27 Z1348 27) u59 59)⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z1451 u61 61),Z2278,Z3385⟩,⟨(R u6 Z648 6),Z1564,(R (R u48 Z2456 48) u64 64),Z3715⟩,⟨Z931,Z1800,Z2782,Z4032⟩,⟨(R u71 Z1146 71),(R u71 Z1997 71),(R Z2909 u128 128),Z4126⟩⟩,⟨⟨(R u1 Z370 1),Z1487,(R Z2326 u125 125),Z3517⟩,⟨(R u7 Z695 7),(R Z1613 u64 64),Z2627,Z3761⟩,⟨Z999,Z1849,Z2811,Z4052⟩,⟨Z1198,Z2049,Z3158,Z4153⟩⟩,⟨⟨(R (R Z469 u66 66) u76 76),Z1511,Z2363,Z3593⟩,⟨(R u12 Z751 12),(R u65 Z1670 65),(R u124 Z2681 124),Z3823⟩,⟨(R Z1053 u69 69),Z1905,Z2839,Z4086⟩,⟨Z1292,(R Z2139 u41 41),(R (R (R Z3234 u59 59) u61 61) u64 64),Z1292⟩⟩,⟨⟨Z590,Z1533,(R u48 Z2390 48),Z3645⟩,⟨Z856,Z1752,(R (R Z2747 u113 113) u125 125),Z3866⟩,⟨(R u70 Z1099 70),(R u70 Z1947 70),Z2859,(R (R Z4106 u50 50) u114 114)⟩,⟨(R u27 (R u12 Z1378 12) 27),Z2223,Z3331,(R u27 (R u12 Z1378 12) 27)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z1468,(R Z2298 u41 41),Z3433⟩,⟨(R u70 Z664 70),Z1576,(R (R u48 Z2461 48) u64 64),Z3721⟩,⟨(R (R Z950 u67 67) u91 91),Z1824,Z2793,Z4037⟩,⟨(R u71 Z1153 71),(R u71 Z2003 71),(R u57 Z2918 57),Z4131⟩⟩,⟨⟨(R u65 Z399 65),Z1492,(R u48 Z2332 48),Z3564⟩,⟨(R u7 Z704 7),Z1624,(R (R Z2642 u113 113) u123 123),Z3784⟩,⟨Z1008,Z1860,Z2817,Z4057⟩,⟨Z1207,(R u121 (R u105 Z2093 105) 121),(R (R Z3181 u61 61) u64 64),Z4158⟩⟩,⟨⟨(R u27 (R u12 Z484 12) 27),Z1516,(R Z2376 u112 112),Z3613⟩,⟨(R (R (R Z787 u72 72) u76 76) u112 112),(R u105 (R u65 Z1684 65) 105),(R u124 Z2693 124),Z3828⟩,⟨(R u6 Z1067 6),(R u6 Z1918 6),Z2844,Z4091⟩,⟨(R (R Z1318 u89 89) u122 122),(R u105 Z2145 105),(R (R (R Z3258 u123 123) u125 125) u128 128),(R (R Z1318 u89 89) u122 122)⟩⟩,⟨⟨(R Z602 u5 5),Z1537,Z2399,Z3656⟩,⟨(R (R Z894 u66 66) u114 114),Z1763,(R (R Z2752 u113 113) u125 125),Z3875⟩,⟨Z1110,Z1952,(R Z2883 u64 64),Z4111⟩,⟨Z1386,(R u48 Z2228 48),Z3339,Z1386⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u124 Z1414 124),(R u12 Z2238 12),Z3373⟩,⟨(R Z627 u69 69),(R u27 Z1546 27),Z2424,Z3672⟩,⟨(R u27 Z903 27),Z1780,Z2761,Z3880⟩,⟨(R u7 Z1122 7),(R u7 Z1973 7),Z2889,Z4117⟩⟩,⟨⟨(R u7 Z296 7),(R (R Z1480 u89 89) u125 125),Z2306,Z3443⟩,⟨(R u70 Z674 70),(R Z1586 u91 91),(R u57 Z2506 57),Z3737⟩,⟨Z975,Z1832,(R Z2804 u114 114),Z4043⟩,⟨Z1170,(R u48 Z2019 48),(R u57 Z2956 57),Z4138⟩⟩,⟨⟨(R u12 Z425 12),Z1499,(R u48 Z2341 48),Z3574⟩,⟨(R u71 Z726 71),(R Z1638 u128 128),Z2653,Z3792⟩,⟨Z1035,Z1880,Z2829,Z4077⟩,⟨(R u57 Z1223 57),(R u121 (R u105 Z2104 105) 121),(R (R (R Z3205 u122 122) u125 125) u128 128),Z4167⟩⟩,⟨⟨(R u12 Z528 12),Z1522,(R u48 Z2383 48),Z3618⟩,⟨(R u1 Z808 1),(R (R Z1743 u66 66) u114 114),Z2712,Z3835⟩,⟨(R u6 Z1077 6),Z1926,Z2850,Z4097⟩,⟨(R (R u27 Z1345 27) u59 59),(R (R Z2194 u41 41) u59 59),Z3317,(R (R u27 Z1345 27) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1428,(R u124 Z2263 124),Z3380⟩,⟨(R u6 Z641 6),(R u27 Z1553 27),(R Z2433 u112 112),Z3710⟩,⟨(R u27 Z913 27),(R Z1794 u67 67),(R Z2776 u50 50),Z3884⟩,⟨(R u71 Z1139 71),(R u71 Z1991 71),(R Z2906 u128 128),Z4122⟩⟩,⟨⟨(R u71 Z312 71),Z1484,(R u105 Z2313 105),Z3508⟩,⟨Z686,(R Z1609 u64 64),(R Z2618 u59 59),Z3758⟩,⟨Z991,Z1843,Z2808,Z4049⟩,⟨Z1178,(R u48 Z2028 48),(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128),(R (R Z4149 u50 50) u114 114)⟩⟩,⟨⟨(R u12 Z437 12),Z1508,Z2346,Z3579⟩,⟨Z739,(R u1 Z1653 1),(R u124 Z2678 124),Z3811⟩,⟨Z1045,(R Z1900 u69 69),Z2836,(R (R Z4083 u50 50) u114 114)⟩,⟨(R u57 (R u27 Z1232 27) 57),(R u105 Z2112 105),Z3211,(R u57 (R u27 Z1232 27) 57)⟩⟩,⟨⟨(R u12 Z552 12),Z1528,(R u48 Z2387 48),Z3641⟩,⟨(R (R Z840 u89 89) u113 113),Z1748,(R Z2724 u61 61),Z3841⟩,⟨(R u70 Z1093 70),(R u70 Z1941 70),Z2856,Z4102⟩,⟨Z1375,Z2205,Z3321,Z1375⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),(R Z1454 u61 61),Z2285,Z3388⟩,⟨(R u6 Z650 6),Z1569,(R u48 Z2457 48),Z3716⟩,⟨Z937,Z1803,Z2783,Z4034⟩,⟨(R u71 Z1148 71),(R u71 Z1999 71),(R Z2910 u128 128),Z4127⟩⟩,⟨⟨(R u1 Z373 1),Z1488,Z2329,Z3522⟩,⟨(R u7 Z697 7),Z1614,Z2630,Z3762⟩,⟨Z1000,Z1850,Z2812,Z4053⟩,⟨Z1200,(R (R Z2059 u72 72) u112 112),Z3176,Z4154⟩⟩,⟨⟨Z474,Z1512,Z2365,Z3595⟩,⟨(R u48 (R u12 Z752 12) 48),(R u65 Z1673 65),(R u124 Z2682 124),Z3824⟩,⟨(R Z1054 u69 69),(R u6 Z1909 6),Z2840,Z4088⟩,⟨Z1293,(R Z2140 u41 41),(R (R Z3236 u59 59) u64 64),Z1293⟩⟩,⟨⟨Z596,Z1534,(R u48 Z2392 48),Z3651⟩,⟨Z873,Z1754,(R (R Z2748 u113 113) u125 125),Z3868⟩,⟨(R u70 Z1100 70),(R u70 Z1949 70),(R Z2880 u64 64),Z4107⟩,⟨(R u27 Z1380 27),(R u48 Z2224 48),Z3333,(R u27 Z1380 27)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z1476 u89 89) u125 125),(R (R Z2299 u41 41) u61 61),Z3434⟩,⟨(R u70 Z667 70),(R Z1581 u91 91),(R u57 Z2499 57),Z3722⟩,⟨Z951,Z1825,Z2794,Z4038⟩,⟨(R u71 Z1155 71),(R u71 Z2004 71),(R u57 Z2927 57),(R (R Z4133 u50 50) u114 114)⟩⟩,⟨⟨(R u105 (R u65 Z403 65) 105),Z1493,(R u48 Z2333 48),Z3566⟩,⟨Z709,Z1625,(R (R Z2644 u113 113) u123 123),Z3786⟩,⟨Z1009,Z1866,Z2819,Z4058⟩,⟨(R Z1210 u72 72),(R u121 (R u105 Z2096 105) 121),(R (R Z3182 u61 61) u64 64),Z4160⟩⟩,⟨⟨(R u27 Z490 27),Z1517,(R Z2377 u112 112),Z3614⟩,⟨(R (R (R Z791 u72 72) u76 76) u112 112),Z1693,(R Z2696 u114 114),Z3829⟩,⟨(R u6 Z1069 6),(R u6 Z1920 6),Z2845,Z4092⟩,⟨(R (R Z1319 u89 89) u122 122),(R u105 Z2147 105),(R (R (R Z3259 u123 123) u125 125) u128 128),(R (R Z1319 u89 89) u122 122)⟩⟩,⟨⟨Z609,Z1538,Z2419,Z3658⟩,⟨(R (R Z897 u66 66) u114 114),(R Z1769 u3 3),Z2753,Z3876⟩,⟨(R u7 Z1113 7),Z1958,(R Z2884 u64 64),Z4112⟩,⟨(R u12 Z1387 12),(R u48 (R u12 Z2230 12) 48),Z3341,(R u12 Z1387 12)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R u124 Z1416 124),(R u48 (R u12 Z2241 12) 48),Z3375⟩,⟨(R Z628 u69 69),(R u27 Z1547 27),Z2425,Z3691⟩,⟨Z905,Z1784,Z2762,Z3881⟩,⟨(R u7 Z1126 7),(R u7 Z1974 7),Z2897,Z4118⟩⟩,⟨⟨(R u7 Z297 7),Z1481,(R u105 Z2307 105),Z3445⟩,⟨(R u70 Z676 70),Z1587,Z2594,Z3739⟩,⟨Z976,Z1834,(R Z2805 u114 114),Z4044⟩,⟨Z1172,(R u48 Z2022 48),(R u124 Z3098 124),Z4139⟩⟩,⟨⟨Z431,Z1500,(R u48 Z2342 48),Z3575⟩,⟨(R u71 Z727 71),(R Z1639 u128 128),Z2654,Z3801⟩,⟨Z1037,Z1886,Z2833,Z4078⟩,⟨(R u57 Z1225 57),(R u121 (R u105 Z2106 105) 121),(R (R (R Z3206 u122 122) u125 125) u128 128),(R u57 Z1225 57)⟩⟩,⟨⟨(R u12 Z529 12),Z1523,(R u48 Z2384 48),Z3619⟩,⟨(R u65 Z821 65),(R (R Z1744 u66 66) u114 114),Z2713,Z3837⟩,⟨(R u70 Z1086 70),(R u70 Z1935 70),Z2853,Z4098⟩,⟨(R (R u27 Z1346 27) u59 59),(R Z2195 u59 59),Z3318,(R (R u27 Z1346 27) u59 59)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z1431,(R (R Z2271 u76 76) u112 112),Z3382⟩,⟨(R u6 Z642 6),Z1562,(R u48 Z2442 48),Z3712⟩,⟨(R u27 Z916 27),(R Z1798 u67 67),(R Z2778 u50 50),Z3885⟩,⟨(R u71 Z1142 71),(R u71 Z1993 71),(R Z2907 u128 128),Z4123⟩⟩,⟨⟨(R u71 Z313 71),Z1485,(R u105 Z2315 105),Z3512⟩,⟨(R u7 Z691 7),(R Z1610 u64 64),(R Z2619 u59 59),Z3759⟩,⟨Z992,Z1847,Z2809,Z4050⟩,⟨Z1181,(R Z2034 u8 8),(R u124 (R (R Z3102 u122 122) u123 123) 124),(R (R Z4151 u50 50) u114 114)⟩⟩,⟨⟨Z440,Z1509,Z2348,Z3589⟩,⟨(R u48 (R u12 Z746 12) 48),(R u1 Z1656 1),Z2679,Z3816⟩,⟨Z1048,(R Z1901 u69 69),Z2837,Z4084⟩,⟨Z1269,Z2117,(R (R (R Z3232 u59 59) u61 61) u64 64),Z1269⟩⟩,⟨⟨(R u12 Z553 12),Z1531,(R u48 Z2388 48),Z3642⟩,⟨Z845,Z1749,Z2729,Z3854⟩,⟨(R u70 Z1095 70),(R u70 Z1944 70),Z2857,Z4103⟩,⟨(R u27 Z1376 27),(R u105 Z2207 105),Z3327,(R u27 Z1376 27)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76),Z1457,Z2291,Z3390⟩,⟨(R u6 Z651 6),Z1570,(R (R u48 Z2458 48) u64 64),Z3718⟩,⟨(R (R Z945 u67 67) u91 91),Z1820,Z2787,Z4035⟩,⟨(R u71 Z1150 71),(R u71 Z2000 71),(R Z2911 u128 128),Z4128⟩⟩,⟨⟨(R u1 Z379 1),Z1490,(R u48 Z2330 48),Z3545⟩,⟨(R u7 Z700 7),Z1618,Z2639,Z3763⟩,⟨Z1002,Z1851,Z2814,Z4054⟩,⟨Z1202,(R (R Z2061 u72 72) u112 112),(R (R Z3179 u61 61) u64 64),Z4156⟩⟩,⟨⟨(R u27 (R u12 Z477 12) 27),Z1513,Z2372,Z3596⟩,⟨(R u48 Z755 48),(R u65 Z1679 65),(R u124 Z2690 124),Z3826⟩,⟨Z1057,(R u6 Z1912 6),Z2841,Z4089⟩,⟨Z1306,(R Z2142 u41 41),(R (R Z3237 u59 59) u61 61),Z1306⟩⟩,⟨⟨Z599,(R u27 Z1535 27),Z2394,Z3653⟩,⟨Z876,Z1757,(R Z2750 u125 125),Z3873⟩,⟨(R u70 Z1102 70),(R u70 Z1950 70),(R Z2881 u64 64),Z4108⟩,⟨(R u27 (R u12 Z1381 12) 27),Z2225,Z3335,(R u27 (R u12 Z1381 12) 27)⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z1477 u89 89) u125 125),(R (R Z2301 u41 41) u61 61),Z3437⟩,⟨(R u70 Z668 70),(R Z1582 u91 91),(R u57 Z2502 57),Z3724⟩,⟨Z952,Z1828,(R Z2800 u114 114),Z4039⟩,⟨(R u71 Z1156 71),Z2005,(R (R (R u57 (R Z2929 u41 41) 57) u59 59) u61 61),Z4134⟩⟩,⟨⟨(R u105 (R u65 Z409 65) 105),Z1494,Z2335,Z3569⟩,⟨(R u71 Z714 71),(R Z1635 u128 128),(R Z2645 u123 123),Z3787⟩,⟨Z1013,Z1869,Z2820,Z4059⟩,⟨(R Z1212 u72 72),(R u121 (R u105 Z2098 105) 121),(R Z3183 u61 61),Z4161⟩⟩,⟨⟨(R u27 Z493 27),Z1518,(R Z2378 u112 112),Z3615⟩,⟨Z792,Z1695,Z2700,Z3830⟩,⟨(R u6 Z1071 6),(R u6 Z1921 6),Z2846,Z4093⟩,⟨(R (R Z1320 u89 89) u122 122),Z2170,(R (R (R Z3260 u123 123) u125 125) u128 128),(R (R Z1320 u89 89) u122 122)⟩⟩,⟨⟨Z616,(R u27 Z1539 27),Z2420,Z3661⟩,⟨Z898,(R Z1772 u3 3),Z2755,Z3877⟩,⟨(R u7 Z1116 7),(R u7 Z1962 7),(R Z2885 u64 64),Z4113⟩,⟨(R u12 Z1389 12),(R u12 Z2232 12),Z3351,(R u12 Z1389 12)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u124 Z1419 124),(R u124 Z2252 124),Z3376⟩,⟨Z633,Z1550,Z2427,Z3707⟩,⟨(R u27 Z907 27),Z1786,Z2767,Z3882⟩,⟨(R u7 Z1127 7),(R u7 Z1978 7),Z2898,Z4119⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z1482,(R u105 Z2309 105),Z3446⟩,⟨(R u70 Z677 70),Z1595,(R Z2615 u59 59),Z3741⟩,⟨Z982,Z1837,Z2806,Z4046⟩,⟨Z1174,Z2023,(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128),(R (R Z4147 u50 50) u114 114)⟩⟩,⟨⟨(R u12 Z433 12),Z1502,(R u48 Z2343 48),Z3577⟩,⟨(R u71 Z732 71),(R u1 Z1644 1),Z2657,Z3803⟩,⟨Z1039,Z1892,Z2834,Z4079⟩,⟨(R u57 (R u27 Z1229 27) 57),(R u121 (R u105 Z2107 105) 121),(R (R (R Z3207 u122 122) u125 125) u128 128),(R u57 (R u27 Z1229 27) 57)⟩⟩,⟨⟨(R u12 Z550 12),Z1525,(R u48 Z2385 48),Z3620⟩,⟨(R u65 Z824 65),(R (R Z1745 u66 66) u114 114),(R Z2721 u61 61),Z3839⟩,⟨(R u70 Z1089 70),(R u70 Z1938 70),Z2854,Z4100⟩,⟨(R (R u27 Z1347 27) u59 59),(R u105 Z2198 105),Z3319,(R (R u27 Z1347 27) u59 59)⟩⟩⟩,⟨⟨⟨Z141,(R Z1450 u61 61),Z2276,Z3384⟩,⟨(R u6 Z647 6),Z1563,(R u48 Z2450 48),Z3713⟩,⟨Z928,Z1799,Z2781,Z3886⟩,⟨(R u71 Z1144 71),(R u71 Z1994 71),Z2908,(R (R Z4125 u50 50) u114 114)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1486,(R u105 Z2320 105),Z3515⟩,⟨(R u7 Z694 7),(R Z1612 u64 64),Z2626,Z3760⟩,⟨Z994,Z1848,Z2810,Z4051⟩,⟨(R Z1187 u8 8),Z2043,(R (R u124 (R Z3103 u123 123) 124) u128 128),(R (R Z4152 u50 50) u114 114)⟩⟩,⟨⟨Z466,Z1510,Z2361,Z3591⟩,⟨(R u48 Z749 48),(R u1 Z1659 1),Z2680,Z3817⟩,⟨(R Z1051 u69 69),(R Z1903 u69 69),Z2838,Z4085⟩,⟨Z1291,(R Z2138 u41 41),(R (R (R Z3233 u59 59) u61 61) u64 64),Z1291⟩⟩,⟨⟨Z580,Z1532,(R u48 Z2389 48),Z3644⟩,⟨Z847,Z1751,Z2730,Z3861⟩,⟨(R u70 Z1097 70),(R u70 Z1946 70),Z2858,Z4104⟩,⟨(R u27 Z1377 27),(R Z2221 u123 123),Z3328,(R u27 Z1377 27)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76),Z1462,(R (R Z2297 u41 41) u61 61),Z3432⟩,⟨(R u70 Z661 70),Z1575,(R (R u48 Z2460 48) u64 64),Z3719⟩,⟨(R (R Z949 u67 67) u91 91),Z1823,Z2788,Z4036⟩,⟨(R u71 Z1152 71),(R u71 Z2002 71),(R u57 Z2916 57),Z4130⟩⟩,⟨⟨(R u65 Z396 65),Z1491,(R u48 Z2331 48),Z3563⟩,⟨(R u7 Z701 7),Z1621,(R (R Z2641 u113 113) u123 123),Z3764⟩,⟨Z1004,Z1852,Z2815,(R (R Z4056 u50 50) u114 114)⟩,⟨Z1204,(R (R Z2062 u72 72) u112 112),(R (R Z3180 u61 61) u64 64),Z4157⟩⟩,⟨⟨(R u27 (R u12 Z480 12) 27),Z1514,Z2374,Z3602⟩,⟨(R u48 (R u12 Z758 12) 48),(R u105 (R u65 Z1681 65) 105),(R u124 Z2691 124),Z3827⟩,⟨(R u6 Z1063 6),(R u6 Z1915 6),Z2843,Z4090⟩,⟨(R (R Z1317 u89 89) u122 122),(R u105 Z2144 105),Z3257,(R (R Z1317 u89 89) u122 122)⟩⟩,⟨⟨(R Z601 u5 5),Z1536,Z2396,Z3654⟩,⟨Z882,Z1760,(R (R Z2751 u113 113) u125 125),Z3874⟩,⟨(R u70 Z1103 70),(R u70 Z1951 70),Z2882,Z4109⟩,⟨(R u27 (R u12 Z1383 12) 27),(R u12 Z2227 12),Z3337,(R u27 (R u12 Z1383 12) 27)⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z1478 u125 125),(R (R Z2302 u41 41) u61 61),Z3439⟩,⟨(R u70 Z670 70),(R Z1583 u91 91),(R u57 Z2503 57),Z3733⟩,⟨Z955,Z1829,(R Z2801 u114 114),(R (R Z4041 u50 50) u114 114)⟩,⟨Z1163,Z2011,(R u57 Z2952 57),Z4135⟩⟩,⟨⟨Z421,Z1496,Z2336,Z3570⟩,⟨(R u71 Z720 71),(R Z1636 u128 128),(R (R Z2646 u113 113) u123 123),Z3789⟩,⟨Z1022,(R Z1874 u5 5),Z2821,Z4061⟩,⟨(R Z1213 u72 72),(R u121 (R u105 Z2100 105) 121),(R Z3184 u64 64),Z4163⟩⟩,⟨⟨(R (R (R Z521 u67 67) u76 76) u91 91),Z1519,(R Z2381 u112 112),Z3616⟩,⟨(R u1 Z804 1),Z1704,Z2703,Z3831⟩,⟨(R u6 Z1073 6),(R u6 Z1924 6),Z2847,(R (R Z4095 u50 50) u114 114)⟩,⟨(R u27 Z1334 27),(R (R Z2191 u41 41) u59 59),(R (R Z3262 u123 123) u128 128),(R u27 Z1334 27)⟩⟩,⟨⟨Z622,(R u27 Z1540 27),Z2421,Z3663⟩,⟨(R u27 Z900 27),Z1775,Z2756,Z3878⟩,⟨(R u7 Z1118 7),(R u7 Z1965 7),Z2886,Z4114⟩,⟨(R u12 Z1392 12),(R u48 Z2234 48),Z3353,(R u12 Z1392 12)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1835613 ok1835613)
