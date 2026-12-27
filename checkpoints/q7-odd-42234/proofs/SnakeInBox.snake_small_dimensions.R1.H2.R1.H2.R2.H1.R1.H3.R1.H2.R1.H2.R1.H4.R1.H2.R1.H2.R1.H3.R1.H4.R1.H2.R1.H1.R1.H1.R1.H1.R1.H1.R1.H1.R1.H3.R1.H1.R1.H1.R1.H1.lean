import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s2441063 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 141304224653501) (lf 548883) (lf 548883)) (node (lf 101716168335525) (lf 1474612) (lf 101716168335525) (lf 101716168335525)) (lf 106115691389089) (lf 139103322218701)) (node (node (lf 1237015) (lf 3195149) (lf 1237015) (lf 1237015)) (lf 7449600047) (lf 15638077639) (lf 9445746396616225063072)) (node (node (lf 85837127663781805736280084) (lf 3522875) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 846776247694688404) (lf 14966989007) (lf 7047274597)) (node (node (lf 6644097059) (lf 3457387) (lf 6644097059) (lf 6644097059)) (lf 106115557187765) (lf 136904298930389) (lf 8523735143))) (node (node (node (lf 13691617436) (lf 141304358953199) (lf 13691617436) (lf 13691617436)) (node (lf 8560118005452542083208) (lf 138550948364346) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 9445602263833815416992) (lf 69825364451407)) (node (node (lf 88520954929301) (lf 3227927) (lf 88520954929301) (lf 88520954929301)) (lf 35737416605737) (lf 1044953874766020744) (lf 1035953273856082082)) (node (node (lf 6375612447) (lf 3342661) (lf 6375612447) (lf 6375612447)) (lf 136902151184537) (lf 123159329751244) (lf 16712016101)) (node (node (lf 29140078370853) (lf 3424633) (lf 29140078370853) (lf 29140078370853)) (lf 7084401006900703232156) (lf 12765570287955625001034) (lf 7315529777))) (node (node (node (lf 12013707411) (lf 141304359002337) (lf 12013707411) (lf 12013707411)) (node (lf 3288703019) (lf 136353669906516) (lf 3288703019) (lf 3288703019)) (lf 14161633475) (lf 53332690051161)) (node (node (lf 7969822186296669536392) (lf 3309861) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 3557187619) (lf 5167996997) (lf 130307766132933)) (node (node (lf 8191210140627843104918) (lf 3391829) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105016045559987) (lf 48933972369429) (lf 1024109)) (node (node (lf 125906229502117) (lf 3408255) (lf 125906229502117) (lf 125906229502117)) (lf 4228341807) (lf 990912328639266970) (lf 135255098540210))) (node (node (node (lf 46732801187861) (lf 3195139) (lf 46732801187861) (lf 46732801187861)) (node (lf 12685025453) (lf 125359358771296) (lf 12685025453) (lf 12685025453)) (lf 15369609413) (lf 123710025179345)) (node (node (lf 120409073868947) (lf 3522863) (lf 120409073868947) (lf 120409073868947)) (lf 1387141674136125476) (lf 15906480325) (lf 135805726957799)) (node (node (lf 106113677893785) (lf 3490145) (lf 106113677893785) (lf 106113677893785)) (lf 35738222026781) (lf 117112149942421) (lf 139104127590573)) (node (node (lf 127004935774371) (lf 139648178307096) (lf 127004935774371) (lf 127004935774371)) (lf 1144019871287689390) (lf 68725987057693) (lf 141303956054201)))) (node (node (node (node (lf 1597603) (lf 140754468831420) (lf 1597603) (lf 1597603)) (node (lf 101716168335497) (lf 126455917625396) (lf 101716168335497) (lf 101716168335497)) (lf 141300197744801) (lf 9298167940976811344076)) (node (node (lf 1252017190694215698) (lf 3326221) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 12819243183) (lf 15637995657) (lf 6778806339)) (node (node (lf 14832345243) (lf 3350935) (lf 14832345243) (lf 14832345243)) (lf 170428463464486) (lf 16040714443) (lf 7047274537)) (node (node (lf 12013838499) (lf 3441009) (lf 12013838499) (lf 12013838499)) (lf 103916399665325) (lf 136903762026649) (lf 8523735087))) (node (node (node (lf 1695919) (lf 141304358887615) (lf 1695919) (lf 1695919)) (node (lf 3959791659) (lf 119859653066816) (lf 3959791659) (lf 3959791659)) (lf 5570601027) (lf 140202833862875)) (node (node (lf 119307817394327) (lf 3490073) (lf 119307817394327) (lf 119307817394327)) (lf 11215908654132681343016) (lf 6107553867) (lf 59930162520101)) (node (node (lf 6375596055) (lf 3293511) (lf 6375596055) (lf 6375596055)) (lf 1116998273120764056) (lf 5704933395) (lf 1117020816129425576)) (node (node (lf 10773132750418941878306) (lf 3539321) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 9298010295745849426076) (lf 122610379350219) (lf 1657385142991847472))) (node (node (node (lf 14161207443) (lf 141304358772929) (lf 14161207443) (lf 14161207443)) (node (lf 3288703013) (lf 1835104) (lf 3288703013) (lf 3288703013)) (lf 46734412128323) (lf 53332689952801)) (node (node (lf 50031738724379) (lf 3227943) (lf 50031738724379) (lf 50031738724379)) (lf 417811) (lf 6241787981) (lf 1062977070778040516)) (node (node (lf 53330676293663) (lf 3539285) (lf 53330676293663) (lf 53330676293663)) (lf 103916399583387) (lf 51133264076869) (lf 7315693645)) (node (node (lf 1026919682631049378) (lf 3539327) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 69823216705567) (lf 53332555817037) (lf 139654621749478))) (node (node (node (lf 117108257235091) (lf 3326211) (lf 117108257235091) (lf 117108257235091)) (node (lf 15906349229) (lf 139653010145376) (lf 15906349229) (lf 15906349229)) (lf 1630279) (lf 141302345490593)) (node (node (lf 981886983818403986) (lf 3391797) (lf 981886983818403986) (lf 981886983818403986)) (lf 1387141674136010772) (lf 5436465227) (lf 128108608413863)) (node (node (lf 864779649745649816) (lf 3391845) (lf 864779649745649816) (lf 864779649745649816)) (lf 68723570860085) (lf 990910679573217476) (lf 138554371571884)) (node (node (lf 126455112851618) (lf 116559507521576) (lf 126455112851618) (lf 126455112851618)) (lf 1581121) (lf 123709890978005) (lf 1153058410315055288)))) (node (node (node (node (lf 17717067785) (lf 2089087) (lf 17717067785) (lf 17717067785)) (node (lf 128104984289445) (lf 105565599039546) (lf 128104984289445) (lf 128104984289445)) (lf 141300197728433) (lf 9298154428528259072156)) (node (node (lf 10604437650) (lf 3260687) (lf 10604437650) (lf 10604437650)) (lf 16040452267) (lf 14564237449) (lf 6913024035)) (node (node (lf 12684861589) (lf 3473729) (lf 12684861589) (lf 12684861589)) (lf 106115288703145) (lf 8781650092566125297862) (lf 66527500738601)) (node (node (lf 15235080355) (lf 3391859) (lf 15235080355) (lf 15235080355)) (lf 139100906021021) (lf 16711884953) (lf 139654017630382))) (node (node (node (lf 1812111379) (lf 140204310257855) (lf 1812111379) (lf 1812111379)) (node (lf 102816082665643) (lf 136352327729216) (lf 102816082665643) (lf 102816082665643)) (lf 6644392003) (lf 140202699612367)) (node (node (lf 119307817394325) (lf 3277083) (lf 119307817394325) (lf 119307817394325)) (lf 106114751766697) (lf 120410416455883) (lf 13134550210374361710628)) (node (node (lf 12819112095) (lf 3244363) (lf 12819112095) (lf 12819112095)) (lf 34638710399019) (lf 14698586323) (lf 6644391979)) (node (node (lf 99517145063587) (lf 3391869) (lf 99517145063587) (lf 99517145063587)) (lf 35738356244527) (lf 121510733373595) (lf 679987))) (node (node (node (lf 1220629) (lf 141303956119745) (lf 1220629) (lf 1220629)) (node (lf 7315234853) (lf 2064508) (lf 7315234853) (lf 7315234853)) (lf 1459221259950268482) (lf 12986944728738600517712)) (node (node (lf 10404368998033204142098) (lf 3424553) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12148170915) (lf 14027432139) (lf 1062977070777794724)) (node (node (lf 53330676293657) (lf 3490139) (lf 53330676293657) (lf 53330676293657)) (lf 855787295844221098) (lf 12544200349672429731908) (lf 8389501029)) (node (node (lf 56627600613411) (lf 105563317338136) (lf 56627600613411) (lf 56627600613411)) (lf 106115691405487) (lf 68725718605909) (lf 25233924184))) (node (node (node (lf 99516339658901) (lf 3482023) (lf 99516339658901) (lf 99516339658901)) (node (lf 3288719399) (lf 139653278580836) (lf 3288719399) (lf 3288719399)) (lf 15503843527) (lf 141302345474209)) (node (node (lf 4093878299) (lf 3522869) (lf 4093878299) (lf 4093878299)) (lf 99517816152213) (lf 5302214727) (lf 135805189808295)) (node (node (lf 1008911880453062808) (lf 3539301) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 35738221977629) (lf 990909030104334484) (lf 1040495)) (node (node (lf 26940786663461) (lf 125355600674856) (lf 26940786663461) (lf 26940786663461)) (lf 1441187619047702560) (lf 121510733455565) (lf 68726792364093)))) (node (node (node (node (lf 147339658756124) (lf 210015244501054) (lf 147339658756124) (lf 147339658756124)) (node (lf 128105521225897) (lf 123157785346106) (lf 128105521225897) (lf 128105521225897)) (lf 9445602264933595545776) (lf 69825498701915)) (node (node (lf 48929945346069) (lf 3227925) (lf 48929945346069) (lf 48929945346069)) (lf 8781505959783715651750) (lf 1044953874766020804) (lf 15369789635)) (node (node (lf 1302559) (lf 3178821) (lf 1302559) (lf 1302559)) (lf 136901614280873) (lf 1513262256791076940) (lf 128108608659625)) (node (node (lf 1351717) (lf 3539315) (lf 1351717) (lf 1351717)) (lf 139101174472877) (lf 51133398278219) (lf 7449976913))) (node (node (node (lf 5570224147) (lf 1153061708849987774) (lf 5570224147) (lf 5570224147)) (node (lf 102266259734699) (lf 119860995244116) (lf 102266259734699) (lf 102266259734699)) (lf 15235326147) (lf 1144037465621479582)) (node (node (lf 101715631349897) (lf 3211553) (lf 101715631349897) (lf 101715631349897)) (lf 105564995944616) (lf 119860593524939) (lf 128108474425541)) (node (node (lf 14966579355) (lf 3211601) (lf 14966579355) (lf 14966579355)) (lf 11584834534455804051498) (lf 14698569875) (lf 1630362445313294378)) (node (node (lf 125906229436579) (lf 3506557) (lf 125906229436579) (lf 125906229436579)) (lf 4362592287) (lf 120410684874907) (lf 2023603))) (node (node (node (lf 46732801122323) (lf 1157564758855778496) (lf 46732801122323) (lf 46732801122323)) (node (lf 11611234469) (lf 126458467762266) (lf 11611234469) (lf 11611234469)) (lf 117111747289283) (lf 12986944727638820388896)) (node (node (lf 120409073885339) (lf 3195179) (lf 120409073885339) (lf 120409073885339)) (lf 837768498751226002) (lf 14027432133) (lf 13208364209916567371814)) (node (node (lf 123705863954589) (lf 3342687) (lf 123705863954589) (lf 123705863954589)) (lf 855786745484361882) (lf 12544200349672429617172) (lf 8389500973)) (node (node (lf 6912532515) (lf 125354526933016) (lf 6912532515) (lf 6912532515)) (lf 140200686117023) (lf 53332555767885) (lf 141303956299961))) (node (node (node (lf 810733705035423890) (lf 3178761) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 4228243499) (lf 138555109113976) (lf 4228243499) (lf 4228243499)) (lf 14564253893) (lf 8302034753247350751392)) (node (node (lf 6241394717) (lf 3473719) (lf 6241394717) (lf 6241394717)) (lf 103915996881045) (lf 7449731143) (lf 9076843046387410583718)) (node (node (lf 3422855203) (lf 3457383) (lf 3422855203) (lf 3422855203)) (lf 68723570810925) (lf 53332287332377) (lf 7449927759)) (node (node (lf 10920940888539839889416) (lf 139649252048936) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 106115691421881) (lf 139103053766813) (lf 1711436585126035516))))) (node (node (node (node (node (lf 141841429446674) (lf 141304224522429) (lf 141841429446674) (lf 141841429446674)) (node (lf 92919941079177) (lf 119858847760436) (lf 92919941079177) (lf 92919941079177)) (lf 141300197744825) (lf 139103322218653)) (node (node (lf 1677910035) (lf 3244301) (lf 1677910035) (lf 1677910035)) (lf 91277957943850287122169894) (lf 14027382921) (lf 1859683)) (node (node (lf 10805813403) (lf 3178813) (lf 10805813403) (lf 10805813403)) (lf 846777897163456660) (lf 16040730831) (lf 66527500755045)) (node (node (lf 3422904355) (lf 3285391) (lf 3422904355) (lf 3422904355)) (lf 106115557187757) (lf 123709622493337) (lf 7449927759))) (node (node (node (lf 148439304618014) (lf 141304358953183) (lf 148439304618014) (lf 148439304618014)) (node (lf 8560118009301034123400) (lf 139650460008506) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1597507) (lf 69825364451359)) (node (node (lf 84122774184073) (lf 3277079) (lf 84122774184073) (lf 84122774184073)) (lf 3288703017) (lf 1044953874766004360) (lf 1876069)) (node (node (lf 2080595991) (lf 3162439) (lf 2080595991) (lf 2080595991)) (lf 136901614182553) (lf 1728595) (lf 136904835899561)) (node (node (lf 55528357437477) (lf 3449251) (lf 55528357437477) (lf 55528357437477)) (lf 9298023808194401697964) (lf 12765570287955625000986) (lf 1657385143260479568))) (node (node (node (lf 14161191059) (lf 141304359002305) (lf 14161191059) (lf 14161191059)) (node (lf 3020251173) (lf 138552693194836) (lf 3020251173) (lf 3020251173)) (lf 15235375299) (lf 53332690051153)) (node (node (lf 7969822190145161576584) (lf 3326245) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 3557187603) (lf 6241755211) (lf 130307766132901)) (node (node (lf 1318945) (lf 3424597) (lf 1318945) (lf 1318945)) (lf 105016045559979) (lf 51132995625029) (lf 893005)) (node (node (lf 810742502202319010) (lf 3441023) (lf 810742502202319010) (lf 810742502202319010)) (lf 4228341791) (lf 999919527894007962) (lf 17114800375))) (node (node (node (lf 10182836931263069331474) (lf 3219847) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 15906250925) (lf 126458870415456) (lf 15906250925) (lf 15906250925)) (lf 15369674949) (lf 123710025179297)) (node (node (lf 837756402579759250) (lf 3211569) (lf 837756402579759250) (lf 837756402579759250)) (lf 1387141674136125460) (lf 15906611405) (lf 131407277777095)) (node (node (lf 123705863938201) (lf 3514795) (lf 123705863938201) (lf 123705863938201)) (lf 68723839311931) (lf 121510599237829) (lf 138554371768524)) (node (node (lf 127005338443943) (lf 98967321215016) (lf 127005338443943) (lf 127005338443943)) (lf 1144019871287689374) (lf 68725718556749) (lf 136904835801273)))) (node (node (node (node (lf 13020446866) (lf 140754468700348) (lf 13020446866) (lf 13020446866)) (node (lf 128105521160359) (lf 136351522422836) (lf 128105521160359) (lf 128105521160359)) (lf 106115557171361) (lf 8265136760400524181660)) (node (node (lf 87421443301523) (lf 3162383) (lf 87421443301523) (lf 87421443301523)) (lf 16040468655) (lf 14564335813) (lf 6778806307)) (node (node (lf 10805813397) (lf 3375425) (lf 10805813397) (lf 10805813397)) (lf 170428463464470) (lf 14966972615) (lf 66527500754985)) (node (node (lf 15235063971) (lf 3457393) (lf 15235063971) (lf 15235063971)) (lf 103916399665309) (lf 16711950553) (lf 140203773452495))) (node (node (node (lf 13825851550) (lf 141304358756543) (lf 13825851550) (lf 13825851550)) (node (lf 3959808043) (lf 123158187999296) (lf 3959808043) (lf 3959808043)) (lf 6644342851) (lf 123710025195679)) (node (node (lf 119309428007063) (lf 3522841) (lf 119309428007063) (lf 119309428007063)) (lf 97318524526761) (lf 6107521091) (lf 55531981545509)) (node (node (lf 6375858207) (lf 3342663) (lf 6375858207) (lf 6375858207)) (lf 1116994424494424216) (lf 6107586627) (lf 7315677259)) (node (node (lf 10773348923201055662114) (lf 3187075) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 9298023808193998979228) (lf 122610379350171) (lf 1657384043480219696))) (node (node (node (lf 12013756563) (lf 141304224751841) (lf 12013756563) (lf 12013756563)) (node (lf 4094042157) (lf 1867876) (lf 4094042157) (lf 4094042157)) (lf 55531042021443) (lf 53332555800657)) (node (node (lf 50031738740763) (lf 3309863) (lf 50031738740763) (lf 50031738740763)) (lf 3959840803) (lf 6241755205) (lf 1062977070778040484)) (node (node (lf 35736342732825) (lf 3359067) (lf 35736342732825) (lf 35736342732825)) (lf 105015911276715) (lf 51133264076821) (lf 7315693613)) (node (node (lf 1026919682631073957) (lf 92369177608216) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 8523341871) (lf 68725987057755) (lf 2039929))) (node (node (node (lf 99516339626131) (lf 3350935) (lf 99516339626131) (lf 99516339626131)) (node (lf 8707709976289488486564) (lf 126459138850916) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 179225630400578) (lf 141302345474265)) (node (node (lf 1286173) (lf 3424565) (lf 1286173) (lf 1286173)) (lf 101716973740181) (lf 5436465223) (lf 131407143526599)) (node (node (lf 1008894837821505688) (lf 3424613) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 68723570860077) (lf 8117540287063797563540) (lf 1135037413527748780)) (node (node (lf 126455515512999) (lf 1376296) (lf 126455515512999) (lf 126455515512999)) (lf 35738356260913) (lf 123709890977997) (lf 1121531562716496056)))) (node (node (node (node (lf 11342651529) (lf 69826438225983) (lf 11342651529) (lf 11342651529)) (node (lf 101716168319113) (lf 116560715481146) (lf 101716168319113) (lf 101716168319113)) (lf 141300197728417) (lf 9298167940976408625308)) (node (node (lf 1253401) (lf 3293455) (lf 1253401) (lf 1253401)) (lf 12819226791) (lf 15637979273) (lf 811075)) (node (node (lf 14832345237) (lf 3506497) (lf 14832345237) (lf 14832345237)) (lf 106115288703129) (lf 1712209) (lf 8121032745)) (node (node (lf 12013887651) (lf 3424627) (lf 12013887651) (lf 12013887651)) (lf 106115557138605) (lf 1117015867454554264) (lf 131407076245678))) (node (node (node (lf 3422724115) (lf 140203773386943) (lf 3422724115) (lf 3422724115)) (node (lf 102815948431523) (lf 138551351017536) (lf 102815948431523) (lf 102815948431523)) (lf 13356277955) (lf 140202699612319)) (node (node (lf 101715094446217) (lf 3440925) (lf 101715094446217) (lf 101715094446217)) (lf 97318457409704) (lf 120410282221763) (lf 13134568224772871192612)) (node (node (lf 14966595743) (lf 3293515) (lf 14966595743) (lf 14966595743)) (lf 33539064487979) (lf 14295916739) (lf 1630363545496207434)) (node (node (lf 125905424130211) (lf 3416479) (lf 125905424130211) (lf 125905424130211)) (lf 35738356244511) (lf 122610245066955) (lf 203416228479026))) (node (node (node (lf 29138736029715) (lf 1157564759124410592) (lf 29138736029715) (lf 29138736029715)) (node (lf 7315365933) (lf 2080894) (lf 7315365933) (lf 7315365933)) (lf 13758931139) (lf 12986944728738600517664)) (node (node (lf 120407194837147) (lf 3457321) (lf 120407194837147) (lf 120407194837147)) (lf 12148170899) (lf 13758980293) (lf 1892455)) (node (node (lf 10625612834976808796184) (lf 3277149) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 855787295844221082) (lf 12544200349672429731860) (lf 7315693645)) (node (node (lf 3154452519) (lf 116558433779736) (lf 3154452519) (lf 3154452519)) (lf 106115691405471) (lf 51133398294557) (lf 206716307046488))) (node (node (node (lf 117108525703317) (lf 3514795) (lf 117108525703317) (lf 117108525703317)) (node (lf 4228259887) (lf 136354877866086) (lf 4228259887) (lf 4228259887)) (lf 127007486173379) (lf 141302345441441)) (node (node (lf 6241361947) (lf 3359031) (lf 6241361947) (lf 6241361947)) (lf 103916265447589) (lf 6375989323) (lf 9076870068535266394310)) (node (node (lf 1335331) (lf 3359079) (lf 1335331) (lf 1335331)) (lf 68723839311925) (lf 990910679573102740) (lf 909391)) (node (node (lf 57727112241189) (lf 126455112319016) (lf 57727112241189) (lf 57727112241189)) (lf 11806208975238779502624) (lf 139103053766869) (lf 208915598770268)))) (node (node (node (node (lf 1417373) (lf 1720444884026638398) (lf 1417373) (lf 1417373)) (node (lf 6789194545579406164104) (lf 125356808634426) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 9445602264933595545760) (lf 53332690034719)) (node (node (lf 18143619751945) (lf 3277077) (lf 18143619751945) (lf 18143619751945)) (lf 1450033) (lf 972891882010476680) (lf 15369789603)) (node (node (lf 2214846491) (lf 3195205) (lf 2214846491) (lf 2214846491)) (lf 136901614280857) (lf 14027448525) (lf 16712016103)) (node (node (lf 29139809902627) (lf 3252619) (lf 29139809902627) (lf 29139809902627)) (lf 139101174472861) (lf 52232909905995) (lf 7449944145))) (node (node (node (lf 3422773267) (lf 1153061708313116862) (lf 3422773267) (lf 3422773267)) (node (lf 102266125508770) (lf 123159530176596) (lf 102266125508770) (lf 102266125508770)) (lf 13624729795) (lf 1144037465621381278)) (node (node (lf 6789122479188201341064) (lf 3277089) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1466419) (lf 119860593516738) (lf 128108474425509)) (node (node (lf 12819095703) (lf 3342673) (lf 12819095703) (lf 12819095703)) (lf 11584834534455804051482) (lf 981901281160872082) (lf 1630363544824922154)) (node (node (lf 99517413531813) (lf 3539325) (lf 99517413531813) (lf 99517413531813)) (lf 8523358271) (lf 999920078253867210) (lf 1859795))) (node (node (node (lf 29139004497941) (lf 1157563659344150720) (lf 29139004497941) (lf 29139004497941)) (node (lf 12684992683) (lf 136354072559706) (lf 12684992683) (lf 12684992683)) (lf 125907840311491) (lf 123710025212121)) (node (node (lf 102815008776339) (lf 3244331) (lf 102815008776339) (lf 102815008776339)) (lf 1482805) (lf 14832771277) (lf 13208337187768711561254)) (node (node (lf 106113677910169) (lf 3375457) (lf 106113677910169) (lf 106113677910169)) (lf 1548349) (lf 119311307530389) (lf 68726792429645)) (node (node (lf 6912598055) (lf 126454038577176) (lf 6912598055) (lf 6912598055)) (lf 140200551866543) (lf 68725987057749) (lf 136905775456441))) (node (node (node (lf 954848893111279762) (lf 3211529) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 7449468971) (lf 139654620758136) (lf 7449468971) (lf 7449468971)) (lf 15637995717) (lf 9445746397716005191840)) (node (node (lf 4093878293) (lf 3359035) (lf 4093878293) (lf 4093878293)) (lf 846777897163571364) (lf 7449862223) (lf 9076870068535266164902)) (node (node (lf 6644080675) (lf 3359083) (lf 6644080675) (lf 6644080675)) (lf 68723570810909) (lf 66526426865689) (lf 7449927727)) (node (node (lf 10920940892388331929608) (lf 102266661453876) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 106115691421857) (lf 123709890928845) (lf 1711436585126035516))))) (node (node (node (node (node (lf 1335443) (lf 139104127525053) (lf 1335443) (lf 1335443)) (node (lf 101716705222823) (lf 123157382692916) (lf 101716705222823) (lf 101716705222823)) (lf 106115691323553) (lf 139103053717709)) (node (node (lf 2080579607) (lf 3260685) (lf 2080579607) (lf 2080579607)) (lf 11879702699) (lf 15638143175) (lf 6913040483)) (node (node (lf 10537361557) (lf 3277117) (lf 10537361557) (lf 10537361557)) (lf 4228276263) (lf 13893198023) (lf 57731273498665)) (node (node (lf 11208532131) (lf 3375473) (lf 11208532131) (lf 11208532131)) (lf 106115557187741) (lf 16711885013) (lf 7449927727))) (node (node (node (lf 1433759) (lf 141304358953151) (lf 1433759) (lf 1433759)) (node (lf 8560118009301034107016) (lf 116561118134336) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 4765294659) (lf 12913153249393756454942)) (node (node (lf 101715094462613) (lf 3408153) (lf 101715094462613) (lf 101715094462613)) (lf 4362477613) (lf 1663051) (lf 57731139264549)) (node (node (lf 6375596059) (lf 3211591) (lf 6375596059) (lf 6375596059)) (lf 864792845361676440) (lf 6107603027) (lf 15638241449)) (node (node (lf 55528894308389) (lf 3473785) (lf 55528894308389) (lf 55528894308389)) (lf 9298023808194401697948) (lf 12765561280206010400794) (lf 1657385143260479536))) (node (node (node (lf 10403111059) (lf 141304358969569) (lf 10403111059) (lf 10403111059)) (node (lf 4094009387) (lf 139652204838996) (lf 4094009387) (lf 4094009387)) (lf 8338874188302428700867) (lf 53332690051105)) (node (node (lf 7969822190145161560200) (lf 3162407) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 483379) (lf 7315497035) (lf 128108474179749)) (node (node (lf 35736342749209) (lf 3473749) (lf 35736342749209) (lf 35736342749209)) (lf 105016045559963) (lf 51132995624981) (lf 892973)) (node (node (lf 1026915284316102818) (lf 3473791) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 8523341883) (lf 1810525) (lf 16712130791))) (node (node (node (lf 10182981046451145187346) (lf 3227907) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 12684992677) (lf 136354475212896) (lf 12684992677) (lf 12684992677)) (lf 125908377247941) (lf 141302345490641)) (node (node (lf 981871590655615122) (lf 3309873) (lf 981871590655615122) (lf 981871590655615122)) (lf 1387137825643986964) (lf 8707854109071898132676) (lf 131407277777063)) (node (node (lf 123708011454621) (lf 3539297) (lf 123708011454621) (lf 123708011454621)) (lf 33539064504365) (lf 121510599237781) (lf 138554371768492)) (node (node (lf 127005338427555) (lf 102265856147496) (lf 127005338427555) (lf 127005338427555)) (lf 1144019871287591070) (lf 68725718556701) (lf 1153058410315186392)))) (node (node (node (node (lf 1122313) (lf 139104060407996) (lf 1122313) (lf 1122313)) (node (lf 101716705222821) (lf 138550545711156) (lf 101716705222821) (lf 101716705222821)) (lf 141300197728441) (lf 9298167940976811344028)) (node (node (lf 10201784466) (lf 3211535) (lf 10201784466) (lf 10201784466)) (lf 11745452199) (lf 15638077637) (lf 843875)) (node (node (lf 12684894365) (lf 3408193) (lf 12684894365) (lf 12684894365)) (lf 170427658059798) (lf 16040714439) (lf 8121032805)) (node (node (lf 11476983971) (lf 3482023) (lf 11476983971) (lf 11476983971)) (lf 139100906021045) (lf 15101272217) (lf 140203773452463))) (node (node (node (lf 1204243) (lf 140204310388959) (lf 1204243) (lf 1204243)) (node (lf 3959775267) (lf 125357211287616) (lf 3959775267) (lf 3959775267)) (lf 5033746499) (lf 140202833862863)) (node (node (lf 88520954912905) (lf 3195163) (lf 88520954912905) (lf 88520954912905)) (lf 106114751783085) (lf 12175256455500821782594) (lf 13134568226422340206660)) (node (node (lf 10805829787) (lf 3162443) (lf 10805829787) (lf 10805829787)) (lf 1116998273120665752) (lf 6107586579) (lf 7315677227)) (node (node (lf 10773348927599102173218) (lf 3219847) (lf 10773348927599102173218) (lf 10773348927599102173218)) (lf 1564735) (lf 121510733439179) (lf 811091))) (node (node (node (lf 14161240211) (lf 141304224751809) (lf 14161240211) (lf 14161240211)) (node (lf 7315267629) (lf 1884262) (lf 7315267629) (lf 7315267629)) (lf 55531042086981) (lf 53332555800609)) (node (node (lf 50031738707987) (lf 3375401) (lf 50031738707987) (lf 50031738707987)) (lf 3959840787) (lf 7315497029) (lf 1044961022799544484)) (node (node (lf 53328528777241) (lf 3391835) (lf 53328528777241) (lf 53328528777241)) (lf 105015911276699) (lf 48933972254741) (lf 8389501005)) (node (node (lf 1368103) (lf 98966247473176) (lf 1368103) (lf 1368103)) (lf 8523341855) (lf 53332555816989) (lf 206716307046488))) (node (node (node (lf 117108525670547) (lf 3416479) (lf 117108525670547) (lf 117108525670547)) (node (lf 1433647) (lf 136354743648356) (lf 1433647) (lf 1433647)) (lf 13893165251) (lf 123709890961569)) (node (node (lf 2214830107) (lf 3473717) (lf 2214830107) (lf 2214830107)) (lf 103915996995749) (lf 6376005711) (lf 135805726941351)) (node (node (lf 1008911880453079196) (lf 3457381) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 68723570860061) (lf 990910679573217428) (lf 1957999)) (node (node (lf 126455515504802) (lf 119858042454056) (lf 126455515504802) (lf 126455515504802)) (lf 35738221944865) (lf 139103322218715) (lf 1153058409375531192)))) (node (node (node (node (lf 11275534473) (lf 210015244632158) (lf 11275534473) (lf 11275534473)) (node (lf 128105521160357) (lf 1523770) (lf 128105521160357) (lf 128105521160357)) (lf 141300197630113) (lf 1826911)) (node (node (lf 18143619768341) (lf 3326223) (lf 18143619768341) (lf 18143619768341)) (lf 16040452263) (lf 15638143185) (lf 811043)) (node (node (lf 14832607389) (lf 3522881) (lf 14832607389) (lf 14832607389)) (lf 136902151184565) (lf 6510223439) (lf 136904835916005)) (node (node (lf 15235113123) (lf 3473779) (lf 15235113123) (lf 15235113123)) (lf 106115557138589) (lf 1794139) (lf 139654017433774))) (node (node (node (lf 5570207763) (lf 1153061708850118878) (lf 5570207763) (lf 5570207763)) (node (lf 102816082649251) (lf 139650862661696) (lf 102816082649251) (lf 102816082649251)) (lf 13624713411) (lf 1144037465621479630)) (node (node (lf 119307280490633) (lf 3490077) (lf 119307280490633) (lf 119307280490633)) (lf 105564995961004) (lf 120410416439491) (lf 13134568226422339960868)) (node (node (lf 10671579287) (lf 3342667) (lf 10671579287) (lf 10671579287)) (lf 33539064422427) (lf 14295916691) (lf 1630363545496207402)) (node (node (lf 99517413499043) (lf 3441021) (lf 99517413499043) (lf 99517413499043)) (lf 69823350956091) (lf 122610245066907) (lf 2023651))) (node (node (node (lf 46730922074131) (lf 1157564759124410560) (lf 46730922074131) (lf 46730922074131)) (node (lf 90673421238059478307651620) (lf 123159932829786) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 14295802051) (lf 12986944728738600452128)) (node (node (lf 102814874558611) (lf 3522857) (lf 102814874558611) (lf 102814874558611)) (lf 12550824099) (lf 14832738507) (lf 61029808365607)) (node (node (lf 10625756950164884652056) (lf 3342685) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 855787295844155546) (lf 12544182333624451366932) (lf 7315693613)) (node (node (lf 56628003282983) (lf 1245208) (lf 56628003282983) (lf 56628003282983)) (lf 140200686117051) (lf 68725718605901) (lf 206716307046488))) (node (node (node (lf 117110136316053) (lf 3547567) (lf 117110136316053) (lf 117110136316053)) (node (lf 7449485359) (lf 138553901154406) (lf 7449485359) (lf 7449485359)) (lf 126457663250626) (lf 141302345375905)) (node (node (lf 2214830101) (lf 3408183) (lf 2214830101) (lf 2214830101)) (lf 103916265447573) (lf 7449731147) (lf 9076870068535266394278)) (node (node (lf 2617548835) (lf 3408231) (lf 2617548835) (lf 2617548835)) (lf 68723839311917) (lf 1777753) (lf 909359)) (node (node (lf 10920688686960707141640) (lf 136350717116456) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 1441187619047604256) (lf 121510733455517) (lf 208915598770236)))) (node (node (node (node (lf 1679517) (lf 1720444884026638398) (lf 1679517) (lf 1679517)) (node (lf 8560118009301034123428) (lf 126456320278586) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 9445602264933595480224) (lf 69825498701903)) (node (node (lf 10330573015638421454868) (lf 3162391) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 3288719401) (lf 1044949476048404616) (lf 15504007363)) (node (node (lf 2214846487) (lf 3227973) (lf 2214846487) (lf 2214846487)) (lf 106115288604825) (lf 15101206735) (lf 136904835915945)) (node (node (lf 55528088969251) (lf 3375481) (lf 55528088969251) (lf 55528088969251)) (lf 139100905971885) (lf 52232909840411) (lf 7449944113))) (node (node (node (lf 10134659219) (lf 1148553160883421374) (lf 10134659219) (lf 10134659219)) (node (lf 102266259726498) (lf 125358553464916) (lf 102266259726498) (lf 102266259726498)) (lf 14161600707) (lf 1144036915530023070)) (node (node (lf 7969714099905612644488) (lf 3178789) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 434227) (lf 1679437) (lf 130307497681061)) (node (node (lf 14966579351) (lf 3162451) (lf 14966579351) (lf 14966579351)) (lf 11584825526706189451290) (lf 1744981) (lf 1941613)) (node (node (lf 125905692598437) (lf 3359103) (lf 125905692598437) (lf 125905692598437)) (lf 69823350956079) (lf 999920078253867162) (lf 1859763))) (node (node (node (lf 46731190542357) (lf 3162371) (lf 46731190542357) (lf 46731190542357)) (node (lf 15906218155) (lf 138553095848026) (lf 15906218155) (lf 15906218155)) (lf 125908377182403) (lf 123710025212113)) (node (node (lf 120407194820755) (lf 3309867) (lf 120407194820755) (lf 120407194820755)) (lf 33538661834789) (lf 15906513101) (lf 13208364209366475784230)) (node (node (lf 123705863954585) (lf 3408225) (lf 123705863954585) (lf 123705863954585)) (lf 35738222026805) (lf 121510330785989) (lf 68726792429613)) (node (node (lf 10847144907794660253730) (lf 136349643374616) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 140200551866527) (lf 53332555767837) (lf 141303956185305))) (node (node (node (lf 954862087519248530) (lf 3227913) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 4228243495) (lf 139654889193596) (lf 4228243495) (lf 4228243495)) (lf 13356277897) (lf 9445746397716005126304)) (node (node (lf 6241361941) (lf 3391803) (lf 6241361941) (lf 6241361941)) (lf 846777897163571348) (lf 14027448523) (lf 9076870067985174806694)) (node (node (lf 2886000675) (lf 3391851) (lf 2886000675) (lf 2886000675)) (lf 95507501207548606221221916) (lf 66526963769369) (lf 8523735119)) (node (node (lf 10920940892388331913224) (lf 105565196386356) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 141300197744829) (lf 139103322218709) (lf 1711436585126035516))))) (node (node (node (node (node (lf 1597587) (lf 140754468831452) (lf 1597587) (lf 1597587)) (node (lf 128104984289447) (lf 125356405981236) (lf 128104984289447) (lf 128104984289447)) (lf 141300197744817) (lf 139103053717661)) (node (node (lf 2080563219) (lf 3293453) (lf 2080563219) (lf 2080563219)) (lf 11879702695) (lf 14564253833) (lf 827491)) (node (node (lf 12684861595) (lf 3277119) (lf 12684861595) (lf 12684861595)) (lf 4228177943) (lf 14966972619) (lf 8121032807)) (node (node (lf 11476967587) (lf 3408241) (lf 11476967587) (lf 11476967587)) (lf 139101174472891) (lf 14564368537) (lf 8523735119))) (node (node (node (lf 1695903) (lf 141304358887647) (lf 1695903) (lf 1695903)) (node (lf 1400875) (lf 1572928) (lf 1400875) (lf 1400875)) (lf 5033730115) (lf 123710025195727)) (node (node (lf 119307280507029) (lf 3424537) (lf 119307280507029) (lf 119307280507029)) (lf 4362477609) (lf 6107537483) (lf 59930162520133)) (node (node (lf 4228112407) (lf 3227975) (lf 4228112407) (lf 4228112407)) (lf 1116998273120764072) (lf 5704933443) (lf 16712016041)) (node (node (lf 55528894341157) (lf 3506553) (lf 55528894341157) (lf 55528894341157)) (lf 9298023808194401632412) (lf 122610379350227) (lf 1657385143260282928))) (node (node (node (lf 12013723795) (lf 141304358969537) (lf 12013723795) (lf 12013723795)) (node (lf 7315234859) (lf 1785946) (lf 7315234859) (lf 7315234859)) (lf 1613893) (lf 53332690018385)) (node (node (lf 1269787) (lf 3211559) (lf 1269787) (lf 1269787)) (lf 417827) (lf 5436448837) (lf 130307497435301)) (node (node (lf 53328528793625) (lf 3490133) (lf 53328528793625) (lf 53328528793625)) (lf 103916399648923) (lf 46734814781461) (lf 8389501029)) (node (node (lf 1026919682362613922) (lf 3506559) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 69823216705583) (lf 53332555817045) (lf 17114783975))) (node (node (node (lf 99516071190675) (lf 3260675) (lf 99516071190675) (lf 99516071190675)) (node (lf 15906218149) (lf 138553498501216) (lf 15906218149) (lf 15906218149)) (lf 1026937276964839618) (lf 123710025113761)) (node (node (lf 981886983952629915) (lf 3375413) (lf 981886983952629915) (lf 981886983952629915)) (lf 11363464594523139899412) (lf 1695823) (lf 135805324288167)) (node (node (lf 123708011454617) (lf 3375461) (lf 123708011454617) (lf 123708011454617)) (lf 33539064504349) (lf 121510330671253) (lf 130307430383788)) (node (node (lf 95668787273890) (lf 105564391079976) (lf 95668787273890) (lf 95668787273890)) (lf 1144019321196232862) (lf 105180088500219139439820828) (lf 1153058410315186360)))) (node (node (node (node (lf 17716936713) (lf 1153060608667254972) (lf 17716936713) (lf 17716936713)) (node (lf 97318121808009) (lf 139650057355316) (lf 97318121808009) (lf 97318121808009)) (lf 106115557105825) (lf 9298167940976811278492)) (node (node (lf 10604445847) (lf 3244303) (lf 10604445847) (lf 10604445847)) (lf 12819226795) (lf 15638143173) (lf 6913024067)) (node (node (lf 14832378013) (lf 3440961) (lf 14832378013) (lf 14832378013)) (lf 170428463366166) (lf 16040845519) (lf 7047258153)) (node (node (lf 12013854883) (lf 3359091) (lf 12013854883) (lf 12013854883)) (lf 139100906021037) (lf 136904298930329) (lf 139654017630414))) (node (node (node (lf 1543675923) (lf 140204310388927) (lf 1543675923) (lf 1543675923)) (node (lf 10994520702001000833058) (lf 126456722931776) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 5570617411) (lf 140202833862815)) (node (node (lf 101715631349909) (lf 3244315) (lf 101715631349909) (lf 101715631349909)) (lf 106114751783081) (lf 113813212455107) (lf 13134568226422340206628)) (node (node (lf 10805829783) (lf 3195211) (lf 10805829783) (lf 10805829783)) (lf 1531963) (lf 12470404363979179180050) (lf 7449894955)) (node (node (lf 95119098552483) (lf 3375485) (lf 95119098552483) (lf 95119098552483)) (lf 4362592315) (lf 121510733439131) (lf 811059))) (node (node (node (lf 7748434236364146507923) (lf 141304224555201) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4094009381) (lf 2031736) (lf 4094009381) (lf 4094009381)) (lf 1459212463857246274) (lf 53332555735073)) (node (node (lf 10404224882845128286226) (lf 3408169) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12550840499) (lf 7315628109) (lf 1062975421309026468)) (node (node (lf 53330676293661) (lf 3440987) (lf 53330676293661) (lf 53330676293661)) (lf 105015911211163) (lf 51132995510293) (lf 8389500973)) (node (node (lf 2751782947) (lf 102264782405656) (lf 2751782947) (lf 2751782947)) (lf 96114251527134608856825886) (lf 51133398294605) (lf 25233924200))) (node (node (node (lf 117110136283283) (lf 3449251) (lf 117110136283283) (lf 117110136283283)) (node (lf 3288719403) (lf 138553766936676) (lf 3288719403) (lf 3288719403)) (lf 15503777987) (lf 141302345474257)) (node (node (lf 1946378261) (lf 3506485) (lf 1946378261) (lf 1946378261)) (lf 103915996995733) (lf 7449747535) (lf 131407143297191)) (node (node (lf 1008911880453079192) (lf 3506533) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 35738221977645) (lf 972894631594852500) (lf 909415)) (node (node (lf 1384489) (lf 123156577386536) (lf 1384489) (lf 1384489)) (lf 1441187619047702576) (lf 123709890977949) (lf 2072701)))) (node (node (node (node (lf 630813) (lf 210015244632126) (lf 630813) (lf 630813)) (node (lf 101716705222793) (lf 119859250413626) (lf 101716705222793) (lf 101716705222793)) (lf 7121298999747529801888) (lf 53332690034767)) (node (node (lf 13745439023113) (lf 3178773) (lf 13745439023113) (lf 13745439023113)) (lf 16040583343) (lf 15638143113) (lf 15504023779)) (node (node (lf 8117414157133615939732) (lf 3547567) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 101716973658265) (lf 6510223437) (lf 15638257893)) (node (node (lf 8338730055520019054755) (lf 3506547) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 139101174472885) (lf 52233044189259) (lf 7449976937))) (node (node (node (lf 1812127763) (lf 1153061708850118846) (lf 1812127763) (lf 1812127763)) (node (lf 95669055742114) (lf 1736788) (lf 95669055742114) (lf 95669055742114)) (lf 14161584323) (lf 1008928926708908190)) (node (node (lf 119309428007061) (lf 3178785) (lf 119309428007061) (lf 119309428007061)) (lf 105564995961000) (lf 113263389532354) (lf 130307766132963)) (node (node (lf 12819095707) (lf 3178833) (lf 12819095707) (lf 12819095707)) (lf 34638576115755) (lf 14698569923) (lf 1630363545496010794)) (node (node (lf 125905692565667) (lf 3473789) (lf 125905692565667) (lf 125905692565667)) (lf 4362592303) (lf 122610245001371) (lf 2023635))) (node (node (node (lf 46731190509587) (lf 1157564759124213952) (lf 46731190509587) (lf 46731190509587)) (node (lf 11879686315) (lf 125358956118106) (lf 11879686315) (lf 11879686315)) (lf 15369543875) (lf 12986944728738332016672)) (node (node (lf 120407060603027) (lf 3162411) (lf 120407060603027) (lf 120407060603027)) (lf 12550824083) (lf 15906480331) (lf 13208364209916567371846)) (node (node (lf 10625756967207516225564) (lf 3318163) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 846779546229620890) (lf 12544200348022960848916) (lf 8389501005)) (node (node (lf 6912548903) (lf 123155503644696) (lf 6912548903) (lf 6912548903)) (lf 140200686117039) (lf 68725718605853) (lf 141303956300009))) (node (node (node (lf 117110136348821) (lf 3383707) (lf 117110136348821) (lf 117110136348821)) (node (lf 3154468903) (lf 139653412798566) (lf 3154468903) (lf 3154468903)) (lf 14027382981) (lf 9445746397716005191888)) (node (node (lf 4093911069) (lf 3424567) (lf 4093911069) (lf 4093911069)) (lf 101716973625493) (lf 6375989319) (lf 8781695141208057757862)) (node (node (lf 2885984291) (lf 3424615) (lf 2885984291) (lf 2885984291)) (lf 68723839311901) (lf 66526963769429) (lf 8523735143)) (node (node (lf 10920940892388331929636) (lf 138549740404776) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 1441187618913386528) (lf 139103053766861) (lf 208915598639164)))) (node (node (node (node (lf 1679533) (lf 1720444884026638398) (lf 1679533) (lf 1679533)) (node (lf 8560081976655523119240) (lf 136351925076026) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 9445602264933327044768) (lf 69825498701855)) (node (node (lf 10330573015638421438472) (lf 3211543) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 4362477615) (lf 1044953874094915720) (lf 15504007331)) (node (node (lf 4228128799) (lf 3293509) (lf 4228128799) (lf 4228128799)) (lf 136902151184553) (lf 15101206733) (lf 15638257833)) (node (node (lf 55528894275619) (lf 3408249) (lf 55528894275619) (lf 55528894275619)) (lf 139100905971869) (lf 50033349713947) (lf 7449747505))) (node (node (node (lf 10403094675) (lf 141304359002361) (lf 10403094675) (lf 10403094675)) (node (lf 1417261) (lf 126458065109076) (lf 1417261) (lf 1417261)) (lf 15235342531) (lf 1843297)) (node (node (lf 7969822190145161576596) (lf 3227941) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 3959857203) (lf 5436448843) (lf 125909316706469)) (node (node (lf 14966841503) (lf 3375445) (lf 14966841503) (lf 14966841503)) (lf 11584834533905444192282) (lf 48933972369477) (lf 893029)) (node (node (lf 125906229469349) (lf 3383707) (lf 125906229469349) (lf 125906229469349)) (lf 69823350956063) (lf 999920078253801626) (lf 1728691))) (node (node (node (lf 46732801155093) (lf 3187075) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879686309) (lf 139652607492186) (lf 11879686309) (lf 11879686309)) (lf 14295867589) (lf 141302345490653)) (node (node (lf 120409073901723) (lf 3457325) (lf 120409073901723) (lf 120409073901723)) (lf 29140480991253) (lf 14832738501) (lf 128108608643239)) (node (node (lf 123708011454623) (lf 3440993) (lf 123708011454623) (lf 123708011454623)) (lf 35738222026797) (lf 121510330785941) (lf 139104127590605)) (node (node (lf 96218610196643) (lf 138548666662936) (lf 96218610196643) (lf 96218610196643)) (lf 864796144299262110) (lf 68725987057741) (lf 141303956185273))) (node (node (node (lf 954862087519273109) (lf 3178765) (lf 954862087519273109) (lf 954862087519273109)) (lf 7449468967) (lf 14564335815) (lf 9445746397715736690848)) (node (node (lf 6241624093) (lf 3440955) (lf 6241624093) (lf 6241624093)) (lf 828761849185206420) (lf 14027448519) (lf 1908841)) (node (node (lf 3422871587) (lf 3441003) (lf 3422871587) (lf 3422871587)) (lf 95509714830349899919622172) (lf 15101272277) (lf 8523735087)) (node (node (lf 97318121824421) (lf 116560312827956) (lf 97318121824421) (lf 97318121824421)) (lf 106115691389105) (lf 123709890928797) (lf 141304224653533))))))
set_option maxRecDepth 524288 in
private def p2441063 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a1c3a4844d0d5931fe3a387f498fb0b143d94c7b86b60bea63cc83f100d31de1dd8c7586122ebc47b4c738d0e1cfc38686ac98e3000c4638861935a2182637c15107ed2b0e561802298db093c12483f698d70af41854c698e761cd426284ac98cf05241dc83f498cb0d741f84c6383ae1b62630c2bf06ba0b8262fc7811815317643f801898b70dcc62cc7f718af2e0c3e84c558e82314e55089a098a3017c2a9485f875a0d4242ec85f10b9313e3a387f298971f3402f8c4b134d31364dc8c4b90e6154a624c3730fed311e02f82e2988b08a411685a30b420324621c0cd188312ac2538abe90370ed440d492d935624b21d2c43509a6119a1d1c3a500360e8a61fc5310b7930f63fb89af187721dc4de8ab096c30e6c5b04c3989ba13643644c3783ca1be261ac1e50de930ce61986010ebe201a619cb8b100e20243018b60986320d441c83d916151dae27180210c061daa617c58b149130b626f84669857292c3808a4c984f308c3af8761184d30a634b86cc984f2b2c0108c258736202a611c80710120e64565c5f9159525ee3fd89af10ee25ec4c787330b361eca610c31d02ce030a60fc39705f9307623886f297db26943e748f191e22fb43e74b5387762d4a572c86d12ba194a4b4cae512d1306e4cf87ce9833270c60bcba90f992b9657287ce982b004c0614c1388c615ca608cb5b133d303e1328020981b004c0604c0b8776205a604c683039a1bd2603c31b0fd1301618d87e69807259c3bb8877137a207a600c7f317ff2d244d74bfd8e7a1e9a5fdc7210fd52fe61dd881897ef16443f64bf58b221faa5f9cb1d12cd241e4488983120d2fc61b18bef8e821fd25b4c2bd16d12ede2768bb697db21d44d44895859e0e0417d486b804621ac44a4beb86d20cea5f4cbd910292f9e43b89bd17cb1dc440a4be381c2170a5f0c7b10aa92f7e15e82e497bb03841ac4bdb872e202a46ac87511a92d4e5a987ce91a3268c4684bd99692259a5ebc7270fd52f565e887f697a7118c3644bd1953e23aa5e7ca9f12852f363bb8bcb8d0a1b5a5e4c6850db52f1e34686d8978b1a143bb87010db12236446878900452f0e3c58834978320544adcb4912b52efe149802a90df21bc4af4bbd921a0fc25ddc8e912192ee630e8657176f13bc40a490392060dfa5dac3150fd123a64d988e8976726cc4b448a992c622a25d8cb5315352ebe59788168dbb1e0436e4bad88be15a2479c8f3137e242a5d5ca9b175321bc4d04ba79342268c4874ba5827e0f925d1c787102d2e8601180d1111a22b64d688ac973f1d443808b1897372e6c4734b9d8f0220525cdc877137a20625ccc38d06a52e5e17c86ce972b26944bc86d89727119401048d386c61fda438c87111a52e463d988e7137e263a5c7c7210fc92e3622c856897171d840104b898e3a2e1e18f87e6970b22b44d6889e9707267c5c0c9b313612dfe2e5886d13621fda5bec8510fc92dee18a87e695670f545594b7990da25d25bbc72716b12dd639387e496e7186440c4b3b86122cec4794b6d8a622db25b8c877137a205a5b7c7270fcd2db62f485bc96d721d44784b6596ca25025b4c2e516cf23a45b2c86d16c7267c3e84b61873200824a3c99f136623a4172487390e6251a5afc84d0fd12d7617288ef928e258c4774b5b936625025acc3190fd52d5e3588b5592da23b25a9c99d16a321dc4de8b2a969f0c440df821c969b1ddc3ea8817169726745a4c9bf13792d1e22b800a968b1ac45a1cae70fa52d063de82fa967f172c3fb4b3d937a2cee43b8b39933a1f42464c99b11912cde19c88fb90ee23ea59ac843100d2cce38a87e4966316143f24b2f9346270a493c99b124d2cb643b898f0d1a1eca595c781102d2ca623186ce964f11a436b4b2595ca23a2591c84316430e5c4044b1f857e0da41704b1d937e25ca58dc4df00412c6634286ae962f1f0c422858f0fd12c561c9802095df13545774b13857a26f44e1887710de239c48588f705c60fc404a830a962309bc1174b0f884e13042568451161b24b44d589189617143457d4b098f1a14340154b078d0e1cfc39a4b0583c21c7437c4b038f8a1f02580c6870e8e1cca57fc9af15fb26fc4bd4afb852e00aa57cc23100552bde26b825d00412bd60e6819695e708d41ac4af18ede298a577c4d7100d2bb63df83470b792bae118835495d31a6c3e04ae792d22b964d9899e95c70c2436c8ae191f225e64c6897895bf07640ed8aa7954e000a56ec0510aa52b6e0cc86ce95b301441724ad781c216f256ac3d306a525b6438896c95a7075c1844821901220843e04ad186a61ee441b4acf8c662b36318802a957b000c0d38abc959717dc0104ac985aa2b1e16b800a958b1f0c41f883895872234440c01910c7218c4404ac18ede1b6242ec85d00052afe0018abd803221744d5887e95770c2455cc99d156f26fc4794ab58e1a1aba559c2cf07020d4a558c3c5102d2abe3a88aad86e61fd2555c46d155312d42224aa7804621844d6888c954b22340114aa380a2013a550c7f3153f21bc4da4a9d931e26fc4ce4a9b8e0e1f3a54cc70d0f9d2a5e37f8a9588c61b32549c1b105fd2a4603a856e951f2a043e84a8d8e0e1f32545c1bf0d992a263838a3e950f15d45408a8588c615a2541ca8314da1c045394a838e1a1c1c5354a81949e28dc53fc5771491) (q (ReplayFast.packedGroup 6 0xa433c8670005219643280029ae31c046b843cf8eee0f3a5f9c68517e52a3e5478a6499cb012c6724d5d8a72357268dc5391a352a1e3e58a868dbb1a3436e4de1864637826d1c7171b452e1e3918b869bab0c8c6ea4b99859e2e62671c70519c530de34f8c36960b1a7c5824ddd84b237726f1c84d1bc5370e18a889496230c446e1424184822c426c5c4d31b1538b639187ea9c5706c40dd82369c531ebc16381a90d5d389e12b82b49c4b05441f84e23822a184c710c01f0755387e1c38ca49c3b341c40b49a19386268c4d08a989c370eb469f4981931a260270cc2030939385e1e588169c2b004c0624b898f8a2e22475c9a311d536ee3648dbb0d95384e0de86ca92fb26cc4be4e118206106a707c7c7106d38363e28b6e9c171f0c41b4e0988c21b42703c7d1136326c44cf4e0582720d4a445c88b0045380e12e82369c0317846ffc37b0fed37f6140827f061137ee1e68df98c3e20626fbc05b06f60b8a6facd411311221e00c8957110d37ce3d686ac9be31efc1a94def81b6002a6f6c5cb147136ce6d987a299f318642e58cf89bd71a1451e486190c2000a48fc957123d37a62e58cf690c70aa400c886311c5379e00c844f110624764cd891c9bcb009411b491b935a246a6f1c387101137863938bf69bbf00fc082807c9bbb061c0e44ddb802602ea6ecc259046d33ae2898cea9baf063c0c683509bab004c2c880c29ba7172c3f94dd1839a08724d8c9b313621fd26e7c5750fd5373612c83509b97076434886d8920f147c33c43cf8ef21dec0118907079d372626b87689ab318546ac4dc78e7e1e926e2c4570d91370e0df88949b830d6c20c4d5f85ae357a6dcc4691b7136fe096810302d536f61138b069b7706cc5a34db98a26126a6dbc7a503320a6c10d49858ea236d24b9c98512e536d63d28db38fea36c65c089868ecb118436447638ec6007c3b24ce5809a3392491c9ab124536be35786b50d12113a6d6c70f196536ae16283c5067536a600e801b0ecd369e29885f3101630fc6d2c5bb04d2041c57780209b471a5c1f1c4710df10f861f1802507c12ebe4da895f0bc21fdc07b865292ef2ebc4bb4da1852208da6cfcb2505c1367630386050041366e30086030041085610a82130945366600e801f0741365e17f82fb022201ea6cac2c51b270ebc184499193221eca571c68d15c536460d986ca9b1b06946c68ce29b1f001c0048d54888316f42df8441096d222e4d5888a9b1b2d541704d8b886a12da5f9c6d717e61ab26c4c83d106a0f5442d4d8798ae1fca6c2c2bf05c1360e41f87c310692a8615387aa92d71ab4550896a9b031c043564d7f85ee1b326bec7f31af72f3c2a849439346250a6bcc9a312d5229e4d188a69aef211c3f44d7582a20a9c1fa4d7383161a82670c6850e0a33826b8c751179a342c3f94d6f8d1a1e046314d6d936a23dc1854d6b80de0bf26b4c1bf0435359e02580e29acb31543e74d63863a105a6b0c3ad102d357e02283529abb001c0228c9e9ab7054432c4d598f9a2d2c40a4d579a7a20626aac2d90f812cbe3d98815165e264a6a9c701179a331c40c4d518c322f926a7ccc71029353638d87ea9a97078437a4d499a1a1f3a4dec9bf137a351e3b888169a8b234c6a1c9b51a83268c4d087ce9a7f205c69ecb4b0f9d34ee3d4898b931a262a69cc7cd1822154269bc7170d9134d6420867e9a671a5c0df87190d9934c61da88169a5f1cfc6954d2d800a002429d4d2b8d0e1aba447c88f004534a662987cc9a4f1f8c20f496192c62582436c86d136233da692c4550add348e57f87349a43267c54d4d1f846e0d5268ec46f0889346e00380e1193d34663a087a49a2f16143f44d1586d21fda689c86d13623122688c6ff0f9d343e54c8d0d8ea2314a685cb1d135d34263d18d07937a26164df898497cf2f9c4d74d05859e0d4a681c2d5046d34065ff87f699ff1fcc67ecbff10292eae5d589b499f7335c3e74cf997ca21de4de8877135e33de3a087f299eb2e044ae4cf38ede1a3436b4cf1857a0b82677c73d1011339e0288ce699db01bc180486f8afa21ba675c469094133a619380750659339e223856e99cb2b943e04ce3834a2c62670c1a50d61337e2bb87cc99bb15dc3e84cdb8e7a1ab266cc7d119af2f9c4ce4cd58aee2a32669c579196d334602f82e4999f1a146314b7983ae1ecc36c8b79132133361dd8bf919970c24664c9c311ef268c47b4cc7938633164d1897699871c6c3f24b6596ca154a625c57b189533062bd87d0997f0d7419d40ab816e02ac0274c7d98fa0c244c889b311e932f64ce82bd131f21dc4c787b295cb001400386a092832b944a04cbb887e10e424e4cb9888e126a437c1510fa2194c43789a083f7075c15381fa996f05443294cb588d2126a659c2a70f4932c629c80e2995f1a1c39f8be98ee22fa43574cad97b21aba655c3190fcd21fe00c84ad125a21fa654cae70d5d329e3818a9d8f662a743e94ca58bda202a651c6ff093932863b3880c993f12dc2e14c9d876a2dca64dcb6705d12d0e5a186ae99331a843e0491587e221d643a8914992f1e0436b4c95953e31fa649c2c5061532460f887a4953f2a7c4b54c8f8e061f32646c7810db1322e18481f107dd322630a85ba8ff71d1c3fd4c87875e0c2a642c5db0fe5320e39e880c9903149c2948abe8e93) (ReplayFast.packedGroup 6 0x3af636686c904ce070a637c7cf14e52e6e1b2894f83420b82395c2a718dd0a861ad880e84ab2e6c75e8a5304aa2a0473d8a37149e291c5008a490a4a171c3e8899f133a269c5ad8901169225842a985a31032017c065894e84ab294c73d8a3713d6291c5008a490a4a0afc2e38721165e29343e287e50aea39144e189c1138a271c4a18893120225842a985510d261a5462285a10b46194c030805f00b2111c433885d094e1cac0658c29117631740cc815306ca0a8412a4ed5878a39da760c1150c153af65cd8ec11d793b4e6618ecf14e93b4643a89c89d9f39141e281d71d9d3b065298ec114013b3e6648e769d9b075c73b4ecb854e0fba764c3210fd93b0673d89eb17ca270c47b8ec1057e0f145694ec19d822932076c2e3067638941f880ed0062046c0688065113222ba763c3c506153b160eb86dc965f1a343c08b2e9d87270440a4ec18e2a1f145984ebf8d2e1c543e286f29d7b294c73d8a4f1d7727ac5f28eb993862ea44d94eb78e8a317275ac53308ba1112759c91716c53ac634b86c89d5f1a5c5e94b9b9736292a645c3b506ba322c6c24eab853a1ea25cdc635065e3aac5cd4ead87920f1c5614eab8a7a39ec52989eb148e280452481a5057e1a1c72289c3138e23ac47b889312c214b429583c506120c2c6c282e5039e0d9c1b2886510ba220c44b85c900ca025404c865291370194433889a9d533aa47224cc38f8a330a754c9c3058a224a740c0cd157d333e2c48e8e9737333c1d68b9b1d022852753c2bd122d3a067408a4b150228dc52789eb148e280452481a50a4a1f44744899e9d2b3a544cf4e819d0228dc2ba87c313d6280452485790fd21f944ea83210e36289c526835d131b0a9c4c64e819d02292a752c68d14d53a8e2288ea180062482740ca370f860eb44f58a47140229240d28525057e171c74488f51d423a0449f4ea18aa6017c4ea85910fca1c6c5698a4c9cdb0b1448b4b9b9cf628545cd8a531032270c5d48e6d149d3a7e15f8916973728dc73d8a4b14a627ac5238a01149220640d28b9b0a4a0afc4e189c1144e224c74486850aea15e452689d50f8a3a3e19087e8999f333c7478e9d8f8620e2747ca15140228dc7478a4a929f0f1c1da894e9d3722844474e8f948e27ac29282bf1cf63a3c2ba8a5314922e6c2bc8a2713aa0c843f487c5149a1a14722891713813a3e73d8e8e9d332bbc22284e109be201a74bc15310d222ea74ac687122d3a4e001892a9d1f06942928a5314923a247474e918e361f9a747c9c11c893a2615f8b5b11d2245c1728d850d121a2c030805906ca217462e85d91cfb11342a84ccf9cfa20ec3b68ccf148227d45368a5b143e282c29282bf10721f1c53986850e0a2de2667ce7d10761db45408e8913ca286c38887d1107226943e38979199e2872744ca3714020afc52385251d113a3634689169d1721944984e89949627ac524871119be20e44cf87c7122e1a145264e87933e39b2742c9171d071a1c5254e7d949e28545298e7b1cf9253e29285c70ca2194c5db88851176054c07680f50b46154c4a1894e9d031a1c4c74b9b876a2e6c4cb4e7f915a2a925dcc653177217645614e7d9c8a270c5d48e6c932f0d744cb4e7b94a6292473cc619148d39de16283089ceb29942e58a5a9ce7140428584a09ce30ebc1b183ee9cdf1c3c4f34e6d8f9e292c38889ea9cd7145c28a8ac29cd329343b787349ccf01dc1ca82fc9ccb04e40724e63826605aa730c4650d9d397e1488295032d39760f286fc9cb704f40474e5982a2195272bc50b08e932363468c8c9c9339147244e4d9c9a39563a38a709ca729dc728c76f0e65393e09c80e29c9b391c5384e4b8d0e1d1c3564e4997f22842723c6870d5939161e288189c87287416283c506713906012863a8c730b443e046358c72009c31a4e3f88be126a71ec455093538ee6c68a4e9c7304f40484e378d3a1bca71ac70f0e2629b2719c2d10f82062c17d4e3194c215f44ec4e278b9629226c6cd8d1491260e4c18e270fe5183e717860f0ad138be2b781130ad138a616985350f81389e3fa8369140a172c5014d8d8afa2752619c075017d268e00282d313452f3668a87f30ea2281a5a6c6f5090a1bf2582c3690ea226b44dfcbd10fe926460c3899093671c4c3e749ad834a2c7a4d5c70113e5268e037899b85fe0bf413281c49307260c3f949998b0a35324cbc2bf034a0b824cac3af07dd264e2c28bfa932309640e1498d858a0ebc0eb830911e723cc1f749839432172c50b4963857a38a24abc7051b1925464278c32929b1c1c5a6494b8e022f3249ec7c5160924261428e268033242400c40039212000a461c9091185008e4ab80229267255c499492992ae24a2442c983110921a64c1886890cf260c43348659336219245fc99b117d22864cd88a09133266c44c487d933621f2497c9ad125d23664d688d88a5f26ac29748d79356235a462c9ab118922764d5889c9127268c449491793662642480c9b3129923f64d988fc91c326fc4a54283922e0a0a46fc917120122ae48b88aa8203258c08048b592c6254212ac98d04a91ece4cc87b29167265c3d9489393261eca448c9950f6514be49e852e85072384141425591be0952080c8b50201222645981008047224c01148859122008a00cc8890031220e441801890d3221400c400390d2))) (q (q (ReplayFast.packedGroup 6 0x192645c57d0fa122c62ca82bf06d234542ef8f451032270c4e088eb11ee23f419d8c8b11613c4e70089b5135e23ac47d8f129e8f38045e88df69e13187430f82bf06d23d144da89af11d623ec5a482e306760ce440b80531e113d1630e861f057e0da468a87f50bbe15044408aa50f12205c4e189c111d623f4458833a8a830afc2a04f439372258432947878f0e222a7a0c58913a93cfe23186d09e7b118c2b74f3b85c601447824b9b8aea2a1259bc45d0ad122c615f8b9b05c621a401888b101a109ee52980ed078a09ec52445419736091c59b88e684f70afc1b485db1a2a26bc47d8b490672205c13d89b506d223ac15f82e30a821cbc449427b8bb634544d78b491032187430f881706d20afc47d833904f60cec4da88eb1286165479c8885154a22c4068806105ce154c0bb82549e7314a402c85529e6f25e44484f2b8c3a3caa076c0ed14013bfe2f98807101614c477f8da49e6b1f1437e4f2d8eee2822791c05d013d3bde40588090ec22b2a5dcc02f06152566345868910c103b60768a488c4b21ac4ac862481db03b45284b8f9de2314412ac5270a52218208dc4470d9903b607682550236294a446c35d1e350d962c88b8e83eb263c4b386ae8237046c15f85951e460fa41b2888d149e15dc3e8899f133a269c474897d1692258478b8b9b1b0a0b9402c805f03ea0f241e3833117721874409888b1dee31725dcc5771e5a054c5dc41f5857e15dc3e8899f11d20b9402f805917363c5c4d38961133a2d244d2887111fa205c40c861f0c3a07d44458aa5116e317477881530a2e19620fac27504f609fc0fa833f01a222bc43e800e9d1309d413f81f6911b16540d2819b03423a242bb87d1133e23a478b8f35111a0f241e38787089315dc3e8899f16b61122446c5770fa226745a488190c3a187c40b899f11d23c5c47e8b5b03360afc79b81a11de2223279bcf331e6e149c2a8842b8856245a79bc86710ca22c444780d11e6d3a266138a6c86cb0afc4fa8c270aee27c43e8899f176623a41b282e51d121eb42a386b30e7a308a1b2c5770fa2267c47e8c2713e20d940cf87711e693cde13d833e9e6b15dc3e8899f11d23c5c4ce8b4916b6205440b861f0c3a0f1c224c88b111e2a9462e8ef108923ccc4324f23823616547918ef49e6714a402c8b648893149c22485509e632ea447f4e9b861637f474d80889e5f154434184470d9d3cb645b88b911163bc4795cbb70ca13c8e4e18ba91e4633745184f23938623ac78b82bf139221d44e088fd076a0d7478c833b06723614171817700b2034479188ae82371dc408d4f2986ba3b2a78fcb491c9107ce3bb8a2e823727ac08d8ab1138635e44758d8506b60d7440588091e3e3ca44e188eb1b0a0d6c404873d1af21c3c695411b956227ac0d2811b0c3a187c79481f29cff17e461241f3938623ac78b85951cfe289a08dc9eb057e20544e189c1139235e44758875173607cc1e48f1902363614172835b1016202439e8f1f1e521c3c35786b50f5a1534744411b8792205408d81a51e53309c5254f21998629aa08dc19b139221d478c89c311d62e6c78b82bf138e25844e088fd1af23c8478f880b06b63c74171833b00b2046c43288830bb2145c32a4f21938223f44e188f7057e20241ad833b1917048c18541f3878a27ac40a89c3139221d464588eb057e07cc1ad8d8505c6017c51383991e413c8e78e88649e4306944e188eb1e2e27144c58f291e422b2c40341f393d620544e189c910ea322c4758f17057e35e440588091e3e07cc172805f1e461c3c794c6ff184e2764793c32117ed3c962c88cc283e7270c4758f1711ee3c8c0f98e769e4727144c58f218e7a1e943d1829d1cd53c7e39e8acb0ec228b434381a50e1e1aba78ec5270d26224a78dc05f1c4a2eec1714f1986ba05241f8436586ca0afc0d3824313e20ce461383b513cd3c5e15f83671e0f01841714e7f939221d44e088fd138623ac15f83b506ba0cec19c82e307de00c4068826f1cfd03b612a8f0701da294278ac13308393c4e17180ef06753bde78786931ded3c3e39a84c50e753c16231857081db0cbc07689f9148a29ec29885f31016201c6d2835b04d223c45388c271e0a0e82076c0ed146d369e3a985170f4503b678785f3100e03b45f286151b4d3c466c5857091e3069438888f11b093c2e0d286b481db17cc405835b0a620afc2ca89c301da23ac7858a311b0a309c0d28a6c9e1f17cc405835b0a620afc4fa8f0f1e16270a77fc39b16c22bbc27085c11dfe15c2787c5f30a623694786c61517c93c2e4758ba905c61f4402885750ad93c1e12a8f0714a103b64e48875138223f44e188eb057e0ed41ae80ec9e0f3c1c51b4f0984f62e826d2c80b100e36942de4caf8e1e32ba783c32f1e013c1608381110b8215c4781c5071b153c062f9880b100e09a42988da71dfa04440108aef0b823bfe01f8e4e9dfb14c42f98efb8b0a15b277cc1d719993bde34a88611dda2a9277ac77115613bce4a184470aa93bc62ee85d911012e6e15f8b9a9ddf1ddc5584eed878e3bae3c488169dd311a44a54b5596aa0b925aec05f16ba3142773c5270a522172772c6b10a8e0b92645c8f711d60afc6454c518af23142771c52d10c93b867678a6a9dbf2ecc47486b119ce0b9276ecc3b13393b6e3498ed98a56245a76bcd3d1029) (ReplayFast.packedGroup 6 0x3dae40d8d071b5926f62fe8807101609a44de802109ba19dc340840b1ae304cc0b449bd821a04444de4c918982113a5f9cfb30d592af60cf8abc92770de43ae87f491c71a2c1608916860b1d4434287010eee238c40a83050dae2fcc6b88975198a132c5d98b8113122c643fa87a301fe093c00c8bb70c8624ec28c43058eee238c40b88150e021a143a884f7192226244c38d79198a2e0458c86ad178a1fcc2128f6b099605d448d8861089e14a4182889299231ddc471881509ee205c7f0812b0e021a143a887a3111621ac49b892b19221ab44b689b70fe613243218518992313dc212846a91c71ddc38086850ea2270c4e089c51af233145c0898b16321ab45e28c910fe61fd43d2824f02ea132c13880ff1102221c47188c105522ab40d44fe18eee1c043a8827d04e62f147efc9730f493f761b485d111df0b8c47785529fb70c4c44a4fd98f1620f27ebc4f71fab04ac5524fd3861609f4186405380a60b0c1714b938ada15bc08a8b929fa3399c58a4fcf8e4a3f36009849e95831a345604fcb8d861b142724fc98e221f3a7e3c4470ad13f1631088149f8714942d14fc18dfe3b5a7dfc57b00be3ef63e88b25964a0b8a7d2c70d13e13e8e0bd81aa96e32dc44d740f381e6254a7b6c7411b693c2613082b28e5f1cbc767c3c51e113ae63a887a29d5b17542eb8eac9a77237c4dd472f8e5e27aa657c87311652d4614f83ee937b212c2fe85730ada1a043db848d0fc91cbe75c80ed195e3b3c39789bd14651cbe2c5884b0c2a0cbc7d2872f11d224347b6472f90962d443978a27132e292a397c84b0c2a0afc5998d3b1f46149451383b506ba3ca4487890d1216224c47e8b4906721cbc40b4fa3944a28fc1da8f290eee2dc44854d3b90962ccc2fe86770a26289c52683b5054e3ca438487771a7624425a8ca291f460ed47948b3312162d4452c4fa58bda19ec403880b021a3c8613483a09d9f3b3c5284ee58a6217a42b64ecf8b163eec1e28ef5138635e447b8e7703ae3b3c769c70f1a5d3b3e4288f2096671f145994caf9d7203b46578ecf1f4a28ca767c58b1096330c7d28ecf145d32be75c80ed195e162c7694ee19dca245a769c8511da532be428858b19863eec6578ee09f772144612c9510c0630927dcc5810fd13ede49b85189f6b31cc5ec8be49f6725b44484fb193161e8a5c5c75f17153ebe6138a469a5f06946974fad8a32006449d4fab889a1d4c7854fa98e7e1ab27d3c5cf0aa13e961da8f291da220627d1ca29132e295a7d0c99d16923bd27cfc57f0bd214c45424f9d8bbe1d5c3f94f9b8bc20db43fb4f9986d63e5e3ac87f499232f143a88c9116313e561b587f48d2305441fa41d18d22074436c4f9385463e463a287a49f1f246c44081a31b5d03b60768a009f1b0ed47124eaf8e2e3aba4cac2a7132921f643e88829f17145c26687a29f131a4c4324f8780a215c27c2c02f01113e0e29885f30ad903b60768a529f030f0c55240ed81da29227bfc8eb05c53df62c88bfa81db03b44f54f099e12351a7bdcb8111e93de639086ca9eef311c7bacbd11a293d165e882e29e2714c473d4f0993822e165c08f4881db03b47ba861f0c320da415f8f09078a3d1478989b5135e23ac47b88fb05c60c2c19d803101122e140684f4785461d643d24f09857e3d1c30c83c51e113dd607683691c8a27047b9cb8117dd03b607689ea9ed317042de8f030ad103b675c80ed1ed229427b8c3211a9b1f146a64caf834a32ba7b7c1cd17893da64268f68937b0ed41ae82a707de26f44854f699ed2272443a8f6d9eca289a7b5c92508d535362c88d4c9ed3289c7b3c3b51a8d3d961da8f289ec73b6c42e4f61876a20627afc4ff0a4126663e289989ebb3c0c2e04f5b9c9e17027acc5851509221644285ba9eaf176c66e8b831a293d5666e89e89d73293c75c89ea9ea317347a84f5386ba389275cceb91de93d4606485a29e9f04e40274885827217020a9c153110a22ea7a6cd8b0b813d2e32b84c90ca53cee082803f00f12ae638581d70f9e2ae473b4ec7820a00fc0718eab886a134c01384b69bdb133c4404ce183360b92446c2bf1119091e1b587f5048e0ce25d0c77f1d550f1e1e483c715492aee1628ec681db03b450049ad8b0e2a1247fc70b03ae2aec3e748f186c63892076c0ed14a515062ed8dec81db03b4524427b88c630a2076c27b01da0f142a08a4691db043c06245418b96186468a8bff10310346091803701a109ee13d8541148a14c44fc82bf01da0da44788a7b11da26d447582e3135a29c40288a450b0a3cf2476ca4513f214c44788a7b06d2345447f88ed12da29142c285c50ad2111c5428cc314e2338453b4b9b8d0a1c1435848ff8b8a0afc17180511df523c652282bf06d223c45388f4b06d223c45388a451a2a17145cd8369148a23c453882bf1e7522c619e872d122d150613d859501da22c44f783c5057e0da42a089b5135e23ac47d8b4905c60cec40b8819174603bc0188789024a2e822a0c2bf06d234543fa84cf0a82254c07980fd06760b8c47588fe92a7179c43489529e9726d44758ba905c61f4402885751e792e6e5b589a917361f42458c27b01da0f144f58f1311613d261b48bee9e8b3d14789c2bf06d23c4a458c595057e0da445889b5135e23ac47d8b4905c60cec40c80310c3e034445788991e12)) (q (ReplayFast.packedGroup 6 0x381a8c7c7590fea092c3d24ad78a722b5a8c6c1b90601462e3bb918990ee20528c3c75122bd45868b0899ea30b0d8c3fa518380f60c028c0c4ed09f61e8a8bfc199163145f615383f6a2f710dc3e051798e2632ca8bbc73f168545d63d0865697c33efc02f8be0a2e710fc23a51719082202a8b7c97917d945b60708356a2d71d1c3575169816e01fa8b3c37305c545962e88cf692d71d444b551638bb635f63a08d7ca2c32e048afc5d10fe5457686183f0a2b710e4233515981c217028abcdd703cd33861608ce085070f2c3bf829d03a60a0a37dc7b50df5455606180c5007a02428a9c0750ad945462e28c4ea29f128480084a2a29b1c0c3e7514b871a45261678350a28f1cfc39951459ade288a8a1c00700f544ee17f82fb022244ea8a0c2cf05f644fe1c4838b004144f6168869b05fe0bec36586cd0222138489dc26900413bae1398eeaa2731c745ac51378fe61fdc3ab836d18b944d63dc835306b2045412d8020a2670c6418d8014a263005424e512f852e0f9c0138794a25b1a6c367512b89c604540104ee38a563b8a894c2cf201d449e1c78808a24b15c43638300a24711bc37c512187b220e288fc8430f1a0f5c41b509f908e2e22322c6450c82427a13ac8171746048413a8aa4a23b11bc005511ba1720b1c432511995322b9c63950158a62405461f5117857a0c2288ac14f0bba194a806c4a3201a127a889c11100f1444650a8f29144d443e4f18a0913fa26344fd510d949a3b3450a50e3854a2b0a5c7c05f02a243b4871809f171e21ec008510b822a04241aa4de79702245c3f98e010852177c2ed8de69f633ec44d251098b0e01e2883c2610569441614d821ea207041c07151018d1a224a87fc10b083943f6087816aa1f704240724d9f857a367c3e74d69862235a27eac4ed1fa943e617e83010632071287bc17d03b943d64208806a1e70dcc3fe4abd889a112c55e427d84fa425a878c51f09c93a260ea8e890db143be0d1819d157d43b60cf82c105c943ae2c58cc2982330442aa4f759eea2c7a874c75d21cf0dd43fa4feb8e1e3faa872c70d0fa9438e1b781a705d143863c08d30a1bf0d7415f8956a1bb0dec02d82e8a1b7144c39f87aaa1b3054404e50d38bb6434a86bc36f21ab0a7c73550d3a1261ec462850d18b0221143f450cf877e2b0a866c84d0fcd048608f81211031432e28484b6a1930a2415a50c7854e0dcc6da50c587de1fd4861cb81121943060af8678a17f1dbc3d250bb84fa42ea85ec17f02ea0b8285dc27107dd42e61648529122d42de0178abe8f431e841fb50b5871a0c02859ce8d133d42c62e887f6a15f14942e88552929f0dbc4a750ad87b60d42638cc7103b942ae1b782e1215309241f74d139a262432853c29707c942961b983bb057a270c4e488eb11ee21d41708309214707c4850c37307dd3c1e1b88f06a13f1f445d383f098cb0ebc632509d8e3a1faa84dc44b10c9426640c8ba30c49425e4308fd6a1270dcc02f85db212542561488358a1270b8c47589b5189142460eb8ffea11f2144846c58b0fd9422e3b88b06a113079c37e50878f9e26944bc8d6ea10b0f3418581291031420e01880cea1031a1c81a4f9786f23e5a83fc3cd010a0c2a83ec5f3120b14c42b8437f86fe21a4482507b8bc61fca83cc2ff20ef0fe418044f589ea41d621384aca0e72e0c66e50658a4a4192838c4010cf541be1908b16a0db1edc41a506b8bb634363868d0d0f990df6434890506f941a62ed8cf6a0cf161c05e4d2f8e1e34ba832c05f1fb94076012901ca0c725e44d28a9aa0a71c2482950618f9e417e4c7899ca0bb0d6c7034b9583ae2e544d9505b87aa0e1c1a8505987020d4282bc68d20ab263c4ce8a9aa0a71dbc3468b789e330a2c15943b387663c626fcc3c91bf141462928552a09f210c618504d87ea03dc1f7504b908220d2824c77d0c3a20526fec29f1bfa1e92823c2af053141163dc83d51092410e3148838982f305c4da5041909e202a81fc3691c0d40f602c82e2a0770f2c6fe8816a0730eec1844c0b9692302a353cb810fe62d6c48b86a70aa140de43d800ea06b1c440d28ca999521f3a819c851176940c6773902f917a06a2816c221044a0a1c15a502b86461fa2814c1d703ed26fe4df82e2a04f2144812c58b0fc9408e3a89021834a1c3c1538fe3121e0fba097c0c5018204bc0b64f5f893e3d7c251501f8e361bd280ec0270f25406e1ea884710714066226844b157d405e4c789aea02b141c2e05013826605b2695c1a71a55404618d900f80ea0bf2806c43d09fe11d2805c39d073e008258dc809100e0e741cf8b1a981f202440386cb022a303a804c38f0722367401084e1100d401e78085f31016201c1c78391200b138401050038a4a171c6285001886611d27ffc9750db13ff651a83af14453fee3dc835306b2096c1d54ff986a6096c1ac43cf857a1c043428ce312ae075c4b38373163a2adc36c830d0612049c1e74ff7946a27e47fac363131937d66fa87a29fe709dc0be822e9fe334141ab828f1c053fbe0df86ca9fdb0a9c38987a89fd70dcc0d28fe29f8f1a0c3dd8fc70d593fa638786870ee21ab47d9cdad1766261a697c6871f6634ba7c7c5191f1e24e27f3c37702960fda7f2c30b1fa60ee44454fad8fea1fcc1bb837509923eb27f1cd7911d61abc7f0c7af05c1) (ReplayFast.packedGroup 6 0x4b545cc813900554b7e96c899f12fa1dc46de52d9a5b24b7654c8a4aa5b71a1c63f87471a454b663e786ff0f7614cc29a800b08c61b340d992d7936627aa96ac7b70f761e2c41e850b0df93f663db862d1fb142a612790a8a5a70b1c0e79038a5a303940108137071e4b3e1198350a59b01a48ed52cba59627c43858a6aa5971c0c38889f2a59329942e38a5aa58f094c1be50fb86ae0d4409b90faa58b149c2948adea58715d453f857b13aa004c0b3831d22a94b0638181a71632094c17052bf88e21bda95ec6850e061ab295dc5f50be2008295cc7bf0a6614d417f81b100154ade03a810d021e403c3df856ca0ab0afc82a4fd180ea3f428b5c68722d54ad634c869b00154ace80588092563099c18052af8c6600aa956cd9d0ed144ee0df8fef0d9a138489d52ab8f6a1edc94c527da4fa1f3a7e8d00f05fe3f44954c265254f04541d352a584d2099c1814e89a1864612702c5db189d36c638d849d0932164400a4903a4fa1f4236dc53700422b2c25985ba89f336c43d143eb821249220fbc13f1c09049e0eb87050d0a0694358896712e22c7455b88d516d646cc36d8309061a3a240fb82e105ca13e4093824b07d603ec4458902a5471ee43de86f91c6e446e14a81e6919f17ec2ff8020919b0a9c34889df06361c3c1f7835b209a1a140eb92a314420b3c89482fb148606640fb88cf119a2ecc58e8ab716321ac436d83090ea61d54212911b11054a8e3428c6707de413473b835f11f2262c4bc86db0db213e43bd8e6b154a1eac3a98880a543185431891bb14f94a7e40e8cc7236546ee3bb91bb17894a762f885c099531c34654529b8eca303a94cc463150a1b243668e2f09c64a5e1338020a13b1f1484e4d778f8635da7a7c7bd0f7604f47a75295801208da949c7c50e3a1bd2948c2d500154a3e3c6883ca49304d4924528d821605a2945c0d906ad4a2609f9264a50f0d8c8584e959d2a2a62462c8c511794a160eb81d903514a0e1ba82a507dd258e62e8883111622fc4b18dfca503059c33f527f9fe6235c62e527d933e2e045f850838026164a092c5a50b420494841527b8026126a93cc687153949de1ec9228a0bf0b1482f4217842e005293ac3231c2949ce4e08ab0a4e3089c39a4c0b981626ba937cd3117fe4612936c1e1044149ae48b89c1103d040667e8c4e80af176c62789b713022c1c58089af11c2262c4da8d7913721d1c343896b0e921abc3d187a5089605dc121851504de39ac55288d9125e09544308241095a033402b8f5106da192408052698ee2283a823c185208e072a933c26506a14996313802aa4c74614930cbff1ec1497e3c08976a4bb10cc616525b858a27ea92cd0170fe5495e50d89e5079e287292aca1b034a2792929c9fd13f60d8c88752518b8616ec08480e2a49f10ec23a524d8036184a925c7511435492602280e2a48f27f44e689fb248b0ebc4784b2d857a2cb2920d241147d48f6342923ca4871a146c052419412298c51790d313b548fe3b78a08a47b1c0436b45418a8228ec2e88a54890711f424184e4a477135425b5239846a0d4291bd2330b8616ec084923589b6184a919c4fd09a21482918c3a50b8616ec08484df0c253cde79b8cf2928315e40a8894118a1303602f90d882df05b40b7810b181948be14b8792a45b11d4915c49f09421364233522987ae00aa913ca4b144e27ac1b9875112ad48960098224a447004c1115221852a00aa90fd09313a93fa62a087f2879f1d441e7472f83de1cba7eec73f1fd134ae2928fdc8f23204490f478f8e9634aa37dc10500411bde37d86f68c1b1e3c01487908c13182400e860ca2371ebc88d4be18af62f82397c8110e5d2e563858b949fbb0afc7ee521f85b61cba832c2bf20c9451e34391469f571c3c7d54c978d1a325a72ec69f1cb943463e190d09923109c648521d8f86294a75ac6991d69486e24f84ff09454866285871b0de5307660e802aa42f1e2c5848bbf0df148561c3880aa4271c4c3468b94a4230b14746520f933e3372906c0050372365a905c37319e1482616a87c0a40f26441a85205800a01e2901cd2d0f8148062bb85db1b0d47fe1b489bea3fb0d8c4ca51fb80ea47e618b82fea3ef0da43fa51f586220bea8f9c7c70f8147c61dd9116a3df093c12581f6a3db1c5c37a51eb831e079a8f4c7150f8a1faa667c7c3108e333a8f3c32317ad47964b689b7189d478e2c88c06a3c30d8c8c290c31329477e0c381c4a3bb0e344064b27964e126a8edc5870ad947662c3856a982f305c3fa51d780ea0c024d8c9b10f9d0006000844ea3ab0d6c6cf4df396b62ecc6f94c93875e324a8e9c3170b0e01d470a51d187720fc28e7c3d5106d2dbe18c8b6ea39b210c5ed4df39be615428e5c2bd0619472634581750d5d45de386868722ed471e28a877d1be9471622386aca387247c47251c197661ab28dfcccf176a01e28dec00700f146ee663881ca3731c6c86651b79a02205a8dac8e905d146ce34286d8a363072c0cb51af8e8e1a1c63f86af235b0d6c0cc82fa92ef0eec342870503ae25dc36c4e1d8ee238746d651ab8c322fe28d4c73d15b5469e07c83f0a34b165c39951a386e6468615e82e2a33f175c2ea8880a33b0ddc8cdc5e50fed46662c68678a1c70a7c87151978eb2465615287a4a3271c543f34e178efe385a8c8c3750eb2)))) (q (q (ReplayFast.packedGroup 6 0x1574528809b142a14c452389630f9e0f264cf899d17022d247768ba707921df47e243c987923e64756888b226d2e9e4ce8b491dda267c5c08f9910322e8c311888b154a467c89b45618ac226d45d492d88ac34b8c04d8a150a463cc41eb83d900560b142b08a4910922e9c3c592eda0ae29322b0c55d14a214c4523809b142a14d4299800b0f7e1eec2b04f3192c64b8c2ae8a510a62291c04d8a150a6a14cc00587bf0a461eec16290611e6229242b0c5cb167e374c68a8d0f06b61cf45008a4b03721b3c2b083009e631edc4248ba71072143c317802b1e624bae3468a4ca5cf005424d52e392c6350c97149638a6a14cc005870d0e26292c4f581b312c54b8e2ae8a51144e026c5f88a14a3ab2a6c52650558bfa43d25d3c7b720da20dc594c13f0c5a48a245dc9eb0e5627522aec09b142a1574525870d0f9e26742918687058a263a434c7bf036a0e74180455d8136285429a8533001615740db8d9d037228040d9819913d61c4c3c887cf14a6267c4748d8518c20d6c51388431015157604d8a150a462224500855d174e29322aec8690aba1d843af88891402026c50a85350a66002c3df87b70f764ab440588bb032e07340f089eb13661cbc4ce8a53156e210c73b8a95875e289a45dc18d117608e22aec7bb101a157436748bb9cbe47b2434c09b142a222450082bf0a6a14cc00587bf0a461eec1ad88bb00360e6c513896310d2200454b8ba7149a2ca40cb822704720a3c7988a9514a53cc63db8e658f1a20da5d3c68d20a92ca60f089eb1e522e9c4d94a97875e285254ac3b50f9e3cc419c48bb8f762e2c594488991760e741cf888891771efc18080f50abe2e2c40644fb86ae04dc07240f58f7e01dc180409b81ea292c96c89a910ea2694438899f11d22e0429a8533001614c452387bf0f6e1eec27d8a9514a2026c45d873d1ba61fd43f98a4906b6171454b86cd25c61da400e84dd23aa08d4973835301ca399401392e9907a1c5c3c952e78a6a14cc00587bf0a62475411a83dd07aa00ac513862d155a280418080750ab605a433c52e3803608cc8eac35106ae0f740724a978e7a294429a853300161efc2328561060228045568a2707aa0d44119876891771efc29885350a66002c96c899f170223a44d28871135221d407a8a4b09f62a54528809b10d31eec5944385870a0e0c010409b948e06640c381b3037227ac50087130136289c1ea91d506a1026e7cb8aad054e0dcc624875703fa0fbc1fb82e90b96175c434811f013622ec0aa4a9589f603d452592d9134a262c4cf88e90a6a14cc00587bf0f6e1eec54b905b144e2a540cc8185036606dc0dc89eb1b3a280438982a725c620341ad8cf0a5c71cf436187a50eda1dbc37a8a4c952b1efc54b905b144e1edc3dd896325c61cf45c58a9507221db43b7835706a2293409b83db25cb1c5c60e52e38f761b3c232855d25c3203496fc391071e0082730c80b100e31b61c88b8a952f14d4299800b0f6e1eec0c38233031a36744448391101a202c39e8843144e258c54a876d0ede47b45264a958f761e9415389eb0e4a2a524b1c7bb152d13ee07a8a4b25b226745a489a51316267c4be8b810a6a14cc0058531148e1eec5298be50ee23c4c40b84fb044e061c1198c6d14a22a5c4b14c6d99ee1d042cb873692c7233c2988a4717ca18843118771111203ac1c8880d10161cf442787a50e6e289c77582a512a3129c56148898f7600845c58e6089f70eb43df835106b20d6c0838bef14a22544137c3bb144d03d696c899d169226944c5899f12fa0cbc29a8533001605cc2988a4701ea294c38686870e7e2f943b887350c4618843d2826f154a236412040f58e7e1c3427d87bf18da294482d8a2725b226944c58ba90a62291c29a87b701ea0d441ac914b06b60e441c780c71402008473280e51b3a20e441e811910821db452487a30f4a0a9414f8e6b08be053c2e6888900a2016c2b9858713a903d638684fb0f7e31b4528905b144e4b644d48875133a2adc4d2898b133e23a45d983ad07ba0f6c01584e725be0d6c1c8838d071e0fc41f7802114020a9c15284bd057a0b8c18580f5023a258a96fc53507ba1efc351853121f60d5c4068da901c931b627d92d9133e2e045d987cb0a6a14cc0058531148e1efc38687510fea1fcc6e9835b0b8a29241ab8351026e039408283d5144e2abc500830105fa06640d8832d0d6a160c223857289f74b644cf897d170214d4299800b0a62291c11382350d0e4b7c52984fb14a231fc3a38c4f1ba61cd439c85d70baa292425484ab0e8e1a1c4ce8ab7133e25f45d981731cd21c343ba86af049e3174445885d023200ac7ec83d5144e0b240438fe489f7089c96c899f12fa2c1c29a853300161a1c96c899d0a62291c291898f0466367496f8a53044e267c4be8bb30f9605cc97082bd059228041c691dd18da202c39e84fb10821ce452484ab0eea186c5534c6d93d614d4299800b0466367496f8a530d0e14c45238187044e4b644d48875134e22a44ce8ab7134a262c4cf897d17661f2c3df838d05f60c048ee91cd10160c5c02880770e7a289c42089d51c76008439c8a4902a221bc8bb84bd09521c34636809d0b9a02144b152e18a6a14cc005818d030e08d43df81ef25c20d0c1ea82bd140233a617d8ce906014b863b687b7107a1dbc7698a4d1402) (q (ReplayFast.packedGroup 6 0x26745d9938996922f9472653878e8218541d686ff0e3e4e1c71d93890332294c9c5c819138635e435a8a4aa713001413582b707fe101471c80c2a70f4e1c0cc928d1c9a1ad45368c1910314e1e135829b251a393440c9385938a262c3b887a4a7071a7c0da87c10dce065a9b5cbd90d594a364b3896d169226943e68d4714f5251601a8447074a4dac291928d0c2a189c4a29371901a201c1c38858928b4dd45409371075a1bfc4a285510bb62bea946c447006a0e940048467091e4dac29187bb09b20b549b485bf251a0d3c30686e5032e06649c186770cf2102442a538395024df49c0ca7926ff45dc537537d9502458a9b5c5bb0b82189c1a2880d0c2a4dd437f936aa6f71f243e053798bb629829b5c61526d64dc29bbc2fb06020c5c03d537594fa4dce53c8fb514dd4dc651e8a451f6a29024a2c93f128a2d244b688191c994dae5408afb0bb635f43d6896b14952bee530911914c903f65278c73149500d63189369006a1c843189369006a1f0c1ea82d515f64054298834f068a03642dd87c10962062c39380fc95f700243189369006a1f0c1ea82d500520eb422386ff08ce0e9400f84d90b7616fc946848f0e361c9c3dd8523069e20a457d81eb032e072c8f1936f146629d453789f714ce1cfc34686ad26d623329b7d16326db292451b857913a94dae43a8970a2c729248b18a36a6d3082c25892e0841716fc1a2880c806b00d4362869b0c620b54014820b17861c940f58197069e16fc2de850920d9082e362869b0c620f5416a8029075a1bfc42d88250f82148c247848d0e2e1c94230867903d6050c0cb83430466008408583011402082c53c8a7513ee4d9e15e88fe8417082c53989f50dd30af4829420b8f9e26a443a9305144d081e3748196806b18c401a83450b7e40541d240358c620f5437f803517861ca42468207091e19dc1059366840f18c416a90150a62117c1a780d90b76008428481af106a09ac3da8207032d4d9e223935f95024d6c9b1935f26cb2fb453c535f8e824d7a9b1c99f26c31f34527535f97024d7655687f3144a176c515535ba6ae282a9acc1b10416405422f834f01b24504010821904d5082e0d882d5074a48c42df87bb069e0bec105819697871f1c5e140358c62002437f8829006a4a362dd853108ce136423d8510806b20941ea885b0c620b5401383ad088e12c427e83a5202a14c42bf8ee5069e1f0433c928d0df601d434f818b028609ac14d935526ae00d45f6d11914dd00d63a0868317da25b47e38a2d006a0fd29abd119140d4d565058a7314da29e451883730ede26129a9c4b105aa00249a885bd069e0d1406c880d10aa1f5c39087270f82062c07e53518a62119c39092e110a92bee57d867710521832945d13f25154d3e09a804501214d3653a85d114b10ea600e801f07513e061e08f80a69706fc18883028f0b1d043b7868d0e0e1b5c39a897d12e907560ea87850db14d2626c84df0d013cde3468f36a16b0b3c85a53478e7e29c29a2c531202a3d329a1cc8b06013ef62b8856900a215d47de4f118be614c477b88071716041c08890151e2217029a0c551267f1494523533d88a612742688444a67706c493653398e1a350c55753378afe4c7299ac2cd131d4cce64587c0a6630b4c005532f8f7a0bfa996c6970de61bf438c81e6a65706ec18153298d2e1c6437a4e8181923a02993c29303cd4c961d2849ca647292c972c69725c94c8639f8a4aa63f1d04528531d8d2e1c5c94c531b9da61cfc7d953198e2627ba98bc36923ee34ee69d833aa62b2cd41cdc80b07362e2a989c4550ad14c460cf885ca61f15bc7178078a61b1c7c95f530b8c5a412a984c71f04394c1e157821aa57f1e2c95f4d2b80be28446958a32a60b0dcc1f84f23924e220a57dc50f027e2bea0a5c14b1e454c0e45f8882a6030a9c6da52ff821a05a297ec39502d5320e2e28c82a5f71c4c4f94879911621e40084b7f86c623c45bf890ca5f3044c03d52f78446088412f82b4a5eb1a7c979c69d00154bc65c08dd2a16f097c1594fcb8b06233c2b64efb83720bfa681c2ff05fa266c7e580648ce7030405d810302da19cc41a48c582ea09dc12188c497832f0432a4c8b85a62c56168800a92ab138c4268955083a10640878321004209741aa83511b7e04b416b85ed01c925562718263004204248858353050a340a3d9c31f0832106c158810f00411e1e3c487868bcf01c417e40fd8052008415b876304d501961ca8b14806b0af41b9890f11d60b8c02882e1121a2e045d488f710ea2ab462482510b8a133c07e8883003222644aa87b30a46151401a80651df629b43e88c8b0132179c18690bd1dc53bee77d8a3c9bdb0dcc85d83ef05c242ac0f888c583ba23140d546d587761b5434790b684eb0dcc48789b5138642841f88aad1892093413a80f91bd94bbe1c787bf1012097487d804d06ad4b8e29b853900154b661f78bbb05c145c62fe91709ae31a046b88676a37320244038605201542de1b982bd102e270c4e089c911d623dc5c0887506120c2c6248aad21560b8c85e80fd099e42da12dc25b0471467e3898df4a26f0e5c3dc82fb10122f6c13384e30ecd3cc63e291b89ddb06cc3664d4f8f02353c6464ead9aea27aa5d3c1b105f52e464cb86851721258e0dc86ce8ac32ac4529455d86661cd204dc56114a6) (ReplayFast.packedGroup 6 0xda450351b1804a3d6c298800527764d127adc0351eb646c434d86c527de00ac06f813f27ef362c2df53ef85aa0a4c9e7c235032d4e461ed934787ba00aa8d8cf5b05aa00d400483ad088e1bfc23383a5003e1364247847b268e04fc0158bbf046a0f6c9e793910e4e4fd48ee93ef23614fd630a93f39d4a4f8c9f493f190324e664e18d791f514e4609f802b07b608d45df861505aa0eb437f939127de065c0cc938f27323a944cf899d17662d243588e5510394e3e9c78a7aa7df1eec40683450b814e4630a83ad0dfe355e9c88d57271f4464538536f94fa29c49c7936ea79f08d430a82d50dfe1c6c34f819703324f3c9f6c81927d7270c9efcd7901f94f3e5388687279d4d1e16a83ad0dfe082c2df85bb01be0d3c3dd87b700562efc14b83d107b6065c72e819927be1c9c9f18ea5268e4fa64f88a6b27cf2cac6638d6ea68f1ac44b38b4916564d1a9f2cfdd145d4f8e4fc8a7d14ee39340eb8967163a2b029f0ca25147a28fc92f89e8a7bf3a9437f939114962d1454088550ced4f067e489eaa6df3f244fc4f5b801200149b787bb0d72119c1d2801d1eb616ea9b7c0350dfe4dbc36287170e4a1c846c593c0a7bb205c9ebc77714994f4e50f8a131f7e273a9e0c3ad27824f4c30a813f00562efc14781970f7e0aec16885c1018e041c40693d727b220644e18ba90f9e27d450f93db8e5e282a9ecc9f914ee23fc53d53d7875a0f5c3148a812756494c9b18a1511fa2faa9e9c5bf01a600ac5df828f032e1efc2dd536f806a11ec004844708ce0e949e1801d2782007c002802b01c60a5c2df936f0b821edc72e93d2a7ab27e453e8a7114ee288c51a82a70ede0d8c4c253d383320eb437f93d19d4a292c9e7c6150d62259c9e6cb49279720645295391a72229ea9e4c96712da2d244d288190f9e29ea9b7c00501c616fc01582970dfe0f5c41588310c52170472e8523100e4dbc0e5872726bd4dbe37f81b10e52478c752936f144229bc9e2c73f27894f1e43a8d74a78b0b145f953c1a7824f0e09f81370b7d4f06002802b177e038c14785c10f7e065a9dfc02700520f9a9bed37d01da288c50d830514394ef608280e2a6fb03b45104035a6fa14c401a8027000a40549ddc0e3020a4ee6247856ca74731cc5374f0b8e8247dc4f28f0b14354e863e386fd031e1f029bec0350052009c22393a10d361b149d184fd0a0e3de424787170e4a0f9c9be867710920f7a794c9f3143a28bc7948a08a76f27ac5288a4d1eda289a9daca7313ea28c453c8f6d854e1dbc7b64c1198221f329bed37d166a0f7a9d7c0c10186042c03e537d83d64eac9d782d126fa1eb450a8f57148228fc4f493b38ede2e527abca49149e3d5c50053b18d1a28fa9d7c005032e08e400d80e30b7a4eb6291937ca75729e44fb8a7527531dbc90953a3806a009c01493a307cd4e9e5b0880ca74b03b450a53a3a7421b1434d80350052009c0028631273a16ec07187bf00361c5c392823926a94e8601a8029004e00240028467074a0074071939d07cd4e7e35687f326f34de451e539d8c6216fa9cdc81913862ea49ccc7cf149d4e5e5368e4b14f14e56189900ea72700a401383e4a72329b45398a7916562f64725538f95ce3932950c8171cab1e0453544098f9a29ca1a1ca7d14f627e45388e55206a283a01ac2d5005210241a190150a620d3c81080350d361b141ffc72326a900d616a8409068614c48109015068a203406c834f006a0cbc00284470dfe4a8430a848f09261c9c22f856d00420ffc0cc81b526d21d048dd8be5138635e435a8a6b13e24e360eb8d4ea7170c645d3538786320bea950c2d508120d0c2989021202a0d1440680d9069e00d419780050b7612c4010848f09261c9c2b683ff036a4a829b4ca6f14ea27dc5068127857a049a950ca51237629341828a4aa37727e45388a77079e283a1ffc029004e09ac15b83ff080a370c8aa8078a0431a7c581434388121c84204803505aa00241d684470dfe119c1d2801f09b211ec38d872726a6185495087bb26d229446f191dd101a072c1ad8343032e073481091bb1a9e29aa8ddd1bb268f28bc7ee89f2a04327e45389347141e408451a53699d4a18549c54ea58d0e3a92950c615075a17041a7834526d206640e591dd270e29bc53a89f703ae4a829c3c74114a620644e18d79198a1ad49c353698c2a00a49b48683101a29449c5c741075a294c40c89c31af23314356938794d635bc4f8536985aa4d560f581968c832f9452944098c82118c320869b006a0b5422384090c4e4dc438b93590a464dea204c6410d3600d42239369091e11ec246871726a64d54291840926b34df4528535585aa4dea9a9c60d0a2125160cb872503d5190601a8945202a4e1c2db84fd091e1904204c6770cf210249a94641806a25142989015069e0d149c385b709620364010848f0926203416a84470dfe19043949359035e09ac14d82b126aa4e0e3e78afb933e2ecc07e46418e3e4e0c3208a7914de28344fb873f210119061d686ff0e824e3471d8a53271e06649c58a4f14962bec3208d0ea71f00a4013826b056e0ffc2029154a71b0eb437f928da51a03f2373c6e70f814e1e4a29015068a203406c834f0a6200d401484470b761854313848f0926117c01093750c2a1bfc9c38729035e09ac14d8219056245049aa87cf133e))) (q (q (ReplayFast.packedGroup 6 0x514637f944ca62f00d460185f30b8a111c37f9317027e20cc418863108f62efca23944ca89f28845198a75131a27daa24d3f90fe651044da890d1af21ab450d8a2d23fa27c2a23c6830dfa3a9298bcc030a6200d42f9844708f64c5ca2385c50dfe51343418ea50f161c7ca24544da7f2292c356896d136e512e3f98a50a8834fe4a2054498f8e4e8484454478056510e01381371b16170a98bc0351806158c24992bb0be6159c2fa85e90a6217142238029004a0a5c147828907ae362c0b685c3018e038c02280bd262e20d4672871b10b54c5e1d686ff0f8e1f0c75287291c764c5c0dd826b06b6510ca22ca6d12d629e2a21d3f90f9e381c4cf8bb31f51300e01a84df074a30b48ad80070a6e50fc60185c3288604fc1f385ed027e507aa21c5370012001c41588311012502e8058d54a6c325b44d29360980700d426f915b185a11ec1d284472816511430a85c5075a1bfca0a87270e364f8c75294431f52300c53a53e593e64f9453554158c2a0eb4a0a5445806a30b429b83a5000e50fc2e15443a7f20eb4950cea50fe626d44d78d791692393435692a0a817001ca1f85370dfe170c09f8833106218c45df802b0dfa0f5c75293f928162942a20cbb317021fcc7d4543f821204dc071542fa27e0c029b2c53126ca16f29f6c85127d94ff65368a7b14f20c145394343901a0e3c1c884610041082e6638b2a806b00d410586c5068650bc9fe943d28522d1aa1ecad7282650c656b94250b7550be014828f05124b8c6c591590b82002c1a280d908b650baa14c02b0a0e456629c9158a7a342f46f64343a8520d0c9e8880699db0b4c676434384161c841a1539b94ea35bc4fb4f498f2228521a1d43127fa0f9c0148d8b006a4b8ca14820b0d8a0eb437f83430f7216ec2e0861520ee41e47a4939b0e321f229cdc7cf27b53d264cf899d17022d2440c8a231e9229f21a1d431041600d41d686ff0686185438b8725273650f21a1d2e30d720d0a8a2ca1d228a2792a1eca23058a4f629edca1f14f64f6c4fa5071880641c2a1dca2114fa27dc3978a0c9e933d245075431a852082c01a846307ae1ae41d686ff25c650c43e387c3106220942dd8d8b09fa123c3928677149e2a043e69439933a2adca1bd10d13d550d6531941113dd50ce0328300a8634ff45668342a85350a41f0542f84d60082a16ca150f222802a14d4291062082c35c86311b1600d497187c10b82012c5a34cbf857e32faa15cb2b145d50a601a92e30b7a16ec09b8d8b284f00a41ef43438f8216f42dd804b2849082e1058343006a4d140709406a84b10d40055423891e3e0aa10c3e7283f00a431d541da4aa27eaa0dcea514a64f744e18d791f521d04a0bc6ad1495505637f9396a80f115400553fd804e4ff29abc741207e4d5a9b2d07727714c5e9ad82bd27924d943a09316a793286c88c8a1e9e170c5c17e434384164d1409b90770a624ee2105c3a527860d0c9e48f0b0416201c4159407109a0f92a03c343074a3c2c9e49407070e2032a03c20b100e20ac9e1926510b13c2e9e48343006a0eb4a0394171e165052a0cc71d0f8a4222785c615088e1bfc7855417a80e0eb422386ff282a18549cb5415874a2b5c2dd94138a6e002aa08c1d715814f261a183a5006a0eb41ed92e30b8216ec1a2880d2791503e4e18818a80b23dc63553c9888e1bfc9e4871b28094f2630a93bca72f4f24726881913862ea43e79396a81b1f5c3e04343806a0d0ca065407874a4f0ca03540d874a4f0c1f383a5280f00ac9ffc63126bf4b8c2dd434386864d7c9e88c22a7db0fec34053d187fa20329afc3a5006a4b8c2dd834326be0f829ded3ed14a54d7e415880686870e9401a92e30b8216ec30a83ad088e1bfc9af940d06863c2e38d93fe86870094249848f0c2a0a241498029091a0eb422386ff0c764ef41a1872927a2066410d4343804a1c7c22393750e8241dc149829708f60eb437f83430dfa1ee44cd938f1032270c4e08d7917522e043e78f0b14154ef62019406a0ef00fc9de4343891a0e941d684470dfe1a0c3de869d22b6002c00f803f038a0d0c83b8d0286870d0c40c89c31af22ea435687cf14d950361d292e30b8216ec1f0935f85260a5c37f83d70c5220c49af871b14a23a9422387412817289c52594098d5a25b450a89b723094d7e22386ff15024d7c7528a4f0f9a267c5d98b811f521d049cf535f88f6111c37f86fd0e3e1ef434e915b0016007c6ab803f038a0c049af540788021a02a02c61527ff1c9c9f953f194a20c145264fa99f5229ba8d8ca4319be299a726ce4d14f93d6e5108a0d1466265c4fb4d57803a007c1d34035806a4ff401591b11aae1a6c36293ee9aaf46c401a8f5b27fa00ac1ed9345068a20342988d8b0b76185406c82d507a20a2414783ad088e355c81093ff1d4a1bfca028a6f27e229f2a02c741280220644e189c11af22e0435687f5280728b41b98a06a80329c45078a351c9a2a7c55753ff88be00840da826aa6e71f7c3eb8e329aaf46c47ad9345068a203429880351b1616ec30a93fd00560f6c1d684470dfe355c8d880351eb64ff401583db268a0d1440685311b1616ec30a83ad088e1bfc34f93ef03324e3c9b988191a7a29b453d881917b245aa8d8c03527fa46c401553fd827e04dc9fb53fb854e28b29fcc7410e7e29ba9ddc7f51436) (ReplayFast.packedGroup 6 0x391450e54cf835e065aa66d06701820c740b654bf8562064c0d7818f04d6103410d53eb8ea247da9abc4470dfe4d5c2988539185a119c24683a508f6007424793eb0e3e3a94a5194cb0c2a18a4a5f54cb8b7e19e409680e2a9474fe4a5153eb8a7214c43db86ff0e52532c30a94150c5218ac313802b25c63974529876d27d5532e2df80e3025a19e4a0a53bba7f21f344cf8bb317024e8c35693baa99320f4a6085baa837111c1d285bb0c5250529abd41b26ad531e0dd82faa98b215433e812d02d147965ec91e4a9870abc20c5489a3ee2812a0dd4890e3e111ca0d54bf94a64f5c9f5541b8dfe506c52994bb878a2852a44c4470dfe52ec2e29488a97752ec24794b8a9774fe422386ff185a0e9438f85bb1d4a18a4a51ca81149e51343e6899f17663ea43569378a6af111c2479357297e32642e286ff2975326664c9345294615b2a60c5091b1552fe22386ff185a0e942dd93978c2a4e5c9c753eba7d62052a5ec62b24c94d5e2478035088e1bfc9ab94b90b8a52ee9c19444a97332649a2856d0c6641da9abc7290f8e11ec22386ff185a119c1d2801d003e16ec2e094b3110a18a45678d671502293c3c68e5d0f821f3441b823b038a1a0c36f899f10b60a645d993c908223ea41809356a96f0eec50854b58c56529aa59c5bb29461702a58d0770601496e15e925aa95f323452654ad8626030aa55d3451f06528e09c9076a72f4e5c50f8a6d14f21d1c7228bd91c8d4e5e9cb87cf2946267c5d991e4992b325472554a3878a28828f2c3c5294539365388a7d23ca3932a54cb451495529e247848d0ced52965108eef14e9528e7258a1aa94316ec64c83a4a7eb286c1da8a2ca62f069450652a18be630b2923c5e9185935ce5108a33075e4c5a64cc5bb1d564d92601c3af145920be627928c8683491c50240358682115c60183410a6e510c21c8435105e00d426f84470e4e1c6c37f8537193235cc2e283ad27ea4a82a4cc6270a214a869f193f91d4a4a84a20897527354fd66f1838f07ca2024a4e9359281935ce1d68acb004203649fa85c2993314dca4c87c30b860d343e04be397c6002a1a0c82f0e4200d426f882f18060cbc2e284470dfe119c29885670be64aec393871b27f232646b9834126d212943f9949f9d4a26d44db8d791302524e3568e5114d53266167913f285e0bf40da87db193135ce9fc832f075a4a849b4434187b60f543e182b706824d646b987c0a6b30b3ca49434186821f043508233272209ac31883450b8520be9ac8457105d5276147828904d520be9ac8455006a111c37f882f0bda5056540949a905f300c9ac8537288600d42468439086610d42e283ad088e1bfc9fc9415105e527475292a1288229d453e89c11655527637f882f0e3e51141d6949d271d51165368687288952763b88d3f26dd20be29b85c3069a0f6c0158511105e1f02a4dd36101f95056a0a949987b62b329acd35908c600d49ac85c50be6111c37f8e8328994f6650782bd27b1525e070800aa92b0f94a21c13f2885524e16a81c6a9131c7ca43cea5289950be167942ea6b300d42478c030dfe30b435c86c5092611ec24687170e4a521c9ac85ed0b8a0eb49f38d65275551be8638a78a6b330b426f8447291251bc29187bf0b5e16b42d3860d26b21444565838f1dee0d5c42c828f07a600aaa46c13b005551bea378acb071e3bdc42c840706824deaa37c3ad27ce171430988532756006c089810f022a523ca3783d101020acc05e832b08414f9e53d89f527ce29caa37c7cf134a26744bc8b49156e50d4a3785771a721ec4185548989be0b3ca3691410c262c6c2018858a90f00d461687250e2e123423d84930d8a1ae42478c030dfe0f6c1ea82b707ba137c2e294870c5217bc2f68021291214e42d68091291a0c9c9d781690cfe20a4288802aa91b44fca46548987aa5224a48d3ab291f3594863c9f514e628c4505874106971dbc863434186960d04135548987aa0b3c89f91410f820c041968825015e19faa43c3db07aa0adc61694890a72521c565838f291b09aca45c233001552261ed83d5056e521c565838f04d63bdc1a588250f81521e2e293ab1502293ca42cc550f99520ea168a52a4a7494c506548185f60c0c169807aa8ff2134613547d81da288aa3dc5ef004151e631494779502293c3e69475933e2e04a39ccf714a151bea378a44a0f341e4032807b28e30c4c17d546f965628faa36c113022a0c02a35c065269550e614b88349807300c36286b90dfe1c5c3929438a8d31004201867ea8cf284c522879113fd51962bd89d4a8c7210c6135363867623f49b154399ef250e2a30c36314614a064249280a8730eb452794390f9d517e76689b4a8bb50942e1545b85a641e2a2cc35d289d515e1b4836313f95086342896aa62f288453a8a79157227da946ca1b11a628b2766c8f717521f3c50f89f51d9a29ca601c035180617a498b928d027e5082a2ac06505f9514e0328302a8a30c0ca23c1b500154a3660193170a624a34a2183e6a51b300c22a8035180617a40148d8b004a137c23d85310bea158c98b92bb0be61714223928d0e4e1c6c1f0944728a21f6c2e180e313464df2a28cbb526f9511e1f08289051e0ff4201826b26fa06d44d1800aa51b0a4c14b83ad0dfe0f84a288ea5288e1c7c3dc8a1501da01949ca8e3b2519)) (q (ReplayFast.packedGroup 6 0x51f4a3380ed13ca286450e85770eee34e43d68b94963717b42f984df0b8a111c58d885915022854a19805129c9498636f8beb1a8a17cc39287170bda1bfc5408a4f28c6539a6a2c6df0e2e3512766d26111a53516a4286df1a8a29cc53d8777143e1bfc39283c515623b344e14d45a90a2fac36f84df0b8a1b1422386ff08c61c945289483142a3514513806528660144a7293b700ce0c4c58a82faa9cb1f344cf899d16b62d242ac8a451dde28faa19cc8b286552165f586df290a118ca7254f583ae3652a79c7f728ae27ec6248a10a9e3515c1e189faa9cb137c36286ff0c262a0452785c5142a1f34528899f170234545008c8b28d952165f5848f0dbe1bfc2468725149e17a431485c514a25394940946529095396a7287cea9df1fdc5284e119a861fda698cac1145d2fae5f586df1c2234c440654ad9ec207cc40a4d318dfe1c5c392846120162d849ed87cf135221d45298d310eee52d47944d318f9e26745a48a150f2234c44fe54a5a736331ca5253b58b06454a708ce1117d64ed436f51f580ca47d2a38c6151dad4ed637f87170e4a4ea4a7484610d8a4ed4a168065295a0244047804728e153a650f83c527cd52b623187170e4a4ea49eb84470dfe52b49d68a8729d152b69d4942d0926123ca778167295953be9d493d70dfe5194a74c7cd134a26744bc946196922ac48a253a994f629dc9d489f8a76b1c5c23187250dfe2154a7494a70c2a294c9eb8ed7276a287ca308a78a9db1edc44254eb944228642ed8a12a96b28741da8a2e9c232fac36f84631c214ef609e93bca7a7288c53e8bf1146938463928e10a77b04d42df50c18c564f4c2df4e11804e362c223848f091a1c5c70890c1110a4eb69d693aa9c234eac37f8855277a52d470854e99c22293aa3cca271a6228529e9c12d0cf9443e156826a9c232a0470850c18c564302708ca530faa26745a493dd144e0ed450a4beb8dbe1ae401a8beb28c6201c40690f528f238449b181071ace1f0441185bb09a6402c3e386ff091e124c2318725221d4d8e2de85c10c62362a887c35b221e496c54080c7020e41dc9a7816d017a4f4c9b194df29d61f547df89a91396274443a8994a8f31b7c5f5880721ea2034a3180350f6e14c429c947922065374318882708f653841ad86ff0e4a53a450f94eb93ea29cc4c68a30a9d32a04a73c7d529cb267455b9354a9bb20f4a6085bea8f31b7c01a8e10849b1ea412687a297d71b7c01a8e1117d5519652793b7a8ca28da8beca2f22fa27ca974ca151eae3452708c633004a009c6c585bb0f6e4ba25f5c6df08c62faa1e1c37314210f060838e10867b0cec19e83c1078608b45535355942a289c72ec3af286d2fae36f86c50d7200d45f586291cba1edc29c883d278a4d542df850900554d560718103091e123433c4e5d97d618a436f86c50dfe1c5c2de9077091e124c2468725294e19e4424810302d249246b380c1064e0c041ad93b6952b2a5450a4beb8dbe00d45f58a810a721efc3db86c50d72111c9aa863108f6002c0158e5f1cba1c949d5852322c5508ea0889e8a6ab14e43df87b70d8a1ae441e94c10b7e038c00d87170e4a4f143c9823926aa4ffa9e2c7bf1cbe4b8a87fc11121fd4ef650f89f514e63fd45184f579492176c51b4beb8dbe1c5c54080350dfe293c3e689a512f22fac3dc94c90e4a322ca3c93ab286a1d042ed93c497d700d436f8beb149e2a0437f87cd134e25844d28979133e2e0438b86c50d721f0424784930e4a11849d5943517de4ef46c586310b7a41dca198a151eae0da44ff53bd86b616ec2e094b30c2a208c9a79433277a050c32985db0fe24f16509903f13fd4ef620d80bd06552fae5278a810dfe1f344cf8b810e2e216c9e285c117d6012c005872505a24eac929874126b92fae5278a810dfe1f344cf8b810d8a4ef424784930e4a2fac9d553c59b165304318883a97d71704a5980c7269e0c0419380c117d54ef61ad872517de4eaa5f5d25b15021f344cf89a911fa21d450a834117d63d5ca6f5357a7a627ea458d30303511b7e9ab92a10dbe14e4298848d074a119c00e848f277a535c00587bf0f6e148c3dd88b1100e203429186ff150221641cb94230e3e3a9492d8a9d149d22c6012801f0472009c406835b074a00d422386ff0c6643d459a85bf107a2a04063876d0f261c7c372819703324f143e6899f134a4f245d9898b058a22c435a87a527f74fec4f853c5943e29b434393c4916323f445853bda6ae1b7c29883a5254214e4233801d01c616fc30a844729ba4d5c36f8531074a4a8429c8467003a038c2df8615088e4ef49ab86df0a620e94950853908ce007407185bf100e11ec3db8523088e1bfc318882729c23a94a728a1f278a29b2a72ca810dfe538e57d87cca9c300ac72e800a8dbf4d5c95086df004e362c4424b25964a1f3a01ec03d0015537e1d78a248dbf4d5c95084472942185436f94dd8c524ef2a6cc32d13351b7e9ab92a12942185422386df091e52ac23383a5003a1704a6c93bd94a652ec9de54d9a9b2038aa6dd11914795366403882319c91b7e36f935725421c7ca11c807101a21641cb93a48dbf4d5c95094a1006a18c46c585c12966508c23d87c708ce00ac00e801f0e3e447c3c68d670572397411d82990dbe1f02a6bc62b299553562ed8a62a9a72ac450d54d18eee) (ReplayFast.packedGroup 6 0x4eb27b9c5390016118439287bf0dbe0ea401a86ff1ee64d44313862b29a94d4624687bf075200d433c867726a2104c0b294509ee71efc3db8629107220f442494c10b7e0364010823306a20d6c52890c71edb1f3c6e6cf73133d1b7e1d48035059e1b7c7b684df0ace4aec89f8dcd285d4fa651683bb27d13db62478f6ca9171194a175451a59e00827b6c03507523db436f53f5859e1a7c0d881e1279d3db6298856d00de01dc167845f227e0084a4583508dbf0ea416780350dbe137c616913f0d8a0d44682830101c24fd236fc48f0dbd1b8618080b705f51b7e1d480350dbe45648ee84470dfe5144233848d08f6007400f86e10e4e1c6c7b6800b29da0d6c1c094b99d4a4fe4a4286ad12da2ecc4db898718fe27dc53a94b9146553b61678351030e34e2a42cea527f229ac53789f1145a4de43b782a728825212a6ec0df0c6653727b6d15923ba0b3c58d950300163a943069499005608d41a8835b07023db415c93d727ca0a640e686d928c23dcc4ba46e1a8a2111c37094a38dfe5052835c69f004e009406f94ed0f2a0d640c686fc9fb315dc83546e1a8a2528c233801f003a0ea48ee80350dbe456437f95031fb21b8400582cf07020d448ac818723051b8638f82b910aa529c313800b059e1a7c01581e5046a0a641ac86e10b6a1f027eccfd92835528ea7f94510752477422386ff1d4a528aa84ca4b2a0f29344f5925f144d541651f89e924be28929b7d36f14f553fe1d480350dbe540ca28849308ce007c00e91dd08f612348ac82cf088e1bfc39494ff001606c49fc860d293200aca80823503be1eec1a882990b760d6c14d8a530c2a4f5c6da9374aa07037c31585beaa034f3c0ef802aa9ff477431485bb0b7e19e433b87b701be212441e816929fe06c497154ff9d4a4fe418b876d0f764f1415a821b039a292c3568967163a46cc52654fd869208d4a6e939d255d3db653e8a7713f23db451a54fb8ede4c029e7d3cf005553863db94e1278a00aa7ecc7c70c523f642df928f29f3037c0155183859e0e047ed9182a9ab16d4579802aa8a30ea401a86df22b25142637cbef136a33145d48ac118dd514636282cf08c244fca1783511a0a4fd6a4586fa8dbf0b3c26983a5227e1b141a88d05285e038437d823328490ea61d4946725421b7c406835b100e21341a584470e361c9c72094d4a6fb4fd49f443a98dbe1c6c1d4514581da286c4f289fb14221dc498d4e41949627ac7ee8a26987700a472043a99876519c1a586df0e4e4df48a283a908be1b7c3939467062a01944d194f90ace514495d54f98752123c2988ec70ad9518653a8a6f13ee497c51951118f721f6c888826505f950b61828a1aa28b0d2c36f8727119a519c22386ff27ae51e4a5289c31af233148a28e4b299523364668a7c98771b7c1d485811dca519c9238ec687530ea436f94670e361c9c1a584470dfe50b49f143a98dbe519c38d872706961bfc1d484471a064fe475294a527ae51843f994eb26f21ab461d8966a9970f149f45461936a26bc66294609a0729c453e8a77148a29a434285db12d50ea636f94670e361c9c2478467003a0e942468c2d069600d41d48727091e0c544289033294e1edc3dc94b30b82340c0028e4e875330b41d28467003e00746ab82b9075207140c38185000a535ca65860d0c4e53de14c802aa9ab288c53b89f9131a28d2a24cd0b19ed495e0eb8777078a332e6658ab0a2231ee43ed82fe9fef28244f1898d13f93b1e29894b31d8e4d12466ca231fee29da1d4cbeb1a720c0429c94b286971b7c1d4871b06950ea636f883f1e02201c4048c2d1596099435c8f7886971b7c22386ff0752519c2478727069635dc18a91110b8a294446691e1a4ae27ea466c8cd16af29ac4f98b05141123365e689b51af23314725941113e10d2ea3380350dbe0ea446684470dfe1c9c1a58a2114de2d5c53a434b8dbe1c9c01a83a928ce233422394490b8a0d2c50d941d143a492c4fd8a11173e2a7c879434ba9e626d46bc88eb0696265e53589f3145e265c504434b8dfe4fe472589f1145a0d2c50348cd96361c9c8f08a2114de299c53a89f7146653d41d788f7121e23328f0c727088e1bfca6a94490b8a53dc53589f3145e1d448f054f7a84253964f88ff51459535637f8a1b13ca28749258a110d0a1ab45d9898729731dbc6d65449891e444629894b89a8b44444f54af1875e28ba1d4c0350dbe2c6c3e184470dfe519c6168467074a007400f848f0e4e2bc44238bb5107220dc1d486331e32106420e832102d52bc65788ea528922942578cb1b29d62bc46a28a3d148628fc86fc9e9144a27fc3a890de9a8b410c6a285db14de2d5e4fb8a33141a1a140d28b57132d35165338a6113de2c145024af19aae00745f5801f15e21eeca598301031643e2578cb1b29d61f0c3e085391a8a06647528af1147a290c51286b106c62a7c5f74af19d4a4fe48218af10bb627dc5198fa9054e1dbc5d99485930e1e92578ca6714c227bc5158af106c60a9c4c254678e421b7aa2cd043147d50ce7ab8a50a4c351645195043a9aa29d26a2c01f003a1f0c69c8d57108e0c545da883705fe365c0588f19083d34e618082fb063601ea5f5c7bf0b8222146b34b1b8f86211482146df8dfe1b7c3628beb1a8a1c5c3929261163653a453d4b1b8bda17cc2e284471636))))) (q (q (q (ReplayFast.packedGroup 6 0xffc010445990a2001c2c084590ada48e4118802087830f0472751bfa1fe46fa932c2bd12ad48e61c291bf0f720d42130c191086a14dc13085baa2c71d1c9314aeda20652c2130c191086a14dc003826115da1704442910310192bb60c885370dfe2bb48b14e658f8e3992601cc031435458e0c8826108ae111c37f939684c306442298191086a14dc2e080d925aa0982887c7cf133a2d2476b81af103109860c885370dfe0984576c45708aa506a130c191086a14dc2e080d9110a098422a84530dfe111c22b9163005600d401082310e3e4dbc57682cf20b744fc1a84c6f88a60082576c009038e18545768a0b14f229044fa874117ca1dc48528cff1462176c1c183ff24ca2992576c7cf0dcf26745a48f0c8c830e0c1ffc231221d098630a84470dfe09849fe8d4113862f949c7426188ae0642103c3bb146106be3c08f72832306bc10383a9065e1b7c22386ff0c820d6c0c885bb0b7a50c4a858aed094a362c1a4871b071e0994014826127f21c9ca4f936884c31ae41ff41918c8206bc10383a90dbe185478185c1068e06446f18807107e1f5ca068dcd0d061c6c3f7832f088e1bfc3938a4d024e4f5c9f49399102906461d48641040e3c0c2e08349068e036444281af0dbe00d4a7f871b18de1f0c318802b1b9a416c0c88ea527f20d6c19784470dfe0984233801f0e4e0eac42386e71c15098675293f906b6111c37f872708be008413082990dcf4da43b68bef136a35e466286ad0dce41ae63189f0a0b71f0c6e6871b281a41ac13287270395373635c87c098df06bc320835b0e36185422386ff0e4226c675289b127ae20544e189c11af22e045f78fa88c8306bc10383a9006a203432094312a160b5496746419e06456444286410c62002c16a92390055190678185c101b2221430a84470dfe53fc16a8351046608d4010802b0c4e1c849fc845f14a231bc3f993791c96259c5a48640992b077c14c49b194e2325453e46e794ea392c53541af8dce37340d783a92a02081c01a86ff13623c0c2e0888501b2416c40683a9040e00d436f86e71b9a54040d789b11e06170406c86ff110a416c1c7802108be0e1c1a4835b0926123c3068729088e4dc4002807d0dfe189c01581df269e0a6410c93af02d24d6a82dc61505aa111c9ba8c6f17de0d6c1a88233046a0084015845f22c531be4da89af1af24e224d8c2d5088e1bfca85823306a20d6c1c789b127f906be1d4820726c6036406f950105aa00146e686e70dbe00d422386ff0e52123c24981af0c6218a4015823506a20d6c637838f20b600840b6845f00fa4d6e9a7935b017a293c3e7899f16b6536c5f0911913b131be16a936301be06bc318802b046a0d441ad8447136229e464a8a6c93634fe44d88bec835f0b5422385bb2992542c25287b5046606bc63c8351039a0d6c1c793f918de2fb4a4fd49f17dd37361d482070d72540416a87c10dce37343e4550b8b7616f426980d9004137361d482070d72540416a87c10d8a1b9c01a86ff26c6037ca8585bb0c6218a441193cf0056201c6eb81df06b6118c5408a4f275637343e6550ba6c6036435c82d50d8a134c6c58021005208cc4a24c6f98de29e2a80c3a9040e50c4a7fcf0329fb456400552d5a5aa0082a76c0df06b14b561c7880c8dcf081c1d4803525aa4d1407086e700154e169c28be4a9c3142c28786fc8dcf1a7c16a934501b2117c010823306a209943738c78a5ab1c5c10383a90dbe111c37f8467074a007c38f9159110a16ec0e5800b22c6390616a8e40a2c7189ca0a4e418d3e4f3c0f2802a98f308cc0cb4207a5aa1b7c10387270e360ea4197844718f2458c3f78de3149a3904093ca7113f2049c50751638dfe111c298820725aa31e452885390e36002c9fc86df08ce007c39381cb08f60e9424687bf075200d48b180df06a616fc1ad861527c61fd467ed3d719f9458e752852322c60d6c3fa89b526a7224c98bc2bd140131e6103853125aa1c9c233801f003a1c6c1d486df006a111c63c8b1b1d4a072c29885390f7e1edc3dd86ff27f2002c8358847075652141a883530d5a089c2da8967107a2bf43b68b06a5ab1c8410351638f7e1eec1a98dd70b6a4d4c9e74d238e82348c5f7506b9072382c3188e5f0f2532f6a8393e890ff4c5c4fb4207840e21fc36f86ff088e3a942918a4f0f9e32f49ad424b857a415a103c53110fe119c00f847b074a12341d486df0e3e072c125880d22c64dc4a8185390f76002ca708627040d092e43f853108ce007c36f871f0396123c25e847b074a12341d48035088e4b5429c87bf0a461eec005906b29c2092c4fa8a6d1416537615e8d2e84971bfc298941527f2092c840ca6f13ee4204506424b89ce14c43df86ff0b2a189c33c8677040e21541a88167044e51943ea899f134a2e044be898b04954b5643f91638dbe14c4233801f0e3e072c1d28539075200d496a800a90ff123c43f4f899f12223a7b9c3bb145d21fe38b8f728497092c3b88a5284972fbc67b874101fe1e9439a873704961a4c43f46e5a2c62942103c6e50f7e1eec2df85110692081a372c7bf0f761b942878197069216fa96ac7bf0f6e1eeca6e94ed1bae4b549e754ed8f7e1edc3dd94fd06b2065c2da86e5107953564be8734a8a328bc9d6c37317dd4d463df87bb2a013dce29883a908c24b843928f73088e) (q (ReplayFast.packedGroup 6 0x3849b78ad6a8cf12cc005429d8e4a0a72a2ed3f30e6550ae29b85bd0b7603642598020a7e71714691c4a50b750a769eb86ff1fae0a7434187bb0f7a4ad407090c706b20d4c30a822706b62f944e18ba90f9e348c53c50c781c22b5c7fc83530b864aec9cf811509aa184a14ec6ff1fae01f414e80df0d9e264472682d506b13f5e9eb8e1b27c50a769f986ff00fa431c0e182d502e626449eb832f06a20d6ca158a7313ea29e45f787410d1a26d44d78db51a4633145a482a3053a08bc5628be5102e23647eb542b86b650aaa22c531257615c48848568a85750ac9d55441a73e1252a15c6ff1ed9431e4c893d70c1a007c12f8265036e506c53c90c727c60d1c1a880e10f7e502aa0fc1e929ed506e70d83510f7e0b5ca05c1e9053250060158aab9556002a9f9c07d0d9d4fc61c18dd718f14f8e1d693e6892b19f424a867a9c9b264472681c2a7bf1efc1ac510ba216184a9cfc5eb28f5499e93381c2a73317a42b45397859e14c400280e115ae01bc9b785f1038250ba9c7cff925754e2625a800aa6fb12d4015537581c20d4a926c01f24994b3e3e7899d17522d24967536f8b86135489f93679a0a0d5c1478236a6c306e400552cfa856205c7968b2b04ea29d2920ca7513ee29e49b38a0ca47329cc4fa8a311416429459550bf84ca0eaa726c26506a92b1664b8a7280fb00d438d807c84c314dc093c02b01be170a03ec07d04c217cc2f684470dfe049ca0a45ad9a861fca130c12700fa17142238a5127f21fcc9ef89b4824f1c5c01ac261006a42fc91c8ac5217e48e468185ad0e4e1bfc0938e4c997b4df45384127997a01f426f85ad08ce14dc91c90bf1a061c9c56587ef22b6111c37f832f071e2024a0682cf024d48e665e85ad00fa42fc2f68447294547d63e691e5934a45164bc86dea17f01f42d685c5088e1bfca4345ad8b5a115ca33505b878a3ff25e3ca23143a317c5084821a0161b8236fc9eb149a075c5e345ad8e4200d403e86df15961ae413085a70b6216b235cc7bf0b5e3fe22d6c5ad08ae1b7c13085c301c24a44246847b00fa2b2c1c786b904c2137c01a882106a21444118905a8dbf16b465e826100fa137c01a86ff091e123422b87250dbe1714a489477070a17bc010904510924a041a8832b04ae10622d6c7210b591b1689f82cf1a7116b6362826100fa137c01a90bf159617e42f6838f1dee216491c847b091a18342d6905b88ae346c82d50bf84c201f426f8035217e008406c811506a61efc16a82d728b942fe130807d006a11ec246860d217e16b628885ad0b62169a85fc03500fa115c36f872500361b1413084df0b8a1bfc68d8a51291e48e482dc02b01be0644005501383ae27a27dac1bb05fd3c66a1782cf04b2416a65ec07d0be6171422386ff08c6521a2d3c5c303223fe416b9424875329dc4fc8a35144650441a5cae129e90d1e1c2835484c3098403e85a709be0d1c3e183a9159620fc404838f0696001c004843928150ea6130807d0b8a111c37f83a90e36521a1a3c26100fa16ac01a84470dfe0d1c1d487270e3632f46818e4d94a6541c9be4dcda28a51f2681c84d184532f63f786ff065e2e646f18127949a32f40934aeb883a1f7c20b43478752098403e86150b8a111c37f871b1c9a3a945f294411381098603e82610bda0d1c54084470dfe0ea4a4d4435871e2baa130c347086a098422386ff1502115c5288a4b26c2392a21ac61500fa171422386ff0c520ea4a228e4d1f6a292a1d4c45704c10d1e22a826180fa00d41d484df0b5644d42d3826108ce2b246e642618b564aec0c88ac71ff1064616a823306b101f60c880070a6e10d421c8261068e01f42dd49b1a7e2292a1a3c80d100e1704442940d068e440a03ec19104c214dc0048007006a111c37f807d13622c6c9b186310c66393c881802b0036040c11d845708aa1c9c38d8d0305723a949fc94850d5a2ecc4c381e905321db451394091b5a27da681c7c3108e107478c8836936301f430a819104c200d422386ff08aa26c422b87270e36340c9f994a523ca2f924d8c4350a6e001c2238457091a1c9c38d86ff0b8226c44288e4f0782040c3f1868092df06ec8fa43ff8a1e1e5203ec3ff032210d429b85c101b222141308035259e404c9b7863100561154393807c90e70b3c3e0407d88ae4fe41978007088e1bfc247849308a61c6c0108ea5290a52e411886ad06b60d444b78bb3059e4d644398987269e01f49b4826b017a490414d90bea59f064421a85370b8203644428261006a4dbc318884700564d6c39392cf0012071c9c4536f87fe064421a8537110a09849b7941f26e94e262299238a6eb1854015850f0e4e10e42198009088e1bfca0c93750e424f8a9bac4470dfe2f944e189c11af233145c0939b08ae4fe4752939ea6df11540c8535b859e0e0418a92d487ff064429b8435110a189c015803504c22c6c2e080d907fe1c9c29b8b1b0872111c37f84570c2a26c43e287c1059e4d6c5f2940114f94d6e9fc89c3138235e45c08e4714de281c6e0d3ad145926c69f193e527d21166182946087ff185422386ff10a24b3c1ff871d063e0abc6e089b087ff11641ff52d586a20a1420c43ffa59e002400383ff059e0e048c1835104b207121ffd2cf0c2a00240e3871b259e111c37f89b108a60d6c1ff52cf8d8a116c91cc38507ff) (ReplayFast.packedGroup 6 0x401480594012016147c1c69525002616342f6849b2a52139439e88011dd2544c72b853717d652cc8fc5529896212cc23a50058bda203439e9529037640147745529a7ae0bec1678beb097e1294a93c9c112fa451a774c19903761abc01089670a3e2c7424d8ee9149954962c6831700e2058c70a5523a7ae17dc565900b101209743e7899d16924f7425f83ad22955486290849a9bcf2e043fa82dd1bcd547e95292baaa2f545c529551d97021fd48ce891706ea220c0bc88bf035154065c087f50fe6093c2f2837d2a023172983c1df260d546e37f8b52a08728fc53190430aee3432a8cc3bb04e9545ea8b8a4ca1c328cc8708a20aa2f05f4a8ad50f1495544e2f5851f0ced54461828a42aa1f0c14528550d8b0e454a99acee7266a2172a80c44b0a86245c16682cb10b931e616a8c789e2b04fc78a54ff857a1a140d28d6f1dc225d2a7cc28f06a553de15f898e996316ec65885bea9d308c41a846638cc6059c97351b5a36a267aa6dc38507a21072770cbb311d23b82a62c00500f552e618881bb043552c657294a585ae1f02a51c5310ad1527e0638cbea9231e3c54f893a8eb7177c3ad87f2a91f0e240dd82cf05f53e563ae8f94a90f148c2de5485863a059c210547b943a234c517528b859e4a2c0105471a016202a91ccff92471431e16b90c6a19f0ef486753b9a57614c45a58077277151be27586d6a883402c406541f899e1ab29ccc02102ca51028d3c9a910ea267c5c08377234e1fda8cdc37b2335336e298857f273100d637f844719b600d28efc25923bd433e8ce90cea83711343ad86aca81713cc83a51af89ee1efc76e44f797662e048d7442f89ee10bc235540189c200d2174c06106e20ba29ffc12d27cf040c0b453e3920a161c79d53a99236113a76ec97d1702313c9f98b0082fb05f439293a89be301bc4824bc7a2de267a0bec17d0dfe2f1c39294e8978f05f476e44bf95622f1a103c0270c5611020bec725097e05f45c583910bf203649eb875f0e7a1bfc6f88206a60326044e2420794e61a344fa93e728220eb41038975068e25f49384df18f9e26745a493d71dae4f7430a83ad1be216f225fc725097e4ea2920c363260112fe39292410dfe12fca7453d98b0e2a429c4c57515022a4471d5241897e3b7637f87251db946a603883029dbb4f5c83c8edd0f9d2a462988a90a307460427b8989198a325a76ed3d71db941e650e921313c93f5e4748b8123ee46a458f4b4b8a6201dca3d485586d20afc19c46c18d8200d235bc369187906be40c81af102912fe25f817d0d861b0435b86ff0e4a2d2c42a820727cd2d2e1678b4b0ed2007426b84e322b23f5c8c14b4b87020b3c00f801b04ba4dd4726907907a60f4429881eb18f2500242ac2cf0e7a2d2c3b4801d09ae138c26e8fd727524f5ca3893a90b7e215454087cd286649025a5c2cf071209741a883ad27521f3c5a593dc9faf14c49bd44bf82fa1b0435b86ff097e1c947eb537587064b3e12e83509faf18349d48fd7259e1da426b84e326ea16ec30a8be5138633145d487cf14e650444fa53758a464dd453989f50dd2282a9bad3d723cb47943e752cf803e0e0c131825d1c9a0d441a387bf05aa037ca05527f894a45be4be8732897f05f436086b70e4a1cf419786ff097e4f5c8b78769003a135c27184dd22b25114a378ed70c2a16fc42a87cf1dae267c5c08a511bea33dc9ae86431409215642a86770b1a53128b7c26304ba09a48b744bf94f629f44fc84bf0f9d45be30693a922de3f5c9eb820706aa0d4406f82d5283549064cf89a5170225e43f9939a840f081c53d5239a57630fa8b7d3d924824b3c91c510f896e456270dd38927fd358647b911694630d3425a85c2853b0e3c565417d8e4a4ea40be86ff053a1ef46b092b50e4a03845398e1b0bda47745184e1ba6e22b2c9f18ff89463282c51889f49ac30a740be86ff1ac24dc4565838f27ae386c3de9375256935862f68807109e358430a910e9ac32b5c95a429d8e4a3584539817d00fa1b3c562860d0dfe26448b79371159609940db8ef71c9a0a728b7c9f5158a282c518c5ed100e213c7e08a309ac31c940be807d0d9e2b149eb860d0dfe26448b781b7030a2b2c4039371101a213c1c882b900421f3c28f899d09ca2d242588d611ca545be3678ac5132218340e18265101a3bdc72685ed053b2164005899103860994726853715560a748b6c3d307a200aa7e0c1d71ade0af457090389ca70b541ac829929f1393616b916c958b47740e08aca853b070c12f89911c9a037ca0f417d8dfe05f453d8a7d053a1a6434d800b183629dc3468741170225f467b8e530b8a12948ac429d865e29ec14e8a0f00fa1b3c0df93a8897f29dc3b7868d0e82267c4d28b8112fa262c4bc8cf717de394c39a8f470db203fc261927e853b29dc3b7868d0e821bfc14e8b8112fa33dc5f78f971ca61cd407f84c3110e23747f9916f15810a7637f8c1a82fb1bfc2ca93d7053a521434194870c2a2f944e189c1138a33144be898b1f8229cc53c92b5158a353c3a0802d0e661cd43d184e9097e10b4256817d1d153f0630a93d71f81521e3dd82cf27ae521c53c92b50e82431c56b83ad0b8a30066008816a90f0b3c9eb86ff0f761f3c4ce8b49102e0eb486392b4a90b0a7403e86cf03724b8c167937aa8f74aec2b8536f859e))) (q (q (ReplayFast.packedGroup 6 0x500693b885a9a830f64015433394a2350437f87290ec601f4a26851d00a654dc286953b0f9a267c4be8b810eda212431f93f91d4a07bc2ca953f19ee1fd429189170e6a0ccc50d82bd280154de029944d0a3a21246a0876300fa4fe475287290dfe2944a9b953d0a3a009c288939d196212140818678aa7f14749fc8ea52a6e16eca9ec4a50a0a54ec3e6899f170254e43fa8a2f06c62872a9dc57524f65192a9cc97d1ca154de2e2866b105e26d46628ba90f9a2934a32953599e632d60098cb4a89b35049fc86ff15021f344cf8b8114a2470ea1987f29a831d8c03e87290dfe009ca988ea51d86293442d83e90a7a4fe40f785c52576513411f8d4112fe26244da87f314de28843b787350f4a451c11582a923863242a99c5c52a4554c629885e916da15fc83b856aaa5f00742718cb0aa5b0f7400590c78a72431aa95d4f513c5471e1b191c6aa4b13542e15523987e241409b907692af0b141b48956aa3b1f342ba928128c9545e1d69436a8032e045d98c7f0e8e45ac72593b98996093c07f837d12a6150ca8e53a997024e9e51b8a491c0a294227acbb3170225f45288a4b189e392c63f874722d6132c1ad80ff049e0d4462e8227125a1cd427a8738a71f16ac9c7527f800e00242218d54a3f34df425b51c7858a0cea8bfca2d230a286a84bc82f29d64de43a39185144a381451541658c5217bc0b2867c9edf515c3fa4ec38a6216f483b8570963f2c7c1a04b4b80362d2a749d3b900413a2e3dc82fc9b6f0f64319883a99bf2944a198a271913234c50a4af595ea1f32625ca4914a228544788a269847284455c89e697c325e44c5877b236609c43d2405380a6294a5a9c27d11792c9e02c8abc82fb17cc298880b100e0e3480584e109ae52cc482405382fa014c525494d98be28b2373ce9308d513b683a84bf92662392029c053149d0f1e2bc8bb316b623a46f98b1918a23ce455e87b11e0d0a863428b19157a1ab2029c17d0dfe1654029873d0f9e267c4d2899d176625f44c58b491d4a4f5c3568df50f4a451c5f28817098e2edc7759075125e3f5213ec92308d5014e59384bf2a2e05f437f859500fa3a949eb83c700a6282439f87cf223237d46548ed7133e322426384ed033e25f42919147122e41d421382c31d15014e9eb827d129a014c4828f3b1b1a30fc37387cc80a7014c1508c8f15eb47e484b89d285434f5c4cf89a512fa262c39f91470f46129428984e5274d014e42c82a100a52536761894d0f9a14c4644427da7ae336c4a6880d06b6014c4278c2280a71f3c4cf89a5133a2d6c47489791692252c5e2917f217a014c5a98be108962f9413e93dc929b27fc4e6873f0af62d0c3e68199133e2694644897d12f21eec3df85370a722c1c5e2800b044e2bd21e3c17d164e12fca8b87290dfe17142f985f7159617b452693d71b6e337c6258a3b13a6284c8fc873f057e446482b894d1bea471c21483c7098e4ea266fca0513fe337c4ce8b491edd36de9eb92df1b6e28dc625cc4b1982425e66f89d69897267c4d2899d17662d6c474897d12f22d244a58bc51896275c2bb873f18e62c1c5ce8b2b1e7247242258277212d2d4e5a98a249897017c62590ed04aa2f94492842ea3f315f42bd8a3aa2ff2d4c4e84db7940a27fc7618cdf22ee20244cf819910b225f41588db69edf2ac44fd4ec3940a15f44e64b27964e293a74fcacb0ffe0ac420c4d4f8e7e2f946a793851386073414d8d7922fe086a6dece9f1d852c9e5938a4c9913267c4ce897d1692451c5f284a5191136de6de826a964f05f43949401063a004c37f91f90e7a2c9c2ba848f0f9a26944c589791ede36da593c17d0e52545ca0091f90e7a1a14a91831d002649fc5938c8f1502528c22f80350ece259c1588267163a3dbc10d51f982fa1ca4a00831d00261bfc03e91f90aea1f344d2898b12f22f140e6873f1b6d47e60be87292a2e500403e952300261bfc93f94a323f149fe0be87292a2e5004a9180130dfe17cc8fcca8124fe1f326dbc7771b6e47e2a91c31d002617b442781670b1a12543159154a8035004527551ba22a2af2a40c5870ad150069eb86ff28021f3c4ce8b491ee6205aa00d51b144d49fe39f8b26a3b714c48ed51f98d0a47e48024b278eee1bfc4cf89a51766262c4bc87a30a261bfc3428777006a2c9a802c6850eee2c644b38bb3163a261c7edc6d71b721e8a25fca4f2a2e05f439486ff097e0e5c1888ee91d4a4f5c7ed9005101a1cf46d48d8d28021f3444a82fb133e49fc5f551f98aea2d0a7edcea5072e3ba4188801323f220346d494011fb60bec18182d317d60b4403a800b24660e9426b843b0ece126c15894b9016207b41498416a8031cf40cc81bb168600842709388a3f30c441cb8acb03760ac4a5c82fb05a207b4149828d08321ffc135500586220e5c2f98acb0bf206eca404ee9909e329225fd51702fa1ca437f8ee910b24f5c25f8d8d0f9a26745a4952310160e34a3c44bf862e12fc403880b071a402c27093890f9a26745a49478897f17cc2fb8acb150206ec3e69141133a2d2425f4ee982fa1bfc7748cdb1d4a25a401a4ee9aa2e17b40be87290dfe3ba4a3287cd133a2d249eb9005071a12fa691cd23228d40169eb8ea50f9a26745a4880d0e7a36a45a18199097e0b3c9bb800501c23fc2774c6ff062e163400995251d4a) (ReplayFast.packedGroup 6 0x33be2f98ec289db21042f68e51203a13b43db8539194a20e48818cef245d13b62f688411b4912d637f84ed096933be28485be89db148c2988a810f9a267c7528e6d142912d6394803500a61bfc25a91e510863bfc5408da510860fa40f78acb29360e6411f876d0b2a285467787cd134a262c4cf897d1d4a1ccc39a87a50f461304274822b09da0aa28f2c4b5203a1bfc8f285bb094a4d945409422a453040c0b651e58e5207bc01a86ff0be62b2c11f8a812452479450a44b58e5200d402986ff096a4eac93d94a10b7612949c494238f9a267c4be941f9496451c9f1c76f14994eae4218311226e20d293dc4b50e5200d4565823f0be607bc37f8a8124530b6c7528a15058a1f344ce8ab7133e2a5448b8a3714962934184917703b240c225ac03500a61bfc91494a11b4a16f442180c7092a12d450a8a0118470d7451344b58f9e267c4748b5b1766496c6118a1313f64f2425a854f1649308e3e7899f11fa496c61151e5a4b6479291fcda9101948a601a86ff0b8a17cc54087cd2936267c4ce925b16b623a450a8ea5140253dc51b8f171e72151c5258abd05c94796a4d8a0123ca289a909c027284d47961ae87cf133a3a9459294f70a8e28da25aca1b143a286450989fb14221cfc2bb8f391e0e0a82071c027000e12d407185c2a243099408380209faf267455b899f11d23184a958a089ca317b4420906d1b49308e54a833a892b4f8ca5144018996507a01ad229006a4eaa199c5390f7e142497185bf03722bb201ac03524521bfc3b691e4806b0ccc91480530dfe2bd401a87b720da20f442483ad0f9e267c5c08741230a308c517403580a600d419992291ca21bfc7eb8849107620d46db83ad08021714a2f8cf6880316f424a907707f610047454fd7a4522bd437f87cf133e2e044be8cf70b8a16ec2528741230a35945174e518dfe2bd43608e510f6a1f3c7eb899e9ca320d442494571ed935764249120987f25f45c08d5d19ed0cce37f922906664eac5408c3f0f9935762e294590b761d04728455d808a35742e184d50b790cce199855d0f260094914876d006a1b0437f8ec3247e29d490989f6a47f350c5e3455da4520ccc01a86ff004e142491f8a810f9a267c9d5897d170214243b6927b0a4633dca75945917de1a3474687410ab949ee5e385baa47f1b0437f85311d86170c83b856f0aea1f344cf8b81178e2942914c725006948462c992e69faf28547eb8a00a0f34ba45004333806a0ccc39293aa9ca312946b24333806a1bfc19987250f9e30fe4cf89a5170225e467b943528b2176ca114af5a0f21dbc50e46bb8f7a1aec17d433380a600d43608af510b620ec199952295eb2bd401a80530d821bfc93b883d0f6a1f3c4cf8b81187e2f1c7614c3f933e2e0429886c1178e2a1461f85bb120a161c06980dd094a3cec728802109ae12cc9b086ce9ca30704367873d149a267c4be8d658d1a39425e3c5c519ed2bd601a86c1004e3b0c199c5c50dfe359201aca5100a60ccc01a87290dfe2f1c9088af50f9d32d668591b295eb1db457a81ef0dfe267c5c0897d196a48a441c87b71d4a4fe4a2e87f2a4530a5c6a04cb58c7e165465a927aa4232bd437f80270a061434284876327f201f4a9d87cd133e2e043f985c5092a4e74688c10319612f1e0298333006a2bd431f872903de1bfc41d8bc71a2248443e74d119a2249ea908c595196a34466db9228978f014c1998835107641b401a8af50dfe009c014851d07be4fe4a8e8ea5133e2e044be8bef0fe60d6c2e284950b7a16ec2009077094a3a2c399923f23ee285257ac5e916da529c24a812d2a6100d652886ff15ea54fc90880350f262f1c012944c806b014c90883330dfe20ec93b91b11a22267c5d98ea5178e00d4a995211804e54f25e3c6ff27f216b257ac3330e52014c37f88350eda2f1c54087cd133e2e046c686ff1d4a1d8c9fc807d0fe62bd4a75852324212f1e0298333107220d491785310a12170c2dd8ce5287d0cce5288333178e1bfc0298729109254043e755418cea4552a80d27b0c7e07bc2ca8cb4a4f728bc93e8a1c996b46c465a899ea363286c93e8a2c996b2e045d98685196a313a821c1310276030a65accb50ea22e7c95e918523ee132ca808a24996b2e046278a11155e1a145c08bb324962e7c3fa93b925790cce5e3872903de1bfc2ca885b07d23a949fc833314ea29bc5108a4323621dbc4cf89a5176625f44c58be127461d2439987350f461e942749075045212fe25f82a886671d8c03e8ea5178e0ccc39486ff2a7e32d43c9927b208629aa93dc76d15ea1eec29192e3278a1f3c0d8899f1a47496c7464af5a7f248dc57a897f136a1fcc2e28d2326f12bd66628ba90dae1f3457a84690aea49eaa9fd3f90f6e1f3c4cf8b811b1a1fcc9bc876f1db9515618881b10605500618894549b1b29aca2c8c4e996b014ca00883c978f1d8c03e8cdb14a21d8c03e93f91d4a14c419987290dfe54fc3b68793004a32d461f85bb20ee12942b58575178e1f3265ac76300fa4fe475286ff0b8a17c43f98521136a33145d487cd0aea29346c68cb50dad54fe42d876300fa4fe4298872900a61bfca9e83d9107a1ee43e7899f17022fbc3f9835b0b8a30fc4828569025a161c79d8311082e084417d553da7f21bfc9b285c50b5954de1588416a89b17149b2d3651d85)) (q (ReplayFast.packedGroup 6 0x479452954a7807e041403d521f857e53cca2b9259136a35e447586b30a8e0b9a56ec2bb0f622b7417e4bbb857e424a3eed21f144d057e1ca81131d1500d601a815f177614c478085f30fba15b47638568977700d43908bbaa943285451b8a49144e22344ea4bbb82be528427680350e4e2eea794c8751ea52eee0af8035294220fca538b0c932f3ca45dd8996aa87292c5008a27263627aaa9fc73f140d54f66729532aa77281c4f18dad13f9529ea50815f006a20fc74e8d830f86340c6188e7f07b248bc2848503294e2b2c40282632a761f8c1908015093630b429b80e2aa771fa4210859102d554ce00385392196170aa53c83f1d3a201c6d494a6aa6317dc565900b04ce2022a95c107021a11042df84fd0cf9528601a87212941539e77b86c32015528601a815f2942539c42585ed194a201c134951d1b321d9aa8ecca50bda39fc5b08aef09ba4304658550188424efc0988bbea9cf00d439394a1274953960768a1ca9a70afc69754a1806a1c9c01a815f2942287453b8a6b13e60f14a2f873f1c3a28baa65c84b0bda3294403900b09ae1374860952ea94f4f0c65854a1806a057c92f945f9a06213418a8e7f072e2f6c89b8acb23c6513e13392a5289e0bea92fd45f1446286c4f2925f1421517e51389eb1496075ca7a88f912f22f14529545d854e4b62a27c04100f5057e52680350e42057aa26c6df15c250da920c741248123ce4799116a85b1d8c03e5261a4c228820afc15f14a2292c01a872723c21d443938a0112ae27aa913ca01057e489a86fd0df1425509e14981eca7ab1ddc53e53998eee29c29b9cb49197940163a889569fbf29bc53e887f2009057e01a872102bd3ed634d863882bf00d4393815e961b1f0c9cc44599be20b4c0378fb52575057e0af85310a7a00d437f85950b0a11643e1876300fa2d2c93d93d90ad215bc00a85c50be201bc5758b0d06b63f7c005937327333a7441a92e7a42648ba7efc0e30a42126c8b9843b0f82170ca1f8d67203a20f2586d3f91d4a513c3fc89b5136e33144c58981286a1f5c4b58cf31aca1dbc6d3842709e2324458684ac95d70c546bb47d7a9ca286a22cc15f006a161429886ff0ec601f45a5927b27b215a42f892bb08b20c540328aeb0f721f5c17d825f08321084098816a997b534c5384459a7aa116465e4aeb82be00d429885850ec601f42b7806f0ad217c49ec801524f62d2c9fc8ea50dfe1fa442b80651c66002c0718521093611a421d85c31b7e50fc575829b0ede3f7c36b527b8a6217a4888c5810ad1057e01a872102bd377e4f78ff51455327e93d8a128cdb0b44906434b811e013a0afc15f14a105961a58c6282bf377c01a876300fa0594a13815f14e21c9c37f94ca82cb00d43e18b1b108a20d480e922f16162c9c2818509193e0c643f4921300ca05940108cb1056219b42104c9fa3c6162c973415f806a1c9c6ef80350dfe057c18293d482bf162c42883152066544c3db87b92732019400d911105f6097c20c8421277e059c0af807b20ee001c64f44f989f21fca920c9e924822892a13d42d1445377e6ef8a50a12333146314ddf806a1c9c52580352a2a294c37f8ddf212e26d4662876f0dbd377e3e193f91d4a211c18a88350eda42446ef85db0fe64eae4da91af998a1b7a6efcddf286942464f491af212149ee4f48ff5144947d60c2800aa3cb1e04a3c4ddfa35e25d26dbc3c5142534ee3c08a529a6339545384b27804e00742f584b11961261629885f31b491b0e3af85f7100d1aee80e8db687d716ec1f585c2896b01845934497926a230c0d44035806a293a199c2c506c646141d78d3a84730a7c3bd8984806b014c01a84ed096a1b0424b87bb0d7640749718af5159608e419981b9278a1e4a11cc03500a613b425a86c1092e1eec35d92e315ea2b2c3b68531150214dc3df94630dfe1f344d2898b12f2479400e90cb0b7e041c406873d0d864f1411c8197039a1c944f58cb31a612bd63b081b70d9d1aee24b85310f7e1eec01a805309da12d4360906d15ea36146ef91f517161b0c3af88010d760c042df844100e248cc2829210a3eb1eec3678e6d83724b8a6efc7bb20da36143db883d0f7e518c0df92130d9e1d7c40086bb0881361656587ff03821b3a57ac053092e1edc41e83ad20da14c401a84ed1502148c3dd84b528c61b0437f87cd133e26944ce89a911d2262c43a8af524f6361439e8ddf13d63ca4346876f29ee32cc4fe4ddf943a1dbc8fa4d85901a1b3c1ad81991bbe27ac6c28e6ca4f714e429b87bb15961ffc36781b7001547d64f28cb31421125e57a8053006a13b425a86c1092e4074677876d0dfe2a048fa4497806a014c27684b5092e2bd493d46bb901a2e2c36186baa6cb24145a58b8b172e203293dc4ed150e518c37f94e6a3cb2e2c40686cf04ca0e827ebc01d096d39b676589fc9bbf27947658a1095eb014c01a84ed0e4a12d235dc1050601125e01a805309da12d4a3186c115961d843928497073a070436787bd0d321a6c35d8301065a19ce033800a892f014c01a84ed096a1b043928acb0ec217cc54085f90bee518c37f87d515ea26944bc84970f6a1b3c0cc8fd7145e50444f34497864e1b04029883d2426148424b943f0b8612dc2aec0090d32355224bc053107a001c2ae84b708ea170c9088ddf026e19cc0b68497017d) (ReplayFast.packedGroup 6 0x1ffc74f8df30636520c0e08b410d95520e18d94830b221fac3dc82fb03765422a41c31b14ee16443f587b905f606eca804df39d3e208435b87ff10062b2c42580351be6070436586d10f761ef49c382fb060200543f094a70b8648cc6c58505094137ce41086b707f21714425884d14a628549eb936d146e416c55889c3138223dc662897d149a30ac4ea8a4b2366252c39f9147058a076418580850106076c6f984f1084e2a9a74fc6b7159620843ff884b109a0fe401a8c051d3e520ca3e80ed29ca28444fd89e51f831c247e05483864606f4aa986ca9d3f294c50a8ccba7ae37341918ea524b62ac44e1889300264f5c55889c910ea27044be89c3198a28dc5268c2b1402289c5248a4b283e46cc6a783b309e64b12602c6b71042212c426955a90431adc410888d8bda532c652880704d254746cc952b074120861fc86b7006a20844038da510161eec3db87bf0fce3014a3f86c329ce2e2c083844100524b8c12d836524b60c9450a81b320b628dc0cb81cd149222349eb8cca911b2784507888d1469301635b80351b4a1edc3f38807101609a429b8da90ece2bbc27084dd1962009c23a8c051b320c6c18c9130980b0c8418f913090430fe435b80350bee17e4410947f29ce2e2c60787b50fca1644a9e48218d6e17dc1fc80351d3e520c18d8c052a621fb43dc8820a9073c9c6f08dcc9d3f1adc2fb83f9006a3a7ca98900b2906517caafca4d142a416caaec76f24195406538870107514f869f08a44a9070c649c387b90fcd3a7e1fc86b7006a556ca418acb1a06098c13385f716c20c7c74f95010439556e1fc953d942a30c682d9558984f23ac1718b0d80be27521fcc6b7006a1f0c41f87e71d3a360c586922f203a309c681831f064230c41fc85030a1254bc00a880b093a54f4a1f92a10a6e170a473c2e329ee239aaacca15144e28dc50089d5111a29226b6cd6d1edd37263648dc90889555689e81bf044a088415781eca11f53d44fb48dfa9ea27ba35bc03511be1adc18a908f2aa9555e26b86c8aaab294401a88df0d6e0c544788a4d2866294c3bb8a1510ee2ac2aa9c7b51ef944f60dc913caaa344eca8bc6cd28b3115c64553e789be1b22478c7c3108e1f9a35bc8df11e21adc52880351d92496c5268a37142a28044ea836900be0b8c4738b49156e4f9c7778a52a7cf21443e18b1b170e545a846c31f21191ade52893e70d6d49d62c892748d6f285435b8a4ca7cf237c47887c3108e3a7441a8b87075a1db4906ca4d13d61c24a2646b7a86628045298d3b0d6d237e46f8a50a203163c88048df942a289c46f945927ce4832aa7c58f06361fb29f3ca530e821dbc937520d94ee4f5c3a0926ea3cb19f49f385bea2030c8c3f648df94a2237c5264ddf9d1a27026bdd1011891237e46f91e519bd30fe18d8f7c91bf28543e188f1006a28dc9068bfb2aa2553c89988df0646494caa98c3f0f76148c6ef8f751af6046e0cc811a9bbf176c6ef4d7b9af653caaa9d25b28ae4d5447a8b8111d253cc2a582e2987f30fc47a9354aaa348dc3dd8c390a42140c953554f8942128c800850d254f484c41e520d91e21f0c51b8b0d0b221f8446f92a70f7e14e429b920d00154a9e7da80352a9e4a9c89087bd05a6359c00e801b02121da4aa885baa54f16f42e1924d09aa184c953876902260bf43de82d32aa35094364554f804e407441e8137288616f42e1924d09aa1da425b954d8d321b2246fd45711be148c92d8bef220344044da48dfa8ae237ca50925b17de30fc4da890d11d6311c1a054a1875e274246fc8df24b6515c19d80c72941237e47e88df121a26ec9748340a94316f42e294f3137621d4a508340aa8b0c8c7be5459806a4a363e188452049491e16295449d9321442c78ec8a44f51a428e802a91e323c452549578cde255c2514c9f8f6e16ec2de83a5269e162c0098dd50cea128a478ca4d11e2162c01a950f14a62f363e188450fc92d5e1d284990876141423a4957894210cc92340f3848e03cc19d48f194a2552447888471d3a0eb464f8315063e0c848f08d8d16ae51649bc85db0ea228144ab89ee96af478492d8bcd136a23ac47b8b571cee075c4f189cb06d2311a6c6ca3d13fe2c144f44c9faa9223c43e18847006a1f9a478c8f114a12eee5108a0d14ce290c1d7888c91e32eec47883190636363464f87d69b1b28746c68a62993f2eec4788319193e437e6ef8a18993f2eec4788319193e176caa68c4e993f327c51f48f1aa921f0c01a87eb11e216449bc928d137621d45308a2d143630be92289d891e355243e180350fd630bcaa487c3006a1fac2c888f09b1b28bc6c689db1e5326ec43a924491e3285447885db189e26ec43a8a2717eb49144ea48f1942628944e983630ea21fd44dd8875144a537c4784bbb97ea3ca450e8a6b14122eec582832313e53ca65248f2921be0c8c91391e0a1bf289c50085db06e61fdc4da894321a6273c15f87dc9e53284c51e8a3b144a27fc86f8aaf064626eca6f8f2913a52eee50e8a3f14c628bc5048bbb13b52fd652480352a921f0c51b925b14022fd43ee554d936a23dc9aa47fb942228b4a2b87faaa97299c5308a63060a29a2aa4d515149947fe15f91feaa2b54545295511aa2228f2aa3c89304e9551613a88f7190d3dfe7bf8274a243529c17e82ff1aae44828f2c9af1692)))) (q (q (ReplayFast.packedGroup 6 0x2c646e582a5206139fe1fc86290c2a294c5138a5122c6292a6dec305145935de0df87252aa1337e22b933090ab06fc89e86b7844a088414381ec8733293c35b8399149a28045fa8a5110aa0fe45fa861514a650cc8c5485587f218c4319885497eb51fca2f4855908e2bac3e1831500560f5c41b828b083e10642c892fc8d6f29343468a4d142a0e6442a83f90c2a28045298a27035e270c47b94f513d62fd435b4c27a7e2279a35bccbf0d6d2fd618c83f918761c840df913d03da087488382b505f6098c3de8fee90ab1f0c42a883f1402289ca738a4b0ede1cfc3978b6f13d521563e18a5110aa252e5138ff513d521565008a49144e337c5bb89bb0b2221d45fa472f8e0236b44b98c628a8b451c3a484ac8733293c079c72f073203cc2a2868d1439151631485450d1a29dc428858b0f221cb618f87270fd915163d786290c2a15144258ca506b61a3451f8a77295a1e444e188eb188e1b566f089da8a8b18a430a868d14ee28bc53a94b524c620644e088fd0e5a215229fc6d5207103ce52680f3142913ae4e1840b857a224a1e0cb81275903ce39783990c52185407985ed1096201c405826909d651fc5b08df309c21374313858b0d024fb420587ed0fd21c9c3db86630b8211d400383c089d7212c2f68807101609a41ad82db074204340888a37057e294c513877710361e444e19275184d133e19287ec81e71cbc1cc86290c2a03cc267872705cd133e428908d05cf1e445294247802a453a079c2bf0c7e16540798a53144e294476683b506ba178c2f28f61138627044758893170223f429485270a8a091c19c82e7110605dc43240f3857e28945228a4306ba3b341da92631ec2133c4e08b8111fa03ca1ccd2eb149a1cbc30a82db0a7e0e6450a8a53146e1ddc40a8dbd138627044e285290a4e35e46628b81131641e4528947f1a06292c615873d178a252c3d191c909d61b9a1ccc399142930c650c8a2129d61d047a187f2873328dc61888470c6618c416d8d771cfe398c0158d0328fe211c3e183d7106e0a2c20f841d063e2d841cc8ccb0396135c77d85c119ca440a6bbc2bf14a250cc4ea83691eed30c619085911aed14fe50a872f05b614fc0768cbf1861397685e903c997f164400987271ce618ec09e81331ba930c616d8c308a7f1cbc29f8cbf14a2289c1ae883f131a520a678c83f06c932fe16d8a2711370ebcaac47dd99e20b8c0cf889a8a7f285430a94870c2a1f0c51b87dd0a7e4ba451389b511ee3df41918e5c8a7f1fbc16d8a27197e14a4a1992e91492292c61589b90ea2487ca0489610a7e546a65fc2bf197e263c53089af155d52ae003800905b1528e26e8520a90f1fbca198a531d9a289a3eec2bf0fba2922a41cde113d550a615881bd190150462c6815d0cf540f662e903d10b94976250925d0945502e03085dd0aa54f3e0308552a6cb1d540d38b18993314c464c504780264f3a70ec73f1c3926f60029046839326f40e449579096255a6c2cd8526c94e862f993a0900b20146f153f18e125042612c84f18490cf6162833c9b931a646e452478776491a64ccc990ad14f3e2c394cca5a3540ca6b5047a5a203a24decddd208d255e2c089bc8cd719ac4ab46638cce198a24ac5f3092908e6380823897c31c045f052d587a24b529b3c2cf26cd4f1616a93f0a74352ac80b49558d3e4e82402c80512a94ace00f92b29fe30b3c7f84d859b0a539a9adc3d126b52aae9718aaa9e33007c78c4ec78ace3b1a9c5c2d5279d075634681d4981b15e460652a380124a8a90bc7c7242d4b3615e8c869abb18bc6ae52ad856252e294ed42915ad4a3e168938aa44b14d496651ed8d2e47b2895c4e32559447e298929ca0eb1f1c947505b865e416a57ac69b15e939463148e50a02f17cca5144c18982502a77dc7bb27893a7e1688efa9c87130483a4dd18f8e447a665c269225532fe15f85db202e3452640c31d244930167c5845090432a344cf88e9135221d41d989a712c226944bc82bf0e0e0d745928059133a2084a7b8cf31582149c2a290bd10c22494552842f0a2a19425a0c1490ca520863bd90bb0db11cbe1fc8a4e8d6f29343bb8ab1138627144e48cc5131621d451b8a27149230ac5259483058a372c6d3868506be0d84640889287f3293401a86b707f230143978a5327ae2d044108a15156227044be831b1efa1ed43db85bb094a359439e87652881208601a86b71042212c602872f06362d045abc5910fd61edc2dd923316ad0ea653b83a90e1227e2397ca1507f2208435b884d1096294c9eb8c051996416c55886a31386270447588f711fa32fc5178a0906ba1cbc88b8cf1118a390a65fc82107f21adc4268a5327ae2ac44e088fd20b6496c5a08a2714021a3465f8917018e521a602ca1507f230145a086b71042212c426905b14a64f744e48875144e29244ea9559290635d41ad89eb037e0c646e84e09900238248054dd185f60c0c3df94a70b79301635b882107f230145a0884d006a294c9eb8a151d3e007ca20826704c6292c55889c3198a2934a838bc50632374274fc3f90d6e20844268a5327ae212c55889c910ea3a7c1ad9483944e29247c689d49d3f208435b8c05168200d44068da90ece37cc5f586db09ba16fc65894a7004e0bf423a87e1226612826f9c4d70ecd2d0635b8821109a0fe401a8acb1006) (q (ReplayFast.packedGroup 6 0x283c5068305140d33f667e87f2a2d30b5c070802b009e52540889168a973138c3b454b583da088a402c84d1009237e50c88df1455423e510908f146552b606c9494a4131a6c9045495a9f20d5aa43c7f70fea1d1c9bc53ab93b2424c503409f80be027a9c6c5db1465424e15e9092a6cb128424f84d90a414b4e0a889ca92ef28444f2897714352076a688e45296e207291dc97d0e7e2c1c58c82292062245a657c5c3247616f264bd3d7035e270c4e28cc5131648f47028a2e8873127c21c922a8417082c64b4cad995a4cc49eb81af138a262c65787011c0b27cc69dc73f1b5932be99893d71d4a06bc4e090b9138a262c4e188eb1af21cfca9d86af1c8e0af47838abc80ff044403f4cad945e4e344f34c858bf22b2c5c58e1297eb09940e546dd84d20eaa007c7cb0732003c52686dd0f86211c1ea88391132234441b8631286629443c9828b19ee26d466293f113d60c7c6f0841f083204340b546dd8dba292c5298a4d146e003c3e583992a1e30ac4268d0317ea0e1c90a8a010bee2b2c13194ff13d60c7c3d98de108420f4c87e46dd801e1f2c1cc86dd162227ac529947f14a250cc52687770e124eac67b46dd801e51fc51b94330dba2802605cb471d792cae7a287f6924f32bc62846dd9492294ca3f8a51149a1a343a08cf7136a26dc4d78cc513022d247348be527ba09e430f861d111e249c15e898f258a10bc36e489987aa211c402c805242921e615e8b2e892f0c847be400f8f960e642ca800f05b628dc5268a49144e226443c8c2b14961a149b293f927c650cc52893a709f226d44db896b0a2e14546bc898b1302112c5cf8dad232e359458384ad02ee125a587c8d1005521e63e5839911321f0c007887914a2292451394330d46293416785950e8233dc61f89b7137227549b6898112c205446b28653094a18542798b0f0dca148c7da87c10b861a64a4b4899944e29245268a3714a634ec6568a511132292c6058e04913328dc6568a512866294c526868d144e29243e58399001e0b3c16d83bb1656270c4e0894311ee33145c090b9190a1fdc8ce874d0e9e0d6c4418c5d1132520c4f581d725a61b744328ee7084a155c2a8857900c5520e0df9386995b29343468a53144e1f2c1cc800f059e0e3443c8a4b18561cfca8383bb270e2cac0cc8caca1370b24163909aa8bf27045ce540994d628b44f88a6f0e1253ea9f6c76f14661cbc4fb536f859221929b2c2cf071a20fc404880b1b522b2ca98825d1c9a34e29aec76f0e5d434e8698a76a66329ac53889f10e124fa27a1cf43147d4bf6a308a7ca5d718cca96521f803a487a92ec6cb0d9a1384362921f80361da28e8c2cf26de038472d936705ea013a8bad13f004203649b350d3946a29f44fc87411f671dbc38493f112e632ca7d5c31b17ed3c3e391831922752fde167913f22820bf40e0807100412b163908bf690f30b3ca73838d10f23c3c3ff85f70bf22b2c5628d39228214e40708e4d0fbe2e641188f1da92a1b42787c38d23ba2e2c3af876101b24a2c5cc8ff1046a0f9409f802708812ff6367807d0d95003e3e58399001e28dc5248a2714022ff43e18879286629441b982bd212627543fb89b5198a29349f8954513d52ff65298a371402289c52687cb07320cbc3b783bb057a1a3459589c31382272447588f71e3a25f485c88751e0e445c85581db03b2219446d8883045e3c3a327c5c507de0fd41ad864f17fa20326e3cff9046d338e19287e6997f0dcc3954bfb8e7a257c48785c50c9e20341ad917497370edc14f83f496af03641ac453f857a14fc90f48d18c660f7441c48a7857a311a43dc37307ee24344888b81131643cc32187a690f320fc3d0cef7078f1b0c96f42e986462fea007ca011496289c526887914a61ddc51b90d32a86003c4e18989149a294c3bb870114920ba41e386470e7e1e8a1e3ca4914a6003c4e182e90c3a18540f7898912be243c526877710f6053c2ee83710cb2144c45389d50f420f1a453c72700260c8c2c8925d16ad21ee5248a530c3a187c52687010eee369c8718dc685d329345ce8a52801f293452987770e0235e446888eb198a4d9445389eb034a0a9c7d581d1173607f422582e91102317443d885d001e0b0c66848a7949a294c6628bc5039a07bc39388a700260c8c65f822104462d5c12f8aca914f29244ea936d114d2e3e1dd93dc878f1c043d187a50c860a7c1e348a59f66338a43cca4b1402434c3e58399107e0a7439e8a27149228dc41f8a4d0e024f8caa1931b1bc227549b68151114e243c4af89890f4a1e8c152829f0a2a0f1c2e285dd101639ac1ad91d0878f054402f83c70ca62294606809f025221e2453c943114e23ac5c752e98ede1e8a94ac29f0f490a76403829d1011434e500954914a2292c51b8a4d0f861d4486989b526b9434e5138a490ea235e4671894321a627ac4ea92638b22479a3eec8eb0fb9487e15e83bb2a8d462e20589b4a2c72d245ce508d804a037c2de85c309aa388c9268357252a12da83cc58b0e421fb27fac3f90c5229345fa95149e8754445224e7f942a280473f8f431096539a7a1c3f90c2a3d0ca568f7793822e045138bf114a13d0e1fc862914a53b362c58bfa9cff29341fc86290c2a28dc73f85ed1096201c39e8a5327ae416c40f8a271496270c3808f6b058a35e46628b2f270a) (ReplayFast.packedGroup 6 0xcbc0ac83d307a20f1c01586270a3a19fca3481670fda1bfc9fc81e8878f0f44428858b20f24a24123c3d107a6489a0acc00f00fe21442c5872d100a05643b185a70c4e18ac01583c70f721834123807d0fb64b541c285eb09ca1a04a948662848f21442c5872d1d92091a306c51f0cce0e14a6d94ad0041169e03f800f10a2162c40281590ec618348639513070a0f1c3da87b92a020d4406f80d91bba00849e286410016169c01543c780fe003c2c588510e5a20140ac93f9065e1f943f486ff064207a600a89b114ea4da42238fde82b3003c03f88510b161cb43908ec90fca00543dc81590c4e18ac8a7851f0cce0e1420e8351050a00aa0acc58b10a21c843f287b90f6a1cb4a8983852a020d4406c899100424dd47bc407f801e01fc0ac81e9075a0f1c335834921a64cc49eb93dd0cd227144c583051c0919ae42585ed071a202a1e3c07f03d2003c1e38c9f243e19ac89f87690d8a0974726466b801e05640f483c721a61c841d6858b0a3e118424c84690cd5327e39082cf193e1ed43dd869b256a30fc76680e123a20e240e094951e3919ae9ee89c3198a293476289ea83d3056403f81e92a0e0d6c1c692fd26622fbc4d78b4921a62e3c33441e982b201fc007858b0e420f1c306866b0f6a327c656851f08c2128c00a81e921a532b6167913f259e1da264fc6cb0d9206e40e0846122e907a633587b70f6a1c840078fab0636007400f85eb08c244f415c94f50d9207a42dd873d0c2a52f414c822727ae20544e0897d149a2d5e34687348ce31c24659466b8e420b3c0078c3f1d9a19ac002853901c23fe48e8466b801e0f1c16792b50f824b8c0dc925c869329d453e8a3313ee2e3c66393f0851f29f45378a331c3a27da0acc07f059e003c2c5872716ee0c643da87ed1e1e212caa4407f865e003c0ac83ad00fe0a3c33583491b2219c48dd4349909617b4405880716ae0e3c96f834509ae072c2e087bb27de4b8a147c07f0692003a03fc159075a003c2c58721078e01fc6c88dbd10ee4f742e289c1195a2e041f28029051e1d043fa835b1c9a4ad4605800927de11d464f81b701b2008428f8461093136f653b8a35141e27e41b982a703ae23ca6c8ca7514fa28344fb93d5057a075c63a407f801e0f1c3908159075a162c3358a5114a621dc2e28cad07ca023c147867527160b5c0708e4d00fe013a656c62b0262329243bc87727b9327ea4a8e4d252119d6012802925c606cc9a8466b8b16004c191904307ca00a43354671a7f24f5c1d58817138227145c0898b0fea500c33483732a7519a61828a2e875729d45378a33141a22944fb41598756003c0ac83498cd255220acc159004a00a41d5832f001e0d2464f866b8b161c9c0099101064655048a7434982b200a41d5800f0b16212c2f6829d1016201c6f0861506b60e3c96f873d0c1a37cc15c851f09c20d2414c81e9001211d424c86ff0cd629dc5388a0f24ca27e2335ccad27c105661d5832f001e19ac33481590e4e327a0acc00f0cd619a41d5858b0c1a056401586270a3a431c2d3800b05aa19c41a9835127fe08cc9cf86788ce30d6c97f86790b8a294c9eb8a511b7a46da2d3c51d08da4df4a4c41598cd2162c013862b01be431c046814102b23fec3f286710cea16fc1038d8b0b4d19ae1d5832f001e2d5c3358c9fa5fa26c64d891ba8cd7003c2c5872700264404191866b0fd652f464f4b57a97a0a72334c58b109617b4405839125be147c6b843ab801e162c39083c70756364400a84cf0cd200a48a7866f0cca2b5c5ab46699b220eac00783c70e4207ac33495109b230eac00783c70e423644012808f271614e416b80e1009e01fca4a538ba56a009401495030016077c0d9938aaa07115c36494d70e7a4e7ca15861514a606bc52889c11702540aa8ac37512a5540e5138aad14015146a288a089b23003c1d583c70e4219a40158627218e4ad45a38d910366487c36e86cd1bae118463c80209b2336445a346dda43e1b725a3cb47155519a61e387210b1618ac06f90c7011a05040ac8ffb0fca19c433a82072a0611842d3d52909310eae00783c70e4219a42d3802916ae001c16b80e1292a3fe41ac83ab003a4e7c25b834896af4ad460582d5046a0d441ac8b5701b21b743654bdd85ae2f722d3c58b0e420f1c2d381eb2a210f1e2f683c6aa2300ac31390c7256a5454a8d950908ae11843639511001554263668ebd13225422a8dc6c90d96115c4c88ac906a15456a8a86cd0d92487c85f551588ae1184564800b16ae1b2ca88cc790ed12d5e4c88b57217d4bde0eb91078eee31d22d3c62b01be05748638ca5256a4e7c35c85a729ad19a6390800f0b16004c88083231096441c01291550cd2431c04893aea20f4bdc0f681b31bae441c112550f844e0a621a4c23506924b8c2e0550985aa0d42a83c2cf1a0a0d4406c80e123be34e29efd4fb27be16f2a80c7b7226a16f2a7fc02500520a44910835906a2087c06c90bea9f72b5c11a823129f350ac00554db855a536aa61c31f29850f1e42583c7101553d6a6b86c909ae0082362c1c10d8936f67b983bb1b7953966de8a2ea9af1b3413386c8994b037c6529502a9a30af45954ca58cf21344103429d909617b4652829d242a0e4496f84dd15de19f433b95030b1e05a2a04d3f9281153361ea8838a11b009c84654cb9412))) (q (q (ReplayFast.packedGroup 6 0x1fc14780290cea1eec34e869f0016038456b85c309aa072c08ad24d0c2608dc08a8e4c83970a3c33a87bb00fe1a7c34e800b01c2170c56b84d50052009c0e592df1c9a380c6f183e48dcb3b4c4f54675851e01fc33a8dbd14623bec38d807f0a4600a401387c507c607842388c1d0a0636c42238f7126da1b9277dc67505aa408403f4dbd8cea0b5403f87c50f8228c42f785af05aa17dc56592df1a3708cc1ab467583960a3c03f87c50ce9331e23984449463072c9c9828e8ceb4b8c6de87c11462002a147c28f0f76331c33a80e10cd7549468d428f80fe1c6c0e58efb05aa19ac1d6807f0f8a2c5c1e980df10ae1f944798dbb0dea11e40f08185031a30a41ab93f9051e0d6c3fa89af13762d2443a8d47146a3b2c4fc4efb839645b403f871b0cd6072c03f87c5162e36ec97180df00fe190484685c308762b2258bc663177e2c2c37a466b80fe2c5c03f871b039601fc47987c50dea2efc1e980df0cd523ce14b87948cd701fc0e5866b05aa0eb40e681e1031a0d5c1ad838d25be17dc1fc85bf094a3b3451a8a0f11e627e2766ca4b26421a1c3b88c9e9cff1dc439f8687193f1ccc98088168cd71f146de94130f8a36f433587c1069a170c005843b193e0a5c1498f349b7b14e4a52466b8f8a002c29b87c1069a170c21d8dba82e302340b8814088cf0b5481041cb80fe119c40290c7198e1f140e5866b1b7a39fc766871b07c53b360048c2d1bae07841c284db1d8b11c46d84e7f998e01fc971800b24622aa62398aa89b7b00a492687c50e2a0f8ca5c86cb0d92061426f82372215331e97a807e8cd7072c03f866b0e360b5403f87c5168e1e5414883590b5e4082335c07f08ce2014863800b0e361f142378dba8c830b3c5814483909a2e220e5c46700fe1f1456b85ef0cea072c70f800b09061d8c32085bb0a461c6c23883e30cd624f48fa8dd7088e370c1ad93f918ee292ca438687136a224c6bc82bd1c8e1c3c4f14c7794de27dca6e8a0c8cd70f8c6eb838509ca140c27f86f28c8300a43e285090cce12c4282871d070a455c79a44839c3e2b5c03f87c50e2a0f8c8fa8dd70d9a11841c241cb88ce17bc56b807f0f8a19043df8537001619ac3b1871b1b762d1c377879505163bec14893df06a216e41c083850706120c0e5831f044519ae03f86410a6e1f1456b800b08ce17bc3df85230e2a19a45a384970f2a0a441a8835b146e29445f789b512862924a1989d518a22802320c46715ae01fc2dd85bd01be00ac3208ac92042002a320d4fb0bde1f14a15843b070636ec66383510e2a4d643b186408bdf213490a446780fe119c3de869d0d3e002c07090c715ae3fe456544678cd600a401385ef00fe1f1438d8471183a140c2338c77218e36f4004893d185a36c26ded2e324622aaa63bc46700fe19ac3e28029004e1c6c60e876d07c6073456586b90f820aec5298c77144d119e335807f0f8a00a4013871b183a140c3b683e3039a199c23885ef15ae387c2dd800b0a4624f46d8844708ce13846de91dd10ae1f942ba86e49b7b4c8473f8dbd146939fe52586871cfe0af44fe8fdd13c539fe5f989171cde23d481c48f3854e23ca70fc029004e14dc9be85ba9c0b0af45034dbd941e27e498d8a708cd701fc33590c725ea36f26eec69f001536f633590c700fe1f146de871b1b7611bc564800b0f822d1c2d790950f2936f633590c710ae01fc3e2871b0fce36ec2378ac900161f045a387951df64f7ca7d80d906a20bcc85f4dbb8df21bcc14a8794998f1f1438e81e30df119ae03f866b162f1a7434f8b170ceb01fc34f869d136119ae33a807f0f8a19ac56586b90f822b2438d8cad88de4a8a64fc795283131b63b88a688cd719d42f7807f0f8a2b5c38d866b0f7e14dc0058b470f2a53ec77d8351071e452c0e54b478dea07940c694ed005519d603f86750d3a1a7c4d88b178bee346c00549b195ae002a33ac07f0e3a1f144d88acb0d721f04564846f0cea1be40f18260936301fc38e87c515ae19ac3df85370016078437a8795004a53ec14593f506a205641ad8a27262e28dc5248a53140227541dd8f1a8d8b1fac24382228cd71f042dd85bd0cd62b2233acacb087616c437984350f2919ae21d80df0cc71be491086f28bdf01fc38a86970f8a17bc42b90c70fce198c1f1847106ca2d1c49e818524ba0c92331c07f0e2a1f142f788570fce431c34b83650cc60c941678b030a6e19a638a869726c24972331c5ef00fe431c38a86970cc64934a5c8dba8cc7431c03f87150d2e1f141fc80df005619d40f192090b761be421d800a8bdf01fc38a86970f8a17bc013802907c6199c23892e50a0619a43318db115ae11845a392df1bad19a634b8c8503c24d7a333c5090a0a1bca331c5f725be455a306d50918da1b222f7c07f0e2a1a5c3e283431596535c35c845715921f021a1c3f901b22e2c1a186c887f316fc22084d32aad01fe03f800f0c520fe458d83dd0f86211441a8b0b20360a742c587e50fd21c849c8851d0cee19fc3b185ef00fa05a405c849a8b4f0c6c58b43c78b8603841a692b50f8107a61ed802a82b31c9c191922281e7141424c407f801e1f2c03f80f31cfe2804428831520f23fd203fc00f00fe21442c5872d02b20b3c6e18381062a4d6c85b907908420bf48ef8167294e0d5a0acc00f00fe214470f858b0e5a) (ReplayFast.packedGroup 6 0x14c457287c10082345e2c286c087572b343e1876d052e0a4441c8d170b120eac803d007202d0eae2c486c100e601a43f480b300a2301c3f2902b0a6241c43e082bb06ca4fe43b183ab00fa15a42e285f10b56148424d84691cae002416c835506b650243fe89b511d63314171923d141141c68b992b50ec601f4a22849b003e1482360c7e50a623e0c2b786c12859345e3e185311a2e347c83887c10b0a2c6c3f287e90ec601f498782eb0add42361b982e0a0f3444c1aa50719a2e347c3e18b7522e614c400a92b50ec616149b2807d093619d42b44d1f8a6217cc0be880b200e444c2b84d178f862b3468f8e291a2e2dd62c28b74a03714c49b189049a2f0c9468b46c18a621f94360856e959b211c566901b204b18c45e1501b908e2b346938a310055349e1eb8e64960700d45984acd96062b344238d1f8f862b965728b1b8e422cc2581ca31108e1f0c2988b030c62406c8124b03959a349c58d8a31199e211c3e1802b07ae2c0c41b8015051645cc2c29365237e347a693c84711323bfa58dc5e90b0218a458d907121a12b3651888470f8614c43e08acd000a0b54693802b0c62409641a850924a1349e3e1884714622b3429887c105aa3c041688005199e0f5c58d88370516349c7efd0ff00f12b363e185310f82211c566804b1fbe18c480a88350be254ca7efc5310f86211c5188acd0f82012c16b8f010082001c667802b195e0f5c31488370516349e5988d1f8a62347c360942c9a3f15c42b790fd1a4d2c0e18f88470f860f5ca6182af1072107c0868e62959b14c40058ccf08aa1614575930e9463211c31983d91d3922ee1698b02911b212c3f246c5909622322d7c6670876198a0f4c73d0d924fe208ac07f0f8a072c08a80270c660f7406f88d120362c6c41f90c703d20b541a98a310716408c0b841e981be0f743198025004e4bac6e38537059e16f4518924d1a3d045608a81cb00fe1f1442383d520363994566411580fe1c6c0e581150c6207a403f87c5168e3f7c00382d701c200aca4a878d07b639941ad8bdd107e0a14146865b0b5e1bdc34b86c51176408e18d8d4c9177292c5288c7f137621d451388bb14911b1618c86c4968f1a7c16a802b27221e345a34ff583c63af27efc1cb022a18c403f87c50056189e3c6800b08de38da08ac1e9039601fc7ee81150e36189a08ac07f03963f74002853901c22b5c01585c30f1612c46c181149fbb0f6c83a462780fe189c34f81cb0f8a00ac3c58c1c9c474fec1f74627839601fc3e292f30c4d19d626d85208c4f002c14e8b1720ea00aa14ec78b08e61bca0f4c1cb00fe21143148b1b178607a2147cbc32721072e03f81cb053a1a7434f828f01be04fc73745af8cea388c887428f80fe1c6c31385af00fe0a7434f869d0f7a072c3e2863b1876002c285850f01c24a7437b8dc703ce0c7c5c490cd07fa4934147462780fe1c6c14e81cb0c4e16bc428807f0d3e1a743dd87c51d921f9c3f28b7b011e45a400545af80fe1c6c2d7465f95de45622d7c1cb0b5e197c285863a8cbf01fc14e869f0d3a1ef40e5865f0052002c07083e51b8d197e32f8bbf11e61bda32fc65f00561bdc005828d17b9197e1ff829117ba002a2d7c07f0f8a072c14e865f0b5e189c34f869d0f7a162c3f287eb1096002c01580e122b2525478184b7094644cc33a4e6f804a39ba680cd0110293eae2db84b3068d3c761dd8a3290ff142c28786f2853b072c03f87c5053a21fc16a90210b6a3c74012813f0f2a1c6c5a34f1d8f8a00ac11a83590e362c5a43fc07f0e3621fc14e81cb00fe1f146dd8c3b00fe0a740e5802b01be04fc2378e6f9592371e6e3835890ff01fc3e2829d039618ac58b86630056196c5ee911c8cc30a2c14386f48cbf198433287e48cb70a3414886f48b5f196c32f87e4853b01fc3e281cb0a1e4862147c2371c99072e0e5807f051e1a5c34f869d0f760a744288b890b5e01fc0058ad7185a3c6a14ec07f051e1a7c34e87bb053a16be335800a853b072c14e807f051e1a7c34e80270052002c1f290c6851f01fc0e5828f0e3616ba334c6b9273d16be428887f00fd0a3e03f871b1e3a39bc16a8009000a01fc0e5828f0052009c14e87c507c607840c2818d07ca0d646eb85af1f5619a436e86ca9f571f142c584710a3a1fac91586791e6b02e400a4f1d80fe119c7374f1b8a3a3b12737ce6f1df71c6c03f4e6f839601fc14792e300521f141f186670b86038400584730de6140c0f387c50b16128410487ea9c4328b47378e46851f072c03f828f1ac32144875487f8f8a4092147c07f0e36388416a807f0f8a0a3c43f8e41004a037c3ca8357031a1bd243fc2d5030a061c37a88f306a10a3e03f87c5039638846dd858b0fd6001414e8efb051e44fc1c582f3226617ac28f8e4125a2362c251428fa7f20d6c3e282d51e362fd472080250f2a2d1c37a83ad039a21fc14787f524d235844da4f1b85aa078494987950516397c479821329fd3bee0e5858b0012001414e807f0cd21b7436586c9036e42fc23b939f021a19e2710c07f0e3601fc3e292e31b7619ac88e4dbd8ee229c2147c28f141e36f4503428f851e36f451a902313f136f640b89c1170231fa147ca2d14e20a3c4f8487f93ee28345378a3310fe0af4a2e466b81c219ac56b4a319c46110433ac01d1c410a3e85288168397)) (q (ReplayFast.packedGroup 6 0x313ca0147fb8d3a2aa4015438387b63d1400542ad87060ab420b47d7a57617c42f985ab04620d1c42d43c78d2e11749048ac70f810a763e3869d05390e8e3e383a2875714c434b92090d92535c3e0912b28562b1a1d1c6670d3e386a1a2c15b1ac50d0602d87c71b121e2c7ee885b161d064e0f1932880b726c402d8acd0f862a446c08a9100b614c42c2931d0f861c6c3f2883f27f226c44228999159a0d1422384551d8e32bc7f5856d018e171495d819301ba012c01587d70f821e3483a8683075a2efc37b847d017a0d0464c83a3146628b43ee89e68747294441789af11f6471c50d87dd13c90d063b193f907462944a4e8cf70ff606644dd88eb078e21d458f8a1083271614298871b13324c749fc83451d8e15b495d85c508aa32bc7f58d8b0ec64004928869f2042064c0c4818f025a0b4437c83a308fa09ac05e829b144e29245288cf7137621d41a083ab06e60fdc0a894a1139d2a4602d85310b0a4c743e1871b0fca20fc9fc89b1108a266456686310c66209c1a284551522002c34f9021031e1bd2548c5850a621c6c4cc931d27f20d14763856d0b561f5c2c2856d0b8a111c98e93f90e3626647b486830f7a013c0408e5b2046479c7108a3314420ebc5484e2199ee26d46bc88f71c42496c18583af180650743594f6980561f0433186f51c52011c23e81e320ce0c921a2c5850a6215a42b785c50be2014429084a3226602cc1a28a5093631f0c2c2805b0e361f9442289990a62119c7b48fdd200a009c3c58471257e307471b81e70f7a26c400591e704120384047849f0ace013a802c5310cd64006a0385310ad217c4005852108de12627b4c53100b6119c3e185850e361f943188633105600ac31382d701c24e3c7b44feb87d612dc657801d24913f5e02082d89f8f078c37b4fb3829e0fc27a2c2d7271d3ca6167942f071209641ab4f01907a04dc65785c31b6b10ec71b4db3804a1f0c41e8137195e170c004869d087650626c0c78b254d35b634e87c099cf14c400382d701c254b40478ad70aca013a617c0df02e12a4651989f714de28845068997854e06941ae82bf25b1071e800936480b7071c41f805b14a10d361b994d081e70dcc87982bd1e89016e02d81c7108a14c41a685850e42118c94c8c2f0c624ad407085c3246603ca174c58905d10d365668a2700b6071c41f8845159a1f0c2c2853127f2265c54891e719ce0d34504945113e63fac4da434d9d4a0d32673d40328110d363b7872f13c6339c1b982bd0699265e29894b10b0a265c52693f9261e111c5258ce7a48625b44db93ad1401265e9fc85850a620b3c64c87c1132e276c5318a6b13e60544153870f131a24344c3917d1736319c7f387ab06ea39aa4cbc9971f6627c24cbcea5132d2c0e6bc8b9e932f4d744f5498d97662e048a88fc68faf05b4085810f0ad90d3667389be80b70d3402d80350f8616243f58323038e2b3441f8a9124a64984049853d132e47843eb8a2f145a40144f347dd8e1e25aa1a6c1c7107e294456687c30a6216144cb87dd069a28b464c8a2f14221a143a8870113fa3dbc4c691fe869b0d344cbc58500b600d40e38845159a1f0c2988f5908c630bc94c85f10ade009c90992b520ee54cc41e434d838e21143e18acd0a621d041a68a148fbb071c41f8845159a2c0a02dc1c7107e211456687c30c62016c2c48a911ada265c50889fd23ce279c58287dd145935b65488589141a479c9304ae58a622b924cbca910b12024c29e91e724a61f5c3eec721185d1f5e92d91e1075e265c3eb86850ea22abc1998d6d136a00dc6bc88930fba10a46c047dd86c647dc4df8333136a03bc3ee4a918b1214c48a980750636547c2c4831b152201f43f54ae5a96615b24c6c9b500a235e48e2856e869b1614524836315ca276c4ec898d0d0a272c64c834c9a2f1d44525405b8c62071c422805b1e021c8c617c5310b0a3d6423192990be245cc290849880b71f0c56681c7108a20fc3188d1724b618cc29893f9160607bc2c28c2f145e28444e88a2b146628b44fe802b28ae1dbc38089bf04da36cc6da949100b6145c4314c2fa7f229245288ea5149a28541a6d185136a26ec1a68d7910ea01442b784471b0230ba68bcd1719323c0600a85310b0a1c847ac914f0be2148268bcb03193316145bb4b03a7f22c0c64c8a2696074fe47528b0314e932667528a4d21be1f5c3b7872f13ca272c572cf2923090f1e92d89b5137623ac43a908d06810eae8508340868b0d1450891ff13f90d161a2834da4b626d44dd88eb10ea459c1a043459ede43cc4fd41c7959a1f0c29883ab004e00a43188e9d106a2c2c28185090b76170c95d8ae5078e0d341a2834f0f82071c3508c990b1240aa64ccf3b1a2d1a8618c948e838f26143b182b704d6062c0e386a123c600542c28e3c96074fb45374ae5875618c43e18b0287571f0c1d58793255e20d2360c3df106604dc2e1927f195d0eae36083aa8ff7243c4da834121e61fea03cc5310ae252cc03c84431fad1b0629885e924f618a46c585ba87572b343e18531075620dc1ed8f0115ca16248158c070d82496c92980511d8e49842b485c51656515c1e14ae5959a1f0c2988ae50f8216143f287e90d821c9c175832495cb0f6c5728f01159a1f0c95a87630b0a1f943f486c10e4e326419282f505ee527495d4ae58f86) (ReplayFast.packedGroup 6 0xa1c0f186f50d063eac1b54e938c723a4c5a646398aea18e471d4e938f8e00b49fc853d24b60a1c38f81e30dea1a0c1b58d871fd530de3198631005600e42f993f90ec618c42f885210b8a016c61b844708aa158c03e800b186a32567528a83169a453c629ce3b1496004c4b59034986b1f1c97a8c34986f17149fc8c371c762d346298286969b2a0c5a64c538f8e454261bc5870c712d369fc844295f72e04a2547d7a5ea347231cca4b0a5e004c24d84a308d21bfc38f8a4d0f9e26944bc8cf28a5f4fe4687908088871f346298a50850f1f444cf8b810fe6420203cc5ab0be2016c1ed87d7226a20da01cc6330c6200ac02d853100f2543401c8df1088e38ec57d41c9a882402c9584039839200e402d93f90a6201e4a868e3b0c660a1c22a8ec7268a002c2b6910305a211e41808fdf12aa06645418b4314950a1e01c93f90ec6016c29880792a1a38ec0e486330ad224145a594b302d61294919828715061f344cf897d0a5e0f5c5668fbd06220abc2218823083d110e1eb853108860abc0058c9505a206560ca87c08a5f359484a444380b614c422184b30f82008417782f105d60aaca4e841722610a1e29887c725ea1f045a682d105de0bc4143828d0016189c13584b31d2500e603c81c90c6605f49d08823007211549a2848f08f2002c61b9088807314c402d807902fa208c29781c91dfe4e842ca8905007252ca297c6ff1506189c97a86388073543425280511c7618543ea899f133a269c4be8ab7115225845258a150d0e00e4297941e959b10ec72b452f8d0e2ecc97a87c105de203439e86ad0a7a1f045a682bb05a2002c0e6891708462b3486c844f0a5e246286cc4cb098e194201cc2cd122e00e452489d521b2289a8a8c71f03c6189c34f86f495cf4fe4525870d15322b9c723503f8d0e29ba1b5c7cd134e25844cf8b8127760dac26584c719ee19445334de7a2a229d2394c4990936004c3944ac7844e1ce203cc1c900b601e49128e3b158e111c6f34fdf8d0647cc7524fab9fd6393c81f93c89bcf016c57dcafb0fa12b1e02d92251c7600b400386310a62241402894b3008212dc25e84d71186379c7528ac69bcf1f1c3e08683158f4fe429e925b06d63fac7278b6324b62e046f38ac69c9f1c345034de797022fbc1b48de727910dae9fc87cd2776267c5c089170852113c48c891d1c9e33dc5f78ac70bc2220c1b5837913f5393e9bf8a6f26222832461ceff106336644064079839218cc02d853100f2111c22a8ec7268a002c8ed856d1c9e440c71d84791b5225544068ea515064eea03cc631118614840e4805b0a6215a448284890aea161ca5981111b5201e425284b70876203400493f91f563a9454187cd133e3ef416c87c1104620c48b382af1fbd459e2b485752a724252898c85b106d3ef639491309f571f1c6aa48c3803a117c24441c98c6618c401586330c620f6c0e482cf118644fc8688351046245d2461c05b0a62543416788c307b6165422f8df11c1e13d671d8a830f9a267c75284f49c1f4bd48f941c991860f6c02d81c91506383c7d5882322ce0e147de80e115a1459e298801d003e117ca228569120a03842ba805115a21f341ad899f22132e0447491a120cd3eae70781c90a623eaca588fbd8c6218cc1c290d10016115402d8a831d4a230c9fc83db0a6215a4244857501b21f342e08347133e1294113897d0e71379e4748fbd05ca093c6f34fab83923eaa833cbef1419406e03491d89f57117c00f801d0a6252c4a22440d881a104c8aa4e0f80b6072454188c327f20f6c42d88370f721f3c4cf8bb31c1e406c7fd4e0f95063a9407080d90912111ca0b44898a6215a488489048393230c1ed86330c62016c3e38e0f10b63eac0e484b7070a45a20e4c85b0a62007c22f81c91c82002c16b80e117ba5254146828506b61034209930914024fe42448683206a15a42ba8e0689130a349fc865b0dfa2d3437f84890ad645540288e3b164a1ebc8334fab8a621154237869d0dfa11141468faa9187230c29891dd101a0d6c96f845f0ad241f42ba80510fa2267c47491a11401230e1ed805b0a6214f439e87631b52459c16d950d059e452c5cc817d1c7608c411a80e11046008400587c1097a108c341869d1506292c52687d5134a25e44c5899f1766391c5a1844f1242230c8bec76f15821e941249284a2cf0f6c319863122ce125425b92df22d34564868800a892b14c422f84d7092a17028b3c00708aa511424a8434a2a3282450e93eb14d5443e29885bd1e76241284ad0951439442e3f98a74a20333b400548fb91f61fda87fc69b036e1b2a879cb8b0042203413286ca930b210c4c24c8f991e2b9c95e501ba036437e06c8111292a2b3a868c2d5005608d485fd39106a1429618b913aa12b28bc4818a74a11b28241b48a749e4336a4790508999ca440c91f8e4ea0e309a46f94eff90863bfa804d0091015419e703903594de283481a89f6a057037465750058d2e199c6c586c9243e53d2800c7c7004e3c027f5c70d14dd3ec64fb8cb314653da63e38027026e32bc2e180090d3a10ec8444f5b8fe64dfa7a2c7c70f1a41d441a83d710b538869fc8b8112fa358c580917e9ac7451c5374b1f90822612587c8e9170220bc7ad8a6e959b36545154ac7a9122862554c4d710192a4639f8fb10f9926c60378f2891f7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6dc1d582ad0e7a1ed43dc8bd30d9e1c944c88265217d12262c3800519cd06de0148463256a2aaca6b81b704660b544a243ab8b0e15d401c807908c6064402d85f304ae049c95d85f50b8a14c433582ad0f6a535c37f8d28855b362480e8793245e4ad40b5883929ae216c392832b0559095e09385f32576118c53a868d0ede095c5ca89f684af06f439294d70da21a6c34c8ccb04ba3934005412788c61f1c38b83aa80f3049c03c41918a6216f456b80d9091105f61ee80df1ff1049e02d803902fa17cc0c881271506111c1c1412780b614c43e38fdd1b1253043c581268323016c0c88257150605f42f993f90b8a00e4298853d0682125498790c707aa1f3c4cf8b8111f512562ba8d2886834fe45338a6f13be29d43b7857d0fa237d488c89a50a2a145c4bc8cf3084a113c13e891884af05f42f993f90b8a016c71d8d870072016c0be85f30f8e36243c5876d1fba4fe42f885311fd600ac3e683dd01be267c1a085c312fa0d1c25282270e6d06460be80390a62161c2b7819100b605f42f9858704ae2a0c2e28d491495095e5418a750ede4fe412b85131be9095e53a90631d4a4fe481a953514e906462c385f30be24aec02d85310f8e36243c5852103220f7406f88d10b8632bc42d843b1c7a0d1c1c2815b0166095c20b43298e662bfc5f741919fba00aa0bec03900b614c42dd8ad70b7a036424494c12862362c28289551506111c9c1414d8e8226dc4c08d648073016c527817d257608fc2f985c50c6618c430a805b007238ec015826d0fa2267c4d38b8112c233dc533814d13bd00e60be85f30b8a00e423185310b0e15bc03492b525321bfca3a87ce82fb00e42318531120a2a1c0be8b4b1be2064419494b3094a0a1c24a92b529e9125637f87cd133e25f452887411aca2932194c531007205f41678231150e06442318df116962414319863100560f6c95a83290b6e0d4c1ac82f915ee1b3a194c2cf0fa2267c5c08a5107b62fbc1ad90d106a2002c1138eb508d21e1452642318d2e47ca0c8c4631be24ad46c2417d8072118c48280510a622a142c38a871e7617042528191050e05f41188329151a267c4be931f1ac90ca68468a1c82fb00e42988463120a2a142c38f3b0b822b3c0c88287159a016c0288a8707b60ca40be82d7292a0d6c118d10916c505f6231817d050a08d411889050a622a142c384892226002c08584171b921c94195432980b6216c23189050a622a142c38f3b07b605f4148883715a204447fd42878f8e1c5c80241918a6200e42318905150a161c79d85c10c623c444118191050e12dc003855c850f1d7c46141918c6618c401580391e2220ac231817d044e14c44828a850b0e3cec2e08633104e208c9048191094a2a1c14382d70f821a0c3e8899f12fa4f8c39d42878a6200e45438a850b0e118c4828f3b0b8212943198f11104e208c9048191105605f41138285051a518c028805b0912444c95a90df101a0aec39e8329092a1bfc60582870fa112563ea899f12fa4f8c39b4287933e23a4392821d03320b94500417d97ba05f20c8c7170d2e47b47fa92e4831751046d487671ace07220a6c6510ca605340a3c1471cd500e601c807980b6293a01cc6330c6200ac02d8039104e01e441686330c6214c43c68a8303220a1c223845508be3c0c0c585c1070717144378c1a8317339400582d10f82062c576913f21a10a1e0c8805b00721e34541882700f24fe49c487cd133e2e0414385c528950a1e0c8805b271200e441380790f1a2a0c3e6899f0c662d2c9ec816b051620cc3b685310b2a241414394b3094a48cc5668e211f7a0c4420f4287859e13d20c8c05b00721e345418ea50522209c03c93f90ec618c4419876d0a7a165414385c50be21484265844708aa158c03e81c70322314c24a41918b564aec0c88382899717145418ea500f24fe429e8595099618e424a44cb8b5216ac95d85c50a622f749c7819106aa1ef4005835b0f9e11144cf89a508d22e044bc87fd0dae29d2143c03905221e34413807910661db402d85310a7a16541438bdd092a38ec80d844715cd0a1e02d80390f1a2a0c752882700f21db431986310a7a1654143844708aa117c781800b099612542ba8ae4899743441ad838518364fe45d98b810d5a4e8c6e09066850f00e43c6882700f21db402d85310a7a165414384950aea38ec2b594b324662b34394449595063a945a687cd2776267c4d284cb170225e46f386d7084a113c48c892d092a13c4721449592fa4fe4399428780720a44419817d8a6215a448285871e7641e203cc5f302fa201c405849504d21d9a01cc6330c6200ac14380390be616ac2f885c50a6201e443182d300de013c72d93d91fa2111c18b8e8710df4fe44374863807217cc02d93f90ec61714431844708aa01f40058c3515061f3c4cf886f97662e043f993a290c700e42f9826d050e016c9fc92bb047e16a42e286150a624e249ec8bed15061f344cf89a5134e2ecc5c0898b12f225843f9910b26fe299c4ef93a30ede2b0432990d910de1e940a681f110c52fb63e38b15a5ea1f5c1b5cb150f810a1e01c85f327f21d8c31885f10a424aec2e286330c2a016c29e8c37000a001c01583831d26111c2b1807d192a111c1438e3b1496280429782ab03c6004c10f819927923dd45f642878f8e00b422393f924b6) (q (ReplayFast.packedGroup 6 0xe629880390bd218a42bf8b6d1f3e2c7c2dd876300b6362c03e80270a3a141433b8679094221240818169015a3b9202dccdb0073016c527805b055a118c01c807903be0bbc541845f0316111c1c18a831d4a4fe429885bb2a1a129471d87cd133e2ecc4be949285df016c231845f03163d143e3876300fa3b1c22a853105de17d42b1836b246616c4a608d8b09ea0d0441e8d81257e5094250945b0406079a1b5c7c70a62170c1d180dd25ea0daa1d1c5310b861f1c928802b1ace00146c092bf2802079a177c7c70b765324a608d8b28860f7c41a83a300ca100c16cc2d305f9062e76385310be616f42dd8eab03150ab60ef8079007215941568b4b0a620b6401a82ef0f6a53d4a6b92bb0b750bbe01a85311f6a0bbc95d81c129ae1b4434c8ccb22010bbe29885bd036e3b0a16cc7c7050e1a5c7da8d1d1c52002a156c56503be016c9fc82ad15060b642e2938908850b6602d8a830aca4fe403c81df27b200e429885bb0b7a37c47619523120a12949198027036e407441d93890f72216c3e6899f170225f41778bef06b60b649278fbc85b30c4416c82fb0362519a177cd6514e90b664b786fa855b016c2b281df007214c43e38f4527120b642e282ef0eda1e2c01583fd094a0ab45b143fd8b86037458a42ef80b63d143e38531106a20f442d83d908060ff43fd8e33001611644d142d98f8e15949fc807903be4f6401c805b0a6216ec2de8df12a4624142b492331b7e4bd441c883d0f82216c3b682d105d60bbca33800b082e1bec237829b05624a8c16c86ff134a262c3d2456583be01e401c805b0a6217cc2de8cef0b764e242528565036e1ed46c28a832845159629885f30b76129483e805b2712548c6f887c725ea20f46c287c10eda0bbc406873d0fa2267c4be8a4b0d0e1cca0efc05b03be293a2aecbef0a5f28041b48a1483bf077c23184cb888e08f688c8a4a83bf016c527803903be049c95d8079040a00d4a6b869b0a621a6400587bd0be608f42e18341195e48cc24c80270b0e15941a5423d8b8a00fc2b7857528ea1f4210bc1bd0439081638b869729ad077e02d8a4f00b6077c2f985c500f200e42988217150600d410292330b620d0411e84988683141421d8cae840b085c0ef85f30b8a00e402d85310b86081401f8a83047a15ba102c53100f200e41f585c300b6085c54181df0be61714928943f203a04b441d820510b608f40c8930e847b14f42ba85870f9a31541a04217807214c410b85c32466016c0ef85f31e8a1f1c03c87630be24aec2e284f5047a132c0039533096e20d441e850510b6081420383fd261a1c7c70c826a89eb002425b90cb0a0a2552265c5310f8e01e4005869d1aa90b662ba85870f9a005465142ada7f22e044be87f31ac5085e02d81df0be600e47a287c700f24fe43b192bb0b8a14c410b800501ba00ac01f823d0f162f0c2b7883d10b615d420383fd0fa209ac4cf819917023d6a10bc1df00721f1c03c85f30ec64aec2e2805b0a624bd4a1f87c110720b6442d8189031e081438f82b1297e1be46408487261d08162978a4a83bf00e409341b7a03a04dc41e4191863a3052093c5312902443a03cc03900f206449cb812703be0b3c95d838902fa12540db802a83bf00e40c8807908c6049c9cb82cf0a6216ec2de890501be077c00f8389092a06dc8fc41df8df6135ca7c81b92259064602d8a4f00f200e40c8845508be077c3b182052576159c794942f01c2511a102c45f227e1154167805b0a6216eca18950b075612dc2848233036a36241a8826b22821ed41ea8205056d077e03c819108be1154223803900b614c42f991dd0b765434a18873d096e142428289551c762a0c3ea899f1766293495e8a4a832301e416793d903221d8c0ef92bb0be205f410b82ad01c226c210bc2cf0712125411981b500560d441359141285e0f5415b82170aca086490d42ad80f20b3c0ef92bb071212540be85f100b606449fc8039055a2a0c9ec802b1556002c9c487b5087e1f346c4899f0a063ef40dd942f0aca29444c68a4a892b0f6ca7441df83221d8c02d803900f20ab49ec82cf0a6216ec2de8df12466037c0ef801f07120eac9be800b219612dc11981b51b1214148a0826b0f6a3ef4102c205299d0eaea7d90ac83bf14c42de80df0b7648cc4828df127b20b3c02d86fb096254a47de94f9272200ac86881df036253ec1c0819710b61ed441c419180b600e403c82ad150614c41678fdf05b60cbc2f985bd130a0e348ee85bb01be1cf46f9825d04ce4e2425287d5047e0d44674899f134a0f6c0f7897d26fa29345258191168605cc0d488bd11ae1dbc5f0822f0e6d0ab6167805b0a621f1c7ee91f30d3e1a740c88d8925d6095e3c5802a832317cc6f8800a80f300e402d853100f2118c0c885c5257617cc093825714f229cc3a08cf70d1a1dbc4da89b7198a26049f8873313ea129439285c329ae038495a4257807201e4093846303224aec29882ad0ade095c0db80e100d2170c91985050932126c392801484af01e423180390322095c3a083aa8913251c3e743ab80720ab403c84630322095c95d85c507561ee4955817d0dfe1f3c9c8899f17021ff41ad8af906a10eae29880390cd601e4231819104ae4aec2e2920900161a64a6b86ff0b590ab601c8079024e118c0c885f3257617d402d85870912) (ReplayFast.packedGroup 6 0x29322dad0770b7908861108a628b630f6c421838710721ee428245ab95c24fc22bec2cf071a14122b2c7a107b600a441e87b50f6e1ee4335850510060e44400838f29f6542c36d86cf0016061472981b30571153e91993248a0b0eac24a8aca897f1c946428342890f0d7c4404459800e1a7437e853708764942016c6310c6600b401544238e2a1a5c33140ab86be39aa016c039005a02ac03f88471a4d02ae5278039146e29240558a4d150200b41f4826d0b2a4f8c66a8707133e26945d98b8112fa262c4bc85471582518c52580fd0e7e45dc548844b0f4a2d5c0f882430a2a12fc2a24221a0d229d2055c039150200b43e3878d1ba2293c2a3943314a226d45d48d0d0f9a292c38991ed03c627aa023c35d1f7d00b60558047005a08841d1ca4b0e1e27aa110c0390c2a02ac08a8047005a01fc282902326da088437f87c3195620fc5138a4b13aa4e9c1d790c31895088637f87c31432284450d89cf0e1e05444f28c31107e32aa016c0ab005a011e01c807f0f1a1f0c31986310e2a1a5c75f83a3162e1bd473281e303ca20fc75e92e308fa11e43e0862708c247a4023804b00820c949b180bd021e184a016c0390156045403f8505084602ac01c807f0c6218cc08a856b0a0a1f0c30a871b2046088450a8a49144e292c4f589d5075e00b46ba8e65121a20fc9d4402d8e7e1a1c1d68b171aea4bd44878913005a35e44b08458844302ac01c807f0e361e343e1811516ee0c64655915103c6153c2438221107e14e4169819927f23f7c52586af12da26dc50a8a27230a2942282ca150a0a289c1d78a011496265c4f54505944e1f0c931889a8847408c9b643a3807201fc3c687c3084502ae52783a3015600e454086150a0a293451b8a4927c6289c66a8707133e26944d38b8112f225845608cf3222a07342a394e71056209c2aaca4d19aa269c4b089a512f2262c4cf897d16b61c1c34686a30dbe372c0df824d0e4a38242aa844721b210943668ea3005a4ad22aac5510b8a203439e85648a8f50cca39424d8a52149c12a8865124a11ac28a8651049a17644414505874600e4540861515061f344cf89a5134e2ecc4c5897912c2293451b8a4927c6289c52580fd222a33cc5488da70e7e112c28a87a508d60a9479143a38746293a211c6330c62108a22cc7490d5e1ab488a8504874702ac3c687c70c6618c41d1870d0846292a1d1c0ab07461e343e38039150218cc31886150f9a269c4b0856b14922854513911508461f344d48875133a2adc4cf8bb305b6292c74180fd0e7e45dc3a4844b17660b141d790b9122e0c2485490ef239240c2211c69723da1c5c0f2866325c611bc99943a38f1a1f1c1ed82cf106e0e8c42d8b9901c2383a055ca4f0072116454080ab146e29345248a151402289c1fec68d104102ae22c80ab07db1c1c52640ab940200e430a8a810f9a269c4b088a9134a25e44c5899f12fa23a45c08b5b17520f6c1d184590a8e1a8c136856b149a29249f18a270d1a2b046799115275a073452883fd0f42209c41192090b620fb460689d5015616ac2da85150ca215f432b40ab88d21f344d28979133e2d6c1ed84230aaa002c0228d5f008e4d8c1ad86df1f9e367c39280130156066435b45b588d62494495891b10d630140a485510cae3bc45fd919487db1f344cf88e912fa26944c5868d134e258430a911507fa16c41d19209039a2d6c04085550b5616d428a81d90ca2195c3d4824d0bb20fb481e4555884610942aa45b584da11ac492892b03b221ac04388608b6307342b2873d0e861d144068c5d06b642f477345ab85860b042b2885d0b531d0c75b457d8f5209341f685d91cb91556005855501c20b5c551456b807228da2b2c7a50e6a0a6ca87454795022a0c5008a37149609f63e689a712c226944bc899f176631cc3c787490896293452493e3144e33cc54891150a2a09f462e4459949e11643c687c700722a042a391ed039a496c3e8899d156e2a54184454789ea2a043c687c7146e28043e6899d133e2ecc2b1871f03c61bd43418a15144e0afca7b835d01fa151c59245639496267c5d986e488b3158c22c8a4e8ac70f6c1d187c70c6618c438b8b470c4e0b5c118445988b213d63868a4a88b300e454083db0f8e1e3441b885b09ea1164524454f8e3e3f1a22cc039146e17743e6899f17661f1c319863108b22d1c313802d0ad603f222cc3db07461f1c3c694e3088e153c22c8fde8a9f1c7c01c8a370f9a26944c5899f11d20f6c1d187c70f1a111c2a784590ac6383c070949506b64684a9f89fd1542278a2b1c7cd133e25f41ed83fd0746158c70744f58072185454087cd134e25844cf897d07b61f1c3c6883710b60ff431986310aca2d1c3138bdd22b2089c32d84a50d0613d4524456b9402292c55e917689eb13d432845658f8e1e341ed883710b600e4540949b088e116430a87cd134e25844cf8bb307fa1c7c221865112fa0f6c1d18e0f1fbe158e5ee9159044e129427a4505889643ba27ac7390f321cea22cc3a30f7a0b5c16a800b08de1f5c37e85b709660a3496f8354888729845028ed313dd10d64058f21100d0ff656585ab08690e8e3df85b515e64b8a1c1c41d015e10621b5d2cb0f9d0bbe1a085c2855b161c7e641df8026087a0c5d185144d040e3e88a4e80fb53c4703407999964ac202dc7251dd9))) (q (q (ReplayFast.packedGroup 6 0x15ae46f8a628acb1b248028c2929ae52e40dc935e815702ac5274563990206140f64555a27a07b2256d3f9150634a20a5c7c705ae3072055c0ab0ad600e4540814b149102ae0558a5087fb1db4343870d0f9a267c76e8523122d0e6634f899a84fb037c1ee83528297315c83440ab815600e4016814b04920e64a318ea510862a0412686bb15061f344cf89a5176623a44c589790056139c51b8a4d149603f450a84ad22ee3c5c85c8abc8493210c1ea8387107220243dc9375159648520a5ca4f015600e4540802d049200d451b8a49142a289c9f18a4d07fa0b141d7870719aa1a3450088ff289a415c4cf89a5134e149c5d9898b12f222a44b08dcb19e62b0491d8255039a292c49281bf02960a6c3d4851508d509260558039150209340168a371492289c9f18a4d0e0e3354346899f134a269c5ca8bb3131625e445489eb158207340ed82a50492139c13e8a01059e0e3425681bf216a0bec028831713aa054404e8085154a4b147788b64895b1c1c6798a4b01fa1cfc8bb844b16a645f213eca2727c629343838a49007228dc66a89a513160a944bc8dcb0d1a2e544f5899f11d2093401682bd1e0e09f422484ad149509263c98249005512b601c8a3719aa26a443a89a712c2267455b811902920ee4633802b18d60a6c042812913aa194c2e2872503be2b5c0d98e1a854b0a947c8424981be0f7441e87b72a0217dc2de41d38ede076c8d940ab849a00b43e380ab108605f641c8bc31a8102ae5278a270ac60b1401c8a8102fa0924016824d0f8e36040158563075e1f444d48875133a2adc4d2898b0232364c0e685550eda12b40e98a49015627aa256c7d1135221d42568d451401158e0be8a148aab1f1c8f641d38d2e1c646428fef03a60fe2256c6970e3232141fc80d3171620c487941d381a62e2a055c2a71d96074c7f6904d0155116646283388493293c0be8249144d0a8616282738e1a49e2124c24d005a1f1c6c080390056046413982db15021654150876d14961f444d2898b133e25f4386873f22ee44645488a490f4a36b428a8249053e223c43588bf126a06a472181770e6d0a8601c8a81049a00b43e38d81005620f452587d1133e09340168687142a0b1416b89170a463da2139c039005a1f1c6c08a81049a496c51b84590eda00ac08c8a01144e1f444d48875134a262c4cf88e917663c1c13990ab149213d44d2898b14961cfc54890d50f4909ce1508c030e1a1cfc548878f0f4a09cc735445980722a043e3824d005a20f41ef82d714020d0e2b187d085af1f1c38f90010f76352c971417d8f8e09340be83dd05ae1e8441492e485af05f41ee824d04ae0b5c0be83dd068600e425f84591496293c54087cd133e2ecc9c88471071a0b3c5409177152231cc0cc8513088e42d417d9211016602dc24d445982fa0f741a1954305af293c52582d702fa0f741a184bf007228dc9c8847109ce0e34167803915021f344d2898b133e25f45d9832f0b2a1dd4343873f22ee31cc3a48199088e112c85a82fb00a20cb437080670166126c22c851302e625543d5852304922d9452485dd0032221c49a88dd095a151e117873885af00b40be83dd068600e4540824d149612fc1d693470f9a267c4be87c7106a1cfc88c84470a8e1a1c29c8ad705ae038440185c306ae1294563454788e2267455b89a513161f1c22c82d50d3e1bf40e6818d12aa15542888547222e27f22aac5b909624b7c1ab45478a262a844f54459a5e62aaa1a1c7c7049a00b401c871f0056307414e847106821eec2178be286831a7c0f083e282fb1f1c016883d0f160d043dd817d0e2e0d0c35c8aca82fb0d0429c85370f7e1f1c016883d0eda093412b80df1cde05f45cc835906a60ad40c3818d072230bc22c81df2a8512fe71a8fa513e90d063e3802d107a1e2c335834124121c5c34b8873097e002c22b860c86831f1c016883d0f1619ac3b68039049a095c06f92f50b862e6465783410f82116421792a288b31c7caa1424d805a00e4126807f20ea0a4c22c803900fe1e343e187bb203d11660148039049a01fc3c6802d20ea0a4c3e18025022a11648f68d8327f20f5c65780c7142a289c2a2c33314a109361268a4e89d328fc8a68a3c849b00e4126802d09d114165c1906889d33d142828a4c885f0e94919854f21061262150ca19075e28aa126c2a1005a00e45408a49142a151c01a8a4d0e0e00e451b8cd5134a25e456081cd19e626a443a89a712c222a44c5899f12fa2ecc34693e30b2a1b7c1628dcb2172245c12a8527124a219449884e928c6289c1d788211402539c0df814b05360a2c144904d085e15520a5c255124a087410f8317001a27540a5842f049913a6526870727c6292ca0f8a9109d215122a3ca15007228dc01280290f8e41d43c68dd1075a0a4c5138459058a47b43e88e831496267c4ce89a90e1a1cfc8bb9119176623f448b8ab710ea42a4226844b0a4639dc65791c9018e4cd419d836118b90a8601c82a10b6e14165408a8d1706151a150c02d0afa16c42b58fdd0b6e29242bb87d1134a25e44cf88e907b600a45008a2727c61c1c15e86df1e0e14141488bdd04fa292c95a84be84fb1c1c2bb87d1133e2ecc39f8a91054209f43218f328a0b15f450087d1133e2ecc2d883db0aca20f407e8a4b0f7245dc28284b506b62c922dbc02d1fba) (ReplayFast.packedGroup 6 0x926145820702960924016862909da1d04015834f144e0f54822883910761edc3b685090b7617142f5939f19ee0e149ba89b706a22604113825916ae2c1c1ef8a6a869f13b4124802b23aa0fa4276802d0c52267c5c08cf7275a2fbc2e2835b253a387c70d8ac90aca41b441d85bd0c6616ec06c834f141213f4258928b0cfa19dc0da86e102d1159601686290b6109262768564829709240168849040e1fbc1458a15144e0d8c3a08bef136a23dc5d484230f8e00b401c8a371092289c66089d5142a18a44d98a990f9e27ac52586ff0d2e052c6c0882900560b14199815d190e031c04081408afb1d04871888b0eea3eb43d343fd8eae41ea124c3fd0492139c0168849040e18fc52693e3144e1c1c3a08df515362e0c7d643fd8492081c14583fd0f161f1c0138039146e4b9452591190a92343a1fec02d04921e2c3e384e7004e0cbc4248207051618fc2ca8a270fa2267c4d2898b26462e049d68cf717de1d045d986870e1a45dc72393b9050f3eb4550427d82aa0fd2124c02d051618a413e879300560f7406f8249107909f60168039040e0a2c314802b07ba037c13e8575276e057465285c50cd2170c3f78d0f050e292a13ec28b040e00ac3e8899f1702037c016862917de33dc1ad85c504fa1efc2de420787fa081c52844ed805a18a41ee80df11a20926a8087b70bd616f2103c02d0c5215f4276828b005a18a412482070bda394401585b18a12140c8f2858d0ced15f6103828b0acb40940154207805a18a42b288390bda04dc9e18aef040d0ff6016884114a10bbe48b8c0906110a2e52782ef005a18a4318857d0fde16c421183d710760a54145876d10721edc01a8025149a1c1c1fe863312ea267c54692c30dbd18ce3a0802d0c522e044be8cf727e635921fec0390aba1a343b6802d0c52284c1628b9513d22d3c1888223147a004ca3283fc8abb34845c0855c8b63293c177857d005a18a41ed883b052220e43dc83510c6229341ad8bab17dd15f62be85b114a118c63e3878d106916c601686291ca21e34276457d85de00b431483db107229442b2c7b7005a18a42f68da48a8b284c544927c87571a5c99942ef949e0bbc016884110920eac211ca15144e2944526870724f90eae177802d108221245138a51149a1c1c3e7899f17020eac9d682cf14010f7e3da8bfc875700b43148cf717de17141ad83aa85df00b442088490c521f1c7ee878d20ea0a4c8f68a4f14a2095e50a8a2714961c3493e424d8d0e28b2055c575198502366c68a12805b00e4055807f011a1a5c38a81150b6200b4126825707be28c417785c507f2031c2118a25271a28aa211d4eb14a21d0419942ef8b624c7c01680ab007201fc126808d04ae0f7c5188a27007202ac03f85b1005a023438a824d04ae0f7c17787bf0d2e1f0c971842302e6148c35181150da6151452887f3136a26ec47588f710ea28542be8c3f0aca4db42238d7c8afb496c1d791fd13c637b488b45459486284c4f4844186c647f486187f888471a5c0f081b300b61b2c0cb84e104ba1da21efc6970e2a1f0c60e8b0908450bbe01c80ab00fe1f0c2d8808d0e2a401434b802d0b76170c92694b901a64f9c01042578f8600e408a807f204a211c6c0408d8156095c5188039022a01fc016808d1d3a0eb417785231e4a15f2177c0ab007201fc38d85b104ae00b40468e9d0f8604dc0139443246e32bc177849d0d3a36c437c82090fcd0b5e38e8caa811b16c401c9433007202ac08a85b104ae28c49fc8a2707be14e43df852305ae20a43b6807f0e3600b4318844120464db4524808d22421f84899831914a233dc4da89b71372250c4c589610aa2111c25185130f4e196415392d2888300e405581150b620f7c12b8a31144e14e416b88290eda1f0c0168545018e02349319542811b009c046817102820074087844087bf16c401c9433015600b401c85b1246e48c416b82571462009c08a807f07be32bc0638a270a8b4fe42a28a1487bf1db438d846f0d3a111424c84a50b2238844868a2714922854a3989b71302358c9228b0113b10b5e055803900fe1c6c12b8a31004e16c408a87c3005a20f41ef82d7075a04dc3dd85230f7e14dc29c86f5039a47d431985c529d6110400e8d571a7231dc84b8f7b1ced18ce9fc86310e3618cc811936d002a365c52887e119ee26d44a185510aa6111c02884a30602355c2904633961e23d473b911713f518c65218a13147a189e162868724b118369208a428b6f51b469c43df8f86009c01c807f1b663c0212bc257015600e403f824d005a2f0c015425784ae02ac01c8115049a211c1ef425781561f0c01c807f049a00b412b883c8b6300e4055807f005a20fc74e8bc30c1a04dc2d887150d2e3bdc36183f91996303a2d8c60d0b6e00e4055807f005a20fc5e18e9d0c4e14dc29c800b127a16c42fb92a10a4236c2313c02d015620fc74e860d026e28c42db803900fe360c5e187c3022a0934a2186c10b8648cc5b78db08c1b00e4055807f005a20fc5e1824d005516de01c80ab00fe00b46c1883f17863a743e186eb16121b8c09b87e508f216dc1028acb07f116de01c80ab022a1f0c016904f107e3a7403f8d83161204dc17785231e4a0eb42beca150afa29222d8c807101641c49e1457d93aa289c3e182c51d06556448b8b6f121a3ab20a6c14d20d1)) (q (ReplayFast.packedGroup 6 0xe9424d923309b64ef4256c413149e1f344cf8b5b146e104699f86ed0aa50e9616c8a8100120e9461693bd095a0d6c20844ad83620b449bb441394ca299c53085411a19101628f849b185a19e216cc1b105a20e5c9bb428b8152011418e80130516009c0ad955523a60b64004922c85b3011418e828b02b6385403891d30152004caaa8027229e00f416c86b7093e06ec17c843b0042147c26d84dd277a20341f5c2ed11e25522176ca8109590a2e0548045063a004c1458e1508260d14176802b1ce61434048800505a6307c0f68223082a101441d954885db011420980a9063a004c1578c81044606c41f542d9807a114c032802105621442054c045063a004c38f87a9015200ac23884130517019c04840a98e3e0c74009933b008a022c09d815b0016385423780710942127c26c80a780ca54dc0104045863a004c2ba85910b1a029c2c382ed0e3e4cec37e8045004e1e641ad83970f420192022c013063a0bb438f87a905b2029c14580a90b1a16440158471008a01943eb830303fe1be43de94008faf019404882d3183e214c210404585da1c7c00980450f091ea60f182af04451e86045800b25ea11bc99e853708211e6605382ed0e3e0a2c18e8013267602a4181842f0056022c09d800b25ea105c23781ff0df11e1623887298a361272022c0a705da1bf438f831d00264cec2c3858d0b22114c26f800b05a601240228c1f05fa0e942ba835b0b82104237ec6fd28d50b661768587014e16342c88575063a00b416c830306b60e5c03284110dfb118469944118de2104453790e514f10b662c885870b1a15d40cc81bf05b20e5c0169381082315045258d0d149d0b66176871f014e0a2c18e8013267602a4217841103fe0b6420b4411a57e00ac045800b25ea448a176c2ed063a15d42c8858d014e161c0548013068a104437e88430e511bf620d82d987b20b64048441185da00b4009831d068a161c2c685910aea0d6c1cb841103322a0c37887cd0812290452d8a7914da2e7c54f90b088230bb4009831d014e104416982fe8de3267c5c08a510dc715043fb4411812238e437183d9004a07b410d8411203a20ea371c2d105fd0bb6009831d014e0d141768303072e55221a2c7252aa90bb618e80a70dfa06fc378954900ca307c169809102760d1410882ed0dc51bf63de932f183e06fcaa446f1837e55240d886f10016029c18e8013072e307c3df809102760d1410882ed26791bc60df80a7063a0b4c60f95488ddb15042e38a5c8dc706fc2c880a70aea004c54186e3093a111ca4d46e38b1a148401380910d770b4ca004511a96a10be0148025055e088c5df841688270c740098e150942127c0b084d907f70194995802085db0c7400982ed044632040c283eb83da00a4012878485db0c741768411082a0c0c9a592751c2a06641cac57506f7292c8bb8a4e85db0c74009837b05a60b4435b809105da04ec0ad841a86f70c7460f90a52a910a2e009831d0516088c37e831d1d16004c1458223081e38542c680bb23a610446f082af0f720bfc0d8838106b6500460f87b522761edc3e38a53072a00ac045837b00150e56238851b0a9e1bdc24e876d0a1e111c1f59415149e39ec7f585411a010a2e18e87b905fe06c474583812802307c3da913b0f6e004c0ff828b24ea38542c686e30f8e078c378933d00161aec1f38853083d0a2e18e87b905fe06c4745816702b60fec2098de1051607b401482950f9200b431b883a85170c743dc940105fe06c40b3815b1d16104c3cc8395208e1ed489d8de10f8e078c37686f1005610bc28d8511051618d23ccc01301521e640f186f10056146c250479983da00a49b2878588ea1d2600380908dc70c743dc8c1f24ea1b8a394c02d095b293c528854109591bf618e8e8b0f72307c3da913b0822103c6f086e3a3a63854541858d0f9200b4a3b86c18a82294235dc08b0d73056c6ed437b88de4cf216ecbb322d6067c3c78b810d0e313c63f840105ba0dec48b88831dc6254a335c6971a6d19a640384dd0d01140e281850f0cfd198e0dc86398a6614d400546338e42161495540c580ee0c6c2c492b7018918c61cb884d101118a64258809100e16d6300900a8b630b3c17e914100ee4a5a2b2c7c523d915767248bff29e50fbe1b982a71a260fba2aac3730776312413a89bb11d623dc43a82e1214640e2276c8f704e9108e50f91ff14150f7e413882902810e168b890f502222e2a1a7c3bb1a7d047e0df831105f61ef46bb411d823e0474185428b94960a2c3868a4e8517293c30a8cfb049300b4529414b8d0e1cfc9b58be4807345dc3438be914f500b601c802d251a052a01cc14b00723bea10bc1c10d95081e38c8fee8297293c0168629070a052c1a79025149a1a3401c8a37049200d45938027040e0a2c9f1855d172a01944f592c30622085c013802d0c520f7c41a906d0b6a3a2a10bc7ef0b8a4e7c25682b10aaa085a1c2c24902960d3c8128385040d0f7e2818509004e00b4314939d1a2219f21c2c7ef08450d3e0a5828b069e0e1401586bb144d0e16145834f005a1f1c0158d5d144d0d3e1038249069e1fbc1f48422869f081c124814b00720a2c01686290f8e20e41d6802b142a04c41b18bef120649f44da89bb0aea4edc37f87130e1a23dc43a867b13d6292c73b8e71273e073414d81bd03bd) (ReplayFast.packedGroup 6 0x23545b591cb03f2025c17241ff909607b64048807071e366a0adc695122d05661b98f7e8283404403a88032016117c2b940e99966341c55840c19b7a32f2058c667096d02a6a0780a797524394525408b88de115c24e405380422e2c3b2404580a61c7c022806705da066437e808b0b220e52022c28b014e0084029831d00261c7c99d80a9223a0a2c053802100a60c74009871f26761ea4022800b07061ae404580b100a20a2c05380210026014c38f849d0a26161c2c68d330a9e030418e87a90b221a741c18d1d05e21edc29b8e370df21db407482f903fe105c21083d910a503a604585750b22161c060858d0826014c18e871f19020bec14d835b27f21e9c4c4898712862e0420886e31485030614580a70042014c18e80130e3e4cec3d4834502b2019c005846f08a61272053c0530e3e0e92029c28b0116161c2c68591008a0c7400980c100a61c94247848501d20fec010806701624ab416c9427014d03a61cb831d01d2307ca2a82d300160bc426a8aa881d3098437f83970aea0c7405880e9055e105c14983d107ae086c73d819906f503a603382d9001602c413083970aea0c740f6815b044618d4108889505f6086c07487bd0f7e05042038e98842309841118e7b0dfe0664108841707a60dee1bd87cd22ee2674535939926e50dee5398a6d1a9e29ea0adc06705b2002c058801f072e0c7401580e5095e0bc4370821102b6105a178c7bd0f7e11120adc397063a0844210884326ce0f9a029c0c1072e0a2c04585870b220c74009805305620abc010815900ce02c416c800b068a114c65d8383093a10f40ad937b0447210c1ec841a82b70bc435b4159872e011418e8013183e376ca2a82d302b60faa029c0c1072e0a2c04585870b1a16442ba8045063a004c1118c81033206fc0d88409183e376c745815905a6056c1bd800b1876014c73d8a8314961cfc01c4409990206c418e8013044603041cb808b016210bc0f64345872e136c26e880c81832944009831d068a0304009831d068a022c2c88a830b1a15d42c38a4f0f9a267c5c08541080b313c52543eb80160e0e229802b08da1ca21bdc08b0b1a0564014829505260a3441e42ed808a0c746ed8303081e3202145c045063a01c40b08dda82b30c7400985630445030601695488153114c005408b808a0c7400980c1184201d4054838301160a2c0ac800f04c24d92145c383008a06440ad8013063a1c7c3d4802a82b34d94392872705d9022e0228013063a0304033828b0322056c1c18159015201d40458c21001611bc21e843b080a0fac393837a87d701140c88013063a03040338c21011601d4054828b0706056c0ac800b08de10f421d84052aaa0faa202c00f04c216ec91a914e8707101414580a900260c7402280c100ea01440458c21070600b400782611502102415880210a3612c4251844709be11842dd93fd15063d0c2918c1088131014022801318420c740608075001e0984033808b044632040c2800b037e06ec971846d08724cf401044058116004c38f84710942146c01083a583760ac46404383805201140c8815b063a004c1c187271bc2103420a928f29690e0e054804500260c74060807518420decaaa82ec86f71bfc39283a4851702a402281910286004c18e80c100ea01446108615051639cc28585010dfe1c9438f872704c2126c2238a8108260dec3e68409148229e453692c928410dee4cf89a716b6258420886530a82290a145c0450322056c0098c21051905660d89307005502a6022819102b6004c18e80c100ce01d40458c21072e0b64005815906f60a2c01081bb0562320438f80a905190dee236828d8c6e00b431d415980260c7402280c100ce01d404582d900163084146846f02b2014e016800f0db6014c0dd86b682b30114009831d0182019c03a808b05b2002c0c8815b08da00ac157846f08d230841bd83ad07ae2efc73d8d6902b2086c0cc8a4b150245dc53d8d5314e50dee022819100260c74060806700ea022c16c800b02b611b401582af072e30841c1884d150210140cc81bf06f51016009831d008a0304033807501160b640058c210322056c236802b055e0e5c1c1884d150211bc2348c8126ee1bfc39282bb149628dc99f82731e6e29ca146c013063a0114060806700ea022c16c800b072e3084145802103764ab41588c810e3e07b4146826b002607b401494a31972320437f87250e4e5052145c4530936146ca5184db101902a6014850103da126c9568c6e8143138c305408b863a01c40b08e14808b011418e808b23a601d495c815b0ade543404884df0d75022e054828b0e4e098439286ff008a0c74009808b22aa02440b380a105a6307c1d2ca810826293c3e6899f1702292c52887511fd10986016805281170a2c3938725269e02a4022831d0026009c012808b0276056c09e8e1500a201c4053801f074a11ec2408475087610141308d9b25025522130ca37095a09845cc8608895b2a042e286ff006a182499f83970aa6106c49f8b5b10862d244cf8e7b17ca1f3453d44058276029c9de84e50ec61cf437f8397082e3a9414d821126ee0aec51b933f122e261c9f187a4874b04ec05380510e4e1c9437f83a5007a114c24d851f09b6137426893bd080a0e5c4064405950212b21d2c13b014e04f439387250dfe002416c84051502)))) (q (q (ReplayFast.packedGroup 6 0x126a073d213106e143c41c40d580ce03543db8c9901ce0c5492f41959b3a157c43440e78f6e019c5af925e81b70c545af40d5a0221b4c03380d500ee036c013816b20ee039a06dc6d301aa01dc0e3801f00de404429081950016036c17d94c704ce0054404914f044638f206dc6d301aa01bc03b81c7003e14840ca800b2266036c8a7843f0fb61f020cad01100124a3c0da8475002a0bec24d84a10ace1f7c40540e78da6035403b81c700de4044033802901ce002c9478015036a0bec18a82b7069617cc2b38e7b04b2202413587d903290966369873d26620ea464b8db904b10d2e369880b101a40543ef873d1cf64cc41d48c9719d60966369881d27ae27144c587010f45071e6ce8021101a061e270856881cf019c9df80290da6404422a846d0ad2367406d82fb298e42dc00a8417093e38f437f851326621dbc1d49479138a262c39f92e881b711543698067062a0c64899849f1c7a1bfc3ef851310121cf43b783a91a1251e206ad01100ce0bf41808f830ada15bc8998d9d0c0e115495981b50fbe002c0e3802701ce0d2a033c38d059e2354425884d107e061c00283c30da6035412c80670a6a01bc17e90f922661f7c3f0801f0ade26c406d81c700520f92033c0d511aa13ec0c380051096019c2d894a70d41035627d8187000a2354425853b0d4213ec29d88d51096019c1c682cf290600540c380d5007e2e2c17e91dd0fbe1f8430584db09be128a350c2cf071a0d5c9b3801b003e097430591dc8b6313ec0c3800511aa212c167838d21f2007c00d860b03910f0e27d818711aa20fc426884b00ce0b3c1c68a2714a629342d8825914960eb41e1806f05fa0c64336ce1d13d50f0e5298a47149239ec9b68a370b8e0f0a2d8c06713aa23544268a2709f6291c4258a49107e39ec0c382cf071a520c29d869713d64db451b88bb0b8e01341c18d0512ca0eb49e3453b830e2354167838d0a6a01bc67682fd03821f846ce856c89f7061c46a883f0396240c56b91591e0637c212cc187000a0b3c1c68b99007e3c6487c418780ce0b3c1c6818723ba096429d84fb05fa36a403d44fb8a76096408a818723ba0b3c1c6831909f636a469c44fba3be36a427d453b91aa0b3c1c6853b05fa1f842d8453b830e47743b0838d059e096408a88d500ce529c9b380090cda1f6429d8ae88b63019c1c682cf290600540c391dd11aa0bf485a87df0fb206e436386bd00161f0421e849e84b3061c8ee88d5071a09645c5875f00ee16c485a87e10d8e15ca12cc259030e47742c2876711aa019c27084dd202e218c00a886f0fbe128a2dbc585202d09660c391dd11aa20fc426884b00ce0b3c1c6801f0036097435085b122960d5c27d80150fbe1f843ec80df0a62405c1f287c100524bd40e3418791aa20fc426884b00ce0b3c1c687ff120643ec0c38d9d0c0e1a8430282590466005417d83010a22002c3f087d90abe23443e08027087e54820c3c5b7030e096400588ff0226237c17e86990fbe1f648bd86c891ff002c03d802105fa43e426f87df2a9923561c6880b11fe235401689038be6072a47fc38d1012202c271882d059e001446f80211fe200fc95948df8036044c87c48d5871a202440584e3105a0b3c87d825d1b3a00842db8113030e43e2033c2cf071a0c6c89482fb05fa0454038806709f6096401088d51012138c40548d5859e0e3418d82fd00ce0bec894811500e213ec0c38259109a20fc6f288d1859e0394a4a83e51a0913ee167838d09f5230e1ab889ba92a21ce0c38dd890df0b3c1c682fb05fa268c8ef807709f713ec8a54863859e0e3418c928f298e0bf403780771fe203940128137046e452a418c7df0fc2128a416c2cf071a20244058b8b0ec20424a3681b926cd18c641f83150c620e5c57591cd1062162c4164831907e1f0c8f1482d905a106c74e810f1cc520b61ec83d721fa108413182b290571d446e94827873a2022411c73f147915f663f8c4f01fe1cfc6d687730af920861fe88808ffb1dbc33845b5908243d42da88088ff72d6c79789168ff31f1c38c86970df10ad613182b48ecb1efc3b247d7857a33423d4c1d7102e31d44e187af21211e8615f8b90812f3b4c0d2809682b30eec15e81588f3318cc4c9478380e6058c05e476587aa0d4a394d1710bfa09a487a46fd8a3e38fa376c5fd0ad91b8e2bf85fd15091b862fd89068db729142ed8a7c8d7736a405046b9a16e105a31bce891ce118d63e286971d7e158e88d86f88a9f1ee43da83112275146e3dc87b700ee4492288c4df060251b42b3860a8a030b144f58ef9149913668a780271ce6135633b867f021e05a2268c4a90f061cca256c8510b161cb2247c53308ba15c466586ce890f0c44a474485829e03c41fb448189c22d8223dc5811dc90e561ca89b888a72d24222cbf9144d10ee1b084868873045473d442f94fa186452e441592b646aa209ca4914a2172c523441194a600b4204424d87760932207c35706a204dc853440d875a0d442034409a67e28da203cffd20b652da1f5ce7714290f9e1dd8a28878720641d2c9c7072b25841c1c9d5149232dc513437b94661744512434594fa4f5440a42eda3fe0f0c4df42d98bfa4022157cbf9077650144e1428b85aa346a111c43f2819086ea63802084233b447a941f9834a1c3c3a88fe2812f0af44b38971156e) (q (ReplayFast.packedGroup 6 0x2c5615e8b5c961f1b747bc4b01a9ca28ca57fd0e114e92be64fe8e1d140d1ba65198bbb13bd0ae651289d113fa34ac51442998dd227ba12fc299032e097c15c4af783c24a4a52bc73f14c11aee21a86bb14ad2bce4f49053147d2546254895092af16044ab87e895db34c48354ae98c022d8252bc8091b32295a573ca590a4a28fa572c9ed0a4a27a256bcdb714891e865258a151402289c4f587a1149908462038a15149227545008a2704222fe2568c6191d512b3e80189d4809f013c0054acd9e9e4bd2563c00f0b8216f428384b70d3a363a55ec5c7148d2aae3438a06955320dc09f883495470c6417e41c7838e201a54fc7c3108e473a499c4f3045e237449980230c461302084c4e31996042254ac1670b1a1a022b1c5630de51a461da8c9d1da21a420a3c653028e1942546c397109e203a050c80b0142202221cc39f08712a1e0c7857891db1f0c67842258d2e0c640df8207044a098c543407180e223b2543c1bf2059179e3908c3f0f6a1ee410b896f073e179a53dc697037e081c5c58801235129ce6968fb494bf212c31489b1073e2e2a52bc8071d822022518c69b038527d6518839d073e2e2c4fa4a31908226c24facd9b21e91446288880c9363202440587611b3501ae035800a842f1d8410b49658c5a25924d1c3151e61266e41f89279d3a249c41b450f8a1e0a324cbc84d170d26363da87b91e1d179e18d85e6930b106c2108289056525be390805292cb18bc015495b8e2a53d24a4d3f70ad1251e35f8570878f0f1c75e494586422b124a0c84b100d1de6380877928de1e8a410c90f136a4a0c8ce8820925b0b3c1ab48db858a31f2401c81717fe3dba36ac4eb17f105fe1908b5e82df16440098727275e3754003816f004e11d49b2403b8d0a112c6628525178a1ddc449881502fe2704480897d1f8600ec43288db0e7e4e145838c45048104a608a8609025220fc36a80670b8a10244018a01146e39ec524892d144d200e1918d4d022a18240948803107e1b5493187b912810f961ab8351026e0f924a0c3230e4e004c2c88941004e00a41f2915524520d4a4a0c675229d24c6500892d92822752094cde1146e04a436a81150c12019c2e28409149222ac4ea49278a1e407414648ab9402250451345799a5a408221ccda9101104a651b86150daa045430480670b8a10e43e1883510720a5c1d683dd00561e2c5248409140204a46f089d4825315e402f8c51124e25245ad8151115621d44ae809d0252389432c83f506e2435a493ca2f0f671a3415e89268dab045452381150c12019c51b884d1712378c27183870f660eb41ea86d50a4a24b45348a050eee0af473d8ddf103d24b608a8609109a378c27183870f660f5473d8a37125a04543048067109a378c27183870f660eb41ea893113864f2a498c94320062802496ca370a4a04543048067109a2e246f184e3070e1ecc1d683d50daa24b44e689e1057a1864597492d822a18244268de08dab298c52c8a0914ee186440c89c31286400c36a492b8c3233fa084c35326ea0424010406d80da002a1a2c34514e924965e790ae920f014417a8dcf0aa51a3e3478ed88a6b14d4299800b0f762416231805a91ff1a7c0f28e5f0de9235638b94650aea09ec98e486f80ee17fc2b6427b8a6a14cc00581b904f51bae3b889e08ccf0f146004593985a197424d454f8056079ca7043fb84ce07120b5c71902d508765388a610c32295a0f1c1e1032d029e1e98350807301141cb83110072029c1698c1f05f601ac133802109c62f6a054c6f507c61e52053c039072e0c44053934b17b6138c6d483fa814f00e40f192f917b500e638f87ff109e210c10e839703c60c4401c87b70f723a2c2a782fb294e099c0538df30b81029ea328a4f1cf6294c3e8899d169220641d68b99297500e601c839703c60c4405380a902d71a5c89d40a9a8b234ca053cda9289e1d9a01cc4e109ae00e405387bd0f7e331c64540a780720d0426e84e1003a213c0f1821d0b26210c1cb8311183e0beca538ff102d6083c251403983c608743af84dd09ae138400f801d109e164c42194650ffe0e5c188873d094612642378c8b183e0beca53807b0362080c107804300723fc43e085c104761bac73d8a4f05320eb40548a5280730664a32802b1c560d5c4428e7b149e029c4e180c10e1a00e210ec7c50e3a23420f1c31103c6086c27084d709c621bc10e83970cce0bea468c84d16f508760f1821b09c20872437c06f0a6a15c2333c1b100161a742998d1c84370c44733806504350876699876283c71c7c3dc82d305a21ef400587bf06221154699821d0ece099c0f1421d8f7e1ef426b8d1c83c71d9c158821d03c611bc68e86f30cce1e5401684b882d7009c9df84170832213c0b5486394a2294c50a83c9148d215652285d114bd20762648aa08fc300b452347df94a2104c4ea8a0113d631248618cbe8fb71c3451e46a1858a2852337c57f150916c6003930e8a77160c37643c3a57654321d4c31700261c940df90a5227a215466f8c28872317f44054281902a0a0440c434b8e4623c215bc1ed1716180c1c8880a84b30c5442887ec84471c843cc84630c662c6c89984a30cde3d642b987bb1afd071e26f8c0e81ab4044369806701aa1f0c41f8aeb19322024405801509c63674959855f0ace1f04073852122e6) (ReplayFast.packedGroup 6 0xac05886f50de60784237800b01ba041c2f4862b1291041e01687e50096215a071c4710dee0824250851d10ad02c6058802a81a7016c38e87c50fca427418f811700f6012c016802910ae14c423d927b0bd23cec7a640b1a5ea1a7c3de804b005a427418f8a51022e14c406e80b10c2a04fc5668dc71d8e15a42e2855d14a501ee2c483232139016e03f805b0646353202dc07b005a072c025805b27f2038c528810724b6034c02f82ec81c7038c4ef4107944a29145098771076a200a071c9e10dd6273c93789d081a727f49348a0f24de27ea02dc0d310a201ec01681cb0096016c52840d3971201fa058c539000e009c815405b8a5e016a03dc07f022e162c02593f9005a072c03d802d039628540258ef514a22704051cb8127f2470a02dd3f900b601ee5348a2314e2104453e86db0c4d016e5288a1528661dc461e404b8146016c565807b020e0e7402581bb06324e1c18182d325f1012e02580a3005a072c0f2818e8097016c2fb85ed0bf22b2c051807f0f8a00b40e587150d2e1d8436490ff01a64b8c3e0824925c600b4025843301c636ea025d2e30162002c02585c2849330ec1ff81e70de9041e0f2805b0bda01ec08341e580f6016c2fb85ed1596028c03f802d0396340c4268b6104c62e240708315274903862108419026243f203dc05b0bda01ea069c6971909016e051807f0f8a00b40e5805b01a6212c2c78b330fd2301c190843481a7016c03dc0a300fe1f1401681cb2046498c9d2405b814600b40e5807b000e038402d8c8b080e079452980d3018e00fc12f835b1545034e01680a30396038403d80d314a614e42e084a50492292a12fcd47138223f46d58a148493101c73f41e581c2034c0f2416d82da289a0f2c02d0146072c0c7c407144e294c0b6c66d1495045e3e2913880b7038402d884b020f028c01681cb2a79034e02d884b00f614e4051807f0f8a00b40e5869711761f0402585c10b7a2b1c781801d12b5016e070807b000e028c03f87c5100e034c38a869729ce1b0c5c587e70162016c19240d3900e202c134807b0a72369407080a300fe1f1401681cb086a37cc3b382d7110a138426e80d281c301ec29c80a300fe00b4681884d101636945b08aef09c213744428b8901a73b14875863a80f7028c03f871b014601fc3e292f501c200b40e5807b28fe340c6d48beb0f8214dc005884d10162d8426e8b8917b62fd447f80d3005643049d240d3804e21fca97407b814601fc97a80e10f8a00b40e5807b0e2a034c5c58beb21e6203436587c11cda3662069c0a300fe01ec38a92f501c21f1401681cb00b605b400480d310fe0f8c36285bf031e47d4082810706024e92069c02d0146038403d807f02da079438a87c525ea072c08b85bb07f21efc069802b11fe06e4a9e411781c2028c03f92f500f605b400481e50e2a092412f936d005a072c30a828d1876221409980d307fe148c08b8565080e294c51b805123ea20646148ef31385097e051807f0e2a00b408388010b7e1b2c61d818507fe1592124c0a300fe038403d92f500b61c543e294e719c5079603f8171909643aa0b6c71525ea1f140b6405b814601fc38a87c5005a016c0b6d2e30b8222142dd810710fe3bdc425828c80b71c543e281b30682078449e805b252611f43ca8661043d01ee051807f25ea038401681cb00f610d4425816d1b52203408385bf0b8214dc61d800b07fe2bdc6e6416d805a028c0e5807b086a212c03f92f501c23734051807f0e3a00b40e58beb0f8a1f0412492e3068207843ca929280f70384051807f0f8a00b40e5825b00f62fac0b681e502e1096e00e8da9288105b607080a300fe1f1401681cb17d605b40b8c00b0a6e35b20b6c0e1005a028c0e58beb00f6005403f902110d200840b6880b101a0bf427084dd106105b6051807b00fe038401681cb17d6408443480210e36028c03f802d03962fac81085230f8a1a7c0b684e11282101c1248171004e21fc65841718f8a1e540b886f4849300b40128c3b196105b6051807f005a072c5f590210a461f1434f816d10021f9c203824882db028c03f802d03962fac81085230f8a1a7c00a84e5080e05b43f5824985e623fc12d819702e30734525868711b628520b6c47f0f0a36ea070c0a300fe1f1401681cb02da2034681824901c200742598d9900f6002c645869f03ca134c4ad817083cb0c645494171805a028c03f87c50492038425884b300161a7c0b68941101a072c6818d99191640842dc85b3003a12941f081710056196c0f2825f14a61db4a3c9527149509260518efa82db028c03f87c5005a135c38d80e181c236d46ee80b081c314243ca90cb004a4bd42d740a58222099417c83a08147028c2db8ec71df9028e2f985ef144e1614124865f109617cc2f784fb0a6200b42b48f83088e4d1406c80df1e7605b448180e101463754998873f27ca0eec9218bd927b9028e7c184fb0be614c42b493451e76028c052865f1096037c2f780d902da4552070c5f30a6215a49a280e108ce501a481c46517164b8232fc02d12060454803880b0b124b7c32f8d1e969f0c8c706428f851e3a725a6c357292a08da5a5ce611b3a1d848934b47856e04a47304b2790960ada0f5c29303d51ea636989fd13c6283c79683bb0f512c7e15e855483f32abc1b981f9136924962a089251891))) (q (q (ReplayFast.packedGroup 6 0x5a414a880b1b360bcc8a180790576140a14ad00b199619a20cbc8450f86162c3f483cf05d6126c4b282910f1a20cc316862f005a065c14a85a722660b3c1a88359227e0e2c97f80070a3e1a04179c4750b250a56175849b12ca1e340fa8b37079e1db452589fd1412278ca9f86da832f07d41e782eb0936259414882951066280442287c30b161fa45e685a7059e0d441c482f30716233c0cb8d7083eb162c5e686ff166e0bac24d89650f1a3a943b68a4b005a16ac0d281f50a461ec42048edf12ea1b7a0fac5ab149607d4a698a1483eb16ac422858b179a1bfc175849b12ca1e347528a4b03ea1cf40f693f88b572cdc4f5450d834a27aa1e7c8450b161cb43e1903305d6126c4b2878d1d4a1db45e6906f0dfe0f3c3f7889907ae496c281d14511210f3e175849b12ca1e342c588450f861cb48198a4b1402293452889eb160a0f3a24dc2eb0b1621143e1849b0fd2330c41c94690a3a48ba24dc2eb0b56162c4228cc325ce16ac17582970a1a1e4c2c58bcd0dfe2cdc4228cc30f861fa4525802d10220f740ff8b53245e3a941928b0b0e7a104428e85030cee02e46cd860109364bbc8ad84470f820aec5f9450d8b162f3437f8b37108a330c3e187e90b560bac525865d065e4e441ee8ea50a3a140c286867709aa02e42e289490936111c4b593688cbb21142c58cc305d64b9c2d54165946629d44fb868502c916ae4228e9c891b0a5ca4643d7805a102447f8a5085d70f5c42287c30b161fa418c8bcd20660f6c50a871b0b720bac3b58a3314ea27dc1d785aa85d7162c1eb8bcd0e3629343e1884507b6162c5e687e906321c6c1d6955c832f197424685730ad20bac3dd81970c7116ae2d5910c89df1d448c243d7908a1f0c27783db10222cdc5b1876b26162aa401583d7086a17f420887a096c72cdc42287c307b6285452589eb16c628021edc837106a0f6c4b24b63960a29425a9c5fd108a0e4447f87c30b161fa416c8b41a5be15cc05786688f27019c422858b0f8640cc0738965106a05c43c9457985a215e23fec7410ff92cde2c5872717992c6e08a89ff22be280a57fc79113f92bde48c8c9095df0c5c0834acd8bae3842565d15d0fed24562eb8dfe81f30ddc40b91b7139203e448a415b858e056a1ffc2c507fd060e3e2807f08121f0c3dc8b8112fa1fd43f9835b01fe1e043468b571d1a0b1415e8733044e09140c18a150986221c1be88dd07d208bc13683e4958f1f145264aa38f6e4442549c71f04c1055e090815695231f345c1919a94630af48424a23849e45aa50bc623077e20624f0c2bd20c1249602f89248b1f163c44649df8b022df2277c84521d5131e2778b9b07ee2a941ba8881098e391a4e8c3b9028a0fd24e7c83f12b71614661494b863e26620e1c185038525262c78c069283118ca51852117a61b4400f8a30927b2144495c6331635240e34c800a91ff21143e189568903212c2fe85810f6e15a44058481100d05fe2c8817e91c716243f54831833e20c447148899716303a331c66311111d563aa836f034e3f8455a48db8efe0ef61de88169177187c0908652910b0b0c02c82e490631eb43d88ee09007259441c47e78ede2d5a3c2c7370e721dd43b98f888ef3212454a406f8b0615b403780688ed720fc705472f8c721f022dbc4090b6d084640882108df70fa42e046eb8d0a1de236dc6850e5d06de09c81b68d8b1c3454844d18d1a1342055c0ab15010f0e6f78e6e870b14c41e141d38bfa0e12072c70103a501be2998b36801701bc005406980d2002a020c04100150136026800a8087010c005403f807e002a024c0490015001e00380e4800b00140724091800a0242306ca3f14261dbc30646c393da1a462e889e88ce30dec51446618b8e2d022ffc0730bfe304a1a2c42f0689197e4f692f714b1196e78e8a7c8c77293438489ea8c572b241ac4627875e2dfa2e0ca510b7329344a58a148b6f29445238a37189a374a2d9ca431472284c4e98a2516fe28ea2b2ca53149a1ddc40b89c1138a2e044c5855d0e1219c47d88a2922be28922aec9f713d2457c4f64537943a29644f989db145e298c153869081d30c5420388cd0aba15942d785370ba227b438480e88a6f404c29b40e993da285c514877701d116be9a68a3e8acb1fcc60089bb03e621d43bb8a1d23fa27ca144c4210512106a2aeca75211e332457f45438e1227b208dc94311d6156408d87d681bb427406e8b328a7300b429c825f84be3c9229cc02d27b5035e06b800a8a6f284c5228ad7147e0b14883452f82ce466227dc57f0ad113b62bb8b6489a71ec42bb855289630e5c5ed8809022654c45c5826709c61dac895860a88fb1eb43f985430d590ffe388927887f34734271880885130a2485b43e380ea473418991b9254a36721f0c5cb12550bb6276911685a70d8c59f425f9ee2215a0fac2bd034a07d20f2c32103c909263e2836483cb16440f242418f8a464a0f2c71b0fd9072e5ea82e0827f04fc58b418f9232248446b888b10ba0064120861b0a5a3d42097c531257615a42b6934508be1bea083c075025d038e01680b10096552206ec31f10ad02c602d85850161034e3de8d6b25e902c638e87c50fca012c016909d063e215c058805b022e01ec298847b24f617a479d94c10b8102c602d909d063e012c38e87c50fca14c401680d301c6) (ReplayFast.packedGroup 6 0xfec18091430bfa1d8a05cc7b90172332c004845708aa237c1fd9143060102e687580b908e2297c61640b98a3e1d8c495807f243e184200ec58b003a005417584d5004e088200ec58b198600740b280b905e703743b140b98b161fb405c86770d023cd41a440b982ca162c3f6954f0b1e1ee400e8ccb1b3617b42fe89b104ba10243d083e500520094110863d017219fa00ec58b0fda059400e838b0cee19fc2e28f350946128421990eb0fca1ed426c954f05e617f46078c2c85e70d94179438b8b161fb41758015226602e43408cc30716163c0f6921d142a1e441c4438b82ca162c17985c50fca0d961c5921c85d7162c1a4401d8b161fb40b2801d0946005489980b90d02171430090eb05d60bcc197838b243a0d948dd401d803a162c3f684df269219dc6b880b9069339cc110c58b21d6453a0c2c029004a18f20c1ca37148e27ac2e8855481bb037429e8221030603741108a53030a14f43908f711d9201fc2a08a551cf212120c2ca5301ba14f411081f906920f9c8118741030a045450a926f15fd0f9e03f83cf0a8629621a4d5450f8a263403f8185940616ac51441838b22297403f81150f8a408c8f3943a81bb294c0fc85910e4203741a48ec9030628cc32d8a4304461e642318817141a0c8c4e489f705e621d4757931d030a30a478d8f6507cd060e39080dd06923b2452981830f320c8c2c887211d921d0452981f90a72289c2d5c3bb16e24eb229cc4630446294c0fc872113fa0e249378eaf263a06146148f1b07cf285436e87bf11e6481a0c1c1f9144a1d041dd926f102e28544e08b81155a2c6c61f8183158d0d261fb8a3a81bb294c0fc863f07ee037452183e7147108865298525069218fc30c85c70442097c242887914e912163a08cfc86931494529834914a2174467b89af090a14e45638b2d140114e62c891e7092e0e2a242ca530b221f147b891e7140227ac58f8a268693294c3908c3f20460c6c4c68ac5090a299c7648348890b174467b8ac7071626d44288cc527e227ba110c1f90c32088450683e78e820f82110c63f187e408c4c68be5138627046628b8120d208844fb8709273503762c887cb00fe045481180dd0a710a660258a470532213452482838b8e294c30c852503f220544e189c1139224042d185a110ea23ac15e88930e620a0c15e8a27054e12144a78c6712a10a660f7804b07ce29542928f250532298a1f3ca5303de012c2d581ef158a3c9415e832107ce197a2d5ca5303f218642c88b330af32054263c9c3198a120631d86de87ef18cc49583f7092e215a0c7c18f192110d62fe884b09022a8c804843488e317f44258aa3072218a4270900a88830c6471643f792561e6442b8315063e00542d341f98ee206340b28a5283971dc40c6816527c605c453e418da7c61f143b886710eda294c524802d148e06345288d830f5220fc7928615155216144ea828d082228dc014887f257e171c34f81e7213e32ac455418d8ee2294c9f186710eda06340168a47153e211c3c98a1512b602ac5008a371ee241944ea418d94921dc4529802d148e172c3a087730eea4f8c3e286710eda289c1fb89eb0396110450a8877031a1bd495f869f0d3a00ac1ee83c2831b1f140f3818d0d3e1bca0c6c46f191611c44f582a7005a291c2e5874103ce00ac0b9818d02322a94447891b1dc607e429e818514963a0c6f486370fba26bc50a8c9111c24e442d5835883f300b42bc41cb944e0fdc4f582a714921dc4529802d148e172c3a087ef27c61f143b68a0106e607e415e83ef0c6e292c0e583ad142a1a5c8f6819910ee2c3c8ab43f78ee24f8c3e29263144e2924529802d148e172c3a087ef0f8a27540a883f71932104451b8fe926da35f44da89b9137616dc2238d7912c221d402e8d330cb20e0c525879f0f36186c26343f7949200b452385cb0f8a28049d689b91376258443a83f6830b1f140c291ec90ef00a4012828d1fb906162c2931d08c618e40c28c28908b1a5c7f748338642238a1ccc7bd0d3e1a74005839890071d0422047a9907e1f9232ac19922090fde3b6837302a24c141fb83ad0f3e20f430a86548f270c54478476b862a2662361c69d0d3e002a16cc58110961fa42fe82d907222d044ab40e19b3a332c13180e0820f160481940c58636162406281068ce31c6c9f1465d94d231b4558462f8e2a3ac2316c771228d16e61898c328b5f1f1c4248d27100516ae06385a4891f285c44587871f890c0e18181c1172615bc17e845d19150c0e17f848f0605169e23187210b0a128c24f84ff1281164e3be86211dad159e3b894788a372b24118448f8f7a123c64545039b3a0e7428145118d36240a281c6071b3a2e2c0e0850306021ef4645845d0d9d140e6ce81c10c0e2e2c2b3850289372d2c167849b1b3a17cc3ff81c10a220c04281c6cf15ea240a24dc2cf0cc647745c5875f00ee146ca1789470f810f5e5708ad2871328244f188110e120e221e7d0d327ae0e2c36186710b5e0a9c68c89731add0e2e43b8f730776512461343898f522822179c65b1b210bae50a88cd28761e44a2b8ff682cb162c0b2872117990a569f1920c83eb25f42cc8d64832f001c564416583ea28040cb8a15108a1f0c2c587e9179a1bfc59b83cf05d6126c4b2878d1d4a18b4317876d1496169c89985b907ae059447f86290872)) (q (ReplayFast.packedGroup 6 0x218c5a4832f0702294420b8017075a206442a4017a5ae26745a4899f12022e0400b428584da037c25e8091008a0b6c1f485c50bf64b5c4cf899d10c62e044808b49065e294400bc01701e31c4c4f5401794a61fcc51b8e11148e4b1c70b80f1002e3f0a136c84f07cd037e2c68065093a0244022831325ae267c5c0886317ee28dc5238a51230e292a048c63f008a4b5c4ce8b49156e02441428a530d424212048c16707a2163413680450c7e02440328ee901be00ac28e867925ae267c5c0831317ee29442e2840481bf019408c8285059e037a142d2d7133a285455b8b490b2a0b14529903b078a4262136c3d102ce1634048863f008a294c1898065050a09b496b899d156e2d242ca8a15058a0f14842909881a30ce419f80f101a10f4630a80451d76294a142c3d122920a1420b449d89324e521f3c397008a0c4c0b3849c827b14942e384ec8123147c2f586788093059c03a939507ce0e4c09e87491f960244024442799161efc2c38426893b2024210c42104c6261224ccc8b0f7e109e03a8d24816b115c34c871708de30e424c80b5093906f679f81bd1b39088603f858110960882179c69b0d320bca092c2c726dd005e31086230f9e267c5c0915f2162094c2e8852512022d6c4478aa5123a049400b80fb01e2155c2d28427189e1142092c8ad0a4a24045ad81248b1f28dc2e38a48885b1e04105842d193d159637f86c91505157601283e48aab20ac52545438ea2298229cc5e31cf914de64c94ca802321f400844eb907e2dd226fc69f05e51366281857108ca11748059342838f21040e3866a89ab1c940df82fb0f7a545a267c3870f724854084c1091011131626291fb036218e2262c07523f606ec7e544b186222252250c021119e2eb223dc7c7109216bc23d878b24ed11ee41b8b29106910ae2e88a3c84a30944981842a827f21fc09f4475863e38b2219c4091d1910ae3548fa2885310a4215442f803e006c30841259102131426681250aad103e22a91bd0add10369718f5d2879037e06f8ad487f7145430b8650839f073c18643e78b0e16e21e9c09b0ad10f3e36494d70ed1098638b8260874b01dc5c5438b884a3e2c75143658cc6118c28185710a2201dc5c58b97101d0d2630d8660868b1a2c165898e8607104413942f78a2a1dcc36242f58d0e221c44188dd10ca109c8a387390eea08ba179c0690add0996132811100410bae38d9548843b1dc4080c1011495028e5298771017200ec5298a5101460a6410e8a26853309bc40b421d938227145c0898b14961d446d6855c8147294c5288115142a101ca3c89c113922e0443a8a2709de0d8c711403b81720c5401d858b10a2358481991372a9100ee52980b901461c6c03f8299043a1b04aa58f430dfe4fe467e8a6f14ba29d41a2814b0076270a10ed54b043a1864217830514b10a661cb884d04b310e405040a394a61dc405c82590532045450a8a51014649ca14cca5301724fe43b88e7b0d8233fc5284259862a234442691368173294c390801d03da02e414c82eb04b239ec360848514a109662c5825885d707b405c831505321c8489e801d14a61dc434b8d6123d21b0473d8635102a11e44e081e915f50a6639080b903da0c5489e801d14a61dc403f81150d2e35848f48a150c6a11e40f48a511eae199a05cc1ed053201fc08a80b914290a6600e81ed14a60a645288d610d821dc473d91888533280420482bd13d60a4e8298a4c817303b405c90ea83db0074529877103da045450a8f77156107b600e8a5114a61dc451b826f102e27045c09165148d043e28f846109450076529804b0ee2007408781ed05260a0e5248abd146d07b600e81ed050628dc4f7829914090a0e025810f03da28dc5008a47050627aa149ce7b26da0e9440a410f852600740258a53109a378c40283870bde1d845c583ad07a20f4c2e2810f0ee239ec40f802b130a270c4e38321128633144b0936d149219442898a372682111c7628480852707b450a80ed003b1c844258fbb003907b602580670bce1c840f687b50d2e234452f8a530ee22854a3c8537138633146138e7b0a0107b6390821712de0e7c0f686cd08ae322c17d830100d651b440587d914e507b6390821712de0e7c1498a5f00ce179c0f64293862a234442684b11d1507b65298771080e4db46a38a49138a271c4e4898b12c221d451b8a2703da171c32782a713d907b673d83828307060c41541eb995a322a0c1cb03136903a603a830281732144076401d8b16007428f80b921d61f943da818303da18a41108c0f01d1060e2c587e50f6e1ed4875801d0a3e1fb40b2818300fe24ac93d847b08aa01445298b0128c207ac0ac838883d721bc17a82f7001600847638c7903d6375a0c1c16514a629440b290eb03060e24149863b079d0a4e0b2858b044655220c1c16521d6060c49595488307289c15e818281bb0d4420783e505261bd205cc0b90b16553c00e851f02ca43ac3f2921d01ba0bcc3dc8165044203a496f8ea50ece10d41c4825d0812103427593dc8443401c03f40e9886a10243d040dd82ca03741c48b271e9102e639e801d0a3e162c3f68165017243ac3f284cf0f7251c43b1892b00fe1da4074856504ba09a442f40b99996005400e851d0b1643ac3f284cf0f6a1ee405c849f08ea0884a6b89b1297108860048ccb11be) (ReplayFast.packedGroup 6 0x1c8c18c82250d6d0a361679058836f00a4012828c832f1dd44a840d5805a03541a38351036e065a2dcc7c70f1a47b22d7d2050ae108ae115822912a10d2e18f834a8aaf289c52889eb0826200a27fc6150b7e39ea24fc463093e128c27f9173201a4a6229fc03b124d03a62c4831b01d10f5e1eb93f0828300ec2c291e3084e050225ec4630f323d64390900d0ae614d425e452f807605944cd883f09b648bc55441bd8e4a181c5c581bc8a4f18e42b8451d88be43c20cac1950c711436168869f0f811406005856c81d301d40748e9f0c7113c6426832489db0e5c82044db80760a3401594391d39133e2b9856f1b3a2bd431c44cd80ea0c5c95c950c89931a7468e443b88762a92261c70f135512fe4978aa4897b02cc00a421588c6138c26d82151e7d10b63dd89630c710f460df87251e7d09c64458fb6814b0294367426d966a20243028b6084171c1c105868d0eee460c40a89c3138233144be86d709e23592105c7070eee082c1388be504da25fc4c0897d175226dc4c387cd0fe61e8c32383d084db1c1c1368bb102562a943bb8d6516ae350c3fa87f301fe0914261888084e31c1c4e189c1138a2ea45c0897d13161f343f98d650f46130c325851884171c1c1368777126e3b5c3468923111604ac105842d08d509b6346877704e227146a38eeb04f209b468c42718eee262c4bc87a504e23232206d4970819127634c869b0ce511c629a8f0488a306c4258432795da29aa144c05104130a2451340bf817e02f41048326886b161c2b944298ef64a521c9c74f0e9a3172136d4d5130d035642183d5099d00ee13680d50076104c528886d0f86294c136803b0f8a293473d945e86472e043608cf6831b0fdc05c40d581aa0af41628a150297019c50040d58f8609b401d8e7b14a61f140a581af1386250c47b80d50812224c0c6816e850b294c73d81af138623dc4a1816f94a629245238a4d146e289c5009003077631ac7e089d5010227ac191816e831b019c50a826d0f8600ec73d8a530f8a1ee43da8a27149a14043428f0f149503563e2818d149a00ec3dc87b70c6603520c6c14b0f8609b401d8e7b14a61f140d789c3031a224c3198ea4831b06bc4e48875138e25844e188f711d627045008a49148e2934513868f0a5a0eec8f88c6b0eee0764855885d10ce228c0af8c5d0a2e17245e08e59029202220afc3711f65052e3e1826d007639ec52987c5109a0a140af933f08120e4c0fc881f13862704662897d148e29345258c2b0d1e14b46e5814b283e217457b415f850a00ec0c6815e850b21343e18a53075a0f142678a1482bf1f0c136803b1cf6294c3e2926b103e270c4a18429050a29245238ea52006057c50044298f8a10a475244339bd628fa214c84d0f8a4ec41c9c393073718146ce8b610ec22022142c84d050a25144ea43938736201a0afc84d062a2c845ed815f17150a163e28ea4807709b43e2828508120e4c2148c2503f23a94256803b112225e4240403b850a0e4c25687c300764c5a217c50d0fad10a621481ef050a1f0c3e280b92a9110a61c984ad13d510861638ea287cf12b4051427584ea23dc29f43938f86294c13787c3050a1f143dc87b507260f9c0518f0f2a910f9e1c98ac7050a1f0c5298777102e27045c083e7057a496c506874116350f9e3e18a530eee205c4e0826d08650e4e3e18a53158e09b4142840907261ddc1f38817164e348c4e043e787261f0c5298ac704da0a143e28777102e270c2048ea526a50e4e3e18a5304da0a1420487c514be019c50a8ea5058a224c4e18ef4870b29ac51689f11f82281a144ca5102b22802142c7c30f8a18cc1429548830f1edc467818700410a163198471086909b63e187c5009601fc319954881ab03542c2839d201636745d640d58b0a0352130d2cb0b5904e609c850e84b300b41cb884304b1073e162852504e5058601493bf0d7102461cb89850842209a00bc0450626005c0168091039e0e5c1368843014220240b08420839f005c04881cf0f962a043e8802d04c21f2c54087d1133e2e0401686c108120b6c1f48a51146e291c5248b6521623fa407d83fd258d098637882c5133e2e0436087cb1502102452887f31f320db43ab8a370032248413041cf8122011418981670b1a212496b81cf133e0d6c0328b810a3e1de42e294ee839f00b44c282890842106c217949d12ca19ea06fc7cb097e1f4a024cfc91495005e02480170b0e0e141c9849c802f005c02283130126294c06f94330f962a043e8899f170228dc0e782c5050a0d6c1c087f714410a163e8899f16b62b740e7ca490fa226745a48ab7207642144d38961133e3cac445888f154a246445089eb14a24804130852904aa02240e7426196b615443538429099a114206fc0450092005c96b899d156e2d244cf897d072e294c13080df0b8a203439e828514910f462648518850b1dc45f2864301e237d2130c5950f5a1ec45249085207641243b88d471dea28dc43583ad142a149c49a9149044e31a206fc0170092011496b899f06261f2c06f8051183e0aec48b86870d1a292c526826103d5037e3e58a8116ca28da048c58700ea1274032845f013615ba024c017008a4b5c73d8cd714a5005e02281670b1a024413680df003e12f428f82850a5e18540c282b3002e1264024401786260b6c1f492d7133a))))) (q (q (q (ReplayFast.packedGroup 6 0x8e419087e30b6108e60168a530c2a14c44f58a4d0f02075c0d68799149505363de814c835b1a3476e87051ffd02c60588a4a8307285440880ec81630c145268751102239ec01a8615016227ac0c18a15022a14c40d68a011da6259c4b68afd136e18b49f987f2835b0c541cc864083070c1452688111cf602c43f780ed01461dac01a410591b22a9201ac035005e27ac5238a2703f21d040828a4b1b5a1a1c4c38b8112fa46943f94105806a1fbc2098741144e00bc4f582a7006a07e4523803b19ee26dc4dd898b10ea1e9c524861b0c9204145008c3f13aa1cac7f38375173639aa082c2a710f500be0c18035148e292430b861b0fde104c017810514962934513803b03f21d046e989b5136e250c47589811aca129c2cd926313aa08e450081bf035908e60a8887b21ba438a0d6c72300760c64220913d193213541a38a370922241c99786cc83071d0401a802f020a07e45238a490c2e186c3f78413149a289c3f981ef007626dc4dd898110ea35945ab8177094e090c0d59263117a23044ea888b110e054414f827906ee0fca082c02f149a00d45238a270d0a041450087510e022abc1b989b5136e08e46bc898b173e46040cf8a490c36223c771840a820b0b6c01a8a471492185c30d8751005e293451387010d461fbc09689b7131610a444788bf136a33140c181ef27c6372c0d6402f805e08940828a4a844b06fc1124105806a291c186859b0b2e1c7401d802f063207e451386a30e8e313c1e989b5142a250c167810505f60bfc483843f993228da082c0351cf61d1c523868703f20c342cb8c4f136e260439a8227137225844da8d79144e1a8c1e98a150fde1d8c252871d007600bc5ac8575063206640d881bb0d66111c082913f1932498c304843f0a26139221fca491ab62752082c2cf26ce041417e430d805e00d473d81f9148e289c3f7830d036206ec0df8a4b27f20f4c3438a15065221dc167835b1c5643e45a6810586a2041401f83dd000d0c360178319006a07e45238a270fde089452593f907a61a1c50a8329059e31ea112c71d00762d641128491185106b60d481ad06ea090c96d402f83f21c7436981ef144e28043a08373275a26d44db88eb11ee260490591a3057a10fc8a387330e6e2314349869504860c340d5802f10ba22f221fc199006a07e45238a270fde12a42cb84ab12f61a0c3438695149630a4365921f09c2008411f81ab117a21740178fe4866701640308abe806b00d43f782eb805a215a0a6c699292e48e201ac03505d60ccc01681f90e82053451342eb94a607e41758a150e8249bc5134333805a291c36981f905d628543a08a27075e0cca210c7df14910cce8c283330c6e26d44db859d019a0a9c14f88f713021cdc399822d0d2631c41f543d386c6292c34383330b3a0ca2175c741006a289c01d82eb16620452175c6151cf607e4147814d9492291c01d87ef0b96186c526868d07a61a8c3f28575125628dc20485b705d6053492c8033094e12ac21043d3949a00ec5258c2b0db6015c4f58b75146d0bae51b84091af900d61e98e7b0c2a00d473d81150fde0bac3f783f687a7289c1e987ef0e361c9c37d43d3807618541478a4d106a1db43a087210e4e292c1d0c6db13d500d638d803485e70e5c01c880c855b13d45274187900217f40888269004219a426e8677026613842b485330c72061c15692ff239a4812156c67702660444010877900ea02b41d086fd07b62c2472b42ab899615a211ec0490bfa15d41e98447047a0a6e024809b0dc509ae26780510f76157c367880d03320d6c8da87ce843318146ce85f325be26f414541358f7615b2072c2dd1835030e4c7899d153101263e58e3b14fe2a042ba809b018628048a98499002e01d42b785c5144e111c231845f149604d4528807113d64f04024899f03322e04a178c8880e3004c18b807115dd0126525871101ca012209aca4b013601d42b7844720160c04785819913d64f0438880e5933e2ecc74186b081870394061412d94a2292caa4882b0fc1039622382bd055608f2061ca49057a0aac525809b0f9615bc028813501860864135871f152629345238a9b133e26945d988e9131625e496090ed01ca25f44808bb314961f2c07e873f025909ae00982ad243610fc26f91728433026c37f8703055a293421f84de81870af41558a4b013615bc0288135002615a406184a3243619d209ac9eb0e22069424440c38dfe026c2b780510ad2292415e82ab14961f2c3e78b25133e26945d98b8111d224044be898b12f243b41728199034e06944f5871f1526293452380e5105629446ce80c30e7a490c096c6eb1db6063a061c71f00260d6c16d846d1012030c5648041142a52fc61140c38e3e293400986ff29560bcc13582190536030c8218354818704b409a80c288db29341ad87c10f9220244128843144e0d7450a835105e7089c39f87e68557026c2318a850ade38bc2e2805105e64a6439289eb1366267c5c088e905562b6c17242ab971651ca0c7c76f1aca2d5c6d3818f0f490a6e14d82ab005611b486d8e3c814320246d480a08273211c0b2803b1566533409c8a9e8c77069458a46358ea20a9c86243e7820e0f9a319c85712b518a63be8aa48c4700ec64c46218076498a300d4d70d92128c61c87688bd71c842c2849e8bcf26449334347837e) (q (ReplayFast.packedGroup 6 0x1d443b8926e818f015c0b280ef027228545c289c1018d04e63f7853d00ae05942c580a301de214425681e705ce2852077c0570b16059429e87ef022a028c0778851095a04e40db81e782ca43aca6541b7948e17440db89b5080906de4758a4b085e275209cc05701de21442c5803b1d1d03be3f7853d00ae05942c580a3022a291c2e888fb135e2d24063ca5303f20a62051c03b16ee028a02dc1f9196a101202bca4900b600b452380b100ae28542ed853d01de031c9b68a27070633d494340c781de1fbc0638057007616448f385c081df03bc02d8793149200b452380c70e4206da02bc0ef00b604e4058802d149200ec02b8c3f0a7a176c3f781e70646257202bc1f9018e016c0168a471492176c01d8405136a331402b859123ce120202bc5db080a26e44b0853d26da29345138a4b06921c0402b41b7949a292c75281b683cf14f49b6838283cb272c31389e6836f14942ed882b0ea21c045c0925912d60b24225876f061903be063805b005a291c2928a490fde03bc500812d1d4a462a077ca01057a031c52680ef00b600b452385251492176c1658d7b144d03be50089d5018e016c0168a470a4a29242ed87b31499031e063805b1a2e06dc077853d005a291c5248fe9136a250c10e41b780b606dc38d8792836f031c077853d26da02c452485db03c9031e02d8715018e1e4c077853d26da02c40168a470a4a29242ed81b7088e15444a189b520d106de3f786970a7a4db42ed81e9072a1fca063c1e70a7a016c38a80ef036e00549b680b1005a291c2928a490bb6280410e893f16b6250c470895d136a168c32890b11a2a031c289835b142a022c3b2851a843b2b3c50041e7836e03bc02d802d0fde108451341b781de14f49b6805b005a291c0db834b044a289c500892513a906de02d871d01de14f49b680b11492176c0db879303cb0e5420241b780b603bc29e936d016200b452385251492176c0db8a27275610144da89b9128623ac4b085530aa2334c4e684b5241506de84f805a81df016c0db803b24c603ba0dbc84703c903be0fc902301de1a5caa140ef80b61c6c077802d0a7a00ec3f781b70f161e3401581e70ac611bc1e1821c83cf016c3f7853d005a34b4233821c836f00b40db86f503ce47ac901421d8aae2852077c05b005a14f401d8f25108e20a4811926303f203bc8f6954281df2a1c9934031806203bc067410183f2040202dc05b14a602c410e405b80b614f405c421d9492176c10e411b9702101202dc11b0a7a016c08d8a4914a6291c30c8be513822e042aa41478c3227344fe841519a5046e01d95450fde292408d885716de2804513909313a9046e01d95450e4e292452987ef031a0c7c2ba80b10236294c2ed848482371a5c032811b1401019626a8d3308c2019208dcb0d13aa0af42ed811b1656257c4e18baf06f20a040a342cb8076125a114c35b023d08864f59257149907fe4f581a516aa3b4a0f9cafd131e1ccc39a82cb0956129c1148abe83a305945298a51109600ec0b8858b111a1fa4390872707e62524190838502ca294c1108389088200ec44686ff148e07fc0f98a2f057a07420ffc1650442294c3c88a1503fe07e4205873d114911060b2822114a600ec4f389f113e60eec15e86850eee1e4440b897713860b64572889287e7091c52841d18e7e3b4c69789670a5614b458e8afd1796074426886e6848f059452983f3048e0eb440294ba848f0fcc123803b0b16223439389ea848f05c42c5822100762234390872701b6102c1238e0507ad091e0b8858b0442059401d888d0e421c9c42587e901b6102c0fc86ff14a60f5c0eb925b253e201430a8246881729ac4f98a09057a06947698d2f12e2148c5738b6b15b21bb21f9c16502e2212c01d858b0fd22234393832500ce557a1e9ca2f13ce0b141eb43c78d0a2de21b4ca1705022a921a3c31f007616145eb418d8e420d1c01d847503190d1e01d90268653161425e430d8e0225d44c38bcb1b961bac37343058e021a1448b88911e6e22cc5f98975130e26045f08425116a372c37582a5031d0b46784841a853f2e6c4454239801211cc3e3932c836f06dc41e883b0076216a0a6c2d1231902c63f7814d016208e473d829f140202e401d800f0e2a401434b8115108a3c3c699921f1916116c3098bea853f053411c8e7b022a28547678a52847302c40a68035007618540168847299a150451b8a1519ee26d4475829f14020da415f8c4704720c844ea429f806a211c058803b0e422dea058c74103f2053401a803b0fde1d8c0588a53005a211c52385410c1228dc5258cf70d0e26d44db8d791286260439984a5053e0c545da8b7b0aea1bfc9a090af09f21abc22380510a2606642729452853f00d401d86150162294c42394cd142a00b45258687029a150467b89af082253dc500414d8fde053452983f7016105360a680350b0a2baa0a6ca01006a00ec30a814d1cf6211ca668a15057e0da4523829f1a2e292c34381f90652165c4bd429f806a053473d8847125508e601a803b0c2a211ca668a15069627ac5c28975048206b69f88a4c829b00d401d814d063e264c071414d805a294c29880ed142a0534058846700761a5c38a83c6829b27ac500802d01da285415e80350a62294c01d8615149a1e040eb8c75075a06b45259209029a1cbc564845d1d7a) (ReplayFast.packedGroup 6 0x2e34166410b808a01c62c380710999040e0df8225075102fe02487d081770ee455240b592ca216a03ed1c9058e0c22023d1c903b9010e22586ab024a263a020c0530e2e1a5c01687c70082485c1ec83dd008e2a2c0df8fef14e6118422b8c8b0f82010c180900b04d2487c1d3404780a61a5c38b8041242e0f741ec83ad24b601f405a8165149e28dc5008a15144e011c4ea40b580a6556203ec7170d2e010490b83dd07b204c409d878b075a02d403e80bb0f8e004c1ee8697016e06cc7eb87c080fb1f1caa287170d2e485c1ec802d027e20a409d8131002602fc0298a8107ba1e2c14b936500fa1bbc0ef82b50d9502fe02987170d2e50442c6810f017a044c4448610816b004c01680530e2e34b405d8043086e10f404580b51f9e163429040bb8f8e5514009925b0e2e02f42ba807d185211e43fc81cd1676293a03ec1990206267c4748a151402318451340418d2e1c5c3e3813f005a20441d6805326521bcc0c992e5082207340f0846f027604c41ec83dd00821efc021906d017e01f4aa28013017502fe02987170d2e2a2c0df8fef07523c3c223847708f20c0446a8801199628dc33c86c10aa224fc55b83ea80831f1c38b86970de611bc1d587c726521c5c34b86f303264b9409d813107b2014c03e80130f8e551423781e10e2e1a5c3e08041017702ec05f820108f230a203ec3dd07b21f1c09f83ad00fa412caac407d87b20f7401683ad00fa0594a328a3714a2496ca78827526ae1f444cf8b81170a42c4501407d8b6601f4056c05714a101f69b682b90d821ba413a8c5b1401014e056839508c634cc38b869700fa4a642c385850aea4cdc6148199040a2f4c39e912b08e2014479d810b024e01b4564851b29ea014c27f8a5302c20d4c1ad818914f2326c506418997ce1fd20b0c7170d2e01f494c858508c602b4699820517a644ac2388395024e01b4029810b29ea53f499b851b14a6161c79d84ff0aea1cf41d68819138627045d48b8114a21fcc3e88e74824f042c38b869700fa4a642c38463015a34cc5e98205225611c479d8395185211bc68e91bd03ce062409382031b4214241aa87f911e5042e08583ad015a118c69983950e2e1a5c5e98205225611c47eb807d2532161c79d93370e7a1f043e3912f031201b401094f500a6447c27f8161130629420c4c0ad0e2e118c614846f03ce080c37b410b815a118c69983950e2e1a5c5e98205225611c47eb810a830b106c106841c82171c5c34b807d2532161c23180ad1a662f4c102912b08e23cec1ca8585266e30a40cc873d0f821f1c085802129ea014c88f8184821702b438b869717a6118c102912b08e20e5403e92990b0a4cdc614921f024e01b4085880b03ce2164109820f082d0616528823b030905869e689ae824f044466584708167185473d92bb024d02b638b869700fa4a642c3801508c608146148bd303ce02b45c58d9d0ae201b40c491f30e2e1a5c03e92990b0a2f4c0568b8b08c608146ce857100ee1d7c2c3801503ce15d499b8c290332058450088591cc2496c059416180ee0cac03681891322042c1328f3b1b3a0d5c0b0947d096e13fc66c8a4e815b074c05641e780fa4cdc23187170d2e2f4c0458d1d09fa528a0e9c71708c630a40dc807d040a1a5c5e9912b243e15c4a7a8d1d001502b638b869700fa4a642c38463040a2f4c75e912b243e16ba03ec463040a1c5c34b8bd300fa02b42c2809b149d06161c28e7514163dd450f40ada25615ca03ec55b0f6e14d42318717185209ec4c887bf03321a5c5e980ad03ce1d7c19080151e763d7c03e835903a6496c50080b380a24f6c172829b16cd02b62ad80510a6a1c5c2318c2904f6264429887bf0f6e066434b8bd30e7a02b4300801501663df403e83c2815b06140b280ac830b14d43db871704f6156c29886390f7e01f41ef80ad8ab61edc29a8463040a1c5c614827b038647b46d185310c721a5c5e98795243e0f3c0c29205021e02b437043df80a21c5c2318c29132208140e181990d2e2f4c39e85b9243e0f3c9028c39094602b41e189650dc10f0e528838514b629945058de9057a2f44172438580921f44703899f06b62e041a8898280fb156c2af80510a6a118c1028717185209ec0e191ed1b461a5c5e9873d027e2c5c14b8131070a128c33c801503ce1e541ec83dd14a2108c024807c870b04c409b848d0eda264439e851318721484132867b06ae0f7c9ed919f13f20e144f243958d3624120d9c1b30e3249b21c2c79113c50b3631c850083e7245c16681f286f339944b2436381ce14ba1a6c0150bd50c8e3f781d10b4e161423185030cc615a2190c99909e2256a0c7cd6509a212ac0c741db83b60edc18442e78e0e367a165c75710390a063ac91ef0fe909d64ee8a1f1482296c8328a0a844b1274997421d877608743228bf8843b270c4e48ba910ea1f4432683f083d30af47e941e7971601cc26741b7934e25844ce8b4911750566513816514a61dc42d541398776056413a80510a4615b2077c057146d031e5138a4b13d60d8c31a40a3915a033a02bc7ef0a7a015c0b28a530b16031c0c680a301de291c08a8a150ee20a644e08b85140103be01d805702ca1fbc29e80c70b1602e40c680a324c628044ea85d100be0d3451340c78fde14f402b81650b16028c0778a1514a604e40638a0713fa))) (q (q (ReplayFast.packedGroup 6 0x28dc18f8fb8819f00740e88165019e1fbcaa440cf83a202640ac893d03a2015c00e8099057a04542048af28133016c5138099140207443f7816500760f9a050c05b144d026602d8a270296019c04c8dc3014206fc06e80e3148d028618a803b01421fac00e8a510162019c37f81f914a62f948d789c28143294402b8067003a02842c28f428143019c2c280b88133294402b801d29960fdc4ff4067803a211c1ea853e80b70fa400e805b022a04bc050805714a207440338129020e026439e8807107e0a1204cc0a100ae29440fc805b022a019c0978409003a03a434386a3065e026429784e7262e1c0479b889317e6245c212897f131225d458382a515823fcc46e892908d5028651b805b81d21a8c1f4801d007604bc02d816503a20b64050405b81d21a8c09783e9019e292407481070d4604bc0718701026a291c0fc853d003a1a1c528812d08264bc44da89b7135e016c4b589871af226045f088e12392465c0c74105820a08ba067c03b24c6019c01d80cf16e904d639f80e8825f07e407486a307d204bc9fc80672a8504be0fc8107074203a2083c01d149903a600e8a4d020e03a45298165005a291c00e81f9025e29445258a490e824bc44ba84810e4600742c283290f32118c29a82150c1d04be0b2801d0076019c4cd883f075a2d2c70283d716ea27c2083c0e914a628dc525805714a2019c01d883f07d22d1c39088ed19c504060778a5081d30fa400e8811077603a452881d10096019c9ee89c3128623dc0b7801d01d207441dd8a5127ba272443a89c3198a23dc02588111cf6291c0fc83e90076040415e911718d629345258a490902076c0ec868d02be0ba44ea8e2520fe0544041835b06de31047358c9f19062f02080c067003a0e2450381bd065103a61dd8107138627044e488eb170221d407780e9140231241b981610b8a2c4c7a0813881d304040778d17003a00ec0748c99069904061dd8101020f00749ee410180ae28dc4e08b810fe6171400e8329149503ce6e5818e81bb07e45288d17003a0a5c52940a182b214da04cc05714a2074409485ef022a291c292801d1d4a294c04c82bd165e245c30c89c118be28aa04cc05714a2074409485ef00ce092450240359bd2342c9f8401d803a014c05081f9013200d400e803b06421c6c41995428143028404c8035003a294405885850e3603740168531025e294c12f8467003e006c08080151ebe103c2e2840c81bb00744ad80a114a202c406e884714a6104c08040dd813207e401a954281430074029871b003a07e404c80350076277caa1409981320594529803b003a041c2c080350446289c525826f0cd9026600e876b00ce00743198a4900ce07e40168a4714a200d400e80531a2e4bc44c38a4b13d636b45134035803a00ec64c801d129600744ad801d00a600d40b28a53003a07e414c89c112fa2e042c080a114a201ec68b84050fea17141ad80990d061ef409a8f3b24e20d5a04cc03502ca294c00e81f9053227045c080a114a2345c3fa835b0e3a00ec04c87bf0c7203740f082350151026601a816514a600740fc829913822e040508a51080a17142c082890ad900d605082eb028e280400e807b014229445238d1704f626d447582bd137621d404c89b912c223dc01a8a490826292c51389d51cb20dcc9058df7217608ec0d38e6a813329445238d1704f626e44b089b5006a280447b91cb1492345c52385cb144e27541c1809901e5051e029801c8143007403d803b05b2028402980cf907e294c0fc804b0532270c47b8a4914020af415a89c910ea27044be88eb148e292c15e8a2713aa2c1c31683bb2156057c83f827712a102864ad801d946e015c52881d1003a226441f828f0c2a02845a78a4900ae29440338115144e291c2e385251261028600e8a3700ae294441f889900ce3c9401d83251d21007651b805714a2074408a8147019e21341c3801d0141033e0a38a3700ae29440338115148e149406789fd13ce0af4697801d1459033e51b805714a2051c52981f900ce04545238525065e0eec40b89c30506171c30c80cf13c607b457c4283946e015c528806703a235e40a3801d0885051e5298a3700ae294403381d1022a120c73d8283028d092608a805714a2019c0e88a470b8e18640a3424184920c9412042af81de074211dc11d07722b2a0c0ca250b8e28aa0a3c1150812291c197803b144e033c4ff8a0524c6051a067c2bd17f20abc36a8ccd138627040c088eb1202168c2d08037024610c443288af006208ec06742b5a072289a14bc3e12a9509fe2618a6b0e1227c213dcdd30fea28141b98a2a84eb144407d42658eea4a5211dc37105c503ee2b884d908ca1b1ca2040638476225c019806301f63eca019c033177108ee44e888b1f0a09fc18742258aee2d9426985291d35086628886bf291507f638981fc84271eb43558c10841b01d47854205a1b2113a101c551088e19aa100c85d117a31740d5837105cd034687b80d082fb210c6e887c702f903561c3884307aa48544048d9d0c0a181c12e80d483cf210c1cd81df90864c520e2c381059e0c0417e8311038904863038218813b04841fa4085828a021404e41d3a27e119436781b905f2149a0c4c63926260b320b0c37305da0af49e8413b8cc61b8a098c51f16c1049e8c0862480cb0c4403241258c72) (ReplayFast.packedGroup 6 0x15720c1c38d093505fe18b8a7a82e3007c794416f8d2e0e620b2c39707f105862c385fe82bf210c1f141598afe1b820a5c7252851022e38b808a828f160c3c14103862e040a090c2d5024103c6078805a82831f6c04b41398d2e081a046ce4f011904d67f580aa81734c6405c412f9c6201fa094ca89012d045e22b8fce822b16fc52341078b86291a080c7070db1000e00182ac81fb000ca6c40ef80061592074c00311a9039e0018d7281c7000ca3240dd800633a206dc00301f9033e0019370818f000c71d40c580060cb205cc00314c902d600188588163000c19540ad8006214a055c00314f102860018a808133000c547409780062902046c003141501fe0018a6c80f7298c53a85cb28f5019e48b868f15a614b442e902e80bb29d45378685058a329a02dc003149d015e2e885ac8097111c8e0403b800620dc05a883c806b15ec2a8855300ba4062017c587093d00b6281880a803b1b94525400f85a2107a001c035000600bc007804b0e4e00743188100803b003c017803500961c9c001803b003a05fc4f58a0102ca20442088a37005a291c4ea8a4b1492163c31d401d803a015c528404b8006211c02d804a80af015c046405b9e4e000a025c04b0006007450a82c5007603bc52890cd063e28dc52589d500be07fa025c0030f26280201ac003005e2044007801d00760d2c24b87210f26104492d80ef14a2012c01a8a008097000c30a89eb02fa0a4a01ac003003a1e4c92d816526da28dc408841101de29440ef85c5069600b45238a15149227544f5805f20062d74477893f033606841b388e10b42310c7e1402f801e00bc05c80030076265c080402f801e00bc01a8a51001e03ba01ac003003a28540b88483134603b2017c003007600bc0bf82471d4a01fc73d840914a600747548a14805f294402b8f42801f003c5298003003a00bc6b08999063e0c540c1402f801e294c2c2803b000600d406d802e806b000c0c69548805f007492d8003142a0374110400f8b0a00ec0018847199e2bac396892b12b61f9437f8a0113aa27ac5258a4d03ae025a001ca2700960264001801d142a019c0178a53006a0d741d7800f00762754aac8e25121a2e142758a5080971884007402f801e019c025802f14a22044050404b8006007400780670076498c108403580062802007c00f144e000c500801d142a0d7401a899513d500d6025801d142a00d44868b85139e2942025ca4d003a1b4c03d85c0806b00d4025800e806b003c01a8a51107e000c120805a806b003c0168035148d016e007802d0006019c00e883f0d75012e02d800f005a291c528803580ae289400e8a15075e000c04c80570b9627fc1f789e8801f007450a806701da000e001800f028202b2007c03b000602ac18d8f7d23c63a9404c801d142a01fc523800f00ae1494528883f15a2294a007c0ab00fe291c01d8003063616443f586ff24c63df48f181f90132007450a8a250c1a28f441189e9107e294c30c8f6a8007003c0018721015600ec18c8c9916de13540df807f1c12031a007c00f002a000c05580350646016c0f640358132007450a8a51009600b4523803503c9012e03383f703d9003e055801d142a2bc414a4003815629340078a470006015c52881f90a4a02ac752801d142a00ec16288931386012c5b7883f0ac1012e0078a47000614940558ea5003a2854162889112f2015c52880cf13d5003e05580670076003c0258c990161000e01d843f003a285416280ab1d4a026406289e713e20ebc0fc84c30e7e2b8c0ec83050a5614b4001830d12422ecc4be86ad1922451a062c1d7003a285416280ab01c60ebc60184c303f246cc062873f12ea14ac29688fd12fa451c58384d10b3e0cc419e40e3803a285416280ab01322b4c47a88f9170225e40678a510b96234c1e940cf9d4a1fbc0e5827f18c5031651683c713cd02c600e85c0815b01d42c4831b0076238c03380c5003a109c249900f05fe4aa42b940ab8162038c529883f12b6408c0718a53005a291c033858f082202c441f80ab146e00ec00e81f9019e27ac5138099142a27540a880e7075e136c6ba8119121e24344888913128625f44c589612682154c32c844700ba015428b8d3b149618bc39e80e90d2602b2074c73504561cca071c0cf13d6289c04c80b100ce007450a8811076a408c4ea804b1aea39ec4858b4903f2206a067ca27013202c400e8a1500760b5c08b883f0aea294c81189d50d42033c0258e78819f05445fc89c3138e272447b896110ea41fc32b8f4b17363e3428a843a818f294402b8067003a2854a6f85b28163408c52880570132019c00e8a15146e289c4ea895b10ae00b43138a46815b1a5475140a1809639ea04cc067149101ee369805a80cf0abc00e81650076019c311807b05d2028203dc0670c4600740b2809900f6028620381d1003a53c43f7816514a628545138a0113aa08245c29247012a2ef2033c165003a101c0338a15018e074204cc1d10fde05940ac94ca80cf16040e8816514a6088c02981590711016e00e803b107e0d8a00ec099015a294405880a100b600740fc80670af2294a056c0a100b6026400e804b113220140fc8a531cf60eb4263881e80b7016c5138099019e04a451b85ef0159037601d831f16bd033e02d8347144d026604c803b03a2056402b8851019e)) (q (ReplayFast.packedGroup 6 0xe341ad805b014a289c54b80c714921f444d488751c4a2752052c02d201618141cf839d08be15fc0d0851f024a02ac6b880091002139411c8507004e05a40ac406792d21ad2016c05b005a02948b8806700ea161c213810b23ae066407981951fbe15bc22383a3009252a2079c42700ea0b5440681c90ecd019e033802d22e2029402d813b01e63674302812101fa1ee4645845503060bc426484691856031c3ea89a512f233cc526418383c61f82079c13b101a03cc2b8413b8f7e060c31c40f388be1154136876680cf00b48b880c700ce367411f81950c0a02943f0805b0a7a04ec58e8afd11c206a47528c2b0faa267c4d28bb31316292c5248a270e7e1ab452684290ede03ca0d4c7e10f8e1b0c28691f300160b3c0f182c680cf20340169171018e1cf4052805b02762adc03380c50746292c0d48ea51686066417d82cf26a906a601687e10f8e06a43df82cf19160b1c26b81e38476141c28492a683531b0c02d81e30059019e016917100b602943f0853d03de019c38f820d0f7e322c163829d09ae08ea033c13b156e2c74063873d0fc20b6c7528c2b0faa267c4d4887514962d0c51381a9149a285456082c500cd06a67528c2b0e7a2ecc51386ad156e2bf416d828b075a01f485481a91182247c648941e85171cf48a5822715fa39a2106c6c303c7026c8f9413b818e2ce2016c05b03c601d4213813b041a475c01691df05160844175804914a62cf413a42eb875a452c203428b83c601d4145426d991603f20f1c2eb03c604ec06382110b8a016c3e889a712c209b2182cb3d05ff205430c8a4885d7078c145c2d7027717f42bf813b031215b42b9886908be3282119c2330516029c002426d94920bac136402d816a00b20f1c1e3018e016c3e882f9933a2d2452982ed85b2289a0f1c13b00ee016c17c85fd0afe06240048c8b036a037402d823d05da20340da840704ba078c61587d5133a2d249ee8a5283c7002464586c303c50bb602d85fd23ba03ec2bf818900ee0bb417cc09b03410bb60048c8b04660a2c053800501560aaa033c067192506ee1ee800681fb0c040da80fc8243140c3028d9d024206ea07ec0fd060106ee167942f01fb06ec07e42eb8c32294a174cf6714290b9e0048ff1000e009470180a685b30eec6a340fb874a03ea13acb731491060e18082fd03620312052c5030cc627d407d8275030601dc5c59441101a119405242d7816a202a16ac07508be10d2168c2bd04e50b3630d8aa481770edc05d41118ece00846ce856d0222203215dc2bb10310b1e22a84c885772dcc30a8211015608d425293dd00a63b3215ccc8b174e002a0dec7bf174e18e2098c84f037a2ba40988a94856b17742ec837e8563385c40a8fd5102d0aa63bf862884d3185411a403d82ce163401e41bd909e521440782b11b3506ce35686b50d16093c45841918efe0aa208bc1670ec6213c0ec876709ba06f201ec0131c2a06440d9803d08de045a0fad16d0831064e3c6819283b30ac41349484831f1f348bb8c8f133e26940cf81a7120225f44c58be1031d06f64278d9b0d010406029806d00b6040406387d1134a25e452993d7090104060808c25263d0406036805b002a014c23181010afe063437f8a4d0f9e26944bc898b0d1a1dbc7ed4101949a1dbc54d82db01da294c4ce8b49134a25e44cf897d0d1a2e749ee8b570e660ad409584f3047e04040ec810480db016c0fa81bd08e201b423187250d9a06645458051005e14d43718a01018e2da215ac0b317c901b60fa81bd072a11c434c806d171620341ad872508c61b440cc853504ea014401786e3018e016c64d8a0083eb014c15a81f500b6294c528820b14990ad6392853508c60f4454587bd0a2215c403c94b883eb1f84528805b05720ad498f8a9b0e0e267c0fa85ac8573014c52642b580b6092c500402f8e4a014c009802e84fb171482881fe84a3001c01f41f186a61efc117408783fe4772041cd47139221d429289c102b6270c47b88eb0e861d1415e91f118d6245c76d8f07066616a444082e510ba22e412881f1010e020c13e42af85fa0c040df80c4855b3984404820725bd0a66113828c820b09e408242978d2e1c647094289842a0a2214ac2fd05f60a4ea538284851f129411a4289840e0082142c89b12590a0e5d18aa484ff009443980a684f7161c5d64149829e0524561427790821f1c1bc8838838f1c5c34b81c680cf0c1c54c899f122e14b4292868f135221d44ce8ab717661c0c18481d910ba24640338b190d621d4c227406786120764854806683e7267c0f9899c82130aec92d8387021109be15f88e6830f061c82a426d818e0e0a0f2c13503c903862fe80e08397006c0e541c9803e072207dc66301f5082e3a0820a83371e2c0cd425f908609b20b2c84302c909262ca863c848f165430540058b2a0012003c595000d09062ca8d2c8477165425c42398b2a12ea11ac5bb148d08be2de8a468457525c52340d781ae291a111c5f1148d08862fa8a46842b17e452340d981b2291a108c5f3148d08262598a46840f17dc52341ff8bda291a0fcc5e9148d07b69718a46815714c4523405d80ba02aa0c3c18722e1079681f8fa883a302e4a1a40e18ffe03820e5c269289d025e274809680ff46c403f41a18afe128207dc50301f5066e0148238831b014c24f40a7814e) (ReplayFast.packedGroup 6 0x2be034803713ea2922026c69713ea0e34167887723e642d40a6828510e60134057914a819b28fc094876f07f62b041528adf0c360482063c2c51db625f448088fd02b6245c054835f018e03340658e81066a31043a18784818f1694398833e816f00a401b806913ea163c3f040af83364e4201bca4b00d21f8404581cf00d21f8401b870d0f9a267c0458525134e25844d2898b176626748bb873f18e602bc06382f7008628441328349111d02be01b802900d21f8404585250e1a1f344cf8bb318e6112c8bb81990d0e2d6c09190b500a204f42a985c50ba642e412d91dd21de06a44f7403780d2210421c8079142a16d439e87e1015e149405b8a2d18060b143e89057133e26744d48b5b11fa24044be815b1db62adc43a8d95192602a41ad836106be202c2e2827d006631042d28335006d02a616280a9132a0cec0668c70816f01a43f080af108210e403c81cf142901e62da88410fc20e34167880b1b36097403c914b125a0f740028250815f01a44208439102200a40a08a3d22ee1f340cc89a5131602bc50a82c5060502be0348841071a0b3c057880b12ca12546cd40af8052289403485b50e7a0e3416781a9216a0bec4f48159016e02bc55085131a69053e0a7836107e100c62928b5b006105fe3de8dc5159105b6343874b02d900c6480855300623f0a0b6c1a30d5d05a64e18ba901421f42034c06900b5028e4be8bb302da31ca034c0690052028c0b48a25145615dc59e856714a505a6051806902d105b6721862c82d3012459e82e914a504566a88a0481fb2a942248255281502d64ce8b49134a262c4cf897d0391028e1978069016a294c024808b022a149407e8e61105a17143e88b65133e26744d389011692258417f8a0104ea289c63688131e6601841df8f2b06d2028c7e140fd80d202d407e81ad021f0e3440440fd81fa36a4271810e822b01a405a811502c7398415682151715045603480b501fa085410392df1012043e529873d02d20084133825d0052452c0d483ad02d903f607e91dd035903f639e816900d20e3416b408b805228da043c5250ba64f3a041c687147901a602d8a27034e01a4529840700522ec42b386a3138627044e488eb11ee2ea447e88750fa24b5c07186a101fa040c500406994a601a45268183153501a60d382b70c7e00a438b806905da270c4e288eb11ee2ea44c587d125ae15d4071801302fe0eec087877125be28dc500808323e231ac0e68081022a021c73986650492022c56481f6822b203414b8d9a810f2e2c3ff8163017a19e4028851317be19543d34069834e1c5c34b806900521dc451b81ff0d2e1c5c1dd8817138623ac47b8ba919821f4496b89d5140215d400991f118d6043c0e6808121e6006c06c8163017a01445ef81991852087c22b8909219218aa034c1ff059e0e3410b8069010e2e649b394950ebe2e949c98009096e04520f1cdf522322edc2268270839320c405241af8d0e2ad20d6d32102d30cbc02d8a5314963a0c500870d02d106a61c682cf216a0bec18b8158834f03cc02d419f871a0b3c6cd81ff00f208cc173867302b1060e4ce8b4905b1048e292844d1f4d00de01b81230f0905a63e78ca9133e26944ce81a7033e25f44c58b49014905865c5880101b207c2034c069010d02965f28d470ee2460409580a482b35314a538ff0829328b416c8a7082771f1c9c8878b07b500a6014805a81fb28541ae8c61075e39dc4ca8458805b4f8c36f4029805a00a402487d1134a25e4036805301df06b44f540b380920c12054c3b116a100b602d802d0166280401480a90fc2292c02487d1135221d45138a49142a0bdc1d980ee8153016c059832f005a28043f080290a7a01243e8899f134a269c4c5896101fa29240548a268243194c32883fb0a2e0522054ca4b0e1a23a45d9875512fa036c990917705ee43641328111033e052416180a905e904465258bb31d06036c48b91771db60814296819f1d4103f60148049005a02cc50087e1144e292430d861701f90416525870d2642063a07ec7e101df0af4525870d0fa2267455b89a51316267c7419321153a45dc76d8dfd0a5a067c55340b394a602cc01480ef00b63c4c02487d11e3e2672077c05b005202cc02487d1133a2d24077827505fe289c4098f61142903be01480490fa226745a4899f11fa02cc108802d1c9218545008a27142a08bc1da949e8167294c02d80b3005201243e8899d169209d417f8813088902ce01480b3005201243e88453133902ce108802d05ae0e3c96f845f016502a62e68652814f37cc0674073940e54fc0468e4680d303645c5402f97622932014c0290bfa43d4394857f030e15cc231845f0ecd00a602d8a5301fa00a42c1802d0dc6014c231802f02c22e2c3dd80ef04d60e22014c0290ace270c5d4823d0fa100a6016810501fa00a43dd85230f6e1efc055863905da270c4e088f717521f3c37f8c2b07460af40f08341002602a4034824d122d01a6012830b05de02044798291028e00141ac402981fa160c2fe853b04f615a403992df02221154406823d04ce097456480690fa2029c1f28233133a00a45a48e411b1609a40d74105a4d227f4046834e81fb016c2bf80f300da00540c686ff05360be43ea40f385f24b72052c105160d00b6016900b0c0a0b5405240c794c20a8450c40a5805a)))) (q (q (q (ReplayFast.packedGroup 6 0x21ac034c93501450166525805900522a644cf899d12fa2d246a38771075a0a645834059800600c41d187cf133e2ecc221899d169226944c588e916b60cbc02c936d146e2f9430f861d00d236f44ec8a0713e2205c02f8f930796338407e4069933a2d244cf897d17660e8c05a92692a7e01cc4f18aab1c2e1ccc654873502da06744994059800600c41d187cf133e2ecc221899d169225f45258d51042202ac02c4003800600c4034936d011503467778ed515760b141e280d0800700a4001831100d203aa001c03100d24db43e8899d169202a4034803126da1f441978a371402292c00180b5933e2ecc39f878f016903ae0148397059e22541498c1e80d300c4024806901d6029e01880ef021a2852034c03100520e1c0348311090e12c422882cf037a307c6ce80a7050a09fc0058e6705e6001c61593d71ab208d2034c0310052044410880ab019e36a408b8ac90fa226745a48068822f11548de8570822300c43e889a712c226745a4899f0a7a0bfc13a8a0118da204c087c2bd022104361e282ba81df197450c403194a600c46128028806303bc01840918626059c0484031874600c42ba8029109e04340718167002e1f3c4cf899d1692043c0ff8f0d0cf5043e0618a01057a3a12086c3a30052213c2fe92151a7a02a2077c03101de00e204aca3d1342025201cc575005200e407140ef8052213c2fe9215015203ae4e180cd97524b72065c88f154a219444085cf1e7100c60188a52807b0c7401e404d809a27ea018c0290062213c15b808a81931dc48bb8c730c5a351c5f28b0704e605dc13c8243066e24ca04acad71a8d00c60188a528073045c0984031807200c431f93d718561f4c4ce8b49149628dc0178e1726420f340f1405997ca18b430a828e8073294c018809503fe00e452580c30e1a164c3e8899d1692385c02c40c38a4a28da02cc7d1133a2adc5a4899f11d2280415e8a31153a2a944ac8a3700b2084c4424095807200c4014884f012a104453882d1141d02563e8899d16920254054cef51429025690a802880d32f946a38615075a08d49ba8df2807300c401c8069142a022c20882a114e1022e50a804d9f421f4201cc0290062213c90a8a8d0072285406f899d16923bd402640698c0600a4427819f021d01362088a7107fe27e201bc791143649548bb403180523094014884f0bfa4854018925b0fa226745a480c1223209cc223852309f500c601485fd09d900a602d803100520284077804d00d221044d880310aea1f1c34b8277038e2e2c665810d0cf61c5c09f40338e6a065c39c403180b6022c01b80691402013435187e1005200cc31f87d1133e26945ad898b12f200c45128181145e149479985510e0e3a343b78cf305820e2a018c03700d2280401987e10062022c0148a3f006e01a450080330fa2267c04a89a712c2267455b89a512f2262c02686a30fc2076c0948a3f1d1a3b6c3b793f10a5a03341528dcb0b92080204ac037262d00ce045803700d2280402687e1005200cc5128a2b145e149442082b70e0e28443e982bf216500ce045803700d228043f08029006628ec5318525049500ce01980690fc21494026884113620d6c15b803724b628043e88fbf133e2d6c4748917010e0b8c02c804d00d221044d8835b006e0adc92d8a010fa2267c47482e102f61f8450a83af019500ce0268069108226c41ad87e1056e00dc92d808b140200a40948a130fa22c941d7899f133a26a447e8ab710ea0ce419d92cd0066319411680c9012a032a045c02900d21f8401b8a0101521f444cf8b5b011614944d38961133a2adc0618a2b0302400c79982bd07f6056c76d88610112186c08e86528113227c552808903d1030e03487e1006e280404580eb006304f402c87d1133e269c4b0899d156e0af41a485c716b6400c2928edb02b62184432889f115e02249668fd3018600c2075ca49015301a413b83ad1082013415b803713620d6c3e387e1142a496c31f86970da628044088029038e1d845c58ccb01d6043420880a902aa267c3e986ff027e19ec33e847f0916010437c81c30d9905564748917114e0b84171817b00b2289c065c8fd0676032c3e889a910ea0fc40aa8f63116d02a651287d1133e26744d488fd1db6056c55b887501510136026805a829f28fc51e87031046063a09dc2df1821048e19982e50d4a084a026c04d0052028401b806914022044014841102433a0c15e8eb2809b016c02680ef806e01a450088110052104415e92ec815302a46ca40c78a4a3a9a026c0ef006e01a4063925b009a1f842928a151402289c741835d131e09bc4b3854d01b5013601480691022104402640ef80d203bc063803714961f84292925b04e503be03480c7006e496c4088029082200a40264079908210e403c40c7908204ec13b40c38c2e0b3205bc2cf018a0a5201bc03700b502be51f89e927624eca01bc03700d2204401480a1082221044fa843900f228541628a4b1d06030a026ce95147900de5138037015e01a43f0808b016e33744cf89a910ea267455b80c7133e14943508e8c806f02bc026808b006e01a43f0813d0fa201444d290b512f206fc077404d944e01a401b808b015e013405b87e1241e1b4c2928b5b0aa2111c69992d7133a26a455b8875018f149450a83af1b2a053c063404d80d21f8402680510279) (ReplayFast.packedGroup 6 0x2adc5a4899f176622041be88c7058a0f1476a903b00fa0772026cd0f0ea22a644cf8b810fea03fc4ce8b490e1a164c1e4882b0baa01341be8c5d11b6285c445404d953226944c5899f17661c341518f8f0f5500e62cc8738805300a402d4031857a421470b802d954a0aa45db8eb8805328dc0168029000600e2014c04d005a00c40508028809b000c0168a670aee0134018c003141a3f64502402d805a28f40a08003148627fc31f80e4805b292c0188a01005a1f842e88d0e805b000c09a903f005900c652580030062294454c8d0f133e15245d980da806300c4026c01b00531c340144031941e000c5068a070ea202343e7899f17022ecc23e897d133a343c018854900e500c65a480c880531f444cf8b5b11d22e0449d80290f5e00c201cca6f26f2298466e811b133d00a601487d080631eb434586890a72048a016c7e10a4a2782014c99f10621f344cf8b8112762ecc548941b18ba3b9c54e82c3203204ec5a2401daa32289a00dc00314a1003e75283268007016c01480031022210c00791cd003a006c23d8c2500f217f47528a1508220244071905f01bd006e00e801b25ae26944bc89eb0e2600b200dc00f000600a48e68b2302ca1f84018824704b200e40898397029a006c00e88431ba205f43e382b31e2a153a01cc7bd0d7a51b2018c01d0052000c007884306ca00c402483a30fa600de4d28979005900c60148b23239a36741338263032a0e5c4218dd102fa1f1c2868f150a9e1ef43618300803b00a4001800f02ca2c8c8e688430fc20c4400e8031048e00840ec81ca806300a4001800f239a2c8c1cb8113269636a200ec029164647340af80e0801f000c00e802903be00c40f388110822003c97640318052210c92d83d50211003e0148003003a079c6128dd102fa1a5c018803707b2012400787d0806f1f1c3f0802b0a1e153c285824112a9003e00187e1140200a400e81e7184a077c2e2817d0c2a29244d389610092194428b8653134a262c4cf8b5b108637443e38031001e024c1f488370eda143c08c8a37010e3a5c4f580f11f25003e30a80490d2e02c452492d7134e25843298717028604fc00740318052000c0be801d03ce20442088c2500921a5c3e38dd103be17144218719027e21fc01581330062332c0c286cd088e1f444cf8b5b0aa228da018c02910864a6a00ec029000600e423d8ea5006e2804408803108220af44c78967003900e6500803700920d0a01bc031006e013401c80031d4a30ac50088110fa6267c2088ea6809b29240268577146d01360018a4918561f3c4cf8ea514021f84063814e806f00c400180291402204423d841100920482018c00300522804421825f006203546158ea524b600dc1c885fd06b62d84270804d133e1f4c2ba81870ae50136474891705c6148c7c34037800600c429e8a010fc229245268049020900c60018a01005211ec02487e114921f444d38961133e05f430a853d021d000e52980370006005c01440038116026402c800313862ea44d98f54800700c404c80ed142a016404580310132013401b802907d2000c2e28289014208fc51b8a0101e21f440db9049133a2adc4cf88e916b6024c4f58f3300be412470b80891cd60184a058ce104a9000e018804d012a000a02fc9a712c226944c5899f11d22e8432c8153057a018407b82e280b302640268003006227bc02f89b3134a26744bc8b4903a2351c02c8697075a033c144871702fe43fc2f386ca8133022c018809902d202a204cc04d006e00a4001814b051202640458031146e033c2bb87d1133a2d2402c40998116013401b8003006200a40a58289013226745a480ef012b033c02cc16317ca351c30a83ad00b1022e0268037000602ac10889ac80bf28143c88a18809b00c4026861900923362026c03118da02ca01bc003006202549b687d1133a2d2401b808b015200a41cb882d01d60b3c2018353294e036478c8b8b0512033a01bc031012a4db402687d1133a2d244d2898b133e23a4001802907d21fbc076803701462f9430a861f0c3a351c5008a151f5e27544f58a3701e20af41d683cb1026017c45387d71f26338402c8aa503320ad412a87fa814700c45244037806202549b6804d0fa226745a4899f16b6045401b8a3b010e4db43e8899d156e2d244d2898b133e23a45ad89d718da27bc51d80b9057a41fc70b805f1f26164c76d8ce10195025600180950a0600a41cb80fb10190256001802902022802045c77105fd01360018029009a0e5c08f404d83de000c351803100520fa43f78049009a1f444cf899d16b623a44be8b491492336430c861f0c3a28044ea8a371a8e0f2c77a877100be229c3eb888b10d6093c45e8935056a06ac2ac869502ee130439d40598ffe0582026c06d000500de3e8899d16923542001ca4b000600a400b80590062496c54c899d169229245f28619014e02542bb804d006e07bc54c899f133a2adc5a488fd2092385c8428aa5111e22b446480d11429016652580030052005c018832f1532267c5d9897d134a262c4ce8b4900b2028c54c899f133a2d248248e171bf6022a051ca99133e2ecc4be89a5131626745a48d5100b31c346368a57140a1e3c58381af02ee0292001c03100060e8c02c80a3025e306406040a38062016454c899d169203bc5f2861f0c3241244cf8e170117)) (q (ReplayFast.packedGroup 6 0x267455b8b49133e2e045298a4914961a847ca8df90eb63e6c1e2903b11020a0a00ac01b005e1f8400a8045004601542e88cf7136a2ea43e88a9b008101562a28a248047004401181030126011400a802f0fc203244cf8b8100aa459405c8a3e80ab011406489a510e2267c5c08015143a284450989e50e0e46741fe81fb03ae0a044409036808b00440178015004600ec3f080450e0e04a438989db13e615ec3a0905d023d01163e7899f1702459400880af04522fba011c015005e1f8461580230f9e267c5c0882f0ba202a450984ef1479008e1f48c2b002a00bc3f0803b00c201543e7899f134a26745ad8b81156e3e640228a6b13b6008c51f404597023e645d980450ba2343c5254045810228f200ac07f00ba011401787e100da0284231857f002a03244cf8b81178e19bc80686ff01120044231866f085a1cf44cf8b81230a28bc00884630cde148c216873d0b5a175c3b7868d03e5022602e807f00da03244d2898b143a28443fe89e480ff00bc3f0805d18561f3c4cf8b81105e175c2ea85c5176626944bc898b008a18fc015817300fe02247cc84ef110628bc7718685058a4182044c0131856287450d8a1124961a143758b9f00d20a1c458405d8022011402e801700da15fc00a80890dfe0632044c05d00da00de01b87ce8103004c4bc898b0ea2343c5cf86eb0bae220444188bf1f02020202ec02f008a30ac3e7899f17020fa402a8f990fc201847528f6d080a0db42e28883005605cc77186a120c10156615802f0fc201843e7899f17662e0450e8a1b24961a1468787f50bae0152022c01b008a00bc3f0805d26da01ee3e8899f17021d0406c405d9492017405f899f002200bc3f085cb1702374c59f873d04a60f4402487d1133a269c55b8961142a3e6c3ab83fb11023e04a1b405d805e30ac3e7899f14922e042aa87e0808b011401d805d0022040c051405d808a00ec017808d01121f8402e80110216028a022c03b0122011401787e1014201ec54d899f133a2e0455b8de90ad50286008846300ea161c79e85730c7210b4665814c8123011401787e106d6267c5c0803b105e03042e58a2b09de2982022c011005e1f84022810b020630ac50a87cf133e2e0441785d10141017604885250aee017203dc02f0fc2298c51f907300f502e64f494df1571028651282d31475027e4cf8b8101b1020694283ea80ab004c50d806906f901062bd89da805f294c50a83c5005d00ee00b8010806b00a450a402b802215fc0c44029878a0b145a48ab71c8a40ec5d190850c49008e2bd85250ba242bc1a280550069007627b801080270b6c008c05b1402006c00880290d46027c36980b906e6036c00e8411018e1c4c52987e10f8e0f0447a899f0fa24b5c2ba80e30142064c0208013057a1d045f789bf136a26dc02888eb11262604905869500761db43c5802b0232057405e8081239607a4011401d8172031c00e890d13820eec40b879d2141007606380db01722e044748c49155a3e5c3ab8797003a032c06ac5d1146d007600887d117520072065c3730776468c10e80f90a96254a063c7cf133e2e049d680b98022289a04fc0c700b501be31c806e807b185405c401180b6031c008847b01a9004600d8a0114a60044063802900a64b5c4ce8b49156e28c44d2898b133e2e040788a3701960aa415880030f4500465008a53007a031c06a802903de18fc1f4805301c61f444cf899d134e2e045a488a91f2e28dc06583fd233622e40088157013e275201ec0c7005200f406a40db818e014c01440d581aa006a06ccdd301b1035606a87e100921f444cf8b811bd2292206aca0114a6292402487d1133a2adc5a4899f1702385c51880d481b3457c51d40d59f2e3804068d049154a3e7444040c78036280452680d10ede2a6c4cf8b811f2e1c1c0308915110626944bc82bd1b96031a068c7e1019f082c52940cb9f2e0ff48cd8880819326cc54d89f2818f3b8c82b40c1943620ac50c40b9970225f43f987330b8a0a3a05ac39318ba17543f940b3947e27a43859086808f1dfc1548047079a0c22001c003263d01ee001807a80bb000c02e403b800600ea058c003025902b60018b008153000c1bd40a780065522052c003243d028e00180e68133000c9e94095800602b2048c003148502360018a668117000c3b1408980062882043c20b14e101e60018a6f1ba62982039c7cf1dae16b44cf859722dd01a63ae87f5049e1aba02fc377159900c662e8c4111ae151a014c0291495008e46281dd0e6e232c2548022805300c450087e1005214f43868a99133e2e0400d882b05b900c65298a01005200c402f853d1496343c54c80730bbe267c4ce85e117022d247cb9049003201a2039c70d01c9017e001803114de2a644cf899d176625f45a4800314de0794845862d17ca351c13c84f3098204ac25f40319402017c00d803119f22982018c70d1a1e2a6403085d7133e26944ce8b8113162d2455b8f97110200c2030c7570baa16b202fc0290a7a280431f801b14961c343e7899f17023e5c48a89a513162ecc2c993390ea2343c2ea88871102220c4728939123a14646d78eb90f5606940c84059942e1e1c1de848e805b343c3a88a99133e2e043fa80ff133a2d2470b89a513161c342ea805f1102016450b802c80bf2a644cf8bb30e1a288a02cc7cf133a) (ReplayFast.packedGroup 6 0x19407c80eb013e005c08680430fc203941ea800701ea00944394043802a020403280f9002e04340758199021e022404f80d901b6345c02581a10085012e75280150112088c1048235020618542ba87cd004e2674535916314e1010e02487cd133e2ecc5c08dd300f22c64531403b810e29aa01acea514e2395403940238b5a1f3c2e2899f009615a200bc0d901f9003600d80150112008c021800d0dfe005c3a080350d2e035496b899f17021fcc3898690806b1d0400b800d008605042e880b0802f003401a8015011203b405083a2801b015c3a08043006a00ec00a808900ea03b42c187cf0b5a267c4d285c5170221c406385730fea18e4223835b0212005c0cc91df00ce03841a893fb13e24d3c09b81fd000a00340a340578e82010c02b8a36808b004c4f44043808a03c43f08a53002a00d401d8045000616b402192d7133e2e043fa863f134a262c03183fd01fe26a443a899d169201ec1ba888113d645e4153877d00ba0aa203dc32f13ce032c3b88f4680c703fc51289e90596545202ed0cf013901163f0802300760054044805d01f6011496e8047933a2d243868148808b008c00a808900ba03ec0f787e1008a018c52980230da600ec5258a2707761f3c2d691a7133e26745d485e317662e045a48ab710421fd48748817118e044c441909b008d018e01a8043146d011600a80230112017407d93208047011451b80a700461d0402b4055819e2932026ca3f04162912022c0230e8200d400a80750b0601142d685c5002e15cc23280b8808b00d42c18075008a008c3a0803b002a022402a85c506d615cc4cf89a5088e2e0443887f506b604240cc806714d64fec81489f0808b008c3a08035002a02240f780ed0202024c02285ac804730ac0808022808b30ac01d85d10baa175c0548a3d012e10cc51f899f134a26746548bb31702262c4bc8ab700d21bac44080d7017601f201ac035008a012403d404580c6005404480b7009a01143f989b517524b5c02e80fa808b013403180b7009200ec3f08a53006a1cf406f92d718b2267c4ce825317022d2470b8a49036e03440228377144902de990804d01631fcc06689b4809b00d47ab4045809200ec4cf899d134e26a45138b5b16922adc4b088751e56013201ac0a1006a011400a808907461f3c4cf8bb3170201249908079182e0d6c0848199035d018e024806300f6029e01d87e114a6024c96b899d144e2d245c740938fc204040534063814200ec02280490fa226944bc898b133e2e0461580b114c227bc515854314c61bac1434035806a0052026c0930776205c03182248027004c026402d802600b2008c0b70021044e00981b282230564008410f837a0042086c2b90021042e15780108213475c00840638026018a083c219002104160e980108207049400841018206004207ec1c5002103ee0b5801081f3114400840f78a1a004207ac28d002103be0a6801081db131400840eb89620042074c5110021039e0b7801081cb2acc008400b80160042069c0d300210386496801081bf04e400840dd81d2004206dc21b00210366243801081af004c45840d5a14a0042065c01306f9032678c8010818f4ed400840c1a85e004205fc0dd002102f607a8010817344fc00840afa2820042051cff10021027e733801081332c4400840919a660042047c895002101de03b801080eb01d4008408d85fa0042044c2cf002102061c0801080ff0704008407183720042037c1bf002101ae0d8801080cb0c44008405d862e0042027d2cb1a2e3a941b58261133e26942e885d50bae2ecc48b897913d228f451f901322d6392c1648bc9084a43ba022c011007601c2021c01103f202ac9da40418fa2267c5c0840525961f444cf8bb3133a2e049f48d171d4a541423e840116861ab403485e50086220a00cc0130d0e1fcc07f8015065e391c20080690032221c1be893511ba0eec5fc834f098201f43c48546806b004403a80ab0b0e54342b7822104461154010942f036a08ac0b8402f98ae1012014c09f0f99009e0088c17235a2d0a011c70725f5005600a801a802f004403a814d00dd005600a80170046014c01387e100524b5c4cf8b8119ee17440548bf1142500a600880150046009c3f08053002e04e469981030e7a115c0748e0719161f441ad899f144e0abc5ad8b81230a01448578a12804f009c96b899f170233dc01487f117dd00a600b802700824b5a013c0110046005c00a8103080e03a43e8899f133a2e045a48d470131008e12b80178022009c00a802300a6005c07487e10fa2267c5c080030089009e00a802308f600ba011c011002a008c39e8029006a014c00b80e90fa2267c5c087f30ba2009a01ac08b004500a600880230e7a017400b80e30fa2267c5c087f31eae18fc52980e30fa200d44ce4023802a00ec02e80e30fa2267c5ad8b810046009c29285d104061012013ca450792284a011c01100ba00ec00a80230d2e1c5c032866b0d9607ac2308457038206e401081ed00d6035c0278e5b011e009c6c581068047038c3e8899d004618fc50a802914a5017600980150a7a014c02e8a5300fe0134525407f80260054369802d1495017600a80530156008c2bf81f9055501561d185ac808b03543f94041933e2e040c58a14805f345c3f080490fa2267c5c08dd31491008e50a80490fa2))) (q (q (ReplayFast.packedGroup 5 0x305c4cf89a5135216b407f8b81131621d42e885d50152274c51e8375016a006415389d10af9001600a800f00021f84006808900263db41ad801903de031405f80e7011a477c46191f300ee0d4400286388033292c0078d170b5a1f843e7899d133e25f45c08bb30045004e00780011a2e1f8423d8e270b5900161ee8004801f003400780e30f9a267c5c08013080a00642e88a45008a28f2009c00d001e038c3e6899f12fa2e045d9899d03de101400c804d0ba2020a007c015065e14f468b8019001e0fa400987cf0b5a3db4538899f0bae175434380cb17662e04034400f803a006468b8015065e1f3c2d68f6d133e26742eb85d51766003c1ba8c5d14a62d2402c401d8032345c0f7801d25ba16b44cf899d17662e044be8b490292008e3438038803b0054044808100ca036404f810f0342006468b8015011201243e6899f1702007403c401994a63db468b8a4b0f9e267455b8b49133e25f45c08bb30031004e00086d31496004c016400f93ce28b40b680ca800300043f0803b001e030c027400f8002345c01d801506d6267c5c087f506b62ecc3f082610bae17547528089001e02fc0cc86af1495003e68b87f5002a0cbc1f480cb00d2292a000c001004e345c01d804322c20daa000c0271d4a345c01d8015065e14f4011800f006a015c3e982611c0e2d0c4cf89a5133a17542eb8375176625f44bc8b4918ba220c356891d00b227e453b819d03aa0004018400f801e008e2ba8ea51a2e292c04d8022804f294c025803b004e00f4020404b8076009c01e83e90096010e0598a44807b00340714027802a3a9468b803b001a0224055804300ba1f4c4cf899d169200f40628026807b3a9468b8a6b14e2395401e8b9c80af015c516405d8086003e01d83e90fa626944bc800f00af1f4c4cf8bb317023a9468b803b002a0cbc1308c1700d2100407f80ca808702ac7528d170aea008c525403b808600ec00687e11d4a07bc07187d3133e26745d98b8112fa013668b8405007210aa01dc04303de015c68b8ea5009a00ec02e87cf1eda16b4654837706ea267c4ce85e301ae2ecc5c0817908fa263a02ec0ad1469012e7528d17002a0cbc3e68c17133e2ecc5c0897d080a17942f1804a80af0fa40218a371d4a345c00a832f0f9e16b44cf85e50bc62ecc5c0897d0fea012e0658069048a29ac5388e5516ad010e02187e11a2e07bc75287cf0b5a267c4ce8bb3170225f452580398bae1754357806901ae05e40bb8039131d010e0218d1703de3a943e785ad133e26944ce8bb3170225e45a487f501fe012c20080690d5e035c0ba94af14a5012e535894d14e1010e00a80890102) (ReplayFast.packedGroup 4 0x267c5c0824117de0d6c0858011294e028c06f400f800e000c000801501120014006808101ca0f5423d8351294e03bc0648877046d001e0008053000b006c006800501c6005400187e1000a004c00687cf133e2e045f7835b0002022408594a701c2089c02889a910ea269c454897d16b642bc4e98a252762017c1ba800f0e8200ca002c0130002003400a8089000e00143dd810701d2042c2b885fb01710016003801500261f3c4cf8b8100020064036800480330d6c05c87f50bf61cf4082400780260062002c0150002000c00680c5000a1f84044810b017e01dc0388007118606ec01f40078fc202241a88353046e00fc01280068033000c3f080490f9a269c4b08061144e017c8c888a9003231744d488750002292400785cb02a20fec14f4019801a2752009c001002a026401b400380361f3c4cf8b810006004c00c91651489006600c805f0f9e26745a4899f1702016405a839321cd006603087cf134a262c4cf8b81002a0cbc5f78cf70ee203fc00e400394a61f3c4ce8b49134a262c00980190c7e000a00ed18f0195000e0018be51a8e385c095812680331f3c51b85051491004e02a80530001003e0068015011205141dc808507e20d6c028810a800b007c03f80ae8003006c0068001001e1f8400280e31a2e00a431f847b0f9e)) (q (ReplayFast.packedGroup 3 0xe00387e10002003400480e300060502004c001000e00143e380150fc21bfc68b808b25ba267c5c08bef0fe60d6c2e280110056002434f806b03c203dc1a08c79017a08e428e8020802300043868078800f001c005801500de001406f809109c2030400680b9001f0294088400b80a60012003c001001a002c0718007008e1f42003c00b00ca001a005c0f30002001437f80150112020406c80f900ca03ac06d809f002e18e406981a10016025423782c7267a12bc10781f4800f0054040800d0112023c04694a7118500161f680008007174401740018036000c000801501120014118800d01ba1f84003800f0fa6) (ReplayFast.packedGroup 1 0x5b0036000c0788000800700140068015000601bc06f80910016138405c800f0181)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2441063 : (runProg 6 (evenMask 217) (s2441063,get4 s2441063 0) p2441063).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z869 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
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
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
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
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h43 h53 h58 h59 h61 h64 h91 h100 h107 h120 h122 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u117 := (R u53 Z2700 53)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3919 u43 43) u107 107)
  have u66 := (R (R Z3920 u43 43) u107 107)
  have u3 := (R (R Z3959 u43 43) u107 107)
  have u67 := (R (R Z3960 u43 43) u107 107)
  have u8 := (R (R Z3995 u43 43) u107 107)
  have u72 := (R (R Z3996 u43 43) u107 107)
  have u56 := (R (R (R Z4128 u43 43) u107 107) u120 120)
  have good : Claims4 f s2441063 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z3199,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z979,(R (R Z4053 u43 43) u107 107),Z979,Z979⟩,Z1619,Z2369⟩,⟨⟨Z474,Z3373,Z474,Z474⟩,(R u7 Z1130 7),(R u100 Z1831 100),Z2487⟩,⟨⟨Z656,Z3596,Z656,Z656⟩,(R Z1320 u122 122),(R u71 Z1993 71),(R u56 Z2648 56)⟩,⟨⟨(R u1 Z808 1),Z3806,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1508,Z2261,(R u53 Z2817 53)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3242,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z1001,Z4088,Z1001,Z1001⟩,Z1639,Z2396⟩,⟨⟨Z554,Z3425,Z554,Z554⟩,Z1174,(R u100 Z1850 100),(R Z2537 u117 117)⟩,⟨⟨(R u7 Z695 7),Z3641,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1420,(R (R Z2061 u72 72) u120 120),(R u100 Z2687 100)⟩,⟨⟨Z856,Z3860,Z856,Z856⟩,Z1528,(R Z2297 u61 61),(R u56 Z2875 56)⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3293,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u6 Z1060 6),Z4120,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u65 Z1684 65),Z2436⟩,⟨⟨Z577,Z3495,Z577,Z577⟩,(R u57 Z1225 57),(R u6 Z1912 6),Z2579⟩,⟨⟨Z735,Z3708,Z735,Z735⟩,Z1455,Z2121,(R u56 (R u53 Z2755 53) 56)⟩,⟨⟨Z889,Z3882,Z889,Z889⟩,(R u27 Z1545 27),(R Z2327 u125 125),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩⟩,⟨⟨⟨Z440,Z3319,Z440,Z440⟩,⟨(R u70 Z1097 70),Z4140,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u100 Z1731 100),Z2466⟩,⟨⟨Z625,Z3543,Z625,Z625⟩,(R (R Z1291 u28 28) u58 58),(R u70 Z1950 70),Z2625⟩,⟨⟨Z777,Z3762,Z777,Z777⟩,Z1484,Z2152,Z2797⟩,⟨⟨Z928,Z4031,Z928,Z928⟩,(R Z1582 u91 91),Z2345,Z3097⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z3206 u122 122) u125 125),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z985,Z4057,Z985,Z985⟩,Z1623,Z2376⟩,⟨⟨(R (R Z496 u3 3) u43 43),Z3380,(R (R Z496 u3 3) u43 43),(R (R Z496 u3 3) u43 43)⟩,(R u71 Z1144 71),(R u100 Z1835 100),(R u57 Z2496 57)⟩,⟨⟨(R u70 Z668 70),Z3613,(R u70 Z668 70),(R u70 Z668 70)⟩,(R (R (R u27 Z1344 27) u28 28) u59 59),(R u71 Z2000 71),(R u56 Z2654 56)⟩,⟨⟨(R u65 Z826 65),Z3828,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1512,Z2265,(R u53 Z2821 53)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3246,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u53 Z1013 53),Z4093,(R u53 Z1013 53),(R u53 Z1013 53)⟩,(R u1 Z1649 1),Z2411⟩,⟨⟨Z560,Z3437,Z560,Z560⟩,(R Z1184 u8 8),(R u53 Z1866 53),Z2548⟩,⟨⟨(R u7 Z704 7),Z3649,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1424 u91 91),(R u57 Z2074 57),(R Z2695 u120 120)⟩,⟨⟨(R Z866 u2 2),Z3864,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1532,Z2304,(R (R u56 Z2884 56) u64 64)⟩⟩,⟨⟨⟨(R u65 Z409 65),Z3300,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u6 Z1069 6),(R (R Z4124 u43 43) u107 107),(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1698,Z2444⟩,⟨⟨Z590,Z3501,Z590,Z590⟩,(R u57 (R u27 Z1232 27) 57),(R u6 Z1920 6),(R Z2588 u122 122)⟩,⟨⟨Z749,Z3715,Z749,Z749⟩,Z1462,Z2128,(R u53 Z2759 53)⟩,⟨⟨(R Z896 u66 66),Z3886,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1550,Z2331,(R (R Z3050 u91 91) u107 107)⟩⟩,⟨⟨⟨Z451,Z3327,Z451,Z451⟩,⟨(R u70 Z1103 70),Z4146,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1746,Z2471⟩,⟨⟨(R Z631 u69 69),Z3564,(R Z631 u69 69),(R Z631 u69 69)⟩,(R (R Z1295 u28 28) u58 58),(R u7 Z1962 7),Z2630⟩,⟨⟨(R Z786 u72 72),Z3776,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1488,(R Z2164 u122 122),(R (R Z2803 u117 117) u120 120)⟩,⟨⟨(R (R Z948 u67 67) u91 91),Z4037,(R (R Z948 u67 67) u91 91),(R (R Z948 u67 67) u91 91)⟩,Z1587,Z2356,(R Z3101 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),Z3211,(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36)⟩,⟨Z990,Z4077,Z990,Z990⟩,Z1628,Z2380⟩,⟨⟨(R (R (R Z526 u67 67) u91 91) u107 107),Z3386,(R (R (R Z526 u67 67) u91 91) u107 107),(R (R (R Z526 u67 67) u91 91) u107 107)⟩,(R u71 Z1152 71),(R u100 Z1840 100),(R u57 Z2503 57)⟩,⟨⟨(R u70 Z676 70),Z3617,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1412,Z2005,Z2662⟩,⟨⟨(R u65 Z834 65),Z3835,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1517,(R u100 Z2269 100),(R (R Z2854 u117 117) u120 120)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3256,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1032,Z4099,Z1032,Z1032⟩,(R u1 Z1659 1),Z2422⟩,⟨⟨Z566,Z3446,Z566,Z566⟩,Z1200,Z1880,(R Z2565 u58 58)⟩,⟨⟨(R u71 Z720 71),Z3665,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1430,(R u121 Z2096 121),(R u53 Z2719 53)⟩,⟨⟨Z873,Z3874,Z873,Z873⟩,Z1536,Z2311,(R u57 Z2928 57)⟩⟩,⟨⟨⟨Z421,Z3309,Z421,Z421⟩,⟨(R u6 Z1076 6),(R (R Z4130 u43 43) u107 107),(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R (R Z1716 u2 2) u36 36),(R Z2456 u64 64)⟩,⟨⟨(R Z602 u5 5),Z3510,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u121 Z1251 121),(R u70 Z1935 70),(R Z2593 u122 122)⟩,⟨⟨Z758,Z3739,Z758,Z758⟩,(R Z1476 u125 125),(R Z2138 u58 58),(R u56 Z2764 56)⟩,⟨⟨Z902,Z4019,Z902,Z902⟩,Z1562,Z2335,(R (R (R (R Z3075 u28 28) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨Z459,Z3335,Z459,Z459⟩,⟨(R u7 Z1116 7),Z4152,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u100 Z1778 100),Z2477⟩,⟨⟨(R u6 Z641 6),Z3570,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1303,(R u7 Z1971 7),Z2640⟩,⟨⟨(R Z791 u72 72),Z3783,(R Z791 u72 72),(R Z791 u72 72)⟩,Z1493,(R Z2168 u122 122),(R u56 (R u53 Z2808 53) 56)⟩,⟨⟨Z952,Z4041,Z952,Z952⟩,(R (R Z1610 u28 28) u64 64),Z2360,Z3178⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R (R Z3234 u59 59) u61 61) u64 64),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z995,Z4082,Z995,Z995⟩,Z1635,Z2385⟩,⟨⟨Z531,Z3415,Z531,Z531⟩,Z1158,(R u100 Z1846 100),(R u121 Z2522 121)⟩,⟨⟨Z686,Z3632,Z686,Z686⟩,Z1416,(R (R Z2033 u8 8) u36 36),Z2677⟩,⟨⟨Z845,Z3841,Z845,Z845⟩,Z1522,Z2281,(R u56 Z2862 56)⟩⟩,⟨⟨⟨(R u1 Z383 1),(R Z3260 u125 125),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R (R Z1054 u69 69) u117 117),Z4114,(R (R Z1054 u69 69) u117 117),(R (R Z1054 u69 69) u117 117)⟩,(R u65 Z1676 65),(R Z2431 u107 107)⟩,⟨⟨Z570,Z3470,Z570,Z570⟩,(R (R Z1215 u72 72) u120 120),(R (R Z1902 u69 69) u117 117),Z2570⟩,⟨⟨(R u71 Z727 71),Z3690,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1450 u61 61),(R u121 Z2109 121),(R (R u53 Z2725 53) u61 61)⟩,⟨⟨Z880,Z3878,Z880,Z880⟩,(R u27 Z1540 27),Z2320,(R u121 Z2938 121)⟩⟩,⟨⟨⟨Z431,(R Z3315 u120 120),Z431,Z431⟩,⟨(R u70 Z1089 70),Z4134,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1724,(R Z2461 u64 64)⟩,⟨⟨Z616,Z3519,Z616,Z616⟩,(R Z1263 u91 91),(R u70 Z1944 70),(R Z2616 u59 59)⟩,⟨⟨Z769,Z3757,Z769,Z769⟩,(R Z1480 u125 125),(R Z2143 u58 58),(R u56 Z2768 56)⟩,⟨⟨(R u27 Z913 27),Z4025,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1570,Z2340,Z3085⟩⟩,⟨⟨⟨(R Z468 u66 66),Z3351,(R Z468 u66 66),(R Z468 u66 66)⟩,⟨(R u7 Z1124 7),Z4165,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u100 Z1827 100),Z2483⟩,⟨⟨(R u6 Z648 6),Z3577,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1312,(R u7 Z1977 7),Z2644⟩,⟨⟨(R u1 Z800 1),Z3789,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1499,Z2236,(R u56 Z2812 56)⟩,⟨⟨(R Z975 u28 28),Z4047,(R Z975 u28 28),(R Z975 u28 28)⟩,Z1614,Z2365,(R (R Z3182 u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3200,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z980,Z4054,Z980,Z980⟩,Z1620,Z2371⟩,⟨⟨(R u27 Z477 27),Z3375,(R u27 Z477 27),(R u27 Z477 27)⟩,Z1132,(R u100 Z1832 100),Z2488⟩,⟨⟨(R u70 Z661 70),Z3598,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1321 u122 122),(R u71 Z1994 71),Z2649⟩,⟨⟨(R u1 Z809 1),Z3823,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1509,Z2262,(R u53 Z2818 53)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3243,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z1002,Z4089,Z1002,Z1002⟩,Z1640,Z2398⟩,⟨⟨Z555,Z3427,Z555,Z555⟩,(R u56 Z1176 56),(R u100 Z1851 100),Z2541⟩,⟨⟨(R u7 Z697 7),Z3642,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1421,Z2064,Z2688⟩,⟨⟨Z858,Z3861,Z858,Z858⟩,Z1529,(R Z2299 u61 61),(R (R u56 Z2880 56) u64 64)⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3294,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u6 Z1063 6),Z4121,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u65 Z1685 65),Z2437⟩,⟨⟨Z578,Z3496,Z578,Z578⟩,(R u57 Z1226 57),(R u6 Z1914 6),Z2580⟩,⟨⟨Z739,Z3710,Z739,Z739⟩,Z1456,Z2122,(R u56 (R u53 Z2756 53) 56)⟩,⟨⟨(R Z892 u66 66),Z3883,(R Z892 u66 66),(R Z892 u66 66)⟩,(R u27 Z1546 27),(R Z2328 u125 125),(R u121 Z3026 121)⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3320,(R Z442 u2 2),(R Z442 u2 2)⟩,⟨(R u70 Z1099 70),Z4141,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u100 Z1733 100),Z2468⟩,⟨⟨(R Z627 u69 69),Z3546,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1292 u28 28) u58 58),(R u70 Z1951 70),Z2626⟩,⟨⟨Z778,Z3763,Z778,Z778⟩,Z1485,Z2154,(R (R Z2800 u117 117) u120 120)⟩,⟨⟨Z931,Z4032,Z931,Z931⟩,(R Z1583 u91 91),Z2346,Z3098⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R Z3207 u122 122) u125 125),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z986,Z4060,Z986,Z986⟩,Z1625,Z2377⟩,⟨⟨Z501,Z3382,Z501,Z501⟩,(R u71 Z1146 71),(R u100 Z1836 100),(R u57 Z2497 57)⟩,⟨⟨(R u70 Z670 70),Z3614,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R (R u27 Z1345 27) u28 28) u59 59),(R u71 Z2002 71),Z2656⟩,⟨⟨(R u65 Z828 65),Z3829,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1513,(R u100 Z2266 100),Z2849⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3247,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u53 Z1019 53),Z4094,(R u53 Z1019 53),(R u53 Z1019 53)⟩,(R u1 Z1650 1),Z2412⟩,⟨⟨Z563,Z3439,Z563,Z563⟩,Z1190,(R u53 Z1869 53),Z2551⟩,⟨⟨(R u7 Z706 7),Z3651,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1425 u91 91),(R u57 Z2081 57),(R u53 Z2706 53)⟩,⟨⟨(R Z868 u2 2),Z3866,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1533,Z2306,(R (R u56 Z2885 56) u64 64)⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3302,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u6 Z1071 6),(R (R Z4125 u43 43) u107 107),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1701,Z2446⟩,⟨⟨Z596,Z3505,Z596,Z596⟩,(R u57 Z1234 57),(R u6 Z1923 6),(R Z2589 u122 122)⟩,⟨⟨Z751,Z3733,Z751,Z751⟩,Z1465,Z2130,(R u53 Z2760 53)⟩,⟨⟨(R Z897 u66 66),Z4015,(R Z897 u66 66),(R Z897 u66 66)⟩,(R u27 Z1552 27),Z2332,Z3052⟩⟩,⟨⟨⟨Z453,Z3328,Z453,Z453⟩,⟨Z1105,Z4147,Z1105,Z1105⟩,(R (R (R Z1768 u3 3) u36 36) u43 43),Z2473⟩,⟨⟨Z633,Z3566,Z633,Z633⟩,Z1298,(R u7 Z1965 7),Z2632⟩,⟨⟨(R Z787 u72 72),Z3778,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1490,Z2165,(R Z2804 u117 117)⟩,⟨⟨(R (R Z949 u67 67) u91 91),(R (R Z4038 u43 43) u107 107),(R (R Z949 u67 67) u91 91),(R (R Z949 u67 67) u91 91)⟩,Z1589,Z2357,(R Z3102 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u100 Z187 100),Z3231,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z991,Z4079,Z991,Z991⟩,Z1629,Z2381⟩,⟨⟨Z527,Z3388,Z527,Z527⟩,(R u71 Z1153 71),(R u100 Z1841 100),(R u57 (R u53 Z2505 53) 57)⟩,⟨⟨(R u70 Z677 70),Z3618,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1413,Z2011,(R u56 Z2665 56)⟩,⟨⟨(R u65 Z835 65),Z3837,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1518,(R Z2272 u107 107),(R (R Z2855 u117 117) u120 120)⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3257,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1035,Z4100,Z1035,Z1035⟩,(R u65 Z1670 65),Z2424⟩,⟨⟨Z567,Z3454,Z567,Z567⟩,(R (R Z1212 u72 72) u120 120),Z1883,(R Z2566 u58 58)⟩,⟨⟨(R u71 Z721 71),Z3668,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1433,(R u121 Z2098 121),(R (R u53 Z2721 53) u61 61)⟩,⟨⟨Z875,Z3875,Z875,Z875⟩,Z1537,Z2313,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨Z424,(R Z3311 u120 120),Z424,Z424⟩,⟨(R u6 Z1077 6),(R (R Z4131 u43 43) u107 107),(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u100 Z1720 100),(R Z2458 u64 64)⟩,⟨⟨Z610,Z3512,Z610,Z610⟩,(R u121 Z1252 121),(R u70 Z1938 70),Z2594⟩,⟨⟨(R Z760 u8 8),Z3746,(R Z760 u8 8),(R Z760 u8 8)⟩,(R Z1477 u125 125),(R Z2140 u58 58),(R u56 Z2765 56)⟩,⟨⟨(R u27 Z903 27),Z4021,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1563,Z2336,(R (R (R Z3076 u28 28) u58 58) u59 59)⟩⟩,⟨⟨⟨Z460,Z3337,Z460,Z460⟩,⟨(R u7 Z1118 7),Z4155,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1784,Z2480⟩,⟨⟨(R u6 Z642 6),Z3572,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1306,(R u7 Z1973 7),Z2641⟩,⟨⟨Z792,Z3784,Z792,Z792⟩,Z1494,(R Z2169 u122 122),(R u56 (R u53 Z2809 53) 56)⟩,⟨⟨Z955,Z4042,Z955,Z955⟩,(R Z1611 u64 64),Z2361,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),(R (R Z3235 u61 61) u64 64),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z998,Z4083,Z998,Z998⟩,Z1636,Z2386⟩,⟨⟨Z538,Z3417,Z538,Z538⟩,Z1163,(R u100 Z1847 100),(R u121 Z2523 121)⟩,⟨⟨(R u7 Z688 7),Z3633,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1417,(R u100 Z2038 100),(R u100 Z2681 100)⟩,⟨⟨Z847,Z3854,Z847,Z847⟩,Z1523,Z2287,(R u56 Z2865 56)⟩⟩,⟨⟨⟨(R u1 Z385 1),(R Z3261 u125 125),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R (R Z1055 u69 69) u117 117),Z4115,(R (R Z1055 u69 69) u117 117),(R (R Z1055 u69 69) u117 117)⟩,(R u65 Z1679 65),(R Z2433 u107 107)⟩,⟨⟨Z574,Z3472,Z574,Z574⟩,Z1216,(R (R Z1904 u69 69) u117 117),Z2571⟩,⟨⟨(R u71 Z729 71),Z3696,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1451 u61 61),(R Z2112 u107 107),(R (R u53 Z2726 53) u61 61)⟩,⟨⟨Z882,Z3879,Z882,Z882⟩,(R u27 Z1541 27),(R Z2323 u125 125),(R u121 Z2942 121)⟩⟩,⟨⟨⟨Z433,(R Z3316 u120 120),Z433,Z433⟩,⟨(R u70 Z1091 70),Z4137,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1725,Z2462⟩,⟨⟨Z618,Z3521,Z618,Z618⟩,Z1269,(R u70 Z1946 70),(R Z2618 u59 59)⟩,⟨⟨Z771,Z3758,Z771,Z771⟩,Z1481,Z2147,Z2770⟩,⟨⟨(R u27 Z916 27),Z4026,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1575,Z2341,Z3087⟩⟩,⟨⟨⟨(R Z469 u66 66),Z3352,(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R u7 Z1126 7),Z4166,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u100 Z1828 100),Z2484⟩,⟨⟨(R u6 Z650 6),Z3589,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1317 u122 122),(R u7 Z1978 7),Z2645⟩,⟨⟨(R u1 Z802 1),Z3801,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1500,Z2239,(R u56 Z2813 56)⟩,⟨⟨(R Z976 u28 28),Z4049,(R Z976 u28 28),(R Z976 u28 28)⟩,Z1616,Z2366,(R (R Z3183 u58 58) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3204,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z982,Z4055,Z982,Z982⟩,Z1621,Z2372⟩,⟨⟨(R u27 Z480 27),Z3376,(R u27 Z480 27),(R u27 Z480 27)⟩,(R u71 Z1139 71),(R u100 Z1833 100),(R u57 Z2490 57)⟩,⟨⟨(R u70 Z664 70),Z3602,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u27 Z1333 27),(R u71 Z1997 71),Z2651⟩,⟨⟨(R u65 Z821 65),Z3826,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1510,(R u100 Z2263 100),(R u53 Z2819 53)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3244,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1003,Z4091,Z1003,Z1003⟩,(R u1 Z1644 1),(R Z2404 u43 43)⟩,⟨⟨Z556,Z3433,Z556,Z556⟩,(R u56 Z1178 56),Z1852,Z2545⟩,⟨⟨(R u7 Z701 7),Z3644,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1422 u91 91),(R u57 Z2070 57),(R u100 Z2689 100)⟩,⟨⟨Z860,Z3862,Z860,Z860⟩,Z1530,(R Z2301 u61 61),(R (R u56 Z2881 56) u64 64)⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3296,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1065 6),Z4122,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1687,Z2439⟩,⟨⟨Z579,Z3498,Z579,Z579⟩,(R u57 (R u27 Z1229 27) 57),(R u6 Z1915 6),Z2583⟩,⟨⟨Z745,Z3712,Z745,Z745⟩,Z1457,Z2124,(R u56 (R u53 Z2757 53) 56)⟩,⟨⟨(R Z894 u66 66),Z3884,(R Z894 u66 66),(R Z894 u66 66)⟩,(R u27 Z1547 27),Z2329,(R u121 Z3027 121)⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3321,(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R u70 Z1100 70),Z4144,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1736,Z2469⟩,⟨⟨(R Z628 u69 69),Z3550,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1293 u28 28) u58 58),Z1952,Z2627⟩,⟨⟨Z781,Z3764,Z781,Z781⟩,Z1486,Z2156,(R (R Z2801 u117 117) u120 120)⟩,⟨⟨Z937,Z4034,Z937,Z937⟩,(R Z1585 u91 91),Z2348,(R Z3099 u122 122)⟩⟩⟩,⟨⟨⟨⟨Z141,(R (R Z3209 u122 122) u125 125),Z141,Z141⟩,⟨Z988,Z4061,Z988,Z988⟩,Z1626,Z2378⟩,⟨⟨(R (R (R Z524 u67 67) u91 91) u107 107),Z3384,(R (R (R Z524 u67 67) u91 91) u107 107),(R (R (R Z524 u67 67) u91 91) u107 107)⟩,(R u71 Z1148 71),(R u100 Z1837 100),(R u57 (R u53 Z2499 53) 57)⟩,⟨⟨(R u70 Z673 70),Z3615,(R u70 Z673 70),(R u70 Z673 70)⟩,(R (R (R u27 Z1346 27) u28 28) u59 59),(R u71 Z2003 71),(R u56 Z2658 56)⟩,⟨⟨(R u65 Z830 65),Z3830,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1514,(R u100 Z2267 100),Z2850⟩⟩,⟨⟨⟨Z368,Z3254,Z368,Z368⟩,⟨(R u53 Z1022 53),Z4095,(R u53 Z1022 53),(R u53 Z1022 53)⟩,(R u1 Z1653 1),Z2416⟩,⟨⟨Z564,Z3443,Z564,Z564⟩,Z1191,(R Z1874 u5 5),(R Z2562 u58 58)⟩,⟨⟨(R u71 Z714 71),Z3661,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1426 u91 91),(R u57 Z2083 57),(R u53 Z2707 53)⟩,⟨⟨(R Z869 u2 2),Z3868,(R Z869 u2 2),(R Z869 u2 2)⟩,Z1534,Z2307,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3303,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u6 Z1073 6),(R (R Z4126 u43 43) u107 107),(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1710,Z2448⟩,⟨⟨Z599,Z3508,Z599,Z599⟩,(R u57 Z1235 57),(R u6 Z1924 6),(R Z2591 u122 122)⟩,⟨⟨Z752,Z3735,Z752,Z752⟩,Z1466,Z2132,(R u53 Z2761 53)⟩,⟨⟨Z898,Z4016,Z898,Z898⟩,(R u27 Z1553 27),Z2333,(R (R (R Z3073 u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨Z454,Z3331,Z454,Z454⟩,⟨Z1110,Z4150,Z1110,Z1110⟩,(R u100 Z1773 100),Z2474⟩,⟨⟨(R u6 Z635 6),Z3568,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1300,(R u7 Z1967 7),Z2638⟩,⟨⟨(R Z789 u72 72),Z3780,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1491,(R Z2166 u122 122),Z2806⟩,⟨⟨(R (R Z950 u67 67) u91 91),Z4039,(R (R Z950 u67 67) u91 91),(R (R Z950 u67 67) u91 91)⟩,Z1601,Z2358,(R Z3104 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z3232 u59 59) u61 61) u64 64),(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z992,(R (R Z4080 u43 43) u107 107),Z992,Z992⟩,Z1633,Z2382⟩,⟨⟨Z528,Z3390,Z528,Z528⟩,(R u71 Z1155 71),(R u100 Z1842 100),(R u57 (R u53 Z2506 53) 57)⟩,⟨⟨(R u70 Z679 70),Z3619,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1414,(R u56 Z2019 56),Z2675⟩,⟨⟨(R u65 Z837 65),Z3839,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1519,Z2276,(R (R Z2856 u117 117) u120 120)⟩⟩,⟨⟨⟨(R u1 Z377 1),(R Z3258 u125 125),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1041,Z4101,Z1041,Z1041⟩,(R u65 Z1673 65),(R Z2429 u107 107)⟩,⟨⟨Z568,Z3456,Z568,Z568⟩,(R (R Z1213 u72 72) u120 120),Z1889,(R Z2567 u58 58)⟩,⟨⟨(R u71 Z723 71),Z3670,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1436,(R u121 Z2100 121),(R (R u53 Z2722 53) u61 61)⟩,⟨⟨Z876,Z3876,Z876,Z876⟩,Z1538,Z2315,(R u121 Z2936 121)⟩⟩,⟨⟨⟨Z425,(R Z3312 u120 120),Z425,Z425⟩,⟨Z1079,Z4132,Z1079,Z1079⟩,(R u100 Z1721 100),(R Z2459 u64 64)⟩,⟨⟨Z612,Z3515,Z612,Z612⟩,(R u121 Z1260 121),(R u70 Z1940 70),Z2607⟩,⟨⟨(R Z761 u8 8),Z3749,(R Z761 u8 8),(R Z761 u8 8)⟩,(R Z1478 u125 125),(R Z2141 u58 58),(R u56 Z2766 56)⟩,⟨⟨Z905,(R (R Z4022 u43 43) u107 107),Z905,Z905⟩,Z1564,Z2337,(R (R (R Z3078 u28 28) u58 58) u64 64)⟩⟩,⟨⟨⟨Z463,Z3339,Z463,Z463⟩,⟨(R u7 Z1120 7),Z4156,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R (R Z1798 u67 67) u107 107),Z2481⟩,⟨⟨(R u6 Z644 6),Z3574,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1307,(R u7 Z1974 7),Z2642⟩,⟨⟨(R u1 Z795 1),Z3786,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1496,Z2223,(R u56 (R u53 Z2810 53) 56)⟩,⟨⟨(R Z972 u28 28),Z4045,(R Z972 u28 28),(R Z972 u28 28)⟩,(R (R Z1612 u28 28) u64 64),Z2362,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),(R (R Z3236 u59 59) u64 64),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z999,Z4084,Z999,Z999⟩,Z1637,Z2390⟩,⟨⟨(R Z550 u28 28),Z3422,(R Z550 u28 28),(R Z550 u28 28)⟩,(R u56 Z1170 56),(R u100 Z1848 100),(R u121 Z2528 121)⟩,⟨⟨(R u7 Z691 7),Z3635,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1418,(R u100 Z2042 100),Z2682⟩,⟨⟨Z849,Z3858,Z849,Z849⟩,Z1525,Z2291,(R u56 Z2866 56)⟩⟩,⟨⟨⟨(R u65 Z396 65),(R Z3263 u125 125),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R (R Z1056 u69 69) u117 117),Z4116,(R (R Z1056 u69 69) u117 117),(R (R Z1056 u69 69) u117 117)⟩,(R u65 Z1681 65),(R Z2434 u107 107)⟩,⟨⟨Z575,Z3488,Z575,Z575⟩,(R u57 (R u27 Z1220 27) 57),Z1905,Z2574⟩,⟨⟨(R u71 Z730 71),Z3697,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1453 u61 61),Z2117,Z2753⟩,⟨⟨Z884,Z3880,Z884,Z884⟩,Z1543,(R Z2325 u125 125),(R u121 Z2943 121)⟩⟩,⟨⟨⟨Z434,Z3317,Z434,Z434⟩,⟨(R u70 Z1093 70),Z4138,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1727,Z2463⟩,⟨⟨Z619,Z3524,Z619,Z619⟩,Z1274,(R u70 Z1947 70),(R Z2620 u59 59)⟩,⟨⟨Z772,Z3759,Z772,Z772⟩,Z1482,Z2148,Z2771⟩,⟨⟨(R Z921 u3 3),Z4029,(R Z921 u3 3),(R Z921 u3 3)⟩,Z1576,Z2342,Z3095⟩⟩,⟨⟨⟨(R Z472 u66 66),Z3353,(R Z472 u66 66),(R Z472 u66 66)⟩,⟨(R u7 Z1127 7),Z4167,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u100 Z1829 100),Z2485⟩,⟨⟨(R u6 Z651 6),Z3591,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1318 u122 122),(R u71 Z1988 71),Z2646⟩,⟨⟨(R u1 Z804 1),Z3803,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1502,Z2242,(R u56 Z2814 56)⟩,⟨⟨(R Z977 u28 28),Z4050,(R Z977 u28 28),(R Z977 u28 28)⟩,Z1617,Z2367,(R (R Z3184 u58 58) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),(R (R Z3205 u122 122) u125 125),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z984,Z4056,Z984,Z984⟩,Z1622,Z2374⟩,⟨⟨(R u27 Z486 27),Z3378,(R u27 Z486 27),(R u27 Z486 27)⟩,(R u71 Z1142 71),(R u100 Z1834 100),(R u57 (R u53 Z2493 53) 57)⟩,⟨⟨(R u70 Z667 70),Z3610,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u27 Z1339 27),(R u71 Z1999 71),(R u56 Z2652 56)⟩,⟨⟨(R u65 Z824 65),Z3827,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1511,(R u100 Z2264 100),(R u53 Z2820 53)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3245,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1004,(R (R Z4092 u43 43) u107 107),Z1004,Z1004⟩,(R u1 Z1647 1),Z2410⟩,⟨⟨Z557,Z3434,Z557,Z557⟩,(R u56 Z1181 56),(R u53 Z1860 53),Z2547⟩,⟨⟨(R u7 Z703 7),Z3645,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1423 u91 91),(R u57 Z2072 57),(R u100 Z2693 100)⟩,⟨⟨Z863,Z3863,Z863,Z863⟩,Z1531,Z2303,(R (R u56 Z2883 56) u64 64)⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3297,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u6 Z1067 6),(R (R Z4123 u43 43) u107 107),(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1693,Z2440⟩,⟨⟨Z580,Z3500,Z580,Z580⟩,(R u57 (R u27 Z1231 27) 57),(R u6 Z1918 6),Z2586⟩,⟨⟨Z746,Z3713,Z746,Z746⟩,Z1460,Z2126,(R u53 Z2758 53)⟩,⟨⟨(R Z895 u66 66),Z3885,(R Z895 u66 66),(R Z895 u66 66)⟩,Z1549,Z2330,(R u121 Z3036 121)⟩⟩,⟨⟨⟨Z450,Z3323,Z450,Z450⟩,⟨(R u70 Z1102 70),Z4145,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1744 u66 66),Z2470⟩,⟨⟨(R Z630 u69 69),Z3563,(R Z630 u69 69),(R Z630 u69 69)⟩,(R Z1294 u58 58),Z1958,Z2629⟩,⟨⟨Z784,Z3775,Z784,Z784⟩,Z1487,Z2161,(R (R Z2802 u117 117) u120 120)⟩,⟨⟨(R (R Z945 u67 67) u91 91),Z4035,(R (R Z945 u67 67) u91 91),(R (R Z945 u67 67) u91 91)⟩,(R Z1586 u91 91),Z2351,(R Z3100 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),(R Z3210 u122 122),(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36)⟩,⟨Z989,Z4062,Z989,Z989⟩,Z1627,Z2379⟩,⟨⟨(R (R (R Z525 u67 67) u91 91) u107 107),Z3385,(R (R (R Z525 u67 67) u91 91) u107 107),(R (R (R Z525 u67 67) u91 91) u107 107)⟩,(R u71 Z1150 71),(R u100 Z1839 100),(R u57 Z2502 57)⟩,⟨⟨(R u70 Z674 70),Z3616,(R u70 Z674 70),(R u70 Z674 70)⟩,(R (R (R u27 Z1347 27) u28 28) u59 59),(R u71 Z2004 71),(R u56 Z2660 56)⟩,⟨⟨(R u65 Z832 65),Z3833,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1516,Z2268,(R (R Z2853 u117 117) u120 120)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3255,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1025 u5 5),Z4096,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u1 Z1655 1),Z2418⟩,⟨⟨Z565,Z3445,Z565,Z565⟩,Z1194,Z1879,(R Z2563 u58 58)⟩,⟨⟨(R u71 Z717 71),Z3663,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1428,(R Z2086 u43 43),(R u53 Z2713 53)⟩,⟨⟨Z872,Z3873,Z872,Z872⟩,(R u27 Z1535 27),Z2309,(R u57 Z2927 57)⟩⟩,⟨⟨⟨Z417,Z3306,Z417,Z417⟩,⟨(R u6 Z1074 6),(R (R Z4129 u43 43) u107 107),(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R (R Z1715 u2 2) u36 36),Z2450⟩,⟨⟨(R Z601 u5 5),Z3509,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u121 Z1249 121),(R u6 Z1925 6),(R Z2592 u122 122)⟩,⟨⟨Z755,Z3737,Z755,Z755⟩,Z1468,Z2135,(R u53 Z2762 53)⟩,⟨⟨(R u27 Z900 27),Z4018,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1558,Z2334,(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨Z457,Z3333,Z457,Z457⟩,⟨(R u7 Z1113 7),Z4151,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u100 Z1775 100),Z2475⟩,⟨⟨(R u6 Z638 6),Z3569,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1301,(R u7 Z1968 7),Z2639⟩,⟨⟨(R Z790 u72 72),Z3782,(R Z790 u72 72),(R Z790 u72 72)⟩,Z1492,(R Z2167 u122 122),(R u56 (R u53 Z2807 53) 56)⟩,⟨⟨Z951,Z4040,Z951,Z951⟩,(R (R Z1609 u28 28) u64 64),Z2359,Z3158⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z994,Z4081,Z994,Z994⟩,Z1634,Z2384⟩,⟨⟨Z529,Z3412,Z529,Z529⟩,(R u71 Z1156 71),(R u100 Z1845 100),(R u121 Z2516 121)⟩,⟨⟨Z682,Z3620,Z682,Z682⟩,Z1415,(R u56 Z2025 56),(R u100 Z2676 100)⟩,⟨⟨Z840,Z3840,Z840,Z840⟩,Z1520,Z2278,(R u56 Z2860 56)⟩⟩,⟨⟨⟨(R u1 Z379 1),(R Z3259 u125 125),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R (R Z1053 u69 69) u117 117),(R (R Z4113 u43 43) u107 107),(R (R Z1053 u69 69) u117 117),(R (R Z1053 u69 69) u117 117)⟩,(R u65 Z1675 65),(R Z2430 u107 107)⟩,⟨⟨Z569,Z3469,Z569,Z569⟩,(R (R Z1214 u72 72) u120 120),(R (R Z1901 u69 69) u117 117),Z2568⟩,⟨⟨(R u71 Z726 71),Z3689,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1439,(R u121 Z2107 121),(R (R u53 Z2724 53) u61 61)⟩,⟨⟨Z878,Z3877,Z878,Z878⟩,(R u27 Z1539 27),Z2317,(R u121 Z2937 121)⟩⟩,⟨⟨⟨Z428,(R Z3314 u120 120),Z428,Z428⟩,⟨(R u70 Z1086 70),Z4133,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u100 Z1722 100),(R Z2460 u64 64)⟩,⟨⟨Z613,Z3517,Z613,Z613⟩,(R u121 Z1261 121),(R u70 Z1941 70),(R Z2615 u59 59)⟩,⟨⟨(R Z763 u8 8),Z3756,(R Z763 u8 8),(R Z763 u8 8)⟩,(R Z1479 u125 125),(R Z2142 u58 58),(R u56 Z2767 56)⟩,⟨⟨(R u27 Z907 27),Z4024,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1569,Z2339,Z3083⟩⟩,⟨⟨⟨Z466,Z3341,Z466,Z466⟩,⟨(R u7 Z1122 7),Z4157,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u100 Z1826 100),Z2482⟩,⟨⟨(R u6 Z647 6),Z3575,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1309,(R u7 Z1976 7),Z2643⟩,⟨⟨(R u1 Z798 1),Z3787,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1497,Z2235,(R u56 Z2811 56)⟩,⟨⟨(R Z973 u28 28),Z4046,(R Z973 u28 28),(R Z973 u28 28)⟩,(R (R Z1613 u28 28) u64 64),Z2363,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),(R (R Z3237 u59 59) u61 61),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1000,Z4087,Z1000,Z1000⟩,Z1638,Z2392⟩,⟨⟨(R Z553 u28 28),Z3424,(R Z553 u28 28),(R Z553 u28 28)⟩,(R u56 Z1172 56),(R u100 Z1849 100),(R u121 Z2529 121)⟩,⟨⟨(R u7 Z694 7),Z3639,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1419,(R u100 Z2048 100),(R u100 Z2683 100)⟩,⟨⟨Z854,Z3859,Z854,Z854⟩,Z1526,Z2294,(R u56 Z2869 56)⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3291,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1057,Z4117,Z1057,Z1057⟩,(R u65 Z1682 65),Z2435⟩,⟨⟨Z576,Z3491,Z576,Z576⟩,(R u57 Z1223 57),(R u6 Z1909 6),Z2577⟩,⟨⟨(R u71 Z732 71),Z3707,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1454 u61 61),Z2119,(R u56 (R u53 Z2754 53) 56)⟩,⟨⟨Z886,Z3881,Z886,Z886⟩,Z1544,(R Z2326 u125 125),(R u121 Z2944 121)⟩⟩,⟨⟨⟨Z437,Z3318,Z437,Z437⟩,⟨(R u70 Z1095 70),Z4139,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u100 Z1730 100),Z2464⟩,⟨⟨Z622,Z3531,Z622,Z622⟩,Z1277,(R u70 Z1949 70),Z2624⟩,⟨⟨Z775,Z3760,Z775,Z775⟩,Z1483,Z2150,Z2796⟩,⟨⟨Z925,Z4030,Z925,Z925⟩,(R Z1581 u91 91),Z2343,Z3096⟩⟩,⟨⟨⟨(R Z473 u66 66),Z3372,(R Z473 u66 66),(R Z473 u66 66)⟩,(R u7 Z1129 7),(R u100 Z1830 100),Z2486⟩,⟨⟨(R u6 Z653 6),Z3593,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1319 u122 122),(R u71 Z1991 71),Z2647⟩,⟨⟨(R u1 Z806 1),Z3805,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1505,(R u100 Z2260 100),(R u56 Z2815 56)⟩,⟨⟨Z978,Z4052,Z978,Z978⟩,Z1618,Z2368,Z3198⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2441063 ok2441063)
