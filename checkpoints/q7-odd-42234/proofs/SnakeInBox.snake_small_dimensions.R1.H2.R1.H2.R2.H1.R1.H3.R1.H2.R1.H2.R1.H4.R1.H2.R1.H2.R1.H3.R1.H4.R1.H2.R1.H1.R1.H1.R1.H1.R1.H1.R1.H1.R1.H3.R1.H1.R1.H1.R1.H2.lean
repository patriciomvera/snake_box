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
private def s2441063 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 9482770506747171569856) (lf 286739) (lf 286739)) (lf 6789194545579406164104) (lf 15235342531) (lf 53332690051105)) (node (node (lf 954848893111279762) (lf 3375413) (lf 954848893111279762) (lf 954848893111279762)) (lf 35737416622121) (lf 5436448837) (lf 61029942616163)) (node (node (lf 6241624093) (lf 3391851) (lf 6241624093) (lf 6241624093)) (lf 136902151184553) (lf 51133264076869) (lf 15906676941)) (node (node (lf 87650737709102135901454371) (lf 125356405981236) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 9298023808193998979228) (lf 53332555817045) (lf 25233924184))) (node (node (node (lf 1679533) (lf 3211529) (lf 1679533) (lf 1679533)) (lf 837765199746654370) (lf 14295867589) (lf 123709890961617)) (node (node (lf 10330573015638421454868) (lf 3162431) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 3959857203) (lf 1695823) (lf 9076843046387410583718)) (node (node (lf 6375612447) (lf 3506553) (lf 6375612447) (lf 6375612447)) (lf 105016045559963) (lf 121510330671253) (lf 16040911055)) (node (node (lf 55528894308389) (lf 1572928) (lf 55528894308389) (lf 55528894308389)) (lf 96114251527134608856825886) (lf 105180088500219139439820828) (lf 1711436585126035516))) (node (node (node (lf 82814444134824463330082835) (lf 3227925) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11879686315) (lf 14027382921) (lf 6913024035)) (node (node (lf 7969822190145161576596) (lf 3342673) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 33538661834773) (lf 16040714443) (lf 16712016103)) (node (node (lf 14966841503) (lf 3506559) (lf 14966841503) (lf 14966841503)) (lf 68723570860077) (lf 16711885013) (lf 16040730801)) (node (node (lf 1026919682362613922) (lf 1785946) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 1441187619047702560) (lf 139103053717709) (lf 1720444884026638398))) (node (node (node (lf 46731190542357) (lf 3309861) (lf 46731190542357) (lf 46731190542357)) (lf 7449468971) (lf 1044953874766004360) (lf 13134568226422340206660)) (node (node (lf 102815008776339) (lf 3375457) (lf 102815008776339) (lf 102815008776339)) (lf 846777897163571348) (lf 6107603027) (lf 7315480619)) (node (node (lf 106113677893785) (lf 105564391079976) (lf 106113677893785) (lf 106113677893785)) (lf 103916399665309) (lf 12765570287955625001034) (lf 679987)) (node (node (lf 126455515504802) (lf 138553498501216) (lf 126455515504802) (lf 126455515504802)) (lf 9445602264933595545776) (lf 12913153249393756454942) (lf 17249067257)))) (node (node (node (node (lf 1335443) (lf 3219847) (lf 1335443) (lf 1335443)) (lf 8560118009301034123400) (lf 1613893) (lf 12986944728738600517664)) (node (node (lf 1237015) (lf 3506485) (lf 1237015) (lf 1237015)) (lf 106114751783085) (lf 7315628109) (lf 13208364209916567371814)) (node (node (lf 14832345243) (lf 3359091) (lf 14832345243) (lf 14832345243)) (lf 1116998273120764072) (lf 12544200349672429731860) (lf 139104127590605)) (node (node (lf 15235063971) (lf 139650057355316) (lf 15235063971) (lf 15235063971)) (lf 4362592303) (lf 51133398294605) (lf 136905775325369))) (node (node (node (lf 148439304618014) (lf 3244301) (lf 148439304618014) (lf 148439304618014)) (lf 102266259726498) (lf 1026937276964839618) (lf 8302034753247350751392)) (node (node (lf 119307280507029) (lf 3440961) (lf 119307280507029) (lf 119307280507029)) (lf 417827) (lf 7449747535) (lf 66527500755045)) (node (node (lf 4228112407) (lf 3375485) (lf 4228112407) (lf 4228112407)) (lf 7010609527555859234970) (lf 972894631594852500) (lf 140203773452495)) (node (node (lf 95119098552483) (lf 126456722931776) (lf 95119098552483) (lf 95119098552483)) (lf 140200686117039) (lf 139103322218715) (lf 140754468831452))) (node (node (node (lf 14161191059) (lf 3277079) (lf 14161191059) (lf 14161191059)) (lf 11879686309) (lf 15638077637) (lf 15369789635)) (node (node (lf 1269787) (lf 3490133) (lf 1269787) (lf 1269787)) (lf 1387141674136125460) (lf 8781650092566125297862) (lf 1908965)) (node (node (lf 53328528793625) (lf 102264782405656) (lf 53328528793625) (lf 53328528793625)) (lf 68723839311925) (lf 15101272217) (lf 15906513073)) (node (node (lf 2751782947) (lf 2031736) (lf 2751782947) (lf 2751782947)) (lf 141300197744829) (lf 9298167940976811344028) (lf 140204310388927))) (node (node (node (lf 10182981046451145187346) (lf 3457321) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 11879702699) (lf 6107521091) (lf 13134568226422339960868)) (node (node (lf 837756402579759250) (lf 3514795) (lf 837756402579759250) (lf 837756402579759250)) (lf 4228276263) (lf 6107586579) (lf 1630363545496207402)) (node (node (lf 864779649745649816) (lf 123156577386536) (lf 864779649745649816) (lf 864779649745649816)) (lf 106115557138605) (lf 12765570287405265141786) (lf 2023603)) (node (node (lf 57727649128485) (lf 138553766936676) (lf 57727649128485) (lf 57727649128485)) (lf 9445602263833815416992) (lf 123710025195679) (lf 17249067201)))) (node (node (node (node (lf 17716936713) (lf 3350935) (lf 17716936713) (lf 17716936713)) (lf 3154468899) (lf 1459212463857246274) (lf 123710025212113)) (node (node (lf 10201784466) (lf 3424567) (lf 10201784466) (lf 10201784466)) (lf 12953460911) (lf 15906480331) (lf 131407143526599)) (node (node (lf 12684861589) (lf 3506547) (lf 12684861589) (lf 12684861589)) (lf 1531963) (lf 119311307530437) (lf 8523735143)) (node (node (lf 15235113123) (lf 119859250413626) (lf 15235113123) (lf 15235113123)) (lf 69823350956063) (lf 68725718605853) (lf 1121531562716496056))) (node (node (node (lf 13825851550) (lf 3162383) (lf 13825851550) (lf 13825851550)) (lf 7315234859) (lf 15503843527) (lf 9445746396616225063072)) (node (node (lf 101715631349909) (lf 3195205) (lf 101715631349909) (lf 101715631349909)) (lf 12550840499) (lf 7449731143) (lf 1621353597059760168)) (node (node (lf 10805829783) (lf 3473789) (lf 10805829783) (lf 10805829783)) (lf 846779546229620890) (lf 66526963769429) (lf 17248936173)) (node (node (lf 125905692565667) (lf 1736788) (lf 125905692565667) (lf 125905692565667)) (lf 864796144299262110) (lf 121510733455517) (lf 1153060608667254972))) (node (node (node (lf 12013756563) (lf 3244315) (lf 12013756563) (lf 12013756563)) (lf 15906218149) (lf 15637979273) (lf 1035953273856082082)) (node (node (lf 10404224882845128286226) (lf 3277145) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 101716973740197) (lf 14027448525) (lf 15638241449)) (node (node (lf 53330676293661) (lf 119856968712216) (lf 53330676293661) (lf 53330676293661)) (lf 68723570810909) (lf 1794139) (lf 1153052362330144976)) (node (node (lf 6912598055) (lf 125358956118106) (lf 6912598055) (lf 6912598055)) (lf 106115691323553) (lf 1826911) (lf 1153061708850118846))) (node (node (node (lf 99516339626131) (lf 3244331) (lf 99516339626131) (lf 99516339626131)) (lf 11745452199) (lf 120410416439491) (lf 128108474179749)) (node (node (lf 2214830107) (lf 3457381) (lf 2214830107) (lf 2214830107)) (lf 170428463366166) (lf 14698569923) (lf 8389501029)) (node (node (lf 1008911880453062808) (lf 138549740404776) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 139101174472861) (lf 121510733373595) (lf 135255098540210)) (node (node (lf 97318121824421) (lf 139653412798566) (lf 97318121824421) (lf 97318121824421)) (lf 6644342851) (lf 140202699612319) (lf 141304224751809)))) (node (node (node (node (lf 630813) (lf 3514795) (lf 630813) (lf 630813)) (lf 96218878664867) (lf 15369543875) (lf 141302345490649)) (node (node (lf 18143619768341) (lf 3440955) (lf 18143619768341) (lf 18143619768341)) (lf 12953460905) (lf 14832738501) (lf 135805189808295)) (node (node (lf 1302559) (lf 3408249) (lf 1302559) (lf 1302559)) (lf 11584834534455804051482) (lf 117112149942421) (lf 8523735087)) (node (node (lf 55528088969251) (lf 136351925076026) (lf 55528088969251) (lf 55528088969251)) (lf 69823216705583) (lf 68725987057741) (lf 208915598770268))) (node (node (node (lf 3422724115) (lf 3293455) (lf 3422724115) (lf 3422724115)) (lf 4094009381) (lf 14564253893) (lf 6778806339)) (node (node (lf 101715631349897) (lf 3342667) (lf 101715631349897) (lf 101715631349897)) (lf 12550824083) (lf 14966989007) (lf 128108608659625)) (node (node (lf 12819095707) (lf 3383707) (lf 12819095707) (lf 12819095707)) (lf 68723839311931) (lf 1549291054346960920) (lf 16040927441)) (node (node (lf 125906229469349) (lf 126458065109076) (lf 125906229469349) (lf 125906229469349)) (lf 1144019321196232862) (lf 139103322218709) (lf 210015244632126))) (node (node (node (lf 29138736029715) (lf 3277089) (lf 29138736029715) (lf 29138736029715)) (lf 3288719399) (lf 972891882010476680) (lf 59930162520101)) (node (node (lf 120407194837147) (lf 3277149) (lf 120407194837147) (lf 120407194837147)) (lf 103916265447573) (lf 1712333) (lf 16712016041)) (node (node (lf 123705863954589) (lf 136349643374616) (lf 123705863954589) (lf 123705863954589)) (lf 106115557187757) (lf 51133398278171) (lf 1153052362061512880)) (node (node (lf 127005338443943) (lf 139652607492186) (lf 127005338443943) (lf 127005338443943)) (lf 141300197728433) (lf 69825498701903) (lf 141304359002361))) (node (node (node (lf 117108525703317) (lf 3211569) (lf 117108525703317) (lf 117108525703317)) (lf 16040452263) (lf 1679437) (lf 1044961022799544484)) (node (node (lf 4093911069) (lf 3424615) (lf 4093911069) (lf 4093911069)) (lf 101716973658265) (lf 48933972369429) (lf 8389500973)) (node (node (lf 3422855203) (lf 116560312827956) (lf 3422855203) (lf 3422855203)) (lf 9298023808194401697964) (lf 999920078253801626) (lf 139654621749478)) (node (lf 101716168335497) (lf 14161584323) (lf 1144037465621381278) (lf 17249018081))))) (node (node (node (node (node (lf 548883) (lf 3162371) (lf 548883) (lf 548883)) (lf 8560118009301034123428) (lf 14161633475) (lf 53332690018337)) (node (node (lf 954862087250813074) (lf 3391797) (lf 954862087250813074) (lf 954862087250813074)) (lf 35737416605737) (lf 7315529805) (lf 61029942616103)) (node (node (lf 10805813403) (lf 3457387) (lf 10805813403) (lf 10805813403)) (lf 136902151184537) (lf 48933972254741) (lf 15906676909)) (node (node (lf 11208532131) (lf 126455917625396) (lf 11208532131) (lf 11208532131)) (lf 1564735) (lf 53332555817037) (lf 206716307046488))) (node (node (node (lf 13691617436) (lf 3227913) (lf 13691617436) (lf 13691617436)) (lf 95669055742114) (lf 15369609413) (lf 123709890896033)) (node (node (lf 10330573015638421454856) (lf 3350935) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 3557187619) (lf 5436465227) (lf 9076870068535266164902)) (node (node (lf 2080595991) (lf 3539321) (lf 2080595991) (lf 2080595991)) (lf 103916399648923) (lf 990910679573217476) (lf 16040911023)) (node (node (lf 55528894341157) (lf 119859653066816) (lf 55528894341157) (lf 55528894341157)) (lf 106115691405487) (lf 105181121531399715324264476) (lf 1711436585126035516))) (node (node (node (lf 10134659219) (lf 3277077) (lf 10134659219) (lf 10134659219)) (lf 11611234469) (lf 15638143175) (lf 811075)) (node (node (lf 7969822186296669536392) (lf 3375445) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 29140480991253) (lf 14966972615) (lf 136904835915945)) (node (node (lf 8191210140627843104918) (lf 3539327) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723570860061) (lf 14564368537) (lf 17248919785)) (node (node (lf 1026919682631049378) (lf 1835104) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 1441187619047604256) (lf 139103053717661) (lf 141304358953183))) (node (node (node (lf 46732801155093) (lf 3162407) (lf 46732801155093) (lf 46732801155093)) (lf 4228243495) (lf 1663051) (lf 13134568226422340206628)) (node (node (lf 120407194820755) (lf 3408225) (lf 120407194820755) (lf 120407194820755)) (lf 828761849185206420) (lf 5704933443) (lf 7449894987)) (node (node (lf 123705863938201) (lf 116559507521576) (lf 123705863938201) (lf 123705863938201)) (lf 139100906021045) (lf 12765570287955625000986) (lf 203416228479026)) (node (node (lf 1384489) (lf 139653010145376) (lf 1384489) (lf 1384489)) (lf 9445602264933595545760) (lf 12913288357382577569822) (lf 141304358969569)))) (node (node (node (node (lf 1597587) (lf 3227907) (lf 1597587) (lf 1597587)) (lf 8560118009301034107016) (lf 46734412128323) (lf 12986944728738600452128)) (node (node (lf 2080579607) (lf 3522869) (lf 2080579607) (lf 2080579607)) (lf 11879702701) (lf 14027432139) (lf 13208337187768711561254)) (node (node (lf 10805813397) (lf 3391859) (lf 10805813397) (lf 10805813397)) (lf 1116998273120764056) (lf 12544182333624451366932) (lf 139104127590573)) (node (node (lf 11476983971) (lf 105565599039546) (lf 11476983971) (lf 11476983971)) (lf 4362592287) (lf 68725718605909) (lf 1153058410315186392))) (node (node (node (lf 1433759) (lf 3260685) (lf 1433759) (lf 1433759)) (lf 1417261) (lf 1630279) (lf 9445746397716005191840)) (node (node (lf 101715631349911) (lf 3522881) (lf 101715631349911) (lf 101715631349911)) (lf 417811) (lf 6375989323) (lf 57731273498665)) (node (node (lf 6375596055) (lf 3391869) (lf 6375596055) (lf 6375596055)) (lf 855787295844221098) (lf 990909030104334484) (lf 140203773452463)) (node (node (lf 99517145063587) (lf 136352327729216) (lf 99517145063587) (lf 99517145063587)) (lf 140200686117023) (lf 123709890977949) (lf 140754468831420))) (node (node (node (lf 10403111059) (lf 3490073) (lf 10403111059) (lf 10403111059)) (lf 12685025453) (lf 14027366537) (lf 15369789603)) (node (node (lf 50031738724379) (lf 3539285) (lf 50031738724379) (lf 50031738724379)) (lf 1387137825643986964) (lf 1712209) (lf 15638241449)) (node (node (lf 53330676293663) (lf 105563317338136) (lf 53330676293663) (lf 53330676293663)) (lf 68723839311917) (lf 136904298930329) (lf 17248886993)) (node (node (lf 56628003282983) (lf 2064508) (lf 56628003282983) (lf 56628003282983)) (lf 106115691389105) (lf 9298167940976811278492) (lf 140204310257855))) (node (node (node (lf 86321931657363) (lf 3522857) (lf 86321931657363) (lf 86321931657363)) (lf 11879702695) (lf 12175256455500821782594) (lf 128108474425541)) (node (node (lf 981871590655615122) (lf 3375461) (lf 981871590655615122) (lf 981871590655615122)) (lf 170428463464486) (lf 14698586323) (lf 1630362445313294378)) (node (node (lf 1008894837821505688) (lf 125355600674856) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 106115557138589) (lf 122610379350227) (lf 1859795)) (node (node (lf 10920688686960707141640) (lf 139653278580836) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 4765294659) (lf 140202833862863) (lf 141304358772929)))) (node (node (node (node (lf 17717067785) (lf 3416479) (lf 17717067785) (lf 17717067785)) (lf 3959808043) (lf 1459221259950268482) (lf 141302345490653)) (node (node (lf 10604445847) (lf 3522871) (lf 10604445847) (lf 10604445847)) (lf 106114751766697) (lf 14027432133) (lf 135805726941383)) (node (node (lf 14832345237) (lf 3539315) (lf 14832345237) (lf 14832345237)) (lf 34638710399027) (lf 119311307530389) (lf 7449927759)) (node (node (lf 8338730055520019054755) (lf 123157785346106) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 4228341807) (lf 53332555767885) (lf 1153058409375531192))) (node (node (node (lf 1204243) (lf 3211535) (lf 1204243) (lf 1204243)) (lf 3288703013) (lf 127007486173379) (lf 1859683)) (node (node (lf 119307817394325) (lf 3227973) (lf 119307817394325) (lf 119307817394325)) (lf 12148170915) (lf 7449862223) (lf 15638257893)) (node (node (lf 12819112095) (lf 3506557) (lf 12819112095) (lf 12819112095)) (lf 855786745484361882) (lf 53332287332377) (lf 16040960209)) (node (node (lf 125906229436579) (lf 119860995244116) (lf 125906229436579) (lf 125906229436579)) (lf 1144019871287689390) (lf 139103053766861) (lf 2089087))) (node (node (node (lf 14161240211) (lf 3277083) (lf 14161240211) (lf 14161240211)) (lf 15906349229) (lf 15638143185) (lf 1876069)) (node (node (lf 10404368998033204142098) (lf 3359067) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 101716973740181) (lf 1712335) (lf 2040041)) (node (node (lf 53330676293657) (lf 123155503644696) (lf 53330676293657) (lf 53330676293657)) (lf 95507501207548606221221916) (lf 52233044189259) (lf 1153052362330144944)) (node (node (lf 10847144907794660253730) (lf 126458467762266) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 141300197744801) (lf 53332690034767) (lf 1153061708849987774))) (node (node (node (lf 117108525670547) (lf 3309867) (lf 117108525670547) (lf 117108525670547)) (lf 12819226795) (lf 113263389532354) (lf 130307497435301)) (node (node (lf 1946378261) (lf 3539301) (lf 1946378261) (lf 1946378261)) (lf 106115288703145) (lf 14698569875) (lf 7315693645)) (node (node (lf 1335331) (lf 139649252048936) (lf 1335331) (lf 1335331)) (lf 139100905971885) (lf 122610245066907) (lf 17114800375)) (node (node (lf 101716168335525) (lf 138555109113976) (lf 101716168335525) (lf 101716168335525)) (lf 6644392003) (lf 1144037465621479630) (lf 17249050849)))) (node (node (node (node (lf 147339658756124) (lf 3547567) (lf 147339658756124) (lf 147339658756124)) (lf 102816082665643) (lf 117111747289283) (lf 123710025179297)) (node (node (lf 13745439023113) (lf 3522875) (lf 13745439023113) (lf 13745439023113)) (lf 864788446912544936) (lf 15906480325) (lf 9076870068535266394310)) (node (node (lf 2214846491) (lf 3424633) (lf 2214846491) (lf 2214846491)) (lf 11584825526706189451290) (lf 121510599237829) (lf 69826438291535)) (node (node (lf 55528894275619) (lf 138550948364346) (lf 55528894275619) (lf 55528894275619)) (lf 69823216705567) (lf 68725987057693) (lf 208915598770236))) (node (node (node (lf 1812127763) (lf 3326223) (lf 1812127763) (lf 1812127763)) (lf 7315234853) (lf 15637995717) (lf 6778806307)) (node (node (lf 119309428072601) (lf 3178833) (lf 119309428072601) (lf 119309428072601)) (lf 837768498751226002) (lf 16040730831) (lf 16712016103)) (node (node (lf 14966579355) (lf 3408255) (lf 14966579355) (lf 14966579355)) (lf 33539064504365) (lf 15101272277) (lf 16040927409)) (node (node (lf 125906229502117) (lf 136353669906516) (lf 125906229502117) (lf 125906229502117)) (lf 1581121) (lf 123709890928797) (lf 210015244501054))) (node (node (node (lf 46730922074131) (lf 3522851) (lf 46730922074131) (lf 46730922074131)) (lf 4228259887) (lf 1044949476048404616) (lf 55531981545509)) (node (node (lf 102814874558611) (lf 3342685) (lf 102814874558611) (lf 102814874558611)) (lf 101716973625493) (lf 15101206733) (lf 7449976907)) (node (node (lf 106113677910169) (lf 138548666662936) (lf 106113677910169) (lf 106113677910169)) (lf 106115557187741) (lf 52232909905947) (lf 1153051262549885104)) (node (node (lf 127005338427555) (lf 125359358771296) (lf 127005338427555) (lf 127005338427555)) (lf 141300197728417) (lf 69825498701855) (lf 17249067261))) (node (node (node (lf 117110136316053) (lf 3244337) (lf 117110136316053) (lf 117110136316053)) (lf 16040583343) (lf 5436448843) (lf 1062975421309026468)) (node (node (lf 6241394717) (lf 3457383) (lf 6241394717) (lf 6241394717)) (lf 136901614280873) (lf 51132995625029) (lf 68726792429645)) (node (node (lf 6644080675) (lf 1474612) (lf 6644080675) (lf 6644080675)) (lf 9298023808194401697948) (lf 990912328639266970) (lf 2039929)) (node (lf 101716705222821) (lf 15235326147) (lf 1144036915530023070) (lf 17249018049))))) (node (node (node (node (node (lf 548899) (lf 3187075) (lf 548899) (lf 548899)) (lf 8560081976655523119240) (lf 15235375299) (lf 53332555800609)) (node (node (lf 954862087519248530) (lf 3424565) (lf 954862087519248530) (lf 954862087519248530)) (lf 1369121227842879528) (lf 6241755205) (lf 61029808365607)) (node (node (lf 10537361557) (lf 3285391) (lf 10537361557) (lf 10537361557)) (lf 136901614182553) (lf 51132995510293) (lf 16980484301)) (node (node (lf 11476967587) (lf 136351522422836) (lf 11476967587) (lf 11476967587)) (lf 4362592315) (lf 68725987057755) (lf 206716307046488))) (node (node (node (lf 647199) (lf 3178765) (lf 647199) (lf 647199)) (lf 102266259734699) (lf 15369674949) (lf 141302345474209)) (node (node (lf 10330573015638421438472) (lf 3375425) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 3557187603) (lf 5436465223) (lf 9076870067985174806694)) (node (node (lf 4228112411) (lf 3187075) (lf 4228112411) (lf 4228112411)) (lf 105015911276699) (lf 8117540287063797563540) (lf 17114718415)) (node (node (lf 10773132750418941878306) (lf 123158187999296) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 106115691405471) (lf 123709890978005) (lf 141304224653501))) (node (node (node (lf 10403094675) (lf 3211543) (lf 10403094675) (lf 10403094675)) (lf 12684992683) (lf 14564253833) (lf 811043)) (node (node (lf 7969822190145161576584) (lf 3391829) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 33538661720085) (lf 16040714439) (lf 15638257833)) (node (node (lf 1318945) (lf 92369177608216) (lf 1318945) (lf 1318945)) (lf 35738221977645) (lf 136903762026649) (lf 17248919761)) (node (node (lf 1026919682631073957) (lf 1867876) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 1441187618913386528) (lf 9298167940976811344076) (lf 141304358953151))) (node (node (node (lf 46732801187861) (lf 3211559) (lf 46732801187861) (lf 46732801187861)) (lf 7449468967) (lf 6107537483) (lf 13134550210374361710628)) (node (node (lf 120409073901723) (lf 3440993) (lf 120409073901723) (lf 120409073901723)) (lf 846776247694688404) (lf 5704933395) (lf 7449894955)) (node (node (lf 123708011454621) (lf 1376296) (lf 123708011454621) (lf 123708011454621)) (lf 139100906021037) (lf 12765570287955624935450) (lf 2023651)) (node (node (lf 26940786663461) (lf 126459138850916) (lf 26940786663461) (lf 26940786663461)) (lf 9445602264933595480224) (lf 123710025195727) (lf 141304358969537)))) (node (node (node (node (lf 1597603) (lf 3260675) (lf 1597603) (lf 1597603)) (lf 1400875) (lf 55531042021443) (lf 12986944728738332016672)) (node (node (lf 1252017190694215698) (lf 3359031) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 106114751783081) (lf 13758980293) (lf 13208364209916567142438)) (node (node (lf 12684894365) (lf 3424627) (lf 12684894365) (lf 12684894365)) (lf 1116994424494424216) (lf 12544200348022960848916) (lf 1135037413527748780)) (node (node (lf 12013854883) (lf 116560715481146) (lf 12013854883) (lf 12013854883)) (lf 8523358271) (lf 51133398294557) (lf 1153058410315186360))) (node (node (node (lf 1695903) (lf 3293453) (lf 1695903) (lf 1695903)) (lf 3020251173) (lf 13893165251) (lf 9445746397716005126304)) (node (node (lf 119307817394327) (lf 3547567) (lf 119307817394327) (lf 119307817394327)) (lf 3959840803) (lf 7449731147) (lf 66527500754985)) (node (node (lf 6375858207) (lf 3416479) (lf 6375858207) (lf 6375858207)) (lf 855787295844221082) (lf 990910679573102740) (lf 1144045712428351662)) (node (node (lf 125905424130211) (lf 138551351017536) (lf 125905424130211) (lf 125905424130211)) (lf 140200551866543) (lf 121510733455565) (lf 140754468700348))) (node (node (node (lf 12013723795) (lf 3162395) (lf 12013723795) (lf 12013723795)) (lf 15906250925) (lf 15638143173) (lf 15504007363)) (node (node (lf 50031738740763) (lf 3178841) (lf 50031738740763) (lf 50031738740763)) (lf 11363464594523139899412) (lf 184723389923404) (lf 16712016101)) (node (node (lf 35736342732825) (lf 116558433779736) (lf 35736342732825) (lf 35736342732825)) (lf 68723839311901) (lf 16711884953) (lf 17248886961)) (node (node (lf 6912548903) (lf 2080894) (lf 6912548903) (lf 6912548903)) (lf 106115691389089) (lf 9298154428528259072156) (lf 140203773386943))) (node (node (node (lf 99516071190675) (lf 3162411) (lf 99516071190675) (lf 99516071190675)) (lf 12819243183) (lf 120410416455883) (lf 130307497681061)) (node (node (lf 981886983818403986) (lf 3391845) (lf 981886983818403986) (lf 981886983818403986)) (lf 170428463464470) (lf 14295916739) (lf 1630363544824922154)) (node (node (lf 1008911880453079196) (lf 126455112319016) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 139101174472885) (lf 122610379350219) (lf 1859763)) (node (node (lf 10920940892388331929636) (lf 136354877866086) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 5033730115) (lf 140202833862815) (lf 17249050873)))) (node (node (node (node (lf 11342651529) (lf 3449251) (lf 11342651529) (lf 11342651529)) (lf 3959775267) (lf 13758931139) (lf 123710025212065)) (node (node (lf 10604437650) (lf 3359035) (lf 10604437650) (lf 10604437650)) (lf 11879686313) (lf 14832771277) (lf 135805726941351)) (node (node (lf 14832607389) (lf 3252619) (lf 14832607389) (lf 14832607389)) (lf 34638710399019) (lf 121510330785989) (lf 7449927727)) (node (node (lf 1351717) (lf 125356808634426) (lf 1351717) (lf 1351717)) (lf 4228341791) (lf 68725987057749) (lf 2072701))) (node (node (node (lf 1543675923) (lf 3244303) (lf 1543675923) (lf 1543675923)) (lf 4094042157) (lf 126457663250626) (lf 6913040483)) (node (node (lf 101715094446217) (lf 3342661) (lf 101715094446217) (lf 101715094446217)) (lf 12148170899) (lf 14027448523) (lf 136904835916005)) (node (node (lf 14966595743) (lf 3539325) (lf 14966595743) (lf 14966595743)) (lf 1548349) (lf 66526426865689) (lf 16040960177)) (node (node (lf 99517413531813) (lf 123159530176596) (lf 99517413531813) (lf 99517413531813)) (lf 1144019871287689374) (lf 139103053766813) (lf 69826438225983))) (node (node (node (lf 7748434236364146507923) (lf 3178785) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 8707709976289488486564) (lf 14564335753) (lf 57731139264549)) (node (node (lf 87421711769747) (lf 3391835) (lf 87421711769747) (lf 87421711769747)) (lf 103915996995733) (lf 15101206735) (lf 16712016041)) (node (node (lf 10625612834976808796184) (lf 125354526933016) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 95509714830349899919622172) (lf 52233044189211) (lf 1071986469257216176)) (node (node (lf 96218610196643) (lf 136354072559706) (lf 96218610196643) (lf 96218610196643)) (lf 106115557171377) (lf 69825498701915) (lf 1153061708313116862))) (node (node (node (lf 117110136283283) (lf 3457325) (lf 117110136283283) (lf 117110136283283)) (lf 16040452267) (lf 119860593524939) (lf 1062977070778040516)) (node (node (lf 6241361947) (lf 3359079) (lf 6241361947) (lf 6241361947)) (lf 106115288703129) (lf 981901281160872082) (lf 7315693613)) (node (node (lf 2617548835) (lf 102266661453876) (lf 2617548835) (lf 2617548835)) (lf 139100905971869) (lf 999920078253867210) (lf 16712130791)) (node (node (lf 92919941079177) (lf 139654620758136) (lf 92919941079177) (lf 92919941079177)) (lf 13356277955) (lf 1008928926708908190) (lf 17249050817)))) (node (node (node (node (lf 1417373) (lf 3383707) (lf 1417373) (lf 1417373)) (lf 102815948431523) (lf 125907840311491) (lf 141302345490641)) (node (node (lf 48929945346069) (lf 3178813) (lf 48929945346069) (lf 48929945346069)) (lf 1466419) (lf 15906611405) (lf 9076870068535266394278)) (node (node (lf 2214846487) (lf 3449251) (lf 2214846487) (lf 2214846487)) (lf 11584834533905444192282) (lf 121510599237781) (lf 69826438291503)) (node (node (lf 29140078370853) (lf 139650460008506) (lf 29140078370853) (lf 29140078370853)) (lf 8523341871) (lf 68725718556749) (lf 208915598639164))) (node (node (node (lf 5570224147) (lf 3490067) (lf 5570224147) (lf 5570224147)) (lf 7315365933) (lf 13356277897) (lf 843875)) (node (node (lf 6789122479188201341064) (lf 3211601) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1482805) (lf 13893198023) (lf 1908967)) (node (node (lf 12819095703) (lf 3441023) (lf 12819095703) (lf 12819095703)) (lf 33539064504349) (lf 136904298930389) (lf 17248936145)) (node (node (lf 810742502202319010) (lf 138552693194836) (lf 810742502202319010) (lf 810742502202319010)) (lf 35738356260913) (lf 139103322218701) (lf 1720444884026638398))) (node (node (node (lf 46732801122323) (lf 3178789) (lf 46732801122323) (lf 46732801122323)) (lf 7449485359) (lf 1044953874094915720) (lf 59930430971941)) (node (node (lf 120407060603027) (lf 3318163) (lf 120407060603027) (lf 120407060603027)) (lf 103915996881045) (lf 1843409) (lf 7315677259)) (node (node (lf 123705863954585) (lf 139648178307096) (lf 123705863954585) (lf 123705863954585)) (lf 139101174472891) (lf 52232909840411) (lf 811091)) (node (node (lf 95668787273890) (lf 126458870415456) (lf 95668787273890) (lf 95668787273890)) (lf 106115288670369) (lf 69825364451407) (lf 141304359002337))) (node (node (node (lf 117110136348821) (lf 3260721) (lf 117110136348821) (lf 117110136348821)) (lf 8781505959783715651750) (lf 5167996997) (lf 1062977070777794724)) (node (node (lf 4093878293) (lf 3342697) (lf 4093878293) (lf 4093878293)) (lf 136901614280857) (lf 51132995624981) (lf 68726792429613)) (node (node (lf 2886000675) (lf 119858847760436) (lf 2886000675) (lf 2886000675)) (lf 9298023808194401632412) (lf 999919527894007962) (lf 206716307046488)) (node (lf 97318121808009) (lf 13624729795) (lf 1843297) (lf 141303956119745))))) (node (node (node (node (node (lf 141841429446674) (lf 3195139) (lf 141841429446674) (lf 141841429446674)) (lf 8560118005452542083208) (lf 8338874188302428700867) (lf 12986944728738600517712)) (node (node (lf 954862087519273109) (lf 3473717) (lf 954862087519273109) (lf 954862087519273109)) (lf 1369129474381430828) (lf 7315497029) (lf 13208364209916567371846)) (node (node (lf 12684861595) (lf 3482023) (lf 12684861595) (lf 12684861595)) (lf 864792845361676440) (lf 12544200349672429731908) (lf 16980484269)) (node (node (lf 12013838499) (lf 138550545711156) (lf 12013838499) (lf 12013838499)) (lf 69823350956091) (lf 53332555816989) (lf 141303956300009))) (node (node (node (lf 647215) (lf 3195149) (lf 647215) (lf 647215)) (lf 102266125508770) (lf 125908377247941) (lf 9445746397716005191888)) (node (node (lf 101715094462613) (lf 3408193) (lf 101715094462613) (lf 101715094462613)) (lf 483379) (lf 6376005711) (lf 1908841)) (node (node (lf 6375596059) (lf 3219847) (lf 6375596059) (lf 6375596059)) (lf 105015911211163) (lf 990910679573217428) (lf 17114718383)) (node (node (lf 10773348923201055662114) (lf 125357211287616) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 140200686117051) (lf 123709890977997) (lf 139104127525053))) (node (node (node (lf 12013707411) (lf 3227927) (lf 12013707411) (lf 12013707411)) (lf 15906218155) (lf 14564335813) (lf 15504023779)) (node (node (lf 7969822190145161560200) (lf 3424597) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1387141674136125476) (lf 16040845519) (lf 16712016101)) (node (node (lf 35736342749209) (lf 98966247473176) (lf 35736342749209) (lf 35736342749209)) (lf 35738221977629) (lf 16711950553) (lf 17248919729)) (node (node (lf 1368103) (lf 1884262) (lf 1368103) (lf 1368103)) (lf 106115691421857) (lf 8265136760400524181660) (lf 141304358756543))) (node (node (node (lf 10182836931263069331474) (lf 3408169) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 7449600047) (lf 6107553867) (lf 13134568224772871192612)) (node (node (lf 120409073868947) (lf 3490145) (lf 120409073868947) (lf 120409073868947)) (lf 846777897163456660) (lf 6107586627) (lf 1630363545496207434)) (node (node (lf 123708011454617) (lf 119858042454056) (lf 123708011454617) (lf 123708011454617)) (lf 139100906021021) (lf 12765561280206010400794) (lf 2023635)) (node (node (lf 57727649128487) (lf 136354743648356) (lf 57727649128487) (lf 57727649128487)) (lf 9445602264933327044768) (lf 140202833862875) (lf 17249067233)))) (node (node (node (node (lf 13020446866) (lf 3326211) (lf 13020446866) (lf 13020446866)) (lf 3959791659) (lf 55531042086981) (lf 12986944727638820388896)) (node (node (lf 87421443301523) (lf 3408183) (lf 87421443301523) (lf 87421443301523)) (lf 11879702697) (lf 14832738507) (lf 13208364209366475784230)) (node (node (lf 14832378013) (lf 3473779) (lf 14832378013) (lf 14832378013)) (lf 1116998273120665752) (lf 12544200349672429617172) (lf 1957999)) (node (node (lf 15235080355) (lf 1523770) (lf 15235080355) (lf 15235080355)) (lf 69823350956079) (lf 68725718605901) (lf 1153058410315055288))) (node (node (node (lf 1695919) (lf 3326221) (lf 1695919) (lf 1695919)) (lf 4094009387) (lf 15503777987) (lf 9445746397715736690848)) (node (node (lf 119309428007063) (lf 3178821) (lf 119309428007063) (lf 119309428007063)) (lf 3959840787) (lf 6375989319) (lf 66527500738601)) (node (node (lf 10805829787) (lf 3441021) (lf 10805829787) (lf 10805829787)) (lf 855787295844155546) (lf 1777753) (lf 16040960233)) (node (node (lf 99517413499043) (lf 139650862661696) (lf 99517413499043) (lf 99517413499043)) (lf 140200551866527) (lf 139103053766869) (lf 139104060407996))) (node (node (node (lf 14161207443) (lf 3195163) (lf 14161207443) (lf 14161207443)) (lf 12684992677) (lf 14564237449) (lf 15504007331)) (node (node (lf 50031738707987) (lf 3227993) (lf 50031738707987) (lf 50031738707987)) (lf 1387141674136010772) (lf 14027448525) (lf 136904835899561)) (node (node (lf 53328528777241) (lf 1245208) (lf 53328528777241) (lf 53328528777241)) (lf 68723570810925) (lf 1117015867454554264) (lf 17248690353)) (node (node (lf 6912532515) (lf 123159932829786) (lf 6912532515) (lf 6912532515)) (lf 141300197744825) (lf 9298167940976408625308) (lf 1153061708850118878))) (node (node (node (lf 117108257235091) (lf 3195179) (lf 117108257235091) (lf 117108257235091)) (lf 16040468655) (lf 120410282221763) (lf 125909316706469)) (node (node (lf 1286173) (lf 3424613) (lf 1286173) (lf 1286173)) (lf 170427658059798) (lf 14295916691) (lf 1941613)) (node (node (lf 1008911880453079192) (lf 136350717116456) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 139101174472877) (lf 122610379350171) (lf 1728691)) (node (node (lf 10920940888539839889416) (lf 138553901154406) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 5570601027) (lf 140202699612367) (lf 141304224751841)))) (node (node (node (node (lf 11275534473) (lf 3482023) (lf 11275534473) (lf 11275534473)) (lf 10994520702001000833058) (lf 14295802051) (lf 123710025179345)) (node (node (lf 1253401) (lf 3391803) (lf 1253401) (lf 1253401)) (lf 12953460909) (lf 15906513101) (lf 131407143297191)) (node (node (lf 8117414157133615939732) (lf 3375481) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 11584834534455804051498) (lf 121510330785941) (lf 8523735119)) (node (node (lf 29139809902627) (lf 126456320278586) (lf 29139809902627) (lf 29139809902627)) (lf 8523341883) (lf 53332555767837) (lf 68726792364093))) (node (node (node (lf 1812111379) (lf 3260687) (lf 1812111379) (lf 1812111379)) (lf 7315267629) (lf 14027382981) (lf 827491)) (node (node (lf 119309428007061) (lf 3162443) (lf 119309428007061) (lf 119309428007061)) (lf 12550824099) (lf 14027448519) (lf 15638257893)) (node (node (lf 10671579287) (lf 3359103) (lf 10671579287) (lf 10671579287)) (lf 35738222026805) (lf 66526963769369) (lf 17248936169)) (node (node (lf 125905692598437) (lf 125358553464916) (lf 125905692598437) (lf 125905692598437)) (lf 1144019871287591070) (lf 123709890928845) (lf 210015244632158))) (node (node (node (lf 1220629) (lf 3211553) (lf 1220629) (lf 1220629)) (lf 3288719403) (lf 1044953874766020804) (lf 59930162520133)) (node (node (lf 102815008792731) (lf 3440987) (lf 102815008792731) (lf 102815008792731)) (lf 103916265447589) (lf 15101206733) (lf 1908905)) (node (node (lf 10625756950164884652056) (lf 126454038577176) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 106115557187765) (lf 51133398278219) (lf 1153052362329948336)) (node (node (lf 127004935774371) (lf 138553095848026) (lf 127004935774371) (lf 127004935774371)) (lf 106115557171361) (lf 53332690034719) (lf 1148553160883421374))) (node (node (node (lf 99516339658901) (lf 3178801) (lf 99516339658901) (lf 99516339658901)) (lf 12819226791) (lf 119860593516738) (lf 1062977070778040484)) (node (node (lf 2214830101) (lf 3408231) (lf 2214830101) (lf 2214830101)) (lf 136902151184565) (lf 1744981) (lf 8389501005)) (node (node (lf 2885984291) (lf 105565196386356) (lf 2885984291) (lf 2885984291)) (lf 7084401006900703232156) (lf 999920078253867162) (lf 17114783975)) (node (node (lf 101716705222823) (lf 139654889193596) (lf 101716705222823) (lf 101716705222823)) (lf 13624713411) (lf 1144037465621479582) (lf 141304224555201)))) (node (node (node (node (lf 1679517) (lf 3178761) (lf 1679517) (lf 1679517)) (lf 102816082649251) (lf 125908377182403) (lf 123710025113761)) (node (node (lf 48930482233365) (lf 3277117) (lf 48930482233365) (lf 48930482233365)) (lf 434227) (lf 8707854109071898132676) (lf 8781695141208057757862)) (node (node (lf 4228128799) (lf 3473785) (lf 4228128799) (lf 4228128799)) (lf 105016045559979) (lf 119311307415701) (lf 17114718439)) (node (node (lf 55528357437477) (lf 116561118134336) (lf 55528357437477) (lf 55528357437477)) (lf 8523341855) (lf 68725718556701) (lf 1711436585126035516))) (node (node (node (lf 3422773267) (lf 3178773) (lf 3422773267) (lf 3422773267)) (lf 90673421238059478307651620) (lf 14564335815) (lf 6913024067)) (node (node (lf 7969714099905612644488) (lf 3244369) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 33538661834789) (lf 14966972619) (lf 15638257833)) (node (node (lf 14966579351) (lf 3473791) (lf 14966579351) (lf 14966579351)) (lf 68723570860085) (lf 123709622493337) (lf 17248936113)) (node (node (lf 1026915284316102818) (lf 139652204838996) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 1441187619047702576) (lf 139103322218653) (lf 1720444884026638398))) (node (node (node (lf 29139004497941) (lf 3227941) (lf 29139004497941) (lf 29139004497941)) (lf 4228243499) (lf 1044953874766020744) (lf 57731139018789)) (node (node (lf 120409073885339) (lf 3342687) (lf 120409073885339) (lf 120409073885339)) (lf 846777897163571364) (lf 1728595) (lf 7315677227)) (node (node (lf 123708011454623) (lf 102265856147496) (lf 123708011454623) (lf 123708011454623)) (lf 103916399665325) (lf 50033349713947) (lf 811059)) (node (node (lf 126455515512999) (lf 136354475212896) (lf 126455515512999) (lf 126455515512999)) (lf 7121298999747529801888) (lf 69825364451359) (lf 141304359002305))) (node (node (node (lf 810733705035423890) (lf 3309873) (lf 810733705035423890) (lf 810733705035423890)) (lf 1450033) (lf 7315497035) (lf 1892455)) (node (node (lf 6241361941) (lf 3359083) (lf 6241361941) (lf 6241361941)) (lf 106115288604825) (lf 46734814781461) (lf 16980484325)) (node (node (lf 3422871587) (lf 123157382692916) (lf 3422871587) (lf 3422871587)) (lf 9298010295745849426076) (lf 1810525) (lf 25233924200)) (node (lf 101716705222793) (lf 14161600707) (lf 53332690051161) (lf 17248821441))))))
set_option maxRecDepth 524288 in
private def p2441063 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2fe627980e897ef0bec3c64149829218325faca490cc5281e3b18a070f052fce2d487ac97e311cc2be4bef870e2afa5f6c7db0f552fae3ed87a897d32acc1674be7951e198a5f2c6510ee122ae4a183c11037206c4554be38e5a1d625f0c7110d0d2f7e5e48a09941223ba5eec6a90ef92f6e388868897b315fc2954bd785d607941df4bd5870a0bb25e9c5950f312f4637787ae979f138c2728a22979b18dc379840f0cc12f2e35d87ed0f192f26378879a978f0bac582889090cb001c4328807924e201a513ca2700512f1614f82ec97871bb4374847f08d52f063788a12977f052c1c583c2977b1b5c3ad4bbb80be0b225dcc33707812ede3878bb5839a1a225d9c2a1066e0b1a49bc917103a24dc5d8c71116a52096412801a975f14bc3c04bad86922ea25d5c33517531e745d3cad10f01282e505891a900b018c2844803900a200a5d2c92b17471bc43cc4ba186921e725cfc0630591083e10782150ac6158406580cf173b11a42328a2297372a8c33148b7924a22da1bdc3f7091a10a21bcc37b003a0de25ccc4eb0aed2b563fa8b97155a1c1456a4b978f5a1eac2e18b06972b207449b8a149647136c5914aad86e22ab25c9c497092619d25c8c723171f076c34e4b8d971a16f438487a8971b2b743d487ab0b7e2ab25c5c49d004616fc3864b898a8e270a5c3c49908512e16391875896ff2dec384870b16fd2e0e323867897032dec383870516ff28c40118b7d86e21eb25bdc7a90f560dbc5184b798baa2752518c5b514612dde26084b50eb12dd639284d30eb12dce2a4862e96e310c434d4b6f8ed614a252fc72314bd2db635e869c966f247c3bf488b91162cdc3bf4b6b851e1d62550c38d15412da63ad826f0ea12d9e40988e30c11291e48c877c91db291c4764b6592321dfa5b1cafb0ef92d8621887210d352d7e3778674948f291c3bf4b5d802a03125adc4250a592d6638f869c96af2aa448c4b55849e008a5a9c38d0f712d463cc8b4f953224a25a6c6cd0f212d2e49c88ea96930e343dd4b478a9a1e4a5a2c54d0f212d0e47a88ea96831d9459fc1b90d9619da59cc37506e62ce259ec53b0a4d2c2e2538b0a96770bcc55d4b398e0a008a59bc81b12452cd6158835705bd20ee179829907bd2046014881110752cce19f83189663039c1994b2f8e02008a435c81b10d52a86550877e965b1c6c3db4b2b953223aa594c6d90f212c9e2128674964b1c143ad4b238e021d6a583c705160d2c865048884963f28244634b1d8c6a1a2a58dc63d0d112c66419871900512c5e39487ce962b2a644704b1384ee00c240ac81511c92c4635d878a961f220c4534b0d8bb21834585c4a90f6d227644e8354910724b44414b09925a23b2583c7070045212e474884a960b2a043dc4b038da61e2a347c7110d1d2c062db8aff8842148a57ec88d1272229257dc81512352136492884c95f3246c48e88a895ef05041db4af58e2e1ee2579c02901a620cc427c927109d2bc6575888095df1c443db4aed8f022a6c3dd4aeb903a24dc3dd4ae986c60cb2573c4d50ead2b96213802290d30ce43ce4817902e21a2571c763110224e44844ae18e3e1d4a56fc6cd0f15106e20d852295bb1c2c0114adb8d862b66180878c95af1c7c3e84ad58b821ea2569c7850f3a2b4648c8acf925a24aa566c91915971614409892b0f392b2654c8880958f0e9c50b4ac5902623da561c6d9154d2b0636c878a957f17543dd4abd89ba18ba55dc29907d12ae6387869c956f1b643c64ab59036222a558cab111892ace4418ab190262abe48c8780955b0dbc01148c9923224b444182ca903320644644aab919223a44444aa9925a2312553c2fb0f212a961a48a66954723c44434aa1922e2a7e40e893714f52a7617981b904052a6e48b8a99927224da54bc419001d2a563c28687152723d448b4a918cca2a3e5248782951b16143ce4a8b926e207448b878095130c5c44ac81d11292a1e3ef87a8950b1ad43c54a838a821e2a540c91d127929fe17b8a7d8ff61e3253dc7110f7129e6212867a94ef137c2854a75948e220a539c7f90f1529c6150833f058d29be14f81cd05961a2c44088f5927223d2536c499004529ae31a866294d30da40114a4f891e293a533c29f126e24f440e88151102229444882c9078202641764a658cf219dc24d87030045298e2628a5494c3075c36186a094bf1c840184a5d8eea1dc252dc6370de21b9a52cc6370de2284c3738a57925223fe49c88fe94ab09ec0184a538ee61f843e74a51843e0cca527c4910f51293610d832e94971c943ed87ce949323b4523c92d123123ee48388fa948b073c0e88a0f941e001a521c0570a1129061638a3f832a19ea51ec32d028215da51dc0e70aed28e61d2832c91e3205c4784a37839a0baa51ac32d0ed21f42519c5f10bde00c2510c00703462882518c5b3004528be15b8a2d8572003a515c7730fb21f4a514c1c7032a064a513c833144b006c404c809104d200e40180069447001c510c01b100624944124a1f85d6287648b8a1b9272223250cc831124a22ea50bc2b106ae0cb250ac3970f71284e1a4879a942311c42034a0f8052201c4938832941b20cc0144a0b8f32282640a892e940f242449c8916940b109433c4a0380f614a2500c9fb0f0127fe0dc867893fb109429149fb939226c44fcc5311385) (ReplayFast.packedGroup 6 0x34e61cb87ba9a6f265c1538397062d17de01585f88be717dc01685f29a6b24544e44b8d827e0252551c64d0d35298617082e7056606fa49cc9db0a6e2552496c9db0b0a274248ec5851385245648a89c291bb237448e8798924f14a40898522924b0ad42778770923b1e6c19f897f0b0a25f248ac537129d243e00482b5121d244e590879a91d306144744911834229c2487c075121b0b8c170824f037d237646e87989217150463549078542068416349058a822d32474c243037923764c98585132123560cf8a6a91a71aac55148cf8fee2e32451c77514c1006e451801a800f228c003402991ba00a2415c9051055203e482880e901b2414406487d920a21f2405c915101522b648a88ce90bf245442f4847922a211a420c9151081208e48a882290df249c43748a1924a2282436c92510d9218e4928862906f247441b489b925a242a44bc92d11a921d6496889690b724e44694181915a060241ec8ad113501064748040847f241c11f476392261d8a41cc9110ec520de4868762905f243c3b1423f90ea08fa0c0c85b0301010641e8040805320e4014482b906e00a200dc82f003520a6414801a901f20ac00d4007901e001a406c80d000d202e40580069a6728044ef4c2380a2308a5f8c4f317e1311e2798c4697031fd45c04ca98c6a32a2347c63d0d1d2d1e1828b46996f1adc65b4ad98d9e2b62574c2b115d12d2e3558b4a9723193c5c84a618c9e2982675c24319d534c63f88cec9a5f0bdc59a4cd385e6334a649c48d192534b60d581b5044534ae0a983c09a5304542e78d2780420e02576c5d515d9349626384b90eb1348e3a984bb0eb5240e483890283eb07d422d4d21873a1ee268fc015018d34760db802295b71dd456d4885923a221268dcb2f0ea9240649689009a33040c1f14d098eee1f42419c7730fa1209e6868717005220cc49388271a121be437b801a9a2f108c33e4d158f0224ac48c4d1382760cb2418c8310051344612382229a1f05143074d0d8b36342e1a8879c9a131e6c3cc8351069e166400d4d0784ce09941754d05873e340e2ed87ba80bf017c1a882c89a0303fc1644cff945e0384196482d8036237441640e181c2003a67ec585136533ee3a984970eb133e609a83e699ef05941f24807900e001a67ac6750846173a43cc711137d202600d880910f133ce00d8411105222ce48a88b299e3096c12c82ea99df0cd419548b1917a249c4584ced86ba1eaa5a3c6d9168d33ae0c281c299d3005405e4ce78486088a672c18d03160caa622c76d0c963112671c5850f31338648e8885058d337e5a7879a925724b4495879a99bb090c1954cdb839e19043444cd989ae18a250cc4cd143200a266bc195058d335620c867499a706e459a4cd189ba1d6a667c12f020605aa666c13f0061332e3eb870f163533263ff8cc789ba1d62662c0231987108c33a4cc1927a1eda65fc0291062207a597c703165d308e0298c22997b198c3348639082132ee1538397063132e62ba8253020e293c0114cb78c8e0ed621886a087670ed401583b2960b24bc472859b0f3a03e430448f9960a23e265ac275044532ce53a82c69963170c2e08022995f16f42df8022995b007c010837699571dcc3f0878a99531aa43bf8a930d15329e17182df02220202652c2a719470e141754bf78daa2fda485c90b0ec532860d68676993f1c9c1d687d0993b0a3c393875899371b1c33e4c9984960dda551c1a115462d2a64bc00b001a31c264ac5770af2100c2394831924a20c2551caa3058d324e1fb8472992304445834c8f974e1e6248dc91d12361e02646c2a1058d322e3ec87730f9d231e48e88c691df24744774c898fca1e3a643c38d190132163fd8b1099030a7c6408ba0984318d43558c20990718f43888bb4990324bc44882ec98ff24dc3c04893915a224a63ec38307c931ee02880e898f30bfc1ef4bf18016012c5f84c778fb631d638f87770f9d31ce62f87ba98e30aec3b84c6f8efe246c48e893d15dd2c463ba8b1095031d8c3db8a81121931b660887b698d71b043c84c6983ae1a725d2c77f123224b45d24c678d6a1a72632c86918c724bc48e891b0efd31863dc8c5f95361dfa62ec77d16ae141a62dc7f30c5d316632381b90d7219e262bc3870f7113d6004800d09e93156364875a98a718dc3314835906a00a2628c6b30ce9313e37f8bec91cf23a44734c4d882e14a252bca570dd1312e111832e989310bc2034c478016039c5f84c4584460caa621c33f0f39204e409892b17413106353877e987f24d455a82c6987b0ac41964c3b856e088a61ccb4f0f3930de3cc8c35969e1eda619c79d18632b3c4714c2f853e0b1a616c0c90ac530ae1c187d0984b015c6124c2980ea0b9240ac5371029309e184807b061d3096204852898472d9c3b84b4b834229aa446cb4b111930860d08664983f14c43be4c1d8a621e0260dc6ef0cc130662998bfe982f018c1654c158c6a2ed2562c1cd0ec61a24562890a982724f4448c91d1121304649e8c0f923a23e2606c9411032141a281c2cb0a061992605c53500c62ac65588508981314d43c04c07866e0c62602c0b7015e0152484c917053e207640e89090ec52d9e004800b0ca123165b388c4902b054c3c08609102a246a601c3350f3930060d082ce97ff054c3044bfd8e1e1d525fdc1890ee1)) (q (ReplayFast.packedGroup 6 0x16d41bb87ab0496068438789c50d8e1d4a0a7c7ab0f520cd42bf853300c60b24444881911ce201428786090c0e36f40a78481104917ce2f98a15127a22146f24d739bc21eb22f9ca1512ca06842f985d90bb6379c6b94deb8b6a2df26f4c387134135ce49e88851bae15446b989a09bcb323419a8de49bcf2dfc4e2412382460bb22f9c9650f6e24f44a1881b0be637944d0836f06e2379a6eecddd1015379e5838a310f5137963d68de10f55378e2a68b109bc316d45834ddf8d8e1e326eec4e30c8620da587c0631a562c3c1644dd9897a0ff4239433b9286206c49d8875127a221419b83870aa232346ed833b1bb1376e19b814b07810cee19d82a1034608b44b5831716fe0e1c4b04dd9927a22146eb8943103624ec43a82a1070e0cdc6b983bf06320b24013887d806e034c429887d0509375e150833d1bab01941644d739286206c49d8875127a22141508387066e0c6418b82c9077e00dc06982571ae5371e04e8dc71395374e09a83e49ba30b2407983189aef19e433a81831aed373e212852a9b9b191c359867685032464491888310ea206c1404dc79b8e26c26c5c6370e32362a140c2a1070e0cdc1404dc786222e046e3488b83421abc4458c8c9b8f16bc3d687a904a613ac1bb8dc71971372e0d086689b3b250c40d893b10ea24f444282a1070e0cdc6ce4dc984c22bca140c2c906320efc69583c1006e03c41408069108220d265cc7ad0f5232e42bb4d9b806e366a6e3c107022215ec2958dc5897e324a6e1c5410a4d165e204850a8b27165c2c98a2497af0a845eb44ff85961d7427f86649b83060c0ee4dbf8e321ee26dec4e309ca200a6ddc66509fe0b2a2f9c891110a0a842f948058a6620126dcc063128936de6d7889b1b6b13a44054db3870e31ca6d8c1a1184b2c244418665184a0b2a5cac6ad0e221dfc5ca89169b5f190c6d6c4e71135317e62f87b69b5705141f24da9991a065433b4da7976607a41df4da58cf219d46bbc25103792f5e19d819d058d08fe27484e7019a283a04ec09d17ae273411f89fb1ade26c44e489c112f6270c27085810f02246448b89211552225c54c88e70a12158c3dd8063019a35da11fc23f13990a0e1078316847f35bc4d88965138225ec4e184e1054216043668a81138e1dd43c5852f1a7224f449d893f1282231c41b889711ce142428386430c8a083c2b085630c120194031805d0812203440184650dba03345c18859104a06540aa833b050608fa6d1c3971ad5363e08a85c697af02746c78bd71395368640d894297af27345eb897a9b3f07346b54d9786061e4a5ebcd6f12ca2f5c49e88911b2e0a841cb8a369b2f365c4e34d9d85920c6469583c101e200dc08d8d9b81a601a442088509b330e5c1764a818c7a1c445404d978d6a1dd45414d8f813a272c4e68d6f139225945eb893d15f61dfc35386ad084a363c4e34bd78f6e1c445eb89c69b2b1bfc33a4d9391362aba6c8c781122e2a6469c4d8f8dfe3636323867497af1bfc3c7c6b30c8e2c9a04ec09d138917ce1c3833717ae323204ec5f3062202743c74d8b8cc628343798a24813b13dc6b789cd12ca27044bd89c303420a8431b8d39127a25044428891106e239c27484e7072e0bac1768c8d0596072419e833b1016200c414883f0b0601a404c809d0c113626034880d108535c669c893d054e20da562c0cf14451e3e56283830f1e263c6b889c513f626c44e48965138225ec4e181a109c21e0460f89189ae335c42978773160535c66b889c49aeb18f44f240078826001c45a4d7193621dcc1c18965138225ec4e181a109c20a842c08c1f111e358c6ba88c29ac71424031894f0a9a1e2c3608a37138d2bc6153889a8f1f35bc4c7878f139a1eec49e8afb1ac627223c7c9b11ade27144e68965138225ec4e187bb03422bc427082a1127a24ec4d08837183e18d42978533138e253c3ba83030f1d2b165628d711b0f1dcc3e94d71931e25ec4d88d71138935de1cc83871aed361642388349ae327044b284e1054235bc6b8852f139a270c57885331342253c181878f0eea271c31a8d391b07226c49d4d719ade068427089cd1386307c6b84d818d821e326b8c93b1a71307e1508aa91106226c1658c8d0c7218ec032805d0676200c4128593182b103c2834ac59ae21f543878c15137625bc4f389d51332261427082a10fa61ddc4f686350d562b1260acd710faa1c3c4fd8c1f12be265435787810fa6247c3bb88fb182a265a60fc9b112f60a844e084e1183d35fe31e889a983f27144b289c30d5e307c3e989190eee35f644d8635138d35ee31b89c49ae327244c789cd1ade35c26bcc85502a935de27085810c0e1824585882b10b2055407880f70ac6142446388d69aeb18dc40e4af1870e2bc44834d73909e2832586c609161a164c5134d719a7224f457d8d62920f0cdc4834d6f939a270c6b6c5d5138135ae15382ea9ad3277c2c289d49acf12e4261845e9acb0e1419c83be9ac71dfc6b0c9c51abf1abc4b24d5d888e11343aa4d5b80fa0dac1704d59827603aa6abc13502d5355659780231aa7109c33d4d5184ea09e40c94d4f83b61a926a6c6bd0d35352e09f80929a93054c3054d47898610d25edc63d17b534f669c8d3c9a8335046a2c6f113d5350e09d80e89a8334ec4f54d3f8c6e1bc43304d3d9692262a69dc6370cc1) (q (ReplayFast.packedGroup 6 0x1bbc2bf8de70f021dfc29786a70a4e1dac33b4de79232245c43a855595320c642aa87ba9a6726d42c58c43125e2bec6994887884a2e0a04ec887013a0e5c57989c09af3307c304883101ee35e223dc0971c1e016469a85d5183e181c5068a25100e11ec27385609bcb043c0634b798b2a310c494889515320c5c3dc87bb15ea09842ed8de495e716142ea8c43169e1eea544c595188624bc4948afb153230745bc87ba910f379c54489bf09d625cc150809d067e2bcc4fa8887125e2214164891113d6015c4df85411bfd221e4df897309d62bcc4fa833f188637cc44388f1137e15042bf8523081227f458889eb184227c26fcc6350d5619926f9c57f05420b2402b8dc295e726fc150833f111627ac709833f111627ac4df8c430afe37e419f89bf111627ac1508dfa9513379c2a8809d1be625a41cb82a1067e2a244978929110a225454c82c906321ee43dd8af501e600dc38c812715e52a26150833f18861e6c2448a891c2e03d407f83190592221444c4e178b42385640788d89c2326d4150833f1116276c7088e13925e221457d82c90f02015c2978dfe9c2326d419f888b13b60a84621879b0afe384407f82c91bf32ad44918df90f01384624485a111b61be400d4df39bce02741cb8df312c9382e414885f1792069a6f9c12300d1009609182a1067e310c3cd857f0b322a2470587bb127a24ec4a0888510ea239c164831900ae149c2978a251be622f4012811b1c21382e0918e0a9ba321d418c412385420cfc6e840698aa20a8419f8123125e24a4442889515320b2418c87bb006e176c06988511082383403441238aa20a8419f8c430b32382c3dd893d1276221444888750632048c6f94e11899a18326e8cd0d125e24a444288951ba1383e6868b2100bd38362ec85db05420cfc705892f1252221444a8a9905920c6418b87b900b23722705c5d90bb60a8419f8c430f3616645448a25141a1c643dc893d1276221443a8df306312a261508a889c131544500c9bb14020a8419f8919122e2b3c44188751532310c68683190f7616642ed8df29c0f0a5c3ad4e058e2e20c2701c545129d3806212867c9bff10942944dfd9bf21e0448c88831bf70b2402b8dce9bf314bc4fe4df7991a2f5c6fac197144537ce1508bd70592203c01b885301a52ace5598bd69bcf273404e83971bce270a6f8c6df062d3796150833f105620c44298de518861e6c2ce859f104a2a265eb8231151222026f2c2a1125e24a444288951bca0c626f7c4f71a65379e150833f09f316546218929112a2a6418b87b91bce24bc19f888505420b2427c86e5106d379e2ca8c4312522a643dd85d90bb61ee419f82a1112a0c5c1308319125e221446385511b8e20ac506885301a60194166850902ee215a6f2c2a11bae0b2402e80d29b8f139402e85089ac70a8419f8919122e2b3c4418c430f362f5c6468dd7059212240cb805d09fa20a440586431039307e2ec8d62813b02744bd4b0d8f5a1eac3858a308817054c4a3405b8a6220c4506859300b6215c558405b80c2016c412840b100d027604e89c29023204446f85e0813b02744e54adf8b26201442bc4e309ca201a27fc86703d909962f98bb2829f14c43c0891911062f5c6eb892111ce245c54c81970be613fc1cd83990f6a099204ecdc7013a053c4e64817866e2c3a19dc54d15bd053e5c0814e84cb14c442b8155161907ae15085310f02246444182cb00c601745eb8dd7122e2a6448f881710ea1ee43dd85db0bb2099419d8831141a207c43b884f01a60c740be8011050e07aa132c25d04c209940f5831d01a621444118010963303242bb488984ba09940f6433b8a621e0448c8aa9067517ce2988781122e2a643dd85d90bb61ee448c88831bae21d45548197054217cc0ce8593163117ce6f485f309c6141c1f8c3f1113517ce406880b10a620d40698261063913fe29887811232220c6eb891715322aa43db87b90bb617641cc833b906220d450688250b26102c6f4880a829f17cc2a8833b1112053c2ed85d91bca26ac2988781123228543da84ff1bce37ba27fc883161214c415081a10d5e13fc60f4def8f0224644418dd710ea0a843d587a9066a15fc18c83171b9237a6272805d1561102e271840b0a0d37962a885f30676053c2ed85d9070e22243dc82a1066e2c3c6edc2a11bb6220450d889505da377401d83189bb70a846eb82c900ba37746ed888e9bbb0bb46838d850119376e43a83191b920c5a6b9c5070c66102433d414f8aa2222415087bb07360e641c389ab0a621e0448c89211106239c6eb8bd7161a215c0aa8063029e35cc164485790aa215c41885931ac72c2c303414f80c60b2c0cb814e911324f457d8889183a26aa444c93d110a375c1508943103624ec43a8387066e376c18c8317191a0b240bb805d01a63774428433b854215444b789610a620e1c19b833b0f021ee43dd89190bb6176444188751bae0b2418c831700ba37222f9cb8112ca17cc6f282a11bd217443da8def1be222644548de10f5a0cd46468319110222240648a1b103215dc26f876713420f0430186011ac537be188870f0f561ea42da837704961b4c3a94de992ca37946f78df1127a37a43dd4df1910a32346b9c3351ae537be18887ab066a32344408ded953234f26f2cb81034237946f3c6ff1389379618887ab0f52) (ReplayFast.packedGroup 6 0x5143044e79897e15ea30dc17102d2186c09987d29cef04d40b64c538346314a73ac2fd1ce701ec1704e71803e00743864e6f8da611821ffc3ff096e10d2736c37306ea008a536c7ab0f520dcc1ba8a6c9cd71eac3d48677022a2d52734c4e11ccf16044024e65925e1e6a731c4dd08bd39861fa84349cbf04241984e5d935e0e144ce4e5b865a09141994e59987a0cc41398d109caf06e433b4e558692068447788850cc6394e3af82c69ca304d40b44a2183362882727c34f0dfa1e6a726c63b0546226a725ca251c8d2aae19f858b05922aac2844e4985ea2cd2723c4af025a2832722c2ed04c60bba721c5270a5204545724e41802a117271fc6af0efd38f62ee8b2c9c771af43a84e39884e314271bc5dd0f6d38d626e86309c670a5c1f24e3189c2158a717c2970ead38b63f987ac9c5714d40318e298f0229d653a82c882f705ec0d34e2781ea385a712c63f106d388e494885b0ac1388641e89349c3f206441c4e1d89d616942934a858eea2a126ddcdbb1135233e46785bf16f92b763848adc80831384150805d019e01022c4c5690ac2033c06585891445384e2c4850698d71dd46354e118b360d0c3ce4c318c0e30c43cc4e0f86821e6a18ec2150639383638889829a0334044bd4e09870e34aa6f7cc310c1d2dbe2a086cd084a2dbc33c4823904620a26d3c4e10a0d3676064831a9b37190c4054d79806a02326b1c4eb0b5e149a680c02513992de61ca8a0c804b00944e14b4d9a02055a579c885059115562a68b4c804b25942aa833f054200941cb8af316f226c2590c6cd0ced048e5908c4280772c8416440258aaa0cfc15084f70076358c2ea85db072e362c6bc8123004a24bc4948885112a0b246cd83189b1713ac6b74d798542383c2ea8e0c9ac713dc1cb8af30f7624ec6ce8acf134613ac012409d988630c4303403b80761fec04e4a898af615dc6e2852294031dd42a68c6a93f318d441b490b870e1eea2aac555139519763ba890a8aab00ec3f6809c89f337142bd447b9a8615ea1f9c54113f901a66c585748077027401d8795100215544ef833f054201a41cb89bb09f22a22034c9df12de0eec19f82a100d227546b485d515e6310c1cd8399125e24a4499888510b62a644738a7105922f5c48887b7032e015c4f3847b1af214bc6ff84df103a15842b183f3095a033c4038e128aab00ec32e89690aaa27e44da8d631bdd15561cb855493f313dc2a884eb1c21205e388896c8cbb00ec19f8bd113f224f449d888515f62b3c538877f0f36065432e86a70dde205c4b18e0112d5205e01d89f912762b3c6218bd1102e0e5c7048cfc902f00ec4fc893b159e310c2c2881693f3259401d8bd113f20e5c5798a0097a3165460e8ad1188527e601d8d390baa205e4e08069872e048c27b839700d100ee4e489cb007625920f5c6b30c8e1bfc33b405b8c6e279a01dc03b127a2bec4a1881b110a02743bf89f9072e0cdc6d3403b80b600ec4f0896903d62f4440b8d6e9c37190c44d481792a60c442e8881713c12f462e88d6f012e277c27585af0aee2acc293852b0a5e10243c0891916122f4421289da97a3222c3578dcb066a2f420f5c1eb013900ee01d8d389c331c444f74dc9827601526c5c13b0af505560aa8d01905621625ddcc930af52ace082804500fd27e63fa89a0902f150c40b403b807627220a7c1cd13d900ee4e58965007614dc3c0891900b6027455983970f7235bc4418bbb10ea174415085af1732032418c8335066e1ebc58485d90bb6053a01dc05b007627e44e54a1d8d5a07343bf8a1d1ad527e629785d1062235bc40bc4eb0b5e148c2938b990aea0cf6082804501d20a061fb848d050100ee2ec85db05421e0448c891710ea286c1cb8a151bba0bb401e803b11361b9418e4281805a11ca132c2a10501053e3fa86ff134e06843578d8a80b7027402d89e113be053c0f5c7bb070e07aa0a7c09d1ade26d42a889f91c321e0448c888310ea0e5c3dc8af5029e0cdc0f5c7f51349053e15082c906320c5c02e81271b91016e04e81eb1a7217544b389d71366275402d814f070e1fd44d141eb813a07ac1328d3885030cf4680426592ca17fc2ec85db04ca205c1404ddb8912289240bc55100b62722132c5ff0bb2176c1328281937a0a044dd42658aa217642ed826513e60e5c50a8ddb066e205a0f5c09d1a720a842ed85d903d625bc4b185310f020e5c50a8de91232245c5548883143637746b58d0700c6201450682cb02ea215a0f5c5d90bb638740f589bd137614dc140c2810f0107ae2a8805b13e60e5c70d405b8bb2176c02d839903d5387670e89b085030a043fa899e9c3b15444e48265872e053e29887811232220c132814e97770a8419e8bba9c3717cc40bc7f5135517ce150881683d7018c29982a10f02246444185f30595016e031853305421e0455989191552220c165819700b5053e0a781ea9c331e0453a8dd684630d043cd8231062d384e1cd83991419235637e88d49b330a9c6cc4dfb870e379a04ec09d12f537ce3dd839907361e743cc8607183e0d042418a26943f1ab40e68a1f0efd379e19c8d2a813b02744e64d33959e310a67ec59519f9027604e89c28aab273c150833f13be222c4ed8d331be6310c6f38881112a15526f9c929153235bc3dd4de7867e0a841648057191a065418888dd1886)))) (q (q (ReplayFast.packedGroup 6 0x256a804c3a90061401e00a820aa00b0054104500384f200c2800ced1129d314e67e8798955713845554025857a0092351c6f518a51a7e08280228b931a8c34f45c58b8a007c2e4458989c21622555c2a1155500963d980249d570a847554e398e0238e25f0c63d17c1235635588d49e8f1c8c7a34d4f8c9e353a7ffc77313993ff622e84b708c12dc65b880309ff70d743d64ff9910632327fbc6ad19053fd61538d7e9fe718f43454ff18e221efa7f7c349185d3fb602b850e9fd70adc3b84fe98baa16143034fe7801201fa7f2c6c714fd13d627a8770991f14c42ca8c8e9fc70cfc4894fe180f60be41714fdf867e1e6a7eec7770ee13f6e1c68f389fb308e411a81ec9faf1adc34e4fd5831a07727e9c7fb1b2d2ca61828b289fa323c44988ba29f9f06140df4fcd86c61eba7e5c5430a4d14962a185249d3f3a7c3cd4fc980f60b92732c003082139561a48e551cc93f1e19a8cb2878b0be42a1807b1a3d096e1e083c504b60a127e2c6d319553f0e21a845a9f830a7c1774fbf925e224417740a38116028a7dec63b02ea198a7ddc7770e3e2db27dcc6f117e93ede48b8a991f6b1c4450a42638e3a1ee41318fa69f672c243304fb191020b1a7d7c00b00fd3eb67378e6108bd3eae11a82849f5318dc5f34fa78c6a1a227d2c6f10c6e2f243318fa3866a065416f48f9871a18d435581cd11f21a2249fc93f0f7130fe1a48c3f14253e862c28b511f3f17545a44a3f8dde28fa7cec0fb07813e6e1a68f998b3e1e727cbc6b50f193e5632b8412947713cc51d4f9383660b927c8c38f0e3a1ee25afc93d1276231c56785070f3210245af4f819f0224627c7c3390f353e3604082e487f30fe43b84f8b880210d27c4c237077d2cde47d8b369f0f039c1984f858de2198a7c1cd4708b53e065678f7f8b161e62043c54d0a82021a7becef907813dee1fd84289ef3039c2bd4f7783c20812027c04f009a1dc27bac05715613dce27587709ee31bbc3aa46a38eca1a8a021c0c5018e010c04a4f6f80f6149a7b6c6650ebe0b2a7b5c45f1cc211827b4c2990ea53d9e1b18f6585620caa7b1cc8313393d6e17182df02223d6a7b0c2b105be3d7e1af836100453d76159864b05c60b7c33b86790222126c7adc25300453d663618aa69eaf1da41968333022a09140114f5585f60bf400b4f53893a04540114db589ce36d27a8cf4d0b7e32bc5838f4f86ca1eaa7a6c7ad0f520d9c5834f4b91de221472986649e93137429d86269e8f1afc0ec869c9e8b07747a1c42f0d413d061d587d295f31f7c39583a90fa12b6e3f28ada8c071fd414c875a8bff180c3ce86010bfe2be2301c92f126a2bec40d87810c060f0212ec7b915ea048412e8a0c9e7f13743ff86309e7b10bc0074f3b8cb2394a73cc4eb1cf22e6279cc29f05d50ffe23083ff08b9020e02480829e6f044403f4adf938e367c4c7482180c6054c7908345014a2b7c41080129e6b0454084832e99e72b3c44d87991a1a0fbc2cc859519e53cce2a1807e9237246c4544f31820e03a2797c36d021e1eb2796c10b07c93cae087816a9e5304240754cb3853e32cc3bf4f2785c20b9417d81be9e4b1f743d447a386921e8a510c40f081a2882444c1cb11121a22791c19f0332288a790c19b05460b2a78fc54716212d5e5ab850a9e3b151c7674f1b8daa1e4a091c12314e13c663ed87d09e2f1bf478ac34b0f353c4e2a08eee9e231ccc3164345868a068c1674d0f8996343a787c91715321c4462b4f0d8bbe1eea785c4dd0ead3c261f1874d07bd3c1e265827f0ea93c1626a87509e071654768876110093c061c88a269dff1f6c3e94121823e04843dd4efd898211ca77dc7d70e6e1f4a77ccacf114d0966131825882ff05fc0ba82c684b309641df4ef78556139444d44a78c1e129c2664035806a288a77ac5eb0f9d3bce1b182e49de3162c3ce4eef8fda2c42776c4e10b161422775c7f916213ba61d6832a90cb21940e94ee7868a0b1c119c233077d3b962ca8c429dc71afc34e4ee1895e1a1a76fc27b076d3b761a4838d053e24f44a188851122206c16382eb1db707946fac349077d06760ce8df49bab0d1c6ea4af98f022be41e04bb9870a2ee276cc6550efd3b5e36187909dab10344054ed38f762bd44084ed18692018c2ca82c9110a24bc5d04ecf8ff61b4c3c94ecd8ffa3b2e2a387929d931dfc48f88fb19053b1e3fa87aa9d8b0fbc208412b873e0bb409587ba9b971bec6e58ec3890a1e62760c03701a13afe1cf808b05d93af6266860e8cbf20e43b1889b10322ad448c850b0596197c3c14ebb89d614aa44fc5d50f76158c1c180c906590d561aa880f113d3ae62568eb787da11aa755c4e11d553ad63b387ce9d67245c50d82ee86a7203c44f83529d6317c42ba4eaf8a8602fa756c5ed0fa53aae0318aaa9d530cd468a4ea786ae0caa752c39b1a053a8e3ee87ce9d43179c3e94e9f96c624ba74ec1a3068a0b1a74dc39d1a0e1ee274cc38d05d53a5e48b8e9595322d4a32bcacf0cae1e62282c5050595195e554889b0cae141a5fac6af03422fd43bf4e93828204ec1974e918bd6292a098c0c302620252747c69b1d1b1a8439181dc9d1718e431d88029d131fe4743c6d31d09244e48982c89d0b151c3c54e83818e030c098816c9d030e9c3f287d29cff103c2068a229cfb20744944e7b8b02) (ReplayFast.packedGroup 6 0x13b4007876f0ece1dac195832d19ca087c0c2810901ae040c01890a51396227c4e190af098e421a852c6ff214942be26a8ccaa10f174426187b70d4a3f1e38889c699971dac314862d0a2219ec3a18678913f1dbc26f8585113d28a65b689c50882246444b84ef09da003c27589c10ede1d9c26f8fc7145242bc0118ccb06560cb410f80c90212035c84b803113961c943eb85d10bd624742b14ccb96da27147e3876f09d613bc276800f145242bc01184411232220c48b8383075e0e9c1d6803113421c9466581950366421c4bd9097185e0d244e54ccb943613bc276800f0ede1d9c26f876b1996062c856897b053e207431e90b19fae271a856c76f00fa0b92665c331032604140e390b094532db44e28fc70882245c50d8919110613bc276800f0ede1dac19a8f5f12f6332c1c1831f185e28a479c4ccb866a2db44e28fc70882247c47d8919159e13bc276800f09d627043b787670ed6332c1b38115020e04344e583330f361e740c286ef0b0a19ec33b89c30a221f9c3e887390c61332e0078b2f004606c412286771b9a064c19986a7138e071c6ac8cca9f8f13bc276800f09d61dbc3b5801f004238e46aa89c7032a06140d99095215a3f1c4bd50b185ca3ce44bd50af803a0874856c32b06620ebc07550ab86b60d6401150a9866a30ba853c6b716e142963b5867b084e1454851c7af21430d9c1b28022a13f1eb43d4836715b9354e3b5802315ba354a677c38d13412db667789cd09d627045b68441122e2a6448c8901159e13bc3b7909d13962f2419a8331065604e41c180eb0f722bd43dd80ef0bbe18dc3788ba30e32163c2a988310dd608bc412509d939a13ac56a8f51134235bc5a44cef99de272c84cc7db212e2e5c1b28cb099df2db42208919159e13ac6774ef5881214b2677c76f1dea1c9439386f100621e6c1d78cee9deb27043b7876717921bc419a8ce306620cac4e18139075a1f9c77a803096db110448c8901159e13bc276800f09d627043b3820d043e18dc5b689cd2132272c3788ce30dd2270c38787e70fa21f3c1d785eb006142665b689cd09de13b4007821d1962425e3ed8f4c9f630b7c61382e496db110448b8a99123224047d8876b0e1e13bc276800f03161d9c3888b6d138d3ec63d98637041a1ba43db86f11b16272c7a8c7f31ea111063bd84ef09da003c275876f0ece137c3b5877f0d4e42544e387810a5e281434e86a12132131484e89c51c7e25947a3803108ee18dc7d88193041a0874220832d1112035c0978023084213642308015212e34d2220c70f066a295c4e58367160e32c43d4802308821cf4210846094af18dc5e486f114ad3ec60ca818503560cac4bd8335053e20747d8509d8efe1a9c84a89c70ed62814276909909de003c3b784250f1e19e40c2832b0666426e0838b2e940b42544e386a709de13b4007876b0306075c4b286af140942661c1877f212a271c35384ef09da003c3b787670ed61a74350870f14c60ebc09c89cd0f7224f449d8885120242640c9820d043a426c502ca051389426e26f8637106e1ba414f86ef0de225ec4e58cb11f9942660ca818506620cd4617897b035606cc6b05097a0ce18a284ac6a709de13b4007876b0d5a1aa44b289c5035a28127c4c23d1f1108ce11c8232a1270aa40e48e98a12303ac011813906ca0874195508f80de3f2a846d08d12d61ab44f2508d8d521abc4b6508b93d21abc4b85089847a0d4a794c3311e520caa843c009030a0cc4794c1391e51291627184e51489421635481a314d608f416350838d7a1c8421885c8a10318d43548660a0ff16c42d68022a0fb1dbc27684ef05c606ac0074f858c6e3e1283dc24f038541e6324864b001d41de73687ab20eb094417250738be200c2838c1b91cae19e424d8f5aa0df1d943b3906086fb04541be506d9df23e3a788c07705ea2982689c595174523d63988f10913b042480c48898282344a1dec1cd0d5618d40d0866511d623cc47a8a1b10d62ad47d3868b05d60bbc44481ed058e0b2c2588129046a0ef407e8831113941ae3b4876d0d422a8c13c81dca0d3002c00484290042070a833c5b70b76008a832c091028508861398220a0c7330c7355061884a27f433a8679124e127412880229daf1dd476b4c898ee6322282fc3010ff63c6a6e4c76d0ed604fc6e4505d801a088a82dc7750d861a7282cc72b0fad406609b9018a0af042c0b45055904a1c6441850538d52260a802c6d7200941465a88a7aa09f0ce4778486390c62172826c1cd039e0692825c1670c5d3b062b38561024e3b02824c7250f9d411e1458756a08b18dc503504387564022618c7590ea6132c3778c309f5b3eb4820c1ff002d40fe1828d1ea07b023c007503b807e034274ace95125140e662b8b4f1f1d40de0eb8206a06b226c49d87c0986b30d45d15033849e0caa818c82510da085a817c5e5006140b67c7902b969e242a814c71111f1409e36984dd0a8e3b3c31383030602005c737845f07ea2e1a812c6d30a8e115a811c2a712e9408673e8798a03f26540d0895ea03b15f42ba810901d1406e00e85cea033012c074501792ee251c4ba9015870a379a67eccfd136a162c4e74441887a110424f5013891e11ca808c37b0afa15d408484990b9d23162998153118a2012807c1110701403621a845d08be124c214500b8be6)) (q (ReplayFast.packedGroup 6 0x3bce1588ef2a19f13ac73c8bbaa19b30ec1724e298a56148c02b852f1c51432e28390c989c22702245c41508b6122c20350c7804609643425037835640da5b9c4dd16e5431626e862ca18714ec85842af855e2072860cc3b0ee142fe15a800ea17b1db417150bb8c8e1a6c35286b903b942e60da82e6958b191c35c869c8197032c56250b784ee077285ac6bd0b912d663ed8b58a1672714853c647214d42c632386b720c142be19f8fdf213b388418c4a87950e1eb41b88adc9e331c9c78c5095882e148a843c529124e01fa82ac6190c26148a804c6c50405080614682009dc71c7c7714aab80c6262c55589ac9feb0d241e04c25984a24627e2c26d0ead3c2e263814114a93b663ac8751049a0a6a756c85f1051394638f87e90fa9391e1b5816a963321a418c857f16312b2e19c8de71596229a702c64f0c9a003a6edc53f20ce149a6d9c1b305c535f614787549aa706340c3820498770ad4159800e94d312743f88a6907ca0f8408783030046091c197832b199e04bc15c85a901d529a624e824d0046042479a832d04d230ea431c7191c091a1603b82e084bb1d343a1825484b30dac53441d3869209641df82c71dce07940e98863034d00d61c686850c7e00d211bc349115224bc49e8df50782284c5d0823704ba03ec6ed4ccb89e231b6279800e975f18c4728862696b32e5c59c8b58973715047e24b598f561ea42e08e6c806b0d2414f87b9127a24ec4a1888511222b3c40d82eb05da2e845098ee7059205fc07f848900690916122822495c706b433c4a298e2231b45ed4a0583560b7a44cc7ad16721ea2220c1b30cf50a0e14189cd0882263c1cb8441131e226448b8a05038e286c6b54a059132245c50d8a9912320a0c4e68441131e1d9c26f876b140a1c3c153839705d6226c34289c70d3a18dc35989c4940b28544e648998efe42544e3876b140a1d9c353869d09da1c3c14189cd1132272c220898f09de003c26f82a7142a24f449d8837159e18dc4e2878f084a1bbc33c8fdf036625ea141cb59050622644e584eb138211044c784ef09da003c3b384df0ed61fa45718515138616145468ce318860cd44bd8a2907520eac01882a70efe1c9448c8eb5112e226c2e886dd8dba1582514c6ef0fd21f4c3e884c70e4e1bc401889c5026a06cc1f2873b0ced14563f4876714521c9c392803107563ab2141c2830fce268444c89cb0882263c19c84eb1382270c5ac8a8c850722644e5844109d61d9c26f8515138226844c7833913862a34494885b112a16145cd87d307060a9c2ff8282973726844c789c10ba2083c1538385062d14564d08899139611044c783390a2a1bbc3cd8b59925e2bec3bf8ae38ece1dac3539095140a2d644e345158ed6137c220898f1132272c4d08ae30a2a0ce42bf879d125224bc57d82a70efe207435386370cea2712571c76709be2e6c3e987cf04f61c7c3928031138e2b8c7fa8918973717ac2f680310e4e1f441368f0a95c704cc5d7862a94531d9c75a87d1113f05042f590089133227c4e284eb0882263c27784ed001e2b544d08d530e0a2c1c2e1889912f639b485687ad1c5a06ac3ed8d6f12ca27343578db29133227c4e28d530c6e1c1c3778ad5134211044c784ef09da003c26f82a117362814357889912ca2b8c5144b9b931e0cdc31b84df1afa22640ca8b9b176522664c7833705421dbc26f876b032608341128d5104e6391c4e683871996226418b4e478ece3c626a9cad51342227c4e284eb138211044c784ef09da003c3b784df0ed6354c65885b90a2e270c6ac897b066e391c4e68bed048a093c0c98a051afb0a84445877f12ca24640eb8d7c9c8f0e1c55f8ccb127935663b781af06e60b926a9cad51342227c4e284eb138211044c784df17d61ebc3d489cd066a1fcc1c389c3157e24f44a18afb103638fc4b28ccb12f6270c1c38e090782253c0a283c499972bec44282a117663b6441b4a29832a06ac5d9897a913f11044c784ef09da003c44f81ad036206cc65886ff0f522fac3f98d00913f227c37f876b0f5e145433d489f8882263c288897b0ed6227c08a8a2896db1cac3e84a79870a263a514c6ff17d619dc3d489cd0d961fcc012489f8ed62b7453c45118a220dcc1ba8d528a231dbc17290ad0a2e2b743d7444189d627042208919122e2b3c441889715322db44e28a29139a227c19a851107061ee457a87bb213a177c4e5879b0f3a12242c886f920a9144622089191106225c48b8a9916da271451489cd113e0cd448f88fb159e13bc276800f0ede1dac28880ef06ce041c4e583330f361e740c286ef091219dc6e686f90d4e1b2c4e38a2512ca1c445ed8be114f61edc0e58e468a23110448c8883112e245c54c8b6d138a28a444f833509d6270456784ef09da003c3b79087066642740758d59139604bc3ce857f0b0a270c2888195036630bc4bd4511965e1dac532867b199614443a5862aa10f1dac857489f939a13bc276800f09d61dbc3b3876b113e421c19590af830a08746aa508787061ee43879087214b0cc409c80ea913f273427784ed001e1dbc3b3876b003a227c1c187b90f761c3c2e88d8b1ea2419c4e59087066204e408190a5032a06cc4bd90af00620e8c7f789a0a15f00bc26a862d0ffe0eda852c76f0ed6064c13b90af0061421e0c58a7b2161227e27589c109de) (q (ReplayFast.packedGroup 6 0x13ac8988576a29b108c0115133947644cc7bcca3b228a15d20e9c4f31ef105fe0bf81d298530ad4614431f8d920c7a7b1c9971ec6257a8a5d02f13f5452648b8a1b15bf2b7c4b2514784b20b926e8cdd11231301e1508c069b0718f46c18a7aa1d729ec4d44d45805e0ec218fcd4521d60c7c867913b81ce44ea8a2c3f7001d450e2938e79219d45061dc913f805e17e280fd01f12e944f660987c098e71744639513b882e003a6d0cda1121544e648f89310efa3e3c4d551319cf2443a88dc2f905c143ae6a290cf027239e4275910e9a8b35141bd913121d61ea43e3911b222e1fd41db5131863e351488d86d322620e0c20486a722721744885513986f628ec2ba913389e2003a88eca491a7d446e6a2837b063e0e0c1d6827304da332c2bd857501ce0c8406f800f081210540118255032a1b4c35e86d72239442e88d8b2b0f7624f457d877f22151e1e3c387709a8b0c7c6a29132a2630dec88b9130a2670dec88b83b906f644c6018912d8bde332c2ba4d4586f60c7c6658d450ae939e60228e78a15f0a7c8574d45805609b413d802f08921d5c3e38d45224a17e26a2c7c7076528264fb89af1a8a2cac5048f8e965735044fb447b9336261c4d6890712e10c9e0ca8a90863f0c7c896803108f60c9c325867122550c9e23d831f064e44b401883ad219e0c843d784eb192615d42e880df056e0c441d1826d04e60e0c204913121ea44cc35386d5165544d64d3834913012cae87b91350f762cac608513791de34fa89ac9eb131225cc4f889af1a8a0a7c1a488d2a267108401181af04a944c623d8327219e0c843d784eb063e324c2ba85d1225a00c41d68c7387061024575c6a70d7a447c5758c7313ed2bae3bf911b122e2bac6a0447b863e44b423d8030a25b050409c912ca25f14dc4ae51118cca27126d0cda11bf511ee015832709d6002488890ce864f0c7c23d83270c9619c4895803101ca0504896cc930af144ae15b82772253087c0c95127875a43ee1d78030864f11ec18f800d081210a41bd802108760c9c35e86d3028200c41d6821f16260adc87d8fcd224e064c36b81c4a24f1dac3d783210af543ee36b86a70706447c2e88c731a9f27dc4f590fb22290c9e15b838321d615e42ba80e5064e1dac3b38031162609ec1d681931a9e06543699126982325ac4f28a7b1822320a893c6a70dae447c6ba89c50cca23c448f91239c7e259288ace3f12e511ee0068009222a1dac335842906f6007c23d8574a22b1b2488a5119933226347158948a22b0c7c224843b001a1024214837b222e007c88a8009006203a413d8579223215ec3b38d4f032a0e0c3538d7522462712892c7ff0ead448e2e8866511d6448654c87bb1399447e88189f4a23b35d42e886a7138a199447588f11532247c3dd89731c7e27d288dc8eb11e22a6448f87bb0efe27d288cc00901d215e4018826d04f61f1c3ab5115a22a445e0a081390af144560048031162603a4139857b0ede064a889c02d005e0ee27dcc0251336257c7dc89949cf304140744bfb803a089218fcbfb09d60c7c01680091cf244460748105221f11342934b3385422cca5fdc6c917f52d5e5ab877ca21b18f44dc50ef9a02263a5fdc31f005e00b4006800908520dec00f80e917f60ee2870d0ef136d2fee2f78578863f00bc15b831f1cf20c9c5fd864b0ce21b2c35990f297f71b4c18f90e10d4e2fec4e685d107061eec49e8afb0efe2722885c9e71a7e27ca884c3cf07961d5a739c2f51ce5438618f8e7906422fec06f832709d61a9c2ba846d0d7a008c3d7838308122734882829704aa06548709102a20b00bc01683b6a207279c4f689f314f62cae5958d3ea20329ec4e350fb94923502870cd750efe246448b8b09153219943dc90a38e2227925fdce7901be13ac016800d0bde441c23684b5089a114436b8bfb184f1f9c3134bfb80460e9c0b68527184e010c55981af1ec10c7e36986c9063d1a263be89ec863f0adc017800d08121a9c214837b003e008424986bd0dae2fec3b591070d1217942638573063e07140c28fcd06620d5c87f431f8ba20adc188802f00120e0c18f87af21f6440218fc2b7063e43ca49fd10313111a26006837b220e1a9c2048429003e124c35e86d717f61dac6ba844d0706428c2bc90e1064e0c8438787370c4e27ec3448195220a1ee449e88ef15f619943be89e68d1335d415b8009070643ec0c981c721fa24fc47d8689138d43f687e89f6a20f17bc39290e097f715ec2ba83210ba217942f78bfaa20b27d454889eaa20727d44b989eb03422a425fdc2b7062200241c187af22021de45fd90faa20327ec6ba90f721fa1eec49e88ef15f61df469f89e6a1ff0a6c4008756a1fb27d44b989eb1a8a2fd44c450fb805e00b417280811c920eda87cc2fb05bd43de4f489ef12e2261c1dec29f077943d63278a5c9aeb18dc6ba50f383be064a514c9f7145227ba878c7790ee143be2ca89daa1db270c4d88533129d428e875846d214543ae2bc83210f5d43a614f8a1ea1cf1df44e450e594261e644cf90e38b2a269258bc777162d43862ba84eb0852124c21d84c8826f04dc0258094a1bf27bc2c589d2a1bb1ffc8254b378d522cdc7d350db8d922c9a5bcc39316f143660dc82f305cd435e0e587150d11435624984990c61434e14c86bf041143461b987070f55) (ReplayFast.packedGroup 6 0x26841c28ade9e5b0444796512f938616544d840c78d92031a88cd11912e9447e75681a494eb29d43bf5115870a267a87fc59513b943c669c8996a05f0b244c050238352064a80fceaf01860bfc0b64fb98fae37442ba4fb5836a0b7a140c281223d3ea67ef897e9ba313046494c738bd240ba5a1c38d131529260af8f3e861b34044cc899512be407c18689968d130cfc18d445185661142186c30d0efd11460d790f2861b29246fc42258aea37442bd414f9cf20b92098c29f2045031e20486a7061a031c3b5876f09d613cc5c3842908920dec00f8021089a114435e86d702622e043d487af0fe60cd44fd814f0af217444e68fa91a7a24f457d86890efa07344b7414f93f60324074802b001e08945a181df1f52064c0ca8c73029e25ba639cd7518e62a448b84fa9939227ec3be891f11f6358e5ed89c68263008400f8d630ba204c26b1c57901d24064016802b025e1cb431489fb139a43fc7d4916d05ea0312063c0c7226245cc2268d6308520dec2bd801f1a861af45b38051061a43c26b1d0cf1ac6374609d8e78968727ac4ce89f5135e445415383851ba1031e18684090d4e031c2e886bd0dae04c64e6813113ce25bc4f989ed168634fa098c13113993d8e0b38f3e8503442c3bf91711232245c5848a991a7e38643db4131a2161dfc1408919161204c25efcbdf1a7d2a3e7b189f513c644bc5474f63a2721dfc48c891716122a647da81310f750a061cb899a82630e5c8ba40c7861a3d8c35e86d7018e1ffc8a19176818f35d4228844d08121a9c80882810afe14847e88fb922da0bd4063890f026145b68b691389fa327ac4fb8fd1165545de22684490c4d45b669a916d0ef93ed64cd8fb513dd45d669f8994951f27d45478b2a9f7325ec6808fb913313d8e7b1914322e715d4140837aa2e326541c389a69ec70c3480886bd0dae287420486a7050215fc3e2892f125223bc6078a9916563d8c69f90a3142945b648f891711f62a647b19101872e44028b5c99b070e26b288fc99913560e1c88f513993320e5c88f430d863e1024353830d0ece13ac77d8b870bce2fac35e86d714661c9c3e887e9227228728b4c1a1130d0c361868beb226316bc5c3430d889a11248b486d7063e44c43f4830d14661c9c39dc2910ead0c363f486d708a2404477d87d508421da439387250e760a0464985210afa04dc8b58031025e0f9c757830ca2d709647398ccf07c945a62f387e70c4e450e2d28b86a2631af435391690be22874204916b2262450a8b5ca1d081244e28b4ca1d08121a9c8088281226315fc8984a1d933626b41c28a1ca2631f1449788ef1a7e2712140c575050244c23a6c651032200c40c787270fa21d3413e513993f62714478c6f11a7e23c448f91390efa26628b3c385134d1f165d187c4a02f405c4bf511d85ee0b82193c5e509910c7e369831e864b0ac48b5431fa23a106488e8417064a0c9c18f8a310b521b5c35e8449223a0fd41fb84f1081244fc5c0836522ce1a9c1db838304e609b412a819518e6279c4fa896f13da40a44d54c739aea31cc6088a910cca23ac4788a99123e456471f853112d131ce4f589e3137e14c454843258d7a0c9c88e83f707ea11248b383fb09e231cc192857c96872d0c6414325864a43c2639c327223a0fdc1fa844918e6459e1d683af006217bc39284c8a23b1b5c8b38425063e459c2d7916920fe148419384990706102435386bd22da0d6488e82b122a2090c0d7833122df039c007511d862243dc6ba911f21fa1dfc88e8c10a2db0c7c224916922ce16bc2d284eb10023f141db913f828244fa8b5c2b7038145a68b38425063e459c2d28327074e16c41d7816d20fe16bc290844d09320e0c204845122d6093c12186d722d20ac41708331061e04dc757516ba2a20e9c1c1916986221a9c35e86d721ee0c240638d3513921df448c8b091a7e27944b590e9130145461589150a2cf0c7c3648b86a2cb09cc1d28030a2c713240185161843a003a5bfc7f116fd457e5cf895ca2bb34044ce515b8b56008a8acc9bf14f626e28abc113022a0b9286cc25921b1452613d87ce864f0c9c338866b0d4e1adc3689148879b0f341e7862ea2ab14d44a7514996424522825c7eb209545261c189c922921dfa8a0c339133d2bae19f833912ed28764cd89ef13e628744b847c5932a21a44d34327863e2bac2d287c5064e05048a0510984b20b827e2c27b1f890ee60d7800e864f2bac3e284eb064e44fc1dc4fa99a0226544cd8999203e0f263788fa8864f0c7c57585a50892146c3e2907f0b5e102422886d304e609ec01583b3064e1af46ba43278d4e27341c186bd0dae38bc884911f18220f241e9804304ba34d419347c58f8a11248aa46a58c661a946ba47c595d613ac89f831f20fe11243e2915707621fa43928e2ea2af00c489fc02d0272324c2be47c5863e2bac22485b109d600bc015827b04da324c2be80e90f8a1af461147c58f8a1d5a575c31f09320dec5c38f7b001613c48a98aeb0afa455c0a083b90b52050489f515789e2003400587c70f961eac7368c70a1cf23c448f90e695d70c7c5c3844906f610248ab91590da617441c18aeaa2b30c7c5c384f106f6002c8a9857ca2af002c8a984f10afa45560a087c70f9a17bc7e28030a2a7042409c80e8a2a33d7c172514f8272003c2798576a263))))) (q (q (q (ReplayFast.packedGroup 6 0x1a479887ae91e31ddc5b642818502179c2f78449038a13c41fb80690062070420486a70e76106420b89fb138a23c44e5430da2ce2652140c31f038a07041fb841909e215ec0058d43020601a479885d108121a9c18686bd050228244ce430d8ba21a9c87e8f090d7a1b5c18682f5151d43f63ff85e507ca2f7e148803087f7462c3db41c1838a10540e0432392f206844b141c1838a0fdc278857b01be45a40e284f107ee15ec06f81c10bce01a42f7803108921af41914325864a0972191c41907f610243538d75082e46fc0ca84150e4e008c10d828b0eae09543e183230ee12cae7af832a864b0c9419541c1838a0fdc27880690af6440c35e81c091ff0e344d548ed9692269a0e0c0df038210643538409066a23b420a90aa91db17445ef41c1863e10243538419038223fc4fa88ed165523fe158832b041a10646ba84090d4e43f44f989ed13ce34fc378871111d623fc37450fd85620cac20a85d10d4e008c10d8417229646343be41c18dae10646ba85d1001a102435381c121fa105420b802304ba086c01885e5226d440e35e81c507ee13c42bd806901be0c7c88182b1082a008c7af832b043609048858030a20707141fb84f10af601a420c80df0ba210243538449082a1b5c01189cd236600340e091030062086c1458254a20717442638e2f2362440a885c4b9098e1d5a5efcbdf1d62442c62f87110ae544a61468c6ca20f2ed44b5466b8cd61dc26a8c7730fc2327a0e2c6d30dae0712636c1d504f907160e2917b0d7a354436486710d4e1ebc2e88409066a2734672898512de279c63689ec99cb1dfc48c8b091aea317c8838e0d0cca068440b41c58dae07125efc9eb17be27da0e2cd510d9219c406381c522f637142bd80df00d2174435e9191056e35d418f84090d4e43f48dd832b19ca23a410e81912252008c2f28421226f46fc4fd89c5231a337489b877d125e277c68989baa37735d487e85d1081246ce19a910723622f7c4f9517b8d7a35440639191056e1b246ba81c5062219c418f84090d4e46b436b821d06560cd41b2835922f643f28d8c77f12322c246ba9107235f34fc66e8664a2f730445ef90f69aa31b5c06381c523221af4338831f089235445f5917b01be0adc5198727043e0cac39d8381051609f43ab818f23751cee39387e90e75354606382b7038a0c7c7dc91ad0eca08748198d509d6327cc5ef89e69aa3031c0e282b70ee23ac48d785ef0f8611246a851af856e15d48d68c93043a00bc87951ad8aea15dc24680df0045464606381c51ef237140e9800ea2d345a4011517781ca0cca8b4c3650f5d458615b864f2252076c0185125843a064a0e2c6d303893d2e4f58973077a2622660c29f12f5071627580c70ce2102435386c90d7a07143d7835d17d61b5c7a88d7513f60c9c49f4c6d83421c447a58cc0864f40a460841c5863e031c36486bd09d610a401086710dae0714226801f08760dec22484df08121a9c636912523660c9a892cd75138a46fc66e8d3f11d620744bd82bf17bd33768b48970864f1dbc3b5832707021ffc8c88d508ae70e344d44327a3661dbc3b5832d19ca15cc89486270e6e0c9a528c9010dd119c6063831f056219c452884990a4241fc7af8cdd22a130464d3838d182129462268a509c93109c8a84a51863e031c33884eb0a4e01d403e82b108423d7c0119161065519c606382b1063e294424c8b871ebe19c41958c3d05ca039c8d74a51889a1b4c35e91b1018e0c7c8d686a70dae2944724510793ce428c62f4e499f9a10240e984290042007c8bb8e49138a40a44e64d51806244a46a8826b0ead29468d8831f018e46b4353840903a644940078d7508920ac48838eb114a215d48df8195237a1d943a651bf938a27ec8738664a37b00c439382b1225209ac3ab91bb8f861dc28dcc573066544968d884290042031c7e68449063e102435386d7184e44948bbc2b1037e061419583571a9d449620480c7063e46b47e681d3236210a436b8449184e007c15891b91e7e1ffc1ab816722ee0cac04085e505ce0f7489282750e5946e63538c271a9f353c8dbc9c52053271c4b29029134146d64dc89632052267a881c9ab071a440a6a7cd4f13e946ce07285e90af144a689480309f1b03940184e4985620d5c7248f8c94a31d9c6658efb0bde15cc5288030984f179c61351b1818e0c7c8d681d30ce20ac42118f5f22a20cac61e91afa2c21a7a8d6c2b1091a0dec7af8671065630f48a880e70d3e08748a25171a2e230422fbc02f0bed0cf62758225067a433a8d5c1a1024546a64f2896d1352241c4c151a7870a26a2063c6d3018d469689789caa1ff43fc4f751a385ca0b7c17e80809d431dcc3f18ea0a05740ac43451a190d22d3c62b519f839a32928cec79d15d625d45d0898aa3372bac8cccd1912e9465e3bf919592322b3c3ce89caa327318c3ce51918bca189a8c7c53f1edd463648b8a991f8e1eda8c5c7bb0e22461a8c4c99b132616544c65187932e0e1c4d451818bd246042bc51858c3e0f928c1c9a118ae263a8c0c12f0c5945fe03c8ddaa2fb092c1bf517b8aee15ec2f78c92a2f30494069478593f61e1448b8a1b227145d64e49173a2aa26c28b6c98f225e310a758c5f1005a0c7c77d876719263ac268cc34913150e560838d1887270c6418d8393072a08545075139931e) (ReplayFast.packedGroup 6 0x480655990cea3ff25fc29b8946a3fb150c2914fcb89d63f2a8fdc46d08de10d28fcc54905f201dc0b18d1e834b217c0d2420183aa08028fbcafb23eb0e3411b51f39292252c434895a8953169c26b8626894b14dc40a81530b32166c3068a25117a133425484a4a3e3150c7b742af9b7a0abc4014aa1954227328f7d1ef0f593af64128a25106222f40a58ebca3df1d0c3d751ed9f9a1d0c7a6425d843a06bc12e5125856e44928f5c71502ee40c28f4c2b70661374e0a08dd299070a7c31a81a1190636ec47b427384e60cb28f3c2a110392fe62ba8bf90af1479610d832aa3c716bc5cb87a9160e324408390cf1d75478626e84530c4e04bc2a48168a3bf42ac1d183e49b772c244418dbaa3bb00240404aa18dae2a828edc4eb0a4547660648c06a3af0cdc1df40fb81f6096a8eac5990df61e628e9c35f036a0ac416f4e0f8dfa383a8e8c7ff1675473e4c98c4312fd2a8655089c8a39700c40728e5b22d1439e15c90e69d6f24bc11b88c1871e3ada0a4c01b144a230450684cd029146fe83f84eb226e01f488744a5894a1a1a7d3ce6d0f5d072e0e5871d1f4d3f3e24486609f3b248c40d8919159e0d347ce879c9d872b3c58486fb1d8642027ccc3511f31306e35384091836031a780c2431f9d3ade7cd8f0097c3103c37d866095432a844e344ab89563ada550c6a70e22472c8df8c5f17c22e04550896097c325c43bf8919123e245c5848acf11f62a647c28d3f17462f245f0826314f608e424281011c9547365848acf1f4946fe38891bea3971b243888d750d4e1dfc48f88fb220d47263ff91c782ce2dca8e2c7f30f61470e2a491c1825e040c0b451bf839a2cda8dec5a51e9133ce3788b09159e1a8c69f8f8517462f242428101057e33cc70b51bb83423e12874c901159e2e8c8748a5aa367260c4d48bc113c946c63888996a35f01d475d5191805a17a464a4a038a86280a8c6c52f13f634d4501c4eb140528fe4418acf1fbe28fc538513789d601f489b518b867e0a8418b517b86b2091c195517192021b9a47fc8ff13e945a683f8b98a2cf11cc0e9512d81be0e023c3c787225941262f79048a2c71c943ab515b874a0e8c018514b856e0ccc13e8f8c9f0f0ae47c34b5196a21ee289bd07f0a5519ae15880e70cd628ea888c46f001d442e27885770aea037c2378022a1d315fc2318574a1cf039c51d8e5b065a15f483f8d4f022a123c2e7462b8c92003a229c62d08a618aa1dec8e9077a06f2863c2f5218d406e3b783329a9f169c8ad4c7387462822515c34f0f3924fe72d907e850f20c443b82868f0f11c4007473788e200c2338c021203519ae2be848f1ebe185661e833104e6088a224c9ef12e227cc87489868877093c1c043bd849e0cba1bdc2f712190c9e278831f806203942be422998c61e620e0c6bd018f0ef418f8615045228ac30a82290cd61b2436c86a7127e031c0e084990d9210a427882290c2a19ac36c8a310f2a3dec20486a706220d943d5878705620c9a114c0c70d9207041de86150b520c7c11489fb08121a9c3ed86d70faa29b439b4229818e1b241bd81c1093210a427883bd0c2a15f400585b5087603a401585a914621b5c4fd8429001a10243538d750452439c8778a6d1cda09740ca91108877031c364837b0382126421484f1077a18542be80e514620d94224843b063e1b5c33887aa8e6f1c3c873873718431df448f88fb1e951cde4f6896f13ce30844c246718e6e19c419246158da6031c36481c1093210a4278800b089a11241bd83bd202215f42d5861518e603a409787e70c5d31ce18f81c10932031c364842909e20ef4808843b0c2a0dec2be80e518e61f9c01887270fa918560e08499018e1b2421484f1077a4044226844908121a9c6a790dd22ea18526a7c6c90dae10243538d4ea1fb26ac1a48984a08f2e844c04fd1872e3972719ce3300453d2e4b289c7039a2c6a758cc651341188e31183e499cb07344b140c78da6031a595d1510562090c5954c738e4a1f543a584c88ce3086c8b140c7882e07042d7842520fe13ac1de831f08121a9c06386710dae35d45bd80e7001e0adc10e832b066a3ac43bf89c512322c248d74b7b8afa440c72d82b922892936855832e927f273481491708cd71fc45bd4327938e0c9c7a543bd8da60ef2308c9e1132640ac4d2456b86ca29321dec93f038218442d48a310cd615ac2b7831f077924fe0e08611146217bc2f887db089200c43939046877b27ec2e884090d4e106435e86d7077a27243be891717022a641fd89cc877b35d43ca831106ca30f449f8b8119ca30444f6896f077a2612308c66b0c2215ac20486a713f6106430ac9cb138a439c69f4611838212642d580230c2a18443098c730afe0c7c20486a705161d5c387910b226e179c2f485d113963f443db893b159e1f143ce833521f944de0e0849922161b5c63986130c2216ac011828b0eae1c8c13a85e70ade15fc18f84090d4e0cbc85583271fa1442e20c856a8cd7105c2b5c1c1063e031c24c856f1eae15ac8858429145e19aa885c56f20fe440c5168e5aa2070adc10e83329e1315147b74b6d85621dc2547c2b106ae0bdc195826907c1282614883e487ef1c9c0184281999e0f8a0e0c6d30381071614f88d2838307141fb84f1038215d20a7cf31029d07060e283f709e2002c0e082810af6)) (q (ReplayFast.packedGroup 6 0xc239cc46d00451296247857c88a726346728d6a864b2e6475d81391cf1098651887071e9d09765848acf12021d0a063c0c71391084e153833f11a505263f38452818f27140a48aa1018e1fa46ba86a70426179c5c08261074e1f5439c86d7064a246448f88fb04b9098655080c70426179c0a48d750d4e137413083258efa14bc825917484c31b5c2f38919123e245c47d8a1b04ba0e0c56f425d8fd21a9c77d876704ba27bc13089708427031c5c0874d0293271455080c70fd2114c3538b65018e2a840a487e923c635d45848c1b0426272a130cbb70fa9084e5678aa1074e13ac3f48ba3179215fc19a821304bb43a438787d482931a9c5b28aa1018e1fa48f189cb1542031c3f48d751612306c5678ba3179205242bf8335042717bc2f8803115421fa41d48291221e0f841f28d5701623aea0a4cacf174615fc27590e90e1e484490c40c7938a2a840a480c704ba0c9413086a7042615fc5d289ca84c3434451891ec818f1b5c06386a7154209744fd877d1242239c48f88fb12322b3c19281491aea12943a689e512d626dc4d389db220e27a486b85950e261e743cc8f9b047a09823a6c6a713f61df43a5c919159e26c44e18d131395129684b90d11461031e12e8aa1018e114e2f391bc818f09748f18149064a0ac46ba86d7018e114c4e240c789d624548c691f100f6031c24d907f04a24542229c6a70efa24645848acf1836280c1878fa513950c96550825d02921a9c2528325042615fc3c2432582921b5c25283250d4e27ec22944a59542116684b8a310e0e0d945f6432595420c942f386a70efe246412e91e309ee154422c88d513d1116635384f70efe246419285d11242239c48f88fb159e13ac6ba8551236611644d389db13022e84509857f0dde1be40e084a523fa255222cc77f08b22462192c6a704ba478c823814884bb05246ba8aa10d4e15443ed87e704ba1f1c62082b1064a27ec3be891916122b3c48089cb138a1d0e5d18d3f17921bc47c28485066a040411c832b104a083445b86e91d721baa192c2b115421f0c3e385f10bde1d0c0e0874b09d61dc43a68405006224fc24f86d7237e3d7c10d8324927f15bc49f4c4195421f6c3f386a7188227ec36b845393961df448c8acf161243943be891921c2114a620caa10fb61a9c2a884f7188224644e288d5939611666ba8cf312f509760a48d7511aa310412e89c484c31bdc75e425d954224643ed89cb159e2c2415886d715421d0c0e0874b0d4e34fc5e48f851746121419a81950afe28ec130876709e23e941728efb001e0c3c05a80b704ba449c03b8459004612f424f4261959e2e8c2bf8bc916121a9c7c2823902021bc4480831121d215d423186eb02ee098481848d5954205243ed87e70d4e411c3c2920f154205243ed86d70d4e411c3bf8919159e2c243f3831111aa1d9c77d8383089243963788f8521ca0c8c689897ea08f0c4427589c511ab1e144e5857f0aea118c3bf891912022b3c5848d751a7e46cc5e486f11f0a43a424281010dd608e48f547858efe2464567878513d2204e82389a68f0b2b3c5d189ca88a727a44d388131301052655088d502921e142f385a908a5309e48389628f0b1b5c46a814923c61a9c3c2472f805a00bc39283b10fa9186e005800d080a31c2229c4530ece32e2229c7cf0e5e2faa0a4c8d515421a9c0a486d7042615fc50e8c630f89084e26e85e708a6309c2a482130ece15dc08191e08427412430d801f020632520a4c6a7029227ec915877c8293488c353877f0dae48b42e884eb09ee35d435385511232247c4908b09159e240447d88e70f8a48a42bf91f1122a084c2bf84eb0d4e306c0a4852b08c60892916caa111aa1a9c3bf86d71aea246448b8b09159e240450d87c50afe48b44f2922f92d6269c8cf8994a45b13ac2ba84631732306c2958e7902721f543878a5a91ab2a8435387db0fce23544fd877d24432464567920c91ab2a843ed8c4112322b3c91184eb09ee2a8491085d10e8607043f38d750d4e15443e2857f24523aec8c686d7140608943be84631232247c4908b09120223ec4738149042727944d3899513b625547c786f90949052646a86f11a7e3e145e48a5b1f1e1bac2428239068626a44d2894b04261c4c0a448d5932e262c4c9895f1292235425252299aea1a9c3bf8919138a48a46798974a4432a843ed87e724423104915c919159e488c912c7c5231243843788f8f133e344c4d25221a44a488455087db0e8607043539137173231048d78ebb1232245c074807b16122b3c50d81391df61b5c3b4830f143a48ac7d289e512d6467c4d3522b9f4a2652912caa10fb615fc6208919159e1f14911c6d71439488655087db0e8607043f38c4112322b3c4419223244a48843e2918921c248a6378921aa44b13ac9129227935a266c4c38e29866e0a8471452258f8a3aec02b92252333486c8cc879aa44b04c43cb86f1205d488e4418acf0afe1f14910c9e9135a266c4c389070dae25c290fc1650c59443e2758f2d221e3aea90ec2ff07cd486e575879aa43313ac2bb8e790a55485e5389016a42b181c8e75137803a44da8dfd1bf0045484e3b482e0a4230eac2f887d4a41f43844f4520d939646944d0920b90d2263a904c9a510d2264a903c05d144148161128eba85d30ba444d52039762269a455c8ab14f5) (q (ReplayFast.packedGroup 6 0x401a645c14b0c112fe638a81d116352fce04189c8976f26844e18b779c12253a24bc5a9176e2fcc3d48253092e32b45fc83768107020c5c092070fda2ddc2d48bf30f5232b45fc8b0696ef020c90387ed19162ddc4c78b471a012dde04192070262322c5c087ed237e263c7e88b77161b2c3437f87090f521d94518878b0496093c3ad844719352dde90387ed16ee3404766cecd13612dde3f687a919721eb458387050ece13c4083878d085215e464a8b77097a12d4820845a9d9b16d45188b07052a1eac3a983350e1e25ec4e687b9127a22141648063129d322e0418c8b0fb2361c13d8b8107623b3409985a911ea2faa766c0831702481c8df87730fb21e2c6c383830a9a17ca384c7090dfe39aa2f9c98f134226c44bd894f0be6270a6fdc8691df237ea059ccf50372082c103828d03c1020e8df808324460bdc76680b29dfb124433a4cf583663d72062c679083230ea059d1bf018a020c91182f7245a29fc05987651dfa2cbc67a5231893219d2916c7730fca1e32911c0832446272c8df8abd0262365c4d8898f12f627344a78397067e018c164888114362b7c915c54720bd40fe2a6903ea447263c8df80c5010648ac9118fd38a9a3f4a911cd0121371fec56c829906021d943b392230aea15dc5bb8ccf19260fa484d8674a4571fec3b98d872453412482151438a9631c2041c0c52286020a904c54b05fa1e4a8dec195185d450e8df914317f531c6182879297f71fe42a384dd0f161e4c31786270eca2f8c0b18d4f14ca2cbc124875a8107272c04189c695d70c143c6408381060dee1bd920c86f30bf42aa42d1860a1552041d1bf195615344c787e11b0e1dcc06291bf0f1a32ac2978a530e4a1c9c1d88133027226c404187e11b0e1dcc8df878d14a61c943938bf703be0b443b5876f09e613c400781b314ca2fec0c942d1827244fc2bb857d091e11cc324877105a219e2041c37915d60c1c638876b09e613c4041800f035a299433b8679022e1bbc204857f0f4224cc40c84df0a0d31c62bb857d091e11cc6f58c709f5b1fe42a387931f5a2f8a8a1d1bf1b2f1dcc3f18e84957b1ff42a58d96818b03143fc902715793b2e6ba889a957b031476591bd237e2af47d6c7f909ba2dcc31380b91cde117c1fa9142957b46fc55e8be38ff213743178627021e05a4016802b1f5a2f8a55ec7f91d42294c39383b102662af28dec54701893b2e06287f9237e3b2a713c2311c4e0c62808c99b130e27844de83850be529f680a894e818b03143b987e11b0e412482189cb018a1f843b991bf0f1a29f417d92251fc724bc579c891227129f606287e11b0e294c393870f1aea48944978131076229f441b813908c6137c2be4a7d9262240c52d89c49487296c4db487985423f8a308c837046d0df65798236818b0df44f189e113ba031481c8b4f24490df64e389cb018a0df42ca88788967009c142437d818a1f141bdc929153240e44e640c5818a02cc91491bf018a02cc1bd87670aee15d43fd879321de153414c8ccf16ee0fa41f3810702720dfc589824f04050dee8df8a7c81671fec8df8a7f05ee1d9c3c985770aea0df41bd80b286fb0204909837b84b2124426c846d0ea21d6c137872c8103011408280808167484c0598e7902720f8a062c37b0ff615fc2a889c7018a27844c989e3134a18449048339070e468425989290e3a22541538319024e20420fec29d0ec2290c17040c586f61fec2bf80c5131e48b44e640c586f61fec8de898f018a0bf41828d00818b0dec3fd8671237e1e443b39011018a340400a8e6f08ba134c3a78435041600340e140c58ed21d9c338837d237e484c16f81130b9e12742478495113a15f473c802d005604bc062872d0eaa07f414d51bd931e15fc919500b93ee26b48b5900aa00340044d0437ba37e0dec2bf922b131e271c9188d0105fa46f2919c9cd0a9a48b2915c7932456263c918c9c3139a2d1c916c9cb072e26844348de7926a253c40d8de6a457263c4e3854d237b272c8de89cc86f70dec17b9229860243ba641c6ab19050dee8df837b0532488e8c092230b9d460624e918086f743bc8df878d0ed21d9c77e85cf093a123c24a857d0ea21d6c137872d005a39e4074800906f5488e08a810f07d1460624a875a9dfb0dac08992129bd7002c2798efd0af92fe6083810d192a15e425a862c892f2fcc2d48deb155a293c24b918117f1483e70f8506976f1fbc2d48bf30f5239b4248849723022eda903c7ed21a228c444c4b3996721eb28f6c99b137a27dc4f0895b135a261c8b585f299130bdc64451eb89d6169429e8522a3c3092412582e4a37f1b4c06351bd938625944d0894f1bf62bf48cf510f8306003a81cc711230521e64de899f131a26dc4df88790de240e2884c3971319439e25e889ca1cb1c444e6509d9c1a2622825d0a313d51c2638485b30f5122762ba889d0af9411e0329206a0630a9c19c8f8f070a42727e7c70b036219ea7d2c06d001d31c6006864918e13d3e578898e9a8b00b46a24f41890a3f3a77dc9810c6a260a5f8c7eb1e81012e0258bf10afa123c2bb4ebd826604f40624eb985e64422679c57f0451310614983de98370eac0184bb7803e12745fc40c78d92031a550d19f13d9245639383a90fa923561d7800f11a713cc87347858e062cbc06f91688e9b15dc3168743825e) (ReplayFast.packedGroup 6 0x26944a9897f066e2e7a347c57d202615da299c533104110761298380807b1dec1bd9073007a1dec1bd841d0ff61a3c4bd82b11a5e0d5c17b8a8f10820b82347c9c3139a00f45c089cb234a271c20e89c50c6a26c487286f11a2630d449789311252176c2ec88c7110a240c54c900b0dd21ee44a7825f00c620145068f2110ad107601e877b06f61a3c6978357036606ec3638fe50eca185492580e70e02003c20e86748d1f273401e8b7f139626c48d289c70ef60dec4bd86c7053e43943478965039a402c4a780631a5a0cd45e383831c3e1db415b82b9152e369270fc32b065a23a406f80e720f22992696c03b0f39303e70f880490832104198900b010121066968f008f4f1e9c7fd468f807a1b1c5bf8cf91fa6426a2aac3030aa900f63bd837b20e626844e189c713622734872925d139600f44e28e951a2500f64d8925d139646944e689c70c7a26844e1877b06f600f415882bd071a29ec49e893b118e22446078acf1dee2f4c3ce8f9b0dee1be419a8829104a210487c8965039a424c347880b1b7a0fac28685070a66019a87cc1b921f14976903803ca4b7231c41b8ed58a0e0aac1548ed4a4b324ec57752578ee61f845fb52558556202a929c9af02a62572928cf01037e093c7c3524f8be22352335c2b10cd6039c6a5861505b20152926c01d03762992925cf5f0046037c30a4cc38e02330a924c6cf05f641c2586c67b038219da01ec77b06f641cc4bd89a1138e273401e90e51396469474a8ba0807b2c3401e52479cb6088a308c3070f1900d614f80350c2149162f89243875e1f4a920c953247f0a7c5cf4def9bde1e8a919c81b0785438e2a68b28807b1dec1bd803d04c31fb41308f4c9e070ae44448e5b201e015201ec97b1396438c4e689b1234a271c4e189a1138a2e8431a892f1252231c4488a991e060a7c1c686111a0a0bb43dc8af5007a3772308c29f071a18425a2c6d31689438e3bd837b20e71dcc6a887e1209241cc871522995322bba87dc29f2041417601580e50aee15f42478d290ce20cc482e8472a1c71f846a890fb1b0d43462a386cd0f25020e04185e50da642fe3fc854709ba1e4c7aa8f6aa003106485f4c2b8fd240048248a33208630aa800c7e924521f4a785c1b919ea3b36105820704d607826c4c7db21a228c459ccb3917d50dee1bd89c89913054c0a8806686f736241bd897b1912263a723c4470ce932260418c891c8e17e426384b913621fec90385d1139a270c4e58d390da624ec3a88acf0dde2f4a723c7fb1912481c17b80830ba2050409a83e3066a27344e591a51d9a1e72644c0830bde17c43f28c890ee60bdc01883a90fa209bc1f383e10a9a391a6c4c98f06f636244d84c0395522b3c44d8c0303f936260418d891e16174480089ca9b133624785d20712f536264bd80830da6272c2f785f10fc21dcc5fb8d89185e00c26c4cf0b076209b46c486ef0ea536267f18bf39f1e438c3cc437b93920b365f9837b059a362431e89969b1317949198d889e370c0478d4d899b12179c2e8863d13e226a44f79187205a1eec49d8875247b1b7c8c5523b96d200c201ac0351d3131c636a8c70859b0b344c75235927a0a7c41b42cd86f60b345c09234a4733ffc3c55237860e1e4a91ac7ef0b521eb415e87a904a60ddc0868e358a8e38d2166cbf306f617942f385d1059a48ce80586d322db151c26e905f1c4f005c7b542cd854217f42a88e27139a26844e5902b070e0cdc2ce859f121624f449d8885106e2b3c43a84e509c613f41188317059a20a40bb880a96d31fe436984dd16d1389e150899f137e26f419b902b070e40b4485848912762b3c43a8e2699f31fec18082991a4a17e40a08cf89b132c346ba437b938e2fcc1bd8d89131d402e181854d1d9d36265c085d11b1227344e5916d1d9b2d3c69c4d898bde17c40188773075230be3f08c2b8e4e1f425dbc7d906752c3e61782c9033636221bdc98f17e626c41bd85d1057a2c3c6808bb713961fb45a34bb785420af46158d010fda3f4436a8ecd139a1eb469e83351286206c5db4c2ba0162782587cbf306f626c491187e10be217bc3b98c2b13421dcc1508337138600c44a78f1907062c3a615c2a113c226b44ad8031066e2c3c3938c2a961b1fb43638b0c95d71fb436a8aeaa4471b4c8edc54d19550dee1bd898ea0031e548d289cd120f40ac4d0437b8f2a0dec3b987e1120e1b1c3c682a1136245b44e1892f200222441829138920f1f841508795244a24bc44289b1138626844e29001120e2d1c4b24b2589b22c92848c0650a11209e38c88269cab005472a40ed801203b2788c5fd00491e9e3d38d3086d70dac788501f8fe643446578898919f1fdc4674393854e0e4a72ac543203d11463b2845094d31abc72a40eda12203b230ac2b10c291e9e3d38a68a04f1fec8135077804241da788c01d1e21453e35482629cb30ac472c50d78fb61cba547c3a3151d072e35581ca96570084595433d8a420cf2847c141229d41ae31e90d6a0b300348354bd5853e2f525f8c5ed17e11a2615086889dc71ddc771502589de423a7ebc6471fad401e3bb90589e5f137481243d387a63cba7e8c3111fa124563f489149f9f192c7e744ab8b5e476a23ec47d095536ce1598db29ebb00bc82e4af98eee2be271cc6471c713d4e1298f529df339f46214cad85fe)))) (q (q (ReplayFast.packedGroup 6 0x1f644698671056e0cb482c836119f205c2338c0e5075e17c4015802d249e2d8427882b10aee41643388c4a9a5306b45fd87750fc23544824803099f30bf45004ca78e56003c2178aa287af0eb48034261962e449a0d6cbfb035a0984326864f07ae03940a08c9487af2fec130864f035a1dd41eb8ca7156e17e42fb81dd2105329e1eb8bfb04c2193c3b681ad1c0a039c2fb8a569873349c694916694b3003c0738a57876e2d82130c1ad0ba22fec3ba88130d7609847428a590bd203940a08ca70ede332c44483331e360cd4855820d0e1e27344e58cc31872295c8704ca797f6204c52c802b035a17a407281410d7633e465387751fd632560158c94994f1aec3ba800d1e89311e5c88030987330e43db4b219e020cc252ccbfb0d8206b45fd87751d0a00c42478a5114b21dbc8dc4a5997f645b45fd8775035a3a145904813835a17445fd87750d7609847428813056e2e4401885e901ca050444483331e360cd40c2870f139a1edc49d8acf139630d43cd86ef1b99290e1c689ac90272fec665914b04c206b4781802b0bd20394653800f10260ff403486711a52088c749481397f606b4781802b01ca050413087750d76332c8a58ca70bd23a142e8869b0d4245dc38781c703ba15ec2318dc5188e27343db893d1276224456789011e7a290c61a8813226a269452c897e9e7b261c7ed89ac9e071dd435d8e85006217e43918a630ff2185c3ac4e858986131c34d4ca7827e05047814c95945e2d8692383329643123c77e803114a22cc479e4a6384de09ac34e46178c2e18743c54a5184e209d434e448d8d822fea0d6c1ad07af2fec19dc7750d761fe474243278ffa3c7a0d6cbfb04c206b43b5864f1c0a039c51d83210afa19c4017846d16c10c86073833b147506b65fd86bb0eea298c5c881ad005a0f5a0d6cbfb0eea1aec5318b91056e09841938383091e0e9407281ad1642329c2468c951ebe0d7c19084d905362944713c6970ea9294619a87750d3a1c3c5284c95856e002419881852346007c8ab8c94891b330c24681b30b9e044c8a84ca780120bec0d58ca696430adc35d87750d361a84387818303160cc419a836114ca29464e687b912762b3c61a89ca835b298c1938261056e2fec3ba86bb091e0e940728b9107064164198820d043a06140c5869d0e1e294414d81ad139a389c3dc893b159e272c40989b0835b1aec59087310359294635d87750d3a1c3c82e89cd138a1ee44e5893b0de218dc528505d8d761dd434e86a117062c8421e8735040941666948c951a4f007c6934e27934a25a44f0897f1dba1ee2531cbfb0d761dd46658a630e42130434d857d086645ba531c261064e2fec3ba86bb091e0e94072914b14c644fc2be82b908c6003c1fe869b20b21a84387925d188f1aec3ba8b830cea07cc398878c96c3173c11181151f0d129610e83308677129462341ad8eea1e343c5833b060e228c0eb81ad088a0812531cbfb22964172247cefd1626298c34e432784c2234c5fd86bb0eea38145b0832687af1c845b8432784c2234c5fd86bb0eea0c9c3fd848f056e2e4401880e5065a1e3418183d720c9123e13088d317f61aec3ba800f09e2389c338848f085e3bf2193c26111a62fec35d8775064e0adc5c8803101ca396c1968333030a482400f8115192948261c08ca705fa05c604881710285329e5a28ca6864f09844698bfb0d761dd400784f11c4e45dc1fe83270afa1c8c06f869d0b9e09ac24e84950ea9389e2ba857701ca389c77e517784c219c45fd86bb0eea1a8434d800f0e46400c278822301ca452c694832ea2db0adc87a4a11886628428a5c2b114b9450e87a800ea25b00bc01684f10e6e15d284dc29f1301409e327800e9f5b10bc82c4f1b8d3a076c0c5917700613bf635090030d35389e1fe800e8983130425e869a891b15e464a848d1df92fee041803d0fc71dcc3f18e8689530eb401843cd8ff21b548a142cd897a115a0ffc2b722960cac199824b2259020e01e877b03fe0b34041897a83ff00f42a381ff1d9e402c36984dd05ee45b42f29027079a12a25f1c7fd0a8e3c6c55e8e268953151c3fe86cd0f161da43b28f1b095242ac885832b01be23a4011917b164107fe01e85470ff21b4c26e879317f607fc85f92090bca2f8a5fdd09b0bd204cc31741ff807a151c36987f90f161da43c98f5109ba2fec7d685e50bd23dac93286d303fe00c43ac875b04ea39c420e832a97f71b4c3fc8bfb0bca17a491d8703165e353c06f8e35021a0cb284dcedf21360eda932d237017238d42d3856f1ead498e1238f86a4c318f43744b3185722cc21e8c4d50bca1d6414b83d11a9e18b2190cf5f06423d4c248857899bf337c3dd525f85360904125832aa4bb26844bd89c514b2272a80dd073203615da885c7671eae15da87cc247083a0cc284dc26d0eb141ce51d821f0436442c00742898512477a809ced10cea12440114fd382420f02768c67904a219d2514c9ef12e207345144ab786021fec55b4e9583c20822247c02d0056039400783270446123c52647a78fe21e9a70fcc131a79204e2ca88129b33192c7f5427384e60cc2697c75b0ea209bc14d4c358f3a1e6c37890e096ff0a3c10448139a26204a54bc95510822602547caef0ae61eea4a9c1c7032a0812420c29f1da1208604482ed1b322d0a402c993136a) (ReplayFast.packedGroup 6 0x3cde1d6928e8163010c89b85f1140605ac75d80b10fd20a441d483e705b20f92058c0431736463493284eb0aa202c45c7c9c5042727243c08919159e272c4c786f101773e3c4d040b1875a0ac4941927f13921e0448c89c51396097403fc6a9138d010e519807f082e10945cd92650e4e003c021857f0b6241fc2b785210516086405d80b124ce1fa41d49129018e35d43a986ef141626144cc89e713e625bc10989ec941742343bf8a0b24dd02c673b80b11a6a0c2c0ea847b123228d63c089c883ab0a2c36b81d50352080a05dc3ad2205010e393807f1b8a108421292651736010c93387e905220ea406387590fa21d4c22387690e1a45ec78d404380fe433c0648417001e1c9c2128409173649942f880431a6a02ec90d8b8f07fb07fc10fc99913e6485c93541ff93961e0448c8b09159e46cc4e286a91a7d02ee8678ab30e4e17c42f7926509d649c406f841d07020a2c6ae8526808701fc8678417001e2e6c021833d1a86040c058c543171a030475780150611010e2a187270be217bc9328b9b075a49c406f821f083a0e0473b81ff03820a2c0ea87550612112c021407f946617bc27580b10d9241e48308b270cf2330c768852f0a861bbc597907f1d762acc79b857b08e600340de828f01761fa41d4807e817741fc2758ebb00ae2e6c93280bb026246e4913919b1a2902ee1478ab300ae2e6c93283ad24ea0cbc185829d04e24a548dc40b18e4e2e6c27583fd0b6241fc2b6828b146a031c81787e907521d4c7a983e107ca355c05d80b10a5140be27583fd0ada28d45cd80c720fe49942f79281139228d414587270afe40bc69a928b8f02246456787c5139544d6846877f08f62462817c57f205d395672a8309018140be09885430a52015c89a902f002a11742158d471f16426c00681c7057608143b88ceb0f9609f289ac9e9226a493a51ace0514694a061fe907f051615b42b7857f0e4e49945cd84eb075a086c49f928d065e09f43b6829d2516101c19a8f53038e031c2158755087e14a402b924f213649de4c289f3242e244a927c9811a5a27a284dcca9138d40be93b8f33a11a2d92796d08d0efe24644418d751c5209749274e81930a27cc90b90fd053e244a714d09b205d28d66248fbb03b6003a1fec5ef173613ac2918f3325023aec2a18f37020a15ec23983fd146a38a43f4829107523cb251ac4eb0af6118c75d80570a4614bc3938b9b24ca0eb41398e81146a0a743b4820d04e21fa435292ab242e46e2955c7811232220c480902f13961bc437552a984a6094461452a7802a3daa759ceb30efd41d67a990749e7b150c79e52a58616080a571c6d115c538a64e4898f12f638a44d043cf8eee15d47dc8dd1192644fc1d887cf0f0e09641e782b505c14a8e35b86471da147f625e83fd0d1d2d7617f8b5ca39713ac8fe91ca877341748a880e7077147961d691e49dd341cc77448c991921dfa46ac54300122352950cf87001d4a7e1d780e51cb54a765d289c4a53720544d65299a0f2404a94bc6471fb94a563c0891911061b44101819525270b2c4bd4e8196623a02948cf5f24e14a3e158893ea51b15bc83f910320c93a0627585231d76150c5598e80971f1ddc7028b8ea517381462452899416272a240c4850902181a943c63713d14a1630389e0a50718cc7ee8d7494d32b3c5345281803e1084799527f9c0a3f72292c06f0a493cce27585231e663aea8e5c4eb0aee2acc75d5179a2f20c6a615cc2b0ed21fa448a83a70faa1c948e5527d852a06d4105527ba0fe15fc3e2879d249a06ec3258649066a30a4007517d89962ff26f5c0e7064237ac2be84b50eaa09041258f8681b31fa493284eb0aee1f54392874324323aec29180d9156602dc8be527791062b3c0988a1d24ee29a293cc64b036219da93bc6f1205d49d606f811104e628ca939c295041609443aa5271856e00c410f9127065541c617c9070a2fb0f8c8be83e6a4df27a44c38bf512e149b6071868ea4d740c44d550598eee00b482c526985260f7c0f98254a4cf1fa4478447b91062b3c3e2847b13d1486e0e090cf1ce203a2534d21b131626544af8a6912e949963ed91e29f533ea44c95263974644d292ec79d13d2493e4c38cdd196528463268a11006141961d69065001d28b6323841f1b3228b43b852478aea28ec3c3523b801e039c2be84b5097a17240ee82950eaa094c93147878eee1304327878698f3056c63c521793ce1bc44f9502f93d244d48175209869229d28dcc9f3130a43f448951a983b22b12750c935110a3a8440d9217131545de2178456a0332274239868f003e40628b3c1d90b91419615c893ea0bb0ac48a8835f04860cc282cc7d702721a3c2be83fd1545401e3b987e11b013fae38f8a5291ab13ac00582b901ce23540498a3b0a3a01520b8c3af01ca05c23d1cf45008512ae27584ab0a46421c49f88d280770d243d1829f00753d160b6810b021e149a6f3cde71f1d3c6e2758f1a9e7b01bc2944f1b844a149a561c54115853a86098892f126a221440d8ea1202d1f3617d91d28c370ec43e681390afa186c3474f03a352265a750c349058d3a0679b832e9a5315045604a838bde2c5a478c3a911e129763668a8280ff3cb403f47ef856a297224bc7ef092d312e26083fd1df919c65fd8775035a34a401685f1075e03949228e811d42)) (q (ReplayFast.packedGroup 6 0x4862028c7e92422486483f829716ea00c2026c04b00862e6c11284eb009a16c483f8051165e49e4768867d0c92092400781b10e4a134c3aa41b1a4da00c2028c051009a15fc01d80aba4ca2e6c21d4051809a41fc2d88b9b044a13ac0288b2f24f23b4479e862a80a3150c026857f00762e6c112926500a21c7c39280aa80a3150c026857f0076012c0218b9b044a49942758051005a4164055caa1043600540554171a3fa15f2055c04d20fe2e6c932857f00762a8414a8131009608942758435001a14a40f08057040a06544e587c5125e221494940518a8613ac01880511e7a407201dc04b008602ac01d87e9074e1f543e987250ed2472c83f929f006102ae5cd822509d61e148e5867d164e41fc2d681b10c9237ac007403b8096010c5cd8225007601342d881c501561c940b8803081572e6c1128043009a071401d85ad0096499410f80aa838b499427588d5059902ae69a830b20fe16c42bf822509d600c426981c50156421a0e2c01708b610c4216800f056e087404ec09d130a279c4f9921721fa27b40e2896e813b1e0448c8acf013a0cd4931832b07061122055c4d3052a49cc3aa8445083a091c26485710e6e47a4007403b8096010c5cd822509d6150c05585ad059a00ec07283af043e15f47ab87d323fa1cf422b42cd8642039c028857c8077010c5cd82250096150c05585b10afe499401884d308c2115c04a89c5002a10c422a80570076272c8468ba4843f03941d78f570fad02ae27585750aee0394018805189a60b32025cb9b24ca010c11284eb005e00ac48a804d0afe16c483f80510156002c025868f019239e422a8d35043e2cbc951867d032a06dc50e919d1d4224ba10fd28b043d11560b685431ca902ae028804d0b5a16c4015802f00862e6c11284eb203a11cc202901317360894393802f009a16b4015804309d6014480e84730b6203a48fe80ab0afe24549328aa1043610ee69a928b13be26644f9921713560e146f3421b8a863902055c77715450146026907f051616c42bf8043122a1c9c5cd822524ca13ac2a883d7075a086c3eb827d0eca1da40e38ed123ca0cd47a9843b0eaa132c0288d35061612ac22a820b013a277c4c289f3242e26ac4ac81531bdd02763c0908d12322b3c92e40518a8614a402b803b1e5a00544e2805108b900ee4c289f3242e00ec4d540518856426a026d1cb00872e6c11285ef0be2010c0188727013a371402682b500ea02ac83f8051051641d43f4875280a32e6c02185ef0be200c404e87271b8a01340558f370afe10942e8926500a240ba055c421219e074c78d80dd00460a2c9548d5c80a3010c0268075056a2e6c932809d084a17bc2f880310e4e0894275854323e23d142bf907f0ade3cdc1e2828b20ea01543aa8753011210dc3e1892516ce42d40e389c500a226644f98ba3054e3efa028c9cb0f8a24bc57d9122809b02742f785f1008600c43938b9b044a13ac02885b120fe15bc290828b009a1fa41d487530fa23d4c3b483e507c201540558d56809b2e6c02185ef0be200c404e80510012002c832857f084a1744932902f00a216c473b9265008600242f785f10062002c832907f05160274290851b0afe10943938b9b044a13ac23d86511caa022402687710f861f2c3a9824704fa071c5348985133227cc4d58385190129a60988eb3146701fc4e2447b946611ec4b789851332279c8d589f288f711ec4e24a338516076422685c904a2149621b875488f711ec48c9122889b0764058c0150409014604e8dc5084217bc2f8804300621c9c5cd8225219e02c406e8023051601443f48759088e3c6a112c6bd018d01462f785f1008600c404e8421219e0374011828b00a203240588b9b24ca10946e2872709d6409478d92831a6a111c2268d5d0eb21bbc12387c70f8609f461181d9134208944c2899913e60e1485742258f0249bc5348918813b010c29286c9013a0ad48d7807520fe41d4881409d973613ac02185251e7a34d436485ef0be200c4393800b0012174493282250afe16c483f9065165e0a2c3aa8753099602743f487811232248456788e7233a4a12112c6c90e4e002c00484eb01623aec0398225165e11cc33e802109b235f40de4525808613ac29282b5235e01d4501856f1a960152292c5ef0be2010c0188727173613ac29285b120fe0a2c51992670fd20ea406387531ea60f9479e8d56813b277c4c28999013a27ca550c47b226a223c4cc89ab154225ba519c5ef0be2010c01885250012002c832857f0ba249945cd84eb1e7a40ba292c5ef0be2010c018872700162e6c27580b10a4a499c3f48291018e33ec23992048a4b17bc02185f1006202c45cd84eb0086149469a9265171d02c6005926501ce074c15c83ad065a11cc26c84910e76349a021ca330162108420b8425008617c42f785d124ca2e6c393800f05664a4419e8d430afe16c483f828b035e41d48a381c10eaa39dc5c6844b1d5e40be69a902e9a8717bc2f88421082e003c948833d056637142129265173613ac86791f11a863cc478d814f1ce20b8422381ab0e760c3a058c5f10bde02c40185103837619f285ac71f216902c60219137016241e459790da8163010c89b85f1140605ac5cd918d0ba24994058857f20fe0a2c79b902f0fd20ea41b483e4a05f27243c08919159e47cc3e2929b13c1) (q (ReplayFast.packedGroup 6 0x5cc0d2cba7241905ce01d89b1131e26844e38d8912f604c419b8781070a38ac48c8917143e253c4418a1b12ca00545d98f39051e254a073c5952339012e4e4803b00960eb402880c713f615444e389a1234a272c31e8bad12f60ac407389c517ba053c48c40e781ce17c42f7907919864934948924a829f1aa412e404b875a012c84b4051807627ec39385f10bde1ddc0b986b30c8e2e442478f1900a2329c0a79221146905ce3bb803b13f605cc6c482251722329c07381a513ce27a45d39224834b27ec10940e78e4e0eb40738b31187a09a47af84d90eaa3d4c24881d282e71ddc2f782251722329c0a78173131e27144d089c912f605244b241738eee2e4414781d902e61134185900882e71c9c67581c304fa09443e38752829f002c01d83ad01ce0ae478c8c3904e5052619b888a81d30bac0e386a481b318dc57840518c8e3f5c35b81db1dfa332c21790c0809b1b148b3404b946215bc2b5403b829200ea021c00b036100ee9328b9b09d60894021803b009624543f48051084a105c2108c2b04b201342ba857d20fe0a5c5ba81b10e86454c1f240518086012c3f4891500762e6c112926509d6280c69a80d90afe41fc14b836916ea03a402880310e1e1c7c1d587d307ca0f843b28145025e0bcc768857d002e47f422d84cb029e277c4f389f30c1e43a4471414fa11a3082074c36905620e9c94f8f2b07c90366021804b0fd200ec5019137122a2e6c11284eb0aea15dc66780d900a20c9438f80e904b238ca074c4d9092247ec3ad845b0532005a06cca030fd224541d3835701ca20ec72887d507ca1cdc00b87250e823f0a025c03b009641fc2d680d9082e14841dc8b9b24ca10942bf843b008600ec025907f0b5a036420b852107722e6c932822509d603a438f8dd10e4e1c942be8743078a28747f1927a826f42343bf40e9808600ec025907f0b5a036420b852107722e6c11280e909a635143eb876920ea47843aa40e9808600ec025907f0b5a036420b852107722e6c11284eb0d1e03a4015913f20b2038c097800f0fae0f1415981af08a2091417240e989d6105c80c868f0a4241fc2d8816d18f600c475790750516112c3aa40d9809641fc2d8803b1736089406c8b2f220503665cd926501b200ec501804b0afe10ea06cc03b1406012c2d6907f1736089493282b11ebe4a7c8f280310e4a0ac47af91e50062134c06c915120ea09243aa40d99a6a15fc28e8461002e0a543aa86ef01574a2451a404b8076010c5cd822509d615d42bb91f10096324c016802f01560cf4293844f01b203a41d88fb881d30cf4649802d084210945cd876901d20c3c909890f1e6103a6649802f005a03a406e91450356053a074c02301d206d414a80091eed036619e84eb0aea324c0178421079d02ae5cd84eb007647c402185750096324c69a84d324ca10946e8842108c60af4112831105623de48d68f5f248e4a0c0b981af04563ec40f1829501561d52025c4eb0076010c2bb85751736089493291af226e148c297804b0e4e1c947c69299171d012e01d84eb0a4614bc89b80430aea2e6c112926500960c943eb876520262e3a025c03b226e46bc27580430aea2e6c1129299008600ec158831109d6148c2979137235e47c42ba8463057a2e6c11292652506012c269912d08da491c25e800f08b6008c7af8173035e087400b822b052a09540f180ab8dde27243c08919161224044e589c5138e43a437586a90e2a085c7c281a510e1012e275857701ca12a4275857701ca0ac48d791f10aea1f5c3bb80311dd2012c7af801709b247ec22d404b856241cc774828f18da44447af403b80862e6c112926509d600ec21284170842012c48a87e9185601342ba857d0afe41fc14b8b7500621d0c0d8913f001e0f9c72887d307ca1d943b48245049e43cc17f82cc809b1fa46e88c9309a62dd43a882970e19012e01d8425008649945cd84eb00960cf4026871f1ba21c9c39285750afa22743a1857f154202ac04ec0151d5d0136025803b084a01342bf80ab007601342d8804b067a105c0218b9b09d602743eb913f09d6351480c8454813b00ec28d85b10afe012c19e8417084a010c5cd822524ca13ac3bb8aa1002a027401684d308aa439c22f409d89d61a3c80c8455025e3aba026c04d1736010c275803b0aea324c69a85770192012c212840924ca35147dc877707f9013601d804b067a3f2a025c03b008613ac0258dd10e4e1c9418f404b8076108420b842508122e6c9328043044a012c2d8907f0a42087c06c84551a6a02741d6804d09d61ddc5b880310c9e48ea04ecb9b0616108410f907f0afe105c212822524ca13ac4698b7b0fae15c43b48777026e00c4269800f0992087421e9273013904de185800f03aa086404e40d9a4ca13ac09b8095057243e46f5404b80860c4401d842508122e6c932822509d615d42bb8a3b192612f43c380e501be134c09b804b1a6a01360ff89c88097150c22a845f00ae005487b8e81211a1dfc48c8b09110634fc714403b80862e6c1129265009600ec02687e900a21c7c39280d90afe41fc14b803107561f4c3b28ed1044a13ac0e282cd9a6a27244e587811232248456788e70f321e748e786ef066a1d6c68783e4838b04c42a1815b0a520f9c1f2805705fe0cd492792771aea282c37889ca81b313ac2bb80d90272) (ReplayFast.packedGroup 6 0x347c217807708be117424982591882008a054c2ff002a12a43629037015200b405682590be207c2054c01505fe12a436283c70152150c01884bd0d8a0f1c01884310bde0254005842909a6116a25ec4a90d8a00542f884ce878f0764146820883e3023c007842f09b2116a056c0a909521b141e382ff002a40dc05682e7097a00c4047813d001e38141ef842f03e21a82267c431099e116a2f8c0a909521b1417f8015206e105424d800f08f60a6452f8d5c8bdf43642118c588bcf116c2f1c49b0ea915c646390ca8adf246456789cb19fa1e72264c6d1016512a605682ff002a0a6436b9005195a060c264825905fe005436b84d9095206ac22d849b05321d54104827903c115ae67e858113ad132674a84bd805e00ac146820916260f7a25dc2ff002a347c22f845d02c2124c255c2592172008a254c2ff002a0a641048cad0306122e0f0802f005612aa1e3c2ff002a0f1c1edc29904110f1e17f876905c606ac75c87650ece00540f883c71a3e0f6c0ec86950d32122c007847b0062133c22d849b1ab90f6e17f876905c606ac254802b03c10f1e17f876905c606ac909816702b60f1c1ed8b470976078401782790ef200ec2fa87d489770bfc3b48eb905c607c490983db0d2a33ea255c43500160252254c2ff207e347c2a4877903c200ec01785f51229123667e89ca88f7023c0ad8ce8857f2c247c2819b0d462b3c31b8ba317923d0415f8351113620a46da8e1688db191c62844598976131c317445580fa15042128b6f124e11460d9844f89da13bc00744498d9a15048374445853609a4136832a87a30db43f887aa879f1dd45e543ad972e1cc43d743899a7a2d3c8ce437b86920e345d08237126a2214448881b058e3b6c74c42ed912208da0d2c5af0b7226442ea8992823f0e34630411d823e0474176404b95161eda01dc03b0096365c0d2403b834a00ec24643258a8e2a1218fc6b91cad0b3608d80f1169906964e4804b0bce0b340d28a83237e0c7c39283d10fa90c7e1c4804b0bce0b3439781a5859a00ec192804b0bce06941d691bf0062271c4d0831f0c7a48443b3870f06f625943568bb511f6247c1e7878286f700c4025815f0756179c14c83e509ba0dea21dc949247e25d21fec1b714c90f3e8e39172875b0c940d2804b0eee0c7e0188bf11341069618f8389059a0eb401d804b0bce26c44c789c706720a9c1c283cf1afe137c0d243cf914e24641e08c09028a2dcc4a741a58096179c0d243ad859a012c2f38c7487130c9416683ad071200c402585e7018e135482487250ea21d643b3824d1a9e18b42ba857702061ce21dcc6f70df220a21d6c38907590dee3a68f530eb50c7e1bd831f13950e2602585e7075e0394922910b0ece169c2bb431f87120c7c192804b1d2200c21d6ca8300610e2602585e7063e1f4c2d48139222e293c8c8437f836619da1bdc04b0fba272a192c04b0bce0b3419291bf0e4e1f541368cc6864b1ddc39587ce863f1d9c02585e70b5232e2178c64721810b363f3804a80a3056c90e404b80a200ec5fd804b059a1dcc38f87ce859b1f8402842b9a2ae468a112c0e50d1d087e38187548433191c359869a83b7075c771414f83160772028c9c90432053c01d81db13f60144025821f237e26c44e189cb138e263c1538bd10fd225ec15c822512ca1ab450f87810706247c3ea88fb0e1e3d2a15cc9c50e961e0212eccad04ab060c0f0422585320bcc54e8cf503c1087e0a7805100960e9c3f487d30faa1d9c392803101ca442c347846f0af908660a7804b0eee1c7c3f487ce829f053c4e441d18c9e24320a7c03b03b607440a74213837219f20e8c213007627ec0ed80c700a21ecc2a889b1138646944e589a1138e1e0431e8919122e24844918bad159e3bdc50d88e7103625ec3ce8f9b0f320ac419a834b0dde1bdc414801b104a211c46f821900621284392821f1062178c1c481d1102a0234178421f82962efc783860e843303941d7832c842700ec0ed814f0eee00ec0ed89fb00a2012c38f87d7075e26c44e189cb0f0224645678d132165076e5c089c903b60144025803b1362270c4d089c71b12031c31e897b183a0a7c48c891712462c244418a1b1036375422c898f04260e1465191e7138a3b9c0e786a9179a2f3a109d0d71b121f6c38487650ed63bfc30d87ce83ff1f4c58b8c1a83b7012c63b41d5842e1baa0e2c0571de5014601d805117f61cac0258a5280a301444e441a5959e21d40ea414f93f60692028c03b00a2053c02581c483ab0ce458c41c593f624540d24051809631dc028414f805600bc025803b0aa20f5c1d681db03aa1c9c06389150fae26843b287670ed227ec8d289cb0f0218f448c8bad159e053c4bd879d0f32271492683350dde19d40e292710932492a0edc04b07ae01420eac04b07ae271a0e9c0151e150716017901b0aea037c649901282e7347453240518e4e031c3ed80511d6a09b43a98de11971014639387db0fa9012e2f785f1006200ec025805117f61f9447840519392014401d89fb00960ea42e889c317021c9c3f48291018e272c3a987590dde132c0b941b187c20f9c855825904a604341bf41738f0224644908acf11ce1e6c30683351b550146933804b80761c9c0258bfb0ee630bc3f086bb04ee09b458885c9087e2e12025c03b13f60144063804b06f6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd7c33545ef85a61aec3ba8a7f0bde2e8a2f8c01d0b9517be49485e79532178e5a489a088f702a417d87b30982150423d43cfa4a230a2054ccf906760f3c80389cb0d761dd453f82d30152270c4e689a1131e37ec4a740a981521974803833b031719c46b740a98cba26c46358b89200e273435d877514fe05bc1698c6b079e272c29780a91552231c471892f0c0e1e6424187c50d761dd453f816f05a60f3c32e89cb118e24bc3ce823d1186216c54c8671031613842b0846717461b6c4d388c10f7902a635d877514fe0cec1698c6b079e19744e5852f0bc60ac433880a900ae0b8467c8335186612a22f1d20d1266239c67c84a88b9f2c547cf44c99386272c2c289c085a71dd419d82d305f60f3c56191a485a7132478989cb0b9e11ec2c289c10afe13242e78c6b09d6149c291807505a6105c8a1456b8c9a15aa23dc6bb08f5173e2a084c88ad70fd474744c9867613042bf803b0fc22ce424644c1898233e44a744c1898219c40b784c90676123435d877514fe35bc2b589a1012e43b40a9860911c22a645a489cc89930ac43f68f4d06c61eac583915702122c82260c33b02de1aec3ba8a7f098213249038571931e35bc4e68d7b1ae1132635d877514fe0cec67c856b0992253a2b5c33b138513264e5912f139a26846fd898e8983115425e848b131e481c4e589c3098226c42ca8dfb134113064d889cb131e12f43b084e50b2a268490691a1205624bc2ec85db1122377225ec9cd0076122a25dc331065604e476f449387060cac22a448ba19226c222ace5d1fa22d0a194cd6b131d062e4e886f113ad05be35d877502de06cc6e6818b04321cc43c585470eea062c10c871f0d7605bc67a8647001a06cc6e686ff0e1e1c040568a650dde0bf4159915714fe270c22a89cd065202044e5848b0ba215e46b6448b8f6e24ec5678bd313610ca61729151066a26c48c1893b12862b3c40d8bd30925062e19487f903150ca632386bb02de06cc33c877508721e2a0c5c16f0366373437f86ef0d7633d417e864714ca0acc3ba8b9114fe1f843988fd7038e062c22a86470eea429c4e689c321da122c40980d7091a35bc19483830f762504255c8e70951122e4d8898f1fa235ac4478acf17a6272a0b7c16f0eea1aec20c842f18b2122a254c94f13862ffc4d044a5935a162c4cf416f8c8e1aec3ba800f056a49240b7878b091615042a384391b2a1dd435d8647001e0ad4924816f09161e343c5852f249a29fc6618023087210c421f8b8305ae12a401881dd01aa3eec3f784df09e618546b7848d094912a65318b848917191c254416f8c8e1aec926848b0d76191c3ba800f056a49240b784a99d1a0862249c95b135a38244cd416f8ff21fb435d86470eea003c49282b50ee213cc2e287e100a6012426f8a7f092633e40b7811706c212346b7864721da12964d889cd13962d7c69e44938c8e1dd40078925056a1dc427980530092492401581dd0ff21dd41bc90ed0fda12342e287e11ade191c35d869d0e62373433a8409087211ec63582d7022e05144d886090ae22392245cb2f19890ca61b0832888f71dd43c587f91385105643c8d191225104672d900f06590f6e15b84a4878f3ed401143c5832a0b3a04dc29f11d623cc50d886b156a3f040f7809b05950df63fd8b02852722cc002841083c31eac3d48365195d070e15181618c8a226a061c34906f902b62608472811f04fc0f84085923224ec3df878113e901ae217841908b5014600a82ff078e01b414c90d3195a075c018815b011e014400e82510486093c0db926907d23af409e83a507561fd43ff852f0a8602f402b808520d201ac34b843f24e501ae00585cf08b6132c1c1908f139a35bc3dd893d127625044638acf11ce01ac4de80a913c101ae67e921480a30054036829905fe434c65681d7011e056c01181c300d6443c217841908b602b402883e9027a044405e40ad8e8a11b2035c2ff00d611ea047c01f004213640e18423165e389c22d406d85fe00540478161015a1b141e3903703c2008c14c90d3195a0a4c018815b017a01b4061842f221d0a4e26c84cf0e42178a146cba31389080631a8be6815b02b42a6852f05fe0054100842b09920a6480281c71392271c4e286a917ba2a4c58e420182c20a4c100802f0519058604782ff00ee0584674429380560a3636b829904bb0bfc00a825d0411080617f8015040201b401884ab051a1b5c104900309b2179a100c6d7002a0bfc10080c385fe005493e8023002a136422d8415001d02b617f8015015a0a4c06183c50526023c5ae815b002a0bfc36283c700610f1636b8f6b08ba124c93e802281871b5c0478b5d002a0bfc061806d015a0a4c0ad8201001e10bc7b58ecd036a13640114293811e005417f80c300da1b5c17f80150532134c1048cad08be060c216800e840306ac100803083e317d401d85f883c306d414986d7195902ce24e85c6815b0bfc03b81611a3d023e36b808e815343242b58508811f023c05482ff002a02b4016815b01660f140f0800d2019078605482ff015a056c68f808f002a04f476682dd107502b604782ff002a02b40f88095001207841ed41f1815212ec04782ff002a0a3465682090356122a047c0a905fe005436283c7011e00c421884bb015b01b404a408f8d8a0bfc00a90370152023c09e815b001e) (ReplayFast.packedGroup 6 0xae43f687a90b6616f46b783d108aa1c3c3e0893d0b82122c5e48a0313f2271215dc7ed0ea21c3c24587731ade0cd42bf8bc9057634c41ea82990f2627343ba89c70c4225ac4ca81cd072e44f46b546218a5e04c431a8839103a226c40c888112761f04884920f081a25ec4b2898f1bae371c6fb42bb822a34bc0c58376810f010c3f687a90f56045419a80231cda2ab4850824b0eb61374043426b826222144698f02831b09ac39640878fda1d4c38781310ee611543b380870b8e35bc2a085291ffe015c3e0893d110a0b244bd40878eea1fb48f1803c8087021c3f687a90f5604543c6878b1796008c7368aad2142092c3ad87531a461884387854d0a8210fc5b9803d0e461a84021818d0ee2332c4518306831b063415d4043838e00ec279804308aa17444e687c1127a2f3e4488328810f1fb43d487ab022a1d943b5878b1796008c736824b0eb61d4c69186210a82021c5b9803d14be1c8c7028dc900852f2e3f6878d022a00848c085bd0b8212541ea8d2f03162fdc1bb4bc98fda1b1c37f8bc917961d943c687a90f56045412583d50046126424a8c9b03f634ba5e5c6ff0d8e1fb483148d591aa1ea25e4c6ff0d8e1fb43ad8bc9172639aa5e4c6ff0d8e1fb43ad87650f161ea43d59181022a008c223824f193509ae13c826b0ea52efe0b387ff07d12ede3648cc2974b0a441d483e687b31d541ec8750965312747a98b28974715247b14b8f82ce15243184b8d8b724712059c7ad01661eaa5c4c773176d2dee03b8de496eb05040f84b738f52363c3d547dd8c9606f2385c70b06e60dd456e8b728e171f743854b73995e3c92385c7ab0f5a1c2c657407180e2003a2f6c5eb0bd92dc66f1830696df131c0f84b6785ee3b3a342c2fd0d0917b62f68030969f130c6664b4d9c461e625a3c7751b0122364f589f112e60a7c5a5888d146d2d0e1588330967324a454c87c11399231691a8b488fe31f3c3e88c9f028200c21dbc079022a149a0c5c6710b8a1fb40c5413986620cac09c83b683172d1c4d8818b0fe219c42e282b90afe122c4e1894f12f623144d0418b8ba219c42e2818b0ee61f3c3e9827b075e292c0184abb8c7a0a7c60747f18ce217143f88d31093a0d7418085c7021e2aea598c5d5186d2ca6196917b0212008a039c073001d2c8669e8b1f93e226bc4b9919f13392c667bf871d963e3bb21ccc71d07321ee231fc7ff243d13be31f8dac89db13bc276800f0ed62b8e2128ae28f0b06a43c29022962f10bc20b8456962b1adc8ba852f110e42c2572c6770cea06ec5724b0380fa2b262dd8526910f13bc276800f0366221a550c79913ed2a760eb8192844345941104a9392721e020d8c1b1078e126c24e8a9d05e62a4c101c1d703561afc14c8202953b01d4277852a952706c41e3849b0922003c32684ed18910f1e1798d5b04b20f1a0d8c2b3056a003c20b82b505661db4007876f15262b5436282990ed20ad4159876d001e1dbc1798259085e312434d8c4b0e6206c2549c491189106c61f4813303612a166758204950742ac1d283e494d3152c7754a4f8862353251dc03b138115c624587b30ae1287626e8c9c941702c49524a03854e263a4efc07d0045275e29d89fc92a726a435689608e9f152400a874e924b13848104913a0fe47c2487c2f9002a1b440dc907119ea3c2c8008b828dbb1b743cc42678f6e099c3dd490d85ea0db41f145bf8d9e48b20f0c1e115ba16fc1b387ac920b0bdc3fe879291c30a7c8c18ac9058d235624c8e6a91a7224441b8635245d22766a287d1098e1f4a28bccb10a2e356215cc7ed05711f96291852709361a7a15cc3630f5a1f9415c803b0b5e06b23f2c3630f561eb424e87e50562002444580231cb2011483b488b803a044c79342b986c61eac3d6849d0fca0ac479482471962008c15c8113030a3c9a3f7c2b106c61fba438c33110d709cc409c18519cd1fbe8528f668fcb0ac41b187ab0f5a2b74385810922ae06cc30a47cb8d5e46ea3e3c6f9069e1e6a3e1c59d0d1b1bdc3cc435585960b1c07e823d06a912be596871b095e1a323dfc53b1cc51ef65548d7311351e8e35c86470d411e1e2b3847f0f311e16120820482ab307c0aa86088e6f1dbc39b474f89ba1b5c22f474d85321b5c664474b853e305a04dc1a10d56026c6fc47458a820df239cc5470e711d0e1c6829f01851d0622489048e731b4c7314737874e0cb2395cabd0ffa2acc17b879284ab1bfc5f540a985f602a2105c545002a2ca45a383050ece1e8c016802b1ed61d3c802825504151c262db8cd88d4b26fc2ca89f68d2b41b46b2466b802e1182328c761059118ae1b686ff1d8d186e7b5802d1ace189c317810f02d118363ba85470d9a13743fc90bf21a200bc17b8f551db217e6262845e8beb0a0c293446788ce1c4c37345ef89da107c2958f530cf50f2635783c88b970bcc8e94003959e2aa42708ef10f32141c11e80fd090e2094407801b108622d400180670582386c2e54003800600e47ca45cb9552371c0e18802895712642e543cf8a7a3872169c2d30ba23fac1e789cc85a70f3c4e686bb0eea29fc0b7833b05a602a417e828d195614bc23dc4ab12650f3e05482fb05a60cec0b786bb0eea29fc3d984c108f60f3c2f789c4879f1ecc17e82fb1b1617544d089c1129e37ec4c782b1229643d4326800f079e)) (q (ReplayFast.packedGroup 6 0x10bc007803b0086272c1d984370eaa1bbc738841d1a223e1c8cc8455179e24ba1d9c00f09d614a40238770871310c42e481f90643134c22f40e381c600c213ec1ad0d863b5c1808435087613ac021803b005e0764026905b0eda38141e589cb0bee0a3c19083b3071209f421e8a84879713ac1e791eb0b4a2acc5dd43898a4614a42bf8057156610448ce8131126a206c4e290170de21052071ce050c9e1db4021803b1dae0c044e5843509d6038c22585d102820f2c5b0833d0a4615fc1c489cc887715141828ed6835b2fec0d68305140106b65fd8775156e010c21d8bfb007606b419d91ed129e26c44e189a1108225ea225c4f3001600b4936443b81522fea1f4c3e907c204cc79544358eea3d621bbc111049e0b741bb426184c2361a1fcc33104e6088a0c5c1e10316427a1e8c27703bd0dee3638caa86e30a7c1bd42b599fa1c745d0426b935a40444ad4269933e252c4bb8aab1345063e4ab89d313ba399c4c140e7935a267c07389a483131ddc56b40438da6010a083d04b220d025688489be810f39a44a74083805a00ac3964043812a1fb4043889901061e340218b070f5a0dc43c5854d060d020e04a8043160e1fb404387ad021a32441b888991e9a2f243b38dc302621dd46ba877308aa020c24588370ec624f44498189163d02560218b070fda021c3d6810d19220dc444c8f4d179204c404a87730eea11546ba81070106122c41b893d139a062671a826a820f1d9c6e140958fda34a4134809509be010c58387ed010e1eb47a6818f1132041c3828bc9056a062202ac055001d0f2e6e48e04856b00f42bd8577097e11cc3268c9684d302543f6878b010e3d3429e848b092e17a45fd85e50c2e083e52f8b6b006102563f68e8700862c1c3f680870f5a0dc47a6818f15d61e2c44c8131066a2f242a089cd1342083c4528881100a2ddc04a420f826235ec40e418f8fda2bac04388991e9a010c58387ad021a0dc41078b9b031d083e10788f514a5083e2f686171939063e3d984bd00761fb444e8bc905760ad438f8d75136204c43b18ab5100a063c2c089c0812b10ec4c6408780861c1c5e487ed171632c40438735012a1dcc3e887cf056a1e341e5826d03e20a6c0c5889c812b010c3838cb114622f245c580950316062204acbc900861c1c65880870e922c1c0898f53041e09a45308f5505ee02543c4829b005e3daa134c9cd12f626c44b289c51906271a107cbc900861c1c5c58a311962122c0438b07021215fc3f68775168e3bbc260820f053609b41348a631e6a1dac3b6864d204e30140c7420f89160f2c18187a7031f04c44bd89b11386253c6bd8c0e82db172434d818f03b9021e0218707196228c45e48b8b02da062c04381898ae22732043c0430e0e28c46588bc9171605b40c58087012a1fb40988ab70afe1bbc3d98189097a0aec15a870f0e3e35d43b1882f106e20f448188d7041e17444bd8d87070626844e0898f0dce1574603420f931e1ba410789c0856b1f440a087ce82db021c04a87ed0f1a2f240218707171605b40c49223056a0aee01881f10e4e294a15acb07021e3d4c183822187560f920c4cd25149505b60218189010e02545e48d750fda1e2c3c6870719622c1c0878a3117163d4c382854d091635bc4e68017060e05b41f291df15060e0c01884d30eb21c3c262903508b60a747bd83f9170d08364ce82a11311062604380950fda1e343c58043160e043c3838cb114622f245c58f531bc60c1c1f281890eb210fc6a685c90c9e42da0c4c48b07061c3c38f8a5f1ade0e9409889cd1af640d204ac7ed00861c1c6588a3117922e2c7a98b070e0a29fc15c8bf703121ecc44e84bd012a11d43b6876f05660ad4007820d0ad63122106cd75053a1d8c4499138831313046ba8d6f0916025414e88370ec624f44498b20812b455c445818909e9021e0218b0702261c1c6588bc91ea61c143b48087041a222c34282e1012a003400b8789085239ba106c7ed010e1d640218707196228c42458bc917161dcc6b787750ed22c1c089810f02123d4c38286ef044208340b6802f098a0cb4198910504460fa400687890852115a110c48b1ade2f246ba8220810f010c3838cb114622f2458387050fda021c0218707196228c42458bc917161dcc6b787751aea1da4583811302123d4c37784d304420834445868505c2003400b8789086a1172106c48b0ee635bc3ba876902da0cb419882730706083401883a5057622344c442bb8eea35d43b9826b127a24ec41b8901053e4274374426b8ee635bc3ba87c10e2226a44ee8f9f13a505b66ba8131106e24f44c789c702da2732110c18b139a02540988837127a06364c789c702db0e5c7f8409585f60b82043c48b17161dcc6b787751aea1da4089810f02123d4c2bf8409170e111c269844b001600343c9888b1ffe0254043818b0ae102561f2900b044243b41988131241e26c2043cd75060e02fc04a813d1eae04c422a826b103a24f444087c10e223c0a021c7ed0f521eac08a80430ee61dd40438a6d0932008c55690a1049e092c09884550eb61d4c691870f0576478c28d85b90a4235bc0c687931ffe112c39687c1040a00ac49e830702da22444108eae8577126404184dd0b8d021e02187730fda1ea43d58087004211e48c085bd0b66170424a8751057627343b98775138e) (q (ReplayFast.packedGroup 6 0x1d7c28241c983920bba65ccacf1f31329e03481f10ae920e62eb8838855b0ab440e4a418eda0a7452040f98b4a03942f48b98814b03e407e80a4994701bc2944c95849e04440114bf18a8e24125b4c4d70846118257ecafd19491e4e7d68c3a85cf01ec17344ff839a068425784fe8977136c25d461b8dde1e8225dc5b7175d09de19584bb027209dc34e460d8a8e3c7c7b540b98da61fe426e8c950172008424d8d2e8173325430d860d0a8e1b4c3fc879309ba2fc471a8627017205740b18d670e7200c41fa8b69165e10a25f8c61b0a8e1b4c3fc860d09ba010c3f18eeb17f617340b18bf0992f008424e8d2e992b3cbc3fc84dd0a8e1b4c3c9860d1cde02e431784c30c361f8c7758bfb0bf600ac3968ed88c3718342a386d30ff21e4c26e8e870ece186c29480b51cdd186e3fc86d314ba18342a3879309ba1f8c30d8739016a02e41e78bf18c5e2fc4017802b0bf52fc676c84590e59186e730802f098a3b62306c4dd0ff21b4c2a380170e7211841fa8bf10c1a10a452e861a8c1b1fe436985471496183491b4c918eea32447eb43d7805e00ac0f883d6992315048588425089e060c5c141d18eda193c326800f03a1322e2708d7e99070bdc9164c7b8c9a193c0074c75934616144d64c6d867e48fa523c6b51b1928f651e82730aee15ec25f8030947b039451e48f18d5a35fc52348a38eee1fac47888a298d7177c2f7c83110c638da173c2e30376390c29482e1083e30ea171c2e30bde0b9a39ec73d0b91318633887751ee531466d286790cea060c3988c66988328bc94b45ef8eda17bc61d4c3999620dcc61c4a318c9628c261cc5c319622b740dd8c3905ca1db461d841f0cf530e665881bb0b862b74290867b1f9e28c2515c585145530ce2f69243006130be33c867d0c961924597870306b6036c1fc4c2b9aa6075c3c24c29848e0cba611c591105130862c786f70f4122364468c4298371fe429e8792982f1b4c26e85470eb61e4c820861a981f162c001449785f2125a602c59123252ffe1c88d0297ef0e447e94bf39efa1e725f8c01f09b612645d741c1838247aa0e5c29f0342072c44d84df095d2fae3ff829917792f3e8338f48977b13745de4bcb8b22342a5a3c4d5168d2c468b780548973151458842618fc21dd413084b90fe12f263f38c9f0bda1f3a5ddc4d300612dde0728a1696e7297c58985c896d72e1c3134b5b8ce213ac3474b478fd2458a59cc7531a461cb2598c03b17f602a433881ad21dd2cb63ff8a5f1e0a297c01882910ea50586154816096431bc44e24b1f852e008a575c5ed0fa92b5e153868495a31af4269875095571fa438f83a71a112a262ea8d90950b1dd44e3422182be0882541d0dd0e7617b238dcb2d0e363b82539c6b9018d29b63be8ad11f31298614f812a8bbf177c1c887ba8a0b196c28242b580c60ad252ec53d1dd529563ba874494a71504588465d860219720dec1830379292e3638a729487112452e4a318c92003a3c8c5450f2122c60cd88d31c99128e36b8c9c89031584303848107da128c20988b10999144614c84dd0dae1d343ad86ff0e0e2c1c5c5863f02ca131c6e98a5507c911462288510943b167c0308ab091833e6c3e188251182218c3dc4a119d86453c5134a01871e1ee24fcc5db15dd244e2ed81210c11000e55480031dd923d6152805d0595234e3ae87611b75228e2f687d2912731dc35f8a1d0bd92236710918a8417402c10547898f2a1e22445c795244915ae27b90ec89e300342b544678c7a119a260c0e1192903ae2758912815302a4260407589e22842007c075001d036e06d800e81ab0354007406f80de003a023c047001d014e029800e809301240074045808a003a019c033001d002e00580ea8123002c0484009801203aa41ec4a5134520e62c08c8a905f01e42dd8b5a904325ec4e0894f00c62c620c7c18f1371206652189f6809f013c0484805870a2b2a3f7c10d02160b923f6c9bd136626344a6899f159626d23e0d0df13711e263c491888f4f0e0c1f147899f1e2fcc4cf47498d4a278a06ec0dd001d1c9e67a807105c10f163d7867d066a0f1220cc41922ed1c762988ab08227044c65885af00ea090c3f746a18ec214c4284469f86ba3fec34f87aa89f71d743cc84fb0cc11a7e24e83e307c2043c12680228d0b1abc82246218b0a2cc2257c29f0c6a1aac6d841cb8d560734433888f11ee24ec0f6812b039612bc14342ed85da3ce227ac29f09e9185e6098a3689eb068427a45bd8d822af22b8c3a707c515763ba8f9689eb08dc1a48ce0891f050424744f389d641fc2918527219e108434f449780f63a0a225c03b083a273221ac43513b90f2e36a81ad0a7a1fe43c981ad060a0bec1e544358e22278a20ec0e31f8d10562a0905e8713010c4e540e3835a1504071427d94be1722071c1ad04fa038c1c443cb879e47ac2d2920081c71c8c39080e2876713ac225857d228a421a1c4c27d0d861dd43c58ed70e7a0e240fc869708bd0e2636181ad04fa1dd43c5873d162e1cfc52f843b086a1a841c484eb0ee2112c0079087087a354a1c4c6c3035a09f43ba878b008600ec76b83010e7a2c5c52f89cb0e1e10d427585d1028204ec1c4857f076645b464a43b388aa2ce48ce438989d62a2213ec1ad1dae0c0421a86c30eea09f41c480e30d3a1a6c0e381d703ee) (ReplayFast.packedGroup 6 0x30ec3b78543104521762a481670ffe3cfc86e83e707c617b488981410bf520f661d876f104701ec626480f9ba618ba393cc3b0e4d01c633c867d0eda192c3248b2f00e20b92401c2f3018a1b2c0dc82590e02345a3e0ce01036e32c23d0c64b0c92328a3c7c2a924a909b635e8b8504da062236fc9b10b02270a344c6d71ed119de246848b21da272c4d8829f0cae271232cc59d182918ce41180128c371ddc2a545a18c9e328a2aecc390a56109c20f8e6d2199088636b84dd193a17b43a68beb05321c94018815f04423d4c316454b8fce2f2464f87251865144627689fc894f0a6425340c58da206e416f876d018912ae5f585110e0a2ab2253c2ff20090ede1ae87691ff62ca43d5439b876e0e6a1f8c6cb16450ede7f081ab089d0e6e03d8fe1036a376a193c6ad0efd0c9635b8a5319221cc43c7423b894e1822118c9e30a6226fa0d3c2f31669065e0cb85910b1e20b20cbc79d0f320d3437d882c82f714ec3b38b0081eb008c8338afe81a714a41db84aa804b1dd43238a2d148e19e43778195187d000619f82a1057a2b3c441817b064a0654012800112e6340448882c913d6015c0698dd707e226fa069c2bd02f600940008d010bfa220c19f82a105920c944b9819717ae2b3c7ef879d0912203c46c81a70b4201742ae400183c608c407a823103c605ec012832510ea2b3c19f82a113c62a347ef879d04761224407885301a6152c000817722f1099629d8f3e8463220c567833f04ca1e72069c32510ea462c0bb854a804b220c567833f0f3a09945678fdf067e1e742448325047621d4150880f10a60c9c01281e30462152c0008177062e0c6c1cd80d28a970c945678fdf04760cfc3ce84891c150c9e2fe832681eb0a841928acf067e1e747ef848901ea226c11d85fd11060b2427e82311c2d0c9e1928acf1fbe08ec19f879d091221d444182a1072e2ccc1648265064e13f42a54231864a2b3c7ef823b067e1e742448231184516f68a6867c8abb167427e855d1051152e2ac8e16864f2b3c7ef88750542226c1cb923c84632b3c19f879d0b223f7c2448875054208c407a889a83871ddc3f588a3064e1ca482141a7959e0cfc7ef879d0b22152a0bdc03b11062b3c19f82a11fbe1e7453882c904ca0ee40bd81c30542069c4d984fd00ba15766cd889a8387070c0d384fd136505ee0bd8acf1fbe13dc37c833f0f3a12242fe888314e2099470b854b8772069e2448875067e0a840d382311135123e5d285ec834f191437c81a6882b18d44e243278fa2227c3e7422d8b1626da0bdc17b0076039c4418acf067e1e541508fdf0f3a1bbc2bf848d125a35a41938a71032a08b2193c03b159e0cfc3ce817b125a1e54246833f159e1e742c88fdf091221d444182a114e208ec4148231113618cc30d41a790ea36bc36f81a6846315646da81770d1108b66e689d31afe137c6fe41a781960c6a0bdc6530461039e073823081eb08ec756817a80b303d402c8acf067e069c4ec8ef1137d069e07a8acf0f2a1f8c3e040f5807601644e640e781ea00ec02c80e71a66220c19f8795054215044df87490a96457a0cece85091d03d602c80e7139a1f8c3ca8d330a821232073c05911062b3c19f879505421b1c91c8fdf0f3a29c416486ef0afe065402b86770ed6191c2938bfb0ff2123202cc0f513420c9c0738a5d0a7a21d4441833f0542417c8058a710592065402b8e1d00b224440d389d11b5e067465d41a78a7a1b1c52587650ece2b24532419d91060b2401b80f3159e30840ce405991060cfc15082c914e221d4567894512da259c65d839700b213bc8c5822d02ee032c401858f10ba1e8437d81a6864f039c07a8883067e0c9c4d2855d13b632340d0841512d1157607a8327134a1fec52180e6864f039c07a8875159e0cfc3ca82a11a1a3f7c3ce86ef091215fc1188653064a065411d8c9b105a218401281e3082a069c63a81771b3a433a192c33f1ff108c65678b211fbd039e4418acf067e08c45fd80e7064a0c9c2de8ee50ff6276c2ae8303248116f65678653064a0cfc61a4327864a08c4567833f064e194c61a4327959e0cfc7ef86ef17f6220c4db86b50c8e36a2192c0e704620c9c5fd40e7846203d45678795057a0c44073899f17f6220c19f82a114d22e7c4a5423181ea2b3c3ca8231107a310a118cacf11b608c4441833f0ffa19642de8f1d0602268c192895093470cfc15082c914e20af44888db9064525465678ef1136d196644185bd12a226ca118c0f511062b3c1188659136627444d188db147e25466368950947f1b1c55e48db8f2a1f062468c428cb30a8432c89b9091635fa32ccacf067e3bc2118cacf067e08c44dc8ef113a508c615086350916226a07acacf142603d43298b2081eb2b3c5d0838714261bbc1508883067e1e5453882c9032a2c846e680f509ee13f45fd8d830f8103d65678a13054221d41c382311742122459980f5110620b4538918b0dbe21840bb81a703c6006c46d8acf174221d41c38b3301ea284c24482a1004a226c2fe85590b41186e2128a3e82f719640bd43f1884a14ec294852d0ed615fc30d867a87df0fbc1f843e785221ffc0b38bbf07ce3d4c7e24ccd937e303c4fb45cd804200742e64cc7882e3ebc2944cc58d5a25ca1fed07f0b620ff227ccccb09f244ca661c2c10d4128e60728a388a0b)))) (q (q (ReplayFast.packedGroup 6 0x1302140c0e509d60a0420f8a2f227e396a140c4eb02d6366407282811cb61db41588ed10d9e0b561de867b04a630a2140c4eb02821b3414040c781ca05048b484eb05aa0a04063814101ca45a495182d589d644fa140c02d1da2192411242378f32384411ac6f90dee20920cbc5690aca36d42c3882881a71f7c1d383b681371da45a081b9165e455c3f7862c8133026c3b98043013205ac6b789cd0eea270c4e089c7099226844e5838d169224ec4a08943159e239c40d80d3129e12a40a98d4921da0f0c1e084cb04fe08d41a684490da627143cc81970df61bbc43f8a250eaa22f438784cd11f212ca069c04313961dcc0b580991342026c2648d6f139a2d2449d8acf174225ec3b48767012e08dc7018e7500f6034c78442378086272c3b9816b0132268404d84c91ade27345a4893b159e2e844bd82fd112e27043b4848b10d21e742b1898f066a032419882df0486061430a4099a0161dcc4e6809b02d635bc04c897b05ee1fec11b893b1a721eec4c7838306ae0a0461e4237813225ec17b804313961dcc04d816b099235bc3ba82370a5e150424589b105ea35d4601423781322d9c4bd4099929e010c4e5809b138605ac2648775138e270415e823715522b3c7348a2b136211242a08098846f1dcc4e6816b01361dd44e38d6f24b1082e257888e8137026c805823703c6026c3ba80170a8e1ff436984dd1e3a1ce41058be309860f743174237813648ac4b2409b813626c40b582d5138100d611b889100690b563b989cd19de010c5428773139a1dd43fc8369182e272c377858b20a108760a283c28137112404d821d0a7a02e43698904843b1b5417d8c1a81370da43ba809b138d082e3fc86d309ba1ce466484c50c19026e29e809b0afe419c115809980861dcc4e689c5139625ec4a7820b13420e340ef8c87069202645f9420b8c6a1dcc4e683bb20be072c4b2409b8ee614f44e687750ece148c293840900ae082c4e389c5134225ec805905f129e25940e6809a8417010c0efc9cb0e8625ea0e0c2511eb505ae3ba8bfb0ed21d9c3b2816b05aa0f3c8f5853d219e0cf40e087e504a60944123832b23d60f2c1e89125227507063ba8bfb02d647ac16a90cf0a7a0f3c0e0872b079602e20b5c77517f615040b58b670ed21dd40b58bfb08920e24590854109e61dcc4e681df0afe46dc17d87cd1f6a0cd43cf89291532112c8c141df8eea2fec2a084f300421d9c2918527219e105c19e80451ebe08740d7836a82d71dd45fd86d30a8213cc0218773139a1d9c0b5820b201634044c781df048a15fc1e6852283bf1b4c3ba8bfb0a821dcc3b48765005e134c88281df24be396c1ca8457082e45bc10e903322490e56269842d098a45bc3aa8251224905ae369877517f61504279801d00421dcc3b48395052e1fec82f80171a02263c8558a3902d60a2401884d30bf21d621cac77517f611241c48b210da635d42a08773139a1d9c1ca892f125223bc54c8a8f0ba2271c4e283d90a52102433086ab13420e343dc844b12c90f66279801d0ece331c5598b990afa1a3c0b88521096a115a1cac7690ece1e643cd857f066a466c1ca8526879b324c6534395956628f21b8c421093d0dae3b987690eca04e48958f6486d30f3480580b885eb402c3fd86d317e215ac17b8773139a1da43b28bb7249a2d7c12c80230f76447408587a685ab16945fd424592f625944d08371139507f63c48798839342341144155a0ce277c59e40eb90660ccc09d8b6e816743c44f8406d8dae115a001c06d01d600ec16a800306da407c059400381d60b5403682f50ef607244fd878102aa000c1c183a9075600c44c7877b13f61e0448b8a1b1ad6071c8418ade8007025c01d856f066a1fa449088e7123212343bd89fb07c60f840a2815b052200c439287d50ba2272c30489b50006273a0aac7e900760bd41ab82b1158e0e9c0aa839502b6002c0048fa505c1072617a848e82ab0d5c2b8412b9c7e2712075c1550256150c07583690fd504ae122806d05ea025c4e6836b234a1dec4fd878112322b3c4d8812b054e072419a83570f3a266a0e4c78112322aa40fe812b93861e0448b8a9914363a6c095892111ce246460f8831106a2834457884712ca272c64783d909ca215c04681c887b32aa4283865707de121c209436b9702055612280970ef60b544fd83d902aa27641b58ccd155d0dae03680b282ab1dec4fd8d6f012e0eec0aa87f507cd02ce3fa862b06d602ca1f3c2f50f02364448b89211532239c3dd83830d3e24344c8898d1cf6264a0aac77b13f635bc24687811232245c4908afb1532239c3dd839f139605544da8c0f139d05561338b0502a90f663bd89fb066a0db424691950f010b562a1807b0fd6096421082830a5109163ff82f510c2407c2e684d711b621741f38b8f093a15240b390d50c5e23641ec845708b22d3c2fd80c105aa0b741228083085e1a4434b81931f49236680f85cd09ae059c2a4862f0ba21a9c35e88d891b70bd41f3901f0b9a135c0b385490c5e17445c7849d06ae0f8c1d28031098e2b443a886a711b3273463789c68b9b152412c87eb10c2059c17a84dd1e7e21742e682b1218d218643091c89147272c44fc57f0519218617a85e50bd200c41f3c54902ce13741f38f3e8fd720f4739471d89c2160438e448f8fd6059c24791c69047) (ReplayFast.packedGroup 6 0xa0c03d8529081239b4172911b032a259489186af013b24645848d7b0cc90046141829f080a271400889650d5e06846bd81ee8023004404e805702e1027636b8409080a271404b809d138e35d4354877f12322c24332819502e217d4162857f021e071c05882951962465a087c6a90efe245c50d891f11f60a7c3458b3705d63f0468384b1025236146bc409d8506149c362857f002a108410d80231962043c4e58d1f013a0bfc04489a1190e32044e6832107061ddc38f808f0fad086e3628015082e101415e821b07fe0bfc4d08295040a06541288243035241ec1ac870f0e3e297c4e6903d071a02fc3dc8133025e24f419788851766263a1acc755086e172210dc417050607640eb81c70d8a005419080510062268481e80bf028a04bc02a8a2f131e2bf45dc41ef984a1dfa0b8c21b138e0a7c36b8015082e108414181ef00460a540b8852700de354c0eb864f0f0905c6210829f03de008c14a821b138e270c20286d7002a105c14183590e0e44c44e084071342104c21b81710592220454c8f9f139a1f6c5704171853e0cd45f689cd02e21eac0e3873c8827268415e877b0eaa117c38786930e3e1a4434b8771139a282c5178195131e0cdc470432188620c82203c05109a6180a1acc57f052a0a7c15e89cb06b200ec4e681df1a5a268419a833f094e32b44c781d704864a820f7c0790bea15fc2e1810f1396347c696834903dd086e14f84050dae10844e286a9080e008c03c85f50b86043c4e58d1f241207be17f89a080230a7c20289c5050614a402b81ef00221b5c00a821b1ffa10042d08f8a80230a7c20289c5050614a402b81ef002a148c49380110436118424a8023052a101c35489c7085e30ac6514407852a005414f877f14ea246448b83351106286c1658195195a08144d081c706923f6c4e589cd0e0e2fb20f7c9650d5e06844644011850614a402b829f080a271404b86a70dae1af44b289c71aea07340d084af09fe29bc433888f11ee33c40f78a371f822ed40088129096232fa202c283084a1e84364906087ff081c124820887e71af438f826d1db10fbe04c874487cf1b4c53f43d9813234a21e8c099060a1e421e7c09915850e06366854107010f3663384391aed0f2e1588ea6877b00bc01581f0876f057481e80be876b1c1c5c64301860216fa1d9c9ef13ba255c6d089a8872b006c45a4381884a117423084b71f160ffc83042e78a8a0bf417340b5884a1d041f986cd07fe14b427680b486d71b442e18add0f810da628b844e86b300842f8433d801e149a173c07b05ce36cc2274309805e1dc47ea83b48607107c51742f5813207c401891491b0d0b8e03d82f920fa47c2140c64d1891089603d82f903720b8a05bc427016d064604c853d149502d605a801682e33e7c6098e98803b007410f824914c905ae323809918a1056e3b58441089d04fe658824f026b1b24700410780f2045a07cc6490c963e92063c4ed1b9d02de380867c815f06ac0d340a78202385a034c10713c9013e275802b01ca03e40638191001a013c1588b61028244fc5cc857d02e215fc2d784050ee202644e580af1391013e0c8800d01ca13ac02785af00d22e6427c846f05ee428438387ae809f013c0c8800d018e039401584eb014e02dc2e8814116c21db409f813512762b3c45184f90a4504d601d89cd02d62a3c3db841d026904fe2a080a6826b077435d8ab8816f0394053804f005a13ac2be8c930a8200ec4e684eb0a52015c0ef89a0814f03e40638191001a039401584eb1392029c5b08141227e2e640b8857f139602be590828d045224bc3538afb0f0204ac69a821b12c9029e01d80c7009e27240c880e5005a13ac14e80a70ba2272c4d08b990afa15fc649828d125e2bec3c0852f139a25ec294838d00ae030a053c9cb1392029c4e687b7151e1c3c3b4876d085e3532053c93d12762bec5678781051a14bc2bf9094809f064400680c701ca0e945bb80b7173215fc2d7804f02b60ecc297854113960a344978afb1469013e1d280e5016e2e642d68a4d22d2090401684eb0afa324c1ac8191001a00ac5b087690eda050c1ef804f015e029c29440b7874a2ddc0c8800d01ca13ac09a813f00d213e4237852b0a460bdc8558a4d003a09047d780b707bd04fe01d8191001a0e94072802b16c21da43b68b77018e13ac2bf85af20fe16c42d6856d04560d6452682470482089409f8fd518f2331a112c51b080e3124221843f01061d520e5c6f306a904fe09a83df027e17440e586bd1e85072e27581cb0606331a0e5cd7500760eec2758cc716ba089459081c913ea279c4f68985039625ba112c9f3211628a20fcc0c1017e07e41844191945e039401684eb044a050419984c103220a040b5877085ab150c296428189d628bc0168225028224fc0348473003e039426090cf1112174429585230a5e0a0401d8335018e03945bb8ae913962c843cd892f12522bec54c878113ea23fc3dd42818a863f9a063c0e5005a13ac14080c705aa28bc17a8e5b06661d9483f806908e61304248818516190b5620f8649001a0a0406380e500562d8415882d505ee45a216aced114e60b5217bc00d005613ac83f822300d214ac749846f2142044485583808503039401584eb02d63664140907f22d201a40a090cf0a560bd423780230446044474942f59b32)) (q (ReplayFast.packedGroup 6 0xad636484250a7613741388461036e005a138c6c9084a14ec26e90670a2219aa10dc92111ce245c54c8912835b0f7c3a383e2831f1664346417181321fe4560416f871a1d0c01a805709be149a092c03f136103ae2ef8e3d106100fe01f80c581323a22043cb2121f500fe0628087007e02643f0925724461b4c00b8c8302de0ac40b88c9f024a22240a08f5f06be03ac26c8d2f0446126c0068f8282df031401f86d31906495c04389c3131e1654579892f10d22682092c0990fc2327c0b886d305762dbc2698ed881e325144028960818b0314911803e818b25ec4a78087007e00ec4e084e11386165455d89c6810f03c401f8b21024a031427b803b1382270c629892f118e021a092c03f024a1b04641412581e2031427b90ed02d6270c2ca812481e305bc0c784f7007e1ad406280f1002e43b40b5803b138213844e1859512f6021c4618aa9118e216c471892f0ac6181c7788c430192132c19a898f00d61cdc6204087810e25ea0c7c0f1018a00fc183900681e3031427b90ed007e00ec4e080f1060205bc4d0897b056a253a078c03f0d86031427b90ed02d6270c2ca80f11906049623d828c81e300fc06284f721da05ac01d89c109c2270c2ca80f113422a5c146892f1266231c44288e70a12141c60c8947208e3fba078cadb007d031601f86c123b502a62048fec80b300dc07980d0807f270c4e6859509ee02a45fd89c10baa01644838059018a270c05489cd09ee2fec4e085d509c216540c7892f125224cc54c885b11ce1edc3dd826711da15842b18573095a049431a8a0d106e213c01f80d1003203c417f860a831f03144e185950519016606284f701522fec4e180590da627344e0859501320eec53f900b1a0243b40d6828d0baa099c27b90ed09c224bc49988c711ce063c4e28c1f0c6a341492d8834835b17542708595127a24ec1ac88c7159e14244e287991de247541e640c5938602a436989cd09ee2fec4e085d509c21e542e28595013203141dd827114fe1fec10d837d0a5e263c0d6893d12760d644638acf219614243cc8ef1090e0f36844837980c6303a0d6c52f0baa13842ca87b70f761c3c1c18c31052e0a441ee83d5188a2edc01181ad0dde338c58c892900ae216c6168116835b391c3a840c59386016405489cd09ee2fec4e085d5018a43b454785951276250447389a10c12054c60740c5939a1e542ca809906f20912054c1ad018a016427b80a920163404876898f0ce22c8441041ad818a1b0402c89c3139a13dc2ca80990c8e155413880a921da05ac10d898f0ce2122c5af87b70e1e0f3434d40c580b2270c4e6879509ee1654054824480b302640d6805921c60f3a02cc9c3139a13dc02c8671138217540d680c50db21e542ca905f05321fec805852f18621c3c3db867712750bee567828c80b3263c0d689cd09ee016449d816b1a7106b627b81ad01322adc4e0809921c6270c4e6859505f617544a389770b9e306217dc9c3139a270404c80c50db213dc0548aa705f614bc4d084e10b2a271c7cf893b082a300a062c9c3139a13dc04c82d1156e0f3c1e883d9018a27021eccbfb02de25ea062c09905a216542ea8f9f1276250456788e71de2306419a894705f603121e8c099156e26821e7c9c3134221044a74385818a3164211825886fb02643fd8dde86b324ec44b893d118e163428480f30ac50bfe5858a1885eb3a2c332420b853e082c51b427181320df205ac5410169053e138814e8567003421987772175090e1598f9283df1c04918416b82d607bc3d98b311add086e3fd809915b234020f7c0250ff605ac04c85d1139a12f401d8feb02e233f44e3898f0c7a07bc7f2897b02623be20f7c16b139a00ec04c80250ba22adc4b28feb138e33f44e2828d0d5624bc47791bb07ce25ea0b5c3ef0049039e4378a0c804b07bc01287e11add024e56189b080bb01740328a22804b268404c803b139a00944c7809302d60b4c4bd80e7111e24ec7ed8a15038e1c3c562841c82d7024c36a8025131e26845fd83d102d625ec07388a714fa270a0b5c093079e2fea049c025131e0a9c01d89a1139a0e1c4b28d0105a6271c0e68711178d00964d0803b0ce213ac04989c70d760b4c4bd829f02d60094071416b92f607bc35d89cd134202644b2821b145a05aa10dc38d09ea2712049c03b139a26841c680990ce213ac02785d10e2229ec49d90e9138a1b1c6cc821b05ce0ac45b680930c9228c4588421b934202644bd821b1dba1e44182896483df1b4c4d080990ba207bc4b282431ade0bd40b8878d05fe271c1698b7085ff263c19c89c10f2a467c4478acf1736488c77887ec82e302640b842f58706361a121c6d30132090c4bd878b05a615045fd4243934200ec4e6838d03de25943698099057a3b741218a7b138e1e3425c8306858b20c411a4243807619c487741ef83de0f64598421b93420e344bd8aa5129d07be04c85d11ade07bc0b8898e83df270404c86d313420e143c6830513862b2c4a741718fa61f3c1d7872505e903b62e08cb10b5e428407683da8257109486d876b0f4102c63b58526813b0afc5b240118ef634d44fd852f050600444bd8f6f107a000c03d85290afe268420484250842271405889cb021e2594891809d1232065456791512415043e00a82f916f6125a04ec9c50d5e027409540b1938a) (q (ReplayFast.packedGroup 6 0x85a027c0b5009e038e5cd89cc816b013c4e689b1138a00fc4e582b901321f641dd818b0d9a2e24308404f87120e341dd80b5127a24ec4a18885159e206c092804f12f62e841a4817f0afe299c701816e809f013c0928b21004a02641738ac30701013e1dd838d009e02d601f87b3004a1ee48ac8a8f209606440b5404f807e26c449d8acf0f3215fc01280b5138900961ee8073004a2c841c4402587ba01cc07189c107ba009419d804f09d61aec04c82610c9a13c46258c4884c3009416983dd009e026435d826109d645b4184803122de17dc5ad4309805e0c243b6864d14b10b4e1f783dc81c7010c1698261139a0cec1ee80e307760fc41f940e381c60f9a130caab04c10fce04c874513490fc602189cb05a61e6449988e712522a6435d85d50c423414133870f07e21fec642852f1fd230c426582970ea21c3423c82fe87e3038c02182d307cf009412242d38aa20cec02189cb125a038c2c2897f004a25a40d0829f07ba30fc52a89a481c70ae403ac2d3139500961ee809915860f7432e833b07ba026401284eb009e038c51686471e8e318403a8a2e804b0f9c1ee843b0086272c4e08b2102e224cc47380250d86270c26489a109523e842978cab13990f9e03983dc87c700fc1c4426181321aec38f8feb0fc235443f882611db2401c3ac84c303ee17221eec125071105c6671879b12fe0d244d240b982e202e21e6ca3107090ea666b867c870b14ac2ae84270ce63e9a1bec53115621a842728ddc86bb2bd4460435995f6046a183c3390bfe1eec183902a866314dc48d901485ef28c43378e4885e31d7432d8b5685db01ec88d41db8c9e076a171c19502690b4616885d914190b4648c8917159e2a6441387b683ff1f7c57c877703fd034e3fa835d074e034c77f87d116de374c39a8cec85931f7c54341bf86ae0ac417282e105e606fa154c5990dee08a2076c6f906823452050c5c301d9022e0a3808b014109ae5908f8e84d3113c84a83dc84af13743f383f2844f113c84a833c83f31d4c30e875483eb1374364875882ff0d24176829f02fd07a614c83f083a70a7c74d41bd89ba1b243a841ad8ffe135426d803104b224541d482912309067614c82f307c1061e1798384830b113c20d833c821f150c08782e2827b06e41ac890e823700443c041119f7a0aa4175410b85f21b440e940fd81fa0d4a082c337054224f449d8943110a2bec43a881b17660b243bf8317180e0f0477383bf03d203dc12b811b10f902f64068858815719044054079881a196c3c7881c809327c401d89d2808f1c7c32386b70eee067401d87b3070601cc562869b2352429c25e81c703ae10bc09e813307560ebc023876f00923ad405e807905a2005405540bd80e61adc32389ff0372395c4879249081210dc21c82e5162a1e947a989b10c52123428388c314360ca2023c7770d6e191c34d842f05e21ddc56286b70c8e1a6c8d490a7027a04cc1d5807300f200543bb82d1085e075c35b86470ee2011c055c0bd03f207cc21c8b8280f30ebc1d58777033a0e0c03c8ea30be501e61d583af00760e0c03c87e322ea26c44e5813123360df488c878112322b3c0008ef112f901e63f68079007e272a03cd0ed04d21234135837d175a25ea039c18507be109462c86b70c8e01e4830854121862e0c0ca92a3164e1bbc37f8b2f022202ac3b481bd00e60414196810b139504160848105018d042e11383e280e706f435b8647164e1bfc055877700f2430c3b48185165e04442128c5907be2e0c95186ef07fa472c06385d10bee01cc0858223085e01d417b898f1396061c24981ad05320f940f987310b91061e0c38fdf12f506f635b8647164e1bfc05587770ed22cbc71c818507be109462c807920c2150c2a0852f21864a8c5c186ef070606f40638073085e31240fa8b7308ea05048e541f5a2263d7419841bd8afe16c46b79289079a1e640c3d121125102ae35b8647164e0614597807920c2150437f83df0dde061c2178073018e15fc29780aa830f061435b84251706191c59382190f461ccc0fa411182223d4c06341858d6e191c03c90610a86430c2128b83164e38e459781bd036606140c181871f7643bc198c3310a563d4c72f43319566325419843258ba235bc83f91ca837b1adc3238b27165e1bfc03c90610a8214bc37784251b4a01f4295857f0155035e52f8fd6810b2944111407980f21d9c276842525461adc5c18887037a3f5c3878cb711d2113c3b78647164e1bbc37f8b2f064a3eec62383e70a5a14bc29d8d8b1a02263c06b833106660cd41c189cb125602121f3c76f0dde15fc8338f530212362c6808331133a30dc4cd43e387c635a44c28123133101e63b384ed084a4a8c35b8b83110e06f47eb8647164e144c2128b2f0e6601e433543e380221e0468a8919066a2b3c19588dc87bf192c57143dd889e148c293842100e6008a19ec44f0679081600a8205089a075c018806f076d0f6614c83e116763da40998a5e86070c0c52043c58b1e0f121eac7771fad0e0600b838087a32cbc09543cf91ca24bc49e8b050c0e1e643ce8df3090642221e6c78113e504ae2a1812a878b235c497878686fb25644cc89bb13aa3aac4c2435981f242f2183c93d12862bec40d87810c0a0f02180c4dd0a761cec2f68bcf0c5e0a5c0af8b4700610aee29580570789) (ReplayFast.packedGroup 6 0x147429083690b8215fc15880a10226003c13086d708de049c3b8840100da132c2a2454d80fa151e58387ae8a8b085c48b89211532239c2a289e3134a2ec44ee45458886181a237cb170502134c23743b580fa024c1da828301e915063b085668a7b494c3044525875e002a221c5d5139909e622182788a372afc4e1445188aa2afc21a9182879b0614011438585c206ac0f2401f8dfe30e42288fa7070a0f343d7801f00420b746aa42d580f6108416a45178bae2832289c77f1232247c58488fb0cc21a1c4f2431982620c644c74281882e0a02109c6cb042511ae37586e90e2e11aa288cc3b140a003a27fc76f140a113a18ec8751b5e163c274855910520c7440544f98b16249227ac64f18d113ce6da8e25101513c61fe841f04be130212ec25d0d1113ae3db917d0c0d129e33086690c7608e488f43f78fd20a647b48d2307ed09e620c844c84bb129c36b829904f20974390805089ab037c22b44c9880a0ff44eb437f8c960dfa260c449089512a659f84a8855b0ab415744bb880e1054011445f88be13147b541ef822a1acc6e681ef16a912e60af8a5e896f1354263875083d31ffc0f44275852209d43ab44b5880e105458f87ff1a461d6c8ad862289671ffc20d815f2189125e26a84190c590a2e3218496848309041458138895f31cc018439d873a20c2256c4dd18a912ae38781bc89531b2492684dd1a5d127601b850c892f191402e44918d96124224ac40908d90dde3d782b786ee14aa10cc2e105ca06e40f241dd863e191c3bb86b31b9a0adc38f86750366077410c8a630a4910de15883631f9a0c6c0f7810908e10cce5178031188e2944199432f8d72191c39181d9051e17243aa84370ce909ee365875b16721d4c13d8275065e0cac06f876d172605ca10fc295043d097e3258ca0816b097c05a441f8c92107c33a449183722cfc17b867c891710ec245448f85c20b7c040831a8667112419940f1909a03c217fc26705fd0f3e2ea83ce891b4774121446388c6113210ac7b90e320852245c41d00450c6e4358b42842b2ffc0cdcaf5141906063d587a9083a2ab2092c637042a066c0e781808077225c48081250abe156401d4125912e21d418d86e1042a0492241c54315fd0f765b083d1877a112a0a5c1510296289a01dc6ed0ac20854273803a86f71f9c57542b58fb60622138c27107ba0f42138c2b504e21c0c09a413f8dfe313c09f8254840b0d2c512405b92fe05241bd853100b506a62708e7d1de1035e58980d680df1d3c218801509ba2c5c14a820504a206a43aa806f076e297a23dc163082a18a2078c76101e10f6635f83d888ef085c254438588a20e12159c729056511d62a885fa88e315442e340098aa20022005c551001511be2a8847488bb154423b44578af62702226c5751381112e2bb89c0889345bc4e040dd81ba2702221c471138111062d689c0887f16c44e0443b8b6a270206fc0df1381039607289c0885b16bc4e0442388de270220ec5b31381106e2f489c0883317944e044158b562702209c5a91381101e2d389c0880b16944e043ff999627021fec4eb138100d61c6803487b30bcc1ec43f38fce224a1f8c01f09750fbe29a8a1c82472a4c091416fa4de05ba07ac53b01e905ce3658172870b30e41c242018d520802159c02f05650fa624a8c9680a31b1402843e7804241721f1d1230125034e7a880d286431af419042218fd208820e8c64703a10f762a1882e87ab1adc20c43b38fee12aa1c4c721149d0e0629d870880d71adc035428980420a2209ec2f902790ade38f83d481430adc050431f8c8e0c7a1bdd1ff02910cee845816e861f24e4091430b8af22702184c57d13810c165c5862680b704ac4bc4025804a016a17ec02514150b9e0128b1485a700948ba42b9804a4462130c0251f61085e0128d3483cb00941874197804a26aa0c8c0250a9d062e012830a82e30094400416f804a27ca0b5c02513f505260128984824f00943bc4123804a279a078c5610ace049c81d40e789d2138414f8cb3033636d443d825b02a2054c58740e3804a27cc4cd89e9029225c2065c6d7254d031636b80150a923daa05cc9190cfe0a7c7654099932a367c4b54093804a2722027cb2102e1010e2048fb2807f1f9c316403d87d21ec2012c3dd01321d14012403b81960492012c04f0126401c02189cb017200ec4e08585007e00f4012898f018a25e44cf80010246223c45380e7194a359418281e512c503165cd8093939a010c04989ca809f010c4e5804f139a024e01e80c5004a263c0b5897b00eb038c69c404f9736010c4e5803f007a02e40628025131e25e45fd848d133e21a44e0892f110a013c4e680e70a9a1f8402189cb007e00944c7837b18e2309c4db404f8baa40aa01ec099007a0bf45a2403d807a27041f18092807b01d40628099007a010c561804e81270264049855100ea010c0738b9b01e1013e4e58b9b018a05ac02740f1804a115406289cd1396263c15380b9138217541d98d3d0c2e03c2027c9cd004a387c0274125832e160c2b240e7939600fc0628025131e44543f64075808601d2071c001127502e606289c2809f44e4012c043139600fc4d883ef13420f7402783bb004a02e481480e28173038c02189cb017205ac0278653164202641c68cdf15860d244bd40b9877614f405c40b581ce))))) (q (q (q (ReplayFast.packedGroup 6 0x3e7c4cf403b801a020c0b589cd031218f409a80670dfe020c0cf846d081200ec3c084550ebe1d7437f8919122e2aa443a8a990a0e460c2bf86e5131e1ebc19a831680771d7437f803b0f0224645548883009625ea0cfc19f1351012e3ae86ff03d611b40ca84091ca6141c19a804a80773f342bf843b083a2ac401d80228313273409a8083031226840cfc197138e24dc60e4197934a31fc4ee4189826a019c0f58195032e06243c08919122e2a6450d89a116922ffc44185d912f60e3477b829f0e9637743dc4189832e1bfc2368409063e1e0448b8a1b153224644d08aa912ca0e34849821510ae141c44d857f1f9a280a033c0670125054e31b86f50311019e03389cc80b3225c28480591c61019e0a98083134a00344cf853100ce085a0c4c19f0cc5054e0338083001a2d2449e8afb02d61e020a5ca4505d1019e0cb8d7b001a26c44e280831342019c60e891715322d4c4d08c1d1246206c49088e71096245c50d891911062aa4584897b0022176c2ec87190f6a218c4158a0d10ee21240a586af0a6604943008dc7011a2f12033c00d136227144d08c1d1d2e17642ed871910c621dc41f8a0d0f6a0af400689b1010626840088c1d1232245c49089231612286c473881b02961abc092815102a618045548ef700ce0df20a5c8bb179a0624266814a832f020c4e141898dea08cc331414b8296164c307414986c61eaa09ac00d136104160d084e10c6e1e0c342891905460a945848aa90d46199473f84e10b1a4242041c083012502e622a8919122e2a648ac918309c22bc48d84089a0a62602041c9cd017202247a884550dfe1fcc26e86c9037a1d6c387808304fe09bc8c18031127a250c2638afb10361e0429789a1043a316a05cc0890dfe1fcc359864711aa11b2044c9cd09ba1fcc006901f011235d409a8919122e02e454c84131ea20fec09885d11136137c08240b992f626c44e384e101710416313862d2386112a044d01f13423d4422a8149020a022408641698c6e26da086c3e313890416209813109ba1fcc00687ad0f520cd4583810d0c5a18c42e885491a7a25ec08282b882933d4435e901f09ba00340a48781011205a20a4c6bd09ba1fcc29782d3029200543a78a5f08c210bc3a887050851022648c891710ea2a640448d3c82d31fcc20987ad0f522c1c08684970c5a106c10741498d7a137429782d3002a1d3c0ae8461085e2e1c318413f81ca106c225413594661dfa044c08912f504ae2348a0e824b0f0c7d583c081cf106c01840a189c2103c709404b8afe1eba01dc1bb038900961ff84c0803f24644e28bdd138d00360498025027e2684012801f001a1bfc01d842521b604ac09a876b06ee15fc1b5915d1a0206944c98815129100ee01d80250dfe007c025842521b61b24095876b00221e0448c89211106239c15d857f0141016e0088384809700ec01286ff085a0ff43d783352142109c295852300ae14bc1718be88077009437f800d003e26244bf805b007625d40258a8b17dd012e01d80250dfe10b41fe87af084a0adc09a403b803e009400686ff00b625fc4c4803b01ce175484e804a81cf007c012800d0dfe00ec4c1897f131210b41fe87af066a436c095876d02d20c641c188aa807701cc012c093138a062407389a9001a007c012897b029204c4354877f12322c244419085123e23ec4c58635113628ec277890110ea248c4d2812517f21f6c5cb8335032e174c38984670de600ea0cbc4e9047e0e4a073c00d004a25ec0a48131003e00443c0891911063a74491881b122e286c0c48a3b1aea226c3ed84e7172e271c89c89c3066a1aa40f180e68313009400f814903071ddc3ed818918ee22745ba4149a13200964e68025003e05240498d8b00221e046f689168293024c00f802500221e0448b8a990292146c1b489a10f6a242c4c74149803e00443c089171532246443a8025085a003469e85d112f626844c7844b070e4762012c9cd001a007c0c18d8b050605240cb84df004a23120c1c9cd0126060c00f82ed80221e0448b8a990a360da43da85e28307007c0c182ec863310b4006831921420d9c21084830a562acc7f383dc863310b42a380df06590bb600f8011042f1e042f38916830710b400685d10896037c2a38365214210841924169881625da05fc6bf03ae1722044c9a1131e35ec19b838723ce156c18c401f8b72007c29f87f309ba18c40b18b070f5101b6044815d017d007e2dc853b0fe613745d78631021a38b2006c01f1cda170416a801f06c60cd4049800d134229e410b89c30f02248c40d8d2b129d003600f8e6d0b820dd41b984210a7603d426b818507fa2ebc00687a5093e117425f802d02d20e0200fcb59012601b4411901f05da3f2400f8f01030610b41d68011139a0ed6545851a875b0e0c7b38454830701b44118fc900f6407c00f82ed1e02150c04991f10162089c008876707fa060c4e68493075a47bc28d869d127a42345b1406d80da407c10b842d0afe024c3c0892111ce02821c2ca8b06d31edc2ea89c280db01b400f8547075a47bc1b485270a56105c21c8c3b05ca0b840f281ab03e617240938be486d31dbc22783852159044e22b8dc5089502864e1844308ed01b61da821701261e041da8217122e248454c88e70a9a15fc216806d13861154221851b0a7901b61da854d085a) (ReplayFast.packedGroup 6 0x14604980c900a204d63f3871f0d7a152426e826d0eb21d442f6824d0609014602889b082571abc0d08e3f12322c2456788831162393c7cc8dcb11ea209473f82f480a303244bd812b000e14bc2fe89cb138a27346bd86f117ea259400a832100a22684509892f1252224454c829f14c2074c1c684f91da504c63c08c0f123104ae4e2806712f62c84064812b0e9e10c40288d1506922682095cb210f02345448c834916122b3c146857f17461f2c4b040d3853e2b3c4418ef711361f0c79084e31445007e00f882481930324049408d86b60232064c97b13620b4c0338b211a2a1e041a7835112322b3c146859d104a27144a7801f8f0224644418aa900c63c846de850b0a0a007a033c007139500f607284b31cb612ea00fc11d07de0a8c1528e7e800f019c00388cf00ce407c0698093019200f44e2896512f60a7c00f411d8a6a018c32f401f803e26c2033c06701a72b540034067812600f44b280d3000e019c08e836d189e1ecc25e8011131e2b5c4e2411d939a001c069810500ce04740644105800643b2033c0070fea019a069c093000e2b540b5897b01a6001c37f803d020a0b246278aad06de126436486750fba19f2082c1051386034c00387f50dfe052409880c9007a06040f5846d032a10244b989bf133a1604270920f0a0e190c32288c31196216c55a8bd71bae23d45ce84430b1104164e180070fea034c37f8149019200f4788812b1319034e0038ad501a60322074c5d90e2e317a034cd7500d1034e01e80070022003408280d3026204d43bb8af903fe0ad438f8383075607c4261816d0d4e1e0c48c89171136286c0744135a11a35d45034105939a0414008813506221e0448c8883007a001c1dd8795025625e44db896302d20a7c19181cb17e904ae2ea8781122e2a643db871704ce246444b858109c21c7471885610436058401b812a820b00f44ed896912fe26d414f801f89c206843578637003e04120c0c18112e608344df89f10462138447841819e22263a0a4cced000d04d6877803d800e00f437f86cb0fea0a645928aad0f5500f600383b30126001c008803d01922b5400687811af624244bd411d93862a244c7403d800e1fd41b682f3167606741e98b07000e0a643fa86d7164a0974556803c8193001c3fa80c8822b1d640268bba819306043838b0709162df2046d15b07c9014e29d84608077376426a401f903a23ac4408502801b13844d84007800e014c00f87db189e095437f8115011a00ec006816a811b3d4464c84ac8077024c00f800700a625ec51d800d011a313c12a86ff066a15fc01d899f13520a7c270863d11e2483c3b1896108122ad436583a88077007c00382550afe014c4bd8a3b001a03243c08919122e248450d88e7136237a401d40c98192047409a801f000e09542bf8c4f066a1bfc029897b1476052448c87830d4e138431e920f0ec6102455a91bd0cf90526064811d026a001c6458a3a826b001c51d84e1003e313c12a81150afe1bfc3ed808d00a625ec4ee829f03c232bc64c824f0f7a24643c186a719a1047600f8007189e095408a86ff0fb60234029897b001a26d44dc81e1131e326488a811d111e2ef4229411d853e1ecc25e8d7e8193014c660408d803e001c32380c9189d020e2eb811d0c1100ee14f88390b022aa473484e11b5e0584403880b108a21440468bd51c8a020c01d40c984aa1bfc0f7401f803e024a055c2c316ad028627780ab1135017602e82cb0caa0bc200fc01f001a05ac029800712f61ecc00684bd1af60a7c6c9401f8126028400f8f5100a604c46ba852f000e1ecc00684bd05a6137444d888f0192032c89c40c9800e17ac86b401f814235d402980070f66003425e8f510262226c00f40a1800e0fcc12b40838ba6145a02cc2b103ca123a029c09300a6003480f816a80a703240418053000e28ec09a84e10142016460e8919122e2aa450d850708121bfc109913881b3280c6bf40c980b2001c1b18c4e80a7001c02c870b026a020c0c180071476014c02b871c8107001c02c870b1385014e323870b06c60ac41eb8fdd1de6090c18d881300a6020c7b340a1801a0164003870b0dbe28ea041c2b3224d016680f8007147600343ed806700b226544ed89b709c20a9c60e89191136060c6ba4059800e1f6c033901f000e28ec31b87db113215fc15e813509c201644c582a7140e060c35489a880b3001c51d80590f02246451d84e101b1016627086371326016460e406791320d8c1588149160e455c084831a80b31c7448c89211552058477b889b11ce02842838059081a22fc406823b1086322202cc7611da9001e0038092807713845548058800f020c006816b0076019c37f8083001a001c06489bf13c626742708581183a0a9c48c8d7f155227c424a85068193115432980c9033e114449d8941112e239c27081970baa16042408188833f11b420489c30313138455f8581181903264da8a891319001e03387811232225c4418aa900761bfc3298083001a067c4df89e309c206242c0816113e2141c558863d1afe015c77b829d053e26241b18fcd1de60c6c08480c908e2159c23c8469000d067e01d8781122e2a6448c88831552020c006804b0312065c2ea8a8e8313138403386ff010600340f586b30c8e11b40ca84370812141c2bf85810f5e42a44bf404b936a)) (q (ReplayFast.packedGroup 6 0x259207bc0b5044202d4009801912f63ccc00389710fce271c5848b4b0dde0c02014c6a90efe245c54c891f11f6098c48c8ec30c6a2c2456780eb1246206c014812107223e74404812480531aa431a871b04c60294014834d10fe03ec8c940eb8dfa1e6c11c866281c71aa43bf89171532247c47d891901c60d0c60240e3959e383c35486350e3628441cb8f0c816b02d42fe801309ee034c354877f12321aa415f897a81a700644e340b5800e00644f786350d5227dc4c385fd0efe247c48b88fb1532098c00389ef13ee1dfc48b8a99123e23ec38d89191c32317c3dc812d106a204414f8cdb1b6d02763bf8917153203ac412807f869a3012037c825173a21b40ea40398a761af426e807f023a419c129824d0eb2297c0af880e8033271403380390031013e59080e28033013c00c4039800e004c00c806700de1a9c01c871f0c361f9c590809d125e2bec3c0852f0442137409a806507e21d6414a870c813b1e6c110919a80df17f401b897a8073019c00c8039009f034c51d8b21009e338c5558fa8807300640e18256806f13dc04e4019939a00e401b801912f6019c03780110f02053448c406f816a004c1fe8405027e297c35f806f0a761374055841900620764147804d170a062c104843d20a902d6009919b00de14ec26e8455015617445908cde815710141fe86292382112a01cc007006e25ec33f80ab13d2269c01c8a13125e24d4442881b071a05fa055c037002600644bd84f7015602d403340ab8bfa25ec00984f700ce2c846af877f045224645848acf1426393c3cd89611b96029a01bc9c5006e00644bd8067015600443c08919159e393c07b91d500221e0448c8acf16421e6c1a88a25122e286c54c8d0503a60b4207bc9c30157004c20280aa806f00dc4e24051925e2bec0914037806e25ec00984f700a202d65908d5f00221e0448c8acf0f361e640808e4f161225940d08dcb072a32f2028c007006e00443c08919110634044bd8cdd00a218dc0b7405187761bcc14f8354806f004c00c840500fd00664e289cd02561e0400885fd00a204ac3c0852f00ce00dc0f1897b002613dc4d0834902a2284c49788ef110a03fc50989291532177c1a4892f110a24d440d8931120618dc079885510ee03dc12d801908ca055c52d86eb013e1c6438b88791e420a1405a8df482a32c84033405182561e0403380370022004c590805112522a643ff82990e9a2fac055870f14be3d4c3dc815f18f904ae033897b123204ac0a6cacf1642284c4d0412b80ce00dc09582990d7e245c54c83690022146c3da89c3029324844738917153224645678ce30b0a1bbc275412b92322b3c0098b2100a31e642bf80aa806f00dc4e24039800e2c844f44037939a25ec00980370072357c02840ff8456068c1a290671ca6015c77a866681ef21dc466882504b6053429c40f38bbe0522071cce301a70d64497405189ee1dfc11489190b0a0afa01cc00700a200de5908007025625ec00984f7067625c466e89ad0efe038c48c891712420c445848883112e2a6447385df006e1bd40b6803902a203fc2ea82ff0c1500de00c8487091211fc3328f6d0eba18ec31c8ec10ace214401b880a80731dfc48b8a990bbe248c40d8919112e220c58480d302da0d1c79d8c01058e199401c80f301ee1d8415185410782158c1f6838f0bba283a0b6c5df104a05264318a0118d5034e07f80d2825725ec00981491642001c3bf891911060eec66e829f025634040e54149800e2c8419d412b8dde04763ff86bd00fe1374703906680a71af426e805281ff03fc08082ce81a738542d1406f8a7613741fe86bf002a01bc230842122fe008a064c38319ed02ae13284b90e9902860b2808c8113155c37540878202198c7a082391c2d01fe35e853b1746292400b8a5f06422f7c664406589ba38ea031c4e1014101761bc891880a34a1c0b74013812626c4003801300a227a487089db183a0bec48c4051802605ac00980510f0224645548acf1106018c033801f1c9e017444d828d09fa034a02ec75d0c7618e432c805c80c7004c14f805080bf323c4b44051800e261c4bf8b21191d004e0098092803f0d442cf80651a59004e009897900a226dc4dc80070d5226f42fe809c802701440098d75147613844bd80670b16021a009c9c50112004c028806700fe27342a484dd0efe246448f891715f62b3c47d8a991c9e04ac4e386351d861c6c75b89a112ca1ffc0b3874d08b2032a009c08900a2004c00f86a912ae018c14f8c091c5624641a783511aea034a00fc013003e27c44ae86350a6a018c14f8bdd0cbe246427284e311a62c2444188b11016068c5f0805f1051007e3bf8919123e245c56788fb1532286c7278f9914c2007c29a8957014b18d438d8a108027001c4ad89ef0a6a018c354863517ba0a7c48c8921023a36ec5848aa9110622c477b884b09c619446de81a10346202c40f8013014a20a45108f410a1d007e3be8919159e393c5548a6d116202ac3ae875f0c6a196432b801f12ad02ae3be8919159e393c5848a6d17c220946de8a07054a39fc0558a908113262402880890efe24640038acf1612261c0448efb13022c8414680c90a021982064c0071302260c4c380890efa245c54c891f11f6453c48c8ec3159e3bec5908e0d051a08043cd87b90f6e2a542cf82391c95) (q (ReplayFast.packedGroup 6 0x9c436484dd009a15fc00e85fd011a063c4c7804f0249023613886c90ffe02348e485d108ea12dc377879912522a640c64041800224ec1cc80411069013e04b8535009d01064568847067e0a846bc8539008206a432084f2809b25ec06b8019002609c400e89cd015a152404b80130d9213742fe8125009a0292092d19b039d035e00c801304e22e8c056c97b011b0b4c4c7816f00cd013e00088a70542267c4a68387009d0136150827109ba03fc0928135023a0cdc270804d0782051431485d11501013645488a515f620dc54c877f0d02315a016c01304e202944cb898d1316138401a401d8126004c04680190302035c00e80e5083600b400984dd00e60b4c3c08919159e01342bf8407082a12ec033879d165e0cd41ed83ff061202b400b806b08e502b635981b7192619f2026c0e508361acc323813f06161d9c2018bb70159007606b801c807707645bf401d94be1acc32384dd009a00ec00e84ba809b1d9c1c481ea8077137452f86b30c8e00ec00b806b176e007401180df09aa077c225403b94be07b4018832f009a2cbc380803a83db420c20c827903ae009206bc0d702ba039420d802d0d6613742a483d508f618a45978407097611cc184927907fd07ae3b38c4707fd0786125824081af297c359864709ba15241ea80d70ece2edc00e84bb004611ec26a81df883211ca06bc6470712035a0d1c54909ba1acc3a780150862118401881d9065e0a3c33982fc8123068c0ef815f08360e94072803d0286024451741df8ffe1acc52f81e102ca077a0f0c7ff0d66297c0e981df965e1d443a984db163d074e3ff841506b6125c25740d78d66191c06b8332830306044e641cf931e0004453893b13420e1c8eb83c118ae1c6457a827f059a1c3c7b890ae811b023404940c5959e24043cc86e70afe118a046c9cd12f604a400c8013011a271c03389a123ee1e040e5852f05a6137436480c50e9e005420c84c516d211ec10f802283971dfc0cfc6ad12c9031626e80c4811b271c0098019033e02340d1812905a61e040e2c91f11f63fdc4b241a38ffe47240b38ba30832106c25d8289006102360f486cb011a42ac20a8b2f0969067e4e681810125063e3c0818f12310606094801900261374364818100ce25ec8cd8013131e0004453891912761e0429782d313420e1c4858c57077e1744387827f08f6346a0c0c067002606040c7c1a312f506063ff84dd123224ec3c082d323922e8c2e8841509761edc597870f1c5d05c64cb832712bd05be0008aae82530064076c2710025023614c81e90ffe42ac13d8b2f02ca125c04640198032024a063c1d314c217ba047c235104a163c3cc405d8f02017455840199386019c00c816b0f022464567808f137e05bc4c484bd15621e743cc86f7058208f4145889a811f25ec0b580ec8033004c039801880c73fdc4a240279372023c4b140198126006406389f1137e034c4f1816f131208c45e88c1d1bd22eb448c891715522b3c4808cb9143606043ce8cc30c7a08d41dc8d7f114222dc6de806309c6073c1758fc102520e84013871504222f0a0a0c11d00022632063c9c3003205ac3c08067018e25ea00cc093139a019c00c80110f02247c47d8171028225ea0b8c9dd1fee25a20a0c01101db1e04063c917153224645678d0d0f8e063c0cf408f8d5a3b2200cc97b00221e0448c8883159e006400986cb018e034c4f189af00020d245d08a13133a15fc2c286ef09e20ff412f841f0606112422b84bf03e2023c0a0817100a9031e008878115f600644d091f500cd006600c897a810703b41548a2480330064033405b99c6161404182c48033273400981a500221e0448b8a991232220c09386cb084a0f7c14c8019018e1db43248c2f089206dc33683250f761edc1c1870f065a1d5426c90aa803300443c08019086a016a063c4ed084a1b2c59386790ee22cbc0ca829d087e0b2c02b80c6834b00443c08919034700044c740138026024a0cfc19f104906864318d211061067e68288270f6e1ee42ec839c833b1a0c6d14007800e077a0c5c0070489062600387488307001c40c4181800e2a820bfc007094905c6003841082df001c3524151800e38620a6c0072349052600390fe826b001c8b5412d800e39c2095c00702e1049600389ac8247001c4ad411d800e26f207fc00713dd03de00389e081a7001c4fb40c3800e1c3205ac00712e10296003899a813f001c4f48ce313b5013e061809f1fe900de3bf8c5f045224642a991708027004c4e240198baa0522009c007003202d401b8a3b002627bc02789dc8027001c00984f7006e28ec4bd86a90efe24644e58acf1642338c15f4037816a004c03380d301ee00dc4f1829f0c6a1aa43bf891911362c2456780eb1a1a029441488b309ee3b146a040a58df6166411440378d521dfc48c863516122b3c07589171532247c47d8013006e34344fc80a4806f1aa401b40f7816a25fc06986a900321dfc48c8acf00ce03dc07dc59b051903de4bf89890d5218d43bf891916122b3c07589171532247c47d80a50bb6427462f40b58032271c05a80670d5225ec5b28acf1782268205ac0b5002600644bd80f704422c844e380fb12322f7429788f7111e219c28a83bb0d5225940d08b4b20d623cc7a58ab5053e082c0e68713058e3f6417781ed02520a1a07dcb091696) (ReplayFast.packedGroup 6 0x28ec0068f4e814b3e3c0bf409d813a04dc48b8a1b00a244e404ec0751642014404c87e709ba128c2f68cf31e9102660008b2100ea28ec04c908d013a1aa44cb89a913ba0ce468a85310a6e26e40878956813b00044ca89db134e0ce468a8531061e043c4db409996421dfc11489190b0a2b3c4d2826b1325023648c8acf000d01464e3804f077601d46ba8b211476014484681370392246448b858f0b222c245678a1b0f3602341a0882910be027404c8a6b209a0ca204ec90106260c54044889a80a3000403a8b211476027435482210006014404f409d8002013c14c82f300ea1fa41dd8d75164228ec3bf82291232245c2c7859116122b3c50d879b066a0f841c1808d068220a442f8329209a29ac4e2408d809e2654075835280eb019c00080a5011a01d404e89f1133a26bc19c8455054e287c4b9863d035226fc112895d100a09c44f1409d814a023403a809d132e26a40568339054e09c44dc858b1de206a48d08929112a1b9469b409d811a115405280c90196027419c8a9f125222947788f8f10d245647c48591054e24ec18e8d82813b01d404680a508aa0324065809d03c618f405c80b28197262c4cf82a709c2360a064c001011a115403a80c9131e3c3c3bf87810d4e2a7c29789291f1e21a4377857f083e0dfc19e40c9811a268204ec0a5131a05c44af858b09c2246448b8afb0d5a464c1148aa915320d2c1a68e3d0bbe3e4404e882b078a121c429849d01a10296000808d00ea029406489f1133a26bc4df8455054e287c4b980cb1812042c4ae40cb8c7a0a9c19c8919122e3e7456788751afe286c7c7831709c635ac11a817d055d03264e38001011a11540528075153e245c3c082d3027a072a059c001131a257c604810b1291029603a84c90002023403a80a513e226744d789e308aa0a9c1988a1f12ba08944b940a5811a0294056c9971352461c18389dc814b02340088781122e2a6481c408d8002023406980a501fe01d440180ac811b02cc4e640838efe247c47d80831fe6023458d40b3800201d44c780b30196035c3ff880300060b4c3c08919122e2b3c54c8a1b006a03243878f7f0dde06f206bc27100e9032e0088781122e2a641cb851a8167000403a8803131e032c06b87ff04e2137400182d30f02245c54c8a150956205c59786ad082a18fc2e880b281af00443c089171532286c50a819d138d032e3bf8917153244044c740c99372025422940a78006000202ec04f00b901d603389c5139a271c03a80e3131d01d64e380750bfa1aa43bf89191d86029c4c740c7800214ec113407580ea271c0088fb70f0103160278ef101fa3bb2053cb210d521dfc48c8b090c6a2b3c075891704521e6c8408343014e103441284fb055902b65ca80b4814700040da81ab20ce0f32046c4b116f101d64cb899d1326265431a86a90efe246448f891716122b3c47d8a9901d61c6c68280fb142101b602789eb13b60c3c02ec585079d016e8e68000809f0af4000404d8f722a6c60440478b1626c200cc5d10189004e09080a2800f338c7bf89b48003024c00380010026013400c80418e3e1f9c12b84dd008e09b4575401980ce00044bd8a3b009e003402082d300321e0488689088083000451d897b000e013c02d804d002601042a5876500b9016e4d08349001a0a7c02d8919159e35fc77889b880bb2edc2a484dd0fce032c0b985eb02c618ba020c04d0a92137402780010fce001c4bd8a3b0082032c2f5872e8083466c020891902e20a8402dc9c70c7a0c9c0d4896280832b3c7788040809f03b4026c007000225ec51d801100ce268448e8bac803f16144da401d965e16f2003c093000e00040e18007000225ec51d801d009a013c4e382d3001a007c4b2404f82ce1fa426e8549174647245418f530bd617b48218a08809b001c1108000803b03b4003c067000e007200fc29f11e100760008a3b12f6003400889b10033162c02e400780ce004c039897b034a271c0098001147625ec008863d0f02246448f89171242001c56788fb1436239c5e5829f13862594356906b039a2ed434584b100b5001e1ef83a70d9228ec48c8acf13861614671879d0dde0cd41fb841f19fd00064e68093003e04a4000801d0032019c0268097002626c42c581310a5e26841c6800712f6062c640805703460054036401f939a04a400e804d003a04a400c809300ce025c00f87810262246448b8979159e2a6450d87c71796031c047401f82ce00342978f3f239215fc2e889b112f60a7c027801f111e24ec3db80c7046a2d3437184f8809f2b3c44b86dd11350136006809300ce25ec4a789b10b16302a020c14112f100d650a898e8003024c000801d0032004c4bd89cd00ce271c4d08271001a00d2016c6ad128900064e680670032004c000801d138e09c44d8858b005a07140e5402d8ffe07a45f582990e9a42ac3778b2f0e1e03245a8400181262734033802d00ea007400c800112ee004c13889790b1638348d04001805a01d40268119003a00640b7919b0bfa004c138804f0082000449d82a1233626e44d491870b1606a462b86e511190106000893b02de0a841cc8e3d1056234429c858b1de234b44978041126500b603a801d003200b44ba4075939a25ec0268019131e019c0b7852f02be1ffc26e862f0ba201d2026c09300ce25ec4e680190026)))) (q (q (ReplayFast.packedGroup 6 0xc635f80c30061029639084d10ea9027610180008133267c29a894a80d7106407340658d92335201cc7ff0071000e001806680a7000437781dc80a3013c3bf89191552464c07e850e808300441da401f8b16007a019c48d0001000e02886bd0132137400180330e3e1f9c020826d00ca1d642f6837b049a0ec40998b8b218900ce01986ef017600cc377805300061154035800d00a219fc4d0898f1f1e0a9c34a9031125e24a440e80cf11222bec32186451ad633c43bf81e710c901ae04c84dd0006032401985490dde0274597847b0ba201aa04ec9a1131e03647c7406b9342263c81689cc8067000402886bd01921e4c029800300660b4c0f28781123201ac04e846d0812003402380fa813b2b3c590809d014a1f12035c00100060144029803305a61e0448b8a990192079400b809909ba1af405689cd0c8e2edc060806b19ea34f401184bb07fe03742e8844a8067014404c80030192014c26e86bd0a9200cc06080e3017903060008647249902f622a8b211342032c4c7857f0d2a273413f8bfd16a100ce00080990a92014404b80030192014c22a84dd0bfa1af40688647176e11b46e683d5004606cc077803301da0034060857f1342263c06a8339054e40c45f99021019a190c32280bd02ad03ee3c0891915522b3c283879d2282263206ac9a1131e0ce41538869125e24a441b88951be1030600081631f4a18a407d829b0eaa297c81e80d501820b5c08b40fb805e00ac23a40ed89760ffc06e811281a30344071c0470f8a03664978afb0219034659084bb019701444d080d10c52057406540d18836032e52f875504fe1a544c740c98132014435e80c90dde02ec061c00109ba152409e82f9002a49f4230849b01850326000809900a20c7c59080310177000c02982d3019100c600084dd0d7a152417c80150e9e40dc190842f00623e941db40538002000c04c84dd00a21af4039853b162e30ec05d80cb025a034400b81e500a610840e080c281a30004068825104a63f22068c00120ce0b5401140cb8002014404c8003017601cc59084dd0d7a14ec58b8c3b08aa02cc00b81e500a61efc0e8842101961d5434982830ee1032e00084dd0d7a14ec58b8c3b0196000435e906701a20552059c00109ba1af429d8b171876035c3aa870f14be057407180d90afe02ca06cc0010a76031c31481af0ba203647e440e38002057429d906705aa18a401185d10276041c06cc33519be273206bc00100f6137435e853b162e30ec8f090671bb6034614d80c70ece2e42065c24b0492098205dc00100a2026426e86bd0a762c5c61d807300062c8405d80cb0e1e02fc83381b5052a1d54123907518f62a7400740bf8002137435e853b162e30ec063864f03ae02fc27a876702f6148c0aa843d0f09032e8c189cc8177000c05d893a8063297c6be80308157000426e86bd0a762c5c61d839b07fa101405585271606031c20d8c7b014603d40eb8a5f03260a5412381f881931e0448c80bb959e02ec4c740b396a2273204ac53b09ba3d245d7863102b211d2001c09900a2070c001403580021af4323924d176e008c20a80c880070004028809900061ffc01c82d309ba1af43c08919122e2aa45678a990166191c0c3924d176e005c011806b006a1bbc3cc857f0c7e1744064858b137e02543dd40c980021af4323924d176e008c0b287ff0966125c52f8031052207d201ac0010d7a191c9268bb70046096439381650ffe00e40de8b2d08da3734387840903660b6c06a81170afe12ec00680350a0e26fa059c00100a2026400187ff00720b4c3c08919159e245c54c8b21051a34542bf8101066a02cc00b898f068202e408c84b30b16163c41289bf10c600d205cc6bd14be2cb4664812d05220a5c01180310936133a059c0010e9a12e48e84039800200e40d88bea813b00044af89950d5e473204cc00100a2026451d809d0022023437781dd164102360468780813b02640288073164228ec008878112322b3c67189c28133000402886bd013a115404c80110f02246448b8923159e2a6440d81fd131e02cc323924d176e008c4e689a101de2bd419c823517ee0682059c0110f022464567888a815b1e0448c8acf131e2c8405d409d8002026400181050f02246448b8acf1532286c4c7894f054e27344e1912f142a3afc431823681330144039898f00221e0448b8a1b1532246456789cd138627145018e0f1d4a475470883971d3628940cd40838002109403d85431bfe14b4227815b1ea6090a03ac00105f21f9c26e86d70a921d3c00a84a308c20fd493e85ed179e2daa028c06700ea020c04c809d00a209c451d82d30f02246456789a1131e413c4d8409d810601d451d801113421e0448c8acf1386161490540998002014404e813d0131027603a8083013a014451d8271131e26c42c58eb0813b01d451d898f134224746324099833e271a041c08301321ab44e340998002014440189648107271c03a8083014e014451d8271001a0b4c3c180d91231020e0008051100600444c789c30f06245c50d8919159e384456f8965039a020a028c0751642014404c87e7013a1a9c84684dd193a17b405686a9132e26a47c78339126a345440d852f0c5e05148d383c0815b13743f38b21132a269c7c78339126a345440d852f0c5e051418683c0813b2d9404e80751aea) (ReplayFast.packedGroup 6 0x23ec54c879b0202029c7a080eb0cc604c40ba8d631399029e4f2920313d5013e114879b020213dc075804f0cc620a41498130812f000c06e80d700aa02bc0a28107012e05bc0538a3b02820e9c00581550056204a053c00301ae0154057809702de05140ca817b01ba041c0998135164203e407a80a681f335d400180dd0882108c22681670ba214bc3be80ad122e279491489ea814f00443be891916122b3c671809f14d6277201bcd7513d6428c01b404384521dfc2bf89190086148a04bc13302b9020e66780f880ef05e40984059888210fc08c80cf0045012e06e83fd0ee1005603380030096005405380590fce152c3b2854909ba05cc5db8b2f021e01dc0b181490c6204240854059802a28ec04b80110f02246402c8c0f13610166041804a80030164000404f809e129a0bdc4ff000105ce254800082e31244000416f8a2200020b5c219000105a617b800082cf0614000415f844e00020aec1bf0001056e1ec800082b306b400040af815e000204dc09b0001055e63d800082ab0f2c0004149848600020a2c1a7000101c60388000828728c40004141958e0002007c00f000104fe5728000827b06c4000413b863e000209cc2e7000104d61e380008267172c0004131809e447a096c04f06a504a69098000824b185400041219656000208fd157000104668a88000822f09840004111809e4222087cf5f000104367b080008217396400041079ab60002082ccd3000103f661e800081f72cd400040f99076000203ec07d000101de03b800081e3285c00040ed85be0002073c2d90001038e172800081c30b8400040dd8562000206dc35f000103661b0800081af0d5c00040d585ba0002068c2db0001033e0dd8000819b06cc00040c9836a0002058c1b9000101d60d5800080ab0bcc000404b80ce00543d980030096015425e861b147601d403dd08d164235d409b81c91232247c2c5858f0b222c2444d88fb12c626dc4dc8ce51f0a34fc1558b1d07d63c8a03ac01500ea012a02ac0010a961d9c3f382b100f6463c6ed90751656478489387c915cd012e033801514762c84008808d0002004400a8b21000628ec158804b1a2a1e0419a89191f922b3c0ca8ce3013e0f244b4404b8002029c087400798c6001a00ac01500cd00c61c6899e802b000400a80a700060c4409e80830096152426e8031019201544b989af137e27c40e684e10b161ab419391930452246448f834d112e23ec6bf8b1b046a1b6c07840558002000c00a804b0a9213740648031010604f4058805481930004364864701820f545db8f5f004601dc12180db0002191c5db8f5f0d92030430a40b1814e254c05980c90162246448b8acf15323dfc77885df047a0d72064c38d12a502ce4b186ad137101560188015014e020c3bf8919122e2b3c54c89b11efe3bc44d0823d071a177c1ae4031939a00040018015009600c426e8549027a1b2402a80b18396271a018c6470061015600089231036245c54c8003014e005415889a1071a2d243dc85d10e1e11ec597875504fe07841df83350889012e4e68003014e005402a8083012e00443c08919122e2a64607804a80bf25a435689dc80ab000409586c9027a0ac4018876b0c92192c07c844907ce015430a903d1ebe295c1f483d0806300043648bb7249a3d7c01180df00ee090c30a401580ce005402f8031008e2c846b082288063000400a80310a9201ec064800100f60054053803109ba152400182b10d7a035c58b80b120ce16dc83a91510eaa1d6c0d78b2114be189430980b301c240f41c181428163000403d854905620b548c780b11ebe45443b38f0104ed032609b8919159e227c2fa40c393d62b3c5848b211a8213ec31b815302c23bdc73f40bd94362a6402440798f022464567828d211a1e0448c8b09122e2b3c6088b211aea46d427d8f4117ce1984075859f00f220a202fc031002a27346b0929d0afe029c4d0838d09ba15243bf8919122e248c5848acf12022a6450d881b16921744314814507821e5c02489c480830e340204031939a00c405382ec806300540018031164205ac68a87811232245c5848acf12022a6450d879921c20124357805f12c5012602786370f32040400183111a763d04075801b105a0d4c45c8873071a2d2408f847d02221c640ea4031800201ec1fe854323e214a421f8441082e008c8a881af08920f9a00ac015000200c407b80d30092029c087811d030614c4576403b81e6023a018c03b002b030c4e6800100060ac41cd86d709ba152400a84610e9e0fd45c380010dae0be400a927d23f2008c26e854908c2126c3a783f50062029c4d08d4708be1dfc314838d0eaa248c0a2827f246501260248066810f26dc0b4808680930004001803b05f2005436b80310a9213743a7927d08c210ac1fa84bb1a8e00940d58207038e02f44f58ca9009102f65908031146602f2061c031146502f60188d750dae00542a484dd08c210243a7842b138e1c44289403b939a000436b82f9002a49f4053810f00060ac4064816b01862c8405e803b206e088c7548138817b02f4065cba705190326000804f014e043c0f180c302d61df448c891716122b3c50d8b21051a2f4c870859f0b3a269478b838d0222447c7c240c38002029c08789b0817b4384354814881772aa456780c4815b000474f8fa317cd)) (q (ReplayFast.packedGroup 6 0x32d440987d5005e0a4463983bd0c3e0284597873a801300643f48003074e05540a08a3b000a00540318103025e333c59780090016056413a8223001e0482031c0d701ba0f946398297188a204c071807d1aa9006600c8066806b0244001401980de00d400c80150efe00140318139122e2a6448c8acf155201dc03f8079137e162c1148da70dde125203bc077133d01e60798051811e08d478a403580de018c00283bb0032005409c80af136100664e6803500c600140398005002a1dfc490884b0272248c40d8917153201442fe89a1003200544a78083071a3b4a028c9a113861dfc48b8a9900320054002813912322b3c0018bff01d20aa4506883100a2000419a8e9f15a6166c11a40518d66191c058813b14ca1bbc07782050f3500d60318005006a018c03783bb13860aa400a877f000a04e448c8acf00060c444d8814d17a61bbc37c846d08120142037c06300e60012031c06300de273400a91550efe01e44e3877f122e2a6400c8919159e3e6c48f88fb0c7a29ec38d83911062283411a82291a2a16741024083802a000c06e81470716022c1e0833500ae05aa03dc0151762255a03cc9171532247c47d8919135243ac31e8bdb0e360e7c0a5407789ee005404c80ae80df018c3bf8917153200c43bf891f11f60014001806d138e43947a540218042033c0864031937e00c48ac406d81621b2c0b880b7165e01ae03e811880c71dfc0028003020a273448f88fb1f8e3d2a02ec4870221016e57d805d139901661fe8127009605a40a1804f80b214aa024c91f11f600544ae806312ad00661c78dbe800b019c0028a3b0032005400180dd0c362aac590877f1232245c1148b09159e240404f805b0c6e07940f18088807b0e9401e403781ba09cc035844a8053108c1404005802a00a4590804f05a61df474f8919122e2b3c54c828d020200142c7817f0b160d2c0b689be800b2c8400a804f05a61df448c8b09159e0a3474f80370bfa021c08080050092030c4b9404996421df448c8acf1612245c48089c5017a3a7a01bc0151642013c169806c800b005402782d30efa2464567828d16423a7c584890103c600142fe80870b3a040401b834b0c6601244f5863700ed01265908e9f0efa2464567828d02022c242ce834b104a2484425891714362a644808015071a2bd4024895500260682002c101164206248708f850c6e08e47a08825026222dc002817708d5013e00180dd00520054027877f1232079402d89c480d3025422e80e3224a1cc403e80f50046146424f404f83c62c843bf891916122b3c4e282291a7618dc242804e806f00a43bf891714362a6448c8901159e2c2459089af0092269a014c01500060c441dd803705a61df448c8b09159e2c841468e9f020201a403780af0b1e26dc014896280df005401b8069002e0064169877d12322b3c146857f00de12cc05c406f806e00541698b2100db3a7c3be8919159e0a3448b8a1b15322404584818900924382034c01500320b4c5908e9f0efa2464567828d0202000c06b83bb06221afc02a89b1013a02bc2ce812d0456049404080e5089204a452f864d1546021434e84331626055201cc32122b500de00c80390032009c59083bb002a000c18880110efa3a7c48c8afb16122b3c1468101006e00640138015002e000c06b80dd00d2456c1d186bd21060c8426984311b82116c28f80e280d3000c00c802701e20554780814f0087039435e908304fa45842178448806f163c04b806d0053054c09640278006035c00a80dd0d7e04d414c813d014a056c8ad87ff01060cb200cc019147600a4013800d00f5009e00c8b210052000c09b8919159e1e6c19a8b09147607242c8858f1aea03740138117032a198c4e2402796421e6c0018311077604b407589c4803300dc00c8b210052009c7c08136806f00646ba8b210052000c18884f7008601a401b80f90f06072468a8be71232247c48b858f0b220d2c584890111f62a6441288290cc222cc079897313e206648358e6500dd01a603480438a5e35d459089c50506010a00cc9cd015a00a400c80a700f102b60148019014e0eec05d8027804e26fa053c01505a500660018d75164200a400a80dd07fa029c08387831232245c54c801903ca02b200ccd75164227944f590a300322bba07cc0f9134d041e053806980520eec3c1891f11f601a407cc78312322c245678d75164200a4001831103923a7c0758f41020204b2053c3fd1aea2c8429780431389025e4b9805d12d100a604b8029002a28ec6ba81e305a61e0c48c891716122b3c4808b21051a02241164077802a0b4c25e807713d500a66ba8b2101f2025c0f1877f0452246448b8b0915522b3c54c879b014e00a4083810109f61964075807797ce01dc5034029820e005404c853512ba25540148956820f267c4df89b7005226e205dcd751642000c188877d1d3e24645848acf12020a342cf859d017502be3be8919159e162c057879881f30eec04b89b11aea2c8400183110efe08a448c859f0b3a2c2456789010f3602ee09680eb045e27944f590a324c102be270858b00060c443be8ad318ba246411e84870175025e04b8a3b1642078c6ba877f0452246448b8b09159e24044e280898b22163c33180eb026205e40bb80891039025e04b8b2103c635d43bf82291232247c48b8b09159e) (q (ReplayFast.packedGroup 6 0x3c09c800306221e0448c8aa9159e26c42c5850700663bc2008c0050d4e003c00380c10c8e2edc011800b002a002400b8003006a037c0c8803901e1002e005800f80123584002400b80e6001a004c0030012001c09d86ef002a04e43c08919159e1e6455480b10e02046402b80dd0c8e00143538a65023e01b489789b1163200da004c0070006002451d861b1642002c00a82d30119002e001800700122c8430d877703b6037422787710022055c0658d150afe0cd40af852b01c2038c21c81f321690026004800b001e2c8400a82d30f02032c68a8919122e162c0bf859106962b3c54c803b137d003e590800b002a001c00482d303c619fc00287810196345448c891712420404584884b225e17f44d8859d13420d2c00d863311be23f4358800f097a18dc0b08ef7026239fc333400f802a2a641c68b4915ea253c00985e080170154004800301ae005406e80fb01c2020443840098032002c00380050d4e000c06e80cb0a5e004426e8b17003a00242dd90670146038c0ab800f03ae4492004c01d000a1a9c00384dd162e002400a800301ba057c05f864f00ea075c3908068803b002400380150006043c06d80d908420fc42db80a30a5a09a405f80e703ae1cfc8044019801616142bf8009000e001435380150006006429d84dd018e02fc58b864f00ea075c390845d224a0254398837100d6008a00cc9a10082278a005c009000e002c06580ab0021002e590857f00120ff400380050d4e000c06e80ab0256004468a83350016039452f80190a4e0384071852b088e07ec3ac401987fa001c001815700fa012c00c80c900ea008c01484488033001c00180e514be001435380dd01da010c34c81f70229002e06e827301fa2bdc2254009804e001e00280150006037400380091476002c07f86ad016a01b4058811d003a038c00f80810b0209cc07b85ed0a961f9c26e809a8017000c0048a3b000a005400c8021001602cc01580010b162eaa005c019000a008400a8003001228ec00386a701ba002c138816b00be046c19a8acc804300240028003000e1a9c00a80dd01ae05041d387e902aa008404080e3029204844098cb50522245466483bc804300540018271199e018a00fc009147613840038003002a01b416980b101ba00747ba80e28033000c004800700da005408282d30162001435380dd003a1e04071891901022b3c13980fd075e449c82b872509a600643cc86ef04be1d5414a83f8803328ec2bf801f0bda00fa004c007000a00540018009024603fc06986ad016a0414036811d02a2060c02640098032002400280310166254c010858b004a00ac3c08ba91232245c1a68acf153201e2015c005016600544e38535005900960178004804300640188009002a001c001803d00420004001810f080e0092010c003000a02cc003801501ba017c8768c1d12322aa4567879d0f320cd437780210056001435380150006037402b80810a1e21c42048070807b000c00280b3002a001c06e857f0b2a017c169878112322aa401b802501c6052443880df08922cbc010402589ba005400b80050d4e000c08780db003a1c045b480cd004234bc30c8024806f005400182d3000a1a9c06e8057010200f401b887109be165c038403d81aa0072018c031000e02c400c8009000a1a9c00a800301ba0074071807100ae102401e804509c22ac42868099139a14d44618a9900f5011600489b0807b00c400480468063001c004803d000602c400c80050d4e005406e84dd003a038c0388057010209cc07e8031220a12ec396821e8063102400c8009002a0b4c3c08919122e2aa454c803114ee044a00ec0050d4e000c06d80d9003900f600a800921da001c0588019000a1a9c00180dd0f02246448b8aa9159e2a64018803d0f3a0cd407180a900e100f600c8009002a43b43c08917153200c40c48595032d00be66289f0803300540048005000e000c0828019005e0b4c059858b09c20eec188878115622464024806115522b3c6d3879d006701743cc402f8006035c00286a7002a037401e802f165e00cc01084b507fe112401b402f82ca074a00cc00700120014001810501660eec00a831100be43b43c0859512322aa4567879d0f3208f437780210032369c24380c48033000c06b80dd003200ae0a480e30892033c09240198006035c00a80dd0102006443880fa804319240324019800a1a9c00180dd00ae03442878409185d00260048007000a1a9c00a800300da254c212827100be002c00c8585088620544a7401987fa013a005c07d02862cbc09f4009800e001400183bb020a09c402f801100b2016c08d40079466001603380030032002c0048a3b000a014c30d800680170014039800980ce002400a80030032002c51d800501ba0b4c3c18919123e24844918aa9159e23ec425881b004205ac02b80811dda03f44dc894d133e449c5fc807f0106128441880508043005400c800b05a6000c0028335021e00842a58765176d008600c8a3b003e2b4a005c00900060014036800b000a000c0878427066a00bc8c9876b02862f62005c003000a006400a81e5004228ec06e816b022e01f4066800b10e21494022400b94760374195832d04460114015800a805f00140018bb7021d00260018019074e05540a080d7000a005406e87e9001202040a480e30242) (ReplayFast.packedGroup 1 0x126019c002800f000e191c5db8003021e002c00480150001001600286a7001e001c0608647176e008c07783bb0022002c0068015000e)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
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
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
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
  have u56 := (R u120 Z2859 120)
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
  have good : Claims4 f s2441063 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3313,(R u1 Z15 1),(R u1 Z15 1)⟩,Z998,(R u65 Z1682 65),Z2439⟩,⟨⟨(R Z469 u66 66),Z3563,(R Z469 u66 66),(R Z469 u66 66)⟩,Z1168,(R u6 Z1918 6),Z2595⟩,⟨⟨(R u6 Z653 6),Z3803,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1419,Z2128,(R u120 Z2791 120)⟩,⟨⟨Z814,Z4056,Z814,Z814⟩,Z1533,Z2330,(R (R (R (R Z3075 u28 28) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3352,(R u70 Z279 70),(R u70 Z279 70)⟩,(R Z1051 u69 69),(R u100 Z1730 100),Z2472⟩,⟨⟨(R Z550 u28 28),Z3606,(R Z550 u28 28),(R Z550 u28 28)⟩,(R u57 Z1223 57),Z1958,Z2644⟩,⟨⟨(R u7 Z695 7),Z3863,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1457,Z2161,(R u120 Z2838 120)⟩,⟨⟨Z860,(R (R Z4092 u43 43) u107 107),Z860,Z860⟩,Z1558,Z2351,(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨Z391,Z3415,Z391,Z391⟩,(R u70 Z1086 70),(R u100 Z1832 100),(R u57 Z2503 57)⟩,⟨⟨Z576,Z3696,Z576,Z576⟩,Z1275,(R u71 Z2000 71),(R u100 Z2681 100)⟩,⟨⟨(R u71 Z732 71),Z3885,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1490,(R u100 Z2263 100),(R u120 Z2895 120)⟩,⟨⟨(R Z895 u66 66),(R (R Z4123 u43 43) u107 107),(R Z895 u66 66),(R Z895 u66 66)⟩,(R (R Z1610 u28 28) u64 64),Z2372,(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨Z434,Z3495,Z434,Z434⟩,(R u7 Z1126 7),(R u100 Z1851 100),(R Z2562 u58 58)⟩,⟨⟨Z618,Z3758,Z618,Z618⟩,(R Z1318 u122 122),(R u57 Z2070 57),(R u53 Z2710 53)⟩,⟨⟨Z777,Z4035,Z777,Z777⟩,Z1513,(R Z2297 u61 61),(R u57 Z2928 57)⟩,⟨⟨(R (R Z950 u67 67) u91 91),Z4145,(R (R Z950 u67 67) u91 91),(R (R Z950 u67 67) u91 91)⟩,Z1635,(R Z2404 u43 43),(R u120 Z3295 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3320,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1002,Z1693,(R Z2458 u64 64)⟩,⟨⟨Z474,Z3569,Z474,Z474⟩,Z1191,(R u6 Z1925 6),(R Z2616 u59 59)⟩,⟨⟨(R u70 Z668 70),Z3833,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1423 u91 91),(R Z2140 u58 58),Z2796⟩,⟨⟨(R u65 Z828 65),Z4062,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u27 Z1539 27),Z2334,Z3088⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3375,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R (R Z1056 u69 69) u117 117),(R Z1744 u66 66),Z2483⟩,⟨⟨Z557,Z3616,Z557,Z557⟩,(R u57 (R u27 Z1231 27) 57),(R u7 Z1968 7),Z2649⟩,⟨⟨(R u7 Z703 7),Z3873,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1475,(R Z2167 u122 122),Z2849⟩,⟨⟨Z872,Z4096,Z872,Z872⟩,Z1569,Z2358,(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3427,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u70 Z1095 70),(R u100 Z1837 100),(R u121 Z2522 121)⟩,⟨⟨Z580,Z3713,Z580,Z580⟩,(R (R Z1292 u28 28) u58 58),Z2005,(R u120 (R u100 Z2685 100) 120)⟩,⟨⟨Z746,Z4018,Z746,Z746⟩,Z1494,(R u100 Z2267 100),(R u120 Z2901 120)⟩,⟨⟨(R u27 Z900 27),(R (R Z4129 u43 43) u107 107),(R u27 Z900 27),(R u27 Z900 27)⟩,Z1617,Z2378,Z3255⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3512,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u71 Z1139 71),(R u53 Z1869 53),(R Z2567 u58 58)⟩,⟨⟨(R Z627 u69 69),Z3763,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u27 Z1333 27),(R u57 Z2083 57),(R (R u53 Z2722 53) u61 61)⟩,⟨⟨(R Z786 u72 72),Z4040,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1518,(R Z2302 u61 61),(R u121 Z2938 121)⟩,⟨⟨Z964,Z4151,Z964,Z964⟩,Z1639,Z2412,(R u120 Z3299 120)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),Z3328,(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36)⟩,(R u53 Z1017 53),(R (R Z1715 u2 2) u36 36),Z2463⟩,⟨⟨(R (R (R Z524 u67 67) u91 91) u107 107),Z3575,(R (R (R Z524 u67 67) u91 91) u107 107),(R (R (R Z524 u67 67) u91 91) u107 107)⟩,(R u120 Z1198 120),(R u70 Z1941 70),Z2632⟩,⟨⟨(R u70 Z676 70),Z3840,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1428,Z2145,(R u53 Z2817 53)⟩,⟨⟨(R u65 Z837 65),Z4081,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1544,Z2339,(R Z3102 u122 122)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3382,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u6 Z1067 6),(R u100 Z1778 100),Z2487⟩,⟨⟨Z565,Z3633,Z565,Z565⟩,(R u121 Z1249 121),(R u7 Z1977 7),(R (R Z2670 u36 36) u56 56)⟩,⟨⟨(R u71 Z717 71),Z3877,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1479 u125 125),Z2235,(R u120 Z2887 120)⟩,⟨⟨Z878,(R (R Z4113 u43 43) u107 107),Z878,Z878⟩,(R Z1581 u91 91),Z2362,(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3445,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u70 Z1102 70),(R u100 Z1841 100),(R Z2537 u117 117)⟩,⟨⟨(R Z601 u5 5),Z3729,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1297,(R u120 Z2040 120),(R u100 Z2689 100)⟩,⟨⟨Z755,Z4023,Z755,Z755⟩,Z1500,Z2276,(R u120 Z2906 120)⟩,⟨⟨(R u27 Z916 27),Z4133,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1621,Z2382,(R Z3259 u125 125)⟩⟩,⟨⟨⟨Z453,Z3521,Z453,Z453⟩,(R u71 Z1148 71),Z1889,Z2583⟩,⟨⟨(R u6 Z635 6),Z3780,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R (R u27 Z1347 27) u28 28) u59 59),(R u121 Z2107 121),(R u53 Z2758 53)⟩,⟨⟨(R Z791 u72 72),Z4046,(R Z791 u72 72),(R Z791 u72 72)⟩,Z1523,Z2311,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨Z978,Z4157,Z978,Z978⟩,(R u1 Z1650 1),Z2424,Z3303⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3337,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1031,(R u100 Z1722 100),Z2467⟩,⟨⟨Z528,Z3593,Z528,Z528⟩,(R u120 Z1207 120),(R u70 Z1949 70),Z2640⟩,⟨⟨Z686,Z3859,Z686,Z686⟩,(R Z1451 u61 61),Z2152,(R u53 Z2821 53)⟩,⟨⟨Z849,Z4087,Z849,Z849⟩,Z1549,Z2343,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3388,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u6 Z1074 6),(R u100 Z1827 100),(R u57 Z2496 57)⟩,⟨⟨Z570,Z3670,Z570,Z570⟩,(R u121 Z1261 121),(R u71 Z1993 71),Z2677⟩,⟨⟨(R u71 Z726 71),Z3881,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1485,(R (R Z2245 u36 36) u43 43),(R u120 Z2891 120)⟩,⟨⟨Z886,Z4117,Z886,Z886⟩,(R Z1586 u91 91),Z2367,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨Z424,Z3472,Z424,Z424⟩,(R u7 Z1116 7),(R u100 Z1847 100),Z2548⟩,⟨⟨Z610,Z3746,Z610,Z610⟩,Z1307,(R u120 (R u100 Z2049 100) 120),(R u100 Z2693 100)⟩,⟨⟨Z769,Z4029,Z769,Z769⟩,Z1509,Z2283,(R u120 Z2910 120)⟩,⟨⟨Z931,Z4139,Z931,Z931⟩,Z1628,Z2390,Z3291⟩⟩,⟨⟨⟨Z460,Z3546,Z460,Z460⟩,(R u71 Z1155 71),Z1905,(R Z2591 u122 122)⟩,⟨⟨(R u6 Z647 6),Z3787,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1415,Z2121,(R u53 Z2762 53)⟩,⟨⟨(R u1 Z800 1),Z4052,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1529,(R Z2326 u125 125),(R (R Z3050 u91 91) u107 107)⟩,⟨Z985,(R u65 Z1675 65),(R Z2433 u107 107),(R u120 Z3307 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3317,(R u1 Z16 1),(R u1 Z16 1)⟩,Z999,(R u65 Z1684 65),Z2442⟩,⟨⟨(R Z471 u66 66),Z3564,(R Z471 u66 66),(R Z471 u66 66)⟩,Z1174,(R u6 Z1921 6),Z2601⟩,⟨⟨(R u70 Z661 70),Z3806,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1420,Z2132,(R u120 Z2792 120)⟩,⟨⟨(R u65 Z821 65),Z4057,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1534,Z2331,(R (R (R Z3076 u28 28) u58 58) u59 59)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3353,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R (R Z1053 u69 69) u117 117),(R u100 Z1731 100),Z2476⟩,⟨⟨(R Z552 u28 28),Z3613,(R Z552 u28 28),(R Z552 u28 28)⟩,(R u57 Z1225 57),(R u7 Z1962 7),Z2645⟩,⟨⟨(R u7 Z697 7),Z3864,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1460,(R Z2164 u122 122),(R u120 Z2839 120)⟩,⟨⟨Z863,Z4093,Z863,Z863⟩,Z1562,Z2355,(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3417,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u70 Z1089 70),(R u100 Z1833 100),(R u57 (R u53 Z2505 53) 57)⟩,⟨⟨Z577,Z3707,Z577,Z577⟩,Z1277,(R u71 Z2002 71),Z2682⟩,⟨⟨Z735,Z3886,Z735,Z735⟩,Z1491,(R u100 Z2264 100),(R u120 Z2896 120)⟩,⟨⟨(R Z896 u66 66),(R (R Z4124 u43 43) u107 107),(R Z896 u66 66),(R Z896 u66 66)⟩,(R (R Z1612 u28 28) u64 64),Z2374,Z3243⟩⟩,⟨⟨⟨Z437,Z3498,Z437,Z437⟩,(R u7 Z1127 7),Z1852,(R Z2563 u58 58)⟩,⟨⟨Z619,Z3759,Z619,Z619⟩,(R Z1319 u122 122),(R u57 Z2072 57),(R u53 Z2712 53)⟩,⟨⟨Z778,Z4037,Z778,Z778⟩,Z1514,(R Z2299 u61 61),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z951,Z4146,Z951,Z951⟩,Z1636,(R Z2408 u43 43),Z3296⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3321,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1003,Z1698,(R Z2459 u64 64)⟩,⟨⟨(R u27 Z480 27),Z3570,(R u27 Z480 27),(R u27 Z480 27)⟩,(R u120 Z1193 120),(R u70 Z1935 70),(R Z2618 u59 59)⟩,⟨⟨(R u70 Z670 70),Z3835,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1424 u91 91),(R Z2141 u58 58),Z2797⟩,⟨⟨(R u65 Z830 65),Z4077,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u27 Z1540 27),Z2335,(R Z3099 u122 122)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3376,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1057,Z1746,Z2484⟩,⟨⟨Z559,Z3619,Z559,Z559⟩,(R u57 (R u27 Z1232 27) 57),(R u7 Z1973 7),Z2651⟩,⟨⟨(R u7 Z704 7),Z3874,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1476 u125 125),(R Z2168 u122 122),Z2850⟩,⟨⟨Z873,Z4099,Z873,Z873⟩,Z1570,Z2359,(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3437,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u70 Z1097 70),(R u100 Z1838 100),(R u121 Z2523 121)⟩,⟨⟨Z590,Z3715,Z590,Z590⟩,(R (R Z1293 u28 28) u58 58),Z2011,(R u120 Z2686 120)⟩,⟨⟨Z749,Z4019,Z749,Z749⟩,Z1496,Z2268,(R u120 Z2902 120)⟩,⟨⟨Z905,(R (R Z4130 u43 43) u107 107),Z905,Z905⟩,Z1618,Z2379,Z3256⟩⟩,⟨⟨⟨Z448,Z3515,Z448,Z448⟩,(R u71 Z1142 71),(R Z1874 u5 5),Z2570⟩,⟨⟨(R Z628 u69 69),Z3775,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R (R u27 Z1344 27) u28 28) u59 59),(R u121 Z2096 121),(R (R u53 Z2725 53) u61 61)⟩,⟨⟨(R Z787 u72 72),Z4041,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1519,Z2303,(R u121 Z2942 121)⟩,⟨⟨(R Z972 u28 28),Z4152,(R Z972 u28 28),(R Z972 u28 28)⟩,(R u1 Z1644 1),Z2416,Z3300⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),Z3331,(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36)⟩,(R u53 Z1019 53),(R (R Z1716 u2 2) u36 36),Z2464⟩,⟨⟨(R (R (R Z525 u67 67) u91 91) u107 107),Z3579,(R (R (R Z525 u67 67) u91 91) u107 107),(R (R (R Z525 u67 67) u91 91) u107 107)⟩,Z1200,(R u70 Z1944 70),Z2637⟩,⟨⟨(R u70 Z677 70),Z3841,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1429,Z2147,(R u53 Z2818 53)⟩,⟨⟨Z840,Z4082,Z840,Z840⟩,(R u27 Z1545 27),Z2340,(R Z3104 u122 122)⟩⟩,⟨⟨⟨Z368,Z3384,Z368,Z368⟩,(R u6 Z1069 6),Z1784,Z2488⟩,⟨⟨Z566,Z3635,Z566,Z566⟩,(R u121 Z1251 121),(R u7 Z1978 7),(R u120 Z2674 120)⟩,⟨⟨(R u71 Z720 71),Z3878,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1480 u125 125),Z2236,(R u120 Z2888 120)⟩,⟨⟨Z880,Z4114,Z880,Z880⟩,(R Z1582 u91 91),Z2363,Z3211⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3446,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u70 Z1103 70),(R u100 Z1842 100),Z2541⟩,⟨⟨(R Z602 u5 5),Z3733,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1298,(R u120 (R u100 Z2043 100) 120),(R u120 (R u100 Z2690 100) 120)⟩,⟨⟨Z758,Z4024,Z758,Z758⟩,Z1502,Z2278,(R u120 Z2907 120)⟩,⟨⟨(R Z921 u3 3),Z4134,(R Z921 u3 3),(R Z921 u3 3)⟩,Z1623,Z2384,(R Z3260 u125 125)⟩⟩,⟨⟨⟨Z454,Z3524,Z454,Z454⟩,(R u71 Z1150 71),(R (R Z1901 u69 69) u117 117),Z2586⟩,⟨⟨(R u6 Z638 6),Z3783,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1412,(R u121 Z2109 121),(R u53 Z2759 53)⟩,⟨⟨Z792,Z4047,Z792,Z792⟩,Z1525,Z2315,(R u121 Z3026 121)⟩,⟨⟨Z979,Z4165,Z979,Z979⟩,(R u1 Z1659 1),(R Z2429 u107 107),(R u120 Z3304 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3339,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,Z1032,Z1724,Z2468⟩,⟨⟨Z529,Z3596,Z529,Z529⟩,(R Z1210 u72 72),(R u70 Z1950 70),Z2641⟩,⟨⟨(R u7 Z688 7),Z3860,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1453 u61 61),Z2154,Z2823⟩,⟨⟨Z854,Z4088,Z854,Z854⟩,Z1550,Z2345,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3390,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u6 Z1076 6),(R u100 Z1828 100),(R u57 Z2497 57)⟩,⟨⟨Z572,Z3689,Z572,Z572⟩,(R Z1263 u91 91),(R u71 Z1994 71),(R u120 Z2678 120)⟩,⟨⟨(R u71 Z727 71),Z3882,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1486,(R u100 Z2260 100),(R u120 Z2892 120)⟩,⟨⟨Z889,Z4120,Z889,Z889⟩,Z1587,Z2368,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨Z425,Z3486,Z425,Z425⟩,(R u7 Z1118 7),(R u100 Z1848 100),Z2551⟩,⟨⟨Z612,Z3749,Z612,Z612⟩,Z1309,(R u120 Z2051 120),(R u53 Z2703 53)⟩,⟨⟨Z771,Z4030,Z771,Z771⟩,Z1510,Z2289,(R u120 Z2911 120)⟩,⟨⟨Z937,Z4140,Z937,Z937⟩,Z1629,Z2392,(R u120 Z3292 120)⟩⟩,⟨⟨⟨Z463,Z3547,Z463,Z463⟩,(R u71 Z1156 71),(R u6 Z1909 6),(R Z2592 u122 122)⟩,⟨⟨(R u6 Z648 6),Z3789,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1416,Z2122,Z2770⟩,⟨⟨(R u1 Z802 1),(R (R Z4053 u43 43) u107 107),(R u1 Z802 1),(R u1 Z802 1)⟩,Z1530,(R Z2327 u125 125),Z3052⟩,⟨Z988,(R u65 Z1676 65),(R Z2434 u107 107),(R u120 Z3308 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3318,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1000,(R u65 Z1685 65),Z2448⟩,⟨⟨(R Z472 u66 66),Z3566,(R Z472 u66 66),(R Z472 u66 66)⟩,(R (R Z1186 u8 8) u56 56),(R u6 Z1923 6),Z2607⟩,⟨⟨(R u70 Z664 70),Z3823,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1421,Z2135,(R u120 Z2793 120)⟩,⟨⟨(R u65 Z824 65),Z4060,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u27 Z1535 27),Z2332,(R (R (R Z3078 u28 28) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3372,(R u7 Z296 7),(R u7 Z296 7)⟩,(R (R Z1054 u69 69) u117 117),(R u100 Z1733 100),Z2477⟩,⟨⟨(R Z553 u28 28),Z3614,(R Z553 u28 28),(R Z553 u28 28)⟩,(R u57 Z1226 57),(R u7 Z1965 7),Z2646⟩,⟨⟨(R u7 Z700 7),Z3866,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1466,Z2165,(R u120 Z2840 120)⟩,⟨⟨(R Z866 u2 2),Z4094,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1563,Z2356,Z3199⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3424,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u70 Z1091 70),(R u100 Z1834 100),(R u57 (R u53 Z2506 53) 57)⟩,⟨⟨Z578,Z3708,Z578,Z578⟩,Z1286,(R u71 Z2003 71),(R u100 Z2683 100)⟩,⟨⟨Z739,Z4015,Z739,Z739⟩,Z1492,Z2265,(R u120 Z2899 120)⟩,⟨⟨(R Z897 u66 66),(R (R Z4125 u43 43) u107 107),(R Z897 u66 66),(R Z897 u66 66)⟩,(R (R Z1613 u28 28) u64 64),Z2376,Z3244⟩⟩,⟨⟨⟨Z440,Z3500,Z440,Z440⟩,(R u7 Z1129 7),(R u53 Z1860 53),(R Z2565 u58 58)⟩,⟨⟨Z622,Z3760,Z622,Z622⟩,(R Z1320 u122 122),(R u57 Z2074 57),(R u53 Z2713 53)⟩,⟨⟨Z781,(R (R Z4038 u43 43) u107 107),Z781,Z781⟩,Z1516,(R Z2300 u61 61),(R u121 Z2936 121)⟩,⟨⟨Z952,Z4147,Z952,Z952⟩,Z1637,Z2410,Z3297⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3323,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1004,Z1701,(R Z2460 u64 64)⟩,⟨⟨(R (R Z496 u3 3) u43 43),Z3572,(R (R Z496 u3 3) u43 43),(R (R Z496 u3 3) u43 43)⟩,Z1194,(R u70 Z1938 70),(R Z2619 u59 59)⟩,⟨⟨(R u70 Z673 70),Z3837,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1425 u91 91),(R Z2142 u58 58),(R Z2804 u117 117)⟩,⟨⟨(R u65 Z832 65),Z4079,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u27 Z1541 27),Z2336,(R Z3100 u122 122)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3378,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u6 Z1063 6),(R u100 Z1773 100),Z2485⟩,⟨⟨Z560,Z3620,Z560,Z560⟩,(R u57 Z1234 57),(R u7 Z1974 7),Z2656⟩,⟨⟨(R u7 Z706 7),Z3875,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1477 u125 125),(R Z2169 u122 122),(R Z2858 u117 117)⟩,⟨⟨Z875,Z4100,Z875,Z875⟩,Z1575,Z2360,(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3441,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u70 Z1099 70),(R u100 Z1839 100),(R u121 Z2528 121)⟩,⟨⟨Z596,Z3725,Z596,Z596⟩,(R Z1294 u58 58),(R (R (R Z2034 u8 8) u36 36) u56 56),(R u100 Z2687 100)⟩,⟨⟨Z751,Z4021,Z751,Z751⟩,Z1497,(R u100 Z2269 100),(R u120 Z2903 120)⟩,⟨⟨(R u27 Z907 27),(R (R Z4131 u43 43) u107 107),(R u27 Z907 27),(R u27 Z907 27)⟩,Z1619,Z2380,Z3257⟩⟩,⟨⟨⟨Z450,Z3517,Z450,Z450⟩,(R u71 Z1144 71),Z1880,Z2574⟩,⟨⟨(R Z631 u69 69),Z3776,(R Z631 u69 69),(R Z631 u69 69)⟩,(R (R (R u27 Z1345 27) u28 28) u59 59),(R u121 Z2098 121),(R (R u53 Z2726 53) u61 61)⟩,⟨⟨(R Z789 u72 72),Z4042,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1520,Z2304,(R u121 Z2943 121)⟩,⟨⟨(R Z973 u28 28),Z4155,(R Z973 u28 28),(R Z973 u28 28)⟩,(R u1 Z1647 1),Z2418,(R u120 Z3301 120)⟩⟩⟩,⟨⟨⟨⟨(R u100 Z187 100),Z3333,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u53 Z1022 53),(R u100 Z1720 100),Z2465⟩,⟨⟨(R (R (R Z526 u67 67) u91 91) u107 107),Z3589,(R (R (R Z526 u67 67) u91 91) u107 107),(R (R (R Z526 u67 67) u91 91) u107 107)⟩,(R u120 Z1202 120),(R u70 Z1946 70),Z2638⟩,⟨⟨(R u70 Z679 70),Z3854,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1430,Z2148,(R u53 Z2819 53)⟩,⟨⟨Z845,Z4083,Z845,Z845⟩,(R u27 Z1546 27),Z2341,Z3158⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3385,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u6 Z1071 6),(R (R Z1798 u67 67) u107 107),(R u57 Z2490 57)⟩,⟨⟨Z567,Z3641,Z567,Z567⟩,(R u121 Z1252 121),(R u71 Z1988 71),Z2675⟩,⟨⟨(R u71 Z721 71),Z3879,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1481,Z2239,(R u120 Z2889 120)⟩,⟨⟨Z882,Z4115,Z882,Z882⟩,(R Z1583 u91 91),Z2365,Z3231⟩⟩,⟨⟨⟨Z417,Z3469,Z417,Z417⟩,Z1105,(R u100 Z1843 100),Z2545⟩,⟨⟨Z607,Z3735,Z607,Z607⟩,Z1301,(R u120 Z2045 120),(R u120 Z2691 120)⟩,⟨⟨(R Z760 u8 8),Z4025,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1505,Z2280,(R u120 Z2908 120)⟩,⟨⟨Z925,Z4137,Z925,Z925⟩,Z1624,Z2385,(R Z3261 u125 125)⟩⟩,⟨⟨⟨Z457,Z3531,Z457,Z457⟩,(R u71 Z1152 71),(R (R Z1902 u69 69) u117 117),(R Z2588 u122 122)⟩,⟨⟨(R u6 Z642 6),Z3784,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1413,(R Z2112 u107 107),(R u53 Z2760 53)⟩,⟨⟨(R u1 Z795 1),Z4049,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1526,(R Z2323 u125 125),(R u121 Z3027 121)⟩,⟨⟨Z980,Z4166,Z980,Z980⟩,(R u65 Z1670 65),(R Z2430 u107 107),(R u120 Z3305 120)⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3341,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1035,Z1725,Z2469⟩,⟨⟨Z531,Z3598,Z531,Z531⟩,Z1216,(R u70 Z1951 70),Z2642⟩,⟨⟨(R u7 Z691 7),Z3861,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1454 u61 61),Z2156,Z2824⟩,⟨⟨Z856,Z4089,Z856,Z856⟩,(R u27 Z1552 27),Z2346,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3408,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u6 Z1077 6),(R u100 Z1829 100),(R u57 (R u53 Z2499 53) 57)⟩,⟨⟨Z574,Z3690,Z574,Z574⟩,Z1269,(R u71 Z1997 71),(R u120 (R u100 Z2679 100) 120)⟩,⟨⟨(R u71 Z729 71),Z3883,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1487,Z2261,(R u120 Z2893 120)⟩,⟨⟨(R Z892 u66 66),Z4121,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1589,Z2369,(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨⟨Z431,Z3488,Z431,Z431⟩,(R u7 Z1120 7),(R u100 Z1849 100),Z2554⟩,⟨⟨Z613,Z3756,Z613,Z613⟩,Z1312,(R u120 (R u100 Z2054 100) 120),(R u53 Z2706 53)⟩,⟨⟨Z772,Z4031,Z772,Z772⟩,Z1511,Z2291,(R u57 Z2926 57)⟩,⟨⟨(R (R Z945 u67 67) u91 91),Z4141,(R (R Z945 u67 67) u91 91),(R (R Z945 u67 67) u91 91)⟩,Z1630,Z2396,Z3293⟩⟩,⟨⟨⟨Z466,Z3548,Z466,Z466⟩,Z1158,(R u6 Z1912 6),(R Z2593 u122 122)⟩,⟨⟨(R u6 Z650 6),Z3800,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1417,Z2124,Z2771⟩,⟨⟨(R u1 Z804 1),Z4054,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1531,(R Z2328 u125 125),(R (R (R Z3073 u58 58) u59 59) u64 64)⟩,⟨Z989,(R u65 Z1679 65),Z2435,Z3309⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3319,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z1001,Z1687,(R Z2456 u64 64)⟩,⟨⟨(R Z473 u66 66),Z3568,(R Z473 u66 66),(R Z473 u66 66)⟩,(R (R Z1187 u8 8) u56 56),(R u6 Z1924 6),(R Z2615 u59 59)⟩,⟨⟨(R u70 Z667 70),Z3830,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1422 u91 91),(R Z2138 u58 58),(R u120 Z2794 120)⟩,⟨⟨(R u65 Z826 65),Z4061,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1538,Z2333,Z3083⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3373,(R u7 Z297 7),(R u7 Z297 7)⟩,(R (R Z1055 u69 69) u117 117),Z1736,Z2482⟩,⟨⟨Z556,Z3615,Z556,Z556⟩,(R u57 (R u27 Z1229 27) 57),(R u7 Z1967 7),Z2647⟩,⟨⟨(R u7 Z701 7),Z3868,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1468,(R Z2166 u122 122),(R u120 Z2841 120)⟩,⟨⟨(R Z868 u2 2),Z4095,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1564,Z2357,Z3204⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3425,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u70 Z1093 70),(R u100 Z1836 100),(R u121 Z2516 121)⟩,⟨⟨Z579,Z3710,Z579,Z579⟩,(R (R Z1291 u28 28) u58 58),(R u71 Z2004 71),(R u120 Z2684 120)⟩,⟨⟨Z745,Z4016,Z745,Z745⟩,Z1493,(R u100 Z2266 100),(R u120 Z2900 120)⟩,⟨⟨Z898,(R (R Z4126 u43 43) u107 107),Z898,Z898⟩,Z1616,Z2377,Z3247⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3509,(R Z442 u2 2),(R Z442 u2 2)⟩,(R u7 Z1130 7),(R u53 Z1866 53),(R Z2566 u58 58)⟩,⟨⟨Z625,Z3762,Z625,Z625⟩,(R Z1321 u122 122),(R u57 Z2081 57),(R (R u53 Z2721 53) u61 61)⟩,⟨⟨Z784,Z4039,Z784,Z784⟩,Z1517,(R Z2301 u61 61),(R u121 Z2937 121)⟩,⟨⟨Z958,Z4150,Z958,Z958⟩,Z1638,Z2411,(R u120 Z3298 120)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3327,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u53 Z1013 53),Z1710,(R Z2461 u64 64)⟩,⟨⟨Z501,Z3574,Z501,Z501⟩,(R u120 Z1196 120),(R u70 Z1940 70),(R Z2620 u59 59)⟩,⟨⟨(R u70 Z674 70),Z3839,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1426 u91 91),(R Z2143 u58 58),Z2806⟩,⟨⟨(R u65 Z834 65),(R (R Z4080 u43 43) u107 107),(R u65 Z834 65),(R u65 Z834 65)⟩,Z1543,Z2337,(R Z3101 u122 122)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3380,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u6 Z1065 6),(R u100 Z1775 100),Z2486⟩,⟨⟨Z563,Z3632,Z563,Z563⟩,(R u57 Z1235 57),(R u7 Z1976 7),Z2662⟩,⟨⟨(R u71 Z714 71),Z3876,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1478 u125 125),Z2223,(R u120 Z2886 120)⟩,⟨⟨Z876,Z4101,Z876,Z876⟩,Z1576,Z2361,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u65 Z409 65),Z3443,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u70 Z1100 70),(R u100 Z1840 100),(R u121 Z2529 121)⟩,⟨⟨Z599,Z3727,Z599,Z599⟩,(R (R Z1295 u28 28) u58 58),(R u100 Z2038 100),Z2688⟩,⟨⟨Z752,(R (R Z4022 u43 43) u107 107),Z752,Z752⟩,Z1499,(R Z2272 u107 107),(R u120 Z2905 120)⟩,⟨⟨(R u27 Z913 27),Z4132,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1620,Z2381,(R Z3258 u125 125)⟩⟩,⟨⟨⟨Z451,Z3519,Z451,Z451⟩,(R u71 Z1146 71),Z1883,Z2577⟩,⟨⟨Z633,Z3778,Z633,Z633⟩,(R (R (R u27 Z1346 27) u28 28) u59 59),(R u121 Z2100 121),Z2753⟩,⟨⟨(R Z790 u72 72),Z4045,(R Z790 u72 72),(R Z790 u72 72)⟩,Z1522,Z2306,(R u121 Z2944 121)⟩,⟨⟨(R Z975 u28 28),Z4156,(R Z975 u28 28),(R Z975 u28 28)⟩,(R u1 Z1649 1),Z2422,Z3302⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3335,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R Z1025 u5 5),(R u100 Z1721 100),Z2466⟩,⟨⟨Z527,Z3591,Z527,Z527⟩,(R u120 Z1204 120),(R u70 Z1947 70),Z2639⟩,⟨⟨Z682,Z3858,Z682,Z682⟩,(R Z1450 u61 61),Z2150,(R u53 Z2820 53)⟩,⟨⟨Z847,Z4084,Z847,Z847⟩,(R u27 Z1547 27),Z2342,Z3178⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3386,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u6 Z1073 6),(R u100 Z1826 100),(R u57 (R u53 Z2493 53) 57)⟩,⟨⟨Z569,Z3661,Z569,Z569⟩,(R u121 Z1260 121),(R u71 Z1991 71),(R u100 Z2676 100)⟩,⟨⟨(R u71 Z723 71),Z3880,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1482,Z2242,(R u120 Z2890 120)⟩,⟨⟨Z884,Z4116,Z884,Z884⟩,(R Z1585 u91 91),Z2366,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨Z421,Z3470,Z421,Z421⟩,(R u7 Z1113 7),(R u100 Z1846 100),Z2547⟩,⟨⟨Z609,Z3737,Z609,Z609⟩,Z1306,(R u100 Z2048 100),(R u120 (R u100 Z2692 100) 120)⟩,⟨⟨(R Z761 u8 8),Z4026,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1508,Z2281,(R u120 Z2909 120)⟩,⟨⟨Z928,Z4138,Z928,Z928⟩,Z1625,Z2386,(R Z3263 u125 125)⟩⟩,⟨⟨⟨Z459,Z3545,Z459,Z459⟩,(R u71 Z1153 71),(R (R Z1904 u69 69) u117 117),(R Z2589 u122 122)⟩,⟨⟨(R u6 Z644 6),Z3786,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1414,Z2117,(R u53 Z2761 53)⟩,⟨⟨(R u1 Z798 1),Z4050,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1528,(R Z2325 u125 125),(R u121 Z3036 121)⟩,⟨⟨Z982,Z4167,Z982,Z982⟩,(R u65 Z1673 65),(R Z2431 u107 107),Z3306⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z3351,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1041,Z1727,Z2470⟩,⟨⟨Z540,Z3602,Z540,Z540⟩,(R u57 (R u27 Z1220 27) 57),Z1952,Z2643⟩,⟨⟨(R u7 Z694 7),Z3862,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1456,Z2158,(R u120 Z2837 120)⟩,⟨⟨Z858,Z4091,Z858,Z858⟩,(R u27 Z1553 27),Z2348,(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3412,(R u1 Z385 1),(R u1 Z385 1)⟩,Z1079,(R u100 Z1830 100),(R u57 Z2502 57)⟩,⟨⟨Z575,Z3691,Z575,Z575⟩,Z1274,(R u71 Z1999 71),(R u120 Z2680 120)⟩,⟨⟨(R u71 Z730 71),Z3884,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1488,Z2262,(R u120 Z2894 120)⟩,⟨⟨(R Z894 u66 66),Z4122,(R Z894 u66 66),(R Z894 u66 66)⟩,(R (R Z1609 u28 28) u64 64),Z2371,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨Z433,Z3491,Z433,Z433⟩,(R u7 Z1124 7),(R u100 Z1850 100),Z2557⟩,⟨⟨Z616,Z3757,Z616,Z616⟩,(R Z1317 u122 122),Z2064,(R u53 Z2707 53)⟩,⟨⟨Z775,Z4034,Z775,Z775⟩,Z1512,Z2294,(R u57 Z2927 57)⟩,⟨⟨(R (R Z949 u67 67) u91 91),Z4144,(R (R Z949 u67 67) u91 91),(R (R Z949 u67 67) u91 91)⟩,Z1634,Z2398,Z3294⟩⟩,⟨⟨⟨(R Z468 u66 66),Z3550,(R Z468 u66 66),(R Z468 u66 66)⟩,Z1163,(R u6 Z1915 6),Z2594⟩,⟨⟨(R u6 Z651 6),Z3801,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1418,Z2126,(R u120 Z2790 120)⟩,⟨⟨(R u1 Z806 1),Z4055,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1532,Z2329,(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩,⟨Z994,(R u65 Z1681 65),Z2436,(R u120 Z3310 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2441063 ok2441063)
