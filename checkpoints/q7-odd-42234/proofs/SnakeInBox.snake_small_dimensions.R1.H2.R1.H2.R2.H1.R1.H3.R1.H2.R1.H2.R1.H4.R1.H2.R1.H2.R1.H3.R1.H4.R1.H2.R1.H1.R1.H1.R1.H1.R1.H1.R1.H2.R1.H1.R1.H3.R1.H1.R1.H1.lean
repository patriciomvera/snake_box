import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s2458785 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3285391) (lf 286739) (lf 286739)) (lf 7449485359) (lf 6241755205) (lf 15638257893)) (node (node (lf 954862087519273109) (lf 119859250413626) (lf 954862087519273109) (lf 954862087519273109)) (lf 1107989974287270054) (lf 1531274456545656852) (lf 16712130791)) (node (lf 2080595991) (lf 103916399665325) (lf 53332555767837) (lf 141304358969569)) (node (lf 1368103) (lf 15235342531) (lf 1859683) (lf 3391797))) (node (node (node (lf 1679517) (lf 3187075) (lf 1679517) (lf 1679517)) (lf 8781505959783715651750) (lf 5436465223) (lf 1630363545496207434)) (node (node (lf 88520954929301) (lf 123159932829786) (lf 88520954929301) (lf 88520954929301)) (lf 1515673) (lf 15101272277) (lf 1153058410315186360)) (node (lf 53328528777241) (lf 1432179320012783646) (lf 139103322218709) (lf 3416479)) (node (lf 1035923583082487970) (lf 15369674949) (lf 57731139264549) (lf 3547567))) (node (node (node (lf 3422773267) (lf 92369177608216) (lf 3422773267) (lf 3422773267)) (lf 12148170915) (lf 16040714439) (lf 130307430383788)) (node (node (lf 10404224882845128286226) (lf 138553766936676) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 34638710399019) (lf 122610379350227) (lf 141304224768237)) (node (lf 11476967587) (lf 12819341497) (lf 69825498701903) (lf 3211535)) (node (lf 6789194545579406164104) (lf 14564253833) (lf 128108474179749) (lf 3473749))) (node (node (node (lf 46732801155093) (lf 126455112319016) (lf 46732801155093) (lf 46732801155093)) (lf 11363464596172608782356) (lf 680003) (lf 811091)) (node (lf 6241361941) (lf 9224218816401005428890) (lf 9224371956933029675162) (lf 1720444884026638398)) (node (lf 10773348923201055662114) (lf 1153025970829394080) (lf 1144037465621381278) (lf 3277083)) (node (lf 4094009381) (lf 6107553867) (lf 131407277777063) (lf 3408225)))) (node (node (node (node (lf 1335443) (lf 3424627) (lf 1335443) (lf 1335443)) (lf 7449468967) (lf 13758980293) (lf 15638257833)) (node (node (lf 87421443301523) (lf 1523770) (lf 87421443301523) (lf 87421443301523)) (lf 1107989973884518550) (lf 990910679573217476) (lf 2023655)) (node (lf 10805829787) (lf 139100906021021) (lf 68725718556701) (lf 17249050873)) (node (lf 1324083581899038754) (lf 46734412128323) (lf 6778806307) (lf 3522869))) (node (node (node (lf 148439304618014) (lf 3416479) (lf 148439304618014) (lf 148439304618014)) (lf 11879702697) (lf 7449731147) (lf 1941613)) (node (node (lf 119307817394327) (lf 136354072559706) (lf 119307817394327) (lf 119307817394327)) (lf 16711622809) (lf 14564368537) (lf 17114833147)) (node (lf 123705863954585) (lf 1564847) (lf 139103053717709) (lf 3547567)) (node (lf 89462576903014139050622984) (lf 6912794691) (lf 59930430971941) (lf 3342661))) (node (node (node (lf 14161191059) (lf 125354526933016) (lf 14161191059) (lf 14161191059)) (lf 1466515) (lf 184723389923404) (lf 8523735143)) (node (node (lf 102815008776339) (lf 138553901154406) (lf 102815008776339) (lf 102815008776339)) (lf 34638576115755) (lf 121510733439179) (lf 1153060609606910172)) (node (lf 12013854883) (lf 17248542905) (lf 8523604047) (lf 3326223)) (node (lf 8560118009301034107016) (lf 15637979273) (lf 1044961022799544484) (lf 3408215))) (node (node (node (lf 99516071190675) (lf 139649252048936) (lf 99516071190675) (lf 99516071190675)) (lf 103916265447589) (lf 14698586323) (lf 2056439)) (node (lf 12684861595) (lf 33539064504349) (lf 1810525) (lf 140204310388959)) (node (lf 99517413499043) (lf 4765294659) (lf 1585320401457250336) (lf 3293473)) (node (lf 11611234469) (lf 120410416455883) (lf 9076870068535266394278) (lf 3375461)))) (node (node (node (node (lf 1122313) (lf 3252619) (lf 1122313) (lf 1122313)) (lf 12819243183) (lf 14832771277) (lf 16712016041)) (node (node (lf 86871620378770) (lf 119860995244116) (lf 86871620378770) (lf 86871620378770)) (lf 66524279119897) (lf 990910679573102740) (lf 25233924152)) (node (lf 10671579287) (lf 16980091053) (lf 139103322218715) (lf 3162371)) (node (lf 127004935774371) (lf 1459221259950268482) (lf 811043) (lf 3391803))) (node (node (node (lf 13825851550) (lf 3539325) (lf 13825851550) (lf 13825851550)) (lf 3959857203) (lf 14027448523) (lf 8389501005)) (node (node (lf 6789122479188201341064) (lf 126458870415456) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101716973658265) (lf 136904298930329) (lf 17114816699)) (node (lf 15100813465) (lf 17114325151) (lf 9298167940976811344028) (lf 3227913)) (node (lf 89464347826477860678565896) (lf 15503777987) (lf 13134550210374361710628) (lf 3162443))) (node (node (node (lf 14161240211) (lf 138548666662936) (lf 14161240211) (lf 14161240211)) (lf 33538930286643) (lf 15101206733) (lf 69826438291535)) (node (node (lf 837756402579759250) (lf 2080894) (lf 837756402579759250) (lf 837756402579759250)) (lf 11584825526706189451290) (lf 122610245066955) (lf 1139548160517701820)) (node (lf 1351717) (lf 12685025441) (lf 123710025195679) (lf 3162391)) (node (lf 102816082649251) (lf 972891882010476680) (lf 61029942616163) (lf 3359067))) (node (node (node (lf 117110136283283) (lf 123157382692916) (lf 117110136283283) (lf 117110136283283)) (lf 846777897163571348) (lf 14698569875) (lf 2056419)) (node (lf 14832378013) (lf 68723570810925) (lf 53332555816989) (lf 9445881521099734106302)) (node (lf 125905692598437) (lf 5570617411) (lf 123709890961569) (lf 3309863)) (node (lf 12685025453) (lf 119860593524939) (lf 9076870067985174806694) (lf 3506533)))) (node (node (node (node (lf 11275534473) (lf 3449251) (lf 11275534473) (lf 11275534473)) (lf 16040452267) (lf 15906611405) (lf 7315677259)) (node (node (lf 31338296188951) (lf 1736788) (lf 31338296188951) (lf 31338296188951)) (lf 12416622761) (lf 188022797254678) (lf 141303956185305)) (node (lf 14966579351) (lf 9298010295745849426076) (lf 121510733455517) (lf 3227907)) (node (lf 11745419427) (lf 125907840311491) (lf 15504007363) (lf 3162431))) (node (node (node (lf 3422724115) (lf 3441023) (lf 3422724115) (lf 3422724115)) (lf 3959840787) (lf 13893198023) (lf 139104127590605)) (node (node (lf 1269787) (lf 139653010145376) (lf 1269787) (lf 1269787)) (lf 16711622825) (lf 51133398278171) (lf 208915598770268)) (node (lf 6644080675) (lf 140200551866543) (lf 69825498701915) (lf 3244301)) (node (lf 101716705222823) (lf 14564253893) (lf 128108474425541) (lf 3342673))) (node (node (node (lf 46730922074131) (lf 116559507521576) (lf 46730922074131) (lf 46730922074131)) (lf 29140480991253) (lf 6107603027) (lf 139654017630414)) (node (lf 1946378261) (lf 7010609527555859234970) (lf 138003676356763) (lf 210015244632158)) (node (lf 29140078370853) (lf 17248428193) (lf 140202699612319) (lf 3490073)) (node (lf 1417261) (lf 1044953874766004360) (lf 13208364209916567371814) (lf 3277149))) (node (node (node (lf 117110136348821) (lf 136351522422836) (lf 117110136348821) (lf 117110136348821)) (lf 12416508055) (lf 1531274456545771588) (lf 1859763)) (node (lf 2214846491) (lf 12685107381) (lf 68725718605901) (lf 9408965512754617893054)) (node (lf 1026915284316102818) (lf 14161584323) (lf 9445746397716005191840) (lf 3178801)) (node (lf 15906349229) (lf 7315497035) (lf 66527500754985) (lf 3457383))))) (node (node (node (node (node (lf 548883) (lf 3482023) (lf 548883) (lf 548883)) (lf 4228243499) (lf 7315497029) (lf 128108608659625)) (node (node (lf 1237015) (lf 123157785346106) (lf 1237015) (lf 1237015)) (lf 1107989974287270038) (lf 119311307530389) (lf 2040055)) (node (lf 4228112411) (lf 103916399665309) (lf 68725987057741) (lf 17249067257)) (node (lf 56627600613411) (lf 15235375299) (lf 6913040483) (lf 3424565))) (node (node (node (lf 1679533) (lf 3219847) (lf 1679533) (lf 1679533)) (lf 1450033) (lf 6376005711) (lf 1630363545496207402)) (node (node (lf 101715094462613) (lf 125358956118106) (lf 101715094462613) (lf 101715094462613)) (lf 2039993) (lf 136904298930389) (lf 1153058410315055288)) (node (lf 1297054836638056472) (lf 1432213954964602910) (lf 123709890928797) (lf 3449251)) (node (lf 1384489) (lf 125908377247941) (lf 59930162520133) (lf 3178821))) (node (node (node (lf 10134659219) (lf 116558433779736) (lf 10134659219) (lf 10134659219)) (lf 12148170899) (lf 16040845519) (lf 138554371571884)) (node (node (lf 10404368998033204142098) (lf 139653278580836) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 34638710399003) (lf 122610379350219) (lf 139105067180253)) (node (lf 12013838499) (lf 12819341473) (lf 69825498701855) (lf 3244303)) (node (lf 8560118009301034123428) (lf 15638077637) (lf 130307497435301) (lf 3490133))) (node (node (node (lf 46732801187861) (lf 1376296) (lf 46732801187861) (lf 46732801187861)) (lf 11363446580124630417428) (lf 679955) (lf 811059)) (node (lf 6241624093) (lf 9224227823600260169882) (lf 9224371956933029609626) (lf 141304358953199)) (node (lf 95119098552483) (lf 1153025970560958624) (lf 1843297) (lf 3178785)) (node (lf 7315234853) (lf 6107521091) (lf 131407143526567) (lf 3440993)))) (node (node (node (node (lf 1597587) (lf 3473779) (lf 1597587) (lf 1597587)) (lf 7449600047) (lf 14832738507) (lf 16712016101)) (node (node (lf 10268893331) (lf 136351925076026) (lf 10268893331) (lf 10268893331)) (lf 1515577) (lf 990910679573217428) (lf 2039929)) (node (lf 10805829783) (lf 12685058221) (lf 105180088500219139439820828) (lf 17249050849)) (node (lf 1324114368627269666) (lf 55531042021443) (lf 843875) (lf 3178809))) (node (node (node (lf 1433759) (lf 3441021) (lf 1433759) (lf 1433759)) (lf 11879686313) (lf 6375989319) (lf 8389501029)) (node (node (lf 119307817394325) (lf 138553095848026) (lf 119307817394325) (lf 119307817394325)) (lf 12416622761) (lf 136903762026649) (lf 16980599003)) (node (lf 15100813471) (lf 1564831) (lf 139103053717661) (lf 3383707)) (node (lf 89464347826477860678582308) (lf 6912860231) (lf 57731139018789) (lf 3162439))) (node (node (node (lf 10403111059) (lf 126454038577176) (lf 10403111059) (lf 10403111059)) (lf 12550824099) (lf 14027448525) (lf 7449927727)) (node (node (lf 120407194820755) (lf 139653412798566) (lf 120407194820755) (lf 120407194820755)) (lf 34638576115739) (lf 121510733439131) (lf 1153060609606910140)) (node (lf 15235080355) (lf 17248542897) (lf 8523603999) (lf 3195157)) (node (lf 1400875) (lf 15638143185) (lf 1062975421309026468) (lf 3424599))) (node (node (node (lf 117108257235091) (lf 102266661453876) (lf 117108257235091) (lf 117108257235091)) (lf 101716973625493) (lf 14295916739) (lf 2023651)) (node (lf 14832345243) (lf 68723570860085) (lf 53332555817045) (lf 140204310388927)) (node (lf 125905692565667) (lf 5033730115) (lf 1585320401323032608) (lf 3326241)) (node (lf 12684992683) (lf 120410282221763) (lf 8781695141208057757862) (lf 3391845)))) (node (node (node (node (lf 17716936713) (lf 3375481) (lf 17716936713) (lf 17716936713)) (lf 16040468655) (lf 15906513101) (lf 1117020816129425576)) (node (node (lf 1253401) (lf 123159530176596) (lf 1253401) (lf 1253401)) (lf 66524279021593) (lf 6376022087) (lf 206716307046456)) (node (lf 12819095707) (lf 16980091037) (lf 123709890977949) (lf 3187075)) (node (lf 11745435815) (lf 13758931139) (lf 15504023779) (lf 3506491))) (node (node (node (lf 1204243) (lf 3359103) (lf 1204243) (lf 1204243)) (lf 3557187619) (lf 14027448519) (lf 8389500973)) (node (node (lf 7969822186296669536392) (lf 1835104) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 136901614280873) (lf 16711884953) (lf 16846119099)) (node (lf 1008894837821505688) (lf 12819325103) (lf 9298167940976408625308) (lf 3326217)) (node (lf 97318121824421) (lf 15503843527) (lf 13134568224772871192612) (lf 3195211))) (node (node (node (lf 7748434236364146507923) (lf 139648178307096) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 31339638579221) (lf 123159329751244) (lf 69826438291503)) (node (node (lf 981871590655615122) (lf 138555109113976) (lf 981871590655615122) (lf 981871590655615122)) (lf 11584834533905444192282) (lf 122610245066907) (lf 1153060608667254972)) (node (lf 29139809902627) (lf 17248526513) (lf 140202833862863) (lf 3211543)) (node (lf 95669055742114) (lf 1044949476048404616) (lf 61029942616135) (lf 3391835))) (node (node (node (lf 99516339658901) (lf 125356405981236) (lf 99516339658901) (lf 99516339658901)) (lf 828761849185206420) (lf 1744981) (lf 2056403)) (node (lf 12684861589) (lf 68723570810909) (lf 51133398294605) (lf 9445881521099733975230)) (node (lf 125906229469349) (lf 6644359235) (lf 123709890896033) (lf 3408169)) (node (lf 15906250925) (lf 1679437) (lf 1908841) (lf 3359079)))) (node (node (node (node (lf 630813) (lf 3473785) (lf 630813) (lf 630813)) (lf 12819226791) (lf 8707854109071898132676) (lf 7315677227)) (node (node (lf 18143619751945) (lf 136353669906516) (lf 18143619751945) (lf 18143619751945)) (lf 12416622745) (lf 188021991850006) (lf 141303956185273)) (node (lf 14966841503) (lf 1564735) (lf 139103053766861) (lf 3260675)) (node (lf 127005338427555) (lf 125908377182403) (lf 15504007331) (lf 3277119))) (node (node (node (lf 5570207763) (lf 3473791) (lf 5570207763) (lf 5570207763)) (lf 11289668610479358230546) (lf 14966972619) (lf 139104127590573)) (node (node (lf 50031738724379) (lf 126459138850916) (lf 50031738724379) (lf 50031738724379)) (lf 16711622809) (lf 12765570287955625001034) (lf 208915598770236)) (node (lf 2886000675) (lf 140200551866527) (lf 6510338127) (lf 3260685)) (node (lf 128105521160359) (lf 15637995717) (lf 128108474425509) (lf 3375445))) (node (node (node (lf 46732801122323) (lf 119858042454056) (lf 46732801122323) (lf 46732801122323)) (lf 33538930286613) (lf 5704933443) (lf 139654017630382)) (node (lf 2214830101) (lf 9224227824150620029098) (lf 120410684874907) (lf 210015244632126)) (node (lf 55528357437477) (lf 855787295642878112) (lf 1144037465621479630) (lf 3162395)) (node (lf 3020251173) (lf 1663051) (lf 13208337187768711561254) (lf 3342685))) (node (node (node (lf 810733705035423890) (lf 138550545711156) (lf 810733705035423890) (lf 810733705035423890)) (lf 12819161239) (lf 1531274456545771540) (lf 1728691)) (node (lf 2214846487) (lf 12685107373) (lf 68725718605853) (lf 141304359002361)) (node (lf 1026919682362613922) (lf 15235326147) (lf 9445746397716005126304) (lf 3309873)) (node (lf 8707709976289488486564) (lf 5436448837) (lf 66527500738601) (lf 3309929))))) (node (node (node (node (node (lf 548899) (lf 3359091) (lf 548899) (lf 548899)) (lf 7449468971) (lf 7315628109) (lf 16712016103)) (node (node (lf 1677910035) (lf 125356808634426) (lf 1677910035) (lf 1677910035)) (lf 1107986675349635222) (lf 121510330785941) (lf 17114783975)) (node (lf 4228112407) (lf 139100906021045) (lf 68725987057693) (lf 17249067233)) (node (lf 56628003282983) (lf 8338874188302428700867) (lf 827491) (lf 3473717))) (node (node (node (lf 13691617436) (lf 3375485) (lf 13691617436) (lf 13691617436)) (lf 167129056133164) (lf 7449747535) (lf 1630362445313294378)) (node (node (lf 119307280507029) (lf 126458467762266) (lf 119307280507029) (lf 119307280507029)) (lf 12416524441) (lf 123709622493337) (lf 1121531562716496056)) (node (lf 1297089471455674396) (lf 1564859) (lf 139103322218701) (lf 3482023)) (node (lf 31338833174565) (lf 1026937276964839618) (lf 59930162520101) (lf 3195205))) (node (node (node (lf 10403094675) (lf 119856968712216) (lf 10403094675) (lf 10403094675)) (lf 1532083) (lf 8781650092566125297862) (lf 1135037413527748780)) (node (node (lf 87421711769747) (lf 1884262) (lf 87421711769747) (lf 87421711769747)) (lf 33539064487979) (lf 138003676373211) (lf 141304224653533)) (node (lf 15235063971) (lf 17248542909) (lf 8523604059) (lf 3260687)) (node (lf 8560118005452542083208) (lf 15638143173) (lf 1062977070778040516) (lf 3539285))) (node (node (node (lf 10182836931263069331474) (lf 136350717116456) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 11363464594523139899412) (lf 6107586627) (lf 679987)) (node (lf 10805813403) (lf 1548349) (lf 9224362949183415074970) (lf 141304358953183)) (node (lf 99517145063587) (lf 1153024871049330848) (lf 1585320401457348688) (lf 3211553)) (node (lf 7315365933) (lf 12175256455500821782594) (lf 131407143297191) (lf 3490145)))) (node (node (node (node (lf 1597603) (lf 3506547) (lf 1597603) (lf 1597603)) (lf 11879702699) (lf 15906480331) (lf 136904835899561)) (node (node (lf 10671562903) (lf 138550948364346) (lf 10671562903) (lf 10671562903)) (lf 31339638497305) (lf 972894631594852500) (lf 25233924200)) (node (lf 12819112095) (lf 12685058205) (lf 123709890978005) (lf 17249018081)) (node (lf 96218610196643) (lf 55531042086981) (lf 6913024035) (lf 3211577))) (node (node (node (lf 1695903) (lf 3473789) (lf 1695903) (lf 1695903)) (lf 97318457409704) (lf 7449731143) (lf 7315693645)) (node (node (lf 101715094446217) (lf 139652607492186) (lf 101715094446217) (lf 101715094446217)) (lf 12416622745) (lf 16711950553) (lf 16980598971)) (node (lf 10805813401) (lf 2089151) (lf 9298167940976811344076) (lf 3178761)) (node (lf 89464347826474012186542088) (lf 1468229558850871362) (lf 13134568226422340206660) (lf 3227975))) (node (node (node (lf 14161207443) (lf 1245208) (lf 14161207443) (lf 14161207443)) (lf 12550824083) (lf 123709085573325) (lf 8523735119)) (node (node (lf 120409073901723) (lf 2031736) (lf 120409073901723) (lf 120409073901723)) (lf 11584834534455804051498) (lf 121510733373595) (lf 1153060609606779068)) (node (lf 15235113123) (lf 17248542881) (lf 123710025195727) (lf 3227925)) (node (lf 102816082665643) (lf 15638143113) (lf 1062977070777794724) (lf 3473751))) (node (node (node (lf 99516339626131) (lf 116560312827956) (lf 99516339626131) (lf 99516339626131)) (lf 103915996881045) (lf 14295916691) (lf 2023635)) (node (lf 10805813397) (lf 68723570860077) (lf 53332555817037) (lf 140203773386943)) (node (lf 125906229436579) (lf 6644342851) (lf 123710025179297) (lf 3227941)) (node (lf 15906218155) (lf 120410416439491) (lf 9076843046387410583718) (lf 3424613)))) (node (node (node (node (lf 17717067785) (lf 3408249) (lf 17717067785) (lf 17717067785)) (lf 11745452199) (lf 14832738501) (lf 7449976907)) (node (node (lf 18143619768341) (lf 125358553464916) (lf 18143619768341) (lf 18143619768341)) (lf 1405189058262794264) (lf 6375923735) (lf 206716307046456)) (node (lf 14966579355) (lf 139100905971885) (lf 121510733455565) (lf 3195139)) (node (lf 127005338443943) (lf 14295802051) (lf 15369789635) (lf 3522875))) (node (node (node (lf 1543675923) (lf 3383707) (lf 1543675923) (lf 1543675923)) (lf 3557187603) (lf 14966989007) (lf 68726792429645)) (node (node (lf 7969822190145161576584) (lf 136354475212896) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 136901614280857) (lf 1117015867454554264) (lf 1144052860663316666)) (node (lf 1335331) (lf 12819325087) (lf 1826911) (lf 3178765)) (node (lf 92919941079177) (lf 127007486173379) (lf 13134568226422339960868) (lf 3178833))) (node (node (node (lf 1220629) (lf 98967321215016) (lf 1220629) (lf 1220629)) (lf 33538661834789) (lf 1728595) (lf 140203773452495)) (node (node (lf 1286173) (lf 139654620758136) (lf 1286173) (lf 1286173)) (lf 103916399648923) (lf 138003676356811) (lf 2089087)) (node (lf 55528088969251) (lf 17248526497) (lf 140202833862815) (lf 3227927)) (node (lf 102266259734699) (lf 1044953874094915720) (lf 61029808365639) (lf 3440987))) (node (node (node (lf 117108525703317) (lf 126455917625396) (lf 117108525703317) (lf 117108525703317)) (lf 846776247694688404) (lf 51132995624981) (lf 2056371)) (node (lf 14832345237) (lf 11658617006051033448476) (lf 68725718605909) (lf 9445881521099197104318)) (node (lf 125906229502117) (lf 6644392003) (lf 9445746397716005191888) (lf 3424553)) (node (lf 12684992677) (lf 5436448843) (lf 66527500755045) (lf 3408231)))) (node (node (node (node (lf 147339658756124) (lf 3506553) (lf 147339658756124) (lf 147339658756124)) (lf 16040452263) (lf 1695823) (lf 7449894987)) (node (node (lf 10330428900450345598996) (lf 138552693194836) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 16711622837) (lf 188022797156374) (lf 136904835801273)) (node (lf 8191210140627843104918) (lf 69823216705583) (lf 139103053766813) (lf 3326211)) (node (lf 15503515811) (lf 14295867589) (lf 1035953273856082082) (lf 3309887))) (node (node (node (lf 1812127763) (lf 3506559) (lf 1812127763) (lf 1812127763)) (lf 1482931) (lf 16040714443) (lf 138554371768524)) (node (node (lf 50031738740763) (lf 1867876) (lf 50031738740763) (lf 50031738740763)) (lf 136901614182553) (lf 12765570287955625000986) (lf 208915598639164)) (node (lf 6644129827) (lf 17114325167) (lf 8523620447) (lf 3326221)) (node (lf 128104984289445) (lf 14564335815) (lf 130307766132933) (lf 3391829))) (node (node (node (lf 29139004497941) (lf 123156577386536) (lf 29139004497941) (lf 29139004497941)) (lf 31339638464533) (lf 5704933395) (lf 131407076245678)) (node (lf 4093911069) (lf 9224227824150620029082) (lf 9224371956933029675210) (lf 210015244501054)) (node (lf 55528894308389) (lf 1153025970829459632) (lf 1008928926708908190) (lf 3195163)) (node (lf 4094009387) (lf 5167996995) (lf 13208364209366475784230) (lf 3318163))) (node (node (node (lf 954848893111279762) (lf 139650057355316) (lf 954848893111279762) (lf 954848893111279762)) (lf 16577257623) (lf 1531270608053633044) (lf 1126035161941164210)) (node (lf 4228128799) (lf 12685107357) (lf 53332555767885) (lf 141304359002337)) (node (lf 1026919682631049378) (lf 13624729795) (lf 9445746397715736690848) (lf 3277107)) (node (lf 1433647) (lf 6241787981) (lf 1621361843598311524) (lf 3391851))))) (node (node (node (node (node (lf 141841429446674) (lf 3391859) (lf 141841429446674) (lf 141841429446674)) (lf 4228243495) (lf 14027432139) (lf 136904835915945)) (node (node (lf 1252017190694215698) (lf 126456320278586) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 1107989974287171734) (lf 121510330671253) (lf 2089207)) (node (lf 6375858207) (lf 139100906021037) (lf 68725718556749) (lf 141304224751841)) (node (lf 56628003266595) (lf 1613893) (lf 6778806339) (lf 3506485))) (node (node (node (lf 647199) (lf 3391869) (lf 647199) (lf 647199)) (lf 11879702701) (lf 5302214727) (lf 1630363544824922154)) (node (node (lf 88520954929289) (lf 1785946) (lf 88520954929289) (lf 88520954929289)) (lf 16711622825) (lf 16711885013) (lf 1153058409375531192)) (node (lf 10805829785) (lf 17114325179) (lf 139103322218653) (lf 3514795)) (node (lf 57728185999397) (lf 1630279) (lf 55531981545509) (lf 3227973))) (node (node (node (lf 12013707411) (lf 123155503644696) (lf 12013707411) (lf 12013707411)) (lf 1466531) (lf 1712209) (lf 1957999)) (node (node (lf 120409073885339) (lf 136354877866086) (lf 120409073885339) (lf 120409073885339)) (lf 33539064487963) (lf 122610379350171) (lf 139104127525053)) (node (lf 11476983971) (lf 12819308705) (lf 69825364451407) (lf 3293455)) (node (lf 8560118009301034123400) (lf 14564237449) (lf 1062977070778040484) (lf 3359063))) (node (node (node (lf 10182981046451145187346) (lf 138549740404776) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 11363464596172608667668) (lf 6107586579) (lf 203416228479026)) (node (lf 10537361557) (lf 33539064504365) (lf 9224371956382669815962) (lf 141304358887647)) (node (lf 125905424130211) (lf 1597507) (lf 1585320401457348640) (lf 3277089)) (node (lf 11879686315) (lf 113813212455107) (lf 9076870068535266394310) (lf 3514795)))) (node (node (node (node (lf 13020446866) (lf 3539315) (lf 13020446866) (lf 13020446866)) (lf 11879702695) (lf 14027432133) (lf 15638241449)) (node (node (lf 10671546515) (lf 139650460008506) (lf 10671546515) (lf 10671546515)) (lf 66524279119913) (lf 990909030104334484) (lf 206716307046456)) (node (lf 14966595743) (lf 16980091061) (lf 123709890977997) (lf 1157564759124410592)) (node (lf 11342766243) (lf 1459212463857246274) (lf 811075) (lf 3359035))) (node (node (node (lf 1695919) (lf 3506557) (lf 1695919) (lf 1695919)) (lf 1466419) (lf 7449862223) (lf 7315693613)) (node (node (lf 119309428007061) (lf 125359358771296) (lf 119309428007061) (lf 119309428007061)) (lf 16711622837) (lf 15101272217) (lf 17114816731)) (node (lf 15100813469) (lf 17114325167) (lf 8265136760400524181660) (lf 3211529)) (node (lf 89464347826477860678582280) (lf 13893165251) (lf 13134568226422340206628) (lf 3342663))) (node (node (node (lf 12013756563) (lf 136349643374616) (lf 12013756563) (lf 12013756563)) (lf 1482805) (lf 15101206735) (lf 8523735087)) (node (node (lf 120409073868947) (lf 2064508) (lf 120409073868947) (lf 120409073868947)) (lf 11584834534455804051482) (lf 138003542139035) (lf 9445872513899808129212)) (node (lf 8338730055520019054755) (lf 17248526521) (lf 140202833862875) (lf 3277077)) (node (lf 102815948431523) (lf 1044953874766020804) (lf 1892455) (lf 3490135))) (node (node (node (lf 117108525670547) (lf 119858847760436) (lf 117108525670547) (lf 117108525670547)) (lf 846777897163571364) (lf 14698569923) (lf 2023603)) (node (lf 12684894365) (lf 68723570860061) (lf 68725987057755) (lf 9445881521099734106334)) (node (lf 99517413531813) (lf 5033746499) (lf 123710025113761) (lf 3227943)) (node (lf 11879686309) (lf 113263389532354) (lf 9076870068535266164902) (lf 3457381)))) (node (node (node (node (lf 11342651529) (lf 3424633) (lf 11342651529) (lf 11342651529)) (lf 12819226795) (lf 15906480325) (lf 7449976875)) (node (node (lf 18143619768329) (lf 126458065109076) (lf 18143619768329) (lf 18143619768329)) (lf 1515701) (lf 188022797254726) (lf 141303956300009)) (node (lf 12819095703) (lf 139100905971869) (lf 139103053766869) (lf 3219847)) (node (lf 15503532199) (lf 15369543875) (lf 15369789603) (lf 3277117))) (node (node (node (lf 1812111379) (lf 3408255) (lf 1812111379) (lf 1812111379)) (lf 3959840803) (lf 16040730831) (lf 68726792429613)) (node (node (lf 7969822190145161560200) (lf 138553498501216) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12416524441) (lf 1794139) (lf 2072701)) (node (lf 2885984291) (lf 17114325179) (lf 6510338139) (lf 3195149)) (node (lf 128104447402149) (lf 126457663250626) (lf 130307766132963) (lf 3211601))) (node (node (node (lf 29138736029715) (lf 102265856147496) (lf 29138736029715) (lf 29138736029715)) (lf 33538661834773) (lf 696403) (lf 140203773452463)) (node (node (lf 2214830107) (lf 139654889193596) (lf 2214830107) (lf 2214830107)) (lf 103916399583387) (lf 122610245001371) (lf 69826438225983)) (node (lf 55528894275619) (lf 17248493729) (lf 140202699612367) (lf 3277079)) (node (lf 102266259726498) (lf 1044953874766020744) (lf 13208364209916567371846) (lf 3490139))) (node (node (node (lf 117110136316053) (lf 1474612) (lf 117110136316053) (lf 117110136316053)) (lf 846777897163456660) (lf 46734814781461) (lf 1859795)) (node (lf 14832607389) (lf 11658900734477227884572) (lf 51133398294557) (lf 9445881518900173848766)) (node (lf 810742502202319010) (lf 13624713411) (lf 8302034753247350751392) (lf 3457321)) (node (lf 15906218149) (lf 5167996997) (lf 57731273498665) (lf 3424615)))) (node (node (node (node (lf 1417373) (lf 3539321) (lf 1417373) (lf 1417373)) (lf 16040583343) (lf 5436465227) (lf 6644391979)) (node (node (lf 10330428900450345582600) (lf 139652204838996) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 1515689) (lf 1540282755110715414) (lf 1153058410315186392)) (node (lf 1318945) (lf 69823216705567) (lf 123709890928845) (lf 3350935)) (node (lf 15503581351) (lf 15369609413) (lf 1876069) (lf 3350935))) (node (node (node (lf 3422740499) (lf 3539327) (lf 3422740499) (lf 3422740499)) (lf 12550840499) (lf 14966972615) (lf 138554371768492)) (node (node (lf 50031738707987) (lf 136354743648356) (lf 50031738707987) (lf 50031738707987)) (lf 1531963) (lf 12765570287405265141786) (lf 1711436585126035516)) (node (lf 11208532131) (lf 17114325151) (lf 6510338079) (lf 3162383)) (node (lf 128105521225897) (lf 15638143175) (lf 130307766132901) (lf 3424597))) (node (node (node (lf 46731190542357) (lf 125355600674856) (lf 46731190542357) (lf 46731190542357)) (lf 11363464596172608782372) (lf 745555) (lf 139654017433774)) (node (lf 4093878293) (lf 9224227824150619963546) (lf 8191345281055680184474) (lf 1720444884026638398)) (node (lf 55528894341157) (lf 1153025970829459616) (lf 1144037465621479582) (lf 3244315)) (node (lf 7315234859) (lf 6107537483) (lf 128108608643239) (lf 3375457))) (node (node (node (lf 954862087519248530) (lf 116560715481146) (lf 954862087519248530) (lf 954862087519248530)) (lf 855785096216887446) (lf 12544200348022960848916) (lf 17114800375)) (node (lf 6375612447) (lf 16980091067) (lf 68725987057749) (lf 17249067261)) (node (lf 1026919682631073957) (lf 14161600707) (lf 9445746396616225063072) (lf 3375413)) (node (lf 3288719399) (lf 7315529805) (lf 136904835916005) (lf 3457387))))))
set_option maxRecDepth 524288 in
private def p2458785 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x20643e584969567164c558c6890bcd2abe35486ee955b1a34555c7c308f12aa630085c4954f164c0b986030b911a5640a8694954b16142d747438e8600a237bc8170d191bd637a86690ded2a8e34e8362940f1a1c37f8a068fcb1f9c3f24aa1848a19f254fc39509192a761d883849537002c0678a589533129c3514a9785d61af254ac3370de12a4e4ee87de9523092c0e94a8f8d722a364f286d89517091416d4a8980e209d2543ca790cf92a160ae8924950705742d84933926600a2540c8390fef20643fb469f8c0a1a7a53fc06112c7258c23d4a7d854202d253dc061145a1a4a4f5c23d05b920161d389ea8e571cac402866694f30024005859c8f7b1f2441488068e431c843de4a7787020dec1e94a7585ca1af23e3c7c70e561f7c2b34a7393ba204a538c2a90d4529be22b847894db11c40684a6b85661a82534c45708f5280650085ae94cf242c2d74a658d0e19f2472c5f50cce23943494a638ce219a4530c19d0be1297e0ce85ec94bb1aac28886cc94b717cc1e94a5987de139a52bc59d0cf9295632485d694a714f436c46bf937a1afa528c6b10de1239e51d88e70fd928fe14e8a3e949f17d43464a4d8be61a32525c6490bb1292614b8364948f11843884a458c561afa521c4ff0d71290611e8274947f08f41374a3d8b0a18b41c685ac947718ac35d4a398d5a0b6a38ac8230e2923f647e8028946f189c31183f907c928d602e8260931301844c447358e6a0072474c97b0d21205e47488169467115c518c06108f51c4e14886908e231c4c3884a2f8c561ae2516c81d12b611ea515c32d06c528a60308260944f0f8c1ef88f88f6320843d84a2586ee10241d24a23827e09e41394a2188d2138250fc29f032e071a4afc31312bd2876209840f0b89286e0cd85e894330a7c1404a15942a285e29286390d9128564c286c90d96149c4af4a138dde1bcc198891a8c8b106401285270c89284620a83a4941b282431c863b1419283e2c985c8941b23fc0128a0b86261b32504c6c90d960c4447fc51d11fd281e19686a90de527ce15b89f2940b0c3c13847898766179a394c7890e521a3a501c3970b912806485868c93ff0c6c14147218e421f842b349fd902a1a324fdc35504dd27e641c89f78e461a324fac23d04e527ce09880b493e3005c05a49ef8a6e159a3e1c95510291c9e3e1868f0e4e20724f6c2b50d4520ce39588330dc127ae39587c7092d27a614586a093cf1ae44f2c94b1049278e30586a493c324dc24b49df90321f2a4eec8350f8d276e25986a28fe71fcc3f4479b80520c843a288010f3526963a888210ec5108e21189a4903f1abc37947298e52207a4ecc22906b51d2611f82f904dd1c7e014871f0e91275e18d89b293ab1a0c35149d388be14dc25e49d1853a1a924e7c0cf05c5273618786cc9397194436c477590321dd24e4c94b0fd1271e15389c58c221a924e1c3a10b892706343832d12d926fe4738782937b239c3df49bb8b06175a2edc5830bb526e62c585d8931b0c944c649b78e82193c01449b5832e17a24cfc245066e267a4d9c53d0db926c6386893d8d0624f24d7c6550ddd26b610d803093571f0c35e8727105d24064808832935315044d3c569134b109436c478190521e023f5c8290fd51d663f387588bbb19242ee49a38a3e26861ce84888e471c8c40b475b90421d6a4cfc6b105b9267632686da8ebb208c3ae499b848a0bfc16e43e787ce0e124ccc2450d0e1ac41418997869e0b724cac53d1327192436c4991892e10b436c498f860a0b724c6c2450505262e1d180249313115c23e47778d0608f414e82828e4b1c943bb49878c161a7a4c2c63b0049260e303898185721a824bfc14103a525f629a86d892f720544bcc829104d25de39088270d7925d615786a092e71ac419388f492e31aac270496f8a721b724b6c23d052e0a0a4b5c17304dd23ce1d888f292d3184435049678e521e224b1c9630f7925963c089638e42258640a869092bf0c44012495d847a0a64142495b8e4e1f0a4acc7090d45255e3e187e70f0d255641487bc92a70acc35249518fde1e124a7c17303852536409894b906a20ca4a4c4ef0d79251e419872b10261a423b7c8110edd2516384894385461a824a0c2cd0f1f1cac3c7493f8dfe1b2249ec2a30d4524ee2ff869e9273129c34f442f8756125c21785d6926f1f2c49ac819107124ce3a187ad90221eb2498c6490db524264848780925f08f4341829d050924b635486ff12570c3c365492984620bac12f47f3906a1fca493c415004924962c185ae92470c2c01249138816244a48dc4411235248632b84410061247e340867c923b161431586209237087c01849198b0a189a48bc40d03da009248ac1d105c5244e20686c8922319ec16a84e0921f073416f490d8b2e19f2485c7eb121320a440a47f990061fe2476c8ed000d241e02a847a920b033c27047ef8e4a1fba481c6cb0dc619f2480c72b0f7523fe28d802491fb1d0438bc01d0e2e1cda47dc71300b61c46388800691f3001c00e871110421cd247bc7c70e56204c34648f5847e0be416e48f38cf219bc47148f1875e23be1f6838491db00a438a88230e8123ae3a0802891d31ae4473c7231055239640288351025238e0cb85ec91c3059413948df80ee123246ec1730b91236e1d0848891b3233445e85f51189) (q (ReplayFast.packedGroup 6 0x1efc3a287d10fca11ec2c38589097a159c01b80d900c21c4405e8b678ec6048a5a8c23108b213ac0ae86dd0db20c7c18e8b51051a2d943f187e10f7e277c3a287d108f6125c2c38589097a00dc21688ec96cb116427585650ace108c39d87670246035c06d8b63897a11ec3df87d496a31b745b187e30fc21e0c3e88b51159d2d8e1188567023e0d7c1728acf16c31dfc5afc5850e552bd657a888310fe215c44288810bf613ac22c868d15f22054409881d12aa1f444ee894b0fca11ec25e84bb09321b742b2856701b600dc20fc1010182107c1058b5b8eba23aa57acaf516b6218a5aec4eb102a20744aa87d10fa61f9423d84bd0976161c2c48565006e107c4764b5b851e21b4438887310de17ec27584590d1a2be440a8813103a25543e889dd12961f9425e86dd017a0c745aa4af58d222054409881d12aa1f444ee894b0fca1b7436c831f063a2d541188af510ba217c42c885b08be125c27584bb09321f4c216847908f60dac01a8b598b1223b25aac86d10e221bc2758459092e11ec2b384bd093210b406d8037012a23ac3a5806495eb1a44409894b0db220543e8823115ea225445788a308be13ac3e9861d09752bd634888150f0208c4409894b0dba0c7418f881d0fca277440d87250bf6057412f82e505d20b9c1af835d023e088c0d5818104fe020c5aa8af496af117c24c4b5596a6228422c849896a7159c4d484fd11f92d4616184bc969b2d345a7c53d0a8a22825a6c8b90a6e22b25a5c8b509de22a25a4c435087e0f5a5a3c079061a09c25a2c8b909de22b25a1c8c30bf621a25a0c10f02652cfe1d185ca967b086410e814e9677066c2f84b39887e0eda525c58b14952cd659a862b11852cde08a80d0966b2cc44614b338b0a18ac2d64b318b0a16b2597c62b11792bbe01585608abf090433e455b8abe00b42ad4a9b8232024250ac39d07a1266e1ca83d0906b16642f34809901220d435c498f891a03d42444951848611b433e48358d760bac43884ef10dd20660048243103120a62f483bf0be1208e4df86ba90170504405482182ba24a240cc071102309cc13881f502f1202640486b8901f129c55c480d894e278a405c1e902ed202644184ef1101056e0ad8924900f17dc4a848018e1628523f3c6b315351f763448aee8faf1ab44c7479f864a266a00ec79f0039001e3cf80068ed71e7c3b547338f3e1cca014c7dd00511da63ee87688e77200439d471d90021c7238dc8010e351c6640887188edb20443b6475590221d523a6c8110e991cc640887308f67208c3d9474b90461d2a3ccc8210f311d4641087508e8b20643a247d39052201a3e8c8290fa51e4641487908f4320d43e847958f421e523e7c7e70fad1df63f387ce8ccf203c3334747901a199a3a2c8090ccd1cf6405866684771df411d40298e8e00a239dc7450051007639e801c8e731ce400e471d8e760072003c71d000d1c6e38d80068e331c640034b2d8be617e443181730742172433b85950b2e003c038848f0cf209d407b85cd03f210640124b2b8d2222d2481c6a912052a1e0278a8694b311c452c4a7b852229ea54dc4711535288e1238a2293330cdc4cc45dd8b161772594c6ad0d992b9e3008ae6930318344c04aef848e2bba05ac2bd01692c963448b2495e31a245784ad985422b624c7c23f131d2b0e3448ac2950b17dc54249838d02260a4cdc6ad1335244633a8910960b07a45824b098e122c22593c2af0e912b562048ad4964b09145784b2388960f42584c6ad1611200e220865e8fff200c3ff4b2181e214ba58fc017016d2c764a38a528f0720643c147fd90521ff258dc0e506bd2c4e3428a508e8319fc5284737962a1934014874110461cdc58986330c62007258cc3970709209e348882710291cfe39f8028962f07b40e94b158a0a0bcc35e4b138d761ae417982f10a060072588c5430db9017602e82f304c12c3e0708260961b151422f8496961713bc44847158e2a001a3d3c8110f4d1e9641187a496130bfc3654b07808a039c03f4b05828205f2581c01701612c060f481d295ff05240a382da816b005c25980b495fb13bc35c48279052209c35d4afb83d20b6a57cc53915792bde08480e502652bd624c8af388be22424b5c29f048a0be44b5463f873e171231ec63d004618fa543c051150d1eae41087aa95e3065c1404aef833a0a22576c021003e1902575c4690a2e1b345108ae989ba07e4074891300492b9e2c98287876617b213fc2870cde09fa4dac68913692b9641587e30a0a1af406e856694bf166c3448a5e95c708640e94ae18a5614a40124adf8a4a149c012453b8a7615a4210849695bb0d3c1a2828095b709cc13780f300f92b66195808d0505201e403866695af0cfc379495182ba2544542473f90421cfa4a8c95104bd2b561bb83ee95a7129c45447bd8cce1ef424b4ad1864e1be23abc029010e1d144008756959f08c412f4aaf8df619fc5574acd847a09c23dfc8190f7d2a863598aa08fdb20643f64acb8f9e1f9c41e86d895931c0c3514a838b0617dc5414ac780e209c2562c24901a12b0e2c98ac1847a19f255fc2b706b52966005804b14b11f3624b85d70ff21f324a6c94d0db12af64fc86d8926b199c36c893510112aee54086d8957318143524a1f8c12287a55bc9f710551f2e35c87cb10552ad64bd868e8f97) (ReplayFast.packedGroup 6 0x23545b9886896e308c422f87d3106e1d1c3be872b10261b7436c831b0c8e2dc44328a4f0d221a343de849910c20a2c2f983a701061a242f38b758cf20a0a5b8c47302ba08c422f87d3106e1b743a387cf0efa1cac3bf87df16e21ef25b9c28f0d212dc6161849896df08c442e88a1116a117c14788810d212b4e34182a315a61a8a34fc6810d3d2d7634184ec94e302fc47c44ed895629c2161c105063a1b64216873b0e7e1d3c3b384ed097a159c05d82c289db08c427884ed0e6a0b9c1328acf006a0a340334b5b8546203a161c2c302460a345674b59807a12fa499c31d0db210b449983ac81af1a0c1518a98812f025c18d832d01ad2d4629b88a296430a3c118845709d61a4440a8813103a25543e989dd13d31f9424b89db883e15924d2c9a5097922065ac881490d7162c45d40078722001c3d447518ea2021a20fc373084211ec23c805b07f62dc206bc41f01ad1f1611887d281af2d34441887f111e2214435888109d61b7406b8459107225543e889df14de29a425e84bb0716018c02d89da883f2d343e2889f112a224443686dd08be107a3e2cb4d08ae1f1445688a310de107c36e47c588ae1f144578873118613ac11886dd107220dc3df89df0e8a1f4423c8a69092e0dcc25d83f700b62dca3e2c4570f8a21f442a88710dba13ac41c8837107a1efc4ef87d10fca11e45348497093212ec2b3838d0716036c01a8b208f8b27a436e88b90f8a21a24f4c457083f2d7441b4097883e025c33f86f30d52227444688ab116e21ec43388c10a6e1f1204bcb4d012e220c43f888f110a21ac44084eb08b2035c4aa87d108f229a425e84bb0716018c02d89db0efa277441e87df0dba1b642b380fd0852082c5ad80c093b7125c24c89e902021f4c06082330e321d7a06bc87f1106220422c84eb0f921f8441b8497093215942b386dd0db2108407d820b0e3e1cec3dc876101ae12f43ea87bf08f20e3422440d781f600f406b80c0812f2d3404b887d10da2154438887310de13ac22c89db12aa1f4423c84bd09760e341c580bd017602fc59084970efa20f436e86d9063a0b2c21488eb0fa6162438a4b218fd627a43e982370e322d4439c85f70c5e056a4f4c5830b122d424edc86d16de21c204bc231169a025c44a889d1122117c5ac889108be2c8204bc231169a276c42f88af1186228c275845f012e25543e887d308f229a425e84bb06da018402d80bd07ee27a424b8b73884e2dc61c887a30f561c445b4c58d075927a63be89dd107a1f7c36e831d16c91dce18e8756812f117c27587730f921f8441b84990ace1b74041811f01f60c745b2868305460d8c14680970d4209fc11185f3030206ba4edc231169a276c22c8b6910ba13ac5b889550fa611e42c185a710c2255c340860513d12dc642e8b6f89d611643e487e10932159c041811f0d060a8c1b186a104fe0a0c107860516d7091c0d049d5857627525b4c459169a1f1445b8b5d16431f2424b8499074e020c34182a3050619e433d8675048e09240078b6912be1b34590835e96d3244c1c28417082a1b223e2c459046213ac5b487c90fc2125c24c85650ace108407d87c5051a269425e87d50f7e2dc43a249a581f602ec05f8123134a021a3e2c42102ba11645b785870b122dc43dd87c50f42259c25e84bb159e02ec05f83f516d52dc62c485870b0629a402d8af496df057422c82310e8a1d1c33387d512b6259c25e84bb14d22b3c05d83f500c20b9c5b6c1230e3a1d9a5b4c45916bb08c45acc5850fa52d462138af5875a001c3d749db969a22b4450885b11562bd4145828d108a1a0c4ed4af588ae05744ab87730f921f8441b849709321b7436c8083063e0c74216868305461c7c350827f0f7217cc0c081ab04460d8c1ae811f12be15a41f9844892af08c44aa87810fa6098c56785870b12018c02d82e70e221cd427e8843871a11e220fc41f10862d444694843883e210c5a8888c9087210c44a8859112221b444e828f08be08c435486910de6205434287d30b06225a421c84316a221ea421c231108611644ab88b710ba22bc354828f0de61a44342881515ea22c24abc459046213ac4ab88c110be1aa414786f30d221a1440a88bb16ab162c3e9495792ae219c5a8c6a916871a1c3794af58b061f4a4abc231051e17ec0ae8691155a20541c6838b12aa1e043e98a6904be1624031805b16d5210e451885b108617ec4fe4843914622ac35484570de61f4c34285831149107e5a68b43083e226c45a8865117e22a4445887909d611641188b69111608c4275815d16a20a2c150884f00c2098c4ab8a68883f2d0c5a68843110621fc42b888510d622042fd84eb08b21a3457c8815102620744aa87d113ba252c3f28a69097a12ec24c86dd0aca018c02d841e90872d0c5a68af505160a843488815102620744aa87d113ba252c3f286dd0db20c7c18e8b550462210c42e885f10b2216c22f8b5c90871b643c0895516da2254448884302ba117c24b82630fa610b402b858716b12db65b6806104c6057445788a309d629a25b6c84716ca21125a1cb4d11aa230c45c8869111e2d0c44f88ad10fa057422f868d09d60a3c1188815155a25543c087d10fa60e341c5847b04be12f42c4803701b22dae17388f895eb2bd444d88b510ca22fc454888b10f213ac22c823116a22da641c8837107a))) (q (q (ReplayFast.packedGroup 6 0x6a443481ab11aa0974146820887f312cc4c3420988ae082212ec8690462115c12e885300c21aac50688c302ba2d84131425d90d206ac5d588d4841321a43558a0d1412230c314815d174a161439587e90b5d06ae355828f0d2220544ab8b9a8353218c0d481ab173106a60d58231096e218c49984770d222054409881d0f021ff44a587e5173e276c567826300b601840d4831f063a0b0410085410dae1cfc1fc8734840309740918b52835308c434888150f02098c030805b13b62e7c409894b10361c943c886db0dba150c2a08201136e1cfc475872d0ef21d7406182d30276004c11281a884030804102820903520b4c061875f0e62004a23bcb8b06360c7c18e893308ee14f436c864d12662ea4118873f172e1dfc22b8b5e972f08c45cf89db159e098c39a82e500c20fcc42782a106be0d74096802503e628225c5c933136611de5d48231107220dc3f68783171611dc1314933896e05740a9815917521a4440a8781173e2e8c499831f063a19344dbc691102a25545cb49338d22204c4a586dd0a82150c36d88150f022e7c3c8895502a608c44998159170e26da499c933174e116c23c836d0fa52e9e38d87190ec21d0c0618ba697531aac50688be88ef198423b85b30c5228225d3c20505a52e8e34888150f022e7c409894b12aa1b6436d85430a820c745cbc73f0e8623ac39a8b87071224cc38c49578f021fac118815d0bf62e0c4ab493388ba016c4b1438988b60e2423c425d8ec61d9439f8b870447108c2b241ab835614f4118886304ba0a345d18a09172e088c3f489dd12961b7418f8457092e1cac2eac5d506e624ca12ec53d051a282436c88390fda0974111893d0d562834259884884bb05740ac825d13be1efc5348457092e140427e874508fa0dcc00e87a90721088e3148ba68357218c5d1853d172e218c0d586290d56088c36682e5159e1e143f789430be62a92111c8630356088c36e831b0d8e0a8c1ae81f311fd088e314823110721fb43c18ba883571aac36586c905ca13a456787850efe1e1c39289dd12961f9436e831b0546250c2f98567023e0d8c11181ab030209fc0418ba0975712cc49e4ba984c601845d3cba51549282e355851d141528263558a08974b17dc42688c509661a7a5d1c15d172f1aac5cb4ba188ae12625cfc23105d2018c1304b91812e2e444674b7f84c2036416743f987f2163c5bf43f98c460fe43134b9d8742123a5cdca0d11852e465c8889890df1614327886e97330a3c4664b97941a22f2394c15d0bf61ca456745b582ba16d25c8c6ab0a2e1b343648469057e244e574831312be244c20b84e51722123a5cac7230d212ba635586cd0d922ba42704b9388762b52575c6ab0a2e1b3436481f908d22bac5c780f3004a244c2728b91808a2cda5c7c4690a2e2e36253848a96ff164438a8b7f11d522062fd88810d1d2e2e0ae8956971316443884b878a0213f438b4b85851e276e11889da9707098c33084770b612e061b6839096ff0c745bec64f0db52dee22d845d0e212de6030884088cf119c38c4b65863e1b72590c58f08ca1f4a558c94d0d1d27a62e485c503ee05da4edc2e702b2097a402c6d90c3b19244624097812e1874402487d88ae20e441e87bf13be27a43a248058b3e2d345ad880511aa22e4434889f115a2c8443e480590ee2d345ad8b6504622ac422f880510ba22d414789351656276c4584ab18462224442d88a908ae0a3c49a8691114a276e409859313ba252c24b86d9074e191c55848058462167c22f89db126a20124edc45f107220f43df89df0e461d143f2849716f21a4414789db10b1201622f88c50b26233436c864710c61a2414786910bce20144094b6590ee229c45982310be6167c22f8b7b126a2d925bdc45f107220f43df89df0e461d143f284970d1a2de644d89db89d6276a5b2c2310be61b7418f831d0c02117c4638b790d1a13ac40e8a7b0fca2d925bcc891112e117c49a4b7188fa098c1c38151141d187604b861d0c161a0c49c4b5b8c16250e3418942926b162c324893495eb20dc36c4ab38b2617fc34085e68c3b025c43b8b4d0c3a2354456845f046221a41478691102a1f4c40989dd092e0dcc2c0858b0b22232c559868911960e9c2f385ed043a197c20e843d16b62bd40198b6f833a003a559c58b0c02232a30ec863169a2acc30e88390e462dcc33085810b16163c2c888c71072277c24b86010d120e9c4638a5f074e231c2f685e7043a197c20e843d16b6003c0198af496b711ac1cd83848c3b2d6c3e888a70dba0c7418f86d90cc2163c2c8861d0c9a12fc3a180bf0e310b0e14786dd063a0c7c36c86610d22204c40e89dd0fca125c24c8373085a0b0a559c23116de219442d845f0f7a1f4c1d38815106e1a3436c85f30ba6191c559886096df08c45ad87d308be229a5adc81516e623325acc5931385025e04b88bc90ab1a045ad42c38e860b0c0a987190c3a2d6204bc55b057e025c06b885490df16bc475862d0e2d21565a68b6f10fa2154438887910de17ec22f85850d1a2be440a88130fa21f4c4ee894b046e08e424b84990dba10b4082831d05961d0c25f836f0e312dbe5a6823116de16145b888ad10b622a40ae828f0bf62dcc40a88130fd61e044a585af04be1b7436c864d0c5a18bc1748b77863e0c7447e4b718462117c395881316e2) (ReplayFast.packedGroup 6 0x1c7439c875b0e9e00f403380c304ca04040a9849d09320dc438c4505962a20ac41287830f1e2dfa211cb15137e017201ac2310f15004e09e80970026216401a80d710c90db641787e50acd00d61b6828b052214f418e831f06361adc15f80351056209441789df12961f9436c84250a06141421189a9085a048c24e84970ec6118c3a84423863a0c7c1eec73b0e3e1d9c3dc8123010f11242b440358a7a08c41758a97162a1aec28187370db220e441e878313be1f94043874b0e2e078c01a40878ea61d944758123010d0db618e831f0d2220544098979129614f41b64013827a004c06b8898806b0994033803508c61262043c5690a76108423180870939004e04b82bf027a004c147889b051a213c29e828b063a0c7c18d823105d61adc3b4878308462094417894b0fca109427484a9051e226c23483dd02ba099402a848a88471da44ef87830a7a0c7418f823105d62a5c58a86bb09d2140c21187df12961d7a211c28d051e213c44d84a9084517f60ac826488470a341ee815d0c6e099438b871d0eca23ac3a7812300ce118c29d43dd851e226c23488db117d004e00985fc844b1a0c4064013896e1da4009809b85d608c43c1826100ae017456781531042276c3ba868b063a0c7c112882d104a20bc3ff894b0fca0f7436c809b035f1cd4326873e81371b6418e831f0a06088c2b3802901361dc43bd87fb035d0f7618e831f0a821b5c3a188eb0e321c5c1ee86310b1e1882112c2eb04621e0c130805700ba276c18e831f152e1aec28184770e6a1d5439f8541044a0b443ca883f06d9089630d84610e89004e3c182eb0462098434584b70f2620bc3f289130f2620bc3f2882512961e0c4ed831d063e004c0c5c5410446108c2818b6d0ad1004e1758783159e054c410823104c2276c3ba873b00521d0c3a787710ef61fec398806700761d142c582250026062a3c9c2eb0f0608c413089db063a0c7c54b8b150d76140c23b87350e2e1c743b2874f0246019c01d873f0e8a150430d82d10f261e543f2883f134d1da641587688ebf1d7c36c49e1905625022fec9e110561e0c41787e5104a252c39187750bf92cae1d085cc936f0e8424645fd85d608c413085fd1227141406d89128bfb1a441758acf02a62084118826113b617f427489b68bfb0c7418f82230e7600a43b387710ef61fec29e85670db2048c04d81af8c9208940c5c5fd031606ba4f0ca9709d21da43c18723136f08c4175826100aa2084348889b117e11a45ce499184c201545ce494190722a5c2818b15063a0c7c4ed871711d615041b64203863a0c7c10147699072294c3afc31d063e1cda3aacacf13b615ae0a988f8807b118c01e849884071a4440a878113b61c5c4758541040514fe1cd848888ef08c44ed82610e3a00dc3b080c286db1cdc36c420390721f8c3b2820311d50c8e4b28b848407108c0918568827b12dc118809705d611dc45c886909fe2a5c4158825105e1efc4ef878f0fca1e1c146845714de29a422e874506da018c10182cf059a04f438c875f018614fc07c85668407080c08380fd0acd080e534806314de0db422e845704620c8c10182d101861d7c3ad87550e321d8c04385890246126c20f856a86470c8c3ce87690052048c29d478789fe2a5c41587230f061efc11882eb0d222b3c41088d502a2230c22b8a6f0e8a0e1c2c0860b0b9111de04b84770f0e22ca2a4c23105d61cec39f87610a922a5c35d85070a121cd43c5c9db03be25043bf4549846220ac41287830f1e15241674617859a185c36d478789fe2a5c412894b0dba15042a186db05d608c43c782cd040a0b3c41587830f7e12dc22e873b11d61d84061806304ca11ec09b81aa8ef3018c132454984622e7c130805b0185117622e805b08f511de04b831f063a1de43c5885d0f0e0a3422b884704620bac23b88af02ba28ec415878313be1d1413285890b0e016c38a875311d6021c2a484988f0f08c41758991108e0184130877f0f0e259c4ad88310d7618a422b872b08fa16041c385a3115e182c2e2499190ba0bac23b88af10421dfc4b389dd129620c454b86bb0a0e142431b87350e7e115c4c3c5491321255e2a489e113951e2e18e831f05d613fc54b882b104a20bc3df878312961f944ab89870d16088c39f878b14660a524c3c23104c201845d5884092af0e2414684ff152e20bc3f28825129620ac3c1831d063e08c4175822317561cfc3b18b5b1092057413280630246244e29e85668ef30c7418f831b0d6e0afc489885d10ca13fc54b882b104a20bc391894b0fca1a44389828b0ef1244e48988b5051e2cac499c28f04620bac40a881312f21e0454b86bb170a2b3c5cf8261080a054c02d84750e721c642c7872a92270c7418f831b0d6e0afc27f8a97104a20bc4a587e507120a2c14687798a7a10962b386d90aca047c212835f06c61cfc0f8876306320354091438989fe2a5c41787e5104a252c41587830f7e0c7418f823105d62b3c5cf89db04c2054c02d83890447150411143898e7e0e244754097812e21da3b9c6ab0a2e1b24366846912251d7634085f08e5b1aac50644778d060fe222dc64d0db1016639f88eb170e01640d5896280b3017c02c83898e6a0e2438a425d8b12161c38a42098a7a2e8204bc8b3012e233a0d5c45b08ba1c520d4c31f0ee5025e5c880970462)) (q (ReplayFast.packedGroup 6 0x20dc3c189790f22098454b80270d76015c281831f08ee0b4430d87d308c21d5236bc05900021b74118828d084617f634182a3094e203c4f182eb0462231445e89cb100e06a431a86370e2d16a615d858f8d06156a2b4c457092d156e2598ab886e70dcc1d6454987b217141ea84130a7710cc229450b8d02203a173c23105ce17f2000c00100b2141638488ce8407080c26e41238e7e1d8c3da81230036112209ec4ff027913c623882490cf90b0e27882c280b301644668863093f20e43918b7280b30164459445b8b1e1f4a161c0bb0979016646680590e1e0002160c6491191016602c886284070454272405980b214f416182c104051096091873b0ecd0e2656a84e484071b74147831d063e2dcc40a881d0e461e043f283890406116c39d876702460dd62b483fd0acd0b06160855a8647067c2f842c18dba1b6432681a90a2e1aac234828f0e2620543c08323102627743fe87eb03b6024c18f8231084a0e84247805507ea098413184e505ca0b040a983db0da20dd431484990cc218921bac0850e2a11843e98373092d0b0e147853d00b211cc1188375114e1a4422f88150fa61e043e882c2893b0664140437588d21aac28b84dd14420dd436e809307ea123c20483770e260a3c40a878106461fac0ed831f0db20e84212841d07dd109621288bd02ba21ba212c5fb11790fd6073804500f50dd615f884d09520dd21c4c6dd063a0c7c11882e90402036c130437588d21aac28b84890916288426e837181ce0114068820586ee102401683ee840308c41b840599166081429e88630402226446686dd063a0c7c36c864d00b10806100889886e30ba458742018a02233436e831d063e076c1004205840a14f443188990dba0c7418f88cd0e26016440e87e504450c8e11882e914690166030828d04621c4c0ed881512aa1e04131815300b10816431853d1132233436e831d063e076c102820196e620743f28200840b0a3c3488909173d076e147832283530c7c18e88ea82b718dc0ad40d785261a42000c00110ed025e36e831d063e1af435c856504460bb41ff88fc807b12a446d4001812e000401e80d6820302542b340d790d2035c44f810110d22d1454b882b0e461e0c41088c30d222d6c46a40d7968a2a5c41787e5104a1e8441588ad117208c43c38459051a1d145a684bb097a02ec05f80bd06ea159c0918b890ec500f600082bf012e1adc01e80d710ba216c2778539059e2a5c18d831f063a20ac412882f0f7e277c4a587e5035221640ed886516ba21042b3809916ad076e42e885b0a720a2c1488424835314e414584591462109206bc03d0002025c147828d01ae076c45088b5108e2d745a688930dba13d40d441df92f22a5a0edc2cf115208145a6808703bd06a64f28a9681af22cc01e828d0516000404b81db01ae06a2102cb5d108906a601e828f051a025c000853d063a0c7c11888a916962a5c415882513be1e844a586d908be1d1425d84bd08520dd405f88eb0e8606a438a87ad16d2127a0edc31d063e0c6c15f86b7010e2a5c412882f12961f945a68424810f13fc585403d800208c404b82eb010e217442d84ef0a720b3c54b831f063a20ac412882f0f06277c39187a112961f9456782610db21a44432803d10b22d744208567012a2d5a01ec45900b61d1425d81390079021e04388b281370e8450740878002025c04d8087059e009a04dc1db040a1a2c04d896710622a5c2778ad28137076c102831d063e08c41758acf13b609840a9809b09de14e454b8825105e1e844a587e507122a5c41787e5104a252c06dc2230ace1cfc06d8b66813727845ae809b1089081618e831f063608c417586b7057e08142778a971056209441787830e461e844a587e5159e276c13081530d220dc41c4c42300ae14e4111856511d61c5c38a83f508ca12ea1b8c539109e0a842124205915223a44b28b951281076e11882eb03b60b3c44884ff152e20943c7894b059a1b6c36e899d040a150c2a442cf89de14e40efca9713ca1b720edc389113104f64748a96807b10a41ba88ec800304f40008869113e00f4080c28f051a23545ae8852807b04f4000889f08d221a4118809705d600f446a810110561e0c13088211186015444f84a7136d040644f886908d200f446a82eb152e04043c287ef113e129c2748489070e236c34f88c31506232a080c4e90462098402a8b8c807b23a454b84e912ca0bac44f8729118608c44c84001827a12dc04b800110ba224c01e828f051a22d45ae8846807b224c01e80d7116903e6285871d0fb100f647482eb04622a5c35d801301c200d64b282608027101428587db0c660072000c13d0462025c1758013006a216401e828b0a7a1b7441c88370f061c8c4bc8791152e2c5435d82cf059a140c0ef87390e9a1db400088650d062a62000c2910d1a077c000806704ca04dc07c4001800200dc13280f98b52058201ec23105d603e429e86dd107220dc3c189790f222b3c54b82cd03b604dc28187390eda28ec0b0403584620bac01a828d0a7a1b7441c88370f06277c3c882cf059a25e411882eb152e2c5435d850303be12dc01e4035896e021c013c0f904620bac54b86bb0a0600d429e86dd107220dc41e87830f221f9401382ce81f308c41758504810f20944a589b2804f1c5c23b87b7004e03e4043403d8e6a) (ReplayFast.packedGroup 6 0x86e142821b05052f6e005807c97a709cc13780f317a52f6611f826f17af0c04181802497ab09042cb827304de171c2e480f3082e2f4e0fc8024885b14f436c8497085a0eb24a9c60712a51cee334866f05ba0b8c07b81eb00491c6600c83d288cf165c2e54465883203dc012442988ca119a12ec4dd09be1acc08480e501a103663e884bb0ebe1b742148103006e0364105873b0e8623ac3b0871904ba030411b87d28f330bac17883210f321cd25e8c6ff0d52195c5e7c32f0de12f2e34485e91796179a5e6c3b1001d2f2e1d88b6e8ff711a43fd8a209793013454d4b998cf619b45cc437f87b20dfc1ea4bc781e601ea024c27300922b6a0d2c36903492f1607b80eb05bd2f0e2a286d8978312a403d49bf937e1a325dfc0e901a12ef6187834701e203b43668bbb8cea09c25dcc54512992ede0768360976b03c40994bb384e209d41598178976314f42b24b25853e0c945924baf82ae08cc1314bad853e09fa34fc4ad0d3d1f0e3e1847c8ec71c343b1415382a624a25d4c11101212e9e22f8537092d2e9604882829747083c1b14b9b8e1e0d7a5cac45f17292e661408285065602425cbc3a7088e0f4a5cac545093127fe04189fe9723151436e4b8d92f228ea5c5c45f0a6e126240fc687065a207a5c4c4ff14dd2e1e34187030d412e061968af081ff13fc35e40fd81fa03fc36e4b7f887a0fba5b6c28916d30a840484b678056024210dc21b03412d8610e81a096bf1a1c1968a5096bb04ac2bb4b598c1e17325a9c4f50d792c4622c84f508f52c3e19c82da961713fc54b4ad38856175a2b5c1590ad52ae635686d0954b181c3524a998e1a2a0e25686a694cf100435c4a358d22126e539849a8b571d1c33387d312b6259c40a847d04c616ac3494a318a2e28a6234848e8f2f14e436e84bd063602e416e42f785ee1c743cb434184e60d0413a49e188520f961b583e493b719b433986ee85eb1c743cb82f4905f00ac41749bf8e56204a4d3c2e5104d267617c82da9323084c1164985863e2c422a3c2910a8d0ff61fd83fd14dd259607180df14d1250611482209277153c37949338e161b32493c193065209fa40bc8170d21244e4bc85a30d7123ee2fd88fa8b4725543e985a308f123ee147815d0b0a23ea484c5fb02ba23ee533868e90df047c05848478af61a642bb482390460982420c70d107f18444a148318c0a1c24350453b87aa14ec1ec482f805a1972407c3270e061bca406c38d071623e2403c72b10491fee21d84e482bf057c55247db80ee09c21bfc37f08660eda3ecc3a9075623b23dcc315062e00923dbc6cb0d920c5418b89268f6b11642758a308f4b0b740f582e28f2b05cc2e347938d621e3e19b82da8f170bc431b86ba8f0f162411987d28f0b0a7414047838e2e1de23bdc2ad0e911de6215810711d5015e02b823504c11dd6245848d01ee262a3b8cb4712451da62df85c108351d9e2fd868e8ec7128c49e475f88b212f23aac13105061d4e021807a8ea317cc55846178026218a2a3c0610e26242413041398272058224fca730d21004e00085fd0025080638684ec83b707c41164013893e00043a882eb0462158c4668b7303b6205440989790f22252c35d8617102a25e454b82eb0d7610143c0828f04022ddc2a3893300251d4624f82eb119a0a3c5b981db102a204c4bc878112962a5c35d86dd0db20804202864d16ed1d36391868e8e9711a4286848a8e7f1a0449d47318a4e1b32394ca4b1189127e24f86cf800217f638685d5895a24f224fc49f10c5163631c8984893f1634000849f119a233c1478231057e15142fe88a70a221aac3b98a0d113222f40ae85fb0e522dcc17288150d9e1fac3c087d30c52161c2c485b5071a175224fc58d093d1b5e00e87b8817f12fc25d80bf017613cc47c42e984620ba43bc45d58462276c5cf826311f61cd224fc8cd119e175424f86dc8bab175440a8b728bab0c7c11882bf16e6204c4ee894b0db217f424b85d50fa517f622b845f11321dcc453458d80021c2c467455b85de1af224ec247093911fe36c8101907220f43df89df0fca29a40808ba088ef0bb435d41838b1a060c2ec4001800221da211c60116b10db61b68a9685cf116423c400180022342167c055091d009e23485170915000600088b2803712cc4f1400190c60004013801b0a7a1b7441b828d92f20b3a0c5c60b0b8d054e4df8a9681b70a34514401b8a7a108c167882f0fca20944a5882b0f060c7418f801b05ce069c06d401b859e20bc3f28825129608c4175882b0f06069c44c818b0036018c132815302ba11dc11181a888ef1efc3d281ab0e8a2e0423f418b863a0c7c0c584250acd108e1758231051a0b3c415878304c2018444c42cf952e069e27f8898834b118424b40278a7a009a02cc6830d49009e02c8001004e069442688a7057613bc54b8825129611da0d2c231051a108c45384ef059e2a5c412894b0bf9009e02c800105d611a4013855b107220dc3c187f712f22a5c2748231109a12ac15d848b00aa098413281a7034a057445e868314961a942ff88c48ab70a8c42684778d0612ac35285f30dba0c7418f84730462156c4f188c5117a272c0ae858303521cfc3d2847710561fb43a28a850b62118431a838e88ef0bac54b8b150d76140c31b8734804f12dc00082eb04620a3421186d71072)))) (q (q (q (ReplayFast.packedGroup 6 0x5cc15582768e631c2c39888008c97061432585d89a5708a419483629a5323fc188851d0a221e7c19280cd06ba0d841508132871311a43fd8388806b123c02a8034880f0e4c1e9840707093376012892319b931fe0b28c7e9a4f005c25780b69a37128468d4d258cfa348e1208243001d34860b7827694e3164c30185e8817702ec5384d1f944a0f4a68ec593197d346e2c9860119091d6e123800e81831d6c0604d19927e1b34189858c9a2f08541444d15872a1222689c33d1a230cfc018498f891a263c03d48f38c1223ca687c2a51a153436354867c995719546554d0b867e023413f4bfb8b262fea684c29f19b5341e19282dc9a0b2d041b04d038cb2300a0eac22b03a934061958cff865200c267ec76d0e7133ee11e829915e133e611e829919b533de2ca879499eb03d403e4cf3847a0a646314cf18b3616640074cef95b601f400f817899db25e457e4ceb83de08b2674c16d04e5339e0cf833d0501339632a86570061338e139827110221da44914ce1866e1ac437c47bd88ae1ef2548c20f04591b0e20c86c30e122a441b0835d01e20aec01281ed05be0b6c57b8109049a14440694a9188321b0c0f9802501d62f1416e820d1521337e150898c8937115c24d868c99bb01cc1384cdb832e1a241424923861a248a66cc0750049335e2378cd588e2003a669c611094e0a9c3524cd19732333e0c7800e999b1b2c36485290f7104a6344833d033e2ec433a8280823b04a419f808d0239332e187866f0cd209bc36589cd03ee1064320416782ce172255dc6491576292a3a2c16d0b950b1641c88370ffa1d1416286229993186425d4cc780320f42661c6570de12cfe6618315062e2cfa661c67b0ce609d466184850b1a1b42662c3330061330e33d807904e9330637c86010cb90bf617e82fb004932fe3008788997b1b4465dc309060e009259fc677004a163459f4cb98ce619b433b86550df210fc2f84cb7864a0a0265ac1cf05b532ce659885f0bf222ea659c5f50bf62182658c8c10bf6219a657c8b509d622a2656c1e505e932ae1d985ea9953160c2fa85ac994f146428a8024994b19ec235846d04e605940074bf18b0a2fc2651c5950b2e003a650c1f704e9327e21f844314c532762ab8c9b8ab200c264cc6f10c5e0a2264bcae10c851e560b987950b92325620b8bd2992719ac3368c849923251c5c847718ee21f6a647c1f903ee09da646c68d103a1f94409894b102a25e429e845709fe294c58a856714f6088c36e80fd04161092645c4ff145d322630283d3079e12cc00c46598d120a142f686590bd1321e07588a095031ac419c82db04321be2291c51f0a46009236fc6df15023072642c3a111b617142e4898f083207dc0124aa58d022a92564c67f1591320e00580909763195c37c48a18222228241ec11b18f1112627f853d08ae20e441b883d0f7e277c4bc87e514de29a424b86b90d7a2ec41c680df075618dc2244c818326286263fc1910389250609f894102fd31f60fa82da98f7067c2f44c798a9a00c263bc5370ac931d622b8c73900e1ae2638c4e709ba03ac0684c6f86fa0eda636c01f0a65228602580d0810f021c44984f5114131ae20583ee98d3074416d4c678862101c2294c65944a139c26e80eb082a14ca631c1930501318608c862e98bf087c32e465b87aa0f5c20783a48cb3045c48d41c9802e0722317c21d0061107e330841e8027068c00946178daa185a0afc62f02bd17be07380248bd717bc2f545318cb200bc32d452d8a5a008429840bf88b202fa3ccc2f30f31004e36a80128c2f093c30b4909851e242252ac58b14a9056e2fb815a9677166c59d4bdf8d5a2f7a493c29f124d1e4e122879298bb0f5421983d898b710fc30285e68f131e240184ba980962ea262cc89d0412235a62bc683188d315617f8b2898a71b7418d896c98a30a5c1968280989f00240b68ada989b1a1c12283370501312e004807a927f1aa449f4c498d0619f240bc4ff102d208e1758822988f0aa400d45418a82272a622c077056209ca621c2eb0d753106155826e987f1a14358867c987b1a1433e4c3b8c0217a2276c67f0e0613b261cc2bd138920b63f7882d145d30de25989ec986b05040bc4c33860a1b42618c2e5185f2adc35d4c2d831e0a024b4c2a712d130ae35486ff139930a61968a1895731f4c3e4479d85fe2ae2190c79d0641309e32986db040e3072612c1511401308e156823d0fb53086005807a983f1c2449e48318d020a8c41847cb8a7a115c27f87ca983b160c2ec4c1b847a1e1260cc62b0b0a28ec2d78c1785ca05441374c15827e05e2609c83913be2e82608c6dd181f041424c4c0d88ae2ab2605c5090d793026257857696d70a0c5b5827e980f015405846a18bfe1a82489c91307213016343832d0de5300e14f8af0930f27744a58986980311c406786b309c12ffe0b6827497fb01f413a4bfb8c06238a5fcc3790cf92fde139804315b52fd61c083b683770a240dd828297e71a3448585b097e318ac2d74bef8cf219ac14f82828daf12ec30a86d888931b5c2244bed82960a025f5c7090d912fa627a86b897cf033c272471b864a0b6a11dc71b047517be33585ee97cb1a2433e4be380ee122a4bfc325052e007c5f080e701da0b641ad820d12fe09ba5f0c29704e12f7e182823f05b52f7623d82530d21) (ReplayFast.packedGroup 6 0x143418d83870be6272444486090002248c6ca8acc9b1b091c124800e9b0b23346b8c9fd1adf35f46af4d45805a044c56a84e6983f07545128a11001611bc1e28d451ae21aac2738c1f1ade14d46c7495b912a303445f47f18fe21fbc4ad881b0d1a29bc44d4d7183aa284451284e906360e1c2f98d711b0a046c19480311b1a18144678d7d1aad36161c381d5144a0eec1e18a111ae213a42f983291b3e18146c288ce9b3f35c427485f31af60c6c2f98d7d0d7220ac41287ed1296360436d8647088a0cac01849f993f21b6a6c2cd7d0636355e4358d569af7227460688d29aaf1ae441588250fda252c6c085ad1aad35c60058d4508de1abc2738d6f8aae344a6afc9790d72233a6a2c0eb0226034269dcbd704e934de2348d3b09c1075619281d497cf1acc4828d5b09b90d1e359847117cd07560ea86ab1abd07561a383a103a92a26491883d84862a220d3c1a70d79075619683470b820e1c2f9832903aa19b433786690d0634dc307839f1aca20f269bcd7b0b8213746ce8d6e83ab0d1c305832d0be634dc0ea483d907a3512432c88b11aa35c44324d378a6a36125f5c4570f8507560ea8cd7065a35ec1a385c10b7207545f586751b3a183c1c385f31a8a0f141e18d369adf0e1c2f98ad508620f143078d6e9b3b359414b840913ea35cc26f4d9b911a235c433801310f53666491827497d719f427084dd009e356a1a3c34717d61acc0ea8389019e365e1ca800e9ab70ddc0074beb868e35ec5f586ab071235cc1e2802697d70d1c0ea8beb078a365c6bd853508d20c6c1c38d5b0d060a8c2458d73071219d430283950c2236640074d5b8be6356a6cbcd97078a35ec6c98ad5086234da6cbcd7b06360e1c2f98d9713920a8c1e2868308d2364c2458377001e18441248d998086086a4e4c9c91ab227e46ba4d979af622246cb83c51b25365e1bb800f0c12365440c80009b2b0a5c66c4d9388d2137c6b9848a9b230a5c4084d5b9ab21b7441c87ed0e461a346ad48239112208c43b4d7b805a35ea69dcd731a75351e025809097d70d1c3578389022635cc2348d3a95431a0c5504347864a0d1a40bc6970cf90d1e51281d506520d1c6a3881719ae137429a8beb1b1f17cc6c24d89847a28126c2c31b1b11205e5128c9f102d351e5128c9f07860c6c1c385f31a8e36146b9803119ae13742a68d8d0546184466c823d19c536165128cd709c90d1e35583469a8f289440bc03109b3155c66b84dc868f0ca41e183bb144a1abc6a3811309b20f141e48031088a0d1c3028530868f19cc26c86690d5e044c33a85310bc218241a38285009609746c2434785160d1c14b88cf119a0004597887f102e220a6a3c329144a0c6c1c385f309be046c6c783c50c0a351c0184d8f8d5e046c18d83870be600c46c6c5350a9a356436e8839106e1c8c4bc868d113622fc4698c8b1169362e5df86d09b13234436e88390e46361e34688cc868f0d241a34d73808a35ca6c2c04b012235cc05b4347868e15fa6c1cb2f0d75360659a88d69aff09742bb4cff82d207ea0eac1d519fe35ee08d81131af51f0633887c09afb2cbc46748738d76221417588729af72b5426f4d7983a2053a6bbc339067600c26bacd4b0db935c600988789393272446a4c9f8236044c26fc4df0ce6138a3e0c675029d075619287c11ae20f141e483bb07420e740168469001207543fd8d7309150756234802f005a00242458d73193e11a42458d750cd219c40ea86130ec63366000888883ab091c004818f053e0a140ea816319b202426bac2471aca01e40b48024993f19a43388a61193e10f426f4d7381ce03420eac14f03aa07026b8c7c108d20c9401680090d5e1fec06880e71a770f1424541498d0a17c40a4867c8f830c941c385f30f82165c2e08d3b07d210c421d818b078a183c19682471aca359c6b7cd371a8935b638285748f871f0c3464d6b88ae22626b4c89910ee26244264d3b8f8217042cb818b064a1f0419682470b820e1c2f98d3b0a9a183c1cf8d651a8a359e355895f0da135166a280011ac135964918d63852e09ba6b0c45710fd34ee300853107760f0c22247c1864a00b4006800906360e1c2f983a5144a00841e280d11aba34ec3028d4709c614d42a6893d10d61c243e04d479aba19cc355893d09be21ac38685350f83233c59787c11a8e1b7441c88370fda25e42d686b91a6734cc44a4d3b864a00b45128009001a0e9401080d106360e1c2f98d3b09c613942a684551a8a357e36883450d9134ee6ae86731a76327c26f4d5d8d5e155c2714d3b8ce61aac26f85351ab234ec4e44d5b917e2ccc46947db855a1f6a4e4c8bf118e234c49889c91665356646a88d70d1a242c59a4d578db6350e32488ba9173235446b889f1a8622e26aac68d118d323646488b1118e225c64688749aa709bc13a829b00f93546159826e9a9f235c29e88b69a9b14f44584d4b91a214f4459491f8b36247a55dc8d115762312435c58510d5352646b8abb119135166a288ce9a8f22e45c4889e9a8b226446688b31a8713fc5564d418a62111269fc53d116934f643188bd119a23ec43b4d3b93f21b7269cc2ff0da134de2ba834d0aed34d629e88ae9a6713fc4574d3184de09d4158807c9a5f16145f947c18f761f044a587ef0dba2cd24d7c685135d34b608b811105c5241623889049003)) (q (ReplayFast.packedGroup 6 0xb43578ad509ba19b466041eb804e0e840f54b1b81d22c6a671c0d101ca333e1e283c30aed07ae013808103d611c422a85f3199e14d42ab88cd001e1a34018881313ba12640418cd18cf619b40cc8288999f11c433d866d0d5e17041c385f30df209e446684e30d1a35cc06888150042007c07480e512aa3664307899106b60a846b44bb78cf62cf466b475b81e62eda0f5c6af010207ac33789fb0aae2b54272804f0eb507ae01386af0b722992013c1eb0d5636dc364870b03d61aac01384691b6e11c41d28021078a1b243688ccf061e0d3c1aa8ce300fe2c7c6684ccf83d636dc49f4b3b80622cec007402783d636dc3558027005a2b5410147f78086003a013c1eb1b6e1aac013870b0d91009e0f58db71b7a14d435580810be6333c30983c5004e0e94512802109ca228469b886b11a22eb430e86d9030220e43fb87230bb2355269bc0d10d561b243728a86999f333c0f58db70d561824671c6d1061e3362667c1eb1b6e36f42ab868517a200c245fc4ff1161058e0b1814e89ab0adc05941eb81020e1c2f98d7d03d619cc234847114220e941e18a250776008401183c5199e182443584d519c614d42a788be99c7138c2bb810901a113566be84d4999f11c4234867b0ce619b433b85f30c26333c13585510a9a00c466b8b3b03362cf46e3817e84d735f41354ccf9afa138c06881090aee09aa598cb31006121ce6be868d102a1fac4bc88cf0b5a21ca598c19305020a241528d4693f71be413c84dc8bbf35f41c38a2509ba153c135c8cd1b5a1a3440a87eb119e2cc469941eb810217cc0f58dd50bbe27ec1e2826a96df05bc13749fb8bbe0f1424586690cea360450c8043199d177e2f983a5144a00842ef84dd09ca080c45089fb0a9a298e493803093f722644678d850eab13fc45945df8bbe18241d28021144a1d5245fc8d10c3a1b6441c87ed0e4616b434688be8eab19a433a85f30eaa14d414f87c18502060455d475589be22846c045df8be637542ef83c51ba5177e3578d7d070e17cc5088a250c121374435854f09ab2334162cd850d1a20543f588cf0b5a34ca0f5c081078a374416281eb04d613a42f98d8484d734dc1c48dc3091507ae16283c307760f1430986710cea19a40f5826b1b6a1d2c26a85f104f2364c14482810086028c54d44d58c26375c1e183c51b7e15dc09783570ea909ae66c81eb858a0e741e183c50c2607ac6da874b00f201c4012826b0bc209e46c9854d0cbe086400781690f8109e621e8ad484d719d41e183bb078a003c6c8816909aa36fc2bb835713f507ae33486750ce20b141dd83c50c2607ac262848b00e2177c2f084430502197c007826b167907ae33a82c507760f1430983870be635645318487194e133c46682790c8e17840f5881105162af66a58ab083d719d43388169029e07ac13a42798cd219d433885f10bbe206413c805294c719a433a848b17c601e403885df0bc20a244508091040a137a2efca63001d0b163098a11074a289401085df074a008450885f316de191c1628cd910ca3764468853515790b165b786470cea28945088d7d0be637246718535119e226446886d9107220dc39189791b06115c346888b117e16141624ce387860f146df84df0aee35fc1ab8009008a338a6e4c61316de17841d28a111b92110c577865e9b9319a433a8021144a372426f4b6f8cd219c41d2802114220eec30985f116de33646eb8dd98cd219d451283c3078a36fc26f857711420d5c1414dd78aa215340cf80309b2319a40078b3b1afe31e62a88c7896df19a43098d9116de010c4b64b6f8ce219a41dd8b6f0be1364633886690c260eec2f8819d0cea36426e8c3c5010217cc6e88dd31bab13a46c24dd38d5e34dc1c4848b0ab235ca6e8c6130d5e28441d28a250042177e26e84e504062cdc0258ac50bbd33fe03c80711246009467f800e9b9f0bac1684dcd89ba370c2724dcb9ae609d26e4c8a10511371e33d866d05120a0414d8bc89b8b0a0400781990061009e3558389004e370e08a8d728bbf1a2433e85df051136f63558dbc8e9b1b64140883905161d326e0c19f0511239e4738b329b0319a433a81ba905b230c46b882d1b0136fe1e283c30ae936f626e8d371449364e26f85770212364a6ddc8a1037536e60ae887a9b6f145c5084db58a1a284269bc4dd040a34da6d9c2af04e136c62a68444989309146244daf8b5a22f26d3c23f1b4d36b644c8c0d119936ae23786b31b5309145f24d45823635126d3c24b02f534ee11f8d3a81030c940404da591162a5c43c4ac18d0e2b02506c7091419223e000888e9ac3144c01249c98d1a2192040c9c9072e02021a4c0f501ee09d2040c9c9074202020eac29913e9062e120800e810327242e085b903aa105427483870be60f140c583c90c1e0cb404086ab11fe1444506895f06960d240fd8a7d04de085c12081d694fb2194000834190fe35845564081882a0d0407a85331aca01fc0408043026229f26b2c23d1ac90d062748d8d068236844324da390fe227c30b886c9b43233c346881512f2367e43b8a971111365635786ff1419363e14d89f49aaf356c2734c1f847a3642566c92304e1272619681d5183e145c243850d082a13a418d83870be6272430886051aae0abc4918acc9aaf0004442888d0c56355a4e4c1d5082a307c1968517090e) (ReplayFast.packedGroup 6 0x24540bf80810c2627ec2ab8687166127ee359868713f5245601380b70e82020448a44098d6613742708409018e009248ac6b304960e7c48a8b931b26139248ac6b30496364c2704741804e02dc5f3862797260d1c00745b1819e003a1e4c3c90049136e06682e287930c1c368417f804e1acc040817f0712033c007859b04961acc1c480c7073a00940e782db03ea06741e4417f8c0202dc01386b314fa0e1c2f983a5144a008c3048347040613740bf800f09b6134612584d089b71acc2a68d3904d513462cd8b43033600c21e4c1cf029d0636125800e816f06341e2893d08d2063426d84d108e218140078a7d074a008c308817f004201fc1e483c5077628941e1867b0cda009c040869b016e364414144d38c3a2a3205bc4710cf619b42698355016e2e92268c18d08d2136c30883a5004618140138a7d010205fc238867b0cda19dc007870309a1136e305818c89a719ec33b86b305ba2bfc2698d411685134635986f30e82155c59e865c831b009c3598d3903190b166dc8866831b189c23484d1078a0eec51283c308e2009c04083870be6184c162800f0a6209ac64d8db10062136c0e8818d037a0882162c66d070e2bbc66a886b08d219b435985b109b6155c37988cd1afa1c1416245b188d205445fe85b08c4f009c3598d3909a211a41d2802314fa18240bf83c5077628941e1802701020e1c31384710cf619dc0078abb167617cc234891504d523ee460886711f621ea48ac67b0cda15346d885770aea17841ab82808c4f134453e8469074a008c304817f144a11c401380810c4e003a268c3c50c02134245cc7011131189e33d866d0cee1acc577862715fe32e45a146278cf619b433b86b3176e0b8c0a784d30bc21be226dc67b0cee3302268c469004e1acc1cf8cbd0b8216e453e8027010217cc1dd83c3073e2454238800f0cf60e1c26888b9191a136c46686270d1a14d466846278d66138c6a080cd19fd136e1c388b90cf61acc1ed84db05c6072c466861d0d1a20543fe858b0c4d134633d866d0d662b4426884d305ba2edc1714ad18cf619b43598ad104f2138c6c9c0c7004a0bec65a491588e2003c1cf867b004e1acc0408d930a9a154426989150061364e1e1867b004e1acc04085770aea0d540978d9895f7073c0124a7d804e1acc040823f14fa364c20a8487194e2f5c57d8d3a9b270f146c94d9b847e0be43ed4d9394fa11a4245807100f2009c3598081073a08fc5eb80251b260b6a6ccccb5004929f6013823f0d66020453e841514222f5c2e082db13d609d406785ef1b27073c0074d7990361fe452a40af84ea02bc1374cc1806206345a14aef819a15646604abb8b361acc016802b019a364c32f82e3028e17c253ecabb074a0084013808114fa0d1c007823f0d660be416d834702822bba2d8cd790b622fcc3f8889b11a613fc45a4d79918234cc4ad4d5d89a60b8a69bc29b13e933fe01881991685326e066855109bd2ff62a78d6c976f0b5c0e88cc11aba326a5a1cd7900612cee3368b3b176e00c2577c23f05f21dec5fe4abb804e020453e83470b8208fc359839f17ae27ac0638d5294fb08fc3598409144a2f5c2e082db13d634ec06785ef039e356a4facd91012120660178aee804f2aec4fa80270c22336453e839d004e18443aa82af124620645a18487194e09dc671c169001d2d0e53e839d1246009c15783c508d2122c03c8371004a19d413781e903de33fa5a0c19f050129f64fa80270c2229f466c8abb804e0f144d84a7d804e1d543028611074a28444fa80810be6008c51287770d0608f43c28d91030230546ce853515750dc62348dcd06e20e224fac02712770f1445fc2a31591219611e829d13ea19f40a288108eab182c01343418682225a380c755119d0d0645f88c883af19fc35787011275009e2f980270b82075c1a0860f10ca144428b84e9070e29f420a8d6490cb009c6ca83418682075c20a8027168217043078d6510c92d061a081d7004e105427485c1070e17cc1d0860f1aca30346d1434183ae009c5a183a106810d261508b4118090d0620a84e90b820e1c2f985330682234c44d8a6f0f7e20ac1a48da4868313a41a0868d19c620544aa8979152e34dc1a4cd2306912d0e0408b4299c7303444e4b438a9e1abc3828b4283af009c0eb86ab0da20e7c4af40a38502028c1444cd1902a204c4aa894b0db219244648897171222c2620c92318812d7656a80311662064c26f82810a6a0a2c55849c988e233421acc8890c2e21da0f5c04b001d075e0f58b5d004e17041c385f307421804307839f0a6235946d18d9b10ca27244098c0d129613fc468861d0db214d40eb80011105075e1e183bb078a02040eb8dbf09be15dc2228ce301ca0d5c1aa83590062012c012827f042a07ea0ebc3c3078a2b54017843b1b7e15dc097813106ae0d541ac802503f6075c0048147012209fa6c9c66d0cd2080a45ccb9b11712d760f58b5d004d364608c8d909a7f34fc46a4d918222137a5cdc457113d2d7630785c1078a0f0c1cf8b5d1aca33620dfcb9b037e0d826c0c22703f535fe29e88829ad308f46204d5983e20c625b4c67b0cda37145b48cd096bb15445ae4d558c5e09fa6a3c6af09c213942ab8ad499a300c4668800e99831abc37c827909c507ae0138081198207aa69bc86d171221c2660c5590056))) (q (q (ReplayFast.packedGroup 6 0x1af2423c5df079515e601385f308960fa42bc8ca70ed120b640581f5102f0c9454547f191e2003a3f3c0270b951f362ba83550aed15e622583e9083635042ef83a7191a35e434643cb8af60f2c2bc4081901602040bb4755855a337234dcbc50a65177e2878d608b7331f40bb457d8a1a1222264c7a5194d130610a827e878719243e643bb87da00c20dfc0cf05b905ee0118c6c816f27ac170821703a502060fa82de804f039430280b7004e145c423402781ca02dc27480810d66009c30083950991020605b8081004e13a41ca8816810302dc0df808102f611a465385df02f611a407281bf09ce033c6d4837b074b166c007417b82f616e405b417b8c0203960728a7d151a211c05b40e5816e105454680e5074a11bc0df80810eaa05ec35781d718c905ee54680b7082a03941d287550c22003404083870be605ec33a866909d220b46b78837100a13046a5417b82f62a3405b841501ca1d5430883a508de003400583c5078628940df808118ca139c28988a101a200ac08481a10afa1a6c13f417b951a02dc20a80e50eaa18441d2846f078628941dd81bf01021acc63284e70a260334298844500621c34488817a8eab02dc54680e50b7313a4264c3870be635ec3f88b3312b5130638682a3127a0a042b88ba30341039607283970ea9063656c803081cb182c04080b7098223fc0c686b3037e243c26680e4831b1acc33d84cb0f490396264839709821acc0df84e7019e06341e183bb016e23fc18386b30b7206fc20a808112060b6c22281cd01c913062648a8d037e0e1c2f984c10d6617063828c0481cb0e5c35987e701c9132635981bf016e105404084c9004a031c07b82dd0cf6092c1268d5689931acc0df80b701020eec1e185310b82111426485df899a243a2e0c081016e0e5c00f86b30b8206fc20a87e70bbe039601880cd01ca003a546ca8d037e2a8435780810e060532550caa10d662aea550caa115770e540134aa1837e02dc1dd8ca708d20204298890f07860e5406784cd019a003c222824b039e00c416d819903e20882546c0b70a2e13a42f983a11b09243e27380e50f4a09346ad43c985fa0b7a0dfc90f14fa06fc040890f03ae02dc2628415079214cc00f80f101ee2a320dfc90f037e29f63848a08837f06fc48780b70a6a13a41c385f30c0a20b44028d6f106d243e05b83c9108f13a440bc3870be636b23aec307121d1cee11e8d528983205c46641bf872e06fa1e4c395037f02dc0408027082a131c39d84c5098206fc1d2875d06ef09340c641bf898e131465380e50f4a093400740e58496073c17140b7810202dc005800d08de0ddc0df80e509ba137c5f386750d5e211c1cb861119b20f240158a7c908f09741e18846922b0aa44fa43c981a235cc5df801f1765039605b81bf08de002c040891507921abc6a38559166e2efc00f80e5151b184433f870306c2264437843c9922a02dc0df8081151a00bc015856106ee11bc006800b0786184430283c90cea19a43868aa087930f242724aa1854624f410d84b113e90f263868b370792039434e857e951b31e43088a7d801a1a0c30281a118363362520c683183527ee0b78c409277110c32f4697847e19f20bdc697001a05ec1c985de922308fc17c82af1221245605b81bf08de0dec550491185b608341ae46978b820e642efc2fd0d2e00921e4cb1b166d06fe05b837708de0e1c2f981bf09ba1aac1e4839712210f26005837708de09746674203977e372a0dfc0b706ee11bc00583c9037e1aac27282031b1506fe1e480b701020e1c2f981bf072e177c488c39504d5177e1cb86af0cd219d41bb800b0a9a154401888d1122218242ef8358922317cc35788d1119a19a433a86130c3a2d722efc19f051234dc14041bf816e11bc2f985df037d21663428cc2837f02dc1bb846f09ca0f246e6820301020e5c0058b3701ca007c5df800d037e05e44688a4106b106fe42c870f037d21662a6803104520a7c1ad43238d120c8a1e4c0b707260f22313c86d02ba21621e4c0b70d660ddc23784e5018e0f2431347418e821a32313c0b70d6611bc2f986270bbf0e5c1ca85de8c4f02dc313837b1b55239e17d8696902f226445c8c0c8d2f07346c046278a6a17cc46682d593ee20e40bfc80511a1053633f86f2816f05fc05b80270d6629f4040814d05aa241426e8be71222189c51283c5091631245e3866b1229189e2dc8c4885ab05340bf80b7004e1acc0408b93068e139416a86270d921a5c34d881717da003a313c17f1276189a3aec5b90cf9189e0bf814d05ca181429a83870be6182c473861d0db220dc4bc8d83119d05360bf80b7004e1acc04086d1029a2f9c204824b196905363598b93068e080c0a68557001e092c6348030829b1acc5c984e5018e080c29a83870be6189c1258aff05b6073c0e8814d004a00c421f84430a9a1d743058d7d073a233c55d894d91721ae2473c8c311ce235a48ac14b01451d0630e894c82ff009c35980b7010229f40bf89150e8227ec5468b9309ca031c2f982031a7214d412586b3070e233c55d8d8305ca0b6c0e781d1004a00c41ce854d04d52aee41588250fda252c4028b34951b184c12586b309ba13842048a25018e073c546866b15752a361e28a8c9577063c0b14a8d801219f4245814b014601ea4fdc027016e351c06687410496) (ReplayFast.packedGroup 6 0x172c37186eb06a605da2ddc6770cf216ec27384dd1ae613a435e82e504ea367a566c0e50be611a426484e70a320344346881512f2233c28a84e9103e16ec5448d9e957b183c26c4a2180521abc397481f89d2329c35c86290b9605d46cf472f8d0e1cba26cc4d9103e00a226cc0290e0a13624f0c031011a08f40dd44d9919e13642f989e093ef11bc2388b6893c335f44fb882b1299243e155816504ed1cce1558acc89b3233c6be886b08d200a435785f309b2191c39984dd07b6243c34647339afa17cc27486f689b300a435784d906621cca26cc4d900521abc0188875865e1cce34386f88c5708ac1ad44d98c2600a4196802d0d5e1a1c14f86f90c6a10f466b84e709b203ac315472f865a1be2315cac51b7516f6357833b001e14ce238853286a70d841ae82ad15ee138427380f106a513265108d731451120617c8d9b1a0910ae3f589790ffa28bc5998a3b0c562fc420082e501c6078416d873503961ec431189e10c490f2e26384c8871b1a1c6704035846200d2182c01f0b790766337827082430cc42ac86f4805300a446840818a2e11a435586cd0d920c143dc8417081a37345144029810222f446688c516860f2c014812083571ccc3d441218be60762014c5f3010210ac5a183cb0c26048443b86ab00521c2c250874b0afa31541b841218346145c0d5887510961c4c40a881d12aa1e043ac812083b321dc30e884d05222af2014c61d005106ae30e88770053226442682910e26206c55887f900510486425829109d2145c47f8511112e0764458806114f62ebc24081ab16f60e343978735002a048404f43cb879623323a0c7c515e90f2e040861308560f2c2f98ba31a9a1d025d1c0810c2610ac1e585f30d1a204c4a58d4b13250f2e15b85110e1604c41e5854d0aa234ac0184b9f895212220e0c1f503e207025a1cb9f08561aac04086130be60c3c5c18b430da235a431488c70b0605442d787e9129634fc4024b9f8856020430985f310d60c3c3558b830da235a43148c249707146c47f8b5d82de35925a1c70b14b92cf60b78d68885710ac4684b3b991e329a215c081117a231446788cd0be61d0446685f30d1a17cc21540ef81da03bc1384b35853e0c9413f4b3189522f8a10bc21705b929b6118872a89c7137453684e295df073416d456d8ada04c46634ad18fd61e045c187d29577002403e4aa194f2093433e4a8d88d2122231ac2471859140e28186350d7111de31b84769517220c54b887094cf0adc09883648bbf03343d285de8a6709342994a4d8ca20eac2eb46538f721b420c2c1850ca63072512c4050b5927e631485ae93eb25e43f5863514ce32a24f3c4030d7124761798c0a8afb11a4250857c911f07a461a47838a12259435e472d871a18d42d64579864219ec33a85788857205440d88130fd625e43fc894b17e22ccc5178a3b14aa309c49881e10802038c3c143218fd625e460c402994aa10ac525868f102a204c3f587811296057c51e8931020e081c3c18029173e0c822dfca2909520fd22bcc7fd12f228bc2bc891c81032344466860f01021acc1ac85f30cd219d434682971036204c3fc894b088a0c6c14081810e510b56680828281030b542df89e705aa1cb438580810c1e223a4f5c0711451279e16a89e70b7f08f414b830f04de16fc0ba88ff0da1243e487881493cf183c1ac808185aa02042c6895b818e1e7a16ac8d105aa2332249c4a910590b5630782d50be6124c34648df8116003a249c81312961114409894b100a0c7c18e861d10361fe440a85f310c623140c18a5509261f6411c8b5485ab0b54444482d88d2237a2dec46900f220b2072c5bd01c9244617e871a8a63353c40244458c3a1b6a16ac8cd010217cc12283251222190c20c840d082614c431484450a6a0b52222c347064a09142f984df09ba0334336846f16d2111466b83bf12b6060457f82e50f9a1a3440a89790d76353c6a4495b85120a0415089f492230bec0f682da921f1ff4310471b848a341a2efcca7144106fe18388fe810306fc3078081004e172c2ef880b048a34e447f81f50e3506fe0408d3911fe0c1c1928679037e328a482c3351989211e06680308bbf30cc0ba88fe8103234404085df108e233429a85bb047e18742f98ab1051609cc30785950b2e1fdc145866b0435211e42388cc91e3279c36d48478b7608fc423828b0e91211e30e85f30cee1a3c409894b0db60c6c2998ca28bbf177c29a880510721c8c52688cc8bbf020401385cb119a18742f985df063627e2416cca7091d177e0b68cd702da08fc29981750bbe138426e80c7004a1f9e1f5800e8bbf17cc2ef868d1026252c6a588048103183c040474d88de138426e80c707d600922bcc4e907b61372040c61d0be60c94040866b0cee19e42cb8ca3019e14cc17187a50a6a074c10a874d119914ce06789050f4a0b742738ca70bbe03dc1a9c40b0a650206192802706a6172c4058579019a02022bcc5cb10160c94416817704960b8c16d84c709ae0bf420d843508a220640184353864a009c1a980cd0b96202c040c08104960b8a1a9c7e7004e20b40bb824b0012202c16d82e301d2009448188cd05ca05dc09f880b0a6215e4018822106a60d4442388f0920711a4653848f17821222478c61d0be623c4433887b051e353c55848f18be61a3440a89791172)) (q (ReplayFast.packedGroup 6 0x6c3598007024319fc381832702421bcc52885570c5e0a8c6264007918a226450680071165069e6098992800f234422b859f0c3a14f436c8839106e1efc4ef89790412125c1d4800709fe069c43b8a6904ae21f2003c53d08ae167c43d89350466001c62b88508b7b15642de49698042007c32147ef97ae1acc01280c7016d1a76271883689fb08fc5eb8bd904e205d4039802489e3172c01385c683571e940e940858d0609141404007946626240428006802b00540d58390800f13f4003447f94f213c20dfc6b30d9206fc36540b5896630e200dc8cd016a006a1a0c1750ea9006e43b87ef0682233c34e88d10d061fbc00d860b08fd1a7644c87ef0d3a14d445988d1100a35f44f243418d3a1abc2ab855906811fbe5068b8286831c0c33f832d14820d0401844e392aa25e427187d28e7b092404843f982e62fda1a0c21d0de102d646685fd14c21cf43f7858b112e221c12788c907f22e8c05a834087f3232444b867f0e0621ac1fc83408fdf2834435473d918a222444c823108ae30345068a7d0e1218a439e87ef0d0625a445e8a8510c530364678c0d116530762728a87177d306e5198852981b115c40340b58966005c3088b490ac2046408780b48df71bec5d54c0b8826114a5fec22b02e20722584c1f50b99298634e88cc942f018c280847a8e6f018c23d40d988b20362327c64f0e6d135600b84d493c31b546ba497f99e62782432c68310c91b1e363817c8d871b0c584474d8d661d324abc6b30a6525063448a6086070c0c4bf47318e161cc450b895e857b184425982bc89ab12a426a46c7960a25022dfc687193115be1d589568adb15bc2b643578a2e16fa05bc23f016d0d261ab83488293166c0a446c38d8e1b0a262c5f5184d004e1278012879713141e547f199ae1fc20c2c5f703090dc62438370939311bc4e4464b8b16192a5fdc4eb18ed13662aa84d896831a245a0475d8d5a1d725f6c2311b9d04762aa811c94c3166c5304bd58d0e339a5e9c59318752f4614f8d2a978b17d43494bbd8d0e30a25dbc419192d2ec63428bb092ff08f44bf434d869a2ef20b5c59702d52a3628b8a8c941b1aac5064baf852e36225ccc68917f52dae1208ce895b71a0c6694a998d5a30ca1f2c3f707c92a0e3428bd088cb07e42324807846213fc4038a9683930adc0e44a75881a190234ec69d0e1203ac4a1469d81d62a0c1578a9901d61a745418adb0d06311c23fc2af11322e1c30e847e89c729d4271447f916622e46a5847f10992b6e0758a83055e2e1c4684ad782e635a2523c463148d2abe0b68bd4950721dc44480eb0d3a250c381870d0b3e226446882310c3a2a0a1a0c341109626f654b89bd14652a0e45988b91a96284e43e8a52857b0af4353401b856a006a02cc29d00b1276e38684b105761a9a34ec69d0e1a03ac1518a82920f1a0c4ba469d95ae112645988c5119e234444c88bd0a7a11244024699847a11c42378b99157a2b6a2bcc04501ce01f2271c22f0cca241c13840eb81d615e435584e308d22bac28b869909160dc424444e381d6182c2bc8b6b13b603ac3088b6b0af21aac07586fb029a2abc33f8a7d1426282c1988c5f087a10dc27188ff0d8e07cc5d7869d057600641e88a1108de03425d7c6a306ca12cc0994ba5801611c45bf84e689c71aac37d814d0d922bb427147078d56146c47f87b903ee1b2a2eac7070ba92e8e000888696d703ac3088b6b1665138e64f84e297071aac53e8709055e282c18789cd199623fc61b8b6983ee323c5b4826e96d703ac2bc823d053a1aac53e8709139a10645e981f711fd2da6023807c8af315e44624b438c7a009a2bcc5790d5e2b34075457981d6184407585fd0af12cce1ac88d0948708745b545798af233622afc5970abd1e1611e868300560cac0d087848af303ac305857893cb27945214af58482313a574c7f7102115e646780eb0af2234456bc6af159b1c0c602457981d617cc45e829d0af1275625889d4957b04fc00745798d06192411e85790fea20dc525893103020c6c3c24ab79a86230a393c72714d10486417812094bb137464384e681d703ac4664a5989fe31d20b5c63b02d6172a1a9c8c51ad60d4c43b4a2180420fba0eac17303a903ae07580291b2a2882512c5170991276e35786fd0a22276c4178a250cda11c452e86f3177e296462f4a258a221bf45744a218c2603ac01486af0be6289433686ff14161bbc379882f1442317c21e84e294b310f426f4a258c2603ac01485f30dfe2ba4510c6ff0ee62e0c444868d102621ac6b58a6d10ed0346016800b07da034427349db8a221bf44ed8ae88b7f16fc54649f78802289240fc29b012103ae01480eb0dd71abc2e046e3888210f41c2800e89b31c1456b43538b1629b2075ca2109b200a42f980eb18be197410e83530d1a204c37188c9111a227422b858b0d0e29b4395887b045e0a5c14046e380561abc37189f70d1a20544bc86af11722b046cf46e38cd619dc33c8ca3051216ee0258a5909ce102c2704353944203ac32e802b09b2039401486af0be6132428a8acd07de16544678ab7103d03ae55e8a2109b200a435785f3005a10f4566868d102a233c4bc843d005e00b407286af0b7603ac66b88b90d7218a42e5816d1b3d03ae35784e709ba03ac274817b004a2b1406886bd045a106433e800905ca) (ReplayFast.packedGroup 6 0xdf4191892707b7184c38c421780420e741a341bf8ab2155c01885590aae1abc19c8217047e06fc5eb824b05b607343f741bf81ca11a411f81bf06721abc25b839d13d60f6c43588d90d1a2054467842b11790f6e6788c3e842f1a1c10b84690d5e134455086af0aae156417e824b001e0e5407288d910d606fc6be833908d20d1c063868d09ca0f2440a83db03961ff431244d18d5e085c1ce8023004211a45508902868f11a42448bc11451085e19c85590aae1abc3428b1309ae085c1f782fd068d085e01186c709a2003c12680cf139e085c10a8adc89af11a41ca83b10b3217c41c2821509ad06fe5d883390d5e06fc54c86d10dca32ec1838309073a240c5a18a31001209344e787f71a2d2ec619c84690c7a2bb45d88b31047e2f7c3eb808117520854372828897630ce42ac85570d5e2d0c1ab83ef19760d1e1a3824b001d0d5e234839d081a0d5c2724b4380160e5448183570eb92cee23484e107ea28a2575c29b0505245e35784690a2e13744b880c7122e0e3419b8bdf04f20fd4518483d907a003a48bc2d7122e1b4255fc24515ba1e4a125c24b006207446bb82da95470ac43ca47738dfe1dca484c8c110f624244334a798b26304c56a85c512d22942510c32f176124e620686d0921b01c440748e7994e145426381cd07910ed634285990769177e3578819071a0cdc12286550bbe00c2450c127157d21666cb846909121454007845307620f3a41aca5d07de0dec01088a0905b06542f5480f847e34ec18081e905c11fee1be88348eb70cf46e041298d5e04a43ad86f9067e31c401883bb11ce003a3adc1290caa17846858030879709141e544ab848e243215ac4ab08d22f8c03b82b5167612ac15a882d004e1a9203dc469091e373403d8383144113b65e382de81cb1c0c07284ed0d5e155c4d744ed8d5e1c0c07281d7185200c20ebc32f10b103960eb80e50e0619fc53c860b1271075e61487030cfe11a43578c2d0aae203c0eb40e598521c0c33f84690d5e19f43fd800904960394018855703af1bbc21e8c7081cb19fc3818c290ff61abc234867d04962bac120800909da0cbc0eb86f1042603943ad807a8ff71abc33f84690cfa1c0c61a804f1546155c3fd86ef0a2a2e92551c4690cfe1c0c6148c350d5e19f4027824d15d6011c00584ed00620dec197854f0de2084c072c93908d22a8c0728b429547123c2468bb5154530d6614867f08d21abc6168557001e0fb44078c70985b13b461487030cfe1abc566832d05461bc454d8d5498531c0c35785590662053260dc197054e340a5e6cc1306fa30724abccef1021250631485c51af9136e60686810d66136c4a08559101d250626d86b3181a1a043818327101e21642ab80308b1f0ad42c7481986722ec21dac655076a179a2ffc19f0bd5136e60684db0b36166433c86b3064a0a8c5a0800f019e06aa26dc5ff1282046c6068819005600b432f86810496136a05bc325016d250660686051281135e26b83eb079125062ff86b3181a1a0421f80310d36255c4a0867b1ab9250660686b3186e303434085ff179a10fe21f84430bcd136e30284da903330343028c1b128217fc60686811866206460686b3128217fc01880cd02360ec41bb81ab83560b8a60dcc0d0d0225042ff8551179b1a6c60e803112ae273c5e64b678426083c2f44957842a08642f44941981a1a042ff844318b5247e60d889e8bff17fc48acc0d0e9b1c3434f45ff8bfe1acc3a68677181a166c2cc800f019e139c21c843d18ce164c6008a110c0a17ac0cb8c888e9b1d3460686810bfe06745b34905876a0e123a6c6b319ae312234dcc1d135a246c2f4421f843e197a2ffc9050d66303405b8957123e1a043a689150bfe1a6c4a08b678c0a0a1a4a0c00d14222bfc0c882fd082223be1d98c888d37247c6068cd7001e31941da88ee8bff00bc0bd86810bfe0a1c34585c70b8a04fc20a81d30d35247e6788c0c922b02dc4ab891504962d9c6064915981a02dc4ab800f0c0a1a041d88c328e9b1acc6068c0118521d3461a800f06ee0ecc48a48e7887a10e44a0474d981a1d342378c01001e19ec5b3474d98021acc60684dd09c20334018874d06ee247c007474d94fa30e435986810e9a0df417d8c33185a0b6c2ff8da70c7a239a61cc70918a930de125891e986b00bc016846f0776137248ac681033a25043ee8281087a2452619c5ed0bce087432f4c2d8d02181c0ca85ec985330342cd85991851136e35985e90336051c26d803096cf18143408bcb033a1f74140865f05522d9a614cc01001d309644a88c31a6a15a260ec5ed0c5e179a609c43d0872179a606c5fd000d273e35989ce97472314311c58b0c452e0e1cf83ce964f1fc41cb800e938f1a0c4e349cf849a273a542cba905c529f660081d1039a29863a6800e94a31b7c2e2840d00491b7e2e481f70b891b0e19386f286231aac366831114ea3072269c4d30d711a2e20c8642816f1c2405b465b8326071a10bc21705c111261eb83d5081e114a1bdc4e718d61382199c3d506f6196a090c2450666318a00dc31b0dbd001e345801b0d66048400340b78d863152003c00708921a2c00d870914fa315447f81f31a51001e345801b000e2c9c0b68175055e08fc17c82710d6602dc62b8578941b23444f2c53d1009240627f853d0dba240453440078d16))))) (q (q (q (ReplayFast.packedGroup 6 0x2b605683a1006a009c23486af01961a1c397847f105e09e463840cb815a0e5401a802708d21abc510872f0caa00c41bd88351a8a032c3ee800e815b009c35780ad00f61454653803501a203ac36f859708d2165433c866b0e5e2dfc52e832d05122fbc5b040d18c02164c36f40ad81ca233407281690a2e13a447380270d5e11a40c584e702d2145406880ad174a1cba068c00d07de2dfc21c8148815b009c35784690316139c6338685006a05a428b851909d2003c0688599076219f44798d6f102a06e4246899b131e21640568128837312a4346801914b5062e35780271442062c06580310caa1cba0c5c169099a1a1423486af19e219f454e8d8c82d3009c357807a82c720bc08986f881030adc4f8407b88d22e7c59d4035804e00d403d83a1060a02040c540cf82da119a040c5170b1a2a6203dc6af006a009c03d8395073a02046538487101e34ec0678ce281030e745eb823f08d21abc5f38081081101ee01a86af02c6329c28a816900f6033c4864169847e0c04040c1cf0f1d01ee3578035047e058c653830102d201ec07280270102124c01887f1001e19ac1c08ce1086e2cf41ed416986722bba0b1c2170c7a039401380350102124c11f84690d5e137427089eb18ce033411380230602092c1dd800f16fe0fbc0e7816919c210e45ec81fb0cd60f6c0dc816284971abc53e8b0e844f11a435784e1019a137451489eb0bde0fa453082f90495085e01380350926245a040c23f08d21abc3428819187e166c2cc808119c216f40dfc6550061020628b89eb001d00d601386af006a0e840408517031711a43578687048a0cdc33e85331945020623484e11802031c1a3407b8d5e0cec06687a4806b00d4653802708d21abc03d839501021a1c12283370cfa1bcc2ce814b039e2afa040c4690d5e1a1440c8ce104f2195442384e680f700d428a8ca7004e11a4357807b01021a1c3978245066e11fc417867d05fa0244540879305122fbc0e781a08103009c2ef407b806a009c07284690d5e12a4246807b01021cbc32e8441086e06fa040c0270d5e0ce4343872f048a0874051407b8952145465384690d5e1a14670865508a601ec19d80cd09ce0dec1be899b07920bf409380ad03ce0d6a03dc819006100d623486af004e138406384dd18020d1c13c838c804f0394466802708d21abc01a8ca70a2a01ec0ba8ac11512328a03dc035194e145c2748027074215642ab807b03162ed4018832f044e020434686910be60a2c1ad84651611062e03d80350a2e13a401383a108d212a4246806b194632142f98da0810320544bc8d9f119d01ee01a8337079500d601383a108d2236c254803513d617c2023c593187d00d601383a1145211a42ab86af010232740c5807b008e010c343842b10ee222401a8203919e21dc175888880f711a41d08a2911b612a41fa84e5068e085c03d801f12d20fbc4e185cb001a183c0bb418b804e1abc23483a11452236c25483f5193a15642ab83390316093402189990b7d062e1d08a2908d2236c25483f5042e24420a2c6850c0229e2040cd95004f039401388cc809f194c5768641158a1892013c5590aae00c407286af004e1b9c02786e90ab2155c234865711b202040c58395073a2e4c0a284e509d235c20a2ca87001e090433e814504062f5c125418b81ca009c32b88d90d5e1b9c027868d102a062c2748d6e8317020407286af004e1b9c32b8559060a124c09982130dda11a451484811b9a319c26b83db05560d8a040c0e5004e195c35786e70dda191c040804f08e612dc1e5818a8103009c10c86570d5e1b9c02786ed0c8e039423984b70102273c0c5408181ca009c32b86af0dce013c32385590aae11cc25b8081072a0e74007818b05fa092a040c0270cae1abc373804f0c8e039423984b70102062e46c886b11ce1a344398815103610043fc88c50bae0da41c787a30f62062c21383e483171ff46be86208103009c10c86af0dda11a42448a2909520fd4276404f8a2e020436486cd06ae07e432040278ab2155c018849d004e00240388687067a33cc60f4027809e145c309849d01ca35f431e8ca709d21abc0c5839506e2009c007824102d220a413988d905161b94347418b809e145c24e80e51afa130c27484690d5e062c46c87ee83171a146788773031619f224ec04f0a2e155c274855901ca127401888e70d0a35f419e8249033e0a04145829f0d8d12762ac85570062013c28b863d098613a40728469093a0e54013800f11ce20a63428cf114351276274849d131e239c3428cf1033e20a224ec687067a0a8424e800f0ee6239e46c8d708fdf1b94346477399e22a72372cd5f10291b1e348881512f21ae447d46138d5e0ce4473404f8ab2155c01886af009e184c4f5838900962702312c6530f723282309c469009e2cc42f8ca9b1381135e1be8b3887f710041fd856488570a2c19782828647161446041bf879e0f4400b8612809f06fc07284690d5e0c8c215838706e20e24245804f078a0ee43b984d710e617fc46c44d78b0230f443544d18d0a3432215c00b001211a43578a29008e010c215859d14c910ae342875a864706fc2ac80e508d21abc1918387072a0dc41c4800f09162cdc5df83b915da0524368886b11b221ca191c557042e114c0df80e508d21abc2448a290952373403d8a9b07de) (q (ReplayFast.packedGroup 6 0x13ac29b8220868f0cb41af433981fe009c05281d5095212bc259808305ca0c3c46c8d87102a204c4bc89dd065e22dc5c588aa865f021c35e40ff856e02940ea84a9095e12cc041832f04ee0b9418788d9113222cc466868d102a204c4bc89dd01fe3162197c083096612bc254817311b2226446684570d1a204c4ee8d4b09310c4604384eb115509ee0e3827b06b50c16017802b0452071c4d6835a86030adc00b8b1f07ae0f54096840f05e7248c6908024857b003c0b2818f038909f615b80170cd619b433781d904e61ccc0b2827d038e08a41a880b1011a00c4045800f075e101a13ec2b7002e0af413e80b0857b0adc33781d9140a19ac3ca813106aa0af413e84d50d1223344598899119e13fc09e426b870e236413542dd8762238a158c3b1080d0a9e33a867104f32bc40cb8658849b1fac5f8815702be25e42c28a2f147627dc12a82f30fa61ce421480f88497164c5544221902a204c40e895513ba1f945378ba70aca0e1c5cb42178c16129c6494205854e2a9460641b98d560dc20cdc4ad0e7d05a60ba85c6804f009c2a786ea81cb18c4319873881331a1c3614027804e1abc04c8acc81af181c5354027919a009c0b480e501321abc06b8687065a1be4323865d105e10f444c819b08ae23140dc82050d221a3414585f9042e218c141863519ae2972102c0271112226422b88151026233c2c5870106a60a5c27141b990d623640dc868d030220543e9822f05020a241508a5d08e202420cdc0d701321abc19686870df220bc0b4853303360604072865d0c8e009c44c81b919462314102868d0bf22c9c0c78862840b1abc04c85330df2328c22b81810c8e205440d895511661fe446784ff171229a41c3897913722d5435e85f304ae092c43b41b990d62364346881b0ff21764462419b848a0cb43438b6d189904f66be88d90ded035e013816901ca02643578685040a09341968c050e5e195411087011166222409e8877052e33ec018816710c6213434c80d71586066a09ec231027a26f41478279109a06e44314221844200c213ccd7d117a161452c424d82d2233a110c32d0d0a1abc12280cd044206ac0ce8adc8497172434b816d19ad089e2cd881084431abc066833b05b9085e33c824704922c9a0fec173056209ba0b3c23d02cd06e63428b99032e062c68789208317065c5384167811a2baa090c59b03220a1a065c8cd019622f2072c027024203946064121919a1abc013809902d2039409080eb031622644628457005600bc43a862f0426233c459888902ce162c3468691100e17e41458877129e218a0c5c20501ca05a40dc4121840a05a407281b903fa23142fc88cf0e02218c0c588150d220a2c343812083fb05a407282050d1a20544bc88c512aa115c15f88cf0e022d5435e8a690d72259412b8631195906e646c88b30d1a066e40a8979119e322c45e41698132281a0b3c02b005e009c357881306a61a1c43a833d047a18bc0b3828908e216ea0b3c23d0502207c144412398ce347a072c0990d5e288204cc0991939025627f881510262074391895513ba1f945728a690ad22e842b285670842025204cc0270d5e0264606870303ad026646680e5004e07f429a820502ce22cc45c88cf118a162c0b488d90bf2218c0c587c90fc220545d085690ace159434883ab01f60264091418b88ae25544bc8b5514d21af402a82e504ae200443b416988ae1a3440a881b1026207439189550ff227743f28ae514d210bc5d080950acd059e29a80e5040a365446c868d102627745d0808302ce365437f832f0ab2155c357868703f62724317821304fe28245058349062211941b041678dfe0cbc17f81671651039646682051506195c342832f02d21a44346828b033606e42f98d7d1a7a08a40ca80e482d3195c29a8027102a204c4bc89dd174215a404183a702d217fc22b8a830d0a0cbc2f986011afa085c35c818b1a65085e4b688fa840b009c44c409581f6025421241fb8d0e2f3a0cdc6570d0a15642ab86af03f6066c45e41fb8bf6218c19e8cfa83171a3440a86850b0a062c3e9419b8b262f4c300819b183a335c1d88d248373067c5e9419991121614536418b845e1d6a0b4c6091059059e47f84c70eb90526659868e828b065c6554129842a0b6a089c687067a0664123828881cb070c5828220819717ec43140ad88ca3282027c8c11376232201ac60f02cd009e23486af004e14342a784a109ba00d456a844f1ad900d62be802781ca233407280cb0742009c01a80ad02261abc1ce804f070e23644358d7d0d1a20543f58dae82271abc2348685047a044c33e404f86e211a428b897109ba081402740cb815a00d401384690d5e032c0a286870e5e08f433e8113025211fc417851518e20e0c5bf41138d5e1cbc3438469144219542cc85e306f620d414481130061051618284690d5e051407581490cd6294436f8ca709b9052607584690d5e157c0a48ca702ea1b7c2e6859508ca20f20a4c4690d5e13840b184c8828b1a140a285930abe2a744a8800e8253039446c80cb006a02b4249802708d21abc26e84e113d613245148c67005a058c337868d102a25e44678d8305ca04a463783da82530aac094826f02ca1f9a094c9fb0bdd032e0568035004e11a4357851712e22894065868702c5032e234851713d61a14678823d1a19) (ReplayFast.packedGroup 6 0xfdc1b580bb008208ea114c6830169072629b88370b1e20120dec6830be612cc4e841b798260fba07fc119057902be38f87af08ae2e8424b875700060eb2055c017056e001c0508197038e0714115817c8143164c4da8b990656246a034c3b1072e0f4a006c0250b1a18fa003c00d19f20dec00384a9001a028418780af078a0efc0348b3d004901a618782b700d228144878bbb0486003c0db840b127101a6493806904f6003c055830f056e03fa0dbc6790cf60e1207fc73b037a06dc1ad895d065619ac33683e7006102be050830f06f6001c254800d056e005c07f822b045200940e4806904f6003c135823d015e06cc195827e84bb1bfc198835e83930c3c00682b7002e2814581890f0486049c13640ff81422ebc1bd81c902de009415b8017038e0284187800700d202ac55e8305066609aa058c069001d028600384b3095212bc00682b7014201540ea8b03023e02c4121825d01fe09c2058c00d056e028402a8b03023e075400384a9096612bc058825d8be600a445988cd0d1a205440e89790fca097444e88ab09d627ba12ec0870ace28bc5a840b1801a0adc05080551606049c1bd82f3002e02c40b2825d038e08a4136c00f04d70e4c135803084bb003415b80a100aa2c0c093837b05e6005c007839304ba26b4135c3af068d097600680a100aa09f44b640ff8142015413e800d056e2c0c1a1896c8163003415b8b0304ee0d440e440a1801a0adc00b80a1023e02c403483110c1e2abc11e8cf7001d028600384a9095e12cc05083a701fe075419c88d9004e226446688b30d1a115c40a881312aa277423d856909fe353a07fc00701420ef41dc83bf074e12a425784b3056e005c03480ab01fe0974135816504da003c1d780310672009c387832b06bd0cce0d9833284d712cc25484af056e005c0e281810672236401388cd0d1a231440d88130ff227742ed8c2484bb05cc55785c914ee003a050c0a100d20c44307835281430dec1b480a1000e12a425784b3056e005c0ea82f304ba112c13583d286f7003415b8073025a2c0a1b4c00d056e0c44307823d06562fbc3ca4311800e12a425784b306210cce19588a08623236444c88cd0d1a115c40a8955117211ea12ec029067103fe0068017056e02c4114830504da0722050c00d14c5001e0068081000e049c531400786d20c4400b82b7001a02cc034807700aa020405089f301fe001c01483330456009422583e907b20e1c20a839f04ba233446c889908aa1f0a199c369001a005c4f982b7016601dc003802900d202840e381c9027e003c0b9816f19ae0ebc199840700490da605080170c120ecc1eb844b004a05bc11581c881ff271c07f800d0102047c00b82b7016601a403b805513e60dec19c8353994608f45514339916623641b4833906a50dee2f9835311660da419cc68d102a204c19c895513ba0c044488495174d0da644d88a9195e0c0429b8720862303fc0068081023e005c15b80b300ee01544f9853506222d242f986090c2200a44598d870673205440e89550fca0c042b3808711390c4600b800d0102049c4f982bd8aba009c2b040ff802e0adc00680b300d201dc050827b001e020409380ff075e298a07fc017056e0034059806900ee028413d800f061e27cc07f8b5d004903fe1c983d10896319c60584110621029620c852e81430adc0398089825a2c7a006c00d0c2217cc05282b7002e0234045823d06d20dec02a807301420af404480ff06720e1c44c8beb119903fe227845100620ca407f4339802e0294006823d06d218442f9808307a20e9c19742bd861e09ec39d87f702de06f4012835b072634041d78b2281130dec050807300aa08f41b4808b0112003430880290be6029404182b7002e0ce415e8687065a111c31a800f12fe03fc1c983af07a10dee11e83690112003430880290be6029404182b7163e047c098835386a622621b4c0a5056e01dc652848d0e661054598435791ee2e2a1a9c8b306a622a465785370f8e2e2a1a9c68d1026277409e4339913223345a6868d14e62e82014c02700510cbe44c849b11990c4636886710ce60e1215ec8b3057a1a3440a881312aa27741808b8b11210c0622b831108f50af644d88a917162a4c5fd427b82ca09041878d30801b023405282b7002e0034180827b00620ebc04582bc84f70adc00b832e801b029415b801700d201cc050800d0fee09ec1ea83af00620cbe114865a801b003415e427b8fee0e4c4918025045609ea044c0a5056e005c3048c7f06aa022401883b306020f5c1ea80770fee10dc1cb83331369022630482b7002e31fc0528089022e049c0078b1f076201cc1eb83d5081e03fe491862b0049029615b8017095e12a407f860918fe0294016835305ca0c3c1978922814b005c15b80ff0c120d54052827d00620ecc19c8923143e09dc0d985ed0cf21cca19cc0ff0c12005c19c834886ab065411481c6865f020c044800f19e20ec4203846f065d0d4e05280ff0c1209f415b801718fe02a413b83050062022408b800f19e20d6c1d881b30bd90d261d9834788960f4a19cc0ff0c120adc00b8c7f0726237a197c8cf065e20ac4ef813d914e2e2c45940ff81fe0adc25984af014a12a4054801703aa0ce41a386ff04ee009c196835b037a0d24043813d11990d2646488c111a6227445b88ab149e))) (q (q (ReplayFast.packedGroup 6 0x3740718566840304143ab41d9804e229a0c2c0771b1d056e1b68888817b16a425982bb017a229c0138c0d02aa1a0c3b18adb0d4a33642f98325048a352c3e0415588d20aec19e82b500ee0c2c0ec40bd8966315c45e815b017a21dc4d881551165056e15d8ac8817b315c45e85a9118a08a443185f7049e0aec34188d10a8a02f466c8325048a1f0205ec5a90966315c11488d110c60aec3418959119e22f4462870d040204c41dc8899017a2224192853305020d8c17d8a90817b13d42a2845f02ba17dc2c182310f8a15f4333872b0fea1f3c4b387e9030a293425e82e902b61cb405e88fc848718144ed42058d021a820e1c899114e233c45984ef12aa000c18041b9861a0d6a08dc11b0d3506de2348ca70912122c1c4839d0bdd064656d812082fb19e45638cf0824304842598204824321040c882b9024211c400481b7181a181c0dc8197049234240e18ba902fa05ec1834191857230340c8834b048619e45784243824230343038249183506464c18c0c824304846068cf10c0e1a0416e4121981a33c43038681004e003c09081910bd2197c10f802b01221f720dbcc0d0c0e1a0401383830566090c67881b7087e30cc1e083b118fe003a0dbc243036e303430382b3099e137c67a830908de0a9c27341b7981a181c3408027036e0bcc010807d0611133e1218c0d0c0e1a042bc830905e630341218579061211bc2c78cf1037216742678c6515390c266918309001d16766068607056611bc15384dc8b1f3034256838285e7009c1f581b68487090c00482f3181a163c5d9804319f1163e60686810c0e29ac1a28cfa85e70acc011816f05e6090c4918d5085e7007c011807d05e50e961b2835d021a2ed21c1c68112a506e60dc883118190c2615988e0836f0c243fd83a5036d0c2621e865f16fe00ac6788bcc83730c241c181b9171d0c2628b8c388097091419b80990de2110c417865d0b7e08643c982e30612012c069457d84621d1a2afc2830502157c54d4561812208742afc00903411496292895e80a7014c007408f811e003a2aec6b10cfe1c0c54a45599a221bca1b6c45f0a6e13bc1b68a97105620944ef87a1134a2e2a2abc68916820a040ce81d28aab0e6c2e545538dfe1a1c3548a0715b2153e26486f08a6709141ad8533003e079c16c82db0cd21acc56c8cdf0116034a299c245045a2a4410682810cd20b6a28cc687180a136428c42138d0e0cb43548a0709b21bc42a982130061149e09884af0afd1186187870b0da5029636680a50d950c5e18b84608a33154c01843818116328c1c0800e8a0b165c0bb44ed80e60a6c13844e3872e0ec425a83d489af01b400741698c7605a224dc553093513563548730829b053423386f08993110c15e44c7846609ba261c70d12e912761af8365042208b224dc555006112563848b5a8927002452f88031795120614f898c882b1054246447f8576256223cc6831301119e221882f0579118657686ca80df01bc007445b85fe28e2223c593141e32542e3444181de04ca21dc46d08d6003c33b8035874200d221cc5c70b8a05d44c5409b88da11ac007816d013510be0fb8178809319ec024442b919e229c213c899162213d435f4425800e0652207c5e70dc630ca204c22b14cd0fde33c85990b3602c450243ef8bd20a1c32f41958c120fbc187819505560fdc20485930f29102655383971a450fde5768b690c810fbe20b840d080e0fbc33c867b120a348a1f7c021032a0aac502807d008634220cac2ab032a08ec20b840d083210241f7830f07ee09ba205c70912e90fbe0ca823b082e0fba204c07108da123a203cd0119f50fde0b2800f0b3211ac54e423b85562d1c491823a87df2a9c31e41958c1219bc12182410cf2003c33d82ab072a2a9c1f7864103ee06521f7c67b0cf2103454e41958c8208ac0e1819507622a742f38c130cbe009c1f843e7882e123a1f2c131095e02021edc70b12be0d7a1ebc35f06c62c6c6ac43d38e06250a1e5c70503ad0f260f3822c878b19cc244848b073a01e401243c38942236a1dfc813129620543e886d6877b2e4449b8b94867b329c5984145867a0cfc0a280308777148436643b98cde1a8a1d6c6d904161b720e4c6ad0392163429383090d990e4e2a283c2870b0abc38686a68707129c546438197f217121bec14116010bde5a4844884bf1f444a5879681bf098c12f80df03ca0bda1bdc6850c06164c2f64371972a1514565436b865a09fa1b4c45114290d4e32385ea868f0ce433987308673128429088da8667118422d42df881e10542bd42d985be19d416c4257847a1e520dec05f08f5036611e82af148225b40ce831080cb036436c403988d60e6c24784650b95000e4bc895508b22d4c35c847903ca037c20187350e3a00743a787a90006019412b845b0379000e0018039122506f64aa845d037a1c42198cb4511ad0c46408804312ad0c1e1538cdb09c21394154c43b01fd09f6338837084f72e6c013826d88ae2bca135c193177908ee5b78024846705d40124087810e22ac45b84eb1139072635686cb0d920c1c56f41bd846616443e941558d06055425989ed12f208f415487eb0d4a17cc60c850482ab072446886fb119e13bc2cf8d7d0b0a093c22f85370452218c0de858f118a2bf4639882b104a1fb43d085af0b5a056c25d84bd02aa) (ReplayFast.packedGroup 6 0x10c320841709421222036c0ab10ee035461588d1045e0c3c1378151140a01544668663116603c444c812d102a204c4aa894b02b613ac45386ab0da218a40b48a01117a05b42c680e700da003c2378971158614d44024169919a05a445e88d90bf6109443141698be623340b681730b1a218c039806d0bf2006400784e3118904b646680d5045e02ac43b830f04de1a3434885f3025a05d40b98863052617e442688c509da0fdc006412d8be60c3c46688bd11b217ec4318007032a0a9c36840f1815621dc06a8c2b045e0c3c1378a05119a1f6c038884d01e21a3434885f30526218c0b281730476003c46c839d08d60ec40be8689081d03c645980ab10ee0c3c11780d5140a01e461588d104de204c4a580f10be605a4453853912de201418d817d025a163421c412d845e04b20b4c6ab08d21b440fb858d14ea04b41928dcc81e323340558877061e08bc502807901aa09bc0a8866301e2229c35586d10c52163450088bc81e3204c4a588150fa222cc46680ab10ee0c3c11780d5140a01e461588d104de054433286630a7225bc57c880501e212fc30a8a01117a163421140f1863602e416587d71111035611780ab10ee0c3c1378151119a199433184e901e222cc06a8ae10a2e1f6c5b781ef02ea229c4268863074a22f414986ff0bf61a444688a010a720efa078ca0500aa1c2c07840d5913208bc0558877140a03d42748055061e233433288b302b6258c3dd895512961e843f088150d1a035446880270dfe01fc29740d5815621dc1178a05061e09bc06a888901ea13a44668665130a088c4eb812d02ea05cc47f802510c6229c1f982930a720b0c1d683dc825b233445e88d90bf62bc443140d580aa1ab406a870b0dfe22cc46883250259056e332847a825b1ab42748665045e116c47a81e9017223fc57088a7113214e45b140ab919a19941178231046a222417f83250f3e116c05c80ab0e161bfc45988d1025a13a40ad81e7039a0d6c08f810915ee00c4049841d1a96159c3f187df13be252c24c83ad04021b720adc4e90cca23fc57088a7113214e43af87d50f7e1c8c5ee412d845e08c444480ab0dfe234438588b3064a116c35682ff0da207b431481cb045e155c462861d17461ffc41d899481570c9435682ff18aa02ac365407d861e18e42c68173025e0f6c0828364808708bc13781f715da190420980430a4e01f2021c8bd0c5205441178009008610bc66d895d118a23640c08a4b0fe62492078c30f04de13a42908adf113207bc0b7817506ca218c45e81310bf62134149872681ab0c3c4e686cb01ea1c1c2c681f7083219145db852e815f02bc491830b0d0e0a044e08351041e2a4424d851919f618d40d986f505be19c4339882f0c5e1b8c0218272815f1a1c140835d041e09bc0d98cea815710641af835d01e207cc012408b8ac614dc0ec8d4a80ff1aa461584190d950046254889900fe204c4ee80ab010620743f2894b102a1f4405785630022022c4688d4b13ae2eb40cb880481170a840418d6b1132024c0138687140e229c4c6853509d622244d2856680230a8405e84a9113201fc40989dd0156020c4a58815015e004404540ab8ac6082409e802711a1022e45e8d6b1132158c0558689131a022c117823d1666009c4538d3d09d6168a055ca0d0d521bfc196868706d6290c378408b85060cb44688d4b0451004600882a100fe20743f2881313ba20544aa80af095222642c6808b015619ac33886790b26165c1c0821a811712a444c80bd0ac6180401483cd114e04f429b84eb010629a42b3805510dd0046150807f1026277440a8955015e12a444c8563025a022c0ad8011114e04f41e684eb0106301c534408b80e62eba008c0d50116218c03f881d0fca204c4ee881b0e4a20544aa80af0952226405e88cd0ac6024c43b815b051e229c09e853709d62fec1108ba714de11742b383fd002210840d2856b01f606c40d681ff0ead022e431807f102a255405784a9113202f446685f30bf617e445e88c50b26022c055815b114e14dc2758221078e0f0452f89e882b7009c4ad8b328157163400685c500460e1c53784e909d6359c453408b847a0c3c0b484ed001901fe05780bd119a1a3434885f3051601fc003823d061e218c276826f0bf617e445e88c50b2605d4006407f8ac602f446684a9015e01fc6a588d10d220a2c44c868d0be635ac43b8b7310c6022c3358689118a23645fe800d025a02ac5818b070f3e222411889348157231404181a6811702f44668b7310c6005c2b184a9015e01fc6a588d10d220a2c44c868d0be635ac0558083011a022c0ad81a71189056e0cb835519e20a1c01840ab91a217cc4c68889046202ac49a88c48157065c684827f048e02aa03fc0bd119a1a4414586a90dfe0cb43438a070de2154c221823d04920af407f8877024e2dcc12e8863062601fc58140af8952226405e88cd0ac6024c46780af004e229c0e185370f9220545d0869101060a2c34389c1131a056c43b40af8ac612a445c88cf1ad6226405e88cd012623446a5870f012a1a34348828b015e1eec41287df08f61af42b3805504b60b9408f8877149209dc1af8007020b084467540af929627744c38a530dba0eb42b48209020a174c0574095902602544a583ac85671aa403b8c2b055a33346478ae084532634629835881bb)) (q (ReplayFast.packedGroup 6 0x7644a488b2824702ec16840db83c633f409c4087810e009c06d88d0823710fc08d408785d6036c0998123045e1adc0ef84a7010d048e4bc89550d6e22b409184a30962227c27a891e8267036c45f88d081b704cc3b180da826725e41758d830266036e4bc80db03362c2c459419b81b60a3444940db922a25e419880db0f020bac38688a70486081414582b9062e066c184431785d608c41308929049e20845bc8626840b036c453870d05d60814184897905d6226427a8a44861325e45a9889481b71e044bc82eb04620c2418b889111460cc4386834d108a036c23c885a869b1c344ea43318d6e021c54b431792f20bac12782bf062e1b5435b86bd1b462104043431792f20bac5a9430992f20bac184889716a62292184c2310b0609b43e9430192f22cbc621427d80aa09940a884f104fa173209cc5a502710abe55a86b8854f1a3440a895508ba2ab450b880c849305c459540a18c06028210bc30f03eb08f46b140a181a602820f4c20104ea01dc247418d80f216320bdc589046e1caa091c3310d7a235a086c6891682063206cc1f501e6009202cc5fd11a203c402c8605181a03645a781e881b30abc18787091996092408680d90cea029618b80a481b30c3c184826f088200ac675405991a203c418082af042e1a042d4823d12ea00641a680590a6a0a9c06c8c1f062234041a28579125e0ecc1378c15024605ec26f405991a201641a88837119e0d564bc8d7d12990d4636c88d0869b23440788d7d00b22d340438a8f119d085e606821686030abc20587091995085e5a681e99afa021c26988ce81e3234430580f1055e2abc10b826d03d20c045a688051072277c341823d0436020c24c4301895a0e120f4c0f1092a07a210bc0f1092a30340f4c60b047a0abc2238175060207a412540f181e2303426d8217111103c646880f10e9a226402c8b4d069a1b62078c49516b61c3404380f111a10d3641c87bf058e22ca078cb4d100a20e43df887701e228cc44c43018c160abc557839f072e248c1808024842f000410b869e860f11441cf83d88603135c180403980ee00e210bc70d000104ce10b8c47026507a6321841303d104ce11282af05720064183410d8e120abc187835d06ca04341a6813283d30a8c3408c8911de0ec46808d8d16820a0414181e900610c560a28cfa840719e42cd8599001e089a0c8c059062a0f4c468405980b2233c30e8681062a251202cc351113203c402c887700c21adc30e86810c8e0d541ac8203031635f40c8842a86ab0a8c1a8889901e2016443b80610c3a1a0426d898d114e020c58887bb13ba2e5202cc35106aa0c54483829d047a226405e861d0d02191c15380590bce17ac3388677032e219418880550eee0c6c480836d8e1a22ca02cc35106aa1adc6be831500b222641d387cb095a22ca1aac61d0d02191c18a859318f60a74557823d120e0d4444c84c311660d541b68db3068a25b4047878886db01543fb896d063624021aac61d0c8e0ec4559435190aa18721a5c98d17521c6a19ecae108ca07cc1d243158c0a18744688611017a191c189c67f045e0a8c19687030de21bd433a855f050600bc07f422d8cf612220e0cd01006218ac0c981c083f717e45aa869483e30cb434382a1026208a41af81f1152208b44c882810cea07ea184c30f01aa09ba139c6850e0a06c60eb81b0807300e40ba8775091a09c41cd8d22807309cc01c8276860f0e8430584a707b20f542198286808f0ddc0234301847a36ca01cc6790072348a13acae1062a09d212dc59704b509d62958ae10b1a05d418082750cf21554691430195c205d4295858d090e172c0b5825a85e71ac417142c7914e03c43da887683cb13ec39c40fb80a2295a06ec6ef03f6126a060c6b1048a2a142df40b391121b54367400389ea000a035c06b016500fe29b84ef102a204c40e897913ba1f9435e81e50fa2117c24c80dd0ace1f4c25e80fb007e1cd416380c085d32ee434842df8a96304216ac23d05a907ae24d86f4822307ac088800883d707ac088800a85bb19ac5ba42cb8e0a28aa161c9cb0ca22b4a092c659050103f607e81248053180c01442bb8d1a25ec48e42b589ea367a111c2230f350a9e14e823d0d020674140892f022f045c0484177827e05da143c3a11816114c4e185cd0046141212ec25703aa2abc12dc595001d0926259847e8367055c0d98786845f12b445f422982620a841b14221832e1a2406982888423348c13a420f865a0a7c1ae4201967e05b403841ff856e349a02fc50900be258a0f4c19d011d01f6348881512f2141c4f3807c83cf27d426288fc8397150c07e85668387180c050c0a11805000e4aa8003162106ce330866515a106c624d86f2835b16642cd87f6834f19cc3388397153903160ba839f0ea9014e04780c500a5012e013804a832b162c1c94163822a058a0b7cd2315d105a611e84ec825b11ac29f40d391e63632038c46b01a5003e038800e818b031400740c98192003a035c06b001d0146028800e81a711b40074045808a003a026c04d001d00ce019800e8017002c06940098012034a048c0090121041634785f910c503c605e884c81ab0d94082835e81572abc26b827080fb115c555869080db04c46044043845e02ac43b8a05061e09bc06a8c2b11a201b4385893308c219cc33481f700fa) (ReplayFast.packedGroup 6 0x1c45618c85095200641368079001e0ac4012426d862e2eea12bc2ab04ad00d62cb8034844f01c41a64223903a1f9405a8222807f20543e8897909de2bf4664803e812f1f8c415883915ca159435c86bd012e0ffc65641e9874607a2104c6870a9e30120e5cba905b105fe098829b05f20c94299414d895200e2090c66f0cea0372080c68f01e3093440a40d787be13cc25d40b5903a1f94409894b039502162cd85990162089a032c5fd010a01941518605170d021603280850e0620fc0a6408589660212059c569083e2fea042c8bf00cb22cc2398065010a303405988390f7e0b1a059c27902fe021604288b309fe234413c8065016a0c9405940858c0a22cc27f88d104f202142c983c0810b11cc45988d100ca13fc13c80b5054602140ce819f0d0603c4090839b114e020c080808f0762035c2f341018f12035e3238370810b234404282a4816b23443418197016a034c50c40b5964a0c6c6cf8825032220ca032c68300ca02d406b8cfb0c0e0d140d640b588e60162032c47300b211cc606826d11a20a7412782791166019430683bf04ad019613c88b309fe1a0c05a884d020222cc2398c0d04da229c13c88d109fe2784529831b0eee020c1048065156d0f060c883c0878b018400143c18db220dc4bc8294877f13fc2c088050d3a21da09cc139154e0e7c49143938aba1c0c34182a30132036c4c6844318c10bbe1778b7687171eec3bf8b7086bf1c540d486e086271754467412189b604841c940658f92277c4aa883914de11ec1c5806485f71a0c25389c48253036c19282fb029604a40d0422f83aa086a0e3c3d30c0a18443818bab029b0c4c1968703045e071c33a814c867704fc0d041db83b60d7a15bc6b100560cec0d5424184822ffa152c8890daa000213cc08b1165018e074811080b7016c03188f881331ac404c41c78d062eac151883f05020a0c417856081130a7c069827880eb01d415b808883270a9446f8284811b005c152806b0062064c0e28025073a0f64208848881030234040406b802e0a941df802518ba0e540e2818f11be01aa0e2c1c503de071a1dfc39d08960f621dcc2a5163d0e6e4688683131a0e4e02c80b287131b7c2e283d9143a190a1c2c80b0b710e0e11f899c857b00bc01582bc87031d0c3b78188848f312c2474117848e045a1bbc00f0f0a320a1b2c3a107aa0f642198bf506fe32120a6c683029905c6307852b0b1a05c21a8c67b0dfe0cb4602855317921f721a6c00f091500e603b803916d601c2198c30f126505ae248848d15c205ac03843198b322a72072c67b01c908ce1198d64862f119424743098cee1d14038430782e6183c5954305927e1b2c294895e8603105c2e18d6485d716542cb80b085a3191c30e818b8d12062a166c02f053e34044ec42b988762e7207cc0e301f10a5659786b8830312a4248401b850a0a0c0c0801a851b22d469f8537004e22a213ec16d0ef509be337866d17c601dc20a877084cb14a4570895f0c761b2a12ec4af0e31045e14281170501090e29184a107890296013830f0d521bfc052422d97b61fda108c5f91189083669180b104e1081610683c883e3218c3b388bc83d71164275896283cb348c33d84a900ee2a7a055cd230155078e24f8ba683bf1c140f84171965605c457041ad847a065c67d829919f219640d682708337141c42141658a6a251c36c416184ea123c1d1839b0f72084209cc60f02e609bc33c8a031a4504de098829f095e183c1f28017163e2ff40468307004a03cc07a83050062113c5a4806c82670a64307825c824705cc10b411d86422052081c63908c103de307825681cb31140b2807081c336341ca822c81b7091465b40c38d0e08f462840878a722012033c68d09d61164516404f91ae0b04027405d80520a3c34a4057847a2f8201dc4a10cda268a01bc0250a462682014c0e511a225e462182eb0d7a101402b80370462004c01d805d005211cc48e80db1ad61f4a014c8b3114e021c15f80e5049e2ccc4bc8c4305d618a43c08231113212945c688bd005209f43a5405d802600ec35b8087057e03941278b3312f2310c17586bd006e158c45c8a3b114e18a40a888bd00522caa02bc037010e1e443c0897905d608c4466884d0026310c35e803b0522151c02e805703c6101438e873901f21d843b6871314760584409813712960b444c280c2807700dc4bc8c4303c60bac35e840501ee079201bc78104620bac1328acf0f2225e462186bd080a038401d80670e3a1d843a7812305221f4c30d82cd05a2040c01b811d0185048e1188087007625e41758c430f020994180819b0c52048c42780610846226a091c09301ca021c46a897905d61af462184050f0208c413280e100ce1c5c3c68acf00260a52033c9790c66310a01dc3010f0208c4175826512f21af46218acf010e18cc01d847508aa0384274840500aa1c743a7806705222e7444d411d96a6019a07bc97905d61af427d8c43080a1e44118813901b61f4a072c087119a04cc38286b7049e0afc072828b051e0a44431884d065a04c411483d706be2f44115811d0632126c01881eb01ee10dc2bd40e5804e229c3c0892912f20bac62186bd09f60394202879105d608c409181390fa5048e2c886330245066e5aa88c682471e44590861b024504e625c8429026e2fb2099c2eb12f2)))) (q (q (q (ReplayFast.packedGroup 6 0x1f740d5807100a20de406481d305b603a4005816b069e0262064c059066e1f74343824505121ac40138023003e002c0b5838d0bc209cc66f84b5003214ea060c337048a1ac434380410512030457f8793133e085458b837d019206842c98c3f0b960de402840c9808204e2060c245066e1a1c02082890d6203040a3821505ae06aa060c687048a0cdc020828305121ac406481f90c86105c06087dd032e071c0db8a0e8183009c3588245066e1a1c1718163027e03a400580510cfa1a1c35882450192009c19b813f05c603a4005805103760104141828917de0d3c66f81db018106ee2db867c8193010406481bb038f1a1c122833705060a242f0834f16bd06ee0208245066e1a1c06481bb0d620b8c1418289004e058c09f81a1005e071a064c6870082120412283370d620b8c343804105060a240ed80c902c6071a064c245066e1a1c020828903b61ac417187dd0b26067c2e28031072e03220edc337048a1ac43438027005a00bc09f81a10caa164c21f838c838f0d3c2df41b784d20e1209cc6870901010619b82450d62009c020813905b5010601386b1048a0cdc020817704320e3415e8041004e1ac4122833702ee08643828b5e832316541bc85ca82ef06ac0e9801f0221010619b82450d62009c0aa81d100810556696813e80831ac4020813589361702020c8cf048a009c19b8063189a0a2c09a808300821a4440989dd027b020c013813c8083016401388a716960a3445a845f16ae1f244ef87d119da12f425d86330c321f4c5728041144d04fe16d817705c503ae1228027066e018c14f8c4c817b12a41b240b783b60d8a032c6a9060901660e380bd027e016405b888900ca1adc075405980b204fe3418611128a0192075c313000102f605e84a705461a0c1b686a2817b02f42b180eb114e129c151868313c602dc44482fb0a1622fc49e8001047a23440db8117027e28fc1a28283010606441b840eb894e0a8c34189e3016e222417d850b117e24f4000823d0d4a055407581b7057a157c08b813f068a28fa042c679010906de11e868310220ddc10d412988be2ae424c40b785460a7411282450d6602dc34184690cfa129c2858129036d08961c9822480c71ac40a38aff00c60bca112c287016e0a8c11282a5114e23445a788b309de0f0446842a58ec602da14ecadb016f02dc032c8cf00ca2262143c0b7119d058624781610746170c32941218fb208d40904189831204ec0028a3684ff0a6c11e87b902d2131a117c5970b2619ac17588df053608ba136c6610b4e1f0a132c3fb071d092640a881312f2252c32786d8848f26cc18d80d381a6300a113c20506b5088e35486ff15061a144d7855884431aa437f8265043f1aa437f8d1883c70eb411141bf852e08f414041b581061f720bbc0e9001105ae08a82b682a7065c354832d0dfe0dac08c82088073129414d8038828b183c124414380e23454113413980c60b8a090c4630fa5046e15082450219042e2fc864b0b160b0c4988993020e1e6a081c45112bd03b62bc871a81bb1a1438283cb09b206fc06e40d98d0a1c1433a8121079613640df40d1855604e2051c70b12560cc40fb864481371c2c187821702ea05cc048812f052e0352048c02515be040a046c297047a34041ad8441021600ac16a827f0d120cea040c11d0d1d01d6228852680d712a403a8079002e0234035867708d6112404483b680f3049c040406980c60b6a023c6911026261c03e88fc801b024401a83a10c02164c06889c3176e0ae403487f7044201e40488069001a011c04d821f0315026e04883b3173101a600686010b2601e464284a90742024455389c301a22edc15c83f5006a283c1d88a9d184201a40a1809b036a2b8c21e82d906f6087a006c0910c02164c4e183a101a22edc15c803500f2036433480a30b2603b430080d90cd2046c03c8c8509520e840488aa7138603445db82b907ea294400684df028a1ad206cc0910b26034c06c4143812218041d08a0f076201a40da85ea81db024406980ed012218042c989c3074203445db82b9006a01e43348143014700844b4806f0d56028c54e41438c02164c03c8c8509520e840488aa7138603445db82b90ea60882076c59301b301e45f240a398260fc204dc0f308ca0ae203dc535169a1acc653807a812318042c98079190a12a400c83a101a2283c4e18069012218e42c68ae1091e01bc06c80ed0286134434484ab09261b045b3832906c1024604d809080d301e468d83a10c02164c4e18069153a10c4605409b8c020e84507816d00f203442c989c3176e25a42478a51153a003a048c6010b2601e464284a9074203444e189e9176e25a412340798cf601e414580a30cda18042c9843b07420344507809b02ee17b41d38ae7101611a4038867302a2270c3148287003205ac25384a11a020a240488d2d0056054c1a8849282a7054c46988ab03c622da0a9c26d169621e40a9888a82d70e84300859302d60e22143c0a3074203443008593138612a45db8490814719b421d83a101a21804507809b02ee2f4c573867b050e028c689821e850f18042c989c3087619b41d080d1141e026c0bb8483090a2b9c03886730032312c1ec80f3050e24cc4b4426d8d22209c40a82e512f20b6c40440798c02164c3448125074203443008a0f0b26270c0cb819d02ee) (ReplayFast.packedGroup 6 0x1d9a052c70b0a4231540dd81c1014a1cc41dd81f914ea257c0b383e684b309643e1405b80b6098c2d0826c84b70a0c346422f902a097c4094163845e1b420afc7eb02c6057c4aa858503662dec3e98235101a11f412c8d2e846f04940e34163947a0a9200dc5f50c9215140b183ab0752096c5e2828b0036020c5ca812913be08dc11c883906bd096e40a88130ffa1f4c4a5817b0dc20c7418f825a854b057c39a429b88b213dc39b428f9ad621dc4448585046226fa112c2250061067e0e3819e836b070403888d1172215145ca831b036a2012141c059027200aa12dc239059224641f183e111d9063639488d0829b0a240a64161831a05820c0c39d030108ae011803681cb19b403880e5022f063c08b421f820e303a101c19d022d05c6192845a82a30e5418c400987060be416c8009036d040e38581510a4a040c29341518e16299c369822b15bd0516098863d0e16054432084130289054611581f914cd053610c82a2828b1c2c56f857e815b00341458293029a212a03dc20303820f0a037c28f10c500d6031806f015a05c415c80350742183c2e481510dbe237402a800d08760ce410f88770d22205440987811296098c11888d1100a01ec6bf406f817a183c1d0803511ba0a6a01ac0ad02e20ae401a86710b2a01bc3fb858d0d921b441a28bee815b003405e843b015a0a940a283c30536018c0f9c8d103db1a440ebc813129609e440241458c1e10ec1548c8500c610ec15489b700aa00d433886790b2a011414181f30a4605140f681f90c520b8405688cf10ee075c41141f3801a02b4152806309d202f41d081f30d22051412d4283815a02f414142a989d202b4152800d017a0e84250806303e6051412d82830d21096e4688815102625e44a588051a9e14f403d8a8a83e713a403180510c521a2c23281f304b61a4414583a484b7234440a881312f2252c35c8530815b183c21d83a1060e237433c825b091e02b434542a583b20aa422f82a48553003446242a580c60a9443b802703ae2d544b042a5817a0a6e031828390ee07a6148884c817b183c00680170179075e1188888837b08c40d8c0271119067e0db828d053906262ca8b1881570e7c1cb8923015608ca0c3c58b149629340c3818881ff0a0c07f419183d209fa0b3c1bb00a503fe117802481f7002c00480b0800b23ac3d98585123228dc002836f14aa17742fb8380814b06ec36586c9045e257a047c5010379014e1518dc30549013602686a90d0e014c016802f011d014e02686a91afa013433986710c5221dc0528657006218041258397073e171c0b68052814b21dc02686710ce61a1c05286010bcd029605280310c0203ea052c6290d0e18041258bd307620e7c2e3819d00a705d401284d700a50136196804d014a1bf40d840a5809a18a443b80ff00ca029207fc04d10ee18a437f859315861a1c3db86f30de217142f08dc6809b1a1c43b804d032206c437986f119f635f432a84c9158603fc0b38dc70fba00642f085e500e201a4224419183ae1a1c689833f011f195468e8d7c809b0cb402640858b36166411e829b11be336c042404d809a164c6be404d90ee0b1c0ce819f0c5208f40ec8d7d158601c4047849b0dce0aa415889c1009a03fc5e483b5032210d43b48340811f0b1c0ce8d7d15861a1c37c86550bc218bc4a08379011e2702163c687037d0aa639782a9138106c634281b0857b0034436403f88be205401f863119d902162c98084824b1a242cd819d024908064128c42816714dc05940af852e02ba04ac53d0129012e343804a83430c940d041778a4205da0b0c20102c1019637f8064827f165409f407f8dfe01fa15bc4b70d690ace25b852e801312dc004400b896e002a158c4b70a590aae25b83f0854b139445342a389ba229a14ec4e1114d0a362d888a685130fb445342878a2a229a141c51d114d09ce26688a6818f031c45340cd819a229a137c4cb114d09a628b88a684bb0fac453422f8a36229a112c551114d08662a688a6842b144c45342138a22229a104c50f114d080e28688a683b70fa445341c799ae229a0e0c469114d06ee35588a6836f1acc45341ab8f3e009a059c4eb016502be11e80ae80971ac402541a1854214ca064c02b0191065617682ee83270cb410441778d8a0cf20b5c29f0381058e22f8194808324240204037894200da0b0c27502c1035e22c80d682ab0ab4137414b9b1a064a029cd8d00a5051e12e83ce82830ca4640413f9a4608ba08dcd01023504e630483148113182404440f7853203da08cc29705a9044e2c9820280ff0c3c03f41118dfe0aca07dc68918f503ae37e821281d312841b440e799620102065c4df114d016602c80ca8087016402140c980b20cba04cc0591a7901a602c84b480c70164466405180b21c3a020c05911a500ae02c88d8804f030419b82450d621a1c0138051005601041448113042a067c16d82e301f603a4005405180a2018c5af80990232126c2644063848a009c19b80510d6201a40318c4d132e0914013833700a21ac4034815501d60504088802101ce34ec02c80c11afa34f2034c1ab02ee01a2028c13900b21a1c12283370512030435880510cfa052c0d581a10b3201146be8c1f1a7901463438245066e0a24358802700a206840a3813f02c60b8a028c687048a0cdc14186b1004e)) (q (ReplayFast.packedGroup 6 0x2e040374017811621dc00b80431179005e045802b10ee01bc148884d095e04c403c83e5002e0ee4041805508ae03243e183a7070e0f442278451006205ac01280f30599010e015804300b5022e43b8089011622f2044c06f05221a2404481970b3616640a5884c811f0c8c020408b90ee1a4440a805b008600a402c8087964a222202dc005119d010e348881512aa1e044bc878b0086198c02d407f90fa1b642e985d10f7901d627f825304a226ac0ad406b85be1e6a021c0430d21016e33085890b0e066c02d406794aa292c49882070fb1019629a8083033e063c59a404b89d20a52021c8150366010a023c5830586079a021c68d102a25e43c587eb05761cb439a8b7b137e08d4406825917e5000e001868c807b1a4440989dd12960b7c023400380062052002c00500c5006e095832b06c5001600286a9003600f426a80a3042d00f6002801b00fe30ac0ec803d056603d45d7403d800a006c14b892d185604440bb401b800a006c01e84d50dfe01aa01ec0050036135411088770dfe1aa436a8a83044609ec196803d0326043c05b82a100d2006403786911026277429a84970c020e9c17b401b800a21dc37f86d5008601bc033886b00962224118801b04f61f4c043401b800a21dc37f8067009601d4444823100861aa4435806f00ca0eec29082e512be105c00d8087902a07c203ac0050dfe019c035c6a90d0e0cb4378882f0992281a033c005140e1aa434386ff065a1bc42218877008601bc0ec8a83006204540f881ab102622f422f81988087001437f86a9065a1a1c01e813501d61364135892704521cf201eca070d521a1c37f832d0de2119c14f8153140d006e3c087d304c21154167400591a2006c0028075007a0c3c0c8813f175e085c13f805502da18e405883990b8a17cc02181bb02c5010e44c8067116500f603a8005003601ac01e82a11166010c04780a1011500f60358075000a0704134803c80d701d4002801b00d622cc43b88990a72116427582a10086021c431835916e61ab417f8245045d021e2cf82d1142501ae002887700d601bc006861d05d101d6002801b1166021c10b829702da010c04881bb038e01d4561808b918a022c6b589348123213400280870246218c149821702da2ebc02a8297047a006c45981eb113201d4334800d043618740418370810f00140438091011f023c1ac40918036213443b87131026252c00282d104f21b62043c01b1166213443b87131026252c40a8955000a1ed444c800d010d023e3cf824502e2031c066858d0f3a03fc139826f039a073c018828d075e062203ac275061e0584368406b806a001645e80750542010c002830f1846161400380591ad626fa002c0750542010c45e801b11661adc43b800500b2218c1ac800100de057417f81a10ece022c08f8815102620743c0894b13ba1f941d686dd06ea26a43cd80df05be1984500400580ea0a8402188bd003622cc0d180051166022c2c28877164a065c444806b11320a3c6b587bd0be61d041d3835280d718240354075917a006c459884d011e08f414b804300ea0164431868d0526204c4a5888108aa022c6b5880508be044c34481bb0cf901d6047830f003622cc0d18075000b00ac002868c811f006c42688bd11661adc43b87130522205440987810fa2252c4ee809100b2218c1ac800102ba1e7c05c83f5013234bc316838701be19940478899036a123c27489d304d1023e389881512aa0a44047815e8123006c459884d10ee1c4c409894b0346091c002c8131296206c3fc88150ffa22f4015861d118a06340438445100a15041038107000a04ec1c040758c1206b201dcd010219006e468803b00ea1cc40dd870b0392006c04d809111322314444887710c61164118806f03f5024639881bb0cd219d414f861d1132231402184590b161d1c3e9877d106e15145ca89ff0dc101d6468803b0e6206ec33a870b0392006c22f8899038601d443b806f0b9e19a4338888910c6151411880910f92205441b8b0d172a1a4c1d385f31866179c52f841d1826191c0d386e10066087c18e87570e8601843d6838b06e629b2048c2310a8a25543c087910fa21f14199829b170a035c2c880bf0e2e02ec1f0861f03520b4a03ac70b061e085c14b817501aa04bc048403b91a2006c01d88bd1ad621dc052806f052221342578145020500ee01d861d005601d4070cbb90d1901d60dd8213066100ee070803b0e1621dc03a806f0522149456f8409109904a62a282df17220eb418d879b1806185a070c8bd0252006c22f803b014b226443b80e109d2029402182a1053e213402c8a7a825304a4109803b00eb0a2c43b806f0522065c426870b0c1201d400b8103038a1902094c8bd003600ec10988991ad621dc070c70b0b0a02940218231053e222402c81f110c60bfc40a815d0da61fac4fc40a59102161443185ab00aa0184426813103fd00ee00d870b061e1a245d78217052e08f4051867101120354097813115762f6c00c842f0622118408c85710ae628441d983d080370d1c094886b014a1c2c2908c5511a222f444488c508be1284070801b0cd200ec4af83ba825307dc052870b0a42315446888bd111221dc2c282310a8a117c094872b0106204c25080e11a1201bc0f841f78a420cc4230821703ee090a0b3c059117a218c2c285ad1216) (ReplayFast.packedGroup 6 0xa5c11e8b4703820094659823b00460fcc01b86911162353440a88130e462c745728979129611dc03a83ad035d00960128000809f00042fa8025804a1a3a020c2e503e900fe284855a8053000414b823d110e17d40404025852e08f408e401d849e0002009c32d1805000603180130052000443b80d9004a016c00980010052037435881d9009e25844bc82b50145000602d800110ed005e10c844f00d9000602088d110ee005c1ac800108be1a444098987048a00fa000c01700ba0d640278691103a1d64409894b102a1e044aa80130002167c0148563109a218c6b5889914fe2624030807d00be13a41928065007a1c5c00e83ad0eca1ea429a80fd013a020c3ee839106ce067a032c2f101a90176468801700ba00a4098804f0d2220544bc835903420b945a9889880bb234400b801300520d6415086890262263408d81a1036e036c17e819d0412237c0e3814c809f004c0068000805300a402d401595fa0052014c029065a21dc009804f01a601ba027c02910ee07640098001001a1a4440a80cd113100a643b802900830224009402991a2004c0008691005221c404a82bc807f27744a5801308be04a2014c8b30082004c46880010d222054014803f003201e42c9800d0c0201ac03480b50a91010600988d100a20004348801705421a24006860100d60914192898d02362d0409288df016e0e5c05480a7069214ea01fcb250316220c3238b1c802f0104009401597d2224a009c05b118a21dc00a806f020a204c4a5881b0ff2218c009805d057e0304059401590ee00fc00a8291109a04dc43b803f0ac6005c015868d009e22f200ac1a310ee231401f856300261a442cf8815102620744aa89790052252c4ee8759111202f4426807f11320184066891d03b223446b58a3300fa26242748065072200543d4809f0ed603f2032c367075206940328a34817b004c09b803e8167042c46840758a962d9201fc05b10ee00fc0f4807503b222cc2778691102a25e40188d9e80eb21dc468803f109a075c389403f80b602cc0188075016621dc037803e80bb231444488630bf20172059c07503e601bc43b407f806a004a03ac0750daa076443b803100b601fc45984ef0b3e02f413d8899111200a454b88070f921f8441587bf016501fe015868d102a00a4444407590ee22cc02d80d703e623442cf80bd113201d404a868d118a13fc13c807e81af2344459802b0d1a204c4a589e480d72054014806b110500fe0ec8691102a00a44418537007d028e051886c81ab056413340cd92aa0f1458840c788b213d403e8691192215bc40a819512ed02d60db839f072e0bf44888817018e2bec146409789de1c8c29c80b50492025a051c0a3005221fa035c87f012a01aa03cc813129614e42778078800b001415b40c1800a0302064c00514f102fe00289688177001445c40b9800a039a028c00500a1029600288508147001444e40a1800a232204dc005116d026600288d681230014460408f800a18f2043c00510cd01ae002888c802722f400280010026023c0ec806b1192021c458406b802e11cc04781d910ee17d434788150122160c035409192f22cbc57e824c811f000446280050026000443b88cf11a200ac34788131296206c3fc881512f222cc3c58b15008e00ac34788131296150c402404f902a11cc1264013802e000443b804f0bea1a540478013002e000443b804f03b2117c00285f50fd6160c6be85af10ee25e43e982551b05023e0098017000221dc027808f0b06076422f88e4811f00140de404f800a158c239804f1191004e0008017002621dc2398563009f00ac08040278c6e1aec0f085ae8027001400088c90b0617d446b887b0026068c347881b10261fe44a58c27000a232446b868f1026252c40d87f9102a0b040278ab10db6041c3bc87b305861d0c3b787fd1786061c0904013802600042b1801708e621dc65980f10291004e002800110ce21ec65981491036204c3fc894b000a23242c188d70586309c1608ab10db6041c009879a8003001400081d9004e23040478087115d023e013800110ee258400288c10052221435880dc80d7117c002806a810f2cbc04c4027810e000443b81d9165e117c0028027111206641004087800a000443b81d90646117c348806b902629b40d8400191a20004020c87700b6021c3484001917a024404788770b9e005c2398001165e1a4440a89790d761ae4071878b103a1f9440989dd12961fac03585fb10ba010428187350f56026c2d986610b0e10b204dc1570b42095452387d280d71a4440a89790d761ae43c5881d0fca204c4ee894b0fd601042da85ad10ba198428189b3163a0b7c10587988083038c20080f90e7214f43d381a504c9000600280910d22204c4ee894b102a1e040008877058a353c36c83ad0dba01ac2c2804080d718b432680df0cca01aa048c005002e158c43b847300b20404467408f8d22016c43b808f010f20540148086811f22f443b80170116023c02c8090813323a457e409188e61a3c157881509de0932047c005011e022e597805a80f3078c4b74017802e018a018c005004d005e44c88bd006200ac00b887700b601e40ec845909ea27f401589790f0e1e2c15388b280f300ac45988d100870254346403190ee0224002805b002e1a441aa8814802f005c44c40258516))) (q (q (ReplayFast.packedGroup 6 0xd5c04d4015800e027c0008007002201ac12d4013800230bc60b8a00802300040038005051608f44e0806500220fe402d80010022001c11e801300560cb40ec868d102a25e40348705015e360c172820e802300040998001000e08f4002828b168e0394000823d002608ec0118037005601ec3464007800a001c00b805b0002005400f823d000e0014145802500760044226860107660e7c0a34011800208f4002828b004a00ec00a801911a2000400f813f113222cc00880950d1a17cc50e83b3170500964688001002a007c012801908a204fc04988c5113200cc001868d0412204c30e806d129625f200fc001047a08cc00f8754804b000400a813f003223444628899116600cc0214015800e001400a8017909a0a4c431401580b6024c0038059003201bc0008017000e0164346881512f20054002828b047a00ec0178131095e113c016804b0aed005600c80071112226402c8014802f016c00c800700b2005c34640198002001c002828b004a006411e8b47006a08cc01c80010a3e1284006845101d200a40968b3902da1f340fa4039800200140038035001a00e43468b2d015a218201cc035001a0014003802503ae006a01ac007000a009402c8039007d009600380050516000403b80790952308c0f2818502aa248c1858c1503020a14140828711a2020c18d83bc800f001c020800119f60c6c068823d0d1205042038197004a18241d9844f01162b741a185eb0c8e24ec2bd805b09d223c4468400780b6000401a803d03aa015456b892305ca05cc002828b000e03dc1cf80490ce20174314840d08ca109c0294035806a00f6444802b008e226400ac68d1036204c4a589dd08ae005405080990122160c01e401580561a3440d87f9102a25e44aa88130f062344015894b12f201d446280151179011e0008005008208f414580e5168e08ac11d4017902a25e400b4041808e23440008cfb063603442038197004a18241d9808b05ca17ac32380410db5011e000823d00ca2344002828b01ae2b5c099860f02e6095c172892317ee0e7c16e805d063618a42228041906e25e435d805a807f021c14980a4807300043468815007208f41458320807b00f44df403990be0a4c424402d8432089200dc8690526214a00ac477008d001602d8001005a006c002800d0c02034411e801d0002013414b832d17aa111c67581d90d2220544bc86bb002a0b94382835c805b006c002801d000207640268283005a025c01f402d803a000409c804d0072030c0ce829713820a0c0ec807102de0544641802d0556008c60a804100fd00e600089c10186076404f8067007d001600d8061001a00e400286290d2220544bc808d0d71018604780048073001400d8001011e0344300823d017e18a434482970602049401c82330192069c348881512f21aec1728057041a1fdc00c8349023100e60008297046e2b0a002c00100360a5c042800100360014348881512f2204c14b823d165e0a546c180e305ca009403082ed10c622f444c8d6b02ce22040bd8239101900963048038802f02ec14a4005802e006c0068b2f004a00140008689047a0a5c03e80710cfa269c0be40258002070400d800d165e005c14b807d0112016460f807f055e003c17284e902a207d4014828900490226000823d080e08ec0ed839d08960a1c20d40858c0202ac125407d8d12080a00bc0010036001c11e808500fa022402c8b2f002e0abc046c4f5113102260008601049603142e340178002006c156823d007601f40038059165e0abc2748017017501f60008007001a308c02c808880c3000442b88850bf60c8201fc0610d2100e60d68000804b05e40f7808c8037016c012807d0072027405180010e0a08f414b832d0186270401f80af17ee08cc165801b02e60cec1cf8c83005e08741db856d0de9028e012809f00f9025e04b8000813f000400381de8103000414c81168073009403e809d00021c144e08039007e08cc0118080813b009403e80010056025e3828297065a02bc1ae808985ca01fa040c51f08a2128401b8bc90ae901fe347897b1b0501f64598025000207644e080830d22204c4ee8b8a80d325e4034407b90262774000813d138101e600083a100ee12a44db849100e20c24232824080df000c44c406b902a25e400081d9018627040338069965e0052033c00100ee288c60f4065800e0002030c81512f20052019c0010be617e412b8862804b016c468803303da22240128061118a031c44c406180020a5c11e8039168e08cc01183a30c3a00dc01a84a100320dfc2a28750806700040f68025052e01ec0198021003e04bc186821502d2015c56b8af50bde1a440e388131296000400f8297100a111429a831b053a06e43348a91037d00ce0008025111207b4119820900f6114430e80330c5210340b28001019601b42bc89a700ad00ce0008451073e0824067841b03b609741db805d028e17cc4a380330c3a111418f869110361fe446288630306019a02ec00102e62d62027c21110c500fe0008297047a007c18680ef15ae127201ec17b0bea1fe411c82df00cd0096012805a805300042508142804b22f4014804f1196009444b869100fa115c40a881312f2252c4c38477007e2ddc5be803c804b000414b823d168e01740128cb30476039401180370d22025c458405d8002) (ReplayFast.packedGroup 4 0x6dc0028017000e1a24010834a8013004c0048689000e001400b802100760c944c6888f039500265978013000e001400c80090d1200e40698081066a320c0078c31003d004e01f801310d62cbc00282bf0d1a30bc40a87eb12f21ff414a84f909f60072009c005036e004c00b8817111e00ea00ec01d004e077445d88c31a86188a009cb2f000a00644358009002622f201fc031000900061198000807b015c000403b83ea0002007c00f0001007600e82f4807333e4000403795ea000201ac01d195900ce1818000805f2f64000402d92d60002014cac3000100963a4800080430a5c000401f84e2000200cc23f0001005e17c8000802b05d4000401182da0002004c2990001001e0008005047e0be4156800909fa09f40fe8271004202c400381d90d6225cc193800b0706049c11340078002001411f82f9001207f4003400980020014032800700020ab417c81d90d6225cc1938383111e081413b835b00e6049c07d400782fe0194002805100020ab417c8325060606841ae8127040a205c16c8009036e2eec00580b0800b00140038011002d001e02d8001002a04fc0038687047a2b64002828b00322f546728cbe8033000400a813f003200cc4624019800e076400c809300dd006603c80158002004400381d9002a02e44e081df0106)) (q (ReplayFast.packedGroup 3 0xc44c4011800a005c0038689004200cc01e8037045a2632005c0190386005c3448021064a00cc01e803b002626345a0801119d61fdc0e9835b05b204240054001800200240028019036e164c3448029038e00440ce814f03a218041f7400f8002003400440018002234434784731026252c00288050a8a003a000c8d111321a3c409894b00120014402861d0a6a2f0c0e081b7002e00cc01e803b00021c6c0088045036e0a1c12e82a28027008c00a802e801f06dc0028017000e03b401e40038d1e20544bc8955000a0afc27a845916a6000c15782e700be100c01a400980b60024346881512f20a540468013000a) (ReplayFast.packedGroup 2 0xc600040018011000e000600280590001001e0068002800b0014592800380060004002802d009d000e0158001800a00c402d800100120014001800b0002000c0048007000a00b400d861d01c1000e00281b70516001c00b8025064a1c6c40b8ba909820df2000c001001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458785 : (runProg 6 (evenMask 217) (s2458785,get4 s2458785 0) p2458785).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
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
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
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
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h44 h53 h56 h58 h59 h61 h64 h91 h96 h100 h107 h120 h122
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u36 := (R u100 Z1799 100)
  have u117 := (R u53 Z2700 53)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3931 u56 56) u120 120)
  have u66 := (R (R Z3932 u56 56) u120 120)
  have u3 := (R (R Z3971 u56 56) u120 120)
  have u67 := (R (R Z3972 u56 56) u120 120)
  have u8 := (R (R Z4007 u56 56) u120 120)
  have u72 := (R (R Z4008 u56 56) u120 120)
  have u43 := (R (R (R Z4128 u56 56) u107 107) u120 120)
  have good : Claims4 f s2458785 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3823,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u7 Z1120 7),(R u6 Z1923 6),(R u100 Z2676 100)⟩,⟨⟨(R Z473 u66 66),Z4081,(R Z473 u66 66),(R Z473 u66 66)⟩,(R u91 Z1370 91),(R (R Z2143 u44 44) u58 58),(R u121 Z3027 121)⟩,⟨(R u7 Z697 7),Z1512,Z2342,Z3296⟩,⟨Z898,(R u65 Z1682 65),Z2488,Z3564⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3866,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1158,(R u7 Z1965 7),(R (R u53 Z2721 53) u61 61)⟩,⟨⟨Z554,Z4132,Z554,Z554⟩,(R u96 (R u91 Z1407 91) 96),(R u100 Z2260 100),(R Z3100 u122 122)⟩,⟨Z752,(R (R Z1555 u27 27) u32 32),Z2367,Z3331⟩,⟨(R Z947 u67 67),(R u100 Z1733 100),Z2545,Z3620⟩⟩,⟨⟨⟨(R u1 Z385 1),Z4015,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u121 Z1251 121),(R u71 Z2003 71),(R (R Z2802 u117 117) u120 120)⟩,⟨⟨(R Z601 u5 5),Z4151,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1430,Z2303,Z3186⟩,⟨(R u65 Z824 65),(R u96 Z1614 96),Z2390,Z3384⟩,⟨Z998,(R u100 Z1834 100),Z2583,Z3712⟩⟩,⟨⟨⟨Z437,Z4042,Z437,Z437⟩,(R Z1292 u58 58),(R u57 (R u43 Z2078 43) 57),(R u57 Z2926 57)⟩,⟨(R u6 Z651 6),Z1479,Z2325,(R (R Z3237 u59 59) u61 61)⟩,⟨(R Z868 u2 2),(R u96 Z1637 96),(R Z2433 u107 107),Z3446⟩,⟨(R u6 Z1074 6),(R u53 Z1866 53),Z2627,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3837,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1129 7),(R u70 Z1938 70),(R u100 Z2683 100)⟩,⟨⟨Z501,(R (R Z4086 u56 56) u120 120),Z501,Z501⟩,(R u91 Z1374 91),(R Z2164 u122 122),(R u121 (R u91 Z3040 91) 121)⟩,⟨(R u71 Z714 71),Z1517,Z2348,(R u96 Z3303 96)⟩,⟨(R (R Z919 u3 3) u27 27),Z1698,(R u57 Z2497 57),Z3570⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3875,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u96 Z1194 96),(R u7 Z1974 7),Z2753⟩,⟨⟨Z560,Z4137,Z560,Z560⟩,(R u91 Z1411 91),(R u100 Z2264 100),(R u121 Z3132 121)⟩,⟨Z772,(R u96 (R u91 Z1565 91) 96),Z2372,Z3339⟩,⟨Z972,(R u43 Z1760 43),Z2554,Z3641⟩⟩,⟨⟨⟨(R u65 Z403 65),Z4025,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u121 (R u91 Z1258 91) 121),(R (R (R Z2034 u8 8) u36 36) u56 56),(R u53 Z2817 53)⟩,⟨⟨Z618,Z4156,Z618,Z618⟩,Z1439,Z2307,(R Z3205 u122 122)⟩,⟨(R u65 Z832 65),(R u96 Z1620 96),(R u43 Z2399 43),Z3390⟩,⟨Z1003,(R u100 Z1841 100),(R Z2591 u122 122),Z3718⟩⟩,⟨⟨⟨Z450,Z4047,Z450,Z450⟩,Z1306,(R u121 Z2096 121),(R u121 Z2935 121)⟩,⟨(R u70 Z667 70),Z1487,Z2329,Z3254⟩,⟨Z876,(R u1 Z1644 1),(R (R Z2460 u44 44) u64 64),Z3473⟩,⟨(R u70 Z1089 70),Z1880,Z2642,Z3775⟩⟩⟩,⟨⟨⟨⟨Z141,Z3854,Z141,Z141⟩,(R u71 Z1144 71),(R u70 Z1946 70),(R u100 Z2693 100)⟩,⟨⟨(R (R Z522 u67 67) u107 107),Z4114,(R (R Z522 u67 67) u107 107),(R (R Z522 u67 67) u107 107)⟩,Z1391,(R Z2169 u122 122),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨(R u71 Z723 71),(R u96 Z1522 96),Z2358,Z3317⟩,⟨Z928,(R (R Z1716 u2 2) u36 36),(R u57 (R u53 Z2506 53) 57),Z3591⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3879,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u57 Z1223 57),(R u71 Z1988 71),(R u53 Z2761 53)⟩,⟨⟨Z574,Z4141,Z574,Z574⟩,Z1415,Z2268,(R u121 Z3144 121)⟩,⟨(R u96 Z784 96),(R u96 Z1570 96),Z2378,Z3353⟩,⟨Z977,(R u100 Z1775 100),(R Z2565 u58 58),Z3661⟩⟩,⟨⟨⟨(R u65 Z412 65),Z4030,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1270,(R u100 Z2048 100),Z2823⟩,⟨⟨(R Z627 u69 69),(R (R Z4164 u56 56) u120 120),(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1453 u61 61),Z2313,(R Z3209 u122 122)⟩,⟨Z845,(R u96 Z1627 96),Z2412,Z3422⟩,⟨Z1041,(R u100 Z1847 100),Z2595,Z3733⟩⟩,⟨⟨⟨Z457,Z4055,Z457,Z457⟩,(R Z1318 u122 122),(R u121 Z2109 121),(R u121 Z2939 121)⟩,⟨(R u70 Z674 70),Z1499,Z2333,Z3259⟩,⟨Z884,(R u1 Z1655 1),Z2474,Z3505⟩,⟨(R u70 Z1097 70),(R (R Z1902 u69 69) u117 117),Z2646,Z3782⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3861,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u71 Z1152 71),(R u70 Z1951 70),(R u53 Z2706 53)⟩,⟨⟨Z533,(R (R Z4119 u56 56) u120 120),Z533,Z533⟩,(R u91 Z1403 91),(R (R (R u43 Z2193 43) u44 44) u59 59),Z3095⟩,⟨(R u71 Z730 71),Z1532,Z2362,Z3321⟩,⟨(R u91 Z935 91),Z1725,(R u121 Z2528 121),Z3606⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3883,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u57 Z1235 57),(R u71 Z1997 71),Z2796⟩,⟨⟨Z580,Z4146,Z580,Z580⟩,(R u96 Z1419 96),Z2283,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨(R u1 Z802 1),Z1575,Z2385,Z3375⟩,⟨Z982,(R u100 Z1827 100),Z2570,Z3696⟩⟩,⟨⟨⟨Z425,Z4037,Z425,Z425⟩,Z1277,(R u57 Z2070 57),(R (R Z2853 u117 117) u120 120)⟩,⟨(R u6 Z638 6),Z1475,Z2318,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨Z856,(R u96 Z1633 96),Z2424,Z3437⟩,⟨Z1057,(R u100 Z1851 100),(R Z2616 u59 59),Z3746⟩⟩,⟨⟨⟨Z466,Z4060,Z466,Z466⟩,(R u91 Z1356 91),(R (R Z2138 u44 44) u58 58),(R u121 Z2943 121)⟩,⟨(R u7 Z688 7),(R u96 Z1508 96),Z2337,Z3263⟩,⟨(R Z894 u66 66),(R u65 Z1675 65),Z2484,Z3545⟩,⟨(R u70 Z1103 70),(R u6 Z1915 6),Z2656,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3830,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u7 Z1124 7),(R u6 Z1924 6),Z2677⟩,⟨⟨Z474,Z4082,Z474,Z474⟩,(R u91 Z1371 91),Z2147,(R u121 (R u91 Z3029 91) 121)⟩,⟨(R u7 Z700 7),Z1513,Z2343,(R u96 Z3297 96)⟩,⟨Z902,(R u65 Z1685 65),(R u57 Z2490 57),Z3566⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3868,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1163,(R u7 Z1967 7),(R (R u53 Z2722 53) u61 61)⟩,⟨⟨Z556,Z4133,Z556,Z556⟩,(R u96 (R u91 Z1408 91) 96),Z2261,(R Z3101 u122 122)⟩,⟨(R (R Z760 u8 8) u32 32),(R (R Z1559 u27 27) u32 32),Z2368,Z3333⟩,⟨Z951,Z1736,Z2547,Z3632⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4021,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u121 Z1252 121),(R u71 Z2004 71),(R (R Z2803 u117 117) u120 120)⟩,⟨⟨(R Z602 u5 5),Z4152,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1431,Z2304,Z3192⟩,⟨(R u65 Z826 65),(R u96 Z1616 96),Z2392,Z3385⟩,⟨Z999,(R u100 Z1837 100),Z2586,Z3713⟩⟩,⟨⟨⟨Z440,(R (R Z4044 u56 56) u120 120),Z440,Z440⟩,(R Z1293 u58 58),(R u57 (R u43 Z2080 43) 57),(R u57 Z2927 57)⟩,⟨(R u6 Z653 6),Z1480,Z2326,Z3242⟩,⟨Z872,(R u96 Z1638 96),Z2435,Z3469⟩,⟨(R u6 Z1076 6),(R u53 Z1869 53),Z2633,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3839,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1130 7),(R u70 Z1940 70),(R u100 Z2687 100)⟩,⟨⟨(R u91 Z503 91),Z4087,(R u91 Z503 91),(R u91 Z503 91)⟩,Z1375,(R Z2166 u122 122),Z3052⟩,⟨(R u71 Z717 71),(R u96 Z1518 96),Z2351,(R u96 Z3306 96)⟩,⟨(R (R Z924 u3 3) u27 27),Z1701,(R u57 (R u53 Z2499 53) 57),Z3581⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3876,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u96 Z1200 96),(R u7 Z1976 7),(R u53 Z2758 53)⟩,⟨⟨Z566,Z4138,Z566,Z566⟩,(R u96 Z1412 96),Z2265,(R u121 Z3137 121)⟩,⟨(R u96 Z775 96),(R u96 (R u91 Z1566 91) 96),Z2374,Z3341⟩,⟨Z973,(R u43 Z1763 43),Z2557,Z3642⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4026,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u121 Z1260 121),(R u100 Z2038 100),(R u53 Z2819 53)⟩,⟨⟨Z619,Z4157,Z619,Z619⟩,Z1440,Z2309,(R Z3206 u122 122)⟩,⟨(R u65 Z834 65),(R u96 Z1622 96),(R u43 Z2401 43),Z3413⟩,⟨Z1004,(R u100 Z1842 100),(R Z2592 u122 122),Z3719⟩⟩,⟨⟨⟨Z451,Z4049,Z451,Z451⟩,Z1309,(R u121 Z2098 121),(R u121 Z2936 121)⟩,⟨(R u70 Z668 70),Z1488,Z2330,Z3255⟩,⟨Z878,(R u1 Z1647 1),(R (R Z2461 u44 44) u64 64),Z3475⟩,⟨(R u70 Z1091 70),Z1883,Z2643,Z3776⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),Z3858,(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36)⟩,(R u71 Z1146 71),(R u70 Z1947 70),(R Z2695 u120 120)⟩,⟨⟨Z527,Z4115,Z527,Z527⟩,Z1395,(R u43 Z2181 43),(R (R (R Z3076 u44 44) u58 58) u59 59)⟩,⟨(R u71 Z726 71),(R u96 Z1523 96),Z2359,Z3318⟩,⟨(R u91 Z929 91),(R u100 Z1720 100),(R u121 Z2516 121),Z3595⟩⟩,⟨⟨⟨Z368,Z3880,Z368,Z368⟩,(R u57 Z1225 57),(R u71 Z1991 71),(R u53 Z2762 53)⟩,⟨⟨Z577,(R (R Z4143 u56 56) u120 120),Z577,Z577⟩,Z1416,(R u100 Z2269 100),(R u121 Z3150 121)⟩,⟨(R Z787 u72 72),(R u91 Z1571 91),Z2381,Z3359⟩,⟨Z978,(R u100 Z1778 100),(R Z2566 u58 58),Z3663⟩⟩,⟨⟨⟨Z417,Z4031,Z417,Z417⟩,Z1272,(R (R Z2061 u72 72) u120 120),Z2824⟩,⟨⟨(R Z628 u69 69),Z4165,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1454 u61 61),Z2315,(R Z3210 u122 122)⟩,⟨Z847,(R u96 Z1628 96),Z2416,Z3424⟩,⟨(R (R Z1053 u69 69) u117 117),(R u100 Z1848 100),Z2600,Z3735⟩⟩,⟨⟨⟨Z459,Z4056,Z459,Z459⟩,(R Z1319 u122 122),Z2117,(R u121 Z2940 121)⟩,⟨(R u70 Z676 70),Z1500,Z2334,Z3260⟩,⟨Z886,(R u1 Z1656 1),Z2476,Z3509⟩,⟨(R u70 Z1099 70),Z1905,Z2647,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3862,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u71 Z1153 71),Z1952,(R u53 Z2707 53)⟩,⟨⟨Z538,Z4120,Z538,Z538⟩,(R u91 Z1404 91),(R (R (R u43 Z2194 43) u44 44) u59 59),Z3096⟩,⟨(R u71 Z732 71),Z1534,Z2363,Z3323⟩,⟨Z937,Z1727,(R u121 Z2529 121),Z3610⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3884,(R u1 Z377 1),(R u1 Z377 1)⟩,(R Z1237 u27 27),(R u71 Z1999 71),Z2797⟩,⟨⟨Z590,Z4147,Z590,Z590⟩,(R u96 Z1420 96),(R Z2297 u61 61),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨(R u1 Z804 1),Z1576,(R u43 Z2387 43),Z3376⟩,⟨Z986,(R u100 Z1828 100),Z2571,Z3707⟩⟩,⟨⟨⟨Z431,Z4039,Z431,Z431⟩,Z1281,(R u57 Z2072 57),(R (R Z2854 u117 117) u120 120)⟩,⟨(R u6 Z644 6),Z1476,Z2320,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨Z858,(R u96 Z1634 96),(R Z2429 u107 107),Z3441⟩,⟨(R u6 Z1063 6),Z1852,(R Z2618 u59 59),Z3749⟩⟩,⟨⟨⟨(R Z468 u66 66),Z4061,(R Z468 u66 66),(R Z468 u66 66)⟩,(R u91 Z1365 91),(R (R Z2140 u44 44) u58 58),(R u121 Z2944 121)⟩,⟨(R u7 Z691 7),(R u96 Z1509 96),Z2339,Z3291⟩,⟨(R Z895 u66 66),(R u65 Z1676 65),Z2485,Z3550⟩,⟨Z1105,(R u6 Z1918 6),Z2662,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3833,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u7 Z1126 7),(R u6 Z1925 6),(R u100 Z2681 100)⟩,⟨⟨(R u43 Z478 43),Z4083,(R u43 Z478 43),(R u43 Z478 43)⟩,(R u91 Z1372 91),Z2150,(R u121 Z3036 121)⟩,⟨(R u7 Z703 7),Z1514,Z2345,(R u96 Z3300 96)⟩,⟨Z905,Z1687,(R u57 (R u53 Z2493 53) 57),Z3568⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3873,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R (R (R Z1187 u8 8) u32 32) u56 56),(R u7 Z1968 7),(R (R u53 Z2725 53) u61 61)⟩,⟨⟨Z557,Z4134,Z557,Z557⟩,(R u91 Z1409 91),Z2262,(R Z3102 u122 122)⟩,⟨(R (R Z763 u8 8) u32 32),(R u96 (R u91 Z1561 91) 96),Z2369,Z3335⟩,⟨Z953,(R Z1744 u66 66),Z2548,Z3633⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4023,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u121 (R u91 Z1255 91) 121),Z2005,(R Z2804 u117 117)⟩,⟨⟨Z607,(R (R Z4154 u56 56) u120 120),Z607,Z607⟩,Z1433,Z2305,Z3198⟩,⟨(R u65 Z828 65),(R u96 Z1617 96),(R u43 Z2394 43),Z3386⟩,⟨Z1001,(R u100 Z1839 100),(R Z2588 u122 122),Z3715⟩⟩,⟨⟨⟨(R Z442 u2 2),Z4045,(R Z442 u2 2),(R Z442 u2 2)⟩,(R Z1294 u58 58),(R u57 Z2081 57),(R u57 Z2928 57)⟩,⟨(R u70 Z661 70),Z1481,Z2327,Z3243⟩,⟨Z873,(R u96 Z1639 96),(R (R Z2456 u44 44) u64 64),Z3470⟩,⟨(R u6 Z1077 6),(R Z1874 u5 5),Z2639,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3840,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1139 71),(R u70 Z1941 70),Z2688⟩,⟨⟨(R u91 Z506 91),Z4088,(R u91 Z506 91),(R u91 Z506 91)⟩,Z1389,(R Z2167 u122 122),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨(R u71 Z720 71),(R u96 Z1519 96),Z2356,(R u96 Z3309 96)⟩,⟨Z925,Z1710,(R u57 Z2503 57),Z3582⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3877,(R u71 Z312 71),(R u71 Z312 71)⟩,(R (R Z1212 u72 72) u120 120),(R u7 Z1977 7),(R u53 Z2759 53)⟩,⟨⟨Z567,Z4139,Z567,Z567⟩,(R u96 Z1413 96),(R u100 Z2266 100),(R u121 Z3138 121)⟩,⟨(R u96 Z777 96),(R u96 (R u91 Z1567 91) 96),Z2376,Z3351⟩,⟨Z975,(R (R Z1769 u3 3) u36 36),(R Z2562 u58 58),Z3645⟩⟩,⟨⟨⟨(R u65 Z409 65),(R (R Z4028 u56 56) u120 120),(R u65 Z409 65),(R u65 Z409 65)⟩,(R u121 Z1261 121),Z2039,(R u53 Z2820 53)⟩,⟨⟨Z622,(R (R Z4162 u56 56) u120 120),Z622,Z622⟩,(R Z1450 u61 61),Z2311,(R Z3207 u122 122)⟩,⟨(R u65 Z837 65),(R u96 Z1623 96),Z2410,Z3415⟩,⟨Z1032,(R u100 Z1845 100),(R Z2593 u122 122),Z3721⟩⟩,⟨⟨⟨Z453,Z4052,Z453,Z453⟩,Z1312,(R u121 Z2100 121),(R u121 Z2937 121)⟩,⟨(R u70 Z670 70),Z1490,Z2331,Z3257⟩,⟨Z880,(R u1 Z1650 1),Z2468,Z3491⟩,⟨(R u70 Z1093 70),Z1889,Z2644,Z3778⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),Z3859,(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36)⟩,(R u71 Z1148 71),(R u70 Z1949 70),(R u53 Z2703 53)⟩,⟨⟨Z528,Z4116,Z528,Z528⟩,(R (R Z1400 u27 27) u32 32),(R u43 Z2188 43),(R (R (R Z3078 u44 44) u58 58) u64 64)⟩,⟨(R u71 Z727 71),Z1525,Z2360,Z3319⟩,⟨Z931,(R u100 Z1721 100),(R u121 Z2522 121),Z3596⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3881,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u57 Z1226 57),(R u71 Z1993 71),Z2770⟩,⟨⟨Z578,Z4144,Z578,Z578⟩,Z1417,(R Z2272 u107 107),(R Z3155 u117 117)⟩,⟨Z792,(R u91 Z1572 91),Z2382,Z3372⟩,⟨Z980,Z1784,(R Z2567 u58 58),Z3689⟩⟩,⟨⟨⟨Z421,Z4032,Z421,Z421⟩,Z1274,Z2064,Z2849⟩,⟨⟨Z633,Z4166,Z633,Z633⟩,Z1460,Z2316,Z3211⟩,⟨Z849,(R u96 Z1629 96),Z2418,Z3425⟩,⟨(R (R Z1054 u69 69) u117 117),(R u100 Z1849 100),Z2606,Z3737⟩⟩,⟨⟨⟨Z460,Z4057,Z460,Z460⟩,(R Z1320 u122 122),Z2124,(R u121 Z2941 121)⟩,⟨(R u70 Z677 70),(R Z1502 u32 32),Z2335,Z3261⟩,⟨Z889,(R u1 Z1659 1),Z2482,Z3510⟩,⟨(R u70 Z1100 70),(R u6 Z1909 6),Z2649,Z3786⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3863,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u71 Z1155 71),Z1958,(R u53 Z2712 53)⟩,⟨⟨(R Z550 u44 44),Z4121,(R Z550 u44 44),(R Z550 u44 44)⟩,(R u91 Z1405 91),(R (R (R u43 Z2195 43) u44 44) u59 59),Z3098⟩,⟨Z735,Z1549,Z2365,Z3327⟩,⟨(R u91 Z939 91),(R u100 Z1730 100),(R Z2537 u117 117),Z3611⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3885,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u121 (R u91 Z1246 91) 121),(R u71 Z2000 71),(R (R Z2800 u117 117) u120 120)⟩,⟨⟨Z596,(R (R Z4149 u56 56) u120 120),Z596,Z596⟩,Z1421,(R Z2299 u61 61),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨(R u1 Z811 1),(R u91 Z1578 91),(R u43 Z2388 43),Z3380⟩,⟨Z990,(R u100 Z1830 100),Z2579,Z3708⟩⟩,⟨⟨⟨Z433,Z4040,Z433,Z433⟩,Z1283,(R u57 Z2074 57),(R (R Z2855 u117 117) u120 120)⟩,⟨(R u6 Z647 6),Z1477,Z2323,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨Z860,(R u96 Z1635 96),(R Z2430 u107 107),Z3443⟩,⟨(R u6 Z1065 6),(R u53 Z1858 53),(R Z2620 u59 59),Z3756⟩⟩,⟨⟨⟨(R Z469 u66 66),Z4062,(R Z469 u66 66),(R Z469 u66 66)⟩,(R u91 Z1368 91),(R (R Z2141 u44 44) u58 58),(R (R u121 Z2945 121) u122 122)⟩,⟨(R u7 Z694 7),(R u96 Z1510 96),Z2340,Z3293⟩,⟨(R Z896 u66 66),(R u65 Z1679 65),Z2486,Z3559⟩,⟨Z1110,(R u6 Z1920 6),(R (R Z2668 u36 36) u56 56),Z3803⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3835,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u7 Z1127 7),(R u70 Z1935 70),Z2682⟩,⟨⟨(R (R Z495 u3 3) u27 27),Z4084,(R (R Z495 u3 3) u27 27),(R (R Z495 u3 3) u27 27)⟩,(R u91 Z1373 91),Z2161,(R u121 (R u91 Z3038 91) 121)⟩,⟨(R u7 Z706 7),Z1516,Z2346,Z3302⟩,⟨Z911,Z1693,(R u57 Z2496 57),Z3569⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3874,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u96 Z1191 96),(R u7 Z1971 7),(R (R u53 Z2726 53) u61 61)⟩,⟨⟨Z558,(R (R Z4136 u56 56) u120 120),Z558,Z558⟩,(R u91 Z1410 91),(R u100 Z2263 100),(R Z3104 u122 122)⟩,⟨(R u96 Z771 96),(R u96 Z1564 96),Z2371,Z3337⟩,⟨Z966,Z1746,Z2551,Z3635⟩⟩,⟨⟨⟨(R u65 Z402 65),Z4024,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u121 (R u91 Z1257 91) 121),Z2011,Z2806⟩,⟨⟨Z616,Z4155,Z616,Z616⟩,Z1434,Z2306,Z3204⟩,⟨(R u65 Z830 65),(R u96 Z1619 96),Z2396,Z3388⟩,⟨Z1002,(R u100 Z1840 100),(R Z2589 u122 122),Z3716⟩⟩,⟨⟨⟨(R Z443 u2 2),Z4046,(R Z443 u2 2),(R Z443 u2 2)⟩,(R Z1295 u58 58),(R u57 Z2083 57),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨(R u70 Z664 70),Z1486,Z2328,Z3245⟩,⟨Z875,Z1640,(R (R Z2458 u44 44) u64 64),Z3472⟩,⟨(R u70 Z1086 70),Z1879,Z2641,Z3763⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3841,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u71 Z1142 71),(R u70 Z1944 70),(R u100 Z2689 100)⟩,⟨⟨(R u91 Z512 91),Z4089,(R u91 Z512 91),(R u91 Z512 91)⟩,Z1390,(R Z2168 u122 122),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨(R u71 Z721 71),(R u96 Z1520 96),Z2357,(R Z3311 u120 120)⟩,⟨(R u91 Z926 91),(R (R Z1715 u2 2) u36 36),(R u57 (R u53 Z2505 53) 57),Z3589⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3878,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1216,(R u7 Z1978 7),(R u53 Z2760 53)⟩,⟨⟨Z569,Z4140,Z569,Z569⟩,(R u96 Z1414 96),(R u100 Z2267 100),(R u121 Z3143 121)⟩,⟨(R u96 Z781 96),(R u96 Z1569 96),Z2377,Z3352⟩,⟨Z976,(R u100 Z1773 100),(R Z2563 u58 58),Z3651⟩⟩,⟨⟨⟨(R u65 Z411 65),Z4029,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1269,(R u100 Z2042 100),(R u53 Z2821 53)⟩,⟨⟨Z625,(R (R Z4163 u56 56) u120 120),Z625,Z625⟩,(R Z1451 u61 61),Z2312,Z3208⟩,⟨Z840,(R u96 Z1626 96),Z2411,Z3417⟩,⟨Z1035,(R u100 Z1846 100),Z2594,Z3722⟩⟩,⟨⟨⟨Z454,Z4054,Z454,Z454⟩,(R Z1317 u122 122),(R u121 Z2107 121),(R u121 Z2938 121)⟩,⟨(R u70 Z673 70),Z1491,Z2332,Z3258⟩,⟨Z882,(R u1 Z1653 1),Z2470,Z3501⟩,⟨(R u70 Z1095 70),(R (R Z1901 u69 69) u117 117),Z2645,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u100 Z187 100),Z3860,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u71 Z1150 71),(R u70 Z1950 70),(R u53 Z2704 53)⟩,⟨⟨Z532,Z4117,Z532,Z532⟩,(R u96 (R u91 Z1402 91) 96),(R (R (R u43 Z2191 43) u44 44) u59 59),Z3083⟩,⟨(R u71 Z729 71),Z1526,Z2361,Z3320⟩,⟨(R u91 Z933 91),(R u100 Z1722 100),(R u121 Z2523 121),Z3602⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3882,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u57 Z1234 57),(R u71 Z1994 71),Z2771⟩,⟨⟨Z579,Z4145,Z579,Z579⟩,(R u96 Z1418 96),Z2276,Z3158⟩,⟨(R u1 Z798 1),(R u91 Z1573 91),(R u43 Z2383 43),Z3373⟩,⟨Z981,(R (R Z1798 u67 67) u107 107),Z2568,Z3690⟩⟩,⟨⟨⟨Z424,Z4034,Z424,Z424⟩,Z1275,(R u57 (R u43 Z2067 43) 57),Z2850⟩,⟨⟨(R u6 Z635 6),Z4167,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1462,Z2317,Z3231⟩,⟨Z854,(R u96 Z1632 96),Z2422,Z3427⟩,⟨(R (R Z1056 u69 69) u117 117),(R u100 Z1850 100),(R Z2615 u59 59),Z3739⟩⟩,⟨⟨⟨Z463,(R (R Z4059 u56 56) u120 120),Z463,Z463⟩,(R Z1321 u122 122),Z2126,(R u121 Z2942 121)⟩,⟨(R u70 Z679 70),(R Z1505 u32 32),Z2336,Z3262⟩,⟨(R Z892 u66 66),(R u65 Z1673 65),Z2483,Z3512⟩,⟨(R u70 Z1102 70),(R u6 Z1912 6),Z2651,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3864,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1156 71),(R u7 Z1962 7),(R u53 Z2719 53)⟩,⟨⟨(R Z553 u44 44),Z4122,(R Z553 u44 44),(R Z553 u44 44)⟩,(R u96 (R u91 Z1406 91) 96),(R (R u43 Z2196 43) u59 59),(R Z3099 u122 122)⟩,⟨Z739,Z1550,Z2366,Z3328⟩,⟨(R u91 Z942 91),(R u100 Z1731 100),Z2541,Z3613⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3886,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u121 Z1249 121),(R u71 Z2002 71),(R (R Z2801 u117 117) u120 120)⟩,⟨⟨Z599,Z4150,Z599,Z599⟩,Z1428,(R Z2302 u61 61),(R (R Z3183 u58 58) u61 61)⟩,⟨(R u65 Z821 65),(R u91 Z1579 91),(R u43 Z2389 43),Z3382⟩,⟨Z995,(R u100 Z1833 100),Z2580,Z3710⟩⟩,⟨⟨⟨Z434,Z4041,Z434,Z434⟩,(R Z1291 u58 58),(R u57 (R u43 Z2076 43) 57),(R (R Z2856 u117 117) u120 120)⟩,⟨(R u6 Z650 6),Z1478,Z2324,(R (R Z3236 u59 59) u64 64)⟩,⟨Z863,(R u96 Z1636 96),(R Z2431 u107 107),Z3445⟩,⟨(R u6 Z1067 6),(R u53 Z1860 53),Z2624,Z3758⟩⟩,⟨⟨⟨(R Z472 u66 66),Z4079,(R Z472 u66 66),(R Z472 u66 66)⟩,(R u91 Z1369 91),(R Z2142 u58 58),(R u121 Z3026 121)⟩,⟨(R u7 Z695 7),(R u96 Z1511 96),Z2341,(R u96 Z3294 96)⟩,⟨(R Z897 u66 66),(R u65 Z1681 65),Z2487,Z3563⟩,⟨(R u7 Z1116 7),(R u6 Z1921 6),Z2675,Z3806⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458785 ok2458785)
