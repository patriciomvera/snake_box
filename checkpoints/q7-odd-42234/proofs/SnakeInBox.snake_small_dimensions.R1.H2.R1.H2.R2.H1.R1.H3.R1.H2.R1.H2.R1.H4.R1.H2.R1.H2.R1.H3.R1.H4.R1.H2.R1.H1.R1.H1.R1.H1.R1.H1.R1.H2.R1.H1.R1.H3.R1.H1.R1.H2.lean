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
private def s2476267 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 139654017433774) (lf 155653) (lf 155653)) (node (lf 12013838499) (lf 3211615) (lf 12013838499) (lf 12013838499)) (lf 33539064504349) (lf 52232909905995)) (node (node (lf 385055) (lf 1711436585126035516) (lf 385055) (lf 385055)) (node (lf 97318121824421) (lf 1089543) (lf 97318121824421) (lf 97318121824421)) (lf 1153025970829394080) (lf 8265136760400524181660)) (node (node (lf 7822122132367603810436) (lf 3227913) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16040468655) (lf 11275477032) (lf 16040468655) (lf 16040468655)) (lf 1663051) (lf 827491)) (node (node (lf 6241361947) (lf 3326257) (lf 6241361947) (lf 6241361947)) (node (lf 12013854871) (lf 139650460008506) (lf 12013854871) (lf 12013854871)) (lf 15101206735) (lf 16712016101))) (node (node (node (lf 1597603) (lf 2023651) (lf 1597603) (lf 1597603)) (node (lf 88253503491431971867082756) (lf 3359079) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 139100906021021) (lf 122610245066907)) (node (node (lf 270353) (lf 69826438225983) (lf 270353) (lf 270353)) (node (lf 32438613270563) (lf 704517) (lf 32438613270563) (lf 32438613270563)) (lf 13624729795) (lf 69825364451415)) (node (node (lf 18143619768329) (lf 3522835) (lf 18143619768329) (lf 18143619768329)) (node (lf 797232803100295312) (lf 15436226662) (lf 797232803100295312) (lf 797232803100295312)) (lf 6241755211) (lf 55531981545509)) (node (node (lf 14832345237) (lf 3244349) (lf 14832345237) (lf 14832345237)) (node (lf 1405189058262794264) (lf 123159932829786) (lf 1405189058262794264) (lf 1405189058262794264)) (lf 14295916691) (lf 1630362445313294378))) (node (node (node (lf 1122439) (lf 2039929) (lf 1122439) (lf 1122439)) (node (lf 8412526040113757855876) (lf 3359091) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 12819325087) (lf 51133398294605)) (node (node (lf 82814444134824463330082835) (lf 9445881521099734106302) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3288703013) (lf 1187847) (lf 3288703013) (lf 3288703013)) (lf 125908377182403) (lf 1144037465621479582)) (node (node (lf 119307817394325) (lf 3277083) (lf 119307817394325) (lf 119307817394325)) (node (lf 12550824083) (lf 136349643374616) (lf 12550824083) (lf 12550824083)) (lf 15906480325) (lf 1062977070778040484)) (node (node (lf 14966595743) (lf 3211591) (lf 14966595743) (lf 14966595743)) (node (lf 136901614280857) (lf 138553901154406) (lf 136901614280857) (lf 136901614280857)) (lf 121510330785941) (lf 8389500973))) (node (node (node (lf 9887797121271134814212) (lf 1153058410315055288) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 15503515811) (lf 3375485) (lf 15503515811) (lf 15503515811)) (lf 12819341473) (lf 123709890977997)) (node (node (lf 29139004497941) (lf 3162371) (lf 29139004497941) (lf 29139004497941)) (node (lf 15906349229) (lf 14630838362) (lf 15906349229) (lf 15906349229)) (lf 14564253893) (lf 141302345490649)) (node (node (lf 10404369013426501156891) (lf 3309863) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 11363464596172608667668) (lf 12080300084) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 14966989007) (lf 128108608413863)) (node (node (lf 15100813469) (lf 3473749) (lf 15100813469) (lf 15100813469)) (lf 11584834534455804051482) (lf 1540282755446259734) (lf 7449927759)))) (node (node (node (node (lf 286739) (lf 7449747505) (lf 286739) (lf 286739)) (node (lf 15235080355) (lf 3375457) (lf 15235080355) (lf 15235080355)) (lf 68723570810925) (lf 12765561280206010400794)) (node (node (lf 1302673) (lf 139105067180253) (lf 1302673) (lf 1302673)) (node (lf 128104984289447) (lf 1089553) (lf 128104984289447) (lf 128104984289447)) (lf 4765294659) (lf 9298167940976408625308)) (node (node (lf 47830433718291) (lf 3260685) (lf 47830433718291) (lf 47830433718291)) (node (lf 12819226791) (lf 12483436602) (lf 12819226791) (lf 12819226791)) (lf 6107553867) (lf 6913024067)) (node (node (lf 4093878293) (lf 3424565) (lf 4093878293) (lf 4093878293)) (node (lf 855785096216887446) (lf 125358553464916) (lf 855785096216887446) (lf 855785096216887446)) (lf 5839167571) (lf 1117020816129425576))) (node (node (node (lf 172037) (lf 2056403) (lf 172037) (lf 172037)) (node (lf 125905424130211) (lf 3359083) (lf 125905424130211) (lf 125905424130211)) (lf 16980091053) (lf 120410684874907)) (node (node (lf 1319057) (lf 1720444884026638398) (lf 1319057) (lf 1319057)) (node (lf 10994520702001000833058) (lf 15033171973) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 8338874188302428700867) (lf 69825364418639)) (node (node (lf 10330320810210796666888) (lf 3277077) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 3557187603) (lf 16912621692) (lf 3557187603) (lf 3557187603)) (lf 7315529805) (lf 13134568224772871192612)) (node (node (lf 2214846487) (lf 3244351) (lf 2214846487) (lf 2214846487)) (node (lf 16711622837) (lf 138553095848026) (lf 16711622837) (lf 16711622837)) (lf 1744981) (lf 1024109))) (node (node (node (lf 9739988966106397196292) (lf 25233924152) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 56628003282983) (lf 3506547) (lf 56628003282983) (lf 56628003282983)) (lf 2089151) (lf 68725718605853)) (node (node (lf 14161191059) (lf 9408965512754617893054) (lf 14161191059) (lf 14161191059)) (node (lf 7315234853) (lf 10201653272) (lf 7315234853) (lf 7315234853)) (lf 125908377247941) (lf 53332690051153)) (node (node (lf 6789122479188201341064) (lf 3490079) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 31339638579221) (lf 102265856147496) (lf 31339638579221) (lf 31339638579221)) (lf 5436465227) (lf 1892455)) (node (node (lf 12819095703) (lf 3195211) (lf 12819095703) (lf 12819095703)) (node (lf 136901614182553) (lf 139654889193596) (lf 136901614182553) (lf 136901614182553)) (lf 990910679573217476) (lf 139104127590573))) (node (node (node (lf 1286277) (lf 17114833147) (lf 1286277) (lf 1286277)) (node (lf 26940786663461) (lf 3473789) (lf 26940786663461) (lf 26940786663461)) (lf 17248542897) (lf 139103053766869)) (node (node (lf 83417800140907063963435012) (lf 3227907) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3288719399) (lf 15301927012) (lf 3288719399) (lf 3288719399)) (lf 14564253833) (lf 123709890961569)) (node (node (lf 120409073885339) (lf 3457321) (lf 120409073885339) (lf 120409073885339)) (node (lf 101716973625493) (lf 126455917625396) (lf 101716973625493) (lf 101716973625493)) (lf 16040714443) (lf 9076870068535266394310)) (node (node (lf 2617548835) (lf 3408215) (lf 2617548835) (lf 2617548835)) (lf 105016045559963) (lf 123709622493337) (lf 8523735143)))) (node (node (node (node (lf 1204357) (lf 1657385143260282928) (lf 1204357) (lf 1204357)) (node (lf 29139809902627) (lf 3490145) (lf 29139809902627) (lf 29139809902627)) (lf 12685107381) (lf 138003676373211)) (node (node (lf 1433735) (lf 141304224522429) (lf 1433735) (lf 1433735)) (node (lf 128105521225897) (lf 11274616837) (lf 128105521225897) (lf 128105521225897)) (lf 5033746499) (lf 69825498701915)) (node (node (lf 10256777031044682629126) (lf 3211535) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1450033) (lf 1187926) (lf 1450033) (lf 1450033)) (lf 120410416455883) (lf 15504023779)) (node (node (lf 10805813403) (lf 3178809) (lf 10805813403) (lf 10805813403)) (node (lf 1107989974287171734) (lf 139652204838996) (lf 1107989974287171734) (lf 1107989974287171734)) (lf 6107619411) (lf 7315677227))) (node (node (node (lf 1220741) (lf 1728691) (lf 1220741) (lf 1220741)) (node (lf 99517413531813) (lf 3285391) (lf 99517413531813) (lf 99517413531813)) (lf 9298010295745849426076) (lf 9224371956933029609626)) (node (node (lf 1543675923) (lf 141304358887647) (lf 1543675923) (lf 1543675923)) (node (lf 95669055742114) (lf 15435874309) (lf 95669055742114) (lf 95669055742114)) (lf 55531042086981) (lf 140202833862875)) (node (node (lf 10330428900450345582600) (lf 3277079) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1482931) (lf 98966247473176) (lf 1482931) (lf 1482931)) (lf 14027432139) (lf 128108474425509)) (node (node (lf 6375596059) (lf 3547567) (lf 6375596059) (lf 6375596059)) (node (lf 12416524441) (lf 136354475212896) (lf 12416524441) (lf 12416524441)) (lf 51132995510293) (lf 7315693645))) (node (node (node (lf 237585) (lf 136905775456473) (lf 237585) (lf 237585)) (node (lf 96218610196643) (lf 3408249) (lf 96218610196643) (lf 96218610196643)) (lf 12819325087) (lf 68725987057741)) (node (node (lf 14161240211) (lf 141304358969569) (lf 14161240211) (lf 14161240211)) (node (lf 11611234469) (lf 12080701492) (lf 11611234469) (lf 11611234469)) (lf 56630687948871) (lf 12986944728738600452128)) (node (node (lf 7969822190145161576584) (lf 3293473) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 33538930286629) (lf 123156577386536) (lf 33538930286629) (lf 33538930286629)) (lf 5302214727) (lf 1612345298024710182)) (node (node (lf 53328528793629) (lf 3178833) (lf 53328528793629) (lf 53328528793629)) (lf 34638710399003) (lf 990910679573102740) (lf 138554371571884))) (node (node (node (lf 1679517) (lf 17114816699) (lf 1679517) (lf 1679517)) (node (lf 31339370061861) (lf 3383707) (lf 31339370061861) (lf 31339370061861)) (lf 12685025441) (lf 123709890928845)) (node (node (lf 99516339626131) (lf 3416479) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228243499) (lf 16644104312) (lf 4228243499) (lf 4228243499)) (lf 15638143185) (lf 9445746397716005191888)) (node (node (lf 120409073868947) (lf 3244331) (lf 120409073868947) (lf 120409073868947)) (node (lf 846777897163571348) (lf 116560715481146) (lf 846777897163571348) (lf 846777897163571348)) (lf 8781650092566125297862) (lf 9076870068535266164902)) (node (node (lf 2886000675) (lf 3359067) (lf 2886000675) (lf 2886000675)) (lf 7010609527555859234970) (lf 16711950553) (lf 8523735087)))) (node (node (node (node (lf 1335431) (lf 811059) (lf 1335431) (lf 1335431)) (node (lf 29140078370853) (lf 3424613) (lf 29140078370853) (lf 29140078370853)) (lf 103916399665325) (lf 138003542139083)) (node (node (lf 1695919) (lf 1153060609606779068) (lf 1695919) (lf 1695919)) (node (lf 8560118005452542083208) (lf 12482723845) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 13356277955) (lf 53332690001951)) (node (node (lf 10671546515) (lf 3326223) (lf 10671546515) (lf 10671546515)) (node (lf 11215841098488869093392) (lf 15033573472) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 119860593524939) (lf 15504007331)) (node (node (lf 10805813397) (lf 3391803) (lf 10805813397) (lf 10805813397)) (node (lf 66524279119913) (lf 15435874390) (lf 66524279119913) (lf 66524279119913)) (lf 6107586579) (lf 6644391979))) (node (node (node (lf 73735) (lf 2040055) (lf 73735) (lf 73735)) (node (lf 6641602578041397330052) (lf 3457393) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1432179320012783646) (lf 53332555817045)) (node (node (lf 1812127763) (lf 140204310388927) (lf 1812127763) (lf 1812127763)) (node (lf 3288703019) (lf 16912449541) (lf 3288703019) (lf 3288703019)) (lf 14295802051) (lf 140202699612367)) (node (node (lf 88520954929289) (lf 3490073) (lf 88520954929289) (lf 88520954929289)) (node (lf 1532083) (lf 119856968712216) (lf 1532083) (lf 1532083)) (lf 14027432133) (lf 130307766132901)) (node (node (lf 86441664369572614550798358) (lf 3260741) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12416622745) (lf 136354743648356) (lf 12416622745) (lf 12416622745)) (lf 12544200348022960848916) (lf 8389501029))) (node (node (node (lf 368645) (lf 141303956054201) (lf 368645) (lf 368645)) (node (lf 127005338443943) (lf 3506553) (lf 127005338443943) (lf 127005338443943)) (lf 17114325167) (lf 105180088500219139439820828)) (node (node (lf 46730922074131) (lf 17249050873) (lf 46730922074131) (lf 46730922074131)) (node (lf 12685025453) (lf 14228185172) (lf 12685025453) (lf 12685025453)) (lf 15503777987) (lf 1585320401323032608)) (node (node (lf 50031738740763) (lf 3309861) (lf 50031738740763) (lf 50031738740763)) (node (lf 11363464596172608782372) (lf 138549740404776) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 7449731143) (lf 128108608643271)) (node (node (lf 10625756950164884652048) (lf 3277139) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 34638576115739) (lf 1540282755446358086) (lf 1040495))) (node (node (node (lf 385041) (lf 68726792364093) (lf 385041) (lf 385041)) (node (lf 10920688686960707141640) (lf 3506559) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 17248428193) (lf 139103322218653)) (node (node (lf 117108525703317) (lf 3547567) (lf 117108525703317) (lf 117108525703317)) (node (lf 7449600047) (lf 17046757502) (lf 7449600047) (lf 7449600047)) (lf 1044949476048404616) (lf 9445746397715736690848)) (node (node (lf 1286173) (lf 3522861) (lf 1286173) (lf 1286173)) (node (lf 12819308711) (lf 125356808634426) (lf 12819308711) (lf 12819308711)) (lf 6510223437) (lf 128108608659625)) (node (node (lf 6644129827) (lf 3178845) (lf 6644129827) (lf 6644129827)) (lf 9224218816401005428890) (lf 1117015867454554264) (lf 140203773452463))))) (node (node (node (node (node (lf 548869) (lf 1144045712428351662) (lf 548869) (lf 548869)) (node (lf 15235063971) (lf 3277151) (lf 15235063971) (lf 15235063971)) (lf 68723570860085) (lf 52232909840411)) (node (node (lf 647199) (lf 1711436585126035516) (lf 647199) (lf 647199)) (node (lf 92919941079177) (lf 1106053) (lf 92919941079177) (lf 92919941079177)) (lf 1153025970560958624) (lf 9298167940976811344028)) (node (node (lf 7822230220957683957892) (lf 3178765) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11745452199) (lf 12080021521) (lf 11745452199) (lf 11745452199)) (lf 50033081294923) (lf 6778806339)) (node (node (lf 2214830101) (lf 3277107) (lf 2214830101) (lf 2214830101)) (node (lf 12819161239) (lf 14227783764) (lf 12819161239) (lf 12819161239)) (lf 15101206733) (lf 136904835899561))) (node (node (node (lf 873787397950718084) (lf 2023635) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88255274378863047984037892) (lf 3408231) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 12685058221) (lf 138003676356811)) (node (node (lf 401425) (lf 210015244632158) (lf 401425) (lf 401425)) (node (lf 3959791659) (lf 1089622) (lf 3959791659) (lf 3959791659)) (lf 14161600707) (lf 52232909938719)) (node (node (lf 31338296188951) (lf 3178773) (lf 31338296188951) (lf 31338296188951)) (node (lf 1466419) (lf 16643981329) (lf 1466419) (lf 1466419)) (lf 7315497035) (lf 1603340847750594628)) (node (node (lf 14832607389) (lf 3277117) (lf 14832607389) (lf 14832607389)) (node (lf 1515701) (lf 125358956118106) (lf 1515701) (lf 1515701)) (lf 14698569923) (lf 1630363544824922154))) (node (node (node (lf 1237127) (lf 3080313) (lf 1237127) (lf 1237127)) (node (lf 1368103) (lf 3391859) (lf 1368103) (lf 1368103)) (lf 17114325179) (lf 68725718605909)) (node (node (lf 10134659219) (lf 9445881521099733975230) (lf 10134659219) (lf 10134659219)) (node (lf 4094042157) (lf 1105937) (lf 4094042157) (lf 4094042157)) (lf 14295867589) (lf 1144037465621381278)) (node (node (lf 101715094446217) (lf 3490077) (lf 101715094446217) (lf 101715094446217)) (node (lf 1482805) (lf 138548666662936) (lf 1482805) (lf 1482805)) (lf 15906611405) (lf 1044961022799544484)) (node (node (lf 10671579287) (lf 3227975) (lf 10671579287) (lf 10671579287)) (node (lf 12416524441) (lf 139653412798566) (lf 12416524441) (lf 12416524441)) (lf 121510599237829) (lf 68726792429645))) (node (node (node (lf 1286289) (lf 1121531562716496056) (lf 1286289) (lf 1286289)) (node (lf 15503581351) (lf 3391869) (lf 15503581351) (lf 15503581351)) (lf 17248542909) (lf 139103322218715)) (node (node (lf 46731190542357) (lf 3187075) (lf 46731190542357) (lf 46731190542357)) (node (lf 8707709976289488486564) (lf 15033171975) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 15637995717) (lf 123710025179297)) (node (node (lf 87421711769747) (lf 3375401) (lf 87421711769747) (lf 87421711769747)) (node (lf 103915996995733) (lf 119858847760436) (lf 103915996995733) (lf 103915996995733)) (lf 16040730831) (lf 131407143526567)) (node (node (lf 15100813465) (lf 3490133) (lf 15100813465) (lf 15100813465)) (lf 11584825526706189451290) (lf 12617996332616565440534) (lf 7449927727)))) (node (node (node (node (lf 548883) (lf 202317522370640) (lf 548883) (lf 548883)) (node (lf 15235113123) (lf 3408225) (lf 15235113123) (lf 15235113123)) (lf 68723570810909) (lf 12765570287405265141786)) (node (node (lf 1433745) (lf 139105067180221) (lf 1433745) (lf 1433745)) (node (lf 128105521160359) (lf 1187973) (lf 128105521160359) (lf 128105521160359)) (lf 5033730115) (lf 1826911)) (node (node (lf 47830836387863) (lf 3293453) (lf 47830836387863) (lf 47830836387863)) (node (lf 16040452263) (lf 14227767313) (lf 16040452263) (lf 16040452263)) (lf 6107521091) (lf 6913024035)) (node (node (lf 6241361941) (lf 3473717) (lf 6241361941) (lf 6241361941)) (node (lf 1107989974287270054) (lf 126458065109076) (lf 1107989974287270054) (lf 1107989974287270054)) (lf 6107603027) (lf 7449976931))) (node (node (node (lf 303109) (lf 2056371) (lf 303109) (lf 303109)) (node (lf 99517413499043) (lf 3391851) (lf 99517413499043) (lf 99517413499043)) (lf 16980091037) (lf 9224371956933029675210)) (node (node (lf 1450129) (lf 1720444884026638398) (lf 1450129) (lf 1450129)) (node (lf 102816082665643) (lf 15033475168) (lf 102816082665643) (lf 102816082665643)) (lf 1613893) (lf 69825364418591)) (node (node (lf 10330428900450345598996) (lf 3162391) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 3959840803) (lf 17046683665) (lf 3959840803) (lf 3959840803)) (lf 6241755205) (lf 1603340847750348836)) (node (node (lf 4228128799) (lf 3277119) (lf 4228128799) (lf 4228128799)) (node (lf 1515689) (lf 139652607492186) (lf 1515689) (lf 1515689)) (lf 51132995625029) (lf 893005))) (node (node (node (lf 9740061023700435124228) (lf 25233924152) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 56628003266595) (lf 3539315) (lf 56628003266595) (lf 56628003266595)) (lf 17114325167) (lf 53332555767885)) (node (node (lf 10403111059) (lf 141304359002361) (lf 10403111059) (lf 10403111059)) (node (lf 7315365933) (lf 11274616839) (lf 7315365933) (lf 7315365933)) (lf 8412670172895966150788) (lf 53332690051105)) (node (node (lf 7969714099905612644488) (lf 3178785) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 33538661834789) (lf 116559507521576) (lf 33538661834789) (lf 33538661834789)) (lf 5436465223) (lf 61029808365639)) (node (node (lf 14966579351) (lf 3244363) (lf 14966579351) (lf 14966579351)) (lf 1531963) (lf 990910679573217428) (lf 138554371768524))) (node (node (node (lf 1417349) (lf 16980599003) (lf 1417349) (lf 1417349)) (node (lf 31338833174565) (lf 3506557) (lf 31338833174565) (lf 31338833174565)) (lf 17248542881) (lf 121510733455517)) (node (node (lf 83418980732527781374738436) (lf 3260675) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4228259887) (lf 15435874311) (lf 4228259887) (lf 4228259887)) (lf 15638077637) (lf 141302345474257)) (node (node (lf 102815008776339) (lf 3522857) (lf 102815008776339) (lf 102815008776339)) (node (lf 103915996881045) (lf 136351522422836) (lf 103915996881045) (lf 103915996881045)) (lf 14966972615) (lf 9076870068535266394278)) (node (node (lf 2885984291) (lf 3424599) (lf 2885984291) (lf 2885984291)) (lf 103916399648923) (lf 16711885013) (lf 7449927759)))) (node (node (node (node (lf 1335429) (lf 202317522141232) (lf 1335429) (lf 1335429)) (node (lf 55528088969251) (lf 3514795) (lf 55528088969251) (lf 55528088969251)) (lf 12685107373) (lf 122610379350171)) (node (node (lf 1695879) (lf 139104127525053) (lf 1695879) (lf 1695879)) (node (lf 6789194545579406164104) (lf 11275378728) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 5570617411) (lf 53332690034719)) (node (node (lf 87421443301523) (lf 3244303) (lf 87421443301523) (lf 87421443301523)) (node (lf 26941189365801) (lf 14630469649) (lf 26941189365801) (lf 26941189365801)) (lf 120410282221763) (lf 15369789635)) (node (node (lf 10537361557) (lf 3211577) (lf 10537361557) (lf 10537361557)) (node (lf 1107989973884518550) (lf 14630469718) (lf 1107989973884518550) (lf 1107989973884518550)) (lf 5839151171) (lf 7315480619))) (node (node (node (lf 1351813) (lf 1126035161941164210) (lf 1351813) (lf 1351813)) (node (lf 125905692598437) (lf 3375473) (lf 125905692598437) (lf 125905692598437)) (lf 1564735) (lf 9224362949183415074970)) (node (node (lf 1812111379) (lf 141304358756543) (lf 1812111379) (lf 1812111379)) (node (lf 102266259734699) (lf 15436128358) (lf 102266259734699) (lf 102266259734699)) (lf 11953868503918561476612) (lf 123710025195679)) (node (node (lf 88520954929301) (lf 3326231) (lf 88520954929301) (lf 88520954929301)) (node (lf 12550840499) (lf 102264782405656) (lf 12550840499) (lf 12550840499)) (lf 13758980293) (lf 130307497681093)) (node (node (lf 4228112407) (lf 3178821) (lf 4228112407) (lf 4228112407)) (node (lf 16711622825) (lf 138553498501216) (lf 16711622825) (lf 16711622825)) (lf 1531274456545771588) (lf 7315693613))) (node (node (node (lf 368657) (lf 136905775456441) (lf 368657) (lf 368657)) (node (lf 11342766243) (lf 3424633) (lf 11342766243) (lf 11342766243)) (lf 17114325179) (lf 68725987057693)) (node (node (lf 7748434236364146507923) (lf 17249067257) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12684992683) (lf 12482723847) (lf 12684992683) (lf 12684992683)) (lf 12027664488512300269574) (lf 1585320401457348640)) (node (node (lf 7969822190145161560200) (lf 3457315) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 33538930286613) (lf 125355600674856) (lf 33538930286613) (lf 33538930286613)) (lf 6375989323) (lf 1612349146650951718)) (node (node (lf 53328528793625) (lf 3211601) (lf 53328528793625) (lf 53328528793625)) (lf 33539064487979) (lf 52232641470535) (lf 1135037413527748780))) (node (node (node (lf 1679533) (lf 16846119099) (lf 1679533) (lf 1679533)) (node (lf 26940786647049) (lf 3408255) (lf 26940786647049) (lf 26940786647049)) (lf 17248526513) (lf 139103322218709)) (node (node (lf 117108525670547) (lf 3449251) (lf 117108525670547) (lf 117108525670547)) (node (lf 7449468971) (lf 16912449543) (lf 7449468971) (lf 7449468971)) (lf 15638143113) (lf 8302034753247350751392)) (node (node (lf 837756402579759250) (lf 3309867) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 828761849185206420) (lf 12482953274) (lf 828761849185206420) (lf 828761849185206420)) (lf 1712209) (lf 9076870067985174806694)) (node (node (lf 3422871587) (lf 3391835) (lf 3422871587) (lf 3422871587)) (lf 9224227824150620029098) (lf 15101272217) (lf 69826438291535)))) (node (node (node (node (lf 1597575) (lf 679987) (lf 1597575) (lf 1597575)) (node (lf 55528357437477) (lf 3457381) (lf 55528357437477) (lf 55528357437477)) (lf 103916399665309) (lf 121510733373595)) (node (node (lf 927837191354318982) (lf 1139548160517701820) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 8560118009301034123400) (lf 12483338298) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 13624713411) (lf 69825498701903)) (node (node (lf 711652314142883974) (lf 3358995) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 11879702701) (lf 15301640209) (lf 11879702701) (lf 11879702701)) (lf 1679437) (lf 1035953273856082082)) (node (node (lf 12684894365) (lf 3440955) (lf 12684894365) (lf 12684894365)) (node (lf 66524279119897) (lf 16643981398) (lf 66524279119897) (lf 66524279119897)) (lf 102157552558725185994768402) (lf 1630363545496207434))) (node (node (node (lf 188423) (lf 17114783975) (lf 188423) (lf 188423)) (node (lf 8412490009117514285188) (lf 3482023) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1432213954964602910) (lf 53332555817037)) (node (node (lf 3422740499) (lf 140204310257855) (lf 3422740499) (lf 3422740499)) (node (lf 3020251173) (lf 16912523388) (lf 3020251173) (lf 3020251173)) (lf 15369543875) (lf 140202699612319)) (node (node (lf 119307817394327) (lf 3162395) (lf 119307817394327) (lf 119307817394327)) (node (lf 1466531) (lf 123155503644696) (lf 1466531) (lf 1466531)) (lf 14832771277) (lf 128108474179749)) (node (node (lf 10805829787) (lf 3293509) (lf 10805829787) (lf 10805829787)) (node (lf 16711622837) (lf 138553766936676) (lf 16711622837) (lf 16711622837)) (lf 1531274456545656852) (lf 7315693645))) (node (node (node (lf 368669) (lf 136904835801273) (lf 368669) (lf 368669)) (node (lf 15503532199) (lf 3539321) (lf 15503532199) (lf 15503532199)) (lf 17114325151) (lf 105181121531399715726917660)) (node (node (lf 29139004465171) (lf 17249050849) (lf 29139004465171) (lf 29139004465171)) (node (lf 15906250925) (lf 704519) (lf 15906250925) (lf 15906250925)) (lf 15503843527) (lf 123710025212121)) (node (node (lf 50031738707987) (lf 3162407) (lf 50031738707987) (lf 50031738707987)) (node (lf 11363464596172608782356) (lf 139649252048936) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 7449862223) (lf 128108608643239)) (node (node (lf 10805829785) (lf 3375445) (lf 10805829785) (lf 10805829785)) (lf 34638576050203) (lf 12617996332616565440534) (lf 909391))) (node (node (node (lf 647185) (lf 208915598770268) (lf 647185) (lf 647185)) (node (lf 10920724715757726105608) (lf 3539327) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 855787295642878112) (lf 139103053717709)) (node (node (lf 117110136316053) (lf 3383707) (lf 117110136316053) (lf 117110136316053)) (node (lf 11879702699) (lf 10200743953) (lf 11879702699) (lf 11879702699)) (lf 1044953874094915720) (lf 9445746396616225063072)) (node (node (lf 2214830107) (lf 3178801) (lf 2214830107) (lf 2214830107)) (node (lf 16577454265) (lf 126456320278586) (lf 16577454265) (lf 16577454265)) (lf 12396644407632502292496) (lf 16712016103)) (node (node (lf 87650737709102135901454371) (lf 3195229) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 9224227823600260169882) (lf 1794139) (lf 139654017630414))))) (node (node (node (node (node (lf 155655) (lf 7449976913) (lf 155655) (lf 155655)) (node (lf 11476983971) (lf 3318163) (lf 11476983971) (lf 11476983971)) (lf 68723570860077) (lf 12765570287955625001034)) (node (node (lf 647215) (lf 1711436585126035516) (lf 647215) (lf 647215)) (node (lf 128104447402149) (lf 139269) (lf 128104447402149) (lf 128104447402149)) (lf 1153024871049330848) (lf 9298167940976811278492)) (node (node (lf 7822230220957885309060) (lf 3195149) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12819226795) (lf 12080783412) (lf 12819226795) (lf 12819226795)) (lf 5167996995) (lf 6778806307)) (node (node (lf 4093911069) (lf 3375413) (lf 4093911069) (lf 4093911069)) (node (lf 16577454231) (lf 119860995244116) (lf 16577454231) (lf 16577454231)) (lf 1008921229322190992) (lf 15638241449))) (node (node (node (lf 1089541) (lf 2023603) (lf 1089541) (lf 1089541)) (node (lf 95119098552483) (lf 3424615) (lf 95119098552483) (lf 95119098552483)) (lf 12685058205) (lf 122610245001371)) (node (node (lf 663569) (lf 210015244632126) (lf 663569) (lf 663569)) (node (lf 3959808043) (lf 14630469637) (lf 3959808043) (lf 3959808043)) (lf 15235342531) (lf 69825364451407)) (node (node (lf 18143619751945) (lf 3195157) (lf 18143619751945) (lf 18143619751945)) (node (lf 3959857203) (lf 16644186232) (lf 3959857203) (lf 3959857203)) (lf 5436448837) (lf 1603340847750594596)) (node (node (lf 1302559) (lf 3162431) (lf 1302559) (lf 1302559)) (node (lf 12416622761) (lf 126458467762266) (lf 12416622761) (lf 12416622761)) (lf 14698569875) (lf 1941613))) (node (node (node (lf 1368199) (lf 25233924152) (lf 1368199) (lf 1368199)) (node (lf 25841275035683) (lf 3424627) (lf 25841275035683) (lf 25841275035683)) (lf 1564847) (lf 51133398294557)) (node (node (lf 10403094675) (lf 9445881521099197104318) (lf 10403094675) (lf 10403094675)) (node (lf 7315267629) (lf 1187975) (lf 7315267629) (lf 7315267629)) (lf 15369609413) (lf 1144036915530023070)) (node (node (lf 119309428007061) (lf 3522845) (lf 119309428007061) (lf 119309428007061)) (node (lf 33538930286643) (lf 139648178307096) (lf 33538930286643) (lf 33538930286643)) (lf 8707854109071898132676) (lf 1062975421309026468)) (node (node (lf 12819095707) (lf 3342663) (lf 12819095707) (lf 12819095707)) (node (lf 16711622825) (lf 138555109113976) (lf 16711622825) (lf 16711622825)) (lf 121510599237781) (lf 68726792429613))) (node (node (node (lf 1417361) (lf 9445854497302006923448) (lf 1417361) (lf 1417361)) (node (lf 8486285992611741450374) (lf 3416479) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 12819308705) (lf 123709890977949)) (node (node (lf 46732801155093) (lf 3195139) (lf 46732801155093) (lf 46732801155093)) (node (lf 1433647) (lf 15033491552) (lf 1433647) (lf 1433647)) (lf 14564335815) (lf 123710025113761)) (node (node (lf 102815008792731) (lf 3408169) (lf 102815008792731) (lf 102815008792731)) (node (lf 103916265447589) (lf 123157382692916) (lf 103916265447589) (lf 103916265447589)) (lf 13893198023) (lf 127008828350631)) (node (node (lf 8264866511433774596240) (lf 3539285) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 11584834533905444192282) (lf 15101272277) (lf 8523735119)))) (node (node (node (node (lf 548899) (lf 202317522370608) (lf 548899) (lf 548899)) (node (lf 8338730055520019054755) (lf 3440993) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 11658617006051033448476) (lf 122610379350227)) (node (node (lf 1695889) (lf 141304224653533) (lf 1695889) (lf 1695889)) (node (lf 128104984289445) (lf 10200743941) (lf 128104984289445) (lf 128104984289445)) (lf 5570601027) (lf 53332690034775)) (node (node (lf 47830836371475) (lf 3326221) (lf 47830836371475) (lf 47830836371475)) (node (lf 16040583343) (lf 14228267092) (lf 16040583343) (lf 16040583343)) (lf 12175256455500821782594) (lf 811075)) (node (node (lf 6241624093) (lf 3506485) (lf 6241624093) (lf 6241624093)) (node (lf 1107989974287270038) (lf 136353669906516) (lf 1107989974287270038) (lf 1107989974287270038)) (lf 5704933443) (lf 7449976875))) (node (node (node (lf 565253) (lf 1859795) (lf 565253) (lf 565253)) (node (lf 125905692565667) (lf 3441003) (lf 125905692565667) (lf 125905692565667)) (lf 139100905971885) (lf 8191345281055680184474)) (node (node (lf 1712273) (lf 141304358953199) (lf 1712273) (lf 1712273)) (node (lf 102815948431523) (lf 15301640197) (lf 102815948431523) (lf 102815948431523)) (lf 46734412128323) (lf 105784551419033653416149022)) (node (node (lf 10330428896601853558792) (lf 3211543) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 3959840787) (lf 17046839422) (lf 3959840787) (lf 3959840787)) (lf 7315497029) (lf 130307766132963)) (node (node (lf 6375612447) (lf 3309887) (lf 6375612447) (lf 6375612447)) (node (lf 1515673) (lf 125359358771296) (lf 1515673) (lf 1515673)) (lf 51132995624981) (lf 892973))) (node (node (node (lf 11342651529) (lf 141303956300009) (lf 11342651529) (lf 11342651529)) (node (lf 10846892702916925472774) (lf 3252619) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 17114325151) (lf 68725987057749)) (node (node (lf 14161207443) (lf 141304359002337) (lf 14161207443) (lf 14161207443)) (node (lf 90673421238059478307651620) (lf 11275395112) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 1630279) (lf 53332689952801)) (node (node (lf 7969822190145161576596) (lf 3211553) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 33538661834773) (lf 11274993704) (lf 33538661834773) (lf 33538661834773)) (lf 6376005711) (lf 1612349146651181126)) (node (node (lf 14966841503) (lf 3293515) (lf 14966841503) (lf 14966841503)) (lf 34638710399027) (lf 972894631594852500) (lf 138554371768492))) (node (node (node (lf 1679493) (lf 16980598971) (lf 1679493) (lf 1679493)) (node (lf 31339370061863) (lf 3539325) (lf 31339370061863) (lf 31339370061863)) (lf 12685090977) (lf 139103053766861)) (node (node (lf 99516071190675) (lf 3326211) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449485359) (lf 15436144742) (lf 7449485359) (lf 7449485359)) (lf 15638143173) (lf 123709890896033)) (node (node (lf 120407194820755) (lf 3162411) (lf 120407194820755) (lf 120407194820755)) (node (lf 6936804533563976614036) (lf 138550545711156) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 16040714439) (lf 8781695141208057757862)) (node (node (lf 3422855203) (lf 3473751) (lf 3422855203) (lf 3422855203)) (lf 103916399583387) (lf 14564368537) (lf 7449927727)))) (node (node (node (node (lf 1597573) (lf 202317387923504) (lf 1597573) (lf 1597573)) (node (lf 29140078338083) (lf 3375461) (lf 29140078338083) (lf 29140078338083)) (lf 12685107357) (lf 121510733439179)) (node (node (lf 1433759) (lf 1153060609606910172) (lf 1433759) (lf 1433759)) (node (lf 8560118009301034123428) (lf 12080021509) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 6644359235) (lf 53332690001999)) (node (node (lf 10268893331) (lf 3260687) (lf 10268893331) (lf 10268893331)) (node (lf 3288719401) (lf 14630920282) (lf 3288719401) (lf 3288719401)) (lf 120410416439491) (lf 15369789603)) (node (node (lf 12684861595) (lf 3227961) (lf 12684861595) (lf 12684861595)) (node (lf 1515577) (lf 15033172054) (lf 1515577) (lf 1515577)) (lf 5839151123) (lf 7449894987))) (node (node (node (lf 1613957) (lf 17114800375) (lf 1613957) (lf 1613957)) (node (lf 125906229469349) (lf 3408241) (lf 125906229469349) (lf 125906229469349)) (lf 69823216705583) (lf 9224371956382669815962)) (node (node (lf 3422724115) (lf 140204578824415) (lf 3422724115) (lf 3422724115)) (node (lf 102266259726498) (lf 16643981317) (lf 102266259726498) (lf 102266259726498)) (lf 11953940561512599404548) (lf 140202833862863)) (node (node (lf 101715094462613) (lf 3408153) (lf 101715094462613) (lf 101715094462613)) (node (lf 12148170915) (lf 116558433779736) (lf 12148170915) (lf 12148170915)) (lf 14832738507) (lf 130307497681061)) (node (node (lf 6375596055) (lf 3195205) (lf 6375596055) (lf 6375596055)) (node (lf 16711622809) (lf 139653010145376) (lf 16711622809) (lf 16711622809)) (lf 1531274456545771540) (lf 8389501005))) (node (node (node (lf 630801) (lf 141303956185305) (lf 630801) (lf 630801)) (node (lf 127004935774371) (lf 3449251) (lf 127004935774371) (lf 127004935774371)) (lf 140200551866543) (lf 68725718556749)) (node (node (lf 1220629) (lf 17249067233) (lf 1220629) (lf 1220629)) (node (lf 15906218155) (lf 12483354682) (lf 15906218155) (lf 15906218155)) (lf 12027736546106338197510) (lf 12986944728738600452128)) (node (node (lf 1269787) (lf 3195173) (lf 1269787) (lf 1269787)) (node (lf 31339638464533) (lf 126455112319016) (lf 31339638464533) (lf 31339638464533)) (lf 7449731147) (lf 13208364209366475784230)) (node (node (lf 53328528777241) (lf 3342673) (lf 53328528777241) (lf 53328528777241)) (lf 33539064487963) (lf 52232641470487) (lf 1957999))) (node (node (node (lf 918828892453732484) (lf 1144052860663316666) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 89462576903014139050622984) (lf 3441023) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 17248526497) (lf 123709890928797)) (node (node (lf 117110136283283) (lf 3482023) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228243495) (lf 16912539772) (lf 4228243495) (lf 4228243495)) (lf 1044953874766020804) (lf 9445746397716005191840)) (node (node (lf 981871590655615122) (lf 3326251) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 846776247694688404) (lf 119859250413626) (lf 846776247694688404) (lf 846776247694688404)) (lf 53331750412365) (lf 136904835916005)) (node (node (lf 6644097059) (lf 3440987) (lf 6644097059) (lf 6644097059)) (lf 9224227824150620029082) (lf 136904298930329) (lf 69826438291503)))) (node (node (node (node (lf 1335443) (lf 203416228479026) (lf 1335443) (lf 1335443)) (node (lf 55528894308389) (lf 3506533) (lf 55528894308389) (lf 55528894308389)) (lf 139100906021045) (lf 138003542139035)) (node (node (lf 1187857) (lf 1153060608667254972) (lf 1187857) (lf 1187857)) (node (lf 8560118009301034107016) (lf 14227767301) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 14161584323) (lf 69825498701855)) (node (node (lf 1253401) (lf 3391763) (lf 1253401) (lf 1253401)) (node (lf 11879702697) (lf 15302008932) (lf 11879702697) (lf 11879702697)) (lf 5436448843) (lf 1876069)) (node (node (lf 14832378013) (lf 3506491) (lf 14832378013) (lf 14832378013)) (node (lf 66524279021593) (lf 16912449622) (lf 66524279021593) (lf 66524279021593)) (lf 14698586323) (lf 1630363545496207402))) (node (node (node (lf 319495) (lf 2089207) (lf 319495) (lf 319495)) (node (lf 8412526037914533249156) (lf 3506545) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1564859) (lf 68725987057755)) (node (node (lf 5570224147) (lf 140203773386943) (lf 5570224147) (lf 5570224147)) (node (lf 4094009387) (lf 17046683653) (lf 4094009387) (lf 4094009387)) (lf 117111747289283) (lf 1144037465621479630)) (node (node (lf 119307280507017) (lf 3195163) (lf 119307280507017) (lf 119307280507017)) (node (lf 1466515) (lf 125354526933016) (lf 1466515) (lf 1466515)) (lf 15906513101) (lf 130307497435301)) (node (node (lf 10805829783) (lf 3342661) (lf 10805829783) (lf 10805829783)) (node (lf 101716973658265) (lf 139653278580836) (lf 101716973658265) (lf 101716973658265)) (lf 119311307530389) (lf 7315693613))) (node (node (node (lf 630813) (lf 1153058410315186392) (lf 630813) (lf 630813)) (node (lf 11745419427) (lf 3187075) (lf 11745419427) (lf 11745419427)) (lf 12819341497) (lf 105181121517887267174711324)) (node (node (lf 46731190509587) (lf 17249018081) (lf 46731190509587) (lf 46731190509587)) (node (lf 12684992677) (lf 1106006) (lf 12684992677) (lf 12684992677)) (lf 127007486173379) (lf 141302345490653)) (node (node (lf 10404224882845128286226) (lf 3211559) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 11363446580124630417428) (lf 102266661453876) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 14027448523) (lf 131407277777063)) (node (node (lf 15100813471) (lf 3391829) (lf 15100813471) (lf 15100813471)) (lf 32439015923739) (lf 1540282755446358038) (lf 909359))) (node (node (node (lf 253959) (lf 208915598770236) (lf 253959) (lf 253959)) (node (lf 10920724719606218145800) (lf 57349) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 1153025970829459632) (lf 139103053717661)) (node (node (lf 117110136348821) (lf 3178761) (lf 117110136348821) (lf 117110136348821)) (node (lf 11879702695) (lf 10201735192) (lf 11879702695) (lf 11879702695)) (lf 1044953874766020744) (lf 1859683)) (node (node (lf 1946378261) (lf 3211569) (lf 1946378261) (lf 1946378261)) (node (lf 12416508055) (lf 136351925076026) (lf 12416508055) (lf 12416508055)) (lf 14027448525) (lf 136904835915945)) (node (node (lf 11208532131) (lf 3277149) (lf 11208532131) (lf 11208532131)) (lf 1548349) (lf 52233044189259) (lf 139654017630382))))) (node (node (node (node (node (lf 548871) (lf 7449976881) (lf 548871) (lf 548871)) (node (lf 12013854883) (lf 3342687) (lf 12013854883) (lf 12013854883)) (lf 68723570860061) (lf 12765570287955625000986)) (node (node (lf 9961593105864873607174) (lf 141304224768237) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 101716705222823) (lf 1187845) (lf 101716705222823) (lf 101716705222823)) (lf 1597507) (lf 9298154428528259072156)) (node (node (lf 1237015) (lf 3244301) (lf 1237015) (lf 1237015)) (node (lf 16040452267) (lf 12482723857) (lf 16040452267) (lf 16040452267)) (lf 6107537483) (lf 843875)) (node (node (lf 6241394717) (lf 3391797) (lf 6241394717) (lf 6241394717)) (node (lf 16577257623) (lf 123159530176596) (lf 16577257623) (lf 16577257623)) (lf 1728595) (lf 16712016041))) (node (node (node (lf 73733) (lf 2056419) (lf 73733) (lf 73733)) (node (lf 99517145063587) (lf 3457383) (lf 99517145063587) (lf 99517145063587)) (lf 16980091061) (lf 138003676356763)) (node (node (lf 1187977) (lf 210015244501054) (lf 1187977) (lf 1187977)) (node (lf 3959775267) (lf 14630821978) (lf 3959775267) (lf 3959775267)) (lf 15235375299) (lf 69825364451359)) (node (node (lf 31338296188949) (lf 3227925) (lf 31338296188949) (lf 31338296188949)) (node (lf 3557187619) (lf 16912449553) (lf 3557187619) (lf 3557187619)) (lf 6241787981) (lf 1603336999258325028)) (node (node (lf 2214846491) (lf 3211583) (lf 2214846491) (lf 2214846491)) (node (lf 12416622745) (lf 136354072559706) (lf 12416622745) (lf 12416622745)) (lf 981901281160872082) (lf 893029))) (node (node (node (lf 1630343) (lf 25233924152) (lf 1630343) (lf 1630343)) (node (lf 56627600613411) (lf 3473779) (lf 56627600613411) (lf 56627600613411)) (lf 1564831) (lf 68725718605901)) (node (node (lf 12013707411) (lf 9445881518900173848766) (lf 12013707411) (lf 12013707411)) (node (lf 4094009381) (lf 10200743943) (lf 4094009381) (lf 4094009381)) (lf 15369674949) (lf 1843297)) (node (node (lf 119309428007049) (lf 3440927) (lf 119309428007049) (lf 119309428007049)) (node (lf 31339638579237) (lf 98967321215016) (lf 31339638579237) (lf 31339638579237)) (lf 1695823) (lf 1062977070777794724)) (node (node (lf 14966579355) (lf 3162443) (lf 14966579355) (lf 14966579355)) (node (lf 16711622809) (lf 139654620758136) (lf 16711622809) (lf 16711622809)) (lf 121510330671253) (lf 139104127590605))) (node (node (node (lf 1679505) (lf 1153058409375531192) (lf 1679505) (lf 1679505)) (node (lf 1384489) (lf 3441021) (lf 1384489) (lf 1384489)) (lf 17248542905) (lf 121510733455565)) (node (node (lf 46732801187861) (lf 3219847) (lf 46732801187861) (lf 46732801187861)) (node (lf 3288719403) (lf 15301640199) (lf 3288719403) (lf 3288719403)) (lf 15638143175) (lf 141302345474265)) (node (node (lf 102814874558611) (lf 3424553) (lf 102814874558611) (lf 102814874558611)) (node (lf 103916265447573) (lf 125356405981236) (lf 103916265447573) (lf 103916265447573)) (lf 14966972619) (lf 131407143297191)) (node (node (lf 1335331) (lf 3359063) (lf 1335331) (lf 1335331)) (lf 105016045559987) (lf 136904298930389) (lf 8523735087)))) (node (node (node (node (lf 9518817198302440767492) (lf 1657385143260282928) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1351717) (lf 3473761) (lf 1351717) (lf 1351717)) (lf 11658900734477227884572) (lf 122610379350219)) (node (node (lf 1302663) (lf 141304224653501) (lf 1302663) (lf 1302663)) (node (lf 128104447385737) (lf 10201636888) (lf 128104447385737) (lf 128104447385737)) (lf 6644342851) (lf 53332690034767)) (node (node (lf 10256524826167014998022) (lf 3162383) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 8781505959783715651750) (lf 704529) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 113813212455107) (lf 811043)) (node (node (lf 85837127663781805736280084) (lf 3522869) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1107986675349635222) (lf 138552693194836) (lf 1107986675349635222) (lf 1107986675349635222)) (lf 5704933395) (lf 7315677259))) (node (node (node (lf 1122437) (lf 1859763) (lf 1122437) (lf 1122437)) (node (lf 125906229436579) (lf 3457387) (lf 125906229436579) (lf 125906229436579)) (lf 139100905971869) (lf 9224371956933029675162)) (node (node (lf 1204243) (lf 141304358953183) (lf 1204243) (lf 1204243)) (node (lf 102816082649251) (lf 15301910628) (lf 102816082649251) (lf 102816082649251)) (lf 55531042021443) (lf 123710025195727)) (node (node (lf 10330428900450345598984) (lf 3227927) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 11289668610479358230546) (lf 92369177608216) (lf 11289668610479358230546) (lf 11289668610479358230546)) (lf 7315628109) (lf 128108474425541)) (node (node (lf 2080595991) (lf 3350935) (lf 2080595991) (lf 2080595991)) (node (lf 2039993) (lf 126458870415456) (lf 2039993) (lf 2039993)) (lf 46734814781461) (lf 8389501029))) (node (node (node (lf 6198790635083801870468) (lf 141303956299961) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 10847144907794593103878) (lf 3375481) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 12819325103) (lf 53332555767837)) (node (node (lf 12013756563) (lf 17249067261) (lf 12013756563) (lf 12013756563)) (node (lf 11879686315) (lf 12080021511) (lf 11879686315) (lf 11879686315)) (lf 56630687883331) (lf 1585320401457348688)) (node (node (lf 7969822186296669536392) (lf 3277089) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 29140480991253) (lf 119858042454056) (lf 29140480991253) (lf 29140480991253)) (lf 7449747535) (lf 1612349146651181094)) (node (node (lf 1318945) (lf 3342667) (lf 1318945) (lf 1318945)) (lf 34638710399019) (lf 990909030104334484) (lf 130307430383788))) (node (node (node (lf 1417373) (lf 17114816731) (lf 1417373) (lf 1417373)) (node (lf 26940786663433) (lf 3359103) (lf 26940786663433) (lf 26940786663433)) (lf 17248526521) (lf 139103053766813)) (node (node (lf 117108257235091) (lf 3350935) (lf 117108257235091) (lf 117108257235091)) (node (lf 3154468903) (lf 16643981319) (lf 3154468903) (lf 3154468903)) (lf 15637979273) (lf 141302345474209)) (node (node (lf 120409073901723) (lf 3195179) (lf 120409073901723) (lf 120409073901723)) (node (lf 846777897163571364) (lf 139650057355316) (lf 846777897163571364) (lf 846777897163571364)) (lf 16040845519) (lf 9076843046387410583718)) (node (node (lf 6644080675) (lf 3490135) (lf 6644080675) (lf 6644080675)) (lf 105015911276699) (lf 136903762026649) (lf 8523735119)))) (node (node (node (node (lf 1204359) (lf 811091) (lf 1204359) (lf 1204359)) (node (lf 55528894275619) (lf 3391845) (lf 55528894275619) (lf 55528894275619)) (lf 16980091067) (lf 121510733439131)) (node (node (lf 1695903) (lf 1153060609606910140) (lf 1695903) (lf 1695903)) (node (lf 8560081976655523119240) (lf 12080685108) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 6644392003) (lf 69825498701911)) (node (node (lf 10671562903) (lf 3293455) (lf 10671562903) (lf 10671562903)) (node (lf 3288703017) (lf 15033171985) (lf 3288703017) (lf 3288703017)) (lf 113263389532354) (lf 15504007363)) (node (node (lf 14832345243) (lf 3359035) (lf 14832345243) (lf 14832345243)) (node (lf 31339638497305) (lf 15301640278) (lf 31339638497305) (lf 31339638497305)) (lf 6107586627) (lf 7449894955))) (node (node (node (lf 1105927) (lf 16712130791) (lf 1105927) (lf 1105927)) (node (lf 125906229502117) (lf 3441009) (lf 125906229502117) (lf 125906229502117)) (lf 69823216705567) (lf 1810525)) (node (node (lf 5570207763) (lf 140204310388959) (lf 5570207763) (lf 5570207763)) (node (lf 1417261) (lf 16644087928) (lf 1417261) (lf 1417261)) (lf 13758931139) (lf 140202833862815)) (node (node (lf 119307280507029) (lf 3424537) (lf 119307280507029) (lf 119307280507029)) (node (lf 12148170899) (lf 10201251864) (lf 12148170899) (lf 12148170899)) (lf 15906480331) (lf 130307766132933)) (node (node (lf 6375858207) (lf 3227973) (lf 6375858207) (lf 6375858207)) (node (lf 12416622761) (lf 126459138850916) (lf 12416622761) (lf 12416622761)) (lf 1531270608053633044) (lf 8389500973))) (node (node (node (lf 237573) (lf 141303956185273) (lf 237573) (lf 237573)) (node (lf 11745435815) (lf 3473785) (lf 11745435815) (lf 11745435815)) (lf 140200551866527) (lf 68725718556701)) (node (node (lf 29138736029715) (lf 141304224751841) (lf 29138736029715) (lf 29138736029715)) (node (lf 11879686309) (lf 14227767303) (lf 11879686309) (lf 11879686309)) (lf 13893165251) (lf 1585320401457250336)) (node (node (lf 50031738724379) (lf 3227941) (lf 50031738724379) (lf 50031738724379)) (node (lf 33538661720085) (lf 136350717116456) (lf 33538661720085) (lf 33538661720085)) (lf 6375989319) (lf 131407277777123)) (node (node (lf 10625473221738958618640) (lf 3227987) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 34638576115755) (lf 52232641372183) (lf 909415))) (node (node (node (lf 253969) (lf 2072701) (lf 253969) (lf 253969)) (node (lf 10920724719606218145828) (lf 3473791) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 17248493729) (lf 139103322218701)) (node (node (lf 99516339658901) (lf 3514795) (lf 99516339658901) (lf 99516339658901)) (node (lf 7449468967) (lf 17046683655) (lf 7449468967) (lf 7449468967)) (lf 972891882010476680) (lf 9445746397716005126304)) (node (node (lf 981886983818403986) (lf 3457325) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 846777897163456660) (lf 123157785346106) (lf 846777897163456660) (lf 846777897163456660)) (lf 6510223439) (lf 15638257893)) (node (node (lf 3422904355) (lf 3490139) (lf 3422904355) (lf 3422904355)) (lf 9224227824150619963546) (lf 16711884953) (lf 140203773452495)))) (node (node (node (node (lf 1597587) (lf 2056439) (lf 1597587) (lf 1597587)) (node (lf 55528894341157) (lf 3539301) (lf 55528894341157) (lf 55528894341157)) (lf 139100906021037) (lf 122610245066955)) (node (node (lf 139273) (lf 2089087) (lf 139273) (lf 139273)) (node (lf 1400875) (lf 14228168788) (lf 1400875) (lf 1400875)) (lf 15235326147) (lf 52232909938767)) (node (node (lf 18143619768341) (lf 3490067) (lf 18143619768341) (lf 18143619768341)) (node (lf 11879686313) (lf 15435874321) (lf 11879686313) (lf 11879686313)) (lf 5167996997) (lf 59930162520133)) (node (node (lf 12684861589) (lf 3522875) (lf 12684861589) (lf 12684861589)) (node (lf 1405189058262892568) (lf 17046683734) (lf 1405189058262892568) (lf 1405189058262892568)) (lf 14295916739) (lf 1630363545496010794))) (node (node (node (lf 581639) (lf 2023655) (lf 581639) (lf 581639)) (node (lf 8412526040113556504708) (lf 3539313) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 12819325103) (lf 53332555816989)) (node (node (lf 3422773267) (lf 9445881521099734106334) (lf 3422773267) (lf 3422773267)) (node (lf 7315234859) (lf 17046741118) (lf 7315234859) (lf 7315234859)) (lf 125907840311491) (lf 1008928926708908190)) (node (node (lf 119309428007063) (lf 3244315) (lf 119309428007063) (lf 119309428007063)) (node (lf 12550824099) (lf 126454038577176) (lf 12550824099) (lf 12550824099)) (lf 14832738501) (lf 1062977070778040516)) (node (node (lf 12819112095) (lf 3162439) (lf 12819112095) (lf 12819112095)) (node (lf 136901614280873) (lf 136354877866086) (lf 136901614280873) (lf 136901614280873)) (lf 121510330785989) (lf 8389501005))) (node (node (node (lf 630829) (lf 1153058410315186360) (lf 630829) (lf 630829)) (node (lf 127005338427555) (lf 3219847) (lf 127005338427555) (lf 127005338427555)) (lf 12819341489) (lf 123709890978005)) (node (node (lf 46732801122323) (lf 1157564759124410592) (lf 46732801122323) (lf 46732801122323)) (node (lf 15906218149) (lf 14630469639) (lf 15906218149) (lf 15906218149)) (lf 1035941177349128326) (lf 123710025212065)) (node (node (lf 10404368998033204142098) (lf 3227943) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 11363464594523139899412) (lf 116560312827956) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 14027448519) (lf 135805324288167)) (node (node (lf 10805813401) (lf 3424597) (lf 10805813401) (lf 10805813401)) (lf 11584834534455804051498) (lf 1540278906820018198) (lf 8523735143))) (node (node (node (lf 385031) (lf 208915598639164) (lf 385031) (lf 385031)) (node (lf 10920724719606218129416) (lf 1105925) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 1153025970829459616) (lf 9298167940976811344076)) (node (node (lf 6641530511650192507012) (lf 3211529) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12819243183) (lf 11274616849) (lf 12819243183) (lf 12819243183)) (lf 1044953874766004360) (lf 6913040483)) (node (node (lf 4093878299) (lf 3309873) (lf 4093878299) (lf 4093878299)) (node (lf 12819259543) (lf 138550948364346) (lf 12819259543) (lf 12819259543)) (lf 123709085573325) (lf 15638257833)) (node (node (lf 11476967587) (lf 3342685) (lf 11476967587) (lf 11476967587)) (lf 33539064504365) (lf 51133398278219) (lf 131407076245678))))))
set_option maxRecDepth 524288 in
private def p2476267 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x41c55089631b122a541d788391a3e2a64192802b00520d744c688f713c634fa6c4caa1020e258c1d7811d1b1136be2c8868d0c0d258e4b18d3b91ba2aa24b1c8391b5e216446c88d31a3e2ae455e8a990d2e36d454a8cdf18b610cc1218d7914de23ec4b18985142a34ea6d7c83911b2234c1d78ab9157a347c34b8a991b6a2a546d788629b6b00ac62a89851b6723ec5378db18fb2228a6d7c8d3157a0ebc41c802b004e337c62d83310866118c12188a706de29bc14288fb1522258c13d4dad8f0236ae1d788629b530ea44314da782e20fea4b5c427113123e647c896a9b4b1fcc451496794aa259a6d1cca7142936861d98d9f8f0e218a6cecd9310fd366e1ca884314a223c44ee8a1714c62a1c0128d1b153a3664556823506de108c2128075084e132455c87450f4a21f26ccc02d0056325a6cbc4c70e7d32be65788429b2b20f42248cde9b272f6c4c44d379a6e19346b48d1a9b232f6c4ef4d8f8fbe363637f874c9b171bfc3a84d87872a20e408e8d89152a0e5c6c34d8990720cc462d8d091abe111442f87871b121dec5584d8994fe00943a48265003a07f41b78373084a17ac0804d8799a62a426c2c7070e9d360e3268d369b031bfc6bfc7df0e9d347e21e8d1e9afb24443f880869af7096c3b54d498672114c6a44d798d2e229a6bbc8dd1aeb20e463f4d739ab225926b8c7f7117d35be6538a08926b00ac014802702620d846ad89349adb0c2404d4d6b91e628326b4c9e310fe23dc5354c0b981629ba6b3c24318b5359634d8d638dae35862a788a29abf0eec4304d5d927223dc52c88469ab729944c34d5994ca285a6abca591aab284c49c4d538fd21d526a8c6711a9f130c2e44d4d91e6294a49dca5d1275352e31b862e9a9321c41fa4d478fde22926a2c08702be24446a1ca5f1279350619c841707e934fe68d8d3710c134ee1d7843d1532118c015802718aa2a541988c5b06de34ec69ec27b152134ee015825b046a2ac45568d398f72313a69bc5eb153934d6389859f098234ce28784a89a630ce441e8871071a34be23783f49a5b1a5c695c7e9114534a62ec85591145349e3f288a29a4b109c1d1847e9a4709d45484d21883a0fd268fc339071934761b587449a3700b40148d0a9a33235c41c8d17875234562f888609a2717c437c4d118e0e295c60d874e9a1f172441488949a1b132403a4d0b8b1216da684c83906620ea41c64d0791ea25a2682c78110b912f625e85c89a071f2403a4d018efa33fe1e2885e99fb19342dd4cfb91f629bc4514cf983fe0ac267bc68b114533d64258cf390fe33c65288cef94ca298a676c63d11e2298c43f4ceb91ba2172630c02d00523182674c3bb10bd339e438844317d13396435862e99c71e1c6594ce18d22229a66fc33107460e3266eca9119b700ac0138c7d98fa09ea64acc9512d1333e5428a7d108e293c47d8a6f114e22942ad8cce99b32ab466bc23506dd33462ce8cd099ab13645f34cd38f0e217a668c65f0c5d333e3fa8086931f23e44c74ccb99962772666c987199723c4664ca51108d331e2148074998b0cc41d2838e998723dc4f14cc191b2218265fc727197b16dc65dca1b1476278265cc35d196f278c509898c996b29944ee4cb3877e218a658cc15131532be52788fb14de31a2656c7df109632ae4528ca9949e329e5388a6e994b12ec0114ca38f722ab2650c74d193f314c5274c9d983e212264dca5314aa28da64cc63d10fd325e37f8726992b28ec52b4c9394de23ec527884699230cf419d802292bf29344af4c8f91b232361d7885e99170f7c4cbc8fb132d3226191881c990f0e8c1c74c85919e2252641c325190300ac014835c98ff0ebc4304c7d92d223d463c4c7b8eea217263cca57109131de2f5885c98eb112455e4c7389a217642ad874c98e327ac637ca5514e931b64898c6b949a270a634c7e91149319e263874498cb164434f84d10bb1318e1d18c5c98c3162c2db4c5f8e221ddc3b74c1d983a261a62ec4270909316e198883907520e3a62cc869119e315e213889698ab0c94201835898a729c45104c518a7e01d2627c6ff0e4931363df87c100c1312e21180749893162c40e4c298a6a30a2623c2e705513116245851f0a1a12d4621c9c714ba26ca61ac56d186931063fc856d013530fe38087a70f3930f641b883298771c043d7879a9873298461bca71145130d6186809a98671c640114c318a6e0b5403a4c2f84860832616c2af07f530ae3eb8bae985314dc44a4c2790620fac3174c2585560fda611c5b3099a12ac2544c218e2a20ca60fca17183b29945284c1b9476289a5f0cbe1001d306606a85b4982f05c43174c1591ea286a609c5dd0b6a304660589e6981f225c4568832981b239c06f88e5001d302e47d89da97eb003c10f8bf4981316942d18022980f19b403a4c059222300e0308c0191ce24125ffc7d70e9d2ff647180df17f723840074bf981ce2fde0078bf580c223845f9ca5d12052fae043857b17d6243a5f8c9e711f62fbe527884297db271c5f5ca5d13a12fa6199841107e92f9e417882517ad2f9626b8be38a2a12a25f0c08711ca297c4884bdf9222021a5eec87b17b723cc5334bd9948229c45274bd784b61dba5eac22706e52f4e07d85cc97a308d43a14bcf898e17225e6c173002201d25e5c031018a064c0b9808900e9) (ReplayFast.packedGroup 6 0x2c9447383c507762c0410e8b0491cf239c4788de3164a29cc7458a8511ba234c58c8e93965a1f64748c8a31d1f1a5c5884e8b841e1c0447388f11446378c5928e8b1602087458280ab01522154242842716521dec47388f1146a288c59087af16021c043eb874f1d1b09a44064e8b8156029c149829d04861df45ff8b2097b72f6c50c4e6d875239b26f1cde311cd3a261d184849d030e5442348e791ce2c0410e8b0507463a02743c26104193a162c988e29d071a2c3154e8191ce2c0410e8b05041e39b41fe88e7160208745828a631cc7109c7314e7f81f6376273ec427160939967348e650b6a12bc72e4e7b963239e6326887a9cef0cc41ba4e758956173a739c7a5113539c62c6858f17ed39be06a8dd89cdb0cc41b74e6b866a0cdc0114e698e021ec425887229ccf018c545836f06ee0cdc0804e658e021c8c2dd85b30f62163472e4e63965239863d7887c9cbf0ea41b94e5d95822a1c04e80d901c62fda72dc3fd06dd396646588949caf21b41f94e4d8e0230163d3872291cf239c590820f0156029c72648e594be23925f9cc05010d25d60308bf312b523be4ba850d11de273a473c7010f4e1f5c47349878bd62c32473ca17041e02ac0538723130e2c944218a4f14a623ec4798a21146e1d3c406824303d20b0414988e7074a2c124c3c0ab014e1e1c1d9829c91cf099c4ee898715822a1c05580a7013a210c5278a5311f623cc5108a370e9e1d34405880d048612242928293072a395c47388e5120a26d4007806109660ca406e858f06b606342da4e5785d22b044ae824c9cab1e8c3ce85230a19394e1df829c9ca302ac0548e249c9f03841ad4d0b81ca342a726c77f04b60a5a725c68b0c5d392648180609c8f11244604e45815602a41ca8e43887a11ea720ccf1108d38fe4238e3d8f5238ee5ee8a529c73110c2404e378bee2c4457e8e358b1238ce07285b49c631dfc1ce8b009c5f0e6c4234e218be22c9265eccbd0e452fee2ec85b7099a3882471c8e317f538b62f98afc9c571ebc43d4e299bc62772713ca59198616d2712c4490905388e072835a9c4312ac27c4e1f997616ca70ec2a3054e181c302815702b6142c2838bf6938f29744e34e1b893614cc2654e1983fa0df41b94e178b3a18ba70ac35d06be0e541fe84849c270eac708c25b0535331e2158cc69c1f14f429c873e9c1b097c3b54e0b87560e2a702ce051c1319dc3e388949c0b340c7024e0783c219e437a4e05912a225c33c8cc69c0722fc461844d18691f4e2a180750cf21f4a700c5f1172937fe29f84ca9bf737dc3e387c91bf537f638887429bf7301c03a8df9885622626fbc895112e10a46034df590d221ac5e38691174d301e3378c069453220c53088fb145229043cd8601103937ce22488691185375e1e18dd69be3109c1b84def89b61da26f6c82d0b9937ae25d87429bd3307c4214de788660e326f2c8f114161b4a6f1c8f11bc329444214ddf88ea0dba6eeca751bb735344214dd986620dca6ebc1e302a137563d2873e9ba701340a84dd19996346a6e7c68d0da5373665a8a509b970b7403a4dc984861daa47bc8f71439371e1e088609b8b0e5442f4dc390f637066538a609a772ad469d883900ae2a341da8c749b131e944084d3d8f02218a69dcab5154234ec69e8057151a234c55e85f70d2e20e443187810ef62ab46c48ab09b3732c41b04d3d80ae0ed45464d2398e2176266eca5513d5336e11a829899b329c44f34ccf9816228a63ac5f710c12a1641c885e92d317dc431496398a6285249cc9691561015e0838963156a2a8402b839d07362a4454a8a8519be24e463a4a8586620e54410883f1562366c42183fd19b229424b4cd99155924e66628cdf04b610cc6578ab080af258c55a8cdb152a2a840858969107e2ac441e8abd00ae2a140158029004e211c5278a5114b223ec47888f7144229bc4c3893906ba320c098881919ba07644a588e3121e2694667843905ea0be43aa85d7114533765428a7d0d2e35e44518da50fea26ae0438439122a28c44d54cdb92c62a844b483a3107e2ac441e8abd104a2ad44238a4f11f6288453781070fbe32b445184330bae0e24121875292d32a844b18ab50216041c66d8abd108e112466f8a95005600a40138a5114ae23c447a898712d20d74191838d07260eac1218d3c99b700ac0148027108e294452c88f111ee261c49c813119ba2a541ae8c8306462a6468f843d07560e4c548824319b533764238a5711ea25a452788fb14de015c542802b004e29f41988cdf074610cc1c788a7114a35e412186a903b2252c471890f19ba021c55882ed04b6348a6dfc7a910f936f62198c6899b323c450b8d9919b136ee4958a5d129535862a68d6099bb0cc4667843307260e3412183a519b936e643788c29b6f0c7423d4cfd805a00a467e4d87866610441b74d37940e246604388ef1231258e0838aa112c6048c69b8d869b6b10cc6bc4d839072218269fc40307c134de1ca88391a7e360c54a88dd11b2347c5548ab91532100c69b4d839a7e342421988dd11b2234c5548ab9157a1a5c6bc8a6f11f628246c186d29a7f0e5441c88631a7e2a541cb8a9111ba234c3be878315522af45588aad0d2e36263ef8d991b46228a69fc839072a218c53f8d0918b60cc41848d3f08c60dbc0fe877b04c934fe41c8ce292c7)) (q (ReplayFast.packedGroup 6 0x23ec520881c9deb007400f871a9ddf233c419871118662c7473180d31dde1d5c7234ef393d229945214eef963a233c5868b1100ce01943e78897084e2c1477785f91de304fc7284eef97f6217c609c0e5182537966f289dc9823176460885b29dc702b40538ee31dcb129424f84f89dc702b4053808d158a019c54584df099613e2619cac515161c5c61945a78db6169a76fc08d0112019c03186110d0e21a436245a79dc62c345888edf164a169c31b8ee515fa210c776c0ab0152294447889dd14c63b4c0728b05074612141fe842710fe2ca2775cee3161a2c4476f8b250b4e18dc04680890d863b9457e8ee7108e294447889dd1dd33b4c0728d9516093b9e05580a9072a3892772c0a9014e05440a5839501aa332c7694ee3811a022403380630dba1b0c46786889ad735ac5294edf811a022403380631aea1b7436188cb0d113b7621988a69da30ff443f4e81899a02b4053878109ee2c742558c89843a325a63fc9e711f628243694c13876a2bf22d3cb0d0d1618dc046808900ce018c60986c30d12169c59288cb106a31fa2d3cb11020e162405480a70b4e177406a89e7191223ec5828a4f01ca3a0457e4c13820e2c3458885890d1618dc05480a70dba3b445828c13164a17742d389e701aa039447d8afd149e3a02609cb0d0c6e1a2c36e8ed1160a041c58885891dba2bf40728c129dbb02a40538063151604541da810302a53b467688c891cca2c92644c107162216242ee89e711f6276c5278c890b653a067408152991312ac644801f022a2bf405680a7011a2b1427f84f709be38c44244c898152029c0448ac51912046a768c107162203542d34e659072357a2d3c58918250d9e5888637015a029c0468089158a019c0318a8b0c1a1a1c36286810b4e233436d83671da2399274fccd9149d399605680a9014e2b145458e6515fa052c0648e9e9ccb2c344118e651052225c2c4868b015a029c76e85b31da612ac0728b051dbe293c47d89e70bb23b8626684f69dbf0e546af884916493b764ed88fb13ce1a2c5868589015a029c0338a8b0bb2133427b84fd0e6e12742654e65815602a42424c4981aa03941b88b0486cf183476f806700c61a0436d86870112023436288cd0b4e2c54418882d1052208c5868b110d1618dc449844906ce2bf4749838d11821f5476e89e711f6276c6248e35160931264f488f113e616245608a87013a10741b28b091c3a27a44788a431456279c47d8a1513b616cc2558745163a1c04624879d06561ecc7324edd91820ff42c480ad014e022c5628edd160a17642668393074a09943ae84fc9dbb03947698cb71db93b7e044806301a205d276ec08b00ca0e541ad832516120ac41fd4e9381122b14066811a86cf2c3405680a9014e2b1454583671d26052c768c0cd1d3f008c251849d09ed0d9e58880a9014e0d9c644c3a702a50d9e2c480a9014e0354769836713b6054447d810719113a561da88609d27018c54580c9020532264f385dc8b4f008400e860d0b4d286e74a8b2d11ce286a428c8e710a22cb42f88b1914371a5c75b485191ce1c044288b290f5e1c9450c88f314ce17ac2f88e7b1619261e35886f690a3239c3808ec910a23a5247ac5890b652146434885500ca1c7403387cf112a1b1c4c38637143623d44f08a1511f6290442d885110aa398c380871d011a022c033806500c62a2c2d485890d021dec3c38e370ffe2c1445f8c8906e6183411d820310652fee47387010e3a019c03285eb0be22c3458c8bfb10aa1f3c3d38725142a286c47d88f514de27847498ed30c6e193474f8b2897f72fec76e88cb16521ebc7684edd97f617ac58685f11632239c380871d00ce01943d38725143623d44f08ed30c6e193459488691db71f3c44a4e118156029c1d98e1097f717c458c85eb161a2cb434b8bfb1b613b663ea88a29daf16940b94bfb8b1202b40538a6f14ea23ec47989db13d62fea75bc7010f4e3ada731ce631d632bf42fb8eb116493b3e380884314a223c450b8ec98f4e1c92731c0d511ce1e9c7318b291d923b3c5924ed5877e217a767c5f116323b3c588887b14ce23cc4ef89871da716242da4ed18e02239c2f88b1916521c9450c88f314ce21ec767c64d130d3b36030850d138e240a765c0ab014e0e547084ec98e023b1e6f487249d8b307c3924ec3907a20ca5ecc81d17b22122760c827103e3afe13087729d7b09843b74ebb8bd62c9275cc86b1d67198c44c4e639d661e9c73180d511ce1c0438e806700ca1f3c44b889d10d618dc2e28b15161a162c2da89e111ea286c3924eb78fb23aac4514eb58f9e226a759ceb111b22c92758cde90f4e239c757c7010e493ab628b86349cc71e9c7314e9f90d22252731ce9f164a0ff406a88e71cc62c141cd8ea7999a0d82731c3fd0e021c9450c88f314ce398a74fcb110f4e3a7a751c71b10653a7e74a83fd1d3e047447387011d4e3a8c755ca6f11f63aa650a87249d4f3a9c428885b01162b140318a8b0bd61e1c3bd810502020d8c00e80c304ca0e3a753c71d015a029c0468ac500ce018c54585eb020a04041b3801f10be132c41b84df09f13a963f4874c9d47232c5968ea18fb23a7274fc0d516521ebc2f88b191d36261a74ec69711453a6e2c4864d0b6a36444414e998bee2bf274bc87111813a562f88b189d172f6c73048e79bc6) (ReplayFast.packedGroup 6 0x30260bf8a8b158a083c1ae8323064a20cc5848c090c2e07fc1fc4c13872a2c440bf8669161a162431b83fd11261cfc3a084ab041e16cc4f18a13131a304c1b04e9990be2fec1d48b0501ca3a62777c7751ddd1a1e04680670d0e30ca49bca55126d3ec646988609f5f3dec58e4fad8f72363c79a887a9f5703d41b84fa98112018c7d34c9195162b146484fa7867a05ca7ccc7111c430cc44194a53878611ea4e1cea51641244e21988a48d0f007c0658eac82ff0d9c05680a900c6019c0bf89130d021a1c46d86f892272c541b386371c4219cc58c8f99164a244c6f98b2c92271a444898f9d1641244e3a48b110b221a44560809d1f36210c3f387e514a2294c5278a6514aa29c44f98a0d14ea279c36988a70356021c4898a4d13861764302849109a93c364518a7514aa27ac78685d89f4b17643a68fa3983627b27d0c0ad014e2b1404684fd09fe12e426f4f9f9952228a7cec7e91f3737744514f999f3205fc6ba4f47815602a42198f4698df20744518c6f14893e6646c8e209f2f363c77e88a69f2b3bf44514f938ef6218a710c17f06ce02b4054806300ce1a1437c8e211f2323745924e138efe384a710ce21163a2ca47c7c6371f1b1ee44634f8b9bb6299a7bec87b1efa299a7c4c10702962bf27c3c43307153e165308f8394e229bc7b9c7d9114938861b380ad02fe02a403180671c421a1437c8f731f0323545964f7382fe388403380630d0e2c5458885910d4202b405384c71ee613dc7bfc8a3099a348a7beca5513d617627bdc7811ed13de641f87689ee73da43bb8f178fbe2c82710ce2111b63dcc596817f162a018c0338b190d023da43bb8f1716413dce4678e219c4205fc58a8367015a02a403180670df21a047b98f689eef08d45824f739ee63dd63bb8b209ee702b405486f916323dcc5968f178fbe3c5a7b9c83d1edd3dc626685d89e2f02b40538691114629d452a8a25098e13dc2668f169edf21a445f4f6d94ee204c7b5ca3b14713da626380ad014e13fa710cebb02fe0d9c05680a9014e022c031808d00ce388444686f90ffe1a04263877709fd3cae0a98afc9d77022c04687110ffd38860bf8b15015a029c31b8ebb164238845968f2b161a162c77684ab0eee13f42668b110d4230427b2c8431b9a16ca795c7771b2d388675d8b211c423bb63bb873e9c4305fc0338063015202b41b38e21119a1be275dc08d01161d243ff4e21898e1a020bfc17f1621378e38882350ef21d0a0bfcebb02fe388262ec7a71d5d238605580a9077631720bfcb1506ce018c033817f0d422cb44708df30d0d24f63d38de31d5d240e489808691c3179475d48c79c76210a462c8c5103e231a0bfcebb162a1644560809d150e18dc4708b2d1206211c5288a53149e299452a8a7113ba298c4f98a4314ea279c30286071146229c2ec85dd05f215640d980b9010e244452f893d120a3bb45868673165221ec43f817f18993bb6769817d02ba0f643ca881c920723845968ebb0dce240c716ce2d0736169c5824903872a3aec37386371e562ca2470cebb0dce3b9c75d86e70c6e211c47086730be62c347768afc91c32c542c88a4f14e2279c2ee85d914a2299452189f314c62b0404e8a870c6e2ca443d887f0c0a181c29183fd02fe0b2c2488155017201844818d4914ba2c2447083d5001e1c3c40e4ebb962a018c03386810d0a3d9475d4f6790b6120a7b2cf65165a0d9c6f9c83d1be53d9658c8f639ec6295453a8f609ec7294c4214f618d2236c27afc3a308f53d7650686d89d970e747658b009be7233c6f94a11942628427adc33910653d6625c85cc9eaf30e43ce4f5599e222127a9c4d909513d463dc87229e9f007c0b88eac9e9b0ac41f94f3b8f5220321b3cf3b06ce3d245924f4b8bd621827a4c8d3015602a42248f47875e120a479c84314a623cc5338f409e8b17b40a943678c6e0d9c5948e3d9c7a210a478c8f114c63c7a7a1c40310fd3d0631b8f1e9e7f114c4604f3d99b228221b3c367011a022433486730d7d3cee1b3808d01121b0c32f86c49e73211479bc7b91c753cd66298a609e6729bc798ca7114653cbe43d8db314c13cb619f82b09e5702ac0548483090a10cc1fe88a71e53370443f4f2790f637044514f259e022112791cdb111f729bc47d8f2194c23c7e3d4887a9e3b33bc5054f1b8ffe230278cc7d71e2f1c1c3a64f159ad6210a789c33907e53c463d288969e1703547854f0f81ea0dd2786c4cd09f93c2e25585cc9e133bd44194f07843a313a782cf0110853c0e3d2872298db31b40434f019b66293a77fc0e506b93bf653a8efb94aa289277cc77b10b93bc61d681509dd70394631ce271091169e05580a918c50d9e046808906ce169c3614edf86620fd21b3c06700c60d9c34486b10d0d0d9e41e83669847060c3694367811202342d386bf0c1e2c345888eeb06ce3b7c778833b164a20bc3458637158a2a2c19e80231846211c77bc3951ca1308e2c48a4f14a223ec47889e713ba308c2ec4ef1875e232c42f8b110f023bbe4288b1c9dc71e0442f4edf86ce3b7c4198089011a169c35f86131dd602ac0548ac51516233c7778ee30e261c540118ef10bf238940a2813f01a53bc61d78e51919e3942771cb110b4e3bac58e8ee31de221445924ef18b4e3bac42085f9163a233c05480a71cc63bc41d681489483))) (q (q (ReplayFast.packedGroup 6 0x1fa44218a571476289c1c482431b09279e7fe89e713d620e45c6883d172220fc5c5881f10461f7c50b87df17062c3454f88431f36294434586a114ca2e145318dfb1486352c5c74ffd971227ac41f8b8b10722e3441e8b91103e208c3ef8a170fbe2e0c19c88431f36294434586a114ca2e145318a2b1486070c1fd8ca5853e30fa521cad902363ff40658d41171d285e4f383ab13d620e45c6883d17222e0c54f8115009a3e6c34b8b8703c617cc23f900302a5279e4f58387020e0eac41c8b8d107a2e445c1883f1716207c4118ad9153e1f7c50b8b8910863e6c5288a57149e1a2c34b86a114ca28ec5388b87170a298c51389e711b62e3c52184cd194a3ff46a5c1c31a953ff656c811b0196352e6a58f1e994b17cc3c28115009a0a6427d82291949290e7fe874c942f27ac41e8b91107e2e2c3ef83ab10722e345c186ff10863e6c5288a570d2e299451d8b87142e298c5218a2711b6363c5c785d30f722074392887d041e0d2c6c38b5ea00312ac7fcc57309ed2896406820f06220a4a4f5cb8306720eac68f8ff9171a2c3456c838b04ae40045c8825b1716090c08389eb144a3fa63c1885e944b0ce41d58d1f020e0e2c121825b17163fe45c68b0d15b2095c8008b91170627ac5c48d81144629945318a2510bd3cc61fe887c944b2e241d5833907160a2423e83fd082e39845c749eb875623747f48b8714ea1f7c34b8a5513d628942ee88170e9d28867988a20a00321c44699000a007104420a81029ff33fe45c150019182230c2b781cb01353fe67fc8b9110e20eac19c838b04b62e2c12982570486347c083884314ae293c51d8a71144e279c80081c31a920fec20982b0a0032b64586809b200223243ea8d84a0031a2c35c85dd1fff16445c24ff987560ce41c5825b17161fa47fc4ffd902e177a7fcc3ab06720e2c12d8ff917153fee25d84fa99af0eac19c841119ad3fe619c838b048634444214ff7901a3fd643e8ff399de28d27f8c4c50e7d3fbe1218fed820e0e223e6c7a510291f2e3e580730f993c260688f08937f29744df4feb8e4a1cac38184b29fd320e446e88d3170e2e4474e8d790fbe10cc5c58fe784b60e2a7f2c26107253f8e038806f0f9d3f862ce86691132385c7efc62b05c2065461480749fbb1c441c8c4db0edd0e261c88825071135ee41f8d7a9fb7211c74f85e09fb3299c506865310fe06143694ebd8e3220fc75e4fd7860e0ac27eac67d0cf601d27e9c6770cf201d27e8c6950dae3f3e2a585d89f9b11bc231838a9f970dcc1b7819f02013f26223811707193f1e437887317013f165d5887116e93f0e01a87429f83290c40e4fbf84521d026b6c0451ad93ef62298f0c9f7700c401a85cc9f73116c4614cb1843a32c47834fb795e2026a487ca5d121d32c665883589f5f126c28b4f898bd62e9a4b1c74d12c61c8a779c81d1de617627adc031006a173a740c44311912f7658e8687164a210c5288a65142e2f724eec4cd13b92f763438a6f927a2c924f1c087021e2454518893093bf0c941ac49dd820e177a47bc45307251a1e3438b211eb629bc588817f17ba19a4586866316320d9c31b88f7160a2774596869713be36c24eec8cb106a357a47bcb1d0dfe2c342c4886b0152029c04480631516019c47b8b2d119620d446187d713c63b843a68a23144e299451d89dd13da16d42ef80d501ca3e224f1c4cb1c36007c24f85a30c6a20cc1f7817291ef1bfc2c480ad014e1a5c3ef8fa5099a3b8427e84ab0f0e16cc58089e311ee3a027adca6f0d0e02b40538ac5011a3d6a537c63706ce2c443438bdd02fe198c58c86691f5e2c324efc5890152029c53a8a6f14aa29c44ef89eb141216d42ee86d30776035408f810702922bf27d7c5891642022c04687ff0fae344c5968697114629d45378a5514e2277c4f58a090bba1b4c2fb8afd1c6f047c7694d13919620d47b74bdd8d0e2c843eb86370d0e2c845948d131c6e3a6458e86ff0f723ebc77084ab14331c8c5ee8a189f6b299c43d4faf8d0e2c8437f874d144629945318fae9dc302b40538ee09f5f18dc5948d131c6e21ec3dc8fae9f670da43a14f7f906a2cb27bdc33106e1344e5948367015a02a403180670d12344c3438b21015a029c562808d0c6e1b9c4688b2d1eb62c7437f87b91f5a21ec2668a6709ee29542558a190e453d6e3c084ff09fa12ec26f4f0d86720e4a735ca8b158a39aa74cc5eb1ef532ee43d8d910b65312652a89de8d0f1dec343485199761c8a343c687106e214442e4c0990e63d6a428c8370d0e2144588817f0c6e3024586865f11a62c6459487a9165a1a5c7974c09906e1a1c428806700c616a446e868890a32c440bf80ad014e198c3348b19161a21742c488cb165a1f6434b8f0c8d0f20dc588817f06ce3024413882d105e1a1c3888b1d1cc6214471b8669161a2fec74c817f0cd22c3405480a7112221640a48c4915f921466048711163a21445884e3780c6019c71b4eef94aa2862604c0671812018c71bc5f10bd61a22609c9ef142629e44514c09962205fc3348b0d1dde16243318b19106e022c0468c0911962cb440086970fb23dfc3b44c09962220dc777885f075218dc1b38b11106e05fc4358669161a3bbc74c8b1d10be0e54045808d160a304c2fb8afd01ca38dc4f18a13131a30243a184e10ede1da440083791185) (ReplayFast.packedGroup 6 0x23404486c2a0f3398c58e50778e023d4283ac7010e453f0e0198fc2a0e702543615071806600c41b946c1866a20ca35ec6c1012e1af2837c093011e1b0a80bc1cb02353f9626184f69f8312e427b4f4f8e2e1da2702c37106ee0cd411d4af9956e2c9403a4a8395062be443d4d418b9a06842e44d21866e16844194af990fa100c5b2863d16c52bd64f7863d14892b3600e833715992bc67a1887b0f722d9a576c76b09ce1dca574c4030f722b44572cd9310f92b86021804507112b76038817295b300cc018837695ab011c0228772957707fc55d4ad1843a3152566c0f515930dcc1b882dd04752a0e541887a958b17ac7c94ac38bd634f255dc2d104712a0e5bb863d16e929fe10d8c4e94e31b5451cca391029299646d8e0494bf21cc7a740239546008a524ca9f1491291e55d8a46948b2aac5224a3b956e28ea518cabf1461284e54b8a12940b2a3c50249fb956627ea4fbcaaf13ed27ce54989f293e32a6c4f849ef954e27ba52ec83f1fc929564368d20949b10f46a0409b9516026a4ecca8b13b1275e54489d6808300bc0204037950200da4d7c025135d292e0199016809f00bc0274049813e0122025c09f0095012601c8048809700e4025409b9506026a00dc01b0135006600c809a802f005c04d402395ba008a524cad90045291e57a8022948b2b940114a3b95e2008a518caf90045284e5688022940b2b2401149fb95da008a4fbcae9004527ce566802293e32b5401149ef95c2008a4eccac50045275e561802281230244011408f811e008a023c047004501160228022808301040114037806e008a4d7ca7f0045024e04980228087010c0114061935e0182007c9af001d26064d78980926726bc4994087940a021a4e6ca05139925465028950921328c448448ed946223b2475ca3111d526e651889b89243293449048e9949a23a24caca4d1329255e5268956925f29344974927949a249a480ca4d1201272652f89fa9363297c4e4496f94be25ba4aaca5f12a9249652f8924934b29744d2496d94ba25b24adca5d12b524ae52e892a928b29544a2499f94ca3f02060ca650181266653289f2930729944cc490d94e224324bcca7113e10b364d882cc831f26c40c749179362245a4bbc9b1133d06e650981b89237284c48d4915942624524a9ca1313ed252650989ee923f28ec48f41fb947607ea40eca4b1039251e524881c928b291440e4943948e20722cdc9d90b3524864eb859a865f260c19742cd92f20b3248fc977059907ee4a981fa837325240dc491d928e06e20c7c945031d246e4a1818e8183247406049179242030248ac91f0181243648d80c0810f245c0434909922a021a030c90d00c1241e483806091db2424030400f91da003a475c8eb001d23a6474800ea0db150c03a49638dfe258a835c8471761303e4348c0e9e13033c784506987363baa7a7c5a51e9d380e0238e029c330cec70c4d3188a634c26a9c7071aa5419e436889890cb0f244324fdd8eee3f7267fc78319fd3f9619d8fe4a0130f248045061907e41827f3c83f1fcd3f261d68fc89a430ccc6904f99907e3e62703c8db1c0d340641b8d009a8321b46a04c41808e31020ebc0a103ad076605081d881d700a4075431981460c62110c02b0441088e0158222822300ec088410f8076043a126c03d0499093e01e824e89a700fc26944d5807e135225ac02d096931160168c44896700b4259457b814a15ea024c0270091012e013804a81d300a40744c279056309a80bc2d1202d416e46c905aa0cb0eec6c348e191b22382708c77d1c2137fe01a8dfe89bf011c26f4585815a161207fc03101fd04060188100820700c4081432181560c82027c041009d311e15c8c4683cb02a40f24c35808e30d208dc043023504160188104848300cc1204265808a0992265c035099508fe019823e847700cc11d423d806608f211cc033047127ae05489ea9f5f14cc7d74fc59f8e3f1270dc0351c35418e3c18862a0c30ce47f3505f8afa13da759c4171d6541763ec8912a0b721b480c49e7887a279a82ccd6f0dad415e2b68800a0ab30fc517ca3b145d414e0ce8680a0a301340a9504f903e33fa826cc931d39262652a8988a0971a845c250498f3a411e5288a2b94ca28aa819c19108fd313641d8e96922320d474b4905a06e1fbc043891114be24146269032a08b12ec2544a63908e298c5285043838e0fd2820c591170540fe06b812aa07b062c43f490f921e021a81dc2d5056140e635a88c4a06f194c81ac40b10fd40ce43e887b081610243288060a0631a74453502f81c2102c1ad502d83160d6a485c061140a242a815c6a10b221762814c8170e45409e3d28744a04b18f45c24a39947228ec5074ff59fea202a811c6ff17112396472800e937728144dd50218c7a3c7a80fcd111089300618c8061180225f280ec48d203701842598907136f29344db4d4b841e352a4daca5f1369406620b889690cb1e1c2fb8864a02f07fc11f5015809a0522798c7b91e61404e16882b0a023081c10283f29e9b209c41787151e99403e3ec900d9d3a402e799880ca01301342fb8150a00f18f443d50059b8221f2801c3fd14c72994531887c9ffb0b441f94d4b8f4a1d1a521c5830de5289e3488d2a942f1a447cd49eb837606440f249e78756279c4f58839171a20f45c8883f1716)) (q (ReplayFast.packedGroup 6 0x162c4f48a0b0bba1b4c08381cf10720ebc241885f07120e3417e877b21c70cec1324d83878e360a86fc99f14e542a62c590a7108242a44f28bb315562c6486e905393d217642ee84cd020e20e41d7838d105e20c4415833b067a2b8486f8cc71132414c23f50df985212a42a0853f112927962c583250c72437c4f48a0b0bb2177436786d30a9634ec0d489e5072e36ec30389f5189243944a24dbb8352055c0ad81d71b76043a4f2c0a50a9600fc10e858b21c61c0c38290e513b627944bc898f0c0e18144ef815702b6147486350e58e0a1c0c37f803f1da6037c86b50e3814a08742c58325128a251c40e89f51986263c30386051da6277c0ab851d01ca0ffc870c1d711da253a86fc58b21bb0c9486dc701133d436601f855121af1354868c00f138942a610e858b173e2c3c56d8b950c7243345058a73114e10dc21a83af217e0e5c85450cd95b62c3c5508325133e42d437f8395173220dc3bd885ea197429c5d58ba1169e2e4c8658395072e2ce463ac83918e9432e2c4821d16262b7c55290b512ca27a45058a730bba228c08383af0712090c13b83110906073c40486d6a16b0c9465a8d5b133e0d744ef87030e0a039c06f83ff11c63924858c64b215712c42d94dd1a15637448688bc49ba342ac85a8dd121a22dfa6e8cdd117122d2c5c28b8316be2e3c1cc8591064a21a442388c314a220ec4cf86ff171537466e890d116d9374619290b10b16432c6e88bb316a22eb443483991186211c41d8a51219a2eba6e8c58b064a18e46e88bbb16a621a41cc88c3108e20ec5288bb721ab1c1c4cf50d391d2272a6e8cdd116b2434643490cf907a230a866c6ff133d37461928399043a211c6e88f6514a2293c52c84b1095e32d46ad899f19b2284476983590e0a176436780e701be0ffc01f80a517ed432e5cb8b9d10d2210c4618a511076267c37f8b98a16342c46f050b5a156430485a8b7716ea1a345b950b5a16a2d94862cb630d1a2d8285ac325216a294442383991be62d62860cb8721732e143468b82a16b42c42c5899f0e022eb43468b96a1632e8c5d48b9310d21624461899f10761bfc5d250aba14e43248558b8d156a2ec45ab8aef17722e9c5be8b9b16d618e42c58325216229d45398a79189225144cc8a11218a3b4a858cb7d064a18e410e8b2315de2ad48608395075a2d04857c0e506ba32dc76950aba192429c8558b7716e22b4c5838b5d16ea2dcc31c858b1086285c5288a4f14b232d44cc8cd9194e284476986070c0a177445386cf01ce037c85c50aba192429c8558395075a211c5288a4f14b232d46ad899919b2329c50888a7114610dc21a90af064a320c8588b5116a62d2c57f8acb169a2d3c2c890b4a163228c6ad8cb521962e245858ad7170a2e0c59a821d0b2217641ae899f0ab2035c38190b0a197432c072835d043a2eb45cb8ba30c723b4a865cac715f62cec85f8b38a193429c5e38bbd176a2af457b8b2b16b62e045cf8b9117562dbc10e8591108618e41cc832514a23d9465a8d5b1332267c25884af0b6a0d643038705016605f4863c3ff17ed42ae8558b8d156a2ec45ab8aef16462ee45d38b7d17362dac31c858b064a430453a8a7314f231244a28999142216d4862c7030e0a181c36980b302fa039447181592187252c0eb50c1864a162c31c821d114e228c21b843521520e5c85f8a0d1416312466e8945133216d42ec87030e0a181c059855917c142fe2c586390d9e1b4c6b08909129e075c0bd81830c0e16d462489f4a153229c85f8a0d141626244cc90a913bd42fe19286d3039e11fc1fe89df217b261485dc701148142ae8558b7716e22b4c5838b7516e618e42c58843142e29445278a59196a266466c8ca7142216d430386050bba229c36786d3030602cc85cc1af02ba152417c90b79a862f7a855d0ab21662d445a98b4b168e2d345a783250b2237745658a9115fe229c21b8435108642d631c8a5114b232d44cc899f142216d430386050e061c1436780b30a922f82859c39916be2d945b186390b16210c50b8a51149e296465a899919b2329c5088607114e056421a90aea157211c5288a4f14b232d46ad899919b2329c50888a7114610dc21a90af064a320c8558b5116a62d2c57f8acb169a2d3c2c885d90c7218142ee899f0ab216cc2da848b016242c63828be0a15f2d7c5b28acf16062d8c5b086390b1617642da86d30c0e17742ac81830166047c5ef892501d142ae4238a4f194e228c5288999064a42ac5c48bad172e2e8c2c88639133e1e5430250ab908e29446ad8c83064a293c65388a7086a10dc52c8a1119b2295c683821d06b20ff420083ff08fe11f40e7831104ee09fc121803d013e0e2408390ab170a2e0c856c5910bb942ae6b28ba1172a162c2ee4d658da635943258bf2a1530f4430350a7a14e42a45d086a1172942a634886971725429e5da8b9f0d1a2eaa6facdf5176142965d8863d174d428e2b0856b09f9428655a8bb115de2c8c5a086d30d9e07540e9909f8af215dc5f9509d97321f5c3ce509b99e2398284cc0fd084a0dc284bc1c702e942565da863d1755424e0e081e4a12313243a2508f860e0c2c106508d84be1dca845c08f01261afa844c56b09bd35fe3838d7ea0ff41fc843c7af177942165e190838fae1e6a840c1c702e541fe83a8bbca0fb1c6438b906ea0f7) (q (ReplayFast.packedGroup 6 0x44ce3c08c8d90723232898c775106e3232637c7070fd231ba897ca73114544b63888775106e1da288dc12122362dbc895cb6516d63d8c5b1511ba14e446c5e38b9f175616441928b5b0732211c528899f149e3364894c5d9092a1bf4383870f1786449c41f8bc3099a2bdc55e87690ede0c2c40085470ad2448486b80af04c228c288fc4950ab21e5488f81af0c15449e38391238eee2f0a88fc70f0f2a1f7488f511ba14e446c5cd91131699446e853911b1e0a2d5a88dd0a7223636c453a8d4d222a448a892c70d11c5448e40b86fd0e0e1c343878bbf14ea33742ec8777107e13345df8ebd099a2efc3b7876906162bbc55a88010a8e15a48908a3b015e435a890c59f098212a288fc60b1206056c474511b864a446c5ab8b4f0b2244764cf8de0a2370c94888899f0b222e9c889c3991e4944465398db0a1f31c4439f47b18e22365a090d0a70d7a0f2c09087b116ce2ef45cb8ba3064a164487c8bb91b6229d44a28707176e43fe41b90fea1f70c5440950f9972e16441928bad16362b9c5a98aad0b5244545288a4f14b2356c4cc899f19b2329c50885d90bba229c4518559092a06cc21a890321f60844474879521f11ec635e83cb024243cc853911117362e7c5a68aa1161e2b6c5b08399222a08741928a51149e35646ad8ca706b2229c451840107fe10dc21a87010fde1c945ef87b118054446853911116de2d9454a8acf16062dac5b185910e02210c50b8a51149e26644cf8cd9194e0cac19685d90bba229c2ac81b3086a0f64481860b092223a2888d0a7064a4444380911317562a9456f8b13169e2e9c10e8399222a29445278d591ab6329c3928359114e228c3f787b10f66100488cc437086a2fca889c3250b2229045279113178e44545ad5113864a16445208a4f2226210c5ab5117905e0e32889c3250b22290452785a9043a445455a83250b22267c53988a7128e254c4a48a41130a28248898ef2a22b0e644235113a1f61772888c32516a22e845d885910732443e8598846a21b03ac4758928a21720e41d78f8910c13be641b8ef8a21320e474a5107820e0e32882c15b17ed440e1ca835aa18f0e5c08490c713bd3a562f78e94a203249c48350fb836643d401f843511461564484890f1252253c88086070da6055c87d5101864a18fc31d8e4907fe0d7c4ef80b1072e03aa87fc3af158943f60e78482a1f70f440eb839713bd43e605c860aa1ef00fc21a88a30ab231b663684d4a1eb029405086d6a1e720e41d78f4a82f7331c44b4121824210cc224817aa1e32eb4877cb970d1a2e8a876cb150036005c00c89eea1d30e6419285890c72211c5288a4f14b232d44cf8cd921cf28442ec90c993ca1b3a859d0db14a137463838bb69b8b12d400789bc93cb12542a585b50b66037c29290ec82f7429c0bd89e52192229c53a8a7314f2312466e8d4d1422371485990e921de16442ec85dd21ce2d2c6e88b8ca1cf266463086390b6a18142d986cf0da6060c05884910a3e029487350ef973637445a650e9977237445a950e7807e439c8298b47219b0c944cf50b3969e2e9c6e8d0b3108d37165a88bb1216641aa0bdd0a716ee2dc45c08a9915a62de45ae8b7516e618e4453817b0b1629d465a899919ba23d476986070c0a12bc07380df1b89279685389e517222e245c28b8316be229c2c88dd093cb429c4f28b97173e2d345c98b61172a229c10e858b219a29ca4f2c58913ca2eac5d18b631ba2229a86ec701128927962c489e5155a2b9c5d68b67177a18e419288a714ea29cc6248cdd128a26642d98ed30bb21254302851f01be43ba4f2c58913ca2dbc5a38b65152a2b3c58188a70c7229d45398a79189233744cc8a110b663b4c2ec85dd0c0a1b4c25884af030602c487349e5908243744538bb513ca2d6a86ec5891ba3437453941219ba221040908835118621a45c78b7f17522ecc5b68b9d16b22eec34689e4a16f25e461b8e1d0f390486853812116ee2dc45c08a9915a62c1c5bc8b5d16ea2dcc31c858b02f632d44cc85b31da6181c30284af01ce037c6e2894919b229e450488a711461b4c0d5855505f242dc0ae4dc58bb2177482981af133e057419388e9127d05ee5b88b7716ea162c31c8b0715a627a45058a730bb2177436786d3114e228c2a581a905f2246448489c5128205ec30389f518921f7c6e2417b835202e40bd815c9b8b2dc45ba858b16ee18e42d984af09a90486853812116de2d7c5a38b6516ce2a545678b0316c62d8431c858b1b8a32d44cc85b30c0e181425884af02b2055c0ad90e70bb2252453c88a7114610d41ec855517be267c38288e4a1cf3564829899f065623a486c89070f6629fa829c6ff0e0a43626e2cb5f16ca439c5b04121864a429c0908b8917062e3c5c2859121b62e142c88a9f161a414a090c325214e37145568b5315ce2c6c5d68bbd172e2e8c31c8591024232d44cc899f0b663b4c3038605091e039406f81590a3e43a42ec90ef8aa243b625a89b3137e238c875c70b09a943a64a48cd914f2282445390cb886a42fa854c43513c504862c8863916362b9c4b289e9141629cc2ee86d3114e041c0e781a9086a42fc1d78483072e04841c48311048609f26e2c325214e432c2c590a916a22bfc5488acb0c7243a465a899f0b661bfc3908b55216a20dc3bd8dc4a1d32d445a690e78c72) (ReplayFast.packedGroup 6 0x225c3d28eef1d5d46be64691af0f022aba8dbc47d05b646b28d9c995043a449434b8aa3162246ba6fcc86b0cde37e28d7c86b1bf62e5a8d6caa3180d44964ca886b064a228c53a8a731dde262464090bf235a01dc03e912513be0ff444c88970c6e1a1c3d291b31b7646ba8d9c725102e42d2892c437114601f403b8a75131242fc8c28325190229e45088a73130621ac10891b311320ff41ad83e101be069c369864b0b5a44928d9c21d064a228c53a8989190218dc3438dbb236321ac8d7cb97154637ea8d6c995114629d44c49185064a320443591b11e8e46b44ef835d07fa226444b8637236546b64518a751312320453c8a1114ee3dac435820f043a08448db90f5237222641fe835b235e46b406f864b0b5a2a04892ce49224a25128dcc637235d46de4358897112a10a46038035155e1e043a351b18bf626544518a7514e6260c4c49185064a32048db83fd13be0d6c1f0821101be057c49f8941085246c456091a911d146c610e8a75131246141928c8114ee3dac8dc8211043a083c53a8989230a0c94640803515022a2455788e911da1634325894523621bf43a251b990d646b46038894a36f26544518a75131246141928c8110d6226444b86370d0e46c48d9835ca36b17dc77c51b381ca1e9453c8a1114ea3bbc8d7872b096243d487086d2a36329d44c49185064a320410e91af94ee3dac8d68a811b762a8a8d6c7a510d637ec5738b1b235720344058315213d46a62c6870d128926564ca90dd8d2e2d324cac7d9064a228c5398983132a10dc86e83ff05460f7a8d3c5890bb926564518a73130629d44c48841064a17ec86e805b07fe46944ef835f01be039415183e302be24fc4ca83a0a34b2a4c580886b043e37ec5a950dd914629d462490dd0c9e039c8cb51a38b1225128cbced3169943765498b0110d643746fd9196a1bb437445151979d6e2d4a8c2c3250802039c1ad50dd94ee3dac53a832515962a4c5488b0115fe21ac6fd8b53042e4654724915721b92f2e09091851796465c5e451a18036005c0225197a32e467e34b8b9ca33b0d6c0be83e0a2ef148c38691768a471e7429187a2a32f2f148898b58a317131c2e74bcb90d62f2c55f8b2d16b62e445e38669073222641fe919b1bf62ef25e5cbcb231546563dd8579101546260eb86d4979721ac2ce86691eb646545e58399164a3f7c6fd868b1fc346245dc4bcba32a21ac3348899112a0b842ce8f5b0796465c6d8868b1fc2385c3158067011a2f2c7d785cea337087466689dea3330874395519790d619a444c83fd0b3a3d6c53a89892326277c5928dfb043a2ee28cac86b0cd2226444a859d1eb60f2c58091819fbe10ac6638c290a8218cc8c085cea32735344235185824246148798b8ea32301844ff865ca30b0f2c8c28b2d23062e428c2d18523172d2c8c5918f8d2e2e0a6a2c2f31a8946361d7847c9fbf21ac44c88951fbe18ba8c5ca9f161a21ac8c48dfb1711462610e8eb6a30b0c941e591852305461e2b38faea30b21ac334889907fa2c4483d8e171e8e05546bc9175a2ea0f828c1c86b0cd2226444a82e10b3a3d6c7f0917f033e01d4614863323030314840517f8b3a19a48bec5eb0b9545ee3bb8dfca2f31a9c352914522ef1c3c472915d17bd45d64bb8a7aa2e7323445191718eea45be3ef8baea2db12ac2db516b843a42d28b4c70f11c5459e327864b180545961cc90bf864a42fa8b1c35d22c3205c2d78726a2bf123c25a515d886a456e3f888a49ce3084410c8e70a2b30e5c65cc0e5197238ca189c15b02b2125c539899914f6387438785070a121e3c47288e31c922f7c1ff821906260b328abc58d0b1e238a8aac0e5165d454e8a2899f22a31664474514f9ab60d7406a89990b96451c31b88170c0d453621b88a6a2972c7c5758bf2a293238c4d984b2a28f35646ad87271e160d728a2c70d2287165c4cf514183ae1b620fdcc1b064a1c1c4cf85990b2e44fc3a787ed120623a4153821103f544fe124824717c144f62b986cea257209c3a2511b83a643a648789b2a1cf3e7c42250cb841e1d1a864c7430e7e0b7c11c50bf87fe08641ac4f79937e26ca69dc03d064a3204123826911d2277c20089068243048488d8d3a9b77162453a8a791892337487389449a771c7485391331a762f1c5da8abd15ee2d6c5cf8b91175643a45b74d3ba266429c69d8b8317362d345878adb17262d845ca858b0c720e644238a51149e296465a8999194e28442da8607114e03940ac90ca9a7744cc8538d3b16be2d1c5b28b6b16c6162431c8db114ea29cc53c8cdd1a9a266450885dd108e181c369839d1b7534ee85391331a760c948648591217e2d445d8839918de41ac7bc8baea1930c945c28b4f174e16241cc8c6f108e2e947bcca4f0e22336465385d9114613343ea8f78a17f0c9438e8db10b2229d453c8c4919ba35344a28a110bb200fc85f884707322d2c54890c8a17f00fc5c68ab5219134ee89590bf1a763c145d850bf9e0a2e9a69dc3250e3a164469d8c6f217d34ee2c88a7514f2312466e8d4d128a28442ec85dd108600fc69d8b8d219318e486450bf864a229c21b84350eee16445df913d163e2bac421863914b241a450890bea27b2e145c5859118dd44ee2db835d0956083c6fe51398c7216d288dc121223644de3c0883918ed44d63c0883910b9))))) (q (q (q (ReplayFast.packedGroup 6 0x28448d5880d0c9e0c4487e86d2a1b72d9485ec69716c135965b290bd16da210c5278ca7114a1fc44218a4f194e229c34e8a51145635646b250bd96da10dc21a884314a2293c6ac8a2b194e3592854c90f17be459c85488fd18c542a607180d9095b392425688e49acb2c1454b886b1bf62d9c5818acf0bf626543d287010fb23934734879b1b6212bc2a9850d13622f7a5e5c7050e0623923a5cb05152e21ac6fd8b67236626520fac697234d063e09083cb031e2ed45d98aab16322d440fa8b870b3a19a48c18fdf17621a2c88941f596a221ac58c8aab064a37ec5d6821d132a1e943808725142a29042c48b94831f04845e5818f16b22f240fa874b168531b68b38e3311fb16342c788e48e970394192839711fa2f143a5835b130a329c6364c7581720442636cc8d0ef62e746968bc08e971d2c1cb80e5064a0d744c68d55130a329c4c58d0707fa31b46bc8b9c98db10cc1d7847d08fe0c440e782771fde04aa47ec0e5072e2ae45938af3064a17ec7178a511ab6461485f835d0422473213ac437215107d65ac81f507322f141ca8c7483eb17ec5ac81f5178a09d43a5c21d11f909d63a5827513bd1d2e4c28ca719b22c9c5798325173a1a5c2c48d790bb2228c5208437086a12542ac874b18d909d62fd8b5903ea2f141fe8ab9164e2bcc5ce86970b1209d44538a7322d623f68998bba84eb2e742c483c715722c9c579843308fa11fc1888d75191a04ec3c083891776090c8b5896504ed07d64238a511ab6047455c8b2715e642d44ef8ab9164e211c5288d5b217e2bcc08e90b505ee10d421b8a4f194e296450891851aca1a6c48788fd237a0eb42198a571a0e0c941fe8729133e11f40fa8311009209d285ac84714a2356c85f918514b228445278ca70422470c8df8437086a22846b247298b122e720c7cbcb02420c940c787289a0b17dc68247298e523aa62c48b9e901342f41ae472996b62cb455f886b1bf626545de87a5043a16be380835594823aa20c7c3550e5220245ab818f21ba0f6e6ee88a6831f10d421b8b01152621ac6fd8b5315962a4457f83250fb226543d288430e02294452b8a4f14b6267c6ac8a2b1ed6329c7268725187e202c45185ab0b5e0d448d283db0d9a063c84f48098e520d541cc88089e8f1fa45df4809864a475c6d88a73238a2e6c2c490da8e530d5419285fb216a473c394884714a2295c5278a591ab628ac6838ca7142232048c290bf13be0d7406f80e5101247248e582f7086e10d41e78d650d36228448791771c9135967a381d71ac90bde192884714a2356c1ae80e501be42fc8c28c8114b228445278ca714ae341c4c188a5114e1a7434d82f7121e2f7c4a58e4922ce075c2bc86d885ef0bb417982f704ea0f940af893f12020122404c3251ab6320413f91b9007200f413d427f813e028c13f4729a3a210cc21b8435239e1ca48eb88a30fde473c39491d7114647145918aef064a17ec48791d3131626144c68d071986355450888090b1242ea404c99716462bbc5ef8d4312062ad4192880900b60ffc85d858d0b1e057c47482a107c5202648788fd17be459c8ea86cf0092202413f51d78d2e2e6a8eac0e5120624bc5ef9167238245640ea858f022204aa8e9cb23164a2adc55a8325230a42fc4ef835d1c920ff4072851b16820eb423f847d03be2be416d8994a3a3473c3948d7917351ca68e28b2315de2c9455b8ab5064a29d45398eef131245ac394835ca39f17ec015821d042208648e2884714a2356c8c291c9239647368df91c3086e10d43f791bd908e294465a91bca39721ac5408ac11bf62b9a8e1c847149e329c453869b0d3a22945288d5b230a260c65a821100560c948e182190056459c6be51c990d62a2404e8dfb1635470e8db91c30b1a16cc8e3c48f133d470e47588e91282240c0af91c2a38b21ac55b8b251bf62ee285ac86b064a2bfc5808a9115262b2c5ab8dfb16a6211c5288d591ab647141ae90b50e53205c2d787290f4a26528e2cb0110d62a4c6fd8b5315962a4457f91a5042e1f648df51c385e60f928e0c90f17be39248b384b10b7546fe4238a511ab646145278ca7196a228c452869d0d3610d48dec90f12062f7c7249167095a46dc47451b99ab63564192821d22c642d28dbc58f01be318a256c58d095a16ca8d8c3fd11313d1e4a5894d121e459c6fbcd610d9d0d561aa8f46932b21ac6fb4355864a26543ec8354a35f36cc50a4355872e0e548d783550d161a5c58891b1043a46cc50a8ca7114a10cc55187011482161c7ef8893180e0b6c23e4355872e46bc3d2839510d6228c53a8a771dde262466e8f6b06aa22641fe91b706be03548dc80a701522bf40a48107234e2c428dcd1b31aea46b44358dfb0bee2cf28dbc2711019449603089bd09690d564518a7519ba31247778397235e18dc3438355236646c42c48d1b224946ce3d28eae86ab1a1c31b821d06aa3b4c8d851af90d6225c44a84290d0e301c8d6d18d151d3d1e3ec8f46a31b17dc6ba51258bb200fc6dd4f47932a44943458697236646e445284331e8e46bc19291ad0f4a46dc4c58985182a3c1c8c68ab323771dec646518da35a46347ef8587217546364498c0705b646328dbc86b13be0ff444c83af236d46b64358897112a10a48d651b990d629d44c489df07fa226434391b110d629d44c489df07fa) (ReplayFast.packedGroup 6 0xfc01d8039025e1b2c8fdc5e115b531d681f8f430ca2100c43e90370bf624c463a503f8052009c02b812c98eb47d44514931886a10dc192869b0d2e1b2c4848bdf126a25044988c03057e0f8c0af8c75207d26464c891f795ae4424563499194ce3d0c328840310fa40dc53a91f7114626448fa9109151926462fd8a9d13222e0a8fbc435086e1a6c34b8bdf154247da3c6ca671e861944201887d206e29d44cd8437064a32048f691e507c62b6c3c68e9c9fb73f6c5338a61194e35348fd5201898e1d1a8ffc4c70b9947ee42391d71b613f6e7a1863723f63f6c4c48d4d064a100c1ad80d515a2211c5c68bb923fb16748c551fb864a100c5918b0b2336167458d884714a2356c8fcc35b01aa462a7edc3251fb647e4014802700ae32044c68d55025947e67ed8a7513363d0c328840310fa40dc21b85fb064a47e401d803915de211c5288a591ab635548f2812f07c61b2c3c688a2a3f329d4201887d1e86194481b8435086e478c21a84370d362f7c8fbc7b7180547b653a8f430ca240dc21a8437217e300c5ef869b23c53f6e7ed91eca3d710d421b91ea9fb70c9434b8fdb23ee2ad46668c809fb700fc01d8fdb15dd47de53a8e9d23eb10d421b8904a3e7277c85f91f184222fda4c8c697133610d421b83251322254460190bf057e26141f18cd902be47be2ca80b90bb947b67a18651206e10d421b8b9b15422b6c8f5c84714a2356c85f8c0317be1a6c4a851e9898217228f3c24f04ed479619290bf06b623b4059894102bd478e48288a28b370024006859a92a329d4506894d12a22f7a8f0cccd22c9264653a8a0d128224ec484894b0d3625466b081d70dad07e62fd83250242100c4c88bb5157a2bdc5958b5b0c9a3d0c5338a6114d6312466e89971422476c1cb8b9f0b1223d47698eb7128a123c073895107c20f7c0fc88e9127e057c34c81a70da525464a881b723bf06ac36949519da6039c47a848f1d6e1624192895105e20f8c0af893f127624bc474894b021e1c140eb85df13ca1b624a8c43b135a254404391dd83ae3f428edc64d1e86299c6a6898918920c94201884713be2b445e3820f177a2e7c2c488f5237f251425591718dfa41ae3c0874293230c940908403132246fc8358b950b121aac8ed88a6a0d70c94201906b172a16243f891db114941ae835832508062e542c4917123b729d4539894519de260c43e879107bd45c65718aa9162e100c4528d47121e47647a1887d0caa195c72487c5175a45c464651d9864a299c5308945132e1e5c1ef51d581be0d7a8e7c3250806474c6a38a7514e626246778983230a42fc7a183e10caa473c49d8e48a3a70c942018909121e25048e98f4310fa195432b8e49191742fc15f8c8b1309474e1928a6714c226244cb91cf07c141ae5a8832508062ec41cc906b14a2293c6778983194e21f41ef878d114946fe3268f4314c2329c453869b0d3a22942018325132e0f7c17983e114ce262462485fb19fa3adc8df8aff159624245ef894102be039c1af85b503d623f28dfcc49114e1a6c34e88a505e635e44c48325237d4746073835ea37f3adc2fd8adb161e24245ef8941237d473e192918506b6037c0af51bf82be039c8cbc35f0b6a084447e4eb78b1e037c2da4991824210dc21a8eb713222d448cb8397237d473660d8942a37f2e542c48b3b162e2aa457183250806436c5d6821d1cc2299c4c48cdd128a0d7c382870301be23944968bdf021e1aa42ee5197864a100c8cb8b3b01ca0d6c4c2898d131e330c536887d0f4a2e542c48a410b6e1bf4255871f175a1e0439f519796a22c5c5548ae30806436c5d68ad1130a263c66c8ca714da3d0c43e86550cae1f14724890f172a1624694c6a91a5146062ac85d89a471aa46918da4932310d421b84030c9a3d0c5338a6114d631244c48ca7142246048df8acb15fe2104256890f13220e840729196a37f0c941ad80e5231a2cba8c0d181072e19347a18a6b142229846538a67131210d421b8325080612b48c68afb158e243c4a59133167a08741af80e703ae1b4c34b8b36a30319347a18a6b142229846538a6719ba26246248435086e0c942018c8113be461485f835b0422037c8c086970b12177487a803b0e95460656d8b0f0e953ade21a8437086621dc1e58eb716a22bfc5658b570c9a3d0c5338a6114d635346538a11108e38bc1ca90dd0a9d3ade75b8ae315522c5c5d8839920d60e64192840314a2293c6778d5b1e8621f48b289df230a0d6c297821101be43f62d6890711d21c345204eb7886a10dc2198877079619347a18a6114d6329c5088df7072a0e641cb8aef1646475c2a7c6d311461b3c0e7854f08fe120c48782d9129610c40bc81d69bef19347a18a6b142229846538a671a9a26246248435086e0c9420189df230a42fc640835b0422037c4238aef16461d2e0c784ad8d3637da0c7c90f095a2f7a090c3cb0242063c5b78a97160a2db43a58b5f1acb21ac3348895113216748c0474b96da2d945a38d6516d63adc87e8b67217a229c53a8a771dde3bec7b5874aa367427c36751a5906e1dca3a5cb05152e26543a587a50fb220341348d8123762da28bbc7df16d143f64358b05152e37ea86dc8391a093ade4358b03159e2c1454a8a9716ca2d1c2198437075e37ec4ca8b670f4a1f6486d88a31d6e29dc53c821b1ed6)) (q (ReplayFast.packedGroup 6 0x19347a18a61132e329c1ef88a5114e351c179869d23a5358e31e869113373d0c6e088a68e97266c3a58b850c7a1a447a18a6714c226246538ad111462e2464687750fbe2e2a3a5c325080619347a18a6714c226244bc8ca71902277c8c290bf06b608443a586910b16228c3cac6050f2a25123a5c0df0c9a3d0c5358a1114c2329c5338c49086a10dc56f8b130e95266e6fb8b85171a18f43c8ce411e8507e62aa849717c100160fc800516b62e443c8892587320e5c5e39109168902e60d780b902bd1e460fc8005172216745ad83250242100c0c58bc70f22299c4c4835b15a22ef406a8b910bd647fa3c8cb9116b616740c58bc708063d0c3c8898b182a2e442f586370b9212ac5e78ef9177a32245e147918c6e0c941ad80d522f9062e7208f430c6e33342018b9123362ef419291f8800f02cc05b83e30f22267a002c1f90bf60484002800716a1060619284031e8621f42978925191606040c583e106b626244cd4007970e001c1cc83971762442459d4007970e001c8798bb09917196447689fc800f39042018b1715520c947a1887d000e1e5e0c582bf999a0d6a003c52f0cb227fc3db8060800b07e40908005000e2d2c15f839521ba229c53a8d4d10862d5c41c8f4a859300644f942bf95222bfc19284030f2e43744538a7514e62624677898313be3d0c1ef82bb03d6194448389571cc2088a003c32508060b240038399072e24bc4538a7514e629e44c48cdd130628441f083df19de17ec19284031e8640dc43e8651057e322c8fb8d750bde31d487a8a8d205d322e2fd8ab515de2c8c48388ed124e25047ed8b9a92a3006451d492f8d2e358c8eb40078bf60c942018797000e2642490c69715422c3c34b879715b625423cbc32508063b8a003ca6714c224dc4c48997194e32041ad83e107be35e445288a701661a740af893f124e24bc07581110f2e251449080071916028404f812e9247211c57742c98bf60c942018a9d16162b5c1648923072e2e0c34b8d7914ea29cc4c48cdd19de260c7a1903710fa0f8432887c1205f39244768907127624a47edd1ef01d6057c1af81af042217842ee849311d13b8e81b8a6714c226244cb919c924720e456b8b0b153a17ec19289231a8a322c4538a7513122b441d78ee31711351681b8d93205d322e34d869d064a100c4a88a6714c226244cb8ca706b60f841ef88a501ae35124a8c69b0d3a0c942018f4310fa19444928c0317be1fc44528a7514e626244c18931a3ca0f82492c3251915248e5858a9d064a100c5c186971af229d4539898919ba33bc85f835b1e8640dc9038651220203aa164cb0b153a17ec5c68399108e0c942018a51149e33bc6ad8983194e3d0c81b83e1114e194434e91e4800b07e4090800516960b248798b56920b29ac50886d2859317ec498839b086a10dc7c590dd15962a4457f832508063d0c81b887d0ca224144518a7514f2262466e8a11169a25444928c030592248a4a8c92d129a2f7c0eb9204920b2b2c5488aff120902f6496895117be33742ac85e10bb202f4087493195962a4457f8435086e100c7ed884714a2293c52c8cef1306329c6aa8f43206e21f4328893123c53f6e5658a9115fe100c4238a51149e29646778d5b194e28447a1903710fa277c32882c9133900160fc81211fb643cc002492386be481c0754005800a0e5c1ca8b830d2e2c2c54e91f7086a10dc2198325080621dc1e591f514ce2984535898919ba329c50888a30a9e1944329899d04320d7c90380eb124624ac487810f0ab21782903c0b10b2a17724cecc03133a2f7a8fac69716162a748fb8435086e100c7a1903710fa19443e08c03125a25344a88bdf03ae33748fa8a791422481636b8fd10a96165408785e0a3eb2c2c54e91e29fb704841e581f9000a0e645c683971682475c5918aef072a10d421b8433064a100c43b8fdb131247d45308a6b194e28442a786370bda0e645c6859d240a08741af80d50b9547d61cc8fdb19ba26248eb8435086e0c942018f43206e21f431b8651240e282465391f51145481e1cb839916822e342f69206a41308641af520787320e5c5918aef156a2e6c902821d0f8a0d7c60188ed129a2f7c49481d701d616547e8520587322e342ce8bcf177147d65918aef156a47d27edd1d716462bbc55a8435086e299c53a91e2800b00147ed520395ce3fbe1d7898d90722b0a002c433000a028404f80a316160ebc41c8e9515f62c3c34b90f5141a24dc4b3812f1fde09f2002c433131a24dc4b380050fde00ec01c803d025e0ebc0e78483062209f23f7c403064a26241ad80d7205e277c10890bf190210d421b899114d229845358a2f194e284428288a3240639243f7890ea40710d421b86512365141621a84370d3622844818bdf11d2300c28287b50e1a1e6a4c8c4031b7d00164c48403064a0d6c2fd800514d628448fb89910ca6060c36986971706358e6ba8c758bde2cda4c8c00514d628445308ca7131242fc1928c81086a10dc4c8899d8d3612b46b0865121c21b5a4c8c989064a42fc640890917be253c60181d70ca2427c36c400588062624192835b217e320421a84371e8640dc43e865123ca392460188ed129a24a40eb80eb000a02dc48789450d361e441f1899d12ee284453d8d62931b17ec4cd8a6714ea3d0c3c68985131a33646aa899118ea) (q (ReplayFast.packedGroup 6 0x1a6c21a8f5d23ad3f6e3d591aa9ebb03941cb83251c5e24bc5288a59196a356c6aa8c8306ba0844854803b007204b202cc05921ba36c202cc0591b613d2e0eb894d0af2300a02cc697170601647a580a501422c8c6b5c6d91ad6445202cc0591dc602940508f5c9e971a5c2fd8b9b13372a8456d82f7873242d417b40599dc6266c02c4ee39a9a44548eb499b8d2e2e6c090c399108e30748c24059941a1a5c090805900be2e6c56d839923d524be1cc91e0824310d434b869b0d3a2a8456d8007921e001a05ed09f2281001e84f894b22810016002812116de001c05e90f316bd24963f390fa923f10dc21a8bde8a9f1f1453f40bd800a02f453a8d4d0a9d1fc61ce88468a9f210c5b540bd800a2dac0908b6f16062b3c54a8b65168e02f41ce884714a229646a68cef142242f44538fd9086e10d43ca86510a9e349c5b74795914e10d421b887f10f61b3c25684050a522fca2a7c54f17bd02f65b58f8b0179048e2f68bce817b2c0c5678a9516ca048c3288653217a229c4518437086a2d8405e854f98060e7e20281278f6e21f2091cb6b16062b3c54a8b6510fe21ec2028407217a229c21b84351e2a1e52003cb650a9e2dac0038a7319de3b8a003c54f16d62d1c003839f16ca048c5338a6914d628447ed864d095a31241ca8b03159e2a542198437086a2f7c85e892522661b4c2028b67039e049c10d87c5090616d418888fd0542247a091cb650a9e2dac091892e873f153c0038b6516d619345818a950fe23f6c5398cef10fe21ec2028407073e1efc60189928fe3193443b83cb086610dc21a812314c229ac6538a110fe1153e003839516ca19345818a95168e0e742a7892f14ea29cc53c8c4919ba33bc508887f10f610142038b610d2e16244cd492f9fb62d922a7c64d16062b3c43b83cb086610dc21a892f14c229ac6538a110a9d24be21a84370c9a2c0c5678a9510fe21ec20284071bb6283453a8794800f2d940038b6b125e3d2c5308ca71fb735e45b04f4b96ca001c5b58ee38c9a44cc5784ccd960a005c00d80191425266e47a85dd0da614b4476894f0352075a497c64d16062b3c5a38877079610cc21b8435075e048c5338a6914c229ac4b38ca714221fc4256890312be42f436988a3039e11fc24183fd06222494497913316cd24be10d87c5123e0a843ef91e6924b193436981d50d9e2b3c5818a95213d1fc61d78b03159e153e5b086970a9d048e1d78435086e10cc3268b03159e2a5443f887b07fa1014203847f039e1efc6018bdf0d361b4c5048ca71a4d001e5b2864d16062b3c54a884714a2293c52c8cef194e284443f887b095a10142038123114a229c34e87f1000d1e56256890f133a252c294914082472c0c5678a95086e10d4003cbdf0f6a300a002c121000a001c091474b823e1b4a091cb5b02462e444928b5b212a3d0c5338d4d13122b445de884722662f1a091d0951e8629ac5088a6112f2299c5d58af7157a2ed419291db0b160e5c4a290a70c0a181c0ab815b02b2125c36981d722d2252a003c0050796048443b80070e962d4457f8acb169e18f43488d631e8610cc21b843514ce29845358c4919ba329c5088795169624bc5ab9109165e1b4c5a68123215924be5a88b4f0d222b2c57f83950736153a3cac691072a162c719854e8e97001c002812107320e5c3a5892f17422ec459d9109214e2e1c45386430f2924be6b18ba7125e429c0fc899a8f2b37047a1474b800e0e5c1cc8005064a048421b84350e962b8c5548b1717422ec459d9109214e2e1c321858b1e86299c530894512f2329c3028607114615540ad8bdf179645cc5d6474b800e0e5c1ca800502421d2c8798794925f442459c4795800e0e541cc8397024200143a5892f086a10dc1928ba7214a2ad45778b231e86299c5308cdd12f2329c4518b9b0b22251430286070aaa125c0ad8bdf120609d44728c6b21d6178a3a5c435086e10cc1e5887703f23d0c5338a6114d625e46538a110e961a44451879516162b5c2a747958d220c942c587948e972b7c58990a70a9d07e63269024800f001419281210806001c5a88aff15222b2c5a7863d0d22358c7a18437086a299c5308a6b131233746a68979194e28444ef835b1146211c5ab81f91696442459786d3169a047c85641f98b16037c4a2860503de07e2003c00502421d2c5d0800710720ebc6668f4b170d333619284030c863d0c533898906b62b440728bad21b62cea003cbb1199a2ec472080069bef131c6fe400788060c941ad8bb117422c5c5548ae307962a0c7a1852f0c923324003878da28a47ca003c983000d1d2e00281210e96358c4c88a61194e35e45c9474b8e9637dc420878d131e29b47a1863d22151e363a58df7086a10dc19284031902277c85f835b04221e3431e86911e86299c5308a6b19ba25e46538a111dc6351406b869121ea1b4c7ed811f007e47ea771cf4314d628445308ca70b5247dc87a84ad0da61fbe487818321851e3656f8b130f1a44243f78b389bef10d421b8433064a100c43b83cb1bee18f47a18a6714c229ac4c48d4d12f2329c5088c8113be42fc1ad8211108e2bbc5918ee31a8a035c7edc691095a1b3c5ef8c0311ca14742cb86049dc72c8c577869116820eb42a74df7974e39045898adf154a33348c991ec8e970c94201874b1ac62a9456f8b13170a) (ReplayFast.packedGroup 6 0xcf4419405980b21a5c83e8b9a80b3001c02c907d178a2e9c1228bbf064a31bc2c88b9a848b09145ab8b9b12622e9a850c63f22d13f863808bb8926329cc1928591133e1d245a08b23164a2adc55a8a7519ba17742ec8107092a24c41ca90c3214217b47f050a194f2284453989990c6e45a485050c3907e20c42d0859f22820e3a850c6371faa0adc7a54fe1979e3f82498ca7519ba16442ec85dd14f228444c490bf12623d2c31d8c03010725344e084d514f2284453a8cdd010647727a5c6d30d9e06a47a54245974e2d5c53a8989064a0e5c72790bf048a2efc3ef8b2315de2ad453b8f6b14ea33745398b9b0b2217744cf810902161c2c38490a111c60c547248579102509165ab8ba70e9229d44c48397217e393c5778ab519ba259c5398325173616442ee899f0bb2042408584952142021418a90d70422091413b50a1872e04745918aef156a29e45088a751312428484f863b0dae392408f90c311c53f4608f8fd121ad41f66ee800680b3001c53a8d4d00b22d64644d115178901660038ddd16ae01645a086690b3a29d4777907d177e17b42e48bcf095632245dc507d907e16743348f5b10d617b483e85cb0b92442c31580ef09721c640498faea0fb20fc7ad85ed0b96442c077907c984714bc8c8493194f2284453a8989064a100413a8c2306b501660038ddd0b5217ec5ab839714ea262485f8e4f023a29e4508917d0bf62d5c53a8989217e2c8c5778ab50cd221ac53c8a1114ee3dac02c87d9126145f608e8b23156a02040e990a122e71b5c2bc9190926329d44c490bf14ee3dac5398983064a46ac3d287ab11360ff4498405996462bbc55a85a9086e10d485091910a5e1f648d5400780b2001c5d98b511b6245cc8be90a6a3131c344cf517d96760f2c34580db176545ce34590a7023a2ec42ce886b0cd218bc08885cf095638bc5288d5922da131c5d6516d8732466c8cc83fd1ce545a60ab8606a2b3181c290860aa283098451d510b9066172419e833b097228ea87dc7e9178143ae0e38632800f001c6d850dba13e462285ac21d0dfe451a816c1d71212253a812cfaf0c653d7613187729257356c1ae821104e604b408488e50b26267c24a85d88cbb09741c541118326031407f40db8bda35aa003d1d70d2e2e7434b8b4d000e01647b9892f0736211c5288d5b1c9e320c52b8f6b0d2e1a6c34e86910b52228406d811115be247c7ed8c0282230e6c7278c831eb9036e1cd884714b235540508055013e036c098812f0cba035c4fc892b02213d76334859d1eb621ac45086970d362b6c588891f1806146c2bc8cc71ce6202a6b5c59d10d619a42e485cb1c2e18ac6abc193018a05cc501c49b0a66355a003c059000e1a5c86e8b0f1405355e04b851694071a5c56d8399222a29446ad82751906295c7b5892f0d921a6c8124275864a355a003d0a70d2e2e742ce80db0d1619a44358e170c56055400340db814a02846b58afe800f1a5c5a6869715b60e6488a8a511ab6320c52c8a111456260c497869b0d3a0c9406d88a507c20f9420082f3000d036e34d869d086a228448f8909129e14047ad8325017a10044ef835b0422035406d85cf11ca14cc7d7870d011a1e6c6638e7280b301645d98bb11b622d441cc8b87064a001413a80e5024224bc88a8a5114ae32d46ad8f6b06b60d741fe820f043a2eb45018f5d104e21ac4438ba10e8a162c8b64f5d8c6e2c5c5548ae311361e943ec88a51016153417b4a03a22a294465a899b9da62e5213ad0a716a22e1c090892f222a09d452b8f6b1ee62c5c5548ae3031e0bde48f8f5d0a4e300a13acb5107322e1c1928121125e44548db8a51149e33647b985fb162e2aa4571807f031f1aa45ca407f886a10dc65a8275031e240c484800d18d6280c35685890bbe43ac4cf405980b236c4348869d0d362a9456f8b13169e2e145d3807f125e445409082f714b210d448f8a111212459c4a780bc80b301644cd8db09aaf1004816499b8d2e2d34364869b13360e5c6ab8a9d16162b5c5c6892f222a294452b8d5b1ed6393c812cf731ebb228448f880b0a5e300a6abc3970d9603947ae809f164604c46ab91149ebb1a5c2fd807f1735266e34b8b830d2e2e6c58786970d3617ec1cc892f222a29446ad8c8322ce266c56d891e80ff1a6c34e8f5d086a01fa17bc399222a29446ad8c8305ed01662fd832500b240944538437086a42d457f8a9115962d5c5a5839b1c5e03945288a591ab628448c2835b0d9e0ffc84f50b5914e10d421b8397216a2a745858ad7171a38bc4978a5114b2356c5088e4f236542d61cb88a7086a10dc451832501ca40bc85a8ab515de1f9448f8d4321b60ffc10c90bf22b226142c788fd132e0a841f1805b02bd436e5778ab5072e0394817811d21422834624898918da430e108835ca16b0e5c072902f1c5e3d7452c8a1109594096192902515fe2a445658b5716960e6c71780e514a2295c65a8d5b1ed616ec8c2835b07fe3dcc34d869d086a228448f890f213e300c4bd852d06322042812c397204a2e34717892f14a2295c6ad8f6b1c9e3dcc56b8b0b0d361a7421a88a1121e42d2727c3250802393a85acad716162a747ed8e48a04b0e5c072902f204a3dca03fc0e5072e1a6c34e83251c5e3d74528807f1ab6470c1ae502f814a028404f86d9026224dc50650258d3a)))) (q (q (ReplayFast.packedGroup 6 0x251486e8f711759478621b8435121e274432a865722321f0418b91d98af620428cfc403162e2aa4571919ea3ab100c58b8aa915c60c94150898f14da467e7a1887d0caa195c3e0818f2231437610e91d517953dc62fb8d3c9e17001400380bd11b20ebc41c8bb308062d44192898b18ea43747a18a671dde26247b88b3b0bde2b0c5d6821d0f724664785835ea31f1efc40550dd98ea228420183250c6e3dc459d85ef0b9603543d4887d1fee299c4c4835b04e20d7a7b8c839072e2ba45618bac9317001c00280bd11b247745d945058b123dc2189d19f1ee50bce18c8814817b02f418990dd23b902f61898505017a358c20191e10d3a1a6c34b918f0c9a3d0c5308ca7114a2b6c587832514c2265c1ef82f307c2299c4c4898b12122f7c4a091d90b1e23f40af821123a1463e8c791e18806229c8cbca731c4733bc6df4d458f021d026a1cd931e850a861cb8e22817b477434b8d45205e2e0c5878adb0d220c942018f4314ce26244c58a61132e312434d8435086e247c4818d43232e037c073815f07c602f415088fd11d2251424785b2817b0c947a18403086e039c34d84351212253c5338989131629ac50880bca32f262c8cb502f8c9a2e0a6a2c403064a0e5c8178d4515ae19340728f432217364c1ad502f96161934072902e9a8b0c941cb8d450806442c7a18a6714d22624517898b18aa0d6c85f91e6a2170c941cb8d4511421a6c328864d0d922a748f54f85989226d447e894522be16e263ac59d214d24862c985d88a0b001c18991e1214e16742828921075e31d47c28f4298eb1a5c63a8adb161e1a6c34e8403064a18dc32886530d92172c06a910b114a29d453b89891ed60d6c1af91c384e2204a885c403064a1f9c3ef8bdf1072218c8e1887d14ce29845358989194e28444c5910b1339470e3e087b92386300a490c69718ea16741d78adb12423d0c5338eef0f521a5c63a8839216a34f45cc8f07172d475e18b87c11019262e014802b06bd24d641c886292431a5c55086c90ca6194458788a10d36247c88c898b23ad141634883970a0a3e144904505872e2ba41928d45080624d47a18a6714d226245178c8106b6315485f80d70422480c34b8b0f0a0924d64508325072e351434b869b0806194436586c9126a2c3c56d91eb923e44648ce898b862e1f044c58f6b1021479e06b82110a09478e7a18f1d0d9d478618991dda33e36c28edc0a5213d475e31b86510b962a8406a910b1805470e55687751561467e539907d99de26427c9c7df176d0c4e0038005062623645ac4313800e001418988d9171e3e4c8cf8a7320fa2d0c1e383250bee45f45e088391a7a2eec37f8729133d45f61e38ee390723b8a8b8c107234d436e2c485d8a0fb29e45088a751312312455c8b2715e60c941cb80e51c9e0d74107821d12622eec25590c322e225127c9d19f1b613b8e2fb8f9286273b8c53a8007062641f45d490db16860f1c1928ba910722b145618b9d178245f45dd4ee3800e0c4c83e8ba921b62d0c1e386911dc6228a8b5c9791411436e7b08a7514e60c942f583af10722b1456190db17822eec2c3916aa33b0e5c72790bf180545f62c8916b8dfe25128a0c99f0b0e451a875c4ff0e7e13ec29e8f978abe1612189c007062641f47b98a7514e629dc7778efb1ed645045a183c71f2d42d641b8ac49f2f0c9441c919f216a1f648758ab915e616a45628ac317822eec37f8f97232a36044cf8727091209b412384b3102626cc2bb89bf11c6165426950b58bde20e42ce8325216945062ce832510720ebc2f590db872e42d65628ac3178242d45dd507d800e23640024313800e001421b8435062629d453b8a791dde26247b58a1120fa0e5446c88391dc6467c8758397168617bc1ca859d064a436c200835f01aa17342558ac515862f0464b8bbaa1d70e548be50db872a45041cb8b430bde2ae45938af321d6436a8a0c317101a1ef48b550db872e2ae45938af3072a436c4a68c03232a45aa875c59d0bf616a431b90eb0b960354885c32507fe482283ec005000e0c4c53c8a1114ee3dac53a898911b20ebc8cf8839164e2bcc21a84370bf616a483e8ee32216450420089df22fb08748b5cac31775450685f83251902436c8d5894d0f56300a885d0bf064a320413a90eb984646aa83ecb2715e642fc1928c81086a10dc2d48e4f213e3b8c8d58c230d9d3b8e41c87df158a2f0224ac5eb179d0c4e6d8869711b22e72041d0eb0c55001e002800710ee237a02cc64d0f21001e0038a751a9a01645a891151761016600380591bba2d5c771839723ae2e348858b8d16462bbc55a8b5714e626641928083174e162c31c899f21420c4a041c7490bf62e6c5c68a751892020c05cc64f01ce3b4a041cb8d16462bbc55a8b5714f22844539898314ea33744c48325173616242ec91a7133e12540418d43017241f41ff821907c60d7c1508c0ca0fb459c7a543138c0a0c4c3034ee3800e01646ee8b5714ea3b8c5c6907d22172efc5cd90d7864a162463750c39ce216ac2bc86cea0fb2d5c5c68a7513124614192907d171a2d5c3a48a751312461485f8b2315de2ad45398325173616248b58a7519ba29cc2c485d91b76267c8b38495010541f65918aef156a29d44c48c4901ca0d74107821d17721c4449884ab0eee1d0a498c5bb0b6e192c73842458b4a) (ReplayFast.packedGroup 6 0x299c62a820f1d52312419291bf0b65062e201832506b6035462a820f16b604940c58bc686af24147a1418b8bd61e042638ded0e8504961cc8791176a0e6402c8b91212a16740c540db800e00145e488d901b503ae480890681b7001c5ad8b2b15ee2af45da8bc70732036c5c8911514a203ac8dc8bbc81d7001c5e480db024a2ed45ad8bc7222a29645088a4f14a228ac6ad8cb517220c9400280eb0c6e22343cc41218af214b440540eb97922d6c090892f07322cac57b8abd064a03ac2d680df06ae1e667548a410b661bf438384ab1dda2f0a2d6c35b06ba0ff41078931113612ac89540eb96b62cac57b8abd064a1e9407580e501be0d5c7548a410e1e1c3447288e9129a241c2bc86d9035a075a1abc5ad06ae1c3c52040eb8e3a2cac57b8abd06ba083c49884ab01d616d440b8e710a3e45ec84240eb8c9616ac0754125800e04921abc64b21f9063e38688e8824b2ed45ad8bc7172244545278a51196a356c52c8a11024a1c7466c8121125e2cac57b8abd173e469c7a5864b120e26dc2c4832514821c3438788e901be12d42db41258e3a0484497839916562bdc55e832501ca0d7449890c320d2192c075c907136e457c52040db800e2f245ad8bc701b631d40758bbd06ae19a485340eb800e2f1c5ad8125168a063c85340db800e2f1c5ad8399108a29446ad8d59149e2f242d48af7157a0c9406d8b450f322ef410e919b06ba100406a80eb1756223c1ab86370bda3c2c8a3815b0e061c14886488f99b216a457b8abd0b0e29045cf87030e0a481c8864799800e2d6c5a2818f07322114527800717562e7c66c83250b2244a4520418f873221145288d5b165a2afc192818f0cd216741fe8cc706b613243c6c0d50b9d063e334886b165a2afc44d87c70f9201d407c85ed1315036e0038b5b178e0e644228a511ab629645088d59149e2f2457b8abd176a0c9406d8bbd043a0d7406a80eb1756063c5cf4357873221145288d5b064a08741ae80d51ab2173c2558e4c831f035c66c83250b22176452085dd0e061c1437f8fd081d716740c740db800e2f1c5ad8399108a29446ad8bc9064a001426380db07fa2244447835906b6083c06a8745105a173a06dc007176a2d6c5e38399108a295c5288d5b1c9e036c8b28a5914223dac19280eb06ae05640e981b902162e7a1abca511ab6393c55e8b2b14ae131c5278cd91ed629444cc8d5b15ee0c948a28b9f0b2217641ab8a410bba083c38790c7223e3f6a1abca4f0b22290437e91270e8503ae5da8b5b178e131c08e8bc90b520e645958abd1756167443586690b9e226c06a81110f4a1f1c1ae8e170c66083c2b385170e261d0c07581d322e61b4a075cb5b16562bdc55e8bb523561f5c89140db800e2f1c0758bc9079604948538b450d16036a092cc75000e2f1c5ad8399108a29446ad8d59064a04945de821d06ba03540c790a684fb1bfc5e1418f90d619a473a916c824b04748538c750d1621ac334862f0222462a075c00716b60e644228a591422295c6838a511ab62f2457b8abd176a0c94002818f23360d641ad8bbd041e035407584c7024a2d142f685d10b9a22344168744824b45941cc8e4f0da61b3c0e9812523b60bd4175827c81d7001c5ad8399108a29446ad8325031e466c5de835b22ca293c66c8a571ed626644c185a916562af45da827506ae1e3431d8907124e03ac2cc80b314820f8c3cc860a8f1b16a45e48b2d16562af455f8c232322146c2938cc71256202a1abcd5b16b60e6413a832506b603545958af7157a2ed406b83570c761e321abc63723fa2eaa0c7c00716b60e644228a5113322f2419283d1031e2d141ab85ed1e162ef44868bab0c0e16445cf4f0b9332356c10e835d01aa262c5d586070b0e453a4c5c59d0cd2172a486c59d0cd22f3a1abc007031e2d6c1cc884514a2356c8b28a571a0e3dac52785a916562bdc55e8bb51e160f3c1e8840114560c9485d863b1316451448385ff1202257c520870f0e0e1e3c47491ab010206cc127890d00920d5c13d50bb98464644290879e9e17001c0c7840107fa2d6c1cc884514a2356c8b28a4f19b2295c7b58d590b522cac55e8bb5064a24ac5de821d06ba3c2c31d8907124e03ac2cc90ba9e17308c8c8852b233124ae17c8b2b15ee2af45da87db125618ec6018bdf036642b45cf492b8c6e2d142198bc90b522cb45958abd157e2eac611919110d6146c293889b102a1f24188807503be0eb423d418f88022d6c1cc884514a2356c8b28a591422295c60d8d071ed62cac57b8abd176a063c36986cf03a6476c17c82f505d646ac13b87a5041e08745de84c70e8a1bf4388874f1785063e5da83cf07a210045ad8399108a29446ad9165149e295c7b58b2b157a0c940c7863b233a2cac55e863b120e31ac66c8af7228a24ac4c585ff14821c3c3c788e92356035c0d9890c931728ac4cc860b102e1e8a495cb2b15ee0be43eb87db17be06cc26a85e1173d063e31b8401073221145288d5b22ca29645088d55149e336452b8f6b1ab22f242d48b2b15ee2af41928bab184646442ce886b0a56149c8b686d7101620545de81d305f2131c2e787db01aa2e7c4958bde800f02f4002800711b22ecc1898005000e02f446c8bb316a20ebc7858b871316475459d919f14ce063c4c48b9515c62aa458b8b87123e20e420183250b12)) (q (ReplayFast.packedGroup 6 0x2b2c5498a9116022bfc5ac832507961aac35486a1169e32246b28b53169616244218a51149e32d46ad899f194e45745ef89c91796037c75b85b709621c84863865a954f24c45538b4c97fb46bc7264aa795fe0c941e58aa7169616245fe8b531b6231bc53a8b55189233746a687770e22469c2ec88471c5e041c2668395165e3af40f185f32192053425580d50b6d2ff64218a51149e267c66c8ca70dfe1c0c2ec88a7086e43da553c8db15262c042f286731aca2d3c2c88db118de29d45aa89450e023db45a94a7b982a250a503cf6b1015202601c803d15ce087413d42f7814a028c40942cd8f8e340a127c27f043a2c6a0fdc1a903b101fe55380a9015a0d9c37d4049940e0c9449883cb049e01245e28b9b164a2adc34586a1174e198c6b291c5171a08742c481fb0be601fa0fdc21d0dea078c03fcb41072e0394404404992620e644248a5114ae293c66c8ca703f60e644248a511ab645941928c8114ae341c6ac893100fe0b348c282f7172e087485e827f06ba300c072916111fe267c02487030e0a09ec01e8bfc85ef0e644248a511ab624c4166918522ca0c946408a4f194e295c7b58a7b0b160bda58ac58b064a037c0ad891485ef267c3528999161e2b6c3ec9179114a056c17b91190a0e1822553c0a9015a1be253dcaa3162232245c942cd873221245288d59059a27f610e8c5c859b2e5c3458b830bca19cc2638e070b922a8c58882cc80ff0e64192884914a2356c6408a4f19b2295c6838d590d161b1c3508a7b0b12267c03f821d217a1c0c382827f17fa26e601f803b0bbd01fe1cc884914a20c942c4899f1ab646143508cb5137227f403f91cb15bd01fe1cc884914a2356c8b283251902293c6538cd914ae3dac03f8f7293fb472458949b98b12039471a85b7091e14ac25a865b137227f253dc399109229446ad8325079629ec5538b851712198c43591b123352a9e2f286731ad61bc45d18aa7162a160c10e8cc71e160d7253dca7b161a2a7c5c28c8990d637ea53dc5e50ce635ac7038bcf154e2c54166c82914c9093e503824f1e023222127cf1d222636c45398b9b1262444c1e583251fa22e342c48b410be62c8c5778ab50d8e35646ad8999133e36c453a8a7714f6259c66e8f6b049e1c748e28ba70fb246a4637870f059a1ec43c785070a12203440583150af6430c4e980e70c8a3e124aec57b00c227523d8c60b0c0a056c0ab864117ed0b361ff8219062e0a8c3d682cc849f2d040f18b2315de2c9455b8ab5064a1b1c5dc821d0e061bfc38290bd17fa0e5486390dd1806392447f895d13a6238c02480df1c2a0d7c18883fd04f211fc1278433010a15ec3d850dd856e0c5c3de8fd3102a15cc37d50c7864a10048e850c3980639244e08bdf11c6135408685e297fb0c9485f918506ba2ff472450bd89621eec8cc4fd19fa2444278ec9311e3a0e5c19283cb0fb2228c53a8a731892262466e90bf1c9e2e6c5918aef156a0e5c7e88b8d01ca38d42c491a706ba16dc4cf81090422123c2958bf69fa32c9455b85e50ce635945d38591133e31bc3808bbf17723db60928bcf0f8e20a466388989e3b0e5c7924f0b81aa226441485ca940f24c45038f1c9ad717946b54a0791b62f146448a5114ae293c66c8ca703f73dcc7b581fb173a2d0c1d685f303c622842198d5b22ca0e6455c8b2715e61a2c36386a1175201fc5c7865f1fb61bcc5dd85732336204c1fe831108f501fe35086a91ab632d4192918505ee3adc03f41fb886a10dc6ad91651ed632d46ac839916522ae45938af3064a1b1c08e8e4f009e3f445e08f6d123e0bdc48c9119140e3c2c5dd90bd03f61ab285ec6a1175238d45c790bb8bca3f6a7e8c3991c9e22848b28ab9164e2bcc1928f6d123e0bdc88c8f0b17761ddc5ce86a117523f442f28e35171d3f467e8880b0a5a23d45c78fdb8cbe16745e74fd18ae6149427f84c711ea2e3a7b6c6a917393c766d88a751a9a236c6444f0b843a1eec1ae872501ae2f2a746c74d102e1762498c0db16de2d9485e89308f631f9c18a87b09ceb0e7c7388e490ca21efc43d4e718ca638de203887e8cbb0cec32e4931800a036c0c58b6f16ca24c45a34c23936e241a498c931114e29d43ec8a79142229dc7b58a7319de3bec6248eef10720ebc6118b691b922d9c5618f7116be2cc432686d316c237b666e8c491c6e469a6e4cd810f723a346274c238ef642d45af864d10f62bc43d287110e7e2d8425588f492632c0c5678a95086e10d441c83af0fb2228c5398a7714f233bc7b58a1123ae24c4329864d23562d7c3dc8ac316cd24c643f8407236524be451892b94ea29e4493cc4919ba2844769874b234d224678e887a911f101443e400581b600145b688d903151ec67b688a48f331c2c123874e8f230c5c3d6880c8b5b26d4601821b1fd5062e06d8b6f16d62d946ee8ea116c104963bb87b081b70c940038abd15ee2cac5ad80db080604945e3818b072a0e5c41c85ad177a08743dc887d14ce29a4777896713123dac78391990e4a0d7c5e186fd0e061c145628b910962437407380df11fe23a43bd8049120e475c18b87d51b9209e22d6cb5b024a2f1c0c58839072e2d141ca8f7083172d6c0c58ae91779062e5ad8125178e2ed40c5898f14da3d0c31b90950c9a2e442ce849483172d6c0928bc7176a062c5c8864d1e86) (q (ReplayFast.packedGroup 6 0x27a48d3810709f213dc42d8388a467485c0088013002a48bc52383e7039a48cc22c809aa46720c4034806d0d7241aa1f3c3e7106201a4036923520d73eec34043e79056209446588c3105e01ac01a806d00660f9c44b906b0f9d0fbe41588251062005400980110d161a5c3468abf13de232c68988c3061a48d422b83ef2466026a91acd131056209446588c3061a20c4545806b00d201b422d809b179a48ce2b48634a463025c3ff522fa42e20c4034806d10ee1a247ddc5eb1f75488622188d31185485e5558aa3106220bc01a8015002600440198f5b153e485c523922120d62aba910c013002200541988a1306722a6c201864d0b1248bc1919220a45f0ebc19c8a9b0026004400a833114262094017803310be234c55f8313144246cc559522d9d6e087c10b80e7245712c42578bf6a4531c045575227905e00d4019906aa44b1e943dc92238e8a2aba910c015002600443c0877b155e27ec37f887f243f290453052178026004400a833114260ce454d9217157e23646468787000d48762b38632a43700c401781db022e052290bc82b104a232c6f983af089232346ba88c10ade485c90c81170276026c1808482a43300c4017838902920c2c0ed809aa42f0ebc03580690022405c849838909061e1c1858320a42b10b444c889d10560b7c1b7506d904a207c1b8836f112e226407b82df20d9484e10f8eaea42303ec1b8520f8bbe3e8c3a8520d8946157c26f520b899e13445f05209885a10bc03a4c51912e2254216842f18a1372e44b88950e82068c6e55205a30619a444c8895083e10842a08074a407162c31c8e32a3fb25148fdca6710f947e61fa82d307f547de4058c9b108947d617781f1055147b676f83f9060a40ea8f5c2350e81479e6ac8a3494f71c0453d89fc8b5b15ec2d689d2a3cb3bbc4c4872510320d628f0c87123bb114c1f951d58a3e12ca8e9ca7b0e45474658c8019002e29128e5c705064e25125fac21717e93e1e6c088a504863e1a7d6c4090f8a21f26e4c705064e267a510c7b90dfe1f7c6e488a314421d344b18fad14463bec016852b1ab233bc51b8c4f10fa0bdc405818d058e01846b086c913aa15ea510c7df1b922294510843311461bfc3dc803f0aae472c51b8a351dde3bec6a68cef189e1c8c6cc8d8110f621f424482430a56063416391c923a6270426985d323a1474e295824303d2353421989b511ca12cc2c791d190862514591832306962c0c41c91cf87520e2a8e4c03f2391472e3ef8dc91146155c01f88a5144206dc37f87b905ee202c487891913a227148e58723182a29a443d85270d9215ea8e5c5570912149426986970af537263ef86ff0f7229d45398a771dde3bec6778f6b189e1c8c6cc8d811b9221ec43e82f7101a0b1c29582e9031a30028e4cc03237d28863ef87b905ea0bac6c08a21101932de201864306b632dc2da51c58772361a8e1c7f7119146fe2ab91b9836e2f7a8d9c25b07660a628cfc0d706520d6a686c5cb0b9a068c6864c4ba132312a8cec70717fd464639c873b0a8945e600c801b008545d60f18152a2e70e648cd516d806200d42e851618bce35d28afc4ab0b91453e35288a2a28f078c1d68152a253446448f852b11fa16da893c58b0c0d448e8ac9118a1ef078c1c68fdb818603fa681cba90d422e722dcc1e308fd0c4e4988d03218e16e41894fd181ca38bc60ecc1d06b516e662e8b5723ba16e487b85e51fb62d2a2dcc8a10d162b2c5488aff080616e41cd8b2f169a1aa43508b4f22462d2c7c58fd0a247078c32f86f30ae61ea47fa50fd940e29a22dcc5b91fb739045658a9115fe3f443548b4c8b7339045a58acb15222bfc20186c71e8621f41cf87bf0f7216e45a986491fb62d3a87bc39b0be62cba86ece9f108d431e4988c5d030130366018d6113a615ea5f5c7a91fed16e664586a5223109d616c83208303340c49890fd223e09d42dc90f7030116e688f91288303447c8638b2315de2ad40c08a610b7230320c0d11f218e2c8c5778ab50d8e3d0c0c086570caa16e44c28beb0d562e6a863c403064a431c53389890bca2e3415090dca18f2c8c5778ab5181a448c7e84c0d8bca2e3213ac27506252fae2018325239e47948ba915c8b73100c1928997194e0f848ae8d470362474a13ad11f04ea2644533898917361a8488f8397168226445308a691ed6299c0f188a116462bbc55a868b064a2e9c5cd86a9228e449c2c48a410b72202c3df87c12232470c86345b98b122bbc591891f18922ad419286c717d614942dc91a90e1e30325f5c435086e2faa893cb8d0cbe449a8a3cb2315de2ad4363863723c2449e3798573224e2ee4895c7b91015449e7ed8b8c84eb100c13a898f14da36fa13ad11f08063154108827514c2449c894c6a11735449e192835b01aa2c8c5778ab5174e381c5c680df17361aa42c4891f14821c344724275a17e2c8c5778ab508063d0c43e82750f7e4464891c6a91735447e201839922272124886ce2314a143f68ee8d02a1ef0e5c86ec5f31681430e31b8f429fa33d0c1cf86570caa44627c2c6470c9244627b6ca6112f2181278ec97714d93c2e66189469c2b078c37a4e078b3a197c2e54d379a6e1ab263dc83718f535ae33c88989a070124640c93118bb2374553c5f11ae927261ff835a809301245ac893111b62d5c3638aa7169a) (ReplayFast.packedGroup 6 0xe6c7e8437f818220ac36d922f112a1e9405e8a4f19b2295c7b59261153e00c401783ad03c62a8c0a4810706fe469c241868b15b11b6e917925f151e00c401786db020e0eb40f18148a45f236c06046db817a497c5478a4f19b2004400a80130182198c4f79261153e20ac4128031005e0eb40f18aa30292054c8d3837f0db61a84917525fa4c22a7c00a801300220f9c51d8331142603041cd80e51096373492f5261818220c401a80310ce6173a92fc0150026004431b866313de162c2da525d802a004c00887790fae27ea92dc8cd1edd4966292852711e948ee0c681891da500265448a8117be243c004832315122a04012923b17961ef43dd8a411c9223f4073821706b9493e2c59068a48b1f9434d88a2a47700241918a81004a2f2c5208725042e23f291cc7a7155d48ce46788968183004400a8013148e030491c41fb825a07ec098522584b244a618e830e95b31bdc1888573102927262f986f487031ac446140c181820e045338d4d24890e06912923310f903069128395017a2944677887d07fa100c56c40bd8026005400883e7108628ea004c015002600441f38a3b06620ce45098a9b01820e04555884b14a233bc0048a47249e3d0a004c015002600441f38a3b0182212c5278cd91056209400488cf1be6112434588c1154615bc2ca85dd020e042454783ad24310026008801500260f9c51d8381155603044258a4f194e29446ad8cb50662284c19c8a9b00120c8c5448a81004a2afc05e925913f632b43ef88a30d3648ec54f80df1d6e46144e49128a4b30eac017803304b61dfc14c5257a1aa27ea928c7f901350e060608015002600441f38a3b1992494454f80150022004c1c08a050662284c06b80c106722a6c4158323196a356c75b835b0c6e0ff42018a4724a7236c44c5251802a004400980c107ce28ec1988a1306722a6c41880350062173c3398a47244a2c562018a628703030400a801300220f9c51d833114260ce454d882b10622a2c0358069006200bc03683ad03c6486c0a98149179a2a8c2f481070b2a212454f8a51149e296406f8b15196a336476989ef24a21772060c011002a004c0608a8b00d201ac0368339072a0f9c51d833114260e6c547921b179a2a6c4158831006200bc421838114a2293c52c8aab196a33640f185e91546052454f81071d6e2c5492991a69c97392c4f74381951601a4035806d002200540098339072a0f9c51d833114260e6c547921b179a0e64549882b104a20c4018802f0066210c5278cd924ae0524083838106fe2a8c14985950bba0c74345868d0d2e026c4f78abf0c6a15a4464525794a232d406083950026005400883e714760cc4509839b151e486c1cc8a930276495404d92570bda292292bca8b00d201ac0368011002a004c19c839507ce28ec1988a1307362a3c90d8bcd105620c475b86370c7227bc90e862ea4ab095c222838881832a2c034806b00da004400a801306720e541f38a3b0662284c1cd8a8f24362f3454d882b064620c401a8031005e17340a78a9f020e2a8c2c780df108629445278a59196a030466c8b151da647bc929c9ef24a318dc7254e3b9c76211a912c82f006a00cc9124ad995b22a5a919c4032465493e418924d802a004c00886370c9a3d6c524471f99de1c7c43d524b8b56267a924c7210b6d491e8cc821d0b6316c41ae471f996a267c38f85b2a48b0054009801107ce490e4238a3aa4830e6410e923f8e023b1291ec21d1d8b3b14422523b906200d40188015002600442e786690ce627bc3488aaaa46f469c551522791ba357a835c7030e0a238a1f3d22707ce2aba572c6f710aa1bca1f7cae506b50f9e1f783e7104a23742f8885c87df0044009801507de291c3dc8331142641ac19192370022005400983ef148e0cc4509840324730ce44f85237802a004c00887870ef627cc65889faa46b1dec559522f91862afa835c3e7104a41ac54b8d1791ba345a835c39507ce00c4017906b151e17d48ba5217944227ea835c3e7072e2a4c68ac8dd19731e1c64643ef87ce209446b83af1a290f9e4128015002600449178a471972330465c8aa307ce2afc0088013002a48bc52392170c6e01a403685eb0d020fbc55988251f771dec7d2c8d910bd0fbe55580150026004454f83ef0bee28147d28781155e1bfc91a4cb995460f9c55f8011002600549178a47242e20c47dd8cb910b2215c7e1c035005e01b47cbc4fb1f2e13fa65cca9f0b1201b40348681072a18dc191882f002a004c00883b5140a41ac42d8fc3155e0cc45098cb9076608744f952358b120c8c4a38cc31c6a48ce1988a969f4b20bc7e18aaf0dfe2aac2c4882b106201a401a802f00da00443ef8fa5099a13e42b985850aba1b3c04b8561141a18d462481731c6a0ccc54b506b95562a7c2c483ef105620944188069006a00bc00a801300da004442e8781155e1dec4fd87df0dfe3e9426684f70ae616142ae86cf012e15845078f6b0c6a202c0b983eb1e210f9e90b8011002600549178a4707ce232c4158825106201a40369233118215bc91a87f920d6026a91ac011002600549178a47242e0f9c418806900da48d4835c6bb20d548d655180150022004c4fd9217245e291c1f39089119620944159233118215bc55583ef064600d4017806d01361afc18586690b0a2a7c3838589133e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bf4413874f07e6400c51150198892004c05b8ab7204e1dd47f48839000a00d401990190e8a209c1d788d307162304932c30b04c945ee00280310066397a813c06b006a01b401992749fd320e41d988d31fd14066035806d0fa102de05b8ab3006600d48bd4d3b875a078c23d40c1907a112474b40b78fae409c22480150026004493289f301824aa4509884914b2355452b8c1b1ed629445158d5b254e001454492ad2032459419292af0dfa1d343a7899f0486124c1c58393075a041c50280b70f52291c80b8df2816f20343cd826f0a3a04b405b8d3aa55f406481380150026004493289f301824aa4509884914ae306c3cc84491ed629449538005006a00cc3a287a5101a0c5458a8a4710d24ac280cd027002a004c008926513e603049548a131092295c60d8799089229646aa8f6b14a228ac953800513e221c480c880d062e0c5495792b190661c1c2c3800515122a0401280110e9a1d3c4cf824306520e2c1c983ad1546046c0d2920aa55f1e640028a81002a004c01280110dfa1d343a7824304de1e743cd838b072647d424883ad020e25c44748a0501ae04b280cc871002a004c00887a50f52291c4679018a55b0054009801124ca27cc06092a91426212452b8c1b1ed629446ad8035006647dc40987a50f521d1452386fd104e233c3a7889704d24a8e1fe841713be2a6a813c0150026004493289f301824aa45098849149e329c52b8c1b1ed62a24540803500662afc3ef90c7195a228c0db9027254610e48fb89ad0f4a021c3a2855725571bf43a65027802a004c008926513e600d401982f5062a1d3c40686fd204d4a9e0098011002a4aa4509926513e6030401a8033104220f43a28abf0f4a1f7c4258a4f194e47dc86392a6a5530014018803307460dca060c005072a0e6406052a78fbe4a8c18a880d254b376c51b52a395122a044528d61114606dc4d552658756210c52b8f6b0f0a499257acaf510f54a860ee86f2a4cb0054008801324ca27ec01a802f00661d1c14e87a506224a7e3eb880ca53b1e143a3497592ea0932932c0350066499294dc41d06e94a66321887ea203440407452978b16190c2da529588aa0fca949c5570e9949463fb9250a3e308648f8529190da226a947c589133d4a363be8862a49b23948df4af5955600540098011249a2bd2945c7b911091a160348035006201b42e6916d0b3a1a12944c77b242d498e2fa92629f8717dc9318fc3246b288491a528791ba4a162f88866a5071f6461f52819ac215ea93fc7c3233249f6295887aa4f702cc0ae41278812049a179c52705e545d61e19174a4f3211c93bce9f0bbd49d63e88746a4e72a7c0088015002627bc2c5863720d149c601a803124df19a4936c59d0b9d49ae34888a70c0e10cc0aa83f4a4d3012c09849a381ca2a2401290690b6e0634295840f11da268a933c721133d49963bc8dfca4c70f1c8ba52618be645d292fc65510f545d6018802f22e9493600a801300221934926859d149149761b9845d06e915562aa92398916143291bced107e948c641a88c0a45f00c4017846108ba052265bc58b196d488e4118829117d486641a8cd2a3bf1a648ef51738c9a3e32206c8ed13461032818c64d1e3d3d6e2f6814a996f039465b4e4b812a48c263ccc1b18f133de3c08ab6979b0ff45314a8b8886105c1f943e7800a00c4019837f884e0dd2060d071152d02f63e88744809310441f940098f0a1d0a002c0090c6e0dfc55580bd14b2284400a801300220f9c51d833114260ce454d80c1105e01ac01a80330092233c6f9844920621a2c36981cf000a27cc36d848107fa224c8b992228db70c04190400586fe2aac05e8a591422002431b80c1009237cc34586d3039e1124467800514ae3dac417803500660eac23f848311260c443a29239101901260088015002600141bf8aab017a293c6538abf11461a5c01140058faa0dfc19883391536030443b882f20622afc54580048013004400a80130662284c1f38a3b105e00241cc8a930db640c455f804915171f7c559877f1af5012600486db20622afc05e8a4f194e33dc02446db8db62a3c004839500220054009921b0662284c1f38a3b07322a4c4188f5b153e02f45278cd90faa0124345856f1c96495404d4049951601a4035806d0022005400983390db62a3c1ca921b179a0dfc55583e7147603044188df319ca2afc50b89ee80131b6c54788311eb62a7c05e8a4f19b203040048abf0092392c81883ad1be611242b79218a06303044158825119e391a725c107246d01260048abf01821a2c6f940098db62a3c4188f5b153e0dfc55580bd149e329c00a801300220f9c51d833114260ce454d80c110ee20ac545806b00d201b444f80490762486c5e68009142e392c451400980220054009833915360dfc55580bd149e329c7e8915d07ce0cc4509889f018221dc0248a511ab6356441787d50fbe1f9455980091af6497455746db90623d6c54f837f155602f45278ca714a2356c00a801300220f9c51d833114260ce454d80c110560c8c1cd80e51c9e0d741ad83fd058e226c44c88cf157e1b6c7e8c43720611b6e008801500260ce454d837f155602f45278ca722ba1e941f38a3b150200948ed87d923ed0dfe00a801300220f9c51d833114260304415832324c22a7c36d922f11320ff41bf8a0515b3) (ReplayFast.packedGroup 6 0x3ce45318a5107fa06346ac8cef1ab60db45098fad24fe48f48cc806110321c0c4de9247096500d606d80150026004452383e71426466c55f80351f4a28ec4238a571836026c54d8edd030227ca76ec06d155e00bc00a8013002200cc14c825b04863b7204dc0150026004401a8fa5147601b455780db23362afc4238a4f194e336490d8a5718362944002806b087a347c526886d082e0fcc1c581c30606090c04d89eb08f60c8412d8edd9b0227ea01ad19b157e004c008801507ce284c01a8ab70f0e23644f988610bee431c95b89f1257e347a01ad19b157e004c008801507ce036c4258a51149e33bc6538cd924363b745558035258a10cc21e8a9b12621dfc65689fa806b466c55f8013002200541f38a13000a111c1c6810703862a8c01a81f5153d466e00284491be64af40e5838c9dbb236c06d884b149e329c66c921b14a201b45578013002200541f38a13000a026c22381dd071611fc24183fd082e0a2454d919b13e5026e00a8011002628146ad8cb500da2abc1f38a1301b6026c2f28a9f1546046c2c480e51a3e16dc54d832524ce0d7204dc0150022004c50280051dba4abc46d8013002200541f38a13088a026c2c086f10ce6198c9394edd8d163b74962c00500224abe08d838ca4c30bf4241521ba4364af493092aea57b00142248df3119e21a41c588c106164af2957caab0026004400a8005157e4abc1c68107154645d40fa89ef258749c452452c18c863d9291bc8df08fd00d60088013002a45d44f79271148e0014861803513e218dc21e8873246d430e00a8013002245d44f79271006a430c52351758b2245d201ac035006249b295fc06b0022046c1c18095037a0c8424152b7800a0044947c38b071e111c08d50038022219c24181bd2005498e266857309f146b63318894a2eb1a842ee516da02e230a7fcc77b09f1379e0838de69f0f1a8445346ef81b6212a342c5910d1a177206dc0150026004406d8a490d0a28ec1ca922f14260e6c54785ed00da2abc00a80130022036c5248685147645d44fd884314ae306c1ca922f14260e6454986ff005e00cc1cd8a8f1f0e46b414982430ea2133452c8a110dde2aac01a803102a645b40e786371ff21b628d6c031005e11e47a25175872a0054009801101b629243428a3b245e284c1cc8a9307362a3c37780051fce37749574f87802a004c00880db14921a1451d8395245e284c1cd8a8f1086296450885ed0022005400980db14921a1451d8395245e284c1cc8a9307362a3c3778aab006200bc0a9916d039e2a8c31b86d30d161a5c3468abf13de36e641e84491b711bbe2f491748d0b0e5400a8013002248bc50986ef140a0e5c54991b313f63e1c8b085eb0d093e1e0368aaf002a004c00888d911a6291c798ca21157d1a163428d748ddf00c401791090bde054c8b686ef0d0b236434240db81b6299c5308cdd1a9a329c4218ab71e623e1c93192ae9f0f4adc9478abf235a2a4a798c013002200541ca80db14ce35344218ab7245e284c41c8a61194e3bec0368aaf000a28141cb8a9323663cc44fd8abf0fbe3e1a957d2af15554ade1ca8839000a0e340838aa303ea498c55551ad8f0e4ada798c839072a0014224838b071a234c0098011002a48bc5098a05072e2a4c95b8289090606f408d40db8026004400a83951e622adc9178a131072001406d8abf0892234c1c691ad140a0e5c5498787209e4afc0e588c2a35b234c08e91aca4a3004c9289264a57f20e41ca800508920e2c4698787209e095c46188c1257b15bc04d4fc38c9a23d206dcfc30026004400a83951e622adc9178a1300da2abc21e8a9b01b6291c95dc4031cc1036e44f8013002200541ca922f142620e446c885f0f0e27cc1cb8a8f24c6036a7e1c013002200541ca8f31156e48bc50992bb13e60e5c5478fc3148e23648d64fc380da3f0c55752bb9e622adc41c8395000a01b45578015002600447f3878713f628847d28a46a57313342f884faa56f0e5495ac8392567234c42f528f872a001441c838d020e004c0088015245e284c1cb8a8f24c62aac55181f5157e234c8d3801500260044345868d118621bc4f7522f800a41c28d9c02f00661df48d94f31908629447988aab149e329c917928ea56301b4557800507120e34121883d1b022afa947c3950026004400a8033000a00c41b68a1307322a4c65a8d5900da2abc5448a81004a4abc7f3928f13f6206440d8329064e0d1c1a48c4f0e4e16d429784af0c9e23a43de8906a55f005400980110866112455f8d7900454ab62248fe6a45f4ab45478395002a004c00892af14260e6454992a7148e105c54d8325251e00bc019845f245e0e0c149528f80da2abc0028015002600447f389fb0dfe4a3c55152af87fa0054009801107ce49d452352ad872a0014018801500260044019839b152e0f9c1b68a47254f0ff493ac64d10fd45ee2c485de9e6301b45578395000a00c400a8013002200cc9308a0507362a5c1f3836d1e62291a0d5c1ab035a229a813c5690a2d40661c98cf7875a046a05bc095023501b605b8ab700da20e467b8fa5016e0ebc55b43098612099267bc0b719ed400e09d811a80db004c0088015016e2adc8bd8a1310720014035803500da00cc5239019157e409c3d487830eea27cc4fd87df218e27c41d7843d0716090c1328303017a)) (q (ReplayFast.packedGroup 6 0x140238091008227641b7837105ae06841908fd500ea0a3411a8dff156f14ec27c4a8f800a2aac2138091113a226490a882b10d20c841b78a31051a413c11a8a3b151e27da555c005084e01140218aab113220ac40f8c86955700145558427011e011402189d907461214198838f06e241b40f2867302012aae55584271d122ace2138465033a066444c8aaf90560dc2555c427074611f2551c6a11f3d2a7e0cc8480953706740f24a97832e05d2549c54d23712a3e3ec87a5006e275c4d787011bba36c445281b7151e21148fb8a5114ae35846ac8a2b1ed61c94391879b187e20340f5852509160bc448c808717be240c4e7897311ca1434623832d22a52a3e00287d9114a10cc022804315130e541c44a8186e20dd41df823a93471a5c36748f7896212bc5fa486585ea4932403c5df0aae1772377c10b0bba06b409545d58436084c5fb436d8b1216dc10e8069095e0d741b08819065248ec39288e90596241a06dc3ab087a4182036c005008a010c191832513e220f447b4069842e0c9c1ae4031889200be1d58388804b17c477c40159b9a16da009c8dd22c100466a18c54800b00bc00283ad151d001600292a9152d001600a801300220db452480250baa299c0368aaf043e00c4559883f005e036c00a801300220ebc1d58a3b13e6212c5288a571ab6341c8b289f1000a3eb45234005887a0014034801124e229340ba81c30726090c18b82768bab00bc06d8015002600446a683af24850f9e0e1811a81c30e4c0e1817480671a846d8402580220054009806d155e00bc06d83af075628ec4f9821d109629445278d59196a33bc6ad8999194e00941ac89df1032206c4f887250f4a398400980150022291c20b8032804b036c00a8013002200bc1d78a3b00da2abc1d589f3109629446ad8d59043a0db4544802507ce0d7407085d5102e1c94393852d2039175606d80150026004401783af1476212c528899f00da48a21f3c3fd01b600540098011005e0ebc51d806d155e0eac4f9884b149e329c52889991ab632d46ac821d1032206c192872513e21e943d78033802600540088005148e00cc436889713de226c46788db0c6e2afc9358aaa86db01b4557802f01b60054009801101ca0ebc1d58a3b13e608744258a511ab232d46ad835d06c2206440d83250e4a16d41658879134500d62c8868d0bb100c600a8013002200c40114033802a004c0088a4724e22a7c072835d06c2206c19289a2806301b455780150026004401783af14761bfc1d18a1301b60eac4f9923d043a210c5288a4f19b2295c60d8d07075a28140188abf006a00cc4f7403580da2abc00a8013002200d435d8df30f72291a01ac449107a0054009801113e601b455786ff000a046c1c982430e9e201c13b4033889220f40368aaf0dfe005400980110b2237244cf8329064a27c443880350bba042c0194035889220f4345868d1186235455540338e9200145448a81002600942ee85d9020e482c1c982e504c900c60368aaf002a004c008802f075e28ec4218a4f19b2329c52883a314260eb45028a891502009401a88a711460be401889ef0b2245d46e485d902160424905403180da2abc00a8013002200bc1d78a3b1086293c65383a314260eb450283ab13e6087437f80db247a294403580351ab2325c2968a591aaa336452b8c1b1ab633bc5448025006200cc08581ab0bc2469c09584cf030312cc0708c22806b00540098011005e0ebc51d8843149e329c52b8c1b07460eac35486ab006301b455780150026004437f89f315122a0401887e90e9e229412489aa806701b45578015002600441658fad06c2291c07292c28063227c00a801300220c4c509402f80da2abc002801500260044018883d107220fc8388abf154628ec4fd8a1310861bfc5288a4f19de329c66c802f086610f454d8325114e29042c485d521862922017c02f002a00440098031107e27ec0368aaf107228ec4218a4f19b2295c60d8aa3107a2afc51087df2562291c08388db006a429c7cf402f802a00440098031107e27ec0368aaf107228ec4218a4f19b2295c60d8f6b14a2356c6ac800520e2284c551883d157e207c06d802f00660604523836d152636043ef92b10486041c14991751f3e0c444f78697101a2aac3d291ac86db01b4557821d1e0e1e949518896830300540088013006220fc4fd806d155e20f4798406b8d52369201ad27111b62a7c0fa8aaa8063036c0368aaf000a00540098011006a00c455f8449071a0e2c03589f3030228ec3778a5119de356c1b683e710e241c454d8ad114250f9e46088c3039649421b6c06d155e23543dc8af483030054009801113e60014224838b00da2abc91788d314264acc3bd826515d20c2c48889f080d700140188abf08920e34008806b156e1e1c4698865209e45b2035c06d155e00540088013000a00c455f84491fce27ec37f838b04861bbc52b8c1b17fd00c60368aaf006a036c00a8013002200c40358a3b108e295c60d8edd0efe485a035c06d155e005400980112366485a018c03500da2abc06d800500d60054009801113e61ee45108ab300622adc9179235158a284c54f8ae913e210f468f838b020e098c190900311ba2aac326887b1546299c04dccdd03e900c600a8013002227cc0368aaf006a1ee406d8005151200c401280331096) (ReplayFast.packedGroup 6 0x2ac053808b011201940468e5b161a172c06a92b1163a217438c8c330ef62b1407a84fd072a333411f87651d6a0a5c58089fd043a366a42ecb2110ba4afc4698b2ca57f4ac458e885d1442236459452b1905a1a1c72d849516194aae46b88d1165228845964e5ba57e019c2d492b1258e2c7442e8687015a029c27f84f710ae1e1c3ac84cd16022c849618b2d119623445948b190c9a396c51187d72555396e41786fd1ab233bc3928f07110a083c72d52c3a5864b1460d8a771b614b1e24f84caa58b02b405384ff09ee1d642668d8f16414b0e9388b10a57f4ac43d38b1ca57b18ac87652b190ba4ac446e8b18a56f2c24959c1710c654ac69588b290f021c4459087d7015a029c3268f1f14ce13f477d84cd25554ac646c885c9cb7396c582485d904221743c08687104e019403392b11db62ca2958cf49165a2c745108ef9164138e605580a91c714aa66ac89e89d6b019438c871101160ac45ee882707fa019c9548eb516514aa6417882707fa100c58492a3887a0fca86fc59121be3e1a947c63718c523ae3bb8f68865f23ac197477190421dc293fc83f10653cae7958843149e329c5ee8db124e302b4054868b0d2e1bcc58c4f2ba4e22c8405680a9014e1ddc7b484fd09fe2c3426684ab0b1249fc4f48949196a29642db884701aa0e547658f2aa4ff16249388b21015a02a405385d90bbe1a2c34b810716321bcc31b85b3196a2944423839502a23b2c57e5271a4e23e72939ca4f194e34aa938c843149e314c653869716320224045808d0d4243b4054868b015a1bcc32f8b0d0b12198c59486370d521aac560809d150e210c7b28a51095632d46778ee10b6a21ec43f81890a5a0b2c6018bdf0fea1d4c17a88a4a4d703ec2e552678e4e20641ae525789563b824b0c08712c2093267cc43d074601bc928819303320fc423d82fb19f20dba928c3a306e1491e20e833307e5490e3d3879aa46b21fc5338c491a9a25142da8349108d0c261c78309071948be00f8100a4370dcc1b7819f243548b6199836f2453106420d8074a43b0cd438a837306de1d043a1819f0a82486e17080748ab31a5c45185d90ab213528adc2eb22b532ce3be8cb2a42f21ec43f87bf080e392290ac81f104a0fd41fd81a305a601d2746cc5319b23a32906c3bf0782013a904c04f09f148164a98a78a3731c543a251518a86068c03a45978b2e45428d9c333242146c60c88174a35b18ac3168873037606440b949a58806102421c89a51c91468646788690ff2466e22588c0a333234c6805179805a00ac3955161907e1dac8b08768a2db1364023516189b209840235153908a307c72650c38b3a487470b509f819a405a845cafd0032006c00b8a04a0e315e432589a2a0df20c4411928ea0db13fc90684faa09f067c07f501d86e603246a14987919a261a490c4891241400e0458089011a161c2ce85d90d1a43b2628ca511ab224f2002c00518a13f7e0029204989700146254fd5800a48227e9c00522f10b3600282cc9b9700146e54d0d800a34327e5c0051fbd265600289949f3f00148d04d65800a3592048c00501213d6e002906e811f00140474043800a010a049c005012501160028044808f00140234ad5800a2b52798c0051fa937ee0028fd2991300146444d43800a3f2a3e9c0050fa5331e0028dfa94cb00145324c31800a331a603c005180d2be60028c3080eb001403a4987815a02a44c3436780ce01940318af9011a022404590ed0b220d9c3458ee715fa43742ec85dd021203942c88ee710d221248348a510c82191465a8d5b0b6e12248d88ac1013a2a1c1ad8361064e23dc6e24c23936612d2555d0dd0bb127ce0d1819707ed1b869168ed286c733bc4cf887b206e1234328864d203505ee1b185eb1a8627cc0bd882b0dc22aaa503ca0714ad1b8600283631476350c4fb8c230dc2233c83743639a8627dc4f9817b105620c42e484ab06c6226446c8a3b1bd2393276eca571085350e4f988311a86125451d4d43800a024c0bd87c70a2e276416689f3105620c46a18edd098e17942e7908b032618ca76ec005012605ec3e3851713b20b344f9882b1062023c2e58193033e18cc44c908b119a1b126a1c00513e605ec3e380930a2e20ac418862b004627bc2c88005064620c4023804101262f3c26385e50b0a13e4421877724ae2942611c0051062008c4f9817b1056024c611859113de321c3154c978d42228a643c5370a2d308e1918bff8e024472570c5ed01fd2aae44c836385c220c43e78fe3098617242e785ed06c603fa4f9c00502f60c8c4ec8fd50cd21f244f789f70e02008c2c889f3223a28ea4f9c00502f622344ec8669104a27bc01185911faa1f244fb83230bd621743c389f314f62a3c509417b804600140bd8a3b15c219cc522884314b228445278cd9194e024c33d85850cd227bc4ec8fd5056e18dc0218047008200dc4eb89af0d1a422c34286d30d9e073c0d48aab1eb628140ea909f067237cc4f8915d146105ee57089d90cf6001441588d902f52b86415889b112a0014231846f15c12fd60ca817295eb1c1c4a24abf8faa1dca547c005008a010c54788d9119e236c51d8a31148a0e8c1c48433004637746bc4aab83421a042e385c509ed2a3e1d180051556109c04889d9151e2afc415889705b6150c19080750f9e068411a8376957f))) (q (q (ReplayFast.packedGroup 6 0x293c6538a571ed62b0404e8a8700c2300c4ea8bdf2502456c409527187563f9a8c0c55b230134a666c8ca71a513e062d2817110e618ba608c22f06e9270e7c089c31822210c59287810ef62c749558b2098232c442c480ad014e210c59286870be249c427f84fd0956133460849c39622162457e836716520a5c04e8a8714a2295c65a8cef183616d42d9887f10f6038c255852d05961e943dc8061163a26f439f88d5165a2c7425a8777091e12244e152d389561cfa968c7df11f6228a967ca7514e6312467785b3259b21ec6eac4ab1ba93ea614b862f10660ccc7d44bfb97f62942924c10106e93b6e2a6855b10150d9e46d83669cfb083c6274e2da4923bfa1b3c07f25962c9471692cb164a0d9c59680ad01523b6c37b868b1e490d9e76d8869113201fc2f28366930f1de45eb4367a5962c4476d8987015a02a437b807f0be62c341b38e7ca59717c403f52c3893a20ca76dc66302fd0a5e14b8edb16394b061b980c31a854af625284dea46b109c44d5101865a267a795c0ed02913aee466889885170e4c145838c8eb3210c60f87268e6719a40bf46e7815a029c26384f8852f019c04687130a2e1c443ac8b29105a209c05680a7011602248808a751e5618dc14b862b21da3aec58884df09f2131c3998b0d112a18e43738b18852f1a2c14b4ebb9e5618dc96042979e5618dc8808a750eb22ca441382970e5a22544679234852f3cac31b910114ea28dc14b8b250e222c8438a808b00ca0ac43ac8b29105e209c41086fd0156029c044808d1d761f5c6d88b2d1dee233c5458845112a2264460896b1612294452b87a50e6a0ff422e8ccd1ab6306c40689df053a1d3c1348b009e574b0c58846e7852e2c94033808d0e26145c3ac8b29105a209c0458089119a2cb46d88f2b0d161a8437392bca5871c44389808d09be4b0c14b8b25015a029c4218a51196a13e425584c711ea2c32961c297164a1c4459091011086295c60d8a51196a28dc38a871313b202bc38e875916521bf45608a870fae1d349608b1102fe198c267866916322c3447a8785024212d458089b30f32238a960c8270eb22ca4396889b112a1bf43888b21052e2c944218a5718361f5c3a78243105e20847e652359b622cb2880cd4d052e3c5e4218b248eb31d6414b88f316491d6614b8b251bd220b478b8759161a17248808b1d09561bf47a85101905a2f3a3acd10101aa1d6414b8b25105a209c0458089011a019c91a87130a2e18ac8768e29252d48d614b8b250eb202a40568f170de62c643268f8d163944063ac80a9015a3c5c3798b19052e2c94417882d0dfa172c586864d22022bf491a839507360e745828b0106e20dcc1fe820f046a2c7443f8a671dde495e3d78724a46b1d6405480ad1e2e1bcc58c882d0b962c3432692c0a2031d6405480ad1e2e1bcc58c882d0b962c3432680a702a6052c1ca810716220a5c592884714a232d42c4927924ae23d278bc759105a209c0458089011a019c78b87130e2a145c4ec862b21da2c449618afd22022c34077918aa2032bf42c887130e2a27640578297164a1c44590809d150e190c91a92cb108e318c5288cb519de435447a929910f614b491d834d0f6e4402965c0a9014e0e5408a8148a46b190c14b8b250dfa022c044808d01aa03b494b8c63199a276c91a834514814b0e78b8297164a02ac05392cb0112022c0468827105a1d640338f170e26145c31590ed1622164414b8b250e222c8438a89d900ca0ac441788472586294458690d5098e173c06280f5199a0c94584843d07f54b2e1ca839b073a2c1458092c9846a4b163c2829ca587190c960c2971c7e2c92958ce9d165940f66ad8cef081640f41b04f17963a0a5c59286fd25811d6614b8b250dfa1d649588f17163a4b0647392bf8f5e3b1a95bc82f10420eac1c64f17852e2c94596868b1f361c4478b52b1852e2c943ac8d9b965a21767958b108eb3366c05680a710ba13fc27b84a50eb2422283dc08b01120234326864316321ac4876485d852e2c940458089011a019c76d8b1d0e261c5428b89d910ba210c35885e514a243b45868cef20f3190c78f4edb852e3b265928c51108528663dc8a189b37366c58e8297164a12ac37e87b91bd21c8a72dc2090715366e14b8b251622127c255808b0112023438a8faf13b2217435890ed0b22131c9608b0c90bb02bc3888b2116221a2c41688270112023458c86bf256e0a5c59286fd1582027454387d70f52210c5288a4f19de28ac7468e750f3a133c15388e2852f20b405680a7011a1a1c14b885d163a1c4438984950be21e045868b1109be2c642c484f909561ccc6cd907b1cb62ca475ac64d1865396e4138e589b37217458e87110f0202b40538713011a0a5c26f84f90e6612ac5888687105a125458685890be22c640338517104e022c044862b21da18e46198b291977236444a4c338f5232ea5fdccef1437190c43d485d90ba2c8450d8b2914422b167a48b2c94371c74343882700ca019c76d8b1110ba2c8438e8297015a029c03388552556232c58c8b2d0d2e36c453a8efb1b1e13342f592c709f12176588885d160a1c7414b8687105e209c37e806500ce1c643e7907915020ff450d8ac5182a29a47308e5916512b164738ec890bb0a5c2f58b0d0bee2c4457e80e517f51d961fe8360852f1a1c4168821015a) (ReplayFast.packedGroup 6 0x24f459487b90e4612ac03f8b190116022404686370c9a194431e8b0d21da16742e78e65160a03d408e808902363652537ce5d14dd399603f8b19127a2ca42ac8b2110862944677839b206e3eb452b8c1b0dfe1ee4391809d150e01844de8e6521521d3424484b29ccb24f459487b90ab22c84783807f1632210c5288cef073640dc543809d1f5a01844de8e4912b634e410b8a5718361bfc39187e30fc240a42598489049a1d4272ec559164224f459487b901922cb40458089011a20d472e8ccd1e0e2c04669c3b319a539762ac8b210dfe24f459487b90e4634e41078e651602153c10983a901922cb441a811d00fe2c6443085eb16222c3473384b1095e19341fe8e5d1da636449454e6581922cb441a8bdd877e334a49ec0c9165a1c745ee8869127a2c9446588951cca1e942ac8b2101922cb40458089011a33347838b0107664862732c0c9165a21a446580c9165a20d42ac811d052e0cc41d48e651066217c7498c5b0f0e0c242f59003803a400a859c869119e25aa854c559164201fc58c884314ae306c9758f6b101620342bb82e920531564590807f1632210c5288d5b01ca01a452c8d55196a2b0404e8a871e0e313c10f8c6d215223fc0e99268a00707f46a14f17a05216ca718c3a91591314603f8b1920062c423f7c70503d21c922d3c4491c1515660c08b251c6206045928c51108906060648ac482ff267c4f440c98b4e29446ad808d011602240648ccd0fde2c9404e8a8702fe2bf41cd8f17160208742ac8817103648f43ac835906ba3bfc165852d091a060279bc9bd0965156679b87ef164a023404580890192333403f8b191e2e2c0410e817f15fa0e6c2d38a4f19b2329c5288d5b15822a1c859835d01ae1e9c91e8703179627042ac8b10a1671fbc592808d011602240648ccd1e2e2c040bf8afd073620643d3923c9ebf105c9484f378b4e29446ac808d011602240648ccd1e2e2c043d38f069e2f169c5278ca71e2e3a3e695807f1d1e2c6278bcb211cc702ac0538e129c871fd445282f525d5239e2bb87e523ed217605580a90756390a0bfc85d16222c342d38a4f19b2329c046808b01120324666807f16321a5c2c491a71af2228c69488e703660be4192817e91cf162485985a690bb17b442e40c98fde2c946f080c916521ebc3808e63161a0224045808d00fe2c6478b863d21da167431b8d590fde2c94763872311ce457a78bccef019238ac5944e6380fe03245948b190c9a3cdc2d3c7ef1e2d032605580a9084e3d7c97a87ef164a398c213871d17ba0a5c031833125f61e942d3896b08ce399c1b8820f02023b1c06486ff106620fc59052fba5ea1fbc5928e63084e1c745ee889d08ce399c97cc7010f4e4bde1078ec6a5eb109c05580a9077211ec219807f16321fbc5928843149e329c6bc8b10a5e70ee419892109cc7109c38e8bdd10ba4bd444d92f3105212ac73185cea5eb1c7403280670f9d26ee4dd897e90bb1fbc42e45a7910e169a979c71d17ba01fc58c808b0112023444d886b21da1a445fe4a85803e03fa3f7c7ef161a17ac5428b2114422ca4978c8d91ae94bbe77e88a8950b1fbc87f8b0c8fdf01fc58c8ac1013a2a1459487af0c9a21ec5338a6114d631246538a1116221a5c6bc8e9d1da61b4c25691df05f237b43f74a85950a2c84976c837075e3eea542c3af113e0234045808914422ca44708ccd11b202ac0548485082e2c24542878706253df634b85890c9a3df2975c6ff0e9d4ba62ce90eca5cf0cc48e752e58f5e1c04730872525c70ff4107836ea5c307f411d52df8f7a39227c8ca7519ba469a6cdc59d1619052e2d285a313b101fe03f8f9102962c342f292df1b3538c67188ecaa5bf235403f52cb82e2385a871c6490c8e300a0bfcac1013a26aa03fc14b161a179403f414b82fe17cc0a5507b914e06cc2ee414b82962cb403f88dd10bb21745924ee78cae21fa1b3c0a9014e018c0a981510186040a0a5c17f06ce2ca405680a9029618dc83d8ee18be61bca4e1c38d21c60e220a5c9c302fe2c442c488d1164a3b84255814b0be605fa770c9c311a22c946eac5891ec9052e4218a4f19b2294465a80a9014e3b8476985df01aa041c0a549c382fe17cc03f417f9baa2cb44e1817f25962c9477388469dd31dd442f417f938637545968ee90d1602b405486f71b7205fa38fc71f09694b7641e844911853ba65278cd914a232d46ea8b2d13862c442c48afd015a02a42ee810725ba1bdc31b8ee8a5bb32d46ea8b2d15fa2c441b38b2920f63ba26ead2dd1baa2c1296ecafd162216241b38b2925962c944218a4f19b24b646948ca714a233bc65a89c3158202b4054809d150e38d409386370cae195460186f717be1a2c955c7e71145375657e8b110b120d9c59492cb164a210c5278cd925b234a45288cef196a270c36380ad01524b7434586f70c6e375443d887f16421efc165923b0fbe4aaa96ecca7015602a445384330746120a6eac2970c6e2f7443d85b30eee3752965c9c325954b5e0838d0893873e444218a4f19b2329c52b8f6b14a233bc1b38b291386195432b8b110b122bf43638ac1013a2a1c46a8b2d1a524b5c3f392d917be243c60189d10f824a0443e92db8586205296cc10b0d56177296bca4f194e295c7b58a5119de0d9c59486c711461aac95592d58f8221f4161880ca557)) (q (ReplayFast.packedGroup 6 0x2cb43268107259e229c2198cde9e93032458e807f16320a5c7a48e9911c21e041dd8b0d16522c44962858913b6329c66c8f7f0bb24bfc26688370ed2217c3ea88d325614bfe0648b1d1e922c444708b290f024b144ed8cd91d322c347bf91a7020e0a5c00487a50e8208bc05e808b2393099462d4f7f81922c747a48781052e238459480090f4a1d041178b110d0e01fc58c814b8d2e3dfc0a54f499e922c944258a51149e329c7478cef23922c34953c07f163202ac05483a30892394423d92a7165147267a48b2501922c744258a4f194e3a3c3bb8b210f0a0a5c04584c725fe2ca400487a50e8a08bc132833123924c061d1844907154bfe39990b29d1f032458e877716423a3c5964f759eea2ca27a4cb251e922cb403f8b1925fb2c4434b8f249e932c940648b1d00fe0a5c05680ab0152029c03280671e9213fc39f87d12166109c39988cf0bf20ee42424f499622018c8598b2919964b12031c0c9163a131c255807f00c6019c7a48688a5f70ff406a8370a5a71c1c3a852c580121e940648b1d052e1cfc96284c716194b160648b1d00fe2c6414b80090c9a1e9496988f49f5300741178d42829701fc58c869702962cb27d0c33f10653dd63d480089e9318dc5888733108e2c345288f45996a23d20a5c07f1632022c044808d0d161a34876886f02963ea2748c83d0672114c1c54e7b8bc231c46bc4e53803a03fa722c8170b6932164348c849c73391471c8b2c9c8b29d403f8ea1163138e60048b29011a022c0448ccd14a232d447a8e3515fa16246ad80ab0152233c4428b09064a267c71c83fd075a121271cc3250956032458e829706b2083c3a187071ee9221646784171c7100260048b0d00fe2c6432688851c7a2c92708ca671e3d22165888009161a01fc58c85890c9a032458e8297110a20dc41a8b21165a1f7c3c092cf1d392216588888507760024586807f163219340648b1d1ee21e0457e885f11a62cb443d8697124f299c4938a6a958b300c54949dd87520dba442cac500122c3403f8b190c9a21ec4428009161a299c66e839500fe2c6441c8f49165a27744988b091622347c08381f493bb3d245968a61194e01fc58c8e1116421f7c7484885872a02340458089199a0024586807f1632193405680a9014e2c941cc839b16022bf4729888514ce312466e8b110b123b4c47a80d5095605244ee84f8910b01fc58c8009161a19347a1888516120ff47224e5381921e1458e4ac5958a31245338e52958b0024586807f163219345628fb49ca70024586807f1cf52b167298b25011a022c0448ccd00122c3403f8b190c9a33745888e351da62bf406a8ac49d9720e44194ac596222c3403f8b190152029c1da8149020e07d45624e5380122c3403f8b19127b193471d43ef88060fba475c3b51ee100260648b1d001224f205ec0c9163a1e0c05580a71ca5002603f8b1901160224031808d0012333405e8afd1c5e4bec5288a4f19de329c80390ed11d603fc08880c710fa4b2c1fe8b0910e63b2c1fa868b0866110c4538b2c91d70224045808d00fe2c6405e8afd001233347178a5119de401c876859d01922c7497d918a817b02f41d880c9163a23ac05e8fa1045227640778f449f4302f40648b1d0156029c1d892c49e8b02a40538f449eef03ec1de83728013032458e84c701922c7405e8235052e0022475c0c9163a130405e829711d608d400448eb81922c74260859f11d6173c2e4801f00c62b82475c0c9163a130447580bd052e1e143a18fa10bda2bf47bb92fba5d24bd65338d4d1c5d4ba631b887a9ca708d472952cb880621f2945c23524d30edc1b74ecb90e64b2a475c0bd01922c743bc807f16320a5c04e808b01122a1c0468e9911d6131c3738b250bda1d0c6f184cd09b22c4457e820f0452333476589d91c5e16845288a4f19de356c81e8ca719b23154584834124322cb434b887b1d3a35e453185e10ca20be40d989a4a43320ec43888329d9320ec419493d9d322c9205ecb011d922c9405e893d1641324616382c304ed24f68e4893d1921472603f8b19107a2c4459690a9908635f65278ca71a59324614b8c911066210c03f8b19013a022c0448a87011a294452b8a4f19de306c653887d10f61944329863d21da21bc4398b2d161235fc20287070fd209243a688a323922292648c08b0112023419c8331161233341cc8b14817b3b2459280c9163a21dc14b806500ce24f46be8c9106760cc42608239017924f649e88c69afb20fc03f8b19164a0a5c56080ab01520274543883324322c24854886f165a062c4218a51149e33bc653887d10f639c47e883fd080a194460183a308f610cc4528d471af942a603f8b190116022404690a8a43301fc58c808b0112023443990a9a1da18f446350298eee1daa764c0c91d322c720c0c83511a63a52064c0c9165a3b2446981809d630f246cf4367982a29a471541819d92060457e91091d923ac4814818115fa0f1c1b3502981922cb4764883503022bf46e3c5f71b8d3ac60c08eb09e2f041c3424e9383fe08ea733c41d113539962f685ca9cbb0ff4582cf8b10f929be65a8d591e2d1566129838a8303156460a8a5710860604592493d80fe2c640458089011a193431e92e916191566537893d1652032459688d3164a210c5288cef1c5629bc0648b2d11a62c942ac8b210dfe) (q (ReplayFast.packedGroup 6 0xe9c982531990d221ac5d552578e02495a98bc7190e2e28ea98ac7130e2a28ea989c0091faa225c988c2df06e92546004801b12a14c3e2b5856f1d813ede00486b90d763eda986c8c116420e4a985c0091e621f42984c009046a47ac3a1854124354c1e410882324f548a60049228a60b00246259210a6070b8416f83769c0b03dc1dc8e0485f3210c52c8a11149e329c5288cef0d2e16243268e9d206e1b4c83484ad114e06ac17c8afca5ff193471552fd80121dec27c84f50bee013a164c00900360b22594c009107e0e3c3b78b290ed54bbe0cb8f1aa59321c422a83f3060e2322821c1cd20854b1600486710cea01d2958d2ef1b014a9e3338632a51b002400c8017003627c293dc009098e2f3c39f87431a82150c16f8074a4ab20dc9464fb1906a3ec2923c01f0235490e3fc88c89e37070c78d50d9839a436291ec5771015484e15390d2a417078c37c51e1a3ea25b472446098c1218140d8927aa3ab11342258ccca39b095c70551c99bda1b4a8dfc2550531246e4cf8a73115503763268e2b14d228bc61f8c3b14c225e47b58a671dde29ac3d78701143239a4392880b101a12bc0f582bb0aee0b9c8ed8bdf12de26c447e88e5188e14340ad80dd2142101c366891aa2971f645b7512983fa44a4120513f85ba0fca890c2630ed543663578ccca18f0ebc1c5508d893237fa829c68d0d9d40b632687b91f3f16247bfd21f10f53dd65bc821d16913da631a862b032e05ca7a5c4a109bd3d2603786889e571ee45bc4f1b819605ca77bc009002e3f4a752c6ff0e453a663eb8b6883f307e45c3864317413a3e107824306220a5273fc5350a2d39ae15783f29cc7394431a862b032e14ec3444e518aba14c42c24e399c3618d431581970a7e1a226f7d1cd1e31366e12b838a9adb072c5904cb7861a1ffa628c0090032006c00b8a46965b13ec27e853909952ca60e48c34964b013414e4b218616022e004808a96330114021839293cb07e443d47fd902e27923fdc26716310c4e44f8312800f0d0c00347b38f66484a3b8c009032601d23b6c7710ed91a0e3fd80990ff919fe33f80710d0516b605285ac8f63162c3d84b1da1ea3d2a4d2c40b13492c6644f90c68bab00ac2ea48f7805623da588c03f24150c4e1a18312800f227c0034b0d807a44fa584c325196d2c061cc923c95fb02848164ac19562452a549c70124852a2e24890d8892f125c8294a878e0e3a924ecc871151523860528a92910b00fc8df485d8e3242323b2c86d248d1cce1d592548dcf122c8ea43e78672478214bc7132241062e27d855f09fd052e0048019002e006c4fd40c98ad61dec3b440ad9bde02a2055c0cb07cd02a600480170036006456a40a796ae096c5df408d801235b2045c0191f3d02265c78bc903ea2e7203fc2390e89019e41c88ea80cb17dc49a4063882e419a004c009164a032458e8781191a23647ba4009811a022c0448009199a032458e807f16320a5c032806700c62c043c280a7161a131c7b486e70bda02b43a184cd16222bf4107839b0fa2210c3998a51149e356c6538cd91d42314459685cf119e21a406a87651131029e0648b1d00c62c043c2807f163202ac05380a91652052c1ca8ef705362cb412d8b2110861f7c5278b11194e3a720a5c0631602032458e878501522ca405580a71cc60eac5908e510536212c5968243017b295c60d8d7e815301fc58c864d10862944677808d011602240048ccd1e862c24768885c80c702a40318b29017a294465a92c5162102f6046808b0112002488a8ccc815b032458e82971b2d018e054808d011602240048ccd0732099c0648b1d052e02b458480bd119e21a403184c70e661d0c44c809d841e212c1fe8a511ab6277a031c08d011602240048ccd0732099c05e80630f4a21a446780c9163a0a5c586884b14a2356c0a5889907fa277c107874309562c44046808b011200246668d5b064a0d6c06f9185196a01fc58c8ac1013a2a1c47a85890c96267c38691f28297353400486371c722c42031c0c9163a0a5c39f8063190902f6004884100fe062a056c885165a01fc58c808d011602240048ccd07324bf2054c08d011602240048ccd073221245278ca71d1e3dd441e844901922c743bb808b011a233c4348f1a801300245928f49017a2c041ce8afd072a032458e8b11015a02a41178e7f02962c346cd8589020e2fc42ee40a981523d2405e8331072a032458e808b13b212ec470877704ca39ac5968449107a0e2a735c009164a032458e877716422c440568f9c9b37032458e8777164200245928b11015a36547ce8b2c91c3032458e829711c21cfa054c009164a3d2405e8b01073a2bf41ca80a9014e045479548e180122c945888f4900fe2c6403280670fa23bdc4218b2d0d0f293c6538ea082973d24198839501922c7414b806500ce0dbc3a084270fa102f67a4839501922c7405580a7259102b60048b2500fe2c6414b808b0112023434b868d165a43b4437884314a233bc41e92a71b363882004c0c9163a01fc58c82970d0e1e0458888e11652002496287a513b61d0466c822f0296032458e8e99161a3d241ca8b110b1202f43c080ad014e022c7bf85d9234e133408384f909fa12ec2fb8e6b1f5247227bfc0c9163a3a645868f49072a2c442c4878100fe2c6414b883710be23844698b29234e) (ReplayFast.packedGroup 6 0x2514070c3d30f3902762d78b9f013a2e740708b730b3a2e4c5878adb15420f7c147884487bf29445278cef194e45741ef8a6d0fca453a536c437073e3e14487921687bf293c653915d14a233bc1cf88a71a8e1a9c4878bdf21c6485a147c5af173e02745ce859d172603845b985a10b3e008c5878adb154220c4411882d072a3a1c1c5906f0866111c22280190a8e2afc5b08403064a0c4c6b18b9503c617a453683df053e08341078229051e2e5c0a987b901aa21f46c9835e94db260c4bb8a7314da4574453839f10fe1a9c323864917e50a3e114828f172e2ca45108b98957f208c418838b0866168483785af173e02745ce859f004620b490880fb07fa0dcc1178b9714421ee45cc887d14c2329c26d8abf11493a1e1ca85af173e03845b985a10b3e008c41881fd04a62d34189839d1d0e2d822d7c5a10b3e008c41888230b5e299c6a68845072a11241c5838d04a62d341cc839d16c22cdc07d8e188b7f1e3c30245af889202745ce859d172603845b985a1106220a441187a9200e21f49658b9507fa2d8446a8d950746230c908901687a3013c27b409d8b3a2e4c4188829013a0f4421383750b82226485988db173e3d8c5ca43d1813a16fc5cb80e116e616842cf80231062208c2c3882d16c20c941e88399169a094c705820d08920a7c5cf87010fb241544a143d181c22dcc2df8b970b0e2d84192910e813b48fc0708b730b42167c0118829013a3cc4339842905be089444b88cf1261027691f8b61041e16745c980e116e62c3c56d8aa11052161c2d7809d113622643d288db119e2e548538b9f11ce21145288a4f1ab6266465389df214233841ff83d12245027604e8b608b5f03845b9923f16c20c942d0859f004607f410785bf172e16745c988311052208c2c3882d072a0e645a68e0b265a118c44a87a50b5d4cb62248b9f0866226c44c87a511b62e546708a751dde313c5cc877f165148fe10785a10b3e008c41888290456089c7988b4d084e226c91f8395073a484459b523f8f4a16fc91f8b969d0f0dcc07d8b368b7f03845b985a10b3e008c2df8829045a3cc41178b610452083c5a68399062621145cf8a511ab6277c1fe933298cf1c1c5ec45bf81c22dcc2c38c7516c20c942df8b990e0e44722dfcc670b7e1f2407085a10b3e008c4188823105a3a1c102932d056516fe414882d113616fc3a2532da11e40a2633c42b18cd42463fc88c098cf20b41668c6698eb31d4216842f212131d6418882906ea31d42e082cd1135470e1fc81c502e9425e227801898eb20c407e837481c3470c5cb932d14a233bc2d0859f004616744188829104620b463a9337173a03849a287a510fa0ff49a3874326961f440389349055e110c1fa8175212e025c9a6c8c90eee1ffa9a5c06f055a4d261f983f908ae05d29a3c5a10b3e008c41888290992110c1f982ad0fa14d164118829106216742d0859f0046470c5cb8c7501c220b46335343882a104c03a40e183fa07fc22183f307f61054070533798ea470c5cb8831266e27629a0c77701594cfe44d933d8842107c03a533b9132225421082cca66f16842cf8023105207fc1568f3121221084999c8cf113131d68e18b97265a293c6538a51145633bc2d0859f004616745c98b9f1b621f6463a88a526660a7c0ff82ad26724cdc5ce53399e3e1ea42fe879ea66f4b1441490910842494a99ac50717e542464168075059a4242999c4330b3a16842cf8023106220a4411882d07e60fec1fe819502ea070c6df8b9d059a4cac264874503fa0e4a8e1d32d149e329c52b8f6b14a228ac1e585a10b3e008c0f3859d17262c3c56d91c3173e1c043d38db10fb21e7435386a5101a0b9c5ef896f188d470e8e18831266627645ce5333a3864cb45288cef0f7221f41fe83e6a3874cb45288a2b19de16842cf80230b3a2e4c14f82af0e024ccc5cf9335173a39843d78e2b200e1e743d086490c8e2e5428487af0e0229445158d59161e2b6c550909d0fba1c941638e49121e069400c845323854cd614f932d14a228ac61f85a10b3e008c9969333173e08145288d59106220a441187d5266a2d342298e9111920e4c1d89016a66b16842cf8023040a0abc22987d51052208c41688c90fae27f45cc8b61266229540e380a8a6674cb45288a2b0fb23292996d32d108d4cc64148823105a1fdc464856b0ee5470e41488230d6a470a996c3950b42167c011883110464cb45b08399169a094c997532d872a16842cf80231062208c996932f887a0e2a996c39503fa361a995c17500ea071420f9329855a0fca8a8cbb10c722e9a004c00922a14836004920ca42b002490a521b8012486a916c009245948260049208a43b002490e4005801200127efc0091fbd312e0048c4a9fab00247ea4fd380123f4a166c0090599372e0048dca9a1b00246864fcb80123f2a8c1c0092305265600489949acb00246b240198012006200bc009002d006e004801a9e6300247984dfb801237ea644c00919111f4e00487d2998f00246634a6580122992701c0091c0530c60048c30980f00246034c418012310257cc00915f1013e004804e986b002461a4075801201d2993c2cb08192a5e1fc83f3038a2a5a992c58917b14c8e26d876ca6430024045801700360064023876ca63f0024335866700e94c76418859f0b420dcc1138042a637))))) (q (q (q (ReplayFast.packedGroup 6 0x119437d545d9ba2503c5109412a8b730145dd5459a0fe2f22a2bd1ad0de5510611582e2a47f48fca209451839a0714a28530f904e4c3aa2ac7a90f4e2eeaa29c87d16f2100c5b354519f5e18b2a27c2af0419513622a84570031512e45388a50fbe504aa24c7fb16d5510622280189b47368c5e353dd839a0714316c62d105218c2987c82b041948fe21e93dd288213b427784e3098e130c04b859d003a48fc86194450b9548fe2ce8099012e00742e59445261e16742e5944710d6207c413923f0f12004ca21d44326f324c45c08b7914422dea91fc33b003a094c1d5838f26f2089491f811aa88f0ceca1a80fd045601d2987c81f104e3afc98785690c5951160c98172a88724c45bf5379841a4de41495441a7ba167421e8097003a21bc8618173032650fe27685caa85339345dd4d3f864a34fa103c83b0ee6081c41953dd887a10cc25593dd0e2a1ceca1485110aba159c6a284ed0eee1e14224833b286a50dca1ed3ed280950ee46a86f0802b005442154398e0e2e2aa14d3dd0e761c546a2843d27ba11243bb833b0e7610cc25594290d5e1e142629435280a50de4358c3111355016a028931286150d6996943387460dbaa18cb730b122dc2a14c7770d06138c2758570a7bb10f404b8021003a10cc25584cb1c3601c42768173285650a43bd942f0c621a2c3578d751ba223649ee542fa85620a44358d750c5a374446e868b27bb503c3d493dd2806229c53a8a731dde33bc391887b27cf4f9c5c45429887a025c70d801d0042132c03881732856138c21984ab285218c431986af0ade20b42c388231d7e5014a16c89b08c62252a14d42b105250a4987862ca85721bc35c8630a85320a4435862d0d16508c1ed8da2a84f2ee483b8bc4a84b0ee49084da397722efc5e28c691b4641daa11cbc71792210c60f907ea8433e4c452541f978e2f245c893ff176950764218bbea8372f045758baf177e2e2c5b482f9173150661b78375074e0402536c3bf14d9505e1df836ea82b2f245ce869717654fa69f48b96a8272ebc34b8b98a8231c6461e540f97922e745dd8bb30f4e1c8ca06cda31d4137463808dd0a8172f2455f8bc0a81336c4a01d403173d5016a028bc9178a2e745d994078d0e210aa02d3d52802210c5288a4f196a329ca0188a51af230aaa01cbb51f862e42a00cb8d1d6a2ec29ffc64d1ec94ff63418570a7f72e6c34b8bb0a7f329445278d5927ef329c6d8907ea7eb29dc7b593f38fb220323afc719045620cc3af820ca7e3229c6d18722a7df105c44d53ed8de211ac37953eb9d9e2eea9f4c69717594f9e3268baca7cb0dbc1ba83bd02014f8e3808758a7c32f245fe8bbaa7bf2e245fe8b90a7bb276c4f08ca7182a229c83f53db975a454c5d853d993fa2d2a9ebce4d172d4f565ca8eb5170535c641d8d70a7a70e541c753d18586322a9e7c52719154f3651089f6a79707240e183faa7931e9c38091d2a78f2f043218ba498f331e49754c178b4a305a6b5c235076e0dda532c8db1ad629929e2c1d30da606d409747ed84921fb43a7537b80324dea9e1c5390a7e1bea6f7c7071bdd4f0618e844509054efe60384290cde198c526843d02de11f424083ad03c94a6e199929aa04b16748619024a77b173c06a82bea77723d42d9858b172514c625b84f90a6212a29dcc075265a4cda8dfc227237d4ede2f293a4a76b0cb452053b390660cd419b8046a76308c41bb443b836e3b6c04389ad08754ebe38887790ed544160ab9104a75b386c27c53ab8e224d029d4c7a7172d4e9e3d48b9ca74b1c443bb927aa747294452b8cef1ed640dc09391aaa087071c19c83fb20860b4c1584f1d808a0e4a1f0c40325963c741f053a18676023a9cfc93b02b94e76642939b913210ac1665399875a0e229cbc30307254e5625c85c8a727085c471539188b2116c00d4d418b9a350407f4cd58efe33529c7c3b12711496e35a925aa71b21a44194f858efe3e129c5c31d05254c8e3fb9322a713116c9c3c11707114e16590876e930f1c444c3538387564cca9c0c43d07e94dfe8498480a6fb2ca4938537b802e006c5185379863e0aca9bbc447011a0cc41d184451dee0e3a4abc957120d4dd619883a51fcd4dce00d80170032008a9b8c331074a4cca81cc26301161fdc81c536f859e0ac29b6c713261139ce31b8e72a6d70684080536986620e946cd536780ea13242e453658e321c5c02153639a860404037823aa6c333bc80340ad8ed6098c056535f85ae0c829aec22f06e54d6e131845907154d663fb87f91ded4d5e1b98371159246449965355846e486c3a2535397862d6c5b78de317794d46229887111914d3e5b88b8b01b62d2a9a5c337066a28c29a4c2fd06413cb62a1888911b23cb4240847d033a0f1c03a82d507ee0fcc4f581bb0682198c0ba4f2d8a86222416d8075032e27cc1fa82fb1e594d1e1d68d1ea68b162493bd27710854cde07b8370a667096c41f838ea65b10942118074a47f03e403a514f8b4616944fd4ebb8ce621a475d51238f0e17ac1d98862a1c741bc82ac25300893eee44b88950cf63f527cac86d10653e1612d883f089200c47058117105e2f9c6208d7a9d0f20ac1c54d63884e209440f836f112e25ac16f85430f9d351e41b8fba845308a43a14abf8fd23e546bf4a6d844e0dba2d7c22f0e890a3e53a8a731456) (ReplayFast.packedGroup 6 0xe9c1b74ccb999623d2905c8d5241552961d38dd8a94751eca4c8832a943518c31a549f947627dc7c68a46a8eb0cc4a3754218dfe28627bdd32d06e1368e9968376980b11241f48c050cd2171c32f853f0c6e10cc2558da30f0e1deca1083bb265a3deaa10c93116f22dfc3d794209b470fa429f8c05089219a42e3865f086612aca118da328ee1dfc498932d28ea3deaa4ecc511f6e526e00d8019002e27dc6f4c7af1bd241d2a4cc33b067a024aa4bd2ff1bc2522ea2a948aa8f74e447d7801728f618d29c8c097038a3ebc31a52ff97724b1e50c8bc4980b0fa429f84ab1c3637fc963801f0b4613b4277947b25fe21ac31a92f127221a2c337866310d6168c00f8c31180a225c19883a306e211ac4198101070a0542a4acb891baa2ee2a48ca1d182a330c52b8843171a523647a8b9aa5ff0fa46ff8e1b0c6e10cc255948d29220734222801b25fe1abc3bd947128aa5082a48c4ab07d2386c27184eb1bfe13b4a468637088a52543bd8dd10d0652442b8940f003606fc46e86f8a92b523431b948f0866515443d8a6714c23bbc6539459114a1f542b884470035524e6ee88a4a923515421994219ba25082a47cb8f173a37545e2542190f6299c5308eef194e51643919420a91b007ca3d85a310de18d49c8c6b92721522e6ac8cef10f6516aa3dc197038a05caa28d22906e9117600b895100362924358802308ba4742a1fc59d287e18ba60ecb8116de21141928c1ca87b2ee45e38bc514422efaa16cefd18d10fa621e83e8a7ff21cc60b94630c554ace43985a5256511762c493fe87d30fa4435942c87d30fa4263845ca80b2df45e2899116d548fe9968f0f866e3c3a625c3310746312c1b7510d94a2293c6778ca7114e43665c0947b17911176224945107d21cec255844508ba208c412881f107220fc8868785098a50d486c510da8a21cec3159483287911761f48781088a1124a2883e90e761cbc21984ab08ba443491f878521b310cca0286af21b24deca44c313251948fe3bc93ed28921abc4988843247e2dfaa24c80101514fb65be8bc728922d5a91fca51149e51fc65a8ca70faa522435780a8a21b0cc49bb83a306de1abc6ec83fd01aa50045028b8f173a162400a4a05a21a210a22ed45107d21cec91f845d1062168c2d2948313e228ec5248a47008a010c5098403064a0e3c56c83ad14091176224945107d21cec397923f08ba20aca4187770f0a10cc255940509da13ac9f6543d886612ac7d7855d09da1e14a1e5489a80624c49f88d7916ed521e5e48bc1178a2db45a1839b19590f865be8b6b064a1ea41f054858fbe2dea64fcc9f2339520ea1a83a30a663764a22862ca9032dfc5e48b590ff62db2a3fca51149e33bc65388a528fb2e04a3dc99116dd51e69968374a7e32dcc1898b60a07f40fc5464e1f948e292452293ff1475320e6418a9888bb20cc317862b019e518a1f4c45d0b3a387c439923f204a05c4a31862b07d2226ca28868b086612ac227845328f21abc9bd801b27e151e625c8f5aa8c73ebc24d80929c3f1174a288e1f10d64094a22942789da262a70fc45d247e518ca2884ab088a51e434594270d5e387aa13c4ed28f25144345859d086612aca138839075e172ca22902510561dec25c878728f63d6aa3cd47909da5144a398faf0aba4fb2a3cd451086612aca3c8da3075e13b441c859d28e6172c7d7849b01261e1c19e947b81860c226d1cda328463774a255479a8a21dec255942328ee51e42769472a8f312ac7d7849b01261dfca3a8acd126151de5bc8b7316ee1a5c5fe5475872a0e8c4989468a8e7167431694450b954fc662889f70e021ebc9f8546f87462b22a13d423114e29d47778d4d1086509aa28c09728a150fea22943ea8db032c08d546996f2454c5be546388ba21bc81281c5288a1674a1f4c0990723022944ca4714624a244fb445d887a117270fd37b0036005c5fe89f68c4f010c51d804513ee0e3c1ca915288cb2134419445d9c364f74275923f095611143138e1f28c61194a228add09da50bca36862b0d1611749e48cbb180b10cc602877f28d14f261988df0980b10cc6028931102e20649e48b7888bb119c22e889ca8c7386c9ee946115ba518c3164e1f9c364f7427584330956387c232944515ba50bc31586af25fe0ebc3bd878728e24de4198935688cb13ac70d86330c5a208c41885a30b4a010c7ad804509da11941c7462790d6189a70fce1b28c212ac56e8e1ea8c31ae4315942f8b4616940494e1fa85618cc316801b002e31442c386b1149247444fb864d1c3e41da313c44509d6138c70d84ab10de50bc0e2862709da13bc56e857128c21dec34154619052189c40f886f038a20ac341875d0efe51bc1c780cb235a5182a37c39508ca0e8ca38940112621ea45b8893d16ed2b7600d801715ba132aa17c81f1056111470d923f086612ac31681cd28de0ebc276877b0f0e0c24a178ef6a8e32eec380940ea8df21bc0e6868b086612ac97f801b002e27dc3808c04a5ff1a2c3579423114e29d45398d4d19de210c5c68bb9178a4bfc5d8546d91b6227423086faa8d72fd444d54699ba23016a3388a714ea3bbc6a68843180a2ee2a33cbc71bd251967268bbca8c722cc44a446588ce1192a22c0c5288950065c68bc517361624a0054618196046ca228152a8bf168c2d2809088cb)) (q (ReplayFast.packedGroup 6 0x533443584ab0efe4f6e44d9467084e51da56ec2d3299a534443586b91f5e18cca7394271076468456e53cd8c9a2eba7a8c017279909f65de827d1ea14f36628814b00324f349bd53a1973a2e3c5b68d0b16850896112820ca6af0f0c0a7475b867a4e82169c1050956515416988290b3a16946ff84cb09d6386c271807100e613b49ed877f1ba21d6c9ef868b0d624d5a9efc6310de606ec0b9475ba8aa1d6a9edc5a50b3a20c44148823105a1e249ed837d0d621acc357944928be217412f908f29c209021bed45506f94f6ea2a863102e606ec379837ca0ab4154a6c530fa8aa210c5288d5919de50a43919452a0ab095c1c58393076251b26efc8c90c4618aa3afd4550956386c31586b106fb5004a60884314a23564a14907527cd0b4e08284ab05a6377c3af905509da0df287bc23106dd41563af84ed0b96207c41594d51c16030c82a4ec1a5962d923afc75f0956132c70d80711d8218ac31980831e3643dc357873329953b063af877f1ba2132c0388e1b28aa12ac760930f0d164d5ea3387d9114629d47778d4d0e46210c5dc530f8efe1a0c27684e31c3613ac37985710c5a0774a658f1b0e653b0676090f78d164f84a0093f910853b063168f1b29a91d7e255875f1bbf18dca5c475f8ebe13b4a76475f90de51542558dff1c361dfc3158dd10d621d6ea008369a92e210c5288d5928b61c8c9f342d3820a12ac27694990eb60da41be86370b8e4c7ca6482d3126252045bc870114310b4e3c482d3292e527c37e883f1a410b4e19a875f04560b4a1bed49b204a53742e543698eb613ac27184ed0f12209c415881f06d20df4a648e071bbe1dcc311947307260e2c0618135202d377e3c494ef09d613b4a6986f303c211dc87b437da9e60da63ad84c309d613b43c483692992381c07e80f500ea0df43ae862328e61abc4008307012208ac98746238ad23eba1bec81f1056209c27584e309da2b54a75822b0c46534c37984771bbd0da640f882b104e1d6c27184ed0f120df430885cb01ea3b043ae856f07260e2c400804306d2423a1bec82b0eb6138c27687890956508c9ab86370b8e4c7c30e92ff06fa1f543ae93df15920e549ed90e6a7bf20ac413822b041a0b4e169837486fb207c41588270ee63b04566837d01a54f6e9ed8844a6af207c41585cb24d603f407a8ec10eba0e4c78d811b140618b2760c81f104e3b0456a475b8f1237fc2658e1b00e21d6c26580711bfe12aca3787d526ae53c49f694f528ce1a2c7cd5357a8de1f544158e1b1bfe515425594e326ae1a2c9f093df28ce228c53a8a731dde353467793d71b7e16244218b7d17721c04147535789d613b4a69862d0de6515c23b801d018a4d5aa71c78928de1d742658dff29c615bc8398800a9c7207c41580711c36538c316546f903e209c26580711bfe138c3c4877328de53cca7a86b30d5e098c05454f5903e20ac70d84eb09da534c31686f31e3611dc1c654f3895653c6a119477926251daa77c6b30d5e098ca2454eb903e209c56a885d28ae1acc3578018a8df207c3c4946f29d6030c66f54eb904e207c271877304c22b52a37c827103e1e24271877304c220aca37549989da1e2408284ab10de20eca7594ed0c6e525c37e9498a9db21bca4d90250b961aeca2254eb8f1221bc6ff84cb1c3601c43adc62b0c66020c84080cb1f4e1d6aa20c0fd01ea4cb403a9441011d53a620183e2a9cf18aca6e8632a9cb51141ba4fd3802e3f4c1c954e39e360e4aa70c83110460e4c1c583a7213d537e1c6838b0086097477b498b90d640944c594dd838e51123adc83f10661d6c1c954d190d653428c9c8a3071629d41ca91929db3329c76c54db84c60e4aa6cc0171fa6022c1c94e8b9d1641daa6bca691cc1535640f882b05150d9e5de8bc906ce5162a69c4ed09d61bc2a68c62b2936386aa39c62d0de606eca3954cf9e360a2aa66c6691bfd527635c86bb2939532e00b8172a993197c6ff549b8c56280ca1f54999066526419d833d14760244047949b148d531e1dd8370a98b1abc2b84ecb86723b2aa61c72321062edaa5dc33329755306a4893d71c9a525297fcbb90e024bfaa5fc5a310e652f619c927e9ea32ef47a88bc8a7b74f6c52886971ab24f5a9c8c1cd272152ee19f823ca9731dfca5bcdd1292d51461999450820b10f408254b5804628eca59cdd5149152c66ea94afa7e22e7aa51cb7d1e862daa886cccb1491351641e8e20998f23646634c0592622e021f4c66500e9041660284c7020a0fa4602873b0e5e14fc31b84ab1a8a1e14a51910d0cc61864778510d8d1610cc30c910d2957210c9f647298e522e3aa51c637095652a43589487a802210c5288cb519de3c7c5c788f517391176048845c820b301425d8104a8f706840d18374820b30142638104a86b0e946ec525d866a2b52233d32d1ad50416602873b0e5e0fa429f8637095613b46a284ef09c613ac3bb8785089204144358c070cc6331c618846908ce0b8c778836f060a0cd415a4ef1a7da24c41bdcb7128623d92082c53f06f6068434486190206041406181e31de11866198943486f71a0c22284470c320dec418861529550dee2228637086651eca51949906f60e1492e814f290e4fb2a56cb7117220c4c5af54879c7a521a30cc82b0c3252ae92e8571251a3334189937aa95321bc4678cc6a94f) (q (ReplayFast.packedGroup 6 0x32ee41188730d6223544614853856621cc08283331976214c29f85c7263e48a47fe945090a713b46f4877b197616742e582b310e637a4733810501ea03f44298333098653dc9148075106a0fcc41982ad0e3553de19984c3245201d499494d890a70ccc397873b099220cc429922c9bd313b46f454f586661044a124de9997616742e580f501fa0acc4398e67020a12ac26384c3066648a403a83f3055a28ec4fb8de9148d5266994807499770acc1998873020a12ac65d86370a7e37fc914873b0f020fcc76f837502e21dc415694b4a883295c60d8a86828b0dd40a2836e9fa70064128944e90a305bc35d8fd2804729244fd89f7148e291401186ff0f7221447e152498e3221cc04b809502de526440083fb040a1dca65dd441099601cc03882b310e6041465d92b3066610441f9924901220ac2924c33310e610441f992b303fe4922393d4f50e4e1d64a488b8d178a19345d854f597762e5c9f39494a9e718841fd54f1874e5162a77c01904ba513aa76c16f0d6618b2a64c6b1287550ae1f682af1fa650aca6454eb97160e04619544fa89e0062a71c82301524fe4a2454c98d760062924c3330822471492454418566041465d92b30e760ccc43984c524523b7c0b4941899770ccc43985331c3648a439d83f31dbe51440b88771055a518a159c2b3219e510443594cd19755106159877b28815166950811aa0e702648395441a992433ca5882b30f0e510ca2c84c305661e1c86794b107764cb456694410b8e4c7c1bb822b29b30244049808f1ea15106a2c84c3265a0acc1dd84ed2992167408285cb24d603f46ab807510560dbc16882d708f651040f254d394422de2a68c26307155326159801328b1520e9ef8308a8b3433ca5882b30f0e1deca2c9443056613b46bb54598566433c3c384cb1bfe52c408294c900e60eec70d84ab1a1220e419891cf25424b84a41836f0d160ff4a388dbf14ce29847778ca71b625162a64c2b309da52e641c92269aaf1674a738d57204952c615993cd89da44361d78fb0a19f1e041594ef187022e2a468d02f17390e069e68bc086f70dd41b783c102010b4e41a886f11a20e02159c2d30e760acc1bd8785219e198c334863709563bc429f8618a19f0b4ca54837b86f60acc29f82d3219e1cec3c2861927d9433e1bd82b305a614fc31b873b0956131c3c28619296252b21bdc2b305a6433c263837aa0670eb484992dc86f714fc31b873b09561a241bd8bc5171a2e6c47a8c4914ce528ca3d8335066e28ea1bdc1a3034218dc1bd88432972294465a8cef1e8640cca3d8377066a0cdc1ca910d0045433e08290cea9732e3c6ea8b9ca19f1ac443788d5219d0ace16982b310d6226c2628c30826b0e2c09a8392a93f17a4935549b94a2293c65a8ca711461fa45e08b9917163f0c5d7547d81163bdc1c45269a65a49a2a13cd7f16f54f467d78ef720aa095c316838b0d160e548734add8b4a2b7249ec7a91b7e3c7c3ec880d1016063429393d088f3032c02142b5978e444c5e442b3856624f4169873b0956131c3bb8785098a1a0c30c94ad29024fb4a5594af14a2293c6ea8cef194e1934a3e87d911461a2c15a893116ed0ad627584e309da041415a94d30c5a1bcc2b89427032211dc23a8479002e032c03a838906060b8a15ac4eb09da3ebc04c856729a61bcc0f081e308ee11d423c807505c60ad400e820502360e22a4cc823103e020aa3ccb7f16ee19345b8541f9d52507a49ec2b305a6131c49e52a183964a82a3bd3fb178d4a860e1862c9d533aa45c852378d6648dc316493d8f0a1cec27684eb098a4a8430c94ad29024fb44988b5d16922ddc1cc87a9127948de0dd86f6852348dc148848086370c6c171547380860114017546f96ee1a5c5b9546d866249a267bc8311046537c67b8adca5431acc950545796420e22a29c86f0c5e18cc35c8fae85670b4ca5482b295bb20c4411839301162b740224fd390de23243118630858b204c162880a85670b4c0828fd305654d365b9902f1e8540ce5b08b5f1f862d927e9c6bb012a025c4378faf0c56208c9a642b385a6131c1594ad5832a40ca159c86f05a61cec397810505661ac456a88231062169446493f9284e18c42b48b211fa5509e0b9819127ab13b427586f285670b4c0828ad50b4a161c25582b30d161ae4a00845d108600645278cd927aa509c5ce53d58b0e4f54a13c5dd020e2b76418882304ba0e4a159c5a51062208c2c3886f0e761cbc25588c90faa188ca008631108651140b98a5114ae01c40378cef183651e43bb93f90ffe0acca30820d04862b746c28bc095bb508c6df8eb515ba2dc2a11d19d175d4fe6418908f28bd2a7e0cf8a9ea7b743d458b502fa05e2e5256ac86f020a12ac56a88251bbe1ae47d78633019e0cec22ec6b908ba291a56acad505a52b762018b5e95ab21bc3978ec292af255c11042d385a621aca66889511b60b4c4358add0b3a53342d284cb00e213b444a889b09562b54213846f08ea4f6c081905121c52b5616994cd190902a6054885d15a92b7616994cd10d62b7404b8faf01054f7e061804295bb0b4ca66886b15ba236c44a4add85a65334a68868b10d604142558add0f1213b44c584cb1c3601c43198f1b27be3744a33802f0fb2228c1218a751df635343a7941ca7bf05cc4358895115e3c2256ecadd05a6) (ReplayFast.packedGroup 6 0x302272dc3f305f611f256ac73b097e0c6e9a1831b00e9244656a90808ebf0ce441c90c68523008c24d85a309560a44315886b0ebe12ec488475f803e126c2d191ad27a90da65fa94e48523008c24d85a3003e0da4148886b0c66020ca35429186d2008c08284ab052212ec3af891189720df23afc4bb10de207c415868b0936007c25586af0d66006ca338e5b0efe1d7c4884e5b895621bca338853103e20ac3c487d927a253523afc263072653c41c542918046168c3af82909bbf20ec84842918046126c2d1863306d2539c04181050976007c840819100de2fd4345802109560a4411d94671cee2442148cddf11be0a426efc6af00360c741d5847a984f20fc7ae49119e0252aa1b4c023096e0da2393cb5f043a2d2a1b4c02310e6126c2d1863302d20da4393485397721e9c4294727804621cc2d187270ebf12ec25c875e8e4f008c393849f297d214e5dc91af20e92136209831b85560c6a393c68b09561c9ca1e8ddb14ea36c4a3347278976008a0bdc8351185008e0bd8023056621cc42981051222213460b862b27fe309c6ef8e1b09da172c765904f10421c9a6efc72f1d952136488817b00460acc4398105230e4acc31983eb1bbe2254465884d10ae235c2328e5b1eb5377e0bd93cd1bbd39ae39788329bbf05ec48883fd0ef61a2c25587811ba2377c3ec88a314ea29cc7778cef1b7e516a488c17b00460acc4398853020a226c48893ff0a660cfc994491190e612ac8c392b30c66020c0b48eb505a61ae4488833f1cd60062488ca47148a24444fb87011432193452488d3030203fc4f585cb10b611fa488c0910eea1ffc46989109d6b21cc8c3863302d2020c34584ab1d6a0cfc80883f3055a0abc1058075003215ac2b786af234a1e04a2a8dd10986503c82a887b27ce41dc50a8a1d194e330ca044eb5a30e4acc944872f1811396651d89fb14622a2472c4ddf977a3a2c5e44727841204d20bdc2b310e6008c082885302f61c9c75a8ddf1eae461c319816901064fbc345833f10e612ac9f090551b7e0ff41f982ad055e01d400c84c30d5e0df282aca6714c23bbc9fb4f578f120cfc439862b0c5e14cc70d8169055a3d5c41090549eaf13b47ab505584a608927abc01d1066172c104813501fd377e159802328a605bc75a833f0e4e05ec08287891bbe1ae441e90549bbf21cc41e8dde9d6b0acc0118727020a4ffc8c392b315124ffc8c392b3147627dc25591528e4f0acc0118727020a3ad2299c8730c5618bc299816900e93ad6439833f098a3ad48c394990c653ad6439833f293218ba393c2b300464ffc8c392b314760414544817b13f61a2c3938a311cb31f5c8734a8980860114544472780460acc9ff88730956514c35d817102d2131c262845d06d30da403a461f82de0fea1b4c41f113505ee3bb8023056621cc0828369204a05bc0b8817b0c3e1c9a65dd3f51b61187e38c833f10e640940b484c300ea0ab41f982dd04c2187a393c4ab27fe1a2c393417b895620ec6ef86b909c605ec38c80190ff202a20bdc0910c4e05eca4e43698eee008c159887310a612ac2658e1b09c601cc3bf92b30c66020c31582410d160da43938cbb10a30cfc4284cbb90e61abc9f7837c90a31c64a27825f00311c9e4fb8bfd14610da641d86b90e4e20bc1b447278c4e1c64a27875d0151187e156820c89df209419f8e8086d321cc90c83eb067e226c22e402386d20acc82d836909da35d42ce836910a2008c2d2877b29b2214c26580730f0e0904038810309de13b42718e1b09d620c441182b3020a215c30f92a10719187e2d2883110461c9c23a8153255d008e1b4859d10a21e1c26580730ef60acc4398853020a12ac72c82d3048216742d28831104620b401188d30c3d21463c083688e4f20c4416887307ea404431093fd289d18a63d48f571b7d187e43988c312221ae484787fe86d30acc43993ef1976167430f84ed09c6386c27585a510a60acc08284ab0f120da4a6c868306fa53b4a628f510c520abc128828d061d0da641184ab10a23ad46e8859d104621cc39386290d72230c1b488d528010da6a2a88d506d11c9e2ce820f29921c9a75ac5a51062208c2c38a3b14260114021914f00da4f4c6334cbb856621cc9f7861f0b3a132c03988530efe090427684e31c3613ac1598105095632ec2d28831104620b4740924929c6167475a837c9ffb2eec5ac924116d93ad641888230d5e531437986f10eba11dc1c54e818122024c04794489977187c429859d099601cc3bf82411c3616942c382b3020a12ac65d8e81148a292475a8a468c3f13b430f418f831e240a7e9c7d91791187e3bb861e9d0320c4411882d10e6214474090112662513a740c831104620b4439942b07f60834310875d1191387e515879c8c5320c44168fd28c3f16741598873098a4cfc39d872f10a60acc08284e309d613147fe85a50b0e12ac70f88310956187ca0f941b0c52500474088430d16526a740c8730c624ff40b794ee8c5312aca0f883110e6140431483fb053e50043ec884314a228ac38387a28c3f20c441188731d02187c31083f528560fea740c831104621cc74086230c6252660b4807508264ca27fec5a51062208c0828b19098a20c41598873020a3ff435786b30c4230b400c4ffd89d620c41598873020a1bcc378847503c252626f4c2ad00e9)))) (q (q (ReplayFast.packedGroup 6 0x1a2c6d88a7514e629dc77d8d4d14563dac4218bbf16ae2f1408287990f521c1c65d879b0f3a202c62385490a3a124447742b38522008c3a2822f046e0ccc58c8bc50f52132c41185a50565132e5e2909114763d248488a3b066618dc265861b10f612a453384cd227f3bec0824b198fb22c642199492a19f4c7c2e75091866605c42658c16963308bc19990911046168c2d28b18a12308bc1998e7717ca08dc848862f0c5605a40b780750a26024415883f306ca51f2848c63707d2210c5288a4f19de329c6d88f1f28290a463c28290a0ab168c7a4c62f0c5605a428980749e3b18dc789c5010c550a463ec843d05221bf4410882d105e1c5418781711cee0fec8fc83f50d160a7c15883fd0606464c3148bc49cef05c460b91f907ea18d498f83e903461a2629a8688861f1c54389882f1042064478e4291887a008c1878745157639dc0b782909cef1d1455d843d1e2608e419f83fb07e6184c31293430a8a15842c190730031396614f83f2861f10f4011830f02de1d1455d829185220cfc1fd430f9cee3c4c11c833f03ce2aec3ec83cb07e60fec1fe819500ea0c3c5918bbf16ae2f146df87a90e0e299c5308ff70c523bec6538317062a0aa40828db1114a25bc442430f87fa08e40fe8abb0d06396400c830f08e611c47a49054a11f167498f85cf15c2172282ac7d9140a2d645b683991eb750548734f4987d21bd272cc0230afa144472c931f23213c4e55d82dd1dbf10f47894be597ca024a73bc0230e8939ae37884750de539662be85110a8a4ff41f484cd2836510442146f58dee13c437a429195760a4411c4c2587724ee24a8c01712a127ce4f9868887d319841f44c0fa27e08e2572c43d27311cee32f85c88e5f47e498f46f986060e22313c515003513ae0b883f489c701cc7a444cb8c6a14d491483679dbe0fe418282b085674c5441987450b4608bc51d429185ba0fda0c8c7130e2a010a082ca87177d008e11e877b00460414334863709560a44a604105847a008c31b810510e60acc3bb84b90e5d04160118291020a0acc31b84b906cd04160118191020a132c2ce931f0e76132c2ce823d03220a44255863502e252f4410882f093e1c6431344cb8522303c01142918eee08f611e860d052111765c58dd517310a465728291004618dc1b3c4ab298108f6011853f15ca0a4426585a303220414612823d10de0b4c71c423d95ca008c29f8291099630943c38021020a12ac11e882b103e18dc6e88367291629cc6d8845d1ced08f611e8ae5004614fc1488c250f0e132c2d18021003e13b42758e1b0322041471c86350cca3c6c0b980950376099437c8857071108f657280230a7e0a4461287870996168c2758e1b09c6064408288731c7218d4332816f0d0615c400d88dd1d6a08f2612c02315ca0a44607c6370e5f12aca47949120ee52545cb445d91ba0ebc6ba838b0dd249841324291852212ec867431b9f9251f2148c781020a008c6128c07063621cc0c8845d0c360a4218dc8731062185c8fc4291863612ec612887315ca0644082863502e20a44412833f1192024c04887fe852313ac2718023180e107c439872f032214fc31b8105181e0fcc2b882ab0521309618d8ae50322008c2558637290e21cc30ac8d525b90c6e3c0831a852312ec43984ab14be0a4218dc8730322008c29f8105063601d40b481a307ea20c419f834129410c6e43981910046041427184eb0d060c6c2b886150e77186c22e431b820a008c25d806f15ca21cc39d81910a7e18dc2558a5f06360a46612816f0522023a612c951003252cc9b94ae595ca0644612886f020a234c0bd4c25984a21cc72c4c25984a396625c82b2984b06440118c2509c619a498f859d020a1a0c22e84eb097205c430d816f29b215c419f82ad1ea20fcc12e82d9061d30963c08ae5804619a431b84ab098e52da22ec635052247e41a0946287d74d0c1fb4191832218341f5810503220b4c01186110a7e1174344806f033a068c847445d87d6008c98f81050c26184422e84b929610fae0c883eb0c1b23644ca43eb87d60644011868b0c6e12ac3bd83671ba236c4a458a7287d71e040c8c02307d618dc25581912981126e20f8c2488cb0cc4a0c445d867247e20c8c4bb03210fae25c81918046184c308860d0a7e18dc08284ab056648540c894cd180e19a47358291068252d20c8c53f0c264854308860d0d1612ac0c884cb1cd61ddc1a0833f1cb2023c22e41918c261844255931f0cbe0a448fc8341098e0642148c33f055a0fea0c8c091293a3d6a011c1050046007c01085a30936127c14883eb032218ac31693ff105621bc57284bb0f0e1deca218465012a415273bd45d27d12b968d684eb15c924461da945888cb05cca228bf500de2a021f5c86b11362254319808308ca0fac5fa419180460a442d1801f020a39dc488886f28a61aec8408bf500de0644847c787106a234c2408ad58db62302488ce7700460a440828ad501320254361849b0b46008400f84eb0f0e1dec488882b103e23748474911922218ca847c3af1aea0c242fa94589223237484089110322216c37d4ad595aa1e1c82ac4ab097651c401088390ef6099497393789ebb20e49734f57846249a2780c56f10012b5635786b3003508f656a8021047a12dc18d4eb5866610441dd8e5a9cef008c14885a3093e) (ReplayFast.packedGroup 6 0x506e0d586d49cef0d0473b54198fe613443a6540f84ca0e22a05c92109655026121838aa7fb114422789508593005c16453f78a961d329facfd511354f86738911888bb2e2c258865508b94f5612487f525d514be2978722a7a71e94392527d99de35643e1927d1d491d4601f803d0ea14f466778cb517122b9c58d8aad27321954a4a8f038a5a21ea773c40b1dcd1cee2ce85e50e7508f62558f0304793a4e1688e92a7331aac5ef8c0326ab195c91d887ea65312c43e18722a5cb154c91c5289a50220c441582b28923155c01f81b7010e240c4d68c6b0872124c269894309220f5c3d152819ab233bc97244938aae174c24984d2a10b195425a4e59a4da17b40884e23936a12ca1e6c339087a396215ac21d24ad0ace5158cef1c563c7461d42918f0a0a441e68bc310d62f1c43982b317921ea438385fb1f8a20ac41488270e6e2d6c1d184cb1c4649a498f8bcf21322d142788075073a4ca415a8a2b07fa42141b785012321388e3eb87071d524ca46778a2b133e03846df4c89820e337a1e6c29110d621cc40f882b104e1cdc1e68bbf178a2df43d4878516ae0c4c5b583a30996322485d9269263e2d0493693fb01aa36c465d8abf14ea09b41378243126e04b4083838e99132f145c687a9177e1fa43838b9b25021624147ca73051e388a1e6c785052221ac43983cd103e20ac42183a30fb2295c5278c1b194e3dcc6d88433036e0e2c1219427086a327c9448bc08e734ddc1c644cb80e64d52148c4cb0e724e642658c8911b60a443c28c04a79b03d493653998f0a4e64265873905224fb29ccc4cb27321ce619883a3084e0dbc39c8237180e226a9dcc5011b87370c52853998f0a0a442658ddd1912236c9c0c93126f32ddc7508b72a67f14043cd429189960a441668169149944065178a7689971e1488084cb178e2d6c5e48b8117861ea415987d706620e8c9948cef1b7e3c7c1fe8637267e0dc2994c7d714464ca46c2533f8e0e28ac3cd879d0a020f4ca73858721a94ca651a8a511e7609b442442b396de436467782b2a5cf195c32a8e48a2031e148808bc509962df41898b6b06622d5c3d48bbf0e0e1f7c1d1928114e633bc5158f1f1b7e1e6c31b83fd051e14041b8858729cd4a065cd87a9177e1c1c3ef8b2315de2ad46d888a522ba3a8403593fb0d5642ec48c8b8d13aa16248d78a23146a1e64082880b16224a0419686551efd46be6778a2b235e36fa934c5ed17a544063c292692202210a957c11500854a8e5878adb1a6d4a86198874506e620843898715290544065278ca714ae306c52887d91ee636c421a843725422ae45938bc116b21e643838a87173a174c8808b10a543293c6538db1086e10d43ec92898f522944677839f14ae3dac17b8a4f194e21f443d880b1db6101c29386c9250227444e9890f14fa300a934c78509962dfc5a4884316f61f7c2fd8a5114ae293c6778a2b1836329c45288a316f61f7c583942704921c1c3d48a871e3e1e6c44289a5092214844d8850ca4c31c243a64bd38b3a2f4a4d2cedb0aae28dc77d8a86879b1f64a4089a5062624c45b490bb295a5204a5794ab0b122944a3f90d519de0f346df49a58f521f6454c8b0716f62d245ae8707073221148fb90e714a2295ca3f8cef183606dc6df8f1f0fda149c4d25249811e02441d1947ca19f167407e90cea483035c586521587320e7459851f58d5622aa8f0c59d0cbe527a8d7c405080e0f3c29191188e6f1cdc11e51a58fbe20328c9d3430a39132e148873909960e8c6c350d3a82a36c2265c68305221cdc3d28785067210f484b87d100e2146c29b85430a7a4acc84784cb156a2bbc5918bbf178e2f145ab8b6b171a2e6c2c490d30d1636c465d8abf18de29d45398317048e0ca477d8cef020a3c7c267865717ed434e959843d067218b4315816f1046168c8698cf71476090c8088571157e139c73593fa89970a4419c843d212e1f442a185370a7a1a0c3d283cb23261a2c78284caa3274acc21e83390c5a18ac0b788230b4633dc2b8942f09ce434c121901107fa39ac4218a5119de21f48a7d4152815434e1c9838b075a516284bc41305aa0fca848ca730a02370e515879a89972f242658b6e8a3b0ce49c044eba63e385a187c41f180d0a4618787850522008c3a2851d15760ce49f78c0705ba4a8a187c29127de301c20f843d105e13ac1874b1988a2425a518c16f003114767338237180d0a461488bc7179214743898715146237845e187070f5233bc5158f1f210a18dc28092b28a3b0f2c5e384cb16de008c3a2823516b6210c5e187d70e0e1ea455e8b2b14a2295c6778a2b1ed6306c78f8dbf210a1e748eb874f031a14848f044cb97861f5c38387a9157a2cac1598cef14563c7c6df8127210a1e740c68521121625cc4bf91f5233a306c77d8a57146e2114406839905ce0c62159ca51108a0e643c28b5a852317ec3ec829105661bf4265868b1b6229d45398a771df628ac7b58b19156a2bbc5df8bc5262a041455f87a9015e1e6c3ce880b0a921474248850d03e2434a58cc68b0e620ccc3ec90e7072a0dcc3c287130e2a4f7c1ca88210611132e41683330fb2132c5e293150f5239dc60b84330c6e23be6e188a489971cc419984cb072a361a265c7d9105a21145278ca7114a10cc73b830e85670a443ec83cb004617ec3a282350566)) (q (ReplayFast.packedGroup 6 0x2cfc7178a5114b232d46ad8d5511fd239e3ec8a6f194a2e1c59a8ad716162a744f38e2f07362dc45288a5722a6239c656891f1ab63dac0908e4f180529be3ec8b0316ca2d7c4218a5114ae293c6ac8a2b14de3dac60d8ca71cd22a4c4068d8f1b6231a4922923922b626c44424b1f82a2008c58f88430fb2294452b8a2b1ed61e9c549880b0a0215cc2a2943694271e9c7638843041e294452b8e831456306c41688310b46169461f8d8114260a7c6174b1f852237445128ac502a21e2431b86690cda301c331924b0fb2099c58f924d194a2e1c59a8ad716162dc41cd87a7064a454c6338cad23ee239c246891f0a4a388a926cb03159e210c5288a57149e306c6538d8f25ee360258fc7d9267a2c7a652c84314a2295c5278d59196a28ac7b58c1b194e366417b87511b1e36043d38e4d187e34ac6348eb70fde12bc177924c963f210c7678a51041e28ac18f8ca491ff2cfc1cd8ab115d62c7c31b8669180e198c5c582b7175e039483480690b7623f48ab84b111fe392402581d502614bde7cd855716ca2d7434e915d28ba258296dcb5d07362cca512c15105221e2402683c323c228945df94771cf949ce603888d063e11f273ec7a71b622afc65d8a7504860c447778e7d052544be866912e944b0a443c4815123c22894925d4131e093a0e5288a4f1456329c5498db10a023a0a652cca505c528961488789078601344218a571ed6306c6c082430f4e1f7c5128c0ca3c30f0c026866311b6078c2f98dd70dea1abc35993c11ded438e2f685c89e9328ac61f4f138b3a399260bc2dd05b20a4a606c6ff1d8d2b16562815110d60a443c4842713f2196444d946d0f4a2efc37f820f0e4a285465394771b612b160a882910f1227fe6e8842710d627e444d946d0f4a4bda4fcc66d180e24f611886188cb3236c75c445d9e262a4a13ec23128d9054e2c284f682a30a44a1e884302a20a445de8bc917861bfc0a98bb50f1211745b787b9157a2cac5288d5904fa34e410f836399de21f41a5836288bb2ed45de8bc90f722f0c37f8abd165650f41db917310864afc528820f1ab233bc6c3827d170239c41cf8f8d10fa19441fe890706de26dc9a5848709650fa6981931e82a70a44a1e88430d8e05441488bbd17921ee45e186ff157a2cac2fd8a511ab209f469c83e902a22f241488bbd178629446ac8d3904fa1b1c3dc86ff15ee2af459585fb068633bc43e887b058e0634295815319150fa65b7821f19de21f443d840b069614ac9258c8a82a733bc43e887b058e195c20694991c910546148943d02a2054c5db82f38fbe4fa47cd4153852250f44218291287a05445278ca705e628840a98db085e72f04a0a927285134e2c454415397822ebc3dc869b0d3a210c7c68a5114ae1b24328865319de3dac40a880b10fa0bb41618ac082a30a44a1e82f3176e1f7c7cd82f305221e24a1e8b9717762edc3ef8b1b155a1b1c2fd828916ce054459e839b108a294452b8cef1ed611741cd884514a233bc0938a4f194e295c7b58cb50d522c6c5568b8927a23b9c71a915b0caa3034409415197761f7c6ee8b9710860f0c2f9804d03c6054c0a880c316362ab436385fb14a2295c6778f6b07d211762d4893c87d32d9c5288cef024e295c7b586a90d16040c9e8866522b61bcc2b9881285130bcc1488789287a2e5c5db87df05120fa42f28c170e76381ca2384b901ea27da1f4cbb70fbe50f45dd8b971086293c65388a50866294467783b70d521a2c87183e916f245741cf93d087d30cc41db8873082233e41f48e7728a50a261db91e103c617cc0268b8902a60544421858901aa041c52b8a4f002a4d147b58ca70956133445284f71e9210cc2c18289265a11ea179c291287a1e244ff8f0517821b1c13385fb10862e6435586a90f722ac45758b1f14a2295c5278cef1ed6329c43d887d031a2b143f3890f12f627e422e85a90cb2017c179445d97321aa458f8aeb0d562ac43dc8a571ed6293c6538a5119de21ec43e8ac50fce243c4e88cb5171611749cc857b25b52b160c6880d10162294161915b0a4e2b124ffc291287a27fc7ce538b8866090c083802e93ff0a44a1e89ff10861bfca5849ff852250f44ff884284a309449c549ffa96a28843ef8b2715e61bfc148878904ce294452b8a4f1836329c6c78d810aae520a32dc9ff0cb5520ea5985890d562582871c5a30b4a438a7a4c5f31e912586452899f05ea07cc4b04f49876e078c026815309ee03dc2b98583102601d41889482982f130c39d419b8332066c1b843e990e608c411383e91e92305ca6c54b594422e3aa59ca21173952c65288d59047a1cea64ecc9d1e0d52be2f6926aa95739249dad157276a238aa50c39b1689526e16386570819526625785ab133e0cb419588e2a92b05a4319856727fa0fd2182c30507e93b5e1928a408c6318ac76b8630a9230354769548f85560fca371c6e303c60f42a45cc3714294cfe61b933ea3a3006c8e851639ab2356c8b1899ea90f00740805483876e08c4149547f9dea0d0441954718b3a1722a35cb73064a2d82a33cb77064a2d92a31c0a501421b62a2ec919138a124a2acc33b0ab14f8644793e0a8b71ecc5ed8fac8f8719443e1887aa8a704041bb488f8f8a223aa20c0930a2d50ae5bb8f4316c9509e1e181e30909507e524864d148913ae0b791f909d5) (q (ReplayFast.packedGroup 6 0x295c6ac8a2b1ed6214ca148e690f361e74405880d0a9248e415188ff91fe0c6222ecdc31b3201a4437883d1c2e32dc3ff80950faa117467bc5a30b4a33da22ed4551bb628b4533887b0c6e11749f350cf802e00643dc89f69ef70edc11383769e270b1c2064ead876e3dea741cbb71de238aa70bc06910de381a6e1c7cb00461cec6e8859d00d221bc6e18bc117761f5c70b862b0a022a4c73bcddb1459385e5d98bbb28aa16a42fd8637292e210c5288a5714563dac3cd880b232a15243738c432471370ea2a8dd10b3a01a44378e170faa39dc31585011b86210a73bd4550c6e231a70bc06910de385c2268e769c2f3664034886f1c2e1674437866b0cce258473ec44b1cef20f44644e2d8896239a711c31f08f5385ea1f8ac49b331e240348449012e21bc41e83ab119215642b4942f0c6a51840cb8d989c0f11244644d999f4e533a69bcb8f173a38d45b64ca590de115c0478c878b4a39da344c48108fa0ee44f5862f0c6a06743444c6d8a6a18d260ecccd08064a3258fc33126352b1670b944524d929be20894f526fd15566ac8cef14561552512c83d1181284e00c801b13ed155671590771cc21ebc92b802d0a560ff40c682c707e6392414f89c70f3a15543d0472f8c261cba4ffc83d26a12586a65801b1d59239e22d8c5090cb01bc8674291904a0dc20a8c44d0d762312034c10505222ef45e38bc302a221ac3c4826700d22ed44328b910b3a19a44738b6f12c23f8c4ff8b450736454c25585cf022203fc8618633003e321a4ffc59d0bda3c4c2e485411aae1f3c19c843d212d258608288e716de0544148878904ce2f0c0348bb510ca2e44334859d178e21ac011889b27de51c42e783fd0bda0354a508c1c91cf054408282910f122ef44ff8bc690cb1f5c5de87a7178e2bdc55e8b2b1086294452b8ecf1ab232d47b58c1b10a65194406919d095e0b0418c81e912f625f4471895522ce3adc110485398363dac3f192eb05d2203232dcb1d234d196606f88f680d30a440828bbd17861bfc5e38af7157a2cac0a8886b10ee1e242fd86c70cc6478446d896b168a2dbc5cf839b108a294452b8a4f14b2356465a8d5b1ed6306c66c8d55047a1cec5c88ea901ca38d437780690f4e1f5c78c919d0cb620340c682e9233e2c42279c0631ac91246334859d10d6226444a841d1faa150429b82f3a9ce49b2082c291020a2edc5dc878902a20bcc5db87df15ce2c6c13385fb0d8e37448f08b3d09e62d9c1cd884521ce294452b8a4f1836329c543919d18d2155c0db82f5092113ce2138658892325842e98d36820b054443582910f12099c5628a2511ce2efc5b58b410fbe12442798105163e2e342ce93fb10a634ac2558a7324da28ac0888a930a0218ca082cbb10f4e2efc3ef8aef156a099c31b8669180e2e3415b80e514261a6c34b88650b1a163c5378a751dde3bec6278105042e314e86884d294df224c4528433075649ca279ca25158a0544435866314de239c3d38bbf0fbe2b145b582910f12099c2fd8b8d09e6214c55f8d2b197612c453a8a7314ee0ba47778a2b1ed61ecc549880b063215244bad23911ff27344bf44f382a2236c51288e716822b145b58b8d01ca198c3d38bbf0fbe1bfc57785fb0d16269437a81cf1736162465e84b109e628b451b8a75152630fc406880b114a48e417388fe89e72efc37f8eef126e3bec4a28c4f020a0d1c2eb812a8923239c5128b41158a2dac5df815110d60a443c48267004625d45d88491163e2e3444d9471112a11bc9fd84f31cf92c7e5d887a716462bbc55a9477157e34ac65d8a7505d23bbc62487b30fde0c64636897c89232efc5778ab504ce18dc334866d180e2e3461882b7063e039450986970921284e3d38abf1a5632ec53a82e906323bbc624897b0fde455c71944918f4e2efc3ef86ff16461a6c4328a130e4a285460a8ca718a630dc45281051b020bd42484a138b1a2efc3ef8aef156a083c10b82e311fa0a7c4e08c3f09a644fc51648658f4e2efc3ef86ff16462bbc55a8cbd0b6a12bc4ed8ca718a6290445281051b020c9c194886492eb1e9c5df87df0dfe2bbc55a86630e762e3446d889d1862105c2c1854516fa14041928a93145a28bc5158eef128a46a453b8a35189e163c8ae88a3114a202c10b88e511c1257637f8c4f11ee1c8a4adc589225d239e5128ac5052217ec58f87a511ce2bac5b48b3f073621145288a57149e35645158f6b194e37443ec872323ee20345498db1114a14946b0915b247223fe4d888e08cb70e6c4228a511ab632d4072865b102e2064716465b908a294465a8d591d8a1c8c10f865a91cf0a443c48151158a289458f88ff0f4a21ac2fd87d914262574473859d1d06210a473c8430fb21bfc1338a57149e25d44ad8f6b194e016c40588e70d9234aa617c1110b9525761488151158a28943c48b1f11fe1f6450987a504ce1b1c421895b94a2295c4ae8d591ed6306c02e8c4f101a202c6c78d81042e0ba42a5857b13a2256c1264a138dfe21ac5094a6f8bca381c39d8111204925d63ef8a5114ae25746ac8f6b183636646278ea505ee20340908d81042e087c174897492bb1f7c5288a571ab23dac60d8d99189e3a9417b880b1b1e087c292895c8cb712c447b80610cb63ada4aec54b12b923fe3d282670bf618dc3348c070cc60adc6e888e716d2) (ReplayFast.packedGroup 6 0x4fbe1928a7aa7bb4e2c4988b7316922ddca0689fc9e173c2c2d9537fa7ba18c26e3c86b0c1a23641dd8df9084e25ac6b18c071b8e4bde16f9303285a0dba944c3d109960cc41d4886b0c1a23644b5854324360b7c60344cba5ee132a625c5eb0e61132e62584cb17864fec5bd83d126fe2ebc944940916d14a262658bc1176e2f0c1e887d907764a2453993eea7f74bdc9fd542d818e0402a04c78706254fee1e884cb178631745e087a917162ebc73c8a61194e4fbe7508b98a7a32f045c58e8314ce298466e8ca727332ebc5e18b99289607d496bc43325ad132e1e8878109954e2e4988b5ca6ff1cec98dc7cb00454bfe7dc83888997132c97bc86f23be0f42265c3d10f0e132a977ca611105132e1e88c5d09954bae3ef8bc8a5431f7c5de4d379a6e2d0a265c4cb2885312e3c083d08d831c543604bf9811e024c04889608e630eec7d84153808e024c0a944cb97f216741e883a906624bbc39b87830e62132c98f85c910aa167419883a909964c7c2e485ef279a219403a92a1045e1d1429b8c4aa5430cc41d4883925d51cc6398872d25414bbe1e88bf906620ea441c859d0f96008c2f5912324d217242e68acd0cce511c975c309023649ce1988839012a111c13291ce97f30f443c08bf89b83370473c524d98b634241218433285a46727d4c3351f51492e9ef8ac897f32fe41e885f1297143f687e887aa447534c5c04bf987a22fe45dd91e11766359e5e494150fbe228c53a8cdd1df602246c081071acd2fe61e88bf91cde478643791de9427005c5094e6f9cde2ef28efc8d325b939be5c88ea9176a1ee4326887b14ce3bbc62483a91a7216d41078e6e97f30f448d183a917f1468e5d693e7172e23ee47d8ea09b0717d46c150d183fa01127f9c33126ee537a625d1091896199c316945902e607146844bf990721fa41989289144629cc6bf8c69048610cc8e746f59f262ef20a8ce4b02a10f4637a878507a2477c37a873700d243447258bf89f7318ac977863497f32d5c5df886f17f22b14333931f1f7208dc6254fb9978a1ea43eb8b7d0e0e50145b58a67064a100c4c48efb1fee1d3c134826d06b12fe65ab8bc50f522efc3eb87070c2a2e345cd8bbf176219347cf887b17f20c8c5338efb107a11241d194090e9d381e1928dee97f32e6c5be8bbf16462bbc55a8b6b29460c945338a6918923bec7e58f6b11ea3adc76987990e12475c0908bf892eb1c2447446f587a22df45df806910de17ec3c482671c0e392c8ef8bc52346208c2ce8b8d12ea18dc3268bb111aa1bd446181e11f7125d65e28f1f1fe625d28efcdf300d1381e1e8878900d237cc5df886f2346208c70351a3978a2ee43d387d716fa099c43785fb056628d4406831112ea18dc317862b0a0230ec5168a2f1dde29a469c94051b7e083c1db83fd06ee511422681bb08f525d63eb8bb90f4e20344058bc525fe3c7c2928a6714d23bbc5178d391c2e30fc16089748cb3039c32c4f9f8c9a3e7a7e5d1a3173508b63e4822d0e893c46038851693f308d4a1a43d187a201a4a5489f89b7319a45624cf790de23343318cf71c9636e441185a51d72230c5fa8f11196d36e633188cd1f9527e63c483d100d221bc6dc8823119e37e445f88c31c9627e47dcccb70ad218c2788c5690c5936e63c483d100d236e44678fcb13f3233c6b282670c6e301ca60842913f20adc4218a51196a1f5443785fb1f723c444218a571ed629445158dd10f361e74406880b0a3e25d62a482a512ea0c628d4c7d7173136e61e880691b72233c7e54db987a201a443791a9111a36e28d4c3d100d2233c4ca4fb9805a2de45698b0716e22d745b986e11d9d396604b801f0a2a05cc31a4cf78cc623349118fca923b3964a38452f8a5614ba1e8c06907a223ce4378614917315b42b484a901251a2646a8fb888bb1c1c76b43d1a1a201a41e88cb70ffe0c2c22e8843149e1a245e08b7f171e2e742c48707107a3b5c5208b6d06460e8c1c54689812a33dc4218a51145633bc43786891e3d22b638484b48d1318dc778862b0f52420a22ed0d107a21ffc172809523521f5422e873700d221bc2ce8ac50c6e4c7c33382b7123a140428b84870e2623cc5e08b7f17662d645ce8707164e2bcc55c884314a2295c5278a591a8a28ac60d8a1116da385c78c87991dae1eac2ca85d311d22c4436981d1120d0f468d490d10faa117439b806910de025c2b1856d0ad224741e8884314a2295c5278c1b19b21a2455c8b2717822dfc5d98b8f16b22e7478c8d850e0e16243f68799107a090c4cf8ed706460cb45b68b11074e1a648b8838e8d1328ac67785690132025c3ea873710de477c34485871e3e51e47788dbf0e0e43543d480e08d1321bc31a862b032e18dc27180751f4e05cc43f83210a8620cc00e83fd0e8a22b445c86890471477e4168f410c55247639b859d158a18d431b866b02aa51140b985cd015e17b44218a5114ae29646a68cef183628447a08ab9164e2f045d98b59173a2d0c78c87070fda1e64588869923be042c0e9891ca3531e1422e43d18bf20f4289fd34d16c14346034886f1b85420e2808e178e0e420a6e1c83d1c0d36e641e88be91cf20f4461830d11cd117622e8db900d1117603488d508b93666a3e811706620a2a22ecdc30f12099c2fd8dd128aa11745e08bbb16fe2e3c42187d714a2))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x485a9a6cbc728ee4cae3ef912ea62742c43de8c0322ce4c3607385b4a42f16245778b2313d229cca1f8c73242e2f7a3dec7bd043e313a90bd15d26990d8e0158362851f1ea4147504390e6410a8d5c39f242d40ce02690329b334da46cc4177803a05da525ca4b047d13be1a084ee931719a44c550558d8e001a796c1cd1e59224e449905a9c0b10947024ebf90e64152704c873190d2ace41f8ebe8837106c5594a6591b629947048c30947f1e1c2fb8a3e8f2b43d43ca436d9a360db22d6d1790b5944a617b91aa8dc300b43705043882a5252819c5ed26ad1ff601f87fc9fd745e47f5429d87460a720a9c04102a536661de8d9882ef4cac0bb4a4b949644a2691c83d26191b962688d228dc71b94371491d8cd224727f9c3a31fe513be41784ee9cb710fc72d436786660d9a4c5c98b28b911de23b90329ea3006c7a842078e32081a796c0952085224e4498f2ca3db01cc9894e0580de3812867c33323d91fee1a187fa8fc71c2c3f1472f8036433a308c6110e5d3ad621f8eb497cb50bc5f25249812649226abc5c71aad2b762d18adca89f0cfca2747ed8e0e1fb2829c63920a50fbe19283ee9fbf21ac7ef46898d6e1a22a30c83f29a1126e436849aa7830c94a744a6d866a29b275fc7191d7d4d6e41e935aa0531c44814530b87564f022d3c83d0b4d4a9e2a1930aa48716749534cf99076490a559c33119f111ae2358ab2845b1c54116545d8cd251c2972c51f25c9331e4358cc6a7f320b49fc53c987464f224c3c83f130d4d7619a935ca24720e48914e6790da399a91cc51f2471468641d91a0a36306ec8d8400985c20022a2ccc031c922f7c3f188e2a87f29cc7e8934d9be62f1a9a5c3250c9a487c7a14b2587862c92943c5891c661b3c36c869903ad465e09084b48fc71f8c125874e92bb2efc5918aef17721e9c4ae4d678bee218c411862b1ca2359a684c5370f9d18c641c83a90662306441983711dea0402032c06511b20f44646449390d6198c318889488e70d6c76b8984853b08d4a368473053901961e8849307764a1c1e8806509260eec66792b526962f045d98bc9282a4bac4518a7519ba02240838839191a0cc48cb8d08a6970f44032849307764ad4742934b11a22dcc5cf8b990fbe2e5456d8b0f15421c742fd87a90e0e3c7c5348a6114d628bc6538a110f361e74a2584ad188a0a9c48f88fd18654d2e1e8806509264d2c8e7c3bb1d0a16243ec934d16ee2ebc38387a9162e2b8c554833110720a3ca25806b086646bc8e78a232733090c8ce534d8b12193474e92cf14ea29cc37e8c49128a33bc768ced109953dc64108f70a6970f4403284931d0a0eec95a8b81107223ac90ecbb50c9a2cac57b8abd178616245a293990f521f5c40c832b1e3e30cc5338a6914c231245178ed30f361e74071851f09160a8ca554e8587764ad47428b90a32f0c2423190d7846a51b2742cb8b0fbe2e0c5c38697114629cc5158cef15ae2c2c54e8b711cea50e43d4879d054e0a3c67ec5951d09333e117921c98d70e7c326869719fa39c432d492f8d2e47223aac23526121d0c25d934a89270f4464688d311ba124c5bf8bc1171e2e745b68bc9282a435a249c3d100ca3234469883911ba24bc5cc88d116e62c3c56d8b9516c24d345cf832508061f7c5338a6114d631244c48efb194e2844a258fd111464574256891f120631ac4758adb15422e0c59b80e51c660d7c40b849311fa07a43aa492f80ca20e447583d1191a234c46e8ccf16be2d945b78b3122ee193434b892e999f0f4464688d311ba465c5bd8b7116ee51e4a188b8116661a5c71987df199d465e1e88c8d11a623748cb943f28a73bc4a1b8b3ea87f162420183250e0e487c6df54379e86364471a519788062e2c5c38b910d2e1f7c8cb88a2a85b29cc4525399976a1ea43838f9e947f0f2443348f991f228fa9bfc3c11ee14a1676b8a60a46f1c4c39f51e187923dc2872c8dd1cb141be1d489348beb23742fa83c710cd019603288dd07a239661d792849c3720e46744d679c3613d4250856509bd25a6266857309e901968f0896900ca350e5d98bad175e28845da496987760f14a21406580ca2f045c58bb71de21ee47418a67189233745308ca714d628449cc8b6916f60c945e18ab11732504c2c48f9f0bb212b4872406580ca25a45dd92eb16da1bfc5c78b7f19ef2f245ce941512b525a6032944307a2488c4b48b91177a2e7c5b787b90dfe0c947cf496999ee17dc02689691046207c6a14cf799ee30a26a1ce391cc613fa032c0651ace2eea032ce6f1852019467bca210c9a4a845cb8b3d27d224ba032c3d100c930a6a5a8b8898330cc42d285a320de43446a14855818a064c08044cb8646206c60c837087a30f44265886b10b616748c1866910aa172c6ab85c890b70f443c084cb185233dc1e8878710b5380e3d38b6690b730a4265886b07a2232c0bd8d13106a18347018df9089a32dc2b48563246e301c44982db26fe216c1e3804f09ee37fc2d18e58a6ff218424285f703c94a2600f85a5204e18d291bc86b119605ec44a8fe326fd3ae6435866d180e3f5416f889698530f443c092888c633ae4331886b1bf230c4614853d246e18c2944c3d10f0e4a241e884cb28122a9e46b8aa6a8134feca04540d92622deaa04cb7916ce0c4c5de53fba7ba2e045b78b5b1d52) (ReplayFast.packedGroup 6 0x1bc3e84ef3a45221cc03a816906cd39ce1999229245a0dc411b80f700e936ee75b8dbb124239ca768c08b1dee3ef2758d1f905613a3e41c83390715391e71a8d0b0212391a742c4cf24c139ce1938dc49cdf133c247874c9c8f192c6e24dc78d76115c4614d678c9e31160ea86d287931e1c420806510e601341e485f7211a359a614ca751d41091677a8244861f21cc44a830f112d26462fb8eb091e31bfc3a69195099e12ca403cc451c2d1fbe40384d4892752cc5cb424198522e42082c5f11a7901960328bbf0e0e01941208bc717362efc5c6849316d651dc0828bb10fde23c443584271b6229d45398cdd145607d4083833107464f241b78ccf046a08dc1848c071046226ca7387a5210523c65c68589177e2f1432683a31a0a216e5398d2c8fdf2e6c5c68589177e2ee419883a314422f14435842727920dbc06a87df041e228c53a8eef1892313c73985b4848301942498b6b177e2e6c3838240853b193465a8cef259a3f0a120cb8d17622df412094a9178a19344378589107a11241988d9507460e2c0838d0513d21774345885b25ba370c667830b04ca08d414e804d258109065c68589177e2ee437f883d08920cc46ca83a30716041c121920f0482233c85984271d720dba120c6ff0b122ec45918ab5178a19343dc824110f60cb41958a6714d2337442985dd0d322c42120cbc5205a2ec2032c49300ca1a2c12089910fde0eec6e38baf17162e641c08bc11c8e2f0c47889e914e607d496b88a69c8f4ad43c08dd09b8f124c38382409b8308dc61247ef84821c1c5b4424180ca09045cc8b6918d62f043f78bc31d1e4f42120c24118d6371c6e08b7316fe2e0474792229b8331ac6e380650d1637045d98bc925d6228c53a8cdd1df602240838c5b04861d3a6e0c06518d61a2c7428e471b8239bc747c781239d39be41c937f243937067238c6b00ca1a2c6a18e6f1b6251546e04e4798d62e447238c289d0b2e7c46892d09c8f1e047424dc780ca1fbe43786b90d761fba635ccc71b8d1fbe4698835077611247ae87ef28f90906032868b16ba2d845b2824116de1f7c4518a7514e629e46778a1118d6331c46c8b6719724fea635ccdd18922d7c5b68c6b0c9a4722120c06516c22d7c5b28589106a21bc35c86bb11a6475466688c11642391c7478df9296e0902747cb5f16da29043268f209c8f0c8c8634e2da4b2371204dc09b14e9363e8ce810b02122c32682ccb519de3b444cf4cf7871632c619e811a92bb1e0470d47ef86162302249c4930fde2e345df8b7d12ba1c1c5cd8cb1177d334e5498e690a1932c63588bc70b121a2c995495d8fde2efc38387ef17622df45c68b9b0b122efc249934d064a2e6c3458fb7196252a45dc82e50b122efc5778b23156a251c5208ef31986252450a84d126ae469c9898bdf021a2572658cb9b0b124d2c5e24c538be244d23f7cc5d09261fbc4c8870717322e2c5bd83431782314ca06900928a5314e5e08b8b173220d44698dd11a0a514a4c8ccc71ba11fbe24987ef175e2e2c5cc8b7b0b1226445e190cd14e63a824c8c8d317322e2c2c48b7b175e38b4a4c89911782331c5db4991864a29ec51f8b548fdf124c3458343196226445b98b9f15422b6c5c187df114644bc53a8a7314ee163c2c68eef1df633bc7b5913f173a331c3068b970f4a36046c7880b0fde152c629499199621a2c4c88cd319ee0f1c72388d92319391e5bb8b810fbe16245bf947924463a743c08f71259d33de5c08343166633dc66388d916f232e49ee4cf796ee1624a3c94aa99a72644658868b068633dc66388d91072334ca044cf78b1233dca4c932b176933de9758cf6932332c43458b7117221f7c4518a7319de26445c887df114629d477d8eef0686331c3068b890f4a52b43928d8119761e1c1e28e8e932326445c74cb18d761ae46588e4716e64a34a5a88d306862ccc9fc82411bf207929fccb7f28f21ea4881ce352127364443d4e478d721aec65894b51c5b234c35d86b910de20d434583431c5a37e484982410ffe391a120c60d198e234c437883508962304180848309020f1461884290012090429b93f91fdb18cc7848bf49c5b0c9446988351c5a2e545ce88d126e62cdc201844b01ca3d0c1ab88c114ce073c18089892206120a716c32511a620d42c494b11c5a2304590899f13d2469c1d78feca96316241928403133e20744f4898f234e041ca4c8b3b23a20a843998b509963234c437883516e2525c192844b11821f5418094b1198e18346fc8b890f4a32c4a5bc1e5296b0f1c2fb8fb09963120c2408395078a0ff46588b4aa9630c9456b8a9d1706234c5c784030c521ea46df82a714ce29a47778945145e33f470b89b30dce1c8c8998b88a95738cc4ed8ca719b2290441c83af1af2469c1918de6a94338d45a254998b124d2aa4bc0170036525a804c5f7009a1e1c85186c303960704804549780322922a1fc53d0b09485e2c984cf1de5124e0328bbf0e0e485c0328493177250fca4ac86b14c950fe0328b7d064a2e6c5c6858914822984a1f5483863e08cc592543f86865012249d21700ca50fc46d8492a8e328bc4a1543f8e3a23cca1e508d89fa423427f521780ca2efc3838065171a485c5be535781ce193c2da521797622e6c2c48bbf16462ad49a58bc51dae28544ed90cd14464d34a548bb92626)) (q (ReplayFast.packedGroup 6 0x270e41a8449075e270a226c8d310de1aec226817aa6fb096c1d9937ca8234ac425092cca6c74d8c564540d8f4a1cfca2a5409a43a20dc43980b728121aec9105409816e21cc90e883711a6110c9108ddf0d723b42771c3c11dc5187e38c833f003251343fc861ea7f71fe404884d91e9d4f7622a8cf8a77f1fdc26e8768a657098c3b640b7a43a02dc38c8717105e21cc41b843d075e51840c881711d613ca61818da689df025404783411d61032679488a2816f02dc99581cd243a032404a8097100220dc19f84ee912710f4449532ba43a1dec99553858c4a144c1f5532b816e21cc90e883720e6512458c8f95265620c4a79532ba43a21cc9ee921d106e02dc99590738ad615bc3b444ef8ef6187a064d21d0ef64e1406480b7243a20dc9e89073243a21cc06480b7106e51240b781cd09b213bc758ceb107f54e1690e8837019202dc359932b96324b34a248f951b4e45b27fcc30105fa1daa7cac303060e1daa064d21d106e02dc2b780c89c13024404788010ef64c82636c77b243930265c894a1173d02de05b921d17c7237401244418fb22ef221fc87302e210fc7c040b7816e21cc220882d243a1c6438b809302e218d42b285691ca21c447c08dff0ef61db412d92fc956727f45a644418882487441b80b704c24efa52fc2ad07f127ce26e84a8888302dc439942f1d9502de43989f3016e20b4559938502e210fe6368a5e816f02dc90e8837088210fca244b19a59a023461a876a93e748743bd921d13e61c4438c8717270a19b46ff932a861b0c3440049f3a43a02dc58c883713e630242d18e8093e716941a08f94909b0114023876e816f21cc90e88931c122acc41b884d016e27cc5f18ff9277f1dec1c84ff9804237fc8088255268614ec61ec4db25f92f8e559921d106e50bc7408e3909ba2f8a4f9c09909c620dc3ba83911d1e1d0439f81fd0a7e0ac44f94ab3a43a20b438b87190e223fe205bc8931c122acc19f80b724392ace90e88931c1220dc740877b106e13649e84911866630f2426c873243a20dc7c09385109a2acc74084ef09b624429c2d21d105a1c5c38c93bf0efa4c4a426d21d109a168c41b8f811d0220c405b484d9f0221cc90e88370c5618bc0b79449109a13bca088e80909b42349fc8873106e3afc250841327a24e141f9877529761f2c42653f991b2018a9eec33f28212ace04c80970b46189c3154911906e09845598a5d071615a44884ff99c72398c02380411ff14f463b78769061620029c2c8370efa09643b740a9a70a02a29dfd21d0e321c5c41688731f0218ac9ff80471ca24bf29a6c7d91769187e439876b04be081430f9320816f1dec41b916104c229741c58801076a02da995c58514be011c02084f8a62721cc7c0862b27fe011c0208e5109f14b5e1d99060a5a32e245cb8bbd27d2436a966c76f16421da2958c5690aca1da2930c5691b8e18d40b8913f1171331e1d98cc6a43b31740a84eb390e63aca7f6cfed1685369e4398da6a41f1c1c3ce51d58a2615128e7c7130e2a024289fc7130e2a024a89acbe50976024a885c8391b41369e1a08da6a18f0e4c84ec0ab07f542367c082af05563afc048508396f22dec5c08a2116fd40267de873f0a6e01d2249c49317313fb659f8a2116793ef63a182df0e7d3e8e22188c29f4321ac44c84291a123fb279acb6916de2db45108b669d6b03941af4e97955a2b9c58d8bf29d1f150c3e84e839a722ef2449c8d9112539fe12b829a9b8f1c547d04305860a0fe26cdc4fd09f614e42c24d919d062f026b7c6351cfe18ba24fc4fb093e2cb2663c339089e366a635c89b0a8a4cf23afc6d71ade34aa318c3b320c5183611987408323010c022838e82a32104032887302a220d446984431186371c3af415182a206445cb8b9f17322104032860d296506460a88cc711a221040c880648793442c43f4191972a2e7c6638b9d17322b6c58783cb0e0e1ea478f8a6914c228bc653909d1b62512c178869d0d3626aa0a8c84100ca21cc0a8906508220eec0c888d308864ad475a847d051a4d7a0c8c15107762104032833308220644635906510e6106c21e863107e60f247494a458482350c5db8bc11de21ee47698d911cf123ee21992b082a32104032887302a223ea449c89300c523ee0c88dd11d1e51546a18241148a3e7c47d864d10f6299c5308eef194e3a845b78bbd069e1c92747c84100ca183646c860d00c6301c16d93be948b06446a1884100ca2f045228bba87931e1c420806510e617dc80488630792208c7314a45979220e421e83af1a3e3a3c083824301123e8c6c04191908201940c89065045e08dc1dd833308220dc4439836700ce215247dc64d1da63124708419190820194439819102a320d4469844302a2230c3afce970d722c841d78e908323331c420806511f606445c38b910d2e2afc121843d0ebd23ee5d78bc317823bc447d4191998e21040328fbd176a0ce46638bb3108201944398839087a0ebc68f838b020e090c7c8868b190e064476585a3148a40441fe8dbf1e6a508a7c8cf911a553ef67de8b6f17921ea4326887b00ce299c5a2902d989238d27dec5890fb21a5c4518a7514e6312466e8cef137207d42ec84cf2062346c34b85890e3a2db463783271c8e019c5a14f71846a505a6e3c8731b8d09061208b8a994b1aec6524f2180e2) (ReplayFast.packedGroup 6 0x172493685ed02220b4a308c6690922225444c94e505c21f3a067c6bb0d72033c31b866929f2184432e801d01ea515a92ed45524b9515e41e845926d251d232ec0cf0cd20c3c3089455263e18dc437865d095612e46ab8091066a08ac1b98395108a294492ecd5919de21eca14465d819e19a4172861128aa4c7c15b860f0c6e1a2c2ce886f24d219744218a5114ae29646ac8cef1ed6306c508887b29aa4f6c9f58ab917662d0ca1487d7233a1b4ca6f880d03aa09a4600465d9076423ca7b925d1065184606786690d7218dc35d868b0cba007400f80170c2216a4613883b28aa116419e826307160e541d594568cbb033c33486370d761ae432e94f994263e34628465d819e19a43e5860f0c6e1a2c2ce85a9061e197425c80230122309c706c83b211e383232ec6370d1616a432e8d41184e20ec8478aed84c62bb2a3fc83b28fd19762d4883d08b20eb432e809129ee309ea2a884314a233bc43d8b7f16da0c9461354f7a11e3d4aa78ca5718363c62a2bc84714a233bc43d8ffc861f21bc22a9456819f1aec35c868b0b3a16a4437830f019e3f7c8e8801700324dcc9468a13135e00dc3d38701108629445278a591ab228ac66c8a110e4612ac49094df096626cc4df926d29ce14043d0879b1c2e0a9c3ed8cfd09aa176277ac7011dea3b5a067c86f019e53c49e6902501963652a79d3f51faa4c42a78c59d019e52bca76d0171b2953a62509088a9bf14ac29286cea8ff1dfc12c93fb0e321daa9c9c39508960e329c2cb7f1dae2db2840c7011775309e6e8884314a2267c5d98b9d28fe16542bc8c269d87537c5e04bf589ea13dc0268788819f0c3c2ce886f17ea3b0c2559025019e35949878ec98dfa3b246e84ef390764e32761c01f003a1674437926d018e030c779871b1d853bce41d9182984f5154421930f14a229640168cef133e284424693db096626cc4db8c271e3e36fc7608653120e10142048b5c984f4fac5798bbb27262db25fac30f0d7616744378c27095612e46ab90250122172c8408bf509c23f8c103889b1ba24c3a613c6b91496161418781810b3a21bc2e4926d0bda539c63b90170a2e1284613873314ab1e249044a4b80e2130c570430f8d761ae476886bb0d7221bc22a8a4b06660c3c914944d07e60aac779430f8b3a0ccc187945514aa1154345886f0bf6130c9e693851ba2210c5288a5914224f6c5f484110c4a0fcc2a2829f0ae628aca3f85550f3a1f5c5db547f97822eec3eb8a06a70b4864847c7170e320242525c83d14961674437908f28fe21bc35c86bb2686513404884b91ba20c3ca2a84550b3a2b840b488430c660fac5288501053e28ac3d0508f90de292c261807300e21674a3f908e95c316742e48ae124d9292e22a86bb0d7221bc41d8c4d270a292c28b934329d1292e0398a4b10a202441a081711b4e0c14a71c3031f994e162ce84b909b21c5c3b984a906064e12187ca5508aa21bc1878e67113622bc99e841f0842130c84794e324de00741a08da727be4e5a52ac4550b3a1f2c7f194ed295e0ccc3b28a55092202aca77c303115e0e4aa76c4550d761ae443794e329ca145c99e94e9a566513404854e58b3a130c29b891d0c65538e00f84b9211e247424d54df96d22dec95d8bb6a9b71674317811124d9535643d8bc0a9a7243c73a52178e12485a768c83d1da153461d3838c9c2b17a470a4af990de1674334862b19ca05a457c89ff08a61d94311811124dd533e7878bf8a99b38ac5db4af987da2be444d54c986723f341f354c5907a3082a60c843183e3a92a5fc83d0725513619f8019055e51341f954bb877a4c22a5ccb6908062f026b2c8cf1ac952de5dd8b6d16022d62a59c71125623ebc39f8f21201152c638b8719011d33e62258cf8a9572a4c5dd4ec19d822ddaa50c5371135281e3d38a0710850f861f08bc4a93303d4910461188aa18440485457a63e199c30982ab07d54efe41d8717277d13ae43793dd107627fc22983390fee13ac7685453942625446288e771875371e2ce87111b8e1cfc7de8833254e3afc1a0884c94a7076c529443f8b3a10fca2984b90082011c6cd54538b3a172433381530b0a136427a531b9f72145c6b780711e354a2612c876c8c230d0430852218666514420c82d107f13d3e2508f4ea3071164a6d4ff586721842610c33b18413f7e35c86bb00353d9e00b801b00813c463eb8ff49deb085c67e4bd38b3a3bd21f4c5ef0b3a49ac07d83c107d217bc1e08bd30046218a77ad4e70b95377e2f58ce298ef16742e794e701fe129c788444d9fbe5172169d04f07ed060646982d3030221bc35c8d70830321bc46982d30e6e11340c0801728a51cde2258dde85a71cdc16988d3106a3bd454fc78118ed1cde22688d3106a167443794570d72488439b42d3889a234c41a859d10de20cc7b3801d067e0b4c00c86b90e6f22fc2b48f6885a720d4469844d1ece21bc2ce8833067e460c19a801d0302112c16988c106021cdc54f80fe9ecf21bc41a859d1066234ca4c80cf1ece1ae486188bf0cce4a227b3c59d106a234c226949910de20cc06783412306031c00f8181002e35bc22586b111820c0439bcc770b3a3d9c39b931a9ecf173c2e68a9b1ecd526622688350b3a21bca2b86b9012614549108f68a8af0604a29c44d11a620d443791df08920ebc460901728ad))) (q (q (ReplayFast.packedGroup 6 0x9ae06780c70302167443785ed0b9a09ac1878dc30ffe15b42b18bf4861f031c4378455107a370c19c830b026909ae2f68667263e1674437883b26a21fdc2c2826b08ae05bc31a8d6f09423f041f5934303b6050c167847a85a71e6c61c8dbe84d74f7462080191ece13da067c59d10de031c31781690c563e04570862313fd031e0c0859d10de033c063826b05a64c7c33382371a8a48fc98a42d3898e06042ce886f061d09ae0c080c705a62df47db82e517622bbc55a80cf0d1616745b5832507c218dc98f8669056e2f14a02840314ce262477d826b1682478c248835684d7131c2f693a50b9a2efc06a80ef0fae0f241af93151f7a1e146c2826b16ad0f860c084c70d721674437926d29ce14041f0801f0a2e14dc6b28125178a50145df87a914d228bc70b43e190de1ae4a5483e085a7060406380cf098e167443782d30c1e0c3e9e693151a890b4e169830e818f033c2ce886f018e18dc98f86670cd2155411b8d45247e1c4c38a8e3d148d183e3098667263e21bc19992212932106418285c512391556063931f056e183c3348637019e1aec35c868b1176292c4c5801705ca210c5288a5919de284478f8ab915e62ecc2aa8b4293171aec35c859d10de262c6288ccd211630743d4839b14c5262e26391cf1f7a1ddc4c54a4b818e19a430786670c6e033c263859d10de17b49d285cd01de24744c5c84314a2295c6778c1b1e3e2f0478c84cd052e5314048491d8d761ae47ef801902a522ee06382d388a63fd2063c0cf098e16745e785ed018e4f34a7642038e224862063c0cf098e49b406a859d179e17b435c886f022218cc101820705a60c3c1f080c70186112c41e83932726090c4238a57183646745e08b6916f61ea41f748afa9722dea1f0c59d098e49b45e785ed022218cc5708a4b18ee01bc79085171b2e1d14010878504710c3e067886f0b3a131c9368bcf0bda044431982d30d761ae422a830f0682030c6988d22861f131c936859d179e17b40888a4b23250b4e35d86b91fbe005c5258516840f20ec3bb94b2840752a4067c181019e2ee438083e1095624741f09187098612e425582d30302033c5dc8fb70d761ae42ce886f295e40944f5830f1aae2f4c27088b3178a081c5df907704063a2c3eb8d59115e22ec1fe8a3509020c4479d42078ff2081ca2b48b3a7ea3f8c3e78fa729e50f861698181019e3edc1728bb917622bbc55a868b24d22d041f08637263e19a415b8bc51c5629ac50885558d9e1b4c248c1d503a6476a1f0c2d324d2033c0c08bb90f4e3edc1728bb116462ad42ce886f279a172493683e1177e1f5c2aa8b7d29ce140472894e91c2e29545178a2b04ce29a451a9195101a12445e28e71073e3002248c1811f6e124445988af26d115560c08bbf0fae49a49e6901710ca2ee43d387011f6e2c8c43785fb08aa0ccc4c58bc50f96155451a880b0ae62bb41fd83f30c4a15149144aed85560abc03a91d51475262e19981811f6e11543b294ef09210f8641d87f9262e2bb2169c181019e2ee438082d309560f8448ec6370cd24b1a1f0c2d3230e130c25c84ab0302033c5dc8b6b0f4e1c045cd8bb115de2ad42fd830f16fa0c941f08bbf0e46474c3eb8963142a35642ca859309a230dc51a8e17241e4654909850c87c3060406782d3095612e4261918710de40941878b7d02aa2dac5dc8fb70ff224745e2940507c2299c53084331dde265c4fe93c116ae0a7c912491d83023edc3fc898b09c213b4995430f97721aec35c886f256628eca2683fd267a3a2c5e242d38302033c5dc8b6b17623edc2d482d30c6e19a45e28e2b14ce29a45308eef1df63dac4fe8b57061e2df448e861188b21fe43bf883b04b21dac4179270861f06041878fb685a706040678bb916d62ec47db85a905a62df46b28bc5280a299c5348a611dde3bec7b589fd16ae24743fc8610923b100c5dc87a70e022e6c5778ab5177e3a2c39287d7024239bc2598ef5136518460c08fb7107651fc3bf82590ed620bc93680c308b20e4a169c0cf05a606045e2818110de2ee43d38fb708aa18442ce833920862b82308c7011b4e4acc1a08171053e14041fa87a107fa28bca6b42d383023edc22a859d10de5174308926f123a17b445786330936342444d904f1b4e0d040619396819f1aec35c81810b5221bc2fd80cf0faa22c430882d323a2284c5039453293a15dc537c6e7188648e2169c86f019e22c430888b70d761ae42ce87f905a629bc25584b90986461c101863306d318dc92e8de084073c2404883351066080c1b49229289929be16980cf0ff23744172886f11621844a2a87d50d1616a4934884314a2295c52c8cef1ed6306c50893db14de18dca6a887b24ba53c43a88bb3173a2eec5a188f10da6134488d4a6f85a6060443780cf11621fe435d886524d2079418088bd0b3a49b453794e71ca253a452a83b709050b4e06787f910de22c445e87d505a6184434585a90bf63fd476142d3819e0c1c3fc886f1162184445e87d50d1616a42fd82d31b4e3b0a169c0cf0ff221bc45886110faa1aec35c868b0b5217ec16984b909860244761934328990b4e06787f910de22c430887d50d1616a42fd82d31d8737446138843261e294452b852b19de306c761874d091212cc4d989c70cba154491c465d945651543cd42d3819e0c1c43788bd0b3a) (ReplayFast.packedGroup 6 0x5c42e1462397662eb45a88f1f1b7e3b3c4fe8e69293518861e580c7234221bc41d844b0d761ae43458b8d153a2c2c5c389e7171e2d2c4218a511a9a35646778fd91e3e36fc32883fd289a18845c487110eee3e546d393fa8c433b3c4fe8f12823f06a408f8afc8c2720f48cd460f96ca3b5c5bb4381870253322e1d45f211e02443b984a9060618941fd45658e024c922aac5890bb514ce46884eb9e3e2e72253ce8d17dd10664218a5110761c0420c899e84bf1c44814877704be4b34a2f84d9276512864f48a230942469a24dc49b233912960838baf28461c1c4cf8243064652fa250d19d020e126e121883d1e1912462c48e4d095e39a45d78c2b18e6334c5038bed0af510fe3808ed688330c8c8c143e18efe4a221e4cbad16ca27f45a84369980e184c24d430f90621884616945e84bb266c5c3424584b64c8a115c2b107cd08a618183f2840f20f422c825d06760e4a0c0c009262105b65dd8d8d1781033e3c28228818f167443780c70cbe1ac42f2862b019e3ebc2c0943a819f1cec063c1810b3a21bc06380cf02da081c18784ab098e130c1228bb91ba208ac5df87a7178a1f5c50c90770c6e285499f862a861f06040678207176205b406385a90bf60c3c5df87d7107a10641f08bb90c6e19a43d38bc5079215dc87e430f82da219406780c70b3a21bc41d8331087e20ca103c207098e031c067816d048a21bc261822b09560da46e894550b3a18ac280884314a2356451594c2848b21bc2ce883b1b860cc431188330c5619ac21f422b9aae16743348ce50c56280c459420782da033c063859d10de21941878207107a370c1988833087e08ac1228e4b0cce3da42539026887f21bc6e1883d0b3a33e43fb87170ec635bc98d8393038a532a103c8650b3a21bc10383d1083220848048fbd263e18aa20cc3d110ca167443786c107c24c7c33382371f7a1d1c3898009299d0f862ce886f0c5e0b8c56242079076081c3bb87110d823d4c690884c845706041879455019e05b493480c70b3a21bc315862f279a2b1493685011ca2025c1718825108629446778a2b083236fc1fe822b1e962952115c3b707c20dbc113822a8833385c5e043e19eae1dc2187c16d019e031c2ce886f0cd233946dc830f107a0b8a187c86f0b3a19a49e68db9107652c4198938c82db0c3c26380cf018e1674437816d107a370c1228e4b0c463da20b6c3e10cd60c3c26184b9019e031c2ce886f19f2370c3fb89611ade4c6c9c8816d14ba2fe21f0c30f018e1674437862b0c46370a187c0c710de0c3c1128667263e033c1ab83d11f7a1c542ce8713105e20846e190271f7211241c992b724c90d5e3bb87111f790c3e06781810b5217ec1ab86370cd251541878bb916d62f145be9405080629a451783e1177e1f5c70b8f110a920f221f0c181061e2ee45b583570cd2033ca028a671dde27f45ab8a69145e1c04a2a80c70b3a21bc3a48cf91b86029c3ea87f70f362544280845b1f7200ba187c3570cd218dc06780c70b5221bc2fd83e1061e37446138843261e294432e92e518861b9a1f0c0c710de16741f086350a020d5c33486371b861f546f0945519de28ac43d94aa87c321bc0638cf907c205b400b87f71b850f861ab861b018e20ec067859d10de3da4a5888331ea61d6a1abc0c710de0892187c7d51b850b8e72581c511910a1e1e18dd2845701c4289808f02e508962ce90e329b5033e06380cf044a131c432822b07c109ae11791b8845719a41668e66844b033c19980c7030216744378ec9044a2ee411584ab04d62f141438637143108ae0c0822517721e9c5d88b23156a21bc2ce80cf06663b241a183cb018e16a42fd843f178a0c3c5df87d7056628d4406880b232a15dc1e486370ca618ac28082d305861032112c86f0b3a033c1998ec9018e089425c84c305c65154143931f0b8e4884a288171041e08ac76389f6850f130c91483330b3a21bc9ff82870a650b8e06780c704d7167433494af15f10896067886f044a4c7c33382e304d605c4a4c42e386661064143c2ad23b909ae43780cf0666089498f8419050e09ac31b81810922031c1ab926929f22f940498821094a4d442b1827d14a90a1e22a948e844b12443e58181018e033c1ab926906661674437862b0c5e4f34728816f1086294451584a100e6106427586272882409c28b82ad04564d442b2922d05c6208452a8287044913ae437908d252912862ce886f0c5e05bc315850124da4f34a2a87710a221284208944c89433afc70b89fa8923031c067843fa4d22be21abc3330b3a21bc41d93dd24321c6438b835726a232943fb8757142631447c7931286af16743348e670c564f3429b9440819f031c43780cf098e0d5c33483e187c2131c2ce886f107a370c19c8453106649843ff8c87239d0f86263886f10761ddc6e343c98e023c7c50c8a69145e29bc61d43578b3a18bc7c0816915c10c3e0c08bc50b3a21bc41d93dd26a21f543fb895102de18bc31a86370a023c7c61c8c3a84d721bc22b816f23f1033e06786690f964c7c063859d10de09ac25c85c300460c3c41e833908a620cc461871b04120ab4a64430f8b3a21bc41d93dd26a2188c3fb8635146210fa135c0cf0cce4c7c063859d10de09ac187883d1b860ce422982451c9620cc9a1811b25920f9c1c992b7055a0992187c0c709d5)) (q (ReplayFast.packedGroup 6 0xa8c1ff815f07c518464238a51196a02e452c8a11236e23d4471894b1c5a4a1a159c86f00b220ec063822101622e1c5c784491b861fdca4b82b316be0e8c198937509360e2c60c804f0eba1d9c7cc8e391cc613e2159c0c710de1ea43088b71064a2c54159839b07322e2459a8505169518463a483cb0c2244549a742b38faa21bc380884314a20acc2c3899e8c232b5c5858a9d1076110c4f388c916961f543fb87a9292e06949d1460f8f52201a2e1c71915911596437816f08ae0fd22aac82f06760cf489a4533846a0ef41b7449b8662126a282c83b130e096c252938f1881129612d93ae8937045ca684455807e00ec8bd8ada887f00fc01d934515b50f869b9928d142633342c4843e83d31c6412a83908163031c0f480b1243907a60f48b9b018e07a4110825e83d30b9406385fb044202c40f48bbf00ca11541c0cbc5171a2ec45918aef07c2500481887a90d2a1a645348919145e273c91c8e1683d321bc0638059044202c41c081e90bf60b0c24d871d05ca026473e87d5196e12842c4884314a203865158cef0e0e40c43d490d51b7e03845bb44a1964e2ae45798bb31086295c2528f6b18361a5474284a08937129c5338d4d283912467178b3e83d314140588381018e08844218a5119de364451585891ba251544cf81e91b7e21eca3c93e70fae0f4c61f41e985ca07a45d943818bf6088405884550a0a0e0438e858905ca210c5288cef094e12444218a5119de129c2c48843149e336452b8c1b0e0e31cc3eb8e85093512465158cef10de2ecc3d48c2b0922483c86a83fd053e0c8c1f9449b8b12210c5278cd91372294465a8d1b14ae306c7b582f70942126c2ee44919b7e2eca1c0c2e5108629446778381092207a64218a51196a346c52b8c1b19de1f5c8ce903103d22eea1c0c3811781141611080b1018e17ec161cb87171e2e2c5858a9d10861ea43eb8a5114ae33bc5158f6b18363c7c6df8e17101a202c74286510ca60b0c2a48ecc844301646f941e99086295c7b582f714a232d46ac8ecf0f4e39a40f4880d04d20b0418c8c0112fa02e44aa822089431a6448c8bdf137a465c6ea86c9058a459a248c843149e336452b8c1b14a228ac6ac8dd109222eb21b4ce51275902c602c886f19f10166063868b0d721aec05894971fbe4dcc00b91d1003201042c4804700b248741b48c51283e3c7c6198a6b095628443bd84a086d31aec35c80b100323f7c00b804700b2031c90e883506d2284ca04928d292e4dcc2c48a8f233233349f782c886d31dd438892cc80b31aec35c80b100323f7c00b91d1018e525c7db836918a23b4441e928d1fe611246668a8900b1128689e84f886d302c435c86bb06d200647ef8017008e010477b808b018e52a4224803128fa1e241d685f91b350da60588fb7018e1ae435d80191fbe005c41d836918a2507c00b8019008e022c7c68c5f14250da67ef86bb0d72005c045883b1f6e3bdc9b980c7292e3b449468ff3295200c46668a1305920e641928564861f00ec4f1411f8c9a16245288a4f14b2353465a8cd914223f6476990db234e26e436786d30a96047a058c0c710de02c490e88d30e6d02c6225868b018e02c41878bbf00ca0da41f0cbc5171a2e6c5d8903119de1282187c0c7061e2e0c5ca80b117320b942fd91a91086294452b8d5919de28ac7b58c1b0a664674a548b9727ae1e9c7678a07095e20349078269057615dc47f8cd2861f02c422582e50d160c3c1f084a59086294452b8a4f19de306c66c91a70936129438384a7975e40c45e044a5820e33bc2c48d95270a40c4307449b820e33bc2c484a52062126c5e043e18d160b94058830f1086293c66c91a7020e0da4a5488cf08961aec35c886f107a184c56e8b2106020e244ca8df908ee3e84004848086d3233c225841706d2419a187c0c70bf62a745858b8728722e2c3eb84a709a2133c18794a9171e210c3d48a5114ae35346778a2b1ed63f6478f8dbf0f363cec32882c31d990c3e3eb8b8910861e9c7678a5114ae35647b58c1b1c9a20348ce88f1058209a44dd83188163031c8d080b11736097e7c585328163031c8d0883b0d761ae4345825f061e2bbc5918bb128022f143d4864d10f6299c5358eef189233745088ed329be1b3c3698577030602c41f080af0c222d5c20c8bb90e2214149664419895e175492b43e18ff220ec70693fa81632c8c5778ab50e921dfc3bb8b571772495c257821b0baa392405889bf09aa1552187c25f10861fe434580c714a2293c6778cd9234e436c08384cd07c24cac2c491a11076112c3bb9455061e21ec20c93e6861f337c7fe425fa3420c3c0638b8d170e2dc45c788430f52031c5858a9d0ff220ec35d86b90d1621bc5288a4f1a9a35646778cd91fb20e7c78f92cb0ca22d7c483825f136e2e24a058e4c861f031c8d087f910de20ec22586bb0d721a2c18786210c462ec4a008bc50f52193443d8a6714d63bbc6248cdd14223b4ca6f86d301aa060c2e1861f27f60d040b8917101a5170e2558b2315de1dfc3bb8b57177227f492b84af16d6083c2ea85c310a202bc8b64623908618848d087f910de20ec225868b149e296466c8a1121b64f6c266885d0c464fec794876c8c471a2c5278cd921b613341f08a51196a346c6778d5907961ddc3e594550046170c7fe8e790c45170e42e833317d2) (q (ReplayFast.packedGroup 6 0x4dc1e180fb263a1734756853f295d201e4288807174e2e6c8a8868d18fe1a12403c84314a2293c6778cd9100e24fc5ce87b913c924fe4218a591422293c66c8a51196a4d1434284cd175207e47e190010db12476120943d0926429c42188f39d3e469a034c05900d123c6120943d268a124a468c89b104e20a425448b390a222cc4218a51149e32d466c875b17061a145c2475b90ba1d6c2da48b3971a2e9c5cd86851e7a414a42ec58b0b122e4a428cbb117662eb43aac1f91f1911d61138335084e4f921c1c117026e0f0c02683830eaa214477b84d7022a11d2428c3c3009a21721c1c1370786013407680f7026621449ef838309f6135c77b885d863a39fa428c02108e90e0e9ef84b7265a01d418f8382822704dc1e1804d0efe46fc45d81131dee136c3aa84fd09f603ec9ef85630976127c6bd41138efe0f0c02691bf026e044c0e481db011e414426c80f709fa13ec29c8789a65a119e7118074826f0f0c02685f70be604dc2f687890efe46fc233885d012e22cc1fe842710a24cb242ec04d07861e243bf88bb026e0e1c77b84db10ba4cb4709837705021dbc4178eac90bb1e243bf804d10ba21ba45dc259063a0a6a428c1070226023c9b284d90a62168c42848b3826e1e243bf8387078601348df813b06ee1d5c77b81130392023c9b2847b09b20a043b7486f89b621962be84f890bb1e243bf83c3009a46fc25b92ae88cf119c2628de290a321744288843178921460fc885114ce33744038f8d174e2e6c3428bb0900f2e8c5d68685172d1e263c483c30bee17cc09b85ed027601344fc880710ca233c1bb820f00b2041c224847b051a21bc0fc82b3174e2efc5dc8b9b176234e4954868490df2f145c78b9d17662ea442186278c721a343134865889211fa403c78900b204dc4fc85ed0be617dc08383fd084e201c107885d108650745c68ba7178a2ee469c8bdb253121765288a4f19de33644288b9d17661a145d4485183f221fa403c13728691e261e1813713f217b42f985f7020e1e241bb83fd084e09046a1943d108629445278cef19b249d40444789820e17dc2f981370bda083c11a93c9092609046a1943d108629445278d5919b202240fa8e8317851d6e0fc863917510e0e14d838308f51d5e04c8095063a0a6c046847a8eab0f0c026905109fa13ec0ef85390e774cb49d880748927124c5cf44758086089c1298298870f0f0c02688211046209414883731d5a089c1c3829b063a11c40a481171dee045402184d70a610e1e1e1804d08ea0e1c0a44475878620941b9820f052237c4410930903c611d451f8387206620fc41e943d1a8609049f5864d05650df6255837c8e3713645eb46c189b214c235dc82b104e1ae67f3825b16511ac61cd832901ae0d7234acd5924ae085c3d98cef0e0238ac730852f0696102c4cf89070b2e322a32ec7111dd9189e5288a4f14b232d466c8a1111ea00d436784ab24c518963c085eb260d188e2c58baa8c43109c46c88968c3f0ecc92a921c8c231e1c1df87548c1f0ccc1b8922d01fa0b7c03a456d96ea4b2c5b1456596fa0fbc5b5455590d6355a279c8db0cc613ca282c7110ef20ef498488252599129e2f88c7a89430b6c1708480883308dc3a043e392e60aa21c0c7a91cd2106483a42c3946a205202cc0590d6223ca12fc83d1f4508862bd880a82bf0c5448741479db63f3c40540658f7e497a02cc06510de01648ef413da8f60dea070cb8f1f1a2e22063cca1108502c65bc8b7f28f23e32053c39f25ce46aa032c0c701620164437822101c22ec45c68b9b178a193409e806516fa1d2441d9401206212ac5338eef1b861fdc4a883e316d650dc5a08fc9075a20bc19d93890eba029c12d89fd21922ee209ec0e10442031c2fd8443027a2efc5e28b9b171a2ec4a0083810f5240c40428a69145e214c307413d90de016422180b11076232446187f70ac9038606382210162016443785fb02be20f422488c90faa1ffc72585690ada158c12f82c3094e16241e8813d028e210c063805910de17ec1618589089220f446487d514a2295c60d80e10e3a17ec063805910de0b0c0588449107a23243ff87d51b0a12842aa82430fda382c5ac41479ba21844421824314a2267c191838b07260eb47dc85a5023504f612f85fb058616245e08ef129d60acc25584f509f215542fc8147027a0e32253c15f00b221bc224883d1192392c1108c870a0a031c2fd82c3094e210c43780591192090c3ea8d10894f3e2c25346119ba2210c5288a5719de306c3a784a68a0b0ce4224883d20323a42159d455118d057e02c886f1b861fdc0af82b30c2214121f1c86f1b861fdc224883b018e0f8a308c64d1c791416058805910de4b742b284491076031c5ca91d10b1214141d18cdf0936070c60c862f1f3218dc7c68bac8a0b1ea45bb946716ca2ffc2018b15175a2b641cc8b3b0a0a2d422b2c5651da1057e159886f00b220ec0638221016217ec5ce8bb308924b746e187f718a206942b28b7f02be2db41f1c3a306624dd424d838b0bf2013c3ae87671b35057e2c48af315722c9c19283e30e3a057c1cd8399168614145ac415f864a1624423932514a21c343878cb51ab6260c30880b90c96057c06f85b706b60ffc8924565889220ec437833902de159475882611f990f8e840911c82bf238c4748e49127e) (ReplayFast.packedGroup 6 0x1d2273c63f188913868a88b8c896f07e45d48bb30c722e3a20fc86d112e225420f8dfa893f0c9c387899e88eb20dc3be885e88cb130c2e843878efa4df21c1c83913210a3695885168513072c35f4285923227142c491a70bb2278c00584d484a32e4475485b682930a6c14c831f047d05163888d7b130e111c61a414189b212ec27c411380ea0b347f84089971a454442e85b4808b044c9b88755070617b40898045084e022427684e7028209f403a4141884e0f0c0a08df11ef62abc19b8a8f029214d4a5041418e6603b423a8a8f0282109c1e18144829320bc41884a8828b1194146828508f633142238821104634cc00d4089808a109c3aa83830bda044c1e1804d01120c7c18e8075029203b423a8a8f011a0cc40a28281088e0e220a4c42702260f0c0268df1202a3dec19b81db011a2a3a044c04527921d54592823100ea0f0c026829b008a109c1c180ed028243443ab8531011901161c185f70bda17cc08983c3011203544fc9015039e011419b814904a20dc2022c1130786022406a9015039e27e41c185ed0bee17cc022814980d221440a4884314a229646778a1105120df65c78b9d175218e46e7428983f21b4c71590ee829321445c68ba7178a2ee45cd87b922a21a344829006808b044c1e1808901aa40540ed87550e7601344fc83830bee05241078227008a0a6c18e808d148e28ec4fd89f701261cbc606408d896e0df400d404582260f0c04480d5202a076c3aa873b009a011425b8289011a0df626b88648513044c04480d5070e337a128c08901aa0e1c08983c3202a118466f414982260f0c80a837708e22c92044c1130786013412881cf029203b404482350f0a333c14c833126da0112044c251070617b42fb85f306fa0904a1e84931a8616244218a4514a2295c5278cb51836329c66c85b50c9a1b2c5dd8bc925d602241448d8086fb044c6ca4251870617b42f985f704a213341be89f909fa0164120943d0926350c421858914a2293c65a8cd90b6a436c326941486fb0e0c12884e509c2139c26685ed0be617dc1e1804d01da0504282837d093e089c1b5804709ae006c27e805911be111c23f45318502175a24fc5f70bda17cc1e1804d0532090c27e8059287a124c4218a4514ae293c60d8cd91b164b421bec235199e1d0c772804684a31d54361825106fa03b424f87851239127e1c1837d028217b42f985f70226013424f8531164a36541b588df1d110df63aa86c304a20e0c2f685f30bee0f0c02689f90e76127c2be837d09f11d5608983c301ee077c80a46c382260f0c36187850662111c95b93088d87044c02683c303b605241c185ed0be617dc24f8531164a0dac2ebc44714a514c624f831109fa0164120943d0926350c4218589148a294452b8015196a3dac25585b509f219342b992eb1025094608982510e66005a24fc06909f9094602683c3070617dc128849f00b201a4282808b19b63d42282c113009a0f0c0a4831d0eae0dac592449f870617b42f985f7093e1e1427e449f87860e0c2f685f30bee044c27e8235164a1ccc232845f28f9094602683c304a20e0c2f685f30bee05044fc873b093e13f642888d1108629444598cb50eb642e224fc5f30d7e17b42fb804d00b201a47a8836929b2517c25b8ab723590e0e08983c3009a053c6eb828701aa03ec0e787890706127c28284fd02a201a46cd4505893e0e0c089828703b601341e1814f01f61dfc28288bb00362cb227ecd9b0f0a1e1c2eb449f82260a1c02683c3029e03b41c181db04a2201c023438389fa1b0c3c4804d0786044c0a780ed01f6035414383831bae1d5402c815100d2127c18f80750afa144427f84ab0a7e13148d6943d0482161c00a449f89fa044c0268dd70786053c07d815100d203b41c1829b164a07f40228235046250bc26b849f0a6201d227ec383009a1dfc26d84fd0afa01d4118831f16491d56885878902260a1c0e7804d0786053c07680fb01aa375c3aa85d7123b44fc19894ba8eab1e142ebc75510a223444218a51149e22cc65a8cd90eb62e0c5c285d7006923465c68ba7173645443ad868d1bc91b0e3c48113050e073c02683c3029e03ec06a8dd70d161b0c851856b0ac21e143bf878700d213dc25588511166210ca0e8b8d178a2ee48a894209167294452c8cb514221d6c36981f9171d1b0e0268113050e076c6eb86be84a3089c12880188d7f1afc02c86c28f1301341e18113029e03b407d838308ea2a3c14381db0f12135c403c73300351e2602683c30226053c07680fb070611d454784271bae1e2449e80748f1312dc27b857d1ca250fc29d88d0870b150c3404383878603dc09bc1df20a104ce8ce8bbe8227044c1c1878700d21e1409b83c3009a045c08a8331127e201c06a80f702660e144598789129612ac48e8241287a217400a47898b02160c77b84450f11252e02683c3026e0e0c08a8331127e201c07b8133070a22cc3c387850226041c27b84cd11e22476905883d08921ad46cc4385884e11d423293df04620a3403a847b096e0e149bb84d720bd22ce403813301ee0354198893f022a044c1c1878700d21e1409b81070786013448e88b3107a11242b9855928e636643c484b709ae13da403c331127e044c1c1878700d21e1409b81070786013482893c9039e078c3aac807171e2e243aa8b8c927f))))) (q (q (q (ReplayFast.packedGroup 6 0x1b49bd8843149e329c634823d12a201b49bd8843149e329c695806d26f622840358037836e0f2c00d8019002e275c01b8439135a021c354937280d708f44a88041059201b49bd884314ae306c3cc843301fe26dc00c801b002e01ac5248a51196a26bc01b8ef701164f54124874f102e1c249248ae511d2333490a80df236e42142db40ff8032006c00b806b149208f44a88041059201b49bd8843149e329c52b8c1b1a0e294467789d7135e3bdc0458189199a0e64773852d079603fc4f188a3036e26a412482eb0e9e09dc40b8ae50432422c483865520d126a64d4843893c708f44a8806d26f6210c5278ca70032006c00b806b149203fc66c89d7006e1fcc3fa88a1120606cc8d393728a5b33340209488831308f44a8806d26f6210c5278ca718d2006c00c801702e710cc92440ff80da31a49bd406b81fe08f44a88041059201b49bd8843149e33646538a571836294400d8019002e275c4d780371dee022c0c4852d26e601ac0b9843d15ca49248459215199a4b644dd899f0dfe280c50949bb90320c9c19488e9161a240c3fa874e82e714b49b9881f104a08f44a8806d26f6210c5278ca71376006c00c801713c60e8c92491d1213210cc0b988a71f0e1a2c66889ee9377006c00b801913e20104164897580da4dec3fd8ccc8a5b006c00b801900820b24036937b1dee022c7f98ccd0a5a1fec4f8452d887a3c320c4c23d12a2210c52b8c1b00da4dec9b984cf150d03fe11e89511086295c60d8a4f194e01b49bd8d2b150e174c9b9406d80b243b411e895101ae2124528806d0b224dca06bcef7011626ea036c0d70036006400b80ff13ee1bfc0c48ccd00da267a0c4c01b0032005c54740ff8032006c00b8189148e08f44a880ff1492210c5288cb510d201648768ef7003600640458017151e29945218ccd23a20eb4901908a8313006400d801701fe292402c90ed0c86294c00c801b002e03fc524805921da08f44a8884314a233bc94c8cb5252e0624321887b059626bc4eb858b1eca14b4724893b120e26dc4cc871d0796182424584b481ff03fc06bcc511da2016487693730b2201648768a530c92191c00d8017003227c411e8951108629446ad80410592275c4d780371dee022c4dd8d951486333460e83ad00da42fc62a82bf2116267c483821101ae25d2529c01b002e00644f8823d12a2210c5288cef1dee3d0c4e1cd95199903fe00d8019002e03fa4ddc39514850f8641d87790e221dba020c23d12a2210c5278ca7008247441f0937b0036006400b89bb28e50f8677b808b006101069b98ef701160104018937a808308f44a8801b0032005c0208a471386052c4218f9d149e1a841f089ee9387006400d8017113e011c04589c28083227c00c801b002e011c0458877008253644e1c77f10021db2020c785047a25444218a571ed6010418887d91e750f8600d8019002e2a3c46d84f31d6652541f08a488083006c00c80170082022c1d5829a847b270c11e8d7723a1292e8ba86a11825270e11e85f123a108f600c801b002e011c04586c70d7e08f441a89c302961dec3b7882723bd270e11e8ef701161d2401889c2847b006400b801b26f638240a587df002e006400d8e0902964dcc9bd86970d8e1d244518a751dde08f477d8a4a847b4dcc00c801b002e011c02088170b12164452489ef0bd6366c3c089f71ea208f4a2e4a4ba6e63a1434b8019002e006c77b808b114629d45398c4919ba17745258c5b10723334866899f13e20c8c21e839294971b1c9b980190036005c0238041135e00dc77b808b0dfe1c2c50987811b3617dc2f5908b1492391c62d8ccc948711241c44a3b8b2229ea27cc5831fc903fe07f8153946220a453240ff8126024404791d1098e011c02093731476209c07f86691e6219ec87687c90b0a054c34684f90bd617b43c2895121160b241ce884b0852293c44b8ca7119e36c49bd40ff947620b441384c7008e024c0208bcf0b9e17b407f858509f21cb444d93f5209d03fe0388a8f01fd28ee2638a3b00e201cc3e381130e8a1e1454782389477024c0478091098e4dcc8e8804713ae01044d7858502a613e42f585ed0eee1e144a8908b029601a4164839d21da212c52b8a4f1836336401a868518ca133c6c74a038126023c048883f02961f7c4258a4f194e280a518c5e50ce62f3a501c08f0126024474e88a323a21a8485d89ee93f7164c8c449e38036006400b9249137710cc6bc937291e723cc42345398a7214fc37b43f78bd247a21f8c3f710560fc24cdc671148526565c8864d1791262e198930892fb21a485986211fc60e124b0c0e30b69255619883bb1eba337c130885092973d54421493f81aa03ec2da8b90927b20e431847eb8a121fac3cd49298b3e13042e780090e891c7e4248c1f24ad127e5898059165503a66778cb50b164a6443d85b3059606242968e4911da018449489bd0e3e03a41a69189093d1c7e00580b50e3d127e65a8eb7093e238a48ec8711f4524168f291fa91a32f243488ba891771c64a58908f01264c82459d095179121965ca8b9d0c7a2e4a428cac901864d8a403c6bb266618bc31987898ace0a223aacb950b122e1a397cea900b2175e2eb885d17051b2e8438bc88d872e8c3d78ba88baf21747ff453584ae169a298c33f14bd141687b807489fb1eec96f44ed846e) (ReplayFast.packedGroup 6 0x2f9646e8ce897af11fc24282ff06411ade35b801686830d040474b2d8ad6072c00b4b0d87624e1a57ec8d922652be600e8ebd20ae4582576cf6d10f52b963f093f710152b861d58d1e95bb14fc2e64acd878e3302562c63917552ade46c8cb8953f235c72c497197ce4cca0f9c6ff095e00b477d858b1b021f7c4a28751114607cc5398a77133228ac7b5912705ee02fc47489710f4e32ec61f8e1d188d2a5e3ef8c96951f20e467f4a898ade392c35f4a6d9fc6225a52fc6911e4d29561fa9097032e01d2079c0f3011d294e20b8e5694931a74a694a478e2237f43a08541243528fe0cd81e48feb1fd421a88a4942718f47b6900694071c248a149f78b42167c047882d019f131c06749f3a58a4d9a33ac0fd0cea172a4f8c5a10b3e023c1178df693df1f645a249e38a7a1f3a4eec2df0475275e418901c938721ec5e449af977a2eb43488ba2935b45e455640d7808a035a450cbc71736292c5d3425980ea1a0418f942681af0edc06b833704b237c21c8c76b0722200206bc8a1084e0edc06b8d6b155e25ac2a18fe30e75035e450809102024dac06b87791fc5035e21383b712d6209c4158aaf2612035a450c77f114126a62d285a3011d228641f88a1119e109c04883b7135226b43889308935b378c25d809293533f8c97b87ce9143233c2a08537109a2284417883113e6024a450c07101220edc6f8810104b3030c9c14093905e0cd419b8e8081230edc04985050a8214dc2a188a104b2109c048836e92eb236467449519d9e2e8a12cc0930a0a150412c48a181ea16842e7484d907e4ddc9ba4091844e023c38b859f1ea5023e04780908a0b0edc84c932d0a0909666f187ca81271dfc4128337066a20bc4268831076e12e46f182590f9e0b7c0494259906220bc29b8f5281271f3c18f829504b213647a987692562200402c85188123024c048801690cf15042e7485983c617cc1434857923e47d45ef484fa8aa2a0a3b2c8db186211fa39ac05917251bae5e280c9178d183e4698c8c8a5b235439b44bf859e0c821e0c8290b92172c26180fd00e90dee2f28bce85e7007c6a042c98b163dfa122cf8718e245d211ed31f295d086622c845b048a005a0e2d31f05e50646339889882e7209443041678f0a365a0a5c86d083e0b3433c8421113104f61dd88dd10cd02de3c0898d098e189454f920d09fe1bac24a85d1105a3eca054c53f1b95022e57d8aff147e2c8a036c45b002d00de20e833300da022c05b8037015201b400e88d7029604f442a8172816f02a4036801d006e235c05b8173015202dc01b88d7029610741998f71009e01b40b380c5059a0dc4733885710b21a0429d853f09fd05ce199841d10da0fe41b3806f00e60b543408e66827b02a4036801d006e235c199841d10da2a04039806f0d0253ca05bc06d006e0ccc20e85a101ea3c3c1b8823710b23cc42e540a980da00dc46580b7038a3e0495991872799022e07a94c680db052c199841d027a399c036808b01520dc406bcfe3020102a6045806d281204f47338333083a0efc0548fe306f502a67498fe30151022e01b8333083a035c1b888590115035e09e8e670f921074036814b10da21541b383a91f51022e0a5841d06663dc4027813d1cce00dc43683712536215c427822f0e7a1cd40b98833094613ea036c13d1cce00dc20e806d059a1f1c07e860f2536216439e85d080db01b409e8e670bd61f3c01b814b0a8214f4a2e808b009e035c42b84fe831317aca2e406d827a399c20e807300d904f601b88cb02960ccc20e886d111a071454b813d1e620b444ee413d827a07fc1688173031206840c883710e26215c42792c30e7d06260b9810100ea0dc4540853f10ae48da01bc41d10da226401b818900b2071633480b6806f107443688971132150c01b8333003a064403a90cf018a47b20c8c06f03422a020c4c41d10da225c44c8543006e0ccc54b82d51e6201d409e81a103fe2a020b9c0930122023c11e414b866610741e0837101ee0dbc8d9940901da02a4168883903fe052c7498cc7056102a6199841d10da02a20a5c839066610741e0837101da03dc8d9940906de21b47398f71045e08dc16681910e2612fc39f87750612045c0ba836681ff07fc80940d786661074436836f06e22b3474980fd0153470c3b2408b8666107443683bf14da43dc1b880f501fa433c0ba8095038a0ac43b2406d8752183a023d0a31b3500de199841d10da225c44c82cd0f92065ca3d822f06cd006e3dc9006803310b444b40178116284c01b814b003601b49bd883b002e006402387110eee02a2045c06d26f6035c02082c9047a254477b884914a235644fe89c280db08f44a8806d18a2210c5288d59113e00dc0a580410592022c15a8a13107e00dc0a587112891022e11e89511086293c6538f73002e333400c801b02e501b63ec8041059208f44a88017003600645478ccd222a293c65388a30ff627c4436806d142629948e8869726e501b602082c9047a254400b801b00322a3c666911514a235644fe406ba9be16ca01bc01b002e006404589f1047a254402082c900d6291c5478ccd073221245278ca714ae306c036937b0fd21fb4873803718d1022e02082c9002e006c00c806b148e2a3c4ba406b80da4dec11e89510036006400b8843149e329c035852d1b7a4922035c23d12a2)) (q (ReplayFast.packedGroup 6 0x10a665c84714a233bc32a8f0319952fce93e8e4317e536f634e81ab0da536e63bc8da7828a49c2074ccb501d24a5a6cec8171036458a6ccc6b71185364638b871927bd1e863eb920e831f1e7c3d087dd0fb6063a6c7c829104e12ec7a94d7b812247aa6bbc22f011d058e11b84c51849034e021816301a535be2f485cb0b4203ba6b5c8cb10d248c23a8c75128b1169601485a49acb1f648d740cb80b2032a3adc5a90eb52b9637f8ae49aaf1a5c73d41c58b3a07124a5c64d12950b8e0e382e299ab301c92547eb8e0e1faa277c16b09dd2fe61988bf8847b167411e45a18b3e47a219eccd501e9040e2cf833c81eb0cec081408f81ea023a0b1c163011d05ae0b5808e81df03bc04740ed81da023a0b8c171011d0346068808e867b168404740c5818a023a081c33d011d0336066808e815f02bc047401f803e040a0bac01f02e9007600e81748237007408d4d458b1619042928f649a83035494b4d3380ce424c6044d31a78e2e2a17fc48505fe11fa4cac995176934865e492eb292534463268e3287df2e045c88b4516b62dbc1cb80e507dd34068ae8315201533fe54e8e291a3533e666780f106e12aae2c48aaa917316246944341867e0d0229cc1e31dc111c640d85b485fb10f4436841700c632cc44b4281884e25ac44b81a11d720b3416f85430fa64a9c34040c399f24cb4211883d0716365423882fd26921adc60f93750ab20a044628539104e20a47258b211172030c1b94cf9907a0e2c23e82fd06de0a049af45ab902e21ec2d587229967150c23f847d033a0b6c03a4b19884e035c44b4a8190d242cc2a1889694bf0d742db892123e1201e410882f071e082418442ff85fe4d7a08fca4f023e329c955471b8596438231ac86901f642cc1dc8fbb26063cc20c2c185031a1b4a30fc0fb2949187631e8a5e852316741e3823d07d203ec21182908b4b181c302817d09162fda2d1c44911821d743fb938928f915563bd85f489d320dc77444699b3a0d62210c42508f50cde0e68b18851b26cc4de896d121e238c0308c470d26166485042558b3a4c7c2e485cb204a130c3b8423fa246024a0f4c0930bd63232080c82f1f561552049c0930bee187a049cd1503d20f1408085a5003a024c90e877d0312096c19e9383052a02ac11f84e3100d07a61e2921d03d211a412a882f1fcd0956080921d0efa0cf49be41e99a024872080c101243a15543be88370e35040690e85550efa20dc02c808f03d209543b58801061a025408d8a5c812748743be883700b232cc1df83370aaa024c83993d109d213648df808e81270cdc0808059243a1df41df84210c5a4dac04985a30d7618d2080d21d0efa20dc02c828d150201c4080809288430cdc90e877d106e016442a80931502016490e833710aa024c2d18cf90aaa062467f861d1c723d4a049c837012610840474cffa43a1df41df85a30d7618aa67cd21d19b717c46594a8180b2144c1464337866e007466d921d19f22a04061937099f3487441b877d1daa3396231937499b70efc039823119b60cdc996941699b701bc03981010e752a6e242847d037e2a6a659c837196532361d9925483130624976921c97ab236464648bb91ae00922aac7170e32023a210c3bf17a90a362108f4f11760a32210c5691002409c04a908f2821062621081890aaa45fa210c66927f10c161fc83050561032e19c845304be23042b78e4b0ffe348c18383e707f610840658174870f20c4416838699a73fb45a24cd18f4e2eb2562cac517213336436933a998f2dd45b88b3324062d72662c509266932961c6838b194a405a65bc11b0616329600e8264994319dc6184c87973e16445d54c7fa4062cda069c0d3011d31ee3808b6698cb23040e68f6e82332e041928b6e8087046402146238c462e42054c0a91129317e438883511a63cfa4e6c553055225cc4e680870d4e4b92628c06d1185310e198838d1a4a06f451f4beb89821d1252ac54300122952597cc5116a22d1c1cd8b2f072a2fac5a68059280e2d6a5f5cb4f168e310c5a88b4d0d1a3194412882b06722d244988beb16b2376c62f4beb9886233c6f988c10ade1afc0ed8bea98cb2d445a78b4d0d1a2d1c6218ddb141a317c5ac8c7712622d2420b8c6498ef233c41e88691be63f24638cbe9118131965a7868d149a04540e791b10da6034406286370c7239945a54c5f94ce283431e86d310fe3d0c0e783fd022a2d22628cb4707362cbc1ca81e318a2236c46a8b5918862d6c1898b49022a28161fe8a04859f1a847ce4115867211ec62f806f059e0fc41f9881f10e63f249a3811502e9317e19c832126920bec1c5881f07e5314659781e3168e310c5f5c48308fe0c4462182d906421b6c9a48beb16b620f474388c097d70ff4621831316920ce420b946116b22d543ef8bea9887112421e8b5b06262d2260fc83d25ba1a2460f4c39907a11244348df30d12230435a8301002d30d60f185f30df530b643492329853109c613c8db11390e1644c8385112d29b62178a6c983f1ad400b4c1d96c2431434b805916dd026e04d8ea0983333746144c13a40a181a606c7150471301e19a8337011d2fe607b83a706e103c6078808e88331f2420c46b78d6a1ada5fac3bb1a8d2fbe4348a6483a70e5c097812d03a649020bdc17b17db2a244604be98ade1afa5f3c4ed06dd) (q (ReplayFast.packedGroup 6 0x109c23e8485037e11ac0f241cd98ba07345ea8bb520622f220e6c5a918da31743c08bbd0f4e2ed42d489e517921e1c41c85a9176a2b143118bbd0f4e1dec5e181cd16de0ea446c8acd188507365ad8bbd1e0e28746618e33159a2d12059c0b318564392059cecd0fb230ac3ea80b3173e0fbc0e68b9c87df02cc3ec8b9f1d9a30ac3ea8059172620dc62f88d31d720a74606885f16c22e0c8be839516122cda059cecd18561f54059825b067a49c43b684db1c49075e10c83b3067a3f9a059cd6b18561ea4059860f269902ce61587d91d9a35ac77288770faa1f743ed90ff0e5e183c57b8b2b132a270c5c88a6714c229ac6198eef189233744bc8a1109563b4c06a80b32812069c34c8909129e0de42b986d90306075c08e83ef0662349c8378e3109ca44b21bcc3af106e4bf461e84d91c4a03d4a30838b071a371c00b41a7875e20dc367857325fa30f426684d91c4a176c07a9106816730cc5958af70fb61f743ea8ee9214e284ca6f86070da6142c059817d034e0de2774cbab18be234c75c829d181a46d45b181f9170a50dc59c4ee58c1e2d6a770c8710132025435f93dc9ad730ac3078d6a9dab08649ba4d6b8fb23b3441b8c2b191e2f22689c05903122f22611d0db1e8a27a21bcc90f0702308a0e6c8371a2635ac4658459039a217c00b83790ad61db264ec3c719393b4641787190e2e023c2e14ecd8fb23a6c615860e9d871c1c7bf4ebd8b16435275cc3bb25693ace1dd90b49d5b1c5c38c808e9d53347c055851c9cf31a5c4d186d3100a37b45338e7898571f646154e899e62002416d8a9a98573a2461587d5089235aa621c33118863a0c2238a3e95d30e5c5744ea38bce489a74dc7d7178520d641a846d075e112446988c1118a20ac652838d01320a22615c78128aa1dec74587d90f0e1f5c5e18bb716aa01642368ba51856006c5338eef056a495c74c820f0ef62e6419883a906e6035473683fd1d36312c5c54e8b8fae2f02744c7d70ef62f0a743d2eb1781305e3ba90f88db71f64549461390621722190ce25002e388c12b8c1685b3112441e83ad03c6379423f82d926920c8436d838b1056184a741c42705fe0dba6ccc83b11aa343639b8d98860b21c418245c78b8e08dc68685cd06e2130460345c786e6171c1bb42c19016205416082ed18013a0654b8efd1b0139fe26387810bd613fc27d855f0b09398e3f286a521cd0d061a0820299e70cc4a63477390761dcc7318392925333cc42145c7905e24a4603442d9e6210b42e34d9d8e2a36722e3c67d1e620b3411b85c706ea20bc5f58c068b8f3cc411b867d059a171c3a2822d1b391d2e346874b0d0915d6347863b0aea1b3a03fc0730f8e01fa73ec87107f539ee51585ff1c2d39c60ba83409cdf0ff420183f3053939960688ea29cc71fdc0364e59905a083408148bf917e184c35b4c6590d2496c6328613002d395e4388339213a348a728c1dd08fe120c211832099032ce40728b8487ab0a7444f8c8085973ccc64b41a993661b9a0a7c5910d46042c2ee40e98c8603a2077c0ef029d0616346863d14a2293c52c8cef19b2284443f82cb133216442ee81850da6518c4cf8607035202ec72483d5273d391e32490349c2b4b1470a4aa39546211a71cc93105391ebe3db87af1d2d38b6355907a9c53306c76e4e25888a111c00b473986621ce2709c6b711893836208833308360e8c21e8d1f071638241f88303040a404c6c34e099c12070c00e4e0988f2070c0ba4da59042445a678c8d51c491fce6d287f325252a7e594838a835706ac0ec497d908633c4773492f8b061d923a3c6ff1ab233bc4cf8d39069621f22d8c7210b610a763a3877b18ba183c5c08a9f1c122dfc4be829d1e5621ec5358a1114ce1d1c8be8b3316e22ddc4978b72853b0a74704c8d923761d1a14ec7470ef60a743078b80853b2dfc0338b330e8e1c443bd8a9f16e225f45838ad318ba2ddc5b99431053a1a5c96789e9141635e495592d9095a26aa6d5c77b106e36aa6ebc9f724f533ae2f38cea9a4f0ea4198883704c20e2c62d81c98392046a606c5eb1df125f64be8b71153f43fc3a3423983fa08e24bec5a912fa1b1c31c8dd728f125f662e8b7692571aa4693474792fa1d1c5b8921d16ea1e0449586430c722dfc54f8b76981738d46058a96925731741d7874716e230345998b7712fa1e0490e8b7516f64ad45c08b73214e24ac54b4c0d80ce25f23a3cfef12f91616263943f0b0a365c3a38073181937e64c589f9199e3676389808e92fb36744be8df18bd644326ebc18916e936765bd922316fe25f467bc8d921e525f690e8b7512fa31745bb8b7116f62e045bc8b7303e71a4431c858b152e29d462481f30b6525f690e8b7516f225f488685f719ee17c45bb4cf796e62ccc5bf8b71198f1a343218927003525f690e844b16ee20d45bc897d16ba2b3466389e1182a27f45a483c50f0e4ad2566c5f7159932762f78862983f085c6ce8dc88897112c5be846d8be24432225c86914ca2de460f91a116f62334225809501321e9c6eb8c39107a184c5908de5193a1b7c44c846d19ee290a64ed30b1a4a2d245ae92db193937960f183ad0905375e4348614983f21a44668c1e9bab096c41f833d0725156e2ad82ed121d374e60383749b9f11241d5847c98eb31d411781029b97038c6314dc784c2) (ReplayFast.packedGroup 6 0x3b6c364890f062a29b2281c069038a29445da8bc90f7233bc5b785a91ab22f1c5958abd0ad6087c28148b38ca2241c16089b70d92502a2b5cec70e5621ec43e87030ca61944204901a8a0735645e487b90e3a2caca3292570e020d8a0e2c843178d01a65e487a900d22f244638bc681070cf46d34069977a26bc5e38637116626542ce926d0b9201a450381c50106284c3e88827105e1c4c38a82e105aa140c06283f8838b1674936873f0dfa209c3898715018a210c9dc8632810701cc4ca8bbd135e18dc459859d0b9217b4034926d0a6e14f45629243038a18ac04181110ad6335c9044ac5940e2ef44d789950c6e2e7c4598bc9176a194431e8bc716562af47e38ac51786210c3838a5114ae33bc5158c1b1cea1e6c7428f19138e15442864ac5977a01a4413874310e616742e485ed24da2f1c3a48f53158a099c6bb8c04940f26545de89af0c6e22cc2ce85c90bda2d14034926d17922f1c3ea8a071b2e1d0c74d87d7142614dc7a98ac504ce1fc40278a5110de33bc041881f10e61dac86c81fd011d020e04186bf0c552b165a28bbd0b3a49b45ad93531af60e6c58a81111f8e18ca536c843148b326c40a4a138e7e3ef43e849af935e131c4ca4a078e223a6a4d7cbc91f6a12ac2638c49280501a63bb806892eb333c38980ec92e731d421680fb0b9d25a607e82cc92ab31d4263842d0b9e367407e82cd1a3a22724a0c4d51ef212ca476c705065629023edc5770fb6281a14ac25b052918269de8587148117164768907128223a42458608863720fca30831a8a2f2d3c5b187fb16e9140e08185c529ce0314861851689c70b740cf8074834f1c0c0ad91051796140c5ef413d98ba00dc01281a70ef64874271813c929f350c4d7869111a228845d244e38776109c46c8d63159a06fc271882b09d729b41c244e3884e3a0c1b78a3f08d702549af43798926429c5228d2b06d312dc2eb8a7319de29d462485b504ba2e3c5c2801b1711069e01b802506f20eec235883722fa0cc4674804f034e13ac3458d2712aa51d44288e2508c6215462d84db06de4b841b484e30c5913ae01b94550fb213ac53a8a7314ee29e466e8f6b1422253c55c8af316b22e3c5ce872917662d0c96c8d670f2244a24a7c3bb2502468a275c8a3006d069e01b802508d651543ec90a7096e3c9c25b85d717762ea45ce8bb300662ff453a8a790956337450881a688d7487409e4379877625d446c8d62827b429ca2a82411a86124c25b8f2f17762ea40f98bc0804b00dc3c08afd004a0eec667846b0bae0de409e84b7214e36c453a8a7319ba33bc41c83310612041c2ee84ea827b17c409e4379804a2bf41bc446b804a2bf490e83798f020cc41dd8a47046e11ac1bc865c804b253c90e9409004a0a724a7cafd00ce013c3c08037129e2bf489988dd096e00dc311d0a71e4511ae3c083bb199e131425d932d0c4601d2012c93108d600924a7cba9173a00cc53a8c4919ba34dc9d0902b096e12ac95c49358b06131427f4783a0962e0a362c8f509561b3c4b490da8c4b29e45088a7519ba312447a8d1b20e236ea311c0f119e5184680188508b8f03ec2e345ef81aa33ca272c7a5110511ae46e8930889f190c35080c885970b2c409444d889a48721f7c3f308a2113c00b41cd813202543624037839a299c777803716de0fbc55b8b5b13fa2bf45de43ef87de00dc5b781cd14ce3bbc68a88dd16b6314c4fe8bbc87df0fbc5ad912307de2d6c5da803716de07345338c491722265441c846b047e2eac9018991168911ae8f08c0887df00dc5b781cd14ce3bbc4fe8bbd020a26545e487a91a65041631288eb0bdd00de0e68a6b142229844bc8a69145e3dac53389371dde2cac55e8af7016620e42358b5b020a2ef43d38c3f152600dc5e4925720fe0eec10782130436122c28f9065053a0a9468b8bb51e76202c13982710aee0fbc2d48a6f051a1b9a1f7cbb517921c043d38b2b157a2bdc5c8899501ba0fbc431877b243a2eac3118693216d0fbe2fb93c5168900de68c8abd006e0a7405981cd14d228bc0828bbd187e0a8c0c48bab1526142c57b850716560a9c8828a6112f22ed41f78639214e449a082c83926fe04142f580b70bdd041641c937f168a1e040e68a6b1422299c5c88105243a41bc2f88b9f176a2f544ca90a72391041623588390f0207345358a1114ce337462481050c462e7c5fa8be5179222cc5da90a7280612ac0d34105875220e43888d13031211ac3c081cd14ce312408294030956305c7de83798fa214f41bc446b90720efc23584e515861844388921c89cb11ac41c84e50be21e0c5ea8bc90f522eac23581cd14c22cac55e8af7016622cc66b829d190e429c85b86fd0c2111ae11f8bab177a20e45cf8ce31bbe2adc4c885f117222f245a28cc7176907360e68b91002611aa272c3bf20c511ae0e68b9108d613942f7c98d07760f140278e7e89cb07341f78bc90f522ed45c88b2b157a02cc5de87cb003638ac5d586370ca619442ce823f16b617ac2e484ab004641d450a8d59186e28d461d8c3f23ae3cec4058501121601842bb8973139e14340068c47079643645e983bb103e218a235c1cd172211ac3c08625193911ae0e68b910bde0fbc5e48bb5177a1f2c00d8e2b175618dc2ce85c900460f1c49a43ef99ee2e420f2c10b02122f820dfc8d90776)))) (q (q (ReplayFast.packedGroup 6 0x1e9c1bf46d1873209e61988b028253014c03d805500f2014403b80a3014a04a410782791d2e1c043d3872505873564161427f908618e42c58e2684f304a413f820f0eee1c4441f80a3013e1dbc3b482430faa09e447c82f684ff04a410782670146029426d87af0da22c8c6ed8a371086204c52b87d91a0e2cac41d827e8da32c2c58780a30142029401280b3113e0164236849f162e18e434686d1141a283c6248f6b277612ac6c4865c8f5f04943d28b0f09b604a410780a3014a1ebc13f8967146e205213fc0a3013e09fc13c8395048638941c547af824a1e94051882310764edc595900f162d062605180a50f521fba094c129160606241bacb2307320dd43bb824e86eb0e641ba824f80f601e403b805500a2014c74b824f1ae627f21bac7110f9906261ba8b27031222ec58b437f80a601ec02a807900a201dc05180a50eea203c4488e9683130dd4593818916260dfc51e8a11161e1a3487a437582521dec581805300f6015403c805100ee0dd405180a50f5e3a5c05988111123479c4fe47af9606224458b83750f5e37dc585489186ea20dc05180a50166204451b8eef189227f458d87751bfa17d467584ab15f62c2c6858b0e8aab0e541cb8afb1122155458b48918f5e42d458547af8c9a2244a31437580f601e403b805500a21e943d787110eea1d02094c3751646397c1ba8b2302520dfe05982f682530dfc57d80d506ea2c8c41b805300f6015403c805100ee027c0508a37146a24dc677813102520e54083836f19be0ff42138463164e13a47308e9686ff0dd47718b2286eb0dd459380a3014a1ea4536437586fe0dd406a809f0142210c52c8d5502622bec21394a686ff0e54213836e86eb0dfc1b98afb073a211c5288cef06ea24061fe8dbe86e70ee41b948f7a136210a1bfc37f164d140e05180a50a05231e58b8b2b09ca4f6a3e6c0a3014a1d44424820f14ae1d047b587cc916720dc67447ef948a21223a8c849192a09fa395c0a3014a109c2818b268d9b1aa43528b928d93456c18c4699979243ec0b6415f8dfe4afa0a3c80d028e057a347c33124a1193e18f80748c7f17944118d508bab01d49628d4e8ad7235c42f429587560a520a6c5f30299158e02180168347068c2b186f68ab72e243218ba2894f2bbc55a8be0866f41cc19b447599de17542ad8d5b0806237423a85550c7e0e541e2864f094e15aa327c403064a0d6c62a834315a24554393463f99de156c23a88dd080613a495d856b99de4a645c4447591ba356c6778475078e13a495d8ba288eb2e14201832516723204150835b169e0e5423a455b9ab633bc20183250ab615ac5c28ba30baa237431f8b3905422a3c5a7463f91ba360a2eac877096e3d0a2b5ccef08060d0c1e5856b113e21dc43f94ad1a2a12da2b5ccef08064a622adccef0806156c5c592991749156e19286ff0bae267a281c7b914d9139634b8b0e8967131c2f285cd0ba220b431b84e50e89123e02c8ade891b12348e342c1891e181486d851f092e1544109c4b51ef213520eac3b101550746119920081071de404141c5806e2d6c1cc8bc6835b0d3423841098aee1a3c367405d89ce04243a8405b978e210c5288d5900d22ed43928723041e06b402d857703aa07145e3884314a232d45da805d01722e7a02ec3430956210c52c8a11176a2e4410985fb00ba210c52c8a11149e336452b8bb516562bdc5cf90a7006a248436989410966074442990e884272eac98c866928ba08942f6868b188a2d120eac17900ba12ac1078bc71086293c66c8abd15ee1b2431f864f17562e44937945d036217b45b78a85173e394c10b8921015e452202dc05b178e210c5288d590e4a083c52c8a1114ae3dac5958af714da202c17681d5030e1b5c0d88b6f043a0c645cf897b0d32156a0eac84314ae3dac4058a6d05da016c5288d590e4a083c52c8a11196a2cac55e8af70db21b3c0ea81d11db62d140438bdf12fe0c64580821316de109c1dc837701f624fc47e8b90835b2f1c4218a511ab21c94107872314b2284452b8f6b176a2cac57b82c100be146c2958525232a537c36c8a6d1db606b4176808712fe0c64580861916dd0b065e3884314a235643918725041e293c66c8a571ed632d40348bb516562af457b8503043a085c10f8b5b058239244838577137e2404025856b172212bc32c88f722ae16d43648b9f0bb2177408684d510a647022b5cabd1656241c4db84ab1086293c66c8a57183616a425984890baa03542b58b450d9a17b418f945d1e622eac2e4803501391b361e1804d164a0a4c3bf82431b162f0a2b5c84314b235545278cd9073615aa2ead26f175600d45cf456b82621b344908b9e8a072f1c4218a511ab21c941078069038b2dbc0d8c42702c30cc4a194069979201a43dc81c514a233bc0b08995138505865e480690f722ed40e28a5119de401c5d5859d0b5229646aa8a4f19b2295c7b58d5914b62f1c5958abd15ee140c1a18b9f0ad6205c40c87050dfe1c0c7c6887d0c6e194c32894af168a17543958feb095626cc4de85cf127641ac03080d50212101448b85dd036205822eac2c712ae39241ce85d5137e04243f792788ad72e7c3dc9007175616742d48b2b157a2bdc95f8723095649a45a28f8d10fa18dc3298651058e173c7248907116603544db839d042612cc67e89210dde) (ReplayFast.packedGroup 6 0x7d405080b7891e2bda03dc07b15b5029690082331e61022e1a9887e80f701ec56f8591007a00ec01f808b15de02842f189ed18364b4a050c6a10d1a00dc2368ae2813f1a8457b408b80f62b7c2c8803b007e49da03dc07b00b22bdc01e803f013e2b5c0458454813f016457b87e9013e2bbc01f90bb15ce38a46c6409f80b22bdc3a4921d0b3a01ec2f3865f01422bcc510809e814348742f388d70899027e5e78ae680f7016457b803d007e01ec045c9ed1836354a03dc05915ee2b8c34b803b007e178203cc8491d3e26e203bc33104b64dd41d29371165236441b84055983a2d92029c09707dd012e32a90aa804f014401380eb00950146029805100aa01dc03c807b013e2c8c0eb8ac10dae2c9c0458b13093e487405090bb0ad502860eb808b093e2c3c03b807900a601ec02880551582028405281288117022c36b8b27161e027c59180b715fe028405285fb049e2c5c3e6863d0daa28345058c4919de448c585887f24061d6c1fe85ef1605093e04f8b230be2027c591846d16561b5c593807700f2014c03d805100aa075c56080b715fe24f42b5408b83ae027c591885f243a2c4c045824f1655022e04f8b23016e234c045485f813e2c8c05b912315fd093e587807700f2014c03d805100aa075c12746d7813e2c8c46c80b719722bfa2b5ca211d2d075e0eb889f161e15ac58b88c70f9a36cc504456b813e2c8c05b8aff0ad6336c581456b816e2bfc04f8b23191a17c404f8b23016e2bfc58781d70ad62c9c44f8b17118e1b5c505843320fa4b5c58346d7814202943e690591af115ae448885f161602dc57f809f164622443be88370ad62c5c0eb80a1014a2c3c3e685890dae283466e81f50bb2041c2668970912302dc57f809f07662c8a42fc09f216a2c8a0ebc09f164602dc57f877d03ae2caa407c7d723ed1d5e34590e6898310b42e784c909823f546e9475190d22334054865c8e571e9c8fb45b993ee2f3a2aac785046a0dbc4178deb180d140e20b881f104a018c52a889685ef1e143a041d5878616e2098c81f104a236c20b841f14aa2262051c38b03aa0e4a04fcb0f013e2c5c3e68750813f0bdc3958b03014602dc57f809f0142155457d884914b2355409880d501ca2c2c4fb84c70bca1732272c1e3075617cc3c28859009a4144a418117126a01d40cf81a10eae005c2c090a30a710bde3958b03014601ec03c807700aa01440298e9705ee0ce4583884914a2293c83e8b2709ca2c5c3808ed7161e16442c48b1309e62c2a272c2f706722c1c3958b0301462124528907d09c90bde029805500ee01e403d80511d2e140c17b8b2a8a07140c58b80b715fe1cac58180a311aa20f429a86b7123a37cc5838b270fdf41f466445038146211c28184e5964e296450880a1014a139436b472b816e2bfc022872a8f9b1a3434b849e8e572bec05b8aff0146027c050872b163627e406a8d5d02611cae57d8331016e2bfc1d280a3013e02844248a591aaa04c406a872b06e11ebe1d287851bf11d7e1bf897513f1028e051875f164d0bde17b8edc858708d40d840a381462c5c1618843093e0bdc52b475f81462c5c27287518142029478a86d685ef3dac3ec82f689cb1a2c6f984e516551b469408a508147028c052855515f60e6c58186d1254a204a36cc7c718511b4605b8aff06621f5436887d916551b4646a84490a6a384a2aac0b715fe078c4218a571ed60bdc3ea87d916562354224930b1c250dfe3c2898a86eb3ddc1138102831303d425c861282532c5c34b875e816f02dc591884314ae3dac0c4807700f2014c03d805100aa04a456080a3014a1f7c40942cb86724cba13cc83d06624c020c4c0b7164609e4593849f1656062458b82c38c7a3c54a314189816e2c8c13388d503120e7416c8afa831302dc0c48b2284f32cac1618279119a21a485984271bf619dc44b82df0c310b0e58180b716460e6413c8b2b0ea208745f78b1a84f32cac43480b71646028c0528b17119e09e45818399108a295c7b588130faa11245124279919e21a405180a52166109c31b889728c61e9451c40b7816602dc595849f04f22c5c17b8a3d14220b0c6f88b0a8587028405286390db102de13c8b1700ee01e4029807b00a201540948ac1016e2c9c133889f0fbe0bdc5198ca705862c6c01285eb121a3d8458942c380ee01e4029807b00a201540948ac1016e2c9c3ef82f71466329c51b8efb1dde099c6c0824305862c0c1898f07160e1e9482d42c392263d7213cc5f1161e11b459580b7164e235c094844d162601dc03c805300f6014402a824f95821f7c05180a5059502de03b807900a601ec028805502522b04133824f16062c3c13c846d0be22cac09e8a21016e2c6a13cc07700f2014c03d805100aa2b0458b82791626127c90e8a21020a2c6a13cc0a30142029431e868d0f5229c2127c877025209e42f585f70be2093c5878b0b243a2bec25b902d141909e613c8b1b107236b213cc07700f2014c03d805100aa04a456080a3014a08743dc82c31a71093e58b88770142029446385eb0db2016425b412982522c0c1ba8129160609e4059824f161e028c89888d311b223745958b27162e1ea48064129866204a213cc12904f204a43688b2306fe236459387a90aa90dfe09486d116460e54412805300f6015403c805100ee217c2748e970166)) (q (ReplayFast.packedGroup 6 0x169248bcd2b14e6266455a88290bda2f3c31b86070c0a141c39d8b7d10da3c8c5e2491397362ad45a081e51141243e11791c48a07233c22185028d8b2844362490d904a208c93580fb15ba4c12485c105004906a622681a89213408c5c549078cf63cc461887c9112d240e40f939b112923f668a813c91f311340e7414786e6073a028cb5514422d4a01cc03900a2051a253c051094d0176028805c8b8b00e402885c4834f00e402881a68c4b00e431248f780a24f3a074c03900a203a20f2c03900a20792146c03900a20a320c7c0510072063a474c05100723312472c03900a226aa471c05100722fca2d2c03900a21692470c03900a2297a46bc03900a227320e9c05103a513f602884fc90af014401c8856918f00e40288a489177014401c91f09123014401c89ba850b00e40288284910b00e4028922a8d2b014401c869490bf01444ab40a780a2029a1c0c03900a20e02187c051061d20de01c8cfc901300e46e247e980a230023e6c03927691ec6028803927c1196602880390cb11036028840c86c701441b1479580a200e46b2443b8072014421d473b80720144882471b807241aa370c03900a24e8a1efc05100720f7a06ec0510072037236bc051264d0be601c82f88b2f00e42cb436d807201441b646d580a200e437046d38072238233ac0511109184e01c80510f6117be0288b108bcf00e447e45e38072455a2f0c0391795177e028803923e5176e01c91288ad700e402891bc8a4b00e4028891e89e7014401c911889d7014464544bf807201444ce449f80721e52007c039001d121601c88e488ab00e4474444d8072238a21fc03900a22f7a1e0c03900a2240a1b9c0510072243a197c03900a2246217dc03900a22422043c03900a2021a13dc051121501860288060849f0144483423d80a2300a0e7c0511c91072601c80511c39060e02880390dfe1f7c54b8a7514ee3bbc77d894523963dac3de8e85065246545fb414980720cba097c5f3241104a61c781c9071503ae96285e50781016e5e18bbd0dfe016a05bc059084e21a446784ea80fb301c03e4091a66e01d200cc4271d062f5c01e882b003101f6076837080f70bec25f40799d422e0a01fc0511a3648ec993403b980e20c42f6803a807b121416d8bd6807703ec7ac4039807a00e403e8aef01222bcc03d8aeb00762b1c1ce8acb0efe020c03b8ae707fa23da01dc03d066203ac0488af3007600fc2f680fb0c3e509456d83fd05ba4cb411e84c315be17442c886710bbe2b8c67689e8807b00e41ca807d15de01ec5758acf07320e6c5658ac70efe013419e808304b649c4094814880732b6c01c8ae3089a293c66c80b6807311345278cd901d601ec575803b007e179401c8adb274a161c2ef4039839e2b2c2268a571a0e03ac01e803910122b3c13d820f030604bc03c8831158e03ec1b9418381221ea4579412f889a295c68381cf159620245678a5119de024457980eb00f22b1c97494ae80f3073c5658ae7089a295c6838039007a09ec10d86c715b601442268a591aaa29446ac807d15de024457980eb0b5200e401d8a7d00f204bc09688170b22060c71d852f1915073e07585e5089a29646aa8a4f19b200e401d803f087e2b3c02283b7158e093c33a8adb0bc204bc096868b039e03544cd873a889b01f4491443f80fa2bbc0488af300f62bac4228a5120fa036c569409f980e33e2048c0eb00f62bac0488125013e2b8c21f88cf15ee2b6c60c80b6887f027c57180910f8e30c407587c91e6201ec5758ccd11322b4c415886915ee36e482a8955159d027e04880eb00f62bac5328829276d0246075807b15d62b9c2268ae311b613cc3398adf00c62b4c21f8acb01222b3c192809f190a225457b882b0fb2127c539891324e1027e2268ae311b603ac339806315a602445678325087e2b2c2798adf15ce127c4f48a510a4a115403d8aeb04b603ac03e8aef007600fc2e486130b0e02742d3809f0bc511560758ae7089a2b8c33984f315be024456788db00c62b4c19287a50e0212ac22a91d28a4b03ac03e8aef0bd221241cd8ac6893f1c044cf84558b222b6a048c43f159603ac2268ae30ce601ec5758091185110fe2268ae301d619cc573870100fa2bbc01e803908aa2b1c1ce843f159e30a421387a5093e123c13d449f92ca3564392848f841e058221fc07d15de0e74573803d007210fa22acae700fa2bbc2268ae311b603ac339806315a61c042f48455159e0e64192821d101245044b2445581d6113457186730bd2236c0f186fb185203ec1dc930313c5113603e8aef15b62fc405b443f843a31f2127c0eb00fa2bbc01d803f0b0e49e404e41d7a1ba00d2094c719165103ae56b807d087e2bba050c8d505b101f601d803f15b601f466c812915c603ac56b8589014104a603d8aeb0ef620dc675807d19b2115456b407d80f62bac3bd90e513b601ec575877b15c601f402c8eb911a62b7c5678c0d15ae480c8da8ac680fb2b8c03d8aeb0ef620dc57b807d159e0eec67490b502522b5a03ecae300f62bac3bd883701d6323c0288ad713b62b6c2c4935715ee1a5c5048a6100fa29f401f8af30c9a3f0c7be8d11134621fc36985250e3504a656d8697007e436c66e8a7514122364579864d1efa3a7440289a281d701ec87f8aea816f00ec01f85e10d0a1a5c05b40a18bb6) (q (ReplayFast.packedGroup 6 0x5dc29840f981f204da1c1c82d0b9504de1e1813686b30ec4957838e8537090ca114287973a2e5c249801b0e6909ce3eb8e17241e4654406828d0dcd062e02683b101de005c12b829900ea130c27f853b0b91045e08b828681df01341d8827300ea062c25c829904a64abc077429985320b5c14d4273898615f427f41f5876241420dfc0dd10862e9a06ec383169e07d45d1847501ba2ea40df8b63043a11b42a1829d10d2232c41c89fd143e263c13987e916720e5c4ef83fd112e22641d78e8884e711d406e8ba910d2232c23681f5170a09cc1fe88971fc60e12139c1f517460e0c23a80dd175206fc5b18b4f13fa287c4c78543053a0c9410e8869119620e41ac8eb5072a2ce47d286bf0e6e168a0dfc86908da18840df80b681bb15245b180b303ea2e8c3dc847508da21dc5d08383169e2a943988841170a12dc4f280dd14ce29a45358eef126e3dac50885f724ae3cec59c827104e64f12420c4750a922d8c39888411f11152605981f517461ee423a846d10ee2e8444f8383169e20e41a189fd142a30544698c3714d230fc965884f1b7e279478f829f1f8a110c1fe8e6f0bd63a5431b83f1106230ba23ac475174220e42a48ea311f915262a480370706145a47ec549006e0e0c28b8383027923663f38d008a9311d45d088390a922d8c75188fc8a9307d45d1889317520f2c01b8383169e2a943ec89fd28b6285460a8d59186e29a451a8c3f0db63c7c6df8f3b2256148420583150a92073c4b689c7055200342864475806e07d45d188d9175228845d2847521fe2e12475c7e5087d236623a8b851072210446c8543053a23ac7c48d5e91d71b1c1c189308a8721042a146c5989233743624475875e16a423a8107070600dc41c8d1f07ab04f41ea4475806e026c5c943bf820e026a1c1cab722460e0c25b85f108ea448c1c184b708da00dc4758ba887070e0c8918b8487070efc1c18b3888eb32345d243bf88ea2d8c1df8ba9107223645ee43bf88ea2d8c1df8787256a11d45b1883919c62e4c2f88ba103ea2e8c85387b9124e21ea475c1f514422e8a23ac8390f0e11d45d483c51f4911d623a8e35172511d66248a6703ea38ac5d141f590721c7489988d311b2237401b8ba917423fbc5c284b703ea11d466b8b6311d62ce45c990a71c6a18944518cb5141639e223ad1331fde234c01241f583ea44cc46c88dd1fde12dc5d488d3006e429c09e90d707fa02cc06441f5853a44cc46c88dd1fde12dc5c28ba11752234c01b8b631e8611d45338a6113d229cc6248b93214e175c71a81f5255634a47168eb7061d26ce7de873f09fe383c3e848078e2a1c4440349af9576303a4d5c7810c1d1afe434846d089205ea2a1c893174d0126199804888ef026404a86be833b233c4348899112e1124467819d1bf6128436f8df2833b233c659854310d211dc5dc82cd0f920674240883d07562b5223bc71d1fc61f3c23b84a087d721a402c850307d60fcc1718e70885f06842178370934b0f044af824c9347394c2e7499d933227a2273d0a122d6139a4cacc31184d260e15282a311d125d64da843e92e32ce43468b3a92d71a2c31690a68efb07f409443b387661df435d47e991b23a5219dc061137904a619d81288abf023c939924689f7131c27d84ff0abe4af4836927a82f720e40bd4495938e073a0dfc83911b23a540df4143898e263424a878120da17444fb814285d30ba43f440a58f0a19f416680a492cf040c2e748078e264abc40349659062233c22492dd18ee255e84f8a5c837f06fc4b582db1e61255619a8719106524f604785ca8b8f03ec49e85c6927f03ec7cc83a7127b4d7408149358e76181a491c42724a508b62e885cd1e6208b4081491f8e2e3d4a1bac83106e91dae4d8843e8287050c02744ed907e1daa22cc4ed0c3101b622c806c923300242e745af905a16bc0814917846a1e149004913990a225c33d8c308aa3150439e86188007000c1f2c7070fbe26944518a7514e63bec515874d0aa2385a001cddd1b6239dc1f28caf036e0f044af832f139e10fc3ef8e17241e000c5338a691df635347b58d7f108a20340f8826d0499000e43e887b031a0af429085fd047a000c28643e58e0e1f7c4898a771ee6456c17883e51e75244e3ef8f6b183620341748d7e91f71c4c38a80ec894b20fc25248a981320eac7128db6914327dc8c54577867215dc00b45a5831a13aa2bbc4511d6113862f685d083070e3c1c6824311f504965d88b9b28ee1a3402c8ba681132e9c5158c3f177232d43638ab5105621b44348df516fa2f1c0448bbf0b4a15dc2bc81250f4a0b343ce81790e1a1c3c0c18cbb062e36e45ab41838e76060a092c6c7024a19745c684e1095652322d2c6c71bea21a45e38089177e2e9c5158c3f1772228c53b8a791ed6284440587a5024a2e348298b9a87cb387c51a4183839e13cc22688a9065a29cc4c183e48113227c3a48089287a21b45be8bb1157e34ac5398a2b0fb22ee461f81f1174e1b6c28587a714ea3bec53b8f6b15ca214c4cc8ab510522e6c48985910392428431b84e1030652bc5b54089957e090c3ec889f103e20ac0448b571142041c1d5838e81132ec46958a751df61f645cd8e850e0e50645d3859114f2284453b8f6b14e6266466e8c49113e1e643f687911226245c5c684e1011223d4838912723de) (ReplayFast.packedGroup 6 0x8f452c894d1aaa07b41b0857507fa21e4257848b1746123401381fa891b10f443b811d04ce385c69887770e2243243a18a5d15760d2e05583f083db03745d38b8501ca32d45528cef0b6e07b4246834b1b7d07b60728cb50b6a195c32a8cef0736356c093824f136e073c2d8835b233e07b422645b181ca0e6c6ad8cb50b6a19542db834b133e16c425a45758736039477f86b106c20c9c2268409039d15563e08c9110f9150e0f183a7082210f408a44e98bda171a24bc825105622fa176c05f0aea46543dd85790c7629b436782ed0d260c64043c08712fd11d6422869514a111b65e08baf25ea401a22bc5070c82181221dca591422293c6538dbc87ab11544e543c78e321c5c07685c28127317404943bf92f2449a1d4d0db1d6e125c0fc417b867612d20a4ca671fb2049c32d40938292024c1d7877b25690526049814911a632e40bd41498bee05220fcd0db1a361ff48294149a21a024a059c73b0291024e01b80b303f2024a12ec78b114507e63268f22819315546f184c52659024e04988390b5207e401291e1019107e64d580928193020c06440938b5221dc04987870ef6350c0fc83a90662234c6ca8279231a18420fcc5a901261dec90e80dd175a2ebc0fc887704ba350a049cbad0b5221dc049921d175e350c06e85a903f23ae412ecb650b162e5412e8e35296a2cea12ec6ff0f72276c4f08c49148230545338d390696220a049cbad0f7216a404981f91b5638042fb8b3b04ba440c5b2425d975a1ee42d4809303f236ac2fb83311c360ea4693887b14ce312412e80d519e63394564409380b200dc2d480928767317c4698839075e15241658d1f0ade35b2064c0c913562ed2064cb3b175e16a490e80dd0c86227c8b78025070e38040598c0b01922d941fe90d686f3101c279436d8b221a8448d43698f361e74284850b0a0e0a9415382a306d229044ed836d047a19144b0436d8a4a10fc353891a86d30cb41eb848511561a9c21f423f986e29043cd879d0656060e2858507054623e20b9c9db130a44ea033caa70047008c033940905a608fc09e94808127502404983d480cf0b4c5e48b9d00462e3c0338bbb08ea05cc68a83c5176607cc5e08023171e0b4c5e4833d077e4cca0b9c2d31792340c23a8b9d00462e3c0338bbb10722d6409e8b6d07662d0c072839706d22f047438379078e17c41d781730306041c8ba89e91ab232d46ad90bd06d90da601182d3027a2db45c783b3168603943bd8d6b00460b4c5e48d0300ce228c8728368878f23741b488a28767008c1698bc91a0611d45ce8b8f0bee0f1c21d877b0bea2ecc25b83b314ea1b1453c443b80ce0b4c5e48bbb1d022f021e3c3c700460b4c09e883904860b2ca4043b39ad6325a011d0ff07662d0c0338bbb05a62f2455c8bc11d0e1bfc011847522462d645ce8a971d0229d412482471df6506474281e514950fa62bd806113a90ed641c85eb1b3d008e41c85eb1b420b4c2f5859d1072008ca40887306723b2c12a83af04530b2c21e8413041208a4132402385a62f240338bc107661f2c2f5859d107236a492680230b92173433394470abd08fe033823e876720e44c88839193a1dec0098bb3107244241da806717760b4c5e48bc11d0e0ecca2183e9066203ec90888d115923f3470c81828767004c41c83b505a60b2c121914e80cf0b4c033837d875e020c85a802480cf0b4c5e48b9d0f0220e40338b43075e43945618e871766505490e8b8f1146050c53a8a791bda28441be43878f02439441c86311215050e31b84b70bd6050a19ac9f906110b4e307877b0f0e234c8c6817b906a1124469846d0a8620ac0bd42a183fa099213ac27508fd07a65e28bbf0e0e1f5c314415190e2025422b8eb0820b0cd460840b3820a07a48539409107202cc0a8877510ee52cc34583af05420ecc12d8387028a4bfa150c1e9020a009405941e98166041441c868b00b2234c48e8fe901ba07e4860829d0c423c7c533898903d201542018325054210ec1e382d283d3234c4ae80b38f5202cc08288770f9607a401b805901ba07e433f90c121e23c7c3808a6714d23bbc6248a2f0f36140427483bb27764a5c87e8725095603542b9820f0a8a368a274c8390d1607a401b88d3123a0a7402c90f10e0204140fc8f1f14c21cbc76b805485a725c459b410585a600dc08281e885a7312c02a88390d161fa485388d3123a0a74192840301ba13a43d490f10e0202cc16985fd145113a63f490a711a644da21dc8390d16234c48e829d080636fc530899714d228bc3d480b31fd2188483e8a35113e13a435c8ff71c2e0c5421d86031a7d1fa641c87e9078a2b0c11f47e980b224c414e887300b200dc2ce88390d160ebc21e8ecb06720b2c10487e904ca0c0c1fd83f302e2104c98f8ebe8fd31c440f4c1e927d11cd614e889f126107a651094130f72227c853868b03d2188439a829d10e650242ce87e900aa27f450a8c15186e29a436d8f1d10f51fa61dd8ed112211cd65109413113e429c0f489311d6604f2398c96f087d1afe0ca8e0881cf037c07388f88d732ebc2d18b988c432d445a685a38d2e1a3401b805901b91526438825e8a8720e48c683af19720e2c1c68e4b196d14ee59c8b750736393a1d8c4c927790e161d5833d0d7105de8a98bbc801f003c79b41378cf63cc4334886d267a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x171c486861f06621a3c16e92e1265a4b147e685ab8b0630d225ec08b06621ea406e8ba701f2057c5c28505097a19c416c8395044e39741b744bd81f2057c2f28b8485b3040c25e849e82bf022c1ca80dd174e0cc416c8ba302be0e745a78235140a0dba0afcb3901f20b645d1815f16ea16a455284e501422e4c2eb81bf175629445278cef194e336445c8e2d07c345741b980a685b3057c5ba808b01ba2e9c16c839d0e3a0d0c06e8ba7154a1ee47c688430caa195c5288a4f1ab233bc1cf85ab11da217c4a842d982be2dd407c80dd174e2a9459c82d90142210c5d58a51149e35646778ca719b21ee48ae80a70b562e4c45c8e2d06e50b6659c80450115057e07c808b02be0b6466b8ba285b3022c07c815f07960d0c06e8ba7154a036c5d286ff108629446ac932919de1ee47c68d3910fa195c163840c82bf03745d38b4f073a150c59c40f982be022c07c80dd174e2d3c1ce818b10ee12dc71e418b81ba2e9c5d1833116722e8455294f501f6509430f947516ea4cb40fe851b04f22eac853884314a2293c52c8d4d19de329c5088fd9111e3f4495584be82bf03745d380f9169e0e7459c8ba101160e540af83fd031613a45c2418b8c9a24a20afc08b01ba2e9c07c8b4f06620e7459c8ba1072a21dc1b8942501aa2e143ad8dcd037d03e6045815f174603e443b84b7046a51b41fe80dd12522e9a0afc0dd174e2e8407c9173170903e606e8ba701160cc4282851b0f5e2e8c5d085a9154a03e45ba88430f723e3452886531ab233bc1cf887d049e0ff44db946d041e3faa07cc08b072a03745d38cd71b0e10f48308ba3041e057c5d2408b81ba2e9c5b1839907362d3c59c808b07c203745d08b63174e17b4077877f0f0a2e945d182d90f72210ca6092bf14a2087c1b140ef8bda03e408b804d031603bc416859f1b360e1426f411783b6045a2c2c2f513490f8606e8ba7072a0e645a7839b1672022c1f0907d16ea10f48308ba519de35642f484e505b22e8c3dc855d8e4a0d4443e43e183c629cc2ae83e1039a2354985455d8bd2078c2ae8ba509ca03e44cd8ba300ea288418f8cf11755157612d85e903c601343bf80f913360a6403a43e18d161adc6d88baa81172e1406e8ba707322d3c04583e1174a036c5ba84e3a0fa3782045c0dd174e37841ca80dd174e0e645a7839b16722e4c65a8cef20fa022c5ba843d20c22e944218a571ed636fc0f183fd10f211fc69d88d5062246945d5408b81163b4a1f0c5d717262e1443b84b70e0e38441abcc49128a0d2476943418f0a1d7a19bc0dd108e2e9a186c5270b490b6637e86ff17461e146eb42398d7e0fca116c8770d85089638584548433293c66c8a571ed6460476d8fcf23ed080602c889f1f8a2dd422188d5123a1a2446086b50d6e0c1c19c8e570a6a0b620ebc1d700b22e845328ba883af2ed45328bc8828f2f0c02c8ba482832e8c02c8bbc826b211c5278d291996051a008c135019e131c3bb871106ae365c95388a102824f7c6ea8011026a0504100834103ae0c3425241d7826a136c4c3414184021ddc388801124f617b426381351bc6365c1ab92a7114204440678dfd09b23d4c54281410472075c1418fd70ad20fc41f0830c840304d43bb87111b2e131c1ab92a71142033c0088225103e0804388822d0eee089440f8337002249ec2f684c7026a378c6cb8357254e22840889009022618b410c8874844b04d4388833d044908e609a8777098e37f426c814105061db2116c135067a08b409a87770e22365c2638357254e22840678011103e08e4100c0711e4203cc43582011ea508e63bb8711002249ec2f684c7026a378c6cb8357254e22847ed8dd4845b1c44112c01124fd0806958851883af067c00488a083331a2c8538873263e089209ac7770e22004493d85ed009e131c1ab8dfd1b2e050409a87c7059a3cc42e780f309c606641008ef3107e308457c88871ff21114240413583ae04d20a0c011276e131c3bb87111b2e05047a9855d287d075e3bb84c71bfa08bc00883570e22365c9538f210b9e40247a9808e826b1ddc388801124f617b426383571b2e43249538f211345004641885b1072a04d441187770e2227dc26383571bfa27c411c876f099a3f7455d859d020620a41078d970f4a1614027822d0bd61794712839302364f2c04a801112ca2be2008c011178a2e745d481d7176500462df90a516d600445be422d898e1ddc388822d1365161609a84c706ae1ddc3888d970bda4a9c2e84135904627dc26383570eee37f44f8823920523f744188585026a01b418645858eee1c446cb89f71046131c1ab8dfd13e208e42de85c11fba040c414804f1ca613fc0cf858524a63c822dfc84714c629441fe8cef07e62a0a2d8c7770e2220fc54f84c706ae1ddc6fe87111b2e096c130823902063e6493d85ed009e16c407e808f0d8201d22d8c919155d15d61db898a819f1c5406744af820617242e584c301e601d224fc103127910ee52c8a11087612b4472448d9b3a1d1211fc99f065a08fa1b0d1810fba10fa0c2ca51133233bc31e90070b7e06120fdca0d14ce29d47ec86cf10f621fc24f85290dad07b6264897282f720f463892dc80173af45c64001801600040bd402781ba2e9c5c280e5196a16dc255839b1ab616d432b86551a2241f45ba8a2b19de0d0c55281271c5e) (ReplayFast.packedGroup 6 0x295c5278d5919de3a3426880bd09021b7c0eb8ba920fa08020ebcebb20ce175c76b8b74817b0ff46df81d7174627f415f408b804e010435b8301117a235416c8b6301ba2e9c1ca839b017a120a020c2d900822eac12c808b066f37cc5d442bf8f4e30547b58a2f0f7a393470b92390a3e273c4e3898113a20c648ec425981ba2e9c12c8ba5004e1f5416c8b63057e2e8c3808336876316544cf4337908a29446ac87bd14ae306c7b58a2b13fa1e9c8a9879b101a2b9442988ff24710afe06e8ba705b22d8c4228a5100822eac5f78ba920fa2dd40208bab11aa152212cc041175603745d382d916c614b498c8fc5175204c620187a902be298a020c04117521ea40984087875a0ce418d4041810e03745d382d916c6236c02081e316720e6c12c889d132a0ff420b8b75064a2b645c28895057e20a41d8425981ba2e9c16c8b630082078c59c839b0c6e19cc5c28c810bae318a020c0dd174e0b645b1804104b2145c5a7425991b603745d380270faa0b645b183371bf60964214831f16721204717843319550cde46d8087132a160c37b404191b6021c44f802705b22d8c06e8ba707320e6c5a78b39261609644ca86f70afe0104712880304b62c32043c0dd174e0b645b187a502622ea446d8087066e0e641cd8b4f1672078c12c89c8810f1e940988ba9004e1f5416c8b6314a2295c527848d1ab23dac65381e1059a2e8c4fe8db11ee61ecc4068edb036e0bac04386c8891b1e940988ba911b6009c3ea8a57149e3dac653848d0dee125e2b9880a891b236c6fd905d094104c601387d505b22d8c363815f01ba2e9c71d884514a2295c5278cef1ed6329c093887d0816123205ec1e31671009e2e180dd174e0b645b180271752236c05e83cb10da04c453288bf17462eac38087a70fb2125c7629153108a439c10b821f14a2293c5158f83152630fc17888d6817b02f424bc0271752236c2f882d916c603745d3839907362d3c59c8259186902f65ba8027175203745d382d916c602f45a7831310922eac5288bef1ab2183a05ec3ab05b22d8c5ba8325004e2ea42e180dd174e2a942fa851b0cee125c3ec80bd17460afc39590e707fe10042a684f30b8102f60138ba911b6170c06e8ba714ca240c252882b1c162e9412180bd10890afe06e8ba717461c043d39153108a0afc76284ab149e19643048b84892f009c5d485c30bea19dc46d82d916c603745d38bab2632384c460889524a60c74411854107fa0afc24193bd03c63202246c0dd174e057c55288a3114a123411e849713a602148ad91d8891b149c405402781ba2e9c0af82d916c62a943d4848d0bee1f645288a4f19de28ac65381271b7e3c7c7b98db10816125417884970caa2e1431b85e5004d125e11e86d323ed12563ce879f0e1a14842a984950a1912363d485c305b22d8c5d588d5092e17dc5288cef145641f46df856d1f8a0ff462683f3174a0a7c3d040278f5203745d3815f0be20b645b186c7154a17dc3ec800314a2293c5d28cef194e3c7c6d8868b0de6078c01385a911ee1cac246402796722e1442e80268be317c43018bab01ba2e9c5d4815f0ae61f643d491f68c0703745d385f11752057c2b985c305b22d8c46a85f714a241f45ba8c4d174a1ea440745f782be0cda2f8c8db01ba2e9c16c8b630be22ce41cd85f7169e180c5d58517908a145c528886d1ab22994307c9fd1745180e41e8c648bef170c1d585830beb236c618876508fa078432745f18b860eb40f1892e8b8703745d382d916c6170c045839907362ea45a78b3911b6389412c85811869096646d86730cf237ec33b842904b1170e2248bab0866170606e8ba70b7f324c7b944bd8b0630c2246c01117450b6616c8ba5107e12347068b74891b03745d3848d097a2eac0af82d9174a21145278ca71ee603745d3815f154a10cc21b9375031621245c28a51149e33bc65383e112562e4a16cc48d097a2eac06e8ba702be2a944228a21195a1f7c5288a4f1746439c6778ca7036e16fc5ba86cd07c22e143d782d88b7f12342088e0d19ae1a3c40f8543031616c642a851c8a5b20ec46a852d0d1216c445f45bd9076235441584970a5a1a242d8c7f7002d12f624687a911aa03745d3815f06620e8c22480c3179a11f2064c3b7019112365d481b117520dac1078ba301ba3b3c5d3438991b6315c49182df0fa50dae46d8427036208dc11a82dd03c20e8c17f42dd80ea37ec36c422d8aae4a8a0c5c3a305b208b459c84e9031508b606e8ba702be211c5288cef07460cc416e836f1bb218641fe84c310fa1e94246822c85bb03745d3815f108e2944677811d07460b7434783fd265a21fc26186370b9e208c3be810285bb083c06e8ba702be0dac11782dc86d70dac08e82d907460cc484c808f097a116411b84ff1c4a06f49af9349012a491c1c444ff89ae34d225ec20f01ba2e9c0af82dd8e3e2e8a0dec3a30662389423d8a3f037a025439c8389107e0a8216cc3a3066242640af80dd174e0b74347836f05b2511c22c8103011e2e8c2f284b90b9218dc79c42d98bca19c41d1833102be03745d382d9045e2e8c232c6d110890b7616e804f265a108c96285e505b200841d184c30b0618fc27c84ff1cd604a43b0908885bb108c962932d01f617a4232415f81ba2e9c1ca808b01f2057c5c284bd169e0e7459c80fb0bd2)) (q (ReplayFast.packedGroup 6 0x24e1d78d470046024c3bd90e5170e2e0c01b8013053a20e45af893120fa096c19e8a731b6a382a114c02301260902028c0510451019e0338930845337c401b801304522f8c85a83c507761cd2114cdf10bd64bc41c3849283fb1a6c463405180a2004c0fe8be3181a42d446983c5077638e20fec5eb075e20e469e8fb110c2330446e8d4280a320e436383af076a17ac69e90b525e24434011803703fa009c293805083fb17ac1d788391a7a004c14e83b5216a44346ba89310662218c14883d1045211dc652812903fa118c73645278046168c009829d0b2218f429387df0fca2ac45db87b900364d845308a7312f235e4303852502b60f642f08f7e8a4f3a7430e8a7514e61ee43e087bf1df626645568bb71d0a1e642d18013053a164431e8934834f41f45398e9c82171c140d340258b2200944a2810b145a0eca1e3c059004d0ece3ce89830f35095641783c684530cc441c8ac90abe0c220bfc731055100962c8817f0bb9004e1d7852700260ce443980251072167441985eb216a08a412a422b9d62382403781950455004e1d980128a4321c410290110d7e39f2009c521004a0ebc4c6855b002621dc0138037129e350c31e853a8ab743fc012401380260092293d123004b0ecc29388930046024c012813d16bd0096a0480270a4e224c011803701261e0c29d8b83169600cc53a8eef13fa00942ad453b9e4600da293c8930046024c4f345219126008a28bc29d16f9143601b8bc68983142c28388f8896f173c26084c90e7a4fd221dc7e124790ec62f783290761093612681f1001a39521eac3a706623f545fc8be6866b1c54388882111f64abc1d383348503205c3908014837f226c1fe93bc82bf12ac32e40f98e262faa06ec3d50a1900c61948454804f009c5d080dd174e0a045b181bf174a00c45d4815f108e29446ac8cef0f52049c4f280111746254407c870106c500c621d81bf174a009c01886bc887706fc5d280dd174e0a045b182d917562e4c21d8399169e37740df8ba5004e2e846bc84af886612a619e9270887703745d381bf174a211c5278ca705b22eac21d8db0893f01ec23d443b837e2e94013868b214e0b6643488cf234220ec6b88c50837f2e4c16c8ba9037e21b43a48027174203745d38843149e329c6968bab119e110c2818bed12390fae3a787530e12134a16ac86d082e233c2218063112e3cc433d867d05aa0faa0dfc0dd174e10ec5d180271742127c2d481bf1ab228ac3eb87db152629bc72641bf94a206fa21dc43b093f2dd406e8ba705022d8c19287070bae4472247c869119e241c246443b96ea0b645d480dd174e0a04013843b091a2eac8538f9c891b21a4467939c88773cc405284290f9230b449842d985022d8c16c8b7520fa29442fb43ef85ea23921f1d2ab08750cde20487c112950b6619b826705b10ba62bc918e85b303745d3828116c6057c013884514ae306c7b58a5119de2e84552919d0fae0b6479d8127206e0ba219bc0dd174e0a045b1815f004e211452b8f6b14a228ac67783cb17422a945a78337048e09243eb82d90f521e44907903704f60f8a180c3fd091d0a061808bab07de2ea40d893c92632233c14043ef86022eac13c824300622e9419bcc9f0bed0c060138ba117261a1c0df42d98ca21ed471d425f8f6e1014531420387460cc41c5418b820e297209bc67d026d05460ca801c8263071c0a840f9a0ee2e8a018c83b004e03e423b803103162dd4229825f096e04c459c83ad268e021c7488b2d0ace098408192af0e2e12e42544131804e2e840188ba904be194432984b703162dd40988b630672114c9388b4f01ba057c5d380f9154a047416c8ba30406255c08142d9908e29446ad8cef1f5a08740e786b10e364afa12fc0dd174e00c45d4815f1c7d062e0188ba901ba2e9c0af884714a241f45b18131866203740188ba902be20ec07c8b930d162e9c2248cdf24e2041c0c588f3170900c606e8ba7004e20ec07c8ba1154a21a40988449119e05ec46081a50382071c0e587d51a4a293452e8b6316ea211c5288a571ab2356c7b5803104b61d743b18b4f13fa45945d190c901521e9416681790bb500c606e8ba7004e2e84467844910d205ec0e08d2516c6211c52b8f6b1726071c5268b75064a29444fd8d5b11821f540e581a5154a097c01883ad169e2ce429d91650bb61e943d5889707fa467c2ef4131907603e4013839502622d3c15fc25b04bf21a422488cf1486072c0bd413190d2009c06e8ba707320e745b18b390892233c0bd83311f9103e6013813101f20cda098cdf301ba2e9c6648027175204c412d825f16ea2e84677907d16c6062c8188b848263097c5ba80dd174e37cc13c8ba902622d8a12fc83b10e24f7419c845304be27fc3fb8017057e3a441c981c308de352215fc33913fe21c49ee87f7002e114c41d82611d62070c15f8cdf16c50afe06e8ba713fe096c5a78027067221c49ee87f7002e20ec22982611d62070c1c68395109606943ea8ba1154a37cc5d487a90dc109661968454840317a41d385c683af040c9ca84ae83a31e140e841cd82064e5424f40bd8bca3d045e7408b86720fbc020c6bf07f5009e0458027008215bc0e688008117010434580270faa03745d382d916c61b1c44f88d5117a1adc45a88b717260b9418087f9174a1c1c045884914a2) (q (ReplayFast.packedGroup 6 0x15e02b81e4892312440c9456d805622ea2b2c02d1109157e015885e8ab7210c28b453b80e64882293c02d101114864218204888b11148e64335980e0cd2043ce25010d141e3bf8ed4870b1dfc1c2437f874a0dfa27cc3a30e7113be2138a80894f233c31a446f907e44821fbc8cd18710ef62f284f88683167c1fb41458ef2051219fc3bd068104de19f813687f733fc11443eda5b6145a1f3cb2f04710f4665384d10e0e34ac63486ab0ba63b5c47243c58c5a009a001c7a900050eee3ec819302d634ac8808c3e876b08147ce8bc08027004c7a3400b8026002a092c01302490676009819c8113004c04441e9802607a2034c01300d10ebe00984a680b7004c02d438780263f821bec0130dd504ce009813286cb004c2b24307802623c2182c01327f90c0e0098fca85c7004ca0042d3802650f214ec01328090a4600994688517004ca51427580264fb2132c0131be908e60098b568457004c5d8422980262ad2105c0130bf1082600988de840b004c5e241ff80262e6a0e5c0131719070e0098b6a832b004c5a0419380262efa0b5c0131771050e955830e827b2db431e8b64826342b42c880bb23de251c4a98606817f04f45d94059802601640138b9b0b2204945e290a50c09022e0208453067221c441e8059017e02540458393040e0c0c13183f307f639940ca8174811702fc02c88710132114c045830713fe030446a84768183025404c8453067221c402c80c11a460c1c04540bf817e04c4060854903961adc5f441318672016422980bf10e204c42908e911a5e0ce402c8453017e21c409885211d220e5441e8143041620cc13a829f03fe070c704944f00e2064c998945102d627fc1d6909e82d7010402c80270faa15bc2a4945502ae23540a841579ba2412442241319d62055c11c40bf817e20f419c8453071a0e541c9804110e2016401381311d9220cc1048eb104ca1c5c3b180c513fe1adca2a947502a22124a5b8a511ab24d841e4415180262f145dc8b5717622dac8108bdb056904c641e833908a60e4c438805902620994102815105c60fea098c83d0672114c1c6887100b22974758810301a212740b582b107e606540ba813108de15220b5c01308a6297441e8339072621c402c807300de05d409889ff0eba36649a385f9009e3e5a020c453067221c441e8041072605ac80883e71a920c0c81d80ff0452099438892190e8a12740684229808202fa0b5c33908a620f4020839310e205ac102830307da3ac20b5c83d0672114c020838d072621c40b582e10fa215041158a5d04b60a2c1148dfc84570164438833908a620f41fd82e302a206540ba80d1106620f4438833902d60164229815107f606540ba80d1045601041c68393256e11bc9a382911cad08ae396883282d701040b5822b051720f419c8453071a0e4c3ae846f018108ae020833908a620f40b5828b10e20fec1c6839300b20b8c0a88265013208aa0b5c83d00822b8419c845310e20fec41e8041071a0e4c148816b05c608aa0b5c33908a620f40208393052221c41fd8a5d0e22098c39f8017097605aa148c453067221c441e8059012e02640a882650fee1c4483989fe845711bc691422986ca26ba05fc83d15c10106229833910e2016405f804107e502fe02c88710672114c05f8157060e27fc23b80bf00b221c419c845302ae0c1c46a80c082b71c4c24e874482af3ac4158806f1c1102fe229833910e201640a182af017d050e9e58150817f21c414f80bf027f1adc30a40bf827e050c4ff833900b2114c2908e91072a079c08380bf108e29445278cef145633640ab88651e3d055e3ea810700b2009c99c90ac817f004c02c8027156a2e6c85281251762164485689e919ba26649b086070c0a1edc3c7899f1fb202fc26041438672016422985211d22072c148413f88a60ce4438883d00b2056c09f8151040a0e4c1488e90827f0ce4229883d027e0e4c1c68229018221c40a1830302ad050e114815b107a0ce4229813f2756050a09fc453067221c402c822b0026041c11489ff0d16056c5e28453067221c402c809901160c0c1558e91072a0a7418284791c12065c5ce924711e604fc2d08b8e853b20f419c82290182016443884530132538c045422982b6114c19c8871053a08a41698eb1060e39f2169c0591c1201bc0ca8fd707cd08a600987d5178a114c19c883d07260e341218b21072a1fdc114429d82b6114c19c8871107a01640a88205053a0e4a0a8c3f302a20fea14ec33900b2114c2908e9102b60a461d6811a84eb0ce402c84530a420eac748415b88a60ce4438883d00b2025c04a815b0396070c4ff88e70aee0fd42908fcc82b7114c19c8871107a0e4c0ad89ff1e5a071c1028e7c82b7004c41e833908a60e341ca839304862f1443887d502b613bc52e8229a03e2f020adc83d0672114c1c68393012a025c43880210e2604c44738e4b0eba12ec39f903b02af11bc1f9414387262b84132413d8d0a2e72071c5b30b6a038c44240b3817e142c28380b28127004c55a8b7d02b6055c26040678bda13ea028cab3172d00de13a8482804721a4489401385a60144009878121ca00dc41c837d191e48740a186230045004e0288291012604f4009829d045221dc033413d827a0a4604988390f0e323c114409390721dec049813d066222cc03b825b1f99) (ReplayFast.packedGroup 6 0xc8c26a816b0f4a0efc31883dd0bd603e21eec517163e0c940e143bf811213540b583bf0a2e0c941d684e903850efe1df8a4d05a10efe09281ff0c6e206c26a816b02aa181c4cc8a7305a2123c019850c81130224168c7a9040909960928d2a832f140431540f9887a18c43169343232601d41f982d1055a03e40b84089903613540b5822b0f4a065c28b83250386316428683bf04ca17c43ec8db114e62664044879307ba182a1dfc1970a2e0c940e18c590a1a0e8c21383230456226c3ec8637085a10bc0e58459099618844ed869119f5065e0ca8323045621b420b843d149a226c44b83f302aa065c4f58637119e14343ec8509077e1884233849e877f21b420b8897119e143444d8a4d032e0554191843d07e60e8c1d581c315760efc15681710e2612ec3a2450990361a4460988a28a0705c430b871310650efe31b881b1e6201d40e586211c661a441df89da89ab1c740dc44d3887a0fcc1658e5b08fa40449b7449d8c4201d224dc175003a03b2237c09501fe014a22dc5f1112e22543108c30874f20ac44a43a1872e06521b0c58903fd0b0611485e70bc6264c0e78d6707424612159c59103fd095631594dd004d03c60ca80d38bda353a066c597049d02de4cc80b70a16181205bc999133e449c195873a800b0014434883d016e025c04c8254816f00144349455000a20a441387a5016603343fc80170eee197425d84c50e8208bc05b40cd816600144138829107a03343bb8768819b033400b877708dd03363d2883d0eee197481484d9098a1d0413080b7846e01d407880d2800b112406680b7000906e63d3816a816f23340dc4005819a1e940598005004602da002c0cd01661e94467800484bf2cec3428b36800b1c447cc883d000a230c460873f0eba5382066c83d0166033412f81b9118623049ba94550fee2fa47cc82890936538452e804f0eba1d9c081820b1b35097e39b883d00da116c12ac7f727565152066c4490199056e38c871706620e9c957933304a90336066871128a9033605982b304c2098c3d28331078e51547cc810305821adc458825f0c6636540668289213e4efc0ad856123223702160c2b304c251547cc883d11921fdc3ae8b21281a12740218d94856720f4101425f9b861e246ca423f8c8a15920dcc83b1a1906a63bb87110ea1061e2a5859109aa2714499810f23de181a0acc01116bd04f626989c1138a12143f1832e81832fec42140b59e32258c5118efb1ab226645158a370e4a1e6c61f87eb232a203428586e703d60562059c18703862a541e3844901662db404587a901822d742de927101422d1c598921516c2211471d859114a2293c05a86470c92097c66c8c7b047a053c1b0823e816702cc09e40c191aa06e435b80c116ba2d841e3859116d21c1c74c81c3152a210c5288a4f016602d45b68e03035106e65b487071d320f1c46a81c3152a37cc2a48b6d16ba1ea45b085911086294452780b5035308fc32482b2830f2d941e3813d14a202cc677902116d904f642181c2816b02cc5b68a5119de0f1c78f86370c8604f45af883d0bca0dec2dc88290206028409f86890236081a059ca59142229444cc8cb5078e21a4059871d14ca12342478b650c6e2d7c6f9858b0d1616cca6f85b50582181430380b50a1605542938a4d06562d72059c8cf10d202cc0d48b5d0886140c46088c30ade293406081c7002d02ce6f988cf10d2112441e88c10ade1f54345881b10320c8c5b38a51145626646ac8a59149e2a541e387a70f3a2a4c392829f03ee0aec284850b016627643038b5d065a08fc1eb82a508aa061c1e081b9034a041c2cf41a9878e2d9c467886914a228ac6ac8a95089220f44608e0318f61f5483a9145133e1e74549858b0b320a9c0d442c1878e123c5af858b091a18dc5288cb50b6a16cc5278cd913322a5452090d516d20b643458b61240e0b020c2c59114a206143da93608ca30d0c1cd83ed20fa2d0a327c3431056288c528884507320f9c9cc85a688e70c9423942558e22095231dc83f0e32098454f454d9086294465a854d24b235149514529901a14a4409428d8b1223820fcc68d03f10566173828c8217056408540c38746030a08fc697023d032e41e80ca822b10f408a45c78ce6171a25bcc75096d008e4678022866b1c4c19a44ef919e13ba2fdc5fb10e918d62fd8680803b17ec00e41758bf605d2319c5fb0cfd14662fd8518804f18cc013462b8c56009a317c62f004d05c60b880268a2b145401346318cce009a316c66b004d18a633780268c37186c013416982d2009a0b7c16f004d185e30b80268c4719a401345138a26009a310c66d004d185635980268c231abc013460f8cca009a304c663004d180e33080268bf3197c01345118a22009a2fbc9a9004d16762ce80268be321ac01345eb90e6009a2f0ca4d011507e631c81f88b8b00a42e2428d85720a32044c86b0111177e690820481870cc406142b390ee0aca2edc0951ca1032e43880ca822b0eb408a45d78e322be22eac7c30f610de6202837882f711240bd45c7911a3a22190c3ab0641170e2248c7681c303840e540b18162145a2e0d3eb0409168e4368c6a8b3f01b469145778bca175225bc42d096d115e2c5845689f70ee448640e78052039a27ac01109f50d6607a835881a703d406941e589122502097c12f09e9)))) (q (q (ReplayFast.packedGroup 6 0x8ac14e863d0bd6009a0aec78513ee0aa493d80bd016e0b6c141815d060a2f240ae85f9002202f405b82db060a2e741678bc082bb02f405b82db0c6e019c263825d108e07440ae4305817a02dc16d8637258a07443d28e3a85b718dc102850d03fe06e479186a10bf10a0e1ca80cf0e2627dc15491ff27be0314417882710421e1427a8637017a019c1c78257050648043d2800920760fe46f08cef0ca221ec5b642a98c6e02f405b8067098e179403481b904ba0744421815d80d22944527815d19de329c9d38db1282a1a5c0cc942a84bb18dc03481b904121e94747800905b605744238395153506e610281251e4505760348a51149e33bc653887b21a502f63c289f7098e245c5e8882f1b3a173c0c08e8e816f0f1c0088067016602dc0dc825d017a05742c893a7108a294473d8e3a817b004403389f7167e211c3d48a5108da33bc05e415d84ba06e400880b300ce02dc1e389f701160574633425d837200440598067016e0f1c045801103fe16440c9870700ce27dc0ae921f053906e600880b300ce02dc1e381a90b2206e40c9870701160fb4942829c837302cc1cd8b3f01161c1c3d483ed250a4b2a0d4c1ff07362cda012c3250bca12444218229000e06540ff822b024a1f5c2c884e70e0e0092033c78500220134033415d864a145c5998e2f0f52294471d8cef0c6e18f41bd8ec0816f0f1c1028b9d17822d0c2c8839b18ce0206192806d81162dfa003c00703721ea4102806d02a6072a036c1b90f52081400381ff0b1201b4040819317de143405b881f10da17c435080d19c4a145c28687d70e0e097489782c3038502de00381b90f52299410240818f4a001c0dc87a9040a01b4388883f03521ddc32e93d10e8212ac26284bb099a03d404080b701a217c42fb883281a306a428681ff0d42265431b8c22816f0efc1178274810303d443694bd060a4cf444d83f508de182433c801d01a101b60dc87a9040a001c3d2809907ba020441f87111fba1ddc32e806d04c21d0426284bb01fe03d405b851710da52f499e80d107f102de1e587a504ea10646fd899481030f7428687d903721ea4102800703261a0c05b858103fe16243d28517083e020431b86090dba1a8464b8a7514e633744cc86050a0215c4266902a8103145c38385890f5a08a43d292911cce4cf40e184c50b46140428886a1192e31bc53983270652266451586050c161e8c322810f127625b40ae8081055102de0c983dd0a1a1f6400381ff0f5208140dc80b714ca1c1c3d285f106761434350895a816f064c38383dd0a1a07fc2c487ab0f5a1ea41028007045218dc30486a1016e44421eec1b90f5208145f7800686cf18242f884ac80db1c44036877909390cee61481c284bb143413a8abf0486080a0bec5eb02e218ba0afc6030c1e01d207cc0e5072e11ca054c855290e0d9a044c70d0e1e039a003c4d502d6001c28687a9040a123c003850d09aa02241e380a903261c1c3d687ab01f103c62c58605224e142c07840f98456072c31c858b032608a40ff812506063c2c90b89f51482449c4ed85b501e312d40be833a815313540b580070a1a1e943d482050cba1ddc4348711119e02a2036c71110761de41df84a504b6261c39f87f70932310403680f500860e4a003c4d5011203c40e583dd000e070c07c816b024a1e940af81ff0b1223d412e89da81f308ac3d286370c9a18e410285f12469001e07881cb113e13543d280070a2e1ea407c820484bb329c12e8a40800f001c26a846707b912b62fb862a893b20fc12d839088cf020c0b542f788ce208417b44678bd60bdc417850307e910be389904487bb022407881cb03260996383830314ea0992168c4c50976027e996809f08b103c607882d084971c1c6bf9419049609321dfc7151f7d05fe178817e81e313540b5808904561e9407884172522188c348801107ba064a078c4d502d60c3c1df851709aa05ac44f87a5085e167422d85f11136109c618842b08c624c426485cf01e204747ed92b702cd10be044822b0d220f761598c6e877f145c26a816b085a227c0528930869b1c443bc860c861f00440c941ed8c5212720a1c1ed07a904c60458516821f1eb43d581ce81f304940ff822b0a1a3d7c6d886370c49022640d881909aa05ac11582290112047407c81cb0262145c19683250386043c10287b70f6a19340a181ff024a02dc4f48a0b14e61a140838d95061e14320a1c20503960f1c286822b0c9a0c940e183ad065a047440d88191a0a0d344f48a0b1fa212b440d81ff024a050c2ee410f8a2e0c940e183ad06560cb40e5811d045608a421393c903620f5406a822f00fa121c242892d03fe049408785f70a2618840d7c5f104a9043e40d86391da6276c66c8979234e181c0d7810e826303e40e5808909aa08ac3d2812502620efc168434d9036206453a8a73189233bc68285b510fe0d340e143bf878e14342f581ff02d6105c44d86370c420f546d88625038504c604480f903960c8c1158639026229342e181550a1a1f642844131845603e40e58639011204940ff811d1036206411482050116143407489e9141629cc09891a7061f4aac2568e2d061d03e604484d502d61e9407c83bf07ba4a4416843dd89aa05ac04480f9077e105c16843bf8646145c19283ad0386484407d932d26ba13244b340f98112) (ReplayFast.packedGroup 6 0x25601090cf02ea025481d805283a314540e843dd92d212da1ecc0fb06eb130c270430d80e615da16ac82302060dd4160c253025104de5de87010b3a143408188230b0e16a455e81370d962f245808b5b0526299c80392cb0d2a2e045288845072a094c16542939dde35344a28725068e211209bcbbd0a1a0d0c2c3813702322ffa09bcbbd0e02143441487a716022d6c0818137082e494c06d805a84d3098409441e78d22439a0e4d30b027d060e40d83d90c0d034e00382290f36060c3ce40a58396162c00382291286251448d8a2f13ea10dc3ce83b30c8a0722005c00b11b619dc2d5400b8456002c34880d2801708ac0c987d9014a072c0038229114629cc4cc8a2b241e0a7c069800b0b1618e419181c90c0e145c0aa886d082e0fe2069c3c70456143405281cb0326001c38382290a36034c53a8a7319ba28ac70b82690b0e17dc4cf81ff024a079c04d86e50bb202ec26780dc84d3064c00383c70a1a034c5398a2b1c2e140453a8efb1dde18842f887070c561a2c14981c3084e226c3e3816b0e4a360465d8269008a08e2149c5f10c42064c00383c70a1a034c5398a2b1c2e1404315868b0fb2483c53c8a1114ea3bec4c48eef045602940e587070a360b0428b8f5f0f8e05ac78387251b0232ec11c820f04860c4402683c305250b0615182a7219a1fec16040d3878e08ac28681931a5a07fa052c67b061a064c03980a50fae19ec003870705aa0e345398a2b241e0a7c06984c30bda0f742e880fb03850f762c38831219a0f4628b83bf887a294a16ac67b0326123401190b305aa02cc0b5853d0a2e0c940ff85911bde29ec2f684cd047201347f2438d8456289c286430d8b3a034a052c67b0bd2236c0f180a50a7a0c321bdc4b9123d0cee024841107e200742f54319a84a20c4a4f42c98c860b220a4c9db196a312466c8a0b02910b3e46d82cf194212f461a41218c9604842dd430d8bd24f0c6874305810a1ab216dc7e711d50b3e46d9427113a0c7c6fd42a98fce0c6214bc1e3052e1f2a14ecd5919de157214bc8db04ba1f3c29e80a484df1a2c29c425d863e0b84a1341d38d42190c79141d18c2218aa0ccc413082a27ca0aec8690a5904f62158112825b1f7c42180c7223a3e7452b858d0b12163c2ab869d183604f2052c8db1bf61bea02eca4f194e295c7b58a51145635642d487d9114a36c40db93e90e021e9c39186db187e3b6c37382f112e9015e1a18011004a0294079805702ba24c44238a57149e29647b58c1b194e33646aa8a11207e01740348db1025a000ca0a405d8f4a06646028bb516b62f0c5cf8b451d363d7c3c88f190f561c1c742862309a21a140a7868d00b906663ec88a51b62504c0db8707233a1fcc1f7415d80ae00940528011098e17940a9815d274d059e2fc859d06f50576079884514ae306c027812d0e0e1f5c3a684cd09ee15cc079884514ae306c383874d1ed6293c3d4881316b22f2418a83d0825b1ea45e04057804a0294079804f0022131c2d480570d8e17940a9884514ae293c7b58ca7025a2f0c5588b9916aa2f043ec8a630f2247dc64b830d1c7504b6079884514ae306c7b587070fae1d34266849709ed015e0798847149e329c02b8bc30223504c6d8405781e61f5c02b40f386860e641f34057908a29646aa903f14ae306c7b58707068624c40798bb516b62e7c5a2843b0f321d3c742880d0fda015c13781d281e7293c6538a5114561c1c6958f73241e1e6c0db82f10aa62392052c343002200942638229000e064c0ca81ff047214343eb8397014a03cc0a9822b024a0f946968abf197629d4123824904de24dc77d8e8500ae074a079c50d000e081416d85cf0ba216742f2861d0455029601282390022064c00384c701aa033c0a982db06f620b40818e531e4202943a240cf8fae14340ff8195045604941f28d2d157e32ec53a8247049202de13789371df604b47428056814b009455d8111033e09d421e83f0804b004426389f7019e1e1405b8a31014a228406a815d02ce2f443a187a5059a083c07980250332064c0e181ff024a1c1c3eb848d0a1a36c453a8a7313123374515879b0a020a5c1ae84cd103617620ccc025019e02dc05288a102ba059c16680f3090e05e426387850e86083c3d28fbd17a20354008806713ee28c443b848d017a3a9c4238a51149e29646ad8a2b194e35541ae903f10320c94193832908aa268420782bd03323a6c3ce41999b620664a3740258022019c05b80a50f0a131c0ae8bd113ee28c4012848d03a22da45b7805580aa3e720e8c1a907362d1459f90a9167500960088067016e02944508785098e05745e8811102ce1e944fb85c91462064c0e181ff04561c1c3eb848d149a14341f68d2d14ea29cc6a68a2b0f36140401285f1004d057605b80a51142033c413871301e64f7c16688951136118c95b40bd96d22dbc5b08b651afa212a05bc01100ce033c4fb80bd016e05741bd88a100d204443ec81d10dfa2084413882f0e264f7c12e829d000e064c10281ff045606e431e8d2d2122009a14ec069108e293c6538db1282a0a0e001941284bb0e5412e8843149e0e34653905c84bb0e54102822b037218f4013862f071a159c71241d18022019c05e815d1142044405b89f706f601a43c284c702ce5034509853712d636c41da8a7514e63534677887b1086)) (q (ReplayFast.packedGroup 6 0x162c383836b16de3b5c527884901e60e6c167c4e516890a360bf808914ca17c446d814b01d60dac1fc836b0fb229942f8881f1056236c0a582670756043c0e2858b1086293c6538cd9031e51ac5288a4f21aa329c66c818f173107163ec8b8b28722d7c4218f9d064a294452b8a4f0d4a1a9c88e8a2b1836329c300919d22ba1e8c15389a4831f1a848ba8de71155043e5ae8b7b16e21c1c7ce858b1086447435286a714ae293c1938c1b194e46742c28f72821b109c945408982fe29942f880eb05ba2e442c588db02962e0455e882b104e2e7c6dc8b5b059e2dbc08c81c5109229445278cb51ab6266451589fb133e336423691650e1e022408688e9031d04363bb82e5054a175c08790c9097602ba044c6a308ae42b4044810d0519063e309869f06dd043e22684c1021e063a1b7c3c1087e115411e86411d6d0b760bf8a650be220ac46d814b1b720fe4167c8db084e06c41d1823705fe078416e42978fb23b3c72686db1ee636c461f8bff03d60bc415d83d711ad0a065af89e727b108fe65a8d59084e267c19184cb06de18dc10793d31851007646d801d00c505fe14080eb11b637440bf872f177a2f0c74d823f16de0b3c42481c507360a5c5a242cf94a2293c6ac8ed713fa2e045ad83ab05f908fe0758b910f4e236c2138299279206c41d180d5041e0bf465e8c4f1702285450e88ed186e29046618c3f09960cb4151823e82ff0a0407587d9074e210c5288a57149e28ac7b58c1b194e33641678b671c062da45b0849d1d9e2ffc7b98c3f15ca05fa167ca4f194e29446e888db059e2e245cb84910b124334304806316f10b3e5278ca714a228ac167858708a617c43048196859f29448668094852f17cc14b82ce874f0a043ec82990362083c4218a51149e35646538c9709224ea46278b98853317c43048922850303ac20e8281173e1cbc5de8b6f01d62e4446d87010f4e0e0c4248395038a0e6c17e825b168a2e0408c8ed723a628544ed8eaf053218dc36a43838e0229445278d591dae27f45c080db16b50a0646d845b072a0bf4140841d07060e9c5cb8b6708820e6c5258b3d020e21621d3c0eb083a116c46d839505fa0a042298499074d12c63508e2d1f0e4aac21988e524e20c4a22dc28108b612b65cb84411545116e14080eb08a6116a140c41d0c120a041ca84ad16ce03cc1cd825b05322cf2256c8db05020e5417e86090be21074075884314a2293c5158ca7074e12b424cc49910850e9e4218a4f194e2944515914b093a2d745ff8f7307ae30fa14cc8db0efe16ac02682cf05321f3a140c41d0962211c5278ca716ce182441f88db088222946d884330d16018c14083ab24e217d42ac83a70a6e0d9a258c847149e329c5288a2b0c1217c422d84ad8b0e065e6d886db0d16065a24ecb5f0b122d8222dc41d108e116c24ccbff064a02563d3809488b7211c5278cd9194e2944515914b1c062d847678bff1ee630fc10c817f9c5a07ac1eb82bb02fd114e2c59040883b03ac46d8427107e4f240d883a306620e24413838505fe07840f19487245e013c4ee8851185213e437486ed1bfe136c27b401d8cf2236c00e841c81d7054c07543f990861f645278ca707f2325c1898b7281d706bc46d867300c603ac2298dd10bca062422d8119173e2ef45e18e9b0b221e9c4a191d301e2305460d84ab053e3abc8ce85c9041e090c72c445b8fb2210c5288a4f1ab2329c64b809d22be4f5a229c0eb035e236c33980630bca0d3c1c18b5b02322e7c5de8a3b16dd0e0e140884319520fe21a7c189070a4e0c6c8838285c33f6c54280f527050a061898b791eea3b3a075c673124630a40d882df01d506be46d867300c617c42ce845b14ca06441708d09186206bc433422598ce2e2a078d4710f3901ae31c858b0b6a1b1c114812500d603c2109c007253d028e1a78014805b32d42368c610059008666c8b87107a02cc3808bff1dae3b3c1918b710e4e114c12d8b831dc2028c0108eb08213280c112899e806b18e408485b30d1a00d4490806b04250996073828106b9061e31c85b30b6a1a3401a868520a61d2c0c341f78c4e2e7a035c64b00d50376310889a817708ac11481ff024a09947c88d2d0dca02ec53a8a731892337451590b121b6483c3cd84cf03ee0372016cd59005a1ecc65a8701183e178c4cf83290aca16dc1a793e288df18ec2fb402d9cd211ba015c69d0d36229409682f5064a2392014c02d005200ac9338a94892f346c550441d90da107444b4491972e1bd464b446f8f66073a236c58b0c8a4c32233c5130a89118e0b786150c5d0fa692c83e888770f5c72a441f8062319a118c23106dd0fbe0db83ee846308c46fd4415839607fc2c4841487eb14a420f43b3887e0dcc11e84fd09623a920c0cf4914a102565288a57149e35645158dc91ed6329c3d983f4803b1074199886d1bf618240c0801d012a03b41d9442b8c2a005a20fc3e9102510662c586a509e619146e54415a5b206521facdb11ee61f6476d81b707e9104e0198b828767521c42a90ce82fb17dc0be4031864e00c2103c229000e1f5c1d94021804203d438c83c7006a1a142668107040e09843b9440f8e2252f21fccb6100662dba029c0530b9d0fd60bf8c3e8437086c7f541879242061a1f6cc9711461a445ca4053804e461c317401d90da0ab429880530039) (q (ReplayFast.packedGroup 6 0x2fbc4678050804f2fbc0154023801e0084246863717de123c05988cf10d20f1c44f91a105b21cbc224802b02f606940e08037075a0934105804f01e61d244238a51149e296465a899919b22844011818718fd008e3458b830bb21ddc26680468043003c05988cf113e022407980211ba2032c05e844b064a008c3978bd88047003c05988cf0042032c05e844b064a02244348dd101e6008c0c8867307fa30c42a08027199102f600788cf00420146434883d089223047258be91be5008600780b3011203cc0ae884914b228445278cd914a2266465a8d591be621a441e88cf089223042b791a1002e06943a483c7079201442c88187017a00845c440bd801e37cc434883d119e1124460856f2342005c0d2815d0e92022405980f3109229446ac83c9149e336465a83c700a2296450889990b22061c34585d90512071c2f08a5d03821f5401181030f4a128410c91f71e621f3c2bc88990a8207941fe93bd064a0a42044c00f00b7233c4348449107a00ac09f83f70d1214d4017c7331bca32c2015cdf310d220f4467844911822a241d582bf1be5009e6ad899f06b6161c3c6400f8112009c5da800f084e00ac38e802f1722016c5ad884314a2295c65a8f6b18364f240d880d5045e08dc13f85f703da17c444d8f9904a23a6c1668bc31e3212243c881210f3205e4000852680b700ac161800e805f00ac0078089004e2ed41b781431056207c2f88b45021a2d6c1ce884b149e33649e481b101fa08bc22c808f09fe2e7c78b84f88057003c013831b1779003e0138089001e00ac60280c70056009c0448c0506720efc55d8b6f01e621245288cb5082e003c5da802f1722162c31c92031eca2d1425583ad100e04543a281df059900be01580270112301419c83bf053e2dbc0798849149e33645288a2b133229340aa843d082e21b40078bb5005e2f0c74d920f0f4a226c31b8daf173d00be38894bd013a040c0c586848057003c0138b6f01062f0c01580251086293c0638b810e5e1172015c02701122ed45b7800f0f0a00945c8858b0c72210c8348b45009a07da007c02716de02245de800f0056210a007c00f004e2ef45b780890e021e9c5808b5b01de1dfc02d400f804e2ef45b78089168a38bc007802b8f4e016c3978382801f02240138bb516de2d147178a591422295c7b58a511ab20e6c5de8abd0b5205dc09b87a713fa3b3c255805b16b6085c1c1881b001e17c431181bf0b9e3f8c170400fa28a0bb45ff8599001d009e0448181004e00ac213814327920f5406a87c7005e17c406e402f9086293c653841307da09fc9a6402b9bba00ac0c08089018e4e0404481810056031c01780bd01061f6445186971706504ca358aa10225043e20b843d149a0ce40b483bf059a3d7c0f68233055a0bda017c02f011202f401581810106031c5d794670e0e210c5288755133d00be01581810112031c01740bd8056009c0c0859d0c46048a017cb6506262dda015c0890fb2210c5278ca707d9009e0c08089017a00ac16193c903620e8c42a822f046e00bc2f885f703da3e64013862f0ace0a2423b8e25281d00be05e802b27922154526818101aa0b0c0448f6315522cec9a68b8716a22ddc2c5839d0fe2318c8738a57149e19047b58ca70f2210647b9402b8112060401582811262211c5278ca7005e4de4063ca4d06720efc0b4816f059a3d7c0f6861b0c2e0aac156801702e2135c217402f811200ac498802f1ec62dda017c339077e0a7c7b18089017a00ac1408847149e329c5288a2b12624d3412683a71b6217f43d2879e8057022405e818104ce1f640878083005e031c0158a9516be2da45ae88430e0e3e7452b8a4f025a1a7434d8c1b194e0cac6c2915d134900ae0158325023605941cd8e2f15b216fc5288a4f07fe10041e78437086a356c5158ca71dfe320c922856b09e607bc2914165951a044c59f411b864a2cd41728b8b1c5e16fc1128f9d14ae10dc21a86970d36306c17d8d850b362692015ca9916e22dec2ad870714ae293c60d8ca700563612063cb3b16ca2e1c5d7946716ee0e6c3838f9d195a4c9421b8435045a031a089c7070259043e0c087d904ce022405e8083005e043c0e2858b142e2cec5b28baf28ce0e6c633402f8f0a0eac20b843d149a0ce41df89eb1152388c7a682b10226094c0b2811b005d093659d8b65249e2e1a05ec181011202f4213833105864f240d883a306de4264117881f08b2023c008830909fe491c23581bc817b0604044824d050202f21d3c08916762d945c38b7701ca162c9478f5e86df10b421383dd113502f60088057017909360128181811209340c0831ba5f206c216ece25063506060448181049b4fa4782418186de02240c0893104ce0b743ec8dd11086285c5288a57149e28ac60d8ca722ba3f449228db107820cbca09895f139e09346c0418181121f640c08ddd28de228a0c0c7d9087a0ce4529829f0302210a1b7c089175a4d346688b650e022c045a8836f16ee519c5548b951d9e210c5ff8217149e164c2ca8ca7090a24ac29288a486df10f419c80db14a62ebc14f8843208e483a015c7df0056228a172cb3507362d7a16ec843149e329c2578f72851b0f3c7b9417f875616042c1817e850348541f3417f9c4a17d2075c2811711022646d80eb02fe29940a585f101120a345c88b811786) (ReplayFast.packedGroup 6 0x2ef40058bbb155a1b1c4238a5119de41f4773812716f2036c5a98b9701af211c52b8f6b14a232d4527858911720fa4492801881a3002c079839b107e036c1c2833d04b61c6438b927106b210cc5a2865113de50b2067c0bb108e29445158d59149e00840058ca717921ca414b40bb96de2d9c4218a51149e3564515849d194e0a5a010c84714a232d46ad8cef1f5a02ec6ac8029004102ee40c80ba8197002c5cb8bad05f22eea063c64d06920d146b48470817b2eec9f38e3e8043008442340bb902e1c14381804b04c902d600580db16fd02961ad8d931105028e40d8347069232fa04dc00b064a04c2048c409043e241203fca871afe31a417a85ee80c7102c3cb8cf480a3002c0598325007b022c5bc401d803a2cca015c3c7108a00b4528402194a2307c01040238dfe1fcc4714021908629446778fad1ab225f499481cf0bc64474194856501461d62007c00f108500762018ed725dd00664238a4f19b2329c7168134801f03a4528400b803200ac1b5802b0032054c00781c3001600ac00c8a65111232842f8800f11b6052c28b832517de14343ec8827004600740f183ad05fe1d040ff86a10eee014200ec02b1bf60adc31b801914ca17c446d814b17de14340118239032a07fc1cb8517064a072c11486a1215e38d4052821113b61c344bc86130126449a005c00f038600ac00c800f17de143401081e3075a00f44ca801d001500f6015801914ca236c011888b0079007601588db003a2272010c02b003229942f8800f0396162c46d814b0a2e0c945f7850d00420b340bc80630326014438386a7128a28b41034063805600640078021059a07843e48a651116003c0e5819501ca008c11c83970056006453285f10b16236c0a58517064a2fbc28687d9103e20ac3bb81ff0d4205cc6538cd9115645d4219810707264d2424040218396065401182390056006453285f10b16236c0a58517113a0ff407c870703260076214802b0032299441387770279006601580210032109c46d8191103e19cc6148319004606c41d182df00c5006601580210532003c0e5858b0176007428b88db0a1a1f640118387000e05ac11481b10746083c00c87251d56078c50a8195186e0da2031c9dd25c204a2010c02b11b6008c03f867300c6008411c81c302d6145c19281af056629ea03fc00f02d6072c0e18023047200ac46d838713fa285403f850d02ba1cbc76b80cb0a2d01fe0078023047227f450a8c370fb230fc14f8361004608e44fe8a1514f63b5c19183d080030c94072858b20d22124322864114a232d46ad91450b6e45941ae80010ad901460c980130e0e0292023c7070f3213043cd402b801e08ac02380bb0a1a01443488db114ea312401581b1045e4f2406a83a3066207fc2c8805b21320dbc047801108b2207c43684ff01a2064a02dc1ff0b2208ac89c81ca80a3003c00380470176143401581b1046e08bc9e480d507460cc42138023047217c42fb81ed1f32226c0c981250f8e2afc0488cbb04da033a023c02b00a21234007819d186214fc6f98869107a233c22488c10ade008c02382890e22297403f4051801e07fc007850d000e1f64015822b00463a845398999145609d45268339018e05541df8daf053e18e4907830f039500ae0078023047205ac0158869119e37cc05d81c3043a001c1c38725142a07fc1e3859102f63b5c0e385e10a2d00ae007816b0456143401581b1041e001c1c38eab1d4207fa015c00f0a1a05ac0118239038609d419c83bf053e1f644fe948b187d009e34b8aab108e13345278ed90ed1008e00780230056009c286402b801e00ac0e5802303fe0eac02881930ef2051435d8dd514ca041c04d822a80a3003c01182c303861f6401581cb0e3a07fc38380510d42016c46d814b0a2e0c94052405b8d42227c115838d0c721892028c00f00460b0c0e187d903fe00ac0e585890be22994092810f225e145a015c0250047003c011805b0a19008e0078007005616a41d5816b0046064c37f81ff04ce01442c886a1016a236c17e8517017a070c21382d5066209f484c8576817b001c0c987df064a43346f780f11236288c26882a7054a10dc06b40b58d42001c0c987df113e05ac37f822904560e3455f83bb016a2ff41f28cbb14e629dc0f882ef0572133c4cc8a2b1ed609ca028c5a9001e07fc0d7822b024a3a845fe83e514e629bc028402b801e008c0c987df02d61bfc0ff81cb0b12001c015800f03fe072c0b5802303261f7c003858907561bfc13388db02fe0bf428b80bd0c120a6461a81c3064a433470380f113d2288c26882a7054a105406bc9a5026502f60ff81cb0b120eac0b586a1014a0c8c19281c303620e2411f881f13d229cc0c740bb801e109c0ce402b845607cc05d4023801e05ac0ff82290e92008c115802b107e096c06d850d0a2e001c1c387d91d420e1419e8a730e321c5c7059383145602bc21981070db61e746ab82a71515008e00781ff11b6008c0ae81c30a1a0eac41f82fd04b6145c192877f070a0cf437e87190fb2382c2198e2509b61db42b4856f06da0d9a044c1dd088e120a028ca2b0db5008e46d83b7084e035c58c8c29105608c2007c00f10d200840118bef071206c2011c00f004213bc85983c7004618d40d093c88047003c01083a318b242cc25385c68043003c0108023008f))))) (q (q (q (ReplayFast.packedGroup 6 0x2cc08486c70b52356449c80cc810300a400a801f01660424040800b0dfe0f1c5ce859117b1020600580808213002c36385a917822ac423a40298016007c00a802902123cd2066c6ff108a29446778fad1ab21ee479c87471a7221f42978217031a03342d241098b521b1c4228a511ab224e434a40eb8f8a21f416387248053002c00f8bc10dfe2f245b6802904ce211452b8a4f1836329c721800b17822f244228a4f194e295c60d8a51157243ec34c90e7114a06dc33a89b1173a1fcc1e0895f1456325c12583b0805300a400f86c7002a16a407587a91ba221145808a5115221a52075c7a9003e2dbc5b48b4722ee211463c90e702ae29445278249048e35646778a2b194e3a9453f887d187622941e788d68053002c00f8b5916da211452b8a4f1836329c0058bc10dfe2f243f98e4321f6439c45281b70ff6239200fc00b003e0f1c0148bbb01d6022c5d640eb8052007c0598cc900162eec83e8b7910e214b2014c01f01660f1c00a85a9108a29446ac8cef1ab600a407580fd80361a52075c845003e02cc00583c7210203760368591173901b6005806c817b002ca2a408b8f52022a036ca4f1dae01b202ec00b1739007e00a801f00ba2ef40058bc9108a29442d48abd00d21b1c34a405d817a211402e8014817b037405e801f0d8e002c4228a5119de049c6ac80150b5251546df8f1f135a102c2d288f70a5647dc83a844081bb02f44228a51149e35645158ca7019f002c5dd942925061b6c6d88f7305e2154c97281b70ed502f600f80150b520374067884514a233bc7238127017a211452c8a11149e329c52880e1155a2eb411e863d0d22079c9b082db100a506a05ec01b017903a606d8b7281c31efc3238e3a81bb00542d4801f0d8e033c05e84ac819f21145278ca70197002c0198b9c817b21145288cef024e391c52b8f6b1ab2398c3dc8f3922f2191c13d823d049e25fc4e989b70af63fac8958815043a0aa205cc5eb08c5022e720900680a30f8c670401f80162dbc5b38b6d002a16a479c884514a2293c6ac8cef194e022c05c800b16da1ee443e8a9501b62d748ae801f03fa49142ea88a6803f002c5b687b9152a014400f40b980162a545b683df01b62d72045c00b002a16a45b68a9516ce2dbc5a380a30b3a3ce44228a51149e329c515863701164e2c05ac5eb032d022e00580150b522db454a8b67168e028c79c87b9108a2944677887d1ab21b1c04540a39e721ee44228a5119de21f40c68e6307be006c323840d108a295c7b58a511ab20c5c2d68814811731ec00fc18d0e4a14bc16384ea802b002c00a816b0386007c169808b001608140e583c70c8605ac0c986ff0f7221ec5338eef1a720d1c181408b801608140e583c70c86064c37f87b90386286443d8a671dde34e432c8365005b002c045401f801600540b582050f72072c0e1802d0456193443d8a671892007c1e39203032a3e140a8402d801600540e1816b040a007c2de8449011649c428b823901422ba40ca401f802a14340b581cb0386007c5338a611dde00b400ec00b03860074102401f8016007a016c1ff0b12036c1c285170dfa3b5a00fc2050f72286c00f402b887e0b6c6b0912a803f002c10287b9257621f428b83fd0bd610f419c801f07e6285414f8c372505007e005820501b6007615a8238802b002c00a801f003a2e1c5c78241078e18f4070401d8016007c00a801d155a2eec9f38bad16ce2edc421833712fa294465a8cef1d6e21fc03281ad049e00ac06581408057162c084402185ea0faa00ec01f002a007401083c70c863e32010c00b1a8601a4421811f092500760058015003a007c5d985211782294437f8d59196a33bc3de8021050e1ca405c8dc9133e0ca42b280a2804300b41e380e8803f002c3a4802116be2e3c00f800b00422e3c5af8015108a29446ac907d01d602c2010c00b002a00845dd93e716ce00ac07980db01622bc45cb8a670b1201441ab402b801602f2010c015003a0084079825b01a20cf42d3402180560054010801c8057002c00a801d0a42294401580f3016a0c94394899f00a31bf41c2402b801600542908a51003a00b41e380ce803b002c5b6917316c90056005801516be2e245c787b9003a24241208b01078e2d2c4f38b71064a4b2c5338453128900760058015171e2e245af8749003a007e1cc84e3269d00760058b8f16be2a743638474802b002c00a83c7003a2eec00f80511ba25154164401f80162eec1e38643016616f478f8a671a9a02ec423401d801600541e3858b11aa02cc06e802b072a03cc1cd808b08923744a2a801f0c8600740f18de5261611fc18f86b71c2610c4077c1a30ffd007e005802b002a02cc079883d072a11242ac88d507362d0c0f18859009a4abc2f9847f228e067c00f40dd802a02cc2de802b01770e5495680f28057005401580b2802b002c06e80bb0d8e005442280ef14a2295c5278aad17762ef45db8cef1ed6329c83e8ee7024e01949508cad047a03e645181b7134e10e4042c08522b60fd200ac00b01ba02ec079839b19a617cc0f1811710b201340fa8493020e03542c48307002a133425584f70b02160c00b832100ea067c45440ef804203a6005884514a2356449c8a4f194e295c60d8d5b1d0e2f245e088a502da228c3de8e43036e155c1d9918511c9037605d80d1019e) (ReplayFast.packedGroup 6 0x2af42c8824f0fae3a1420f4185878e000c55e8b9f042e2d6c4228a5119de049c52b8c1b196a008c38e818517223b9c0328061137a1f5c3cc8e8501ce12d412840f98fbe03e210bc3c70046000c55e8b9f04ce21145288cef024e295c60d8d5b196a1c740c28b9100ca1f5c742935504f6093c4ac8031264a1c2c073822306b907962c581e48423049c0328ee7047908260db89a714020c1421c4039807208165b480558166000c5b74039804208144228a5114ae293c6778d5b20fa3dac66c8c8316f62dcc5a481270d8e01541e380a11c8e16440708b33039e1ea43eb814f007108161028023108a29446778f1f004a190c0e3420580420f1c36380550fde2dea02ac84514a2295c5278cef1ab641f47b58c1b194e049c6418b73170224ac3ef8cad00aa439a0dfc5e903c616740cc8114830b059c010412d8d6e3852088c4e50041022e355914c80430084421811700da00840fb404d970e190c1264021804202cc1e3804d01160e6c59d8a8d0c7a06a4421868d14a2293c52c8d4d1fb24d8466c8a110f822c7412f408b804202cc045884514a241f40168b7681170084031c08b078d0086034802100062da2010c069009a00841cd8003167d0086034804d0fde211c5288a57149e29646778f6b1836329c6aa8127289640fc010916f175e2e5487386a900ab1aac47282f5010a1d3c40c8062804301344238a591aaa40fc5278ca72896294467781270fde40dc0888847149e329c9228a5718363dac3ef8f9d05d2413434e823d11ca2704010404d809a015408b80f3108a01b40268055022e03cc063c069030e052c873405580aa00b40268055016603cc0c24055809a01a406380f300a9031e034804d1262031c5b28aa922de2ebc5a890e7108a32b45ca86ab14a2295c52786a911ca33bc7b58c1b194e049c742889100c60212063c06900aa211c5288cef206e293c653811d009a049c0888847149e329c9228a591422295c60d8f6b0fbe3e7482682e90d3a2a845a684bf00c209244e283ea809b031c1e380b3005a0134084810d007a017419288430b2244745288a4f14b21bfc65a8cd9142203340fc8067021d0136096804d09c62dda026c785009a019c4218a51038e41f43138b72825b210c5288cef20fa2de400d8b76818f01a4063805580aa2da2063c1f700d207f410283cb018e2aa48b78b95175e210c7ce8a5114ae293c35586a919de3dac6538067024e512c4f388e512fa0212063c1f7040a07f40df806900ce279c42180c70c9a294408f8cb519de2a845cc887f025a0d4c722420583fa01a403381f1108507f603481511086293c6538ea102ed07de034814b033d06fe0348847149e329c0df81f3850636c2009d2150742070a003c1c30456064c286811b03e633bc515907d0a2e001c009887d26c2483c1fe85eb079907ce0ff822b10b614320b7c8270e26095431793df0ace389495b408d8bd60fcc758934302de02340b841f194a241f40f7c1c516ed01b61e3805d021a1644383806c83db100c8fe4185878e211c5288d5b20fa320c5bb8b730d1a06120f4c45303fe01745b08b37170607963218eea838f071c5af41df8faa439a056c83f0159057e0af83c482d317ac26284bb2686464c76f81691bd205c20eec5890e0e32d451590d51a1638d43cd8327065214ac2458526838f043c83e8b70838b2dc401e811f16e507065278ca728de52144514051949e329c348863d00a106fe086814b1a55065e6348d2b07de35fa05cc5e501b60eac1c2833d069e145c7f381ff0dfa17e4192843321bd005e19c80b90bd6095c12980171d6207440b84091804614340dc86c7038605ac08d8229002a16a40ff800701221a5451a8a730fb200cc6d8892b101a16742fc86ab22b60dcc4bd86c904ce27f413a8a150bd630dc0cb41b9804608ac08d81b1078e18f40e18007070e026c1598f7e8363008c0d7c1ff0a1a08ac0e1816b02360e1c750945b0f7229d45398eab1dde0d8c83a400b801606e20d6c00b0bf5068e00586508343002c9d3419f80160ed20cec00b2105016600580588083002c02040bf801602fa0c8c00b03d1063e005828680d3002c034418b80163f4a0c3c00b1d0d06060058e8a82ff002c2ef417b80160df20bcc00b0e5105de005849282e7002c457416d801642020b2c00b02d902c600580b082bb002c2e04157801652ca0aac00b1e41054e005824082a3002c6a1414b801650520a2c00b0a41050e00582e2827b002c1694137801650a209ac00b274104c600594808253002c3e8412380162ae2090c00b0411046e0058204822f002c5b6411380162d0a087c00b171d04360058bc08213002c5d940fd80162f2206ec00b086103360058bba816b002c3e5408180162d6201ec00b16fd008e005808100462eec5b3884514a241f401e40818016008c5dd801f00532edc0018bbc8047002c00f802900460f1c0408bc101162eba052c5c90b9a18dc06a80a48103002c00a85a900460f1c059884514a2007c6ac893901021bfc06e408199de03f2011c00b0052007c00a80691a863cd44228a51149e33bc5158ca700462f0483e8f390036420c31b859d0169008e0058029003e01a479a802325d63d6a011c00b00d221145278ca714ae306c5288d59127233bc6a18fad206e008c4228a4f194e1a746d84029999202040148015003e)) (q (ReplayFast.packedGroup 6 0x5c013839501ae1ee42f485a90d8e3564677888f15e218dc3248647031208f403082dd13a626f42a3857b1fd613cc1388f871e66205206bc5e90bf2062416e80958c2202162c0853880ab005c02a8083002901565b08027002e0cf42f2927127060d3c2198107048a17e2026c055006b009c3638017003e1c740118095006a2dbc5a28abd173e2d6c423911f14a2293c52c8b81196a33bc66c8d55024e00e43978b91181207941088d0b01ca25f40328637129a1bbc03081d9137a04ac25a8107090e248421e8a5d0d1605f201ac023002e007c38880270d8e00d454a8b61168e211c5288a57196a33bc7b58d0700221ddc5af935501ae475c2aa87d5048613b201ac0950046005c00f80270d8e013401a801103d2114c4238a4f1a520ce40284035802e009c3638023012a013401c884714a229646aa8a4f194e295c7b58313002e007c01386c7006a33bc093903f0e221ddc0b4811101ba0212088ccef081640f46a5887c810b24ac07987e7010903ce4728f7281bb069435581df015900d64238a591aaa40fc5278ca714a233bc1898b3717060844072897d129a00d40d58209025622940da82da812b025406e8b6f16c21a848a590e681bb025406e884914a233bc01c80efa0f22e42074c5e903c620fc1d6811505960664130810281bb008c04a802703c61b1c00b8039108e29445278cef194e013408a83fd2532104a04ac023012a03745b7406d92562a540138017075a01045ae808b07c201b45af40dd968e21245288cef196a2d8454a8017003e009c363801116be4d5406b839f00822d7204ac0270046005c04a8b5b223e01045c040958046005c01386c70082013602693f080db20fc2ce85f91ade0d0413080f520ba0e2a026c313169221245288cef024e2a6400f8011295a25f406b4041875a20fc0f18d1f010e04542f582cb2686098430192af0bee074200cd355003100e600b8011003d00d64a6884514b235545278ca70356439c1ed812b03660b6a013c0390212045c00b802702260e6c717801f14a232d401a83c72406004408740358072042408b8027022638bc5278ca700d23a8402e40278072045c00b802701a23e140794027802e20fc01c81090e92007c38e871100221ddc02e8847021e05e45288a4f14b2009c65a8cd9142203f401a83c68043401c0104039807211240598017008212a40794041808200e41e38017003e211c0088a5119de40840264041807202cc1e380171f0a03cc00f884714a233bc83e902100822dda01cc84300722d845b28069149e329c8a58e9c807300e402ac0d1002d00e60348017003e211c01c8b6516c2047c0ac405199b2329c00b8591096100e600b8069003e211c528907d0072014402a804f00220134036405180aa005c034801f108e294483e8039009e0144036c71100221ddc0f8820b02d243aa02ac01700d2048400f884700460eb441f80110eee07c419c843d1a3e021ca30863b255e00dc25d813b027221bc7cb403981b612940748b770faa4132011c0170106007a010ca1b170d005e010802d002e03f408b803902260e6c422818721ce008452b8c1b021a01540114021802e008408b803902260e6c422806d02610086010802d002e00e4089805d0042045c1cd8845149e329c07e892b004703f41e58a4f194e295c60d81970219008600b81170072044c1cd884500da005c08b803902260e6c0868845007a099c5278ca714ae3dac01180210d8e061c07e90e7114a1fd40db805d12560dcc4bd89d1004a051c087854d0af500e604a802d012a0f2c00b8117007203cc4228a4f194e295c60d810d01fa01744958196812b005c01c8021014204c201cc111007101562ab8f188073005c08b805d007200b40c380fd005e0334421802d01fa0f2c04a4039802e00f4088801700ba0f0c01081e3002a00e446a8cf126160c7c0964039821a033437f8117064a061c07e911d005f210c52b8a4f1836329c0b285d31145005e0108039072a005c5b480f307362cfc0f1802f178623542248cf1005a0754985831f0d6e384c07780dc805f005c010803916d203cc1cd8b3f09ca005c0108b69002a2edc01783cb0f7216a45cc8ab10d8e1f6434a8a3514e620344958db11ee6456c35588e4805f005c5db87b9004200e45b4839b167e00542f480f31732078c1cc8b7b02e60c9483e92bb146a29cc533892b22ba022c4c4837303ea25ec06a835f043e1b249f9401780aa00e401080f30736005c0178003005a2e7c2c88119059e2ef208cc6ff0f720a4c533887d068a0d441aa402f80720e6c07980210006046409f802f059d04fe07981410041046601080390006005c07981850346164408c802f91aa20f4224864f027e1a2429a831d005d04665c08119177a1bfc3dc81ec834703cc0bb81a911aa193c0f181c8830b41f45bc8f2b0dfe0a720a3c2c50d92204a0a0c4e50345005e01c839b01e600841e38003168a13941e38003004200e40a380f307362d1421e8395002a05042ce85f90dfe1ee414e8a351d36005c40682cb062218fc9a18d3a828f0f1c00184e3170100e61028039004606140a380411785051e0a3818517321a847924147830a051c01c8b9907961f644228a57149e3dac65390e71256229435588e505d63cea0c2c039030a008c001884514a233bc72380e1024e295c60d8041173e) (q (ReplayFast.packedGroup 6 0x143400680070016070c00a801d002602e411c401d802a002c006883f000e0e5400081e3003a017c13a401d80020054286800d0062001a006c0070002070c08d8193001a00741e3802d0f52026c28b87070fae100c0ff85911dae20744a2894701e229844bb8a2d05460a9c4408e17012618dc32186491a7e072c10380d30bca131c2e881b301aa245200ec001003a06540e180070016004c11c802703961434006871d007e064c0ff85890dca1f7c114811b064a41f4a1b89e914e6195471688a507c2149453389b518920c0c4568d0a803b001c0f18001032614343ef800d023617cc272823904ea04540ff803507fa4d0c0e5844f000e160c00081930a1a1f7c005811b0c061bcc3d4868b1fee09b455f400d802a002c000813d08920e5441e800d002608e42ac81030236070c003802d0a2e41f4511809b078e05ac3dc81930dfe17940ff919d0b22090c8e985a709560bcc07a400d8002046c0e18007027a00b428b840303261f5c46a844902d61ee46f283111fed001e0058001000e0074041802b0002070c00e871d003e0f1c003811d0022072c09281ff0456046c31e82290292003200fc01d0016001c41f800104560e540e1850d024207fc00f823904ea004c21e83390596347c043946104c24abc01b84dd027604e43bb8ffa803b001c000822b023605ac01c83c70036299c777801d067a015a00ec01d02d500e600081ae8057004c11c400d839607fc2c8822b0236003483e934b13d2282c0fc40078002001c0c9822b02360f1c31e81ff0b220132003c001000d002e00081c30236002c1e3803900a2235429687a90136209c43885170806015402381cb0c862204533898918aa0d6c10780e5032a01643bc802b0e8237f42a0812880b30004005803900a214b402381cb0386026c08d88710a2e100c3d483c70c862204533898906b603940508194808f011c02a4057889249c202ac00b078e000401c8051002a046c29688710a2e070c0b581ff0b220e1c201882901361ea42f280a50956474a028c00b078e00040e1811b045606e431e871d0f52026c8038a6714c229ac6248979142201440e5858b18663adc092805900d6115c28584090a4e085423440518372011e0088039801600b400583c70002064c01c804703fe16440e1811b0a2e100c3d4870708e63b5c06a8a61130a220462a8643041e12cc0e5400d824a07fc0e5858b023608ac31e82291f86016c9ab8eb7001a4d8457689e91416147c1d4848b1f3e0c9c293400d8f7e1f0403089bd096a0034490899d0b8901360e180510235011e026804680a31ea404d8ec2809b00b4005404780160f1c000811b045618f40c981c30a2e0a2c1928a6703fe164457a40398002064c00581c3002a06e40b58039005a145a01cc11b0f721bfc1e38325080607fc2c8894523a6207453384ab131e22041ad863701aa17942e8400b8002143408d800b03fe01340e981ca802f000428681d30235002e023800b002e024401c87770bd61c4441f8339087a0104027805104c63e54863405182d210f419c87770e22175c046903b0e7d013600b80110121011e00b809101b600e6000808304e900c605c81c2802f00040e1850d002e072c01c81ff03261f7c09e800b007e00c411c892b114622940cb86ab11ca3bec18a8a37042500fe000811b0f52072c0ff858903261f7c38e86c7038608a4272819503ba1b944f48a3514e6105445288e522b60bc44088191241e102c2048a2d18920fa2018c001032608e40e1850d002e072c01c851703fe1f7c09e871d001608a408d8a7514e631244c48efb19de1e6474281271dce0194073824f136e00c425a835b1a160ff40ca81e3022900e60ff81930452046c192907d080629cc045915d12560f84533898906060d6c384870b01be0eba00bc0010a1a04f400581c3002e009c02b80358002064c11c81ff0fbe070c114811b037e2a5c2c88a7514e63bec6778a2b024e391c3d490d50652011a013c001004a04f200bc13d004a09d2005c0010456143408d80170396193400540238f52187200bc017002206c200fc11b01b6129428b87d5034d005e000822b0a1a070c114811b03261f7c00b823903fe3a7453a8a7314ee3bec6778f6b0f323a1481b812705d2073c12788370062435200bc0010a1a064c3ef81b10e3a08ac0e1811b03fe049474e80170396019c02b40178c9a1892000c017004e008c05985bd0176005c00f871d0046009c29688710b7a02cc1e38035007a00e40878db9014202040008112806b005c01180270a5a21c41e38039199233bc83c81c6805709741a64023802e00ac08b80d1005603f401180811092293c653805d1256336452b8d071ed6294465a8117062604c400b801f004e0ce401c817900a238b4020813509561ddc07987e722b6229440682f50f4a432c13b402b802e00d401580d116dd00ae01a804d152a2d8402a8281005600545af884314a2293c65a8cef194e01940368a1b25320f7c01f402b802e00445b380270502078c1f38a95002e20fc1ca802b16ba017e68f82cb010e0454130934302064abc261850f123d00ae00b8027072a035c35085910f7216a446c80dd146a29cc495808b1f0e00ac4da811114ce2984777897900be042c324916880bf017c10d410b847a191c8ac81831efe042c302411195e221f4323837881bb) (ReplayFast.packedGroup 6 0x4b042628da5007e10cc3d28f7314e633bc43e817f02190206040839d0225033e000884314a2032c19883952501009e013911c81972d4c1ce8b3c817300042fc859d0bca007c2e485cb0986511a05ac611085502565ad839d1689021e5a8839d1675004e2de805700810016043800500ba004c4238a4f19b20004198805700020f1c6ca8041020e1a140844087812a000400980870eee001407e883f0662055c424818b149e439c653868b1ee610cc0a58cdf04060e8c0308261148e363c11b847902bd025e51580cd02da4a0c7b983d7133d021e0438095800a21145278ca7019603f2043c005108a293c6538a511456356406780fc80ff10cc644407d80fe040a02ac18d0171010600088d50746112413c85db207100ae324802a8043000441f8e2080332a7405d4015994626b2002c0010032004c00a80110eee03241988007000200141d1844926b6291c9af83c7108e2944677887d00420ff446a847c8033004c00a8007078e001400c80870081006600380010a0e001402a827904c20e8c6ca83c7020633541bd9247012e146403992e10032444a02ac0011b2a09e41e3804500aa010200ac013012a004403e80150f4a211c5288cb519de00c443d86430175025605a801480fb00540098001016a03243bb833102aa1e9441f83a30aa218ec030845902ae363c4238a5119de21f41fe868f00fa4f7c027886f09f1018600083a308de3e6200ac01500c2211c5288a5919de355481f809520f202ee5c883df16e10256000801307460254000801300c200544238a5119de0e8c1988a591aaa40fc6ac87a91e3e36fc0c683fd00ce01dc05d8bbd16b61cbc5c88381065a443a05dc405031a211c05cca4f194e294451587d91b623dcc1e7849480cf1dfc03340b39e3e36fc05893e7051a4a0a030c01500261ea403081ad000220fc19883a300fe040c4198bcd02010186000859d002600443d48015074601fc0599475222638ec04783fd0c6e0dec0b0801f0a2a0182059c001066221342828511098615f43188544814b2dc47958a1a813700042fb822713ad02563bb82d10cb901fe41f8268802b000400983b90662056c03f80950f5200544228e3b14a2190c03b8a9d07be2e4204ac0010eee19740b18740802b000400983b906620b7403f87a9108a444c71d8a51149e18dc6ac8cb519de01dc65389ad080a0254034902f22ba3a8400a407f800201fc979409380024b141ec807480ef00049408b7880830104423406780ee0002030c23b05ae06f2009c06100ce004a048c00116e22dcc321929925f63b4a044c00111aa0cc41d1844904f2365401780c3258211646788089046a0a84262924701320c2c26f86e31189011600080450141023600083a5058101b600088d51b2a0804017845900e601b2030c01300c2021e00088d507461124061847d00ff0ff4889406d8ce2160c2f28577213e1bc2030c01300c2019e425806394ae306c000810d04f2090c0c08d8480bf00041e38d95020e017a030c013108e295c60d806100020a6c13c406180c6004a02cccef00b100765288cef149e33646ac80011b2a041c0308baf003a2eb2030c3c70d0a063a004c001098e03ec2f691ff0ba2040c2d780090209017e0008c990d0a0ff45c18d410d1d016e5288cef00020f1c13c8d9500aa01663d4802080ab000407d8e1928e9014602280008083294467780208057101c4404013805603f4009818721ce1a8402e403983ce0422009c02b01fa00f40868187002621146568a57149e10d460d8ca700ba05e469488571d0a26c44228a5114561c1c21d8c668027004c0b380c7005700ac5c08039178621145288a2b19de1ea474d887b10fa483c70b870707a617fc5ec40398056004c01c8b9100d22e044228a5119de005c55e839f173e1cbc52b8f6b196a1b1c3d48e9b101608641f4403982ce01a2015c041007200ac0098051108e294465a803107bd014600083a30662426422c80730fb215dc551809c8083000401c80130746059c020807100de0784212860f17f21a3c86b8fa90ee2211c2fb8a4f194e0136000806f074636c47b9868b086618bc210881f2692080a020c001002600e40208458808f068476d40418c06059c2c187d900821e9429b875700020f1429c8855179a1a3a020c0010b061314301816704d61514289803f192600041d18db10d1614e44238a5119de0104480868e808300042fb833110aa4f7c317881f061100fe0008235253900e64238037949e329c0f94035800213242ce86310b9e36742e48d9704d613c4233808e8063125c54e402f80020e8c198806f084a066c86b8bd68057004c5b98845149e329c0178b7114a233bc65a93551996071452b8f6b15322dec656802b047a03e2017cb7316f6293c65381c1152e059a015c7df25a9009e4768c1b065a38b403f4013802603340868845149e03f465386ff14ae306c3f9803d0fea017404583c10246061c742802f223a23b412c401f800217940e64013802600a200ec7b91a720c0443e401987fa058200bc6571c6d00565ca8b870eaa0062009c00107460cc4232400d8b16190c94b88ed01b2038a005d2810001001e1a180018002002c003800d002a16f402b82390142004a00ac00d0016000400a80170026020c11c4017802a00040ff800d000e020c13a80e90082005c0e540158002)))) (q (q (ReplayFast.packedGroup 6 0x17ac2ce8832800f001c051400181520002058c33f0001029e00381fa814b150c00040a19d5a000204fc9550001027622c800081331a3c0004097927e0002049c37f0001024613c8000811f0584000408989f20002043c08f000102164fc800080ff14ec0004079800e103203bd4f5000101c630c800080df4dc4000406d9f520002033c41b00010196916800080c7333c000405fa132000202eccd70001016e7cc800080b3361c000405799be000202ac3a3000101461988000809b0ddc000404b86e20002024c3330001011e2088000808b08dc000403f845e0002018c235000100761d28000801b0004002833308220ee400e8e73121e14cc1b8807101da00341e3887119ce110c0ba804903b6127a006c001000a0ccc208801d0a66003200ec001000a01440068001077210441e3887119ce110c0248e9300f60ddc23d80f703b6126a006c54300a2001409080010772104421e841b022a11f40ed807b1dbe0fc419d85eb155e05d40764005801a00c4002803f002601b404440058002003400e8005006211240408395007e235406180bd1cba11f201fc005003a00c40068081010e0f1c31e8e3c8063000400e800d078e00c46ca80a1020e042402e8685129229640a24031800200c419a800d107a0cc47e48d95000a0e5401f935b26b24d0201fc001003a0034050803f04f2090c4218a5114ae293c65a8cef1836336402f9422807f0024018c001003a00341e3803f1b2a02840838030807f0034022800d003a016c421403b80022c149718ec6803b0004006833100ae00740318842803b000400e800d08920f1c4218a5119de016446a80c31b7e0ff46e7401d80021ebc00083310a0a01cc002839521320b540068d95020e0f1c00e857700632fc405f401d800200341988005072a426416a80010662015c28280730aee0074421401780021c442fb8021107e0cc43bb81571b1e003c0338e2509f251842b1400f813e0002006c00d0076001401f803d001e020404a884314a2295c5278cb519de3dac6538031073e005c0328f731b6213cc4958046807b2d2c1ce8b34806f00042fb8459265a01bc0f0860f0d1e1dc4026400f800a2ccc1ce8b48801b0004006803b000a0e54198801900e2003c01e80fd021e00dc41f82dd1f9201dc0f1804b00ba051402a8a4f0d4233641ed807f234d01de0008331072a0b742a38749021e03f408e8145149e01740a58ca719b24aac0458284806f003c07e800d003207dc02e8145033e293c3508ca7004d003e000800d00320cc401f8005072a003c16e803700cf15fc3bb84db098a04ba02ac6030c2214441e2404ba88a3c6c0a6403780020cc40028395001e0b742a3800d003201a428d803b1086294452781ef196a33bc6538031073e00dc00b84f31ee500de03c8b86801f00ec01f800f157a2e045ad8b9f1722210c5288a57149e33bc60d80a7157a2f0c74d87991d0a1c1c3e6400f8002003400c800f00760cc40028395108629445278cb519de329c018802707be0242013c5830c0609bc6d8401980020cc422c806f1849003e03480371085003601d803f000a009c04a80810196210c5288cb519de00340188077111e1ee47c68055160900364218a5119de32d452780a50032223c630800d001d009e0008005072a009c025803b06620b7404c806701fa2ef45c887b901823e3405a86370109019e01d8067007a05140bc8a51149e329c04b4067823a00ec4218a51196a00c4033800f0175019e000804b108629446778027000a0e54198806705b901de0008331000a0e5403b40678132078c2f98581016a3d04379402780961b1c01d803f000a06740bb815310860fec2c48a5114ae293c6ac8cb519de306c66c802701fa2f0c5ad8bbd002e34e437f854f0f7209c463983e914d9009e4218a4f19b2329c52b8a510b12037406680270219012e01f803b000a01a4025808101ae210a025c001007602c40348005072a04744218a4f194e3364198804b0e920b742a380670212043c0a5805d1fa2457414240678076210c5278ca714a228ac67780b300d1012e034815102ee054c34b811f033d00ee000803f000a0e5401d804f06624264025845900ce007e00086710bca00442c183bd003e1684844822f1cd60582033c84300960044002803f0076025401b8080809700fc002803b019e020201dc03f000a0e5400080fb001217b4979803b0c3e381427d932d08464b841ba84c301260e3c1c586310b9a01a40838433048a027201fc03f01a200049ba843301920cc441f8445109a096c033877f09b6160405e8fcd08be11843b682950faa3c0410786f702ba18dc4778f8d177900fe00080d1000a0e54198804b046a036401f810d02fe139421992c1256e0dfa01fc0010096435c99683fd098a00fc3d28b0481b30094025c267033a03640a9884314a2295c5278d59194e336449c81770b12012c08680fd019a009e37f80268097001c2c4884314a233bc65a8d59149e4d5406e8bc3177a34e437f804b01d623b42af40dd9ab224e46538cef1172022c1f040d9800200140688331072a0b5484c830d0a09035e5288a4f19de28ac65380b281a30344034800126ea10cc064884d04b6019c3bf84db017a0ff422f876d052a1f5410788a5200a0572068c001066201440348005072a07f486b87af0f0a08d42ba83fd265a) (ReplayFast.packedGroup 5 0x840c9870702ce072c0ff85890a1a1f7c05280190a2e0a3c013402180aa059c02e803101620214049809b00e201b442a860302dd007e3d48004803b001400181930a1a1f7c1158023000600140038121045604f40c9850d0fbe00bc04e801d039619340ff812502f6029c1fe8c492922026200ec003027a131411581930a1a1f7c00480250b3a00d4318819504721e940ff81250b9e40346d880d5062a0f9455f8a75048e09b405b4015907e16742f580a3013e008405087170c6218b40b8807f00e9003601d808e800f000c11440058236000e002802d0006001c0068005008e01540338015013201b4917881f27be347a001c0070022001c00180fd030e0034002805d0102007401c804f00ce007c04e401d8006001c006800500ba020405c80c6800700740038005007a012400e803d000e0034002805d012a000c3ec86a11f3500f600285eb072a00340238059087a147476f80ab0df203fa00ec01d001a211452c8d55207e2944677803d01de03844228a571ed629446778005079636fc78f87d9031a0112024c0491b72011c41f8055087a019c04c808f0052347ca30803f26be4f7c158847b07e206ec0ba401d803a001c00280490bd61c4441f805b0bee00fc130820d055e1ddc1c84045a5aa01e201ec01d0022001a00ec84514ae3dac5288cef196a00f424b800326aa162400e87a900d23a6c8fb82190d8e4b541f4401d908a16a45278ca7000a36c4350801c807b21145278cd914ae3dac5288a2b19de001c00680a9000600f455e8bc3168a1ea40348e9b1c76483c4068e1702ce4b5432482e7029e23a201ec003015221145278ca7000e00146d887d90d16325c2ce85eb008e019c04c808f013a147401f80c50bd618c4289862a805301cc0228064803b17ac00ac005008e00342d88098800f0014016800701fa033400283cb02ba210c5288a4f1ab228ac653813725061b6c6d88f7305e20aec0f588d6800f02cc006801d108629446ac8cef002a012c78f80290c86001a014c029000a17ac0294007807a2e440038b8880a70014023800d107e0154754404b8052036c002401d8052007441f800d000a011c02a808f087a347c01dce93069500763d48029001a0014024801d107e01bc254808d08a2491c0438e5d0095002e0058a72804316742f5883f0042027c050871702e2014a014c0b3005237443d480050796210c5828a511ab233bc51589391e3e191c324803a805300142f58029008e3b7c749808e807701e407582bd176e2ef47c9920e805302cc3d480050092374400e803b005102ce0168004800f001c5a540039732000c5cf40a99716000c5c840a38092)) (q (ReplayFast.packedGroup 4 0x14340058017000220fc02a8d1f087a011c06d80770019002e000883f00aa001c1658261087a019c02380db00a200542f58edf0a3a134c03d8e9302e2048469d922f0099001e02a801f000a000c0058007035a143400780178396286c5308ca7006607fa007c00100b6025c03e400b8006145c0038003000a0e1c28687d903fe00cc2c8828e800f000c28b800b0032072c003870d0e1e0004001805501061c7441f80510eee018403181571b1e005c00780af0286146c293401980220002005c0030a2e0e1c00581cb000f000c0028007003e14343ec81ff0b120a3c495808b1ee60f845338a69128a28bc1eb879c8017000c00281ff00aa05ac028850d017208ac0058ea08013000441f8769015a136c26c804301110006002800300020f1c0ff859103261f5c38387a9005a024428b82430266288c6778a2b21aa00ac196832b01a50006002800300020074286813d0012072c0e981fe8013015402880250012179402f804f013a01cc2c183bd0ce215dc0eb84a3007e4224735808e8003000c09e801d02ce015400c8021008e17ac033802900020262010c003000a001c09e801d02ce015400c806d0a1a007c0c9802107ca08e438381cb03fe162436387df0a2e0a3c46c8f73006e022c19787950a36275451a82208033000c002813d003a) (q (ReplayFast.packedGroup 2 0x34000800f0e221ddc3ea902904c20022007c00f14ce337400680070002000c00581ff0892015c00981070d0a08aa007c003000a002c003800102d6006c009822a801b001c41d800080170f1c003c001001a002c0248006801b000400580070bd6103c2fb8261000220fc02a82ca8017007c0028003000e) (ReplayFast.packedGroup 1 0xa001c000800b0006002400780110396190c78f8a6b142229844bc8a691ed6299c62487110e3a024c11c91d7008208ac03581428013))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2476267 : (runProg 6 (evenMask 217) (s2476267,get4 s2476267 0) p2476267).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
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
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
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
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1398 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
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
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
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
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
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
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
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
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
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
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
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
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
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
  intro h32 h44 h52 h53 h56 h58 h59 h61 h64 h91 h96 h100 h107 h120 h122
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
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
  have good : Claims4 f s2476267 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z2856 u117 117) u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z826 65),Z3752,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1487,Z2287⟩,⟨⟨(R u7 Z295 7),(R (R Z3182 u61 61) u64 64),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z978,Z3897,Z978,Z978⟩,(R u96 Z1637 96),Z2377⟩,⟨⟨Z469,Z3353,Z469,Z469⟩,⟨(R u71 Z1146 71),Z3982,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1852,(R u57 (R u53 Z2493 53) 57)⟩,⟨⟨(R u6 Z642 6),Z3551,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R u91 Z1362 91),Z4089,(R u91 Z1362 91),(R u91 Z1362 91)⟩,(R u100 Z2042 100),(R u100 Z2687 100)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u121 Z2936 121),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z866,Z3784,Z866,Z866⟩,Z1517,Z2315⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3231,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1009,(R Z3919 u107 107),Z1009,Z1009⟩,(R u65 Z1679 65),Z2394⟩,⟨⟨Z532,Z3410,Z532,Z532⟩,⟨(R Z1212 u120 120),Z4004,(R Z1212 u120 120),(R Z1212 u120 120)⟩,(R u6 Z1914 6),Z2551⟩,⟨⟨(R u70 Z677 70),Z3601,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R (R Z1400 u27 27) u32 32),Z4132,(R (R Z1400 u27 27) u32 32),(R (R Z1400 u27 27) u32 32)⟩,(R u121 Z2100 121),(R (R u53 Z2725 53) u61 61)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3052,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z897,Z3833,Z897,Z897⟩,(R u96 Z1563 96),Z2334⟩,⟨⟨Z391,Z3259,Z391,Z391⟩,⟨(R u6 Z1069 6),Z3940,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1727,(R Z2431 u107 107)⟩,⟨⟨Z566,Z3446,Z566,Z566⟩,⟨(R u121 Z1261 121),Z4029,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u70 Z1950 70),(R Z2589 u122 122)⟩,⟨⟨(R u71 Z721 71),Z3644,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1417,Z4156,Z1417,Z1417⟩,Z2150,(R u56 Z2768 56)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z3101 u122 122),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u91 Z939 91),Z3873,(R u91 Z939 91),(R u91 Z939 91)⟩,(R u96 Z1616 96),Z2357⟩,⟨⟨Z433,Z3317,Z433,Z433⟩,⟨(R u70 Z1103 70),Z3962,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u100 Z1827 100),Z2467⟩,⟨⟨(R Z604 u5 5),Z3505,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨(R Z1295 u58 58),(R Z4053 u107 107),(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u71 Z1993 71),Z2630⟩,⟨⟨(R u96 Z781 96),Z3712,(R u96 Z781 96),(R u96 Z781 96)⟩,(R Z1451 u61 61),(R (R Z2195 u44 44) u59 59),(R u56 Z2812 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u56 Z2869 56),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z834 65),Z3758,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1499,(R Z2301 u61 61)⟩,⟨⟨(R u71 Z301 71),Z3192,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z984,Z3901,Z984,Z984⟩,(R u1 Z1644 1),Z2381⟩,⟨⟨Z478,Z3376,Z478,Z478⟩,⟨(R u71 Z1153 71),Z3988,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u53 Z1866 53),(R u57 Z2502 57)⟩,⟨⟨(R u6 Z650 6),Z3566,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R u91 Z1369 91),Z4116,(R u91 Z1369 91),(R u91 Z1369 91)⟩,(R u57 Z2067 57),(R Z2695 u120 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u121 Z2940 121),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z875,Z3801,Z875,Z875⟩,(R u96 Z1522 96),Z2320⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R (R Z3236 u59 59) u64 64),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1025 u5 5),Z3923,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1687,Z2399⟩,⟨⟨(R Z549 u44 44),Z3417,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨(R u57 Z1226 57),Z4012,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u6 Z1921 6),(R Z2566 u58 58)⟩,⟨⟨(R u7 Z691 7),Z3609,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R u91 Z1405 91),Z4138,(R u91 Z1405 91),(R u91 Z1405 91)⟩,Z2117,(R u56 (R u53 Z2755 53) 56)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z905,Z3840,Z905,Z905⟩,(R u96 (R u91 Z1567 91) 96),Z2339⟩,⟨⟨(R u65 Z403 65),Z3263,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u6 Z1076 6),Z3944,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1736,Z2437⟩,⟨⟨Z574,Z3465,Z574,Z574⟩,⟨Z1272,Z4034,Z1272,Z1272⟩,(R u7 Z1962 7),Z2594⟩,⟨⟨(R u71 Z729 71),Z3663,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1421,Z4167,Z1421,Z1421⟩,(R Z2164 u122 122),Z2797⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u121 Z3132 121),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z952,Z3877,Z952,Z952⟩,(R u96 Z1622 96),Z2361⟩,⟨⟨Z442,Z3321,Z442,Z442⟩,⟨(R u7 Z1116 7),Z3966,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u100 Z1834 100),Z2474⟩,⟨⟨Z616,Z3512,Z616,Z616⟩,⟨Z1309,Z4057,Z1309,Z1309⟩,(R u71 Z2000 71),Z2641⟩,⟨⟨(R u1 Z795 1),Z3718,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1457,Z2262,(R u53 Z2817 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R u56 Z2883 56) u64 64),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z847,Z3762,Z847,Z847⟩,(R u96 Z1508 96),Z2305⟩,⟨⟨(R u71 Z309 71),Z3200,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z995,Z3905,Z995,Z995⟩,(R u1 Z1653 1),Z2385⟩,⟨⟨(R Z500 u27 27),Z3384,(R Z500 u27 27),(R Z500 u27 27)⟩,⟨Z1163,(R Z3996 u107 107),Z1163,Z1163⟩,Z1880,(R u121 Z2516 121)⟩,⟨⟨(R u70 Z661 70),Z3581,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R u91 Z1373 91),Z4122,(R u91 Z1373 91),(R u91 Z1373 91)⟩,(R u57 Z2076 57),(R u53 Z2707 53)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u121 Z2944 121),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z882,Z3823,Z882,Z882⟩,Z1532,Z2326⟩,⟨⟨(R u1 Z370 1),Z3245,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R (R Z1053 u69 69) u117 117),Z3927,(R (R Z1053 u69 69) u117 117),(R (R Z1053 u69 69) u117 117)⟩,Z1710,Z2411⟩,⟨⟨(R Z553 u44 44),Z3427,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R u121 (R u91 Z1246 91) 121),Z4016,(R u121 (R u91 Z1246 91) 121),(R u121 (R u91 Z1246 91) 121)⟩,(R u70 Z1935 70),Z2571⟩,⟨⟨(R u7 Z701 7),Z3620,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R u91 Z1409 91),Z4144,(R u91 Z1409 91),(R u91 Z1409 91)⟩,Z2135,(R u53 Z2759 53)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3086,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z925,Z3859,Z925,Z925⟩,(R u91 Z1572 91),Z2343⟩,⟨⟨(R u65 Z412 65),Z3296,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u70 Z1089 70),Z3948,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1763,(R Z2457 u44 44)⟩,⟨⟨Z578,Z3473,Z578,Z578⟩,⟨Z1280,Z4040,Z1280,Z1280⟩,(R u7 Z1971 7),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z743,Z3689,Z743,Z743⟩,Z1431,(R Z2169 u122 122),(R (R Z2803 u117 117) u120 120)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u121 Z3144 121),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z962,Z3881,Z962,Z962⟩,(R u96 Z1627 96),Z2366⟩,⟨⟨Z453,Z3331,Z453,Z453⟩,⟨(R u7 Z1124 7),Z3974,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u100 Z1842 100),Z2482⟩,⟨⟨Z625,Z3521,Z625,Z625⟩,⟨(R Z1318 u122 122),Z4079,(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z2005,Z2645⟩,⟨⟨(R u1 Z804 1),Z3733,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1475,(R u100 Z2266 100),(R u53 Z2821 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u57 Z2927 57),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z856,Z3778,Z856,Z856⟩,Z1512,Z2310⟩,⟨⟨(R u71 Z313 71),(R Z3207 u122 122),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1001,Z3911,Z1001,Z1001⟩,(R u65 Z1670 65),Z2389⟩,⟨⟨(R u91 Z512 91),Z3390,(R u91 Z512 91),(R u91 Z512 91)⟩,⟨(R Z1184 u32 32),Z4000,(R Z1184 u32 32),(R Z1184 u32 32)⟩,(R (R Z1902 u69 69) u117 117),(R u121 Z2529 121)⟩,⟨⟨(R u70 Z670 70),Z3591,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1390,(R Z4126 u107 107),Z1390,Z1390⟩,(R u57 Z2083 57),(R u53 Z2719 53)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u121 (R u91 Z3029 91) 121),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z892,Z3829,Z892,Z892⟩,(R (R Z1555 u27 27) u32 32),Z2330⟩,⟨⟨(R u1 Z379 1),Z3255,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1060 6),Z3935,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u100 Z1721 100),Z2422⟩,⟨⟨Z558,Z3437,Z558,Z558⟩,⟨(R u121 (R u91 Z1255 91) 121),Z4023,(R u121 (R u91 Z1255 91) 121),(R u121 (R u91 Z1255 91) 121)⟩,(R u70 Z1944 70),Z2580⟩,⟨⟨Z709,Z3637,Z709,Z709⟩,⟨(R u96 Z1413 96),Z4150,(R u96 Z1413 96),(R u96 Z1413 96)⟩,(R Z2142 u58 58),(R u56 Z2764 56)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3097,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z931,Z3863,Z931,Z931⟩,(R u91 Z1578 91),Z2351⟩,⟨⟨Z425,(R u96 Z3303 96),Z425,Z425⟩,⟨(R u70 Z1097 70),Z3958,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u100 Z1775 100),(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z596,Z3495,Z596,Z596⟩,⟨(R Z1291 u58 58),Z4046,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u7 Z1977 7),Z2623⟩,⟨⟨(R Z763 u32 32),Z3703,(R Z763 u32 32),(R Z763 u32 32)⟩,Z1440,(R (R Z2191 u44 44) u59 59),(R u56 (R u53 Z2808 53) 56)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3178,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z974 u52 52),Z3885,(R Z974 u52 52),(R Z974 u52 52)⟩,(R u96 Z1633 96),Z2371⟩,⟨⟨Z460,Z3339,Z460,Z460⟩,⟨(R u7 Z1130 7),Z3978,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u100 Z1848 100),Z2486⟩,⟨⟨Z633,Z3534,Z633,Z633⟩,⟨(R u91 Z1353 91),Z4083,(R u91 Z1353 91),(R u91 Z1353 91)⟩,(R u56 Z2025 56),Z2677⟩,⟨⟨(R u1 Z811 1),Z3742,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1479,(R Z2272 u107 107),Z2850⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z2857 u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z828 65),Z3754,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1488,Z2291⟩,⟨⟨(R u7 Z296 7),(R (R Z3183 u58 58) u61 61),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z980,Z3898,Z980,Z980⟩,(R u96 Z1638 96),Z2378⟩,⟨⟨Z472,Z3372,Z472,Z472⟩,⟨(R u71 Z1148 71),Z3983,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1854,(R u57 Z2496 57)⟩,⟨⟨(R u6 Z644 6),Z3559,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R u91 Z1365 91),(R Z4113 u107 107),(R u91 Z1365 91),(R u91 Z1365 91)⟩,(R u100 Z2048 100),Z2688⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u121 Z2937 121),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z868,Z3786,Z868,Z868⟩,(R u96 Z1518 96),Z2316⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u53 Z1013 53),(R Z3920 u107 107),(R u53 Z1013 53),(R u53 Z1013 53)⟩,(R u65 Z1681 65),Z2395⟩,⟨⟨Z533,Z3412,Z533,Z533⟩,⟨Z1216,Z4009,Z1216,Z1216⟩,(R u6 Z1915 6),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R u70 Z679 70),Z3602,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R u96 (R u91 Z1402 91) 96),Z4133,(R u96 (R u91 Z1402 91) 96),(R u96 (R u91 Z1402 91) 96)⟩,(R u121 Z2107 121),(R (R u53 Z2726 53) u61 61)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z898,Z3835,Z898,Z898⟩,(R u96 Z1564 96),Z2335⟩,⟨⟨(R u65 Z396 65),Z3260,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1071 6),Z3941,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u100 Z1730 100),(R Z2433 u107 107)⟩,⟨⟨Z567,Z3456,Z567,Z567⟩,⟨Z1269,Z4030,Z1269,Z1269⟩,(R u70 Z1951 70),(R Z2591 u122 122)⟩,⟨⟨(R u71 Z723 71),Z3645,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R u96 Z1418 96),Z4157,(R u96 Z1418 96),(R u96 Z1418 96)⟩,Z2154,Z2770⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z3102 u122 122),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u91 Z942 91),Z3874,(R u91 Z942 91),(R u91 Z942 91)⟩,(R u96 Z1617 96),Z2358⟩,⟨⟨Z434,Z3318,Z434,Z434⟩,⟨Z1105,Z3963,Z1105,Z1105⟩,(R u100 Z1828 100),Z2468⟩,⟨⟨Z607,Z3508,Z607,Z607⟩,⟨Z1301,Z4054,Z1301,Z1301⟩,(R u71 Z1994 71),Z2633⟩,⟨⟨(R u96 Z784 96),Z3713,(R u96 Z784 96),(R u96 Z784 96)⟩,(R Z1453 u61 61),(R Z2196 u59 59),(R u56 Z2813 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R u56 (R Z2880 u52 52) 56) u64 64),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z837 65),Z3759,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1500,(R Z2302 u61 61)⟩,⟨⟨(R u71 Z302 71),Z3193,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z986,Z3902,Z986,Z986⟩,(R u1 Z1647 1),Z2382⟩,⟨⟨Z481,Z3378,Z481,Z481⟩,⟨(R u71 Z1155 71),Z3993,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u53 Z1869 53),(R u57 Z2503 57)⟩,⟨⟨(R u6 Z651 6),Z3568,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R u91 Z1370 91),Z4117,(R u91 Z1370 91),(R u91 Z1370 91)⟩,(R u57 Z2070 57),(R u53 Z2701 53)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u121 Z2941 121),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z876,Z3803,Z876,Z876⟩,(R u96 Z1523 96),Z2323⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R (R Z3237 u59 59) u61 61),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1032,Z3924,Z1032,Z1032⟩,Z1693,Z2401⟩,⟨⟨(R Z550 u44 44),Z3422,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R u57 Z1234 57),Z4013,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u6 Z1923 6),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u7 Z694 7),Z3610,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R u96 (R u91 Z1406 91) 96),Z4139,(R u96 (R u91 Z1406 91) 96),(R u96 (R u91 Z1406 91) 96)⟩,Z2122,(R u56 (R u53 Z2756 53) 56)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z911,Z3841,Z911,Z911⟩,(R u96 Z1569 96),Z2340⟩,⟨⟨(R u65 Z405 65),Z3291,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1077 6),Z3945,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1744,Z2439⟩,⟨⟨Z575,Z3469,Z575,Z575⟩,⟨Z1274,Z4037,Z1274,Z1274⟩,(R u7 Z1965 7),Z2606⟩,⟨⟨(R u71 Z730 71),Z3665,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1428,(R Z2166 u122 122),(R (R Z2800 u117 117) u120 120)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u121 Z3137 121),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z953,Z3878,Z953,Z953⟩,(R u96 Z1623 96),Z2362⟩,⟨⟨Z443,Z3323,Z443,Z443⟩,⟨(R u7 Z1118 7),Z3967,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u100 Z1837 100),Z2475⟩,⟨⟨Z618,Z3515,Z618,Z618⟩,⟨Z1312,Z4060,Z1312,Z1312⟩,(R u71 Z2002 71),Z2642⟩,⟨⟨(R u1 Z798 1),Z3719,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1460,(R u100 Z2263 100),(R u53 Z2818 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R u56 (R Z2884 u52 52) 56) u64 64),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z849,Z3763,Z849,Z849⟩,(R u96 Z1509 96),Z2306⟩,⟨⟨(R u71 Z310 71),Z3204,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z998,Z3906,Z998,Z998⟩,(R u1 Z1655 1),Z2386⟩,⟨⟨Z501,Z3385,Z501,Z501⟩,⟨Z1164,Z3997,Z1164,Z1164⟩,Z1883,(R u121 Z2522 121)⟩,⟨⟨(R u70 Z664 70),Z3582,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R u91 Z1374 91),(R Z4123 u107 107),(R u91 Z1374 91),(R u91 Z1374 91)⟩,(R u57 Z2078 57),(R u53 Z2710 53)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R u121 Z2945 121) u122 122),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z884,Z3826,Z884,Z884⟩,Z1534,Z2327⟩,⟨⟨(R u1 Z373 1),Z3247,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R (R Z1054 u69 69) u117 117),Z3928,(R (R Z1054 u69 69) u117 117),(R (R Z1054 u69 69) u117 117)⟩,(R Z1715 u36 36),Z2412⟩,⟨⟨Z554,Z3430,Z554,Z554⟩,⟨(R u121 Z1249 121),Z4018,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u70 Z1938 70),Z2573⟩,⟨⟨(R u7 Z703 7),Z3632,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R u91 Z1410 91),Z4145,(R u91 Z1410 91),(R u91 Z1410 91)⟩,(R (R Z2138 u44 44) u58 58),(R u53 Z2760 53)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3087,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u91 Z926 91),Z3860,(R u91 Z926 91),(R u91 Z926 91)⟩,(R u91 Z1573 91),Z2345⟩,⟨⟨Z417,(R u96 Z3297 96),Z417,Z417⟩,⟨(R u70 Z1091 70),Z3951,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1768 u36 36),(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z579,Z3483,Z579,Z579⟩,⟨Z1281,Z4041,Z1281,Z1281⟩,(R u7 Z1973 7),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z746,Z3690,Z746,Z746⟩,Z1433,Z2181,(R Z2804 u117 117)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u121 Z3150 121),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z963,Z3882,Z963,Z963⟩,(R u96 Z1628 96),Z2367⟩,⟨⟨Z454,Z3333,Z454,Z454⟩,⟨(R u7 Z1126 7),Z3975,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u100 Z1845 100),Z2483⟩,⟨⟨(R Z627 u69 69),Z3524,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1319 u122 122),(R Z4080 u107 107),(R Z1319 u122 122),(R Z1319 u122 122)⟩,Z2011,Z2646⟩,⟨⟨(R u1 Z806 1),Z3735,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1476,(R u100 Z2267 100),Z2823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u57 Z2928 57),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z858,Z3780,Z858,Z858⟩,Z1513,Z2311⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z3209 u122 122),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1002,Z3912,Z1002,Z1002⟩,(R u65 Z1673 65),Z2390⟩,⟨⟨(R Z522 u107 107),Z3401,(R Z522 u107 107),(R Z522 u107 107)⟩,⟨(R u96 Z1191 96),Z4001,(R u96 Z1191 96),(R u96 Z1191 96)⟩,Z1905,(R Z2537 u117 117)⟩,⟨⟨(R u70 Z673 70),Z3593,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1391,(R Z4129 u107 107),Z1391,Z1391⟩,Z2086,(R (R u53 Z2721 53) u61 61)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u121 Z3036 121),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z894,Z3830,Z894,Z894⟩,(R (R Z1559 u27 27) u32 32),Z2331⟩,⟨⟨(R u1 Z382 1),Z3256,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1063 6),Z3936,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u100 Z1722 100),Z2424⟩,⟨⟨Z560,Z3441,Z560,Z560⟩,⟨(R u121 (R u91 Z1257 91) 121),Z4024,(R u121 (R u91 Z1257 91) 121),(R u121 (R u91 Z1257 91) 121)⟩,(R u70 Z1946 70),Z2583⟩,⟨⟨(R u71 Z714 71),Z3639,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R u96 Z1414 96),Z4151,(R u96 Z1414 96),(R u96 Z1414 96)⟩,(R (R Z2143 u44 44) u58 58),(R u56 Z2765 56)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3098,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u91 Z933 91),Z3864,(R u91 Z933 91),(R u91 Z933 91)⟩,(R u91 Z1579 91),Z2353⟩,⟨⟨Z427,(R u96 Z3306 96),Z427,Z427⟩,⟨(R u70 Z1099 70),(R Z3959 u107 107),(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u100 Z1778 100),Z2462⟩,⟨⟨Z599,Z3498,Z599,Z599⟩,⟨(R Z1292 u58 58),Z4047,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u7 Z1978 7),Z2624⟩,⟨⟨(R u96 Z771 96),Z3707,(R u96 Z771 96),(R u96 Z771 96)⟩,Z1442,(R Z2192 u44 44),(R u56 (R u53 Z2809 53) 56)⟩⟩,⟨⟨⟨(R u7 Z287 7),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z975 u52 52),Z3886,(R Z975 u52 52),(R Z975 u52 52)⟩,(R u96 Z1634 96),Z2372⟩,⟨⟨Z463,Z3341,Z463,Z463⟩,⟨(R u71 Z1139 71),Z3979,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u100 Z1849 100),Z2487⟩,⟨⟨(R u6 Z635 6),Z3545,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R u91 Z1355 91),Z4084,(R u91 Z1355 91),(R u91 Z1355 91)⟩,(R Z2033 u36 36),(R u100 Z2681 100)⟩,⟨⟨Z814,Z3743,Z814,Z814⟩,Z1480,Z2276,(R (R Z2853 u117 117) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u56 Z2862 56),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z830 65),Z3756,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1490,(R Z2297 u61 61)⟩,⟨⟨(R u7 Z297 7),(R (R Z3184 u58 58) u64 64),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z981,Z3899,Z981,Z981⟩,(R u96 Z1639 96),Z2379⟩,⟨⟨Z473,Z3373,Z473,Z473⟩,⟨(R u71 Z1150 71),Z3984,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u53 Z1858 53),(R u57 Z2497 57)⟩,⟨⟨(R u6 Z647 6),Z3563,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R u91 Z1367 91),Z4114,(R u91 Z1367 91),(R u91 Z1367 91)⟩,(R Z2061 u120 120),(R u100 Z2689 100)⟩⟩,⟨⟨⟨Z35,(R u121 Z2938 121),Z35,Z35⟩,⟨Z872,Z3787,Z872,Z872⟩,(R u96 Z1519 96),Z2317⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u53 Z1019 53),Z3921,(R u53 Z1019 53),(R u53 Z1019 53)⟩,(R u65 Z1682 65),Z2396⟩,⟨⟨Z538,Z3413,Z538,Z538⟩,⟨(R u57 Z1223 57),Z4010,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u6 Z1918 6),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z686,Z3606,Z686,Z686⟩,⟨(R u91 Z1403 91),Z4134,(R u91 Z1403 91),(R u91 Z1403 91)⟩,(R u121 Z2109 121),Z2753⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z899,Z3837,Z899,Z899⟩,(R u96 (R u91 Z1565 91) 96),Z2336⟩,⟨⟨(R u65 Z399 65),Z3261,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1073 6),Z3942,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u100 Z1731 100),(R Z2434 u107 107)⟩,⟨⟨Z569,Z3458,Z569,Z569⟩,⟨Z1270,Z4031,Z1270,Z1270⟩,Z1952,(R Z2592 u122 122)⟩,⟨⟨(R u71 Z726 71),Z3651,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R u96 Z1419 96),Z4165,(R u96 Z1419 96),(R u96 Z1419 96)⟩,Z2156,Z2771⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3103,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z947,Z3875,Z947,Z947⟩,(R u96 Z1619 96),Z2359⟩,⟨⟨Z437,Z3319,Z437,Z437⟩,⟨Z1110,Z3964,Z1110,Z1110⟩,(R u100 Z1830 100),Z2470⟩,⟨⟨Z609,Z3509,Z609,Z609⟩,⟨Z1306,Z4055,Z1306,Z1306⟩,(R u71 Z1997 71),Z2636⟩,⟨⟨Z787,Z3715,Z787,Z787⟩,(R Z1454 u61 61),(R u100 Z2260 100),(R u56 Z2814 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R u56 (R Z2881 u52 52) 56) u64 64),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z840,Z3760,Z840,Z840⟩,(R Z1502 u32 32),Z2303⟩,⟨⟨(R u71 Z303 71),Z3198,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z990,Z3903,Z990,Z990⟩,(R u1 Z1649 1),Z2383⟩,⟨⟨Z487,Z3380,Z487,Z487⟩,⟨(R u71 Z1156 71),Z3994,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1874 u5 5),(R u57 (R u53 Z2505 53) 57)⟩,⟨⟨(R u6 Z653 6),Z3569,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R u91 Z1371 91),Z4120,(R u91 Z1371 91),(R u91 Z1371 91)⟩,(R u57 Z2072 57),(R u53 Z2704 53)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u121 Z2942 121),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z878,Z3805,Z878,Z878⟩,Z1525,Z2324⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3242,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1035,Z3925,Z1035,Z1035⟩,Z1698,Z2404⟩,⟨⟨(R Z551 u44 44),Z3424,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R u57 Z1235 57),Z4014,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u6 Z1924 6),Z2568⟩,⟨⟨(R u7 Z695 7),Z3611,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R u96 (R u91 Z1407 91) 96),Z4140,(R u96 (R u91 Z1407 91) 96),(R u96 (R u91 Z1407 91) 96)⟩,Z2124,(R u56 (R u53 Z2757 53) 56)⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3083,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R Z919 u27 27),Z3854,(R Z919 u27 27),(R Z919 u27 27)⟩,(R u96 Z1570 96),Z2341⟩,⟨⟨(R u65 Z409 65),Z3293,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨Z1079,Z3946,Z1079,Z1079⟩,Z1746,Z2444⟩,⟨⟨Z576,Z3470,Z576,Z576⟩,⟨Z1275,(R Z4038 u107 107),Z1275,Z1275⟩,(R u7 Z1967 7),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u71 Z732 71),Z3668,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1429,(R Z2167 u122 122),(R (R Z2801 u117 117) u120 120)⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u121 Z3138 121),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z956,Z3879,Z956,Z956⟩,(R u96 Z1625 96),Z2363⟩,⟨⟨Z450,Z3327,Z450,Z450⟩,⟨(R u7 Z1120 7),Z3968,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u100 Z1839 100),Z2476⟩,⟨⟨Z619,Z3517,Z619,Z619⟩,⟨Z1316,Z4061,Z1316,Z1316⟩,(R u71 Z2003 71),Z2643⟩,⟨⟨(R u1 Z800 1),Z3721,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1462,(R u100 Z2264 100),(R u53 Z2819 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R u56 (R Z2885 u52 52) 56) u64 64),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z850,Z3775,Z850,Z850⟩,(R u96 Z1510 96),Z2307⟩,⟨⟨(R u71 Z311 71),(R Z3205 u122 122),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z999,Z3907,Z999,Z999⟩,(R u1 Z1656 1),Z2387⟩,⟨⟨(R u91 Z503 91),Z3386,(R u91 Z503 91),(R u91 Z503 91)⟩,⟨(R u56 Z1170 56),Z3998,(R u56 Z1170 56),(R u56 Z1170 56)⟩,Z1889,(R u121 Z2523 121)⟩,⟨⟨(R u70 Z667 70),Z3583,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1375,(R Z4124 u107 107),Z1375,Z1375⟩,(R u57 Z2080 57),(R u53 Z2712 53)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u121 Z3026 121),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z886,Z3827,Z886,Z886⟩,Z1549,Z2328⟩,⟨⟨(R u1 Z376 1),Z3251,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R (R Z1056 u69 69) u117 117),Z3933,(R (R Z1056 u69 69) u117 117),(R (R Z1056 u69 69) u117 117)⟩,(R Z1716 u36 36),Z2416⟩,⟨⟨Z556,Z3433,Z556,Z556⟩,⟨(R u121 Z1251 121),Z4021,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u70 Z1940 70),Z2574⟩,⟨⟨(R u7 Z704 7),Z3633,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R u91 Z1411 91),Z4146,(R u91 Z1411 91),(R u91 Z1411 91)⟩,(R (R Z2140 u44 44) u58 58),(R u53 Z2761 53)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3095,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z928,Z3861,Z928,Z928⟩,Z1575,Z2346⟩,⟨⟨Z421,(R u96 Z3300 96),Z421,Z421⟩,⟨(R u70 Z1093 70),Z3952,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1769 u36 36),(R Z2459 u64 64)⟩,⟨⟨Z580,Z3489,Z580,Z580⟩,⟨Z1283,Z4042,Z1283,Z1283⟩,(R u7 Z1974 7),(R Z2620 u59 59)⟩,⟨⟨Z752,Z3696,Z752,Z752⟩,Z1434,Z2183,Z2806⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z3155 u117 117),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z972,Z3883,Z972,Z972⟩,(R u96 Z1629 96),Z2368⟩,⟨⟨Z457,Z3335,Z457,Z457⟩,⟨(R u7 Z1127 7),Z3976,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u100 Z1846 100),Z2484⟩,⟨⟨(R Z628 u69 69),Z3525,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1320 u122 122),Z4081,(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z2013,Z2675⟩,⟨⟨(R u1 Z808 1),Z3737,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1477,Z2268,Z2824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z860,Z3782,Z860,Z860⟩,Z1514,Z2312⟩,⟨⟨Z315,(R Z3210 u122 122),Z315,Z315⟩,⟨Z1003,Z3917,Z1003,Z1003⟩,(R u65 Z1675 65),Z2392⟩,⟨⟨Z527,Z3403,Z527,Z527⟩,⟨(R u96 Z1194 96),Z4002,(R u96 Z1194 96),(R u96 Z1194 96)⟩,(R u6 Z1909 6),Z2541⟩,⟨⟨(R u70 Z674 70),Z3595,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1395,(R Z4130 u107 107),Z1395,Z1395⟩,(R u121 Z2096 121),(R (R u53 Z2722 53) u61 61)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u121 (R u91 Z3038 91) 121),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z895,Z3831,Z895,Z895⟩,(R u96 (R u91 Z1561 91) 96),Z2332⟩,⟨⟨(R u1 Z383 1),Z3257,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1065 6),Z3937,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1724,(R Z2429 u107 107)⟩,⟨⟨Z562,Z3443,Z562,Z562⟩,⟨(R u121 (R u91 Z1258 91) 121),Z4025,(R u121 (R u91 Z1258 91) 121),(R u121 (R u91 Z1258 91) 121)⟩,(R u70 Z1947 70),Z2586⟩,⟨⟨(R u71 Z717 71),Z3641,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1415,Z4152,Z1415,Z1415⟩,Z2147,(R u56 Z2766 56)⟩⟩,⟨⟨⟨(R u6 Z262 6),(R Z3099 u122 122),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u91 Z935 91),Z3866,(R u91 Z935 91),(R u91 Z935 91)⟩,(R u96 Z1614 96),Z2354⟩,⟨⟨Z428,(R u96 Z3309 96),Z428,Z428⟩,⟨(R u70 Z1100 70),(R Z3960 u107 107),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1784,Z2464⟩,⟨⟨(R Z601 u5 5),Z3500,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1293 u58 58),Z4049,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u71 Z1988 71),Z2627⟩,⟨⟨(R u96 Z775 96),Z3708,(R u96 Z775 96),(R u96 Z775 96)⟩,Z1445,(R (R Z2193 u44 44) u59 59),(R u56 (R u53 Z2810 53) 56)⟩⟩,⟨⟨⟨(R u7 Z292 7),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R Z976 u52 52),Z3895,(R Z976 u52 52),(R Z976 u52 52)⟩,(R u96 Z1635 96),Z2374⟩,⟨⟨Z466,Z3351,Z466,Z466⟩,⟨(R u71 Z1142 71),Z3980,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u100 Z1850 100),Z2488⟩,⟨⟨(R u6 Z638 6),Z3546,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R u91 Z1356 91),Z4087,(R u91 Z1356 91),(R u91 Z1356 91)⟩,(R u100 Z2038 100),Z2682⟩,⟨⟨(R u65 Z821 65),Z3746,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1481,Z2278,(R (R Z2854 u117 117) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R u56 Z2863 56),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z832 65),Z3757,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1491,(R Z2299 u61 61)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3186,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z982,Z3900,Z982,Z982⟩,Z1640,Z2380⟩,⟨⟨Z474,Z3375,Z474,Z474⟩,⟨(R u71 Z1152 71),Z3987,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u53 Z1860 53),(R u57 (R u53 Z2499 53) 57)⟩,⟨⟨(R u6 Z648 6),Z3564,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R u91 Z1368 91),Z4115,(R u91 Z1368 91),(R u91 Z1368 91)⟩,Z2064,(R u100 Z2693 100)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u121 Z2939 121),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z873,Z3789,Z873,Z873⟩,(R u96 Z1520 96),Z2318⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u53 Z1022 53),Z3922,(R u53 Z1022 53),(R u53 Z1022 53)⟩,(R u65 Z1685 65),Z2398⟩,⟨⟨Z539,Z3415,Z539,Z539⟩,⟨(R u57 Z1225 57),Z4011,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u6 Z1920 6),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R u7 Z688 7),Z3608,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R u91 Z1404 91),Z4137,(R u91 Z1404 91),(R u91 Z1404 91)⟩,(R Z2112 u107 107),(R u56 (R u53 Z2754 53) 56)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z902,Z3839,Z902,Z902⟩,(R u96 (R u91 Z1566 91) 96),Z2337⟩,⟨⟨(R u65 Z402 65),Z3262,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u6 Z1074 6),Z3943,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u100 Z1733 100),Z2435⟩,⟨⟨Z573,Z3463,Z573,Z573⟩,⟨Z1271,Z4032,Z1271,Z1271⟩,Z1958,(R Z2593 u122 122)⟩,⟨⟨(R u71 Z727 71),Z3661,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R u96 Z1420 96),Z4166,(R u96 Z1420 96),(R u96 Z1420 96)⟩,Z2161,Z2796⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z3104 u122 122),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z951,Z3876,Z951,Z951⟩,(R u96 Z1620 96),Z2360⟩,⟨⟨Z440,Z3320,Z440,Z440⟩,⟨(R u7 Z1113 7),Z3965,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u100 Z1833 100),Z2473⟩,⟨⟨Z612,Z3510,Z612,Z612⟩,⟨Z1307,Z4056,Z1307,Z1307⟩,(R u71 Z1999 71),Z2639⟩,⟨⟨Z792,Z3716,Z792,Z792⟩,Z1455,Z2261,(R u56 Z2815 56)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u56 (R Z2882 u52 52) 56),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z845,Z3761,Z845,Z845⟩,(R Z1505 u32 32),Z2304⟩,⟨⟨(R u71 Z308 71),Z3199,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z993,Z3904,Z993,Z993⟩,(R u1 Z1650 1),Z2384⟩,⟨⟨(R Z495 u27 27),Z3382,(R Z495 u27 27),(R Z495 u27 27)⟩,⟨Z1158,(R Z3995 u107 107),Z1158,Z1158⟩,Z1879,(R u57 (R u53 Z2506 53) 57)⟩,⟨⟨Z656,Z3570,Z656,Z656⟩,⟨(R u91 Z1372 91),Z4121,(R u91 Z1372 91),(R u91 Z1372 91)⟩,(R u57 Z2074 57),(R u53 Z2706 53)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u121 Z2943 121),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z880,Z3806,Z880,Z880⟩,Z1526,Z2325⟩,⟨⟨Z368,Z3243,Z368,Z368⟩,⟨Z1041,Z3926,Z1041,Z1041⟩,Z1701,Z2410⟩,⟨⟨(R Z552 u44 44),Z3425,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R Z1237 u27 27),Z4015,(R Z1237 u27 27),(R Z1237 u27 27)⟩,(R u6 Z1925 6),Z2570⟩,⟨⟨(R u7 Z697 7),Z3613,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R u96 (R u91 Z1408 91) 96),Z4141,(R u96 (R u91 Z1408 91) 96),(R u96 (R u91 Z1408 91) 96)⟩,Z2126,(R u53 Z2758 53)⟩⟩,⟨⟨⟨Z188,Z3085,Z188,Z188⟩,⟨(R Z924 u27 27),Z3858,(R Z924 u27 27),(R Z924 u27 27)⟩,(R u91 Z1571 91),Z2342⟩,⟨⟨(R u65 Z411 65),(R u96 Z3294 96),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1086 70),Z3947,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1760,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z577,Z3472,Z577,Z577⟩,⟨Z1277,Z4039,Z1277,Z1277⟩,(R u7 Z1968 7),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z739,Z3670,Z739,Z739⟩,Z1430,(R Z2168 u122 122),(R (R Z2802 u117 117) u120 120)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u121 Z3143 121),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z957,Z3880,Z957,Z957⟩,(R u96 Z1626 96),Z2365⟩,⟨⟨Z451,Z3328,Z451,Z451⟩,⟨(R u7 Z1122 7),Z3973,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u100 Z1841 100),Z2477⟩,⟨⟨Z622,Z3519,Z622,Z622⟩,⟨(R Z1317 u122 122),Z4062,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u71 Z2004 71),Z2644⟩,⟨⟨(R u1 Z802 1),Z3722,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1466,Z2265,(R u53 Z2820 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u57 Z2926 57),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z854,Z3776,Z854,Z854⟩,(R u96 Z1511 96),Z2309⟩,⟨⟨(R u71 Z312 71),(R Z3206 u122 122),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1000,Z3908,Z1000,Z1000⟩,(R u1 Z1659 1),Z2388⟩,⟨⟨(R u91 Z506 91),Z3388,(R u91 Z506 91),(R u91 Z506 91)⟩,⟨(R u56 Z1176 56),Z3999,(R u56 Z1176 56),(R u56 Z1176 56)⟩,(R (R Z1901 u69 69) u117 117),(R u121 Z2528 121)⟩,⟨⟨(R u70 Z668 70),Z3589,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1389,(R Z4125 u107 107),Z1389,Z1389⟩,(R u57 Z2081 57),(R u53 Z2713 53)⟩⟩,⟨⟨⟨Z88,(R u121 Z3027 121),Z88,Z88⟩,⟨Z889,Z3828,Z889,Z889⟩,Z1550,Z2329⟩,⟨⟨(R u1 Z377 1),Z3254,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1057,Z3934,Z1057,Z1057⟩,(R u100 Z1720 100),Z2418⟩,⟨⟨Z557,Z3434,Z557,Z557⟩,⟨(R u121 Z1252 121),(R Z4022 u107 107),(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u70 Z1941 70),Z2579⟩,⟨⟨(R u7 Z706 7),Z3635,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R u96 Z1412 96),Z4147,(R u96 Z1412 96),(R u96 Z1412 96)⟩,(R (R Z2141 u44 44) u58 58),(R u53 Z2762 53)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3096,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u91 Z929 91),Z3862,(R u91 Z929 91),(R u91 Z929 91)⟩,Z1576,Z2348⟩,⟨⟨Z424,Z3302,Z424,Z424⟩,⟨(R u70 Z1095 70),Z3957,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u100 Z1773 100),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z590,Z3491,Z590,Z590⟩,⟨Z1286,Z4045,Z1286,Z1286⟩,(R u7 Z1976 7),Z2621⟩,⟨⟨(R Z760 u32 32),Z3701,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1439,Z2188,(R u56 (R u53 Z2807 53) 56)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3158,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z973 u52 52),Z3884,(R Z973 u52 52),(R Z973 u52 52)⟩,(R u96 Z1632 96),Z2369⟩,⟨⟨Z459,Z3337,Z459,Z459⟩,⟨(R u7 Z1129 7),Z3977,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u100 Z1847 100),Z2485⟩,⟨⟨(R Z631 u69 69),Z3531,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R Z1321 u122 122),Z4082,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u56 Z2019 56),(R u100 Z2676 100)⟩,⟨⟨(R u1 Z809 1),Z3739,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1478,(R u100 Z2269 100),Z2849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u121 Z2935 121),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z863,Z3783,Z863,Z863⟩,Z1516,Z2313⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3211,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1004,Z3918,Z1004,Z1004⟩,(R u65 Z1676 65),Z2393⟩,⟨⟨Z528,Z3408,Z528,Z528⟩,⟨(R u96 Z1200 96),Z4003,(R u96 Z1200 96),(R u96 Z1200 96)⟩,(R u6 Z1912 6),Z2547⟩,⟨⟨(R u70 Z676 70),Z3596,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R (R Z1398 u27 27) u32 32),(R Z4131 u107 107),(R (R Z1398 u27 27) u32 32),(R (R Z1398 u27 27) u32 32)⟩,(R u121 Z2098 121),(R (R u53 Z2724 53) u61 61)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u121 (R u91 Z3040 91) 121),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z896,Z3832,Z896,Z896⟩,(R u96 Z1562 96),Z2333⟩,⟨⟨(R u1 Z385 1),Z3258,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1067 6),Z3938,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1725,(R Z2430 u107 107)⟩,⟨⟨Z563,Z3445,Z563,Z563⟩,⟨(R u121 Z1260 121),Z4026,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u70 Z1949 70),(R Z2588 u122 122)⟩,⟨⟨(R u71 Z720 71),Z3642,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1416,Z4155,Z1416,Z1416⟩,Z2148,(R u56 Z2767 56)⟩⟩,⟨⟨⟨(R u6 Z263 6),(R Z3100 u122 122),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z937,Z3868,Z937,Z937⟩,(R u96 Z1615 96),Z2356⟩,⟨⟨Z431,(R Z3311 u120 120),Z431,Z431⟩,⟨(R u70 Z1102 70),Z3961,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1798 u107 107),Z2465⟩,⟨⟨(R Z602 u5 5),Z3501,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1294 u58 58),Z4052,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u71 Z1991 71),Z2629⟩,⟨⟨(R u96 Z777 96),Z3710,(R u96 Z777 96),(R u96 Z777 96)⟩,(R Z1450 u61 61),(R (R Z2194 u44 44) u59 59),(R u56 Z2811 56)⟩⟩,⟨⟨⟨(R u7 Z293 7),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R Z977 u52 52),Z3896,(R Z977 u52 52),(R Z977 u52 52)⟩,(R u96 Z1636 96),Z2376⟩,⟨⟨Z468,Z3352,Z468,Z468⟩,⟨(R u71 Z1144 71),Z3981,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u100 Z1851 100),(R u57 Z2490 57)⟩,⟨⟨(R u6 Z641 6),Z3550,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R u91 Z1360 91),Z4088,(R u91 Z1360 91),(R u91 Z1360 91)⟩,Z2039,(R u100 Z2683 100)⟩,⟨⟨(R u65 Z824 65),Z3749,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1486,Z2281,(R (R Z2855 u117 117) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2476267 ok2476267)
