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
private def s2476677 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 3195205) (lf 548871) (lf 548871)) (lf 96218610196643) (lf 125908377182403) (lf 6913040483)) (node (node (lf 1695889) (lf 3219847) (lf 1695889) (lf 1695889)) (lf 11879702695) (lf 7449747535) (lf 892973)) (node (node (lf 10268893331) (lf 15033491552) (lf 10268893331) (lf 10268893331)) (lf 66524279119897) (lf 1540282755446358086) (lf 140754200477912)) (node (node (lf 2214846491) (lf 123157382692916) (lf 2214846491) (lf 2214846491)) (lf 139100905971885) (lf 139103053766813) (lf 3482023))) (node (node (node (lf 73733) (lf 3539285) (lf 73733) (lf 73733)) (lf 89462576903014139050622984) (lf 14564253893) (lf 59930162520133)) (node (node (lf 1712273) (lf 1089543) (lf 1712273) (lf 1712273)) (lf 11879686313) (lf 16040845519) (lf 909415)) (node (node (lf 119307817394327) (lf 12080783412) (lf 119307817394327) (lf 119307817394327)) (lf 136901614280873) (lf 1117015867454554264) (lf 1711436585126035516)) (node (node (lf 14966579351) (lf 119860995244116) (lf 14966579351) (lf 14966579351)) (lf 17114325151) (lf 53332690001999) (lf 3326223))) (node (node (node (lf 9739988966106397196292) (lf 3473761) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 102815948431523) (lf 113813212455107) (lf 127008828350631)) (node (node (lf 14161240211) (lf 1089622) (lf 14161240211) (lf 14161240211)) (lf 12550824083) (lf 6107619411) (lf 139654017630382)) (node (node (lf 10404224882845128286226) (lf 16644186232) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 11584834533905444192282) (lf 9224371956933029675210) (lf 210015244632126)) (node (node (lf 6644080675) (lf 126458467762266) (lf 6644080675) (lf 6644080675)) (lf 855787295642878112) (lf 140202699612367) (lf 3244315))) (node (node (node (lf 1679493) (lf 3482023) (lf 1679493) (lf 1679493)) (lf 11879686309) (lf 7315628109) (lf 8120999977)) (node (node (lf 117110136283283) (lf 1187975) (lf 117110136283283) (lf 117110136283283)) (lf 846777897163571348) (lf 1531274456545771540) (lf 2056419)) (node (node (lf 2214830101) (lf 139648178307096) (lf 2214830101) (lf 2214830101)) (lf 11658617006051033448476) (lf 53332555767885) (lf 17249067233)) (node (node (lf 55528894308389) (lf 138555109113976) (lf 55528894308389) (lf 55528894308389)) (lf 14161584323) (lf 123710025212121) (lf 3424565)))) (node (node (node (node (lf 9518817198302440767492) (lf 3227975) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127005338443943) (lf 125908377247941) (lf 843875)) (node (node (lf 1433759) (lf 3441021) (lf 1433759) (lf 1433759)) (lf 12819226795) (lf 6375989319) (lf 8389501029)) (node (node (lf 1253401) (lf 15436144742) (lf 1253401) (lf 1253401)) (lf 12416622745) (lf 1540282755446259734) (lf 140754200232120)) (node (node (lf 2080595991) (lf 138550545711156) (lf 2080595991) (lf 2080595991)) (lf 69823216705583) (lf 139103322218701) (lf 3178761))) (node (node (node (lf 1122437) (lf 3473751) (lf 1122437) (lf 1122437)) (lf 828759099802173604) (lf 118761216065732) (lf 130307497681093)) (node (node (lf 3422724115) (lf 1187973) (lf 3422724115) (lf 3422724115)) (lf 3557187619) (lf 6510223437) (lf 8523735143)) (node (node (lf 119309428007061) (lf 14228267092) (lf 119309428007061) (lf 119309428007061)) (lf 16711622809) (lf 12765570287955625000986) (lf 139105067180253)) (node (node (lf 53328528777241) (lf 136353669906516) (lf 53328528777241) (lf 53328528777241)) (lf 140200551866543) (lf 69825498701855) (lf 3227925))) (node (node (node (lf 237585) (lf 3359079) (lf 237585) (lf 237585)) (lf 3288703019) (lf 113263389532354) (lf 1071983720075411622)) (node (node (lf 46730922074131) (lf 15033475168) (lf 46730922074131) (lf 46730922074131)) (lf 33538661834773) (lf 102157552558725185994768402) (lf 7449976913)) (node (node (lf 120409073885339) (lf 17046839422) (lf 120409073885339) (lf 120409073885339)) (lf 9224227824150620029082) (lf 9224362949183415074970) (lf 140204578824415)) (node (node (lf 11476967587) (lf 125359358771296) (lf 11476967587) (lf 11476967587)) (lf 1153025970560958624) (lf 1144037465621479582) (lf 3277089))) (node (node (node (lf 918828892453732484) (lf 3424627) (lf 918828892453732484) (lf 918828892453732484)) (lf 15906218149) (lf 15906480331) (lf 7315677259)) (node (node (lf 117110136348821) (lf 11275395112) (lf 117110136348821) (lf 117110136348821)) (lf 12819308711) (lf 119311307530389) (lf 1859763)) (node (node (lf 6241624093) (lf 11274993704) (lf 6241624093) (lf 6241624093)) (lf 12685107357) (lf 68725987057693) (lf 17249018081)) (node (lf 125905424130211) (lf 15235342531) (lf 123710025113761) (lf 3359035)))) (node (node (node (node (lf 1204359) (lf 3178833) (lf 1204359) (lf 1204359)) (lf 15503515811) (lf 56630687948871) (lf 811043)) (node (node (lf 1187857) (lf 3359103) (lf 1187857) (lf 1187857)) (lf 16040583343) (lf 14027448519) (lf 139104127590605)) (node (node (lf 10330428900450345598996) (lf 16912539772) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 2039993) (lf 123709622493337) (lf 17114816731)) (node (node (lf 10805829787) (lf 119859250413626) (lf 10805829787) (lf 10805829787)) (lf 1564859) (lf 8265136760400524181660) (lf 3244301))) (node (node (node (lf 73735) (lf 3440987) (lf 73735) (lf 73735)) (lf 828759099802157192) (lf 118761216065672) (lf 125909249589412)) (node (node (lf 82814444134824463330082835) (lf 11275378728) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1482931) (lf 15101206735) (lf 7449927759)) (node (node (lf 7969822190145161576596) (lf 14630920282) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 34638710399003) (lf 122610379350219) (lf 1153060609606910172)) (node (node (lf 15100813471) (lf 15033172054) (lf 15100813471) (lf 15100813471)) (lf 12819341489) (lf 69825364451359) (lf 3227927))) (node (node (node (lf 368645) (lf 3391851) (lf 368645) (lf 368645)) (lf 3288703013) (lf 5167996997) (lf 843877)) (node (node (lf 46732801155093) (lf 15436128358) (lf 46732801155093) (lf 46732801155093)) (lf 11363446580124630417428) (lf 14698569923) (lf 811091)) (node (node (lf 120409073868947) (lf 116558433779736) (lf 120409073868947) (lf 120409073868947)) (lf 1548349) (lf 53332555817037) (lf 9445881521099197104318)) (node (node (lf 15235080355) (lf 139653010145376) (lf 15235080355) (lf 15235080355)) (lf 5033730115) (lf 53332690051153) (lf 3457321))) (node (node (node (lf 253959) (lf 3252619) (lf 253959) (lf 253959)) (lf 7449485359) (lf 14832738501) (lf 1630363545496207434)) (node (node (lf 7822230220957885309060) (lf 12483354682) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 1107989974287270054) (lf 121510330671253) (lf 16712130791)) (node (node (lf 14832345243) (lf 126455112319016) (lf 14832345243) (lf 14832345243)) (lf 139100906021045) (lf 123709890978005) (lf 3195139)) (node (lf 125905692598437) (lf 46734412128323) (lf 123709890896033) (lf 3244349)))) (node (node (node (node (lf 1597587) (lf 3375445) (lf 1597587) (lf 1597587)) (lf 2751782949) (lf 15503777987) (lf 15504007363)) (node (node (lf 663569) (lf 3473791) (lf 663569) (lf 663569)) (lf 3288703017) (lf 14966972619) (lf 130307430383788)) (node (node (lf 88520954929301) (lf 10201735192) (lf 88520954929301) (lf 88520954929301)) (lf 12416622761) (lf 16711950553) (lf 2072701)) (node (node (lf 10671579287) (lf 136351925076026) (lf 10671579287) (lf 10671579287)) (lf 1564847) (lf 1826911) (lf 3211535))) (node (node (node (lf 1122439) (lf 3318163) (lf 1122439) (lf 1122439)) (lf 3959808043) (lf 6107537483) (lf 6913024071)) (node (node (lf 14161191059) (lf 12483338298) (lf 14161191059) (lf 14161191059)) (lf 1532083) (lf 5839167571) (lf 69826438291503)) (node (node (lf 1269787) (lf 15302008932) (lf 1269787) (lf 1269787)) (lf 34638576115739) (lf 121510733373595) (lf 1153060608667254972)) (node (node (lf 8264866511433774596240) (lf 16912449622) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 12685025441) (lf 140202833862875) (lf 3424537))) (node (node (node (lf 1286289) (lf 3375473) (lf 1286289) (lf 1286289)) (lf 11879686315) (lf 6241787981) (lf 843817)) (node (node (lf 99516071190675) (lf 16912523388) (lf 99516071190675) (lf 99516071190675)) (lf 103916265447573) (lf 51132995625029) (lf 2056439)) (node (node (lf 2214830107) (lf 125354526933016) (lf 2214830107) (lf 2214830107)) (lf 68723570860077) (lf 68725718605909) (lf 141304359002337)) (node (node (lf 29139809902627) (lf 139653278580836) (lf 29139809902627) (lf 29139809902627)) (lf 6644359235) (lf 1585320401457348640) (lf 3178801))) (node (node (node (lf 647215) (lf 3449251) (lf 647215) (lf 647215)) (lf 7449468967) (lf 1695823) (lf 1941613)) (node (node (lf 47830836371475) (lf 1106006) (lf 47830836371475) (lf 47830836371475)) (lf 1107989973884518550) (lf 990909030104334484) (lf 2023655)) (node (node (lf 12684861589) (lf 102266661453876) (lf 12684861589) (lf 12684861589)) (lf 12685058205) (lf 121510733455565) (lf 3326211)) (node (lf 8412490009117514285188) (lf 13758931139) (lf 9445746397716005126304) (lf 3309887))))) (node (node (node (node (node (lf 286739) (lf 3342661) (lf 286739) (lf 286739)) (lf 11342766243) (lf 14295867589) (lf 827491)) (node (node (lf 1302663) (lf 3375485) (lf 1302663) (lf 1302663)) (lf 12819243183) (lf 5302214727) (lf 8389501029)) (node (node (lf 10671562903) (lf 15301640199) (lf 10671562903) (lf 10671562903)) (lf 66524279021593) (lf 12617996332616565440534) (lf 140754200477880)) (node (node (lf 2214846487) (lf 125356405981236) (lf 2214846487) (lf 2214846487)) (lf 139100905971869) (lf 123709890928845) (lf 3514795))) (node (node (node (lf 172037) (lf 3359063) (lf 172037) (lf 172037)) (lf 97318121824421) (lf 14564335815) (lf 7315693637)) (node (node (lf 1204243) (lf 139269) (lf 1204243) (lf 1204243)) (lf 797232803100295312) (lf 8781650092566125297862) (lf 1040495)) (node (node (lf 119307280507017) (lf 12482723857) (lf 119307280507017) (lf 119307280507017)) (lf 136901614280857) (lf 1794139) (lf 1711436585126035516)) (node (node (lf 14966841503) (lf 123159530176596) (lf 14966841503) (lf 14966841503)) (lf 12819325103) (lf 69825498701911) (lf 3490067))) (node (node (node (lf 9740061023700435124228) (lf 3490145) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 102816082649251) (lf 120410416455883) (lf 131407143297191)) (node (node (lf 7748434236364146507923) (lf 14630469637) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1482805) (lf 5839151171) (lf 131407076245678)) (node (node (lf 10404368998033204142098) (lf 16912449553) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 103916399583387) (lf 8191345281055680184474) (lf 210015244501054)) (node (node (lf 6644097059) (lf 136354072559706) (lf 6644097059) (lf 6644097059)) (lf 1153025970829459632) (lf 140202699612319) (lf 3277083))) (node (node (node (lf 1417373) (lf 3506545) (lf 1417373) (lf 1417373)) (lf 12685025453) (lf 14027432139) (lf 991273)) (node (node (lf 99516339658901) (lf 10200743943) (lf 99516339658901) (lf 99516339658901)) (lf 828761849185206420) (lf 1531270608053633044) (lf 2056403)) (node (node (lf 4093911069) (lf 98967321215016) (lf 4093911069) (lf 4093911069)) (lf 11658900734477227884572) (lf 68725987057749) (lf 141304224751841)) (node (node (lf 55528894341157) (lf 139654620758136) (lf 55528894341157) (lf 55528894341157)) (lf 15235326147) (lf 141302345490653) (lf 3473717)))) (node (node (node (node (lf 1204357) (lf 3342663) (lf 1204357) (lf 1204357)) (lf 15503532199) (lf 8412670172895966150788) (lf 6913024067)) (node (node (lf 1695903) (lf 3473789) (lf 1695903) (lf 1695903)) (lf 16040452267) (lf 7449731143) (lf 8389501005)) (node (node (lf 18143619768341) (lf 16643981319) (lf 18143619768341) (lf 18143619768341)) (lf 16711622837) (lf 12617996332616565440534) (lf 17114833147)) (node (node (lf 6375596059) (lf 139650057355316) (lf 6375596059) (lf 6375596059)) (lf 69823216705567) (lf 139103322218653) (lf 3227913))) (node (node (node (lf 1220741) (lf 3490135) (lf 1220741) (lf 1220741)) (lf 792726454291169416) (lf 972891882010476680) (lf 130307497435301)) (node (node (lf 1812127763) (lf 10200743941) (lf 1812127763) (lf 1812127763)) (lf 3557187603) (lf 12396644407632502292496) (lf 8523735119)) (node (node (lf 119309428007049) (lf 704529) (lf 119309428007049) (lf 119309428007049)) (lf 136901614182553) (lf 12765561280206010400794) (lf 139105067180221)) (node (node (lf 10625473221738958618640) (lf 138552693194836) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 140200551866527) (lf 69825364451415) (lf 3277077))) (node (node (node (lf 368657) (lf 3424615) (lf 368657) (lf 368657)) (lf 3020251173) (lf 119860593524939) (lf 1108012517094375590)) (node (node (lf 46732801122323) (lf 15301640197) (lf 46732801122323) (lf 46732801122323)) (lf 33538930286613) (lf 14698586323) (lf 909393)) (node (node (lf 102815008776339) (lf 92369177608216) (lf 102815008776339) (lf 102815008776339)) (lf 9224227824150619963546) (lf 9224371956382669815962) (lf 9445881521099734106334)) (node (node (lf 12013838499) (lf 126458870415456) (lf 12013838499) (lf 12013838499)) (lf 1153024871049330848) (lf 1144037465621381278) (lf 3293473))) (node (node (node (lf 253969) (lf 3473779) (lf 253969) (lf 253969)) (lf 15906349229) (lf 14027432133) (lf 7449894987)) (node (node (lf 6641530511650192507012) (lf 12080021511) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12819161239) (lf 121510330785941) (lf 1728691)) (node (node (lf 10805813403) (lf 119858042454056) (lf 10805813403) (lf 10805813403)) (lf 16980091067) (lf 68725718556749) (lf 1157564759124410592)) (node (lf 125905692565667) (lf 15235375299) (lf 141302345474265) (lf 3391803)))) (node (node (node (node (lf 1335431) (lf 3211601) (lf 1335431) (lf 1335431)) (lf 15503581351) (lf 12027664488512300269574) (lf 15504023779)) (node (node (lf 139273) (lf 3383707) (lf 139273) (lf 139273)) (lf 8781505959783715651750) (lf 14966989007) (lf 139104127590573)) (node (node (lf 10330428896601853558792) (lf 17046683655) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 12416524441) (lf 16711885013) (lf 17114816699)) (node (node (lf 10805829783) (lf 123157785346106) (lf 10805829783) (lf 10805829783)) (lf 12819325103) (lf 9298167940976811278492) (lf 3260685))) (node (node (node (lf 188423) (lf 3490139) (lf 188423) (lf 188423)) (lf 1400875) (lf 118761216049288) (lf 1062975421309026468)) (node (node (lf 10134659219) (lf 12080021509) (lf 10134659219) (lf 10134659219)) (lf 12550840499) (lf 15101206733) (lf 8523735119)) (node (node (lf 7969822186296669536392) (lf 15033171985) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 33539064487979) (lf 138003676373211) (lf 1153060609606910140)) (node (node (lf 10805813401) (lf 15301640278) (lf 10805813401) (lf 10805813401)) (lf 17248542909) (lf 69825364418639) (lf 3277079))) (node (node (node (lf 368669) (lf 3441003) (lf 368669) (lf 368669)) (lf 7315234853) (lf 6241755211) (lf 8121016421)) (node (node (lf 46732801187861) (lf 16643981317) (lf 46732801187861) (lf 46732801187861)) (lf 11363464594523139899412) (lf 14698569875) (lf 811059)) (node (node (lf 837756402579759250) (lf 10201251864) (lf 837756402579759250) (lf 837756402579759250)) (lf 33539064504365) (lf 68725987057755) (lf 9445881518900173848766)) (node (node (lf 8338730055520019054755) (lf 126459138850916) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 6644342851) (lf 53332690051105) (lf 3162411))) (node (node (node (lf 385031) (lf 3375481) (lf 385031) (lf 385031)) (lf 4228243499) (lf 15906480325) (lf 1630363545496207402)) (node (node (lf 1237015) (lf 14227767303) (lf 1237015) (lf 1237015)) (lf 1107989974287270038) (lf 990910679573217476) (lf 2040055)) (node (node (lf 10805813397) (lf 136350717116456) (lf 10805813397) (lf 10805813397)) (lf 139100906021037) (lf 123709890977997) (lf 3219847)) (node (lf 125906229469349) (lf 55531042021443) (lf 9445746397716005191888) (lf 3277117)))) (node (node (node (node (lf 1597603) (lf 3391829) (lf 1597603) (lf 1597603)) (lf 3288670245) (lf 15503843527) (lf 15504007331)) (node (node (lf 1187977) (lf 3506559) (lf 1187977) (lf 1187977)) (lf 11215841098488869093392) (lf 16040714443) (lf 138554371571884)) (node (node (lf 101715094462613) (lf 11274616849) (lf 101715094462613) (lf 101715094462613)) (lf 12416622745) (lf 15101272217) (lf 208915598770268)) (node (node (lf 12819095707) (lf 138550948364346) (lf 12819095707) (lf 12819095707)) (lf 1564831) (lf 53332690034775) (lf 3244303))) (node (node (node (lf 1237127) (lf 3375457) (lf 1237127) (lf 1237127)) (lf 3959775267) (lf 6107553867) (lf 7449927751)) (node (node (lf 10403111059) (lf 14227767301) (lf 10403111059) (lf 10403111059)) (lf 1466531) (lf 6107603027) (lf 140203773452495)) (node (node (lf 50031738724379) (lf 15435874321) (lf 50031738724379) (lf 50031738724379)) (lf 11584834534455804051498) (lf 138003542139035) (lf 2089087)) (node (node (lf 1335331) (lf 17046683734) (lf 1335331) (lf 1335331)) (lf 17248526513) (lf 123710025195679) (lf 3490073))) (node (node (node (lf 1417361) (lf 3408241) (lf 1417361) (lf 1417361)) (lf 11611234469) (lf 7315529805) (lf 8121016361)) (node (node (lf 117108257235091) (lf 17046683653) (lf 117108257235091) (lf 117108257235091)) (lf 101716973625493) (lf 51132995624981) (lf 2023651)) (node (node (lf 1946378261) (lf 126454038577176) (lf 1946378261) (lf 1946378261)) (lf 68723570860061) (lf 51133398294557) (lf 17249067261)) (node (node (lf 29140078338083) (lf 136354877866086) (lf 29140078338083) (lf 29140078338083)) (lf 6644392003) (lf 12986944728738600452128) (lf 3211569))) (node (node (node (lf 9961593105864873607174) (lf 3473785) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 7449600047) (lf 5436465227) (lf 893029)) (node (node (lf 10256524826167014998022) (lf 14630469639) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 1515577) (lf 990910679573102740) (lf 2039929)) (node (node (lf 14832345237) (lf 116560312827956) (lf 14832345237) (lf 14832345237)) (lf 16980091061) (lf 139103053766869) (lf 3350935)) (node (lf 8412526040113556504708) (lf 14295802051) (lf 9445746397715736690848) (lf 3350935))))) (node (node (node (node (node (lf 548883) (lf 3162439) (lf 548883) (lf 548883)) (lf 127004935774371) (lf 15369609413) (lf 6778806339)) (node (node (lf 1433735) (lf 3391869) (lf 1433735) (lf 1433735)) (lf 16040468655) (lf 6375989323) (lf 8389501005)) (node (node (lf 10671546515) (lf 15301927012) (lf 10671546515) (lf 10671546515)) (lf 1515701) (lf 1540282755446358038) (lf 1153058410315055288)) (node (node (lf 4228128799) (lf 126455917625396) (lf 4228128799) (lf 4228128799)) (lf 9298010295745849426076) (lf 139103322218709) (lf 3547567))) (node (node (node (lf 303109) (lf 3408215) (lf 303109) (lf 303109)) (lf 92919941079177) (lf 14564253833) (lf 7315693605)) (node (node (lf 1543675923) (lf 1187845) (lf 1543675923) (lf 1543675923)) (lf 1466419) (lf 1712209) (lf 909391)) (node (node (lf 119309428007063) (lf 12483436602) (lf 119309428007063) (lf 119309428007063)) (lf 12416524441) (lf 52233044189259) (lf 1711436585126035516)) (node (node (lf 1318945) (lf 125358553464916) (lf 1318945) (lf 1318945)) (lf 12819325087) (lf 53332690001951) (lf 3178773))) (node (node (node (lf 11342651529) (lf 3514795) (lf 11342651529) (lf 11342651529)) (lf 95669055742114) (lf 120410282221763) (lf 1108016365720846534)) (node (node (lf 1220629) (lf 14630821978) (lf 1220629) (lf 1220629)) (lf 33538930286643) (lf 5839151123) (lf 139654017433774)) (node (node (lf 87421711769747) (lf 16912621692) (lf 87421711769747) (lf 87421711769747)) (lf 7010609527555859234970) (lf 9224371956933029675162) (lf 1720444884026638398)) (node (node (lf 6644129827) (lf 138553095848026) (lf 6644129827) (lf 6644129827)) (lf 1153025970829459616) (lf 1144037465621479630) (lf 3178785))) (node (node (node (lf 1679517) (lf 3359091) (lf 1679517) (lf 1679517)) (lf 15906250925) (lf 13758980293) (lf 7449976931)) (node (node (lf 117108525703317) (lf 10201653272) (lf 117108525703317) (lf 117108525703317)) (lf 846776247694688404) (lf 12544200348022960848916) (lf 2056371)) (node (node (lf 4093878293) (lf 102265856147496) (lf 4093878293) (lf 4093878293)) (lf 12685107381) (lf 53332555767837) (lf 17249050873)) (node (node (lf 88255274378863047984037892) (lf 139654889193596) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 13624729795) (lf 123710025212065) (lf 3506485)))) (node (node (node (node (lf 1335429) (lf 3162443) (lf 1335429) (lf 1335429)) (lf 11745419427) (lf 1630279) (lf 6913024035)) (node (node (lf 1695919) (lf 3506557) (lf 1695919) (lf 1695919)) (lf 12819226791) (lf 7449862223) (lf 8389500973)) (node (node (lf 31338296188951) (lf 16644104312) (lf 31338296188951) (lf 31338296188951)) (lf 1515689) (lf 15101272277) (lf 16980599003)) (node (node (lf 4228112407) (lf 116560715481146) (lf 4228112407) (lf 4228112407)) (lf 1432179320012783646) (lf 139103053717709) (lf 3178765))) (node (node (node (lf 1351813) (lf 3359067) (lf 1351813) (lf 1351813)) (lf 828755251310133384) (lf 114362498449544) (lf 129757741859012)) (node (node (lf 3422740499) (lf 10201636888) (lf 3422740499) (lf 3422740499)) (lf 3959840803) (lf 14027448525) (lf 8523735087)) (node (node (lf 6789122479188201341064) (lf 1187926) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1531963) (lf 12765570287405265141786) (lf 141304224653533)) (node (node (lf 10625756950164884652048) (lf 139652204838996) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 17114325167) (lf 52232909938719) (lf 3162391))) (node (node (node (lf 630801) (lf 3457383) (lf 630801) (lf 630801)) (lf 4094009387) (lf 1679437) (lf 1108016365720617126)) (node (node (lf 29139004497941) (lf 15301910628) (lf 29139004497941) (lf 29139004497941)) (lf 11363464596172608782372) (lf 14295916739) (lf 663601)) (node (node (lf 120407194820755) (lf 98966247473176) (lf 120407194820755) (lf 120407194820755)) (lf 9224218816401005428890) (lf 1810525) (lf 9445881521099734106302)) (node (node (lf 11476983971) (lf 136354475212896) (lf 11476983971) (lf 11476983971)) (lf 1597507) (lf 1144036915530023070) (lf 3326241))) (node (node (node (lf 385041) (lf 3506547) (lf 385041) (lf 385041)) (lf 1433647) (lf 14832771277) (lf 7449894955)) (node (node (lf 7822122132367603810436) (lf 12080701492) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 16577257623) (lf 121510599237829) (lf 1126035161941164210)) (node (node (lf 10537361557) (lf 123156577386536) (lf 10537361557) (lf 10537361557)) (lf 103916399665325) (lf 68725718556701) (lf 3162371)) (node (lf 125906229436579) (lf 8338874188302428700867) (lf 123709890961569) (lf 3440955)))) (node (node (node (node (lf 1597575) (lf 3342673) (lf 1597575) (lf 1597575)) (lf 8486285992611741450374) (lf 12027736546106338197510) (lf 15369789635)) (node (node (lf 270353) (lf 3408255) (lf 270353) (lf 270353)) (lf 1450033) (lf 16040730831) (lf 138554371768524)) (node (node (lf 10330428900450345598984) (lf 17046757502) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 16711622825) (lf 14564368537) (lf 16846119099)) (node (node (lf 12819112095) (lf 125356808634426) (lf 12819112095) (lf 12819112095)) (lf 12819325087) (lf 9298154428528259072156) (lf 3326221))) (node (node (node (lf 319495) (lf 3277149) (lf 319495) (lf 319495)) (lf 32438613270563) (lf 1663051) (lf 129757741613220)) (node (node (lf 10403094675) (lf 12080685108) (lf 10403094675) (lf 10403094675)) (lf 12148170915) (lf 1008921229322190992) (lf 8523735087)) (node (node (lf 7969822190145161576584) (lf 15033573472) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 33539064487963) (lf 122610379350171) (lf 1153060609606779068)) (node (node (lf 15100813469) (lf 15435874390) (lf 15100813469) (lf 15100813469)) (lf 17248542897) (lf 69825364418591) (lf 3326231))) (node (node (node (lf 630829) (lf 3457387) (lf 630829) (lf 630829)) (lf 7315365933) (lf 7315497035) (lf 6913040425)) (node (node (lf 83417800140907063963435012) (lf 16644087928) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 11363464596172608667668) (lf 981901281160872082) (lf 679987)) (node (node (lf 981871590655615122) (lf 119856968712216) (lf 981871590655615122) (lf 981871590655615122)) (lf 33539064504349) (lf 53332555816989) (lf 9408965512754617893054)) (node (node (lf 1351717) (lf 136354743648356) (lf 1351717) (lf 1351717)) (lf 5033746499) (lf 1585320401457348688) (lf 3522861))) (node (node (node (lf 385055) (lf 3408249) (lf 385055) (lf 385055)) (lf 7449468971) (lf 15906611405) (lf 1630363545496010794)) (node (node (lf 47830433718291) (lf 14228185172) (lf 47830433718291) (lf 47830433718291)) (lf 1107986675349635222) (lf 990910679573217428) (lf 17114783975)) (node (node (lf 12684894365) (lf 138549740404776) (lf 12684894365) (lf 12684894365)) (lf 139100906021021) (lf 139103322218715) (lf 3227907)) (node (lf 125906229502117) (lf 55531042086981) (lf 8302034753247350751392) (lf 3162431)))) (node (node (node (node (lf 873787397950718084) (lf 3424597) (lf 873787397950718084) (lf 873787397950718084)) (lf 3825541157) (lf 127007486173379) (lf 1035953273856082082)) (node (node (lf 1319057) (lf 3539327) (lf 1319057) (lf 1319057)) (lf 11879702701) (lf 14966972615) (lf 1135037413527748780)) (node (node (lf 119307280507029) (lf 11275477032) (lf 119307280507029) (lf 119307280507029)) (lf 16711622837) (lf 136904298930329) (lf 208915598770236)) (node (node (lf 14966579355) (lf 139650460008506) (lf 14966579355) (lf 14966579355)) (lf 2089151) (lf 53332690034767) (lf 3260687))) (node (node (node (lf 1368199) (lf 3408225) (lf 1368199) (lf 1368199)) (lf 10994520702001000833058) (lf 6107521091) (lf 13208364209366475784230)) (node (node (lf 14161207443) (lf 14228168788) (lf 14161207443) (lf 14161207443)) (lf 1466515) (lf 5704933443) (lf 140203773452463)) (node (node (lf 50031738740763) (lf 15436226662) (lf 50031738740763) (lf 50031738740763)) (lf 11584834534455804051482) (lf 122610245066907) (lf 69826438225983)) (node (node (lf 2617548835) (lf 123159932829786) (lf 2617548835) (lf 2617548835)) (lf 17248526497) (lf 140202833862863) (lf 3162395))) (node (node (node (lf 1679505) (lf 3441009) (lf 1679505) (lf 1679505)) (lf 12684992683) (lf 6241755205) (lf 991333)) (node (node (lf 99516339626131) (lf 17046741118) (lf 99516339626131) (lf 99516339626131)) (lf 103915996881045) (lf 46734814781461) (lf 2023635)) (node (node (lf 4093878299) (lf 136349643374616) (lf 4093878299) (lf 4093878299)) (lf 68723570810925) (lf 68725718605901) (lf 141304358969569)) (node (node (lf 55528894275619) (lf 138553901154406) (lf 55528894275619) (lf 55528894275619)) (lf 13356277955) (lf 1585320401457250336) (lf 3375413))) (node (node (node (lf 1302673) (lf 3506553) (lf 1302673) (lf 1302673)) (lf 91277957943850287122169894) (lf 5436465223) (lf 1024109)) (node (node (lf 10256777031044682629126) (lf 14630838362) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 31339638497305) (lf 52232641470535) (lf 25233924152)) (node (node (lf 14832607389) (lf 12080300084) (lf 14832607389) (lf 14832607389)) (lf 16980091053) (lf 121510733455517) (lf 3416479)) (node (lf 8412526040113757855876) (lf 15369543875) (lf 9445746396616225063072) (lf 3547567))))) (node (node (node (node (node (lf 548899) (lf 3211591) (lf 548899) (lf 548899)) (lf 11745435815) (lf 15369674949) (lf 6778806307)) (node (node (lf 1695879) (lf 3416479) (lf 1695879) (lf 1695879)) (lf 11745452199) (lf 7449731147) (lf 8389500973)) (node (node (lf 711652314142883974) (lf 15435874311) (lf 711652314142883974) (lf 711652314142883974)) (lf 12416622761) (lf 1540278906820018198) (lf 136905708208312)) (node (node (lf 6375612447) (lf 136351522422836) (lf 6375612447) (lf 6375612447)) (lf 1564735) (lf 123709890928797) (lf 3383707))) (node (node (node (lf 565253) (lf 3424599) (lf 565253) (lf 565253)) (lf 6789194545579406164104) (lf 14027366537) (lf 13134568224772871192612)) (node (node (lf 1812111379) (lf 1089553) (lf 1812111379) (lf 1812111379)) (lf 3959857203) (lf 6510223439) (lf 909359)) (node (node (lf 101715094446217) (lf 14227767313) (lf 101715094446217) (lf 101715094446217)) (lf 16711622825) (lf 12765570287955625001034) (lf 141304224768237)) (node (node (lf 53328528793625) (lf 126458065109076) (lf 53328528793625) (lf 53328528793625)) (lf 17114325179) (lf 69825498701903) (lf 3195157))) (node (node (node (lf 6198790635083801870468) (lf 3391845) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1417261) (lf 120410416439491) (lf 1108016365720846502)) (node (node (lf 29138736029715) (lf 15033171973) (lf 29138736029715) (lf 29138736029715)) (lf 31339638579221) (lf 6107586627) (lf 909421)) (node (node (lf 102815008792731) (lf 17046683665) (lf 102815008792731) (lf 102815008792731)) (lf 9224227824150620029098) (lf 9224371956933029609626) (lf 141304358887615)) (node (node (lf 11208532131) (lf 139652607492186) (lf 11208532131) (lf 11208532131)) (lf 1153025970829394080) (lf 1008928926708908190) (lf 3211553))) (node (node (node (lf 1679533) (lf 3391859) (lf 1679533) (lf 1679533)) (lf 12684992677) (lf 14832738507) (lf 7449976875)) (node (node (lf 117110136316053) (lf 11274616839) (lf 117110136316053) (lf 117110136316053)) (lf 846777897163456660) (lf 1531274456545656852) (lf 1859795)) (node (node (lf 6241361941) (lf 116559507521576) (lf 6241361941) (lf 6241361941)) (lf 12685107373) (lf 68725987057741) (lf 17249050849)) (node (lf 99517145063587) (lf 14161600707) (lf 123710025179297) (lf 3522869)))) (node (node (node (node (lf 1597573) (lf 3342667) (lf 1597573) (lf 1597573)) (lf 127005338427555) (lf 56630687883331) (lf 811075)) (node (node (lf 927837191354318982) (lf 3539325) (lf 927837191354318982) (lf 927837191354318982)) (lf 16040452263) (lf 14027448523) (lf 68726792429613)) (node (node (lf 10330320810210796666888) (lf 16912449543) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1515673) (lf 136904298930389) (lf 16980598971)) (node (node (lf 6375858207) (lf 12482953274) (lf 6375858207) (lf 6375858207)) (lf 1432213954964602910) (lf 139103053717661) (lf 3195149))) (node (node (node (lf 1613957) (lf 3391835) (lf 1613957) (lf 1613957)) (lf 828759099802173576) (lf 118760544960648) (lf 129757741858980)) (node (node (lf 3422773267) (lf 11274616837) (lf 3422773267) (lf 3422773267)) (lf 3959840787) (lf 123709085573325) (lf 8523735143)) (node (node (lf 7969714099905612644488) (lf 14630469649) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 34638710399019) (lf 122610379350227) (lf 139104127525053)) (node (node (lf 10805829785) (lf 14630469718) (lf 10805829785) (lf 10805829785)) (lf 17114325151) (lf 69825364451407) (lf 3211543))) (node (node (node (lf 237573) (lf 3359083) (lf 237573) (lf 237573)) (lf 7315234859) (lf 5436448843) (lf 9076870067985174806694)) (node (node (lf 46731190542357) (lf 15435874309) (lf 46731190542357) (lf 46731190542357)) (lf 11363464596172608782356) (lf 14295916691) (lf 1657385143260282928)) (node (node (lf 120409073901723) (lf 102264782405656) (lf 120409073901723) (lf 120409073901723)) (lf 9224227823600260169882) (lf 53332555817045) (lf 9445881521099733975230)) (node (node (lf 12013854883) (lf 138553498501216) (lf 12013854883) (lf 12013854883)) (lf 4765294659) (lf 1843297) (lf 3227941))) (node (node (node (lf 647185) (lf 3539315) (lf 647185) (lf 647185)) (lf 4228259887) (lf 15906513101) (lf 6644391979)) (node (node (lf 7822230220957683957892) (lf 12482723847) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 855785096216887446) (lf 121510599237781) (lf 17114800375)) (node (node (lf 12684861595) (lf 125355600674856) (lf 12684861595) (lf 12684861595)) (lf 103916399665309) (lf 105180088500219139439820828) (lf 3187075)) (node (lf 99517413531813) (lf 1613893) (lf 141302345474257) (lf 3522875)))) (node (node (node (node (lf 1335443) (lf 3227987) (lf 1335443) (lf 1335443)) (lf 1384489) (lf 13893165251) (lf 15369789603)) (node (node (lf 401425) (lf 3441023) (lf 401425) (lf 401425)) (lf 26941189365801) (lf 13893198023) (lf 138554371768492)) (node (node (lf 10330428900450345582600) (lf 10200743953) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 16711622809) (lf 136903762026649) (lf 1144052860663316666)) (node (node (lf 14966595743) (lf 126456320278586) (lf 14966595743) (lf 14966595743)) (lf 17114325179) (lf 9298167940976408625308) (lf 3162383))) (node (node (node (lf 581639) (lf 3342685) (lf 581639) (lf 581639)) (lf 3959791659) (lf 5167996995) (lf 1892455)) (node (node (lf 12013707411) (lf 12482723845) (lf 12013707411) (lf 12013707411)) (lf 12148170899) (lf 1728595) (lf 69826438291535)) (node (node (lf 7969822190145161560200) (lf 15301640209) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 34638576115755) (lf 121510733439131) (lf 1139548160517701820)) (node (node (lf 15100813465) (lf 16643981398) (lf 15100813465) (lf 15100813465)) (lf 17248526521) (lf 123710025195727) (lf 3408153))) (node (node (node (lf 9887797121271134814212) (lf 3285391) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 90673421238059478307651620) (lf 5436448837) (lf 991335)) (node (node (lf 83418980732527781374738436) (lf 16912449541) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 103916265447589) (lf 1744981) (lf 203416228479026)) (node (node (lf 1286173) (lf 123155503644696) (lf 1286173) (lf 1286173)) (lf 68723570860085) (lf 51133398294605) (lf 141304359002361)) (node (node (lf 24741763391523) (lf 138553766936676) (lf 24741763391523) (lf 24741763391523)) (lf 5570617411) (lf 12986944728738600452128) (lf 3457327))) (node (node (node (lf 647199) (lf 3424633) (lf 647199) (lf 647199)) (lf 4228243495) (lf 8707854109071898132676) (lf 1630363544824922154)) (node (node (lf 47830836387863) (lf 704519) (lf 47830836387863) (lf 47830836387863)) (lf 1107989974287171734) (lf 972894631594852500) (lf 2089207)) (node (node (lf 14832378013) (lf 139649252048936) (lf 14832378013) (lf 14832378013)) (lf 12685058221) (lf 123709890977949) (lf 3260675)) (node (lf 6641602578041397330052) (lf 11953940561512599404548) (lf 9445746397716005191840) (lf 3277119)))) (node (node (node (node (lf 1089541) (lf 3490133) (lf 1089541) (lf 1089541)) (lf 3825606697) (lf 1035941177349128326) (lf 1876069)) (node (node (lf 1450129) (lf 57349) (lf 1450129) (lf 1450129)) (lf 11879702697) (lf 16040714439) (lf 1957999)) (node (node (lf 88520954929289) (lf 12080021521) (lf 88520954929289) (lf 88520954929289)) (lf 101716973658265) (lf 16711884953) (lf 208915598639164)) (node (node (lf 12819095703) (lf 14227783764) (lf 12819095703) (lf 12819095703)) (lf 17114325167) (lf 69825498701915) (lf 3293455))) (node (node (node (lf 1630343) (lf 3440993) (lf 1630343) (lf 1630343)) (lf 102816082665643) (lf 12175256455500821782594) (lf 131407143526567)) (node (node (lf 12013756563) (lf 704517) (lf 12013756563) (lf 12013756563)) (lf 12550824099) (lf 5704933395) (lf 139654017630414)) (node (node (lf 50031738707987) (lf 16643981329) (lf 50031738707987) (lf 50031738707987)) (lf 11584825526706189451290) (lf 122610245001371) (lf 210015244632158)) (node (node (lf 2885984291) (lf 125358956118106) (lf 2885984291) (lf 2885984291)) (lf 17248493729) (lf 140202833862815) (lf 3195163))) (node (node (node (lf 1417349) (lf 3457393) (lf 1417349) (lf 1417349)) (lf 15906218155) (lf 7315497029) (lf 827433)) (node (node (lf 117108525670547) (lf 1187847) (lf 117108525670547) (lf 117108525670547)) (lf 846777897163571364) (lf 1531274456545771588) (lf 2023603)) (node (node (lf 6241361947) (lf 138548666662936) (lf 6241361947) (lf 6241361947)) (lf 68723570810909) (lf 68725718605853) (lf 17249067257)) (node (node (lf 29140078370853) (lf 139653412798566) (lf 29140078370853) (lf 29140078370853)) (lf 13624713411) (lf 1585320401323032608) (lf 3391797))) (node (node (node (lf 1433745) (lf 3187075) (lf 1433745) (lf 1433745)) (lf 11879702699) (lf 6376005711) (lf 893005)) (node (node (lf 87421443301523) (lf 15033171975) (lf 87421443301523) (lf 87421443301523)) (lf 66524279119913) (lf 52232641372183) (lf 141303956054201)) (node (node (lf 1302559) (lf 119858847760436) (lf 1302559) (lf 1302559)) (lf 16980091037) (lf 139103053766861) (lf 3449251)) (node (lf 1368103) (lf 125907840311491) (lf 1859683) (lf 3178821))))))
set_option maxRecDepth 524288 in
private def p2476677 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x26d2598cb2d0d221a4c5984b3591a22334599c6130c612cc650e8069165f0dfc39a4b2d8e621ccc1be8a1d8b022872595c39d0e161d3a58ec32516392ca61bd82e0964f106c3224b258dce13da591c3fd0c612c861c382f2963f0ac41714b1d836e04d2561c6790c592ad6022813494ff166c2ec49f994ee21d2451c26700d1212619187048fef1c6c3f3ca71110507fe18b81fe8fbf19e436747bb91a61eec00f88ab0fa3147c58a47bb803e0c5c455478394b6140235cc879104d13fe28f8708891b224c411427794421cfa0ffc51f0e09013e28f8706803f03cc56188d3003e0c0c18088af116607fc37c804e83ff29fc105804f8cae233a00fcac311a607fc45988bf01ee007c37c88cf0dee236c02788a3004a008c01086fd10e621d443e87870efa1e0c42488910fbe1eec1688a63022e1b4c35c81ad0f8a1dbc3cb87f5091a0e3413b827b0c7a13fc39f46b99146227c2d18af30e7e1adc35c878180f60e343ce88570fed07fe56188bf003e1be446786db11a627e437e401f917e2b0c46980f701e6007c46d86fd073a2a3c4598025004621d43be87df05a20a94179830d0cc622ba00fc0250046008400f86fd10ea21f43be87830fbe206c3dd8ab1022e22ec0ff88b305a2298c15288b715660e4418682f9115e196c33088cf1196084430984070c6218b413481f683ff1bf443d87810fa221cc3c38891009e228c0128021113e0ac45478305070e0bd43a1874115e607fc2d981ad0f8a1dbc3cb87e700f6233c138820b15692c6e33e871c95c71eb443f87c488ff11fc57147e7856212341c382f3060e1f9a57ec7110e9d2b1e14f83c09543009c0118aa08f430acc1b282de8ef701ec3bd87a0958703cc45f8ac7021a2b0c57e4b19870e2bca58bc6f30e092be61ab833c95870bec3798b1715f222cc3b487651566231c46b88b706ae2b0a57ccb1715520e1c3b487650ebe231c46b88db0b462bcc448878710762be42ec4b1785f62c563798706958f22fc0798ac715f70c4457d4b138982166c2944ac7958e1da44634ac78de62c5437f87650ebe2acc46b88db116e168c58988b3151e0e1c57988910f0e20645634b158de62c32589c02514961f74588c78711222c3e351873e961b0c443834b0b82a20d3a584c37b0e691ade35b873e960f0c543834b0594021c7a4fcc8750efa206c55889f89607101c3164b018dee0e7454749f993f222ea500ca010fc12b0e561856315ce2ac257fca0110392bf617d8afb8de61c0a57cc56315852ace1c88ab295ef1e6435a807a95eb082c3234ad185720e9c5684af38b461d0a578c76914bf1bcc52f4aef8d761d2a576ca7110751ede01280230042045c16a8adf0f6d2bae146808e95d31dfc41f4ae7903e1c7c3c1888c944328844484ae58b4e1774571c4810e7d2b8618e870495bf221c3ef4add910e211a56dc87d15b321143dd49f98ca6196c46589f9115d2b5e357863c95ab100c2794ad38efe21da3dec87f0f792b463898348959f1acc3a04acd80f6050c3cc8acb91021efa564c2b906d60d22563c3110de62ac445d8ac58a261c1a561c51311752b0630a84cd080211041f64abf85721bdc38982f3076e0d2255ec5a315771abc39f4ab98a02122c39f4ab78d561cfa55ac221115d2ace15c82f29563009c0118aaa955f14642fd4aad881201a2555c4b909c52aa637982b106160bca553c7810fa12a96349806895470c9c3814aa18ac6139a54fc78711221cfa54ec1c904892a6e43a8a99910e221254bc7690e01295e013802314ad2a5618e8702941f1c4c1cb8a0e95271c342a24a918b3e1d0a547c2b1060a0bca3f3c65b115d1236451889f0dfa21cc3c388910e861d0424687e6951b07cc16f4a8b883228323f3c6b900f51e163c287e69513138c542ca8510352a1e3ef8a858efa2a0e43a86fc95030df40344a7f85620c1c17a4a7d8f06207a53dc2d114f3207c42287e494ef221c40d4a7586421c1a539c87314e3224c4484a6f91221e1c536c8730df929ae15e82bb003929a63b283110e05299e19d87e98f0e1fa2532c75b0e61298e1538a61804a008c1684a5f86221c1252ec5130e01296e4138a5990f2225a404c8711011294e1828a5294af12ec2714a558c26192a513ca270fbd294e1bd83ca94a30ac4379830b05e9293e385875b149b0dec3994a4b854e0d5c1664a4988e201a2523c68b0d1a015a522c37700d128be2338a2e94870f44228843f07ee203443f87fe946b127c51a4a418d7a127c0474a3f8c0619ec3394a3d8de21bb251dc6030d0619c251cc883146f224c4274a358522023a519c61b003928c6234825f00d128be2348730945b08fc1a54a2b89be10341f783ec9453185c3764a27910e21d2426c8611099281e5038008944b03142704a2382a215123b9c77301961dc40044a218f0e206250fc4d309a2007250ec57f00d1286e3cc8a1980ae1dcc3c74a178ede032c50ac76d0011284e00480570eda21fc3c64a1180f612ac3cb887f1021283e15983650691283637486df13fd282e20b8a09888e0fb2503c07b0ee222043cc4a058f3201ea501c71b14031dfc44449ff8416192a4fec4070c6127ee0f382e293f3101c4fbc1f30c6127d632b898493e7195c4d349f1880e13ca4f5c9eb13df27544f6c65113b527ae32e89e98cae274a4f3c02b016a05b40a9807d00d1) (ReplayFast.packedGroup 6 0x1c7c5b8ca9910792a1615c834694a703841724a3397421bb2515cb1110e5212e06882d08a6321e442544d581a204be54284e08253027c04e8a5281df020403e80ef025e172a078c2b1069103be02e805901de165c2dc859481df1bdc03e8081025e171c2988929125a03bc07881290576250437485990a9a238445482bd003a135437e82fb16e1135625c887310ea1e1c3be8823103628ac280412986221d5c38140f181de1354376807d010204bc2e38535175a027c04e88e111521d6c0788a330c2a185c00e8bb30a422d44094812501852ece1888b718eb62dc2432c78710ca1b5a5d0c01700321872078c6ed0c26178449c80f11742030a5d2c825110e219a5d0c9390eb62e6c290812516e114be068852e9467028404d8a3307d20f8c2164a338142026c04088e100ba22a420f840b0859178647088a90c3228ca097c5e1025d1356040807d00ba016429985950e161732097cba5125224b45d0894109aa16642a6812f12322ebc5d8c09f01361bf417d83010606248448e84ef046224f40f9865312712ebe04f809d10ea1df440d888517320344490830507960d441bd871f12892eb65d28929125a2e844a084d50b321534040807d0b9604bc48c8ba90dfa21d43be881b17572e640688b0112412ea604f809d05f62d42097c4b90142027404d812f018a2e6440c878710462e9a5d2c08100fa017402c85e30b961d6c2cb4ae995d221da5d0c08100fa017402c8a5f0bc6172c3ab859695c30d4438f452f862e246226ac9290a9a1664079892d0972141441187871032137c1f782d98142026c21940ef925a1534050809b010201f4470805d00b222a429785950b9a164426a87590bc203bc5d282d88c47123443942d98142027404d88e111520b6448c812f01722e8216cc9290dba0b643118b9901a2248457083071282198c48e462390321e1c4118599175224a216cc09f013a0f2a077c52f00ba01642c885e10b2a01f404085cd0eb2135449886eb0dce1b8c36e8929125a16642a6872f073a03bc48c82d905e61d3434f8ba910461e1c40c862316b62482311c8250efa20bc25c88df114a02441b882d7124a2d34412877d10a2208c3c3881909be0fbc31989390c06188c3394ba98972028404d8ba78a02103421842d980fa238405e810681df24a4050809d0136238445482d901de04bc5d2c0bd174300741f383e108550b66496809d01360b64184813685b312e404e809b018a2e6416c8819026a1e1c0798ba097470c5c38240ef80b222a405c80ee9743208c28244d58036005c29784d4973f16e42fc4b9d8972137a5cdc65f0ca2247449e8b45813e026c18a8b4496e71a7c39f40f181e2246428f894101e22464094809f01361984329891d168a24f2078c0c50cf603c44a2865d16e625025cbc3210e052dce28c8935172e24b438d88890efe20745b98b99897213825cbc56316e513be04f809b05f62d12078c4ef0eb6187c07884ef0e16017402d86990e652db637b86ec909f084432748478422192a277c847129203c4062861f11be2294048805d00b6016434c86a30e661ce4387870d0a9a13bc49289311252164425d85cf09c220643c3882d109e28fc5a6865d0b562cec4a0484792920314423870f0e1a24944988b6d0ece24d25b6c8df114a02442cf86a316da24a42898b958cba25025b6c4bb0a9e138440c8787105a213c5a68a3e908f03c430f805d00b601644238b6d0d321cdc277859096db017402d85eb16d9211e078861f00ba016c423857516db1a6439b4847908e1d944a04847813e026c5b688470efa21d432986fd127a0c0c5a3891c96db1bec33d810916da180c050809b010201f402e86270ca60fbc49e842d0a42172c20c84ef09d211242a042dd8892152a078c0f112820d440628b6d05ba24841808b93950e0b5216ec2dd05b2027c04d86610462247237fc61d0dd903c6084809f013601644548b930dfe197c48e851304620b740784b938c3e028404d808111c2017402c88a90a2603c407682d900321c0c20586f1083e10b25c8c6a3171f168c39f4b8d8e261d325bec31512392db65b6894116fa0c9c18e891d03c224825bec1d516fa2e2e32f891c97131cfc2d1892c96fb027c04d823096db2db43be887503aa027c04d8661123a08c417d86fc96db2db448e81e112420c145be4b7f89861dba5becb6d123a078449081d516fe0d445b6891d03c22484442837b16f92e1e1bd8920970b24d45c1c5630e352e0625e84bf14252dfe15882de96fb25145bdc6830e392de618582e296ef1d5c3984b758e1e0d1a5b6c651127a075404f809b16d91dc644087709437286c03d4b738a2624a25b8c09f013a2d425b7c0cd059d2aae0688aaa96db082c1154b6b8f1a015a5b4c39d0e992d9e48e8b65968e24f25b1c09f013a0bec1c883c095372a6c37e4b618dfa2d7e33e8a03940621da5aec51f125a24645adc4b916b303442704b5786021bf250ac51912811dbe3b78a1496ab146c48c4b538d061c6a5a8c39d07912d3e06882ce969b08dc11d85290a4e04ec09f843d0872284a406c87f10192d2e1ef846508152d262658544968f0c345a2c20b045d2a061bf8a80968711bc235862c96830c341784b3d967a2cfe2c486910e612cf655287310e66162c540469d88ea01a42c5869c967714644d84b3988e2102a59bc9b30ca2)) (q (ReplayFast.packedGroup 6 0x19e431a4c238b3e2aea40fc81f0df21bcc4f989a8983706440b581b8903f0c3461189a9103e1c0a413c6511349207e4cf830d05720bc410589a7125223d45598207184626a461289ad040603cc45e87650ed2207c60d89ab1346007444b88950d52168c05d8879110e209c42885090a0a18e426089a10cfa19cc38a8233069d207e1868ab301e60ae447a88bd0ed2306c4d188970ca2168c43c89a5104e1854282881f18413096389875f0e9a1d3c25081a1011d308e18682b905e2082c4f94c218982268260fc3fd085d2a3618682b906ca2a3260ec4050c591a5e07982ee8d2b1a54033869694670304519480590fe201260dc6f30ed21d7c4d189ad171e2bcc3548387134e306610582f0982f084417c4c1580ca018c34c4c13899615ec39a8b4918231504135816f145e01a2607c61305ef106c32542ef85ee1b7c1774af58df22bd2606c6fd0c461422605c889107e15a438f81630bb1211e30d86f9108d207e38a881e98130a2c1224c078b1e16340344c058b12162c0344c038b42177423e850098030edc1d982f097ff0b8c16f817901d92ff61cd810305e5219e43386d697f707a43174aeb807a2baa5f5c3a717d52fe61d7874e97ef2434047479790fe1e5a5fac3df08912fce28989c2974b1b5c5d2850097db00ac01784f897b714bc5ed89408bd710342f5489180f603ec3ce88570f65207615382cc8bd703cc283452f8a5e24f45f785eb0a5e028404d88e101022fb22f5c54d01de24b429785eb02ba15d449a857b125212e449e807f01021b0c350881b1292168c39f8897112221e4449881d104e20ec28285d90a3e24645aec10b1731206e3ab86ef103517ae29785eb16ba29ca5f8c8890e352abe16d86308bd703bc050809d00b201742cb8aaf0a5e24f4050809b11c202042f58bed17df194449c4bed886610c41fe841e97d70ae417c4be98a261e6a5e9c71b15fe137a5d3c879103914be29786f1174e1c025d7c71517a52e9e378852f174e24b40ae854d175e24a42b8875f126a251433e89490b462f0a5d7c6f10a5e2e9c02e805909ae1da42cb4ba7925a0574050809b0aea15ec49a89290e0212e43ab89490d46168c5d3452f8a5e184c5cd893896bb016402e8b5c8a5f0174297805916bb14642898596943f20ac422889b0e7d14be496815d0af624a425c8575126a1bc403f80810a5e1d5c4a486c50b461a8c5d786448a5f1bc4381830b0a5d207e50f86ec8a5f153407786f102ba1c342bd8929173624e438182fb00fe0204490852f0a3e24640688b5d103e21143f28be90c62108432586450d8a0ba43a74be982ba22a447081d505a20a9415386ed124a287c29b81c9069914be17d892d02ba15ec49484b90a9a0d44397862d0c5e0fbc0ea84df103e21143f2852f05a91ee643c87b897cf1d7c3824be581c20b825f1c07d00b22f8a535c8a911c229aa5f1c2bd02a52f863098bdd85621bb243bc3870e81057643b893902ba2e525d3c73f112e21e44138ba694e7028404d88e1010210c421983fb083d164e539873e82bb164c0ae8a5e8eff027c04e83870efd296636b873f14b221a22c9c76502ba03bc050809d00b201742c985fb17ba2f7e3b4894097bb21dc5edc65d12712f6638d8b5596aa22225ebc89311222ef6351874090ef057443b805d00b21e6c2ca4baf8e7e10343c14b5590f2209c2804a158c2627e637c864490ef27e43b3815d00b2017443b49f982ba03bc050809d00b201742fd88778f36164242fc1f31241208e206850090371c2c3a547bf90c2217a3cdc40705b11e3609b89188edb27e426f415d82ba24b23a8c61313ed05765eb8a15126203bc02c805d02ba16ac4a48751165616523a9c79b00f51d462868bd686731d4436c875282bb2f5c49884c111be0244452854d0eda25243c686fd10ea21dc439888710f2224c40d8885105e219c44b88230a4e14a439f87430a02141413d848b031a02ac03d879911021efc3c78339125216144a2871b0e3e057452343399732056c0a083390cd61b5a3c6c76d12922f5c2f5878d02532d54180812912411e3617d8bd70bd615345de89448edb2f5c2f58ba917ae17ac2a686fd0eda161428d8929175e24623b6c931098221cc44988230a0a140443a888710ce20bc44288df012222942a689450e361c7c293852908aa0d440ae825507aa04e405580570f1a2b4443f89250eda0cd400486110dad2f5e498805900ba16442c98bd7129203bc595c6f716552f5e27689350b3e24b42608bd910f2225c5eb4bd98142026c4138501081a10b25ebc59f161d2f5641f85de89df0c0c277891c96571d6c5954843908a210a5e9c2b90dd92f4651c8672979f10641f64bcd8032054416e45cd848a0d1a077c5cd01de2d7c4a04bc58a261c125afc75f013e02741ce877f86220f22077cbc5128a03bc48c8bb110ee1dfc4448bc881df2d7c077809d0136039c18d8b658a2a04da5afc54d178a25144908b5f16c91df63be888517652f2e1ab871e96cb027c04d86fd05fe247432b8b64979315345d94bc7874e1d325e2c0ef010201f42bd85850b8d1736077808100fa172c2b885cc97871c6c588888297830afc1224bbf8142026c3308433080e24e25dec09f013a0f241e5838706a21d0c5ddc7e70e3d2ee638d87e70e7d2ede587878791221e1c5dac883176719f438d4bad8bb2) (ReplayFast.packedGroup 6 0x130423d4c718e7e2b7c53b8c83134a249c47989a1133e25440f084c10a020b4440b848b018e18146384c839906034416881e1139226cc4df854f1731320e471891712ae31ec4aa4ac99592278a640c353142531b663689a911a627344b9890b127e27544e18999136e261c2a784bb054e319c44b889511362e9c3ce87fd1086138463fc6050c0e14a42ec80a702b603443b7813d18fb1f140d54c67854e12ec2a781e10e861cfc1c5838918ce0bf463d883f107a2e9c35c879d0ffa138428086050c0e14a4053848b140d31ee25d854f0baa176423f87930f9206ac0ac81610a5213845d3883098cf1d0c63d883f107a1f843fe8c67103931ee15385d9034a0f141a8881d18f31f74301886498db31b463bc9650cc22652636cc6d18e631d632e896e88f7153c43a887d14ee1ff440b884309c214a429386050c0e1754053847b140d31ce17f8661130531b637e887510e621f453b8adf0ffa123453888430e861cfc1c5838918de0a9c5318c6d12da25bc4b3891b11ce25a44b584c10a02153c2938505102e122c26f84e107a20294638c607140d31be4bd898111d6247c4bf897d0a9e12ec28084e10bb214a4282848b02c2029c0858a050f4e0352636c6fd10e629c439f88750ffa0a9c33089a5139226cc4df84c10a9e205c335852698d713042824c698bb22b942b08a1a98cf0cc42944c6598ca319c4de85ab1361319e2cf85a3135d31964e889bb0b36271a631c9cd0aa6270a249c493093a10c2630c8d3139a242c49f895d0bb217540d481a7186712a42538a1a982f26d43508672979b03a41bc82e0967b27442a989c6959327643308976922b065c0dc4911881218ca486c28b051e074a484c49d083d24163508670920306740a948fd810201f42e548f98112172a2e4c2b50dd917162e4808b0b8923d60d0810691e30fec21548ed8c321912474c65f0cc6275246cc8d5128201a2440c88111b21c6a472c4f702f613ca470c2b7099e1bb246cc71d06ae26042a9897e91a32f2c38d8689130523161ab868911522306500871c917300ec01e82ee915b00fc01e864e910f072444348a983c2292a449c2e305c2099c0fc488191021c6a443c25b03ed22064c98553132121fe3b38b3c90f31c545e6401d91820072436c8bd10d921ae46c886a90d32324434486791aa219a430c8dd10c1215e45a8856908b22b4422483991a220e2419c8cd106520be458882e905b22e4416482b918a20aa438c6f9182d21be1c88ac88ff722a43fd4039805200e2047c02d1865011e01480468083024c02040438126010a020c0310081010e0188042802b005404740138026023a008c011011d007647c801c90db23d400e486b92220072434c9010039219e486801c90c3245400e485791da0072422c8e5003920e6484801c9067241400e482f91d20072416c8f1003920ae47e801c8ff7238400e4085810a0072041c083003900fe01f801c807b00f400e403980720072043c087003900ee01d801c80af1fec02b40098ff600223e6c7fb0f991ed63fd87b480f720e403d47cb90721f2a3c9c8570f251de642b87788eef215c3bb44c990e213223bac8710ee91f3e43887ce8f6321c43d847a990e21ea23c5c8710f151e9e44087a68feb21fc3fa47d390fe1f4a3d6c87f0f591e7643c879c902f221c43347fd910e20ba3f5c8870fd51fbe449882c84af1ff412b47d78ffa1fba058c84501611f5642288328f472114415427d90c209f236bc86f0dad1e7e43686d68f3b21a436b479590d61b5a264c817099109f63eb827c84af1f5412b40b18f4602c203dc79f00f51e4e3ce807a80af1e5402b47918f22015a3bcc79300ad00263bc80088eef1ddc00447758eea002262fc6fd139928ce05f8a32979b134c5e64abf874e2afa56bc60915ad31763878734982f0aec60b4c2b865630aa62cc6f918b1306637c8c1897fb0c3c5fe4be18df22f8262dc6f115452b263878ac8948300fc52041ab812a06aa0d6c0950359035e01180d68537025c14d41e5804a079207ec03301f903ee01980fa882700dc2094415806e10521fbc02707ed290e0138a4289570264255404180420102021c0210085035601180d49867096c6194c358eca30d259cc31d0f4112d60178b38883f00fc20f40eb814212d2015c02b01d503b601580ec8547027c15140478072011a0dcc09d037128d601f8a34820f00ec08341fd805a07f210ac03d0429102e017840a83f700b40fd41f9805a07e20fbc02d03ed306e04e8c1a97eb11945fa4b4b805e2d2a62cc2b9183121de3518876986b1c3c61a481f8722207a62bcaed0bb9315624f86c490ab218442a4c53808a04da628ca6f171d310651586fc8fc321e43f04a478b562682428c88710a11e6637a8b8c8f1f310c359807b0f3222043c78a471881313e1fe83ec910b1bf44428874989b06741a44c4b8982267a088c0c7022131260b3871e8f2f1e5c03d4c4784be0912622c5bd0671310e2b4835f0e3d310638e871b06be0d742b38056987f16a43a140cd819a0d7c1674c3d82ce0b3a61dc5ab0982140261cc55313411dc63b88008986f154c5d94c2583aa3092400c881100130d61b58732986707240fd4c31808a04b2617c25b048930b60e781cd068d173637086e90c2e1732615c0450a3e04d2614c5530e35309e3f3871c910b221c442871c984b))) (q (q (ReplayFast.packedGroup 6 0x31ce260889711362e9c35c8ad30f3a210c2808037195a1bf417f8967115e31ca656c0371352234c639c54f18e532ae27182d107de07545994ca98a9e138223cc47b08f1296630486af14b1326e44a873e8c77184c378864488f3056423c863992c6198c4c3447998ca18e44f189bb138e1304153897705fe1bf443a881710e6123428083d90bfe182430889df0df2277c206891311b61914325828f0d8a11e424d8a15190a028c10888608c73319431c89b7193225a231ccc650c7617fc3688c9b12e62c3c44b86b915a614045ab840d129618e44b886f90c8a192c14786c5092a101c28a84289937319431d8b0f112e2b4c65086d10bfe182430786111935328e07284fa9937276c44b86b90a021be420689db108e10344ed864b0c8a0a3c48588d30d8a11e424d8a1510ce028c6424a15899a10041f6463b854e326c4b584c1174a205c20688950e7e18ec34f8a1512e1326e1538ac9102e13044e18c9985fe3102564c895161d1716309862c8663184c581415998ca171419681591592260c4ec89b3137e0a9c260833113aa2c3c44b879d0c12274c63fc6f119350cc64d984c1054e272449b890312de232c26b8ca110ea21cc43e8adf0ffa205c2468a711086140428287430e7e122c1ec818d07121d4c19881d90eea19ac64c4ac98b8a0cb40ac847b159231fc4db4ac99592258c3308986959331945648603194625ac33089c2994f0e2c1c48a1a99470a9c260886510e6328c4f18ca112ed328e15384c1102e22543cf87a310ca21cc3a1873f070e1a7c65189730ca61bf45d2850512e20bec20680f30df21914652c6e905e5328e15384c110ca21cc26b81e11942234c5f9c2a70982205c44a87430f3e1f543d188650fba20ec5f98ba499430bfc37e4bf386621412564c2a712da26f44e684c105fe2b2437e47058de60c445f987048e031bc438045518de6154264fc0f305e5327609f8a1297470bec16745518a2e2e8a198c18d192e00dc1c4873f09161e4c3cb87ab0f92154429485d902760cc22a8c2a70aaa15445b5835305a6207405282fd01ad326e1888ac486630cc40d582fd10393266055852c992f026404a85dc88f71bcc52e415988f60e1c1ce8158926327244d9859b137d20ae49880150022004c4154c9385fe0a9c25c854f0dfa21d4439887d14ee205c2468c8390861404639c3f30ba92b26645887494af18244e9400987ee002440146058f5a03ea1f9c3d908fa138426f80cb08ae324a0accc6502b218145648743112e22545d386b915a60fcc6418c9919361304280850514ae259c63989a894af1ff452b854f09c2149c05283d5192d326e4db8c7312d132664ea8c7312dd325e64c860112c632361538816990725ac4e18c7398e61bf21f9c96d139a31cc62f415998ca264c4c6899d116e23bc4ca89791322263c2a7874302b212ec44b8a770ffa1ae45ce8b990a52149c1f980d30196326a302cc650c0a26b44d289a1133e25ec3a184c1191918166328605136626ec4b489af12fa26c43a181e10976320c44a4605897218144e389bf12fe32343a146058972181446589031392260c4ec854f054e1d0c44b8895174e1ae43ce87fd09be2e6428083d90a4e11440658c968c0b12e4302898b12c6260445987430a9e225c44a8ba70d721ff426f8b990a02141429383f3014a3262302c6fb193a1d0c4e8860512ed327625c8c8d991a225223dcafb08f528de3f78a37169a19ca64dc5010a0a18040c4881702820aa43ba87c082b326344c989910976153c49188ef104a20f444a85010a0a17542ec87430e7e11f40c1827b0ef61e4c40587c302b214a44188ba70d52326a0acc183015605640a04c9b931a264425d89930a9e137c1f984149933180440b82ad0caa3222300c6010c0e322264bc48319270fdc3ff88050ede323e306841498f70e2463d4c818712224258bc2bb04292b8e1948b168f77205c44a460589760a9c2a78c8f104a20f428085050baa176423e87bb0306181417e88210a5220c45d38c950f3920860c1813b027e06ac57180fa8c0b026423e803703c212ec64986050c0e325440c88210fde1e142948527103a04ec09f844f1901325630386050c0200dc5cc80cb1909324e04c81e109760a9c3ce879f0dae20c453e87850a52149c5cc881d0276113c0688353192306ac3bc87c8991f12ec646c2a71917180c40b4c89806e120c642c4150012202a641c8f7125622fc153881707ea180417d89b518e31bc438143f5854e29dc56f881705a22074302860701a6032c1a9876f16d615841fa84de88f711ec6388c8313c131c623d8c711906266a638cc71134a259c4d0899f12f626ac17f84c1054e1c2c37e874f10ea1bd440b8601134d31c66388c83131131c663884bb054e32144eb896f0e160bfc3a786fd0dea21d44e98c878c12205a642c66112ea320e38586f70e9d31fe330896898e326fc330896a98df25fc2cd897c98cf268c4d0859b133d11ee6328ac908f626a446989cd12e6242c4ea89c3133226dc4c3854f09760a9c6338897112a226c5d3879d0ffa210c63f8b9898cf2664153854f03c224fc48588d318ce0bec187895d18db03441688a79173111ee63b8ac918ca31b417d830f0dfa21d4439887d14ee2b7c3fe848d14e2210c3a1873f07160e2463782a714c631c44b6896f12ce246c473896912d6) (ReplayFast.packedGroup 6 0x2224441888d15a629c442186fd16ae0bec66883848903120447f88c71266273417f8c5f05fe0a9c1ab887510e62a6456f8bcb0e3a32d440e88bd059e11840ec80cb09b61e443ba860f10c912061c4838b070e1c6419685631796220c4468a711086056417d82ff05fa242c49f8add070b176439f85d5034a12041e283c90f2e098c3e2838502ae06aa0acc56317962234421888314e2222456987e1174e0e241c582a706ae207445e87ff14c20b3c0ec80cb0dfa242c49f815903bb169c66d41598f2e0774502404182b2010427f48a18e1a15ec39887350996240227fc98912c613fc32f89828f1330cc2ea477f8d52261227fc70d124222d459843f18c2618ba097c5a312f903263cb8a05196e032413c812e8193033c06481dd96d60fc43b841c38b46333a020c1590082273c4b6870d126a2324598865f139101060ac877f03ba25d44f280410386257a25eccb716b209e625e84bf0ee1070e13c81c2852b02ac07e427981a20bf446b8943121e0a9c2918b5710ea2b7c45e87ff05a20764450422187163202020c97500820bfc4f082fb09fd010629189750082070e57d89e080831bf443a8adf0212235c4a1890f15ee207446b89430dfa21d456f87ff121e042457b827107120e2c4398a7110fa210c45e82790b4e1e5c3c48777061e0e1c43d8aa7054e0d4435788170786070c14a804104412bde37e887515be1ffc45e887d108621cc53881d907ea338c1c583890e7a09e2357c4b9137107763bf815903ba1aba46ec4b91375229e63c82d08d5f25dc4a488dd0e1a2cc41a0c65f13b107763868afb03ba2474458834112e5189e3868341966231d20eec1dd15f60bfc1a044dd8d5e276a1a0c2a715ba2c3c44a81e3136e12e464541dd95f60a9c29181dd114e2bdc37e887510e621f456f885114e2210c53088bd0ffe207416880cb01a2198426e862704e20e2c1c4832f04f2169c39e879718222daa13cccdd035631a2138c2a70dfa21d456f82d101a2032c3ff88bd14c221f4421887314e221ec55387eb0e821d0c2d485a704e21e5c50287c516d632dc0d584a90bbd09c6138827504f208841a081430f821e2c0204af792821c3446a8c1295bb168c4db48a78a4600940f081d903be078c37e887515be22f426e86271143338c1fa838b07121acc3bbc6fd10ea29dc67046278e1a228446f8b3112050fd637e887314e21d0c2d385a90e8221d456f88bd0fd629dc0ec8025054e0fd40ef8025196e2bda26ec70d114e0244598893687eb337c1fa84bd09be0f4c40b43f58eee1dd43e18753028633920f1c70d11aa250459889d483bb1c34153891b123a22bc45888e712e62cc44b786fd10ea2b7456f81dd05a20fd436884dd0c4e19e459641dd923a1c344588b3112de239c457891b03c607743518ce299cb09d41a04ce38dfa21d456f88bd10e629c453b873f0e8216a42d3838919c31e5c3a98a0516d632dc1f8877519bf12fc065812e87e312f41f884de99bb1f143e38797196e336e23f85d4965b1c345964cd980ae200c1fb4b2f8e1a16045974cd7865213fa66ac51f0e01334e25e860f0f3933462d18968999f12e428241e39162247438681e3166225ba5f6c4b90f3922f6153835501a60b3a3bfc1590efe22f45f689e4999b0054008803c97db2fb4665c5a313713306167815b0679304622a860f1981115633984550ced2fb64f08c9912e928be20384f8917b1c3445e88dd129225dc4f186611662276245ec8bd0e1a132c2bd8bed145e304417f894118272cc44744c11945e1c342bd87350e6209ac2658bed065a3044587859918262d242a0805d0102279c5fa84f898231c342bd873506a2132c5f688970fc2331440e8941166207844ea4a2f8e1a15ec39a873109962fb4196891d120330441bf8a81145e11cc2a4890109f1331656986fc8eff05643bf847b13551dfe196877f129233144d6477f8efe22f645e89669993168c4cf4acd84ea2b32608c70d0e6a1cc46088544917b22f4494870d0cbe2cc44d2477f854e0cb43bf8cc4998f12645fa477f8e1a15ec39a8351125a23f45a4877f02722bcc65fccbf06793316386857b0e6a1cc413584cb17da304c661817900d228bc2a48901816a2402661c4cb0af6144c27a4cc18c221dc46598a04997f1f5c44e4cbd8d52272a65dc1e107e932e6308876e996f15942b08a18996b0bfc3ffc2a70ffd32ce1c48cb18d6a1d025c0c1d903be2e0253dc2fd01a229ec5ac4297827e04f41ed88950ffa22745a68611087210ec33487710ede2dac502835303be0a5c12b4caf897a12fc3b74cad87161d0a649c93b120e286a641c60f098e205a63dc1ab0bbd2086318862d100b09a40fb47ff86a6077c1664479900a1ffa0acc15908f220824fcc4b9112e226c5d386b919061e72410c61f18ca2bec41089e313a2236c4898977137626b44e38c931315208657d8c651042267c4db8969125623dc4d7897d136212ec2a782ff0dfa21d4439887d14ee1ff4538884309c214a43a180d1027a31ea410cafb18ca27e44bd89631302261c4bf84b90a9e2c3c44b889511361ae456987fd1086141437e85290bb20c0c41049f998ca2bec1538caf098232b44b689cd05fe296462f89f9139532be15389a112d6270c25c82ff14b21bf44e089f990e6184c2468a710a021cfc206869f13f132b6153861f161e)) (q (ReplayFast.packedGroup 6 0x1fa45388a61059e0cf419d8af30e821d0c05385a902861f043d487b101ae03f4336879d0992000423f8095012604520c0cafb03011e965b587790f221ef43d586058ff2035c0a182d303120764284850507ae1dd2245cc431112220c3f087e9198103366218a01019911fe2d385a9054e0d5c23f888911061f843f48a71059e0cf419d8741018e2b3223fc5a70b520a9c1ab8bcb0e3a159c1298a19140a1ad43a08897112a1f843f5838f0679094e1538a668303249c45d852313520bfc37e82a706ae21d44398a9915be1fac5388bcb18860cf43a185670b520e3a088c07b008206044b3811108f625ca0e2c88d10861762088c52302220bec1808cd111ce246c1c4838b070e1c6419681c51112220c44686b914e2210c39f83850ad225a41298ae5091606ac28485010f8a1314302425387120e2c3c987c903561b2c2ee41c599a2239c457891b054e0d5c5e58c430e3a159c0e2873f112e226c3f086b9108625a423f87a71432094c3d2447f8f5e1f1c50281ab19d9071647388af12361e3a088c8e7115e246c1c4838b06ae11fc37e887510e621f454c87eb14e22b645e58c430e3a159c08881c488ff239c457891b06ae1bf443a887310fa2a6456f8a7110862f2c621871d103a159c129847e830301ec0208cb508f606023d2c2d3014a035a0c0c7cb05fa0bec4cf85a3124e22ec66d838907160e1c15383570e320cb40c08889110622343f086b914e2210c39f83850ace15a423f81df05a6029406b87a50f5a1e5c07d848b0a11029605284c50a0911fe50c847f140906062d189271176336c1c4838b06ae2f2c621871d0ace1a3450c87af0f8e060450281ab0d7233ac44d884319db1774601847d098a03ec2844ceb924e22ec0e24cb580820cb403d87cb05fe26a417e895d15ba24fc48582fb07120e2c1c382a706ae1c6467587e1196a220c4468a7110860e142a6851505fe26a42658ced03c20b4c06284f4996b0bfc67586b90fc22b741c4838b054e0d5c5e58c430e3a15342b38cef107629c465a873e99df0bf417f895d1352145417f82fd127e242c46989b719da078434782d314321de43e38a050f5606ac06b84c5180533b617f89a9099627c44ea4cb5927e242c4698cb499d72b7449f890b11a60e241c58889112e07123e5cafb0f9533a61888ce78de62b12672c357054e1f8416780c7019a20740ec87ff14c20e241c58ce31116220c446885514e2210c21b873f19ca2dac359879699cb0e241c585670f1110de1c4838b0b4e1cf43a98a050eea286421b86850c1e19c2671c35716351ede52f87b38a2e254a23fc5a703ba11fc2b38c910bb90a5628488f6803f008c010801f022504461c4838b054e169c2d185d30f2628143db87c30f662864127833f02860a540884cdb91e61544471466791122f2c2b383570e3a310c44b87ed07160a9c5308c0d071e0cfc47b8667171d1f2e3e58889110629c45698cda99c3101c31a4cdd880e13da66dc6fd15ba2c3a3e5cbcb0a9a336c3e587e115a60a9c1ab82cf018a22a437e89a913aa132c5174cdb854e0d5c49f89270cc2132c49b86fd10ea2b7c3f2c2cf018a28ba3e5c2a70f96336c0118021003e29843f28ad90225336e3e588970fda2f2c2b383570e3a310c1c58523054e336c019803112161bf443a887d15be2b641c78115067e174c333873e99b7225c1ab871d1796159c6218389071607141c4838b0b4e28143438a18981b225c5e5856718860e241c587ff143228142d381c48f9730343e5460787120e2c3034c0d854e168c6068cdb11a62a1c5304c0d806e00cc606890a99b7225c5c78cb587120e2c3c74c8b903a1ffc0ec8a128ff3131405585048f972f2c2b38c4307120e2c4db88bf11ee181e37e887515be1ffc50c8a050b4e0602240c40109e50e3e15387ff059e1de405387c3028507163c7873e8303225c41f87c7030228120c7ca871969060623f81ab0bb901ee29182a700820d5c24089d111b6244c4a389770ac62f2c4448883111a2e9c35c87e9108631e417e89bb09722e745cc87830f3a0f4c069807b067a0cec0e287750f82050c2d281810bb101ee03d818f030a176203dcb9901a62e741e9878309720a9c03d8273067e050c3e087bd0f621dd43e280fb0c0e06ac28383f30bbd01ee1c787f90f9601ec640c1ab180531e62b18bcb11121f845d382a706ae207445481d513b226ec25c8b9d18231e741f788c98bfe18c2240c0410902232457d8c1098d30a9c44488830f3a1fa4336833a954f0a9c1ab8c13159e225c44a87e115321fac45e87ff17960cf42b58aa70f7a2daa609c2a706ae1e4c3cb87c318262f2c38e856b0ada2dac533c7ff049e299c3ee4c13854e222444187e10fd22a9c19e4c1192da0a9c1ab89cd05fe317c43a887315321fac538871d0676199c3a048c98ac62f2c4418a710e86169c2d4874106ae0a9c3f4833b04ea0cf444487e1174e148c55087831192246c4738793140a1f0c0a180d305a613840df827891932e9c3a185a70b521d0413a8af30fc20a9c4644ab981a60b4a464c7830a4623dc4958793140a1f0c4644aa7854e22f416789018196050a464c14301a622d616984e103b209e23c1c4bf01961382240c04115f6120235bccd712ad13fe2d98ab889b716cc3c186b689030e241c583870e320cb4240896d1236239c4b985631796) (ReplayFast.packedGroup 6 0x1aac14a8acb097a0d4c0ef87ff14f61f7425f82790fd208d419f8053028512f648588d305fa0344089810918c220fc5d387e1097a076416844c785fa03440898b57006221f442181dc81930a9c064891b115e239c4b9896706022d5c068887510f629dc56f87bf09ce22f41678353177a169c2d483890e7a0a543cb8c3314321f6422f829b0d9d032606483f4890f0a9c1aa8b6e87eb198c4d440c985fa034408980c9177901ce06882fd0b4e16a41538b57006221d40398adf07ea0b42089c099012a024c2ef81170f7220fa064c5a90b4e0e2456e803181a20bf41538b57031e21d443e8a7715be2b6453182d103b203240198031022501460288cd1161d01460288b0e88ff06ac3e384a9143101462d1899f00a211fc04c8095127e177c5748ca080a301442308099012a2f5223fc5a30a4626dc1c2c8bf11ee09c617f8af704e10146230838500a111865698ca115b90e162d189b700ab0bfc37e8a271179014641f85a3070a014402a89b711ee0bfc303418f85fe063a1c2c3890b46169c2d488bf11ee1e5c1c2444f986631ea1c2cc330f8a31ea14ac38b0712281203dc3030df90006000807a84a71d0c1c4838b0e3e1c6c2ea81dd06b2116c50d424b8a2a27c20dfc35903031a1c38e407b80f60436331896280f72bec4c340419242004400a801310ad0006020800100f604320b3c10b0bb104f632d824f13bd04364bb810d135a059c59e8bcb11122b4c37e8afb13c5043659e8bcb111a210c44187ef1112271c48988db13a20a9c63c84bb05fa1e7463285270a5204ec09f813d07b617640d58cb90f8901ee000832d00821c6403d818112da246c473896b0aa6167c0f28bcb070e0e2c1c48889110622345d386b914e2210c0df8967049625cc2a8894b0bb225a40868c6a849725b44b5859f11ce246c17d8301070906fe2cf82fb09762d641c2418180f6000402082ff05fa06040df89bd139a255c2a88c6513461d0c2ac824a837f07944e1825318ca05640df424b8fce2f2a0c0c07b05fe060457d89cc830301ec17e82fb000201040c0847b0495094e2a88954849701ec17d82ff05fa0104000818108fe0e241c582a71386318c469890b127e2f2c44488830d721fbc538873f136e13043ce85270a52121c1ed813f140a1d4c11087711012323c285418187120e2c1c3832d0e3205645e58889110622343f78a711086092c2cf873f0302249c47983848303167c15384bb0301092e47d892f18ca0e120acc563187101ee00082a700820d5c0ac896d123622bc473896b0aa6167c0f28bcb07160e244448883111a1f8435c8ad30fde29c4421881d059e1cfc37e897300f6259c2a8894b0bb225a40858c6a80f712ec065879d0a4e070403d4159800201040ac89bd04961bcc1888253178a268a129c2a706ae15645e588890fc20b3c06886b6849726f419689cd0cc2272412582530f0a223c44086790cb60cc44e5425386ae273433089c9137a092c40e81d50cb6272c127c4071665092e4d18559179622245698c5e82b30004020815903ca338c4418a7115e626ba0acc15904961bec1278785111e2f2c2a98704849f0564125838907160a9c1ab8a61103a1ffc16781d9049e154c2cf8bcb1112220c44686b90fde29c4421844f019a031c2cf8c970bb2094c08580370529113e5e5888d1086220c53884d719b6325c0ee85d90f2e058463e424f91f624bc333855119ca2552125c38907160e1c15383570e320cb4125855317962224441888d0fc22b4c3f78a711086298440e87ff059e076437e890b127e093c06680c704a7167c0ee85d5140a28643b8844f098e149a127c93f1216167c4ae830f0709092e4e18a9b125e23ec4618a87198a30320acc2a706ae05640f288c311f624bc4d085631796220c3f48a7106761d043a18acf04ea16a460941e58aa6167c0dfcbcb0fce1d0a0accafb02b10606293866b0f3905660ac89a11352154c0afca9b179501ee24383db140d000603d800112ee26b40af816785fe0bf44f1855112c102ae0c480ab0285057e03d8001135a132c4bb82a700820d5c00189e302be22243f082cf1152276406289ad0a2633720afc9ad12ee132c00189e3179626b4289854d13e21c044ec865513bd000e54d8bcb0a9a2a1c1ab89ad0cc2276415387e4800301ec29180410002000c4b64111854e0d5c5e5871d08c2094c07e815f02ce0cf416787e10fd9000e4d1800305fe0bf44e6855112ad000e4d1800308f6273207ec56f0ef220d2001ca9b06ae24cc46382a717961c740018167150e0b3a001c4610ade20dc3438056800301ec153804106ae04440008967123622bc07e82fb19a21d0c44b88950fc22a643f58bcb18861c7419e833b0ace093c3c887a90f9e000c4b986f31789000e180800281af004c4174003849e000c06b82d3037e0602001c003014e0b4c0c0c62503c903f6457891b054e0d5c07e8cd10e86225c44a87e115321fac40e8bcb0676092c0df85670f221f3c5bd81e480030a9c1ab818100020bfc17e847f0e86225c44a889b0fc21ae43f58843067a0cec54c8523054e0d5c5e58c430e3a159c12784c919b6297c28b87b3192e22ac3d244c98a46234c485893f0f221de43d487c30c0a26da245c01310cd11fe2d187b715b9000629182a706ae03f40008ce281fb0a9c1ab848a8003222444187b90fc2)))) (q (q (q (ReplayFast.packedGroup 6 0x1464bb800313c627440288785111e2f2c2a68b3d0ac626b4265807680a3274402889ad0ac62f2c4448a4b03aa23745d382a71822137a028c357054e0b3c0628a4b03aa25dc001805113c504f60e28bca80a3144c2038b250c61000e4e882ff0cc201444ec89ad00062f2c44487e11496075409e400393a20bfc02889ad167a132c0014053804a00044f2876500a5057e3c5879080a700944f180318cc625da012c025000200c43b289cf018e000401880250eca273c4b6831102be268c13a80530fa2255a243c38b07121e5c408856b0ada329c346829909561b3a029c3571266231c47f82a702261e144478bcb0e3a15ac2b6868d00a6329a13ac031000200943b286b7139d079625c8822818f19ac5de4025804a121c66886b6804b121c0af80c703ca0d5c2e885a90b4e168c3c485631796220c538874111ee24ac15388830fd20cec13a833d11121f840128793140a1f0c63484bf04f2050c0ec8ab88f1333242e8c3570e86113e44a843795322c6a11aca011795044e17e8b4e818f1adc2d180c7019a267c49588f70b3e0a9c1ab8bcb11121f8401288830fd22e9c2d3838907160a543a98acb0226032c0698143067e10dc11a82790eea1e741e984de886f0a9c5e583570716034c2d383890f261f2444487e1004a2234421844e8227009445a40cd8ac6267a063c357054e0bf406680c711e6158c0688bcb14020b3a066c9270ac6034408940c7854e0bf40668357086e2f2c444888b0fc221540128a4b059e1ffc0634437854e0bf4066873d0b4e159c2b185d1117610da28bc4c30a010096011802505a510de14a8ca70a2e0a6434687e30f7e1b3a063c0c703b210da382cbcb16e2175235bc66b161d19b604c8c328cd7225432aca9919c5121e0188001090e1d944ba4487806200040af87651356195466584870ccf257c273c3290fa1136625c8500890f226c42188970fc22e9c46b8943121e0a9c17e80d1090e0b440ea81e109ce275c1f784d911921e7232acccb161d18163f7883a8a2f0bf424387ff14311186219862d085e11bc1ecc49101d50a5e1948ce684e31bc4562415f99d200c203bc51313e100c600080310e321daa028c56302bd00c6028889715a600c44b68ca1139900c60288271006225cc23082fd15ba26a430289a9127e242c4698973112a1ff41538077138612ec2a7881709920a5a03bc6370a4626dc4d48897174e01dc055c56501a62e6203bc9a9127e242c46989731136210c44a87eb112e1ae43f082a7136e12e42808ccf102e0f6403b8acb0156145c1a981df067e0b4c11a87728a2f32dc23f42978a4e0a5c294446180a209c40188973112e11844d485170c0b276c4db85d3854e12e452c44d99702136425485d48a2f25cc4d488970fc222f41538517135225cc31b88970fc222f43ff893f1216234c44a82a7136e12e465d88970d72225425c850113f2205c65b83d900ed145e49f890b11a6225c3f08ba701a20b440ea81e113aa184c27383ef0c61139e27384e30ac22e02018c89715a6174c44b8ad30d720a9c65089670cae19744b8896f0a2e00c44b58c7312d1145e30986f90e1a25a42d184b90a021034423882107fa20bc1c2c4d3057a1bb2138c3850b4609c44db438580a20e1413889e11386145c4ed82a714b213044db45178a2e25cc000860512b913262aa84c88c4b180c4ea40778f8e201c20a889b1086225c35c8077190111fe2ec85d5030611fa302c8e90c26101c59985150c5a09a439686911946236228bc9730a2e25cc31b82fd1386242c46984d71136210c44b86b90fc2225415388e9080e2ccc4db81d509822fcc16885050a02320c30880c70216300c642427180a2225c56982710ba732844ba427180a2225c5698b570ba6000413886050c0f195c4b846059162247432e896f0a2a101c3098b330c5a09a43968691194601a2138c27100a1174e650894a870b014444b8ad3070a25d42b7cca113c1145e32c89da870b01441c289730cb2276c265870d0df225cc4748613080e1bb4599862d057620121c2c57b0996225c569827116ae252c32e824b12dd09c644b8ad3194101460288271139e25b45878517070a31922a8c60f102d0e164ab832d0b320e144e745178b32319408489cd09961c342bd854507ea13e433084071391132609d852884e309c458744c783561e4c3e444bd97ea15221fac16d016a00aa1c2c515070909c61388adc870b132c386857b09e613d45a48541031f05b405a815307be11940c742718cc633420c7c08b0891032615380c880a3014402a89cc80e72e644d840558cc625b2029c5b3136101460288b0f0063167c2d485a7118623ec497896b1342270c018818f19420154029887d07120a544218793196e1f24227405180a201cc58740c986aa30f2039c5a312d201cc1fa82fd0ba603440648093127e045c56d8ca08193168c2918031136d01ce2d1899f0b4626dc49585a30b4e148c17f818f194221d456f8a63196e0e1447b82948063169c2d48031071201ca029c2ff194221d456f8a6304e1014629182a700a203243a1838b0712014c48d88af11ce25cc4b3830116ae034443a887d15be210c45e82cf0baa0d4c61940538e860e241c582fd00a622ec49388f313522d5c0c7887510fa2b7c42184870f11014e17e874307120e2c39f82a701a2044c26388d31216) (ReplayFast.packedGroup 6 0xe6c0834a67894a10b2530c5ab0a09297e0798b20949316ac3a14a458982166c2824a2b8dee0e7457e4a278ac62e7250bc35716f528462068519085d23563798a1091830e7460c41878972141a0c2c185030e1d0a453c49b08910a360448106805f229c46a802f0de61f8c453831111a90186146821480bf0a3c10a402f80be00bc030802d1181284e379831514231d7c3814a03861e06dc1e04a018dee0e745c649018ab21c7a464c4bb0ab21382463c56317952316387873691871da428c8708814f029c0a0418186ba0602460c69b0c6922f62bd88b5899613e2458c59f0e8614a41c38139069122be2b5871a91530f4421f47f38dde1d32243c4bb090d0d863bc87f306c1229e017802d0cba195c59a48a38ac62eca243c0d1090d1f6604487d8913b2194439489986a2221242bc365068d20de14282a2906b0e2c61f40fd860203f222cc45708b22e72411c6ab0b4e1cfa40ec29f052520463b38734900f0d5c4424805840e0e6417747ff94061bf2310ca990e3629dc40b862109bd1fb646082ce8fcb194441c47e38eca1c0a1ecc42f07b210ca3ecc08b0d851f3e1cb875f0e9d1f2e43288828f671d9457d47b1893215223d6c0e705c10f9e1f38491083d1ea61c0838300d11e9e399873107020e0c52447a58e661cc4317817d11451e8625d854f16b11e2e1ee841e8f130d2412e834e8ee707cc317473d8e261ade1d383468b5f24d4009801110d1139618582f0890f0d5c2ac82cf14f213821c7c31b0f410cf627a84f702fa2ab2128cbcd148909260098015007508862878a5e843b16bc39f40f9897614a2063c0b30055000e00080f90192000c06340fd81a22d5c51382ce8007078c4b986b700060cf4286821d12cd000e39e83890716239c457891b054e173c07e830112d216cc2d5877b12d6202c001896709721e2c4448ba70d721e7432b82490f062e7411083d3082a141a124c78b11061fa444587bf11121f841c4838b0ef6205414a8acb06ae0a9c2b5856d0f1212ac34686cf04a209241698901067d000e0018c7481fb03f410eca9b11ce22bc48d878b0b6625a207ec357054e259c10e896711ce22bc48d83570b9e2f2c38e81bf0d161a2407e896f0abe000c4b5433d8602146c4a5421f8c461bf210ec8890fc20b3432b865d03aa25c4127896e819300040f180c881fb03f42d78ca68223098c15140c981f200043d68663019208743d38110843b198c3db41118cc60e3c49f890b11a60444441821d06790446331838f127e242c46985cf179604442b6856b043a1f7410f85b5136d0e3e1ab82a7071e22243f0850d1352044c3d2438f927e242c469833d0f621e2a19ec50d1351032606480c6843f0d5c1538aa7071e32fc659421d86ae0a9c3f48a71067a32cc567818b1825032633180c919c622243f089b70b56198c671888311161efc444873d127e242c46982a7138626dc2d984870f6612e443284e5043e1a2c3468ca7043a1ea2272c4b9121624fc14a8ba711a60a9c2e787cb08ae139466986110ee51f2e1c4838b1421087e10f86ce890f24fc48588d30b9e121c3d9c8e9000626a2064c35701921e144478b1a8193198c1ab8a4b03b2032444187b30f6f16ac4db47b3854e0b3c062893f1216234c4e1827d1352032c4db85b309720a54432860f0ee103263ff893f1216234c1ab8bcb0e3a03243458ca70f6316cc4db47ad8d6e03e23d3c2fd0f4b146c4ae478b979606fc3c4c56d0ad6329a337c55d0abe329a313c8830fde149a2b7ca7d0f3d09f6265857109e9086e2c5873481f303e410cc00103c71da4098c51914bd03e607c897500021d9c4b9813112d222c448e89750b56189c4b54131800225a4153832d03c6259c25c865d12de2c3c52c889712e22e9c35c8ad30c26333c28086fd16ae03cc20682fb1296211c0db851b104204c41f780c509c5078e3b388b1123a14342c288a112d613045878a59112e25c43ce86030f1625ba0f0c691154903be10c809d014203bc2fe40f98f120a9c000832d01f2198c4f089b7128223542cc85ab138615d445081e31352078425c827d0a36086a13ec1e10bee06dc10dc95d05fa03444534219813a02842fd41df806e00cc28340f98f1203e4515856e81f332645878895136e000464c832d054e1e944d484b9127e242c46985cf15be1ff440b8b0f112e226444e86b911d2187c0f189c30d46334c52c861103be0a643348439087619bc3df80f9043e087436787a90956015c40a40f9897222f43d38ca701f2086c10c827c853314b4293813f0276155c50941df86a6077c14c82370d02095a3d4c2a706aa2ae207cca1916d6201c502876f082a03e428547a7854e1ffc45e82d1142e2daa3d2cac91282235428685851142270c260881714b2180c4ed89d50f170cc44f886910dc62a0439a478980021d9c33189e0825f1434001c571099627c2000c0031316260409780008ad306fc13a8b6b0ace1a2c38d42758ad201461ad871e8003000400180511316260413a89628cd71ae45d38b5d199d09d632c89850de20c4432c898504e2013c4bd894d12fa158c13a86398e7e174644b889b097f2e9c35c88431732059c66742758d961b1c2ea81c596e21c6a029c3590e390006001800113121d94028c6390007009402989770006278c02886f305fa258417d804e80a325dc02888c513b1)) (q (ReplayFast.packedGroup 6 0x2fa44a04c33972a2fa449c48498a3e2122609c1c903f10dc61b8873697bf145427a4bdb84060bc25ecc70b0eb62c225e9c30b11252e6e1ce8b40972b2e6c5ca4bb1902e20925d5c36b11892ea600c802a962f1bc45344a2b8b4612e42b18bd889cb0ac42724921838e07e22aec8970d72333a077cbdf01dd04d60a88b488253157c2ae8a1881df04a4494850d01dd04a6094851b026905763a1818d0a0904d60ae813512911b1e40c8ba714e2222439f86c70e3504d60778769026a250246fc56d0e3d236628d85f48c9b0bcc58b82ee82bb05743ae89410252195c331864d12790576094851b01dd04a646c894917be04a45e9894117521bf2094cbdf11b225240948599014202742fc8a2b02b9188631083f68bc31bdc1ce874e825321cc246887514ee23644a48bdf125a12e448c80a1013a141407981290bf215345d5412994ee23644a48919125a04a44a285e11755236646f88d91241237e48c892d097204a44a28bd312822ec4439848d17de13fc5388875153229dc5ef88df0142027404888a516b606042a6856d0ad628642fc8a050b321ab6356873e91b3246449684b9025225145e98941176221cc43a8a9914ee2f7c050809d17b6166446c85f897b729c404f809d0e860e1c18283c891b308ac2a688d917b52f4e5ef8bd2982303cc5544bdf96ce2f7a5f7c0f70b6a14125f1c30d18312d9e04f809b0cae198c5b344ff891a29c427f4b8b89a6054438a8544970f1aa43c3873e9587225c44a8ba71532236626f85178e360fbc56140bf817e2f8c15f87fa82531d9c0778bd3128204a45e989410a2e2524050809d171617e42cc8c408a2f2e2c385873501de14345e9892d1716145c050809d0bf203bc28d892911b22e1a5e9c51901dd2e2e2ba815c96fb0b8c0598ae896ef12ec65443e987d2107a535c37b0e6d1eee050809b080e10b2320cadf15320d7c62482d48c531ba436d830d05e504d609a892c8bc301fc03e80810ac6156449a85b9105514be2ac8bb2845714bc49c822b172914be11589410c26195c49e422b8dce028404d80810a5e08ac5cd89390c26185403b8519125224b420f8935097210b41f786290bc223f432089450f1b158c20546418dc22dda2f0cb9b1272184c050809b0c2a0204115841f085a18a41f7892d0a5e1b9c03b89290972146449a805d08921b8403f807d0a8220ac2a7840b128a1d94398440b8cfa2f4a1f1c5590e350b665af8948845714bc37380a1013e026c02d82d9125213d43c6893907c6186c2f080e1086207ec320822b17150f8e49e878d17dd0b6602e84d70f1a0b641f1840a8f4705442a4478d8db61c1c309893d0cb22df23c5c4c10f762922326c91d013e026c1058313045d141e36d864c826f1be437641358f16141c5ed8137127224f4050809b00ba10c4219840d07ba102c09a86fd10e629c4246850901e61d0c1c386f914d60be41058661123904de050809d0b32168c2fa8934826b027c04e809b00fe01f404082fb09de246409a81370166039c3fd8211008208bc17f891c8a0f1e2c49e80a1013a026c3cd8431086624a420683ef0972141c41287a314ee21f427186fd018a0bec277878c8a0f12e43c5893d0142027404d85010a0e16642d180f3126a17d42a684df14ee21d437e82fb026a13bc48c478b8c6e028404d80810f15303607384f48f1710c43c58432953b0e441828063180e05b40b98345078209fc54e82de980f0c141704c0586e20acc1a34c038cf619c2030c2f500c20bca5ffc01901d92e7e17182df02f22e7a5f9c2b305be2f561b6836f00d12f1615a861705c60b7c317863102f211cc5cfc26b00d109be1378cb086b71c6c38f868b06b62daa5c0c3210646011a5bdc04708592dc63ea889a96df185c31947f588ea05f4034416b82d605521c6c35706ba0e343fa8b6a96bb1d6c38586bd169f0e7c3a64b358ebe316a596c6f90c8e2cb43224b31883200fa596c419042200fa3d8c4cb0f622d22544c0bd11e9211648c8013002a00444224a798952158453e47a78dd61b7453c43e788660f9c21740b985c602e457445178eb22a221e7c3cf0a2d12de03f807d010212dc26585010b3620aa005c00b0f4d094600582508f53002c3d44249801609220f0c00b03c11e9600587a4867b002c19e4b2580162cb2590c00b1999228600588a0810b002c04240838016020a01dc00b007522e600588b8810f002c043403d801600f201fc00b007d22b600588ac95fb002c6034af780163012574c00b17fd1a76005869c95cb002c598487f801621fa540c00b150128760058a1c9463002c5184069801601a2544c0a1013a2e7a46cc05d00b6016446c8ae5010201f403f882b09822ea4050809b1232034421683ef15112b96040807d00fe20ac26085991752103456ec21f0a012b6e0be817106952b362d5873e959714540154ab982de054a556c6090f392a9e37282e08b2716ac2c94aa582ee06e2543c2e105ca0c840fc4a7d8b46175253dc30d07223162466c39d046b0c3417742218a321c02017c769044100b611a8a4a80530664083400f8b562c3a006c4c10b361402005c02f119a003c006800b00520c44433830d0cc220ba014c02900591f9635c81c2805b003c006800b105e00bc32f88cc805300bc4668029001e0034005802d045a082c3f24a618982298253cc2f105ea) (ReplayFast.packedGroup 6 0x16c43cb8a0502520d6a639c6690a4d31a6023842a93fb07a44fe4c618cc625a262fc6571369312635e874c922331241c083831221312637586e305ca312427581e10e6d31361d1801298931bac07482e498870da41b38068987f0dd41b9806893fb1b9c4fe4525976619f42928674987b10e450d49118dce01a40f0891098730e4417847f58fea25bc32d89d28feb194c330897080b301643fa4b8180b22e025cfc059173d2fce02c8bf296f701645bd4bc580b22f12005c05900151ea602c87a883c301640f047a580b21e9219ec05906792c9602c8b2491430164450401380b2004a008c0590021005602c801495fb016457e4af780b22bda34ec0590d392b9602c8ae490ff016443f4a8180b22a0250ec0591439290602c8a4094630164518404780b2011a51ac059146901a602c806886c309541b0489d8972227437e4c338836141a602c059097e004400a8013007e141a601c0590afa15e40344251861209425fbc6150c2e219a5f8c26905c9122e02c801509152fa602c85c10b862fda5f3c74d0d820be25eac05915fa1a6a3b9c05903e61dcc3188473173d2efe36d86dd11c92e5602c8bd484a3016412887ac971309ac13482e6905f186430d882e970b016421684290a3e011a06bc059002a035a456c0590df20bd432588ad0c8d2d9e0b8818a96cb1c4c1d4834705161d525b1c1a31899161e02c85830b0e01a2416c0590026004400a882c91cb016420389f10c5a18c4472847504d201a25afc6f10e0d2d163778be6925b0064083452b8d7a1d520c5c1991259029e29585270316029a593c3a1073e0102590c66b0bb12bae102822c94e7205c44a8744903b071c40e81fc94cb099c1a34a158426191a4f3c31105e125262cd85d4928b12e44a0c7cb0e3524f62a5854102e2054a49cc0630b2d24d63448994925b02ec0a9424980b20044124415982b2268c2ac89bc9253119c2244925923a152c2a0817108da165a48ec48f08c603aa48ccb4b0a9615040b884710b2d23f60d086c090d701640098015002221aa456c19f146922961f7842e90bf011411846c1851e12fe02c84be87e71b441f940c9842e0322001c73b0005009616180248c9301640b680688a0f141c32446bf8d7e0234360429989760a6223fcc9708fd032639d80c880070b0c00140258e760092243c2a7090d131e04a84c69073233c64946018c06300a1eac3d519110f6e1ed8600900b1c3c60247ff861a201239ec2b90e791fee30a8a148fdb01640098011002a20e23ddc49d0c891e6e5938724805302ec014472580b2004400a8013115917ae4b9820b13b5159e02c8aea897f004c59044b7935627940e189b885b307dc319422b86d6317202ccb6712822bec3b2805881df0c141ce82f080b301644a240a1802e07b4574409f857e1bb202cc67d00b1027653b8b9c81371bdc15c83a705e102462848a5b15e5020600b802a80fb1c2c532405980b224a407789350ac601f44968081128202444448bb281232e5449c8ba7173a195c1f78663127a1d4448e4081925a016449480ef126a12e42b18b95127208ac04086f10dde24f44a486a915862e3a040c92d00fa0c7402c892901de24d42b1804f12321c0c3af89490e36168c03fc889097e223203ec09100b224a407789350ac61c6c03e80591252222435c82fb01de24d43798b5f129201fc0008925125a2acc07981c280ff2d7c4a4888314e203bc49a8b45127a1aa45c4407d85f6020403f807d0082016449480ef126a158c050809d013625041808919013e22245d386b9125a12e45cc8b9d018a0fbc09685eb0859027e077893500b224a42b18bcb0e4a24941a88b62812302445d38889013d024602c892901de24d42b1809117e1027e02c892901de2e12048c0911282020403f807d0082016449480ef126a158c35c892d16b62e6448c80c5013d09ee37986ec813f24b449480ef126a027404d8317025a03cc0e182d88123016449480ef126a158c3ff407b86ae1fb202dc317009d01665ca8939187203bc49a807f00fa016404084b70082016c48c8b5704f621d44398a9914e230a4415807b00560fd405b871d026a0d44492871501220d242cc8387072e1d0c4a4407b80fa01fc04080ef126a016c48c84b700822d5c43a8a99185220ac2658b95127209ec517405b80b60c4c5ca893900f6016c04f81e90ff6036c2b3409f80b6027c04d83130461159e04e809b16c913be073831f05c512de5ca8939080e2e5449c805b03e608ac318407b972a24e4200805b045627dc5ca89390802133403d84f909e6006402c8aca80f72e5449c840100f6016c115863114e6145448c885f04f709ec1c6c88915a62d5a13dc54d0e3504d61ab871c817f0c6416f40918e2a04d203dc05b172a24e407789350456024403f807d114a02045f4879b080e1eec4a085150c621d442068419125a24640ea81e9008213bc3fd8b57099e21d44398a9915be1904538848d14962494160805d1292168c38d8b8f15e62214284856704f606341c6405d8dea1c4c376405b972a24e40778935045601fc03e808100ba247461e893d186625045df84070f7614542068419125a2464224807b10ea21cc54c848d0e3612dc2a6855309f220ac02d85410a9223f405f86f50dd9016e077807d00b6020402e87110e2a172c4f38542987b2e5449c865b1873))) (q (q (ReplayFast.packedGroup 6 0x806100822682eb05cc0ba82e0981b14546064caf96d632bc685876e85130a241a44dcf854e2192634c0c51731179e2f381b718d116be00a85ae9b9b005c0764dcb899613ca6e4c98f054e25f26e3c993054e26025edc099012a177a347c2bb17b5014e34780529b8b021c2244dc393262f2c4c04dc1864a06dc1e54dab829e1e246d545978582165a6d2c21505dd368e1d283a30915035e00880d698271ea439b48df88be1c6a27ec35f11bd1226265850d1b45104e12d8c1287af122427e83d7082510de15c83911b49087644a821d086d36fe67282f29b7b038445a4dbb800236e64c98b91131d36de2b6856b16d536d6080803a9b4f132c0748da686770d5c153833a9b670bfc181894c9b63310c6764daf9a3e2c3a12fc36704be0d1a6d6c895086a21443384ced857233b26d5cc03169131361d28c4c9b53053c00947f78fee1d026d3cc0309f1288e26885450a82052422280688b2f054451187890692152c6018d5102fa119c2cb4da584660d1a542c3911509282e505808699070c6c641448b8022122a56dcadb0b2d35462b98d5094cb29940fb4da38ae213ca6d0c7891805367e22380149273019c49c40f181e20d3414482449b3b185430b803a9b372ff46bc4d998ec217826cbcc4306952c963b28b24945b0dcc5164d238562348a6c2c3171b09365641b874c89cb1bcc2724d93868e09fc1e14c498dea3122232c7150a821514232814900d136460a7834e83a70afc30d81d3041e004a6c7c6df057e36325e8c67d17a22c6a330c9d70cc225d26c6c085010e020c3924d8b848201a2692c2b306ca349229ec53d069d36264d38d690815074e0e980129b0f070c4da4d859ae6041a47cc08d11f1360e32889949b03084c178418f899635840c784bc9aff0c445a24d7d9ad2269a066c0cd137135a66b489dc9af70c3c48a85e090cf0adc433411b85e2046c17c4d79897e09241774d77817600ea6bac99b1326158c4c64d73834235ca68ccd1913c535ce0cc854291bb23744d64d719326168c4c740bf856202fa6b7c98f019a2f2a486c6eb121a34e26b6cc971265033606689b09ad702cc01d4d698ac6272a6b3c9b913562624555895e99ff0af467f4d6583de0b7a6b1c49b17e935862a085491abf06746984b7394e22dca6aec21305f117d62a185f5032235026adc01102a5356618e82e084f70ae413d4d57857204da6a4c1a31a91351e1598d469aab26645e589869aa71bdc5ee4ae58eca2b926a8c57700d11abe35789aa963f0c1c58f4d4f98fa21fa695c2b11a553536388875b15c934fe1588d3e9a9731f41704d498116066c5fa854a9a8f2e5417243df8e2a288c1ef85408f471c5426987a29a8b26644f08ce3130d350e63e8a53856e294a392c6c50e49298e4cc80c993c603244b948ab803e22aa45bca63116d0f7e5fa83df010d350626585431a6213d269fc30511252ebe3798bae9a7b0ac45944d3b89a2134c0434d31816a34c23c6c9a913c226dc25c878c9a73134426980849a6f19f433d89d683a7090c0e94d3587520eac00945478e861d043548d1c819303244c345438a861b8c2a34d338002265432889969a6305b40a94af9854e2be20e7c6f50c9e073c3764d2f8ec217ca696c609134d34ae63e8d29860a0b7a693c98f09722632689cd131349349618d87ac9a470b7c172830901d9348619082de9a3f27944dc85a3139d345668a89b29a3b272c2d189b4947b186c51e4a578c06295a68dc9bb13a2289c4d6478d93521e344e64d19936e168c4e64d178cba275a68ac5a31391344e2b189c895df1bd45774d11833e06641a74a2389a6288a43fc1f306320b9a10dc767043621fa430c01310c11ec650e837d0b0215d44378391029e0f0c1e3830f037112f626587b10979343e5ce84df097626ba231c3f9085a118c1f64c8380d231f46414aeb83ce2baa686c50d16c5342e15788649a131bb415a82b7007d341e0f782e69a0b184c3234c9d827632725a5cb4b0859340e309879a9a0319f44dc4b638c26239212ec19d05720d3c5b1825d048933fe15d808299fb1ef40a04cfb80fa1cd41bf81e099f30c4c6794cf78e161bb2113c29f044d33d61d7810505f130ce35d8c3299e70ebc08182ee99e3184c4ff4cef861a3202676c391069133ae4568be290c3004400a886099cb0e6c2b382b1060a0e6412482f499b70ac41838c1899a30d44170401d802a0044009801c999b0ac41838c80988b084c25f86bb1889332e12c8244999305ec0764cc580d210242794cc18c36186401d4cbf95d203b403181f899772a646144cb984c20a8a65bc213075a14ac3708646996b07b41714ca384260eb41784c998d761af41244c93874e1c4c3aa4c8f856e0ad44304c8985020a8a5e0c4750e521d945e083c7078605dc194806904be0d2c1a38c1b03220b042ba8154978311d4394826500d205c456d834904fe2f02642c30f1565320e07182e09903082c37c82f498fb0de41bb806898f7144c5834c798e661cc42c687a8959f1c3c3764a0584161be41ce88cd1682040c3748a0d14822bd2355c6e505e119be1bd86df0db20b7c3998b0904d211d434c43338de21f8a0f4c1e90c61087644b889510a21e741998672825321d44398a9914e232cc094866f0d560872337c38b037e19bc3cb835a825321cc5388cb310ea2a640df8743159e) (ReplayFast.packedGroup 6 0x2064538848d10ca1bcc1888af3199e0a9452f4cf196b6258265ac4b90c71323e0088015191d30ae28f80450926172c0d081971855323e009886c974b11bc07544c38986103c5d249ed837a276c3048c8f037a27b44ea8cb50e1a086a65ac1bd13320a9c4db89a9097221944418cb4996f0a840f885d2996b0b0c6a24caf84ce18d24f6c1bd13d9328e42a8794991f06f44ed8609037a2fe64d48bf91331034e069856509c12fe64e689b70972276c31c89e117f230d66a689ea97f3278c68c878f8d52326a35ac6b50f1d087633e821c86b706fc1ad481d903a07ea5f3c2c1191d09760d1825c8e5f1cbc61a4a238e2a288a5cdc7150b2d2cfe35e8bf8953b0af45cd484f8df2213a1b7c36f1539086e3b3821b167e2a02195c51f0655094e64b825287e700dc1f940bf860a02fa113c039044d2076047881c8bd31bdc5f344db8822136a2f3c5e90bcd323e3748d8e97830e4c6c940f1856603c21dfc3bf1af517d62b885f4839f186c0e7425d81120972397c72f178114ce2998da0941734ec505418f89e2063a5fcc6f9196d25262a7894880f70a9c03d4bd58b7e2fe25e2c6f91b0128b63878a2c97371bdc67a484f8c36213a5bfc6f719452d7637b8b9a95d311d45ea452b8dea14aa54ec2b1153907ae30b81ea95cb15ec6e54ae18e1a2b92486c6e7121925361828d3c91871be467848a9856a32d242fc6f318f50dc6387837090131144454477f8dea2d720b5c19102d5016613580588c730a9c2b187cb1795174e192885e877712e45ac85d50bbe16940d541bd8f6606f2118c2cf1b9e1f7205fc1f3017e0eec11841bd837a0c744618ae9037a0c741eb88d50c7227744e789e51a3e381c39f88970d7212dc07986f315f60ac42e98aa88c732ba40de831d11aa131431c80cd131e26ec4da86a9136223dc49588bf0c3e148c33e86091766222c441888d10aa29c442186710ce6151c0ee8a4304760a5413c840a8c732ba40de86390da31bcc02d831d098a12e435186d11326272c304867d05621bcc18e821d0a8e0e1c5478b7d03e61d4e32c896c8da312e42b18b8f1586225c44a85ff174e1e7454c863d95c22892027c6db009d18e60de84c5063a23544ce86f300b6033e4e88563128e244c46d89df0972258470c867d0d421b4c1568bb3081622244458883174e21545cc86710ce6033c22883d1046e32ba262c31d11aa13144d645d380c215a61d9853183e602fa262c9a70d52267c4d185a30e7e22544288a9911e6249c45d898d0ad234b433e8673047608742628b7e87af07b45e24275837e158c2d18aa104ea11fa169c5a3164109de0f987730c620ff464741bd95f61d7c3b481bd133627744d589b91312279468f85d2837b2bec3af86f30ed209dc4da80cd131e24ac47b89b112fa35bc4dd82a706ae1aa44448883111a2e9c3f0853114e2210c2a388350e7e32cc0ee82950ea6202402d88f7117e267c4a980d116b20b4c36883d704f206f431e42778de6016c57d875f0ed209dc4bd8981131625343bf85630b4618e213bcafb0ebe1da470e8997131a264c6ba8d27133a253c2d18b590d5209da70ecafb0ebe1da470e8e211c4735f470f895a9c4312e41ab82a70c121f2c58d4e1f97962bfc5ad4e1d86ae269c4d189ad0b461aa4227873e9c3722543a04e1993a219f4304894486570cac3844e0b8646013a6ffcdcf110537a6195804e962b0c2c58a451d8ed21472574c1e315d132563798a9495d337fc64a8ae91a67272432889ca992b0c741938d3295d32ba44ee89a713a635f43448de911122e9c35c888314e222344218e0b130a265c15389df119e26d468e84b9128a14040ee8c949c0b27944dc8d1f1ba52ba65748df98ca2275a574cdfd104e1f4432885631c0a26cc4ac8d150c711e9e15884d309a21e9c6fc8ae882db02d40b680ec944b0a9436a8a2505c1385600c84d3114e152a098c763026138467088e149c2f00044cb4e15932a260c00189d89c27197c4bb4e118002197c4b2456f8ade137a424c70d164a1d9418e8b2f06f62c243378a1d1092383e1348b891c1e0b7a700c5131c01383e05b80ec9c1b27744d38de91112220c35c8a711c17272c4ef89b50a8e070c608c387182138265b382ee9c0f1aa44f24e058d5227626efcddf12bd172630b85c89c07020c043808505b9380618e8b44844f00fc04382268fcf1f9c5c140a1856a02826ffc7111bf520ce00888329bfb19444ec4dfb8ebe1782571c9c91a2626cc3c3c7871721147628e8ae29bf3071c01e4dd58fb237525b3c54116ce152a1d0c39f0742122a4a2c56312892fb65f689b683d71a4c0f586329bef01942244b1f83e62c7a6fac57b1691054e0458019088e054c2a54df38e2236626f8c49f09360fb40434bf98ec22fe26f7c60b07ed37b66b7897c9bd710d4482c6091209378637b8de09bb31bdc3a782911bb1352e18c8d4a9bd3274c6be8b529bcf0e7c37b87549bcb0e7c6ec4de385420f026f0c39d0ea9377e4d589b916b626226eec7110756020c2cbc4d30b2d119e233854a905b01041ab882c84a30ac41284b49969234c445a4833802600544194da18a6a36826edc6f719250b766ad801505b937661d7886a9b4f018c6d34dd78dbe0b826eac3a10b860ce223fc47f199d374e25c8c9a9ba325e4180894e9937323464d4d0b8a2a13ca113c0eb0855)) (q (ReplayFast.packedGroup 6 0x1bc45c58b37147a2e346c68be70836213a59bcaff0dce186430d8b36947b2bfc51e84d10de22e2c6c686eb051928f65c5871515fe1bc42a08bb517ce28f46c64bb58de20f945c34ba38eca08aa5d0c2bf14792e36046808b09a2367c2a0484f8de20844427887105e2126c6c24b399232249459c4b878c96191414786c496d31a8c4e843178e2a191c10781cd1b223012146c6f1165a084443882f10d8a0c5c1464b4581d621e459cc03f007210b259bc715171615041ef803f007224742164b2f862a3162593c64b0d821912592c49b092e1912585c49b013e152c0a88ab91be12bfe0f180f094671c545194aed8c1219ca570c6150c2e021255cc6150c2e021a505ca0b07fa021a554c6f3160d28ce1608b0a8e87309c3a14a1b85f2279e014834e9253354451148cb90d218b4234806890d318c4134862c90cf0e5c3a748499196240c49b8a1a904f11d434d440f8eca103a3f3c207045d027e30b809e85130a241a647b18e3e1c743418d128f0f034408b472f886210bc23580ea8ccf152c49485448b4f1cdc23b8c3e8abb17745768aba896f00ec01e82f481e31bec027871501e21bbc3af83970e9e12dc2ae40f181e22cdc0788ae1019a1bec02789b113762b844dc89b511ee24ac19686090cfa2ecc445888310aa29c460b8b0f0a8e09cc2d485a70f0103c637d804f0e2a199c078440f8e5e08aa078c0f10f6234dc2078d330f121e1c2b1871b110629c45c88dfc8f631bec0278765164a08ac50e82650f611e1e07880f59bf22772078c6fb009e03d459c81ed03ea0c74159836505c21c5407884e702d91d4e2b185a30e8628845cc40f58df6013c38a80f50ccf1bbc3af83971baa1d3c2aecb8d0b821b04188809a81eb2b8437d804f081e03d440f865912cd103e4e589df13ba35f43c340f595c21bec02780f513a20ae457086fb009e1c54379839106222acc17880f3081e16642cb8d9d04f6134443482030ea5103e2ae8aba81eb03d44c589e50cfa158c38d84e7111225845d38b5a81eb12e435185a30e7e225c44a8ba70d722a640ef81c30a02103c4518ab10b4612e430f898914b20aa407a8666896f1c5425b4789904e269a3bec5c31bb91c1e03280630d351b465ca871500d20524078469785662e545f982e103ea038c03445178f0627e41e785168ad312fc1248bea898b1e2412240f596b62aac07a84c48a2f0aa400444c58ac2002225bc5c307561d3a1c2c1a90bb109d65d08384819f290c48240bf8a321c1a027c0cf13b6182406780bf13c626dc4ed89a9009e261c68c89cd13d609d4386837b161e225c44a86b910a2070c07982b1060a253416f83d703e607d40308a1d0dba1cdc6b086791bd509d64d484b913b627842b183050c7a07fe44a8abc817f033c027898713b626dc30480be83fb158c53b8a990a2e289a0dec1f30c620f5c3b983fd10cd02fe4d489cd13d635344f085630e2212e437b839d05622c0418282f101e618f441285050b3217846f083d7051e08540f980bf008a2df2067c04f037a1664067869703fa0c740ff89cb134e26d46b489dd11aa277c3be8825112a070c608874283ff013c30480ce83fb033c3048984819f06f406789b5130a09d44ee81ff13be1b4470640cf83fa09d442480cf131e266c4ce86d11b05033e13a8849037a166406789cf13ca381c39f88970d7212dc0798aa90ca2275c32c8c950ad225d2067c1bd04ea16644f384c50fce1b443798e0b019d1f9e2628275037a16646998dfd161e34dc3f349e7937603345c34849837a07fe38885c10b8607fa13acae1109107fe3af86ef063a0e7427281ff1af107f60de859912f225f44c081fd13161aa439f8897112a226c54c88430f661ae45d3897b131209d42b18b2083fb06f44be897b130212e437787110b82170c3af8b2700821d3436089e714662cbc5a281fc946725ec4c488650ac62ed24f3c2a513cd27b622c80088fcb1f9444b463d94ee2a6431e8816922b0af4083478f83e62df20ffc28f0e99013e4f6804f1352276c4cc81ff0c1226dc4ed85b913c612e42cc878e83ff013c4ed860917f2013e0f189ed009e1a5c30489b5134e265c16189dd03fe385c6158e2283ff27744d389b50dde1d7c0ff8e228d2f2b8452b404f93da013c4e589a7136a265c25c869713be323444a8b908d2f1d7c4da89a7132e272c34b8cb5122a277457089d2922b197c1958970809f27b42cc82c31a5a013c4dd86a90e7e225454c8ded13722b8459b404f9a5a166448a8a3315720ca4027876519ad013e4c9899d0d5212e44cd8d751b062e3c0278ac2957326744a787b3132612e46ba8cf4946724546968599058628cc57087650de62a8c7084a33897228cc65a878f13a128ce7038e04922b34b42cc898d135a1aa439f8895153224545708826922b338c4d5490d96b61e1657f871a8d2f1d7c2e185c10e221bbc2cc82c30d2e2cbc48a81fd0d862da20fecb2515c21d7c38886ef073e1d3414283c9078e0c9c540837d00b207f4234890d0a9228cc55c4697854e1d7c3778697136226e4066801d12a60d5c1cf80d1179604f43a68889034a0a143f08ba307911a5e153875f0dde12e43c28de50e9a1b0440b8825199e0c4434b478589720a9c1ab88170dae20943c28ccf01e632d44ab85af02261ffc4b64b4583720ca428f8b449a5b1d7c57d4cf596b2) (ReplayFast.packedGroup 6 0x1c4437a8c930d7603ac09e83ab029e152c33383e511e2365c62181af024e09641e0413d8e4a29040098b45085502de2658711005615140a4854117160fb46b18dda80572cc42658711016e06a4015813d180615e40fa8d531a862fda09ec4071662132c388829c80572cc40d4853313322fa413689cd1216234c05b85990996261c015854d180615ec12389e10842257438281a702791086203851509ee036c5fb886880572cc420385c109961c4445a8d61086a00ac00c844908d2228419889e11a8a276c33e888b10aa2412015c7110b823534015429d9b7a2fdc6a941a9816e170c2e084cb0e2210846018579035207d46a98d430c262b84113c6570fd906a62108c03048e15ec2a680b7080e170c2e085990a66089c55286d1002209b41cf829d03521bf417d83c100b232ba0d4c87510fa2a644218bb311ae243c4e781a912bd1b462e185c10da221ac0208845105a19f418088848da3101c5708868844f10842bc80b7080e132c28a84f701b6089c57088e4844f170c2e08b8d0026089a299c421074e14ca210c0b7080e132c4f88515084236f440e46618c260172210c0b7080e22d426589f10a2a170438883f50a922474330866d084223d4368802b01661e8a015c4cb080e27c428a83ed00561c1c58146d1816e1c442658407116a27c428a83f50a9223d42e185c107521b4416080b3157e17a2368c407116a132c4f8851507ea1b446d848f58b8617045c680110da21122336c6f5177519866a680b6835317542ec81a78352069c33640b7966202dc4ea8be90cbe25cc4f584bd875a1af437a82090c8e1ba45f140b78b86170405d8b31016e1af44f540b7816e15ec2e0854d0b862cc4330801113d61bd469b83ad057a084c17882fb061a12f2330c5c30b8202ec59889eb0dea1e6450a44bd8dfa21d454c871b0cc102de2e185c1016e02ee32e8832816f1c4405b88f51b7a12f405d8b0091eb132c05b8c0d103b23d4580442187ca24220e9c45d08ae175205bc1d31662132c388881d016e063c27a8421096e27aa565c6f519ed02de00c801709961c4445a80b701662b2c30e8b6c95971bd45cd4a338cba260a40ec1d31662132c388881d07f6063c04284f50842073c4f5481d8b821b4407581d309961c4427988b50a2a358447a844907ca1e8e3ff8b7a8da3019420183ec83a7170c2e085690b86170438883a903a60acc3d18b9517d60d1c11f86d08f472cc426582b3080636f44f5805d0f33186430d808483a7074c327cb3113d50fb626584f3159622d20e9c3a90b86170438886f50f320fb40e9844918861e8a0e9c067103a074c04282c102a228cc144853f850e30021f6c4cb07f6106430c864f07da0a1c29f47a38f462fac0424a31899615141fa88b48987182c26145698dee15a245ec30905e5201638884cb0af6150454981491462376c1d388051ac60fd445e4a5394a6380a518c34314621cda5fcc2b918021cf25f5c2bf0026090c69a834697cf0c7c3b948a18eb622825ddc613164a2fd4316870711952ed630c861b010514ae1cf852a8b771bd430c85ba975f1c4439286f51bb60e9c15c86bb1b5615a204fc4cb0c26027c31688690dda2ba451182c100790e4e265839317432e841fd8039007e1cba5d0c4cb09e615e411380eb083210a20c5cb670892199c032818a86db0acc6a3836d04b60d32476c3e511d92e6e1d68d5c8a670ae42994a29857628a25c6c5c10b8600525a2c011002a00e21f5c51314e900ae26584f91ac200ac1f58df6966f0e7c6244b318dde1d7c52e464d8dde0e74188864c947b082c18a8cea91f32c941f28b268fa332fc44947cf8cf218b469b428d95fe1bc438a828d0fa2170c3e747d1851a1c5457f86f10ebe0e5c3e78c490b8215a2191c3230fa11c961d4852a8b771aec20e8644896f084c283428d95fe0a3430d86190dd21c54378839106222f1425b8151098914f604480830582131218bcbbb0e7d0a36146853d03462bfc2dd808901161b1437882bf062d103e1c8840e8a7f14fc2228d968a7b0a3438a8aff0de21eec392884f159e23e4375853c91f32bfc38a8ba115fe1bc414687bb166116ee2dd8a3d051a2bfc3788b8711f22bfc38a8a3d051a1bc4392814f034610645f384c5898a0d3a2ddcaff0de228f414685bb1663213c5938725159e28cc5984adb850a0a043234acf850e0a2c3234a3d95fe1bc414687bb89421eea504c08501061b146024879935a33c44dd428d851a2bfc236c76904410e5635189d887271c540a8839317150a361468715072a1b9c57f861b0c32021c0a8854b092e126c48e8613171612d4283820b17090e561ca8aff0de20a3410882f688cf10741f64395851a1c5469d827a851b1c54236828d0dce28f459b81510727119c43c428d851a2bfc378839507261c92427cb270ace28d4323446d95fe11b4309861b0c322cdc2bf84b516890a4614886c488db2bfc1468c4d0de211b45d784d11b1911b626982c1159d00f601e803f0c950a3638a8aff081e2e6c51e86f1109e0a3456d8a0905ee006c25a8c2d040a310c2368b3988362e12504ca3d15fe1bc469d8d8d123210745044adb811a24e437882f7104e18bc31681c708e2091456d4a3d95fe1b9c30c861b0c262ce2146c40f173628f415f828d15fd28f657f840f17361bc46c686f108322e1a427c71515fe))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa74388808f0dea00ac1c980d70a4626e44e7839d0bc2378435d886b02fe0cfc4cd8497131212f618282b119b60ea41788521008e190c3974497921e235c4a18d170c3e125c18082ff12be10444ba4497854e12e437e889d10ea183c3088a7715be1fac25e80ab0ac2050c06584e3059e0d4c66c433f873a1bd438882b9029e125c26282111801050e3b7877516d61f0411b835302860cfa25ec6fd10ea29dc055887d1086337c5ce876f0f8a27b41dd429d8e22023c37a802b0726035c4d5839d1bc21aec647829d12f60c141588cdb07520bc43d380470c862f8448c892508590a76015867d053a2634403865d06020bfc4d289510822259a067c67d019d12de30d8892892f1c440a783ab0691119637482bb057a282a210c1f3063e0b7a1d4c2b10751104637a88c304160fb467c8a4087db082c68243a9820622f20c3c0370066061c47b426d8c36081417b420d91d231d44b940d78056083406b8afe841b09b410689b684db09b401585230726035c10689db039f27844d489cd127e242c0e7878d114619f42d085a511161dec42a880f10122412106c7110056023c1c980d7075227cc32b8089011a08344448ad30dfa198c17d89711bce1b041428229045e07cc022898507bf2d5c4ad43a981ae27aa1cfc65713950e4e0478b2a852724745a540d7811e1c44295408f8b8617040478013171a004401f829300562bfc377839310662cd432f80d68727184c5934293811e17042e18013171a004401f803900560e746bc830f0a421cba0f2c011002600fc25f865d14aa20ca0efc0331121062e32b89968217158c25c887510e621f45698a77091a210c6058b9909b2333c0ef85d50bb211f4149408f80561c440478aff0ebe2cda047c5990056148c047810b13b6013c0c581cf93c226a44db89cd0f1a19f4451888911161ae442a84d9120a19442088a428217042c0478c5e8217023c2cc81cf03ca195c33189cb13ba35a44b888a3111222345d386b915a6210c5cc8ccf0dfa1764062810b01e60bec0d28c3112b508364e588a313b907960478c3483171d6c1cf836b031631720e7c02b13e5023e37a86bd011e26dc32e89b30cc634141048968811f1dfc37a85c30b8216641c9808f139a278433e85630e36222435c84bd12e6197c4ea861303ca2c9a047c3930d7a1bd41cf83a90dfa0bec10681cf1466328463a829f0412023a1d4c6bd0b3221cc24684d9081a12da1c9c02b0d7a1bd44d4865d039e269216ec65d13490a7640f866312cd0a4e0c1810b098d09d637b8b4e841f2ecc4dc420d8d7a1bd42e185c10e22198c32e820d12de0eb466d420d8c2634141078b271a72106468441cf842634120cdc9c90cbe25b20c5ca1d0a6a28b2039c0731345054e1058c32829b091439e409f8dee0eb410682bb05f1023e114808f0525017e02c8bf08057132c388802b0ae216e4286854100be2fd42588d2e80bf1224015cb31029a101c015809f00be27ac38884cb0dea37841588d630dda15042be818a829b017c04f802b09961c446d3814d02a61bdc15886ed0c9e062e3888de10dee132c29586bb0c3218fc333818b05f2066c6ad41539b4e132c3888153039e1b6c4658869180615020e7cda709961c442e481cf180615e40fa88690c6a185402c8a52839f132c3888545027a2d220a9c6f50cda184c2e48bcf11c200f20a6c05f013e00ac26587110af62a4c6fa814d0dee04f20a6c711099615ec6de8df50dea2ed41588cf680bf017c203809f0056132c388814d0dee378413a87d91ac624f20a6c1530afa017c20183fb013e00ac26587110a56378435d82dd0cce062c6a4814d10e2380a0a9c05f0056132c38885411ac6378202fc02b0e22054c05b85791806027c0d488690c2e132c30a86e90db637844538b67073a0be4314805e8353184c4344153966227ac015871109960a742a581a90af2073c0a98e151bc1073e00d8449114e125c0e7415380561c44265829d0a96247437a809f035215e42be8dc502a6186420c86ed15162e8428a8b7a853b1c44015852b053a053400886bb1bc10a760d4853900561bd404f84cb0e2224f45da86ed179e33fa0d4c02b0e2202da09ec7d903361d5205dc325156902de2658d0b1461027e01580b70176101c6d3813d013d069e0f68b6e827b15ec0f08370817702dc0158b310176275414e813d13d502ee05b802b166202ec0d484ed034e27aa0d4c403172a0acc265871107be06a4232429d899615ec60688048353090435b40bb966200ac05b89eb0566132c38886f50e4a017430d86190352324c3be86bb017506a6265857b06e215046de84691b8902de0158711016e101c0d4857b013f027c20384cb0e221bdc6f082b9074e1bb458586c30b2e2b8204fc4070e221bd404f41a9899615145c5814907d904f659889e109961c4437a872519261a7c35d848b029e15142a5854d086a2ecc51c8a3a816f02dc601802b09961c4409e83fb09da069c37b82b9074e1bb43a7861d03a209045fc41a789961c4437a87251926358c35d854b1b520e4a09ec0b70af2300c01584cb0e2204f40d386f71bc20ae41d382750fb21bb4621810716ca1cf417c8629048208520d3c02b175d04f605b802b09961c4428a84f7027a069c6f086c3093e125421441a780561c441d486f71bc20ae4147811a827b14542bc8c030996) (ReplayFast.packedGroup 6 0x285410686e9093d17be3b08b368bd7096415145d38a1a27c22e5c4bb128117265248a5b14c1171e1d683af02a600421bac70f06e607842c583750e69170e18e87690e1117066738407037e29745c084330bde01dc27d86e7155d16e623887a48657245c48d832b127d16be1d78010898f305407644bf8a262b92245c1c9185d0926249872e807f29c43f788b0803b1a24614401180720044430401583a6137a009c1dd098e1762008c01d0916004c00a8011007e12fc32e865710661fb4113c6130dea192a01cc01d09161cec0098015002200fc25f86c50a0e089a00ec039003a2bc42d7404194c216ac50f4039803a14642d7401d80260054008803f097e173c1de801d0dde00e43f6864b0dc237ea01cc01d049212fc31b88cd0c9900760098011002a218450487ed0d5221840088013002a282400e85a30e7e225c5d38249097e294402085cf00260054008803f0072139c39788450a2621b457f87a1105516861ce82ee8b2f11ac371821a88d714342c289f085d70bac37e417d82fa16521a5c46b08e217e21a2c34b0dca0d122b4c9ad0ac627922a8c2b10ee51396158831d09ca2a3c108852a88bf07cc31580470865112621d86b10ce10596266840109f2016431940d5925e00ac4a34005953229dc25d89010e36137c12a816508be2dac3bc80570f56200c00280d5059215442244005800a02a4310444994ee1e0c224876e8acf1c4c43345558c362ed43cc8087180914d659e89e48a6726c44dc8553135d14ae44980b30fa112f60f28c810a8a152424c83e4895323740158119895204644cf44a98232308224fc20716b9125e6b2806888cb07d403442d5880e144c03b84fb0dce031431881d505a90e162aa838488c705644e289cf0a9e26aa1b9c70f0e661cc41b98af688930aa430888168863103445244118de637a21fccb2508910f960d083bc876308bc11682a103f50ea63098af511860e6c51a432588320ff4216413380d2078460e40ff81fe333409942ed935626e44e2854f14fd08061fc8015082e12f2099c3250752080409980d908c60bb2099c41102650c9607f832501c606cc61843a981fe0c9417682b1073618a43b942ed87ca04ca100c0ff04021ffc0084201864a04cc28a851f01fe27ac0f985d30ffe348c1d88d78826703fc0228b1d05da1cbc07f80bb008a0c9409980d905da06bc10083a9007d0bb623282ed008a106c21884ad00d207bc15085d288cb2aa407f8045064a04cc06c89eb08c72ae41588be68403079c1008012877b171c01585ca87531ffc00a435b88ea1642176c32501c606cc62942eb8c46333a14fc119077a138208cc4bb097226ba07fc10301fe0c94022811907520a7c124841702020d6a14fc325008a0a7a08cc0ff064a011406c80e302320bb46b582eb085e105c124829f853e1f9a176c01b06b50bae6b583f918fa01a415082ea823b378c03440ff864a011428f851b023a14542328aeb093e0bb4045852b06a20dec07f8c7c85db0114192846508c6047417682490836125c63e8b4705ce088c32586e91a95125e2328045095213b2231c209053e08ba07fc0f301fe020c660841908c6134424b452b823a11941768325008a2bac09082e70776092407f819f010633041e084190446192a276c41b097b12b421644a988ca0c940228aeb07f236d224fcd4f080a1d4224bc49713ae19744f04497892e222435c849f0cba270c4db8a451399127e4df89c9148a26ca24bc1590e3d119608e8411963e0f9628f89ea877b05642a789c485d708bc17583c087770234044829f045e159c1e043a9864a01146298431085e06cc235839398fa341c034435b8076079c101822c85db0c9402286db0dba1b7c6eb82e31a96079c176822f053e0ee409681030492040401d841708c50bb6192804506b60bb4096435b864a1b7c6eb86db0ee60ef419586f913d50cfe20c89fe853b1b8c37082778832118a0f2c6e50dc2073e60c820b115906fe2898bbe831f12ec4e34143862a2d7c57f412b864209da091c70d031d035e132826b078d033e0fa862e805700ac2dc8df281571bdc433408f8d1622ba015c02b0e22023c6fd40798cba2652027c1bf1b6e0d6a015c02b01ae023c3888393015627344d489b713c2158c03c804f133218dc37a878d07de378435d848b0286261c70f895d17fa0c3c37482bb19e617ac105865f1042275203cc0ab072600ac291812313b627844db89a9139a1e340e788a300f2222c42a8651019d048e388808f072e035c37a87550e9e1aec19f40ab80560e4c06b808f0e2202ac37b839d0eaa1b0c24f84950cae317c4f984b913ba36244f583ef085210b423285210256048c17940ab81ae023c38885e11bc21aec19f8497053a1bd41d485630cba07940a18bb3015622244be89b315a632841f2896882871c446f086bb073a1bd401584bc815712e40bf85630cba148c5d98889110622345d386b915a61fa44218aa11732061c37e866308220f944b28963058e18e40558ba70f062f6c669861102861dbc25487c507750f961ce871117c6082c46186eb19fe23341f28b6688232654519820d1c3e28144ac43a981ae023c38885e1067e0e7437a802b0b5e104418283a90f4e2f8432e89c8882319f44c98dc7130219741ab8807139203f417f8957082225b219fc33f0ad1079600a81e4892f)) (q (ReplayFast.packedGroup 6 0x152e06288c88a77139c3c2887885070f2c14183c489a715a44e844d18ac62d6203dc99d135a25844bb898b05fa034403d44bf8cb206f44b944bd87ae037417043b989722b72160c4b90eda1bf215fc2bf05810d2e0db88d885031b54270422387221c3c1b5822b084a1cca059c4bd18fa0ddc37b82f116020ee41408c890b7e16f466d868f04460ce41a586e10dc61f643608df101660b8a25ec6f705e20f0c14082df044632e2212c475078a0f0c0bb826500d10ed61bd803d0e650e4e3858bd908ea1cca19fc6db0dd20bd40e8806085070a0c65c410b90e6042c53886ac859b095464842b78e16039c5ec831b18f22e2457e416382c605a42ec426d960a0b32114c379078108160d1884e83f7217c0424143810a144c40e40ed8dd22f943cc4085810a147c0a1408583c6081419380ed09a6005c0428aff0246082c15e8cef045200a40fd8939097908161938aff040a0ed413686e9183109b60768aff057a28f2102cc5b15fd03b60768aff0f321bc419f40ed95fe1e64378802b010609b410286470d8a0a44044810710e1021657f86f1005620ac19082b70f3202143dd8b87084a10645758082810b0adc076802b15fe0c8429d85431992021426881e50a9503b657f86f1005612fc1c9806501da021229dc2b715fe1bc4015816d010a0e4c0158aff056e05b404284d110661e6409188450a7624645e740858de202142aa8082908b2bfc19084d103ca1502419caff105f146441543938056111425f42b7856e005c1c98aff105e2a1c0598ccc905f2bfc3788b97105b0ecc66d43938642019c0f78393056e31f4690439380c6019c0768392832b0f2c1e18195154920ae3788a74903b0c545af412382462c5c57f48098ec608823ccc6190c36020a2aac32113f512fe25f88ed0aaa0fe225fc49b0d8a229c044879911f1048e40484bf0246330a404c57b17450a261a6828904891fb637586e7147910ee21d8c3c8b13162454046ef937613044e341058f42254a061c0c3010500ee082803a831f063c4d645b98b721cc2355c7130dde1d7c5e3444f8b5e1d3a0b5c4010c65040622782fb12c60c044a5816b00561fb400089650572195c4b886f9178a2ff464282f100220404108882f0cba282c4b7416b92c61fb40b586e9057a0aec45c865d12de0ff4410416b92da25ac4b4859b12c61fb4355883f101225d4407800112ca0dac0b5480f8eb61bdc3858b2b17fa06963d2874c82d725ac2cd886f04b206940b585d9018202d42a6854f17be259a404c889107e154c2ec871f179606941a8825912c91aae35c8a450cae03cc4b886f905e5113e22786f90c0d113e4b182fb06021aac3b389750ec225dc00189650fda252c15c8969036e09641a8844f06ce0da45fe8c8505e2040440481551636220c5388b0f0b3224a404182110c0d20261a781cd050e1312227c71512d6113c007425985720f04404806304b20d141a386d90e2a2ff4642810102a9202615c82a3191209fc17886d9068d1aae4a581b712c61fb41e483c50fda098c1518837191220244bb86f70d561d32404c7ed0006259415c8bc50c0d1fb61ce839112ee000c4b245bd8dee17845ea87ec850b1bdc1ce870b16562f543a685bd050a00422fec1b70a3617f2403c37b100b1d9c39c435b8e6a0d6c399470587061c123f6c5bd00211fae4be8c6f0b4600ac4c547e58fca2e423f3cb710a511f4630b81f68f8b0ad415b80828f83038c18482e081bb037404140cf8d26033a2dfc5bd0b7d1eae18e83328f4f1c2c10d47a589420ef23d1c46505bd1df63b48a948ef70f141e58283054516fe2df801085830b040414773802e211c62a8b2c8c4f189c38d475d861a2aca397ca0d19011c963548acc8e231bcc551470989421f641de4705982a1cca06fc0df01051b461b58b748d87184c599862f08e62e7a0dcc17503711ade2a9862718511ac626784cd13fa020a0f4c40703d119b62c38cc48ccf133c266808303da093a263c6a312c1119e309846683f309a40fc44678f762c9a05cc6eb0171021e38d89e4807b03fc18c803d056e021c59442f78c8e0bdc362403d88ce0dec18c803d10fe2a9c5848475182a0e4a01ec467007a33241bd831916121b843728aa70ee6131a321c4d309a2020a233c6f908ce1d6c1bd803d0632190c33386130ee5199e3a883fd0109190e60a8e0f0d31119e3ad847308d2125c32186e90dd6119c042464380ca00f418c8b2901da021e0598cee810b1ba415a82b71b1900f618c803d041211cc23484750c86021c1bd808505bd193e3b28a948c9b19744df4087807a082423980868c87038426784f8892f1be46728cda810b079c0418619099a2f3a041c0830109082618c8bcd18fa125a043c7510d2900f636f82b7056a1ba401e86eb06320fec3a882090d3209a404342098dd61ba42348bce810f1a641508229041210645e78645164a1b14015844a810b021c0428010817706dc28d80ba8c4326a42ac89c28c3b1d9c54083c4875f278418b89e282a7054c31086f70c3a0e745478b2d020a340a0a9c6f70c421874596879b057a054c1d7810506220bca31fc9bf0cbe25aa311c9d70cbe25d2310c61d0c32155430981530dc20e7437b875f0e99054e106820b02a62a74008461d8dee02340448b3f075a28541de86e10c261d343ae86f70b7a16fc00889eb0d7a) (ReplayFast.packedGroup 6 0x10043e2416585c6059417344f1880e144c219842f092203aa15fc2bf0cc10e061588d5882cb1ba40b287c485cb2bf41c082e488cf185c23342e58b1e2bf40f081f509e20b94374816b0f8913c657e81f50b1e0784278863303d6119a0b3c59b02ce291216cc0670d220b622fdc713069d17e61a88357068e04c22fbc0c10dfd0dde3a582750b7d0cd638982b913ce17a212ac1b1078a0f241bb82a2843304c439d8218800b156400241638b36154c43a887310fa2a6424688430e3e09543fe84c10a0a058c2ec8bdb102e14a40c180ad16d60cd467e45938b261bf22fac6870d0621220aec5b502b917461cc839b002116f61588dbe8b5b16b40cc80168b5b35dc0cc8018897f1b6c652445f8ec22d42169c8ad05e107f60c281ac8263078c696899d097e1ecc4cd845f026224d438d888d10862224273894f131a264c169898e82631ecc0988d2d133904c64cd84e7129e04c430984bf131a117c49188ef03c6264c4c78d2703fa168c5618825107a2bcc3568bef03ba1e022d4c6f1161916562878a968ad30c2c15886f104220bc4528819f833e041a2a5c5130e01117e22f898d097f31fc09841f7838e07da22fc4d7097e173c2a7845f1ae912fe0f18992891316cc55b413199d2263457f8991091215642a7899b0262264a24acb5b14421c92244c1e3062233a44c684e7129e264c57f8991132e23544ce898f18ca174439240eb880e2e940758b030c6a019c3e8447b8aa22c7c1eb84678c2a020a22fc123132111263b2847a885b166c2ac807f0039109e28c8d7e87f306dc18783c88743082c37c82bd05f10cee3e282e4858324440f68154853b084401d42798dfa21d454c856b11be0b020bec5a9030a17620a9c3a917c5001653b8005119105162df874e8193186430d8d6a807300e44f1870b13c219f401589c30ad2234c485893f136e130413c86210e362224445888310aa03244ed86a10c1211244828aed0f3a28dc21e823b04720abc2d68a06819300e44f1870b13c209e401589c30ad2032401c89e30e16278433e82790056188438d88830fde1fa444487e11352191c4e189b7098215a4469890b127e1b643728973028a261c70f835712ba054c5a685290a4e0cec09f813b087a10e41c38c8b05f62ff41798bc51932340a0a9c02b138616642cd89cd0ec2146c0db85f70bf612cc258859502fa0e840318339106e0f1a0a2c03913c61c2c4f08279005618844d48647138626dc26086e1028a102c1f785c510d2209c0a941458c8e00e44f1870b0db22eec13e82790ad21b9418d83d70d8607d464184050b8a209c0a2427d8dc61b841fe8bce828b0c6c31b870b13c219f401586210e36223442188830fde222c42a8889174e26a44e189b70982234c485893f0146152c5538c7d08de09f44e6859b1292051435b8b4d0d960f54308867284fb1d842fe41538072278c38589e104f200ac31089a90c8e270c4db84c10dc2011c20583ef10d218c434d846f08be10b4290876102a61d2452081b10bf109e613e827913b509f6323803913c600ac4e189b709821c2c4f0867d0ad20cb4469890b127e1b8c37086a10cb218244b988e5080e143431889cd18c607cc2cd8a371106351213cc647136e00e44f1870b0056270c2b4832d0db21b8c3708bbb0b7a23942038b031a1a14544348631179e1a6c41389cd008e11bc27c842d081a05146a281ed010505162cd84c116a903264d481e505f60c4c183895d090e261a01cc6470e7605144b9865913b6032401c86e1019e04cc1c180650dca0c14695894d07ae05d406e828307fa1c9c2e241bd83ea1014641403993c21cec0a289730cb2276c13e80c9135215a419686d90e2e2eec2b486a30cfa0cb436c86e50dc20c1401c82f5151e084c1c38ce507361e6c3a087f7094222542a68543153234c46688b1a80731b9418286c303ea1cec36c80f3136e1f944e68d511ae606f420d803919ca2f120decd730db21b843228b8708ce12542a1834b005103260648568828b09f44d485bd0dc2051418381bc828b276c30486a90ad20cb4469890b127e261c153814513c2351433e83571112222c4418bd10f3a2154538823b04f224145878bbd090a0a520a2c70d138612ec3db8c9a818700ec0a280c284fb1cec2b4832d0db21b9437186e1136e0a742cc8d190b5614344e188e504fa12242b889eb041a100c1fd83f90bea35042a18209084e35cc58e83f4853b1cec37186e1161e225c44a86b90c8e23942038b030a2a21a43188ae909f21b140f981ed01d20b6c023808300d212fc14e89da8d8b2a642b4832d130e3514153870d13861304280840d14c6321c46189da8c8f27ac10685bd861a07922b4c9990ad216f437186e111ca27bc53d820c8b7b266438a89c30e26278c4db800f112a1c3c4f08a990cfa270c2868c29139915a64cc871513861c4c4f1870f13c218845d9888314e2003c4db453d8eae1c2c3f9429f89ae0a7a048c5a3012112fe32b84be827b067409e44498c121122267c14b0a79133615887c08903133424042bd951603820aac4cd0579038615d8154810703840414145828a020a0a5c14b0105036e06d808281b30364041415182a2020a060c0c101050af62678082816b02d40414155857a020a05ec0bd0105028e0518082803300640aa4017802e0552083c017020d15560d587cd1005))) (q (q (ReplayFast.packedGroup 6 0xa4e2a88293163d09d60f9842c849f1a4440341c98126246c32e8657126e0e8c49d41c589de079c0aa412381c20fec13a410f9266168c2ae40ef857230e204bc6f7056203ba049c06b00da012c0378049009a024c32c88388127043c10b84e7008e024c32f893708da13c404b40938562012c026806b00da01bc024824f042e024c0878097924e24ac04b8095013204ac03d873b0056109c06a89330a9e166c2eb883f10822e9c3df8d0f07de1f7c2e240939256024c30980970132101c19888690cf22ba4331893f00f6152c13882e90a2601dc17d84fb0dc6132c0aa86cf05b624bc0e4885d10b2247c3f08a7105aa2b344a387570e8e17e44a140938126043e331893e8127024c4a1810f101224ca087c0931286048c497810f10c6210c495859b192d024e049804b00de0134036804900d60714127c65f1091071648f851d12660c8c0e2824f124d147619186f1012e026403d86cf10ba2e9c32f8937166614742ca83ef122e249c555892a87e3147449941c58ac607145ed432380de01b4035804d009219e41f885f48127198c49f8b790cc624fc049810f80f61672049c323122e0314331893f0de2024c04a885d0f72045c08782fb01e60b7c54783b318e1167604b80990d9e19e433d83f1126d0c8e3318323127d161e1a88b1a890f24cc4a384871ad914f63788a94853709bc14d453b8562301a29ac2a100d1145e034858715a913963b1870289a700ec00844a7934a15644df44a59216234c50342058f76081224eca9906ae1c6438f81e308c5121e2d1892a831f101c28684f709f61b9c2a6818f0c65120e01588fa87a70f4c29384d908a20f6c241847987ee11e420a446f83e23382224c4a70b3a1752216c37b08470ac469443eb87d619744f143eb93b2278c32b866313be25dc1d1c2bd02a50d6e32b89de853b18b4434869a85270f5c30a80d884cf03a40f040a78ef21e443e1877507a2029a107c6f9178a366a06dc0db09ed06ae133817900d103360f180cc83371c141ad4161811232e2066c02f025606ac18e81610de2139c1588a95008e083c1468131019a16642b484e51a7e14ac2e883b302da294420d82df12420a4c49c8542819b00bc351829d112a188c4288a991a6e1a8c57187b10e360d440668d59147e0314197819b0cbe1d4c4b3429d8e7e00ba107c02f025634dc3518c6508c62ee4311416195fe05820d5c31d0c9e1d94337416198ca34dc2318bc301e904ae01787b302c20c741eb81ab023204ac14e846318ca2c3c44b88950d722a6437982b100c203cc282820e853b14642e1412b82c21ecc09541ab82c21ecc57f812b85620c7436181f5035604ac2e24161853a2bfc146816102610a763d984e7008e00bc14e87b315f61da4231802f044331945db41ab863a0f5c20283fd18fa06ac034416180020584110429d938a26e40078897174e1ae46ef8d671876118c1f78a10852f12cc202843283f7291c4cf41bf9136210c44b86b9174e2e745588a790a2d06ae06e838082cb039c0b241a3818a0e020c7c6790e4505863b48000810f0d1c1d283a3002100be3d981e302c225dc42f816112ee021c4c5802f11122e9c26986f31bd221e20b0c0871316197c4ec80bf09a6279433e853a817f06fc02d81aa810f021c4bb83410de6382c05f85130b8206aa05fc6f31c162584017888d108622244d680bf15fe2c5428c89bb13a21ecc2698c65164102fe04386f3005e223442188890d722e9c05f818f13761eac3be89e50a6a27446328d1b07de1bfa05fc30b0de6184c24e8123010e00bc4448ba7017e346c1f785c510d204ae34d846f0539021e3798321010e0584562812b0c262bfa0b0c6f314ea14643d989e50cfa271c043802f1106251c46d891300f614d454681310dde319451b85ff0255021e0fd89c713b21bcc4dd8a7507d61ecc6f48519135a27944b0842d13a100be04389ad005e021c4d681a302c206ae673831d064e011c2784161810e05844f289d113b200744e381fb1c25068e04382971359058622489ac810f078c3d989d11146279203dc1e30d6e1a8c34f807b1376021c0d189b8810f01ec35189bb0d6e1a7c01589af0de21aac3af86610262152c381897d133e139c17d848712a501ee35b869f00f6082c15e8be30a0e106c2e8407b8a7a19f403d8d2d16d101ee35186b70a7a1c6434f86a70d4a31fc2548d2d1226251c2698087135a2224446840b174e1ae442183ef17320314365828d0dfe16943c987c9053a12942ef81610356042403d82b10ad22c545e984230c750a7618886f1170a2ce420c85d101c22f1417882f3053a004237fc3110de217542528b851672103420c85d10a06038464f46cb8d3e1bfc36589488dff271c355875f0cc204c42a58cd512fe05644d08e1f12a90ba637882e91a0914f6696853c8d8b171c66d453d8d461adc3788a6913c91276015812313c9027626c809d10490ba62898b63080e05540e38b3283471bc440d853d0eae0eb40d1870300220ba424e85068d6f1a8c696833c8d0718244a04661863a2352323c6190c36020a310c5a314fa1764364866b11122e0a300cafd00b209940ca433d8d42277a171ce0713b90a8e351860084eb1bac2794263873a1bdc18781b707f20f141318c89054620dc17886e504e9051659b814485131c4c144416582ca07d419e84f705c2) (ReplayFast.packedGroup 6 0x2aa0e7c30d057a073a10cc6e709e9070e1898db505e901ee1168261045d016e02d807b0c7d0466066821880ff03cc3f2407b8f66217c03d84630a32046403f407b80f6217c4d0407b80f610444aa407f903a270203dc07b12fe01fc4e286f30eca2e5a03fc07b12fe0c8446a807b12fe1bcc53a89af0a3226f402d89bf18ca1a2403f871a8233016c32889be80f71bcc03d89c5064e1f8a03dc07b16b626ba03dcba71112016c5a989be80b71bcc30f8afb0ebe1d943b4802f138a26f467489a108c601ec08c8a8d12fe016c4aa89af18ca2d6c0df873f14ee20f4310411995f633a43af812a80f7046457d87650ed233a423189c50ebe00bc63280cd0a620d4403d8316823304c457d87650ed233a423189a1137a27143af802f12fe2f2c24e88891106209444a8ba7135e319408c8b5b03861ab427f815d0f06077a212c8690c5a10cc5a1869a867f185c309833e877f221c53243bd8566215a0bbc08d01120ef206bc75b0e161cd4399839d0eb605dc57b80d70bca2caa0bbc75b084a11d438583bf13aa07843498177078e1bdc1868d94877f187c60a8699077e035a1c1c17b07060b82264c08109f112f63fe8824870b1324302838487772a044024239847208dc1dd449192aa166c4ab442f8b32150c6324315862a079215dc057100504be15d812e87d3101c217843309220fa41f388e4824f20340d14077880e339c03b83e709f61ac4093406f8b1e078403744a582aa13e219fc6151b6a0cfa243c6eb0eb60e742f0880f151221c215ac2b50c361bb20b2c0e7090e0592249c0e717c20c24243c8a902a9120e1bd881083d713ec27b8afd03d6055223dc619179d071637581c4824f049c023446588ca34aa1d6c3ad0b5d11b602c84f888af07cc670407d80fa1ccc2c68a80887711cc3158d2a8863185430b80d887db1be41f64427811a0c342e88ac688031ac451743a5857200441d284c487f727344db8d190b3600ac4e1438f83da0e3a009c83f00250fc605f812a8797163457e8a810d261cca13fc27f0345029e13181a28093012425240338066012405341bf806606fa002c033009200121ddc049006610ea1b0c03300921e02027c049009d077e02481de801300cc004432b8066012464e4129809200cc094431d80920d8214cc03300920a62183c03300921dda14ac03300920a5216dc0490066329a129c03304a50b360198770853f00cc3ba427f80661dba131c04900661e5a10fc0490ef1015e02480568393012450c41a380922daa0cfc03313f1066e02480330d69061e01980491699057e28d8b7a825f0bd40cf82f0821f00ac1bd870b0eb6066a06dcbff1ad503563e280d905c1026613f85ea812b1bec106401380661ab4605801281270f2c132877a80e31f1425e4035843e0032019c07111ce00cc4858035120e19741d1890280e300cc331890a806f1d841314033806600dc47b8071091a026447f809511e612e40494099806a241c378859500e212340c388f280e3078c40c8035120e23fc038802b0cc21d7c47d88eb0a9623cc3d08cd511c501c647f8035120e1bc4489807111d60c7454a8271013223ca038c8ff006a241c378809514d20124479881911ee12e406989130b4620ec4418071113e00dc4878563144e28ac2688a7d0e3e176422b82cc813323dc2d1803709b21ae444b883b0eca243c2b18a2b171e1b2453e4095806a31fc48340938a06070c04a8483122500d647b80351226024c3af80930e22196447340938cae242a037cce103e22bf201ac06f11f6130401a8033006e16ac049850a812b16ac2cd802f084e23fa037c06f0056244c01a8037012a23cc0498186812b0254485812f0ca6240a04ac63715fe132c037850f0ae219444f8890280df00ac4898035006e01bc049c829109a2b5a037c02b122623fc2d18033006e1422036c6e70c2e185406d406b8562082c66d8307199a22b406482e0809b1fac4c0404b8c5a27aa021c08b010d0086024802102be010a024c04b00920134035806d00de072449f83bb1072024c4978aff012a04bc1fd40958776024c06a892b00d601b4025806f0092013441c80950132043a049c32b0802250c49581c9127e024c48d80950132148c1f8893305b6154c2ed883f107a2e9c54c885f124e1c7c3d0829f06a2068c48f43f1839224fc28c81c9127e024c554891a8657072449f891707e224ac0e4893f0776245c2368aff125e0cac4a385ab124e10044a18093123602644a4883f174e1ae428f8045144e10c426c432b839224fc049875f065511b60e4893f0126217c48d440183921ecc49f43fb8ca221221ddc3bb0e7624ac1fd8933090e0b6c588883a87f7072449f809312360fec417891e87f7024c48d81c9127e207428c81c9127e024c48d892b07760fec4a1873b1266121c200883d070e195459789228803025404c82db18ae2bca1fdc40107f6249c049891b039224fc20086f109ca24cc1dd8095013224ac16d84b90bba20fc35c81c30a0203cc206872e8803024c48d81c9062a24fa1fdc1c904e224fa1ddc1c9127e024c48d8b35128d0cee2cc833194de1cfa191c2e509f2102420087a906750ba638587590b72171214bc1f305be1ba459187c4820706dc186851b017601146298cb702060a5c034817902f60eec00884b109260d2a16dc59b0b46035216ac30708f5)) (q (ReplayFast.packedGroup 6 0xeac4b3865f0256129a1d5cbb7005d0e664e58d87134d0e36207807f009a207a1c0c13113310dde01789e284ff10f421c827e864713e419184090c56304a194c30905621ea426687a28287185c30986db086236d41848142864b0fbc2e2416b8c2a05aa0cdc87510e62a64538819b0e7d0c761c38315857a2f8a178c09907810bbe385875b0efe1bd4577844e857f1c2c3ad83cb05231c2c3ad8cfa84ef1ab418e4269860a0ac4178426382de005a05fc19d017d093e105870b073a1d6c2d081a103490596288830902c9089e2868bc913e1021e15c8087040b08bc1a740eb861e0ae4107405b80b6270c33180ea824f19cc33a860f08a61214093843e83ef1d9c540861d078606d429a41eb97ae29b20e5c4b3150106ae37a87610bde2f540d5837683731bd43b086e5062a17bc5ea81ab8d760042042c319010906a63b38a4d090609a434e41938ece0dec21681f503e605e40da8305050505e60348af7049d05ce20b8ac0826f0c1415885d1078206e40c980890b7a0bbc37c8112823712cc2fe404f9966098c02740eb92d6195c32683a3138103a65d3879d058e2e6205bc22f068d029e4ef802b138100d637e887309fe09e4053402d806a07a4203861303522c0c5748401016e35ac1d0802d006a02dc07582bf01d20a441f640e9806a106c46140b781d6184c01688e50a2a101c01a8751160606a4574840107ea07a45998419179e2ea40748173016e0894604849b068a089c14840eb806a184c581840703522ba420081e9005a046c36c80eb0c2604dc08d86d9040a00b44728515080e00d43a88b0303522ba420083f5119604cc2a185c70e2d046e01a8613057a046a0b9c035080e2ccc20c80e9044a141a09bc035057a04dc01a86131606101c0d48ae9080207a401686d902e603ae032870701be1c340758bce82e7184c01688e50a2a101c01a8751160606a45748401018e0e8209bc613023700b409b40eb964a112a05bc17900b21002040c59918ca1c5460180b6806b184c01688e50a2a011c20381a916662c0c07480350d22078457e84f901be06ac0b981cb15961be451487730e4e2b6c1cc83c6806b020401a40e9805a3434203861316060c945e7848f174902062038b3303da00b40d4861316062ba438384f911962f3c04140358c2600b44728515080e06a4581882115d21c1c264402d8dd603a417d80810dba184c358840703522ccc33381f70c96103460788870996055437181d5160619e407580470236144c28685d105f2041c6888089005a121c3b9402d805a27844dc89c5006a273a016c27718c6261c01689988237101c30981eb084903ae04084070352184c581851515d213ea040c6dd0d62101c0d48b330cce07dc6828c0f0dd6020408d83ad052102063098b030d621b7420381a91666199c0fb84e909d6303c0aa86e3008e0204219817901d6204438342778dfa221443a835115320d1c44040e98c261be4169840703522ccc3098b03041608440fb815517c2239428a8047065203a4041827700d10ca62368aa6864f0c642a841e98c2e07a218ec87d108605f40ee836080272b4c0be801282c721d43fe8a990aa630a4639816284a720fc44488971816175438d871f04a6116c18e41a58dee06942f0402980520d12190c1b706120d941c88258862f14540b243158dbe1b941bb40e583c203940f5430b93ba272c1c68c2885db10e42ab852682fb21f4421887314e205f2171c61b0c32036425b404d83c6013214bc7ef01f109ee26c878307b601ca138c8891816060423f404d9a5a0132039c4d915620fcc4a4404d805e01340ac8072838f199439f41598ac62eda042c2970ea2101463e407380e61bcc26b8d2d025637a41d181c680e734cc4e4868909ae02140ac85a91676147c4ab8073121a2602039c9c90d12135c04281590b52147c1588c95061615a438d8889174e01cc0628381105a224a042c02b005e135c04240ab8d561d7c3798311015603bc55984a111f9071e0e38d2d13a1071e4ab89cb09ae2bfc02d85590e7632f409581c71676013424a831713020d4429841d1898216ac5394119887a10e411b827e81eb20643ee8caa810b0a34042811880ff26e40e889d704e2078c19389cf0ca2277407a89ab1a5a279415e807f190109c60e8862281eb31fc0e880f484c312ac02b881483a334b40e8822d86220e8c138812a83a334b44f289b90de6139c4af831103c62b1417189cf1a3e2bfc4d5873f00ee225c44d866b10860bb20e3c1e30de62c1c1f840778a9a118c289807682872c7c0304113838e0852088c111078903c64f089db0c121a845e840bf8e2602241d584c4809b02fc0268c65051a1bcc0a180f10e322eec2cc831102260c5410587ed07523822089c04d017e04ac0a1404d817e1bcc2cc802b0ebe159c509815918ce04c41168bb311121f84330804d06ae0a9c08988d5065207420a1c6f3028600bc3af8a950de616640a1802f0ebe159c098802b1262180c05f81591766220c2548dcf009907462488952817f074401780bf0285074670081d1166231920e8c6f318f600ac00081310e2a00ac01784cb0de61664188839104f60ae407781d104c20854143834f068e05441b38c031445098630981439a2a194468e873b18ca050c32f822c845f05bc2d6422d92da25a42d1859b005e00ac02d40ab8e26) (ReplayFast.packedGroup 6 0x137c439848d0ffa22cc4328c87130a0bbc2cc897d014a0f4a222c6fd0199058e260887502c61a1465d43a585860c04143865512bd08c61538230845f184c11742d38df2186c10882d28067166c01940b3860a02ca085c5a3021509661c88258864716141d242c185820c8a026c75b0099050e30a814286231d6c18844438a461c5a21fc5230b21005e29180168033148c00c405b8a92016a21cc54100b510ce2a2805a82a3054402d4431888e016a214c57900b510962be805a8823160402d440f8a72016a0a4c14900b5053e0a7805a87f714dc02d43f38af6016a1f8c44500b50fae2bf805a87d316dc02d43df8aee016a1edc57500b50f2e2b9805a878b15c402d43bf8886016a1dbc64300b50ebe265805a87571c3402d40738e2a016a019c54f00e5008e011803281670ac405942558112095212cc30f04b10e9e30d8772834b0e740d243a58e5a18021c9c39d101d0e3603c838086db1c3c2d3434f8a1a145a191c2e506450bb625d82ec868700b41f441c381c2070a061c0e10185057e0af8428866b0f7c05b433383160e02013c06706d90026013800882871f140a140eb8ba203aa18fc3050b790c461bd8392856f1d6c15b42eb8df22852142c75905090a4e18f829285c7318409242dd85ba044216bca3301990a2e1cf814a8513345c09542879ba20e0202ac055029509fe4f9811084d727d4066410182020532131c54300b509760ce812a805f00bc26e4243805e0fea06bc02f01ad03c601780f0845b00bc1f54049805e0122025c02f009508860178624807300bc01c4215805e0eba106c02f041908160178da283c700bc5f641cd805e1e320ddc02f13dd06860178d44833300bc6aa416f805e298a0a6c02f12e5052e01789cc827b00bc469413b805e1482098c02f0ed504ae01789e0824b00bc4db4111805e26a2066c02f130d02fe017895c816f00bc4ed40af805e2752056c02f13d5027e35681de810f31ac26080ad0ff21e7c3ea8528805700bc015805b136e13041fd89e118c6149a02ec01b074e0ae438986f700560174044808705f2027c1438213068e0d3c2fb816f0031021e02e802b0e2602341d380870516376c057876102ed02be044808d074e0ae4389802b140217a4145808680bb0ae401583a7019a1c4c05780bf00b902be26280af016d0336066805d805e083400dc3a705721c4c37b801b05f20444616873d15a20a1c623848b024a0854309805d0c660f84060412580360332088c2b9074e1bdc00d82f90e2604440e6828706861312088c6f705720e9c00d82f305f21c4c092826b0d3611cc095887104160444599412b80561c4c15c83a70dee0d3c09e819902de006406086ed0dee0ae41d3801b05e60be431483b7190a04ac19a41258dee006c3ae82b9074e1c4c1a786f700360bcc17c812b026204f4092413185720e9c37b801b05f204ac389834f10e2184c109862d00220ff40a5412b874e0ae438986f70056022c0468199042a1aec30987bb1bb504961db85e882230b5c1df40cd8dee1d7200dc3a705721c4c015801b040a0d1a00dc02b0e260ae41d3801b015e0a2c6ed8177003600ac38982b9074e02bc1458761140102be262824500c616b200dc3a705721c4c01580af0486006a057cd110331006e38982330036026e2df8d988037006c0668ddb057200ac1d3812b01360bec0dd80f3015e1bf443a88731532214424681110a662eca088c69f01e600ac02d852518d502be017802b00b6234c4db8c6307f627342608c6b104a1ae43fe8cbb0a52149c3438669102e302c057827e819b0ae401583a70256026c0d0813080370e9c15c87130dee00ac00d80cd0332073417c81310135033615c83a70dee049417c82f30276280438980cd050e0442066c13b00361bdc15c83a7024a340c0664125874e0ae4389802b029a00bc079813b1bb6166400d89e1074e0ae4389802b011a021c143823f01360bec0f182891aee16b40b889b9125a0bac09284811355078e37b82b9027628040158713074e023429f80868277006c1d382b90e2604ec0f18221098a0a2c2fd4221805616b4031816f18121cf20f1c02f13c20e9c15c86f705f21b0435d819d8cae277209dc01b074e0ae438986f7005606640e6813b05f106661a38263069d04ee15c802b074e04ac04d801b02630c3c08340bf857200ac1d3812b061a026a00dc3a705721c4c37b802b0116022400d81a10332376c6ec83a5069204ac600401b874e0ae438986f705f2006c6ed825d033a07342fd401b805e1bdc15c83a705f22784389801b099e080c43889750cb6277200dc6f705720e9c179808901161c4c00d8615017e37641fe862d188e04461db8346819b0be43ae8214815700bc4698999027e04ec13f407f8a2a0fa203ec20b0df20af430982d280ef04441e4404d8e1601f2017cd2d19d201340f1802f0de608b45348aff00ee088403f404d99d201343798a6905c50136379804d019a0ac429e806b04163002026c311066601fc02681e31346267c01780ab02621bcc4bd80010caa082c15e889516322d02171c07f009a1e220fdc655112a2e3a07bc4c103f61e7407b885304710a36015805a847319cc11c8670845f1ba417141fb89822ec4282414d898a16b4031816f029904ae38981cd185a08bc2fd40ab99d202ac146838d081e01fc017804d03f6)))) (q (q (q (ReplayFast.packedGroup 6 0x122c070807507021c3c6ab8c3f01820d3203ac32d0cf205bc0678af7077501360e383770d46043c33e812b000a02dc35f804d0962049425c867907020dcc03a854d07b6178c2d58acd112e225435c87fd0a4e10d4251840d187501d61c0860909721a0409e8679118a0dc461f80cd080a0db421a83bf0b562b3452c889505520aac3fe88510a4e14b433b855b013e1ef43e9814100ea08f2026c0b7038e0ddc3518005024a19f4095810f009a086c30486790756056c1bb85ab1ba5013605b8609038e0ddc09284b90cfe1a0433e812b000a04f42a683db0b56013456441c7821e19f409587a7000906261ed83ab055900ee309803b0549056e40380cc810f19640a6402580e605442194005882a02bc01283770cfa04ac15f802506ee1054002828d010e02dc30486810cfe056a045c4bb0a4e03e421e808a82b7052c088854f097602dc09e81250486078c2b784c31062219407c881909c2022e1fb815b0575021e20a80af004a0ddc33c867d0256171438586130eb616e201dc6130dea031c1f6820b118618b435d83dd14820eb4070803b05f1009620a8005011604440c48025019a021c05782430cf20c9409284b9173a071c40c4087829619e42a685630a9e04ac1d58a6a804b022c088873b082a19e401283810cfa021c09541c794e2071c4324025804a105414b8188855b0edc21c42a58df2082c17b4297874602ba12dc25b0db618ba12dc0730c5e1ba420c8348834718546274189800a022c08880b70c12078c44b825a82e310141fe807198fa01c4232408b81160a5a063c61717f5022e20a80af000a052c33c808b06d623141f9859f005a062405b408b882a02bc08e817107021054057873b0cf2068c1d782eb07561cdc1bd8a8106fe0ecc000840909f2022c08480c704a318a458141a3800a052c2cf8189818629620b8c381082a02bc172873b00de000208ec02d016d03ee208830881cf01741c0409f8d0219fc0d14087848604940a5837717562c3c2a681be800b1b543698415015e052c09e811d0212039c088800507020abc15380cd010e04ac34386850ac6027c0928243009a209441e8895148a03cc580817106ed027e0958111051a0ddc0a58563054e033418782af02121b54369863d04a2209441e883503ba1b540928243013e1412043c381054e033418782ad055e0444084814b027a0dec4a6842d065203140f680d5079a0b343d781250486021c1db83f107d60eac05e40878daa153c5cc8819091a1fbc6678529031203ea002c0e70222047420a814b0cf2090c0028087052d094636a86d3112e22545d38a990c7a138438f82c90199021e146837700e60494057836b0e6e15341f58329161e06fc0664005823a039c08882a50296153c002886f072604e41bb86a3088900160a580e70222153c08e8243024a042436a86d3027a04ac02e8377000a209441e8895010e333c0b8c6ad03ba05740ef40e7823a1054057867902e2039c12888c5052d094620a80af023a05c4073836b052d039e1528381054e0c3c06687ad01ce31f44548409094905c608e82a5082a02bc33c838308520944039817084a30e0412882a701990e0e08e8415015e0e0c1c082a7061e0c5c0664383870621bc14b4383848604942a686d5082a02bc09c85290ffa225414b82bf001e0dda08ec11d052f19f4095425b84862aea0b8c391085210946218db100d20d1c12d824102d6054208ec415015e19e401c811d07020a9c0668a4f06ee0c141bd82a502961cdc351854d05ca0e0c0888465144a0fac40c859f153d047605f82a502961c3c1b5839110de1cdc3998347027205c460d854d0eb60ddc3518445052e0fac08e82f0852f1c3c1b587330eb60ddc39b886f02e204e41528391068e0c1418680cd110e0a5c12081510c2a0ff431944458daa167c3f3873e883305441fd86150dd90a5e2a686d515fa01a408883eb16b2167c14b8818882b187c087432b87220d1c0778bc1078630b4665430987d601a2044c019002e0362021c0890916010a175c3ab0e661cc41f58a80828b1b9439840dd85fa02fa061c4c1024902f621c8d5f00b5022e05f851515a901363fe804d087a149a026c7fd102e03e4156832a8017002c38586f7009a022c0468308809b002c3858d3700161b8c3708679014a02f435e80110b8a0ff4202862f03da013205ec0a500161b8437186f70c8a02f41758010817b19e437b85c51a0a1064202862f042201360fa806901ba030a005c39d017a0134005410f8cf602ba026c7590289002e05e8679014a002c026810e801702f405286790eb6002a1f0c957148a254a005c613001618b2184c6bb1a0634da05ec39d017908be30d861905620c246da8c81045d02f605e86131a6d02f605284150422084c69b8be107c216fc58080bd0b760f921f0c415042234dc5f086f70eaa1aec36087cf07c200ec58044158dee09a20a2c6f502890ba630982e887a711f4260841510161ed407d87f90a5102a6016897a814b0294066839d04d606e45f1810c814b260414680a910ea029454c8c37131102a6066844500fb198c13582d705f601f44b140a590fa210c43a87fd14ee0a3438582d70c3e086c14882bf130215344bd8b2b0976166426f81d309c202942938529015210f409c800910de0ab44bc40a5851a0afc4bd84bb0522153443a8a7709c2) (ReplayFast.packedGroup 6 0x2ee6d98100808302ec1ad804101761d9c1ba82190326065432b8286832b064c351821b07561b64372876706ea0c3413f84bb018e21cc538848d032a37240fb40c78206031a0fbc87510e6321c538848d136a06562d58a6114be1d1205dc041043602ec3728153006102ee020821b0dca1d9c1ba8153017604340bcc0030237198c4b240bb8ece0dec216830503ea0a0c0da8178808302b402080798cba2762020c11b00f207e4106865d1366260c1ca83010082256407980ba828b16ac0ae8a490d5a0e1c1b08be30005046e03c807b8cba26cc1ca859280f307e41ed807905f619744c180810602082c4ac8767023601140ca807b0d3101e60fc865d0dfa21cc538898307b61be43b383950e822c3c1c38599045601e41868be303ee1a3c0a2846903110a7e25d8c4a83f308643b3837b0df225342168305056206a437081cf050606d40db8dcd17fe011c0fc852b100e0c7c2f685f1096a106c21542198b2e02b42c2850d01920832091c34112ed032609181cf19de032410c4079800601e2113cca30ce5022e2a784bb09c2173c09e8243002a022a006c54f0892137c2cd800d079e005423c41678a9e137c270859b001a29144a48167044d00562b08014853b0b4c1db4297956222fa143c99700062612130c45904c107be16f81ef15ed099e08881250972099a138c14900d1099e5f780be84cb003c4cf4025876e0092072c4070a2a039211cc13d000a1a8411c424d841a0c4c169423d8c26355a102c20509f1089e1e783d2844b0834103c6c50159081602d8cc70865056e218815a838b099c160412f8dba05540e28203025d07a6108812e8233001409e8671023219ca0e9c1110976001409e87950f3a29cc42a8831071619cc11c855b030d072e1c886d0838f052c6118376802f0ef41b28345002e01ca0d0c5590b95067640c8a77174e123441e8270832b1d9c0ca8589039617f20cac7671b821ce41508af6830716ac2ac8bb682b70fa421c414186ce0da4336401390e629c42cf8553002504d638581aa821f0dfc09940f783a617542ee83f70aca060c2aa40e1805a0bec181831712b5037e32c86570299027e1e283af0ba501be01d806f008e00b404f850d0685027e04080ce810f3474587408185860bfc080406f805a017e01d8059810e02da01dc02d080e1ac40f4803b08d601bc20080c500b22c0c4fb86310cf207840ea80df00be020405b80cd024a090c30486a105220ddc5878897112a1f8435c88510ce210d43fd82d1081a1b54280408180be07a401d806f0802016458181e101be0f340ab84070c62075433c886913ee031401680430d6211ac38c829104d62e4c37e887510e621f456f885114e22b6416888ab0da60a9c15482ab053e1fc41b1824d01020cf43394081961e02046b8405f805a010c203805913ee017c4fa807f860201d632b895a80bf00b4021803b00de1004203805913ee0fd458186790d6213cc23580b7019a04940a586090d420a444378377050e2af444b889515a62144338843500ea0eac02d4059807601bc20081e90dc2185406f8d6b03c21cc439b83b30c5100ee016804303d21ac402f803b00b2174c200822d07ea1a8c03f85ff0db61b8437486151ad6027c0678005016e04ac092814b013a154c55e8dad00b5033e11680c18dfa21cc53880b5961e195c68e409f85f6027c063887305e629c443b409f85f604ac0a5809d0aa6016c21982f30932174203fc02d0086017c02c840107ea00ec35885d3045a101c58187cf053a11a42178b0f04ba225c44a8ad315321c6c063814b0342154c039805a80b31ac406788e500be00ec05a805900fe00b402f803b016a027c0ce407f80be00ec05a854d0086101c06086fd08de01fa04fc02d00be00ec05a83c504d6195c04f40b58a9a04ac1bb8125013a2edc2d583c480b30bec0f486150d62033c66e8d6b016a1ba437086db005a0d0c2a6805f00860bd4103822519c219e402c8c47069a038443a80c681c32a641d2871b1311033e2a6805f007600b402184070a1a08b404e80c108de031c03fc22d10ea21cc03f8a9914e234045878d1f0b4602046e140c784d6195c19a40c18a9a08b404e81310cf2209c02c826500fe1bf417d8194813b04ac1218bb680ff08b443a8873153229c438d8dae80bf1ac4203845713ee1ba423384f900be209a01dc28d005a029412e807f0076027404fc02d00861ac44ad86fd0cfa21d41858a99044d027632b803b814a0a3402e802d024a130405b860900761f2c0d0407f805a0294021825d051a01fc260809d016e182402e82871bfe068204ec0a50602256c02e86090cfa0a1c6ff813480ff0494180895280eb0a9c28683350cae04f400280bf024a052c12186a109820e1430480f6808700b4022807e80770a9c32b8380800b0014087867d025600ec2cb81108077043c33e812b000a049425c803b016e1e9c1bb80430e1e0eac2d5804d87020ddc3508609010e326c13a80cc80870014087867d043604aa01dc679000a043c33e812b0076184c37c82e90b8a2e1c31783ef080a0ff420680e10086013403a83ab076e1bb203ac2e906ee04942d583bb0a9a0272026c0c703da05ba021c0e10e1e355c1028c3f0e6e0d2402183db0b16005c060403b821e19f409580050cf202340e3804d0df2184c60785c500760844317840507fa)) (q (ReplayFast.packedGroup 6 0x4008865d13ae344c4c1803d010229ec1c688d11366222425c808301d100f6000803c810717fc0e7401185ba0004041828d0cba275c04a801114ae34dc0d040958002275c1468559014a06e45d9888915a61bf4049c2fb11820202048c0010511020e05682d700b6197400089d70dfa21d432a81f71329016e000808106021be453d81cf057a082c30d861917c6070c1c38961074a131c70d404d8ac60b1c1628ae7050100f64eb8d1316c100d600082a701cd004600080a5054e01744ca40038dfa21cc2468a7102ba00d2000c05b0022064c008805b0b2e0004066803d0022016c10d87290b1200043b387a706ee1a8c3708003009a06dc18782830c5d01360088af7048e153402d821b07561d9c1ba87a706ee000c0a680bf024a0bf41c082a7022204f42d58c6d16b6074c0ec88190c1e1fbc14c80ab01f100f600080cd002200f40db830f009a004402d821b0ece000c3958092807b004402d821b0756000408884bb0ece0dd41c082a70f4e0ddc02681e102ae020c05b803d0c1216c43ce88530471020e008805b009a07840da869304361cac0008111017e0344001814d05fa004402d821b075612ec3b3837507020a9c3d383770d461b6437281250b5603d4538848d0e8a29841c380f305f232241e3404d80221d9c39c837d0022016c10d86e1021d01060a6865f015d00f605b802f0c12074a008c0010296004401e83770082167c5878897174e016c4a680c5024a130403a81c5005a1c3c02680b680eb0494260814b19520442020c0010022016c21681ed00060eac1db8be100b1004602d80110522000406b8a8108e22cac38586f70eb60e743a684a1000601041f2861310e20b62008c001024a00041bb80050d46016c0a58003172222543fe885102de21bc15c80110272072c58982330a9e2bb408e811080b7000c10640458b460ee437e840d10e62dcc32240038002000c022805b06ed011600080450222000c092830d00ea02dc1d481e50742086c07987e5029501d6000800304ea033435180450222187c092860900ea16ac041876706ea0e0415381d2810716ac39d814b038e153c0df40758002000c13a80cd0d460494022811109720eac10d82430106326c1c040458076000e00180ac807b00041bd80d6800700040578125027a18dc01e814b00061be41058a7b06ee0e0400282210d462e440e782bd112a186c30c8b4119de2144051838701e60a8c339809104760f5201ec001024a1d9c01e8135019a0ddc18686f90446082c1c082a7039e0af42ff861b0d462d041c385d10836141c24d84a103a2062201fc1b107360f2201ec76706320dec01e83b5100e1b940f7400180021c2c01f80450f4e06a42164045800200fc1888bd9051a011421f817b12990116000803f060a293c5ec82b7064500fe000803f008a01063d3875b0081016e3d38002808b000401f87a7057e02943ad870b051a1cec3bf82ef09520e7400181a502fe065c03b830f00aa04ec02380810c6e1bf443a887310fa29dc3fe848d108601140b38104808b16644cf8501081a0922020c70b0dee0e743a687d90f4a2caa01fc09500021d6c385839d0dee000c04d828517aa127c3ff83f91229000e595870b0dee1d6c1ce874d0e120c341278b2a8003000c00080308007000400183a306b5000e03c8001832a00fc0008143129a10b419481ed0d2203641ff862c8003016c0ca8041016a225c5698011000600044bc8ca112c9000e0208195007e016c03a8003016a225c35c80111136210c5d38895061e042430f8cb7074601144f98657066609ac1538cd31a3a26d41cc84b909b203cc40b840d0bfe04cc0d9812d018a138c1f78a6701ed02d602d8195008200446dd8041032a0e8c05a408386d60e4443782b90292072c0f08bab01f607c4120825a8007000c020819507460e7a001c05b032a0104008800280eb016c01f8195075e0fcc12540039302000c4c9405b80b600fc0ca804100ea000408d830f067e0dac15c8259039606cc44381e1175618cc202843e80eb016c0ca861f00821a8c03a859f0e7e225c44d8ba70d72210c1d18657134e12ec00689b480eb0e8c145406d8cc6040202dc03f032a00b407284070a2a01b4025403f832a0104041803f04ea2534216830502da07b40fa807507560edc07d8be100b610cc24c83e502ee17446d24075810600fc4a68195018a09d402080550b3e1a8c39f8663112e259c5d38b76807f01040ca80750176000437e887314e200fc6dc801190de0ae40e58149029e07845d580fb081e0fec11f82410022054420b81a2807f0104041807501761bf4439800102361c3c1b582b900aa198c01f896680eb010404181950d460e8c083828b04d60ccc153827f00ea0c045ab80fd03d621d4439835306aa0cbc1c5838915be2144538884b116e208c18382db03821152083c30d06d60e4443782b90396306c2138de30b9a09140998203028e041c11a4083832a0104107837b056209d44a6842d060a07145e681ed0db21194041802d00c205cc4968161026d083e1078194838b0b941bd81c50e6d083e016806f04d50656106819506f6197403589e883f3174410741958082065432e81f9132a00044f4830f04160af4022824d076107e632b89d303ef29ec1064195808219744ac898316ae21cc5388d15161d00fe25d854f007d) (ReplayFast.packedGroup 6 0x209442d889504ce1d041b0826f04e61b3c0788aed06be0d744298ba704c1011609280b7027a0414153865506ae225403f8cb30912013c44487e103c60b3c305860d01960122021c01b001a016200dc00d007606ea000c00d02960ddc082801b0222158c000401b803600b404e4021820a29ec1f683810d3e07ea00dc00d016e037c0068377016e1aa404e861f02960334082812504862e3c00d8111008601ba00dc563037d003600d800d004202940dc8093003601e4010800d037201140a98030808b006c010800d03561c4c146804515062a6429781568043006c010810100b6008402680318cc60392010c01b004200c402d898a80630084018807d00d9020e55980ef01d609641088c4302aa36d4201844108f501f600d807d0746004203ec97d001a006c15e850d17c633bc064838701e617241e24031814e00860268031009a043403e804d003601e40bc8021005a058414f86fd10e613fc15c80948043013403e8179008a1bf443a887d15b221cc538801b00f200342e782e31532060445581490106198c4a58967011e09e43e3802103fa1e1a041ca9906be1904612871c80fb0134086804d00fa00c2040c511036e1be4187825901de0504108815480fb013403e800d036e011437e887510e62a64538817904b20d44480826480fb0134086804d0062013400d800d02f201ee18786f9036e2acc075825900e603bc6218211079636d41db815a808b006c0168078801b01f407b81010036003407e830116ae01e443a8a77008a0a343d0802d01f5011603e80f70202003407e8b5710e629c41168b9100f5003603e81010036003402d8a050101003600d86f900fa03dc31b80790c3e184c016807b0dfa03ec095887510e621f40228a77091a210c07a800d05190096614802480fb01f41ce80a50036020c18a8080810701f4146801b00f21bf41d18875153230dc02a407d815201f404140a98106029e02d801a810708b400d80790dfa020c4c0897d021602a204ac48d14e2006c26081448107006c11680790dfa21d432a809500aa029c00d822d00f21bf443a8655012a011c0418613005a035c09d814908c1029e00d822d020e01e437e804d061e1be401680d705720e4455980eb178a0b4c6da807707fa048408f84ed07b1025653d83ed016a264c34f8c50809b006c1d18078804b0f8c4d1401b82e6195c026801b130a0204180895b020602b200dc9f5019e025432b80250036277a012c0250cae26d42d58c40804b021c0268095019e195c05386a3136a0cc42cc85b50b660094063887515320604068835f163500961c882b900e6113413c8c4301ba269c54281f104be0f14120816b0049034610b80a707221a8c46785cf043e07243e487db102606b408180210956256c5ab887b10e621f43df8a7115b20a6c08b81150d9e0344079867904a2269a047c181011e13f40e440cf93ea195c0a38996810f198c303407f8b6a32b2026c13300fe0294146804d0cae256c33e813080ff27d4026807f019d0136026808701be03e2043c08700ba013404380a50102058a043c04d010e02044fa4087845a1bf44398a71009a037c043404d809a1cec14680a500ba059c0b9c65701f1059e056839f0aa6187c02184a904fe0ccc32a8bcb0c72209441e8889174e00cc62f404d93ea0a2c0998167015a033c116832d0c3e010c40f8563009a195c46789b51a3a067c363854710461ab45cc8361059606145d64167815a08b40848043051609fc19985630caa231c412883d112a22240ee88350a8e2e9c1c4878303be195c1cc40dd84e236c2017cdb301ba0332002c0cd029602dc1bb810502ce2a64428865507020014017871d19762bb41a88073086d059e092814b03fe0dda05ec6e10c2a02f42198d6b09321744314414f80e60d1c2628c43029e08040a840d790ea195406b899282c70a3437e887515be195445b8993131e166c0b14161853e049403d897d12a6267c2ac84d482af055c4bd414980e610141fe8c431b622a140a48d8b02a1007e25c860914ee21446438aab16b619c415482ab08ba0f4400440138aa621f456c8ad30b3e004c0be801f0336094a0abc0fb0caa263206bc98d01ae042c4c7408390e629c42cf85530105051e32a8a828273143453d830d039e0af40648381183204942ff83c5054e0e1c3c540c3812a052c082809d051a154c0668005044200d40618940813b025401ec377019a02bc082824303760834344803d020a0d5c18e87428003000404e41378002110a09ac0011a0104ce000825c80570004015401b8002006a098c001061503c600080f0825b000410a412b80021aba08ec0011775046e0008706821f00040e64107800204c2082c00102550406000898881fb00044af40fb800226aa07cc00113b903de00089ce81eb00044f240e98002275a073c0010d290396000897481af00044cd4095815a01e60008079051a19744eb80d7012a272206bc65d00f20294541800113ae19544ca8713035502ee0008d36812b19f404a407b800226e203cc07900f619744e4839518a226ca03dc01100f6083428683c5019102d653d898e8137000468b4095953630a2041c27715210046008808303750176000805c8107004408880cd015e08340418883024a12e453d81cf070217fc6e74083800204ac50b803d94f60e02008c0ad05ba))) (q (q (ReplayFast.packedGroup 6 0xc008801f005a195c0708970803f0834008c011045a000466d8387010a125c105801f083602ec1a885070d3e1d046138090802300041588013045a000c17d80ad0a620b540f9832706a231f45be8405097e00441c38679177a225454c871d02650106072830301f900be4bb830312c1008e4b6830312ad00360dc8023005d000e00080030082003404280308083003404d403380660552017c0010ec20c141ce809704aa3112012c0010df22f72006c001005e000c006802d010a0ac4002800100160c141ce8b7f0d8632e414686fd10ea2a6438e802506a21d841e1402f801a0894000400d800601140168041005e19e437e887514ee2a64006871b0ab2010a022c0e7005d010601780030002039c04282b1023619e437c830508760b4c01b8465023a09f437e887515321c741a8853b01aa35ac02384ed063d00de0008305053a2f82017c02f00821bf443a887d15322b6445580370a5e010e4d68129131900de0008003060a00dc001802f0dfa21d454c887d15b222ac33e8bb316360d4400f8c7702460d640b486fd10e629c443a88510d462c3c5de832f024d010601780030cfa010409b80010df20ac4182803302aa1bb444c80ec8083000c016803f841a0004158849704120efc20184ad085211da01ec001076e079c05c403782e21712019c6f903d100be000800301fe0ac4117820d000217140de862e803f01ac00040038006007c01780ad006600d6000876105620c141ce80971602001c0598b7d08ca117c01f81f302261014496808d051e107c2f383388067000c00f800101fe00da017c003003e02b4010c0010ec22c040b2800708ca019c2c184b30a1a0d3c54485f2803f05cc145800300020a3458080f30dfa21d44398a99091a30a45228134802703fc000400382e608b400980c10316000c00d86fd10ea29dc00681288037000418282b102ca2f34232806708120d3c01d850d008e0f9a009c0010182000c182809f0026019403181b506f20f7c266853b0a62028432486fd076e21cc538800100c60c145878bbd0b320e1c21982290db2322413440138002000c06084650796027c25986a3002619e4234833b0002098c1a5816d113214ea009c001096610141e5809f034e11dc1f8801114de00041828b0f0b320d2c37e88751532004c2c3853a802700041db82b102da35ac21986d900c1004600081f30c69003614b88ba800f000418282b100c60de40ba85310ef5000e00180e90ca603e2001c9e9000e194c46789df136a00444d386fd04f212e443a8873153229c427f8053001a0b6c65880028023000418282b1179a00443fa8209025e019c1a786fd0026272a008c001060a0ac45e689b5075e1fd41048067089a0d3c37e89cb1a3a21d44398ad318a2302c54c8a7100a601fc35686b3107100362b68050800f194c4cb4005858600060068001000a001c00881b90046053401b802e8023001c000800d0022006c01783a30299006e008800d024a001c00283a302de020403d8043022100460068377000e001400080cd0022006c01781390299006e0088001000e1be400282fb001a06dc00d808302dd006e006801106ee001c0228004800f001400680cd020a02dc003801b051a017433e8035070218243508357024a13046e786d70f3a1e7c11388830fae214c11b823b0e422414055854d0ab2157c57c811104720464286840709f6063406280b08037003401080bf019a0014000802f029a006c0888377000e187c00f80b7024a12e426d86a9027a041415386551c3e209444a856b02ba1d040278295111220045d381e31bde2aaa010c005001a02dc003810301bd001e00681ba800b00040068005007a0e8c019800d019a00f430f8021051a0014084802d0222090c092814b020a154c09e819d000d008601e8001000a1be4006814b05f603341bb8107024a00840a6816f005e0e4415c80ef156603ac5e282111b6a01dc20e8121023e307a01ec005001a00f402082bd004500f6006803c806700bc0a6400782220494260814b020a001c32a8639104a20f40194005801a001405b814b020a0a342a9812509820132002c00d0009008e1ce8be2800300040068023009200e40d5404980020a3400680cd020a052c06185530c3e19f401a8c291112220c4468ba70fde210c02481110976102c3c182430056022c176843d06ba00240ed826c8093030c016802380020174000828d001a02dc0568049024a1304066810507020d5c33e86090462373c06288830fba1c84525855903aa063c08840078486049408884bb020a052c2a9813d144e01d40698783000e32ec3138825107a114413d83d1128a0aa400440078d161a3402b880307ee001c1e784bd00450136066805902090126026804880b319f401a8682809b0174000404980020a3400681050296154c05b80cd070206641538889024a13045564001801a0ddc0828001024a016c0c18110808700341bb81830209000602c80010086012402680730c261be415c839100f6011c0368213159e286a036c14907220ae430983a7029e311c316405b808600b402440598086012453d804d801a0e8c0b74049801a0834008800106ee010c022c1390199010e00680cd06ee010c0888045016e06ec00080df003f0034082867d0222049425c80b70d52187c2e780cd027a040c05f801f09b6) (ReplayFast.packedGroup 5 0x215419b8672800b0004073803e8003000c05b80ad005e001401a80df0046002c01d800100a100160038003004e00141bb81bb003604440c18124804f000c0dd8005016e037c017809f0086002c000805900c200f402a805302da0f2c05e40258cfa001a002c003000e004c0a580b706ee1aa401281110ac60494121812d000a0d445d38c6900c90096001805f0375007e37c83af00e601bc035802500da1864214842502a2009c03440198052016a009c0030279001e08280038006004c00380190007000c1064019805a004a001c00314f6004e05680030086021a003c003002e001c37c802f0096019402980db1565004600f8153002e1be401783910096019402d801315662f140088cb91ad609141e0834503220062009c0670026011a014c413005100961d780730df20094035806d0c320544102406f803e01cc1d786ec80030a4c0004005800a094a036c647000101ae15a800080cb14ec000406389260002030c3270001016e211800080b32c7c0004027804e000202bcd2500010156695800080a70284000405196fa0002025c36f0001011e5f98000808b0f5c0004043951a0002020cbe1000100d6580800080632a3c000402f860a0002011c2b1000100861738000803f0acc000401786ca0002009c1f5000100460f68000801707cc00040078002000c15983650636002c34b838f08420b8403280d9000e0a343898a0f072e00641de81af05e1001e000800305660d940058421000d002e00080030026001c000831b06ca0a343898a0f072e0ef4209809905ce0f0407181af0111001e19080130006041c000831b06ca0e441b78259078606bc04c8a85068a005c0398aa700320362001c007005e007c001800d004200d2001c0430002001400182fb000e0044017828d0082008c2a98047053e00c44128a77153218f426f8c290bfe0fbc33c800b0095010e008801f005a021a018c001000600440178023000e2c04079828d148a0f841818968805f000400f8143000e1bdc1588bfd1602000c17d802f16fe32643cd402f810e0046000800700060bec1588b01002600443c7801f80020894003401180020b5400382070001001e000800305f60044021801f006200bc02080a1000e011c02282e3030601360008613076e009437c82b1023a09f402480510ba20c7c5e284d2809301c4000404792ce0c0c4a84007800200440188047003e010c083800708ca0114309813b080a1182018c0110062000400f80490562004400182fb008a07e40268051895e106c202815e809b010c008822d05c6015433185a302b2259a024c001056211940318c82808b004404340438002)) (q (ReplayFast.packedGroup 3 0x2e0128007000600141bb800b001e000437c802f15660e4400b8a7b00ae0062005c0010df200bc00280ef04220e44025801714f6008c00f8073150a33b41958099082605440838a0317fe0082002c02f004a001c001800b000a04dc1bb801b001f04441f1888314e2003c092401b8002010403180328017000c1c080050006001c11083770d46049400784c1043900160018381000a006c088800b0c1e18440008003005e0e8c30f86f9004600dc022811d04fa013402480a3021e1134004401b805a0002002c0030702088400281110017000c0038013004a0ddc351812509720874244807f177a013c444888b0f3a) (q (ReplayFast.packedGroup 2 0x90c0158949162600540458187087a1b3409f800906b2075c12b400d8022222435c800f000a0004001800b024a0e74018800d01e629140a540118006001c0058005000202bc00e800d0295003e00286f50001002e14680058002003c00580110009003e000800b000a01cc11e83b70422000437c802f01dd) (ReplayFast.packedGroup 1 0x1402e80030702000400280030026002c003802500720494006802d022215645d9888d1086220c3f78889174e223c25d861f074606ac0a6814b021e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2476677 : (runProg 6 (evenMask 217) (s2476677,get4 s2476677 0) p2476677).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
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
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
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
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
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
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1110 := (m.sepC 22 (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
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
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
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
  have Z1322 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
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
  have u116 := (R u52 Z2647 52)
  have u117 := (R u53 Z2700 53)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2476677 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z3633,(R u1 Z11 1),(R u1 Z11 1)⟩,Z925,Z1727,(R u57 Z2490 57)⟩,⟨⟨(R u71 Z303 71),Z3868,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u71 Z1142 71),(R u7 Z1968 7),(R u56 (R u53 Z2757 53) 56)⟩,⟨⟨(R u91 Z503 91),Z3964,(R u91 Z503 91),(R u91 Z503 91)⟩,Z1391,(R (R Z2191 u44 44) u59 59),(R (R Z3099 u116 116) u122 122)⟩,⟨⟨(R u7 Z688 7),Z4055,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1525,Z2365,Z3335⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3715,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z972,(R u100 Z1827 100),Z2547⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3897,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u96 Z1200 96),(R u71 Z2004 71),(R u56 (R u53 Z2807 53) 56)⟩,⟨⟨Z560,Z3984,Z560,Z560⟩,Z1416,(R Z2272 u107 107),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u71 Z730 71),Z4114,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u96 Z1570 96),Z2387,Z3390⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3761,(R Z163 u36 36),(R Z163 u36 36)⟩,Z1035,Z1879,Z2636⟩,⟨⟨(R u65 Z412 65),(R Z3920 u107 107),(R u65 Z412 65),(R u65 Z412 65)⟩,(R u121 Z1261 121),(R u57 Z2076 57),(R (R Z2854 u117 117) u120 120)⟩,⟨⟨(R Z601 u5 5),Z4010,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1454 u61 61),Z2323,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u1 Z802 1),Z4134,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u96 Z1634 96),Z2422,Z3445⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3830,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u70 Z1095 70),(R u6 Z1925 6),(R u52 Z2662 52)⟩,⟨⟨Z457,Z3942,Z457,Z457⟩,(R Z1318 u122 122),(R (R Z2140 u44 44) u58 58),(R u121 Z2939 121)⟩,⟨⟨(R u6 Z644 6),Z4031,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1502 u32 32),Z2340,(R u96 Z3300 96)⟩,⟨⟨Z860,Z4165,Z860,Z860⟩,(R u65 Z1675 65),Z2462,Z3566⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3645,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z931,Z1736,(R u57 (R u53 Z2499 53) 57)⟩,⟨⟨(R u71 Z311 71),Z3876,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1150 71),(R u7 Z1976 7),(R u56 Z2764 56)⟩,⟨⟨Z527,Z3968,Z527,Z527⟩,(R u91 Z1404 91),(R (R Z2195 u44 44) u59 59),(R (R Z3104 u116 116) u122 122)⟩,⟨⟨(R u7 Z697 7),Z4061,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1549,Z2369,Z3351⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3721,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R Z999 u116 116),(R (R u100 Z1846 100) u116 116),Z2573⟩,⟨⟨(R u1 Z376 1),Z3902,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u57 Z1225 57),(R u56 Z2025 56),(R u56 Z2811 56)⟩,⟨⟨Z569,Z3994,Z569,Z569⟩,(R u96 Z1420 96),(R Z2299 u61 61),Z3192⟩,⟨⟨Z752,Z4120,Z752,Z752⟩,Z1575,Z2392,Z3415⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3784,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u6 Z1060 6),(R (R Z1901 u69 69) u117 117),(R Z2643 u116 116)⟩,⟨⟨Z425,Z3924,Z425,Z425⟩,Z1275,Z2086,(R u56 Z2862 56)⟩,⟨⟨Z616,Z4014,Z616,Z616⟩,Z1477,Z2327,Z3251⟩,⟨⟨(R u65 Z824 65),Z4140,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u96 Z1638 96),(R Z2431 u107 107),Z3472⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3837,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u70 Z1102 70),(R u70 Z1941 70),(R u53 Z2706 53)⟩,⟨⟨Z466,Z3946,Z466,Z466⟩,(R u91 Z1353 91),Z2147,(R u121 Z2943 121)⟩,⟨⟨(R u6 Z653 6),(R Z4038 u107 107),(R u6 Z653 6),(R u6 Z653 6)⟩,(R u96 Z1510 96),Z2345,(R u96 Z3309 96)⟩,⟨Z875,(R u65 Z1682 65),Z2470,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3689,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u91 Z939 91),Z1763,(R u57 (R u53 Z2506 53) 57)⟩,⟨⟨Z315,Z3880,Z315,Z315⟩,(R u71 Z1156 71),(R u71 Z1991 71),Z2796⟩,⟨⟨(R Z550 u44 44),Z3976,(R Z550 u44 44),(R Z550 u44 44)⟩,(R u96 (R u91 Z1408 91) 96),Z2262,(R u121 Z3143 121)⟩,⟨⟨(R u71 Z714 71),Z4081,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u96 (R u91 Z1561 91) 96),Z2377,Z3375⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3737,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1003 u116 116),(R (R u100 Z1850 100) u116 116),(R (R Z2591 u116 116) u122 122)⟩,⟨⟨Z391,Z3906,Z391,Z391⟩,(R u121 (R u91 Z1246 91) 121),(R u100 Z2042 100),(R u53 Z2818 53)⟩,⟨⟨Z576,Z3998,Z576,Z576⟩,Z1431,Z2304,(R Z3205 u122 122)⟩,⟨⟨(R u96 Z775 96),(R Z4124 u107 107),(R u96 Z775 96),(R u96 Z775 96)⟩,(R u96 Z1615 96),Z2398,Z3425⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3803,(R u6 Z259 6),(R u6 Z259 6)⟩,(R u6 Z1069 6),(R u6 Z1912 6),(R u56 (R u52 Z2648 52) 56)⟩,⟨⟨Z437,Z3928,Z437,Z437⟩,(R Z1293 u58 58),(R u121 Z2107 121),(R u57 Z2926 57)⟩,⟨⟨Z625,Z4021,Z625,Z625⟩,Z1481,Z2331,Z3261⟩,⟨⟨(R u65 Z834 65),Z4146,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u1 Z1647 1),Z2437,Z3512⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3854,(R u7 Z292 7),(R u7 Z292 7)⟩,(R u7 Z1120 7),(R u70 Z1949 70),(R (R u53 Z2721 53) u61 61)⟩,⟨⟨Z473,Z3952,Z473,Z473⟩,(R u91 Z1370 91),Z2161,(R u121 Z3027 121)⟩,⟨⟨(R u70 Z668 70),Z4042,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1514,Z2356,Z3319⟩,⟨Z884,Z1698,Z2476,Z3601⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3707,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u52 Z955 52),(R u100 Z1775 100),(R u121 Z2528 121)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3884,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u56 Z1176 56),(R u71 Z1999 71),(R (R Z2802 u117 117) u120 120)⟩,⟨⟨Z554,Z3980,Z554,Z554⟩,(R u96 Z1412 96),(R u100 Z2266 100),Z3158⟩,⟨⟨(R u71 Z723 71),Z4087,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u96 (R u91 Z1565 91) 96),Z2382,Z3384⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3756,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u53 Z1019 53),(R u53 Z1860 53),(R u52 Z2597 52)⟩,⟨⟨(R u65 Z403 65),Z3912,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u121 (R u91 Z1255 91) 121),(R u57 Z2067 57),Z2824⟩,⟨⟨Z580,Z4002,Z580,Z580⟩,Z1440,Z2311,(R Z3210 u122 122)⟩,⟨⟨Z787,(R Z4130 u107 107),Z787,Z787⟩,(R u96 Z1627 96),Z2411,Z3434⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3826,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u70 Z1086 70),(R u6 Z1920 6),(R u56 (R u52 Z2654 52) 56)⟩,⟨⟨Z450,Z3936,Z450,Z450⟩,Z1307,Z2122,(R u121 Z2935 121)⟩,⟨⟨(R u6 Z635 6),Z4025,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1490,Z2335,Z3293⟩,⟨⟨Z847,Z4152,Z847,Z847⟩,(R u1 Z1656 1),(R (R Z2458 u44 44) u64 64),Z3545⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3861,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u7 Z1129 7),Z1958,Z2753⟩,⟨⟨Z487,(R Z3960 u107 107),Z487,Z487⟩,(R u91 Z1374 91),(R Z2168 u122 122),(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u70 Z676 70),Z4049,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u96 Z1519 96),Z2360,Z3327⟩,⟨Z894,(R u100 Z1720 100),Z2485,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3641,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u91 Z926 91),(R u100 Z1730 100),(R u57 (R u53 Z2493 53) 57)⟩,⟨⟨(R u71 Z308 71),Z3873,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1144 71),(R u7 Z1971 7),(R u53 Z2758 53)⟩,⟨⟨(R u91 Z506 91),Z3965,(R u91 Z506 91),(R u91 Z506 91)⟩,Z1395,(R Z2192 u44 44),(R (R Z3100 u116 116) u122 122)⟩,⟨⟨(R u7 Z691 7),Z4056,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1526,Z2366,Z3337⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3716,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z978,(R u100 Z1830 100),(R u52 Z2553 52)⟩,⟨⟨Z368,Z3899,Z368,Z368⟩,(R Z1212 u120 120),Z2005,(R u56 (R u53 Z2808 53) 56)⟩,⟨⟨Z562,Z3987,Z562,Z562⟩,Z1417,Z2276,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R u71 Z732 71),Z4115,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u91 Z1571 91),Z2388,Z3408⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3762,(R Z164 u36 36),(R Z164 u36 36)⟩,Z1041,Z1880,Z2639⟩,⟨⟨Z417,Z3921,Z417,Z417⟩,Z1269,(R u57 Z2078 57),(R (R Z2855 u117 117) u120 120)⟩,⟨⟨(R Z602 u5 5),Z4011,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1462,Z2324,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u1 Z808 1),Z4137,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u96 Z1635 96),Z2424,Z3446⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3831,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1097 70),(R u70 Z1935 70),(R u56 (R u52 Z2665 52) 56)⟩,⟨⟨Z459,Z3943,Z459,Z459⟩,(R Z1319 u122 122),(R (R Z2141 u44 44) u58 58),(R u121 Z2940 121)⟩,⟨⟨(R u6 Z647 6),Z4032,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1505 u32 32),Z2341,Z3302⟩,⟨⟨Z863,Z4166,Z863,Z863⟩,(R u65 Z1676 65),Z2464,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3651,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u91 Z933 91),Z1744,(R u57 Z2502 57)⟩,⟨⟨(R u71 Z312 71),Z3877,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1152 71),(R u7 Z1977 7),(R u56 Z2767 56)⟩,⟨⟨Z528,Z3973,Z528,Z528⟩,(R u91 Z1405 91),(R Z2196 u59 59),(R u121 Z3132 121)⟩,⟨⟨(R u7 Z701 7),Z4062,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1550,Z2371,Z3353⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3722,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R Z1000 u116 116),(R u100 Z1847 100),Z2586⟩,⟨⟨(R u1 Z379 1),Z3903,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u57 Z1226 57),(R Z2033 u36 36),(R u56 Z2814 56)⟩,⟨⟨Z573,(R Z3995 u107 107),Z573,Z573⟩,Z1421,(R Z2301 u61 61),Z3193⟩,⟨⟨(R Z760 u32 32),Z4121,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1576,Z2394,Z3417⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3787,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u6 Z1063 6),(R (R Z1902 u69 69) u117 117),(R Z2644 u116 116)⟩,⟨⟨Z431,Z3925,Z431,Z431⟩,Z1281,(R u121 Z2096 121),(R u56 (R u52 Z2865 52) 56)⟩,⟨⟨Z618,Z4015,Z618,Z618⟩,Z1478,Z2328,Z3258⟩,⟨⟨(R u65 Z826 65),Z4141,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u96 Z1639 96),(R Z2433 u107 107),Z3473⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3839,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u70 Z1103 70),(R u70 Z1944 70),(R u53 Z2712 53)⟩,⟨⟨Z468,Z3947,Z468,Z468⟩,(R u91 Z1365 91),Z2150,(R u121 Z2944 121)⟩,⟨⟨(R u70 Z661 70),Z4039,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u96 Z1511 96),Z2346,(R Z3311 u120 120)⟩,⟨Z878,(R u65 Z1685 65),Z2473,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3690,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u91 Z942 91),(R Z1768 u36 36),(R u121 Z2516 121)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3881,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1158,(R u71 Z1993 71),Z2797⟩,⟨⟨(R Z551 u44 44),Z3977,(R Z551 u44 44),(R Z551 u44 44)⟩,(R u91 Z1409 91),(R u100 Z2263 100),(R u121 Z3144 121)⟩,⟨⟨(R u71 Z717 71),Z4082,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u96 Z1562 96),Z2379,Z3376⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3739,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1004,(R (R u100 Z1851 100) u116 116),(R Z2592 u122 122)⟩,⟨⟨(R u65 Z396 65),Z3907,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u121 Z1249 121),(R u100 Z2048 100),(R u53 Z2820 53)⟩,⟨⟨Z577,Z3999,Z577,Z577⟩,Z1433,Z2305,(R Z3206 u122 122)⟩,⟨⟨(R u96 Z777 96),(R Z4125 u107 107),(R u96 Z777 96),(R u96 Z777 96)⟩,(R u96 Z1617 96),Z2399,Z3427⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3805,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u6 Z1076 6),(R u6 Z1914 6),(R u52 Z2649 52)⟩,⟨⟨Z440,Z3933,Z440,Z440⟩,(R Z1294 u58 58),(R u121 Z2109 121),(R u57 Z2927 57)⟩,⟨⟨(R Z627 u69 69),(R Z4022 u107 107),(R Z627 u69 69),(R Z627 u69 69)⟩,Z1486,Z2332,Z3262⟩,⟨⟨Z840,Z4147,Z840,Z840⟩,(R u1 Z1650 1),Z2439,Z3517⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3858,(R u7 Z293 7),(R u7 Z293 7)⟩,(R u7 Z1124 7),(R u70 Z1950 70),(R (R u53 Z2722 53) u61 61)⟩,⟨⟨Z474,Z3957,Z474,Z474⟩,(R u91 Z1371 91),(R Z2164 u122 122),(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u70 Z670 70),Z4045,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1516,Z2357,Z3320⟩,⟨Z886,Z1701,Z2482,Z3602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3708,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u52 Z964 52),(R u100 Z1778 100),(R u121 Z2529 121)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3885,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R Z1184 u32 32),(R u71 Z2000 71),(R (R Z2803 u117 117) u120 120)⟩,⟨⟨Z556,Z3981,Z556,Z556⟩,(R u96 Z1413 96),(R u100 Z2267 100),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u71 Z726 71),Z4088,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u96 (R u91 Z1566 91) 96),Z2383,Z3385⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3758,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u53 Z1022 53),(R u53 Z1866 53),(R u52 Z2600 52)⟩,⟨⟨(R u65 Z405 65),Z3917,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u121 (R u91 Z1257 91) 121),(R u57 Z2070 57),Z2849⟩,⟨⟨Z590,Z4003,Z590,Z590⟩,(R Z1450 u61 61),Z2312,Z3211⟩,⟨⟨Z792,(R Z4131 u107 107),Z792,Z792⟩,(R u96 Z1628 96),Z2412,Z3437⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3827,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u70 Z1089 70),(R u6 Z1921 6),(R u52 Z2656 52)⟩,⟨⟨Z451,Z3937,Z451,Z451⟩,Z1309,Z2124,(R u121 Z2936 121)⟩,⟨⟨(R u6 Z638 6),Z4026,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1491,Z2336,(R u96 Z3294 96)⟩,⟨⟨Z850,Z4155,Z850,Z850⟩,(R u1 Z1659 1),(R Z2459 u64 64),Z3546⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3862,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u7 Z1130 7),(R u7 Z1962 7),(R u56 (R u53 Z2754 53) 56)⟩,⟨⟨(R Z495 u27 27),Z3961,(R Z495 u27 27),(R Z495 u27 27)⟩,Z1375,(R Z2169 u122 122),Z3052⟩,⟨⟨(R u70 Z677 70),Z4052,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u96 Z1520 96),Z2361,Z3328⟩,⟨Z896,(R u100 Z1721 100),Z2486,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3642,(R u1 Z16 1),(R u1 Z16 1)⟩,Z928,(R u100 Z1731 100),(R u57 Z2496 57)⟩,⟨⟨(R u71 Z309 71),Z3874,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u71 Z1146 71),(R u7 Z1973 7),(R u53 Z2761 53)⟩,⟨⟨(R u91 Z512 91),Z3966,(R u91 Z512 91),(R u91 Z512 91)⟩,(R u96 (R u91 Z1402 91) 96),(R (R Z2193 u44 44) u59 59),(R Z3101 u122 122)⟩,⟨⟨(R u7 Z694 7),Z4057,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1532,Z2367,Z3339⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3718,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z980,(R u100 Z1834 100),(R u52 Z2554 52)⟩,⟨⟨(R u1 Z370 1),Z3900,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1216,Z2011,(R u56 (R u53 Z2809 53) 56)⟩,⟨⟨Z563,Z3988,Z563,Z563⟩,(R u96 Z1418 96),Z2278,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z739,Z4116,Z739,Z739⟩,(R u91 Z1572 91),Z2389,Z3412⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3763,(R u100 Z187 100),(R u100 Z187 100)⟩,(R (R Z1053 u69 69) u117 117),Z1883,(R Z2641 u116 116)⟩,⟨⟨Z421,Z3922,Z421,Z421⟩,Z1270,(R u57 Z2080 57),(R (R Z2856 u117 117) u120 120)⟩,⟨⟨Z607,Z4012,Z607,Z607⟩,Z1475,Z2325,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R u1 Z811 1),Z4138,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u96 Z1636 96),(R Z2429 u107 107),Z3469⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3833,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1099 70),(R u70 Z1938 70),(R u53 Z2701 53)⟩,⟨⟨Z460,Z3944,Z460,Z460⟩,(R Z1320 u122 122),(R Z2142 u58 58),(R u121 Z2941 121)⟩,⟨⟨(R u6 Z650 6),Z4034,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u96 Z1508 96),Z2342,(R u96 Z3303 96)⟩,⟨⟨Z868,Z4167,Z868,Z868⟩,(R u65 Z1679 65),Z2465,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3661,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u91 Z935 91),Z1746,(R u57 Z2503 57)⟩,⟨⟨(R u71 Z313 71),Z3878,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1153 71),(R u7 Z1978 7),(R u56 Z2768 56)⟩,⟨⟨Z533,Z3974,Z533,Z533⟩,(R u96 (R u91 Z1406 91) 96),(R u100 Z2260 100),(R u121 Z3137 121)⟩,⟨⟨(R u7 Z703 7),Z4079,(R u7 Z703 7),(R u7 Z703 7)⟩,(R (R Z1555 u27 27) u32 32),Z2372,Z3372⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3733,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R Z1001 u116 116),(R (R u100 Z1848 100) u116 116),(R (R Z2588 u116 116) u122 122)⟩,⟨⟨(R u1 Z382 1),Z3904,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u57 Z1234 57),(R u100 Z2038 100),(R u56 Z2815 56)⟩,⟨⟨Z574,(R Z3996 u107 107),Z574,Z574⟩,Z1428,(R Z2302 u61 61),Z3198⟩,⟨⟨(R Z763 u32 32),Z4122,(R Z763 u32 32),(R Z763 u32 32)⟩,(R u91 Z1578 91),Z2395,Z3422⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3789,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u6 Z1065 6),Z1905,(R Z2645 u116 116)⟩,⟨⟨Z433,Z3926,Z433,Z433⟩,(R Z1291 u58 58),(R u121 Z2098 121),(R u56 (R u52 Z2878 52) 56)⟩,⟨⟨Z619,Z4016,Z619,Z619⟩,Z1479,Z2329,Z3259⟩,⟨⟨(R u65 Z830 65),Z4144,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1640,(R Z2434 u107 107),Z3475⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3840,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1110,(R u70 Z1946 70),(R u53 Z2713 53)⟩,⟨⟨Z469,Z3948,Z469,Z469⟩,(R u91 Z1368 91),Z2154,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u70 Z664 70),Z4040,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1512,Z2348,Z3317⟩,⟨Z880,Z1687,Z2474,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3696,(R u65 Z27 65),(R u65 Z27 65)⟩,Z947,(R Z1769 u36 36),(R u121 Z2522 121)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3882,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1163,(R u71 Z1994 71),(R (R Z2800 u117 117) u120 120)⟩,⟨⟨(R Z552 u44 44),Z3978,(R Z552 u44 44),(R Z552 u44 44)⟩,(R u91 Z1410 91),(R u100 Z2264 100),(R u121 Z3150 121)⟩,⟨⟨(R u71 Z720 71),Z4083,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u96 Z1563 96),Z2380,Z3380⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3746,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1009,Z1852,(R (R Z2593 u116 116) u122 122)⟩,⟨⟨(R u65 Z399 65),Z3908,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u121 Z1251 121),(R Z2061 u120 120),(R u53 Z2821 53)⟩,⟨⟨Z578,Z4000,Z578,Z578⟩,Z1434,Z2306,(R Z3207 u122 122)⟩,⟨⟨(R u96 Z781 96),(R Z4126 u107 107),(R u96 Z781 96),(R u96 Z781 96)⟩,(R u96 Z1622 96),Z2401,Z3430⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3806,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u6 Z1077 6),(R u6 Z1915 6),(R u52 Z2651 52)⟩,⟨⟨Z442,Z3934,Z442,Z442⟩,(R Z1295 u58 58),(R Z2112 u107 107),(R u57 Z2928 57)⟩,⟨⟨(R Z628 u69 69),Z4023,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1487,Z2333,Z3263⟩,⟨⟨Z845,Z4150,Z845,Z845⟩,(R u1 Z1653 1),(R (R Z2456 u44 44) u64 64),Z3534⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3859,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u7 Z1126 7),(R u70 Z1951 70),(R (R u53 Z2724 53) u61 61)⟩,⟨⟨Z478,Z3958,Z478,Z478⟩,(R u91 Z1372 91),(R Z2166 u122 122),(R u121 Z3036 121)⟩,⟨⟨(R u70 Z673 70),Z4046,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1517,Z2358,Z3321⟩,⟨Z889,Z1710,Z2483,Z3606⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3710,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u52 Z966 52),Z1784,(R Z2537 u117 117)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3886,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u96 Z1191 96),(R u71 Z2002 71),(R Z2804 u117 117)⟩,⟨⟨Z557,Z3982,Z557,Z557⟩,(R u96 Z1414 96),Z2268,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u71 Z727 71),Z4089,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u96 (R u91 Z1567 91) 96),Z2384,Z3386⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3759,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1025 u5 5),(R u53 Z1869 53),(R Z2620 u59 59)⟩,⟨⟨(R u65 Z409 65),Z3918,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u121 (R u91 Z1258 91) 121),(R u57 Z2072 57),Z2850⟩,⟨⟨Z596,Z4004,Z596,Z596⟩,(R Z1451 u61 61),Z2315,Z3231⟩,⟨⟨(R u1 Z795 1),Z4132,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u96 Z1629 96),Z2416,Z3441⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3828,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u70 Z1091 70),(R u6 Z1923 6),(R u56 (R u52 Z2658 52) 56)⟩,⟨⟨Z453,Z3938,Z453,Z453⟩,Z1312,Z2126,(R u121 Z2937 121)⟩,⟨⟨(R u6 Z641 6),Z4029,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1499,Z2337,Z3296⟩,⟨⟨Z854,Z4156,Z854,Z854⟩,(R u65 Z1670 65),(R (R Z2460 u44 44) u64 64),Z3563⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3863,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1132,(R u7 Z1965 7),(R u56 (R u53 Z2755 53) 56)⟩,⟨⟨(R Z500 u27 27),Z3962,(R Z500 u27 27),(R Z500 u27 27)⟩,Z1389,Z2181,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u70 Z679 70),(R Z4053 u107 107),(R u70 Z679 70),(R u70 Z679 70)⟩,(R u96 Z1522 96),Z2362,Z3331⟩,⟨Z897,(R u100 Z1722 100),Z2487,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3644,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u91 Z929 91),(R u100 Z1733 100),(R u57 Z2497 57)⟩,⟨⟨(R u71 Z310 71),Z3875,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1148 71),(R u7 Z1974 7),(R u53 Z2762 53)⟩,⟨⟨(R Z522 u107 107),Z3967,(R Z522 u107 107),(R Z522 u107 107)⟩,(R u91 Z1403 91),(R (R Z2194 u44 44) u59 59),(R (R Z3102 u116 116) u122 122)⟩,⟨⟨(R u7 Z695 7),Z4060,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1534,Z2368,Z3341⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3719,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z998,(R u100 Z1838 100),(R Z2566 u58 58)⟩,⟨⟨(R u1 Z373 1),Z3901,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u57 Z1223 57),(R u56 Z2019 56),(R u56 (R u53 Z2810 53) 56)⟩,⟨⟨Z567,Z3993,Z567,Z567⟩,(R u96 Z1419 96),(R Z2297 u61 61),Z3186⟩,⟨⟨Z746,Z4117,Z746,Z746⟩,(R u91 Z1573 91),Z2390,Z3413⟩⟩,⟨⟨⟨Z188,Z3776,Z188,Z188⟩,Z1057,Z1889,(R Z2642 u116 116)⟩,⟨⟨Z424,Z3923,Z424,Z424⟩,Z1272,(R u57 Z2081 57),(R u56 (R u52 Z2860 52) 56)⟩,⟨⟨Z609,Z4013,Z609,Z609⟩,Z1476,Z2326,Z3246⟩,⟨⟨(R u65 Z821 65),Z4139,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u96 Z1637 96),(R Z2430 u107 107),Z3470⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3835,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1100 70),(R u70 Z1940 70),(R u53 Z2704 53)⟩,⟨⟨Z463,Z3945,Z463,Z463⟩,(R Z1321 u122 122),(R (R Z2143 u44 44) u58 58),(R u121 Z2942 121)⟩,⟨⟨(R u6 Z651 6),Z4037,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u96 Z1509 96),Z2343,(R u96 Z3306 96)⟩,⟨Z873,(R u65 Z1681 65),Z2468,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3670,(R u65 Z23 65),(R u65 Z23 65)⟩,Z937,Z1760,(R u57 (R u53 Z2505 53) 57)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3879,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u71 Z1155 71),(R u71 Z1988 71),Z2771⟩,⟨⟨(R Z549 u44 44),Z3975,(R Z549 u44 44),(R Z549 u44 44)⟩,(R u96 (R u91 Z1407 91) 96),Z2261,(R u121 Z3138 121)⟩,⟨⟨(R u7 Z706 7),(R Z4080 u107 107),(R u7 Z706 7),(R u7 Z706 7)⟩,(R (R Z1559 u27 27) u32 32),Z2374,Z3373⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3735,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R Z1002 u116 116),(R (R u100 Z1849 100) u116 116),(R (R Z2589 u116 116) u122 122)⟩,⟨⟨(R u1 Z385 1),Z3905,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u57 Z1235 57),Z2039,(R u53 Z2817 53)⟩,⟨⟨Z575,Z3997,Z575,Z575⟩,Z1430,Z2303,Z3204⟩,⟨⟨(R u96 Z771 96),(R Z4123 u107 107),(R u96 Z771 96),(R u96 Z771 96)⟩,(R u91 Z1579 91),Z2396,Z3424⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3801,(R u6 Z258 6),(R u6 Z258 6)⟩,(R u6 Z1067 6),(R u6 Z1909 6),Z2646⟩,⟨⟨Z434,Z3927,Z434,Z434⟩,(R Z1292 u58 58),(R u121 Z2100 121),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨Z622,Z4018,Z622,Z622⟩,Z1480,Z2330,Z3260⟩,⟨⟨(R u65 Z832 65),Z4145,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u1 Z1644 1),Z2435,Z3491⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3841,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u7 Z1118 7),(R u70 Z1947 70),(R u53 Z2719 53)⟩,⟨⟨Z472,Z3951,Z472,Z472⟩,(R u91 Z1369 91),Z2156,(R u121 Z3026 121)⟩,⟨⟨(R u70 Z667 70),Z4041,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1513,Z2351,Z3318⟩,⟨Z882,Z1693,Z2475,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3701,(R u65 Z31 65),(R u65 Z31 65)⟩,Z951,(R u100 Z1773 100),(R u121 Z2523 121)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3883,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1164,(R u71 Z1997 71),(R (R Z2801 u117 117) u120 120)⟩,⟨⟨(R Z553 u44 44),Z3979,(R Z553 u44 44),(R Z553 u44 44)⟩,(R u91 Z1411 91),Z2265,(R Z3155 u117 117)⟩,⟨⟨(R u71 Z721 71),Z4084,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u96 Z1564 96),Z2381,Z3382⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3749,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u53 Z1013 53),(R u53 Z1858 53),Z2594⟩,⟨⟨(R u65 Z402 65),Z3911,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u121 Z1252 121),Z2064,Z2823⟩,⟨⟨Z579,Z4001,Z579,Z579⟩,Z1439,Z2309,(R Z3209 u122 122)⟩,⟨⟨(R u96 Z784 96),(R Z4129 u107 107),(R u96 Z784 96),(R u96 Z784 96)⟩,(R u96 Z1626 96),Z2410,Z3433⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3823,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1079,(R u6 Z1918 6),(R u56 (R u52 Z2652 52) 56)⟩,⟨⟨Z443,Z3935,Z443,Z443⟩,Z1306,Z2117,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z633,Z4024,Z633,Z633⟩,Z1488,Z2334,Z3291⟩,⟨⟨Z846,Z4151,Z846,Z846⟩,(R u1 Z1655 1),(R Z2457 u44 44),Z3540⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3860,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u7 Z1127 7),Z1952,(R (R u53 Z2726 53) u61 61)⟩,⟨⟨Z481,(R Z3959 u107 107),Z481,Z481⟩,(R u91 Z1373 91),(R Z2167 u122 122),(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u70 Z674 70),Z4047,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u96 Z1518 96),Z2359,Z3323⟩,⟨Z892,(R Z1716 u36 36),Z2484,Z3610⟩⟩⟩,⟨⟨⟨⟨Z35,Z3713,Z35,Z35⟩,(R u52 Z969 52),(R Z1798 u107 107),Z2541⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3895,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u96 Z1194 96),(R u71 Z2003 71),Z2806⟩,⟨⟨Z558,Z3983,Z558,Z558⟩,Z1415,(R u100 Z2269 100),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u71 Z729 71),(R Z4113 u107 107),(R u71 Z729 71),(R u71 Z729 71)⟩,(R u96 Z1569 96),Z2385,Z3388⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3760,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1032,(R Z1874 u5 5),Z2633⟩,⟨⟨(R u65 Z411 65),(R Z3919 u107 107),(R u65 Z411 65),(R u65 Z411 65)⟩,(R u121 Z1260 121),(R u57 Z2074 57),(R (R Z2853 u117 117) u120 120)⟩,⟨⟨Z599,Z4009,Z599,Z599⟩,(R Z1453 u61 61),Z2317,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u1 Z798 1),Z4133,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u96 Z1632 96),Z2418,Z3443⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3829,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u70 Z1093 70),(R u6 Z1924 6),(R u56 (R u52 Z2660 52) 56)⟩,⟨⟨Z454,Z3940,Z454,Z454⟩,(R Z1317 u122 122),(R (R Z2138 u44 44) u58 58),(R u121 Z2938 121)⟩,⟨⟨(R u6 Z642 6),Z4030,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1500,Z2339,(R u96 Z3297 96)⟩,⟨⟨Z856,Z4157,Z856,Z856⟩,(R u65 Z1673 65),(R (R Z2461 u44 44) u64 64),Z3564⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3866,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u71 Z1139 71),(R u7 Z1967 7),(R u56 (R u53 Z2756 53) 56)⟩,⟨⟨Z501,Z3963,Z501,Z501⟩,Z1390,Z2188,Z3097⟩,⟨⟨Z686,Z4054,Z686,Z686⟩,(R u96 Z1523 96),Z2363,Z3333⟩,⟨Z898,Z1725,Z2488,Z3632⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2476677 ok2476677)
