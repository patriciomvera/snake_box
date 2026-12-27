import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2438390 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 68727060930637) (lf 286739) (lf 286739)) (node (lf 828759099802157192) (lf 3375425) (lf 828759099802157192) (lf 828759099802157192)) (lf 35738356211759) (lf 14698569923)) (node (node (lf 1237015) (lf 9445818464107209818288) (lf 1237015) (lf 1237015)) (node (lf 12819226791) (lf 3285391) (lf 12819226791) (lf 12819226791)) (lf 141300197630113) (lf 136904298930389)) (node (node (lf 2214830107) (lf 1153061708850118846) (lf 2214830107) (lf 2214830107)) (node (lf 101716973625493) (lf 139650057355316) (lf 101716973625493) (lf 101716973625493)) (lf 1646665) (lf 123710025195727)) (node (node (lf 11476967587) (lf 3293461) (lf 11476967587) (lf 11476967587)) (node (lf 11584834534455803985946) (lf 1753174) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 5436465227) (lf 59930162520101))) (node (node (node (lf 1679517) (lf 132507057823917) (lf 1679517) (lf 1679517)) (node (lf 129204361715875) (lf 3260747) (lf 129204361715875) (lf 129204361715875)) (lf 106115691405487) (lf 972894631594852500)) (node (node (lf 963870386419851410) (lf 16712130743) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 132503030849709) (lf 3506553) (lf 132503030849709) (lf 132503030849709)) (lf 6644392003) (lf 12765570287955624935450)) (node (node (lf 12684861589) (lf 141304224751809) (lf 12684861589) (lf 12684861589)) (node (lf 105015642742935) (lf 109963645616186) (lf 105015642742935) (lf 105015642742935)) (lf 972891882211819716) (lf 8265145767599913156766)) (node (node (lf 10773348923201055662114) (lf 3293473) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 846779546229620890) (lf 128657893703776) (lf 846779546229620890) (lf 846779546229620890)) (lf 14966972619) (lf 8121000009))) (node (node (node (lf 1812127763) (lf 69826572574767) (lf 1812127763) (lf 1812127763)) (node (lf 7315365933) (lf 3359063) (lf 7315365933) (lf 7315365933)) (lf 9371810785588751548590) (lf 135804116066455)) (node (node (lf 14564139157) (lf 140754200232120) (lf 14564139157) (lf 14564139157)) (node (lf 3557187603) (lf 3506559) (lf 3557187603) (lf 3557187603)) (lf 55531042054213) (lf 51133398294605)) (node (node (lf 14966595743) (lf 3195139) (lf 14966595743) (lf 14966595743)) (node (lf 66524816023605) (lf 123158187999296) (lf 66524816023605) (lf 66524816023605)) (lf 120410416455883) (lf 12986944728738600452128)) (node (node (lf 25841275035683) (lf 3309867) (lf 25841275035683) (lf 25841275035683)) (node (lf 68723839311901) (lf 131957099724906) (lf 68723839311901) (lf 68723839311901)) (lf 114912858317001) (lf 61030076801067))) (node (node (node (lf 29139004465171) (lf 1974385) (lf 29139004465171) (lf 29139004465171)) (node (lf 4228259887) (lf 3440993) (lf 4228259887) (lf 4228259887)) (lf 11806208975238511067168) (lf 66526426865737)) (node (node (lf 10404368998033204142098) (lf 69826438225983) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1482805) (lf 138549740404776) (lf 1482805) (lf 1482805)) (lf 1026937276696404162) (lf 69825498701915)) (node (node (lf 123708011454623) (lf 3178765) (lf 123708011454623) (lf 123708011454623)) (node (lf 136902151184565) (lf 136352864600136) (lf 136902151184565) (lf 136902151184565)) (lf 7315497035) (lf 6778806339)) (node (node (lf 2751782949) (lf 3424567) (lf 2751782949) (lf 2751782949)) (lf 139101174472885) (lf 6107603027) (lf 1071986469458690250)))) (node (node (node (node (lf 1335443) (lf 110016382146554406048989228) (lf 1335443) (lf 1335443)) (node (lf 32438613270563) (lf 3547567) (lf 32438613270563) (lf 32438613270563)) (lf 69823350956063) (lf 48933972369429)) (node (node (lf 1252030385236402194) (lf 811059) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 1450033) (lf 3359091) (lf 1450033) (lf 1450033)) (lf 9445602264933595480224) (lf 16711885013)) (node (node (lf 2214830101) (lf 141304359002361) (lf 2214830101) (lf 2214830101)) (node (lf 828761849185206420) (lf 116560447045686) (lf 828761849185206420) (lf 828761849185206420)) (lf 48933703852103) (lf 140202833862871)) (node (node (lf 12013854883) (lf 3227927) (lf 12013854883) (lf 12013854883)) (node (lf 105016045559979) (lf 138552827412566) (lf 105016045559979) (lf 105016045559979)) (lf 5302214727) (lf 130307497681093))) (node (node (node (lf 647199) (lf 139104127590573) (lf 647199) (lf 647199)) (node (lf 1053937981860438178) (lf 3457359) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 106115691372703) (lf 52232775720983)) (node (node (lf 14563860629) (lf 1144050661371592886) (lf 14563860629) (lf 14563860629)) (node (lf 106114751766697) (lf 3375485) (lf 106114751766697) (lf 106114751766697)) (lf 15235326147) (lf 122610245066907)) (node (node (lf 2214846487) (lf 141303956250849) (lf 2214846487) (lf 2214846487)) (node (lf 9076653869361651925142) (lf 123157785346106) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 972891882211819656) (lf 9371950412022486253726)) (node (node (lf 99517413499043) (lf 3227941) (lf 99517413499043) (lf 99517413499043)) (node (lf 35738222026797) (lf 139653010145376) (lf 35738222026797) (lf 35738222026797)) (lf 16040845519) (lf 8121098281))) (node (node (node (lf 5570256915) (lf 140203907735787) (lf 5570256915) (lf 5570256915)) (node (lf 12684992683) (lf 3178841) (lf 12684992683) (lf 12684992683)) (lf 9371806279240076607646) (lf 9076770979996205891734)) (node (node (lf 14564139145) (lf 208915598770236) (lf 14564139145) (lf 14564139145)) (node (lf 3959840803) (lf 102265856147496) (lf 3959840803) (lf 3959840803)) (lf 112713432342723) (lf 68725718605853)) (node (node (lf 12819095703) (lf 3293443) (lf 12819095703) (lf 12819095703)) (node (lf 106115288719541) (lf 131954281152576) (lf 106115288719541) (lf 106115288719541)) (lf 129207314784459) (lf 141302345490641)) (node (node (lf 1324083581899038754) (lf 3440943) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 95509714830349899919622172) (lf 136355548954736) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 132506252353743) (lf 13355938164705535279146))) (node (node (node (lf 1243039678521843730) (lf 7584194641) (lf 1243039678521843730) (lf 1243039678521843730)) (node (lf 7449468971) (lf 3228003) (lf 7449468971) (lf 7449468971)) (lf 106115691389105) (lf 12691900407449987498056)) (node (node (lf 102814874558611) (lf 1720444884026638398) (lf 102814874558611) (lf 102814874558611)) (node (lf 29140480991253) (lf 105565196386356) (lf 29140480991253) (lf 29140480991253)) (lf 47834058006599) (lf 53332690001951)) (node (node (lf 15101075617) (lf 3293453) (lf 15101075617) (lf 15101075617)) (node (lf 12953526441) (lf 119860995244116) (lf 12953526441) (lf 12953526441)) (lf 6241755205) (lf 13060772240729089523746)) (node (node (lf 2751766537) (lf 3227961) (lf 2751766537) (lf 2751766537)) (lf 139100905971869) (lf 5839151171) (lf 1071985919098699946)))) (node (node (node (node (lf 17717329929) (lf 132507057873069) (lf 17717329929) (lf 17717329929)) (node (lf 58827831861283) (lf 3342661) (lf 58827831861283) (lf 58827831861283)) (lf 69823216705583) (lf 12544200349672429731908)) (node (node (lf 14429642899) (lf 2023635) (lf 14429642899) (lf 14429642899)) (node (lf 62126769446959) (lf 3506547) (lf 62126769446959) (lf 62126769446959)) (lf 4765294659) (lf 16711885001)) (node (node (lf 6241361941) (lf 141304358969585) (lf 6241361941) (lf 6241361941)) (node (lf 34638441930775) (lf 125356540198966) (lf 34638441930775) (lf 34638441930775)) (lf 99135164195684672269221896) (lf 122610245099727)) (node (node (lf 8338730055520019054755) (lf 3195163) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 103916399583387) (lf 1785946) (lf 103916399583387) (lf 103916399583387)) (lf 7449731143) (lf 129757741859012))) (node (node (node (lf 1695903) (lf 9298240007368015970476) (lf 1695903) (lf 1695903)) (node (lf 3020251173) (lf 3342673) (lf 3020251173) (lf 3020251173)) (lf 105015911309487) (lf 12617996333166656897046)) (node (node (lf 12416376969) (lf 141303956299961) (lf 12416376969) (lf 12416376969)) (node (lf 864788446912544936) (lf 3473789) (lf 864788446912544936) (lf 864788446912544936)) (lf 14161633475) (lf 122060489244826)) (node (node (lf 4228112411) (lf 9482770506747171700960) (lf 4228112411) (lf 4228112411)) (node (lf 1515577) (lf 131953878499386) (lf 1515577) (lf 1515577)) (lf 50032947060803) (lf 53332690018385)) (node (node (lf 125905692598437) (lf 3227943) (lf 125905692598437) (lf 125905692598437)) (node (lf 33539064504349) (lf 136354743648356) (lf 33539064504349) (lf 33539064504349)) (lf 53331750412361) (lf 1621357445216010280))) (node (node (node (lf 14161191059) (lf 140203907735727) (lf 14161191059) (lf 14161191059)) (node (lf 15906250925) (lf 3440987) (lf 15906250925) (lf 15906250925)) (lf 35738356228129) (lf 53332287348821)) (node (node (lf 972878684649324680) (lf 1711436585126035516) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 12148170915) (lf 117659019165736) (lf 12148170915) (lf 12148170915)) (lf 125907840311491) (lf 68725987057741)) (node (node (lf 1318945) (lf 3449251) (lf 1318945) (lf 1318945)) (node (lf 106115288719529) (lf 116561655005256) (lf 106115288719529) (lf 106115288719529)) (lf 129207314768067) (lf 1153045214564909264)) (node (node (lf 100617059377319) (lf 3375413) (lf 100617059377319) (lf 100617059377319)) (node (lf 139101174472891) (lf 139654620758136) (lf 139101174472891) (lf 139101174472891)) (lf 132506252353737) (lf 131407546245323))) (node (node (node (lf 99516339626131) (lf 132507192107185) (lf 99516339626131) (lf 99516339626131)) (node (lf 91277957943850287122169894) (lf 3178857) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 141300197744817) (lf 14564384981)) (node (node (lf 120407194820755) (lf 141304358953151) (lf 120407194820755) (lf 120407194820755)) (node (lf 11363464596172608782356) (lf 119858847760436) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 113812943986883) (lf 69825364451415)) (node (node (lf 2885984291) (lf 3244303) (lf 2885984291) (lf 2885984291)) (node (lf 9150449853405433594024) (lf 128657088397396) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 14027432139) (lf 15772442819)) (node (node (lf 92919941079177) (lf 3440955) (lf 92919941079177) (lf 92919941079177)) (lf 9298023808194401632412) (lf 102157552558725185994768402) (lf 62129722712141)))) (node (node (node (node (lf 630813) (lf 139104127639757) (lf 630813) (lf 630813)) (node (lf 102815948431523) (lf 3342663) (lf 102815948431523) (lf 102815948431523)) (lf 96111964126363120197550110) (lf 119311307530389)) (node (node (lf 100615985488019) (lf 1728691) (lf 100615985488019) (lf 100615985488019)) (node (lf 62126769446953) (lf 3408249) (lf 62126769446953) (lf 62126769446953)) (lf 5033746499) (lf 51133398278171)) (node (node (lf 10537361557) (lf 141304358904001) (lf 10537361557) (lf 10537361557)) (node (lf 11437233557518980268054) (lf 136351656640566) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 119311039013063) (lf 140202699612319)) (node (node (lf 29140078370853) (lf 3490077) (lf 29140078370853) (lf 29140078370853)) (node (lf 102816351084699) (lf 138553095848026) (lf 102816351084699) (lf 102816351084699)) (lf 14027448519) (lf 129757741613220))) (node (node (node (lf 1543675923) (lf 69826572574827) (lf 1543675923) (lf 1543675923)) (node (lf 4094042157) (lf 3391829) (lf 4094042157) (lf 4094042157)) (lf 140200551866527) (lf 135804653084887)) (node (node (lf 12416458901) (lf 140754200477880) (lf 12416458901) (lf 12416458901)) (node (lf 1466419) (lf 3383707) (lf 1466419) (lf 1466419)) (lf 46734143692867) (lf 53332555817045)) (node (node (lf 6375858207) (lf 9482770504547611443392) (lf 6375858207) (lf 6375858207)) (node (lf 35737953558569) (lf 109964048269376) (lf 35737953558569) (lf 35737953558569)) (lf 58829979639883) (lf 53332555800609)) (node (node (lf 1026915284316102818) (lf 3162411) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 35738221977645) (lf 1966192) (lf 35738221977645) (lf 35738221977645)) (lf 62128917192781) (lf 61030211084331))) (node (node (node (lf 12013756563) (lf 1144046262788374702) (lf 12013756563) (lf 12013756563)) (node (lf 8707709976289488486564) (lf 3318163) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 35737953509409) (lf 66526963769431)) (node (node (lf 50031738724379) (lf 17181941948) (lf 50031738724379) (lf 50031738724379)) (node (lf 12282388627) (lf 1376296) (lf 12282388627) (lf 12282388627)) (lf 125908377215173) (lf 105180088500219139439820828)) (node (node (lf 1297089471455674396) (lf 3383707) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 136901614297257) (lf 125357748158536) (lf 136901614297257) (lf 136901614297257)) (lf 1679437) (lf 9445746397715736690848)) (node (node (lf 100067236446375) (lf 3506485) (lf 100067236446375) (lf 100067236446375)) (lf 139100906021037) (lf 1080987069898670280) (lf 130307900137643))) (node (node (node (lf 14295474325) (lf 141303419117745) (lf 14295474325) (lf 14295474325)) (node (lf 16040468655) (lf 3457387) (lf 16040468655) (lf 16040468655)) (lf 106115557105825) (lf 136903762043081)) (node (node (lf 981871590655615122) (lf 140204310388959) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 103915996995749) (lf 128654940913716) (lf 103915996995749) (lf 103915996995749)) (lf 113263121064130) (lf 69825364418639)) (node (node (lf 6644097059) (lf 3178773) (lf 6644097059) (lf 6644097059)) (node (lf 33539064422427) (lf 139652204838996) (lf 33539064422427) (lf 33539064422427)) (lf 15906513101) (lf 7315693667)) (node (node (lf 828759099802173604) (lf 3162431) (lf 828759099802173604) (lf 828759099802173604)) (lf 35738356244535) (lf 14295916691) (lf 68726792478797))))) (node (node (node (node (node (lf 548883) (lf 68727060930605) (lf 548883) (lf 548883)) (node (lf 1400875) (lf 3408193) (lf 1400875) (lf 1400875)) (lf 35738356211743) (lf 14698569875)) (node (node (lf 30238650327059) (lf 1153054011731607728) (lf 30238650327059) (lf 30238650327059)) (node (lf 16040452263) (lf 3309935) (lf 16040452263) (lf 16040452263)) (lf 7121298999747529801888) (lf 15101272277)) (node (node (lf 1946378261) (lf 1153061708849987774) (lf 1946378261) (lf 1946378261)) (node (lf 103915996881045) (lf 102266795671606) (lf 103915996881045) (lf 103915996881045)) (lf 44535120453701) (lf 140202833862875)) (node (node (lf 12013838499) (lf 3326229) (lf 12013838499) (lf 12013838499)) (node (lf 11584825526706189451290) (lf 128657222615126) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 5436465223) (lf 7315693637))) (node (node (node (lf 1679533) (lf 139104396091597) (lf 1679533) (lf 1679533)) (node (lf 129205167055019) (lf 3342667) (lf 129205167055019) (lf 129205167055019)) (lf 106115691405471) (lf 117112082825364)) (node (node (lf 10805764245) (lf 17114783959) (lf 10805764245) (lf 10805764245)) (node (lf 106114751783081) (lf 3539321) (lf 106114751783081) (lf 106114751783081)) (lf 13356277955) (lf 12765561280206010400794)) (node (node (lf 846764701413228692) (lf 141304224686305) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 135801968320663) (lf 116560715481146) (lf 135801968320663) (lf 135801968320663)) (lf 7969930299079227113608) (lf 9371954918371161194654)) (node (node (lf 95119098552483) (lf 3326241) (lf 95119098552483) (lf 95119098552483)) (node (lf 855786745484361882) (lf 131956428636256) (lf 855786745484361882) (lf 855786745484361882)) (lf 16040714443) (lf 8120999977))) (node (node (node (lf 3422740499) (lf 69826438324303) (lf 3422740499) (lf 3422740499)) (node (lf 90673421238059478307651620) (lf 3408215) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 9371810785588751548574) (lf 9076798002144061571270)) (node (node (lf 12416458889) (lf 2072701) (lf 12416458889) (lf 12416458889)) (node (lf 3959873587) (lf 3539327) (lf 3959873587) (lf 3959873587)) (lf 55531042086981) (lf 68725718605909)) (node (node (lf 10671579287) (lf 3219847) (lf 10671579287) (lf 10671579287)) (node (lf 66524279119913) (lf 125357211287616) (lf 66524279119913) (lf 66524279119913)) (lf 129206509478091) (lf 12986944728738332016672)) (node (node (lf 30239321546787) (lf 3440941) (lf 30239321546787) (lf 30239321546787)) (node (lf 68723570810925) (lf 136355146301546) (lf 68723570810925) (lf 68723570810925)) (lf 123709085573325) (lf 58830516477995))) (node (node (node (lf 46732801122323) (lf 7584211053) (lf 46732801122323) (lf 46732801122323)) (node (lf 7449485359) (lf 3490145) (lf 7449485359) (lf 7449485359)) (lf 11806208974138999439392) (lf 66526963769417)) (node (node (lf 87421711769747) (lf 210015244632158) (lf 87421711769747) (lf 87421711769747)) (node (lf 33538930286643) (lf 139649252048936) (lf 33538930286643) (lf 33538930286643)) (lf 1026937276964839618) (lf 53332690034719)) (node (node (lf 12953329821) (lf 3195149) (lf 12953329821) (lf 12953329821)) (node (lf 12416622761) (lf 138551887888456) (lf 12416622761) (lf 12416622761)) (lf 5436448837) (lf 6778806307)) (node (node (lf 3288670247) (lf 3522871) (lf 3288670247) (lf 3288670247)) (lf 139101174472877) (lf 5704933443) (lf 1071986469458690218)))) (node (node (node (node (lf 1597587) (lf 132507057873125) (lf 1597587) (lf 1597587)) (node (lf 58827831877675) (lf 3178821) (lf 58827831877675) (lf 58827831877675)) (lf 34638576148527) (lf 51132995624981)) (node (node (lf 1252047977422446610) (lf 679987) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 26941189365801) (lf 3391859) (lf 26941189365801) (lf 26941189365801)) (lf 9445602264933327044768) (lf 136904298930377)) (node (node (lf 4093911069) (lf 141304359002353) (lf 4093911069) (lf 4093911069)) (node (lf 846776247694688404) (lf 117659958689846) (lf 846776247694688404) (lf 846776247694688404)) (lf 5436416071) (lf 123710025162911)) (node (node (lf 15235080355) (lf 3277079) (lf 15235080355) (lf 15235080355)) (node (lf 105016045559963) (lf 139652339056726) (lf 105016045559963) (lf 105016045559963)) (lf 6375989323) (lf 130307497681061))) (node (node (node (lf 647215) (lf 9298240007368016167116) (lf 647215) (lf 647215)) (node (lf 1053944579064430763) (lf 3490127) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 140200686117047) (lf 52232641470487)) (node (node (lf 10805764233) (lf 2039929) (lf 10805764233) (lf 10805764233)) (node (lf 132503030833321) (lf 3391869) (lf 132503030833321) (lf 132503030833321)) (lf 13624729795) (lf 122610245001371)) (node (node (lf 4228128799) (lf 141303956250817) (lf 4228128799) (lf 4228128799)) (node (lf 9076626847213796245654) (lf 125356808634426) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 972891882211803272) (lf 1843297)) (node (node (lf 125905692565667) (lf 3309861) (lf 125905692565667) (lf 125905692565667)) (node (lf 35738222026781) (lf 1867876) (lf 35738222026781) (lf 35738222026781)) (lf 8781650092566125297862) (lf 7583899689))) (node (node (node (lf 10134659219) (lf 132507192090831) (lf 10134659219) (lf 10134659219)) (node (lf 15906218155) (lf 3277145) (lf 15906218155) (lf 15906218155)) (lf 1581121) (lf 9076798002144061472918)) (node (node (lf 828750302433935496) (lf 208915598639164) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 3959840787) (lf 105564391079976) (lf 3959840787) (lf 3959840787)) (lf 117111478853827) (lf 53332555767885)) (node (node (lf 14966579351) (lf 3326211) (lf 14966579351) (lf 14966579351)) (node (lf 101717107974313) (lf 136352327729216) (lf 101717107974313) (lf 101717107974313)) (lf 120410416439491) (lf 123710025113761)) (node (node (lf 1324087980348203042) (lf 3178801) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 106115557187765) (lf 138554572243056) (lf 106115557187765) (lf 106115557187765)) (lf 123709085556937) (lf 13355929156955920744490))) (node (node (node (lf 10537312403) (lf 13577312605488510795824) (lf 10537312403) (lf 10537312403)) (node (lf 4228243495) (lf 3309923) (lf 4228243495) (lf 4228243495)) (lf 106115691389089) (lf 123709622509781)) (node (node (lf 120407060603027) (lf 1720444884026638398) (lf 120407060603027) (lf 120407060603027)) (node (lf 33538930286613) (lf 109963242962996) (lf 33538930286613) (lf 33538930286613)) (lf 47834057990211) (lf 69825498701903)) (node (node (lf 1008911880453079196) (lf 3326221) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 136902151184553) (lf 123159530176596) (lf 136902151184553) (lf 136902151184553)) (lf 7315497029) (lf 15772459235)) (node (node (lf 3825606697) (lf 3277113) (lf 3825606697) (lf 3825606697)) (lf 7084401006900703232156) (lf 5839151123) (lf 1941613)))) (node (node (node (node (lf 13490266249) (lf 139104127639781) (lf 13490266249) (lf 13490266249)) (node (lf 10994736874783114616866) (lf 3162439) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 69823216705567) (lf 12544200349672429731860)) (node (node (lf 12282224791) (lf 2023603) (lf 12282224791) (lf 12282224791)) (node (lf 35737416605737) (lf 3539315) (lf 35737416605737) (lf 35737416605737)) (lf 5033730115) (lf 9150593986187843240136)) (node (node (lf 6241624093) (lf 141304358969569) (lf 6241624093) (lf 6241624093)) (node (lf 34638307680279) (lf 1490998) (lf 34638307680279) (lf 34638307680279)) (lf 114912455614661) (lf 140202699612375)) (node (node (lf 1351717) (lf 3244315) (lf 1351717) (lf 1351717)) (node (lf 105015911276715) (lf 128657491050586) (lf 105015911276715) (lf 105015911276715)) (lf 7449862223) (lf 129757741858980))) (node (node (node (lf 1695919) (lf 9298226494919463764140) (lf 1695919) (lf 1695919)) (node (lf 4094009387) (lf 3227987) (lf 4094009387) (lf 4094009387)) (lf 105015911309471) (lf 12617969311018801217558)) (node (node (lf 14563860617) (lf 136905775325369) (lf 14563860617) (lf 14563860617)) (node (lf 1080961229026328744) (lf 3506557) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 15235375299) (lf 122060489179290)) (node (node (lf 6375596059) (lf 9482770506747171700928) (lf 6375596059) (lf 6375596059)) (node (lf 35737953558581) (lf 136351925076026) (lf 35737953558581) (lf 35737953558581)) (lf 58829040083011) (lf 53332690018337)) (node (node (lf 125906229469349) (lf 3309863) (lf 125906229469349) (lf 125906229469349)) (node (lf 68723570860085) (lf 138553766936676) (lf 68723570860085) (lf 68723570860085)) (lf 62128917192783) (lf 1925227))) (node (node (node (lf 10403111059) (lf 140203773485263) (lf 10403111059) (lf 10403111059)) (node (lf 12684992677) (lf 3490139) (lf 12684992677) (lf 12684992677)) (lf 35738356162593) (lf 48934106603593)) (node (node (lf 972878685320429704) (lf 141304224653501) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 12148170899) (lf 119858042454056) (lf 12148170899) (lf 12148170899)) (lf 125908377182403) (lf 68725987057693)) (node (node (lf 53330676293663) (lf 3482023) (lf 53330676293663) (lf 53330676293663)) (node (lf 12953526455) (lf 117661166649416) (lf 12953526455) (lf 12953526455)) (lf 981897982156300482) (lf 1013431976446263456)) (node (node (lf 100617059360931) (lf 3391797) (lf 100617059360931) (lf 100617059360931)) (node (lf 103916399665325) (lf 139654889193596) (lf 103916399665325) (lf 103916399665325)) (lf 1008921229322191048) (lf 131407546245291))) (node (node (node (lf 117108525670547) (lf 132507191877809) (lf 117108525670547) (lf 117108525670547)) (node (lf 11879702699) (lf 3309929) (lf 11879702699) (lf 11879702699)) (lf 141300197744801) (lf 123709622509769)) (node (node (lf 120409073901723) (lf 141304358887647) (lf 120409073901723) (lf 120409073901723)) (node (lf 11363446580124630417428) (lf 123157382692916) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 118210990497987) (lf 52232909938719)) (node (node (lf 6644080675) (lf 3260687) (lf 6644080675) (lf 6644080675)) (node (lf 1531963) (lf 131955623329876) (lf 1531963) (lf 1531963)) (lf 13758980293) (lf 15772442787)) (node (node (lf 97318121824393) (lf 3506491) (lf 97318121824393) (lf 97318121824393)) (lf 9298010295745849426076) (lf 14430150867) (lf 62129722712109)))) (node (node (node (node (lf 630829) (lf 139104127639725) (lf 630829) (lf 630829)) (node (lf 129204227498147) (lf 3424585) (lf 129204227498147) (lf 129204227498147)) (lf 96114251527134608588390430) (lf 119311307415701)) (node (node (lf 118208171532435) (lf 135255098540210) (lf 118208171532435) (lf 118208171532435)) (node (lf 11216124826914795126824) (lf 3424633) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 5570617411) (lf 52232909905947)) (node (node (lf 12684861595) (lf 141304358772929) (lf 12684861595) (lf 12684861595)) (node (lf 11437260579666835849238) (lf 138550679928886) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 114912455614601) (lf 140202699579599)) (node (node (lf 55528894308389) (lf 3178785) (lf 55528894308389) (lf 55528894308389)) (node (lf 855787295844221098) (lf 139652607492186) (lf 855787295844221098) (lf 855787295844221098)) (lf 14966989007) (lf 8121098341))) (node (node (node (lf 1812111379) (lf 62129856929871) (lf 1812111379) (lf 1812111379)) (node (lf 7315267629) (lf 3424597) (lf 7315267629) (lf 7315267629)) (lf 140200551833775) (lf 135804250415255)) (node (node (lf 14563942549) (lf 1153058410315055288) (lf 14563942549) (lf 14563942549)) (node (lf 3691421747) (lf 3408255) (lf 3691421747) (lf 3691421747)) (lf 46734412128323) (lf 53332555817037)) (node (node (lf 10805829787) (lf 9482761497348356702400) (lf 10805829787) (lf 10805829787)) (node (lf 66524816023607) (lf 116561118134336) (lf 66524816023607) (lf 66524816023607)) (lf 58829979607107) (lf 53332555735073)) (node (node (lf 1026919682631049378) (lf 3195179) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 35738221977629) (lf 2031736) (lf 35738221977629) (lf 35738221977629)) (lf 62128917192777) (lf 59930565173323))) (node (node (node (lf 14161240211) (lf 1080995317913600174) (lf 14161240211) (lf 14161240211)) (node (lf 1433647) (lf 3342687) (lf 1433647) (lf 1433647)) (lf 11806208975238779568176) (lf 66526426882121)) (node (node (lf 50031738740763) (lf 16980476092) (lf 50031738740763) (lf 50031738740763)) (node (lf 12550824099) (lf 128654135607336) (lf 12550824099) (lf 12550824099)) (lf 125908377247941) (lf 1826911)) (node (node (lf 10805829789) (lf 3178761) (lf 10805829789) (lf 10805829789)) (node (lf 16711622839) (lf 1638472) (lf 16711622839) (lf 16711622839)) (lf 5436448843) (lf 1153045214162190496)) (node (node (lf 100067236438178) (lf 3522869) (lf 100067236438178) (lf 100067236438178)) (lf 139100906021021) (lf 1080987069898653896) (lf 131407411962027))) (node (node (node (lf 14295670933) (lf 1153054011731837136) (lf 14295670933) (lf 14295670933)) (node (lf 11745452199) (lf 3309933) (lf 11745452199) (lf 11745452199)) (lf 141300197728433) (lf 14564384969)) (node (node (lf 981886983952629915) (lf 140204310388927) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 99517816152213) (lf 131953475846196) (lf 99517816152213) (lf 99517816152213)) (lf 117661167575234) (lf 69825364418591)) (node (node (lf 6644129827) (lf 3195157) (lf 6644129827) (lf 6644129827)) (node (lf 34638576115739) (lf 119861129461846) (lf 34638576115739) (lf 34638576115739)) (lf 15906480325) (lf 6778806341)) (node (node (lf 792726454291169416) (lf 3277119) (lf 792726454291169416) (lf 792726454291169416)) (lf 35738356244527) (lf 14698602707) (lf 68726792478765))))) (node (node (node (node (node (lf 548899) (lf 68726792429645) (lf 548899) (lf 548899)) (node (lf 32438747504683) (lf 3440961) (lf 32438747504683) (lf 32438747504683)) (lf 69823350956087) (lf 8043744303020015894674)) (node (node (lf 47832446984211) (lf 1153054011597390000) (lf 47832446984211) (lf 47832446984211)) (node (lf 16040583343) (lf 3457393) (lf 16040583343) (lf 16040583343)) (lf 9445602264933595545776) (lf 136903762026697)) (node (node (lf 4093878299) (lf 1153061708313116862) (lf 4093878299) (lf 4093878299)) (node (lf 846777897163571364) (lf 105565330604086) (lf 846777897163571364) (lf 846777897163571364)) (lf 48933166964805) (lf 123710025195679)) (node (node (lf 15235063971) (lf 3162391) (lf 15235063971) (lf 15235063971)) (node (lf 11584834533905444192282) (lf 131955757547606) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 6376005711) (lf 7315693605))) (node (node (node (lf 13691617436) (lf 139104396091565) (lf 13691617436) (lf 13691617436)) (node (lf 129205167022243) (lf 3391821) (lf 129205167022243) (lf 129205167022243)) (lf 140200686117051) (lf 118761551593620)) (node (node (lf 10134659209) (lf 17114783927) (lf 10134659209) (lf 10134659209)) (node (lf 132503030849705) (lf 3187075) (lf 132503030849705) (lf 132503030849705)) (lf 13624713411) (lf 12765570287405265141786)) (node (node (lf 1302559) (lf 141304224686273) (lf 1302559) (lf 1302559)) (node (lf 7010591510958326464662) (lf 117660227125306) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 936859236700815496) (lf 9371954918371161129118)) (node (node (lf 99517145063587) (lf 3522851) (lf 99517145063587) (lf 99517145063587)) (node (lf 1548349) (lf 136354475212896) (lf 1548349) (lf 1548349)) (lf 14966972615) (lf 6778593321))) (node (node (node (lf 5570224147) (lf 69826438324271) (lf 5570224147) (lf 5570224147)) (node (lf 11879686315) (lf 3424599) (lf 11879686315) (lf 11879686315)) (lf 9371810785588751483038) (lf 8191327264458147414166)) (node (node (lf 14563942537) (lf 68726792364093) (lf 14563942537) (lf 14563942537)) (node (lf 3691405347) (lf 98967321215016) (lf 3691405347) (lf 3691405347)) (lf 11953940561512800755778) (lf 51133398294557)) (node (node (lf 12819095707) (lf 3227907) (lf 12819095707) (lf 12819095707)) (node (lf 66524816023593) (lf 1572928) (lf 66524816023593) (lf 66524816023593)) (lf 120410282221763) (lf 12986944727638820388896)) (node (node (lf 30239724216359) (lf 3457325) (lf 30239724216359) (lf 30239724216359)) (node (lf 68723570810909) (lf 138554169589866) (lf 68723570810909) (lf 68723570810909)) (lf 123709085573321) (lf 13355938164705535475786))) (node (node (node (lf 46732801187861) (lf 7584211025) (lf 46732801187861) (lf 46732801187861)) (node (lf 3154468903) (lf 3514795) (lf 3154468903) (lf 3154468903)) (lf 106115691421857) (lf 12691792317210438565960)) (node (node (lf 102815008792731) (lf 210015244632126) (lf 102815008792731) (lf 102815008792731)) (node (lf 31339638579221) (lf 100067638165556) (lf 31339638579221) (lf 31339638579221)) (lf 1630279) (lf 53332690001999)) (node (node (lf 15100813469) (lf 3244301) (lf 15100813469) (lf 15100813469)) (node (lf 136901614280873) (lf 139651399532616) (lf 136901614280873) (lf 136901614280873)) (lf 6241787981) (lf 7181459523)) (node (node (lf 3288670245) (lf 3178809) (lf 3288670245) (lf 3288670245)) (lf 139101174472861) (lf 5704933395) (lf 1071986469458493610)))) (node (node (node (node (lf 1597603) (lf 139104396091627) (lf 1597603) (lf 1597603)) (node (lf 32438747488291) (lf 3195205) (lf 32438747488291) (lf 32438747488291)) (lf 34638576148511) (lf 46734814781461)) (node (node (lf 10671546515) (lf 203416228479026) (lf 10671546515) (lf 10671546515)) (node (lf 35737416622125) (lf 3424627) (lf 35737416622125) (lf 35737416622125)) (lf 9445602263833815416992) (lf 15101272265)) (node (node (lf 6241394717) (lf 141304359002337) (lf 6241394717) (lf 6241394717)) (node (lf 846777897163456660) (lf 119858981978166) (lf 846777897163456660) (lf 846777897163456660)) (lf 5436416069) (lf 140202833862863)) (node (node (lf 12013887651) (lf 3326231) (lf 12013887651) (lf 12013887651)) (node (lf 103916399648939) (lf 123159932829786) (lf 103916399648939) (lf 103916399648939)) (lf 7449731147) (lf 125909316706469))) (node (node (node (lf 148439304618014) (lf 9298240007368016167084) (lf 148439304618014) (lf 148439304618014)) (node (lf 1417261) (lf 3178833) (lf 1417261) (lf 1417261)) (lf 140200686117039) (lf 12617996333166656897094)) (node (node (lf 12416458903) (lf 206716306915384) (lf 12416458903) (lf 12416458903)) (node (lf 132504104607917) (lf 3416479) (lf 132504104607917) (lf 132504104607917)) (lf 14161600707) (lf 120410684874907)) (node (node (lf 6375612447) (lf 141303956119745) (lf 6375612447) (lf 6375612447)) (node (lf 9076653869361651826838) (lf 1523770) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1663051) (lf 53332690051161)) (node (node (lf 125906229436579) (lf 3162407) (lf 125906229436579) (lf 125906229436579)) (node (lf 68723839311931) (lf 128658162139236) (lf 68723839311931) (lf 68723839311931)) (lf 1712209) (lf 8120770601))) (node (node (node (lf 10403094675) (lf 132507192090799) (lf 10403094675) (lf 10403094675)) (node (lf 11879686309) (lf 3359067) (lf 11879686309) (lf 11879686309)) (lf 35738356260921) (lf 9076798001593970114710)) (node (node (lf 972865490509791368) (lf 1711436585126035516) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 12282405043) (lf 109962437656616) (lf 12282405043) (lf 12282405043)) (lf 125907571876035) (lf 68725987057749)) (node (node (lf 14966841503) (lf 3350935) (lf 14966841503) (lf 14966841503)) (node (lf 12416639157) (lf 138551351017536) (lf 12416639157) (lf 12416639157)) (lf 129206509461699) (lf 141302345490593)) (node (node (lf 96218610196643) (lf 3244337) (lf 96218610196643) (lf 96218610196643)) (node (lf 106115557187757) (lf 139654083887216) (lf 106115557187757) (lf 106115557187757)) (lf 132505178579145) (lf 13355938164155175485482))) (node (node (node (lf 12147925139) (lf 141303419363565) (lf 12147925139) (lf 12147925139)) (node (lf 7449468967) (lf 3342691) (lf 7449468967) (lf 7449468967)) (lf 141300197744825) (lf 119311441764553)) (node (node (lf 120409073885339) (lf 141304358953199) (lf 120409073885339) (lf 120409073885339)) (node (lf 33538661720085) (lf 116560312827956) (lf 33538661720085) (lf 33538661720085)) (lf 1468216364308684866) (lf 69825498701855)) (node (node (lf 1335331) (lf 3162383) (lf 1335331) (lf 1335331)) (node (lf 16711688377) (lf 125358553464916) (lf 16711688377) (lf 16711688377)) (lf 7315628109) (lf 15369789635)) (node (node (lf 89462576903014139050622984) (lf 3359035) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 9298023808194401697964) (lf 6107586627) (lf 62129722712165)))) (node (node (node (node (lf 13423149193) (lf 130307900350669) (lf 13423149193) (lf 13423149193)) (node (lf 102816082665643) (lf 3211591) (lf 102816082665643) (lf 102816082665643)) (lf 69823216672815) (lf 12544182333624451366932)) (node (node (lf 14429708439) (lf 1859795) (lf 14429708439) (lf 14429708439)) (node (lf 62125695672361) (lf 3252619) (lf 62125695672361) (lf 62125695672361)) (lf 5570601027) (lf 1794139)) (node (node (lf 85837127663781805736280084) (lf 141304358969537) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11437260579666835947558) (lf 128655075131446) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 119310502125765) (lf 122610245099679)) (node (node (lf 29139809902627) (lf 3277083) (lf 29139809902627) (lf 29139809902627)) (node (lf 105015911276699) (lf 131956025983066) (lf 105015911276699) (lf 105015911276699)) (lf 100949364644900102929465414) (lf 125909249589412))) (node (node (node (lf 13825851550) (lf 9298240007367613317292) (lf 13825851550) (lf 13825851550)) (node (lf 7315234859) (lf 3277139) (lf 7315234859) (lf 7315234859)) (lf 140200551866551) (lf 12617996333166656798742)) (node (node (lf 14564139159) (lf 141303956054201) (lf 14564139159) (lf 14564139159)) (node (lf 1080969475564880044) (lf 3539325) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 8338874188302428700867) (lf 120410617757850)) (node (node (lf 4228112407) (lf 9482770506747171569856) (lf 4228112407) (lf 4228112407)) (node (lf 31339772813353) (lf 138550948364346) (lf 31339772813353) (lf 31339772813353)) (lf 58829979623499) (lf 53332689952801)) (node (node (lf 125906229502117) (lf 3326247) (lf 125906229502117) (lf 125906229502117)) (node (lf 68723570860077) (lf 139653278580836) (lf 68723570860077) (lf 68723570860077)) (lf 53331750395977) (lf 61030211084387))) (node (node (node (lf 12013723795) (lf 140203773485231) (lf 12013723795) (lf 12013723795)) (node (lf 15906218149) (lf 3277149) (lf 15906218149) (lf 15906218149)) (lf 35738222010401) (lf 66526426882133)) (node (node (lf 972878685320413320) (lf 17181941996) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 12550856883) (lf 123156577386536) (lf 12550856883) (lf 12550856883)) (lf 117111747322053) (lf 68725718556749)) (node (node (lf 53330676293661) (lf 3514795) (lf 53330676293661) (lf 53330676293661)) (node (lf 136902151184567) (lf 119860189937736) (lf 136902151184567) (lf 136902151184567)) (lf 1053955576194228418) (lf 1153045214564909216)) (node (node (lf 95668787273890) (lf 3424565) (lf 95668787273890) (lf 95668787273890)) (lf 103916399665309) (lf 1080978823360118984) (lf 130307900334283))) (node (node (node (lf 117110136283283) (lf 141303419347153) (lf 117110136283283) (lf 117110136283283)) (node (lf 11879702695) (lf 3359083) (lf 11879702695) (lf 11879702695)) (lf 106115557171377) (lf 136904298930391)) (node (node (lf 120409073868947) (lf 141304358887615) (lf 120409073868947) (lf 120409073868947)) (node (lf 11363464594523139899412) (lf 125356405981236) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 118211393167559) (lf 69825364451407)) (node (node (lf 2886000675) (lf 3293455) (lf 2886000675) (lf 2886000675)) (node (lf 34638710399003) (lf 136353669906516) (lf 34638710399003) (lf 34638710399003)) (lf 15906480331) (lf 1053967672365564066)) (node (node (lf 101716705222821) (lf 3522875) (lf 101716705222821) (lf 101716705222821)) (lf 9298023808193998979228) (lf 14698586323) (lf 68726792478821)))) (node (node (node (node (lf 147339658756124) (lf 139104396091621) (lf 147339658756124) (lf 147339658756124)) (node (lf 129205167038635) (lf 3162443) (lf 129205167038635) (lf 129205167038635)) (lf 96114251522628260181950494) (lf 118761551708356)) (node (node (lf 118209782145171) (lf 17114800375) (lf 118209782145171) (lf 118209782145171)) (node (lf 11216124835161333678124) (lf 3449251) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 6644359235) (lf 12765570287955625001034)) (node (node (lf 10805813397) (lf 141304224751857) (lf 10805813397) (lf 10805813397)) (node (lf 11437260579116744491030) (lf 139650191573046) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 119311039013061) (lf 140202699579551)) (node (node (lf 55528894341157) (lf 3211553) (lf 55528894341157) (lf 55528894341157)) (node (lf 855787295844221082) (lf 125359358771296) (lf 855787295844221082) (lf 855787295844221082)) (lf 16040730831) (lf 7584129097))) (node (node (node (lf 3422724115) (lf 62129856929839) (lf 3422724115) (lf 3422724115)) (node (lf 4094009381) (lf 3490133) (lf 4094009381) (lf 4094009381)) (lf 140200551833759) (lf 122609976631447)) (node (node (lf 12416360585) (lf 136905708208312) (lf 12416360585) (lf 12416360585)) (node (lf 3959857203) (lf 3441023) (lf 3959857203) (lf 3959857203)) (lf 55531042021443) (lf 68725987057755)) (node (node (lf 10805829783) (lf 3162371) (lf 10805829783) (lf 10805829783)) (node (lf 66524279136297) (lf 117660629778496) (lf 66524279136297) (lf 66524279136297)) (lf 12175256455500821782594) (lf 12986944728738600517712)) (node (node (lf 1026919682631073957) (lf 3244331) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 68723839311925) (lf 2064508) (lf 68723839311925) (lf 68723839311925)) (lf 12396644407632502292552) (lf 59930565173291))) (node (node (node (lf 7748434236364146507923) (lf 1144046262788145326) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3288719403) (lf 3375457) (lf 3288719403) (lf 3288719403)) (lf 11806208975238779568160) (lf 53332287332425)) (node (node (lf 50031738707987) (lf 140754468831420) (lf 50031738707987) (lf 50031738707987)) (node (lf 12550824083) (lf 131952670539816) (lf 12550824083) (lf 12550824083)) (lf 954875284611965122) (lf 53332690034775)) (node (node (lf 12953329823) (lf 3227913) (lf 12953329823) (lf 12953329823)) (node (lf 106115288703145) (lf 128656283091016) (lf 106115288703145) (lf 106115288703145)) (lf 5167996997) (lf 1859683)) (node (node (lf 1384489) (lf 3359031) (lf 1384489) (lf 1384489)) (lf 106115557138605) (lf 1728595) (lf 131407411765419))) (node (node (node (lf 117110136348821) (lf 1153054011731837104) (lf 117110136348821) (lf 117110136348821)) (node (lf 12819226795) (lf 3342701) (lf 12819226795) (lf 12819226795)) (lf 141300197728417) (lf 16711885015)) (node (node (lf 981886983818403986) (lf 140204310257855) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 103916265447589) (lf 136351522422836) (lf 103916265447589) (lf 103916265447589)) (lf 117661570236615) (lf 105784551419033653416149022)) (node (node (lf 87650737709102135901454371) (lf 3227925) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 11584834534455804051498) (lf 123159664394326) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 1062963875027697860) (lf 6778806309)) (node (node (lf 828755251310133384) (lf 3309887) (lf 828755251310133384) (lf 828755251310133384)) (lf 35738356244511) (lf 14430134467) (lf 68727060930661))))) (node (node (node (node (node (lf 141841429446674) (lf 68726792429613) (lf 141841429446674) (lf 141841429446674)) (node (lf 58827026571307) (lf 3522881) (lf 58827026571307) (lf 58827026571307)) (lf 69823350956079) (lf 1744981)) (node (node (lf 47832447049751) (lf 811091) (lf 47832447049751) (lf 47832447049751)) (node (lf 8781505959783715651750) (lf 3482023) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 9445602264933595545760) (lf 14564368585)) (node (node (lf 6241361947) (lf 1148553160883421374) (lf 6241361947) (lf 6241361947)) (node (lf 846777897163571348) (lf 109963377180726) (lf 846777897163571348) (lf 846777897163571348)) (lf 4899528773) (lf 123710025162959)) (node (node (lf 11476983971) (lf 3211543) (lf 11476983971) (lf 11476983971)) (node (lf 105016045559987) (lf 136353804124246) (lf 105016045559987) (lf 105016045559987)) (lf 7449747535) (lf 13134568224772871192612))) (node (node (node (lf 385055) (lf 139104127590605) (lf 385055) (lf 385055)) (node (lf 837765199746654370) (lf 3457357) (lf 837765199746654370) (lf 837765199746654370)) (lf 106115691372719) (lf 1761367)) (node (node (lf 12416376981) (lf 16577650871) (lf 12416376981) (lf 12416376981)) (node (lf 132504104607919) (lf 3219847) (lf 132504104607919) (lf 132504104607919)) (lf 14161584323) (lf 122610245066955)) (node (node (lf 2214846491) (lf 141304224555201) (lf 2214846491) (lf 2214846491)) (node (lf 9076653869361651925158) (lf 119859250413626) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 972888033719779464) (lf 9371954918370892693662)) (node (node (lf 125905424130211) (lf 3178789) (lf 125905424130211) (lf 125905424130211)) (node (lf 35738222026805) (lf 138553498501216) (lf 35738222026805) (lf 35738222026805)) (lf 16040714439) (lf 8121098313))) (node (node (node (lf 3422773267) (lf 13503521126143666798638) (lf 3422773267) (lf 3422773267)) (node (lf 11611234469) (lf 3490135) (lf 11611234469) (lf 11611234469)) (lf 9371810785588483047582) (lf 9076798002144061571222)) (node (node (lf 14564139169) (lf 208915598770268) (lf 14564139169) (lf 14564139169)) (node (lf 3691405331) (lf 100066832859176) (lf 3691405331) (lf 3691405331)) (lf 11953940565910847266882) (lf 68725718605901)) (node (node (lf 14966579355) (lf 3260675) (lf 14966579355) (lf 14966579355)) (node (lf 11511308769138242404392) (lf 128655746220096) (lf 11511308769138242404392) (lf 11511308769138242404392)) (lf 129206375243971) (lf 141302345490649)) (node (node (lf 30239724199971) (lf 3522861) (lf 30239724199971) (lf 30239724199971)) (node (lf 95507501207548606221221916) (lf 139653681234026) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 132505178595529) (lf 13355938164705535475754))) (node (node (node (lf 1243022086335799314) (lf 62129856716849) (lf 1243022086335799314) (lf 1243022086335799314)) (node (lf 4228243499) (lf 3195235) (lf 4228243499) (lf 4228243499)) (lf 141300197744829) (lf 12691900403601495457864)) (node (node (lf 120407194837147) (lf 210015244501054) (lf 120407194837147) (lf 120407194837147)) (node (lf 33538661834773) (lf 102266661453876) (lf 33538661834773) (lf 33538661834773)) (lf 47833655337027) (lf 69825498701911)) (node (node (lf 123708011454621) (lf 3260685) (lf 123708011454621) (lf 123708011454621)) (node (lf 16711622837) (lf 117661971955796) (lf 16711622837) (lf 16711622837)) (lf 7315529805) (lf 7181459491)) (node (node (lf 3825541157) (lf 3211577) (lf 3825541157) (lf 3825541157)) (lf 139100905971885) (lf 6107619411) (lf 1062978719843958954)))) (node (node (node (node (lf 13020446866) (lf 132507057873101) (lf 13020446866) (lf 13020446866)) (node (lf 58827831894059) (lf 3227973) (lf 58827831894059) (lf 58827831894059)) (lf 69823216705591) (lf 51133264076821)) (node (node (lf 12282159251) (lf 2023651) (lf 12282159251) (lf 12282159251)) (node (lf 35737416622121) (lf 3473779) (lf 35737416622121) (lf 35737416622121)) (lf 1597507) (lf 16711950553)) (node (node (lf 4093878293) (lf 141304359002305) (lf 4093878293) (lf 4093878293)) (node (lf 1499191) (lf 123157516910646) (lf 1499191) (lf 1499191)) (lf 5973286921) (lf 140202833862815)) (node (node (lf 15235113123) (lf 3162395) (lf 15235113123) (lf 15235113123)) (node (lf 103916399648923) (lf 125358956118106) (lf 103916399648923) (lf 103916399648923)) (lf 6375989319) (lf 130307497435301))) (node (node (node (lf 1433759) (lf 8855504637150434525356) (lf 1433759) (lf 1433759)) (node (lf 3288703019) (lf 3211601) (lf 3288703019) (lf 3288703019)) (lf 140200686117023) (lf 103366625961301253300994070)) (node (node (lf 14563942551) (lf 141303956299993) (lf 14563942551) (lf 14563942551)) (node (lf 132504104607913) (lf 3441021) (lf 132504104607913) (lf 132504104607913)) (lf 15235342531) (lf 122060489244874)) (node (node (lf 2080595991) (lf 141303419248833) (lf 2080595991) (lf 2080595991)) (node (lf 9076653868811560468630) (lf 128655343566906) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 43435877294147) (lf 53332690051105)) (node (node (lf 99517413531813) (lf 3211559) (lf 99517413531813) (lf 99517413531813)) (node (lf 33539064504365) (lf 131956697071716) (lf 33539064504365) (lf 33539064504365)) (lf 53331750412365) (lf 1621361844068057160))) (node (node (node (lf 12013707411) (lf 140203907735759) (lf 12013707411) (lf 12013707411)) (node (lf 12685025453) (lf 3391835) (lf 12685025453) (lf 12685025453)) (lf 35738356260897) (lf 1777753)) (node (node (lf 972878685320429716) (lf 1711436585126035516) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 12550840499) (lf 116559507521576) (lf 12550840499) (lf 12550840499)) (lf 117111747289283) (lf 53332555767837)) (node (node (lf 8191210140627843104918) (lf 3416479) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 136901614297269) (lf 139650862661696) (lf 136901614297269) (lf 136901614297269)) (lf 129207314800843) (lf 141302345375905)) (node (node (lf 100616656707747) (lf 3260721) (lf 100616656707747) (lf 100616656707747)) (node (lf 106115557187741) (lf 138555109113976) (lf 106115557187741) (lf 106115557187741)) (lf 132506252353741) (lf 131407546245347))) (node (node (node (lf 14295408787) (lf 132507192107217) (lf 14295408787) (lf 14295408787)) (node (lf 7449600047) (lf 3424613) (lf 7449600047) (lf 7449600047)) (lf 106115691323553) (lf 136903762043093)) (node (node (lf 102815008776339) (lf 141304358953183) (lf 102815008776339) (lf 102815008776339)) (node (lf 11363464596172608782372) (lf 117659824472116) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 1468220762355195970) (lf 52232909938767)) (node (node (lf 2617548835) (lf 3211535) (lf 2617548835) (lf 2617548835)) (node (lf 16711622825) (lf 1736788) (lf 16711622825) (lf 16711622825)) (lf 100344827939109294114947140) (lf 15369789603)) (node (node (lf 97318121824421) (lf 3391803) (lf 97318121824421) (lf 97318121824421)) (lf 9298023808194401697948) (lf 6107586579) (lf 68727060930667)))) (node (node (node (node (lf 368669) (lf 130307900350637) (lf 368669) (lf 368669)) (node (lf 129204361732267) (lf 3227975) (lf 129204361732267) (lf 129204361732267)) (lf 69823216672799) (lf 12544200348022960848916)) (node (node (lf 14429905047) (lf 1859763) (lf 14429905047) (lf 14429905047)) (node (lf 62126769446957) (lf 3375481) (lf 62126769446957) (lf 62126769446957)) (lf 6644342851) (lf 52233044189211)) (node (node (lf 10805813403) (lf 141304358904033) (lf 10805813403) (lf 10805813403)) (node (lf 11437260579666835947542) (lf 131953610063926) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 110514274869385) (lf 140202699612367)) (node (node (lf 55528894275619) (lf 3440925) (lf 55528894275619) (lf 55528894275619)) (node (lf 105015911211163) (lf 136354072559706) (lf 105015911211163) (lf 105015911211163)) (lf 14027448523) (lf 1062975421309026468))) (node (node (node (lf 1204243) (lf 1957999) (lf 1204243) (lf 1204243)) (node (lf 3288703013) (lf 3375445) (lf 3288703013) (lf 3288703013)) (lf 140200551866543) (lf 12617996332616565440534)) (node (node (lf 10805747849) (lf 140754200477912) (lf 10805747849) (lf 10805747849)) (node (lf 1080969475564863656) (lf 3359103) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 1613893) (lf 999919527894007962)) (node (node (lf 6375596055) (lf 9482770506746634698944) (lf 6375596055) (lf 6375596055)) (node (lf 66524279136309) (lf 139650460008506) (lf 66524279136309) (lf 66524279136309)) (lf 50033081278531) (lf 53332555800657)) (node (node (lf 810742502202319010) (lf 3457321) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 68723570860061) (lf 1917034) (lf 68723570860061) (lf 68723570860061)) (lf 62127843418185) (lf 61030211084363))) (node (node (node (lf 14161207443) (lf 1144046262788374734) (lf 14161207443) (lf 14161207443)) (node (lf 15906349229) (lf 3342685) (lf 15906349229) (lf 15906349229)) (lf 35738221944865) (lf 53332287348809)) (node (node (lf 1269787) (lf 140754468831420) (lf 1269787) (lf 1269787)) (node (lf 12282388643) (lf 125355600674856) (lf 12282388643) (lf 12282388643)) (lf 125907840344261) (lf 68725718556701)) (node (node (lf 1297071879269629980) (lf 3547567) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 12416639145) (lf 123158724870216) (lf 12416639145) (lf 12416639145)) (lf 1053962173398212802) (lf 1153045214564843680)) (node (node (lf 100066833784994) (lf 3473717) (lf 100066833784994) (lf 100066833784994)) (lf 139100906021045) (lf 1080987069898670284) (lf 130307900334251))) (node (node (node (lf 12147990677) (lf 141303419347121) (lf 12147990677) (lf 12147990677)) (node (lf 12819243183) (lf 3391851) (lf 12819243183) (lf 12819243183)) (lf 141300197728441) (lf 15101272279)) (node (node (lf 837756402579759250) (lf 141304358756543) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11363464596172608667668) (lf 1474612) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 118211393151171) (lf 69825364451359)) (node (node (lf 3422871587) (lf 3326223) (lf 3422871587) (lf 3422871587)) (node (lf 33539064487963) (lf 138552693194836) (lf 33539064487963) (lf 33539064487963)) (lf 14027432133) (lf 1876069)) (node (node (lf 6789194545579406164104) (lf 3277117) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1564735) (lf 14295916739) (lf 59930565189677)))) (node (node (node (node (lf 1417373) (lf 132507057823949) (lf 1417373) (lf 1417373)) (node (lf 102816082649251) (lf 3195211) (lf 102816082649251) (lf 102816082649251)) (lf 106115691405495) (lf 118761551708308)) (node (node (lf 118209782210711) (lf 16712130775) (lf 118209782210711) (lf 118209782210711)) (node (lf 106114751783085) (lf 3473785) (lf 106114751783085) (lf 106114751783085)) (lf 5570650179) (lf 12765570287955625000986)) (node (node (lf 12684894365) (lf 141304224751841) (lf 12684894365) (lf 12684894365)) (node (lf 101717107957911) (lf 105565599039546) (lf 101717107957911) (lf 101717107957911)) (lf 114912455598217) (lf 9371954918371161194702)) (node (node (lf 10773132750418941878306) (lf 3277089) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 855787295844155546) (lf 1835104) (lf 855787295844155546) (lf 855787295844155546)) (lf 13893198023) (lf 7584129065))) (node (node (node (lf 5570207763) (lf 69826572574799) (lf 5570207763) (lf 5570207763)) (node (lf 7315234853) (lf 3539285) (lf 7315234853) (lf 7315234853)) (lf 7084410014100092207262) (lf 122609976533143)) (node (node (lf 14563844233) (lf 1153058410315055288) (lf 14563844233) (lf 14563844233)) (node (lf 3557187619) (lf 3473791) (lf 3557187619) (lf 3557187619)) (lf 46734412161093) (lf 53332555816989)) (node (node (lf 12819112095) (lf 3187075) (lf 12819112095) (lf 12819112095)) (node (lf 35737953542185) (lf 119859653066816) (lf 35737953542185) (lf 35737953542185)) (lf 12175328513094859710530) (lf 12986944728738600517664)) (node (node (lf 1368103) (lf 3260715) (lf 1368103) (lf 1368103)) (node (lf 68723839311917) (lf 2080894) (lf 68723839311917) (lf 68723839311917)) (lf 12396716465226540220488) (lf 61030076801099))) (node (node (node (lf 1220629) (lf 1144045712696787118) (lf 1220629) (lf 1220629)) (node (lf 3288719399) (lf 3408225) (lf 3288719399) (lf 3288719399)) (lf 11806208975238779502624) (lf 66526963769429)) (node (node (lf 10404224882845128286226) (lf 2089087) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 6863008549520194945170) (lf 136350717116456) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 1026932878649893058) (lf 53332690034767)) (node (node (lf 15100813471) (lf 3293449) (lf 15100813471) (lf 15100813471)) (node (lf 12953526453) (lf 131954818023496) (lf 12953526453) (lf 12953526453)) (lf 6241755211) (lf 7181475939)) (node (node (lf 26940786663461) (lf 3408183) (lf 26940786663461) (lf 26940786663461)) (lf 106115557138589) (lf 5839167571) (lf 129207851638955))) (node (node (node (lf 954862087519248530) (lf 1085498367919390896) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 16040452267) (lf 3162479) (lf 16040452267) (lf 16040452267)) (lf 106115288670369) (lf 123709622493385)) (node (node (lf 1286173) (lf 1153061708850118878) (lf 1286173) (lf 1286173)) (node (lf 103916265447573) (lf 138550545711156) (lf 103916265447573) (lf 103916265447573)) (lf 117661570228418) (lf 123710025195735)) (node (node (lf 11208532131) (lf 3277077) (lf 11208532131) (lf 11208532131)) (node (lf 11584834534455804051482) (lf 125358687682646) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 1695823) (lf 59930162520133)) (node (node (lf 828759099802173576) (lf 3350935) (lf 828759099802173576) (lf 828759099802173576)) (lf 69823350956091) (lf 14430134419) (lf 62129722662989))))))
set_option maxRecDepth 524288 in
private def p2438390 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x231a6e4c3bd1195336e2fd8cda9b8f00b4423897514b22a0a6e2c04901c1370e10582110d3e1a7406c80dd1b8314ec29a8c22943b2a9450e43ef894a15cc27143ed87de007c1f64db5924a36d269ac5cf1a69328e1f28ca29b7f15e42bb87909b7b0d441934db99b7236ee41388d49b73336446a4daf9b5e36e4566879f16b136e63d5879d15ad36de56c8b5b0f562ee26d7cdaf175d36ce46a8827105236ca6dac8d5104a208c6d9c0251b630f9446c4daf96be1e9456e4dad96b61e9456c4dab8bf61aba6d4c6470a3219326d3c5a30b2e220a6d2c42b1205368e1b4816901a5368634687589b3f0f841834cc38ce2330a6cec0790c49366e15784849b3313343ca4d97868222b26cac88504f221ea6c9c1a51b2307340fe4d8f839e0caa6c6c70709ea192a6c5c7eb0f21362636e873e9b0f103c6944d85993a2a626c1c40511c929061b388b892b32564520862c9b03231c6bfcc93155135f64248c5c9af7227c33e88b69af31fac4354ab792b22adc6944d778dce35d26b5c89f1ad535d620288e69ae7320c3164a45953a291261ccc390c5935c655c8a409adf0d9c4604d6d913e0d9c6b5c67d117935a6016841912e62a044fd4d5f87d20f9c6af4d678ed6226a6b2c1b31ac71dac40587929ac32614552899a9a37161468d4cb386ba32ca6afc8230049357616783cb0609356e1ae82af090525de52d894d805a25344bb486790ce1d0a6acc3b306fd355e45088bc9aab0d546974d538bce1b7434f4d51912e1f8a68bc5fb1a2d28e651c8aad14bd353e44f88bc9a9b0aec1794d4b894613e26a4c3d711b5351e07a83a29a8b207c0124d4387c223626a0c359117934fe32788bc9a7b300c4654d3b8dd623a269cc81d1a6f13643c84d35903e2212689c8231a2534ce452842b1971300e60189d49a63300c51d4d2f914222e2696c41f19cd34ae16a8435073934a637388e69a4f228445b4d259926297251ec2810069255651e88cb12aa2aca619cc33156d348e1a788ba9a43274c5014d1f8dd634763a18d1b8b0e238a68cc3611175274e55689d29a2f1bfc3234cc1913e330268ac89f1171344e41280249a230dac45e4d0f913e31b2686c4d90f29342e26a861c9a13254454d4d079396263e552898e9a0b2a6c54e8a049a07227c45b4d018c9e22da67fc14d088d33f6473859311c933ee01680e112de2646553899099f30b541e8839c99ef1a1445e4cf599da2742678c6e719e133ce2a886b499e322b464a88e699df18b42c888e299db256455b88e699d70abc2454ce987ae0e72673c2d506513396450834f1171338e0d9879299c3136c0124cdf91420b341a78328936f0eb4465495392a626da66ec88d13a22ae45444cdb8e22153c35b4cd99052009265ac8a31969335e1b588b899ab2644553898699a72a64668caad1555333e44f8675199b24b445b4ccb8cde22f2664c66f1175331e1a788bc998b245445c4cc38be61922660c679116d32fe2128c16997b1b844734cbb8db6191a65cc2cd06920ca265bc6730ba21d6265ac5f30cd61c243234cb3855e1232658c5f50d6132be65482ee995b256455b88e49957154435b49db92ae276a653cca7147132a64e98ca7929e329654c88ac99470f8c0124ca1992a22b264fc9551479276651e8a6513b132765568a3899370d9445e4c9986ba325e0d981f8992b2a5c649cab9156d3246389864c991f1af44654c8d8d0222da4d8ca951361322e4908355117132261be89ed92b227b2643c81311ad321634288b69907291454e8abc99030d8463fc92b117131f64b88a17952a285a627cc4f13a531ee16688a1069e0caa63cc929116d31de4ca89bf950226fa63ac2bd07660bba639c4db0c3631c61858c6f87be0f740124c6d8be619bc3234c6b8926157429e84c5143a2a945054c698f2a1e4c2bd88210049319e3ca87930af61372632c5a718bd318e11287e898c31d7c3fa87c494eb2aa455c8a7498bf0a1401a4c5d913a244447f4c5b8f362e8a62cc21f0745315e2ba86b498ab15d446a438f91320e3c3584c538ede226a628c84f121623fa627caad1531313602f861298970bbc624c1930f2d311e25b8790988b228c21c871d120d310e046805c98830e7461fc14d0d6130f607a86b09877108c1ce4c399866290261bc39d1126240261ac941000d30ce4ac8a369843001c0ce8c2098630f6c60d4c2f8fc61fa412b8c2d8aea0092615c281032130a64b78c27803a250c4b1493d927a001a612c7710aa21f9a611c0071843007449e8aa512c1277655c89dc983b30744b64c1f943a30765528a2c9837206c40c80249833153c38b86ae982f0b3c1e5839c982b103c4724c138ffa30461de88c8981f13c4606c54b0969302e003802d12822a9c4b74c0992de00b2603c05f00b930164638c0392a22aba600c4a9094a1f825ffc35701a52ff604b864897f706941844bf980f618825fbc33b11592fd619d8b1297e706cc3ca4be397c62f825f6c34116092f8e5f18bed03662fc65828bef868a2b1a5f6cbe3067a0cec0d98aca97d7193c5eb861d09b22fa65f38b7d0cc62d4a5f3c6590cb62d5a5f2cb070cb62c2a5f1c331060a2f865ef8b0506822b925efc33706762ba25eecbbb17561e6c5dc4bdb96fe19645ce4bd797ae2f645b3865916d52f6632f865516f92f5e5ba8b870ca22e925eac1190049) (ReplayFast.packedGroup 6 0x4564cc811492d7265c08a402d92ea00b24b3c973005900764b5801c92cb259400e494b92ce0072003c94b000d25264a48006928f251c0034945928a001a631c77318c5389602c8e2497d722ac5f54f478ed63d1a78bc36f1e2d3c2e1b78f0a9d9b0d4c7664ce9859e33a27b9c7a91775365e32c8d969e27091c7894441913e110278cc9211e313dc61b08d5c9dff0d7477f4e61914a3982754c5731d513dbe0d281af04513db601183f49ed7004c0694f698d1e23027b3c1690eb53d960b487569ec70f4446c4f618a9e1f827afc5a90b36220a7aec87d0b3a22127adc0130a5129e65438a7895572aac4564f599a1222b27abc01301a93d565b58b7516ce2f5c7a9cca11bd13d4654b8f4f992637e27a6c7d90d693cd617789d5953a275253bcaad14ed25be08b848692c73ce4421802d12de2a9c4b18f350ff61fe400e4f4b899a12d27a4c4d70f313d1e40a87e10ae61e42555caab15313d160a3839c9e87179c5b34f41901e20440124f3f843a0e6a4b6c96d00593cf612582289e77228c38489029e731b4c79bc3c511953cd646488c7078a0f0c368801c9e6709bc13683149e63105c797c6ed11cd3cb608882f092d3007452c89689e571bc42f3862c9e531fbc4644f278d7a2da2792c87d0af2220a791ccd1148525064a080069e431af472f4d519aa20e6a507ca95141d3c7e111839a9e3b0e941cd4f1b80be0bc2506ca2f154e283278cc3d111ad3c5e34888c09e2b013408c807e9e2706040dd4f118026032a787c189030e0e6a786c8970ed61dbc114839a9e17004c34880d29e131af44634f078d2222f2782c0130a552aae5568aab119130762df8c1d00593c0e112839a8c8b22443224f01899a1e4277fc1b31ab93bf61e584869df713cc3214ef98e26241a77bc5fb11353bd600981fe917f24b445f4ef38b8a14a2778c0971a593bbe2a684b49ddb179c5b44eeb925e17444414ee989ae1e426a2c3a30736046c617482d90423512415c82b004620b2712c05b1c49284e5528a129dcf0b0c207837e9dcb30544728ee387fe2c12770c021003e20ba76fc5f511b232c4636c6af04ae110e08d8c55004911060a4814d18d90cb6221802f08810c96196889306493b765578a610da6232c085873e9db7105c76cc6fb11cd3b5e37287430b0618b276ac47708ce0c9a769c02100460faa768c14d08893b3e3288dfc9d9b10a404983289d972cbc1d68b469d9315e42e94ec785863b161fc831495172a2c44645058a0a140c39e4ec3834e1e4a760cdad17553afe428843712013af6152885111053aee5918b2116522c9c700c65d0bc2380275cc43d12053ade1b788b89d6b093c1f54eb3857a0aec5814eb18be619bc30f4eaf887a1c7448144b18d621acc25885549d5b1d7c5db4eab82361ad24b6caa512d93aa625285549d4f04846894e0b911a382c3164ea5920e23fc212893a94ff2a9453f4ea3805a02244b98a8113153a8615e82ee9d3f204c7434e9d9212227447f4e9b913a244445b4e998ffa130474bc8c71d2b34c43084a3b953a28ea749c2d5113529be54e8a6e9d1f10147474e918fbe1ada747c2bb1b920ccc7444a1b953a286a746c64f1d17025c3234e89955e278418b49e39412278a54dca9b153a2af44724e878ed61e42742c7df07453a0e0d981f69d030b3444d4e7f86d2120a73ecc9511c539ee44e88b69c37195c70d4e79906e239273bc3f7064d39d61678d669ce7060c3cb4a85950e2a12738c4a50f2136166c286109cdf228c3214e6d85a6226a735c9230eb139a62f986429ccf0ffc4724e65914623fa6b9cd7311c51816004800d0c09398e1d382bd05e125c64b8802c9a4b349439f4e61921e3692531ca6514c5397e3f788c69cbb064c3ca495192a2017c4ea82f09cb729d43e34e5999a6234272bc4d30f21395644c8551184a0e6435b4e538ed62f72728c7eb10fd393e1ad88bc9a0322746804e4d8fd61e4a725c3b3119539263f088970739253e4a78aab1b91391e44e8e458d1222da721c3530915332644f8cc89c4f227c7134e419196066c71fcab513b60bba71ec2cf073938ee6bf88ca9c73231c71bcd7f11c538d639f88cb1c67334452f4e3186b6034a717c2bb05dd38b606b869e9c57025c6614e29889e1cfa713c66f116d3896706889a8fb71f6c1d14e2390ba1f8263ecc7d0059388644f8e1f8cf222f270ec65d1c3716ec39e4e19880a35d470bc3151c2b2af44f0ca9d13c1384e5608c9f0c21329e65386129c23025c1a980d29c1f025c0694e0d8012002c3ba4e0b94862ab45454e09895e12a42924e07874a232a61ccc391be1381648488b69a4722846914e039ae22a5a700c4c10c2137fe41b887e9bfb177c3084dfb8dba1cf26fcc83911c537de30180f69beb0e9446d4df386ca22e26f8c5df0c2537be1ff8cbc9bdb242c46b4c91914632426f5c90b11a9281e3ba889a92af255c5034de98dce238a6f3c5df0d9a184c69888ce9bcb0b0c18b4de3869e0b341824de1869212326efc5e9127937761fc83169bb71fac46d4dd98bc617946114c358fea23224a0caa71281250e4a184bd186930a6614802c9baf0aec18b453d8f9a1f1c2b0853c9bab1fd46084dd382a6100c2304dd1874e11726e7c341057a0e9c177496192c200726e6c3bd068230164658cd3115924fe6028a9a927b24fc49e4dcb8fea)) (q (ReplayFast.packedGroup 6 0x18b4318873d0e7e239c4718583025209bc4a68967143226544ba869f14a228ec3fb49758252010408080de8fef2c8c59385e116521ae475d86110a0212f4276462f81b2036c5218a5f0e7a1cfc0a8855b0b02055c6b0899b133a18bc243848b143a25b46138499074a0a2429f820f0fee25d2803c35b11713f767e58fdd16022bb45798af515e22bbc35c85e10ca2401c64e8a350c221a7c34e84c1097a036c06e90170c5a28ac56088e711c610441bd858d1812291c3b18940a02f404452382c91ff140463b18ff8a00f2bb45798aef0ca2178435c8a4314be2aec318873f11ce3e34040815107fe2b948038ae89fbb3f745b7500d8f4a3fe27f9c8d511b20f9460d4fdd857a3f2c7ee8b9d176a2dfc5c786b90bce19447f98c9d146a291c3088df10d3e1a7424b806301b61574808862d201a40562c49013898a282c509ca1309d940465158d7115822974473900f88220ffc7ec500d8c5a18c42c485030e7a297464988e71f1a402e2088ea2a01326244b84ff39576239c7c683ff162235545a14fdd9fe63f7456c500791420d542458325065209d416b81d49fbb3f745c090058ca22e7a801cf8d1ffb291c55d4fdd9f962e045cf8a3f8bc20af435c8ffd1486297c31686310e7a1cfc2c18129147e0cd419f8d610d3e294451d8ff7144d358609480d901ba055c6b08088947f160c0cd85e120061d843b18ff7146e28fc50489db0d3e1a7475080d901ba156c7ee4ff78ec61d843088df10982018c7fb50038336178415e8a27111a29444ed869f0d3a2a0475080d90ab60ebc800c1571fff252c4cf4ffd8d72178415e8c9d13a628d452386111be22a0434f869d0ec21d8c3af84c10986019403180db1ff218b46b88a5d0e7a1cfc2c08ffb82ae14fc510899e9ff316247fbc4ed000e28627fac41308223f627f9cfcb17362e345698b7b1fe60cc419a8d2f16193fce67a8b3f0bbe066c3288ff115763e346aa8b0c9fe30af464e89d3148e0bcc75087610ec6019403183af127a25847f7c6cb098618427f6cbbb1fd72eac7f4c7a315b13f9e3d18ad09fcb2bc436e8aee9fc72dac5b486dd16cd3f865c88b810dba2e7a7efc99d02ad3f761d78c229fb7266c0ab4fd98bc21ae439e873f1a36259c4cf81570202042434f86131476294267ac3ff19ea2a027ebc99118113f56604897b00cd3f4e2f386309fa31cfc68f86cb18513f3e7e7834506822b127e7cacb06862ba27e6cfcd067a0d0c5724fcd958a0cdc5634a81874e2a027e5cfcb1f9a2e343788b7c9f9b1b843738b7a9f972ea45c586dd17353f2616183149f8f2e9435e8b969f8b1c6c38e80349f87166c2d285289f83003c25786489f7f0fe41d6845a9f7b2b2c3cf8b489f7708946a24bdb915a2f6c3d18ad50cb22b427dcc5b90b6630a27dbc51d10fd3ed603e83df060d3ece4488fb1894a1ad27d7cad50cc62b327d6cb071f1a2c827d5cba90d7a2e6a7d4c82d004a3e9e26d87969f4b09fc14181909f472c645998f8d17a13e861128f410fc53e7e7a087e09f3b00cc2d08f9b8fd229941134f998b4a168425a45d98b3617627cbc5a509fd3e3e5d086bd17253b8e7718f8e9f2b0ffc2078b049dc7239c7c68ee29f273e3458b8df916293e460a380f69f1f2c7c6ba8b029eef3ddc5e087f5175d3e3620788e69f172cb458982c3081e0df27c4c02f10b93e1e2d4885d1f0b00bc3934f838ee61c8e168889a8e3f1c8c018871e9f0317dc3b8889a9eff13542914f7d829602827bdc79f0f522ec27bcc307061a0b440dc4f778fde1ff45d64f758bea1dac26985510c461f8453286b5102a2f526f3cb7b0d7a2df2556c00d031a154c3f44a5394a62ab44634db989a6003a67cc2d30bf2226a55cc09d06512ab646483b315e61af45784aa7848a1f8a552c07b019d2a7625284cf15212a2600482d315112a565798aef0cb22bf2549c3b30ffa2a2c60188c895231f845328834951f2c640078187064d2a363cb8a5983022962545c19b18e92a2603a8309060e094c0dc4a878bea15442a484df0c39294e52988c695030af419f819b05dd29b61fc833908b529ae5838a6985ae0b640074a678aa212d2532c7e104961fa252cc247036d294e59486bd164d293e3288de6949b249c6dc49ff883e33e200ec9ff0039001e4ff8006934727fc4d1498d93fe26324dac9ff1369260e4ff8982805b2964016494994b225224d0ca591341257e52c895e930329644c049679502259a4a5ca811295251e540894694432a0451049cf9502273a4e2ca951389269654a89a4928b2a544a249e9952a27a24d4ca951351262654a898892fb2a544be495d952a25723b4caa70ed1287e5538a1e93772a9c4dd497b954e25ea4fccaa513f126e655289b8935b2a944d64985954a2612513ca9d144d291e5568a8a932f2ab44cb4a35955a293a4f7caad13dd289655c8a2494132ae452642439412090a0beca0902f927d650489f4933329944cc411594ca0452519ca6514a528ae5328a468b2b2a1c2ca456f950e15ba4baca8712e92236549888c94532a444464a27951a2232512ca8911192726547888c8ed3299c3b449c794da1da24e2ca690ed1270e53587688be328d42f849a5946617c22caca290b29266651585948adf289c2b74997944a15ba138c9c904e1090e4e3824292eb271412149739386090a0bec9a502f9) (ReplayFast.packedGroup 6 0x2b0a54aca95177d4126344903c952b2bdc5cf8a951702193c81e8b4507fe34a455e8ac313aa27844ab9048a0970a6419f845aa0930e9c15e88c1116e0cc4450845b1d422b6458981df06292a567e58a95170140d66938b0a952b2a545c85031957a2aec56189d513de255c817c2f106fe1174080803b024e40ae070806912fa264a7f4c40f062d34e61aa88c0952b2b642f382bd0c0e2a541ff833f074e34a455e8abb13aa291451389ef1d420bc4316863106fe065401c849d01b2410254acb45152a33c66da8bb8952b1eac5ad8685207927165a28ff3176d1fde30381c10eee3f2c4e28b99174e2bfc5e78b8915c22f4c2f382bd068619644568a99152e274c51a8a4719261fda4e2c9c516022b145798afd152a2bbc69c8ae91f9e0ffc6784d399b6a1ea457d49c5938a2efa5f3c7a9179927165c08ad91f963fa43ae89c5157a34248158ba5068622b43d48be71a722e8a815cabd1a122eec1a1865911592ade2fb84d30969271655b8a3513a61ddc5dd8b9111ce0ffc208841311c6221c30387f716823fcc5d087650ece1efc42186a512e203744a247f78686239c1ff84110826238c4438659115a2a5c5508d7114c618b4318849d0b2240c44b881950fee27127f4cad9057a2adc5238fe78bce2e4255bca9917760d0c4568659173d07060e08baa8fef25143df902e83831c7c1b987f70c0e3f2c0e08ab717322e9c57f8bcf17122b845e985e70cb22f6c0cd8cf520912ade55b8fe7170d2ade7f48ab7206a40aa822c413082230a281ad03515b1410e44b8328a06b0af42f38a25152e2eec5edc34317b52ade8218fcb0ebe40d455b8ad317263fcc67a8b3ea06b2f4457190351502313c6cb4ab78ebe411456f8adb1fe63f3c5658bdb07fe2adc54b5045910e181c0cd8cf5208a2d2c1a1865917b6412654c8a971542274c51a8d711926298c31686312062239a822c75f208e0d0c32c8bdb192a4112823cff31785411667a819b0ebe221c3038ff311ce2f0c1a18bdb15322a5c55089d3146a35c4531862d206218c2821c2bd1f962ea456a8b8d174a33d42f3834316822f6c7f98a9917421d7c52341c19f962e040e08b90a08301a44a3897e9fbb355459f41c183822ef47ee8af6a07f0b0c7fe4fdd8c9e179c56c8fdd177d40f61b688c09fbb0af467a8d2720722af45138fdd168940e67c68b1283832e7c0e08bbd15ee0fdc2f382bd2072291c55d903b91ce2efa81cc3731fba0cb4806c8a10d120d6c45d41c183822bda51fc08106510dd606e8c228383070456c42719bf22b720e0c2bd0bce0dd481c81c117a634a455e900d144d070615e85e7147e28945148a47144e382c52e89d1145628cc4ef8abb13e21cf439f8a810c621a7c34e88e70b06156c0a88129169e036406e8499206a370c1be83a5075e121c244896106620d54144896d127a2c7479981c104e140363b187610bce2af455d8a45146a18b434f869d01ba403281cc2bd0bce181c81d8a251452291c4e88a2b157618c44739038a0772ef451fc75f147e40d45e38a81067e0e9c4e988d51406203422d8299179928fe3b1876103360af42f38d29157a2aec4ea8a4513de18c446c83a505ea3a841bf8039066a036c4a089c9930e0222317c689203d0dd60cd82bd0bce181c51f8a251452291c4e48e0b14ba27445158a3315762a043189031169e40e4540819b0bce1a7c34e83751d420cc419a862ea0732a045a7819b057a1afc35d8d55163a0cd40428ea105e601a41d7903792fa2592818c1350822238c2c8896712da25fc4cf90310d3e1cfc06c8156a0630af435f86bb12c20ebc17a803900d128fe5de875f147e274c5409031206b2f1c7f98b4ea0631d7c0cd9031114223641d28ea1066240ce34488baa063103c7ca8ff3162940be02086a49fbb3fcc7564a3f8bce290c318862d026a2aec3b087a5177e1044471859118fa13b23fbcfdd07ee1fdc51f8b2ca05b0cc445d4a3f9fc228fa815cad30f462e5a51fca3f17ae34045b68bb115ae2e7457a8b7f171e40a61a182bd0bbe1ae44568a99152e2a8464e8a471ae2409e531862d204b408439e4fe9958a1e8c57e4d019fd22eea51fcd01147e2eaa811c4c5000e2842810c49d0b0618442818563202528fe5b78b8117222e7c51f8af6a03324f44bc8066a02f1a4445b4a3f947e2b623fbd0170fed3aee15e8a468fef3f2c5948b23166e2cac5738b27164a1ae432888e70fee178455e8c9d146a291475d8ecf1be21a7c34e8501097a01940319018a02f2dbc7e590171701407e1b688baa02f177c80b8b9b171e2b4c5788b9911ce33d415e8abd167e289c3af8ff31725405e2ef9017173a2bd45da86b90ca20af44738abd15762b0451d8a45144e28d453186110c5a127434e873d0aba140c80a5017a00a177c80f8b0115e6239c35c8abd157628ec5228a350c2237c431686310d3a130425e8039202d407e80f88e7175228fc571501f857a177c55e8abb147629145138a350c5a2e7c35c869d0b123fda7eecfed1fba407644e89029fbb3f2c7ee8b2916462cdc5958ae7164e2c9435c85e10ca21fdc64e8a351d7618446f8869f0d3a140425e806500c640645158d711582297447388e30e7e04ac2c6826f20373f5c06f50198c5a18c4808812f148e037c6b0c2bf12eb25144c947f796462ca43288b270bc21ae45218a5f1576))) (q (q (ReplayFast.packedGroup 6 0x2ef23e6c2f102060dfa3e3c7c70ac21f3276fc9911376084c1c1803b01c1321e54c8aa313a627bc4ab8c8684e30dcc1388ae316f22f442fa88d911aa31b412b87a3176a36cc4098ff507d509c61388b6e990f0af41ff83a7212509c61388c8706860cfc5a58db31b6a3dec5e44c8784e223546438fbd0db63b7a7dec27106e6239c1ff8fbd208e1e8c6d98ff31b6a2eb46fc8baea08f411c6da8df917913ef646c88d504ae17d41f58c6d0236048435a86230b423aa4409880d1f7a2d0a643c8d9074a17d415e8695157a40bc4ea907f16963a846d9819b176109c646c83a511aa17d415e837315be31b41388abd20fe3f3c1f28ca318aa15ec35a8c870c4509c62fa8c6d0db6239c1ff8acb1fe636d41388adaa0ff275468482f1115a017c327861ea06307048188bbca05f2b0c4ab8abb13de2af44ea82bd07fe0e9c817503186e640c45e38b78a06341fc56790310db61b9c5b390978bf631b267dc26919f5424e178837f08b6117401d8101051e01a44be897098db236446a8c6d0d6140c615e869521262db46d98b3b07fe0e9c19f903111cd425601d902aa12733d459d8db50f3e2dca83fc373178f236446a82570bea3b7c5e38813104e00947fac11b02421ad43118ff18b423aa2755c24306fd2f1e46c88d504ae17d476f8bc70242009462a86b5190f01347c84bc784ae17d430f86230d0a15ec26f8025094a3aaa0e0caf703822e7a3fbc84511c90a2e41c8c14848727d456141c1857a1fdc0e0824315c62f4c5bc8b9b0bc21ae46bd8bd10686197c4568a99154232744e98a35148e298c309861120ba1d740328063092e0a2c3718ff1176a39746e78ea1074a321c5e38767128e24f44cf896102ae158c3a24e5d896e39727f8c19b1fe10a2e24b869d0e7a15742c08961143a24f43b3853e84870af43fb81c115b2090c1a1828b0dc21bb43758b6917321e8c32f8b8f115a2a6454f8a97154232744e98a7712a6324c531907f181225c44b6899b13963fd4523905d21061844309849700ca018c61389450ac605cc3a28dcf02ad420e36786cb184d41761a19027857a409a7fac95d16d2197c1a182bd110e178c2f28945032a373c1798ea100ca182c1d78157184e1d142d685b50ab616e40088b95053a07b454a905d02ea2e4c41b87cc85172b641a18b6f0cbe22b454b8aa11926298c5c888e707fe3fd2121c2431af62f3a121c24305161b846bd8b96a0ff10444728845152a2e4a6ecc19503323762145c8e71f1a0ffc1458b97161a2cfc44f835520fd0a2e47188e707fe104420983f7057a0dcc8418b751f462d2c2f086b9114e025c1a98329064a226416b82d9001e4244327867b1fb22d845308a5f1476289c51a86110d3a13043df828b17614246324864709ee1c9401781d4a107239c1ff889f2105423e5138a350f7e1a72846cb3b2117355458442439582298c55d8a35157a0af46bd8b75172e178435c86e1144e1a7c34e80d901ba036c8458bb104860a2e54a8bc28487128455d8a351586370c3b385350a721eec4a0893d12c230241d781990516090a845c4a119ea1d7c3b18941000e267451181570e82156c844c5810a7d421e2f185e512794216365906aa10719f4840c8bb06da2d1283fc67d1175407e44f867d203d41f68398a4720f717bc4a247f78fee2b625fec8a717f91fde3fb81c120f6389c5dd507b8f462eaa83cc7ad16b11fde3fb8b9ea0ef17cc3388e8a8fef1fdc5df90758dc22e42839c7650bda291a838c1570e891fde3fb8bbe9457064c6e747f7973e28ac0e08bbd0fee2bda837c45b03ca3a82836c6bb20d716d439e506982a212223fbc7f707fe239c55e8ac313aa255c832506783261e4a832c3a717762b641a090639b9e079422d47f78be61fdc3278bbb0cc62d6c830c4d90c391fde3fb8abd1a122eec82c8ad8a0bf1e543c88255036d417640e887aa0b736fc2e947f7968a36d43fb50578532116a814c0970651409e1d7902583320bba515ce27038127162f785ed01b6302a3fbc8e707fe27146fc8bb883833f2c0e087770fee28ac5bb8b99174e2bfc5c48ae117a61ae432882bd201e239c7c6841308220ffc58d8b4d1aaa2f3c1a188ad1542298c7ec500f8ca2177c55e8ac1147629148138a2694571ddc7e58a2b17ae403c5e88ba915c62e2c5bc8b9b20522c02807ca2b17ae3f2c8128b67170e2b445bd8aef16fa178435c8343115a2a6454b8aa1146a324c531869f11ce036c807502595ee3f2c5158bd7152a2e445cf82bd0eee415c2f38abd158228ec5228d09144e298c316905b115a0d0c8128acea0b740945ba5059868622b282bc8e3106e2edc6fc905692b3256454b505797762dbc56c8bb906861ae440e887b115a16b4550905594c61cf2812c6b9204928ae5158bbea00b1a442904a2b97021ddc7e58a9514562be45768af315e2177c32886b9200a2af455d8ac11476291451a8a630c26184431686310d3a1a7c39e8039092214d406c8503098a019c4c18a10a00b239c7c683ff15ca35545744a2b945640145b74a2b972228ac5cf505391ce3e341ff9051961e35545a04a9590262352515cfcb152a28ac5609050952b179c3bb862d057a2dbc35c8a9520a3239c7c683ff162635545a2504fa09e2dac3298b56a09f194432b8b50952b2af45608a3b144e298c81247f78fee2a545de504d92ae) (ReplayFast.packedGroup 6 0x355480f8b0aa1b32b6486c8b9ea1b70d0c15e83b315322a5c66889d313de392c464905d1d423fd4178856d032a018c305896112ca2514512898f13721d9407082130705436685f90d88b0f1cfc471873d02a2161c243848b12da093c4cd83f301fe055a86cc6cd1c962acc5318aa919262abc68489d514760ffc208840f08260fdc15e83b31d423fd481382f1032a018c84f8b1921ae3f465a583531fa1435e25d90af8dd642ba25dc96d097630220e0c1c115ed43563af8af88977258425d8940a1a71d8c3b08940a1a31b9c4e741c183822e7a867c101219b25b44cd8158838307045de50cb8bc617944a0509b8eba12dc3ca500b830e089a65dc41320150bb64ef8abb062e239c0408cba84e30bb46e741e18cbe22b454c89d3204e3fd45508a63152e324c0ca82ed2136104c20888e112b5070613881e1038143260c990c7902643163b5879283c307845df50c38bbe2e2a860cb4f07f22c720f0c1e115b114be56b86db0dce2b442fd88a7012e191c33d87a11599078629781e1217f0d0c5dd4fd18c0e193c5eb865d0bf6229c04b90bf16c114be0f0852f15b22eec3d18db31755256e32f8fd0853b0af432f88ad1532274c1798063204e3fd45508a63152e324c54f895313de239447386ed0dd643046ec896d1812256c4cd89cb12c22644841815701c21d141c285b50b7205d4008829d03d94306131826904da07b41c280e10f5a264c4ae8010a17f0ca432490bd85ae0b6485dc4f3001d42b606b86b0a12f09a46144dd98cbe22b454c8c9d212d0bb632f88ad152e324c47386eb0dda239454c89d31fea27bc64e8195057a42b44f78c9d033206540cd82bd0d96420c6ec89691812291c42282691386125c1be82ed0c2942b685b90ad0bc61844858c497148d42b64a38945132a25c407082690709426e32f88ad1532274c7fa8a971926327447188e50dda1bac208909792da25c46048961210612ec85b89448a5f0784297909b21621b6c37686eb0dce425c5a58b3d0bf642e43d190aca173197c4568a9913a6409c7fa8aa114c623947728411114e25b4604899b12c2420c0ab80970e8a191c2da867b167142de2f28063194d12ee2f184bb0c21425e0f0852f21621b9c36d909b07fe239446a90970f462eea859cd0913e1144615e851113a227744f68317201201041bf4511857a3fd41788063201214444ef5009862e3ccc804808a94372c64306c8a71d1514464f7837f19f60df20f4c19b1476286c68488ad17622e1c2fd88a7012e193432384e50cf62d840f48a270c221d7425b879683d3376430685b503d21442858d09b11ce104c20883ff1696197c4568a991542274c5318ff5204e3f467e88157133626744b69083215f346c39e509b957a342484d8b4b213f197c456509b957a2754561895707fe0e9c8374cf1a126084a297c2bd0d2a2b7c565865f07fe0e9c29788ad11ca239c54c86ed0dd6274c4f78ff505e20dfc1be806319f5078656c81e106620cd419f8cf115b20cd48574cf19a5e2c120f0c1e12136235484f8cf115b1426e56c81e121360af485986db0dce238485889f111b20e941bf80d70d6217ec5c050b395b2426c8588abd2157239c850c3ff16893dee6898c1b1ef5426e0cd90a12136066c85586db0dce42b646a9097a12e204c40e8c6d0bf62e1441c8b82a12f425c5bf4c7781c231dc10950ab86e6401c771509b8336428484d84130dda42aa850c8d5213f36c46d98db518362ebc41c8baca1371a545618957157627bc55e909b16893dee5a38839169107860f086db0dce3dec8598c152142427c15e90ad13a223546d88c1b18da17742fd8a25216b1d7c5c150b3957a42c64ea90ac9ef707843738ad903363dec60a909f214323941ff90a71dc93dee56c819b03c21b9c37586ed0db63dec6d98db516fe33046d74f7b957a27547fa86951ef6425c59e41e195b2238c55e89d5204e4284856841311c642ac0cd88e3157a27840f050ab832a066c5618957132e2af44ea90271fea0af45608a63157627bc5a188d51026207446c8b4716920e9484982f106fe018c093894512ca1b2c2dc8740a1432b64850840f215642be678909f9aaa427a855c4110d2a238c55e8abb13de2b0c4ab909b13aa3fd485590ad9d420e9446c50ab957e2a140cd8b4311aa1fac40e8b491f7242a60f2886aa14f2cf4852c67d1a4d428634a8ad911c62af455d89ef1586255c84d89d51fea0af446c83a51d420bc41bf819b00c603844ca898f1336055c8508ac114c60af44a586cb0e7e403c3278b3d113e4202678c79f19e1428e800873ea1432af44f0819b03c307846aa8fc9213f36cc588509d8cf214aa84dc9d51fea0af41ff83a708b63a84178837f06fa0a3c149819500c6038484cc993132a26fc10990931289401e4509006a127178c823c765144d40c660d87ff8ee6086c3f1452f9586255c55d89ef157a27541d383ff0d2a3a844cb87ff0a5d273e2ef8630932f0e9c0a9845c8fff0ebc15e819d04622b5c1be8db307fe2b2a297cabd13aa3fd45618957157627bc15e83ff074e3dec22d837f06fa3a84178802b007605c40708993132a26a44a289cf1296068425e829b0d9614bc3ff85b9132d3fd615e83b11f7b01941784f7b9586255c55d89ef157a275415e83ff074e0dfc1be82f108b600ec070825d1fad09c60e0903104e2)) (q (ReplayFast.packedGroup 6 0x1f143f589b5162613bc5f48b7f138f13643cc49b5961218347aa456f8c9e2dd458c8b4b176217d431084d9002a2d8432b8353170e025c06844c787662abc4ea8ea1032a2a2c15e82f1204e2acc5318aa9192627b455884110826131c368872d0a1e309c4b088e3070630244dc88430425131e1ff84110826131c613899d1812055c3758d1b0e81131e1ff841108260af41d984c711c615bc2d788430e823b7c7ef456f92ce30244bf8edf00d200fc01d8a270f820e0a263c6630822104c15e83b30dd61cc44b3894d181225fc5088edf00d21fe4001803f0076131c51383830f8615ba4d2c8ad17751ebe2da87ae8e6f1b6c3738b8709df229c83b40058822104c15e83b31c963ce446486d1000a27545228d091d42409c1788a8b032a309c4b4894b00be28544bf89a50c9e1cb439b89b500d2000c01f8a2709de30224dacb75133317d430f44ef8cb2198c27789c312c61eec47189991581269615e9027129625fc1d982f100be309c2088413115a2dd42fa8c090dd6187c5ba8069007e00e43388631170d257e3b587e314b21e4a2f8cabd13e2392c3688f390822104c15e83b31d42409c2878195184e25a41c18c0913821bac109896311c500162f8800483970ffc2088413039517c672586d10766232479c86950be219645dd495d9d42409c4a9c195184517c637389f107fe104420982bd0f4a14bc6139027046a27441c18d7101c207b62f580410c61001672586d11e720ffc2088413000a2d9c5c385f50f462dfc5f581cb915a2a644e99027184e3024375852e8023134c30e40058bf62af44f88e4b0da20ecc4648f390822104c34a82bd000a07b439688e312c600441c18235184e25a460489c114f620fc109880902f63374545401191c610442078413057a0ecc28789d713a2254c51285f10332201c11d895d01c2000400189c3138e257c4da81cb002125764c9895d136200440bc81ca8be3309c4b48c0914f620fc3bc88088a1f0af481382f1129600ec4ca80e083db17ec20782bd076607b4209841107fe3ce43d28abd13e20ecc46487eb1c961b441fb8695057a025c84d88e30a5e20dc4b18c27204e08d440389d113b60e0c5128aa301c21d74456803716ea2d2c5e18bb106a61f8c7ba800f030e0c92002ce4b0da20ecc4648f39081e0af40028dc503db2c6458488ad0ce22a644e98f1b0c3d001655e89f11c961b441d988c91e72104420982bd0e5a238c4b181ed070608d44b4894b1382084c00080050be107b6208840f082601240708993132a25744d889a5129600140cc90270476072c4eb8953002307b428780109b8b27c41ff841108260af43d2909b0a5e309c11a8dc5070514be55e8a61133a14bc604509b914e104420986db0dd641dc6048b75184e4176654905c8f4b2af45308995131e259c4cd86eb0a5f346c0ab874288371a5415e81c1076614bc5d48ae30d9a392c5578aa9156628ec52289ed14c61e9419a8343067e2f445a7901f171619442ef8ecf1be24364513849700ca106c1bf837d02f625144c980e10dd2049c39f441b8ca2106c09c89a182561cfa20dc6511be20194767849721b2177c15e841b04ce0e0c0708993131e26244a2899b01121d8c0ab863320421d1220dc41b13fa268401681571dad1e963668e4b155e34244ea8a3b057a0ecc84f8ea115162f440c98bb51af62e2c2ef8ecf2136289a297c1c10f4a14bc5cf50e5857a2abc55489d5144e27b41bf837d02f61f0410980170332038403182f4a1bf0af41d989bf19fa2af455d89d519a227bc7fa90271c960dfc36a90e7205b263c4b049bf857a0ecc4b3896d132a26fc72588c90daa1b5c4b08c89a04e08d464489d0937f0af45578aa913aa27b4873837e8a5f1a5415e83b30d9a392c5578aa913aa27b4649837f06fa23944738d2904d21b6c37686eb0a5e439432789bf15a2259c44f8995205a439a4dfcaaf0d2a0ecc4df8335067e437c58290eb94362cf24dfc26913aa0af4750902705e2439c0ca8609132a289c4df90e98f82084a872c6cd1c962aa464988e70dd61bb447283b3057a27b41be826906fe2abc4ea8a3b0d2a43644b38c09132a038403282f50c2605c48654e8b80ca0bd250dc8a10bf619f4745452f8dd61bb436d86cd1c962abc68489d514761a5415e83b314362b7c4b68c090cbe427c4d3899121b23f34070852f002e01943bb82f502e2068250dc6cd1c962abc4ea86070d2a0ecc872864f17ae197c2fd8c091322439c19a8a1aa1cf0af47fa82f100c60382872c6cd1c962abc4ea8a3b057a0ecc604899121b2038403290e385ea184c0ca90caa1b317940318612a0a31b347258aaf14762acc5318aa91926275415e83b31d423fd481382f1032a018c86b47a58382103c1ff90d90f4a4142677c6f919dd43762c8862c8f4b0ffc208840f08260ecc3668e4b155e2aa45598a3b13aa29146498a630f4a2b1c86e90e1115642bc4f2c96d13ca0d1a86ec3ff1596103c563841108260af47508ff505e2018c86e90e18c9e349a86ecc9321ba065c0ce90d68f4b1e948038f948f4b103c3d2865121bf193c81a47a58d9a392c1d98aa919262acc53190af155e29144ea8a3b081e0af486e819b0f4a0bd403190df0dce177c65d8630a1bf407c81a869116a5437686e86e70bbe1cf431690211449429e81a90a71f2940d680f9034a1bb) (ReplayFast.packedGroup 6 0x193c32c8b7b0be60d4c4d245f1857a0ecc75085f1032641fc44a8792a0a30af41d9905121e62da43668e4b155227b4649837d11ca239c67e82690dda26fa879c6bd0dc2435e725908d9afe239a828c40f07fe414484683ff0822104c15e83b30d9a392c5578aa9156627545048c9314c63a847fa902705e2065486b86e10bc2238c34e8a270b1a1efc25090f321eb14fc00e8a22a1e7156c3a090f182ae25b44cd50d780c61b347258ab314c62aa46498aaf14760ffc208840f08262c3486b88a10c9e4202828cb6f0822104c15e83b30d9a4144725865f155e2aa45cb89d51412324c37085e11d420bc4471869d144e06540318c0b8b1a1284605441b88362efa876c12f00820382853c6890c3d425e098850e9f6700ec01f8383148e099c3d2441b88362e7a664c2bd0766392c464856d1912126c083811106fe131e17889d513e1126e36c894b14a9106e20d8695057a07041d984c709362b3c7d98cc911ce2af455d89d519a227bc7258f3911920dfc1be86d1046a25944be89a9046a429c03482f502e2425a853c00100760bd484bc7850341332619886e715a241ac6648adea0d7429c7e64fb3857a0ecc3e68fb311ce2af455d89d519a227bc75082f11c960dfc1be823102e200ec368896512d2252c4d489c1132a06840708c35004e084a7d9c7cd057a0ecc37686eb1f662abc55489d513da324c178837f06fa239401d8cfa9f671b9c56886eb0dda1f341d98e4b11921b443968fb3115a389c56f4fb3857a2a6454b89d313de324c750837d11ca08fc84b449b857a0ecc5b7906b06620cd41a1833f0e6e239c55e8abb13aa29144f7837f06fa334410180d70bea0af41d98e4b1e722324368823509361a2445d8d270c3e18744478893113e3ecc02f806f19621ad417a800f0b42064c3938191005e076224dc5f50d2a2c645a58965129625f44ca90ed170e126c327865716c241845d8819b21df0bd401d8068a1db17d427787af0e2a1c4485fc42700691cde37387370d12422e45d8d27113e2c2a39bc737163141ae3e68fde8c6b1f3431a4d1d9a3a1f3615e83b30f993f7e34a82bd07663f7c5578aa913aa27b464982f106fe239c01d86ed205540de4be80689fbf1a5431ac2bd0766392c46486d1191234744738abd157627544f782f106fe252c01d897f00d1126e0f6806901c20bd409781950c6a18c424d89448f9b3ce45578aa913aa27b43e64d1f8d2a0af41d98d1f11ce2af455d89d513c233444f783171c960dfc09786d10a1d347e34a82bd0dce34745b38cd10bf6227c33e82ec9a3b1bac37682bd0766392c46486d11912309c4b48c0914f634744728abd157627544f7850f06fd347615e83b3108a09a4420837d101227c44ea8a8a99130af4644452fa06e01a2263c41b0382103c1ff84c7158e2b2c2978d5515bd33765598a630e7d257e368906a8a5f103c5638acf07ee422c1988d1d159e103c56390a70bea0ffc565841108260fdc46183730a5e2abc5548ab3148a324c53188e30b0e1b4436987af15a2257c68f859102ae18d4316899b0bd62614044495f87fe1044207841312ce25344cf8a3102ae1d0c43285bf0a1618d43168045197514be5678ac7214e17d415e83b31c963ce446486d10a5e238c55e8ac113aa291453187af15a2257c4bd8c27047e3f7a4afc987133a30240ab8cdc8f5f19c44d2452f8fd63ce456390a7106e258c56d87af15a214bc613880712be2b5a297c9870a5e30245228591217b18d431680450111429e36d86e709de2b42845c40f158e0ffc208841307ee30765658353183a34767d7865915a2229c04b8cc3217a0ca260ec3b3115a2a6454b8aa119a2274c6498a631c963ce44648ea10da208fc6e244c7883607042638c1d2116347284dc64f1181422e198868911813f7e17a8f7580d23d5601c85eb0c61371661389f3181134761ff8b3b081e422a66ec7431dae160c2f580890c6930760e0841b217e131a5f5c19905e929ce0f382f4934b229c04b832919860b5c16c861d0946003a3d7c4ef114e025c38a871106520c9444b87e304f600d2263c005098e193c2078d271625131e3d784c68a67104420982bd07661bac4708971181225146138edf0a661fe43b287c48f5f27541d982bd05e222ac1ff840f0d2a26945598a630f5e1b4c084873f0db61b9c2b78689214d1ebe4d28ab314c62aa464989d5204e0ffc20884130f5e27ce37590af1a36275e36890010e851ebe4ea8a8b204e259c0168c09133e29cc61381570da21d147dc87ae934b0ecc4ea8ea1032a0af4178902707fe10442098e4b1e722324368850f12c2309c4a589b9133a25fc0ab8069007e25b451386eb0f4a0e0c4f989f514c62b0c68e47a58f7a084a263c695098e27445578e4b0da20ecc4648f39157a27c41ff841108261e944d2852f11c6392c36883b311923ce42088413057a309c4b18235100e0e0c07080490002000c3b48a24934b10442078413057a0ecc36d86eb0dce30242b78c27046a0e0c06b8cb08adf2c2450d8b66898f2abc2f8400587660af40028aaf13aa0bc402f8ea1032a064c54590271566298c5548c9313da2ac453c8d0907fe104420784130d2a26942b7849f898e1ea400c86d300c2042408183830cc6127c3a089b59a36307224fc6590c9e1b6c37588e1005a25c44e0894504261d9451385dd093e)))) (q (q (q (ReplayFast.packedGroup 6 0x2d9c1a18ffb20b217ec54c8a97190e1abc35889ef13ba2cec06b892516e61444584840f182a3f2479983851072070c604896b9376084a288c5fb114e025c4b541e98d2a3e8c37386eb0dda07a45e78b19081e0cd460a8511074e0ebc5a59083124a30244208bc883d31cb437581e89f471b9c36d8fa3170e17ec453809712d61aba7d6c4ab0b3e13e27d1c72d0dd61a540f4cffb210630740f041cb83820dcc0f481cb1f1a3e8c5638b090ed3197c7d641cb857a1bb437586e703962b7c5678ac70cbe3f34456840f182a42dc54b89dd2011072e0e58b6e84e30bcc523883903361da20e5c6951776197c5ec81cb03c30d0c32f90591532274c13881e083970d0c82c8aa114c6342437586ed081e10441ff8f95163624944b681cb162e266c2dc90709d1b204c3cb41e995b207a45b788e707fe0fdc7468fad17753ece10187e29f5b239c1ff841108263fec5ec895ba0b22a84531895a83d307a45b745b58f5a2d420f4c6db03823eb42da81e911c93eb63278bd7053b17ec30641e9857a0a744ea81e9076201945398ff483d30a746849059179e275437386db057a3eb422583a7067e2a0449c8ea105e22ec40c9881d03d13eb614e8d0920b22f3c4eccb4b124a3dcc5e4429d8dce1b6c15e89f1053a0ec45ec837f170e035c2fd88a7012e1adc4b5c6470c9a12ac2cf867b09f10a765308a0513e21bac3768695057a0a741d3833f08b60dfc1478c091322038487389d921b10a763738695053a07845c3429d8dd61bb436d86950bf6229c04b86470cf607845e78b4b16c224945e488410b7625b47d941e18686078414e45b587ee0ffc7468fad12d616d27d6cd0920b22eea746c65f1fa125ae3738bd912d62e1a5ecc343115a313c7fa496b914e17ec03283b107ee1b6c04b86470cf600547d688a70bf6025c32680ff06520b5c16c807f019605444b580d70d6e12ac00745b594c21b9c2da801b1d1a2e1c5ec834303953a3636d85fb114e3a3445385fb0db6025c323867b1fb93fee1a1905c9fbb29841ff84110dd61bb44b6899b02ae1d147ee8343179e2d842dd8bc9124a2d2a7eec01b03962eea2dac3ff08221b9c37586ed0b6a2e245c38bd9167a24944b68fdd17093fa67dc90708b6b1b6c2fd88a71d1a16d27d6c33106a63eb27eecfb91f67266c8384fad91c20ffc37586ed0db642e45a545b587fe104437586ed0db630744b68c271336055c3a28fb90b6a229c2fd80970c8e19ec5b18b391b6a2d7a65dc3b5119208d41be4c1d8826104460449e585863fa20e0c1c115ed276e47384110826232c463873d215e0ed42b38c2887030df41c082cb01c11cde34390608b0f0b5c194455b8ae2174a0e0c1c1177d14c6298869c883719645c541c188360dcc0e088c313b6156c56a8ad30d7a43cc72583f70826103c20883ff15522acc5638acb1412324c5318737159e161c8068ade8b0f2b2c56a8ad30dc20cc42c3864f0cb23c9c56847378dc2238c19885e10d3a161c2c6865f13c9156e4ed841b03820cd41a1855b19762e345878ba5201a30745b588e70d861cda697ccd11c9532ee8798b0d172e3eb460e8c0b21ad1cde6bf8e4a8ab7276c1a18335083607042ad8b8d161e2e948068c1d16d61b0c7258aa91926414a2adc9db067e0d0c19a8331083607042ad873719763eb435e909b1c962acc5318aa91926104420983f711860dcc69785871f2932ee4ed8331067e0cd41a181c10836156c39b841108260fdc15e837311862e5c7e38b191696392c5578aa9156629145048c9314c6238c2c3864f1e4e2e1c2f38657144e1a7434f858d094203744b88cbb142e13b431b4f278be6229c04b832506520b5c16c9091001d156e208841307ee0dcc461855b1816392c5578aa9156628246498a631f661b844718fdd16123c9c59d4fdd8dc228ec20982bd0bc2289c34e869f0b1a1efc25080d91fba193c328908a9fbb184439f873d0ac63fea7d9cb0d167e3074793d0e10b0d30768528fca98171b34793455b8822104c15e8b75172e3f1c2f086e11c962abc5548ab3144e28246498a630d3a1a7c471858d0f7e128406c894d12ce288c4cf853f02ae156c3a049db88360af40e083b313b62b5456986bd0dc243cc72583f70826103c20883ff155e2aa456389d51a1228246498ea105e2238c60e8adf181640345674c0b8bc2018c513869d02e6302a60ecad5213e307456749db93b62e7a547c9ef1f65276e20d81c113b643cc5c849db881e0ffc547905113b62ad472586bd1fba2c32828d051151e0ffc2088413057a0ecc17890f70d7a1b847258ab314c62aa4649805f1fb6193c84090f99122187a7edd0af0e7e25b40848fdaa1ef103c7d6d00d16192a3e1ff8411081e104c1fb9051057a0ecc4618373093e1af43708e4b155e2aa455989d51a1228246498a631d420bc4545819300be29ac5474bdb8be61882547cb4b16321b84471883706a6161c327861f112a177444888990bf217dc34e8a27151e14b43df87e9178529ae45686590cc629ac44a85f317b634345f44a6b8c9e2eac31084d909a62d4c7d68b3914d626961a985f1812e229c194449f8822103c2098607057a0ecc5cb87a30be22abc5588aa9156627546848a7913da324c5318ea1204e0bc44568193032a127a2f8c7a3171e0ffc59f840f161a0fdc1b98a530fd617c44ed8aa3115a) (ReplayFast.packedGroup 6 0x27bc15e8b9516920ffc1d3833f08ba116c1788ea106fe0df48138155051e00ec0ca806912f226e449e9073042540c60e08005123a248415e8f7b20620ffc1d3833f0532239c22d86db0dc23f2c5028d0f13c213bc0408317161940c60e080051f5f24845a24f7b972a37bc5a44df587fe239a2c3cbbd1f5e17d434a80050c0e0704490891d0b0e239487b90fa8b0f070400289210bea1a5430382bd06e620dc2c39031157a43dc4ea8b050d120cd430f805f00f20bc47bd8df4a06317d447386db0d121abc658861f0c3a15cc252807900de2f5407b8031001e40c475445878d2a181c1b9858721ee2d122c3c8a10bea239c36d86890d5e32c430f861d00f201bc252835b01ee003c0a281430b0d43ee87d8b4897d70af41d78bea9f5f070400283ff081e43f45a68b1b12563ebc4508bcb0f5633dc5b150fd87fe248448e90fd169143fe3448e4ea1fb17d487dc7ab0f3e2ce45a190658d0a41824adc95b1dc941762cf85549fbf41743574faf86aa248458d49c790161e42002c0051775127e4a08c1c800b2e7c002806186862b62002c061076629ac24f8abd157627546848cd118ea22b446481930f0a1fac0028acf1f5e271c56b400580c229ac5b78061093e2aec6688e4b0d7a001224fcad900c229ac24f8b6e94d71b3484f8cd31c95127e0e08061118624d4225849f0dc200165c88607000a1f3430380051fbd127e30383b30f460af41b98f8d11ce0fdc002849f0d7a392c55789d51a1231d4178819300be29aa030c061173d072e52c87e680c301840e58bbb157a34248328ad8a173180c16c889aa0cb4164831c65f16dd072e0e58bba9fb326e41094e2b914e38aa661c6bf217127665e1875f17611da639f873d0252055c2dc8ffe83972ef40e58ad900c22af46848ac312ae27540e090590c9e19643d4876913b22c4c5dc840f124a41945a249d98be62af4561895713aa1834453809719861694392814d1e4e0d4c5a283ff20c91da63d483430e3e3f643b483a720c5072e5de81c100c2072c303869515be276487bc33f205d422e32b907f8b76386c0868742839717d434a8607157a34241b981cb20fe2b44338908b1f9a40bc4568acb1f5e24948308bdca11717d4338861f00de01e430e84ef0e22229c04b86490946422a83fcd971596249456e87a70f362b3439b8ad683972af468485f50d2a181c15e834320b240bc83f864f0cc60e943d187a90c3e18740e588db00f213646898bae80c301845cf50e185ae435e3b9889aa173036434f455f8d3e157c352406180c22eea84dc53f0d49424651a86a480c32ef40308ad8a0bb051c35a40618f520704030905ca117003c7c882d70d6a226c3b98ea8a0bb239c1ff905d177141c616c82d70aa2003a835c1d3064d41764928b449fb32cf44928b84990f239c1ff841108260af41d88f2d1fb60bc2030c06117752a0e3d48b8483972ce44928b5e80c3072c0308bbd0c9e1b9c37081c115b21b6c1a187a90ed22e4415e83730bea2a0c658861f13a2035c08c89ed06fe0e9446d8d1317711da61ff8768950717d430e861f19621abc02f8119009a03dc252857305e200c41d2855504e3306c46d40618dce1bac37686db03960af40e0806115c224c45c4834320b221842778a99152e2c6c4f789dd081e30547999009062e00b402280411506291c1c287c1108d018603086e70dd61bb437086db0c0e0af40e08c871f9609c45694c87990e1b6c65880d70bea1abc373837320d62b4445684ef0ce22a64563861d0c3e27bc77384a50ae601e403783a501ee236c0188c1b0aa9321e1a190591532274c79689ef1ff61b6c65880d70dce1bac3768607057a321c82e88e506fe0e141d2826911b630244bd89bb1fb22ee441c82130002065403482f2a0bb1b6c3d48769881e1da44929053967a13bc7ca4f2d857a3cb2030c6e70dd61bb437086db0c0e0af40e080611f962b4c5cc827189de0d0c82c8b0d15322a5c643840f182a274c4ee8b3f20120c5c79989250002000c01c8045181209c45ca4061977a17d436d8cb10d5e035c37386eb0dda1b6c15e806120d62b4445684ef0ce22a6454b8aa1158e187c30e89ef13ba298c60a8f331dce01e42b98967074a0e9c1d883af004a267c46d88251fd22b72030c34320b22a644e98aa114c629dc4f78ffb0dd61bb430382bd190e0184472837f070a0e941d8826911b6259c4cf8fe917723f66492881d0f462d0a030c6e70dd61bb436d840f0822238460e8967133e018467dcb0512b713bc59e4061937614b415e89250ed23fa41d88ea105e20e0c0ca805f00c2084c31189410ae61d943e28ca31bb51da658b84ef1709072e0e58b9e83d30af4178837f06fa018c0998cfa83c31ea45d141cb857a07040e581e111ce238c209841107fe1da45708ad315be2b3c56586b90cbe249456e8df9107e307450f81e88ed32dbc3b48bba83d317847ec8a6114be28ec5138a350c221a7424b855d0a7d078637086ed0dd62b4c5cc8b69172e197c7fd905917b20784550841107fe30745318967167e420c4cf892502ae2e547dc8744839707040e581e912b62b62828c81311b5256e4ad8b6e9e5b0ec47964fdd82ae3f467dc874292b71b3c5dd88e707fe1044209865f1ff6256a0f4c1e915b13e8e3d48b728a2315b461341e98e5a1b9c37586ed0db60af40f48b7716ea)) (q (ReplayFast.packedGroup 6 0x745184e8b8b5a1d6a1d8c2bd07623a2a881c6c10c2141361ff90e5209a239a87bc7ad16bd43be2a485d4a1d70d0c19f8b4a9ee73dcc5dc41c1940a280c50089d513de324c8138ea106fe07041be50e5874e415a871ca81171d18d633f8634a12f1ea45e550958da641fe1db88caa0d70b5c8355053876a40be40188c89fd308fc4644fdd811218c27edc67b0c193ebe2528d1f8ae6137a5f5cbeb15ed34763b781ab0f25337666e8e4a99f717843084c8781ae0e0a601c76512892fae0028bbe97cf139c5464a7382aa044439f4985930a24f427390bc92d72b8c5f38bd08f9b13643d2c5f30cda1872398c0390115199e338861e8c6b17d48304005800a2e7a2b7c17b0f49131e15e86971d620dfc02f84c68a6727541784295882610444b68a2d0daa1b5c8228803052a1eac2de886a851f25a44e083b3057a199a0e0ccfd11ca06540998269002f302441c896a800b2b6414783b3000a0af40e08635002e43cc299892b0ade1b347258aa913da324c1bf88e719fa23940998a728adf43cc59d8b69067e40bc3e688e71a52347c36d856e8a6743cc1d985330dda1bac39886cd1c962aa464988e514e70af455489ed06fa09a41bf8aaf13aa00b44b38c091382265487285e5219603840ca8e8a8e6314cc37386db21e62da42b783350f9a347a299c3b3057a239c55e8abb13aa33444f78e4b1e7223241bf8cbb0da21b343f5896516e625f43f787fd16e22db43b58793032643ba104cc031c95005e1d982bd082610441ff801716763e543668e4b155e2aa45598a3b13aa324c5318209215e30748718fdb0db61b8437390eb167d08261ad88a11a7d005e207892b002e1b6c37086e717d615bc20786db0dc21b9c67d82bd0766392c55789d5155227b45588a79150a28ec47086eb0822104c60e89711322321c539806300ca03841c1853310060a54104886b219625143988a27092e1842299c2bd1c962aa44f683b3082601943758c1d13221b8403180e1070610444b3899f155e2acc5318ab114f20ffc2998fe902f618245134cfb962e2e5450d8b84990f0af41d986e118ea0bc48138ff5032a018c299456f8ade2da25f5c6cd0ade302a4f9cc0305e1005e1b68c8719f62acc5318aa91926238c55789d507fe104420989f3002e006c5f58cd51fb62dbc32e8d1d129a43c4518874110ca16fa68ec83f177133563668b6e93e733ec5598a631552324c47182bd07662abc4ea8d1d16de27cc0328a7293e70ffc208840f082633544f98f27a1e21cfa68ec6d31a39321e67d8ab314c62aa46498aaf13aa409c1d982bd13aa0bc447183ff0822104c793864f190e34747ed4f27881e43ea68ec6d10d9a411441f8b7299f70ffc208840f08260ecc7258f3911921b443668b73100641144a5883f133e238c5608a631fba335632790fa8ccf31d484b910a8c6b0a3c1d98005057a181c3338cd50db61b8437686e71a3a33ec3e68635155e2aa44ea89ed05e242541bf4cfb867e0cd467d4de78be617d47e54d1d87fe414a66ac60719aa43cc4738abb21ee3344344863506620cd46ab8b0499ab44047ca4b5589b21882546c5e90c59199e002828f0cce1b9c37686e107660af4546910f066a34743e68aaf155227544f089ed05e20c5c1bf803b011633548764a8d8d12103c1b690fa94a717d45858b8316fe22843b5889b05b20b5c0078db9151a3092525c66f1a9d199e14791110cce2aec6688e4b143f1af45c846679f5e238c41f88e70822104c6fc8f8d000a0a3c888836d0896181c1d988ab057a294c5578aa9156627544f68a0914c6379c5aa8967183a292c4dd8a1f0cce443487846678e821cfc2dd85b90cce179c513869d094214fa5aaca531566298c1fb8b0d22061a247938b551c362dea6f3ca531566298c208841307ee1af4586910312ce1a247938b55133e379c32b907e94a70dcc7258f3914a61b4440190449f5f0704002828f222224ac5ca836d0d7a392c5548c931f5d44567258e330e79444e35e8e4aa223001414783b30bea444455e89d5057a1a2430f805f14e60bc2888cf8d221f4424883510d802e0af4084810105ea442e1c18195042544264508b12a20f0db466551058cae2d6a881c68521f7355c5894faf9f1a2c5c7bdc8a119971a2445e458786aa332a147cad9000a07042c3828f1779370e1ad8d6a99eb177c316428f857a248448e828f19ea2d141ff83a7067e0a6422d8a05140628044ea89ef19260bc4750902706fe239c4728cfd0206065409986e1108220e476f8c0899eb0af45b98b9516923dec37085e10d720ffc1d38abb19ea291c4f78a35175e1d741be8dc30d3a080c5e0852d10261f9a147c6951f5e2af455d8ac313de255c1479103168938c604b867d1c61439e24e84eca1330d6c4508f06851f275415e8b7316920ffc1d3833f132e116c1788ea106fe0df4813828f0076065484c90e69f5f1a5415e8faf21561bb45a283ff074e0cfc14c88e508b6210441c8a05140627544f7902705e23a841bf837d0076040c0ca8c76a0ff16ec3a1907f02ad3ebe34a82bd16e62d241ff83a7067e239c69488e519fa1b6c5c2889f0bf6286c33e8b1705da274c4f78ff503d1161e2c38faf177940c65048a5c9f5f181c00281c1124224748188abd15762b0c4ea895721f63ebc881c3ff20970e9c82551018d1243f64508e4ea1f7) (ReplayFast.packedGroup 6 0x1bd447145b78b6e2ef2263c67f098d16de1ff840f07ee16dc2de8b4a8a1f0ffc20783f707622fac2878bcf1696248c34b85bd9632248c88b450f87fe103c1fb83730a1e16f458d8b4d125e1bf60b483530916093c1f981210eb603542e880148b7b1e8c1ff85bd12462d0c34bcca302d219a62e7875a8b7b0ffc5a289231946173c69a84790eb5143e1ff840f07ee143c2dbc7a31756207429845378bc21a7a298c92311b9143e58d8b4d125e445a263c7ad16c512ee49188d88763005c56c429d851e0df214ac655139d0a3e0b88231042507ae41f84e91ae507062768632822b05cc0d0401b8caa177c3188e031159005e0e08beb1ee6143c263801b0d1e005c19a88688057041c24d4017822a0ecc15e802b002e04541478a0113a243940f5428f9c961b0c1d841eb822a392c36b8a930daa0ecc46487eb0d860af463a82f10326182c4df81330df604dc1bf89f113c2289c18b875d117e1e4c5a1402b805200ac37a90de83cf064c726411587660af4395811503ce005e5578aa913aa27b46498c75204e0df41bf911911ca0654099801683cf1a5c66441158dea33f46bf8cc880371a3c28784c70a621e7c1d984bb155e27545548c9313da2ac45428ab3051e1044455872b0036200440187ef03d6079c37a8c1d208a26ec032910d01b204520f3c72b11560a3c25d8aaf15622a1455489ed1926006c401880113aa1b6c14a86f903cd0a5620783ff117e3e5459f829d167907ae47086db0e561b0c29b8294803728ec4708411082607ac68d829512da28b4524801b0de217842de85630b6e19a4308401b882610444a68a5b12e20af41d988e1052a307451d86fd0bbe289c3dc85630036185c849876700c625123dcc411082625b451685bd8f5616f200dc01b226912ee1d988c90ffa1ee2147c8e1082222ac1d982bd0e562a4c3dc8aaf15622aa44ea8a8513da324c7fa8c7505e2409c0ca806312b612ec85488010fde411437a828e897728ec20884131a3630744b690450976250452485b7212619a43788ede92b70af41d989d505e2018c8138ff50d861b54147909312b91ee636d83b31c96232489986c30fde14de37c853707fe2d0c7ca8b47167e2cf4450876b0bf6226c83886ae8a6314c420788688a6f24b483745318a1e23841ff840f098e1b6c1d982bd15261ee42988aaf1552275464982f100be266429b86f112b622fe49690348a6f2cfc45f8b0c8a63103c1ff87b908221b6c1d982bd0e56392c46490530fd620043f785310d923cb408389d113da0e0c29b86f9183a26ec109816d02f628942ee861f0c3a442403789c51b722d0a4e2c92d0c5d1ee659d88bf161114de2078537113e41dc6668f948a6f294c5bd453189361bd482244c78a1e14c434784c7226e0ecc15e8537155e2aa44ea89ed192631d4178902706fa0dfc4728cfd032a018c099826912e200b44a289c119e114de1d982bd1c96232436a86d7191225a46138a7b0a6e202454589d113da324c1be837f11ca33f40998269181114de15e853713aa424c178806312b914de4f88abd0f71131e5b984c7067e0cd45a48b17125a4032263cb7307660af439584c7155e2aa44ea89ed192631d4178902706fa0dfc4728cfd032a017c01d813304d225c40168945133227045ca82130d36411a263cb730766392c66486f1098e2e12298c68f2271143e34783b3057a41f4826853111ce2af455d8cd113de392c464905306fa0dfc3f588010ffa1fbc287904d066a14da287c9d5057a0ecc63a81950326041c4f089691382084c01382650a1e3f2434c8a270eba44243c988b7125a2d0a298d07d081e14c4434c33121f514de8849081125a2d12298c41108260ecc15e8537155e2aa44ea89ed1412324c63a82f1204e238c6fc8195107e30244dd82130706040c01d8c271dbe250436389c50a6114de1d988c90fde2004725905308220af489d904512ca25a441f89c111c62af455d8abf13aa27bc63a82f1051e065454789450bda14dc513849d10d2165289dcf2d13a2324c43188e2a0fb0ecc15e872b2272239c55e8abb19a227bc72588c919760df41bf907d226f0cfc19a9136a0fb041c2b6896914f625944ea83b3057a2a2c63a82f11012065401d87bd128a41f4849849aa273103c1ff9137962e2d2445fc8a106aa22fa34bc6f70dea0ecc15e8e4b20a61a5c36386c906fe309c4fa8c09158644624dfc3b3057a437c2878eab22310ec61d982bd13da324c1bf911919fa04cc4df41e7a08a079c1d8513593220af400c85630c2e018c76f80e102f60e0a0f5c1eb10d51ee61be87b911c93f762ef80630c1e3f72899ce4b20a61b5c36a9044a2631b1c3649044a25f2aa4504869ca25b27d455a512b81ba036403441c183822b62890cc9f14514476148845aa0df05a43aa41c1a23a0af45f5906f224244ac5e58b4d07fe0e9c19f81c0a1cb0ffc872512b8d1e247c36d83730eaa235446c811f2253095c1f55127a24e30224bbc9770df9449e8698a24a0df449c8378b45209b0cfc826506f96920ffc1d3833f11ce2af456189d512ae41ba893d11d17d644865dc9121177944963b38944a2471eac5ad5121a23e1e7c5d5511f925a29366d88a4ca23b3dcc56c511b8e161c1c01a41c18382439288cc4111082239266cc82719b1445e0b48353090d44462f9861ea21f05a433b8e10a217))) (q (q (ReplayFast.packedGroup 6 0x48fe3b78796a47b19bc30e523b8c0648e6300800ea0f717b483d5237859e3fea80dc6a50d3a04c4083901aa46b236446a83db1a2548ce60d83e911b148c6311878f061548be2e8867f0ea110661d983c3083227e44b0522d92be1cf439f85b1021630a2915c71d245310bc4815227885a2402912c76d0ede003a399c73311961cb6397872d1a091cce5578ab51a12255c456873308b9488e4728cfd238e098c60452218ba224bc3ad521f803a29f4404521d8f02322283ec5f520fa32c290dc65100ca485c51c8df0944314fc5108994a4330aec19983148b7316e436591fca42f0554367873e9f3714ac7cd8526a42b0a5c6144a8d89222a32909c57b09bd484637888e2a41f1354906c6870c39482e34380cca41315cc2a95207849e0ad2902c11b01ed480e0da8c68a403091c1134e8386ba3a0a8ffc30706160d940dc51fd8dce1cf28fdc90d11a947e61de88d094b7130c25e8a5a8b1f18cc2c78630a3ef249c7f951f5832e0afc17951f3a3820ca2104c20918e947c64858900a3df1bc46fc486f90de1d5a8f6c3b9033a0bda8f5c081065d47a604f832ea33f467c0ea51e782c2122a8cfc283233d477e2f391dea3cb0a2443f51e38b5a14928f0c28908b5477e3788630a3bb20dc3f151db82a23c428ecc68b1181475e21a8900a3ab102461451d38de2239a8e8c90b1205473e2f386dd0c61473635791cb8b521f828e4c8530e2e241a8e3c12b025a239a8e2c27705693bc61a98ef0a387025c33b8d16a3830a040ea51bf99a2280a135c9190856240212fc26b04bd05de0bb816f05dd097e12f845a9d1b1dac74651bd858e179452351bb8e8a16142df51b98fd62aaa8dbc3d7061546d636188caa36717843618612a31302048c45025877240928d8c437073546be1dc82ef046f08dc22d51ad8d9a392a8d5c84912752f6e3388bdaa3531b346e449e387f2278a8d3c223074546963ae8a26a34726a40d0494f929e280a8d0c6611159467e13d87e2a33b088c3f4519b850a111a8ccc223086e0e8a8cbc68f1cf7244c73d5195877a101415d8333157a2b0c8c9c9d513c2255c177831503be4642846c6c30de242346e45191877a116a8c7c2bb0666100c8c6c087062d254e0cc89529f7b0eec7de4d05915a341422e518b8df213a4316518982a203326e8c33307f237428c3c28903f5461641c88e4a30704f4050518191ce33f44bb517f99a62fda8bec92b118145ee4f988c8a2f3210c4b65177882e0c5c09b88e6a2eb00ec06f502f878640ba8b9c28303b527de2fa862287930f244a589f69b3724946cd51718caa22b28b7c6d5118d45b60b4836901a945ae347892d207945a61b58d6aa2cf0cdc535516599a6427a8b1c89d1201458644888fe93431ba44d0515f810e18c21e3c94b13ee0f1a8aec70f1205456e5128a96a2b309e4159499787fa265a8abc4131e5d34ee41f8d3aa2ab19546f8515388c2042c22d45658ac615946fe5151a29e117408681091be1453e089810f1be1453633d8646a29720fc37588e283d71be40f551498e06240a8a3c6dd1c3545161d98aaaa28707442138324a28306741dc82eea27f105479988e4a27b088c3f1513b880a0c523bfccd1118e3274523877f0c2144e60a68147073d44de3868c509a3324b468c51358ec21d8c49e513386de22ea536c29914d9445e34788bca2231a2c45b510d8d1e22da872ca5f19a2231a86fc4c3097a308a86dca25155142a635c908182a21cfa83ec5a10d6941de0a2843ea0e3032c82cc14102d541363359110a08f205c40a8024a06b02144a2500d86ce3fee03d83069f3712b42cc84fe9ee70f9c1f4802493c70c5c4f1888c9ecf2f1c76fc8d91d1323541ec83db1c9b15ec0124e0381da1ad26dcc5d10a5135ce25184fe9a3717443ad4cf1873a09241d14ccd9c7a0e8413e8f3c9993101415d8e891821322644482ee984310d41cd4c1d8366205c40a830506122f660908024951f1d8c15f8a2694b7065c6104a538786201c46449bf8ec60afc52349bb869e0c9a4c2c35f1ab9257648a901e90d30c5c13583188dfb24ac6aa45b78026149a2dac8971f35143e26a87a4893f127c5f5850f1776193c208841320b22a646688e4b0b6a1b0c86d45b58d1a1a0c2da450f87622fac1b9849f118616dc1f6892f081e0fdc28786fd1631143e1d88beb06e6127c46185b707da24bc20783f70a1e00543d68869160d143e1b988c30a1e0fb2434c35302d2122c06a824f02420fca2dbc3b117d625741ff840f07ee21a41ff840f07ee1a342db495d87fe103c1fb83b117d62574434cb4b125e21a24aec3ff081e0fdc1d88beb12ba16de3d68b39125e16da4aec3ff168a143e5f5850f0761256e3f5887a90d3445c58c45b7a22e2c1a287c5d1125e3d9a263c6490b4a352a24fc3b117d6127c3478929098e349c7ca44c79252103c69c8b12893f0ffc20783b1057a2fac287864f0b6e0e944348b1b169a2f3c1a1905915322a5c4e98d7105de0bc40ca805f098e2ddc031868d0cee05a41a9801516c62e2406585df0102273c31986f909ce127a434cbbb12460e9432783ff081e104c15e834320b23fec3d18a99152e274c6b882ef05e206544348bd900c61ee45a18ca30d1a19dc0b485590b9e2d645bf875712c21b6c4c248bf92462352434c7a30f721a0c5b647b992461a5e40e88d48b7b) (ReplayFast.packedGroup 6 0x224483053c984ae09541864f7980ee0d7c7bc53c78e7a29cc88553c58d9a372a7eccbf707f23f629e1cc1b0fc54f0633d8642a77f180401285450d5d21be436886ea77b3dcc40e8ee8a777193c43088ab168a2fdc58993bb170222b4198834506822b6457b87a717ba0b340d98b5b060a0c2460e86870d1a0e9402f8bb716de2e7c3f78a4ea7771e9c33d8b5aa773168c6d553b7886e0e6c13f89069e8b05347a248e9880a23a29dac7e70fc209fc11353b392f6261a9d8c27d044d48ce91988d4a75f24847f953ad86d645f29d5c59f0956154a9d4c00d0a9a08a29d3c549004a039c35853a5813a0cba9d1c2db001d4e863aa87570ce617529abc14326ad4e7e3aa88750ea54e763d08aeaa7371fbc57c53998d86231a9cbc0ed07414e5627a86429dd70abc77553938ba21d4a9c8c3ad23694e3e0098524935b26b44d3538d887a10ec01a538b877e0a5e14b845aa71305a43ac4fd99546255c54b89dd153227bc66883ad058626dc94790531f920dfc1be856d020e1fbc4b0825f02ea3f628bac6a30d3a04cc8ba5387909e23fa9c2c42f270710b401a409b8136003a872c88310fa16b43f590e50e794e061b78f568ab7165c2ad4e998bbe194c74c537f811a003a9becbeb15cd4dee4638d7f1ae91d2e3a581671e8222029bcc04701bd4dde7338d7f251d4dd633a8642a6e7291c55d88eaa6e3169451e536f84a60e6a9b6c5510a9203b407a80251856003a9b5d28f26d335fc6fa53679926282447388e30d3a09bc2c68dc6a6cb2b9c1618ae4a6c71e7c5624dfb8ca237ea9b0c3331bb94d7e2ef935da1b6231a9adc333067e2b1a9accb310ffa2caa9abc05301ed4cc6481933111fd4d568108bb89817302c5b586c317194d4e9998baaa6a31e745ad534f8d5e4d362cb85710bad4d2e1f786aea6930744193534782d6047400980d0a68b04841fa534386b20e8c0c381d4a68310ec99d533f8e364cf642988fea67721544805339850a216a99bc4ff266b149c294857709c54cce5ad879d17714cc60a48c64a65f004c100532d850600d2995c09f0c8d4ca660588c6a0431e7c56c4ff7910e40827e0c5df1fed10661de8418893f0b8424f401783ba005a1d8c8df0761001617080049573223c7e0485985b22ae242bc8570066216220cc3c50831127e0ee849e802f237c00b43b185c20ec2002c8df000933261998cc8953b12a454e4aad912e2ab292cc75f24b1409619f90248f5f17cc3d750858cba42127fcc4991ff1404625090109f3b16a47ce4fc1912a3f0255cc8a71571495e3b99256a387229c8e1514386a2450a610c2d518414c9e44e8bbe8adf08d42b74ab78eda2ada805c27b201549b63c4926ca403060490053258a4e1664295532386b63c1a990c40f1f914c7e04e91f2a63b1b34767531b86ce388298cc8a1069e3c1a98bc3bd1c5f0ccc717531585b6226a989c8a30be6226a988c6e10d7a1cf2987ca5907354c363738df8a617229416a8435064d4c2616688a7012e0d341955307801603da7acc65f1eb14c1633d852aa6070d9c18253018d9a28ec55788c6927f197c366893ea5ff0eb453652fd80f64bee1b183089c7f0ef471f52f98766232297bc40524314bd6495903ca5e7227448a862ea5e30dbc45e52ef86da22e2976c659239d4bae0c081b8a5d31a1c30f52e7844a1f8a648c5fb19214b960e78326a5c7002403f4de587f23792970c3630d0e01ec7ab52df88ba118c130829aa5bb212448c92db884a240296cc90f1a854b5e00684e2a5ab0aec18c52d39c762392968c6cd118d4b3e37385df0d9a18b479188c6a59b08ec1208462847308e414d52cb8d22326a964c03905e14b1e16689baa1a3194486852c582fe06e2961c20103fe05fc0dd52c18dc235d295fc5ff11354af640688d4a577043422e52b9877a0aec1784e93914e3a4a95bc6c90d8e309a54ec4d315394ad600480f6a567239c958c1350c61218e51b8a3b19262abc4718863118d4abe1e092ad8dae232a955c6d5097e1842954c36711794a9e8ca8d74a42b0a4490a4ce7886a339a952c69d118e4a8e29687eb0fc136964528da4a5431dfc262529f8102337a94ec18707454a6e300889aa533210420a88e4a1bb164c86e4cef9ae2324c6774c3d8c0630f294bc1ad06154a5655e8abb147633443089293918e362e25b8d8aa52334c48d9493f927e22b2947c3ad11914a361df845aa517154435752898532118a943c4a711354a1625784f8a50712bc27f52818476116a93fc90d11b149f607a83a0a4f7225c447835106511ede34e87b711c5442e88585be9d2f1fbc74b5279a37e117293bc6cd1cbd49d625484e2a4e703d435a527199a2397a937c4a909bd49b62549212a4d7179c7fe91d2a4d3105442088e8a4cf0354069804b0141499603d861ea4c714a46b9852aa4c30abc43e525f91420d6445c525d87ae496e167839aa4b31fb43e24d1f9802347a8f9d1f30655495e11287e6a49f0c241828121249d4956167830524a70f4c1ea8024a4a30b443b78309060a1e4c3ca81210af6493e12b8024983b1dac3c98795101630745dc82d105a61e9c00784cd16b5164637388e30c5a16442764c2b8ee61f4412a8c2b1a89493616d924b85ba003a924c88f0fc5491e1d086ab0fcd491646388cb10020edc4b05243879e03b4091524194662b0291ec5f32479)) (q (ReplayFast.packedGroup 6 0x176c2d554ff96662f44a7f8adeaa7b196c32a8b50aa6f54dc5bc553b8ae6129426e5539966a2f4c1d88afeaa6f2d943298b8aaa6b0af41d3837eaa6754b4a98caf72a5f0ec4596552d97d62cdaa95c033087d54a6252800eaa4f0b341845525963a0cdc580552386c60c1aa90c65d16f92fb65f68b1906662d2a5f6cbdf17d9547e59d833b161154761668d9eaa371c5c91d86aeaa332ed45b2879d179953de02694f6aa2f014ca7b80d49eef3ddc46455158042008c1f8551396860ef457a5511877a2aaaa87c7ef25f11fb67bb87ed1765543616d82812a17087c0c85509886e541e21c80348fdb2f143f68bcaaa0b2ed43cd8bccaa07536c4735501850a09f43f154ff802e2bf2a7ec92f110153ee0a681450d6553e65f58b2ca9ef046407b422b803e08aaa7acbeb16692fa65f48b61170e195c5d24d59857a3562a79c89b032222940ec54f195b22cb45a2904b15ed53be06880d3023a01faa76cb730bbe2e12a75c5fb1cdd53a663794e786920c12a72cb250bbe2c8aa65d4cb16d9538e38b86b2a9c30d7c7fd54df922e1d42a0ec365283953761b28304a99b53345bf54db973e1b9c5c054d9979a2e143738ba2a9af3ab45d554d597162ea498e8b78a9a72e1c3738ba488372ea420d8bd0a9a3236c46a83d11271533e0e78190a99b1b9c5ce54cb8d9a2e72a64c36306094ff69fe8b7ea98f1b345a054c581da04841d054c3848230a2a60c0250a923e7aa5fc2cf0fc6203c7a09397a4a64e5aa5ec14902860e8aa5dc281088d52e60a18053014152de5de86c3172152d6010802307e54e264979388a5171804945440b8816103460454b383660d7418654b1912a192432385a5250919a64978668a95f0a8ca56c427091546de16791b6a95717d483e8ea90d6952a6a1a830aa94f188c30e805f0c9e32a417854a58bea236446a881319b2046c090907d0d6a3aa43114d1f911e3e7c7a08d1ea94737f430885e116f5528626485250ae212d2a4fc02518de3492a4ec02f0062216a6d0c5d11b41526e2f386dd0cb218b2a4cd4351135525e44b8308a92b069c6335493a7f219c49325491835e0c324fec9fd0839523e03d8bda86eb03641ba548d868a415aa45c90b1abd52260a382d507463d14124822883c3078456a548787664be4a42d12d06fd520e04b86770c8a3cec732843d18c952064b0947f931e037aa3dd47b074551f604b8353064951ee13d832ea3e321448f853958cda4e52a3cc43d006951de04b84ef06ae3f14a3ac1d1064951ce31180a90c3907de15181f6a7ab519438e93d4a3d30b5c0e791e8a8e300d427b943aa8df024c19253d5a7aa51928f4c43d23d151b61de845ca8d7107c1ce54698baa1d6aa33c2771101317e2d4814d18bd519604e85ff0c9942fe21490bea8c7220c43d8251056151862d68882a8bf26a44b2545d905a21faa2dc551276951663d48ad8a8af06cc56c5455a15a0dfaa29c1ff03fa093415a545190a6241aa27c2cd06964d22a26c02509b61872a25c021023a51262ea8752a88f33447845445849a0acaa21c6830c3d51060d6830899a7334c4db543f802a1a4c068543d836a493c3cb543b9f8a17f4326543989ea1912a1bc435120d4e9e38293a68a232134152887e846305bc13282310a2150d616982d1001d50ce2ef8e0aa2f31f943f0818f044d40a642291789c530d4c6964d2580ee0c1a325c3d71a920c1c03b8d12889b196437386cd0c96232c2269171152e2a846498a631c5234a2226c6e7089a11546928d288c971b343738aaf15522acc6848c9314c645c469484510e7d1916322864a9b1b1a3416688a72612025c8148ecd1b1a28f2a18c6c30d453936758923d02423932a17c0790049281650286b0a85b17d46588a058d5e03b42a48024935b0ef412f845b05de46bc0ef8511839226b40d0423b877a28145578abd232211746088dc90476488c0868510a857180c007542988b634841774f3f87b23cfaa13c90d1e7550963428d40a8471a1474d542182be10f4049814ea83f069c3ca541d834a0c126afc8d91abe2352a0dc7fd118d4ade4488ccaa2632a6454b8cd11926446495b9131107e16f2898c41320a644c44b69244a56f2a5c64991191532334482988e719fa1bdc4b68c09256e49129c1c1ad0f25457648c8891270621444278035085e4572110c22100694e0e4489161120205343869382a8331c844835413912247c27d3d41307ce0fa47d35413a826505e66c88daa82b0e840a280f8a827226403e830aa8230f3c1e68024a81f22543cb84db281b236ca05c3db07b20092a04c8d911aa0f6c66c54078a6a30a27d3c895004a33647d34f8980623e22a02c89518c61f8c61882570aea20d2a01c7a116a550064859234a7ff0d5c98553fd8f362e129fdc92324694fe62f98b809a1b069c68653f7883e0c9a9facad1068a2cf29f9c8e519fa371a940c241250108de11e8236a7e30ce416281c322754fbe480890304fe4fb62d48034a7d70e5c9d853e99096213401a53e780de4ba21e3c241078d456e2ef915b22e1383e1ab8e0ea7cb0a44134886aa7c722642fb85f90612069400753e180f6047c7fd88990c3d4f7e0d78024a7bb094c0dd53db86ae40a29ecc71727af1c6401a53d58e3600d29e9c901265a0cba9e8c8950af6188a9e7c1b319c61e542bd924ea79b2f342028b48a797) (ReplayFast.packedGroup 6 0x55aa624c9d319a24be463a87eb18915b365758337160d5b2e5768337161159962fd96649cdb180c73651dd8bea01f431149f193e22af41be88e504064772b64c187233d5b1e1d982bd06f95b162fa95f4ad875044a3556c1940a1acc44c87d907415afeb1788e6ad7b55f447256bb879a5ae6125839aad6f2aec6688bbd2d6b2d146088af6a8d70b54a355651aca22f42b59c55524e55ac607683f4ad5f3c8c6e456adad0e546a9c3c717270d22064278880ad5710ccb54c43100695a9ea6d8cecad4b0b6c1d1828701e600d293ec2dd24f95a8e929839cad43495c11281910a9e1f8c141885cad3f3604472569d89e612d2b4dc6010d621abc076854500495a6629686ae981f303c0075697879a3c3cb1b567f94b259fc0db569586be527ab49c899074544f6426913cad23540478f53898cee4e22b47d36f036d5a362a7884b0fc159562109654ad170f0c465568980f6188aa32c8a728ca4892b43c54b001d594e2a58034ac9b594c32f964cad0b38f41d0827d04515a0e6778c28ad03094c1fa567f84a60e7ab3ec601006a03cc35b567b90a22412b3ccb4b077a2bf2b3bc89f0c9959d67ca90c0ace7494c1679302ace3227c9ba566f95f237245a3566d849e0a1ab35c849180159a6a08839eaccf2d6c3308b6eaccb229c74056638d124992b2dd65b17955986388871500694b1e45092c6acbf0b3c44d565d961e1b34584565b96c61e745d95623ac462e82b2cc2cf07960d84b2bc39b04e61212b2ac2a709114d969029364aca72d443318b6aac93239cb248df92799594658c84051695593e0e88286ac9b19845ab4bf197e20cec19e8acaac97166c2d48880ac932d1c6ba8b14ac8f18047ef91cd2b6200d2b22c89d12223afab21c3990fcd5906939800eac7f495c35596289d0b225c3558e849e070b6c781562985b658a2b1ed57d11c555fe42889192afd58ee35786b10ae603b40125639962a10145a3563784320642b1ac2bb162e1e7c5635633aafa38da72dc7ef1cb63ca2b18cc0312e14f369e68b16ac5f2d142028b12ac5b2d145dc962b877a3ca2b14c2250745589e26d954cac4b0c2c0608304ac471b345b85621806a074ca85561f81e61c14359561d96de586e32a8b809d2f2ee45b78bb72c0a3a5aa85d50b006958665ad865b1701537e38194deac2f495c00756158fc256c442e5613a1a22e027c2c0331f0958462fa959129563aa4b07c03129ed5836ad891cd1c45582e5d58ad9168a2a0457b5609968a0fe45895521a09e2d4ca908b66ac0f58145b755bdab7a2e22b02d5b31779452644e891322914da69b489b6ac0726dc6bf8e66ac03232caab8ae71b922c7aae4d5572b922b9a765c8cb118e3b2c3f78b31136e2d22affc5fb0dfe1abaafece6715d157ee01981d4abf30c9c053832eabef2c841ff8b38abeb1a0c93255f3a142239aaf8c5a509f1578697c8af69f273e4caf08b2eabdf2cc41d88afaabdb2cbc1d88af8abd7014c007539ba7362beaaf4d4db207143068608b36abcf22447ef55e5966a2ca43668b22a143428459655e38296578aa69d4d317a1578e0a186b2a187430c5bc55df8e0a577c35955e19bf22cc2aefc13b0ead577603c9442a39b153c8e651cb8a9e472aaedcb290dce2c92aecc2cd06960c12aebc24f07e557567c386aeaba7153c38086aeaba31ac435a87171d51573e1be813101c14a265a2928915b157361c1837f04ce084aae5c03501d6085c01255c9877a2c7aae3c849120925be08d896eab8b1fbc8a255c3913222440e9832eab830b0c70555bf91323e9491d55bd96fa1b345b355bb9d52567c38b8904833f517c0cf55b996920fe458b55b5ab6a2c22adbc2c31631012e025800eab6b0fe459d4e2591de3892ad9c6cd173d56c63f0827f0fcd40e681c8b2cab5f2c4457a833705e1085e42a82170fc556b6078800eab571ff497c55a9806a569e0e88357064d5696483959f0d5d568e0d78304ab431bfc734559f8b463aa2acec7050e0200d2acdcb1f080a2c0aaccc1612441565e1d98382ab2b1dcc11087e2ab1f039c078958f0049564e047800eab231abcac386b4ab1f1ffc0075365a9ee0c2a759ceb326c956361a68326ab170c9c00781d3006956262078b08ab0f051ca7b5183914e1922544c0d51512460c068558596560ffc5a155839f5e1abaac0cb3507fe2d32abfc2a71101554eaa988cb1b963b2aabecbb910722edaabdc361060d55e638085aaaaef0b54450889aaaeb09f413b8258a7db12a425286010fce540460083970d6e05349f6557396220cdc57a5571843a1f9aab7c65f15a942d685a8b7e98cb1c4ca758c651cc953ae38994eaaa9b0b3caa6556daa020874ab5c7e30fce153c42e5569962a1fbc58b5559aaae55647255567914a3a026d9c9211b65559657d8e5f15f111260188448aa4f0d2ca93556398de52caa74c2cd29d155865918b7907622bb2aafc90f1b6555761a69526aab705240a2800f05b20172aacd12d06f9555e1d983ad15d1555602e800eaaa72cac4db8b42aaa331bc1835467850a519a224c0330891553e82883d907b60e2401285730fcd5536929830aaa972c5c56e8b49232a2beaaa4c145001e180c3585547987a54a43575545806a1684939c60324e5550e0bb89acaa1f2ccc5e18bcf1792543c57e554180de187aa9fd531177d521e15e94868bb7))))) (q (q (q (q (ReplayFast.packedGroup 6 0x313615c888b189a0c1ac0bcb2d177a2efca6d9815a6d22d12c09c2c321b5577e4848e9d11aa1f443594d219a42582a9b1d36315e937de08d811f09621acc2cb87569b7723646dd8f729b6323646d88ca318aa15e4aef8df6a24344843085811923e236446a8f730aea15e4aef97a49a8724846a1580f923a357ac06cb6f177a581c74c580b977a2dbca0d8aaf155229146499809973e2efc5c0950321a24a7e1fb929eb00f227cbfc55efabde2f32c02c28103b559de7d696768e471dbc3915803836a525c9e48796b003227480e88ff2a564ce2bffc483126d5ff62fa97fb8d021872bfcc67d2fd55fde1b39116a33f00840118549274e37da4ddc2cd1142467c63d89bb0292540422257f585862c12bf9cdfd1a625bfa544c07b06ce1a245444d278d1e349a691c68f1a455fc60bf800eab13562459157ef913e5fb633a97eb8bf6190c7d686aeafd300c401085411bed29d65968bab176e2ef45a287f518c229d494757e790a64e12bf2c5f518d95f7e4518e652fbe240abf1d79712095f86a4e976eafbf4ee499c57dd857a412c4ab888cafb7243c7f94a5b80ca296a9afc6cd26bd521616183ad251e0fe4a4257d9905206ac3cb57d787f253c2beac5a30aa95f4e66c88db0f2e094c1f555278366549a902c90d2f925274bea88910c06236448192052fa64ce2beac90d18d95f4e2d186b2afa32d1c19d8b14aa5700c4a9540f78062002c2a580f70d6d5f3e82886b104a65f3608d8024af971f448fd57c9921a5f1e8b08c6ca05b40b48764c7788b6117412e812718ed5f1648d8da4af87246c91457c1a08e1f44be04f6190a63d829d3d3a70d5d5f0607386b2af7f05943a957bd80a61ac2bddc2471849572eaca95cb001d5ee60d6800eaf6f153c53257b58a9e2a42bd9cc2f04920fc2bd8c13f0292034abd7c6b10ea605949ab57ad86ba0694186555186ba5542a0dcbb91756581ca0d57ab885e00d2bd4c2a909055e9e4519394af4b00846fb57a390a210b448257a1987a003ab46c76b2d195e7e5b796052dfd5e7635887572f3704ec01a5781968a2cb458983ad2f015e662a08024af2b21244059794af2f32c44fb814529ed5e563b595010fc648043cb574d8a9e5d32bc9c80d1bd55e467a0968c9df3228c77c4fb3875a33444f7928f06fa1fac7d9578f8586291abc6c851006909ae452826a95170d0c545578b96ee19545c4578980161552b11d623178950de4529436af0f31444529782af0b0a24b8d5783806200cc427843f12095e06161837eaeff10ec48054cbaaa65794a6596230fea4a3c59d93c516815dcebbb9772aefb059c3ab577b86d2122abbcc4371f76003a9a0c8a526815dd654c8cd12eea5ddeaab88c8aeeb2a64668977395ce304458f4d078bea1ac4a7b862285370384683829aac8f1dc42a896469d23225407a8e9124f95dc64498306aedf10bc38c890494cf1804533576d8122003a9f5c8f727d61adabb5c07925d1296e0318a5aaed304a40ac5767ab2227dabb2c88b1f795d8e61888d8aec3087493e575f84f6061c0ed575d81ea003a974c5f525d15d6e37388e8aeb301e44cc5757968a0d0457b49f187fe0e9c15e89f09e9b03b47a69396aeab1a341b1807702ca3d5aba8d75111b55d4e16783d71a925d46a91807718355d3e1fb925cae9b2994a16574b973e19645c041f7839a07daba4c3371bad5d1e1128190ae8b047408f83069df7224c77d9434ae873a9c46a5741807e01a2b9fc92511ba12340b18d12ae7b1a1c932573b901e5beab9cc1b9030a0604b7c573793a638bab1bc2db2c6d5cd600082c902e20df41c183fd01c15cce7a09708ae630b6c1d0572f84fa0e72b96c2bd14495cae447864c8e970a9c426874a9bef1abc6fb86b2ae53017c6f85727842a0e6ab92c8d9257a23546898ea7023652ac4fb5723a82210842444e0d9c1a0b7444d57218bea187222fc3a72a6a117c0aa80e0ae3f035ca9a571d914e0d4442cd2e510b2003ab8dc3a70682116ab8ccb25057a2bba972c2d725c95c5e5738df515d15c5616a841f2e275044b7056e7ae1e5b9ab88c6d1100a231ab7bc8112ded5c3e40383b511915c3659c866116755c2e66892d0ae131dccb4697090069516e006877128b55c264269594ae0f068c10d8258ae0b0da40b4848cae071dc42a88a64ae0304cc4bb56ff965a26dc5a256fd81da5b0408f8756adf7152492b56f9a72e15243f35397859e4e5c01256f787a60aac10e81af04b128be7b988d88e8328bc3a056f581ea0b7461e8cdb07465bce38a822300693eee3b982db1f755bc692b8f030a925042b77caaf0476475620391d48e8330242df81530e815a763b885512d395bb64538ef0add70b3c92996e0add33dcc46d56e7a12a4112b72c96d2dc71d0c51685beadc30e741cd80ed2575562e1a482cd114e13d427990bf10b2562a533c77114cd4aee10e8024a51b2a8c4ab8a9919a20f0495d88ca85270a4c94652ad878a4ab2975c24725d5475695791d4adbf1b5c8a788caadbb24bcb6dc1691b415b662e886730ea15b5e15d8a46ad3329dcb4c8c609bab2bdc5a28dd517555b56011943c989f313c6e756d3a0a2094c409876b035a3dcc2a493b4abfb57f457356d19662305458b56cf80621c1425856c98dae1b544b04bf98c9e2fe45eb556b80ee0c325fcc5f517f1467e8cf96c903a6) (ReplayFast.packedGroup 6 0xfdc8e281fb177a581c5dc96ff237e53c2c0fd7bd1d52155491293229d1f082444f8679116e5c04488982f2e0208242fd889f0c8e020450d836f2a5a4df45f595e5163e3a3c58157c1a4a206cc10081fd0546076ab80cd6b04113e5699681fe841308248b58f94a64715d43c84f95977a2e0417682091f2a5f045b78361303e5c044509323287a606c5cf543d859a20dcabe876b30563d1c300949f09ba50f2c0dc8bd0c9e177c3668de9252a2af455d875d1476289c6688e0730355c06596981f05da2dbc2ef8b9f16265c041618d870eba3ff2c1bc1b32bb1377e2f58ddeb0571dac7405251835a4942c0fc2091f2a0d8453c8bbeaf8308247ca836114f2607a7cacbbd15ee08247ca8d55125a245437e88a126460d5445e864f177e2cb4b038b9f1772536c5ad85bb22293e56104916b1f2947661b591d8a8371a2c6db4f9585da1ddca0d8f94ae0319442ef86cd0dce4a5481c53818d224e027caceb31f29506e10492ef913a24549774f95965a2dbcb038b9f17022efc58986e7201e361a73cc92b275a0abc28e888488b31a4497a420984122ef2115c68f2fad08261049559165a2d141768209283608ac8a498030ed611645df8f9516262ee456c82c325fe280c5008fb3192639e222cc76b06ca11649e7868b1126326a8a4c9291adf1a3c6b7422b913a452448988ff19ca0a14b80822b087d506e104941b2ab322843478e4ea8375564be0820905da60ac5968b452aae1dac7598af7177e2c4c85083b10666506c11d868f06de02044ea8e2f05e2064c02f8793019e059482358338d1e4bc2c15cb2d168a5564be09803977e2edc5dc957d0fde4ddabe0d55904120bb444e8913117222dc345970106b236dab80c913113a22dc345914911fe0a14c00843f0ed65f043c887932a765c02aacc20905da24a4803955883971dac40587910f2654ec0e5555995265562bebc36f1181556622f888f11223f5c78a94b912521a3c460836f002a03340b293e5905a1e44a9d86ae9faf2244358445f92524432104c209177911663b5982a84130bb434a8b2d16de581c5cf8b45170219442ef98172fe65bfc44e84b7155e2acc55a8a3b14c6255c6f8805f2fae2d6cc198bb91c3a16ec37286e904120d9cc018459059a60dc183889507e2046c358445996260b0c97f8a2715b21d745f94209973e2d145c086512dfe2acc5318745155e28ec6f8805f156a255c55489ed15622a14bf984b70bbe2cb457b82bd21b260e41ad983b0f2208243f5845108b2556422f93e51fad60ee44a88970eda1dbc007808f065201741fb971eb0732cb457b82bd173e2d14b7f8aaf1702177c3288b13144e0cccc1c5833ac0e2dbc5cf96ff1552605c44e8b810bbe194459682ed122260cc45c8af72e5a0cc4c1cc75d04115f5eb0396ff156a255cc0b889d21fa2ee472e8b45165a3c1c991836f2fae2c4ac1bd5670c061804bdc8c66b06b24448035833913a24445205831835a319ac15c1b32516319ac12d53b304756c4b80d2010fcd3a5649b8f169cbb0d9c78342098412397474a9600acef226c0c18792abd30dbc78350fd8d223a6a115c911203a227462e88511afa37cc0ec8cc5112a22643018601001e06b4634822b032133160a286b085db0bb45de4a938d163312176c2ed21fa333c5968a93175534562fd889f0cea191c9ba891326612a4e87e82ed0c4e2a4c395869517722d143fe928f1552324c4f68d151226286c5df90a117725afcbc0911919fa5c02a0dc2c3066660aa87ecbab05da2a4c87e9333207b24b4345903ca1fb2eac5968a9326662a4c176868b17722d1487e87fd251e2ad44ab868b16264bfc56c836f118222f47b4c8910d5e1ac41f794b90d16004c785874f0a55387e1f785210956167c27f4dad89ca16b42904d15913e19d445b4a9385da2a4c5d5868f06de36b4662c9290ba21d42549c2ed12523da2015ccbb00560dfa53cc89d19890bb65de8a9306ce2eac5cf82ed113a22f453c867d0d222dbc3668bb917023a645ad4a9394f234541988b2d17722eac57b8a9306de2b6268ac2ed113a3454bfc889d1c3d4e163488b5a9a2b29e4176889d17722eac5c0980d1e0e2d6a53cc2ed113a244480e9387270a2ef41768911113a22e41b382ed1222407444e938718ba214474d8c61117220dc6be94d714f2532a630c5fb0cf200d40a281492cee1ada53cc35b155e3acc21f8a79144e051429685dd0d6d29e65578ab1144e29e468a85df16fe31845c14d1596da31845b842ed9a2a506c17698169a2b34545cf541b86c20daca7c4d159a2a2ef45b78bab2c0e2ee43fe941b155e28ec5228aa919262acc53195e915ee2cb415e8d6b30132efc5c094db0ca2177c9af862d215e3f02af4cbb92bd2227c45e867926a157a65df98092bd1345668a982530460bb62fd889f06622ef45df960721425bfc6688a1b0cfa0d9c75982ed162560be1b794f4b05b289c11d582b847660a64f09360b04f14cc11d58259ad6608e68a9817ac0e605ac10cdf51d762aea68ac36d173e345449588c10c9e607c5968bbd16de2efc5d5960715ee53e45c094db057a177c157877f21ca2aec41b8de89a2b24ac68a581f925632041b0889111821ac4357981d18de15242ba85710a8221ec442827910bd6076bb880bb29ee0514243581b917a193c6265819913e35b4a7c867d25e1)) (q (ReplayFast.packedGroup 6 0x4c345dc50858e2e1c6401a8e0b122a615c5dc8b8116de2cb45cf985b30be2ef46d98baa9c172e045b785df165a1b6c5a28e0b30422efa705cb810e321c5c01a825b113a2cb45a28b6f0bbe2e7c36d97ef177a61744848bb9202e3adc5ad8ad9067e486c15e85df0ca25cb470597dd14ba274427483fd210a409c614585f8f3e2b643ce8f1716b561765de889d1d1e613c87e8ec0a67710b499d585b8bbe5fbac2cd25f17d5615e44e842d30ab24444288900b0a71a440098fc30e4e052c0a08f0aa0830ccc71782f1032e4102c28c76b10165402c27c91d1d6d6136005800d05bd612e2bc85d6b09308245dd5847855206c499758459b6a2f72c21cabb1ccd61063468750b07f135c012583d8d1a17447ad583b87fa54d2c1cc0650d9e184ac17d55f17b960a6032861292c721144b15245a0a64912be7c6592f9d553e409954ea63f002498f58258e560012a44c14d29113de61ef8f7898570b6c61554318bc250c299fc8a3267d4e9616c93a4b03f248c6af4a4d924e29320f4c59303d1164632c85909e9b3d34012564991be5922c0ec35f30395bf600f96fc9fb30cec7ec53d3914a4f4a60ec1b31839127e46f849ea63f0b6498f56578842595ab42c2cf2d095a5e16d9696aa2f050ca8b5405844a5012a44c02f2911192e167864aa6db1f649b64f79803e3de2615c2251855486e367921a8b7319442dc4ccd859e333200bc2e1002d1d2e3a6874aacb31084b2c4c0fa476303aaa4c14d2a91588616b9620aa170b6ca854d8d869a36326fdc6b91bf560663898daaa6c30aec9b04efb91323beac08c6832eb160062f9973caef32154bbc57c38e1e5f0ab4ec6012d39565e15e9596ab4319acad05545aa8a30f2a0ec2d128394f5645193d4a8431c3ca10543b914650eaa38c8a328e1393612b8e4ca7cf17e49f354b1911e52c29cac5f3272947a645291e8a95f0d44a5754938c4e524aa41c70929054f6e45393daaff317d435a53a5914e4e927d0c7731f4159d61b99674af472464bd157d98ede5f62be4c7032f912fb61708becab7f2254adf551d86925472a20c2d1288150964509424a75300cc9d45209894a4822bf7c2bd0d9a436c725532f86d24cbabe7c3fd02a63412bc3c0650d9e4552b46c8a525ca073c21d9452a6371ba468ac1530e7d145e4859787114a4e348e8431f90165a32121c03b2b9908261048d1504865f3c28b889f063e4c6cbfc431f8412345412197cf0a2e227cbfc85fb113e5f3c33c8647117a1abc9a6831f07de02c484e431f913e1dac40987931dee015418f818305bd5f3e9d7891f3022236446a8c6d1da6306c448811b023e22dc35987570d16153c2ea45178412090c68a85172e024d4abd7cb5b0f3a2eaab80c76b10261e4470fd8250f25145e1218d150412145c6fb83671c3d145e28b8209048634546d89532ada70e9c7174df78ed6204cb6987929b630dbc34888bd111e22446d888130f221e4c26b97ce9b630dbc70f42438a2e08246d8891f3032082468a8df711420d6c45e869104864d4c16692512f5e06cc8f9808f001e48943008e808487345428b8db10412248448f8df706b6228445e8691177e55f457b8b2d16de2d145c082bd17d6399c12185df1576035cbea97010d61090e1ff8e67048654d2b80c6030c025c040d3800e9bef145c1048db1123e248468a8df706ce2efcabe8b2d16de2e7c5a28b8117724284a6d8bb716263b9432885df05862af455d8ac1148a27bc53190d10c5a16e490b8087010a5f54928923b0d62035c1bf83850752083c1088965185213ac4a257d5a9ae291abd7d7010d5e54ec3ca8799112e209c9275701912a18046334e1f8d2222f444886af269a387a6fbcb2d1a2a145c6d8820912422efcabe8df72cea3b943bb8abd157627544f089ef168a2bdc58983a7002e486471795ed84623e2a7a4c8d31e923dcaaefc4b30ee953c62ba882ea6ef167c2944df7aafa535c7598ee5157a289c9bb8b6e9b630824a78981111b2235412b8db11da637dc1f554f18a2e34541048c6d112222e4a788dbb06de54caa78c20918da224445c88d511b2095c68a882f06da0d9c76953778bbe2e0268ac2091a2a4dd648e92bc9d1f247434b4d15841236d448e88d518da236468988231122180408d88b90d6612c41b797d50066165ca314c61910a3d742e9451784122424803820912123a7480e82850a2e4ebc21f81452bbd145e104889d1212145c45c836d300122d6178972d13a1145e1048db5301e5e4c44e8909117231b42ee869706de2cb457b94d72e5a2744b0542ed931e0382104c2ed0412227c2fd85170cea345466788b7117a191c4948331010222d41a78c610ed65fbc77d889a98c32efcabe8b2d1dca2af44f089e5162522d61048a1b041217ec44f85170cea191c04082ed116e24a445e8ccf1a2a4dd445a876b2fde226c02a82df03061e5428997ae916b3acc1b78bbf2a7257bcaf688b50fde2c7c5738cc9160522d6abe8b451dca2bdc9bb8abd305255a228bc2092e02145c1b0836b29f2227c48a88b71d1e227c73297df203a4cfc42a8c608a2f145c1b397008a2f5c04104889f0a2e53c445a97eaa9e335ec1044e8f913e399480e938710a2318228bc2090bf6227c1768679116e191c32184f509e63a3c49b86af303e1dac44d8055001e060c0c487950f26145c40b87d1120e) (ReplayFast.packedGroup 6 0x54c3a185bb30c13f7632885df0c5a25c47ee8a171d9e386cc3a587789d261827eec6510bbe18b490d8c29242a25c43f98989142e21ac7ee85bb0c2a61d654684ecb0e71dac4098d670fc6089491d58718dce1b343288dc9155e2aa45598a3b148a324c53190d921a235d498d8ea2b0df33c4114586d9e2e2d92c35c0130b6e14ac2cc8dbf0bad469615d8e2f032646943ca5869811e4892c06c0ed07454d4638c8db18872240a468c90928111d065d58b8116de1d049a888d1301a40843ce8b9f177e2d6cc348abd261a36c45db586996b61b9c32885df148a4344316808109ca004c1b78691266a002ca77580d8e822ee26d8d8531b614d465d588d10e822ee4810935112123c5a468caf70e822344c0658679b9235fc6f448d191a22ef2c32c0350872296a468c8d11755618ea8d985daa12296cc22c0351c9f611416e80f52331296e079962930b923463a08b6f113a2e045cf8b452c0e2ee432883bd0ffa23445578a3b13aa4c746f884c114b62d6c71786911c9e2c4ac2ec02f0e325e84b3ec5512cf9611642a82232ef21dc42a887e8aa37153c4298c632a35603649b8bab17022ee4c068b5b1e2e40823a0c8ab19be1d049ebc91d24694d0e45082d506524d0c197474195ee2ef45c08b6f27ae2efc5d585df10c22e7c5a296070ca237245578aa914762a3c6498cef263a436469484c1080e1d02c16c8e711c60fdcb22c8371f75541e15d8405066660b294dc77125354f5e4558cdf12872274b228911270e4f5ca8347418dce194436685df1b922abc5598a3b14c63fbc98e89430e81606eb4c8abab02f1544112800eb0072d9c5b58b3b16ee2c245bc8d771afe3722a83c9112c8a4daea83901c937745ac4dd8b2c9a4722841a7903e9377082438186db15ee348cc0b8b45177e2ef41ff936b11ce1fac561895722922ee4c01876b0f2606cc56c89bb25fe2c4ac0bc91f1b7540fe34588bc9a472bdc10487030db62dbc5c08b45177e177c6918bbd123e602c9198b1329ae400a691cb6f175608243818bbf1702177c38286db26d24dac36a86d70fd61ff43fa880712c22ee45db89292e12591c0078d23006e44d481f580b923e349abf9d09915d5337e66f8bbaa0070b0c80152938d9a3274668929326395f9e48197e711fd4ef640e93bd11b55e3e0d98fd5a4a2362e10081fd04ea076a4e3c76b138d337e89182090db6337c7ea875d110e2224c2d8af706c22e7c5b78b812c0a2ef43288a79177e4c6464e8cd10efe4c749688d8b17554c665218abb21a240e494f88e69fab082436d8b9f16de2e045968af70bbe350c5de8fd5177e40fc37e9319301540fe5968b13207e40e27eacb81113a1c5c38c8915006a3f54c2b842d16262ee448082c310aa4d7ca1ec7ef176d4c6698c88a106c250f4c0d54c78a3a1e42a34c36114f13f5648a889d08564b1ca34803499bf082436d91230d2a5e3c4438b9f16de2e045968b4515ee1944a638bb91faa3e145df8ed11bea2af455d8ac11586278452289ef14c6255c868862d0b72485c040849d19be2c4c04297f31756611456c93f114da25141d48964afe71d8c89a894512c2264c1d490ed1dcd3f5657b86db0e2e1c6401a825b30ba2e7c3288b452c0a2ef4b7f8aaf156628ec5228a631be2273c90b931b0e7a00e42d98fd4a98f2e045b78b9f0ca22d1459682090db62184c079605177a605c4db889d0e2e1c6448894c72fe62abc5598ab51be62c4c51d8a4514c6255c56c83f91be218b439e8339052614142b293c78b064f1ac2ec909246636eca6b578f84121b6c8918b9f16de2e045968b4515ee177cc2e8f85177e3b446fa8abd15762914868808119be5e3c589585d96de2e7c5a28b2d04121b6cc2e5861a1322d6ac2ec89d17022bdc80c8bbd12122902c2ac0a91179612655e8a4521a161161b282091f0a06cc92881db03f2481c15a830504a2225c67158218876513a703cc9d19a2291c7038c4ca033194436685df136e2abc5598a3b148a289c531931d1be22a3416582c9242e4062a63c035113a10ecc2a5475a51e531c463546985062402891c02b1775327eaaf984482f70d5ca3a402bb09205ec8918b2d22d61c0c38082e10056247c46c88d504ae3b4c1f5811f193e2efc1d8868f1e2e51a2015c8890e061c04382872b0db61a540158035177e2d145de825b21424da49b588e70daa1b5c55d8cd113de32ecb638969138215ba891d84902f61c0c36d8b6f17022cb45df85df1d762aec8b590aa9c174c9c45b4d958d16346a4edc9290ba23652015c2bd16762de45bb83a726d20ffc9b58df50ada2aec66889ef005505eec2486db0d2a276c4438889173e2dbc5c08b2d0ca26084c2d8b45074e382c5df90a11bea486c55e8abb148a27bc868862d06fe0df424e81ed21da05ec4ba4e0b913a24247058bb91d6e405c8918ad8b0432e045b78b9f0ca22cb444386db05c258145de982125de53e488a8e4b30a62abc5ad8a3b148a4c74281862cb0432ef4b028b9f0ca22cb44438b451b922abc88a98211476291431685831f81616e6d993af29ad608644382e10ca21b34b009115155e28ec5228ff70c5942164418ec910f9382e4888c9f9d1e4af4a6b49dbb0921b6c5cf8b6f17022cb432885df057a382c8428bbf1d76289c5148a5f15762abc64f9839304258144ed8bbcb0434ebc6da97dd976e))) (q (q (ReplayFast.packedGroup 6 0x2eaa52dcb6f173e22ac66f81c7149e3f7452d8c7b175619442ef889d177a3a5c26092cb16b53336163894498f70f5c48488d894b7293c7ee81c7199a3f7452d81c71156337c1eb8c7b149e2eac00682cf1a924c0c0d48181272e53c492e857b0af253ec223803309fe40149994c7b94b6071c4558cdf07ae0b3c1a788a1060a0c1c0bf985518f5296e5278fdd038e296c666c7ed173e24dc5b78ce5177a1b344638aa919262efc37396be94b73f744558cdf038e0b3c1eb94bf149e3f7452d87751156337c0e383d7059e53740d7969b30a64d4a52dc8ab19be071c1eb8a4f059e296c30180f524fa226cb428ccd048e235c458830494b722ac66f81c707ae293c7ee82cf14b652fe98181b904aa3522621c6e7177d296e4558cdf07ae0b3ca6e81af242a5a146a4857b0aea03cc91d86af310e003a527c8ab19be071c5278c431286296a621c2cf0ee60894ba994bf109600d407983a12e76494a52dc1c71156337c1678a5b111e6204c418f8518856226158887eb10703d444a8e91311a1ada621c8ab19be071c1678a5b111e6204aa288ab19be071c1678a5b111e620407a8895188530e62ef8c3894b722ac66f81c7149e5d4c1678a5b0c0603d46219544af2303d430182cf188701b46214a5b9156337c0e38a4f2ea60b3cc419881001e224452d5761874a38eaba9c84d044652fa52dc551038e293c4558cdf1fbe00d4223979100425baa527ca4f1156618c66f4a4f9156337c0e38a4f111e22543b8877314b65ce61eb97392ec2003ab9ccd4910323d32527cfdd1156337c0e382cf2ea60894c4489372e725a840c88a4f19ca076414082831a89293e5b787eb1156337c16794dd06ca0e94184805f173e293c5de57399156337c0e38fdd2ea6622449b8225034a06a46729739272e15d46318f87140a1acc44880f323363c0c17e88b8b113089416783d724ba50741d080ed18364c0cab69738aea722ac66f81c7059e5d4cc45930324a60f4c2a49889001e180c07a8c570d6e472cb0a588b9156337c167988b03724bac12a82532ada0e6ac45c8ab19be0b3c0d79889001e180c07a8c573116472c39396151e8a62362a4925298af315c41a588b8c062812c44c5510c02621441a857b25163f7cc43cf990e4d621630085512c195d4e16783d726060b3cba981b904aa55b479f5883914242e4c40d29b001d61f638c97a0b0f3207c7744fddb0f261f47ee8b6eb0fb071c912836700da525a7eed8790ede22544558cdf038e3f7437288d1244a61f45cf587f8eda003ac3ec651036a22ac66f82cf01ea30f4b4286db074a0c0c02e8081139e290c6688bbd2c0e232ac3cc8ab19be071c7ee889d059e61de44d923b035a61dac3ac02130e961de3c987950af659cac3ac01f10611b9644e86e4a4e31dac16781ad2e8d480e00f9202a42b494c01280ed2d093f765b78bbf1fba22ac66f81c730e2207c1b3925124e2234490a875d111e22f43278b9f0bbe2c4c5a28bbd2c0e35dcc34ce07157548563c88573242949c64558cdf069e4944938876d11420b3cc3a81b330d247cac3ac34f24a25574c39c06d001d49c64509577217248e27eecfdd1156337c0e388d1234b2ef45df8b6f173e55f45dc8de90d9a2aec9388bb69fbb22ac66f81c7059e1dac7ee91a5138e202c89e8793035a61ccb75925327da111c7a297a0b0e7152490ac4d12c8146960e388ab19be0b3c8d292151122619cc38c36727d5619e3b588150a925832badc365279d4fae167925324aa0c1c0da80770049485691d8d66a34b1dac16781ad044a5a8440b918f902a4e5a7eec76b069e228485c929b24a2003a52dc93714812346468874114b60f5c6a48cd9104e20a4076939719d2333410f8447029a00c42584a5b8e820f5c1a792511a9233640768ccc8e83204c6a441c7838e2e0225fd09916a5071e3a088ab19be2dbc2ef8b9f168a2bdc32881c7113a23445de9607077a1b945db88cb155e2acc51d89d514c6436498d8943177212fc41b883d1076302452d8b13057638bc513909302e6250252dd099286e2d6c36d8e1a897f22ac66f874116de2bdc0e388d1177a2e7cb038b45077a232c5578a3b263a12dc4ea85df097e469458946e58ed6393c2758439006a1c5c42997b70a9e23fc3f48c6324764faa25fc861168a2bdc4688bbd077a2e7cb03889d0ca2177c21a84eb176e3a5cb1587ef15622acc5278a8514c6019484c8b5b263638742dd84bf0dca485443544eb9c9e472452d8034838f2e7c3288b450bbe22ac66f8bbf038e13ac5de96071b922aa46498cef1a5209bcc3844eb906e3a3cabe876b102613ac3f041c7977e2e7c0e38bbd2c0e619a0e3cbbf1d1e2ee40e38b1322123f7416a88570ed6204c94d90b92c2e13ae2a4940c838f1b9c90d86510bbe5d6c20282bb06662af455f8ac1158628ec4ea89e1148a2a145318957231e486418b862d0b7246bc042896509d6071c14889450e76124476744eb92ca18b46148fb909d63b5c39e89450e76115c0bb4fdd8dce486c32885df0eee2c4c88482d530e62edc9868abd157e2b045618a3b148a2a14531895721a218b42dc808130ee61d490a8fdd04b6101cc3c8ecf21b2386c8078a8d30f70afc811587985aa1cec1989879065248ec21995770eda5514007473b88b611841d2873b1af2236ac3cc331067e0cac0e78ad8b0eb) (ReplayFast.packedGroup 6 0x5d869eb8679113e17ecb7a87110e2a5d8498a800f0eda614e266905ea62b1dbc98a57618bf60b7407a8091006a0174035882d2e5e5a049398ea90f315cbeb9783a0adeb191c321809109e659669129315001d4a9e0e3973b0cf2227c468980f25964f5c2fd965921ae614c36d87110e2a61540078bbf2dea0fdc5de92a72ec21b34b2e88e716762b3c8ca8aecb0ab1dc42a89661109a4672bb0d6f5006a0fdc11188e72ec249f2c29c5fb2696191cb4e976cb01f286c0e35809910a21ec13c82b0aec762343f2573b838e35b45df8b4516de2e7c46893d7038e286c5de86cd2e761b6cbb196beaf2348943c852a796822c3c56a92a715e55d8e55d8cd12ea7372457b573bb00e071ab9cc7f515f14f16b3793c52e722d0a86bc2db21ad06ee0dd8d8aae73231c6e4966f0fea2bd2b78c01d14221312b2cc89f138e359c266924cac7f14a429385770bad2346468963f2596071c44f8e5d2a6558fe9658db6ac430d94bc754bf967630cc576534997d62c7a681cdc3038d23460e3867d11a224dc68181c69baf0b54218934891a323449658ce49af70ccc19c8ac499b7236c2be940a98670ccc6eb48d19866071c4688cdb0cfa071a66dc89f0eda17ec3b7800f01ea336c3888897012252c402e8e21017a49cc754934d2139336e2fd97bd0c8d23460e3867d038e30cc96588d10bf6227c44d82db05ba35ec38885fb113e226c16e82db001e234466d8cd901da1ad4754905e9d231514a054d7b913e17ec00786430946417a66dc79111b61344a054c33838e227c2fd8c33059e3e0c6b3889b25365ce400796f501ea620c66d87152d5600d48cd822324fa494c1e9854918ae1f92619cb6f038e35ec5cf86cd18661dc43b9800f2dea03d466d96ab177e30f407a8cdb0db61c54b9d8035074a088c93e4c33986635ec46181c7113e5964748800f0bf64c527b7c25303793a460e38e910cf235ec5cf889f0bf6621427987eb0c86286ca5f4e91838e19f46198f6f1af6230c49b8b9f038e227c46097532de23a443f5963f2fd61c4438a962104aa06f2ba9cd7b173e62143f5835b297e4a2ab2cc5fb2dea03d466d965918795cee71d96beae1709e40ff56f384ae0fd2b78c5fb001e5bd407a8cdb09f2190cb2cc715006a088ca80927d04ae315a7b7cd7b11863dbab1fd807297f1b6c5df92d126032aa47f7cc932d7d3a4611285fb24ae1f8c2a78fad10ba0a14b1f86429b1f025c6c74d7b838e35ec5de4a1b85aa286c1ad85f10e225aaa6bdcd7b112e4c0407a8fef19b60e84b798e90a6031dcc3b8800e9af7227c2fd889b1af64932965ce03038d4206bb188d49fdf502c2a492729c070dbc6b54d7b8aa2591c7018c1a986730cc49b8d7b038d3dbe49b81c71c2f227c75b4db38ed658349f686b498674014409940c838f071c5c04a4f89a21e424a1ce1711c91b964f988ca838f071c4558cdf0dca36cc4a182cf1ee20f2c527842525964bac1cd4a4f9286071c1b088ab19be0b3c1e5830700be36cc6da892b16de2e7c5df8bbd2c0e536c3288df1186632741fb8a5f2102121a51fcf6f25d5250e6d988ab19be250c37281c71b6636d422588ab19be0dcc98094d716de2e7c57b8bab177e2edc5de87f526be0ae415d8b132212293c1b6841f147d293e32885df21a2293c5218c9d1fdd4c0637281c71b6636d443087b326022dbc5cf8af717562efc5de96071626177c32882bb0efe277c5218a5f157643448578de91e6234a41888f339e66371a980c6fd038d36ce6d981c706c222ac66f82cf07960c1c02f86e51a8646965b78b9f0ca22eac5dc8bbd2c0e1ff49808df09b67071c9778db3234a071c4558cdf266724847b14db39156337cc3186e5038e4ebc5cf8b6f177a22ac66f8db30d9a177c3288af717562ee458982bb0ffa1dfc9688a4314be2aec5578a3b30113f7615d900e9b672e7c2258373061e228420f82d506aa34b4b8980810ab22efc527c6cd0ca21b9c8688a43148a33445308abd1dba4b44465873f1bd234a41e391c704de1062372c1c71156337c3728f71079606b40da8db3190224ac4479659149e5a1490a80f5103e1e44268800e949f06b418f89c71016293c0079791006936ce0e386e506c229e40e38db31156337c3728f71036a469416790052d2930ce36686e711ce30cc6f84e798a9e395691d86b48dcb071c97781c70dca36cc72a8b6f173e177c37e87770ca22ef43668af7177e2edca6d8b130576403c6f48edb108621144b18971155e28ec513909321b2449272ac76b063e271c4058e5508b2072a72ac92b055e39e482d88848dcb071c97786e5038e36cc8d246e59156337c3728b6f038e22ac66f9005282236cc7ee876b0eee2e7c57b8bb9177e2c4c5de960729b60aec807982d2a060db41fb96e111260b74783800f16b6395470e87eb2e16297a802d00526654fb60769046a66748ecc33529f86da3c1a802c8152df539562a88e551f0e1f827eec76b1142107c16a8355253642e4193800f1e1e5bc41e79046838f071c5c04a5b83665372527c4d127da5baa0e3cb6f14b622ac66f89431fba071c52d980f149e4a7c0e38a5b301e293c2ef8fdd29ae0d3c5cf8bbf177a581c3289004a59722744888df2a53f2d145d58bbf176e2c4c5de960729b61fd49bd50059c0e290c55d90d1253e34a252dca5b1fba33965dc8c7ba042)) (q (ReplayFast.packedGroup 6 0xe6a0e5c1cb27ca3b02981c2cf07364bac98155df874a55e647395699afe2322a8cc893111e088c6a2540584aa59ca987cb7f16862bd42ef9506a1df03cc61e961f2d9e1ac4c0b88950fc5349e1588245049e0e6a27dd2472d261ac20e5d3e5038e43bc38287011a4e13ec494868f1ade22dc0e5888f112200d4987919b04ee34d443e882d01da1ad4a9d8555001a417a987c893111e4feca0280ed18d25a0498754059126224444783a3043e1ad4a9d905ea7cb071c78e84faa1df071c87784faa48f30f410f82152d36003a877c9290d1e22dc44788911fae03b49f24f1d925208aa693c4fb038e26ee4948d2689f7071c45584fb005700ac4dd45c38ed631bc1ee8549102a4ed227dc1c722d6071c27d870109fa1c1436d85c321de3c745df9247006a1fb45de96492a3255e455e82cf074a29bcb9780f50d521aac98181932fee223ca02800f034a36daa02d4d7096a12dc3c38baaa48f071c48f868f2fae36da78ed0ef0b86071c27d87050e021b6c6d980350446596c5df9405059e0d9cab4888f1e3a494c9cb925504aa491a78ec2cf00461524b7c87e90fd6466c78e9578aad313ec36d85c321de071c6d9965b177e5fdca02d6bf1576334457b8b451756304c5dc50ef8b86071c27d87050e021b6c45090ef177e501401a96ab0fda596ca8c944f1b6d5016c0581c6a1df0b5445081c709f61c0494d96ab21de3a143b996409b67247c84045c389f61b6c0e3877726fa50144478893114236cc5df9855177a5afc2e19519157a2b0cab4856d273623144ea89e112ae603c202919524320ccc717816f08ba4a040d0810d28bd36cea0288a11126224444781c726fa13ec38286db1b6654ec355967d088e5404b9787eb074a2efcabcd6bf157633444648bbcaa3355e4b1e5405838e1a3c9f6d2f11b6d4df648f9408a1df071c27d870105aa55dc85c929b0d524df227dc1c722d613ea616d53b18574cc461687908f8b0db40b4868f019d1ab69458c3d2c2e4fb435944fb838e4a9c87784fb112222843568c2b0fda535ca8c957d2c5e5af455d8a770d5e14b43e28bb69857224c448888f187a1abcae98a052d6a00d4615969104a65a82356cc3d038e4a9c87784fb111e224444988a10d5a1abca0297612bbe2efabb0c00d111e60c2aefd53b177a170cb1798812d7a1facab488c5157a1e5cc0789d5032638bc57b540589f6501400754f5836a59ca2e1c5c32c5e5af2a02c891111e551cbb046ad8d5a111ca80881714091ab68028c3d2dc25bac945800f2c5203b482396810f2513ee87781c7254e13ecb2d934316261ab43f6951929ea3ddc1d2962f3102501491d941d1b6d501616786af2606226c0c295de8d5b596cc03889511321804301800f044a618c8cd84470fd25014356972eb0c7180c30096291f763c0c3568837074a585c3f58bbf11922aa4649962f11c9601e86b979f987a5ad6945800eaaf32aec66896b4a68755640e345c3957633445a29753177913ee9a190ef2f3e2254c03923b09f6111ca8681a71b6d13ee0e3923b0c0213ec44c889510ae5aacc3180ed0d5a55e42e184dd26620092c40d57d2d6e2392c31d2a70d6654ec2a09863003e08640d583a10f2659ccb79586390621e42c03d79f0c0213ec44c8c3d2686215c87781c7254e003cc0380ed0d5a618c1cd8219043e009401a85c32af1618e44a98632d02619eb798792b0c7226444a9855aeb636dac07cb49160a2d1ca7a8f28b00f1acc67883a32a76087c0c08035247e1504418579fa62a551c61e800f0eda5d86998969aa68730f494593432ec203b435690472c2d5d860e393431132401494584dd187a1dac87786b30a9e17549be967d088e5404b979047023e1a3c3a9573ba38e1172b3ec76b07461f643c8537dad564df29a1d28b187a5962877c0f31fae43ba998c79504aa1e42877c1c7254e4cc407993431626596c87794d72a3255f4a7a8f77074a30f4b0f86b12d9e15142ee8899001e0e741d0818107ee4c0c4728abd144e58ce15d8af6a9eb2aa46498d83968a55f46c1534981e64d24b0f544ba6ea03cc61e94fb0d625524c0b8899280a0e82877c1c7278a1a3c09f803129f643bc3a9544985760ccc37253d7830248fa9e2d37501e630f49bed629001d4dd601780312cf94d0e01881c70d1e057c9a192f1002a4dd4bd8814906ce0334a258c3d00fd4dd60e3868f02be03cc0a795e326931d4c2b896cea68700c48029448a66303cc017843301264d0a953c91f11b22354a0585790d1e1d420e3c1c70bf6227c16f871304124a9c33c94eb0c8e13cc9988911269e30f40079315269622f4058852aa597109448152a7838e0b7c3899806a13b008400f8834a03f58cc46342df838e407c8b482dea03f071c16f909d1b6e24ac80f5169913e4a7a789c013265e07fc789817f27ba0e6a84ec2df22d2071a77bc1db03fd340e1528b0383a207fa16fc1c71ada0b7a468d79f17790b7e0e3909d04121c4436d88d1113e340c581891d254e17ec46c88d51da6344c08d86b50aaa002c00684b305be3bda581ce0329ea54b45f5937d26922b2458191951dc54a9e9ba88d0a13b5cec0e38679113e22f41b3980f2e7623440e393d725964a9cbb08bbd173e2efc84e86db2d7e2aec6688b6f0d9a4f1284ec679113e22f42fd934b0c8e190c05884f509e642742e685550d5d) (ReplayFast.packedGroup 6 0xba6537878705d2289a953c21d10221f8a258c4b11edb00847b65057a32a239281acb4f20ae2b8a802cb5316ae2d7c9868b5c9ffb00cc01886012ca61aba7bbcaf505762c427b4d80315d9360e5b68b7f176a533467a4d23943603b466c8791199f236c549c4d72815286e35984b10ae64c8a0e3c4e30a4106f60e3919703791d3e35b80f5072a489444d44af86de3bd21c7d411090d08261ac8dd6837b071c0158ccf038e00ac37f8209113e17ec33a86472ce24a9c1c781bd059e226c2578a1b0e9e2c4c5de8a93177e2eacabe8d8330362eda549c2cf11363e0cc41800e8e9f226cbde9224871f227c33a8c7883973d043f241bd838e00ac37f8209254e227c2fd86750c8e59c40e581bd09ea13cc1c788571c1a003c16d889b031e062c35683f71c063da2356c2db2d4a0e6c1d1824f2d610e3e2fd90d72ed906f60e381bd0055072e2fd86ff0cea227cb7a81bd913e1bfcbf6402b838e22ac01581c722d6071c0e5868b037a24a446085d115261c0493180c31b2906f61c78ce5037a348c356874f0396071c9be8ffd1eee53d44184f77838e072c0de838f1a461ab43a78ffd0fd64df45df8bbd07ee1a2c2ac85cb09ae15d49a4852124e6111c27293430066224427f86af091e1b6c7bb4ffda6ea223c72e4f77ad7a2af455d89e1148a2c4c6689579118e044c81a474f838e36cc7bb874f1ffa501441a4ffd8a92587c939919b088e318c13e800f0ee21fa23a7c2cf0e9e1dcc3b8800f01ea620c3808705006a466c13e97632e5d3dde3b590050e9e205c9cb82230fb2587c223474faa0255b43a796f9088e180cc0b961e8d5b348c1c781bd1ffa4c0c1d283d724a60f4c5898bbd0d5a3ddc5548c931b062efa356cbbd0a9249cc9b187eb177e58bc35688c90db62aa4b4d8c93001e591447253638a9249ccb7d9647001d3ff6691838f037a071c0e5937d1ffa2ef49b18bbea7470b3c92996b910614dd63c98791035a06d426b9214a6c73974448888f038e1a2cc3880210ab2172c26b8c2b0f22148435787eb09ca3e5c36d848f2afa238c55d8cd11192231c0898abd148a2784589903597022dbc5a28ad90bbe0efc9f88637206a25929a1c2cf244a61da7fed0052dd5348e0de81c71a46072a1c7c1c703961a2c6a08ffd071d1d3ea80956d088e1c14502438f837a071c0e5868b1a820e3c3a78bbf0d160d94460891f059e326c447975b105658bcb5e8abb19a23ddc1d294dd1c7a50740d780f5001e485426485cb261f15142be474f838e1a2c64d889127ca574c3a746adac5e55e21c7c68b06ca230448f8bbc837b072c0e3838f07ee4d0c3568ffd261e3da448f88d911aa5a041ec940b071615d40de86b5112a543491d530f838e072c1c793431ffa1ab46d98b1316de2ef45df8b810bbe552c9b1930f15ee2d1460883bd155e27547178bab03362b62987c7eb2a021d749878b450ffa541c57d53638db6111c018885d28951ab69a1838f07ee071c0e5937d26c62ef45df86ad2d7a2aec877ccd12c591ab63b583f70d5a0a1413e95010fd21fac40b90470aa203b493e83a52af2232436d8aaf156a28144ea8957112248ec81f950d15ee2d14198819327451ab6802876b07ee111c0ec80310e0a03cc9ba885d21de1fac40b93a70d5a5b04aa4889111321f641d2903f032223241988193155e2ad44ea895715ee2d149d1ce2f23222c5c14c8ac6a6c7071c0e593431ffa0e3a9a4c705027e4d2293ed72f24fa4e8a877c70521dd3ff6345801306de5ec422380330e9d3da65df87ed2afa2ef44728abb19a223245a283bd26c62bea3a6c2bb1ff90e3e7b4802f00664d0c3a681cb038e53c45b78b130e9e2ef45df962f1702177caa586db071e5a4aaa5cbbd2c5e5afcaa58bab0ffa55e4acecb45077a2bda1c7cc3d071e3c0cb5a438f987a4a2c1c7800f2d421dcc7d28fba8e9f1a2c009822b06de498c3a79266a9e33da401993430e9a071c0e5868b123e236446a90811e2e0f64a05885729e20adc2e5857b2c2e0a1c0eb800d09fe14827b4d3430e9a072c0e3968116de2c4c7b481d9177a2efcb178b810bbe5674b49d4d72d7a2af4aa58a2705764d8aaced3e5006a1c0461e959d05b63c0c11287732d420642acec7012d693da60e3868b04560dbc45e959d1ed15a06ace92a6ac5b2bdcb168bb6aa533b0c607d761181d4f9638293c49a8322846a0474d838e4df40e5868b0e9a5a4c9f280332a525a0400582dd01ea5cbc67883a307ea00842aa9616ad034894bfb82db043e0e6c1d196a101da619aa94c0330ed6088ca9482832d025fdc6a3c2dd1a8d5a06b408f02afef417cbb0c4cd001d54a6111876b1a8a0b74a94568185b65a84a85552984461dac7dd87e92a52417a9f2c68b21324df4b4981d92d0200d480b8701112230f49f295d300695a0684c81d90d16247cb4980350e0230f49f2854f0d594f9691296812fee4f9426684d70f1e5d8400753e58f2a417c52c93e4afef1e443c984cd14b249341cd5681afee1e543c898752d015fde26684d7249a003cb5087932ec358dc41856a194b26034b4056938e0a4f140af93488e9b42640e3868b002608ac1b7967d005e499c3a68c3d014253bab3ed45303b6069c78792070401072e0e388ab039600aab39c5c90e02220c2378756acb7080c1435617843e0e4472a41cb839645ac0e353e585b6)))) (q (q (q (ReplayFast.packedGroup 6 0x30f4483888f112627dc30e80c1017e00d42a085972d5a009410c85d907363dbca7955afad2e2ee2ad4ccd9004a236c1298792a9e30b5476a8c209fb301642fa86af00663aa40178d070bea016435780331d521ac461e80ed1baa391c02c8fd928e75e8c5ee526f914619c4bf54fd99fb25c942fa80590d5e00cc754802f0d625a246838851006610dc0769247120e224c1cd96f307ea3db4150974c9fb3391c7ec893b0bea016435780331d5200bcb448d07086e240c452980316253f6601985f500b21abc75486b11c8e27dc08c804d17ba3364bc840599c8e01645dd41bb914a59c202cc0590e061c6438b81bb0f131e2401a41bb80b2391c0dd97250e261c0c5f485f519ce3e54b0894ab09a6136c38c8717006a1c0c38b85d31fb21fac416878f01d6003c937811b05a20c2a937cbbd2eea22b41988fcf039a0a940fc4fd990a221ec43f88ef0542009407592252cee003a7bacb4517022e7c57b8b2d27de0af41a08d97228a2a6454b8d090ff61fe44e98d711dba252c178897f1ee93e562fa89f72b2201e40378dd5a44a30aa673cbab0f422d6a47ccbe12b5e0bc4b9c41bb9c8e06ec5dd478990a224641539084837706ec67388f911de224c44780590e061c5c82d887b105a03b43c494f099cf016438b8703037623bc47c90850e323b0415280348377016438c87170376246475f8034837717d40dd8ff124e6339c269965899cf01642fa8ce7059e226c9ec926f24da21442bb887f054a3b02673c7190e2e339c21a82d52b523b02673c0591c8e5c94389870317d223f65f088ad153233445de8dd5176d06ee02c85f503764c544fb807900de20b4c3f87908f1303b4090972f27b106ee38185f52d120164b9287190e2e27dc30e947300f2030405f8ce70376174c0128feb05563e542ecc2ab0402095443f41bb80463db40c481bb1d81062616d8035043e54241cd4059afee391c389870317d217d42ec8189177623f4b0884db2956187c06b8059111e224c47788a50f123f649d1d80d16593f66637981c8f132eec5f487891b6e336e1b193ce98e32d147ec8bbc8f132f845968b13115a2a644f78bbd15ee2d141fc8d5880b31c4c72387032fee17d42ec88fd2c2252ac06b84db09a606245dd8be90e321c5c9d1805901d6014c01a889b004a1e343c48cdb085a31c414f8b2d300e0964c0793d33019603e2168bbb17d211dc194980d96262ee4c05cbb72b8b2bdc5de83372b89601e596820304f60cbc7598bb9176e4fbc1c189f5156a3ca45de53ef95ee0ecc5de4cdb8bea1c4c38197f70bb2062472388fd09a652ac9d1961109b62eec5f487190e2e24ec66d53a39f22003cc3a876f2ced336e02c80eb006a226c012878d0f124e8c66d9574a74700d448093ef04f2096466dc3a507da0c241988bbd177250f455548fd9c8e06245dd85d90bea5a244fb861d0176030403c8cdb11de229447e8b13300639ce24395d70915336e2ec85f52fee27dcac8871719b600343b78555113615d47394cdbafee27dc2fa806f00f21764ac8800f0eda30aa629c43b02f506267238bbb2fee1764aaf8cdb2956136c26994a511de17d40c487232dd2003c0758cd88313391c38987032fee1764aaf8cdb09a6529447788f311ee2fa438c87170bea4e8c007803518a659c40c4818d17c22d141438289165a2c4c45683f91546255cb8d8af6a747391c38987032fee1764aaf8cdb2956035c26d94a511e623dc38c871701d600d466c802511b60e94124824f050e4e8c59656978f4e2d6a9d1cbe915ee2d1415e8341115a2a644f7837f07f22c4c0e88db699b717d4b4489f700f201bc91297d28bb35fdc38c87171c8e17645dd8cdb1fe2134c26d94ab24e603b4012800f05b606ac01a821f2a121dbcb4b879307364e8cb794cdb8bb217d4b448cdb114a2c4c47e88ef13ee187406080bb3006122c9ec82a31b6d600e5f08bbd15ee2d1415d83bd294d336ebfb85f5262a27dc389806f00f21c5c27e800f244a30ac25a45d9afee1c0c2ec85f5294a23bc98a8cdb1fe2134cb204cdb93ee01e40378cdb001d5fde7238bdca2533b8489457ed857a0e9c1a094a6afcb1e9c5ac5573aae622b2b66c79d176155ceb6687a12ae55ef647f842d12755ec648697e4ae4b242cb92576399a227bc7488c11290e2c7a748cb352a6a2d3266dccd911b63a4466d4e7f82ba39faba6c5d310fd5c2e5e18bb10fea2f3aad7cbb32a2656bab7dc7a10f462b32b75c6af0aaa1ac40109356ad83055422e56b9ad26499ab5acd732c7d5ace21d8906ace30b5c6295449877a51224f9c3bd23f20aec19989f29c8f17d472390652ce15ac6b408db6ace32274b3896818d124bc28c4c05f2311391eb408e4712222274b5856a18bea5a82b58c68525e23392b50c71710a6153cba686b70ee25d72b49c16b023a187ab40ce4712224d4ab38ce47122236dab22c035265a5c2aab6c5f52ad95506aa0800eac3f003cb0bc06f0c41574602f861ea5531a24954556dab22187aaa5cfaf0fca3ebc93687e8a2671a2489955078d123a6aa7ad60b16593d9e7b39720a9e317d4ae889f6a9bb32146db54cd86d629e2a25cc6720be06dc01184dca80b03cc38c987d0c021ac29f2d74502d54dd67b696b2a6c727846195349888e4c0a9a1c02f001e0b749814e3b9c76238a991cb4d080a2c6a981d86f0745) (ReplayFast.packedGroup 6 0x626ad087170e32062401a80592afe1354a5580eb004a0a849ec84d91fe22144ab6851d1c4a220ab0bcfcf115955fe0c480590bea585a9ecc00b2b425c9402c80f524e60b7421b839d0aaa17342ba957f1ed906260c4905980b23e462fa973c906706d43cc4189a7b25684428846b1fe2016426a84d92e4a062448c82a7085a220c480887d0a3a224c41996bb2ad9147e452843b03a60b5c197418988d652ac02c84cb001e568426c8e470e260624b088f91022e147c6818fec8a3f1a1c7be80cf2416004c1b8418980b21a1cad088510e321c5c38997251c8e10dc0c480ed043e5bcc1fa90590d5a0a840e981cd10fe0dc428f92669a070d5c0098d02ac9f0a94b2757098026498a85cc8a52171585e3439616ad67153c35756a1af7a241ab3dcbed17c22bf2235c46b00b145165de8af7228a2cb2b3bc5c50b3e1d4c05b8522acb306c40fc5653a93a05144834f6b86d23daa91fc1ad247d56ee21b9726a363491c8d855a180b25fdc9f7c5f50e6d4e8e9f78b2ca41b494c0c451bf8ad2158c39e4d0788ee11f4933446b8bea483202ccd0700b246fc42493a308d617d4658919f122e3064945951511fe5f8c44795a12b05341e02c91bf10924e8c683876b10160c7c82d87e30f2621fc13992009a0f016423591bf109217d4a8a846b2746341aad2c42d10aa24129d1c0591c9e4e8cc3255a19016572aac7c8a52d65555e5dc8af7165a56ac5d55515a5161abc358854901ce3d04ac74d078bea560c68353a390a6153c63196a0a7174a2c35884f902863242764cddf148d31c65dc8b2d18e22c4a3c4c81b07b2236a235ce47177611ac38187190e2e1e24ad7446b9c8e11ac5dd48c59f5e137c3f28577274511aea8a8e470e261c0c5f4805916b611ac45687ad0f420cc456c8c1d175511ae8df9725177a016472387130e062fa438b938b08d62cb438c8035173e2d1476495150db61ecc34a8a99152e2a8c6848cd113de27744ab8edd251e1facb84800f006e0b4c4628ad9068a555c58988a50876023c0c55557968a2cb41d6830f07f20b0c7e481c32f0232ec63b837c9d93016438191bf2e4a1c5c424846b2a2a17d43b885512c8e4f6435a87e90fd63b2406b8273110623bc7c082cd2aa72d145de8b2d290a2c4aa8ac0590e0646fc72397250e262fa438c86db08d6554c34a8b4516b62e045cf8af7177a2cb49f795151b2e1fac54c8a971542342476e970913a627bc6b88a63001e373c5f3895f006e08fc4b0898f2e6a24f2aa9d6470fd654565a28b81173e2bdc5de97751b2d4e2e02c87170e3217d4b449845271553ce122887ea74709cc43f538b8bea2d1457b97ed165946fe72390b3ab5e2eea6ead053237e4e2a462c07b2a464beca8a81b309bd21ce5dc8b2d006a31c49a08b1288d71c6438b984483170d34194405980b217d40c586af1f5a11ac45195a088d7391c5dd818b2166246c2fa80590d5e32c423597a31baa4e8c427959f2f365e7468385cf10e6039c217802509120f7446253a3923617d435797e3120a59cc754526f8d0641ba6eac91b084a03cc6ea446b8316016485997c5123617d435797b119625f8493794f329ee193c9d18d070ae656ecacf8ea918de23fc2cb977108d61d5aa6fd5c5177149be48d85f50d5e1094add86830c3942ce7238bbb03165b14a6f85f500b2062c3578cb12166245c93785c91d525f8c428979b0d061d52859c05903165ec45db8bbd2eae42caa79c5f51332584430e54df96b601640c594df0f4e2ee2a6fccb101e617d4357891724de173c2e485552ca610dcb3d526f8d06537a859cb4517722bdcb0c87ef2a21062e723818b17753f6649d97de9f2b2d6c3318b9e9eeb231c5de4f6f855606bc1004dff968a369e5fb8b1294eb16b46ff48f9977a58045578d090bb35d5c4564469976e372c5d5418b80b249bcad78fd90bea016435886af0316176448c8da5297223e4b088ea92b76369c23482af08de005406548f98bea01643589689118a051468348c592325c942fa86b1120a213cbcd8d0713ee187407380c11ce517660c595af1fb217d402c86b10d5e1764b088faf2b3e3aa42b980310b2e231447c95a52a56559c3c6955c91f3223c449920319b6009415880eb10fe1e3c9b248c59c8e062c2ec85f500b21abc7d78ea90b2e15cc252959f2b5e5c945f486b101ae181c47c95a507ee54ac53481bb11365ab493680eb10fe009414482ab1f9e22b454c8aa319a227bc4ab8a752c0223145738ae92aae116a462c9ef2ec63564462845b163d3a465a28af72a6a2cb253ace9115fd23e64528a7511f1079e0f38c7494eb2f844568a9919a258045518957168a2edc5cf8af7165a2c4c7ba872f1ba123e65a68b1b15fe2cd41fc88f88bb3062c02c97970bb123e65d38b89169a3a448598d968bb3391cad797250bea5a240c58f9517d20164357852d13ee017c47c8a7517c23acc4568a9919a2274caa985d92ee529d64528907106e29d247ccb4d15fe5fb459a45d9918a23e20c5d5af0bea016435886af01da17640c54dd59ede24122ecc5f51f5e551cb1d882d1a39062e2fa80590d5e1ac40768c3d1baa56bc2fa968900b21abc7ec86b101e603b461e8f6f0bb20e5401a85410b2e5ab40128ec10556068c44188f10bea27dc30e889b031602fc0fd4f6f909e5e322ecc5f500b21abc35880f301da)) (q (ReplayFast.packedGroup 6 0x1ea45ad8ad9195e36ec0d98f492bb22c4c19d89af22e132be22585df04b600bc019975722e226bc589835700265914ac749af952e277454c833b07f20b0c7628317148e02143b28767128226bc3d481c891fb0b34ac64713977610dc727844b006601545ee871304fe351c38bd22517721e9c6918b5a8e27502421b8033120e223c4488893187a46c41ed88d307b2491cb1d93bf0f2e003c0bf96a5034e0ada2e1c85112165f1a09ac60109561aba02ac7190e2e00d402c81bd0e262e0409a805510aa170c13588a51656393c389805919be10b42258bd704b61b6c2ef8b9f11fa1b3443988ad17ba0cc43bb906b247660ac57b8b2d1c965fbc88a8aaf147629147fb8cf491fb015409a97db1779170e3898b8116560154727871300b2337c09a97db085a2f5c42a86db173e170c48c82a71e4a21f444183f30b5a0cc4abf8aa114c61cf43668bbc8b87112c12d8bbd0d9a21cc4568b1317ba0cc419b876b15ee49449498f470b86290c52f8cf5052a1cf439f80870b060544878848301fe0a7c01248738d9a2a5c5508d091ae2298c76e8cf5052a1cf439f85831fa904d65a28713170201643898bd7026a1b6c38b871900aa393c66f8873165623e421d88a517ae23445de9607155e373451d8a451a122bdc6f88295115a40641a6944f00be0204a1f48f9968a2344477d17f162521ce5eb893b10e504d602a979300aa394c02a8e4f0e26016466f8bd710aa1c6438b8bdd102637dc8639595042e516c46a8af7032648ec00788ef1136414485c82b9074a2f84657405580b206f45dd871317021c4c02c8bd700aa10b436d81351b6a214448c82a71e4a21f444187eb0b5a0fcc19888f911590fce242848b282231bc12b811f07e523e65de8b9f15322a846688a6311921d0c1d29068826b1c4c02c8bd70db656bc595813517722edc3d48b9f177a581456c9277155e2acc51d8a451a12298c6f8829522e21cfc02f80810662476a09ad82f00ab01640de871317021c4c02c88f919be015409a88fd16de301c8b89019968a0cec1a28b131a062b627eac12921e123f6389805911f2337c09a8bd710a2242ca458f7d17c223f44564f7d914a5dfa47ec059026a23e4485948b16de177c34bca9915ee2cb415e86972fa923e65dd87131702016409a9401086e0154389871911fa0b3c7be88f916de40648b883311fd60a947ea80a100263bd47b7820104f6073490a839b00420c0c838501996de2a646688c97977a581423448f99efa1c6438b922530f2480c906921480ab1c4c5c080590db61c4c09a88f92916015466f8b6f19ce301c8b8833124a248ec5cf82e1168a2ef4596901906761d74ab38b12980f2a6466888d080ab2eec3898b81165623e4167843706e6016409a948b05c21c4c5eb88610e321c5c36d8ce7180e45c4198925100aa351c1cd9225001e494c82d881f09a24c3a02ac43704f609cc9858c9700a9301e54c8a971542342464e8cd11ae2298c5db8b9f19ea2ef4366931d1dba232c463873d1be246fc28287fb278e0f1a595c05916dd23e6389805917ae301c66f8b6f1656581447c4b2b826a214438b890b210a0a9413b941323e222945954c0797761c4c5c088fd80b21c4c5b78bd711fa585c8b88fd517c123f638b813511fa301c02c940116de2a648598b9e980f223c6039224a1674a4c5de48fd9776016409a94010e2623f47f58fd583a24ffa47ecbd711f93df6428843701ea351c71e827324a6173443f857524e53b5e2828cf4999f34c498e4c07801610dc07a82dd23e24dd4b974b2b86e2005438980590d261c6438b926702d6045c08e8021287e1ad4bc48f7c942b2cac3d08b2080ab0054349926702d6045c08e811f287e01541ce49a796ea2dc459d8b6d15da2ddc1a087f52a2104d602c81bd026912a659486511649123e14c8ae0826b2eec5ee813517721e9c3d48b5b15b2114c452982088a706cc1b180131fa9015602a8f7c826b2eec5dc87131702016409a8b6f0db62f743bb85df173e2bdc3d48bb7168a5d5c59683a71b2e5f3c15e8a99152e2a8c52389d31ae2255c3b2876719120bc414a8063127a25044d38987034202241fc91ae826b016436d8713216614045ee8bd7086e12a45b78af70f522e045db8b9f168a5d5c56c8d970bbe486c54c8a9f152e2a845518c9d19a2274c54289dd1ae2298c4ab962d19ea0a545de84e5010250244778c07262a04d4a8a848f0b6620ec76b873d0d9605ec589808508a646bc18a873b12c2115c0bb893c88a7113c2298e2f10d6064c3f58ccf0f31123e24784911429301e98a827b1a8e4894007889b099a0b5425a81d7269a4e3a09ac08119ea177c12d93152a2a04d4276848f151a2856007861501ea0b746034135942a28644a6931b026a46bc841551585720aec1978b12a2530a24b2d505996be1e845d746a991b244a446a44a991321aa462c923a88d712a4270418996d637c45be405980b256840c48703122e48ba0c4c5f50312306482c846b2b422124a8a8034aaff5d2c456505980b256842358189251600bc82c53e78512118a9ecc2210fd1482e43b82730fc511aead0805908d6132c38c818920b34f9cbb59733001d391e24480b909093896009920a831301640c485f508d61abc75495a10b8e167c26c8e470d0e14a40098fec8a3b1a1c2db4189a0b206220fdc01303f5) (ReplayFast.packedGroup 6 0x1b4a9340078bb215fc45685df061e01645cf9607168a23445968833068a2abc5548a4314be2b6451d931b22aa37f402f952729ae2eac51287a1097a0b2c1648007128e28644c584ed011218ca765cbd7114a3b2c2ec5151914a3b2e01a843d0315301e258817700b2301a419c05919a2532c64e80551d9637f425b8832a17305dc5de48339e92225491286b10d5e03ac2a0882d106600927a4d5670f2a06b491d4e91959e327e16681b319b6557434bc06d244912c613288a502ee04d402a9437086a0b54481893b109e00d4a0280f30d2e0e8c25883d50302061c0c78c6926160d2c7f5426580b205dc5eb826511f131ae0d98798981f2c8cada8e9084cb09945c0431b81160c6a34bc0f308720e72132c05917ae05dc02a8b2b1dfe099458d8b05161e59746e68ae5059e1a5c9498a99115a336c5f74697987a4892132c05917ae05dc5958b451dfe2ef45cf8bb7067645c436685df194e2a6466888cb255e373446383bf0ff225944be82650eba4a4a132ca99237a019a0bbcc9f177605dc34b82649363474442d426580aa2ee413285168d2f2e0434b89b102ed0b6644b82d705b2303a4d8c05510c204d459689b10f4e1ea45ee8b5b15b231ac57b8ddb9b7606cc7a495d898d72d1402c8b6f10c20d0415e915b0eba0d5c00990b92d1a303a4d8c8a5135f216c01a843d120d1a5e34b817681eb226c07a86b68d2f218409a8055286e216c21a86968e77091c114469790c21e9c3d48bdd16b64c3c56c417782ee2eea07ac0f5244905de5c081770e762c4c59585df17722d14485948b06761a5c8b8473b82ee0996a008bb882ef2edc02c8bd70d2a05dc5c08b6f0bbe2cb45a28b132c120b0c19d915b22e21d943b38a99152e2a8c4d78c9d13de27744ab8027041e21a48a88385010a25d40704177970221840bb82cf07ae2f743d48ad9036653220bbcb4517c2015402c8bd7115a2a7c54b89dd241a2cac5cf8d71153232742ef87771546255c5428a7713a6218409a86950f4e1ea457b8b1316b62b64bc386e9057645fc2bf937513624c3c1fb9219235e05dc148825f04ca1cec1d28dfd18d6376c3e44177915a2a845318a9f150a2a644e98c091bb230a47dc908302ee1fc443584570e894c3e9ba89070b4630f43599225261d26c62bf82bb15b2218402a8837107a241c604897107ee26c490c91af0392420c009816d1bfa48ec25b874f269a167c292517f90b645fc01a53759122223c61e86b1261f54a40768cd8a4b30aec8ad520d90c22f728bfc0f308723f5c483418b859a024c0c5458f92da24f4042858e846308c41be51158f4e1ea456650b3a22a5b345b0505b96c213045d8413580b206f409a4fd5812e324209acbbb00b204d4487cb6f0e2f197c5cf44fb85863f6209ac90f09f6215402c8717026a01547ea502d93de3f6227dc055121e215409a84fb2d42228c5c0490f80b204d438b84fb006601545c0915f20b6243a7ecc3ad28a93a465bb8b2316e22cec58483ad17ee0b0c19d8a99152e4a3455589ef13ba1fe43fd837f205a0c5a487c055006613ec09a8b81114600bcb508fd926724cb4a3e8bb900b21c5c09a8055165a13ec5c08fd911465a8413c8033005e4cb48af8b6f1a462c4cc05879b155e2eac6848c99115a085e19e8ad8826b1c5c02a85c3026a085c5ee4135977200cc01780550e2e42cc09a843b2b1e4cb49d2915f2fbe243c8bf8e91176d45fe4568bdd2eae4894b324e91806600bc02a8717216617ec09a843b2b1e4cb49d286af1d5214b441b97df121e2a6453b89d3165a2d1492c8bab244a59943ca8a2b94562bda09acbb900aa00cc38b90b322be5f7c4878dff0e2e42cc02a97df121e2f745969609152e277454c89ef114617ec0178b4516260b0c19d83170102324409a86b101ae53dc748837f29320e943d4889728ae0c2a8afc8a30bf60164327964d29d6191c27996eaa22b1e6cbf250b389f62e0238bc43700aa1c5c61e80591c9e13ec017803316de2e045cf85fb11463be432f890310a24cb413f893b1772348ca78879b0f4e2abc5898bab16b634249128713115a5264834c33715ed1c5e02a85c31c9e00cc61e871717b91c4e27993c089f72eec31380590e262f5c02a84fb20b641a2835c0132f1d41a602c80550e2613ec5b790690c4e2f5c5cf8b2d17722ef483588550ed6563cb508b131126459c9498af7153222b43d4833120e34f3c56c506b97722f5c01780331a465a5c5578d09115a1ea41988ad920d64cb413c8ef4a0d72ee4ac796a11626223c44993cf301541a602a84fb0c4e01643898bd717ba416e4288fd5af46563c47c4d4786762d0a27dc62700b21c4c5eb80551c9e10dc5958d4710a2241c447889109f63f5280cc82d01da3f5a27dc03309f61abc0768ea918553f5602a88512b1e5e8c7278eff992e394e4778b449a8f2cac2ef871300aa30f4727862700b22f5c5ee922517722ef474b8d232d2e1ea425b8aaf15b2342445683311a8e2d1477f8af7066e2c4c4528dd69a8f2ee422593bb30d5348e5cf8bb9177a49dc5db4caf98d206c401246e98dd2457a5f7c33b17dd1c4e02a85c30e2632bcaaf8b44995f01542e18bdc8e2701543898bdd042e32bc5dc4217805e00cc42a876b10263d1caca821728b6572c91d86b0995f01643138b2b0e26337c5ee80550bbe096c5db8b2d0f4e))) (q (q (ReplayFast.packedGroup 6 0x56ea2a5c0070e062aac1d291b0863f10dc0038703120e224c447802f0066542c007969b2b760854b3641bb82ba5dea07ac21106f9032645287191d7101564288f7c800f01640de8bbb00aa001c06480f520323f5207ac055000e228c2fd90590c8619ec02a8007019203d49dc8e651f9a246482c98190a9617ec4518643192206ec77c847108da02cc048800f1b6e069c10041bb80aa001c06480f52772399474b8fcc826b2dcc3cd8b6c81eb03240038055026a50dc42780f517b904d609a80c9000e228c02a89a70376214c18f8ea48377269c82c80070bf6228c0648055026a06ec2128c3d27823be442780590e9e190c32792252cbe348c85c474f96e61e9c5a841bb800e015445189a7026a03240dd8ef91206213c49d41bb914617ec02a874f262a152c0dd49a78192546c0648007114617ec02a8a15134e109477c884f2782313a4d3c00700aa17ec4518a150c8632440648e0d015202d4327813500b25ab416d889b030a0c244d34a1580b204d4064800709ea169cb268ef9084a3bfc5b749a79dfe269a0ddc0552f4104d602a80070192285478985fb037604d482c8dab27aa5a1a82cc055000e032480cc5fb0b3e1aba07ac8a30bf650dc16a85a301e93c4e50a955f0192001c02a8f131f9b4ee4a958ef89e2728540648007114601542fd8f130c8619ec00380550bf6228c0648a151e26190c6488135262a557c62880b3016a0244007854b0e9e59f46db4f13914617ec2d3859f0e9e3be250ac0c9000e228c02a8c5117b920cea5f8b088193032402a8135000e20cc01a48f9977a392c57b4833914617ec9c580f1812a4532064c055026a001c2fd88a3006a26c477c890310b621b447c809f1922191c0648cdf09e614543588a690f3203c4bf8832e8193001c02a81350bf6228c01a88f9013e32444d889031df2216c48c8059019220cc50a84f30d6203c400791e91fd528565b78a1503162e7c5de975714d62bda47cc05900aa001c09a88a3006a26c406489031df2216c48c883322be23e266fd2851a961e42662cb310f4e2c82627d0b320b126c62fd8cc49067001c2fd813500aa00d40bbc0f30d61032600388a3026a01544d88ef8800f01640bb8cdf02ee001c02c8bd7026a01540648833192e47249458c4f085629a4b5988951ec23c4c3f58f77aeae4512789c54f10a600c43f48c192402180c2c74c4f80aa001c0bb80c91066313c4298135192e23fc8e4847108da153c02c8bd71e261dacbdb8f610fd21fac900900b276207e49288fcd22893c4e0038177106601546278853192e23fc74bc91917b9325e44896b2989f54ac8e48891183120ce02c80c902ee001c09a80551066313c64b842b11a22e045eb8b6f0bbe1dac5cf8bbd2c0e00d45dc9293153222b43d383310f522d6c56c8c1d2746232c5578a3b01260574309805f1e21325e02a8135000e325c627cb8100b22f5c0038177019220cc6278b6e9bef414cb649244989f1dac5cf8bbd165a2c4c8b38af725262a644568331067a307456c4833800e01544198df70856313a6fbc055026a001c4198c97914a0324a3c89072356240a419c059019205dc09a88332f5601640038177019220cc02a8c4f97ba234648c95c690672f5c47c458fa6ca538a16cc1932da50326003805502ee01645eb82d91cc203246fb90c7032613ae5a28b2d2eae2bdc62788ac85b3001c0bb805917ae0324aaf8df7218e3acc5f08193115a2a644e99051074a0bbc57b4217914a10d48e493c5006905de003951b02ee10e410b4177800e05dc4488c1900aa001c9e28217826a00d20bbc4eb000d0326003979317b9001e5dd800700b205dc09a8055042e22942158da5120e246442d85a70b3a2e045eb8b6f0bbe2ef474b8bb917ba12dcb4b85210a4a0b6406480b30651085e5c0858f02ee001c02c8bd7026a234459585df177a325c5db8217106622b2765cef5265e32660bf81da90672e7c5898b2d22ce0cf457b8c9915b1085e54c8cd1173e1b3446586cd0bbe2c4c59693a31066326410b4c97a9ae2c4c5969813192d3266157835d193249440ed48d196de2ee45eb8bbd173e483476588d1176d28fe3ae8a4691a32f5cb4b9277155e34244568b1306620cf48358ad88b1f2e0402c805517ae05dc0038b6f084a04d45de918d11a2163c48c8903120a223c448884f1eee28fc80c8790947f109448c8905106e240c44988911e260f2c1cd8a3f13093dde75486ae9e271b342ef94d71e262a6464e915519a2291c7bb88cb05ce2be2789c8ad2ae60cc47e682af1e253dde52396991eed163e212858f07960b3c1cd912517b9163e5e08b1715f60cdc2c748d1884a04d402a8ba31232240c482884f11a200d28c6c05917ae05dc0038b6f084a04d49068ecb07960b3c1cd9125930a06b40da82289d973b2c85cc8ad20d22c4a765c8611a472a64603ccd11a4523460798fd690670b0c456915b15322a5c3b2876719a227746b888cb118e425437483b50ff20b2a206c7ef0586177c456915b15562a6454b87650ece0edc1da8cd113ba35c472f86d5059610348c6458f8d9a177c4568ca71532334493b9565118e2c5c15d90b700ca1fe43fd915b12ca1d9489244b18ebe0cdc92c42cb92ca25844a2858f010a21a2132c0e10705001e5dd8b81217212c4595826500b205dc5eb8135180e001c76542c995ba) (ReplayFast.packedGroup 6 0x6840ac81dd25111d3ec1586010c065ee43c945c390aa563a10bc0070e06393c10b44fb800e245c0638bb91626001c48d8b450d2a0164003891b121a61740ba831f010217ec19d8bbd081a0b0c1fc8ddd09f6277a206d85d16590c7e45180070e06345c6488673251613e20bac7b3177a2c4c5a2817505862cb20bacb6f067623f45518957152e277454c89ef165a0eb41fc8dd51d8a3774946837d06fe05d40208c7683f72a648b840f7824e433a063cbbb000e1c0c47681fb018e4ee473240c7976e2e04003870311da07ec18f80c7109e59cc48240c7863e07ec2e180c7000e1c0cbe297e9118601645b78b2d16262ee432a94df081a1e6c198833d17562b649289563247601b403b80f7001d0c7e06380070e0623b40fd85c300b20c7c45288ff270e16742d38b6f168a2cb45dc8655075a1fbc7948aab155e0d146848ad90f4e4eec7ad8b5a863f230cbc1874e83f723b40fd80070e060c7c79d89b100690c7e5c080c703f623b418f800701922854448888f168a2cac003803502c25f842178b1314360cc419e848b055e2b6250dc035000e2cb458982c30e06456ca6b86af0d623aa40738c2a942b2d1438cd7c300690c7e2e180c711da07ec18f80c9819200d218fc31f170113ee003870320590c7e02c80070e06230c22587190d2a285418f89031626224432a8bf7153227bc22580070e062cb4b0484fa863f016400387031186112c38c8695142a41dc58986550bbe2fdc54c831f112a001c3818b2d0586286cbea4a15806a303c32d815f1b422d4238cc85b0e9e229447f40c791da001c38c80c7142a3cea063cbb703f6170c47680c70e3200d45dc80070e0617249c3884f10f6220c44882510eae1abc35881172f31269e3fc87fb12c9031e00387030e3200d40638b45084a240c48288910b461aba063c059000e1c0c38c80351a46031c4d34d23914a10d448149a796de2fd447ed1711701031e38c80070e062a64668962b1e520e94aa28ffd2d5a49340639161120a1ac4357839715ee165c2a093970ea206a4b1240c7800e1c0c2ce87570ea2031c05d830715ed23b64d381fb11da23f445180071236245c3819653006a470c7e648ed934e001c0fd88fd01e600d4476859f2bfd269e4d38bb6987b1e6c5d649a79702001c48d8b45134e30f2164c2cd15ba0b246914c3d800e245c5dc49a7987a001c48d891700b2170c4618dab06620d143a789a7059a2f7456c8e0daa4e1a5c9e74dab8b8630f43f78b2b0caa2aac1d68b2c987b30f45db4c6d900245ba61ecc3d1702016432a8b6e987b001c48d8b45000e245c5dc8007122e1c0c636834106760d1458982d5187a2f7457b8ad91a47489466d4c6d83f631b401885c32a8a5ab43f78aab077a001c3818ffd249a245c1d28bdd0f522bdc56c81ad299131c60ac846098db001c48b81fb0e0645fa632cb710caa2e0a50ac67718c9170e35685c317791c66003870301e63f5c9a845c38b86313c0fd80070e061c64902913700691c6600397c90e32500442d4719800e1c0c62789032f92168ca71838b11b1170e0038703189e240c0a294fb18aa5b3a1e9c0070e065f246278285120507ee003870303f6170c2a583d31775170e452843b1205152e79d82851cc90f4e02c80070e0607ec2e183d30a962dbc5c08b2d17722c4c32a88512f4624145a2827706760eb48dc887c8a972edc0fd80070e06170c461805907a621843a7842d1206224c44788c316de2e045968b130caa5714206879b06620cf48388baa87a72eec0fd80070e0610dc482827f1206224c1cd889107a6504435785711ec90f4e0fd80070e0610dc482827f1206224c1cd83a510a2229479d85c3187a01642a58b7316922c5c5c28a150676195455583d317ba1facb4d97b90e31152e0038703086e240c44988a51e7601645b78b81176e2c4c5a286550fde0cec2a545c398da2ef400387030b864812636c1fb000e1c0c21b8903177a313e44880070e0631b247ec5fb063f001c38186b083f72eec18f800723860c7c003890d1236245c0fd8bbd11fa313c5db48fd914617ec0038b3116922c5c161833b11fa277c54c8ddd17ee02043278d1691fb2cc4adc89ef11f9313e3f785fb000e1c0c856955291fb001c3818b31169213ec58b41fb976e001c48b8bb9000e245c48d890d00b21c0c18f8437187a2ef43f78ef9050609e445185fb16de2c4c0fd82cf276e0f4cb4d800f0e462f720fdcb4506762bdcb1683bd155e2aac4ea86611c5e1ea45ad819303f62b62476c8a30bf6001c38186770c850c7e02c8007121a246c48b831f11da23f4627912315f9313e02c8bbd17722edc4d3c7ef16de2e0432a8f7691fb001c381958f050610ec45288fc91db001c381831f2b1e0a0c21d88a5121a246c48b930b11fa0cc45dd8bbd170201645b789a722e10c7e5dd8059000e243448d8917063e1d3e5c08b6f0caa31c218fcb8100b2001c48b891b16de195418f88ed0e062f7461e92250e9e2f844568a9919a258b43564a158caa2f8445689a7a1de2a623a7d65f247606b4adf46ad800e24345de431f800e245c5ee8437000e1c0c48388931122243461e8917063e09ec1cd86ad0e32095c41885750d5d1c6644787928d5b001c38197f10e325a6a18fc437000e1c0c4838893121a30f448d8033063e1c64b4d800f248e06b4356471984a6)) (q (ReplayFast.packedGroup 6 0xbec0078f6b02ba13c401a82a3192e28f474184af17b9325e0468f6b00260da4068806d05f6003c0ae84f1006a0a8c1f08e471242031c0098369011a034403682fb001e3dac0ae84f1006a0a8c9974c7780260da404680d100da306417d800f18ee00940d782a9265d31de264852698731c6c7374c1986d201dc581c1631ead286e3208c970c2519062f085df16f50bee0d282d107c25322046c08d06d2004c3208031012a024c0ae97c125c20bec006933685f702341b4864102ba3d5c03b805f25c2025404980132f8200c493181430292012c63b8d8b0a4e0bec0d7830309ca4a0c25580251ab6172c2bc95e3073a608c46d94d717ba29e47e58b1316de2e7c5c086510bbe30e4ae095e48c8302341b4801316060c8c60c80af1936286c01a84f509e21904004808f03b6364e64881fe9437023460c836900260a8c99781ff034a074450d809121752c0e0468369002601ec0368077014636440258c770a4e13c4279803501420a8c5814d91801a06949288d91006a190427a933498ef012c2648c6f004a0aa463b47758b82149217ccb951746473c5c240a9955e28eca51408d80260da405480af0d2202345ee40afaa4e5f02046c0af01520da400982af1dea4cbc0bf81b318ee31bc1ef82f90b9a38240078775011a3d0468bd3e910fd0be60d281b301521a4468b800f09922f7400985cd05f2149268bc1b301521a441b48013011e2f742e682f9034a06cc292857b17ba0abc43f917303fd325e60586b9173132461578bdc98ef313c0ff84830642076a627c033005e0a8c0ff8a3d090530661b480131eae14a429381630aee2cae637949100490be61b4801305f2024427a84f3012a003c23dcd9300690be6191836900260be40ff932f02fe11ec50d8ecd011e074401a84f10c81286e0ed8033005e2caa23dc2d3059a076c01780a085f30abc17c847b090252cc9c08bdc85f30c8c1b480131be6286c16982cd05a2362c05082f9029205742434a1b855e336c5ee4641801e028431dc1a5039e07f2191c01306d20c8c50d81fe86470da4449888f279e1904009836901960c8c4498309034a18ec01781da8c830da4449830903de0694bb89551111e4f3c009816902ba119423e8f170c82034433d8c190066074414188a9000e1c844824c19806a17045a885250b4e303e7928bdc96a315ec4428bdc8c83004c057832303b600cc1418f252c7e1904595c4ff154f002c050463b86d2004c9c080cb1eae18ec191868d1152076c00380330e4251ca50dc3692ee2224c44793cf055e11ec78b8bdc811b02340ae8f10942b23542bc875a936316742d4875891f70d847da48f58d0a4f2a479d681002a01f41b3868927c20352476c2b104e609dc1cd4867923e23523a7c647012a00d238cc60703791c0e1de8299129e116a356c3bd080a372411d9193156918d64f0823a8b8723cc47a814e8b1f224c00387e9031a16d49d88033005e506227dc12119b11036491922e85935eeca2d404f97762ee45ee82c9009e29345de404f977a10345ee82c90f5213ec1f0969715b206cc1ae94b3060a494402788971b32003a27dc90f09d61b6c5db8f51217113ae0038bbe825704ac0948316881b2f743d393ef16b50b265dd8bb917ba2ef436d80070f4e2c4c5df8b4516b6592419d8abd1a120b2437f863507a72e048b88b6e8593001c49c8b9f294a427c5b74217967a195459d4175957a34248b840c982a6219c6e94059a0b62dd2003c059037a001c5dd40c783662f72003c0c7000e1c0c10b80c910a6325c47f40c9818e085c0ba80070e060324ad28bb91092163a064c0c7042e05d406480070e0661741648bb9109223fc8b08905111e079c9d3843f0d62540406b87eb2aa5079e4088aa710f905d6063821700b20b24003870307a60324c2e869509d605d427d888f1122467cad2840d0b8623ec59580350d5a21845c08b130caa2bdc19b88fd03ce2a62356c00702c231bc1af848683cf274c668914515ee079caab4603836a1e4a2e1c0070e061a5402c985d05920f4c06481752b4a163ebb7803489f71a5402c800730ba0b241e980c902ea4cec38c44eb85922ef21e9c0070e0617ec4518f3b0a9600d40a4814507a503269a080c887a7345c64886b70ce63eb2164c0070e06313c1e98903006a001cbe497cb29f5085e06380070e06016448b891b121a085c01880330a9e546c64b91c9087e60642758b3117962dcc5a48b8509f62abc684917106820d145ee82c915f513ae06382170a9e001cc0c891b09d62d1227dd28f0fd63d8444a8c1889d7031c10b951b000e1c0c48d86ad006600c464b91c9087e2cb45c084fb057a2bdc275879b175513ee02c8b6f018e085ca8d8b2d000e1c0c48d80330062214c64b91c9087e0fdc48b84fb2eae13ac5ee44fba2e2456c54c875d1f6513aea8d80070e06325c9458a690a9e00c43b5982b1ec23d24301878f0b1d0c7e631923b140a1adcb81975c842f001c48b8bb9018e13ec18f80071236085c5a2431f800e1c0c2e1831f013e00d210bc007018e13ec10b891b165a1ab400387030b862294395805916de00d45c085df0caa23b454c84eb19a20af49478af70fd61ff45d5876b0e9d23b68b891512ead13ae09283ad15322a8c6688a4712ae4a3c8298c6d255e1d743f587fd184e25945d5899d13521d3c275975702e6) (ReplayFast.packedGroup 6 0xd9c1838077246e06f403690c1060a060412389211212430c867802f0452306c0078771004a00c448e85471c45433e16780f92e5e111c71e50c1859e0f5c86050c3859e0f5c1b3830700ee0c1491b81bd00da43bc12388a10302433c9758209218543be16783d724ba0e8421980f8a19f0b3c1eb8367060e01dc66c8d48947328e470e50c3aea208a2860d41524b942ee7e1963e947328e470050b9913e245499d933f006a10bc38e901ca1671ff4784454b8e12152a856c7fb0786232283bc6d520d71fe4463505ba37e184265cccb917d541660cb907b148d41562f386f1203618b424c853ea05b0d0411d5019a15e3c9a7ebc6db1f193f562f08e13258136e63458db89f9b244445c4fb5880a0ccc15d82d29f6723d467b4fab80f205940664f7fa4fe095c8fd4f658b963dfa6f5c81d1bd53d8633f90609eb73c24951869c9b2317a43b28a4690f31a2400992f11e2e0dbc44896b9006200bc93188791dea326664c8200812319ec0098363012a02446c8800e9ea30cec84f4f4996f21b345e94f3b859a4f3a77ec3f71df93c961b382cd1c6217c409f93e49e27224c448807d24613bfe44996a29df30b34b4a4ef780be01ec3098b789ddb4fe430f4ee9925a476225cc5f709a6188a23cccd1193a17848da88c70c220904087856b12c2252c00e897f142229f425c8eed00ce0b9c7748479148d3bb6001803d254112e664e85e10c2215ac51a84c1097220247748067007a00ec52387bb28613ba664e86110ad64364239893c8b17000c01d94310a6e162c29f4ecb8dce1b7458e800716193b1682a8ac09d7324b434088c09d4b15ec6514e978d022662107c20f06f93a0e7d58bd29c9f2df45c486bd16f5391eb2e8b1a9bc31d7c5a34ddd96fa177c5b54c838dce34a46418cf49bab1bc467a4daba186001c3204da38fd623226cdc3a1073605148cd4d8987ee0e6c6cc46419b1219045b34d99a18259d4acd4d93961a101459f4d898c823bb2699cb4d0d862cea0adc09302b601dc0654d078e121d4264bccf1268a0e72648c11f027605aa621c8c71196158408283c6983335d420293631579303e772959b11c92d465798b41161e10146194b2bab460092263c66f0be6227c2638d0e939f06d40124775925622da28ccc0b17322e9c35c8b7689031c1ca1c4479a26a1d944044473937e0afc40482fb8ece291a169c3bd304d07de0a5872083b7253450c85df139e18b4751800309d906bec23983e818f009466c8ee88177225c44c84b4811b02bc05d8d07035e1a441b48013018e0aa41518025011a01b417d800f03b613242398bdc811b0f8404683690026367c78897ad05a60574191800e818f02bc05d81af0d22031c99741db87c215e446d40bb87c20da4157973e815f0da405d805f03b60b4c05782af1dea07dc18340af8176017c1b481af0d22004c0578bdc83df2ddc5c48b990d7236220edc3690176017c00980af035e1a440ed81a503de364a191c4c9064600d20f7c08d06d202ec02f8f1102ba341c5958013001e13240f78a3d064713c43ba41ef801e06bc348868d011a0da405d805f1e22057419181db03de07dc23c81511a0e2cac343867b0c9e32e42428ab912620a0c7c284810b9a21fc25684ab0fd61abc7e58bbd1816231c257cab314c61cfc5cf4479835e19ec346808d1a662ae4019828305021c8448341f78176017c0ed81ef064602341b48f111a0e2cac00980af035e1a44232847d19722ae41418c0e83b702341b48f11061a11e499740bb835e19ec343868d0d22193c0468369002607dc2728519017602bc5ee82af03b634cc48c8ebd1571076e5c08b6f173e177c0ed8a43193a581c30941db988633d205dc1af03ee146428a869106d2004c03680bb095e11cc5a881a50606003c27880351b2607bc60c81da96a31a44648932e88e706cc92887951c12003a0fbc369002611cc0368d99035e11cc05d806d1a0e325c0fb80330d1a1a440468369002632440ff8ab9265e05fc6998303090224c46f044739a0e325c0fb8033035e1a440468369002602bc5958f11192217041918ab90a4a32e42398b509a0f02341b4807702c63c4264bc08d06d2004c64b97c1059a10a493d93ce992f0234009836902ba032c01781af0d2232449978ab9060630662148e7e95730da476541f7835e1a441b4801303ee01b401a80af16560a8c0ff932d17ba173443f857b0a4912be046801306d2032c1518c4f06064cba0fbc01306d207dc0d78691011a12045ee97c1228600d2240c36900263dbc01280130b9a1494264800e835f02347b5801306d203440368da3183201ec2578ab9090205740fb8c97006a450c02f92631b165f040d780250b9a46945c04c97a1761912240cab9011a50e4019808d1ed605741b48013192e350478b8d070902507477b4c97811a004c1b480d100da325c5ee8d99af8248941668cda992f0da400982af0b8e07fc997852902fe13c40074ab980263f0c0468f6b02ba004c1b480d100da368c39081f72176004c1b4808d1ed605740fb8da301a201b460c8ab9192d07de0d281f70069325e0098369011a61cc0684ab98e42003401a85fd1572450c6c594a127bd31de27984f10e431c840038726895f004c1b4808d01a201b417d800f07c23dac0ae8c7709e200d415184af1dea0a046cd44af811a004c1b480d100da)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x2bdc5de93770d5e1b6c5df956bac5e4e5cabc53779f5e3aa42cb801326ed558e6ab8bbd037a558cb6281bd2ac61a046ab8e970fda0e9402f956b22d622845898af7057645ecab9c333168955ae64d88bd15ee0cc41ac917b2acb0aec5895563874a001c6ab81bd173e555cab1866f113e389c45e836b126d558e3f68b8111922aa464997dd177d555e6ab8bbcaaa32ba42028b009d972c3c7658b0a9aaf355c0de4bfb86ca2fea6abcd570d125c82aa2c12104a60c0c1f54d579aae5844785c6891331355e6ab891d1771355e3449529123e4ccc2fa861d295603b4079816b2a8a355c63d8f0b2f5d355e4cc85f50c3a52ac05280a72a52247c079933301da05ac6ab8d6b24cd551626d8cd9281954a60de86891ecd216e1d0972f0451014e16a84351a4624042d4949d10b64f4c13f8c2107460f6c02980f8aa3724746db428185020762a7dc36d1ad54f064388d9b278150a63848e648d5b0aec19f86aca5230aec20294289817302c9488dc8a9e3103c87954eba3261a7aa71c5ff11322254b5e88e5044a20dc9e088711a89537e38d884f1cc938ce71991b4844317fc11093c0a99b214c42a8034a97f53346db5347a68e2de2a4ac76f2929526602f9526998333044848bbea80f14e4a03547997d62b2291acb9123e317845b75137ab122de27eac8d92e86187a6afc6b91fa9247648e8d5f116e1a4489b51d1806200bc42f5137a3e2537a747d13723a20154a3c4d5fa3e25264689891d11b2047c75383e51abe48d44068e8f112252fc30f86851d8152fe4508eb329ae227444f802b0c82289c55e8bbf297e365476051f1a932203448e9235309e22746af925f1d663a3c46c8ea723e2535c44f802b0c82289c55e8d1307ca08aca7151f19122429a8e8d1f124964742a71d4bf177d435686a8af498bb00d4390885118b9537e7478ec08133026400754c995ee0aec88454bf968a44245cf92c1172152b65c086f1172152964ea94f4a933247446a52db913a245496d5491854e10b42455473905a3faaa37c2a7295951564528da52f865152a2dc1690d1a1d6aa2bc3632ad536ee00389391b75515638680349d8b3b146fa4eafa67e4d0475780349fcb2bbc7f286e7000e2c02912d849261908ae48f822aa02f227448490169a9f227c6a788b90cea24da711c00d0ede60c2047c08f244a388c00748299cba223c4498829018e0fa49f2543f829a1c82a1cc3e919b150c63b781b6a83317fc7495415a4fe0fa466c91faa82701dc1a6830680e301c400748299052180a925c70d249518163029314a80b4074480949d27ff16a439053ef939e0c129f2c3671a4949f6243848d04ee0aca925c70f0069063693e972f031a492a9f0c35728dd4f5634089291c154f2e3c68622a78f1dac3c8879330462964877d2090b461f8a6bfcb4f077a1fac4059047179a304455a8957206a0fdc7818d01823658a2659d12f118d21c601890ee90db2bc45748b0115ca2bbc57686f10d864dea196c80d065a2ef2214c2cf07410cb64248bbf109220347a0880b0fa221344258035278e10a43e9813f028a21c443688370fd60fdc5d5832d084612346568d7f19660d846804d7f965a1facaf04cad995a2aa2196c3f7065a2d141d082cf11ca4f5457b4429977a10a46bf8bbe885310cc21488370fd60fdc58f8b372796239457393d5957633446084d7f885220dc3f583f7279623946bf9776a79704fc0a68145106e1fac1fb969f024653ec437807d18154f1e41b87eb074a0fdc5de88c91552324c4728bbea78b22543f185a30fcd4f0644a85fd0bf64efe3f187e90aea154a3a6c74d1ae917fe2ff85fd001d469e21891a6a77701e430f4445806200cc22253478d722e6a95fc691002653bc785800b268e00c427fc4ff2c7d0b7616e92be94732ee45ad8a3917554ee61d0839b028a111a510c581144125d634e80df094225d29dbc6e11c714ec6340944d0c3e0044039c073001d4e961e8839aa72f0ef45a2538f9e2a325a9c5ca3b2a422e7c50d8b6ea70f4a449cc538183b25d1a9bacd3f0c2532ae3008caaa6cb0894b9853638d7a44bc7845351961e3e345945345925e5df2686c5f90bee003c44a8d0c99c31e4c3c881b519c14cf603e861ea6771ff49cc533784aa06e299ac14b24cd4c6e4498304a61f108c1cd52e1884600d2950c021003e0f7c03b94b310694a4e5c7879b17294a1e5c48b8b164a2e148988b7aa507039c35a5277a822108c244526d82d21a347b5525d96f21b0c5cd525996ea1b0c5cb52478de22e62922c487091625bcaeb52378ba23af2918c79b16e548b612282b2a41b32847c65205964a0b0c58551f5869a17c23dbca9719262a6451a87b6a3d31b8479891732459476648b8709120918ae64989dd1f1a18ac4f24de19bc22d0a8e4c81d19c5470e3d08b38a37317849ae409189e602428d8c8d524da559a8d5c197000247d4177810f0a5d467e5a78007167d12464a090cb092218528c9ca0915514636009860d012e383c0a09346a2ff1eec34e517391c609bc473516f86be0f842434ceb86d233aa8b0c6590e7d457e01a870d267945461b0892d118145361b38fb2a1c72cfc8718ad2a28b49ac5775125aa5624042d48902a24715ec30e50ef8066111a867c34f060d430e9098624a183187430f857b17a9388e943879080db0f5c46c82cf07ae) (ReplayFast.packedGroup 6 0x21940038813079201743f5876b11522eec0c685b5035a49443ca8331096e22b454c8a97193a334464994d5118e540caf2840f1c8d16d63b588651cda0f2402e80071016003c2a8928b25363e1c7c285b4831b1dac2fa818d19f218ca57dcbd717d213645fc49598792001c5d4886500ba411c4098f490bea06348ee807d286a1e3c639861e9267204c5de4865800e204c40583c900ba411c432893317721fac5968b6f177a2efcb028b9f15ee53e4968865f22ce2abc5548f7716261e9c51d8a451926058c5ad90d92232452c8ab80131d4643445c0867b1c2124ce5dc807925d25a5a432d04710ca06f45dd48658bea4eec3448bba90b3229c42c4727881e521a1e4c3c93022411a319c723001d0f2640583c9177116de19885b715ba3cec58b833b25422d222dbc345067a2d2477c8b16879303245dd872706620f24409805d208e1fac5968b6f177a2e042ef86550f4e1ea45ad8ad9183a2bdc7bb92f902ce2abc51d8a450d1a3dac7ab808100be18cc30a84e5096e16da393c80b0e4e2ee21e4c3c9208d1c9e064904717762dbc3938aaf1a1245c45c083c98bf657fc37f83c90d621544075c0eb001d1c9e4098bbd00ba2cb40648bbb0fd6232494793a3168a1ea456c835d18391a9e16694128793032440b805d000e411c40a8813101617ec37f95d30d622f5408b93a112660f2444993a112665a5433b87530baa1a9c1b48f56879317ec37f86b1001a001c39183c90cee5fac32187530a36545c1b486a7a9fe123eaf78bbf091e18e63d48ac8891f0ec457b43c98c8e193433984f8831b17d42a884d32ecd05be2ef865512b245c2064d047302206f202ed04700ba06f4c08816e80bb2f7c36d8cab208e03b4003880b0ed6032437f87050e0200d411186390d4e15443e8924d1a8a469ca628a3d031a2f345e88b8b2a4a0f24007805d0102006c3938b788793542c0d387a915c506365ef80c90e0a1c0482380ed006a18e42a8924d04461dac3e88d45147a20540c69411074a53148d386a70dfe32ac409880b0db60f245e58aff179e2c6c5a68bed10ca0174007950b0326069c247929090cb2e24040801b16ee1c9e34189988c7318e472a40c9977603240038bdf0db6411c3f588650e4e23a6abc8bbe8e4f03b41d29365000e23a40a68e790e4e00d42fd8cf30319219682380ed07ee2194474c3a5073e0e743ec88990d6921964058cab17be1b6c00380c902de2dbc3f588c915522acc6498a6311d22bec5808af30d9a197c43288e291d32054064816f16de1fac4748d3b927e2e7a474c341066e2d14b8a8b1290cb219439e4639ac52317c63143c98fd615443ec924d07460e841fb95de82df2f7c82380ed02dd0326655881310162f7c82380ed102a1dac5e58ba7179e03245bb816f8bea1ad483e85510fb249341d194c51ace053430f86390e4103260038bd315fe1b6c07f865f02de396458d8337115a2a6454b8aa11546274c64989dd14c6255c9348f450d960f2420283b911d234ec84180c918110f261b980ff169a3d3411e83c89e9b2bfc58d833705763d341794f4585761cfc39e812b0b663ee41dc90f09cb303b40b783a526ca3d120b7c6db01da39640b78b1b1e8b39e47a2416f8cbe001c5e980ff05760cdc0b788ad169a2a644e982f11e9b017c9214f4581da0b548d3803508660e8c3ec928324e648e20b7c341213e2a8c4ab8a9713ba324c54c89d3080a0aec7179269243234ec22e91af02de054c6ec4e59ac524d941128c5f029a50443f48b4d0b420d0484f96ab147a542c54c8b1b03265cda5efccab208e03b4003881510261fac65881bd2f3e58a49b283f7074a504435886b30bf6153cb558bdf208e03b4bcf93650d66153c0038813101632c40de8815282224cc08f96fd0eaa1a342ea4bdf977a2f5c5ef8bd12a4a2ea44568f491cb12f7eabc94d31d962f7c5554caba08e03b440b881524a6463c9b287d91e8a1adc655942a9e8b205c82380ed102a494c9b282cf2e5e3d147a68034a31f1dac8c796f89e9b1dac91d91cb102a3d32ae2c5df0caa33ba6c2c6550bbe36148b855c182d21a343a944818ce61202adfc6e12c7956e6445865f0c255686313872b0dba5684a6c54efa1e25b92509c65919ea3b3c8b0873d151a055c2c18a131335511613b944490e7196454b8873192645ca921c1632485044e085811322c14c7e41384db0af93c9604b835b002a4c7c79294eeab4b1d543ad870d0ba9568e1b6868912422302ad0c00717294ade1b792b6aabb01ecaae559b9f5e566a9dbc6bd276d566e54e92130fc13cd64e692de9c830ce472046358c6a48624d0c33905763cd2329c6891aae266403c82708833194c37386cd263a28dc64e8a3b1926297c55788e722e6257c46589a108313cd60cd8f349e4f1b9c51b8c9d1476324c6778a5f1dba3b6c8b98f26ab2b10942434e41877a0aec7204a1b96e62e545e58ba30d7a327423c8a1a9a7b34f41774f3584760ef479a4e3f9c7e3722ac7c5f50c3a187ca5584d517a9563615481bd0d0224a4beb55898d124eb2ab1c5f52cc50aa61b781bd2ac6355c00393530d0a230449b85f50c3a187c26a94ab09962f54026800f0552004c0d1c1a30401558eab181bd0d023a5cbfe88c1117a224c450961129560134ac495a3283a4854267800eab1306f4bfe8d57000e24b434087ed0bea)) (q (ReplayFast.packedGroup 6 0xdc007400b801601fa07ec00b01f903e600580f88013002407c40a180120282680cad919ef1eb45ad4ccf95a61b0c5674cab9a662cfa64cc4f50cf6191260ed45917712ffe45186450c921c7438d822097f305443a94bdf8e1224ea479c6b91a29233648d934128a912a626c862486d7004c5ff40a9831a411c07f88171026202c3f5876b018a060c25488cd06d62ab45de868f06de45acaac816510da2f7c0098bf903261e5425b88f3173654dc5bc8b4f0d8602a25fcc8f317362c745bc8b4f0d860aec1998e3e97bf499c01782b51932514a556c7eb1016204c82380ff031a03140c184a9119a465c1b5cb6f1fc20daa257cb99174e1b745c4436b8a323dd41b584ae94f33874c3044af973e2ee45598a63095e227428c8e1d134757a45ad44af8a323f2c49b925f17722ef47b488c715522acc6498a63173e5afc70e986c86d714643bb844b06d629e45de88c717022dbc7e58b9f1566298c5578a451476146432086511bfa18b431884af151a46fc2828129098a055e0ab89a314212336701818290cb49346b344a98952411c302c689277516de2dd8b5a89534adc0c143c9823e045c9b2418399ee060a16fc05f2365060e16f8183195618145df87eb031a204c0c184a919562ef48b59169079112a64058db710ca0fdc0c182df018a0634409880b0fd61dac4668aad226e4a7c8b5889f17d654b4a9c84a90b6d2ab640a876b28223c0c5ef8aad11352f7e4499047102a1daca088f03073a417c0749760955b614c92648cd8306224494f4865830632ac302c8f5253d060e4058db705be18140c14633a6462f4a302d62f177d0b76aa88ae48307202c40980c505be411c5ef8bb9031a1fac5de818311e621b45cd8ae3163a2d3c5bc86c31af61c0a0c1c80b1026031416f8bbd208e2f7c5dc87eb031a18140c184cd249a1e3c3b5889f1a9e0b7444d8331001e2ab411283a510c9060e4058bb91016204c06282df208e1fac0c68bdf0c0a1dac82f8795030606044668bbd0c66227c6a7889b06622ab41d293c11e052ab64648aa9156a324c4ab94e3206923361fb8d011b1118ce3f5880b102606343028bbd11e621b458e8b4f1af635fa302cbbd2ac252dc31942df818a0634409880b0fd6227416f8bf90a3233dc6c08605116e24545de8bb92b92233455a895716262b645a28a6d165918166c08cf717f20b7c44e80c5031a204c3f5876b116e24545568cab0c0a1e5425b84cd183a388459f8b3b199e2d02710c519177a2e7c71091f91e122bc2710caaf14762e047678b6e999f2d3459e8ccf1e11307644d82dd0bfe5de49c04605913a063440b904710161e3c0db8605183a214c27a8c63269a148260ec009001a5de401a950918392ab60628cf7113a360445b89151026063416f8bf90a321fac3b5889905b6493482f84a3096e13345568df32a422ef457b8b6f168a02a605491f89be73f143214d8190161a446db4aad831a20543b5803310aa2ab4a25905f309a12948ce4d39922a2274bf34cf9a13236da67bd099195533ce48a8d38983b0394b144bf9a08e32ac5efc685122713646ce48cdab9223322e1c1652b49163e9a0843d22bd0b7e489889d1016506c45b40c590160b7c44e80c517be506c73d40c5983a0b3c16682df113a205c823876b17f20d94b1081b3117a57a46f98e03018a02cc05f830d2d021e5408d953b0b1e215442985c300692fe616f889d17f132ae4058db698e733e47c0800e983b1dac16f889d2eb62fe64058e5d1b6d0b7e40a987105bd2bee3788b0b080a2cf2479cbbd16262d145b794b7295a4dea432cf032a1a4ee216fd04705be219457d836119ee23ca57dc86505be204c4058afb126e37cca6e4afba29a2f7c6db4959a3a62e02432c2df1026063440587eb15f6256449b8df310ca22e24accbdf10ca25625efc365222d2bee4098bbd15f60b3416f8813031a202c3f5876b06c222e445e892d0c9e2efc2db8e0317bd2bee16f8813031a205c40a880b0fd61dacb4a8afa97bf16dc7108db695f75d6c43288b9126e256681f8db690cb0d841a78bbd0c661c8ea5b8b6e8c67231c55a8b4512ae2ee45968b1325fe2b6216fc18d102e411c40a88130fd6224cb4a82de8b6f14647e58641079240e494a91368b6b1234a2284868793540c28c8d8085bf228444f8d99177e2ef4a5688932af20e949f2418da08e001c02e83c910ca16d416f85f523ba01f40c6878f0c3e224c45983088b6b204c5de83c910ca1dac2da966515f60b34409880b00ba205c82388150fd62eec2db8a9919a2232446383a50e4618cc789818c8c6718ccaf247239016411c1e488650ed616d4b328bbb0fd6001c4098815102e0b3457d85b71532334446483a5118e2a5c649893106922564ba2950307ee121a319d28f28ea2cea2dac8650792411c5dd85b50c9e2bec313890f00fa3bb22dac7eb1016411c1e4881310ca24cc5dd8817102a1dac2da85fb0e46224c31985b7153233445ef84d923b916de45683310b6e1ea48384bdfac0e231a319c865000e204c40583c900ba411c3f586331532334446483a51e26388c5ef86db251603ac35847238b6a17ec499800710ca204c40583c900ba1fac3b5818d1cda1c8c007928b0db62f7c5fc863317752fe6266969c97bf2a6454b8cd11926231c81c8bcb9e922ea2319c8ad066230746db45b59266) (ReplayFast.packedGroup 6 0x227448488b7232e2e7c0038bb71722290480386890d222bdc5898b6f246a2d6c15d86b91c3a29848478a5e832b230cabe8bbf000e465c50f819528d220dc96d8b2d11f22acc531891506da33e49c288c0832b2d14abe8bbf232e001c50f889d107637240ca8ab306de298c4d18cf9aafa2ee45df80071722465c5cf8a1f228e35ac5c0483b97722edc3f7957d177e001c5c89197143e2e7c44e8af706ce35b466588bd17024ca434886dd15662d6c5318e1a832b2b645dc8bb7107620f45a2957d177e465c5cf8007143e227441b83bd1b921c0c19f8aaf15522ad41fb89d51412255c944815502a625c467c8ad9000e2e4458982bb1c5e40940ca8907280e41ec36d869c943f287c5cf51878326461aa85ca371ae2477a05cc681123e22ec76f88d90c4a02e4a054d198d023462a71cb3f0d7a2d32742c8a105aa4a6c74249a1968a2c4cb1789a09d0b17d4450957721c25e7cbae8d150d6a41f401a95491d093106620972f0d621ad42d08034988303cc62054dd80660734a854fe987863fa464454d591321872552c35f154916f68ee896d205216f2a65cf3d073d52663b7876d112a587a25cc4b90611467e36e86e7233d090e03480010485463626c86850a56149c2cc918ca19f0b3486744b9897250d28b1c76f22c54f2e26987969e270b3c7d38d4919b2209c03e8f132a9a4f2c44d4ca999520bdaa4ac6bd2d1516be36f86bb0b5e1cf2a3fc8a31cca240421b8fc4a8eb492c6d8803490b71e543cc876f0eda20b441083cf01d2216aa1ed62f2afa50f4b4f447985ae11e233ac675113e4fb2a2ac6c912c9512eb1a8a26a88b0e941d9839b1659281e02d8a069efb23fc7be924a817302e450a5431977a2ee44618bb70e46397aa15d25f1b6d506e0de8aed27322bc23e5c7cb1c95504e8808b129a67228c7e28d3301e200d2797c4f50a5111ee2048f2e812313cc27a80130c9e024406880d330e6057c23d53e5802618ec2e8868d307a14ac25198732b2603429e0c70727294cae453870b26554ec6204973a9ff70d347fd5279a4f2232a9d3c06f01a1147627984cb0a3938461a888a70cf6004c16b8d031c2217fc0ae860d1f8600d2089c6dd0d7a2a6454b8aa119a235c453188cb048228d432c85e70c62044c8b08a470d3e04a4021896106ee51fa9d0c92f055e4e062e888849e6f1b2479b5343a4964c8e153885110f922062e48880a4572274c2b94df245600d298cc9171d7e492c47f4c1781e6305a7a9c6591ea54c3e2f386bd2d5e18b2440c91911014bfeac481bca5d321f47ae885ea59f2eac3fa8bb6a56f380c76052b38d863dd217dc2c505f54a863469220a5231bec959528b925e31bc243848502ce49ce1568024a4d3492c4825267a4ce050c0045267abd6050c07c509b8caa2fda74cc1bd113e22745df8bbd0e4655f4a568e388f8b2ef444f8b81111e2244abb8af70fd62ee40548bab213652b4ab5892d0f8a20d42bd857924862dbc3918e9928b62d6a921c8912ff51f1644f888f112255dc449801f04ae092c1d0930f297203e4004804d0f89426e0548bbd2212224c44881bd2ffa3a5c2bd805f2ba620d47da825704962d14b70930f084200d2821c88f2085415654b8d71153228d42f3905503da000c84d523992464af290cc67717f9482e19b82bb22ed47e6202902ca3eb32548e951dd8dee102447351cb82d224bc67551a7877a46d28cec793036a06b471f4f839f06003a792c67d1e49463ea4c8612a31b1364c2585d71a6e1e640119430990b23d464251698d124bd28b3cf3b2a4e49448b1c76d001d131e26386209d4b247c34088910c3a236475288d4805300a459a46538d125d641b78d570ca65c844cc956d2a8a0fac12790c70402004c7d7515faac606f2896c6e12be5390e0b48e42a22f1ea459849b3914a26ca841c121183541c66498eda941b151c9da44798bfe4c2428481d1223500a62f086b90c26232c0878611118e15ac1208961143a263c34f869d0076124c06f8029024e397c39f847914bd162e2628a0d0b7d00a62f0869f0d3a162c06f80290a7d40fe215835109093e9e7d381ad00e93a3e4528e8e8dab45c454c8cd10daa36142b588c6a06b4abc83b896123aa40a44724ed988123b62420c8411feb101c4724fe1925223027c2c6ed238e1cfa7bacc9d08f246ca7b4c3570cf646324d9c90d0b1e4d049258902839326cc0e447cba25a5b1a3e4c7c90f9620f441d96308817246ca2d420f858625144a089710816083a7a6c61f00f2004466c944d1a3a01ba04cc09901c655527a4c6830c3e004403745098cee1832281c5030a1218427a2c90922c53be603a889a83d33fd40f44e7b8dce4c6231ac3330c6921e622c887880a7001c0294e799186532a641c6511905231642688c49cdb001cb064e598bea5d9a381c33f0e053956455849e9c8f051cb294df38bfa37ca71fc0752761388600694949b1f09e490547138bfa1c4a16bc2d71b1d360607793429aff1c149d34d4fa476551a606c651259d2fee1688bfa8057001c01546018c023032699c5f32f4d345616a91a68bf30b348fa40118bee004203fd3af1aad01d62fb807e801f01d400740e981d2003a071c0e3001d03be077800e813b0274007406b80d6003a037c06f001d016e02d800e80a30144007407f8bf2003a026c04d001d015e02b800e806f))) (q (q (ReplayFast.packedGroup 6 0x26ec66883b3150e2cec4618a5711952a1e66883b323692a0672588c314af45ac28c49bba00e26ec3bb8a5716de0af46688dc9182227bc1ff900713761ddc52b89d315023564083856d1976237c170837319961a54543849b0e5651e2543c3ff13de334460889bb0eee4b3c66582bd0bea3f646ac80d70d6a1facb638203200e274c1d98a870d1222f430f83311e352a1e3bb888f1142227c3f193e90e0a1a2443c8a869997334460887eb13de0ffcb638203200e26ec3bb92cf089635ac665888f11221f8c3f3884b24123b26344861c9ad71ddc4e982e12c15332e8038e03199632364948c8c999733446e488c31c9e26ec6688dc913de0ffc6ac8107182215b4b6382bd1976274c1d98ccb066231d490e896102e23b2252bc44b19a20ecc30391ad236a06f44e990e31e3a2e324ddccd11b92230c4dd8607037a1c8a4ddccd11822401c43082bd13de0ffc65d8dc90ada356408389d3137625a453d880918ea5b1c3de89ab02e206840ee801d14ae1b666688dc913de0ffc6ac8107182215b415e8005148e1cac34c86d89377401c6688dc906620cfc4dd8d6b159e3dec9ad4d6b99a2372460887eb200e26ec1998331057a274c1d988c306e63c746b58b0916222c3c66586892226224458692830c3d35ae6b588a1199600ac28c49bb99a2230c30391ad13763c740de851893770cfc9ad89bb15a9401e6688dc913de0ffc6ac8107182215b4b6382bd1976274c1d99007007625a44b28961138225f44c780692722182c07080270ade291a803c2f105ea0cfc0b88bb912d2304c803528380be0bd40c987930f321dacb0850b193a6419e8338c74822b1e0408a4495892a42c280ac4970d3a33d42ae9011202917c61669309238217c2921d75d0741489634481bc9a9f48ec6a78ff10d69480617395b8987703cc61d45b38b661b7c39e431991324a5c2ff41c383860c62552c68715494536bb69554a23f5104bb65111884256c42a497129ecf1dac7b38792a1df3f7c39086aea11f1e9c5e65075a4a21db4c3950579f4e5a22812c07d19b123ce37188f2a00f26ac0d04c4b912e0ae46255005929625944ca8945092645d2741ce8311962f4a7fcd23b02424a0c2a895549fbb03cc3828cb09f4b00343b985a297b3094c5ec4f67834e06c401280eb19612bee4718afb11c93d3e5dc8c7b978a31ea76fc7fd296e231a6c9d075173d3216054876b19092bee57d8d929d9f2e4c3618b709b73172c26b852a978b20a45e2876b1b72060c0de87930f22135c26698710b46608c752d201006648226dcc829178a1dac0c181bd190b1e4c3c88a5909ae13342d14829905206f46dc8e9915ee2b645dc850116de32145db4e998ed6431c4098a590f2243bc3f34dad9d9e194425b873d1b5a33d2717cac114c62af45228a3b1d9e19442dc8a8d21b261ec8074db9923e447c1804db3a49a226a6c4cf910379301e269886493b71fac467486782c249da3ffc14500111f161678c73044a30bc9b245a38fc61f9c2d1855286031f14433868b116e22844498891111e1f144ed85c50b9623040619197180e06f4bfe8e971626132c02f8bbf168a2ef41808fb515ed0c0699e82ff0602003c0128d6f0ffe5844b1b82811e1d35be7d2885c980f1a2c45b93270d1622dc44f88a111822ef45a28b91162658bc5c08ad923a646541b38af68f8b030c34588c106b635bc4ed85cb232e22dc9938db91b12301c3e2953e9b13227c44991971ba654c46d9940b29ae20bc5258af7049619046c496bd1756512c55e4dd39ece06f26dcd1970186060c5e28af726fa54ba6cad6ab0735301e5e2882a93b71a2c3a8868b1182374c3458fc30d1622dc44f9262818724a42e88e2f0186008c2bd9808818738bc603868b125223042e88d950ea2030c0af81651f8636e401a84a313b620b42714e2f9252174434588c10a56374e061875a980f1a2c49488c10ba244444488c070c4202f42954c07925244444488e270d1623042e88c071b7202f4a214d73806600bc3944c079ae600cc2d39462978b301c3038bc519f306f45c84c07977a301c67c916b177e065484c8dd3229a3ecc1b78e2f162a2d1cb1c8af920ae2b6a717cbb922d642645898bbf032a38bc5a28cad880a32b4b154e2fa29a2bda6e9cbb9032a42645848b7116761fbc20288e515763344608941b1d32397267cc9a316d5301e5df8bb9032a1cac4d181bd16ee2da45b887ef276d2f165df8c070c0e2efc5dc8bc519f21fbc3618e9921322ee494f943c99f32efc30381950d2a42645d3916b0c66239455d8cd128612f165dc909917422f148b586c32879301e370872b2c7a301c55d4c859aae2e446428921173e07743038777177e178437086b919f2228484c8f25200a2d4ca908abd1576403c5228a3505820afc67a8ff90d3933e66428921173e2efc0ca86b90dc21784b248abd15762b0c4ea8a3512ae1a74589962f168a0aec19a8943053207146e991af1f7a501a642cb9f177e355c5c886e1190a3d3c51b4c85a00e2efc3bb81950bc21b8435c8c85116e227c4718abb146a1a7c34e85350a762e049128ecf201e0104c3d4c858d722efc37086910cfa40145838fdd16a5292e48f8ea524863b7c3544a1f923e490c46c88670af63dca4d1cc8511ea441c49b483b89b2292c05e8bda832b55f45dc8bbf106e06545de8e9d0db6) (ReplayFast.packedGroup 6 0x8fc1d988cb1e5a0af42b686070e56126c34c8a470766274c6688007027a0a8c24589bb25f231d411f88cb1e5a15b44b489ab161b1ea408a49bb8766232c97c87eb11860d045a48cab1e521ff45a38b430ed634dc3d38b388917122c58683f713752c36668813d1186084c97c8bc90ffa2ec417083732a1e1dac3f590b09377084c1518b4b09160fe458c8cd1076604f44658007172e1b2497c856d179240bc4b489c1129625fcb1591b524b227bc4e982bd066243ac12187af05ea321c440cac7148d122e668813d1186084c151800725f22f243fe8bb105c20dcca87876b0fd62a1c4f796c71ab2080c06b87e30fce214c42a9209006a3124a108bec854732d4543813d19a20ecc44082a31772001c5c88cd1205e0ecc46592f90ada274c15e8f2d12d227044a5897f05e227bc8da82428547246c198834315b226ec925842d054605a424549bb866e246c00382e11b4a2c3493791b52d952206543891b027a33441d988c305c20dcc794888106620d0c19b8add162e10ac0b49245295e5084925803524d216743ab4881800e04f41d98cd11e522e544e98c7508e733441d992f911961b244dd89a6827b2a1c00389d319a20ecc15e886125f2232c3f5856d027a2e4c3fd8cb5110231d41788f2d134e007453e8e7708e60af44dd8b690c16018c6018a4688e71fec2b684731376182c5b44e77950e334497c87eb027a32d4440915d1ced220648b833106862b64157888110fa214401a842f23cd39de1d989d3057a0bc402f9442937715b44f783b3057a26ec5698a469aab5244925413d827a32d61098bba827b2d1409e8cd10766232c97c856d10c227bc4e982bd0682373c52382f11e5a3fa490e817312ca487c3b287bd070600ec4a249bb8ece1fec4dd413d99a20ecc4658a87122e001c4f788c3057a35546558b3f0bce1a6459e837f0e1219ac65a83f71a0e1d548ec85c9027a5e326aaccd10766232c97c856d150e1cac003821313de274c15e8e7724b20d046e782f11e5a08fc3058d549cef2a1c48b8607190e382e384866b196a1d54051904c990f2a1c39580070426321c66883b311964be42b689ef13a60d046e78f2d047e355624d8ad312c9321e5cb85e7170d31764528f7c97272a1c003821313de274c66883b3057a317464392cf17262eb46aa88cf18ea1b1c364819d12ca2b4cbea4c87950e245c4f78849190e4c8c9344c8787ee10b4b63924b0406492447f4c5d950e245c10989d307660b8464381931d4231746aac91702d235526b5c76b10921f8a6aacbc306860cdc56c8b15085633aa643ca87122e321c217842d006a1724427887a990f2a1c48b8c870f2634be4478902990f2a1c48b934298bb1dac42487e324c229625c7c5a124121e5a4ddc9ef20e61ef44dd4ad38d3241ec0b89596950f0ecc6688a57191e2e7a52bc007172126ee1ba838289d7274c1d982bd0682373c90e90588427084c3f78cd125f24b3c275919713de295c3f58a8713761ff45ce9113171d2b1e11f945f02292a1e44e91971222508c6be884912020fdc0a696c704061f94aa585a1247a3172109ca5709d61fbc1098cd10766230c5da92f91d061ff49ea8bcc94af13ac1098cd10766295c5cd91b516f1295e2758cd11186465c54344eb842613aa3f7c7ef244a295a540c4db18c1295e1d982130fde295c8cb88c31a5e1a2428c4a5799a2230c3478e8293772e8c8898b94918b080c0c38e7706f91fbe3f78213177e465c00388a113a633441d988bd1d360cc45dc92f9119631d479487eb032643147c747ef8426274c66883b311860af44628e0b117a0cc497c88cb18ea0bc43f5819300be1e4c44a876b0c3e06f476785190fde465c4948bcc918b084c4e98cd10766230c15e888f1122227458e8e0b25f2232c3f5879303260bd498b805f169e187c4968bca8427274c1d982bd14ae084c34089bb05e2017c87c8a570426271446249bb842623144968a570d020cc446048c5918a295c10986811376274c66883b316924be479487fd0fd62d1c5a180110ed6419c19883b1117a1e4c44881a72a81231652b82130d02274c1d982bd1252230419882f100be1a0487c8c7884272a044dd8213168245a452b42139502295c4dd89ef19a20ecc46182bd1e724be446587eb0ada084c3bb88c5032608fc3cc8d6312d226ac00281dd2b120684a718171190e52aa462ca8119a20ecc6478a571376274c15e82f500be3c2c8b48b3e842733441d988cb25f215b479c8a8110c226ec4f782bd259e1ecc1098b431256487c65d840f1aaa2c42109ccd125f24b3c3d983b3119615b479c8c8f1502295c4dd8a5304262cfc4b4894b138225fc462819b2b122b4a462c60713de274c1d982bd09bf090c17a421399a24be496783b30fd62a0452b89d3057a0dcc2fa964704260bd402f86231d62187c34284df1f5e2314ac18021004643bcbfc8fdf0b524ad4113954a8427334497c87eb0766232cb238a570bea294c3d9856d1e72323c4dd89ef057a066c0cb878112d2252c4e089952b9a035c35886db1ad62b1c45090e1006e0384013841304265b1a6b5c40f20065b1c0248d6a958f2c14ac48ac69503334454095ab177135ae1478ccb804e0382540cb9f1756295c66883b306e6323c5c885f5057a274c97c87eb2506429a52bc1bd1376334452b8a81167d2a1e28c8e4a94af)) (q (ReplayFast.packedGroup 6 0xfdc0b88b3b16821a0c3d78b3d091614bcac2404999a24be41d988cb0ada00fc11f89ef057a252c56389950091009e668821301c24be41d988cb0ada00fc11f811513de0af45a583ff2d8e35640b8810712d2252c4b08a7b14aa066c5238699210e009c0ee86d8833708fc3c087bd1011038608a80e1007e27bc66883b325f2232c11f856d04ce0d1cb638171054607740cd921f0f7a00fc66892f90766232c2b6823f12c204f415e82e108e6291c5f590870add0a8e66892f90766232c2b6803f047e259415e8ac70546009c5234347807e334497c83b3119615b411f80e104ce252c4f5897f0426112c4e982bd081e127c563834705e2291c305974084cf084c08a8bc913de274c1d988c3057a0b841b980ff0da6041c7968ba506fe0cc4497816907ee39ca070c44b13de274c66883b3057a232c13380e10da6041c796824306fe2b641fb82af09be13ac5cf40e199a24be41d988cb0ada00fc11f89ef057a252c4ca85e9000a07745638049948e0ff4013800102e20df41c1841301c1009e01f8cd125f208fc1d988cb0ada25a44e089651352252c4ca89ef057a068461a95cd009203840138131172517a601f8cd125f20ecc465856d047e258413389ef057a1cac497816904862b1c5238ad919d60fdcb638d5902e21a64843849a8a5f4a0c4cc448b847e27bc6688c350f02573452389c10bd617a44a442659e5a0af401f8cd10766232c97c856d158e291c11f872b13a60bc430583fd0935090e01f8cd125f208fc1d988cb0ada04544f789d3057a2a2c72a83431ab20bc4796921f04ca182c12143fd807e334497c823f0766232c2b682a328a90bd600690c284871a6424d42358b923d744418f5f10dd00fe4e982bd07660bd408a89ef19a24be4465856d0222090c3bb803f046a252c90f899512fe291c3de837d070604c401d83fd01c1099666892f9042627bc15e8a47093e1ef4b63423593a60af41d982f519a2232c08892f91d4204f410989ef046a32ec1c181310076099436180e1132627a42978bd1081e0ffc245452f93a60af41d98cd1119627bc65d82650d9a0fdc1338ea1027a0d0c6e78ad909be0fdc1b995b30a5e42845a744df86862b6419b888084cb274c15e83b305ea27bc66892f9046a0e0c01d80d7197604c41fb803f0486232c08887eb04ce017c75083311186137c1a18dcf066e291c56c80690eba25e44c780e10d2a323c1328881961e472c582426584ca2cec28c852f855e13ae4978e4284cb09943c98791034e134c53495932aa9137e4e982bd07660bd44f78cd125f208d41c1803b1976232c0888ea1027a084c5e8840f07fe01a44bd89e70917127c1a3403f93a60af41d982f519a2232c08892f913de182c01f848b046a32ec1c181310d3240aa245c03f0c1604442b6852e8487274c15e83b305ea334446581110486182c01f806919a20ecc46592f90ada04f44f782bd12f225fc4c7894b14a608d465d8bb50706104c34c80e084870af466892f9259e1ecc4e983b305ea090c5d543fda36a01a2121ccd10766232c08892f90ada27bc15e8a53137e252c4b4899512fe270412195cd0d86122a133c1151771099644a8891113201d40d388c5299d04564f789d319a20ecc15e92f911963ca4817856d04ca181c26f86c9022a0ff417a411589be27bc66883b3042604f44308f29205e232c97c856d0d9225a44e082670d3226ac15e82e106e6291c08a81dd0f5253fa26fc2650c0e33441d9813d11964be42b6902f13a60b8427584df03ba0d0c5f58f2d0adf1cac24d44df89be334497c87fd0766232c8178f2913de2202275c37305c2230c668821310c24be43f587fd0766232c13286070ada40bc79489ef13a60af4a878bb10ed61e4c0c982f502220ff64a5896912fe2704121426599a2084c2b7813d10c22dd46fb89b9131e4ab45e883fd0766232c97c89ef13a60af400b84eb05ea182c031848b148e09941bf456f87fa334409e886125f21ff481783b31e52232c4f784df0ade2de400b888189d6041cacb826702e2468c4de44eb99a24be43fe83b3119615b48178f2913de0af44a58969158e26544d589c1148e0684133804909d515be26f8cd125f21ff41d988cb0ada40bc79489ef13a60af49568df712d2263c4dc89ab04ce122c178834303420004275c1712b9d122e66892ad0766232c97c89ef057a182c0318a4701c204c424544df99a20ecc09e88cb25f215b48178f2913de274c15e82f50222252c4b4899512fe2704121860b00c6291c2458bbf04cb1044209856f04c9122eb638d59199615ba1feccd1076604f443088cb25f215b48178f2913de274c15e91b50d922de44a5896912ca25fc4e0801709be0a8e66883b311961b2497c856d13de0af45698880827b27bc4e98cd10766230c15e8007027a0a8c97c88cb0ada122c4dd8c7505e23cb411f894b12d226544d589c109d632ac53e8f2904ce00ec1fe80e10d322c321fec02707fa2e4e14796c694fb2e548da8b7289d7274c6688007150e04f4151848b13760ecc4658f2d25f215b463a823f003a29f44b2872b0c0e126c5c98b4908e613ac4044b9399a20ecc09e82a31196274c003848b13763cb497c856d18ea08fc4b489c113de3ca45c98266961b2c34523426787660af41bf959704ce0a3a5c9ccd1027a0a8c97c89d3000e2a1c24589bb18ea) (ReplayFast.packedGroup 6 0x53b48bb913f261a452c41c918505162d9c4a683f729ca178c511925b040614f20c4c33d05be2efc0468db51e362a5c6498a99193a0d7c0c4805f1b3e0b3ca6d8f92831322ac5eb8ca703122dcc9868b6683df0b7c589833d05660f745df88ab17ae21847e5844b03de2494493496b924a2362493c8ad241a2a5c5508c9314c6239c1fb8f6322de2c9c59190a9165107be4558bd70c823f2c28c88ad15322a5c5508d09146a324c53188e722e6105c4938b9917122ddc5d3853719de39dc0f7810321e1249e3158b6b25662e32315d1731dba4062014cb27164600a459443dd8d0e01ec741862b18dd0ace16f8b13067a023428082b307ba249c3438e82924f0d7c22589e712d609346ae42b385be2c4c19e808d0896140449389e712d60f2c16782b3084209cc1cd496b9f960d7c22588ab0c823c6c5eb8a99152e32746688c9312d60f844f382cf130a367c03b8aa511b6336447392eb2e9d2a965d493471ded279e78d8aa114c62a5c6b88a99146a32744558bd70c823f2c4f38ba917364d1c5bc8b8b166e284e66186e91425279e5508a63152e324c4558bd7241a239c471917326a22cc45938b251646105c41f8839129a16e4511905492d722ac4988bbf241a239c1fb8485074a0f2c59f49278d0e01ec71896950c57135431242df96260cf4046850102d21a34315892705be008c2ac85cb13ce24bcae086db1ae60acc552835f05c2112c78d8a9712d6324c1b983cb1c86120c6c283f711ce49725cacb950d862dca721d09715c1361678d8a9919a2327446588c715063c2c564c6551d9d279e49382df0b96516a493c9271c850b7e3468c6f1d0618ac0b48b13067a0234280922106be3c6c54c8cd112d64faca8282df16ce2dec5c28b8926762dfa16fcf1b152e2a6464e864116de4a4c32a8c931db635c437891df178e02045d982df019d25ae54b8c931532334464e9287159225ac04080cf00be279c89b91d316d1279e4ee8c930caa57144f38b2723662cd24f3cedb05863e3489f86f113ce25b46fb8b94959333445cd8bd316f22f3459b86c3236a31b46c290530f360b0c1db84952de125ae6b889dd13ca2c9c591865523bd18ae346816912d63994b6e96c50e562c4c19e808d1e362a5c64989dd159218ac5df8edb240a45da564c16912d61a340468e6506be4fac7f5462b9e362a5c54c8ac913ba324c4f7869506be0b0c5df89e5227e103c9908c15010233f48c080cf12ce00b43158077132a2704512802502f208b4874837d070a0414876496bad8a2c4c19e88ab0db61c043828035199a25ac02791f717a65e2c9068b3507961084111925a92d70d7c3808705006a33340b486db2d8a2c4c19e808d12d63c6c54c8a9719a2324c7c688e3106e3cb41d28c6f079623249ac8f471f253cb677a8ac9a22e2b2278dcf1b15072a0c5684f1ba2e23c2e7d18ace9deb108492d8273090525ae4558ccd011a25aa767d14f078d3a0e71894e09c870f84046835f02d2390a73bc5e10d72197c6534e73835261ca732c5cb0ea52a960b4980100f62a940a58aa72886028402b4d55923605a46aa96da867b356419e8b129c87607c72143b3a86a226434383b29cab50d444b8f011fd5390e46b848d891a094493e4e3f829a1ca2718d43511320ece03d83b29ba71fac29687e49ab7246c38487549ab3023456c4ceb811a3faa666c1692541332ebd1803487d71a0c4868f7f24fe57d430e93bb1d120faa65ac9011cca54047e24cab9b4a015602a8fc4990f228c1e582cf2596595c7e242d7914e0d5c16b4c7583660d741579251040207e463a94b32bb2601405b8d5a98eb0d740d9925107be31a43b69873292d11e61a5847896ab19b45aa4c57837a1a0448f8dd298930b146664243912219fc121942f0c3d300e584865516152f1e6b88295010a324cae288e722e60c4c8934b93a47603acaaa4b3f96462cd48da8b26961b54f45a9866116cd2b4e7f28af2951728d429b4a7b8f222f7252ac225043a03bc0728547004927ae01780311b2a4ee24f4d0d9010a542a4f3d247171126f644a85ff137705fc3c949a98d063d324bdc62309b6134c7b994a892d3174475e924b1dd6213c01a81610ead231648b93191d7e213ca3a48819a1a4182437d1630c45202615783691de91ef607480248f032244341944300f2513236cc16906a21a3493680131eae611c0498db9004a048462780350b8a3f0cae046998b4a42fa305c34b22cd180e2f495f48bd73cec83a95268bd34bf40d2807488f3229c23c456f9f2e3d92297ca6909965352275c2d527ed137e16683e129cd127e2f9868909de38c40a0969289170b3c6f192c702fe0754019827b1b2911ce265861c87fb25bc93343eda18e204c3c898230ae65ba21d9c4cb0c410e0ead687050d610d1e3b58602854746ec39f42679752197c5bc4265831a315c10e83a0848719fc11fc8911a15068e0768c4083371e4c0d381b11c7d04f61b79759002601bc0d18024822b4eb448e95632eb201bc1f68f41004a0aacb834107a1022f1a070d5dd1059009e09e8027177d01263d08b64807f12dc312402799a2009c0ee803f255a0122013c02719a20ecc07088cb13a60b84c128fcf000a090c132403f804e33441d9821301c2232c97c87eb007e27bc4e982bd06e6077402486d3020e3cb4364837f2b2e0cc45f68341167e)))) (q (q (q (ReplayFast.packedGroup 6 0x9418682c9836a3faa10ac15d005213d401a82a709e650d40b1808d06be1734183847d28e622120f7c1ef02ba17ec33d835f05920a9c10a85cd0a52148405580b70af61924442847d2ee108560b185fb0cf660041af8c6f004a085418697710352192405593572eda3ec429342158bf619ec05b80a30a4e1924447920307de56420f7c15d0bf607bc10a82c9acc200d42e382c8842b0b3c1e5835f08425cbc92d82150446087c90a83072eba173405b8e09294107be16783cb09e613d401a84212e5e496c10f975c8313057401485fb000e043c33d835f115624c41598efb269e0b2427a818903de00d2164c67b0c8a02ac294418986be00a40ae8189056619ec77d81630bf602342798feb28820c1cbb68c6f0c8e135c4478c2b2f490ace01496610db6001c08788ab1262600419e835f05660f2c16796568567001c5df903905472af4684890f115907be1e596568313600433d808d06be02dc0518189217613cc0f0d873038749447f541898bf619ec322934f09e64c14c3992512695043e08780290cf602341af88ab0386367c0c48efa83870f840468077282e3faa0c4cdb511860784027410f87c225ac046802907c219ec1af810f02c6062444c889305a250d472a84f319b2192499b80a30619062608780290cf60d7c6cf80b7014606247e18c988313043c1af8d9f01460f84182815d011a00a496c867b0e4a191427981c2821f062408741c3b0e607060d68fea83130d7c046802925b20f8433d81e10312225c44c8893059e50d477d84f30c9202543928f99089215ec266848304a220ba0c4c08d06be367c03b8cd91fd5043e1f088da82170614c39876d037100a60c492d9067a2c4c0c483dd000e02341af82e10896140445581c317ae14644568a99193a334451a810f03820acc0f783f7085a10bc01a810b164e2ca459286dd0051042e2bf886111562f5c4568aa114c62a5c6b889dd0c8214041618fc9062e2e7c5c086e9010a07144b68a2d0592006408582a2859325b44bc88ad1542298c87880670e7e329c18941c5838a2b620f7c44b000e0acc1d2891910c22a845318a99146a334464e851911562f5c243848502a205741538035109e241436d802903de1cfc5b58f751719070648c800706be0f2c1678cbf084a07044b7815d01f20024162d873060d043e4558bd7115a2a845318a99146a334464e80070a32112c50d82c5021e00a41e582cf197e109406b839b0592120c0a8873f16d614dc5c642c984e648b2087c8ab17ae22b454c8cd1000e146432082e1089612bc1648b6716f62df465391b52652043c63683c6859322b454c8cd1193a001c28c82e108960c4c46588c718da2b22162ca9919a214644558bd70c820dcc16182b3058a12bc4639053076e200416f82c906272da436e8b6a858b0dcc15982c31542298c54b8d711532334428c88ab17ae19040f788c720a60edc40082c505bf2d9c164c01d14221592162c631100200743b48a110aca2daa159ca9919a2146459f88cb095e07be5508a63152e35c454c8a35193a14644558bd70c822e645c48b7714262e9a0e1c08d06be05a4346891b1aaa070c63785cb0815070e93e85b5091a121caba924b0ea907061e59594831307bc7c881ef05be2c4c19e808d06be112c28088ab17ae2efc0c488ad15322a5c5508c9313ba298c16281c32b7a588c76d82b3227e36440e08b6b16ee4c343738f530da61b44421902921e25b8a0e0cc9313ba44fc76d8d7122b657142ef8767129a25c450c81c112890aceade8d71192622ac5eb82b316d656cc5d342b391161b9c69483130c61070e4558bd7115a2a845318a9715323344684844b0566070c161853d074a0f2c4658b34858b22ac5eb88ad1542298c54c8cd11a122a5c2258501058a0e9463783cb0a920b2415988cb03860b0c59a42c9915a2a644f795e50586103c906837f0db6035c35942c591562f5c4568aa114c62a5c6498d0908960b145b38b6b05661b9c6c388e72bca0fdc1678c3b305a5b841ce979f2eba31dc2648a66858b14044558bd70a7a0b1402f8307061a0b3c16894350592063499b42c5915656f45eb88ad152e57146498edb153232742ef8d710a02185425b85690bc60ae416195e518760c7c162805d1d0d0c7e12d841522e600d447286db0a9e20dc18f42c5858e0b144b88c091892124425e8d828bc722b454b95c519263b6c54c85df1ae2277489f915b092a25b44a68c091416286426290d3038302140e0453d915a2a6464e8c4d038722b454b89dd19262a646688c9d22ee44fc0e18b7d174e571436a88cb118e5b7ca6141c3915a2a5c64989dd227e45dc5508a63153242bc4b689711812282c4c4853d15a22e2449f85650bca432c04581c28acb3274308877f092a15ac262453d915a2a5c64989dd227e45dc5508a63215e25b45058a99193a456c8fe85df1bfa1b9c24b8565178e1312159cc9316ce2dac5bb90710dce18aa0c4c08d031207861f0827120a23de20c4c08d067a36d416f8f1b152e324c1f08b13177e0d7c0c48bc117062e846c38b2f059e367c03b941718790626046833d03de36d416f8f1b1542298c54b89dd19262a6453b83e116262efc22585010566062429e8415082e178c0f0930d1505178e4558bd7170a2e8ca6c8b732b8a1b2c36794ee8a7b4614a6c88e685671a54443888b1bba) (ReplayFast.packedGroup 6 0x43bc2a48025036a01f40d68b9301d607dc65841b5913e00ac0838891031a223c08a91cd21de1524b2390c50626009444e81b729f250b4076943f2c510456083818d218a227444981b1036a091c0d58253184a490ca7c4107913e00ac44e88a1111e0e0c083823d10960c7c01188110ba60454ab887e7165a608cbaf8245067a00545448bea867b221445881f8822b0e0c083823d27d2224c44887dd022a03cc61f83a2822b041c11e8faf0aa20e0c425831f0046174c408889f005622744488b2d067a18841e3811517d50f1e44f956300550cf644e8893115e22cc44282ab049a093c1828bea863f0e0c083823d27d2227c01595e70a9250bc19e423d820e0e0c44f802b1122223c11e83c721de1abc3f08e59063e3e721e3c88f020e0e0c1e394c1113e00ac03c833c878f223c4088a650fc6156ca79423d913e00ac4498891111e4a9ca6080ed0d6a3104090833c820f067c0838b9e833f227c5c04107820e2ef444e8bbf0dce535c1c1889f00564424450889311224b3c76081dd25fe5afc55e8abb14de3344344915f06de5ddc46388c9165a1b4c36883a52a26187425b93770f0e43bc0c9823d006625849dc975f03f20aac114816d033e377cb6b438387060aa46d74383913e00ac3448382876f227c015889d1122223c1db80230a925fe45028e6d21de3e1c2d2857b18c627dc300804c876f227444f88931122223cb898421084600d4bda854f2ba90e0e083889f00562274448888f0c3a566c7d795d4820f227c0158891111e24746ab8107115e5c847d78e6d0d6a206c86041a387b6224c44881a286bf1e24012433d912227dc30f86851f5d0c7e00692128627224c4488f670362069c0fb86ab004a01ccaaa4301913a22844498253049a366c1cd842125d10b7e448888f0b461f8c9f483831a3a35fa0c1c8a103064fa2164c82d19c10b160079611056722744508893111e4ee4a86925a853f24a478e8459060108ce5df8b2d053e08cc57282131576303a14fcac51596084cc21423395ee2d148ca8e6683071a3c494889f123a465c41b91d102be45240c18754842b2bbc5688b3d17121ab458541ef95d62d8c5668b390d5a2c1a0f0caf715b226845de418391521a3c00a916b02be2efc44986db0e0a05340a58147019a325c6cc88eb157a2754a7a8183278d070eb7d907915ad070645288492682163c9344189828e4ffa087d5b7166503c681c8bbe814b1fa42d093be8053029401480f1021705a433d922081e300a4052810b01e231bc0b4867b011a0d7c7f5925103de13343b6933124fa0edc3a48efa81e302940b480290cf602341af8feb038603c2085c0a5005205a4046835f0b963fac26b80f18cf63fac928852109e607ba052c0a518de0234014810b07be3fac26b867b01e2173441689c730f214842be876d09ea155a078cd590f522ee2052c02906be043c05284f3038102ae48c9490814b0d7c087931b061a03c405580290cf619240528189038350d418241898992148c2b880bb0609043e07880ab004600a4046835f1156043c0dc84d7031213cc3b684b530f215d453d4189a86a0b12087c1ad19d503c6014808d06be22642ff81c10609033e48c94df199502ae014835f015622642ff830503525a52055c10b005219ec1af80f1021e0784067815d0e4a3f0c05580b72ee21922067c1e1021e00a408580f10cf60d7c0c480cf0c9201dc449931b004a093412381a9090607bc0a680f9042a1c920c4c1e1021e00a408580f1300219ec046835f012a1c947e1859b014a14841868233004a06240919251099a57aa119c35f061a042c046801f049a4f2412392670906395410ac3a108910786014867b011a0d7c77d830505925a52087c029021603c4087867b011a0d7c45584f309ea078410a8163004a08cc32397711ce64c6a119c0a32eda06a4186421586be08520f0c35f0e4a18fc0ae814d019e121c241807724e624c2078c67b30020d7c45180f10e363f1438e842d03c2058c012829f090a24642eb823309e618fca1a95bb01f60acc05b98730a56494427142b3a86a0c340d49554846719ec32480ab217507867e2842d0e3619ecc00808d06be121c2418919053e175c0128077019e0c3431f85210312070e92884cd03dd062696b81b881e3228c33d9801011a0d7c73780f10e26191c27a976d006a4944bd1842d09c6175c29580ab09060a7c8ac8906821700a433d80070312042c63781e1046617ec589833d06be070c0f782df006a0c4c15c88931df6192436d82b301020a9c24183f7062e278455e903a86270d7c0c4810b18de00a433d81e10466070c0f782df006a3bd42fd808d06260acc1538483050a0c7c1dbcd2500490c7e00f9703260e1ad475484b32daa3faa189c23318de17ec1af830729ee1ac216fc7111ff9070e046835f038508ce04a87150c890786014867b011a0d7c119410b8312043c4558007005219ec046835f0046042c49882b324fa0f2c0f0823389e608567f5925103df61ccbb680ce83c300842fd864526ae1ac2085c5cd005219ec046835f0216033c0f0852109e6447c7f541e1811a135c7f5410b9fd6008c010882d30f2135c0858798808b27bc1618c151f1a103c4f2913f22ee164c804802d008a01044e08a471dce0e1411990e8831300a4046835f031207bc27981e102c602341af821518de)) (q (ReplayFast.packedGroup 6 0x5e40429135127a2eac24e88f5220a3caa10cd5730c0e28d418a831702f2021c0428b4512f246bc0da896100d20bc41d38b910d7625d42af41e19fce2e020dac3bb2d81066e44f802b1242066c824864083472bbc2f38af08337068c490891d03363fcc0ca41a39242442444e8bbf081e3d8c596419b913a227c015807f1f962efcc2d937281432e445de8723014101fe8b5807e814329445578abd0d3e1a747c68c4280ff028403f889d177e22845a2962f053e2ee40cd891f1e2e31ea0cdc89d177e227c5c0802b17222dbc5dc91d315763344449888f177a3b7c8468bab15ee5d6c5e240a181423c745dc889f005601fc44e8bbf1142224c4478b8117222d6c5b78b452c5e1e745d5975b04562bdc8468bbc81431a3c05083671fc236da0c6c15108c102866db80a11d81060e0f08baa8143247400a807f0056227444f88a1111e02846338c691ac61e4c3f5818d1b32060c5de418d82ca2474347807f0056227444f88a111260634066938f273e21c471f418d801a227c4508893154e00bc79e94bc83072efcae494ad2af10286347892911820cc444e802b123a01fc44f88a1112629640c187eb103e02845ec805f1e2a0e847598bbd2b9245ec4364183925201fc447879103060934c0481b70b9e003426e40a18d1e24a400a889f114220b44108165036e0334050814b0ea9060e4948d3514b2247403f889d1142223c3c8887d09ba20dc0c1800d036e0c041198bbc80ff2244447868100fe063407087810f2234742699540831b01fc78e829f1d8103265c48fb515dd01fe3409109113a2efc448807f01922d14202811515ee0aec199861f00be0b4c5de41159122598a064c0c90d02224430f891f143e235446c90831495032634088910192187c48f88d909f62352064c07f005622745df889f1142224c44780c92eb6066c3f580a9032a5adc57d4107ac5e2d1456c8b91232a474a064c8f51b6d01fe1b68eb88057227c015889d1142224c448888f00fe3a5cbfe8681019252acb0880f3020e430412b825504960e6c08a801122d60134a5d8190822b5ff4ac682812c6e5d742658ec0820f227c015807f2ffa0324a5586811d2e45ac08a958d020e04f60618ec0822b04644488011289a34740264107819201fcac68ce48193227c015807f1d2e017cbfe9109113a2efc448888f020e03240c681a315ee0aec09e8e6d022a3ebc5968ee9168a0ccc4f883a70a6504f6064807f020e227c44895d300561a04bfe8c57113a224c2bd883504ae04f442e87d1050a5b84ab6413d80fe041c62b80c9113e00acbfe857b106a09440c68e970d02223cacd8a9d0279068e44f802b0d025ff44498891267a0d940d1857b27be493a0d1c365113e00ac3408891267a041cae98e9718ae2274449888f2c8e39b48a8800f0a920694a0e92551ade5eca0c6c07f113e00acb6280c900fe041c44f88912ba600acbfe8e9718ae22745df8893111e2bdc1d88b2d1fba00d411194c5022a15ec012825704ca5b849b682851521045644f88912ba600ac7ee80350446041c74b8c57113a224c44796471cda5404b4891110fc6152464b8bd91ade0132064c07f020e227c44895d300565ff474b889d177e224c44780c909b6066c862919d14b22f643f1885d2d2254c2083c89f00561a04bfe888f020e032400884db1ac6066c8ce8a5905bd041e78e889f00561a04bfe9759053e060c68f407f820e362403f889f0056041c342823f022a06340da81a30ca506d60c6807f020e227474a88a1113e00ac0838879031906a60379554831b01fc44f802b020e1a1411f811511ea442444e8bbf1142224430f805f031a068c6cc9503294a2af20d1c1a306bd063657b8bbd1f6a2d1203fc89f0056041c08a88f5113a01fc0c681a917d62cb48b483b6835301fc44f802b020e23d408a95890d0a224430e861f076e56442a780132d6906366c48106822b227c01581070d0a04540da818d020e06d444f802b0d0a563c01188910c3a187ca5584cb2c220134929821903520aca0dac89f0056041c08a86852b1e2274450889110f211645f58b2d036a08f430e41b5913e00ac342889d1142224c44780330b8e21c40ec8d2719e206d429084cb2eba08649b79636836b171c27885a72eba21fc12a963683572d048cf8b3c831b0d848be4115aaae22745df889f1aae00ac08388f5173e2e04373963d1576334455e89d514de20ac3f682a90d0a563c01194d72212228444988911b122bdca7c956b11920aeca08861d0c3e310425b84cb00be01341b6821911825114238825903260bcc3c3833515ad041e44f802b1126223c08381151aae06d40c687eb1042095c1258255177a06ac182830b06c24cc426982c483570654884889d177e224c57b81ab07422cb460a87ef157506ae44e8af722122efc06b81ab0e4e2cb20d5caf711260e6c1fb889d177e227cb538aa911920f14b5e8abd13c230440ca969f14ba442415d822d1122223c3448bb90c3e00440269637037e0c745ad8b8129b62e7c2dd8657010e275a0c6c1b5020e223c3c981ab022a227c0158891031a52ac269804d214d06d608a8107113e00ac44881b5031a52ac26d8bd5214d06d608a889f005622440da94ab0d12430211ecea921dd06d644f802b11223b220c6c88f0f210456083889f0056224c448888f031a431408a9647239a) (ReplayFast.packedGroup 6 0x3e4c3941159476291408a40c580fe22da05fc07f1c420d940d98c9b090a02fc97d9497061a50d4671879504ae13440628830892301fc84c867d1a82005424f8f24891b2964b47448583660d940fe820104ea481c6f18d8a88fb01fcaf4444981764932211c033005e1c8220dc82311b9105e490862e881705349b843f589b23e6c83043e180fe50121eec68906ce0d7a1e3c07f255102f626c8fb320ca3e6c05e8624878329a419743b78be6199a1c1c2cd1ff5003e007861e86bf01ec932944100e90cf60bf8308866b4dfcaaa431fab422e1218ec4d324990c4e41d918c862301ec1b193e32e790c0644c85e885db01ec1b181b30971013e26d804e85bf01fc64642d380fe5a02164d2c11c2a44ea162d76d019909964e794e884b31dacc118796831f55143cb4177ae2e2c02060c079024501763438624809f207c3cc402b805e03cc015800d02ee013c16780c0809f05dc015800d01e617d402e88c31aae3f7c6588d4f0a8a522402782c92816209446d405d82ee00ac00680f30bea01746a7861c80bb1a2402e4141ad7e2efa02ec17700ba03cc017966119610176015800d01e600bc02e82d508664c0a060c259260501760038fdd00ba030401580f30bea050436d8cb08283050413292cf031d099657f8633169a2e245e98ba711ce32546cb418f828259ec0c796bf08362c04a888b4e831f2af468488ad0c9e11cc5f4414197a2067c5e7970b2ca259e4abc40c181e632c40bb8423182e00ac00680f30bea05047ef8d4f0a8a188c30e82c9282259a412280c1090505de01585f50aa23f7a015c0f3196200ac92685f5029a052c1698fde8057493407985f502ee05341d18d81031e0994015889a84cb17d49268177029a03cc1d18d81031e061c44d80070bea03cca55861d0c461c540a5814d01820c94454405d81e600c42fa826500ba493416283a3111e32c47ef814b05a615546c0857503021e4a169c0f3073a33c42a496291ff2009202ec2d300ba591a169c4d30eda003413280f3005e4c0c167933119620b26006802f0bea08a47ef862322721514a05812128220fd2162d31510ca3602159c5f509a62194a55426581e609660a68cb08497025c6298fc4821f043c5124247813655520f0c7fb0ff225820cfcba5170e534c36e8007172d066ebb68646815f05540a982ed12c102868e48dba80ff066c5de807f173e02840578b44822b298c6d640af833e22748848bbf1aee2aec66880af022a078411ec6bd2ea5078608a8689113a00ac8848bbf11222bc4ae88fb4815f442444e8bbf033e35dc55d8cd1157a28ec03f819b0056227c7e5851926d24dec4658dc9074a0efc1e080af15e22da41b386512e525dc2057c07f113a066c050802b1576334428c88cb074a2cb444f8641146a3f2c45088930d3e1a7406b8561073a5cbc223812529022af4522819f113a44245df808521a22dba050c89f1702066c5de889d177e01fc5cf80af0d7a078430380a10bce112c015819b113e3f2c8848891111e1a2411e8b5b11ea11645d58bb90ffa38e4659901f106e14b43f09123152108f635e8657047a290c5228cd114c22af4465949523d108f615d86bd0cae08f42f38be72316473c374824715762b046688a631e72525483690a2848f021415d8d2922e608fc188897113aa25f44a2817319120bcc1e2806883c3028405785e722120aec225889d0056066c44f807f1f962efc28c81e1209e2e7c5b78b5b047a27a479398391c0237f4955900f092e34a476d9173047e2754522918b239e25c46148311128a0f0c0b982ee847f298431541e188b2078211ec5e724d6291c513841714be2aec31541e18a0201fc015819b0a32028405785e722120aec44e889f1f962efc5dc81e10eee1ff45b78b9f234a32cc9af8c0d00c640420f0c07f033622740158519014202bc2f391090576112c44f8fcb177e223c5cf8b6f17561944807963d1e4e02a46238dfc814300ac0508b90815f00ac5c840a195ee045444f889d00fe066c57b81e1015e00ac28c8bbd0bce112c7e59109177e224c5dc8b9f01422dbc7938a450c26375402f82332af60f2c73d40afaa4202bc7a74233946a334428c8e5f118e232c34f869d1006200408284990b1243d210cc9a31789078622c807f173e24ac1b085e7113a00ac0cd889f00fe3f2c5df88a1177a2d6c35e86570432078452f8abb0e7e34a407881511df9078641b819b177a1af41b0889d0056227c03f8fcb1126223c6688a3503c21a745db87bf1b96381c5d58b6f11f60b2210cc86111c645a455d8f7516dd078635e889d0056227c03f8fcb111e334451a8f5a833744240cd82c3165a01b4a64419b913a227c015807f1f962efc450819b2d7e2af40f086410432289a115cbbf1f965afc55e89e1148a19045c082330102289c5608a63177208aca908b6f173e18b45c886b9228e16cc5758abd14763f04807422b977208ac63d42338c622d443288b3b080a20ca115c36f257d086644f8b81123a22745df807f005622845dc889f0c823f2cb5f8ac114c62aec51a8abd148a44245cf8b9116de2d1432890d10d72357c04291472029078608a819b113e2e04450889d177e58bc450889d113e00ac03f8fcb177e5afc55e81e11586255c55d8b9f15ee289c52289e113aa227403f889f00563f2c8848bbf04322e445a292f71866))) (q (q (ReplayFast.packedGroup 6 0x297c39f90af089e25c48da897d04290d9637085e10d9a334451a8e07118e11a434e875d25450d561a785e10d9a01fc663864f06aa2aec94a875d1c0d0d5617086cd0dc24da459688e722e647741fb8355074a46d4559821514c625e4857896c86ab0b5452d848a842b17845578aa9156628ec5048a630c261a7c90b803b00cd07be5cf86cd177e045438c8b910dc24da42f0860703de1ddc57b8dc9077a2abc5548e3b1476324c504917323ba1a7434f858d12e2259c50789950206302c23e861683df2bdc0828b9f0d9a045438c8b911b922abc51d909908e904563038cf900ae21845cf8bbf0d9a1784370811506e607bc6498a0911ce238c8ab869d0d3e0dec51287bf26cd07be0828b9f0d9a01fc51b8aa9119658041d282cd042904565cf8bbf0dc21784082830f0d9a01fc596811505aa28dc55488cb074a07bc5748215869e0c1c02f937483df2e7c3668bbf1552231c465824114ba28dc37085e100ae2184082807f1e720d6c7838b390cba4aac7ba873f1576471c80041159926282447388e322e61a7434f81310b1a35a202bc105173e2efc36681150a4e08542ae81ef0eee015c5dc90990431015e5cf8105022a149c10a855d03de2efc366807f2c7a02a43b58af706ca232c8d68dc9074a2cb45a282d51ace3c0c1aa8d2d00ae129c3c843659566298c53c8bb883df181c0de864117222efc18786cd15ee2e040f783650ca214042b488e322e613ac5578aa9148a33bc94881da89d720dc366807f118e232c8d68dc90fd60e945968b451aa23c0c1aa84eb044657a40ea45698c0e06f45df88c30d9a2aec6688bb91dbe38ba2aecbbf022a181c0de82150a4e2e7c46186cd07ee540c55d8ac119a2298c5dc8edf1c3a2bdc7178b8084332b045318e1d16a638bc57542158c0e08547a78db6842b181c08a81bd0c822efc082834f05c2149c5cf82151a823cec3278652842b181c0de8b91022a149c5cf807f2bd207be3668a38822b041408a807f0cfa331a08ace03020a230c03f90a5126e3bc4a7c41058c0e33e45cf86cd177e086455d8cd1118e1b842f08a350d3a158446582410d3e04145608a63042a1ddc08a8493003a2844262865d0a1a4c4208ac1ef04322af451d8b9f0bc20454366807f0c22193c9f641ef84322af451d8abb0bc2085408a8bbf173e1b34303807f11861574308864f0cba548497894fb1ada07ba2aec8610d9a2efc66888c70dc2178451a869d0ac2232c120869f020a1ddc249801d1422131432e92b284332e7c5df86e10bc2085408a86cd0432157430884b70ad25afc1b6c36d0c6115a65df963d0ed602a43c8455d8cba2d6a23ec4930aba197426241038076040c06f4219977e1b842f086cd146e28ec5048aaf118e232c120869f020a1a742b088e711c645cc098858d1851085608a871917222c4c5cf8bbf0dc21784366847d157a2aec5608a3b19a228d453188c708d2232c34e869f0ac21ecc0828241042a086223ecb9f177e1b842f086cd11ce238c7c683f7106e2cb423e8a3714762824557869d0d3e231c23488cb0a5a035c3f583a51c9111f65cf86cd08eb2d6c7008baa86cb065471b846884332d6470e921e842b38045ad4115973e2efc3668607037a2e443708475302a11d45cf8bbf0c0e06f45c886e1165a4c0423a82190d1e2e7c23e8bbf0c0e06f45c886e111861b348da83a50d22050408a821506ce0d9223ac47d08b2199a10ccb9f08fa199c4308bbf0c0e06f45c888c300fe1aac10c8c81125615a4318864f165a11d423fd2b3157511d632786e10bc21b3447188e7106e0fdc87282ad054e11fc23a8f0d30f2009435d87eb1e124e1c554805f141238b409146bba98e21ea355c68f173e11f45df8607037a2e4437088c30d9a01fc3488e5d042a0454b5f468f973e2efc30381bd17221b8446186790d1e08646b696bf15763344ace91b48d1f11f43338bbf118611640c1cd6d0305199e3038f4e8ca71b343ae876b203e58f4c34939a8c7f001c642463380fe3972318c07f18fd18b603f8c808c57181c6058b908c4318845de43fdaa520f441fe4621923e01fc8864115957a045456040ef81de0e72300cabb146a2af451d86c50c26040c34f45fda3ba45cc60445e98cde4bd22f1c5a50656053451e45d781d255522e0ca3b231d16d6af48bc4843340f403f87751a22086205ec6850179166ea9391f28b2705fc0ea458f886a3eea2bfc02f08724c0a2bac76d0bfa228cb2f456f8eda39c2168c2d1252d15a6495856580fe335c5f5431f863e2e8a2afc11b24cd155e0318065184514f62ad87e48a674a3ca428aaf0d36289a293cb9f0a4e2e020e4c9490391149e37386dd0a47295c5df41bb885e06ea27dcb4906762c5a26ec4f71ddd1346037976d01a1132603c84b4816f234c0908257004a28542bc857b0c3a17dc3a88121004a02dc2b744bd89b2526469b44b9912a187a25ac3691605045e06681172aa912ce1ab95930655127e1ff926a83ff004c1ab824d006a07440ff8d0b00490dae049836a849b004c1ab849f004a4c9426581ff039e564c9d341ff83fa09340ff449f89aa170429543bf877e4b34555449daa3249a20c4c361122a465c03f8cbf2596321c0c492da892f046c68a4485a9fa17242e7886700690ff603f83551a5a107c1fe946a86cb0b3c183830525d610a44f581190012) (ReplayFast.packedGroup 6 0x121e19d82bb1532274c1788aa312ae2a5c4ee91af2e92259401c903689070cec202847f0e5a35d223fcabd158634244ab88ad0e72117223ec2b316b511d61898bab232e2e7c0038b9116de11d435c80570a4e2ef451c89091e2e4d5223acb6f00ae2ef448483131756385c9aa446f90aa3f12189c07f06262dbc02b8bbd12123adc237431380fe5a04189446fa02e36da189cdb7232e0f7403f9681062602f222fc7ab15b111665d5805716de01fc819913328260d9c56c8e4115ed10be36e9160885b245c216842f08b200d4237884f0b92220a22cc42d085e00d42e4924b122e1d5a227c2ad24ed0ec615d886886f7367466c4365849a340c01a435b80ee1a5c63443558a6a1b0434e42b39ed20a7e16b85fe85332a845318a9719263e12140c3490b9e172485f928a84270abcb82420d890621dc24341ef8da241aa09ec2d31675030e0618b44820f08947818f6d1f49030e0ec8681232e2efc0838bab01862c4c0828fb51772017c3fe8999199255ac04086db1a1e52b2061c10717560764340813d1a8240840618bb8827b041c09e9197177e076434082e100fe07bc5c8820d165a42841098abb23a62e0433a892924be22eca7a833113aa08ea106c1d9020e04f40f78b9117560ef48cb8bbf0d0201fc1b982d51f0208340828359177219d43fe8c13295a2e045578aa92af2179c5228a8f192628241fb8407305a238c1948037107e020480d85fd0c6e12644a0420d820e3b020f7d7fd1d2e17d47428faf2b2104f60838bab03de408409e8bb883df041c0ec8681020a56345c88bb7232e2efc9678c111552324cabe8bb9242232b45c08b13284a19d2083c1d900fe5a04083830f03b21a041ad90fa820f076416f9197177e0ec459681ef16263ed4083805f209a2e020f7c68100fe5ff42fa82b300224c54bae41d980ae2dba0ccc039062d06260af809301a5045601a85c90e0e4e22005c00b2ed9041603f8c7880af015c03f845f020a36dc02b807f3065041602b868b232e041403f8c790c0e16d2082c0570d1601fc9788057053e339205fc1d703b20a041418fba80af015c6b6810480af06640c48b9f00ae001c5c881150a4e02fc5dc8b2d16b62d141d6836483130414a348056817f04540cc8db70c0e066408a88c3020a015c0c48527000e2e445cf86cd017e28e20ccc6330209045602b8911020a01fc520410595ee07bc08a810500ae001c5c885e1173e1b3403f8b13041a0aec5a28dc9077a0ccca248aaf15622ad469e8065144e2a144ab81930cfa1d7474d92f117722b649448703053206640a984011f7236dc31f8793032a35e2106c11512ba015a0f7cb9f00ae041457b81ef041a24545d586cd16262d1415d939706660d543be8d3c86ab015c0038b910bc22e7c366935d0ffa2ee2106c1ef1756617c5dc41ef95ee04540828057000e2e442f08b9f0d9a0834ab281ee8467244403f8ebf29be3f149b5420d9222001c5c8807f0eba535c85c8d7d10921b6c7e2947f196a240413e95c90fd61fa4467852d225d07be02b8007172217845cf86cd144e2abc6e4891124562d1208ac057000e2e445cf8527022a07bc5c08af70ca21784366820d155e2aa45598a3b148a28245318613263a43648e7869d0d3e386c39f8a8d046604a451397ef1ac2040a119c65119ea4364808834e841b42cc5d541ef970207bc5dc8115020a149c02b800717222e7c03f865115ee08342f086cd11862c4c5d58b45057638042608a37147644845048aaf0eba3ab434e884925ba14b43f093a313b508365ad8459168907be5c08af7173e19442938057000e2e442f086cd1b920ef4315930f155e2aa45598e35147629145048a6302a64c7434e869f1bf614148df858903de16fcbf78a2d131e040a08acb810eee149c02b8007172217845cf86cd0c0e01fc461865115ee083408a8b45253e2d6c70e8a6114be29141198cf4841b041458982bb173e194402b800717221b34303807f1772244487e8eb716b64bbc45c8ad9168a0cc4605930f077a486c959806309ce34f452f895f12a5045632885e10d9a181c461930f1b920ef41198aaf022a290c52f8a3b069d0416082869116b6370c2938057000e2e445cf8355041a0d963668e331c390d5608286911b86149c02b8007172217845cf86cd0c0e230c1d28355122224545dc8e1d14c2297c9c58a3500be1a7c86780d71a5657221aac1050d22015cc1a942a841b01fc1ad8fcd177104562f086cd236a38d45578aa9156628ec5048a630c26184434e869f0b6646fc70e803b0926049c26290231416263c50e896d020614fc41e820d1cb5041608a8dc3020a0e9402b8cf30a4e001c5c885e1173e1b3403f837b14be0d5451b8a0906c90dee1d28007172201fc51a83658d3e035c6958cc72b910d561d28527173e1b345dc8e1d06aa0ef484c8b3886ab12fc3288df100be433cbf9434f8ca233d47fb8dfa822b045403f8cc715ed045602b80071722370c29385e1173e1b3408291b51552282434f869d1566298c5578a45147601fc5dc8e1d03de5fbc5128b2d057210d41ad811483df2e043288cf51bf607b48088ff6822b0ca404081150ca22e0208ad1b5155e29148e78b80820b3a6c02bc057020a1bf402b8861020a2efc5cf807f022a1c645c881ef069e0d5469f82e10dc21b3423f88e711c645cc8ee883706ca)) (q (ReplayFast.packedGroup 6 0x2e440298bbd10f21fa43f38837110e1fac1968031027e053421c8bbf0d122bec55d8cd10c3a132c26785d5113e082243cc07f06b23e04252868929a91f16a248b4487ab242484043cb80fe441a028c07f059e3e041ea83cb2af64d940288f8287ab21b45c8806d177a01fc1fb805310f222542ee80750be64d941d2925307aa1f1441b8c5f110e04fc21c8bbf11ca2aec6688a35113a495c2968571113e149c34e86bd173d227e3408752913b368c5de487980fe0b3c7c0805321ae597c73a8f832aaa052443c8887113a08741c491fe913b10a43f293d124a5221ea66919a90f31f7c21492530ae6188a436c07f0bea435c35a855106b121960618af6820f5bcc08343fd830e157c787435980ea1a24aa043218ee60b6a10cc5f305aa3e0486b809c80a701fc87f805284133c244648af3077a2d02059c0c315d1014e4338b6f01660ff403681bd1722014c10c8bbe816702cc84c8208856b2e7cb098b6e816701b405981bd1d31082648e8daf0167380c03f95e910ce230c310886d037a3f2c4328d4116de0ff4036891d00fe08241ac82d501660ca443c89330ed6553c3c840b391860b540599453039e0c8479f82b5258624cc047487997222e7c437c6b9147121b6484908100a5219e0ec8bbc90cb2dbc5df8b9107fa01b410cc057177a24740ca8621173e2ee437086b910aa1ddc84c84910432238a42ac0570c422e7c35c8bbd123a2ee403f8bab14721e7caf48ad887fb24841fe484b82a6102422e4053923a01fc4848052907f1a146d7483b857649aa41cd1630da51e7628e924d00de5db4712955502765a4a3c7c34122810eee1dd82f08da7188c4bd84db0f1e5ba2368c3bd068237344568aab0da61b4454b8d090ff6324c11d8c2708f6101c3ce483590161dac69b882b8fc2156c43d45e58ee64b9a0ccc03d0331115e32f8ca72b7217948044381859a3dcc3538b2a845f0ffc91184571322309c1178380904b0d341668f730d4e4fba000ccfd05860114000900888ff0eb439988e708fe4da23c6d1630f1a589a40fc89509b621ba2cdc76f111e1a5cac9834d0b3502be16183f915322a5c55189ef13ba255c6f2837d06fe117422d822f008202ba40dc5f9271a025c38d8c988ffb0b3c452834d086a1a9c695926706511fbe27a80348fdb01eca9147d191b60e94a5347bd8eda4f2a21bc849121620346f684371202502c1ed888f18aa3e7a3d5c2c112891e763ce86eb18111e7654c8a9719a2324c4b188e28f2f1f842ad887e8b831c4cbb6435da2e617020dcc3cb059e0c2c183835d03710ed63fd83b51555033e4518919019e3f144289226819f24644519229019d1e266c988e68ed317fc11293c48e733084a1b82231f891cb67819629028e1c9e08d80088aff051c2bf45cf9ffe5da214fc29f0a110d7e341834d06bd11ce03a84730b9d003e03a8473001d1c761a593e48d832a8c4ab8a9713ba2a644f783f90d811c66111876b1a891c1e93f91fb0cfe02dc30f46fd90fa1d2443f46c185860eb47638fbf06fa06fc89446bb85aa36542afc55f074518d61de86350576550a355d2bb0b451a4626d87908d1f0abc69a45f78ba221ea27fc223043a295401a854327521ef2210c42125c113264028c2686d744644b68df686cb06cc2458cda83ff1a1c264836b06ca004c0ff824d0bee17cc27f43658d0e0d921b5c15d06d51a2e0d9848b1e76114a333c1b306b6549a32ec4031811194e925893a8c7f363401446378abe0e6a319c90d114a26cc029429b94e63f420f2c3a7057a0d0455e8abb158627544f789571b9e0bc41be953508ba46bc22d81e502120974093803b053514d621a88a505aa213c9ff81f7028e14d218bc087062e04e400d4631915a2a5c67786d5185118ae1b4806b01950b6e16d97468c2f2ddc5ba8dcd1675173e03a861d0c3e13540398024801f01d400745c19542298c14c90af1ad108fe6848299047d00b601689fc82272a6451a8cd10d7a3c248bf8112863b0c7462545b5910e1d742c4ccd1146a4a9225ec687097915a626d90568abb22345148a2713ea28cc557837d0d3a233c1018dd2886f10e421b8035109e20342b48c510b4215743f24569901a223c3f1855d8712235a29ad489253a0cba275c8a329be3afc01a8fc51b61139e5518957152e2774201812b08b913067a093e910f512fe33b81691ab5122e34b9496814312fc5dd8b9f0916028484f8a97192632f45c88a9919a2181c2258df50db6536c2608bbd2c0a26da260c5fb1b76207426093bd0cf6223c3b7876d033513062fd8e230d5e15bca9d8fad2eda5cac3c844bf973e01fc72e83dd037a2d6c5b78b910cba015c35c86e1177a01b448e8b2d177216ec762448b889658bc850848b177a12fc5dd83dd03b112fe5cf844b2c5e42841fb85f909162ef45c0834d27d611345b7807b09b6510403a968889170d349f588271a9102865cf844b09162dbc27380a1097e2e4491a83f72c5e114485084c10d721b842fc806d01ae2e045dd869f206210ba273c48b16de0cc45de805717760cec1a28b130bd62b62260c3f719d2428225fcb9f09162dbc0508b91246a1ae437084bf177601fc48e8e5d17722d6c70e8ced14b912fe35c833b068a32f432f8b1315b2170455e40a18916112c0de8bbb06760d145898ad901421a5ca93448b85da0f7456c83451775) (ReplayFast.packedGroup 6 0x2ec0548f19017206f40368bbf00a62c4c1b98af7168a2e4491a80c881672424a3f80b308de407205cc07f0db6041c05c8bbe820f00ac0de8d928177028c31380a91e3201b401581bd1722014c589810511b642041d2940b121215645df84050f1204142028abd158627544f0895701762dac5798b510d8a0aec19991af0b9e117205dcac312ae2af44f089d5080a1afc35c8aed10660aec19991af05e2212c61389870e61028e0548f1900da247401581bd00a602ec84089091626041c0518af2820f2e4458986b915da028e15d80a2820b2cec35c8b40817724740158475018a02ec01581bd0c822e440298b1306e62efc06480a91e322d12064c2bb066635d460c874d1c322af455d817913aa28d434f869d008204bc25089451326040c1dd80de818b01b457b40bb805606f403f86db1f9602e674e89090166240a054c0a9210102ce42995088153204c0158921121201b448e81bd00a602a45dc8bab0f3e380c56c40a9962658cc051c22b162501463708b9e8057014c028802b106e028c05485dd0bea2e4403a8f032c52046c06b80b901664ebc1ea8c1b177e379c92b8afb0a5a424455d40b38172014405480752c5217d478180d7074a1cb45c885dd014600ac5de8527018a02ec69c8bbf019202cc92b40c98fd655a4c1640b3977e149c41b852d01661a92062c051015201d478192532c52046c44a805300fe03147a090470af60324312830305b6326c05f40c980ea1a1430c8bfb1b5d03163448051015201d4b1485f524ae3c0c08d80090062482403f862505fe22f205cc051015201d4b1485f51e06046c004813b0e5a01fc34080b90ea61d5449680bb24a615e42b89256817758a4781811b020d02a603f90d706b202ec03f8f8107321dc4054832d0fcd02ce92088e281531fac03f8f810152306c7a086890c3e017c0629107059e02ec06b80a3005620dc0298b1301662ef42938937000e2e441048aa914122e7c35e869f0f8a068a054c0bb0d1202a205dc07f0056014408280bb0fa60e7c12b8ec9099e009409090a6817701fc028802b020a181434480bb043a0094267861c81771dc43f384a50c3902ce03f919700a62efc4e28621059e02cc4e88c9311ca030c16e40b380fe1a241678053162602cc05d92f11af502ee0598621059e014c58992b915ed02ce03f89c50c420b3c05940a78b5216743a940a38056014403f85f321ae028c05380bb01d2041205dc5f30cde187403f8771094a128cad886490c865d6403c94431be602542d48724814f028c03f85f321ae00ac02880a7004a3ac405d80c9020b49343ed8db2819301fc05180a7004a3e043b884cf0a8e11243c884f3256d02ee0268f810ee2151cb2140a7814601fc2f990d70cde014410e861d1d620e2c44b924d094a55c2051c07f0be619bc01580510f9e448c3e98e4d1b660e7c054802518363d04128866f0be601fc30e8eb10996128c33a86490c86029c051846f2ffe22ea054c01f218100ae0288fbb00ea0e1c926802b0cde187426584d3256d00ae1c3924d00a23eec03a802b18023b22015c387249a02a4251802b00a23eec03a861d0d0a13f2054c0a90fb20e1c9268ab70176132c1698ec0805703241c3924d00a23eec03a802b0946188a015c0a90fb20e1c1cc838d249a225c03f80511f7600ac55b80bb0996133c08288c32b360b7c1ca8911186d0e5603f871f0b5621d47224105977a188448e8f450e3e176a064c0c900f2306a064c0a90fb21fac1ca8387249a0b3c44b807f00a23eec015807500a62ef40648a9d1f32241c5df94ad2ad62bda064cbbd00be1fac44b8b91162601fc7cf811d020a16941cb89071716032459e410580fe02ec30d88b7020a244443a871f0b550e5e03f84e5094616942cc861d120e227c3278bbf1e563c8c1044395870e49340288fbb00ea1a249d7807f0c3a1dd454e438780fe01447dd8f8106b100ae111821d005650b401a85a120fa59041cc929a815301447dd807f01520e1c1c5cf81009a0e8a1c3c0511f7601d444b924d0fd20cb62528ec8815301447dd807500fe187c3118685180e552a028c05300fe01441ca8397028a3e040548075009a3be46b3832d110e12e431186852a950cb603f8051072a02a477c875d1f025d745c8804d07160fdc0298b13084a55ec7588bbf15ee20ec5c040a980fe01441ca8f81072e435c3b985f50ffe00842d18387275e0f2419680a921390f2603f90d70be60e1c21285f5177e01443ff839508420f245c885dd0ee63e041cb80d718c602942968597113e3f2c3528a35157660b21c3c051072e01fc86b85f5072a3e043b987ff0042168c0a28053110e4efc05288711afa0f5443c405180fe21b4028838721ae1dcc112936508823e942f29501278a1084a848f6d123a2172220c86d070e4d94112877317221fac6188bbd088210941e78467282211945df8c2f0af220dc62f87570bab4edc5cf4441870e4d9461887eb074a01fc86b85f3044a1dcc006805110da0fdcb7984410baa542442980a51afa21e6556909c8bab2ef429388e888830e1c43682250ee60034029919710e24efc443832d1f110e1e029807f07960d647c0877107260e1c22088870fd2129491e438780fe0d647c08387079601d42ea80b910f203041384879827e1a24b4945d580fe0d647c083930ee20f2c03a805110da))))) (q (q (q (q (ReplayFast.packedGroup 6 0x44ad38dab069a02b478d8a99146a1a7c5ca80b18f52333a056c02b000e2e445e18bc92cf24964a758f28814f4c0c114801f24cd011e21a82d5000e029c10f8046814f52f40c14047808e492ca1b82d5000e10d41fe930b012602b405a80a70069011e04b82d5086a001c1fe930b177a052ca1b80b105aa001c21a83fd26160cc40b68081008e22b454c8a9719a235c40d18b831c9e050a0d1c081000e2e440cfd1cf173d050e04080071196397c1d282f91a56213c0a18034808f00ac0038b9117862e1c7e3819f174a179c7e98a43148a28d4a23869f0d3a1fec3dd8a471dba011c6e040b18056193c5eb8be901620fd20a5c02b05aa001c21a83fd26160cc40408b910db6052c7e2803506a60d3405880b503462e1c7e38b4b15fa37245578a451fa63f0c5f441a3800e2e44ba588ad152e35c47e98b3d15de393c6e64195800e2e445bb85190a6d060e1cd8727074503be92680ee827b1f8c27f87e0819301acaaa40c5805624043298906818722948eb40bd80562f3c5c4974b239d02ee48b849d118902ce11184312c9d02a62e8868d00ff492c3a8406d8d0e0fd202bc2c313c500ae02b8bb9005602a4169845e80af0db4036402b90ce01b46a1802b00da0f2c0de402b80ae2dbc036802b25e62efa015c0b3172200ac596807f162602f4ad1806c80ff01b403f8c8b00da02ec46f80b30e5600ac5968bbd018624acc2c40c3972202cc35e80a900562cb457b8b811772009c52f9146817701b403f8587016602ec5df8b9100da00ac596807f1626105c05ecbbd29e22bda05dc1a300d902ce5cf916b00d9015e0548057177a02cc036891d0a0252fa059c06d00ae2ef449086210056159459640a996b601b403f929e80db060c064813d01762c4c05e80a903062cf40158b2d00da02cc5df8d871582298c0628b49019201fc0618ae9157657a459c85bb0356195c3a1908b13de2af45228d991d66177c2dc86e903d6400487883af040a0df20c1c183177e02ce06482d30165060e05d8b1300562cb40ca8f8d03062af20cac0a900da149a0c1c0bb1626060c19980c300563acc4f0913b037e275459683a707f203247c68ac3032a255c8f0419580562cb41b781f903263a820c1c0c315ed032606480c5018600ac59680bb17722bdc5a2960915b2412c1898d208167031423a40a99c0602a40628db6815302cc71380c3015202ec5898183168a00ac59683f9000e2e4406280bd12122ef457b86bd17721c0c56c40b3830619e403f80b31676015c0ca40b38152060c0038b910cf201fc05981959c0a2ef2059c0bb162600ac59683f9018a030c05e80570d7a2dcc5768703159d02a60158b2d0306001c5c888df0c4e030c05d8eb3162602f46608bbd00ae572435e8c8f155e2ad44ea89e112ae0b4cada8aed16760ccc17880a90165060e015806d01862cb47018bea817702ec8808b6f220206f45c880bd0d7203145dc80c300da00ac596807f168a149c5c084750ca22efc5f58ec52bd216da064c0c300da0322062c2db05a601b406280c3019300aca7c40c5aa0e0b6a061c0c3123a0312061c07f06ce3c1c1e381bd00da00ac596807f14822dbc02b8bbd12122efc06180a11689030e0618b90818b01fc1b38bbd117a015c3448b6e818702f45df86e110de2dba05ec06d173d02ee248806d818a1a0403f88bd06ce2194310405383a6446a015c053005624ac0618bbd00ae01fc3178b6e805702f40618bbd005602ec029806d177e149cb1e8abb19a20f2c06440c3a666014e0298b44817b01fc31080bd01862714062c1d90c4102f60298b45017a188402b807f018a271457640c58c42015c03f8d1916dd02f605e80c50c5a2bda062c0bd123a2ef402b805300fe2ba49548b3a817b014c5a280c500da00ac57b8f71017a06cc0ca82a9172102f61b0807f017a22f2064c057005606f45b880c916d102f65de8057017a20fc5b740bd80da36dc3428bc48147060439d406d817600ac48a842507c1014e05180570c42014c0de8b9100da1ddc05d852710a9028e5b7805380da014c5dc879f05a62b62029c2df00562edc036891d177a1fd405d8053162601fc2938b9f01462efc2029579077a4aa457b40a3923a2ef40368777000e2e4448886bd08b101b60368bbf01462eaca838312814701b45df8b6f1756015c051831280db112c02980bb00562c4c46f8183177a188448e8d5700da02f41158183177a01b40299633162502f60c18bbd123a02ec03f8bab017a5ac20c1c0531626101422581a9157a2b0c4ea895703062bdc19986348307060c0ec802b07ba4b3a0c1c44b00a62c4c20281830353015c02980bb00565af45b796bf05be149a0c1c05716de2aec66888c9074a304457b82cf201902ee12880bb035224741198bbf1c06014c0c1425184a206a416dc91d10cd09462f481a99c0602ec67241a3922a389a0cac02b032a2ef496785d5177d03265b98f2116d502ee06480bb1779041ebb694b0817701fc33e92f10176546c48e9017105103260ec80bb80fe02ec006876d09a60f74b40905e817717cc03f93152eda02ec92685f3035102ee33785f301760134af58b55098d02ee2f9807f262902e615d9040814724745de402b8146188402b802b16dd02ce59d8aed066620cc0da819900d24ecc04540a98256100c93c40a38056219c01580a30166) (ReplayFast.packedGroup 6 0x60ebc98bbc82a7231c1048c730a31052e0158b190bda17bc2f0888b089659e48208afc828741ec79a40bd9f8a23dc78f40bba86e1ce424b8fc4814f00acbc98bbb168a050c053805b00ae212413580cf084a02f446886db15ee001c5c880bb2e962ef45d58b1317020cdc15d88ad15322a5c6848cd1148e26fca2389dd1ae23b74a4a8761100a1ba4165414380ae2e7a05ec84925ba223c95384251f76016c65f81b9027a04647a040a780ae2e7c5a28b2d019e001c5c880a70177179c5c040a7819e001c5c88bbd014e02d636e8b80814f015c067974b1092246402d800717221af40538a5f1fd61cf41579460814f28d434f8cd10b6a323c1bb8a4680af212402d80a7122e50a405a80bd00ae02ec015891724d22eec5de8b13168a2cb419d86c11fd62fdc91b9618817b245c95e4057816a212448b9429014e001c02b88c5111e22445a292a7017a050c0158b4517022c4c5dd8bf721362dbc121961882872ef454c8cd11822231c57b95f50e4502f6424891700ae54242e4895a80af02d45a2802b000e2e444248917285202d4053952b1702179c5968b1305862eec02d8bab177a0fdc1d6833b00ae492c01a8125027e02f45fb8aab15322a5c9468807100a27746b88a470ec21d8c16540bd80562eec6d0961880af212448b80b5014e2cb458982c300b62eaca148b81177a001c5c8825b00ae1b6c37786f311fe302444795010fd6554c29980dd21a5015e0158849122e029c5dd8b1306762cb45de83ad000e2e44a148b810bce0b0c1fb872b02861d7451f888d144a157402b8a0313ea2aa436486c70179050e0158849122e50a45dd8bbd2a021fac55596190ba2245c346875b0ea205949258f4128cd03e6009868d24c502f61d6845d1976173a05ac42d00b6245c42488d124d21d2c0558369199a3b0202dc0b5122e1dac424880b0fc2001c43d85c92412016cc28803508725e5202dc0b51092202c02d876b0fc2001c05d80f8816b050c0a5843700b6088c424880b0bca02b405a974b0ed61f8429680071722218405e843508720e241c98be3006a15342cb887b11e236cc2ee80750a3222b454c8a350d3a12bc7ba8fe2817b271c0a1814b086e016c424880b0bca1dac3f084ff015a02d4ba58007172259ac9048573249a1aac2d094511dfe0e74035943711220e94aaa8be1115a020454c8a9719a235c40a988cb017a2e9a0a9c143086e02b405a974b000e2e440cf8e4e8297016c424880b0bca1dac3f084ff000e109448c9261197e2344b3f8b8e81f3202c3b580f882871dac424880b0fc2016c00380f98f263a944e340b58ed6212440587e100b6228c65a81430ab603e4424880b00b61dac3f080b51146001c7e2890702964824bca414b91462124483880b00b61dac3f080b50286033c2cf952b1c5654ecbca40b5914631142f28223006a17fc7e280b48287001c06781430ae2165c2b78552828719ec43f8273048a0ac400985290a5613d490440f99b1e21fa05ac54d0b3e02c6bb6864c80b7202c6b540598056033c5a588a31092001c5c88b61174a3abc4858bcf1f8e016c483943709de2ccc5ba83ad119617845578a3b0c2212dcbca805880b700ac4518eaf12162f3c18780cf1696237c36d8fc511ee092c12d85f915be2bf4b3c88cb1c6a0cfc02d8aaf02aa054c5018a5f13aa257c39e85b112da259c4b089fb204e107414940ad80562eea053c9170381016e015800719a2009c59688c51f8e232a019c047086a0b54452800700b600bc019832f0a3e09ec1cd83a3140e046c07c4033812e016c0158047114a001c01984350d7609fca1b8423118a2f7202dc02b17760b54003843500b6029c05680471fd502b621a88a506ae4b92053d303014e18da02dc0ad00563fb4023c43505aa2294023832f00b63c3c610827b03aa011c056405b85aa10d44528047065e016c0c3827b07224c0a02dc02b000e0b5421a88a5016a0e8c7238183023603e4026805b0296095c418857b074a011c1948331177a188c0d196f30696050c05841a3914a011c714414b85aa10d4452804706520d5c01580b505aa10d41d1811b074a2294023832906620cbc5de80070286068c723818301f24cb49e9814b009a50dc39087470f2612e405841a3886a0b5400380310066060c0ea414385aa10d41d188a5065e001c0d181832bf6050a0d1c8a51c8d050e01588a505aa10d4194832f265a4f4ca1b847717bd02d616a84350746046c4528047065e001c41680ad016a050c0ea8fc5001a05fc0c18799006226f432686470a2a13e20a1c047015a046c41688a5118a0b5421a8329065e00cc28f828304ea17fc0a5887f0f3215dc0a185d30a26460a0a5c2fd0919050e2bb8fb70ba502d645288c505aa10d419780b503aa0a0c2119436816b229416a8435065e1dbc4dd40ad914a0b5421a83570651011e21a82d5000e011c2af839a808f011c21a82d5114a001c053827f286e02b498c8423013a18f43b68e92815b00ac45282d5000e10d402380a704fe030c13d80ad073a3b541d2930b286e2ef449d87470e120d5c0158331000e564c00880b197763c6c54c8cd1119602c453e40ad800e0b5421a8047014e09fca1b88a52bd61db405684230c7a226a056c047000e57ac06b82d5086a029c13d930b066209fc06194370db62ef44528b9111be23143a387091236)) (q (ReplayFast.packedGroup 6 0xe064e3885a86ef1a34b3b4371ae225b9a1b7c5e10c010936343824c86db248c7ea41f58bfe07d2087c10f0161001e00387fc86cf158c2c543558bc20d521b0ca6909650266534809886b30d342f8434b87ae3c4a1a3c34d07010cfea1a859a867b4fec319433792323692199c76b07d90cb648c8caa86270ccc95c4307923225a2017c02f29b90bfe2f98d3285fb0d2c31d42f98d0e244a16fc6831f550b7635c8e0085b71dbca0f41d19cc20742169c5f316a90b2e1b1868a822f13ec08b42a9980604ca13dc817068d09ae4858e8e842f085c0d14251aeae02b2125d7d10329090eb0c80ac847b2f9409942338d662e4210ac6b7172107464858d230a2d05ee04b82d70bfe142490c911b03a205ec10a827d050a225c53484ab0fd102a66818917015108ae26c86871a1a1872110c5a7265a217c142832e843f19342cc8da909f10856453809706ae0caa104c76d0ede0272102c09702f507d6bb680c8805700ac30b41eb805659ea0ecc02b14f5075e01589d883ab00ac5f641c780562fa20e0c02b29a106f60158692837300ac56f41a980562e920d1c02b1695067e0158938832b00ac5e1418380560dc2099c02b1631045e0158bc881c700ac49840bd805624d205ac02b16c102ce0158b86816300ac5eb40a780562dd2052c02b15f901c601588a880b700ac5ee4057a286109c65c404b86764832007c02b0f66015cbc980a7001e012c5dd88df1b56001c28c8b9110c22ef40158bd716de2e7c05a8dcd2566297c54c873f0e7a22b422a88cb155e2aa410a8a3b141225e4a51869d143a46fc249908880b31a74351813326f1012e0038b9100b6015cbc980a7001e00ac5cf8bbb177a1af4ba58dcd15ee3fac0158bbb0622339a007c05900b6212405680a5022e012c0078ce68097045c4248059014a17942ff80b309d602b407180a72f26015c02d807100961dc4b3584dc80e3001c28c82cf188a228ca848035120e466436d80d7017a06545d98a511a12060a025c84900b202942f285ff11461c6c02585990161012e4248059014a045c071871b0bca17fc451805b00e230e432384f50b3e012c270857d034501c638d80e3014a045cb7b884900b217942ff88a300b636cc0cf802500e2068e92982cf2a9a0c1c0fa887e833f150c2be85ab0a2a11aa007c5e50cda003a08bc02b00ae5e4c053844b1092038c05680a501662ef408b8a992cf622b4487864f00b217942ff8b9f0cc61e745ad4117800e2e44668823d173d029605680e32f26015c053805b022e067c5de802b089659ec5cf80071722029435e89df14062a64456864f0cc62cb45898af716b63794a248dd1002646220cfc05b00ae5e4c05380e3015a045c225800717222eac0c18a9919a2066e5cf8bbd0d7a5bfa0c1cb9f16261e847a88b5b02970c445b741179756112c3d0847c821f0accb2640b381c62124a1b80b31f8902f60038b911f8a02f41119199074a1f9406b88cb0a5a464c35040e380b602ee7f580ac814b33440038b912b92323c5948a8715e5016601580071722016c02b9793014e1fac05280591e822eecba58bbd02a62abc5598a451a12298c4568b811fd65d2c2258331173e2eacbab86bd0f42473c03b842f16b602048ed4059805602947a08811101e1facbc98057014e016c42480591776001c05d864f01c6025c5ff93ab0fd2402c087964d09de01e438d8d4b0c49043e45184f509e64e341e040e3921e03fc0038b91177a054c5578aa9165a00ac4f689d508960eb4071810f1d6659ec5128af717561df4644410fa91e4c4c15c810e81c70eb4225888b01c6523c989810f8766552c101960906f9038e0038b910bda17bc44583ad0c0e2eac589904115ed02ee0038b9101762ef447781528177112c7bb809711463abc00385f9069a01dc98482cd11ee402c3f493ab0c9a0cf42ff409b8c3e188c336921280b33d043b9877100d61dcc3b8976d1e82225c3b88773112a21244518059120223fc7e28277267e015c04d8bff022e4a1428d8882813719ec84240599092015cbc980a708963d040528895112e1dcc3b8809b0faa228c3f5887501761c6c48385ab2a5613d404e86470c9e01acaaa811b0d4e3ddc02c409b8136038c06440bbaf262ef4015803510ea21dc3eb80a5101e3d0402b80a700b6212405d843b2c9e3fb205dc02b000e2e443f58153155e275455487710ee6225c44a875d01fe02ec5d88b33021e2c640a5948500e2035c8a640bb800e2e443f58153155e342405d8da682a74a3c7848b28817700d43b88773112a228c32780bb11ee066a05dc64f0fae1dc43b9828703ae02ec03984b88177193c93a8f052c9902964078f410fd6029c02b805b1092001c5c880ad02a6311427580bb10ea060c0cf81a32a1200d40528fbb0446225c3b880e90745068e32788a30e36068c2f993951cd2191c7d684f718c65db20d1c64f2c9a13d438981c6814b193c4248c451146015c0039509006a08844838223014a1fa425584a50a421874b264153815a3d043f5979300ae029c0038b912e96054c44b87730ee21f5c07483a3086a068a0a9c0ad00ae5d2c3f59793014e001c5c8815303472ef40cfcda7030f2a646688f09173d054e05680572e961facbc980a7089621240038b91114a0b54a1b84350b1e1b6c0c18153155e291468488ad06620ca40408fd31701) (ReplayFast.packedGroup 6 0x100c05d45fb99420c022fcd21111c61b845be45f587da3fc41ee458ba25a2e7a232c8d908ca236a2b9c58b0ae62cf204dc09b177d17c61c4847708ea18722f4c8e71751070e36e86e1171501f60e1948b00f9070e1c181c28bb756143d095f686074d4c30581ec8387070c46d981f06064d4a2e9c07b0d0657d42e7c4cf0c49162e37896488ae72e0c5858b85080a4612181d02508050c0665e91d316f9070e18180ad00920c0c05685730602070a2b9d4930606236c46c819f1a26071c05683612d123ebc5cf88ad0ae62a5c64985c50b1657ca181c8d90606067a024c049176917166cc85b9997a2e7a2b9c1570dc23284b5f456980f6174a0c7cf7307ae3e9c41384db103e063c311407d80fa4d4a267c4a724250d2e1c8847680fb3e9c2018839069601f466c96e911b6136c0c74303903a3e9cb7484031072236c010802306063ea2232cd13033d0d862e285cf004216e416683312aba01ec2328383292615a418081a50c4615cc26795932aaa324406581f106c20c94452955b088a03ec39083e08ad3171403d85d3015a15a40e145d5969e0d1457145d389aa01722e7c5b9059a607c1af860319c917162dc8f7307051706a4593528b772fd42db45b9968a2fd405645b7a3862d0a0dcc1b917e2068a2dac3892bea067cb4488d50af628ba2d8c1690d0619a22d5c8991122073c6de413982724ac22d3c6e318111006200865c890f0d045518957036a121a277c4ef0f5e1a6471545a5ae320dfc592409b997a0e242d2809b1946239c47286db07c20e44abe409b91ce32f436d809a82333ebc311409b91b60e241ee83e12d7a09c482883930232026ca8145a58712237c0cf825708871b6c473425791aa236412b83e108860f722d1c39907c1167e1c887e68b3b1b0c8dc459bae8a20b22ccc0ed0b2e3e841e5459787261dc43f044859362121204ac15d012912fe00981690d1a246c25f85428aef19dc2bb45918ed605a42a484210b220f34bd4459182d2163c1c8941100d600922c7d5b124ae00d41c683c107c115261cc92570a91162e36d83e08b0f161c3f045898fc24a9c2c3c391004915de88d874e8ab70e2425984c70a51002e0b4855b001515964718a750e79095600992c304aa0802035c0ed26ca048c1c6806b041b0e4c1f640d5905a058c1e7820c801719ec0098565012a035401a800b0242313a2b8c0e707b9025604a85658cf63daa2afc15d1cfe025412b97cd029d157600993048ab7004c2e2868d1f861d4a2a9cb1320d202b22a8c919055e49847ae978c8a9f009407683dc8a930e341cc83bb07c1151ea268079209908fe54b8c930dc21af411f454587220f822a1c0d3266a1d52262c3e5018d002e971800a82af03b41f64129a37e1cf43a184c50d9e04a40ab45418bce196490891732522164486e8c7c8a670e247b0406d802601b216dc42107390ade3278532850f0b541d180f3079600d416d81d3056e0a1a29ac6730a69014e4538649065e191402985fe8a6b229c26385ff0c920824780809c8a67004426e452d8c9e5502294c3cb07b9149e452890318ba213c9c6451799c6145a290c64f1e99147e2ff80972b8513e61a693ea895b191425684f885e714a42d39262854324bc34741df854e34d4b9141d58b920eec3ab41d1873a22641ee4083a30a2b0c4ab85e115760bec55e89e113aa1fc43f982bb03aa4bdc6198a4720e63ef42ab81d1184e0bcc49e899d158e077c0418c70848b091415093b88a3710544b64519925e0abc0b08d3524ed145e90185d1301114564478c68895712ac82e45138476275431a44ff89b213fc343949889ff13640ec44fd914619ec04b84971932147c4d744fbb0f2480ca4f44f79a6e0abc540879089c31a74818873e89bb38acaf884ee89230d34248439f992628943da88e2850b133406381630c5509fe44292e910fa0a1413f839f073603b444b8dbf195d131e3b78ec289671db472b42038ab2080c3e344af87965552252c07b26261e345ed449d804a03a40fa44978bfe170432342038406502c1cd41d18fe61fc44b040c39216074429a80c2892317e498492512381028e214972f014511f6327860d01610f1e1e38397006911de1f0958707d911d67f88ea92c1e0f72237cff10ae63ebcacf83dd2dd23edc08d8eb488d7108c1ee446585aa0f5c7fd445f922e49a20f6d11521ee2b72044c5830bce13b450c898d011207b434f445989da019c4c18a1880ab242c02a81d088ab0be441684bc858f0b1c6e08058889317fc3b495091e05110636185e10b11044e2f38a9902261fe4a2343398bc2436c8da41b997de04cc19c81b888770af445a44398d1a5efc12644378d060e241b64435a2360a7a1a7c6dd069d109e15f91aa80b3222c02c40b7816e47ea20bc6e710e50dde2d08376827b179409e44039f4e1b4a0adc34d02b50cfe3b6833e87fb1a5439440fd8d2a03f2004c69500110fd634a855281f71a5407d43ed8d6a2e421f0c6af17210f763588b9087ab56b45c843cbaeba2e42075c0eb1721039e0738b9081db03b45c840f381e62e421e4c54517210f1e38a8b9087831c145c843bb8e022e421d7c6ff17210e662a78b90872f1c445c843958a822e421c9c55117210e462a48b90871b48ec5c8438b8bf62e421c4c5f517210d3e35c834e81230d8c04843878cf65bd205bc0b724fd))) (q (q (ReplayFast.packedGroup 6 0x3c02d40d99292270a01cc3a7115a2a6454b8aa109ce121c4e989ef05f641cc4ee8a630b5e0bc46198039041d02ee001940100b502be0aa86bf085d000e5df8191015e140403e8009000602b42f983891bce01d444c88912eae4fe4ba581a7115a2fac54b8c931ae2239c7718fd307ee073c8f54003815a2d1403e819100062bdcbab860701762af455d8ac313aa27bc4ab8b2d057a0ffc1d38dcf2a6a5c6c178837d02e2037412e912b12f226e449e9073051d02ee004819100060144026cdf51659000e02680af000619b430f819101762af44ea8b4500fa5d5c02f819115ee398c59640bb8db61e94265866d0c3e02ec77188a721c201ba026c0af00061e94265866d0c3e064405d850f00fa00241ee80d729ee01345ea80e70c1a1dcc10d84651d6636649e183a5106e2cb47558ee4800701f40049757032202bc280974b115a2a6454b8c931ae2071c06c83010bf205ac1378003163e2cf415e84132936179c86e8a4712e2285c873400384de238451a8df5164a526c2f390dd000615020e3c07d00125d5cba588ad1532064454b8c9313de57cc0d5c6db15a606acaed83dd07fe5c7a0c8cbbf00fa0024057850106e606446f380ad034f0e242f985dd2eae4fe4ba588ad15322a5c51a8c931ae233bc8b988e725223cac0cac9710006285c27640038006126480d4191815e0024343920f0c3e502c03c8464831f0f2c211930282d711bc5a040b7968235d458740b587220fb4059c59901e64fa2057cce70159002603e8009015e09ac93f833d1efe47ec48689b31da600944178121023e02cc33f84a881673b4c05a40af815e02cc05b904c816702bc0b587b9016505ae21b8683124610342e8875b02ca057c68983fd0b5217da059c07d015e48e49fd843701661a0c0b58075117e02dc17a416b809201f4bab816b28062dfa0b5c0af086e179c03e93fb247208f4a2180791a2614c41d2805f02d6196c5ae8b5916421d7c21d417f915a05de54b8c932be61bc45c040b383462efc05280b3165a075c15e849e82d701f44568a9719262a644f780af27f648e406c816b0bb6239a0b5c6f1167a2c9485a83a707fe5cb434d85a481b32bbc3788176816f12ec75388be815f002403e80af0cfe14bc05b8895112201d402d84d90c4a5f6417c837b2fa60094a0785cb02fe4c7cafc83772d5502de0578f6100b502be056800926a605ac44a8891113201d405781ed06ae073c0d3832b064e0644049844504fa00d2057c16b26a600240f680751132224444a8357039e069c1939637238a07e2004c0af24fe47ec4868e0b0012344c08f80b70cfe346a05bc0af23f649fc4868e0b00123a9c6f591fb0d06173c1f54009815e24348fd8f7f24fe295c004867f08e61c1c05b86250972003444884d909aa3a248928025105e0fd408f87550e1e53349ec40b58d065692004c0af23f60024409805a801302bc48691fb0d06002466c88270b8500261f5807511321a0c48691fb1efe295c03e882f0d523b842bc8a150ea2057c386924b0012542462c40af8d0602bc05a89230ba21d6c0b28d1311a902d6057805b1ec2136417c8cd9112a0762057c68300fa154c057923912464fec21b8eb31b32063c0d18133016a2efc0528195165a03649fc836c81b30e9c39591d30de22af455d8abf158630644f089ef12ae021489d953506fa117412f80d901ee084410581511b82210c2748e8b0b29063e0c785f3038e2d943d089a91769071e057818f0d0617cc7a6807d076e071c11ed39d15e9063e05793fb1b32063c3dc8048831f1ee403e93fb1d6610dc91c8683031e071c30f8625099e22fa0e3d3fb00fa3acc491855300be01e46898531074a3ad417889d110fa324c41b8c0e831f43548a240af815a02bc2f9816b8d063d349a940af815e05ac9a9818f1b3201f47599051074a1ddc2a989a907124fe48e98abd15762b0c4ea89e11a1227bc4ab88ad047a196c18a8b3915d62d7c590948d04620bba0c7c8130ed64144348940a82d71a0c9a98bbf00fa3d342a9838927f215cc55e8d09115a196c5ad41478ed6204c0ec40afa11e2d9203ec07d1ee6063c2b485c1015d04664528329065610f4962816b03e2032a057c07d1ee602b42b4818f0b6e01f47b980ad292615a403d818f07ce0f5c1b085d3038e02bc166955d069a22b454b8c931ae20c949198819033e051c2ac83f708de070c08c808125da17a208cd0430652608c4488118864b0d84056807d1ee6063c2b494930ba6071c4568a9719260f5c192834b0b6a11ba2f4cb8b1bea2c922dad12d177d11be5d483ff16510d2e54b8c9306020122192c0af069a55742e9807d1ee6524c2b4807b031e0fa41eb83890b6a0d2c311882308de17d41f08c9126ae108c76880cb064a07c400a40af80fa3dcc2b480ad2926174c0e383e707ae0d846cc80af2466067c0a388ad152e324c2acc301177d051e40c838907220f841f68423028e4fa48bc40af80fa0f5c6cc8f730ad202b4a4985d3038e063c1b080af0bf60122057c07d1ee615a405694930ba6071c03d818f0ab20f5c1d28361071216d41a58623104611bc1f086db115a366454b8c930bd23b8c58e80af166d174e03e8f730ad2063c2e988bf26a517c6aed95f28807536caf9434b871202ec1a5861e87672f348e98b8481770e242f8861e80fb01f41d987ed00f6) (ReplayFast.packedGroup 6 0x36640018b0d115a2a6454b89d313de324c5b788e7181e2d14596981f02fe075c57b4049977e005c02485d11246000c03e855307a62a5c64981812be61b6cc20408381e60f041ee40498092000c03e8553161a22b454b8c93153227bc4e980832d7e58bc5b788e503022bdc596817f03af0e9c0f44181a7f6005a041cb3b168e2d0c59e8b0509622ba203ed81f002f02b400b8c1c809b20941ac882709ae48fa00bc1810106013402d807d1bb60654409876b002e431c29a88db304613cc27a8ed307e906565df86732afa2d145968af704a2399c1d382bd157a025c1ab801312a203420c0c083032a123c0ca808300fa016c02681810ed6204c33984c711b6431c3c88ed32a8a1334ad4811f00260b120cac05b01060ccc0c0c0831b32016c3bb8c1d03ba06045df85531d6655f44728abd157627544f78af7168a2c4c59689431b9e0e9caf6418180fa05de165805a8107016c03e8195183a0134041816f85aa4f6c2188434810701f402d8181183a2efc5a28bb92afa05bc03e804d00b6000c5b794090ce61cac0018bb716262bdcb1782bb11ca250c55e8abf037e27544f08a85186602040098db9281605dc04188db04be075c3a4924d099a15720ebccd904be059488d80cd1e2a5cba0bbc3af01ea12ac322416f80fa016c1658c1c809b01f402d804d02de02b4bab833f104a209c26b81d882df02b45df800303ae05bc5b7817711f905be0eb805b02de204c03e88db02ea0e947b981a111fa2a6454b89d313de324caf982492bfa0a1c58f90c91d410a1e47e8a971926399c596424991c22bdc0f48b2c8423079454c88e71cce274c4f781e883af016c0b7819500f905be5c0816f00062dbc8b88a9719264284b5e416f809a016c03e800302de2cec5a38b49167a45c454b8c9323de215c0eb416f80fa06845dc82110a020dcc0b7421180fa016c02681a110ae23f454b8c9303af5024b1e96bd0db60fdc02788db07b2502c2e584d70afa0f241ca800927ae0a1a0d0c00316dd013602d807d009a06062a982cb0371013602680ac82eb172c26b8210809b016c001828f02ea01345a78b7917162c748b88a9913a62cdc19990c705b22c02026c17500b601f40018181157a3424456821716de01340d0418182ea366402d828f181e3b8c41b86db12b21dac40987e311b609240eb8181218d0686001805b051e05d46cc8b6f10261cac5c28b17166219548b882c311b6483454c8a97074a1be44f78c9313ba3414773913f01ed05d60ba8bbe832b1dac4098791152641420bacb45051e016c0d0837300fa14040018b6f02ea05be5c085e122e21bc454c8a9702de28d464995c51db2239c420819482eb2e149e68175076501363bb8abd15762b0c4ea89e11a1227bc4ab8f1b22e2481402682cb15dd0a3e5df80032afa2dbc13ecb812c5e05d4472425f99b20594066875300be16b46a6918710d508f61c583af0c8508e6230823908b908c62c1858502dd086e60d81c700465ba2108c3910af9083e8fa9170841707a473341f986763b1a00bc8a7071603d41c9801683af1dac4098597038e0e3407583dc83a317842619102810f1bec043801a838f306c2c341ab81da4d920d0c76b1026152446d858f0722502a0c8c3171e6503d61d7838b07c101f6ad780ac809f336446980ed03a100261c68528800702b40018009009e37ac5dc822b28b1013e00480031bd656ba01cc3f9074e22b401c8a991542139c24385ef0bda27bc53185af01ea083a026cb2516160e9c6e783f91f9229b4118403b89b21a1c1bd401794d2359a004cb450006005c40e84bd009e00ec00b804d177e000c40e807d00125d5c0c889d1152e22b4327974b165a00146e784b3098e064cbb694b10f250646004809b9926162a026c00300fa5d5c04d804d177d026e1c485211159013603e8009009e0e240018017103a236c0268a971926026c36d95f281373b4c1c483dd07c2046c7d6802526ae19341298514809b5d5cba588ad15322a5c4f78c9303560132027c003002e207425e8bbf0136013c370807d0012000cbab8017007606442f98b5b0cc622b454b8c9302823a4c3b684dc832320740c8974b115a2a5c6b88c9303862efc5ad8b8108f617e446d982d0bce43745f39173281601d44b884db02e21f420c8d74b115a2a845318a971ae2324c54c89d303862efc5db8b5b170211ec2fc884320da02bc5f39173185225c41dc88db2816136c0b882ef294e064ca074171857e1eaa04dc009173d013e01d8003002e207403e97570712236c1d2940b09b6188c30e805f0c9e32a40c9804e807701f457b401780fa00240018bbf033e005ca04822b2a61005e03e80092eae000c3bb8607177e067ca048cc507fe064415e83a7002e071c04d8abd15762b0c4ea89ef12ae373c17891af2a6a0df40da8171034200ec4d5898100d1071e5d181a78f4e2d5a0c8c07d00125d5c5758af30cc6328404d4003800602b20b5c0db307502ee1fd911c80072eac5a2807d00125d5c05d800301ce535c5cf819115322cb457b83a70f460af452b860713a6291c3c78dcf05e217bc2f385ed032e41ec4a3897f02d6069c0c8c1912afd069e4e6805f074e2a845518a6312ae265c96f845d07f625c436f829b0c9e3bb20c8c5f3115a1e847f5864f00b6242c5ad82ff277621441528d1310f905ae0aa974081cf)) (q (ReplayFast.packedGroup 6 0xc487801b033e00f400b8003008a2efc6cc877710c2012c2e28abd15762b046848a3514c622b412585e1173e1b8435c8067036b178465e86b91c25012e5b58b3b16122c8c370804a808b2efc00d8045152e324c00b8b9f0dc25afa050cb6b16764b045844045833e22b4198864b2ead006e00b801b00871c5c0d0401b976e067c43080430eba011400d80a10716229c7408bbf168a2cb457b90a103ca110c10f40a18036068401e819f10c2005c5df8b45165a428420181e501422bda00dc04500861d7400d838b1d25006e5df8043008a005c5cf8b4517020c3c3b388890342536c184975715ee22b400d921b15322a5c4e98c932b8a3b648b98dd91d460ee49644045977e06d41108043007a0114bab88ad15322a5c4f78c93181e1f045a28af71f160e9c59640458c4e1d9c3ae819f103a338c0dc88ad15322a5c64989dd1626011459641b5977e005c01e819f103a06840218d492eae22b45518957152e27746498a9913a61d9c4448b9f2d7e2c4c5a28af72c5e11ec375913f036a46bc6ec4221977e068400b82d880872efc14e803d008608e4bab88ad152e324c18b95f30db6087e1c5819f007a207410f8a690ade0f8210fc38b033e00f440e83dd062e229cb38889b0eda0824a32821f01d60f54110887f1d6a236a18bc38b114e59c416a8e930eda08241e58009078e10c4a3d4239807a0e2c11c4043853a0c3c0d0801700060c5cbab8b45115a2a5c6b88c9329b62e7c8b988e308f62e0415a88430086456a18bcb45053a00f4184819f002e100c55e8d09115a0cc41a29251071a2b6440e952718d611d423b4309833e00f440e8d48853b2efc5a28017173e0c24bab88ad152e324cb5f86ed0dd6068416c8627162622b454b89dd19262a6420291bd11ca0a7457b4309968a005c5cf81a104f22a5c64996bf002e2e7c0d08279002e2e7c01e81a105b2189c0cf881d16262a5c4ee8a990dda1bac202833b237a2394184888b20110c2654c8a470586352459642d9968a2e7ca6d96bf157a342413c4239914e0cfc740403d807a02b2082d43530e60c2201ecbbf168a041416c8239033e218400b8003007a2e745b68bad0d72197c84f82f98bc20b7417acabd15762b0451d8a3514c61844033c69d0e7a124c29c850d06cd00f65db81050006067c11c82d916de1784430875f04921ae432f909f0f420d0416e8abd15762b041b78a3b144e28d4531861303a21a7439e803d0a7216fc033898314610b7635c85e111c6239c8ee8df5108611442fe873f1322298452f8a3b053728d430981030a6d041616c8239033e218400b800315322a5c5508c9d146a324c531917305362cec5a08b47168604141aa865f05ba1cf414c89b485b32d1411c801700062dbc17a829b173e197c84f85d906623fac673819f002e000c159834700262e0441185cd05fa352446d838d214257cc6418abd09ca291429282b507de17d4040847719223c4214dc003002e08e45b78a9719262e7caf982f529ae2edc16a8a9719262a6418788e707ee0a6c64988e3108611ec8b98d7117020ad42ef82d885eb2dbc17a8279173d0bd67f78a9685b3291c021c0431d4508e611c8b4485374f6c7f54239853609240cf8861002e000c5b7823905b258bc54d82788473535c5d5823905b33fac131c2b319cd08e65db88e10dda1bac373884520522c4c4bc89cb06763d4454c8a97154627744ab87a30472055439791bd04c60a7615d90088537005ca6d4263993a46f40338456833f098c00b819f152a016a143d765307109e67a88b1284c702b45a28003002e098c5cf805b177256bc5b787a91ea2427c5898ad91bb65d5a131cb45152e324c02d8017177e55f40cf8e6728122cb2124c017173d060659d865f1681005e00b80ac80930e2c1d78508802f005c91c8048823f0af41d3829d1b9d01f68508b2d15ee4fcc47282632e3501265df8b45002e248c024881d27f6068403e811f0cc20a1c59683ff1cce2b0c4ab827915ed047e2ec8a971546324c4ab8b2d07fe399c41b8af72f0a21f2024c181023e012400b800304922dbc7f58af719ce0a6c32a82c597020a96681843485371784a6b85d915320a3e75d8b2c84930124124801684af11e47f542499fd607a638e8ce683af17843629828823f005c49181e90302005cc0f800316de047cb0d85d8823f005c491981f03ae2a5c64995f30db6095c1c688bf09760034689811b023e08cc0ea855480930124056417f90864022024cbbf168a005c024824902fe607c2a9880d0f66248c430800327f63664759828f04be2c4a147c55314022a5c5b791a115ee2cb413cd71b05124e045ad425f992627748ee818da27e4fca0bfcbbf16262d1400b825f02fe207402482490302248c001807d1d6606345b785e123420a1c6078abd13aa09e45134287906e17dc5ad418d953206344e982798eba1e4c5158b2c84bf2c4c00b804904920604001807d168a3acc2a994d71b32189c5b785e115ee2cb45238a250e9a0e9c4ef8abb13a21bd437b82f1181e018c8044249924607a61c583af04ad075e769841a831b2a645b785e12dae2bda024c0492472005a024c01702fe01245df417fb03e154a024c01700924fec6cc881d1246000c0bf85d10bee221441b91d1051209e46078035157a2b0c2d48d0912ae22b43278217031a39aa0bfc01727f6) (ReplayFast.packedGroup 6 0x184436e949b25da37ec5468503011100de01b83328037011400d8333008a1d0400d403791460f5c224965e8037011400d88ad066206e416581b32b5e0d6ca4b91c8803700dc0028a570342029c022941515322a5c55189dd12ae2e7c6f58bb7168a1784589833b17722cb4b0481f902aa006a01bc00500a2228c3138a57034217840538045282a0f5c167857517c6329c02f91b705a20c640d980a3006e226c5cf80d70eba2d144568aa114c62a5c4ee85e1153223cc5898bb7146a0bec34f86a3148e1b7c29d8c49128225c44c38401038a0c6a057c2d1287248fa028cb45015e02940028a57034217840538045282a1ddc170827915322a5c5508c9d1ae2298c30884b700a2218440e8c6b03722e0436e949b1bf61414546823106cd01465898aa114c62a645518957152e35c44ee833b00a102be05281a1014e01140028a5707ae0b3c5f18e77115a017c54c91b7146a028c06b8d53170102960028045282a2e7a028c5e1193a184c3088a35014a0fe41618ec702aa06645238051092a05e400d80d880a30c7c5c28ed700a102965928b310dba16cc8a38a8d0149006e161907314ee28d44f782fb148e006c1d480af01ba036c1ba83791b821fc43e440af8d461f0c1c24085867622b455189571542298c54b8d71153228d46848dab16ce0bec36e86e929364bb40578d530e7a1a7404285830a7637044a08947181210049408237040e265414689730752037a053c005008a505452b81a10d722e7a052d49b25da02bc042845880a31784598831f170a0b0c7aa901522b50116002948b00b50106002800787ae001a00dc2c3017629b41bf80dd0391005e48683d711b1001605680450082067c00d801700060014058810f17d62cb4028804d821e3faa002cbbf0036000c00b819f000a01140264051a0a21dac4068e9307b6502c2ff9879185a495a026d757173e22b443087b3009a2dba022c0ad177e2d140208017000601141a28051021e55bc5674051808a001400d87b3033e21840018b6f0492178437086b900a20ffc6f78ec5036a2aec2b1850d146a1a7424985810a7e307c2df40518d721b842f08051157a2aec5608a3b146a298c01e86130c221a7429b88f30e7a124c510810280a31ae437085e123ba32f48b988e308a2371c2c684e0809b1ae4025c6e10bc2062a022c041002e000c022964d0162043c0268fea808b00140cf801b101a1ecc4308017000622b454b8c9323ba01142f080eb0491011654b8c9316d637bc6a48b228083001400b800300961ddc022855300a2068c0d48bbf014e04cc05286e10d724b042f082bb18321d3455d900f059205e451a869d0a6e1284020812f128e262c0454051808a154c028418b84162a5a022c0450036012c1b9833281d71b8435c9366809700140cf801b002e000c0c58045015a59d45df80eb0096051610f833b0301012e0758373009617845fa8b4116862c1437081b50ef6400a075c7b310c2051410f818105862dbc075809a828b22b405086e116822c3c1618144831702b45df85530f6621840c580a1043e06046ba8abd1a1202de04d8b6e814322b454b8c93014202dc2f086b904170a649b3418b8aa61ecc43086e116822dac5878af30576026c0a2c40501d7097c54b4045965a067c022801a80a3014400b80030546050204dcf51173d01465df8005002e0142002c01b033e005c0018145000a087419994f90136062c10e876b101a131cb8090c70f220e34c3c9823099a32bc1cc80eb11b60f745ec80990e41062e1c588a71acd026e10e876b101a29a41c99823218d001600d81450ed6067c40680170006062c199809b014a154c0d18bbf02662cb41d38005098e5c048638791071a61e40c984cd195e3a8407589d107ba324c7eb418b833e006c40682210036067c406940c828b02b45a28bbf033e006c04d821d028a0ffc59641458342092432f819f0036026c10e81452eae22b454c8a9713a627bc6498af7165a0e9c1058df4828b0684124865f033e006c04d821d101a005c0018b2d04720cc41a28ad9068e008c1c881450db6239c6738abd0566340c0098a45056a3b4417e808120864ed20a2c391101a086c2a2823327d222440a2818a847322b454b8c931bea399c36d883704375ba40108545112a086a10ec80d01660874110c391016a495c1c6421d9a2a0b54a059365073a0e841c68433043a00d4012839902ad087e584865f161d026e00b804301362efa0aac1550756117204dc01b0f66067c43080170006087c6cc8b6f168a026c5cf421f8036067c10f9757115a2a5c649962f101a239447388370db6165c2f28008843f2d1400b819f00360114001886116de36645cf87b301372c4c596827906760b0c9068a970dda019e64989dd031901164068d48807b1b2c82d401b815a005c001890f177e019c022801b033e00f443080170006087c110809b115a5d5c5a28777068a08e464f8ada84731ae437082f88443005c01e8045168208844569757068a327c56a4221802e019c00d809b81362a5a10fcb6b16762c8c6f78abd1a1222b4bab83451d21019e0338bbe82e328d42f0869d03ca14ec0b8899280cf0dcc00d819f007a1ddc43081a10492019c5db41e58bc2327414d40678d721b842f082f50d721b844719173168a210c8ee82dd181222b473b89911532040c5454045802e)))) (q (q (q (ReplayFast.packedGroup 6 0x2dbc0e0865f19b222b40b180ed15322a5c627812313a6324c02f8041162a2be46a68193040207f42388f0f29950106a048df9230a1b6c1fb804e8003154c01e803b003601140458b3117462dcc0208b17081e197c31388ad241a2a6454b86ed1926277400096d08117016c01d8045007a006c053876b0006022c0229700807b016c01d83890e6e028c0f6403b9772516401d805b0eee006c05b80db2afa2e7c37088e3157a2b0451d8a4514c65a5c83180130dc22dbc2f086b9007a1cfc5c081510cf6383a06dc0b70076154c02a95bf01b32af47ac8b6e816f016c409876b016e56bc061c003308e004c2638791050a1334ac940b780b61dac001808b016e1b842a9805b0ed6204c01d801b2c9a22b454b8c9311c620dc3f0953b03b102de02d876b000602dc045d847011500ee051805b03da00ec27f40bb821a43c205bc01b034d02be00189ff01da33640e040a797d618e2052c76b014a229c001835110263fcc8288ca307c6119c42c92e51419029600183d1083e3c0ca0c40a380b6023e11595ae81171314828408988da5962042c097010a02548a187ee810b0b5c33d85ff17f9015600d8b9e80835d2c020405187160f1c026c5a307ba03cc01a404580060f44022827103560e32022c00307a2236c138815707260e643ec924d08424e92020cb17063e48345984039977200de3d386d916b5006e0018a4d00b5001e57685df15dd00162f08f42800700e40028deb015a001c001890f0036001c00180372c39006e05680070006243c01c8005121a2a5400d8005121a001c001961d1146509c02094288037001c001890f007200144869408800f02b400d8006805b2dc40428b08803700e46f58004800f2d1400380052eae01144568a99193a00e452b81a10bc21ae430884b7028e001c0028af72eae01144568aa114c6295c0d086b9153200b42f08bb90b66006c1878e7700c623cc5db805120e6291c3b3894512e2096c7e280548037001c0028af72eae01144568a99193a295c0d085e10d72184425b80390eee051c4568a991cee018c5508a63152e35c44ee8bb700362c4a016c007000a2bdcbab8045115a2a8c4ab8aa114c62a644e98c9d0072295c46f82b911160aec15e82bf03420a1c73b86b911e60b9c30884b7009a2c4c45280890b6600b412d829108b60fdc5db80511d1a025c9ed85932a29022601c8e9f17810136002800715ee011452b9757115a2a645508a63034223cc35c82bd0f6605c436d86dd009a2e0402ac4fd2b5d0136022800715ee068415d804d162d01165a28b9f000a0154452830f136606840028a570bc2001c57b890d0072502459682bd11b20e94bab88ad15322a5c64e89d313de291c6b881d705de0bc40b5817300c601141fb942712061b6c5db8765170225044e4829480ab2e7c0d0800514ae178401c890d11b20e94a0480071d662bdcbab88ad153232744e98a4703ae0bc40318039000a243446c83a5000e50247598af72eae22b454c89d305de05cc52b8b2d16260fe4022404d800a295c0038af72eae22b45508a630d7216cc54c8c9d0bc2184473b806311e6075c5518957153e2a1453b8a3511be0ae44448eb3057a0afc9008171005a0a4441e846308b61cd41fb886b04061fcc802402d9bb200b414b401b857623cc35c8c9d0bc241cc17d8a47128225141a789871326022c9b0886900360792022c9ef06fe036c1be89d3115a2a8c4ab845d08b6056412e899b137224f4839811e807302b40448003007201345d581a10112001cbab88ad153200e402d8005000e2bdc52b85e1001e015475680c3051d00e600280e7007100f635c85b30c221b74a4d9147151a00f48094039800a295c00191f1000e2bdc00180890072087c15d818129ae291c54c80b68073001452b800311be001c57b8089014600e42f086272eae22b454c94d7148e023c0228eb2814736acbab88ad1532535cab28a46811f1784bab88ad153255945238de1115a2a845318a9713ba2a642f0808f173a2eb45888baf0d7239dc479907305f616cc85b8945128225c44c387310761023e4568a990bc2291c4e98c9d0ec61d8462d81d10f1e155c73b4039800e0224bab800515ee295c0018b7116d62cec5848b6d057600e45918045246102260568005011209ac02d4089800a039c002890d0112228c38494272852152c0479125087e4ce409f8cb719cd023e0028089008a016a044c005121a016c9fd8feb19ce004c34685d11d7a0bccb84845f006210fa022c90b09d5010ea4e8c4480371b7c2d34017914a1c34925938d289d001e05680050006001c00b801b006e206cb264037800a2434a414017800e00140018017008602c402288130ed600da022c00501ce005a021c90d2465005e00d800700860014451890d303e509ca1480170083449499c401b800e001400180b1303e505409a865527f9001e00280450036010400383328083023c00280450036022402a8041059a2294a0a8a57153232740d085e1173e1ae4309861100be12dc05785ff2ace1db410495551c8e03ec1f4830b0f16236a044c089011f006c1668005114a0114456833124a2028c8f98825104e023a051c2cd2a4e60dc6ed93cf024256bc44a8d13121646c463540898006001452b801b061e237c6d581a1014a01465508a63152e35c454c8a35193a2d145c088f30d72) (ReplayFast.packedGroup 6 0x4ac04135800252d2099c0011539038e00080e2817b000405e412f80022c6a094c0011699048e0008afe823700045bb411180022f4a084c0011711040e00083f08173000457040b780022cd2028c5f300a2029c2108397016d02ce40384c8803300645d54069925e046a028c0b5014e50441ce820d249900f63708102803300040528607003200f452b8af7177a2e7c35e879b1772003ca6b8469259e2abc55a87a31fd62754684895719ce22b4ba582ff10a2340c58982bb26ba17bc2f68051168a0ef43c789f3262e02e408481970285014648c80b324c100f602d8001003202943038069177a2e7c57b8bbf168a00f41de8feb19ce014455d82b3162658bc3998d7480a300045de83bd19a2009c6e48c11165a1af424192cf00a22c4a05ac80f016902de1cc821480a301440538d1480d3028c00c80a50c0e2bdc5df803d1fd6339c157866d010a0da4404851d00262ae40e684d0807b2e7ca6d974b170222b454c8a971a1233444e98c931dba5c44529917312c200f42138dde807b35c464992912d050066052801900b6245c7f58ce70ba23af4925922e8033016c05b80a31fd6029457b8bbf168a01a45018a99115a339c32785d1003200f41d7875302a251b414f962e807b17443278b452e120eec21c87532c5e0544a364019816e028c5df80691532339c3d08b4514062bdc1de8abb276222b44ef88611fd6077405281110be600643d9807d007a2c4cb1782bb0319006632783bd0e56181c9678bb700323042088c5d10c9e2efc5c086f100265c240a0824d1f865efa034caf7168a0ef439580a50c0e33440138c3514a630446e48b2d176e1fac40280690712126c04180a7016a03fc08893e907ba16240128fb50776225c67896a9162501a657b8b45077a334461a8bb7004e2cb460889d3014a181c0348b8127f2339c3c2803d262e2c4a034ccd114a630444028f37129625fc4e983bd243a179c52382c10f0a01a417b4121925e084c2d89410816f3fac05b8ce682370ebc93740dd925e4fa443d887d0b92037201ec0010cd60b54453932b27824fa401a8d150862088c1cd82191f023db408d803d07ea072a08fcb41161e101411d410d992610146ba88e519fa04dc314900881f7101431a403f8fc6079c43e82730561006600c8aaf14de275401f401998222aa464991dd077a2ad44ab8a0901d6266c4e580fb25be00640ac41039542298c54b8c931532334478486bd0fd61592080cd711926179c378921119de4a448b98dc681df03bc01a40c79ae2324c32d85e7018e04e48e9403f833a47b4644805f007e1e1a07dc9cb1492258496f86c9020219942f386f10d3d03ae8ee85bd20523fd2073c3c10ae1031e64980c72052484206fc92f06a605a4341946f03aa062401a40dd854e00d2063cd711926196c2f391d324224a448c5826f1b8d029602d80ad19ce2dbc5d580a5018e5d5c2a9833115ee018415780df01ba246421588a5207e4b949ee932e81bf384405840dd81462efc06397570aa62bdc0308085018e029457b975700c22e7c06d86cd055e2e04a6d80b30bbe1dfc52f8abb0ac9036e36682e505c62554adc40c796de2eac0528717014a031c4568a9919a22bdc0518b9f01b346a45a240c7814a2bdc280871710c2036452b800f29ae028c967859d018e028a06cc001089622b454c8a97154233446498a630146294c9568b9f2c0a2efcb888299215e442c8008744818f00044568a9919a24ab45298c9d11160afc16090df2c0a1842052c0a50159030e4978169221e51bc21a8014816f4e84059c2af06d20952032c3c50dae019437240af8d860ebc04540a596de339c052800f29ae295c2f08af701461b0c9678feb060e2d149ae8dcd057619541628b12814f03b47a080b2814b2eac6738af70ba21a3405280a70c4e028c7f587a300260b145df80af0a562c4c4ea8d09096e22b46668b45262e0c4c3c2877d0c120ba2057c62715b20b1458991f9199a2d12053caf7014a1a342e880a31fd6004cc1e9709170214ac1798fc309e219542718eeb115a15ec5a28753154621fc1de815112ae4f9a052d75700c25b74c1e88090816472a051c001177901564568a971ae2324c9488630809f22b4022d2b3153100f61d7838b0c8d00ee1e7803a8007229c327847d17fa025c1a985e3134900060018db5000100ee2108488800302b4000805b2abe000a000cbbf0006016c000803b067e547426f8825035a209c52798728077000c000801b805256ba000cbb9000200ec02d801b015e53e400d805b007600f4000805501462af43d38045148a56bc0578ac114c628ec55d800306a61ddc225984700262dbc32f8b2d15ee2edc15e9093010a536c5c082b50bbe33d40408a4709ca1d7406381630196017c30a84b723c604a2022c8130ed6011402780c32a65013e0228b21009e2faa051c0010076016c00d80af014e006c02d8001007656bc027957d11c61b6ca6d808b87163f6a027c00310262354022876b20a2029465183e307ca119c1c881c7276a58547c493ff0b56168a000c00117710106857873d0e7e26d400c90f0800351640008553007a00ec02d801b00060154ad7804101b23e4c36d86e7009e0e2c33d83dd07c23c549a684b5035e1572027cb0b17060a2c59240418076000c02d95af002601541b480010aa600f400d83d12812)) (q (ReplayFast.packedGroup 6 0xd45c080a3168a2dbc8b88d09205a020c1fb9629071903e62e880f881df029c1d7838b07b900ee05b803d02d603bc01d810795b2333467b40ef8ed6202c0538549084203bcb1493e9071a020a05bcbbf015a004408380b70211039e07388ac8213028c57b8b0d01b902de0838011007a21842e88ccd02c6048c094811b021202dc09b9171074e08420b1caf72b9205ac596802714062a6455d88ad0c9e085c1ff8df51cce116c36d883705125efca2e410795ee00f408380a307160ebc313872b165a009c55d95f30a12009c55d89df057a36645898cfd227e482c4bb410795ee028c01e892f075e041c456864f20dd04760138ca480d3202c3b58e1f138d00460568bbf007a05ac008838901c23d2498a8d1d0f010046008816b08aa01a408f8a99152e2a8c66889ef1926255c08e812315d22b9c5778aeb2b9258044648ed907fe196c682856d251a0556117845a823b041c05140df81c2131c7a44069807a05ac1c4866b209a0ebc03480df0cd634742a340df905a04749cf406987123d22008c0ad014600f4034816b0022037c0a6caf708aa04f6083811e81bf115400a80690712037c03893151e91047e12188ac81bb041c4564011807a05ac1c480dd002222b401d80e7820e2bda01dc2af054224bca08827f105a059c0ea803a8023193c0738011289a038468e852c820f2a64074c0271659039e32793ba81bb0a841c4876b01ba039c65740dd9016037206cc7bf26c5022635e86631b9900ae6e6802b082e2cf2026c1e112c21b1c463403d815a2e7c02680d9177e2e7c051804d007a2dbc32f88ad02d624fca7c8af71532334436688cb074a090422584170cbe32745508a63152e324c3bb8f3901122e04b7680e8807b02b401e8bbe811321843d9921f0ace15ac39e86110db617742f08088807b2e7c026803d01b3418c5b780a3115a2bdc54c8cd101b100f65cf804d16de00f405888ad0896028c028c417170100f6028804d16de00f45cf40ef814e58a43f187e10b12165c1118399079e03ba01ec65f115a028c5508a63152e324c54c8cd10cbe0abc01e92d10d9a0e2c3f588cb0aca0e9436d80892dda041c57b4089814e08541c98399249a0b6a028c051173d01ce59180b7082e2c92028c04d15ee2cb40518a6b16dd01360568bbf00a201cc5f5816b165a0224ba588ad152e2e7c649974b009a2d140518af70da22eda026c0bd009a01d46f3982c81132e7c0398beb00a22cb40b5811f0f9a022208fc5f3017a2a5c649804d0f9a028c54b8c931532334409e811f01d22bda09eca9719262a6466886e10d7a238cb378af712c62d6c3318298823f0b5445385f31d264c543b6820900de12ba026c835106e213447186db0dc20132028cbbf014601cc0288d0080f31eb456c4051973e05ac0398beb08960144ba588ad165a01e4038823f09b20e2498a905f112e1db41c083cb14b206dc1e683a080f31364225830f05aa107c03c8381031a0614246405195ee2efc0398beb01462e7c0b587cd01122cb4b768051020f2a6454b8cd1192603a679c8bb7162642b40f7816312c101e654b8c930dc21af41ae8cbc80a305ac3e68051173e05ac03c8abd1a1202260cb88ac80f31b84405876b197a238cc1683f7106e4a9c09e81b70f7a3ea492683cf073901ce57b80892e9622b454c89d319a201e40b5807302222ea45a78027077a37246088b370d7a1fac2ad8389098e12cc18e83cb07da168439081f7029a0554aaa407381460684044974b115a2a5c6498a9919a2342403c816b004e17c40398071023e03a4b538b450da258e2074c80b034e12cc9264073817a0b5403996a7168a2e7c1fb8dc918221af43f5855b098e12cc0c7407385aa1dac40589c7034e1e4c41584c70966136c44881b127d20094039809881132bdc0518bbf02d601e405e87cd0112066459681a3173e1f3426d84d301d217cc0bc87eb105a041c370944715765afa0bcc7cd09b6134c92684c718c20aac24e40e9a49a17cc3b5880b105632bc26393e901d201cc123408982d601e405e87cd011222b454c8cd1114e05e42f98b2d05aa069c5cf81a309b6134c0c487eb105a3c24083418985aa17cc2638c61013a0aac01280730bad02262f9864f17fa137425181a280f32bdc05182af02d606240cd81a100f201c4ba588ad033a136c269924d034e2efc044819f105a0e2408341a79016359c2638074833b01e40c4816b177e0da4ba588ad152e01c40cd82af033e5a9c1c483f7262a0354259806f0c4501e60d0816b0346136c2698078820f03b42fa4089a49a504415784c718c206741e583a12e5e0e74baf8089045101e63388079105a32bc263810680f301e41db41a38be619c430e41a1845605aa0cfd74b115a067601e8b9e833708ac5968199804e2a647ca88ac832f198c5ad418982d6062c0c4418d9a6e61e441680ed2d85062e16a841f06a2035426384b300ea564c037927b2aaa1e4407484db195d06265968179804e2a64456864f2e96220415b40c182d216c4a08802505be52e40604171883e05a42d88353071d04ce0998f9882d7006405641639e62258c47188e50dd6146a098ca0926ce04c434f40018002066a019c0010065011e0008046818b0004062402b800200aa0abc001179505560008c96828f00049d1414380020fca0a0c00111f104fe0009604826f) (ReplayFast.packedGroup 6 0x29fcae2884680af070c35e856480a72a640138073165100c6225830f031608ac0188bbf01465d2c5cf8b2d004e290c52f8abb22ae2e045ad94db176e37a48b9884312e2262485e850b23fa02ec3a140318456062c157876b1016271c2598793098e136cac9806f036201d46579143044e02649f4853d0061013600380612eae154c05281ff19cd00460568011000e154c19897570216030a008c011015900c64058d1680232bdc0038553114e5d5cb768097002200c4030804d173e028c43086bd177e2cb40a38b6f028243cc3708e3b057a178419c8aa902620e7c06c4041804e2aec52f8cdd238e0102026ce11114e0b5c2ff8097078e19347d683e08063001cbab8553066213ba008d7570aa6450c02b806115cd001e05680a310c2001c52b80890062014c0b584550112001c48b801115ee003c52b88df016e031c1b988c5111e22443c0822d0046007c6578bb70d06090c00a8183115a2a6454b8aa319a2274c6b889571e6e01344fc8b45077a30444d38f490c3e150c0b6805f02a241ec189845d08c62c2c09c82610839031e0b58089029902de0b584550112001c57b800f006604f2044c0a3000e014c48b84eb00221c2457b80892db202da044c0070e12245c27594832f0619dc451816b0be611540708cdf1cd1014e0038af7001e05ac430808901465d2c4568a570eee031c5cf80531701037e35e8b6a8113028c0038a5710c20224027cb9f16de197c02740898022001c57b8a5702d61f345ad8b9f01122d12067cb052cba087c6e640c1915a2a646688000802302b400881070022001c21691ca8023028c430800714ae0304008974b01dd0046051816b000e295c57b80c1019e004468080df0fd65d2c0c388ac81bf109448c800f09ee154426388970afe34ba067c45502d5031eba58ba117061af436e85e7115a2a646848cd1146a511c76e94950d3a158490f40c1819e001a055c33706a605a4055924a813f13cc7a5407d88aa3402029c6dd02250046ba580dc800f02b4008807d000e014c0518af7177e21845a283bd17022d6c12188ad1b9a2aac54b86c90202031c0f04053800e01f4008816b15ee028c22a886100a600f65c08b6f0caa00f2029c217009e2cea003cbbf15ee001c029807d0022028c5a28b6f2cce00f63618dcc800f2bdc01e80070cd617cc995862700fa028c5a28b131f6a017c7764053807a001c2e886730e16057c3a94007977e001c6808007002200f4051816b10c2014c5b79667009d014e2f980de800f2bdc01e867302d6115403e80070022027c0518b6f168a2b6436185e1234e1ab45548b1314120b544538097090200d4218851f00a60cbc30684f30506074c13a86db0dfa1a7c41680d703e9027e22a85d10c4e0a94c1e84f5006a027c5db80a316de2d14b178b130d860ef411d82bb1f6a49e496989e100c604ac0bf409f9016144203ec007002200f4430807d013e028c073811f1532030458680e8818305ac28c801502c224bc0b885b1089e0302073c01100fa027c051886101ce2c34077c8ad153203a69598b6e81cf01f404f8007007a05ac497868302e204840b485b1002a5044060965510420ab42428034813f00f404f870b02c224bc33b8754813f001c01e816b125e05a40ef811480fb01f405140839cfa45c203ec03d02d6004422a886101de00c65b780831701001e0568bbf01462bdc59680e7000e0494008803d02d61ddc08e864f00fa03a412180310e164cac04f84ac81d3009c5018d99168a144c589407d82d6218422a80271576280c15e95c916de2d14850807d0d860ce473387c10f95039e57b8007007a05ac59680e701460474b33864f2b31039e0518455023a009c3278a99023e0584497870b0ea9020e32a804522e1001e056800701062bdc09e80a281072bdc051803d000e020c05bcb2d2cce0472041c16b0cd617cc07085471a3a3d22003c16b0eee218422a80b701ee020c580812315ce2ba4ae48006810703dc05b803d02d611540418111166e2de45c5802703f5020e0b584550ba21cac051816b01ce03a459695c9042e280c04183ff2322202c9f491e481ef333401e40b7807a05ac22a85d1002219cc07780f71602048c5738aed15d2572436183ff26d202dc93c40f7977e05ac01e80ef08aa004459682bd0146572407b875d06722dba07bc03d02d603bc59695c9004e2aec07b86db215503de07786730ba21d4c0a88165105a03dc45384971a3a61e401240f7804e280c6cc845d168903be33985d1125e48843a88167223620b41539380816f1b6c5fc408b849e0912003c3ff15de048c57686d50caa45c45558a99152e2a8c9468c9d19a2255c0039281243d001e6b88c9302460ed45778aed000e1b54ae296df252218c482287f68107020c0138a0315322aec456821718ca0ffcb8d845d1cce211467e828901ee20dc728948681072c8c5928b1f016e2cba01dd5c52ddd00460568bbf15ee004401d80830116028c5db8b4516de2e041de80b78daa19548b88aab15322a5c68487fb19a257148ea902c815f43341df408b8076004401e816b0eee0ebc1c580a3168a2dbc0458b5b234234248fc85091625022e5a280a3075e02bc456808b2c5e2c4c11d8fb513aa183c4a780fa815f028c54c8d0919a247e46e480af1625020e01d80b7002200f40b5876b1016029c2a480ef227a))) (q (q (ReplayFast.packedGroup 6 0x32745518b2d173e2dbcb87893f0d9a42548ab90af2e22309c4b087830f0a1de460483710c222394445908704d209b40be40199fd60036673800b8622001e05680a3003a011c005802b03d600640138af714ae001c1de8bb916de2c4c8d386c305762abca248dcd1a7a0ce44f08d092d2e017c327865f03261d74a2c88fd173e004c4518709092e00f4596802f001a010c01a84f51de50036006924d004e2bdc15d802b001607ac19081bf062a4b541fb8081007658a4066813b299900f6005802b03d6009c57b8b130576011c1de8a57003a2dbc3618d3d067205cc8d38ab512ae2abc4f089d500321ddcb0489ad03f100ae01580ac8077002c0038719018900ae051801d008e009c57b8a57007a009c00580532d2e51641598709053d009e0568bbf008e00ac013800b03d6028c57b80190eee2dbc589962f057647e47da89d513c2342403180fb186622b40868a008057009c00581eb01462bdc00c80530056011c58991f91a1222b4a2c822b048500ae0298027001607ac0518af70032011c5898fb500be0b4cb4b4027977e028c0059757003a2bdc01383d315ee014c0058a99152e3424668902f168a2dbc5c08c6d0075009e0299459003a00ac01388ad009a599a013c02b1532009c0b78b2c809b002c003816f02f60652023c00b168900ae0568b9f177e002cbab802b15ee028c00e80cf20c622b468491f91689007600e800700165d5c037402b803a002cbab8019177e011c026806d01462bdc00597572e9622b45cf8cd50055011e0058007056656ba005c00b015900e640a8174806f0e2c1d780510a9d008658386611611004678488c70d862daa005c0a30022002c2a98af700c2001c01c400b95ee014ca2c8011003202140058bbf008e014cb4b8369097d002e01b800b1702014c378802100d25162010c05328b2002c01b8b810de220dc003957d00321dac01088fd08822a6201bc05328b200440298019006e2c4c15d80650a46002c5c08085000e01ac03486fb0df2020c0398c2910060f0c555917b0c9e090c02f801322d901960328b6f0a665a5a039c019000e1b540398b6e81074a6420a8abd13c23424ba48629115901ae291806b2af900de029803728b101a600c808300d25a5a042caf700a651640058019165a2e040138a99115a45c4034824280831b64121400b80a6516400c805300225a5c115800a806f00640298037002100e601c8040808f2334023407387123d84ad7406b86d205a42c89047079e01aa005c369001501be047801880af1bec20988e680a30e2c2a2401180220076a2c80528023028c5cf806f06e6015c57b8a570022154c00c80070d7a014c02888ad15322a846688a631e6e3c24a4a88cb1e4216cc400801d1296288c4ca8021115a2a6451a8c9d0bc239dc900861122ea125429f40518aa60142037c011173e2bdc2a9805101b901a61158b6e80af028c57b8b9f089600445df855300a222b454c8a97154233446498a631e72015c0348b6f082e4b4436680531616200414c902f25323712034c011000e2efc02b8553003201b4ad74057800e56bc2a98051115a2a646688f391542298c54b8c930032112c009867b045602545b786cd180a0a641e1805318da3714800825b0e8a00d42d68f2e80a7001c5dc40518032001c32f8021811e2dba008c369000e004446f8a5715ee229421592e50042014401982d51bae38a47669593299a00d43b889070a9a1b6c3f087eb00a602945b78dab102a5b0c06b89330d8653ac46340538ee201d409940518146001c02d804d173e1af43bb806d1b562dbc59680271c965fbc5218a5f155e28ec1a78b80804310ac4528a5706d2001c04280972dda51f4102971d28e23f14a3b943b094605740a78e47014a3eb478a80fd04b2032c01081f30abd004657b8b9f01460144b7680410022001c5df830f2b5e5d2c1b98777000e112c0368b6f0d9a036c5dc8b8129b6403c4319503229645cc8aa8d6905d6471c71a405180822efc1878051009a01b45cf974b16de2cb43668027235a290c52f8abb155e42bc8ab95031476104486c8ea305690146042804d800e56ba020c00700b500c6a6d963c8023001c5df80a32b5e0044b76974b115a112c0ff8b6f00a22e7a008c0072b5e112c0ff80850162014c4564007800e09440188011000e02ac2a94031800e0944003801115ee00c403080ac8063001c2a98331123210ac0078033055e40fc09a8143055e246419683370376592c3904011815a2bdc008800700c25d5c49782af000e154c8e58169046a42fa008c0ad15ee01343bb800700c20044bab85530062010402b8bbf061e2dbc5cf80a32e96036c3668b8116b6536c5db8419201e141c6f48c0d0f6a50ca02bc0070662154cbab8061009a01040088031037a015c405876b055e107c3cb93e9012605749f080d303e21e4a02bc04d0082001c2a980112eae0184018806880832efc051800700c2154c68197571012073c0269847002201bc11480130a0200c4157974b0662218402082d5083e2dbc06a80732566297c55d8057173d01ce1cd9303282203cc19183ca808301343bb80072eae112c008974b10c22e7c5c08b6f29b62cb409f80db201e45cc020406f977e028c40587b30a0201840188777055e0d0cba58861173e2e045b794db01b61b3480787b11bd215948b98a7114ba) (ReplayFast.packedGroup 6 0x526c5c04029800e00ac014803b183a00ae0158039000d00360008041009a0034a2c8b49068a2b72029c11716261e6c6a3404d800e003400e804c80a30eec1ca8232808301040068c1c809b003402d4041800e003401cc08d2b5d0036020800d0071012e154833b042d00865f880492e1a0cec010404980a2001a023c129067604ba01cc00117ea2d12006c041001a0004017c03915b10036003800d00020cc438e8ce7002b17ac003400d80820004006801502520d1405c40158002010400685d5008e4fd400a802f00730d145a2402f95962b542268ace802b001c00082cd066201ec1c1955d04a6040cba28feb003600e4a208015112200bc0654047800e12447f5400d81460104024800d008d01260038041059a00041988e0d04c5011e5df8b9f16de2e04021c44d16890036003860b0019010601d802b0052001a01dc03b0057001c63a802a805300a4680403b80763faa01ec5e10cbe1b8435c88ad0f6e012a013c5df00a9007e36180de802f054c7848b4080030004ad78007002e0b2c0008c1c8037001c26c807b00b9005e7f580012b5e001c0bb80018002028a005c9170ba21a3475e807e8007206c0034001800e006c00580030002245c00b801f1a0206cc17683631c42122c1ad87950f26041466d830d094e1fac44983a5224a009c5868aaa804f152c2bb401f8006002c00d8001002e218452b8455004e2d145898b6f1702426c32a8044802f245c00f80171a01000600d800314ae0004ba580c08003001ca49800314ae2e7c5b791650001005e0038917002e149a01cc007069a0b34aae807b035a47cc03a802f8c46134cac940278d1a174448b8d06803f001c34685d1059a0cfc1a685170b361d6a00dc007008e002e0038003001e4b3c005801b122e3fac67385d11d7a492c5968b45251e0eb455a8aab12ae193c3ac815108ba1c74b04401b800e4b3c7f58ce7165a2d145cf83ad1556197c0a5400b800e009c7f540038146001c001800b17720074a2c4003977e218400d80030016007c6cc8b2d168a2c4c1d682c3005e2dbc36191b50672580c55489ed04be1f047c5402f800e11545ad82ed00f1007e003801b0006002c850802f16de083c5c0801f092100be003860b00f9007e333800680372efc003801b001600bc5dc945908a656ba00ec2cb2b5d006e5df801f000600bc5968b4516de2c4c00e8bb700362e0413e909b0daa19540438843108a01341da8c288037000c5a28b2d075a007c5b7802f1b32006c3958627075e010c5008a9708ba4684456815116b6193c9c9401d800e2cb40178b130586007c5b780031b32006c395886100161ddc3d98d6515b2007464989dd0086303c67e8190803b2d145968aa914025bfc01e928f05260072018c00710161dac2cb943511364e0c1c6402f8036007c0018b2d168a42845b783ad00922e048b886d50caa341454c8a97154601344f78c9312ae015c0aa401b803e000c00d8b37169e2ea40ab8b7919a6427a011c2cb000d007e003801f071257d200fcbbf0037000c5968b45214211fc5cf400381462efc00380530036008c00f805300062cb4005802f006222b40208f1a806344c45dc402f86be001a011c053004600bcad74023800e008c1ef86a68047001c005800300a6007c13295af004600e42e5957d2b821b6c4718abd16de342447e4023800e14cc181401f80062cb4225974b115a2a5c6499503081e008c00f823f173d008e7659038803f001c001974b115a2a5c649805301c6002c1a4801f04ca00c43b5904700460e443f094411f123e1ca7b8232807700ec6804053800e002c023cc751a0200a401dc00706920b3419f84fa8007001c02395af0c7e011c00595af0f9a2dbc0018b2d00c22e7c7ac8abc8007001c02395af0052001c00587cd07160b341a4803b0006494407188ad003e2a5c6498052808f001c0058c751a02011c01440618b720fdc030840f20721b845874061800e0b344d2401f800e0d24166801f07be5d14c1b927c80a7001c1a488a7059a0e2c13280232d7a0fdc1948209013a0f2404f402380461dac82383912769011e0038c750921002e0518bbf00162eaa00ec56d243d002e023801d165a2d148508b81075a3fac673800b16de19548b88d0515562a5c551804d0166324c4ab922308b501361ff928c808f028c5d58bbf00a6013400e8b2d1626011c5c08b6f010e0b0c20788ad22b61e6c54b875f00cd014e003804d003a014c5968b1317021bc490680290485014e00383892bea013400e974b115a2a5c64994db01e101365d58007089600745968bbf170200645b791710daa105c32a85df15322a5c5cf8cd1192633bcb87803d00ae411402a836b11ce23944228bb90db62edc49782810eae4d140b084c0807b1b5c83f402f8052001a00ecbab177e001c01780a3009a366400c8b2d16262d145b783ad00b63fac673801d0ce6174401e86c3180a0146048983c807b1cac5a283ad0c4e0ebc01e8a0117f2117200ecb6f173e197c00e404d805e001c0148ce6807b103c1618c9313ba00f47c64047800e00a4b334043965a2c4c20782c319262774078803da27e33f48bb8976805f001c12b802e8077001c1c588a70ce64cacac5823c805f028c7f580190056043c4568a9919a22e7c66a96fe8057001c013c08d19cd00764568aa114c62a5c6498a9919a2)) (q (ReplayFast.packedGroup 5 0xb3c01088ad15322a5c551801519a2324c4ab8b45255e005c47288e7106e1b6c01897bf001220b43b6876f10fe0f2c04582b104ee09cc1d140218002000c00680130036587200bc4070812101458595c5015e009a00ac0071546255c54b8c93000200a45f88003059e2cec58484051aea239436d88372f7e20b443f82890116116c1d288ec8027001c2e8868d075e0e2cbdf8387111e61e49018024801b001c00182cb005200040028bf100362184006801317522de41338045213d004e001801b16de001c000802900060034165800517e2218469d803d173d003600380bd05960b3c009880b0ed600340538f01007e0e34c39833527d1004e0038005059e002444a876d0ede1a5c1e5955526fe5db423593488013001cc3c920324a60094076807705a25a12002c007067e61e427c40039fd6028c67380050006001c2e8868d002614ac25b871d00020b3c301802916de00ac3618cfb193a2a646ff400599ce000c0028bbf000e00a41888861002e1c5c5cf8b4516260074370833b0f660282002c007000600a4188850110c20c3c08782b316de4acc5c08a4315762efc00283010bf21bc494890dd04de076a001c0a319ce001c00a8001059e000c301836300261a342e89755307a3dbc295802509460fbc01080f501f23e5c028800929720694068830500be0e9400392cf00261a342e8852b096e0004167860316de00ac5c085df0c2a34c4464402b800e0004167860316de0124b0d4021800e0d8c0098f6f2eaa009401b80a700a203e200ac00703d2000a006c007014e0052001cce7000e00340148311121e005c001801d827e394c2344003800e00040538015000e000405382cf071a000c214972f1c7a33fc223821502921f743ef83930fb203242c440178296001a00ac22526ca1dcc929880f0b3d0036003802906220acc5b78b810a46010c5cf4003800e000492980b500030004014802f000e003400e8002801b001c00182ed00020cc40d9848b0052003452b801519c6011c6348bf30fd6515c25b83a5002e1b0c4678aaf147633ec0108144802f00a4a8f800080073fac01480010006005c2dd40218042012a00bc0010052000c029800700060034007800b062200a40068a570002011c9678017155e34240a28b6f29ae369c2ce97f5163d000e6738003001a02a402d400399ce016c0518007002600041988f6f05fa0034001800f1a065d2c188802914ae39e45578a3b16de46cc02f803500562e7a01ac007059a040c012830d0232024c19195928057001c00680032e96295c1888005003e003c0148e79155e28ec5b78611096e29140098d0302b600d42e3852509ca) (q (ReplayFast.packedGroup 4 0x1744003882d02ca1d6a006c0010006003c0198029001600140048bf114ae237c43080112e9622b454c800d003e4acc59d802d16d50036002801b0002002c006401180020014001800b002200a4007803300122fc452b8861009d001e28b800680231294003400b859e001a002cfeb000600140058ce6800b028c001800f005200040198a5700324b3c0088aaf1a122dbc00e81810136087a001c0a3000e001400082cf000600366808009800e0d8c1b24005977e001c00080030012001400d82cb001a00a45f88b6f2c5e083c5c0400d800e002400685d10e56000c1658029000200145f8801b06e62d145b786c32c5e2c4c00a8abd15762b0c4f08cd1146a255c9cc92af25021fac0098ad927e22edc83b81e11296263c4cf801708c2078c163913a802f056409681270a6d004e003800505960b3c3b5827b017e004cc3c8f0124e24fa401280e503e900560038003059600040028b13005258bc004801b16de1b0c5a2800d0ba21cac5f8837323ba33f4472883700262b645db80eb108a266c6048991002a2ad44ab82930042005c554402181fe454c41691e4802f28244ee8159280e118402c81e3227500568ee93990ff640d2009c00710161dac89e827b311100265df80070002000c0068013000a01c42e8868d0e560b2c0148bf10036) (ReplayFast.packedGroup 1 0x2b4000805b2b5e008c60e40018146000400580050012000c014800d122e23144478d010d1a))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438390 : (runProg 6 (evenMask 217) (s2438390,get4 s2438390 0) p2438390).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1165 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1819 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h51 h52 h58 h59 h61 h64 h76 h110 h115 h122 h125
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u12 := (R u76 Z527 76)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3927 u51 51) u115 115)
  have u66 := (R (R Z3928 u51 51) u115 115)
  have u3 := (R (R Z3967 u51 51) u115 115)
  have u67 := (R (R Z3968 u51 51) u115 115)
  have u8 := (R (R Z4003 u51 51) u115 115)
  have u72 := (R (R Z4004 u51 51) u115 115)
  have good : Claims4 f s2438390 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2767,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1003 u116 116),Z3614,(R Z1003 u116 116),(R Z1003 u116 116)⟩,Z1539,(R u121 Z2107 121)⟩,⟨⟨Z474,Z2909,Z474,Z474⟩,⟨(R u71 Z1153 71),Z3823,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1633,Z2261⟩,⟨⟨(R u6 Z635 6),(R Z3259 u125 125),(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1309,Z4062,Z1309,Z1309⟩,Z1799,Z2410⟩,⟨⟨(R u65 Z824 65),Z3418,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨(R Z1452 u61 61),(R (R Z4126 u51 51) u115 115),(R Z1452 u61 61),(R Z1452 u61 61)⟩,(R u7 Z1962 7),Z2548⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2792,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1043,Z3666,Z1043,Z1043⟩,Z1562,(R Z2167 u122 122)⟩,⟨⟨(R Z526 u67 67),(R u121 Z3029 121),(R Z526 u67 67),(R Z526 u67 67)⟩,⟨Z1193,Z3863,Z1193,Z1193⟩,(R u1 Z1659 1),(R Z2300 u61 61)⟩,⟨⟨(R u70 Z676 70),Z3303,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1365,Z4078,Z1365,Z1365⟩,(R Z1846 u116 116),Z2430⟩,⟨⟨(R Z868 u2 2),Z3473,(R Z868 u2 2),(R Z868 u2 2)⟩,⟨(R Z1479 u125 125),Z4142,(R Z1479 u125 125),(R Z1479 u125 125)⟩,(R u71 Z1999 71),(R u52 Z2661 52)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z2815,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1077 6),Z3716,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1582,Z2216⟩,⟨⟨(R u76 Z569 76),(R (R Z3104 u116 116) u122 122),(R u76 Z569 76),(R u76 Z569 76)⟩,⟨(R u57 Z1226 57),Z3885,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1707,Z2334⟩,⟨⟨(R u71 Z721 71),Z3319,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1388,Z4094,Z1388,Z1388⟩,Z1880,(R Z2459 u64 64)⟩,⟨⟨Z899,Z3524,Z899,Z899⟩,⟨Z1497,Z4158,Z1497,Z1497⟩,Z2038,Z2713⟩⟩,⟨⟨⟨Z427,Z2859,Z427,Z427⟩,⟨(R u7 Z1118 7),Z3760,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1612 u64 64),Z2237⟩,⟨⟨(R Z602 u5 5),Z3231,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1269,Z4046,Z1269,Z1269⟩,(R Z1743 u66 66),Z2385⟩,⟨⟨Z775,Z3372,Z775,Z775⟩,⟨Z1414,Z4110,Z1414,Z1414⟩,(R u6 Z1915 6),(R u57 Z2496 57)⟩,⟨⟨(R u52 Z955 52),Z3575,(R u52 Z955 52),(R u52 Z955 52)⟩,Z1520,(R u57 Z2070 57),(R Z2747 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2776,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1009,Z3620,Z1009,Z1009⟩,Z1544,Z2121⟩,⟨⟨(R (R Z495 u3 3) u12 12),(R u57 Z2927 57),(R (R Z495 u3 3) u12 12),(R (R Z495 u3 3) u12 12)⟩,⟨Z1163,Z3833,Z1163,Z1163⟩,Z1637,(R u76 Z2265 76)⟩,⟨⟨(R u6 Z644 6),Z3291,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1319 u122 122),Z4066,(R Z1319 u122 122),(R Z1319 u122 122)⟩,Z1804,Z2414⟩,⟨⟨(R u65 Z832 65),Z3425,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1456,Z4130,Z1456,Z1456⟩,(R u7 Z1971 7),Z2573⟩⟩,⟨⟨⟨(R u7 Z296 7),Z2797,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z1053 u69 69),Z3684,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1566,Z2177⟩,⟨⟨(R u76 Z557 76),(R Z3050 u115 115),(R u76 Z557 76),(R u76 Z557 76)⟩,⟨Z1200,Z3873,Z1200,Z1200⟩,(R u65 Z1676 65),Z2315⟩,⟨⟨(R u7 Z691 7),Z3307,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1371,Z4082,Z1371,Z1371⟩,(R Z1850 u116 116),Z2434⟩,⟨⟨Z876,Z3491,Z876,Z876⟩,⟨Z1483,Z4146,Z1483,Z1483⟩,(R u71 Z2004 71),(R u52 Z2665 52)⟩⟩,⟨⟨⟨(R u1 Z386 1),Z2834,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1091 70),Z3725,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1586,Z2220⟩,⟨⟨(R u76 Z573 76),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u57 Z1234 57),Z4034,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1720,Z2339⟩,⟨⟨(R u71 Z729 71),Z3325,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1402,Z4098,Z1402,Z1402⟩,Z1886,Z2469⟩,⟨⟨(R (R Z921 u3 3) u51 51),Z3539,(R (R Z921 u3 3) u51 51),(R (R Z921 u3 3) u51 51)⟩,⟨Z1505,Z4162,Z1505,Z1505⟩,Z2045,(R Z2724 u61 61)⟩⟩,⟨⟨⟨(R (R Z443 u2 2) u12 12),(R u52 Z2871 52),(R (R Z443 u2 2) u12 12),(R (R Z443 u2 2) u12 12)⟩,⟨(R u7 Z1126 7),Z3769,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1618,(R Z2248 u12 12)⟩,⟨⟨Z612,(R (R Z3236 u59 59) u64 64),Z612,Z612⟩,⟨Z1277,Z4050,Z1277,Z1277⟩,Z1751,Z2389⟩,⟨⟨(R u76 Z784 76),Z3378,(R u76 Z784 76),(R u76 Z784 76)⟩,⟨(R u76 Z1418 76),Z4114,(R u76 Z1418 76),(R u76 Z1418 76)⟩,(R u6 Z1923 6),(R Z2511 u51 51)⟩,⟨⟨(R u52 Z967 52),Z3583,(R u52 Z967 52),(R u52 Z967 52)⟩,Z1526,(R u57 Z2078 57),(R Z2752 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u12 12),Z2783,(R (R (R (R Z163 u2 2) u3 3) u8 8) u12 12),(R (R (R (R Z163 u2 2) u3 3) u8 8) u12 12)⟩,⟨Z1022,Z3641,Z1022,Z1022⟩,Z1549,(R Z2138 u58 58)⟩,⟨⟨(R u76 Z504 76),(R u121 Z2937 121),(R u76 Z504 76),(R u76 Z504 76)⟩,⟨Z1172,Z3840,Z1172,Z1172⟩,(R u1 Z1644 1),(R u76 Z2269 76)⟩,⟨⟨(R u6 Z651 6),Z3295,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1328,Z4070,Z1328,Z1328⟩,Z1821,Z2419⟩,⟨⟨Z840,Z3443,Z840,Z840⟩,⟨Z1462,(R (R Z4134 u51 51) u115 115),Z1462,Z1462⟩,(R u7 Z1977 7),(R (R Z2588 u116 116) u122 122)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z2803,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1063 6),Z3696,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1571,(R Z2193 u59 59)⟩,⟨⟨(R u76 Z561 76),Z3085,(R u76 Z561 76),(R u76 Z561 76)⟩,⟨(R Z1210 u72 72),Z3877,(R Z1210 u72 72),(R Z1210 u72 72)⟩,(R u65 Z1684 65),(R (R Z2325 u110 110) u125 125)⟩,⟨⟨(R u7 Z700 7),Z3311,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1375,Z4086,Z1375,Z1375⟩,Z1857,Z2440⟩,⟨⟨Z884,Z3501,Z884,Z884⟩,⟨Z1487,Z4150,Z1487,Z1487⟩,Z2016,(R u52 (R Z2670 u51 51) 52)⟩⟩,⟨⟨⟨(R u65 Z403 65),Z2841,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u70 Z1099 70),Z3737,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1593,Z2224⟩,⟨⟨(R u76 Z577 76),(R (R Z3184 u58 58) u64 64),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u121 Z1251 121),Z4038,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1725,Z2343⟩,⟨⟨Z739,Z3333,Z739,Z739⟩,⟨Z1406,Z4102,Z1406,Z1406⟩,Z1895,(R Z2482 u110 110)⟩,⟨⟨Z929,Z3563,Z929,Z929⟩,⟨Z1511,Z4166,Z1511,Z1511⟩,Z2054,Z2729⟩⟩,⟨⟨⟨Z453,Z2889,Z453,Z453⟩,⟨Z1132,Z3793,Z1132,Z1132⟩,Z1622,(R u76 Z2253 76)⟩,⟨⟨Z619,Z3244,Z619,Z619⟩,⟨(R Z1292 u58 58),Z4054,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1773,Z2394⟩,⟨⟨(R u1 Z798 1),Z3385,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1423,Z4118,Z1423,Z1423⟩,(R u70 Z1935 70),(R u121 Z2531 121)⟩,⟨⟨Z980,Z3593,Z980,Z980⟩,Z1531,Z2086,Z2756⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z2787,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1035,Z3651,Z1035,Z1035⟩,Z1555,Z2147⟩,⟨⟨Z512,(R u121 Z2944 121),Z512,Z512⟩,⟨Z1181,Z3859,Z1181,Z1181⟩,(R u1 Z1653 1),Z2283⟩,⟨⟨(R u70 Z664 70),Z3299,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1346 u59 59),Z4074,(R Z1346 u59 59),(R Z1346 u59 59)⟩,Z1830,Z2424⟩,⟨⟨Z856,Z3456,Z856,Z856⟩,⟨Z1471,Z4138,Z1471,Z1471⟩,(R u71 Z1991 71),(R (R Z2593 u116 116) u122 122)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z2808,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1071 6),Z3708,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1576,Z2202⟩,⟨⟨(R u76 Z565 76),(R (R Z3100 u116 116) u122 122),(R u76 Z565 76),(R u76 Z565 76)⟩,⟨Z1216,Z3881,Z1216,Z1216⟩,Z1695,Z2330⟩,⟨⟨(R u7 Z706 7),Z3315,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1380,Z4090,Z1380,Z1380⟩,Z1866,Z2448⟩,⟨⟨(R Z894 u66 66),Z3517,(R Z894 u66 66),(R Z894 u66 66)⟩,⟨Z1492,(R (R Z4154 u51 51) u115 115),Z1492,Z1492⟩,Z2025,Z2704⟩⟩,⟨⟨⟨(R u65 Z411 65),(R Z2854 u115 115),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1105,Z3756,Z1105,Z1105⟩,Z1604,Z2229⟩,⟨⟨Z590,(R (R (R Z3207 u110 110) u122 122) u125 125),Z590,Z590⟩,⟨(R u121 Z1258 121),(R (R Z4042 u51 51) u115 115),(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1733,Z2351⟩,⟨⟨(R (R Z761 u8 8) u12 12),Z3341,(R (R Z761 u8 8) u12 12),(R (R Z761 u8 8) u12 12)⟩,⟨Z1410,Z4106,Z1410,Z1410⟩,Z1905,Z2486⟩,⟨⟨(R (R Z949 u67 67) u115 115),Z3569,(R (R Z949 u67 67) u115 115),(R (R Z949 u67 67) u115 115)⟩,Z1516,(R Z2062 u72 72),Z2736⟩⟩,⟨⟨⟨(R u76 Z460 76),Z2905,(R u76 Z460 76),(R u76 Z460 76)⟩,⟨(R u71 Z1146 71),Z3806,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1627,Z2257⟩,⟨⟨(R Z628 u69 69),Z3254,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1300,Z4058,Z1300,Z1300⟩,(R (R Z1795 u67 67) u115 115),Z2399⟩,⟨⟨(R u1 Z808 1),Z3412,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1436,Z4122,Z1436,Z1436⟩,(R u70 Z1947 70),(R u52 Z2542 52)⟩,⟨⟨(R Z999 u116 116),Z3606,(R Z999 u116 116),(R Z999 u116 116)⟩,Z1535,(R u121 Z2100 121),Z2761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2768,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1004,Z3615,Z1004,Z1004⟩,Z1540,(R u121 Z2109 121)⟩,⟨⟨Z486,(R Z2910 u116 116),Z486,Z486⟩,⟨(R u71 Z1155 71),Z3824,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1634,(R u76 Z2262 76)⟩,⟨⟨(R u6 Z638 6),(R Z3260 u125 125),(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1312,Z4063,Z1312,Z1312⟩,Z1800,Z2411⟩,⟨⟨(R u65 Z826 65),Z3420,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨(R Z1453 u61 61),Z4127,(R Z1453 u61 61),(R Z1453 u61 61)⟩,(R u7 Z1965 7),(R u52 Z2553 52)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2793,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1045,Z3670,Z1045,Z1045⟩,Z1563,(R (R Z2168 u110 110) u122 122)⟩,⟨⟨(R u76 Z554 76),(R u121 Z3037 121),(R u76 Z554 76),(R u76 Z554 76)⟩,⟨Z1194,Z3864,Z1194,Z1194⟩,(R u65 Z1670 65),(R Z2301 u61 61)⟩,⟨⟨(R Z682 u110 110),Z3304,(R Z682 u110 110),(R Z682 u110 110)⟩,⟨Z1368,Z4079,Z1368,Z1368⟩,Z1847,Z2431⟩,⟨⟨Z872,Z3475,Z872,Z872⟩,⟨(R Z1480 u125 125),Z4143,(R Z1480 u125 125),(R Z1480 u125 125)⟩,(R u71 Z2000 71),(R u52 Z2662 52)⟩⟩,⟨⟨⟨(R u1 Z382 1),Z2820,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1079,Z3718,Z1079,Z1079⟩,Z1583,Z2217⟩,⟨⟨(R u76 Z570 76),Z3158,(R u76 Z570 76),(R u76 Z570 76)⟩,⟨(R u57 Z1229 57),Z3886,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1710,Z2335⟩,⟨⟨(R u71 Z723 71),Z3320,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1390,Z4095,Z1390,Z1390⟩,Z1881,(R Z2460 u64 64)⟩,⟨⟨Z900,Z3530,Z900,Z900⟩,⟨Z1499,Z4159,Z1499,Z1499⟩,Z2039,Z2719⟩⟩,⟨⟨⟨Z431,(R u52 Z2860 52),Z431,Z431⟩,⟨(R u7 Z1120 7),Z3762,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1613 u64 64),Z2240⟩,⟨⟨Z607,(R (R (R Z3232 u59 59) u61 61) u64 64),Z607,Z607⟩,⟨Z1270,Z4047,Z1270,Z1270⟩,(R Z1744 u66 66),Z2386⟩,⟨⟨(R u76 Z777 76),Z3373,(R u76 Z777 76),(R u76 Z777 76)⟩,⟨(R u76 Z1415 76),Z4111,(R u76 Z1415 76),(R u76 Z1415 76)⟩,(R u6 Z1918 6),(R u57 Z2497 57)⟩,⟨⟨(R u52 Z958 52),Z3579,(R u52 Z958 52),(R u52 Z958 52)⟩,Z1522,(R u57 Z2072 57),(R Z2748 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2780,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1013,Z3632,Z1013,Z1013⟩,Z1545,Z2124⟩,⟨⟨(R (R Z496 u3 3) u12 12),(R u57 Z2928 57),(R (R Z496 u3 3) u12 12),(R (R Z496 u3 3) u12 12)⟩,⟨Z1164,Z3835,Z1164,Z1164⟩,Z1638,Z2266⟩,⟨⟨(R u6 Z647 6),Z3292,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R Z1320 u122 122),Z4067,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u52 Z1805 52),Z2415⟩,⟨⟨(R u65 Z834 65),Z3427,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨Z1457,Z4131,Z1457,Z1457⟩,(R u7 Z1973 7),Z2574⟩⟩,⟨⟨⟨(R u7 Z297 7),Z2800,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z1054 u69 69),Z3686,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1567,Z2183⟩,⟨⟨(R u76 Z558 76),Z3052,(R u76 Z558 76),(R u76 Z558 76)⟩,⟨Z1202,Z3874,Z1202,Z1202⟩,(R u65 Z1679 65),Z2317⟩,⟨⟨(R u7 Z694 7),Z3308,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1372,Z4083,Z1372,Z1372⟩,(R Z1851 u116 116),Z2435⟩,⟨⟨Z878,Z3495,Z878,Z878⟩,⟨Z1484,(R (R Z4147 u51 51) u115 115),Z1484,Z1484⟩,Z2005,(R u52 Z2666 52)⟩⟩,⟨⟨⟨(R u65 Z396 65),Z2835,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1093 70),Z3729,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1587,Z2221⟩,⟨⟨(R u76 Z574 76),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u57 Z1235 57),Z4035,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1721,Z2340⟩,⟨⟨(R u71 Z730 71),Z3327,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1403,Z4099,Z1403,Z1403⟩,Z1889,Z2470⟩,⟨⟨(R (R Z924 u3 3) u51 51),Z3545,(R (R Z924 u3 3) u51 51),(R (R Z924 u3 3) u51 51)⟩,⟨Z1508,Z4163,Z1508,Z1508⟩,Z2048,(R Z2725 u61 61)⟩⟩,⟨⟨⟨(R u76 Z448 76),(R Z2883 u64 64),(R u76 Z448 76),(R u76 Z448 76)⟩,⟨(R u7 Z1127 7),Z3773,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1619,Z2250⟩,⟨⟨Z613,(R (R Z3237 u59 59) u61 61),Z613,Z613⟩,⟨Z1281,Z4051,Z1281,Z1281⟩,Z1757,Z2390⟩,⟨⟨(R Z789 u72 72),Z3380,(R Z789 u72 72),(R Z789 u72 72)⟩,⟨Z1419,Z4115,Z1419,Z1419⟩,(R u6 Z1924 6),(R u121 Z2519 121)⟩,⟨⟨(R u52 Z969 52),Z3585,(R u52 Z969 52),(R u52 Z969 52)⟩,Z1528,(R u57 Z2080 57),Z2753⟩⟩⟩,⟨⟨⟨⟨(R u76 Z187 76),Z2784,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R Z1027 u5 5),Z3642,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1550,(R Z2140 u58 58)⟩,⟨⟨(R u76 Z506 76),(R u121 Z2938 121),(R u76 Z506 76),(R u76 Z506 76)⟩,⟨Z1174,Z3841,Z1174,Z1174⟩,(R u1 Z1647 1),Z2270⟩,⟨⟨(R u6 Z653 6),Z3296,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1334,(R (R Z4071 u51 51) u115 115),Z1334,Z1334⟩,Z1826,Z2420⟩,⟨⟨Z845,Z3445,Z845,Z845⟩,⟨Z1465,Z4135,Z1465,Z1465⟩,(R u7 Z1978 7),(R (R Z2589 u116 116) u122 122)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z2804,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1065 6),Z3701,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1572,(R Z2194 u59 59)⟩,⟨⟨(R u76 Z562 76),Z3088,(R u76 Z562 76),(R u76 Z562 76)⟩,⟨(R Z1212 u72 72),Z3878,(R Z1212 u72 72),(R Z1212 u72 72)⟩,(R u65 Z1685 65),(R (R Z2326 u110 110) u125 125)⟩,⟨⟨(R u7 Z701 7),Z3312,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1376,Z4087,Z1376,Z1376⟩,Z1858,Z2442⟩,⟨⟨Z886,Z3505,Z886,Z886⟩,⟨Z1488,Z4151,Z1488,Z1488⟩,Z2019,Z2700⟩⟩,⟨⟨⟨(R u65 Z405 65),Z2846,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1100 70),Z3739,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1595,Z2225⟩,⟨⟨(R u76 Z578 76),Z3199,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u121 Z1252 121),Z4039,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1727,Z2345⟩,⟨⟨Z749,Z3335,Z749,Z749⟩,⟨(R u76 Z1407 76),Z4103,(R u76 Z1407 76),(R u76 Z1407 76)⟩,(R Z1900 u69 69),(R Z2483 u110 110)⟩,⟨⟨Z935,Z3564,Z935,Z935⟩,⟨Z1512,Z4167,Z1512,Z1512⟩,(R Z2059 u72 72),Z2730⟩⟩,⟨⟨⟨Z454,Z2895,Z454,Z454⟩,⟨(R u71 Z1139 71),Z3799,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1623,Z2254⟩,⟨⟨Z622,Z3245,Z622,Z622⟩,⟨(R Z1293 u58 58),Z4055,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1774,Z2395⟩,⟨⟨(R u1 Z802 1),Z3386,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1428,Z4119,Z1428,Z1428⟩,(R u70 Z1938 70),(R u121 Z2532 121)⟩,⟨⟨Z983,Z3595,Z983,Z983⟩,Z1532,(R u121 Z2093 121),Z2757⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z2788,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1037,Z3654,Z1037,Z1037⟩,Z1559,Z2158⟩,⟨⟨Z513,(R (R (R u121 Z2945 121) u122 122) u125 125),Z513,Z513⟩,⟨(R Z1186 u8 8),Z3860,(R Z1186 u8 8),(R Z1186 u8 8)⟩,(R u1 Z1655 1),Z2289⟩,⟨⟨(R u70 Z667 70),Z3300,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R Z1347 u59 59),Z4075,(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z1832,Z2425⟩,⟨⟨Z860,Z3469,Z860,Z860⟩,⟨(R Z1476 u125 125),Z4139,(R Z1476 u125 125),(R Z1476 u125 125)⟩,(R u71 Z1993 71),(R u52 Z2658 52)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z2809,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1073 6),Z3710,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1578,Z2206⟩,⟨⟨(R u76 Z566 76),(R Z3101 u122 122),(R u76 Z566 76),(R u76 Z566 76)⟩,⟨(R u57 Z1220 57),Z3882,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1698,Z2331⟩,⟨⟨(R u71 Z714 71),Z3316,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1382,Z4091,Z1382,Z1382⟩,Z1869,Z2450⟩,⟨⟨(R Z896 u66 66),Z3519,(R Z896 u66 66),(R Z896 u66 66)⟩,⟨Z1493,(R (R Z4155 u51 51) u115 115),Z1493,Z1493⟩,Z2028,Z2706⟩⟩,⟨⟨⟨(R u65 Z412 65),(R Z2855 u115 115),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨Z1110,Z3757,Z1110,Z1110⟩,(R Z1609 u64 64),Z2231⟩,⟨⟨Z596,(R (R (R Z3209 u110 110) u122 122) u125 125),Z596,Z596⟩,⟨(R u121 Z1260 121),Z4043,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1736,Z2382⟩,⟨⟨(R u76 Z766 76),Z3351,(R u76 Z766 76),(R u76 Z766 76)⟩,⟨(R u76 Z1411 76),(R (R Z4107 u51 51) u115 115),(R u76 Z1411 76),(R u76 Z1411 76)⟩,(R u6 Z1909 6),(R Z2487 u110 110)⟩,⟨⟨(R (R Z950 u67 67) u115 115),Z3570,(R (R Z950 u67 67) u115 115),(R (R Z950 u67 67) u115 115)⟩,Z1517,(R Z2063 u72 72),Z2739⟩⟩,⟨⟨⟨(R u76 Z463 76),(R Z2906 u116 116),(R u76 Z463 76),(R u76 Z463 76)⟩,⟨(R u71 Z1148 71),Z3816,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1628,(R u76 Z2258 76)⟩,⟨⟨(R Z630 u69 69),Z3255,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1303,Z4059,Z1303,Z1303⟩,(R (R Z1796 u67 67) u115 115),Z2401⟩,⟨⟨(R u1 Z811 1),Z3413,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1440,Z4123,Z1440,Z1440⟩,(R u70 Z1950 70),(R u52 Z2544 52)⟩,⟨⟨(R Z1000 u116 116),Z3610,(R Z1000 u116 116),(R Z1000 u116 116)⟩,Z1536,(R u121 Z2102 121),Z2762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2770,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1006,Z3616,Z1006,Z1006⟩,Z1541,Z2112⟩,⟨⟨Z490,(R Z2911 u116 116),Z490,Z490⟩,⟨(R u71 Z1156 71),Z3829,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1635,Z2263⟩,⟨⟨(R u6 Z641 6),(R Z3261 u125 125),(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1317 u122 122),Z4064,(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z1801,Z2412⟩,⟨⟨(R u65 Z828 65),Z3422,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨(R Z1454 u61 61),Z4128,(R Z1454 u61 61),(R Z1454 u61 61)⟩,(R u7 Z1967 7),(R u52 Z2554 52)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z2794,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z1048,Z3672,Z1048,Z1048⟩,Z1564,(R (R Z2169 u110 110) u122 122)⟩,⟨⟨(R u76 Z555 76),(R u121 Z3038 121),(R u76 Z555 76),(R u76 Z555 76)⟩,⟨Z1196,Z3866,Z1196,Z1196⟩,(R u65 Z1673 65),(R Z2302 u61 61)⟩,⟨⟨Z686,Z3305,Z686,Z686⟩,⟨Z1369,Z4080,Z1369,Z1369⟩,(R Z1848 u116 116),Z2432⟩,⟨⟨Z873,Z3486,Z873,Z873⟩,⟨Z1481,Z4144,Z1481,Z1481⟩,(R u71 Z2002 71),(R u52 Z2663 52)⟩⟩,⟨⟨⟨(R u1 Z383 1),Z2821,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1086 70),Z3719,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1584,Z2218⟩,⟨⟨(R u76 Z571 76),Z3178,(R u76 Z571 76),(R u76 Z571 76)⟩,⟨(R u57 Z1231 57),Z4032,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R Z1716 u2 2),Z2336⟩,⟨⟨(R u71 Z726 71),Z3321,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1393,(R (R Z4096 u51 51) u115 115),Z1393,Z1393⟩,Z1883,(R Z2461 u64 64)⟩,⟨⟨Z903,Z3531,Z903,Z903⟩,⟨Z1500,Z4160,Z1500,Z1500⟩,Z2042,(R Z2721 u61 61)⟩⟩,⟨⟨⟨Z440,(R u52 Z2865 52),Z440,Z440⟩,⟨(R u7 Z1122 7),Z3763,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1616,(R Z2245 u12 12)⟩,⟨⟨Z609,(R (R (R Z3233 u59 59) u61 61) u64 64),Z609,Z609⟩,⟨Z1272,Z4048,Z1272,Z1272⟩,Z1746,Z2387⟩,⟨⟨(R u76 Z778 76),Z3375,(R u76 Z778 76),(R u76 Z778 76)⟩,⟨Z1416,Z4112,Z1416,Z1416⟩,(R u6 Z1920 6),(R u57 Z2505 57)⟩,⟨⟨(R u52 Z964 52),Z3581,(R u52 Z964 52),(R u52 Z964 52)⟩,Z1523,(R u57 Z2074 57),(R Z2750 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2781,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1015,Z3633,Z1015,Z1015⟩,Z1546,Z2126⟩,⟨⟨(R u76 Z501 76),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1165,Z3837,Z1165,Z1165⟩,Z1639,(R u76 Z2267 76)⟩,⟨⟨(R u6 Z648 6),Z3293,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R Z1321 u122 122),Z4068,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u52 Z1811 52),Z2416⟩,⟨⟨(R u65 Z835 65),Z3430,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1459,Z4132,Z1459,Z1459⟩,(R u7 Z1974 7),Z2577⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z2801,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z1057,Z3689,Z1057,Z1057⟩,Z1569,(R Z2191 u59 59)⟩,⟨⟨(R u76 Z559 76),(R (R (R Z3075 u58 58) u59 59) u64 64),(R u76 Z559 76),(R u76 Z559 76)⟩,⟨Z1204,Z3875,Z1204,Z1204⟩,(R u65 Z1681 65),Z2320⟩,⟨⟨(R u7 Z695 7),Z3309,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1373,(R (R Z4084 u51 51) u115 115),Z1373,Z1373⟩,Z1852,Z2436⟩,⟨⟨Z880,Z3498,Z880,Z880⟩,⟨Z1485,Z4148,Z1485,Z1485⟩,Z2011,(R u52 Z2667 52)⟩⟩,⟨⟨⟨(R u65 Z399 65),Z2836,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1095 70),Z3733,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1588,Z2222⟩,⟨⟨(R u76 Z575 76),(R (R Z3182 u61 61) u64 64),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u121 Z1246 121),Z4036,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1722,Z2341⟩,⟨⟨(R u71 Z732 71),Z3328,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R u76 Z1404 76),Z4100,(R u76 Z1404 76),(R u76 Z1404 76)⟩,Z1890,Z2471⟩,⟨⟨Z925,Z3547,Z925,Z925⟩,⟨Z1509,Z4164,Z1509,Z1509⟩,Z2049,(R Z2726 u61 61)⟩⟩,⟨⟨⟨(R u76 Z450 76),Z2887,(R u76 Z450 76),(R u76 Z450 76)⟩,⟨(R u7 Z1129 7),Z3774,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1620,Z2251⟩,⟨⟨Z616,Z3242,Z616,Z616⟩,⟨Z1286,Z4052,Z1286,Z1286⟩,(R (R Z1769 u3 3) u51 51),Z2392⟩,⟨⟨Z792,Z3382,Z792,Z792⟩,⟨(R u76 Z1420 76),Z4116,(R u76 Z1420 76),(R u76 Z1420 76)⟩,(R u6 Z1925 6),(R u121 Z2522 121)⟩,⟨⟨Z972,Z3589,Z972,Z972⟩,Z1529,(R u57 Z2081 57),Z2754⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z2785,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨Z1032,Z3644,Z1032,Z1032⟩,Z1552,(R Z2141 u58 58)⟩,⟨⟨(R u76 Z507 76),(R u121 Z2942 121),(R u76 Z507 76),(R u76 Z507 76)⟩,⟨Z1176,Z3854,Z1176,Z1176⟩,(R u1 Z1649 1),Z2276⟩,⟨⟨Z656,Z3297,Z656,Z656⟩,⟨(R Z1344 u59 59),Z4072,(R Z1344 u59 59),(R Z1344 u59 59)⟩,Z1827,Z2421⟩,⟨⟨Z847,Z3446,Z847,Z847⟩,⟨Z1466,Z4136,Z1466,Z1466⟩,Z1979,(R (R Z2591 u116 116) u122 122)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z2805,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u6 Z1067 6),Z3703,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1573,(R Z2195 u59 59)⟩,⟨⟨(R u76 Z563 76),Z3097,(R u76 Z563 76),(R u76 Z563 76)⟩,⟨(R Z1213 u72 72),Z3879,(R Z1213 u72 72),(R Z1213 u72 72)⟩,Z1687,(R (R Z2327 u110 110) u125 125)⟩,⟨⟨(R u7 Z703 7),Z3313,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1377,Z4088,Z1377,Z1377⟩,Z1860,Z2444⟩,⟨⟨Z889,Z3506,Z889,Z889⟩,⟨Z1490,Z4152,Z1490,Z1490⟩,Z2022,Z2701⟩⟩,⟨⟨⟨(R u65 Z408 65),Z2847,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1102 70),Z3746,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1599,Z2226⟩,⟨⟨(R u76 Z579 76),(R (R (R Z3205 u110 110) u122 122) u125 125),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u121 Z1255 121),Z4040,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1730,Z2346⟩,⟨⟨Z755,Z3337,Z755,Z755⟩,⟨Z1408,Z4104,Z1408,Z1408⟩,(R Z1901 u69 69),(R Z2484 u110 110)⟩,⟨⟨(R (R Z947 u67 67) u115 115),Z3566,(R (R Z947 u67 67) u115 115),(R (R Z947 u67 67) u115 115)⟩,Z1513,(R Z2060 u72 72),Z2732⟩⟩,⟨⟨⟨Z457,Z2899,Z457,Z457⟩,⟨(R u71 Z1142 71),Z3801,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1624,Z2255⟩,⟨⟨Z625,Z3246,Z625,Z625⟩,⟨(R Z1294 u58 58),Z4056,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1777,Z2396⟩,⟨⟨(R u1 Z804 1),Z3388,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1431,Z4120,Z1431,Z1431⟩,(R u70 Z1941 70),(R Z2537 u115 115)⟩,⟨⟨Z988,Z3596,Z988,Z988⟩,Z1533,(R u121 Z2096 121),Z2758⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z2790,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z1039,Z3661,Z1039,Z1039⟩,Z1560,(R (R Z2164 u110 110) u122 122)⟩,⟨⟨Z516,(R u121 Z3026 121),Z516,Z516⟩,⟨(R Z1187 u8 8),Z3861,(R Z1187 u8 8),(R Z1187 u8 8)⟩,(R u1 Z1656 1),(R Z2297 u61 61)⟩,⟨⟨(R u70 Z670 70),Z3301,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R Z1348 u59 59),Z4076,(R Z1348 u59 59),(R Z1348 u59 59)⟩,Z1836,Z2427⟩,⟨⟨Z863,Z3470,Z863,Z863⟩,⟨(R Z1477 u125 125),Z4140,(R Z1477 u125 125),(R Z1477 u125 125)⟩,(R u71 Z1994 71),(R u52 Z2659 52)⟩⟩,⟨⟨⟨(R u1 Z376 1),Z2810,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1074 6),Z3713,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1579,Z2209⟩,⟨⟨(R u76 Z567 76),(R (R Z3102 u116 116) u122 122),(R u76 Z567 76),(R u76 Z567 76)⟩,⟨(R u57 Z1223 57),Z3883,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1701,Z2332⟩,⟨⟨(R u71 Z717 71),Z3317,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1384,Z4092,Z1384,Z1384⟩,(R Z1874 u5 5),(R Z2456 u64 64)⟩,⟨⟨(R Z897 u66 66),Z3521,(R Z897 u66 66),(R Z897 u66 66)⟩,⟨Z1494,(R (R Z4156 u51 51) u115 115),Z1494,Z1494⟩,(R Z2033 u8 8),Z2707⟩⟩,⟨⟨⟨Z417,(R Z2857 u115 115),Z417,Z417⟩,⟨(R u7 Z1113 7),Z3758,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R Z1610 u64 64),Z2234⟩,⟨⟨Z599,(R (R Z3210 u110 110) u122 122),Z599,Z599⟩,⟨(R u121 Z1261 121),Z4044,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R Z1741 u66 66),Z2383⟩,⟨⟨(R u76 Z771 76),Z3353,(R u76 Z771 76),(R u76 Z771 76)⟩,⟨Z1412,Z4108,Z1412,Z1412⟩,(R u6 Z1912 6),Z2488⟩,⟨⟨Z951,Z3572,Z951,Z951⟩,Z1518,Z2064,Z2742⟩⟩,⟨⟨⟨Z466,(R Z2907 u116 116),Z466,Z466⟩,⟨(R u71 Z1150 71),Z3817,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1629,(R u76 Z2259 76)⟩,⟨⟨(R Z631 u69 69),Z3256,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1306,Z4060,Z1306,Z1306⟩,(R (R Z1797 u67 67) u115 115),Z2404⟩,⟨⟨Z814,Z3415,Z814,Z814⟩,⟨(R Z1450 u61 61),Z4124,(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R Z1952 u110 110),(R u52 Z2545 52)⟩,⟨⟨(R Z1001 u116 116),Z3611,(R Z1001 u116 116),(R Z1001 u116 116)⟩,Z1537,(R u121 Z2104 121),Z2764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z2771,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z1008,Z3619,Z1008,Z1008⟩,Z1543,Z2117⟩,⟨⟨Z493,(R u57 Z2926 57),Z493,Z493⟩,⟨Z1158,Z3830,Z1158,Z1158⟩,Z1636,(R u76 Z2264 76)⟩,⟨⟨(R u6 Z642 6),(R Z3263 u125 125),(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R Z1318 u122 122),Z4065,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u52 Z1802 52),Z2413⟩,⟨⟨(R u65 Z830 65),Z3424,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1455,Z4129,Z1455,Z1455⟩,(R u7 Z1968 7),(R Z2566 u58 58)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z2796,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z1051 u69 69),Z3675,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1565,Z2170⟩,⟨⟨(R u76 Z556 76),(R u121 Z3041 121),(R u76 Z556 76),(R u76 Z556 76)⟩,⟨Z1198,Z3868,Z1198,Z1198⟩,(R u65 Z1675 65),Z2313⟩,⟨⟨(R u7 Z688 7),Z3306,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1370,Z4081,Z1370,Z1370⟩,(R Z1849 u116 116),Z2433⟩,⟨⟨Z875,Z3488,Z875,Z875⟩,⟨Z1482,Z4145,Z1482,Z1482⟩,(R u71 Z2003 71),(R u52 Z2664 52)⟩⟩,⟨⟨⟨(R u1 Z385 1),(R Z2829 u51 51),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u70 Z1089 70),Z3722,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1585,Z2219⟩,⟨⟨(R u76 Z572 76),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u76 Z572 76),(R u76 Z572 76)⟩,⟨(R u57 Z1232 57),Z4033,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R Z1717 u2 2),Z2337⟩,⟨⟨(R u71 Z727 71),Z3323,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R Z1400 u12 12),Z4097,(R Z1400 u12 12),(R Z1400 u12 12)⟩,Z1884,Z2467⟩,⟨⟨Z909,Z3534,Z909,Z909⟩,⟨Z1502,Z4161,Z1502,Z1502⟩,Z2043,(R Z2722 u61 61)⟩⟩,⟨⟨⟨(R (R Z442 u2 2) u12 12),Z2869,(R (R Z442 u2 2) u12 12),(R (R Z442 u2 2) u12 12)⟩,⟨(R u7 Z1124 7),Z3767,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1617,(R Z2247 u12 12)⟩,⟨⟨Z610,(R (R (R Z3234 u59 59) u61 61) u64 64),Z610,Z610⟩,⟨Z1275,Z4049,Z1275,Z1275⟩,Z1748,Z2388⟩,⟨⟨Z781,Z3376,Z781,Z781⟩,⟨(R u76 Z1417 76),Z4113,(R u76 Z1417 76),(R u76 Z1417 76)⟩,(R u6 Z1921 6),(R u57 Z2506 57)⟩,⟨⟨(R u52 Z966 52),Z3582,(R u52 Z966 52),(R u52 Z966 52)⟩,Z1525,(R u57 Z2076 57),(R Z2751 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z2782,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z1019,Z3635,Z1019,Z1019⟩,Z1547,Z2130⟩,⟨⟨(R u76 Z503 76),(R u121 Z2936 121),(R u76 Z503 76),(R u76 Z503 76)⟩,⟨Z1168,Z3839,Z1168,Z1168⟩,Z1640,(R u76 Z2268 76)⟩,⟨⟨(R u6 Z650 6),Z3294,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1322,Z4069,Z1322,Z1322⟩,(R u52 Z1819 52),Z2418⟩,⟨⟨(R u65 Z837 65),Z3441,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨Z1460,Z4133,Z1460,Z1460⟩,(R u7 Z1976 7),Z2586⟩⟩,⟨⟨⟨(R u71 Z311 71),Z2802,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1060 6),Z3690,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1570,Z2192⟩,⟨⟨(R u76 Z560 76),Z3084,(R u76 Z560 76),(R u76 Z560 76)⟩,⟨Z1207,Z3876,Z1207,Z1207⟩,(R u65 Z1682 65),(R (R Z2323 u110 110) u125 125)⟩,⟨⟨(R u7 Z697 7),Z3310,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1374,Z4085,Z1374,Z1374⟩,Z1853,Z2439⟩,⟨⟨Z882,Z3500,Z882,Z882⟩,⟨Z1486,Z4149,Z1486,Z1486⟩,Z2013,(R u52 (R Z2668 u51 51) 52)⟩⟩,⟨⟨⟨(R u65 Z402 65),Z2840,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1097 70),Z3735,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1590,Z2223⟩,⟨⟨(R u76 Z576 76),(R (R Z3183 u58 58) u61 61),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u121 Z1249 121),Z4037,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1724,Z2342⟩,⟨⟨Z735,Z3331,Z735,Z735⟩,⟨Z1405,Z4101,Z1405,Z1405⟩,Z1892,Z2481⟩,⟨⟨Z926,Z3548,Z926,Z926⟩,⟨Z1510,Z4165,Z1510,Z1510⟩,Z2051,Z2727⟩⟩,⟨⟨⟨(R u76 Z451 76),Z2888,(R u76 Z451 76),(R u76 Z451 76)⟩,⟨(R u7 Z1130 7),Z3778,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1621,Z2252⟩,⟨⟨Z618,Z3243,Z618,Z618⟩,⟨(R Z1291 u58 58),Z4053,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R (R Z1770 u3 3) u51 51),Z2393⟩,⟨⟨(R u1 Z795 1),Z3384,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨(R u76 Z1421 76),(R (R Z4117 u51 51) u115 115),(R u76 Z1421 76),(R u76 Z1421 76)⟩,Z1926,(R u121 Z2523 121)⟩,⟨⟨Z978,Z3591,Z978,Z978⟩,Z1530,(R u57 Z2083 57),Z2755⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z2786,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1034,Z3645,Z1034,Z1034⟩,Z1553,(R Z2142 u58 58)⟩,⟨⟨(R u76 Z510 76),(R u121 Z2943 121),(R u76 Z510 76),(R u76 Z510 76)⟩,⟨Z1178,Z3858,Z1178,Z1178⟩,(R u1 Z1650 1),Z2280⟩,⟨⟨(R u70 Z661 70),Z3298,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1345 u59 59),Z4073,(R Z1345 u59 59),(R Z1345 u59 59)⟩,Z1829,Z2422⟩,⟨⟨Z854,Z3454,Z854,Z854⟩,⟨Z1468,Z4137,Z1468,Z1468⟩,(R u71 Z1988 71),(R Z2592 u122 122)⟩⟩,⟨⟨⟨Z368,Z2806,Z368,Z368⟩,⟨(R u6 Z1069 6),Z3707,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1575,(R Z2196 u59 59)⟩,⟨⟨(R u76 Z564 76),(R (R Z3099 u116 116) u122 122),(R u76 Z564 76),(R u76 Z564 76)⟩,⟨(R Z1215 u72 72),Z3880,(R Z1215 u72 72),(R Z1215 u72 72)⟩,Z1693,(R Z2328 u125 125)⟩,⟨⟨(R u7 Z704 7),Z3314,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1379,Z4089,Z1379,Z1379⟩,Z1863,Z2446⟩,⟨⟨(R Z892 u66 66),Z3512,(R Z892 u66 66),(R Z892 u66 66)⟩,⟨Z1491,(R (R Z4153 u51 51) u115 115),Z1491,Z1491⟩,Z2023,Z2703⟩⟩,⟨⟨⟨(R u65 Z409 65),(R Z2853 u115 115),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u70 Z1103 70),Z3749,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1601,Z2228⟩,⟨⟨Z580,(R (R Z3206 u122 122) u125 125),Z580,Z580⟩,⟨(R u121 Z1257 121),Z4041,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1731,Z2348⟩,⟨⟨(R (R Z760 u8 8) u12 12),Z3339,(R (R Z760 u8 8) u12 12),(R (R Z760 u8 8) u12 12)⟩,⟨(R u76 Z1409 76),Z4105,(R u76 Z1409 76),(R u76 Z1409 76)⟩,(R Z1904 u69 69),(R Z2485 u110 110)⟩,⟨⟨(R (R Z948 u67 67) u115 115),Z3568,(R (R Z948 u67 67) u115 115),(R (R Z948 u67 67) u115 115)⟩,Z1514,(R Z2061 u72 72),Z2733⟩⟩,⟨⟨⟨(R u76 Z459 76),Z2900,(R u76 Z459 76),(R u76 Z459 76)⟩,⟨(R u71 Z1144 71),Z3803,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1626,(R u76 Z2256 76)⟩,⟨⟨(R Z627 u69 69),Z3247,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1295 u58 58),(R (R Z4057 u51 51) u115 115),(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1783,Z2398⟩,⟨⟨(R u1 Z806 1),Z3390,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1434,Z4121,Z1434,Z1434⟩,(R u70 Z1944 70),Z2541⟩,⟨⟨Z998,Z3602,Z998,Z998⟩,Z1534,(R u121 Z2098 121),Z2760⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z2791,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1041,Z3663,Z1041,Z1041⟩,Z1561,(R (R Z2166 u110 110) u122 122)⟩,⟨⟨Z519,(R u121 Z3028 121),Z519,Z519⟩,⟨Z1191,Z3862,Z1191,Z1191⟩,(R u1 Z1658 1),(R Z2299 u61 61)⟩,⟨⟨(R u70 Z673 70),Z3302,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1351,Z4077,Z1351,Z1351⟩,Z1838,Z2429⟩,⟨⟨(R Z866 u2 2),Z3472,(R Z866 u2 2),(R Z866 u2 2)⟩,⟨(R Z1478 u125 125),(R (R Z4141 u51 51) u115 115),(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R u71 Z1997 71),(R u52 Z2660 52)⟩⟩,⟨⟨⟨(R u1 Z377 1),Z2814,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1076 6),Z3715,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1581,Z2214⟩,⟨⟨(R u76 Z568 76),(R Z3103 u116 116),(R u76 Z568 76),(R u76 Z568 76)⟩,⟨(R u57 Z1225 57),Z3884,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1704,Z2333⟩,⟨⟨(R u71 Z720 71),Z3318,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1386,Z4093,Z1386,Z1386⟩,(R Z1875 u5 5),(R Z2458 u64 64)⟩,⟨⟨Z898,Z3522,Z898,Z898⟩,⟨Z1496,(R (R Z4157 u51 51) u115 115),Z1496,Z1496⟩,(R Z2034 u8 8),Z2712⟩⟩,⟨⟨⟨Z421,(R Z2858 u115 115),Z421,Z421⟩,⟨(R u7 Z1116 7),Z3759,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1611 u64 64),Z2235⟩,⟨⟨(R Z601 u5 5),Z3211,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1263,Z4045,Z1263,Z1263⟩,(R Z1742 u66 66),Z2384⟩,⟨⟨(R u76 Z772 76),Z3357,(R u76 Z772 76),(R u76 Z772 76)⟩,⟨(R u76 Z1413 76),Z4109,(R u76 Z1413 76),(R u76 Z1413 76)⟩,(R u6 Z1914 6),(R u57 Z2493 57)⟩,⟨⟨Z952,Z3574,Z952,Z952⟩,Z1519,(R u57 Z2067 57),Z2745⟩⟩,⟨⟨⟨(R Z472 u66 66),(R Z2908 u116 116),(R Z472 u66 66),(R Z472 u66 66)⟩,⟨(R u71 Z1152 71),Z3818,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1630,Z2260⟩,⟨⟨Z633,(R Z3258 u125 125),Z633,Z633⟩,⟨Z1307,Z4061,Z1307,Z1307⟩,(R (R Z1798 u67 67) u115 115),Z2409⟩,⟨⟨(R u65 Z821 65),Z3417,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨(R Z1451 u61 61),Z4125,(R Z1451 u61 61),(R Z1451 u61 61)⟩,Z1958,Z2547⟩,⟨⟨(R Z1002 u116 116),Z3613,(R Z1002 u116 116),(R Z1002 u116 116)⟩,Z1538,(R u121 Z2106 121),Z2765⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438390 ok2438390)
