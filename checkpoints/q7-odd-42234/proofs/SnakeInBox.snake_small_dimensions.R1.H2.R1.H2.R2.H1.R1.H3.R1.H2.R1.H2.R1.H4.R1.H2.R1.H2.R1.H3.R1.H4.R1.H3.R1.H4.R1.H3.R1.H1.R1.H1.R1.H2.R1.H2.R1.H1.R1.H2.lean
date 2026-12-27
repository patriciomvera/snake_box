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
private def s2438390 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 1144046262788374702) (lf 286739) (lf 286739)) (node (lf 10994736874783114616866) (lf 3391859) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 96114251527134608588390430) (lf 9076798002144061571222)) (node (node (lf 1252030385236402194) (lf 140754468831420) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 62125695672361) (lf 119858981978166) (lf 62125695672361) (lf 62125695672361)) (lf 6644392003) (lf 16980385949)) (node (node (lf 4093878293) (lf 3195149) (lf 4093878293) (lf 4093878293)) (node (lf 105015777091735) (lf 123159932829786) (lf 105015777091735) (lf 105015777091735)) (lf 1663051) (lf 15101272273)) (node (node (lf 12013887651) (lf 3440955) (lf 12013887651) (lf 12013887651)) (lf 102816351084699) (lf 53331750395977) (lf 131407411962059))) (node (node (node (lf 1679533) (lf 141303419117745) (lf 1679533) (lf 1679533)) (node (lf 3020251173) (lf 3391869) (lf 3020251173) (lf 3020251173)) (lf 140200551833775) (lf 12691900407449987498056)) (node (node (lf 10805764233) (lf 1153061708850118878) (lf 10805764233) (lf 10805764233)) (node (lf 1080961229026328744) (lf 1523770) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 55531042086981) (lf 53332690001951)) (node (node (lf 6375612447) (lf 3326229) (lf 6375612447) (lf 6375612447)) (node (lf 35737953558569) (lf 128658162139236) (lf 35737953558569) (lf 35737953558569)) (lf 129207314800843) (lf 15772442819)) (node (node (lf 99517413531813) (lf 3162439) (lf 99517413531813) (lf 99517413531813)) (lf 35738221977645) (lf 1080987069898670284) (lf 68726792478797))) (node (node (node (lf 3422740499) (lf 1728691) (lf 3422740499) (lf 3422740499)) (node (lf 15906218149) (lf 109962437656616) (lf 15906218149) (lf 15906218149)) (lf 11806208975238779568160) (lf 136904298930377)) (node (node (lf 828750302433935496) (lf 141304224751841) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 12148170899) (lf 138551351017536) (lf 12148170899) (lf 12148170899)) (lf 1026937276964864197) (lf 140202833862871)) (node (node (lf 14966841503) (lf 3326241) (lf 14966841503) (lf 14966841503)) (node (lf 136901614297257) (lf 139654083887216) (lf 136901614297257) (lf 136901614297257)) (lf 14027432133) (lf 1062975421309026468)) (node (node (lf 100617059377319) (lf 3424597) (lf 100617059377319) (lf 100617059377319)) (lf 139100906021021) (lf 14698602707) (lf 139104127639757))) (node (node (node (lf 1243022086335799314) (lf 140754200477880) (lf 1243022086335799314) (lf 1243022086335799314)) (node (lf 11879702695) (lf 116560312827956) (lf 11879702695) (lf 11879702695)) (lf 141300197728417) (lf 14698504347)) (node (node (lf 120407060603027) (lf 3195139) (lf 120407060603027) (lf 120407060603027)) (node (lf 101716973740197) (lf 125358553464916) (lf 101716973740197) (lf 101716973740197)) (lf 48933703852103) (lf 9371950412022486253726)) (node (node (lf 1335331) (lf 3522861) (lf 1335331) (lf 1335331)) (lf 33539064422427) (lf 7449862223) (lf 61030211084363)) (node (node (lf 92919941079177) (lf 3440993) (lf 92919941079177) (lf 92919941079177)) (lf 35738356244527) (lf 972894631594852500) (lf 69826572574827)))) (node (node (node (node (lf 1597587) (lf 1144045712696787118) (lf 1597587) (lf 1597587)) (node (lf 102815948431523) (lf 3539315) (lf 102815948431523) (lf 102815948431523)) (lf 106115691405471) (lf 1777753)) (node (node (lf 14429642899) (lf 210015244632126) (lf 14429642899) (lf 14429642899)) (node (lf 11216124835161333678124) (lf 128655075131446) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 15235326147) (lf 1008926177527169180)) (node (node (lf 12684861595) (lf 3326221) (lf 12684861595) (lf 12684861595)) (node (lf 105015642742935) (lf 131956025983066) (lf 105015642742935) (lf 105015642742935)) (lf 58829979623499) (lf 141302345375905)) (node (node (lf 29139809902627) (lf 3277119) (lf 29139809902627) (lf 29139809902627)) (lf 846779546229620890) (lf 12396644407632502292552) (lf 1071986469458690250))) (node (node (node (lf 647215) (lf 9445818464107209818288) (lf 647215) (lf 647215)) (node (lf 7315267629) (lf 3506557) (lf 7315267629) (lf 7315267629)) (lf 9371810785588751548574) (lf 14564384981)) (node (node (lf 14563860617) (lf 1148553160883421374) (lf 14563860617) (lf 14563860617)) (node (lf 3691421747) (lf 138550948364346) (lf 3691421747) (lf 3691421747)) (lf 117111478853827) (lf 69825364451415)) (node (node (lf 4228112407) (lf 3277079) (lf 4228112407) (lf 4228112407)) (node (lf 66524816023605) (lf 139653278580836) (lf 66524816023605) (lf 66524816023605)) (lf 1679437) (lf 7315693667)) (node (node (lf 810742502202319010) (lf 3162443) (lf 810742502202319010) (lf 810742502202319010)) (lf 68723839311901) (lf 6107603027) (lf 68727060930637))) (node (node (node (lf 10403094675) (lf 16712130743) (lf 10403094675) (lf 10403094675)) (node (lf 3288719403) (lf 123156577386536) (lf 3288719403) (lf 3288719403)) (lf 106115691421873) (lf 9150593986187843240136)) (node (node (lf 972878685320429704) (lf 141304224555201) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 12550824099) (lf 119860189937736) (lf 12550824099) (lf 12550824099)) (lf 1468216364308684866) (lf 122610245099727)) (node (node (lf 53330676293661) (lf 3309861) (lf 53330676293661) (lf 53330676293661)) (lf 136902151184565) (lf 15906480325) (lf 7584129065)) (node (node (lf 100067236446375) (lf 3408215) (lf 100067236446375) (lf 100067236446375)) (lf 139101174472877) (lf 14698569875) (lf 132507057823917))) (node (node (node (lf 14295408787) (lf 140754200232120) (lf 14295408787) (lf 14295408787)) (node (lf 12819226795) (lf 125356405981236) (lf 12819226795) (lf 12819226795)) (lf 9445602264933595545760) (lf 15101288653)) (node (node (lf 120409073901723) (lf 3293443) (lf 120409073901723) (lf 120409073901723)) (node (lf 846777897163571364) (lf 136353669906516) (lf 846777897163571364) (lf 846777897163571364)) (lf 114912455614661) (lf 53332689952801)) (node (node (lf 2886000675) (lf 3260721) (lf 2886000675) (lf 2886000675)) (lf 11584834534455804051482) (lf 16040730831) (lf 58830516477995)) (node (node (lf 6789194545579406164104) (lf 3178857) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 35738356211743) (lf 12617996333166656897094) (lf 69826572574767)))) (node (node (node (node (lf 13490266249) (lf 13577312605488510795824) (lf 13490266249) (lf 13490266249)) (node (lf 129204361715875) (lf 3424633) (lf 129204361715875) (lf 129204361715875)) (lf 140200686117047) (lf 53332287348809)) (node (node (lf 100615985488019) (lf 141304358953199) (lf 100615985488019) (lf 100615985488019)) (node (lf 106114751783081) (lf 139650191573046) (lf 106114751783081) (lf 106114751783081)) (lf 15235375299) (lf 1135030265628426396)) (node (node (lf 1319069) (lf 3260687) (lf 1319069) (lf 1319069)) (node (lf 9076653869361651925142) (lf 125359358771296) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 12175328513094859710530) (lf 6778806339)) (node (node (lf 55528894341157) (lf 3408193) (lf 55528894341157) (lf 55528894341157)) (lf 35738222026797) (lf 123709085573321) (lf 1071985919098699946))) (node (node (node (lf 1695919) (lf 811059) (lf 1695919) (lf 1695919)) (node (lf 11879686315) (lf 3408255) (lf 11879686315) (lf 11879686315)) (lf 1581121) (lf 136903762043081)) (node (node (lf 14563942549) (lf 141304359002305) (lf 14563942549) (lf 14563942549)) (node (lf 3959873587) (lf 117660629778496) (lf 3959873587) (lf 3959873587)) (lf 125908377182403) (lf 69825364418639)) (node (node (lf 10805829783) (lf 3244315) (lf 10805829783) (lf 10805829783)) (node (lf 106115288719541) (lf 2064508) (lf 106115288719541) (lf 106115288719541)) (lf 5436448837) (lf 7315693637)) (node (node (lf 1368103) (lf 3391821) (lf 1368103) (lf 1368103)) (lf 106115557187765) (lf 5839151171) (lf 110016382146554406048989228))) (node (node (node (lf 12013723795) (lf 1144050661371592886) (lf 12013723795) (lf 12013723795)) (node (lf 3154468903) (lf 131952670539816) (lf 3154468903) (lf 3154468903)) (lf 141300197744825) (lf 1558297154224275482)) (node (node (lf 50031738740763) (lf 141303419248833) (lf 50031738740763) (lf 50031738740763)) (node (lf 33538930286643) (lf 128656283091016) (lf 33538930286643) (lf 33538930286643)) (lf 118211393151171) (lf 140202699612319)) (node (node (lf 12953329823) (lf 3309863) (lf 12953329823) (lf 12953329823)) (lf 12953526441) (lf 5436465223) (lf 8121098313)) (node (node (lf 2751782949) (lf 3359067) (lf 2751782949) (lf 2751782949)) (lf 7084401006900703232156) (lf 46734814781461) (lf 139104127590573))) (node (node (node (lf 12147990677) (lf 25502392380) (lf 12147990677) (lf 12147990677)) (node (lf 16040583343) (lf 136351522422836) (lf 16040583343) (lf 16040583343)) (lf 1597507) (lf 16980336853)) (node (node (lf 981886983952629915) (lf 3449251) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 846777897163456660) (lf 123159664394326) (lf 846777897163456660) (lf 846777897163456660)) (lf 114912455614601) (lf 12986944728738332016672)) (node (node (lf 87650737709102135901454371) (lf 3506485) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 105016045559979) (lf 14966972615) (lf 13355929156955920744490)) (node (node (lf 828759099802173576) (lf 3457387) (lf 828759099802173576) (lf 828759099802173576)) (lf 34638576148527) (lf 12617996333166656798742) (lf 140203907735787)))) (node (node (node (node (lf 630829) (lf 141303419363537) (lf 630829) (lf 630829)) (node (lf 1053937981860438178) (lf 3539321) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 105015911309471) (lf 66526963769429)) (node (node (lf 963870386419851410) (lf 141304358887615) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 132503030833321) (lf 117660227125306) (lf 132503030833321) (lf 132503030833321)) (lf 46734412128323) (lf 69825498701915)) (node (node (lf 1302559) (lf 3195157) (lf 1302559) (lf 1302559)) (node (lf 1515577) (lf 136354475212896) (lf 1515577) (lf 1515577)) (lf 129206375243971) (lf 13060772240729089523746)) (node (node (lf 125905424130211) (lf 3178821) (lf 125905424130211) (lf 125905424130211)) (lf 33539064504349) (lf 132505178579145) (lf 62129722712141))) (node (node (node (lf 1812111379) (lf 2023635) (lf 1812111379) (lf 1812111379)) (node (lf 11879686309) (lf 98967321215016) (lf 11879686309) (lf 11879686309)) (lf 35738222010401) (lf 15101272277)) (node (node (lf 12416458889) (lf 141304358904033) (lf 12416458889) (lf 12416458889)) (node (lf 3959840787) (lf 1572928) (lf 3959840787) (lf 3959840787)) (lf 125908377247941) (lf 123710025195727)) (node (node (lf 12819095707) (lf 3178785) (lf 12819095707) (lf 12819095707)) (node (lf 106115288719529) (lf 138554169589866) (lf 106115288719529) (lf 106115288719529)) (lf 14027432139) (lf 130307497435301)) (node (node (lf 30239724199971) (lf 3244369) (lf 30239724199971) (lf 30239724199971)) (lf 103916399665325) (lf 14430150867) (lf 132507057873069))) (node (node (node (lf 1220629) (lf 141303956299961) (lf 1220629) (lf 1220629)) (node (lf 7449468967) (lf 100067638165556) (lf 7449468967) (lf 7449468967)) (lf 106115557171377) (lf 14967070923)) (node (node (lf 87421711769747) (lf 9482770504547611443392) (lf 87421711769747) (lf 87421711769747)) (node (lf 11363464596172608782372) (lf 139651399532616) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 1646665) (lf 8265145767599913156766)) (node (node (lf 15100813469) (lf 3260715) (lf 15100813469) (lf 15100813469)) (lf 9150449853405433594024) (lf 6375989323) (lf 1621361844068057160)) (node (node (lf 2751766537) (lf 3318163) (lf 2751766537) (lf 2751766537)) (lf 9298010295745849426076) (lf 1531272257522401300) (lf 9298240007368015970476))) (node (node (node (lf 954862087519248530) (lf 17249050861) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 35737416622125) (lf 105565330604086) (lf 35737416622125) (lf 35737416622125)) (lf 6644342851) (lf 15101239501)) (node (node (lf 1946378261) (lf 3383707) (lf 1946378261) (lf 1946378261)) (node (lf 11437260579666835947558) (lf 131955757547606) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 936859236700815496) (lf 17248821471)) (node (node (lf 15235063971) (lf 3424567) (lf 15235063971) (lf 15235063971)) (lf 103916399583387) (lf 1712209) (lf 131407546245291)) (node (node (lf 32438613270563) (lf 3309935) (lf 32438613270563) (lf 32438613270563)) (lf 69823216705567) (lf 135804653068487) (lf 140203907735727))))) (node (node (node (node (node (lf 548883) (lf 1080995317913600174) (lf 548883) (lf 548883)) (node (lf 96218878664867) (lf 3424627) (lf 96218878664867) (lf 96218878664867)) (lf 96114251522628260181950494) (lf 9076770979996205891734)) (node (node (lf 1252047977422446610) (lf 2089087) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 62126769446957) (lf 123157516910646) (lf 62126769446957) (lf 62126769446957)) (lf 13356277955) (lf 16980287693)) (node (node (lf 10478020867438799962132) (lf 3244301) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 135802505339063) (lf 125358956118106) (lf 135802505339063) (lf 135802505339063)) (lf 43435877294147) (lf 17248821465)) (node (node (lf 15235113123) (lf 3522875) (lf 15235113123) (lf 15235113123)) (lf 855787295844221098) (lf 62127843418185) (lf 131407411962027))) (node (node (node (lf 13691617436) (lf 1153054011731837136) (lf 13691617436) (lf 13691617436)) (node (lf 4094009387) (lf 3416479) (lf 4094009387) (lf 4094009387)) (lf 140200551833759) (lf 123709622509781)) (node (node (lf 12416458903) (lf 1153061708850118846) (lf 12416458903) (lf 12416458903)) (node (lf 1080969475564880044) (lf 128655343566906) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 11953940561512800755778) (lf 69825498701903)) (node (node (lf 2080595991) (lf 3162391) (lf 2080595991) (lf 2080595991)) (node (lf 66524816023607) (lf 131956697071716) (lf 66524816023607) (lf 66524816023607)) (lf 129207314768067) (lf 15772442787)) (node (node (lf 125905692598437) (lf 3227975) (lf 125905692598437) (lf 125905692598437)) (lf 35738221977629) (lf 1080987069898653896) (lf 68726792478765))) (node (node (node (lf 5570224147) (lf 135255098540210) (lf 5570224147) (lf 5570224147)) (node (lf 15906349229) (lf 116559507521576) (lf 15906349229) (lf 15906349229)) (lf 11806208975238779502624) (lf 15101272265)) (node (node (lf 972865490509791368) (lf 141304224751809) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 12550856883) (lf 139650862661696) (lf 12550856883) (lf 12550856883)) (lf 1630279) (lf 123710025162911)) (node (node (lf 8191210140627843104918) (lf 3522851) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 16711622839) (lf 138555109113976) (lf 16711622839) (lf 16711622839)) (lf 1712333) (lf 129757741613220)) (node (node (lf 100617059360931) (lf 3490133) (lf 100617059360931) (lf 100617059360931)) (lf 106115557138605) (lf 14430134467) (lf 139104127639725))) (node (node (node (lf 1243039678521843730) (lf 1153058410315055288) (lf 1243039678521843730) (lf 1243039678521843730)) (node (lf 12819243183) (lf 117659824472116) (lf 12819243183) (lf 12819243183)) (lf 141300197630113) (lf 120410684874907)) (node (node (lf 120409073885339) (lf 3219847) (lf 120409073885339) (lf 120409073885339)) (node (lf 103915996995749) (lf 1736788) (lf 103915996995749) (lf 103915996995749)) (lf 5436416071) (lf 1843297)) (node (node (lf 2617548835) (lf 3440943) (lf 2617548835) (lf 2617548835)) (lf 34638576115739) (lf 14027448523) (lf 59930565173323)) (node (node (lf 97318121824393) (lf 3490145) (lf 97318121824393) (lf 97318121824393)) (lf 35738356244511) (lf 1761367) (lf 62129856929871)))) (node (node (node (node (lf 1597603) (lf 1974385) (lf 1597603) (lf 1597603)) (node (lf 129204227498147) (lf 3252619) (lf 129204227498147) (lf 129204227498147)) (lf 140200686117051) (lf 53332287348821)) (node (node (lf 12282224791) (lf 210015244501054) (lf 12282224791) (lf 12282224791)) (node (lf 97318524526761) (lf 131953610063926) (lf 97318524526761) (lf 97318524526761)) (lf 13624729795) (lf 1135030266031145116)) (node (node (lf 1286299) (lf 3162383) (lf 1286299) (lf 1286299)) (node (lf 135801968320663) (lf 136354072559706) (lf 135801968320663) (lf 135801968320663)) (lf 58829979639883) (lf 9445746397715736690848)) (node (node (lf 55528894275619) (lf 3309887) (lf 55528894275619) (lf 55528894275619)) (lf 855786745484361882) (lf 12396716465226540220488) (lf 1071986469458690218))) (node (node (node (lf 148439304618014) (lf 1153054011731607728) (lf 148439304618014) (lf 148439304618014)) (node (lf 4094009381) (lf 3539325) (lf 4094009381) (lf 4094009381)) (lf 9371810785588751483038) (lf 123709622509769)) (node (node (lf 14564139159) (lf 141304359002361) (lf 14564139159) (lf 14564139159)) (node (lf 3959857203) (lf 139650460008506) (lf 3959857203) (lf 3959857203)) (lf 125907571876035) (lf 52232909938719)) (node (node (lf 6375596055) (lf 3326231) (lf 6375596055) (lf 6375596055)) (node (lf 66524279119913) (lf 1917034) (lf 66524279119913) (lf 66524279119913)) (lf 5436448843) (lf 6778806341)) (node (node (lf 1026915284316102818) (lf 3195211) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 68723570810925) (lf 5704933443) (lf 68727060930605))) (node (node (node (lf 12013707411) (lf 17114783959) (lf 12013707411) (lf 12013707411)) (node (lf 3288719399) (lf 125355600674856) (lf 3288719399) (lf 3288719399)) (lf 106115691421857) (lf 1794139)) (node (node (lf 972878685320413320) (lf 141303956250849) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 12550824083) (lf 123158724870216) (lf 12550824083) (lf 12550824083)) (lf 113812943986883) (lf 140202699612375)) (node (node (lf 1297071879269629980) (lf 3162407) (lf 1297071879269629980) (lf 1297071879269629980)) (lf 12416622761) (lf 1941709) (lf 8121000009)) (node (node (lf 100067236438178) (lf 3424599) (lf 100067236438178) (lf 100067236438178)) (lf 139101174472861) (lf 8043744303020015894674) (lf 139104396091597))) (node (node (node (lf 99516339626131) (lf 2072701) (lf 99516339626131) (lf 99516339626131)) (node (lf 16040452267) (lf 1474612) (lf 16040452267) (lf 16040452267)) (lf 9445602264933595480224) (lf 16980386011)) (node (node (lf 120409073868947) (lf 3326211) (lf 120409073868947) (lf 120409073868947)) (node (lf 846777897163571348) (lf 138552693194836) (lf 846777897163571348) (lf 846777897163571348)) (lf 119310502125765) (lf 1585320401457315920)) (node (node (lf 3422871587) (lf 3375413) (lf 3422871587) (lf 3422871587)) (lf 11584834534455803985946) (lf 13893198023) (lf 13355938164705535475786)) (node (node (lf 828759099802173604) (lf 3309929) (lf 828759099802173604) (lf 828759099802173604)) (lf 69823350956087) (lf 103366625961301253300994070) (lf 69826438324303)))) (node (node (node (node (lf 13423149193) (lf 141303419363565) (lf 13423149193) (lf 13423149193)) (node (lf 129205167055019) (lf 3449251) (lf 129205167055019) (lf 129205167055019)) (lf 140200686117039) (lf 66526963769431)) (node (node (lf 118208171532435) (lf 141304358953183) (lf 118208171532435) (lf 118208171532435)) (node (lf 132503030849705) (lf 105565599039546) (lf 132503030849705) (lf 132503030849705)) (lf 8338874188302428700867) (lf 1826911)) (node (node (lf 12684861589) (lf 3293455) (lf 12684861589) (lf 12684861589)) (node (lf 9076626847213796245654) (lf 1835104) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 113813212455107) (lf 6778806307)) (node (node (lf 10773348923201055662114) (lf 3440961) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 35738222026781) (lf 132505178595529) (lf 1941613))) (node (node (node (lf 13825851550) (lf 679987) (lf 13825851550) (lf 13825851550)) (node (lf 11611234469) (lf 3441023) (lf 11611234469) (lf 11611234469)) (lf 35738356260921) (lf 14564384969)) (node (node (lf 12416360585) (lf 141304358969585) (lf 12416360585) (lf 12416360585)) (node (lf 3691405347) (lf 119859653066816) (lf 3691405347) (lf 3691405347)) (lf 117111747322053) (lf 69825364418591)) (node (node (lf 12819112095) (lf 3277083) (lf 12819112095) (lf 12819112095)) (node (lf 101717107974313) (lf 2080894) (lf 101717107974313) (lf 101717107974313)) (lf 7315529805) (lf 7315693605)) (node (node (lf 25841275035683) (lf 3457357) (lf 25841275035683) (lf 25841275035683)) (lf 106115557187757) (lf 5839151123) (lf 132507057873125))) (node (node (node (lf 12013756563) (lf 2039929) (lf 12013756563) (lf 12013756563)) (node (lf 4228243499) (lf 136350717116456) (lf 4228243499) (lf 4228243499)) (lf 106115691323553) (lf 1558297154224209946)) (node (node (lf 50031738707987) (lf 9482770506747171700960) (lf 50031738707987) (lf 50031738707987)) (node (lf 31339638579221) (lf 131954818023496) (lf 31339638579221) (lf 31339638579221)) (lf 113263121064130) (lf 140202699579599)) (node (node (lf 15100813471) (lf 3457321) (lf 15100813471) (lf 15100813471)) (lf 136902151184553) (lf 6376005711) (lf 8121098281)) (node (node (lf 3288670247) (lf 3391835) (lf 3288670247) (lf 3288670247)) (lf 9298023808194401697964) (lf 1531272257522516036) (lf 9298240007368016167116))) (node (node (node (lf 14295474325) (lf 208915598770236) (lf 14295474325) (lf 14295474325)) (node (lf 8781505959783715651750) (lf 138550545711156) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 4765294659) (lf 14698586269)) (node (node (lf 981886983818403986) (lf 3482023) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1499191) (lf 125358687682646) (lf 1499191) (lf 1499191)) (lf 119311039013061) (lf 1585320401054597152)) (node (node (lf 11208532131) (lf 3522869) (lf 11208532131) (lf 11208532131)) (lf 105016045559963) (lf 16040714439) (lf 13355938164155175485482)) (node (node (lf 828759099802157192) (lf 3342701) (lf 828759099802157192) (lf 828759099802157192)) (lf 34638576148511) (lf 12617996332616565440534) (lf 132507192090831)))) (node (node (node (node (lf 147339658756124) (lf 141303419363505) (lf 147339658756124) (lf 147339658756124)) (node (lf 1053944579064430763) (lf 3187075) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 140200551866551) (lf 66526426865737)) (node (node (lf 10805764245) (lf 141304358756543) (lf 10805764245) (lf 10805764245)) (node (lf 132504104607917) (lf 119859250413626) (lf 132504104607917) (lf 132504104607917)) (lf 55531042021443) (lf 53332690034719)) (node (node (lf 2214846491) (lf 3227925) (lf 2214846491) (lf 2214846491)) (node (lf 35737953558581) (lf 138553498501216) (lf 35737953558581) (lf 35737953558581)) (lf 129207314784459) (lf 15772459235)) (node (node (lf 99517413499043) (lf 3195205) (lf 99517413499043) (lf 99517413499043)) (lf 68723570860085) (lf 132506252353741) (lf 62129722712109))) (node (node (node (lf 3422724115) (lf 2023603) (lf 3422724115) (lf 3422724115)) (node (lf 12685025453) (lf 100066832859176) (lf 12685025453) (lf 12685025453)) (lf 35738221944865) (lf 136903762026697)) (node (node (lf 14563942537) (lf 141304358904001) (lf 14563942537) (lf 14563942537)) (node (lf 12282405043) (lf 128655746220096) (lf 12282405043) (lf 12282405043)) (lf 954875284611965122) (lf 140202833862875)) (node (node (lf 14966579355) (lf 3211553) (lf 14966579355) (lf 14966579355)) (node (lf 12953526455) (lf 139653681234026) (lf 12953526455) (lf 12953526455)) (lf 13758980293) (lf 129757741859012)) (node (node (lf 1324083581899038754) (lf 3342673) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 103916399665309) (lf 14698586323) (lf 139104127639781))) (node (node (node (lf 29139004465171) (lf 136905775325369) (lf 29139004465171) (lf 29139004465171)) (node (lf 7449600047) (lf 102266661453876) (lf 7449600047) (lf 7449600047)) (lf 141300197728441) (lf 14967070875)) (node (node (lf 102815008792731) (lf 9482761497348356702400) (lf 102815008792731) (lf 102815008792731)) (node (lf 11363464596172608782356) (lf 117661971955796) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 44535120453701) (lf 9371954918371161194654)) (node (node (lf 123708011454621) (lf 3309867) (lf 123708011454621) (lf 123708011454621)) (lf 1531963) (lf 7449731147) (lf 1621357445216010280)) (node (node (lf 3825606697) (lf 3342687) (lf 3825606697) (lf 3825606697)) (lf 9298023808193998979228) (lf 14564368581) (lf 9298226494919463764140))) (node (node (node (lf 1237015) (lf 141304224653501) (lf 1237015) (lf 1237015)) (node (lf 35737416622121) (lf 109963377180726) (lf 35737416622121) (lf 35737416622121)) (lf 5033746499) (lf 16980386005)) (node (node (lf 4093878299) (lf 3178761) (lf 4093878299) (lf 4093878299)) (node (lf 11437260579666835947542) (lf 136353804124246) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 972888033719779464) (lf 141302345490641)) (node (node (lf 11476983971) (lf 3178809) (lf 11476983971) (lf 11476983971)) (lf 105015911276715) (lf 53331750412365) (lf 130307900334283)) (node (node (lf 58827831877675) (lf 3457393) (lf 58827831877675) (lf 58827831877675)) (lf 69823216672815) (lf 135804116066455) (lf 140203773485263))))) (node (node (node (node (node (lf 141841429446674) (lf 9372026984762365821102) (lf 141841429446674) (lf 141841429446674)) (node (lf 102816082665643) (lf 3473779) (lf 102816082665643) (lf 102816082665643)) (lf 106115691405495) (lf 9076798002144061472918)) (node (node (lf 10671546515) (lf 69826438225983) (lf 10671546515) (lf 10671546515)) (node (lf 62126769446953) (lf 125356540198966) (lf 62126769446953) (lf 62126769446953)) (lf 13624713411) (lf 16980287645)) (node (node (lf 10805813403) (lf 3260685) (lf 10805813403) (lf 10805813403)) (node (lf 135802102669479) (lf 1785946) (lf 135802102669479) (lf 135802102669479)) (lf 50032947060803) (lf 17248821457)) (node (node (lf 8338730055520019054755) (lf 3277117) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 855787295844221082) (lf 62128917192781) (lf 131407411765419))) (node (node (node (lf 385055) (lf 1153054011731837104) (lf 385055) (lf 385055)) (node (lf 3288703013) (lf 3441021) (lf 3288703013) (lf 3288703013)) (lf 7084410014100092207262) (lf 119311441764553)) (node (node (lf 14563942551) (lf 1153061708849987774) (lf 14563942551) (lf 14563942551)) (node (lf 1080969475564880040) (lf 131953878499386) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 11953940565910847266882) (lf 69825498701855)) (node (node (lf 4228112411) (lf 3211543) (lf 4228112411) (lf 4228112411)) (node (lf 66524279136297) (lf 136354743648356) (lf 66524279136297) (lf 66524279136297)) (lf 981897982156300482) (lf 1053967672365564066)) (node (node (lf 125906229469349) (lf 3342663) (lf 125906229469349) (lf 125906229469349)) (lf 68723839311925) (lf 1728595) (lf 68727060930661))) (node (node (node (lf 3422773267) (lf 17114800375) (lf 3422773267) (lf 3422773267)) (node (lf 8707709976289488486564) (lf 117659019165736) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 11806208975238511067168) (lf 16711950553)) (node (node (lf 972878685320429716) (lf 141304224686305) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 12282388643) (lf 116561655005256) (lf 12282388643) (lf 12282388643)) (lf 47833655337027) (lf 140202833862863)) (node (node (lf 1318945) (lf 3178789) (lf 1318945) (lf 1318945)) (node (lf 106115288703145) (lf 139654620758136) (lf 106115288703145) (lf 106115288703145)) (lf 15906513101) (lf 8121098341)) (node (node (lf 95668787273890) (lf 3539285) (lf 95668787273890) (lf 95668787273890)) (lf 106115557138589) (lf 14430134419) (lf 139104396091621))) (node (node (node (lf 10537312403) (lf 136905708208312) (lf 10537312403) (lf 10537312403)) (node (lf 16040468655) (lf 119858847760436) (lf 16040468655) (lf 16040468655)) (lf 7121298999747529801888) (lf 999919527894007962)) (node (node (lf 102815008776339) (lf 3227907) (lf 102815008776339) (lf 102815008776339)) (node (lf 103916265447589) (lf 128657088397396) (lf 103916265447589) (lf 103916265447589)) (lf 5436416069) (lf 53332690018385)) (node (node (lf 2885984291) (lf 3178801) (lf 2885984291) (lf 2885984291)) (lf 32439015923739) (lf 14027448519) (lf 61030076801099)) (node (node (lf 101716705222821) (lf 3514795) (lf 101716705222821) (lf 101716705222821)) (lf 69823350956091) (lf 52232775720983) (lf 62129856929839)))) (node (node (node (node (lf 13020446866) (lf 7584211053) (lf 13020446866) (lf 13020446866)) (node (lf 129205167038635) (lf 3375481) (lf 129205167038635) (lf 129205167038635)) (lf 106115691372719) (lf 48934106603593)) (node (node (lf 14429708439) (lf 1720444884026638398) (lf 14429708439) (lf 14429708439)) (node (lf 106114751783085) (lf 136351656640566) (lf 106114751783085) (lf 106114751783085)) (lf 14161600707) (lf 1135030266031079580)) (node (node (lf 10805813397) (lf 3211535) (lf 10805813397) (lf 10805813397)) (node (lf 7010591510958326464662) (lf 138553095848026) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 58829979607107) (lf 1859683)) (node (node (lf 29140078370853) (lf 3350935) (lf 29140078370853) (lf 29140078370853)) (lf 1548349) (lf 114912858317001) (lf 1071986469458493610))) (node (node (node (lf 1433759) (lf 1153054011597390000) (lf 1433759) (lf 1433759)) (node (lf 7315365933) (lf 3359103) (lf 7315365933) (lf 7315365933)) (lf 9371810785588483047582) (lf 136904298930391)) (node (node (lf 10805747849) (lf 141304359002353) (lf 10805747849) (lf 10805747849)) (node (lf 3557187619) (lf 109964048269376) (lf 3557187619) (lf 3557187619)) (lf 117111747289283) (lf 69825364451407)) (node (node (lf 6375858207) (lf 3162395) (lf 6375858207) (lf 6375858207)) (node (lf 66524816023593) (lf 1966192) (lf 66524816023593) (lf 66524816023593)) (lf 5167996997) (lf 6778806309)) (node (node (lf 1026919682362613922) (lf 3260747) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 68723570810909) (lf 5704933395) (lf 68726792429645))) (node (node (node (lf 14161191059) (lf 17114783927) (lf 14161191059) (lf 14161191059)) (node (lf 4228259887) (lf 1376296) (lf 4228259887) (lf 4228259887)) (lf 141300197744829) (lf 52232909905947)) (node (node (lf 1269787) (lf 141303956250817) (lf 1269787) (lf 1269787)) (node (lf 6863008549520194945170) (lf 125357748158536) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 118210990497987) (lf 122610245099679)) (node (node (lf 1297089471455674396) (lf 3211559) (lf 1297089471455674396) (lf 1297089471455674396)) (lf 136901614280873) (lf 1695823) (lf 8120999977)) (node (node (lf 1384489) (lf 3490135) (lf 1384489) (lf 1384489)) (lf 139100905971885) (lf 1744981) (lf 139104396091565))) (node (node (node (lf 117108525670547) (lf 25502392428) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819226791) (lf 128654940913716) (lf 12819226791) (lf 12819226791)) (lf 9445602264933327044768) (lf 15101288605)) (node (node (lf 837756402579759250) (lf 3350935) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 828761849185206420) (lf 139652204838996) (lf 828761849185206420) (lf 828761849185206420)) (lf 110514274869385) (lf 1585320401457315872)) (node (node (lf 6644097059) (lf 3391797) (lf 6644097059) (lf 6644097059)) (lf 11584825526706189451290) (lf 14966972619) (lf 13355938164705535475754)) (node (node (lf 792726454291169416) (lf 3359083) (lf 792726454291169416) (lf 792726454291169416)) (lf 69823350956079) (lf 12617996333166656897046) (lf 69826438324271)))) (node (node (node (node (lf 368669) (lf 132507192107217) (lf 368669) (lf 368669)) (node (lf 129205167022243) (lf 3473785) (lf 129205167022243) (lf 129205167022243)) (lf 140200686117023) (lf 66526426882121)) (node (node (lf 118209782145171) (lf 141304358953151) (lf 118209782145171) (lf 118209782145171)) (node (lf 132504104607919) (lf 109963645616186) (lf 132504104607919) (lf 132504104607919)) (lf 1613893) (lf 53332690034775)) (node (node (lf 1286293) (lf 3326223) (lf 1286293) (lf 1286293)) (node (lf 9076653869361651826838) (lf 128657893703776) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 129206509478091) (lf 7181459523)) (node (node (lf 95119098552483) (lf 3522881) (lf 95119098552483) (lf 95119098552483)) (lf 68723839311931) (lf 132506252353743) (lf 62129722712165))) (node (node (node (lf 1204243) (lf 203416228479026) (lf 1204243) (lf 1204243)) (node (lf 12684992683) (lf 3506559) (lf 12684992683) (lf 12684992683)) (lf 35738356260897) (lf 16711885015)) (node (node (lf 14563844233) (lf 141304358969569) (lf 14563844233) (lf 14563844233)) (node (lf 3691405331) (lf 123158187999296) (lf 3691405331) (lf 3691405331)) (lf 125907840344261) (lf 105784551419033653416149022)) (node (node (lf 14966595743) (lf 3440925) (lf 14966595743) (lf 14966595743)) (node (lf 12416639157) (lf 131957099724906) (lf 12416639157) (lf 12416639157)) (lf 7315497029) (lf 130307497681093)) (node (node (lf 30239321546787) (lf 3178833) (lf 30239321546787) (lf 30239321546787)) (lf 106115557187741) (lf 6107586627) (lf 139104396091627))) (node (node (node (lf 14161240211) (lf 206716306915384) (lf 14161240211) (lf 14161240211)) (node (lf 7449468971) (lf 138549740404776) (lf 7449468971) (lf 7449468971)) (lf 141300197744817) (lf 1558295504352788506)) (node (node (lf 10404224882845128286226) (lf 9482770506747171569856) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 33538661834773) (lf 136352864600136) (lf 33538661834773) (lf 33538661834773)) (lf 117661570236615) (lf 140202699579551)) (node (node (lf 123708011454623) (lf 3162411) (lf 123708011454623) (lf 123708011454623)) (lf 16711688377) (lf 7449747535) (lf 7583899689)) (node (node (lf 3288670245) (lf 3440987) (lf 3288670245) (lf 3288670245)) (lf 9298023808194401697948) (lf 1531272257522515988) (lf 9298240007368016167084))) (node (node (node (lf 14295670933) (lf 208915598770236) (lf 14295670933) (lf 14295670933)) (node (lf 1450033) (lf 139650057355316) (lf 1450033) (lf 1450033)) (lf 5033730115) (lf 16980336845)) (node (node (lf 1286173) (lf 3514795) (lf 1286173) (lf 1286173)) (node (lf 34638441930775) (lf 1753174) (lf 34638441930775) (lf 34638441930775)) (lf 114912455598217) (lf 15101321433)) (node (node (lf 11476967587) (lf 3359031) (lf 11476967587) (lf 11476967587)) (lf 103916399648939) (lf 16040845519) (lf 131407546245347)) (node (node (lf 1400875) (lf 3162479) (lf 1400875) (lf 1400875)) (lf 69823216705591) (lf 135804250415255) (lf 132507192090799)))) (node (node (node (node (lf 1417373) (lf 141303419347153) (lf 1417373) (lf 1417373)) (node (lf 1417261) (lf 3219847) (lf 1417261) (lf 1417261)) (lf 140200551866543) (lf 66526963769417)) (node (node (lf 12416376981) (lf 140204310388927) (lf 12416376981) (lf 12416376981)) (node (lf 132504104607913) (lf 123157785346106) (lf 132504104607913) (lf 132504104607913)) (lf 46734412161093) (lf 53332690001999)) (node (node (lf 2214846487) (lf 3277077) (lf 2214846487) (lf 2214846487)) (node (lf 31339772813353) (lf 139653010145376) (lf 31339772813353) (lf 31339772813353)) (lf 120410416439491) (lf 15369789635)) (node (node (lf 125905692565667) (lf 3227973) (lf 125905692565667) (lf 125905692565667)) (lf 68723570860077) (lf 132506252353737) (lf 68726792478821))) (node (node (node (lf 5570207763) (lf 1859795) (lf 5570207763) (lf 5570207763)) (node (lf 15906250925) (lf 102265856147496) (lf 15906250925) (lf 15906250925)) (lf 35737953509409) (lf 14564368585)) (node (node (lf 14564139169) (lf 141304358772929) (lf 14564139169) (lf 14564139169)) (node (lf 12550840499) (lf 131954281152576) (lf 12550840499) (lf 12550840499)) (lf 1026932878649893058) (lf 123710025195679)) (node (node (lf 12819095703) (lf 3277089) (lf 12819095703) (lf 12819095703)) (node (lf 136902151184567) (lf 136355548954736) (lf 136902151184567) (lf 136902151184567)) (lf 1679563) (lf 129757741858980)) (node (node (lf 96218610196643) (lf 3375445) (lf 96218610196643) (lf 96218610196643)) (lf 139100906021045) (lf 14295916739) (lf 130307900350669))) (node (node (node (lf 46732801122323) (lf 141303956054201) (lf 46732801122323) (lf 46732801122323)) (node (lf 91277957943850287122169894) (lf 105565196386356) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 106115557105825) (lf 14698569931)) (node (node (lf 120407194837147) (lf 3162371) (lf 120407194837147) (lf 120407194837147)) (node (lf 11363446580124630417428) (lf 119860995244116) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 48933166964805) (lf 9371954918371161129118)) (node (node (lf 15101075617) (lf 3440941) (lf 15101075617) (lf 15101075617)) (lf 34638710399003) (lf 6375989319) (lf 1925227)) (node (node (lf 89462576903014139050622984) (lf 3375457) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 1564735) (lf 14564368533) (lf 9298240007367613317292))) (node (node (node (lf 47832446984211) (lf 17249050813) (lf 47832446984211) (lf 47832446984211)) (node (lf 62126769446959) (lf 116560447045686) (lf 62126769446959) (lf 62126769446959)) (lf 6644359235) (lf 15101239453)) (node (node (lf 2214830101) (lf 3227913) (lf 2214830101) (lf 2214830101)) (node (lf 11437233557518980268054) (lf 138552827412566) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 972891882211819656) (lf 123710025113761)) (node (node (lf 12013854883) (lf 3359035) (lf 12013854883) (lf 12013854883)) (lf 105015911276699) (lf 53331750412361) (lf 130307900334251)) (node (node (lf 58827831894059) (lf 3482023) (lf 58827831894059) (lf 58827831894059)) (lf 69823216672799) (lf 9076798002144061571270) (lf 140203773485231))))) (node (node (node (node (node (lf 1335443) (lf 1144046262788145326) (lf 1335443) (lf 1335443)) (node (lf 129204361732267) (lf 3506547) (lf 129204361732267) (lf 129204361732267)) (lf 106115691405487) (lf 9076798001593970114710)) (node (node (lf 12282159251) (lf 210015244632158) (lf 12282159251) (lf 12282159251)) (node (lf 11216124826914795126824) (lf 1490998) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 14161584323) (lf 1135030266031145164)) (node (node (lf 10537361557) (lf 3293453) (lf 10537361557) (lf 10537361557)) (node (lf 105015642841239) (lf 128657491050586) (lf 105015642841239) (lf 105015642841239)) (lf 58829040083011) (lf 15101206689)) (node (node (lf 1351717) (lf 3162431) (lf 1351717) (lf 1351717)) (lf 855787295844155546) (lf 62128917192777) (lf 129207851638955))) (node (node (node (lf 647199) (lf 1085498367919390896) (lf 647199) (lf 647199)) (node (lf 4094042157) (lf 3473789) (lf 4094042157) (lf 4094042157)) (lf 9371810785588751548590) (lf 136903762043093)) (node (node (lf 12416376969) (lf 1153061708313116862) (lf 12416376969) (lf 12416376969)) (node (lf 1466419) (lf 136351925076026) (lf 1466419) (lf 1466419)) (lf 112713432342723) (lf 52232909938767)) (node (node (lf 6375596059) (lf 3227927) (lf 6375596059) (lf 6375596059)) (node (lf 35737953542185) (lf 138553766936676) (lf 35737953542185) (lf 35737953542185)) (lf 1053955576194228418) (lf 1876069)) (node (node (lf 125906229502117) (lf 3424585) (lf 125906229502117) (lf 125906229502117)) (lf 68723839311917) (lf 5839167571) (lf 62129722662989))) (node (node (node (lf 10134659219) (lf 16712130775) (lf 10134659219) (lf 10134659219)) (node (lf 1433647) (lf 119858042454056) (lf 1433647) (lf 1433647)) (lf 11806208974138999439392) (lf 16711885001)) (node (node (lf 972878684649324680) (lf 141304224686273) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 12282388627) (lf 117661166649416) (lf 12282388627) (lf 12282388627)) (lf 47834058006599) (lf 140202833862815)) (node (node (lf 53330676293663) (lf 3227941) (lf 53330676293663) (lf 53330676293663)) (node (lf 12953526453) (lf 139654889193596) (lf 12953526453) (lf 12953526453)) (lf 1679557) (lf 7584129097)) (node (node (lf 100066833784994) (lf 3359063) (lf 100066833784994) (lf 100066833784994)) (lf 139101174472885) (lf 14698569923) (lf 132507057823949))) (node (node (node (lf 12147925139) (lf 1153058410315055288) (lf 12147925139) (lf 12147925139)) (node (lf 11745452199) (lf 123157382692916) (lf 11745452199) (lf 11745452199)) (lf 9445602264933595545776) (lf 15101288661)) (node (node (lf 120407194820755) (lf 3260675) (lf 120407194820755) (lf 120407194820755)) (node (lf 103915996881045) (lf 131955623329876) (lf 103915996881045) (lf 103915996881045)) (lf 99135164195684672269221896) (lf 53332690018337)) (node (node (lf 6644080675) (lf 3244337) (lf 6644080675) (lf 6644080675)) (lf 11584834534455804051498) (lf 14966989007) (lf 61030076801067)) (node (node (lf 97318121808009) (lf 3309923) (lf 97318121808009) (lf 97318121808009)) (lf 35738356211759) (lf 52232641470487) (lf 69826572574799)))) (node (node (node (node (lf 17717329929) (lf 7584211025) (lf 17717329929) (lf 17717329929)) (node (lf 102816082649251) (lf 3408249) (lf 102816082649251) (lf 102816082649251)) (lf 106115691372703) (lf 66526426882133)) (node (node (lf 14429905047) (lf 1720444884026638398) (lf 14429905047) (lf 14429905047)) (node (lf 132503030849709) (lf 138550679928886) (lf 132503030849709) (lf 132503030849709)) (lf 15235342531) (lf 1135026967093543068)) (node (node (lf 12684894365) (lf 3244303) (lf 12684894365) (lf 12684894365)) (node (lf 9076653869361651925158) (lf 139652607492186) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 12175256455500821782594) (lf 7181475939)) (node (node (lf 55528894308389) (lf 3375425) (lf 55528894308389) (lf 55528894308389)) (lf 35738222026805) (lf 132505178595533) (lf 1062978719843958954))) (node (node (node (lf 1695903) (lf 811091) (lf 1695903) (lf 1695903)) (node (lf 90673421238059478307651620) (lf 3383707) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 9371806279240076607646) (lf 15101272279)) (node (node (lf 12416458901) (lf 141304359002337) (lf 12416458901) (lf 12416458901)) (node (lf 3557187603) (lf 116561118134336) (lf 3557187603) (lf 3557187603)) (lf 125907840311491) (lf 69825364451359)) (node (node (lf 10805829787) (lf 3195163) (lf 10805829787) (lf 10805829787)) (node (lf 11511308769138242404392) (lf 2031736) (lf 11511308769138242404392) (lf 11511308769138242404392)) (lf 7315497035) (lf 59930162520133)) (node (node (lf 1026919682631049378) (lf 3342667) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 95507501207548606221221916) (lf 6107619411) (lf 68726792429613))) (node (node (node (lf 10403111059) (lf 16577650871) (lf 10403111059) (lf 10403111059)) (node (lf 7449485359) (lf 128654135607336) (lf 7449485359) (lf 7449485359)) (lf 106115691389105) (lf 1558297154224275530)) (node (node (lf 50031738724379) (lf 141303956119745) (lf 50031738724379) (lf 50031738724379)) (node (lf 1482805) (lf 1638472) (lf 1482805) (lf 1482805)) (lf 118211393167559) (lf 140202699612367)) (node (node (lf 10805829789) (lf 3227943) (lf 10805829789) (lf 10805829789)) (lf 16711622837) (lf 5436465227) (lf 6778593321)) (node (node (lf 26940786663461) (lf 3178841) (lf 26940786663461) (lf 26940786663461)) (lf 139100905971869) (lf 48933972369429) (lf 139104127590605))) (node (node (node (lf 117110136283283) (lf 208915598770236) (lf 117110136283283) (lf 117110136283283)) (node (lf 16040452263) (lf 131953475846196) (lf 16040452263) (lf 16040452263)) (lf 9445602263833815416992) (lf 14698586317)) (node (node (lf 981871590655615122) (lf 3416479) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 846776247694688404) (lf 119861129461846) (lf 846776247694688404) (lf 846776247694688404)) (lf 119311039013063) (lf 1585320401457250336)) (node (node (lf 6644129827) (lf 3424565) (lf 6644129827) (lf 6644129827)) (lf 11584834533905444192282) (lf 16040714443) (lf 13355938164705535279146)) (node (node (lf 828755251310133384) (lf 3391851) (lf 828755251310133384) (lf 828755251310133384)) (lf 69823350956063) (lf 12617969311018801217558) (lf 13503521126143666798638)))) (node (node (node (node (lf 630813) (lf 132507192107185) (lf 630813) (lf 630813)) (node (lf 837765199746654370) (lf 3506553) (lf 837765199746654370) (lf 837765199746654370)) (lf 105015911309487) (lf 53332287332425)) (node (node (lf 118209782210711) (lf 141304358887647) (lf 118209782210711) (lf 118209782210711)) (node (lf 106114751766697) (lf 116560715481146) (lf 106114751766697) (lf 106114751766697)) (lf 46734143692867) (lf 53332690034767)) (node (node (lf 1548445) (lf 3178773) (lf 1548445) (lf 1548445)) (node (lf 9076653868811560468630) (lf 131956428636256) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 120410282221763) (lf 7181459491)) (node (node (lf 99517145063587) (lf 3547567) (lf 99517145063587) (lf 99517145063587)) (lf 33539064504365) (lf 123709085556937) (lf 68727060930667))) (node (node (node (lf 1543675923) (lf 2023651) (lf 1543675923) (lf 1543675923)) (node (lf 15906218155) (lf 3539327) (lf 15906218155) (lf 15906218155)) (lf 35738356228129) (lf 136904298930389)) (node (node (lf 14564139157) (lf 141304358969537) (lf 14564139157) (lf 14564139157)) (node (lf 3959840803) (lf 125357211287616) (lf 3959840803) (lf 3959840803)) (lf 125908377215173) (lf 123710025195735)) (node (node (lf 10671579287) (lf 3490077) (lf 10671579287) (lf 10671579287)) (node (lf 136901614297269) (lf 136355146301546) (lf 136901614297269) (lf 136901614297269)) (lf 12249124497688531386436) (lf 125909316706469)) (node (node (lf 30239724216359) (lf 3211601) (lf 30239724216359) (lf 30239724216359)) (lf 139101174472891) (lf 6107586579) (lf 132507057873101))) (node (node (node (lf 7748434236364146507923) (lf 141303956299993) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4228243495) (lf 139649252048936) (lf 4228243495) (lf 4228243495)) (lf 141300197744801) (lf 12765570287405265141786)) (node (node (lf 10404368998033204142098) (lf 9482770506746634698944) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 33538930286613) (lf 138551887888456) (lf 33538930286613) (lf 33538930286613)) (lf 117661570228418) (lf 9371954918371161194702)) (node (node (lf 12953329821) (lf 3195179) (lf 12953329821) (lf 12953329821)) (lf 16711622825) (lf 5302214727) (lf 8120770601)) (node (node (lf 3825541157) (lf 3490139) (lf 3825541157) (lf 3825541157)) (lf 9298023808194401632412) (lf 1531270608053633044) (lf 8855504637150434525356))) (node (node (node (lf 117110136348821) (lf 208915598770236) (lf 117110136348821) (lf 117110136348821)) (node (lf 26941189365801) (lf 102266795671606) (lf 26941189365801) (lf 26941189365801)) (lf 5570601027) (lf 16980336797)) (node (node (lf 2214830107) (lf 3547567) (lf 2214830107) (lf 2214830107)) (node (lf 34638307680279) (lf 128657222615126) (lf 34638307680279) (lf 34638307680279)) (lf 972891882211819716) (lf 15101321425)) (node (node (lf 12013838499) (lf 3408183) (lf 12013838499) (lf 12013838499)) (lf 103916399648923) (lf 8781650092566125297862) (lf 131407546245323)) (node (node (lf 58827026571307) (lf 3285391) (lf 58827026571307) (lf 58827026571307)) (lf 69823216705583) (lf 122609976631447) (lf 140203907735759)))) (node (node (node (node (lf 1679517) (lf 141303419347121) (lf 1679517) (lf 1679517)) (node (lf 3288703019) (lf 3375485) (lf 3288703019) (lf 3288703019)) (lf 140200551866527) (lf 12691792317210438565960)) (node (node (lf 14563860629) (lf 140203773386943) (lf 14563860629) (lf 14563860629)) (node (lf 864788446912544936) (lf 125356808634426) (lf 864788446912544936) (lf 864788446912544936)) (lf 55531042054213) (lf 69825498701911)) (node (node (lf 4228128799) (lf 3293461) (lf 4228128799) (lf 4228128799)) (node (lf 66524279136309) (lf 1867876) (lf 66524279136309) (lf 66524279136309)) (lf 129206509461699) (lf 15369789603)) (node (node (lf 125906229436579) (lf 3342661) (lf 125906229436579) (lf 125906229436579)) (lf 68723570860061) (lf 1008921229322191048) (lf 59930565189677))) (node (node (node (lf 1812127763) (lf 1859763) (lf 1812127763) (lf 1812127763)) (node (lf 12684992677) (lf 105564391079976) (lf 12684992677) (lf 12684992677)) (lf 11806208975238779568176) (lf 16711885013)) (node (node (lf 14564139145) (lf 141304224751857) (lf 14564139145) (lf 14564139145)) (node (lf 12148170915) (lf 136352327729216) (lf 12148170915) (lf 12148170915)) (lf 1026937276964839618) (lf 123710025162959)) (node (node (lf 14966579351) (lf 3293473) (lf 14966579351) (lf 14966579351)) (node (lf 12416639145) (lf 138554572243056) (lf 12416639145) (lf 12416639145)) (lf 15906480331) (lf 125909249589412)) (node (node (lf 100616656707747) (lf 3391829) (lf 100616656707747) (lf 100616656707747)) (lf 139100906021037) (lf 14295916691) (lf 130307900350637))) (node (node (node (lf 46732801187861) (lf 140754200477912) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879702699) (lf 109963242962996) (lf 11879702699) (lf 11879702699)) (lf 141300197728433) (lf 14698569883)) (node (node (lf 102814874558611) (lf 3187075) (lf 102814874558611) (lf 102814874558611)) (node (lf 11363464594523139899412) (lf 123159530176596) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 4899528773) (lf 9371954918370892693662)) (node (node (lf 1008911880453079196) (lf 3457325) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 33539064487963) (lf 7449731143) (lf 61030211084387)) (node (node (lf 97318121824421) (lf 3408225) (lf 97318121824421) (lf 97318121824421)) (lf 35738356244535) (lf 14295802005) (lf 1957999))) (node (node (node (lf 47832447049751) (lf 16980484285) (lf 47832447049751) (lf 47832447049751)) (node (lf 35737416605737) (lf 117659958689846) (lf 35737416605737) (lf 35737416605737)) (lf 5570650179) (lf 16980385997)) (node (node (lf 4093911069) (lf 3178765) (lf 4093911069) (lf 4093911069)) (node (lf 11437260579666835849238) (lf 139652339056726) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 972891882211803272) (lf 141302345490593)) (node (node (lf 15235080355) (lf 3391803) (lf 15235080355) (lf 15235080355)) (lf 105015911211163) (lf 62128917192783) (lf 130307900137643)) (node (node (lf 58827831861283) (lf 3359091) (lf 58827831861283) (lf 58827831861283)) (lf 96111964126363120197550110) (lf 8191327264458147414166) (lf 1144046262788374734))))))
set_option maxRecDepth 524288 in
private def p2438390 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x238650e88e091c7238c24d8ba097272e4c0154d3185520bea287c7730eda14bc2874d2f828e0fa42224d2d871e1102695c32905560e3c16c48ff91fe006a694c3a50652349e4388b759872215246fcb751421237646f88dc9a4b1e744364d23874a21c2620c5c1188127e601587ef122627644fc4d2183f607fc328864f019e034c68fc50d0a122e324d4ca1b13510f56242853b097d0f4e1ea801d07a534764638d1b0d06303a68dc8810d0a31c2645c59b1915303e1e58c0e9a3315142a0873a9a2f19fc61f88810d02303a68ac53d0a49344e45088a5082a2f22688c54b00461a043ed4d0f8a8e12ea686c547097d33fe67f8d0d14821d245664d0d8eaa1d1c5254d0b949a2b3c3aa8b2c99ff33fc5914d099a02341e3e88b9c9a0b3404681c7cd1739340644083c9173933fe569874f14a133f6567874f149933ee2e086650c0e013c33b80ec99f318042778606973b19dc5ce4cf78fee164c4154cf588222292679c35102ba0322678c6430e1533be1e382ea985718a46154ced822231c2675c29d08cd33a6255873e99cf0ca442a4ce5905a09944114ce3832e33860de81ee99bf06fc1894cdd8d7e133c3024cdb8f261cea66cc6950dd9335e1fa8c8099ab301c5074cd3847e008a668c3eb1111271e1a7886091f323e44e385e8999f21b4666cbfd143d332e3f88bbe9993211c31a885e945b23e45168c80998f1a7c6624cbb908e32ea662c3eb1115272e50989ca974f2e9c2f44cc3945e271a660c34f10d132fe11f82ec997b211c1a78cbb8c6a219265cc02b07fe24444fb8988996f1c6c4214cb5834a32ce38d87b30e7932c64918a1b127132be2d2860698ef154c63b4c1b868a306a656c2bd07620ba2655c345053a119248ac9db11db00ac476891499530e6c1b44ca790922192652c33d1909328e2d786950ca1328641f878a98e7170463949bf937e288c4ef4c9f908e219264ec48309a5326e075838a99331f1c0114c978682219264ac60910c9324e5b9887099231a8c4464c8f8f8a323625b873a99171f1c4164c718f9631c2644c84d082230825b9cb7312dd321e5b989c0990b21244304c4b880a312a641c2c308360e12640c69f111531fe424885e98fb2ff44ee4c7b84da00ca47ac9c310e223d45144b9f973e28b263cc96d132131de2aa888698eb0d24431496d944625b2639c6b70c0130a64238c2898e31f340114c6f86a62192636c84717a131ae25b873e98d323c45084c6792ca24b650d892c98cb2844509899298c7211c42f4c618c12217a62fc1410859317644585611111316e01580d7121a24be50e892e98b318ec4324c5798a225aa62ac69f10aa2ffc4454c538bd2157c4434c5191f228b44454c4f853a11b2626c3bd0709312e16183109893212419b8860988f069439e4c458972008a621c84905760cdc1884953872a21c2479c8f312a5310636485210cc930fe3e88022987b0d4c4304c3b925e28744924c39941e30de5118a20986b211c31688cf10bd30ce31388649863189c4314c2f916e2182616c34910c130ae2dc8602985318c442f4c2788162e0a612c6991115308e349860098430aec1988310983f18ac2ce870a983b1b343034c1b853a11ba60cc8f9145a222260bc38f06cd3056291866492e723dc4b94c11982226fa609c96d182323bc5078854981f0f240114c0d97fe2152605c8f5138530264e1897193ca25c2603ca23137d30161a6886498070d14600c1a503d52ffe5068bfd945e28b25fdc83f05d12fe6365860697ef18dc42f494f9416253a5fac8c3067a21824bec8f912f92fce3dd888097e318ec42f4bef9396284c5194bed86922fae466886097d3243c4d1ca0b13452ed65da896c97cf0aec424833706252f96465885e97c722c45f0c3c711012f7e499895993ee25625eec2ab07360b625edc54700452f6608b868d0a7a152c3c74bd785de2f561e28bd38786008a5e8c5b90c4e18025e7c4750a5a143c25189a9143626625e6c73f0e7a15243e4802297971cfc39e854909752f262b98bc0978f08543c84bc58e1e1e543b64bc38e1e1e743b549ed945e27b25e0c27100652efe42288b311412ef63a28b16977708141c34bb98e3e210a5dbc7f7115a22825daca23141d2ece02c85d49763125439d4baf9096107c36a88a8975b021402b4bab88120e125d4c74715952e9e5cf89c6974b0e1441d88a2974720dc3c44ba191c200125cfc8f913792e2e002819117152e7633a802297370f045c24b998f161e441218b978a7e008a5cac26d03092e4e4868b918036238c48048dd91ba00125c7c7210a461e3a5c6c0051717006c46e8a1b11fd25d65178974970f2e1c4854b8993522e1e50d89b4970b1f0c3e0802297070af41d8838497030fd44444b7f8f4a2df61d2886e96f7132c28e849296f3001401588e1143a24325bbc90d00552dd64368b7391e228925b8c489090a1e225b7c33f01912db6047860296d712c42f04b6980ea17825b3c32310a92d961918a8696c7069439f4b5b96b62d4a5b0c32914f12d6e5aa8b5b034a2d7e53c8b5d865a28ea5adcb55064a0c8c0d28a3e96b32d5c578861d158d2d5e309861515952d5618c82e916a72d4453c832914b12d4618f832314b92d3e5978b1f0e8a2cb25a6caf30c262c425a4cb4916962b6c3098ade969718643078af096932ba457d860b1631) (q (ReplayFast.packedGroup 6 0x282c47e49ab943a26aa4abca1d12ad246650e8918930f286c4c34955943625524a5ca1b1295248e50d892292bb284c4ae49b39446280249aca23126926c651189d292ff288c4bf4943945e250a4cbca2f13a108be4cb822e82e3265c0b84983932e260a081c9e50205258e4f289d692c327944e6453793fa14da489c9fd122520d6504883492bf281c41a495d940620d24a1c9ff106924de50288348e33279c38c4537936614da49ac9b10a6d09764b1825c845f2584117491392be08ba488c95d045d05c64a18170820724dc0814909926a040a015c91300552416488802a8037242400d49039206006a475c90500350016475800491d323a400248e791ce0012472c8e5000935de2a58022978f1c8c5e3405380a635da6a1c5c91a8536a62e48da89a0b231c6824e758e3639d2753c3571ca1391e1ab8e469c230cec7084c4d857a3132752c753165d339e3098ce69c9b08cc7264427908e109a751c8c31ca53a861a48cac9c770d1471d4dad909a36b26f7c53b1bdd3a7e0cb81a104313a7611882a29d37045c3488e9980420f6a74bc01101913a5632288689d271ed44404e91876e33b6676846e9d1f14843c44e8d82ae11ba745c5750ace20aa744c8250ad220b2743c01109f93a16290857693e327f44f84a2194422152741cc6910a93a0600880ca9cff2b7c5748adb1692303469e4e7d941a39ee5fe8d4892df284c4b749ef944627ba486c10508d1240673387eb0056243450e890110da1e8c3d0801a9cf312ac2494e77896a1d0a73ac7bd0f1214ec39d4a219442283a739c13b070939c62d78ada99db33b44404e6f8f6e1ee40114e6d841a0e0a485c90b005539ae11b82189cd3212c36088a49ccf0eb44384e6584b6096417c4e6387fa3986352888a9c7f38fc3a14907803627644834e5f8d5216bc2f44e5d8f2e21ba72dc8250a8a20aa72ccc37139123864708004994332841c1499d9416267272bc213070539564db899b943a266a729c3b71101394632388689c9f012408380789c9b05d40d74e4b80220302724c17d02f60e0a723c0110c8e0322722c64710c9390e00884fe9443288c510886e970f162c5c3802a9c8308541c145ff907217fa71fc18705b138f6255873a9c7706946564e39876211a271bc4cd0bf938d636588a89c6700440f84867919e219a718c59109f938be0478c4a9c5b16bc56e4e2b91a216744154e29896a1cea64cc38b070604245cc47d58f9232623e9c7d300421f526bbc0551aed268650d89a09c4f0ac41fa83689c4b2e044448e2387ca29e25e8c01f003a1f5a214c53d0045109e09e814117a10c56214802d084d0c3618a883b0619388651289e110e203fc3764e1f87fa3876359888a9c371a1434180229c3319fc34080229c2f1a7437885510bd1113622d844d061d385600f802107a110ae0a0842a9c27182c6a64e11881e022c1884e0f95460e5455d4e0d8a8a167a705c2b11c130f7c17c4a01940220d226ec4dd09b61baa564c49f1591381e0cc873c9c0b33f458f4e038ff210744514e0185261fe44154dff952e2a5454e8a9b1aa3185c2d48d509bfb108c4524dfb86ae21826fcc23b07a137de4598cc89beb0aac1548a769be7108c36a88a49be31c3c595490b9436242a6f7c4850a4d356e41a8d5b0bd137b645488a10816236a4faca1b13e937ae0158081122227dc4944de985560b626e7c7bb1b9d379e45588451141379642288b310bd378e3d2849f1bc321b46efcc870ba5270650989c09bbb0b0c4214ddb87d6375a6ecc7870cc9375e1548d23063637424d3ca13134d37563048dd3811e18026e8ca2512f20bea508ca11142628cc4444dcf8e361cea6a1c009009e350a6e6c1a503d1372e02980ec9b930aec4214dc786a211926e2cbff110d370e16688429b83211442f4d6b8c2235aa6dfc7df111136f615e8cb6860f0c1c42149fb93fa27ea6ddc4850e75335666a85d29b73212c2fe4db78582210a4e1c5b90bf925c64e1897105b536d61f288889b67212c45045cb800e002c2e5490f921e00aa6d8c7c51a7d36be63e86ec9b5b22c467a49e393ca278a6d5c79710d936a600480eb1a85369e0c3873e91e323c402c896f05b53696258873a9b4721042918b8f070219926d0c71b169d367e3c988269b3b0d0c4324c61908a31826cdc7930e7936661cd887091df23bc5108d229b2f21146cac63f10bd30c64238c309af3211c6bc4d9390e2063c6c8ca2b12e60b626c7c2bd0709363603a80ca9b1733344384d8990da361e66688869b0b1bb44388d83986e277a6c0c343019135fe15482d89afb01bc1774d7b811e30aa21ac4350dd935e6313885e9aef35744214d758f060e2a6b9c8070f112fa65f4802a9ae3211c6b7c63110c935b630b8d6b8b0e1baa6b4c3eb198a359e17c8d65946625e650989789ac728d460585d2982330442ea4d61811e0cec0644d5f811e03226aec00700121c926adc9c9144628026acc48f091213e26abc38d10e12e9e5d38d449aab22ac42f4d53998628326a8c49f0ba5353e3ef88269a9b169c2e94d4b8d2a1baa6a4c7e1110d351e1a688609a8b169c2ea4d438a4e19926a0c3e5184934fe456888097f3212c5fc49958e4a210a47bc8f7132934f634f88869a77169c2ea8c8710e934e615882fa9a6f0cc42374d358b622372699c3df05f52e862d585ad1719) (ReplayFast.packedGroup 6 0x17543278f3f0ba53d3657d8dff14893d2e5928dff14953d2615589b29e03291c5858dff9e023b923cfcef7153a2a5c5558a9f14b62a6c54c860b11161e7c2d48a33180e26c44e58dff1c263514328864f09b2126c02f805d1e692b265718ef715922bd27a3c35510c52b262d38f47161e2c045818a4714ca222c305818f146628c478e89c106320c74540884910c6191c56485d29e8f169c7a38b1114d22ca430582ab111628cc5188a351382272c4ae89b113c6174c2f4847d0c9e1bac29684db1e853d1e79885a71e8e29d44458a33146227044e589b10ba635142f485ed0c9e3cfe24f849b006e3cfa7a3cf4711162c744e28a569e8f0aac2d38a33146227044e5895d136217a432785571e450d8e78c83631e8b211445243639dee0d8c54e8a9715562a7c52d8a9b153216a4305879f180e26c46ff85d31a8a194432784d90936017c02e8f3512c2330c51a89dd1116221c376811f0ab6096c78180d49e6b17a42f68f3b024626cc06a82ad19632394498479f952e2a743058a9b0b5227244ef8a310bd217b437586ed1116221c2a8811d04b623b448289a51266244c32889d513821e7a489c11d007e03dc06a479f952e2a6c2d48dff0ba6136424d84c88bd7033c06889c913be1bac37681450a56153c0a58cb1127224ec2f5846908da26a44858b9108f60e3413a851103fa1e7c4894f09868621821b1cef71e1229d45308a6714d2299453185a90c163cd460389b10ba61944327849f093603440698f3f0bd2258451a888b110e0fdc1b1855b16ee26cc38988e09e7f3cec4d982b71e493cee3898f249e6b29845338a630c1616a44e489df146217b4376888b1d8201ec0a283e514b23cd452e4f099e122b8a78fc74f1e493c261558ef71e122c445948af3160616bc3058f1f180e26c44d985d31a8a1944327847900ba03442968f3f0bd23cec7a1c5571e83128c4cc89a19342132279fc961198628d44ee888b1e7b0fdc1f28f049e7717a42f6855709b61bac4ee8bfd11163b0479cc3f71bd53cde493890e9e3f28c44458ec107ca2a146528ab69e133c7c7848a4c9e6b212419e846d061a0c441308f33858a0712784cf0915ea3cc63058b129e5f3b04794c9b314613c2677b8af5162627162d482ab1e5227244ef85e90bda1bac3768551023a271418e8327196219444ea89c11e462572658c11d019e034c0a58cb1010127162a8818f0b523cbc38887131e4626f44e2899712e619443278de9019e034c2958f089e471c4c38885d31a8a127c02e8f229e5f063c2d482ab12ba20d44ea89730ca2193c4ff8de9019e14ac1cb8f2d82963cae475893c9e5316a41558c0712da26c44d985d31a8a27fc328864f0e221c4c387849f0942017c02e80d11e4a17a466189dd0dd61bb42a78f27829614444d6893c9e4b155c791c4c9000a2692790c3f907ee3c1278fcef7161e2c045238aef1e3e0c6418e8c8515013c7e62b8ab30b4e063c3058f1d14623b046528a809e3b0aac603896d13660b746f487110e26017c02e839711ba23fc78dc4a10ba53c665978f17963e3c563a68a4c9e271d345224f1195be2b7434a8ada9e1f2c1457a869516253c3649d814a9e173b645a24f09872e2e32783c93902953c162d486eb0dda31dc482893d029603dc07e86510baa27044ea4c5787ca315c4ff4f03925e2dda780c32b0e9a29a277fcb771232018277ec5af0bd93bee77d832d065228e277dca3f0656297277ccef9064a0cac52c4ef994720c7c51d49ff871e27fa77bcef71df22c043548af09df31a6434f8aee9def2c7457f8695161d3bd615882f89de7081c3c64ef18bc2120c3014eef8da61b540194eed8ace15c427e4eeb801a123c3014ee987be0e5421f4ee7842a3262772c855169a1d34524861314893b8e2c2857f17253b8627988269dbf01dc1e282ea9dbb292430e8a409db729ec7608a949db32ca43a68a569daf1f5401184b90e813b56135826f03093b4e5468aa71d822d12768c2151cde1e2a767ce6f0f113b36018856d1d971e444ec82169d9315c42b684929d8715c426b4e239c463b0a763c3e507ea29e2711c88b1d82388a762cec1151635245444ec39526331453b4ead9d5a2cd43ce8b229d830fd44454ebf95422a1c15883f506cd3af601688069d7715d44038eb9805a1b7a75bc7230db70afc42146d78db600bc36b4eb58b7a1c844214eb3827e0262758c2bf108605e41744eaf85d60bc415f81aa9d5b1e5c3d28b209d572a145038a589d53002c0c085250f213a7669d868c9d2312c40064d3b822a178268bc2c10b7e210a502c66f140928be04a8310944708c43c54a1d890a12b45054a03800e0b045014a1b94ce298c3098a7094270e6c3d28a0716e621ba505c78913b21f72504ca8d001a05ec18749d782ea275a503c18f17b9281632c867313b2008a501c06f14030bb4175823f035527fe1558327031e0b624fec3df064210fa4fbca7b13cf0b14163800c93cb148c24949d98f1208dc3c849d7846606a24e9c8c71d2127463058d3a939b232468b498d84be3a7200dc98d003500164c68004928326344a0492b931a24aa490c98d124100ae4ec802a91d32764474493f93b224fa48fc9d9123d24164fb890491d727dc47548e793ee239a4d6c9f7135925a64fb896891cb282c47249479416251a493ca0b124d246e505891a91fb))) (q (q (ReplayFast.packedGroup 6 0x16dc2da80d116f10d8e44583e518aa352459641b39dee06cc393836312c22bac5868b1b14e62bf452a8b470c160aac79e888b1d820fe41fb83e5151e2b046528b430656215450b89e31e093cf630585a7146628d44e089cb1e9625724b0c7271dee25845a48f3d168a2c7452b8aff15da3d3453a4f3d92c22d2477b8f3f15b62bec5228aef14c62bc42d4832b10aa283c5068a1713622ff44f186511116034479e4f3f94d63bdc4b08b491ee62c1458982ab0e4e3dfc2d78a33146a27044e58c6912ba278c2f48f8510aa0cac79f8a429f0b3cfc5744f83865621527bfc8870fbe2cac6a48f7e9f0326fc2e948f991f228327bfcb2f149a2cb419587c5104621542bc8f7d942e3dee4f186ea9ef31c6c3dd8789110214f47b8496196662bd43938ef71ee625845368a6114ce29942d3860b1ef228cc5188a351382272c4d889e30baa174c2f485ed0c9e1944375803708e6142406784db09460184490899e9ef3222c76083e514b2329452e496192c23cc45714961960a25845894f7791163b041f28f759506329455a4f738e361eec440873b0a8e3dc608b868892c33bdc4b04c6191ce24a24b0cc6112c228d47b84c618b5e1c9c2f482ab15c631847b8c88b1d820f945438ca515713dbe7b78adf0c1a2b2a7b7c60b0c222b127b6cbef110d31865198a35138225744f18f3e86c70d8c6308b309ed723dc51b4c6198c22cca7b4c57d17253d9631f8f5898c329ac5898c6115ea18247ac8ab907ca32045198a3712de25e447b8f649ecf0a14193843e9ecb0e3c155886910be0c64424843f1bd2293454381cf05f1318677b8c6115e93d8e63f8a7e98c331845824f5f81ae018c7abc91b12613d461fa82fa9e2b0cf44344c6198c22932789ca31110d31862d782ab0b9a31841f28327071e32045198a3112de272c4ae897f1bd20b6c2f485ed06d2062401b847d019e2fa2630cab918c234745964c618eaa31845674c8f8fbe208a630c63b1eb1315655c879f16550d8e0d98ef706c62c3458d8a7316862bf452a8b470b5e0aac195861310aa283c50689b113662ff4789436386c629d451c8a6714e2286c5318c6114ba3bec1f28c5498c334743a98a6e86c70d8c5994b578ea62d021b1caf5149a3bdc630870d06c628cc6348f1516320cac42a875316ae323c58b4f15946631a4597832b0c26215232bc5bd0962124a1b1c36313622cbc582888b07ca0fdc1fc8887105e3c4c55a879f162a1c5438b87650fd6195c48780d311c93c4e195888b07ca20bc3098855141a3d7c50b4c61949a0aac1b189b3145b16bc5824363941e2cbc19588550c262c4a0d9cb1f0dae0d6c1b18ef7036628b45868b1b14e62d0c57e8a55168e16bc3098ee518ae3d42516ca2d1e262bea516cf15145a3d5c6304f6187f20fdc5c94f579eae29327aec83f06213d5e15585af128628345978ee586563b92516cf5d1dee1c3c7ab8a2d148e2c1c3cf8c5715653d5e5a28a571eae27fc5da8ce6945b1c3c7b08a53149e1e7c77d8a3f1dca0f945168a0c9ec320bc62b8f61157e0cac3098ee51ea3283c5068a171362330c5fe89e30bd217b47a8888a9ec31c3c7b1832b0c263b945ff8f609ec71e7c59b4f6198ae1c3c417879f11162cdc1958ee5141e283450b89b11ebf330c4f185e91ea217b27aec2ab1dee2c745248b011632315c2d7832b156a3b943cf8a0f162a1c3c4d941b39dee2bd40d98b0497d3018c473891c836706cc5988be914d53d6e1588f2897d318242d78a4d17d22cca7acc35510d12fa61558c5718fe0c54519895d17d22ae218acec1150d06ce58981b3166229ac1ee85af05560c544d98a311e3f222c599431586b62fa418a89c5909218fc1a18862836706cc535435d80f60c4212ec0d3171906ce52682ab0b5e0d740d98b47190228cc4e2895c83670aac2d78f1f1286257c4d9895d1ab627744b5896112c625dc51889810dd61bb44ff85ed0ca2193c44585510a56051408e8ac3019e034c23d8f571a420d9c1c6839708d211ac47f8319067a09d448588dd152239940d9825c9e3f16bc386870f0d0a27144458f571676386c4ff8b8512d622044cb82350c9e14043c749c58e261c442d78a331462272c4d885e90ca2193c0698f1e926f249404045eb8c7e3d1a1aec2ab0b5e27144a1895f136624dc6ad89dd12d625844b18a3113fe17b47a88ac313fe063c2d786510c9e0d746f48319063a17aa7aac91b12053d4609483f7110e157c482893d0ca21bb4067814a938b2cc4387818f0b5e27144b689b113fe3d5c7a888490ca20d747aa4f5796761e7c5614f559bd20c647a9c63f10c53d461fa8ec70f3e2a225f4c79f1be127162d789c90bda17a40948a310e221d3c59983f7110e157c5f484c88f3f1a143418b85181e22021b1c36307ba1e7c4e28aa09e6b26c43288f350c9d3d3e18c8862938b3c3c4e24c61948e1d3458549c5938a2d246308ae1164a292c5888a6915e63d3619582ab0b4e21545078a0d142e301c4d98cc31e97278c2f48f3f9e021baa78aca390e9a29c2630cf15165d271663089c5163d3c2e2518005133d3c0623e85510ba6136c2988f40938b2b8c57a8b05162627145354dff91ba245c0304ac98c8e217a4e2c9c514991e7e77b879f15922d24785888b146628c44e089cb18d23c047a58f4d0b5e17a42f68f3f148637fc5744f3f9362) (ReplayFast.packedGroup 6 0xaac325835b1f520b6c02e882512d20a143f087e9087e26444bf836906ce2f7e06b8bdf040125a64b48af89fab0d6c7e8cf091c453e360c78fc31f1a0fe43528fd09f8734047dec6771a1234147dccb8516461f845904f8d8c9628dc47b8a3112fe28cc7de8ab89f132aec3f08abc83a329340e8869f1f123e3444483dd1f72340443f8fc29f8b0d542334fc386aa119c11e8b9c9f1b28cc4b78de9071a0e3c4408fbf1f1a28cc4b78de9071a22041c78fc91f7d3e260e8869f149a063c7c48b811f863ee644483e51f9e38927c4ca4d031e074434f86a30d4a3e247c6cd091a0a2bcc6148cfe9f1328cc4b78fa9146225fc0c681890556192c7c483f707ca243c5bb8fbf11020e3416d805d1f723c827c4ca3312de3ea43258f8d1f123efa7c6ca3312de3ea4518897f12f20aac3258881071a0b6c1b4805d01ae24c4493808305f63e345588fcb14f13e3651b88f71f19074652682ab110e28cc51b896f11ee3f141fc87a703a237a41c688811f7e3f2479e8d091e8e2bca0e8c3f9110e3f440c78887146625e40e84fd1831e28dc47b87a71f7e28dc47b87a7146225fc5198979055622047e8838d14f20da409182fa9f8b29347e283f51faa3f5e7e48fc3994a3f0a7eac64b110e28cc518897f146e23dc7de896f05563b1c7ea8de9071a3efc4404fd5831e3f427e9c1d510213f4679e8fcf95623f2e31a8c7e9f8b192c5268887146628c44bf8a3711ee3ef44b78fa905563f2c1c68de905b60da40c7805d01ae24b449c814b1f8a28d44f182ab0dda3cf43048fcd9562211c7d34fcb8c9629344438a33146225fc51b88f71f7a220433b8fbf18e2342467f83551ca13f263a48d0516593f1e79686ec9f8b28cc4bc818f03a307446528ef51f8734245424fc18c6213fa7dfc677173a31c43e88abd0e922ada7dec96f1f520aac1f2838f087e37a416d836906ce09ec13f818900ba035c7ddc931126625641008fb99f6e2392784c8491e113ede2d58fb58e2a25724b4c8470b8218d430085fd011a022407686650ad6122c293800d170a0e5e391820b0f1500a651b88f7146225fc519896f071e0f943258de90f4e0e5c01449358b4e17b23d3c38f028e1102281c64719fd0e5e1cb82ab0322088452583671a120f9451f4029946625bc7d48a3711ee28c44bf82ab07ca0e3c7c4843f06d20d9c6f482db005200e40b280d7126224cc4a388e512d223ac0c9849b050e140c3d3858512693ea615583991f4b017c16d4f89946e23dc518897f146625bc15583e5071e0da41b382db087e00e406b82491e053c760d98f1d16613de616d80f906d11dce3b6852f0ee53c86497895704020db401c80d69e3b19c45714c5b84aa316a583c0391ebd0d8e5c28880836729ac0d98b12845f1f845c041b385560d8c0d9822f14ae2d1c5768b0f0b5233245a2832b0c3221545078a17180e25b44d889b313c617542e98f730e1a017c02e8479160e1a6c78e8b291b4e34ac6f4838d17e62cec38b88e711ba24f447f814b0a621bca6d3c4951b4d3c760c78f1c960f11e432786eb0a5a153c47f89a911ba1c5c288422f85560d8c0d98a4d045e0cac79086990d4a1a8c56e8b0d0e9a18645818855141e28545068a17180e25b44f788f317fa278c7bc8b77121e242c49c8965160e26cc7b985d30baa11e402f805d1722239429881670de634ac0a54f7386563d2e1558f4a960f23f456e861906560aac41785ab0b5a23940c48d2b05ba37a402f839702962e4437985790b0214ac2c2800f16120a240ee8f731f1205a458387df0ee53c86526832b15c6186442a8a0d142e2ff44f18b0511160f94790422f845e33245a1422f845e3e9434c8cc916153de61fb88890fbe1fb47bc8b06974306240c68ba09f4b222c76083e51f522c2c5408ab3108e0cf47d24fa9910e1f7c44583e507ee0fe41ee82ab06b63ea45748ed3157e16a4427808f06760c441868841058a0b1c0068fb30c1218cc7828ad513c2277c4e0895d1362174c327849f0eca2c947bc8b369f67180c30084d10dba00b40e24fa991160f944238fa89f6325744d887650c9d3ebe5578277994a29f2117ca3513c628c44d88a3305560d6c6648ae9161616a434c895d0ca2193c38680cf01a603442808faf164a08bc59b8f790f7622043c78117046a09ac34482170a8e05d43a0422f890228c44d88a371a421c5c284850b0ec6238446e88ff16ee0e5c0c68277045d3ebe2408c570e1e1c4c4708005127626bc0a586ef0a563eb62a785109f5716ac2d688dc9f5318d47d3c86306aa2ae27d2c63510c53d1e42386351e8d3e8e2db88e486c70d8c5264b6d909e2db21b1c36303663e8c6bc8b2e9f471d3458f4fa18eae2b321b1c36316253e7e2dc86291ba50d8e1b18b331f3b1a645824f9b8e2a16d44d94f9982961bca1b1c363166531560c38d2a86c72c4c62a81b316620d8c5354f97887e07546f44f958b021baa7c9c14508d50d8e1b183e5111628cc51b896f11ee3e461c78b2f149a0ca47c7cd2b1f1b075421f43638b723e3430482ab165e29341b1861d065628cc567896f096e178470d80590fa20b740c387429f1b0d8c5198c69165e3e0c5264f8b8e7e1cec12081a89f131f144114f879a32167a1b1cab91a3a0d8a7c2ca531ece2cf27bfc285087d3d3604783109e970e5c79fc18d05b131566bc81b292c3)) (q (ReplayFast.packedGroup 6 0x24cc4ae89591fff1d9c1004ffb9b32287c5fe888b0d461a94444839b055625f41b3825506d228944b789c10c963fc44828b771266035c02f82df0baa05947f14dd380be0b7a5d0c8490b8218d46e941d18d461a943498d99144a31a44b789c10c960aac1cd8ba114a6242c5bb86191f7a25144978ff11df2035c0e8801500be1c9c16f816503252e866cc8a2512de1734325839b1ff618245a486190b822ddc4978ffd063a2e827fec2ab1f520b6c02e80d69ff73664512896f13820aac1cd8b77125e3fc406b805f1feb0b7c2ea81891fc53fc62d6805d0ba93dd66cc8a25138228a44f18a1f17fa25bc155839b1bd23ea47a582db031201747f7497b80520fd41f28ff112f63dd2629c6b118a53fce2af85e892f70f941fb83f507f20e6c6cc8a25143e28a44e0896f13962ff44f18ff514763fcc7fc88531f7e0cbe485897b065d3fce1f28a3f07ea28ec1fb83f9055637a47d482db00ba3fcc7fcc60918fd3fce5fe8ff3031606447f74ff59fea3c247634ff587ea3fd43058ff78c123d8a7facd990736287c5fe8a2913c63efc51289cb12de27041fa82ab1fe6063c3a782df00ba3fd434f85a71e7217b27facf471ec6191c5634ff39fe61a7c2d386eb0bd23c044a14fcf9ec63f3c7634f639e8e3d8a7f9cca51e8e29fa7f8ca4d162623cc7f845558dda221c37581450aaa11a4236890b047624e41ec80f502953fc66cc8a2913c6287c5fe8a2518d225bc4e083e507ee0fd41fc83dd05560e6c6f48fa91e960b6c0c4805d1f7a2a347f78289957e0cec1444fef9fda3efe3518fbe9fdb242c7f68b76805300a45354d079a0e22027f6c8ff093223827f5c7130e2223827f4c69f126900a60148b129fcf03dc7f2c90b12720532014c02916613f8e2d585ad11c13ee638684950e7d3e360bd82169e730fe479c4c2392ee28c417d888b00f6308a78ecfb91a5506ce30c8855141e25b47a58fa9142e278c5068bfd03123ee47c683f907ee22140ee40299e3a00a40d94fe18cee2e146804fdf8f763f7638d873c805300a459949718b4e2bfa47ecac307be2a4247dc9711a8900a60148a4c83a3292c349869f148a1704427808f0c0218cc3a58a40805300a40e888f386562cba144c5cd0c122d2430b85c1109e023c7ee8ad4805307440148a4d165e1d346848b1e83bb18647e1400f8556186442a8a0f12da0b7402e8f4b1f52285c4f18a0d17fa2854479897f1112222c35286a311fa139c4858b7711f624e44b288ff125e052c06b86f306de16042c28169001e0a240ee48fd849e095412c81dd06de035c3ab893111fa003a7eec3110c063f6e16282c71fb3133400644e78c3221545078c0709cd3ee630c8855141a2ff444586a30d4a2224507896d1f5225fc603818905563e147dc85ab0ba63f2623c89b29f73239c4728933121e035c12a836e9f1b186442a8a0f12da3ea45068bfd180e221c44486a50d460fdc273c90b121e23fc24c8f8511c900a60e8864b00523e347e486930d4a1a8c34f84e7157e2ac430c85c11fae22143a68fb910aa283c4b68fa912fe0aac440838d06d20d9c7c28c5a9faf186442a8a0f12da3d2c7d48a1713c6222471283f7109e242c49c88ff0296023c37986010b0218cc5564f858b5a017460844998b5612642e944e783a200a47c683e51112139c7dc874d165d1746634898089cf0aac1f2838f0c9607440148f8d11121f7c7e4869f0d461a9434985d11bd225ac4b9896d12fa28644c8836906ce110421f80cd01ee09543738275050a09fc42a8b3d15f6139c414890b0b822a3447f8665109e023c294856319f2167a2e8c64b03a200a47e486a50d461a7c1f28f8d11123e140c3869306b6220433b8df90ba13e161c784e78556139c4b5897512fa0bec79b803f06d1139e1558fa905b6017479b84e712ed3cde17d8e651e6e020a2e8c5cd0ba218245a486190b822e8654689a7909e374a2e8c9a712e6286442a85d11519269e15583e5071e192c7d482db00ba17445468855141e139e4bf84e68ba31f7c1c783e50ba225cc4b68a19132221544128f848ba30e3c1f282ab0c963ea416d805d03b22604273c36918b60d9a0ecc18f1382269c6348855164a2bec2e0884f011e181c30084c30c662b540ec895d0ba61c3424a874083b32e842e8858103b2139a7e4cf8d11160fe41fb83e5157e186442a8a0f142e25b44f18fa91f871bb40a5893912163efe63b86ea9f1b28cc6348f8d157e3ef630c88549f1b28cc4b78a3711ee0f941c78f9692d33edc10040298556192c5298a3f0c320f941c7802910aa22244458a0f0d4a1a8c4b6897f1f520b6c1b4836700ba316a0e8ca4d03a20c6418e832712d2293418e8fd69f13182c6a24969990a29e20e8c1d112d234047de8fc9149925a652681d11f1a3f0c349869f110a3f647df89930fbe0d6c33a86771f120e3c638896917393f661ad87df11020e3470a86771bd20f444b6823b132220943ef8ab912d310fc14289689f8729347c68fc3149a3efc5198fd591163f461f28ab89f1331c45c28f889f7f25bc6f4838f1f7d3f0e1ad8881071a37a44b58bfd1fa13e360c78fc31f1a063c7ea86a51fb23ee6683867718e23ee27ecc35b1102385433b83d11572220411d8677071a221434f86930fbe0d6c7ec896d132210fc142882512d13f66440823b0cee0e340c681890fbe) (ReplayFast.packedGroup 6 0x265c5fe8de905b6221c4b98a53140e27145214a078b5201744ae864f02ce30c24b9ca491f7a3ee4521405b96260744014805b1fde2c1202dc05b12b325cc5158d9880b7256402d83e507ee0fd41fc82ab07360b6c50386991b3228a44f18a1f17fa0164435835b1412182463f8fa71c463aac41c83551dc928267df86ed121603f47834a0787ea2714540405b87ca0fdc1fa83f907ba2564155839b10d60d6c02d86991b32289450f8a2912de31a44cb8bfd13c637a416d8a07030e01644fb8a091649404e2dc85e094132afc5468699110e1f7c19d85550c123b9441e85a5107221042df85bd0c9e257450485010eca1e4459b4ee58bc2151c25b868d00263b6e08880ca93ef2154309861d13ee20f42dc8ee518d62d624fbc609163e178425b84b1158e3b6c55689f720170cec7bac08f109e0c4202dc3f707ea0fe42e682ab07362c2c3a68d99144a289c50f8a2912de31a44f8897d17fa278c6f48f4b05b621540c3818900b52566155839b1eea3fbc56e8d99143e25f45fe83671112222c62e82550d4a25627f7c699200d3ebe666888a9eeb0fd41f28f751f5e0f941fb83f905560e6c6cc8a25143e28a44b7899717fa278c6f48fa91e960b6c0c48fef0d3216a4443864f12ba156c3b2848120164046288801b135d402e29586ef200b052c48589389fdf01746cc8a2913c6287c5fe8a2513820f941fb83f507f22a047f788490c123e9a7bacae307ee0fe4155839b1eea366430c8a25143e2c2c4b7899717fa1a642d48de905b6221c327895d03120174618c55b09022de20e8c1d1166525ee091803f01ad09de092897a83a32c4c0e8864b005209dc8058a432022401c18c869f148a40146188a52a00b401477c5011a00e3de4155839b0d4a1a8c6cc8a25143e25bc4be8bfd05b60da41b388890072316a805cae320160c6418e832b1f3e401a807c40d00653e7e34f8f9f0c7e40364318c7f108e29fa7cfcf9f1519402e7af8f7985560e6c7bc4f5f8c960aac1cd8d99144a287c4b7897d17fa0b6c1b4888b00721a947af50099236018a7bcce67144a287c4b7897d1ef13d567aa90079ff6222a7aac2ab0d3e366456d8c370b82211c31a8c229dbb3d54031427783a200a41fa83e504ee28ec51f8edd194a294a7edca2913c61bb276ec3f51476290c1ee8fdb06323b7452183f5147640141f28a3f07ee0fe41ee886b06b6366450f8a2917fa278c2aa45f18be217a40218080a00b1a4c34f8f7314893f6e1fa8a3b07ca0f747dcca3f067623cc76ecedd0c262914427808f18563f6c18848f390aa12967fb8a0e84ef074401484a511e63ee413b4fcf8c1221a27dcc3190c7e21a273fc0370b6617b24f5cb911f7e2dda13bc3e5155e0fd413b48f38052074447984a48eb3075c16f44a588fe129430483f518fe2a1a252c7590949141e1fb83f905560e6c3518885121e2ddc4728b911e42141c3d087150ed51d664b7839b05560b6c42983e507ea366451489e30eb203f437686930d3e14dc31f8fce8eb3366451489e3143e2ff41f283f707f23efc4b78a071e9624140158b77127a27ac5c8814b0de63b8c3ac453794fa2e8456d44a5944a366223fc39b05563664512896f05b601646f48189030e281c7a58a2913c6287c5fe897d144e27c463483e507ee0fd41fc864b1f7214dc02dc4a50ea6005c02d80fd01f20db430e847f0dde2e1e63b8b8688ff184c30486930d462214015890f12b62394100871512ba169423f876b0f2639fc5438f7316b22bcc786c4b70e8539fe53e89a71cfd14de3048ae9151a2afc59285bb0bc212dc0098ad50c220cec57d808f018d12961cd8a2512de37a40c48a0705560b6c7a58a2913c6287c5fe897d144e0f941fb83f9094a2e4449d8b7702961a8c63b86ee894b0f941fb83f905560e6c25288870a6e15ec3f586ef1e423c3229bc90516ee24747908063007a00e44ae876706d9129630e83f707f20aac1cd86a30dca24144768b77123a267c79080630f42000c01e8039094a25741b687690a6d3ee642a8b2e8eb316043ac4f9f8d261a7c57d8f73909e3e7a129c3e507ee0fe41294e179bd23d2c0c48b8c982716cc01f85ec84a72154507896d1e962e445bb86a304a525ee1558f4b05b623ac01c893301ad094e51989e11276094c5bb493f98263dca129cc7702961bc20e8c64b055600a41cd81d1163a295c6cc8a25143e28a44e089cb12fa278c4bd831d06560c9c5a28ac31e8e2bfc30585a71c2635147f8895d08f2017c129836906ce05bc472893101ae1a8408d86ec84a7182c129812d0803047c37642538c16351402f8e1308f23fc42d382ab0802094c1b680d7126224b449388e512720204389814b0bde3c0437944018802262c49f802b0296385a4bdcd99144a31a44b789c105560e6c7de8de9140e2d140c38b2919922bfc2d38e131f7225720e8c02912f60744589418d8556289450f896f12ba25f41b4836702de1d9c1008015031a035c02e82dea00731747fdca311fef30dc6cc4f4f925a23fa4acc39b120a24cc6cc82ab144a287c4b7897d1ffa0da20e8c64b05560e6c6cc8a25143e25bc4be8bfd06d20d9c444888b1902095434986a50d4607447fd860912b22914482884712663d3c7fe4959944a192c1cd8959063a0c9c7fb8a7920032e84558495984aa25bc1558de91e960b6c7fe81890b9e)))) (q (q (ReplayFast.packedGroup 6 0x52413d80390312018c48b895511ba3e6c1004f8f8052003c45f88c305563d7c7c783e5071e0c9c142888b087e1a4c34c8ef7132631b44bc8f7300f60bec5404f8f8052003c7bbc8c315713d7e5848d4115793d461f2888a9e7318fc6ce493f927e389278ec7b30e75003e5978b13001e11fe1958a4c801f003c7fd8a4d001e27dc23f8ae293ef12947de447f8052003c43588d5086227dc34c8b050b9a11fc7bc85cd08fe3d7a4fbc39b0e9a0aac1ad8ec111160f746cc8a2512de31a45ee82db030e01644fb400f801e2c4a0eec9d70f1d003e00781dd165e28cc6348f1d14993cae2e482c710853c767c18ed38c322b8a0eec1dd165d35ee4278d7a9d571bb4375811d0296161479541dd966230c4526800f146631a451b88f712de00a47c186090c261d4c0ee8eab150e2cb41fa88c71f222ae2755c5b9146628dc47b896f134e213c0478c2b0ae21b740a08eab06762ae41f28f9083bb1d4c19586d71da607741c78f8e801f003c5894f078e46210a772c0cf0ca1003e5978b31149a1d4c014800f11160f947728b2c9e0b070c1874ee5918e2ae2769cab1118e2be26eac75315f1003e0078b310d3232163388b0483bb0f941fa81dd118e316e5588f731d8d30c63388b30935729e449fcf73156107765458f7315f1003e0078b1283670aac16d836906ce01740938c5a801f0aac01481b3001e222c44383f907ee0f940ee8a55148e294c5218a3f0c32231c5288d490fce25cc4d5893e83bb2b8c0ee8b2e927f16a478289e113be27044ae89b10ba6193c23c852d0a21003e34c86a50d46291c5868add1616186449f8f831862003c50b83f707ca278c4828ab3127a231c0a58b091dc61bca604c75315cd2d2e5bb898192ae0802129c48b0ad6134a0d9c02906b606cc1298ec11da628ec53e81dd8c320772129c2ab0d4a1a8c34f825314a6290c51d86191df221541fa8b811f0a28344ba8f3684a72b8c3258b2f0c3230c4129800f865618647c18a0f12da3c74007425386563e0c50b89e318d21a8c35283f507ee0f947638a8f118e242c1298a8b127216147cc42898f761d020d9ca4d03662b8c44583e507ba0a240ee8b2e921307d43c541dd91160f941fb83f918623e0c50b89e303b906ce57186930052260448481b3111126063048b4903b317044d341b3855606cc4b781d90732017c3ac8fa883b306cc6348f83168625bc34f869305562604218838f064e27fc46c8de905b62c940c387c503b126060d98c691f062d0c55f88c71d4a2cf20d9c69f0d260aac4c081b3073230c41b48afb019a1704427808f0cca1804303848b0ad618cc26941b393c2264c4c086a30d4a192c15581b3071e0c9c21f836904f62ddc49780d71ffa30247f841b38d3e192c0d9800f15f506ce35186a50d26192c2e0884f011e1804319800f16862afc56a88c7167a1fa42c3890b1dc9003e19581b3001d24261ee83e5051232144848b4a990b31a47c18b2e8513186414449098d3e30c44848afa98630cac42a8bb51f51242642785c100be0e641ee8693011e18043198013190a213c2e0808f0c0e03d418882c5058e01e4060814512120334332848b00192d2e4f0869f186200646ea8afb16960cac1294dd58d2617044278dd5109e1704349808f0c0218cc783493f865624fa783c9e107ca0fdc35186a5121624e40a586f31e0e0cac5a18ad50b0e2cf44638abe9e0f00641298b2e98630f941fb869f0d461a946188afd15f62d2c55888c712163c1c57c4f279dc63e62618c6930b82213c6ea8c30990b0c6419d8c849e0f3b8c772c9391f31321644283e50d461a943498fd7157d30c61f283f70d461a94349897312162e4449c814b0de63b8c2c0884f0b82023c300863315ae2ab46828ad292e70fe41fb8b768aab0ac47a84029805229aa282c88b07ee0fe4438886d0dd63efc1ce853317250dae1b3836b0572035a197c5390b3d00a60148b3283a31414327405b8c262bfa014c1d106b600a4435805b12e629245238fef1b320f741fc83f507ee0f9450f8a29147628fc4cb8bfd13c60cbc5218555138a294a2aaca3f1492291c34c83190aaa18243098eab14890cbe34c8887063216a432785550ab61864197497380b60744014831d065625cc6428a8318622c62642cfef15022c2c618cc31200d25ce02d832b063a0744014897315062c646188d99143e2ff47bb497380b60c9c195831d0632074401489731f3e3b947e78d991452278c50f8bfd07ee0fe41ee886b06b632142aa8ec69dcb016c18c8327063a0cac01481d112e63e7c1fb83f907ba0aac1ad886b16162a3455f8d99144a287c51489cb132e2ff44f188870aaa18247558afb0b5e18444ae864f0ca2156c24080d3121e3ce44d184c90be53aae2dc884f011e0c3418882c5058e3ecc006497387ee0fe41ee835b10d625cc6cc8a25143e28a44cb8bfd13c63b9434c88871e0e29f47558aae9e0f1a644e083f9055616a44ae864f0ca2156c3b28481019e3c1c304860b20193c1e2e986ed0dd614c47934ee595022acc6188eab9ff21552618cfcb1ded25ce1fb83f905562ba458585a90d3236645128a1f145225744cb8bfd13c6193c32888870ab61d9424080cf11da24144d7893d0a22052c29586ee80b7074415580290736016c5248a470d323fbc6cc83dd07f20fd41fb83e5144a287c51d896f18d2) (q (ReplayFast.packedGroup 6 0xe645404969919e17aa4b0caaf073229f2433c1d112c219144e2886707360aac6cc8a25143e25bc4be8bfd17ba0b6c7a5836706d2222462e818900ba049c12a890f005623944ad8968938b2b9c7da8327063a2af454588cf13893ed6573839b055636645128a1f12de25f45fe8bdd05b63d2c1b38369111231740c48039024e0954487802b11ca199c4ad8b09040219347da49618c8a40320e8c645200e405c1fa81d106db0c6465341d187ee0fe41cd82ab1b32289450f896f12fa265c5fe8bdd05b63d2c4438d4903121f9c5bb895704020db407c803917223c84470896103a1405e806900690cf0c9c18e8866a01b0fd41f2886795162af41ccc849067a219a0ebcf6103ae0e627fcc92f0556005c29885d700ba3c8406b816f06d9076e0ed88109feb287c4cb864e9f9b260c5154f6b81a6033c031418d831a2932782cc0b12bd348613e843e96971c3c4ae49938b4e290a0c6cff50556141c7b58ff913262cfc56083e5071e0c9c0c649938c8a405c460866b1a422d2c4c9896d13223f341f28f049f9b23043358d211f992d2e18c831d2019264e6908b050d5e1ab47a588c10556406457185a91f9a0f941c78f051bd2264c4c8898f031225744bf8bfd06ce3f5c44487671695406657a88c11af1348615586b30d621aa455983e5071e0c9c78289931322263c4b7897f17fa37a416d8f4b06d23f5c444818901f2348280bc6450cd62c243548af9202b23046314f979f2e2dda48ac9150d693e5e7f589429ed740547cb8ab9064e3daa7cbcabd07ca0e3c193888b146628dc4b788f71f2d40562838ff9965a3fe459850018e2e23927fec755159d3fe64e68749163d273634089cc9feb3a945264fb98d023ee27edc6c30d7e00ca0c6c18d1e093f5e1fb87e9111130fe3e78c3e9fab057419d84689f7705743178d609f730d8c7bcc3c91c31374e00d89ba87330aac1cc8dd29ed70f947828f6b11153d563ab8ad29e4f0cac1938abe9d4b3a94596418d932626444c7896f12fe2ff47a58de906d206341b34f05871e3dfa64ac39f10e12dce1628f0496af0e74504c7ab10dd26ae31989a69303121429d84bc8a0f141c53549078e3e067439e47599fb63662372c5a90ba514de38a88e48a0f003c59944c5898a16c216fc1490dd90a0652b8b57168909ee01b8082801f003c589427792de0b6a0fcc90712b60e6c1558276831b31744448189024e0954014cb770fc22602007ca4d04f6003c01482df03f23fbc1cd90070d4a1a8c1408d99143e2ff444482ab143e25f41b3825506d228944b7802b120a2ddc4ad8933031a16b47f180d70312374a140d0070d3e1a4c7f78add0a6e0c747aa41f987360aac1fc83f707ca07e45578ec71b32289450f8a29138225bc5fe89e305023efc4b98ff514121a4c34c869f20022aca140c343109232520fcc3f5119a26ac34986990d3e14dc1fa86930d321a7c7bc82ab07363664512896f143e25f451389f113f6270444286a307ee0fe44b9890f125e2dcc3ac805d00be035c1b685070f560a040fc88111fc62394372895d08f2174a283c2ab1b32287c4be839b07f2017c3518973125e1a6402e80d706da0fdc482893d144a28a44f18a2713e20f942838f2702de173c4ae4f7995162c245d08af896e70aac1cd869917ba0b6c7a58fa90312017428345378a6e2b72583cb7305b526ae1aa8b071b3228a44f18a1f17fa0aac1cd8a2512de2b8c4d5805f0eb126ae1f283f707ea0fe44d58fc298b740143764b079b3228a44f18a1f17fa28941cd82ab12de0b6c1f283f707f22c1c3048a08960f0fd465349ab8c12329a13bcbdd04ee3ee216fc27b0736003c15585cd05be3eec34986990d4a1a7c62d89ab1ef236645128a1f12de25f416d8b0706d126ae193831d13553f3e2dc85bb1ded316e1f28c5a9f77401c7cf8ec6987712dc2f045b18b6217a216fc00f04f63eec34f86a50d320e6c1558fcf05be0c746cc8f79144a287c4b7897912fa0b6c17d83690072020c61d897a9f9f18fc1fa8355194d3f2e3138c9e9b0736646c186ea9f77003c13d8ffb1d820b7e7d38f76802b005415580fd01ee0b7c7dcc36d031208027d3c849150d3dde1aa8f769f2318445674ca7994e2a1a7bbc63f10c930ce19e8c3284f7293400780291eee09ec5984f5f868632ea62bc5a70bd109ee15588c3117e09ec62b8ab907ca0e3c1938285087e264c4c8898f12de25fc5fe82db1bd23d2c1b4888b1112317407c8189024e1a643f48d218fc23c845bb4c5785562b9c5848abd1ebe1a642d483e5071e28c462b89b312fe26c4591870d06ce348432781f5166a14043dd878e84f7192c7c88a33146228dc4bf88f704f63e9c55c4d81811e18d46c04fb386862124722427b92de0aac5738abd07ca0e3c19387a7087e0b6c6f4836906ce3d2c13d803903123eec7fe4f918c960aac7c88fd50d4a2ae41f2838f064e0a14444843f0fd21f844c9899112de25fc7a582db1bd20da41b3803901f206245ef4f918c960aac5738abd07ca0e3c193888b1902222462e869315f2211c2e08ba10c6a2a2c611896d12fe3ea40d94f7798623ddc5984f8f932e27727bbc5cd001e00a446188bf1f1e28cc5188a3712de23dc7c88f771f4f0f947b3c38f1ecd3e7e31f8f99909236727c8c97f05562c2455e83e5071e0c9c220843f05b637a41b483671e96) (ReplayFast.packedGroup 6 0xef417750a18936174a84fc5a90ba941f603d907c9e7f0e8479f509d87420b64112c225087d426e3f888daa02718a4809509984260e2a84bc70d12b942564778990a127186c42a509184261e42847c27108594236109841d0715422e3228dc1916a3702844c3a507d60aa418d8a33146e421e4b7897911ee0b6417c81cf21093ebe3548faf1a4542161d2843ea10708641c4508185520c6c1f4807f05f53e961d18fa498cb21546328440a0ff1ac426385e8a0fb05140614d2d86360f7c696507b8fc2222283cc131013141de4458c5d122930e661c8b66a02b18b480a50759182217a839c83710bd41c64668868a0df2c1c437506d8fd6242a835c3fd05f604ac445506980720352504c3ab1411419e13781caa0cb1a64445865107ba03341c24ceb918e33aa831c60f10a941860ae83510195417e32288cf1eb141761a98cbaa0b70c7c4fb505998723ef282bc845114510063508400930b01fc2f643af91d626141d75055928628323d3c3e30f4d414e1fc8e60a0a322c46894c918fce3242827c60f1a89413622280ff087d412e2988d4ca093411c22080fd1a89411e0808d44a06720ec4209032a08b18cc30050438fce1a8c44350418fbe223281fc375042d40f641d840b117a40ee35d88a4a0731a546b550378736288281ac1c1081a0c32819c62f0c0106460c883a105b140c61fd8e65111140be109878aa05b0fac17c472f986e21b460389b30e5e174a815c14102760e1a814c6c5176d31d64678c74a04f1c4438988dca04b0d5c43149fd850a27f2811c64510c94086320885ea03f191442f501d8196031c098815ea037102c45b88a4a033277c80bcc3710d94036250849b1719401e4a18a1ea00705143764ff981823fb609a815e9aef09046bb4fd58f7e1ef40114fd3869e3ed603a82ea9f07007c00e87da9ef312342b284d69ec70f341e7802297b722041e683cf17b53c9e440873d022e334a790c59d09f93c5624184d69d9720ec1c2838b046a0f6a752c385046a0e2a6e8cd8f071209a47354d5387d60aa46e88b7c991f20c416c4c7788360e0a5e9c1a50f7e1ef417482ed1717044c0114a078e260ab44ae49db83162e2a4e2c3ab0f5e21ba4b9c713055a26ca4b0c337061d255e1a38cac90cf0bec12b82fc8b9f233465245838bc2045c62244a59dbe2f4a100c01109f507e641f8eca83b7076c0fc8b2f0c1212947c141f983ae141c1ad81db10d607e41e988d107ea0f74100874d0b9d080610081d70a0e0d6c0ed886b03f20f4c46883f507ba160c542420183ae141c1ad81db10d607e41e988d107ea0f7410085cf8b062a32100c1d70a0e0d6c0ed886b03f20f4c46883f507ba173c0098757040229ea2e7c1d70a0e0d6c43583d311a216746cc8a1f17fa057438581170d260f6444387c9191d080619d815d08da032c11d811307b107e60eb850703f20f941fa83dd12ae0f941fa83dd0c86219a0fcc3e507ea0f740eb8507040207e43a6895683f32adc46881f8840308041f283f507ba075c28385cf12af2afc46889608b9f0f941fa83dd03ae141c2e788678eae2ab446889568b9f0f9455c832b03b60e6c1fb83f507f20f740eb82ab0a0e36645128a1f12de31a44cb8bfd17ba0b6c42a85cf12ba1c340c388d10b3a1cf43ea81110cda11a43858693110e0cec5038a808403076c1f281d70a0e219c7938abf155e1d3455b8201096e19f46cc87d5144a1d0c4b7818717b9219e0eb850711a20f941fa83dd10ce07e43a68960927f1e4c411486783ae141c46883f507ba24fc43389570eae25867ea8a8c92af3f5453d493f9faa29f2433c59d11a2162441686b58536188633e86790045175e30185711939162633e87d483b7075c28381db0c8a232c2c48c7f1d8d162646583f51e2a2a1a1ccc6ad110d076e1f283f507ba075c28381db16862afc7bc8a8d118a3f520edc3e507ea0f741ad81db07322a3c56088d10b07057419d846d0476045c1ec439987ca19fc6078ab883f32adc7ea8a8483b70f941fa83dd03b61d3458f83e507ba1f140fc8ab886db16a432842018eae2ab20fcc8c51c320a6c23587071059076e5478ac111a23f520ecc29b1051075e00a8a4c83a3040c1b3418d8c1e24d2081c1650442080200cc60f0b4e17b46a98854802b06342838ea503a2219c00a864500320c741b64029830e366a00cc39b0556400c6cc8a25143e25bc4be8bfd17ba3d2c1b383691fae22240c481270051005632281d110ce0e641cd8d99144a25bc50f8bfd12fa289c4fd8a2903f20fdc42986e300321ea43d5879703ae1ab44b98f6112ae017c00a80cf0205075e371885303f236645128a2713f6287c4be8bfd00321eac3d4896f0d26076435881d683b30fd41f289c51d8e2acc0ec8ab08033270444283f707f2076c63b890b136a273c00c86a90b52162429885830c42174a00cc3f907ee23b44ed890f05560e6c4b989c10d6a169c4ae893f0a6200642eb8fb70e2e0174472493f87ee0fe448589b50b131d542c4401980323fe20fcc88507ee214c1cd82ab0dc636645128a27143e25bc4fd897d17fa3ea45ee82db1e96062402e893f1fa61ea43cb8f610d5a07e249fc9c107ee0fe463b897312163d847f688e1139e160c7db86210d523c821ccc1d1110a0f941fa869312c2366450f8bfd0cce0e64354893f138b233c7b143999566))) (q (q (ReplayFast.packedGroup 6 0x17f290ec9b3243728c44475219847e0e0a5cac5230a36038c0758023172a003290bcccd1ea148565fe89971116221c327825b0ab627e2909ca5b05622962908c53d0a4d483e3a48a389a97182c6a5520d863634ca905c5a72413401c4365207827a1092902c665021603b2901c01d0d21480655287a5153d47fe02780eca3ab22948ea88a0a3fb3c0459651fb811201e406551f9a3ae2c7a8fbc747159d47d68f986650216150c34851f38ac614e42d051f187aa199408585470d2147be0e0830ea3db057c0868011018d47ae08983daa3d30d041c5817b0389479e21091e0a3cb1b4c8f1c7fb114147863fe88a2a3bf09c440151dd8c8213da8edc4d723b313ec27e8541097d475e56787471659475609e8bc8a3a700440f9513184de00ca791c0970c013c063a48a4c9dd720bc7804a2f8b4e3c8a1ffc3a507fd076e16781da802b073400a41d79106075a007c2cf001d144e3908512900320dc77547ff858e28ba345c7ff00622002343c687003e1a2a79ac5af1e690ffe1d683fe83b707340ed4015910600520ebc2cf03ad003e441800e8a27144c8984d538636354a50ec48914393aa641f8ea89de316f477851278e1e449a79fc3271e7d474630b8f949e4b11ec7924f3b89023cea766c5751d993bae41e8eea945f213c51751258e464492857c84f215d40d619c903498ef0b0c63b513d908a2cca32bc71d0cad3e361338f8c8e6b1cd489e503f830240fa86cc17521b1473e27d856509fd47360348056a39706a43a051c98686391270bc7151c2d471e1fa8ef4a38b025486851c390920cdc72251c1874a35fe18d8d7ea37f0b2442151bd909616e442151bb93ae0e0a8dcc69f1a9146de42682c308360c3a8dac2bb109e023c19a83129d07186474151b38c6613fa8d8c34f05d146be4e08a2510d946b630c9158a3570e544fe51a980ea0d2c1764d91874a36428d3c39b10dd46961f590eea34723347ac51a1908a22dc2f5519f86ae21928cec35510c1466e30990b8a33305d40d55197842a1e2a5fcc5c117f146560df830ea327001c03c4d3987be34e28c8c34b0c7a01d4740518f8882111c1268286a31b1fc445d918b8816228a8c4c2a905f9461e6c588889cb31a7c2d385e91cb221b2114c229045a111a113c227050d46163238c04a30700dc16d4961857625828c0c5c11bb93fa63058fe8a2ff05cc0d5517d83e607c40b981aea2f71a6466251798b8a210a8bbc1cb03d145d61d282a905b537764278ddc943b12c450e5173911604a609485ec901b26f44e08bfd144a221c406886ca2e30ea4438516f893a174a8b6c34f10c943ae13e90ea9e670c44799830ca2d7193c43685010f261e2267ac84d19e945a639784a2a2cf01ec621516582f60e2a8b1c5c7108545863f483fb11113fce2b08ff298a7330c5fe8c52a2bf067c177515d946628c44e08c370ba6456e4368cdb892a336a8acc8df10a9455e1ca886ea2ab0e9c21f5153850a111a8a8c4871085453e403878aa29b123c269514b891e135a8a4c229087d451e0758388a28b20fc41b833906211d863278761110d374e6e9858a9bc31e5c6f05143a15611028a0c489097d44fe61b8daa897b122425e513d8912439a89dc35508dd44e62d78f29217944de1fd87e9111944d606580c9008e0262899c4fd1e2a13fa898c7bd095e1e242b98492970710148988107170544c619882eaa25f0a74412512d90920d04430512b877a44a615e8382a24f1e543b550d1a1a20c4a892c2150f1d447617682e902264472891c2bd05d244861dc83bb0045447e15f871f05da0ba439e873f0226152488ec24300452f4e38d873d0e7e1ecc5e98b2d057e0b043a8800d09562b3a2afc69f110e17a42af84c8972b1c8c3bb8241172a326288dc2c922330b2c006511790da21c43d4839f11fd445641d83850716045c11a8022a227258c51a51118e3e1d02887c5c9221b171c006510b8a96045c0114fa38b6a3e8a884c2bd1f69441e4d8864f06da222c2ad8125007203e412d8905121e2ddc49988e51fd6035415b89b2a20b1a0470c8c71130f0efc44043ff87360eac1ff898711fd440e7ca86eb0dda15f407f8b92a2031b5487fc415114943f620988a2a1f71c7487cc71f001943de463829d10591b9e4388a25145631a447b88550dce110287ac88918ba42cc1278b76a1e7006c4f987b0a1e3182c02f82df137e35124d6c511135a24ca877c2a906360be2876c58513b53de627f8f7909f543ae1418b928b6311cc2d850e9822e042c1c350e78a9212f2872c6a9110d438e31e80c2a1c314ec292503f846a40fa86fc23b054543760d38bcca1b70f3470d50d98466085a86bc10b01dd37361a28dcca1ab0bac177834d0355276e34f86ea8943128424d89da8abb17bc2ae85ec9f7323247dc50d383160ab416e50d1a15a0c424acc95917b9433e45688a2a19b1aa46a450cb812e0c5a862c5af2189432613a8826a18f09d421f50c58d5217b2861c1451c95430620d88a2a17f0fbc5c950bd8d52222a85dc8ad114942e62d786950bd942de2ba8788a16b1fec36788a8a167047c090888aa163098c1514e2f867638ba857c08f0c5e31ca856c26d038942ae61b899084af22ec20888a28497095c125416b82d6058c16c424b849610fa144c71b051142a615a85ad1365429e37985530b1542963c98a20a147) (ReplayFast.packedGroup 6 0x2a4418f8a74a70b0d2c17553839462222a5b0c61715e12d465a88a8d06362afa5a8cb5116c14e06557832314f94dfe15d8ceea6fb2ca456c874716814d960249364a6f72adc1d28a68a6f30e9451047959d5a1e545935377859209b49bac20f03094dce20e9371883e00ca3cacb390f2a2cfa9b7cb290e8a2d029b6d34b11154dae13882690f154da64688828a6cf141c5505365820e03b210dc01d04354d8e2838aa896b32d6456a8afb0c222c62654c2ab19514d864218185109a07229afca4d15422ae47b38a6aa6bb031c064810d00f14d6e57385a715f14b7e426841125bd4d662e08db8a6af2f549aac33105d14d4e54c85a7152d4d461a38fb4a5870d34961534f869a0ba29a6cb4715fa1a7c58d5343a6862bca9a5cb130d3e2bd29a4cb4115f21a7c58b53479be22c7a9a2cafb0d3e2c625a6cb4d1649016e58e805b16894d0e34f8b10a6830d2c17452a9a5522bca99fc4f30a8212ea99ec22d17254cee2a58788a6730af43c587b71cde48fe890923ea66f04f409b838aa66b04dc0278098a667007c01083d887e7234491b43f187e20fcc5bb5331834a0d14178532f907a180c300857122994cb6206846ca6570f343e68880a1470af485153299a9a174c2d48aeea64f129c27c853909254c960118bd508694c8e016802f10054c862a38bd499e31674678531f8b5e1a5430985e8a63b4b4c421531b907e0bb298cc19917954c5e0d082f09317262c201425d80ea404a067c0cf04b94c5609d82c3071639cc11a8218a6270e6c8d393119f9a0da2987c08f0c5e17fc7348db308462f22986c8ff261724b406a430d811e0cec18650cf8ff2433a91ec62524794c262118032a60f023c7b9833f1dde4c160e0830c83d30a440f4527fa5ea1b5493f50cb858a06fc86553038066134496c530181160c3293fd27f25e9432e21190caa5ff0cfc97ec01301854bee4d18902a5f310141c252f784c620a25e0c57502822f0297ac0950b8a181a807c40f201d4bce4158823047a0a7a978c57910554bbe3ea8826a5db148c92952eb8ea62932974c1a514994b9e0f881ef04720a8a972c7fb11514b8e15d833323dd4b860cf82eca5bf236c45052dd8026192406352db834e44743a052d99dde170c30352d7899e17fa96ac41b1151252e3fa8293104d08860b182510442252a969c2c1057e0032836c5a71ab53f164618fc50a9608f4011810b21d20e1412f82c905421ed410c4f4d86a6119c23482970222008a66ec7ed20d9181619d8c4a886b01c417544338c261a7c30288710866418c5068a1717fa278c21a8c8088671a7c21984391b5e3202302c69f144a287c5148c6917fa278c8318c81086e1bb22ffc5ff0c09092e32182bb109e46d40478f4d1c22337463d41cf874a092c21f82d9213a073c4a5c1bb1296064a968ca251a454b3e2e4800ca59b211c31389c29cdb0efc73652cb915e39a2964d0db11013e0624f8f811a954b1e11a821aa58b0f1c41d82e9110209042a587d68f3f230c3cf52c3832e0ba2960c7a510d94afe0cf8740a57b283c5068c3717fa3f5c95e92bf0fce0e6295fc3f925772d5c95d52bd941a2ff47eb8a0f186e2d5c4458c5d0d5e4aee4859116a573067c39e4211842200ca916c1410d8a48b295bc6d911514ad61c4813901dd4ace1da83b300454ac61e083bf00454abe2848b929d7b00bc75e4b9b907a2f1c3c58b9b048614fc3ee52ad877e386a955c33f236d4aa63a28af8a20b231488252a78b722bd2635c19918d54a96522832d156145264448c5d13f108ae1169148844b08ac11252a386420acc0da902ca54303bc0118139077e08241c1529f8aea00ca94ec37f249d4a6e3f987f500654a66593874d14a90ebe11683aea1af04e486b50558b4e415483152979162394a94ace730065357e19f8d5ea5271ed43c6529184fa0954408528f8ce619bc011528d8342008a945c335094b01d42525289847e06ba943c33f1e994a1612082eea5071b3c940c6d1006549fe3698032a4fb228c8988316a4f7386c3ec5279834a311c39f8549223949de5a083eb157949d641b88391aed49ce4658c28894b3ed417684a524e308fc937c11707ad49b6121824105e13abe03883471d5d49ae37582df1ba549a691a8b66a4cf2e143c552658c6617f2931c3bf173949867b187c51c51497e304880b10a62ae45b38a8724be2bd442a8319065a0ca45268a6b0ea22d3c15d81a5159e0ba41768bd30c7a190c1c6805916562b8c589879713a1497e3a88633159d49762b7925b8b8219945fc9259821647fa92bc41d070609ac4544e73828239ca92ac3eb1119494e3c7878904d6085a928c78924a21e3248cc91912494946391924f84d2085a926c6750cee3d8c1b1524b91863f826bbc4b70e761cfc69d8d76a0e30d4c83852498e761d0c27f871f002206a2923c56b09161492922c00b0a3e0862921c095062d4906164800ca3ff04dc8ff523f81c60e2291ec4cf0bf938ae14e8e2a9297252c4a2523b884610840195239874e0a0e141843ea46f05743855235941e48ce61b8952a0d31954327812720d148c63fb88a0a45f1054916c4130065024e049800ca45704f402b522986ae3a02197c563065d378e2d3860d1bc5489e042800ca44b141c52d46fd90da3334662415b8dfa056c7378828a447011406a52219b6a33348ab521f8c5a)) (q (ReplayFast.packedGroup 6 0x2da45a4550780e20bc25b4c5bb16d154160858664aa07297c18f8a7aa92f1704a4b4db78b9236daa80c39b05560d9aa7fd2b325f153f6a36888aa9f74fec44454f9876608dc1c154f7946230dc59894f595722df453552f985864be2a42d485168953ce07183daa9e31fe414a8272a4631b3c91854ef8fee20a2a76c419082e00caa75d34b18a153a6164838b04e6539e0748032a28f0b2c8a354e5834e2e72a71d1210709538629184930f1215cca2b54dfa24a08540c285210f1609bc40354dd999e2222a62c2bd01d65312a6dc4cd0925536602385e0a9af03ac75283850cca4a3c9ed81170a7a1a425bdcb7b001953561d98e4928e152ee4eb94bb0351534e1a39324a05f1fd48174e57a6d6395a9edc66927b5534631783f2a43348640d454cf8a421fcc3c45489880e5222a66c3ab10e1532e15e85bb000e03ac03794c50cde069c9d952f5909e4bd487d54c99d4a4a3aa63c23f251d521e28e800ca40700849015481a90e1864a4054c58cca14f489094c39b1e0e241348218a983314c5c954bf847e0f6aa5ec5c10cca03ac1048205001a1344a5c54bb847e0e1aa5cc5c7296f00cc0748664a96b2afc1d28a70a967211c30354b19d8e23f205bcf63016d52be420865f1d4952b656f8587158952ae89082bd236152a6423921ea94f1c1c23554a594da348c55d54a3847609caa3ed3b3057a08cca3e54a18fe22dc2a4fc665292a3a94165938aa93b08d43c7549ba5660e1a680c8c31a012eee1df8bbaa7ab0aec9ea5499959e186c5715497909e3722a4ac2c904120e2aa47d48f167d524e36486cd006525864248960900b15d44025491857a210aa47cad70e8e2c9aa46c2bd07620d24a45c38304be119aa44c29508d5521e562861d15bd4ff69fe8a9ea8fb44841c14d49911651f46a49276a90b2a341f58abea907070413954818c362b2a5afcb5f06460c9451f547f8ace15d4414547d957633145445477852251daa3dc8451166380aa3cc3810f1d39061648e40a8cf0b24a335477837a09caa3ad3fb110d50063fc88bb280151ce54483eb157551c61048184a8df0aa454587491475361e9fd8d86a807500c52a45378a6e243a93bd277151551b655c83eb150d51ae55c8b2d28d30e9472e5467842a0e2aa32c2bd07624d42a31c4b9276502de17780b705d15186571945f8c1e2bd2a2ecb2d15c637845955375a6ea00caa2dcacf0c2a2bd2a2cd1250019515e3c4941f100d51567f48af49d7300c475c545381361192a28c23f05d5513e58f8a4d157227fc535544d85760cdc9c4884302f22802a25cab907be2a1a5b0cf6f158e2d8456d503b908a22d481d5217a42e254aa24c953199a36d2a23c871278e296c6918a92a8574f1ca158a5aa88b2cc4707c87110da383c3cb9443954a254c55e544180620712a1fcfd1111550d62b884d29d8b3b14a1a8aa2a87b2a940eb8a6ea8772a8c0eb8a6ca873013c0065437a6960c5247ec8fd155530762e08c1c9fa33f445505345a68a2d124b8c97115d950d66a48aa4a16f148485b543394ea0ca4561543185760ccc174542f8066021c81a51539572454c526542da832008aa15c3a5152550a63f888a6921b042448654278f2e40daa12c8411072070c18b4ed590823b548875421a84229f2a11c2b11519011e023800ca8430f7c557541f8f1209ac3c74315862a2a82a0eca8514d20c7c16d541ba1c6031c1a8815ea8331ff4103878aa82f039c00651a78f4a469aa0ac1a105d1504e2b78deea82308d4177540f95260fac53b540d8e4608443c54305857e066c0c282ed060a0722909c72304161e3a06ec0dd01ce484c011540b810e0032909c397001937d66fa9212a8130cd41875407861e00340e18032a0f30fd453e4a03909e180a065c0cb140641e4063540595520f945605403831e29caa00c29510514ffe3338d0ca7fb0f7c55b53c3a78621c46928e0ea7f72cb43f08b2aa7f335b455653f786920baa94fc2c31092210a841c4170586420a244c489090a171c3c7936b16e20dfc3328141253d4fd6542831f14d14fce106878ea7e3186452453b982824ee29f7c83f0e464f129f6c033253614843c64bc98d964d645e48db2a6b31b2c9ac53b3857a4eca9f5d36b041a1e2c3c78521100d4fa61bf8664a7cf04f401953e595121e5c54553e38cb21e242ba8806a7934f1c9e48d98a7c3196444f8788a7bf2a9c6cc8a70a777171c9dd53dd909a37229ddc0090a464eea684c8c31a114f6e3368022a7374f649cd886ca7b336649ebca6f1b5629b29eac33505d14f4e08a811705dd4efe01793bea7a30ccc9c453cf97aa4cc29abc2bb26ad4f364588d08a46f22f491b53cb866a4e229e4cfcd06cd4f1e1cd839514b94f1602b800ca7872a7c4a98ab6a7832f5417552f784e24bda9dfc031085d4ef62ff91ff0cc94eee9da8664a77300bc09c8def0cc94ede7b18dc2a76b042c09c80eca767448417753b19516294455e908914dd4ebe1388ef324a14eb60b581cea7572f546bec2c11af94ea69c98b32a6270aac98953a78c6a17f22d1c5a30aed4e9630a860f15894e8e9ce8aeca74314ec24284baa73f2aa45a381d714e54e7656c860d15fd4e6e551879715494e66155838f06d14e5e061830101954e569c7939394d64e460eb8aa0a71f141c555538d806210929c5c48500194e2615d82eca70f) (ReplayFast.packedGroup 6 0x58b2a1bd437162556fe1a4835326cd50deb148b3115c62c7c59687a52b7e28944e089cb143e2ff451489e3286e29ac55082ab197658465998af52696182c2d3920b0bd23efc5175437965a50dc42388650c6247daa1bcb332c2250dab1ec5c1108e0c645988b331fa254d461b8ba10c6a0d3c6fa8c23150d58ee1ab9362ac7325749685637a5a258d64bc920c84ef09dc96856319ea23d245185629ac522334b18563390ca18245d95631ac5a211c65e93670c6a467ab17ca570aaa28ea5d9c2a710662ecc1755629ac523324b16caa116622ccc9a59217157158ae1589006ac530d54b15829d2c4a58a434856258a965892b15ce511c0958a608b8e8cac4f39bc34896258a8620b2b11c3c5022a561ab10d35f18f331e4a275213a42620f43c7405380a6587a907d20f14d1587e00485c92bce1992b0ec675173a3d8c1208880ac37341c33a8f62aaf711bc9df813318f5550e54a8ac72a8655ea782cf050ba54b16b0c88c306924b144e35619917e585e9958b9cac2b2b8c6f18b30ac272cc457195bf144a287c4e58bfd2c232c4c5998af526da3fa48b3c3dd22cd50f6a1e8b40a2ef09b40e5498d9c9a081c4c69176a967094ca59560f8a961f7236dc71f0db558360d3931b24da1d02b05c8451e8a22849c691deac1318d4afc5607847208ec1775605856229e2643cd4d190e54d2065c075069e18fc0655603908e189cafc560190925132affc64518fd57f60b9800c9327264c52255f98b8257e4300544d866e3adc15d944d108643443908046a0f341e454b55fb908e18b42e08c732bf317f41299258abef15ac92c55f3909636ccaf988a4abeb4c8cac255f3a4ba477a92cd2590cc957c61558f6711ee20d2af7c8b11fc1128602f84a0abdb20f432e933b14154c46158839522ae0f7c98855eb8fa206743a055e987be4d7aaf3c56f0a4d57960d293d0abc7002c38e8dc2abc304140af55df95760c8c544538d805e4e32aeec02f001214740768664abb7042401155d99e9e25ea5efc43f0882092408d8bdeabaf2e7443e81a1286157562b9856f09260032ae9c8bd19e957468a68606ab9f22f487f55cd8cda3f52909c6652426505aae5c70318e53a3e3fd8e8ea4bb15cc92e4d43809e56a46a1550ba4064bb6291950b25d957260cf800cab8f14844ec52df909a4b7c45455c5973208d41eb55c3826604f406455c1868a065c17853c1868a4f02adfcb2d25822c7a99dc51b267556f620a8032ab770a5c23255b9909648f2adbc7f90826229aadac41f2b670034a90c5c92a4156c63e4928eab5f1c6ca6755ad825e00caad5c1a7251d56a629e8664ab4f1fc43d995a6a5170aec94555a78e364dac3c590d90e81541629095052b4155ae290956aab131ed4ac455a584d2196494955a3915a1fc43da95891141568673794ce9c6b212c71a4909872a30dc4bf915706ce1e4c484559f856226caacec7f90065095e4268256ab372bac3078afcab33196ca645597a406531296ac84d25a956565db884d2b21564e13a9544ab2300bc01887f7084a229aac7c421114556361a8846ca3cf1074773800c98cf21348f3428781ae319c1435589ab122e726ecc83d01d637648a3558b8f1620fc1c55589803a1fc441b9267046a34faac3c83b05d553c620994f0ab0b105436888a693cb171c4f25533aa662b5aac1c0890019560655a895315394a7644d929d0cc9128602e84a0aaff20cc7d2557d8cee2e12abdc5a71e2555e68f985a10ad21e22abbc20d228d55d65ce8879052e119aab9c26702f6072a789cf491e2555c6075800ca4ab1a7c92a556f957255b61948a6a85171f0c4c6828b24ce1e3c2b78806aad7276494755699626184c57a532184ba4c8425492d2a6430974990935083d306f40f45567863e34c2ab2c2150309558e086810f05d538de41d8e3725a500f601e8062aac31edca98555f835605e40ba952eaabb25b46bf5471859251c2aadc2c9071155661348384aaaf0aac4a1415b852a1fd40ad555580b23512aa9c2050705554673787f51de5553e959840708d555366ae82cb1085552e5ce86590cb655261df820d27e620fc1c44443871e4e64221814901ad551e06693988fff213c19c91950ffe0032aa2c38f065210faaa1cac70d3e2b2a8cac2c52329550616184052a7f4acca8c551baa76546aa9ec7ad10d9547e3dc951eaa771ebc1ce886ea81b2ab430d8aae84171c8ca67820b00654bb6005872125d9082e3fa940c832b06541058244aa730d440ae846eaa6f1c8429189d8aa6b2a844a98ab8aa672a544a98aacaa63146c89254d7822a008a915c2cb29ae48ac019552fa47e146c3c7523f857a48fc011552d907a19749f9551f87720a6410681a1048926de4db951eaa5708345ce5529806603a4a6455278b8203ac16594d718820e2ca92c6cd042600ca773c72305923b9aa91d1251c82146c95955218596535a85fc3ed217d547e5bb858b028e1bbaa6dc7210a46536a717c84f1c5d547615e91212a31546e64a8f60aa330e141c180e32a2d501e19882bb109e133c266900f0ffe501a4f2c72113c92e0e5ea82bb080a2e0c1c19517841a008a8aaca0f186e45c213fc27f22a946661199198a17f45c485f5515a08e21c2a89c8d12a230574678550f855226caa86cc371a492ed65da8d2aaa1719940858fd496d318f45b455098c12))))) (q (q (q (ReplayFast.packedGroup 6 0xd5c10d8aa0978719d43e28f2694772a1451d874f14f5086e53593472aae25aca274053a462568c3328f990cea19dc029852718e2002c24893b71a7d05f65e1821b108e17040be862d1ade30d442f88650c02232c18c807b194a0cdc6a9871b2bf638dc4214d5396664fec5508e25146625e42aa8a86994b086c5d0821b0b82211c0be862d0c0201ec5e1885f1196219461a8d6f194a1c6c4218051059a05dcae6873c994b37d41ab8b33273e50f4a1d8ca50f2e2a4c52d8d5314ed32969fd8ab91c4a29ac9108a332c6a4f920bec21b194a05f41a4835326ce211c45b885f2162211c6d995f31e8a47943fe94b282fb05f41a78ca482fb329410d884702fa472442e95f8a393332410d50b1908e36cc7a292310ff252ca0bec21b0b82211c5e1863110be18042fe84cf099a4ffc46b925923921c6c4218051001a05dc0be873f0e7a13b43df877711520f7485881ed16622cb4a9a90ab26bd47266a18def0a4e43ec8e453ff8436211c318885f194a22ccb1d8ca504361704423860100f62e841ab938f244a141c5498ddb14ed4a4688f81a503e607bc14881ca994b32ec10dc21b20be32928e4c53f0e7532965988af51786086c65293ff15c60d24a1b92911092472496d95bf16254b6e15d87df27f61c6caa38e750b8e4c9425d92daab7f219430485a71a7a45745198a310e1a27044ae8c371aae58ca948caa1286e2f0c57185a716262a1c94882b119ae1c347944d35834a50c22d9c5b31a69551e38d8dc8a23f067c88f5437843632941a48c2f16654ffe5e1821b194a0d245f688372c461f543488ec78a8e1cea652cb3114d6086c7638ca5119e22dc2e7884923920cf4432860916662a845898b2d26962b3c2c38d829d8f086c82f8ec6a43f19046854ec797861c9c90f8ec6a523182c2d3869f22ba0c52914c64724513b1e6fa8ec6a43f086c8cec845116e4672763caa115c62c4c57a8b33150e1a7c79e8cd692132334838829d09e620b2221c6472345086e10d8b30887b19149ff421b887a4f1c5508ab9178610f4948821b2076551c38d844316663b1c5438b2d149a0ac48d58991131e24245fe8dbe88871c6c1a6844324f2190441d8c04a077232c660c6451981086e422903b116a22846248271243e086c2125291887a4a449e3c8490c8a3672948d291286e10f45e195bf15422ae49e3871b1bea29ac5998a8703ae0c6c67e92d10c8a0d5c03d896f1afe0b6c0c380590e7a03140ac8fd4abc719148cf55bf95422ae494894372a8f2ccc5958b2d27f61e5c9105437a52210f45e18845116a218442f8641243e0d04685521f916a211442f864120762284138960b0e36573439d873d2742487a948c43d1786232c784929083bb1c6c3d9873b0e7a4e840ee529199964a429ffc35710d14a466d388371e06393c99a88cb0c8a21a41ab8013018605640a987d501da1cec0048d0e9e0720e441b866527b64e843e4873a9b4f232c80f4ccb919619042ce885f0e1620dc0ac93db179a1f5411c882c887b10f459844438e364ffa21ecbc30c962a845718b1315722bd430585a72c5a321ca9a8845092a28945148a2b1382278c47b8d4500b2578c5679437165a35b42c3869d0d4210f41a7960d08860aecadf82eb25c220f438d83d70212332a221ca87056246ac4ae8a4d0e1a2d8a21ecb1315722bd430595351452278c3798a251382351402c8a2b11ee287c4be8a2713f6321c24a85a7154229ac1558ff12bd20d0caa3873b1b4e1e4c21b843d2792110c9488f02aa8f20f441f871d0e3e0034043831100ae0f74aa355e9954229ac1558b13157254d45128af50b4e182c543895d063657a2a1bcae3162654d450f962d108a2bd42d3860b15422f0c459943710c229acaab83192bd31c346d355e3aa6a28ac47b962d108a0b845968ddf15722a8472291c906ae57a454355bfa7ba17242e395c9179550de42288b3138d4ffe0d29279188e2f2c42087bf25d94e2e9d0926fa83e487e86c878ea3af235c7534ddf869e39126d3c9591b4e377ca234ccb8cca480c29e869124de1f6408a82eb107e0b049c5873a977f0d5c72242e18c8e379210dc8b31e8a21144308bbf0fee1fe46658d4703920b8441e88410b92171c006819f179a086c0c242e182724ee4332853d0a4e1c7442182e10e7d3e66332853d0a4e587caf14bc397862cc27acc8cb0c8250dc4344d6f8b82211c3168601243e22d48ea4cfd856258da5e1cb1f178633f46b791d7119e19047ac4d6f963e2a8467e91d719fa2f0c3208b2d15723e643d29157145623dc3208a87235629341ab801110d21c1638293fe99fb2f0c6b78b1f0c8a0d5c67e94379196167467880b927ff13fc27e848327fd3a56416882b0f7220226b7cbc311963a52617c845185d2f0e5988d6f069e2c7ca1b884510ca2f0c31a864715c62cb457a8de3159d35be5e18d6f06322a845968b1f14d6284c1ab8a4c9adf50dc42295bf2c1221146b756298c8e2b3aadfcbc3286e21145968b1f15ea58547228ace978750dc42288b31e8a48c49178b31286e22cc4228861069e50dc4598f45108a48c45df87f91bca52cc43087df19964d1c5e193c2a96717043188033027204f4a59866497870d0c5128df5084a2f0c4ae81390a0216943324bc3944a289c4ae89f12b7e169c5798bc315ed56fe5708bc315c950dea1b95bf2c7a) (q (ReplayFast.packedGroup 6 0x272c4ae89e31c2635142d882b9056e0b7c6ff5305806621142109608a3a309bc4514ffda5c658020b7c16f165d33969e695ae98170cfc9824a2fab4a433a0b7d5d702de2a8482f866b0d761a4c5998ab9242e2cc21f1c03305c3232c2ce8ce482df575c349864b05c220bc4188b1315c62bd4550860b145e383455c838f07c62ccc7e88f5121e228cc51889cb12fe3fa42f4836906ce11f4609897b02de32c21f1c84511560f8c5968dfb15923ff45264a2f95ea2b8c589860b154220bc34982cf166228bc8ce93671b063664af58a25159e27044e58e1309b617a2517cb311626182c550882f1572348c5128d83181627044e585e90aa228ba706cd0924964d1a605c82f059e182ca238d83144a27044e58eeb0bd114164158e0d10490f8e45988450e1a354c9a387f10f6a4f8445142e1abae1a4c5898ae315ea2a8430585a705560b841f18b331e9225744af89df14622894605954923a2141459851d1a49634146adcb2b23722cb21f1c6cf0da200cc17088b72c162cb457a8ae3154258ccb1b8b311a122c7a170caf515c6169c550869315720b84b188b3285c32bd436886cf0066091c4228aa115722b8c2d38b130d264d0c59882e111562cb45648dfb159e293419390f10556169c30595571ab657c44ee896b098e0f8c8e88f4b172558de3a48a4d0e8e58d67538ace85c32cc44228d532bd20b8470251e188264782b19c5a7268558368968506ac1721142099609916657ee3fc88a2abd7191c0088eed0dbe04fc09a8e4697d30c6c6bf82db03162fa2839c71b0f664daa6a9c8bf1aa641cc5e155e9917e37ea166c00900160b322a2c5450b41575e0298b2eab9f0a5c0d191d2ab6f08fc3a155af9a0a2d3aacaca311b6955ee25a8022aaf3190c2ce8e86aaeb0f8c9cc5551a79a2d3aaa4c05f0ba9441e2d4910692031fb4480511796ae445a99fc613267d506e008941a9f03182c7c053c9859e4f22950c0072541471600391c4aa871b8c0074fc582823f1243fc87f1d453abe1e28eaeaa0b1f0caa453ef8e424fbaa6dc5a90ca9479642591e4a4870b1c92154d5918a4cac70c41b38ac206ca2afc6130abd4ede95893b69a93220c6a4522b81d648aaa0dc63d28350c1641b83049f03169c7c053c985564f22950d2a101e549f6426927c97a706945e941db9106076a652c66b19491c163818704a38b0b1c8e2548b880e522aa61c2bd29854ef616494d4a62b17049de4b9b842a2e6a7e2c02d262921fe43f8fc4972b1dfc5ca4eaf803a3aba876c60b21d9374615e8dd0802b0b3c00a415b8dfe056aa59c6cf2a0952c64569594a91b101ca464b7ba21e2deaa3ec02128f94e9e42393a6a7df20f49f7537585924dd2125c33504954bfe97f80c4a4b71b2c92d520d8552483271bc8411c6d50ee00e9550a3cf1ff48f354378d8e573a9ffc5c729b54b0e15f92c2a4ff212c93f52d990964b62981c84b26054cbe41b932ea47b16e491e50cb909a432a987c6c1261d49ee2a5927aa50f213c94351cd8b7e4732921c84f248547762ce91dc9da31c8c76853e586b652c29c5c8bb2b6d4dfe38f95ea96a30b3c5a84ed5907a3b529afc33126fd4b8615f92e0a48b00c492250e1890a4382885c24322154d0e15590071b31474e1a891d2a67f0f8c0a38c64a443017c8275213909a46540df842125cd47263508503828e1bb20bec8ad2b2a213491d90ba816f1eccad7405382fa19ac0be80b70a06014c8fc8f998e361eec39d8f13a7161cf2029c0b702fa014c926834f0c8e21945ce887d10f220ecac382e900ce08cc0cd8b8f0019014e029817d016e140c14593949adf1c6c3dd898da9ca1cf2145c3570c8e219441b828b0f761cf41eac1a317390a2e1ab864710ca212441b80111d4e492c33a8677173a21f443c828b032a55e44c684ff07aa1e3a5fdd347136508861108ebe90f721ec73b8f62816f05f405b88c30a06014c5ce887d10f235bc1a78f9919763c4c0d38bfb0e793c4e7898aa09f330d3c43e8b9d1092575c15d886505d20bac0cd809f21a13c4e59993fb268e38945198ae315ea2a1c2d382b112b935be05b817d10f22e7433a88c10a06014c7cc8d6f109205f405b88c100a6140c9a38ba106862194304864714d62ccc9fd8ae32a862bd42d38aa105563c4c782849f268535be0be8b9d016e21e433a88c11186140c0298d6f1f334e541ab81a30e7a1d0c41b871d1c8a12ea6b7d36706ae32ec5998aa127f64d1c6fa8e25146625747cc8ae2816f014c281817d0cd602dc4248c4910c20d049ca40b782fa19d433b8b9d016e341c61f823f1e4e1d0c41b871d10be191c68740b782fa19d428180531ade0d3c4e3961d10d220ec05b4d6f9ade37d49a3936706ae21844238ae316664fec5508e25146625747ccc5a715e935be9d48b9d1a0208f41208675181e0d4caba957b03d5140e0be866b0a05354e45f8d070f8a2f0c38e8b9d047e08ec3a1933f1059140e0be9619117e014c65285031541329633a8677173a31c444087818476086a281cea70a0d086e4168e890b3d014e0be88ab1e1205f442288ab10be014c4308de71e8a09c410d924b084a19d433b8b9d27760d8c5c2823524261e0479383570a05086e0be88451156014c43083552c15014e0be88ab1e1205f468296192b46211445588611bce3d1413884250272014c41e85a51786) (ReplayFast.packedGroup 6 0x336c3d9902f0e7a067c0d385472a3a44840118489085a39cc00685c900d648aaa95c1b910a610ac15e952b2c7a20e4b25964f869e448ab25c71b0f7a146ca0f945727c6144c33280eb28b159261a69278a2470af4890912305d6069c0388022ac7b443c65b552b8e360af40cf821529be1efc94ec7bd247d495638d833710923cac8b1911f001943ae46b89c6a12f0af41de94e5236106e60dc8af49aa72e7410693f327d61276330838685173ecc5b041b98516214c2158ae30b4e2c4c55c8a6b0c1606e442288e316620e9434e8b2b10e2289451489c112de278c7f891c9136e2cb424e87df0fca1f8c5bb8d53150e0aa46bf895d1f6e059c4704d539f664b5456786931ad51276429842b05162b8c53581b911c62cc45898ab9074a21c451289c11c2612544b785a7093a425c543469d8e36423432e841f00661b3c3fd95c70a4222843c88bc7221e4a7224ec80b157229ac4718b31074a2c4c422860b0b4e106c32e8b2b28ba51a43cb8a27145227444fd89e300be3ecc56791c91ada161c24e869d21d6204232ed08d216a367401941b99626182c55c85a710a610ac59981b90cba2cc46918a1f17fa314c640825b2c9119763ef8d5327f611ce38d87bb2a561e2a0dccb33162606e4b1e8b3083732ccc6a98b2d03722a1c7d3964b05861a2c38d87bb196e458c795865d28b106e634f90f10c16169c92a83eb05520c6c5198a35146e27044b789791396278c47b908121de0bec2f490ed213a01f4481964f037223942398e12ac9f3b8c375564b8d3e182c3938a871f4e0b0cb258b2b237228cc51a89c11396278c8768e131fe235ac79e85b12c9b0ab4785564b8e361eec65b878b042a443ab24c69f0c16348c5128a1f145227044e58bfd13c63fc47f48cc5239237aab23cea504314926924873b0e8608fc119937f0e3a451c00656459d4e2b62b21c011040213fc2b28d190b41425e1548d7f030e425c39f5641810e43ea931c0e3071547de3688d07883e2292471c8ab10ef498c683428b963e2bd457188e323ee21dcb208f010e8e2c4c5998acf2c8628cc8dc828b1655590e567869f0c16169c4e58fe90bd201ec261801106ae191c8ec800926b959064718b2ca3ef2c7c43b88e323ed58fe6ae8f2aa3ef2cb478091f711563a9ab0ad263110121de53588e310ee5852b1ecd23199a34f243bc877166158ee0199639883e367243bc877163d58deb0b9631a6e63674019908dac620b2c075908c9b3b03a4a3395b490ef238c571884515ea2c4c55c8b2d0c160e943d28877144a27044b78e131a8a127c2508acf1afe191c6ce8a86ab6b00b436895b52c67148ca5c56318ffa084c8f387212c5b148c3c856178d9e42d429087fb178e443c33292032c1e0dfc3c6561591ae2c7c57a8b2d2c2a2b3c7538f00ac27480cb0748e390a610ac4719609917e4a0633a8677256231c444051e98a421fcc8b18bc70019281e42482c3062247a418b48e394d62cc457a8ae325022ccc58f85a710162c4c55c860b1a46289450f89c1140e2ff46298e131fe2320424f83ed11c55806445888707ba1f7c77355bf855258e28b1c72122c551ee25082d8a503214c21589b7908a51ec4599231250256fa471c69f0c16169c6918a25145227044f18f1b1c26238c4db55fbaa1a28c2af8c02d01d2199429e8e9b24061a441c48115245657c4293800b043157c629182150019575e56d8adf155e2bac53e8aed198e333469155bf916651ec9b88f44ab3f417cacf8aa0ab4b1904432559f9572567c3358b30ab3f014c35d8b330d26485a215c42b165d3cbe1588f2ea2b7301c61b915b1c2548be45d930524624a0c91795faa60b22ec4529231245d26363e2898ca5b706948e1d11f1e3b07cc0f7826103953836456961699b71c6c78e4c8782920182215c16f00a61a4c2158c870e1a20bc4188e0d14d60d245898ae315ea2cc43058c2f16663d6c6038c370e5e384c4368cdb163d3d6e4e48a311fd20c548b3888a990f014c3498b1315c62bd45508a6b0b4e3bfc5988c8716663d6c2e791c32c253d6e5508a871eb60c52643caf5108a1b3c36888b70066321cb058413150e2cb445182b10ffa482c962c7971655470e8e1884906924b6cadf51d1869230ba77fcd0924964b12643c8b7108a10444b091d1006510ae029869302de192cacf882f16262b8c57a8aa1157229ac3058c87165a3bfc75c8b3308563d445198a31146a28dc4bc89cb12fe278c47b8fe90bd243b416f807b08fa310c543807d260a2c7cad28a4d254627f4472839112054c16389902711ca23fc498839112f6389a77fca6b0d261b3c3688033048e575c589860b15722cc4a9a8a25145227044e589e31a8a24d416f91c90dd600dc2bf8efe990f2bd45718b130c162ae455080530d26202cb0c8b312c5a254c42286cf0da222cc9828c87144a28a45158d47150e27044e589e311ee29341ef85e90dd60c8413f84dd209649ae2a8926aabaf22ac926961b268d567e029869302de2c4c5718af515422ae453585a72bae3ae4599842b1ea228cc51889cb1fd201ec621959f150d575e5718b1315722a840298693108a2bd45358dff166222ac4e355af9466272c7f455a5869a014c75c81a5223e072c0f590df05460ba411e883f188d4f8621092e29aaf301c61b89b31aae2eca6ffc60b0b4e254c5128a291382))) (q (q (ReplayFast.packedGroup 6 0x28cc710886d10e21bb469e8c81075e42cc12d83fe83bb06e4429842b03ba3a841d8819f034e1a745f688cd106e523424494c324aa03ac3e3873b095e0032244c19f016e336c3d98489001a55dc019469d837207741a48c2f03723424429842b03ba3a840d3952b057a459ca69430f8d3e222c5cf8d4483bb06e48ce81b9061e34240ee8ae31626169c2e787270c162cc45358b3316564d2c54382a91e7a34f470f87eb0fda24044878a25138225747db8ff12001077638d80b719b61ecc34e844303b91a76466829d12123e1c416430f8372467418781b91a1254aa187c1b91a12214c215869d15c606e4429842b22ce4acc684830f0e361c9c5898a6b165a2ccc5438b3126960aa479e960126da0d541ee951910760b2c722800d159e43ac6b687932031459e8b3910f2c9548fe1aa8e44a2cf1ef4a98510d8cca038c34850eb8a46368c75d8788861f1c6c424840505860cf48b18f2b061e00347249523076a3f524e8d5b5006506e60dc8af492c306949a74489895e1224a8e41b995c62744429842b136e44340dc89d12c3225848b381b913a258644b085a7221a4d1c19b8b1316662cc430590eaa30b21144598d46a2cf2ae458f8b3316562a1c598934b0f3a1bf2875cd57139228c47f49167190127464e8910d1e632cb4500cf01163d27465718b1310a610ac0dc8961221a27445008b1f0c16169c4228b3128ba127c8c28ace98930ad44724a01857a0ef4455961d236127464b0910d037228044e88853085606e415e83bd173a066c8d849d192c244340dc89d114031e5458988d718922cc44368a1f17fa2ccc34f94fc93a325848868853085606e415e83bd13a246c48cc912b07ba43ac7988b13069e28025d3c69f174d43ae5708ae70e92290a798c60b16222c5c3a48a4893a3214c21589d10371280650080591e623ff634f8b329e6335144de8bfd17cf2ccc5d3d3fb111927461de82bd2cb64d3a4b0c853085606e44e88ba7136e25825d3c2bd0e460854a6f93390fe600cc07483892ac244824b0c1b910a610ac15e8ba7106e59545d68eb913a2214c21581b9057a44345d38837107a2584a26965517ce4a6c5d680eb085a00cc75283850ace442c621c29f104d2f9e075883d2abd2eb6075883d1bb259943324961974e20f441b81b913a2214c21582bd2a3e595407589611d72084c332851b247d2586429842b03720af488689d12c322e9c41b89612caa03ac1a688650c1220f45d6842d2a420e14349838d2bd62f9cb2f8f1c97cf20f438682e700ae01ec2d389351392355c5984bad90a610ac0dc82bd174e20dcb2a80eb107a2eb24b0c721107a20dc429842b001a258420b8ffc92c33cc494d834d0e420af4019852112c24d3c98d910b008e1e341b88c4292c33cc401980eb107a1484332856725360d3439082bd12c2451c175877d008e209c0ef8be692c33cc401980eb0a4219942b3929b22164fb4413837103be2582798c4190122310a5d3c1b913a2214c21582bd2cae537ca67924d10a610ac0dc89d129be0af4b2b9619221a5954006852321d600bc90194b903560a7c3498e7327a644842a389e50986589c42c8a0100b22b8c79885a7174d4936429842b03722744a6f82bd2cae4934a67c5c901d62eb4a6755eb95be2abc5768a7d15d6362c66354cf81d610b401983852216533aabbc0eb0b92557e15e8bad80ce2eb2926c853085606e44e894df057a595c926800ca9c30e346c554df8fea084c99c524d8a4606e44e8885308560af4875802f297239cc890854713ca57ac26a50eb806610b4ad0801f2a3927464e888450372214c215910d2c6e22ac92649d190a610ac0dc89d1106e1c8439190eb28af0ef45ce9577001927468868853085606e415e9457042a538446b955f29be06144e88c49039209b41378c9893a32b8c3c9885308560af49a7834d071a0bb402c8b1313a22cc2aafc853085606e4886945729c2065c0cd960f2abd538610a82bd077a44ac961838901c62e148d893eb2abd515e429842b03720af4b2e9663236244841dc851b29c200342e480eb2c1e199485b9456acc7214c21582bd2cc606ac8cc8241047e4fac1c1566390a610ac15e834d03425384006960f2a5e598c85b86df28ae39ccb32c51b2241598e07585c9057a548433283710a365986a6b82eaacbf019c0548056a9c3583c9f1c5c70a465384a0f93e323e1597615e83bd23620af4b2d81ab04824fac736565b83422e72b2bc8491e5659568b1800caca31f1c714510dacaa59448868ae2aca306e487d834f00ce4c6a886d6550e3e20f4429842b03724434b28909721f6595c58956598e3a0032b2bc60b034e214c21582bd01d65314a618693071a0b9c02b807b126a272461b887116615956429842b0372443442282bd1086443c0cf9654aca7007cb2956558e7a1cfc2a494aaaca700743ec5651a12e1a76422869cac831c6c15e819f2ac9437600e90dca4ab448401180e3298544365718b3324aa214c21581b92c9e1f1c1a7910d212e3b1c386883710ca182458985a7150e2ae45988cc71aae28c2886c85308560cdc88f910d0e3a212415e9651034a59048685651866e447c9e5963d80ce0032886c849253e3cac8865255a4aa214c21581b9212e54ae5988b3316264fec5968d3d146244fc595525590a610ac0dc9097057a1c6c92a952b016e) (ReplayFast.packedGroup 6 0x43ec6b388411b3b3a949ed4d678c8a467c3328843237e4e8415e8f8a940f00bc016880701d21c6c33693db1faa08349f5958a91c703a401684190116281a0dcc1b90b82211c7a386cb00a6238c31893590c02133c26691d5115622cc8fa89d100661074a90800d237e47c443280a709fd238e0dc88471e8e1b2c029901b11c622cc858885e9847102c45249d1805e2ebc20f8d9d2645238e8fc81b91e8e1b2c02988470b82238c8df92031ace3f04611936313a1308e0dc8f470d96014c47192031f8246bc10c924d21f6308c74d9146a6c7170465b90b506fa31027e0c8e30d9610748469521235e43ec9264d879b0e21b27a3c1b91e8e41742e74f478372173c7e08d0b119a3d1a926c5c1108e46fc42182bd03521cf28d7c54b0fb14176423923e9c9b00448e981f11c9a05cc94483829f83173c82e81b89ebf072c0f84e23852632960e081f08b9f06e465e85ce947754d459845cf837228ec02986930b9e3d7c71188bf18523292711cd0926c64e3c2839225235e28f453b90891c4528ee51d81b90c62211c432834f27da28ec2e781b92c12359c92694b916622ccc7e0869329fa28c461b93949f8318c442388652c1217048f886010bfa029c26784cd1f821664293910ca973582431888470b82513436486cd297246fc006871d299f12ac7c551bf8e3e46faa5cc2cb01d600cca46ce9b28af55641c4544d8c0217f404484cd21f646fc006524d837228ec31888470b9e58242e0924d1e0e513434986c90d9a52340068b3328ae2cc2a46c7210a46524c3fa9090a8af549c01983dd0426222ca709146a89b17048f8860127fe560a9f6cba103714e9e416882304ca0a7a8cec48f274d308e38f919d21f528ee0dc8cbd16662ae42e7960903722e845988a3b0d264fb4a7e4a3b9ace173cb0481b917422cc431a88470b8217f4300920304a6022433280e30046152c2a3944d1476308c535544da1f61cea9f6ca31186e4f8e6918a6aa74f17049d34c2385520e941f5831b18464ede61b8870a72b52946929395156d3c1e1648f06835f06bc78e539590da348ca52879d14d14d3e45f912ca673006c4cf84a2a49b211c66d8cb70956446a925c7d50e75492627e84fb0a8216822e7c5cf2492359c0dc88471bbe4e52924cd671a1548461a692da97532c445d48b16a3df2abc5f38a60a35f141c5494f5f9ebe06e28cec1b90b82565a8c2c219070d173e0dc86350b9d318e90886648b9f173c46b8c63037143ae0bf83169d3f0b0c20b91ee8b9f173c6b38f309a630c6c1908a3897cf0c6c69845cf8b9e06e45f38e9f0c6a06e284bc677173a343c61f81a30e853a7e423871d0e3e00340758e9f0d921b340198089265e2b245ce887d040a451a74fc5c10bfa18046a1856b0cc92f9e57181b90c6a06e46b390970b82211c42182c905963a7c3648677187e19d42d0800d17ce12ac9244be79ace004c0dc85c1108e210c16582c9212e377474f94930d260a9c2e786750cee2e749db865b00f23fb4102838710ca030c1ee831900f62c4c5f38a33146a25e44f182fb151635b453d4e9f908e170400685fd09063e2a4dbc677173a30fc0d1873c8b9f06e442385c10b9e0af475b8cb71086458ca2b800d2a4e03ac5d68c410d9a53b4019908f0426451c89083b90a36583c3c645cf837226dc43585cf0e421c8c006952701d63104a768b331d3e3a6c6ec4e9f81d6310434986cd203200cc1c68213228d173e2e789b710d606e44238e9f21d600342e091be9d3f0b2c74f50eb8b9e26dc435961327c53a7ea9380eb18823a7c0758c410b8257c474d96131cae00ca80ccd8b29f93ede13281f09dff090c1ed4e9f8d9a00cc109936b228e090cb074e6590da287c6d7cbfd29f9337e0478cde936f06e44db8b3097430b0c5d083431eea1b24a7649b7936e354c41f8daf01d621f462083892a4a37626d7c7230e4200324dbcd53108e170442189b72235359e68481b89aa755f4b0a4d0986ae32ea4dbc8792a96368a2e7c5cf11ae33240dc469d908e37ea2e7d1670e361eec9588d52893b12749f941b983722bd21aec4af0e750c3e6b3888883bb2c1c43841b98372214c21581dd0d3a0d7415e8ea107620c3c205918523320e0a187c35d03720d24429842b057a0ec417580590d3a23345718b1316664d2c3058d45061e301c1ee89df200611a2244ce9f23310d7634e8853085626dc0ee81b90d3a3414218885308560d6c2e7934715c62c4c5358b1f16662cac598879d24160a9c1548a871f4e12241aa840506b9122630585a71fd212244e48c071e35173e0ee81b90d3a3414405875d0b9e2b8c5898a6b163e2ccc5988a870b4e182c154872f12ee27244ef8a311fd23efc69e8e6319020bd4680ce6513f1173e2e781b88d3b1a740dc834910a610ac15e83b105d601640ee8eff174f2b8c589860b163e2cb459887a5235e351234ec1b9233a1a725cfcf4d10fd1a7634e952b16262b8c0dc8853085634045ce823d0d3a2ccc1aa860b11860edc233846f07ba051434f8daf174d1a760ee81b910a610ac925869d108a58da34ec1dd0372492c5898ae31662214c215869d0b4e182c5358b1f165a2a1c15487a50e5e21b44e489df146228944e0961092130aa479e469d962610c41ad82f310921014161833d189654fc03d852916661226305869f1fd227244e58c3713c2)) (q (ReplayFast.packedGroup 6 0x19043ec82a509422ccc320834d10d2230415e8c05106e59243ca946d199e53ea250c1b90cd25472152c641069a21a44608b30831f13040dc82a507ba4e7438286ff031e19ac331418f83721304152939d0dfe1c145cb8a8715c62cc45998af50b4e325c2508ddb14d62ae45be83a5144a25bc6bf8b1f031e29326edc79326d61c3477f8ab90f4a56fc53744a1966610b401780e9027a201c9ed820d1e5221b45358ab9144a0aa46ed8d31074a27044b7906f05b217946a684a1163d3ca63c9878b0e1a20fc9f78eff0712016455c87a5071a406c5374705854a0f740dc866b16622ccc742871b2b9a1c12742d4fb1462368e61b91668e13515c8a392408e0b4fac9ed46ff8c8200441ab95c3085a00c4382466396661e549fd8b31111228c461b886f15720e949078a6e8b230aa479442a5854a00b4018939d0dfe13040dc866315c62a1c3828b31166651b457a85a7192e1a4c3848590992f2cc4a3694fd27622c7c3d28ccd17372ae41d28a6a8e13084ca9087091c820e0c006883f0a46368c3c887930fbe5372384d521042619a49ed910b173652bc5c791ba8e0b1904008843d06ae44cc38491348cc719ac0dc42a5a73a1bfc26081b90cd62b8c543870503922cc4599946d15ea169c1528591a68e53ec51993b112ba0aa490742a5854a325c01986b92a4216441648e41042a1c8c92681848b23164435c800d035a132c3908e850cc64f6c3ef820d048a22243c98cce8e0b06e40088705087946ee783800ca2cf29aca358b2a9b3b378c5bd4c978d7a3f023ecc849192d1bfe0dc866b09821bfc3ec9167059603ac6ce5167a1f6459c164820f07060e2c92680e326c5326e1658c9aa2cf3e2c6f1c4ab00191f667d9866b237607246f1803315921ae441b883b2a421f6433591670066546435c85210cc6442ca9094589bc73ecc0e488c1237600cc35c95210fb214843368d5327b51f6687d9263291e378c25584b50e721f640064de38e7e3e2c4eb8de2a91f1cec39e84ab13ae446c1c15263a4c61cfc39d9653297d498e25584b522360034926873d0fb351c43ec524d93ae498ca5f51bb8d7a03a4a9090fb27b652bca4f8eac8dff3ecc0dc8641002210f41ab88c121be00b489a86ff2a4202649ae50dfa5ce072c0cc8e4921be07ca260c1b90982567a8d7c59510560a6c9ed50b183ea09ca260c4c120be06e26f1c2c9070513062608de31c0933364458ccd10dd3c0e41d88370426326277fcaf3156e29a42d395be9d970a7c118823b070531fe11b8eff07112dfe131882a8983378c0dc8c7f0d7a1ae45bf84c111961914660885f00663b2c84782630dee20aa765c83b106e441476580e3179a52fc8dd4ecb8cda3b2a6f1c1b91bb2130263fc1b9098231fc5bf8de30026441446586451982217c41b883b1e06038c99a8e4f179a030ca5f89d70706423c21682630e0e20aa6f1c1b91bb3232c21e4c7f8372232c017802d01d23c0c42f8c7f101219b438087d5104531fe66d8f471a1d2dfe26081b9119657fa260c1b90982567a59dc71b17aa0f0c28d87bd24a51bd6146954e898306e482f81b909821af435c86930cb619ac9ed86f50066523c5998b3b20322dfc1c682bd28ad2cee16194ed1d491bd60dc866b27b6130437c866d0cb21bd463f8b3b1aa71c6c1068fd50f1d2dfea7e8a31186e29ac55c8b1f16fe2cb25cbc8c11aa52e568cf8d0a898306e482f84c093cb3ab45cb873a91c70d540ae8645018913060dc866b11c6130442489e5150e523c8d7883b106e19a49ed820d1736423c21693eb21622e545054b9b907620dca8c9115221619843c749e5837219ac47184c1106e20ec42489e5167706e433493db17362cec5994b9b834e52aa59dd24d28da53ea4f2c1b913ca10b4ae6936a93cb459c0dc95212a325474331800d28ce038c7ea94bf0e79198e29193db22164fca260c8e3037219ac59d948f273a2a1c8d78a87291e130441e88410b8e1724006821513ca423c21687911736198ca2b49e58b92171ca338ee71c82198c3ef838d28b21e4c599886f143e2ff4a3688888983523c78384c1059603aca90884307ba37645d6838d1bc6016402b807b10e228944bc8a6b17ce2ae2260c00d0e42148c33484c114162794aea84d4a7db22245188c3729e94e769e381b8a3ab0b0c8b18f07001a03aca9086650a4253b259dcb3b07ba06e4334866b23aa593c92694fb166549365188c37157237869f18b30967706e49ed91d50cd65484a5791bf249a003438e8843057a342c0d18ead0e7a12543c993ed15da25c49ce8b41167637845a353eda8da4feca7b8888a6c73bfc39e524da37e596494f51d5837219ac38d866d27b63f54a9693f327d646fc29195b2940f42cc22048e3837219ac07488e3140e20dc41c883b0cca19a49ed911527423ab4543948f216246be3ca91aea1634fac106910b07113ab639f82410e75281e0dc866b11c6281c543948f21623ab48d7d37d10da287c5fe8cd195724fec66850b1837219ac7a38a07291e238c543802f005a201caf693db1e0e083400691472456019c1c680591bc72b8c8588ab1155a2af46f18ab6a16329ac80dc2a9063607727e0cf4701d25484a33800c9e8f00b401796329acf069c1774a07805e06e43228153140e467c0098d672b8604f41a780c3022a01e43348da89acf06e4074866b2a42) (ReplayFast.packedGroup 6 0x2cbc6b386bb0d9e1b44a228d67140a1aec367866f0b3e4a3c10e86730ce21b2c5ac86932506091c3fc828f273a1414413889b22161f5411b824104e6160442a8f17063207049fa807505e14e7635d86cf0ff210749ce54df909a2ee2a22d4450065513e58f874b159d51163fc88bb052a14129e8cb5310aa4e565078c37272a2cc29cdc2c90066083c9b983829acf281436586bb16b21b3c26a86d1291e4a3c33786710cb2195c59794df289e4f4441b883b109a2a1ca178ead0bbe2dd45ea8d6696eb29ac9cd831f16e950be55c944516cd4f4659785bb29c2177c9e8942f0db62f540d394e99afa0032a17cb5914d64e6c5128c6910aa342c18f8a87177250ba9e8cb2f16b22ae4a228b6710aa2a1c685832903464f4453554e1965e2d642dd94e129d256ac36d94f3a7560032a74cb5914d64e6c5128c6910aa342c18f8ead150e1c7ca17d42f0019538655c944510aa342c18c8ead034620fc3a1911d2ad951165078c372889537e32d928f0d9e537c9b99494a9bf1b2c36784d5291e196432b86d124c600caa5ec34b24f149a655c9269166152e6595942794d62cc418f9426a95729ac1cd8b30a9531084605549f8ea22b3aa47ca05169d51ae0738c62959b1d4456653f5a7ea2152a2cc74716494fd6a81874b27e93da6450841311b516065078a17186e278ca9993c316362bf456086ed0dd647240a485811ed1513e59f875115ad507655493991581498e20e926300191d3e56a8b250e9e294a6e3c1511b8d4fbe2cf8826a7db2cdc592879d16854fae593937b28394ec63a5874d14814e76947866f0cb60814147859f1d0a0e1a8ffd2590a4e318c00f91fea6fb05242205263859656628eac2bd27660ee41198388a3770aa41d291d4a30347e489a4fb7858656626cbc42111512ee61628bb8940b28144228f38940b28146cb88b3108a16ec7db86cb0c4e4604a269262a3033edc6cb88b30c4e21145ca501b874a406a583c3a516fa0aa418d8b069f6f28146cb88b3116a16ec8c08fb70c7612dc6bb91bb0d9e43ec075866523e605fa7dbc8451f6e4d8e31f919ea0fb016483e5181a302365c459884526c549062dd9240a6c718ec931d19f1e61490636787fb0a4255ac33287212ae147e6088815ea3ab2c1c5be51819b2e22cc8fc4a059b2e22cc8c08845140a18fc8b6886506ae49046369603013a404c25b91d4a483211431f886506ae365c8c088b322da47549208d0aa3ab475455c524d8e3635da920c63b140a365c45988b5230221142dd84b7237635dc33785e1005e4e3438d90fb26ca587c4544fb79b2e22cc6854a13806644c47db4a059b2e22cc45588b52302211434986cb0d9e225c31f916d1662281455e8a93156a2ac453c8a5d2482467c51f831d142646ec55b524195262ab42c386111b0528168b6863f162628148cf91bb23ab2cb45508a8707be5882502d1d524821c6c50252418c7e16ec3378a050e461c8425e922b801a483e03485e0a3ab45b43498a6b165a2caca348a2913c62bd46b58acea2db18fc8b651bb8b7618ec25b8d770cde452c2d084f6a04b26043c689810e6a1e426f2c63f2049370e31f8de4913f109444f81390cca318c004800b0922370a8ced44f154146068c088b7108a30bc42f8353233946c65f88d0aa33b18ec685518586a630ba8c0d181116e2114918960b0065460645b86d1082a3d127bfcbcb1f1606a401084ba9eb3199408595dc9e5303a420f802d192e0af474d920323093bfeab1815e9d33150c2d04e85a216209a6edc97917cd36a65ce8e9a9b17362c4434cd195820fac5474ccb95f24d6c2f44c97ac8e0e2a61ac20d0f721e2a5bfc0eb16fd2eb600f8e98974342244444b9784120e225bfd5a91b512b465618f7f14ad1c16a2b922a8dff2b1c5658ad323722b42345ca6905522a12331d5d714c1127633a92b1173a19dc5c2820d093906e625f84f680a706e4845805289831994075837d21f6210a247c56f237e199407590fb2ba90f8e1ab8e3286830d0474f417f8ad613da029c1b9031e30d40dc818f0d6e014c42385c10c5a1804a54866b07c605fc15e8843091e13042678ba10cc62a1c598868b16662c7c66895fb16551a2e15e88431d6e2eb40064663908632dc6a190fa898306e435b8053057a1704a5482530cd24f6c332912101d646c40cd800c87c7211c3168be4854b39bc3c6417f8372063c35b80530cd6211c2e0862d0c0252a415283e3099e1334260868b2a9a00341648843030605fc37f83dd1a12198a37fc2c929d20e0c1c5823b29e513062e08f072b050f8e0dc818f0d6e014c33582a507c613041ee8b311d0a4df2260c18f03721adc029866b0b8252a415283e30dfe094c33280eb0982342a37fcb3126fa51b474244c1908e46041a09195091e00321f1c1b9031e1adc02985c12952094c33280eb108e4f6ca5e866b1e0e4754006919d171e1e443c987df16622ccca3693ec854b170435b862d108e51342e08847237e1adca54825327b61994075800d21f6120c756418f8372567c0dc905f03721304320818f1196167442f8849054a1bfc35e81330e150a960dc84c10c82063c465885f054a332c35c86bd07c61f249ed46ffa11e2dfc21642a59eb219a432d9114831f0a940c78f30894319a4890418f831e06e4334964e854b06e426086410fb21bfc0c781b90982)))) (q (q (ReplayFast.packedGroup 6 0x4f243fc85bb251e0a3c7db88bb08262094885846708d602f405785e09f6f16ec2c093c9140a1b2c33986711fda3edc5978f17245e388e19f80111c45552ea0d8359018948be5a98df50c7a178402c922f164e4decaa5522fa73654ca7dbd3c9251e0a3c32c865b0ff21b2c3388581140a16ec20e8fb7040a56649178eb3070e20fc1538493071a442c41384ef09e2178406480590632552ca99954d94e22d0c9f6906eaa9729a40ee8b26aa672cac598879d2a654fae34593eaaa672cc4ab48a20a9070a4ca415531802244ca942d10b25093cae4268f2aaa5318f490754e9805e14849024f699ed222a2a55cb5116a629c281bcb3114d640dc5505495834607aaa47c56b0916318aa08d323027222a274bc3511d2d44460cf9110a7df1074aa953df883e03a475253c98b02523c2dd84b727913ede20d8fb6a79318f49dec5e100d243ec6bb539ba9562a8291cd121273548be32d928f292a498a7c3c5310dd53d6659c870f164d359e3758b1a93ff116c23091348b03199c2c092390fe253a44ff871b0f6602dc7c3878b0e7a209c12f90d893ff28149f78581277a48e4ad18b430fe253a45538b251ace00bca088673251e19bc53893df1cde167c5128823104e25bc45d8299157e27fc5294d67940a4fbc2c093bd2472568c5a187f129d22a9c2dd8673251e19bc7378d670a4252cc7ac878d106e29c40fa922f216a0f749e44d679ace00caa79c4130ffa229aa74c58129cf4234920d2410ce258ea9f7c66727dd365e4268d96a34f2cb45358aa1234e2c7a9f7c58129c21fc4a7993ef282300bc339928f0cde39bc1cb859f104e08c411d8239171e53a29f7d4f329c2539c2c087f1277a19cc9478e6f27de3d661cb85bb006214847ac800d0f1a07e403790d928214fbea7085810ce639bc94793ef006553ce2c094e10fe2539ca27871b0f6602dc7c3873d0f16209c86c829313ad4fbe2c087f1277a4fbc454883728314fbe13186730cde39bc9f754e78b024ef43f8928f248230d441b93731151514638d8eaca4831fec2908bc7248149a65509269150d4f6655c8b3115424c4454353bd8b021b3c35d92390fe219cc947866f0cb239bc2cf93898f1a4c161188826a4732814a708b2ea1572d5c8559238a5fb2a84019926918ce2a1a5bac33506211606333858093a3509c5964581940a160459745dda45e20ec45d938b0816229c3fb95288b03160450285bb251e19bc5ba884b25fa2744afc85db0bba4e249828b4ea713069c36d8ead0e3a53ca2eecb75109616044e895f90bba182497e928f0ce228149d58b3127b22894634885529ee0c6415d945127114eae46d95f293a34bf4a328b7525fa0af48de866f109619c4947858113a2539c25e825ca5fb2dd442585812a624eac502867116ea212c337928f0b0216ec20592fd2a422d3c8df93bca7572dd44258581275654c631495f8a75719c45ba884b0cde4a3c2c089d11b3630c4a7393ab2a4f2b3c30e8b12a9cf16ecad891bf29964ef6006871d09623ab29d5cb5310aa283c945cc372a05366e20d94e693a3212c50288db13a222943148bc896eb2dd4337928b17aa19c46cd8581140a2d6494785bb277a4e2c45d829b04361e4c12093ab2a4e1fdc019841508ce0c6442a952d941e30dca95c86d1661549e45d882b0a0a56142b19204a77b2f546858b4f00ea4cc2945cb751b3628145ac86710cde4ef461893d9144a31a494594f6aa4b0a640d081f2a9ef2ae4a17cb67150d4f6694793c310e243740d3871f0e3a0e34a744d4f8af2353a9decb59285e4a2c5434b758ce2366c2c08a0516b219bc947867316ea4e5445d829b19ea2cc410d87930faa21b45128c6927e94e565989447144a31a487cd56f10a92dd650286710b02366c5ac928f0ce616ec5508b3127b229ac5ba8a25150e31a442692df10aa4c8c6858b4f06320ca40d18ab908220a5c0f591312bba279c2b792590621366e5028581251e19bc6cd92fd0ce2102ca9090f8a5fb102c45d829b114e22943fb883b0b3e53e441650f9969e43ec75684b1001a06749de4d9b8cde4a3c33990f90bb6177c6cd947d23aa4ecc20f841b266a06840af92fc9b3743e45028b590ce219bc94785810b76366c9ca841b27a256c4258890729eb0034a65c0eb16fe587c3328563104e08c411d9146a72b1604a9094e727a256c425889070019366e3388a051b36106ca7b4d9b8ce22ae450288db21f22d6494785812a42229441b884d16a621545079395186e12c45988a6b001a2df40ce8d9aa1f328145ac86710cde4a3c33994cb29ea106c87c91212a4a56c4ad58742aa4b2d64a91885506324422a91ca0f186e547e59895039656349458f50f9a7a256c475687430e3a52fc119914721f153d62c085bb2a42539ca7a807528f9539e16192d51d4a1fe43fb94e6a9eb2d4c42a94f5106e3ab49ca54f5a72a3ab48df9658a99728145ac928f0ce219bc2c085bb11b62ae4a7a841b29ee0af45a78ead299620dc42190fb169d53de5ac8b5310aa283c61b9167166153d62c085bb114e2294a90883710762134a7a91210706081410495d5100553d65a98855141e30dc6f0541d802603025eecab914d64e64550402980522f722e8cac1151e29cc55483df16362bf4560941d0ba2339aa70d49f16595116161844d18ed4e769c58b4e9acf0a3c9f74581940a) (q (ReplayFast.packedGroup 6 0x4f2405187f10ce639bc1cb953701da05fc33786710b76081c10581ad001a0374160806f00ae04f445488372b8a1e2c86c8d7c8417028c0769240840f4a3c9e480a30fe219cc73783972a6e03b40bf8a050b0219bca7381ad001a037410388a90266108c903863d00d23eda103c83b010a47320d6c0a30b024f2407687f1251e19cc73780330b2614849c440ed82fe28142c093c9014619bc3f886710b7600b4846938b1b2e19cc9478e6f02be03b4a9b943b040e0a3c1058837107e1c6c3308827001a22a41ee87db09ea0f4c1228187060a06b23edc6251b72180427494d8860b18f403491cd1d0201ec18c83050bba29c4553895916851776ab48854860b37d45078a0d186e25d417d8a8f14b2366453b4203853620920bfc0a327924a0c9478659287503b6737942c817b207c12f878a815f11ac057846681474f2433885810b76028c05e8305271622ec07684b7095212cc0bf8bd50bba1994947829b19ee080cad693b508d50c1605e80a30b024f242dd928f0cde03b425b84a90bbe1f6c182884d05764f7494296071032504c3fb872524b248ec8754819909a4f242c085bb1b2e22a441393b90b2600ca182c0a3017a16040768a05279212dc2dd830528261fe43fb86652b5a13d68c88f18860b028c05e928f0cde160407684a90bbe1f6c9e483050b264e34454883b250a581c4134305814602f4947866f0b0203b425485df0fb64f242dd8c6309ea00b49dc80e7025e00344549191057e066c18292c705dd13d62dd84a923fe318c2ef928f0ce6057c6e5803321c64a1414784f5104d1f6e9d991d5033655c2076c58116d202f60518581279219c42dd80bd096e12a425980ed271622ec0bf85dd0cca4a3c14d8cf7006656b410193b9001a11b4452846b106e20ec963823f06a24d822eec8bb282637bc2c98cf710460a6c3ed417f8bba4f22076c581017a12dc05193c9140a16ec07685df02fe504c3fc87f70cca4964ad68f1903db0044871417f817a176c33980ed0bbe160425484b7014628142dd817f11524ee40af881903da4e5a40cc5bb271a47fc449417f817a176c33980ed0bbe160425484b7014628149e485bb109a3c64008817f005e164c44995f709f905fe2dd8c6323fe224c09790e281db02f405193c90b7603b4a0987f90fee52da076c581017a12cc50280a325aa19cc94785df13ca224c96a93c90ce216042dd80ed083a00ccadc933501320b2c63f94ca81db4b54a908e35013102f60518a050b024f2433880bd02fe03b445d8cf510321fdc947829b0066105445288371d5a16ec6fa863d02a21784236846b00b20c641a8838d1e2e553240cd3c911761604ac2928f053633dc0194203a8d600ca076d28f0ce616049e485bb01da1f544838ead2a525962076c5810c7a02f40518a05279203b44268f73040600cc21188a9114a2064a988f188407164c27f81ed80223c62076c5810c7a05fc05e80a3140a4f242dd80ed0fee3c64100801109fe20640f6889f114907b69e4928f140a19c40bf8f19053237d405e80a30b76212c0f640ed8b0218f40bf80bd014628142dd80ed005e3c641008011040604e42e8d48f0cc9080e9e4928f140a19c40bf8f19053237d405e80a30b7638d40f6c4d70016122c2f081cb0cca01640f881ed019a080c18c81870ba24f0c512896f18d20b7450d885481db160431e93c90b7600cc0769529240905fe05e80a327922d440bf88bb0816229c45287f710764a3c9ef803296a34f242c085bb2b621d0c646928f0cde067438e94f482ff028c2c093c90b7618f43378b5102fe03a420f89e50cca4454452948f103213da5a8cb7f01d603b4332417f81464f242c08a05017a4a3c6cd86730ce216ec0bf49e581d2107c88a88a882ff18f40af80330b2613fc008817f2b720d6402c8099018905fe78b820281db164c0bf40bd940a4f2405185810b7600c401687f9271619cc05e8d9701da00246a18c6326ca224e0af863d2a9503b605e866f0ce600b401880a30b764814293849113ca28142c0802d014616ec05e92050ce603b4a478f19040318f410040bda7924a3c051938b0ff228142c086710b76107496a88a91c6a20dc41d8ead27de0e3431e85e100b2080c5a980bd2a662d32101ca7116864fb455f8a8d16a246ea05ecb5310aa283c4b6953327d5028e05e80a300de0b049e48581040612dc36786d100661fe4947828f250a20944498d5d1a2d028e10193c90d9e1b4405e80330ff216ec947865b0bbe0a3c5eb88bb08262094451910b107611ac23380a300ad2f5e3398fed279219c405e80070d9e1b44019800924c64a3c14782030bbe176c2c084b70ff21b2c3498a050b761c947958efb00f601444218893105615e427a913506322f5c5388aa716862afc67e8a8c97af55a45eb8854a45f00440f64efb896e506c78c4d679df621525ebca0f142e30dc4f194471acd080e05e85810b7654a205ed2830b0248bc25984a9017a1b2c9e487f9001a0afc2ef8673251e0a3c0cd8203250a2f5caac88271fda3acc27a90e2a45f02f45b48580817b4a0c2c080bd095212dc50293c90d961fe40068673251e177c14782032ab248bc20994771e3148be7f6922eaab310840e18272aaa7213421081c3058a0c5a917c63d1d663ede06290e300220d6205ec6d10d9e00cc2c085bb017a43ec31e8d76817b) (ReplayFast.packedGroup 6 0xb40188ae315ea2c4c2e0884b1c6a186445287f9226209ac46d8b2d142651143a28751144a2a1c58f8acf18d243ec5178855263a2dfe18f8a6a8fb703b4365908d0d9e2bd401885c116fe1f6c5a74a2f899a4992367cb2f0bc6028c3678b4901da28bc5dd8bc298731ecc38d8bb097af004496d4bc3814603b43678a2f15c62f0c2f18b4916262a845968b3117ae1ff438d8d971ed22a1c41d905b22b629ac50788550ea60c64600d27914992f5e5968b49005a00c4509949f144a31a442a8753063229345eb913104ca38ca5ebcb2d1b2e3da45438837107649e4a5c4bc381da28bc2f180a30d9e2d245a78bbb8ff22dce9c58d9724d12d461918ab6945f178c05186cf169200c4076908d083a28bc3fc88a9106e20e45a88b5d0e762da66f7854722192d763ea87c701c644525a8c0ed0ff2365c9c5908d1677547c378c6f1157128be44f85a70d9e03b420e9521211a178c0518b49169e43ec5968b3128ba284ca4f8753092a28945268c6910aa0c645178ab91c7629ac18f8a87109a3a7a517cb2d0862497cb214a13965a2cc46d58b2a930b2f340d180228d431a844c24a0586462d72367c0ed0d961b3c50293cd1571281607686cb169d1b3e5a783050d9e2cb2182c71b06091b3e05185e3113e1b3c2158b4f01da169c1238b2b15421d443a98acf149a2814b0d81a510f650c45438323129a418a502c4310b4e091c01680312ade418c4a68a87067e00445098d96929b28344ba8a0f06460f7c1588e0905f626cc03e87150e2e23844a687530375251615d94088d9f2cbc20e80ed169e1b3c1358c9b0fb743ec5968753136e2932367c877083a22a441d887d0d9d1b2e3fc88ad0d96098c68188248d9f4fbc5ce46cb8ff222b445342458b8e122c90240ed8da21b3c01980a300a61b2c57a824501da1ff43ed8257109a227c84686cb014610ac20984311692091c34985a7162625141ec8855169e0c643938b73221e551c5358aa11b324d0c6c18a251382272c7758c56928b03b412295ef16611f6e3658af5113e03b484686cb014610ac12295ef08262d243fe869316261f6c45d82951cb62094415810f0af20c647be85dc8fb710c41238b3107b221545438b4f06320c7c38d8a6b223e456c73a8b3b1392277c62b818d0dd61bb403f8551028a401423280f5051a008a1ecca0d142e31a466189e31c42315c0c686eb0dda15444a2424595721b2c57a80a30d962d2412286930d9e1b44076908d08560f6444f9269084221345a48a3b1662289469489c1139631a45358d45031a2154502833525c6016403d92dc8de330e454343d99692236c97e424581da0f64ac4824487b303b46d080ed169e0c163dd9419173909163fe8a2e81db028c0298b2f0d962bd436580a3169203b42098693048a34143fc88bb052a396c412882b0f2615e40878319060a2152087c46708da4acc5ea8243021e0f62182cb311626283c50b8c3713c621bc378838d1f25091636580a316921a4ca70889f048a2cb4595875316262cc45268dab144a28a44e089cb18d2278c6a2818d20c61bb402c807b0632430a122d55101db028c02986cb15ea1b2c05180ed08560c1412287db15c627948318a0595720c8c1968a871c4629324a2c11d20091f6e36580a301da10ac1228b490ff222b4706889316a61f6c42a4893909a563a3edc0a3048a03b44568e0d15c6169c1acca0d141e29ac55082ab2aae2fec3868bc281db2cbc3658af501460914076841d060a1b2c36887db057a224c1ac8ae32a46418c18c8f170526251404c80111c6654940f98267037a49541c1801f05ce3fe21acc8930da21b3c87d965121ba48e492a43058d962bd405186930d9609141ac8e0d060a10ac571944f13ca418c18c911f221e2c4c1678ab916622a846ff83230e1a4f7454349e5941e30dc51d4305965e1b2c57a889f06b20af420e835b0146091470682cf0d962d2440586d10d26513c4f2906306320c1432d838a860b1074133825f236e300418249e5941e283450b8c69180e30dc66189e316562c4c62b8b311c263884438886d0dd63e1c26e87a324d60eba44fc0a315c50d6636580a31692227c2159395048a1fe436788ad0a0a0a4c13190cf109a0d6244fcb2f0d962bd43edc0a30d962b8c5a487db1ace418c4a28b528fb7091444f87db014603b45718a0f13ca2c4a3edc8370fb643ea4f2d15b1661227e59780a301da1b2c44f8f17128b0704955489f96924f42076c41d01d9224e3fc841d01d6326c6c7825f22421664742481989ba315a3edc0a3083a03ac16590cf29190d661ac80130d96028c32486d12301160654f874b15290c160098649226a057c082810d021e4b741828384848b028c029824489eb2a743058a98848b2cbc5a78245165a1d443a98acf149a0e5c42693e0872f06941a5801123850c160288eb2848b2cbc59686cb15ea028c1228ae30d262d3c39385a7162629ac3a98b2b157255bc550838f19ce4cfc1558a0f141a28644d9896d198623dc38a8717191e0b6c0c6805d11ba23844a28925032602041ef909c848b1b2c20e8a6b15ea2c4c55c8ce7141e30dc8b380ed1661082e15382a9062e2a1a103c2752161080e56984dd199506b6569874b164505fea568ae681db2e7432d8bba81bb2b7c6a28af08147199c9e480a30fe219cc9478e6f01ba22ec10140dda51e))) (q (q (ReplayFast.packedGroup 6 0x200c2b9856915ea2d2457185a7166251745968b4f092a527c27b84f9058e02fc054831086032bd41808025000a028c5a482450912227c2d38b3116d22cac18285ef10a92f5e71991d316bb05cc0e545ef96262a1c550905b064a29ac5ae8a4c860b283c61b8b1310e2169c5438aa1273617bc5ae830496d34d1c5438aa12c56547a5aec29d068a300c88f81ca89132cb45a48b3119fa332c5958b49293e36ac5128c6910aa2a1c18c832517ae2932180caf5014603b45a48025000a2b8c20582451662351418088bb114a229c41b88390fee2da42448b5d0e75122620588bb114a20ec6a183b1070612244ab4b6981462da26a1c5a7268e35745078c07209e30dc4d98d4310e20b545364d5d90aa4fd418c8ef9053a39326a1c9b32a1a1a2a180c40b06020ec415e83831a862d3a180cb35151629bc18f83009a8b028c5a48025000a102c1228cfd19960ec415e83831a87255c0cf81a70431332e6658d0390aa2dfc5434ccb90162f3e5078a13986e284a2f7c2b110aa41545078a0d0e2a1c5c61b8975198621c44368c950d420e743d080d68b1f21542aed13f141d0c062d388551822283c61b8dab27ae21b454582a91f0a017c3d087a320aa240c38a900083070c7c68140d7920623fc472855d00fa219a002cb2f15ea2f3c0c1889f01ae028c0128b49048a163c66590f90a9a21542d382f316262ae451d8aa106020cb45128a1f1392277c52689c12392413c6a680592bca4d1c58f89430e96126c15c82b7000a239c4d28929099202042f74ccb9692213466590f899cb2134665c03308462dd22c7c183004a2792180c0a3186e4f0c15d8c07109a09140768e0f209e21c443695810fee01641c6879322b622a4af282eb107a43ec180920300ae0a7c07088270b1e1a425e7c02516612f0e52189b785760694a5e93cb04a3019c87d418381ae21340518025048a03b496a841b0586229446d87f700663ca4074825107163a6c1dd817502f6060c5e691b706663c5a06bc0a3004a2d2406b9268929f06943a1494d952e50845e140d781ae2bd217fc08305fd0946074841f0709035e0518b49004a03b444f8b3b01ae2a3c53c8a831a52296415e825122b6283c42a94bd14090946051883d21f61c7cacb40d781462d24012889f15722cec5988b1316560c8c83185a71822283c61b887122e234a443683a70f42240c48d80d70e1a456a06bca0f21520182012cce5165e009412880d6891f42ec40140d781da2cb406b817c84a32bd4128848f00490b1e41f82c5058e3672247c0ed10160914550848f0ea21d4c5a78acf149a2534535961b034a21eca18494d9572028c571880b06520aac82a870d067e004479592131b39123e42683d5900600cc21188a884a32bd40518245004a213420d83d5169209420b5c84302d61992128c80b048a03b496a88030836028c571956f20c6283c603825087ab0ef4895894527aa05ec1acc233043109460518ae310161d4c5a7848f149900960128b2e82d703ac87d402595ea00940b58a87113e169c5968ab9115a3834191835920c505ae01280d7965a22b494040259656028c5a4864b02d62bd457185a715422ae4543944b05620c8c82a90630e2a1c5c5078a0d14322534603897f12ea23dc01281fd10ce41241b7807d1962035a0b5caf5101605ac15e83bd169e1d4c52681a5268105ae55c8b5301da028c5a48855141a25d467e889f1626330c5078c070b4e1c9c50c88f713de25b440582450c961d443a98a6b150e2b3c52692210d420aa4665854d136e253c24783dd21de42740b582511a9a12545e7876f0f260f543a1416b90aa285c4f18a1513f6283c4b684e717263b8c0b58799102210ec379448f936e22a45ce8d4d295e1254247494f8a9a293440580ed0fbe1f94454890f07ba253c87781bb002205846a6910f092a13048f9856b09f1332e4018ccb006526de41b89b69a070aa482a4cfd90162d3a665c0e9083e22a433a911496eb0aec0458b748abb242c46e807d0ab9326e9fe8a8498ab1d443a98a40977701648514acd959a516456a4b7395aa127c59242458146014c12247db811e2fe2122cb2f01460914367cae30d97186458942458d961b3c3fe87db048a03b45b946cf81da1b2c3fe82450d9e3da44258af48d9709143ed86cf006203b457a8c7f17761b2a5e1caeb152e2b945578a7d072a2d9c1588323141e28348aa8a2112fe25d43d087a306d2576417d46cb81da00c43ed86cf048a2bd4425802d1ed24eac8ef9131061a2cb43ed824501da2a843678af52756212c7b48265006200b48988c7f14262a1ca5c8745144a2c7c6348c0310aa0c161928a4c848b03b43658245060a2d3a122cb2d006200b407687db178609142108d972262490c63f95f31162326c62a8b2a993721545a7956f21f6525a62ac031005a03b43ed8bc30b8209142108d972262490c9028def0a021f7caf988b1141e27bc4b68aa11572449c58f90fb292e1cfc5eecc5514d5091659680ed00621f6c5e18c7f2be622c4a7b87db178603b4af988b1169e2a84a258a0d12ea283c4bf884b0b8200b40188ab9150e0ac419182fb00f62fe41228c63019a4d945ee8369263a0e343a9883f25d20bba122c009048931fe42585c101461824a4093590c0213348ff4acd8e8a2b325e1c6cf15e91f6e20e80ed0fb65484051908d0d9e) (ReplayFast.packedGroup 6 0x368c507442ba922443c0cf8ed4848b00144578b30840b001445c8b4f083a001435d88a9107608141338383048a442c183c8370e79091600293db047e4fba102c41d000a1aec454883b27b64fbc10294a283ff0544ac641ad83fe0d9a0ccc84d0da237f2076c7f9112500160518053000902de7ab8060800b0014597402581d2318a002c005109617040768025085602dc92e8e3503324b7c0d6824517f24bd418343058f92209a122c0ed24ba38d420885c1005e212c12280a3099e15ac2688565240a199492c89e72406343c07087d5104e1d0c14f81e503be0c4a0d6c0b701da0014012819908561f6c92e8e350b824b7c67e802f109615acb1f9204833303b40128005016e497421585c1014606b40cc8c410e3653a40708304833303b4002884b0b8211cc2fe863301da001401280b724ba36cc2f788bb08e6496c28e85c1109617f45fc81ad1c6a115422880a901120034685819903e511ce05b842b035a03b4002802524ba36cc2f788bb1c6a115422b8451014600bc2e08245099e15aca4092050cca49640039365039603040098c03098106b60768005004a02dc92e8db3176a17ba0b5cae70e8a2b8205bc025000a03b405b92d50fee05ac5a740b788560094002884b01da06b423987fb016e37b2239c1ad0cba00142e0884b004a03b421584730816548471a87f70bfa182487d949109832f3c6814473800a03b442581ad085600942398e35114a1fdc46d44739096170407684c1237e1474239465d88560094002884b0b82091407680a3099e15cc2b584d10aca38d46f686650816480c68780e308e61f543a1882703320a7a0d6c42b004a001442580a3035a1fec2908c41216a585c5e380e301d60dfc0068e6f171d06b6012800510961704076865d1026102c71a87f724ca06b2409c00501da1704425865d0bfa18242158b3a8cbb028c2158025000a133c2b994811c6a102c59d4473848a03b4051800d24060864a628da9228d10ae0768005004a10ac239816b0b82537c017884b048a197467d927f290d19760768005004a10ac4258bb70146133c26890971a1505ae42585c125aa0b0c2b7816a88e710ac9e68025000a03b423985efa4ba4e3471a447388560094002884b01da170423985fd0c66001407685c11096009421584730bfa2fe412291bf279a2edc05480ab0112003428e84c121be342a239c84b0b8215cc2b584c11c6910ae0128005109603b45db8b4e81cf47bc53e4025804a039c0768245000a00cc239842a8b032cc46cc8a6a88e758e442585c1014602341638bf92a16134a215c0e701da0914019842b082a17ba215c005109603b42e082450066039c012865d027a58e49dd8bf9058e134a012c0ed048a001407384730b82212c01980a3004a0b1c7cc402581da009407342c7811a4112073c0ed048a00142e0884b0066123c71a88a51006204c566809717f218041638a95099a13ac63189e70e86039cafe8316858f001407682450b82212c0198acd012e2fe424788a51c6a200c45d80a3058e10ac2c084cd18c6039c00690cb1e2d1606571858116ea2c4c598956f13ee29aa60ec08d18392b360768005048a212c019848f058e229471a8803117610ac63f9268952b453464e873a90ef2a943a88a94835b2b340d6448f8b8204f409c85d117f111ce5ce87c3041a0efc8a38b8f26e23904006442b800a212c2e0824501da028c9b88e35114a0b1c40188bb006603a4794800b18c50b1e002884b048a03b42478e34800b028c1638005085502fe603896d28f6174a002c2c7000a028c5a4824501da02fc23987fb16d242d445093bb10ee104446d89e719fa20f47478ccb0f26350eab7903699fb14843fd80a329d2199490180e11cde4942665c5210ff61e44ad090d927a521de0768005058e02fc23988770ff609145b488a1216a1154228852101462d24665871b2b8e3a3c3c8879321b23e3492781eb223e3be481b4ccb800a0b1c05f847301da21dc12287fb16d222845dac8bb169d2da629088371072571c3c894e9000e085a43bc7fb271a42d44538837107252cc46d4473814602fc1638005048a03b42398b6910ee104424e8af516922b8c2d3871b16262cc40198b2d22b6283c42a875106321d4c5678a4d17a64e6c4388a251382022c0a885d500b2392a43bc0ed048a001443b8b6995ea028c5a48005058e02fc2398ae30e362c4c5988aa1150e416c535915b141e215418c832517a62932239c00501da11cc5b484110bdd2da60768245000a11cc43bc84d017e4c2432ec8a921362292239c0a3017e0b1c12284732b7a028c00282c7017e11cc07685ef969e127645d942888e72d2493440bf95ea001407682c701462d242398dad017e35bc7ef818709132ae4550956f14d62ed442a4473800a028c5a480bf279a1c6c3dd8d6f0e762d4c24a8855141e301c6a68ae28603213420d90b51f8200ca163c00501da0c04163883710722274239852127d21e42163c2c7000a03b423987fb0a4237b45e3910f2966199441f80eb23d111ce180841f08e50c060028301106e20ec24487fb1d1e442c99d951889130b1c07680051f8211ce1228032860b4cec3484301858e197400242c7800a0b1c05f88770e36226424e42c7800a11cc05fc0ed000a0096ad18b4e800b2cbc00280a3004a09140768301109a104467a88a91176)) (q (ReplayFast.packedGroup 6 0x288c412402982de091405184c1000a1aec23981990856192c32e8169091220dc33494f3091e147444e889f006618544058af5150e183c535831f08aa00a45074615800a05545ea834708d100a64b68c37206e29ac01491a68b1f069c39e451d800a1aec32580a308561304239819902d253ccac28032891f10ac55044898c96028c002842b098211cc0cc816923c21472239c0050d7617044258e69094200cc09e813908e50666633819888e731cc5fc86650c56094a215c4c12c6109160b78245000a22e45a780050ff61c6cae393da860314843fd80050d762f1c88793db0cca54dcab84245800a22e4596816f08e60c0400288bd048a2ae2180c0050d76123c215809700650916002816f08e622bc18088bd1542091400286bb091e213437180a315c600cc57a85a70c1e18545078489186e0aac8ab8a6b0f261e9458f871b0b1d18568318ce52add122608c8395141e286461b89b311ee455c5ab881322e21c343c987a51722240c58f893b128e163c244956f02ce064c0a681cd22a5163eaa385c70b92572439e448f8ffa365a180c0050d7642341804473800a22e40b78b2d150e001445e8ab90c96028c00288bd115e58c40b4842b00f60c8c5988473056234cc919897688e700144579631154110ae42595cb000905a63ae8b31150e2ae40b482b1154105a6571832308aa286447b8a0d12ea283c4bf8aa1072a0f7c8558e091a6645541b3836902d200fc5ef4307941e418a102c11b1fcd05be59780050d760814183816f085649746d9442b96562bd4002820502de10ac23987f7235d11ce215816f0cba0c1c00286bb2ba619a443580a315c62a845438b2d0c1e27442c7874506320c9458f8a4d223e4f3c887806700e25774006442b860e001435d820502de1974051842b109a228491885690ae62b8c55c8aa1165a183c1ca87971cba2884512832d18d229343a8925f1d0e2b3a215c86b085505be102816f000a1aec2398e69091e00ca239cb2b15ea0c1c0b7820508e6197400281990c2a20dc55c889f000a00cc0aa95f5082a2a1c3688319064a11b414e8a4c8da300cc20a95f5000a2a8454382b10c1e169c8319055141e28349a38c3712da1b4452687db21ba4f6a3edc86b206e29ac9cd87a11cce1f6a368c29d03fd185655c851da86e00ca239c65d060e08140b7847303330664019447395ea028c00286bb10d610c4239864b0a3a2a1c307843116ce15765078c372a691476019894d0c2a054c6788ac488e7200c215884d11410c1e102800508e60c1c3688e68860f2cac0b7865d040a0c1c2398033165a00142ca87f7104620ac11e93da860f001435d851d1572102c81e88a5114e1f7c33493db1b564acca7c8a27070627c40fa8233178a0c1c58f451d8146001435d85ef0aba14722f7c84d0836229228ecae316ca11568318af4840b14740b7820508aa212c00288bd11721aeca088033215e17ba102c51d08aa001445e88b902de03a40198205099e2b34556875115792b3628e8005109605bc2e0845501d200cc075820509a20034267865d1172028c5668ae715a6186c5a78d290db629ba566c205099e527a28ec51d165522463a28b208a3b2bd400288bd1572147400288b916591f6e155955705b6017470b451d8fb6001445e88b901461974435889106320cb4215851d05762d3c5268945abca094493c48918cba1f6c3cb889f0c1e28841ca8aa08fb71f6c59548138f5221b23edc7db15ea028c3078ae28fb7001445e8ab9000a22e459680050cba22e443586bb0fb60ca4191832d150e106c1619521169e29ac52690fb29791f6e2c7865c8e072b943078af68da318bc5e44473800a107c07491f70cd244520b7c0050d7605bc36884a108e62cba368c84d08422292250ce6904e236ca239c0a3000a1aec0b7865d08e612845718af515422cb4543860f0ff24e2c4538ab904c60c8c1ca90a510491286595816f000a1aec32e886b014611cc2158413114a20ec41b886b15c62bd45508a870c1e509c2c7874506320c946008b1e88e72cbc0b780050d761074453826b114a20ec1c184730cd24aca239c16f000a1aec20e88a704d6229441d83830ff22134734865d01461b445738af9094211ca368c0050d761074452884d1cd2028c5718af516562a1c55c860f0f2e0c8c8ac465d96621306335800488ab212c2e080050d76174438185fc82df2cbc0b78005215e05bc00288af117a22e422a8b310cba1304595465d909600145528abd15160ac4191865d12ee283c6998b6700f61824639465d986e510a260c7970b82001435d926927b2182406685d126b11156595800511722cb400288b9117a22bc05186bb02de107459887971c6a09bc132884b15c62a1c22a82bd0942495a22acab9064629ac8b383a5144a28844b7861b1afe1d4c5678187245e2932102c84b0b82001435d862f0bf905be0518005115e22f445c820508aa130432e816f14e119760518b31165a2cac28ec79715c62bd43078d428983001435d8d9704de1084426894488ab001435d82051b2e09bc210884d115e22f445c91b7128a0c645978b3115ea028c571845520c5081659780a3000a22bc45e820508572bd4571860f24d1081657a80a3000a22e445e88af15c6183c10288910d762d3c20e952121f610ac5a98855141e30dc8b3824488e7183c5a9885508ab) (ReplayFast.packedGroup 6 0x1bb4589445d815e18cc321804719121b7c018826f04da0f8c454444b83d2016417381df0616011c1a88e4b1792288c00882e3015e191c225846118421b7c13789f085cf011c1a88e4b05e211748e941e9815e18cc31e86430c8e18240238351002207a426184ef05ce0b8c5a7829d08c6322445d8e010dbd118e57a8ae31626169c23189c9180e1752231cffd18ad0b9e05781e909de13ac32383510022019c05886d908ae118c0cb82e7001a132c019894d03be27fc0e544638c8e2b4c8e94457834a447c39f8d59001907a61a8801108ae019c40080af08ae02c40338bc9176a07a401886430c8e011c1a8801115a607c436f91d302e63224173846311a634da22bcbc9176a07a401880af0c8e011c1a8801105c6288c7258ad30b1a0c2c36f84f91842115c4e84bc9808e0d4403881571c952ed6023835100222ed494882bb081e451493c4bb5808e00441a88151018200b4057864715a6474c36f82e713ff103c6e346df86a22f5a0f4c0af0c8e0d4400881e900ce00cc1718a23052207c48988b4f0b32209c2a484f88db3011c008835101820a4456682e723a507a6008835103d202bc323804708c62d3c94890350065118e1a880112a4a008c008859909f2129c00640af808e3a5c0088351018e019c6798bb500ea02bc36c846302a207a436f8033206a01648998f1d252206840118599174e2bd236fcfd90bfd118e36c804725ae00c40238e9702a20d4400886df0fb23a9c4ff846325863d7a36fc04700220d4406380670dbe2d3c400d29121f60aeca5e46df86a2004414e859303e2474c27e81730996003236cc0111dda011c74b815100220d44063806719e60f8c0f48fd900220d440238e9702a207a467980c700ce2ed436c86de83d3065c0f480328dbf00441a880472c7a031a36cc3e3001600cc2e18801206a3c74993928c87c71b6400286de815f00441a88047018e019c042800d078e3a5c0a88bc9099600cc14880af1c6609b467540af808e00441a880c700ce02140068e9702a2132c0198291015e31ec6e683e3169d02be0238e9700220d440638067010a00340a884cb00660a441e380af118600a40088351008e031c0338085001a3a5c0a884cb00660a448e94bc980220d4402380c700ce2ed4042800d1792008c0d0829723a52f2625384fa978b152c3444bb586a201c4513c1571d0117ee2ea83098b52169c5774085832e0afc1e39340808f02141a88011008e00bc046808b02a24a448c883090016476a184c08506a2011c0a88e8100e202340458011005e44cc78e81a10a86008a023c08506a20044023830b144e0b8c60283090066133c26585fb000e021c0e5894d95a607c2184c085144e0d44008829123a607c40cb81c1129a02247ec4047810a0d44008807500ce01c404d8b73008e0c2427d84cb099a00cc04c829119492dce0058197223e338401985fb099e4762184c047094e2f54011829706112da62c684f88e4b2c2458b90b915f1027e51289c1265102160088351013e0b8c3238085169d0b8eaf29290810b029404f835100220a7471991d302e606941848bd5078a0b8c2cc8d59001a1c940428e6f16774a6c41342e3832e069404f8647167600342538b4f0022166417184f89677069404f864706a200440438b4f0b320b8c0cb81a509f215245a7829d104e419c0f84ad3853a2d3a184cacd03e2119418481ca959b00c4016829103e231ec2324a2786a2004474084fd09f6055c2a08a2397aa4c5c01142e386a200441718089099e1334046800d113f338c01942e386160d4400882e303e2474c0b9889f129a384404381c10066132c2fd494d839600c4016894c913f0b0415d81cb005a0262171c29d05c6117c231933124522d3a171c30b06a200446a3889f05820aec15f8f1d01320b8c09e815108d1227e14e94bd169d17ee00680990beb065c0df81ee861700441a8830b113e07c2185c351107620dc93c85fb00220d44060830b10760bb40cb85f5005a072a2fdc35110760bb40ef81972b0e4f0441b9279002205740a8844b08c23a9c2fd80c70c66288c01881c104de214400286d9114d288e019858d13a213e42b989f19cb62d3a4e8c549105a2d3a2fdc011014a0c2c0e5803104de396c92485fb129b135c4a3c009013117d61a880112452030474085f50616190c42881cb000a00c436c939c913f0d44ac3883b106e49e414e845f1d4e2d3a042c08502a2392a2b4c5690aea1c2a44ec3491dbd226631d9274912f4d8c009807780ee0d3c31f8eda8fb70a7c12f826307051b461e388c311011aee460865d9102185633f8f628a3b1804046803289830e941429095087d123e1d283eb1a464b448438a2a891325e49684473912e22640a14245907600143c8818103f2493c018802d256d012e5978b2d169e091402589cd1661012e5988c31169e09143a98473078e527c52681a5068a4cc4174911f009620fc674800c88e71b3c2158693165639f4681442b800a2cca08fc11f023a0bea122cb2f16621a4c0028a8716662ae46a48323146631a412286b70cce0c0657a906315c5091658986711f7a2b8a0cccab10c1e2aba0b7ca3318d2418a051cb7315d100160518053000a2cba014c1a5169d00160b780050d76091401480310ff60c045b488a0805305bc1228029000a1aec59687f1114220dc9ed81698f72)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c8634c8d889e3b19cc0294eff870a53e408580228f830edc75188c310fe1f047a6406d80da003277dc3a515713be60e49564982b171c60a4edf842a556a76ecff510d93b565418ec1153931ae2df85bd001a20f46354eb3895213da622c73d0e76069c6224e9b848206aa749c40907053a3e20480328fbb007c00e83c500e24cc43ee4c2d918630b2581cb030e8a2c22743cafd15fe2a6457c92bd15dd3a16959840908d539f60ae86431d2d39a63548b0c9cbb16747004e5b8e8a2b9a726c2310541392e6068ec09c772a641588a7e9c730cd47ba4761941a2ff450789b10ec138d634c8e631bfa440a2f3cbfd12ea3b042f3855498c7318c55b4e2d8f8a311a714c74b155938962d4920881131334044473597b61cd49ee40018316000486982d902023b7270bcac3000a2aca707c997143d383600889a7011e357c09a91ec9c131d8c3274dff9076218a6fec88704b6222a6f6c347078e11a2627c351189d376e30986ec9b9b00cc36291e29b971b646dcc681187d35ce1a78d5897531c6c3dd8b298e7625862a38f26911b1a041b148298f1a2e6441484910b2a14922ecd38d114615d44524341806210b2101d1510e7505fe338805280cf0af41de834f22120ba4175805300e2019c1018233004605fc145c54b110105fe15e83bd069e0bac038910900a6019c10182e902ea08cc46188ab02fe0a2c0168219170a00343908023005e22fc28c8d7285170af40779457085a363a101c2bd077a36e20bfc8bf1156230415e83bd069e0bac03380712212014c1748849197a0a2c0ba8233001a008c0bf8aff15da2c745878b410406466461f871d06b9080e4b08bbf16522b642c38f8082ff0af41de834f05d601c4174910900a6019c1458233004621240ba800d118222ac65e8ef702fe080c8cc834104321c845c285190f121f7c2ec8d8f07ba22322ecd0d716ea03ba145c2bd077a44ac1c4841901dd080e42482bd077a0d3c175806700e2442402982e9224625840cf81a7187e003438e853d21a2022c0778d8f21060f74820878882ff0d3c1de910900a6230415e82e905d632f45e788ab1dee212445f8059146628d44e089cb13c605fc6ef8961033e0a2c5898ae321a2176403d82030bda35b4563417f9182212445f817f162e2c445d48749177e29220bfca3313820d3c1de910900a6230415e82eb197a2f3c4558ef700b205fc56e8f8915dd26fe4df8d6c82ff28d44f18a31136228cc4e082bd077a0d3c175807100b20ba445f88c10ca203341c491990466008c2a385431b961bac0bf86471c8505fe2ea817e9b9718247218cbd16c136e695a912a9b533bb49244da397fa265c8324da193622ff483249bf937e3542250c6c1094136761e688809b371e8c1d5886e9b2f1e844364d839f0e174a610cc210a0d1976457865c8f871f0c36c4d7d8b5e1aa432785e908f614426b7d0c50d523db26b3c5a91ac645ea6aec6411e41356644c8c589a8b007410692669a6f231c7494d338a8e1782410c63f00223a9c1ab9181005e00b489988211c662d765ae81f296e7045c34740898c6600441a5808d01122dcc0064d0386463ef267ec2bb24f133ee1ee8e3899e7441c4434ceb869e0aec6c08f7502663bfa674c3c70f8a231c4404ce59466223a671c83b29c5338615d94d293e7016403a85d515d91ec688581170e42151c242949d0045129e88587210e791176258910b0e81000e61b8c070b5221c443685d3045a040429a88ff11d6006c48e899f13e61ec4001806105aa117425389b28007000c01d91688f63301c2d485d30a6a26c424f84970f621174030803b007226cc3b194da88bb301c2e985351fe2117446e4559800600e4a6d836d0ab21442540c69f0d2a2a440028a8099b33dec51a4ccb919e18dc4344ca5908e45b2644c5470d1931fe00e868c98e707f41b34c638e1e2aea618caf10b4e2b7a5f7c69f19022fbc62b4c058d52315a4b8c971000a2f3a601c79310dd2fe61c483830272423a5efc3dd070623f25e7cbcf06122b6a47ec8fd27ca503a5ebca8107d62aca5e7c3091c59053e045814f00e203025e4cea523d60e125dac86d10e214bc07d83ae972f33141f58ddb14652da6a2b842c95a73894a0788889447299c55a8a8307d62f9a4ffc2c9172d27c6a0a80228baf189c2dc88470bae31b24e8c63f0b7e483a3e1c7c31c3125360d38022926b233442f48018d7e4b5a36cc881077e3862253d0270e2a1ec222ec973055a1ec422bc717136509de1d2827688973ed488592c885c704fc1f141e991da26942d389350bd237ac00184c8815f573cabd4085804630fc7144047907e2104249402983be07a45e480af0c8e0d440088029052e0a44011804700ce02140068543094e115c5a74047878e011c1a8801119de392cae082c102a20c2c006402983be07a405786470052474a0f4cbc9015e18f43218d0518e243dc2a1868883bf0d440f4805903be0b04171829d1c66112c17542e383d201641a880af0c8e00441718b4e85cf2bf466c8b0c83bf0d440f4805900220b8c057864705ce065c0ef894c8617129c185803283bf011c1a881e900b2392c0a88bc91446004400684a703be31ec185c4cb16d1077e05786470c86011c1a881e900b2392c0a8830b05ce077c225845d1792288c61084670dbe234c13785990a96209a231ca2913c6) (q (ReplayFast.packedGroup 6 0x2e740f287b51a2220ec638810b2216164c21a8d19908e2f3c4228ef7109220ec2e7838528ae00cc2048b33268e1b44519895d11f729ac1548fa68da32ae47d38b1322f62c122e7d3471bea2574519844311fa3c7a279c34d05d502fe2798845117e22042e780212c4a19fc33a86830a86208c05f86d1274e0d3443486091666212442286d100ce23f43ef8683108e19d45e7867f1dee07944478a33146227044e589b115c62bd47d38b13163e2a845828c570bda01f46a8864f1e763cba05fc8bf10461f7c4238bcf108a3bdc1c681e51a323a8c22c829d10d22ccc30488491bea211c5358ae315ea3e9c58f8a4d15420c7447d83f5017e486a68cc117274e04341e845cf89e6211c4248845117e220408b81e500463d8c60792b1047623f441287df0b9e19ac89e8dd90e0228cc4478b2995ea1aa4582470192de46722e7c8bf104a1f7c424884511fa211c0f2821b0b9e1a2477b913d111e28cc4b788212339173e42286710b9d13ce45f8881022e217c2798023181e08ec4168701043618ec7b880050b9d13ce45f8861022e0084b12867f0d06150c22c93a7021a351c1e841e5917e1f142798b29106e218444081170476116401185470a861d0c0f293a696531f1445f8b2889e71f1445f882d09e6346479344f38f8a22fc416883710be22043809625022e086c01184f32b6d411642288b7231541060ae88d108dd40f614a841308d940de3ea8f1688bf209c22f88229dff152c8858efea0033db44514b4b9696293a7fec29526593fb64268cf5286e3fb2687c73d0e861c746874ff98696541a7fac00511b2586a5e2cbc511013d5e1e78f569fdb1b140194cd999b23d426f9d1e518ce37cc0194fe7ab5e46e221ec8c108793f6642288ab1591327e4238c9f10c218b446b4edb80e23b6a101d1130c9d021e04390fb040600327e0cddf106e20ec7c08085079e10d27dbc3cf187d3dc67b888809f331c7c0d44f938c2a22bc6dc4f8980e20cd41754db99b722202035c06b00193e063e8858e9e9f1b147a74f7d8b9646fa7bdcf4511464c8c7b6c57507c53da64a682e8886b0d3c21a4f5f88d211bc13182a09e9f1b1c01947098e12515c0c091189e9b0cfc9804f358c764932795c71b0e761cf493789d71d3343842b7878a9d23085438d873b158a43848924e4795860e943c987b31faa2d045be8a2b11ee2b441ee8e4118fb0424a3342cb8e363c1c65b8f8b05963a421a0c02f068131865328a5d14ea296453186a90df9306615e838895b31fc43da8ad895df306450f4ad996622ccc3ef879307ba5372562c83d137f1e2c2b7878e935b20f42e185c10a7f1e2c3c8853f0a4916462c88cc48b8b17142e1800c9227105c84c452b8c7e0d3c03a80c6898f0b2c8bc41af965a2b3c4df8b1e821b3424029868700ce29ac0d7810d00a61a1c295887d115622fc795835b15c62c4c2638bbf107626b2263cef716c22ae42638b05150e244c5994ab387120e0c09c842c935b0d5c0088647133a00bc018842d226a57841c2499d9d3244ca0d7c10d00a61a1c29588ab117e21245df8ae3098e06bc59644c78eba3bdc5788aff158e51d463e8f5e835f2c4c5828acf166640e463e90cc821b014c5e786870a5622ac43e8f2b021a21241618bbf15c6131c0d78ab8898f014c343852b117e2cb20d7cef706b62c4c5828af5159e2ccc81c899d13be26c4832410d86ae014c5e786870a5622ac77b8879117e3cac03384c7155e2b7c56e8ae714fa2b6c5768ae522f62e5c5188a3500f626c44f1864f0ca235ac28080cd158a4494a828bbf0022191c72381af106e031c0868084898f131c543499d8c1643c45198a31146a27044e589b113c6384c7f885b106da193c8768f34898f014c795852b0d0e22fc4558bcf16263bdc15484c715662c245778b0f063643c430583eb2706301c4b68e13198a28cc51a8a371396278c47b85e90b6235ac87686eb213a154497d84c8898f014c795852b0d0e22fc4558bcf16263bdc26389c913be28c44ce860b0bda1bb403d81451c8e26b49fc8abc935b45ec5a08d6b15b12676558917b15fd131e15480530d0e14ac4558bcf1dee3cac4d884c715622bfc18d8b9713660db43278d69007e048c041848102da3182263c9b1180e0aa41ad80531e5614ac34388ab179e2c4c77b88790c16384c7f89549092a131c5618abb1366193c38685010a5a1e243ef873b1ade2adc03f849f1339131e1ad80530a561a1c4558bcf16263bdc603860b2a923fc470989b1055226cc1b6864f08f214b479a89e112f2272c84085e901aa267426389ac9e6b472437580d51e53153c4d64cb18c9e03542408cb08a5714ac5894913855245ec6b390f1172e28cc5188f3d093601f44e5849f1e6914ae57180530d0e019c7958f4d1e521a745e7934f06b63a9caf48b61108a2ae45438b33160a45ec5198a31146a28dc4b789b113c623dc1b6864f05be1bac376852b14d60fac154831b172e42747a789129e533ca48968a869e532b8c795805306ae3ca27afcd6d15f13ca61798861108a2ccca368f289eaf2f44440499d936226cc1b6847901aa24c44ce88e512e6128a7a6cf4d108a37ea7a6c0530d3a3bda795c0530d0e2b8c1a983b71d46230c2a58f4d0d120f74205811108de0a74794cb13160a2ccc5968699111628d44f18d6d2c692e7e95988c3173d) (ReplayFast.packedGroup 6 0x350c54387511382272c5fe8157159e3fc47eb904320a600446f58fe915ea18cc6b047dd9faa19cc0298b2e8b930fd498945138632144c5288cfd15160c8c3ee8abc8a270cb41928abd19c22a2a070c0e100190c0e15d8f8883af50f459981630ea628f20b1c1d714d503ae2d3860f11f2418a02bc05702c6014a02bc7bf27b62cbc0b18057000a0c0c07586931faa1ef43c9871b0a2617246668b328b93001434987930b9229bc407938694df1a4c07180050f2653fca19880f999e222a2e4c0e30f2617240a0838d14de515c0198c41101d29be32c837b101e1e4413894928b930e343c98a6f070d144e3d98fd5060603ac3dd800511a6015c0b180e30f260f74289838d070e0e1416185c914df203c1099492901f2d248ac45c98632334c5a945138f660c0c0758693000a015c0b18ae30f2621bc50f8a2917fa278c2e48a6f14ea299c30c8513110d17263de805702c62b8c3c985c90e0b46b458945c986520c7c55c9541150d144e40786ea82c71efc947405786061eec3d980eb1faa1efc3de871b167e2c6c5a18057251e2baa02bc005168e29cc34980f50c32058c02b8a8f063e21545068a1717fa25d44f1913705521bb4375811f0afe3b8c1d0900480af038c0b1838d1dbe1a4c02b41638d26038c2898163151e015ea7f82c30b922b048878c4106522bf408a801919aa1d4403d849515ae015c5bd41638c3200145a380f505520c7c0b18855141a285c5fe897513c644dc37686eb023e15fc80245c981c60b0c4898033022e39ca0b1c3291f7a286447b8a0d12ea2ff4507896d07d60aa46bf913721de3244220909d02c6051c2734513a8ce3b7c10a8bc102824acc3c88ac10ada0ca47de94ed18f64dd45078a8f030e5572075cfd501c603ac08b8ede81d73f540718c1522361efc3dd80eb001a442c08a85c90e090c0e7ea80e30f7e1ef489085131dbe1dfc1818665182a4b3a181cfd501c61ef48908edf057a515c0028e730066443c6208303196e2e0cb11834910a1144e38d929d2a5d0c0e38d82bd000a443c85b8cb70f7a3f54890951d022a561c181834081d7443c2908665021603ac01185130019434e2d3860f18a5335630785a719aa418a867c62b1001432e34c94749b1b20cc30c85d499d70edc4408cd38a9611a42338111047a008a098c5e30dc61a5409893489343184c62b8e131bb61bac2d8814b0aa2268449c43d98c2628341ec8bfd1bf9329603a8347259249b470d49d181fe376a295c08f0686004c8e28ceb26b90b061aa863f118621a2098c005161101de03a834f0c7e004c03b8d8d0a5604c44e88ca50132032c16084b91f6a334c17649d18a560d3c31f8d8d0262274412e8098a17701d49e550b59302287487387889b27259c8c74489891243ba306c3211b251006342836287ff183434f8e13137a301c4e08bfd13be28944458dfd1f2a21c420083fe98b71a7c4de8c0713822ff462989df1c42387c6fe8c5aa163102c2344d93874a0aa46c945fb95ce2c2459f8c07000617ea649cc9305b136466c88d22a03b01d480e50af8c7e41c284cc34d22da01d441d9385298e0bb26adc053215605fc84b800521322bd458987951ab621b2855c66700a53beea368efb1999429618d8ab8a1370aa454350998c4e211c6bc886506a6235a6adca1f17fa356c599509782fe2cc2846ca5d07d629d2540ca83150229fa5cfcea30816152c5cf50878712515c10c49879c361f444c3404f8586106c2f788a30aea4c8c401927d04d631dc1c583c1009e03ba841c0bf1a1541e64608dca84db09b40e449ad86822fe44d650678d8236ca824c2a9091f0c9c247502987ea3fba707ce0f0ca13dc62e28841107a53ec44482150fbe26b41a08c989e671b4c3fb8db28423171410889ac9e0b1fec3fe80329bef036c1c54d19a30a342a664c71f263130a602c95e4917f30a44558b32900b3bbc40248298a164aba207c0330116103c79947cb960a1b462d48ae28b9f41e457644f3846a08ec414449f805e00b440441e5a05207940769308889f29246408a4483cb433c7a790ba817f02fc3e687b503ca22fc6888e1b1a32205c24f88451bee228c450908310c2113c13183e3053e043489685d8893f346405f8c71022a1f3470d8b9d03ca1ed4688910b1992127c14e95e9117e44b40868bcf03ca20ec27993471bea257451986d11665127e0f280bf0f6a1f346888b9d1992386c68c8c71022a0444085910b0f9622fc824849f1ee220ec21a449f9dee2f3c843849f10be419c2e78e04893f4d1c5e78b1f15c61824782849f2c51419e41d91150fb6515c8335087854e37d43ed9457070a419e1c4844f0812086443480070132191ca0e4cc9917e332268ccd192bd2419a841c8a302822282840c41508d5060608590e9070a060410c506783ca346470288bf1591412645f8f08812302440064f71917e271a68cc0bf18e2442c41d8435117e3dc441587df017e1f3470d8b9d108e2f3c0f287b51a22211477b8849107631c4088810b22161f2c8248e051a32173c0188573070a0e241a0821908de002c42d81b8a0932f3c77b81e5268e04346fa895d166628cc4478a8707ea2a827b8c0bf0f9a386c5ce8847179e07943da8d11108a4d1c424883b18e2044488587cb117e3dc42cf84351c0a04345998df5277e25742358a330da13dc605f87cd1c36))) (q (q (ReplayFast.packedGroup 6 0x238448783f118e528be2d884a2935b024406c93c489c318bc4d344db89b613842e949419156415a489c06f108506ce7d481b291f31a7c7ad482188862082027c005009d22d63058bee89830c9c260489782765042439c5c3112d09960058cc8817b099405e47dd8b8628ba162c2c519bd1ce63058e58831f00140c745bf8b7256e22dec2c3122501e615d8e3880df16f403c400d80de003206fc0df0019036606c800c81cb03940064095812a0032032c065001901a6034800c80ab0154006405180a20032026c04d001901e62df800c809301240064035806a0032004c00900f103ce00480f281df00240774007800e03ba04cc00701311b6e52686d58eae2b3a331c4cf0c6617fa2e3d2eb165913d642585ff0c061b54369821086a71b0446d42a3917a319c7f640a980222dba04fc1f91faa03d43df87bb0f661e4c38d80a9016a131c27a83530b8e2cc4322835720be4f1c0ac8c610546004433181870e7e12543ee93a315da027c56146638fba2a4456182a906363642151d135005a0a8c5ae92e68b8f1e4c3d987bb1faa03d40fc80a9016a131c27a908b06a72b8c787835288c72c3458d869515f90d4ea95835316262cb451489e308c621146b68513977e2b3a231cef711ae44b45968b310cc621b450f8a2917fa278c58994fd1ada59121a9c72708620d4c6178b3110da2bd45718ef7162628a44f18a25139627045e7860b1a9a17a42f684630b623e1c26e811d0946052c4a0899e89eb342405a44d7a23632da263c0b51a1202d40fc87bf0f761ecc9b1863f06ae20ec42288490c4221a477b88d716621e4c599886d143e2ff418a936d07ba3bfa1a6c587159d02d626b80b4859b016484f40b5816a2ccc3c987bb059a0d345bd8b3120be4174289434d8f66342c1a683dd059a02d405481f90f761ecc3c9871b098e1b6c2e7923f20be211c283938f273e13d42e346db8f7a1c6c9598e410e721b6c421473990763f543de871b256639041c28f8b01be378a36dd4cf2235131e1668839247d0d361668b7b113248fa166c7b31a1602d41a682cc886b33445a3434da8da2cca19bd08d14b10b363d987bb015202d459681f90f262cc416687dd18c2295c5488ac31a621302166c7b30f7602d45988b2d0f261b6c16684ab22361ce438d8847193e131c4218319001a0d3410a838d08690b363d98b2d0f661eec05480b51faa1e4c36d871b1f161cfc0bb8175066e2cc41668847193e210c18c834d071a26b4720434d90de287c5158bfd11ee3dc4568433787ba31f45ef42cd8f261ecc3dd81f90db62cc43ee8c6115222b0c6988e46816b02a43dd87b30f26211426b8873016a217c45b8b31165a50ac19b8a2b11ee09165438a4d157227f455040b590e6135c12280b5108a02a43dd87930e360b345bd834d0e7e125425588b516622c4c4368a2513822bd47098ae2916b210c26385c523ce3be21a6c84503f21efc7ea87b30e7206a47be834d0ff6133c5e391f309ed0d36003800b23ce00cc9b9834c859b02a426b884510e6217c45b87bb03f202d412287930e362104164911b1f16120c24a84ab059a225c5b08b3114d62b8c55c809f813e2df244bceef0bf921ce3d986471a150b360fc87bd0e3600c43fe8ea91efe3e2c16684852121159e7d98d0a848b091426bcfb316f50d3606d9466848b02d442280a903f23f543de87b30e36091445b8b7b0c7612dc79a8f8b0e7e16e42de81752216042c76f856709ee491c26b85730f210cdea158872848b21143d991b08177319c2118dcc816b22d442287b3243e217a054c7b3066e21140548a6f243e3702054c8f9057a0aec19b88450f7e3f5438d8897069a48440d28865177e351c68480bb015202d417893630e7e04249d082450ffa1fec2398032912f0cdc422889696f71ecc68545678b42159c9c692e4967f345c75a800c91f31c6c19b88452c92225e3d98ddf1a150cde3de964f066d21863548a7f07d62ac23eecb31150e2ae459486fc886b39049bb8ab2866f3f5421a83370fba0d2462c88968fbb0cdc21a87bb0f661f7446b8d4723611f766b98a6f1a150cde21a87bb0f661e4c47c87dd11ae351c19b88608fbb29bc19b87dc94df0d3481148f98f762cc447c82bb086a07e43d987930e360d244308865119e182459985c71a1229ba47cc4350f761efc3de87b30f261c6ca6988f894df171c6b88d0a91f3592419b886111ae1f76ad28d0a866f0d2419b86db966221b45158ab911ee2cb45508a872356293221ac1f90f7e3f543de87bb0f2620eca6984348b8f3bdc5e78513062a45742e74513999e4db221ac849108e23f45998b31165220ec666838d086907e67ea8f1d0f762cc4ae687dd0e3607e4a4b88f905761eec3d987bf1faa1ef43c98513165d07e6ae687bf165e07e494786ce83f31e4c3d98fd50f761f744078b2f0f7e1ef438d81f91076144e46f88550632144c3a98c0083f307e42e0880f0fba1ecc3c9871b1b6e1b6c00688df14de171c5974a6f89564ffa2e3c85506322f4c68541f9901e1f74002879310a22cbc0fc911f063245620fcc71b0fba36dcae68057000a1efc3d9800d0a46171c8b18ebb1d7207e247ccb4916b212dca8445c78b8e4bb2407c7bb16611f7600287bb0f66573402b87bf1faa1f749478b2d0f262a845718b3116662c4c535936710da186482d8a25143e) (ReplayFast.packedGroup 6 0x1c2c25f87b311ae4bcc2b48808897f00749d384bf1f0624240058ecd00623a2c1a08eca92131a4c370802d1ce64bcc59987df0e011f8e010854b274d0b868ee88cb0b3a190443484ff01721c2c2b886930f2e0d0c660908b24e640840298ec3229620ec89e86e1001600b40a0813b1f164bcc3ef88090e020b843db91148e0323f43808ce48f2f190446588690b3a408441c87970bc202cc27f47979196408441b8d790c8221a42ce908b095212cc3cb8d5d0172199c310870b0fc6235e018802d0dc11f8e97985690a4a3a54404881704621e3a3cbcf15006215cc97942e18b3a232c1708ecb10591bfe3cb85cd0dfe014c58247979662235c3f1905f166606247d987971ae635641ab890915122aeca398a6d1742293a484cb2d20be3ecc5438b330312242455c83eb15de51a2484cd7314d51e5e59681891f6629f45728aaf0f2e0faca6e47e38fc62b7a46bcb33165a062437187e300a62bac56e8ae50f2e3c8237fcb3311ae17345998b2d12121bfc3cb8db71f662cb491f8b948dff2ccc0c48fb31636417c21a86ff111124265968fb3162a2ce482f8b9491af1a64a3a86ff942628c2142c17f160a235c4618b13039a17343938b330b521a6414288491f6614ac37f8ac716c228cc5188f3d139626c415782ad18ae3c94327428591ae230c5898b3303121a642d48d49146628c451b896f136223dc3278a8728da2ae4154831d061e0a140db8d2f213a3e9441448d796262ccc0bf8b050d32235c73d89bc91af3c245998727031216a434c88d710be211c4438a311362194432785090a1a2bd47f38e131e7a00fcb2648d796661a6432386350dfe29ec4848ac68fc72fc444c8f7711ad159e25b8fcb0166404a289d63d278912f62dc8627097a17820c4d3fb165a2ccc3ef81891662379c34988451156217c8458b13000a2cac58289c71e1218fc3238a6b150e2b8c3e58acf055235b44f08fb113bd062643593fb166606248e887df208a2a842c08a2913c622dc1aa87e32c5221a20c4cab927f62ccc42285671a460624514835713c6144c3f1d3fb165a2ccc0028b0521162c4c81c8cbb15e9159e5968b2b0f2e4fec5998005160a422c589884514d60d3c65e886515ea21b4323869514522b3c4f18d6a831329345968b2b0fc61f9455c93fb1666422c58988450fbe0e9469184c1064e289450f8a2b07ba25bc4cb88f722a605240a3890f0ace29340028b05150e0aa46bf8f3f031222a44148fa30d26193a843c9bd1986431263ac63718e9420655c860d150d1f0e46087c2a0eb00c40de9374873333444858cdd0731417638f871d107a48aa2c1c45d034e160c2f082eb09624b4a22ec2ed08ba0bc270bc6950d3e385a2a2c4b70c7613fc27d85650a89117641f845d25a5415e70d83cd20ad324638f8c90a0af1a1470d8c3f034e415c177883f25a6416e2588740a0af386c0d38685187e177c3a0937f192115ee34b857b0dd5408e01087cf239540764258db3114610747774fed9e9e341c0194fcd8e7e1d0c38f871d0faa1f241da80df210d2e56a3693fb258a5372013c2c5004d18b6316884717292656a37895c80ab01544ca4fa984e24f9a7c4c8a111263d3a537ca6f1b313dfe7cf8a86858f212c77785bf058e00ca7bec4cf09f939861a5901c913f0fbc7304089899a133c00886090112031c064963d02a6227a7b8c0110bea1674321957909fe120cb1e940b018d3ace2668eb29ebb1afc91e4f23909e1b0c79144bd8a8e12f2503c3ef140d3d6e19a8fb49e6b450c4384f0f80d2031a6b0c4cd095208024e8c339109e18cc00882c51c4635842e28151134e3bb4019411d8d2a283c5068a17186e330c4f18871045a26c430985af0bda27446ed89b30ca2047402088ff06be4c2a77cc8d1053a3b8e2ce882c9d7744040194eb99172380c7a788a09d5322eca774e59a15e014a72ac8251d122022723cb1f0f3a2caa71ccd091c09115e15984569c3b150c2cf4e0d8d6645ca6f1cf4f114d37366e68137000d3736a1c813701dd37063078b669b6f014c423884516662cc49fd8b291b11238e5988847106e20e494f8a6b0f26027c8558b291df6583c423883710724a7c41d801d048608dc1c48e93266a03bc003804911c535f641b8f5c9ae305548404d4787e650047a74d17941a330c50789b11af934463178b6c99c30c7c154906a99bf2ffc85e4cd18d5e0fbc4454c4f82ba23446274ccf8c8a41d2614ceb7001914ae31a852a8b4330a42ea4545896e15142d08c8d0e8600847cc4bf191322fc2664c63f2345327e67e95e5223e324638e800c8baf175c2f0400380062aa263ec699287d31ce3a98aa492a321344a844f3800a1ed43f886811c3219fc279888c98b32ff470f40278b8a46d427081c11fb5000e2d485d510e204042e9886d0a6a08b447f89a9125a1944327803908ea0354013811b1b561bb400189de8ab3128c72a858a804f16a4328864f0ab2035401385109883104419c8466985f0a742ce882d182b1ed43e287cd1a2130060d18e1883cb21340f24befa0c6283c61b8cd50a6a21b25e9d1711b2e23fc85f8cdd11112e0e1f78e1c8fd31fa45bdc3ed11112dbe465886896bb1a9485986ec95a3301c001909e95230cfc3198e0c92a322bc05d8c671e9e22920ddc951037529be7e695008a6f1dbc3b887e50fc614da1f8c2b111ca)) (q (ReplayFast.packedGroup 6 0xa48488a0d17fa25d44bd85e71666387c71d906a92f700a4334834722463c5a2f3d091141a283c51e897517fa25fc325834705622ccc2aa903107ea471c5c0807b18ba41dc06289050056179c038893312b6250c011816d043a3ffc1b3836f01f625ea140c667150e2d2c1a388530d261ae435e803308da0a040258fb9168e566c7258aa90762101c109912885030d1c35c86bd006611b40ae86930cce2a1c5a58029050242445078a0d186e2ff476088870fbe31cc1c68bd5076221bc9008e751d8931ce8438a3d98e628f2848d0911bab37545225091a0c630266048a42a10f101c894825f08c90a0642983470d721af4019846d00520a02236c59d08d9411e82383aea0f340649a85041878e00a41a3815d208141c62d486191821352645e815d1a9254425a5cb4b064a2a1a820d4d5208135fe96988410c7a35fa822d2d3107e38f478b504191024086237823d1ebd0fce321815d11a20fcc23684691fda3d3c9df81410dc1406696988411aff01d46bf50158f2614043c64fed8b3a0fcc2368fda969700a45264a4780520d1c990863d00ea51949a88a4519de0bb451e838d047e2f5452a82b1251e12cc52385e10b5e20f4037854b0a7a067c438926f14962d2c5124fe7a71600ca7e5c8a31b664dac7774fc999ea3f060768eee858b213c19f82c4995706941a2829d223e07cc0f58fc1266250c48bb80ad19553f061a281a5223e0f145e6871d2c7a4c6a013c333004d3ed63128c3a97b706945ed8742989301d48c881a100220d2c0a992d30576251c06342b3856631227cbca7d0c1e29fa17bccc3031a01f45fe90d3111637f417b8f969f632d0c57e8aeb168e39a40754fa590e22aa27ced3a5158e186c56d4f89883e0e141c18f431c82039439080db170a1e2444088ab0fe208345c280230e42151c7c04f8393620db27c0c73b169d3d0e10a820d01ca036c28c80229e7f00b4017867f15653c9e7f8807d210d282e9238a0a9cd339a457e4f2584de1b7a78ac625096e31ac69d4f09907a1714780c1730e7935c62ce8e011c563be414e87f70066442c6b84eff91723ae470187f71fd93b2e14e83511c653a661db883b1d2b3bfc4404e8b81be008a73dc15d0672190c0088e812b9e1f5ca6b4c9f8666327a59cccfd167257920d0d1a903421882013c84f004d39ce15d83c726a936067b98d81026a47e2709c90d1b991f4e7ef94e51f021eec39d926f0fa6386c9d04db7846a38626bfc4a90bc1163e38d858e9ae7429c376470782aa1c1c94d93689abb2c7430c8aec99130d5c03a8fb52132178408b8c8887a741c405f90990ce601a41e98e6f00460a640ca4d59a2163a226a4d03d1e9d34be451922d114133964268f88999f1c6c3f8878a998320dc4524cbf8ada43843a04cbb800a2c1264ec4b904352fde33e8bcc97e3232c5fb4bdf993a270a23bc4771f9111b614a88d102ba4104236910b25ed2f5e010801d0d1d14b623c864f18ae14b479d8f4297570aec8da90ad1ee9267600886df006226725d0d57107112e6616a8d8c972b03a45d54b8b8afe1a5c37542fd9082457c2e241b5836a0bf25b9d58327892cfe97095829673447c38e963c8a071a6c2814aef9e76193a200d2ad08012b2647589031266239423a906894db002c39182e0942708fc5c54a01965a26f637f8a00932b3e74589486190c22f5a3ebc597096a13fa37fc2850dfe1c6c3eb80b500a61cf439d84b50956593c170926f1213436401890e08faf0a1437f871b016a014c39e873b13ae12d425582e0850b3f0402987d711c629ac5268b2d09b22b8c1428b2a91c71c6c7ef87bb13ae1cec74c878e91af28d44f18a3313962704709860b21da16c47f8964d1e791f5e46089cd01711f4e38d8fdf0f7649bc39d90e1096a12ac01890d905c11f0e88d88428f2f01d47da85e109664482380c34f00a64a3c03a8cbf1f69160e03a85828db3055474246bb8272001a25fc2bd167e08545cc8ede85c31e2c3c7856f0a4902e617086410172217c25f86d90d7626f225fd0ab0c82217c89e864110be211c424886916622ae45828a8728da2bd452690bd21120d3c53540b985c219044348343198202e42cb908b10be44f43808797097e238c9d44797908e20ec845817f27261f0c95893470fae19ec5358237179e2f7ca7d8b1f132a28ca380d08b05c202d437f8a6b20f24e4233fd4ed070502e61708b2d0c8221a41a18cc10cfe422c05c8b31097e027c5438a6b16662ae478083eb0982292a25fc6ff0fa502e6845864110d23304667913d1076405417083430cfe442c70c866b0d020d8c6dc823703121c045598031005a12fc37080b90e151c0659487008cff190443482e10cfe1e5c38580b909fe13f4241885f097e20dc2b58573165a235c33d8f271a19235e424890916611e5e32088690f2e0d3c05c834305c2235c66786d9137b4e4c89e48d785c22cb43208b3111ae15b42b4885f121320dc89e87891729235e598869310be20dc41d913d29fa28c461b944710e22e541c68e5725291e5e3208eed097d19fe32088690f2e13fc1a7834301721c2c33f86931662235c89e8ac891af2e6c80c479785c212d479844bf8c82217c423913285c3232c2ce82e1097e00842a493a6897f0b843cb8641119621a41a18cc10b3a02fc84592732042014c41b883b16e61a3c00e8159274e) (ReplayFast.packedGroup 6 0x26d41cf801701fe35ca1cfc90b122e215450b89e3200a01843768c110a1d06de0db8a4c85cf10c400283c3071a22ec4058a1713c6283c4d88c37180e214c5a4846908ce05140a8829500661fdc453869300060b9c3768612850322ec002834707620af4613840b050224340a880ef000e58f417542f790a62d2442a8a1713c6283c4d88c37180e001421885fb05ee0e7c00183b1057a309c20580cd07060ebc23281450dda2b7c1b68b00875f097c726439f90a62d2442a8a0f186e00145e782cf0862118c1cf8adb182221c4436810110260eba1cfc855141e30dc6038005059e10c4287887110da204c22f42f7941e30dc4298b49179e0d6c15883c307e6118c4368b57073e1ea425182f70a1f2b7434a8ade87e70d6c1e182b1142e278c5068cc3141e30dc4298b49179e0b9c4368b57073e1ea41f984a395b60bde00d899f05ed0fce2f687a900363aac4cf82f715bd0f0e5078c371f4a21c423182e7942e278c5068cc3141e26c4603885316922f3c5868afd15d6268458d42cd800a06d45e78029068e13640ae8643117a35241409091059a283c506838d17aa30dc4d88cc30b2e3e9491b82b10d2626cc4388b0d15fa566c575865119aa034c29642cd800a2f5c7af4281876242c20dac075068e18f480c8cef20f22f5425985e100de4b84885883d05da519429e926f0cf216941c68a47045e283c61b81b50562173a117c85310aa1d345a641b5986e26cc4388f5881bb0b3406e863d251e0f0c83c40dd85022a1c5a58029068e136459980dd10a62d2442a8a1713c628345078c3718d210c411781b50562173c42a8a0f180e2ecc0dac855141a25d45fe8a0f186e301c8359031036a2bc458d90d317de21c44369515267906d642a8a0d17fa25d4818906b142e278c5078fbf1216243c5bb8999124e0b9c5228afd235a0bdc2d68fe3010606d217bcc070ba61cbc23b853509450b9e42a8a0d17fa25d4818906b142e278c7df890b1332283c603905513b6169c6a6869f08f2412c17b84a2845f2ff456d8adf15d6316434f846c81bb2d2c5438281059a2ccc01484d9078e34148488a0f141a301c5fe80dd1fc221e45ce822f05ce2b6c56f8cd7152d0b9e4ba8bfd078e214c5a48347176641ac81882e707ea4db2173ccc310a62d249a98a99153a314c2e9869f11da16c42f489a5099108be15e8957041a066c5c78ba081bb00a45a582cd1a0a0a048488a0d17fa2a1c59980dd166a2bdc58a8cd71546255ca72889081bb00a45a582cd1a0a0a048488a0d12ea2ff450789ef078e2a1c59980dd0c9620bc4198c3126b641ac81891b920861f8483d822f15b623b41ee93530b5626bc89481f50a1d03765a58281059a2ccc0148d05212228345fe8a0f180e0d1c06e805919de0af49a58ec481bb214c5a48c1101ba2b9c8dc8ada859b0a045438b4b1dee0fcc1668b3310a62d244058ef708620b9c46387e693e7231c6748eaf17891f9e1a388551c96283450b8bfd13c6222c1ee8ceb1bda400c54e42e790a62d245e78ef710aa283c5068a1718d226c45fe89e3111637f41fe87e7161a2bf45758b1b06da314c83882e701f240123f3c46d0c272b7c5688b0088db37f47108fc280072a6c54b800315390b365438b4b00520d1c31e807528ca406483c82ed19de0e345ea84b30bc220f4953854b0a7a594493782cd1db23b0476a8aa90c26391c51043f385022a1c5a5802909b20fcc1e1846d0c7a41e2236c34708621f9c4f9823919590fce1408ef7150e2d2c014843109b20fcc3f389f307620af4150840704be0e0a1f9c029068e18f403a9465203241e42368cef29a60e3459984b30bc220f4037854b0a7a507c1f949f39dee0d1c2188853179e42445a48a0f141a301c61b89b117fa28f41e387e7057a33bc02c89f301ba30448328adc8fcf424450b89e3141a330c50789b1180e214c5a48bcf1dee1f9c58e8b0f15da2bfc55589a19dca1a844d047e7942e278c5068bfd10a62d24725888b110e37f476a8aa515362a6454b83fd0fce1f8447690ed135e345a51ec85311a62ccc725888b07ba119c2e7c38d07623e92236c029068e18f403a9465203241e41768cef29a60e3486c8b330966178441e806f17b20fce9708ec5059b28c461b887125310a061f988d10bce0b342cb85290502190c0ae8a87169600a41a382cf0862136442986790a8e424450785cf180e30dc1ad84f709863ec4438886d1baa302422fc60f208d0fce2f382cd00420a04321815d150e2d2c014834709b219e41f98f5f21220ec42e743f3868e0a042f382cd0b2e11b41f9853d0a96190c0ae85470e16008422f84f70ad21b8424f914b1d86002c929446d868e11b42f382cd0b2e0574321870b0a960ec42348409006625ee2ba88228bcf232482042cd8c862f5483c828102ba2a1c5a58029068e1364166859d07e62f5c15e94d2859b0d1c8488a0f186e173c891936f059a2be457e92c115e50b368488a0d141e301c5718b030c1e330c862807b059a03122e7ca0d17fa283c61b8c071d0e25ec2f3807b018a016451e85cf217a2b7251ec97517fa183c8698a3d213e2a6a51ece1f05623b0481886a91cd2242c88b8b0892f730dc5a38aed16822aac438881319aa2d5c3a282b1073e11dc99c45e7998625d42aa8a9b152e183c86242818c86057414086692a26199c3718a871696)))) (q (q (ReplayFast.packedGroup 6 0x5fc2e781630f261f24121823704822cc40cd82ef0bbe3ab20cdc1891f4e2114599883b14d6066c1c48aa11ff62e020cdc84514d63e9c59980cd03361724550419b90760e0c1ee884516660624a6e4163801a20dc39d85cf001a20dc39e81a3002608fc0ce82330472069c0108847031e2114599883b107212c42ed85df03360e249e28aa102c6086c42c88471092489c66491808337211c0c7800d0962173c41b873d034606740d388452ae24d9a065c847031e4a3c00681f91fba211441d81a3034e08cc0ce823f171e2e849b3400d908e063c4228849106e15242aa85ab0fe6173c01087b90b3e00349f9878f154249bcab982310336004c0658506833720b442c81ea801b15242aa85ab25361f7c0bf8845166620ec3c2800d01d20e2c1c483dd071a06168c38b30801b15542d587851302148c2a487f30b9e00842cf87b90fea211c0c7884510722a842f385e1001a0f4c283400d908e063c424883b106e00340cd8185213207222f3c8451076215c42d882d053208e411d82e90a0d173e423928f031d16ae2aa8549108e063c94788370f7227643c5832f260915562b08555162515864238af48aab05fc598884516661a7c2a488491c8e381472c8e648a9315246ad8cfe8a932c4c4238af5159e2114599869f108e063c7d38849107619bc29f8cd7154253f4a9f83dd111514fe51a89e31ad62cb2287c83b106e1e3c3c88e6f15b237dc94d44a3908a212441d823f04722fe41c184071ca902d642480b52535123e3ea8c448173232c6ec8443017111865998aa1091e118452c8ff714622b4a247ca39147e3fdcaca446194d62ae48448db487e72a84598831912b229aa05ac64520be232c42380bf21161f7c41b802f093e054c81d80b50e16205422f83f319661cec4eb90e10f1d117e333818e87e702fc8458b3305ee0e7a1e1ca63148a2ac457e904914fd0ebe52f8ad714822ab48248a7a873f29a4542868b156e292c2478b2685ef29ac5269081166102d642886450026417c0a98b3310761a4c35e8141027e04ec0618bc911fa223c519896f233a02d479542e7a7623e8452542cda24a14f453640bb909a1fc463380bb1bc50a36a118aa6815b0c54599404b8f2215b429f40038096000c1a380ad044718cc7f640ad8006012c16680ad17aa05743198029068e3c5c88f822309561c747568f5f2cc21bec71b40ad80960574001863300520d1c78b80ad05190b36025800302ba00a41a385971e2e12d4146c6331e2e447c27b84cd04450a0645d903c813722ec7998fe68097000c04d804b26421a1a056d11f0956088a050cdcd0c05026e00186330096001404d80a117aa02b414085c1150e2d2c1a382e700660b34153883b1c6e180c349828d00f60a5423283dd05f625e45198f1e859b0284001804b26420b32173c63326421b2471b82cda406534a140c08d0d9a17fa056c0030c6600a41a382808143026c0258853000a000c3198029068e008405088d3051a3d7c1d880ad0503133478b911f044758f40dad583018902b600f853d262902862cc80030c6600a41a380a1018a02b427b84cd167e3c5a056c029096a3c5a050cf170042007c3ea9651096a0a043a1404392fe0ac45c08ec107ea1554818906b0ac23cdc0158043007e256c4d98e2706de088c7ff409b8096000c01483470136028426681b502ae00a41a380ad17aa008c17881a71e2d02b60a88003099e00cc14a84cd25a6055c01483470b320bac2309037105902860a885c10c660d1c166829505ce166427e84f7014202b42a48603105a1184ac342e782ae4c8434842cda92600cc2c982cc8137000c2e0804b26420a348fa809b059b18cc2ff80a109f9026e1a380030096026c14686331c6e170401484cd1e2e4b84175958317aa180425a88370a961cea146c00329261a4c002804b10a6234c9908b4b068e0a341d882bd29150a360028b33062a03765198c690d9e215204dd3210c6600a41a380ad013603746d484cd036b58f488f8f1681bb170431985ff23ea13348d9963d223e47c2025c0030c6600a41a38853078e03742e08d05036a012c05682cd1c6e0a3417442cd8c6636a426685f91d6258f2025cd050b820f1c43582f12b0e33bca728eb125a638dc8cc8e9b171e012a0dac0030c660d1c42982cd19de38dc33b81b4859b000c4298071036a0f1c1a386331c6e0ba4014828da9ca3c5a0dacd05078e21ac1a3804b29262e148438b9d0cb20a349d7846481bb0f1c0019321005227cc0148003078e18cc1a381b502ae0374420883b057e4b4c82284cd187e180c74d809b05e103760da80030c660d1c67780ad01360374776866281bb06d41a38cef01360f1c17481510052000c99080dd0c661b742ff84cd05cd06d616681b485cf58f40cf8f16859b0d1c014887901fd06d6014800326420f1c1a3904519de0ba403886890042151c0da828182f258f438e81aa836b214c7c040ff878e3d7c8108d9c81bb0f1c1a380fe80072a1c5a58029068e037400281b500060f1c2f380ff916227cc5e2888102ae4082001cb4b150e03740da800500520d1c167843109b2214c1668b4910aa283c6038c3713620bdc14083c305ce0f742098415006603fc54d8a9d15321a5400140ff8a9a202c4298b4910aa285c4f18a0d198625d45e784d905623bd417d8b1315ea1a8403e81b71216) (q (ReplayFast.packedGroup 6 0x28c461b8871071a2a844238bcf13623bdc424883b0ca2193c066852f070a515c2168119261a28cc4e58561108a3e9c599807d1fd22b8a04fc84715ea067459888451666026458981df013e17340b185af086200340ce88471dee3e9c41b82f5159e22642218b1f165a1e946c48edd1b0e1f7c280878913b2583a17ac61105ea27244e58c3713c228cc43894cd1c690bd61548611073e16bc262907f21721a8417a8a31146a30dc4f18e67299a3e547e342f580fa0aa46408dfd07e60bd4487896f123623940b38c8f05ba0eb4031409f82c6077c2d78fa7055210c4422800d108e026477b8b33013e3dbc5898ae3159e0e7c7938c5b2a9235446a6916f1e7a11e46408e1f1bfa0fcc4b789cb20fe42e44878b9305ea23941d5816705b10fce4f0846c813f110c04f439f8b5e44e44d9895d07fa277c518846c813f136404c800d033a058c0ef85af1f4e0aa442288471dee2ccc596809f0e4e1e945718b13174e3b74905873900ba3cea04fc099108a00340b181df0b5e3e9c1548431108e3bdc599883716262b8c58f860b1e7a51d462d809f176235320b1c00d02c62c120efc00d1609058e53581630c7e10f20b1c847108a02640ce8a6b073e077c0068b310b5e10c477b8fa7166620ec5968b1302c62b8c62d89cb0baa301402c83f327ee0ec447c41df96c2077c500443d833a0d2441d883928ca01d469984a487e726c461b8dab10da21c4328864f0f561ea407d847b0aae40421cfc44301322c4c46683490b5e2114006819d108e026477b8b3310922cc4567861107e60e7c4ef8a310dda3204056814519f50e7e3ef819d16620d24422800d108e026477b883b106e30dc4d8839f0c9e2cac3b28d251aae2c7c571889d091d0fce4058887199228c41e9cad115c50e7e422800d108e026477b8837063b30dc4d8916a833b3e9c0ce82b11542019c47d419d908a211c00680991dee2ccc424819d29fa28cc18e8bcf12ba211c57a80bf108a2ccc04c800d10922cb44238bcf1dee53f451a89e3146226c451989cb1f4e2c4c5828ae31572182c7f48d6700fa40e4296431d863a20ec1a78fd310fa112a18ec19d108e2bd44248845166651b44248845108e003404c8ef7166653f4519831d146e23dc5188b1314d625744e5897912de211404c8847001a3bdc7d38b33073e2c1455c91a517ce05b403e902711ba2c7c23e88991f22397a1cfd0a50b9a26c417c82fb02da01fc03e8ab9122e0bdc03182db071e2c146588650863b28b457a42f787464df20cec847001a230c0ce8f65179d0a8653185af14c9067618e88c3017e0264006883705ee1f7c0c4879f033a04341db87c11a8a101c5e282a1022244ea0cec099108a211c0068ef71f4e2ccc5508f2f001a026405f831d05ee06243cf8845108e3bdc4248ae3015a067418ec8c31f4e211459983dd07ea3a6455042f7908a211c00680991dee2ccc90e888f033a0bdc9a3879f15c50bde4618ae304671a0c70d8c0f0fa222020cec0bf165a28d44f188c3108a211c00680991dee06741198af11ada0d547288ac6846708cc39380bf165a2114423800d01323bdc5998b1314d614fc46b423391860d245f09623187d067646180bf108a211c00680991dee3e9c599934715ea06741a48be12c462e120ceca6b033a2c4c5828ea7035d06765268a31136228cc4bc831d05f62c4c5828b1f00fa14fc57788b482c72c140b18b308133417c04c416393aa289451986510c9e3b045da40998132058c4228b3310922ae4a3680b9165a06744608ea7137906764228b33108e2bd40068b05165a42f45188c37107620dc59892c11f5e2c7c53596490dfd026604c8dd9165a211c00688451666212441d883715ea2c145678ab928da1d1c58f9649087a29ac7d78b308133191404c834f16de342a04ccd0b0132381205ac2f7163d026605f801302c600344228847109220dc04c8bcb179a32cc39e8793033a23f405a8b30833b0564322819d022a030a0cec00b108e212441d8947005a39ac99b40b5966650ac5948ccc8133191446588690632211400680bf02c6211c424883b13ae02d43c987c70132284c02c8e4f071237d4598942b20de318205ac8cb02c620dc39d80b504724e9c0d4859b001612ea04cc9d7030e19144658869017e004c423884910761f543e481590352030c04c933707e502d64658c8b13ae02fc0b18845109220dc39d882509761f7c05a800b0352128c2308b30831f2bf480d8a6282c700344228b33108e2124065867b16522ae4a7e8a31186e378433d86790c6e212441d883903420d3c03b87970949032e1aa8cca801b211c22f80cb02fe058c0ce800d108a475c4248847031e00344108163833a211c0c7800d1132211459988490ce20e7c8fe8847031e4a3c0b188450ce2141c550820d1e3a0674424883b107220dc7378c350a1e40bc5c7929b17f219840e49337297e51c40fcc069278906760b18847031e19bc065817f108a06742838aa1256620ec5ca9519080e00cc29083dd166620dc94795c727e61f7c3c994dd16610676423818f001a18ec42490af251e0a5c4ce4163908e063c0068899212e058c4228b331092110c723886d143e2ff49a594fc83372ad470b8ab082c7425c4228b33108e05fc0c7800d11322c4c57a869f0f2a06246c440cb90761c02006c847031e20ec41b800d0196) (ReplayFast.packedGroup 6 0x18dc1a18ca68f031d3c13b908b16662cb4526946d09811d3e05c8ae28d7f00dc17d4641907a180c30086bf22990b2e0a9808b019109b601985950d7e5342004c0092b0502e63a780771b4e02e4685874f00ee578a05cc74f0c82422c05c807717ca173416540b98e9e190403b919f0e9e02e479841c9838e0724136826f1dcd1db63058c571dd6352a16fc5a9144a287c51489c1132e278c2ea865105be00e4030476b946a278c6b68ac711ae297a3a0c3550e8103e601c80f901a91d3e2e6805310d61a1a3a3cc37173621c205accbd01691d0603b8bea8e0301dc5f646d98db22cc219ec17f076e0cf20fdc9ed12861dac3b682b70a1a14240fd8b8c8db3230403b901e8d2327244e58c07146635342ea849b19e51a2e51889b1146627042ea80f90ca1191e6688dfd16ed191631391a2828315c4189814118f5168606f93c4891f27042d042cb977e1bfa059c0771c8a377c323908b000a12dc25282cb0166117c2f0927b091d08e62dc82388c2b579486846138a4a1e322fdc173038917e6002841d042643a43c6853d0d1917b6016841f192d170e38e85c3109652422f4c71d1b750afe15f915e8bcf1f1c76345df80ee30f4283413182622c5a2e8c1091b99173e02e805f17191726197878c8b7f455c9888a250c9a25722d5cb130b562bd20ddc8e9037516ae34f86950b1b32ec59941ff882a07fa2c1cabd06462a2a2b3c0692b06031a259c073096515863418e1b0ce24ac495089fe8aaf12dc82e8c8c8aab166427f44b386a2289a082c0c3020a4f120e5c1cb2ae61fd43c543a780220d2c76d8e60847312dc9de41ef80220cfc0f88033038207bc01184b30a8613fa054c08b015107c6008833f074e008c8e784a903de06fca058f0e83df07bc11c81f0874f12cc2c684fe84530e9c1148a208a933c0c6f14545821216f2263d3690b2a166c36c8032867b01dc19e8c4b080a384c97c42cb80ee0b2c03784c71d2114ae03b8fb30c6a1f640098d810a55143e4eb921889f7011c88d44ef806200b41f143cf822a0f3c17543638c2a0d8a262c8c30bd512ee2b984d4894b12dc27d84ff0aca452c7bc8d76894701dc15e82151225127e03b8f7a892718fc1a7844a892301dc8b6448f907a323223ec9e7062d11e63418e1b10fa1e02236c6251d65118636985be88bf008463f445d85763d6a227c34b262d112e03a858325c201ba221c17305d910f691393c4826304c457c44358bc2386c9bf806e8833159c2a242dd80ea0d2c0d2845c84ef01dc5f8422f80ee4d8a100d17b1aca40b20c2c94d26ad016e41e92bf00dd015e38d926f0e810096161820100650036074800d251e19bc03a91d4801b19c41178185004a002c02b866701d200b42dd800500b6003413b84350d26050409a813f1f8a325c153843d083228c461b950305ba12a42ef80c3018a0d5c009443d8c7e016a21ac02d01d208bc02d8277000a00340c2866700ae0094005802f0b7619946f78491253e244c15382dd0c7e0014a818a1f17fa391c59985bb0bc2016420c8a810336063c6638b0714cd106600282f5a9fa2cca16ecb33269a29cc21a8ac1151e2c9c445831b0c7e28cc2f0896f00b20b748cf940284ef16eca4985d12599016e002822f030a199c02b8025001603a401685bb11aa016ca49928f0ba2307441d849f05ea0e24735823104ed0bd61178057030a0014333849f251e235411d824304ef20945a7422f804a3d1c2918721251e08349f982432055016e012800b01d200b402d82c30403106464b405b800a06143338057004a002c074802d0b7652ac17a8277192e0f740a093b90ba2016c9a6844a80b710f4a818a2518d22154117805b16b208042274277800a199c02b818505ea52ac074802f0b760a9c2218693269a066c3328def2a06289463488550c12286c2f0805904ed110e17a844b1c8e110a225ca73086a2b0457e8b471636222c5ff8ce688870bd4a55843d29fa016c53a9379158510f69458a3085eb2d140b18b4327da5214a5a8ccc830b054420480e905ea19bca4d928f0462061401785bb0cca37bc1d9814308ca0ff6055809d0bc10bd600280250016061409a840901d200b464b883f00ae199c2dd8671251e19bc32c83b3293608dc1188e8508ca0bd42ed885d0926234c1fe84ef093e209a1fec60906320d443a78855141e30dca81929885eb04d4232813f005e001424f8355000a234c413859f1d2e3c620c2c40901d219bc947820d293500960748671251e001488d8ea5081200941068f3f22160e341ee82f5106e1e2c3ef818516650bd6074911b251e3a94012813d0b763c1c0fc40258b76446c01780250282566202bc0e900ae0bd488d94c887532e3c1cfc20d251d0bd6258871d1d5a4a3a02bc141251e16ec1cf82f501d24a3c09e85bb277212c402b911b120e4f121cfc141251e16ec2ef82f5805e3ab4a28871d00490a3604794a91ddd077e1468942833b1e8c3d088fe82c72c6457d93450d2a0014585409fab06180204cce2d1fe901de0ce8b3101322c4c04f8ab90ac221147d38b33198e28c461b816327c618fc0ce8099001a212441d88391fa601d464481170bc201dc259868c82c73e9c4228b330ac2331c5188c371466270404c800d108e3bdc90b86fd10e2348c1c683a70752058c5328add069e182caaa958682c70264422809f001a))) (q (q (ReplayFast.packedGroup 6 0x3c1484746598f0e306429e9120801b00342dd84070a4219bc9478665256608345e08389107e571a006c00d000a0f74027842d211e1962338c34314d519660028b3300ee16ec78386711662199c94795370e120e3488588711de6287c32c8bfd111616acac18c6c87b7045c1ed49ff82f6174472448498e462122471cb31017e3cc23b5c5b905863ad47838094809f01dc79c804e867b0d0c52e404f93e22b8c471833d00ce014c582804f0ed62cca471c8e31f6627fa4f9cb1328aa2b8a471c06713e6014c47149ff817e33fc4f9c9f110d61b6408649f18e9e2cc23b5c0b9166202fc0c486d916262cb434c89ed0e4e3ecc295876b110d27b605c86d916262cc405f8b2d00ee2c7c0d78749177e293219ec8c30679013e05f80771156013a4ecc63b19fd19fe154913883db358488d80692b0607b49e2812f23f115be72b878f0f162acc2b7867e83230ca40c843a387460b6a448cdb111220e3471f49d58f661c6c6468789065e208a35fc723232d16b601d86be887718646088d8d0b5a3cda1b5c2bb1ec60c0c4f8421f87ca43d421d892f1722087c1b549bd866a0aec7b183031ed126861ca86e7242d1cde648873728c5185638f883704a2502c19a8614933f01e491d808f0da6198a4cec2bd109a0cd420d8303190637341884999899e00ca4c6c0752709262e38e905a908b22b44224983880221e44c0cca1041a386a4b1c8a30a7a2e8a20ec7f1115a1ed469f841d11464ac41e088370a7a3b3a4afc2af11c9256e5068975141e0aa4ab389b300f632ba119c8b10465255e3c4832f104d254e3ee9582929b37f442341ab87620af417782eb068a06aa1cec7a3073a288204dc84b1176026c77787f921f9026e45d884b21fe026a4a3c12f08d5246e1e38d36921b171410a8ac48d0b31dc96a82131ddd15863428560920f042400345ed827617b2481c20d1c311e963d284e0889718e419a844a91f70ccc7b84207943223dc5068975141e25fc1ef820691f3084c38d8c988df7209437d8826840f0ac41ca8e0b1dd20d9c0d8820691db0b0c33f85d18ba20e2a244c3a509120aa49d642e1aa2e0b8246bc29d1915232e2ce88229183084c1068f43006614549228e8a880f101c74748bd853a0d1423348b58f5a2e42453cfd7257512ce0d282e929790e9e01481ef8c7a0e9a054c63d096602a40f747e78c7a1f9a054c151015122760d282e919fa0e5a44cc1a50fc25792448c7c51a7e151c958486987d22dda42ecf4f11b5092e1258002850f17441c141d5871e0aac1948a33146228dc4b7897f11ee34ac16d83672732110484e843f03aa03f4124811b00720a1a30bc41b109a0b0c3fb8f6d05c604ec30b485b82a600ca42cc07f05f604b400c485790aa28346298bef1725214e1a88065018121261649564908f285c4f187971f7e32e21f9cc690f2e0fca015c02b131507ee4d982b903f521169568d1a823b283c4d88c3710da382408e4841905e1c3418e45578c7a155a41ac84d200233d2410c83512be25744c18963144a0d9c327887503ea405240bd47f2961107620f841d00661fdc3da8821176e15b440b878c90431ed441b878b102f0dc444046179f8a459418b458790963ccc70180331dde341a247ca1911ee28344ba83e9023e1102184ca6100f22b6a174c251263502661848b2f16260ba404c8fbd141a2ff46128b05141e30dc2e684311ea21a4c9a5848f12a62cc2247c5c11fea1f14247898d0c6620dc38f871d013d123ea728d0e86132c4c03b8ddf0926014c5678ae3160a185c05c86991662019c05f8aa1165a161c66c42e9813210c41ee946d1fa201e41748b3106122cbc249874e86132c4c04c843128da3f441ee807905d22cc457a8335086655a457188552212283c1c693b685d30cd415d8067077a2cbc7ad82eb05d255a4571805929ca0c246084099962610c440b88410132123c58287cb07ba51b421b8fd110421a6403c8067019a2bd459786511f1e1fd2420c81715c60c6459880b9165e0c8c1968a8716722932410c3dd189a3f42247cb13102e2b8c04c8b050f961a642478b2f00ee02fc6ef8b2d159e35b462889dc891f0c8c1968c250c322a1c526848f1465026640b843100a62cbc191832d150e293404c82512bc9205e16e8493149a0cb4597481586460aa4507896d05b6286447b8a0d12ea4274ab38903006e402234ec7c1159d10660598b1f21162c4c0028b0515c6106405c85ab166206bc4558ea723f9106657180b9166222ac0598b1f0d3a47f2122c7fd1ddd02ce03b80b315c602e459888ab1bf60912059c07726c602cc03b9363048b3f6468540b39a162ae48458b31092629ac6918a2b11ee0e9403b9363165a10647d980b304891d563aa8a4c8c1b2c7c05c8ae300ee3d4c6f28f7f069e29343068a6a8feb1a546ed445391720a5440b8de2889322e42098415089200cc22987f70b2a20aa224c413082a00cc2ca87f508261054019844922163aa23fac8b90fea1e5452647f588261054019859511723d3c385908b165e190c36a47f38552219a21acc3f00e610d23f3c1f11c4600ca3f0c07104a22f323eccc011fbd1f46284864e8f8f0d4474647c195221e9616285c48f2f285c4f18a0d17fa2d723cac29d2a711196232881f08d11e060d18f0c86870d0c55c44d796d6135a1a1c74f00ee4d8c3c082f30e9e) (ReplayFast.packedGroup 6 0x8f409c80fb0cce233c4a380ee82732cc407d908b0cce2ccc6c4886129b903ee59885ab0d1a362421540cb808e0034065877922160e1a065c077001a011c1778eb5019603ec09c85e1059a18dc0c74139895a04e4011418f8c7601dc1d4804d1d6a011c2ed868d0a3212ec27d40fb80ee003402382ef07522c140658eb5057a0a9c3908471009a013c543805904060b3459885ab031e0cdc1068785004614a425684fb0e7603ec8d08a1b14d503ee26187df00ee3ddc5998a870b5e2cc44438a33146236246c589cb12ba26c4116937b0be61944389807d01f62e3219bc72117b20e1a0c7c00d031e0b36200887d1c3608341c3418f809a013c03b8eb5057a2a1c0c78f771561080e03b8eb5008e1f7c03b908b009e2ccc4b486d9057a080c4b58bfd11120d0c19b420380ee18fc15e804f150e080c166919f1a610b3610186d9057a013c543917514d5080e03b89690db20af419e40cb80e6003402380cb0f0a43a2065c63f00ee003402382ef0e421e3c1cf801d009a1f7c69d84d70952386c31081110b56032c1018b330dae050c94d888715ea2c4c29f8ace840701dc782847310bd032e03b8eb5057a2c140268047009e01ec06587f1045e33fa065c5ab0fbe01dc4328b3306aa0d5c44383af078628cc6b789790c22288a026c047001a01dc2dc8f070196013410180df05dd080e2dc86271a76007403b8721090a120ca0f86030bfa19cc3108873011a15d436e404d819601dc2dc8f07008e003402680230762080c16682efa23635d43e142cd80ee032c02680231d6a1c84256851909f61cec2668e388407012475a87210a3251e209cc83f223612149f9404d80ee00342dc8627019602841df820d00420134752883f22364fcc5c787b109161a3430185fd07fa1be4431404d80ee00342dc8627019602841d983bf077208340108f0706ee080c02640a1841a0e0c1c3883f22364fcc5c7848b0141032e03b85b91e0e189c023800d009e2a1c3ba854b0ef21ddc885891329221f0c1c390e900462e14737823d1662032c27d85e1099a0164316845f14d6196c6368a1b07fa514a065c6270b7201dc25484830c5a17f432d845e808f0034773806f02720834166883f2236011c31380cb0a96008c69d84a9096238e2065c78916e2146469d8022808f04e4166911b107e0034773820d00de011c3c48b710a32008c31f8d3a808f04e41668375001a260c166911b008e120c09c80cb107e0034773839f041a01bc31083410c761352023c1390efe0b3488d8657008e12a41178e0481971e4c0658139041a00340278a8700ee0bbc2b888a91c3618845998b310b561bf455c42ef82721dfc166838106ea446c41f800d073e195c02384a9095a0bbc43590b504ee0dcc4598ba486e701dc36b8577103a3652177cb310db202fc4a086d70b45032e09c82cd223620fc0068ee7073e01bc065863f0f3e01dc17783419d3a152c29e878885df24d450e42cd80ee00347738139041a0b341c2811700463ad403484a2859b04e403b800d1dce01bc75a820d01be01241dd80228273003477380770272080c41f962d2235080e75a9571071504e609c800d009e2a1c03b90e9059a008c1778243170a39bc7ea8383070e2cc4346883f057a37348458791141625a46158b330686423410142ef9dce32843c5912125624acc41f872100922f2209cc139059b152c29e878c827300348748ee700de04e43cf92b30d1a0e0c6508637223639bc50e85e082730034773806f00ee008c09c87c324ce30d450e85e10c6e1a3209cc00d004651f441f8e6d009b1964346400d809e01dc006837d06fe04e475a804d2ae2037c166870905de284c5c286830682184a177c00d06fe013403b837d1d6a013c09c82cd0e12037cab882ef0682422c34685150a961e32177c2cd009e00341bf807706fa3ad402695710092037c09c870916620dcc9b98b331a2a1e343c9854b00460904177865914d6265477d42cd80ee00341be804d12261c3475a9571160a01bc65b80df287201241b983dd009e2a1c3cf840708164fdc1668b3314d619fc57a42cd8c4e12f41d888010d19013603b8f070b76003408586ba801b0034026809d1dbd0a867908b12813b085488582cc809b0034027807700de12fc5008eb50e420dec0268627084e1c243c884850916147c2f092cd0c064dcc36e86f9013a37fa026c07714023ad41bd8721097e013c02680bf0802284c1a0887926d6453a026c07714023ad41bd8721097e0f740278b31009a1e443c787df0e121e4c20f94dd166501365988a01097e01bc026800d07ba1464242851f26e62ccc31f8e9d04071404582834314c60a8435482032179280625f806f009a0f74027807722361f0c50087870712289c43e84009403446c25f804d07ba013c5008a13144f01a4598806f150e4f1403d8a6b1bae2ae250dd01b1571284e455840094032804a828e1a940312fc026800d0cb2446c037804f00d24f1422f813d07b62da232cc671166112fe03b8f76894701bc1ddc63f1a650ec63138d32809b01dc15e8eb507760ec49fb8edf009a30a21ddc00d00ce01dc1ee804f0cb220f403784a31dbe0e341dd84bf0fbe1c2420f8b33111228c461b82cd18062cc232cc077057a3ad40278f07292236f461493c5027a19643848a01041a0dc486a4a0198321e342a591208e13)) (q (ReplayFast.packedGroup 6 0x2ce42690c0813b00345a18afd2ad242e203bc8b90a923bfa033c011067e00142ce86431e9e0b2c38584ff0222151c3f3868e80a718f4252404f907a20dc7d495d0801b013c596800d00ce08bc3aa404f8e82013a006c9f1009e0274006804f097e014a006c0b315c6013c00691a11665003605a8b05001a2a8403b8a87017e0b040274077809e01dc5fa804f0172220c05a86e3001a2a8459880e5119a5832072cb05016a019c0068aa114d62bd45968ff713be40e205cc04f00ee30cc05a80b916662c14027800d154201dc54384c5017f2cc48148a6a8173080c02740b59626417c02740b380ce02e459880b3009e02fc26c8d188167013c05c8b3111861b6400685df1541027603b8c2c80cf2b3c0278077247d013e05a8a8701ca019c0738ab1001a2a84027809d1666335c51a89e301f62af40598077177e2ab40cd8d6a81cf039c599809d816608bc04e40e7816a2a1c0068aa1021a3b040738a32821b019c02785aa81cf02d4543810d0636039c0068df512f240b40d8896f15420e3c1ef80b31d8228dc0bf88f7218d05fe0068aa106ae07ac0c38de8821b039c53540b3821a03ec073800d154202d45968a6b1572512c5268f67016631e204ec0fb0831019e684806701f6342a033c09d1af2039c03380b5150e05fc55c800d15420f7c07d88ab166229ac59684c1149902760bf863100ee027455780b903110276033817f0c6201dc04e81899aaa2cc204ec0b5150e003455083df01f6039c05c8ae714c213045214067801a2a840bf88830bc6039c05a8df5150e039445f8b31017250ac4388a25145625bc4bc88f7045e50845308aaf06360b6c033809c82ff003402780e71542342428341759142224c77740b5816a3e7c5718f9f01ca03ec59680e7009e00345508077157216ac57a84190c162ccc2838cd9177e0d32086c0e7009e043207dc285045e013c07d80e7021b00349b340fb9b860a12073c0e7017e03ea073c077069e39142488053009e00345508077138e2b8c05c8b3111562ccc07380991571039e0738b0481f701dc1a78b3110ca02e431f8ae281cf03945998699035e2b8a072c04f162502d6295804f82ea18dc03b8865069e19c436c404d83863f6a006c04d001a23340278b31017201dc2f58ae2801b07e40278b31001a02d402680e5166616aca3a8a31186e12fc073404f809a04340fc804f150e03ec15480b5001a01dc05f817f11862e7c43f8189160a2ccc77b83dd111e28cc51a89c11396278c57a85af243a2c4c2f58ae31be21db2026c04d157104360fc810d0c7e013403b8c6f157107e603b86d901f60d0c4b481758e9e1b6207dc04d157203ec36c80b900ee05d44b48a6082eb1b6405c807718ea2b8a07dc0fb02ea1c04535417581f602fc59880b9009a01dc52e916d155d03ee0268ab901f603940068a6b1d4205d40d281f91ab62c120bac34900ee05d443240e7817200340738ae482eb2cc405c817513b22b8a0bac0e51a1618ec37f413982ea0d62072c0b5001a22dc205849e809b04e405c86d901ca014c582804d0e4e02d42d589ec82732b8c072c04d01ca2cb43a4822f1499039613b800d1656013405f8b310f3a02d40278a8700ee16ac0728b3307d633341d2916d14d5039605f8b31009a1c9c459860c809b10c40728b33009a2c7c6e180b2809b0394599843115c62c7c05c804d0165039605a8af5009e2a1c0728b310db203ec05a817f11063bdc582835b0b5e04e2072c04f150e0fac218823d146628dc4b788f701ca29ac18d848881cb03943a7800d0926391a072c431009e2a1c1f580e5047b02e402780b5001a53ec57194fd04ee16aa072c0b915c628c461b886f071a2df453582bd1fa502d612280e5047a02fc684804f01690916122823d050b02fc4f842458c8a08f668480e51e61080e45b8d7883f300340c48b311c8e0a8459940e79b562b9a072c0e701ca2cc20c7d583265d039603b8635233e039484180bf1fb20a12073c74f01cb01dc072800b0e3a12c424993631f1503962dc8077237e560c072911b0b7207e2072c6270b72039402494391f6a175a072c5b900ee46fa065c2a917d1013605f8b30801b013436c80b9001a2b8a04ecaaf14c20c6c07382f70b5a018c48c808280cf047c1f48f34809b00344f8800d01ca013404e8ea30196014c0338b33009e2a1c1ad8a6b15722c143e58138809b22ac80e804d048a3d12065c0770d26063c0658b32831f0034029899481cb027475180bf001a106407d80e5001a014c5e78b05009e2a1c1ad8b33027202747518ab882730aa418d8cc5172e16446b48a33146205b44b789b10ca2193c01f81230902239449880f90746035207dc06714d50396006805300ee1a4c77b80cb9bce22ac02688a4813b0034086886b0f76238a026c7fb26e5011e34c8b12801b0034023806f0b7602747204047809a011c3ef800d00ee3c1c06580fb22361f0c06f80492ae203943c18f05070604e433d8621076651f432c4139871a2ccc77b81390d06362c5984139a5621a3207dc0cb001a01dc75a838121d2032c03b8eb507021c8407d878f0a3214041d480cd02722c1402680470fbe1a345098b331dee194c88988868273032c03b8eb507021c8407d878f090a18dc2f08059040503ee06580771d6a0ddc1c0804d008e1f7c006804f0f2643a42a58b850046) (ReplayFast.packedGroup 6 0x2f63da88ad083a1fc499588811ec602ee4b1853d24a101de55c80e500ee027402a87f104ae026c20580bd093a1a4c5358005160a02ecab48b31163e2a1c57a831f055221545078a0d18d230dc4d98973202e25d46618e21299a1c443d686a101ad039602a8b12817b1fc48c68837186a102c773809d184e06ac05f81071cdd01de02a8b1315722a8404d8005160a01dc05dc5af15e901de04d8005160a2cc403b80ab8d2a2bd203bc055013655a43f888bb013a0014582807713be3c5c375829d25e101de4d88651186e2104438835f136501563f8809d00aa22e483380ab017a02ec03b800d1172378c5978b31150e2ae45508323040e3c5c5b38e5d28b502f645c84f2817702ac3f888b920ce015405d8eff106e30d405e952d001a2ae457a8a87165e37043108ae2817b1fc445c80bb26e6165449f40bb81562ae40068005160a1fc445c9067015601549c68af50b5e2a8454382b1165e027458f8b31072a0c8c05d8f4f0066046409980bd16ce28845078a0d22aa1ebc3d68975198626cc388871301ad02f60068b2f19e2516a05dc7f1117202ac02a8aa1150e0ac404e8b1f20ce2bd45988005160a091c05d86930d4e1aac4508b77106e4dac3c993d90b7e034c7f540bb8fe222e402a8a8715422cc41ca8005160a419c57a85af05620f7405d870d104102ee1348005160a1fc445c906715ea16bc598936b0f221e4c2808edc8157112445c87f11a5e20dc24e8de302b60a5423580ab22161e22055c8b90fe2378c24e815b05021b1402a800501561edc3bf852529e2002c1a881c681570a5445c8824813b027445c871b0fe21ecc3c480051046165487080ab20e600cc20f95a6815702743f887b301561c6c3c4800500ee02f204ec0e501ce107405582130fe21ecc35f80a7017655a438d87890a020014582880b013a106c20f837106f62d6c019851f0ac6208c44a87c30b4a01bc42a8a0f1362193c2318ad11e21027666d80e501ce107405587f10f661afc38d87891182029c05d9569000a2c14a5090e10a76446c170856d25ca338c1c2806525aa20e41c693c516a6215403d8a0f141a30dc6618871013a2c6a073c0ab0fe21ecc35f871b0f122304002840b117644bc613849d297632fa05ec7b30e3602f2072c71b0fe21ecc3c480ab000a02f639e890919b502ee38d87f10f661e24055884b1f96039419780bd0fe21ecc055871b0f1202ec42580051dde22a407390e12b4d039e42587f111521ecc055871b0f1202ec072809b0ad64e346bd93a12b4d02ee4258baf0d7e084c01985c51dde02ea072c0050136039429c85630bd21492072c633104e097c118829f002213f427f84cf21c102f605e88268177147c2b595830c0d02ae3d98cce8147003404d8abf10961fc40028b0515aa2c646f988ad168602ac45492d51ee62a9c574839510e216a451289c10ba61254ad380a2815700344258df3115a2d0c179809b157e220c3498eef11360a34123807914a629c4a5a88711b0a0c9c9db8a250292051c4c889df12de3e54375857d1216241447f89891e96100c13f40a7801a2cba02ac8b9017500c6022841b0586213400280a7005a00c418b955304ce0e0c1c58055021203ba018c08f014e0034022884d000a00c420d88ed04d64b542778eff169d029e0068b2f0586001420d80ab014e03940228f1681cb106c426833f2329029e64b80a7050d02ae055800d1e32011620d82c3109a011418b80e51c9231dc13381c5008a02aa072c2c308362134022831701ca05ec1338379192d0396161841b109a0114188833f01ca0b0c20d838b109a011418b80fb01ce225c898927d25aa1be41f140e788360b0c002802f0062039c0e240fb8586106c1c5884d062e001408680e7288203ea086c84d112d03ee006884d0586106c1888317226249f496a845b06a50396161841b071604244268045062e00143ea80ab01ca03ec0e28eef001605cc0738743005e3c24303860109d6134a07dc045015604243ea884d1dfe0b0c20d8311062e00c4aa9826f04c2171408688270e86150407d859f09d2280a086c2e50a1d03ee2a08ee10b3d03964268eff0586106c18b80e5038a09bc27792d481cb2134161841b062e1c7c78040ab909a0b0c20d833f0621011620d82c3000a01142e88382808b011420d82c3109a0014053826b25aa02ac75c84ef012a17dc38e8ddc8157003442682c3000a106c02280a704d602cc13380ab070a113496a86f911b502ae002810b1b99029e64b8219003a3732022c41b05860014053820f0089029e99b80e6808b0b0c002841b13fe46dc19a80451e9e574c10480050836022c0724045811e0b0c20d800513fe46dc59880ab25aa029c1618005083627fc8db831902c201ec0228855141e283461b8cc3021a03ec57b410d80f6001458290b9162503ee03d800510e236ac1c6872519061fdc09b8032808b00340028b05166e2bec0b18b190b5e3bf44e489cb1362405c328864f0f461d8c4d98e21008a347a053c00d0c122d245ac80a7094902ae00682c3000a106c4ff91b7063201ec5828693027e3bbc019833b066a029c05580fb15f62afc5388d23144a272c77e8eed16b103ee0028b052ad221545068cc31dfa2ac46948a6281cf0e0c483838a81cb0f6c0c08007190502fe3c588c10f1102e603293c4816b0034451885d1151))))) (q (q (q (ReplayFast.packedGroup 6 0x100634a876c86831aa41a04001855a0002039c83300e50f6634f83d8817f1afc05f42df85be0e9a0a7c335029d0a8638e82a084d322c413443fd909637ca1f4c01d1aa50f4632586e08787192c34643bf8c961a3a1ddc64b0d1103ce32580f2800f192c00340ef8c9603ba1dcc64b0b950ec6325852481e3192c07843afa82e2c121d4d571160903860708b04874719bc582439f8ce62c121c3c67716090e063308b0481c7038c58240e981d22c121bfc65f16090df628b8b0486f719d458243798d9a2c121bbc6bd16090dd635c8b0486e71adc58243718cda2c121b5c66b16090d7e3348b0486b3199c58243578a422c121aac6c916090d4e2918b04869f146c582434da21e2c121a4c5c116090d0e2dd8b04868316bc34840898696022219ec63328990cde66d8fcc866754f4a8d432f8b521a2a193c411106907c631e81f0863f0cec20741818b8a060204fc09f01b10016002899c863714c42ac42e58b521f42170c9e713590b7e3218c48859b0cd45d542cb9d263cfa164c5430fc50b1e01091d482eb212c0ba42c1866a0daa150d2d30c290a3645d8cf485171c6c3e9428791763f22142c8bb1ae109de016907484e716e4163426b866617d2134c3c70515099e8858cd284af09bc4024245919230ba11ec8b1194908be01086f4838336b40e042118b723ed2107c34b113904162c1810484130b242b042079f2e041a101c7bf0b1d079645681e48333066409b41f9aade029a086d5df021907aea2d80a683bf2ff461241db8cca2c120e0c8ad0bde05f20d5c08f058a17142708d111fb6070460581ab04d209c441f89e709161e42033ce231172019a0e3c557096e18f46358d3b0fa906e62b99131101209c418b41af8c0e159467c84d28357213c047833f0625066e38e871f012906260478c0a8303560c05c417f9ff63b02006c00d295505ee0068f8082e70034a424163801a076a0b0c00d0c91056e0068a52828f003458c4137801a2afa093c00d11b104360068b36820f00345464105801a2cf207dc00d11a5039e00688d481cb003456a40d9801a2d2205ec00d15d102ee0068a7081470034428409d801a2c9203bc00d169d019681a840d184101561918e4a809700343ae8055017601dc0258065165e220c4b88005160a202c598800d16922b8c58980ab1a522b444ef8a0f0dda1bac42a843910e2289450f82df1382265c48b93290c9e26a47c384751f5901ce3278655024e488a032c09d00aa02ec03b804b001a2cbc59895691a5229ac78b800d165e0e9ca27404b809602ec02a809d0fe2029c03280a300e6513a051c055000a02ec3434073975e11842fc803280cb029c03980bb00aa01dc04e80a3017a2cc4006843129562c4c03289771322283c42a86090c3a2a845438a6b159e34e480d8d2d002241f205ec09d00aa02ec03b8073014e028c2188b1f13ca2c4c543874b1a062b3c1d38ae281472c7c218874b0d39027e3e0948080e70274035cf17014d019661b9446809700340028b05013a015405d80770f26012c7378b2f2ad22cc44368a251452272c63489e310aa2bd478b956908620c645898b1f2ade1d2c85c80710fea2b3c03d90c2809700340258e6f0f721edc3c980bb00aa01dc04e87f100ca2cbc002806b0c12027c04784f5248e1e447c680a3290201cc08892fe8147212c26784cd247611f204fc6cf01ea2cc44368a25143e2a84006897d12de10c41ca809f014637d4a55894314d62c7c3968c8e814709748de82a70145027e1ca84311066027c12e91bd014735fc81281f528960d9a04fc005160a16d42db8833072a173458f8a8717d229aa035c10d086201ac6a140938c5201cc778406b811e212c6f9800500f20cd403891b50576226c7c68791248e181c22185c480cb39bc391872100ca1c8c39095831cde20fc3908723107a1fc4425806b11462284777826323ca015404984f5020a4534278882a812718cc282406b8fe2015405d8077086239bc025883d107e1c8c39080930ef6212c3c9881d00d61b4c4548577271a133c04a86010c1201949e281090606350c05140938126036405c406b81762cc40068033103a207c3be804b0f6e39bc02a8077013a1fc4035842129063c62035c00d000a2c143c9886d144a25bc50f87210e4620fc41e870d01ea027c5928aa703be2a34072931100d603345b9409f8f2621b45128c69285e00cc3908723107a212c30480bd1136027a05ec77d0e4609cc0e380e7021602f2073c6092282390ca4040bd8e461c8441f883d00da2dca025c7b71cde1e4c03b8055013a1fc405380fb175e161c05e881d01ce041c09b93730066012c7738213107e1c8406f838a826f182442586d3026e16e491e89c30c02094c2688bc72b0504de3049481099e1f740dc404b8c121fc45d7884b01760154002937300660844454821300961e44245848509ee0d04a4040fb814e0154ab48793017601dc07d810d9662041e46f942e81f7029c02a95690f261fc40028b05109a0b0c96a841b0d26039c4368a25139631a442a8319062201ec77e8af481cf02ec59840e5801a2a342da85b70b5220cc21894b517d229c206bcfa31b2502f696a86850a8a3bba03bc00d017601dc59740bb8fe2107445687b51a7e02f41e480bb181d02f645680bd0f6a10743f88005022e0f4411d8235102e499c3908d152525) (q (ReplayFast.packedGroup 6 0x2ff42a48b3316562b3c57a889f0ab21fac7ca81291bfa2e4c10e8e1a83270ab44af41658cf62c4a031c06b14d50056035867b007a2ccc0938015130e13bc9c9401580d619ecab7803d0e4e17345998127130e21dc1f283e105560e3c00a8577079a28cc5188a3712de25fc47b8d2b05b642749cc836705ee05940c980391292247c0314577962e11ee3a88aca87c301ac33d956f14be299c30e8c0d079900f601e80a685270344aba410387c2348201ecb1f157201ac33d956f08f6040c2af934716260a4c5078aa114d60e3c3a682ab197617344b689b3032234ac16d85b70b6a062c7d188e7123a00f42bb8293852617722bbc967071e285c50c89e311ee1e9c8c7844107c2243c2bf86970ddd0a4e3a58f1700ee22b45678d1b04e6045c3fc829318e2209201ec1490079157e0258076899323a438c4037871e21545078a0d142e123c29c896d12fe115c7cd897513c615ec16d8be7006e0fc223dc103108a01da094c1490fe9040e59980a7157201ac0948c8514d655bc2e6847b146628c451b896f12fe23dc55082ab07ca0e3c69593992a8a0b6c1b3816501a609247b5891712aa23747cd810288f719ec0948c85008e3d445504129966601ac33d856b09b204a47e780a7068616e42d2956f254e55a442a8a0f141a26c45fe8cc318a637f47068e5f0413243c23d89a3099104a60948b3283db222c44383dd0fbe2602094c0a7025219ec2b58f17041207b2094cc8500d619ecab7856b09b255a442a8a0d17fa15142ac8b1310aa28345078af504b622146618bfd136216bc72f812918a6243c4d1855f08f711ec327456d956a331454145198e4214643c445258a4a03a494d456ba89e029a2b4ca0d17fa50fc211c6a915e90c4e38d87bb02f501ae86d806a82bf21341888313084645fc0af81e10181158e9a5943e85cf2d0485e8af880d70b9c6bf898d20ae01aa2b0c2bd1f123c146a24559a1ca221c34c8af08a5731f458943cd8a562cca173ce1b20ae029c03a83cd05cd152634a869915fd151661290bd15e1150647e853f984a2c4a227cac3065a295a1e6c3cd089d056e5b28e29156d04b60ad8b5f026d04a609681288a771a6c5bb43e787ce21a229cc329143223dc17b88148a57309464245298d26222a237c35f098a2f5414d87b90e0e11ba293c34f0f1d149607185211da20ea2291c29d117607fc1f9452186a61c843c4442f918e4efc2178e1d25ed131e2b484c689f7054427d451d997600440ae86431d02002489a8115077e1b1c2cb923689ef3a0408a84f68703146c4df83808a3720fc39083a9071113de319801123f613da1c0c20d27e6101c1c0949a8a2f084c3fe878a89e718bc27943e982ba0fa420384c5076656ea1f4c35707d213120dac493093a01a40da45058f1230d41a7802289e73f6c28e40af815e44ba004c15d0c863a0473e84f300110f2e4438d4f0dd5090614e8c71118e0f2a0f9c01122fa09040f944fd8faa055c1da846489f7023427bc6331d2d090e0a88dc7011a090caed814289eb0a5c121953889e7190c08a8e8087970f2c3e344f1950e2dfc05343f391760a748978e892b3904ee5068bfd0d320fca058c3cb010900268c98008815f3b2c14e8f24814b22c40ab8cbb0022573c0578c3f0046021424e854309fe13e494b8837107a20fc38e80b1014a344c09d93c489df08e4029c01100a513ae20383848473189411c404d909e180c18b85ff009a1712274c84d114a33943fb923a8977311c25d44d78b8a023ca1244d5866a448a269c021003a0efa246c5ff091a134a262c35f06e2008a260c4fd0ae644ca25fc59512f503be46888d6809303bc024429586be0dc4011829b11a23a244168407294d0a3e14a8c8b2a9d08c6118828f156512f61fd890a897743742ce93a687ab4b444b7848884af12dc12b863d20b9095e25b817a82eb22c46d6841102ea095c18641c5909618cc04784730cc6554c1ea40edaca243749924091909a22ec41f871d0e3e026c19380ed038a0242256cc8d053a327439d44a98c9e3e3c376425d84ba12c4969825d0a8e0f0c9e9810b033e0602252cd7b286a3dca03cc33500f10246048831682ef1cf439d89d712c2151c43e83bb003a042c0d481770711128e5fe89430ebe221a1bfc4ab010a055c429430583b60e1c1bd85e90a4e579c011856305320c12012c3490586213c6ee91bf06fe515c012837925ea076c2678252893f22041bd92b0893b1c7c70344938e3a36920fac52903ea1dca248c38708c5122e1d493c4890b01d48de8737202511f601180df030111ce2e289530c0107d60fa92b1070507063cd879911fd02ce45681c10c2e02ca238c58b0dd501e603c91b5223e42b21bfc3a906fe1c74421445f91121fb422f446386f6008a230cc1928ae04e222fc89f18ba2dda22dc609134e03621bcc37906aa00ca226c88106f6303a221c8c717c104ee09d80f08873208c3fb8f6d24762dd2215c87d1765109e45c8de2884331547aa8a50810315442d784c9134a24ac0408c130ca110762648061124226921b2c9ef136220cc418877106ca195220dc8ad1f82070220cc67d0faa155a15ac2b51a3e01ca207c5c5121a4dcc72041fb941e07ec506431d8b520c72206c2a71bea0edc74a411d8b5e283c08e87a1202d0c862d4900710e1056e50281070642056a201cfdb0f49) (ReplayFast.packedGroup 6 0x28d44e089b113c6174c194c64f0dd611d428584e5063500ee59582e5001e049c113857b15c616a4405870f067e18647de874b065215fc5198a31146a0cbc4e0895d1362278c2ea81650c9e1bac01d850b0b16018449089ba8aff16a4443888b19a23d443f584370c8e1bb449789e113be270429cc9b10baa03e41b642e58af6089c093880b00c6003c5078a0d142e301c4d88bfd13c637f429c8aaf156a2aec55b82e50c3235443758797170d11c650b89e3141e301c30c8d5108e115ee55c822700c6003c571857b0a722c4c30c90f91e2e15a61bd82c08a73003c031822715c628345fe8b13287e15ec9a38b2b058628345fe8a0f05e6222c1ee853917fa221c3f5889f1bfa330c57a89f30b4e15a22bdcae30af6127c589457b9b5e28322b4c9b3008301046f54227844e2ae229cd2871e2d089e29c833f024e202c031800f15c6089c2b4946d1422127a113d347163e089c2b4cf1708771f04a2742279656221435286a30d3e1fb466e8a87122e25941918d03141e283450c897511ee1d341138149215210ec1548f368a73018c9a5443b980e42a4030843a86d74cac248412786d6018c0938ba900ed10a63dd8bf3022e1c6c3c58789046a10a225ad57f2a91127e6818a8686d7029c55c800f00c60dac5898077165a538457187531a063ef45438a4d091e55ba1b5cab9141a2ff403b806316664fec0938db5067e432c0eb8aa0867f018c589430f955e186455a4209877a22020ebc49f070e30fa031c0a71666018c55c41ad86920dcc270406380c608240d6833f29aa1ed4462800f03ae3c5cab781ab061d075e03181ad03ae0daca6a875d1016283450c8bfd11ee334412741d185560e3c0e88d2a849f3f445508a6b229222241279544867f0cfc1b541ad96662ae403188c50ad21f1488282e7035a15ec30d84b515420f946da8a3711ee14e4535457ba1f2283450c8bfd11ee2a841f28db50fbe29acac988248ad3075c1b5820900c6003c2b48ae31e2e29aca27857b0c1e2bd42bece23080515ee2d4934721f2283c2bbcf49154115a6104856900c5009e0138f168ad33c5c47d944e8aa716a4aa442098412029a211c7eb1e6d08261048b32867f53543da88c5220a1c6c5f984231c2a0cfc70c44a78f1e0ec411f84a684132ae4031836b0412535427887b50eba2314405800f220a23f46fa855307822a1a2a9c4f1131e2834571909314d62a8429cd54504ea3b8c5674423918a36dc44643c197fa25d46688221a0624522104cb33150e2ae4031820904421f141b581d7118a003c0d68df507822b8c2d49093096a2b4c519896f0846257225ac7df11962b3a1e0ca0f078225b4211c70d0e7a2f745504209950e08241b581d7001e06b455c8df509e24d1c47e85e315c616a45358aa11366250c2c8838f12ee28c44b586ad0d5e0b6c569805d1e6d0f065078ae30b52543c535433f847e26fc3c784a707610c3e42a8f170c123e742ce80110982208a110d4d509e10826599800f035a13c4180836b141a2ff421194fc83af441403141ada9aa018a075c50d16f1018e05380630b8d02864de82cd0f9e12d48884063835a0284075807700c6123c3ec80c7966618ac9fd8ab9154229ac0fc8db5071e0aac519808f067e004447880c6835b028410481d700ee1f640d6420980ee028414581ad814223f403b87270b8e07340d68b3309e237d49fd8889146628c44b7897f14d62ae45438aa1061e34ac1c78220835b018c0b7c20f00ed0286075807700c605bc3dd871b035a082475e80a10e124dac6ee890d100d02863ec836b0f7618ac1e08e411c321a042e28e6d107602821e0c71b25620f0425a9023000e519a0b7c5c701d605bc295c2c3250e105c201416f8b8e2ccc9fd816f00ee003c5718dcb150e29aca3682a9111228cc1b585a912ba1c3443c8c010e7905be0318077041e171a075c06300ee05bc07580a72ade0a844de87cf096a05ea247d5e5034a34d4089887b187e2f6a075c0a71666003c075836b15c615a422a41b383aa283c4458db512da25fc0d940eb80ee03ac007836b04121f7c5718455141a2ff48728af481d7003c0758aaf15762af45589063141a2ff4866836a81d7018c1738b2d06d6136407542e7801e2b8a0b7c07700c605bc278820f025905be053816f1665082638d8d451c3105be55c836b00c613640078ae302de03ae57a85a920c61aa45078a0d01d626c45fe90d317061fa4104416f95f249dc0b782e688f32bd4a36816f111110d61a483730bf9089e222822708810fc62a8855301d50f8666f9062879b06cc6da41ad857a0ef4481856e834f0c8c70541658b523c6a03fc6b300fe0062035c8591a01018ea7080a6807b069c5dd400f814e00f4007806300d62cb427792ea80d736c43e28e1b047e3c32031c67b001e00f4a708db10f8a11e201bc3df071e215401b8a0f142e123c29c85b70b6a25fc4f1857b035a0fc200ac4b70c7a10d2007cab9007a00543e2855702ca018c00a8c85166600f43e2806b0cf655bc1e6896b141a215430495691542003c6958493093a061cac1932f0e790f3633d81ed97fa14aa0b2c03d002a1f142ab8b3302ca321434c806b0cf600f4ab7801503da16e4567861d10aa28345fe82f51bba1c7425241ed8f8a0f34ab48855141a2ff42a48987166621f40f643cdaad2215450b89e3141a))) (q (q (ReplayFast.packedGroup 6 0x4dc0a38b33017a041c05d869922f616a41548b970b2228c479e820102da26c4327836d090200fc09188e71252020a023c03d09e2011a020c173141900f605381270032015465a812d0076018c007803d15da2c746ae85a91f7a283c6038c390ba500f602a803b00c6003c04e8041155e2ad4549830f0b5200f41de82bd141e3684506409d803201541ad828a8083006402a871b024e1ed4031800f0082520406c8aa124c20bb42b782030e76021410a84ab02160602020c1270032015465a812d00761d744058063001e21545068bfd008233442d4809d150602de34c9214813b00ec093801900aa32d4096806310aa28345fe917b1625015601d81270032018c00780e5013a029c9f28b33016e015406ec1b906460c3a02ac0b706b601542d48b65156a2adc53c869901321cac79740b78eba202c06e81b9061e0ac457180b703a9037642a81970d322ad454182b101b903960538b3309e21d7440580e5032e06e41878cc5146631a40e5c1d515c5065e42a8a0d17fa01042b685a902e71e5c90a40e589e21d744058699156a2b7c5418a670552075406ec3eb016f0f04506409d80760064031800f059e037409b8147166602f404e8173020e2a8434c85a922f60ef415e8a33146227044d88d510ca203940668c4d1dbe515c62f842d023204f40cb85d5016e016418c82ea832f182406c85ff0b8a133428940b7946625e44e08a310b520cbc2ea810d0b5a02da06ecaa1057a049c00c87b504120ef401d8063001e011c18c812d16aa0bac1e78197077658f439085190396206c719944e808f011c031800f01ba0bd20eacd031625011e599803b00c6011a01dc0a715722ccc0938019007607540eb83e51541075e173833f0c32049c00c803b03aa075cab78855141e28344b6897f17fa29ac550838f079a3d420ebc2e7067e18640938019007607540318aa103ae0cb42b48a4c83af21545068bfd1ea24d2c1a4884f06f63adc16082cc83ab1ed4292837b05864ac41c4820d070e008a0dcca7d0c322a0a01dc063004a00ec599410182920e4c220403b80321d74093880b00c6003c01d88fd15c62ae40808b1280770064093803b2ade21545068bfd28da1ed444487df0d7e0e1c1bd80230a0a4ac4106851a80772ae40318127003200ec007880b15c623f4589875d020106be41990a1056504065438aa1093e0c8c1588e4b141a1a94021cbfd12ea088201dc7b50a4a0ef460c838706f6545a00cc0a700c6003c3678b330202010c00c81270076202c031800f035e07540dc88552ade2ae4393832d03ae26dc52741d78d32163a0eac0630076010c55a81d510aa55bc19689b7149107560318101003206e60f68a0c835f2b7c5578a971a8228cc63488552ade0cb45e1410182022cca0c9c9b10b52193c086850d032624c2080c35b0032049c01d872710160b9c19f8101165504362d48c070a71040634c85a90b061a644438dfd15721fac668857f16ee2154838892f141e03e47c1404380c6003c3678019024e00ec031800f00862ccc47e8727101601542a08a33146228d463489b113c6215408685a916261a6419480998b52358c612405595be2abc53e8a970d320152021cb33003200ec01e8a0d17fa018c589869929f9010656f8aaf22f629f201ec1270f8a215418c956f025a448c2a3894e8033018c00c80258d960b9a00ccb2b024e202c03180250e1a00f400c80410692213c6e48b3315722a8453585071fa2075429481ae80830064173803b024e202c0318b3315722a847e8856303aa02645354019807a009438680190692377200ccb33004a00f40318b1315722bd4179871710620b9c9a5845f2ade29ac42a801921e2283c506896d17fa434c5c18dfd09ce37ac1d09182807b2ccc01e8041004a00ec021956f10aa283c506897f17fa2b4c3b38ab914d63afc1c78aa08087178c38b870d024e1f14623812d10aa283c5068bfd12ea2a1c0218aa0807b2ccc031803b05ce0094417803d2ade215450c88f7141a25d45fe8a0f12da1c5c4188b1329fa2a1c55c8a6b28da227c351903105ee4274273404196660b9c03182e4807b0af41de8b5b070e0dec01e8c10804b0094599403d807a008a012c1010076018c020824d2ade21545068bfd004a50fc3499367035f049c01d87c5035e20fc4f3873b095e0e1c4c241af8692049c01d87c5060a213c5dc88430e3a066c97a81af01c20ebc0dc88270532118a012c1d710fa0092126c03b06920932020c10105e60b9c031800f085655bc55c8855141a330c5fe934b162637f4443889f15ea27cc3f5804120a910ae55c810100760b9c22f81270f8a018c0078563146631a442a832d0856264c1508c4688570c644e0836b0856257222fc03b06f61352080c10116650bb641f8e3d2235040655c806316260b9c24f8a0d17fa53f40318b1305ce127c0318b1305ce0b942f1812710162a1c5068975141e1a9435183eb064642a4444845f020220cc79b41018fda283c8548323143223dc50b89e3180e1a94351845711c20e1c1bd8c110ba612640118497020208745c942e595722c4c9a594fd146631a424f424d909e0a846e4403b8076029a113d2d32c7a0bb2080c149020235cc2238441136a0934485403b96662ae4172857b044e049c4058063001e00ec5888ae1164218647de858f8b5215fc2c1ca331462) (ReplayFast.packedGroup 6 0x2c445908a85164641c42818f9b08ae2e2c7c288e511c2243c492827b0fe5021e42a8a0f0b5226cc4b68c070e261c445de81650322173c8384037800a0124ab7801914d632ec0078ae515be2abc53e8ae1055200dc54b803f1cb5012605380190092079403b408180321b14a5840498032157c00c88af0092212c36092cb20ce128404085d9084a477c0998c1f289d020600c8049007e01da030c95b14f9012600c88af00ee441478b944f0022190c2ce8e01098254c4213802f084900fe456858680774c8c5d740358d2e14ea003c84d0d8a3d3c91d92e2800b029c00c800f000a001c01a8025133e5202012c019115e4c3a003c0050032003c003802501b200fc3dd871b007500fe00c855f000d0096457803e800f001c002800f00323e4c3674007806a00140128019109622bca6a92cb20ce3d5c003803d8bb2477a01ac0050032003c06c94d51f2605ac30792a8800b006401e80350092001414540498102006401e803500c2106c02482bb109a32ec5078c0705ce16a42ea85d300b2125404e85c527ba1c740cd93c5112e042c078406180c2020601a82bb0032213401e88550632447c04090d1137a1f3c04340818576579469a848f24f2044ca70883d18e222b439a894e80c3003c00c8cbb006a0bcc441897105ce0264023ca1713c628346618a0f1362301c55c8af50a06174c34a931f2336352c2d884db010100ee023828a806b00f401d828b003232ec17385a9007a00ec3dd871b059e0d6c1de82bd0a2e15847c48b5b1fbe3c140198855033e30443c4851f0a2a283c01a8501004626c407a8061122e24b4834404790960ef42079490807700f401d8855063204b410781a529c21f8498d8e2c8077011c00c8cbb05ce16a401e8f93141e283450c8c0712ea23dc2e98495162600ec4568db10f8a253c1648f6280772cac55c85a9150e0c8c5968aa12896069c080803a808f0064023884b0bc632ec17385a9007a3e4c1de82bd0b862d6c608805921460afc17e81a508c200d44218b13019a1c3455c8855142e278c50689750b52283c2818a87165626c422b86510caa26cc34b850d05662384487892507ce06dc17f409d857e3edc88840479572027404c801919760b9c2d4803d1f261c9c167849f141e283450b8c071986278c2e98495008e202c3e2894f025a2bd434a931f1a9613742d883f10635011e5438a1713c6283c50c88f7141a330c4ba8323008d027604c82e7007a006465d83bd057a2d6c838885500b2283c85189b108c203346518af48133006401e8f931625011e2d48c070baa174c4d8809907be0ac470581010b5a26cc023847702da00ec264404782622be440c804681332a645528695171640e42d8809880770ac47cd89ef136225fc22b89b300760e4404e80d301a2033c1b08d1f0f3214da04ec6550ed20dba03ec32310aa286447b8a1713c628346618a0f136231a44b88adb08ae1a54350931f233604a465186eb0c9e01f42a8850d1a3e23844738b7707ce08ac11281f7126609e4488839101a9026698f919b025201f420e40478b522a940988af9056239fc2969054807b00642af803d003232ec0078047109a0aec024807702fa22b420d8335079e31c41dd85430871012600c8005877a0012023c03d003232ec0078049115a018c0238a9f156e2c445708a850b520ac404c8d02808f006402488ad00c632ec007804715762b945448aa3285e16a4158809997f6283a023c03d059e0b9c55c8019197616a4456880b008e50bc5078c0701321cc42e94099997616a4603870f13660ae42e9849b056e23944dc83650a160ac454181650e96285c23889e30d262a046b98db302921f7c0fd40478b521d2c3878a9d14ee340c1918a0f142e011c6084063877a0af41048c7127a6042c2304049807a006465d800f00922adc5888b2315c22c84542849f0b520c8c5078a0d142e28646088c0712fe26c44f7845712ea278c47b85d30a062e2c0318c9b153e040477a85ad05623e6c01d88e111ba0e445bb81c11a3e1f940fe876e80c732ec19185a91822016459083bd057a428c23080cd0caa328c1b685090a1a2bcc349884b24ae04e489583dd0b5a1d447854049807a0b3c00c8cbb001e1d1458b8abd15ce2cd454581051a0616a43879071141e285c3a58047980e115c85489b313c605942e981af093626e44738d73123a321a01fc68106c500f6a6a807680770ac408189fd06d2034c0dd40078cba32ec1de82bd1c3208dc942912b1832107c00380488033029c01f803d0076049c00c87b500c6003c023809f0a0e2a8402a871b02ed015604f8f16808f2ccc00c800f00c6049c01d803f2ade2c4c42a880b0eba0104571403f814e2ccc55c803d00c6003c01f832d008e027c9f88a42808f00fc01d80190eba049c405800f15c60cfc2d48699008e0f946a08cd9013228c429884e51362193c23a854f0a222e242c540478d3216a40238a33146228d44e089b113c6360c2ea85d30c9e0db428186eb08ea3ca407c40478d3216a46688c251bfa221c21b89f90ab612a2020c6990b52010201fc03d00c6003c01f948101b2027c0508f16807f00f401d812700321d744058063001e21545068bfd19a200fc2d480b7067d00fe5068bfd141e26c41678adf184a35041ee8a97189a03346518308807b00ec031800f00aa1c9c01e84f1008e)) (q (ReplayFast.packedGroup 6 0x1c9c65d8431013a2c4c57190710c3216a402f805d10aa283c5068a17180e25d466189e3006a1a4c0418a86806b32ec5c5884b0bc622941ee8034810718645c585a90ba61d446c1808280c32cb400c8077000a2734043809d0466220c03089712ad213c43938a6b197621545078a0d142e301c4ba8cc313c62c4c0558098813b00144588df50816103204cc6eb0b0a1d445c5843115c6154c2e98ff1150e020e376809d200a052c43389391276248c4cd8a2f0105018600c807700c200144e682330c1252041a880a509ed018600280191162021442585e300ee273404384f1046629ac65d8855141e283450b809912ea278c82888a51142308c1ee91df1bea15345898035105e16a40304035980e26cc57185d31fe211dc543809d05f205b401a4099800a00644588077139a3bbc20982910d26285c4f1800516261bb40a2958c810f00146d6884d116210444518575010e4c8c40181891ed9021e00288b1067210446d6884d114615d41fe8c671e0a0b8c09a826706224514234903f0f1e14f46074085909647948f08eba80332ccc002807700320214150935f1ce626f40cf87cf06ba58f2042c0050032020600194e080a30d244d5401980322cb2023cfbf0dd61bb45c3801720090066975801900ee0014a7095cf0921006659692eb002a01dc393801900a2011c9fd8b130d32221c5198a351382272c4f1949f1da6004434c8ae30b52021c3768af5028a18cc6af404780a200542788047219628cc7418ae280a301dc3dd871b00a2538400295cf0022127439d837f0956502a028c0770e361eec0028351002a006427880810132573c008849d0e7602c4042837f0956055c913958300a22b34ab4800f006621544df8a0d1b46085a04cc0810d3213c403b871b0f76005400c948110aa28345fe88870fbe1e249d0817a810313c403b871b0f76005400c800515be0264ae78011093a1cec1bf84950956560c66a8af0802b020403b8421002a095a04cc01908f5020603b807d89de5382027c45129290126047804909f640d44cc4049858a18cc2e28b6c808f0064589403f86a6076a01ec005076e0e1c1bd8b850046083414b8195070100de002834701fd00ae59680258ea239ec5674019800a273403b400f8b5239c2002c005007a029a002c037003200946d881170056001465d800f01b20eec01f8e14807b00dc00c80251b62045c3e288ad0056001400791051c3202046fc823f1dc63e7436092cb20ce013c5e64025814e00ac00786cf007a00ac007802528c100f6053802b001e1b3c0238037000a006465d88af1b72385405b8047003222bc015800f28c2212c965803d20cd011e015800f0d9e00dc00c88af1b9500ae0538ab90056011c01b80191b62045c3e2804b000a29acab78cbb1106003c02486e30776215470a8a0f142e0d6c01f896d13c60154281889105522a24540819280ab2b9403e8a7c808f00dc00c8db1022e012c0028cbb001e079420d83bb01663852015c02b157100d647080988057001400c956f10aa283c603803719760b9c2d485d3092a0c4c002801914d655bc0248855142e278c65d82e7141e00ac2d48b2d171600d4179907100ba140c59580471f3626cc38b88e5121e091c77780a0806b001400c8a6b2ade012442a8a0f180e32ec17385a90ba6125401b872706262154507907100ba285c4f18a0d198625d45958035150d00ae002801914d655bc0248855143223dc50b89e3141e25b460380371976220c153883305520aac15682e7096a41c428182d50ba6125402a8a87109a02ec5c5802b048e09f421f83dd1656011c144808f250e17ec10540bb806e373c59a4055803200145358049197655bc42a8a0f142e278c173850305561d740c986930d2a015457a80a1838a538202ac049000a29ac17382a900aa2a2a024cab916260064050884d05e625441738019197616a40028a6b115e00dc6e58aa1055636e41c6956f10aa283c5068c0712da25fc4d98cc30aa60b6416d829302ce017402483dd259622943498b2b0e2a2bd447089370319028658980a105cd02de3dd871b085238643fd8235094d028600c8cbb0b5200dc4578db9071a372c0028df514d655bc42a8a0f180e25b44d9855305b6017401b8019115e36e41c680051b9637d4535956f10aa283c4b682d902ce32ec5508a8707be012204ec69b023e1bb204cc92516ee020c3f94055803232ec0028a6b2ade215450b89e31716283c60385a90ba641c402e85030aa6286447b8a1513f627bc4d88883054e20c46fa82ab055a2e640c9802b04fa1f94223843f0dd20f7440881f50f362b22015c4e700560a0a01ac2a90a06301c2d48f9b08ae26cc47088e5080224944988083241a219c01a810c809325fc1b480d106ce25b442a8a1911ee110421f814d049224e44aa88dd1f36074201bc0a70092003c01b8055163e0b9c02480052ade2154507803700ee00640028a6b197616a4025841b1be202cc2bb40378032157c01b40879716174c34a931f207216c46c18f40806f006465d800f0da20014535800f009200dc0dc82a9061e4d1c4d98a0f039500de00c8cbb001e220c0028a6b0092026401b85a90bc655bc42a8a0f268e26cc043803f1be902664b8956f10aa283c9a3909b1365021e2d4956f10aa283c84d89b318c6215450b89e3141a25d450785a9010e) (ReplayFast.packedGroup 6 0x2952042c0051551005e2dc801700c6101c1aa808481071ebc45a400180022c7a00bc3a300c6526c106839f0045005634c80ae8003001403085cd002a000465d8a6b16621d14596804b268e540c7238a2514561d3478b896f18d223dca2788552ad209cc3fc8e23150e0aa490485b70b6a005c55c83a503222c1c8e080cb01fa062c06b40179176020c897400180ee001400a80610b9a005c5988b1314d62ccc55c8001074a3c5ca2780bb14621f04543946d0dce331205dc00511de2cc2042c35703b5005e01e801500c217345358b3300023c5ca27829d0c4a01241a88ecb1ac2004436f81bd0acd0006589934b2ad22bd442a8a0f141a31a461b896d17fa3884a9e89c51bfa23fc00b80010b65005e6618bfd1c1a530200ac061002a29ac03b80051662012c45c8e47002e2ae41d28f1714421824a27859d1c023d3c310870b053233dc42d40179e2e0a14a27401580ee01841ac8085007a2ccc3a38a0f289e1d2c55c899114d60e945188a0710aa25dc4058f17039a018405d85b9002e1d741278015150e51b41548220802f1b8c2e68e47002e2caa05dc59d0c122ccc57a86a92a620bd433e81f0816f23bc55c40859e2e0214a274015800a188c161884f1e463d7494d80330b7a105c10983830ed63ad45d68109002a0ec415240b38556305a058cbfd07d633144448c5d0256179479b40ab87d61222052c78b02d2209412f829e802f02ac5be8a1f17fa33441d28a2b11ee265c048893912ca02948c78017029902be50b89e3141a2ff45078c3710da1e4c1e540ab843a1882052c965139e23fc8c780f70c3e16bc3548650812333441cc8cdd16f5018603b80a7289e2b8c58f8061012255bc278831914d611fc14e80ab014a22ec208884d1882465494491d28157274406c40a5807a2ccc048956f09e229ac23f804901220184535956f08fe2c4c050829d15ea4d2c04185a70e5e277c51883ca81430b4c16888f51b1902465718b1f00c21b2c048809d90aa283c61b8a6b007a348c55c409180c229ac26c86cb1016027465d804b268e00f47238e25012200f204ec43110aa283c5068a17186e2ff44f1803d138a399c5898b332a7a1e5c7df8dd31e5a1bca048c855141e30dc73389c5180e20cc15682af201a174a030c061014d021e468815d1f763ff42018012810b3be4041c29d06a207ca02fc3ad00be0772031c0e31cde1492030cb1f289e01843a686430b3a2934008957909fe133468640618c86167478b80112af254c427f84cb1a1900f60028b30807321545068cc317fa383442b403790aa00d65688a0e802b0dcc1a48600800b001400a89cd010d006619d8222802b029c00c80051a3a005200cc0a7007a00d400a800500320f1c6d88f16803300f45268b33000a006401a8083002a018c48d803708622a1c1928b130d32392c01c80608107000ca404063800a246c4638062806b029c5358035010a00143e2803d010636c460783c90a8e1cec7cc874281072c4c01a80a5010900e654b869910aa28345fe88870fd637f46128a0f136216a4838884706da193c3cb8457007203aa00cc01901220aec002833101060014463836b08860f3c2a583ba8107020c002409194d600640438b13000a231c3e2809d007a024411980a08123006404380ab1626001446387c5013a00dc01e80a1082236c40488c0f0a8e408c1dc94de8157001400c88c7010e1f1404e803d083648945898019010e106c052c005118e1f1404e803d01432cccaa18aa0813b394c0024099909e182422d8b6d011e0cec0a0900a810f029c042cf17007b001401e89cd010e001400c803d0f8a43dc14e80850131021e0028019053a0ce40504085800a231c12080ae807b006401e800516660904291403d803200f400282450ad501865448e4b154500f60308af5000a006468e80a7010a00f4441808715c64d1c543818314d5021e002829d118e0f1c1a28c1b117a04444e9813318e20274217403d810a029c0028019123613c4543808700c2006457a80051a3a2b8c307875d10162c4c9a58e4b20c62a84020803c813b001446380ae810b029c0028019010e006404e8085000a029c441829d118e0184ab48037163e2b8c57a834113e601ec81a82411ca9028600288c70142589460740a1800a231c6764037800a231c01b409d814e00643da800506720a744638e8921ee403c2338c0f0b32513a043c245289d02160028d1d0031020e1e3935080c3001400c88c7053a020c04387c521ee01840428099800a231c3e285430435018600288c717521f14030912e810f001400c88c7048215ac042c049015d020e04d800480c3001414e88c7182a395487b82710b36303ca534037889a1f342484019814e00560028061002a2734798401580c2001400c803504d222c465d80150776044401b4061800a006401a826917c622c465d806101060eec27a80228107001400c803511622f8c1a2826708261054019840b078e588c1e78115107e4cc4ae08bd11d9a3c144504061847a001201ac01900ee00d404180611659020e00289cd11621044426832711462ea49914061803229ac0028077139a018423f80352ad2215450b89e3141a330c4ba8a0f180e08cc3938cbb086202745898ae30aa63fc454380ab010500d65968005003222c40428175000a00644588a6b00c211fc03b89cd0466)))) (q (q (q (ReplayFast.packedGroup 6 0x45420c80cb0032005408a84190b3a004c371805111a2544c34983d1097e15d43c98e2b10da287c5fe888b149a058c5504019966600f400a801314d6045420c8aa105560e6c6cc8959143e061c4be801919662b8c5958ab91fa20c84a248767016500667fb8a312a2600643498314819f2a84a4c88f28197032c5558aed15fe3fdc1834051822a033c0898aa1285606644c8805107ca42143d9929b219102f611d823080a301447fb8991141e28c442a81990e060f94aa284411b6a1fb462e8275040a1f7c6cf931280a32a5c54c80bd1525004e0538b3314d6049c0098051007a2ae45718af5017b02f483140d19fca08a2028c013024e005408a8727007a2ae45718051159e02f48494051957200f41b98051150e4b444b79095015502f64778a0e810b2b8c3078d288027004c00a8115010a293436a88d12a2605741ba8377098a08bc019408581de4acc1b887d50529004e59980a7024e004c04280bc819f049442a40bd807a29ac7ce8128810b004c09380151016167408b812301a2034c06780bd010a03c4831838f0365048e535942b022a2a847fb8991141e28c442a819907ca36d421f87df04ea0dc49774117807a045408b811314d5045e468859d1462544c3498371098a221c3ea87df03b1004e5358015002600f41a483730bc61b8c5508ff7146250fc2708ff7146225dc15588fd150e31748188ce11229004e535803d022a0054099813911a20d241b981410026048c42a86091542269c0ae82ab1fee0e6c4bb8a3106e213140ee829b00b2030c03d962f02c61f5408b4141802a04540a0829d002a23448978e5504e2313a099c13302830dc43ea4139824e045400a87b3026604d63d9871b1e26336a099c8d11dc60a6c2624131843e10fa096c123025707ac42a412982462152093c359002904965358123941e044e7fb8aa0813b1d9476e40178c3a34a200ac0a71626005c04e8b33162600f400b801515c6186442a8115235a4d9c5358a0f186e21c41c6822d08620f6430c8c07142e278c5068bfd0e4e399c0918af51c5e044a00ac0a7002a2cca091c80b0eba43cc29985350dd6174c34985a50b52048a00acb13002e005404eced3013902de05b8a0e802b2c4c00b8ae3002a036442a8431007a00fe1ec8af4802b00fc00b8ae31626186442a803d142e278c5068bfd141e30dc30c829d002a21b41a4879310e20f2c1c68693024638bc0928a6a8247018c0ed835306ae446c275403f807e2c4a027ca97010a0f6454c403f802e29ac550803d13ee2b8a00bc0a71666005c01f9569157200f46948a6a807f2c4c0278507002e2a8408a803f00da048a01fc5b901ae28345fe803f00da00f45068bfd141e30dc0948127022629aa094ca0d17fa283c61b8699110e52945358901159e18743cb41278586213c2dc8ddd237e1c740cd8069091500fe4ea87df110e2224349869907ba0e8c0319115007e0bba00bcb33007a013c00b86da817f1d5c52640179626045402785070862005cab48855154202fc051813b096e0d0c8df8f8b107e1c7419b83a913ae06a41d98388817f12dc21882f30586101405f8337024e05e4287401794d62ccc0278507007a2c4c08a806d02462a847178017024b283c5068c3717fa044e7338b2b150e366c6cb811311fd02fe5068bfd0d3225346124017822a01b400b8b13022a02fc5198c69024704a442a40bf8d321ecc38d8c25110e58041ee87df186a02fc0d4898b1dae446c1da838480db12dc09b404f94d600f40369569009e34a455c406d94d600f45998115009e035c092806d02562a8409b8b1302461e4c3ea839f0d323992091c125097212c488d849d04360a6423e406d822a013c06b8125025a21545078c3702462a8409b84b9096201b43c9886c80db0b0c2dc849d0436025414c802300da1682096c5b90c122db42528483026d049625b86251e2a1f543c08f0d004615540f39624809f29ac01e829d022a049409681350262028cab48855027212e4258911b02822ccc0278133073e1f520a0c7b3196e127403741398262049409a811516660d4466d956910aa2834096829d026653ac1ee84fd09260e8c0274131826a04540968139097212c49598140809f446c959829d093a086c09883a90712515c1c29573009e08620a0c629028e050459941478faa261424e818e828318a41a88157036a11941cf879307ba21b450f81df162504e608a81378b7218a482e8d3b249504d60e38114826755a442a8131802a2c4a096c1c7154204ae7fb8a0f2a4e2152094c61d159d049608a80df0249049e64696510faa038ca7f40df8586101419c84fd093a124c037940b00d245149e2873b01be12e44c241259542048e155839b1fee283c42a86092ad2213c2dc8125011e12940918ef0824b30ec091c05903b9045e6df882481cf039c76441158002029a089ce631202221c44486a30979043e4cb9215024a1942002c00509a50436002825c8213001428e4067800a019a083c0050785040e00283be8203001451d4031800a00c2022c005008902d600280b481ff00141ed40fd800a49c207dc005273503e6002810e81ef00142c040f1800a5012075c0052665039e0028a1c81cb001407d40d7800a039a06ac005151d034e0028ac081a3001453940cf800a2baa065c005168d02f60028afc817700141eb40af800a) (ReplayFast.packedGroup 6 0x140098a6b002a11fc0534015800a13c418c88bb0822012c018829d188203ac07c829d11760a1c14681ff28fe0f8a009c0a714d6004c002847f2ade234414e800509e2313c3ca8d59201d004e0538a6b002e1c9c002847f002655bc2788015005a011c59982f315c62c4c01e956901422bd4567934b16560ffc79e84df1a7a1ce43af906c808f001418c84f12ade11fc00b802d002600540b080470f661c6c14e840512ae4a6c04581511e9a03240f0873c808f005c016800509e2004cab7847f002a04d2016cb33007a001423f84f11c4655bc76581bf002e573c009804f0432004426c8015053a55a418c880b005a0b0c2028ae309fa014456889df1462011c58940518706325c95980e906160ea2016c0170e4e0014ab78431002655a44058b1315ea2b8c9a58aa101423cf46fe802c809f2ccc01e87b30eba136423f80150e4e0a74195956910162c4c57a8ae32696028479e875b1a7a0f2c6fe89e913ba27d486987ee808f15241e54019941e3fdc0278a9c802b0bcc06f81c7002a2ccc01e956916262a847fb89c913be28c48298af5159e4d2c5958d3d1bfa1fac48789270be2138c4ed4015838e037c14e871b0f66336c249873d093a12e4a058069034601bc4c29035042e0b8494d85c90029005e002847f2ade13c403080a9289d004e0538013000a13c418c956f0446021a009c013014d00563d98b3a802729ac00284f1109e55bc717808f0026005400b831908fe0064589803d10162ccc55080fb15c603dc7f786991b160aac2d48321143e043c251809c805b3fdc51889df0eb242cc0234019858a171414e808f109e0de43038019201e15cc268856513ce209c3ea80e1030100664e8884f058a171404783790c0e0a743ff8d7d09a200cc54a85e70485005e0308015800a55bc278884f0632023c7b98e2f1af615c48078f7513ce024c0098379063e00cc083829d01d6371a009d56f09e240d4032847f14b50016053803d1016004c65d800500a2005c08a8419000a006400a4005807a004c00b88b90b0e0064a1586c114d632ec08a930f1bea00b40678cf1000a05646498187018900b600986c11172161c98795910c5e212c08a84190b122a544e14017802629ac02581151016005c01e956910aa32ec39380b3162600b457a4017807a004c65d880b002e00de5898ae30c3200da00bc01914d604540368acf1626005c55c40c58faa39dc011409b90aa283c61b81008033029c00c80130136112452686d502ba22ec2ce86431a8e442c229846a813700640098449189d006601e880b002632ec04d80192ad203ba00cc03d022a004c535809b018a006436d80cb0f2655a48ac40cb881622ec02584ad07e6127441f85ed1981031604d81152ad2155c3c99158816755a458a8af70d2a16bc42a8a0f18d230dc4d890171c425334327852f21e5026e04d8012811b0a3419d815d05023d3a042c4cd1cf100be20c86da805b1a5408e4019aad204a2009c0a7005e0064009803d002b29ac55c81eb1a51004e00c802f0026005408a8a6b007a1064405802d009b021457a402d833200dc5574019966629ac0168019005e00f455c94991a5100b65358015009a188c2dc8f23022a0064017803d157251b454392d1055225e46c882fb030e01ec9978bf68033005408a804d005e006400980c50c561064361802d02a6023481985ff000a03fc05982cb09da275c66d873f0e3e0862062c4190c56054c0468011000a02ce3eb94d701850136599804d0db601340098015007a045440580b315c6526401b40b38c5e04dc33c867d0962051a026ca6b002a18ac08a8419005e006400980b3007a2b8c55c8a4d0b52348c8248a1f150e265c161884f011e433c019841709ae013418b89a7099a09bc0e182610d261bec32887d5019a0602059c4190b3a178c2be9579099e00cc0598b2b007a2b8c55c946d150e0e9496882a920363cd48c3897900ba047c21140b38f66252a017c01900260054405802f016600f4065812b141e03147ce83d28197004c01780b3007a202c0658f9d01df21541e98a0e8197006400a811511a218e40ae867925661884a4487c90536131c01940b38032004c00a80b3081203143618155011a53440a1859b0216040a062c15511a219e435a8e848167006400a811511a20574147826c805f00bc01e40979b8a418a017c015022a00640098419101600bc028cae301962bd2017c8d1044600bc95984592c4900be468951302ba52247ed4019814e2ccc01e8a6b1542014400c81190026005408a872711e6182405980c503d600bc3618f23012e1232062cff7132223f455c83d5150d02ce08a880b08323fdc5188991055650ac5718ab91fa2093c1908db50ece29ba028cb3314d6006400a81151542014401e88f3293218241cd82ab02aa23442ce80b30e161a4c09f81dd02fe0164103833b0189014601e841911e63fdc3048a0f02560e6c20c82ab12b207740c3805900a1032e307803520c502ce361862b0e150066053803d14d62ccc00c812d0032004c00a81150166511c5128a1f18d221543048aa112b2061c0658bf72931032e155897d17fa1c3441b8641128650fc0cd864d11fa32a2059c11515420aac479839b12b20774304818700b25264028c8d10b7219f43108bcd0bc21f5414d8837105a3a2437b8bde803300f45358019002a)) (q (ReplayFast.packedGroup 6 0xc000800904720d2415d83310036026488f80e510aa00745068bfd004d0066000800919561b6c00c8002807f14fc1ee803f07ea0c5434c8a82807f000415d900a803b000419882bb003a0f14ab18d351ebd009e0008331109e0aec1a48185004253ec1ee8311033602541be80848043008438d8fd5069e494a00cc001195601e2004c03d16662c7c00c800915422ae47e88af5072a3c5ca27802715c6183c8318c651442283450c915501062ff447b90f5087d009e16f8000803300f458f8b33007e00640048aa1150e009c57a8ae300fe0ac41fa885520aa1d14506870f008500fe0008019001200fc5508a8715ea1aa4725800303d500fe1ac8019001255a442a8a0d17fa4d2c0564019963e0004198843100122a845998af500322b8c8318bef07b2183c2d38a0f141a2c4c61b8bfd18a654ec64a801f1ec200e445383e111121fb45968b2b11a211ba00cc0011e2e0b7ca27400b80060002004cb1f1666000401e801900122a8455c839500ee3c5ca27800b1a4e00ee0449578805b287ca9a400b95c62c4c30c800a803300640008003289d009e0008003293100965508a8707ea0ac45fe8975015a40c462e906b1229006600080270031006e0008349109e18ac79194070869006601e8f170012005c04f855d10a9005e000800d8052513a005c855142e278c5068bfd141e30dc6038a1915422c4c571953b235a32548298fbf2a7a2e4447f87310e661ca45bb83330ba622244198fab04aa09640b840099e2e00040028077289e167423692d30341001678b944f074e0006053803d002e006c0048025001a000400c8a6b197600141d28b2d15c62a1c69182a9144a406c6948c93064225e4634949f00b2182430c81870e1a4bac22a8b130022212c3608473007e2a8413b800b007600cc2678e308017002c88d801914d60aa40128009001a21240d882f923120f7403d802d28ce030c0978f04807f0024012800d003229ac54382a900360e9465d801715c6324c19081671a4628ac47b8a2512f225bc00087272896073c0d34025804a029a016c009000a23e405a4025807a005c00d8a6b009a0064004802d293e4bac3e086c10f4900660538b330036009400c8009001a00f453580010e4e2b8c543946d05524b4480d896f12f231a402e80ab17ce2154058898e804b0064004800d007a29ac000802d004a006c9688c6910aa4bac27781ea804b00b400c8009001a00f4535800100362a1c80d80590422527a00cc03d001255bc00b8a6b00320c045358009016d006601692eb002e006401f8855004a526201fc019141e3fdc2958aa0804b0024002852b0356031a00dc009157100660538b13001255bc535803d002e3b4c05b8854802f006c00280092ade00fa004c009014d004e53d861b14f9002601e8013001213c4535847f000a005a004ca6b005a4bac0098001009e00245998045005a527c277835102110026012800915ea00b43548019008e4baa00cc02d25d600240128af50d521f7c00293fb00021c6c00c8455063a283a012c02d25d6004c0168001004a2a1c15480530b1a002457a804f000a012402386b30d62014402b8b930f560eac510906f0c1207ac02c801120c1014e02f805280af2fbc029c35915c501468b083fb146625e463495670bca2152024c58d00924fea012c02d004a4baa023c001012e011ca4f404f94d600b4975800900022a8457a8ff7141e2154831804703d500ae73d81ea801300b49758001005a004ca4f84ef00110096000802d004a004a00bc02b002d0116151804480930d441f4400986a2002201fc07d0001007e35983f91115004e009801ba5d600b2009c03d162601241ad803f14d632ec00984f100020014016801f10aa283c50b8c3713c6399c43694cd10e236ac5c587a9003623ac4d789330032215450789b1180e16a48388b990ba641a423b8510803f13c400f404980262c4c53584f1003e04a2023c4ef15c500fe01e8a6b162610c40098b3309e2007c42a8a0f141a285c61b8bfd13c6399c01f804715c60f64436802d14fe1ea43cb8a0922c227aa023c013000a2ccc01f84f10002014ca70403f800a5384278801f10aa283c61b8e67142e278c5068bfd0862004431984fb1a4e1e5c1d5802d102627ac79682470de600cc2bc8f7c805b0014596401f8002001430c801980fa2b8a009c351000a004c4418cbb14d621342089195003e006401882c31d3e1814708940b1e0a00cc39088a90a3e1a4c3c48793005a01844b887bd29fe03344078e0f10d900b6390806f01cd006601e800500ee0064589872700a625c45718aa11fee36649a189c913be28944e0840115e9007e208884d19760d440028049011e38bc18681890ffe4c0c777930725b2120c0a88143112e01841298e4f01e6015c060801f03c6090a009ca6b162600f40168e2f002e004c0028b3305e65384ab4835b0e4e0014218805315c602845968af526963cf4406936d208637f48278cb905ae42cc6c2402d802e2ccc179802d0032014c589956915c62a847fb8d991392277c5188a251f7e414c9b689c107ee3fc46f589f2805b012400cc00529c1005e0028076802b4d2ca3a4013800a2ccc01e94e1002638bcab48855086202a4571803f1625004e00294e1086202a402480d900322152002c00503f200540098005011a13c200ac00503f2) (ReplayFast.packedGroup 6 0xc003800d16be0064405801100262c745768d5d006a3ef2009c00900322b8c000800700060024008820f001a2d7c4058705003e2c4a008c00101ae083c15e80110f661c6c00980631c7a02941a6963d087a4a6a008c00101ae083c007871d0e3e09441d482c729860b24890400f8002594486e91210046038c03882bf2985003600082a12ca21352004cf17007a513c006800900021674321801109fe125447d8007057a06840018ae3002e1b946038a0f29ed0036a278009001e2ccc000800303de202c00686cb16262ae4543801b0d320c8c3ae8196801f0004004800303de136440582f3013e1f045718ad115ea27245188b33001e15142ac86a91c1a3fcc12d81e8801300f4a27800100120d2c00895250989005e0008007057a0684571803b28bd004e0008063002d0026a278b330002004c00181ef01ae1b3c004801b8de2540a004c001000e018c00b8001000e018c15e834d00123064a2b8d8f18be10b40ed813d0f0a1e1c1a9877f01721412006c0010006003200bc2151dbe1c8c89087b70a4d004e000800303de1f045718af50b1a00b458940098002001c1c691210b32001c03187b7069e208c0ed87df0d26362a003c007000600e40008013003a0022009c00100120b740038319034a0ba40018025197600bc6238041179a2d8c3c98ff9092a0e3400b8875144a2704372801301b9005e0019381000d002678b8003000e002400b815a8027004c0214017800e000c004804500020024012804b00160e9c00180251976001c0208e4710da289463480dd15c64d1ca178e252c0a2a4a004d44f0012009403380768013513c03b803d0002004400383192a4a09ac01280090096388cab483a7000632ec9e18a2513822b8c84f80590036005c589401b80020aec05d802305e2057c045830b2815005e0008025001255a465d83a7001e012c00193c3144a270457185d3092a272c0088e23029e00cc2c984f909864c7c57a40038002005c001801b0b8e005e00b8027000100960038029007e00949758abd065a2942022c105150e1d145a8403f8002009400e803e805300a401285c6807f009403b402980020094013c02929c100960128027007d010e10383230331004e5af803b281a0c8c009403b80760002020c0d30646035201fc00716ca2ae2013c025004e001c01cc0411499009e0008027000e0c6447d944f005f2ce40004027804a001c013802f01a60cb4057402f800e0094013844f005e4a9401c803f00830cb455c403f947e29242198a428073000422e80fd217500be00080791e2d009e01e80250072009c01740398002009415d80070632251421d402f96662c4c5718af5005b10cc55c40278002009464f800103de513a012c01b002e000c000401b8036005e0008cab002d000e00186da8037006c78b401f8b52186434c88550ec2010200ac5a70071001e00394e10002005410780070b8d006600084b700ea18f461d806f00b6442c15f40159e2e001ca70800102de001e003803c801700041a5859d0c8655e400884ff090654943108d0c8013267c0004007800200540058009004a22e400380190db6069416e834b04ca0ba43f0873f0e7a089ca5e82f1090e1e4c41d838d0bb2007c7ce8a20803f12842794019800200240058015004a001c4058cbb041e106400f8ab9150e2b8c57a8dc10c1e00d2003c8b90032001c36d4025802a002c0129569013500960008009197604345898ae320b20402003c0011172001c274401f917232ec3608cf105920444081401980020aec15083350976594486e911d01fa598200ac001004e002e00080090096391c005801511723c5ca27859d1c023d3c5508ab922ae0e545158a2111ee18243858145088223eca2540158002391c78b944f15422ae4589839514421864006c1ef15c5002e000800d1e2d002601e800100160024596801d25d5002e599880b0032002c004801f11fa2a8455c8a87002a0e54158802515c621c41909449143e25f41e087671d7d00960008419159e0b7405f401f8002006400580091fa200540128ae307c22bd400f8078804b000464f802e803f226400040199666000400c8009003e2cb4975839729c1007610794e080332ccc00e800b003e2a8455c8ae3150e00fc595801915ea11e46e08bef0c1e01fc3f587ed22aa0e745c940198016007c00c86e30bc60094016403f9542007c54382b1003a2b8c00588fd00321b8c405875d005a2ff44ba802515a63174035402b80021ecc38d852125a6210c95c834c803f006400e800b15422ae47e88ae3072a06b457a906317de183c6328a0f141a28648aa897f17fa23dc00f813080330074005801915562b0c58e8aed246a3ef2010c20f000100761ac8b330033002c00acaa115723f444d08b12801700f45998001007e02040058015007e00645508009003a008442a802b2121008695e8b2c803b112c000400b807e007400594e0803b000400e83c5060500760008009002a0d7c0c2401580322a84218956910aa28345fe936d07ea007400a813b162500765408314802b000400c956910aa28345fe803f01ca002400e8185002a3f5401085472221006e00d86da807f0004004802799561b6c001801b80020cc415d82a101d90066000801929c2092c00c800929c208e4571801b154200fc5898e831465006e000801929c2))) (q (q (ReplayFast.packedGroup 4 0x2b8c00d830f03aa06e2004c03d0002003400382bd0012004636d800f80020d2c259400d966600040038009001e003400c820f0022000c5af8ae328da0f8457a40118002003c008859d0dc600241078003000e00345af801906b62ae4571946d150e00545198a31146e25e461b89b111ee21b48b8822b0f26004c52692a31656365c0ce88eb125a24f400b844503a60ad48164017829a048408d836c80270004006820f057a1c6c10181c90026594471e96412536008c06d8180802b0004004820f000e0034543800328da003c55c80110b3a1b8c5af835b19a2317444487df0026293459580910fda24e45bb892f002a28ac47b827f003a005c50f401d81ea41343ea90c8802f265c4ba814d1052111403981d320590056668886d0f462f4a009c0010f661c6c81782031885003e5998001000e00240088013001a028c2ce86e3041e000c5af8019057a007442a8a0f141a286400b8c3717fa23dc55c9171002a22243ef802b06e2003c3ea871d0e3e209c1d480bd053e098c12f838a803b001c004801100260064a30401587da0fbc1f58a7f21a6034400a40178002286447b8a0d17fa001c0018b5f00120af45578a7d07d622243ef83710faa209c13a80bd087e0e343ed401380020dcc1a48371067a20dcb2890dd004500460008009041e) (ReplayFast.packedGroup 2 0x283c0088ad1155e015456f4011800a0064003800b0021006e00380050012002c00d8003009600c40078b5f1976202c01b40018976000200dc4850001005e15f8000802b448400040139ba20002006c0710001002e15e8000800b3c5c002800b289d001601e80090096000c0038031000a391c4368a2518d2)) (q (ReplayFast.packedGroup 1 0x240258003002222e477f88370db60004b2887d5002a003400b810b002500460038009009600c4001800b000a003c5af8cbb1106202c00d956910aa) (ReplayFast.packedGroup 0 0x29c000807729c200842e34001807a001c0058005001e)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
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
  have u46 := (R u110 Z2329 110)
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
  have good : Claims4 f s2438390 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z2854 u115 115),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1027 u5 5),Z3835,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1559,Z2219⟩,⟨⟨(R (R Z495 u3 3) u12 12),(R (R Z3206 u122 122) u125 125),(R (R Z495 u3 3) u12 12),(R (R Z495 u3 3) u12 12)⟩,⟨Z1176,Z4068,Z1176,Z1176⟩,(R u1 Z1659 1),(R u110 Z2371 110)⟩,⟨⟨(R u6 Z650 6),Z3373,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1354,Z4132,Z1354,Z1354⟩,Z1852,(R u110 Z2472 110)⟩,⟨⟨(R u65 Z835 65),Z3593,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1471,Z2022,Z2738⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2905,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u6 Z1063 6),Z3874,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1578,(R Z2248 u12 12)⟩,⟨⟨(R u76 Z558 76),(R Z3258 u125 125),(R u76 Z558 76),(R u76 Z558 76)⟩,⟨(R Z1212 u72 72),(R (R Z4084 u51 51) u115 115),(R Z1212 u72 72),(R Z1212 u72 72)⟩,Z1710,Z2389⟩,⟨⟨(R u7 Z695 7),Z3420,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1380,Z4148,Z1380,Z1380⟩,Z1892,(R u121 Z2531 121)⟩,⟨⟨Z882,Z3642,Z882,Z882⟩,Z1492,(R Z2061 u72 72),Z2761⟩⟩,⟨⟨⟨(R u1 Z382 1),(R u121 Z2944 121),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u70 Z1102 70),Z4036,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1610 u64 64),Z2266⟩,⟨⟨(R u76 Z574 76),Z3302,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u121 Z1252 121),Z4100,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R Z1745 u66 66),Z2414⟩,⟨⟨(R u71 Z732 71),Z3475,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1410,Z4164,Z1410,Z1410⟩,(R u70 Z1944 70),(R Z2592 u122 122)⟩,⟨⟨Z929,Z3710,Z929,Z929⟩,Z1517,(R u121 Z2102 121),Z2787⟩⟩,⟨⟨⟨(R (R Z442 u2 2) u12 12),(R (R Z3100 u116 116) u122 122),(R (R Z442 u2 2) u12 12),(R (R Z442 u2 2) u12 12)⟩,⟨(R u71 Z1142 71),Z4052,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1629,(R u110 Z2311 110)⟩,⟨⟨Z613,Z3319,Z613,Z613⟩,⟨Z1297,Z4116,Z1297,Z1297⟩,Z1804,Z2434⟩,⟨⟨Z792,Z3534,Z792,Z792⟩,Z1436,(R u7 Z1978 7),Z2703⟩,⟨⟨Z980,Z3760,Z980,Z980⟩,Z1536,(R Z2167 u122 122),Z2808⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z2858 u115 115),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1035,Z3841,Z1035,Z1035⟩,Z1563,Z2223⟩,⟨⟨(R u76 Z504 76),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u76 Z504 76),(R u76 Z504 76)⟩,⟨(R Z1187 u8 8),Z4072,(R Z1187 u8 8),(R Z1187 u8 8)⟩,(R u65 Z1676 65),(R u110 Z2377 110)⟩,⟨⟨(R u70 Z667 70),Z3380,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1365,Z4136,Z1365,Z1365⟩,Z1860,Z2481⟩,⟨⟨Z847,Z3610,Z847,Z847⟩,(R Z1479 u125 125),(R Z2033 u8 8),(R Z2747 u125 125)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z2909,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u6 Z1073 6),Z3878,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1583,(R u76 Z2253 76)⟩,⟨⟨(R u76 Z562 76),(R Z3263 u125 125),(R u76 Z562 76),(R u76 Z562 76)⟩,⟨(R u57 Z1220 57),Z4088,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1721,Z2394⟩,⟨⟨(R u7 Z703 7),Z3427,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1388,Z4152,Z1388,Z1388⟩,Z1905,(R u52 Z2542 52)⟩,⟨⟨(R Z892 u66 66),Z3661,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1497,(R u57 Z2070 57),Z2767⟩⟩,⟨⟨⟨(R u65 Z399 65),(R u121 Z3029 121),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1113 7),Z4040,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1615,Z2270⟩,⟨⟨(R u76 Z578 76),Z3306,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u121 Z1260 121),Z4104,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R (R Z1769 u3 3) u51 51),Z2419⟩,⟨⟨Z755,Z3495,Z755,Z755⟩,Z1414,(R u70 Z1950 70),(R u52 Z2660 52)⟩,⟨⟨(R (R Z949 u67 67) u115 115),Z3718,(R (R Z949 u67 67) u115 115),(R (R Z949 u67 67) u115 115)⟩,Z1522,(R u121 Z2109 121),Z2792⟩⟩,⟨⟨⟨(R u76 Z451 76),(R (R Z3104 u116 116) u122 122),(R u76 Z451 76),(R u76 Z451 76)⟩,⟨(R u71 Z1150 71),Z4056,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1636,(R u110 Z2357 110)⟩,⟨⟨Z622,Z3325,Z622,Z622⟩,⟨(R Z1317 u122 122),Z4120,(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z1826,Z2444⟩,⟨⟨(R u1 Z804 1),Z3548,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1451 u61 61),(R u71 Z1994 71),Z2719⟩,⟨⟨Z998,Z3793,Z998,Z998⟩,Z1540,(R Z2191 u59 59),Z2815⟩⟩⟩,⟨⟨⟨⟨(R u76 Z187 76),(R Z2883 u64 64),(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1043,Z3860,Z1043,Z1043⟩,Z1567,Z2228⟩,⟨⟨Z512,Z3242,Z512,Z512⟩,⟨Z1194,Z4076,Z1194,Z1194⟩,(R u65 Z1685 65),(R u110 Z2381 110)⟩,⟨⟨(R u110 (R u70 Z674 70) 110),Z3386,(R u110 (R u70 Z674 70) 110),(R u110 (R u70 Z674 70) 110)⟩,⟨Z1371,Z4140,Z1371,Z1371⟩,(R Z1875 u5 5),(R u57 Z2496 57)⟩,⟨⟨Z863,Z3615,Z863,Z863⟩,Z1483,Z2042,(R Z2752 u125 125)⟩⟩,⟨⟨⟨(R u71 Z313 71),(R u57 Z2927 57),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1086 70),Z3882,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1587,Z2257⟩,⟨⟨(R u76 Z566 76),Z3294,(R u76 Z566 76),(R u76 Z566 76)⟩,⟨(R u57 Z1229 57),Z4092,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1727,Z2399⟩,⟨⟨(R u71 Z717 71),Z3445,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1402,(R (R Z4156 u51 51) u115 115),Z1402,Z1402⟩,(R u6 Z1918 6),(R u52 Z2553 52)⟩,⟨⟨Z898,Z3672,Z898,Z898⟩,Z1508,(R u57 Z2078 57),Z2776⟩⟩,⟨⟨⟨(R u65 Z408 65),(R Z3050 u115 115),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u7 Z1122 7),Z4044,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1620,(R (R Z2299 u46 46) u61 61)⟩,⟨⟨Z596,Z3310,Z596,Z596⟩,⟨Z1270,Z4108,Z1270,Z1270⟩,Z1783,Z2424⟩,⟨⟨(R u76 Z771 76),Z3505,(R u76 Z771 76),(R u76 Z771 76)⟩,(R u76 Z1418 76),(R u7 Z1965 7),(R u52 Z2664 52)⟩,⟨⟨(R u52 Z955 52),Z3733,(R u52 Z955 52),(R u52 Z955 52)⟩,Z1528,Z2126,Z2797⟩⟩,⟨⟨⟨(R u76 Z459 76),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64),(R u76 Z459 76),(R u76 Z459 76)⟩,⟨(R u71 Z1156 71),Z4060,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1640,(R u110 Z2361 110)⟩,⟨⟨(R Z630 u69 69),Z3333,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R Z1321 u122 122),Z4124,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1832,(R Z2460 u64 64)⟩,⟨⟨Z814,Z3569,Z814,Z814⟩,Z1456,(R u71 Z2002 71),(R Z2725 u61 61)⟩,⟨⟨(R Z1002 u116 116),Z3806,(R Z1002 u116 116),(R Z1002 u116 116)⟩,Z1545,(R Z2195 u59 59),Z2834⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z2893,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z1053 u69 69),Z3864,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1572,Z2235⟩,⟨⟨(R Z526 u67 67),Z3246,(R Z526 u67 67),(R Z526 u67 67)⟩,⟨Z1202,Z4080,Z1202,Z1202⟩,Z1698,Z2385⟩,⟨⟨Z686,Z3413,Z686,Z686⟩,⟨Z1375,Z4144,Z1375,Z1375⟩,Z1884,(R Z2511 u51 51)⟩,⟨⟨Z875,Z3632,Z875,Z875⟩,Z1487,Z2049,Z2756⟩⟩,⟨⟨⟨(R u1 Z373 1),(R u121 Z2937 121),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1095 70),Z4032,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1599,(R u76 Z2262 76)⟩,⟨⟨(R u76 Z570 76),Z3298,(R u76 Z570 76),(R u76 Z570 76)⟩,⟨(R u57 Z1235 57),(R (R Z4096 u51 51) u115 115),(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1736,Z2410⟩,⟨⟨(R u71 Z726 71),Z3469,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1406,Z4160,Z1406,Z1406⟩,(R u70 Z1935 70),Z2586⟩,⟨⟨Z909,Z3691,Z909,Z909⟩,Z1512,(R u121 Z2093 121),Z2783⟩⟩,⟨⟨⟨Z421,Z3085,Z421,Z421⟩,⟨(R u7 Z1129 7),Z4048,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1624,(R u110 Z2304 110)⟩,⟨⟨Z607,Z3315,Z607,Z607⟩,⟨(R Z1291 u58 58),Z4112,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1799,Z2430⟩,⟨⟨(R u76 Z778 76),Z3522,(R u76 Z778 76),(R u76 Z778 76)⟩,Z1423,(R u7 Z1973 7),(R u52 (R Z2668 u51 51) 52)⟩,⟨⟨(R u52 Z967 52),Z3756,(R u52 Z967 52),(R u52 Z967 52)⟩,Z1532,(R (R Z2143 u46 46) u58 58),Z2803⟩⟩,⟨⟨⟨(R Z472 u66 66),(R u110 Z3198 110),(R Z472 u66 66),(R Z472 u66 66)⟩,⟨Z1165,Z4064,Z1165,Z1165⟩,(R u1 Z1650 1),(R u110 Z2366 110)⟩,⟨⟨(R u6 Z638 6),Z3341,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1344 u59 59),Z4128,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R Z1848 u116 116),(R u110 Z2464 110)⟩,⟨⟨(R u65 Z828 65),Z3575,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1462,Z2011,Z2730⟩,⟨⟨Z1009,Z3824,Z1009,Z1009⟩,Z1550,Z2213,Z2841⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z2855 u115 115),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1031,Z3837,Z1031,Z1031⟩,Z1560,Z2220⟩,⟨⟨(R (R Z496 u3 3) u12 12),Z3211,(R (R Z496 u3 3) u12 12),(R (R Z496 u3 3) u12 12)⟩,⟨Z1178,Z4069,Z1178,Z1178⟩,(R u65 Z1670 65),(R u110 Z2372 110)⟩,⟨⟨(R Z656 u46 46),Z3375,(R Z656 u46 46),(R Z656 u46 46)⟩,⟨Z1355,Z4133,Z1355,Z1355⟩,Z1853,(R u110 Z2473 110)⟩,⟨⟨(R u65 Z837 65),Z3596,(R u65 Z837 65),(R u65 Z837 65)⟩,(R Z1476 u125 125),Z2023,Z2739⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R Z2906 u116 116),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R u6 Z1065 6),Z3875,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1579,Z2250⟩,⟨⟨(R u76 Z559 76),(R Z3259 u125 125),(R u76 Z559 76),(R u76 Z559 76)⟩,⟨(R Z1213 u72 72),Z4085,(R Z1213 u72 72),(R Z1213 u72 72)⟩,(R Z1716 u2 2),Z2390⟩,⟨⟨(R u7 Z697 7),Z3422,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1382,Z4149,Z1382,Z1382⟩,Z1895,(R u121 Z2532 121)⟩,⟨⟨Z884,Z3645,Z884,Z884⟩,Z1493,(R Z2063 u72 72),Z2762⟩⟩,⟨⟨⟨(R u1 Z383 1),(R (R (R u121 Z2945 121) u122 122) u125 125),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1103 70),Z4037,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1611 u64 64),(R u76 Z2267 76)⟩,⟨⟨(R u76 Z575 76),Z3303,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u121 Z1255 121),Z4101,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1746,Z2415⟩,⟨⟨Z735,Z3486,Z735,Z735⟩,⟨(R u76 Z1411 76),Z4165,(R u76 Z1411 76),(R u76 Z1411 76)⟩,(R u110 (R u70 Z1946 70) 110),(R (R Z2593 u116 116) u122 122)⟩,⟨⟨Z935,Z3713,Z935,Z935⟩,Z1518,(R u121 Z2104 121),Z2788⟩⟩,⟨⟨⟨(R (R Z443 u2 2) u12 12),(R Z3101 u122 122),(R (R Z443 u2 2) u12 12),(R (R Z443 u2 2) u12 12)⟩,⟨(R u71 Z1144 71),Z4053,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1633,Z2320⟩,⟨⟨Z616,Z3320,Z616,Z616⟩,⟨Z1300,(R (R Z4117 u51 51) u115 115),Z1300,Z1300⟩,(R u52 Z1805 52),Z2435⟩,⟨⟨(R u1 Z795 1),Z3539,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1440,(R u71 Z1988 71),Z2706⟩,⟨⟨Z983,Z3762,Z983,Z983⟩,Z1537,Z2170,Z2809⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2859,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1037,Z3854,Z1037,Z1037⟩,Z1564,Z2224⟩,⟨⟨(R u76 Z506 76),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u76 Z506 76),(R u76 Z506 76)⟩,⟨Z1190,Z4073,Z1190,Z1190⟩,(R u65 Z1679 65),(R u110 Z2378 110)⟩,⟨⟨(R u110 (R u70 Z668 70) 110),Z3382,(R u110 (R u70 Z668 70) 110),(R u110 (R u70 Z668 70) 110)⟩,⟨Z1368,Z4137,Z1368,Z1368⟩,Z1866,Z2486⟩,⟨⟨Z854,Z3611,Z854,Z854⟩,(R Z1480 u125 125),(R Z2034 u8 8),(R Z2748 u125 125)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R Z2910 u116 116),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R u6 Z1074 6),Z3879,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1584,Z2254⟩,⟨⟨(R u76 Z563 76),Z3291,(R u76 Z563 76),(R u76 Z563 76)⟩,⟨(R u57 Z1223 57),Z4089,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1722,Z2395⟩,⟨⟨(R u7 Z704 7),Z3430,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1390,(R (R Z4153 u51 51) u115 115),Z1390,Z1390⟩,(R u6 Z1909 6),(R u52 Z2544 52)⟩,⟨⟨(R Z894 u66 66),Z3663,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1499,(R u57 Z2072 57),Z2768⟩⟩,⟨⟨⟨(R u65 Z402 65),(R u121 Z3037 121),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u7 Z1116 7),Z4041,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1616,Z2276⟩,⟨⟨(R u76 Z579 76),Z3307,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u121 Z1261 121),Z4105,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1773,Z2420⟩,⟨⟨(R (R Z760 u8 8) u12 12),Z3498,(R (R Z760 u8 8) u12 12),(R (R Z760 u8 8) u12 12)⟩,(R u76 Z1415 76),(R u110 (R u70 Z1951 70) 110),(R u52 Z2661 52)⟩,⟨⟨(R (R Z950 u67 67) u115 115),Z3719,(R (R Z950 u67 67) u115 115),(R (R Z950 u67 67) u115 115)⟩,Z1523,Z2112,Z2793⟩⟩,⟨⟨⟨Z453,Z3158,Z453,Z453⟩,⟨(R u71 Z1152 71),(R (R Z4057 u51 51) u115 115),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1637,(R u110 Z2358 110)⟩,⟨⟨Z625,Z3327,Z625,Z625⟩,⟨(R Z1318 u122 122),Z4121,(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z1827,(R (R Z2456 u46 46) u64 64)⟩,⟨⟨(R u1 Z806 1),Z3563,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1452 u61 61),(R u71 Z1997 71),(R Z2721 u61 61)⟩,⟨⟨(R Z999 u116 116),Z3799,(R Z999 u116 116),(R Z999 u116 116)⟩,Z1541,Z2192,Z2820⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z2887,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨Z1045,Z3861,Z1045,Z1045⟩,Z1569,Z2229⟩,⟨⟨Z513,Z3243,Z513,Z513⟩,⟨Z1196,Z4077,Z1196,Z1196⟩,Z1687,Z2382⟩,⟨⟨(R u70 Z676 70),Z3388,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1372,(R (R Z4141 u51 51) u115 115),Z1372,Z1372⟩,Z1879,(R u57 Z2497 57)⟩,⟨⟨(R Z868 u2 2),Z3616,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1484,Z2043,Z2753⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u57 Z2928 57),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u70 Z1089 70),Z3883,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1588,(R u76 Z2258 76)⟩,⟨⟨(R u76 Z567 76),Z3295,(R u76 Z567 76),(R u76 Z567 76)⟩,⟨(R u57 Z1231 57),Z4093,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1730,Z2401⟩,⟨⟨(R u71 Z720 71),Z3446,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1403,(R (R Z4157 u51 51) u115 115),Z1403,Z1403⟩,(R u6 Z1921 6),(R u52 Z2554 52)⟩,⟨⟨Z899,Z3675,Z899,Z899⟩,Z1509,(R u57 Z2080 57),Z2780⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3052,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u7 Z1124 7),Z4045,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1621,(R (R Z2300 u46 46) u61 61)⟩,⟨⟨Z599,Z3311,Z599,Z599⟩,⟨Z1272,Z4109,Z1272,Z1272⟩,(R (R Z1795 u67 67) u115 115),Z2425⟩,⟨⟨(R u76 Z772 76),Z3512,(R u76 Z772 76),(R u76 Z772 76)⟩,Z1419,(R u7 Z1967 7),(R u52 Z2665 52)⟩,⟨⟨(R u52 Z958 52),Z3735,(R u52 Z958 52),(R u52 Z958 52)⟩,Z1529,(R (R Z2138 u46 46) u58 58),Z2800⟩⟩,⟨⟨⟨(R u76 Z460 76),(R (R (R Z3182 u46 46) u61 61) u64 64),(R u76 Z460 76),(R u76 Z460 76)⟩,⟨Z1158,Z4061,Z1158,Z1158⟩,(R u1 Z1644 1),(R u110 Z2362 110)⟩,⟨⟨(R Z631 u69 69),Z3335,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1322,Z4125,Z1322,Z1322⟩,Z1836,(R (R Z2461 u46 46) u64 64)⟩,⟨⟨(R u65 Z821 65),Z3570,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1457,(R u71 Z2003 71),(R Z2726 u61 61)⟩,⟨⟨(R Z1003 u116 116),Z3817,(R Z1003 u116 116),(R Z1003 u116 116)⟩,Z1546,(R Z2196 u59 59),Z2835⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z2894,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R Z1054 u69 69),Z3866,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1573,Z2237⟩,⟨⟨(R u76 Z554 76),Z3247,(R u76 Z554 76),(R u76 Z554 76)⟩,⟨Z1204,Z4081,Z1204,Z1204⟩,Z1701,Z2386⟩,⟨⟨(R u7 Z688 7),Z3415,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1376,Z4145,Z1376,Z1376⟩,Z1886,(R u121 Z2519 121)⟩,⟨⟨Z876,Z3633,Z876,Z876⟩,Z1488,Z2051,Z2757⟩⟩,⟨⟨⟨(R u1 Z376 1),(R u121 Z2938 121),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1097 70),Z4033,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1601,Z2263⟩,⟨⟨(R u76 Z571 76),Z3299,(R u76 Z571 76),(R u76 Z571 76)⟩,⟨(R u121 Z1246 121),Z4097,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R Z1741 u66 66),Z2411⟩,⟨⟨(R u71 Z727 71),Z3470,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R u76 Z1407 76),Z4161,(R u76 Z1407 76),(R u76 Z1407 76)⟩,(R u70 Z1938 70),(R (R Z2588 u116 116) u122 122)⟩,⟨⟨(R (R Z921 u3 3) u51 51),Z3696,(R (R Z921 u3 3) u51 51),(R (R Z921 u3 3) u51 51)⟩,Z1513,(R u121 Z2096 121),Z2784⟩⟩,⟨⟨⟨Z427,Z3088,Z427,Z427⟩,⟨(R u7 Z1130 7),Z4049,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1626,(R u110 Z2306 110)⟩,⟨⟨Z609,Z3316,Z609,Z609⟩,⟨(R Z1292 u58 58),Z4113,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1800,Z2431⟩,⟨⟨Z781,Z3524,Z781,Z781⟩,Z1428,(R u7 Z1974 7),(R u52 (R Z2670 u51 51) 52)⟩,⟨⟨(R u52 Z969 52),Z3757,(R u52 Z969 52),(R u52 Z969 52)⟩,Z1533,(R u110 Z2154 110),Z2804⟩⟩,⟨⟨⟨Z474,Z3199,Z474,Z474⟩,⟨Z1168,Z4065,Z1168,Z1168⟩,(R u1 Z1653 1),(R u110 Z2367 110)⟩,⟨⟨(R u6 Z641 6),Z3351,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1345 u59 59),Z4129,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R Z1849 u116 116),Z2469⟩,⟨⟨(R u65 Z830 65),Z3581,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1465,Z2013,Z2732⟩,⟨⟨Z1013,Z3829,Z1013,Z1013⟩,Z1552,Z2216,Z2846⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z2856,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z1032,Z3839,Z1032,Z1032⟩,Z1561,Z2221⟩,⟨⟨(R u76 Z501 76),Z3231,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1181,Z4070,Z1181,Z1181⟩,(R u65 Z1673 65),(R u110 Z2374 110)⟩,⟨⟨(R u70 Z661 70),Z3376,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1357,(R (R Z4134 u51 51) u115 115),Z1357,Z1357⟩,Z1857,(R u110 Z2475 110)⟩,⟨⟨Z840,Z3602,Z840,Z840⟩,(R Z1477 u125 125),Z2025,Z2742⟩⟩,⟨⟨⟨(R u7 Z295 7),(R Z2907 u116 116),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u6 Z1069 6),Z3876,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1581,Z2251⟩,⟨⟨(R u76 Z560 76),(R Z3260 u125 125),(R u76 Z560 76),(R u76 Z560 76)⟩,⟨(R Z1214 u72 72),Z4086,(R Z1214 u72 72),(R Z1214 u72 72)⟩,(R Z1717 u2 2),Z2392⟩,⟨⟨(R u7 Z700 7),Z3424,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1384,Z4150,Z1384,Z1384⟩,(R Z1900 u69 69),(R Z2537 u115 115)⟩,⟨⟨Z886,Z3651,Z886,Z886⟩,Z1494,Z2064,Z2764⟩⟩,⟨⟨⟨(R u1 Z385 1),(R u121 Z3026 121),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1105,Z4038,Z1105,Z1105⟩,(R Z1612 u64 64),(R u76 Z2268 76)⟩,⟨⟨(R u76 Z576 76),Z3304,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u121 Z1257 121),Z4102,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1748,Z2416⟩,⟨⟨Z739,Z3488,Z739,Z739⟩,⟨Z1412,Z4166,Z1412,Z1412⟩,(R u70 Z1947 70),(R u52 Z2658 52)⟩,⟨⟨(R (R Z947 u67 67) u115 115),Z3715,(R (R Z947 u67 67) u115 115),(R (R Z947 u67 67) u115 115)⟩,Z1519,(R u121 Z2106 121),Z2790⟩⟩,⟨⟨⟨(R u76 Z448 76),(R (R Z3102 u116 116) u122 122),(R u76 Z448 76),(R u76 Z448 76)⟩,⟨(R u71 Z1146 71),Z4054,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1634,(R Z2328 u125 125)⟩,⟨⟨Z618,Z3321,Z618,Z618⟩,⟨Z1306,Z4118,Z1306,Z1306⟩,(R u52 Z1811 52),Z2440⟩,⟨⟨(R u1 Z798 1),Z3545,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1445,(R u71 Z1991 71),Z2712⟩,⟨⟨Z988,Z3763,Z988,Z988⟩,Z1538,Z2177,Z2810⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u52 Z2860 52),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z1039,Z3858,Z1039,Z1039⟩,Z1565,Z2225⟩,⟨⟨(R u76 Z507 76),(R (R Z3236 u59 59) u64 64),(R u76 Z507 76),(R u76 Z507 76)⟩,⟨Z1191,Z4074,Z1191,Z1191⟩,(R u65 Z1681 65),(R u110 Z2379 110)⟩,⟨⟨(R u70 Z670 70),Z3384,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1369,Z4138,Z1369,Z1369⟩,Z1869,Z2488⟩,⟨⟨Z856,Z3613,Z856,Z856⟩,Z1481,Z2038,(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z2911 u116 116),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1077 6),Z3880,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1585,Z2255⟩,⟨⟨(R u76 Z564 76),Z3292,(R u76 Z564 76),(R u76 Z564 76)⟩,⟨(R u57 Z1225 57),Z4090,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1724,Z2396⟩,⟨⟨(R u7 Z706 7),Z3441,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1393,(R (R Z4154 u51 51) u115 115),Z1393,Z1393⟩,(R u6 Z1912 6),(R u52 Z2545 52)⟩,⟨⟨(R Z895 u66 66),Z3666,(R Z895 u66 66),(R Z895 u66 66)⟩,Z1500,(R u57 Z2074 57),Z2770⟩⟩,⟨⟨⟨(R u65 Z403 65),(R u121 Z3038 121),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u7 Z1118 7),(R (R Z4042 u51 51) u115 115),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1617,Z2289⟩,⟨⟨Z580,Z3308,Z580,Z580⟩,⟨Z1263,Z4106,Z1263,Z1263⟩,Z1774,Z2421⟩,⟨⟨(R (R Z761 u8 8) u12 12),Z3500,(R (R Z761 u8 8) u12 12),(R (R Z761 u8 8) u12 12)⟩,Z1416,Z1958,(R u52 Z2662 52)⟩,⟨⟨Z951,Z3722,Z951,Z951⟩,Z1525,Z2117,Z2794⟩⟩,⟨⟨⟨Z454,(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64),Z454,Z454⟩,⟨(R u71 Z1153 71),Z4058,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1638,(R u110 Z2359 110)⟩,⟨⟨(R Z627 u69 69),Z3328,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1319 u122 122),Z4122,(R Z1319 u122 122),(R Z1319 u122 122)⟩,Z1829,(R (R Z2458 u46 46) u64 64)⟩,⟨⟨(R u1 Z808 1),Z3564,(R u1 Z808 1),(R u1 Z808 1)⟩,(R Z1453 u61 61),(R u71 Z1999 71),(R Z2722 u61 61)⟩,⟨⟨(R Z1000 u116 116),Z3801,(R Z1000 u116 116),(R Z1000 u116 116)⟩,Z1543,(R Z2193 u59 59),Z2821⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z2888,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1048,Z3862,Z1048,Z1048⟩,Z1570,Z2231⟩,⟨⟨Z516,Z3244,Z516,Z516⟩,⟨Z1198,Z4078,Z1198,Z1198⟩,Z1693,Z2383⟩,⟨⟨(R u110 (R u70 Z677 70) 110),Z3390,(R u110 (R u70 Z677 70) 110),(R u110 (R u70 Z677 70) 110)⟩,⟨Z1373,Z4142,Z1373,Z1373⟩,Z1881,(R u57 Z2505 57)⟩,⟨⟨Z872,Z3619,Z872,Z872⟩,Z1485,Z2045,Z2754⟩⟩,⟨⟨⟨Z368,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z368,Z368⟩,⟨(R u70 Z1091 70),Z3885,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1590,(R u76 Z2259 76)⟩,⟨⟨(R u76 Z568 76),Z3296,(R u76 Z568 76),(R u76 Z568 76)⟩,⟨(R u57 Z1232 57),Z4094,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1731,Z2404⟩,⟨⟨(R u71 Z721 71),Z3454,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R u76 Z1404 76),Z4158,(R u76 Z1404 76),(R u76 Z1404 76)⟩,(R u6 Z1924 6),Z2573⟩,⟨⟨Z900,Z3689,Z900,Z900⟩,Z1510,(R u57 Z2081 57),Z2781⟩⟩,⟨⟨⟨(R u65 Z412 65),(R (R (R Z3075 u58 58) u59 59) u64 64),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u7 Z1126 7),Z4046,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1622,(R (R Z2301 u46 46) u61 61)⟩,⟨⟨(R Z601 u5 5),Z3313,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1275,Z4110,Z1275,Z1275⟩,(R (R Z1797 u67 67) u115 115),Z2427⟩,⟨⟨Z775,Z3517,Z775,Z775⟩,(R u76 Z1420 76),(R u7 Z1968 7),(R u52 Z2666 52)⟩,⟨⟨(R u52 Z964 52),Z3737,(R u52 Z964 52),(R u52 Z964 52)⟩,Z1530,(R (R Z2140 u46 46) u58 58),Z2801⟩⟩,⟨⟨⟨(R u76 Z463 76),(R (R (R Z3183 u46 46) u58 58) u61 61),(R u76 Z463 76),(R u76 Z463 76)⟩,⟨Z1163,Z4062,Z1163,Z1163⟩,(R u1 Z1647 1),(R u110 Z2363 110)⟩,⟨⟨Z633,Z3337,Z633,Z633⟩,⟨Z1328,(R (R Z4126 u51 51) u115 115),Z1328,Z1328⟩,Z1838,(R u110 Z2462 110)⟩,⟨⟨(R u65 Z824 65),Z3572,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1459,(R u71 Z2004 71),Z2727⟩,⟨⟨Z1004,Z3818,Z1004,Z1004⟩,Z1547,Z2206,Z2836⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z2899,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1057,Z3868,Z1057,Z1057⟩,Z1575,Z2240⟩,⟨⟨(R u76 Z556 76),Z3255,(R u76 Z556 76),(R u76 Z556 76)⟩,⟨Z1207,Z4082,Z1207,Z1207⟩,Z1704,Z2387⟩,⟨⟨(R u7 Z691 7),Z3417,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1377,Z4146,Z1377,Z1377⟩,Z1889,(R u121 Z2522 121)⟩,⟨⟨Z878,Z3635,Z878,Z878⟩,Z1490,Z2054,Z2758⟩⟩,⟨⟨⟨(R u1 Z377 1),(R u121 Z2942 121),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1099 70),Z4034,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1604,(R u76 Z2264 76)⟩,⟨⟨(R u76 Z572 76),Z3300,(R u76 Z572 76),(R u76 Z572 76)⟩,⟨(R u121 Z1249 121),Z4098,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R Z1742 u66 66),Z2412⟩,⟨⟨(R u71 Z729 71),Z3472,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1408,Z4162,Z1408,Z1408⟩,(R u110 (R u70 Z1940 70) 110),(R (R Z2589 u116 116) u122 122)⟩,⟨⟨Z925,Z3707,Z925,Z925⟩,Z1514,(R u121 Z2098 121),Z2785⟩⟩,⟨⟨⟨Z431,Z3097,Z431,Z431⟩,⟨Z1132,Z4050,Z1132,Z1132⟩,Z1627,(R u110 Z2307 110)⟩,⟨⟨Z610,Z3317,Z610,Z610⟩,⟨(R Z1293 u58 58),Z4114,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1801,Z2432⟩,⟨⟨(R u76 Z784 76),Z3530,(R u76 Z784 76),(R u76 Z784 76)⟩,Z1431,(R u7 Z1976 7),Z2700⟩,⟨⟨Z972,Z3758,Z972,Z972⟩,Z1534,(R u110 Z2156 110),Z2805⟩⟩,⟨⟨⟨Z490,(R u110 Z3200 110),Z490,Z490⟩,⟨Z1172,Z4066,Z1172,Z1172⟩,(R u1 Z1656 1),(R u110 Z2368 110)⟩,⟨⟨(R u6 Z644 6),Z3353,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1346 u59 59),Z4130,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R Z1850 u116 116),Z2470⟩,⟨⟨(R u65 Z832 65),Z3589,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1466,Z2016,Z2733⟩,⟨⟨Z1019,Z3830,Z1019,Z1019⟩,Z1553,Z2217,Z2847⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),(R Z2857 u115 115),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1034,Z3840,Z1034,Z1034⟩,Z1562,Z2222⟩,⟨⟨(R u76 Z503 76),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u76 Z503 76),(R u76 Z503 76)⟩,⟨(R Z1186 u8 8),(R (R Z4071 u51 51) u115 115),(R Z1186 u8 8),(R Z1186 u8 8)⟩,(R u65 Z1675 65),(R u110 Z2376 110)⟩,⟨⟨(R u70 Z664 70),Z3378,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1360,Z4135,Z1360,Z1360⟩,Z1858,(R u110 Z2476 110)⟩,⟨⟨Z845,Z3606,Z845,Z845⟩,(R Z1478 u125 125),Z2028,Z2745⟩⟩,⟨⟨⟨(R u7 Z296 7),(R Z2908 u116 116),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u6 Z1071 6),Z3877,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1582,Z2252⟩,⟨⟨(R u76 Z561 76),(R Z3261 u125 125),(R u76 Z561 76),(R u76 Z561 76)⟩,⟨Z1216,Z4087,Z1216,Z1216⟩,Z1720,Z2393⟩,⟨⟨(R u7 Z701 7),Z3425,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1386,Z4151,Z1386,Z1386⟩,(R Z1901 u69 69),Z2541⟩,⟨⟨Z889,Z3654,Z889,Z889⟩,Z1496,(R u57 Z2067 57),Z2765⟩⟩,⟨⟨⟨(R u65 Z396 65),(R u121 Z3028 121),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1110,Z4039,Z1110,Z1110⟩,(R Z1613 u64 64),(R u76 Z2269 76)⟩,⟨⟨(R u76 Z577 76),Z3305,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u121 Z1258 121),Z4103,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1751,Z2418⟩,⟨⟨Z749,Z3491,Z749,Z749⟩,⟨(R u76 Z1413 76),Z4167,(R u76 Z1413 76),(R u76 Z1413 76)⟩,(R u110 (R u70 Z1949 70) 110),(R u52 Z2659 52)⟩,⟨⟨(R (R Z948 u67 67) u115 115),Z3716,(R (R Z948 u67 67) u115 115),(R (R Z948 u67 67) u115 115)⟩,Z1520,(R u121 Z2107 121),Z2791⟩⟩,⟨⟨⟨(R u76 Z450 76),(R Z3103 u116 116),(R u76 Z450 76),(R u76 Z450 76)⟩,⟨(R u71 Z1148 71),Z4055,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1635,(R u110 Z2356 110)⟩,⟨⟨Z619,Z3323,Z619,Z619⟩,⟨Z1312,Z4119,Z1312,Z1312⟩,Z1821,Z2442⟩,⟨⟨(R u1 Z802 1),Z3547,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1450 u61 61),(R u71 Z1993 71),Z2713⟩,⟨⟨Z989,Z3773,Z989,Z989⟩,Z1539,Z2183,Z2814⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u12 12),(R u52 Z2865 52),(R (R (R (R Z163 u2 2) u3 3) u8 8) u12 12),(R (R (R (R Z163 u2 2) u3 3) u8 8) u12 12)⟩,⟨Z1041,Z3859,Z1041,Z1041⟩,Z1566,Z2226⟩,⟨⟨(R u76 Z510 76),(R (R Z3237 u59 59) u61 61),(R u76 Z510 76),(R u76 Z510 76)⟩,⟨Z1193,Z4075,Z1193,Z1193⟩,(R u65 Z1682 65),(R u110 Z2380 110)⟩,⟨⟨(R u70 Z673 70),Z3385,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1370,Z4139,Z1370,Z1370⟩,(R Z1874 u5 5),(R u57 Z2493 57)⟩,⟨⟨Z860,Z3614,Z860,Z860⟩,Z1482,Z2040,(R Z2751 u125 125)⟩⟩,⟨⟨⟨(R u71 Z312 71),(R u57 Z2926 57),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1079,Z3881,Z1079,Z1079⟩,Z1586,(R u76 Z2256 76)⟩,⟨⟨(R u76 Z565 76),Z3293,(R u76 Z565 76),(R u76 Z565 76)⟩,⟨(R u57 Z1226 57),Z4091,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1725,Z2398⟩,⟨⟨(R u71 Z714 71),Z3443,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R Z1400 u12 12),(R (R Z4155 u51 51) u115 115),(R Z1400 u12 12),(R Z1400 u12 12)⟩,(R u6 Z1915 6),Z2547⟩,⟨⟨(R Z896 u66 66),Z3670,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1502,(R u57 Z2076 57),Z2771⟩⟩,⟨⟨⟨(R u65 Z405 65),(R u121 Z3041 121),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1120 7),Z4043,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1618,(R (R Z2297 u46 46) u61 61)⟩,⟨⟨Z590,Z3309,Z590,Z590⟩,⟨Z1269,(R (R Z4107 u51 51) u115 115),Z1269,Z1269⟩,Z1777,Z2422⟩,⟨⟨(R u76 Z766 76),Z3501,(R u76 Z766 76),(R u76 Z766 76)⟩,(R u76 Z1417 76),(R u7 Z1962 7),(R u52 Z2663 52)⟩,⟨⟨Z952,Z3725,Z952,Z952⟩,Z1526,Z2121,Z2796⟩⟩,⟨⟨⟨Z457,(R (R (R Z3180 u58 58) u61 61) u64 64),Z457,Z457⟩,⟨(R u71 Z1155 71),Z4059,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1639,(R u110 Z2360 110)⟩,⟨⟨(R Z628 u69 69),Z3331,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1320 u122 122),Z4123,(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z1830,(R (R Z2459 u46 46) u64 64)⟩,⟨⟨(R u1 Z811 1),Z3566,(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1454 u61 61),(R u71 Z2000 71),(R Z2724 u61 61)⟩,⟨⟨(R Z1001 u116 116),Z3803,(R Z1001 u116 116),(R Z1001 u116 116)⟩,Z1544,(R Z2194 u59 59),(R Z2829 u51 51)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z2889,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z1051 u69 69),Z3863,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1571,Z2234⟩,⟨⟨Z519,Z3245,Z519,Z519⟩,⟨Z1200,Z4079,Z1200,Z1200⟩,Z1695,Z2384⟩,⟨⟨(R u110 (R u70 Z679 70) 110),Z3412,(R u110 (R u70 Z679 70) 110),(R u110 (R u70 Z679 70) 110)⟩,⟨Z1374,Z4143,Z1374,Z1374⟩,Z1883,(R u57 Z2506 57)⟩,⟨⟨Z873,Z3620,Z873,Z873⟩,Z1486,Z2048,Z2755⟩⟩,⟨⟨⟨(R u1 Z370 1),(R u121 Z2936 121),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1093 70),Z3886,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1593,Z2261⟩,⟨⟨(R u76 Z569 76),Z3297,(R u76 Z569 76),(R u76 Z569 76)⟩,⟨(R u57 Z1234 57),Z4095,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1733,Z2409⟩,⟨⟨(R u71 Z723 71),Z3456,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1405,Z4159,Z1405,Z1405⟩,(R Z1926 u46 46),Z2577⟩,⟨⟨Z903,Z3690,Z903,Z903⟩,Z1511,(R u57 Z2083 57),Z2782⟩⟩,⟨⟨⟨Z417,Z3084,Z417,Z417⟩,⟨(R u7 Z1127 7),Z4047,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1623,(R Z2302 u61 61)⟩,⟨⟨(R Z602 u5 5),Z3314,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1281,Z4111,Z1281,Z1281⟩,(R (R Z1798 u67 67) u115 115),Z2429⟩,⟨⟨(R u76 Z777 76),Z3519,(R u76 Z777 76),(R u76 Z777 76)⟩,(R u76 Z1421 76),(R u7 Z1971 7),(R u52 Z2667 52)⟩,⟨⟨(R u52 Z966 52),Z3739,(R u52 Z966 52),(R u52 Z966 52)⟩,Z1531,(R (R Z2142 u46 46) u58 58),Z2802⟩⟩,⟨⟨⟨Z466,(R (R (R Z3184 u46 46) u58 58) u64 64),Z466,Z466⟩,⟨Z1164,Z4063,Z1164,Z1164⟩,(R u1 Z1649 1),(R u110 Z2365 110)⟩,⟨⟨(R u6 Z635 6),Z3339,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1334,Z4127,Z1334,Z1334⟩,(R Z1846 u116 116),(R u110 Z2463 110)⟩,⟨⟨(R u65 Z826 65),Z3574,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1460,Z2005,Z2729⟩,⟨⟨Z1008,Z3823,Z1008,Z1008⟩,Z1549,Z2209,Z2840⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z2900,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1060 6),Z3873,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1576,(R Z2245 u12 12)⟩,⟨⟨(R u76 Z557 76),Z3257,(R u76 Z557 76),(R u76 Z557 76)⟩,⟨(R Z1210 u72 72),Z4083,(R Z1210 u72 72),(R Z1210 u72 72)⟩,Z1707,Z2388⟩,⟨⟨(R u7 Z694 7),Z3418,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1379,(R (R Z4147 u51 51) u115 115),Z1379,Z1379⟩,Z1890,(R u121 Z2523 121)⟩,⟨⟨Z880,Z3641,Z880,Z880⟩,Z1491,(R Z2059 u72 72),Z2760⟩⟩,⟨⟨⟨(R u1 Z379 1),(R u121 Z2943 121),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1100 70),Z4035,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1609 u64 64),(R u76 Z2265 76)⟩,⟨⟨(R u76 Z573 76),Z3301,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u121 Z1251 121),Z4099,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R Z1744 u66 66),Z2413⟩,⟨⟨(R u71 Z730 71),Z3473,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R u76 Z1409 76),Z4163,(R u76 Z1409 76),(R u76 Z1409 76)⟩,(R u70 Z1941 70),(R (R Z2591 u116 116) u122 122)⟩,⟨⟨Z926,Z3708,Z926,Z926⟩,Z1516,(R u121 Z2100 121),Z2786⟩⟩,⟨⟨⟨Z440,(R (R Z3099 u116 116) u122 122),Z440,Z440⟩,⟨(R u71 Z1139 71),Z4051,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1628,(R u110 Z2309 110)⟩,⟨⟨Z612,Z3318,Z612,Z612⟩,⟨(R Z1294 u58 58),Z4115,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u52 Z1802 52),Z2433⟩,⟨⟨(R Z789 u72 72),Z3531,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1434,(R u7 Z1977 7),Z2701⟩,⟨⟨Z978,Z3759,Z978,Z978⟩,Z1535,(R u110 Z2161 110),Z2806⟩⟩,⟨⟨⟨Z493,(R u110 Z3204 110),Z493,Z493⟩,⟨Z1174,Z4067,Z1174,Z1174⟩,(R u1 Z1658 1),(R u110 Z2369 110)⟩,⟨⟨(R u6 Z647 6),Z3372,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R Z1347 u59 59),Z4131,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R Z1851 u116 116),Z2471⟩,⟨⟨(R u65 Z834 65),Z3591,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1468,Z2019,Z2736⟩,⟨⟨Z1022,Z3833,Z1022,Z1022⟩,Z1555,Z2218,(R Z2853 u115 115)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438390 ok2438390)
