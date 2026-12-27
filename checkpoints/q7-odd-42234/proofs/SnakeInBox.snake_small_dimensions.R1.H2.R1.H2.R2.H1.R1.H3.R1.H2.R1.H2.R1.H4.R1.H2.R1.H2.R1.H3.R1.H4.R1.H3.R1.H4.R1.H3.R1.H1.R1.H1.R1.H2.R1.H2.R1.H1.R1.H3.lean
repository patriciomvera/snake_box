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
private def s2438390 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3440987) (lf 286739) (lf 286739)) (lf 1450033) (lf 12175328513094859710530) (lf 8120999977)) (node (node (lf 14429905047) (lf 123156577386536) (lf 14429905047) (lf 14429905047)) (lf 66524279119913) (lf 5839151171) (lf 141303419363565)) (node (node (lf 14966595743) (lf 123158724870216) (lf 14966595743) (lf 14966595743)) (lf 9298023808194401697964) (lf 16711950553) (lf 141303956119745)) (node (lf 1384489) (lf 9445602263833815416992) (lf 123710025195735) (lf 3309867))) (node (node (node (lf 1679517) (lf 3309929) (lf 1679517) (lf 1679517)) (lf 1080961229026328744) (lf 14832771277) (lf 13355938164705535475786)) (node (node (lf 972878685320429704) (lf 125356405981236) (lf 972878685320429704) (lf 972878685320429704)) (lf 12416622761) (lf 118761551593620) (lf 2039929)) (node (node (lf 12953329821) (lf 138552693194836) (lf 12953329821) (lf 12953329821)) (lf 69823216672815) (lf 68725718605909) (lf 3449251)) (node (lf 32438747504683) (lf 46734412161093) (lf 9371954918371161129118) (lf 3227961))) (node (node (node (lf 3422740499) (lf 3252619) (lf 3422740499) (lf 3422740499)) (lf 33538930286613) (lf 100949364644900102929465414) (lf 132507057873125)) (node (node (lf 6241361947) (lf 128655075131446) (lf 6241361947) (lf 6241361947)) (lf 855787295844155546) (lf 122060220711062) (lf 1925339)) (node (node (lf 93469629776035) (lf 136354072559706) (lf 93469629776035) (lf 93469629776035)) (lf 140200551833759) (lf 121510733455565) (lf 3260687)) (node (lf 7315234853) (lf 1026932878649893058) (lf 123709890961617) (lf 3547567))) (node (node (node (lf 14295408787) (lf 3539325) (lf 14295408787) (lf 14295408787)) (lf 11437233557518980268054) (lf 12396716465226540220488) (lf 69826572574827)) (node (node (lf 14832607389) (lf 138550948364346) (lf 14832607389) (lf 14832607389)) (lf 95507501207548606221221916) (lf 136903762043093) (lf 1153061708313116862)) (node (node (lf 810742502202319010) (lf 1966192) (lf 810742502202319010) (lf 810742502202319010)) (lf 106115691421857) (lf 1826911) (lf 3178785)) (node (lf 3154468903) (lf 4899528773) (lf 6778806309) (lf 3211601)))) (node (node (node (node (lf 1335443) (lf 3318163) (lf 1335443) (lf 1335443)) (lf 62125695672361) (lf 5436448843) (lf 7583899689)) (node (node (lf 963870386419851410) (lf 131952670539816) (lf 963870386419851410) (lf 963870386419851410)) (lf 101717107974313) (lf 102157552558725185994768402) (lf 141303419347121)) (node (node (lf 14966579351) (lf 131954818023496) (lf 14966579351) (lf 14966579351)) (lf 1564735) (lf 51133398278171) (lf 9482770506746634698944)) (node (lf 3825541157) (lf 6644342851) (lf 123710025162959) (lf 3178801))) (node (node (node (lf 647199) (lf 3309933) (lf 647199) (lf 647199)) (lf 3557187619) (lf 15906611405) (lf 1941613)) (node (node (lf 50031738740763) (lf 136351522422836) (lf 50031738740763) (lf 50031738740763)) (lf 136902151184553) (lf 52232775720983) (lf 17181909176)) (node (node (lf 1008911880453079196) (lf 125358687682646) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 106115691405495) (lf 53332555767885) (lf 3383707)) (node (lf 58827831894059) (lf 11953940565910847266882) (lf 53332690051161) (lf 3440955))) (node (node (node (lf 10134659219) (lf 3449251) (lf 10134659219) (lf 10134659219)) (lf 11363464594523139899412) (lf 16040730831) (lf 139104127639781)) (node (node (lf 4093878293) (lf 139650191573046) (lf 4093878293) (lf 4093878293)) (lf 33539064504365) (lf 66526426882133) (lf 208915598770268)) (node (node (lf 29140078370853) (lf 1835104) (lf 29140078370853) (lf 29140078370853)) (lf 9371806279240076607646) (lf 123709890928845) (lf 3195157)) (node (lf 11879686309) (lf 47834058006599) (lf 9445746397716005191840) (lf 3342661))) (node (node (node (lf 14295670933) (lf 3441023) (lf 14295670933) (lf 14295670933)) (lf 101167352037526) (lf 132506252353743) (lf 69826438324303)) (node (node (lf 2214846487) (lf 117660629778496) (lf 2214846487) (lf 2214846487)) (lf 139101174472891) (lf 15101272279) (lf 141304358969537)) (node (node (lf 25841275035683) (lf 131957099724906) (lf 25841275035683) (lf 25841275035683)) (lf 106115557171377) (lf 53332690034719) (lf 3522851)) (node (lf 7449468967) (lf 119310502125765) (lf 7315693605) (lf 3375445)))) (node (node (node (node (lf 17717329929) (lf 3440993) (lf 17717329929) (lf 17717329929)) (lf 106114751783081) (lf 6241787981) (lf 61030211084387)) (node (node (lf 10805747849) (lf 100067638165556) (lf 10805747849) (lf 10805747849)) (lf 12953526455) (lf 51133264076821) (lf 1085498367919390896)) (node (node (lf 53330676293663) (lf 117661971955796) (lf 53330676293663) (lf 53330676293663)) (lf 35738356211759) (lf 12765561280206010400794) (lf 3195139)) (node (lf 92919941079177) (lf 5570650179) (lf 140202833862815) (lf 3424565))) (node (node (node (lf 1695903) (lf 3457393) (lf 1695903) (lf 1695903)) (lf 3691405331) (lf 5436465223) (lf 68726792478797)) (node (node (lf 87421711769747) (lf 105565330604086) (lf 87421711769747) (lf 87421711769747)) (lf 34638710399003) (lf 12617996333166656897046) (lf 140754200232120)) (node (node (lf 6644080675) (lf 136353804124246) (lf 6644080675) (lf 6644080675)) (lf 106115691372719) (lf 68725987057693) (lf 3195149)) (node (lf 837765199746654370) (lf 117111747289283) (lf 53332555800657) (lf 3162431))) (node (node (node (lf 1220629) (lf 3187075) (lf 1220629) (lf 1220629)) (lf 103366442524820) (lf 1712209) (lf 132507057823949)) (node (node (lf 10537361557) (lf 117660227125306) (lf 10537361557) (lf 10537361557)) (lf 68723570860061) (lf 53332287332425) (lf 1711436585126035516)) (node (node (lf 99517145063587) (lf 138553498501216) (lf 99517145063587) (lf 99517145063587)) (lf 35738356228129) (lf 139103322218653) (lf 3162391)) (node (lf 15906218149) (lf 118210990497987) (lf 7181475939) (lf 3342663))) (node (node (node (lf 47832446984211) (lf 98967321215016) (lf 47832446984211) (lf 47832446984211)) (lf 35737953558581) (lf 132506252353737) (lf 132507192090799)) (node (node (lf 4228112411) (lf 1572928) (lf 4228112411) (lf 4228112411)) (lf 106115557138605) (lf 123709622493385) (lf 141304224751857)) (node (node (lf 1324087980348203042) (lf 136355548954736) (lf 1324087980348203042) (lf 1324087980348203042)) (lf 141300197728417) (lf 69825498701903) (lf 3162407)) (node (lf 11879702695) (lf 936859236700815496) (lf 15839568036) (lf 3539285)))) (node (node (node (node (lf 630813) (lf 3228003) (lf 630813) (lf 630813)) (lf 132503030833321) (lf 100344827939109294114947140) (lf 59930565173291)) (node (node (lf 828750302433935496) (lf 116560312827956) (lf 828750302433935496) (lf 828750302433935496)) (lf 16711622839) (lf 121510599237829) (lf 811091)) (node (node (lf 10805829789) (lf 1736788) (lf 10805829789) (lf 10805829789)) (lf 69823350956063) (lf 53332555817037) (lf 3293443)) (node (lf 828759099802173604) (lf 1613893) (lf 140202699579551) (lf 3408183))) (node (node (node (lf 1812111379) (lf 3424627) (lf 1812111379) (lf 1812111379)) (lf 33538930286643) (lf 6375989323) (lf 68727060930605)) (node (node (lf 1286173) (lf 119858981978166) (lf 1286173) (lf 1286173)) (lf 11584834534455804051482) (lf 122060287959238) (lf 2072763)) (node (node (lf 6644129827) (lf 125358956118106) (lf 6644129827) (lf 6644129827)) (lf 140200686117023) (lf 123709890978005) (lf 3326221)) (node (lf 7315234859) (lf 125907840344261) (lf 12986944728738600452128) (lf 3375425))) (node (node (node (lf 1243022086335799314) (lf 3416479) (lf 1243022086335799314) (lf 1243022086335799314)) (lf 1499191) (lf 62127843418185) (lf 139104127590605)) (node (node (lf 12684894365) (lf 1523770) (lf 12684894365) (lf 12684894365)) (lf 68723839311917) (lf 12691792317210438565960) (lf 69826438225983)) (node (node (lf 99517413531813) (lf 136354743648356) (lf 99517413531813) (lf 99517413531813)) (lf 11806208975238779568160) (lf 8265136760400524181660) (lf 3162395)) (node (lf 3288719403) (lf 117661570228418) (lf 7181459491) (lf 3457357))) (node (node (node (lf 12282159251) (lf 109962437656616) (lf 12282159251) (lf 12282159251)) (lf 66524816023607) (lf 6107603027) (lf 1974385)) (node (node (lf 6375858207) (lf 138551351017536) (lf 6375858207) (lf 6375858207)) (lf 139101174472861) (lf 14564368585) (lf 141304224686273)) (node (node (lf 100617059360931) (lf 139654620758136) (lf 100617059360931) (lf 100617059360931)) (lf 9445602264933595545776) (lf 69825364451359) (lf 3162411)) (node (lf 12819226795) (lf 58829040083011) (lf 8121098341) (lf 3490135))))) (node (node (node (node (node (lf 548883) (lf 3490139) (lf 548883) (lf 548883)) (lf 26941189365801) (lf 120410282221763) (lf 6778593321)) (node (node (lf 100615985488019) (lf 125355600674856) (lf 100615985488019) (lf 100615985488019)) (lf 66524816023593) (lf 5839151123) (lf 132507192107217)) (node (node (lf 10671579287) (lf 125357748158536) (lf 10671579287) (lf 10671579287)) (lf 9298023808194401697948) (lf 16711885001) (lf 141303419248833)) (node (lf 26940786663461) (lf 4765294659) (lf 123710025195727) (lf 3457325))) (node (node (node (lf 1679533) (lf 3359083) (lf 1679533) (lf 1679533)) (lf 1080969475564880044) (lf 15906513101) (lf 13355938164705535475754)) (node (node (lf 972878685320413320) (lf 1474612) (lf 972878685320413320) (lf 972878685320413320)) (lf 136901614280873) (lf 120960574849172) (lf 206716306915384)) (node (node (lf 15100813469) (lf 139652204838996) (lf 15100813469) (lf 15100813469)) (lf 69823216672799) (lf 51133398294557) (lf 3482023)) (node (lf 32438613270563) (lf 55531042054213) (lf 9371954918370892693662) (lf 3277113))) (node (node (node (lf 5570224147) (lf 3375481) (lf 5570224147) (lf 5570224147)) (lf 11363464596172608782372) (lf 14027448523) (lf 139104396091627)) (node (node (lf 2214830101) (lf 131953610063926) (lf 2214830101) (lf 2214830101)) (lf 1548349) (lf 1777753) (lf 1925307)) (node (node (lf 1351717) (lf 138553095848026) (lf 1351717) (lf 1351717)) (lf 7084410014100092207262) (lf 121510733455517) (lf 3293455)) (node (lf 7315365933) (lf 1026937276964839618) (lf 123709890896033) (lf 3178821))) (node (node (node (lf 117108525670547) (lf 3359103) (lf 117108525670547) (lf 117108525670547)) (lf 105015642742935) (lf 114912858317001) (lf 62129856929839)) (node (node (lf 8117414157133615939732) (lf 139650460008506) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115557187765) (lf 14564384981) (lf 141304359002361)) (node (node (lf 1026915284316102818) (lf 2031736) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 106115691389089) (lf 53332690034775) (lf 3211553)) (node (lf 4228243499) (lf 5436416071) (lf 59930162520133) (lf 3342673)))) (node (node (node (node (lf 1597587) (lf 3342687) (lf 1597587) (lf 1597587)) (lf 62126769446953) (lf 5167996997) (lf 8120770601)) (node (node (lf 10805764245) (lf 136350717116456) (lf 10805764245) (lf 10805764245)) (lf 12416639157) (lf 1744981) (lf 132507057660081)) (node (node (lf 14966841503) (lf 136352864600136) (lf 14966841503) (lf 14966841503)) (lf 35738356244535) (lf 52232909905947) (lf 9482770504547611443392)) (node (lf 3825606697) (lf 5033746499) (lf 140202833862871) (lf 3244337))) (node (node (node (lf 647215) (lf 3342701) (lf 647215) (lf 647215)) (lf 3557187603) (lf 8707854109071898132676) (lf 68727060930667)) (node (node (lf 50031738707987) (lf 138550545711156) (lf 50031738707987) (lf 50031738707987)) (lf 16711688377) (lf 52232641470487) (lf 140754200232120)) (node (node (lf 1335331) (lf 1753174) (lf 1335331) (lf 1335331)) (lf 106115691405487) (lf 68725987057749) (lf 3227913)) (node (lf 58827831861283) (lf 112713432342723) (lf 53332690051105) (lf 3506491))) (node (node (node (lf 10403094675) (lf 3473785) (lf 10403094675) (lf 10403094675)) (lf 11363464596172608667668) (lf 14966972615) (lf 130307900350669)) (node (node (lf 6241361941) (lf 105565599039546) (lf 6241361941) (lf 6241361941)) (lf 33539064504349) (lf 53332287348809) (lf 208915598770236)) (node (node (lf 55528894308389) (lf 128657893703776) (lf 55528894308389) (lf 55528894308389)) (lf 1581121) (lf 139103322218709) (lf 3227925)) (node (lf 12685025453) (lf 1468216364308684866) (lf 9445746397716005126304) (lf 3162439))) (node (node (node (lf 117110136348821) (lf 3473791) (lf 117110136348821) (lf 117110136348821)) (lf 855785096552431766) (lf 123709085556937) (lf 69826438324271)) (node (node (lf 4228128799) (lf 119859653066816) (lf 4228128799) (lf 4228128799)) (lf 103916399665325) (lf 136903762043081) (lf 141304358904033)) (node (node (lf 30239321546787) (lf 136355146301546) (lf 30239321546787) (lf 30239321546787)) (lf 141300197728441) (lf 53332690001999) (lf 3178789)) (node (lf 7449600047) (lf 119311039013063) (lf 13134568224772871192612) (lf 3391829)))) (node (node (node (node (lf 13490266249) (lf 3490145) (lf 13490266249) (lf 13490266249)) (lf 132503030849705) (lf 6241755205) (lf 61030211084363)) (node (node (lf 12416458901) (lf 102266661453876) (lf 12416458901) (lf 12416458901)) (lf 136902151184567) (lf 12544200349672429731908) (lf 9445818464107209818288)) (node (node (lf 53330676293661) (lf 119860995244116) (lf 53330676293661) (lf 53330676293661)) (lf 35738356211743) (lf 12765570287405265141786) (lf 3219847)) (node (lf 101716705222821) (lf 6644392003) (lf 122610245099727) (lf 3473717))) (node (node (node (lf 1695919) (lf 3482023) (lf 1695919) (lf 1695919)) (lf 3959840803) (lf 6376005711) (lf 68726792478765)) (node (node (lf 102814874558611) (lf 109963377180726) (lf 102814874558611) (lf 102814874558611)) (lf 33539064487963) (lf 12617969311018801217558) (lf 2089213)) (node (node (lf 2886000675) (lf 138552827412566) (lf 2886000675) (lf 2886000675)) (lf 106115691372703) (lf 68725718556749) (lf 3244301)) (node (lf 1417261) (lf 125907840311491) (lf 53332555800609) (lf 3277119))) (node (node (node (lf 29139004465171) (lf 3219847) (lf 29139004465171) (lf 29139004465171)) (lf 101167217803412) (lf 53331750412365) (lf 132507057823917)) (node (node (lf 12684861595) (lf 119859250413626) (lf 12684861595) (lf 12684861595)) (lf 35738221977645) (lf 66526963769429) (lf 16980484317)) (node (node (lf 125905424130211) (lf 139653010145376) (lf 125905424130211) (lf 125905424130211)) (lf 35738222010401) (lf 139103053717709) (lf 3211543)) (node (lf 15906349229) (lf 118211393167559) (lf 6778806339) (lf 3162443))) (node (node (node (lf 47832447049751) (lf 100066832859176) (lf 47832447049751) (lf 47832447049751)) (lf 31339772813353) (lf 1008921229322191048) (lf 140203907735759)) (node (node (lf 6375596059) (lf 128655746220096) (lf 6375596059) (lf 6375596059)) (lf 106115557138589) (lf 136904298930389) (lf 141304224751841)) (node (node (lf 96218610196643) (lf 138554572243056) (lf 96218610196643) (lf 96218610196643)) (lf 106115288670369) (lf 69825498701855) (lf 3227943)) (node (lf 12819243183) (lf 972888033719779464) (lf 15369535652) (lf 3359063)))) (node (node (node (node (lf 630829) (lf 3309923) (lf 630829) (lf 630829)) (lf 132504104607917) (lf 14027432139) (lf 61030076801099)) (node (node (lf 972865490509791368) (lf 117659824472116) (lf 972865490509791368) (lf 972865490509791368)) (lf 106115288703145) (lf 121510330671253) (lf 811059)) (node (node (lf 12953329823) (lf 128657088397396) (lf 12953329823) (lf 12953329823)) (lf 69823216705591) (lf 68725987057755) (lf 3326211)) (node (lf 828755251310133384) (lf 46734143692867) (lf 9371954918371161194702) (lf 3424567))) (node (node (node (lf 3422724115) (lf 3473779) (lf 3422724115) (lf 3422724115)) (lf 31339638579221) (lf 7449731147) (lf 68726792429645)) (node (node (lf 2214830107) (lf 123157516910646) (lf 2214830107) (lf 2214830107)) (lf 11584834534455803985946) (lf 122060287959190) (lf 2089195)) (node (node (lf 87650737709102135901454371) (lf 1785946) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 105015911309487) (lf 123709890977997) (lf 3162383)) (node (lf 3288703013) (lf 125908377215173) (lf 12986944728738332016672) (lf 3408193))) (node (node (node (lf 1243039678521843730) (lf 3441021) (lf 1243039678521843730) (lf 1243039678521843730)) (lf 34638307680279) (lf 62128917192781) (lf 139104127590573)) (node (node (lf 14832378013) (lf 128655343566906) (lf 14832378013) (lf 14832378013)) (lf 68723839311901) (lf 12691900407449987498056) (lf 210015244632158)) (node (node (lf 125905692598437) (lf 138553766936676) (lf 125905692598437) (lf 125905692598437)) (lf 11806208975238511067168) (lf 9298167940976811344028) (lf 3195163)) (node (lf 3288719399) (lf 1646665) (lf 13060772240729089523746) (lf 3457359))) (node (node (node (lf 14429642899) (lf 116559507521576) (lf 14429642899) (lf 14429642899)) (lf 66524279136297) (lf 5704933443) (lf 7584211053)) (node (node (lf 10805829787) (lf 139650862661696) (lf 10805829787) (lf 10805829787)) (lf 139100905971885) (lf 16711885013) (lf 141304224555201)) (node (node (lf 95668787273890) (lf 139654889193596) (lf 95668787273890) (lf 95668787273890)) (lf 9445602264933595545760) (lf 69825364418639) (lf 3195179)) (node (lf 12819226791) (lf 58829979623499) (lf 7584129097) (lf 3178841))))) (node (node (node (node (node (lf 548899) (lf 3277149) (lf 548899) (lf 548899)) (lf 35737416622121) (lf 129207314784459) (lf 8121098313)) (node (node (lf 118209782145171) (lf 1376296) (lf 118209782145171) (lf 118209782145171)) (lf 11511308769138242404392) (lf 6107586627) (lf 132507192107185)) (node (node (lf 14966579355) (lf 1638472) (lf 14966579355) (lf 14966579355)) (lf 9298023808194401632412) (lf 1794139) (lf 9482770506747171700960)) (node (lf 3288670247) (lf 5033730115) (lf 140202833862875) (lf 3522861))) (node (node (node (lf 13691617436) (lf 3391851) (lf 13691617436) (lf 13691617436)) (lf 3691421747) (lf 14832738501) (lf 13355938164155175485482)) (node (node (lf 1269787) (lf 128654940913716) (lf 1269787) (lf 1269787)) (lf 16711622837) (lf 990910679573102740) (lf 141303956054201)) (node (node (lf 123708011454621) (lf 119861129461846) (lf 123708011454621) (lf 123708011454621)) (lf 96111964126363120197550110) (lf 68725718605901) (lf 3514795)) (node (lf 58827831877675) (lf 55531042086981) (lf 9371950412022486253726) (lf 3359035))) (node (node (node (lf 3422773267) (lf 3408249) (lf 3422773267) (lf 3422773267)) (lf 11363464596172608782356) (lf 14027448519) (lf 132507057873101)) (node (node (lf 4093911069) (lf 136351656640566) (lf 4093911069) (lf 4093911069)) (lf 35738222026805) (lf 53332287348821) (lf 1794235)) (node (node (lf 29139809902627) (lf 139652607492186) (lf 29139809902627) (lf 29139809902627)) (lf 9371810785588751483038) (lf 139103053766861) (lf 3326223)) (node (lf 90673421238059478307651620) (lf 1630279) (lf 9445746397716005191888) (lf 3195205))) (node (node (node (lf 12147990677) (lf 3383707) (lf 12147990677) (lf 12147990677)) (lf 104465954168998) (lf 123709085573321) (lf 69826572574799)) (node (node (lf 1302559) (lf 109964048269376) (lf 1302559) (lf 1302559)) (lf 106115557187757) (lf 123709622509769) (lf 141304358969585)) (node (node (lf 1026919682631049378) (lf 2064508) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 106115691323553) (lf 53332690034767) (lf 3277089)) (node (lf 7449468971) (lf 5436416069) (lf 59930162520101) (lf 3227987)))) (node (node (node (node (lf 1597603) (lf 3375457) (lf 1597603) (lf 1597603)) (lf 11216124826914795126824) (lf 7315497035) (lf 1621361844068057160)) (node (node (lf 14563860629) (lf 138549740404776) (lf 14563860629) (lf 14563860629)) (lf 136901614297269) (lf 48933972369429) (lf 1153054011731837136)) (node (node (lf 8191210140627843104918) (lf 138551887888456) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 35738356244511) (lf 12765570287955625001034) (lf 3162371)) (node (lf 89462576903014139050622984) (lf 5570617411) (lf 123710025162911) (lf 3375413))) (node (node (node (lf 148439304618014) (lf 3285391) (lf 148439304618014) (lf 148439304618014)) (lf 3959873587) (lf 1695823) (lf 68726792478821)) (node (node (lf 10404224882845128286226) (lf 139650057355316) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 16711622825) (lf 12617996333166656897094) (lf 16711876792)) (node (node (lf 2617548835) (lf 128657222615126) (lf 2617548835) (lf 2617548835)) (lf 106115691405471) (lf 53332555767837) (lf 3293449)) (node (lf 10994736874783114616866) (lf 117111478853827) (lf 53332690018385) (lf 3522875))) (node (node (node (lf 10403111059) (lf 3506553) (lf 10403111059) (lf 10403111059)) (lf 103915996881045) (lf 16040714439) (lf 130307900350637)) (node (node (lf 6241624093) (lf 109963645616186) (lf 6241624093) (lf 6241624093)) (lf 68723570860085) (lf 66526963769431) (lf 208915598639164)) (node (node (lf 55528894341157) (lf 131956428636256) (lf 55528894341157) (lf 55528894341157)) (lf 35738356260921) (lf 123709890928797) (lf 3277077)) (node (lf 15906250925) (lf 1468220762355195970) (lf 9445746397715736690848) (lf 3211591))) (node (node (node (lf 954862087519248530) (lf 3506559) (lf 954862087519248530) (lf 954862087519248530)) (lf 104465886920854) (lf 132505178579145) (lf 13503521126143666798638)) (node (node (lf 6375612447) (lf 123158187999296) (lf 6375612447) (lf 6375612447)) (lf 103916399665309) (lf 14564384969) (lf 141304358904001)) (node (node (lf 30239724216359) (lf 138554169589866) (lf 30239724216359) (lf 30239724216359)) (lf 106115557105825) (lf 69825498701911) (lf 3227941)) (node (lf 91277957943850287122169894) (lf 119311039013061) (lf 130307497435301) (lf 3424597)))) (node (node (node (node (lf 13423149193) (lf 3514795) (lf 13423149193) (lf 13423149193)) (lf 132504104607919) (lf 7315497029) (lf 61030211084331)) (node (node (lf 14563942549) (lf 105565196386356) (lf 14563942549) (lf 14563942549)) (lf 12416639145) (lf 12544200349672429731860) (lf 1153054011731607728)) (node (node (lf 1297071879269629980) (lf 123159530176596) (lf 1297071879269629980) (lf 1297071879269629980)) (lf 69823350956087) (lf 1810525) (lf 3227907)) (node (lf 97318121808009) (lf 13356277955) (lf 122610245099679) (lf 3522869))) (node (node (node (lf 13825851550) (lf 3359091) (lf 13825851550) (lf 13825851550)) (lf 3959840787) (lf 7449747535) (lf 68727060930661)) (node (node (lf 120407060603027) (lf 116560447045686) (lf 120407060603027) (lf 120407060603027)) (lf 34638576115739) (lf 12617996333166656798742) (lf 2072811)) (node (node (lf 3422871587) (lf 139652339056726) (lf 3422871587) (lf 3422871587)) (lf 140200686117047) (lf 68725718556701) (lf 3260685)) (node (lf 3288703019) (lf 125908377182403) (lf 12986944728738600517712) (lf 3309887))) (node (node (node (lf 46732801122323) (lf 3375485) (lf 46732801122323) (lf 46732801122323)) (lf 103366241058964) (lf 62128917192783) (lf 139104396091597)) (node (node (lf 14832345243) (lf 123157785346106) (lf 14832345243) (lf 14832345243)) (lf 35738221977629) (lf 66526426865737) (lf 1153060608667254972)) (node (node (lf 125905692565667) (lf 1867876) (lf 125905692565667) (lf 125905692565667)) (lf 35738221944865) (lf 139103053717661) (lf 3227927)) (node (lf 8707709976289488486564) (lf 118211393151171) (lf 6778806307) (lf 3260747))) (node (node (node (lf 1252030385236402194) (lf 102265856147496) (lf 1252030385236402194) (lf 1252030385236402194)) (lf 66524279136309) (lf 1080978823360118984) (lf 140203907735727)) (node (node (lf 4228112407) (lf 131954281152576) (lf 4228112407) (lf 4228112407)) (lf 139101174472885) (lf 15101272277) (lf 141304224751809)) (node (node (lf 100616656707747) (lf 139654083887216) (lf 100616656707747) (lf 100616656707747)) (lf 141300197630113) (lf 69825364451415) (lf 3326247)) (node (lf 16040468655) (lf 972891882211819656) (lf 129757741613220) (lf 3408215)))) (node (node (node (node (lf 147339658756124) (lf 3342691) (lf 147339658756124) (lf 147339658756124)) (lf 132504104607913) (lf 15906480331) (lf 61030076801067)) (node (node (lf 972878685320429716) (lf 119858847760436) (lf 972878685320429716) (lf 972878685320429716)) (lf 12953526453) (lf 120960776315076) (lf 679987)) (node (node (lf 15100813471) (lf 131955623329876) (lf 15100813471) (lf 15100813471)) (lf 69823216705583) (lf 53332555816989) (lf 3350935)) (node (lf 828759099802173576) (lf 46734412128323) (lf 8265145767599913156766) (lf 3178809))) (node (node (node (lf 5570207763) (lf 3506547) (lf 5570207763) (lf 5570207763)) (lf 33538661834773) (lf 7449731143) (lf 68726792429613)) (node (node (lf 1946378261) (lf 125356540198966) (lf 1946378261) (lf 1946378261)) (lf 11584825526706189451290) (lf 118761685827734) (lf 2089179)) (node (node (lf 11208532131) (lf 128657491050586) (lf 11208532131) (lf 11208532131)) (lf 140200551866551) (lf 139103322218715) (lf 3211535)) (node (lf 4094042157) (lf 125908377247941) (lf 12986944727638820388896) (lf 3440961))) (node (node (node (lf 10537312403) (lf 3473789) (lf 10537312403) (lf 10537312403)) (lf 11437260579666835947558) (lf 62128917192777) (lf 9298226494919463764140)) (node (node (lf 12684861589) (lf 131953878499386) (lf 12684861589) (lf 12684861589)) (lf 68723570810925) (lf 123709622509781) (lf 210015244632126)) (node (node (lf 125906229469349) (lf 139653278580836) (lf 125906229469349) (lf 125906229469349)) (lf 11806208974138999439392) (lf 9298167940976811278492) (lf 3244315)) (node (lf 4228259887) (lf 44535120453701) (lf 1876069) (lf 3490127))) (node (node (node (lf 12282224791) (lf 117659019165736) (lf 12282224791) (lf 12282224791)) (lf 35737953542185) (lf 5704933395) (lf 7584211025)) (node (node (lf 10805829783) (lf 116561655005256) (lf 10805829783) (lf 10805829783)) (lf 139100905971869) (lf 136904298930377) (lf 141303956250849)) (node (lf 100067236446375) (lf 9445602264933595480224) (lf 69825364418591) (lf 3244331)) (node (lf 16040452263) (lf 58829979639883) (lf 7584129065) (lf 3359067))))) (node (node (node (node (node (lf 141841429446674) (lf 3342685) (lf 141841429446674) (lf 141841429446674)) (lf 35737416605737) (lf 1679437) (lf 8121098281)) (node (node (lf 118209782210711) (lf 128654135607336) (lf 118209782210711) (lf 118209782210711)) (lf 106115288719541) (lf 6107586579) (lf 141303419347153)) (node (node (lf 12819095703) (lf 128656283091016) (lf 12819095703) (lf 12819095703)) (lf 9298010295745849426076) (lf 52233044189211) (lf 9482770506747171569856)) (node (lf 3288670245) (lf 5570601027) (lf 123710025195679) (lf 3440943))) (node (node (node (lf 385055) (lf 3457387) (lf 385055) (lf 385055)) (lf 3959857203) (lf 15906480325) (lf 1071986469458493610)) (node (node (lf 50031738724379) (lf 131953475846196) (lf 50031738724379) (lf 50031738724379)) (lf 12953526441) (lf 1761367) (lf 17181909208)) (node (node (lf 15101075617) (lf 123159664394326) (lf 15101075617) (lf 15101075617)) (lf 96114251527134608588390430) (lf 68725718605853) (lf 3547567)) (node (lf 32438747488291) (lf 11953940561512800755778) (lf 1843297) (lf 3391803))) (node (node (node (lf 5570256915) (lf 3424633) (lf 5570256915) (lf 5570256915)) (lf 11363446580124630417428) (lf 14966989007) (lf 132507057873069)) (node (node (lf 6241394717) (lf 138550679928886) (lf 6241394717) (lf 6241394717)) (lf 68723839311931) (lf 48934106603593) (lf 2072701)) (node (node (lf 55528894275619) (lf 125359358771296) (lf 55528894275619) (lf 55528894275619)) (lf 9371810785588483047582) (lf 139103053766813) (lf 3178773)) (node (lf 12684992683) (lf 47833655337027) (lf 8302034753247350751392) (lf 3227973))) (node (node (node (lf 14295474325) (lf 3408255) (lf 14295474325) (lf 14295474325)) (lf 104465954168982) (lf 132505178595529) (lf 69826572574767)) (node (node (lf 2214846491) (lf 116561118134336) (lf 2214846491) (lf 2214846491)) (lf 106115557187741) (lf 136904298930391) (lf 141304358969569)) (node (node (lf 1368103) (lf 2080894) (lf 1368103) (lf 1368103)) (lf 141300197744801) (lf 69825498701915) (lf 3293473)) (node (lf 4228243495) (lf 5973286921) (lf 7315693637) (lf 3277139)))) (node (node (node (node (lf 13020446866) (lf 3408225) (lf 13020446866) (lf 13020446866)) (lf 11216124835161333678124) (lf 5436448837) (lf 1925227)) (node (node (lf 14563942551) (lf 139649252048936) (lf 14563942551) (lf 14563942551)) (lf 106115288719529) (lf 51132995624981) (lf 1153054011731837104)) (node (node (lf 1318945) (lf 139651399532616) (lf 1318945) (lf 1318945)) (lf 69823350956091) (lf 12765570287955625000986) (lf 3187075)) (node (lf 97318121824421) (lf 6644359235) (lf 140202833862863) (lf 3391797))) (node (node (node (lf 1433759) (lf 3309935) (lf 1433759) (lf 1433759)) (lf 3691405347) (lf 5436465227) (lf 59930565189677)) (node (node (lf 10404368998033204142098) (lf 102266795671606) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1531963) (lf 103366625961301253300994070) (lf 140754200232120)) (node (node (lf 2885984291) (lf 131955757547606) (lf 2885984291) (lf 2885984291)) (lf 140200686117051) (lf 68725987057741) (lf 3178765)) (node (lf 102815948431523) (lf 125907571876035) (lf 53332690018337) (lf 3277117))) (node (node (node (lf 84672462880915) (lf 3539321) (lf 84672462880915) (lf 84672462880915)) (lf 103366442524836) (lf 16040845519) (lf 139104396091621)) (node (node (lf 10805813403) (lf 116560715481146) (lf 10805813403) (lf 10805813403)) (lf 68723570860077) (lf 66526426882121) (lf 1711436585126035516)) (node (node (lf 10773348923201055662114) (lf 136354475212896) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 35738356260897) (lf 139103322218701) (lf 3326229)) (node (lf 12684992677) (lf 113812943986883) (lf 9445746396616225063072) (lf 3227975))) (node (node (node (lf 1237015) (lf 3539327) (lf 1237015) (lf 1237015)) (lf 1515577) (lf 132506252353741) (lf 132507192090831)) (node (node (lf 2080595991) (lf 125357211287616) (lf 2080595991) (lf 2080595991)) (lf 139100906021045) (lf 16711885015) (lf 141304358772929)) (node (node (lf 1324083581899038754) (lf 139653681234026) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 141300197728433) (lf 53332690001951) (lf 3309861)) (node (lf 11879702699) (lf 972891882211819716) (lf 15839568068) (lf 3490133)))) (node (node (node (node (lf 368669) (lf 3195235) (lf 368669) (lf 368669)) (lf 106114751766697) (lf 7315628109) (lf 59930565173323)) (node (node (lf 12416458889) (lf 109963242962996) (lf 12416458889) (lf 12416458889)) (lf 136901614297257) (lf 12544200348022960848916) (lf 1153054011597390000)) (node (node (lf 1297089471455674396) (lf 125358553464916) (lf 1297089471455674396) (lf 1297089471455674396)) (lf 69823350956079) (lf 53332555817045) (lf 3260675)) (node (lf 6789194545579406164104) (lf 111063963566275) (lf 140202699579599) (lf 3359031))) (node (node (node (lf 1543675923) (lf 3391859) (lf 1543675923) (lf 1543675923)) (lf 1482805) (lf 5302214727) (lf 68727060930637)) (node (node (lf 981871590655615122) (lf 117659958689846) (lf 981871590655615122) (lf 981871590655615122)) (lf 11584834534455804051498) (lf 12617996332616565440534) (lf 2072795)) (node (node (lf 6644097059) (lf 123159932829786) (lf 6644097059) (lf 6644097059)) (lf 140200686117039) (lf 105180088500219139439820828) (lf 3293453)) (node (lf 3020251173) (lf 117111747322053) (lf 12986944728738600517664) (lf 3350935))) (node (node (node (lf 46732801187861) (lf 3391869) (lf 46732801187861) (lf 46732801187861)) (lf 846777897163456660) (lf 53331750395977) (lf 139104396091565)) (node (node (lf 10805813397) (lf 125356808634426) (lf 10805813397) (lf 10805813397)) (lf 68723839311925) (lf 66526963769417) (lf 2089087)) (node (node (lf 125906229436579) (lf 128658162139236) (lf 125906229436579) (lf 125906229436579)) (lf 11806208975238779568176) (lf 9298167940976811344076) (lf 3277079)) (node (lf 1433647) (lf 113263121064130) (lf 7181459523) (lf 3342667))) (node (node (node (lf 1252047977422446610) (lf 105564391079976) (lf 1252047977422446610) (lf 1252047977422446610)) (lf 35737953558569) (lf 5839167571) (lf 1144045712696787118)) (node (node (lf 6375596055) (lf 136352327729216) (lf 6375596055) (lf 6375596055)) (lf 139101174472877) (lf 136903762026697) (lf 141304224686305)) (node (node (lf 100617059377319) (lf 138555109113976) (lf 100617059377319) (lf 100617059377319)) (lf 7121298999747529801888) (lf 69825364451407) (lf 3457321)) (node (lf 11745452199) (lf 972891882211803272) (lf 129757741613220) (lf 3424599)))) (node (node (node (node (lf 1417373) (lf 3424613) (lf 1417373) (lf 1417373)) (lf 864788446912544936) (lf 14027432133) (lf 58830516477995)) (node (node (lf 972878684649324680) (lf 123157382692916) (lf 972878684649324680) (lf 972878684649324680)) (lf 136902151184565) (lf 120960776315028) (lf 203416228479026)) (node (node (lf 123708011454623) (lf 136353669906516) (lf 123708011454623) (lf 123708011454623)) (lf 69823216705567) (lf 51133398294605) (lf 3416479)) (node (lf 828759099802157192) (lf 55531042021443) (lf 9371954918371161194654) (lf 3211577))) (node (node (node (lf 1812127763) (lf 3539315) (lf 1812127763) (lf 1812127763)) (lf 29140480991253) (lf 7449862223) (lf 110016382146554406048989228)) (node (node (lf 4093878299) (lf 1490998) (lf 4093878299) (lf 4093878299)) (lf 11584834533905444192282) (lf 999917878962077846) (lf 2089147)) (node (node (lf 11476967587) (lf 131956025983066) (lf 11476967587) (lf 11476967587)) (lf 140200551833775) (lf 123709890977949) (lf 3244303)) (node (lf 7315267629) (lf 954875284611965122) (lf 141302345490641) (lf 3522881))) (node (node (node (lf 12147925139) (lf 3506557) (lf 12147925139) (lf 12147925139)) (lf 11437260579666835947542) (lf 12396644407632502292552) (lf 1957999)) (node (node (lf 14832345237) (lf 136351925076026) (lf 14832345237) (lf 14832345237)) (lf 68723570810909) (lf 119311441764553) (lf 210015244501054)) (node (node (lf 125906229502117) (lf 1917034) (lf 125906229502117) (lf 125906229502117)) (lf 106115691421873) (lf 9298154428528259072156) (lf 3277083)) (node (lf 7449485359) (lf 48933166964805) (lf 7315693667) (lf 3178833))) (node (node (node (lf 14429708439) (lf 119858042454056) (lf 14429708439) (lf 14429708439)) (lf 66524816023605) (lf 6107619411) (lf 13577312605488510795824)) (node (node (lf 12819112095) (lf 117661166649416) (lf 12819112095) (lf 12819112095)) (lf 7084401006900703232156) (lf 15101272265) (lf 141303956250817)) (node (lf 100067236438178) (lf 9445602264933327044768) (lf 105784551419033653416149022) (lf 3260715)) (node (lf 16040583343) (lf 58829979607107) (lf 8121000009) (lf 3391835))))))
set_option maxRecDepth 524288 in
private def p2438390 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1f1e42087c68fc3014412247c58fc2214c3e24b478a061ac25a2c01301312d0e009850301412d0628d86c8967f140c356485790b2215c36549ab88c226ac0164b3d80260672357c7010d5d28f60408a3c967711fc4894b398e0611c434a4b37877217ba527c653149d1f2e42887ca966b26a436e8b33861e22c2598c85b102214c436680c50b6d2cbe1918b2d8afa1b7a595c5550aa60092594c54f0aa200922b5c56b0b7610c42564b278042008c17f4b25898a2aea591c33300fa099a590c8db058e23ca58fc22d0616097241bc8370d3d0f7e1ef83dd0b692c760a985f09637084c33a8694957f134423c8abe96330ab43544b1783960bfa58ac227044a22ba589c4e1093d2c462e8895e8e77214439d4ac58d3e2b142564757805a01d43a0882d0ead2c3e1138242961b1b9435347ed90921fb240fc849103d2c2e18a8225105e09c45834b09810212ea583c85b0f36097a423c847109221a436e4b0582ba065a581c2a706ed2c064eb86da959b132c5664aff8cbe1b72418c833106129ce539849295fb1bdc2e64afb861e1b72533ca670db51cfe39f802c947328e42db4813902a204a57cc62b0d91208e0a185f28e431c8402887910489188e411862295ef0ed42f74af58c521a42579c2990d592bc631485f095df0b34366471f8e3e215c4174aed89f61a9a575c29106fd2ba6366814b15cf21843ca824295cb29bc3664ae38d922b8653786da95bf16dc3668add940a203a56dc29901412b66112824295af02942874ad581022a22569c34f0b6d2b4627086a69387270c0164acf89a22b3622e85b495970974434879b90921e6a4f2c9e509292b26040829101412b1e04080a0958b1fd442c883695871b8c3534ac194ca210a55fc3a309252af632f8690957711dc2494ab98ac616d255bc6610db52ad615186a8956711dc24a47bf861e27d2393c7270f7d2ac62b686da955f0a341274aad850e0e02555c4810e192aa6185825e954f18b4365471190a61c424d7c9af00592a96112825e954709fc11382c504851cbe397801c95430b5c13f899f8d9a281c351470f933e211a386c70f0e192a7e31686c8905f0b5c366466d805a19b43a18809105d2a7602380ae953706940d5850f0a1a029c05587d387fe0fec4d6430390a21f4a180c303003e0c02521c46f1485278617c89e09533108c20f85ee952f0a3c132465d885200942a8865c952b10941e14a93910a241430489608a8f241430188848a8b151c2a24a918ce6119c34a4a8f854e049c0504a8d89fe1732545c2f504a12a2627184bc950f019c2a684a4950b08741bc4a8382a22a060b9819a94ff05d41344a7d8b1229ee1e984be94f318a42f74a778ac616da53ac31b147529ce4ed88448fe70a9435447298e521fcc2564a718d9229be4ea885494db13bc3534a6b8c5219fa534c3150dbd299e4e484ac8fef21243fb4a6590ca1fca531c2a50d6129861528a5f89de1ab23d9c02d064a1d0441687b294bb057452dc6410be129663a888510ec128c62198a3093db0a6c4f64a5785c6093a52ac29b043a0dda3a2c80b0e3b00b438e874494a70b3415c47eb8fd621644074a51872a0f5a527c6510049293614b86ac9497130c3564a49933a1b32523c64f148b0eec2f74a438ca21a5a516c6551459290619a89f0933b26743c84a3f933a1fb251ec32904cd28ee2b686de9473275440647ef83f600d2392c7ef0d9a1c9442f4a378f1e1eea51ac571146716ec518c4350db528be14f86aa8f1f21643c74a2d8cae0092515c2a90d5928a61db849c944f1c844234a258f121d6642887589447211c42487bc9443130c3534a1f8dbe10fc36e4a1d805a02bc39e875b90a61d6a50dc4f70d592866431878c942f12b421e86da90c71ca443186de942b08741bf4a1382ba17c2508c3bd0049283e14682668eef0b1c36647238e461dda506c69f0f1a219441a4a0b8cb60092504c2a90d51281e4228a0590b2215a501c4e714031c0435349ff89c21ab24fec4e10d5527ee14686ac93f31ba435449f789d61a9a4fac5670dbd27ce2b084ba93e30a1c13349ef89ba162c25d49ed843a0e024f5c72910c61b724f4c2c5056d1e56393879493cb27943f549e78f1e279638f89e3908a1a8a4f0c2f70049277e4eb86a293bb1c943f749db90b21faa4ecc2a30d59275e42189d590ca218a4e9c51b0d991dce420877293a31bd44e7c2930d51273615b87a58e521e924e5c4f70d4d27263fb884910d1271e14f89c58dfe1aa24e1c73f0f9f21043e749b393661e3a4e0c6fd0d4d26fe3af877f905a1dfa4dec227059a090a4ddc2f305e200924dcc4e1097526de2f985f1084e194c012482390aa219441149b583fe00d24d9c859108926c602884948a8b151401249af8e7a1c4e00e87130e611c363868006935b001c00e870d10a21cba3cbc8650f2d26ae39d88510fbd26a618d86dc934f18d44d2c2d70d95268e003802d0e22214c39e49a18e7a00b24cfc6c9133b1c8442d499b852a02824ccc0810979265e13c86a2932b09e445f499382ba17ca4c8c27f1161263e458898d850621ca4c5c4c312fa12741dd8989930e249c26b88fe930f13342678900930b260c458827f1121260e13a8279112926064b189550bf225824bfc929099a251a4bec97d12fe2444266891492ff134c264892692fb247c49884c5129d) (q (ReplayFast.packedGroup 6 0x143c28686df0862102408780e911f6029c055838b17862a6c15b82c305920dec1be872f04de0a4c100873b0e1a23245ad816903d91e1e2ea85d308fe21a443387f70ff212b4287850d01562e9a28cc22708fe122c3c387d90fba1ff43c687e510ce12c436f85188f0f2ee44b242b189f61fc20d4c14b044e11fc24589c30fb21f743fe8787158a20343c687e50fce219c3ff84b1177a23ec28c87ff029611fc287850d05622c3c1378273035114663ff88fb0296089c28e8519139e23241398071161e091c02d82c9178b1d2c3994bbd81ea0c7436d843d0e6a1cec3a68765177a143c2db80a702292ef6113851d0a321cbc1648249006e016a4e1c9650ba2270c3c78bbd17871ad44b74bbd8ffe17445de86b511e52f061378bbe977b2ef41498bbf89f61aaa5dec31b0d6a23025ddc03f0a252ee635a8b10938711fc3fa84b1095a03d443385d30c06259c18e86db087a270c1e5469f8d3e23625dbc26f0d551a7e5c5869e971f21fc30089408d3f1a7c4be8b8f122e25644418947114224a449c8bb58502089c23b85170d462114421884d13b61ff45328bb3902612b45d8cbad0b692ebe438860111512e3e5c789628d3f288434f8954800f0e9c00387c8975b0e3c218849307ba103c5d1469f923224ac49d89490d3e228a5d5c5030d4d1a7e34f88849703089c3fe47f185561aaa39cc6b5127918be5c080ac895f08a438a875c8353029c05487f5101e16d42db810f081210bc08a87f10ec21d8c257837b06fe0c0c39d871307160b0c1008401035218bc39c4ba985321aa25ccc5d517312e9e3018b98974b10dc5d1c3a70f861f2e3e583ca97430c741878b8297370c743ab4b878eaa1cfa52cc4c5129120063fe88668d3f11e4113851717361fd440784ad096216d42db843101d21a7c139827d0fe2143c40087ed172e1f6a3f8c0e9014e02ac08a8a5900e91a7e218814b08f21a7c2e985d5172e1fa43f887c10f2a143c2868b0f014e02ac2048b86972f17542e9849315660e8c02a8b968d3f052c23c82270fb61a7c40087950a1e14343ff8b0f014e10241648b9f822a2e7638d87649737145c23c822713b61e3c3fc87fd09262acc3ff850f0a1a174c2ea85d107460e9402b805501522e642568a65101a16d42db842f0fab045420087d50ec92e6621b8b978796001c3e84b95863e0c745c14b93844e276c3c787fd048e2c3c2e985d500ae0154164870d0e5e14a41d28492972325545c7c60111092e36300887c971724ec495856312912e263b18114970f0b244d64b858ec204525c1c4790a2e16d42db8a310e6a1d9408a80bb0186143c24a87ed100128661878a190ffd2e063ad89a096670be4516497f92fe0a0c13f887092ff21dc140889490b3216413d828111212166438827510e51ffe16287fe90a7214c42c893710cb15d449348598ace15b4492485392a624d42b1894490a308b412e484989420e5425e4841929e146c4a045998b2e166401a483f888e112c1fa483d8d4625fc3008881099a21f241dc45b08aa26ba41cc88109ae21e241bc8b31036233241ac9530a362512416c8c511be206c4bc481d905a2072419c30f063622c2416c6df10362cca40ec8cb14d222ba40dc31b0dbd167e46c88bf045a0c6c15b459b8b3e00c42cd4819876a003a40bc4a101be127240ac08504cd20261668635100626743654803829626f23ffc22704fa052c12147b7861609dc1ab401d8f6e0072003c7b7000d1dd63db87748e9f1edc3a7402d901200b238cc8090e311d9e40487668e5b20243964735905a1cd238dc82d0e351c5e41687168fab20b43ea478390821e0a3a1c8410e851c5642087148f4321043d0476d90821db23aac8410ea91d2e420874a8e57210439545db90a6176a3bdc8530ef51d2642987488f6321443d8477990a21de23b8c8510ee11d4642887508fb721243ed47fd90b220da3fcc8590ffd1e9e42c87a68fb321943ec47c190ca1ff20e2c7c1038904ee3e0813a8f5b1f043d64741902a1d023f3c81510051f9640a87f8888320cc22044199066106239cc8330e711a7e41f869e8fbb20f434f47db90721a7a3ecc8350d3d1e1e41d869e8bb7205c2ed4785903a176a3c1c8190bb51da640d85da89131f9c24447438fca1222220c7db08811d063ee844088331f6420c41ed8f0e07b20e2c78503891ce63c181c482771da409d402d8e8600b239ac7410059007639c801c8e671ccc00e471b8e6a0072003c71b000d1c6638c80068e2f1c5c00347158e2a001a5bfc4290049262e350898a968f0ab45a34b43855a2d0a591c29116452df6303896296f70a7c52b4b79802602825bbc5010d612dd609385ce96e704841c04b71889e111c34a4b6f8d1e112434b4b6d80260fd2413c833104d215e42b86a296d7289c3514b698026028a5b3c915123e24444be8b5d93be2ac2412c2430f2321243c8473d90b22092067c0cf06f51cc65b08669005a1cf4429873116ba18cc318801c875f0ebc1cb4b65877217da42bc85710892d8e23f89108c8b191432380248e771cec0164b618a622d7e16f86cc96bb1b2c36482df05ba14bc00e4b5b83d607a412e4b5986462d5e2b986de96ab032c1224737803a202439b4b538aea11fc2564b5181be171a5a7c62b0d952d3628d891288471a3c2118694969728143fa47118e22001a5a4c51b15f1) (ReplayFast.packedGroup 6 0x1ad44b785d90e2e1c343b2872f022a103c2de47398732208a217c14b172504ce1c4850d0b6a102c217872f06061c342ec84008153089c1c78169110a02a4140882d0ace15cc2b889131286180426989390d4621144258843109a276c3c7873d0e462754409873913421cfc39d87610f1204cc3fe862510e2124c24a838900ae01543898715081e04c42de8aa3022921c629685290e251896140820f844e21c2099c72b1226134c14082270d3211ec23e8715028a2a8c1238b0f00ae123c16481150e2616f422884570812116c008893f041e063435a8bb5026624f432f8624905b2214140891909a61a8c421884d13aa204c49d86df061e2e52054c0a914da25da054c0a9105a159c53689408e730c7436e866b0e7120b636f830f06120abc5e3882d11ee2fae040829104cd2f1e36f830f17d5080e47381c5939e22d2054c8670ff221a41138a6d123e250423c85170ace1f6c287850d014e02ac0548bc70726219c3fc886f153617641fd83fd0c2e1c44386872f13420b240a4820303892fb623d847d0e192fae2778be98d560aac4784be789de1fc25f2cbdb0ffa2f8e2438714871f22141c7816917c22b444b14be18c0225525efc60b12050e3e1c7894897bb138c584438f871e259c2b3893a97b7175c24287fc97b304542de438f871e259a5ebc4e309391a7e0a18aa2871f252434f8965071e228a5eac357030e2c3a5e9c4570b690e3e1c7830f0dbe21a443787910e4e2f3a5e8c1430be12f3e1628963110a09fc5e6caa3030e0d5a1c7cbcd0986089c4b18885071e135c1408869120a1e441dd849d09422cac028865b048e050c2fb4bcd871e21a45138963179222125e5c5f30bde07440b04bb58c9e1a325d9ca9908e50e3e36d865f11e20e3c327868d0d1e086c5958a9917412ec610583569743278436a4b838102099a438c2c90292090a34fcad102d10e3e4388ab712c105a642981690bba0e3c34f8921128625444558933111a25ec28b84c5044e227c36f881b063e0c7418788c711f2273c4bb82810d4621344098b82913f131423b886910da1fb43fb8bb30fb51a7e2ee88530d3e25f444f897912a6223c49a8923128a2ed4456489f8d3e25f4429889f122224c443e89251136249c23c851705021a8c4228843109a1fe44ea88130a1e1b7c0548ba0913f228c429869f12fa1ad449d8949044e17745d8847f10d221b43f687f7144e1f6c40984ad17961a8c140889f10f52f2e44f891e97930a043514bb18db6197c4af8ab717611ca639488429763258c48c888512c20a0428b864f0d1a1a8c228884d14b3204c2da489f8a2e2ec234fc9671256177442986b50d3e229444c889f113a11dc262851714b221a4433886d0fda1fdc3fc8813092a124c25684b10a1a143c2da803707060fec05383dd074e01643a787c894b31b7c40d830f1122273c44a469f8d3e296448c469f92761a7c4a44bbd8dbe206c18787e59176273c476469f90a61a7c3f2886d17791a7e23f85dd095a089c48c85170d3e2ef636f881b061e22fc4e788f097772eec48a84c712012eee26284cb11f91a7e434886d0fda1f6c4098bb0871f05a434f838f12c92ee6393886e871f259c451894914420e3a5d7c20b04fa0d5a1c7c85312560e3c49d4ba7848a0ae41ac80bb0072039c5c7c0af00b61d2c3ae4b8d8636097a4c3c2930d610e3e1c788848933219c36d438f88fe089c2458499061e09f41628a3b10d2219c3c887f70fb61e9c5878245095a12c415c8145006e0e3c05389c2893323c44c389610c9e17bc1de86a713c2126436a49878c12261c4824a198cbe1a324c3c4f70fe121c635a895e8f07193c2f8469f891605a42ee88530f06250c4a888ab12ee24cc446897b08fe089c14084cd0d462114421878f0ff21ff44ea869e8f071e0c43888a9130e181c45349878c9e17bc1dd860b112d1e0e3c18966907b181c4ba4783925622144298a190f0621a4513883d129e0a043518607130e291c4a6483d90d2289c4b18281099a1a8a3c1c83d0ff21e3c2ee896312761b7c18e831f0db61a64245869f0d6a252c2eb85d90c3619a4289873f01561c5234fc2810dbe0c3c18e831f0db61a6426686a3108621345328813095a12c41c7843d177a1cfc0a2869f0f0528664428227107a1ff423f893a907b21144b182810d4613344a4416982d2255234fc7150c362eea0b4c2af0d3e122c4298169171a250c4a888ab12ee24cc446897b08fe133441e814b14322f225c6cb8f171a24c25c7cbaf174e2ee45c74bc3863e0c744d74bb9910a089c23f87d91086258c41ec28110792e9e5d388530ba22f0c39c85d117721ad44434bc9908a210c426878f0ff229944ea8813095a12c45de86de977317445e38281099a20f44eb8bb8978f1ad44b54bb99432052c2e8869909161ad436f896b050220f44228843109a1e3c3fc8a65102612b45de84b0974f089c4408937129e11fc140883d0d6a21144a585d10ff905a6429892b02d224ea4e1c05b0e2e1d323f3c9cf11d505a651081688f0f08b44004519903622fa0b4c94902d22594451830908fe089c5dc87fd10ce1b7c4b341ed89f60a64355416982d2228a0d4c0ab135905a6442822708fe06a428c816912f628ec43487870fb505a6113847f17721f643ee87fd0fb62b14406878d0fca1f9c3cc88670f5216d42db87ff0962))) (q (q (ReplayFast.packedGroup 6 0x26843c08571035a1cc436d4005800a2bbc29782cd0d962d84282818d099a258a395c3bb09391c8e587820f091305144d6418d8ada1ea4187831d063e089c3f287b50e26083c0dc878d057a29940578171890600fc258400595de14bc28a8b61061e0c7418f800512621804494898b0d4621143c7820f0e2626842b887b480230ed424e400590d21ea4577852f059a1b2c5b0831d063e14141138005031a16a436d873100220af40dc87130e6e26843c088290cca06b431f8139141a200a008c6db063a0c6c18f8227059a0f9c3c9878d0e461f6424481490c7a06fc39580af0002000c3b487850e5a1dd40b880108e571d743958773002204dc0b844898e261cdc4d088290cca177c31f43e7844e083c122871b00721d7c057418d95de145418d8227059a063418f831d061e2d844348aef0a5e279c36d87b50e621c4c1078795109e1a8c360896a800b2bbc2978515059a1b2c5b0831b044e001454e818d918a22d435184e3108a1e3c3f0849e800b21a43d48aef0a5e0b343658b61063a0c7c11385a90db61cc40c682bd03721cdc38d8781035a00040028488831b0c7418d831f008e02bc3ae875f0e561dcc3a1871b000a052410781bf02e21e4c3918011831a0f9c0084a9d8f520c3c18e831f044e1f944f387b50e2606e454e82bc8f6b21a440887630f6a26824f3c31d063e15842b88bdd1342247c389862593ce18923f2c86910221d7c3ac87350ec215c43daca31022a16ea193c505044e02a416687e512a6223c2958aef10b6215442f87ed0fee1e944098bf704e60a0413e897911f62f9c49a84c508ee2c945598c170fb60e2402b832705720adc09c87150eba02bc2b780e70b6d0c9e262832701f21d9e07585b6864f13145598057164a0e2460b8477044e0c9c0f182bd015e1d743ac87550e2a1d8403a85d5022a12cc5d685bc864f0c9c3da8767005a04542b54bf78a562bbc42d8a270f221fb41668bf3161e200c4bc814312ba29b449a8c0916491f9605487e517ee2522615cb23006930a6113885b10aa1e443ed87a505720adc09c861d035a005c0a480af00aa0922613c227059a308450f886910ce1e4450287a71096083c57782b90a66307c3ac872e9843089c16687350e761d7c6108aef0d9614cc29a872f139b083c0dc89cd0f193086113885b10aa1e443d28c1f05712fde2828227059a14ac577885b10aa1e443d289d505720adc36e86df03ca15cc2b88bf71842130c39a875f176e307a612cc0311d1308e30e81ac984314ac577885513aa1b7c2b885730dba0b3411387a5056e079415c885b0f221fb42828c170e6a26843af80af00ae092424a812f08f5307602b8248980713bc5844bf78ae215cc2b0852b15de216c51387910fda141411382cd17ee222c39d89a109a62fcc3b5875b182e21640578c03002e015c2ee8249025e053a5fbc52b15de216c3c8848b0a0a0b3460e84c312fa134c4d0875b183e09cc5fb4c1f844e212c1228055015d30762958aef10b61e443f68227059a26843ad8c17015e015c60dc249092a051423d4c1788fa015424a4bff8a562bbc42d87ed10be204c42a89d50f22089c1668b0f1096083c122814500aa304a3f2c0a906360c3c5ff8c170fc9285e2bd8a16983310f42564c17861e0c7418d831f059a14ac577885b10aa217c3f687910fee27544098c19182e28843508bf50f3b1cec3ce8284982f0c3c43b831b063a0c7c1138b0f1096091402a8a2113aa305c0a3814d1825306660c8ba910653066510852b15de0b3442a89d510be204c5fa885b0fee1e443f6831b044e305c0a586030492015460c856d08ee2e6c2584c1997ce1a9c28188fe982f305c2b684770b6a12b45d687d8982f273c5f388b697ff22145ff8948982b0a0411382cd108a210c502878f0f4e2bbc3658625161e212c1228417028a0154247872f0e661c543ec87590ef2175c05781ad05792ffe6008bfe886b16dc36d85b5021e10d41bd837f0e76072c3b08307017204525ffc52b15de217c409885513aa216c51387910fda0c3c18e831b063e0c2411382cd161e212c1078245028a01545f988c5182623dc1488bfe98270e745fac57117e90e7639d839d134130462e888a4873b1cbc1ce8710981f17542e98710981b15b44b74c0b81761cec3b0811688f711ec23e871098130e642f94b9b863e2e6a4f9c79910ce097c36f806f13e5301e23b8934980b23ec18588c89807220c2b0856d10fa020425d84ed0bfe21e2600c28112c52ffe2458b8312f92ff61e8800e97f707944d74bf987121ff21cec47b073a124a5c3c25f16b62e1c03b4bf7961223125faca310b692fce26986a297e32e4c0d64bef97ce24b25e3c6df176b0c3c47849bf815e26fc0d64ba78ba224b25cac1870cfd1dfe3ae875f0efe06b438a8b9388f628762eb87da92df11dc2584871858a04441ac484b844e0b2c02b8244905b04041be4823848a02f415c473d8eb61dec0d682bd007202ba39cc791144e091435180510986127a054c0a90e2f1adc4b2456990de1c9c43387a710d21e44113830f058a2e9a217c1e514390e3e01c8b8e8153228c054894882d319ac36e41338cc226a2054c227071e05a4054888f12f6248c4a284790a2e29b44bc828109a61a8c422884d13b61e3c3fc87fd10261254249862500ae01541c481330ad210bc4ae87391546) (ReplayFast.packedGroup 6 0x1ed62618be88f27246418e831f044e0b342958bff15de134c42d885512821e443e089d50ace11e458782450db614343ed814500aa03be21d83931345010e0218966807f03bc01f80ae8eeb13ec24f43e781e20f9a021c04312911da611382cd15de1b2c20b856b064e030406582b9071b09143c887a8864f14dc38d880480870c9c282822701520b34021838d10f61dd43b486df10d2219c3c88a050f4e2bbc5b086cb05720adc29781b90e661d2c3b681b90f6a016c124812f0f251ed6000803904921e4e2f4814e8ed309bc2b6887d0ed227f444547698ed221623bac227059a1d8c3ba86df10d2219c3c88a050f4e2c3c1228aef05720adc0db812f007214bc39987370e361db43c0875f029e02bc553802703591dd63b18227059a15cc2b8877510b621543c887a513aa091415c82b70dba00e421747758ada21f42b885730ec60b3457786cb0a5e16a43ba86a315a2222a3bac227108a210c3c787a713aa2c3c15b86dd03822fea1c6c227059a24643ba826f04e60a0413e83cd0dbe21a443387910fee1e9c15c82b7140a089c1668aef16c21b2c28a852f03722efc28288c511ee1ccc38d874b0ebe1e4c498838d0986132c485872b12b2052c3d5c2490072016a3c9cbdd170616542c98785866200d21e6cbbf079a23123bac7630e5912d625a8763844e0b343b1472d8a0a089c166872d10b621543c887a513aa091415c86df007215cc5c7472d8a0a12d611382cd15de1b2c297856b0e5a1b7c43488670f221e9c12282b90e3600e43a6805a871b05c402d80af049203bc0a284b509620e3438a476396c2216c42a87910f4a208a3a1c505044e0b343a186df10d2219c3c8879b140a1e9c12f8aef057203bc29783e68e871414113856d0e5a244450284ef13e51cb62b88573044e0b3457786cb0a5e15ac3898737134220a439686dd10d2219c3c887a707ce0ae2396c227059a19ac0f28667056e18fc3d48791100515ae11389cc838b2f1402d4043864e02a418d830f038a21cc43b8043139e222a21ec85f102616da03ac52f17a5010e18d887306121d0c137861f10f60c6c4398769061e21dc18e831f06121b1c157856b10b6215442f87f713aa204c36d84350a5e14c45c1887d008628d421e8115096a12b43b084830ea201d2021c30f063a0c6c18f87350e3a1d943f181150b7619f423083e3096a12b40218b9a8ad721ec4398769044e0b345778b610d9614bc3ba86db10d221b43c887f710262e0c43e856b0e921c4c0e0872c8ad71d4c3b189a1022a15aa3bac7310d82221a3b9c4b5095a010c03a47698ac215b45ee887c8e870c6c439830f063a0c7c184839190ee0a441c8861f899a2e0c43e4391859a1a8c4228843109a28143c789d510262bbc5b086cb161e14bc0e08620838b0c9c05483910c3e2f040e2474189861ac2396c24900b600dc24184b08c431c4c2ed89a0838b0c3c473831b038915ae2dd856b0862120c03a84b48c3f02a41938c01072116c60a4824888af06241244391800a288422b839087f30c7418f8227059a15c436c873f13421c54389873d07f218c42eb862088af1e441668227048a1a8418d85050b62217c40984570a62030c2db85610ada2bb41d444578b62217c409885513aa1e44107830f063a0c7c22b85db8ae22fd4518852f173e16ea22bc7911006083c39a802d13421d944108713022a14bc2de883b08ad16c61668791161e05141138245041e0c3c18e831f15de2d84365852f07ce1cbc389871b0ef21d8c3a6811500b600f439d87db0ae2106415e87ab0f5a204c4378a32883318640d643918a0a0e443c6885b15de14bc16686cb16c221a43d4830f063a0c7c3f284190f6a1b6c577852f059a1b2c5b0831d063e089c3898731037218f415e80af008e000400185db0fb11066187831d063e15c42b689a10e2618cc3608bef11e50ea645a8c0312210e4642d818c800b0b34113800510b61e441228051161e05140a18803041e217c409885513aa1e9442e8827144e0c3c18e831b063e14142d8841900a70ea430380190a62014c06180bd057a135c1c885b908a728c44d54391899a130c2b085710db200b439f87810e2a06b42eb87db072218843148453117e2f744c489290c1b0eec2fb4453916a2c245b344198986247c46288f712b212841dd80151216132c14889310102027a1d4c2cd10b61e4458781451006089c122820f10be204c42a89d50f4a217418e831f075214bc2d483e70e261cbc36d82bd13421de433481ac87530c3c18e831f07521c4c3b189a1022a15c451885b887530c3c18e831f044e0b341d486db0832114c33485b90e7a2e2220cc73513421d3439e805b007a00e43ed861d05790ea626b831d063e089c16685710b5a1cd438e89a10e9a1f2439e805b0c62000c01e803907521f6c15e861f083116c6351896288af115c30643cd8ac215b45ee8930800b0c7418f8227059a2bbc5b086cb0a2a14bc00287910fee289c587820f048a200c0a287130e6e1c6c02887cd0e9a1cb426185a90b621d0402d8003007a1f6c1e689a08e83127c48f43cd899a135c1e687690e62185c36d874110d91cb6113820f0e361d34166824500a21c4c18e831f0d46247c4d08571093e247c02d803d006e138c2588930831b21a43d48aef0a5e2d8418e831f044e0b34587820f07ce05143898737057a)) (q (ReplayFast.packedGroup 6 0x28341028964937f0a6452f496988ee12b2102c2270dea1bc4102896911e20c3c162827d04160d5c3de87bb0f721e443d389d5048a2c3c10782b90dbe1b7450f80bd028a03cc2b386670cc21cf44d04969844e247449f88f513fa159c23c8517061e0b1443387a70ff20adc54d86b512d1081628289bf10d2219c43787a70e4e081454488f090e302042778ada8eff0a6459f42058f22089c48e88f5061e0b1413e887106ae091458782b9056e083c1028039028a1dfc60f49bf8a0a089c5108bc70ae623c418782c504fa082c36e83570cce19843de87bb0f221e9c1078245161e0ae415b8039017a05144df4a218a0a089c48e88f5061e0b1413e86df14761b7450f8561125e300c27788c313e61e3c3d3884b085d283638b89650916001402186f50de22884434886710de1e443938a33141a2a261878a35858a2eba519c7a7044e24fc47a830f058a09f41ac8357048a2c3c15c82b7041e044c1028039028a016c3a387790e1a2f6c0d64a218086001437886f5044e27f4510830f058a09f410586df06ae15842b388530f7a26e43cd8bdd00de097c45c4a2180860014506c6f511e127f649f87bf11e920e618786de8b63089c16485b0906f13ec57947d58faa2cd2396c6410bdd001600289628b371c4415d400592920014029c281110900162cd82cd031a014c43488670f22289c50289bd0d461b2c0a185e90c52001443d88390c1a220a002c59b031a24642cd805310ce2814577851b0009014e442859b031a014c48c418d8a562fcc5038aee80a7010c2cd86c70e0e0d2c0298567000b24ec24580050ec6122c002872c80a7122c1668601044e0abc36f8309000a014c28d8aef10b61e44513824500a206322cdc949106e166c4b18869144e22145e489cd89a624622cdc59b12c5147628e89cc935725ac2e889588f9f16dc2da80e9022a116c5ce459b92ca1c5c442883710d2289c43787270f22010c5e484c3099a181c2cd87cf117e258418d86f9179e23c23e7c86910de1c9c3c88b0901022a2422585a102162e0c14888f1061e2f3a2cdc6070502166c4d587cf058a2f324f3c4cb08ba2b3406385ba906f20dc4a449cd814e143a41bc83712c526ce2008512906f25944428607008620dc36f830f12c21be447849ab91d21be4497498b8dbe0c3c18e831f044e0b2c3da885904892106303892e906f25942b388238d6e24ea3e7c30f06361f3c37c882191d22f7441947b5844e1ed23f3c8b10fab2f7447447cf91862f74497442f844e091415c82b700aa03cc21747b585962d523cec115107616ea3cac60712391e4e20b87128c4b1dec0d6461f8c1623f225bc2810d4626cc4254435850218921e6c83b17b10e4616786cb03720ada15dc31f063a268211ac22d1719010e02188a284070adc15d8235015d02a620d84728087259c02182af01521b1c1018391110221fc28d87cd15de0c2418f831b063a0c3c42a885f10e621dc3e089d510260f3443d843503da222a21ac877110221fc2b3826f0c3e10d21e6c5670db609bc23c850d086a10ec269879c8723080c02180a904e60a041c884b7126e22ec4a781ed0f2a245436f852107991d065028aee896f1f344a088230f2a10243c943cd94de2bba1c8c203050209cc02180a9072224dc45d894f03da1e5448a852115de21544ea8bbc8723080c13786a9040609bc13e8273050202a40218391079a0c7418f8309044e0abc36389411082231447b8aef10b6215442f87f70f82275440986db086a2e0c498847f09961f6c286850f08760e4c055873f17361f3c1e584b687230c7418f8309055e1b1c1c8840915de216c42a885f0f82275440987e70ace1b6c3a087b511cd1d062b387ed063e089c23c87db0a1a143c21d861b0726029c3a084930b6e16d420787d48fcf23ac3ca87b5944210d23caca6d10a510262958b4c87230c7418f8227123e250442084790ace2bbc42d885510be1f6c3e089d51026143428786db0876186c1c980a70e3a1cd43eb87650802045420485b88407010c11380a9059a080c440887f0a36159c3e68aef06120c7c18d831d061e216c42a88730f221f044ea8b0f048a1b6c1c8888b01de07b443d40ef88f201543ed850d026203ba1c8c3911101080e4a480430152080c3e6893a84070c6c187882104061e544308aef0a361f9c45c420384062084187831d063e089c1668245106e146c2b38aef10be204c42a89d50f6a21665fa85b70e76030c5c248378636208e0f688b890430c3c18e831b063e0c241018227059a1b1c15780530a36159c577885b10aa217c3c88a2713aa204c122880300a206344ac88f7118a159c14884350986127c25084250776157400a873981b6028a0c6c6a3099a135c261895509420eec47f883717d62392029c31d06360c7c2458227059a2504300818d10b6217442a885f0f22289c41387a513aa204c587820f048a1a8c0a1814500a5063618788eb063622e4184818d0f2a213c35184cd17d624920c6caef0a2a089c16687390319080e11382cd04061f34489852b15de21543d289d5056e1b7436f8a1f03ca15cc61047cd8a36159c3c9caef14de1b7a101c31b061e1e4c1018227059a14ac577885b0f222c3c425820f048a05143e647e5880200743eb47e1822a1cec3b047cd80aa14ac577885f102621544ea885b0fda0c3c18e831f1826) (ReplayFast.packedGroup 6 0x3043c687a5057a0e342bd82bb0ef606b4095849f093a018430a881911dd185638082b08ad7239c33f88b4871b0e345ee8a0110650e3654e892484e70c9c2bb8bc283db21643d6850103da1abc166822704e6216c42a87910f4a27544de8245041e0adc15c86dd143e051402a80f303ca1cfc01687150f022fc2139c2cd044e2bbc36585330a6a15ac39b8713105209cc31f88030f1a1e944ea82b705721b7450f80f303ca2682139c22704e61e445c9824500aa1c8a139c7a910d218520f6c91d071a09f413988f511861c040f6438d923a0b3411385a7071a216c42a87910f4a27544de8245041e0adc15c86dd143e0514028803901e6079439f802d0e2a2edc3c0893f035a142c50e438d923a0b3457787690aea0e3449747ad8a021eb242cc501178a21645e64bcf937a050c2f886a70e0223ba5e6cbe90e0223c25e2c2cd044e169c3d686df10d2219c50287a715de1b2c1c882b705722f14357c27d04e61aba5e2c0c1082e1cdc41487330f220b341138803137a091431f81450072186438a8be517260c9a3d6c31b061e1abe46188f50cff0a4c35745078af215dc166822715de189428385250a4e0ae438987ad134221bc5c242cb859a089c3d289d505722e1450f80f3184106265e18189059504e63ad82270032103c24b80550e7a02bc09c82bc8317062c33f4615856e185436e4bbd8a4a149c5e14bb190aa1f042864b8d8f5a21824eec0ab014e016a021c04311091f764ee87dc96ab049c2e44043971a089c22b8bb116aa2ee44b988f9061e0b1413e80428f570c3c3d54bb98a021bcc3534b5596aa25925d7cbaf13412ede29c849e96ab25842808b548e8b1d142bf4baf981e1f625aac701176e1c042b08987044e2ef4434879b16aa2ebc18d825f00de12ec4954baf973a1c044c38bae96ab1e6c2be857b0aea2d545dc831b04be2144255807102da05ac39f85690fb52ef635a8b9d0e02261c4af866113522eba5dcc6b711712ec65d88bbd17712f062e485cf088e11d25dec8f110b309f442c4bb991ea0c3c162827d0dbe21a443787910e4e2f525d8cb8d08ae25845ce860912092ebe30488b2973b1c045cdc4fd0d4d2e363f38884971316342c480348087010c3d54b85863a199c36e4a0b8cb2282a5bec12705220dea5aac6b50d6e24f2519c54b093d288617b8b28933b00743f1498b88a2173a165c22705963072484c51f0925216618787ab17721b7a41ec60b1211209e140827d11ed1f9e5be896080871ef43dd87b90f221e9c4ea820f161e0ae402182b68f570b145d847638ffe24e23a8c60712e51d0e298867d85a21b32312c2cf0bb718e436545b983821b2a22bc457114516c60aa85f0887b10f457745ad88f2124a2b4c5d70e29115e002896688331d4438683c70ee50fe6447883d12f10f9e1dd84df09390f36271849e800b00144a443a9827210621c6c2270a2a141c58982b900a20e321c7c7910489082618f831d0e761f7c2998535178618e4104860908be19fa102c7370f020b3411383e68087287c36e814501e6079400bc9a10cc21892002c885040a0b34002822700860e3c00b87cd079a1bfc1d4852b15de21543d289d505721b7c50f86dd01e6115a1d4c7cd11ce244c13e85690ec61b7c51d87430ac20ea21e6c7cd059a0f342b9857107f214ac577885513aa1b7422bc22710aa1e9415b81e50572216c3c8802d0e6a26843c0875f185211f423d80af028a30721fcc3cd0ada15843e68913075209cc3b18742879b0b3411386df10d2219c3c88a050f4e2bbc5b086cb05720e44297852b0c521ccc48e874b0c6a245c2f881430f55068e4ce8aee802f0b34113831f063a0c3c00b88e7106614ac577885b10aa217c3f6879113aa204c0d18bf50576306c42c85610ada30920d1c2991495005e18d86ff002e15842b685b107520c6c2b085670ada176c11382cd15de216c3c888550f4a217441388310fda1b642b8831d063e0aec39f875b0b72115c02a8057015e0af41e686390412068c33f847b0e2a16b43ed838909250f361138aef10aa1e94166831f00ae15c415d875b0ace015405782bd063a1cd43b2885b10be204c42e8827061e0fe41e68139091a1f6a2edc8c3180624ba2dcc227059a159c4de8245041e212c0a2805507f116c629583a8896b2674122401785561f9c25a885f102621544ea86db10b61e44187831d063e176c00b801b0b621e7442c891909a2262c38e87e10fc616e433e8460931719944b0479d8a5624622edc4b510be204c42a89d50db6089c166885b0f221e7448c85db00ae115a2edc30f063a0c7c52585db10431f842db479d8a621e723f3c4b510be204c42a89d510b61e4410782cd044e1e4412286db061e0c7418f86ad0986262c42c879d8a5e14ac5e18665123912d6187831d063e0b345778b610d9614bc295891d0c722f0c38d86650eca1b6c436881314961e721f3c9bd07ce28821c7c205059a0014113848b14662d542b085670ae615b441087e70ec612d442d88550f221e94122838f05711f9e13e82730fcd2086187882096ab122c5aa87cd0dbe219c50284fb096a2d9e13786ac96ab20dc4194b4d87761282576c48109592b6e50289f2953b1b044964a9b8a3624ea544caef15ba16d2519ca0d0009288615e81450359283615589ff89f61ab24fec29313fd081644280050086)))) (q (q (ReplayFast.packedGroup 6 0x2b22edc2dd0bb528660fe817e94231be45424a0189921a8a4d6c5330d9122e62808a0090b30aa452f4827940e2fca3b3c56f0ecd1ebe03984b085c31c6c3d782e090331f64421480b863e2d5a404c4c915651f9e1ad80c506ad1046207841115751f5606680c915651ede27684ba8f5b19942b886da827315ec09c47ab8ac62b323d4c2cd10ad09ae0bb833104d51e0e0a682d304851dee1908b5b0db91da618a825c8bc7281436489db0ffa178c24945d58e0228ba2e9c5d30baa1c32355c2ad0d551cf610587b68e47028c04f80fd02511c464078a050d911abe1d2839f13591a2e3ec88548cff145c08785b68c3f07445bf45f789ba127a2cdc64d0c9600922bfc2a50aef01a412842fd85f60bf40124507872a0f6226dc315044a2c1c4d244b78d36090a259c2dd0c7a1b2a22cc5d504521ff21c6c28d04c90c063748be685771bfc4e74209893e12840708a10828b004c1f940ef828a115c077896309860c7418f8bc9108a281457782090a423052104c4ff09ea187a077c20508ae0abc0a286c701de0c04381831b0612082430082ba841308241028457055e051436380ef06021c0c18d83090a0e22f2104c20508ae0abc0a286c701de0c04381831b0612082415dc507118908261028457055e051436380ef06021c0c18d830905760054305820911650aee1028457055e1b1c180870308e20e3442a89d5024e173c2e680e10ac20c1c36d865314310826148812706fe028c0e580dd060d07b62c48a5081df081422b80ef061e0c6c1848209061e0c6c18484ff03d903be187831b0612081422b80ef0576180410442bb91de1c0c22c40ef85760c3c18d8309040a115c077820991ee1c0c2bb40ef861e0c6c184820508ae03bc0f6c60b11ca1c0c25b40ef861e23c41408145059a0c7418d831f061208141138457071a216c42a8791144e1f044ea89bd048a07b40a1870308e217c41048a4f01b614fc1bd85cd0ac21b6c14880ef11710e3622b82050e0611c4577851516e90aee102845705760c3c26d831b06121c0c27a84b285770514187820508ae0aec41388f711ce1804477838d07761cac28a854d15de293c42d85f70f22050c4de42bb840a115c381830f06360c2415d84590c0215da15dc20508ae1c0c18d830909660aec25b860b0aef2df446244b796fa22ca259cb7d11690aee23887030576049c34b85cf086b086c20cc54d0a920092165c4bd0896294215dca4f0a9a08220a2c20508ae0514139c50113810516187831b040a089c22b82bb09860b2c1618419118e23e44bb828117922114421878f14ca090c122814500a209cc490805509fe13a40938291002a2434499809908ee01bc4b784b30af60f1c2cd441992c61bdc16184c3061e0c6c18f822705022f2421a8601108a210c3c78a65048609140a2857f096e01542bb88ef05ee278427f84e9024e2ca4203846f120624a42e5872f0ac210622bfc6010aee13d448b457785860a0411384c3179221143c7824302861e0a22fc5770db50b2e165896484e713c413942cb861e0c6c18482cb08be23da2b5c21b1651136e27a88e685770c3c18d8309040a115c15d897711ee1bdc26d845f918a1bdc5be42bb861e0c6c18482af0576117c46388f90e06141e093829106fe072c18380e101ba173c05184710029117e300830f08be1bdc47784db85ee27840938b29092311bc2e7445f861e117c2a789e111e1117e18788f10dee27842378a4306da173a22cc8ef16fa22f215dc30f06360c2416582ba84131c0c1048a4e859718041654209824a0822165c955061e0c2432782cb11e10e7623c850e871b182c47242cb8dee1b54594821b06fa170c34b42bb918e23e43818b7c84e7182c486420f84361a4a104c37d0d16173a102c017110907b612284910d45062e264896e831304bc0db81ac827319941e48a6682570f2c25940438262053a00dc4c908ee12c456086a2802f010c22b87e710b207b400d850116ce005a015c0c1064d005e09582cd044e00ac00b812b03121ee43c687ab027106265778521059504e640482cd0d9618a45e7402b805200ac2bb8c2682570b3411385a7025604e400bc85b10aa1e443d289d5137a083c15b82b9170a1b740a280f3002d04e62838768825715dc50f8a6f0ed1006e280885903da04ac2d386a1040a09cc42d885d106221543d289d5003618e431b87910ac204e42bd818882730c3c5008833161223a200dc7ed0db20c7418f818b1462082439d87df0ff6006c2ba84790272103c22c84db0925006e18f831d0e3a202c39f8227059a1b6410482bb0fda15fc23b87db071a103c00d84971726176402a8714871b0c7418f873b0fbe04e6304845e8037006c09c42058db20c7435082cd044e169c139885b10ba21543c888310f4a275442589bd048a083c0a28055071a0e745ca86370c562f0c2bb8204873b1fb418e831f14620aec39d8bc3073a1c443fd84591726136c2ba873c871b089c1668791048a0154107884b0a4214cc1028b930e4509ce2b082cd15de1b2c28a85210c5609cc18788f30d8223aa095cb67025509ce3808b548257216436c830f063607b42b082cd044e20242b5812b10b621543c889d5048a01445db82730aea28043ea427391d619fc45c412b86360c3c2b5831d0ac20b3411385a715de1b2c31285150c6e18ac13985270f6a) (q (ReplayFast.packedGroup 6 0x1d640564cb389be32ca0cbc211032d336e16b835899b307cc3494cd7889e042c4da478586661e1266ac76d0e65334e527869095a7181c4424ac5833a066c0e48222947300941de849c940f28145a04671839208820f0c4f50832127a0dbca070eed05be33882130d2104b609681e1036e05ba518c47715891ef63358a3086a70194128434d899a15b429587bd0d9a0d345008843109a27544098ad314750d362b6834d06a628e451d47bd8a5615b442d885510be289c4ea8813140228ec1a885b68f2713fc639808117062c8c53e87ee8ed71484288418385ae076c1ab82430376060c0b7c16f0ed6053a0dfc2d70f7a216c4348ac106b2269441781bf1842031c3c94cd189c212e2667c11d068201f40864ccd82a2093a624c6350d912ef64228843140a27545c28c49177a199422f4bbd863e18945de873b181d312642189d5170a211450286250dbe287c2bc873b1342312460742e585ce0b940124ccb87f626ba664c5ff11fd331e43e828311d1331636e8a1f0cd930d60e18c34998709dc117816b0ed119be337867100690b860e182e0903311dc40c8a00958f0a5456345418a8615040124cc182b200920b2c1cf02c932fe14a8b82997b057450985f3084e309265dc1cf01c20c1265cc52b153d1a0627684b885a71a0416947538e921d4a30fc3bb0e5617bc2f988170c3d299e1548a668d0f172434385c6996f17fc44b4cb58a421b22659c3d309712ce610e8b38996311c42e34771858e2f323b5c7710ed50cfe1a0833f006932be09385cc943b144428680f3143932b610d838097431a3c346821b08de2ca45d047118d2a1a3c22886290e2216d2655c2ad16d1110e11687fd13e502a622180a89953115c4494ca78d9229bc5344ca583fe099254bc177152d011602280ac99472bec5378c389943112c3f74c9f987232765378838993727543e086df0db614340f5843b0cd93266449822d11212ae62628ab8955309c45544c9788ee325634586c88813102448a8521126d324e64489548bf717ec4824c9180fe12ea647c12901ae004c04f4c8d87b2322e1f983f5083e0f0a644c9050bf62582643c013033d32160fe8034810f021c25d4bad88121b225ccc5fd11092e5e34c8bac8ab711dc5cb432585ae0c92077c23701dd005e0c08016840b1b5c1024005846e00122abc5570042156a192c2df064903be0c080ee802f1b5c00b4205846e0812002c6d70009136e13884da87270e4c5cc426b851e09aa641c4dd14650ea60dc83a899030fcc22283f698ff0c6c4284c7d810a2ffa63dc52b164931e616b8ad984e22b6263bc5670a3616d263ac56d156d31ce040828b04d12dae2698b6a98e314ac3f6885b0d911c3e269852b0e1d31be163873c98db01a4150825295cf0b5c5734c6b859a1b2a634c15d0536093a3f8c6ff0fe1319e37482b098cb0ab43564c6385561aa2630c17504c9317e004806c98bb0a8427c806916d107761ac835d03ba083262dcae50db9316629586c898af15b423b852b095a2d2c36441bd837a0832606c4c51819315609e816298a7067c0ce813d02c931462b38a68989f031c1ac4c4d85ae312e11282449893149c2928712988f1b7c07ac0f5096119ee3f487ed13aa216c36d867b0d91311616d8c438a6a1b321d0c5330742124a620c2a50d5930fe2f183a6987b01bc50746678cce0c8436e4c19887e306250bca6513aa285a61dc86910ce1fb450284930d9229e61cc8a78947f28fc5e4470f8e1e1a8a61cc2c70d950b6616c8356986f082c1ae4c35837e0d5a309c50d0c261b6a4cec99d08c1079e0f38358986714ac57c4c3188fe20045f24c2f814602840248088985b01a424f450787ea141c1fb4c29843a1a3a14bc2970d512ffe5ff8268984b094c12780dd18490bb612782eb85d60bb40124c2784a6093c2f885f301ba109c612c1d30049303e36486cd0c6e0b443974be388520384012462f890a2f8a119c7f90a1a0e7436f843b01e200e405e81eb0e6a1cfc4d0875f0e2a303c05682330ff9144e289850d01e2030431745ed8daa128c2f682548f6311c427885c4864b0b3416e83250f621cba2d7c6f9043a1a5a2d4c5af0d9a16ac2d48a228b5f216c4308a270e4e1a8c2d7835898431b7450f8bd503be268260fc4710e06173a60ec01d105618fa60dc5e5096d3056262805715da1fac559425d844a09c412e445b88b614a46004aed822614b42db438387062bb2609c5750db530260af89b686c70bd41b180d704a12c1614d8b04980315b42da46d185ae1b42123c1470452091a5ffcbd304cd068e0d189bc85a71a0c2e5424b85a605341254bfb823e0dfa5f7c47f17dd2fde100869097e308041ab4bef8aea12c25f4c319135d2f962ba86de97b311fc2b184b097ab03ac07686de947b0a4451e4bd383f605ea0f3ca050f75076e0f381da826b04d4096824283b7076c1ab4bcf846211f43fe44338b7a10cc2304bcd8a421b325e4c4790a4212520ddc2d3048606ec1ab4bc58a562bba5cac4e309412e4e295882e96ff1db40a7471f8e3e1eea5bec4d50d451b9e28086e70d4d2dd616b8315044a09c4434886f160f1e443cd8727048609740c18ac185ae0d5a244c1490911288e3518a2306b115ee2bd83c909592a7636f8a1f0e892a16503899694cf1bfc3584a318cd21cea517c32304be03dc36f4a1d8072) (ReplayFast.packedGroup 6 0x259c4af896103f218ac6514c9784e6322635e8de897531b945d44c49854a2cfa5cec2ad167d2dde2818b0c812f025c4b245fb845a09c46fb409792aa17ec04b8b77173a32225bbc95511b2025c64480970bf613f44b088f115e618d461c88610e4e13f445f8c6f18ca22122a3c3c508a20fba04bc5fb16ee255428082ad0a8e1bf42388a8d0b8a025c1fb83f5072a34ca5bbc5fb0dfa2dda015c39100560ae24f9c503120917ee35e85fb189227cc6f445fb8bf62522624c29f055234422fdcdf312ca24644aa8d7312c218d4624885b0fda1fdc42a89d510be204c2fd88a311b2089c52f89671256340c2628477192e12b45fa855a8bf725846b186ad09d617ea6b1c9671bbe358a6f9cdf11bea37cc4f9c26f12ca259c6b98bb5189e281460184ef054a2c544f988be9bf30ab46874df7837e2aa63cd8aa8871f0e3c0df4df594be37ce6f88de99ae637a26f8c2ab138937be6888ded89de31926f5c88f046a21ca4d8c69d136209426f4c8d912ca259c6818de7993a23c26f2c42908421a5a51bca370ffd180e4878603111d1f763ee84929bc71bd43f94de192ca2464624885b10aa1fdc4ea8ddf9292259c4958d17181a30f61848c3c914f229c4ba4ddd83f605fa6edc22d1161351e6a388ce992f14ac64b4d3b82ba34ea6ecc1230b8d31264b089551ae631226ebc675066e1b826eac22d0ff935ee33a803490070a044014cff92421324499496d9af625b265cc2011b750d0e01880330ce60d0c3704b219642358467f8d7b0c5a30e44738cb911d9374e09285ca944b0a9c1bf420d815e28941064dd180f6003a24ccb810931373e478827f1145373627f82a100ca048c5b44dcb92921334495419782e6065a6e4c0d701b209426e3c03d00b5371637c86d5070204845164dc389f230b2416c10b1059370611387d89b7f195c17b86d49b7b0b94195837c9b770b1413f83569b732344113889a9b6f224c41c8894902b36cc40a4db58a5e18ec3644db38c7a0b3c3654db1854e049c1c04c4f91b21ddc4784c4390b606fc5f4c31717d1235e22b88d6902b1d0c5e142db8b761f7c2304265850e0f4c1e88785102a099216cc84f0e4e211450282db189e1b32103c20705b10b7e16f8c4297d331145f44daf8a6a1f543664dad8e0636ae0938a8c9b531bdc36a4da788e213942e24da58a6a14cc3974da3859a089c15b4da18a7235a26cfcd7f0dbd36760fc86dc96972d2c4174d9b8ce61a4a538ca710db9366614e8ce89b2f13a46794d89865636226cac2dd0d99240603484a291fb23f426989009b27285c4d74833906630126c8c5c306f9363e452882f11e5363648284d51231362e45d852b116935ee6bd894a9b1308541be48fd91fa135c48a490189aa24024c7c98f04f209ec43b4d87888e113c3494d8583f21b6a6a0c6750dda35026c1c8c1062a23ca6c0c1af0281188e3158623169d35fe4788315117d35f616b8b4e9af714ac48d4d79899224aa6bbc905099e24aa6bacc0d12551ffe4aa888511e21ffc4514bbb91e20c2c45f4991977623fc4c889109ae735c448c4d559aaa24ca6b8cd5112c9327664e87769adf1ddc5378afa9adb1b3469a8893105e232a069cd3501a6224a6b5c8cd061e23926b4c4f51859359e5da86de87af112c1eb48a791ba08144534d6591b60814452404d809a003a6b1cd030a31301660288e29ac3238446a852b119d2ed65da88d8980f301c4914d5f80ce07826aec8d50ada23426adc289049d35660e583069aaf0adc07880ae986f23c461b8884835b0af415c81e30359034e16b88ca819f034c0674d55924e14ac4884d539aa622d2024c049001d354e18588e69aa314ac4a445198a3223626a7c63518d535364658315115d352e08f8c1e9a930b3415e4c9980f2003a58acb1519310996132800f02f200d26a3c31b1169351646b830f11dd350e470830f11f1350610a86929a6714e454a4b219a661b3454f8b2083f32584330895e83ab07e40f981d4974f2e9c4944d3f918218ac4614d3d81be038412a4d31806234c269dc28904a534e64678923040a2262657c6ef195d34de14582529a6b0b341638894809f013c0074d3391ae1ddc4774cd983fe3362698c0330691346e10d8d1c826b04d40c148df91be25ac4bb89711a3622a2697cd2312cd33861138ce09a2b237c4bc8d15111534b626784c911f9349e69389229a5723844bd8205115534a646882051135349e48784c71269349611382c50571348e451820511b1348622b88e29a3f0a84128499189a2249a4c1c983118a09c447b49839306264268ec6f90d25346e3158c6a9a3325742fc89749a2f340c36f4d15802e22a2689c7030d25344622b88d89a1f115c47049899312242c49884cb129d294e1138a529a1b027c05080d700d9342e4dd8d09850e093a67fccff122d341e14e8576999b0a8c6664d058546093a681c9490ada24aa680cb1112a933fe295894699fb0a8412743bf87da107c1df4cfb838626ba67cc103009a022267bc9650a4224ea67ac02100460c1a679c703195d33c60ae829b04ad1246381849099df0844676c33106fd33ae55d849308f2249220dc3ab07e2106c1cb4ce9804a26ec1a94a8d88e22a32673c47f0ac613342564ce589c630b2671c15904ad2e560348b948353029c0d44ce1859a31ac5c682b899bf020427484ba99bb))) (q (q (ReplayFast.packedGroup 6 0x263270fc52b108621345138a6510262cc44b4818b0b6a16dc2188e1e950b2a1445f4e2186f20dfc17289bb03a603641834e1f81d21f8234cc15d0542004c34c4e1d84361a3a1aec20106b9024e1be809306f1051627c814484270a5400982129c37004c28349859306261445447a98f5223625bcc2a716f1386627c861e9bff37fc46c44138826103c2da436b86d60dc46174e178bfe255270ac5151201384e55587fc96ab13d45aa4e11920a135c4a44e0f8d922592706c21902b2067a705c8f11c13265c45f4abd88a22af2703cdcf0d452a7e4af8a9f12a938166fd89609c0725542ff89049c030a8465e4dff91460b344b24dfd86f635641bf4dfb8c0a2412581c11b160537e62ff860110f137de0898358903b0b5c40e44b585ae1b441128271096937d627d8c649bd304a406b80db093d310627d8c408d5713ec35549f989f62c32154c2a913f137866e481289baf1e6c5524ae595ca1b6a69fc8f9062a231a11fc81f0bd608fc3ed4d3396ea1b72690c2ad16790a7e172837a812f0a7c01585810d8a025a400c225100129be47882d711451bf636f8a6f0d95072e0e586968b0b1bf4699402b853e1a84362802b0b092f9e6328a9290b32f541ac481d844a09c461e429f8d7a0a7c606881c853f0a7c40e885915261bfc5f34859903a216414f4d0f82fe0672109c2131a0b05dc0ce481d853e298414f86c5012e158468286b71bda343c6908457195234fc43a88af16ea20726dfc6970d1a07d410f4d65803a1f241d34d63949e17ba6b0c8e7154a226269fc457119534164df829e954b09c45524c8990aa31c64ea8d9e94ff020453f43b3876617ba565cacb0db930f625a86cc96b72d6c3364ab392322524262895512c225946b9863518e22aca606c2ab167d30260ae8d04973325845cc8954977315b44b34b378ca22cda53cc01f18110bb602f800e85470a8c65e42eb85d60bb4128815f00ca0092531c229000d1c5e5ce8904853f1a84362829e8b0b22e446c80970b0a228c35b88f114c6259234dcbb912c90a7e14f89628d33309c1eec19f033607c40bf429f87ba025c2b0871719121a6434d86b711460a7c4a48919125635c44b284c513f2259c60689db140a178c63d8c5914f22552606c7f510ce303428c8c3d0dbd322604b85611292246449588a308ee378c4b286bd12ce1e1c15d8c891bc11e1e46c88bf0f0e146264fc62b12bd322614f8df71be92b661f685ee95130a7c4fc47178d6e32222adc77f12090f764b1802b9a7e0f742ad88d911721adc34d85850b06161c2d385610a0a00ac01a896711e225940eb8bb5193a327c36f85330a6a219c50287a70722368c39b87810751156e69f83dd0b0a158448c892b11b2259c23b8b8110ce22e45e3402b844e239c4918921058a32741878c9f1072105c4338a050f4e00aa1eecd3f0e2e1adc49589191292131446c86990ac208dc6b889650ab6318c6888a8915de2b6442d89050fda1fdc63d83dd0959156e4b28d711292131446c869911e220bc42d8a891ac21fb43fb84ad0862156a6b0c699046e13142958d6d1512216c3f687f7172e12b238bc92b11b2246423b894914061c5a5a1c29708ad2b662818013107e168c08481011685270e1388ad9048a051c4e14d498de22c6269fc09712c534ae10b815b114d31f627f85c496db13fc2388b6c846711e411947318cd61cc2607c625181d30560048c7c8ed7169c002443f88f21daa217c43f085d03be36b80ee8a5b14b460a445b898a116a00bc237002d1e4e14587929573145c55c4ba18e062e8268dc6571a3533be1138d48999f16446674ca3851e33ba643c58b19bd20ce157883298071be46df4be38dda375a4c1c23713052c2e1438a8a9553074c5f14a03844e14ac3458aee914f0a9c64346a5807206b204bc6b7012d180e68087fc825b04b42cf44e78c06257226dc69716de11ca149c2451b821e3204bc0970526139c35e8a030d4e1ab425d86fd04de01bc26d828d0d82259c0fc88d9166a21a43cd8235117d136e04b8c03012e0a4c27384bb00de1a9c37e86ad14061af43608b15055a259c69588a71aca1a9431588cb1126136c45746a583f223c459a88a3194621a45548d3e85270a4c352829f05521af468846a58d4a0a9414946a58d4a35846b146a58526358c3528b0a9ac729b404b4d618d7a1c22585c6e51bf20a4c04b84bb00de300c1568d211952115c6b088cb161622ba2fdcc2702ba067c0cd821102fd0a4e52f80978bf622e44b2892b012e17ec1498d6312320a7c6f48df71bea25226fbc6c103f137d635684c308ee14ac61d8ab09be705746ad4aab89062aaa613c157184d37a62fd8293053e27e44b34d638bf6271c1494701884a17ba149c965114617ec6b189cf0e021ba415d877f05261ab4261896711b235cc4a489611a06241422e8a889ac717ec45c80970bba37a46b14cab8a0632aa6b1cb151ac537a62fd8c638dd2318a6b1c8d9123235cc4a4892b12ce22fc2b6889f14e934d628187f08bf717ec4b24d338a021aaa2fdc8d911e232242fd86bd14c7298c3608d3294c71bf42808a628bf732242fd8c978a022bca2fdcc970d7a322404b8d6311b223c469a8b151146259c45f8bb5040a09c42fd81bf0a020ab4037879115b209140a180510be20274091859a9bbf14046324d6391b223c464b86bd1a67) (ReplayFast.packedGroup 6 0x11e424984150ff20e8c1cd863f0b3a016401d80390ffa185c21f459d93b6124c20a8c17031e1c3221cc003007210fc1ce84390801106e52c886c87d720d44bd43e9924e24cc28d89248757301c35e808d8756023448843d9980a20cc6a643cb88de36fa1d5c08d16750e3e47c852111cd046603e811900ca026207dc58b0b89036606c80fb02510dd653483151bae21a21b8cb351a9a1b72165c4e1059626e21b6c03102120dae5288cd086cf057c01243338812250c4a885171241065e2e985d70c7d063e22c82290c7e024e2ec87fc81130b5c1c740798e3a1f4423b896f095a1d5c00183ca80bf01e40c7859d0126140c0cb8217004a0ccc02f8089001e0eac4c9898086670a9c545419780f2063c04985031c8a229a0c7c2f50b3a024c27c84ff054e087435b8a2d1b8a16bc2108558812b248449989430a2e29da03cc2a7012a01440098e650126140c03c83d882ff0eac01a83cf19d501e6153809500a2094404a805102fe063c03c82a7168a167455a80131cca024c281836106e227c41ee81fd1cb505fe03c82a7168a095c1b688a6812b024c27684f909fe140c2618079054e004c0cb83c507d602547328981043a05fc52086ed16360f720bfc92b1232252423b817f0fea276c6b9849482ff2ee44b440958126065c1f48503054e004c02f809506ea264c1b38151049a003c1e7803507b2063c199817e86cf140c65588a6832f38040498367012a017c2ce841b032e00cc27f850300f20a9c0098cab033a0f74453813d148209341b5870515590d9e2ce841b032e00cc049850300f20a9c0098e65156a2d14655846307ba0fc44f883671cb1167603c82a700ca04845a2441b854e32f403c8013054e046c04c802f0126140c65588a707ba0934199c33316050f761538e36832f024c28182a70026065c02f80351cca2ad4108819d190a26042368691084e0fc21bac07900260a9c04c821116460934453419780260a9c0cb80930a0601e41b589810bf609ac01a436b854e004c7068025002611b41f883ab001d024e03c8b7900260a9c04f805f151e2764034809308360dac08d819706ea00d413580510a0e0f742fd8159004a11b4559892a86eb2ff425f436b883601e453d803300f22de408d82a7002616745268b4706d60dd46668d0e8b3b01e400982a7013e017c73082a700260874233819d114e0fd409e83cf001d106e009883f00f22de408d8013054e027c02f8a8f07e6065c5fe8013054e01e45bc811b032e276420d859c832f05440cb80348b3b004c153807905da027a20dc00d006a09ac1ee841b19810fce2ce86bd0b45024e00982a700f2027c02f8089001e0bd45bc811b07e60f3c01a821101262cf40fd8a10812701e400982a7013e017c044800f16f2046c1e780350422024c3f78b051a422602049c07916f2004c153809f00be0224007811b079e00d410882f501261bd47228013054e01e404f805f0112003c5bc811b079e00d410888a687e7004c1538079013e017c4ec8089001e0fcc0128159042e229a1f9c3ab07e527661538065083f04845b44263811a398c24a408d88f211dc492408982a20bd467e4079811a0a9c0098079006201fc03e811b0bf63174044800d1919022603c808d054e046c5b4801300fa0f74083824d14aa17ec4ec898080f3023415380130112107c73289d904c600d41e983cf1cbe002403c817f07b332ac0ce4263811a107c15380130422229c0ce815102ee0f6403d8bfc81130234153801300d2017c032808b1502012413183f3079e0f4401a808904223412540c00d02a2309c54080351cbe0f4c645426380920eac4dd8025042e098a675c46307e10dbe42d87ed19d5023600982a7011a3994281836f1301399669d85fa86df023c1538013043a2cf4453813d04c60dbc4dd4a198cde1a421b7c15102ba02342818a19001e0eac4c0801308da0dbc1f84a1982ba023428182a7002601e44c0846d06de05440ae83f1084e260410e869114320672731c4090a2e250a655c21d1301098e591819d06ee098c0bf4b23806600bc108819d0fde0dda20fc2a700262da41fa83f30242107c55ac9bb19c600921b7c2a700260dbc03d83d307a201fc0078a83950600d21b7c2a700260dbc0ce88a7027a0f64591807902ee00d41e78e5e87b305fc019802f07b10dbe10e8ab506de0dd46788cab13012ad655a821d1cc338044c04e5f801e022472ec15102ea066a72dc42313013966213869713010f661ec800b0111395e224844f0b990fb672a85ef006607d41f6868c9cab17bc5b7869707db0fb45d94e538916025a38fc2d704161c7c1ab4b0785ae0c5441781bf160e2182728c79b037d393e37b87b09c9b1af44b340eb81d603a412f4e4b9256280448c4e4991d213244734e4790d2289c5004e4582ba2602721c15f0be139064228a009817039c6054e3f8c6218cc3994e3d940224aa4d6c637135938ee48d84c91259289608d8a249ac3358445a4e3992ca2bbc45147b780fe1eda6d2ca510bdd303e3128da5181d38de59e88a71c6b04f40bf4c33940a30ca719c0af057938c6700887a9c5f181430388789c5b2464715c4d3129138a613d88848d3f1a7c4514e2784f223c2712c27511451a061e886809c4709e44774a85950a23c2619c94912c22594619895e8f5f26dc0ad80248adf15bc3d7498d84f2)) (q (ReplayFast.packedGroup 6 0x13b4581408580ce282c2f783bd076a0214012499b971a368a464c4df0c3d22463778e44909728cc2a580670022282c51c80858b620182041c083010a013a39ec4f5093e0044030442f909610ba12ec27104b91c7e3638b208c9b09f438f46498d4203ba059c4c518ad02c62a58e4e801f02cc00740858162003a036c085001d017602e800e80c30184007404b8096003a005c00b00d902de00580b68013002405b45f3910a168e3058904871f0e3c47544bf87a613b425f459b95a625821b7c10f0b8d0a8e033854d07761292111c0131335064e360859b0c9a1924320862905461cf469b8d3f171635244b28501055a22e464b81231122088c00985a3028617cc1cc8193128a349c49188fb0a420dba2d1c193128a232449188fb0a4208941388ae6844730bc01782230b462b126a4c6290c821924360873d1a6e34fc3738b8b92322e2c6a44d59928625442b189329a930ccc6a48e0e8ab72b3c2ad4d499292258442f881306662b3c38b4d3f9bda1cf269bcdf50e79329e22e89048e7b34dc39e4c6f80a22f2239ec73d181a329a5e0c12517811cf6320873d15252a1e69f897a8e7b190432482a30d76166c31486c1150e1b0c39e4a878776272c27b8a870e111cf64b28d3919ee31ba368c8bf110a23c439e88d886df0dbc3684d478efe2a4a69bc77f194d261e3748986994f190454942a3854619046248a928327259445f88f1123233dc0c98ca69a1b2f944954ccb99ee2462637c6c910c223c4393896111b222fc637888483e70e040f9837a887f10fc4a940b5816a003a394c47709921ca45004c158e1e2522574c4770992285a539c4c908ee29cc5004ae3824e13fc2e34a7d89ca29f23e5c5671b0919c634e84d3092910c600f8a0b02b617c208ac4cd12d22c9455685b50706045421887cb0ec107ce0f98670949313344218e1f13aa2ad2066c0c5019a2ab21cdc0810532005460a839b1a1925ce15584fb0dea1ac24a6c0691a6d209628d8ae28f171e2c0ee476784ee253212ece5104b9131e13b822510490c96263856d0a5631ec3f489db0fda2754407885b0dbe2ad403a86cd0ece0c92412c14b10490cbe197837a929b0b5c1128ae884c7247449f8973129a146c4ed819704c5090e5248242904b06fc16b882495cf2b9c417472380d21c8a533c4fb14cd304615680970d5a13dc6494c03844a22fa126c0dd039e093417f41fb82c22a4a0bec1fb02f92c1e1558a5e947f089413e8b068813102451f882e95bb0c6c3e649f795ba2f32154c2a91525235e6ac8922915f014469d480193ee1b8c4b346f187fa332a353c93b08f224622acc023003e156460144e79a8e248a0b0c6f10d4e13ec37886a70d521ad435c86b70d66058428082a5055613bc28182991a92235c04684e708ae224c45788011195139e35984e69003235446988db0ace17444004031806200bc33b43bf9822228210fc33906f9020e041800e832724ac2ba893a82c31bc435381611caa193c2f886f10d52064c155821e82c3395432785f1039217bc37884f316521b5471b86a903260da40b08dbf001a0efa72ac64f0de21a9c2808e54843f395410f85f09cb3049c3818380995b085419b837e85ef2ca417b8cac99db08546764e45824e13fc2e74da98a9636a2721c2f517571bec36a441b883620e239cc6e317550fb60328738843f0fb40e4821e9c6f2ee432789c70de21a9c53c8e351caa0fb410f465b80ca196a71ac6f7165236fc36a846f05f9196e14582508b23196c721458f8b1e16426f0c367049d375e1bd838103e608822c8c5910069374e27989c0868f00c41a34891913a22544568891113622642ba8521194d27ae4f58854900320045344d7380ce038424f4345806200cc1a24d598a2e25123f5c961120a1fac4aa4ae38ace2b8a031c063001d35363f689911292098c48c4d21947e32d2083c28d17fe00bc083817b0719343e52584949763146c5d88b409a0b22ec40d88d499fb1c0c6e94a39883228e2675c635196933460848c2e927324e42fc893e999b24cc49a88d1125e2ef44924cc185ca0cb41be4cab824e13fc5bc4c8f924614844a24c8d923e14844a04c8b8aea250a067c37b06fe033c6ac4c5d93be206a61fc8d1045a22da603c28b17053016278872a8c27210c4ea88450ff2184a5fec6eb0b161b82255c9d50f2e206c25582349773193c5094b478bfe23925a2c069167713d45194b3588f232522a0c5411b8501ee1e8807a848f051c0008247048603240e24b0591f61af44754b0380262c240408ac70202323a30bc6170a192ad636d81eb0dbd2ace14e82f506f528561538a14955b13342db4a8f854a286a3b1c8eb0ec621fa545cc3111352a06213849c868f00cc1a34a7b851a09423f5cacf0fd62afa53bc6351681296631982dd0d9529062998a118c621b224f8c413092527664f884569327051c31787fc8a2711fc2ba8513095a0e2c200496f84fe06fa410cbf5104120d637286a881130c541388225011120ce0338123013517ee278854b0e55174e24085d70ff9168e71a819e80f713b400982a100fe01ec540800e8b3b09e45f9443f924614ac4bd423384661b6a1cdc2a510e22e0c07f8de0832f28144ed8479179a1b2424981c301921054397871b003a1d343e4882b073610fc02c823d0b3a065c3fe443f800600ec61f439b93b6) (ReplayFast.packedGroup 6 0x281416686cd18d6105c5b085370cf200ac3d382271c3e183c3b888ef0dfe30741c8831b139e22f23b8ca0518d6387c30782cd0d9a105c5b089d30a6e0fa401584b30ee223ac39b871b0f021d34403814b14ce21fa403c48b0f4e1e3c16682270fff126c1244771940a31ac3608e1e8a6f281429b8d4f12c11d8e01380ae8a6f25541f48a05059a1b3428a82270f1e31ac3148a870ee90fa604b802b140a0fa429b88ea8b0b0ccc57743e980562814166858511ce1b1c1f486cc8b0b28141668bcc8a6f2bbc36383e991720cca015c7710056177429b8919140a269401585dd1c3e1b04015834b07d217743c782370ffd0fa63b88ded1ba6281441786c707d200ac502882f0f4e0c3c52980c1134a105c6d1822707221e3c16689ff04de26f460d872f025e384a29bc34b140a0b342458bc5179a025c3c787630b0a24da015ca05105e1b1c015848b012e332a015ca05134a1dc433c82270f4e0c3c1c8882f082e294c060878f00561cdc414863f137a368c30c876f025e053c0c0801d100e09f6502882f0f4e0c3c52980c1134a105c11380050ffa169c284853680571dc4502882f04de09f44d3802b13fe21ea015ca05105e1dc413786c70b0a297c4ff802b0665269e50286c709162f144d38585012e0cca4d3c27d04e622023b8ca05105e1e9c1878a530182269420b8da3044e0e443c782cd134e00e439b87330e5e1e043a5875900b61dc424780af004e0ea43fe49a7848a092413e812f12c21cdc4d389f2950f01445e8824894e32f444de40438bca010a1c3c38717f1298e10a8703024e39641bf8aa919b1286e011801f0abd15961c4850d12d2102c1c98ba488ab13ec04b423d847a19c2130c4550aca16d20b5c16b04c1240612a89008bdb1b542f6806b141527ce3b7814e87d70fac366897a93d718d467b86c8939724f4290891a914b11ac1dc83f68c573124379862b0d8634ba379c6b90de5151e59284c5073216d42a38968913b21b440988690fee1fb459284c508b60e0c60b8a63113d1bce62488d908ae1bcc5cd420980d2082238bc11f198100ce01184291b7d00be019802f0b4918ae315848b0e2e1b4604b893a8c5725944e586d11172259c358877f0c562a3c50d82ad113a23044798d83114a34cc443489d92c222e43bf88bf12ce1ac444e88f1062a27ac6be489d951e228a315c9610d621dfc45a891b11ce18ac18a86dd10ce28144d28c4911391b4636889149397259c4b086b10b4e1b4404b89211226246c31588248e2f259c38b8967139614843bf8961181a29c24e5c96709161ac4282877f12a222e454386dd10ce28145ab47178ace169c6c28c3310cd1b464e58a0d0e111ac60fc89670d621acc4b246b18d8e07e44b386bd0dce2a6c3688a890d7e236471c885f10261ba41558d4713e61ac2368c8f103f2259c37386bd15362c1441786d110be0ab440987171a8f07e44b089670d7a24ec373894915361eac52f892a960b25844af862b03f2259c35e893b0dce2a6c4a488a3054a29844ff86ad12562eb4281856310be24144098acc8da3258447881f912ce1b9c35e8a9b05ae20bc43087271a8e1afc3684a9b953625222eac4f30ba9131e47888bf1afe131a2dcc2dd0b7212da352c2f503e6093a22fc5790e761ef422f420984a6057c10482508aab158c2b68b048937016c00086a484ab2cac17d8b2b02be0954595815f0aaa282c24d85f4993f146c6ca4a719afe07e464f8a7095b7089418a8adb134932ce293873288eb2a6423a4b5792ca2584363895f19962be214bc2971525227604b8899196a22724cdc99b15dd1ede41b88be8b33166465987b700692a0e1e983f48e470a84391431986322d5a03dc3d107a6004c261807b013e0284176811d150533760098e5d08e213fc5b683f7072a0bb464c809e9593162465940878b1a021a42cc31910b12ab6145857683cf079c36644cd80c2027a0a2c3d1075a0512159c4ed0026084c564811b161220fc01a40cd8ac6146c4228843109a281453288130d9a070c3fc84cd08fe12c40668aad0ffa143c07480410e5e0acc66e4e558e06087472847b188321ec2728c4710d2d2d7e2938b5e96bb11a46cd4b4b899a2d72256c47f0a362d2c2564e4f952a17126cdc6ed1b3538de3478b6f0ced387e4aa862d12bd08be2908ae6812708bc0494473884211ca707c4ff183d311e2be8c469a931c0c4dd837b06f2049410d80249a83163c37049b38ace3172081c9b3020600224d9c04d020602da4cbc4c9132d087e08f821e8a2733cc6a0858e8007210c53288450ff211fc2898171000626ca69fc4e9133134de13a8225145d349e18a896e93af275c5f245798af20c6436f4c97824e1c0c50a4c5785ae2f321cdc4ef073522be4578494985f13ec3f84b8d85961282014c02911c12bae2b38d66936b049c575482d8c0e23723e2c9d5165d065e6398cdf02ee2e22014c4790a2e125436680c909261b2420a81c30e5e0c0c3ac850f0a1a00e41c280ad0052039c57c85b7032e203a21cc3a70f8a1182014c4790a1e143421c80ad0052100232ec335051e0de232bc21d08e22ce434b86430c9e195c516865d19fa0494227882d136a0df2299ca01108a28142998a73082a1b225c5cc4514821cbc5f487bd0db92cb618c8b2c96430c5c36e4b038ae62f542db4ae793b6065c5e44ac5852a))))) (q (q (q (ReplayFast.packedGroup 6 0x1b3406580e1091e00f402d8a05059a1b34635841701161e9c11387470e9a1d6438d84b303720e444ae82bd063e142405740e1844e28146358e1f0c1e1e3c166824901c225520c7cbcd00b5038650282cd0d9a032c63584170f4e089c25984590e361cdc3af874d0f02126c0d68521031d010e4b080178f4e1e3c50282cd044e31ac3668b4f0bb6105c00b848b0352149c02180e10491010e0d487a7140a0b34015808b0cf22d3c2ed86cd18d6105c29387370f02078c284876f044e08dc15787fd008606043038d148353005c2458a05059a022c3668c6b082e176c3c78237035208440c0828108ae1ed4183c5a7064d08461088a0518d618d416686cd0bb62d3c3d3837e835328140158c6b0c5218d416686cd002e122c20b85db169e1e9c3c7822712b217c40a182490196038638d87370e9a1e0424d4017940a00ac186808b0cf2247c60787790eb20b7c4bc80e1059a1b3463587a70f1e089c00b83070492123c02a818f0ffa06a415c430d81c22814045867918d618d42ed82cd169e1b343d38211061a248c00b837f860e030467781e3025e2dfc3be4307940a31ac31a82cd0d9a105c2ed8b4f0f4e089c38d873707d61d7c3b787810ffa053c0f18047060d0c361088a0518d618d416686cd082e176c5a787a70f1e089c16f8c0f0e6e1d643bc876f03c6063c1228281029e0004183c12f1aad063e50282df059a1b3463587a7044e123c02a87fd015e03c40c74211940a0b3404586cd18d6105c2ed8b4f0f4e1e3c113824901961c6c39b875f0e9a1e0424d848f00aa1ff40c7896703530c7418f83a91c65063e6d18a530ec60ea2070ca05059a022c33c86cd18d6105c2ed8b4f0f4e1e3c1138bcd0a4e248c38d87370e661d343c080170ffe033e50282cd0d9a149c63584170f4e089c3a0818e81171e9c3c78a05059a1b1c11386bd0116033c63586cd082e03840d489bd048a1ed40e0871b0e6e1d7c3b78781060e0e3c1bf8b4f03c600e418680af0a120842186c027061a0fa60c48da286ff24fc5e6891c860f1e3c50286bd0b0a022c06780e103520b3436687b518d6105c4de81c1003a20ac39985a709160c9c18388f501fa0fa431f4307940a0b3404580cf0d9a1e3c35e80e103521ed46358417137a070439b87810f4e2d3c18381e2842308443fe41e3859a089c15c8cef03c60622183ca050116033c635878f0d7a161407081a9137a070416686cd0f6a089c20b848b0b4e0c9c28487fd059a1e3c50286bd0116033c07081a918d626f40e086cd0f6a105c39b876f0423181c02141a9859a1b3463586290d8e09fc47a838f0c6a23bc522860511c9063e1f587fc81c3281404586c7005608dc15786bb11bd033e0d485850116281416680cf01c2258435e893b140a176c16686cd18d6105c3c782270f6a1cdc3c0871b0e9a09143d38bcd09350386377826f0502221436680e10b1e0cdc108812706fd038637786bd0d7614545aa89ca819f1614377808b140a0b343638237055e2d3c0c7826f050209d444488c3066a049c4da80cf06f6328c10b8ccf060e163c01a8d4101c211242e5418f8d7a022c1668a05169e24fc3c789bd01fb28141668c6b0d9a149c07e8e3e8117161435e878f140a0b34113867918d61b3431484170116149431981a90eea26f412287b51c7e007441585d7031e089c07e8913091e01542b487fc831f18cc20b818f01fa123c48945d78b0a28146358629011606a42eb87758dd609bc1408885043a2d743478675006a0ce45fd45d7940a0b3436685150f1e089c122805109ea127a07ec4170f4e0b3411380fd0e821ff22dcccad0b1d022e04581a98056258a045c8f10116281416686cd18d6105c33c87a70f1e089c13f8aa30ffa09143da85b9183604c43998c1d0bae186415e80390e2903f62ec86330351022e50282cd0d9a14542c286eb0d7a1e9c363822701160e3c475847f0a1223a415c858b09ba27bc18480fb0b922ff423480fd1af5022e50282cd0d9a31ac20b85850b4e1af401587a70f1e089c0458c8d04fe2a8c12287b50382123c403408b940a0b3436685150b0a1bac24587750b1613744f785c9011617da3bac5850b4e1af40158775140a0b343668c6b082e1e9c3c7827f15461ed40e08807864e1d043994775928211fc498460389d23242292c5850d7a00ac3d3878f140a0b3411388070d76387c49e89570eea1b3c4de85250a4e053439987410c05201e2c2802b0f1e0b342f88143161e1aec3bac6eb024e25ac1408275110a230419a8a148ee30cd45f186e10ce630aa0d4c7a717b618640d447418a1218bc0978cee8b0b0b34502850113a62522280c6bd127506a60d482bc87d31e3c166822704fe2a8c60d8992805700ac1f48a0518d6115635d8e1e87d7070466a80428057140422a83e90056281416686c712ba31ac1f586351ba625d2280c455005628141668501128a2f34491450188aa281436386e70b0911560158e4c87d30fa422a85008a6f0ef426d4501859a00ac1f485010dce1b1c3a084fb0665140650286c70a020faa1f4c78f140a1ab41378c6b137a18a45e8402b87d214dc30a877107d214dc279802b0f1e281447a8c6b0c6a18a44778b6714e11dc629b8dd307d114de29b802b0ee223b461783e88ee3281463586290ee22f4450282cd0d9a14541f4878f044e092402887748ee3) (q (ReplayFast.packedGroup 6 0x33ac49441378722210c42289db011a246449c84c913aa2cbc532857517de062c037895b18de027201fc84313aa211450289db199a04dc01f806f013a01440dc84e717ca244a0dcc79713aa132457481b911a62f2447041b9965e08b440d877b0aea06e439d8c0f127d04de502894512f6248c4ba88e30a422f344d68a730c4a17e411682d1070e359201fca650f2e08d446988cf09922fba016c4ff024e0dfc1838dad1b42169c45f82d300be0e4442189d50f2e00fc0168967165e30fc517403f824e0dfc27f805f060e0a741758b90805b0e44421884507d21e5c4ea87a70a0a0a741168967046a1dec18d8c7f135201bc50f8a9d013a1cd401684ab00ca1d7c3c087d9004a04dc0d98c23056e0afc05f803e86ff0a742c18587006a0dfc2b08da1117e0b4c02f838d0722210c4ea881b0d8a0fa6416887487230e441d4c84110f90e46500838f8f2a21ea1c6c6a1053a160c2c3803506fe017c1fc437f89fe049c2388a63183d0c9e3ea82e081c313fc070430d88f2145c26989e4860f11ac29d85c683c301a468382f103c10bde37781270b7236aa169c28504f622fa0e6c381039a375a15ec47119e6298c5c440e1824e017c14e86fb01c21a92142c05f11090a0602f8b9084fb049c707427585220cd45c14249852a29fa048c15d05360874613819f033209246788d5b1bba024452a424982ba0bcc4db421f89be2d32108c8b5099222da0c5ca65031601c44ea8ae90dbe2ad412d8bae83ef25dc499892112f606e439441ed919e23845e688d283c734b447f84d5122107163fc839c838317bc4c041b9991624ca0d6c1fd07b906a626f83bb102d063e2a4849082f713d4425415988e22c6c2c78b391caa08743398035023e087c55485ca829f08740a741539caa2ccc32b414f854e2cf20a5c127051e13fc655801316d234ac03e88a5004a037406f8b23006a119441f8ae2827b112c3c24107851232f2080c6591c8503f60348c6d02b20782070c2f7183d033e17a8d0881832c240f68d3e816f13ec5ee8871020237a2024caaf14f60e34507813d02f6041c02481f705821b1406880b6815f10cc2db408b823e170c3378d12808f254c26989228087009420c8a28807b293c3298d5e8057022c0008966804f17fc487401787321292000ca05002e060401382df0001005e00b8a05059a010c366878f046e1dac4bf800501c2063a013c017140a0b3401580430d9a31ac314803d0f4e1e3c11382af0302000429880c10f6a149c15c8cef04de260c13f88eb061204bc47388ed09ea2e0c47481a903723512000ca0518d60b343668417007a07043d382270e360fac3af8000802f2814015804318d60b343668417007a070400b87a7044e23dc1878da314a604bc06087370e361cbc4148805008e1ff42848bed004e060413e40478382179430c863e8087005c021803d0f4e28141668c6b0d9a070420b8047015e368c09780cf0302052c60e8619007a281463582cd0d9a105c0e0872f0116089c11b80fd0ffa115c5f68306819f281463582cd0d9a105c01e81c10e66089c1f580cf004e1ff2057c03d140a31ac16686cd082e070402180470e361e8c3a6802b06961e3c113831b01de0fac14282450ffa123c6e340478056005c4b887a70f1e0b343638227046e0abc05c853101821ed44a782b904de1c0c09383091bf9010e1a587a70f1e281416682270d9a010c023853101821ed407082b9110a0c2410e81c503c62522023ca0518d60b343668417007a07043d382270e361d7c108800503020fac000c7fd02a6009c000812f056e0af418f80ae804f00f45028c6b03820b3436684170e6e1e04399876d0e361d7c3d38227029e2a9c0d68047015e009c07883e8842300f45028c6b059a1b3420b81c10e5e010c3d382270b4e1c0c09380e107d61ff44428a150612368c529812f0a122fb419341b9950e2eda0d4c1c10f4e281455385e5035a1ff43c0848309021c620c7c7b5044e00f450282cd0d9a31ac20b83eb0ffa07042d3878f048a123c0a9832681c300f45028c6b03820b343668417002e1e9c3c78227100619241408a53048a1ed460e81a9091e03820a9c03d140a31ac0e082cd0d9a105c0678cb281c3142419340cb88d22dbc34a8b7115520b4a01ec78f044e0b3412480170f4e281463586cd082e032c07085dd007a054c38d8c1d0ebe1d343fe8619056e0af40788039031e02ba0d4ca0518d600ac3d382270ffa03bc30c8da282a71e3c11382cd0492281436680cb18d62c3c045802b0f4e06e41c882bd01e200e40a98521015e1d743d0821112f20c6c18781a884231e3c11382cd140a1b343d3839102a614ac1848043161e022c1408aa3110a071418482af1aa208445da88fa838b0a0444282750619054e3c78227059a09243d38a0518d606e415e8039014a0e44078830901c21b3406586290086014458786c7038a0a045518275110a016c3a38759015e14144e98153061b22ec64b88b082a7054c4738333042308740f1c7031369054e2f885ef02a60ed464c804e838b1e3c11382cd04921e9c5028c6b03720af401c83910d9a032c587808b005625e418d830f00b61d243cf81a981de0a1201ec78f044e0b341248a050d9a032c63587a7091e00f40d481b907220af40788509171d06a601e848f0196105c0e240e18f1e089c1668249140a) (ReplayFast.packedGroup 6 0x3264266419b833607240ce42d3876e118c1fb42d19a2611a42378717006907563f687f703a902de3bf84ef149a005405b839a859727845d542bf89ee187a15ec10b19410a161b682ca850313ec152820884c716841b5425b8542338a129c06905420574129424f86ce342a11ac4bd00de08d2110c24d0be907de6db88ac83df019c07141ed89f212920f0c6330c621cba0eac8130a8d00fe408803e839b1fe4502833315f21b24366850f0a1a18e431b80bf071610dc3f2418b85aa37da0b6c10f06b50386070895482d735fc478888512762dd45f2416380c2013a09bc8ed0aaa23a2095c89b10fa23a44998a3f116d045644b890d10f2239451f88b281c3228c44284c712c903266fc8bdf1105031620c85f6815f14644b34095824e13b415e8c1e8007000c4dd805f17222cdc142860712c100a63768cac80070a7412780290046000c02f829d0d4202540b183b9022a0f441cb8b37083a070204ac157050100a602f829d049e00a46cc402f86a60092016cdd1013900a60af8b908007000c35982d3117e000c01786bd00be0a7411b834b07b61a84016897d06661a8c42289db140a1fe406486bf01c202541848337067200d405788d311aa23442b18028815f10b433c86a112fa1a8c4268813108629943cb808d07b608b4428825f129224ac2b7807102561cec3ef81370032031405741378e761d1c351884d10261f8402c85b713ca05aa095c16d110902561a586bd01c20b0c3768679109a204c42287f9140a276c19986a112fa0dec1bc810f0236085401a86730dc2158401480950b6e24545738936822b0bb412840c98d4225f435188450ff228144ed86bd0696098c08a80c90d7e00a2064c6a112fa1a8c4228a050d7a0ccc0468237069635640958911124a249c4f28bcd175a03244d682e082571a8c4228a0513b61af41998237069605ac36686c9135a0c1a08ac845140a0ccc350897d011a0abc11680e1022a3564364862505a218dc09b812b02d7244c2b18914822b0abc070822d109a204c4218a65108a281419986a112fa023404a86c90c4a0b4431b8115026f2444095c01d0f92062a08ac4b10c6e00743e787c903162452070c845140a0ccc0f686cd1ab2025642688131086299442287f913b60ccc350897d011a250c4998921022a2542016c6bd005e023402f829d07b6049c27f86ef05ee00b41c88095108a210c16189bb140a1fe4532846b03da32bc448822d0ac214543fe86cd128624cc67f89210a1e29cc0558564812b1af46eb81f3039a0dec50d81d50b1e1722016c2e3065d000e001802d0a820bc4683402d800600b445f82d300be0a741a583db0d4225f44b380950d462114421884d13aa1e5c40986c101c235544b68b2f026e1dec2e9812b122a248463a856d169614c429786690f7a1f8416d412b93aa1e5c3bd8b2f14ca206457484770bb21c7439f87d102561c5209bcd5514ca2754350897d026e24546a88950826f1a742b68a3b04b612c2070c6a112fa1a8c4268813108621145028a270696038409b822d02d60b0c17186cd11c104ae038812a82d71a8c42289db136204de35188430f2e27544228a0513b628bc3bd8137124e254457485330d9a1b246d78cfa826f1a8c42189d50f2e1dec517884d102621145fa873b0e7e26843e18755026e21f4499870f031611f423d807702d5062e4ed84930bc60e1c20a83a6826f1a8c42189d50f2e1dec517884d10262fd439d87c3108a276c40c8c0108ee2aec2b683890822062c1d340e193aa244448a89210f8a15b401f40958d6e000e01688bf05a6000c01789670d4225f433c88530696025437c86a318ba210c42689d510261b7c18486b91566234c467867f11a90256350897d011a214c19986a3108a210c4268a270ff2275440986df156a0c8c0708943126624844a8839d142e0c3404a80bd0fc1038601f8915045e24da01fcab516622082014c8d3119e00a446a402f89f201a4683802f1375000e01688bf05a6017c1ed803f05e2341c14e834b000603840e48a56807f00b442988bf05a6017c1a583db0d4200fc046839112fa000c070884510860b8c11087f913aa0cac0f782c10d7202944b3833304c61b0c2878ab712790386429829d06961a841c8897d108a210c50289d501c21ae4001c391109a204c4218a65108a1fe44ed86a112fa0234429800312a6251446b8923126a238c08ac51d0ade0452001c84d1026210c4ea86a112fa317436f86db156a341446e88d311a2233c19186650cc21c7422d87d700050386350870512ce317436f830906f20b0c17181ec807f13e40348d99005f0edc250402d917e0b4c02f83db024e13fc01680e1026e008c203846b057e1c0c0fb8ae30ac200bc11081e1053a08dc1a58391108600fc4ea82af05c60dfc1bb832706121b7c647437f8ea22232193c391108a28144ed832683ef0afc38180e1026e11ac203802d09fe049c45f82d300be0a7411b834b07b61a8428a8549084a0e44422803f13b6281415783ef078a07dc193c6cd0d920ea41c7830789920c9a15fc0e1026e11ac011802d09fe049c45f82d300be0a741ed8e450a920afc6eb839105c600fa15fc0e1026e2cdc14041b9889e1a3209bc4ff1376341c0168127117e0b4c02f83db026e307c50d8d98826f0a741c88845140a00fc1758d19026e2444492892f1266))) (q (q (ReplayFast.packedGroup 6 0x1f7435d8b10817f241469a88f080eb24ac4518949098a0bdc02486bd127611e4295882f05ae0db4256885b10aa217c56f87ed0fee1f04409811118f614342878ab907be104c21b80bf08c2280c3ef87590159001e49585dd05ee012435e893b08f22524295848b0d8e13144518075000e23c46068905159e204440787f7039a25a203ac08d117e08944a484c500921af449d852b091625843728b771632241463186a9110a23c41378409095a0b5c296822f00aa0f1c121880f00ea1222003c4c508f214ac24586c7095a20bc16b81cd10b6001c3fa880f0fda02f2046c08d0a0624144df82f700921af449d8949022a038c095c52b13ee2b3a08ac08d0a0626fc17b80490d7a2524295848b0d8e0b0c08a86e50dd2258456788111a9a014453d86bf01a50456046850300922ea414b40e3853220d44b0400788f214ac5e68adf10b6215442f87ed0f82204c24a84930a1a143c1308413159e00e41c280e7074e001c3e1875906061cec05684010cc6069c311408d811a01244c386bf13f6034a05ec4c512d22e5c55c408d811a27ec451408d80921af449d89bf05ee11e44a4852b011a2f3442a87c10a1e143442f881310b61fdc3f68961159e02fc50188d9067a0a6405e40bf925613144b48ab902e20e4c5cb40bd84ce01bc05e84c5125502f65e6885b0fee2f64495408d961a012604680bf0576023433c80bf12ce252429580e31ca624ec2b38c9d11b202f41468049149608dc2b3852b03aa1b7c55a85790256203c2db8bf5069e1cfc5e6874b022904ae2958a05064d012623c852b13f6130c61d82370a56159c64e88d90dbe2ad42bc830900920b0c5e6885f022a204c3a38bf50e7501266048048822b11e442d885510be1fb43e08813092a143c576803900b102f64a4852b12ce038c729893b0ace327423c848b022a1774451882f05ae216c42a8ae50fda27543e08ab50af21434287843b0e7e1cd43e3875f015a102405e8496822b228c05f89490a56038c729893b105e216c3f6877f0711038e24586d1011a19e44a489670a5611e42b380e3055e04544ea87c10dbe1b6c405850d0a1e0ad43ec861b1935045605f89490a561fa442a86cd1ada0b0c09540e39292259c2b38479017e096429580e30fd2215436682c3022a2254095c28d04a201446874115929214ac4b388550d921b340e1880d0fd2159c23c808d0cf202fc5b08299167e239426883a115ce16dc4338bd5173d038e4ea87c10dbe1b6c55a850d0a1e03c421d87b2811b02fc4a489670a56038c17b812b011a177408a89610efe0dca08ac949017e038c17b812b12ce14ac6c288a3071a217c409855b12c102362458097011a24ec4b382590a56228c495811506fe13141ed838b156a0e3442d88550fee285c6238078871b2f1436188d88717122c04b89670d8e14ac4338a0512c227ac44e437390da204c56788ff113a225a095c12b032718ac549412b817e0a3465e848b012e24ec07182f712922e7408ac52b0fd5038e05f80e309de27ea071cded017e1b1c5368709147a344205fc48b0da2252429589670326219c50286c90ace11e43fc850d081a1b340e1850f017e21b4409812b0bba038c1c2801d0f920e9c26883e518ed038e08a819310d21fb44a4847901c614ac24984c317cd04560c988690fda219c23c812b01c6259c4a4852b09161b1c1b98493098613444c88c65160e298408a43738cf214ac4b38a050d92159c23c87f90a1a103436681c30a1e02fc2ee8385003a1f241d384d1045d064e4a489670ace11e409580e30a560dcc1c584930732064c6f88d9e8327259c6c281930bdd0e2e2688904817b0e1420584d1074d02b601c80bd01590dce4b3856708f214ac3f487ed0f82216c36486cd0386143c05f850d081a1b7c36d8ab501e210ec4d7412b81c6394c49d88bf1292259c2b384790a560e2c434886710da1fb450287f910261b2454f86cd0a1a143c206860f017e070c0958372871725244b385670a56206c46c838b0fda216c193438b929214ac1c4c905157e25521bfc6b115c22a7a1b9c903159e3072095cabf1209038e4a489670a56122c04b893b0ace04ac6f3812b1292259c24580971276159c46c8c8901c6252429583278d862a7a095cb9d1a6a18aa071c949173a18ac33c89670916025c49d86c70aae04ac19386ff138a130c07181d5845e219a071c4c30ace11e429586db0cbe1c4410d837306d22cdc01281d50c522d04690885500a21f0456b80e283ab2b64346412b86fe25245ce89670916025c49d85670d8e14ac2818c49025607546cf437f9292259c24580971276159c275832714c2367c4338a0514de2f32070ca6101c10db62458409127508ce3fa87f713b621a455d8495073e08ca0eac86903aa21b21b5c8670ff221a43f68523092a02f428743678af22ad44d0435389c21fc2085c44b04d2042c3f74333801e013a197c7ed115d0cae5ce862a864f1fc4515862a8647194438040df804a26ec06f8250860f282422b40a98152189a17bc949125615b42b1850112cd0bc619c8a2485c723d413c88c285c301846e8809e85ab019c16a42db88da0fda16ac2a7083d0b4e14a8c9904d1088e1878c308393004c15083ed0e45066e009829502ea00d40bb819b004a0edc1fb84210939067603e822282eb004c14a82d3004a32041d6819b02ea) (ReplayFast.packedGroup 6 0x24644338a050d960b0c4d2857f11450026081800901a2058435f89671bda0dfc070410382060344082c16106ed040e1a980d19bda00245cc404d8dd22b42025c6c30d62259470f838d12cd003648e8b4912290026004896509de31940fd87390de500260468009001a0ed41408df517950026620804b009a05546c081af00120dfc6fa817d0582074c2f8404d809a138401283bd071e17ba026c04b0d8a1ae44b2837f0d7e0afc00484e1003e205c1428df51ae6019c00a849f018a036c13180a304de0aac1a382c1027e2bc41bf896709c222fc4518adb11e1012e6e8816300131384004804b009a087c5c6400981a21b140818009020a26e203bc2251385016e0b08964806f239c44c82711ac2062c01b805b0ea601da189c0eb0626079a1cbc8e70a2e23b2071c3c501c50e4e2b38948871f10a4540438d904a25221c5c0bf1145034606880d516250dfe41b837e81c7038c5f24389929235d448c437f8d720dda1bdc5170fd50dde046896486bf001c34d89490a2e25940b0896112aa1fac2fe8b9d11090d5613f8782862f0b5c13f8aa10d46215c298852f1086289c31989d5037e1c4c18c831706bd00de01d80368407134c4f2867108fa2e1a0dac30f18420d543ad8713036a080a1b9c28b05fa196c6f042bb858e16a436f82bb19390cfe603833f0102165c25f436d87a600d21b2c0691a3d0d7e1af857113410d7e4228843140a275439886da869f1a046e842cf8c660b3c42b420989ea0a2c104433d8512337212ec68f0b7e1a4209ac2d704ba089409a43398d061a143818655145a27842a8812506fa335c2e5433788e21a3214dc21d05360de216ac63b0e2504060128b29020108365c2873b181d072602f819d89f207246e1419b89f20b540ce819a83ab13e40ea419d82360672032c15d00ca34ea0ddc7930005061e162822704fe21a4433886f0f221e9c3938aa3048a0adc692835903760d5c0c380c303b2039c01c820c865f047401a425f80e6097c07c801a86571a8c4218a170a6626ba193c921123e2a844734311909a204c0b88bf50f6500fe5138171007d033642287f9140a146c5a0861701990216042849e86070ef448043018c8a19bc34642e98606258c4a4830105d22fcc42189d513ea24ec4228a050d6e25946b88776860725246248281012e241448c893b09a2001c28b856712ca1ae40b088d912c2117420d430186962ed435c89650602258c140808c86032524174834b1afe2ed41848c070d722594495828b05d60d346e589190d4615dc1de88450586281470a86cc85d30d2c174830306010ba6174891904de25940038963050632f444243038d722ed2180c94905d2246435b893b0d4e145c2b3830112c605846248961120a2b3c431880c8603145c13c828313ea134c45f8885065e21a2174c253050222141418962857721a44378a270e4e1a8c2d9835885330a6415ac919000e25943718b1905690a666fa8298856b1ce45494299857e2a4a14bc60911090a364aa800712322efc35587b7054a22143b388a284e71bac10a86851a8108de3758337067208dc01a83650ce611a434a4237866e0ce401a84690b1e1bac2e58237066e0ce401a835f1552366a11bc6eb046e05ac4424237866e0ce401a84690dd6163c2e686e712c613fc2d1420b843633020eac175042600d2032c065136d07361fd851f0a19069e1538b7282e32134409884313aa2c0a095c28708de11a43c28d48800b07e432f81710da62e840b886d303f21be432f8c2903f205c40d3865f0da604ac0e681d511460014102c6b911b1075614e80df1a0e15620e6c1f902e2197c36986f908421a320d3c6d303f2197c17a89e105d2228c210854f11b234744a4821d0ed505c60fc816112c61be40e68885034e07e437c86550daa0bd417488a311b21dac4a4812702e212420e6c1f90df2197c10e82a71b8a108c4f041a793c21b543278be082e307e432f81711652170468d417183f2197c0b88655174105c627f890503f205844b182cb0c9e385a0b5c21d1b6105261bb868906f504ae37c8e1d0a8904560ad860c822314bc50840e99bea239a05fc0bf11e1038e4e48b52817f02346fa80bf011a13cc57940bf811a374c3738967040a23643628961110a35fc45f80890c9a05ac02885150bee24aa046c007123100de01b825e80eb008c1e54057823a01f40504049806a11a42c48d968017002c6e84007800e09cc0248a931bbe001a024c00709fa1b9c4e0832a800f01245308006809301d405f894900921af449d805705ee02344b088d9120a23c4163812a817f001c5448048811b1afc02440759892001a02bc0490dca1fcc003c8a300ea001c0468049129214ac45f80bf044a23c441782d704e2207442e88610486015c4188727028613bc5868c6512c2221461b864d04160524088831110761aec2f886b114d502fe0038301009101d6451808d009202fc6018074817f1aec680407580921af449d8479129214ac3ed885b0d7e236416684550d9d001e02486bd1276252417b800700ea24ac45184c508f214ac05f885b10aa217c3f687f70f82204c24a8c7b182e2f64286850f159a16dc1c180e301d21f6c50184af0159038e2628969182e0e4c05e40bf94ee255203ac92b00ea2584003808d00921af449d8949098a228c05f84790a5622fc4aa82250746)) (q (ReplayFast.packedGroup 6 0x8d635c854b093e014403488d9058604e4068818b164e0dec14983c10f1a11fc1ca8797046a03a21cdcb3714f233a21c7ca45043a14dc2f74313972a0ed42718b95185a10941898d3d01aa055c01b438d95aa0f5c5ee432385160c8a1c5c9d50fb2184436d437f804a003c01b434f869e12ea191cc0718e6309c5e940df8646037a174c4c316120382156c2e9055a00d21bdc0d10272062c62543779c5e20f4444426384c6293c522423184621f4c02240cd88fe21140668631140d09de23c868b179905864c6813904ee05821b5c0811332042c5844293844e0a4a1afc1230582171a0bac4ff02ea0ac46ec43539712337a05ec563017908ce2ba8232848f08a412340458d3a01121a3c56d14910cc607e81c882330a2c08c43278a0a1692189c5050ab90c2e282855e816b02d449d43078a8624ea17bc40312750ba62ca893a85c7160c49d42c98b0224ea160c53f12750afe29e893a856b14ec49d42b18a7224ea156c59312750aae202893a85531b1449d42a58d8224ea05ec517017908ce23f823280f70a8403d42a39b6a205214cc47906d505d627c8174804300845e0408d811a0382021c4f100850a5e2078438839b11e40e64033884200ca146c331152d0a16376877084e309c462641598dda0562140c2891cb9098e27c82a282a71bec0a9421189ea20ca0fdc517157d04de171813683ab084409c41d38b1a180a0e0ce4902b906be6e7804a834335dc025419393aa27d20bbccdf171205dc0c9400984261bac0044199948a0eec27c8817149d064e040829504d100de6e880368003206c0008866800f001c193418b800e26120bec0070381059e00389aa82c7001c4c440ef800e03ba0b0c0071115057600388f682ab001c385413f800e25aa09cc007118904de0038970820b001c3824103800e1c1a079c007121503a6003893081c3001c4be40d1800e22a205fc007130102de135833113b10116286851101e6011204bc94912ca146c627408d958a23f202ecb910095016e61c8b4111a9015e4228a0516822522026c62f0f15012e0038962806f0174027400980260a5435e847109fe163c02b85cd0b8a0fdc06d842503aa157a003c00912c2001c01b8df5052d003612a85ec801337c4006400786ee00346f18007001a283404b4007800e2464006800918ce259a004c04b1276002446c804d117e016c4b9800c809b00344e8800d009a1b5c02585a7001223644b2808d0dfe2d0a046c93b0096146c01b800911b2228c49589610056203c3d5404d801a27f4025804d12ce24ec006800911b222fc4b9805b92ca2b74451404d809a0032025c94911720032003c037000e2594025800d02c20f6c154404b801a001c4b286f50d36002418388d8806f2414606800d81c202fc074804b117e016c01b80e111d2002446c800d01a2259c53a886d102602dc47a80bf011a22544338b9d11ca117409b84cb0b76279c3d388690fee0f6458a847708b615bc09c8b9f0fc20b240d082b681c303844b380d1817e37d406840e1809622fc00488d90206206c0708868820700dc00682f681c3012c45f80e104e202340048b150f361da40b3879111b20b1418580bf103621bc081872717e1040e00488d9055a06640a18b0e81c3023445140bf817e02dc046800911b2012c4b088a311e22eec4428a35053228da068c0b7056900de6f68037016e2a4a01bc0e115a2023401b804b117e0344478800911b20c2c35e893b016e016c37189651146146c4b0864d1109038606884eb01c2239c003810281c300dc06886bd127613ac070810395862592070c04b117e002446c830b016e023402d80070a36247444c864d10f500de00488d901a21af449d86d7094e02340258b15117e016c4008965000e034c28d89d310b621843c8879b0e4e37d46a9889911ce09c41228313006d0346004800d011a37ba025c04b106e246441b80971276016c28b80b712c20234006800911b223c417b892b056a13144b3845708362e7465340bf811a003405f40b7820a37d400680b7011a02fe0048d10816f27e4082408d811a058405b408d854a2cfc6208097001a002446c87f31232001c4b286e312ce023417488f0811b023449d40b7854a2594356800709f62462046c05b12ce159c1bd891880b700344a4404b816e003604684f30d5a0a941c5869a8013016c00486ff0d72259400382b11231002602586b912ca1b0c004805b0d7e259c17b8d8510ce2814506800c80b7016c478404b8d36012c45c80be811b023434d404b80b623c4025869b000e034430a889881a31a6c00385d51231012e02580d1138e228a068c04b02c22594003805b112a3104473404b80b623c435c86bf11462dec068815d0096304449d400d800e1b0c04b891b001a244a068c6bf0325016e07080070d36034404b893b00b6177400482f706bd038648c80d180b603444b085fd1bea2212068cdd30d86257c02d816112ca18b4004837f117e0bdc4a480d112ce0c5437e82d71882228a068c16112ca016c2ee86bd12761b9428d828c80b703444b3805b12aa27e414c405b81a2259c48c8955000e016c14c40d181a21ae44b240d186fe22fc18a834b01c221a443787910e4e0344451827102690346068808d0d860a0470f40d186960dfc45f831501a20386003837f00121b0c6ce89191b3e374c17b40d1800e) (ReplayFast.packedGroup 6 0x1ae41ec800d03c61a8c42189d51a1a208a013c967010a009c23886f7001a038c1a28e4b108603244ea82bf0d72359c2b08c7c8193210c4ea80c91b3d038e5c88085004e1ae41ec8d0111e2208c00680e90dba21a448c847901b21f6c13c8c3f16da075407140e988e21bdc32f868d1b9a28b2050cb290141009e00681e310461ae44788027117e24ac46c82790aea317204fc3ff13450216025859b025a1ae407480bf010a380435a896709ca07e447888d9114606bc57d82c5044e21a4040829500261c8404f412d8d6a1ae41ec80bf0bba166c0c0811d12ce0d1458a81f90dba21a443387910f4e228c47888bf11b22b2c55182c50259047670080be81d3021405f80e9023a012c6e783730cb20ee40be411d809604744b34129830e211436f8afb0f1e1e9c217411d8d6a24ac35c800d1232280442189d5176a3672079c00d123103a605f80e9068a38040b040e981d2012a058c46b077202c2074c6b512ce00340fc891901b324ac6bf8e470db9034616484b881830d6c0de835881630aac21540ab93ae2802053c279163d01ce23c83a51211006e2be80730035026612f8b5a810b3814025404393aa0542006c6b312ce012c478800d0d72208c4518dcf0916010c434886710de1e443d3872711b2089c18782c5154634946dd8245056e04bc05581d913ba1d1c3bc870d17b60622021c0430d72208c1c9883911b101d64768a69117501c6701804a80871acc0388075010a0264641854b1592010c0338a2c813313742a580c10939021603a854b09ea029c0428098814f208c27a86f70a9602c423885cf024604745168327089e0cda04cc00d0d6a1ae441180a7004e00346e78099199224a204cc075104611fc00686b90d6a036459d8067145a36a416180510132133c4838903119a174414940c98aea24aa053c15d12ce034407488d902ce089c1114099801a1a8c42189d5108a1e9c35c86b50132029c17d86de814f15d447488d1174e0b141878dc10a160ae204cc89b0aea07da03ac09900e901c6359854b001a13d403880a70dee1ae405884710b9e048c08e8a2d1b520b9c17f8b17038e073c1d68b3b1b0e1a4c0308c850281029e03880998bf602fa038c4f5001a0d142a580750d6a1bdc35c8823162a0f6404c815d027203cc4b380d1027e236403880e9079a2f5c0338a2d1b5209340b3823480e30b142d38be50aea21a4433886b10de0dd43cd87a70e4e01c43b48d25056e0d640ed80a7181606ac0d2810f0fa619a41e4898b0881026604c890f0bfe05ec4ae409980ea152c04c84f5010a00342a583cd0192036665b88a0813301d435c83d9001a2c541a28099115a23ec487893511c6133c16286a3108a1e3c12280511675026627a854b010a003435c8b1510461ad427a854b0132127c064c6b9001a2c5437b834500a2019c5168da905862c5c122878d0d1e275432f837081330efc545407589ea152c0428c92801b1acc006406b84ce09a41a08c550252064404c400d801a0bf42a9804b01b201d41c0806b0096003417e855300ea03646728b4502c61a8c42189d505de208c064815515d6259a0aac953061e2352064c84313aa07b4013405d9aba359a006c6b3019201a40aa800d06ca017212acc130db6159c49341558a9613c424f415195d62522006c00d148e0552064c15116560954025806904b60322181c5630ace24d20a8c6b3155a054217dcd450bfe35aa169cc93020e0dda0a8cd6902a107b64fa8be5124d05466728163009601ac411896703da21940a84027804e2572110c9f5129107b62b3815193be367a06cc06903d901d617e82ef0cb20ef411084a280d701d42a9806b073e09bc4a68069155a0bec0a884a30762326402780d90132064416942fb80ea154c03481ed00960c0c064425191f60a0c44741ed876e07b2035c39f00d6082407e8b9880eb0e7c17e8aac80d7152c13786f700ea0bf412886d500d628b203ac54b0d6a0e7c137846f0caa1bdc35980750d1a19dc0fe8ca484b70bec12d43c7932a0e021cfc8f1132a012a1c0cb4711dd05860b0898f02b903e609384f5031d03d607c80f4827b2f745c1813d15a90ae66dc82b911a1022e15a83c11376086c323808b07010d862908b34869337245274289843a1bb4178828885f31be41b08d3106921b542398cd885a3395c168411b82360f1a173c4f9093900b657b8b1d00c200b210bc6fb1b621b5410b8b28835b06b4614400b824e13fc5b48cab00160be405141d18db62af42da41a7843a28b437c81a6833f004c62981d1033d0376527812105ce0522051c4ed00260e7c1e380a3006a002c06e8b22878f01fc1cfc4ed16f10be6009846509fe2da441f8b50834f0be40d34345917e389402542898dda08746148b6f1af5031651c8067018900fe42189d50ace146c01f40a1814233442e4400b98be002a0d6c14f043a06b20e5c2b11809004626180110719023e509839e80eb1bdc36a86b30d720bf41a280750512099c23481b90b96023c2e240438dee1b5426e8c83093a037469f8a51008611c40e542eb85160baa011c023003e0c2a1e0c2b5058200921d4c3f5089a141a1d3c70308e22cdc34b856b059506e623481b8874708545218dbc86430c8439d43a18e06087408f8a4319810e7e53c84711b7d0dee0df8791026909366d486b909ea28cc12680dd136d)))) (q (q (q (ReplayFast.packedGroup 6 0x160108005001a259c0d38288800b0084002800d02a601c2002c6b91046001401086d701fe0d1402580e91b9604cc49388b713662342099c00510461ad423f8575026504e64608c5d11b504ce680878681ff003437c82f513da0a6c1b186b901fe28b417c800d0df206b2002c04b001a0084099802102720014006804b0dae087437c80e91b96208c4aa8949123224ac28b8233071201bc13581a71c6d04e602580210c860034147821d0df22dbc2d7878506f227842368e02800b00340258021000a04ce0a98e02800b003435a8d0110461ae40748133114624ac46c8d0308fe001424c4133801a03ce17a8d0681d3003401086f9043a1acc079864f0b5e0324074812f801a1be43278b6f1765032600686f90d6a193c0648c2881e7003401086f9034e01c4074c0a103590326006821d0df20ce471b85af03fe11bc4f08d910595008602586b312ce003405f802101922c2c067837302ae19641d982ec81930034010807580063812013cbf50b6a16dc22980190fc10086411896115a6032405f85dd00421ad403a81f91292159c36d886910da1fb43fb88131bf627340098567123211e428b80270b6e24ac08784ed158d01d635a80c9068a01d43e5886916d62462063c0c70fc1032605f80a39c323812050c0810142046c135836c814313b44cc4075929200864b380c90986003405f802100ea0284097829106d62faa050c0750192130c05f8021001a0a340a5835303c501d600686fb0d7201d40938d2301d2003203ac0c9098602fc010800d0df603cc09382a700ea04cc2e785c90142111c0514133801a288436982168143003409386fb0b9e1724223847480eb0034153812709861bec0f1843100260282010c00d0df6152c2fd849d00420ef403a412f8192003437d812705221a9435c8d39099234a2074c29d0d4903264b380bf0d7203a40648d23001a04064b0860502962412064c0f3019103a605f86b503f21ae407480f3068a2364351884313aa26a445f40f3801a0bd463440e991b203a43518e29117d03a64b0884313aa181c443813310e5032600686fb05ea033c143815f03e6049408040c1913211dc44d40ad88f22d8a03aca0b0595009e28b82610926158c67387ab0706009c5d1400d8d66003202cc56708f201644214073808609e407440418d46210c4ea804100ea11e428b805982e2326a021c8b509a622ea006c6b5001900ee4ea87970191009e29489f0801b012c013800d1c5a259c02c8823027200ec33c8027001a02b406080430d46373c47885dd050601cc700888680e7145c2b380728183009c01d88ed01821a8c6e782831c022202060c02700b2208c021c043108502b648a88e7119e1efc4348a270d46373c1418e3080b3259c1578823027200ec2ee867901e604bc4af85170ace11e402c85170ace1b6c55a88f10cd215e40a089a10d460c343ad8845015a0712020c91511ce314445a403b8096259c47880411046030409c8679004e003401d8947122e255c28b84d317e601ce23c814100b321a4433886d0fda1fe440984930a1a16d41c283fd07ca0a5a01dc95f0082003409c80c11046246423c86790ba204bc28b84d317e617fc13f814110d2219c43682990fda1f6c3fc8813092a01cc28685b500760ff423080590e9e1f8a0a0c51708f21b6c36f8579107219a41a883670b6e1d6c408880f0fda1fe424a80ad0739010641180c1027219e4013800d108a210c42689db0ff227544098ab50082239c47688f311de0e5c0e684d303f616d40b884528083003401380c1123225240a08d0112be210c4ea884504b21b7c184815d13aa1b6c3348319156a2994495838908ee01020a0c91902c205044a4416198e2210a020c7fd00821d5a060c0c111e1057665f8b908183058409781390cf2009c0068919018205746bf8847028103066808955018205765c88113958a380a060c95f0db215cc2b8856d0cd61ef445f87470f1209e42ce88451086213c3cb87270c02030408985ab179e05741128b8682c3009c681415d93b62f3c02c820282731ad409c41418b3a22fa09cc04b001a009c09c8949017e258448c860717e622147008dce827323c442189d512ce07e457d8204825f009c4a440e991ce134c4764027804e012a042c2c919bd009e35a802680632ed446c88a3198a1b740ef8dba804f259c47880850dee009c32786b901e600c409c84d5025e23641878afb10de1c9c07488a28273381c421884f13aa1c9c46c830f15f6197c4518cb90d1d00c60428031004f1ae44118027010a003409c89191722228c701814109920556495815184260d4a0a0c4791a02381c4228b8111b104e60138139010904fe0cb8b9082732e4419e8e02804f009c025412d8cd22e1a013c6b5004d03a66dd82011ca22412071c9d50f2e15e4064c77b1989009e4b388f1010a009c064864f0d721bdc00680e3025a24645be812f06e221a43c880e8825f197c19b8904825b21143c780e98be21a7c46c40e3810a009c018c64f1772164471a4027917e389c68086b907b2009c00688230062246435184790986110c46c4031908a246423c8dd511b1009e35a8085004e0324018896681930d145dc81608063021401386b907b2193c37b800d019211c419b86970cbe00c410081f506e200d4434886f089e289c39386a3098607040b68afc8193) (ReplayFast.packedGroup 6 0x67c4a480630c520aa42b38a0710ce367a031c067077a0ed458e84db04320dfa008c175005a040c03381150d462114502801111b225240cf83bd076a018c3148b410551018e58e84db00da08640128063066504562618999071a0e540cf40678776137c1f381a9149e0454306802505b606546f2402d9146024c016817512ce064410e8197055100b60ba8191034a0ef417287af12ce138c153806702420f3401681490a2a0c1c31483090d9221540c98948834b05d40cfc4e3102e358a0cbcdcb0d4601344a441918332062646c81878056211470886a2809f135c482400f86520a3c06e8b1d15ee3264030804f0bde003c1de87ae8023089c166802b108a1a8c2618dcb030e0044040838d0a2a21240288c3c830f2d3439580510a2a30f20c0c419024e03e41728025042233e40f7417d8652049c07c8291053d05ee57f868e82eb005c02540f196b21cc436d86dd0ae20c82011c7c1193603c42874005800a008a0b9c00506250026002800882db00141854097800a025a003c005000d059e0028cba82cb001421f4163800a37fa0b0c0051c41057e0028e3882bb00146b84159800a350a0aac00519e904160028104820700140814153800a231a0a7c00511f1053600288aa828f00144904141800a25ea09ac005126504ce0028304819f001444640c9800a2382061c63d05a9005e00b895480ef1c0c09a404d8ace04ca00bc005013e122c00b80cf0a02228c4b289490a3617e44b086bb1a022a7c70f885b10c218045c88791144e1c9c70186a31b96166433a8213117e089464a8487090a032447882d706aa12d463c80770186051c02640c98dda032461440cf817e001400b809f091605044b289491146259c47880cf05ae2e44701814d10ce2b1445f8d7f0b5229a20a6c00512ca2814015882f11b2051628d82a88283024c00b809f0916228c4b380cf1722380c10e84df01420a9c0a7814500260f740b982e0819f25246818dcb12561a8c4228843144e28143c789d5166236d42598ab50e5e033c1238aaa819f29944ea8c471b25005e04f8017114602fc00289650d761bac70f80cf11e20b5c5c888570986380c2388b1b0b1e1ec42e6821915220cba067cb9102b2380a00bc0bf019e024c5c8809f1146259c47881410f7621143518e03098611c400b82b1029a0b242e3810f19b6337c6bf414d856211c426188f11c360b8c0ba85c71afe043c66d4017819e024c4b38141108a17fc47887bb11460b5c43388590d4619e45c88181013e005c30786c30061005e26182d70b4e122c70f895f002e26920a0c8a311e20b5c502802b154e2364361895e82731c0c0b580f905c9033e5c880cf1c0504d615882c916a903de11389e88177275418a8a690dba287c07b84a9170d006618a8134802f006442d881f0f22005a00cc9a510aa27542bc82d710c21c9c3e0812f0ec21e2405d81dd0032045a099c84d1026210c4ea8845140a2d0428d862903a103d653289d508fe15d46098a17188e2ad433640f394ca2754267847f01e603d45f24017836605341258419096e014400b85ea81771e243fd872f03ba149c05d84d908fe15d4287412f8af2117c3de8b2081e7275407987bd182503ce53289d5099e11fc5f28c13188e15ec0f5866c813f02fc0258e031232255404f80f31b9e0d1413788a300a60874099812f0dda0cd432e8c6102ca229a099c2b301c104be049896701e6373c1a288a300a60284079809f1146373c0298949021614ac10e892b1a06032423b85e3101e219c0e8410b8a5608ec11c87250ce103ce48c8955013e38ac04f80f30d46211450288a30126252407fcb9311e103ce04f88a307b638ac33c80ff0a021aec68080931c3e0d84079809281ff00141a586a3108a210c4268a0513aa204c04984b305be25246b889671b6a05c45fa899d173e16f2079c0050d46211450282df0966276c34e822904561abc6b88492813f027c02540df8e06049c6768352819f3954064c21d054e067a04fc9191c06027c35d8d010a0211e445180930a42387c5c8815911e2325455082250992055445f409f92aa380c451847109fe027c06484a701262e44300801316da05544b380cf07ee0f4445f8791144e0e6454a86a304fa23c463c82710bd21784246823e819f129c27f8471110a004c5b6815507ee0f4445f8a951a4e09f447840c99146027c27f847101262e440098b6d1c3624ac1fb83a9107e0f3c26483c316722a54351842711e2171c427869105ae043c393835c813f373c0298dad16da053c15e8c96812700144b240398d46210c53289d5188e0caa010c6a3001b08bc42240058042012c0028885001a00e4064864f074e168a038c291012900e601c800d01e603fa01cc04b0d6600144428967001a01c407f80930d721ad4411834b117e09ec4a4856718ba00e409c4093800623f201cc8cf0ace1a8c42189d50db619a455a89f5108a1fe428b8479061a0c441ce850d02e2024c01c809e80e3012c01080ff001a0a1c06782f50df201c4327815f01be1b5207fc6b9000a1acc65489490d661ae400289670ed62362074c4c305d22664040829102162faa064c04b00e32e44002c021000a01c435980c880e303a40068021000a193c2d7821d00e204ba074c00d0042001432785af0df208745b7828f0f0a0de454c89e080e3003437c81a70359)) (q (ReplayFast.packedGroup 6 0x257c049891911e235fc45f852105ae06fc112808903ce316c3cd805501d604b2018c64102dd00560008063002219e40188071012601fc0818845002a078c04a401582ea0e8400a811f0e0605f407c820b030101fe031803100e2024c33c807f03c602763518845012b08bc48c407f806201c4000801102ea1c0c27a817d0272049c07c801505ca06046c4865304360b4401a40718002018c0088071065a02542c6811f0e0613a403f8d970b92043423780d502d902562c6811f0e0613740c785c9086a3302038c001002205d4381812707460122018c031012501be5808a00806300440ba800100c6098c33c803100bb2464060892a80631c0c078809500620b941b48de480631c0c6d681271b122e22000c04b12ce024c45188d9000201740728063002205d42ee8121098600c40378087034101be01587bb07b223c41bd88be806305d433c82630056219c3dd822701a624644788bb50062148413b8afb0c3a266a000c96711460174008817511b201c404981211b1a130c1668227023e1c0c2388d4b00de173428a8561021230f4000805103aa0a4404e40718126098c090802b09862114081811f0e0616342e485150346050c03840c189920034500406f8b1a13942e6405d8096024c451805d00de004428a817511b204840d181431b1a01c62a689b680bb024c4518071002205d413180d700e200440ba826308e201bc28a80630b4e01743818dad0ac20c9c0dc844f0c522ce4364885513aa1b7c44280ef11b101c64b38093002201bc28a8063114605d413188d9044e0b3457781a310aa050c3d2807114b624644af88f1176a09dc6b7861d01ed01c601588671b5a01c42b0851880df01bc06088a30222024a060c8a30126004403780c1018b23646c68120818305d426e803d018a16c439e406f802205d42ee867904c60324092806f115a0534449889501a60302037c125019200440ba826300de035e0a088e3124624d40158e4080df05d413184710b4e024c02ec17501ae017446c80d303821eec037830f158219043378bf6824b09f400840c9802205d4131847100c613940788125115a05344498899112a034c290830f193a03240f3412592ce024c008817501e223640158867024a15845e3412589ca11c42e38123149e0d3c2d88b37004903c627284710e06307c2e281251712293c10a8e50819315841b740c1861e226c0a688990a6613245008857108a210c42782d913b6281439380c1186a3072060ca6513aa0534167889b113203042998ae91b5e311c1958bc302d101be037802b0f76211443386a3038238ec1878dbb06b22bec3358a1f0402302c32f8af519c101be46788d1119601bc46d407795d2310a037c5330992280442b88451086289c3198a0515d22fa44b740638552259c025807700c601bc06440d781e21a8a064c0931146078c07f406f80c601dc008867908e201bc06b814d029e051c09a80c902b22804162812881af228c069817511b200ac3dd884510ce1a8c26181c1061e20e457d83570ac2197c100835f19a501be049817500de0174451406f8e0611c44338dad04fa158416083c10db6293c32f820e80c7228c008806301260b2425385a711b200ac4338d6719be01ba04dc51506dd01be01588670f32089c1ec88bf143e1dec69b874480c7228c04981750022035c15287030592052400a80630d46130c46c8b09024e089c01582cd0b921e64433851505820f0461e821b00a2026c0378deb01de293c0bd4149802205d40a48629149e0b04092868709861ea20a4c21d00221c0c6148e3703fe325a06bc7030592369c06b82c1149d048601589e281af1c0c1648da71ca2086c1e040778096259c1548077002205d413180d702062114421884f140a1e9c4ea87270242053444a88931136225c0698d6d0d962cb418784cf1446105c16c8145836a0d5a090c0630125045601e8b1d0e79035e00882b102ea13742fb82c9022a035c26e85b10189035e52780d70d0d0456158873c80ef012c049801100ee05d415488a304c60446031810383421a8a07fc0630d4503c64518063908a017601588d8805b186c5d840079542001c1a388e88023012c4a4801100c6259c4a48093002200b448c84d30d4605d43878d1111462114502852b0d9a070c1a5834709a6276c42189d50bba2d84078892b147a0172016c04b005a259a078c6790c1e307420a849308f20aa2016c949002200b4031c9cd1232024c35188a3108a281407f404d868e24aa016c02d002224644a484d30d46024c269821d009a0aa2016c02d1291013e46780c9068e2342016c01111462364049818d12310046025896700c6004422b88d9005a25246e586c311e2024c451831712bd00b64a4801108ae018c46c817501e200b402740f18d8600b404982a9108627544228a050ace146c36d8d8f11461cc448284d702e1018e4b380630125019e305888480c7252400884570696018c6e586a311b200fc15440639146259c0088457012625240ba802d009e236451e86c3108a210c50289d500bb2d844af88bf14b20444078872e809f013c351402d8776067a008c8a30022372c3518845140a00b402e814112a623ec015882f028a238a02ec0930022372c351884313aa2114502802d005601744788949028a20ba008c8a30126259c0ba802d0206019c008818711b2) (ReplayFast.packedGroup 6 0x373c00080071c96228c0148005108a210c5138a050bb623c448c892b135a01da003c02915a605dc0034011800a23c2003c04b1292259c0028dcf000e228c0498001008627343518a271a4e23c2000c001000a373c01b4007803a00146e7801712ce00440108e190126228c0028dcf1b961a8c4a4879d000d00460028001158a3812002c0050095002e15a864b01610016049800500160d14451805300020042005c02b00161afc4b3400b807a002c49580290aea00b400081f90d8600aa01ec2a9005500b600b806f007a37ea015c8a30016005c46c892b005621143518a01007a0682013c14b0341002e0148ad3002e00a40028dfb1c32002a008c1010021002e153800a804715f418f86de800b001400ecad300510016049894900920abc01688a30a0200141a280170002146c01480270d4621144268a0510262d7c5a08c9f0d9a2d241308637003a1c6c3eb875f00461a8c42287f913b611e4186823d092628741c38400804f0d140134049800a25244518345004e03fa01ece19123100b604988a312920d2c0028967068a009c35188451086213450289d510262d84016803d12320d1c62c852b005222dc31b81710bb6199c310403d800a00041a280378146005a016c0011c0a0d1401386a3108a28145b0884d1026210c4ea80170696004c2768e1902362464295899f02e20b7401489ad0c422e7c0eb85bd006a1144541402980022582013c0170002134c011c0a31231001600286d70a02228c01186bf0126000405f80211292146c2ee8e190756246446c802b15de280c3fa880f10b61fb405e892a80470cd41538b82800b228c4a48093004628f400880050002259c12c8e051b960abc2ee80010696386448c852b021625844958d03113e19ec68b87ad156a20243d9824117aa2b7a011c01112ce096401180211c3225246e5891911b214ac0158bc50fea203c433885b17ea202c68b87ed063a305c3ab838880470284010c0011c09004600080be801f340c6c240058002259c0498e05000a28f46e586a30696066c48c804d129100160008e050696066c05080e100221a8a000c001035e003c002800100520d12007c001035e000400288a3001e014c025400f80020d1413786ed066a1afc10e865d02aa058410e86ed04ea0a141788d8707e5001602588a3000a00040298dcf0e0608740008345192e05ac09380cb0f09001602588a3004217740008053000a373c1a2800f004e008c4b38259123225240498dcb021614ac49589051a06257c192889f07c22ac405986111461008e361802100020d140028dcf00a6003c4a480230549009e4b380930002014c1a28dcf004200141ed800f043a372c1378679004e0ca448c80dd055208bc4078867005a2522013c0210bba00046e7834b000a372c33c89491256246468188d902ba042c44f8ab5004d00b6181851b03a10046422802b009e2352007c34b04b2003c0cc801112ce024c6e5894911b200ac3fa880f10ce202c49589051a06257c5588ab50cd21cfc3aa877307c6300406385ba80230664007821d0c821cb457b85f1163a0ef464c806102b61ebc13581b1010619bc0548010804300040298dcf068a027c0cd8e02800b012c0028001068a09bc06f8dce800b001402540118c822862002c8a300020d146e78a3d01020014008802104de014c01b89490047024c33c851b12ce23640b1891902be1f342b38ae5044e11e413b885500460e2c01640278056219c407843d17aa009a01bc249043a020415684c117061e1422683d5088a1a4452780b5006d008604f80118002373c1a2826f027900166e7834504d602dc02988928003012c049867900021404002805d002205d413180050002228c35f8110800b024c00080110dd61afc02480d30b16228c2808175190e2c5401080c51b4e2a3428a80050246090c0a18094804300042c586eb0d7e321c1a184e902ea098c01e8da50971004600088a30d7605d433c80210126372c35185010bba01fc4a48011125501c628d89148043024c00085010cf201c44a4891909a6008204aca4f16ca0092021c8b11b16010c55040578d46211450280968093012c024800100ae08dc44285a3024e1bb423884ff04fa144c554827306f9015e0248001046e325a024c0930cf20004280804900ae372c04e4057812605d40008501009202542f980a50c52372c02b86a2814b1bb41c740959c3205d203fcdcb129624b428d856308fe1a8c4228a27140a1fe45038b31193e14342068c1c8093012c00080490126000445186bf00fe236448c818d129101fe025807f00e2024a03fc0010093162c5f181d3009101c60ba800111461afc464818880530a1414881270052163a031c3d1075d005613185f28023158c06640018096018c00a80010022024c45189670cf223c416b892b120a06843518aa110ae210c29380f501e60782008c001002a018c00881751146024c131867900e200c64958919099200c2038c1c10042239a018c5211541000600881d312ce00042f9800100c6004404981750cf200c448c8d8d004100c608a85490a9a1eba000c8a3002213940ba8263002a000403180310126246447888850a4211e462b8a3f10aa22fc3e0808114fa00d419d84bd04da2c241e881fd02f207c42b0825d0a1e293c05280368063098c23884a702a22db41e980350062))) (q (q (ReplayFast.packedGroup 6 0x144ca88f0802f008c00b8005005300b444240178002005c002826f067a380c013ccbd0001005e0118005004e005c0a78283019d005e0028023004e09440148cc7002e00ac016c28311e100ae43b8881069a21ea00bc017172100a600083231721009e04980230056009c014402b8002008c002826f197a044a014c96712922464495834d11e1009e0008023020e00040ce8e028047008400c80030001008601080198002024400c4003800617ca010c0211721006e23c84d30ace145c351861300b1005629080708023016c5a088ec800b00040088e01000a166a008cb9100020474002c0050125003e00082a10dd611c427f8b6d00262c6c1fb83951c1a163c3d88e4e800f0cfc00040058002001c0028e010be500160008005000e003c00d80110cf214047008263002a23c445f89191256265c264800c80231bac008801d803e17ca00dc00f000e0014280801b1b96015a00dc001000a14040b980050a02252448c8827012d005e000828b129a2ab4034815702ce2ffc25183b51931005627f84710dd614042c580fb151a00cc06d816c8023000427f84710516023c59b8a790692309401781670b9d003e0008031000f000400286bb1c3e001c00786eb1722380c2388b1b0b1e23644788c39058e218442b8727098617340878359067a2eea007c0011c3e2e4470188d911e22524163885709a6002e0ce8918800f000400b8b90800b024c0008007000a25847008ad2800f259c33c80070016001400883d911b223c445f800f058e08b400a89190a422f3413b8d6f10aa1e94071861d0b3d00560008263120a094c03340118002001c0058005176a003c00a8919015624ac0088322802b0004083801480230194000400792ce000400380050046258456986991c09001e4b380070016008c46c88f1123222fc008895f003a24ac06c89970a66132400d86690cd600b416789ae803b002c47888d9058e001c48c802307b200742d384a7059200ac42a87b91086313c1ac8b7d0d4614540878905098632c2008c00111b2008c45f822d000e246400583d9003a169c33c80050bba183c52e8885002227543cb802b06e2287c04c401191e2236442a87b9189e00a461c82070021008e00e8007001623644788bb512320b1c042892b140214cc2648a23108a210c427802d0f4e2754393802302890076003800b003a238c47d895302ca248c0db8bf2803f380400040078002001c4b3801d8016003e46c88f1176a0aec4a4400b8126259c000803900ea002c0078039003e2364002801d00761a8c013839080772ef44b0401d84120002005c03900160074702400b8002002c179865a80170004002801f0072003c1278e05056a00ec005846b03f22b8c2b086db10d224645138e3c807700040e582d2801f007c1a58dcb0d46003c01f8948801f007c6e586a31086275401c82a5001d008601085f2807300040028031812217cc001802180020a1c1cd401f800200c470281bb0062001470288c91232007c46c803b12922dac434401f800200c47028003000200144648287004203a461381050d46007c42189d5007100c60008005012217cc0188002807708841848beb063614642b388ba803f0004143801f05e637246f98dd680730004143824f054a3674184826700da0bdc03140318002024419140058126259c00289548023105c60e4005800a004446c88f1176a24ac1638b911c0600c448c84c91402288c42b8843109e00b406189d50e4e30841ab403186620002016c30f05b10016049895512ce00c4002801111b222fc016892b1232006c116831b0d4620642fc88430ba200ea018c001000a004401888d9117e24ac2ba8c5d00060682018c001000e00140088dcb0d46210c4ea8d03015d00164aa8001050e0d2c00888d912ce24ac0028919140214cc1a384c908ee21144218949140a275450b8db30052008c5e18039041a02ac36f86dd0cd625842b0895f0e0604ac04585cb19fa047c18040298a6a19f200ec003000100464aa896700020074049803107b2001446c88bf11e2246416380bf1722380c00884e508e200a4290899f006f01ec5b640298b4e23c416384a7059200a442a87b9189e026c1ac40119232252426980108063007400080031c0500a618d822d13aa1e5c014881a805b00040018d8c8057236445f831b045a27543cb80af00531dec50f8a2f0e890076000813f0039008600084e5010e0994068401d81262e440028019011a1a8c4228a0512921e7462740198002005e02f8e0280231a8c4268813108627544228a0513b6213c46c8949123236cc387852b0e86202c5fa8db50e261cbc2f385e90bbe268415184930dba1a745f681e503d204ea002cb91000203f40024007856235a2002cb911c060724000c04b0126001c00086bf11b1000600280190316001c45188bf044a004416b850100022464290824304ee04c462b88610e4e216c3cd8791002e17745dd8183014d006602580930002004400388a30a0200c40038005005237ec5698c871589001e02589670022007400380050316024c45180170bba246445f8d7f044a349c04487910f36289c02a8019154a1a8c05d87b8803b001c002818b0126228c00b801d002222fc6938a270d4638640d0401d8052001c002818b0126228c00b8011117e0224028821f1bf5001e4b38093000a) (ReplayFast.packedGroup 4 0xaa4700800b131e19e460a801b1291002e0008b3705d5001e5c880931c06001c004800108e213fc00983f707320cf407e80031232003c29085ad13b6211470540079c06002400889670002000c0ce8679000e38ac4a488f1117e002c2b382790c1e0102008c0010012000c0ce83db0cf209640468ac5123208bc49587f510ce259c05681ed04aa15d46238c1903d601e2007c00101fa24640178d78801705745428a9e80130aa400240078002000c0054005800a000c0148007000a09bc01340079722000c0028007078e001400180070066000400380170d76003c0e48003002e1404002802d1c3e004442d8a2700e624646808e0906c2376c46540079c06001c00b8009017d001e70180bf01260004009800504de38341408017000e1aec1098dcb0392000c280871f10b61fb448c8bc900a2006400a894880330004099802504ae01ac03e817f193100560008017000e372c28081c9015a005435d80030e3e216c3f6891909260e643fb80130426046401a846707e20f14673892a8007000400c80030042166c00cc0190046000200bc005005600c400b8ad311ea0a0c4444033826e22fc2fc8e22806300047008030805700ac00b859a8063005c05f402b8002005c011c05f1c09005e0118017005500be01b8000805b053c13c81528057)) (q (ReplayFast.packedGroup 3 0x2400685a7000e380400180050016263c70c82af11e224642908d7f117e003c434886710de1e6c50287f90e4e32d46228c350d862214661895f1482078438d87590eca00441ad818504621da2008c11701da039c1ce400f8002001c7008005001622fc0018d7f0012386448c852111e2003423885a7131e0abc2bc8a1f0dba197c361888512be04bc335876113421d6c00788610e4e081c009801110a9004e05c87e7149e2fda008c7c10f2e045c378835b008a06143b4400f8af232d43198b8a801b00040038e0100060014005898f1c3219e4154800f12a6248c023800d17e5003e0038e19123200040028003000e) (ReplayFast.packedGroup 1 0x96000405f801f0b35000600086bf000900060498001003a001a000c9670002))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1819 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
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
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  intro h51 h52 h58 h59 h61 h64 h76 h115 h122 h125
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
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
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3927 u51 51) u115 115)
  have u66 := (R (R Z3928 u51 51) u115 115)
  have u3 := (R (R Z3967 u51 51) u115 115)
  have u67 := (R (R Z3968 u51 51) u115 115)
  have u8 := (R (R Z4003 u51 51) u115 115)
  have u72 := (R (R Z4004 u51 51) u115 115)
  have good : Claims4 f s2438390 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3737,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1163,(R Z1875 u5 5),(R u52 Z2662 52)⟩,⟨⟨(R u76 Z510 76),Z4040,(R u76 Z510 76),(R u76 Z510 76)⟩,Z1390,(R u57 Z2078 57),Z2887⟩,⟨⟨(R u71 Z721 71),Z4105,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1529,(R u76 Z2268 76),Z3309⟩,⟨Z951,Z1639,Z2409,Z3524⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3799,(R u70 Z278 70),(R u70 Z278 70)⟩,(R Z1212 u72 72),(R u70 Z1946 70),(R Z2721 u61 61)⟩,⟨⟨(R u76 Z578 76),Z4056,(R u76 Z578 76),(R u76 Z578 76)⟩,(R u76 Z1415 76),(R (R Z2167 u105 105) u122 122),Z3052⟩,⟨⟨(R u76 Z777 76),Z4121,(R u76 Z777 76),(R u76 Z777 76)⟩,Z1552,Z2335,Z3333⟩,⟨Z1006,Z1704,Z2432,Z3583⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3854,(R u1 Z382 1),(R u1 Z382 1)⟩,Z1281,Z1979,Z2780⟩,⟨⟨(R u6 Z642 6),Z4072,(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1475 u89 89),(R (R Z2222 u105 105) u123 123),(R u125 (R u121 Z3148 121) 125)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4137,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1579,Z2360,Z3386⟩,⟨(R u6 Z1076 6),(R Z1742 u66 66),Z2472,Z3620⟩⟩,⟨⟨⟨(R u76 Z451 76),Z3879,(R u76 Z451 76),(R u76 Z451 76)⟩,(R Z1346 u59 59),(R Z2034 u8 8),Z2808⟩,⟨⟨(R u70 Z679 70),Z4088,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1502,Z2252,(R Z3262 u123 123)⟩,⟨⟨(R Z892 u66 66),(R (R Z4154 u51 51) u115 115),(R Z892 u66 66),(R Z892 u66 66)⟩,Z1616,Z2382,Z3469⟩,⟨(R u7 Z1122 7),(R u52 Z1802 52),(R u52 Z2545 52),Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3756,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1176,(R u6 Z1909 6),(R u52 Z2666 52)⟩,⟨⟨(R Z526 u67 67),Z4044,(R Z526 u67 67),(R Z526 u67 67)⟩,Z1403,Z2086,Z2900⟩,⟨⟨(R u71 Z730 71),Z4109,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1534,Z2283,Z3314⟩,⟨(R u52 Z966 52),(R u1 Z1650 1),Z2413,Z3545⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3816,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u57 Z1225 57),(R u70 Z1951 70),Z2753⟩,⟨⟨Z596,Z4060,Z596,Z596⟩,Z1419,Z2177,(R (R (R Z3100 u116 116) u122 122) u123 123)⟩,⟨⟨(R Z789 u72 72),Z4125,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1561,Z2340,Z3341⟩,⟨Z1019,(R Z1717 u2 2),Z2436,Z3593⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3861,(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1294 u58 58),(R u71 Z1994 71),Z2784⟩,⟨⟨(R u6 Z650 6),Z4076,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1486,Z2226,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z856,(R (R Z4141 u51 51) u115 115),Z856,Z856⟩,Z1586,Z2366,Z3413⟩,⟨(R u70 Z1095 70),Z1751,Z2484,Z3641⟩⟩,⟨⟨⟨(R u76 Z463 76),Z3883,(R u76 Z463 76),(R u76 Z463 76)⟩,(R (R Z1372 u89 89) u123 123),Z2045,Z2820⟩,⟨⟨(R u7 Z691 7),Z4092,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1511,(R u76 Z2256 76),Z3297⟩,⟨⟨Z899,Z4158,Z899,Z899⟩,Z1624,Z2386,Z3486⟩,⟨(R u7 Z1129 7),Z1827,(R u52 Z2554 52),Z3707⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u12 12),Z3760,(R (R (R (R Z163 u2 2) u3 3) u8 8) u12 12),(R (R (R (R Z163 u2 2) u3 3) u8 8) u12 12)⟩,Z1194,(R u6 Z1920 6),Z2701⟩,⟨⟨(R u76 Z564 76),Z4048,(R u76 Z564 76),(R u76 Z564 76)⟩,(R u76 Z1407 76),Z2130,(R Z2908 u116 116)⟩,⟨⟨Z749,Z4113,Z749,Z749⟩,Z1539,(R Z2301 u61 61),Z3319⟩,⟨Z980,(R u1 Z1658 1),Z2418,Z3566⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3829,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u57 Z1232 57),(R u7 Z1965 7),Z2761⟩,⟨⟨Z607,Z4064,Z607,Z607⟩,Z1431,(R Z2193 u59 59),(R (R Z3104 u116 116) u122 122)⟩,⟨⟨(R u1 Z802 1),Z4129,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1565,Z2345,Z3373⟩,⟨(R Z1051 u69 69),Z1724,Z2446,Z3606⟩⟩,⟨⟨⟨Z421,Z3866,Z421,Z421⟩,(R (R Z1318 u89 89) u122 122),Z2011,Z2791⟩,⟨⟨(R u70 Z664 70),Z4080,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1491,Z2234,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z873,Z4145,Z873,Z873⟩,Z1593,Z2371,Z3422⟩,⟨(R u70 Z1102 70),Z1774,(R u57 Z2493 57),Z3651⟩⟩,⟨⟨⟨Z490,Z4032,Z490,Z490⟩,Z1376,Z2054,Z2836⟩,⟨⟨(R u7 Z700 7),(R (R Z4096 u51 51) u115 115),(R u7 Z700 7),(R u7 Z700 7)⟩,Z1518,Z2260,Z3301⟩,⟨⟨(R (R Z924 u3 3) u51 51),Z4162,(R (R Z924 u3 3) u51 51),(R (R Z924 u3 3) u51 51)⟩,Z1629,Z2390,Z3498⟩,⟨(R u71 Z1142 71),(R Z1848 u116 116),(R (R (R Z2589 u113 113) u116 116) u122 122),Z3715⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3769,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1202,Z1926,Z2707⟩,⟨⟨(R u76 Z574 76),Z4052,(R u76 Z574 76),(R u76 Z574 76)⟩,(R u76 Z1411 76),Z2154,(R u57 Z2926 57)⟩,⟨⟨(R u76 Z766 76),(R (R Z4117 u51 51) u115 115),(R u76 Z766 76),(R u76 Z766 76)⟩,Z1544,Z2331,Z3325⟩,⟨(R Z999 u116 116),Z1693,Z2427,Z3574⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3837,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1270,(R u7 Z1973 7),Z2768⟩,⟨⟨Z633,Z4068,Z633,Z633⟩,(R Z1451 u61 61),(R (R Z2217 u105 105) u123 123),(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨(R u1 Z811 1),Z4133,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1570,Z2356,Z3380⟩,⟨(R u6 Z1067 6),Z1731,(R Z2459 u64 64),Z3614⟩⟩,⟨⟨⟨(R (R Z442 u2 2) u12 12),Z3875,(R (R Z442 u2 2) u12 12),(R (R Z442 u2 2) u12 12)⟩,Z1322,Z2023,Z2796⟩,⟨⟨(R u70 Z673 70),(R (R Z4084 u51 51) u115 115),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1496,(R Z2245 u12 12),Z3231⟩,⟨⟨Z882,Z4150,Z882,Z882⟩,(R Z1610 u64 64),Z2377,Z3441⟩,⟨(R u7 Z1113 7),(R (R Z1798 u67 67) u115 115),(R u57 Z2506 57),Z3675⟩⟩,⟨⟨⟨(R u76 Z503 76),Z4036,(R u76 Z503 76),(R u76 Z503 76)⟩,Z1382,(R u57 Z2070 57),Z2859⟩,⟨⟨(R u7 Z706 7),Z4100,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1523,(R u76 Z2264 76),Z3305⟩,⟨⟨Z935,Z4166,Z935,Z935⟩,Z1635,Z2398,Z3517⟩,⟨(R u71 Z1150 71),Z1858,(R u52 Z2658 52),Z3722⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3739,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1164,Z1883,(R u52 Z2663 52)⟩,⟨⟨Z512,Z4041,Z512,Z512⟩,Z1393,(R u57 Z2080 57),Z2888⟩,⟨⟨(R u71 Z723 71),Z4106,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1530,(R u76 Z2269 76),Z3310⟩,⟨Z952,(R u1 Z1644 1),Z2410,Z3531⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3801,(R u70 Z279 70),(R u70 Z279 70)⟩,(R Z1213 u72 72),(R u70 Z1947 70),(R Z2722 u61 61)⟩,⟨⟨(R u76 Z579 76),(R (R Z4057 u51 51) u115 115),(R u76 Z579 76),(R u76 Z579 76)⟩,Z1416,(R (R Z2168 u105 105) u122 122),(R (R (R Z3075 u58 58) u59 59) u64 64)⟩,⟨⟨(R u76 Z778 76),Z4122,(R u76 Z778 76),(R u76 Z778 76)⟩,Z1553,Z2336,Z3335⟩,⟨Z1009,Z1707,Z2433,Z3585⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3858,(R u1 Z383 1),(R u1 Z383 1)⟩,(R Z1291 u58 58),(R u71 Z1988 71),Z2781⟩,⟨⟨(R u6 Z644 6),Z4073,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1481,Z2223,(R u125 (R u121 Z3149 121) 125)⟩,⟨⟨Z845,Z4138,Z845,Z845⟩,Z1581,Z2362,Z3388⟩,⟨(R u6 Z1077 6),(R Z1744 u66 66),Z2476,Z3632⟩⟩,⟨⟨⟨Z454,Z3880,Z454,Z454⟩,Z1365,Z2038,Z2810⟩,⟨⟨Z682,Z4089,Z682,Z682⟩,Z1508,(R u76 Z2253 76),Z3291⟩,⟨⟨(R Z894 u66 66),(R (R Z4155 u51 51) u115 115),(R Z894 u66 66),(R Z894 u66 66)⟩,Z1619,Z2383,Z3470⟩,⟨(R u7 Z1124 7),(R u52 Z1805 52),Z2547,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3757,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1181,(R u6 Z1912 6),(R u52 Z2667 52)⟩,⟨⟨(R u76 Z554 76),Z4045,(R u76 Z554 76),(R u76 Z554 76)⟩,(R u76 Z1404 76),Z2117,Z2901⟩,⟨⟨(R u71 Z732 71),Z4110,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1535,Z2289,Z3315⟩,⟨(R u52 Z969 52),(R u1 Z1653 1),Z2414,Z3547⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3817,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u57 Z1226 57),Z1952,Z2755⟩,⟨⟨Z599,Z4061,Z599,Z599⟩,(R u76 Z1420 76),Z2183,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z792,(R (R Z4126 u51 51) u115 115),Z792,Z792⟩,Z1562,Z2341,Z3353⟩,⟨Z1022,Z1720,Z2439,Z3595⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3862,(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1295 u58 58),(R u71 Z2002 71),Z2785⟩,⟨⟨(R u6 Z651 6),Z4077,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1487,Z2228,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z860,Z4142,Z860,Z860⟩,Z1587,Z2367,Z3415⟩,⟨(R u70 Z1097 70),(R (R Z1769 u3 3) u51 51),Z2485,Z3642⟩⟩,⟨⟨⟨Z466,Z3884,Z466,Z466⟩,(R Z1373 u123 123),Z2048,Z2821⟩,⟨⟨(R u7 Z694 7),Z4093,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1512,Z2257,Z3298⟩,⟨⟨Z900,Z4159,Z900,Z900⟩,Z1626,Z2387,Z3488⟩,⟨(R u7 Z1130 7),Z1830,(R Z2566 u58 58),Z3708⟩⟩⟩,⟨⟨⟨⟨(R u76 Z187 76),Z3762,(R u76 Z187 76),(R u76 Z187 76)⟩,Z1196,(R u6 Z1923 6),Z2703⟩,⟨⟨(R u76 Z565 76),Z4049,(R u76 Z565 76),(R u76 Z565 76)⟩,Z1408,(R Z2138 u58 58),Z2909⟩,⟨⟨Z755,Z4114,Z755,Z755⟩,Z1540,(R Z2302 u61 61),Z3320⟩,⟨Z988,(R u1 Z1659 1),Z2419,Z3568⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3830,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u57 Z1234 57),(R u7 Z1967 7),Z2762⟩,⟨⟨Z612,Z4065,Z612,Z612⟩,Z1434,(R Z2194 u59 59),(R u125 (R u121 Z3132 121) 125)⟩,⟨⟨(R u1 Z804 1),Z4130,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1566,Z2346,Z3375⟩,⟨Z1057,Z1725,Z2448,Z3610⟩⟩,⟨⟨⟨Z427,Z3868,Z427,Z427⟩,(R (R Z1319 u89 89) u122 122),Z2013,Z2792⟩,⟨⟨(R u70 Z667 70),Z4081,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1492,Z2235,(R u125 Z3192 125)⟩,⟨⟨Z875,Z4146,Z875,Z875⟩,Z1599,Z2372,Z3424⟩,⟨(R u70 Z1103 70),Z1777,(R u57 Z2496 57),Z3661⟩⟩,⟨⟨⟨Z493,Z4033,Z493,Z493⟩,Z1377,(R Z2059 u72 72),Z2840⟩,⟨⟨(R u7 Z701 7),Z4097,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1519,Z2261,Z3302⟩,⟨⟨Z925,Z4163,Z925,Z925⟩,Z1630,Z2392,Z3501⟩,⟨(R u71 Z1144 71),(R Z1849 u116 116),(R (R (R Z2591 u113 113) u116 116) u122 122),Z3716⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z3773,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1204,(R u70 Z1935 70),Z2712⟩,⟨⟨(R u76 Z575 76),Z4053,(R u76 Z575 76),(R u76 Z575 76)⟩,Z1412,Z2161,(R u57 Z2927 57)⟩,⟨⟨(R u76 Z771 76),Z4118,(R u76 Z771 76),(R u76 Z771 76)⟩,Z1547,Z2332,Z3327⟩,⟨(R Z1001 u116 116),Z1695,Z2429,Z3575⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3839,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1272,(R u7 Z1974 7),Z2770⟩,⟨⟨(R u6 Z635 6),Z4069,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1452 u61 61),(R (R Z2219 u105 105) u123 123),(R u125 (R u121 Z3142 121) 125)⟩,⟨⟨Z814,(R (R Z4134 u51 51) u115 115),Z814,Z814⟩,Z1571,Z2357,Z3382⟩,⟨(R u6 Z1069 6),Z1733,(R Z2460 u64 64),Z3615⟩⟩,⟨⟨⟨(R (R Z443 u2 2) u12 12),Z3876,(R (R Z443 u2 2) u12 12),(R (R Z443 u2 2) u12 12)⟩,Z1334,Z2025,Z2797⟩,⟨⟨(R u70 Z674 70),Z4085,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1497,(R Z2248 u12 12),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z884,Z4151,Z884,Z884⟩,(R Z1612 u64 64),Z2378,Z3443⟩,⟨(R u7 Z1116 7),Z1799,(R Z2511 u51 51),Z3684⟩⟩,⟨⟨⟨(R u76 Z504 76),Z4037,(R u76 Z504 76),(R u76 Z504 76)⟩,Z1384,(R u57 Z2072 57),(R u52 Z2860 52)⟩,⟨⟨(R u71 Z714 71),Z4101,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1525,(R u76 Z2265 76),Z3306⟩,⟨⟨(R (R Z947 u67 67) u115 115),Z4167,(R (R Z947 u67 67) u115 115),(R (R Z947 u67 67) u115 115)⟩,Z1636,Z2399,Z3519⟩,⟨(R u71 Z1153 71),Z1860,(R u52 Z2659 52),Z3725⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3746,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1168,Z1886,(R u52 Z2664 52)⟩,⟨⟨Z516,(R (R Z4042 u51 51) u115 115),Z516,Z516⟩,(R Z1400 u12 12),(R u57 Z2081 57),Z2889⟩,⟨⟨(R u71 Z727 71),(R (R Z4107 u51 51) u115 115),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1531,Z2276,Z3311⟩,⟨(R u52 Z958 52),(R u1 Z1647 1),Z2411,Z3534⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3803,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u57 Z1220 57),(R u70 Z1949 70),(R Z2726 u61 61)⟩,⟨⟨Z580,Z4058,Z580,Z580⟩,(R u76 Z1417 76),(R Z2169 u122 122),Z3097⟩,⟨⟨Z781,Z4123,Z781,Z781⟩,Z1555,Z2337,Z3337⟩,⟨Z1013,Z1710,Z2434,Z3589⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3859,(R u1 Z385 1),(R u1 Z385 1)⟩,(R Z1292 u58 58),(R u71 Z1991 71),Z2782⟩,⟨⟨(R u6 Z647 6),Z4074,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1482,Z2224,(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨Z847,Z4139,Z847,Z847⟩,Z1584,Z2363,Z3390⟩,⟨Z1079,Z1746,Z2482,Z3633⟩⟩,⟨⟨⟨(R u76 Z459 76),Z3881,(R u76 Z459 76),(R u76 Z459 76)⟩,(R (R Z1370 u89 89) u123 123),Z2042,Z2814⟩,⟨⟨Z686,Z4090,Z686,Z686⟩,Z1509,Z2254,Z3295⟩,⟨⟨(R Z896 u66 66),(R (R Z4156 u51 51) u115 115),(R Z896 u66 66),(R Z896 u66 66)⟩,Z1621,Z2384,Z3472⟩,⟨(R u7 Z1126 7),(R u52 Z1811 52),Z2548,Z3701⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3758,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1186 u8 8),(R u6 Z1915 6),(R u52 (R Z2668 u51 51) 52)⟩,⟨⟨(R u76 Z557 76),Z4046,(R u76 Z557 76),(R u76 Z557 76)⟩,Z1405,Z2121,(R Z2906 u116 116)⟩,⟨⟨Z735,Z4111,Z735,Z735⟩,Z1537,(R Z2297 u61 61),Z3317⟩,⟨Z972,(R u1 Z1655 1),Z2415,Z3563⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3823,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u57 Z1229 57),Z1958,Z2758⟩,⟨⟨(R Z601 u5 5),Z4062,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u76 Z1421 76),(R Z2191 u59 59),(R (R (R Z3102 u116 116) u122 122) u123 123)⟩,⟨⟨(R u1 Z795 1),Z4127,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1563,Z2342,Z3357⟩,⟨(R Z1027 u5 5),Z1721,Z2440,Z3596⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3863,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1312,(R u71 Z2003 71),Z2786⟩,⟨⟨(R u6 Z653 6),Z4078,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1488,Z2229,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z863,Z4143,Z863,Z863⟩,Z1588,Z2368,Z3417⟩,⟨(R u70 Z1099 70),(R (R Z1770 u3 3) u51 51),Z2486,Z3644⟩⟩,⟨⟨⟨(R Z472 u66 66),Z3885,(R Z472 u66 66),(R Z472 u66 66)⟩,(R (R Z1374 u89 89) u123 123),Z2049,(R Z2829 u51 51)⟩,⟨⟨(R u7 Z695 7),Z4094,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1513,(R u76 Z2258 76),Z3299⟩,⟨⟨Z903,Z4160,Z903,Z903⟩,Z1627,Z2388,Z3491⟩,⟨Z1132,Z1836,Z2586,Z3710⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3763,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,Z1198,(R u6 Z1924 6),Z2704⟩,⟨⟨(R u76 Z566 76),Z4050,(R u76 Z566 76),(R u76 Z566 76)⟩,(R u76 Z1409 76),(R Z2140 u58 58),(R Z2910 u116 116)⟩,⟨⟨(R (R Z760 u8 8) u12 12),Z4115,(R (R Z760 u8 8) u12 12),(R (R Z760 u8 8) u12 12)⟩,Z1541,Z2329,Z3321⟩,⟨Z989,(R u65 Z1670 65),Z2421,Z3570⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3833,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u57 Z1235 57),(R u7 Z1968 7),Z2764⟩,⟨⟨Z613,Z4066,Z613,Z613⟩,Z1440,(R Z2195 u59 59),(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨(R u1 Z806 1),Z4131,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1567,Z2348,Z3376⟩,⟨(R u6 Z1060 6),Z1727,(R Z2456 u64 64),Z3611⟩⟩,⟨⟨⟨Z431,Z3873,Z431,Z431⟩,(R (R Z1320 u89 89) u122 122),Z2019,Z2793⟩,⟨⟨(R u70 Z668 70),Z4082,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1493,Z2237,(R Z3210 u122 122)⟩,⟨⟨Z878,(R (R Z4147 u51 51) u115 115),Z878,Z878⟩,Z1601,Z2374,Z3425⟩,⟨Z1105,Z1783,(R u57 Z2497 57),Z3666⟩⟩,⟨⟨⟨(R (R Z495 u3 3) u12 12),Z4034,(R (R Z495 u3 3) u12 12),(R (R Z495 u3 3) u12 12)⟩,Z1379,(R Z2060 u72 72),Z2841⟩,⟨⟨(R u7 Z703 7),Z4098,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1520,(R u76 Z2262 76),Z3303⟩,⟨⟨Z926,Z4164,Z926,Z926⟩,Z1633,Z2394,Z3506⟩,⟨(R u71 Z1146 71),(R Z1850 u116 116),(R (R Z2592 u113 113) u122 122),Z3718⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3774,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,Z1207,(R u70 Z1941 70),Z2713⟩,⟨⟨(R u76 Z576 76),Z4054,(R u76 Z576 76),(R u76 Z576 76)⟩,(R u76 Z1413 76),(R (R Z2164 u105 105) u122 122),(R u57 Z2928 57)⟩,⟨⟨(R u76 Z772 76),Z4119,(R u76 Z772 76),(R u76 Z772 76)⟩,Z1549,Z2333,Z3328⟩,⟨(R Z1002 u116 116),Z1698,Z2430,Z3581⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3840,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1275,(R u7 Z1977 7),Z2771⟩,⟨⟨(R u6 Z638 6),Z4070,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1453 u61 61),(R (R Z2220 u105 105) u123 123),(R u125 (R u121 Z3143 121) 125)⟩,⟨⟨(R u65 Z821 65),Z4135,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1573,Z2358,Z3384⟩,⟨(R u6 Z1071 6),Z1736,(R Z2461 u64 64),Z3616⟩⟩,⟨⟨⟨(R u76 Z448 76),Z3877,(R u76 Z448 76),(R u76 Z448 76)⟩,(R Z1344 u59 59),Z2028,Z2804⟩,⟨⟨(R u70 Z676 70),Z4086,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1499,Z2250,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z886,Z4152,Z886,Z886⟩,(R Z1613 u64 64),Z2379,Z3445⟩,⟨(R u7 Z1118 7),Z1800,Z2541,Z3686⟩⟩,⟨⟨⟨(R u76 Z506 76),Z4038,(R u76 Z506 76),(R u76 Z506 76)⟩,Z1386,(R u57 Z2074 57),(R u52 Z2865 52)⟩,⟨⟨(R u71 Z717 71),Z4102,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1526,Z2266,Z3307⟩,⟨(R (R Z949 u67 67) u115 115),Z1637,Z2401,Z3521⟩,⟨(R u71 Z1155 71),Z1866,(R u52 Z2660 52),Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3749,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z1174,Z1905,(R u52 Z2665 52)⟩,⟨⟨Z519,Z4043,Z519,Z519⟩,Z1402,(R u57 Z2083 57),Z2899⟩,⟨⟨(R u71 Z729 71),Z4108,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1532,Z2280,Z3313⟩,⟨(R u52 Z964 52),(R u1 Z1649 1),Z2412,Z3539⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3806,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u57 Z1223 57),(R u70 Z1950 70),(R Z2749 u113 113)⟩,⟨⟨Z590,Z4059,Z590,Z590⟩,(R u76 Z1418 76),Z2170,(R (R (R Z3099 u116 116) u122 122) u123 123)⟩,⟨⟨(R u76 Z784 76),Z4124,(R u76 Z784 76),(R u76 Z784 76)⟩,Z1559,Z2339,Z3339⟩,⟨Z1015,(R Z1716 u2 2),Z2435,Z3591⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3860,(R u1 Z386 1),(R u1 Z386 1)⟩,(R Z1293 u58 58),(R u71 Z1993 71),Z2783⟩,⟨⟨(R u6 Z648 6),Z4075,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1485,Z2225,Z3158⟩,⟨⟨Z854,Z4140,Z854,Z854⟩,Z1585,Z2365,Z3412⟩,⟨(R u70 Z1091 70),Z1748,Z2483,Z3635⟩⟩,⟨⟨⟨(R u76 Z460 76),Z3882,(R u76 Z460 76),(R u76 Z460 76)⟩,(R (R Z1371 u89 89) u123 123),Z2043,Z2815⟩,⟨⟨(R u7 Z688 7),Z4091,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1510,Z2255,Z3296⟩,⟨⟨Z898,(R (R Z4157 u51 51) u115 115),Z898,Z898⟩,Z1623,Z2385,Z3473⟩,⟨(R u7 Z1127 7),(R u52 Z1819 52),(R u52 Z2553 52),Z3703⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3759,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R Z1187 u8 8),(R u6 Z1918 6),Z2700⟩,⟨⟨(R u76 Z560 76),Z4047,(R u76 Z560 76),(R u76 Z560 76)⟩,Z1406,Z2124,(R Z2907 u116 116)⟩,⟨⟨Z739,Z4112,Z739,Z739⟩,Z1538,(R Z2299 u61 61),Z3318⟩,⟨Z978,(R u1 Z1656 1),Z2416,Z3564⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3824,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u57 Z1231 57),(R u7 Z1962 7),Z2760⟩,⟨⟨(R Z602 u5 5),Z4063,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1428,Z2192,(R (R Z3103 u116 116) u123 123)⟩,⟨⟨(R u1 Z798 1),Z4128,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1564,Z2343,Z3372⟩,⟨Z1035,Z1722,Z2442,Z3602⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z3864,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R (R Z1317 u89 89) u122 122),(R u71 Z2004 71),Z2790⟩,⟨⟨(R u70 Z661 70),Z4079,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1490,Z2231,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R Z868 u2 2),Z4144,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1590,Z2369,Z3420⟩,⟨(R u70 Z1100 70),Z1773,Z2487,Z3645⟩⟩,⟨⟨⟨Z474,Z3886,Z474,Z474⟩,Z1375,Z2051,Z2835⟩,⟨⟨(R u7 Z697 7),Z4095,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1514,(R u76 Z2259 76),Z3300⟩,⟨⟨(R (R Z921 u3 3) u51 51),Z4161,(R (R Z921 u3 3) u51 51),(R (R Z921 u3 3) u51 51)⟩,Z1628,Z2389,Z3495⟩,⟨(R u71 Z1139 71),(R Z1846 u116 116),(R (R (R Z2588 u113 113) u116 116) u122 122),Z3713⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3767,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1200,(R u6 Z1925 6),Z2706⟩,⟨⟨(R u76 Z570 76),Z4051,(R u76 Z570 76),(R u76 Z570 76)⟩,Z1410,(R Z2142 u58 58),(R Z2911 u116 116)⟩,⟨⟨(R (R Z761 u8 8) u12 12),Z4116,(R (R Z761 u8 8) u12 12),(R (R Z761 u8 8) u12 12)⟩,Z1543,Z2330,Z3323⟩,⟨Z998,(R (R Z1687 u105 105) u113 113),Z2425,Z3572⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3835,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1269,(R u7 Z1971 7),Z2767⟩,⟨⟨(R Z628 u69 69),Z4067,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1450 u61 61),(R Z2196 u59 59),(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨(R u1 Z808 1),Z4132,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1569,Z2351,Z3378⟩,⟨(R u6 Z1063 6),Z1730,(R Z2458 u64 64),Z3613⟩⟩,⟨⟨⟨Z440,Z3874,Z440,Z440⟩,(R Z1321 u122 122),Z2022,Z2794⟩,⟨⟨(R u70 Z670 70),Z4083,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1494,Z2240,Z3211⟩,⟨⟨Z880,Z4148,Z880,Z880⟩,(R Z1609 u64 64),Z2376,Z3427⟩,⟨Z1110,(R (R Z1795 u67 67) u115 115),(R u57 Z2505 57),Z3670⟩⟩,⟨⟨⟨(R (R Z496 u3 3) u12 12),Z4035,(R (R Z496 u3 3) u12 12),(R (R Z496 u3 3) u12 12)⟩,Z1380,(R u57 Z2067 57),(R Z2858 u115 115)⟩,⟨⟨(R u7 Z704 7),Z4099,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1522,Z2263,Z3304⟩,⟨⟨Z929,Z4165,Z929,Z929⟩,Z1634,Z2396,Z3512⟩,⟨(R u71 Z1148 71),(R Z1851 u116 116),(R (R Z2593 u116 116) u122 122),Z3719⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3778,(R u70 Z277 70),(R u70 Z277 70)⟩,(R Z1210 u72 72),(R u70 Z1944 70),Z2719⟩,⟨⟨(R u76 Z577 76),Z4055,(R u76 Z577 76),(R u76 Z577 76)⟩,Z1414,(R (R Z2166 u105 105) u122 122),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z775,Z4120,Z775,Z775⟩,Z1550,Z2334,Z3331⟩,⟨(R Z1003 u116 116),Z1701,Z2431,Z3582⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3841,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1277,(R u7 Z1978 7),Z2776⟩,⟨⟨(R u6 Z641 6),(R (R Z4071 u51 51) u115 115),(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1454 u61 61),(R Z2221 u123 123),(R u125 (R u121 Z3144 121) 125)⟩,⟨⟨(R u65 Z824 65),Z4136,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1578,Z2359,Z3385⟩,⟨(R u6 Z1073 6),(R Z1741 u66 66),Z2469,Z3619⟩⟩,⟨⟨⟨(R u76 Z450 76),Z3878,(R u76 Z450 76),(R u76 Z450 76)⟩,(R Z1345 u59 59),(R Z2033 u8 8),Z2806⟩,⟨⟨(R u70 Z677 70),Z4087,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1500,Z2251,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z889,(R (R Z4153 u51 51) u115 115),Z889,Z889⟩,Z1615,Z2380,Z3446⟩,⟨(R u7 Z1120 7),Z1801,(R u52 Z2542 52),Z3689⟩⟩,⟨⟨⟨(R u76 Z507 76),Z4039,(R u76 Z507 76),(R u76 Z507 76)⟩,Z1388,(R u57 Z2076 57),(R Z2883 u64 64)⟩,⟨⟨(R u71 Z720 71),Z4103,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1528,(R u76 Z2267 76),Z3308⟩,⟨(R (R Z950 u67 67) u115 115),Z1638,Z2404,Z3522⟩,⟨(R u71 Z1156 71),Z1869,(R u52 Z2661 52),Z3735⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438390 ok2438390)
