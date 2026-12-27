import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2458786 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 131407411765419) (lf 155653) (lf 155653)) (node (lf 3422871587) (lf 16912523388) (lf 3422871587) (lf 3422871587)) (lf 279256166205636634) (lf 1712209)) (node (node (lf 647185) (lf 9372022478413690945710) (lf 647185) (lf 647185)) (node (lf 128104447402149) (lf 15436226662) (lf 128104447402149) (lf 128104447402149)) (lf 69823216705583) (lf 1117012018962432152)) (node (node (lf 84022336846697872777953286) (lf 8389402689) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3154468903) (lf 128655075131446) (lf 3154468903) (lf 3154468903)) (lf 55530505183301) (lf 140202833862871)) (node (node (lf 1946378261) (lf 3227975) (lf 1946378261) (lf 1946378261)) (node (lf 252231819058266134) (lf 16107995236) (lf 252231819058266134) (lf 252231819058266134)) (lf 8560262138234951729288) (lf 1892455))) (node (node (node (lf 73733) (lf 132507057873125) (lf 73733) (lf 73733)) (node (lf 88253503491431971867082756) (lf 12483354682) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 33539064504365) (lf 8855446076609906933904)) (node (node (lf 1187857) (lf 1085497268139327664) (lf 1187857) (lf 1187857)) (node (lf 8560118009301034123400) (lf 109961363914776) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 140200551866551) (lf 120960977551514)) (node (node (lf 7896026205551422750854) (lf 3195149) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1450033) (lf 139650460008506) (lf 1450033) (lf 1450033)) (lf 47834058006599) (lf 53332690051153)) (node (node (lf 14832607389) (lf 3309933) (lf 14832607389) (lf 14832607389)) (node (lf 66524279136309) (lf 138555109113976) (lf 66524279136309) (lf 66524279136309)) (lf 120410416439491) (lf 1908841))) (node (node (node (lf 1630343) (lf 9298226494919463764140) (lf 1630343) (lf 1630343)) (node (lf 30239321546787) (lf 15704580202) (lf 30239321546787) (lf 30239321546787)) (lf 106115557187741) (lf 5503483924)) (node (node (lf 5570256915) (lf 16711884985) (lf 5570256915) (lf 5570256915)) (node (lf 129204361715875) (lf 117659019165736) (lf 129204361715875) (lf 129204361715875)) (lf 106115691389089) (lf 123709890977997)) (node (node (lf 119307817394325) (lf 3244315) (lf 119307817394325) (lf 119307817394325)) (node (lf 8855301943827497287824) (lf 126457259802696) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 127008023044291) (lf 1013431976714698912)) (node (node (lf 12819095707) (lf 1187973) (lf 12819095707) (lf 12819095707)) (lf 94300641436780481776779288) (lf 7315628109) (lf 132506789404873))) (node (node (node (lf 368669) (lf 132507192058063) (lf 368669) (lf 368669)) (node (lf 127005875364007) (lf 12215001142) (lf 127005875364007) (lf 127005875364007)) (lf 9298023808194401697948) (lf 118761685827734)) (node (node (lf 99516071190675) (lf 69826371108926) (lf 99516071190675) (lf 99516071190675)) (node (lf 3984766962290204688420) (lf 123157382692916) (lf 3984766962290204688420) (lf 3984766962290204688420)) (lf 6644342851) (lf 69825498701903)) (node (node (lf 50031738707987) (lf 3211569) (lf 50031738707987) (lf 50031738707987)) (node (lf 270246767524986916) (lf 125358956118106) (lf 270246767524986916) (lf 270246767524986916)) (lf 110514274869385) (lf 55531981545509)) (node (node (lf 123705863954585) (lf 14362386518) (lf 123705863954585) (lf 123705863954585)) (lf 106115288604825) (lf 5302214727) (lf 8855486620552901755048)))) (node (node (node (node (lf 9518817198302440767492) (lf 129758144315562) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11476967587) (lf 1187847) (lf 11476967587) (lf 11476967587)) (lf 105016045559963) (lf 12396644407632502292496)) (node (node (lf 647199) (lf 132507192074449) (lf 647199) (lf 647199)) (node (lf 128105521160359) (lf 1966225) (lf 128105521160359) (lf 128105521160359)) (lf 96114251527134608856825886) (lf 423388948615282762)) (node (node (lf 100615582834835) (lf 3195139) (lf 100615582834835) (lf 100615582834835)) (node (lf 7449600047) (lf 139650191573046) (lf 7449600047) (lf 7449600047)) (lf 112713432342723) (lf 122610245099727)) (node (node (lf 4093878293) (lf 3195211) (lf 4093878293) (lf 4093878293)) (node (lf 105015777091735) (lf 128658296356966) (lf 105015777091735) (lf 105015777091735)) (lf 58829979623499) (lf 468430992672604198))) (node (node (node (lf 1122437) (lf 139104127639781) (lf 1122437) (lf 1122437)) (node (lf 125905424130211) (lf 13422878792) (lf 125905424130211) (lf 125905424130211)) (lf 68723570860061) (lf 679955)) (node (node (lf 663569) (lf 6577340466) (lf 663569) (lf 663569)) (node (lf 58827831877675) (lf 125354526933016) (lf 58827831877675) (lf 58827831877675)) (lf 140200551833759) (lf 68725987057755)) (node (node (lf 252215324504653832) (lf 3326221) (lf 252215324504653832) (lf 252215324504653832)) (node (lf 106114751783085) (lf 123158187999296) (lf 106114751783085) (lf 106114751783085)) (lf 56630687948871) (lf 123710025212113)) (node (node (lf 2080595991) (lf 3309935) (lf 2080595991) (lf 2080595991)) (lf 31339772715033) (lf 981897982156300482) (lf 66527500755017))) (node (node (node (lf 79791760533807327459983364) (lf 61030076833871) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 56628540153895) (lf 16644104312) (lf 56628540153895) (lf 56628540153895)) (lf 139100906021045) (lf 47834326425623)) (node (node (lf 10403111059) (lf 8389500989) (lf 10403111059) (lf 10403111059)) (node (lf 1053937981860438178) (lf 126455112319016) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 106115557105825) (lf 139103053766813)) (node (node (lf 101715631349897) (lf 3244321) (lf 101715631349897) (lf 101715631349897)) (node (lf 3557187603) (lf 138551887888456) (lf 3557187603) (lf 3557187603)) (lf 8486466157489772093574) (lf 7181475939)) (node (node (lf 14966841503) (lf 11275378728) (lf 14966841503) (lf 14966841503)) (lf 136901614297269) (lf 15906480331) (lf 128108608430249))) (node (node (node (lf 1286289) (lf 140203773485287) (lf 1286289) (lf 1286289)) (node (lf 8486322024707295297670) (lf 12886089792) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 35738356244535) (lf 136904298930391)) (node (node (lf 810733704834072708) (lf 17114579134) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 15906218155) (lf 16107601972) (lf 15906218155) (lf 15906218155)) (lf 3615931174303144902723) (lf 52232909938719)) (node (node (lf 102815008792731) (lf 3195187) (lf 102815008792731) (lf 102815008792731)) (node (lf 270246767524872212) (lf 136354072559706) (lf 270246767524872212) (lf 270246767524872212)) (lf 128107668906183) (lf 486445941139456036)) (node (node (lf 123708011454621) (lf 15033475168) (lf 123708011454621) (lf 123708011454621)) (lf 7084382990303170461848) (lf 7449862223) (lf 61030211084363)))) (node (node (node (node (lf 1204359) (lf 59930565189709) (lf 1204359) (lf 1204359)) (node (lf 29139809902627) (lf 10201653272) (lf 29139809902627) (lf 29139809902627)) (lf 104466222637210) (lf 132506252353743)) (node (node (lf 1695889) (lf 132507057856689) (lf 1695889) (lf 1695889)) (node (lf 128105521160357) (lf 16912621692) (lf 128105521160357) (lf 128105521160357)) (lf 140200686117051) (lf 423388398255423514)) (node (node (lf 118209782161559) (lf 3285391) (lf 118209782161559) (lf 118209782161559)) (node (lf 16040468655) (lf 119859250413626) (lf 16040468655) (lf 16040468655)) (lf 918844288368394372) (lf 140202699612319)) (node (node (lf 10537361557) (lf 3211601) (lf 10537361557) (lf 10537361557)) (node (lf 104465954168982) (lf 139653412798566) (lf 104465954168982) (lf 104465954168982)) (lf 12175328513094859710530) (lf 128108608413863))) (node (node (node (lf 1105927) (lf 139104127639725) (lf 1105927) (lf 1105927)) (node (lf 125905692598437) (lf 14630838362) (lf 125905692598437) (lf 125905692598437)) (lf 68723839311917) (lf 6107586627)) (node (node (lf 1712273) (lf 2072805) (lf 1712273) (lf 1712273)) (node (lf 10994520702001000833058) (lf 136349643374616) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 9371806279240076607646) (lf 68725718605901)) (node (node (lf 84122774184073) (lf 3260687) (lf 84122774184073) (lf 84122774184073)) (node (lf 132504104607919) (lf 16107700288) (lf 132504104607919) (lf 132504104607919)) (lf 113812943986883) (lf 123710025113761)) (node (node (lf 6375596055) (lf 3219847) (lf 6375596055) (lf 6375596055)) (lf 35737953542169) (lf 1679437) (lf 66527500738601))) (node (node (node (lf 7379382255801213173892) (lf 69826438291535) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 100616656707747) (lf 17046757502) (lf 100616656707747) (lf 100616656707747)) (lf 106115557138589) (lf 51682885550102)) (node (node (lf 1677893651) (lf 16980484285) (lf 1677893651) (lf 1677893651)) (node (lf 3020251173) (lf 138549740404776) (lf 3020251173) (lf 3020251173)) (lf 869299194305118368) (lf 1135028616763637916)) (node (node (lf 7969822190145161576596) (lf 3227941) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 3959840803) (lf 125358687682646) (lf 3959840803) (lf 3959840803)) (lf 468418346611163204) (lf 6913024067)) (node (node (lf 53328528793625) (lf 12214902838) (lf 53328528793625) (lf 53328528793625)) (lf 101717107875993) (lf 14832738501) (lf 136904835899561))) (node (node (node (lf 1417349) (lf 140203773485231) (lf 1417349) (lf 1417349)) (node (lf 2066251531580122365960) (lf 14362484822) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 35738356211759) (lf 136903762043033)) (node (node (lf 30238247673875) (lf 8523849849) (lf 30238247673875) (lf 30238247673875)) (node (lf 12684992677) (lf 102266795671606) (lf 12684992677) (lf 12684992677)) (lf 111063963566275) (lf 69825364418591)) (node (node (lf 120409073885339) (lf 3277117) (lf 120409073885339) (lf 120409073885339)) (node (lf 12685058197) (lf 126458870415456) (lf 12685058197) (lf 12685058197)) (lf 114912455598217) (lf 15906709733)) (node (node (lf 8265006124671624773776) (lf 15436128358) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 9150449853405299277976) (lf 16040730831) (lf 59930564976683)))) (node (node (node (node (lf 1597587) (lf 68726792429645) (lf 1597587) (lf 1597587)) (node (lf 29140078370853) (lf 12080701492) (lf 29140078370853) (lf 29140078370853)) (lf 1548349) (lf 132506252353737)) (node (node (lf 1433759) (lf 1085498367919587504) (lf 1433759) (lf 1433759)) (node (lf 6789194545579406164104) (lf 98966247473176) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 140200686117039) (lf 122610245001371)) (node (node (lf 118209782210711) (lf 3178761) (lf 118209782210711) (lf 118209782210711)) (node (lf 12819226791) (lf 128655343566906) (lf 12819226791) (lf 12819226791)) (lf 1026932878649892996) (lf 9371954918371161129118)) (node (node (lf 12684894365) (lf 3318163) (lf 12684894365) (lf 12684894365)) (node (lf 1515577) (lf 139653681234026) (lf 1515577) (lf 1515577)) (lf 129206509478091) (lf 1071984270166769830))) (node (node (node (lf 581639) (lf 139104396091597) (lf 581639) (lf 581639)) (node (lf 8412526037914533249156) (lf 15301927012) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 95507501207548606221221916) (lf 5570600981)) (node (node (lf 3422724115) (lf 2039929) (lf 3422724115) (lf 3422724115)) (node (lf 102815948431523) (lf 100066832859176) (lf 102815948431523) (lf 102815948431523)) (lf 106115691421881) (lf 6510321693)) (node (node (lf 119307817394327) (lf 3277077) (lf 119307817394327) (lf 119307817394327)) (node (lf 132504104607913) (lf 117661166649416) (lf 132504104607913) (lf 132504104607913)) (lf 127007486189767) (lf 123709622460577)) (node (node (lf 10805829783) (lf 1106053) (lf 10805829783) (lf 10805829783)) (lf 66524279119897) (lf 6241787981) (lf 136904835916005))) (node (node (node (lf 630801) (lf 140203907735787) (lf 630801) (lf 630801)) (node (lf 127005875314855) (lf 11275477032) (lf 127005875314855) (lf 127005875314855)) (lf 139100905971885) (lf 119311441649815)) (node (node (lf 3556974613) (lf 8523735135) (lf 3556974613) (lf 3556974613)) (node (lf 7315267629) (lf 105565196386356) (lf 7315267629) (lf 7315267629)) (lf 1597507) (lf 69825498701915)) (node (node (lf 1269787) (lf 3244331) (lf 1269787) (lf 1269787)) (node (lf 31339638579237) (lf 136353804124246) (lf 31339638579237) (lf 31339638579237)) (lf 468418346611146760) (lf 1876069)) (node (node (lf 87046200935750735069642768) (lf 12885991488) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 106115288703129) (lf 1695823) (lf 132506789159081))) (node (node (node (lf 1679533) (lf 9372026984762366017710) (lf 1679533) (lf 1679533)) (node (lf 3837174995301750325256) (lf 15033573472) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 69823350956063) (lf 136903761928345)) (node (node (lf 47832447000599) (lf 8523817025) (lf 47832447000599) (lf 47832447000599)) (node (lf 1433647) (lf 119858981978166) (lf 1433647) (lf 1433647)) (lf 5167947843) (lf 123710025195727)) (node (node (lf 120409073868947) (lf 3178821) (lf 120409073868947) (lf 120409073868947)) (node (lf 30239992635415) (lf 138553498501216) (lf 30239992635415) (lf 30239992635415)) (lf 128107132035209) (lf 15906676901)) (node (node (lf 2885984291) (lf 1966213) (lf 2885984291) (lf 2885984291)) (lf 34638576115755) (lf 14966972615) (lf 486447590205374506))))) (node (node (node (node (node (lf 548869) (lf 130857723322570) (lf 548869) (lf 548869)) (node (lf 6644129827) (lf 17046683653) (lf 6644129827) (lf 6644129827)) (lf 270248416591036442) (lf 53331750412361)) (node (node (lf 385031) (lf 132507192107241) (lf 385031) (lf 385031)) (node (lf 101716705222823) (lf 15704342545) (lf 101716705222823) (lf 101716705222823)) (lf 69823216705567) (lf 1117015867454455960)) (node (node (lf 84023517438318590189256710) (lf 8120967233) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4228243499) (lf 16107618358) (lf 4228243499) (lf 4228243499)) (lf 6778593349) (lf 123710025162911)) (node (node (lf 6241361947) (lf 3260743) (lf 6241361947) (lf 6241361947)) (node (lf 279253966913847318) (lf 136354743648356) (lf 279253966913847318) (lf 279253966913847318)) (lf 8560262142083443769480) (lf 61029808136231))) (node (node (node (lf 172037) (lf 139104396091627) (lf 172037) (lf 172037)) (node (lf 88255274378863047984037892) (lf 12885426183) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 33539064504349) (lf 712787)) (node (node (lf 139273) (lf 811091) (lf 139273) (lf 139273)) (node (lf 8560118009301034107016) (lf 117657945423896) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 140200551866543) (lf 122060489179290)) (node (node (lf 1253401) (lf 3244301) (lf 1253401) (lf 1253401)) (node (lf 35737416605737) (lf 109964048269376) (lf 35737416605737) (lf 35737416605737)) (lf 56630151028807) (lf 6510321745)) (node (node (lf 1302559) (lf 3342701) (lf 1302559) (lf 1302559)) (node (lf 35737953558569) (lf 139654620758136) (lf 35737953558569) (lf 35737953558569)) (lf 129206509461699) (lf 66527500755045))) (node (node (node (lf 1122313) (lf 9298240007367613317292) (lf 1122313) (lf 1122313)) (node (lf 56627600613411) (lf 1966087) (lf 56627600613411) (lf 56627600613411)) (lf 139101174472891) (lf 50583038361620)) (node (node (lf 3025491222364862709779) (lf 136904768684216) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 129205167055019) (lf 119858042454056) (lf 129205167055019) (lf 129205167055019)) (lf 106115691323553) (lf 139103322218715)) (node (node (lf 101715094446217) (lf 3277083) (lf 101715094446217) (lf 101715094446217)) (node (lf 3691421747) (lf 128656283091016) (lf 3691421747) (lf 3691421747)) (lf 127008023109831) (lf 1013431976446263456)) (node (node (lf 14966579355) (lf 10200743941) (lf 14966579355) (lf 14966579355)) (lf 106115288719541) (lf 14027432139) (lf 132506789404841))) (node (node (node (lf 630813) (lf 132507192058031) (lf 630813) (lf 630813)) (node (lf 6715398561535624495238) (lf 12482723857) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 9298010295745849426076) (lf 999917878962077846)) (node (node (lf 99516339626131) (lf 140203773386943) (lf 99516339626131) (lf 99516339626131)) (node (lf 11879686315) (lf 125356405981236) (lf 11879686315) (lf 11879686315)) (lf 6644359235) (lf 69825498701855)) (node (node (lf 10404224882845128286226) (lf 3260721) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 270246767524986900) (lf 126458467762266) (lf 270246767524986900) (lf 270246767524986900)) (lf 119311039013063) (lf 57731139018789)) (node (node (lf 123708011454623) (lf 14630469637) (lf 123708011454623) (lf 123708011454623)) (lf 136902151184553) (lf 6375989323) (lf 9150634525732254580904)))) (node (node (node (node (lf 1204357) (lf 130857655943338) (lf 1204357) (lf 1204357)) (node (lf 11476983971) (lf 1105937) (lf 11476983971) (lf 11476983971)) (lf 103916399583387) (lf 114912858317001)) (node (node (lf 9961593105864873607174) (lf 132507192074417) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 128104447402121) (lf 16643981329) (lf 128104447402121) (lf 128104447402121)) (lf 106115691405495) (lf 423388948615282714)) (node (node (lf 118207768879251) (lf 3219847) (lf 118207768879251) (lf 118207768879251)) (node (lf 11879702699) (lf 105565599039546) (lf 11879702699) (lf 11879702699)) (lf 125907571876035) (lf 140202699612375)) (node (node (lf 6241361941) (lf 3244363) (lf 6241361941) (lf 6241361941)) (node (lf 101717107859607) (lf 16108011622) (lf 101717107859607) (lf 101717107859607)) (lf 58829979639883) (lf 495453140528185382))) (node (node (node (lf 1220741) (lf 130307900350669) (lf 1220741) (lf 1220741)) (node (lf 99517413499043) (lf 14362001415) (lf 99517413499043) (lf 99517413499043)) (lf 35738221977645) (lf 6107619411)) (node (node (lf 1187977) (lf 2072825) (lf 1187977) (lf 1187977)) (node (lf 58827026554915) (lf 126454038577176) (lf 58827026554915) (lf 58827026554915)) (lf 7084410014100092207262) (lf 6241869901)) (node (node (lf 252219172996694024) (lf 3162383) (lf 252219172996694024) (lf 252219172996694024)) (node (lf 132503030849709) (lf 125357211287616) (lf 132503030849709) (lf 132503030849709)) (lf 98530627489893313900199942) (lf 123710025212065)) (node (node (lf 4228112411) (lf 3342703) (lf 4228112411) (lf 4228112411)) (lf 66524279136297) (lf 1053955576194228418) (lf 66527500754985))) (node (node (node (lf 79791760605864921497911300) (lf 61030076833839) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 56628540137507) (lf 16912449543) (lf 56628540137507) (lf 56628540137507)) (lf 139100906021037) (lf 51682885648454)) (node (node (lf 84672462880915) (lf 68726792364093) (lf 84672462880915) (lf 84672462880915)) (node (lf 1053944579064430763) (lf 128654135607336) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 106115288670369) (lf 139103322218701)) (node (node (lf 119309428072601) (lf 3277089) (lf 119309428072601) (lf 119309428072601)) (node (lf 3959873587) (lf 139651399532616) (lf 3959873587) (lf 3959873587)) (lf 8486466157489704943750) (lf 6778806339)) (node (node (lf 8191210140627843104918) (lf 12080021509) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115288719529) (lf 14027432133) (lf 136905372803301))) (node (node (node (lf 1417361) (lf 131407411994831) (lf 1417361) (lf 1417361)) (node (lf 1384489) (lf 13422362641) (lf 1384489) (lf 1384489)) (lf 35738356244527) (lf 123709622509721)) (node (node (lf 810733705035423876) (lf 140203706269886) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 11879686309) (lf 136351522422836) (lf 11879686309) (lf 11879686309)) (lf 13356277955) (lf 69825364451407)) (node (node (lf 120407194837147) (lf 3178809) (lf 120407194837147) (lf 120407194837147)) (node (lf 12685090997) (lf 138553095848026) (lf 12685090997) (lf 12685090997)) (lf 119310502125705) (lf 468429893160960036)) (node (node (lf 123708011454617) (lf 15301640197) (lf 123708011454617) (lf 123708011454617)) (lf 9150449853405433594024) (lf 14027448523) (lf 61030211084331)))) (node (node (node (node (lf 1335431) (lf 59930565189677) (lf 1335431) (lf 1335431)) (node (lf 55528088969251) (lf 11274616839) (lf 55528088969251) (lf 55528088969251)) (lf 855787295844155546) (lf 123709085556937)) (node (node (lf 1302663) (lf 132507057660081) (lf 1302663) (lf 1302663)) (node (lf 101716705222793) (lf 17046683665) (lf 101716705222793) (lf 101716705222793)) (lf 106115691372719) (lf 122610379350219)) (node (node (lf 100615985488019) (lf 3293443) (lf 100615985488019) (lf 100615985488019)) (node (lf 11745452199) (lf 123157785346106) (lf 11745452199) (lf 11745452199)) (lf 8412634141899923931268) (lf 140202699579599)) (node (node (lf 12684861595) (lf 3342673) (lf 12684861595) (lf 12684861595)) (node (lf 101167352037526) (lf 16108044394) (lf 101167352037526) (lf 101167352037526)) (lf 12175328519692063703115) (lf 131407143297191))) (node (node (node (lf 73735) (lf 139104396091621) (lf 73735) (lf 73735)) (node (lf 125906229469349) (lf 15033171975) (lf 125906229469349) (lf 125906229469349)) (lf 68723839311901) (lf 6107586579)) (node (node (lf 1204243) (lf 2072757) (lf 1204243) (lf 1204243)) (node (lf 10994736874783114616866) (lf 138548666662936) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1581121) (lf 68725718605853)) (node (node (lf 119307280507029) (lf 3293455) (lf 119307280507029) (lf 119307280507029)) (node (lf 106114751766697) (lf 136352327729216) (lf 106114751766697) (lf 106114751766697)) (lf 118210990497987) (lf 123709890961617)) (node (node (lf 6375858207) (lf 57349) (lf 6375858207) (lf 6375858207)) (lf 66524816023605) (lf 5167996997) (lf 57731139051561))) (node (node (node (lf 7379454313395251101828) (lf 69826438291503) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 127004935774371) (lf 10200743953) (lf 127004935774371) (lf 127004935774371)) (lf 139101174472885) (lf 423386199232135190)) (node (node (lf 3556941843) (lf 16980353213) (lf 3556941843) (lf 3556941843)) (node (lf 7315234859) (lf 139649252048936) (lf 7315234859) (lf 7315234859)) (lf 869299194305052832) (lf 1135030266232406172)) (node (node (lf 7969822186296669536392) (lf 3309861) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 3959840787) (lf 126458199326806) (lf 3959840787) (lf 3959840787)) (lf 360328107062231048) (lf 6913024035)) (node (node (lf 35736342732825) (lf 12482723845) (lf 35736342732825) (lf 35736342732825)) (lf 136901614297257) (lf 15906480325) (lf 128108474212521))) (node (node (node (lf 1679493) (lf 140203773452495) (lf 1679493) (lf 1679493)) (node (lf 3837174995301750325284) (lf 14630469649) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 35738356211743) (lf 136904298930377)) (node (node (lf 47830433718291) (lf 8523849825) (lf 47830433718291) (lf 47830433718291)) (node (lf 15906218149) (lf 105565330604086) (lf 15906218149) (lf 15906218149)) (lf 1613893) (lf 105784551419033653416149022)) (node (node (lf 102815008776339) (lf 3309885) (lf 102815008776339) (lf 102815008776339)) (node (lf 12148056213) (lf 128657893703776) (lf 12148056213) (lf 12148056213)) (lf 128107668906181) (lf 15638241477)) (node (node (lf 8265006124671624741008) (lf 15704342533) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 1531963) (lf 13893198023) (lf 58830516477995)))) (node (node (node (node (lf 1597603) (lf 68726792429613) (lf 1597603) (lf 1597603)) (node (lf 55528357437477) (lf 12214255623) (lf 55528357437477) (lf 55528357437477)) (lf 35738222026805) (lf 8265082710607389065360)) (node (node (lf 1695903) (lf 8892402629997261095088) (lf 1695903) (lf 1695903)) (node (lf 8560118009301034123428) (lf 100065759117336) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 140200686117023) (lf 122060556427466)) (node (node (lf 6715326495144419672198) (lf 3211529) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 16040452263) (lf 16107651130) (lf 16040452263) (lf 16040452263)) (lf 1630279) (lf 9371954918370892693662)) (node (node (lf 14832378013) (lf 3342687) (lf 14832378013) (lf 14832378013)) (node (lf 35737953558581) (lf 16644964472) (lf 35737953558581) (lf 35737953558581)) (lf 120410282221763) (lf 127558852591782))) (node (node (node (lf 1122439) (lf 139104396091565) (lf 1122439) (lf 1122439)) (node (lf 8412526040113556504708) (lf 15435874311) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 95509714830349899919622172) (lf 6241689621)) (node (node (lf 1812127763) (lf 8121032761) (lf 1812127763) (lf 1812127763)) (node (lf 129204227498147) (lf 102265856147496) (lf 129204227498147) (lf 129204227498147)) (lf 106115691421873) (lf 8389369933)) (node (node (lf 101715094462601) (lf 3211543) (lf 101715094462601) (lf 101715094462601)) (node (lf 7084346957107568115856) (lf 119860189937736) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 127008023060679) (lf 1013431976714764496)) (node (node (lf 12819112095) (lf 139269) (lf 12819112095) (lf 12819112095)) (lf 66524816023593) (lf 7315529805) (lf 128108608659657))) (node (node (node (lf 237573) (lf 132507192090831) (lf 237573) (lf 237573)) (node (lf 100617059360931) (lf 12080021521) (lf 100617059360931) (lf 100617059360931)) (lf 139100905971869) (lf 122609976533143)) (node (node (lf 3557007381) (lf 8523735103) (lf 3557007381) (lf 3557007381)) (node (lf 4094009381) (lf 109963242962996) (lf 4094009381) (lf 4094009381)) (lf 4765294659) (lf 53332690001999)) (node (node (lf 32437539397651) (lf 3260715) (lf 32437539397651) (lf 32437539397651)) (node (lf 33538661834773) (lf 138552827412566) (lf 33538661834773) (lf 33538661834773)) (lf 114912455614661) (lf 57731139264549)) (node (node (lf 87046201075363972919820304) (lf 13422362629) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 136902151184565) (lf 5436465223) (lf 136904835670185))) (node (node (node (lf 918828892453732484) (lf 8855513644349823500462) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 3837174995301750308872) (lf 15301640209) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 34638576148527) (lf 1117015867454570696)) (node (node (lf 30238650327059) (lf 8523620417) (lf 30238650327059) (lf 30238650327059)) (node (lf 3288719399) (lf 123157516910646) (lf 3288719399) (lf 3288719399)) (lf 55530505150531) (lf 140202833862875)) (node (node (lf 837756402579759250) (lf 3342661) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 34638307581975) (lf 139653010145376) (lf 34638307581975) (lf 34638307581975)) (lf 8560262142083443769540) (lf 130307497435301)) (node (node (lf 3422855203) (lf 16643981317) (lf 3422855203) (lf 3422855203)) (lf 34638576115739) (lf 16040714439) (lf 495454789460115498))))) (node (node (node (node (node (lf 548883) (lf 130857723322538) (lf 548883) (lf 548883)) (node (lf 3615787041520735256611) (lf 17046741118) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 279255615845777434) (lf 53331750395977)) (node (node (lf 647175) (lf 132507192107217) (lf 647175) (lf 647175)) (node (lf 97318121824393) (lf 15704662122) (lf 97318121824393) (lf 97318121824393)) (lf 69823216672815) (lf 1794139)) (node (node (lf 84023517546408279781031942) (lf 3162371) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4228243495) (lf 136351656640566) (lf 4228243495) (lf 4228243495)) (lf 6778626117) (lf 140202833862863)) (node (node (lf 4093911069) (lf 3342663) (lf 4093911069) (lf 4093911069)) (node (lf 279253416822489110) (lf 138553766936676) (lf 279253416822489110) (lf 279253416822489110)) (lf 8560262142083443753096) (lf 495453140528414790))) (node (node (node (lf 303109) (lf 132507057873101) (lf 303109) (lf 303109)) (node (lf 95119098552483) (lf 12886007872) (lf 95119098552483) (lf 95119098552483)) (lf 68723570860085) (lf 745555)) (node (node (lf 270353) (lf 811059) (lf 270353) (lf 270353)) (node (lf 1400875) (lf 119856968712216) (lf 1400875) (lf 1400875)) (lf 140200551866527) (lf 1810525)) (node (node (lf 31338296188951) (lf 3260685) (lf 31338296188951) (lf 31338296188951)) (node (lf 11215908654132681342992) (lf 117660629778496) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 56630687899719) (lf 436900847076114464)) (node (node (lf 2214846487) (lf 3162479) (lf 2214846487) (lf 2214846487)) (node (lf 35737953558553) (lf 139654889193596) (lf 35737953558553) (lf 35737953558553)) (lf 129207314800843) (lf 57731273498697))) (node (node (node (lf 40134926082057) (lf 1957999) (lf 40134926082057) (lf 40134926082057)) (node (lf 30239724216359) (lf 1966215) (lf 30239724216359) (lf 30239724216359)) (lf 103916399665325) (lf 6174572564)) (node (node (lf 10134659219) (lf 2072701) (lf 10134659219) (lf 10134659219)) (node (lf 129205167022243) (lf 123156577386536) (lf 129205167022243) (lf 129205167022243)) (lf 106115557171377) (lf 123709890977949)) (node (node (lf 119307280490633) (lf 3178785) (lf 119307280490633) (lf 119307280490633)) (node (lf 3959857203) (lf 16107765832) (lf 3959857203) (lf 3959857203)) (lf 7896134315035445444742) (lf 1013430876934635680)) (node (node (lf 12819095703) (lf 10201636888) (lf 12819095703) (lf 12819095703)) (lf 101717107974313) (lf 13758980293) (lf 136904835915977))) (node (node (node (lf 630829) (lf 140203907735759) (lf 630829) (lf 630829)) (node (lf 8486285992611741450374) (lf 12483436602) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 9298023808193998979228) (lf 122060220711062)) (node (node (lf 99516339658901) (lf 17114710238) (lf 99516339658901) (lf 99516339658901)) (node (lf 11611234469) (lf 126455917625396) (lf 11611234469) (lf 11611234469)) (lf 5570650179) (lf 52232909938767)) (node (node (lf 10404368998033204142098) (lf 3309873) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 252230719546621972) (lf 128657491050586) (lf 252230719546621972) (lf 252230719546621972)) (lf 128107132035271) (lf 59930162274341)) (node (node (lf 106113677893785) (lf 14630821978) (lf 106113677893785) (lf 106113677893785)) (lf 136902151184537) (lf 6375989319) (lf 9150666052578913616040)))) (node (node (node (node (lf 1335429) (lf 1941613) (lf 1335429) (lf 1335429)) (node (lf 93469629776035) (lf 1187975) (lf 93469629776035) (lf 93469629776035)) (lf 105015911211163) (lf 123709085573321)) (node (node (lf 1302673) (lf 132507191877809) (lf 1302673) (lf 1302673)) (node (lf 101716705222821) (lf 16644186232) (lf 101716705222821) (lf 101716705222821)) (lf 106115691405487) (lf 423388948615217178)) (node (node (lf 100615985504407) (lf 3227907) (lf 100615985504407) (lf 100615985504407)) (node (lf 11879702695) (lf 109963645616186) (lf 11879702695) (lf 11879702695)) (lf 125907840311491) (lf 122610245099679)) (node (node (lf 6241624093) (lf 3342667) (lf 6241624093) (lf 6241624093)) (node (lf 105015642742935) (lf 136354877866086) (lf 105015642742935) (lf 105015642742935)) (lf 58829979607107) (lf 495452590436827174))) (node (node (node (lf 1351813) (lf 130307900350637) (lf 1351813) (lf 1351813)) (node (lf 125906229436579) (lf 14362402902) (lf 125906229436579) (lf 125906229436579)) (lf 35738221977629) (lf 5839151171)) (node (node (lf 1319057) (lf 2040037) (lf 1319057) (lf 1319057)) (node (lf 58827831894059) (lf 128653061865496) (lf 58827831894059) (lf 58827831894059)) (lf 9371810785588751483038) (lf 8389369947)) (node (node (lf 252219172996677640) (lf 3211535) (lf 252219172996677640) (lf 252219172996677640)) (node (lf 106114751783081) (lf 126456722931776) (lf 106114751783081) (lf 106114751783081)) (lf 98531217785703672605851654) (lf 123710025179345)) (node (node (lf 6375596059) (lf 3252619) (lf 6375596059) (lf 6375596059)) (lf 66524279136281) (lf 1053962173398221003) (lf 57731273269289))) (node (node (node (lf 110512261243017) (lf 69826438324303) (lf 110512261243017) (lf 110512261243017)) (node (lf 56628540203047) (lf 16912539772) (lf 56628540203047) (lf 56628540203047)) (lf 139100906021021) (lf 51682885648406)) (node (node (lf 1220629) (lf 68726725247036) (lf 1220629) (lf 1220629)) (node (lf 1417261) (lf 16107503656) (lf 1417261) (lf 1417261)) (lf 7121298999747529801888) (lf 139103322218653)) (node (node (lf 6789122479188201341064) (lf 3178789) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3691405347) (lf 119861129461846) (lf 3691405347) (lf 3691405347)) (lf 1646665) (lf 6778806307)) (node (node (lf 1318945) (lf 12080685108) (lf 1318945) (lf 1318945)) (lf 106115288719513) (lf 14832771277) (lf 132506789388489))) (node (node (node (lf 1679505) (lf 131407411994799) (lf 1679505) (lf 1679505)) (node (lf 31338833174565) (lf 13422960712) (lf 31338833174565) (lf 31338833174565)) (lf 35738356244511) (lf 136903762043081)) (node (node (lf 1237015) (lf 140203706269886) (lf 1237015) (lf 1237015)) (node (lf 12685025453) (lf 138550545711156) (lf 12685025453) (lf 12685025453)) (lf 13624713411) (lf 69825364451359)) (node (node (lf 102814874558611) (lf 3178813) (lf 102814874558611) (lf 102814874558611)) (node (lf 103915996881045) (lf 139652607492186) (lf 103915996881045) (lf 103915996881045)) (lf 128106595147913) (lf 486444291670442020)) (node (node (lf 7084274890716363292816) (lf 15301910628) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 9150449853405433594008) (lf 14027448519) (lf 59930565173323)))) (node (node (node (node (lf 1597575) (lf 68726792478797) (lf 1597575) (lf 1597575)) (node (lf 29140078338083) (lf 11275395112) (lf 29140078338083) (lf 29140078338083)) (lf 103366643761306) (lf 132505178579145)) (node (node (lf 1433735) (lf 132506789224625) (lf 1433735) (lf 1433735)) (node (lf 128105521225897) (lf 17046839422) (lf 128105521225897) (lf 128105521225897)) (lf 106115691372703) (lf 122610379350171)) (node (node (lf 118208171532435) (lf 3326211) (lf 118208171532435) (lf 118208171532435)) (node (lf 12819226795) (lf 125356808634426) (lf 12819226795) (lf 12819226795)) (lf 1026930679425286276) (lf 140202699579551)) (node (node (lf 14832345243) (lf 3277149) (lf 14832345243) (lf 14832345243)) (node (lf 855785096552431766) (lf 136355146301546) (lf 855785096552431766) (lf 855785096552431766)) (lf 113813212455107) (lf 130857454854342))) (node (node (node (lf 188423) (lf 132507057823949) (lf 188423) (lf 188423)) (node (lf 6641602578041397330052) (lf 15033491552) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 68723570810925) (lf 6241804357)) (node (node (lf 1543675923) (lf 1876149) (lf 1543675923) (lf 1543675923)) (node (lf 102816082665643) (lf 139648178307096) (lf 102816082665643) (lf 102816082665643)) (lf 4362592289) (lf 6510321741)) (node (node (lf 88520954929289) (lf 3326223) (lf 88520954929289) (lf 88520954929289)) (node (lf 132503030833321) (lf 138551351017536) (lf 132503030833321) (lf 132503030833321)) (lf 127007083520195) (lf 123709890961569)) (node (node (lf 3468267126628559306774) (lf 1105925) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 31339638497305) (lf 7315497035) (lf 66527500509225))) (node (node (node (lf 237585) (lf 13503584176538449985582) (lf 237585) (lf 237585)) (node (lf 100617059377319) (lf 10201735192) (lf 100617059377319) (lf 100617059377319)) (lf 139101174472877) (lf 122610110881991)) (node (node (lf 29139004497941) (lf 139104060407996) (lf 29139004497941) (lf 29139004497941)) (node (lf 3288703013) (lf 100067638165556) (lf 3288703013) (lf 3288703013)) (lf 869299194036617376) (lf 1826911)) (node (node (lf 7969822190145161576584) (lf 3162411) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 92484965266054652776169490) (lf 128657222615126) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 468414498119122952) (lf 7181459523)) (node (node (lf 53328528777241) (lf 12483338298) (lf 53328528777241) (lf 53328528777241)) (lf 136901614297241) (lf 15906611405) (lf 136905372803273))) (node (node (node (lf 1417373) (lf 140203773452463) (lf 1417373) (lf 1417373)) (node (lf 3837138962656239321096) (lf 14630920282) (lf 3837138962656239321096) (lf 3837138962656239321096)) (lf 69823350956087) (lf 123709622395033)) (node (node (lf 30238650343447) (lf 8523849793) (lf 30238650343447) (lf 30238650343447)) (node (lf 15906349229) (lf 109963377180726) (lf 15906349229) (lf 15906349229)) (lf 4899512387) (lf 105785658228184424664121374)) (node (node (lf 120407194820755) (lf 3309887) (lf 120407194820755) (lf 120407194820755)) (node (lf 846777897163456660) (lf 16107962464) (lf 846777897163456660) (lf 846777897163456660)) (lf 128106595131529) (lf 15638241445)) (node (node (lf 1335331) (lf 15704563818) (lf 1335331) (lf 1335331)) (lf 34638710399019) (lf 14966972619) (lf 495455339820105802)))) (node (node (node (node (lf 873787397950718084) (lf 13429720636300764741676) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 55528894308389) (lf 12214919222) (lf 55528894308389) (lf 55528894308389)) (lf 35738222026797) (lf 8855378520966094717072)) (node (node (lf 1695919) (lf 1085498367919390896) (lf 1695919) (lf 1695919)) (node (lf 8560081976655523119240) (lf 102264782405656) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 105015911309487) (lf 999920078253801626)) (node (node (lf 7895918115861830975622) (lf 3227913) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16040583343) (lf 136351925076026) (lf 16040583343) (lf 16040583343)) (lf 47833655337027) (lf 9371950412022486253726)) (node (node (lf 12684861589) (lf 3178861) (lf 12684861589) (lf 12684861589)) (node (lf 31339772813353) (lf 16913399932) (lf 31339772813353) (lf 31339772813353)) (lf 129206375243971) (lf 1071984270166769830))) (node (node (node (lf 1237127) (lf 9298240007368016167116) (lf 1237127) (lf 1237127)) (node (lf 8412526040113757855876) (lf 15436144742) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 106115557187765) (lf 6174687300)) (node (node (lf 5570224147) (lf 16712016089) (lf 5570224147) (lf 5570224147)) (node (lf 129205167038635) (lf 105564391079976) (lf 129205167038635) (lf 129205167038635)) (lf 106115691421857) (lf 8389369885)) (node (node (lf 119309428007063) (lf 3277079) (lf 119309428007063) (lf 119309428007063)) (node (lf 8855234388183685070992) (lf 123158724870216) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 118211393151171) (lf 8302034753247350751392)) (node (node (lf 14966595743) (lf 1187845) (lf 14966595743) (lf 14966595743)) (lf 66524816023577) (lf 6241755205) (lf 128108608659625))) (node (node (node (lf 368645) (lf 132507192090799) (lf 368645) (lf 368645)) (node (lf 127005338427555) (lf 12080783412) (lf 127005338427555) (lf 127005338427555)) (lf 7084401006900703232156) (lf 122060287959238)) (node (node (lf 83417800140907063963435012) (lf 8523604031) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7315234853) (lf 117659824472116) (lf 7315234853) (lf 7315234853)) (lf 5033730115) (lf 69825498701911)) (node (node (lf 50031738724379) (lf 3309867) (lf 50031738724379) (lf 50031738724379)) (node (lf 29140480991253) (lf 139652339056726) (lf 29140480991253) (lf 29140480991253)) (lf 119310502125765) (lf 59930162520133)) (node (node (lf 123705863954589) (lf 13422862408) (lf 123705863954589) (lf 123705863954589)) (lf 136901614280873) (lf 6376005711) (lf 9150666052579048063176))) (node (node (node (lf 253969) (lf 9372026984762365821102) (lf 253969) (lf 253969)) (node (lf 97318121824421) (lf 15302008932) (lf 97318121824421) (lf 97318121824421)) (lf 34638576148511) (lf 1008925627905540248)) (node (node (lf 47832446984211) (lf 8389599329) (lf 47832446984211) (lf 47832446984211)) (node (lf 4228259887) (lf 125356540198966) (lf 4228259887) (lf 4228259887)) (lf 6778560579) (lf 123710025195679)) (node (node (lf 981871590655615122) (lf 3162439) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 279253966913945638) (lf 126459138850916) (lf 279253966913945638) (lf 279253966913945638)) (lf 7969930299079227113608) (lf 15369543845)) (node (node (lf 6644080675) (lf 16644087928) (lf 6644080675) (lf 6644080675)) (lf 34638576050203) (lf 16040845519) (lf 131407546245323))))) (node (node (node (node (node (lf 548899) (lf 1071986469458493610) (lf 548899) (lf 548899)) (node (lf 11208532131) (lf 139271) (lf 11208532131) (lf 11208532131)) (lf 105016045559979) (lf 12396576851988690042896)) (node (node (lf 385055) (lf 132507192107185) (lf 385055) (lf 385055)) (node (lf 128104984289447) (lf 1966097) (lf 128104984289447) (lf 128104984289447)) (lf 69823216672799) (lf 51133398278171)) (node (node (lf 87421443301523) (lf 3187075) (lf 87421443301523) (lf 87421443301523)) (node (lf 7449468967) (lf 138550679928886) (lf 7449468967) (lf 7449468967)) (lf 97926681079912863791333380) (lf 140202833862815)) (node (node (lf 6241394717) (lf 3162443) (lf 6241394717) (lf 6241394717)) (node (lf 105015777091751) (lf 139653278580836) (lf 105015777091751) (lf 105015777091751)) (lf 1663051) (lf 495453140528414758))) (node (node (node (lf 565253) (lf 132507057873069) (lf 565253) (lf 565253)) (node (lf 99517145063587) (lf 13422362631) (lf 99517145063587) (lf 99517145063587)) (lf 68723570860077) (lf 680003)) (node (node (lf 401425) (lf 679987) (lf 401425) (lf 401425)) (node (lf 58827026571307) (lf 123155503644696) (lf 58827026571307) (lf 58827026571307)) (lf 140200551833775) (lf 6510321755)) (node (node (lf 252219172996694036) (lf 3293453) (lf 252219172996694036) (lf 252219172996694036)) (node (lf 97318524526761) (lf 119859653066816) (lf 97318524526761) (lf 97318524526761)) (lf 56630687883331) (lf 123710025212121)) (node (node (lf 6375612447) (lf 3285391) (lf 6375612447) (lf 6375612447)) (lf 66524816023607) (lf 129207314768067) (lf 57731273498665))) (node (node (node (lf 79790579942186610048679940) (lf 69826438324327) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 56628003282983) (lf 16643981319) (lf 56628003282983) (lf 56628003282983)) (lf 103916399665309) (lf 1761367)) (node (node (lf 10403094675) (lf 8389501021) (lf 10403094675) (lf 10403094675)) (node (lf 837765199746654370) (lf 125355600674856) (lf 837765199746654370) (lf 837765199746654370)) (lf 106115557171361) (lf 139103053766861)) (node (node (lf 119309428007061) (lf 3211553) (lf 119309428007061) (lf 119309428007061)) (node (lf 3557187619) (lf 136352864600136) (lf 3557187619) (lf 3557187619)) (lf 8486430125394151096454) (lf 6913040483)) (node (node (lf 14966579351) (lf 11274616837) (lf 14966579351) (lf 14966579351)) (lf 101717107974297) (lf 14832738507) (lf 136904835915945))) (node (node (node (lf 9887797121271134814212) (lf 140203907735727) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8486322024707362447494) (lf 12885426193) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 1564735) (lf 123709622509769)) (node (node (lf 702645114753925252) (lf 17114710206) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 12684992683) (lf 128654940913716) (lf 12684992683) (lf 12684992683)) (lf 6644392003) (lf 69825364451415)) (node (node (lf 87421711769747) (lf 3162419) (lf 87421711769747) (lf 87421711769747)) (node (lf 270245118056103956) (lf 16107913306) (lf 270245118056103956) (lf 270245118056103956)) (lf 114912455614601) (lf 486445941139456068)) (node (node (lf 123705863938201) (lf 15033171973) (lf 123705863938201) (lf 123705863938201)) (lf 136901614182553) (lf 7449731143) (lf 1925227)))) (node (node (node (node (lf 1597573) (lf 68726792478821) (lf 1597573) (lf 1597573)) (node (lf 1351717) (lf 10200743943) (lf 1351717) (lf 1351717)) (lf 104466222637226) (lf 132505178595529)) (node (node (lf 1433745) (lf 132507057856721) (lf 1433745) (lf 1433745)) (node (lf 128104984289445) (lf 16912449553) (lf 128104984289445) (lf 128104984289445)) (lf 106115691405471) (lf 414381199000682522)) (node (node (lf 118208171548823) (lf 3260675) (lf 118208171548823) (lf 118208171548823)) (node (lf 12819243183) (lf 117660227125306) (lf 12819243183) (lf 12819243183)) (lf 125907840344261) (lf 140202699612367)) (node (node (lf 10805813403) (lf 3178833) (lf 10805813403) (lf 10805813403)) (node (lf 104465954168998) (lf 138553901154406) (lf 104465954168998) (lf 104465954168998)) (lf 12175256455500821782594) (lf 131407277777063))) (node (node (node (lf 1613957) (lf 139104127639757) (lf 1613957) (lf 1613957)) (node (lf 99517413531813) (lf 14630469639) (lf 99517413531813) (lf 99517413531813)) (lf 68723839311925) (lf 5839151123)) (node (node (lf 1450129) (lf 2039989) (lf 1450129) (lf 1450129)) (node (lf 58827831861283) (lf 16107372568) (lf 58827831861283) (lf 58827831861283)) (lf 9371810785588483047582) (lf 6241869853)) (node (node (lf 88520954929301) (lf 3244303) (lf 88520954929301) (lf 88520954929301)) (node (lf 132503030849705) (lf 128655746220096) (lf 132503030849705) (lf 132503030849705)) (lf 98531217821735768159698950) (lf 123710025179297)) (node (node (lf 4228112407) (lf 3187075) (lf 4228112407) (lf 4228112407)) (lf 35737953542185) (lf 1053962173398212802) (lf 66527500738633))) (node (node (node (lf 6198790635083801870468) (lf 69826438324271) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 96218610196643) (lf 17046683655) (lf 96218610196643) (lf 96218610196643)) (lf 106115557138605) (lf 47834259308566)) (node (node (lf 29138736029715) (lf 16980484317) (lf 29138736029715) (lf 29138736029715)) (node (lf 3288703019) (lf 136350717116456) (lf 3288703019) (lf 3288703019)) (lf 869299194305118384) (lf 1008927827197264028)) (node (node (lf 7969714099905612644488) (lf 3195173) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 3691405331) (lf 123159664394326) (lf 3691405331) (lf 3691405331)) (lf 44535120453641) (lf 7181492323)) (node (node (lf 35736342749209) (lf 12214255621) (lf 35736342749209) (lf 35736342749209)) (lf 136902151184567) (lf 15906513101) (lf 132506789388457))) (node (node (node (lf 1286277) (lf 140203773485263) (lf 1286277) (lf 1286277)) (node (lf 22542605918217) (lf 14362001425) (lf 22542605918217) (lf 22542605918217)) (lf 69823350956091) (lf 119311441666201)) (node (node (lf 17044108140563) (lf 140203706269886) (lf 17044108140563) (lf 17044108140563)) (node (lf 15906250925) (lf 139650057355316) (lf 15906250925) (lf 15906250925)) (lf 13624729795) (lf 69825364418639)) (node (node (lf 120407060603027) (lf 3244349) (lf 120407060603027) (lf 120407060603027)) (node (lf 12685058213) (lf 125359358771296) (lf 12685058213) (lf 12685058213)) (lf 128107132035269) (lf 486445941139210276)) (node (node (lf 8264866511433774596240) (lf 15435874309) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 9150418326558640242840) (lf 14966989007) (lf 59930565173291)))) (node (node (node (node (lf 1335443) (lf 68726792478765) (lf 1335443) (lf 1335443)) (node (lf 55528894275619) (lf 12080021511) (lf 55528894275619) (lf 55528894275619)) (lf 104466155389082) (lf 132506252353741)) (node (node (lf 1695879) (lf 1085498367919587536) (lf 1695879) (lf 1695879)) (node (lf 128104984289417) (lf 92369177608216) (lf 128104984289417) (lf 128104984289417)) (lf 140200686117047) (lf 121510733373595)) (node (node (lf 118209782145171) (lf 3350935) (lf 118209782145171) (lf 118209782145171)) (node (lf 16040452267) (lf 126456320278586) (lf 16040452267) (lf 16040452267)) (lf 1026932878448541828) (lf 8265145767599913156766)) (node (node (lf 10805813397) (lf 3342685) (lf 10805813397) (lf 10805813397)) (node (lf 104465886920854) (lf 138554169589866) (lf 104465886920854) (lf 104465886920854)) (lf 120410416455883) (lf 130857454854310))) (node (node (node (lf 319495) (lf 132507057823917) (lf 319495) (lf 319495)) (node (lf 8412490009117514285188) (lf 15301640199) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 68723570810909) (lf 6241804309)) (node (node (lf 1812111379) (lf 138555109966004) (lf 1812111379) (lf 1812111379)) (node (lf 129204361732267) (lf 98967321215016) (lf 129204361732267) (lf 129204361732267)) (lf 2398355985748246003744) (lf 8389402717)) (node (node (lf 101715631349911) (lf 3178773) (lf 101715631349911) (lf 101715631349911)) (node (lf 132504104607917) (lf 139650862661696) (lf 132504104607917) (lf 132504104607917)) (lf 118211393167559) (lf 123709890896033)) (node (node (lf 10805829787) (lf 1089543) (lf 10805829787) (lf 10805829787)) (lf 66524279119913) (lf 5436448837) (lf 132506789404901))) (node (node (node (lf 368657) (lf 132507192090855) (lf 368657) (lf 368657)) (node (lf 127005338443943) (lf 11274616849) (lf 127005338443943) (lf 127005338443943)) (lf 139101174472861) (lf 122610110881943)) (node (node (lf 1946361877) (lf 2089087) (lf 1946361877) (lf 1946361877)) (node (lf 4094042157) (lf 102266661453876) (lf 4094042157) (lf 4094042157)) (lf 869298094524989600) (lf 53332690034775)) (node (node (lf 7969822190145161560200) (lf 3195179) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1482805) (lf 16107880534) (lf 1482805) (lf 1482805)) (lf 468418346611163144) (lf 7181459491)) (node (node (lf 53330676293657) (lf 12885426181) (lf 53330676293657) (lf 53330676293657)) (lf 106115288703145) (lf 8707854109071898132676) (lf 136905372803241))) (node (node (node (lf 1679517) (lf 9372026984762366017742) (lf 1679517) (lf 1679517)) (node (lf 3837174991453258285064) (lf 15033171985) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 69823350956079) (lf 136904298930329)) (node (node (lf 47830836387863) (lf 8523817057) (lf 47830836387863) (lf 47830836387863)) (node (lf 8707709976289488486564) (lf 117659958689846) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 55530236715075) (lf 123710025195735)) (node (node (lf 120409073901723) (lf 3350935) (lf 120409073901723) (lf 120409073901723)) (node (lf 1499191) (lf 136354475212896) (lf 1499191) (lf 1499191)) (lf 128107668971721) (lf 128108474179749)) (node (node (lf 2617548835) (lf 1966085) (lf 2617548835) (lf 2617548835)) (lf 33539064487963) (lf 16040714443) (lf 495455339820105770)))) (node (node (node (node (lf 1089541) (lf 13429788191944845393964) (lf 1089541) (lf 1089541)) (node (lf 55528894341157) (lf 12482723847) (lf 55528894341157) (lf 55528894341157)) (lf 68723839311931) (lf 8855446076609906966672)) (node (node (lf 927837191354318982) (lf 1085498367650955440) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 8560118005452542083208) (lf 105563317338136) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 105015911309471) (lf 122060556427418)) (node (node (lf 7896026205551489900678) (lf 3178765) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 8781505959783715651750) (lf 138550948364346) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 56629748359235) (lf 1843297)) (node (node (lf 14832345237) (lf 3244397) (lf 14832345237) (lf 14832345237)) (node (lf 31339772813337) (lf 17047617662) (lf 31339772813337) (lf 31339772813337)) (lf 129207314784459) (lf 130857387475110))) (node (node (node (lf 1368199) (lf 9298240007368016167084) (lf 1368199) (lf 1368199)) (node (lf 1368103) (lf 15704342535) (lf 1368103) (lf 1368103)) (lf 106115557187757) (lf 6174687252)) (node (node (lf 3422773267) (lf 16712016057) (lf 3422773267) (lf 3422773267)) (node (lf 102816082649251) (lf 109962437656616) (lf 102816082649251) (lf 102816082649251)) (lf 106115691389105) (lf 105181121531399715726917660)) (node (node (lf 88520954912905) (lf 3162395) (lf 88520954912905) (lf 88520954912905)) (node (lf 8855301943827497320592) (lf 125357748158536) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 127007486173379) (lf 1013431976714764448)) (node (node (lf 10671579287) (lf 1089553) (lf 10671579287) (lf 10671579287)) (lf 66524279021593) (lf 7315497029) (lf 136905372803303))) (node (node (node (lf 630789) (lf 140203907735783) (lf 630789) (lf 630789)) (node (lf 127005875298467) (lf 12214255633) (lf 127005875298467) (lf 127005875298467)) (lf 9298023808194401697964) (lf 122060287959190)) (node (node (lf 86321931657363) (lf 69826438225983) (lf 86321931657363) (lf 86321931657363)) (node (lf 7315365933) (lf 119858847760436) (lf 7315365933) (lf 7315365933)) (lf 5570601027) (lf 53332690001951)) (node (node (lf 50031738740763) (lf 3178801) (lf 50031738740763) (lf 50031738740763)) (node (lf 33538661720085) (lf 123159932829786) (lf 33538661720085) (lf 33538661720085)) (lf 128106595147973) (lf 59930162520101)) (node (node (lf 106113677910169) (lf 14362001413) (lf 106113677910169) (lf 106113677910169)) (lf 136901614280857) (lf 7449747535) (lf 9150666052579048063144))) (node (node (node (lf 385041) (lf 9372026984762097385646) (lf 385041) (lf 385041)) (node (lf 101716168335525) (lf 15435874321) (lf 101716168335525) (lf 101716168335525)) (lf 69823216705591) (lf 1117015867454570648)) (node (node (lf 47832447049751) (lf 8389599297) (lf 47832447049751) (lf 47832447049751)) (node (lf 7449485359) (lf 126456051843126) (lf 7449485359) (lf 7449485359)) (lf 5167980613) (lf 123710025162959)) (node (node (lf 1286173) (lf 3211591) (lf 1286173) (lf 1286173)) (node (lf 279253966913945622) (lf 128658162139236) (lf 279253966913945622) (lf 279253966913945622)) (lf 8560226109437932765320) (lf 1062977070777794724)) (node (node (lf 2886000675) (lf 16912449541) (lf 2886000675) (lf 2886000675)) (lf 279256166205636650) (lf 8781650092566125297862) (lf 130307900137643))))))
set_option maxRecDepth 524288 in
private def p2458786 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x145a22fc46100ea117a67bc7470e922e3442b8b94996b185c65a4cf5879633ce12c82a0989f115c6274cf190c609743cb4cef87960e3a676c1e90d9a1cfa675c8e511d2126c5ff4c198a863062674c5d500f61b344204ce78ba21442672c54119c61e54332886310c2046404f4ce3803615043ca879b10c6098a670cb6f0cd22d4266fccdf167a19a459c4cdf8cda19cc5a74cdd8ba2145a66dc863113d336605680b114e229e4334874299af01ac03680b11082228266ac3b519a701140964cd199a22d043d98ac899a31e943d38abe999f1a8c34d866501921b240bd4ccd8cbe158c3324ccb837207142694bd98d922f62664c5f70bd6227a663c499198b219c4764cc190ca183c44f4ca3892e23a2650c3e103d6055264cc6750e85324629c879498df1bfc39d4c618f821e5a62fc339099d31764508311112d31261138c47849e0a7a61fc6ff183f14dc3314c1990c21e524edc9f3101e27aa4d9c23f0725258e42c88e48aa727bc62089ea824b14943c2405b98fa016a02ec6c311a9016e60f89fb00b60ee4012802306ca229c62e405b983e27ec02d89cf00ba275c07689cb18ca125c6518a0280bb307c4fd83bd13be03b40138023004204b40e681d713ce19146488c270d4a199c4f189db0dee154a02dc0ed183e27ec4e580f500ba280c6508c4713ae0eb44ef805b1376008c010812d039a31bc4f381db0e022514483892b13ee31444f78c61024a271c233891187ae3202092cc3f075a31844e389bb13660df46488c49049a199c60c808a80bb03b460f89fb139603d462389d7075a277c09189bd136a017402d89bb0046008400f812d039a23c447b89f713fe279c0ed8453129624444b18c5b138e013c63089ef1932317c1228325024932663d087b513b6199c30c853b0b05316e1eb8c5a988f0eb44ef8023004223e4501812d03ae279c38088e511d221142338c99188e27ba64ccc3f075a31844e38c5d114619941be851b18921e122a9c6650e82146c300855298df009c0118c6e987f229461f4c618492318249ac99b122f022c48b893498e310942004c1f98fa307a633c62b0dae1a2a60fc9df01da319c63883991932307c4e74c6793be31c46334cbb914e1902638c66918e2279a633c9df01da00940118cc113ae22bc65d89cb18ce273a660c0ed13be330464889e6998713ac2a34cc1804600840eb812c997f05e420b4cbd906a01ea65dc3cf1931307e1cf8c1e997314ec3304cb79072228265ac8351141323641c8c8c9967125c6324cb18e8e22a2657c7470f0932b62928cab8e8e1e22654c48b0721329e12c8796994b12842084ca391e2328645989fe993f1c4c64ec87311c9326e29d8794993326f44da865f0cc20e4c1c881c90bf2325e18c809e992b1bac42688e09927199c32f4c91984e278c647c6f70cbd323641d807a99170c5c20b4c898a76198a643c8470f1924fe4d7893e990b19a432f4c838e0223a2640c33909a931fe224841098fb009c0118c7698f7219463cc611113931de311864098eb1c242d286a298e7110c2084c71804e008c45589ff18df1adc3224c6d90be239a635c259072531a624b839098cf0d0c1b24bc189222f02632c3c30721318e30c874298c31eac62fc025004209da621c70d0cc930fe62187a3187d317601380230c81316e19c84d698b3106c1ff4c5787a60e4a62ac5a70d45314e1f183390541314642f88e4989b20cc4504c498f4208fc01280230f461ea44fb89eb13b631344eb8339188a3122627c45500f531360e681d713ce199c30c87430e0223e45014c4b878a0e4a61acc35139531261b289ca988f217c4fb4c4587ae08cc14d4c43916a27aa620c747187f009c012876a987b1c2c3324c3b8a461e1261cc7c1186f217c3ce4c35804a008c1b24c338a52192c2f48784982f146c325412593de08fc09280f913be30bc61989fb182e276c3d988ad13d530ce3d087b513b630c629d879a985f0094010827a930326b44c04c2d8e9e22a2615c62b0dca14a43254c2987863072613c027004630963128640983330644ed4c2390be227a610c6670e021d0a60fc8af1395306601380211831307622984d698370f241c94c198aaa176c2ac4c178a761f143cd495b934e256a60ac345084a0d82609c343073a0d92608c5030ed5303e3a38768981b18944544c0b89ba16cc2c78507130e26bc4bc4bff8bf62ffa604c8750bf6027a603c2c51015301612987c70f35300e42b880a98031d2440787f497ff0c7404f4bfd8e921fea5fdc5c90d412fe62fb869a97ef21944724bf581fe03f45f84bf3954e03645704bf1849609345dccbb900112fbe0b4841097db129438a88ee97d703341b24be982f21a7a5f3c48f08212f9627e876697c703e41bf4be18a0618f25efc24906f92f76471841097b721644734bc78012087c5e34bd98d8e01ea5ebc4a3082d2f562268bc497a7201440582f50b9201ea496c31904192486496890b80ce242c4904bd1920e034c5e7c90500112f362d388089797036c5e4c009178f019c48289af123d2f16418882f00f52f0e387869a978310f42084bbf8a7619725dec50316792eee2d084f09773022c48489b112592ede496808a976b13b44014bb387a205525d8c1110cc12ebe12c879a975b0ecc5794bab97522bcc1d98ad497530e841d38ad8974f2e6c5c087a31715) (ReplayFast.packedGroup 6 0x1d2440885050ecd345605880af1a2934b650489bd0142034406b8bc89a3f0d2c454490993622422490c9210115345e07c864e9a230d0c1bf4cfd8ff61fdc2da858e98ef02bc05683b30742345c534490781aa0d8a09ec0d918ed01ae5428cfd115622cc4588a8d14ba29f468f8a69120e01ac5408d11152a34b409e8a589a5b1e8c3a480b1015e0234034821d181e2034544889d11aa21143c3823f049229841f68a6509421044474839701921a540be43ed87660d1420d8360827b33f44558a8d116229f45428749016202bc09e88451512227444f880d0fb234b209ecd391a222a5467e88b311562a3468f8a69116229f4483806b15021e8c5428749015e02ac3c38785047e146c69d820f053a0a6409e83ed1a5e29b43ec8a8887db02bc11f80ab150a33f44588a7d1a3e29a4483806b150222ac54687a30a3634ec107829d1a222a54048808f0cca29c42928a6d0fb221ec472413d827a0e241f64d3b8e9202c4055876b182213cc5368a890fb215fa69ccd11152a33f44558a8d1a3e29a44588a7d120e01ac54087a3150a1d2405880af015634ac3c38785047e2a2469c829d1142083c4068c0e9a731f645368d2f11d134ae42288e69a2333f44558a8d1a3e23e4534406b80d61e8454488ab151a308c47c8a94984702c40578c2280d722c453e88b314ba22ac54683b3150a02bc0558d2b041e08746888a5900d60a743e18a8880d7023c035823f04a609641648a6106fa119c234840f14c934ae3a480b1015e1da44068d2a9a67188c36e864a920f33f44598a5d150a22c453e8749016202bc46889071a572a2469988a09a230d0c53088a7015e02ac107821d06ba29643208259053a140c3e48a6c920f33f44688907016202bc048808f11022274544490799fa22ac54688b314ba22c453e8d1f14d20ecc20c806b00d211744688d11150a28244de80a11a5612845308343120d34ae6958a8119fa22ac54688b314ba22c453e8d1f14d20ecc20c88d11a222a143a480b1015e024404788e911ce211443d87870f0a228411f8d2f14da1f6452c821d04920da453080d9071e0e5c09e8a549a5f140c2928a710e161c0453a8a790c4a1a9c31e4d2b99fa22cc52e8d1f00d601a422e8d2b068629842508d289a5733f44558a8d116629744588a7d1a3e29a41d9841900d601a422e88d3150a1d24048806d06c2303410e8a7514b234a4204869f0d42238c37d870b0b5619ec27787c90f2934a669b88e69a3f33f44588a7d116629744558a8d150a28244de80b1015e0284048808f1a3e106446988d1088629941a28d111a52241c1db8a591512228444e87c31101241e3a488a906c60d8431486270c72036c10b821f00121d9c4828811120e247e48f80669a531d246948d2b11cd34a61a280af015a34a42338d2e9a6f217c5444d11816202bc3d08d109a530d143a480af015a10040ac8d291a5f13541cc836306c2036410e8a5507c22962694c8e30d3e349e6068a749a3f2a1467e88b114fa1d244598a5d115602bc0568d1f08ce135c1cc8d2f0922125c6958a6514c22114471834506fe349c45480ed1a52188c28d866514e134be54288b114fa1d244598a5d11562a3405880af015a02440478a9511ee2a2453c8d2f1a662a044408847113a23844678d358daa1d02699c7a10f821f0c5368a591a6308746084d2f816202bc05688a1113e233c42287410daa2382696cd0114d934ae24888e514ca0d1460688a914ea188c3858a709a531d2405880af101a2a24450885f0f421e145404d27951a29843a48a5d14ca0d146068a751152188c53880af015602343fa8d010b0e29b43378a5501b20e7c1be8365047e083c1f7829d0ad2333a68fc0af015a134a67eccfd14f22a4468f8d25915a348e47e8a8c9a3f02c4057806d00d6210468f8a8d117a3442690c6231a19347e5488cfd1a3323f453c4d05901e34063d78cfa99ff0d245e74cfd815e33f467f8a8c99fb2a446898d051a0202c4056874115221bec53a86ad19f92f3e4838bce9a0b340405880ad0e822a145488d050d5a29d437d8d1391e22a52682c6d51a2629c437b86670cd629d45368a550c4a34146868a7d116a2972689c0b1015e188c68c8a550cea29b46828a7d1a26203454488a10f6e34765408d1b8a4a192a68cc6231a1a297445a8a7d0e92203c326863f0ed2233407c80cd041e23fc20c8a6114d20f0c1ba4d01950a2a4450489bd014201b403486a50da61c9c6808a8d1a1629b4333867514e229543118cfd1a1a297445a8a7d0e92203c31e863f0a0a13f406b80d111521da446681fb05b62f2268bcd0f14c1343606c863e99fb2a4405880af0f4233f445a8a5d1a1a34564068d1191422a2267ec7a1015e33f2685c0b1015e342c3d087af151229f445088b5101a3442685ca851a16341453e8d13915a22d45468d119a1a2972687c49709a9343605780ad11fe29a446688f10832109454a84d309222992685c0b1015e203454488a1150a02c40578091011e22f45468d0514fa1edc45a87710f9e2a0452e889d14b21d3c4228881076e23a43c38785049214945308a71092e12843358a6914ca295420f8d09868a341e06c83629a0b1d24681c80f19f5340605788ab19ff22f44568cfd99ae2a2267dc5030ecd33e615482af0d161a240ae81610b1a16245e44987935e261a230c4ed0b8a)) (q (ReplayFast.packedGroup 6 0x1ea6ffc07700f211726fec7a30f1137ee24a810d072137e62e7861a9bef1d1c67d4df5874637ce1a5846906f9325e01f8c969be3219c6f7c4a311cd37b61978deb90ce227a6f4c62517c1379e25488e89bc70d141a18af09bb712a46d2c71511d13446524809e983b07143324bf58e8e1d245c4492b935e24aa4d2c4ed0b5524c64d789a4820304043938ddd151a047c3618a7912622a02506c7c1151124c647b8a9518a22a22080ccd9023e188c3238ddd0d8629e45468a7d0e4e282405089bd0d4a1e8c3a38a0d0cfe048c60e863d09fa18fc3c28c330f12193c325830717ea02d436f808b020224c44d3893c983b146c08f8ddd0d8629e460e8a6912062a3260ec11f1bba336432386c30d4a1c9c5468a79141a19ec33f86231bb62a343c080b1015e02b40558c1d0c7e378c31e80cd09e615fc3ef83e109ae13540a68da508a6119c0768a611a2229726f1cd6700d536fe1a28360983b0e6460e8da514c1283653e8de3152a1d1c3d187810c46191c50480b1015602840468069141a26f4048863d09e6140c27e8dbf14da15f461987890c9e152c11f80ed17ea00642778a610d4605ec6f2c4a1072d378e31186dd0c7a13cc3258dbf816202ac28d85251b7d377666c872700d201b435288ab0da622bc52e80b1015a1d0c33b8d2114a9342e43488e499b3342c54688ab19b1375610e8c1299b3342c54687271baa1c7c66c4d7f8e8e1e9c6cf4d0b94e237746858d7f152937863a788471b1d376e54a8ddb023d377e1a183a106fd366e6cd885700d5377608f8a711a162a546edc6c31bb323dc53c4d0b95121c9c6858d671b0631444728a81108a36bc3c2851b00d619726ebc51b01da1992685ca911baa2a2439380b1015a1a943a188e50cce21646858a6c9bab01a403686d29ba700640648d549b9f03643224dcd8032150408d86649ac335844014dc787c2133208fc727016202b4034806d023e1d0c3674dc3843a0d9263bc2530f2d047e53a806900da1a946e3811f14e2199c3688a6d0c4a373208fc11f151a01b403488ab0da1047e53a8dc70e4e01a403686a5023e1b9c37286e9152a31dc3684d878f9a22826aec7490ed10dee1bd878a98ef35744724c1d873231dc60e8a5c9abb361c33a8a6d1b863574544492f925e022a6c3c845117218ac3238a09016202ac05089bd14aa1a045448d8310be36bc5408d5f0c7a30343c2878701a213cc26d851b040200242bf890d0fb226b452c892f048e022a6aec84510be36bc6ae4d818a4a193a614c84510be36bc54087a90249047e6e38a750c56361c54a8647011a283435288f911e229a45488dcf0cea29546868d8114ba30a408f4dd188ce23826e7c6a514da373631e85031b2137161de83ad077229a45308c2914b9361e6e38a750c561c9c3528dcd1abe361c33a8dc514d93736034806d0da1372e3ab88a89b93217c476c49711d9371e034806d0d9d37164728a8910be34726c1c0b1015e1e846c14dc38f421ea45408c231511370600c81791aa936fe2be8a6c9b7b03b41bf4dbb8c5635aa6dcc3cf09a936de25088e69b6b10944664db3950a216444e4db184160b226d7c85f10b22a043a78a849b5b1f043e68a810e8e29f26d5c80d119936a63a38d3c9b4f21fc4014da5815e02b46874da38e9e1e126d0c34306c1367623388e69af3146c6b04d71843a303a393c06d00d235c439387010e161b3a393cd790e4e367453c4d9f843a1daa6ceca9511ee35d26cdc0b1015e227a6cbc7bf113d365640687669b2703641b24d8f84921e1a393cd790e4e35d26c5c3431151313610e83608e4f2a546b886f714ea18943938d790daa1a9405880af1b16297447c8a691b1e29841a186891152161c6c98a811b2e2a143a48a7d1b2a31345444d979af2365c6ccc8231511365e4018857151136563db8a889b271d1c6c8c8b114f9363e3528d8f1a1a29526c7c0ad0156363608883cd02a9362e4598d78983b02bc0568399074e30745344d7b82220552614c0af015a30a26bccd7100da01a436986f70da135c6048808d1ae22a5438d871d0e4e1b0c6bc8a9111e22a326b8c06d00d235c436986fb0da135c66b88d7b1adb35b40354d898c46346a6b8ca710d4a02b405587271ae2357c066814f1b0f295406c8d85916629726c1c89f1142217c4198a810f4629f26c0c623015e02b46b58d5f14c2036452e83c31966135c54a84531aff23c45484d7b94e235e45468d710c461b543528091011a29e438d890314d235ec52a8d6b1abe298406c8cb314b935ee05680ab029e03346af4d7994e202ac6b880ad1af2055452a86a51af535f621e84b09af335c453886a5015a02ac1cc88af14ba35ec52a814f07ce0f940668a591af229a26bdc8af1a4229726bcc8ab115a2a4453e842f043a0da26bbc51b0af935d64558a8c9ae31b546b84d73915e2a326b8c0ed14e235be311864c9adb359c5444d6b81f219326b4c0ed0c99359e05880af10b2208c44e4d658df61d026b1c6230c79358642287849abf188c31f4d5d824a2a026adc25f0f3d356612f879a9aaf16ac34d4d558b561a8a6a9c5ab0d41354642387849a9f188c35b863e9a9b1efc5444d4b86960dfa6a4c5250f11351e42387869a8b0f0c26b45018a021d9a6a1c62d179d350640788cc9a7f11a41bf4d3d84921e2269dc6b91a73189c3148bc89a5f) (ReplayFast.packedGroup 6 0x2d3a771c6d90dba2d32770cb7b16ba1b5c5b64edf86960df276ec2b7100d3b6e389871500293b662f785f90b053b5e1628bd29dab3b5455c83bf15353b561d683ab152d3b4e580880f15f93b461df804504f53b3e5c387b115a53b360de81ee9d970c5c18d820c9d9309743cf4ec7858a396c4024ec59cb6200a761c09d0bea202c51882c69d831f043ca4ebf8bf217d42784ebd808200f43304ebb8bf2152a6a3c74f1a8d3ae65b986a916c93ade237847f15e53ac67588eb59732203c5c34eb3838605ea758cb991d562e1a757cbf5101e1d9a756c9b513323aae3a487669d532e4c4078b809b532e1c5698b911b522c22753c0990e353a9604b80930e353a8e0e3811c9d43071c09040538156014a74fcaa501f22be2718c117072131ce19e82ef18830b8c4024a5192ee1aa45084a4d80ee05ea524c041007e1e7a324c8a90f1219241c04a45900628c44214a2d841228b2520c21d182928f657e83d5155128e61a283af189928d62d384f09463200c174880a945b0b9411a4a258436303a510c7a3188100764fc801c943b27845124a1993b2288250ac9d1143928065008a18942327a450a4a0b93fa28424f2ca05141526d64fa89b4936327744d849af939a26ba4d6c9c51359269e4f889a6933327b44cc4989939226224c1c9d5130525de4f289769453122c639409f9382027a4b4c9bf12d100ee014803a806326dc0184967803e259a4dcc02d1c61014e0148052809f00a4027405180520142024c0a30091011e05180468097028c025404980660122023c033008d012e019804a813f26e404f4015802a027a009c013013d0046008809e803b291400e4a25945a0072510ca250039287650e801c9433293400e4a15946a0072508ca490039282e528801c936b290400e49b1945200724d7ca19003926b6508801c934f28f400e4999947200724c4ca150039260e510801c92ef28c400e49699416007204ac0950039024e049801c8083010400e403f807e007201dc03b003900c6018801c92cf26d400e4097812e007201ec03d0039019e4bb8066801325dc004408b9332022a489c999122524564d38914921f269c4874957934e260a486c9ad121925464d68950923b26b448e435593620d524aac9b11311253e4d88956926726c44a74925935e2492494c9af12a90d564b48354924b259c1aa408b9266022a033c92900cd248e4918066922b24940334009922a0022489c9130011243e4878008921b24340044e9d8e9230326fbc7a51bed339600a8ce499c700546714bf1806e2fc2703c0411c0d373600a8dcc99d701046754905804a24126fec7471bf9335e0578cd6990f1d3c6434e3587ce38d2702c0411c093a6e1e68dfa9ae31e9c6b84c0980823022081c03502050c96053832483b702940ed41d9814a0762110c0250441088e0128222820b00d4082452b807214aa297c0390a5d14b601c852c8a0f009c2834c0b804e302a024c0210091011e01080468c1302a430446078152181a025c0210095037601180dc9c630b947184df9816237e2661c0411985339e0178ce699bb00bc66e4621816218822a5c0410a95151602085448a9301042a445478082151a28ac02f0a29014e01d80528c3702c430d461f8162187a30ec0b10c39039e01580e681d300ac074433d815e0cf219dc0af06750d06057834083db02b40f641f3815a07ca027c03b009d014601d805083df02b40f74bff80822ffa08dc03d0235047601e811c84cf00fc1334263807e098a090c03d02411446017851081d700ac075433f815e0cfa11ec02d047907c605681f084d300fc1344265807e099228bc02f0a2d144e01785128a3300bc28c423b805a08ea11bc02d046d08e60168238846b00b411a4e1b815a386a719c02b1c6526962e289a488c300bc2304e998cd21972482c7470ea21d4c0048223120a26bc4a64e9783421b4c74ac07908c93a4e02681549d23169434d4e8f8c1615f2746c5430f3d3a2e3a0873b03d61a02744c5251c913a1e0f484d69d0b079426b4e838bfa17bc44f4e81913217c44504e7f8b4a21ac4014e7d809a160a73dc5a50bfd39e602182a09cef0e7c5f14e758a76199c2bd4e738a761992738c6670cb939be02681569cdb08c41514e6b8ffe1a82734c1770821399e2098e65854a1fda731c18f09a139860db84109cbf070c2084e5d8c2e1d0272dc825104e01ea72cc2bd081d24ae495808a9caf16644014e5585d20b22729c6fb11d1394636a88e89c9f14947094da38a4a368a184c309060e0df2726c18b06c5392e4538380924f019c4cc89269c931b9c723c62b0c95391645187669c871ce44504e419132173c44f4e3f837a135271ec1e909a5242648480089c770bf417d837c9c730b0c2074e37819a0d8a71ac7db0cf2230a719c0c7032203a2718c209047538be026814c9c5b082c2074e2b809a1612714c23f0701389e12587530f0d38963ed866d1185388e162840e9c4314cc3304e1f841e0d8270ec1cd0255386e0db818f03dd38660f181770395385e0c784109c27384c3c24e158fb6230a709c8a30c9d32f630c889e97a7105c207819317a520fe41b8cbc907b20f403c883e92fb26bc4be4e1184b20e3a707c25919dd38361a5847f0801382e12f83969c1303e43284e078a8a17b42fd889a9c0b127c5ff4e03862e0b22700c6cb0d9a))) (q (q (ReplayFast.packedGroup 6 0x23a2868c78901ee3cb2867c00f001a002c3eb8c4d1311433606d90cb8a0a13f45e450c98c4635aa863c10d0299431610f8d5c905720b4415807aa18709243a8838101fa2432860c07700ea210285fc7ad0f1142f62928d16a1771f542c250b98a4e14a45dc445b88b2116c03d50b78d4e343285ac821112d42ce06c8640a16318642c150af89d6152a856c6190e8942ae0ca8414a15310441738416a14f0c040ff82b0a14b104420a83151ca9428e3b490a1914a0d8284fc1bd03d94276250840ea13729e400980111421426634f86a30342171c03d4bc7842e2f1a84bc74d068e22a284ac42506c5424e389887311dd42460df811a860b0dfc1828380a11f09641e9829ea11b033c1a48362a1170ed452050898026005401e508783d6055a842c19d08c5420e0d08462a10314443bf507f876e3d9283ec8570f2d41ee31588a898df18446375079898a32d283bc0a9014615645355075a02a2ac2839c6170e8941c60f583cd02ad41be2758510a0db3434554506b89a61cdc4505069866e134a833c6250d15419619b889ca0c707ac2684ced8dee33b2830c1f905a20aca82fc1fd0445417606c81289e8707ac7a1505b8d7a1aec78a4f43879a3d0a82cc3b11a0d415e2f5861ca0ab157c2758512926b03647c746f3926a1bca829c4ef0be61512828c7571219413e4a381daa09b22ac5ce504b8e061bfc7b65049819a1902823c80d1ec541160198037146e410e10e827699b302b40588cd90e8141067c6821d14f540fe27f85508e4f40fc05680b10e4e1d126c6c1eb0cd63632676cced0d8640ec34f81e302f6032464740c38c4a0d140698161018540fe05680b10e8540f648c804885f709ec13b82fb064940ee36190398dee1cfa81bc6910d1205840ae86ab17913f0e1a284231f8540d61a28f251ee60d945e8891e9feb257405d8ff4a0670edc1d78b32a063199c5df502f8a4a40b63c288a30c950bfe17f830704f140ae3a982430f0d40a627685c50a25409e2928550a04b2474491502391622e92810c6250c79407e3aa890ca03b147480842fd85fa09e280dc42520330d1480a50178c46305a80ac3b51a0d404e4568b80a02318b4325500f82a605540cb81f0a01b188c325500b8cda2efa7e3c3b5120e3f1a804c5f30b55400e801869aa00f2e543a48b82a00b01142aa500383861a82800c2610f3d3ffe12d838e9ffb092476f4e4d868a39327fdc7bb19353fe63a6874b0b822f227fbc42306c539362118e4c9feb0acc2024ff384220d92483c3450846241a7f8c0470aad3fbe15288049fdb120c2408bb69fd706f438d4fe99036289278fc34b1e3d3f9e076865e9fcb170c30d4fe389fe15627f0ca5d0022005400989ae9fbf16444c68067140e00227eec8ad146d3f6e4568b609fb306a405d81649faf1d1c3d3876a9fab004c4c44fd38026282a7e8c0b50c5e19327e7c33711413f364238b8c9f9736fc7928fc984222f227e3cf2512153f164568b869f87036c1b34fc18ce23cca7dfc6790f8a230a7dec8ad16dd3eee3ea88c29f7329045b74fb78bce192a7dac81b10322f227d9c8ad16553ec64568aa89f5f1d245734fad81ae04b27d5c5030aa93ea63e08c9a9f4f14ec3cf4fa58e9a1d2c4844fa3908e2dca7d0c7cd11313e7e313862912113e7610582c69f370f9433888c31d36044432f866107220e4c38487910926004c1324f998c462d727cbcb3708d22c227cac11119713e4e36e8d6e997319bc65c4f9184be150c7b64f8f8a0619027c6c0a3014e09ea7c5c5030f6618f44518c109f130bfc18382729f0f18f47c2c4e111513e0e46a869f1eff10647bf4f818c52034c31f44f98c4e13e431e4f7f82b210027bec5030edd3dee3a48b549ef3140c3224f7783520dfa7bac2bb10093dce1a284231ee3036c1b14f6f837a134a7b6c015002200fa7b5c04504f13da63028f67808a15627b2c21d1b7d3d8e10e876e9ec317d44d24f5f8a062b6a303c98f0c0d3bc63558ef09ebb14ec3e08f5b90ae1e527acc8b1170d3d5e4588b609eab0edc792c3451e493d4e4588b6a9ea30d9431cc8a30c721daa7a7c211043234e27a6c8ab16d13d2e3538f498c4a34327a3c6270c522f3a7a2c7b318213d0e08881509e83036454b4f3f8c66243279ec81f00ce268a79dca7f1476248279cc5f91d361c6279bc7b5167d3cd60eb812a9e67044432f4f318eaa3cbe31888a89e5b091c1218bb89e5720cc44b4f29879a3c9e08883909e4b108410c836092f325f44bc4f2399f20ffa790c52516893c7e23f837e9e3b17ec2a24f1b8f6e2e7a78cc5ed0c353c5e3df8b809e2b120c24089209e271d24454441d8faa2e7a170c21b083a0c8c15482e09e2320346b84f0f81da0e42786c16117913c2e2e0891e9dff1a2c77f86889e132dbc5a886d716c129d653a80150022004c4bb4f078a0e00244bd4f05868a22a2781c85f17393c0667c87f69dff192c3268efb035222a40b183471dfb24344a042e190260b8277dc7470e9a3bea77cc74d0e961d1c01c863d1abe140c0698ef89df700e42f08ef98a5a00244c24ef791562d6a77ac7bf16cd3bce35a8ef18a0a18f2777c90d13153bb656f86d715b93bae20c8dbe9dd318943264ee79dce0eec1d98ab69dcf2af41db8ad89dcb3b941d583b715a93b9655b83a115713b8e20d8a389dc33b847718b5f0dce) (ReplayFast.packedGroup 6 0x27644e8839b0686451450086c301b2048c0378d070c7e106c3118983143a1bdc34f817703da455c4d886672075455e7bc8f0aa2ab119420851538be2027a8a8c00f001a002c8808a0b12da240c4ec514f81b204b28a6c6d71ad5452606c8126a28b10bc683510192da2764005800d001e22ac500842f13a20d0c1cd8d069f6b1f54880496d801e0034005896d13fa44fc7da89ed12da22b44fe4fb5801a002c007896d13fa22bc4d789d1228a27141f2914913ba3ed44e4914b9baa0072843c677210d3ed62818343137e26dc00f839d043a1ecc6088dc31ec61d343a580db01a63ed28a4c3e5001e003400586791f7600728a2c9d1001a002c007896d13fa22bc8a289aea28f03646e1514593f229444e483e31bab1f5c8754a5181b237524b6ca51140a003c006800b12da273445991449d5b098c3cb4dbd84c61e7a6d2c80f1d5925b66d289d114a22814007800d001636f44b6914591e2280289bc219121525ce426892a92db003c006800b13123c2c1f988f112e625b410e87b107420d0c259836506c2062421d82d705be09ec7b1850312320364024497387420d0c10e87b1226e0d944b98360a26f08744db801f1ec61da41b284e10e9a2f424b9c189096626fc4db801f05be10ec4b989270b7e1dac3a6874b17a144b605b8162890f121c07a837ea20300bc01486190cce16126ded12d04d627441d083431b4a2944502800f001a002c50084431b7a26b44fc913722021b0c47b89e8a20303644df89b7001e003400f800b11aa22c4406882313da27d43a488a90c4628748808d01218a1da46978363042e3e7c7a3891b228a247a880c02f0052003c006800b0f421ebc3d19101136144de007800d001625dc31288b113da451c46a8823226d451e06c806f00e64494367514580960614096514181b226fc00f8d0d0c8206342de9121887624544b84f0b916227b26dec00f001a002c1f0801d1b4a110c014800d005a0ce48758c5f05321f0c24682689b4b27445288a05005600a4007800d001627541a5847f1b4a28048a08a0b116626bc78583a1138a23dc4f481eb224227241f08dbd02994486005800d001e280445889ed1e1627145028a0b116626bc1d088f713d211fc1a589bf136e007c3d8821d06ca0dfc1be863901da090445491210e96277481a85031f16450e2e0876e9e17003c006800b1416280450283ad001a002c00788b3135e11fc1a588b113da03644fc837d06ca08fc4df89b70052003c006801f001600b40fb821f043a272419c829d0f421f643e189dd134e140c3a386410c8a1d9c7b98f471e154506005800d001e369489fc8ab1401421e1f2908693c3003c006800b0cd219dc33989e1135a2774872c503027936964ea8a5113a2369487289cd225a22bc4fe512d94a223c450250e5940a003c006800b21ca44664788a0aa1cb4464502847f0696003c006800b21ca19a433b89e117c626b2872d11906964394007800d00160f8c4c49119115a29044f650e5884a230c86790e4a10f00ac0149086a23300ac0148399073e0e844e289fd222b19dc8434da594a2281447989e894a32744007800d001636948969115140244fc23384910932126c04f87130e1e1c144bb8a5113c218ac005800d001e28044ea834b0daa26fc4db801f1d8627d488c89fd115e26bc2128f22a23327a4005800d001e446289fcda511cd44ee26e858ea22b27446d2912d001e003400588b31162239c4d789ed0922126424d8343222a027c76191379e2627d2896cda511c944ae07f864c9b4b2744895849b1b4a44e44e6800f001a002c89b8a0b13d222cc88cc8fd140110e648a897108713696007800d001644ac24d91191b4a2872400c1770d46200420b511993a244ac8969118a2731c1c4745119801e0034005913714160e841a1849b00de00ac0148073227227140ef88e90e0e1c440e3814d07c2262489d8a01116227b436791190f6208743b48361101a44f620c88d4a27723f44f45139893623a436a8d6aa26f126c007800d001623a436a8715038e06f44f09137219226b289bc02b00520f940a6513581b24252896d12b225a44ce24d88e8a25b003c006800b0e221c54896512ba26644aa88ac00f001a002c3128623222944ce007800b001a219c00e5131892244be221840ea25b25dc31589e0a257027c006800f0016219400e5129887a103a893c31106794496007800d00161a9436189772247189431f5121805600a40f58675029d447e2db85b91ac544760c681891abd446e337865ea233003c006800b0e921d1c4da886913e1445e1f08ecca22b28743858976a0af07ac39f87410cea415a889c875013d444612a84930729443e10f842b06c144361618804a21711d41be51098ec21902883c63b06c944163d890fc8ebb22a43ae863ca2070d943b28644a20327c47d4853b110a15fa87fc49718d943f610e8d5ca1f707ac26a50eb805200b487550f98c32161287bc7b121eb08743b450f38e0a2fda878c02b005207840e2814ca1df239c474886710ca43b6383809ea1d70ce415150e990ce219404f50e78f2a1e6c4318262a1cb003c006800b0039438e3a5874d179d4386007800d00161efc3eb89a71afe262286fc24904e5437647387150e26126404f50db903643663a5874d1791435e19c801ca19f1f2c86789eca1ab208c40150d38922)) (q (ReplayFast.packedGroup 6 0x43a447550e1801e002c006802900de28646c689ad077e45bc4f687b111e2280445989af043a03641b28369114a229c1a2876905be45026e4c00d001e002c48e8a1900de1c046e44fb5801e002c006806f123a28643348fb5079e4384461491d80de45bc4f6800f001a002c48e8a0111fe23d44fe8a050cd23ed445789dd135e10bc8e58989075e31348e3834501b2260c4e283d512d9472e03783d323931f5c46151c7a2de370c4f6491da38e247450251c7990643cc8b0510d90da44328e2c86911cd470e4c891c1808a3d9c89b8554a37f215c40151bd837e04728ddc8850e8146e63e18ca69b871ecc6e1442b8856087c1b451b78a4a46d631586d70c9546ce386865ea363151c33251af81ee46ba0dac15f08da06d28d7c6e91add46a68b7802f005246a28d6c7a70a4a140c80251ab8c3242ea8d4c57d0b0218643ef5189808a46228d3c313082d4696037800d013204648ac51a382320e5a8d0c0d906d1035621b80d506d138ee47388e9038e38ea8cfc7d921d527c64f88264a33b1adc690519b8fb200728c0c06f092e328c8c081c707214606037849719460e3c473831b230146660bd869e93e30c6c4f851978c4a4656356863ca31b18ac8c650e193ba003c005800d115e26bc8b789ed0a0643826e1c21d1b862294608514b801e0034005914aa32713dc3a5876aa32326dc00f8349231f0d1c5e75161a2c201ba8c6c6e70c99462e3088896924b18dc45480b903f624928c4c51f0aa9461e85989ac92db01bc25088e7071e23a418d896ca1c3438400e518581da119c1c851838c561b5c326515d8c46360271dc00d1c7645728c0c5fd013d45fe281917d8d6e358a8bdc5a510b6200a847c7c7211d45e631188a8a2ef04443358660a2eb188c327516f801e0034005916f003945ce34d85fd100545c6437870f11dd45be007800d001622b450588b1140201bc47f88fd11e228644f48a0522db125c877516b892e320a8b4c0d91ff1459e1e6811119514596088866b191d458e25088eea2c3129c254809ea2bf0c64132515d863609928adc3cd03d613328acc265072d455e0f1873ca2a7125c473515181b226b2100c20103ee0d8289cc34f0c5222a289bc5db0c11444e4598a00a1f313d45e450f18a0634044518640a1db25b44754d35839a34d24e6c6a50e7525b638290ec80df01bc4e6896d13b2003c006800b116622bc50088ff14153fe631286ad0c7d2f5e12b879c80e31f0c3cb406f92da276403789e90016003c0068bd700e134fe1a1839b1a7d3f26161841697af25b44ec806f13d201ce481835e80e32404500406f80de2714007800d001601c450e8073140a1c045eb89f921d2239271dc87322252f5e335802b00520784087814e80e725b44ec800b001a003c03988f5140101ce0398a0512da24744ec49f1862620124e8c66b0cbd2706161880a923b23e41afc8ab13f9085618e84ae80e701bc4e2800b001e00340388a1d0cd61c0447288e9063a01cc10a8137021e454c3a142158cd627040158029029e198c0f08bfe80e701bc4e2800b001e003487890e9003901c603988ab00e107661618bd680e3003c006800b140225b44ec842f00e6003c006800b00de2714323867700e20f9c4c489d106860e6c4568c4d13d901ce4e886470e3e01bc4e2834312da27641cd800f001a002c50580730cea277487c8a0513e2355c239821508e238ec7e481d9128e252448e835e9f93003c006800b096e106c4fc9139130511ce1a1839b08e603fc1bf421592da27644e8839b0686003c006800b1416191c03789c500e619d487c8a0513e2355c4ee8623137e26dc10a891b176e1484325864f0bba03f42a885570a0613fc27a804713da3f241b0842f116228027e4c9bf136e007c785c2191f9108564b689d913a20e6c1a1800f001a002c505864700de2714039867521f228144f88d5713ba188c4df89b7003e0d7c48c891d12561484325864f0bba03f42a884ff09ea248c484842b042a0d826abc42d1ee10d7e31189bf001e003400f800b1aae10bc2158a01121613fc32080d306be3fe478549f193ba003c3d087a913e227e442f87950a8a440638288e49aaf0d8c1b080d3137e26dc00f91011212084410a80471aad44064df801f09ea14746b185510aaa16e489b8046a1f3003c006800b141625b447c89d89fc71bbc290864a9aaf242c88f8fe280e7003c006800b141625b44ec807313da1d6e45888ff140101ce1ab896d00de2714323807107d6003c006800b1416355c4e8834312da27641cd807306c20d94215842d01a63fe43ad850313b91d6e007800d00161d6c00e4ff9937e26dc00f8d630ede3fe43b54d57801e003400587af13f21d6c4d8407393a20d0c311807311511d6e01780290fb243e2039c217043e09ac311806f137e26dc0178029001e003400f800b0ec21d1c3a5875b0c8227c406d80d312122f3c48d891f008e447c2ac89b10f92161430c801c80e300ac014800b02a6055c0dc812080df27441a1896d001e00340059101141645444f48d570d4a0d5c4ec807100de003c006800b11f223fc4fc8a05140201cc22e9139a1e637c404f84a5227101ce007800d001601cc46a89771162208c4f68e9d13e9355e007800d0016455c7a4897680e71bec361800f00e62354472882310ca355a8abd15113d2002c006800f12da) (q (ReplayFast.packedGroup 6 0x43a633e804f0afd438618e84b1013621f286ec5d5034201ea79fc6311e7d39d60c7817c8f3b18643e08a610a76199c73a90e121d2437428b84610ba61e748758f910e061cf40dc8662a1d7218437f85fe8f3b218c3ce830d113543a68708a610f8214ec33386191cea437466e50e194c21f0429d86670c3243742c18ffb18321e6c4318f910e06198c0878115009e094c01d50dd80361e5432e879b10c6360a867c351115142663e1908984ae1e5a280c8190a01421e29a879aa0971c54899501190ea3f5e24c88e69f2329840098011002a28527c4c33911413db676b8b3511f22e9276bc8f11d8f23fc59b4ec5a2720d3448649a380ce268c40e4ebd8ebe4282752ca550026005400889ac9cb70d0c6584e3b86860e6c1be4e0196a63ff45874dd589b64042005c00b2131116e005845a9b07002c8254d6580164222415c00b105534d60058f9099d3002c7b64c8d80163b1a627c00b1dad0256005809497b3002c7524bd580163b12049c00b012500f6005803c812f002c04b403f801600fa5e9c00b1d79010600580409493002c524483f801620fa5e3c00b1c012f160058bd2940b002c72d49fd801633a24fcc00b191927d60058c4e93db002c5ec407b801601ea4f4c00b178927860058bd493bb360c54449d9816202b46b249d5832605ea4e2c2e5058d26fe0cb84d2936f066c0f74995874236824bbc50509fa2f1a4b6c8570f31164e61985270b2613a248ec6190f8215fa2f2c64f0bca1932037cc0f144a01ba1afc2471f121e1a093c0f70c9a069c093409f8c9a34d40934073843601be1098bc8805f188c320821d005213f41b28369114a0d2488e8769121a0b7c491402d8796122c708402b801600fc01e8343068a28546f289828053085c1a38364803f125c007c3cb0729003607c81268017002c006800f00de00ac0168a05138a282c47c89f91432007c1e5919e803f0034005800f123a00b450289c5141600ac47b89e913f218648b789ed0052269c3d1874700e6191c4c4801f2352146c75d87850e762364361864b0c4a25da00fc00d0016003c48e802d140a271450588b3135e45bc4f68029134e0edc6b8821d1fae16fc47b89e9005601cc4df801f0cea26b406c84fd06ca0da48c8911d05be247a014c91d06be01bc039802d140a00ac48e916f13da00bc014800f001a002c47c88f713f228644f486190f8222cc2bf89af0a72188c4b6886310ae1e4c04f89f5092a1d241cb88a9037e0d14514898292db0034005800f123a00b450288f9143222cc4d788f713d200ac4fc861922de27b465e8897067220344118989220a27d2016c06f001e0034005896d005a27a44e28a0b120627e487f8a18805b00b448e496d923a25b4016c35f00de003c006800b005a27e48b68a1892db01bc0398647001e003400589e9138a282c481896d13f228641e683cb1946125c75188e7072e219c132402b93ba45bc4f6800f001a002c4e28a0b00e6140c311891d00de00ac320802d143222cc1e69151135d00b64fc88f91206281401689e88057003c006800b138a282c4fc896d13d200ac4ec88f9140a00b6879916121dd00ae007800d00162714505896d22de27b403985030c4624744599181135e28148c3800d0016003c48e88b3135e27a44fc802b005207ac0a680ed005a26544c4402d80de00a4016833905320e3426a4995a2de27b4007800d0016271450587af00e6140c311891d118a26dc00f821d076e3d8c8c98c111b8622943a680d301b6243c3ae89950b82463435f496d801e0034005890311ee25b24e2c8ab123925b650c918114092476007800d0016280448e89d911fe24044fe89e9138a19cc4b649c5938a25b64ee800f001a002c0378a01123a276447f89fd12da0f4c4c483c9135e0f544d6839922de27b44e4c0d91b852716005800d001e280448e89d9120227a447f89fd13f200bc01491aa92db002c006800f140224744ec890113d223fc4fe89f9115e26bc4b683b1075e27144e48677239525b6006800b001e280448e89d911fe27f445789af120227a447a8a0512da27541a2842f13f245bc4f690cf13c2230a48ec00b001a003c500916f13da01bc48e8a0511e223cc4fe89f913d20f3c8a59087115e26244d689af076a03646e189b11b9319cc7dd491d801e0034005801d123a27a48b6806e923b01bc24b800b001a003c50088fd13fa27e41e78dd5071e38ec1c8407380de003c006800b143a24744f489f900e6280447e890111e627f450c8a05079e125c87090e911cd01ce005800f001a287448e89e91b9201cc4ec4dc98016003c0068a1d13f224744f4806f1156282c47b8a0519461c5487490dc923b003c006800b003a45bc4f6806f0052003c006800b005a247450c8d8d135a37244e483cb06723754875919f0532282c3e189dd04aa269c3a390e1013e1bfc87684670916125c4ea8a0511e2280445989af068a036445486251a0244944bb880d1f0543b6006800f0016247450c806f1b9227241e590e1005200b419c829904aa37545059141140223c450290e921d94506006800f0016247450c806f1b9227241e5833909aa07341c880ed005237545058d8d135a22cc4d783b92291438603784951f6b04641c84dc9801e002c006891d04d63ed45058dc921c228126e4c00d001e002c48e8a1900de1c0424b8dc9234a) (ReplayFast.packedGroup 6 0xf0c24b838e94130d2c61649dd88fe3b7a393c42f023f0e6c6d04069823e01a4548472189da1442302c4a1071d122608883c7072501a60348d9083a300640bd411f80d229f408f8d2514f1040606c839f06c502462a887211a35023e23a8e3a811b0b6c16b827280d304040348dd9152a023c046809103a21c9c7f08a891b2e18143eb848915011c9e457806883a322ac034410180d2282439340b1841208da057c111196502ae162880480d32a346ec8a9500d21e844ee8a0c80d32a340348a91023e3462034ca8d00d22a22050c251071d01b600b80e880d711a46a540699bb22a5405880af011e02340488d67150a01a45408c2310be1f0c44e8a59101a22cc87e8fe080d301a453687811bb22a546b38a850e921d6408080b1015e02ac047808d012201b4459806b1fc2028428d81d10a661e1428b88450b0a22743ec880d0911028605880ab0b0615f43ec84f31b3e2962034cdd9152a359c54287490142295408f8a79011e023404888b300d63f840348c11043a29641f0890314d128363028a889413376454a8db3151126f634c841092eb2164301c49111cd02863ac860302022a246ec8a950c060284540874711562a346e287a31ace02c4055897514da26f43b3806b09e616143ec8a591ae236124dec08f011a02444068d1511aa1f64459841914b23f8410e91a092eb180c0508a810e8e22ac5468dc5011e02340488d010a06203446a88b3083246947f046039512028454087471bb22a5454886031b6642bc302cdd9152a1d6405880af113e216466b4603823e348c53c44899ae229620e8ca710c46146c08f8a79011e02340488a710a96192c277914a814302845368a0d03a1075e722863c83a307440508a6d1bb22a5409187591a6e075a167c01b0a2d075e08f80b1015601b43ca8c9b0a6a19fc28b858483ab0d0c1c041d19bb2074454a40a19512376454a8d97151a217c0ea811f14f2028405880af113e22743e1880d14b20efc0228277043634042818f69238d07566ec8a950f5e2a340e8cd97151102866ec8a95047e02843d08d370f2d02866948a6114ba047c53c8d7314da08fc8e6879f0f2e146c54487c30f7e29645468241048a01142ab85550c06181427b80a103a204aa050ca09014226f407a80f11771074608f8a79008a376450480a1137a075c0e881d5176e022c485890912ea086c078834f1da204a41bf82d7059e02dc2018488a3a71d340fb8768a39b376469b8a949a9b006c2a24d299bb22a5469b8d29151a08fc6a687969a5347345348dd9152a125c69451d1868a451a8e7c49719dd473608f890314f135ce6ec8a95047e31845444a5d873e0eb46b98a5c98c3217c6305181841e364a6ecd181151a047c6ec4e77868639da8c0c727023e23cc53c50af8f421f5467d8a6c9fe320343b44ddd823a44926d7d0bb215e160a6d6c7470f0d34b611e820c9a3b1d1c3d38d8e9a270a8c1508cd9840e08ea532c4ef0a8d1c9e4558a908bc7005c0bd411f94ca2a4408f85e3152a23c43938677151930a635d84ff0c7902b6066863e80d302b4055806902ae055406280e898170e9c1c145e38bc62a224ecc9191fe1178e6148cd9023e1c9c33a8a6d0bc6276454087b714fa140c6b149d98bc6047c393867514da27646054c2994ca2a4405880ad0d4a46043a04c0b815e02c444e880d1bee1dc453e49d9823e1c9c33a8a6d19b214942f187a1108a36bc3c245e399b2047c3938677151a19d453680b1015e30a444f411f94ca2a440578d130c8e1c9c68e8a8d0d0223c45448a95023e2a043e0885f1979047e52a8a651522347454688f1152a2a2468987270c8e1a04047808d0122047c3d087cd1b5a1f6453e8a591b66303c3b38a25042613f42828d2d1ff2357c53a86a513b1047e52a8a651522347454688f1152a23fc5348a890e4e344c32386810a9a188c05880af015a32f4450884510b236bc4068a8519ae1d646ee87410d4a047c3428ca314c235ac31e87f50bc6302a6eeca65152234745468a8911e22a5405787271a26191c34088ff14d232f405888a1101a02b48c088e31b37134c20c88cc9a3b1c9c6898623016202b46ee86730e8229b436a8a89239a366c68e4d97816202bc42f8d96a39b344c52a86730f961f5c3df8a6d14fa29648d68a809aeb082c20b499b874a0d0c6ba46f5922e266c37a516d81ee1bc43264fb78bd23eda689ca711a2645b454651c791461d2c3a68d2d0c81344e5328a9119b2344a6ccc20f181d35d623a8be29adb169c34d4d27858e202a532ca650e4e36640354baf8f7a2eba532cd751b220244047808d238e23546b68a9511f229a42298fe1088629941a280af01622a2444e80b1015a471c3a0872700d6215c54087471a4e1bdc8bc8a709adb35b439351cb8b0e1a6a8e3c6c3023d46a63d78c10a34b341c06c8cbaa33f06341b14289872e0a241c8519182f210528c3c80f0ed1051e0a380eaa303023c04680910d6e1ab453c86fb14e9452e36a86d7229545be0bc86a09b6702c4057880d101e36ca8b6c6690e4d3366538870119b145863568d0ca2bf38b41314ff3868e3fca8a8c15702aa0314090514b8d3629d28a4c583215e16128a0c339113144961c9915f072143be00c80e6a1db0b144044447888a111c03d492d8ffa0bcc4968bc4a1a340b4325865110a2228c316862f21a1))))) (q (q (q (ReplayFast.packedGroup 6 0x1f5430c8fbb07ca484a915c8af11562bb49148aef0e0a239c7f0830f15d21f5465e522980d219cc47a8ad915d21f547dd8cbd07ca0f8c198804f1db23f82913c7390daa22bc31188ab15da22b457192271b122b9460b88af0f2a1efc57452278a061b5431192271a362b92913c5fd24163f8437e8adf244b1ab46b1520b90c62ba2904c707039206f457788f515b22ba41f18c808e7301a445788ab15da22b4571920915de23d456c8ae9242a2b6c905921d15ca1efc3cb92250f662adc8a083e30672094c461889f0cee1ce402884d705460bd411d5225915e22b457188ab15da482457788f515b22ba490a8adb243a2b9490587bf0f2a140c3118647243218f43a486a50d5a2b9c56f869b24471694910c5a70a89487628186230e8e486e3d292198ece231c31e520b915a22bc571921515b62114905921d24321804446921b115a22bc571921515b6140c4318fe103c613541f283e315322adc3d98f66a43301a445788ad15c6485456d8503243222f433b88c100a248840f192170e81488656d921d108a3f8477d886306220a845728cd1243f1494657521d908a218490dd20f15c94866281873b242f1a946b1521580d21f5430c86731f761cec1f283e32427013c908d0bb0b0613ac66e520b915e22b4571831d24163f8424a848f15aa2b5c1a588af0c4622b4571921115ce215c6588ae4a42322bc4568f1315c5482e42288610be22b949058adb241f1494906c7a5195d482e3398fbb09821d0a903c7d5240d4826457862311d223949028ae8a40f19cc2bd5205863a22bc4568ae312c6217c432920397ea3f8425284a924032b5c8ffcd1f15a947f656b834b15a947ee2e385aaa3f32c5410e8abaa3ef1a8c34d819502f547d632e91ef0cbd47ce03a86d2a3e303240bd51ef80d223a47a788e4a3db01a40088d64a3d71d1c3c287a7159947a635b86ad16bd479e08580e902ad15862b085670bad47965c08b8b23c737dc5a251e18c4e085c5e551dfa3ae1a8c34d819523b7173436951d78bd6170c30f51a188c21a8c34d81950ba21b4a8a3c255071d07ce0f881f3032e01340a950af80d20b0c5e25095833a11927f4c8ab215e2de45c788ad170a1d1c5478a4b115e2bb48268fe911ce23a42fe88670daa468484c8b5b038e06f438881c30c462dac3538d891692451c84a8d0d1abe358c7c08ab3019a036c4bb867906c20e640a85095915642640e181c7115e2bb41a18345160e2c7c84a839123ab0f4c20b820b04c9451e311841908223c1458f4fe991562de44568b85115e2bb445c8fe914f2451c8e391d5166a126484c886523b623928ead1c706861d1c20d8b1f0946426443288e50e2645e45ad5147915e22ac57688b9115a2e145bc8fe914f20d0c8a38b9723ae239418e88652132126c0e28b35073647645ad865f0ce247528eec74722f1475e3a381c923ae42648edc71316b647663118e5aa3af1b541a18467151e292c4ff8df1163e45e45ad870b16d61a9c3128f22a28f22e445688ab170a2de47f48a79115e2bb44b188590392451c84c8df10932475c59a51478daa22bc4558aed115a2e148de85f516b6200c4068d89228d475e4b181c910b20d0c259839b0956027418a8805101a35c456887d71bda37e471a91d59a0e2aca7f4c46711562a3c52589ff115e2bb42548497094e128484c8b35163e219420d8fe9068a23945ad86d50e1e17d43118b6b0d4e3c8c1ff8b97054a202a8e6c4a72295471e24d84a5166a106c58f51bd8e26469643788e4a34322ac4748f3b0e2a42628a5c87111cd451e5a490c9156638d46b88ad0a28b0c7443d51118e26431629b865ca1730d0c5f150af91562e3c85790b911ca0c7486290fd9f3a4262862d0b911ca211423388ab1ed22d6c4578aed115a2e1445c849b095206ec2528b3514f2378c1cd90c517c62aca862c7470cee1d0c8628b490a4a1e943c250c58c322e7285cc8ab1ed22d6c31188ad170a1d1c4578aed0e0a072484c84a70946378c45450af9156239c47487050e0e42644338b9ca13301a400980150022280284ac0690daa22ac5ad8623171e22b41c7839707a6230445f83d5009e3a8c68d8019169242462a590378b02160c2e585169ed33da46414fe98e2622ac4728f9d90ca2e727b4c0690cd21c0432f88e50cba3d3e0e28bfe9e771c4c4744f2d809a0a8a77fc04d05413bee18d8a689df3046432f4a6980d229a2768c80f16aa21645ab4ec580d21c5476d801300223e4401f803d072d3b0e0ac84169d5f188c77c4e45876a451a6ecc3b91a0d37163f38eae90f3204c862487790ee027443c4db38c563bfa6d0c625206d365e4528ec480e700940394977804a25da6c8c039217136161a290949ae700947a74d67806e3cb26a8c3452269352e4f78f3a9a6f0ec48a24a258f4e2892694c4e71df534962fe8ec29a471d3c6a84d198f4e3fa268ac863213133a6434879e99af0f2c8884c9786263e72532c5f314c9271610489c4992303248484c2380d2004c0088015134d302647287bf0bf21e5254ac0690026004400a8a18952332445404a8d80d221cc6048a6d0f352a2606491bc950b217c5cd4a8180d2004400a8013149129f60e3839694f32c1c4558b0494e32b3c12c8b8c94db01a464b4a69802633a2530cba51f262d6a52ec6b71a19296610784f30efd29561a58380941b) (ReplayFast.packedGroup 6 0x21143b3880d21d2235422189f509722b5c30b874111421b540e3878f11c2492e1cb924a80bb22c4571873915d601743e08adb24ae20344118ae724c31d2468052578e7201743e08adb11622b8c281925724b61f0c029889d11aa0cc426484c50e821d1492e925f15ba1a0431190490299497e37f87031fc1497636a80ed0cae35bc56e525b80d2233c8328bc6a4af01a4447861713ea2354874c6a50d86495a02ec06911622b8c39c8aeb1ac220344fc88cf03d201744118add15ce188c3a490e90c32340456d50e98f2a146c3a086d50c9501766b0880d0f2a22c4571873915d630647d4854115b6140c3d7805d1b373aac5734d6180d2226444b83370c2e2f1c4fa88d480bb01a44118803112e170c2d489f500b91ce645788ad11562b8c576873915ce43a4574896315de35843df8f5b0a3623cc47a8d9b15c22b6456e8669242a230c56d83e507c6140c54c8ab724b31ecc8024115822a024a921c1c5019548e64068601112d36be6d7920580d20a4c0274d61915e358456e8d9b915e1ce457390e915d2258c57788ab240a2bb26b0c069115e1ce457390e915d2258c5778ae511562bb44568ae311e623d45708ad90cd2485432f865d1ac22b6c28d8a65101a281491c920d03d221143a1873f1016184444981a11b36332c9214fe58bd63f926b0c8af15b62b944568ae30f4a1ce457390e90e8e358292bc63d24ab189456f4d618cba146c5328d60a4a72b8c6fb8adaa4a31d1c3b3524b88fe2b521c2c47f06960e12920c8bd0e7543a645790e915d148ae1e7923ea1d322bc87488ab15da1ce4573924124562b8442c924791e62bba920c85d15d148fe0e381c907214826171833aa1d322bc4558aed24122ba4406924b0e722b9c40290e915de23d44798ad915c248ac185922d113248d645f84d4a41322bc4558aed21d22bbc91f873915ce22b4571920915ba23d44798ad915c22ba491586f706622b7c9168d9b1812124c5728ad50e8e303424692349b3722bc4558d9b15d948b6034873103d2281444e522784aa33ba05fc0bf02c5482645788ab15da43a45779205a412491a874c8af0e722b9c4558aed24822b8490988e7245a2b6c9258825244e481403487d503924904457873915ce22b424884991fc217e42f78e831a4a12fc19c801b1186145c33c90e8a44f22bc0e4924115c222ac5768713244d4936311862515ba1c2c56f524b839222bc39c8ae7100620142fa9243862a3f82916c8af2426239c6048ae503921b5439c8ae7115a2b8c6c48add0e263f8418a88051d8720346fb4c098f7e48f239cc8af0e723b0c9208ae1247e1b5457488ab15da22b4571880f24962b7460485fd10ce238c7f081bd119a240420c8ad9245a1342604c8af24962b7439c8ec324822b844558aed11ce07246049227a4863f82604c069115e1ce4761924115c21b5457487e711562bb445685f90bde30245728d89244e2b6c3ea889705de430403d85d30af615fc33c804f06724812925c8af0e723b0c9208ae115d222ac57687130e2a3f8443388e724871264902c90115b13b0e4578ae90e722394474885f10ca219c7f09205038a0704311862515ba2b7c32f86650d46318e3368a648e7322bc4558aed15de491c4578c6315ba3b0c39c4c63a49a490c76188af15d219b432f865d0a6e3f840dc924b18c62b82926c8af11562bb44568ae3101e1d2456d8503249a2b94927c7a50ecd493645688af15c62b6c28192431d862bbc57488ab15da1efc9258ae111ea482456c8add183219a47f0865d1186078c28d83e30e862adc30087b30aa1492e4578aef115623cc576524584a60a7a921c8af15de22ac57692471d8622bc57488ad15c6490c422886315ca491456d920d0a36149474c8adca48b22bc5748ec315de22ac57688ad242a4932921c8af15d23b0c57788ad15c61f9c9048add0cd2197428d924315ca211c9068adb0c321cec3ea8069113e225c19589fca48722bc57488ab15da22b4571880f0e9234547d48ab715b6140c3d987669d8701a44578aef15d21f9c4558aed115a4914761884715ca1efc3cb923d24860c349258899113e3904860873100f60bd4269924d91ea2b62925c8af15de22ac9238aeca48722bc455924315d93b0e45788ab15da3b0c921d247245722bc904924315ba1bfc7f04ec3a48a22bc4558aed115a2b8c407809911e62b84904922b15ba2b6c37b8adf1d8637dc5724ec3915e2ba43df8797247a0c4c761524984c21e5a922c8af11562bb4922924791e62b82922c5fd108a22bc904924315ba3f8437b8317063a2b7c761c8af0c4a48fc36a88ab15da22b4571880f0e92296c4e58a171e023b0c833523f915e22ac57686b7247d490e45792090e062b72920c8af1ed2482456e523f95c21ab49048adf0dee2b7291ec1c90f2e1e5491dc5f914d948e645788ab15da1a94356869b15bd48de178840ea46b0d2c56b52338a4a211c657523180d2169c2cf817102f201ec496809487f70fec2088ad6a45f211c68e52278c46227c3ea8d1b15b5484e4578ae89d873b0c56b520b8bfa1c1c4338fe0a413191c45788ab15da22b439c922715b6482491585fd1fc2482c9098aef10ce2ba2916c623079e0f9456a8d6b1531484e034867311ea2b6457487d50c323eec1f283e3009e36ba904c0690ce61c1c0de920915de23d456c8ae9215a)) (q (ReplayFast.packedGroup 6 0x4b563dd8a90a5a71134225807aa5a3122c1c752cf90b6217400852cd9006202418b885b1fa94b2e9658ac70f562df2965c7a30f622b22964cb850f622b42496cb770d4e2da2034c0691259437603490dc801701a4005445b80d2116a6c1c0691b0535960348d64905701a44154f9b80d23e6a69ac0691a6932360348c8c989f01a46274bd580d22f52009c069002500460348010802b01a400a4edb80d23b6a41fc069107d38160348e04978f01a45e34bc580d22f12502c069140933960348ce493fb01a44fe49f980d227e2675c06919d527d603489f493db01a44f6404f80d2013a028c06900a12ffe0348bfe80f701a403d49e980d227a24f0c06913c14b1e9628b8511562e0a962c8b1115a2e82961c73915d622d45c152c18c4e18a45f852bf80d2103c20882bd02e201ea95ec7a3043e303c16f8360a5771f0443092b98a721e6295bc06914d2004400a801300821e62630c85f18c21e5429c8a6ca56b1d1c3d187669af70f446bd51878e92461a959c2f104754ac61e88f269fa701a400a8fd29a2301a438787111a214abe03492af0e2a1c4c00852af80d21c5438980131db6282a956c8e71df60e5a955d0bf114a0e02954cafb04922dc2953c73f0e86173430e444780d2111a952c2f505e60dd2951c06913d22012950c65d0cca19bc08d529f80d201ec4f6859b0d353f5603480151fa93d3e03483930f363d3c3cb529d8bee1a8c61e869b253706548f85299973623f45ba529791fe2cc272fc1c91cbd4a5618d8262a527006400b851700f208ea948c80910060c5c163528f80d2004c008801513054a3659788f917294a2e7b68ba0a5132c2c47c8b1ca50f22cc58f50bf849242fa8e4c3e323914a162f984ef0b514a0e362869ea503006c2d182c8a4ff01a42cf807b0d8a05ac34f527d8f8e1e5a618c7c9186149ee08b8396845308a4765527990ea23ba8f8c1bf23e143ae2a1861121d549de3a38d00a4eb1edc3cb52738f5e140c2a8527182e21052937c7a315c949a637f90c4a4c7211c5734eff8fb23bfa926c3ad15a9492e0e481c10d3d482e124824b0441480e0f58742a3ff24a448f512d8d1e1a240d6912ca1d31ce457583fb15de43a457688ff11fa2b645748ae12416126c24c90f31fc143a61fd8aef11622b8c90191ff21d2239418e8ae910b2217c5fb8bf51fc2070425284a90d3e2b5c56a8adf24030d2c60650e995d21ce457583fb15de47fc9008ad5249a22c4571926309222b5c1a5924b104643a2931c73915d60fec57791ff24022b5492681c90daa22c45718ad912062b8487987011fc229b456e8df115ae0d2c45487470e92192c5728ae70a3633a2900c1c9092e129c56c8fe112061c1457051ffa40622c457183fb15de1ce457588e911ce17f4926884524d22b844818ad915d2219c42c885f1fc22fd457281c7037a1e8c9319201110e47fc46a844315ad48062698443240149b63ec88a0a4d3482c5744d699ad20e5a901cae900d2233c4588ae307f62bbc39c8aeb24d22b644818ae121e61b0c5e38adf0c4a482c93688e518a2219c42c9202a4db1c1c39488e31fc249ae195889ca4170fec57788e92416239a934c8d3119e22c457183fb15de1ce4575924b11d2239c2fe924d108a219c42c885f1fc22b945fa81c703861e8c2088ad723fe498e92e8396a49722c457183fb15de125c24d849109322b5456b8fe1069621945fb924d0bea200c874cf1315cd1bb639584d287f71ce4575805d91e223dc47c8aed15d22b8456c88b115c6017457287472496495c93188d50d4a1b0c56f862521d2130437688dd1152419c0ac83faa1d301a4925805d15ca498c46a8bc7066e134c23386ed80d2492c02e8ae524c623543618adf0c4a2f1c19b86a511622b8c39c8aeb0f461d1c52d89cb115243a431f850309fa02e456d861924b6228442287d91b5a238455b86ed0dd6359a931c06911622b8c39c8aeb0f461d1c52d89cb142e203441189f9119e2b9c0bf81e9108e1fd43fb8d2f1a02303c6d6878515b607dc16883010bc242b433a86671216247c54c8add176e3d1c8b6525780d2492c02e8ae524ae1b5493188d5104627e457381e9108e3744268526380d22f1c395925f866e135a92bd24b24ae01a44fc88cf03d21d0444984d6a4af01a492588d50d862f1c56f833709ae498c26787350e6e119c92d884517fe197456e92558dce2382925c06911622b8c39c8aeb00ba2b943d1844311a623444fa8ad70c2e492c0f184bd0992131c44e884524ae495456a838f24bb08fc6d6525591622b8c3a3834b08fe22a47c19254a4af211436a85fd1df60e3c56a847f11c1492e034844315ae27d430b88d111a622c4571873915d6017457287a30e821d1436a9257113a21142fe925f097236b4470925d047e492a92fc4d524c60c747f0525780d227d430b88d30e8a1d042218ad711a222c4571873915ca1d1c1988339098a497c56e862323fe48fc7f085fd0bea35842eb85730fc5017603488b115c60174431885710c22b9c7f0874903c6495c19b8887111a2f1c46a87410886131492f923f15ae499e56e8ad524cb188c68f525780ba218c4308fe103c6498c92b8adb0f82186445088d1119e134c0e48740a4c701a40f184d709aa234c4fa81c91cb9495e03488b115c61ce457587af0a06017443188611fc2078c42b8ae70e92) (q (ReplayFast.packedGroup 6 0x72434e89a50b3e0b1428888050f761f3443f5439863250de15f820ca86b128c2528012a863502c9e4801b0a2e118428a80790d3607240098a6d057e123425194310fb61f549f088b31a5950ce7548b9ca863072400984a3091a4a2ca17c6a1285b102446a540b8ee6502aa15c31d062a2012a14cad317462bbc1db8ad317222f7c584540b8036145c23080772816509e0e481c10d39502e00b940aa84b12a42538012a84706440bd5421a7ce2e72a06d3f5174650345d24d4996ba2e446a48b4aa48f491c570541f9a8e2e3aa0ec34518e1506e5c98b81173a2b344078f62a7931dcc9e4541982a605540cb80e8a82f1d3c3c354158c462d5aa09d41316ad4aa69548ac4a8272ba409e8aaea823188c587540f8ae6157c32e540d91fa2dea9e4d3c90136118400b801b0a2e01dca05c17b0d41502623086a0a80f2e645d28dc5170d50169f493fea8072dfc5a88b7d167e50062928d22a7ff1dac6e28ae7043a2b2a9fad3ff27ea2e829ffc8f111ee2de2945d39325154ff67588ba49f9b3f345ca53f996fe211c5be53c9a792006c9fc93fb8faa1f2c28a53f98ee64f2400d84f30f42145c230851500f2172c3e087d921da4fa404e86a10d36103437c870f0bfa4fe4106820f047a22cc9fd93f70ed62e129fdc76b170d4fe6133848b27e14fde47893f591e62dda9f9cb951b8a2e0a9f8c33b11394fbe5c28b8f15a235fc57653ed974a2d6c36e8b78a7ab4f545a853d3973e2d5c36e8b74a7934f4c45693c8a7d72e7c9f2cb8b1a8e2e4a790cf2117154f269e993c90036145c230851500f21f143ed93e4a7d32fd45bf874f16f94f96350840d27ca22bc11e53e5813a4f929f3cb9f11e62dd29f2c20d04ce122c9f1c8ab27c32e749efcb9f27bb23d459853dba7b62d729e9c77327a54f6e8be8b7aa7b32d6436e8b76a7a711849e953d78d6e2dd29eac6dd16dd4f4e34d86a10df2102446a93caa7a31adc5b753cf8e921daa9e4c77327914f361a18bdea7974a645ce53c98e1e4f1e230869aa78b1dcc28b53c38b9614429e0cbf106f94efe03d859f17a94ef64028825140a111c93853bb838a06fc20b53b9837e032409053b7971e1ab45b153b580ee01e423153b3843a0ebc13b53b18f4636b29d7c47b08fa2eda9d6c23307ae0dd29d5c24710961e1a9a0c1eb0cd60f649a084d718b60cc419b93a90e7e1d0c64c861700a601ec0cf8156a7531c0c37f933ea6830f6433581eb25d2113c30b90730e86437438186ff267e0cc426a934111394cfe009933ea74f172c2e88744a74b0cb49d1c49309a94e8619c87c305414e7e46a807911562e8c5a588b1170e1ebc4598aef059a1a945278a031526186c2f885eb10062e643a4939d8a0634bc8f0cc111f0219148f0863ca73722cc577539993da115436486c31452122c0bb84cf09a60f340f7539790b621748f65395913a225c18582e30f9e0cea9c9ced7166623d45d153919ac618f43128b4ca71f14242bf938d8b8613c2922c2272489326630c8c98a7170d4c4545389845e0dd29c3c65d0cbe150c08791eca70b1ef43cb4f0d82ba3c32982c53b26094e0e18c8262a70311842bf537f8e2a1c4c534537d8e0231429bdc10907e14de6254870711dd4dde0e184171cbe0b9c164534d84c20e5c9a6865b1d914ca69b98edb8e261c5476d81170022129c9564edba6e61c4c38a8edb11ce129c5404edba6e61c5443a885f1db64ca400e5375871a1e7a9b9cc9f11d223949b184a70952217c9949371802200729b7c1110cd6198c64188e509522ffa9b6c11126d70f341ca536990ce239a9b3c05105314d9612a8396a6c7129c2548014a6c309541ca535f8f8600729aec32d05314ae643992b8a6b7196c1cb5359821a0e52038c85f00e14d5e2a08040a6ab005400e534da6aa0e5c93d92fd269a00f29aac4a923454d067d69340a6a73bec3cd53518f7a1e6a9a7c119092a0e5a99bc543092a124c99b534d8a821e7a9a5c3cb18d54d262458410a68b09641e587c326894d1e4fa88d4a68b3d3c7075343861e22729a0c1c90bfa0c7499fc011002a27927d6c5fd03920c7400941d383a63eb299ec1170cc94cee24a8a6d0786124c99cd1ed07254cde009932aa66b21b443591eca667218443191eca663227c44b82ef067525464a88922a65f217c4754e659cca103a996c3c51c214cae2a0854300220102994c25f002621cc7465327833207b2992c0150022004c50e5323878a31aa990c90315294c7e008801300394c765928903169d4c6e47f8b8ea633098469a8664a62f219477d53158b2a17fc2e584f0a62711440f753118baa01ea89bc555226e1562987c3c5228d4c361df930b808a04a2984c79704c22a42983c2eb06794c163e48798a60717b42a253018676381a97fc261094e0e3a97ec87310ea47b297dc0530cf6054a93fc6fd24fd4be61f081eb02a14bde186833ca23f0f8c26784d10666066c03d4973909e25ca81fd11f207d4bd61e68ca8a5e71f0c7c452f18936239a977cdf111ce21948f652ed8cea12240888f271d3630fc53652eb8d5a1a3a974c451089e01ea973c69f0d3605c42cf807aa5cb28c464b52e387aa0f4c0274e598896396284fc745213e1cea970c259239d4b7e17382ca9e3b1e5c78e879aa5bb013c2be42c18582004a96dc4bd11c61d0296cc87511cd4b5e220843f00f5) (ReplayFast.packedGroup 6 0x52741a086a3032a1034204807b05ee22bc11c54e38f961f542894ddd8ee63772a61c315061e0bda6eed3c929b23774a4dc4ed101250ac5da840d0d460724a4d4ddd98e2174428c8573288a3774a6c84eb09da4f2435284f328b653b4a6194e910ee538ca4b94ef091a005438485fea9df27b422584af062a197434a8414a9c71274a719496a987525ca61865ca9db536463885d10a3215cc6ee84eb0d4a13cca1d94e9a9b6525aa72cd6316a15276251870f0029513657e83a115c53776a6c84ed279231c4a2689ed1bba51e615e88089bbb51349e48c7113da112c36486c30ba214643ec87c10aea15cca2294d909d613b400d945b1bba12348328015116617f411c86a3081a52726eed4e926865394257801b0032127c0f888b301d251e41f88ddca89b31c42e885190f824f24a6c84ed09d65114a7485730d4a13cc3d0944d23421a8c3628177081a102403d8bcd27d21974a4e820f29da1dac5c154eda97e23c4a75cd6316b5527617b9343111617fc00a544da792536427684eb288a53a427981c9289a50ac5da885b002951360e487a1289a527400a54e98946129400a870f10ca17faa73c7cf0fb2144aa2dc1c928b53dee7bd8b50a8532c24577834328515396a7184af038a072433154e3893e1974384946580265192a70c70b29b62ffc47254dfa9ba2de45d0890316695376a6e8b3312022ddaa6ec8fd11fe2ca2a6dc70b0cb9536663894d78ee63372a6ad42b057a201440485a510fd534e0e291eca9a30fbc26b53c98ee64f22a67c3ab17bd526600c85a7293153365cf8b7511f62cc2a65cad315de405455a54c99a1a2ad2a52d4a5173d531e47c8b30a98b1b1403d54c383921c245368015063a1e7aa60c62316b552fe6b18b5ca97b23c45908ab515de52ee1a28dd8a94f026ca5353ada5d24eb2a5cc31d11c952de55794151a1a2ba294bd297173552d65ac8b0515d639dc55854b3973652c694b8b9ca93717f400a53c9a79231c4a4d86932916072466e801b1a4a0052a57c1c50382032c04954ad884a107c56c5343863a4d0aa55d4a916f223ec59a54a991ea23cc59454a7813a12c26d2d099002a004c0088da4a9471e7c9f4545b813607044d286a2a79331c42798461288a337400c93c928b61a8c45594a303921b0c4f694a7002a12b42fe906528c1529e361831d061e2274a3054a5966223e45cd54a383921a94471870b0e1e0054187889d292d52866b18b58a92f358c5ab545b98e2174428c8cdd288a118427987a1292e526c0e494a128b60052a50c7a1293a1f543e2949fa7d250cc3b38b80a93b0c3c18e889d2875526e638846119ba0064a4cd3c90d45525e00c93c90d460724471870f0df600541878499113a5256a048b9ca79306540e0817a98e31dcc9e48c7108c2202420686a0a91b1f543e2887ea7931dcc9e44e919d2200429e4cc7127925232a49c805054a0ffaa48c34506c5523e57e83ad15515236230942729165234692869aa91b1184a2a548b863a200a638c77318e151ce5f494730d35522650e89b11b12269aa43cb97160e2e3c6f08ad0a90b199432e86711921520e478948196b62e3ca3fcd8916914466a0686f9267e00540089119213151f643e8a808e4317143904e0195ee3804560547b963a2bac1a28400a8f3053c1c48156a8ef02742555475908e2382a39c9a509da025a8fcd1f915ad498e9318ae4a4672e0c5ca8b4716b248cc5c6547187420d8aa37cb0728db2bb4a35cb5b1cee2acaa34cb0907422bbaa33cb8716ba2d2c90f8b90a8cb1c2400a801117a5518e56b91f9279d5176396889ca8b313ac2a25447819204729f9c8f127e550be5cb8847171d5026598890116e94dc62b785cb0c3531c62308c71285e4dc2a03cd8916b12f665e98bd8a6e3502423094272792511ca0393c726e20054a2bc6f9284136f63e38dbca6e3508437c9370a80f4f24a049457288e1184a1384f30f421f543eb87bf0a2a005434d87090df21b5445793ef28a2501aa2bd44708c2509c27987a1278e513499f8011213223c47e9544f802a4dc2a23c461284e13cc3d08bc3002a004484c8da5936a36944cc540998e2118418e848d09460c3c350840911aa50225d6cbad160a0e6c5994bad97522eb2a04d445113a4f82638c461284e5114638945928ae12b4a049447149a15cca27869b0bfa51744559461973e2e6ca2fc8f716e9517644e84bb11a9515e230942728ad5166230942709e61e84a2c9409288e293434d945b8df251343ea9420a8b31184a2bcbc328ab1a84526c0150022293428b5453868a45e2a28c8f3167a2dc46c48b4ea89b1be4a0dd3f527f931c6a22944108c24f2404c831d06320c3c35094470aea31c4a0d889d11565132a27c8d5097a1d12a26c79f0fbe22cc46a92b309720a62a0dc09908c21a8463881d191aa22cc6ff819303a2145a638c09908c21a84a23869b063a13cc3d0944d18e250ec3ed8b9f284222bc5ce9229a83648a2a11c0c7284531c623384a70df64f2c5ce81590e722c6c6f18c70a89b0c3c18e94451139512e5a58b91289336245ae5431a8622e6aa23c5150a32006452654458ade172c28c54438b962272a20c55f09d61452a1fcb8715de2b4c5c8943d9d6a35c2115c22b05ed50ee5cd9439973a50c64788b9ea81719542a253c9a792006ca0594310eee50d4a1c801302ee)))) (q (q (ReplayFast.packedGroup 6 0x50dc009557f8df61ceaabdc859277d541e401952510fd455e3b98460816702cc4559156a81f554408e4ea7813a3a9a914c261071d455e3b9957b016614543ea94212b0602cc3b985150f8a1f6c3ea85730a2e01dc230944519ba55ec63884f30f4255fca07915729fe1d140f59507173e369c43b92292b0b540ca375507879e541aabfc0b30ee614543ea957eaa0f541c1c85583915e02caabfd57b27c1369ea9291731b4d55eeabf957aab031ee43e28514aaff22ac059557d96fa2b245968ee315c955ee63880b31ca61dcc28b851500ee01e43ea87db2af622bc47488e7276a1c4489384cf09a60f940f7557b9ca65252a31d46316b555e69eb8b9caa4f549c5c740b38ee602caabbcb47204e2d626fac2491be955d64808b0aaa6752b4a998ad6aae704348f6409196ba3e646b18525012155c637b869aaadf03e478f556d97322e445698b4b16122d743a7952eaad72e545678b8d2ad33784582555797322e445698b090492555aab3c89509a95596a038b46a913004c0089488aac72c845cc8b911f322bbcab0c3451859557e53491ed072955761d08ae8a81f1bdca07555b83d247c434f5559819200f27cbcf971641555e3a78d48aaab2c7c35b8b12aaa3071caa85553a7b22e8aaa8c1bf0d39553637e954d0d39553e39884d2a72b4e54402554d836e1d028b9c5a522e5552e15b954986520bdaa2ac34b07565152aa3c2c10419003e01e803f001d551657783b3166d550e2d286f90d35455e37e9156aa831a7c350870f134954fe5b8953d824a2cf2a9dcb531ad62aaaa9ccb57155e2c0c7908d16aa6f1d447e542b38806100418182b2aa6b1c4463888e8aa6710bc585553190b223aa731c1931cc554be29290beaa572bd468d8afeaa2723f484c49bf833a26faa31c6b7169d504e26784d307c2386a9e3c95104414a4e1a58b04a37f2a047648a4881673374059809b200626942cf93c49b3f03f46c841d196ba2c248648ab48167074405940c5818a00f20e8ccdd08c246fc34d40b3aa2633740598c71278e4a4c37d86f90dee269435081d10fbe4fa445994d90a262936a0a88a883a3056446284f30f42145c28a9445149a01dc2b987c923e222cca8590e911aa1d140e8841903d6367c58e8a7928c62e8a6cfcee51b3e2e7a949d51319ba4f1c0598c712a561f743ef85730aea145c23080770d424344a3091f102f613cc387870b29de22cc94988b32a5e0cb4473831b05320f84a09552f83e254b60a79412aa5754ac0599460aa57544c66e93c701661c3c38589a50d42434427985170a2a293403b85730aea40448f881f1029e22cca09552981b200baa93c6b716e1549640183171011548e1d083b9153546fe66e851708c201dc03c91beaa432c0ca388ae8aa3f2d6c576951d827a2acaa8dc2b7100954660ba8092aa2f1d1c5c555138166544ca1d54d9a9b209541c7839707a2511aa8acecb1d91542647795090d35544e66e84610d36544637d93caaa1317dc4d254fb961611d457854f983c642b2a73c4250805515623f8bdea3fb0b0440240b399ba02ca68ec2bb101102ce0598d1d29ce1f6403b80790b8a53e48dfc6a11d66005c9484d1d816631c48df87c11a3a11848014f7582d605d47ba807a9a3b47f4422885d259e216c77d939700263f546118999072e34747c8537b872e0e3c9bd803ca76309249d850d18d36434435051bfa05246fc3f151fd88c2200a7bacf75012545665ad8b8f1a362d22289cde323f90fee1c8838f007a096c8f640b3a8aa31c427987a10a2633749e385150ae615bc3e087d927d2145c23080770d423acc8f88159038602cc1fd86f70e8a23540e881eb11661064263839129f6495c8ac8b1d160a518e23f94b4a2b33b946cfd4631b7e383457e821d15710fee2898cdd278e14542b9851708c21a8403b8eb30f8202cca2a93e90fb2157c63884f30f424564a7d950911660fec5758b591bc645e21fdc8f707f62dbc6cf8ac4aa1347c433054fb9526280c5278b8716422e8c5c88ad316120d2c12483ab11521dac3138da91b5a0df410989090bce4eba8acccdd08c21a8428b80771d66005c0e191f10cc21c6c04e9158a1a3070ca114513a8aa1e84a7d95090a2615cc2b787c10fb21bdc66e86d509e64ff49458745039a07ac86893f3174143469f488f1163e2e144ff8a4b151e2e3c5cb8ad116b62acc42383bf21a21dac6d688e10a4e14a413784831ace3f440964513a8aa53eca8486f709e61e8428985cb2a221f0c9f493fd25160ce444e884527e62d245c7812516b5544637c86fd0fc64a2ca86950f80264462a86c86329e1542e1308396aa135154a065507a3e21a82a82cdc516a92ea65d48bad15a9540e58f847f160d540658f8ba1160e2d6c559834b08fe3b545f154ff8ae615bc39d54fd95fa2c047698eaaa9f733749e35463962a518c58c54f9a052144ca7bc5d10d3553d610e8aeca8ab31c466e88e926d21184388870f28a953ce43394f1866222726d2c70f0e223692a77c01102f553a666e873aa93b454c4338efb29395366534949da3da0e5aa4dc7c10a294f262348b2a98e31dcc6384ddd9716211c5c94c71a7925364a4d945b09d613b46ee8c710ba21464a2287d50fb61f14a4e887729d201d445586d329de12349f054ef802a53b637c85fea9d327b403d86c52841527600d84a30922) (ReplayFast.packedGroup 6 0x1be437e80148abf02cc276855f051e13cc3d0877328665622ad0cad1170a3914559559f8f8a014aacdc1eb156956265c98eab1701366e6cd8eab1ec62b2aab2c40f0616133aa39cb4315962b9c4e48aaca7ff4b5ca39807a9d670cc4269455f816613b42af850d0faa1f2c00c851900ee3acc350455f8a1a22ac05984ed200655949ff855f2b0352aca28cba516f6240459b455f8a1a1f2c05984ed051e400cab284f30f424ff428687d70f9602cc3ea88af288a13b4801828f27fe1efc63884f30f4251443848015066222fc44e8efb071e157aa28c6d528a24fbaab2c70f1be200529ffc50d115602cc27686fd0df20054a9286f70a1a1efc3eb87d50f9613cc3d093feaa9b36245ad523391ea48ca9ffc6d5115e4fa49f7954d114e4ffc59f8b511a362df2aa6d3e927fe45e45a8554991ea2cac5928b2d2a834874591450d816613b4286869aa9c723c458f8aed170a53d46df548386720f2c266450d816613b400c850d29c61a8480189d511a91ddea418776a9c73d8428680b309da006463886a120063acc4ea9509031e503488c928aa793188c5ac5173a7922c5288cc6f909a60cc400a450d816613ac2768c710d42400c0b8850d0ee6511446a844b088601ec28491730e1e239c00a8875223145ce8b994a4a98f531c5cf5173a9c61f0c8b954e3a9c654b6a888ba3166623ec5bb5511aa2223e447b8b28aa232dec4818b36a9c71b5437b87772896519e47c923396462c946c48b2ca2334da43ee850900f6112c46a4da586260c5c3cf4777aaca2e32286c0b309da0a3c35081712006006c6388f612a125034945911906621434a8685cb0e624b5c269450d8a1a5424a0686f7003644647b0928b06621b543d09445113a21143bb850928ce520c91947779ec2446494583311b4a31c496b840e8a1b542400d87770a1a538c03d55099ec21c3c37d801529be4dc4a7954e3a516446496b9472a9b755fc58354d9885e3132a66c30d05ed526e21f9473856a5522a21cb0508ea2cca9fdcb7d27e32cfc6c48b50a78b2d0c5c48d8916a90a0615a828105ed4aa610e8acea2e745cc431889d061a1e7a8b9c015067640a28b7c2e3081d455e15a840ea05317bc2fe889c9b4b0ad418b944300f50a3e80191732a4a0052059cc71051e22ac059869b0b8a538c474942129fe1dcc8144d2d96ae2c0c4ded0c9155d02ce14788ab016613cc3d09581137a1dcca4f4a1d865a36922afd3ef11e62dcc9548d4716e102ce4de8c710166157c8ab959a937b4fec147c0b318e20a3c4de8d2d278a3d844588a1c9ec35444a1d4d2d91aa5634a1d49bd98e202cc14789bd0ee62876230836e937b388c46a89bd17d2282c50088f12a6227924dece23137a45bc8018a0b1402025447e91190df628422afd0ed0d32561a1b7c6a108162022147c0b306de1dcc50e828f278a3d84801855f11aa112c2218515288a1f6411e9583013a17f49f8455f81664f147b086a102e2400c147949b0abe28743b9836f18e21e84a06928b0df21bdc00982bf0662103c21f807b0b9622744228efb1a5a1f64a339233226323c45c78b5b1692368c5cb4da5849e0c7a2b7cac9108e2b2a147c55f016628743b9949b18e21f7c3ee88770ade50ec46a844b0886567ca6684612a9a1be435080130816093c18f828f041915d63118c2c852309441c782910419157e2af80b32a8205dc50e8c710aea1c3c9b480128aeb31c4a84455f816655040b88177143a005c3b9949b06de31c427987df0fba15cc2ba855f29b6542438786fb00260afc6d2913103e203a4a6c93b92a593696a889508943b02cca398f6122de400c5058095143a279488c88f911aa110c50c4a1d81661dcc63894731ec245bc1b786a102e2025c04a803b007a400c36a84f30f421c2c37d8a1d1b4a235495684430a2a03a450a90c903e215ccac4559f8d361a7c2e2817100f556765808475165d566e8b7801cab2b05dc20b53c58d3617149e2549b8ee6526caca55998bf217f43cf55958ee602cc1b78c710a2e1454230944100f21f248b790030d3608f4aca801d2b2e1be42fe93cb0f3e38b422194ccab2f50dc12e8012ab2b1c3c00e94370f1e46faac9c2b9041956468648a14ab1f0d0c581428185020c7aa7ad4f515a1563672993caab17025404b809328f956260a789acab0f0b1420b49259656203c597436fa9ae0dbc2b987730a290dbe45787730a2a22cc49287c106de4f2a966cb8511fa2dba1b7c7730a2a24940598c7122ae45bcac487c129fe1be400e801304ba0afca1b836f081d24964598925259a5032ac1c013286e3b2c186889caa6b004c12d9436a59b31c40599157116645bc49292cd178654d400982bf081e10f4a6f557fa1922aca966ca0b140223f450849a791664f2a492c7730a2e01e405988b3288a145463895830fb255fc49282370412103c21e928a924b1e8427980b306ae31c48ab88b322de1dcc28b85b12ae25624ac185150fb25114abf892500ee269c856843d03d653fc20780e70df20dd4265889d062e22024d3d57f251524961f986850fce43b496689a7133200c44b38969140228743a38d630c461dac35e86410436248c033891f1152263449285931b2d560e05991572b121dcca20944522de1f7cac1801d21da089c43b94ed2b0d56260bb86fd0d39561ea1b824f263d560e37d869aa86f)) (q (ReplayFast.packedGroup 6 0x558c2129165297957b6af589ff14962a3c5c78ba1163e2e5c5688b4915da0d14423874f11523e0431386231a464eac815890916b6148c7f68bb722ca23840d8930cabd723c45c68b95159e2bac58e8425068a30b480a8623156245945ac4fcb8d4a144c3ba8a931406293c5c88ba316422e945cc8ad315de2c24a34874f084a30b489c88cd1ee6189c40a8fca8eeb5704ab547718ee21dd2af4d2d72691503e1cb838f079a503a174c43f05d2103aa21d4431745579e4338331063d57963878bf6abc72d242928b5aabc3219444e477591621dd2aefc417063e05dc00955dda85607247e955078b4e13c440185fb2a0d576e87682c5041a1694402831b10fd576629984f08eeb1dd4a1d55d58d3e1a6c0b8859b00f5472e35291caab970e641c7559382f22fa485484110d4653140d085c70da5543e0bb9055a1524152a14d4c50aed4a0e21f8e2d2b25415600584108aef1d042bb873e8eeb1f3c3e6877522f6572482a933f17222d2c94186d50e1a5122941c8b522f6572499f81772506200434f8411215206849df528388ce127ca145055a0aa1dd494186fd28194a0e8bd95c92a1d41563ba87cd0f9e575445a917b2b923f4c0bb92830d3e1a8c2cf940d251653142479054a50745ecae48fd302ee1a8c53295cb183a4a0a7e9c0111fa5575645a95d4abaf35b450055d58eea57248bd87cd0f9e503494588f121d22e3c5a4909902ee123c0f181cb01da4c34087915d16b5574ea6292e6aba30e5c50a55cfa85638e2a62c6c1298957363359202ab9745ecae491b102ee1a8c532865d0cca043c34155c9a856570a91bd2370469571e5328664a507570c8d8817710024a0c85493beab87217485751b1802a47b48d847758f9a1dd436a95c3281a1bdca25536b89164daaae2c48d1d65570eae187750daa1f343bb55c38eea1bdca0655b59256257c192420584220d1c1218204a92f168400a51f380f247ca88ccac516e6378457d4775a81a1f343e787a10eea4a2ca4b8e8b0c2e1a7c0b8911900f5525e94587750f9a1f3cab894e514ca199407688b521d256d45d18ad3292e2d2aadad30d159e56d45a3530d91e22b445a4930d156557064789486ab6b2ac41da804520b956be1ce94fd8686364aa72c66b03d61cfaa68d06500f5527e40b8920a92f2ad4986c0d9261944c617884648eeb1f343e787a10d821b1403d928b0eea446645a928b20aa122cab6877711b244c45c68b47172a368c5ac5055866e4b5cada84d322b6078c854840f288e0ae41728ecd072d1dd645a86c10d8a01ec3e687cf20aa197453287730eea3faa82ac6c10d8a01ec19b92d72b7e1cd4335848b29a13316076917498e33b1c5d147738d4605e415c82b5008214f42764573971a348c5ca450d8e922e02276c01502ee1a8a059c0b3050213b42e886a509e61dcc82a85190ae61f0432e9496864f19743358dcc8503331445584ed18e223a43b980b30ba213b428c857320aa1a94279865d292e1dcc23080b30ba2145c2768cc50d460064364828102f606dc04c809b0d8627b46388327176a2f3444582e70a190c9ea22888120ca54b2140c77308c202cc2e8851709da331435189ed288a4154638844b28f205dc88c87df10ee17fc00a8327050144663b98461016617442768cc513da51e422586c30a3215cca2290550d4a31c427987a10fb2197420782e3113a2114a9693991ac656ea662ccc5016617443b985190a2e00642b9944508c213b48d086a30d8a53f2662c0b30ba21dcc662911908c213b427987a123421b1403d9479293d33163b980b30ba2145c00c85190ae6511423084ed23421a8c36294fd18e202cc2e887730a2e13b48d094e51906118435186a509e605dca4b95af198a0052a72c0b30ba21dcc28b84ed23421b1423086a3003214642b9944529ca53f60bd81b70e85539605986a509e65704a4b95c1016617443b9846109da4684362807b28f21464a2286a518e213cc3d087d925164b5c19b889d099e2114a7283c329d653f46b18b5915822d4c9d88b50a9cb53aca0294e4ab8302cc2e8877309da14642b990550cb93b3676682649d6f3adc7cb55bf8d8a1cd4aded06900f556ee5608b5316aa2bdc1249416ab731cdc26955b7973223d459755b5866e4b5c26984cf03d60fbaad9d4170f1614945a155b18c2253b2ad7c86511d556b63a78788ab57203c59555a9808200f433155a7866e2f341739412aa134b5c15e8e23246b08e47f5c33725ae0bda276d2350e1602cc2e884ed22323faa91ac0b30ba213b488c8c7129ae1b0c362872b27c201ec3b985172b120ca491a54d791565082a66d2d7082544663e587d50a31157e5868abf16822bd46fa8b2289db02cc2af86c309da44643859460a22f27d42699117099d4dc65cd926b96ea240c5985119816613b47f5c6a509e6525a766c313299913b6059855f0d861b244f684ed09d6174463891191fd6568c195952d11623b342b985189d9b27d426984cf1d9a04dc3304feba23202cc2af86c313da1744638952d13ea0cdc26990291fd54466059855f0d8627b4276870f0e224dc400a886724d5157e2af84ed281a1c44a84455f81661a9427986f7292e1bec05985d10e5613b437e8c710ee64a2c88c92e9116d1436269952c89db535c059c0b309da1434455855f0d355696ad08aecab471c243868014ab13) (q (ReplayFast.packedGroup 6 0x8bc14c511991e223dc9ec87a10fb2501c4f686c32a5a2dc419b93992231501e3ec85b711e223dc9ec93e90f4250349458b85172e1b0496b8d772b7e122cae04d778c322e3c3ec87a12406013c6ca8d771a454f662db93d90fc6501c36389ed0d86208c9698335057a58f415d91911421501ea06928b2c221b14a62833925ae281415e82bb2c7a464450053d98fb24f6436389ed0d86208c96988b3057a54b4b1e95092322583450853d9a81a4a2c30c96110d8a5314a6882bd10b6217484c8177091e078c9dd81caa3c34f64a034d3b868a085c8f08d3b115141de2819076ac9b246cb26567dacfa582ab40c8232c2259fe96988d4ace3119c237847f166659c458256798d8627b436388232cf159f619a88232c7a112cb2d567b87960284718800eacf341948bd861aacef2c3c1a28adcaceb2c4c1a28ae0ace70adc951567193ea0f2c62f566f8152028c53785250aad59b612a8a68acd7179c2ef9272acd314044518c28accf0d743205665ac22598ab30c3352cc1598e19c83d725d2133ab08c6172c2159861eb844f099d597e2818dc4a3c3140c8f0565d8c8a18f406d8d38acb70af48c882bb141559665f48079088a08bc17b82b9056a1a7c34d8177292e025c2d55657a98a59563a0818f0d3d594e8bd9651802621748fe42bb844a0aec17b564f845e0cd403a807907ae4ba4b2296492a960dd474880e6ac9b011c2ac564b83c61cdc967889cac930f84b23c1eb09ad59160f18c5aac872e3c93b8b48ac8306643a0563f8b3e43b2921d59324860042b1ec5a722f65724276563b833e0dd2b1cc1710d4558de0b8869eac6b1b0c30c874111aa1cec0cc86750d3e05dc0f6563391662baab18cd7115d557de0bc959318ea105c38682c3002139ee30c86f70cce57dc73d874310ba078c7e94bcb86922f2ab17d0ed1c46167c96b562dac525422b15c8510a521e12a45d48b03823f4ab14c48d091e3f4a73dc85b0c1e14dc73d5627893e12747e9422b857608aab12c5a72bb14afe96b92be9fab00447ea5623a5ae38e2a68ca0529a1588642e8331091a48b4269561f9cb227b2b08c82501665842b0ec3c30a6e14cc99d8e3107f5586e3d092e92c2a2114445885b10ba363c84c8b0703c63512b0cc24710a636b2b0bc5c10ecd585630c9429104e4192a14c07b03d250a2b09c2bd00f55846412859f0d82175ab07c039006e1e22b06d17b2b9210540e08012ac1727b4973560990461b0c30c88d50aee1cec0cc86750d3e1a6c0db859f13ea07b2b03c59f0bad36563d084f31b2a0a02058c2e50161581628288190ecd580e4598ad0ac030f0c1c7435592aa253c1aa55ff8ba60a0267fc1eb1931267622188d4903f0edc40f899d1342249c06d8ff319fe0d92afec6752bf706dc0c781ecabf31864333873a86ab0d54002858f0fea1fec40990a6abef186433386f720ca531439d55f58916103aaf6c21d230d55b6076812aaa6f1b5474554bd822e4cf62998040a1874cec1c850758c2e01ea817c3bb077a2a5a7facb17108e2c62727c6fd0d3d16de45885b69a9324144544c43821200f23bac7510f091dc658183ab159916de2db943a8de719942b4865e86f714941bd8e4e8de32b6c1d08af48b6f1dc42db88b5174a2c843e68b4b0f9e2b4c5d18b91149e280c54987a115de50341a28425076e1bc41b18f732996034c8b28f99115230a4a9b46f195a62bbc1db8b21084a0d145a58b91149e280c5498053161209247aa8c1506c63dcca6581d51dbe084406680ed1f2e07ac0a7866b16ba3e646a490c31852248a2dbc8b50b6d05bea0688f1298a1bdc500816f0d3d16de3b8877510421f343e787a10b6e2e345d08b4715d62c74212940d25161bcc62186f115d62c741a2917b28f60ffc0ac82a5100a2114444885d11c23f4c36a849503c6072c3a1810d0d011bc657586f11639310e5758b1d1742109446e88db188640bc5ac4c4395d61bc61a286f1159d259648b899329791bce58e8aeb159e2e34582824908fe0e7476f46f1a2ca41d22dbc7710eea20848bd87e70f9a1f3c3d0940d21d223dc47c88f113fe292c5478b8f163e2b445a48345076e3c94af985b716b61494378884511b62364428880522b2194480e82a5114618bc20287890352359a378c525205a40ac0928e4f0f16237437886ef0ea2091c0458ff51acd16de1db8f2516922e3c5478a4b13fe1bdc8b28ab3120e16dc422885110a6200c4b285a714ca068c332933d2bd916de0228647076e2a3c52589ff0d0a16dc4708c432ac61bcc29185dd8bba155aab1c1b12ad9310e17c824721321e2c08c851b188516de1db902b120e011479284810906259429185550aae1e142db87511f8e248c4868947019e076c0964965808a0edc48b808b1256264c4b289452ac60c940ed851f04f233540678d66abe72c1ca818bdeabe310941a283feabdf1d4c86155eda3fa00f2a5dc425297557ae1db83bf15310bf612382fcaadb069c0955563808a52f62aa85570b6e1822986c6f111c11dd645a87749f972aec1d58af08eeb1e843b887cf0f9a50343ba8fcb15de2e945908425068a558c8b294ca9f972e945778b21084a2e8c3d0928b281a3f2cab686f729ca52f23bac7752bd62e845cb8aed171e211c5a48d231b46146c5ad86f722ca1994076930c9f971a947e5940d2bda2e8c5908ba515de) (ReplayFast.packedGroup 6 0x1176945816f281a1be447886fd21320cc437b8b5b0c4616dc5c28b8f0e8e3b74b08885d245a4f6458f845d0fc622a41a290e925d2316a22ec33127b223c43ec90ad15a219d45599501077e124c269841925d2538a0b7cedd0b6e23dc3d0816f08ba54b45b78b7111661d1c874869f0d362ea45b98847246a2cf45328d01101a2354221845723e21994a9f8b4ea46b1a6c5d48b7311661e843ec8ac5043a0edc74888d5088659d47a84e91901a44125d4c8230b3e4d1a22ec16f1dba16dc22e869f0d36286488c93e91d222ea453288d5088627d422b91f10c2e19947454e919432446434f88b30f421f6430c857728521cec0f581e31072199c46a94470886132426384bd113a0e4442285131152188cadd4a199076115446a445d82de22cc76e85b711f22cac5968e9122324a3491a87e314322ea446a845d0326002a5d4c88f2cae27e250cc74711662b643d08be92c6e54a44fc929f0c2e1a7c34d88d5143205dc20584090b2e0a44ac18af31752083caebc3431ea148d656c89d714ce288c3d087d90c323b9c55e873b0cce19d45928a9f01b234bc0175119ac22208c03d911911a93a4659687a100ea20ec46a844b0d3e1a6c8f88355251a211c6bb8b2314ca19946d18b249aef18642bb873b036e19d40f643559076235422580750d3e47c41738d6d2c1245ec40285471112217433287410e7653bc0f0868082df3b742db88f1281a4a2c5c78b850e8e0d5458f8e9102de2e5c6bb87d9169248d4b0693b50c2e3a2c3a094e503c60144aeb83d70c2e1f645a483390f4202cc2eb889d0b2e3bec14c961b841e3042b06c503151e292c4ff87a100f64ba40f48aed0e8234e43009027156653945ad52358fb20ce45cb8b1f0b6e2e145c78a8f149627fc3d09649156648d40f4807b0c2e3a2cb068aed1a7321e469c560d86720f5c267954b2baf1724ab8554b8c2e02cc2eb889d2686165c4405235867259245598b1f151e292c4ff84d718b60e641e58aed0a2634e406c842106c505be74888f10b6e4a2ca068edd2c2235b491a807b0fc607a4b2b873f111e22240b7911983261a7a0b7d28b06725034b248681100605bc93f96529d2323c41aa8b1f0b6e2e145c78a8f149627fc945940d1dba1e8416680791d222e5c6bb87d91692140c88c92e915da34e455994e516b64b3e7458601204d44665cb8337059a2c7c5c78a8f149627fcb24805115665a1469cc747068a03641dc88a91a5e3dcc0148d389aef23c41aa8b1f0b6e2e145c78747151e27fc945940d1dba1e843f18ad10aee35dc0f5866715662d6c31188a906a20d4cb0c8d2322da3642748c079163e16dc5c28b8f0f42209c91a87e32c9e2bb41a28e9105ce44640f1960d0e8144666b688272ca6280496788049d23209c19b87472c92446455983b90d3e05d47a88e91041e552a91ac5772c2a078c42d885d21310d56478928b281a3b745f483550fb20ce491a95290c2e3a2c3a0957103c657542e485971402227484c82bf063a3bec20794e5083210f4263805115662bb414c80d90772083c1b45529ac6e01ea91ad28b11e250341aa87d916920ce476e8be90b6e2e145c787a1087e592488c942f246a2034b21523597d20ce421f9119172e01e428187472cb23044a8f820f2ae23fac2c382a50ff5446603a8a050576575a1aac3f311e216dc5c28b8f0e8e2a3c525928b281a3b743d086850fc62b4430c85770e7607ac0f481e30cce2acc5ad83bf0c465864b15916d176e0d54b08911928510d565c787472c56188c5478a4b13fe2e5ca1788a91a8e3784697902b2a520d5288cc07915a22e143a38a05057a594cb0d92349dbb16dc47b87a122321a5476e86c713da1b24361883b116654b45b78b7115c20cdc4fa90292cf259d4b4387d9222e186c0e493432b7d5a1e3a39509158959e62088e5f091a56fe00a909a9dbb446434986d50b6e23c43d0940d25162e3c37b86c50df21bf436094c50e560cdc5ad90991b122d243ec93d91dba570424984d309aa1064974839929c53b76502885d1db94f6696b848d09a5446635285b711ee1e8488c93d90fc656fc36389ed0d860b3419a88b32a5a2dbc5b88b3d13ce29dc5198ae113ea1d1c2818dcf154e0f8426784d7037659e49ce8b72acf31b1c4fa89ed066a20ec3619679057652649678a10ab7f16dc9ec87e322321a9447887a1281a4a2c4ff8a4b151e2e3c5c28b490d82531419c87470a060b34adf8b972d0e4ba49ce8aecad0f59240288ab31b9e5a165769407047e351aadfc339298a1b143528a052b7e2bb46e78ab32c920b9ca7596838cd6480cb06c889100956fe3628a0506725314360966325d2316ca4c82bb2c9628029ecd1190b6e23dc3d087d927b21b0c4598ac516de2dc457096750e8e542610e83b71ea33d4445453d98fb2446435285b711e21e84a06928b171e2e1436094c5066e1d1c9ec8b972b8235dc33386750e6a2d6c55986231a1a2bb49748d44a7b31b0430c87d90d4a23c4b0a885b10ba42640f18c990e862acc333950116b6125431195bf1a1a4ba487451198d4a16dc47b88f10f424f649f491192a1227b436182cd11662dbc5b98b3d13ce29dc519939d15c154262db87e30d4a50349458b8516921b1436094c506724b5c281964900a22acc6e78aed2cc60f5c1179407091612341ba826929a3005c073540787ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x51c5c18b8d0e8e416c45990e923961b5488b88d506de203441c89f9172a211c9168b1d28462b3cb3888e0a84735c45c6522d82e21a842fa922ca22f1e8436389ed0d921b0c34988cf066e40a4a118f6f1fa6519cab587d9222e186c9a14f6f83923dbaa33cfd30926134c26783cd136d508ea9295dd1ede3f4a916d6290821472e1408147171a16dc5c1874720b6472c46a836f0d3620345ca858723c3211c3fa51cba396051c1408b8d0b6e2e0c3a3905b180222cc8748a8b148e27ec3d086a513da0b3419b91e1172a48b45c68b1d068a1d1c3d087d92ad639943798ccb022226dc26b838909a5478614089ed028e2e342db8b830e8e416c46786c9116643a48e58b1d068a30048bd9423288e1f8c5a391e10cca29942a386a32916569aa23c7470de63992a11c33719964e5cb3991eca3970a048e593f391aa58dc4fc51cb828e2e342db828117061d1c82d91cb172a22cc8748a8b148e27ec3d086a513da0b3419b9399160a378456787d9245b4e745a351cb9166208c1b7917b2c1659f4363962c98031b0c46a888f180227e282dd52d0d8622cc46a8aeb111e27e460086f70df21bf45ac8fd30c463a44788cf0516393a4693881711c3f0c542084c018d865952140c5b7028e2e0c5c6940d25162e841408c010daa1bdc5ac8e1f1b122d1a70fc6f70daa10645c687d9159e387c5ca880f1d222c74423880f16b21d1c5458a4713f6188c32585290fee233447082a920b53b7635288cc9c3f1f6456786190dfa1be47e983312c222174974889d1e222baa600c281028e2e84945940d0b6e2e0c3d08c01168e387c0a38b8d0b6e2e0ca06928b050230045a38ba1243a2d64b0892d71dba55c434f8a650326519a76ec147171a16dc5c1940d25160a046008b47174248745ac961125d22bac35286c5298a28141739683156239ee06c8f78980310645d08b8d0e8e39ec5ca880f108e30048e588cc9d2310f4b184e7bac224b5c9749615163a2bac44183451cf639968bc8b5897970cc442e922c8eef161c3fa4281828e2e84945940d0b6e2e0c5c687a117962e5440782810daa1bdc37c86fd0eee3f4c3ec8331159e55ac24984cf078658c2140c147179616dc5c18ba10f420a045a38e1f8a064fca140c5b7028e2e0c5d08bcb172a203c5c687d9159e58c40a3928b281a18642db8ba117961e843ec956b050215dc0f481e30e7615a473283c31c3e133a732c88b06620cdc7e9807b0b2e17fa70fd40d0c3216dc0a3928b17422f2c5c18e1f0f421f64ab582810e7615a42bb81e303d2130c2498fd30ae601ecaa585971d2115ce1e1869b0bee227495294230d3d0a063ec8acf17062e544078b8d298a0cdc732873503d6078c0279631066e18643d083c3099e124c7e985730afa0a042308e91910617fa2b9c51b0ae539966a296309c3f1f645678b8d172a2e843d08e1f108e203c3a38e649c3f122cab44bcb828e4a2ca068b8d2c222f2c36a86f70df21bf45ac8fd31b120cc442e8b47245a1f6426b84d327b22b3c1cc846709262c747fe8b04979750340a38ba1251616dc5c18b8d0e8e2f2c3f18b4706725924281921d00a22ac45ac8e1f163a3a44ab895430d3e299476e8aeb01b2511c0f49467a3e21992a23c345084a135c1cc83629dbb0ce4b08966518b6591453681e9280e01ea748c3391c3e592455886a50576373c57542bba98a0ce43628a050576599462d94072932592c01f4e1f9c3e35b497388272cb5387e36294c5140a58f4b2d4bcbac225854441888b10b6217473d8fd316b2078c31184d32c5212545d4cb1d08bb347c582416fa85e368a0a3c8f70b6e1e8476e816f0daa11740a3952d16de2dc44f38a77146622cc3a390e906de2dcc4238ba908862344b3a8b132a122b1419c90291a722a9c1f088e108ce11fc26a8afb037a3c9c38d4ba986de2dcc46a880d1d222b143ec8d0116790dbe411917b17522354350900306de549422b94ee828f11740b786d51dba16dc45986f70df21bf45e58a1921d2511ca338419088627d422b88d10c2e02cc2eb859b028e1f8ca4483392686227477d8cef0a26538c0f584c700a2548c70f8298a9c70ce483984d507c21a020a3c6f70c2e02cc2eb859b1d761a6437e86f90daa16dc3ec823d2a0241cc33a87d90c2e02cc2eb859b083216dca94889d2a9613540a38efb29c62d443118d68aa530cc425d84c50022004c75293252abe56420a3c6170166175c2cd889d2a96220476581470129540639781eb25b9051e83984d50732051c06580ed1ade2b047b28b0ea8cf3b7422e8bcb288e05bc37b88b30b6e2354448888f13f207a43a284d709a6519ca7187e32c921a02a71c7d90cea0fbaa33c4670dfa1be436a84932b12308c008801311c2211c4da5447ac22208c9a34bcb82de1bdc22e88b30daa3b742db88f90f422cac5968a2314ce275c56c8b250e8e188ca23928d28ce1f643258ee7157a149c45490971a5e2f2aa23c747116623e456c96811e0a4a2222ec16f0daa16dc47887a1281a4a2c5c78b850dee1be437e874716b64264311833108ba2e5c3bb864b0fb2186428d852715a2511c91a84192a025704a948aed076e538aa94c3c325d2135439781eb009e57fc2be55018c462a3c52589ff25ae10f42d88aed076e22a484b8bcb90f22f2c01754478926570291ac4d30e5e07ac0278d950af9) (ReplayFast.packedGroup 6 0x1f645a58091172254b436a8290840b061446285b7028e2e1c5c887471746293c5018a930f422b4c15d88b3040a2bba15dc5b7028e2e8c04881850fc654b456986d5170e2e443d088b30dee1be437e861915de2d7499f83b7057635c459b880d066222749a18f991df635a41aa42bb8df21bf499f88b315de1b0c6b88ee3101a2c844ea88d4830b50340a381850fb22d2c04886d517220a4637b9448830b051c5d280910b6e2e8c3f18ad3030a2c84945940d170e1e8437b86f90dfa186499f829116ba2e445278a0315261a147cc806f8e8e22a468c9605256a0d4c22484fd119a10a40374185a81a4a2c0a385b70fc62e9404886f90dfa186499f833105222b4c5c38b91030a35c457742918662203475a828190ba22720c2c6f90dfa4cfc2468b8717221d1c3d0843d2aca48d41e1851b1b5102462db8147170e2e445d18a4f14062a4c3d08291030a22cc57782bb16f6164c3ec83391696140c1408b210e461a6c34f836f14ca2e6469c8ab507c2261c22b91f10cca02424c3c8d509ae07944fc472391662bbc19c86a513da234c4678dcf273e2ad483283e118be135c9a181df267e2ffc2fb8ccf297d0a064598aef0f42110c1408b9927e61d1c5278a0315261a944f682cd2739164e0a38ba3030a0a444598aef118a16dc5c38b910e8e293c5018a930f422b4c102c21d076e35c43b5880d0a0a13f41aa859316423c9481a881f055e08122c9c4430916235420789ed05c64e621aacb8715a608745c887472bae2c2215dc147030a0a444598aef0b6e2e1c5c88ba3149e280c54987a10d8630041aa844313ea2e6459086170e8207ac69c8ab4830b503415d8147030a2c845d282910b6e2e1c5c88ba30f421a142c987d91696140c391898729ca4b3c5ae498796422bbc1a284251bb22ad2391c1470b6e2e1c3428291174a061459082bb0b262e8c5c88747170e1f645a585030f4234049fe880d2c22593c974807b03d2316a2c9cb8717221d1c5278a0315261e843f18ad30aee18640f5873b156a199c5ae8f991152581468c8351089252fc6af84fd01ae10e448f44498e8e22a41a883532c0a1af448f898720b62f3c6e285928577051c0c28b21052216dc5c38b910e8e2e8c3d086a505762bbc1a2950915a61f645a585031b9e2ad4a5f940d06721e84a62964905ce0bd4b4193fc85770aeca0644399e8e4e2c5e742bb828e061414885b7170e1e8436094c525d20cdc21c87d92c922d2c028850305764ff221cc291298a0cdc36092e90d4a051c0c28b210b6e2e1c5c887470f421f8c30c843903d6078c39a804f1b2a15f428d8da90f0a0f0cb0e884516ba22746af80cd254910e63a18d450cce2c247cc8d1e830b051c5d285b7052210e43918eb5170e2e443a38ba3030a2bbc6bb87d91a022d2a0c2c147174a16dc14884390e463ad45f4940d07e62e1c3d0843d13ca051c14885b7170e2e443a38ba30f421f8c56985770c3207340f581e90e762ad40738667077e2d747cc92190ed23464107818506ea18ec1e1800d161110e6a068147174a0a442db8b870d4a1b04a6292d7066e112475a843915de35dc3ec9649169639ec55a4d77970e2e446b88ad28873051c5d285b70522503436094c508923ad419b82cd25ae1a941f98b870f4210e44f2c7d91696140c9fe4439852216dc0a38b8717461f8c569818507320efcacd84d6830b1864569835709662e443a38a0315261e846ca96050ed2233421c8185031244745ae93410cce2ad4027812d0afa09bc28d8caa8e472fa43918d6d25ae279468ec8252c7d112621f8827057a58f468e8414852316dc0a38b8717221d1c9458f8305222c84224952d11662bbc1a2869f0d36064c8f88d7714ca19947cc88a8a0b713f431a88a906a60d445e744498d8654b2148cf8308324a2c0a38b370b6e112c969844d089227b494f883915de2fa405989e52a5a185cb1a800b0bae1f8c205840902ee165c14895831612083c08f4f83a5163004a96428190461c8cb1e89ed0502347634b81791a3a2792677c52709d1282e67d8b4a8e472fa46b689e5058a388c20a81c102e22814b294281857a10520a3c147171a0a0482d8723141627d446988d1016633bc2fa85ef0bad33be0a38b8d0b6e0a04391905b1416234c2218b1d06de2e5442386d51f061f8c470846708fe2c141e58cef247e59b27c1c147171a16dc5c1874705021c8c82d8a0b13ea234c2218b1d08a643a41a2836f1f06234405984550f421f6430a823d2ad6175c2cd91171d4e1c6c440923f098a227288bc70d1fa60cc49a1889d1df63b2c93d80949f071bdc7324a0b8daa1064a968b3311661be437e8aeb1fa6275458e846f068a282ca3a928c9417208c42e949293ab1b0c96988d10c2e02cc9a185d70d32105c18b830b11391c8e82d82810b6e051c5c18b8d0f42282c229844313ea115422b90e911a6234458e800b0d360dbc8f885970b8627545bb8f83168e2994281866529421c8cabb4f83868a511a4eac7a10e8207ac0f184c7097a13244ea8fd30722227400b956b06364acc3ec93669417416c14081470b6e54b459986c314162c742378f83111e59044fc4f8391662bac58e83450d863e0a1aac3552231282e5c186c3171a1d1c3d0844b25a611345f488d1253e002c34d96351416102c0bb85970fc62d1c009824f2c36083282dc2810b6e)) (q (ReplayFast.packedGroup 6 0x2c5c5a9926515fd01be9f4929f11fe23f40378ac52ce62bec3248b4e80df4fa4a1193e900de2c3c56089df14de28ac57b8b51069622a489c8dc5230e137cadd8e010426242442493ae80df4fa403789d314c62aeca088fcb15e22c2c1248cff153a03e445491391ade193c1a693ab070606cc6c8406fa7d249947698afd139e297c50d8ab90c4601ba6aac45d0f420244b0392712322341494f88fd1aaa59f65b98b1316e22d3cb3c8afaa53f2c7c5ad8b8f172e2c1c94f8ad09aab024422e96071a0a1f8c93888ff2cfa2cb46638d5510ca44cc611567d88ba23fc0489607232234143f192710f4259f45aa8b0115962cbc1248d55108a56cab3ec09108ba581c8c88d0524e21d3cb3e8b0f15762c34a978af0acfb117447f80912c0e4644938967d2d072c94b40d67915e559f6048845d2c0e464468287e324e21e846aa8845116a144c2ba95ba9aab331c2c98d54acf31d3c9325191a32223fcb2d5673963e59b647e8b12a46b2dc447e8b8e9a0b1174b0387cf27d21f64048966d1a0a48d458f566d8f9e4fa43ec92710f422e5c5aa8b4316fe188c28192189a0b581c3e793e9012249c4682919129c9341622e96070f9e4fa43ec80910f4223fcb2d8d052ccb2df46818b40acb7328c9ca88e92bca12a454a4d0588ba581c3e793e90fb234147698afd1a022bd2682c09124e21f643e7834b0aea2ce46828b50acb3185c974560781224f2ca59960719462e4ca5fcb1b297e2e2ab2bd5e70b2552fe3a7956888bb2e5422e8b9aa88f0e74575445d812249c45ac8b8d0e9e2c74311944710ca52fc22e5447a88e28245825607ac0e23928a2d29d22894a6e34d929b0d453bbe7c08eee8603036c180565581fa0dfab29c49909363f4ab27d60b1635592e2fb85aaac8b2394361869b0bee45144745631ac622c6ab21cb2f074e2c02b20cb1b27d255a2a3bc09b28ed58d625388eeac632934574562d91621f7a2bbc6c30aee2394437887129421a7ab0dc7471659585e56a8d0d153558562de9616ac232b8c3a38ae4ac1b1d1ca29560b97262e2ca0a956115d158261e3811cac0f4a748a28c82abff17ec2fb84f1012d579e04d809910f5577643785a52baf569cae0d4c50d354a762fd929c9ba703246e986a30b8e1a7aad3c5a51461566e18e849b251e308c00a8013264a00447c889990696477288cc8e9063a4462ac8c5a51489560e9b184a9263d55ee0dd81c502a955de2898c2caae30f5c1138374aad71d1c5c05569a82a347c581554b838223baa94c49909364262a84c3330999540624c94ef893653ae00a931ea9cb2c7c5ad9265160d538e2ea869aa98f2d6c6908aeca88f511c4735449a8922e32a5fd39511d212a47e95395894e23a2735c4a52b26024a6b4c859104235a4735880523fa4e5483294f3058d52860db818f29dd4a7e3a786489aab3554745869b0c2e184494f4d55a98a1b143608837066e31ec6aa54938952129ca4954998b8e1a8a700ce0115820eac57b5493abca239499280111846004c00a8845136a368c4d8548b8d2a42a2a44c8232855519e0489447160a49c45c6874716b2188c68f8b1ca5b7126c24c92daa8bf28148bd54499bea2c12a23c4a9094e4b6eaf28fd298031bec60086c313ea2394474861725b5508e5aa8b1924ca2c029fec51322f14d063d088e911ca126c9a04649875609241a58648a7e721146c753e5908a23aa7ebc8671fad4e7e25092ef25594d9e0098015133149c6385936724e128964098a24a73b00642d543798f120de445453999692140ca75538b8d86220a9b3c5b70de65794474886729a54d7659c945315b534ee4f6883b1a754d0642288671846004c0088015264a4b3e4d8921f13314a9604d809d10ca12ac4754d55a9de00546aa4883abca2394474888310ce23544598dff0d36492c94fd4970b5549c638585b72bca23a4433911723614646af29190a46b2c5458c8d05161948b643391cb894e239a8c8c8e511d2219c88cc4a92131445e38581c503821a8c37995c6a0b707a43a0503b87c2135281ac4a3189e02527c1c42520fd39ae4b1870f0c3535a603b80792af534ee4f686c7066a186c44e4d399b122e3a147c5a7051d20c624c95e68b6f1c2c472459389361c444754449821600f2048c091030a2e7a1aac41908860d8c1a28b208603034c4bb4185812216dc5c081850b6e02443ee87df17361e84a63945f1716164c3618747155e0d54224880d172637745c5874714862a1c34292b51a5e1fdc3fa93e51a4613f418085870bc2163cab8898d16ae50548b6891688931b0c4598ae90772235420c84431a122c6a1aac8b315d20d544178831089250a458d86f7149b0d1452643558d8602cc1aa934693c31d1c4f0444993d21b2422449e1981e25dc3b3444993c21122667c6f71ce1279635a864493ab2b5c1dc8a9c932f0af48c847238626082c13446bf82f2025a2c9c3e1009a1b0c0f58675194215dc81d86f90dfa45449d291ec889305c4735927086ab184cb034291849e4d72140c067132e1afa102c3b315310616048943a828f1b04309873a812316dc3d0814717222e8c5c3874701221b540c282050fb20a4419c88b315de512c37b87090e1a4cfc15d8b2116f62d2c5278a031526340440683550b6234bc30d828117310d56608821f1a750aee221848d28261042148c147040a) (ReplayFast.packedGroup 6 0xed454d43fb82de01bc1fd8d951f961bcc336931fa3de197294fcee316613c86008899887f705bc03783fb0fb622f494f8d648acb37742afcb8116ae2d14790920c87f7157c0b7806f0fc24f84aa0867307f6365474c85650e8607acabe4d9580de05bc6b2c73916365054b168b8087f701bc0b787e12a8219cc9f083cf1b2a39c48628c8f0a66045c08c8d6509260fea6cac06f02de1f849f09541263e1a946ca8b9ca63f0f3c3398147285201d4920873f0d3e1834a5091f109260e426cac06f0e7205bc2af93e1079e550458d8425068a2e043a3960b1b2a1f84339814728522b3480a88cd155e20340f595070e86183498f565b8d3e1a6c5329484ac5b1d1c78251e3a866478c5c055a1863209a2a63d4c7156556362ea8842aafb2b345c08b03155e2944574548d96ba348455a531fa63e0ca4a1584d4a63f1f84a468c73263e20140f182e709ad555e18e84b0aa8305bca1051178b8618727e5c8e91f96239488b91bd063a46c29fec50316954d9e2cf86c10d353916008936682df39145c7806f02de258c3ea855f27fa4b3c7fe53fd95ca01bc3e58b7d0faa2d0428187d716a63ff409e8aab2c0e4d76abe8b169ffb2e444798b709c8b01bc3e5816f12c63ff45c3874716421f5472292cf1f3222bc7828aee9c8b01bc3e5816f12c63ff45c387d51696140c5d28b210fae2b4c5bd86b70abe2bbc1a284251c8a31346b18ab5073a2d747e08b089ffb01bc3e58ffd170a1d1c03787cb0faa2c7c3eb855f15da4d741a286232b422d6c338929ea6bb3c145764ffd80de1f2c3ea93fd259e23d47fe8b2b211755045924ffd80de1f5496787d70f963ff458a8ac716a2188c84588af2b1a2b8c80d8aa8a1171f543e58b3f16a2149457e95671a2e2aa27fec06f0faa4b3c7fe8b0f243a2c327fec7470fae1f547fe88af2b1a4d7490e908a9ffb1f5c3ea95672aae48747fe5607ab1a559a51ccac1164a28e456e55dda35a2a7c6fa8a9a9ffb2b0457b8ffd1545559e3ea87d700a60f940f5867702aa1d0c8a881c52acd422e5608aa321162b72addc3b5189956361e787d50fae014c0f5867702aa055c39f81090d8a03a2aabcaa1157e2ce457a80f904920e12aa6c207007d4ff6037816f12c61f5c3ea93fd11e62b1459e8b13243a2d3c457929f248e59d433884252a7f31341da8aa6a3232c3c58691911625500e3118ac0a53f4a7c32f53fd80de1f2ca01455f915e01ba0b7c16f0abe4ff4a33cb7128472e444798b8ea7fb05bc2af958102de157c03787cb0fae1f543d093fd163e2e5c5a4942327da5532a11cad1174a508c6f08b06a8473e6c4578aed068a56829fec06f0f9605bc2af93fd280b2e1ca01c8f316dd4ff6037855f02de1f549fe8b4b11e62cf29fec7a102de140c9fe965f11e62dca7fec47f07523ff29fec06f0f96157c3d08eb09a7734ec5c38b5127aa362269dc50327b634ec5aa8b7323231b746c44d3b908e487c4798b4e82df01bc3e587d50f4234ec03787cb02de157c3ea87a1259e46445ad8ba516922e14292942f195d46468c88b4b11ea2c8a8c8d1912cbe48745aa538b91ea2caa938c5032809340e4078d709107263c30445778032046a0b7c55f00de1f5c3e587d50f424b3c0b78d0327d2220c2bb93e924e22c3431193418ae622a2938c3cf0a4a188c787cf0f0c9d05be03787d5259e1f2c3d0816f1a072ce45ad8b552cbe2d420b7c06f0f421f543e593e911061e8403787d50f961f5c2af92cf02de4fa49388b3916b62d546818b50a59f19a4647929f8cba299494d5271a7d249c42bb8d3aa4e3124c24a90990026004400a89b11332340c4da45778c8e4fa4aab8577024a451655f8b431bc22bd22bbce01108e149456590bf160115ce1a2873882df15cc5d28b9702de2d222b9c57700de1f2c9f487d50f4215cc8a25191a8062e1a8a2c647024a2c34457935c8ae701bca53861101361f2c3eb87d50f42188c3ee8e010a062f84352874103d2130c03d8573280938065a1884716951f769fc8b868aef1b042cb869a8abf01bc4728867108a579493888e90f961f543d085770abe12a4a12936318464c9400892ce8abf1f2c42293e90fae1f543d087dd0abe34ee9f48883971259945c747dd908a56ea2afc1250abd15de24d8c23264a004c00880151362483c4cc406f812201bc4418963180215dc3ee4c0192c62e6c4b1919116622394474887110de53ba508c2eb05e2134a441c09100de220c9e595dd29665404ac6488380de258c048459391d6537c66385932a52004c0088015142223f47e9406f80de220cb168091228a1f34700806f228a1f349f48091180249c469d929f263a22cc9fe52a59626240c585529f998e2fdc474849b1f224a3c9329324a28b01bc44188b10fc5220e037809111061f643e98b9b1f96591458d9191228a2cc28c8c90316e945169f48ca32ad1426e4598ae8910701bc44187dd91621f727e5c8e5228a23a2441c0910f9e220c700cb8328ce23a2441c09100de30043e78d3b1c02220c5b88903165934ee9ca965b17ee23a448184a926c6426a441c09100de300493887cf1c024c74048806f18021f3c9f487a111064a9469d88452a7e04944818b229c0349c45fb9340980330049c54d5596b623f45a74d05960e117647e8afa80df024422e96072322341493887a10d0a35543e693e900de))) (q (q (ReplayFast.packedGroup 6 0x57944339238a3572cdc5778ba516425a5c55a51359df60a826a1c62f1a85337e33b89c487bf19dc1ef88c2938b0f9c46143a5a8460e9454c43c9aa4a271440440e780de039c1e48b8519be19a489a8d07115e230c5598739079e0f8c06c8c13960e2b44a7a8c12a26b19a432f806f173a4b3c51cc6191472230a66fc3c9170a2e3c073806f16b6337c89a8b49204e2e7289ad2151739337e1e480e700de337c5ce8b5b170a2e3c6b29027169136be4578aec9acb19cc46192111b5d337e7f483c981ce01bc1e48cdf0cd2359468388af11860f3c1f1957c9da319a432f91ef1d31359666f80e707923da49f04d078cee0f944614cdf87922e2c6b283c981ce3b441cc83c9079e48541ed83e307ca4b3c2898cdf162a2b8c89a8aa899bf144c51e8cdf15ae2aec54e89c91619337e8ee8add2d162b0251ed59b15c90f2676880e700de0f24334865f259e186451cd2110e861cec0cd81b903d90f260738ed100de337c1e483d307aa28e458a8ad715762a744e48b0d0ce651fc6d74a399da2337c97183d507a60f240738a3916fa2d4c5728ac91556272409e8b4109e619cc8d54a399da2337c1e494ad07a60ddc51c8a3d15c640645634a399da2337c1e483d501ce0e640378a390e7251fc6d78d0694733b4466f83c9295a0f4c51c8ed119be0f4c073867307920f541cc94931a0e2a6456d91ad156d524e6688e5312c6524a66fc0e71da20e6466f8b1528222c2c578950507be0f9c56b851329b22aeaa82cb0f162e01bc54e90bd161a19cc30c8daf0e86394c47295e50376422e433928e99bf3b441cc8cdf165a2bfc5a9846906962f8c55583df07ce4d7266fced119be2cac57e84690696422c1f38df5158d422e1cc8b5117c62aa266fc0e71da2337c8458b25083e54141ef83e714715416592806f2b762ce4a8288f516b956ee30c8daf0e86394c47295e50376219c992508b8e8e188c84583df2a7f144c45452118c32326439d81492421422e037953f211636be30c87430e76066ca6281ed013602646d788a1113e209c440553f9ca623944338739095606ec39f87430d4a1864690953e99bf039c768871f0ce619dcadd8b2519be541447a95c6aa0b1e9428189632a0956ee339867721174774289834b07ba2bd4aee8ab89da3039c0378ed1162a230c3398b0d0a0619a4587867721162a72acdcaab16822b244e4c3b513913b46073806f118619a476886770ce6014445787391c86566c5be8aab16a643945a0559b8e7210941a2959b15524054563559b8e7210941a287472a7e514c8b9d5bb1581390e19c82a10546081c959823b09ae0bcc7214ed181ce01bc46186770cd219ccacd8ed116fa2aac5a98b410a06422e09e87389da3230c33b871f1da22cac6708afd155203e41a59173074a0dfa768c8c30cee19a43398ed12b8e23d484555c79f322d2c5ae8ab5217a2c22768c8c30cee19a43398e5311ca219c4578739095652b40e0953f0d3e1a944668d211da1566e03788c30cee19a433988af0e7251fcae3959b165a23d45c855c7965623d45c3559b9a0e54fc1d88b25204e2c8aa9fcaa1204e2a8a683d4ad1a0e531e5928a9f21ca2c8a683c3451a0e23d455a547f9ca6258c47295e5094e12a48cc521f88d2487aa11c39b073e2a7a90fc34b074a2f8a073d21f173a508c90f80e707320f6c1f18b1b17022ba45208acc81cf487c58d80e7284601bc39c88c311d2126423388e5194650740ac86a30bee48e4acd5423a43e525291cc66d236207040e295c70d45487e07388e510ce258caf288e9115e1ce47f491990382126c34f86a5243e24042178b6f1a822dca90fcb0b16562cbca568d40a333004400a91f72c9601dc2e3919881cf039ca1051df8cf201348d091df0b0906463d28dc481cf560445780e707320f8c1e783e503222de45b78b1315c2290456241918a265a22073d53f115e06440738b6f16262dc4570960d169d409e3a385030f4a487c8138767108a48e2073d53f0322039ca11546391e62e420c8c06f118619b434f869b2cb62994332811923e201dc03a8e63092647b42d285f70bd6210444b40e780de22bc45c873901ce55541a294630d6e477496340e79186039ca63965f0e71039e33c947f11e65a4a063c0c70322039ab4cc7a7230d5a5e1a28d36aa7f54fcac055a5964639ec54f547f96b64fb4a3f553f8e7222bc037953f07320f8c1e783e528ce56945b78ac5154e294457d55a58a26569447995f315a156965c38ad3156a2944584553f91865a3c19c94672d2e19c4a9f8b21163e23cc589553f8e7222bc1a295a5084a5a645b7953f15895a661a295a52d1223cc56983b515695a5e39c86a52d2e2c3c59091910cf25a52b4bc739068a5a5c5bc8b6f169e2b14212921d167a19e480a8aa6ad2f22bc39c83452d2e2e945c3842507f619e4a655697915e23cc5ad93ed1b122d2433c94c6ad2b348454e557f960e2d6c9f6957ead270fec5c3569196de2dec5628b73245e2beab47d68d2d1e1b4ab46c5d52d195a3e0d0819b09ad5a362e688a0ad1710946265689ab4a5a14b43c8f316415a164799541248e2e1c6268ad2accb2d3c6908aa6acbf23cca465541884a491aa14ce330299494e3d68ac69f974fb48ac416fa4a62b92037c06f115605ba6cac11722490fee5a58f9917c105be0b78b8b00de22b41fd46f3873a) (ReplayFast.packedGroup 6 0x5b268f9958cad8f128c43890aea12b397c8549095019547561c891d5072d5b161808360ad8713cc6b156398b4a58e4a2f56ad91565ab4ac04d3b8f4a34eab60c34322f15afe04c81770d3e1a8c2e38e9723e61b4c20a819f24865afc2d5801b05915afe2d382c501255ab639c88ab11723e846f88fe92bca5afc36a87110022308c00a8013264a00ec01596ad1d7636244d887d50cf240dab5fcdf111d2129454a89012b7d5a9626b830f09a1367e07f8d9ea9b319dc8a84fa19f4253640318aeb11665032a6cd4d91f422e6c96dd2db2bca3444b299368a5b74b6c47454d99f42018ca6c568985460a7c1868268a9b32baca44c8b329bd3e8603187389ad32aa46b58afc926f24dc06e4185901a2262031c06301762e3458e8d690dfa1be437d8fd3174606147d094d90e8e1d3c5c18b9517364fc619888211f8b217444c4fa18176018c6b486fb163a2d643118b8d1e0a1d1c5c188b1251535a605d8b8d00c63f143a3874f17062e549f88d69174622c49fa4d6997061c4468888b1279621c419888211f4235a29f8c0bb171a3f143a78b950e8e2e0c031952d1a22537c414942b17b62e6a7e2c0bb2d111f2ea4493688177018c05d87cb0df21bf436a8fc527e22e2c6118b530daa0d5cb5d83311556432457f83cf115a124c9f48bcb09a94fc63a396a5115a4fc2b52c357149a404a70ac3e31c293f1645586fb1f8a2e4459688f5171d3f1637d87471f8a22b49c58b848f971f2cb524f0f8fae27123e5c06301761bec37c86fd0f965afc9479411161e0d5cb608b0d0a4a45e428983cf09263c3ab60c357149a2c6ab5fcb212d7322acb58cb0b11ea2c7a3e5c8ab0f9545ce33990ac8f97018c05d86fb0df21bf436a83572d621f2c5ad8d8916922e74526d6bb0faa5afa3e5c6fd0df21bec36a8a4d06ae5ac4b5d91732d823624b5c87cb0faa2cfab5cd6bf2d715b064568b50ad7f19cc30c91c92d7b013c8a456bb9a0e07ac1f286772d561f5c029915102ae055408491ed01d20cc424989bea2e710941a296bb0fae514c8b98aa2ad771d64212834506ae514c9928aa32d7601447219172ad7719cc62e91c9101a35c45604e4387c6390c8e456b1a8a62d74a31cb2511ea2d6aa02c41b20b1464659b9059156931763ea861918b902ee03180bb115650145b88b8f2d62518c38787112322308ab58cb8f16e22404596540591565ac43a39404ad7322b49fd5405915a5012b5ac3e306723a0c38d81c91c7d5016a028b84ad631d1c38787112d625ad43a794eb2d6f1264473887117255ad6388870f1fae5abab58c8ab0e8e22b45c296b116dd5ace44f8df911315ac63a3890116555abe0088015002622b44cc56ad952a3a9469b9098817702ecb52cb5328a62c5a8c8cfd7171502ee03180bb23222c6c8c88a4ca29712648a5519191565a94a0895552d5a2c846868a9d2d564642b56c70f0e223f5c94756ab87ca19e47dd56a591565a94a298b5d169e5aa64798b5aad4f2a9c8648afaad4b1c3c3888fd7264a49947c883cf092e557a4d8c011002a004c4d856a391562c7a05dc0bb2d4322acac0569b904250aa05dc0bb1fd15a467c089e08b9f173c30f40bb81765a2eaba8b128b2722b458a40bb868a02ea2b8caa712022a7a05dd179169e2404592406381ce01bc5c685932d365a2c5cd87470e9e2e543a9875112c62e8c5ca8b8310422c744588ba1084a0d145ac857119fe2d1c29280630d3e0564a0e88dd1b11018e5ca8b83104245ec34288b1174210941a28623148e27ec35294c5119a0b3419b889910ba3f4c74d8b051c1a193c05d890d133e5a44031881c8ae32ac406c901506c60d9c5678399041e0ce43bf82a3114215c4028569f866608c4796569b81ce2e34b4d88c52d161d1c963569d8cea078439f569b81ce2e34b45874f172a4a2cb4bc96329655a464a089591fb20aca73ec6750c3239f22c9c0e7171a5a2c5cd8747170622c43a38b830e9e2e548bd940d10b2164ab45c0e72d13536458e4cb78c2a32dab2fc0db0d7218fab1bc0db0c7d0dee3d4837a9b2b005c6ca534d894e4d32918c1c924614bae31292eaaacf21a42db91c5193e239438a9566ab6b21a447286fb0e0a239c0e4956794da1e7c5408315101650ac2e49284a7830dfc07f80fd278100be63e802e8c931eac3244d69a2f635a2921c17924850aee19682baa4af22cc92b5565aace341aa80c0a72b690c9e2a08326a6ef1234ab2534d90ea4d32918c09926ed1ffe3ff92309d8b1c4c76252ab84924aaa034c2c500d146263d69188a9635404a5856198f4e5862b06c6c92c6d3fae03c8feaa7571d3c9d552ed878e4bb2630c7c118c140d64389034abbb1c1c89954078666501aae3c83b20c9539e1a294e6a74b0f2c9d24f438cd63d0a9b7c70126dd481e30c92069fe70edc7f94d3584c234d275bc3f31d6d0e9625983a49da31bdc768540b8df623925d6c35717594ea62fc940aa5031c049d4513b813a4a0273ac5b3227506de0db8e74a1bb0bd486e4f2d87c23cb2addc0db0d72357aacdc8b1162954ee3a787a31de64af4619891f12565416425824d282d53661a28e64a2f720848bd54bd9a1a2b5aa56d3e91151318e32f8c630cc9524e07c8f92a8ff54ec57f52cf8cda197ca5e865ca423523457751efad222dc28eec8a11d02186a073c8ab115a039a8d6c8e511d2)) (q (ReplayFast.packedGroup 6 0x5b7cb55942097b32e3c5d292c715a22e5c9178b069383002c455824f001e1ce445788ad23de5bc44798b9115a650f45c3498993e628fc541892090ff27ac51b8a7b12411ffe020803d0cc9002e455800f2d420764005866d17b25aac4c487090e1a27043ff887f17a5262632f90c52cae32444c49055002e123c08d4bd983b2002c33688ab049e5a8463187090e1a1ffc45788ad29d6123416190af257e3bec03c859f047a2024a1b85d32c4a2f62631c66d0cba197c29b853313120b149dd88af115a53ac24694db215e0ba44d6c23d1d952626ad480c52bee1234921400b9156093c00796a103b222b4a6b800b0e121c344e087ff115e17fc43fc013091a570a2ffcbd90ce217fa3ffc70d0e1257dc24680108bff26244cc8a15135a29444d7400b83b2596c8f98c630bfe006c1628d1d2c7208f42a3820d290a099c0058e1e8bff07642ff859f104a5bacb1e80408bff07642ff965a849f22bc0ec96a111560f8c00788ad0ffe1c24386887f21da19b43ed8fbb10ee53ac246832d1a06468415f824f2bbd468671081792152105c11d96dc9a07013479682a11372081c68150ed87c6478c8e483390fae19c402882a1054629b45348313049e340e959840e90ff0764b5083e31c4a07643ff870d0e125a8445583e32842472419c87d7138219c402882a1054629b4afb954c8fff22b40ec96a111560f8c007887f2cb61ffc967487f915a0764b5088ab07c6003c33687db218a3eec32f91df19224154247848d29d51ffe0ec96a111560f8c007965b234222b4b5081d91a061ffc16290ed2c5e20142d2848d10fd541e065844101d551961cf8d92a59f478c8d0c3390fae5a3a7fec09b013205dc04984ed0592171ca664d0383b2468400796a12cb65b24a83801d18c757dc0bc848f091a31d48d845ff8da605c43518c630b4e00f2007c8af2d42122c0ec83cf195204641c78f27001e1c24aaf830d0626105c70d84d4801f5a84245800f115622b439c83cf071e076465481191e4e415470d85ff259e5bcca1084d509a20cc420c92d714d2165c34d86a51ffa233475a88f31a054b3e33692cf218a3ffc00945ffa57e01e42cf92e70baa43b44f8400f83b25a841e78ca90232122c718838f28ca451c0508a69001e168429e86a30d3605c445586d30b9a17442ea85ff146a21dc19c87d71141298608883d514c15be619796e384aa0a82530ca611e4d568e5c78b850e8e5b8a70fce1f082927062d395a310ba2702681cac516e6340c5b756f7893a570ab7ac8a1112e0c4419d56f395662bb45c28ad113922d22b78cb851692140c9f756ef901e2b9ab76c11923d938865e9811b1c415baea4286a2add30cbc15055a5ab4a2caab73cb2b2b4a2b62b69c23b2d1151961e991472da65192b72cb8516925b8e3d28c10ada70f4c8a396d2adbf197432f96570a6e5b7ab1fc65d0cbe2994b1f56e18b0616042e5861ea80b2c4c5948aa7280a2b82b6fcc9123f71a8c8fd869eadb70f4c71251e3a3c62e2aab6d56d0cc95b4e384870d0cae29a462b54658e121c34a325147893a451a1d1c39b07462adab54c2310efd595e32e865f09de58fe64886a2a9b7576cae793bd85e208f23ffd6c90d3e1a6c0bb85a50ffe46c28cec65d14ca1a6a8b8c8f3173d40d6207846585ea1192753c2f5108534ee5c88b871bee2d2a530ca6d07250fee01e803f0725076645c8fa103b25b6c1fd480189aa133c0cc81ee87f707645a78b5d11565aa20ecc8af206a076445c8fa107f612447eb95e511d25b4461186d51bca362486489b12d565b4a1fdc8ab28ce0fec81a81d9115622b4400862314c22b845b98bfb97862bea530c62327d22fec4798aef1b162c22400c8b91f4240d40ec83fb14c222ac456880116de2de469d8b3c94c3122c1e78391071e5aac5449055082e42a47538db0900322e47d0903509160f3c1c880ed03b20fec4568739100229847c98eb51bee2d2cb55919d156929864798b86900340d445c8fa109160f3c1c880ed115629821fdc1d9115a22ac40094670e72188c1fd8fcb96de396c57d43fb8c4640d40ec88ad1156200439c8bfb0d6e3f2c47983fb1a1a5aac55a4fcb95fa2e1c36e90c915525aac9fd4bfb8c464fb4a6d96ab1f95200681a88b91f42122c1e7838f07224afc03b8079104a58fc9df89f1272e1f5cb5a880083b322bc81a88b91f420764b6f849111d2595c473870f1df64ef43118b8b0e722c0c5c98bc3868630b20ecc8ad206a22e47d088ab2dbe12444748bc303b25b448b886d517f600548f68de500223624864803b13623a941f2867928315b7e456903511723e84b6f8b8b16062e048ec8ae8adbf2dd41e78ca901da3e4c5cf53bd879e181268ec2c52dbe4ef442d801302ee105468e8446adbf217416193bc97f7076400994351cd5210e421958d17f55b76189829aadb72d5c6f895e52da24c928b8c1d922e239ac61156d9abca42626f2ca6923da37947c856d7a1520b223bac5270ee95b5648c891f0092086413d56d3955e37c4af28ea52da31c44b56c4a511d140d645688ab2d59076681a817903b139ae0bb95871cd53c862519435094a00547904e6b81321c44b668e6aad9f128c2528a94ad9b169c27656cb89461294a75503590e20b0c81a85a710152f0e38791710b4a21bc5e186a323e656342068806ad5b5ab45ce96ad2811) (q (ReplayFast.packedGroup 6 0x76445688af115601a43399215028e0894247848d29d6183439d87430d4a07aca5b4225a5ae4154ac98297081e05dc0b88877107a42ba034c25b052622b445787391156076411280532de201a4a6a855f2c72574c41382972b92123c929455f99a2541c8a28a3d15961bcca394297a5ce4afa034c8ad04b622ac1128cd103b22e7c2b28a3500d2123c5e2422584b622b445788ab03b2390c112848f00d2157c5cf4069946a01a2112c1d904b622ac45688af1c860f8c14990552b2605dc0b887e1044a4b5c03d8333099d089636092e7044a1a6a149c1d909160f3c654838f052e0a4c37c86fd2abd0a4e1e7848b03b247bc14981eb0cea051c96b84d0852f0c4c186841709aa07ac5444293879e122c0ec88ad115e41548f78e331a0e07ac33b9607052e055a12dc8ad115e22ac0ec93e304b61be437e8a1d139a19cc3ea86191186452410a829307d205248b9948b29890a4e3ea82152a5e0a4a50ec1d904b61be49f189cd0ce61f5430c88c325c645224e6c25b0daa512c455923329011526ab28a1c84b74f8c45688af115607645e6854904b6273466896f128ce50fa4e6c25b03b222b49f1854911562f3445788b90fae56cc02889cd18ae119cace4c57ab661f5c45688af115641540bb81712bf6315c73586111f8a1d0ca6288c1066a0a8c1798e8098af0cbc87688991c8244d442049cda58e2d245ad9027171d096e0ec88ad27c6152462b825b0c2227346b286a52a925a4a6b2c611013a1a6c92085f726612f667008b40939b22b445788ab11725bcc5ec867713992f669cc92c68a931f546b2425b915622b40ec8bd92ad61274ac9905527c615248ae91ef2bf62a2446087430e7e0e5c30b869704b61464278803ea2bb315c4558bcd03b22f64ab5849d07aa3ffc892838f01da08fc4568cd1115622bc45c95ab259e33449388b5122ba2df2ad5d3e9258e2e3ca7a96e4aad7426454a88f5267d315e0ec8bd927c622b43eb95652b66359450e86112ad605e4afd8a890e82315c36094c504a2146419a95ff113d55ae34f86a3298a0cd466451efa0aa2a241c84a1da3da28725e6d3e3115a22bc45581d92c724b9cab595d3057a209ca3c8bcd2b9211842a592072b5656ccb78954923dd56ce3eb8cdeab5758e47358d0308ce51b4aced54929b555ae45688af03b25bdc5ec801523da29a42a58517143a0e4c90383d523bd55961e99146a5cf01e436092e6aa8701341f39418a72f4e5c5028806a92f19cc70a8d072d793a46309873125ae393c748807aa15f26e403d928329360074a4b94ea937b26f45ab42938faa38d41498e6b113e228418b9035a18240d210ac215215e12baa97c7d51c6a0a4c735885d113d53b63a787f6a9b72d745848aef1cee2ad2a36cba5160e2cd423a946ca92f1834298949729d94fe637e8d02a617184437c889f066e130ca628740a4a73a9499289b11fc23e447ea80f901b20e7c9854cd199a2494c59f5145a7d2451493894da947b4fe44238a3caa0f2e445ae8b4b0a4a36a2a6dcb51024a2df2a6ccb51167e2df457e952f158d51cea398b7ea28b45145a054d5aaca1bf47104e438fae390c66f8050a4a7494c5be546791ea4e2aa1eca89082d4e2e5968abd165e37845795339ab6e2334407938aa59f2d0459c8e012b6548e6769959d08ea56aa8f7cb37170e2c245778ad3085e0e8c1a18c4c9f8b3f1433b873aa3bf3a947ea8e45136227247f051ad86760b8c176840ea3430bcc11d5171a98a575289ac46522ad43b604c809d062e3bec20b840f053a05c489850af861e227a7e2c7412bf61a7a735ca95264a4cfc7c88ea513363f82727c32927b11f8668383e503d619dc8a882978fc20a5c26a4e2187ca07aca6c482b857a20ac404455f9bba157a6f1d56b171528761e98c5714da0e42112c051173e21dc2b287a1143a4b5c03d93770666525c15182250039287603c85972da653ac24682bf143934760f586770e7d15969f494330aca2df467d8b40946b1b04a6292d7146a535440691e4946b53144cb8e2314692f165f48d6d003a0b145e288450abf157c5c5410186860402034cbe90d36550c9738a35002601a4ae782f12bb528d600e85a71ada1b0428c8a45146a57fc2a44d0397da05dcac9958701252fb604c809b2d992f660bb849f2152531472741d983b2002c38580e721a622ac4578bd91a0646b4a7088e897b31c2c45591f517da16dc47484a309422ffc5ec923897db026c5f684a51cd6579a681c09b2d7d2f662fb96ea80170764b50800b01ce1c2438688ab0e7222b468e866d29ae1f545ec91c928ce340c5698ba5170e4cfc6b88331101a3f1475a4d03a8ce340c47991ef158a2dbcadf885d1ae20cc40c24d1d915a22bc39c88ab03b2002c073870d0e125a84a6b8bd918c6519c6f18d1d16422dec5698ba516120e74b424d1d9bc6340c4798b1315f62b145b79541073a3132681cde3160e2b441ce95f298c70f8c8e483390fae19c4b59805122692f661e78a61049e27065349338935b08747a8480181b20d9a127c33109262002007c31b1015002eb5081d91172003c12788ab001627043368c630e121c3445788ad17b25aac3ea804f1a06388400982bf091a0cc420792d7087e26b47204d038e1a1c2400c8179002240dc70f865b2a0d2f668f7917117b1318e0ec89c10cda22ac005800f2d42) (ReplayFast.packedGroup 6 0x39dc55449a5943a2ba2276c0eb08ca26f44d28069137a1f1c3e2805327c61194075899709da22b439c809b0d82531496b82b9081e122c524ce21143b2e045578acd13922d124dec46527c601a4075899709da1ce4112825b1a0e097c103869b298a4a0c2338b57160639dc55749a58d3617ac92049978a863a62276c06908ca03ac276809d11564f8c4cb87b9107a02cc51e958b02f2564c351848b0bee31524cbc06904b61a6c35186c102f2025c29f84f10f2a17c441688ad0a3120b668386730b063854027456b8e925b02276c5a510d6575a075c46500d203ac3df856b09da006c67880130d7f05dc8fd44ed80d21194075856b0f7e1afc5e68bc522e21b0427692d7066e26f400a848f19963862276c46500d203ac3df856b0d7e2f348b8882d137a13b44d284ef240e265a4dec7bf01320ad4526840e932f20b403480eb0f7e11942b586bf178a1a942af88ab115e1e5414b879b10c605dc45684110e72119c24f82632b6651b4a6d88f52b4920b603480eb0f7e11942b586bf178a1a945e691710abe22ac457841905da437444c8863002a13b4456817709de41543cd8467093e098cad9946d2672536a2b5c8572ba6104e15e8827100903ae209801b08ca22ac0758069115e22b48fd81770026565c2b587c7117e08f4178937727c115ae00d91fb02ee004c12e82bf2b2e22b445788ab10ee29342068311081e20b41788d07047a0f8c15088c30ad60142416c01b1b7a16ac34d86a30d8a05dc50e441388ca22ac0758069105a1ee441e87c7115e1afc11c958b27c645c403c949b087e51f40bb95e90825157e9ab8e9888271afcac587c70f7222bc11c88ab107a1a8c34f84ef298a157c15a94c3082520b60758465115601a443b88af0d7e01045e284ef0d8253142768099149a22b441e93e329364b5c88f823881d7119403480eb105a1f1445589972ba622f495381bb0026565c179910c932f340c3b9482d81d6119445580692ba620b4526848f27c120b668189bd05e6565a075c069105a1f143dc846511564b9cae9861d01d629245f48997002243748864a49949221b49aa4a499492169c52240ebaba601d445788ab01322fb49fc8093248606ec07586770e8520b623288ab00d24b9cae9882d27f2123c9f1482d949a564c4de8bcd105a169c00a886d14891afe0bc8c4f17d1119603494d70f7e119435f8017003633c4602809b10c230641128a910f2a094c12f820b2606014c2578121115e227c26184bf0976230c20a94290cf937063c9889a9b7b01dc74a46bf80d2535c3df8c0510c2096c3ca86a30a7e1afa602d4d71156119403487bf180935962d2886b180d315e15c841498ab17cc6de4c4fa9323702602ca4d091e22bcb5f4a4d852e29b45ff87968da70c7443e446580d2535c3df846518321b4a232d4d71156564c03487bf149a026c04e8861044a096c54887950a7e17b404b8253041638b420b817108ca4b5ca71889688cb1efc8d68e07115e11925ddd3ed0c962d6a526c0690f7e1b4e3698a4d1156564c03487bf17762f345e291f31ffa0a5c00a85350662218cb5946d380d21efc3698a4d99e2543c00946d39156564c03487bf17762f345e28a4d09de13b4351886302e21e5c369830d0baa173444d4bcd807e01043cd4bc58d361a7c0bb829709de01025ddd593137a215c5028a4902e23152526c8ab23e601a43df879b0f2a218c77d82c902ee22bc74b8412947b14fc5dd4a39802a28d600987fe943b44c4acb49cd95c60d0c57e429396960a4c57749bdab26340c8868015002601042b248778f361e5418d887c8fc31f1c12b879a8ee7313c43680128acb4d4c8df455f90fa36f2206c79704ba082caca92b686832d445c393d520190a5e3cd8efb0f2902ee3e38545180a02ea12dc5f70be61e52112c7970bf61e6a073c721101102ee2a2803f0f3501a60ec80691da21bec72980e70946129439c88af115a3fa40a395e512c650d400a8e450022308c05d89b52b66203c6b88fd4828f01a445688af1156076437d80e71ca612944728bff0942128c8698ed1044a19cc0a396cb0c1a21bc2fb873b0e8620f435194c502f210349dc84092bf6550c1a082f7041e08e400d85170af61e84a1993e90ed22e02112c069115a22ac0ec86fb11ca039c72996cb10de478a05dc4a50946119c7f08de5264a39dc752406983b222e439c806901761bdc0734069915a22bc45581d900d21bdc3348e990cbe0a5c12d855f218a48540a391ed091a08922afc6f70cbe0a5c8ce8a650d82531496b8773081e122c246963f236207ac2a4c5ed0e85096e0ec80690dee19a432f88ad04b64f8c3ea8a38852f05dc0e2905484b701a40ec86f71d3219a432f88ad115e1ce4455919d14ca1a9436294c50d461dcc0bb825b2c7e4f84ad9939719a25bc4a1f8297085e4e2a14bd339287d096e0ec80690dee3a6453286a302ee19a48ce94c50ee61b14352851b0cbe22b439c88ab1f8207b49f193970e864fa430891b10a921274668840f0832096c99c8b4b05272e1c56989c91569096e5c78ba5285e1e12034c8af03b2096c14980690daa1be437e82970ce6293458194eb1d22525c45f937725ae1b043a281eb13790a5e4568739052e12347229325184647647c84297915a22bc39c88ab052e390cb5d96f123be570c2af429796061f844de406984b6))))) (q (q (q (ReplayFast.packedGroup 6 0x17964958bcf01fa179236dc6db2019519e5a78b1316de188c9215457807200d4a27d1751455512e9928011002a004c9478e451fc2188c92189b4a87f094c112519d973646745c0543597362e043d78b44a8532d1c2818b82977b2ef45b752a180324a82a07c7ab1b1d4a8629992a0a73b4e7458d49a9935221529fcc7471a3d44ae118807a8dbf1b7c89553d9a12a53929cecb9317161d3c04c809d2ad2582cb1a84a71df64e746e98396a73b0e3cb048396a733219c4725381a3ae4e0285ac85921694e5e45a8fe0a7173f846258fd4a6cb004c6398011003a217c735536190be2a029aac7c717d1488603488710e221c3c3858319062a2934674880b0f8a48826cfc62311521d4c8068d9f1add4d4e1cc93611dcd4ce626784d525ae4ba417a819908c54c6e24c8443081e0c5c47352fb96163c1456c52e796e21ea459e52cf9f822d0495fc7af16f949e6b3a88a8a4e3140c7554ea18e9245e20f8d4110c962c3a0cbc0530e1619ec388870f22a207c40c7819700ee066c97d86a1273a3a82929cb0d23f21d248d4524d8e9258c2921c7491e092f5e3e48bd6a483452ca6f5233866e22628f7c12b14a5478e75692da936f26dc26950b995d62d645588b05175a42e28efc259257143b687686a2a3b3013414e51bf87a20134b7c504194b6410452b51b1809a45228cec7b1159945c65c28caf171d45765d68bab15d545162539364a26b548c9268a98a23f08c414d50ed8be613bc8fd4e9387c23a4a0bdc0770b36024c0bd50af89de3aea84acb970e922e12844c04f0afd3dd624c887111d532b65a48b5b195a2e126b6cd6d0d361a7c2cf816b140a3dd282acb4f241e2dba81ad31b16593ff6af3954a8a9f146c2a7956c9cdb0ccc7364fc5866a08bc15149ab935621527e0c7a30f522cfa768ce3b15d13b2625188e89a233444756d5132b7d3a9e19a82a305e6226a751c013057e50d42074e9782ea47ea286cb930a1a1fd274ad01129bd3a4643a90889cd71c3c3888a80947b28f400a4e338a8a1e7a6e3c1df1b8d381e5ca8b83101e2e82700c7af0f622afa6f7c2572709359629a857a9aa74a6c2d591fb00ee47c2681c4ef0f2933c625392d8997f2a241cb4c738e1e1c4400a4c638e1e1c44a754c558e1e3272206c7bf0819313e388913297db386412d86a297d321b48444a498a8a0a5a421c25907a61e667a78e108ee7096c27782968d3321b440541d181665b440e845ff894a18820e8c0b300d207443df8df12bca103642f92b683a302cc03481d10e161c3c20687c50d3217fc28c80108d33006c009854510ea3b22206c0b303a21c3c034840d0bfe00442518e6a881b004ca1a8875081917fe05981d10e1e01a49aa851990ea37ba0e8c0b300d214640e88c9d002507462ff8069016614640e893548bff01a40598519193a004228cc4a324f107460348c9d016503ae1308798816703ac28c86fd00d202cc3df8c4f0e1a5ad40e48177013248ac0e888572b0e3ab20e8c069189e02cc28c809901d61bf4386817703921efcb5a922b0bfe386445586d50c42105c105879b0a8a5aac0e8957f11e65a9c5a74621813230122ffc7bf0036098c3cb88571809146603480eb01661efc70c85190ac333c40094519989e01a405987bf01d6386414b85190e36195446183cf115a14ec6318541149a22bc62a8e6b0bfd146670c851900262fa228cc8630662336c720873127b102ce07580b311561bf4a1045159abe2d6a12ec5d10a3108e617182c88167313c05988ab01d601a411c825d0f72381c28a8d650025145603480eb189e02cc455823904ba1ee4703944f11561ee470387c72b3217d42fe8e7f2b4e098c4058c731086122c1e7840b099d097670c8a4d052e1c6c2a086552bee2f4c4568e07002508e603488af11561bdc37c82390f8e1ee43e28e0700a629a48f691df26d6388211cc6f9149a0a5c3b986f917da2fa2059c8ab00d209743dc87c7189e03ac45780b3117e515ca3e9597277a4dda059d42100d209743e387b9115e08e441e87c5189e03ac37b86f928fa1234a4d80b32b1615146d28cbe81675314627806901d61be4a3e825d0f7220f405980190a2a1e442778c4f00d203ac37c947d091a1bdc12e87b90f8a1f1c029940f14921ce228ac48d1b4a13c434c859b2999097603480eb1c322934a3e8465197e13b414b8c4f115e340c00d959704ba105c20788ad0d2a1a6496b883d277a0f8c15085610176145437b86210bad340e03480eb1c322934a3e8465197e0a5c700935700d2119465f80eb189e341c75186d52a1634b2627c0eb00d24f8c3df88ab1c32313c00d8cf100261bf40bb81c91cbe561c4578e971b7a354a627c06901d64f8c3df8e19115622bc62788571eb6104c9df81711c661bf46814e33949a2fb495b4c4f80d203ac9f18e330132313a719c7bf115e38644558a4d1c662f340088e6b88ca32fa719c7bf1c32293400a886308ca13b44569035113138662fc85fd0f29381e886886d0586202c34c8ea71c3d380638d9357052d340e0e48d03179a169c8018e970821340e0e381c92129315638d932b052d313e0bb81c9180b5b5c20b4bed90da0b0c4058cbf0b4e01025f4c6fd2b1200445e644ed86220c343cb446586260c5c3cb40eb88ca01a407584ed0f7e2184308825b113e225c17795c0978b2b8c4decb5115fa) (ReplayFast.packedGroup 6 0x43c01e8c4923d940ee1f0804d20760a8479682070a963a6c084825523da14c47d0454b84d2027404c854aa077146c07683391d913e8601e81211edb089c128829e9d9345d45ab4ea38ba622849e5454b8a9600640904e6b838a12c2729c10703be38ba067c3b90692033c1b24e2b8be217f43a14de791663db269bc0b903122f22631c3570e7131563128b6c9473197c0878a38989f230c1ee8aef07a62c241a183e7156a0f8c59b88ab1a6e2e92620c9770c8130063568d208e1718ac8a646fb88ce07ac81d46df8e92362a286cf990dbe2d720cbc8b317262c0c5c08b570ad62ba20bdd3fd170d01be0cb86fb00de01a47298c510e223154ac1806f115a065c37d806f00d231440bd870b1ca6074438884ab2b6a22ac58d88e5108a50cc598841f0a1a161c76e942682f701bc0cb86fb00d2315438895b503a2313c0bd4bf995e62a7c1a5954a8e17065c03786fb00d222ac631406f80de065c37d91a5032e1bec0378bf900de065c37d870b2d2d2fe64b181970df63dd47644a85904e310444c470b832e1bec4b1870b11d253ac6008196935f183471545b7a3da29a49c5406f8b6e01bcaf28b9a8b6f01bc2db81970df63f4c4d79513190526be03785b71fa65b4458e89af160a0d2c5ac8623172a2a146168b8c950b01bc0cb86fb150a2392037c1970df639ac6f3806f253a2392037c06f1d46379a037ce6b032e1bec6f38c5500de2fe47d08865261623aa7d0c1970df62fe46518e6b1bce3154a5f4bf99bce2fe4af292969bcf16dc0cb86fb1bce320ca898a389bcf2fe42db81971bce26d4aee8f0391fe2cba6f3c5b7032e379c7d08e6b032e3c0c2db8de72172478a8fdca9d02022b5a8f1d1e32bba4a3c61196791f21478e585968116593c0e6f38f02a173065c37d8ca3135e2a527d0d3252bba2c92781c1970b6e1bec472885f16623b26aee94ea82f7065c37d817a9d4757945c94e6b9bce065c37d8e6b2bca434c5984e6b832e1bec6f385b72da2434c54a4de791fe2fe2688c4a111d126d600a8011002626d261ecb31074e2c0a5fcc5b7032e1bec5fc8c8311ca544c51c8bff0bee538494e8c3d0d4619ac2508c9097f316dc5fc8d111bce536c4d796d91739379e2db8bf9173a5b44b6c4d11832e1bec631cf0311c92fe663185b7032e1bec6888bf92c8a43cc0bdc015002605ea5fccc63032e1bec47486c328162fe443d80152c1a27e4a1691fa9a23318c0cb86fb18aa3144a754bf9832e1bec3618bf92815318e0cb86fb11d23006361924a8b6f065c37d85b727322e6a385c1970df6502c18e88e88b6f065c37d93950e221c3c38585b7118a23fc6008c63198e2cbcb418b0a98c7065c37d87110e161c3c9ce4c019716331c81a47cb8932133a387d4b9190516de0cb86fb0e221c2c3878b8f0f962e7443385b724d51f2e04e91192c691c4643a88e48e1f065c37d940b273221d4b22470b832e1bec7644197832e1c2c03491c510d223949108e6a8e171c2c0cb870f279634444b1470f832e300438787112642318c411836f10b21a4c401470b832e1c2c92046db8c460e8495e95bb1de61b6c36f89208e17065c8a587cb26e1065e0cb870b11ca23a418e951314724a74af281d109224dc20cbc1971bce01a462a8ea32aba1c446278c5129293a8e80892d910ea525460488e49bcf065c9e594df1bce26bc91695e523c5379e0cb8de71d4642e47d092352cfa23f4935d4d5172d46660ef903aa173344486994de9a231c3c3888d109d47065ca6f8fd727953a566aa8b589bcf537c9e58e9518aa314496d87111d59065e0cb89af1bce01a462a8cf12ab9379e0cb89af1bce328c24b870f116652740cb8de719461c3c24b88e71d4621ec98d964e9bcf26bc9b895e5245a4c824d7c7111bcd065e45589af032e42e49358cc7233149ae0cb88b1217249ac4d79640a4d73154628901129de23a285cc197116226bc3878711217222cc7eb944aa17326bc0cb8ea311625902751c7110e1e40449b24197935e4dc4459819718a23e84458931d27d23a8c481926a832f22cc4d78197217149ae31192faa1733e84458931d0a26522a751cb7328ce2b820cbd3710e1e1c44990886725b20c6493a819718e72c945978b2b0c461d2497d4197a6e21c3c388932110ce4b6418c84670daa1e7c63080710a360fac0f881972172240caa449af83a222c4935956921a6110c387871126363a8c6398e451fa6379400895bf264a308c4b48967006222cc4da89af0c460e8401595bb0dbe54eaab4c1d126e255acb6895e52ad223a2ab5c1d126e21c3c3888df126433f4c99095bea4d7074462a96d124d64044869849118e600440098c6d003949ae93588e72ad3128cb678fd3120656fa935c87510be49ac7e9556589de1512aafc7c71085557620694ea82f700448fd91f7002205ec2d5554b97c62c92aa4cb4f15f62ca490f8aa6aa8720dc44d552f8f6e1e5288dc10f2235544e0e281c121da30f251cc0111471543eb62863caa0f082c13154e5849209e2a71cf2d040e09a2a6dcb97171e53563a794e4a96f2bdc1d08adca9375574581505192461d5482845e59246247c48685e501fa0c12a4ccbcf121a247c4a082a908420594201536389524d8c00883faa3332394474849b17ee4662172c2e50591522e9f491788db714a436d4efd9dfa0592a40c2592709)) (q (ReplayFast.packedGroup 6 0xce45ab86232af218fa099c3e1009a538c1504109801619bc33a867907c2013408480e1002240ec19690b905423bec9e586151136174c2bf4109809a0f84099800b0cf204241138091007e53ac062804d07c20534196914d06da3cb2113c00b0cde19d4764804d07c204cc005866f0cea424401fc3e1009a3f1401f807a821301341f08133001619bc33a8141116a40ec08490910fb200fa084c6750cde041c33c804d012200fc9c0801d0a121a6c2e6857e807f0f8402683390c2a3bfc2bf8509007d002e06283e1009a054c6508fa11d26033407081df1166042411381330b5a152c38d871700de002c04885808e37152c11380c51d26077c02683e10f9222d497d8015206d1c5e7648581a2921604b7085cb1f8a01ea2a5c0c5009a0f840a980e102123a4c0ef8227026616b445980cd1f423284020853509de1c5c76480c51d2601341f0815301c2089c0ef8133008214d400a8cd70a951c5e037800b01221a6c8ed91488b5b198c29995a8844f04240628c1f0b5a042402680c51f423284113806f0016024438b833300f6182c2cb94f70b091c5e2d680c5009a32841f0815300de002c04880e11f420a847968207007e08bc298938f00f516b67d0804d0f9214e42c1860b00f60a4611783331e59089e45980c5009a0f840a980e1019a3284764909107c2013419c860f05423cb42c182070a6200fa084c0c5009a0f840a980cd02123b642fc85ef0fb21f243ed80910afa13cc6234109818a3a4c0ef804d07c2054c0708ca1020e04cc99e804d018a3a4c0ef8ca1021104ce11382910025042633081078e2e01bc38d40c591660314087810b02121f6c3ec87d302660f840268c49020e20f42d693cb2876478c38094452405041e062810f0216041c08487db012204cc7d0817d02220f8402692211d1e0cb418c8299280e089c03d803d0a121674aec4e8fa3da12c429b843d082a0af4162807b007a14247475221893244448f645ad82663e840628111020e04243ed80910fa6013400d85330b5a15f428492e900f608bca0394c304d13e861f080e503ca39ba2d6d44509e2170c2f585ac98930314087810b02660f840268fa123c614cc2be938d02660f846248e6f03ca40ea624c3e101ca04bc62451e3807a089c14891ed0a6e15f42f790c49f4304243ed87d91f4207ac9e551d7a80e01ea7d0c10909e61f6c08380910fb204cc1f08e6f019a311e32084618c4a2d9a062c10702121f6c04883e1018a043462380cd01ca04bc45991d723c611842798fa0a3c7183430991ed09263122230c04d026604243ec80ed08c215f28ebcc47019a041c08487db21730244764c7d92121311e08381090fb602443ec813301da0f846238e6e818b041c08487db01221f6409980ed07c201340629151188f07ac96d409180de0242062c1090fb204cc07683e1009a077c73780e5018a118628d8ec8818b071462480cd0fb2118406285090afa184c2e685c32aa222cc8484461838a31240e387d30fb2006c4598c4708c215f48eb85cd2aa242465ba8e53244218fa230c01b09e6118466e95511f431904729c6250c462d32623c6130afa337439e4109820e04cc02681090136043c45a8c4700364242623c13307c204240ef8e6f020e0434026854b86e65a22084c107026603b41f0804d188e39bc85c81eb0a9647b429b8ed90a6217ec7d08017021209a41508339098623ac925454b826642e408383e1009a0cb479682a1044e09542a5810b0a66196c3ff4c47820e04cc1f0804d01c203940978c47018a394c2c085310a6647b4090832d2dc5311e00d8227116a311c0098fa10a6e40da729c0c50a124ba403d833323c5041e09983e1009a1f2497d810723da14e485c858301c217c46538c9b0241041e3e483e1009a49140998107038a077c0498e6f0a6a03942c185810b963126974950900f504ce1f0804d18921f24922813301364a7495c92e8826701341f08c490f924bec099813923da14e472992e9263649ac1ba531ba5d2135a729cc490f9201347299086a5f7095c19682a0a573041c0498535271d4a760998c490f920f84026924502720dd48a691ed020e071404984cd0a6a49ae13e879aa10f14e4305857e9ca704cc62490870f920f840269245027219d433c8509007a394c08488b3253a0dd48a691ed24d6089294ec7c9087a4a74150825709621352843cc490f9204cc33a867907c2421c1ba8f2d08a64a7619c93caa10f19e462487c907c2013492281390cea4a7422992e925720cb413e9086a5731f2415082572572126c26a52db96ce2dd48c18b56a57347b497e85390c1615fc2e9889b27954a7662487c907c201349228139229a421c935c27d09ad421e95c91ed020e421c0494c498cf219d409c8c4918b6269a624cc4907c204e433a867908a649049e5833919823bfc488849b14d949063ec93ca989303b433a866f249604e41f0804d06721f6477f8f2d040e478c97482270cde19d40769241007a1424925804d0fb21854624857ea48319bc33a867901da0f84026810924961f6430a8c492481492e5ab862327a61932920c2270afe174c45993cb0672226c150831b04d148868f486a716d5478e8a682a1099a0e34134514d813a026419682a114da133285cc3e1009a39bc2c1858103ca172c81dd2e9271201ea624c3e1009a40ec08585370a66) (q (ReplayFast.packedGroup 6 0x19462cf882f0d8e0dbc6d3401f8ca256fc1fd8fd3003e23dc99f401f94d2194400980150022010400f8c23003a0ce461c87c310be5aca00fc651146a3a9400a801300221ffc4d8919b003d28d60378a752b7e0fec7e98f4b1fc222cc756401f8f0247b4534801f002a004c00890d702651ffe0378a750ca256fc35386250c7a140c72294eb067230da328c015002600443289325146a4a043ff4a35802a2f4c3289325002228d25e9d4eb06722f4c7228c378f9e4d925e9c651264a1bdc53a88d729d630dc4d8826b17a619ac3978ea50a0618948598fe10b6e316c6be891097a71944992801517a530de00980150022010401d8667003a237e30c87d90b05194600a80130022194400e477d80260054008804114d233a43cd89b50f7a1d244cc46518ca24cfc0378a750c5647b4534801f1f220054009801100760ce43be87d90f8626c4611852511be3f841eb8299186e345c7524c3787ae07acb24836d0299237e3be87c31846005400980110f9e26643a38651267e01bc53a862b005622a23bec3390ca24cfc0378a750c5647b4534801f1f22004c00a8011008200ec150829d07ae0f8475280f90efa26c46c08c3718451df630c857f11421dec8d0465187f63f4c00a8013002200ec534877d13624d7c61194eb0f52149419c938105420f5c1e583e11fc23e4475280f91bbe384c46f8650a7031df44d883fb26be308c0488e8914e94d7e009801500220104534935f0f351df600980150022010401d8a6929d60ce430c87d9053a15fc450877d27014e2619c87d919794e062e9851692db1f0c4b65365802a004c008803b14d20a8414e839907ae0f2c1f0820f1fc23e44a7e8ea487f7004c008801507f6007289fc49707290fee9c083fb1f224c9400980150022010401d913f136242c4adf93650cf24e247525365802600540088041007644fc4d887d526c94e0689f89b10faa004c00a8011008200ec9c05389a9264cfc037870b14e944fe009801500224e243df806914ea22b44cc933d227d4e260098015002222b44cc8503271229d431288ab232a42629c4c013002a00440208a690f3601a29c0c66d26cb22b481b533d8c4a314e3568be098371f5c62949c18f7e3d6a1fdc015002600444e083cf07f52706009801500224d944e083d323da29a460d8fe1267a3a9406c8a950762010401d9381264a4e24034938b216219b438c865ca7173f548f68a6918363f844d88dc32d5d4e2600980150022010453487bf0f354e06009801500224cf475291ed14d2306c7f0804127021efc2b2538180260054008806914ea3484356913ea16319cc8585365a3da29a460d8fe1152a4cf475283b1002a004c008840d273e260c6a88fe8a67b0054009801107aa0fea858c7d521612f4e008801317a54cce30c857ca63b01d415e92a2a63718b43aa88a891f723ec5bc4c898cce322297dc1a10da1172e2e585d10e814b6e35b8ba48217043c085856100794ae632d81c7052d4a7633692958a761f14943c65d1c320a5c0e38660a4f74a543cd526b99723ea40879332a497229c1dc8362979b0e1c23383ed08360d1410783ff06c60a94066820d295d08a65d7854104b21ef4112948124f62f3470582292dd9491658588ff250d49068a4809b1db2488639d8743033607b28f1c5fb0b05476e2c588490fe9439e3398e14a1731ec48c3509180de2be45938b6716ca21648a94fa194e601bc5494f998dba1b5c584806f15f13e5e6e0806f1a9d3b4e15683fe9d932e9436c8b6a9d6f13ac8734eb58e922cba47dcb3511f62e92751cbbd0c793a7e3118b4e9d1f3e640378e52988f1514981809d188d38be7cb8eb729f5371e7698b069b833ad45d24d4f96c22dac4078b6499b73a7c5a64ca19ff21904642cb490a062e12624c6172de9311e4309330983f1ab459a49a789da336a41ec70319091f6e12a91ce8e372c245c8824903a9148e28f852317711c5e8f48b6b0d4e2de22d6cf3307260e4438186ff14d916061a18c0c8ad3438c3aa881c8a973cfc49743418d0a19e45a285030d4e4e42148c25b0b55003e64b800e844f071c083414185420a7c199823a8213329c5d7849517fd031629a850b0afd00fe02683e125f60ce49d08f2d14d2077c01f82f109ad00fe026800b06720f849d08f2d04a600fc0ef807b2332135c0e2819d029900fe03b80790c2a08ec287883f1b8215fa005c3e1009a03142c081090f924bec922814100f6002c19c93a11e5a089c53481df029a038401f85352a99089e30a908710c2174c44d400b801619d433c89a6828304243e48290821322cc00586790cea03141f08109019a38bc0ef9241044e0ce40a08efe844f002c33c867527950506a06800b0cde19d40628cb30266027418d8319020e23ba084c00b0cde19d433c80c507c2042428d85690ac622d40a083391dfe08fc1138cb31bda04ca113c22716b22d4c6fe8b50844f089c5d08d4f16ed089e31182270c7e0d043d19526844f18fc1a08cab2a4d0506848806f16ae2dd4311863f201a1adc9f64109801616b40a085810a96042404e866f0cea19e485c822702663cb41b68d448b5b16042a58109001619bc33a867907c2013481d90b9044e182c751857e8b0303141f080e503ca38ba2a5c0c5009a0f840ef814d0132002c33786750cf242e41138f2d02660db424a8dc6844f) (ReplayFast.packedGroup 6 0x3d2c57442e988220ba40ca807aa84f0d0ca32540b9f764f8287cc6251ff218f461480d701a243e2a03c2c508293cbe3a88f2e8eb7126c24c875aa7fb12f499353db8a824f4e32e86ff2573198495c865ca763386414b4baf90d22ebc6744d27813a21ac693539da6ae150c008843d091e05cc20847fd8b924a143fe5397838e45429cac48f081d4e3e435886d00214e2e2478010a1c301ec36783332c9109f6870938b099e0cb413e8797044a21f29c5c1bb294e2932870c4d709a209f48708796a7032ad41d68b08a6cb2c0c1d68aae983b199432f853b0d05025e0e48c1c812b1f0c19c829a8127024c04b809500211ff63fe8794a6c3119c1be535f82f64f6a992c857104a226c2e18802a6431ab49c8530d819a3fe2940c8250c2e225a5f7d2812876215c3e18797250250ec945940d10ae1f0c8a08a05104e0ce4720889f0c22095c0088bef0f294b9696b848f09a52fbe9728c03192e4b5c2478beea5cb49fc942528197462e7c42b87c3104620144018897150a45042e19511178e23549698c9720f947b60f586751d25477e12c87c320f946961f2867111853ce633881110cc23ce432f519b8d5a2da2890c86310c20042889c7410e7e18643404d839b06199286bc6e716d5412e7f6930d176d40f61248dfc9fc327d42684c7598ea1694384869b032a21ac73f8a3128be27a4ac64fd590c2342c4ba85f52b324b946014f918a723b02273c40107fe1a24466820309ce16d41698f0c9d6b2a8c5608b3913922d42756c7130e2a14ec5eb80109d4b0b8c19e4e4597162c0c9d88acc9c27006c03c85d32521194e4518039006a194a6f2cb0f06962bda6d3c3c71e4d365e42f8fa89af71c044754c819d6a2caa46fc675009a237a611cb3700de2c9a5e9c4a70952477c0084baf992e202a0f9c04d1e6604446bd81bd03e52a56a40822904b22ebc5ff81c5072500ae38a871300552a0601a803703aa286a53ac3e1190129a64a7890902c20aca51ac0110e0a469250ac6e70c950f6e1ed88c29403239c5d149b594a6295c5458e3514d526c682c810115e52666254801093073a3c45447ffa8ee239c2fe88e88e1f027425745658a062a8214fced92dc100768a591bd002b412c1fd40138e021c3a008c0130022005400e804180764cfc0159361184500ee0158c23053e3f541fd8fd30026005400880410076235c47888f729d62804adf88b31fc21ffc4da856513321ec410e87490ed613cc48e8c11136115960158c230026005400880410aca1edca3e49698f6257b20c4c36506c2062416f91208fff00ac6118015002600443ff885700391ffe01587fe8efb01144b2402b87f63f4c3ad8a95005623e499f475b80260054008877d140228544c183fb1fa60a7c7ea88b31fc20edc8f68a6912d24f343ad496987f63f4c14f8fd50f56004400a80130efa28044598fe1076e47b4534846712d20d0cae84a1587f63f4c14f8fd50f56004400a80130efa28044598fe1076e0d144b4c8b113321d1c4d64967904220123bec3fb1fa600ac478933e8eb716dc50a472f914a0d1c1a4890d1ace24bc42987868b6f122c1cb402b80de29d4312802a80630a7c7ea83fb1fa647b400a801314d200441dd872f152900ae00a801300220fec7e985b713321d1c0378a7500564264454829f1faa34643d5896912ce00c43568ff92c0a18f427e875b04261d9469b88cc8eb701bc53a8015002600442db899907f63f4ca75829f1faa1eac3a396051ff234644b4896700625a643b489b5101a216440188050b0e16a4975807903020b1c4918d971bc900ae00a8013002216dc4cc874707f63f4c14f8fd50f5622cc7f083b7005626b217ec24907561eac3c388a507020df40d787510f1640ac1bd80f901fa36445e7903d05f91cbe1cc83ab227e28522dbc3fb1fa622c484c94eb1d5a16dc54a939700260054008806f14ea3fe406686ad0c4a0fec01d91ed005634346168ea5136a07ac4108859029e200c33a866b0b0e16a42e185c72a6e1a222dbc3fb1fa6005400980110eb50cfe177833e853f28d499f806f14ea007c00a801314d20044312829f0d5a28045e994eb1fc200ac458899900e232c4611429f803e00540088013146a1df450a826b0b6e0fec8f68a69189600ec99094eb053e4a049928d5f1a42033475283d128321cbc0a6477d946a4cfc0378a750c4a0fec7e9801f152a004c00a801112d200c41bb83a70efa260c255834b11fe4c845008c83264a22cc7f0841b1abe1d6ca8789988efb007c54a83fb1fa60e9c5408a35267e01bc53a862504d60054009801112ce00c41f9877d00560d3c1a6863f0c7a4e5c34586891332060426e85031b2e243c5e78941127224640b180dd0096073c0d4812a97a72a541fd8fd3002a004c00888ff22251df61fd8fd3003e2a545e98a35267e01bc53a86250efa28d499f806f14ea005400980111afa26d400e806f1046216447388051006101c2d485c711a935f63128c2c950328d499f806f14ea189400a801300221b545408a0129d631444598c231fc200ac4588cb113310a7e51a933f002a004c008802b003e2a541fd8fd3076600ec5348a151bca260c472841b20b20d84752820f07a20a7c4458298986f1fb44544bd391fe42623becc230efa22a2540c01f152a0fec47f8fd2946b0fec7e9801f11f22a523ffca811845)))) (q (q (ReplayFast.packedGroup 6 0x157c3b9828d01760cbc03780b3066a0b2c3f0820c8abf01443f0806904fa02ec3e382a10abe006ca1f85610e1a21de03780b31182354c32f455f80d221dc33486f7191e157c4cb8dd290ef01bcb5047e180d209f4aaf80bb0f8e094c12b817580d201bc455817518324d5c18892b88ee701bc034827d0f8e22ac46183118cd2560213ec8af00d21f1c03780b3115609f4028831107a609648478cf31e3a0bac11d431186222b5c7d79266862338bc1888ab502f604f45ae4311a7b223d4579942317f109f6457806900de02cc455827d2b0219ccaaf940b1c5e4f641cc88f517f109f603780b3235505d600b817500224cac70c827c82eb1c340ba427d84b65baa0bac01901363a5a05dc0bb0032005c45780690f8e01bc05988ab28424f841f190e72abe230c028866904fa0a8c0ba8e19275221da0bac333298a439c00c87c70fc21a7c12d8175149109f6959827c817701a43e388ab00de02ec3b9811b06221e5493e84eb04ae28f4ac493e107c6078c3f086a3038213523f0c3332b810c4603780690176046c45587c706221f8412b84ed0a6a014415083e327c10c4603487c70ee601bc059958910fa026c8fb411b915601bca1040bb80d222ac3e3806f012650fc129879710fa0c4404c942100d2024c12987c7017619a46188c8f00a2046c1e982a0817701a43e38093287e01bc05d90e727c11dce037859b0ee52fe65fc8b0a8ee71dcc6818290ad0315043ca47738bee21f4b2580990ee51c464748c9d0e2259f62528010acf3128468888e70bfa579c43d92ad062e427420b844d019205f2133c31904cd596e38088e4acaf2a745868abb13922c52b27cd0d0c7a15945545645866e0b9c7b7564183764a9ab1fc71317ed58f66868ab2ac7321bc4388010ab5f2a9456f8af92b5e2b0ab1ac6a728f90e961d2942315b157468e288691a16072408387ff1a4a17e46ad50f3a1e62664ae85631926a2a5ab17c73524bd509636589f4872b04e41ca4dfb9bf600429b1d42526c54bbe68883d509420e440e392eeac4b18945b1560d8c4a2d82b05c6251585582603c80750d9e2862b03cb5d0c562db2b01caef170e2c8459b8ee315a557fe5a88b0f15ba2c947718ac0abef2b5455c8a9b13922bd2af9d5df15f1579619b91dcabbf2d845618adf14a22a92aedceb515b9576604d80991101575e87995d1245a2662aeacabb068a2adaae9ca9f13922b62065c0cb012557469b495c3a9ee23a28fdd1fb15e13ebe7d78ae2ab57239c0e488e4a73300440839398ab53126c26955a7832a1042089cb21068a2bba01ec1130079567623f9474ab2f0c6c1868898ab2b19b43e2853b201656362fe92b8aaa323a4817c49b0021093e04c824e959317541798a05107e210245dc39911762a5c76a902f075a2af45648ac52aa223dc5698acd19463f5c24b8ec495933f8456488bb205e2af476a8acd227f48b4a9b48bb9fc222ec55e88ff2c0522ee7f088bb15932b4c478960291773f8489f8ac511760e6456681eb2b2653dc564849b0022184443287412b1a227486e84d6ab1b12ecac64ac983d6564ca7b8c99157e1354a9888eb265e2b2c422888d15921d3c90181250cd62b02ac9c33109321352ac6c1eb09a2562e24c9583893643cc008513f91fa580a7f0c399156e3b9477383b9152e3f84562955111ee04445698acd227e328c7eb937eaaff03b48c1556d9596203c56342e98baa43741745569aa22239a8b7c4cd22de557697b838ea4bf497c5e34fe1956e0ee454b8ee703d63b941cc955d15a623c45688acd274655a400886111fc2122c55d834524be2f1cab68740a4bf115492f556d91622b1c30886f90bfa2b0cae38bc72ad6208c74e8acaaad7235425d90289fc30e647728ee7156e0ee454b955d15a62b340f593a311e22b44ab480110c2213447f084430d9620e48398abb2a9a1d043358abf0daa17d42fe8ac12806200c6b08acb1a362b243db9243158d55a60f584951fc21b2c30b923f0e814e8e19893a2aabb07ac24b84d5159a0cc4a9bcca32bba54daaa8cac511ee2b4c5668ca3092e454c4328227072155360f5954b8cea1d1293dd27b0f29552622988d4aa77057420055378e0a0042a93d1bd239a376e6ed80109ddb2b7477686dd00de2bbaa89c1c9020d4f0e175833a81c7038c049455b8ab64f0aa7bc70529ed54462fe8106a9fb134426b830f067953de38380109c0b17e40e38010979b1f0c8ef8259179a0e5c076879b0f2e146c8908119037e071c5ae864f0c5654425e6d4f729fa1e641e58b3707a62e8c57782590f861e6c3cb8225149a38145e68b20aa2343b45b64bcd87322f323ccc2590f861e62a7ec2590f8653f2a7bc2590f8653dca7ec3c51e9e4cb2a7bc7c304b21e6c2a087972242345400d91df170e53dc577535987a24d62a7bcb990e9253dc59094fb9d1e3c12a7bce05072e06fc6024f1d80363c72a77c85b10ba004293fd27f200510b6215836500520da41a4842d219553ae0dd81b9072d538e3568b668e1f026c38754e191ea2c9a27dc90909f6242aa6dc6ad119953565af88f316d952fe40285f710113a364358e8ca973201440585c90b5152be47288e71be252760e48010a9270f2c6544fc9893a3f22a3ecb451bd22e02257c415081e070425754678e9e2dcaa32c4a509460042a25c715002151166fb8ce0a85b) (ReplayFast.packedGroup 6 0x2bc44558b1f0d5a2c44034955f0d4a3cec3df959507aa19dc46155958f7e1ce4456804f2cae42c4339861922e614e439d89a7037a4a3aabac7392d2a22ac5908647282222b4b588b1b162a5aac5f08b0ca31f5aac58d4f3ba31e565458e8b1315e2587c79d968b2457328c24b88e72456544279dcf3b092e55d279dcf3b2caa0e44460865f0e2a4ab2b2ac119251e48b458d561fa31e5a1c58955ef87aa340c33881111e4e01a43308f330bf2072438c5595acda463aa3fc50303ad463e5898af1163e22c445588b3162a2c7456b9595157647e43d883b72a563bccb2f83b70f6255e44e98a63143e570428195ef01b2463c3b4874d28fe42828c7c4fd0a0655e4a9589d314c6287c8c790972195463e16f82d906c2463cb6a55ef876e3fcc1b283692196229416f90f6ab830edc3d88f630ed64f3c79e82df1d79565658d8b1f11562c74aca8b21254a4c5e91691530796125c65188650722071c00f51cfa2a63a6c98b91ceab2b2c7c58988ab11ee2c72ac4c3d10cde07caabcc34901a60d92a95c8a3114e3d42a42ca35239a570aa3fd0e321960b5cb6a547d961650fc590806f162222ac58f890116263da4587862b115a1ce458a8d8b0e8e1d2458b95b5163150fe2599423ad6222ac94444fb9f4a1da43b3821709f550660f187409da70d2c4868909125e4ebc769540b8cce4f4aa02c66b1e653c760118f1c9777235c5dd456980de59e2001c0030ad13abe63e8eaea2fb191c8be4d37804634da328c06f0ca13ade00d8eb69ffb070c7fe53f3acea50129efc3432ca94f664559670a5b74b6c9e54a3190d228c29a9c7ab1bc1476e3a791da975701bc6274621a6a62eaa0bcc1730c4105b642b8bd4812705b4049416782ce024a0b9c1730125045e08b809281bf037c04940e181c2024a074c1790125006600c80e882fb00640be4017802e05f208ec0170239048600b8120a6af12a45365307983e2c9a97bcc2d17254b6e94f943aa5574be4029529fa39a54da5d9c04d176549fe37480ff1add49f65b58b790dae2d6a933c199031e501a8fbc147155d46ce3128b26863f0b0c18f43fb80565ab41fd51aba2962394474886f09360fea8bed47f2a56193468d80f9154128d68e684a9146945be47488e710e253da718c4d71c6213427d7d2db16f5349e2d28d2697d32fa47d7509ba98a49fa414c8ad00de20a4410943aa017197c33286670a8d35962858d649f6f07ac33a873c9f5f00444358a90987f199c61f41b7a1360d1458d834316060326245912f1452110c9bb84cf09a2398c75282e300f632a405080c901260b240db882f2c3e0a3a7ccc38f061a54da5d7c5d509a2133c0cd82ef00f528c65188bae9c630c3c983434187560bf495590bf01fe228c45295ef1f6e0c24497414791560d040a38b67173a1ab43128e31168a18f428190129b2b014c6ca88af283116b608885ac9c630d047cc8341171638c45818739068622b45c08ed18e8e3032718ce311f463b4439c4fa387ca125c1c788e911ce3a6c2fe8efa9da322ac5ce93e7068219e471888ad1c6a3b445ab83e517022e2c0f58fa31636122c8b7838f09aa10fc97b4fa38c5658b2490c15f12413b461f288ab022216b4a104e319c6a2b347188b0327c63b444568b8106822e2c3d3874708ce4fcc4734ed1959a0d045c58e311606092459888af1da138c6718904d07aa3e8c9ef86058c0a128447488e70e0e1c1477d4fa3a81241327ccc14716cd3c763458689030213745e44e318e722b3458d88ad253e2e023dcc0ed23190d061a087b916ae38c41ea88ad1f7e50545c08b450a0622ac5ce917d16ea19dcaaf80530c82033483893e09c6341345818e3106824f7a718c7b916ae0f944568b8111563efc5a285031c6222bc6838ae90f8e2b34029839d222a03346e14e31973a45f45ba4341a09a01bc5b388c506822cc4a0488ad2b6a22bca198ae9085e536a1a0c7b900de2d9c46283e517d622b4abc834111861f14a3e43418f722fac5ba806f16ce22b41a08b8097d719dc1f28d0703d61f143e390112bba014ca9b91509493124426847b991562e745f587c7159a1ee45c087a1253a2924457956715d257b45c94beb91564a745248b9d234a3da4a044a49915e340c5818ae906864f8c1f288ab115a2e745c08a49159a014c1ce821d27ce2fac88a4a498f8e29246838b749a070f543388f3317623c747188d029e3b19c45d885431e6607245304dd3949a089470c8dd29d2f4cdc24a879b2762374e1c693189a074d5c32d8e0a986307245264bf99cb62e2a524c71f29ad28f65b88fa316f521f60378b9e82833c740a047e1a34208ec03c91dc874b0e9454d8ad507622bca3b9cafb1f322bda2afc7c719bd05d605980bb00de22ac0ba95b32b010b2e338810f23650a360868c6a82eb02cc03793e2816702ec03487c7234a02ca08dd595193502ce45580bb016601a43e38d07023502ce03487c71a0e0f9c03780b306725a3cb5a869b0d3e345466494a10022070453a40bb80d21f1c455806f115e02ec0ba83e30672345413e828d21ce5ad4b47869f0d36386c66484d503820042146d1c91c8619f213ec0691a2a557c19c83e323921f1c334866d18325a3c02880112d66306c3868793290a1a7a0bac0bb00d209f43f0817520164c14386912082eb01a413e955f01761f1c2af832f02ea)) (q (ReplayFast.packedGroup 6 0x49146678a9da11a2a7458e4f3b81b60d5c8468b1d1e762c544588b1f086e5954b39916515e2144ca385165963e423458e8b1b11e244fc5904f3ba11a2c740178b0d0a06467c8b28f3aa33f036c1d08343233e19128b2d08d005e2c3428180db163a2bc432086450c4a50440c68b11249645928fcc8511875465642c88e711ca200c2fa875aa20f0f34b234d5390ae41f45428c96991f1f0c8a04a9d91fe23c45859683164125be55d91df15e100be8468b1d220e25bc58b802f162623dc6a98b2092df323c3e08b1a805f441c45988b1191e1e84846878101222c446a98b21251250fc58d87d9157647e40178b0f0cce22cc56b908d163a0edc31288b1162a1d1c46289d3143e22a4b438d710ed655e428984fd0b5a243454e896f01b234341b486af05be10ea017d10711662b5c8468c8f1aa62c8458d87d915761864944878101222c4431288b1162a274c5318a1f005d354e8468c8f0f02024458886251aa5441e647908d163a2c7cb398b1b11fe23c43e0908b9616333e590908b162d323e8468b1d220e2c5c6678b21191e2c7cb398b1b11fe2c2c845d5dd2116239c47287050eb5422e432908a991f323c5878ccf164201bc588862b220e2c5c6a9c8b3116255d456b8e5b1629333e6478b0f211a2c744e98a63143e4a2447888f7163e2c6c58988b31162186456b8b152822333c55d802f805e55343528bc7212e0b348664ccf8c323e2400fc8d1003d323e8838b17211a2c749528b212d26441c58b92a5164242349449107162e4a945908c8f1162333a676c1eb14e9323e64783770cce441c58b92a5162a1d1c6a98513232a2c7c6768c0d162146568838b17254a354c84688c5116d354e59088b3199f51f458f4c8f8cce441c58b92a51642423458e8c8f073246544ea88b311e22c7a647caf10cce441c58b908d163a298c50f940b0b5a2a746478b150e8e1e8c6678b1f116633b456b8b1101b2189468688a90d4a1abc1a489e11882203489e8368999f441c58b92a52979323e333940b0b5a2a7445a88b115ae2c7c06c8ff91622333c37b8c8f0a6e14cc08c8d53251e4fc458d45ad879a16b2a05d107162e4a94a118b20a54b556c952870123e94a96aad9111211a2c74952940b1635556e8468b1d0cce4a9458d963f28173f5c3ad802b11d1326e64d853b2b1a2efa883d10723f62c4c8468b1d163623dc6cb8b20a3f714eca055107a11a2c74587955b06ee595cb458b212d2a1c7c4788b1f163622cc45886190a262c54a089107157600bc789954d1632215c92d5107a11a2c748fd88d125e51d863b09106a19b357c31e8f8121995a56b458b21211a2c74b49c8f716255a2eb2b968916355a0e8089682ad13404442f92f11521595e8468b1d2caa2c7c952928916362c84b38961eacab423458e95d191fe2c2aaadcf3b15e22c3cb2a955b1d36559c58d5595892648a2abacf3b15e25214b0f55678c32269c8908a90aab72c3ca088af1231e2aec0178b1f211a2c7458d90ff11e22c82a5ecb2128fb42344788b1c805f2a748468b1d14c6287c45988b115ae275458a87b101b218fc09e85bd005d463e12c8e0f07963d3a8bfd567238a125cae85117879e230a846c593163538a62fa95128b27164c58588ab163e38a4aba918e9c5351f42c9c593211a1efc45791c915ae230c45691f907ca0f3c54e942715e1164e71485930cf219b454e9411115e52f22c9cb0d222e19dc3388b0f0b262c4c455917f163d5556636923d18a1445e54e8b0d115e2b5c06c8e291ef2164a868c1c5023938a6714871f11565552714c8af211a38a43df8b1a9a3b19dc68e81eb07ca2fac0aa874521a2071c2f7871c9c532c4c3528e29161e19a47b488ab16422c7c3568b11191e5a4c37b86692ab61cfa714d5952d1219dc88b8b0b2d162b5c54e80510c8e42345788513073e03e445688c12cae38a40a05117ad1219dcb518a9d15ae1ab4588806f222e2c82b44d59515ae22ac58f86ad162201bc59096892d2723d458551179336445ab44cd07118622b41f19656ab2b1a9484696891616341c873959516355a264559689163d5a2e1bb9116ad131ab4588806f231f23d4590508d915a463a06ac7a70e8e14048c98d1901aa42345e4518f80d22c448c78a9d115e1894b4494bca32b2bc42d68f3aa31f46545908069231e5ae28cac069162218948ca8fe90d5a5a2c54e96931ed22c3c88b8b1b2d5651f2b49cb1312022c6cb558b0aad17343439c5195962a01a458888ab163e1ab46f48b0ca31f2c443128b15231e2c3428188ab232a2c7ab44c6ad2d455a1e10b952b212d587e58c88b1162a1d24459968706ee587ab43cad700de2c442c08af0ad0b07ac1e684d4ad0753dc64e95dd251d59e63ec8deca2cb459454e5671abae21644118bdb285656ac255559b84b20e5a989c339092e32ccacd891103724c4aacdc4970796133a8fdcb1323f6007e19c86190fb24e244508823106620ec4fc89fd20b607a42fe8f6f09a60c7400f51fb86722c4cb24959b161a2a744628af113a6298c28187af11662b5c8fd80d9284e1904322821f11461894b0a818d0501595688b961f25122c828a1d1430c79587e58d95759e7655d457851179e762bc488b8b1b2aeb48b4a7b88e911ca12a4432928ea22f55d4b0f8b1aa1a301a433b8d1d1f7e07ac37c805302ae1d1488b90d0ac3f) (q (ReplayFast.packedGroup 6 0x467e754919f0f7e2314b4180312ada10941a28c4d1aa23654a05519f92022494462968300620d5c38f9657118a00c4ab695751d52469463188c5101a01bc6a79655233e54a442f92f0ad172df44078b88ad072314ae08ea90fae2314406806f1a9e1aa4480892506723a047eb80110936189468691992815595e6a8940aacab2854354947d1d525954b2b8f932d563484a055657948246dc5be5655942a56364808924881b1efc678885f18a231b444b84a90bde1032abad5c11429196632c940b07ca55d232cc659115e59549e8958cacab2854462960d00de57064798dc08cb33aa440695c10f7e196474c564d939a22a2ae0c8c500d2353c356960d1b2a56a4a0555b1a27e371aad4c8af2b1b3434a3e5575918a3aa46ca87bf2aea19dc50a88f31b82555642f9554aaeb3aa48c5c7bf1185365645c8d9523154bbe457947c9b2b4bbc6ca95751655365697788c51b820f540348d4f16fa3aa4b558f931b2a3a246315575918a3ce647a8dc09b2b3ce475481111e1e365279cc6770ce219e40348f38a5df3aa4034960d16fa2dfc457947d25de5584846518b918a381c034960d16fa2dfc45789cd18592f46212834526362f441b14e99a242462ca944ce3999e3e8a32cc6591d5220344578d0728fa502c74c8f9321ce48546e4861919c622842c984c51cbd3a6675488af28fa318c462854d1c86338c2c981d11802353a671d01b2ad9196675488c5101a507c74c85430a8254a40f19575021e071432c940b0e861cfc30b8ce31c0e22bc461947d073221dc06c86d125f63614ad3859299c73aa44068e990a8654a4a0f853b1f2655d4a5e810f19c555d64628ea92ab2370441e955b91e2381aaacc49b265d3a66462880d1d52507c74c8e070cca40c432e8f930cd6338c08c8d59287f4484b408116a83f1bfc381952899c7502c754880d287e338c0e386ff2a51338e754880d19c621848c54ce3918a371c754880d2a5206e404b941f19c60ce448884d328fa273420c8dd8aa5344840088331113150fe32d943ea83f03b41d68ea9118a07149978dc1283e1afc78f8b14a97b15042a181190ac2045aa1fd40b118a371c64890ed283f2dfc40b8a7b13d628dc4628d4f2c1a1ab487c8dcb869a372a84cc3d121314ec6330865d021e4ec2a08c5cd0c354cee68a8010821715042a1810aa13304446354a15a83e2dba2cac817101e21fa136c6470dba507c9ea40318b2a09b4ab68a151c0e0eac6e39411287e00c46d384971f4500c6a1f826d2ada285470383ab1b8e50441cc8e9b2866426424b933b274632b40185471a59a23f4a0fc80f16e54cee24b81eb22cb239ca888ca2a13309b450a90499c0e3e8e4788dc09f3719d48564c6396aa203c5a84a1598c61656136956d282250fca19880d28fa0e741db8dc71c0e16543df8e9b2242225c92487950bda00422cac26d287e5044a19956d28fa0edc703839d1b8e5aac7c980530b2a01a46a78e530d5a2f845a88b7d0a4a28547d18dc09f272d0c4078b3e9e733c249fd45959b1a3e6c7d18f3884db5044a1f9433212a2e14568826d15da53d41db8e072d563d145a4426d95a209b46e383ab115e381a136d433073250fca088c630b2a09b4861810d21324e8c0f5940c9ba3124c24a801093674cec6d3426d8b2a09b4a1f941118c6381c9648dd12866318c82489b29ba309b42ca943f2822318c70392c9022237424d9d4331b820e645cb880d1e9e2e3c4d98d469ba32d6ca19860f1b820e64631880d20923d3c44b8f93285e024411f8d4f071e1b9c6e850498bfa33fca064f93a8662e5c4068f4f283d1656a198399287e5044406849719663a6c1c78da70b2a32b643288e68b2b3bec84c88eb2b2653cc398822684db5044136859522ca2e922cad43f282250cc1cc8c6300a609b46568b5b1d3644847039095101a41249148c65071e0044076825f188614fc2ca8f9316f11656a08839928664a942ca95b1231a353a824cb491d3644849648b8518c64cec9fa8611113a12eca608c8518220e64107904906e909b6029943f2822318c1368cad9b4e363424b940c84db318c70392c915a22e3c5a48cad04da568aa08d47115a2504459a5471aada51c459583bb075e4b0aa38d56d101e2cbca08c3bb075e5042a1fd471281650fcab6547dadde2b8aa38cad1156650fe1da83bf28231ce4703540b955a203c55452a5a5d2134426781e9251f0cdc03d5289a9ee23aa8b2d43310be4594473524586963c4a8b2d433199e2c7c5c28b9710be01bc6a784972a52371c1a59164a33f217c44b85ef18a14596789862b16b61c4c4724f4f8f82183c44b4ccf90be180a54eca9d037e005a54ed559037e05f24e9c1e32b51265690194f329ed25be19a926c85bf3d3c1c7402fa11a2c744e98a63143e00bc5868ccf153a22cc4588ad7162a1ebc281908b0c7a42cc32080d309f6459450f8a6313a600bc586908d163a333c54e88b315ae22c458a87af0a06422c31e90b30c82034c27d88c5043e21e48d4876f16321d1c16f8b17163657044ca896ea2cb247c871876b06ba22a227dc0650b8216e427d8f632c99422e28187af11461dac680821d043e085c7a38919123e17042dd86450ab203640234a9da11a2c7458f9673163623fc4788a9d211516b633585ac9e771ef40484ccf9e762b5c4598b1f211a2c7458d967311e2) (ReplayFast.packedGroup 6 0x365404488c500d2394c5f086ad1a9d39a6044854d19a2164c29293e90f1138ee6c58dc69a57439c7214ce38e26512a63dc339186b1864936459381125a2a1c5c08927d23aa446285931c0e23c4a388dc100de353c1c5947d181a0d0cad8438b918a164c70388f11b8251c4754880d071655b419c8c350932126c63d8010986b0ce4488966303c6185ca7995e100210e2e46285931c0e23c46e094711d5256c446285931c0e022413592cb11e23704a3893e91d52203461a8ce306960e2c2488c8316fa0ddc13594d91b1e186442294f32511338e0448cc5a7d222a4037960c986b23142c98e07011223c46e0806f1a9e4fa46068089101e2e245418a3f118a164c70388f11b8251c44ed834b071612446418c631a560bf22c9c08927d23aa446280691a9e189407596ab1b2a3e4c407850324362e22075c0eb281500567eb963f002903ae462808900d2353c31288c72b51022675488c501d6371c0448e070f7e164c42f8dc1119223cc47a8a15124a22bc683947d0d1b0404a0545938b261a3446295748d1b23140448e070d1a423445781d128fa353c61a9169281530d646280891c0e3aa4457947d01d6371c2c98dc10f7e341c492923919891a3675488c50112381c3df80eb1b8e164c6e0847f0d1a2854457947d186a502c6838925198b1e5c11f8e3a986b23140448e07115e51f40758dc711970e7c6a8468d918a022461a8e068b273aa446280891c0e1efc40688970d1a28544658592986b467c39c48cb8e2217bca57468d9d5223140448e070f7e203444c84ed0ca519666f88653a9ee2392326c7af0ab1022604496988b2b078c446861725c9022604488c51d5223f450a8fa309cb1c1caac440d891e39a205ac60f002102264068ea901123a64b5c408981123aa446280b511e2370442f928928e1022675488c519c6119c75487c32ada231401880b501d6371c1c5834b081a022476f82451f462dfc40d84671d8a2314037849b1a9e00442ec8989085254ea044cb7f103627cc1c58467118a371c76281a3096201bc6a7815f01120d2c20084051dbe0dfc465842903fe03ec0d8868d0d1613947ef440d918a371c1c5834b08ce3b144788dc100de126c6a780110bb210340af837f080210140d888cb0fe21a32206c80f14f627ac51b881706963cc476f8245048216547868429080102d646280b509323e8a05ac8c51f463aa419888630f823e4c46287c300621e840758dc7101a01bc9978ccf29e6353c36a96b91af61cc430b8c6309a618ac20c92e928fa144c45486531d7a42840fe8c3506c6410480e864b0c9a2dfc58a80b50a4203fc769438b9632203c58a40eb918a10346e0955b20920f3caca904907163314075854d1d52203445787bf079e225c46187950bda004432c8e9b0cf94126462840d2d2d3b1640c881516fd374e2fc85f30d351036754880d118a374c24b840d2d45374e6368ea8871733144628dd3071637044778377269a3b121c5cdd307163aa446290491a6a0e5ca5e87bf2ab54126462811911e623c450a883d1c0d374e1c58543118a4cdc4928dd3002212a479c4dd387164cdc46284a72d2d164e4578593233e51f21c5c80d1d5233141c59375209228543328097118a374c3cf90010f7e4dfc70388f71b81412604b86650cc21bfca2e830f00213efe37f870300210e2e66288c51f7e28546bd8dc107165a527dfd58d071733146ad80eb1d5223147df80ed0222045ca05968123721e7c3d0956d006208fc1c5838d008a09e40958321039a13527dfc80d1d52331433286611f7e285446290012092004438a95c0a093203475486650cc23efc50a88c50e2657027dfc7030dfe1cb4a868010998b2314754885f1b8203ac2a68cc5115e3efc32c96949f7f3aa4462885f2ae9196675487bf118a19647218d07101e00c4a394cc5918a331475440eb9d523e4c0758f9190c23e42075cf932d063aa43e088c501d614d43ca885f1b824124b5390b11f7e013a824c8c51d5214d43e08795198b217c82440eb9d523e4c3e094e9198a44840758010998b5a0cb49804f281650fc63188c51d523314a3e96b12d6a381cb5c891d09e604f2b5cc8c528e15ad675490b10b26467c50a56b19d521f046ac849f02f1331646288af1c0e33141e19698998b23144578e07198a0e4486184a91dad5abe4808a14a9d33e4ca749693ad260f344628fbf2d47381cb4cc8ff12495a4e4628fbf1c0e33141c883931ba24d5c76b4fbf87aa3efaa74c51b1f2650fc63188c529d228548da8d4f00de3704136900ca9d35a0c0278ea9101a231430c94e92d26381c62e8673002242ec0de93a70a2d5a4e75486190f822034b4954e99d521864b41804f118a1f0440694e91c0e5a4e44b88c51d52217c7d154e98c3219cca744cc5a87e318cb49851b198953a6a7490baad2750fc46296831d521f044068d592d2604340dc81c5038e00f402787950f36217c1c58dc12d325a8cb53c8f314295a8e3e090b10c32247428484d12226228495282ed25ae420ab4cc8c52d2f3704b4ac8f512495a4e75491211d8150fe75487c10a763564b498119287d5a4e462853b0cc2199c3368a1511fa381ab41cea9118a2034b4183cb124a0f4c47f8e06ad07096495d87c11c2231ac0e2801122420c3cb7c8bd70ace226a95fcfc1257d595e38687090021595644c8e811101))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0xbb4aae4ea9a022570a734ce3b2965308e36b86dd184538ee46293e101aa5022678c6e50dd224ba675c5251c1133162928b2298c71d6496148e391ca239c2518ce28a9353dc07544e796ce50b48fb40d5915a03521cdc7010cba152495340d5915e139c1cd80d511c6217c43a88730a3253dc670801091c70e6c03787391fd23314a7b88e310e2219c18b808918c533167f484e707360354474831d198a3384008886f01124792670c09b2c8133161cd831d01aa21944b1958b002202240dd84a50e7e54cc76e44e78736139ca7b887110ea0c5c43388e300de22ac39c8fe92866318e53c94e3119929e620c8425081e4232273c39b09ce035470a806f115623a4aee8ceb063a00443068e2b0e76480c0f4804f0da217442be44e787360354474831d14f21294008860d10ca139a53cc39b11d20c7406a8a7918c6217c439801103761cfc35288ab286622bc82695331199318e53c8739211a0d1446b8f6918133a3ca564a798e723da4457839b11d20c7406a94852b6a21642558fe9037654cc39f86a514f215ce69091f689cf051c91043a3863a534a1cdc8af0c0a42341cd806f11ae0e8c2b988ab0e723da47f488e711ca3a3c21284670daa30243a38a3b13de29fc5b193b709cd302646b898294f32bdcaff81011c6a2a8a2b9c6050ae6144a302c8e711ca128ca7b45738c0a15cc84643a3871642342b983a314f12fae88095ab2396004253cc8e711ca53dc91e8cf10f7e2c0a1d1c3a32b6a0e6c03788e711ca48f43e38acb1d3a2b0a1d1c8e707463da44728c0916ad0e8e13583770c8e29e41d186f3073a2fac56c4a798e72239c45588e5247a1efc037839b2b6a0e2c8468b670c56362c5209094873729e41cd88e929ee3f5c5c04c5383c6004253cc39b115e124424c84970936144ca7b8011235629e44398cc494f30e6c492c4990ca50e6e1cd8925094e53dc472839b124a129c254801110ca2e02492c39b11d253dc9168b808c0b12843028d1111ce320c1ea870729ee1c1418b8e3a87372e041cd89250cb22194790439b970222ac5c288af00de2d8457180d51ed21ffc5a88c0115523c3c1cd87bf18da30c4628439b958e42345718b2b15fa0e6c6318b7c87f7140c55f40d5915e338406a83fb094e12a4a7b8711993a00421fdc71101aa19cc33488ad11561ce453c83fb1d520e7c73443fb8cd20fec5ad4a7991ae3a3c03788b915ea2be457e8c5314f13aa646b86691d1e19cc33b806f154a2aa42b2863d0d5a22ac5594e698a2639462338be299c3235c3348e8f0ce619dc38f8e5116722a8c4578add01b23e3c4568ce09ca33944a4287110cd2235c74788ad211a15cca564e51915a19a446b8e8f0ce619dc7288b3f16fa2bf485e8aa89ca319a4388908d11ae3a3c339806f11563aa43a38ebd1ca22be458385032641394633486770ce61c448468e5111ae3a3c1a58e6929593af668f8af49d5322ac46b8e8f00de2d049db8be09cd3258c36a917c9ca319a446b8e8f0ce619dca9c471181aa1294251801129ee239443284a108ce19dc3348b57155e2c0c73b921281ab19a4339867722de0354388838b11ce249447495e729ee1c1418b8e3b11d21b5446b8e8f22f938eea1e92ac9b8f354455546f38de62a641d48ad49b832ab4573901b159536561a58e9c9a9f1ab487c47118e22353c28c8b8a9a9f19cc5a280d511d21b546c44711a2de19cc4558c6d0e222e5c5c48b43115a2dfc0448df68e2331b406a867700de1c445b1873911562e3c6008aaa9a2f036455247118e9e423446b86691d1e4d0206ad16f0cd219cc38f8b390a322d4c38888ad01a9318e1248df2924b37c4ae147118cd23bda28cd2d92b850fee334806f169a19cc59c871f0d5a22b467085032721035606a944487171c4428c94f681d759f44744089918a03ac703808907160fec492940b1b2a203cadb43fb918a03ac70383fb1f262494a05867901123aa43ea93e900de353c46187390c4a0f5471d4a15a3c62202492c38b124a231479c812307f63e4c75488c501d6381c3ea838b124a02244068901142a18643398f691142230c902924094c31044346c15920cd054e0268f6d0c3219d473e858509d6038462181528b271c0c77c442f869652b2183c789060e1e121fdc8c501aa381c075c38b2d31035607580d5115e23146e3947d07162494217868c84db37c4b1f83fa81ab4bbc0448d950a06164c0448d950f4a0354631867127d23aa43b5821d1e1e55b2075c26d01d5276e03b86170ba2427a136c0d518c60e2c49286692d5d03ae06a8c630a9a3aa40758f0f1e660f540888bb100a605542fc81bd14c1035646280d51a9e022403440d5918a03546e385930a4a02249f4826d217e55b2136c26d142a18ac46280d51b8e164c2928ea92b66345ca05426d918a164c292826d1c8d035606a873884db1b7436b8f9681ab03542c98525118a276c50a8e511b8209b40ba8e471a9d39468cf908d0b261494462806f0942353c7288e4693b703541e98ea90716249446295b328160ec447a8d51211a18146e040d58b26153404493e91d522314ab6803119a239a401b82431d7a502c06a8b7f13b62854a008dc100de353c31588a9068a42346f88a83a9ee34424edc59301124fa446291b71a9e01bc3ee812481ab0e2c492842f0b26276c407821d1506035275ec0890c8e) (ReplayFast.packedGroup 6 0x194a4bcc3b707420ee452b8a5f14a60ce424b9684903b10941a28979119a20346948a8b11e223fc47e8a931f42299c53b8a870c4a1d747638a7b0c4a22a45438a07010201fc03e80591376015402b87b71a963cbc61687531f022074486899e9d8f020403f807d00b2015402b95dd1d32352c8ca8c2d131134a64bc83571d8e29cc3128d2914ee297448084e714a6299cb558a6b1bd23c6a694cec714e61894040807f00fa016402a8057068a34a46a588a90e8e3c6a694c0d515262a1c47a8a67084a0d143df8d0714a640546944ec78d0a01a47d088f511e6299c53b8a871d8e1efc06c8d0714a525e635b86ad14ee29cc4bc8a8b00d23b1c06680d914a63b5c78dc8ad14f53b5e33b855f14ae29047718399073a299c52f91152b3e445a763c069010201fc03e805900aa015c212834506c60d9c7638a53115a21fc10e855f14ad3b1e03483b51a53232c52b955f14bd31c63af905e92f31ab44788fa090fb1ed42aa44df89be3e122f0c5bf0b7a23322d9c33103d6591c26a90dd268514b603c80750da113862708689201a16cc69485e10a0e25e429640ad82762e945c88ba318aa02b476b843d16420d2c4548747106f22d45c340ad98aa1f4435280ac8fa30dd4188c8b5046d09f60378b9f00de04ec11886a511561f5c5d288af175609f433b86790ce24d7a13ec06f115604ec3eb8bab242209f41884231915a08c238dc3d1151108c60378b9f240e53143e8806f17461c6c4588ba5046220dc19a8ed71d0222841e58dd10e6e13523e8c06f1162503403786c522de01bca62871b11622e9411887d1164222d45778113084a31c4a1d83371d02374443e4c7180de31c243ecba5272650ec19b968529951f4603794c50e3622c41188ba5173e4e4c19b848b087e41aa38dc06f1e361c6a118c06f10fa1c6c11890228e3701bc04887d1027508c60378b9f00de08c445a8aee846301bc43e88ad1746231479d86a50d0a3e84763940d298a0cdc41b8e811142226430c87290e66211438d8ad304621dfc2798cc31ac619745ae471b97222c245018a4f05fa1c6c7f38b5c9d8f01bc43e8069272521f6037887d115a2e8c4588ec7174921f645a806f10fa2c245cf806f115a22c457783430d4a43e490994c520a20cdc41b88a115a630d439982310efe339c9ed9210a42722b4903c8b123c921f60378b0915de0d0c903813b15a622c443e90f9281a41460378ba51e761a945018a4f0d0a3e84a6282cd066e20dc44c88a11d32215c2ca8b99164210947c088cd182a3dcc82888151ae5481e03788b1173e22b43de83e100de2fbc19c91e5298a07ac118883709aa1dfca2d9206a3cb01bca0647d18fa2024279dc8b1116a01bc4568ba32a8a2bbc8cf887d06720e6479d946907722ad474d91e52d1e481e19c94c5223e45047408efaa3cb01bc4568ba31162478ca628837173d478e45c940ca33f04ec56983b7174545be41f8b9ea2b72c241d58ad2a1f31edc04850518c7a22a42df9050a17f1f0c04850bd8e9a433a858c9530445413648a89231286243426e912c9fbf04441cb82611fbe0042824d2292ae60e427efc66b0b253ebe6e8915a9f470bc40ce807a9d6f217440282b7277d35fe2738b7493b747dc5b387c598022d5a393c6ad16c90f7e309850f0b0904ee39388af15de0f7c09d8b7b00d23154b5088ab174a5084b558a5d15691c9e09d96a107be4a741ef8727115e2bbc09d8b7b156a22ac5d28e8f14b91c9eb558b9e87bf0f7c09d88ab115a10769af8ba487bf22b409d88ab1f5e2e941ef817b2b024f9c8d287bf00d20a4e62a863c82772b4c5cf841d0f8a1ce44568b87043a1efc461813b115e22ac5d2829307aa341c5848727166d1f164578aef172204ec56988ad170e05ec6bf441d827619dc1efc8af115a0a4a1edc1e325c904ee20e867302760f6c683911707be2bba2bcc7c50ce6003c30c96ab115a20b402795670a6a161466e94f887bf2ad45848ad3115a29445c342159a0e0f940f584d509a24ed4176807b034206743a291150af2014a0a4c40f093e127400841438ce616142c184eb1f4504ee00780d527c5003e3ea8619001e04ec03c85d32de904ee00789db0ce61f544618619027645cc39d814903c2079c76c90b1002213ac62e883f0a2d04ee00786730faa230c4ed83d507be186445580d5115a337475b84eb00d242c497d813b029219843a18fdf013a38ac998400f93b619cc3ea88c30c3222ac90390bb02921d143a185f9115a412400789a72662004442b86fd0da201d486096f4801f1f5430c86731186276c85d81490e8a412445692070e8617e409d814307aa0f7c45580d500d24a1497d86d100ea0654b7a823d21823f7c29987030196004410a9587001e551a7efc6d50e3a026472f93312c0621147ef504980f21754b7a4fdf9c5e23824edc6190faa19cc02790b10b0a13ac4ed8fa3915a145a07bc0f701e62ee27cbcbd326593e4e4738f6da47a23927b4ca8926913ce60a38a1c836b03dc0da4f2181aa52520eccdd12452004205dc66923d222bc33880bb03a242347908aa7158a59d457088ad076a109462693d0817747a40ec86a527ae1f1c4568d15183202ecb2b801110ae35b2790c669118a23cc7d74ef990ae201277bc85d10093b763ac88b91d9e1e8c5f78b909d8b1bfc0084ebd892e0f340f5968509a2)) (q (ReplayFast.packedGroup 6 0x1d1c5c14a01816628043828c9c940300740088d15159e3e4c46b801d0f6e2e0c52090332ca62802403c6a510b2217c4328867110a53dc008874103ba20fca564571803a0d142b8880710be2eac5c68c2d00de18945b44bab900e2194433801110be15c4037834511fe2ee424d8baa9773201c05988672b85157e2af8b6897572cb48d98c2c9387291c4fd8bb892a32da447f8b26924b225c44c87970f2a184430c84ed1a9a098a403c571016600741a283f32cb62fac4038921924a239a403c06f124223fc5938b250c5630b44548b2d0e9231b44038b2a924301bc5b48b590c5630b44548b8d0e9231b45c1880791ca1ffc0e48a6d24e915c600e8425068a15c44a887279e062e522b8c0b300de007440e8425068a15c44908b9501122d9451f89f316fe1c9c7c188cd182a2b2c35886b3043e248c40394ad0f86139474c4921933e02ca393cb950e4e0ee40f58aac8e4f0d5c5ca83b707420ee47f08b01155a125c53a45718eb202cc037801d103a10944cf913f0e4e2e545b289f3160223341d086251ee6305416e89a30bc218f2059c01d084a0d1494c80b30ae224845b9895190b220141528d9d07fd24862128345003a02cc5bb8921158a0edc60a82111e4a279c519806f0de620748f488cd102a18e4606457181662484562801d16ee0edc60a82111e4a15c45b789e7146601bc37988c5253220742128345101a208441f88cd1d7205fc3588f3112463c34403840129ce30b44548467246a1fcc99786d50d21248600e80b316ee15c45b789e7146601bc37988c529be4a6440e8425068a1f3c19c892108ce126c24b84992be2507468295bf02be05841d085d91d023054406882103f2233475c8f311da52486462801d29be4a642b880b316de2ddc0378425068a0d5c490836312a2203438b88cc92a30ce43e791411d02219cadf919917e524861d093171a09210e3e791408d5300744fd8a47103a57c4a0e82ad02ba2482059c425003a01bc37986a9119a23f44fd8a47118a537c94c881d068a02cc5ca88151086176465684672be25074156815d02be527a2afcb590abe2e32421d65311d231b45c688e710ce4abc2af8b588167109400e806f0de61aa4466880d11fa2314a6f80b3253118e679887ef0c71201e3438f3f03f2539a2b8c06f003a15c4379cb6911fa2d7a2b8c5710eb2007421288c529be1bcc47e86a9119a203404480b390b2239c42c801d2ca658fc05946f3884a536c462801d29be15c45bb8f83158a0ce44f38a330eb220742128345101a022440d881910b2454c8a0889d1a0a1f643e18fe507422dc44038c151e5e0a9410b86399e1a100a2b8c01d2531157e3158c2c84fb0b744a88c7081671bcc472401d8166007413e84e782762e7c3eb8c4e84fb09f44568425118a0d5c06a8717119a20340448d7f10b2239c2338fef2be1007605988ad04fa18e421288c501aa1c5c4668089068a139c00e86712a4e26c42b844e7868a109440e80b3115a09f431c88c501aa1c5c466880d0112157c1ab9391177a139c4b188590de7239c23381c92be2041c15285f5100d157e06a86790cda3a3c31f80d90ae22abc5078aa910b21f54a8791532282157a31ccb6d18aa1ab4686863d156a19e40bd427d915a02cc212806f027601a43e38bab173e01bc09d817526aa1f1c13e8bcd10ae3d6c5848dd302024cfc55a90031ada19e42d393a88acb3864618455f86ae1bcc55c839f152d02ce2b280b311e63ef2059c8d70aca4f9c1a284250c7201a471d87590aca157c46288f310862b148e483e301660ce442b8f5b2d1e226444f8dd30ac637e2421c759084a0d1410e9015154e5aac59e8bbd1f161ecc463876e8acb157c31c8069103a10941a283571b8222b471b8e3b1a0e230c33986691086270c5078565155e2a845518e430c46358c54b8c290c8222a435e87b31ec6034c86d48439b820d142128e3b118619a433988ad06ae036446590151dae210c7218b029daf500c7c78abe9c771efc3e391f7202a2b3271bc55f0c7201a46e088ad1e2e22b421283451a0e230c55486731196200480a805115fa083c8478ac69b8310941a2839907c60f941b18ed701b23ec22afc63900d223d446b8425118a0d14ac08fb316621efc6e088c307320d8c52080d9157a157c54f4dc18ce619a433b94c68c7323d446b8425118a18e48d99307164e5604466871f1c763c6c47a89d714463b1a31cc8f511ae109446286390e2e535446688f327ce28cc4f386251d8e3c6a31cc639084a0d1477a8f851b820e641f18ed7115a38da76bc425068a0d8c5208f409b8318e477a8f85084a0d141ab83f3115a38dc3128ed71b921efc72188a90e92370442b8f5b1aa6202c94092849daf109431289f714861ab476b4e379c6e2e027c2cd071e771efc0a34ef59e763bd46834f3b884a0d1455288cb202a2be4aaf8ac28c7318e47ed863911ea23cc8098f1b884a0d144568b6f165638de1ab8e3715fa0f3c6e48e43158e014c80a8aa90cee4c348384e3782022aa41f296ab2b66014c5639115073a38da31cc425118a18e44f78a3b16c64edcb128ed7919a3b1e40788191036207421283451e0a425c3a5875f1e1a0acc7e191fe8c7323d446b8425068a1d1c4548e53236618945b386392c16472433494d48c7308743d3863906cd34a654980d514ed267eaee94ef2296) (ReplayFast.packedGroup 6 0x2e6c523861919fe19d43e68779215a1b5435288cd101a22841988337007653143818b691ca61a2467c85b513450f0600e8c7106ce23c4462940d04d607ac212834507822c141ce8363019a3b5c0768f1e87830074638818506ce23c45cd88c5281a09ac10e8b83042208640f58a47004a2074212834506ae0fcc9d183c116b218dc35487cd0f6e2da40298b8d0abe18ac37389671e5e29a42ec8fed0d0e507446686890b6a3c3231bc42506ce00744788b9b118a31c4a06826b030a08745c181eb27460f04012881d068a0d5c1f988cb00a618dc4b3c1eb2746374401d968509a2043419b90850299232e0f588c50cea1de48568dd12d0a134419b9082878336340298cff0f9a1de4381803a86cf0074212834506ce2e6c6ec8aae86cf0d9c00e93f686cf00744788ab1203600744788ab107820d9c462835707e62b3c4b38b05073e232a4b3c3cb12d5232e47888c7803a3544558427d804a2454491827d12862434454863102c90f0647887a1030a009400e881d084a0d145238ab10d522da480d8acf0f9e1f643e18b83168e2e3410f82171e5e1d1c45485011e7e3c344ac892305661acc6a04367830a007421285d906ce23c41e088cd0d0e2da4354d0f9217e4aa45c14687803a291c0c28025103a10941a286b30d62152c20094e705a23c522a5c6b10d6600745238185103a0d1434381610a962b3c3e787c317062e3410f8d488a97291c012821d1e162e0c3db8f2f17190f06308836711e200745588a470bb2026c2128345118e0f045b4854b02ba1aa440c8b830f9e4054567454b830a009440e8425068a1004a7388dd090612040fc854b0d151aa60c282dd101a00745238025103a3c543548b95134653bc10e889d06722b3a1e0c80d21f2024473f808886cf23c43088185041e007421288c5068a0d5c1f98ab101b240544658363159e2c141cc833905460a6c450805104b2203450088cd071a466c61f8062830b31c400e8425068a36fc1b380cd195a37e46ce818518e200741a284251b7e0d9c0668cad1bf22e8c52388c5281a4e4c0118399103a07ac1e08acf1dae0e745828f43274604345ac803b0bb2188c454863721f21edc5b4919b171a157c3738689119a1d443a985b51dde164231bcb590c4622a43088a471c6e0cdc3bc8b47185218dc74586a5298a23345b4880d0c72225c42d8b948c6f184437c85fd233618da3bcc61119fe55342fe86a50c6f36ac44b43c1918a31c400e940d272607ac0c28345084a36fc1b380cd195a37e45d180230732207419c87cf14ea38dc23395f1283a060405b8203007629b418e829b0ef2226211dc0230d7618dc5d5892284070a940f58a75148e068c0e481c519fe4be45a3866b16b2188c4548c29040608ec486875126362e345ca82d390ae259a11dc9411246059416994da830b31c400e8345084a36fc1b380cd195a37e45d18a47118a50349c9802307320d5c1f98b8307822c14706839d073e060405b8acf15620ce40f584d5294e06140d181c9038a33fc97c866b28522d643118d631152425c356874b1df9061655881eb06721354b238b83019a00ec536831d1dfe06143a4874704762e545c692f912da1f0ca9480950cd6151400d91a0830b2ac477f8b47170650a4608876d0f42061211dcb830e921d1c5ca8b8d12da1f0ca94809502160bd4090823a87830d1400e8c71084a36fc1b380cd195a37e45c18ba3148e2314a06939300460e641e08acf076a2ac40f58f4327463b5c086803b0c223b1c71d87a10d4a461c4668b95101a53bc83294c51d713b5e0a681510cea014a763c01d18e20d142128367019a2314a0693931b7e32b46fc8b8307822b3c1da8ab11e86291c01183990c2238dc19b8e3b0d4a53144668eb996d2394c7634e3b83d655343a086f92852394c8cd863c9c6f07ac6e09646878331c400e8345084a36fc1b380cd195a37e41e08d9c92d70ce46e884d51402078c63d803b00a25be21e0c01d18e24e4c656833904d60ddc1a284251b7e0d9c0668df9148e12cc462940d00460e640918d6d03d6591c1e084671ba225aca0e8dc1016e1e843ec90e318222d1a6fcc8c5281a4e4c1cc8357076e0ee44788fe128d22ad419c8f431ada07acb238dd11b8242fc3e787c32c0e2e1c6588b909b831844740889f1d0643748dd4d9d81b22ac26bfc357076e3f841d08afb15e633b4a914d6d86725a126a6d4ef100932b6638801d286131c600e88c50ae23054a594c55a2963152627c7011eea313a618c869124130560598c31182a315649095dd10de0042627d1bd2bba004260ac571182a2e4a618c571182a5ada2f8c1a10be21d0260ac425182a23342b8806f29c530562b8842513ee290c0378b67068a207440a863918192eae80f88a89483564ca7b46398eae205c31c4a01899e4ed499c4807998e29022b8c807084a15c440688cd0d4a02cc03788d7003a2314747919b0e0223fc9838cc7140229064328c532375280605988d7100e596c7474807868a15c450088a911fe00740598425101a23344038a4112422eaa5dcc74716a12eae596874f0e8e1c9c4108b2a948315c450088ff0166290438294f718da345461884990f6e2af47c18b2a948302cc1a28571084a2034466880711c928061a2801d0166109440688cd100e01bcb2d8a4114021c1c4724a41971a157c5ca88a91042))) (q (q (ReplayFast.packedGroup 6 0x1efc05180a51a0e12de8a78a52883b240447a8d2886cf22ac545427184e222cc54783af14ce23c447e8a9306ce2a1a1d7c8ff04850d9e53b828f90be2482121c8b3151d086610c828f048509d645a8a7a84872a3c1218a6711fe09c64578a8a848722bc54588fd11e2090a10cc219150d08f67318a9c843308f452d8219010201fc03e805900aa015c13a827110fd09d642b88210efe3d6c5da855b112d09c61b3823f043a029c051827104ea0ebc1db83b50f66299c5458a532d5629aa1b3c21920f908f61358a2d083a08f41798366883b09ac51682d3150d0d9e77c8a86851f0a3c54342b3876e0a4e4598a5a851f0864135823b90ae208c40288031132225c542830b0bd6170c19d801113ea01ec46a819517ce354a10cc23b00ae016403e807f0102015410c887f0f4241dc535428b814e029423484b684fb046499a4243952630c453b423b8f822a1a118c79f266a0e4a10cc7b7150d080e05180a90aad07e65d2942f22e1061681582431956179c295418383c61cdc0a2d4ef113904ee1ec964681cf1bf437c80108183039c060867309cd039e45680c101ce2d7433484e681cf05ec060813b173e56cc4578ab5027a2bba060cb9f018204ec45591c928a1030606088ab174a19e455a866d1d1e2dec4578a5d15dd030645680c10ce222ac20e40c180a25a84456813b173e00ee1f183390fae306c45782a3040e1f82001cc71007603048cf8f73084a0d14638803b018200745d18ad31f0606141088f55149e009440e800301ce248c79f88a929b618e44d140e78d0a178435882928007039c212834518e200ec060801d17462b4c7c18b8706ae2314a068b9f030a083c5b690f90006051435d88cc828b16c4118880d102a1dfc5cc93f122f60a3c00885110dfa33fca65400398e200ec00e8ba301822b4c2128345233e0d8c0c28f55149e20740a288cd004a249c4d0891f04223d1c06988a900063c2a0a2c185004a31c400e803b174603045698f55103a24544a1892712ba247c7c18b87173e2db487c80e7118a50342128345233e0d8c1088a4f1e8e034c4548f0b04761d445cc82b3172220a40b281a31d31039e00e8c7127250306638801d01ce03049c940e798e20074462940c818331c401d8b9f0672030400e8ba3030a20741a28357028a0e641dc9469156a35b46e884671c6e57c4a0e90bf03f20b445b6816101cd0516638803b084a0d141b1814518e200ec5cf8183170e1f3c2128185041e0d141b182031696033419c80c104d6009440e81eb07c233b471b829b08ce29b4af881c503f20b440a882230cd6254c7478c29124d060e638803b084a0614107801d173e0d141b18183016e0ce4060881d043e085c0738d51156a0f846768e370536119c6e8823f06fa2c22101c3390fb23cb40a24183884a0d141b18c7100762e7c200846719da051606c8ab481cf09ac52780250f4242fc3e787d90f862db45c38b4b17222414797850117910306638803b173e007421288c5068a4e4ca06833901820d8c4838181156a1bec20040c198e200ec5cf801d27260ce4462940d17460d5c1cc83b928d22ad46b684671ba2507471b815d217e2db201dcc71003a4e4c0c28025041e31c400e881d084a23141a2835707e60d9c4788b9b281a07ac01d8acf06720f8453a964708ce4ed4af8941d03f20b4407381831706088c3e7894d12a63cb410c89270bc2051406086bb0c8505160f58a7506720f843e7829b1c6e29b40e481a3127e0a8cb2388c5040605940ce81450d0a1b4439f4219948e05fc0ad883f179e1dfc26c8510830700745cd81eb159e29d4233941d07c20ce4b238185041e1094462834506ae0fcc3ac827d043205fc0c1815d08c623345b482f51c0e1d7c35488a91c6e0a6c44c854b1ba20e8c42b92f900da568213ec4672be20a94a0e801d030a083c5cd8339068a03040b088a916d21d2467b86a9172a4c2c402829b14da0bd484d421981ce061400e8b9b03d62b3c53a84672be20b440fc941d18e2291c40e8425068a0fcc10c828b0346072413e88cd0d4a1cfc2a58c4084fb206413e454b8cd64f22145c1eb159e29d418c83e10672291c53684b11c6e29c4354828b120a36341e0ce531151039e0c2801d173607ac5678a7508ce57c416881f9283a31c41078025103a10941a283f3019a060405b80e71706086418c83c1071a39aa1e0cb83148e47b497c866b28522d646b186230d7643644544219803a2b3c1f08185041e2e6c19c8a47103a10941a28eff053602545a387a10d522e345b4890502be152c280827d1199039e05b8181019a07ac53a83e106721f3c1018e3714da0a6a01dc8c518e20074a0688f1148e0d9c0c28025103a10941a2821d043208441e08399079a0d8c5828e0d08fe060405b95f100762d1c073866b16b2188c6148915124e247c785894312ba2f4426f90610abe021c356816481cf109440e801d030a00941b388f1118a31c4a06821d04320d141e0839906c603341e68b051c1a060423f95f100762d1c15280b703d616d45ca80e716d2466c46686371345039e10e8b8317362084354880501ce53ba31bc625185116d61088219148e16d411d88cc8b6b291c40a87ef1ae622a2073c26b00a6053c10e8b83041e071c39f86a5119a20343bf84f30abe20540738b948abf084410c8a47004a597201dcb8303d6) (ReplayFast.packedGroup 6 0x29fc543827114ee12dc4818a9314ce217c6288c6d067256ac7418a6c84e3015c02c807d00fe020402a80a310fe041454387af075e29aa082ca8700ae016403e807f01020154051887f020a299c4818a77075e09c2082c05700b201f403f808100aa028c43f8109014e295c19c810515263e84037828b14ee23f45479609116616d431286a714b629ac68687d914a63364796428b820a2a4c084828b0632560a145c0a714ae0414549854914d6015c02c807d00fe020402a8c6d190659bc6a5410580ae016403e807f01020154051887f096e09c2052c4d3113e078c31b40a3950e19340538a57014a0ce408287cf02122a4c0518a7f04ae217c2728637113d028e0538a57014a0414549854914d622c45478fa10c4a1f3c19c8cb50146020403f807d00b2015402b87a91ff259bc0668c4f275a14e4abb8988814b299c47f80a48213042453585b514f60a2c082c10514ed0a2e32c8a93021229ac2da8a7b150e18340518a5f056614e4531828b014e295c19c88b1188a2a3c52d8d5114a607ac1f08ced2c92564c6e0902e8cb3042453585b514f6193647880a48c731844741873a8c6f1844008460d80fa01fc02b808100aa016454380a714ae1f3c43f810904e117860f087448213042453b8a87075f12dc54980a314be0acc0538a570a72298c2a4828b94ce0ebc52d841b051515263ec86191bda53dc9c48c7b0672219400881e313a643743a04109896e3e840538a57120623f45338a87151e22cc13a810914b514e632c8df110ca152213ac33904e912de0538a5711ee23e44788a7714ce2a3c543801f803e31ea149c83913e909d61f08efe8407024c03d415387c2418a054c38f0e360e5a051c0a90146299c47c8a932bae2a1a054ca770146240c53340a38152296c0538a57014629dc47b8a8715263e8419c863702133d2c529410591fa02964588a8e814702a452d82b30146029425b827514de04140538a57052629ac1018a7f0f7a04240a942038f521494101429383d60f2c33a87d323da0134737969f021a0f7c03d819d033e4534008860d1db23eda13ac0a714ae0f2c13a8a8f0526029c52b82b3014602941c892b10a710a4e24b85e084eb22c408241539ada2a1a082c05700b201f403f808100aa21fc0828a7702a602a452d848b14c6000c54780a714ae0f2c543833904ea20e44fc89f51d0d09d60538a5718f609c20a9c0a914b60acc54380a714ae028c0528d6d096d041615980a3014a0414076812b14a60444537918311ee3e82082c0a714ae0f2c47b8c69152502a60538a57010201fc03e805900aa015c054810514ce002c53588b50b6a21fa082c0a714ae0f1405481530c7102a613a82710a9a0a4c53b8a530566029c52b80a3010201fc03e8059014a015402b812d0256034407693231a961e8c0828a6f0152136e36b86dd1f4102a605280a90e4a23dc3538fa0820b01f403f80570102015402c80a714ae03b49918d4b06ae0ddc50389bb0c8e0414625893b127a08fc4998fa512ae32ac295800709b608843b545b5814602a4281864c85272a1c14983af14cd01c612c8070856716d453382b30c73240c53b45b58b6a2a1a31bc4971946239c8cc85fd2a223bec9b645b5856629dc0538a57067216d452d83b90742294c52f88f71526328c24b8fd711ce46642f3cce32a2116d61598a77116623f454742b38732029c52b82b314be0e841d683a714b6294c53381eb150e0ce4676813b25d2114c54785e10abf185cac9849b29ee00443a085d52bc10ace1598a5307720ef452d8a67150e0a4e89f88b305262a4a288c7cf19690ace1cc815314b60ecc53381eb014e295c543833919da591c4bc8dd1152618444788a8f13ea20e492f956b0e81054e0a9827104e9054e0538a5702a61f645434153814e295c0a98a8684e329ac3d7907684331b5467f40a784e22a2c10c83b714b6029c45982928433029c1388a8b04320a4e4788a8e8487036452d4219852609c42888a8a814f01f403f80570102015402c82191a9609c454587ab04d6157c54780a714ce0eec12188b12081090e2af8242814f157c547827115160acc5498fa10b6a29dc3538271151601f403f80570102015402c82191a961eac05380a3014a02a413c872504921b546518a5e8b6b157c5478a87152601f403f80570102015402c82191a9609c454587ab04d6028c45995d71162296c52f8ee510fe0924821455f84e22a2c47e8a7711fe299c5438a9300fa01fc02b808100aa016410c8d4b0f56029c051913f14be0eaca72453981da47ba138c50104e22a1a273c0d919a909c603e807f00ae020402a80590432107453388ad0e7221fc0348a730c4a1ab45f08a6b2d5634345294235942208d210cc0570102016403f805500fa08644c4827114b6139c54583b70abe2a3c543896914f61edc31b87b514d614e42f38ec08a732074531851b0a7214d429d8a6f201a1b5431c8a730dae16d231cc6bf21da15840744637950e029c0518279047e49d42f3c85f0bc323c454945b594ee186447888ff1526299c42f84e5134e2a422afc27114b6139c54583b70a23015c040805900fe015403e88b110fe08743d88f8c89cf139c280c8ab151d139e1388a5b083a299c54387bf09ce0e641ce83b51186297c529867721fe29dc4798a9289cf2a1c3df84e714ee23ccaaa8a9289cf)) (q (ReplayFast.packedGroup 6 0x291c0f98a4f14860d9c515846704ee286c25484a719c62fdc0084277948e07cc5278a430b8600dc01a838281070d9c51581f3149e290c0428a3f0e9e12cc2e18037006a020c509860d143609dc13c8ce31be2295450f427983e6293c01b803911d621143c64277806e00d42338382810b21642b3408383e602140418037006600e43d5827704f21e243c582d5064a1d3c42a893112bd18360f98a4f092e290c2e18033006a0f2c19c8e1d09a9170e09183ad07720ef41df8a1b142e288c50985b5a27e4c4a2ceccd719c5159e8de875b11cd0b2e21e90d326ee338a0f9c2cb03e6286c01b80390ace0e841d383ab142e288c509800b116a28dc7e08caa8acf00e401b8dfd146e07cc50d8563806a07541f3450187420f9a0f9c1f306ce28ac16582c709b723dc51942c78dfe50120f9c1f30a02284a0f9c1f3144e1ea401b80330072155c6438cab0f1618045218a3f146e211441087cf112d07ce1b38a2b0596044433781f3058e136c50991ed0a8b23e451141f385960d9c515866f176214dc2808a1307a24ac46e881f28a030b2c1b38a2b09b60e641dd8f271ba2288a163c39906ce28ac0888c3f058e078438181550e86159c33142c786ce28ac0888011058e369c310936d061a5a12163cdd114da288c24482c689cb1c0cb4e44db8f5600dc019803904f2321c655878b0642290c51f8a37108a208444c889d0f9a289c30085568597283c1658a17096f0ee4230c033006a4172165c037007222d4165441d9166292a206ca81142d0f9e45a8a16875f1d1c7ee436f9162292a1b3c035007245d2165cdfd146d0b1e1d98a16856722d451b428b8f82269a0a0ceed15c1039e16282bd02e605a42ce807a8147026404d8149095d018e41188ab11662bac14580a3171a05043a380e711aa46543528ba300c619442e386cb1e9a200c5bb862510b61b64788962914c1018e41188ab11662bac14580a30282039c46a82c710062024a7782cb13da0acc206964500c64a6c66642cb904622ac4598aeb0516028c0a080e7058e200ca778b8d11aa1d1c7a686250d4a0b2c6c58b0485973a6c6868ab0858f028c4558b8d104622cc575828b0282039c8ca8ba311aa1a942c382c71e9a4a1431282cb178e2ddc36c86888597208c45588b315d60a2c051814101ce235419b96090306186444e84d329de119c0e48097092a3264a5a42c7904622ac4598aeb0516028c0a080e711aa27b4364945f1d6e0acc34983370022332c2068ccd00c5028e41180a310ae200c16388d50b8e0b2c73f89ed0d86186c83242cb9046215c40182c711aa171c45580a3191e2b3c4028b47051622cc57592850f3e272410583131562098c74d8fd30b4617ac621906525ea325a163c0a310ae208c4018c8f00a622ac5678805168e0a2c4598aeb088627d422a8457192e16742cc85c3113a1e7c19884c5099227242a282c700222ac4036810f02990a2e46292c6828322ac411814111aa0a2c04886c713da1b0caf2428b9156208c0a088d51e9a189414542b3915602447e789ec85171a94138cbe1168d05064558443163a27d40a08f4d0c4a22cc575962d1719039e45588b101ce2e0a051c8570145039e07388ab13ea05047a6862508863c420a0c6c706dd046e3ec914081cf22ac67b87470e922e345ca80a38f82208c8a0823a811f22ac04780e721ce028ca1080e7011e0f8c3e388571f763d6c19c8563113d039e04788af115a1f1c07388571eb60ce47218105ad6617b444f40e7820a023c39c88ab115a1f1c08d8d0701ce07444ed8b5b190a5472073c08f0f8e046c68380510146557c08283e3115e1ce445588ad01824d5413880e7028109c64ed95848467435c5ad41418282094c9b3823310d600440f1909b0666135c95982a284671e54ac895651489046e45580a32841041604787c7234a028c45688af011e1f1c08d8051048604142a1935504660042121ce43007508cea6b81e30e0619a495341098e2e1184b2741058f8e028c7ad879510d64ae433494d6811f22ac05187c7011e3d6c9f0408f9156028caaf88af0e7203043e3810502124f8483e823f04660744a368243011e2a7c59293071a41090e57b8a9b18022be2119d08d1c5e0074a358b06821315042a1810901464f8a084d3550022028c3e3907d04a622ac08a883d2b01041628d80a326aa1f1c1f381090f2e094c9f195b3020a5a0499586710596043c32f81c3037a032c0aa80df050a2f549929284820b22ac060810511ea2c946998b28821322ac42b93e0820b53045dd40a796b649f480640a38f8e02064348f9280ff338c9c3407d81aa231486988e911ca39a425288652731016607c83810706229c0d98d6a8043015401090250095015e3538de880ab028c545850100fa01fc02b808100aa01640828d4b01462a2c0538a57083a299c543810914ee23cc549801514de4c5c26d8a5f1b1243244da410981462a2c0538a57083a299c54391c906721f5c1f1807d00fe015c040805500b204146a58cdf21ce19a45298a6b00a201a453782a314e648743568a7b1abe08cc121410581462a2c0538a57115e04140848a8f083a299c54388ad1a55041608280a3151629dc47985008213028c1b341059526028c54580a714ae1f1caaa8a868147029c52b808100fe01f402c805500ae0424051887f020a1e843d787a314d6) (q (ReplayFast.packedGroup 6 0x14dc00888b5198e126428b861f0b0a04d42668329224e23ba185c0ad0cde002c45c845d03be075420e865d061614dc01a441d83ca01ec1ec8ce306521f2a185c30b0a761072097c12f06e91176056866f07b2117429b856d02aa055c08780e5002201ec19484d688bb22cc056866f07b222e4a0693cb0cba564c671441d916a1f7a1f3c8b3117247921d7c07b01ca1f421d2c0e1089205421b7cb17162a40f455d412f825e1982185c66f0cb902b645980ac84f301bc1ec843d178212441d28e63099e077c19b817d002e03843e8427786163a92056c0ad00de0acc729800b07b20dbc0f5867504f20e9458d834b115209dc974844f0c26480caa6870521ba171ca5884d5224e200c5c9874f1d522e2a13bc06f29fa38c413b84d10a5a530ca7b873e874b10f4524436f801622e49e58d55116a31f41b7923510be1f047c9436f80aa00cc1b692cd0e8e0bf442286490c0659ca1b6cad111fa2b12056c0ad03ab22cc8f140ad916650e41ec83a511660f9c30983af03aa0dbcaa685c70baa19d40f593a70e8601e405688970af638ac702871d02a20db442b8ebb081b006c948436d86da4b7caec85350f26083407040ad875e0f641d288b307ce184caa681eb0cea1d0c3528079056600e400587c1081a03340a880ed038e04840568f1f005d0ebe1ec836f11660f9c30981eb0cea1d0caa685d50d4a002c21e84d1091e00442fe88970f9a0ebc066840d9abe2d744788b5a87cf19d497483a503d6002c1ec94390c3242b40ea86d1116a03941d743a591720e9467f88b328750ebe1ba815101624ee420a43a587b222e437c86fd00220dbc4598f60870b123471c436f8cea07ac30c85b321590ace1ec88b3160e0acc68243678c4a1a9c31f403980720eac1b388b3160d0d9e01c83ab08ba00e41d588b3160e0f64159427983d609e2159c1eb11e22c245818279948233fa13bc4d705de53f20eac67503d642b490185b309a201fca7b94a703921c72042c1eb07b21cfc272954d0dfe184c00892e92d49020e380873e80ff186490185b31f7d00e600588ba806f07ac7cd4035998e0042019c085148e020c51d807f03aa284c01c8a0f0566288c1de82791466515c2308a17006a286c12c88b5078a4c8c9968a37023200cc513853b20624c1411886ff22421b4a01ac085148e01fc52782b3144600dc01a82768567021452381d5142601fc52788f111ee290c5258a33003e289c4588033146d00e60ea8a1300fe293c0428a47010628ec01b803528ae00e484c8a23143609de23a8c0a8073020c51d81d51426515c1ee8a27006628dc1f08a95056500ce0428a47006600e413b42b394360acc45a840c856702142808a4683ab0d9c5078085148e07543d88a37056622d42308a1686cf07540428a470f6a289c5218083147600d401c926b289d0c9674d82cba2424c22159c085148e0edc1f341d5a8ae01fc5278085148e020c51d81d507560efc1db83bb1436283c50b8a23022226cc244809d0a86097c6c184da83ab01fc5278085148e075450d82b3142e41142308a0f0a8a459c50f800306dd0ace03f8a4f010a291c45988f11495075601b826b00fe293c01a8377070a07541c18a1708ce11d41598a27010628ec50f8a230a7610f42078da522be0e943cd42b3810a291c0198039056621f203fc06f145e189403f8a1705960c941b38a2b01060ebc51d43a58f82290a03fc07f14260d9c5158085148e020c51d83b726522a0203fc07f146601bc51786a7010a291c1d28a1706ce28ac312808314763434507909914360e84540407f810628ec03f87c3148501fe1b38a2b074a285c0418a3b010a291c03f84b7141d01fe3358e9100fd0f763e4853b0cde4ec21d2c3671456020c51d83a5075f365c52143a5859601bc5178625064b289c159863c859701bc51786ad08390ace28182b284ef1ebc7d54243a27e3af2042d457115e090c51182771426020c51d929d144e22b451b87b3010909de1218277141e020c51d8033006a22bcaaf8a17074a4172121c08314764a7413b8051115a0b2c457824314850b2e509808314764a7451388ad146e1ecc13b8a0f115e285c1da904484ef020c51d8037006a340c33888af1436285c1a181f314260e741c041f38f8e2712042ca17006e00cc9d9408381060d9c51581f3010a28dc3d287a7144e284cb6d8e350cda385471283dd0e720e9454041f381060ebcb0740af91ce2394a158ce2810b22b4041ca4706ce28ac0f98a4f1486020c5078277010a28fc3a780af05aa0c9450983e114360d9c5158037006a2a041c08a1706960b2c50f43258f56583a16ac3cd092e3c9a057c36714560b5450983ab076e286c0578a1685ab0e641b38a2b010a28fc3a7806f145e0b5450d83a1142e0b2c9008a1e85ab04442ce8ca284ef020c5078a47148607cc52783671456288c13b8399074e0ecc1dd8a1b142e284c0888da7228a4d8c6718bf684ef020c5078a4714860d9c51581f3149e00dc01c82771bfa28dc16a8a1b064a284c3d5960f0e9e549c51f432586ce28ac01980390f9e562451387a92c1e155c3a78601216a28fa16ac0370ac509de5118083141e291c5218367145607cc5278037006a4dbc29c8a1b143e11a46054083948e290c0f98a4f0b86020c511827904ee28ca13cc033006a3cd213bc3671456291c0f98a4f1906) (ReplayFast.packedGroup 6 0x185c1ed80109423268c5b580c129c208f61e78ca9091608f49a44a0f8e72268c4568b6516d6270c5af80bb15862d845b389e12bd9281e05d8ac3115a2d842bc87bf1676341c500c9c91549278605d8ac3115a2d843d987a7167615e45b149c5817622b43df91a52be5270e06088ab11e62daa05dc8b91e9a270c38b80d501822dac5b389c5169a02ec8e494e0938b270c38b80d501822dac4e28b3b21ce53824e2c9c30e2e22b45b08b672b662a9445790e515bd270e4568b6113862a9471a8b3b0a062d9c78786712721270e39c8357024622b44558b6b1386271420c8425211a27848738e4316cd27861f189e10922134470d841093c353545b549db891e53ba4e2c8ab16d6270c1ab89db073e12cc45689c516c1276e4558b6b138603641b184b306ae22b45b08343138b23344078b67212234aca6a49c3964e23d406080d512022d7a4ddca2d246d26d66368b669367128447385fd245a4e7c0e381c323a926ae4738e291005268e45c8f4c934320843e788030bd6225a4ccc4a91355262604e8099020d25ee64e965311d125e668591c50922594c2fa85f9146125de1d48bde92e74e8c008496d907223524b5caa50dae2a9a4b4c1b90721259e04d80990a8e006c134496580ce25ea4afc1c92475257608b912492af02c44054607896e181a49dcf2127c124ce2538998926330648909249002124ae4958010925f280c4f7884713e5111e2238e1e9257127c6024927972a2b9c1d08b00924749741c9491f902e2054217491796ee2d64aa986d700de2da248acee5159e511c5824913893654cc8e3437986f2193a487c51709b524365b18d1b1675242e2b3894292132ee45a949058a0210ba3c6c50318221d9c16e878c919712dc217487fa5ae133a43ecad111e62b1202ac055138500ce0198055209921c6019805521152156019805519e113ee019805509f503de019805501ed20f602a8033219920c601980551da520a601980551e390d0601980550681207e01980552d21207602a803320951fbe02a80331e15148e01980550a4510b602a803308591f8601980551a9d0bf6019805505f91f4e01980551a6d1cbe02a80330e5d1f2e01980552195062602a81888efb00cc02a877c8f7b015401994988f5b01546cf478d80aa4f1a2f2c03300aa179237ac03300aa1bd23bcc0550066543a36dc03300aa1b6a3afc05527811c6e0198d428e3300cc78346fb80aa3cf236ec0552da910e601984388603015401983008503015414046d380aa00cc4f046bf80665402358c03300aa207a354c05500662592349c05500665972343c05500664eba32cc03300aa3c32328c03321c51936019805512e5192602a92c08c6f00cc02a8f0080e700cc02a80728c4300cc02a89768c3f00cc02a8da08c3701546c8461580663e7a306c0331e8d182e02a8fc68c0700cc7d245d5806601547f645c3806601546b9459d80aa00cc78a456d8066244a004c0330011159e019890e8ac700cc484454580aa00cc791451780662432280c033179d13960198055176d136e0198055125d12de02a8033125512a60198055122d022e01980550115122602a891488eb0154493406780aa019a230c0551245117602a890a885f015448f441d806636ca1f3c0551acd0e96019805519f10dce02a8bf086e32ca46118b2486df56ccb55800e86531eb4092431183c219dc0aa88c31112071c3a142cf9c023cdc56342c1a30e0ace5c2822da12a32143b541d5913a4d0c19d413f8cea422209ac39321a20e3a098c859239a28d4944412fa5262c72056c7d90af502163e48be880730f64056803900fe22cc45c808500de50ea042c0ad007222e4042407f83d619bc03f90ac810b22cc0f5866f00160f64042852d00fe50eca7e8c210c264ba201cc03925d202b445983e70cde0f6445c8371061604d40978157026212f40089369281904d645c93ca825f19bc30a8131002204bc19881350cc2197c2b68deb0e3104c645c9111281904be45c80112b26503201cc3e7116602b433782b300160f6445c81d500720dd4097853b0a6614dc07088b5045a04fc098865f05820b3c38a940c859f0044ac98718858301e4a7e422da596146c11682c103be043c0aa42c180ee005c0088e1f1d9600bc5c5834b065252b4160880b0b9247f2116c22d0cbe05540ef871900220cc43e5422d9172043c32d8011198e5032097c3d900720dd40ea8079015a22cc337800b117204bc32e8661021e04c411683a5116a40dc3d082cf0afa13cc2e985c529fa1f0426882671f5a0834401831519c6506a167c60b0c2a0044a8a87de845b14249c6857c8073075403c800b0622083c1168209040e0b3c1b981d500ee0f9c45980ad0cde0acc01c800b07b20c2c00b91e3082a338c24c8831005e0d2c1b7865b083a4bf43cf441d917219bc96587df08ba0a7c2668043064209ec566436f906219bc65c86612596146c5c58329229652b2194c8a31a7a582a185c1df021e0542167c209045a075403b83e7116602b433782b3001622e432e911b218a2efc00b8011082a503428d803509320b3c477960d108a3912167c49911de0dbc438842e806b58fc01a41d5815a0c2c0ea83d9083a338c24c82cf03ca01ec19484ce88bb19bc3308135053d0b3e671849907b2134211bc2cf046d1076337800b07b2197488d92a10cbe))))) (q (q (q (ReplayFast.packedGroup 6 0xacc9f68b5b2d562accaaf90c9160d0ace8738578846700ec5ce87d5115a2e14119836f0ce62acc457873901b20acc8e4911718250ace1198b9d00761ce433987d51186268c03483110c4a22b45c28b8f0e8e003c1e98d8b160d08ce6d7806913461c5c188862500762e745d2963d2d5652aa116c9a3062218947828369163e106411e421582e61042053c5050d56358a01dc03b042a0f541598053173a029c33881111e4e2ec479983932af648ea053c22d014e2d244d18ba516b608cc6c4900d171e146c4e042b38076557c5c78b9d042a029c01d8b49134656cc5bc8ec91b1257bc5ad422d915e2d244568b85045a2b443d98b9729ea0b02116c03b2abe00ec1e988ad1346029c1888b49170a2e945c7942f0f4a3a245ad82150222248a10ac8ad134622bc57680a70622189464290b3156507ce38b8de8814f00ec5a488ad170a22bc0538ad129ea1ecc11688ad170a00ec0538ad1115e07448468aed03e63b8c59a41f383e60acc01d83cf00d222b445e82150dee164c63a865d1ba234d41c7421580d207cc15987bf00760f3c45680a700a622bc0e896f303d6347474d821502aa1b0499a95911ba10ace456803b014e22bc68396f283e701a44d188ad0076029c45781d12de65604a1087bf10ae41f454292491d36097c6938010814f557c034403b915e029c0e8806903e6283c3388677115a2e145a4803b15a21ecc4d194f50566508442b87bf073b354c7ad92231015029e0f98a0f0cee268c33893ed16b622b45c28b4900762b443d980a71b12146c5c78b9d115e1efca7a8f5b056500ee45689a3073a014443e88fb00762e7243eca11073a07cc4568669142621f45b54a1395662c1c5ad80f9134646345d24a11873a2acc4568c8514210e760f98b49134619dc3388b5b27da34e40f986770ce222b464294c1011e22b40ba87170c7907ce5078a13073a07cc568439d94262c1c4568b49170a1ecc6d7821d142e2cd41598b9d0f7e41f411f839d0686268c8858ba4942f284c50783e523162e72509ca0f14262b444d18069062218944568b8516922f8438b95b31739284e4568c8504d622bc9f74a0f915a32145598a0f142336bc06c8a10941f36bc5838ab3115a2e145288ad110fa22b455980d9134632145074a11934601a4507cc2506212806326842e93870c4ca8349a3973a3fa44b5c7bf2aa9253e4a784e492c7064c54e471181a6036c482467d847e27721b6c93311d101f646286d506da19f41b88e692b02258c03e908d083e01bc45691e90112233233ec36d0e223b84034867d115a21f604781748cfb23141b687111dc2508406088f3115e491c43e867d2d560744553908d2cea550480a467d918a0db43888ee1284225ac03489a30ee60f3c461867d1d3644849248795002217b46e98bed112e47cc0ca931093470db438880c111e6231443e8ee1115e491c1ce81d1115a3ee4846496b86da1c4446294211dc21efc03447118daa1c445ab8c5116a6249647488e510ca1d6a388c6d511d20db436a807d211a125c3b9834b235601bc05d86d716e618ac3888c2d16e11c4636a849909361c421b6c8c50daa245c94c8e9529be503447e806f16be268c4b58c5106d9041619c87c3020a1e521b6c6d5194634140378b5f198e48d41b683a107562b8445d88b506723c244f087470022219447584912ce60d2c83d436d8daa331c1b69235194634140378b5f0dca1ba431589e7140254c449289c316e6281e1bc834f069a541430d4a0188ce12444e2834b2ce5278624d919886db48d43d589e106da1d6c00883392331278691a87a125ce1eac660833906d92716797875e93871b5449288a8934718ac47e88c51346341424b88ed21a64cbc49288452ce648d44e18c1515c1270e0919313141a0db411f87ab0f0d268e09189e713460d2c1a1967315c22f042488ccf087a386c475923518b6211417e836c93470eb44548e51124b4cbca98946724691c8e59e905516e1063e0a7818f019509a613487231ded22e676c8227020e06f40aa457196d22c9c47c95d716d90e163e0885f05164cc205dcb67062203545af88ab16d602ec4808b26817722bc56f88ab16d60c4405d8b6512ea15c484640bb915e2b7c05d8ac3115a2d844558b6b2bda22b405d8b6706222b0c5b087a10f4e55545b1431193862d7c18889e116cd0c4606088b91e9a2daca70873916ce270c5af8311140e2d8a188c311211a22e47a68b6b084a02ec56188ad16c208745b389c316be1d1c5008af9079e37246088b3a862303044d18b6b29c22d9c1c2844125ae270c5af8419115e2b7c50780bb158622b45b08925138a13141889281191a1efc500833104ca4b4457c4a01843a0d0c1ce8360862302ec6e4805316762b0c4568b6129de0c4450049c5904a185c05d8ac3115a2d8456f821d113a53bc0f18db909aa0f94ad74925a5ae2094247848d097653bc1ed4385915e2b7c4d18b6b13862d7c06080bb158622b45b08b6714222be4a708385101a35c45b187bf1a0e577a1c2c0c113462daca708a0f138a0e1449249c58182268c5b594e113862d7c5b38a0f29de215c24781e316c6134c1908a12924b02ec4578b670182268c5b58a1129c2270c5af83db0642284c5b187bf138a2492509c8af15be02ec5618a1115f20e744e18b5f16ce27844568b61043a437a1edc89d0c22) (ReplayFast.packedGroup 6 0x640b7439d924602ec3568069002a0354060800f115a22bc1b7808f01121efc39c8d07222e3ad43739067119a056420c842502864234119c411082a123c5ff89c30f2d050e00a80d501821e5493d879b108a082c470846714f101a6456808f002a003c33488af028601a40ba86f704660dbc32e87bf0a8221dc46141438e7202ec3128015001e22bc334808f115a0224462839d079e0dbc3df8d07222e0f540a186252c990f5600788ad0d5a1894047906d0e922ab456589c916850f3e1f187c711850e76457866927d20e741f18e4311862d145c087a119f50e769f480bb115e0dbc00cc019181a0d0c1ce834501ba42321ced5f7139908f672981578dce45f20a3cae701b22ab2059c5171315023e45688af011e005406a80c111ea003c462836f016633440a3873900322c8c5958abd165a1d1c69840198cee01a402983e5222a07ac0aa8157038e08f400c8ec4828f1ce400a80d50182003c04788c506de02cc03480bb0c4a1ab447a8147155203646504147873a2a845918abf076a08746c98069068a051a1cec50300d2408405d4147a11a0d0c0a395f686df3ce457440b38166023c007801501aa030442b87bf20fa1e54461851b150a19dc33482b31806325c0e880bb1c92576a159c25b2ac902ce04782b307ca0f3cabe82b3079e023c007801510ae1efc83e92810f2a270c0599285180502ce42b87bf079e41f44e18805140a07a441381d1298a02cc46090388567023c00a80d5018223d400793dd16462cac55e82b307aa574a159c7bf10ae1e54940907d07d219dc542807b03ce270c4028c030ffa13bca629039188d023e047801501aa030447a800f00d202ec31286ad05660f8c5918be116550ace457801501aa030447a800f118a0acc72187d716462cac59688c3243a19a4a3142b380d202ec3568625001e2d145f08b8084db01e46244267900a482444e415782ae1cfc3a1852d033e41d212ec1e1021a055211ec6771a0e07ac1f28155047a0974abd81c709aa2254901425d87ca07ac4b98e20847b19dc0f583e502aa445404d86111c42480c3a285f50bf209740cf84f100da310a106c0110c221bfcae6401983d60444198964709aa4ef40ce8267062a083400c844884671bfc4cb41bd8a061ecc75541439b1657da059c8570739003e45688fb118a005400780b3115e0744084c0bb0d5a2d5c2b98ae881670744339836f0c3222bc05981090e761d0c910852d2bf6066c0dd9154821319cc1b787d51186042445781d101aa1c7472f81bd1b7a4bec8b941098c32026c9108e83240a3b62059c7d50c320acc90a882d0bf2525a007c1d10176005433980b306de18643ea9269001e385490a804f0e0642ec0a180110ba63172007c015253a035400787390c4a030447a88bf1659003e33987d511865b6c1e7800e8167005406a80c10166439c9ee40b3802a19cc94a801501aa03049ee873903a204240598147879e122c11e8391071e110454e95871f920992084c73903a202cc06ec3cf091608f41c8838f087e110454e8417062636c2059cb03028e2abc1198b80803b057406e85671271005645788ad0e72005433c806f0176189400e86b7028e21f200ac739002a02ca075cdf12c7e338c07540158cf2042400e86b71202005484684250e26233200ac26d002a2cb2389c80d011219c642c80ae816722b405981090cf201bc05d86250ce22bdc56e89091b1519c63898671028e22b405981090cf201bc05d801d0e721c548db86b71bd22df238ac71516825aac596471580de02ec31287152d5622fe5958e5b15e51c5603780bb0c4a2cfc72d8af48e27240400e450792ca141a338c7390ce219e403780bb1e960072338c109016619e403780bb0c4a2a6c5558a991cb63ec2084c7150ce201f408480b30e2619e238ac1090ce201f405987bf1a591c4eaaa8d2c8ce3007433c929d115a01bc05d896b2c690426084867918da051a084c6791e7615946288146816702cc33c81091db619e40599373021119b69ba8664821319e4059922b118a25ac49d40b38cf2042491580b328110e26474923f2ad102ce33c89b30e7219e4059908c821319c4456867900de02ec312801d0d6e1ce4084866d2c9d042633c8715263e042433c871502321c4c6718933071e3bec8e541098cf21c5439c806f118a22fc971838911d21c4c671865b245a5b8408447158cbe1c4c38a8933255919c633c83d50ce204447998f2707261c4c9ab49b3936634424d1cadb01b22a824acc0b70302058a43ecd0d155d19e600e88f3018100765ba887d003a19b43ea88ad0e72326c5b7806916e21d1c05d862512b221f400e86790faa19b446288c3079e560233cc66d222248b46ed401d90fa1f5474f801d00d22dc48f488ad0e722dbc3a396650cf2230c1ea89599b162bea00ec87d0faa0074aaa8b7a803b52a400e80bb10fa5aac4578bf31ff100760e888af211a0074570487d90fa248e0e888fba11a007439c487d915a2dbc59e80bb23d237a22bcc1d1003a42321e9c6a717c10c46b188abe84672944566422d8a2e256201dc9a300762e7411988af045a0c441b78579253a557ca364311845a268c47d422d93462e7411988af15da00ec4568b852d562acc94e80d916b60acc9f6831115a253d41da90c9160e0d944528345163e07441164311807608cc5ce929d1346)) (q (ReplayFast.packedGroup 6 0x1c9619c83d7099d1c5640c845c8e271e845b380bb16d2227c7208cbd25d22cec09d87b500a20e7456146b796c202246804679a02257744908873002119de4598b6a8b9f173c321839901762da4478895116ce2db489f8af9075a0eac5528ac303d633b419c8c5b0abe4ba2339c8f716d919c635285d68c87190c56f46699f7e5012321c5cf01762da41dc8aa507422be41db8ac307662c9c5b38d6d0916181e0018b108bdf0ce4b2345cf81761bca2bcc0eb16d915ce8e9834d06f915be97680388acf5214302856911d221d4a7b452d80062daa283c56712950fb605d8b692bae240c5af43e391d22fdc499437189422194a88822703860f8a19fc4c909960dd213fcb9100de2d8a0f8cb6100de2e1a0d9c1b31add050645a87bb0aca14b454681c51ce6217c233814116ae2abc5818e7715d105063dd852d151a1294289849b03760714439831d10be159403788d7115a0f74026915d1d1e07c413f814d028222c438b863d09e61dfc19f85cf23b21e4c2bf427f894a0334458856e83e31eecb4e867507be053c0cf88b10da10506107827f26a2146c283814116b2245c806414183e205041f683708a0f141c58741f183e2192c56e83ed164914b645a93850f761e546f792d5038a126c45888ad22ba070429a852d019a1294289856fa1d2244c1b1452d84a6032a283c1f116261b5c58844f1a24249d225ac465059111c624984d288db215c44d446b85860042224c339099e316c8a081bb22410fa636a88e487cb1ea46d143d58e9241ea1d2c74720f509c65cd802b04e22e544bc8b8d2ca621bc1d287471706208440185f512490e96037802b2ca609c45ca91bd092e12440978b6920f62d62138c02b2ca62e6cb1f827100de2da45ac862b0056125c2488ba884e31f9c3a79007171a25ec3db8564805754b49b894df04e200ac25084a5094600441ea88b300de2da45ca8b050c4a2bac1a183e518a217bc1d2900711510f5607583d487cb35f45c6402b84e24dc4a9680eb29be239c474885910ca544411381c318fe00ac1f1d2311aea0e5a015caeb160a0d0c0154271aa5a4dc4a6e94df16662c74138948915d6106c1f18449172a0f941f4874f17191126411867087d354b4138806f16d218945d443e5972a2c745998b0508d204bc0378b690c4a24b44fd8c510daa15121f1c3e3025e39921f1c3d5258a401a1eac82310b226ac472402b98da2e3447488e726d200ac42c8b590aea2e52138d52d26e248b4138963f1bb509c6a6e8271258d0e9642f87b71e5509c6a96806f16d218944969371074a31446368071126617bc1c28270874b2c741f1952d00de2da44968b590c56245c9b894df16662ddc5c68d890d12161c1d28b951046216440143a58d120e94084846d0b160f521d2c74713f6151408490670d120e941a9835102be162c2c6865900aa204c42587f687c7537c599841b2c650f5625a846b0c0e1c921e7c53b18710016466939300de466a000c0050002141a1e3c24d08e20df2067c3b901b2364c0678369068e140421a842e873b184430b966325d2316c0dd81e914da475a1b7cd170c322cec30b835b268e1a9459d8f791ead0d6e406882310662d949308b6083fb199c0fe40838cd607ac041423d877e3daa119c1eb078e10f424584d083fb14ec3e08d5927b6045c33041d18662221c94441758932126c00884bb21ba57820b7cc7b19da1a02084c5890d561a22048c3e11d0900661e186170c22374495240159bba211446b88ab03a21a9400c801503fa05d40f58091011e2f1c92f81430ade0b3419b839907b20f345ec84d302de498c57f8467068604220fec8ab1f9a235c4fa86cb00d107460e888d503fa27d20e8c1d11bba22ac7e689f908ae05d404788b30ade498c1db816e83a3235c6ee81d103fa27d446a88330fba20342b78b8911563f34459910524c507f66ee88ab1f9a235c47b8a3d03d6024483941d19bba22ac7e6884511ae0ce41f0898713ea20e444e861700d105d64558fcd11ae01a20b7cddd11563f3442288d703d602440a18bd902de41cc9a3880d10661f749f48d0082df07ac6ee88470d962f1c92f89f5066e0f641e684d324c62c0423393cc8287186492d90ac8213235c497810916c603546064109908e2f7c58040d5914618f431f84df09fe1c443ab8753171102466ee884501222f1c39995c6812319ac33a8ddd03d622ac7e688d7125e211406a85b11072185c46a8d612a9222743a084190886024493183390daa3fd4729856f068a0edc7828dbf06c63d540fe93c50eaa1c4206ac8d70cea2f646ee88ab1f9a27d49a3880d10661f749f492bf1166498c04790f50add023e19c964880d323dc51e401991ae37744fc86cd147a22ac47b8fcc802b024491989ec801f005406a80c1001e23d404788ad011200645918b2b165e01a40de8abc81bb190c1ad88cc80d3005406a80c111ea003c00c88ad011e4f744628175115e56cc98396e68033023c4568015001e01a400c8175115e390c0844019802a006433b800f115e22b406a80c100d205bc06e88bd0e72023c04495db119a1064212908d03a202ec11e86e720ce050c0ac823282df1ce435685790175037639c808f115a022406e80bb03a205ba06ec739011e22b4044868501ba05be6da908c8033023c4568089002a003c46288af06de248c05d839d27d2) (q (ReplayFast.packedGroup 6 0x12e45b694f710ce2d9a25cc0cf164e02ec47c8b68819f033c5b34293879a4122067c293019e12fc25c8b6a897f2214443883913f227d436681e909a61d0418e81c90bfa004225cc293019e221c05d8b6911e22db4433886529ee004440390dd13a5033e06786a509722cec63d871315be14b425f8b6b01762da425c8b3b0c3219d44ca87928a5b02ec5b48ac3076e1864552804f1a2e343432288a71ca613cc6c986670b0a08743e68b60819f157c5b1852d09722cec30c954d097e2dac63d8ac30e262b7c0018b110af22a943898adf1a2e033a2bcc4bf16d602ec2bc8b68819f02ec5b4871315be0edc149884513c62d3472987751abe027c35d86bd01e61fbc067455f897e2dac05d8b690b9e0a4a296c4b9167612fc5b58c7b15860a4c05d8b690f561ada25fc71315be12e459d8c7b1586186425f88d52a9a10642218aa520322c4225fc4b9167631ec56186190d4a2f1c22a833711421e843e687c116c22d8c3a3871315be087405d8b69076e0a4c422952b1a1a363c552910715f112e63898adf01762da42968b610f5e1efc5b18747097234c456144b98a5a16645b587c716c21c4c56f84bf11aa10642218b1109720d146768d1706c512e6296859916d62d8425f88d508864d1c19c8293063a1f5439886070972157c0e484b0897f1c4c56f86a5097e39ec5524731852614b42cc8b6b0f8e2d843898adf03c612f4a7788d50e622d923eac52d0b322dac3e38b6105261c4c56f8dd110b617f45b2873111aa12f430347c78e262b7c05d8b6907420edc1dc8af915862a946b681eb097e3744ab586068f7f0a4c3898adf01762da489087bf07420edc1dc8af915862a9424a8d6c8f7f0a4c42b8b650a5a16645b58b610e262b7c39888d5268e1064221861716224bcc7b28ac28e6302ec5b487af13c61a945e382cd0a065a1c69786928c0f39749a3459981762da45b087af0f260a4c42f885916c616645b2452d852602ec5b4871315be14b43d087b50f522b0c5b18339116244844508b6b0b2a181a296c52d1ea5144619c85108a5b14b45b2829301762da42cc86b796c6173e42f87928b330a4c42280bb16d21c4c56f80031622368c5a6857991e215e2296c29301762da445888590f262daa1adc6190f9a225a149c59905262d9c296835b16d61c4c56f80bb16d2000c58888f116da23ac94494f30e6257122ccc0bb16d20d6c5b5829316ce14b42cc883f03d2134c0e887928b330d6c5b58b610b9e2cec2cc86b716c916663898adf06b62dac1498b6100062c442968599081e388c40180e7082116663898adf05262d9c2cc85cf167614b44068a0503d2134c19c8ac3043a3df22e7c5990a5a2d9c1ad8b6b052602ec5b4871315be4e2456180032bda2c445b285cf0f251d8645287608c87039c40145cf91d65884944459996ce02ec5b487af0f622cec9c48ac28a5b0d6c5b58b670e262b7c296861725ae181a296c41906b62dac5b3871315be14b4406859916c220fc22086068b332d9c05d8b690b322b0c19c9389113e2cec3e1927716c516661ad8b6b0b9e02ec5b4871315be1ec410e90a28a5b2d9c1ad8b6b052602ec5b4889d06624a243c9435b9eae0a4c5b384c30a5a16641ad87311126134a2ccc52d16ce0a4c05d8b690e262b7c92d88d5101a208c4fc8b6503d21d24269833921ee2b0a296cb6701762da43898adf0832110c4fa8b110c2e20e444e833920fe2b0a261c4c313ea1b2c30b88390e82132444e44c384060d6c4fc88931c790d6e30b8d61268e2254adc4203a4b6235482d89f881cf0b0c15e80e70022166489d8202852702ec5b4871315be0d6c32183a1076e0ee45b58af915862a946e8829316cd12fe3668bc70d96115487042938672184444e8293011d0d6e05d8b6912422db4261892116da12fc233835b16ce227444f925b104620cc41c89f916ca2d844fa905b0daa1efc56187c328ea2d8a1b7c8d50e8207a44f4435b88ce14b46e88af906b627d430b8b6686b72d9c3898adf068602ec5b4861916760d6c6b088d50d4a1f1c5b18bdf1586023c1b747c78f6e1f0c5b08ac3043a3e2a39cc48d271514b63088b66897f12fc5b3830f0e262b7c3088895112600446b0848f0c0e2daa25fcb6709760c3c3898adf06722b0c25f94f716da1ce42458b110f7e2d84296925b106623523dfc0bb16d21c4c56f821d0f6223c45b5925b11aa20344118d5d16c91ce625f830f29ee3efc5b684bb0e262b7c05d8b6915f20d0c39c8b6111e22dac92d88d51ca6208c7898b648e732db405d8b691162130e4788b6a897f130c25f80bb16d21c4c56f87430e8258bc5b587390f2723c45b647398922181a389c0bb16d219dc4788b6d0e722d9c05d8b690cee23c45b6913f15f21c4c422886710b221945b2875b00221d3c0f18911281e2b0a389cb6701762da433b88f116da44fc57c85cf0f8e1efc5b380bb16d219dc4788b6d0f8e126c3c9913f15f2092456183390e2622744068b6701762da433b88f116da44fc57c8249158622d45b087470a9233ec59d47c796ce02ec5b4867711e22db489f8af90b9e23ac9448d7b0daa2d343ea8aa50f8e33ac1248b3b0a922b0a3eac3d903d6564a3e3cb4d15f22a9466d8e4b1ad51efe23384911dbe2c4235bc7490d6d1e4e308861700224ba466384990662553a39cc67916c51ade05d86b716d1) (ReplayFast.packedGroup 6 0x1574a3286530e351c5e47f8b2a8ca7267c2ae94652ce2194cae88b1e8ca721644cf855d28ca59c4b2d8653061e04c44cf855d28ca59c403780bb0c561c5c1a587c719622caa3eac7d923611f1e1a588ff19622e1238bc717160d0de629283788ebf0d2c1d2471b825e2d641d28b828e2f23fc579465396b623fc59245e7801e2ea22aec859220114b62898cb1178912e60078b471bee2e0a187c30f10b22f6cb4d865288171c6c5bc4319801e537a187c85911ca216441088030b0e1b54458806f01761c5c312868884a309446db8d1106320c3a1b5c06f01761b546718ee916b5094612884a1072e098400784a11a2231b4a7b93ca84a312841cb806f04a2082c3ea841684a3003c12884a1072e0994a49875f29650946007825109420e441cb8313081e0dac45b431981320274250806f1b6e4ab418b8318861f071ca7b85e684a3102c84e84a1061e0e5c18982091c5a3954128806f11ae12e429c87c723d20964144877f09e61574747863c8973003c205909d09420c3c1cb8e2d06260b241048e5509721ff476644b9881632940ac84a1061e0e5c84e831304a201bc05d88d70972004484988731d1e458c36a94f723d21a2a25cc4a1061e0e5c2058e2d0971102e250830f072e14b4105831308163012296c30f0fba14b425083970f1e36da296c30f0fae12843ee8289082e0e5c0378ffd0a5a099404e92ac8fbb003c3eb830f0fba1ff6a4994b28fbb1f5c2508417061e0e5c3ee87fd1ffa4ab23fec4a1061e0e5c3ee8e0b04c2004425cc4b91a211f76250806f01360274296826510e638648b147d7861e1d7c075853909420e5c3eb87c7063626248b147d78942105c03787d58a5a070c68847c784ca217ca9787b722c617e491892b68ebf003c29c949329bd1576671865f22c619942ae886519850c3e250806f0ebe0c3c207475f8ebe128403787c7062e36da3e3cc05059201d454e475f894201bc3e382bf0ebd1f1e9dd852c8ebf2a0c3af8d108f27003c5cd475f838e338ca888db684a3128403780bb04a21e4c8b1875f0a5a0afc10594f719c60e5c5bc957f16b51d7e25087c7072e1d7c8d38c048ebf1e4c8b181590ebe1b5403780bb0e2e419a3e3c0ed0f26458c36a87c700de02ec38088b502222de45768f4b15651f1e6b78b5a8f27094425087930f8e1f546458c048fab01bc54e80750326380c84e47c789420e5c7ce8efa8f270944250806f0f2614b6207852d082d1e4e128831721f9094604d8251038e44648b1425189420e5c12891632462070c6ba4251801e12841cb823f17422e5c422879302f209447058ad1171e1eaca0b47bf8efe22d44dd47938136006c25c91188c87190c402475f8a722e72398c00f25124f2a38dd18316b51c4e43380108de701343ec806f0c3219d4a7b87430e7616140cd85d10da11ade31e863f01ae1f2a2b9c5730ae119de24b8389871223a433b838f0636338a33bc8e52396338a01dcae71dc62b2a007c8ab001e00ea1c0c06f01750b961a580f50701082610482e48563253c15846738136026449546459cae01ea2efc34502be10022e7c58709e6175a2c4d08d163903060608ba28af316342c489048abf573c4048805095e17dc0a443ed8766443a0d9c8a3221106be29b8010819f0d2428b40bb81762da40678b5f035e240c59341af8176033c0d781b316c6033c5af80bb16d223dc2bc8b6d16ce394c1f68571078231b442f8af91622126c08385f91faa54bc2af8b648b330ce43e18e828ae740446714571a0223274aa8455584b23a346e88e0e836715e4067857116d606cc1e080bb16d2033c3398b5e8783110c24890d311ce54440e18bdc808f1e8c3a38c11043a140c1e08047077242cc483887087831e8c3a38c11042e087c68085030ab215542dd851f0d261c4435c88710c8106ce0d98adf16220d142b98b610e8e0f042bcc0cf16be02ec5b488f716ce00d45b645738ae23d4a01ac0351fae338a01ad133006906ce45981b28ae302ec06786f28abf49145b0452d8326005a25cc1c30bfd0fb61f68b27092e26d21f6c3ed16cd06ce05d80cf035f1bcc5b54165835e06ca067cb67019e02ec0b2857115f109be320835d0ed5080630c8667244105960b28adf019e2c9c05d8b6911fe19da0b2c0bb16d2033c59383a716ce09bc4f188ff11f22dac5b68c5116c614e4588967116ca1d3c234841b0686355c69f8df306c6080420080d30352059445489410c4e145a251c619070909be29684a3169a12e45b3826f0daa31b4729890c897312e457c80bb16d2033c59383a716ce53dc30c967905162b0c5b182491be614e458844b9a9ee12e48e544a381762da43808b6d019e23e4593431982920c3e4b1841684df2d9c2af846701762da429684a709462be4588834b04de2cec30c967905162b0ca678b6284df02ec5b484b90abe14b43808b4d06322d842518b11094e2be41a580cf164e0e9c18782f908ce1b544f1854d0f5e37cc90f806b203a03fc07e826f0ae62b0c3e18b63121a483c292875f04961c6c2ef89d88ae7033c59380bb16223b8c56f88b30af109be80e8899113e203430085730a02145c48c84db0a42192c2ab88a3008e09bc3b443198176033c59384a715f2128c5888319061e49d45b18df515861f3c44c88330af325445b5455fa9ee14b60678b2701762da447c8b6c8973)))) (q (q (ReplayFast.packedGroup 6 0x1d546af8d630212419c05b87188b0b44d46768914865b245424c832d073243ec89a453190ca23b227dc357077227540018ab289e329b427842df8f820b7a256c25f05bd0d661c08de6851b28ac008404195b201bc4bc8ee707722a7c02089b31649010603789791dce0a345968ad907722a7c59884fb0732191c1ac8b230fb2013446f86750c3245242fd85311d76010475386f3166e403454f88df0be617ec30c8675009a1f642c286e703ce188c03d84ad0a1e1e8c59541e783ce1b1439e44ad953e19d427d8d230c9e2cbc0768bb303ce2f521acc06f12f22cc4aeb8ad9051a2cb431187a906b1102636180110c221d040f389f911aa1a7c1c8840909590d6645688b116561d1c6088359115113ee28d917711be33145924033914600ca02fc05f09f51b6e1a186da800f1e9c00342c18fce0b02415c3c31f3102fe45380be885b1f0c21643418a4a0d023dec6251941073e42d89a0836b073c0da46438156190a38ec035148d159e25085668da301d441546858d0a1c72367c6850da11a8634286ce802f1a1400b417d8d0a05f22d4c6850b5116be34285ae81771a8405d469f8d3e02ea3bcd519017503a607480ba8b43168405d46c98d9202ea34bc697017505ae0b580ba8d2b1a5405d417182e202ea0bbc1770175166e2cd80ba8d8f1b1c05d470d8e1a02ea37ec6fd01751be637c80ba8def1bdc05d46c58d8a02ea361c6c301751b0636080ba8b4b169405d47098e1202ea2cbc5970175169e2d380ba8b3f167c05d46538036150493d43138922524c1cb841704160c4c1328a29238a0942019c8a50ca5008e011803289f716f427d46dd868a1ef20c2cc2f0db9001e003818485831d6416044498ef20d8a216c3d70891009e013842c94bf54843c941f38d0a07ca52ec49722c906d637481b4864b1f041924a5b879a37ea52bc1a12b4d294e4dd8da882131894084423d8f6a08f2527c3bf19a51c46011871094971ed47b3413f876635fa051d395014503de09f857a80b7016c07b47ef83923382012c0250fdd00fe3e4803e8f97009c3e549af8cea26ba38cc0270e3129262499226828328d40a04a478a720f02149cdd10525159e29c8566948b1f247cb4a438f92463a520c7c12d1128fe1e190c2947721847a74a37a1ba2eba3ddc7bb1ac928d63e48bd2946717147094a3187ae40ea062c7bb018928be03c8e4e8f3b07f43ce4a2b8cce49a2073c2c501cd289e61e879294473b74060496392c6248a510c9f91591253e057894e943f52dc4044a1ba59a1f8a50bd0350fc927564ea8588942734144374a11ace61622507d2350fc927ee6aa880893db590c43846f18de220b24f1d44d0fc52766a3480c093a7551406049c1a59221624ddcecf0181156e510887689d713ac2ad48bb9176221a45cc1bb27f90c3e7f08886851b0e644bc8ee715b20ee454f828d12f23b9c598825da24246e2037c8b907662cc44bc8ee711720ecc0378b2d23720974890406f91720ecc4bc8913127248b403780bb061e0f8c6718b2f164a1d3c315825d115254441a28db7161526d69168ce28d371a6c05d469d8d3a02ea45ccae112062b62351c6a3017509764bc83b307722a7c086809b07320974499839084bb0ecc59488f72a89010645c89130fb246fc026825d0c3239f402085fb0bf2225c7958ea70e76208c4fe48b98fb246fc02690f32b1222e41f149b3a80a3efc12a800e8de71f648df86f293572bb442c83b31669265e33285ed199a151a007c11107a20e4a002c00f000925ee0078fcc84e3003c138402b801e00aa0b7c00f02dd249e007892692f3003c8ae4915801e24524bac00f2339245e0078916825f003c0974973801e307202ac00f00a9152e007854a8e4f003c393496b801e52924b2c00f200d258e00792da92a3003c889494f801e2fba4a5c00f286924ee00794289273003c9b8492f801e381a496c00f2c4d24ae0079448924b003ca214923801e52ca489c00f2a5924460078e8a921b003c5d64905801e50ea480c00f28f523ee007940c91d7003ca3048e5801e4dea461c00f252d230600793f4917f003c9e548bd801e4e4a45bc00f14e122be0079298915b003c94548ab801e4a3244ac00f206519ee007867a87e3003c1f84887801e2b3a442c00f16ed21de00789fa90eb003c599467f801e19fa438c00f17290fae00783ea87df003c1f7486f801e2c1242cc00f174120b60078b469013003c5ac4681801e1a02341c00f0d05201e0078aea8ffb003c55847e5801e2e323f1c00f17051f7e00787e48fbb003c3ef47d7801e1f8a38dc00f174d1a3e27992b4835b0a741f08050817f1a2434781ad017d15763a3858085670acc3ca4131801e22da071c00f01c622da057c00f015e04c418784b329bd0c3e007830f015e216403780bb0aba2ccc5c19153006a1a645ac8b8d0c561d1c4ba85e6815f208c098885911ca02bc4d5455d801e04c4a6f89750aba04c438d96728f8f2e3c58393f917091c6e46b80351d1e04c434c885922a60c3c91a8d0527f24b3234cc035026221646288fd525e2041a2aec00f0262537a18ac4fd084e1f4a098c859062a04c44734315933e14e4b3841318a72003c2ae8859133e04c4a3b8315206a2e32329c74b0e9a179218ac06f1a160724a7b8a6d062a33a434c84ef2971157600788592cb604c4187806f0176) (ReplayFast.packedGroup 6 0x2dc40688bd067231ec65a965525ae57142c781e922552556044894310e2030437386ad0c4a21bc45a8807068630dc34449438f2611a429c80b690c74ba430b95cc88d311a4431892e91c70e7c3fe48638eb221642c48003258513be2779008909f1bdc34d869f032647c4649866509de29942a185aa88d311a405b8793025e20344278965181a1b0c46a934708ae22a431188090dee181c34d869f097a166c2cb91f12942130c431900a909f231496248298eae1c42234c401100e1624234880180062162234c58910ea1004403841b12f221bc0978871118a1fac9638811102611a4400411f842e047a400c363100d11a62c48807083611a443b80db085e24fc0358fd912011fae200880711621894375c86f12ca362a200c8b5116624ba0aec40107fe057c0ae87eb055a10bc47086eb096d1fa67bf869e8dc7119c26984cf03d60fba2c7c08f0f9e0ce442180512caa0c6c14e41f5a0f6202205bc58f018221c40fa80b70b3a0e02329cc2d0fc902de2c780c1016e1f8c3c984d98f6e5552148c6a30d3e171c14844658022158423284d8855f194c1578ce4835b0ce40d680948d2b0fd434f46498f9e595444c831d062e103a2cecd7d0fc9163e46b80b70fc622c447d43038aea2022158c303056105f6364817c8a7b20a42c444d981d2105a1b8c3430b12094443742ab87c60dc46db41f5816e07d42c48345258507d605b81f5016e1f8c458825111f507d643783432585056e3d087b703e902de4068759125e056c2c480b7114e00ac4598443133a201c352834310de08e41e68d0d0ff908e6245840f25a24ddc2678e2d047105f6363807a81c305f400b80e083eb37843f241ab8132082405140b78eb224bc0ad858910e207d40608793102620443a48877101a02dc3f2897b181a06ac31188090556119c2958875124a14f43fe84d90fe114f608892b1072e221c11f87a71b5914ae4598443133a44bc20886c90d8e26e40bb869500f64ffc9418337002203a426784d30a7a07bc09b8664855706ac3118809101a21c43a48759125e056c2c48c0d0f260aac437802b088626748b38a2909161b243638e1b2b790aae0d581f5018202dc4bd87e510e2221415586e111c112a619c82bb2ca90aae44282ab0dc62382155c749181a21dc32486230c4e20446438d470f4a14ac4bf898512aa1854254858f05562ff20d5cf1310e10606917886e816f056c43881f50b3a2214353862501821b64409881110ee18fc83381810912250c312868920ce1fa405b8163035623822cec8710e9216743b2d179101116763ac892f11661d643c9892f02b616244388749101a00ac40384430b3a1d9441681a91e8a221a3b2cfa91476448439c85eb82ee10422cec99d0d921b1c03d83370886083c10e93ff110e0fd40d48c8f1ce6332c89044d981b20ec46ab8d93005210bc3b2860d0c810abe1fa8863249106a62218c8f25e62354430941082b71d6443881f501821e4c497881310221d24442882903521b5448b86d90dc61b844598807109e2004403887110ee056c1ff859d084628020adc80707e621c443b82ad055e139422e817f01b6108c480815902b61a7c35180550d8e136403d85ab2c9617acae383e906c5200623f880110dd213e44280c110e21d2443b897b11ba1b8437186d90daa167415682af09ca1854454459d880a1fec0ac85870d4506a64388759125e1e4c0fa882911c606a43f843f58e1a1c2400841a98182204c408888510ee0fd4535884d109e29c440486232cbe35bc22e859d09ca06a42024a71908a1d2440687590056323c443821d1f5220b449d87b30ed529ae53580c114e62384442880114df18943538a6f10cf3d2c3fe480188de21d42338867110e3ca43fe89c9105a1f04498870d023225ca1faca6b018229c41fa880114e73a84404480188de21d42338867110e087479488010ff929c63f588e1018129be7ca8a6894d703044098811101a21bc23f88b314d61fac4704a6b900e21bc23f887700562384422884d109e323c4438915043a3f0c22e84e51eee1012471c87103ea03043f288e32b3a21ba471c759125e21c43a481f501821e4c4bd87e51166201c01588e31e0924361da87fc91c721dc40988110c462024486860d085e29ac471888694d708747e1490d91c6221c3d3902a91c72384433c3cb0672119c9ec84d500ee4ac41c8811903dd20a61a287f19166201a201c40307fe05742ce44a188061fc434843e9900e243444a91b9110d07d61c087590c4a21c449787930e920fa40fa8809134203ac2f343e987d222141c086a70c4a204c408874910ee128440488e30bff299c2c444a1910a0e043538625102620443a48877101a191c47388b3100e29ac3f28e5b10de299c250858883eb22141c086a710e21e4c40988110e92191c48b886710ca00441c0862b10e221dc4548a671abe18f48338589017220a40ac81f50bfd29ae44283810d4e314463689890392004451d8a6997c220b2533ca610b1a1a22531c52720192986454906706a21962523c0d10f9526d687488b3136a43a45308c6d148d2986499887317d622d44068381286602245c28a3b03e62d22523c8b5286526d643495b51b6e45fa417c6af0f95202e4e18263100a202c00d882f0bea16a24d0c9b507c51bce3a78849187502fe6e58c2d069e15e405f45f38eae)) (q (ReplayFast.packedGroup 6 0xca444341a1925e057405b80bf101a18643e6835b11420cc40d08809087e44fc440443f901a31ec30c86a50bf60ff6b6180f683431f3430c88a1066231ec67f804f06b644fc3338a14823f057405b80bf101a0ff408f9425125e068430c87cd0cce228426487428343509442c81a1087e113c2c482298006201a0d0c1a10452014c6c687fd284a216403d86c1116a100e8b48806845350141e587cf18f614440288e6d00f5047e05f83fd02ba02dc406811f08a6100c0fe8931092a078c08c82290e8231947058ce50c2e08d4840440388a60ff40ae80b7017e203489f8493080650141e58339097731ec02896f92ca9124e24984bb2ca9131e7da80108807047c1fe80bf1e520ad42014453823e1d641fe8419016e02fc3e787cd110e014c6c687fd056a162480c92c2880716243fe888708324064631411f817e0ff40ae80b7101a24bc3f1845313ea181c403861703c607ac45c84c709921cec3fe84c31142199c06c9121105a1f5c02880a11f1e4acc3128299023e3bea1fec15d016e20341fe86110a62100c4888741125e33fc45c84c913ea32dc26194ff0bee175a298c80d016e05741fe809b0b2a02fc29880c1101206842f587e512f620543769425125d20563088e81112e0ce419b85fb00f61b042e886e701ee1fee6c4882c8ddb1f3c3e688870dc70ca441645eb816e1844406886124b6225c3db892e8b2b21c44b2874f0ff61f921fec15d017e02dc438880d07fa25943a787490eaa1d5c3f285950d4a4b0c9638809102e20543888d5e8b2b1edc74c81e31d3625421fec8090c460ff2250c1e322410ff605f80b7227e0ff440384530b29100e3a089110992361a1fec0c11012057405f80b71e0a162496b83fd0ffa0ad43528d2087fb185c14981eb19321f943a0882d1d121b020aec0b7017e21c443b880d0bd624bc3f195d71022204c06088b3100e1bb44048623101e10642218589068a1b8c0ae80111d3648fc3fe83991a11057636a85d90df2100c0ae83fd0941203e46a8bc70e561ca492d83370bfa374426946ed9f7e124c19886e30dda2352371c8b3100e124c19896850ffa036420c844313ea162430b88292b9652422f5c8b1016e02fc89f80b710b217ac3e687b70fca1f3c44386e3017e124c19896850ffa2034407882900321ca440383b512fd203e05f88590bd61f343db87e50f9e221c371880f016e1bdc24983312d0a1ff4b008807076a25fc3528f4892ff201c4a1c7fd056a35442c4480f8182261441688710e9e0ca440446e3905a02dca7b8fbf0182202437180111d121be2371ce890df917ae05f880d016e203c6e888590bd61b8c00883312d0a228400c8729100e0ad449fc0030b11203e30885fd112d1b8e3f287070dfa1c0caec80c110120d6c344ce89105917ae74c85650132070c0e38c651c16201c91f8c051d360e6446385888803184482d42b5816e02fc406848b133a24bc49f84010bd64d2420781710d1201ec19b82b507b600442fe811e8d13122c200840f0bd6185c34480110df2105e2cb869a88032674128848b25ae185c200841702ee1b8c54486f7101e1a6c414859700211b8e30b8391072e131426388290dc61d0249fc80d133a24bc4ce891f916a201c42c88c9a2d21ff2414c33106362272407d2d70c2e122c9688397098e41cc32b87408ff71edc74c46e38c2e32d444e90290f6e2202200d2d70c2e10fc2458689059210041058135072e131c08e81c70e811a2619883171139100621f82c91f7e082c3a084c725a102fe20088b5017d11a636086c5251e1fea08fc5f70d3502fe08f80b708d202fc200879310de203440383430fc21a2436086c525ae01ec19b87fb0f6e1f3c3f2888704921b8c1be47fb9d02228439c95b88fdb05dc37e869e8fd7184437c87408d13203405b8469023e100405f88b110b21e4c3f0886f100e21c446486888fc3201c4378915073e1f3c19c87fd1d021ce46764689868622c442c8815102e04041b187fd03d608b46c586230a96202437b873e845b1d5441441ff914618a4313869b0b0e1fec85381ff0459100608f80bf08d202dc406892f0d86267208fc871017e21bc05b880d10ea1004403897906861a2449787e312ca1b0c408881311aa10646ab834310ee10bc08f868b8c1a22a2344c0bf070203044aa92c48b2b22d449744af85c60cac25740bf817e1fac42c458f9b16201a0b1c44311aa2f1c19b8d6111423a042ca873702b7571400840bf8c4a11a41f9886f016e21c443b880d01121e4c40b86ad128603042c7888712fe280448f893f02b6058c0f18e99017d058e438886f08d20fcc31280890f26205c35689430182163c4438a0110ee247c49f815b12fe203c05b880d14e23a640d18dcb0fc21ff453b88090dce1a2c34481630fda44e253bce99118a507c53c47e190ee29dc3f0882c82e705cc0e54a79891e573433586170e7e295c3674a778d5a4b0c8fd8a739a422022538c87110de0fcc31286ad10ee02fe05f87e494d718646c34a018112163c438880f10de22d49618915068610de21b8f70930b1e4c05b808910e221dc406884512f61edc74c8899112e068c19b86170c9a01ec0bf891e92ff250c060895591ea21d22c7c95510121e4c04487cf1286231423480b70b1e345460c8011115a22f63e7833903c632d4972458f8f2602243e7894308d2) (q (ReplayFast.packedGroup 6 0x1f9402a811f017e02dc406892f2bae2354060800f013a052c37c85fd0dfe04940c9414b8c22027404d95d701821d0439d93270272052c16386750812064e3448808801f24bc4598079101a02dc08f892f00aa23540c980bf2bae220400781258c32227444b82ed0fb20cea007c079017e02dc49795d70326220400880c112f6203402a88710fc623543f2811f10ea20b43d28209024a003c30b8dff112e127c14a8287071d003e176841925a601ec186800f03ba06743fe8283050a431a092c80d016e047c03c892f00aa23543f187e5105a1e9405f95d703262204060897b10e210643a78875113a185c969830d0ffa19a4092419380f202fc05b892f2bae03044bd880d00aa23543f187e5023e21c409b820911660cbc12a880d026e20b40c9809911aa106443a880705e2003c969844d125a185c14482b1071e1b541e88d89213e195c404400f8e9e0c343fe800f024b0494404430d900e16241a2905885e320b420c88a11132185c18e92d30b120d148138809256211e2104c7e310ea221c3eb826d25a6116c2c48ee3100d04de30c9343041230d444e831b026d082630c9343065e0c3409bc61911660e5c1c783f1026e552a0c9c7a70f4a221c416832f186901e603c880d016e02fc08f8193125e1edc178809904120e5442c809b0eb24b0c0a4893e85e344848dc9249002218449e1889a80f3064c49787b7023e02fc406877f08a605741c3807905e1114e05f80b708b24de422941bf837e0e5a22cc85f08a703040c984c0872b064c497811f017e22d422f82510bd50e1e3db91212a5e4924548906e85e31edc89091b92a5e492454894590a7e4c02130c011224240020c9c055101a02dc46a811f017e064c312862310121bdc34f94052bf61d0430b92d3109d064e02a880d016e235405f8781023e064c22582f108b20bb42c488b1100e1f8c0cc8887116e30d43e1829b053a0f4402841999dc621d20c9c80d00aa02dc08f88d5034202fc20c88c510ea0e5430b807b25a6116c0c98199033a1624403834504c20e1c443889508a50e1e40383871c220e8c8dc4387868a17da130c807068a21d430c882d118a09841c3839308e217de1e88479a0b21ff2238c399100e221c229cc4d258d0e1e4038781116e09641c38ed711621ff44e487e284c30e5c1c8826104b20fc40088053029e1cb40e54395901a015405b80bf072a227445091210f1e53ac3a081c914f90e5640680b7023e015446a81a1017e0e54197801108a607240e3959a88a71d040dc81bb2b350e5640680b7023e015446a81a1017e575c43888872dea0cec3db87c1111602649a182610fc620b4408881305620e549ad9000872b231438f88770d0a22cc40383e917c2370c0c5828085631d0439d932702960e520d0c09d0c22218444e889705da1f0c19d4055823e02fc05b880d0d4a068430884710d86189402a82eb14760ad202ac0b7017e068423887e510e217dc1b680c10d86047c43a8bc712f60154373880908a6189446292c7105a22cc1638807126a1ff202ac74f0c4a0b3446285d9115217fc45992c7100e0d241a388e108ee11e402a82b10b1a2ff22ffc46f11c117de43887e50e9e02dc23886c3178e0b340d086a5101a1b5481482e305da22c43f188110c4a21dc53390670b12056420a42eb813a026c43087b725aa54bca40889b0a7e0cec1758ce70efd11c61b685ea88a7026c61f81110401068605b81a10e521b54352887110ee203423886f70e023efc38186250bd62f1c166832b113a44843f2874f1162114c3f145eb823e22b2238c0bf016e575c43880b7023e21d40d086d508e2202431186a510ee03042608bc711620b343f1896508a72044229447187021b0c23880c086db02fcaeb80b6834302fc0d0836d0181165686784388a6301e403a86ce8343068445884c190b2047c4aa447191ea21620d0c1a11012188c35280bf016e21c443b892f0fc62594aeb86c3178e204440980c10dce114e2ff80bf125a1a3485441a1823e02fc05b880d034224bcaeb8329178e114c2c995d90e66199c44b889d066a1f5a229d4050d8618943f186a5040229a2194c6c30c4a1a940fe82b5927618f20d0c8b1017e047c1b688ac82bb1edc498411f82ba02dc05f880d023e068446a8859056a1d0400c8611100e37442688399079a250a15ac11f101a02dc0d088d5125e07ac15a85890eb24b0c46a88008343047c0ae80b7017e21c435281a10d862f1c3128337065207ac39b87fd0406114c26783c31a1a201a229c1e322421f943a795d70182122c260858924ae10fe3128f04865302dc0d08bc7066e1b0c31280bf023e21c42698d450916374440385890bd655843f241a18d4a047c0ae80b7017e203449781a10bd61edc74c8dd103c6520c26883cd07861ff44038a7303c61edc0fe811919ca382c67382350efd0686497811f02ba02dc05f880d034220b4194913f087e114c45096550e6e11c2229c339066e014c2498d8d123d10fe3ac87cf00a636343fe843f066e124c961916910b110fe3e78887105a014c6c687fd008a318c06c83b51002162424584d3039a04b2194c8710fca1d3c4048453087e1f3c4438531108a0ca2298c8ed20ca030474484938d821b1403d44538c2e184439b8dd109a60cdc446807b11da1b1474480c0887f1f9440488710e9e228444b8339108a) (ReplayFast.packedGroup 6 0x17d485587408453006c6468c0700ee16a20cfc6c109264ba419b88270306135a09cc29905361f640284043922a25e41e8827107e200fc1db8139033e245c021838113b224544bc83d106720fc4114884504ea0c2ca774275845221141db8139033e245c021838113b224544bc83d106720fc413a87e5061644820e0c1df067222848ee8a750b9a07240e0869c86172384233919884eb010c1c089d9076e067c442878104e908a61db819f110a010c1c089d907a209c448a89790452323c13ac8f3065908a60cf804307020edc4bc85eb07a1067e1db897907a20e6448a83f10bde07ac021838119da09d442c88070c261b049da87eb0e71010e1db813912f20f440cf8229101218ac2c780428453216403192c512c9067e09c891512f20f4402183b7100e0d0c13883f1033e08a42c4830b061a0f441db827107e224544bc83990bde33b43f084070e7252fc4b2430d918a23ea185c3b7008616044034229876e08a20cfc339015e27841c387cf12ca07d209cc97907a200d40cf891512f20f4419c83b7100e09c41f883990272018c42c830d0bee17bc185889d0c2e184e96b893e861719ac67685ef067253bc42d83a30e06123c18586632b9a4ed47d1896711120a6a2fbc3b712f20f4409c85eb80c623ea2c2c5a710050c3619c87c30ab23d6c9928f1908d904e64ec819f07a20edc13883f1122a25e41cc81390ab2221418681a911e62162186c979122a0fc413883d10272323c1868043076e0e644bc891507e209c41e881390ab21f0c493819f0672201c1a18c8f1142477453a84d722423f949da85cd03920704462869d1d3a4b1a2acc7c3067233b48a08e3722420e8c38189d082730edc0cf880702721624001832c897b09d4676432d876e0f444bc8859124e1f943a7811f105a22c4963831b9276493a103c4bd294e12c446a9411268504e649383b70fca1d3c4ec897b07a225e40cf882d122a0ce4021880706860fc41cc820710b2110c96384d7099e483439c8c0d0a361c2432e81390cc9081e4ec891512f20f4419c827107e2231446081eb19da19ac39c848d1c560f6a0cfc91512f20f44138803f07e1020e0ef832c809b0e0402681eb0cea39bc041820722a2067c36787070c26480a041c67503d639bc041819f0635152ea5f8488863719bc02691e70635122615e94790e721a5ca66443b8d721ad421d848912e1131e71384c10ea2145a260ce270f0e1e141268522893319ac1ca44718dfa1a6a19dc5a50da20cea22fd10d0156200c2d285a70b3e1ce4008845ba5ae08521b6c86b06d91026204880288b3592446a8333178d114e40184130813167c03d43959f7e28e217ac17729de190a01fc03f02350bce36188d485e323dc570427180860e544bc891507e20f441388043100e0d0c204845312f224541f883d1052a21641cc82710672278c0f58ced2c8e0bd486e82f10a960bcc23187390c7a115635687ea85e70fc41cc8979122a0f444038339052a591c42c8441127d0bc619c964721ba0bd467681eb05e620b414a880d20e61cfc3a2884125ae0724447899f09620bc43f28747249d114e1cc891507e209c41e8897906720bcc49d429586720a52204c33908120a5447d4409870202bc4b2803503e90bce02687d91a260bcc15143f1808644d4471880687a3526c3c940b3816639d21dbc39500850e7e41f81e508821342138c04304e20e561d090e884e31e4c419885912f22454138880700860e7c41f87fd03ca29d439c893e865b043c18dc66f1d250bd619982f52c9109c6138949b0f2609c6021891512f20e6419c87cf106620d4138831b065a201c442839f1c6e1ff2196c91512f20ce40218399226a0e8471b8ae08637276438f88c084e30e64874886507424ce444f861104e1010e4bc8915073221bc89a804316060ce43e7832d161227841c38833106a4ce424c8011063638dc57d438786724504740871286db1694401432d86da0cb4437436d9162010a19dc49302eb1694099c6f90d35010e437949b008621bc89a891512f20e6419c964702662c244f08091099e1264008886514260e04b23898713f222742e686a0827f167c34d413390de44d41cc804312f2245419c964711ee2bea021c86f15aa44d448a897900862c0c3e18aff02662bec09f81eb02ea276413a832d91e22c1a13ac9f508ae110c4fc94250c2e529c9a1949d0c0d05d689a897903d60cb4a7b875b0c2205d43a0413395fe04cc378886f12f21c7c47b8b09006a287c3b98d88808721bca4d89e302661bc443787af226a25e448a839906720cec15884550c02344c0218274867724544bc833910de2b5489a8b0706362bec09f81eb1b821ce419d431b960e23f443742f18132027452642758a061562103c155272e1cfa099c86f05e22bec10388f713b100fe13a87d906720c6c0998861007d0cee0018af0861b077c890420790de44d448a804d12f20e6418683390fb209d44f08cc105463bec7208a6d040e450499c883323410c36a4d886e85e321bc5819135122a25e42c28cff11be257c13a42b186723e2414ac83913f227d4048428782e202ea142c357076e0c3a104cb0704a22c7a0eec7390821003e007879283271b9c2ff414b8d861a6a05fc6a522461b0a05bd229098d003e08f800f11620db4456407981d21a7a02ac8e917d62194499400f80f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28c09781ed1012303423941ed825e45e2051c0a712ca21bc4598807068607b44048c0d014507b64598807068625948bc40a792d6029c45981ed0ad622c42dd8b0917222bbc2ae8b868b7725ac05381ed0ad622cc47c8b2b15e62cb42ae8ad8872b199c41195c914560e520f6c96b03da22cc41180a710ae099c7ae8805116200bc6a987a10f86270c3cf851b0b762e1c5698b371dc62bba2ddc02f008623e45958ad916462af4281821d2a56425c6e191931ec63d5493985bb0e2110fe3128a08878f22cc47c8b0b087e2b620f6c3c7014e25ac23981ed16122e645908625248a3d620f6c8b108e622cc28981ed15fa3a7458041ed915623e40f6481596562c2c56c8625248511ce45986c30dee183c34f880109de11cc32e48019bfe25b21e3c0a712d622cc1e38b0917322bbc1a188010ad635f45c84801878e2e644588b870e9222cc5778b09014e160405143c792d622cc45880a7078e4fa42b590e911f21604579479da4de2b8a2b5c6c30dee183c34f95f914ca1c3c239c6650cd632421e3c8b31162029c05188ab21d223e440042e78f8247ea0f6cb2b0ffe2b62074c79d15ea2bf45808ad50a061d243d786250c821dac1ae8c0c814725ac36186f70f2a1a7c193817101d2028c30b873b0e8219ac0f640a7916225ac2b588b300861f9c46283c71c5e144c0538a03166e2e1c7478b5d16122c84577841b14464f7c2248d5707da3b8c569894f17221d1c36996150df5029e2b588b3078e144c717804311f2508c4eb8b2b164a2bcc56c80a72c362052053c96b1046215c40282a505ce188c45480a71ee60ffc93f842100650b9e4118857100a1b0c1b6858511aa354c17387c1192e38ca1e3c96b0ad622cc0218267106a43a441c8a03166e2e1c7478b5d16122e44511874706864af40538d57186611cc1e388ca907323e45958af30aba2cb23f4c8230d8623543f4802e906b208c36185cd2cfd20ce57a8e8915ed099e42b8823221a104c5e388d525a6185c94087c304cd15ae458856a90531aac388481591f2508c592926515e520065958af30fff189436f47e18e761d04afe869e8f2b1b0c3f6456b91661e542b547df96122e6436f8aee8f2b23e43ca88aa8ad72e1c5ae8b09173215ac577479596562c94579856b15b11e3e958849d0cd11dce43a83b1112a1ff44d988868e5b08144d98ee68e1f1bdc32e427d8e1e1cb413e473799123e9c396c86d1f7d09f6387827d19111c3e29d90010e1d1ca633387a10e3614ec9e9451d9012188c28e45bf8b7e17046b147238df20042389c53b17ae1c3e7df90308e0f49345c946f18e961c42376c71106c91b9636a90168db322a4365d66718211a3638882811abd052e361814b0d1a1bf437c931d0812004422681711c3d1a8631290b28d1b21b4435868d0d2f1bf4008414b8d861a3498e814a8d1b21b44358657802205dc34f46138c4a3bc2204c9e90811052e361814b0b3e169c969807b00f205c4a03460f8dee052a28ed16d0ff913a627a858d0a3a13a2263d4d1018e4292015c02b1656240c5b7438598da17dc51a89330c1e0e12045c4db011626a426340cf868e033a197cc5110be17dc3e18c9f19c63ab419796b28bf718ac58d9243172517de6368c510ffe544a2f5cce910d2094c3ef87948b9b167c17a80ba8b6f095414e43bd95b62b747448ae487672b04aea907a840b01041de820485730ecc02040a380f64b4c15c80a3081e1bdc38785ab0d350fe61a983f917fa16342c5890e8a4314843728e468b472e0458d8b9316062d5c1a583d48b432d2c3d78b868b1f1e8c5c340a38572315c0518016856f53bc5ea92a30b460adc00844078dae1b645ae43f1947a1c8a099c5a102650f4659b83bb15a50c86190823d047e4b442db84c51ed10ede089907a826b097c09a4329abae2e62186c1470c81064e3f3800f061a1f9445887e303261f0c3e0888705c706f441641938fce22c44b283b705c6162418687e50d8618945e3883b0d4a003c43b819307a2221c19483351012226437388450c6d064e45883b705c6162418687e5178e20ec36188a1112e0cdc42288750652064c40443d18c3209d21dbc8b105c61b0c312812f0fce259445442e3861a1b0c31287e7116222cc4b2880705c60cb66c5886e85c72f1c41d88b10d964b4c3f286c30c4a1a9417182b4858f0b1c4968fde85c71f0430c8a3b11420b8c0a4430d978e20ec196861912de221c45887e30fce003c186438f916237dc3f141818fca06041964387868a1622196c8b1105a1f8c3d287e7001e1d3c17bc93b0ecd06063f281810fce003c17b88330fc6007c443830d916635c440342f7803e221caa488b1100e35c43f141818fca060400f804f0c32211c46b87e7001e1b0c5e3942524b60cdc41d95d9114222c43d087e3061a1cd41968881062e366417b432d8fc61f9c00785fb0afa13cc755430d8c32134c2339343002238ac33382c5a4aa20220c0c74f030220b4196803683031d3c18689f5011e221c0f5832d11aa0b1441988930c221f8c7d78180865b07ac361925f0c4a0f341ec858f10dd0b163a082c50e890c360f588390d9641ccaa4899d0cd6201c2c4830ba8a62022162c6d50cd63624404429b8b4a1a6a14cc0f923190476245825f071e0e5c1e6811c84eb003c438882d037a1f8a138c611191a301c16292670882) (ReplayFast.packedGroup 6 0x11bc1a28472804f0104060887112d6064c0078875004e162405487e512f6040c2ff86d50dce2024afc838f1059040e43887e50e9e25ec00788b3100e040c3bb860e82070d1418187e481530104013858910e202a408180410c4a231492192c6820701043f840a980821624060896b10e2064c4598801008225ac45887e31166201c05182050332221a013c041018225ac4388193001e028c46288b1258e259401387e512f602a40818137105a05263d28cfa8207189445988071162259446292c710e2064c0078809241e20b430c814911aa4b4c08185cf0fe9052645988071162259446292c713f223440bf800f1012483c416862510e221dc6be9097020635c4a7691db069213cc27e87cb110e0a9415385630fb2052427289af0a3902a63f288c5258e22c422580a70b361e5441688d50c2e11c490788090dee1e3c9938740804f01044b588b3100e22c44b288c5258e03044388193001e028c0b080a9004e221c46a8895043a1064969826d0f42428a0b0c78103fa20b416387fd139233ec44388b70f420584112892c820722a4b33876c804f234445888b3100e259446292c710e2064c00788750152221c44a821d037a1da43b6882d0f42009c30c8f9101b2269c00887fd1cbe5a72020c103008225ac4588b87144622cc57789d3166e280c41187e7014623141808b210226106c7b98ee323220fb45698bcd13662e445ae82d90b7e1bea180c96b020622cc02089d311622e1c5118aef166e280c41187e7118a0fcc13388351722189430985df0e8e0b6437d82cd07da10ac10f8bc718221dac46a8b4b09e613f431d92d30c32033c2eb89410b0e44b216cc7470ed21d9c369881f06020d24352913d06c509be5e388d3057a157a020c96b0146040c45888b304de0b6447c89d716562cb45858ad900821e8c3a383451ea25a1c782821f043a3dcc31286230c1a10bc55e86c3164a58544d986f72bf256921b4d0970c2616ea16cc8b11166208c3f388c5106a572431288f913ae2cac5968ad900821e8c3a390971152184c2ef85bb06922354369841925a61bec16c82dd0c2e30443b58369164613f406c81250a022a7c0c2885b072a19d43ea8abc84df25ac0518103116222cc3f388c504ce477c11d8ee70f421f0401788f913ae2cac56c8abd16463dcc10e8f5513923df47c5957900be1bea081c8b10205074e312804503a61ba4525863d231216e413746e989fe13d4137c595085d0756379874f0c4a14942748d892b5a1ba41f3410383aa2e645c38103172209bc459879a8faf28943d18d2f0c4a1d243eb876b0c8218f40c5874900e615e467747d789fa1f2c28b86590d5e2154833479b96421e8c3a48a0313a6044c57788a92d0e1c8e69788791ee61834217426f83aa2e1c0818b910f462e643a488b313a62bbc69788790e46189461685df2d0e0d243e5826e8e4725ac4598aef13a62e1c59b8a0301461c7c462844b169605ec60882170d260a046ab80db1975040e0ea8b87166e028c4b58bcd15a6040c5908ee32735040e4b580a303aa2f3456989bb170e2e6408188b315de13be10e86250e923c4c1a3834910f21dac2ef87ca83ab22c40ea43c79ac61a9477588d483ab07549f484ef0e460f1a240c8470dce0fe645490bd11c2120424183f88e4713bc0ea93e907e622cc47c89d7165e2cac5968ad90082127642387a30c4a22a4b4388790bbe1c8c1a48d470af224a48538bfc826f199c2c986191456004424e879b0e8a04dc4fc88d11c2d1e6e5e388d322ad1e4630d8e488e47177c30986cb90f210ba2efc6250d5e58da2ddc6a5178e02fc31e82cd09fa1c422dbc80d13f21da43b3817f0c4113be0ea93e9014625ac45986c309de1bdc307869f2bf250142c38a6500a257ec33287eb0e82046400886170b56006c2cd884f11aa20348d0888f112616dc9ae88f923c22cba2cdc6c3014e59fa277c8b303aa4fa427788f915b22c2ca298b2489df25ac0ea80a3089623e45978b2b165a2c9459188470f46368a238c7d704d9112e36180a711aa4b4c30b87950fc21be409b801084c3494c58c41d592d6028c13081d5116623e440a8b2e84c3075445986c31002112c37b860f280a1a7c27795fb0cca1fac08c82608897075445988f918e5081636187c304b246e43cd912109de11c20eac8b30206189447c8b2f16562b643a481d503fa2c8c28187af0d9630320eac74911662b644eb8625164a02a455e87b1043a3c4c1a3834910f21dac417883c815346e4054849f224102a63e191b904b23454890879b072e4d6405494eb1c0a42a45e3895083430e641028ee718d6043412e41618f8609648d18930820722cc3618795224246e405388d508964b4c0d093bd0c2e09b4a9a826103aa1e44a2088e50b36175a053c7950d8627e446881711c3e1c8c34f40a392d6029c0608925014622c443788b3100e0d0c02188230fce21d423987e51072162420d892b110e1fa46f9806b0202177c126890107fe16ec6df8161020641844ad893c8fd3162443788b3100e0d0c41183ff0fd20a9437e8d4c90731f8c3a388b3100e0d0c60688348b771b9c74488e1105a211430c87d9112d11ce4598807104621d442b8267100a16241528c58814722c405389650146029c4b5886f1166201c1a18473101230342b54473814e21bc45996c1100d028e053896512d6)) (q (ReplayFast.packedGroup 6 0x63452f40499e262e02020c0490082065c06488b3170250545748b8b0e8e3c1458d41b38d8605d2064c0130886122c51480c9225e388c1e683cb0586099465f419791662e04581941502972fe45744049832e22cc5c09415014501065cf80491166004c02081b302960e645ab8ae90dce0a1412c8e0f092a405c118414b809206cc459814b170106ce0208049116606cc5c0862516ae2ba41b489f70026184c2ef918d01da4d2c566821d2af206dc58d8f051eaa194421741b780264d2c221848b1cb22354a85833d1c7a27a20d9cb810082189402488b30147004c5748b93058e1a9478981b7079a21f2020c0491166010405181b31701028e361801300be028c14290e88367012402088b30297004c1cc80c90e0d01065c0804911660102051c3cb04b24d2c7078a4904623744702829a80831b0c00989f7282a2d5c57482c71726052c02f8b1b271e0d14051968711523dcc3a58041168a290c566821d1eaa0d94abc883d0f961c442e08f628083052c58d8f73068a140c6b1813d0c8201040d942c780261d2478981b7068a0f2c58d8975159a110c10e8ff111a906664a58b450a061b62024c0490d862f1c3668013284a1a944598b03059a06644f48b810086004c5ab8ae91a423e04557845912ea357c6b180db2d0e1f2a0cccb8115d21ffc5c9405f858e004a024c05f1166010c0098b9f17022c0ca0a8b5715d20d0c7898b9305f601244ba8085061206648f681c72d390c260098443091e2354208816913d101263738013068627dc2a68049005e22a422185df0c261d2c93f82ab11aa00cc20e880d043e1d843b742fb80262e040a58b1b009225d404282c78dfa049434f934702d627a2024c9f70a9a12cc7828f1f2ade03b407e8aaf0c0647b448d8961159a012410e8f5505f5017e5cf81971166017a155c0fd2319099e45283431ebe1d9a02fc043129627dc5c08b03282a2d5c5748b450686140c7f18d630c8204f40c580d300be06cc373927f0b02180c2728485061223820d9c9f70e3e23140a582811636087c210836081e70114527812903b603cc2834199973e2c0c58d8b57155e11fc5f140139162004a01dc5c50b51008e312863f0c7a3e0401d84f9004500ee3128f810c7e145c2bc8941225900ae0cc8f811215009e97b8b8a802700ac01381b3015e21c401d87e5002622cc874838104c2268415583871af909863f2886f068635f20d9c02b0f2500ee013801300561f8c3c98c6d10be56ac1c0888500ae3184416402b802600ac009803b036624e401388b321d20e042ef8c270c4a02bc4d083e317ea0aac36a88a9068a59d41a49677162e1a9c02b8a63083900ee009802b004e06cc459801300de43a41c08939015e268442f80711b6e0e141678c270bbe099c59782cf04c2099c01d41b39166004c01382c70702189405790e9070201bc5988b810716229430983ed212e1d2c38881b306c90b1e013838111ae22cc8748013065e0b1c31293e911520d9c0758512858f3a3c9f482c6865f009c1c0838f0c4a22cc00990e906ce31b442f8c5101d60cbcb1f95ab0a260fac53683cf00a622a4a5186550cb6403c9f986a72c9d0d9e312958f115232045c0862511521d343a58b750c260fb43888366871f004c013838f0bee24e21c7c027116643a4009806f071e229449c8c6d18a2119ca3284a50aca3e44acc87c30cf608fc9c183eb00a6048480789bd06fa57da1c7c02711ae3a3c45990e9058f362c579890315f5004e01388b321d2004ca4285672c3e0d1416393e9181a0e02009c0131166009c1c0838f015e0e5428983a39bc630321cad6c70c0a53dcb569638871f004c459802707024fa41c783918a2630321c7c027071e004c9f488b321d20e04075862507150e3e00993e91166009c87488d71d1e0e3c29c953e871f4fa41c5d58f1151004e01395b50716587c45985130a3251dc87483810c4a0e3c380965b00264df41d184ab19121fbc33588a91902106c4d88aae871f009c1c086252b6a0e2c45985130a3251dc1c7885f18a256ac36a8a6d11523dec60b94a2871f168c1c0435d8e0a53dc499930e8607397c083430196e62bec5b88a09162506e63a781b885b3035c52342c797d614644398932804f009c48942a78df610bc3288768851317a44cc428390460bd414186c70b990a0e7e492d30822105424f82bd002201ec2d286c9050d09be092869f0d9201ea136c4150d921b1cb0941998c4a0662133c13710f21d24b43860d11520d243e5864106ba4f3a112c6290c4e10bc039897d0c1a304400342058a4e186c28b82ad1096262c67e41b9940e22a209fc749102604fa0ccc63f12b2419a09fc21b0ed104de69786ca824b1b1c09f4103a63a1024364844d02e21a7c70f83f481f703ec25b40a9843e1c42051c7a1194e25d2020c0d300bd009e4b580a3008221d40608027116222cc3f188070152040c2c48345083604947718887136611e2092c8b3100e16243f287470615040e4b580410182009c05488b11046028cae48125020623549698617026e3efca0284710e824c9c45c94eb03720a241c88283114104964b58027104609ba081c8091046572441a80a90fca22cc403887511aa106496986170d12049442294ef0346040c33a85e082071ff482c88090dce21dc1a4834711c211dc3c840a99166201c43a82670b12) (ReplayFast.packedGroup 6 0xce40e080e90ad50986577817b0d422ad20e0c01310460ce41e58a49036653bc63c80108367078c24a84d481d3004c41180b501d253bc44e88030c2e18442d48a65268e15dc399866081d3026c0cb8390816b010c45188a52c2206cc06c8363017e44f2052c0a501021f0c009833901d20f7429d8cb713ea0704890889f17ae02d20e0cccb1ede25ca0d4c80710ce2212010c0d91a1a1ad435c8641284e087c310802101e204a2074c0a504c2004c04083390f860a7c113857301d20a5415881a9191e3f94289912103820e3c5778b8717321ffc584438f871e0e5647b8b6e871f18941b4cf1306cf23dc5b940e980260ce43e1829f044e1a0c1b3822701d10d9e1b38b6f15523d2c57143678c4a0d9c1b48ae107a62b6a1b4c58115f63d2c54d42618026020419c87c3053e010c05282270ae61f8c40380c11276047c4b2886f06d20a540d4858908fe09821b4c0130102089c19c87c3053e221434187fd1e9603a63e18d15250e0fd42a0897319220a42052c0130ae602940748b86835b1f0c0d68ede814b0204009801f06d2029419c87c3053e1c7c1138573118a03a45018aef169605ec5cc8b09156a1ebc06c8d2f10f219047bc81010c4a03221b4c013052a0f842ac40e9814a004c04083390f86007c14f8043044e09ac68a8c191f7e00440f1849902d603a457e8aa915c603641c58369005d0e2e0098443070f1ce42694369817e181c25f867d0f2d06b6a13823f035905ae00981e30d861a7c303816b13f103a6312836706d203a456d8d8b15e903a631287af0a0603a46e58d2f184e18f42c086af0f190da6580858115cd0d9e3a4830d9686140c18640a58026020419c87c3003e029414fc3cb2132014467940a58086029443742618f863b7c11f876d035b083c0d640a5802615cc0608081044e21c40c987c30672345460c8fbf0022078c3a086070c2e12fc46892e50f2e02942c4823f08ce3b7a113c01310ae208c64741998026201c1c0857306d245ac13088708143004c1e58443091628a48a380a1225e386ca8482c881031e4c459804191620204020822706ce15a40cc83808103020411387dd002601041b38ca3092e239c2fe884521d20e0446b929f2a4e47347478a5b009e19fc189836f23d6146c14f8a1c86df2dbc85b8aa886272dc485b8aaa844f004c02083671946125c47385fd21d20e0433c90110ae64714008822703860c4c5c085fb16ad0d9e02090e901020a14009838106ce19e41b48b8116062b345c98b8b068609241b783d516ad0dbe9b08c8286cf0104874808112ea0e041c3838b0082004c1b383c10a262e04a8b836e87170104874808112ea0e041c2838797022b342778b92870b004c2b89011070221a4ad5880b2b320042040c013008202041c287db2a6d0e1600983cb0ced0206020838121d22c0c1a1808107450dbe020801311ae0d9c4c14081808243a458183431702004c1c0857301022d5c1ea8b9286d331540094367a37a452c67195508103004c2b88573202219e44348081078256ac3e480110bf217ac692433d87724172197cdd1016d0c9e24485a50da10c266e89048835f004c245912e81070444184808319ae06ba184c66f17610bee1dc8aac858f03345184041808223aa03ac013088601d214dc5a70d4501d616382fb2b9e0a6c1fa8e5f2a2201d498e840885370a6c32b43038cba197c5328c910d4509be57e8ad515362bd406c90f080eb004c221807502e20a1c13785a506050bee163801313d20aec18482870b4a0042163c0130d921b1c4f4807b057a152a13ece8d0e7108c6301876683ff004c5248fbe836f57ac18741b395562aa454c8e5b1535065e00987391cb244bc5e3819683332e4c5c58b1b15d21894ab0414f8dce46348c288e082970694305904e808322c40204093868a1b9c782931b0bbe3d5408487570c3e117432c858b0fe61754202404987421b9c23f83431b964c6c2ef810911c249fc15585e5109a10844184041973e2e0404980410092052c00985ad029e22cc5748b8b155e06dc3a380d9017e0664312952b00be06cc10e801114922b320ccc01311662ba42d68aaf01b202fc7828199163628ac245912f032f0c24235414b9166065c312814b1605065e00986c30c1e1bdc0d9869f0b3e169c82b818d9922402a049cb810082012400988b3012616b42aa827d1349024e049814f8e52252a049c18d0c4a2c0c00988b315d20d0c02196870c2616ec0498ddf06fa03b411f8737168a140c32080cd01b22abc0f5866b2556053a049cb030026119c23f8b1b0886103c184841111aa388c16189e91f7e0c9c049418d80261b0c30786f70366167c818861d13ea0dba024c049173d028e8cf83b9032e2ad2024cb810092010400989f71726063438d8ddd11662ba40db80a3114e189431396870d861bdc69788790c1a4fac38881371fee07fa0dbc3b9050a2abc0cbc1eb274a19a20c6cb9313ee1c7c46288b315d2028c31286f7280a40c4557894b168a036469788791ef20324925404980922e7a064c18d050101260648ddd27d21c6c02089f717022c0c5c988b300862ba41a18f51009244e4b43821f0c4a189c697850127d61c4421786c30dee07fc2118a5e819301044fb8b8116062e4c459804315d20d0c02486250c4e1bdc818894b168a140cb438d2f10f218343498711026e))) (q (q (ReplayFast.packedGroup 6 0x17c2c080a5016901a6040822700d100a60238013010222cc113882300420054014801f259e154c02f8833024a04de0cb899d0c22216c92d41258c4a010c289802f11522774484824d0dce1eb202fc01310461b0c1798a1900be115ca7784088053020411388b3008e00840148021002a03a403a8081005e011c00988b30a2600541138823067204943ec8cb7007e27d446a86a50a5a11fcb0b412591521d1c9ea93fa81d323dc74f40478026020400a80bf01d20244023801f023604dc0928b16826f03a40408091002a004c023811b0c4a4fa405f83cb026e2c3c7829256826f03a40408091002a004c023801f023602fc7448b0d024b22cc1de83450561046e0098339079606cc00f80150d86292400886110df22442023c08101220084023806991ee2dc2023c081004203a404888d700d2011a048d3450025011e01080e90102011c0748081017e008400a88b30f020242023c78127d2005405f88d7116600bc08d812516722d3c56e89df16a259dc8d488a9042e011c30a891a824b1e0496793e911ee54f208dc01314920f2c19c87d9196e59544fa829518be135c6e88e1b1d06040666486a281d3020400983cb06720324a77849512d21352064c1c11046004c19c889d02363f9486a40bf80260f2c221848b18bd024604888f7169d02469f4862b06ce02445718f051629024631588f713ce1204589402180260204031896501220082052c1eb097a023a050d0c90ff9008600a88b300410246040801300c625943f183cb01221e643f2409180260f2c00a88090c46020403188710672211c907882d0fb232dc4fa8c5f091614f4454402190de0084403408385ee1f8a010d6c11011005645988b1017e029404081ff00260ce4010829501224fa4041801516f603045c38b4b02f64b3c050811119ae015c06440a197322bbc5018b09068621e46088d2f042e1a4c35c868b026d005605f80130102008414a808301d202940488339002a04448b38cd7014203261fa86651d364ac45ff80110bda227200ad2cf00260054462802911ee154c0218b6f15c22dc45b98b3d177a2bec65788791a5e5a1c1a1851f0e221a4c064836281d3029404880210026020414a81490107020c01f4091804202fc052808103fe066404880e916f62e1c02b8b4a81d3020405280bf0042024400980e900c502460cc801307c20a540ff833900ea0a7c1fa812513ea261c04884d718be05f40ef8207056e53bc0888997113903a60149167014323dc5b78b712cea3b42014c8f716de2b845b8855d15f5008605f80a5010207fc00984b3118a03a40cc93e904ce20344fc817f00422e645bd80c114062bbc5c38ab517220ee406c87a3103e087c95a887906c618d4782843a804302040ff80a5017e03a40cc826713f205fc41d801306721f6465b89f50a9a02840be8101005200841ca89f902fe20349f488f715c22dc493c87a30c521b4a010d3e90fc600843fe40298796292426b83f51c361a7a010c807110a21dc135804310de008401481a88203004c0b882bb0d2900a61a180d902020d9401482db0ec618344f2842e84cf004c19c87d9196e27d408d965511aa576418e89b6835309ac4428871004218a43f2801310ee06a42c485b7095106a63138629068611fc1be837f01ea0dcc370959c8143020407481990fb215340d480a527d202fc04081ff0c4a099c05088f724f1099e312826b0086093c3ce826716de3d2c55442678f462dc457f80211555093e31293e9002622a44e6851309520bc410fc3490b6d06a605f81a88333004c19c87d9196e27d4411811b1f1253bc6658f6f199903a6052808103fe004c07480c115de2e1c0bd8ab517224b3c8598dcf077203643a386290d4a099a074c0bf0d0602940408013033203a40a4821f00260f2c050824f07ea197c32e8a650d361a8c36491f0843f02fc17880bf072a0294967855327d202fc021801306060fd415d8513005e22a4b438f511ee618a4306821f0c4204dc217876716e6051c35a910281d3066405f80a50102004c0748149a7d21f8c416811f02921f920ccc0bf0d0602940408199053e0fd432f865d0606046453294ef21a90a7e411801310ba54947f294f0833302040098063017e03a6178862506de23dc59e8bf31f1d02fe04080bf002607ac14a83e10cd6497c8399346817f0204009801f014a07fc07480bf27d206645778b8702f62ad4967826121660ee406c86c30c52099e2db835511a907fe01a80128333066406040bf81d20204009801f014a0ce405f83cb03fe06cc13386c30c1e1a7c532866514920bec8f884010021099e05f81ff014a0204074801306720f2c0d982b11492099c00884c30c22496c10188b90e81099e00983cb05f6007c0c092cf097e0a7c13389d5068a0d4c1a88ae313962b6c5728df71022204c3128d230a3e140421786af17c10bee009844304710a7e31280130796007c0c092cf27d2154c14f8b7d16fe2b8c6a38f05047e4b4458a429f83021894009801f06720c3414f86130c4a004cb438f050b7612744ce8b1685631894a56429f95b62b946088d4704df083c11f813884cf0bec57340bf814a0204009801f01d2060496793e90ad6189405f88a9101a2734133826e817f004c31288a9139a144c4ce86a5017e18f428189a28303004c0c0887081d30204009801f014a) (ReplayFast.packedGroup 6 0x11c00f86250082005c0218015080e02445c38b5d14062c2457789bb007e0d0c35388231ac611246af80291baa140c88e8fd107e61072048c8f7008f007c0208017008600545b789e7158a2d3c57d8ae10f62087427783431ea22dccb43874b214202bc411927f08322dec01488d50dce0fcc352802a803f011c00f804103fe005404889bb007e1a9c3128f5d02f618f2023c017008601040ff801f008e1f9c00a92cb118a154c0488b8716122bbc5698b910686177c3098d71257a1bea048c8f7003d011e00a92cb11ee00fe5c38b9915de13bc569401f808207fc0098017002a2dbc5628ae1003e2dc40108b731046029442b910d088602ac321826304fa1042010c7b109dd007e3128ae11f96005e45988b10026020400a8021007e268404880470886122c51481af22ce007c70d89b92b8a134c19b82c91c5a4d3ca1b801714ae26744068891183202f41788aee817b02f447b8d76817b2dbc5628d7116e1011e0488081007e26840108015005e43a40238285068a2e1c5cc8ad313761d244d64091807e020400a801310460244221848b145206bc4ce8e2301ce0b0c0ca90d502da53bc132934e814b02945c38b7b15a626ec59081130d4e189484b875d03ae177c7c08f550f95029647b80471625024604087e7007e26840108015118a00bc8748285008e2e1c5018b7b00eb2b4c4dd821d2a563bccb2f8f552af20a9a023c345050a23dc5b78ac50f620874a95909711520d947aa8f732af21d2c3e591430e2100fe0098081007e011c221848b145206bc17d83cd1512386c1cb95c509a6082c19b82c8808f011c01f80210026020400a8075092e4da48a990e914ba31b4312884510ca068c9f492cb14b60dbc189855b115259dcaea83490eea36b461983e680eb01d447b8b8716ba2e6408983d480eb2dbc5b98b4f2cea0f52023c03f004202041c0801f005e43a41a2804711ee2e1c5cc8e8f1e25011e5b78b731d3e3c4a01fc0210026020400a80af104600fc0148443091628a40d7899d1c46039c0ca90d502da53bc4f881be8053189400a8029170e2d745018b7b15de467c56989bb1642044c36b821d0d4e0f1c6af850301b6034c7a8875d103e1382014c8f7162600a4570403f8102208c05787e7004200544628283005e43a41428029170e2d745018b7b1d1e2b4c4dd821d078e1414b2f8f552af21bec3e5874d0ed100a61a28015050a23dc5b78ac5169e3a7c10e83c709be141484b8f550dd90086009808100c6201c3f1896501022214014803f0026018c08f8015110e29bc010403f8052004c4428809007e162451481590d4e319a01fc029101218ac78240298102004c031811f002a221c00f858906160084014882d13921ff40888e9b079a3ca41c98dd10e124c62014cf910f8214ec14b82af1ab21c343bc8290804335c43f2401f8026110c2458a2905f605c40bb83cd13f207bc4ce84d3066e05f200ac8b1010200540098021005200fc459801f16ba2bdc56e899f0cf20d0c604401f807e020400980290042011c315801f00ea1c74034c6790a2652b200fc013003e267c0528260808f02040148021002a0e040f8805f014e2bbc7478068807f020401480212bae070408d88b3002a2d74315808101222e445cc80bf022630b2014c0210102005401488b3007e2d7457b8add070202bc7bd8580807f02040108029008e00fc3158013002a02f438e8513295a15c463685992a2502f601480810042011c01f80758c561f7c5c3403f8026005445980af129e208c5778b7b17221a9c203948d1b1200fc5a54047805200840098081067200541c088b303e203045018b7b1612010c5778e8f008e2e6403482bb024a01d40828b9080eb1b6c3d1950480d32e643a48f051641011e1c0808111662bbc5bd8a030182253c03a827f16421b6c126847b1dbd00a6010801301020ce400a83cb00d22d7401080150102004c19c83cb00d20244014862b008e4fa44598081017e0eda034c01307c6125c71f8a5c808f004c19c88b3015e03245778b7b29de1a9c24a9199299100a60408091017e008400a8381116607c413f8b2115de1d1ca7d40218102005400988d70042011c0148069003e02944598043017a0fcc34080a701d218949f483bd02ae277c5a88b55093a2d4a074c01306721f0c68a8163024a233c31c40a78026110c05382f2817b011c04080690026007c46b80a51166010c00a80290042144c07489df16a22bdc5aa8b0f1ef62b7459c8aa30f5e22a44838f1f090e189405e8d2f2d0e189c36e40e981d21b9c3158029010201a446b8047014a144c45481490e9235a20a4cb011ad62ab2074c0290102235c0238069014a004c00f8339002a22cc36185130d02522c3e18d150c72004405ac6fd02d50296052801280d3020402388b300d200a401080130672005405a82bb01d22d4c092810590c23e4408241258026110c1c587391cc20042074c0210052188c47b8b6f16e61d240238afb1166362c57040b581d20e54289836880d301a4014878127d2008400a804711ae020431288a9139a1e8c47b824f0fb20fc2034c0290f024fa40108015008e235c04088b300d204943ec80b4824b004c2218339095227e4467828702e233240ee40b58f02235c47b83f080d3144c07488a88053011c01088d7002602044598823044e00a457f8ae500d2)) (q (ReplayFast.packedGroup 6 0x2aa428b866b09c639245a84033802a0a140198aee8083008400b8069008200ba01fc013178e0cdca1288230306134c01f880f092a1ccca77820280d3004c41181368083005c009806321d2017c1a280a4807f004c40787430c223742014c823002623549a3861720e61cec0f18bcb099240a400840218042201c3f189650052005c05a83810182060489080a70b1200544438871001e3c1431188091f520b8a014c8070c4a00fc01480c0807f005caeb832c805321c43128013002e06040c98f050b1226741968013088627e40f495c5097e003c2458a29035e058426181c3023a3952010c017002a0084053802f016a01a40148ac715960c3c4e3803f156d00a600b80210702005401481f121d2280c5cc8285220a010440682f280d31e849659567059d00fe3a496870e463c12014c017004200cc05a86c3002600a44f58ae316fe0104179803f097e27e457e81e926a61fac5be80110662134c5268a6d111e1e7c82d87450a36195436a900d16a1010600b80a7005e1c7c00988c5083227d42d883451eaa3dcc1b0836304220a0438885c31f0d00fe361801305e612fc4fc81e90fd6374426984c306621a5a019c01500260e64142925680531ec400b80a7005e00a457396871ee608747aa8dbf2af210643e5904705e500a63a487b1002e029c01790e9068a26b2010c017002a004c014803300422b4c38e86790c4a5754a5640338052005c0098b870c4a1c74aeb8068804300a48748017002600cc1a180211732189433c94ac8067005c0198329160100a600a803f00522b1c56587ff156d00a601f83770086004c00b8015008227ac5718b7f139a18940148b15088602f40f595c501562d4437394ad01220b3c59f808d981a1d543ab85df021249fc1558fe30bca158c01284e506c2091404640bd802e004c2218377139a00541f78aa926ee52b4023861110c2080c36a86ff21922d42023c7390022078c268402993d6005c9a98b7d008e024459f8c0d0eae1d5423f80290bbe3d5427f8c9513ba3c7c230842f048a03ec28b40918cea0242023c9eb0026005c38f84b300022aa2020c03f06ee010c00984b3118a1ec4023812300820fcc874821d0686189436f89f31ea2184c2ef957906c219440c4842f05ae3df40c240ab802607ac33584991f7e18447158202808300fc1bb80430a2601045738b19014b087431287b12d0e3c143098f550de20d92048c01303d600dc30c87c102862f1c25f8fce808f0ddc0098017002a0fbc023802124ad011e5738a51155901060108d9515ad00fe00b8015002600fc0f58041158e2b2c55c8ab70e920f3492f803700a60b3c6c68c0d07660d242db899c8083005c009803f03d6005402089eb15c62dfc57e83cd0c4a497c01b80531b1a2d4404982fb1629010600b8013007e1ec40208443008e02442778b0081230f3411c404780262b541e6925680831ec400b8013007e07ac00a804115ce2c0458c8285043a0f341a2925f006e014c5a18d8d0a0630347bd83c7101a366a020c03f002e1ec427787490f62004c0f5801515aa2b5c1e686251a5e497c789803706a6014c56d8d8d0a063d1456e863d09d21abc039403f802e0054009803f158e2b2c55c8ab70e92189445495d5091628a400a8a97009e0104188403f802a06dc00b803f008e2dfc5738b1923a22ab2023c047002e00fc00a81b70e3e004c259803313d62b8c58a8001868a03643128d0d0d5e1aac79886411eaa0d943058025128e030c00080ef03b6139a03ac7490dce46bc32683f8807f00540278013007e2dfc5738b01155a18942458a2900820c3201fc03f008f2a640108aa8807f00fc56a802115f900fe00a804f0026122c514803315c6189401f80418c32036400984431a1a1a944ce84bf13f2190426181e902d213ccae284d3002222442fc857e807f004c2458443167e3434352899d097e27e426181e92b8a134c7df832080670084874401f869609246d68bdf27560b9442486870d7e158c1098272802f22cc458801f100e005400b886f0fc600cc1c08625007e0e1472d87e4807f007c40380170dd500ce00f80130066018c3c94033803e03043f18807002e21bc1a18015110e003c4388965245e1f943c9876521ea08743d9882d24d6509c3fe401f9162007a014c6251b963cc4320863d1eaa20a200fc041002e010c00a801f070200fc01487e71046011c03a802f21d223dc5c38b5d14062c2456989bb0a1a3d5410e88c5078e13f428295bb0d6200cc3b440759046004c22182f504da2672023c0410052208c01f801f002e010c00a8b6f13ce2b145a78afb15c23a7c10e87b106865a1c1b0841911aa1a940be82cd107900fe020801f0702005c0218015118a00a43f38047007e00bc87488f7170e280c03a403f8026040c4ed803e808f01040148823002e010c00a8b6f158a2bec570821d0f620d0ca958f5106c21d1c20c8b7111aa3d743528ea28053007c1c080170086005400984b3118a00a45c38a0316122bbc56989bb17320d0c10e87492a563c1469781890ed100a600a801711ee00a201fc013088614ac208817113f100a60218b6f158a2bec5708b73043a1ec41a187491ea1007e02080170086004c00f8625008e00a438e80af21d2144ca56857118da217c233849b020e17642fc86a711523deca5191b5047e3abc1be8afc8053) (q (ReplayFast.packedGroup 6 0x1c7c3ac81091732017c3a78ad30f5604a45ae8e8f185a0d1c1a493ab186606745a58d890dea06c46c0419d9d1e2d740c0871f0a9a0c3455a948d01b204f435d81270e321bd46ea41298f5604245cc8a030e3e0bec1858b4b156a03640228ff327561bcc2738129034a1aa427284db0a3e18540678c2c829301740e0814911e206120a4c0690186025c0848149050e23c417b406d891607ac1e6936b274605342688265033a01b2143c09700d2030c084805f02921d642a6830d11e206240be826702d6085c0d780d90f561d3c14388a903fe3fcc1a487750b7a1c62186ccff03d600dc37c86fd092628bc008410990420cec39c810929de1fb436083270925052604b80c300d21bdc17d81490616017c47881af031205ac0bf80450f56348c6eb833c80bf14443e7805f25ae1b1441f846886171bdc0f595cd0cd61cfc30b861109264b5c39c906882931bdc41080a9029257a4360869e812f025c14ac18104d22bba04bc09702c5069e3e783390366040a04bc0c3012e069c38f88f1036e064c0c2817f02fa099c0b482950f523c1481f8f730ea21d4c6c488dd061610841408711050d0c2e7b98345036e36fc34682d107fd069e04b80c3038201a44788193030a099c0b481a7060755840d741a78f9a1864410810314d6078c37e833709261d0204bc1c100ba01a406182fb012e23c40db818502fe05a410b81af0e9e1ea41a28f050c4e18a43c391f9047e0a74029816b04160f9c6c68483031223840d384e6853b0bec37b87cf06720a740f5866b07c21cfc88f8492853b01440c4918105390bee37b95f905f61b1441f4097812e01720e7c6f702ea1a6c53285a70cca0464b288116812f01a4061882105f612cc37b871f11e206dc0c2817f02d21ea47b9809700a605ac7aa9455035236340c484e7008a0cf407681a50cca076c28d8947200a13fc22e409782d20d1441087cf0672073c9f881031142078c24c818901b2364c1b1820f08321dfc26984eb012d0bee37b95f914d60cdc24942f7830a05fc0be821707ca06ba17ac7ab0f522afa134c0031641017e19c851125ae192441f81e90fd6017a12dc7eb1ba21352081c8210205006e0bb867300360a4201dc7b710ae0b4c410845f100628b412d877f176a00ea0a4c0a904d2110496b84530b3e21740a4426984d2077419883f484d302a40ee94070e120fd4134873910ba0c7a084c0a92b0e201440184530b0a0b0c2d284410211077605486a30b4a0772179c539127d0bc6209864485cb027442d83da85af281464742c9927e0662009c0130a610136009804c8583004c36742bb802613ea15bc0131355038e00980e28563004c3e342ab80260daa128c01304a10a9e0098730853f004c20541f3802607ca14ac0132bc507e600981f8850f004c28a428380260b02018c013006109fe009896284fb004c60f427380261ef2136c0131909099e00994c084c3004c99c425d8026425212ac013142d093e00995a2849b004c50942418026284211dc013141d089e00989fa843f004c898421d8026248a10bc013285d085600989048423004c8ac420b8026521a104c0132865081e00995028407004ca3741ff8026547a0f8c013063107be00988be83af004c4e041c1802622b20dfc013218106de00989fe835f004c5cb41a980262c1a0ccc01310b1065e0098b348327004c576418980262aca0c2c013171d060e0098b788303004c5d2417f80262d220bec01316b505c6009846282db004c5c2416b80262b420b4c013163d058e0098807127e21620b0c81b0e2905660098a1a82af02a42088e1f0e720fd42d286a282930fd4351414380260d141a18b1f160e52141284137913a0f6c30b9622826318649c48d790159049630c8c7b015a20343474103a9de225c44c86110205021604284a52389047600988a91e0a0d0c104411b85660a1a089c003005d042610a8010820f58847df410583d2017a081c331002103ee3bc81ca81df18643e0889681d317c443d40e780062c6a06dc0131739032600b805104b2097424a93588187004c47d40bf83d64e8c33440bd868a0d0c2c4916710dd02d619c9389079606cc09c82551df63efc86240ab80260d141b8406780ce10bc4c985010c1213dc28f8550815305c450282f4814f199c30c95f90e8a2f2c7df40a58d4a1152048c85f015e1f0433a86190516227c44b94f705de27f439d40818dee197a034c0130261018e37b903080bf11041c3404190ae1f0430c8cbd25022a14198807b092607a482d87eb0d2d00fe35e87ca80670ce41e581b304b900a60bb80218fda42a4249401786721f0c67a4013916222cc009401590da546a009c0810026005c00a8021133e208c02f806300d200cc0528029158e2adcaea862500821a94a128bc7007e343419b8a970306134ca1584b101563dbc5608cff07f6358a020c01700be18940098069005e208c46a9347083216c4b438f051b7e0d8c3a580a88053004c00b8021133e018c0198069005e017c411804115c62e1c31280290d4a50945e3803f1a1a0b3419b8afd1552060c269942b096202ac7b78b5119fe358c6af8b3f09fe13d4388824113b900a60098017133e2e1c034802f00c6017c41188d5268e00a420c85b1012102960098063002a1e8411d92ca812318941a289eb1e0a177c6df8f5506c64054230821101a6) (ReplayFast.packedGroup 6 0x33fc07d86850bf20ff2010c02b15de060402f801b0186008424780f3004b45a455a4021805601a4061801b00be00845a58aef03021ab43128d0d156a459c0f580fb041a177c6148f810c7a2c2456995c509ea0d0c20c802506c100ae02e801b005601fc478814880ff00ac259805f0036030c38f80690eb201fc0d188bd091e03cc4788189036e05fc0b580d90c4a343485986af09ea3fcc06784e681e71c0c0f1866b021e573439f81cb0c2e0654160407f805612cc02f801b01861c7c034875911e206dc0c2817f0f5218942ef807f00a2062406c90b309ea03cc0b584e7008a3fcc19e81a5019f076c07f80cf129103ce3e78339020606bc6168d47068608fc0d483cb054101fe8b380fb041a082c04e94ef00221ce41988105107e04da015c0c300be0fcc00d80690c321f3447881b7030a00840be86e700fe20840818c7b06b6068c0b588450f5640b481587750a3600ac07b86a509e600dc0ff407f80d200840be86e70c4a06140db8217035e01fc0b587ab185a392429485270e5e0594470407f8a2231ec07d833925ae20fc0f484d709a60f2c23382028043034c3e6802101e604f4027807f02664b5c262968c827b008433387cd0c32160c1ef8537058200441988104826733fc0f595c51f7d03ce01086670a220ce49c482c103d238ac082405f82c6070414a805f00b9034e0f186190191017e02f80c303c612cc0d1809b00361c7c034875901a60d1400181b7030a1894079817f1d1230340be87530e9e1c0c0d785df104203fc0c4866b021e1cfc331801314ca10342a340ff81b242cc6c9836309fe0b6c22e8475128e254c0ed84e7044503ce00181e30c3203240be8185036e03fc35280f31abe348441080cd031231ec1ad867519fe05ac42281c705fa05441e681a881ff078c30c80c902fa1f3401b90ad0e8203fc0c481c9104204f40b784f3009e15fc3bf90af0791032638186670e85017e0b1801b00d2017c35281330192064c0c2816902fe0d140e08625181a1d443a9874f035e18f431f882129de13fc42187111eaa05aa079c169068a03ca064c0c911e22bba064c8f1019104ce0618069003604cc5c88aef164218940e087cd020655845cc4133818601a400d88f1032605a40e08625068a06143e68103023730b40d7405f8036017c08d8133077a2bba099c0c9026605260c2817d1d1205fa099c003162e2c3c7448b0c8237070408980c90966017c00d80c30e3e01a447881b7030a05a40bf83450c4a30343a781af0bbe040c3e7805302d651540d48d8d031203648598045149e13fc0a5833c80bf070402f80c300d21f34081803701fe044e02e8aee81ff03fc0c081099642354455a40ff81a60d1400180f3830a05f42ba81ae81a723c40b440c984d2060202fc06901860704010c6670c3242b439d81e91f7e20fc1988a6a8037030c034805f0f6e032440380c10226034c07f810901e6202443a87fd0dfa266c43780210035044e0b180c980d2017c06180c901fe0702079c1090f6e448407981130d8a124c41f814902b60042089c0f32242044c08d412984ae5ba2089c0d30f6e1be408940f3a24203fc3db861901e6124caa1832b066a46b47c884f081e71864094804f018a03ca094d33b25761be4099825300f1042607f80d30f6e042437e817702521fb435186c520a61c8441f877f043e3d6c0d5412983c205dc37e809b0f6e186433a87bb03ce1cf441f86c1092642a424f812908da16ac35141098f6e448408481490022046c3628493107e056e1958898823744843db801101a6046c3db883f09da22620a4c0ff01a61edc30886f902261b14249883f2a860bac094c2ed095d044e159869a8213186433a87bb01e73e4407940ff81fe00a6247802881ff1edc89080ff03d2042207fc7b7224203fc084c83f112e226430b928e81ff1b1422087eb02b503ee28892d7011d034e3db86f71832034c15780f302ee1fb414886c510ae208422940f38f6e13c423240d38f6e306437b80631a2a00440bb87ed0d461b142498721107e5aa2064c29500ba017c06181c10e3e01a4259809701f6044c0db817d02d206bc133810902fe034c0c480f302d603240d482071ced03ce06c83451a1a4c6c7268ff322da03ca069c11300d203ec0be809702d204240bf8267068a06bc0db871f025205ac98d8f051ee63d543ab8fe3033a1a9414084ff029219040d480d31e3e27742b180ff048a13920cecd5f1ac613fc1164149879a07ac3f58308825305a40348097035e05f40db875904d6032404781a9040e10649ef83452636372c6df83ff0ada0b4485841098f6e18647c889a70022078c37e87410d8a124c41f8fce81f701a4089816901f6081c03480fb03520d14031817f0dee1c7c78f89dd01da08fc040866524ea0a74335851b108a44840b5818911c2068c3da8045048a177435440fb8f6e306437b803302ba374415781e30232382c07d40978f6e354c169405f80be0702010c82101520cecae4892d0042004202fc1290fca03044038097018601a4084887112f6017c3a7888702922024371814910120424438811f0eb2153418687fd0c461d3c616813d1a421fd41a383490b7a137438c41498212047c43886f706161ff406c874f29da1fd415285870d361a9436284930c7e20fc7f588a7230104a604b80c300d2052457781c11722))))) (q (q (q (ReplayFast.packedGroup 6 0x6c05e830c8127044c0618001050a0ae403f833900860e6403485110576122c43f407f867200040218ced011e07ac6e88dc10f9e01a2011ce9b29dd006e00080430186008c4038773100e00040218399017e1ff41da8887067206cc03487cf0a22006c02896f91cda03647df801100f601fc308849320b5008e08980010732030c0118043017e0ee405188f10311006e30c866718f6006c05a877b0159008e3968042803714cc29b8dd12cf50006000801b033243a417980228037008c00d800110be01a4012c7b71eda1462010c85f094618640a0828b2511006e010800121d202bc00d802480771ea41bc401b8002008c29c8001003643a405783810c4a23fc12a87272ac22c2a010c00100461c04628800121d200ec05781af00420e0201dc00101d6006c874803b0125026630c8201019206ec641409391fe2c2c6a88a9e8077000401187010cd647d2012c38102fa06bc0c2862b0e9e0472011c01b03e100860c2874f0c4a047200dc00121d201a4010801b1012008c33c83810c5602bc43880ab0ca5008e4048381122e008c42f952f0a36391a011c381015e21c4055859c8037008400090e90036008c0be8025051e0612012c3810c56050c057811a8047006c000828f00360084011800121d202bc1c08625004a00ec04991611555024e31280931786458454d4093a2c22ab201dc3810c4a02bc01d89ef2b162e2457f86ad068610dc04c8b41181a000c06a8817012502660f586190cea00dc4ca90dd03a2134a01dc3810c4a00ec02482f5185a0d241a189cf15ee025e57a81d5157101260f586190cea00dc67f899521ba1c14a7b875b1d6500ee05789f316aa2c0403e834319fe1b54a7b82f90f59009600d80210046000487480af070214e4289808d004a01246e3803a811b562c676407d971227cc5aa8b0116860d0456540498a2630b43158003161d006e011800121d202bc1c080690c4a006c0d481af068630b426c8184803700048748049199e006a024c001070202bc8748049004608ec31288fd17f5017e113824d00fa36ec553404991fa2dca01dcd7d162d009658c81471b09008e00090e9015e0944164800121fe00041c08625015e09448748023030a0c0c0b44023a27e02bc128801a804300d4000401b800659b2000c1c100360004012818115de1ab4a46802503022bbc00d862500be2c241a184370d5a280c02483f300d2008406180fb00762e6460687570126205c011402580be000400d808d004a066440387fd18022022012c02511e223740be8189219206a2046c04907e6017c00d80010c4a0084061806901f600ec046819910ee201c437811f10e20d0c21b80938d5a372c01184351199023631280690eb223c40db819302fa06a40b581af06861b9c049817f0f6a0232049c6e70686153401b86a50be645e2024c0690042025c02f801b00020a5428986250092066443b88070b1220244378871084a11fc35686e70a89012631288f1036e064c0b4817d035201240d7405f8382000403480210f6e006c061803300ba017c0f1849501321a0404980c514ae0b0417486170ba21d0c3df81c71c1503160f1907312a2070caf4409980d2030c010800100ba017c24a8033009e1edc30c80c5012600ec0bc8e0b095a2a249a490792bd1024e0618069004200cc02e80010036025c049818102122bba049c02f012602640cc40938c4a23c40db819302fa06bc049816a8133231c403405f8f6e448498492492a5e1a04008853f0bf24c0c39d8743112e066c41f405d806607ac1e693a300ba026c149405d8f6e448400887972a5e184412f853f112e310c41f80df1dad009601288f103260d0c0d4402b8302081c012c8f102fa06245f181a88003070403480210036030c015805f00021ff42018198800301a4061801b004200ac02f800103020094577400180ba01a4015870303c602643db8c1900021ce445e80f319ca00ec2d780cf07de011c22092d70c2e172c06e883f0ce103764788f490311033e08c8e0b02e50006034802b01a612cc3db871f0eb2025c47881b702d206bc067883f00be062406e8207035206b4000816a81bb1c0c0f18033092a04646728e0b02ce072a067c06900561edc478862502d20d1402f818901b2190452c8d9280bf02643db8c19093100ae3db8c19224200440ae8297149a15847fd96810f2e269c1988d152b2e185c029883f04c226fc1f7866b0216063a010c1c100421f94060805f0036030c034802b10121b9c3fd80bd83321ab44048807017a34843fe40bd8f9a18643f280c1100e00dc67f81eb01f602f424781c3019e21c4007897b2bb21d3c44b90dd1ccd033e24787cd1042561c11a877f0a1e142c22d40bd99fe19d43e68619101218ac3f281030d0a21c400785f90af613cc0cc86ad01ba35f2015c0c300421f94403819900be006c034802b119101fe7fc8198805702f46be887110425724106848f01e500860e0805f0036030c38f806900562e445018aef00422d74315807f034622f456987ab01ee2d2c029852506822c246158d8101da033c0368ab481ef18ac0c086190f9a1ab46b18d0d09e62ad407b86e519fd01fe5ae862b140606045c8807f1696360407686ad1abe523406681eb01f63b5c56983cd06822c22067c77d008a091c17f878a80ff0604356948d03021ab43e6861916ba) (ReplayFast.packedGroup 6 0x4b3c2a4823b00fa4b2c00492cf0a9202d203ec009015e4fa41c0807d162e08ec312913f1a3e2bfa03ec009015e022405e80c5227e4fa41c080bf0aa601f404b862511523794064834b15362ae468c809281932bc458c927f0371025e01a800880fb002489f80af0702012401a862500fa22a46f280c906960d4c04b40c995e200ec58640c580120004046833907ae44fc05793e9070202fc607820f027208fc3c38845124102fe58a920115f902f600480af27d202241c080bd0aa6056447e8241256a303c56284fd0a0a086c35686250b2a02b421740bd801202d600080af01120e040ac88fd256a2ef4312800b0b6a0c02056c429119902ae19182dd04f5021e00081eb07b219ac0aa406781361be42f1869c809700041e1807703d21b1495287eb1ba100260048043916a0002004c1c10002010c025818502d206040b6817d0e8e00240d4956f031200e4133803b02fd0026000804b02da06143d18747008605f40c08169036e0f0c13388a9217a0d4cb1580c3042a006404380090a2e158c4c685d500ce1b9c30988e110a6211c26d859102be1a42033c001030a05f43a3962b036e158c2ea8009131a145c13380ad033e02ac0338210815b085c0d7881d055a33f2055c7472c5606dc01b818922da136c4299619060e23840b582050daa31ec0d7905b1409021e293877511b24032025c001008623c45c88a0316ba2c845c387470f46012c5848061156a00e4747803b169501861a580f9115218bc3168be314aa0c1423e824b06e6186c3c28e0910920a22025c00111e22e1c5c887a30e8e2c840218b5d11fa085406183c300323a3c90c88a9217a581427e817b00961a946af8061010e206c045c4271199021e454835314061adc53082191569018600086a50926067c16680890fa62332025c7a30e8e42f450184fd0872251448c88a906a6158c61985032c0a12cc01b8ab50116021c04f80611a32206c21381db0096233431d812c813f10bc35e86b68117140c27e805b09ca35bc04f956301ae012c68c87ca80cf1b5448840438086030c033818502d205b40d487470696303400181a9069605b40c28747030206dc45489dd1e3e092c076860d129a022c0bf824f1a020b74905408b8dee324a033c04311e22e445908b8716121d1c1a58c0d000623c4590804316120d2c5c38b910f461d1c50182150382030c454808b1dbe2f7c1258ad30c1a25340338b4b1a02304440d920a80cf2e1c3a38b2116120d2c45480d300ce555c9c4408b970e2e443a39139069622a43d18a0308ce11f423d8067169605ec2608dc52cd6022a033c001170e1d1cb0286f71406191c03395f90d4a124c46682cd2cc210a41128ad2814b000437b81eb07b219ac0cf873e80cf000437b80890cce186406980a70e8601b4265819e808700040618043030a05a40b687a3038208541e180bf0032019c95a8c0f09e609b4107866701a602d4b0e92dc80cf00041e180bf031205b40c28747030206dc38f80a50c4a184c85e88a906a602ac0bf8273049e47e406b82dd00cd02ae00086130c4a20341e180bf031200643a381b70cce034c63d961d009e15f4279876b0c820b7406b8e710df61b5442383f8814b0004001880d078602fc0c4816d030a1d1c0c081b70e3e01340bf826d049e0b74013821703f206bc6d6851f102207dc21c894d131e47041104027800201341e180268087070402188f1170d010e02188f11721010e00080c301460f0c10a88f1017e280c5908ab5014a2b4c68c8093009a010c0bd92b4814b1d1c19c806f256a13cc0bd86670261028e38d92cb259e2924069828c812718943568ff9217a01fe06886b680df000400c83c3036601b640681450111013600086670b2658743874043800202241e18043033e029a021c001078620340448027833e073a003c981000d006e2c78b9080070d5c000c00300020872001c0010f26009c00d86790005009e00082148007000406d801b000600045748aaf042a0e04a5d8b1b00ba1f12001c001042a0e04574801b00fe2d5c31580031d7a2c0c1a18c55004d000e0008215070201fc5ab862b003607ac4fb8b8b15d20f84036804316060d0c0268b4500062c6c6158d1b0922271436a93e506f501361f0804c80db000410a827f092e01b468793a509a20ccc15394f700dd01fe0008ae90036085402e80e680df03a40b8406da53e0942034c033057a124a02ec491190500ce3f681750021006e0f780018002006c01982b700ba21d41f4885f11ea030202ec0010066010c0d0801a806701b400d8001008600cc187805d2bd62434403405d8002010c00d806d00ba01a2036c1f10002010c00d90ff0185006e0008043003602bc874825100da0adc15c893e80db01b400d8001227e010a036c0010086006c057825121d201b4037893f056d01b6000804300360e6433b401b8002010c1cc80c30126201c00d87fd076a0ec44438875067201a40d385110f9e12ec41f826103d237446e084d68037070404988070332030c0008043073201fc0f593a300d2006c02980030b12122c036839f09a2043405184190022003c05288cc814700041cc804303d64e8c03f848b00da13440868441002253bc178401b8002010c1cc80c300d2006c04988090fca201c31180a30b1202acab0887081571f3467f923f0205028e06180690126)) (q (ReplayFast.packedGroup 6 0x43fc0d480390cf206241c0870b030500ae01f80db002e002442f802b2cb607c2015c035002f0004004802b042a00fc0b481c10302030c00b88b5000605f40db816d00e206a41a5956f1e3e03f4133826d1152358c3208651031624da038c00102fa05fc0b687af07864d140b5805300e2053c31586e70a42463485e901d01da01d40c4804505fe016a03ac1eb029a0334139407182fa035413692168057010c000803f002e08540e080c3001206040b48071035200e41a5802a80e305b4133817d036e290c192801f02d6075c0c481af1e260d4c1a8813f1a5e1adc03880750d5e10ba038c6a5064a1f0405a82ca802f00fc0c088f70186070410a81690012005c0d4804305ce05fc1a58181036e05b43d789dd1e3e08fc0768071012a05ac0298087031203c413686250c2622a48e0860313210256000817f02da1ebc3e183d7012a41f41078283035d01c6000816d05ce05fc37b80810cca19ac28d818900a209b492c816b07ae4e8200bc00105ce05fc2d683c300a2005c0b587b5012e1edc038409785ce16b4028801702d606240bf816d04da496428d80cb04e6184c06b809681970004065870f0d82124c39a92e9066e351206ec25d1a0102de00083c3092e32cc99792ff01da0aaa04bc26d02fe05b40db818900a2034400b816b2382263c4c886510462117416e8f44807f000445a803e80e3306474b80b6807f03bc46180ef01ba0e0404b803f00e20b3c39388ff16462cac3a485030c4a4862038c0ef007e01c447f80de80e303bc06e8381012e002407480710e4e03ce47f8b2b1b2a2bca077c0dd012e00fc004867901cd03a606e8381012e022401f8b0d162a1ab4a3f40e7811223f40ac8b7324c22cf2056c6b30159038e00083c30726319433284951a69037e59187af1655037604b803f11e22e1c5a5817b0f5e3ac206cc00107b204ec0f58331066e1fac2688011038a1bf40a6891101ca41d206ac0010786006448886fd0df20762067c17b1d61032e00086f7078600643a081e3224202fc05b92a50b2e43aa05fd3370cd9025e04b88c3012e02bc0e04097807e02fc0328096819323c4062c17b244a2d7205fc0090d32025c01f88f102f6465a04bc381042a00041ac8001070200fc05f80c900a6025c4128a05104e4ba406580cf0d02030c47881e90d8a1d145a58ad302f6031455a40cf80020f640f280e5029a13443e881c50241032e50283810096030a04bc0bf007e002406488571006201404b905313861e7a064c00911e2253a05fc381007e00243c08647017e0b3c06188fd11e2029437b8b8716962b4c0bd8ab5008a292c3009669200a44dc2ed854f131e07344be87410a5e1a94313863c818b1804525409780020f0c04b836d061102fe42b87c31a2a31dc7ad9681265604543bc80cb01c60b5a01fc03f118602fc01f80090cf222ba05fc03f0429025e00083c306da374451f9601245202dc544825f002200f40e3829a807f000400487c1012e186401f80bf015e217c251802105161c4c077889f148a0244a7b928905de12ac0dd89fd12a102fe01f81c08117000412c83c505bd00fe04b80090cf2000404b8009007e00e417388f116422d747478ab5161220dc1a5808b1e262e62045c857008203bc3568d5f101a358c06b80d1217a022c3e540bd8f82448474c8cbd037e0cc419b807b0022174c84340b583c61bf44a840ab80024e242508c5a807f025c0048a43003e07f4192804311e2280c5908b9915a63a3c55a8b87137642e43a48f130436084c1a99219007e1ada04bc1f101862904004401f80021f041e184ad1eb63e441658535007a28fa004c01f01b6000445a8008812707ac335839a8013007c00488c280cb2e0499e8b44805f00040f583d9092e20ac6874009803e00bc0048065003e00241c08b8117162c6c58187472401019600083810786125c94f882b0412133c20c94da80c3000401c800b048500be0f7801f80120e04057802f030a05a40d7801f032e02d438f80bd02d602fc0c4809300c205fc02287ab0e9e06dc31281d30de601941548323015653b411e87f90f0616342ab8595110501860c4816b0f56065c05781af0e9e06dc1c088d70c32025c3e6817d1d1e35f4030835106a606a40da93ab0c361e243c2864f047e21140768397094e4cc2049c02f017e06240c280bd02d602d400f8197001202bc0d7874f02d206dc1c0816d012605fc17081d2812705b40c2816b0f5602bc0d781b70702025c0be862b012652b205fc043005e061405e816b016a007c0cb800902d202fc6fa81a8817f05b43d580af035e06dc1c0936f02fa35f4049c35106a6024a05ec0b5005e061400480af035e1d3c0b48381017a48040d440bd800201561ae8054816b007c0f8407d83e605fa00fc02f030a00240b4801f227e06a41a580af035e35f41c0401f805e06140048169003e05fc0c18381236e00d40be401f8086061403e8189096602bc0d781b7070205b43d180b502d604fc05e81a9248a18cc318801e817b00041e18676816b000405781af070216d421f81a880fb000401c8cb305aa328c0768989055501ae07c806a805f010c03e802f01331c5c3d18254805f01f40178254812f1c0404c402f801202bc03e93e901120e0431288a9005e0d4447f8b2b04fa4ad4b028ff9062a2332049d3ab0fad01f6004807d2596) (q (ReplayFast.packedGroup 6 0xac5138009005600840488003070202bc4f680f32ba100ae0158021043900ae000802b00aa000a015c1f10043000c0158009005e3b54010913f00790086004802b005e032c47e8020805f010c000802b00060e04004802f013a32cc12180ed02220a7a017c02b0006002401782430ee200240158003005e090c030807d059e02bc01888bb07562bf49388b00805f00ac004802f11fa00fa017c003092e00241cc83888057000445a8009005e015c9b280030056002402b802f291e026c05786790a9202240748df701ba2a82015c00900ae00bc04d88fd0055015e021800100ea002c01780030702252c032816902da06a4136817f0696015c049817d074a0614618820904ba1d9a032c001001601d40018065070101d6000800b00060e04057808d116a039c03a405780ae060a017c001116a0004001802f25c216d438d8a0d047e1f6c24b8b8b04fe0a9c5c98845282d00be00191cf005e07ba03ecabf07562bd201ecaaf077e2b32001c2150382000c01e80c50011000e03e803d000600241cc80c301ee4e04478809a81ef000419c87c3001633b42f792e90c2e3904b4691210392244206ec3ad15e901f601e800900fa03168ad88f1013b05ac1d581a880fb0004001800907321f0c021833900fa030c1738051073a04a4151889f11423efc42b9121037e2884a0c409b83520eb40c4407d807a00241cc8095018501d603e816c807b002401e839900061e6400e88f107a100f600088b5000600241cc80c3017e4d1401e818101460c9406280ee807b000c004934500ea23c4065401f8002007c05e809b092a28fc952803d0a1214d448e40758006030c4788001064a09b40bf8009073202fc0be816d01de0c24430809d268a014c00c80751ac61a944888e052b32356c1c68c43254a3afc519803101b9038e3dc8074817f000419788610a861bfc6ad80e3017e045c98a92a4819705ac1df81888007000c0e04091832e0e9c0d4401d832e0eec0b54003800200241cc8091030a000c0c483bf075a05ac0d488b502da1e8c00e80cb01850356a778a051139032e00088b5030a06040bf8339036600640b680cb035e351c11f8139041e093a065d4ef1d86227200ec00101220614004800303120efc0b588b502da1d1c3d183ad03520ce40c08169036e0e6406181b318f64e24406884529de06bc00e817d04ce1204059c747012f02cc3778be5012d02ce3a3864b0a52149c04bc8a90ece1fd41a9835101650076524828c80070004048816900120e6400181a9075605ac45a80c3012a099c158400381220614004839902d2000c0bf8181018616b40778e8902f9000e0008123030a06dc01c804302da1d1c061856f19fe00dc077817d04ce1b543528a63000622a46af906706a60d4400e40918012025c065800101aa024407b88b5019103de06a8091018618940f5809700120e6464c8043006e1b5435288f11722280c5908b5d170e1d1c53180f701f616c4466842714c103ee00081eb0582039476b80ed1dd103de01b86a503d6326436a881b10322982078c00125d24a941608dd101ca52fc058837481ab025c00480f101a903660008331066e027c24980d92cb22442078c009012e0e6406180ef0195019e00080ef00960cc419b809f092601ec4a880b5099200442cb869d00ce031c3e840ef800200640f593a3013e1d04360849325d20cdc09d409f8df21a5a04bc001012e027c45a809111e22e445908b0916ba1d7c5c340e995560eb457f40cd80024ba4b318c5b294e0c746294097819a002404f8096819b000404f8091018600241cc803919da17bc22892e90d82185c48886fd09624d0c50288f117222c845848e8f14122e6204fc001116a0ce404880c300120e6403781b3019a03a44788b9114062c845ae8b87156a1d1c31587a31bee2d2c9c48c7b108a53bc5cc81bf261a027c51840e9800222d4061833900de002c4788d3a819b000445a80c3067201bc4788b91170e1d1c3d18a0b000200241cc80c3019a0ce402587d918f603a436090dd146e28c462d8dd1018e1cac08040e98002030c04888f1067200241cc81b3271253bc5cc8845116a01bc5c88b871d1e033455a87a30e8e2c845018071013f16c490c88a90fee13f41a983510552140404f40df8e8e303c137878880e30004025966300e21be46e840cd80020ce40f585ef04b61b0497440918012024406680d591e2456a066c091018600242d680cb91e2028a05bc0010b5a013c33380d32c3a4ccc05b80130ba24ba416082372c7502de000866701a658742d6804f266657e46378fbf1ba23ffc952850912b9028e56983bf1569024606180090732024404b8095800219ac0f58ced0bde02540e484b125d2185c2d99072812f23c49c040958002218c2f74091800222d419c80c300120e6403781b30146292414688f117222e1c0bd9250802f000452480171f7e16b402580870d4a1b041638f78810f012c20b8071800228c4063869e80d700040cf8174807f2b141d58afa80572bec1d68aa6804b1a8c34d819517a9008656283bf154d005e00096ed147d002601f80db002e0e0401f802b02fa18ac004816910be00840bf806b03e2009400180af070205b412e907b069606a44da8d0080d7010c05781af02da491405b81a8804301c40cb81f10042128c048808b031201ac0d440718002) (ReplayFast.packedGroup 6 0x1cd42bd401780061f8c02680171059006e04680ef0032012c0008a05004e02d406a833900cd00260018876800f0664001c01b01b6010c00d8003006202bc12881a9001214e40c18021005a217c1c08189032e001c0eb816d0f5e05fc385817d079e3ab4739823f11de03b42338c0a80630704016c0430036000c0048ccf0302018400381d702da1ebc0bf80ab11ee060a00dc04300360024003800312ea017c00d800711e226ea00dc043005a006c003894b006208740048003000e1e840108061007e032c2488679018e386c074809d2a1212d2018c009010a000a016c2150037010c004800300be0704003801b11e2168200dc0030012018405580c28013010c00380090132001c96792cb0e36000c00d85490039006e00488f10036001a004c00702da1e8c0c240078086001c06d8009000e000c01680eb02f900b601080070312000c00480af04a206a41c0870b0a72060a004c0090381003601880650065002600380db000e00ec0d78079030205b406180090c4a01740b58f131a5e04fc00680590351003600386250e3e00840c4816d036e0d341a782990d6e05f435782e70f9611748e1817e80131c7c003825d035e00840c4816d036e000c014802d00ba06a404d816b227234bc09f800d00c600240bf826d05061a940229137042618f4306898e801b00840c481b702fa099c6e586b70502061c06b800c8077001c03f80da805b000c030802d007501fe03c80030072018400381810042062442b80c3006601cc02c80550352098c14c817d018a1e7a03cc07f00b2001c0c2807f00f206bc0c08217018605b40108dad041608fc01f83390272083c1418c0f101a31ea03fc00701b501e6001800702da1d1c0308181004206240db80c30066189402c81a9013622a489c834d053205f4083807302d658641248d8f1956236c28d838301da03d433185230cce05fa039c03900c200fc08140598006018401d848b01fd001e003805900e607bc33c88c280e70164003800300bf14e466781f080b3001c01088f1038208540618b8714062ad402c8b9900be1ab4312805d15a642e410d821300fe3fe202fc05911e2030c10a81c1000e0084001805d009e033c01480bc80bb000c03080210f8603ec01f8339037e131c9bb8047015a218472040598006070403080c3042a23c40038857129e00e4209803100aa00ec3568263204205ec3e0907c80ab09c4114403b8042000c9a495f5011a031c05880688013000c01080090dee1a7c6e68c9100f219942a1873900220afc0744009811a02fa003c0030076001c0048055118607bc24880e9124223a42fe831710f5015601d8003000e0024128838101d614e447e802100bd002600180af118609fc0f78b8b159a27dc248803900ba2c0c9448b57108a0bf2003c2150012001c01d80210d5a18944788ad3170e280c55a8b99295a42e40fd821b0d6e02e47fc4009838200ec003808927d2008402788fd11e2030c5698b8717222ad40518b992172086c1098767019e4eac27984fd00123a3c5ae8c3300b635bc37a82d9024d0026333804d2666146c5294007842a001c00488f1004200ec5698b8714062e4455a80a316ba1ab46b18d5f0e8e141427e80d701a201cc3b4835f235e30ac0b084e48013070400180610072077404f80c2800f0704323803b0042000c00488f115a62e1c5018b91156a18943a3921911523464b028ff90a06035c05c87cb000e118201dc03b00aa230c01d8055000614e40f8405580060084030803f0196124406380e9013a01a402a80591c06239a02cc0af18aa07ba01dc1c10042000c030803f01be04149f488f1042a024407f8e8f14062e4455a8b5d17320ce40e6848b16124e0407c803b03722d2c02c87d9025608fc73c40df807e0084082808911e208540618b8717220ce406f851b019e199c0924105807e000c0308039042a030c081c0910672011c0f48a0505c900e624682c301d1008601c8021043900060cf800082030cfc00040ff8e4a000207ec39d000103ee21680008033006400040f384660002074d1290001039e1d7800081cb04ec00040e384560002070c27900010376952800081972f0400040c98b6a0002062d39d0001002e0058000815b28c400040a99f8a000204ed5710001024e97480008123316c000408d8786000203ec451000101d6072800080d30dd40004065888a0002030c43d0001015e227800080ab08bc000403f87ae000201ec3d9000100e601c80030a7200840f84031892600c201cc021038100c60188000806702a470f8069082900c605480bb0066167c223402b8dee1a6a010c001116a000c0108031005600041ec843d07022f042489129016209dc1ba84cd01ca077c07040318002000c010843d005612440a981ee80570854010c00100060f6421e802104f200c40c0802b00a6030c0f5813b2b8a1344247820d02fa038c06c402b800200ac00140318002000c010827907b210f40188053018607ac09d95c509a2123c10680c901b100c60008003004200ae13c80390466030a010c00100060f6421e85ef018600760008339087a2f0424894128013000421e81568007000445a8021001200ac00e88c300120084015801d00060e0405780312ba223fc39389d716561d24017c6ad0c4a02b446688a9084e0d4c1a883f70af24baa015c0210012)))) (q (q (ReplayFast.packedGroup 5 0xc0038009001e21c41c0802f0b11002e001800107020084057800f0fca12e4404862b10e21d3c00e800b0192179a010c0350003010c00081c08037189415a400180061f8c06087e50002030c010801b110e1e9c011802d10e2009c015402d800620243738d89105a009c43780a100721864030803d2a9a33fc02380130bfa17d402a8bd500ee039a013c061011a122c07995f52692133c26880b1018e0402011c00300021f8c0618021003603040118003000e189435682b48047000c3f287e3110e1e9c0308133009e008c4388027005737844374027811a02da011c66701a618640308039020e029c0088743002614dc0f4807b0ba24cca00dc00300c203043f2807301fe003c4bd84670e72006c51582c48037000c00d40218006030c00087e50fc61d1c06085890c4a0084443802710121b9c6c4882d005600b401185e6805b000c06088090dce1f943f187a70c4a1ff4531802d0c9614a4b0c918d2056016a016c0030fca202406086e70fc6298c312874710a2214c454835100b64632011c6192a9a008c67f402b8006002400387e50fc618943568747018221c4007897b0c6d008e011808d0056281451b90dd00ea374403485f512ad00ae04680f10b8e200a013c0030042000431280c30fca1f8c3a385e70006001c3f186250d5a023405b802a8043000c004800700021894356858901861f943f18747018200fc19c802110121b9c6c48027105a01bc0d99389108a53bc31b887080430084013402b800629a2013c0030c4a1f8c3a385e68043001c0018339007e1f8c03781b314920a3400dcdf71059000600187e50fc603040618001001a21c400b886f003648bc443401b800600344bd887100c21f8c3f2803f0672024404780ff26ee07a439c809f00362024907882d0fb231ec66484c70d361b04056401b8006001c3f287e3145620b449d8190802f0034030808d0471000600180c30fca1f8c3a380c10b12005c437812f0002221c3b280030fca1f8c3d3801b1bc221c200dc00308fe02944bb87fc8003000c00b87e50fc61d1c00d80030002003c00b80c30fca1f8c3a38021063620b2010c6f7271257e436080cc8003000c00b80c30fca1f8c3a38001003707b44044001807e000404a86f7005601ac34f85a70319005e00480030b12030c3f287e30e8e030400d8871001e25ec00b88870f4e00844048623012d008600187e3009a0b8a00bc0090006023407785890fc6005c4048623241e02cc41687a118f6008403885c9004e335c54480ba804f023419c81b301de027c0438010804331ec9c4808d067206cc077801900961b0451b90dd015a2ffc04890ef19ba) (ReplayFast.packedGroup 4 0x20b402987b301b2039403e80930c2e1b0448886fd00da03544b28082802b00f430c8cff006e16cc04f40118006002400082e7105a006444387e3001624ec0088871001e06f2008c0030032221c000801705ce20b437b8857004a16942d3859f0126007434f8493066e209c00a80e3113a004439981150101007600187fd1922199428d925880330004173801700a21bdc3e1803f067203f405488a1113e124c89081e32375005e37b803d03d619acae6873f0c2e124c04983372c8d002e0018001011a002400b804b017e00640779345026a019c443804f0366035400f827480130e0406140018086000c0008381003a00243f280af10e21d3c00787e3001621bc010834f069a000c00386ad10ea001421884330f964082010c00303e9002e001800100160074057800f0fca12e400488090fc600843ec86191bda43ca010c003070218ac43a87e510e2003c44387a700421624128886f0006001c43a87e5000a10c42198c2d069e0d343e58dc48043001c356841f119900760038003001221d400080eb0b12107c057800f0009002e0f880098086000c3f28001015e003c0108809001244fc43784b9009215243fe888701f209241d48539000621bc52a85888013000c01088090fca000405788710e9e245c005800904a20384050886e8013)) (q (ReplayFast.packedGroup 3 0x372008c003001600243128001018602bc66789650bcd0036003800300121ab4000800d05ce006a006c0350185002e003800300121ab400d800b0002022c0e084a303e1002e003800300121ab400d808d00021f0419290ff095a030c00f8a43009d00261c081c100060e04060800b0012004440480150ffa005c0288019110e00740068274803b000c43783a92ade162200cc0010f8600fc19c80fd0152227c24980b52241005e0018015002220243118009001600040208965002e013c05e80290bcd005e00480010082005400880ab271231ec02b912113fa02d200ac0070006004400487e3000200f407b8887002a) (q (ReplayFast.packedGroup 2 0x12005c001038100260f88001800600040088009051e0302004c00700060024356801b0006002400688090dce002c43780a1000600544b280110c320004004800d1012002c01e8037002616cc8bc89fd025e28ec0308046802b000c004800d10121b9c008800b10de028400088570f824a0401e8cff0aca) (ReplayFast.packedGroup 0 0x400187928003010c0038003000221d4004800b015e14e40078589083e))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458786 : (runProg 6 (evenMask 217) (s2458786,get4 s2458786 0) p2458786).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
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
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1313 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1314 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1597 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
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
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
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
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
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
  intro h42 h44 h56 h58 h59 h61 h64 h106 h122 h188
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u128 := (R u64 Z3264 64)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2458786 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2742,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z806 1),Z3936,(R u1 Z806 1),(R u1 Z806 1)⟩,(R (R Z1451 u61 61) u157 157),Z2011⟩,⟨⟨(R u7 Z287 7),Z2858,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z981,Z4004,Z981,Z981⟩,Z1549,(R Z2273 u106 106)⟩,⟨⟨Z495,(R u64 Z3280 64),Z495,Z495⟩,⟨(R u7 Z1122 7),Z4072,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1705,Z2414⟩,⟨⟨(R u6 Z638 6),Z3645,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R (R Z1346 u59 59) u155 155),(R Z4149 u56 56),(R (R Z1346 u59 59) u155 155),(R (R Z1346 u59 59) u155 155)⟩,Z1849,Z2594⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2780,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z866,Z3952,Z866,Z866⟩,Z1486,Z2062⟩,⟨⟨Z315,(R Z2911 u128 128),Z315,Z315⟩,⟨Z1002,Z4020,Z1002,Z1002⟩,Z1573,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z526,Z3373,Z526,Z526⟩,⟨Z1163,Z4089,Z1163,Z1163⟩,Z1751,Z2437⟩,⟨⟨(R u70 Z679 70),Z3816,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1379,Z4165,Z1379,Z1379⟩,Z1889,Z2647⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2804,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z900,Z3970,Z900,Z900⟩,Z1510,(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170)⟩,⟨⟨(R u1 Z386 1),(R u122 Z3094 122),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1043,Z4038,Z1043,Z1043⟩,Z1619,Z2357⟩,⟨⟨Z566,Z3445,Z566,Z566⟩,⟨Z1214,Z4107,Z1214,Z1214⟩,Z1786,(R Z2485 u128 128)⟩,⟨⟨(R u71 Z726 71),Z3902,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1400,(R u6 Z1925 6),Z2679⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2838,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z942,Z3986,Z942,Z942⟩,Z1530,(R (R Z2220 u105 105) u123 123)⟩,⟨⟨Z450,(R (R (R Z3237 u59 59) u61 61) u191 191),Z450,Z450⟩,⟨(R Z1079 u150 150),Z4055,(R Z1079 u150 150),(R Z1079 u150 150)⟩,(R u1 Z1650 1),Z2390⟩,⟨⟨Z599,Z3546,Z599,Z599⟩,⟨(R (R Z1291 u58 58) u154 154),Z4133,(R (R Z1291 u58 58) u154 154),(R (R Z1291 u58 58) u154 154)⟩,Z1829,Z2551⟩,⟨⟨Z772,Z3920,Z772,Z772⟩,Z1418,(R u7 Z1971 7),Z2696⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z2751 u113 113) u125 125),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z824 65),Z3940,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1457,(R Z2035 u56 56)⟩,⟨⟨(R u7 Z296 7),Z2891,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z986,(R Z4008 u56 56),Z986,Z986⟩,Z1558,(R (R Z2297 u61 61) u173 173)⟩,⟨⟨Z503,Z3319,Z503,Z503⟩,⟨(R u7 Z1130 7),Z4076,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1720,Z2419⟩,⟨⟨(R u6 Z650 6),Z3663,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1354,Z4153,Z1354,Z1354⟩,Z1860,(R (R Z2618 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2784,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z875,Z3956,Z875,Z875⟩,Z1491,(R u57 (R u42 Z2074 42) 57)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1013,Z4025,Z1013,Z1013⟩,Z1579,Z2332⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3380,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,⟨Z1191,Z4094,Z1191,Z1191⟩,Z1763,Z2463⟩,⟨⟨(R u7 Z697 7),Z3824,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1383,(R Z1900 u69 69),Z2655⟩⟩,⟨⟨⟨Z163,Z2818,Z163,Z163⟩,⟨Z907,Z3974,Z907,Z907⟩,Z1514,Z2185⟩,⟨⟨(R u65 Z405 65),(R u64 Z3173 64),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R Z1053 u69 69),Z4042,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1627,Z2365⟩,⟨⟨Z570,Z3471,Z570,Z570⟩,⟨(R u57 Z1226 57),Z4111,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1797,(R u57 Z2493 57)⟩,⟨⟨(R u71 Z732 71),Z3906,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1405,(R u70 Z1941 70),Z2683⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2843,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z950,Z3990,Z950,Z950⟩,Z1535,Z2255⟩,⟨⟨(R Z472 u106 106),(R (R (R Z3260 u123 123) u125 125) u128 128),(R Z472 u106 106),(R Z472 u106 106)⟩,⟨(R u70 Z1093 70),(R Z4059 u56 56),(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1661 u161 161),Z2395⟩,⟨⟨Z609,Z3555,Z609,Z609⟩,⟨(R (R Z1295 u58 58) u154 154),Z4137,(R (R Z1295 u58 58) u154 154),(R (R Z1295 u58 58) u154 154)⟩,Z1833,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z781,Z3924,Z781,Z781⟩,Z1422,(R u7 Z1978 7),Z2703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2759,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z847,Z3944,Z847,Z847⟩,(R (R Z1477 u89 89) u125 125),Z2045⟩,⟨⟨(R u71 Z303 71),Z2898,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z992,Z4012,Z992,Z992⟩,Z1564,(R (R Z2302 u61 61) u173 173)⟩,⟨⟨Z510,Z3324,Z510,Z510⟩,⟨(R u71 Z1146 71),Z4081,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1741 u106 106),Z2424⟩,⟨⟨(R u70 Z664 70),Z3690,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R (R Z1371 u89 89) u123 123),Z4157,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R Z1875 u5 5),Z2630⟩⟩,⟨⟨⟨Z88,Z2788,Z88,Z88⟩,⟨Z884,Z3962,Z884,Z884⟩,Z1496,(R u57 Z2081 57)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u122 (R u121 Z2977 121) 122),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1025 u5 5),Z4029,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1586,Z2337⟩,⟨⟨Z555,Z3386,Z555,Z555⟩,⟨Z1198,(R Z4098 u56 56),Z1198,Z1198⟩,Z1773,Z2470⟩,⟨⟨(R u7 Z704 7),Z3868,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1387,Z1905,Z2662⟩⟩,⟨⟨⟨Z189,Z2823,Z189,Z189⟩,⟨Z926,Z3978,Z926,Z926⟩,Z1519,(R (R (R Z2195 u44 44) u59 59) u171 171)⟩,⟨⟨(R u42 Z425 42),(R u122 Z3202 122),(R u42 Z425 42),(R u42 Z425 42)⟩,⟨(R u6 Z1063 6),Z4046,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1636 u128 128),(R Z2380 u106 106)⟩,⟨⟨Z576,Z3491,Z576,Z576⟩,⟨(R u57 Z1234 57),Z4125,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R (R Z1820 u44 44) u164 164),(R u57 Z2502 57)⟩,⟨⟨Z746,Z3910,Z746,Z746⟩,Z1409,(R u70 Z1949 70),Z2688⟩⟩,⟨⟨⟨(R u70 Z275 70),Z2847,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z972 u148 148),Z3996,(R Z972 u148 148),(R Z972 u148 148)⟩,Z1539,Z2259⟩,⟨⟨Z477,(R u64 Z3265 64),Z477,Z477⟩,⟨(R u70 Z1100 70),Z4063,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R (R Z1687 u105 105) u113 113),Z2401⟩,⟨⟨Z616,Z3602,Z616,Z616⟩,⟨(R u122 Z1314 122),Z4141,(R u122 Z1314 122),(R u122 Z1314 122)⟩,Z1838,(R u122 Z2578 122)⟩,⟨⟨Z789,Z3928,Z789,Z789⟩,Z1427,(R u71 Z1994 71),Z2710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2770,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z856,Z3948,Z856,Z856⟩,Z1481,Z2054⟩,⟨⟨(R u71 Z311 71),(R Z2907 u128 128),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z998,Z4016,Z998,Z998⟩,Z1569,Z2317⟩,⟨⟨Z519,Z3351,Z519,Z519⟩,⟨(R u71 Z1153 71),Z4085,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1745 u106 106),Z2432⟩,⟨⟨(R u70 Z673 70),Z3756,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1375,Z4161,Z1375,Z1375⟩,Z1881,(R Z2643 u113 113)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2793,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z895,Z3966,Z895,Z895⟩,Z1502,(R u42 Z2126 42)⟩,⟨⟨(R u1 Z376 1),Z3052,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1035,Z4033,Z1035,Z1035⟩,Z1614,(R u42 Z2342 42)⟩,⟨⟨Z560,Z3417,Z560,Z560⟩,⟨Z1207,Z4103,Z1207,Z1207⟩,Z1778,Z2479⟩,⟨⟨(R u71 Z717 71),Z3898,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1391,(R u6 Z1920 6),Z2675⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2834,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z933,Z3982,Z933,Z933⟩,Z1525,Z2205⟩,⟨⟨(R u42 Z437 42),(R u64 Z3219 64),(R u42 Z437 42),(R u42 Z437 42)⟩,⟨(R u6 Z1073 6),Z4050,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1640,Z2385⟩,⟨⟨Z580,Z3521,Z580,Z580⟩,⟨Z1271,Z4129,Z1271,Z1271⟩,(R (R Z1825 u44 44) u164 164),Z2541⟩,⟨⟨Z761,Z3914,Z761,Z761⟩,Z1413,Z1958,Z2692⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2854,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z976 u148 148),Z4000,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1544,Z2269⟩,⟨⟨Z484,(R u64 Z3271 64),Z484,Z484⟩,⟨Z1110,Z4068,Z1110,Z1110⟩,(R u42 Z1698 42),Z2410⟩,⟨⟨Z625,Z3632,Z625,Z625⟩,⟨Z1336,Z4145,Z1336,Z1336⟩,Z1844,(R u122 Z2585 122)⟩,⟨⟨(R u1 Z798 1),(R Z3932 u56 56),(R u1 Z798 1),(R u1 Z798 1)⟩,Z1439,(R u71 Z2002 71),(R (R Z2725 u61 61) u181 181)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z2747 u113 113) u125 125),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z811 1),Z3937,(R u1 Z811 1),(R u1 Z811 1)⟩,(R (R Z1453 u61 61) u157 157),Z2016⟩,⟨⟨(R u7 Z293 7),Z2886,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z982,Z4005,Z982,Z982⟩,Z1550,(R Z2275 u106 106)⟩,⟨⟨Z496,(R u64 Z3283 64),Z496,Z496⟩,⟨(R u7 Z1124 7),(R Z4073 u56 56),(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u42 Z1707 42),Z2415⟩,⟨⟨(R u6 Z642 6),Z3647,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R (R Z1347 u59 59) u155 155),Z4150,(R (R Z1347 u59 59) u155 155),(R (R Z1347 u59 59) u155 155)⟩,Z1850,Z2613⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2781,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z868,Z3953,Z868,Z868⟩,Z1487,(R u57 (R u42 Z2067 42) 57)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u57 Z2926 57),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1003,Z4022,Z1003,Z1003⟩,Z1575,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z527,Z3375,Z527,Z527⟩,⟨Z1174,Z4090,Z1174,Z1174⟩,Z1752,(R u64 Z2449 64)⟩,⟨⟨Z686,Z3817,Z686,Z686⟩,⟨Z1380,Z4166,Z1380,Z1380⟩,Z1890,Z2649⟩⟩,⟨⟨⟨Z141,Z2805,Z141,Z141⟩,⟨Z902,(R Z3971 u56 56),Z902,Z902⟩,Z1511,(R (R (R u42 Z2142 42) u58 58) u170 170)⟩,⟨⟨(R Z391 u137 137),(R (R Z3103 u123 123) u128 128),(R Z391 u137 137),(R Z391 u137 137)⟩,⟨Z1045,Z4039,Z1045,Z1045⟩,Z1621,Z2358⟩,⟨⟨Z567,Z3446,Z567,Z567⟩,⟨(R u57 Z1220 57),Z4108,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1789,(R Z2486 u128 128)⟩,⟨⟨(R u71 Z727 71),Z3903,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1402,(R u70 Z1935 70),Z2680⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2839,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z945,Z3987,Z945,Z945⟩,Z1532,(R Z2221 u123 123)⟩,⟨⟨Z453,Z3257,Z453,Z453⟩,⟨(R u70 Z1086 70),Z4056,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u1 Z1656 1),Z2392⟩,⟨⟨(R Z601 u5 5),Z3548,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R (R Z1292 u58 58) u154 154),Z4134,(R (R Z1292 u58 58) u154 154),(R (R Z1292 u58 58) u154 154)⟩,Z1830,Z2557⟩,⟨⟨Z775,Z3921,Z775,Z775⟩,Z1419,(R u7 Z1973 7),Z2697⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z2752 u113 113) u125 125),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z830 65),Z3941,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1462,Z2038⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z2892,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z987,Z4009,Z987,Z987⟩,Z1561,(R (R Z2299 u61 61) u173 173)⟩,⟨⟨Z504,Z3320,Z504,Z504⟩,⟨(R u71 Z1139 71),Z4077,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1722,Z2420⟩,⟨⟨(R u6 Z651 6),Z3665,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1356,(R Z4154 u56 56),Z1356,Z1356⟩,Z1866,(R (R Z2619 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2785,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z876,Z3959,Z876,Z876⟩,Z1492,(R u57 Z2076 57)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u122 (R u121 Z2973 121) 122),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1017,Z4026,Z1017,Z1017⟩,Z1581,(R u42 Z2334 42)⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3382,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,⟨Z1193,Z4095,Z1193,Z1193⟩,Z1768,Z2465⟩,⟨⟨(R u7 Z700 7),Z3825,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1384,(R Z1901 u69 69),Z2656⟩⟩,⟨⟨⟨Z164,Z2819,Z164,Z164⟩,⟨Z913,Z3975,Z913,Z913⟩,Z1516,(R (R (R Z2191 u44 44) u59 59) u171 171)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3178,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R Z1054 u69 69),Z4043,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1630,Z2369⟩,⟨⟨Z572,Z3472,Z572,Z572⟩,⟨(R u57 Z1229 57),Z4112,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1798,(R u57 Z2496 57)⟩,⟨⟨Z735,Z3907,Z735,Z735⟩,Z1406,(R u70 Z1944 70),Z2684⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2844,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z951,Z3991,Z951,Z951⟩,Z1536,Z2256⟩,⟨⟨(R Z473 u106 106),(R (R Z3261 u125 125) u128 128),(R Z473 u106 106),(R Z473 u106 106)⟩,⟨(R u70 Z1095 70),Z4060,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u65 Z1670 65),Z2396⟩,⟨⟨Z610,Z3581,Z610,Z610⟩,⟨(R u122 Z1308 122),Z4138,(R u122 Z1308 122),(R u122 Z1308 122)⟩,Z1834,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z784,Z3925,Z784,Z784⟩,Z1423,(R u71 Z1988 71),Z2704⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2760,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z849,Z3945,Z849,Z849⟩,(R Z1478 u125 125),Z2048⟩,⟨⟨(R u71 Z308 71),Z2901,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z994,Z4013,Z994,Z994⟩,Z1565,Z2304⟩,⟨⟨Z512,Z3325,Z512,Z512⟩,⟨(R u71 Z1148 71),Z4082,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1742,Z2425⟩,⟨⟨(R u70 Z667 70),Z3696,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R (R Z1372 u89 89) u123 123),(R Z4158 u56 56),(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R Z1876 u5 5),Z2639⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2790,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z886,Z3963,Z886,Z886⟩,Z1497,(R u57 Z2083 57)⟩,⟨⟨Z368,(R u122 (R u121 Z2979 121) 122),Z368,Z368⟩,⟨(R Z1027 u5 5),Z4030,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1587,Z2339⟩,⟨⟨Z557,Z3388,Z557,Z557⟩,⟨Z1200,Z4099,Z1200,Z1200⟩,Z1774,Z2472⟩,⟨⟨(R u7 Z706 7),Z3895,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1388,(R u6 Z1912 6),Z2663⟩⟩,⟨⟨⟨Z190,Z2824,Z190,Z190⟩,⟨Z928,Z3979,Z928,Z928⟩,Z1520,(R (R Z2196 u59 59) u171 171)⟩,⟨⟨(R u42 Z431 42),(R u122 Z3203 122),(R u42 Z431 42),(R u42 Z431 42)⟩,⟨(R u6 Z1067 6),Z4047,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R Z1637 u128 128),(R Z2381 u106 106)⟩,⟨⟨Z577,Z3495,Z577,Z577⟩,⟨(R u57 Z1235 57),Z4126,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R (R Z1821 u44 44) u164 164),(R u57 Z2503 57)⟩,⟨⟨Z751,Z3911,Z751,Z751⟩,Z1410,(R u70 Z1950 70),Z2689⟩⟩,⟨⟨⟨(R u70 Z276 70),Z2849,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z973 u148 148),Z3997,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1540,Z2266⟩,⟨⟨Z478,(R u64 Z3267 64),Z478,Z478⟩,⟨(R u70 Z1102 70),Z4064,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1693,Z2404⟩,⟨⟨Z618,Z3603,Z618,Z618⟩,⟨(R u122 Z1315 122),Z4142,(R u122 Z1315 122),(R u122 Z1315 122)⟩,Z1839,(R u122 Z2581 122)⟩,⟨⟨Z790,Z3929,Z790,Z790⟩,Z1428,(R u71 Z1997 71),Z2719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2771,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z858,Z3949,Z858,Z858⟩,Z1482,Z2059⟩,⟨⟨(R u71 Z312 71),Z2908,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z999,Z4017,Z999,Z999⟩,Z1570,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z521,Z3352,Z521,Z521⟩,⟨(R u71 Z1155 71),(R Z4086 u56 56),(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1746,Z2433⟩,⟨⟨(R u70 Z674 70),Z3757,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1376,(R Z4162 u56 56),Z1376,Z1376⟩,Z1883,(R (R Z2644 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2794,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z896,Z3967,Z896,Z896⟩,Z1505,(R u42 Z2135 42)⟩,⟨⟨(R u1 Z379 1),(R u64 Z3070 64),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1037,Z4034,Z1037,Z1037⟩,Z1615,(R u42 Z2346 42)⟩,⟨⟨Z561,Z3424,Z561,Z561⟩,⟨Z1210,Z4104,Z1210,Z1210⟩,Z1780,(R Z2482 u128 128)⟩,⟨⟨(R u71 Z720 71),Z3899,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1393,(R u6 Z1921 6),Z2676⟩⟩,⟨⟨⟨(R u6 Z258 6),Z2835,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z935,Z3983,Z935,Z935⟩,Z1526,Z2214⟩,⟨⟨(R u42 Z440 42),(R u64 Z3220 64),(R u42 Z440 42),(R u42 Z440 42)⟩,⟨(R u6 Z1074 6),Z4051,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u1 Z1644 1),Z2387⟩,⟨⟨Z586,Z3522,Z586,Z586⟩,⟨Z1275,Z4130,Z1275,Z1275⟩,Z1826,Z2545⟩,⟨⟨Z763,Z3915,Z763,Z763⟩,Z1414,(R u7 Z1965 7),Z2693⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2855,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z977 u148 148),Z4001,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1545,(R Z2270 u106 106)⟩,⟨⟨Z486,(R u64 Z3274 64),Z486,Z486⟩,⟨(R u7 Z1116 7),Z4069,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1699,Z2411⟩,⟨⟨(R Z627 u69 69),Z3641,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1339,Z4146,Z1339,Z1339⟩,Z1846,Z2586⟩,⟨⟨(R u1 Z800 1),Z3933,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1440,(R u71 Z2003 71),(R (R Z2726 u61 61) u181 181)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z2748 u113 113) u125 125),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z814 u145 145),Z3938,(R Z814 u145 145),(R Z814 u145 145)⟩,(R (R Z1454 u61 61) u157 157),Z2022⟩,⟨⟨(R u7 Z294 7),Z2888,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z983,Z4006,Z983,Z983⟩,Z1552,Z2276⟩,⟨⟨Z500,Z3317,Z500,Z500⟩,⟨(R u7 Z1127 7),Z4074,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u42 Z1710 42),Z2416⟩,⟨⟨(R u6 Z647 6),Z3651,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R (R Z1348 u59 59) u155 155),Z4151,(R (R Z1348 u59 59) u155 155),(R (R Z1348 u59 59) u155 155)⟩,Z1851,(R (R Z2615 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2782,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z872,Z3954,Z872,Z872⟩,Z1488,(R u57 (R u42 Z2070 42) 57)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u57 Z2927 57),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1004,Z4023,Z1004,Z1004⟩,Z1576,Z2329⟩,⟨⟨Z533,Z3376,Z533,Z533⟩,⟨(R Z1187 u56 56),Z4092,(R Z1187 u56 56),(R Z1187 u56 56)⟩,Z1754,(R (R Z2457 u44 44) u176 176)⟩,⟨⟨(R u7 Z691 7),Z3818,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1381,Z4167,Z1381,Z1381⟩,Z1892,Z2650⟩⟩,⟨⟨⟨Z161,Z2806,Z161,Z161⟩,⟨Z903,(R Z3972 u56 56),Z903,Z903⟩,Z1512,(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170)⟩,⟨⟨(R u65 Z396 65),Z3158,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1048,Z4040,Z1048,Z1048⟩,Z1624,Z2359⟩,⟨⟨Z568,Z3469,Z568,Z568⟩,⟨(R u57 Z1223 57),(R Z4109 u56 56),(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1794,(R Z2487 u128 128)⟩,⟨⟨(R u71 Z729 71),Z3904,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1403,(R u70 Z1938 70),Z2681⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2840,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z947,Z3988,Z947,Z947⟩,Z1533,(R (R Z2222 u105 105) u123 123)⟩,⟨⟨Z459,(R (R (R Z3258 u123 123) u125 125) u128 128),Z459,Z459⟩,⟨(R u70 Z1089 70),Z4057,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u1 Z1658 1),Z2393⟩,⟨⟨(R Z602 u5 5),Z3550,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R (R Z1293 u58 58) u154 154),Z4135,(R (R Z1293 u58 58) u154 154),(R (R Z1293 u58 58) u154 154)⟩,Z1831,Z2560⟩,⟨⟨Z777,Z3922,Z777,Z777⟩,Z1420,(R u7 Z1976 7),Z2699⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2753,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z840 u89 89) u113 113),Z3942,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1468,Z2042⟩,⟨⟨(R u71 Z301 71),Z2895,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z988,Z4010,Z988,Z988⟩,Z1562,(R (R Z2300 u61 61) u173 173)⟩,⟨⟨Z506,Z3321,Z506,Z506⟩,⟨(R u71 Z1142 71),Z4078,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1725,Z2421⟩,⟨⟨(R u6 Z653 6),Z3670,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1365,Z4155,Z1365,Z1365⟩,Z1869,(R (R Z2620 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2786,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z880,Z3960,Z880,Z880⟩,Z1493,(R u57 Z2078 57)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u122 (R u121 Z2974 121) 122),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1019,Z4027,Z1019,Z1019⟩,Z1584,(R u42 Z2335 42)⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3384,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,⟨Z1194,Z4096,Z1194,Z1194⟩,Z1769,Z2466⟩,⟨⟨(R u7 Z701 7),Z3854,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1385,(R Z1902 u69 69),Z2657⟩⟩,⟨⟨⟨Z187,Z2820,Z187,Z187⟩,⟨Z916,Z3976,Z916,Z916⟩,Z1517,(R (R (R Z2193 u44 44) u59 59) u171 171)⟩,⟨⟨Z421,(R (R (R Z3183 u58 58) u61 61) u190 190),Z421,Z421⟩,⟨Z1057,(R Z4044 u56 56),Z1057,Z1057⟩,Z1634,Z2371⟩,⟨⟨Z574,Z3488,Z574,Z574⟩,⟨(R u57 Z1231 57),Z4123,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1799,(R u57 Z2497 57)⟩,⟨⟨Z739,Z3908,Z739,Z739⟩,Z1407,(R u70 Z1946 70),Z2685⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2845,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z953,Z3992,Z953,Z953⟩,Z1537,Z2257⟩,⟨⟨Z474,(R (R Z3262 u123 123) u128 128),Z474,Z474⟩,⟨(R u70 Z1097 70),Z4061,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u65 Z1673 65),Z2398⟩,⟨⟨Z612,Z3598,Z612,Z612⟩,⟨Z1312,Z4139,Z1312,Z1312⟩,Z1835,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨Z786,Z3926,Z786,Z786⟩,Z1424,(R u71 Z1991 71),Z2706⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2761,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z850,Z3946,Z850,Z850⟩,(R (R Z1479 u89 89) u125 125),Z2049⟩,⟨⟨(R u71 Z309 71),Z2904,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z995,Z4014,Z995,Z995⟩,Z1566,Z2306⟩,⟨⟨Z513,Z3327,Z513,Z513⟩,⟨(R u71 Z1150 71),Z4083,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1743 u106 106),Z2427⟩,⟨⟨(R u70 Z668 70),Z3746,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R Z1373 u123 123),Z4159,(R Z1373 u123 123),(R Z1373 u123 123)⟩,Z1879,(R (R Z2641 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2791,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z892,Z3964,Z892,Z892⟩,Z1499,(R u42 Z2122 42)⟩,⟨⟨(R u1 Z370 1),(R u122 (R u121 Z2981 121) 122),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1032,Z4031,Z1032,Z1032⟩,(R u64 Z1597 64),(R u42 Z2340 42)⟩,⟨⟨Z558,Z3390,Z558,Z558⟩,⟨Z1202,Z4100,Z1202,Z1202⟩,Z1775,Z2474⟩,⟨⟨(R Z709 u143 143),Z3896,(R Z709 u143 143),(R Z709 u143 143)⟩,Z1389,(R u6 Z1915 6),Z2667⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z2830 u56 56),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z929,Z3980,Z929,Z929⟩,Z1522,Z2201⟩,⟨⟨Z433,(R (R Z3208 u125 125) u128 128),Z433,Z433⟩,⟨(R u6 Z1069 6),Z4048,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1638 u128 128),Z2382⟩,⟨⟨Z578,Z3517,Z578,Z578⟩,⟨Z1237,Z4127,Z1237,Z1237⟩,(R (R Z1823 u44 44) u164 164),(R u57 Z2505 57)⟩,⟨⟨Z752,Z3912,Z752,Z752⟩,Z1411,(R u70 Z1951 70),Z2690⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2850,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z974 u148 148),Z3998,(R Z974 u148 148),(R Z974 u148 148)⟩,Z1541,Z2267⟩,⟨⟨Z480,(R u64 Z3268 64),Z480,Z480⟩,⟨(R u70 Z1103 70),Z4065,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u42 Z1695 42),Z2406⟩,⟨⟨Z619,Z3611,Z619,Z619⟩,⟨(R Z1316 u89 89),(R Z4143 u56 56),(R Z1316 u89 89),(R Z1316 u89 89)⟩,Z1841,(R u122 Z2582 122)⟩,⟨⟨Z792,Z3930,Z792,Z792⟩,Z1430,(R u71 Z1999 71),(R (R Z2721 u61 61) u181 181)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z2776 u56 56),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z860,Z3950,Z860,Z860⟩,Z1483,Z2060⟩,⟨⟨(R u71 Z313 71),(R Z2909 u128 128),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1000,Z4018,Z1000,Z1000⟩,Z1571,(R Z2324 u105 105)⟩,⟨⟨Z522,Z3353,Z522,Z522⟩,⟨(R u71 Z1156 71),Z4087,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1748,Z2434⟩,⟨⟨(R u70 Z676 70),Z3810,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1377,(R Z4163 u56 56),Z1377,Z1377⟩,Z1884,(R Z2645 u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2800,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z897,Z3968,Z897,Z897⟩,Z1508,(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170)⟩,⟨⟨(R u1 Z383 1),(R u122 Z3092 122),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1039,Z4035,Z1039,Z1039⟩,Z1616,(R u42 Z2348 42)⟩,⟨⟨Z563,Z3427,Z563,Z563⟩,⟨Z1212,Z4105,Z1212,Z1212⟩,Z1783,Z2483⟩,⟨⟨(R u71 Z721 71),Z3900,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1394,(R u6 Z1923 6),Z2677⟩⟩,⟨⟨⟨(R u6 Z259 6),Z2836,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z937,Z3984,Z937,Z937⟩,Z1528,(R (R Z2217 u105 105) u123 123)⟩,⟨⟨Z442,(R u64 Z3221 64),Z442,Z442⟩,⟨(R u6 Z1076 6),Z4053,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u1 Z1647 1),Z2388⟩,⟨⟨Z590,Z3524,Z590,Z590⟩,⟨Z1277,Z4131,Z1277,Z1277⟩,Z1827,Z2547⟩,⟨⟨Z769,Z3916,Z769,Z769⟩,Z1416,(R u7 Z1967 7),Z2694⟩⟩,⟨⟨⟨(R u7 Z285 7),Z2856,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z978,Z4002,Z978,Z978⟩,Z1546,(R Z2271 u106 106)⟩,⟨⟨Z490,(R u64 Z3276 64),Z490,Z490⟩,⟨(R u7 Z1118 7),Z4070,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u42 Z1701 42),Z2412⟩,⟨⟨(R Z628 u69 69),Z3642,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R (R Z1344 u59 59) u155 155),Z4147,(R (R Z1344 u59 59) u155 155),(R (R Z1344 u59 59) u155 155)⟩,Z1847,(R u122 Z2587 122)⟩,⟨⟨(R u1 Z802 1),Z3934,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1442,(R u71 Z2004 71),Z2729⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z2750 u125 125),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z821 65),Z3939,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1456,(R Z2034 u56 56)⟩,⟨⟨(R u7 Z295 7),Z2889,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z984,(R Z4007 u56 56),Z984,Z984⟩,Z1553,Z2283⟩,⟨⟨Z501,Z3318,Z501,Z501⟩,⟨(R u7 Z1129 7),Z4075,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1716,Z2418⟩,⟨⟨(R u6 Z648 6),Z3661,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1353,Z4152,Z1353,Z1353⟩,Z1852,(R (R Z2616 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2783,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z873,Z3955,Z873,Z873⟩,Z1490,(R u57 (R u42 Z2072 42) 57)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u57 Z2928 57),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1008,Z4024,Z1008,Z1008⟩,Z1578,(R u42 Z2330 42)⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3378,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,⟨Z1190,Z4093,Z1190,Z1190⟩,Z1760,Z2462⟩,⟨⟨(R u7 Z695 7),Z3823,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1382,Z1895,Z2651⟩⟩,⟨⟨⟨Z162,Z2817,Z162,Z162⟩,⟨Z905,Z3973,Z905,Z905⟩,Z1513,Z2170⟩,⟨⟨(R u65 Z399 65),(R u64 Z3172 64),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1051 u69 69),Z4041,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1625,Z2363⟩,⟨⟨Z569,Z3470,Z569,Z569⟩,⟨(R u57 Z1225 57),Z4110,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1795,(R u57 Z2490 57)⟩,⟨⟨(R u71 Z730 71),Z3905,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1404,(R u70 Z1940 70),Z2682⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2841,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z949,Z3989,Z949,Z949⟩,Z1534,Z2254⟩,⟨⟨(R Z469 u106 106),(R (R (R Z3259 u123 123) u125 125) u128 128),(R Z469 u106 106),(R Z469 u106 106)⟩,⟨(R u70 Z1091 70),Z4058,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u1 Z1659 1),Z2394⟩,⟨⟨Z607,Z3553,Z607,Z607⟩,⟨(R (R Z1294 u58 58) u154 154),(R Z4136 u56 56),(R (R Z1294 u58 58) u154 154),(R (R Z1294 u58 58) u154 154)⟩,Z1832,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z778,Z3923,Z778,Z778⟩,Z1421,(R u7 Z1977 7),Z2700⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2758,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z845,Z3943,Z845,Z845⟩,(R (R Z1476 u89 89) u125 125),Z2043⟩,⟨⟨(R u71 Z302 71),Z2897,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z990,Z4011,Z990,Z990⟩,Z1563,(R (R Z2301 u61 61) u173 173)⟩,⟨⟨Z507,Z3323,Z507,Z507⟩,⟨(R u71 Z1144 71),Z4080,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1731,Z2422⟩,⟨⟨(R u70 Z661 70),Z3689,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R (R Z1370 u89 89) u123 123),Z4156,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R Z1874 u5 5),Z2627⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2787,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z882,Z3961,Z882,Z882⟩,Z1494,(R u57 Z2080 57)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u122 (R u121 Z2976 121) 122),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1022,(R Z4028 u56 56),Z1022,Z1022⟩,Z1585,(R u42 Z2336 42)⟩,⟨⟨Z554,Z3385,Z554,Z554⟩,⟨Z1196,Z4097,Z1196,Z1196⟩,Z1772,Z2468⟩,⟨⟨(R u7 Z703 7),Z3866,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1386,(R Z1904 u69 69),Z2661⟩⟩,⟨⟨⟨Z188,Z2821,Z188,Z188⟩,⟨Z925,Z3977,Z925,Z925⟩,Z1518,(R (R (R Z2194 u44 44) u59 59) u171 171)⟩,⟨⟨Z424,(R u122 Z3201 122),Z424,Z424⟩,⟨(R u6 Z1060 6),Z4045,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R Z1635 u128 128),(R Z2377 u106 106)⟩,⟨⟨Z575,Z3489,Z575,Z575⟩,⟨(R u57 Z1232 57),Z4124,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1806,(R u57 Z2499 57)⟩,⟨⟨Z745,Z3909,Z745,Z745⟩,Z1408,(R u70 Z1947 70),Z2686⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2846,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z954,Z3995,Z954,Z954⟩,Z1538,Z2258⟩,⟨⟨Z475,(R (R Z3263 u123 123) u125 125),Z475,Z475⟩,⟨(R u70 Z1099 70),Z4062,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u65 Z1679 65),Z2399⟩,⟨⟨Z613,Z3601,Z613,Z613⟩,⟨(R u122 Z1313 122),Z4140,(R u122 Z1313 122),(R u122 Z1313 122)⟩,Z1837,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z787,Z3927,Z787,Z787⟩,Z1425,(R u71 Z1993 71),Z2707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2762,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z854,Z3947,Z854,Z854⟩,(R (R Z1480 u89 89) u125 125),Z2051⟩,⟨⟨(R u71 Z310 71),(R Z2906 u128 128),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z996,Z4015,Z996,Z996⟩,Z1567,Z2311⟩,⟨⟨Z516,Z3328,Z516,Z516⟩,⟨(R u71 Z1152 71),Z4084,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1744 u106 106),Z2430⟩,⟨⟨(R u70 Z670 70),Z3749,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R (R Z1374 u89 89) u123 123),Z4160,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,Z1880,(R (R Z2642 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2792,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z894,Z3965,Z894,Z894⟩,Z1500,(R u42 Z2124 42)⟩,⟨⟨(R u1 Z373 1),(R u122 (R Z2998 u106 106) 122),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1034,Z4032,Z1034,Z1034⟩,(R Z1608 u160 160),(R u42 Z2341 42)⟩,⟨⟨Z559,Z3412,Z559,Z559⟩,⟨Z1204,Z4101,Z1204,Z1204⟩,Z1777,Z2476⟩,⟨⟨(R u71 Z714 71),Z3897,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1390,(R u6 Z1918 6),Z2674⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2833,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z931,Z3981,Z931,Z931⟩,Z1523,Z2203⟩,⟨⟨(R u42 Z434 42),Z3211,(R u42 Z434 42),(R u42 Z434 42)⟩,⟨(R u6 Z1071 6),Z4049,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R Z1639 u128 128),Z2383⟩,⟨⟨Z579,Z3519,Z579,Z579⟩,⟨Z1269,(R Z4128 u56 56),Z1269,Z1269⟩,(R (R Z1824 u44 44) u164 164),(R u57 Z2506 57)⟩,⟨⟨Z758,Z3913,Z758,Z758⟩,Z1412,Z1952,Z2691⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2853,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z975 u148 148),Z3999,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1543,Z2268⟩,⟨⟨Z481,(R u64 Z3270 64),Z481,Z481⟩,⟨Z1105,Z4067,Z1105,Z1105⟩,Z1696,Z2409⟩,⟨⟨Z622,Z3613,Z622,Z622⟩,⟨Z1322,Z4144,Z1322,Z1322⟩,Z1842,Z2583⟩,⟨⟨(R u1 Z795 1),(R Z3931 u56 56),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1434,(R u71 Z2000 71),(R (R Z2722 u61 61) u181 181)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z2777 u56 56),Z35,Z35⟩,⟨Z863,Z3951,Z863,Z863⟩,Z1485,Z2061⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z2910 u128 128),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1001,Z4019,Z1001,Z1001⟩,Z1572,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z525,Z3372,Z525,Z525⟩,⟨Z1158,Z4088,Z1158,Z1158⟩,Z1749,Z2435⟩,⟨⟨(R u70 Z677 70),Z3813,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1378,(R Z4164 u56 56),Z1378,Z1378⟩,Z1886,(R (R Z2646 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2801,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z898,Z3969,Z898,Z898⟩,Z1509,(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170)⟩,⟨⟨(R u1 Z385 1),(R u122 Z3093 122),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1041,Z4036,Z1041,Z1041⟩,Z1618,Z2353⟩,⟨⟨Z564,Z3441,Z564,Z564⟩,⟨Z1213,Z4106,Z1213,Z1213⟩,Z1784,(R Z2484 u128 128)⟩,⟨⟨(R u71 Z723 71),Z3901,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1395,(R u6 Z1924 6),Z2678⟩⟩,⟨⟨⟨(R u6 Z260 6),Z2837,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z939,Z3985,Z939,Z939⟩,Z1529,(R (R Z2219 u105 105) u123 123)⟩,⟨⟨Z448,Z3231,Z448,Z448⟩,⟨(R u6 Z1077 6),Z4054,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u1 Z1649 1),Z2389⟩,⟨⟨Z596,Z3545,Z596,Z596⟩,⟨Z1286,Z4132,Z1286,Z1286⟩,Z1828,Z2548⟩,⟨⟨Z771,Z3919,Z771,Z771⟩,Z1417,(R u7 Z1968 7),Z2695⟩⟩,⟨⟨⟨(R u7 Z286 7),Z2857,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z979,Z4003,Z979,Z979⟩,Z1547,(R Z2272 u106 106)⟩,⟨⟨Z493,(R u64 Z3277 64),Z493,Z493⟩,⟨(R u7 Z1120 7),Z4071,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u42 Z1704 42),Z2413⟩,⟨⟨Z633,Z3644,Z633,Z633⟩,⟨(R (R Z1345 u59 59) u155 155),Z4148,(R (R Z1345 u59 59) u155 155),(R (R Z1345 u59 59) u155 155)⟩,Z1848,(R Z2590 u113 113)⟩,⟨⟨(R u1 Z804 1),Z3935,(R u1 Z804 1),(R u1 Z804 1)⟩,(R (R Z1450 u61 61) u157 157),Z2005,Z2736⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458786 ok2458786)
