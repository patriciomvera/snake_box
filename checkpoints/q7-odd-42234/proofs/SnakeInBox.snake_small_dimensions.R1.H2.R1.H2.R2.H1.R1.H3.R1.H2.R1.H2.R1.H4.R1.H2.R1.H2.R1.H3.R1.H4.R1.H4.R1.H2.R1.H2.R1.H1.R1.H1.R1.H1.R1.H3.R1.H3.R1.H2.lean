import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2471401 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3383707) (lf 155653) (lf 155653)) (node (lf 8486322024707362447494) (lf 16644104312) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 69823350956087) (lf 59930162520101)) (node (node (lf 1695903) (lf 3522869) (lf 1695903) (lf 1695903)) (node (lf 3288719399) (lf 126455112319016) (lf 3288719399) (lf 3288719399)) (lf 6644359235) (lf 1117024664621449384)) (node (node (lf 10404368998033204142098) (lf 3162467) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 846777897163456660) (lf 16912449608) (lf 846777897163456660) (lf 846777897163456660)) (lf 7449747535) (lf 140203773485231)) (node (node (lf 123708011454621) (lf 11274616837) (lf 123708011454621) (lf 123708011454621)) (lf 1531963) (lf 53332555817037) (lf 141304224522429))) (node (node (node (lf 1613957) (lf 3490067) (lf 1613957) (lf 1613957)) (node (lf 89464347826477860678565896) (lf 12886089792) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 140200686117047) (lf 61029808365607)) (node (node (lf 1220629) (lf 3211583) (lf 1220629) (lf 1220629)) (node (lf 12819226791) (lf 131953475846196) (lf 12819226791) (lf 12819226791)) (lf 56630151012419) (lf 13429734148748914294828)) (node (node (lf 85837127663781805736280084) (lf 3342701) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 855785096552431766) (lf 16643981402) (lf 855785096552431766) (lf 855785096552431766)) (lf 16040714439) (lf 13577312605488242360368)) (node (node (lf 93469629776035) (lf 15033171973) (lf 93469629776035) (lf 93469629776035)) (lf 104466155389082) (lf 139103322218701) (lf 14093884496544365527102))) (node (node (node (lf 368657) (lf 3408159) (lf 368657) (lf 368657)) (node (lf 96218878664867) (lf 16107315312) (lf 96218878664867) (lf 96218878664867)) (lf 1581121) (lf 57731273498697)) (node (node (lf 30238247673875) (lf 3342663) (lf 30238247673875) (lf 30238247673875)) (node (lf 132503030849705) (lf 139650191573046) (lf 132503030849705) (lf 132503030849705)) (lf 50033081294923) (lf 139104396091565)) (node (node (lf 6375612447) (lf 3375481) (lf 6375612447) (lf 6375612447)) (node (lf 31339638497305) (lf 15705358438) (lf 31339638497305) (lf 31339638497305)) (lf 1080978823360118928) (lf 8892402629997261095088)) (node (node (lf 125906229469349) (lf 139271) (lf 125906229469349) (lf 125906229469349)) (lf 68723570810925) (lf 17114603743) (lf 141304358969537))) (node (node (node (lf 918828892453732484) (lf 3424553) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 4094042157) (lf 125354526933016) (lf 4094042157) (lf 4094042157)) (lf 106115557171361) (lf 62129453998121)) (node (node (lf 3825410069) (lf 3211609) (lf 3825410069) (lf 3825410069)) (node (lf 3959840787) (lf 123158187999296) (lf 3959840787) (lf 3959840787)) (lf 7315628109) (lf 69826438291503)) (node (node (lf 14966841503) (lf 3383707) (lf 14966841503) (lf 14966841503)) (lf 101717107875993) (lf 8120868889) (lf 8523849851)) (node (node (lf 88858040197222780681601030) (lf 1105992) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 139101174472877) (lf 123710025113761) (lf 9482770506746634698944)))) (node (node (node (node (lf 9518817198302440767492) (lf 3195149) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 31338833174565) (lf 17046757502) (lf 31338833174565) (lf 31338833174565)) (lf 69823216705583) (lf 13134568224772871192612)) (node (node (lf 270353) (lf 3473719) (lf 270353) (lf 270353)) (node (lf 4228243499) (lf 138549740404776) (lf 4228243499) (lf 4228243499)) (lf 55530505150531) (lf 130857723322538)) (node (node (lf 12483543195) (lf 3391845) (lf 12483543195) (lf 12483543195)) (node (lf 30239992635415) (lf 15301640276) (lf 30239992635415) (lf 30239992635415)) (lf 6375989319) (lf 9372026984762365821102)) (node (node (lf 1335331) (lf 12214255621) (lf 1335331) (lf 1335331)) (lf 94905178124558541550665770) (lf 68725718605909) (lf 140754468700348))) (node (node (node (lf 319495) (lf 3277077) (lf 319495) (lf 319495)) (node (lf 128104447402121) (lf 1187924) (lf 128104447402121) (lf 128104447402121)) (lf 105015911309471) (lf 13208337187768711561254)) (node (node (lf 46731190509587) (lf 3375425) (lf 46731190509587) (lf 46731190509587)) (node (lf 35737416622121) (lf 102266795671606) (lf 35737416622121) (lf 35737416622121)) (lf 126457663250566) (lf 139104396091627)) (node (node (lf 14832345243) (lf 3375473) (lf 14832345243) (lf 14832345243)) (node (lf 31339772813353) (lf 126458870415456) (lf 31339772813353) (lf 31339772813353)) (lf 62127843434569) (lf 132507192107217)) (node (node (lf 29140078370853) (lf 15435874309) (lf 29140078370853) (lf 29140078370853)) (lf 35738222026781) (lf 138553499295900) (lf 140203773386943))) (node (node (node (lf 630813) (lf 3277089) (lf 630813) (lf 630813)) (node (lf 129205167038635) (lf 16912621692) (lf 129205167038635) (lf 129205167038635)) (lf 11806208975238779568176) (lf 62129454243881)) (node (node (lf 100615985504407) (lf 3195211) (lf 100615985504407) (lf 100615985504407)) (node (lf 132504104607913) (lf 12482986042) (lf 132504104607913) (lf 132504104607913)) (lf 129206509478091) (lf 9298240007368016167084)) (node (node (lf 6375596055) (lf 3473785) (lf 6375596055) (lf 6375596055)) (node (lf 66524816023593) (lf 139653412798566) (lf 66524816023593) (lf 66524816023593)) (lf 5704818709) (lf 1007715)) (node (node (lf 8412526037914533249156) (lf 10201653272) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 106115557187765) (lf 17114587343) (lf 141304224751857))) (node (node (node (lf 647175) (lf 3195179) (lf 647175) (lf 647175)) (node (lf 7315365933) (lf 136349643374616) (lf 7315365933) (lf 7315365933)) (lf 106115288670369) (lf 128108608659625)) (node (node (lf 6789122479188201341064) (lf 3391835) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 29140480991253) (lf 131954281152576) (lf 29140480991253) (lf 29140480991253)) (lf 15906480331) (lf 140203907735787)) (node (node (lf 53330676293663) (lf 3506559) (lf 53330676293663) (lf 53330676293663)) (lf 106115288703129) (lf 8120770585) (lf 8523833403)) (node (node (lf 100616656707747) (lf 1106010) (lf 100616656707747) (lf 100616656707747)) (lf 7084401006900703232156) (lf 1153045214564941984) (lf 3195139)))) (node (node (node (node (lf 1089541) (lf 3326221) (lf 1089541) (lf 1089541)) (node (lf 57727649128485) (lf 11275477032) (lf 57727649128485) (lf 57727649128485)) (lf 96111964126363120197550110) (lf 129757943210180)) (node (node (lf 1319057) (lf 3391803) (lf 1319057) (lf 1319057)) (node (lf 7449600047) (lf 105565196386356) (lf 7449600047) (lf 7449600047)) (lf 55531042086981) (lf 1941613)) (node (node (lf 4093878299) (lf 3539301) (lf 4093878299) (lf 4093878299)) (node (lf 11437233557518980268054) (lf 16643981396) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 14027448523) (lf 62129856946225)) (node (node (lf 6644080675) (lf 12885426181) (lf 6644080675) (lf 6644080675)) (lf 94905178124557991190806554) (lf 53332555767885) (lf 2089087))) (node (node (node (lf 1368199) (lf 3277079) (lf 1368199) (lf 1368199)) (node (lf 8560118009301034123428) (lf 15033573472) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 140200551833775) (lf 131407143297191)) (node (node (lf 46732801155093) (lf 3522881) (lf 46732801155093) (lf 46732801155093)) (node (lf 62125695672361) (lf 12214550582) (lf 62125695672361) (lf 62125695672361)) (lf 5436416071) (lf 130307900350669)) (node (node (lf 12684861589) (lf 3482023) (lf 12684861589) (lf 12684861589)) (node (lf 35737953558553) (lf 138553498501216) (lf 35737953558553) (lf 35737953558553)) (lf 62128917192777) (lf 141303419347177)) (node (node (lf 88253503491431971867082756) (lf 16107044869) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 68723570860085) (lf 69825498701915) (lf 1153061708313116862))) (node (node (node (lf 1417361) (lf 3227941) (lf 1417361) (lf 1417361)) (node (lf 129205167022243) (lf 98966247473176) (lf 129205167022243) (lf 129205167022243)) (lf 11806208974138999439392) (lf 66528037642341)) (node (node (lf 819742003801809030) (lf 3178833) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 3691421747) (lf 15704997946) (lf 3691421747) (lf 3691421747)) (lf 5436448843) (lf 9298240007367613317292)) (node (node (lf 10805829783) (lf 3375485) (lf 10805829783) (lf 10805829783)) (node (lf 94300641436780481776779288) (lf 17047568510) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (lf 1630359) (lf 2039929)) (node (node (lf 30239321546787) (lf 12080701492) (lf 30239321546787) (lf 30239321546787)) (lf 103916399665325) (lf 53332690051153) (lf 141304224686273))) (node (node (node (lf 9961593105864873607174) (lf 3178801) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 15906218155) (lf 100066832859176) (lf 15906218155) (lf 15906218155)) (lf 9445602264933595545760) (lf 136905372803301)) (node (node (lf 828750302635278472) (lf 3318163) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 11363446580124630417428) (lf 688200) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 14832738501) (lf 132507192058063)) (node (node (lf 87045020344130017658339344) (lf 1089543) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 136901614280857) (lf 52233044189211) (lf 1711436586065690716)) (node (node (lf 127005875314855) (lf 15301927012) (lf 127005875314855) (lf 127005875314855)) (lf 9298010295745849426076) (lf 6913040483) (lf 3293443)))) (node (node (node (node (lf 565253) (lf 3260687) (lf 565253) (lf 565253)) (node (lf 89464347826477860678582308) (lf 12215001142) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 106115691405471) (lf 1892455)) (node (node (lf 1812111379) (lf 3195197) (lf 1812111379) (lf 1812111379)) (node (lf 16040468655) (lf 123157382692916) (lf 16040468655) (lf 16040468655)) (lf 15302434948) (lf 68727060930637)) (node (node (lf 6241394717) (lf 3457383) (lf 6241394717) (lf 6241394717)) (node (lf 105015642742935) (lf 15301640282) (lf 105015642742935) (lf 105015642742935)) (lf 13893198023) (lf 13577312605488510992464)) (node (node (lf 6644129827) (lf 688133) (lf 6644129827) (lf 6644129827)) (lf 104466222637226) (lf 68725987057693) (lf 1720444884832075838))) (node (node (node (lf 79791760533807327459983364) (lf 3244315) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8560118009301034107016) (lf 15436226662) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 9371810785588751548574) (lf 130857387475110)) (node (node (lf 99516339658901) (lf 3293509) (lf 99516339658901) (lf 99516339658901)) (node (lf 91882494582086001678942224) (lf 15704965174) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 44535120437257) (lf 139104396091621)) (node (node (lf 1302559) (lf 3424627) (lf 1302559) (lf 1302559)) (node (lf 66524279136281) (lf 131956697071716) (lf 66524279136281) (lf 66524279136281)) (lf 132505178595533) (lf 141303419314385)) (node (node (lf 99517145063587) (lf 16912449541) (lf 99517145063587) (lf 99517145063587)) (lf 35738221977629) (lf 69825364451407) (lf 141304359002337))) (node (node (node (lf 1679493) (lf 3227943) (lf 1679493) (lf 1679493)) (node (lf 3020251173) (lf 10201137176) (lf 3020251173) (lf 3020251173)) (lf 106115691389089) (lf 66527500738601)) (node (node (lf 1677910037) (lf 3424597) (lf 1677910037) (lf 1677910037)) (node (lf 3959873587) (lf 139650460008506) (lf 3959873587) (lf 3959873587)) (lf 6241787981) (lf 62129856897071)) (node (node (lf 12819095707) (lf 3473789) (lf 12819095707) (lf 12819095707)) (node (lf 136901614297269) (lf 138555109113976) (lf 136901614297269) (lf 136901614297269)) (lf 8120967253) (lf 140754200363192)) (node (node (lf 56628540153895) (lf 12483354682) (lf 56628540153895) (lf 56628540153895)) (lf 139100906021021) (lf 6510321697) (lf 141303956119745))) (node (node (node (lf 1302663) (lf 3391797) (lf 1302663) (lf 1302663)) (node (lf 15906218149) (lf 11274977320) (lf 15906218149) (lf 15906218149)) (lf 4765294659) (lf 1117024664621465828)) (node (node (lf 50031738724379) (lf 3440993) (lf 50031738724379) (lf 50031738724379)) (node (lf 103366442524836) (lf 15435874376) (lf 103366442524836) (lf 103366442524836)) (lf 1695823) (lf 140203773485287)) (node (node (lf 123705863954585) (lf 1089553) (lf 123705863954585) (lf 123705863954585)) (lf 136901614182553) (lf 12765696388745191309338) (lf 14020088513050138345532)) (node (node (lf 127005875364007) (lf 1917063) (lf 127005875364007) (lf 127005875364007)) (lf 35738356244511) (lf 6913024035) (lf 3449251))))) (node (node (node (node (node (lf 286727) (lf 3211529) (lf 286727) (lf 286727)) (node (lf 8486322024707295297670) (lf 16912449543) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 69823350956079) (lf 13134568226422340206660)) (node (node (lf 1695919) (lf 3359031) (lf 1695919) (lf 1695919)) (node (lf 4228259887) (lf 15704850472) (lf 4228259887) (lf 4228259887)) (lf 6644392003) (lf 131407546245323)) (node (node (lf 102815008792731) (lf 3228003) (lf 102815008792731) (lf 102815008792731)) (node (lf 1499191) (lf 17046683720) (lf 1499191) (lf 1499191)) (lf 5302214727) (lf 140203773452495)) (node (node (lf 123708011454617) (lf 11275378728) (lf 123708011454617) (lf 123708011454617)) (lf 34638710399003) (lf 68725987057755) (lf 139104127525053))) (node (node (node (lf 1105927) (lf 3178773) (lf 1105927) (lf 1105927)) (node (lf 101716168335525) (lf 589841) (lf 101716168335525) (lf 101716168335525)) (lf 140200686117039) (lf 61029808136231)) (node (node (lf 29138736029715) (lf 3277119) (lf 29138736029715) (lf 29138736029715)) (node (lf 16040452263) (lf 136351522422836) (lf 16040452263) (lf 16040452263)) (lf 12027628456416746422278) (lf 13429788193594314162220)) (node (node (lf 10805813403) (lf 3285391) (lf 10805813403) (lf 10805813403)) (node (lf 104465886920854) (lf 16912449626) (lf 104465886920854) (lf 104465886920854)) (lf 16040845519) (lf 13577312604388730732592)) (node (node (lf 1351717) (lf 15033475168) (lf 1351717) (lf 1351717)) (lf 1548349) (lf 139103322218653) (lf 141304358887647))) (node (node (node (lf 630801) (lf 3178785) (lf 630801) (lf 630801)) (node (lf 129204361732267) (lf 16643981329) (lf 129204361732267) (lf 129204361732267)) (lf 35738356260913) (lf 57731273498665)) (node (node (lf 30238650343447) (lf 3375433) (lf 30238650343447) (lf 30238650343447)) (node (lf 132504104607919) (lf 105565599039546) (lf 132504104607919) (lf 132504104607919)) (lf 50032947060803) (lf 139104127590605)) (node (node (lf 4228112411) (lf 3408249) (lf 4228112411) (lf 4228112411)) (node (lf 66524279119913) (lf 131956831289446) (lf 66524279119913) (lf 66524279119913)) (lf 1080987069898670224) (lf 9445818464107209818288)) (node (node (lf 125906229502117) (lf 1105937) (lf 125906229502117) (lf 125906229502117)) (lf 68723570810909) (lf 15101321375) (lf 141304358904033))) (node (node (node (lf 253969) (lf 3457321) (lf 253969) (lf 253969)) (node (lf 7315267629) (lf 126454038577176) (lf 7315267629) (lf 7315267629)) (lf 141300197728441) (lf 66527500509225)) (node (node (lf 84626873552489231146975240) (lf 3277145) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1482805) (lf 125357211287616) (lf 1482805) (lf 1482805)) (lf 14027432139) (lf 13503521126143398363182)) (node (node (lf 8191210140627843104918) (lf 3408255) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 136901614297257) (lf 8120967241) (lf 8389615707)) (node (node (lf 88859811084653856798556166) (lf 688135) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 139101174472861) (lf 141302345490593) (lf 9482761497348356702400)))) (node (node (node (node (lf 1335429) (lf 3244301) (lf 1335429) (lf 1335429)) (node (lf 57727112241189) (lf 10200743953) (lf 57727112241189) (lf 57727112241189)) (lf 69823216705567) (lf 13134568226422339960868)) (node (node (lf 401425) (lf 3522871) (lf 401425) (lf 401425)) (node (lf 7449468971) (lf 139649252048936) (lf 7449468971) (lf 7449468971)) (lf 55531042021443) (lf 1071986469458493610)) (node (node (lf 1286173) (lf 3424613) (lf 1286173) (lf 1286173)) (node (lf 34638307581975) (lf 15435874388) (lf 34638307581975) (lf 34638307581975)) (lf 7449731143) (lf 9372026984762097385646)) (node (node (lf 2617548835) (lf 12214902838) (lf 2617548835) (lf 2617548835)) (lf 94905178124558541550665754) (lf 51133398294557) (lf 1153060608667254972))) (node (node (node (lf 581639) (lf 3162391) (lf 581639) (lf 581639)) (node (lf 128105521160357) (lf 737297) (lf 128105521160357) (lf 128105521160357)) (lf 140200551866551) (lf 13208364209916567142438)) (node (node (lf 46732801122323) (lf 3408193) (lf 46732801122323) (lf 46732801122323)) (node (lf 62125695688745) (lf 105565330604086) (lf 62125695688745) (lf 62125695688745)) (lf 44535120453701) (lf 132507057873101)) (node (node (lf 10805813397) (lf 3408241) (lf 10805813397) (lf 10805813397)) (node (lf 31339772813337) (lf 15705309280) (lf 31339772813337) (lf 31339772813337)) (lf 62128917192783) (lf 141303419363561)) (node (node (lf 55528357437477) (lf 15436128358) (lf 55528357437477) (lf 55528357437477)) (lf 68723839311931) (lf 138553297830044) (lf 140754603065566))) (node (node (node (lf 630829) (lf 3293473) (lf 630829) (lf 630829)) (node (lf 102816082649251) (lf 17046683665) (lf 102816082649251) (lf 102816082649251)) (lf 11806208975238779568160) (lf 66527500755017)) (node (node (lf 10671562903) (lf 3342667) (lf 10671562903) (lf 10671562903)) (node (lf 7084346957107568115856) (lf 123157785346106) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 13826097355) (lf 8855504637150434525356)) (node (node (lf 6375858207) (lf 3539321) (lf 6375858207) (lf 6375858207)) (node (lf 66524816023577) (lf 16108044400) (lf 66524816023577) (lf 66524816023577)) (lf 1531274456545656852) (lf 1007667)) (node (node (lf 8412526040113556504708) (lf 11274616839) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 106115557187757) (lf 17114587295) (lf 141304224751841))) (node (node (node (lf 385055) (lf 3244331) (lf 385055) (lf 385055)) (node (lf 11879686315) (lf 138548666662936) (lf 11879686315) (lf 11879686315)) (lf 141300197630113) (lf 136905372803303)) (node (node (lf 720660063086346376) (lf 3440987) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 31339638464533) (lf 136352327729216) (lf 31339638464533) (lf 31339638464533)) (lf 14027432133) (lf 132507192090831)) (node (node (lf 35736342732825) (lf 3539327) (lf 35736342732825) (lf 35736342732825)) (lf 136902151184565) (lf 1549304248150851608) (lf 8255135803)) (node (node (lf 127004935774371) (lf 15033171975) (lf 127004935774371) (lf 127004935774371)) (lf 9298023808194401697964) (lf 9445746397716005126304) (lf 3219847)))) (node (node (node (node (lf 73733) (lf 3162383) (lf 73733) (lf 73733)) (node (lf 57728185999397) (lf 12080021521) (lf 57728185999397) (lf 57728185999397)) (lf 96114251527134608856825886) (lf 129757943210148)) (node (node (lf 1450129) (lf 3440955) (lf 1450129) (lf 1450129)) (node (lf 11879702699) (lf 12080185396) (lf 11879702699) (lf 11879702699)) (lf 97926090784102505085681668) (lf 68727060930661)) (node (node (lf 6241361947) (lf 3359079) (lf 6241361947) (lf 6241361947)) (node (lf 11437260579666835849238) (lf 16912449620) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 14027448519) (lf 62129856913489)) (node (node (lf 2886000675) (lf 12885991488) (lf 2886000675) (lf 2886000675)) (lf 105016045559979) (lf 68725987057749) (lf 69827243532351))) (node (node (node (lf 1630343) (lf 3424537) (lf 1630343) (lf 1630343)) (node (lf 8560081976655523119240) (lf 15301640209) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 140200551833759) (lf 130857454854342)) (node (node (lf 46732801187861) (lf 3547567) (lf 46732801187861) (lf 46732801187861)) (node (lf 62126769446957) (lf 123157516910646) (lf 62126769446957) (lf 62126769446957)) (lf 44535120453641) (lf 130307900350637)) (node (node (lf 14832345237) (lf 3539313) (lf 14832345237) (lf 14832345237)) (node (lf 66524816023607) (lf 139653010145376) (lf 66524816023607) (lf 66524816023607)) (lf 101553310987325458780586000) (lf 132507057856721)) (node (node (lf 88255274378863047984037892) (lf 16107217008) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 68723570860077) (lf 53332690034719) (lf 140203706269886))) (node (node (node (lf 1679505) (lf 3309861) (lf 1679505) (lf 1679505)) (node (lf 837765199746654370) (lf 100065759117336) (lf 837765199746654370) (lf 837765199746654370)) (lf 106115691421881) (lf 62129454227529)) (node (node (lf 1253401) (lf 3211601) (lf 1253401) (lf 1253401)) (node (lf 3959857203) (lf 131953878499386) (lf 3959857203) (lf 3959857203)) (lf 5167996997) (lf 1957999)) (node (node (lf 12819112095) (lf 3391869) (lf 12819112095) (lf 12819112095)) (node (lf 106115288719541) (lf 136355548954736) (lf 106115288719541) (lf 106115288719541)) (lf 14966907031) (lf 206716307046456)) (node (node (lf 56627600613411) (lf 12214255623) (lf 56627600613411) (lf 56627600613411)) (lf 103916399665309) (lf 53332690051105) (lf 141304224555201))) (node (node (node (lf 1302673) (lf 3211569) (lf 1302673) (lf 1302673)) (node (lf 12685025453) (lf 102265856147496) (lf 12685025453) (lf 12685025453)) (lf 9445602264933595480224) (lf 132506789388457)) (node (node (lf 828750302635262088) (lf 3342687) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 11363464594523139899412) (lf 737352) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 15906480325) (lf 132507192058031)) (node (node (lf 87046200935750735069642768) (lf 1106053) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 106115288604825) (lf 12765696389844770185290) (lf 1711436586065690684)) (node (node (lf 100617059360931) (lf 15435874311) (lf 100617059360931) (lf 100617059360931)) (lf 9298023808193998979228) (lf 6778806339) (lf 3326211)))) (node (node (node (node (lf 1122437) (lf 3293455) (lf 1122437) (lf 1122437)) (node (lf 89464347790445215167578120) (lf 12482723857) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 140200686117051) (lf 57731273482279)) (node (node (lf 3422724115) (lf 3277117) (lf 3422724115) (lf 3422724115)) (node (lf 11745452199) (lf 125356405981236) (lf 11745452199) (lf 11745452199)) (lf 1630279) (lf 68727060930605)) (node (node (lf 4093878293) (lf 3539303) (lf 4093878293) (lf 4093878293)) (node (lf 104465954168998) (lf 15435874394) (lf 104465954168998) (lf 104465954168998)) (lf 14966972619) (lf 13577312605488510992432)) (node (node (lf 11208532131) (lf 1089620) (lf 11208532131) (lf 11208532131)) (lf 104466222637210) (lf 68725718556749) (lf 1720444884831944766))) (node (node (node (lf 684626317392527492) (lf 3277083) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1400875) (lf 1916945) (lf 1400875) (lf 1400875)) (lf 9371810785588751483038) (lf 1908841)) (node (node (lf 85772108734596) (lf 3342661) (lf 85772108734596) (lf 85772108734596)) (node (lf 91882494649641645491191824) (lf 131953610063926) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 5436416009) (lf 132507057823949)) (node (node (lf 2214846491) (lf 3473779) (lf 2214846491) (lf 2214846491)) (node (lf 35737953542185) (lf 136354743648356) (lf 35737953542185) (lf 35737953542185)) (lf 132506252353743) (lf 132506789224625)) (node (node (lf 125905424130211) (lf 16912523388) (lf 125905424130211) (lf 125905424130211)) (lf 68723839311925) (lf 69825364451359) (lf 141304359002305))) (node (node (node (lf 1417373) (lf 3309863) (lf 1417373) (lf 1417373)) (node (lf 4094009387) (lf 10201235480) (lf 4094009387) (lf 4094009387)) (lf 141300197744825) (lf 57731139051561)) (node (node (lf 2214797335) (lf 3473749) (lf 2214797335) (lf 2214797335)) (node (lf 3691405347) (lf 12885491776) (lf 3691405347) (lf 3691405347)) (lf 7315529805) (lf 69826572574799)) (node (node (lf 14966579355) (lf 3506557) (lf 14966579355) (lf 14966579355)) (node (lf 106115288719529) (lf 139654620758136) (lf 106115288719529) (lf 106115288719529)) (lf 6510256153) (lf 17181909176)) (node (node (lf 56628003266595) (lf 12885426183) (lf 56628003266595) (lf 56628003266595)) (lf 106115557138605) (lf 12986944728738600452128) (lf 141303419248833))) (node (node (node (lf 1433735) (lf 3424565) (lf 1433735) (lf 1433735)) (node (lf 15906349229) (lf 11275026472) (lf 15906349229) (lf 15906349229)) (lf 5033730115) (lf 1080992019110461608)) (node (node (lf 50031738740763) (lf 3490145) (lf 50031738740763) (lf 50031738740763)) (node (lf 103366442524820) (lf 1917000) (lf 103366442524820) (lf 103366442524820)) (lf 5436465227) (lf 131407411994831)) (node (node (lf 123708011454623) (lf 1187973) (lf 123708011454623) (lf 123708011454623)) (lf 7084382990303170461848) (lf 12765696389844702937114) (lf 1711436585126035516)) (node (node (lf 6715398561535624495238) (lf 16107044871) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 69823350956091) (lf 13060754226330580041762) (lf 3482023))))) (node (node (node (node (node (lf 286739) (lf 3227913) (lf 286739) (lf 286739)) (node (lf 1384489) (lf 16912539772) (lf 1384489) (lf 1384489)) (lf 69823350956063) (lf 13134568226422340206628)) (node (node (lf 927837191354318982) (lf 3408183) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7449485359) (lf 131952670539816) (lf 7449485359) (lf 7449485359)) (lf 1613893) (lf 131407546245291)) (node (node (lf 10604478619) (lf 3309923) (lf 10604478619) (lf 10604478619)) (node (lf 34638441930791) (lf 737364) (lf 34638441930791) (lf 34638441930791)) (lf 6375989323) (lf 140203773452463)) (node (node (lf 7084274890716363292816) (lf 12080021509) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 33539064487963) (lf 53332555816989) (lf 140754468831452))) (node (node (node (lf 73735) (lf 3195157) (lf 73735) (lf 73735)) (node (lf 128104984289447) (lf 1187912) (lf 128104984289447) (lf 128104984289447)) (lf 140200686117023) (lf 13208364209916567371846)) (node (node (lf 46730922074131) (lf 3309887) (lf 46730922074131) (lf 46730922074131)) (node (lf 16040583343) (lf 138550545711156) (lf 16040583343) (lf 16040583343)) (lf 12027736546106338197510) (lf 13429788191944442740780)) (node (node (lf 10537361557) (lf 3309935) (lf 10537361557) (lf 10537361557)) (node (lf 1515577) (lf 17046683738) (lf 1515577) (lf 1515577)) (lf 8781650092566125297862) (lf 132507192107241)) (node (node (lf 29139809902627) (lf 15301640197) (lf 29139809902627) (lf 29139809902627)) (lf 35738222026805) (lf 138553499295948) (lf 141304358887615))) (node (node (node (lf 237573) (lf 3211553) (lf 237573) (lf 237573)) (node (lf 102815948431523) (lf 16644186232) (lf 102815948431523) (lf 102815948431523)) (lf 35738356228145) (lf 66528037642343)) (node (node (lf 10256524826167014998022) (lf 3457353) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 106114751766697) (lf 12482838586) (lf 106114751766697) (lf 106114751766697)) (lf 50033081278531) (lf 139104127590573)) (node (node (lf 6375596059) (lf 3424633) (lf 6375596059) (lf 6375596059)) (node (lf 66524279119897) (lf 136354877866086) (lf 66524279119897) (lf 66524279119897)) (lf 6241820741) (lf 9445818464106941382832)) (node (node (lf 6641602578041397330052) (lf 1187975) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 95507501207548606221221916) (lf 140202833862863) (lf 141304358904001))) (node (node (node (lf 385041) (lf 3522857) (lf 385041) (lf 385041)) (node (lf 4094009381) (lf 15704719384) (lf 4094009381) (lf 4094009381)) (lf 141300197728433) (lf 132506789404901)) (node (node (lf 101715631349911) (lf 3293529) (lf 101715631349911) (lf 101715631349911)) (node (lf 31339638579237) (lf 126456722931776) (lf 31339638579237) (lf 31339638579237)) (lf 13758980293) (lf 13503584176538181550126)) (node (node (lf 1318945) (lf 3441023) (lf 1318945) (lf 1318945)) (lf 136901614297241) (lf 6510157849) (lf 8389615675)) (node (node (lf 88859811120685952352403462) (lf 1106004) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 139100905971885) (lf 1153045214564942032) (lf 3162371)))) (node (node (node (node (lf 1335431) (lf 3260685) (lf 1335431) (lf 1335431)) (node (lf 31339370061863) (lf 10201735192) (lf 31339370061863) (lf 31339370061863)) (lf 69823216672815) (lf 130307766132901)) (node (node (lf 663569) (lf 3178809) (lf 663569) (lf 663569)) (node (lf 4228243495) (lf 100067638165556) (lf 4228243495) (lf 4228243495)) (lf 55530505183301) (lf 129758144315562)) (node (node (lf 2214830107) (lf 3457381) (lf 2214830107) (lf 2214830107)) (node (lf 11437260579666835947558) (lf 1917012) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 7449862223) (lf 1974385)) (node (node (lf 2885984291) (lf 12482723845) (lf 2885984291) (lf 2885984291)) (lf 94905178124558541550600218) (lf 68725718605901) (lf 139104060407996))) (node (node (node (lf 1122439) (lf 3211543) (lf 1122439) (lf 1122439)) (node (lf 128104984289417) (lf 1187930) (lf 128104984289417) (lf 128104984289417)) (lf 140200551866543) (lf 131407277777095)) (node (node (lf 29139004497941) (lf 3440961) (lf 29139004497941) (lf 29139004497941)) (node (lf 62126769446959) (lf 12214403126) (lf 62126769446959) (lf 62126769446959)) (lf 4899528773) (lf 132507057873069)) (node (node (lf 12684894365) (lf 3441009) (lf 12684894365) (lf 12684894365)) (node (lf 66524279136309) (lf 131956428636256) (lf 66524279136309) (lf 66524279136309)) (lf 62127843418185) (lf 132507192074449)) (node (node (lf 55528894308389) (lf 1916933) (lf 55528894308389) (lf 55528894308389)) (lf 33539064504365) (lf 1826911) (lf 140754603065534))) (node (node (node (lf 9887797121271134814212) (lf 3178789) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 129204361715875) (lf 17046839422) (lf 129204361715875) (lf 129204361715875)) (lf 11806208975238779502624) (lf 66527500754985)) (node (node (lf 12282175639) (lf 3359055) (lf 12282175639) (lf 12282175639)) (node (lf 8855234388183685070992) (lf 125356808634426) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 15705161931) (lf 9298240007368015970476)) (node (node (lf 86441664369572614550798358) (lf 3187075) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 66524279021593) (lf 16644915320) (lf 66524279021593) (lf 66524279021593)) (lf 1827015) (lf 811059)) (node (node (lf 8412526040113757855876) (lf 11275395112) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 106115557187741) (lf 1144037465621381278) (lf 141304224751809))) (node (node (node (lf 647199) (lf 3260715) (lf 647199) (lf 647199)) (node (lf 11611234469) (lf 139648178307096) (lf 11611234469) (lf 11611234469)) (lf 7121298999747529801888) (lf 132506789404841)) (node (node (lf 828750302635278484) (lf 3277149) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 11363464596172608782372) (lf 138551351017536) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 14832771277) (lf 132507192090799)) (node (node (lf 53330676293661) (lf 57349) (lf 53330676293661) (lf 53330676293661)) (lf 101716973658265) (lf 1549304248956157976) (lf 2072701)) (node (node (lf 100617059377319) (lf 15033491552) (lf 100617059377319) (lf 100617059377319)) (lf 9298023808194401697948) (lf 1153045214564843680) (lf 3227907)))) (node (node (node (node (lf 172037) (lf 3211535) (lf 172037) (lf 172037)) (node (lf 57728186064937) (lf 12080783412) (lf 57728186064937) (lf 57728186064937)) (lf 106115691405495) (lf 127558718357668)) (node (node (lf 1712273) (lf 3522875) (lf 1712273) (lf 1712273)) (node (lf 11879702695) (lf 12080283700) (lf 11879702695) (lf 11879702695)) (lf 97926681079912863791333380) (lf 62129722662989)) (node (node (lf 2214830101) (lf 3408231) (lf 2214830101) (lf 2214830101)) (node (lf 11437260579116744491030) (lf 17046683732) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 14966989007) (lf 62129722695761)) (node (node (lf 3422871587) (lf 589829) (lf 3422871587) (lf 3422871587)) (lf 105016045559963) (lf 53332555767837) (lf 69826438225983))) (node (node (node (lf 40134926082057) (lf 3162395) (lf 40134926082057) (lf 40134926082057)) (node (lf 8560118005452542083208) (lf 15302008932) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 7084410014100092207262) (lf 130857454854310)) (node (node (lf 83417800140907063963435012) (lf 3195205) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 62126769446953) (lf 125356540198966) (lf 62126769446953) (lf 62126769446953)) (lf 4899528713) (lf 139104127639757)) (node (node (lf 14832607389) (lf 3359091) (lf 14832607389) (lf 14832607389)) (node (lf 31339772715033) (lf 126459138850916) (lf 31339772715033) (lf 31339772715033)) (lf 101553901283135817486237712) (lf 132507057856689)) (node (node (lf 88255274414894044026257412) (lf 16643981317) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 68723570860061) (lf 69825498701903) (lf 141304359002361))) (node (node (node (lf 1286277) (lf 3162407) (lf 1286277) (lf 1286277)) (node (lf 1053937981860438178) (lf 102264782405656) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 106115691421873) (lf 62129454227497)) (node (node (lf 18143619768341) (lf 3342673) (lf 18143619768341) (lf 18143619768341)) (node (lf 3557187619) (lf 136351925076026) (lf 3557187619) (lf 3557187619)) (lf 7315497035) (lf 69826572574823)) (node (node (lf 14966595743) (lf 3416479) (lf 14966595743) (lf 14966595743)) (node (lf 101717107974313) (lf 138554572243056) (lf 101717107974313) (lf 101717107974313)) (lf 14899789974) (lf 141303956185273)) (node (node (lf 30239724216359) (lf 12214919222) (lf 30239724216359) (lf 30239724216359)) (lf 139100906021045) (lf 6510338129) (lf 141303956250849))) (node (node (node (lf 1433745) (lf 3309873) (lf 1433745) (lf 1433745)) (node (lf 15906250925) (lf 105564391079976) (lf 15906250925) (lf 15906250925)) (lf 9445602264933327044768) (lf 136904835899561)) (node (node (lf 1269787) (lf 3375457) (lf 1269787) (lf 1269787)) (node (lf 11363464596172608667668) (lf 15033172040) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 15906611405) (lf 140203907735759)) (node (node (lf 87046201075363972919820304) (lf 139269) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 136902151184553) (lf 12765696389844770185242) (lf 1711436586065559612)) (node (node (lf 127005338427555) (lf 15436144742) (lf 127005338427555) (lf 127005338427555)) (lf 1564735) (lf 6778806307) (lf 3350935)))) (node (node (node (node (lf 1220741) (lf 3326223) (lf 1220741) (lf 1220741)) (node (lf 89464347826474012186542088) (lf 12483436602) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 106115691372719) (lf 61029942616103)) (node (node (lf 1812127763) (lf 3309885) (lf 1812127763) (lf 1812127763)) (node (lf 12819226795) (lf 126455917625396) (lf 12819226795) (lf 12819226795)) (lf 56629748359235) (lf 68726792429645)) (node (node (lf 6241361941) (lf 3178861) (lf 6241361941) (lf 6241361941)) (node (lf 104465954168982) (lf 1917018) (lf 104465954168982) (lf 104465954168982)) (lf 16040714443) (lf 111225344864161882050265136)) (node (node (lf 11476967587) (lf 737285) (lf 11476967587) (lf 11476967587)) (lf 855787295844155546) (lf 68725718556701) (lf 14093884496544365527102))) (node (node (node (lf 756683911430455428) (lf 3490077) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 32438613270563) (lf 1917073) (lf 32438613270563) (lf 32438613270563)) (lf 9371810785588483047582) (lf 62129454243941)) (node (node (lf 98966516703364) (lf 3211591) (lf 98966516703364) (lf 98966516703364)) (node (lf 91882494649641645356941328) (lf 136351656640566) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 99135754491495030974873608) (lf 132507057823917)) (node (node (lf 2214846487) (lf 3539315) (lf 2214846487) (lf 2214846487)) (node (lf 35737953542169) (lf 138553766936676) (lf 35737953542169) (lf 35737953542169)) (lf 132506252353741) (lf 9445818464107210014928)) (node (node (lf 125906229436579) (lf 17046683653) (lf 125906229436579) (lf 125906229436579)) (lf 68723839311917) (lf 12913153249393756454942) (lf 141304358969585))) (node (node (node (lf 1679517) (lf 3375401) (lf 1679517) (lf 1679517)) (node (lf 7315234859) (lf 10201284632) (lf 7315234859) (lf 7315234859)) (lf 106115691323553) (lf 66528037642313)) (node (node (lf 2214797333) (lf 3490133) (lf 2214797333) (lf 2214797333)) (node (lf 3691405331) (lf 12885590080) (lf 3691405331) (lf 3691405331)) (lf 6241755205) (lf 69826572574767)) (node (node (lf 12819095703) (lf 3539325) (lf 12819095703) (lf 12819095703)) (node (lf 106115288719513) (lf 139654889193596) (lf 106115288719513) (lf 106115288719513)) (lf 8120868937) (lf 16712007864)) (node (node (lf 56628540137507) (lf 12886007872) (lf 56628540137507) (lf 56628540137507)) (lf 106115557138589) (lf 141302345490653) (lf 9482770506747171700960))) (node (node (node (lf 1695879) (lf 3473717) (lf 1695879) (lf 1695879)) (node (lf 1433647) (lf 123156577386536) (lf 1433647) (lf 1433647)) (lf 6644342851) (lf 1117020816129425576)) (node (node (lf 50031738707987) (lf 3514795) (lf 50031738707987) (lf 50031738707987)) (node (lf 101167217803412) (lf 16107044936) (lf 101167217803412) (lf 101167217803412)) (lf 5436465223) (lf 131407411994799)) (node (node (lf 106113677893785) (lf 10200743941) (lf 106113677893785) (lf 106113677893785)) (lf 9150449853405433594024) (lf 1810525) (lf 141304224653533)) (node (node (lf 8486285992611741450374) (lf 16107233392) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 35738356211759) (lf 1876069) (lf 3514795))))) (node (node (node (node (node (lf 548883) (lf 3178765) (lf 548883) (lf 548883)) (node (lf 26940786663461) (lf 17046683655) (lf 26940786663461) (lf 26940786663461)) (lf 69823216705591) (lf 13134550210374361710628)) (node (node (lf 139273) (lf 3424567) (lf 139273) (lf 139273)) (node (lf 3154468903) (lf 136350717116456) (lf 3154468903) (lf 3154468903)) (lf 55530236715075) (lf 130857723322570)) (node (node (lf 12483526811) (lf 3375461) (lf 12483526811) (lf 12483526811)) (node (lf 34638307680295) (lf 15033172052) (lf 34638307680295) (lf 34638307680295)) (lf 7449731147) (lf 8855513644349823500462)) (node (node (lf 8265006124671624773776) (lf 12080685108) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 34638576115739) (lf 51133398294605) (lf 140754468831420))) (node (node (node (lf 188423) (lf 3227925) (lf 188423) (lf 188423)) (node (lf 128105521160359) (lf 688145) (lf 128105521160359) (lf 128105521160359)) (lf 105015911309487) (lf 13208364209916567371814)) (node (node (lf 29139004465171) (lf 3350935) (lf 29139004465171) (lf 29139004465171)) (node (lf 1450033) (lf 139650057355316) (lf 1450033) (lf 1450033)) (lf 15503843527) (lf 132507057873125)) (node (node (lf 12684861595) (lf 3342703) (lf 12684861595) (lf 12684861595)) (node (lf 35737953558581) (lf 125359358771296) (lf 35737953558581) (lf 35737953558581)) (lf 1712209) (lf 141303419363565)) (node (node (lf 55528894275619) (lf 15301910628) (lf 55528894275619) (lf 55528894275619)) (lf 35738222026797) (lf 123160135041180) (lf 141304358756543))) (node (node (node (lf 368669) (lf 3244321) (lf 368669) (lf 368669)) (node (lf 129204227498147) (lf 16912449553) (lf 129204227498147) (lf 129204227498147)) (lf 35738356162593) (lf 62129454243913)) (node (node (lf 10256632912558071889926) (lf 3162443) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 132504104607917) (lf 12482936890) (lf 132504104607917) (lf 132504104607917)) (lf 1486230763086635074) (lf 9298240007368016167116)) (node (node (lf 4228112407) (lf 3449251) (lf 4228112407) (lf 4228112407)) (node (lf 35737953443865) (lf 138553901154406) (lf 35737953443865) (lf 35737953443865)) (lf 6241820693) (lf 9445818463007429755056)) (node (node (lf 8412490009117514285188) (lf 10200743943) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 95509714830349899919622172) (lf 140202833862815) (lf 141304358772929))) (node (node (node (lf 647185) (lf 3162411) (lf 647185) (lf 647185)) (node (lf 7315234853) (lf 131951596797976) (lf 7315234853) (lf 7315234853)) (lf 141300197728417) (lf 136904835916005)) (node (node (lf 88520954912905) (lf 3359067) (lf 88520954912905) (lf 88520954912905)) (node (lf 33538661834789) (lf 15705047104) (lf 33538661834789) (lf 33538661834789)) (lf 14832738507) (lf 132507192090855)) (node (node (lf 35736342749209) (lf 3473791) (lf 35736342749209) (lf 35736342749209)) (lf 106115288703145) (lf 8120967193) (lf 8523833435)) (node (node (lf 96218610196643) (lf 737287) (lf 96218610196643) (lf 96218610196643)) (lf 139100905971869) (lf 1013431976714698912) (lf 3187075)))) (node (node (node (node (lf 10872733828) (lf 3293453) (lf 10872733828) (lf 10872733828)) (node (lf 31339370061861) (lf 11274616849) (lf 31339370061861) (lf 31339370061861)) (lf 69823216672799) (lf 130307497435301)) (node (node (lf 1187977) (lf 3359035) (lf 1187977) (lf 1187977)) (node (lf 7449468967) (lf 102266661453876) (lf 7449468967) (lf 7449468967)) (lf 55531042054213) (lf 130857655943338)) (node (node (lf 1946378261) (lf 3506533) (lf 1946378261) (lf 1946378261)) (node (lf 11437260579666835947542) (lf 16107044948) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 100949364644900102929465414) (lf 62129856946281)) (node (node (lf 3422855203) (lf 12483338298) (lf 3422855203) (lf 3422855203)) (lf 94905178115550791936065562) (lf 68725718605853) (lf 1153060608667254972))) (node (node (node (lf 1237127) (lf 3227927) (lf 1237127) (lf 1237127)) (node (lf 6789194545579406164104) (lf 15033171985) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 140200551866527) (lf 128108608413863)) (node (node (lf 46731190542357) (lf 3473729) (lf 46731190542357) (lf 46731190542357)) (node (lf 35737416605737) (lf 12214501430) (lf 35737416605737) (lf 35737416605737)) (lf 40136939708425) (lf 139104127639781)) (node (node (lf 14832378013) (lf 3457393) (lf 14832378013) (lf 14832378013)) (node (lf 35737953558569) (lf 136354475212896) (lf 35737953558569) (lf 35737953558569)) (lf 62128917192781) (lf 141303419363537)) (node (node (lf 55528894341157) (lf 1917061) (lf 55528894341157) (lf 55528894341157)) (lf 33539064504349) (lf 53332690034767) (lf 140754602934462))) (node (node (node (lf 1286289) (lf 3195173) (lf 1286289) (lf 1286289)) (node (lf 129205167055019) (lf 92369177608216) (lf 129205167055019) (lf 129205167055019)) (lf 11806208975238511067168) (lf 57731273269289)) (node (node (lf 12282224791) (lf 3457359) (lf 12282224791) (lf 12282224791)) (node (lf 8855301943827497320592) (lf 126456320278586) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 1679437) (lf 9298226494919463764140)) (node (node (lf 10805829787) (lf 3219847) (lf 10805829787) (lf 10805829787)) (node (lf 94300641405253634983526424) (lf 16913350780) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (lf 1826967) (lf 203417839222834)) (node (node (lf 1368103) (lf 12080021511) (lf 1368103) (lf 1368103)) (lf 139101174472891) (lf 1843297) (lf 141304224686305))) (node (node (node (lf 647215) (lf 3309867) (lf 647215) (lf 647215)) (node (lf 12684992683) (lf 98967321215016) (lf 12684992683) (lf 12684992683)) (lf 9445602264933595545776) (lf 136904835915945)) (node (node (lf 828746454143238280) (lf 3211615) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 11363464596172608782356) (lf 139650862661696) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 15906513101) (lf 140203907735783)) (node (node (lf 53330676293657) (lf 1105925) (lf 53330676293657) (lf 53330676293657)) (lf 136901614280873) (lf 12691900407449651839000) (lf 68726792364093)) (node (node (lf 127005338443943) (lf 15301640199) (lf 127005338443943) (lf 127005338443943)) (lf 9298023808194401632412) (lf 1153045214430625952) (lf 3260675)))) (node (node (node (node (lf 303109) (lf 3244303) (lf 303109) (lf 303109)) (node (lf 89462576903014139050622984) (lf 12214255633) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 106115691405487) (lf 129757741613220)) (node (node (lf 1543675923) (lf 3178813) (lf 1543675923) (lf 1543675923)) (node (lf 12819243183) (lf 12080332852) (lf 12819243183) (lf 12819243183)) (lf 13691822212) (lf 62129722662957)) (node (node (lf 4093911069) (lf 3424615) (lf 4093911069) (lf 4093911069)) (node (lf 105015777091735) (lf 15033172058) (lf 105015777091735) (lf 105015777091735)) (lf 16040730831) (lf 62129722499121)) (node (node (lf 6644097059) (lf 1089608) (lf 6644097059) (lf 6644097059)) (lf 103916399583387) (lf 68725987057741) (lf 1720444884832075870))) (node (node (node (lf 79790579942186610048679940) (lf 3195163) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8560118009301034123400) (lf 15435874321) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 9371810785588751548590) (lf 127558852591782)) (node (node (lf 83418980732527781374738436) (lf 3227973) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 91880723694654925561987088) (lf 126456051843126) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 5436416069) (lf 139104127639725)) (node (node (lf 8117414157133615939732) (lf 3391859) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 66524279136297) (lf 15705342052) (lf 66524279136297) (lf 66524279136297)) (lf 123709085573325) (lf 141303419347153)) (node (node (lf 95119098552483) (lf 16644087928) (lf 95119098552483) (lf 95119098552483)) (lf 35738221977645) (lf 69825498701855) (lf 141304359002353))) (node (node (node (lf 1417349) (lf 3211559) (lf 1417349) (lf 1417349)) (node (lf 1417261) (lf 105563317338136) (lf 1417261) (lf 1417261)) (lf 141300197744829) (lf 66527500738633)) (node (node (lf 13745439023113) (lf 3391829) (lf 13745439023113) (lf 13745439023113)) (node (lf 3557187603) (lf 138550948364346) (lf 3557187603) (lf 3557187603)) (lf 5436448837) (lf 62129856897103)) (node (node (lf 10671579287) (lf 3441021) (lf 10671579287) (lf 10671579287)) (node (lf 101717107974297) (lf 139654083887216) (lf 101717107974297) (lf 101717107974297)) (lf 6510256201) (lf 17181909224)) (node (node (lf 56628003282983) (lf 12482723847) (lf 56628003282983) (lf 56628003282983)) (lf 139100906021037) (lf 6510338081) (lf 141303956250817))) (node (node (node (lf 1695889) (lf 3375413) (lf 1695889) (lf 1695889)) (node (lf 12684992677) (lf 11274879016) (lf 12684992677) (lf 12684992677)) (lf 9445602263833815416992) (lf 136905372803241)) (node (node (lf 50029725442067) (lf 3408225) (lf 50029725442067) (lf 50029725442067)) (node (lf 103915996881045) (lf 15301640264) (lf 103915996881045) (lf 103915996881045)) (lf 8707854109071898132676) (lf 140203907735727)) (node (node (lf 106113677910169) (lf 1187845) (lf 106113677910169) (lf 106113677910169)) (lf 136902151184537) (lf 104576584825608357357895706) (lf 14020088513050138345532)) (node (node (lf 127005875298467) (lf 1916935) (lf 127005875298467) (lf 127005875298467)) (lf 35738356244535) (lf 6913024067) (lf 3416479)))) (node (node (node (node (lf 1351813) (lf 3391763) (lf 1351813) (lf 1351813)) (node (lf 89464347826477860678582280) (lf 12885426193) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 106115691372703) (lf 61029808365639)) (node (node (lf 10109040946669330530323) (lf 3162431) (lf 10109040946669330530323) (lf 10109040946669330530323)) (node (lf 16040452267) (lf 15704948788) (lf 16040452267) (lf 16040452267)) (lf 56630151028807) (lf 68726792429613)) (node (node (lf 6241624093) (lf 3309933) (lf 6241624093) (lf 6241624093)) (node (lf 101167352037526) (lf 16107044954) (lf 101167352037526) (lf 101167352037526)) (lf 14966972615) (lf 13577312605488510795824)) (node (node (lf 11476983971) (lf 1089626) (lf 11476983971) (lf 11476983971)) (lf 103366643761306) (lf 105180088500219139439820828) (lf 1720444884026638398))) (node (node (node (lf 237585) (lf 3522845) (lf 237585) (lf 237585)) (node (lf 1342097980676988962) (lf 16107044881) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 9371806279240076607646) (lf 66527500755045)) (node (node (lf 1237015) (lf 3227975) (lf 1237015) (lf 1237015)) (node (lf 106114751783081) (lf 138550679928886) (lf 106114751783081) (lf 106114751783081)) (lf 1663051) (lf 139104396091597)) (node (node (lf 4228128799) (lf 3252619) (lf 4228128799) (lf 4228128799)) (node (lf 66524816023605) (lf 139653278580836) (lf 66524816023605) (lf 66524816023605)) (lf 1008921229322190992) (lf 9445818464107210014896)) (node (node (lf 99517413531813) (lf 17046741118) (lf 99517413531813) (lf 99517413531813)) (lf 68723839311901) (lf 15101321423) (lf 141304358969569))) (node (node (node (lf 1679533) (lf 3408169) (lf 1679533) (lf 1679533)) (node (lf 3288703013) (lf 123155503644696) (lf 3288703013) (lf 3288703013)) (lf 141300197744801) (lf 66528037642281)) (node (node (lf 1677893641) (lf 3178841) (lf 1677893641) (lf 1677893641)) (node (lf 3959840803) (lf 12885639232) (lf 3959840803) (lf 3959840803)) (lf 7315497029) (lf 69826438291535)) (node (node (lf 14966579351) (lf 3359103) (lf 14966579351) (lf 14966579351)) (lf 136902151184567) (lf 5704851481) (lf 140754200363192)) (node (node (lf 56628540203047) (lf 589831) (lf 56628540203047) (lf 56628540203047)) (lf 139101174472885) (lf 123710025212065) (lf 9482770506747171700928))) (node (node (node (lf 1433759) (lf 3506485) (lf 1433759) (lf 1433759)) (node (lf 3288719403) (lf 125355600674856) (lf 3288719403) (lf 3288719403)) (lf 5033746499) (lf 1117024664621465768)) (node (node (lf 10404224882845128286226) (lf 3539297) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 103366241058964) (lf 16643981384) (lf 103366241058964) (lf 103366241058964)) (lf 6376005711) (lf 140203773485263)) (node (node (lf 123705863938201) (lf 10201636888) (lf 123705863938201) (lf 123705863938201)) (lf 9150449853405299277976) (lf 53332555817045) (lf 141304224653501)) (node (node (lf 8486322021408760414342) (lf 16643981319) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 35738356211743) (lf 59930162520133) (lf 3547567))))))
set_option maxRecDepth 524288 in
private def p2471401 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5ca671c63b0cd619c4670cce1135131ee640897d06e21d743ad8c7b137a2f8c65fc9a11332155c4ca4c7b880218ec00b801318f61f243e589b11342328c4c082b50442217443088010ff2257c456879b0bae113a651c63b0cea19bc4d289a9182a1b5448687990ff6259a63dc401088218ec640897d017e25dc4b7801700260044626898118f626c415a822110c21fe4456844f007a05940784c7b8c76005c0098c7b0cd619c410e89a919462692626c7910c7619d43378677134a26a43f08c15197e3132670cc151349337e03884111147206449188a299bb073c3154cdb838219cc3094899929e226266cc3bb1371335e0e086730d4e184a44bc4ff112d30ee1b38c3a99ab1ffc4a54cd384a2003a668c3c905f120761b382c908d91fd603887f51039333e1d8838a999b0b441784ccb86b21d72664c3d50f19328e6518c14998f1aec0304cc587be1e22432c7ff10c9330e36f87969983251c4304cbf9842241a65ec3a305f2066c0074cbb85ea32e66598774996f08843308994982b006400b8c14996b1aec3a34c8b8d7e322a659cb7b10f532c636a8caf8be21892656c5f10c5132ae2f886d50c7a189a654c4150639329e0f88634994b10ac1cd4ca3991a217a650c5c9193f1c0c3d54c9d8f2e308447a4c358f5a30d43d744fb89f6131a64dc2a1010932663388756992f19ac3ab4c9586b21d6a649cc8f1155225e2808796878f225c1e34c9186d61d6a647c95510f131f663e8796991b25544844c8b8d820182644cb9310b9321e1ba875c984b2dcc36a8c24990b220c641c961115132064ca855f133131fe3fc894498fb308c5b94835929a20d263dc66b0cee26a40ec898098f31e6c2868798906f253c41b4c778c76005c00981d9044226a415a866b136131d6349863d17c931ce43b880112be1e6a638c2c908e931be1ea839a90c7218c22487fb115d31b65dc862698d70d6418e4c6987561dd2633c87d043a31963fd886298c71d3c43b896112693186362806098bf19bc62ec3750eb1316e37787ac98b31dd462bc94318ab25544a94c538fb21d5a628cc2110ed2f1e5e3895e989f1efc2e085ed0aaa144c2544c4d8faa1e6436a89b098970dac3ac4c498f7a1d5a623cb9310ed311620d8b8c988724243138c418fee245261fc5b10f3530f61a9831c9827304c4314c3b859211da61cc6d30c6930de3ff8880986b172c37b8084986720044af879898630f840304c2f9286255443c82f091bb0d5418f47fd8ffa2372616c7cd0eb530ae3e5875a981b1f043e68c0c91af255446b4c2986de1d72613cbb510f930963cc8c23928230864b0895e983f1a4c4d24c1d97d6250260dc945128e24b260cc5830ee9305e24f8624982b17c43034c1392622522608c7e710ce08fa607c7bf0f9630364de87611371216649f885898170d7c3ac4c098712223e400888e980f0b4c602c017002a0bc2601c35f0eb53006333875697ff1abc3c34bfd86d61f5c3ac4bfb8b8617b245fc93f117d2fe6038881517ef1fac434823e977b2ef443c4bf586b20c7a5f9c66b17e31f543ab4bef87be1e1a436c92310d92fb616983b105d92fae4b0891297d313c40304be7891e181a5f2c5f10c092f8e3df875a97c31a6434d804c978b139c5e240d585a2257c4b288010ff221dc454888705de112c06a830e97bf185430984f30d7a01825eec6150c2613cc24b4bd18a422f425edc7050a4202125ecc2510d1d2f5e0f5866f0c6d2f56378808497a71b9c3474bd1854a02125e7c7bd0f550e561ca8b2a979b073c0d04bcb864e18f43a482b503b206b431382191793244c5e3c96110b92f162748784978710bc216808497831bd43db87aa977f24245dec95512852eee186862711122ee64988918976f10bc2e587b2872b0e5412889ed93da268c0074bb58ff624325d9c1d906192ebe3f48008975318ec3ab4b99801206bc5cc4395872a0e7c4f68a3117562ccc5d78ba90d12268c5d68b3117631d8c58b4baf97562ccc1ca842f07412eb61ec8b8e97431a24347827b09d201821cacbad024e28c44d18b17072a1d8c5d04bad97622cbc4d189ed0e961d2458b87670ec62ccc598800f07320fd45d7842b08361a245598ae10d221aa43578333165a2c9c3288b6f1282250c40087f7110624241868bad0c092ec61cc8159162e04143b3876302522ccc59887b50f112ebe0ac8a3113da0a9404286ff17562cca1cacb170ec62cc43b38b3313da268c1d18395024e0f3c1ea8ae1153204140ad800f0d121b4c37486f9165a2ca45d78b2f0f6a1eba5d7c74b0e920cfc32287531282250c40087f7122621e431382ed175b073c0d181a097571d9c58b4ba98e021bfc0424ba7902a2e960268ba38fd620225d0cb8f16612e7e3f380ab173b1f940044b9b80122e6602687e5129a201a5cbc30d172b25045c9c96111052e463288604971f1adc35a8060971b0f241cd4b8b880e1e625c4c693170f0eec3b94b85891e2bd25c1c1dd03be2e0600480710fd2253c40a4b7f902a01c25bec77116f71fe44ab4b79965e2c1c5bbc55d15e92dd60f5863696e719143a94b7183e218da5b7c6510ea52db654e864515412dae19f8aaa96d32aac5b3c34914e12d965858645161d2d8e5b08aab067e2a325b0c32d06662a425afcb5f16762d1431e8b5296bf2d7c59a864516712d7e31f86511685) (q (ReplayFast.packedGroup 6 0x17742e085a690032004518490d835a181a2eec5dd121a28c26abc2070e35243651488018aae28923fdc0b105e11fde0ec86268bbb29346a28a290b5a15f42ee8a2d0ece353c522875b0eae1fdc51c8d5d142a355c3fd8a1106f2356a3fdca39146a17c431d81ad144a123c5f38907121a20043fd893511b61d3c2a582d1016228641b28a0c988307643a78627188224da6abc675144a28446ac8a1906ca355a6acc3250ece0b440ec8d631ab228826b1c40119d635861868d5f92ca221e4a388869abb1fe46adca0d0abe2892641c9651213251c48b47f78eae18ec3ad8077138a25ec335866f0cce28945208a11146a1fdc3488a3d121233d4007868d04a2287416982d9142a325450c49098eb61d5c31d8a250cd629043378a110cce28d43fb86910f0e0e8c1928c831aa6242450a4d53835a0bb46138be699071a443ad83250c021e1c1d18909142a0bb443b88011aa5242664a8c911432288420082b50892320c6a947f7864a356451082b50fee06b450a87f91aad1fde247860b12121fdc42f892b044212ee25d87229ab30ddc6abc55f1419152643b890705e215243034d55819a0d740784d538ece239c4af85730f2e12fc6a8c6d30d0e28f26a7ca291a9b15745124d4b8142152a6a4ca0d019a03c26a3c04f12f6033405d4d4580a6013c2d54d379a6e28f26a1c091011e0c941a580f1141935061fa879a9a7f0e8c3ba4d3d83b234ee15a821e9a731d6c229807500e60f5464a84349a6f025404986e91a6b1aa43a14d33856a1c6a698c3a305d9311e623830e9a5f0d7c50c4d2d86de1d625dfcbbf0c0934ae0fb86389a5307dc31b4c3f87f630fa693c7b70f0d22c63db87848fff1ffc4584d2585b20c3a5bdcb7b1215348e1ac82f89a4314c438c4d1f8a621c8a68ec093011e07c41174d1b87ea101c23983cf143934661a984769a2f12343014d1587ee0c3a5d7c0a105f91fa64a787e88fd71fac2458bae974f2e9c0384d1385a20c3a688c16907fe113a687c0ad05dd34361d2844a9a170cfc16983a505d934260f88322900f201c0264b7d96fa2512683c6571a0b123c3014b9d85ae1f9e3f38b9c9a070eec3ba492581620bba463c0710dc6206c47889248f3b0fec3ce43ed929a231a1f5c3ed00b60faa680c7610eea2544400895f171532d629e8cb498630f8c6184cff8de607d431a4cfd86b60c6a67bccf719f71684361878499ef318467b4cf98302168c2f44cf78f0a1e1c2d18c3099eb2f142654cf38f561ebc2128bd098ef129c63b4cf189e2125a671cce319e229dc32a8af699e319843298a7e99df2c0c32d8b3e99c7338c59c4ce98c76007c01089970cb6339630a89a699c72bf432d8a8499b3336457c865b15013366320864314ed33560a8815d08e532fe21087ae997b0dcc0c180f099770f7c17d4bd58de62f52440c88119aa1d4a65bc995000215744cc4ca38ece33aa640c1e9063d231649888c498ef1bc43194c4d839e18e2621c1f7063d303e0e7830c92ef09dc0304045839e18d2000c9b5008a0c943ad89b50002303c65f4045800226d4640897d008a25da606c7890f0e0bec0998b8e92ef1d2c00b80150eae1fe44c282f110f21fdc3ad885f06ca0ddc1bc8989132231dc4c047f986e21d6a185c3710eb101164da8001181a26443a587490032005c00a80450c760c2c4c282f110f21fe443e430b936a0004640897d13320c2c4ca47f98fee1fec42f890d19c6181c4d889a50cce19d44d48ce913010c2e6268557137226843b087bf137901164da875d136a000460689910e9632044be8017002a004c1b8836506f226144c4898105e221e43fb885f11560c2c4de876113721f244d882b5196d00064da804500021116192875a800301144da8001064a02fc00b801510c211144c887d90f9a1f043eb89a1137226f44d88977131232a44c682d307620bcc43d87f912ae1dd42c9899892ef0ca46218980888b18ec19d89810cea19bc33b89a5135226544d88c151212242c3fb87f91256255c5c489b90f6a1f2c4de89a10daa14c43908445194525d61a7877090c30c943ae434f98422542000c9b5000233944c840c78daa30ca000c9b5008a0c944c2875d0c7632044be80bf12ee25bc00b8013002200044b6844112ea26240638c6b17ea20ac1fa81cf0fce22341a78205197626c415a821b10c21fe4456803d01e2059465e844c997732044be80bf12ee25bc00887d5007a03c4077812b02a6061a4bac325065e260433b89951362310c4ba4045936a32ec640897d008a26143ad8017002a0d941bb8379131226444c082d105e221e43fb885f18ee1d5a5e7c6e9179d31de00b80130c7631da185c01700261ef44d882b5042e0c2c3da8cd9089132ee4da8045130a26644ca855713421f643e5899113720eec65d8589133933b64b089069977005c00a8cba99d710043cd4c7798ee0872674c01700261924673c2b5044101160228991190225f41b8875b19cb1f6465f4c438c7619d43378ca3134a26a418585f10daa310c60a4c7b97d6241a022cc8112fa0dc43ae875b017e00044b68c7b1312031c6358bf510560fd40e787e710862654626804512eb26f45f18974989b0dc43ad87cb12eb26842ab8998808b1e44220863b190201144ba8017002631344c0821d10be21843fb87f9121222b467189b10fc20ad42e7844f027a) (ReplayFast.packedGroup 6 0x1b4c3194e278dce2c32710c32d0ea6252449889190daa07744a2894712ca24bc4a1895510f20b443b08799081e103471041dd83ba17e431348a38dae1b6403888a3082538960078e2384a20e62710c7610daa1c6c390869b112e01c440a894f1012213c5f081b3015a0bc270fc3a31c3b068c1764e1b8382334270cc7610d261c6c3b982a7074611ba70bc17d01e5385633b87589c2719d43ac4e118ec21a4c3b94d758d263822489cd751225383e1ad831b03d238364f2899b001d382e2b28af09c131c6c3b98e0798aa24aa702c3a10732049c5d04e03864a0cb454a83c908d9331e34887228d931a4434446bd8d7a331a363c6c700be1b22700c33f065a2b7420a8aae9bff181430585f3092537f62f886d50c4d37ee0f8831a9bf3251c48b86269bef19546994df585b2101c1c54df397161e646f8c3fb155537be0fb83228873017402d86ca886f10e403f84369af335e45c54d858c56245c48c8947126225944448d850f3137b653e8b2d16662b2c15a83fb089137ae1cc839f085204126f4c42917a1379e5de82ec9bcb16842d180609bc7017402f83e89bc3058421d4dd58c7e1d4c60e86289ba30bf417c8131017534de20f8d2f81920c72693cad107562b9a5eecbdd00421852392c4ef0a7d0e4e1c98725005e00c403c807b13a22fd469b8d2f1a4e1aa44fc4d2f87be34ba69bc7250f7a1eb437489f899eb0cbc61ac2d907ee0c325e1c6771a591c963928d370f7a30d439287bd1a6e33d437b82970f5617046e8867719ea1bdc3de87ab0b82326c5e18b291ba72be46e6c55716152f0e3de8d370e4a33d437b829708621eac2e08dd11ba61d0c3548ab90f7a34dc3928bc319ea1bdc14b87ab0b8237446e987430d522b443de8d370e4a326c1fa8cf50dee0a5c21187ab0b8237446e68dd30e861aa46e282d91baa07645738b1d065e1dac1868ddb910a24de4aa89370e9d37563548a829b9b19c46e987430d522cda67acd370e4a326c04285cb02ba12a42aa44538376184a1c9c39308a5326e3de8c96916300c464d43938e4a1ef435486e91a4e1eb46e6839319ea1a2a229c7250f7a34dc22988b11b9f1bdc21687ac916327e46e747258b922f0235cc48f15f5114e3de84531a4e1ae435486911a6e325c3ab863b0cee1c943d587ad0b8217242e58ddb084610c46ec88b11baa37741d28add15c2377e2ab8ada9bbb2b1c6ebcac5189f155c56548b1959a2b8c1d282d31bad114e45881350f7a34dc6e686f50dee1ba4377845300be27e404285cb0f5e054c0ae8c4f0b4d114e45881351b9a1bdc37a86e905c634dc1f484530b96376e4fc808488a71ef43d784530eb522c63de8dcd11621c943ab4dcd8f7a37343ab4dd18e7e1d1435f853e9b9b1ef469b87ad0f5617242e58dd10b820e8c31d866b0ce219dc6e98ddb060610c46e6808505a627d44ee89e113e227342f8833b1aa627926edc3a3086a0a5c3a186910d52375c6ecc2d305a22aa26ebcb371bab37145418dd506760ca45554dd59b8e2c2c6a98af89ba71ccc29f84ed0f09374621183e107c611540428973191601843c284ed0e8534de3de8d369b9f02145e18dc89b9b276455480851b9710cc6e4c5cb0f5d371e0d68dc31ab137162f88b40902725344094dc3984e0bb263dc62518f6180a6e0c2d305d936fe3da87aa9b7b1d843b84dbb856a1c8a6dcc63d0c0523664a388d89b6f1be43d54db5928e242a419c947106534e669c89669b671f043ad4db18802351a6d7c7d7192d368e3eb8c909a8f0b4468183271a8d35fe338875c921b17c4321890c9a9f1d843498cb11afe1dc26a3c9571a87221c187488b9166222a69ccbb90c4934162f886931a091e063a587988efb177404a8091011e013c0298a2d1a7228d451485a70b5617b43e78da31ace1f4c3c0877d148229345228a210ca21d9c6a78daf0f3225944a389450ac21d4c50683250666350c0798d47143136be03b80531aa3132c6a847b78f6e1bbc3d54c2398461e5a6d4cda90f3534be1ea84349a37024c04883f51a3634bc23a4d1b8126024468d4dad98d2351662b87529a7334e46a2445788ae0be26d5c6670c6936a661187529a9f0fd4039804f07f6363c50e4d399a72353c51e4da792ce1c846d2c931125d359e3e585ec9a9f01dc02986af09961a1a69cc5dd00ea013c03b80531ace353c5228da51b4e34e438586670eae1f2c2d34d3980a2013c03b87b50f0e1d6c3d784531a720fa41c98cf50d19369e03a80770e121c1c3da8c009b4b01d403b877d0d5e30043834da38f7217b26cfc4cb0d19359e2ee80950122367c5228d671b431f3c2f64d9f8d72025404987c90ce21d1a6cec1c10cd218526cdc3fb0f31366633486109b2f1d341864817902e01c26cac6650c21364e36987429b23357c18748fb91fa23ea512ca250ea5363e082839a9b1b250c5b94d8b834618126c4c6910c25361e3b283b10ee931a63b28c689b0b1d2c1864b7d96de1a4c5be4a258cba28926c1c7971b03320c3154d7f97d625426bec775035a35ee4ae8c3705d935e638c8d7792be35d64b089289ae70d3c3ba4d718ee20d3c3cb4d6f96fa1d4a6b3cd67146135b662a88f69ad702440478d69819a0d940784d678ac628926b2c2d105d9357636987ac9a930244047832506660d2c6a48a189ab306b45f24ced99da220a2eec053009e))) (q (ReplayFast.packedGroup 6 0x1c9472d4e219c4218ca392c22d08b6135c33cc66f0eb9135e1168415155e106c58a83f509ae2c4433c8b091c061c9470ccb0b161e2d9436a8dfd8ea6245e4a2894712ca21e63cc8767160919e626b8b110cf21c963ed8e508cf32c2c2f884d7162218fc116845b082a2abc20d8b1507ea2c3c36a8af10ac62c1c3e98b130ec21a4c3cc867912ca391c38c44d7961608b422d8415155e106c58a83f50882081451389990fae1f343ec8b0f16262c1c36a87610f3225944b18967128e2554498890b122e254c4978e4b0ec21b5431e8dfd0be21a4c5f28cb103be1c64301877304ca14c426b422d95e238945858725045a21e4588865d1c31389611686470c9619045878b1116120dd43eb8e129c431bec5864e1f8b5a179a70cce27161d383e34286128e4b08b431d8a291336383c5788e191616317c588865d0cae2c3c58482c90e7e1d1435e83cd08e6060463b87249c3308b431d8a291336191c3258641161e2c4458482c90e7e0dd435e83cd08dd383e116887916222bc432e8e4e9c070c941968e4c9b1f0bb443dc94710f5334e0918470990f159c52d4be18d621a1c2728610923318ec3ae4879845a18ec6434815961a203e35586ad00c108b67208b1115e238941164809971e1e1a3c5c249073108b6730822d1c1e2abc7208b1113ca28a44cd8e5d160e1e2c58782c908de11d41d183c9079e0f341e58183152a2c4c030803b05a20cb43b087530a7a250c4a489551262254c43c89190ee60bb470f8691034619cc3368743045e2c2458586d3039e1804313478b9cba2c1c7208b111cc208b47078aaf15e2289c4cc89e31452266c7018a95065a1d4c4a18949128a2554498894712a621e449789650f16203c15382c50e421c6c2948691101238d45894809865a0b443b08799081a103c0388815129e20246c78be0901f1e2c7078aaf1c822c447308e03152a0cb43a9894912622464497894312aa21e44a982d11cba2c1c116820513ca289c4cc8a29133611bc23a83a3079e060c589803b0ec2386470f87731612203c33481dd16151e2e72e8b07045a28a44cd8b0d19a60b147108b13079e3794238878b03022e3a710ce5d160e380c54a8cd3058a0afc73086d51616383c5578e4116220cb43a9894312aa254c1168e630d262c243348e209cc71d8436a89e51452266c3b983a308e206040bd80611cc60212669cb0d0da608b4669846e9cc72c2c29b86d3161a13242df8525894e1492409c81300e1398658a822d1cba2c1c72fc5c10f5d39767208e5b9622158c5784e039c822c441168af1079211c42b18b070306380a116ce4116222bc41168e4f961e1f6c7274e598b32395e1e187749cab0a44147830c9c7f103c2db879a845b39045888af1045a38961b98e038ad2296a056c0ad07860bba6c7c3c30eea257e08e82ee845b39045888af1045a380a33cc92d1252251c4b08917128a257c3a98799065a0c1454a8dfd1c362c22116ce55162a39043b08b111c1e2abc10289e5133608b43498b0d1612386c54a82d1065a1d4c4a1895512a621e4712869313ca289c4cc899b0746203c0c4800e845b08b472a8b150e1a39043b687dd1c422c447078aaf13ca266c33c82a708ca1c6c4968947128a1d4c1968a95001e33440ce83988cf31d8455786791b1d38864f2899b0da61b5471f8b0a845b39045888af1045a380e58987d31c9d203e34d877505da0bbc0d9811d10a6203c5f04cbd809a203e478880e8cf30e8c23387731c063512235cc7f0ea508b67208e55162a1db438687dd1cae1d845888e0f155e2794514899b1cb20a9c15f82c508d608b433c866916121a4c38d892d125624a44a3895512c225144a9895f16de1dc43cb832d067215f42d68a9514b632f407985e70172032c0308537010919e63b08e4116221c347078aaf040a289c4cc89e313362c2c33c85fd1c362a541968e210ea6296c4a489451262251c079892f12ca1c843cb80bd0a4e16b409985e69cb3390472a8b150eda1c343ee8e570ec22c447078aaf040a289c4cc8d8f07460f242338a951c060b443a9894312922554498895310f224643b9877505da0bbc349869b023a2c245f0866910162c2c49f81dd10a206ca6c7c46d030205ec6c74e5793ca266c3698b0d1c4a334e4f28a2913360f346698ba09cab39045888af10f8e393a729c6910c2d39465788e4f8ac62c1a726ce1b152939067208e449c8f251c48589170c0612ac6584e4586ea1d6a720ce4106ea2bc47078aaf0f821f5c3e687d9162a2c3c5898b070a62391454a82d11c8e1d743378b0a9c8f391c725cb091c9319d43ae4e478ec21a4c2f88719125a24e64a389390e9d39163e08b150f9a2c4c3b087d9160e1f5c58783751c362c243498719125625544a987711c87160c5824e4186ea28a44cd86d31c82390c587867705921cfc2378745079a0f2c27780609c871b4c3d68b150daa317c5854e418da627944cd87c10fae2c5458786d5161619bc71fc63503d6003a71ec7610ee522e62f88b0889af11e426b47e98fd2002226bc71b0e320adc26b8875092623c445c4ba3856e01345d18872916f24fc45b4e3b85060a041864e1f88de387c11c48b5929e22d271cc6910d262c4c71bc3cf0f0d38d61e78de50f1538ce09280bc839706740e54e31833e0e62717cd770e3538b63b185830ee138ae36987b29c53) (q (ReplayFast.packedGroup 6 0xcbc22449c98d0e09c434749c582de0d1c22849c384da07124ddc2d907ee0cbc0ec830d12e73214224496f83562f9243cc2d110f125863218dc692ab1f4c67b494f8c7a32c2007c9b3001d25364c9894c927f262c49f493d937624f249dc9b7127524d64df8934926326bc4984923932e248a482c9871209240e4bf8902920326ac48048fd934e23f2478c98311e123a64c788e891cf267c473408592f60212472c97b11c9233e4bc88ce805b006c016402392e2008a453c011114d072e00f81ca807b006c01e403b803600ea009c087002500de0438036802700940094037804a00da042c973010900360068084801f27f4007494d93ba003a49fc9d5001d24f6502800e9277280400749359412003a498c9f9001d248e4f0800e920b274400749039392003a480c9f5001d23f64f8800e91e3273400748e993b2003a473c9e9001d23964e2800e919f270c007407b80f6003a03cc079001d00ce019800e806300c4007402d805a003a011c023001d229e4b7800e80fb01f4007402f805e003a026c8a700990026453800880e323c403847f191e21fc2466c8f111c9212e478884a901b248c40647f392461fca3f7c9230fdd208649f88208fdb24fc3f64851927e2142417c93f105d209e49f8826900b24fc40248c9929e2322434c94f10d1213e4a7884e904b253c41245fb929a17ea44fc94d113d219e4a6886690ab253442a482b929a20aa04fc955013d22ce4aa88e891232554448483f92c220fa40dc961103522564b088e6824322cc09048419166225240cc8fd1031204647e88108a1f24c4287474f927a1d3a41fc9350e9d20f649d874e8bf724042fd4821920617ea40fc9050bf5143e467850e90372334287414d90820532090c83f0241206641e8120813f207c04f48119042027a038c81b00e1203640c8070809b2044026480b901601323f9c80d009900263f980088fe31fc400447ef8fde00223f6c7ed0011353e31e8d4e81ab0cac06a48a38daa228a69bc65b1aa531ee2f88c7a970700a45c14d058c8e3412679c03319e51f9600b87e499f317c46ea479d8ed21e72678c0331bd1317633a8c5c990f0d7469b4c3b8c8635625edc7d319f12e2e0198bda818b009c06242bb81160aea15cc08b05710af604582bc82e302240b84175811205d20b9c08902e502de00a80b68a671da45c542b781160ada0dac017036906c600b81b08367005c0d941e38052078a0f0c02903c1079601481e4894700ac25144a58056129224ac0190929124e00c8492807302342994013802600e201bc013006d14d60468534816b005405a4c0d8ec22e1a5eac7610f31072e13681ca97a31f3471b49e586d633424a9c3671c35251e0108cf08a8702542a144a9806612a224cc021093100f6016803c8a7f025429f4541812a150205dc01d017502f600e80bc859b024c16642cb81260b2a0c2c091030900ee016803a925f00cc5e840d1805e0342100c031040107ee01881fa892f008424b42cf81260b3a0e6c01f0399061e048818683ff00c40ff42038062080a0fec03103f9071e00f81c68393007c0e441c5803e0712441c01d1c651f962f885f70bf200240d987e5129a213243cc74d05b606c4302481582de0cf422544d780be0fca116c7d71c29089e11689e51452105c20c808509ae205411382c917aa19b43a285130c65089e587881509ae08b420d8b1513ca28a420b8419010a21e4192837506e611645888a5b0ace2c1c1138dfd128e259461d42278da6389411386390a26147c2f64879961e205426b822d082a2abc20d8b1513ca28a420b8419010a0fd44cd8e2116223864583892f181a2a54168832d1106380443c488387ea1b4c712863b0ea625044b08883061a073c4a2c4a70c7124be58884d7045a1054557841b162a0fd458987611c6a1e644b2896312ce251c4aa8931128a254c4978e411612380c6434e418ca21a4c5b787710e320ce42be852714b6060c2f74e35902a08b43698e349c33388472d4e0192ca251c6fec945190f1d4c32e8af098770fd443c4c0d879e386c60687870f12334421c84f5037e0182485cd770f3120564858b0b09ae08b44f28a29082e10640428c87160e14ec70c8b11102a11642df85ec902b30ec4f28a29045a105c20c80850a760b2420d8b1507ea390440a8dfd1452266c31d863f122e1af45844c3b845a10545578e0106722a5452d83c9030630ea40aca2913361b4c40a87429c830f340c084769c330dd470a4c879c320dd41b98c87162138e635487869c33386472d4e2782fa11da70cc90b09ae38526c5c5230a2a1d1248bc73f0a2e1d1a485cb0b045a106c58a8b0f0daa135c1fa8e211622242c192891716e5242e5b28b0b045a106c58a8b0f0daa0fd470c8b090be221e44b28947121625145b98e01152a38e46c58cd09c3308b420d8b15082a2abc1fa8e031c31388626b8e448e4b12ac38c44d7845a1c9426b866d1452279420c841718ee0212392c22d09ae279451484170832021439286691c4138962538e289c43129c7104725961e08b43928b1108be106c58a89e51452105c20c808507ea2c243288e25160e1f4c58987610d26389c3cc896312ce25544988953125e1dc438c857d0a4e16fc2f34e27845a279451484170832021426b86d31c4d38d64f28a29082e10640428e27894e18e40f58e0c9c4b) (ReplayFast.packedGroup 6 0x7646b1438387063ae45bc4ec78bee17e45c04ebf8dce18ca75cc383160e29f47418eb9164e3a3475dce2514bd3a363ab875b0cce19c41bb836516522cb45708e8d15653ae653e844505a60e0475c8877191e20fc45585f11652389452f875b192e0ddc75d4eb9835a111416982f113a202c45708e8714bd38962af8af4945b199c33884fb96521b5459643839d060e0c58a84fb0ab22d6a27dcb15151613ec59f85950ab629b22cac7570eb6199c338836506ee2d2475f8b5689f70b4c2ad8a6d0eae1d6c192836506ee2b0457783f713a20e9443b8c8f107e22ac2f8844916920ad43358b5687073a0c77084fb070616c42ac8b048b2316542c88ba492d30d0c2c0c2d31d8d0e0e2ac8ee106862c1458985811286250464788b318421e6c3cb896907062c224b4c6d31d722c321c1c3fb15ba266c5148343035a37041c18b0d1d0215f42ba45818ea6198c57844fb9d0616045898b2316b216c427d879b1bd20fec76e44fb8b6215fc4dc8a0305a625944b1896912d624e445988fb0ffe156c2b9857501f203f407d84fb167a1d5c3ad8ef10ce20c941fd83a508920ad45aa45819d06160451685b1160a2c847128b191dd63bde2ad8a5c88fb11f424a4eeb8eae1d6c333867106ca0ddc58d8b1f0daa37ca712c5b11456279c4ce85b50b6e0b4c2ad8a5d0eb60c941b28377156237cc56f8e0313a20e9443b8b93111e20fc1878e55071617cc2fa8b7f013a1fa2516ce830f360fec1fa8381145a2c447208aeb0ab63b2c5344a2d9d061e6c1fd8381145a1d6c2ad8e951c4a0ddc7364a2d8f360fec6f48add18062aba2c0c96911f6258c459896505a60e042c08b11136a27fc590857f0b6224e42ad85750ae603e407e80fb097e13ec59d8b4d1d721abc3c387850d1a04d4137829f0b4e094c278819d0c2d13ee2418c730bea1fa40048845119605c42ed84d109f516064b38da50b0216c42db85b5160a279c515899f145a3bac58c87570c76199c3388b1b163e2bcc58e86d50a621c6439086af04c60ad4155878715be204c618891d099e1a92775c96510f6274477545818b023bd65828ef38aae2bca775cadf0ab63a1c52e4ee98cb62f9a2c0cee90b023bac2ad8ef18eae1d6c74a8eef06ee298452986671d62298a777ceed1d622aaa775cb09161a3adc775875a8b0325ac3ff8963116622444b2887b05a60fec1d2833b0716370422583890892301407c80fd034a06a404482b5055208fc437886b197a16042b9893909061fb44f789f713f619c475b4eed95c6199c5724eeb96122b74333835f16163ac45574ee998e611140d6896510f60b4c178875b1dd202c46ef83770aae2962774cadd06ee382e7058a5a9dc329e47708559150d3b9e06680ec9dc329ec53c857f1dc229d43ad83770ab6293a772c0b1149d3b8e2ab8a769dc316c44e5898105a60fec1d2879b12ca258c4b588871272224445987ff07160e242b9881501fa03ec0cc8483149e1fa4416875b018a0c941b2830f14e136a61fd83491b513b7e3038b7f09be2e9276ecaed18062afa76dca3713e62e9a76cc66315ed3b5e0eb81d31701308e61187529dab342c10884489da718543088ed184f20712767ca871d4e2d4a766c2b508913b2e1ae8ec9819a0c72763c3ad1d8b06a41764ec38442087c0c581e49d830ad44e24ebf95823a345774ebd8cce2d0275dcae1074a37b275cc6af0d0e1e143c38bc51d693ade35787850f0e18442788eb5826a169a759c7ff12d53ac66f4840706523abe0ec8ead9abe39a2755c6710c253aa62038bb29d4f0ad419d84489d4b0ddc3af4ea3904e20e2750c407061d3a7e4b187969d3b0ad468f4e9b8a2614fa74cc40b08122e9a74bc66b0eb13a563ad835f06ca295a749c3650eb53a4607e8b9a9d1f28b400688e69d1b0e94745c2b513753a2616989369d0f0ddc3ad4e858fda20e2741c7690ed62c92740c7850f120f8c5c7482f905e205a73fcde91cfb24dc4b14e7b82e21fcc4244e798012230273bc5f1126d31b60ec8c6c9ceb17cc73a4c7387f631cc4e84e758bea2e02739c8c9098d39c67388349067e29ba738ca7506862a42737ce6f066e0d0c5464e6f94de0cb45384e6d9cd637c24e8c3a513a139ae3b48767159139a616c830c8487090c3454e67965e160c5904e6587ee0eac2244e6384a23812730c52f0a562e9a712ce2514d9397672e8a71069a294a72ec339066e293a727ca7d0ac629da726c15b0209392e59985831649391e14f82a3034139160fa86389c832af456a8de916b538de128880f0d1138d640786869c671d945684e2594aa37a45294e2182de176a70dca671b76293a70cc763163937f65958583163937c66f88dfc9c070fec2038aaa9be31e6c6f48df09c0337a455c4dfd958633ac5544c85990a2d2a6f4c4070f3537562b28b029b8f007c00e82fc9ab31d943b08ad89aa7354c6ac85630ad2297a6accaf50ace29626a9cb2f14d2159457f4cf7811e00f2658ccb114e20cc45274cb1868e0cbc5294c858d262cda504ca8715aa2a8c4f88b3a940b2ad44ee8a8c94031d8c3b28ac893fb09ac34449f991ce160c4f649f58eca361c3b88693153527c61d887650d262774659877293d300cc0188638938706744e149e18cbe1d4a4eec1ad17d9276655a836514c1275617e82fb04ee071a4e8c2d3067606b417649cd87ee)))) (q (q (ReplayFast.packedGroup 6 0x30fe3b48b1f187e2ba27b6c3fb0f350eb616983ad1ed93cbe5888f2f165d3ebe35386109f5b315c6c34fab8c2e3ea64e1868c9f47270c30945858b0a3e8a7d3c3a510293e9632e8a769dab0e9476a4fa381f215d27d0c4c70af53bee7308efa82e305c47cfc80d10913e760f9831a9f2b22444554f6b85a63e525bccf6b071d27d64fa8b789f370fd420383fb15663b2c5704f998ab22c827cbc6af0f193e561d7895e9f2713845d24f87880e274c7504f138d5e185a687c2d3075e343a746c2d31e25396e4a48bb90c5527d67978e5a938b0e3c1c1c23b0d11000e001823e81b30e041c18d5901b22a9c5378a99152e160c4e28e8d12ca258c44389f49d1b2a6454b85b11d193e0611f83909eb30ecc3b9825d07113a86205840916fd27d662a8c6915221d5c3ad832506be2a342038e6903b22a7464b866713ea2a82746cde90f362a341fd8c03152125be34f896e9ceb0b6475049c59546270654c85631525223632681d9172e1d4a1c3c95712a222542ba857301fa0e1c2838e7512711656271853e89a30eac0b7844a86a32854006890481b30e0c1a88a8b1eb22a2c1d88e4b1b0e0b4c7c3895d0ffe255c443887b16660bbc4ee8b3f1f022d6c2ca84d11582036418744c3898615ca268cc0315de271415a8c9916ad0d461c083831ab227042688a7d141e272c53d85831f16361c205840708120fec4a88895184229e42d887970ab615cc2838559102622341a844d193820e0c1948343068213447c983811ab23e2c7468b2089a327041a08343065213447c9cab3165e3dde7498a5e9d1b2ac4733ce9314b913464e0832506760d0c1a08383070235643ad84d09c87164c72144d18812102c1698b211cce27fc52185b11b0e255c4a8895b1272225461088fb0ae615d43cb8507090603e43fa880d11962124263817109a2176a4e0c383070235644e08a7d14f63e2c20383fb1eed27061c189c116f22c1c58b82d3076216246c38e8d12ad3e464a18941112230841c585710f353dfe4488f7e93830e041c18d5913813e3e31d861293830b4c1d889c11f1626744f38a2b160a164c6c38951111e30841c487990f3631e414585b71ea13e2e2c185b11b0e0d3c3cd49c1880e0fec7c589c1160a2abc56e85830b62361c4ab895110f630844ee87971612302c33386711f1b2c2c36a8b0e93830fec204840b05a60ec42c98d8712ae25444ad887b112a308447d8c051b823c342c082ef13ba069405580b11f1a16c43cb85731272141c2418f8f098e232c02689c100113e3e02184d10bb6155c0b8884313be204a7c6c0b10b26361c4a8888f07f6279c5158f651de13e2e72d840908160b4c1d885931b0e15644ab8951164226d44ff8a4310f6225461085b11b820bbc3cb857312720694055850709062e027c3cb331f023e1c5ad4f8983b218aa7c3cf871bab37545364f879d262b041fb8e8715dd3e162f886430c0d3e0e0a18f5a9f03158c5814f7f81320e3c7bec289047d23b616983b11b0e1dcc2708c090b3e044c08e838b05de21ec449459f8b3e1fcc4764f7b801a23c2623c00d127500060008c05188e26227bcce59196602b2604c2d318113dde5388a751c9e300c5434f75831a096411f4f7396f61dca7b8c67118153dbe4068f631052001405b4f6d83520bca410c3b110f637040d289dd05a60bbc2c08c050812102c6c38e590b2e3d6c3f9880b100e20a44338813016e001c49c823f071e21044b58cc310413dae0d2823e9ed3276c74389c69ecf03340774f658812102c16983b10b6a3d8e7848b7e9ec3159c4ff4f5f9b8216047aec1a517353d6e169858105de1fcc04c883b02013d661a1833b06822d6c5778e8714d916562ca8a6c9d1b21ec17789dd1d193d5e16983b10dba1b841458b2d16520e243358893108221ec4ae8dc113ba1dcc0d18d89164d3d56169895712a221ec49c888f07160e240cc823f008e06a40808f5381560bca7a6c2d307623d4463c896512c621ec62a88911e1a16046c3838b0b363d3441a88069ea30b4c1d8880d102620ec7a88d870ee6166c2ce88071813160412e8c0910ed3d46169895712a221ec4478f4d07153d3e05982f29e9b0b4c78682ef015604027a5c5f11a6d3d2674a8a529e8f08fc1c74f4595421b5454e4d91817e36423f5cf43107e181c16f87ea9e8717d42f987e89d1b2c9c0588e8d14bd3d061d283fb0ed20b4c43b888f18420e2c1c487990f360514145850d11e71fd447985bc9e7f20bc0a4830e9e7b156c5354f3b8ed219c43338b55168e3ab636a81d91d5a1e6279cc19f04a53c4e1d28f129e6f2bbc1fb8ac09e6b20fc48386049e6707dc0184f2f8ab23cba798c08701160882797c55715fd3cb6142828f04313cae63f8892905f0c3c72a882f01893ca61d187889e4f3a1c5324f25891e182a791c6d515c93c862ad8a569e3f2b8c77686710daa2ba278ec37706be294a78dcc0313153c660588f179d0e25fa78ac9a70d5e26ba108c71904221c7a789c0b1102a3c4664982ee9e1f0e940b4844a9e1b0b4c1d78f0b81660bba768c6150c22066c7684f09906e21a411f838f1e0f02640804f0590d22dfa781c1cf04313c063538eff8cca184a77ec6950a5e1c6276fc1ad0be230ec3708ede9df705c42ed4881835a19644408dc09df306b4305438387063bae54c8ee1952a3b762ab8a929d73) (q (ReplayFast.packedGroup 6 0x25046478891184216044718d0a9f033fe43b483811f023acc575899313c240044a08a5718421e6c3cb8df107ea1b4c36a8ae5019a37bc4f4500380be125a759c76907f63fc4759879aa0031da432f8da91fff15a456d4f818ed22d4c5748afd0cc636a26aaccf70ed20b4c3e98a03148e2d647f28b010686250c4a08c8f11222e4c61085811ffa15a453581831aaa2afc203830f1cd214cc0e88c7902920a3c038882f10de02747c04ffd9fca25046108b0116b233dc3b48de9157e15a45358ffb830635527fcc34306762baa7fbc62b15c93fd676783a51fe722b445588a910f6224461085811b82238e1c588e307113fc61d28ecc9fdf2b744e88b089fdb2b7c7f5c9d116313fa63ff8ed49fcf1c841d182a708d93b3e57583a51d9d3b565a98ed515d13f965ac8b55068627827f1c1ad0d2a0bc430280a31e853f86335875c9b4f1b741558da69fbf16641da877481b303647754fdd8aae2a527edc3b31fb31a6c3b94d5799561a4c6ab8be49faf0a14147821e9f93099c3b94fbf8812102c4634fb3924e1b8a6d3cda70f313e6e1a3816f089d337624d8cdc83a717e40e986269bff22d45d281ab1bfd3d5e2478b029e83155c5994d6d9ada176a06cc0d91bdb2ccc61fcb1513eb155c58148ff8ffe23fa106c283043d036616980d90ed227d410689eb134228bc53e8c3f16620ec46f687d715c20fec19d8b071f361e6c63c87991eae3ecc7a0895712a2257443d888f0ffe3c341c5844b028a3e7e7cf81729e831da4517833b076227ac6c387730b121a447a089d117da2c9c0d18eaa9f370cec1d882d312ca258c4b5887b18aa22443ff8f0d1b0e0e2c22585890b3604ec7ad4ded841a03644fa8c3f16620ec453e8a2f134227ac3b482d30fc22cb46f68b071f361e6c63c87990dba3ecc52f83771f7e255c4a8887b111e0e2c0a28b7f12723d4c5938a2d0eb93efe59586d307621da43b986910d262c9c3448a2d1f453ece1d882d3068211f443b8c37111e25741c58d87028a16247a84f9b960e258c62a8d871ef3162458b4f65833208fa7aac35f0eb9389643d82ee9bdb08345838e251bd93d4e0d68f531e852de665e886f07620b4c5bc4f1d87621da443b8c37184225743cb8d870ee61b6c2cd859d0d363a626f6cf9b14bd30fe53e8a2f13d61da416983810f9a1f2457083fb074a0cec6f688ad115622a443d8891184216046e0838b07121e6c471cc790f3206940a2828b17f108361068fba90433154442420d987e27d406c820d0ed23e2c1d888210b6e16d447185931b0e2544610879913ce28ac1698951111e0e241458071101a21bc41d8f5491c71da47c58b0490431da43cd896318aa390c6c34713892e185a29accb31b0d08361fd820d1f6511f61a08924841b1f5c10685b11c862c1451589e70b622c7c16983b11b0e255c43d8951111e25646d2879508fa14d4389869b0562175438f471385a6361c4a8888f0ed20ec420580b30b6a3a8441b85b1015604041c789571eca16460cc89388a6b0bcc109820f0baa155c3908afc88fb0b4c1d885b10ed22fb417785811e1a3efa1d6ccb305dd08f62ad8a26841b101c1d88f791e3a08344ad88fb1f9208f42c18fd50ed22544610879705a6255c43d8fcd12b623ec44a888f07f610242058751075a155c2c289390ae616447c18483009639cc75043ad8ed21e5c43d83fb0812102c58786db11c508f67ea820d12b623ec7e4876912a230843cb888f12ae21ec66083fb0812101c20583b105a611f4023804b03520eb47218b050156155c7c18ea10fea205c0b8883711aa201442c85db0202004c29a838f0daa0ac4389823d03ca086a23ec20d12b623ec7e4876912a230843cb82d30762255c43d8fcd10422c147eb804901660bcc0d6855708fa3e0c750447d91b222d449c847d0a953f5e3b4879705a60ec443d8fcd07f6102420585570b233e0c2c88afc904316644104fd593c63f4e2ab89de9f93289c2c98fc89f071b6c57e48218b2e164c74c86db161d0836204840b07621da46c38e590ee6165c2c985831332289c4f18b0f0d361a4c7308e9916121b6c3cb896512ce24244108da512321d74390866715e20834585849f0c553de620383b10ed20b4c1a08f7912ae254443d8c2113ba0bbc3cb80b1155e2c3c584835f0daa3ef45854f798ed20b4c1a08f7908120ec46c387730b2e164c2c18999144e278c587869b1d3232f436d886f0f2e25944b1887b11222de65f68f8316f134e636f849f1a72330a7e8c00501320eb411f4fcf85621a6c38d4fcd802a005c1794fcb8aca277a7dfc1a51ec9238e4068ea111c621a47df8fc102e13f2604680890bb53f1e11d86d30dba08fc4378cbd0d1228ea730c08d1cc13f1665e81ad1f87247c3504fc1808e0b4c08a810d16f20bca7dfc5db0a6215aa7dec6670eb930fe61f8fbb9dc629e2746c33d1d193ee607780f10256061a61fc9f501b230fc7dbcf6316253ed61b2875c9ec7155c5804c3f8ed20b4c3e687c9187e3ecc1fd83a506760ad422488ad115622a443d889118420bbc6e0858107161e6c3cc8c79021e06940a285b10dba279c5158f62987f1da41698b0f163e2ba461f85b10afe0fec1d2896318e622444598b39071215cc11d8b4b097e1abc3464efb917a128a2c8cb7f101a16444248efa9f67377c56e4fb18cce2f72753c3a51d4d) (ReplayFast.packedGroup 6 0x267e13d83e887c31f641f08b55133e2cf40d68655167a26e45238a030fb21da41698c031d0e1d6c55f8a6b064a101c70082f110fa21dc5da8b9318420c3c8098c79029203045bf87eb16252f6e3b48b7f1d42369a4cfc7691806300455f8b47080e0ca475643e187c21f646018d5506520b4c5ed899f12ca21ec75e499f85a61f6460187510ed22f6c6aa8407000217748098c791a3606b432a899f0b763af443e8877176a31945c98f3120460c3c5bf8ecf075e3c9c06087eb16193b3e3ec899b1e2e03043f54ebd8fb2177468d81ad1e360bc41d78f19133535562ee898b075e2ae24cfcb1d133e0eba68dc9a7075e2cda5edc7d9088a1f6460085ad17b6177468d8965110e35542038e6903b226ac4aa4d559d9e1f646018ab89a373b3c3ec8c03157214cc62986d51d790f863ec83e090970a3c06c884b1a362d547598aec9a37346c75989930f961da41c085dd1aaa2b8c0d68f3b1d2a37c45558965065221ec6e08ae7074620247f1c5a30f113cee68d8eb31aaa2b8c0d6876905a60d0479d896510f60bc40588adc9e770d0432a81ad0f2e2b6c01a8add0162123c178887d176a319477c871104413cae0968eef8bd217bc28a85409aab3acc3e585fd1aaa3bba759c33b1d653bbe3b48eef0ead35563e585fd1aaa259443d82d30eb60c947598e9515ba3c7e23e83a317fe2b9a6aac7690f361e5c1fd8f1f0ead346e3e5876905a62ba41fd83a506761e6c4b2896b10f6221c3ff8dc105de11241038e6915763a4c53380b1161d212e14780d91096346c6aa8b3d035a1f643b482d318062afc1948de912ca21ec178875b06ee29ac700c0b1162535563ec8c03157e101c1948f3b0ead346e6aa8ce31a3638044b2887b1a360b4c78dc7d918062cdc55c8f27035a0ca417880b1161938063ec87691806380268dc7d91a36259478d85dd075d3c6e4cb89a7035a25e44b8801110f636d43ec8c031336262c7c08be706523f8a68dc7d90ed21e6c6f48d1b1e360eba6aacf2b1d9e1f6460187691aa93cae3ec8c009d9f1f6476786af0efa1e126aacb411d622ae2425c7d916aa0f8652089b3075e2d2a147c76905a603642e7828f1512283c4e58a87150a0f8453a8e7107f60e94425879b20261e6463c86d31506355453f86af0d1229dc11d865d07123cac3a94d55874a0b4c5b78943191e224468583890716069c0d7900490970e94169896512c625ac43d8c7f11221ffc68582ef16de0e241c5844b031a0964087813b01ba06cc0b9884b10a50f861478a8901b22a0c3e9898314220ebe74085a307c10a3e1d78ff90ed20b4c1474d0f9fe63fc21d7ccf71aaa0b4c06c9007075e2d647f28b011ffa0d0c4a085ad172615a453581831ff617a42f68abf09da101c1878541017e144c2aa43af99ee036468790011f0e2c447ff8b3b0d022bfc24782d30ed2198452189ff136a16b459085bb203216e480e887d10ee2ed44478c21107e3e0477c90130f3217d434b8b7f1d3221a41d780f91e8d40760d68a4313fe26d43b482d305e2403c0588b7f1d4229a46d381830a4e17b280cc1ad148627fc4da87690da6143436a86dd168a18d40e78b7f201e21f45da8c651df21c4410c500f835a0b4c2c08f0d05e22e940558f811e8620f65da883ca00333dc1a1865f13c2252463290011c8225046108943191e32343b49019203a1e64299855d201e16e4582501d868627844a08c212026143480e85bb0aba407a811c025005227bc810c1ad0439407e1a1865f13c225246328e411286323c4b482d3180a323458489e311022dfc1d78ba50d2a123477c501d8aba2c1280cc2d3191e301464689df15ee2bc40d68f811fc624da800c5ad2002406280dc08d01161c8280ccecf202f2bec80ac55d1619404e3b4840920131b743cc4c618d863182720cf31035a28ca687c0d919ee343c7c38aff1ffe2cec0d68661148627fc4da8b111c8225946da887b1f023f8c5f34f8786820ca45348ffb1579390657f8cf70ed203641c08e411ff6157c5344d0f99ee1da41a189e1128625244a08c8d191e3194610879b1bd21e5c36d900919ee1774767896906860b4c602865f201e3c3480881ad1a1e3e047988ba51d323e1c7fd89c6a023157457b500f96122abc6878ffb14b53b3e767900d8d5e402e00f80210c2d40263b4834313c225046108afb1c023fec2b48a648bbb400404880950bba17ba803cb531fd32bf42ae8b0e9fc717cc2fa8fe29b533fe43b48ae907f636a43cd896512d621ec7f44fff948a26dc7ff43e19d0220241f08de490230b4c05580fd1021400604880950bd93ffe7678b4c9feb00e402688d49e9f0b4c1d78f4e9fc70b4c2c08f0d05e22e7e5cf88069f03124434a8ef89d9f2ffc1f189549a1f0d0468782d3180a16040d68f3105e202c44f18ea11fc63a626aac76905a603646aa8ff9051f3e04800828f1d9e27fc5218aeb07f63fd2767c65f13c225244a58bb90ffe3b3c7f88ff795b6157456e4ecf8b5a0fd41fd87951c06295c066855509360c8c4a681cf03ee3fda147d0011ff21da41698fff13fe290c5758aff07f60e9415a8661006a3b3c45688ab1152330443d88911842088410f858107160e2463c8799034a0a3c802c14517f13ffe4f0894b0ffe40147f88ffea00b0fec7ff50019ff21da41698b5313f628fc5748afd07f60e9433187531286))) (q (q (ReplayFast.packedGroup 6 0x20a442c886f0f2e25944b18967198221ec4488bed05de2de40d28f7f0b121fb405b84c5127212042fb850f03ca1c5438b80df043d3b9e4c483e113213b0e4ed83e113a521f6204840708161da41698f6b022621f443b8c65111e30841c787970daa1b6c388870f1dce08fc437886b1d8601c2773c1a503260862504c3b10ed20b4c4d88a3f124a1e6c4b2896318aa22446c387731eb20e2c504884b86760ca44254a098226138465e891f10f627743504925880e0fec425cabb15d20f863ec8c02807b031c06c892507c2212c5228a09007a3fe2504ca0907c2212c52189ff136a0ec43b482d31dce16e42dd8f1712ae254443d888f18422fb42c08389202606945fc4f178b7616e41d8876905a6361c7ed85710b1a163c1c58ba510822dfc4b590129dcf0f844258b209dab0ec43b482d3111e30841c5901318f205147a84a0987c2212c1fa8407157a282419283411d9229a210ac719042a1c7a757c6930e3128261f0884b148627fc4da8769141230dc4ae8d871fb62c842dc8ebc9413212c1fd8aeb080e2af41d882d305de0284588847d1411212e1d8876905a60d0c32f89e1128625244a08c55191e22446d28c211b0e1dcc7ed8fcd05da404c7b586910d32069442583891f8e1e62425cf6b05a60ec47e687690f2a406c4038b7910ce15c47a343e196a60d0c51f89b113f60ec43b482d30b9e0f844258877186e223c610895d07120e2c3cc8d87051605142b88f4d11d9212e5a983e106860ec451f89fb05a60bbc0508b0f08fa299c4258abb163e16246c3895712ba31fc3ff87530fd63b52425c34307620b4c176884b07620d0c16982ef015611f43b4879918f23abc6c38957110e3cfa757c3431b530b4c1d889c58a8e0bba1f0c34307c20fec574840715760d0c1d882d305de0284587847d0fd6299a492c0c7124a27126d3c4e11a1f32f47e149c58ed23fe46878eb3138a2bac50f89e1128230843cd8ee70f2d343e6d48b52941329a43f5c1830fd5249606383b10ed20b4c06c85cf124a343c3cd896512c6330443d8c7f18aa22446c387731fb60e241c586910d323abc08982d307623f343b4838117da0bbc4f081a3034a290c5048ba5100e1fcc46988671052184c11f863b00d601bc1558da7050e3d6c01c821f0b1200d44dd4d0f9a1e3abe1a18a45007b00f47c34d0f88120ec43b482d3138a30142c08d0f12ca258c63f8c55112227846c3877314863dac34c8b790b122c42687c9c50812101c20587690f2e1b5478b8eaf1a1d3c5e16983b105de101c7738abd19ee3fec5348f0581622c42773c6db0daa16041698c050812101c1d887690cbe27844a1894918aa31946c387731ed61a64388880b1d323b0e42c80251d853b3e2ce859b1d313af62c6858f1d313abe5218a2713c216247d64d4392a222542b94d0f97da06942c08a431a1e27840f289431a86215a756c84112b9350e16983b105de31544488d871ed63c224e2c3b10ed20b4c43b8c37111e30844ae894b0f361e5c6c387731fb6278436986db169a1a4434c89b513fe290c74c81131389343e043808b14862fde32f89e11826087a4ddc0fd01f202da492c76916a627ec51f8343161e249443b8c371842252c3cd87970ea6198c3268f831f7d24961a183b10ed20b4c5f682ef08fa028453381830fd62aec2038de9109725944438c7f1cd2082c3a947eb86ba3b9a1f0cc3712961d4c147c66315f9031e06c828f018e2a2454287eb0f96272c507876905a6173c1f08a7507f60e942228a7b0b7216ec53c884b10ee323c4478c21107e22ac1c49013033211245bf82b317ed212e1d283fb1396283c3b482d305de3c3405880ab149e3a4c538884b110e20bc1878799018a25ac41887ff101a0ab4224484b87f622b44b2844b20263e7a415c1830bd1204619e89248fd70f8453a83a507f61da4169879b12c622441c5896b0ffe2594443887b0f96173c22282ef0896043c04c813b14f202c452781731d26210c538882b018a0c3a1f0c7cb130628441d78a82818f0a3c3b482d301b2212c1f080c71406291c5aa8aed07f60e9419d8d0e818f26ec3e585ad0ed20b4c22280c710fa21dc43f8c8f176a225461088ab202638044c88a1f13b62b7c6a185b90b762b8c5bf81ad0caa23245738add1f021fac41f8007102203f42f884c7017e2b942bc8555094e15f42f287850d6a1502700c3fb1fe1350e3e58c01088a031c43b8c210ed22b9436a8df31d2a2b6c2af8e00818f1f2c3b482d3018e16e42dd8ead1fde350c1fd83a513a23fc4177847d13de28cc45688a9015629844438c211d261e644178ab49a870b4c6028769143e276c57181ad0caa403c178882d16fe3a8405880ab018a404c74a89651a862aaa756c5bb0b7216043e5876905a630047008ead07f60e947f88dc1115622a40d2889118420e2480987990daa08fc4f98a371e093ab6600876915ca1b547568e951c062aac7578df29d5b0b4c78f4e018ed22b7458583fb1fe21b546aacc331151031e3b48adf1fda0fec7f88c011152031c58d49bb95d20cec1d283fb147e27ec3b482d3163e16e42dd89bb10ee323c4478c2111560e243cc844905160abc41f8b7f03322fda4ddc7cb06760e9451f89b113f60b4c4e88dc105de2ce40d28c0116862c3c23e80ab14ce3a4c55d89bb03b20aa47348b7f110a1fa468dc5f7126d) (ReplayFast.packedGroup 6 0x8461d887690ee61a443498a7f0d12199c7d1420f9396283c1d8876905a6084410a895712a221ec63f888f18420e241c5901318f205145bf884f10d2083c7ba8e711cde0d141798a4f01421faa10ac9cb1302283c78b8a7a84272ef4177421194f21da43cd819992c631540cc420f96de0bb40c68259036500f67388e6f068a01b45274003880e0fec5388a7507c22a1c001840714e20fd4542803d064a0d147648a4e807b0fec53a840714e20fd41d882d3007a06644ab887b05de02c47658a4e8333361c034c58914f500f603489cb1302283c1d887690b9e361c3b98fdb0d320a1c7b58c37129600f2053c1910365000e5438a8500060d1452783fb14ea101c538806d99ee3fea001c00300d3255c63f803d9f4a1d4a001c9cb1302283c1d8876905a6361c3b98fdb0d221a4c53f80030f2e259443d8c7f05da1d4c0d18f8e80071a6436d870f1d321d4c5de8f6a8003031c06c803d014e084c107800106760ca4773848100020cec1a083290ea20ec43b482d30b9e3b0c001895712b225446608da5111e30841c4838b20261e6463c81450daa2dfc409881710d2237c42c8939033208fc0f281a90d360ac42b686610976086a001c00106760ca476183411e2e17ea000c215042200041d8876905a601a41c382110002000c43b806c8007361c2ce87691fb6166c65e886f07621624169888f18423b541c49013000501b61088da91b0d01a63b4806d00d201bc2dc8f4c8423000410a821080031d441698001180a0c0c6478ee71156380210ac9f107621da45198215146e300433387d9143e380445688ab10f631545f687730346362210ac6490daa242c80d421187621da416985cf042208541c3c95712a2257443d8887111e30843ff8bed0b020e241c590131c0206940a2823f10de01c4013830f1d8508563b488ed13c63c5a108c7690b7231e41a788ec841f029c109838705a60ec42c8895710f63f344a88c21111e25646d2895b04220d041fd8409080e1d443b485cf1d861204261820f0d321a6c10a87150b723a8474c886901663f0407c88188e2b08441a0840707f617ee2fd8ade842b16b42be85890e2a1c5a107c2d3076221ec7e683410f2a10242058769042a225c750881311a2237c41580390cc238247e7820f1e9e2e92108c79507f61024203875107621da416985cf1dce3b0c240859112ae25644a8887b1b4a223c610847d1e1a2fb42c0884b04221a6474c85b916f1212e204840b0ed2225c4098e9911be20ae296856c8b230fec2038d870b12164238bc3fb15bd1c563ec882a870f0fec20383868bf7143c261459195be15be1f08ab08a1f1f6474344c394ae1f647a4438795ba0f8455742878b3e16e474c4213814e249451f89b113f62c3c42583b10ed20b4c10983b10ed20b4c6c387730b3616746048cbd174a247c35089dd10ee223c610838907161e6463c814505162dfa109c95712a221ec4478c2117da160447140a787621da416985cf14123acc053879b12ca258c4b3887b121231544488da51f9a361c3b98fdb07120e2c34886990d26044c1c387f3197a2e944038213107621bc46983291d86130c2c4850f0b2208fc03586dd050e24e408080070bf619243158bdb096200e2287c06d00de3f4408044c39d660ca47618113070e201c484876905a6173c261859f0c921b540e9850e870f1da4031806500ce287c2408a330fb23ac46008eda842721ec16983b105de2fb40d281a302263f3466085cf0fe632f45d2882910de234c11f806b00de1b7415582871eb616244dd82130c761c8410f80350071084e30987570fb22b8a053ca091d66101c24080a681bf1a4c39140a79412101c7598ec30426029c3b4895118421e5c36d82d30762255c43d8fcd1b6a10242058b7f01be06b432a86931ea6181206fc2130ed2254461087970daa037c75984c2814f1da44a88c210f2e1b6c36a89591b4a037c1a08409080e102c75983b109861954349856f014e02340458722814f255c6da8655035a18142f98ef910f60b4c1798fcd12a2225444789591b4a2dfc053882511920e1c4dd84dd1f4115be4ed87d91ed1029e6da8655035a18142f985f51df221ec16982f31f9a33045bf8817116a3d0c42c80a703ca3dbc02582b109261c8c25c821a8427037c1928409080e3acc1d8876905a6361c3b98fdb0d321a4c7618ee70902084c2c78ebd197a201c36d886f0f2e2464261896512c6242444881d3047e0e3c287c0fd0fce13162fb893884273acc203876907621dcc34984811dce3b0c34c8fdb1b0e037c204840b042616747678f1d0fe632f441d886f0ed21b6c3cb89671b4a258c448896512120c9475982d31232130c0e9823f071e040405582f30412083c31584fd0e41084e75984811dce3b0c192876905a6173c2cf811d0226246426186d50f2e25944b1887b1212224417981d3071e084c5fc44c386820c943b484c31de1084e10781a504260d043a8876905a6173c36d879712c6259c4488da5071e1c8411f852910de23342b744c38eba1f6477640df8812101c2058eb307621da41698ec31dce120406f895712a221ec447889518422fb417785810f2e069436d8b7f10d208fc1c7810f01322e9478487e90b1a130a240ca1f07c2285a06fc76907621dcc34c8d871fb63acc2038ee71d861024169887d1d321fcc4058cbd0db6)) (q (ReplayFast.packedGroup 6 0x24c4127868e9f0f325c254497ba03e264c4c580e9137e10047c1897f00aa007400d86d31fe603ac2aa897b02ca05e40828521010a0a7c7c383a112d6263c3ff8d0c9fe7407c074898b05a226fc4c98327080202fc187888712ca1b4c7c3c00b1e3f239c3b3879897770a9421e40e99f0625fc005898b05a217043dc87ab0f5e41141528bbb127603a44bd80e5019641242f6497b92f6007400d80eb0aaa05e449740e993160a947c1897f00160b4480f8993064e007400d80ef01d202fc0428f87061e1c0c007888b1202252c5b94bbb8016016400f8be306f223c45dd8ff3134e3c7c4985045a03e264c4c5805500160fd41fb87af0f5a23a42e285c72089359e02a800b0b8a171c726808511ce1dac49888e9049e10b41d04bbb8f7e1d5c31d80590f561ebc36982a5177626ac64b8703010a15040bc8d66a0ab0eec20082d1064e25944b5887b110e1ffc176830d20a7081c828c3bb08913d760d48f5c9e170ee47854d0d864e0fdc686504f853e021437f8254a09b0e6c4744fc180163f02825c79b18f223ca824c5170109411e80f89931316015400583f507ee100447489bf0f6a1eb43d785c90b9641167268085053e0e82821c67706f541063ad87570cea0dea80fc00b1c1a40b44db800b1246155c2af89a3203e25fa81fc3ad0ee5402e010801f0c76185278ac9a71e2a402a81ec40f061e05243cd503b8d3a3be426e8770a073026407f4fd987823f6281bc40f01860c3a4fcc00b13f100de25e8569006d40d607a839aa06715844cd5031873640be0ab8104a05b002c8008922a0570c3c05f80eaa053002c70650279206157c491501f86ee407a812c59b0ee1407e00e801b0e1d40762b38902a033002c807c5591c19226e3f9889b0789401e31d8021003e19446724d3f9a7e0bfa802c7531fff20fc4a04bbb83b23ffc5dd50018aba266a7ffc3250652371c4c34ffd87920e62787c3f91e1d33ce3dd8cf281b7036c2254117889e045c2244ff58f721eaa7f9c00b0be224c437c89aa9fdf1b6c2da87969fdb0ab472a871a9fcb1f4c3c44fd19ea225fa78bc021003e3c5a7e6c40d1caa1e627e3c24f0d11036e0b280bf003a006c06d80eb12fd3f0e200830c9f83195c4914d9b8ed2366a7dfc7611a053eb62ac89a29f4b19640d68bbf977e1d4a7d1c16102b60e72074c01d003605e40ae80e89f4324ec2ae89229f1f1a9c30b4f878dee1bd40424f839336157c4cb4f7f80aa007400d8f269ee317cc2fa87e69edf015c00d801f046a08e414a82ce9ecf0de43ad4f5b8c76002c3ec87bf0faa264c4df800f0ec2124c3498b871356255c3378d5711e1370e6e18ef89ea71d8436a8e089ea3007400d8f669e9b369468f4f4982ca179a7a3c2b513993cfe3ec8c909e7706b432a82b517f222b42244f2781e603bc0a881869e3f1abc3894f1d81663c6e248848b17353c6615a88f09e2f1a443498617134d3c2641f89509df705540c34ef18d661ac40304ee787ca0f9c0304be98f0e1e141f283e717d125de3c387850c2604d44bb4ed584ee049c1f94ecf873609bc1d04ec385a218f42f88c3b12c2076448383bb17d62e4c31383111d670c340a388a29d630eac7454c1b8e32306c3a94e01820a39340a785e69bff07043094da9856a197c3904d5787760cec0d68bf89a9f00e46ff88d29a8b0efc0b5845099a30c3c42583ff102530263b98771077e0ef426c8ff497f336d443d860517b71d341764bbd82aa06125ccc42b07310e561ca876b15952de62478a31907a180a489c1c10d661ac417c82fd0262018245aca31001a27b2439c5f505aa24e2392c1a7173117461e0869f0ee515162fa82d5126d124e3b086930be218f436a88730f2e124c3128c7b1a9e2454484801909ba323462a892d17ca1dcc80d8719023e099402688970ba2235425b803889271b543b088730f2e18f42f886930e4a1424489892d125636d462a86030ee211e477d84dd116a15142494a0986b20c6a440c02b1101244e3b086d510e61e5c284872500561e64489814b0c7a17c4349901b0e32204c3fa88d1118228243018bb512b21dc426c85d1007128262848479094521ce36a863d0be21d84349896512c6259c6da890918aa36945f28603182a32ac6ab87710ee6406c38d826503161374140811f174a32f44398853056e30340d847258daa18f42f887610d2628243cb896512ce36d46d287250c05282636a8a090daa18f43498b7909621c625bcc02b0daa18f42f887610d2624b449589291b6a31546108be50c0630543b887730f320994246811f122622065d28880941318f480d892d1b6a341451349138daa18f4349828d050632ac489871a924b0da466848ed8b921c0c3d948e38f823a1a46fc7c71cbd23360ab80d09103142443ec14b16fd212e187828d062120ae05182d705dd20663eb8f708e2f19643a94715801a00ba387c18301e517ee2dc8cc28b23157c57f4581868622022b6c6e70c69130e3318752897735146c344818c9a1d4a1c3c52109510a1e29e85ee842b250c3a94211858e1d0a0ccc18308e1031e2b48af0800703640638001150a000c0cc420f9eea0e220ccc9cb1302283c1d8876905a629e41078a8703321e6c809879918f21b4c36a8a83150208444ab895110f6223c1c4838b028a01c45bf886f1eea2fb41798325015624e47a18fbd14fd) (ReplayFast.packedGroup 6 0x7400f89711a7e268c6e3801b130e407c4c9898b003a007c4ab895d110e31fc3ff8f87136e3b1417f89ab0746036c18949718016371c00d8987003a007c4b8895718fe3e1c4db897905f925c6008874b0036261c00e801f1a7d004600d8987203e264c4c5801d0016007c67483f711d2004417f83d5127a27e44b880110036261c005801d003e266c4d182fd1b8e255c63f8f87136e25e61b8855b120525c61d1800b19ca1dd2008d01f1326262c6748401137e002c7c187b90f8624f40078f1700163b1449d8dc71f0e250c62a89491772006c4c3801d003e0bfc1d190071b4a262c80f8993080226fc1ff83fd07ea25e44b880110ee61dec3a48d670f6624c436986f91336306c38d89010b3a166c1598625174a13f45bf4f8399d2262c80f8993080226fc1fa8e5e9d8b262c80f8993080226fc3df904499d333a46e3c01b130e0c946e34ce98036261c80f8993003a002c00f8ec5110a2224443888b191a235c5dc88ad12963e1c4db82fd05fe0dbc1b883a311e2240c225844905520ad4157816702de05ac4d989a313561f546748c97120232644d385f11c1a25e44b880110c52189c2858b7f174a124430184e101ba152a7bfcf8312053b160058ec5115a31fc7bf893b1f0f006c4c3801d0016007c17e903312fe0db447887530cb2402c4d34f838ac238327bfc01b130e3ca600e800b003e0bf41b88f8312053c562c487630ee93b164c5830f0036261c80f8993003a007c17f83a301b526ae00d8987203e264c4c5801d0016007c17e82ff06de0e8c478844903b20ad44d58bf313653a1615a8d918a621c824e2c3b71d89065e1db82ed01d3097c22440858b26361a00dd01f1f0625fc04280e9019601fc4c9898b064e0b8c02b80550042007400d800b003e03ac0b28efb02a6053c2aa849b032e26fc3d787b30da627146868e8511d20e841cd8d9104aa1a141f989490dd21be430b9047177224044d38b5f195d27160748f8312fe032c00d801d01d6054c02a901f010a3bec0cb89bf0f5e1ecc4cd89a30016239c2bf814f00fe264c4c5832705c622b44558c7f18aa36444c78d87127a1ed44e24d9180ae015400583a1073609541f986e90df21ed40078d9112013a1680f899313160c9c005844b1a1a0e8c8264197a03e3e0c4bf808501d2032c4cd89a30016006c00e80eb11ce15fc0b2813913160b444c9832712e2004420087670b6233ac4b2896312d621ec443893911661ffc785830f061a065c2b985751a1a120c04e8e8501fd25ee2c98fbe81d303a44df800b12f63c5278cc66d0c693c56005901f1326262c07489bf080202144d18055030e3e0c4bf82d1064e007400d80eb017e0c3c44389650f3616c447349c58ab224ea074cf8312fe407c0428055030e27140744d9196e624ea4e2c01d0036153c07540e981d2021402a8059138a0e8c6c889b70f6a169c3c44d91933602147d64d4790a206ca4e2c0e9203e021402a81871346002c4e29047203224ea69ac5090c4927160428f8312fe262c168901f13260c9c00e801b2056268c4c9800b110e22b422489c51326002c1c98f7f001e0de478c40e9a03e021402a818705c6015c005893d07e6351c80f808513463e0c4bf801d0036002c7bf80eb017e03a44e2d00f127503a680f899307763e0c4bf898b05a20c9c005837911e20c3c4988887179e22b4766800e810b015c02a82e3203e02141f980e9137e17047c1897f1a6a27146a3d01f1326262c02b800b07ea0fdc4748399209e1eca69ac01d003605e406580ea938b002c042893d138a33963b188e6938b262c168901f13260c9c0058085127a0eec7c1897f19ca02fc1878d47110a323c4e2899a99cb0eec00e801b001603ac0b2899b11ce112c2c489979156315468140e9a03e264c0058085127a0eec7c1897f13160b44193897912e2007400d84010ec203a418780bf01d6059422588ad115221ec61082ef0f3231e481e85df812e20ba074c761077625e44b88011110a221c62a8c8f115a25946068fbf05da4144225879b0f3231e413384e102320a140a08ba6810b3e0c4bf800b13160b4480f8993064e007400d80e9137e100404285ad11ce1d9c2ef85e319d6364407545df81d226fc005808511ce1d9c2d6901f1326262c2008f8312fe0b44193801d003633ac4b2896b110e1ffc18780bf01d605942ef8f290895021680f8993131603a44df84011f0625fc00582d1064e0b8c00e801b010a1f2c3e7893b001e401c3a9894112962e4c3ff830f017e03ac077816506fa113c1028e3b209225ee3b388e6810b262c16880e9137e407c4c983270802021405f830f1116252c442897b1f0625fc00580590aa2239c3b389371e2a17c44d589310c6618e431d89970ea626dc3ad837901ca07ec2f680830a81265e354866d03f60a6c344408592f603a44df8f8312fe002c00e801b01d603bc2aa81790936339404284a70a2624044cb901f1326262c2008f8312fe0c9c02b800b1f0e23c41658ce903b2361436a89b31a6a24c27c3c00b06f2400449d4ce581d226fc00588e70ece407c4c9898b08023e0c4bf82d1064e0b8c0108059003e020c13e84cb1f0e24ec1be820520921d4c31d8fc119c941264bc89711286250449b8c2117261e6463c830d207a188440b81971fe721640f14f87810626fc171800b06f223c47c3800111d2))))) (q (q (q (ReplayFast.packedGroup 6 0x73c0f88a11056a086402781ad06a1013e04a804f1c0231ba82cc2630891415e34887110f1a0e8c22450498d264124301504f9d8a112a826cc830f3141265da89590ee1411e20a9045024a2e32822c35305f540ce1d58aa8a05b0b2439f502b87c62e3a814c3d50731409e3ff84489f2b0c7c00f831c939b0fdc16c89cd1f2a0e2280fc2510d19403617e82f90262403280ec2f920330f441e98060a01f0bf417c86130c2a04c4279900d84f60182805c24f07320a94344500785064022800c66f18513f463b887750d320ed440346a18c021a827e0c4f5026a01827d6c12302093e867c785a319a230c41eb87869f1f1e243c283d918613e1e5c783e70f113dfe6da887b17b6181a7b7c66d03df07bc31a4f5b8d3a345a7a8c4250f5d3d363dd8f338e0a3c7e21187ac9e2f1f0462f493f9432003449f4ef18f3231e402c828516fd3b9e00c80170c1531363008bda941b101c299830d0da63132481ca0d001a240a761c2d1064e0c32740ca6f153a2a345508a911d162a3a731c76b126d38de1598ba697d31a2451e400b80162fa271ac00b1dcd1c56005871498c3002c6304e1580163bc2404c00b1011244e005891292ef002c4bb4e0580163cca6f3c00b1d0137960058e369ba3002c731407b801601ea6bcc00b1c6901e60058078805f002c017407d801601f2018c00b006100ce005803293d3002c4f446bd80161af2668c00b1bc9329e0058e04901f002c4074c8b80163742618c00b1915255600589549837002c6184bdf80162f7a030c00b00c12e860058ba0971f002c5c74bad80162eb24f6c13502520e724d3c3291d8524ee27284ca91e309b412948e58252041246ec32d05a2379c3a9487d89fe21f243cc00b11ca1abc35b8b8f07ce35e449d8879194e379409989ed05f60bfc2b381c706da240a43cc00b0d5e23f46bc893b11ca2e3c1f386a9001e3c5c4a68f5116de002c6bc893b11ca1adc70a800b12961ffc4a08b93129236944a18c8d0d5e23f4354800f1af224ec32888e5171e0f9c08586910046233c45387891e2e1ee44a689ed11ba24fc4d38c1b0e3637dc77e852b055a0acc4038cbd1e9a214c43c8cd091bb002c018802f11ba0c8c18f88f107ea0d5c15a8f9b1205329e00588e5171e0f9c6bc893b0d5e1aa40078f17129a3d4447e8031006624d45b78ca71e3d3d46192834b05f602e44814f1f80163c7c49f86910d5e23945c786a9001e3c5c4a688fd006200bc4a48da51bee23744784f1f801635e449d89350d5e23945c786a9001e3c5c4a688fd0666269c2008b6f1282308478f49a7801635e449d86a9001e1abc47e88e5171e1a444d3800b06662dbc4a18c8d0da60f9c3c48651006200cc3dc89ed0c7224045f281a305fe02e480e49a780161aa400786d3006200cc4d389349e9b002c1998b6f12923694328810b005e00b401188a718361c6c6fb82b311e23984061890306da02e40774e159bca38526bcc00b11ca2e3c1f386af0d6e35e43da878902663ca617d82ff06de071a6bcc00b005e00c45fa893f11ca2e3c1f386a9001e1adc357869100f201ec01689351e2e10f44a682cf08023ca417d82f9026604940e3878918de08dc3e588e90c7619bc4f687691202248c36a85311af13ca61f3800f11fa0dc41b7890311e2071c15a865505fe04cc3c487cb13da3e6c4918f4d115d3c5e1f38f1712760dac3e6878902660bea78bc8e5075e385680789ec994f1b4c4d3c6d50c7224021d7c00b075d268e3dc878493370eec3bd47258922122c392498783ae3cb431343af8fa60eba4bfc35b082a37ea190c35b06412416067831c803b0d8c70a40118842237a005c011001600744c3890506b20d5c7bf893a920b002c4bf899a803b002c8148fa12052241400e89a292ff269c49149058022156c4bf836512090076653801c934f00442af8fd0803b00744d3800b0eba1d6c3e58f5b1279329e814801100160d9481349bf8cee2fc229ac53517d926de37e8fc693671be43d647298e5217aa4d5c66d194d04863e58756815f05ac0578120931f16ec3cd498b819e0c8a4c1c405174d24167a8801081b71f343ac4059827e05043cd40578f661cac3d7405586ba00860668ca8803b262c00e401f854207f200ec00b205a26dc79489050022015c0108059003e24f400e89bf1356036c00789831e2e18ec33a866711e2240436a8001132623a44a6835f082a0c6c0fe808305460a6c30b898f0d99007681689b70042007c00e89b30ce2185200ec05507ea007202ad02d136e1c34010801f00aa185a4c9c2b50776382202ac9830cce0154008805700b21b344c9831b06461d542a787ae9327002c02c81fd01060a8c14d898f89961a3a4c1c021003e185202ac01106c6384c33a87c11edd0076005893d1e2e1c3481689b70022015c02a801d003e1084215899307de263c17f8765120a2e1c4ae87ff1d4e260c1b186751edd3e0e22487731d8b31544554dc78eca1dca4d7c0cd06fd036e06d89ae9357002c3b089aa9acf05ec2f34d3f8aba3832674c35505f927e614689f899cb06540c582ec93f30a0422449ab927a262e80689ae92f30b7449b48e7812e2e6a06dc021003e3e3a00dc54b0ac202d2008c00b0036261c4c5801105b223a44bc893d01b6266c2c488e692f3007400f897187aa0bfa06dc00b1c1a00443a5801b130e) (q (ReplayFast.packedGroup 6 0x3bde5aa876116ad21e6027910f22221e0c5c781291dee0e7c1288878977f19445df4ef7809e443c8888b8f0b463bdc7cc5111809e3bdc887878707ca0f546688f99958e3e6456542538d1a1a1c14f82529f3315642ad8ad50ff22952474c04f001a23a277bc04f221e1dac77b83e519a22c1458b91111f31444e412882ca223013c88783811d061dac77b83e5026a1e0c1ef8e3509ce445488891130f5e1eb429187010b963a3a889c04f15be0e8c1c0868d0d0e0a7c88986ff0df2003458d843315623a2c82d8a7aa22b013c3748d78a2270a741294ef7809e1dac88788090b462c5c582855916421d6c3b583711ded4446569876b163d443e0278f870f0944360ec864f0c5108b61ba822ca217146426551098cde18d2883c1bb1c8d441638287b28e6f17a439b85e6a207199431a51018b1236f287fc63f153943f62b48a92a1f70ce454650f98fb640b242ac855109943de1de82b3089143d60c185ec9823219c403419392961ffc4a08b931286224462a876507560b646348a111fb639a41c5838909c2044c40389f90326304281cc5790ae6051481c50f38b8a43c637a87aa8b2b14442ca50ef92c614ca18ac40705b20c52876c5410bc935c63b08d70a1d7036454750e98ec236f41a78ceaa1cf124c55050e584d60b2a2f0c04f0bc206044078742a1c705a473050e1891e412286fcd9b069e284286ec1f90c69436e50890d9869e3db286bcc21112a1e6c3cb85730522141c46350d5951e0b645464d15864e3452869cf090ee1434656681ad14e528165028a70a19f0c9c19d8a709d032a4454783ab1d0143360ae8434a1972b4c3498acca1932a445468a51151e0cc41fb84d0a18f190431e8afca18b2b1c0588a548e2b013c38a50c3835a3592860d0c1161536e62f88db8a1832ca42ad8a629ef3390c7bc8b06a17f07b418d50bd86c60e840cf81fca177057c8554ff193a2324c7f850b9886242ca85bc5c9216b1bfc3d550b38e021eb2858c2a50e0d42be3488687190942b60ae892ea1570a8c84d50a98ab6294a84dc04f2135429e02785cb001a24fc01890a5805e0c8a851ce430ee1283616c8a0c8003081400040038f22000a2d4c04f024a01822d2c5a500ba16a26a7c08d1a9d3cee19d8f3a80031e440004f918ed23e42639c76918e51c9600b872480070b8c0014f598eca3d627c5c7651f153b5e0148ed69f4b0d0c7d24171811205c276dc9a91db537ce3b48df29edb1da47b649c5867627127efc7651fbd3e0632a8f809fb71d947ed45858ed6161283ac76520e925be321896e9edf1bcc7b7487d811a21f22fdc7670bf537a63b48de89beb1da46fa50a18df218e27b2c25d1ec93ce614d8f38a13f146425448f1833a23c2480c04f001a24024a6c04f001a253284ec04f001a27a2458c04f1161426e0068030a1330f3c3c45097880e39a284ac1bd1915424e1dd8d65864e3592848c40103b23b0a847c7c11921423605182f09433401c50c508b806a0d1c110508988560c6a843c0cd06ae0c7a633c03518ce1fea842c67117f9420e3388c48a07f1d941d8903ea10302c419582eea0ff0eac7a3507d86e21d7283dc67520e141e61b682fca0ef0eec6bd507587621dca839c1c106ce0be2838c3790eb941be2008ec2a0db099413082189873073c61c506b875628447628f46a0d30ca40d68ef9184e3702833c19d038d41961288688a0c707a418d4d2587ee34924d3c693134d4186225845105060ae282fc6e90f8a417620d87aca0b70dbc3ad503585a20c4271bc7b50ead387e2fa818b0c0928a63708bd5051a3532027c04f145132261888c89043937e66018e8701a120066b98798809f013c4004d6b8cee1d726adc261057135362f886269a3b0d647f04ca386921c5a526c697100d1e0619784010be2190c0ec862712362ee444589670f023f0a485c90b1bed29260ec8df8948b16c46514a218d521e1250ec6771851286636e8720809f013c514477d8232112a2eec3bb012b0b4417740758b1e16345d2404f809e28842ee87d900e902461df80778b3a1dd2027c04f00eb35345224073890a152a027cd1d149a356c02784011ad62862027c091009e292468e8a4d0efa02542f385ad0ec21e6c4b188b318aa02443be80951ab6179c2d68d1d149a013c52484410ec201d403980771ad610f474785891e2a31a42ba83a3206a2872700c333062535461568e369a931a6c159871a9a3b0254048877d0b82179a50ac5730ee212fc50a4ce78cce1d625f4c6dd081a2f525b8c0b105e929061ad8dfa947b06f417f4a398dc22f5251ac661144b00d41a38ce6942b1a443434a118eca0eac3b9477f877a1122049c4ff0a1a1c62027c09501221df42ee87cb0f9e1ee45228e1f009d014e3348b7080a30ad4228404f8fa62884526807700a6013c51a805107f628740498a3d0d5e1dfc6a887968eff01d403980771471024e3be8a4100ea01cc03b896518fe28f47cb83d506a20cfc512408f8cbe34ca028ca4d009e28d43e98a211482024c047807500a201dc6a4896518fe2894192833306920cfc50c8a11142a070468e82f9045e1c2c3bf83d51e722fa26a4c07500e601dc3cd8a398ece3a3a027ca410fa628843be8651012a024403a807300ee179c74787671a921d4c4a4894118ca3084675879b0f2e28641fa83fb0daa287451c854f0646) (ReplayFast.packedGroup 6 0x469e16991a689cb139424b5217959e1b54569521595aa2d6c0018aa2a42739c43a9521195aa2a8c169838aa41f2b5c5ae80031549483616983a50715482e54f800315a1482606c8ad8980f301c4c65207810610d2868d0d1151d4816560832d154d480e1968ab8a4031f5c60151ff95f62cac8fec56514c92dae1b682fa96c32d8455e832715d52d865b08b6aa3f71f443a151f990821d3a8fbcc850ee547d62498b52a3e72c4c2ac8b30a3e3017402f83eea3df2b8c1dd8a9aa3db0ad457151eb854247a612581a0a3cf10b4217800ca3cb32145a751e38ac229528f0c2a5053a1a228efc7db0e85477621984310019476e3eb875a999f0b4c66751d981de03c409580bca24b449453e51d79b8a181c54f81ad150547567378752a29f0dbc8a751d386de0be21e3c2d1078d37166e28b36a3a31d845a851cf8ab629828e6c2f905fe0db405d51cb95ba158452b51c9970e1dc456e859315c1471e2758496a38b05740ab83a0a3872d1c2c48b1aa383017402f83f0a37f03cc7248cf6a37b06b419d821ca3771f6c87a51b98c7e353460ecc1d0ea53f8e0e08367060125563e98fe312a924d62e185bf001a24d2143c7db050d46de15f841d08e91b061f286c10f0d46d609485ab020e13d4273901ea36719cc27951b18df21eca8ccc1eb233146b631986390cd207ea8d5c66922ff06ec5ee41bf837e0c028b4c0cb0e29438e871844ea14f19a431a4e9181f23a42852c3491d9924c615081fa8f6f172c2e4909a8f4f17043db4553a2d2172449887a70f46429c0fc8323214a154c7224931a2d217242e589310f5a10c484e4931a2d2172c38286f922fe24c28b4d1ab235a1ecc8b491af9bde00c419151ad886210cc3d2917f00fa42728d5c7af0f5610cc8b491a9925e15528d3c3b120ea4696756838aa34703342aa8e5f0f5610cc49751a18b8a3fd278cc6ef1e3145a60679168a33f15842ae8a58931710cc4c5519d8776112a8cdc4a719e2109c214909ca33319a431b518b894e107c20e918aa32f10541cd51958a8217ba8c9c2970e8546462918161054a00328c7c41f11620d4c20e8715063d4636253918b801a00ca8c4c6fd0df61c528c3c8511015461606784331bde01e2813d02712b9460e1aa8dfaa3030ad4704517f83ee00343818944a2fb04b40c2515d86aa45728a8c3ab09a24544455517b826602ea8bcc6ff0f6545de02e812b22e145d61f7805d22e704b409a91718a82179a8b7cc8b0176016c0e3516d98aa38b28b5c1bd05f945a638187050e29459e21587b2a2cb0dcc0c180ec993b32742ed516389ea1f348b18473025e01841388398a2c713d413a806122c304a41cd515f9b9e1eb437a8714a2bb07c418f515b8b1215e21edc3dd07b6018242ac3bb13f211241768197040e078c42a81b291cf1d8420086210bee239a7c9c3bb0ec222b44ab896520a2112c6068d0304c63bc408c8f92a2b30f5c3c3827111c9324e2248c9305d91e2e1eb878aa2af1ee472f515586c61d725decbbd14ae0ccc5294bbd86960ce45554b9b8bde2ef42f248e787760c9c168879912ca258c4b5887b110e31543ff830d061e340c5c3819705de339408e84e111cd0e361c8838d05be0b841da83b31735454e07e8f42a2a3315460c4f9b856a3e6a8a7c1b905f11afe3c487850d7e38d275ec9d10be2318a03ac76b1286250462a8c21202601d475e86db0b721e5a75ec40b1fb61dac75e88131fa101d64a08c212026250c62a8fdb0ed61e6c63c85bb10262dfc03a8fd0a2430fdc890514d849a00328a5c7ab0f5a05842e284230019452638287aca28f07dc0f4867e8e73179c39c85e8a28b0e7c8a1c15902090f2e1e683cb00c145061ec83d700c144fe27486d09f431f3c7d0513d8e061ecc28f8638a277105418d48c78f3231e4463505984d24162074c26501d144e619782db03a23f0a60cca01183140ae8158a7f0c9a2cd2815c63f0cb22a02027c04f20553f060278fc0a01b013c806501d809e40727c3c04f1f0d3e860278fa09f1f013c7c7500f809e403a679c04f19e50ebe02783ae8017013c0054e35809e38d2630c04f18c138560278e149013013c4044913809e244a4bbc04f12ed379e0278de69bcb013c6f24dd1809e37426bcc04f1af10036027800c8d7b013c35e4cf1809e33c2668c04f19a1329e0278ca6901f013c4074c31809e30c24aac04f12a9306e0278c1a9717013c5c54bdf809e2f7a01dc04f007524be027892e80c3013c0304ba1809e2e825c7c04f171d2eb60278baca26f09a444d48e5873e0e640ac88e4a26b17c431f8602a2670cfc5b94fff85a60cfc7ff8b72a263049c082512f809e38d43c3827905fd311e0278c46a25b1eb4855832289e7013c0e08dff0c2a13cc806512b96ae1004574512997d62e4c88691278e9a0c42892cab303b22ca2890c3332241448e2f485ed09da1502890c1930ea5447e02785c11cbe1eac217892f223b03442aa5019809e406288dcec5142142b605c836905f53dee41288448e53013c5c786888e4f1c9c3944987809e3dea285c04f063e18dc85686348887381c38c43c78652076432185f1035a181c483891117d62e4c4328c371a9a18a41868311130e086417682f10a16051c13084430236204c1e35119854607ea88bcc831a994456200879ea2233e645ae876316493e663b087671645))) (q (q (ReplayFast.packedGroup 6 0x4e462b08b0a9d3f1da474f8e898ed23a229c7cb8f0f194e362ac8b0e9c2f02e470b5387a70e2c3a9c5c49316594e262be89670bce36942938718a70f1584533538584a206829c1c33f14a14a865aa8aed25422b5a9c0c12b025a0bea9bfca5514ae31a4535537d961e124c589537b962a4de62b08a6ca373073c8dc5377962a4dd62ae8b02984f181c6138d64a6e70b4c41f4243901e1bb412153718796105c239432186b6418c190536f874a0cfc224536d95960b4c54c5061823241829b5c5970d3a36f29b4cd4d051a1e629b3c69f076638f29b2c5d1100d4d8e6278ac6a6c3123c56e535f95264d762ae8a94a6b70dcc0c18476a6b32b3c6348ae4a6af4cb42ae8c6915b54d5657b855d16114d4e3b089571f26260e2018982a6a310a42138c4692df25bc5bd9348a69f0154547534d8112022c227534b89fa1892796c55915c1178637682c3082e178423942839e5a2f54141828d04314d2634f83bd1c794d1e5138559145d4d160eb86e11a994d0e2708602a6831584535477d92961ffc4a18c55077e1df43ba533f98aa323434e913509ba36f299ec02b005218a23bfc2af0efd419e2b08a6080ef0f0c03b426d84da419a4c1c09113054cee248869d0c05048e0a7812303093b7e36f8ede818f467c0638a5aa6730d241a58a4ea66f2b1c6cd8adca66b2b4c2998abaa6672a0c55c87f716814cc62ce859b100d46061d59180922707044898616a65f1834358900ca65b2b142ae8ac6a6572a4c1968aaca6532a541968aae9b4f04746d3532787620b4c1c4532586860d34528420d83ae0832991c0d301894c860b58ba6a63f29cc19b8aa8a22b0ec46804ef7a63a3bdc3b08b47157e2bb436a9114a63b1e6c3cb92cd0daa4b2a98dd21b0f314b7e96f8b5aa6331bd43a153178852109c0065315a07a20ba4bac9750f314c4e2f284670bcd4c463768fc6a5cb105c972530f87821dd215dc81310e20aea986c39b073e0a7412a4c6786520b440ec8c66a61709dc1f9530995d60eec551530781024c160a891229c07380c79b530396b62b549518aeaa6032c1c2988af0a5ff486c5a852fd94f2076455752fb90f6424a97cc3ab15b14bde7058b06a5eb2cac2ab8b0ca5e72a145aa8b3915a62a8453381ad068214d291cd23924614bc6239875508d94bbe5628a7715f22ab467a8adaa5db0a7c14d8638a5d72be42ae8b0aa5d3355c4ab52e7848a0e8279ecb131e7a2cc2972c2c308e54b8e57b8b090abe29828b8c08122e1394619b8aae96ef2ddc72852e1952a06b453c52df957a100457552dd95c633ac55a4b778ab22dda96dc55d1559480e9018a9e96d32da4199833714e94b663de8dcea5af0b2c3a152d5a4361e5a969c51f0a4618e2968c24503414b3e5258a07167e2a2c55383c715814b368958abaa5972b942008ab6a5534aa458752c984a20e82963cab908022b9a962cc2125872ae46758ae6a58300340f391e8a57f00340f991e9a3d2003295ec68724ea1c2a95dc9d714362b345398acf078e2aa295cc6d50f014ade2498acc9d633ac45ae52b583f20c6a959c6d50c554ac65738ab916823a2c5414eb195b22d245ab8a8b15de3ac456052af966a2a0457289d115394ab65bd8602a0d71a4c83552ab856a35d2914d22915d94aa65aa859316594a9e17f82f906e202ea86cd0d918d14a966ac8774a54731a41a78d9aa5431b546cd529f9ab21dd49178ad9151e3efc5614cf583b233d294ec775245e2a3c6818ac2a50f48bc9438a8ea5371da47b68f230f2d4a6608c8450a4b3060c92c529795a6000c5504f379e6e2b6294acacf07f62b92949c401158549be9378796a52325943cc4321805e00c4190528f954e0cfc5774f239e462ba2946c35505f109ce13983f0a5170e240a18100a5130c8c84d92830061014653e8b2d00a22b82131c72104c61c62760ca5b14f23b0456e4f7d871e3df41c5525f8eca497a943c3bb15854a16602898499a7049c6694193944e26645638b0f155e2b7493b8192a50707cc191528195aa2a1c5a28b5315d63ac455e527fa30e06c293ecae907ee2aea93bd277155d47b68f68a7ea4f70b6455e5279a13a27a672289e88427084c3a9527787ee2b7293ac687053e1a32939c32d068a294a938cacd0a662ad2937d26f0daa2aec6f48ad2a4df2b3c6f48ab6a4db079c0d0526b836e0682934c07f0e151dee3bd87750eca432a933c69320e9499655a84931575498e2498ae8a4c32b0c2008aa8a4bf0ec41c7525da29a1a2292dc2470d19320e6418d9aa1ab376486a525986d203c292bc407155d49560d68a70a4a71bcc16191dea4a32b5c2038abea49f2b341fd8ae2a49b2b5c1fd8aeca193432454c524b86d60bea924cb0d0ac22992923cab5065a2a6a922c15d0e29490e59592418ab22c3291fcd0315cd48f625485549d033a04552488d866e223291dc56514b548e606c8dd6a46f155c5625235826604d417f5233953e361c568445b854a1eaa22cc45908b617b2918cac7162a000c54a50f58f8e43d2914c3a5245148be1d883ab152148b65668c6915c5464e1529192a4571f8464a522995ae2afc5768b4716aa3a2c54452278f9a300a912c7cd1d0d349e6938774a447406417f5221805e00cc2aa521f86661d4a8facb3b16b62d648fa8b44a43b017c129485599ca215290dcb410daa2d2a90cd20b16a1) (ReplayFast.packedGroup 6 0x2b92a4fc059089552765609265156d526e16883270759439e54e8aa7154a439c54d549986d61d72368c05d00b61b42a4bc9ad13ee28ec5d35495934a27bc5198ba6a8cf13d436642c186ea392211bc0cd06ca519c76441ed858207b411b549395962b845598cf514f9524656b8aed151233d455f548f8cee41c2848cb47154a2bb45449091157d5236a46923b0abe297aa46d23b15e9522ea128b2aa913157c5805487819e1c52962d2c512a152161dd80d4a47748ec578855b14b148ee2ab923aa9070b448a853c1a7822b4aa40cae3156a33d453f5293861e39d4949547f95962c1c5708a5f15320e94408547d95ba296c1988aaea8f719d41b78202a8f32b746898a94a8ef155c57e54758aae2bdaa37d46f161951cea118b431502198457c4e1386c6384a85fc427217d51c6193832f14dd344e1938d12a8df155c57d546d8aae2ab2a35c27703993bde3b687611ae63bdaa34c27b07e532060668c80a8cf22c418f4d619ac21e621d6c3ad0ee91d7e3eb875ea8cb07048e9546385ba1fb2a26d44d1615518602e805b0d99517e0de9384a8bb0dbc279501da032407417d81c3017201826c8c6471b213b3e7678254855b0ff4156844ea8b714c46a88720a8b31d347e1545786c63922a2ac6711f5d239e168832711ce5032a29c42f0f5d514653c833b155e4bf41688fc2a17b0c7485e8322a89f1e6c3cb83f50da63742a06c76105a21004193940ca4cb499455f544da6fa2c52a25c32f1f85512633a8dfea4c71d943b48b5c9cff498c57142358ed20b6473f42038382403c11c8235052a080a3afc6710ebd511e1b78e48a87710c4a1d5445839e2822a21c7db05861a9c376873ea8170eec60680911a063f64270940a91cf239c7e1541f8cee507aa20cae310222982a1fc4230f5a1c0459550b3884642caa1ec34f1bd150ee3de86f70f59248e0068922a0af415c3015439867a294aa1bc3791c2550d61d282d31022274452754338f923262a18c5170f5550be0bc85e8a817201c40587e710a202ac17782f3067606ca9e1c3f924194bfe34b81af17c93b7e3218edea2a30eeca054fd19fb63f42856c38122a11e0e3c18bd0a13b0f7485650478e1a4bfa67dc3d3208d1b0637c89b319421eac2e5909c8d7f1f3c3608cd10d7d25563e9895519f6306a8c0c6f90f7e1eac2e287ad02c242764588639213a0a7434791e109d2442a86bc76721ad260e3b089829a9f3b9c6a74c09811a30221c6c76507193f463b28fd091cf00a44734ef181163bc2232c35308c925ce19389729c671d948c04d279c66349a8ebc5fd23ad45de31e93c2850318f414042bb81160aea8b1c13322ed1e0e3c19162a25f017c897512983b244a2514c63f14510006171800083b717e40ed53458c864d128adc76322b540fe169903e9a2b0b4468a424380b6090a9cbc701272d4ed62e393b4a5ff186497f525f85a6497a667c765199d452e3e3914aa36f0d6c8db51a38b82468a701c3811c055076220941ca74f1f149d34b6185c62d8265dc353197524d62e089349f5b053c7d64fc184f63f02a16c08901161142a15c6af0c25076e36c81db0c4d27e636c89f90c4d50a636b8b7ea83302647be47478d5e1844a0c86128a7f1d1c48b853ea84f2cdc57d8d37150550962ad8a6488cb070494684650471508ea11864f0c8e2a12a11cafd0c9229da807c1bd201d365e32481d9065e365c3fb542183463592a0fc3790ebd50561fd9414a83b50441988a50a83706f45ee541989ca23c693a88f10d19505e3ec8ea4a82b0eac169940aa8271efc3ab5411864e0cac52b540f96122a5458789f114f14e2e5988b2716524e2c599537da6fa2c22a06c9391f25502e19e80b11c4b38947c95409824a02eaa03cadb0abe295aa02c64f14fd500e0d68c92a80309e43c353ff874a03529fec0d9159d4fee13c82f8a7f31f2c64a53f7964e2ccc53e8ab325722b829fac55715f14fce2938f4892e725cc7615229a4522b5a9f8c43527df054c89153eda52e2d5a9f5c2a104054fa65aa86d516b94f9e59c86d5167d49a60409268a7cb13d436853e3a4e22cfa007c00d001d4f861b880b902fe46fa9efc5571659110e2218770a56f2b6495b8ad2a7bb155c59853db9abe0c4a9ecc19b00614f5e57d93d58aae2caa9e9c2d3074a34da9e8c9571c79495e92b8ac6a79f0ca455153cd8ffe1d3a9e5c9090c554f261fb8e8ca78f224c1c553c58846109462351a585b21d941d58a1107ee46929e1c2ad0db235d29dfd3bf15a14f065a18ae9157633d454243e998c21e3430b827707d133a60e08ce8a77f0fdc55c52078102481a854cab321522aba9a1c4dd26854ef654d85f115393cb67968adca7772ba41d28aa0a773020403f8706a76f1f1c65f53b58f8e3d429d9c5f1107d4ec65d0826f07dd4ebe4d28a3316722b34571912115694eb60a9815d01e14eae91687710eea432c34983ab15d14ea623c8624a34f1d948d353a3a7462d129d3c6f708461ec29d2cac725fa39a455753278eca4c9a9d1ccf51579457e1a189dca25b10ac8af912ca743003447e43098c520c2441f539f93a229e29cec55d16014e6e21887aca7330dcc23a5397885a4e566e8807a9b8f48bc6e342819772369436c8d4d05021c6a73cce7909451c962f88724a7272eb43c4472597ca1c943015391a722298a5e6c23b1799)) (q (ReplayFast.packedGroup 6 0x3ec2ad9caed0b122b72ad8ce031cd156be3358030ab5b0eac3bb55ab8b821792686c2d11a1956a60ec849f0dae18aa89bc7611b7a1dd426a8111226d53be675840129de2592788cab30b622ac2686c3a51e2234326f9cdf324c21e62ad3c7671639569658d85b11651568e56585651589539e3e48756a1871f5c7434cef962a33bc2ae8b5a949b1a545264cef9b6a33bc86194e72b4e2d72861cb150abe29b42ab8b33167e21ec3e590c31d0e56945774cef962a157c536855716662cfc67795a315de2d243359416ab4f2c542af8a6d1eae2cfc5ab8d050d262d2477c95831515430e3e58e931d0e3d9c5608aef21862a2aad2cb150aba2d6c1d183bb074a2d7456c8b510aae2ccc3e595952b431e2435b8cd099df568458a8b3f10f636d4a6394bb15160cec0d68cef17b62f9aad1cb151b6a17c43208be7035a2a2ca5d94c6ab430eec1d28b5d1f422b62acfc0cd23b156766b4845f1d913ace5a486491582076419482d11496281c3b8844312ae221c759959b95822d240ec90348387070c0305599835a19543498bf884bf127424f8b8081af0b4448389111726219461b9035043a035c178420797ca1c6c70f825f040e49faacbd3d905f13de67bc8b23166215fc58955958f960f5e3c3878507ae3342712c3bb1c49564e3378758ab2334cc6bb8df2a643112422582a92641563e27a85a6a39b06e41ef91cc8ef73de43bd508d868a0b5c846558d8f0a13bc2f7558b8a2e148c2f6558987be1f343c355878f961e1c3c295858b4238d2ac1c3790cf137561b78aa7162a0d8c560837914da02c41ba8aef164a3754599812116ba44441dd8589293556061dd82b5132e1122829c3bb08023efc7c9895d10f6221c3ff82ed20a63f0aabfc8871f2555f656a903f154555ee3d187a502c555e637f86f9095155de70a8617038606f412984e700c104f609f813d061d3d5e58a8f57167d55d6aa68b10aae706b459b5571a3022b424fec33114d11ab635689fd0e7d55be0e18612aadb4b6c557556b8aba2b6a6ffc6691bfd55a609d810d1f3d559e21587aeaacb29d41a68a56a04b1a648125563856a07547cf844e808b0114186445b88b6397a890c7050f552d964cc8a27158e2abc5b29120a45f48bc547539982ee4e62ab0cac728fa14d454a540fa81e2b1a97dd2fb12ad557e5898ac7155e2c3c53c83ab20fe3b143bb4ea3a46a4a9a05acea3016951e6a3c8aae9e3307ac78c5493a9262ca22a9c3030aa54cc65599549061d3f467ed93311fa1554e36c9552aabb067c0fd555b960e2b7454a8fa714b555660ec821eaaaf04041c750e3822e438aaaac1c106da0be2aa9c1df1a9955460f890a6aa9f197432f8a76aa8f543c5a98b390cae2bf2a87d5472a1e2bfaaa6caff091e2cea5c2cb07170a2c9aaa5cb0b15ba2abc584863f243d55265658ab307ee2b82aa3c6512a215516594864516592d9e1998b66874f0e9c5d255438d221a2458655418cce53020f7c66f03dd54fe11d8390aa7b2844563553b88de11d41e583db04f604b41f855399652192c57a5537aa362be432b8b348b0329e41d28580aa6b19145a05301a6022c3a4cfc789133e1e12a8fd51f15f219745a15533a0561d4aa98c431250554be5098e41141d54b6a408accaa571a4c5504caf95121a4c5424b63967a32bc5a34b6196c22d8c55150fba4e643ec5285529a77205643d95527837a185a617cc2f0ea5549655288dd157d548e21187010f6154867ed8ec521ed547e322864b15f954764278b7ea41b4834552551b8c7e192c57b55178c8a545aa8cc00d0496479c1cc44f386da13ca139c47104e611d2a8bc65d15f1267e21c899eaa2b2cf45528fa51511544e32b8b36aa23197457b550f8ca62ceaa86cadb155a3d1c53b520d95ae4834576550b95322a8468f8a92aa13195c32c8a76aa0f05b422555058f7a3a5a7f8caed15122cf456b8ff11549540e54c8a510aca2a4aa80c33b149d53fe1dd949aa9fb2d0ca398dbb150153ee6da8c74a9ef195482450c9a1aa255c4ae887b0ffe53dc86454f986f61d6a957d2af159d53de1dd82ec83df1bf40f7500397ba3b4c80181c4a9eb07c41b194f38a1637ea8aac66f22a945be8b789d4a7034e040c354f1960e3b0458754ef910e344a67fccff001935ce3b08d730f2d53b6136839ea9d72bb42008abea9d3147c2918632a9cf2d5c59f8653160553963ba869323dd3b3e76783a085330a6414a8634a9c70a6c14f8634a9c3299c2af8afca9bf0924356868889af017426b54dd8a3a146469554db848a0e7aa6ccaef1d9a2a2aa6bd4c1116224bc31a54d5854a1c22018c031006618daa69c7cd18bd53463e69098a99f5074a6254cd856a25caa65ca9b05a22ad2a64cb151606531e2af8a6ca98b10046b04f219e422b82a61c3631bf5530631b90ab0c6552fe31a85210c6d50e6a0e9438a97b0dc45f154bb8faa507a85fc363217d52e64ab8b88a96f52845355091968e2d745aa8aed157e2a948488a8927d251c416888890c9207645dc86270e923582a5ac649132539f61688e7ca9675184a3454b183b2501636a8d6099b3336457b9405166952be3b0879b069e38f2a56cb13160252ae2af8a6a90031d8440054a98be25032095c12b08ed529e7b3867b0ead52967b3867aa9471d844ba508185a24202a50ca6314ce124c5304e7f9cfe) (ReplayFast.packedGroup 6 0x297c7bc8925034612d410d4925924a2b2c680961f87460be2a2cc1d9110e330410f8bb3043200d420381a314be2494565508bac3a2ccc5168667165219841028909110e330457082b521162acc892832f28b21fda845cae1040a33dc845561d8cce081467b86611982423c57082b52c3a2acc845d11b06b2297c84581a3191558765708b29040a221c660830303b20cbca498b2b0432068cb0dd39700f608049c2561984a20e7ab0bc6e108121e62935c5831a8638b2879c42508460032453c7c321e506de0db88a724d54c0e9818b589acf170c6b3561583ea391c31a561399a21794887878509de1b2ab08d1890d0e26dc264800ca98353a4a604f398df23ce48504591818e29a42c88b10a66b4cd45ab468389d2442c341543d8b6250f2b07c66f06ce1d72b06c5b1160d582e57a85b11605582659f8b270b622c62b03cee7134958165008772ac0710641cc56018df61bf400651cd88320032625c36707be0bec62580b9239a01ea8bdd3ad1161331631a94bf0e11312e62583df06ce33148bd82faabff0be40dc807a9897312c3e98d52989719bc3e68c4a8d071a0c31955fd8dce1aac3a095fb89c61a1aafcd5b110422842afbc57d22221dc2afac6ab0a7a1cf2af9c1f10cda15b2379cb110b122c82378c6f30de2003226cc4d91b7557c65ac8d7316b557be58c865514f53cce3e38f32abdb2c243288b0eabd709ac16655e986ae3b228add15b0bc9579e0cd81fa87df02e41f755e58ed62b7a79ccf390d1d578eaa8803103e2014c497815d063d57862e585c90019577e0138029206a274a148c79705221e6aaeec66b0cde000a638c37318e1576e43487e901fa3df2aecc5310b06110aad0d3b50f7e42cc85ac00d0b8a42d2a96c7cb2a5a25dc55c552d958219d453887cb07b22aa455c86af2b0e0004546445b87b2455c2e0845b12aa481c9f843d987ae31842d183d90f1131466ec8df318a20bb24bbc6af0f0a18442788976aa331c442285441875e1f2c9d083a306a23764a8c887705c6157c562944102415466408908115555106069855f0eb60dec3378af315f21dac9d95435886600329d0c7890b462022910c2e3074a0bb4910943525c13fae56f8feb14f54c362af8ac4a46b1f2c3548a210b42168c3c38cd104de2e843758d9ea4435104584509b94423344354878704de1ba43444ebd910e24e42f8952c9c4b481c3d685230f5d37261b58c2c92e3020c21e479f8f3e3af43cd48e586b20bea138c2710f9238941ea88e5199225c46e482fb213602ea6e4c27112e2239466487c90f6a1f3471283d506de0d646e482ff254e426ea0484391f570e7c794c25100f53af63b386d5163d37261ea826d20520e7c9308dc902b2017421c843d0d1e020c265497192e2239466486c50d5e0f541388e2528124c3484a81bd0eaa2f724b8c9711d4706f403d4e8fa18e189a472c3d511ca3834751427187aa1e1c3c484f5188e239413880611d4604cc0ce8f289c4b0f541b882fb0172372417c8e0d833a01ea03ec6791f7a09b203dc07d00f601e40064dc987aa45148144d3f84da0be2623c3d50f0e1e245ff8c610d8a04a491a81bd261929263e08987a16642dc00684251b9125363498e2c845341f488d9087045233da49fc5b11ed9248e00689232a3124f62e0845a926b0f943c34923849610b4481c3d9020a0e82284ccc30dbe142431549018e9a0b5416b87ed1dae205c370862691fb1abc7d5435186a20f5a467c57909aa1dc245ac33f1f25229e13582328e2b0e4412dcdf504b608fa1a8cbad2b4108de0ec87991ac225943a68a48805b0b4c75e4023907e2544681400f88020c9c1688e24801b0034706800d188e48842d6802d001e57643ea893517e2325c49186710cee24042af88fd130e240c2f8848f046e24fc11a875b0be2003446788a700460ddc1b8894d06a250341e3402dabb200b46238715129a0ddc84d4715801a311c7479221126a1d9c0168d3f0b5a233c45380231246157c481823706e20de449f8351130e33ac1689055173e358c49e93a103b204843338900805b00346239221005a1c543ad88b50bc603c484dc9030abe248a45ac00d188e48840168715116a17342ad8db31f72240a69fc00d188e488438a909b064a1d6c18f893f1a7e576645a8557124534fe1928c47001a00b438a87d90bc6253407883311205311e623800d1a7e248aaebc05b04921ca271cc7d11c7157563ad875d0cee1f827c0c1350b552e7e19d82b5035a100467582d11ac6259464981d11b6a21ec49c83b707723e0417885f3173d574e21c958eaba30dac50495cf83ee45ba9c0c3a31e29446e1b88d691d92054c9c05119a2363992883d1190c6d00c60f88669297e55440188def220e521aae6c5e50bda456e097818498b331643a945058ec6001c04c915b0aea141426355cb9b7a2dec77c53d197f24f42111c6671f62066c1119002ab930e8c6b955c7833e10f471883a107a60412ae2c56515f5570e2d890d8874f0ea41d34e4b9c962d7297cd2f915dd56feadf866b20fa48eaae0c09d105d56fe3358bf320fa53b6a468b069f1f1f247c783d50f0e30c491a812929d956f6443882ea0672aac8198abea4c30e7c1cc815917753cde1fa83991c073cdc7019260ab772c042478b3cab7316244ba55b78b122c32adacab108022b7aad7d5af037a)))) (q (q (ReplayFast.packedGroup 6 0x12bcb348a71035a2f9c55744af91122ee46328885191a17c453a8aab03b244340d68329095e0872b34c88712ca0e4ca7386770c7634c453d8a8b148a29f491a8a829a6322245dc8c65110a32342f881d9221a06b48de84af895e3e12676caf7152629dc56d8aad15f22c0c16881ad065207642008fc319da22143488c8f1a621e1ab32cb050ed65992b33caf715262b1453b8adb005a2be2b32cb09158e29e45858a95005a2b72b31caaf14a6157c556566195562a345388c73158159765798a5d0abe2c12b18ca570abe2b72b09cadf07f62b22a85c55f15b54b76568876b163944be55c8ae71656291458e4ebda1aa21ec75e92ae852b0a8c14a873ea0bb0ad43868a930cc2542a512c7c120b902ee33d86812cbe338c58c8b3914c22bdc5718b3f0ece02ec2aa85ad0b7e170c03d800d03ea49e41528e470646068c51292dc81771a0433d965f2cba2cf43e5875b0c5e129c2a6912321da061405d963106f644bcb09565f8f7e17043d5862d0aa959765308ae3068e2ce415a8b19167e2cdc58485892cba597c1fa8401235e2ad2b2fc5890ec629841a382b52b022a6c93290278746409c78a565d95c62b34927922d0756409a876d12300ba04bc876565b8f5e1094006565983061f6c23b56518586108c23a403d9c9e00f4537426b88da59441358398aca30b341498398a2e3000c5394cbf997e4ed4b284de19bc245c421d5107a20e18cab2bc3352cab07646b056538da62e82ac7c7892b1e1e1ab28c5c500193fd688793a11f82561a6e5d0b72172372c006445b8f6a3fd422d46b58d6a590ab27cdd100f558fe1b886750cce033484395e9265e3e540cf93ad2b0a22c25e3c6612c7d28965e38a249a5b19d4696412b87be30c439a812b05f53ad63c28eb50f0d588e4439622988f02e4623557799a2268a623c35705f5002e62386af221e2ffc00581352aed59363c387890d8a3342ab7c6c52add171e2e285c6a7e3455c2e0893d2c5632847fa93f0ac97506c03d4e858cc23a12b24c3711f793fd63df8e5f0b8210cc3ad8ff5062e46a2a25ca79155e4bf4a2556478f9a31720e1c1c305f1218e3308347056a0eac1fd886314493aae3538eaaac8b11c423b82970599590e3578bff0f0a04d4030964184ee1c4ab1fce851aee366a35ac6b50f0a2f14b1ec4f111f9171e2e3800ca9e707c433694f2ac77184430988f1138658e649d851d0d113ace2988eb2a9b32bbc1dd86910d4e38545ab8b8712ba1ffca6c83f51c4658de09392c88ddb1bac376800cac6b1f2c74956338f961e12b18c15302a20c8ab17cd430ee14d2e31e86d726961c62b0ec5f10bea078a708c7991002258c2c48c55163e384458c4971810225c2244c7e909122e92676c2d1187633b45d94e6985b2376c734559d92c6315460655858d12147434649458df62512932d2650106093c1cc82a525ff1a2434784e90995499697f926505f14bfe97f83591e52516e1cc839f087a0564466800d0b921bfc2aa85190d1d4bfe4f283c906d6499613682fb28120e7a73ece7d19d53bf63d587ad1b9e05840064b7187762dc2172c3770eb9081e0408083087506560ca863d0be2161c2c5820710163c6c42c860724fe0b9c17242078c7a4bfc34b820685cb065493f82d105ca27e40f04bab964e2ccc5d58af5182a53b273cd10f2b0a4e8260ac2050be224e46da863d182a242499e848f17ce180c34b869524ca3bf473c8557153149960c7857f0b1628bc599927f1016253c16b849d0fd92e7633c8653091e081438685fd0fb21efc3e58aed22222d744dc8a47140629ac5a386d50be249944b28db5121224e4301860716c6063c34b8695093a516c2c58a4d173a49faa2dc48f0bfa39e477e90e6a4cb1e641fa84011d92499277ecdb511b2181c2a581a3014241e275dcafd16022bdc2498af893eb16941388eeb1dfa27d42be85a52b3a58743e487b5162e0e5475d8b33165a2b841bc875d15ea392433c863b164e2e1459486d50be239e44b2879907ea10047648ab29cf336d446c893917ce0ba42a549f5a4763bf42d2961d0f6a1f242be83791c9219e473c89f525ab16c47794e7993ea3bcc3b38e7925aa513c03d4e79a8ee1d9c4b188b30ae62594484855713be265457b8af90be2253c2a289390a0611fc16b8e789dfb1694b0e87b50f9256742be89e3144e266456e8b07160a2c3c58a87670b624bdc1bc875d15e24c0472486790c762c2458585f10daa34e464e879702d205b44b38da51dfa516a21ec39f0732056421e562d89ce442ab11c96514895876b0e9622ac573284b129629885e10b4006562599425892b13c66f0ead58963d791490b960032b11cf6725ed588638095e0ac3b3d9ca46559d844e1694a8ec7cd28b33a1ca46508b8b6235c212cd0130ed231e41c58389028a0964aed8b7ea0632d245928b3f16ae17c42c4863d1eae4122680c05d09ae40c222fc667040a33dcb0e8b33145a422c1b58c9108be2acc492d59d06d612d67518c8a88bf2ca459986611212074c17185fd040a33dc4438cc1145e27ac0ec95a90fee18ac3a684b505560ac422f8a5f006a0cd410e90372a3a06d222fc36b185a2ccc44388d91ef22c1c22f80a1095a152a22fcc9106d646fc077817d02ee117c05f8105062a2e3456544b596522ccc48481d90c561fdc3a6836b185a2cc46609459066a) (q (ReplayFast.packedGroup 6 0x2b1a5ebd0a9255e540c443887b1ef22f5c1688d132bbe2ecc79e83bb1aca0bbc7908d03012e24e44ae87e50ffe03a2790c763176229742ad8b0497af3c8456e4b8b8c76191ca1190c722fe2bda266c4cd0b921ebc8bc87bf23fd1e8e7bc89572a063cf470c923e899b13340e586c300f612a43d187af0f661ed43de87bf1ef2155406888cd27724b2486a8b8b14024a744ab887b247651fa5c5caed14d62afc5528b3116264f2456b48ed8ec657623d1c4cd0d8601ec2e5800d0f461eb43ab875b1c8e08ac1bd47a38b821b0c2e587b50f463de42a18f3d153e2c3470c942515c2297c55985a5877602c4a4d454380f6453497f44cd899a172c2e4854f251113de37f8701001913368d487ae8933033c2aa41cb80f6452cb1288ed099a441400681cb03ee262a0e5d14b2c4a23b426681cb0f7e1ef43da86c306f63ef424c44cd8a9a172c3d192788933597479e876319c63de43d991b10da62a0c8f28b0d0ee23c844ac8da5165634cca3b41cba29658943df87b50b4a3de43de88ed0a861b0c01d807b0cde46ac5eb81eb29ea06dc24c854d221219e488291b117160c9416784cd0d8e08cc27b81a3039601848648103074143265738b4f2192349a97bd1dd094e34aa8a5d14b23531efc967511d894e44728a5c6c300f632848ee962729f13cae4cf95d31d691b0e36287c10d863cac2e585c9001a42cc97b4c6794ba2c6c5828af3152e2ac46338a7a9e571f043d784250846003485b86c525ee1b0a362c7c100f64ed446f85c1229637e48d446c38f821b0ca1f95e08d871f043d790f3216e2caa1f4c3e926c21b1463086c323fe04ac3e58cd11e561e229b0d2cf0f9658cc3c385a12c82334297bd42516194b3e91d94ec87d3300c09586af2576199c96786b50f6a1f3403d92f709ca3c4c4e195850d12132c385805d09ce01fc152810525920fa297bc07b0d5e23f480f8497128e378c7cb4387870e1a1a967d2bb00161d5425a52bb98063ea6357861128561d1c27282711f514abea0e941115213a5633a9071007651ea601c67520e2048403d81bb285647fa3e4d1ab00f50e4e3da962a82570e4c60183930f92325474a812b29ce19ac33b9433246b59945634e958f920e4c749812b1f424bda257ca61149e3a540168a5087274abc91a84af0256539c33b863b28661f245848af114f22abc56e83930ff22c5454a8d3128a14abe91284af895e48d6a73866b02562c2a7c7c4071cd112be25782710256539c33b943316122c1453c8aaf14b62b1c97e85f1066a1dac7348393221912be09594e70cd619dc31d84af15e22c1453c8b0b155e296c54a92e125fa17c41a0803505a2087442f893707261d9ca6444af825650cc584412ba9ce19ac33b9433095e0e4c91a812b255e3e841d790d51cfa221456892bb29923e3c61683252cc6101c5d98dcd9b9a29da95dd225095d4abe25787c928b104aea7384af0f9204aa91acc03095d3e3e75e8af89d6b1e1c6f18eb49b432a7459a8ae515022b3c19d93d299db0fdc73444af872633b4a4694e70cee12bc5798b030ece19aca198fa10d7e599a676d4e7095e2bcc58187670cd650cc33b87c91b423e3c7498cec9b431fe4b3344af895e1afca4684af0f921fe2257d4330f9212bc74992e30f9212bc74994e70cd63af46d08fdd8abe297275ec55f14c53686a7386770f9212bc7498da11b9b157c5274da18f9212bc74994c90ece58c46d0855f14a136862af802d14aa3e84639c55714bd12bea1994e70c7619dc335936118e61f243b684af13522a7459a89f3156e2b945408b4925960b442478dcd035a1d9c2dd92bb1d7a4abc1d2889310ee309c1c58b930be603f47ee44afa9ce19dc31d94330eda368457189db143e29d45558a91091e076419484af2b620f1a6d0d43329ce18ec33b866b26c231cc2d687c9246a2a6ca658ab52c122cfc7d0876708023af4566875b166e224c1d2837b14420e242d1823b0e521cb437681791b4148d6a73866b0cee50cc3b6848f246a29c45468ac11e221d9c7d0802d257548d62f894e70cee51c491a8aa714de1d9c2d8840103b22a647348fa1151d48d6a73867728e217c4247866b0c7650cc3b682d1259e2a2c2d88a7d1f424aec1d29235284d4b3e168947103b234c467a8fc3259d4d8658c8a7b15622c6c5928adf152e0b440ec832f1a623f0a095c36b07be04ac3c35323955e588ca254c038f92300a92bd60d1609443692b8b149cfb371496e893698e7539c335867728661f241c98c73153629fc55a8ae316322cd459f81d90ece10047618b37110e288435489650f0e29143d08135164e1b4c668826f174131ce3e4943329ce19dc335839319da39f454e8ae515022d246e68c73159d3f7620091391a261d6c3f7837b10624c8a6e6d4e70cd63e846e68b289cfb1f24a1994e70cee19ac1c98ced0eda44347ee8e7d13b6287c53a8aab03b20ca4ad89361078d39f61c9910d1fba17c43e4943329ce19dc3358ced1cfa2b04b349661155159a6a7386771f422acc2ab94509cfb539c33b90cf072650cc3b68e7d151633d47ab92ce9cfb0b442008bb329ce19dc53d87671cf93f763e4943329ce19dc3358ced14de2a345488cf5151e3e847ee8a98a21b0e4c4438965221a2a9c54b8a8d1522291454f9235153144364428c8d0be21f24a1994e70c7619dc335839319da) (ReplayFast.packedGroup 6 0x7be125841703cf0e8489883988177072c03d80bb0a9a153c2e185bf03ce2fc409094c10eba07bc46690a883df01ec8bf870883cf02ec2df85c3001a01ec0f7866f0cea19dc0f387090f961d6c11581a1258245341208cd1133d07be05d85bf0b8600342a781cb00f607bc095866b0ce21f548888f2125124c5c15284ae83df02ec2df85c318a219ec1f481ee98a302ec2df85c3001a153c2a6807b2a8249e48c886fd1bde3fc20f7c1cb0c7600342a785ad00f619ec85484cd03de23361bd93172511133603d854323224b248988e2283df42a412581ef034231448f58e3083df42a488881a327b20c7c5a88b4f2586319c4b28963110e315445981ef07460e7c07a85752b6616241dd8a9483df2d3c5a88ef71e2a2a7cad99451161502ee0e5807b062e02ec0f784cd06f61d6c3ea87cb0cf642a44668555213e12a42898081010614844b8820117b2329c0d08ed50879329e4e18c5107363eb408291610bcd314626b8c50919b0344466815d238a0e6c9648d0113863146a598712899b07bc05d83170cea19dc38487cb099a155498380d08e13072c81841ef83960c5c05d807b17e204843ae837b22fe07bc6ea42cf9cfe2bb2119c07b26361e6412886d325fe25c465341efa89a45f48bc41b7a5422d1a05dc317039601ec3d180bb17e204843ae832506f646ac0f591091baa1b4c0db94d50e12538cb0a81a31a520e6462841b780f60c5c05d875d06f607ac88486d30396375401d81b723560c940908bf10f4607bc167823303460674694945b18a33cdc79e911118a229ac5528ad7157e4ffc2994d2989ae45cc9854c51a1aa31448608dcd0b124a7c694895118424cd26e6c99d13ce28ac8a88a9698a32a541dd8c509a534a7cab0895712a243046da887b184243249388a930ca61a4c79240bb862e1e8c0e5807b0cd6199c33794c92cba0dec86387670eb61f2c694862d0aa23fc497f82511c063cf4729940f0b124bcc6e6965d218e503c2c480bb2b020ad4b31869322322a3a7f8c37b0eb61f2c0e594c9218e18ec8f28a8301762d3c5738a9f077606b49e84d298cde072c33394c90cd618ec3d1807b0aaa0344466807f02ba34a431c819f07424bfc9054d29a18e597436987092592380c79e8d291ca73fc45aa4d298ece431ca078e530b120eec40047a38102447218bc1cb00f61e8c0fb91551a5219ac333915b23524c5c25389451a560c5c36987cb222247945418a9f169e18ec79e83bb23ee264c4ab8d571671456e335807b03ee37bc18d8551019e1d546959043a086562c28b915aa35319ac03d81f7040e37843aa831f0aa2033c69582a5001937869f790429a531e8c8aa90c700f607dc0e58bf1024234a4a5f8635222215443698def07ea535c8cd82a529aa054c79e920f1bc2299c52d8a5d14a2293c882c5892b01378686383f51e7a483c8888de12992503c6718e5307763842729caa1245e29bc9558a9a9bc3483c5ee963b03461a443588de10afa57dc4ab887b220a2dc429a8ac68f47072c3d187d50f96394ca2b9031a89a45e4a44944d22f24444818917d8abe3aea8bcd4b714d9394e0e5911128e642a47298a5714ce29445318a6d14d6293c1dd86d5056a3824348914b14c9394e0e590c72152394ca448b12a297452c03d4e53a8e6444403d91051ca62c3c56e8b15161629e436a89930d22452c5864e53aa1601ec888910528e6394c2c491c3163e2c9453d86d513261a4458e914b84a2407c3449585213e132c38582a51a021552729c0b128e6340c4ab88d910f6152c5b8855f090a068c57c8afd160629dc36a8ebb1ca6264a882ca950abe2a4a878c69b077a3d4a854d20f24623cf46d090a9253e255c4a8887b184243245538a8f1e8a366a864c3bb10220b4c98650c7a18e295ca808a50a18f431c1a0833d14e9431e548834714dd430652e8a5114aa162429a4ed59daa0e826d0ca5114da000c52a47a38eb60d8c26683170aaa033c3d190430256072c3ad83630eae13342aa80cf062e1e8c8218671001a01ec88890c100b6073472392bf095f150c6e28da1246a599c2af84af14a943060c287390bda14f42d55043a24643b40c247a38eb60c943ab863b0396410c2f285e90a4e14ec28885370a2e048c8be81850cf6125c3c4839b2222483c79e87a32462162452e90a98b1226744f38a2b152e2c94a0a8ac8a0871d6c19287570396251c82181850bda14ec276867b07d216aa821c57d0c76168c0978129026a44442f6958b0736149c29d85110cf61e8c79ed40715b91e8e907929f12b236943d186870d2253f49f684431b761b5454547a3a41e518430b81a315a21b0e29a8a9e899b12a428980812b99072e03d86c3039613343d18f3d0b8224f43d590a920864772854c5c1223e4334903923c9e7b01ec36181cb099a1e8c79e91dd0b921eac821c521062f155418b875aa08317c45bc4fa78a42155279ec1cb0d8601ec26687a31e7a479c85b91fe9e7b1b0c0e590c1099a0fd486a8f3d291a2b745838a5b160a2a545638fa70ed64f342f88a6115ee15945934f3d80f61b0c0e584cd0f4641026d0cb0b1b422be2790c75720861d6a5ebc5c921e11e8e3da87bf0f4a3de45eb89572a063cf479087a304a21a24348877113361d8c56f4f2194024a725ebc7bf21821ed47bc83f517ae10ac79e8f21253a25743ff948d2ab6))) (q (q (ReplayFast.packedGroup 6 0x35844b2896312ce00a443d893918aa369494285f10bee406ca058b3c82b31184069807b02b2523c7b384692b060de459a8a9d16522c6c5858b4315f226a451b89f317c632043ec87cb173a44445a48ab715ca470c1dd8ef71712100400782d1064e20042dc85bb12ae02acade415988c201ec67b88cd140a34a40ac812b02421f2c31d875b064a116c1f48b57259a2a1458f8afd161e2d0c55d87670cce2ce43fd848f12e62b4c1a88b4a92e72a840d682d115d24eec4e88f7f10ee224c5c98389179a3b0a1f4c45b08c21f2c3ad8325024233dc69483e915562a345388ab7056a199c55a81ad15720d449d08e0321aa0e8c64943e988b61f2c095897307d22a2c0018a7306a22a0a1f4c97305a2116c3e5875b064a048431d807b03120fa44c889db143e2b7456d8adf15de3bb424781ad15ce0d449d08ac3074641a47bf8d370d2e1a5444985f31d2237d222dc7cb024204ac9f8845b0cf50fa64b984610f961d6c192812119ee34a43e5812b19420f6433383e91691328615a82d119422cfc0d68d011926380c1a88b509a030e8c1d2878915b245646684ca185a210040018ca107464e843c48cd122b22b42650c2b5192606b48688351166d25ce23087cb0eb60c94090812b19ee34a403d8a91152e2a74537866727e20ad43fd8aa70ece2a7c1a893a1151e0e8c7a389cd115a08ec44381a1039e56c20acc46119ee34a450288cd01a601ec0ac8a8d15222a5c54e8a6f154a0cbc5f98aa1056a32843b18a950b122a444e78a13151a2a9c3d187751b7a4a7c1d186931ca62a6a3d1c40112a2257461087ff19d631e43cc844f022e16ec36e8f9e82b3118467b8d2901a6056453889cb14ea29e45078a7b15022a2416890cf0b122fcc68083bb0ec62a145458f15075a10044ab8951015620044438c210db64c520acc46119ee34a403d8e1d1b4205645578aab15622afc55b858906761d8c4788d012b022ad41fa8e030cce394c5ee930b033a049c1d0415988c233dc6948e1d1b4239140ac8b0b15ca2d1c4d48a3713e6470c65341598f22000c19482d108c233dc694807b02b22b7456d8adf15da2b0c2c4820b15c63bb47298bdd0746068c6bd8f148417198424787a282b31e447cc832908c233dc69480d300f60ad4105920f12e633541d18159169d394e3338bdd27b206749308daa92e7068c0d68fb11679082e20082b506520b441dd88f120aa414466a897318f21e6445681a30052082c660887b110e3ec472082ef207a20bc0558b089c8b0ca47228d0122222c545928aef16ba16241dd88f11a062cfc4ab866717ba21eca104e4596362c2c5728b4723862d243b195810b821efc1fa87ae9c3b2fc43ea8bf30c7619c45858ae515f22d1c59a89a9146e27cc55b91c30776123c0d68ca7184e2d246e28df98dd237362e087aa9b432c7c57489b113f628fc5878b4316aa2aec6808589194e2d5a694c3652b3d34065f98ca1a82617043df8be32cbe32840729122994f0b4419d9052940b233467b8461134228bc4f58b1715322ca453e8ae1072a0cec502836515660b446538f79166234045968c970f7a414c5994d0187760cec4788d03164e255c333887b1c3a2f72653c46119ee29f4502836515662a64570833b00f604ac59682b5194e199c60092bb17ba1ed40d193d9033a2ccc6d594bf19aa535406c83a307322b2a653cae102562cb415a8ab306762c9c0d68ca71656335459987b50d81335616884011925329e570807b07460e94565839316560566b0c8e2304a20564633cbbb18a325c497f4a0595322b8419d8b17072a118403d8fe10eba47643ad8fbd165a032c0668551164e0ad455981ad05a223c459887b51666100459595dd1926462456583a31c8a267e128843c91e30cec5c483bb2b32255a466c4611d0e48941bb88e30fae1f647bc8b310eba2cb45998a99165229f431d8667170a2c9c3d1c6932b951cee1ba86788e13068c5ee44698cea45fa230c0bb259d1166563930d14a90f862038f8a84872bec120cb0d0abe29920e5d0d521d6036486283ac8177072c03d80bb18a61f641f0875b064a0dd4120812b0cd619c488894c9295a116425484610b8600340f790d508d2068c0e6805f0996090c6e28e7d0e9e221461b8ad117da281454e8ea914dd11a686a800d00f6391c2a18dc512721d3c5688893186e28142038e69039e2a7c0d0823b264d118609587d918a615546fc81510e7217b429e873b1f02335222cc0810b7e14ec06885550bda17942908469030216ac27a8742848302ec3ec875b06ea0f84629845912aa19ec3fd82410b7e1e8a120c70900f600340fa81a125da09042a68cd1224611847f247fb839a51aca00445981761f64384875b06ea0c9462983e1039601ec22c8667119a15342df800d24f207bc37e87fa919b034403d85550f4618b4006854303de1feea568a83281e53845688b3713e22a7a384c08102f6170c89144598cf60c9406887090aaa427c254851308b217b42f2846103023eb42be89470b560e6c27a90d50c2e23c40d18b0d241e48cc6d0895712a221ec61087fb15a22a9c5468f450a651c2633d91110c7601ec2d685bf001a07bc86a92190a861b4c72381a318ce483c9188da10b121c243068573097e23c2384c8eb116621ec4b187fb0f2e2a9a257c55f14cd0fa60018ace845747042308f812329) (ReplayFast.packedGroup 6 0x32e6abf8ec2987f0cbc1688c3e99433c7417a4c9387ce0bea61fc1ad0b992fee16881ad1e692f361dd82d11af92eae3e593de973f32e417645cd9f260eec6c741598b9a0dc40ac462f8ec641dc68145cd80f6173406585510c5e18e40cd819f02b2565c17e813117422d2a0accafd161e18642ab81588c5f46245a545cd95fa2c3cac18cf70eb61d748ec80ef01e202e431785cd0aaa129c3168b9f02f24f7a5cfc543169517362f181551df64b4c47185cc8c5f18bcacb855508ce178c77d4b9986ca0334621807a92470584a6b49039ee6182a466ca9108022a9a3c1cb87077650e46bd44398f9a1d5a1c9c3792b25061696e88cd053e0e4c0c243d98f5e327c890842f00190a7e70c8b4e830b233496e812b04e21ed43c1829f16822ae40c28c0307b106164668b4102564b743da829f15721e0c5738271153e2d2c59b890315062e64aca94a70872248c217842d030a0034ac591a0973323343da8b0d1ece522a481c2b503b21924193874b1205248e96e812b119a1ed43d787ad0a464ee4491807a8f071ed484c841b0f05240e0d68bcb04321b4c42e87ad17260fd45d9429f8856559c3d6852327721c1c14f890317312336ad38b5087b304ac30c92dd2b4e2d2c5868afb16a21ed43ab867b07b2155c4664b8b8f960f624b9c461244a1c3402885cf08b601ec3da89731716276456e8b15160a2a545858aaf05a24c8a5c5cadb15e62c0c5498a772c162be45568767219e0b4475c49d98aae01424e8c2a1040125ce2e787e112e63ef41928c3f0cce3ea4573866717ba4f646d586d313a251dc2e785570cce2f740d18a9314ee2ab416882b50802324c06c83a31ca62b124e8cb0f15ba2bc45828a79155e3a146bb8a4492e7338c61f8971161e2b745788b05152a29e45578b09148a433c16881ad056a10044b38c9324622c346d283a304a2347c930954292e3377c61f947728da51d47718edd0b9e155c4ef899514462bccb058767173d144e2ab8eba83df173c06c92372461014622d846100f6056430c80511d0e48941bb88e30fb21f5c3ae938b08d233dc06c8b2b23b22b2c06581ef04a20034100839583421834ac2405182b2118403d8051072a144ca478f6708d22cb45508ae9136227ec51f87bf16721f2c5ab85f1281a2d52289c05102b21864289812b165a1f2c26bc4d71695144e0ac839500a211844b9851315422c7c57489b113f628fc5878b55150a16246538b570b821efc5f187ab13a22d2a289c61908b611845f887d50ce21d6c4ec8513151626044e58a6f141e2a2453a94a914fd144e30c89d92222144c56e8adb15222b8c168848f0e7317c40d6883f120e3e12289c1d90c322764888832500f6144c5538a9b277a10043c08e690da62a7c5478de51ba22f6402e89710995144e30c89d922220c9416887390a261bb4396817917f5144e192861913b2444416887390a2612a42a18a058196170c2aa4513864a18644ec911105a21ce403d85bf12e2144c6e896668e73076430c8dc5126e22147e18b508a2718644ec87390aaa12a428980830a4217b42f2817f0b56017c27a92d68e730764192863b017e039481a87391a6215f459f8b3d134a27bc5198ca693b3229c2e0893d09520034065855492e7268451789eb160e2bd454c8ae1165a3de45988a7d05a20c9c65383bb1e962ccc8418b26872b014422d846101a60e545558aad151a2aeca478a71219e2acc5578ab1157e16241dd8bf10faa18ec338875b13b2123c0d68f7f12ae3efc5608ab90b822f3a22dc46100f60d946948c8119ed0e560958b2d2c6a2aea028c1590c3211843868051072a33dc6948ab314e225cc3e5845b2a5a529a4b9caab056a2a3419d8ab1155e2afc3b185892b020fd44b987bf1cbd25ce5578ab1157e16245558a8d077601ec3868b8b0c322b047018f531dee1a4455c85ad22950e5603d8f6708d20de46408ab30f961efca4e405182b2118403d805112e63d9c23487cb0f6a2c1c58b8ae116662eac1ca86d508024a424b9c051060601ec38681591716186423088cd0f96116c3ad94a709ae0c941ec92dd21aa2d4457382370e1a0fa400181d914e52336181870d0c322c5c54c8ae1224a0e5416883271656135c3da83e91665135e3ab86b50cf50fa636a94c480a30564386846101a601ec0c483e9134227ac5838b1715ea2a645708f7916620e5416883271a060eec4ab895d075a36d444389390ffe02cc0558d050bee1fa4593884508d2014409e817287d31c3430c846100f60fa426b875b064a23342e087af0f562744858958b0a4225ca4e8c5c1216e55e4891897381ca1552466c07b0e1a2e2c30c9111046e0b4446686d5000601a453a8ac303b2358457383f52592388c7d68127236a39342f442378c322a445378aa71e8a08da26bc07b08c20fa43868b8b0c321efc88884d7152229bc5538f4528e208de200823689af1efc888807b08c20fa4386861905a2233436a800300d229d456181d90652358457383f52592388c09384d7261651a438982ce80d30b4488883030c32433c20090911ac20eec97e81d900d22002466d11106061c3403d8a8b16ba2bbc5a88eb1065223c41288b3f29b2452cac287fb8b8613321f4c70d171618640c48f6708d21efc88890e7289a0fa45ae8b0315de33bca5c8b3e87d30b443868619059e1b5419384010f32)) (q (ReplayFast.packedGroup 6 0x72c034837b0d5e06dc3598e150d621a9c348822b22220e742558b49154e2c945458ac1162a162416883290ee220845d944aba2220e740c087d90b52000c2558b0b15f22b3c1e5964506ee3af22d4ca971e8a56e454a44aba2220e7425586d502b21182255c7d9222225d42be8e4a8457072c1bd86af222206dc353822b073b2d745528b47157e2a249f484aa84570dec35786a7039601a42209111036e1a4406c822b1ef236844ba87711e8a255c4a8888718421e6c78882d106522eccad241cb873a072c967422b8eee2d720e5c1cb18a601a20e5c39d07ea01a41bd81b70d66385435886af0d4e1a440e583cb259e060497882cd05261f644f68e4a83970fd42d481cb2472060497882cd0106150487685ef0b5a15f48888d5f1afa49bc1a78de4839716a488883a31f0204b47268475064a08ac7bc81cb1abd08ae11585ef0a2a17a2726d47322220a9c16680830a8217bc90493fd27da3d4c6af439d8d4e51cc67b83f500d20dec0db86b31c2a1ac4357869102b205f41bb839d0b5254ec23882a7074604c4387920927fa3d4c90745a98fb248e21cec377079611b41668293073a16a48df4e4b83023bba3bbd11116ae2a9c5458b031c963acc59940698d5e0dec0db86a70d2201a2255c2d106525952034d47322221ddc255909100d22a9c5928a8b15822bbc58a8329220901a68489111133601a45588a8d14e22abc867910480d344444cd947100d23d1436a82d113e628dc4d48a811b1e414a034d111133651c44ba8d8f00d208da4cdcf2315be56cc4ba44aba22223347408e9d13364b2cada86d51c9a2b7453a8aab15b656cc88081d90886255c25593ca9d033a0474ed4eb16b93a06466911113363a0496548cd919a2a32740c6d52b6a393456e89db132229d455595b32202192420682d103b20ca46b890d30886255c2fc85f710fa236444387e90a9639f604b90349c9b1b5420094b514e1266e50389bd14962d245538b2515162b045778b150b12192416894ff07fe264c1fe90d301561b5c7634777936227ec51f8b5516ae05645508a67157644ac5749483161d18be1fa96371e6d187e55b8a8115ca3d1c567437b86f63bec3578e7d036e1a9c3488a491ef23a046bb9229250e1ddc4ab895d110e1ffca4992cf02b218362ab8e4c86f73bec1bd860d2c350dee35381b71df61d743ab87c106f6056419286af1cfa3de4358869128e6400c5ee939700a2068c317899b0c3e442cabc8bd893372a5c5918ab115be4bec4cd461f9d3a2b945768a9114ea2aac56d95e11c5a1d8c16888ed0aaa2544869861f017e44a274ecf631c5a255c4ac887b1b4a3a748498eb09d3b29c474e8aac8c5f2c4c54a8b05155e2b74168862e9e73578479ad45300193c7615a8f1c9e4305942284f1d9c0e347a77dc1b708b53bb64ab8cc11a753b8e6908d3315b53ae653e899315c11dde50092870eed3ac682e8a6e9cfb1efc70e8e7d1d0b42e421990b49cfb394cad087bf1c2a1a9c71285c121d935de6bb8adc9c8b0fdc8564d7796262804aaf4cb19962295c53a8335155506de0db86b1288e35dc72290191cfa01ec73fc1bd28be37448f582009cfb1c0437f8685001a10bc1cc4e538f7e3874217842d216939166bb9447036e592c997875506d61ac471284cb1c8a01ec3d687ab0d1e05848a64e4daa1a2b12722c7010d0a080403d8e2f837a068270ec7bf0f5e1eb438085c69c332c4c5828ac714b62b748568b069bcb28043b841b7836e35de1ac932f199506de6bb81b70d62406403d8251037a388c8f5843c9aef0dac6bb4da19f7629f20dbc6af0d4e1a44a2381b71aef4cbc3ae4d5f96ba2b5c5a38a8914d6494455f82d927d2595a0dbd111064a0dac1ac8e031d6206dc6af8d8f1aee162458f8a7b0c9236826bbd2fd1aed368658f8a7b15922b7c36a95909b1f470c5854d5f8ee225d44ab895d1e46221c3ff93c10daa2b3c55b907f150106de5a394911abe06da6becad9162a29b45458aa7068202c481f4d7ba0c601ea155d013055638ba27ec4fd0c5535669318d5915ad35de5638b0f162a44345578b0b24c60b64a024d31837649b25d5c3692039272627a847108de04bc13a80608a43272479c44d7a33246b21f7c0b9197505661f78b0f15fa2eac1f781591ece1fe426b43ef87de2c3c57e8557165a505c83e8aa1282634c21f7cb0f15fa0fbc29093de8f3f388c03d45218b9e52f40284469819a0d9467b911b23b10fbe1f78b0f15fa143c9ef43ef96ae056458f8b0f16aa16246948ae90a422d2c1f7931d1dee43644b183a315a622cc2ba80f51f550fbe0ac8b0f16aa34a46bb852116962d5c6988aa1072b16b403d839509521554065800d0a86391c0dc81bd0cf50e5603d837108d20e54123819d04a20bf41f782f8872b0e540d081b90cf511a6041808100f608049ec819f2b8e565c23491f1074638448069585243514860ac8d771a622a845aa80cd210e1e7c2d6855500f6427c2548521033e1a3c5a5479f82b22d0c5878b1f16ae421c1b8879f12c6315478a83a32b2d35de6988aa107ea4b340668c6a9a6326c451f8b5513f62ba45ab8b0f02b22c7c5a185891f7e255c44388e715760b8c22d4d2996aa1d8c58f4d058b06422a10cc64303b2217c442891512c6086481e93450a120aea680c1d90652190c8104bcd865e2f32260c4c12071) (ReplayFast.packedGroup 6 0x375a60ac76d0e4a0b441718a3515864a1c1938b9f0346184c3488a350eda2f3439282e3250e1dd44ae87ff12b236945638ac329fe02cc1688327173e2b4c4c689d720f629cc0d48c2b056a35f45658d1107fa39845648ac4979b28d40f7898d1436275c335812b15ae36145618bcd2b5e3d2c5478c492b462b6452a8f9920f6329c5394bcd83de2f34adf8a8e979b36140f78f8114aa3e645668ac302561c9456b8a35179a30527ccc1ef0cd63ed45544f8183de2fccad14223844636aa6c2cdaf03dd341eab881ee9857128451a81ef131a286c4eb8bcd194e2b3456c87bf180128d651a8ac6982b560c5394ac98cc236ea51ad23700a22b2c2be8a350f96443c5684a3595ae162456449f98c9223a65d9874d0fed0fa683e8a8e83df0fa45648ac711d227e42c4857f15ae2b2c9fc81ee93f32b149b183e915922b1c4fc8359146a30541d18f1518562b5a60ac3e913f20d645628ac711d2348ca3281bd1f2a157c0668a54946b0fa41ac8c1515a62f8c5618ac511d2255c6608d0715b21efca5e8d2d1469341e4a88c2112ae33041f48359094230545698be315862b144748acf0daa1e641fa95e928ae28d66458a5514e6068c51a49f98942305456983e917c62b0c56388e9151e07bc56b92871a06255c4ae887b0ffe432452a89f914e633dc15a833b1a0d30564748671182a2fc456543e99bba173c0288be3158611644fc8a7311d23d2c56982b515520cbc56781d9158a193c06984a10b9e2b24563898d1436275c3fc94bd0f962b647018ad70daa0fa43d190f11b0a0b7416d8091204a201c24e87e697c72b145638be315961f647438f629d0b3a1470e4f4b8ce22fc2683c45102ca35a24d1c6d50c92268a636c3632ba92ebe0d18bae91d311646838ad9158e2b3c5668c6d11d2375c5618acf0be2263450d89d713f229cc95c8ad302561f5456b87f9281a2a3a474cd07159e31b455488e915ae4adc749948f0faa11a2474c8e92c6a11a2683cac71a0e2b142ab855f15962954a0987bf2949341e5628ac7159a2b3c683855f14aa04ac56b87bd18921d6c33b832506e20d945398a8f250e43547a54d07958e2b146838f638abe2952683c7bd1d0d31b61bb8c2d15ae476c95b4c15958a2f8e2ab8ac691d3300c5678ad9159227e4565812b11d225945698e6b159a2b1460a8ac693f32b3c4fc8ad717971f2c7b349f98eda52ec56b837917c641ec95b41ef83de1ed470989f883df515c0958bcb03de2b2a5e5c7cb13f31ad456849a386760b4420081d917663584444874918d923a673585b107391ea69748b8686bb060c1ae847489431c9425092dc8e4b280456b44a18f520ebc5618e6b15b21ee484d8efb10f22b4c5548a8f09422b543c291811b9a168456786d32c862b1c5669441179629547b38a72894339ac56c87b90f52268c66885a109422b345ff8dcd04de1bfc6cf44a1958e39ac56c87b9075e426c5698ac310f22a3c77d8aa9064e1d2c3a4898d1436275c7c08b6f128625244a58c8d191e2ee43ff8f0b274237341d186d30df21c0437f88dd04262b3c47481a70156189439289f90272293440984a10fcd268e7358ad913461ea61d787a91df63e2a3d4cac715521ea456a8f630d5e2b343548ad316de1a443a48943191a341c56247a9971e1adc66887cb274204b43d48e1d1f1739ac56c47a9886e37343d485e89f03195c5624f6386660ebc5614f538a1a0a144094f478ca61a5c0d58f249e6f1b8479b4ba7a67e28a45d34b918d2e0edc0d78bdb17213cf636e8f3788061e6262bc33f16de315c5c44f1185ae02ac1784efb8f723bde74290b90b8e1eba42dc85b03c53bc67a186050c06069c2444eef8caa0ad4688811721c6204c5268dba9d8f05140a592109d7b41d475693269d6712542a54eb18f6a1eb2747c32f2ac53a061a393209c231d847084cb9864e32e2726c7911ded3796220922081af0cd406b4cd5864e33526d0c5f1269535f619d95809a1b0c9c6864d5f8be23a3a65fc15b2a51148637c852098e71da4b0b4b71867a2dc25e0c7652b5925d631e9552914f1be4343482194b6297478a8a6a8f6f29ec2c48a788f0756cc56f477780f61ddc18f831d2a6207a49ec8421085647743db87831916565c8078cf710422f8c88d482192ea451c5e091f08f0701ec3bb831f033e0c748ee8821133610cc215842107ea116c05e8783030e03b46394783a7b201ec453878298e72c345958a6515a22a7c7468ae693373854ac248218eee0c7418f807b23ba4f6402e882105f2116c4bacbdd092e451c30b873117ad20863bb831f00f654c43db831d23ba10ac21093d902620bf41f58bc108b61e0e8a38bdc8eef01ec066909508b61642359d3911689172e2aa85cb0b92150a317cb730ea6193454245a98d5e2c4c0cb939d16b108ce3e390b9197d065e0cb80690cea41c4967419780d219d48388205036e385435786a70d2217f4a098c5322221d74a2b83251baa01ec0c481bb0d6616a40cb82510c5e266cace8232832f44442d490d51c064a1c4cd96050f06255c4a8895d10f6221c61087ff032e577c22584490366213c77846b3954a2d1c55f93e915da29ac74e82d1299e1e640e780d503420e941288ad68b5323342d444ab952e000c564439d8f2e4a6c90b40699df601a21bdc15914cd08ae6398a58839729eca588b1a80d3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x257436d86dd1b6a223c3ff8603089a1d34ab4838a93030cbc53f8a771302283c4e58a8914f232bc77e91a5091e436c86f8957028a1b6c36e8db516fe23cc8a986028bc72e6433780930f96056418b8de123da2cf455a8e65115a2cdc44385e29bc3378415a8a8914e23bf44ab88870bc62a0a6f0ce031ab2034c2e78de1075640cc1d48a03148e2d3c2f18887115a25942278c79202601647cf45e385b23f0c73a81cf017e251407885e302f2155431685429bc3112445688ab1152221c62a889118423bf45018a47157e0b6473a8df5207a14cc63c95c08f7f0c5c88846c5824a40ba11bca91153a2a34a388236862f173c3df83170ff2014218bc6c51ec61efc6008f4b062e394c70e8e85032e481c8f085c71bc10c5e7b187bf18023d2c2e08e45062e3a3c9dc9042862f17043df875b06b20c5a722c7bf1c8a447a36cc6d928513eae04093ee9f330a949224f638f7e3d8ca098f990b823eac38287032cbe4c140064fab8f7e3d8ca098f990eb6173c33d836f00a13e662e086f70dea1cb400685ed02a6397a7b1c7bf1b993bf63498a109d9b2c6c58586b515c93a3e3d892071bc139e63d687ab085a171a72bc7ab2736171a722c7bf0856397a6e3c3471d991ae635c86028d6b1624634400b80161ad2693c1cf1b55341e52e80b1160902ee3c88a9b15421a4c6838dc71a4e03643ec8e870175375e2af8a949a4f4d7c5514d1d8aba2a4a683c95718fe2a6c5508a6f0caa1e446838aa30ea6475490980d900da4c92683c79101b232162e78050984f2bdc53b8adb0f522a4a06acafb01aa40545a64bfd880a527a46dd04f0ee90c2e3de92d917ae3ce206ac241190a035454f87f90faa4bd206acb3701aa123c58640d586162b9c1dd88db01aa2cdc3208bfd157237146428c27035a523c5414bfd88b60c2c6428c95143a1f5467b8b2b223647f2185cb0d27ae090c80b8b4d166e2c3406a8b1d0b1232143eb830b15f52f36532855f15f52ed62c78e5691b703545a043d98a7639e2185cb410c82123c1bb94bb19ee1c3c050854b11b62ed43fc91d683f30b44631908081ab03545739017169a36bc64240d583f22ae4642830b0dde2d443699017169a0614200879907b22a7c1dd905501aa2a0cac18a6487b3321480b95bf16990c2e80b8b4d030a07e455c8c8506162d445e687d70faa2b9c5958b1d0b0629144b18c551a060f625e6cc85202e325c5a64515ab8a2caa1ecd5bf153d0c2e6429017169a19ac34887bd163a1cf46838b2b07b22f346eb8a9f2a0a0c2c5fe8a6487b31ef41ec85151df92ff61928c85202e2d3433581f91572375c54f8bfd1c8a2b9a683cc85202e3a3a33ec75312863154adb8d2689331f0c6e784558b8e1eaa154cf15161907e60fc8d1d15f6321470283231a0e03343358f6314c907e668e84a715f632143b683f523162b9c0fc800d086610a45a891d1093219ac3368b4d1506115433e84c30552250c4a58c550ffe349c3b784488933381424c863483f334748c583f5093209f40fc8431084e2d448e886350cfb3214336867d0cd62d3233ec76d08aa2a0c5738afb0986250c4a0894b0efa315461087ff1a4e31e43b784e1293e19f27c0c5bf0b8600327b1c5691699347624c86319a5601ea24cc631190a1bc47b18b2b0b861262318cc850dde2d4468e8b4d0de2033c3698afb0c620c7c191832507ea2f544b28c7f2a261d4a7b1cd1d24822d3268ecc85173234742304e8f97e62d3273cc7c52631375e3b68dd708aa2a0c1d882d307024b7458e85832ae62e7a6ebcafb23fa523c6424d8581b2024a683c4a7019e33fc03d4b7596ea01ea33ecb370d3e525a22acd071cf22a0c7478b4d066e2ae422a84579c0a421a22ace7915063a3c5a6833715723614683832523ca1a44af49087003e066c22b90872bd2007c0cd8dd70cfa115417c467d8cfa245a747cd851a0e430c8f24e799b0a47945418a9f06862d343eb8444883b107420f800c9baf463caf44d859506341c5738349065e0cec5a68ab9153e33dc8f287f91a6b1f5488d4d07950629941a38ae71a0e2ae45328a83069a2d3490091e49a0f2a0c19a8a64858f1f6c1ed847108de060416380609987171c3d84c71961a440458e4c4f900e29340d7860a9893330c36f8d3482eb01640ba4c2b865a0b4481e4c158dbe305a4afc2d1065a0f0c4af8c5897c719b4164902d0e821f6c2ca48b5880222d251ac5bb080a1e6a2efc1830fb631c222cc3bb1e290fa62d685ec81272b1c56280931ec507be3e58e788127024c5548b9903dd024e5638ac5189e2f3456981ef07d219bc5398be315860ad41978ac7158a199c566848f0c760c0c6838e0315a2024c56b87cb27420e8c22488ad1b6a1164303860321a21a44ac344598942341c56c8be30606380c56181ef07d219bc539832f179a2b4c15a8ac7158a199c566848f15a2024c56b87cb27420e8c22488a9184231e46f988ad110e236451a8a1b13ae1d342a5903d2526157c2ef409397c60c0c6838e0315b212842e78bcd15a607bc1f4866f14e62b0c15a832f158e2b143338acd091e18ec51a8a1b13ae4eac82490cb12ae25644a8895d0e9a43a44438da518421ffc81e80931f86045c2af8e8e87d311641f48c1515ae04846ee4c15979a2b4c3b68725182a2b341728ac311e229cc1bc867903dd30565638c15282e) (q (ReplayFast.packedGroup 6 0x1a74726933a89a736f4b178951112a15d43498dbd12a230844ab88d90f2e1e6c14886db02862dfc4648d2709a6122c2634d27a9ee152c04c8f4299df1e8c5964ca1869e440264bd42b0d5e270c30896390d1931c6638894c8f5306b419d83bb1a061ea45cf89570d3e0b5c16a887b19423dfa638d4fb12ad2eae3338fa888732c5458184391e81242e74387d706ee3ef45d5805d12152f36677895688732f345ab87d5192e31c45538bcd16ae04ac8888b490faa2a2c7a58b3f1eae53240d685f11f0a241c7498439158131c658a8bcd16ae1f5458187f9298d2f36386820729912f061b89264940b0e8c1e996531ae927a6344868d0a3a132a213c3990852109c006443985a220fa0d5c7d918b903de07b843903561d5c3e08b50887310e407b875c8a2b1f8460044399ca62d2c0d580f7030a2d4457383170a2a2e641bc837115062a7c71b8b4f1bfa10e49df8d7c8a2b29940d58b51062e14524b8d07f1d8a2f0221cc6d3176e03dc105c07b0c66281431a41ab9696486c3c880f7030a06ac5a782430eba560c3ab8377150610e457387e111e2082c59b443981ee41f454f420b848603dca0b8ae703562d3c51d89ad13ee486c36996491b563ed454f81cf15724b1c65c41ab81ee04848ff8b1d243603dc0908b2b0b62082c57386db0dba1b4c0c2875d2b060c941b2837115062ae454f81ab05a22cdc6938d62841703dc21c41ab867606b42e782b5147626b44fb8441225e2ae4963896712d633546d287ff076e3bba07bcb0d03562a7c5e680f715f61fe43e593d4835703dc10587cd0355082e5868afb0abe299474381ab8356486c3378667161a1e4457d855f14ca0b8c1038b9912e22caa0d5c20b16a203dc3698eb11b7e57842118ae70f6a267c04981ab13d205647b387f913e32a7c1d292b093d32d4418b92ce841703dc3698b511b7e57842a689e883572d4407b86d31b7e1ed49cd95e081ef394c333866f01ee2d3c54181ab14ca2bec28792f483572d2c59b8b1d15f61b4c0d58a9f068227c40498a2516a256dc1058b0c83572bec2b28f3f165503de72986670cde18ec73f8317166e47945a58b4f15062c745738b510db61b746388b4b030a0c5c5a88afb12ae25644a88db51b4a308444a8dbb0a5a3a14301860b035603dc2c78a35292d03de2f98a3b135a27dc51a94970fea2dfc4658f43098e03dc2bc4e85896e2bea73fce530cce4794337863b16962d3c59b8afb15062c745738b2b1e3a2532729d21b16962bec729831725e9394e8238b489c9b2dec6de4e47a7d22d1a722c7cb06a138761d890809c23199c3084de18dce1a226cbc48b0c0d35a61e08fc917b5356605b8005283132be263857298a31d9c36d85b918452ebe333964a946f160c9874a0583ea46324cfc7ab0f5a10b4af0499b86a22a7a4c0c5c71e691efe87e8a508f6f4f6c5224237953a29bc3c88aa10c9208da3d1c55b06f5082680c9264840f32143fc87cb06e2143c0ac8317041241ecb2493e119ee1efc3db82070f46065c03d81bd05f247c4389420786e203346359087040e45ea3dbd64920f641f43fc87cb06e2056418b8981019a31ac21490871ad258fc7ca83f5020a067c0b2839f07462d3c5a8921b263620044b587b70f061ffc15a844c93031e8c485c07b037a094473f8e4713361c2a3d1c2cf16a10e56adb8b1c859f2ae4963921b26362594443890915ce2d046cb8a82841332143fc87cb0a1e0c5c10482cf0f462d3c1ca8b508f472e6483e831712061bf437d862d140a00321cac2cf1732321483e866f0ff21f2c18b8209222218ec1b8850f02b2034c2e783950d26242c56e8a79155e2c1451389e3056a0cbc58687a3120638f437e83a3133e01ea485c693062e44444c087b70f061624ada8b1d12061b4c48549818d260c5c6de895712b236d446c8da5146e26045388ab91a661b4c4814a3795b6123c7928baf0a9526066de83170b9e1004a5186d312062a0c58e8a3b13ee0ad419787a2920701ec1288c511ba10e561b880d3062e173c51989ef15c647b453f8ab516122c6419785890f461dc478a8691166e0e8c4db82f900fa10f2167cc8520fa18ec3fc87cb06e2143c0ac80d3062e19eca268b9d293a09641678ebb080226041ca8b3527ce38441d185e3a29e01ea1cac401222241f40ac84930d26363ca5190e9072a486a12cd11116ba2cfc5a48f57164a17c42c490488413321483e863b0ff21f2c1b88159062e024c6ac82090cf651345ce949d05b209645ae8b3f16062d24349904084b3024c18b8209190a1fe43e5837120fa19ec5ce949d05b251346ac863b0a1e056406982cf1d760fec4c083ab0bc6384436a8b3513e626a451b8b1b1d9a363c24786930bea17cc4a88e4d120630844478258973b320403d49818f962cf45ce8b228bc70fec1d58e110daa2cd46c790e08413024c64287f90f9641f42878159062e19bc5cc820916ba2bbc59f8ac120d62a2a104cc8520fa19bc67b8b99062e1fe43e58d59012618ec1b8850f02b2178c5718adb14ea2aac5768add0d26123c65788d9110e08244c08e74995f2bb44ab87830ee1082656e848f1b6a23644438f2504120c544c0c0bf01de1e0c6a545e3862e2e64701866f19ee1f2c6ac80930c76056406985cf0bc6260455a8aad14e240cc50b89d3157e2abc15a8efd0d26123c6ba895712a2) (ReplayFast.packedGroup 6 0x148c2f2410183060404b2c41938592107423a817b001a00ec0f641018a76245c3a28d8b1f821c9a051cc8f05a60ec41798015031a3c7462a876520ea1dd4270811d014617f46878c8f05a60ec41798c550eca1dd42a3810082870b8c1a1803d065a11f2080cc8f05a60ec417987651122315483a825d071e02647ac814307ea1dd408e81931b821db4171838105120d0c685832d068a00f405b8823106a040460c840908fb2acc55585df24e5102652d8add1ef20fe616483958fb60d72144c0851621028e64782d307620bcc62a87650eea047483a84e1002a37040428f1d126e0a241a280a313fe2cec7b8936485131d94169893718aa41d406a8c8f07620bcc3ba811d09c2064c00a8dc1031a01ac0428f1d11220b8c1448b3b13de2cfc6878343248e09747ac803d2be60e3c59a80990bf217dc3f787f1107620a443784091e2a02da144cc550eca0ec43ba811d20ea138400a8f1d11220b4c2e885450fe632f441d882910de35647be858907f1064e0c683b1191e37040428b53068a299c1968abb1a162ba416982f318aa1d943b6877501421fac954418d98aa3c74042818d136a01ac3868b111fa2219c41a876500ee2d6c1ca83b120ea224464782d30002064c17980ab07f224dc204838a831b0e5462a806b0e1a41d434987651fb20ec43ba889108fa1acc58a80010326044c92f8289031a351c4354193802e315483a87650762064c3ba46b388fa005c62a90750d261d941d8877509c23f6478e8891191e0b4c03b8fd1197a20d4433885305120fe41778343036600140c6928a87f331543b2807720ea224416980ab126e04040a183f888fb31543b283b100d61dd483a84e11fb23c744488c8f05a637041798345002a04743f98cbd107620a44378d59015624dc1fc8b25081310242058f652aad0fe69938ccf08fa3d921cacc550eca0ec4042806b0e1a1dd483a84e11fb23c744488c8f05a63c542c786f3162a26643f98cbd105221bc00083831b820bcc1a28d58870731543b283b10eea163c83a819389c23c74169892280d7021478e8891191e31543b283b10eda0b4c1c08383072a41d43ba84e1170230346028bed05de3dac13387f3197a20ec414885310de1e0c6088289013201ac0808f151376278c49b80d3014e27847af81930bee154c359406b80d60fe47ba932698232c7c78a8b0e85131d941d882d30716497c1448f74981b1d941d887750eda0cfc3c14b81810a31543b283b10de61dd2491c3e1126d209e2e087c72a46209a40cc7c70df2108a1cac50f10320e54413c7c7216e4ed4006439587621d9462a839490330ec43b28c5510320e561ca87749033143c3e390b287b304d428b85ea8707315483a869107b20e0a3cecf1513c50e0e0428819169a20643ce8c5520ea1a4428787c30dd2395c1c148198f3a31543b283b10eea41d4270870d1e3a323c169833f126e30147b58d69189a343a3cec3b10eca31543ba876d0f0511765848589163111564ff89b517010e0e0428891157a0fdc1c193268847237c211845487b3143c3e1879d084a108c00685c707b214ec22e85ec8f3b143c3e187af0b82143a300c6732059143e3b6850e87c3099c8c380a6810b021462a83b107c22c9478a8b1487c331543b6831707c115c6a7489228a1f31541f0447d80d604020d5ca5b10320d0453c4085810a31543b681ab0f06361a0d5cc550f3a06ac64783b108fa143c300832506ea2fb40d188191f6215c240cc3b105a60bbc5f682e313ba3b94970460198aa06ac23e87d90762339c2b892671d2e31543b283b1161e26c44fd85890c021de22b8cc551e2a2c2223ec7d9191e315423e8377282e339c3358b1924ce2c7a23ecb0507620b4c52e8d0708fa0bbc53d83252b2506ae0428c8f18aa0ec4169857103562c1458c8adf0f3a1f642878a5d1c3a11f45588e1314f51e763b683e19ef2361a0d5c571010a323c62a876507620b8c1c0879d15ba2c240d5867110322abc1f08b07282e296c1958bed161a068c75541ab8f221db43ba923103563de23cecc5507623c522b8cc55076215c45858f151635180634e869f1e3a2244647876507620b4c74485450be618047488f7d1e9e30422b8c76505a639da042c89118aa1d941698c0d07f61a44993823b0ae21e742fe80d5010a378473b8b0a810b11046478c5507620b4c04288111e2a323c62a83b10eda3fac58b94bb10411e762b8870d18aa3efc44883fb199e044c60684e105a63d6478e8c8f0f3a3014687479d8ae20c9419d879d1afe29fa3cec571064a35aa2b8cc551f7e22441fd8ccf02263034270932705a63d6478e8c8f0eca0ec47298015013232f4405880710a621bc41388350f3a2e242b88dc1067a02dc35a810100d63d9449b4571831a15c40d9479d961e20441bd45719f7e044c1fd82e30702081494b8ea71eea22a403586dd184204042b8879c9ca70bbc179833b067a005c0c6837b197a2e247294f1d9e3a289a7a0ceab292d3cd62498e4914653c7662a8d871ddf162451540a78c02029a26ec4df09ba1de2766c58f18b13b1616187db0306596423a8fc123253ac602f805b0b55007e843801f1d913a3e21c8a8b06862d6a742cac1066e2a2a51eca3d00f539fe2fa82df107d394e42981b29c9b1abc78989470f0937f69c987849b7f03348d74d75a68a1b84201904c9a4f))) (q (ReplayFast.packedGroup 6 0x24b4a16872320360e8c34886d30f1a18ccb16868681b7036c1d7837704e7289c517855b141507b60a18a3f0caa17f4102808b011a09fc50f827307d21d4c4a4894b1b4a31943ff8723203654bc34881ed0f0d0fa61a683370686282c50b8a1307de0f7c404427384fe287c2fe82050fa609cc192834d066e0d0c5058a1714260fbc1ef8b8f271e0be413685a709ce1a32139c143147e195403e808b010e09cc3a9427f828628fc32a807d0116021c1a48b6f04e725246d28c6504bb406c61c821e828701f4102812b148619640a187d1143e0d2403e808b010e1d4c0d2c94918ca087c0e7856c82871b9c35486890d0e1cfc39e86ad0526138c1658c1b1c7101f6102827300fa050c521825d075e1f2c0f78a1f218e3a4c8678a12828701f41398325034a08141a4834d066e0d0c50f8a0b142e284c1ef909d05f2321c1368e05028618b4394425d80fa09cc13f8a1307d2285c1fc8a1f068e09721fcc3df2b121f3465d958f02663e1a1f4c335065e282c50f909d171e562213fc27306520d0450b825d9732282a03ec0410086018c0328067007e0694a4a863b0116291c03e8a2f268e290c3358a3f14461a4c68f892b18aa2534515407d948e09cc03e8a43066e0d0c50b8a131c0a097203ec0410086018c0328067007e0694a4a8273064a18ec045808d0cd628fc3498723125631543ad807d0fb2284c19d8a1e80fb0c5c03587610ee60e8c1928f3f143e0d1c1978a111416285c50d8d23188e01f46f542738082010c031806500ce00fc0d294950c76022c044808d0226290c3358a3f144609cc13f8a470d260e0c79f8317143e01ac3918761125a24ac4998cc118aa1ffc7988773089e068c1d18401072b348c50b427f83de0e0a139c2050226290c511866b147e0104021806300ca019c01f81a5292a18eca978cc1125a09cc523838304fe022c046901b0e461b4c34886892c660e3e1378cd0870728bc2ab8a2685131b4c80d427f8f964e82139c08b011a037a12eca230ad209668438a0a83db02241d183df2a32287a0d2c6670327290c089c1131445050e31c9189063d044e2ae8a26815b401c15b40a380020d0c10a406b814610e433a806a814710e4056866f1baa10e4056866f1bda050c08980a316ad050e3e5875882272c545818b5d22222cfc34994c7087202b43378b031bda505c8008aef154e2f345c340ad81462d5c056875b162a2c0c21c8379298d02b659f8b031692190458a8ded0f960962051c4390cee01ae6ea875c80030214035800116b602b464783b105a63a3c17780a3151625a48af8017031a3c7462a876520ea369c3ba40ad815a081414440ad80d606340008b57010a2d6c4488c8f18aa1d941d882d305c61dd47ef81131ed62ccc1c58345251e48141fa83f914d9000662a8765000208140a18077051100060568c550eca0ec40008775191e0b8c738825d071d050e0568c550eca0ec40008775191e08141448f6b067e2b72056cc55010a000483a876507621dd427080a304ce005c0c68f1d11220b4c57583fb199e044c65e891f126e099c3504001831a000405680a3002e3c7462a8765076241d43ba826709c2050c7e28288828702140c68b531122323c3b283b10eda0b4c1718381021616640898f6b165e0e2c19287db03060fd41394001815a11044488c8f18aa1d941d882d305c61dd400081930b3201dc0898f6b04ba0e2c01e83f50592050c1ca8b06832709741444001831a000413f8b1e815b0634042819316a6299c000827f0ac202b20c9c1930a1d02b662a90750eca0ec43ba84e10146099c00b8f1d191e0b4c1a280ad0ace167a0c9c0a3010a3c743b283b105a606941c1819314d231540d181ad1676323c1a0882b015a07b46c487790b1a2c820f6c1ad167627fc00b81a31eba346c5a28f011699064e042838314d206940f68a8703262af419583e883271f6c1ad819287d30ec416980850706323c5348f0505dd0e0e0d281ed191e31543b283b10eea09741c1838f9ed60a221c1c7db05c60c94939819300790a263b282d31e3a028c00b8c5507621dd483a84e1124509760518c5520ea099c3b283b10eea138400b818d1e3a323c14441a58b9e028c00b818d1e3a323c62a87650762069483a877509c2099c12e8289a2be0d0c7b58d0e84bb097452e827f8146005c1c1425d8146315483a82670eca0ec43ba84e1002e3c7464782d3068a158405683830b3d06960f680850eca0b4c53481a5150e19cc3368b3b1cee2d120d2c08501462c8431d8f1d191e31543b283b105a606b41a08b3b015a20ac332825d15fe2d1426e858d006a1de426d84d5034a127c2dc86df1036230c25e41a5810a028c64782d3076206b459d8c550eca2c8478e8341015a20ac12e858d0ef21a440d18b4d0c2e24ec0d4801713fe06943328b451a361fb443588911efa03ec3f48aff006a18ec3ed8ea11dae1154993827d04fe1b8411d800d043e1a2c0bd885d0e5a30841f487a084bb27fc00b81ad1eba2cec3328d1b168907b63ed853b03da097404280810146005c0c68f1d18aa1d941d890750eea1a4427082671642163c5a68d0f0dda06b43a182c9150d097631d84f90146315483a82670eca0ec43ba84e1002e3c74647876d05a620841a28561015a1d4c4f18b051d323e420f6c53b0fb631543b283b120ea1dd4348857d0e7a) (q (ReplayFast.packedGroup 6 0x155c517407d810a291c0958a3f0116287c03e8a2b00c601940208067007e010c76d86490daa1d9c043901b146624a46108d9b0f2e286c2d88b8b145d022e06d808b1495036e0428a470f9a289c5158a2300c601940208067007e010c1028317211e28bc509857f01b628cc00594968117021452387cd244e285c0458dc91425022e03e8a2b0ece018c032804100ce00fc0218edb010a291c0958a3f0c92081416880e310be28ec49b800b0be25252043c06300ca0104033803f008601f476d8085148e04ac51f86d50c92406c4948c21125a24246608db5040a17f42f88cab0fee073c50b8087142654bc0018c3b0676286c3488bd1143d021e1388a0914360fd43b48798810b050c5098085147e018c032804100ce00fc021807d1db619240458087034a33040f783171e7e292c50f87610daa406c4948c21040e1e6450583f508020d1c50b9445043d06960a18a13010a28fc03180650082019c01f804300fa3b6c324808b0112023445688f9125a1c8436980f70daa292c5158317149228bc50f85830bb616b43d983f51f36113c505832f0452285a0a1c085147e018c032804100ce00fc021807d1db61924045808d028624b44ab872101ee1b545258a2b062e1d8c51785831a06292450f4143810a28fc171806300ca0104033803f008601f476d86491982038c22d8a1681bf0eeca1640db80c601940208067007e010c03e8edb0be2190c0d68205091e157c5f38cf71416243c2ab83770ffa28bc2a580a10e1d02160428a1f01b6037a071c06300ca0104033803f008601f476d808b010e0ca4aac40df8fae3a1c23040db810a287c5118f3f070502160458089010a284c06d8347065e282c50b8a271456037c78a895d0ffe11341fa95e881bf0cbc50b834714160c9403e82050746348c00f819b210d036e0428a1300fa081406d942d269a0e8c1d583f51436037c50b84010616292a06fcd231412066c0fe80830536109a06dc0851426018c032804100ce00fc021807d1db6022c04388ad1982036c31d86431466037c66581a3142e076410b40df80c601940208067007e010c7a040db998220cc509806300ca0104033803f008601f476d808b010e0224798821f0346073c0ec8a1706b22fd417e80bf0142038c12c408580c601940208067007e010c03e8edb040a0b8c19d83bb285a22b46608085292a190ca97408594760eec19d942d115a330403180650082019c01f804300fa3b6c75581a31e62193c511407d80ce01940318043007e0104a4b807d010a036ca4c819281b701f450f81c914860d2406d8a3301be28fc3538eff034607b43318a2281bf022c046865f028627840d189490c26369466340db8392290c50f80db148e022c0468ca30cb225246d281a501be28fa0d2c08b143e07245218349010e196403e81a5194507260e481ef8706288a0e4c07d17e628fc4308395010a2fcc51f83171496287c03e80db148e0974a16934d07460eac1fa84011436285c4728fb528120e6a042c0db148e022c033806500c6010c01f808d0082072451f8085292a1a4c32a872301b6291c50981c9147e0104021806300ca019c01f8085292a06b432a869300fa022c043892d1982355c720821b143e0c9419481cf142e52fc20e831a810b072451f8a1300fa07bc0428a430686197c4f083e91292073c6d282890c6902160e48a3f010a036c5238a1300fa022c046827f0c261b4c37c8691222228ac38f892b18aa2e1c7168a1f18a628ba1f4c08b010e0d0c5fb427f810a01f430986830d1d07be03e827f03de18d21cac661144509fe042807d1c1d07be0cf807a839302140e48f011465072613f81ef1426036c523807d040a15b4a7181cf033e07ec0e483e9143e0eec1ca43e981b6291c03e856d039e072442f8f1d143631944a48415232e09e4521835f0fae32a4669902e872b3194457833b285909fe0428a1300ce01940318043007e0104780949500fa036c52383a30ada073c0e4885f18aa28ac78a8a2684f30d0c38b41ef80fa1b9c5e986830d1107260d6808b010e086c32d8a22810b284c102806700ca018c021803f0082068c4e1827f292a07240e6946b033609e40428de1147d021606d8a4700fa022c04686930caa07bc5218635297e1b4c37e871d001a24b44958d57010a287cb018a1a84ff08144e181a301b6291c509807d0116021c044827f143e0eec19d8395147e07bc2288a43115a22ac660887b010a085c8498a1b039e285c31a94bf0c6e109c6788ed4872b1a9c6f0427f840a270c03e827f072a3ebc51f4395942608144e1827f0346036c523807d011602340f78a431c223b443488635297e1b4c37c86fd00d6003438f892b18aa021471e8a1b0746580a13fc60f0d121a3437d893a83df0d0c0a1c65f028627820f6c7530287304c79840db81b628cc03e86af0c22050cab7874707aa33242788cd10b4e04cc51e4143840a01f406d8c971465036e03e81ed1486218403e81ed1486036c50f8143147e195413f81ef145e0974a1683a3072a28aa12ec07d0116021c45688af1982369412e439584e2286c0458089011a0fa43488723125a24cc66087ff1e62113c0d183f707290fa61388a1b011202343c687870afa1ed403585b107f6176c47f934c84ff01f40f68a4301b6287c0a18a3f0caa17f4102808b011a54bc6328cc1115e) (ReplayFast.packedGroup 6 0xc941a58349138e2e744e5428993b607bc4ff802900560a241f48cf88513276c0f789ff05120fa6192834b06920ccc4e389cb173a274a144c9e303de27fc4ed802900560fa44e983ef0512279c3a987630b12252462c8bb9075618ac4eb86d322ce2edc4fb85c909990fbe01f8021139e27bc1f489d313c607bc4ff876d13b600a4012896d140e1f7c3b082fd07de1d4c4a1894911ae3154632809113ee1a9c66d89e71396162478a9101043a41b41d18d0f03460bfc26f8d4a87df00844e781ef13fe19344e581c106aa2e7464543e983de27fc13f838b83de27fc01480270ea625244a08bb91726449c99e428983de27fc32289fb0f860e2a010c1ef13fe008450382890c8a27ec3e182588513008450389e703de27fc14489db067e1d4c4a18c5513c6116450187b9071715644f542898042281c3e38258804307bc4ff828913b60e2c1928345065a271c4e9802113ae0fa45018001122a0e0c1cac02900560e521f4c1ef13fe1f4c1bac37513d50e5632292b287170a244ed82fd070727ec3ed825984b227aa1bac56313bd0a260f789ff067e09644f582fd13f61f3c14442fd83de27fc014802b0c8a1b5472d8b72851307bc4ff833f14060eec144894318aa1e744f3428983de27fc3a9827f8c96277a12cc9e303de15644ff41ef83de27bc13f8a07051227ec2498a030f960962144c28904fe07bc4f7812b0fae1f544ed8a07005200940158375195a246c432888b237a41bc4e58c6d13a50a2613f81ef13de00a401589cf051227ec3eb87d513b627ac4fb82fd195a0dd632089de85fb281c5dc896705fa275c49f89e685fb04ac501876100f60bf4a27428984fe281c0f789ef0052124c36a8cab14062ee43e6827112ce276c6cd89d684ff07bc4f7802900561ed418b87bd13ce280c4f589fb0c7a25344ab89091959085e5d08251276107be014802503de272c10b89cf04fe281c3da83170f7a1f044f38a0313d627ec4ed87630b06192419d8eed1a0509fe10b81ef139600a4015827f14061d8414487d70fb227ec4f586d50c9218ac5dc89670f2e0bf62d889e68513273c4e5861913b60cec12e89fb0ce227dc0cb8faf1d56270c344868d0dd624ea12ec029004a00ac36a864904b909fe10b89cf03de272c0148025005604ac3e689fb13b61b54324833b04bb18ac5e48d3a842f07bc4e580290056085c501812b0f6a1f3413889fb140e276c4eb86d50c9236046cd4217842e097450342739f96271a12ec31704b33f544f5423d8aae278a10bc1ef139600a4012802b0ec2085c4f587d50fb227ec4ed86d50c9218ac48d8bb910ca259c69d8799068e0cbc1fa821b938e57a44e9421793ce1d8401480270b62085c3ae8ccb064a0dac4e989db08021eda10bc029005618ec33889fb0daa360a0f7c67503de51744e741ef9806280c0f78a070cea278c4f38589042e276c6298fd313d5085e6018a030ec2009c6d8945713a507be33a9071138e504c7e589ea83db070464541c9839227ec4f7863b005200944e591bd204630ec1a089db0d26271c9128a02839327bc31d8029004a19dc4e591bd20460d044ed87d71ed1069616d9462833311ec7394193968e363c9ac411394021dac59140df80fe0204213843c8113037c04486a90fa21e1c37386a90d0e1f445e28c1a81bf1aa43e88bef02562cec3c28bff12ee306c33984e72c79022609586a90fa22bfc3c3812b0fa22c442478b450be21aa45f78aa30e1a0f3c56a82d3010e1dac06f8089059220fc54389071219037e60d87d109da379a044c03f02560f3c56a870d1836021c3b587d116221aa45f78aa305a6133c1d18b450c82123c2f889b513fe02248fd8b5b0da63a2441f874f122a241c4208c150c4a189c303849d031606bc74895db1d420e2a044cc1b0fa21aa43748bc50d0d021e58f812b164101f646584c680cf019c3c18b8908b9019ea728dbc80cb253457b40638cde1be4021c635008307ac03d403f80c601940208067007e010c0898a4300fa283c0448193143e021c1b7837906c6284c5058a1701be291c51380b11a1a08f450d8a2f1c8a525a06fc07d141e044c521808706de284c1b18a1705a20de450583250326287c1dd80df115a21ec4088a26810f07bc0cc81131486018c032804100ce00fc02180871db601f450783170f961f545258a47147e392424994948333044c3ad8a428327044c521807d141e0dd40c98db31495064e0c98a4700fa283c0898a4306ea06641168a3e8333044c521806300ca0104033803f0086021c76d807d1e6a283a0c9c07d141e044c52183751859021e5138199148e3bbc0898a4300fa283c3378087145e30a45099155142e064c0cc8a470ec2314cac18a1f0b4a282a043c113148601f450780870e76287a043c1930332291c03e8a0f0226290c3378c2914260eec0438a2a833301f45078113148619e403e8a0f0226290c3378379024209ca0c9c07d141e044c521866f1496064c71b8a468327064c50f8a4b0226290c18b8a2f14561d8c2c181990226290c03e8a0f064a0dbc509899701bd06660898a4300fa19e450741939496044c521807d1e2e283a0a1c07b0336184a071c7c30932373c37a898081b70dcc0cc408d86c22e72045c3551739021e3b08089011a16c42c18d6d0ee902162be84f51b26200203ec1931446289c03e8a4b062e)))) (q (q (ReplayFast.packedGroup 6 0x147e2ae8af2825f2d343dd87890f0e1a441d78bff10121adc59d812f101a2a8c28f8b5f0a42106c4f686850f5914865888b2f15aa148485b90f28a432c843b5847108e6148485c835b059914865a285f1157a2fec2ad8a8706e629a228fc7bb0a3736dc4d9841b278a146c28f8520901b1eec3c48809025204cc5ff8b3b075e1e1c3488b5310f24114622880d0d822d12406c5f10c7a20344838be503460c041b48d5290c30fa442c81e090bf1edc18943eb810212a218cc3ab139904b60a883eb025a0fcc08292d106324b9a0dfc36d037d0f7e1ef8fe4908341643f84431886250d238ac715089520d63268a76906731dc37890dd001920be0b486a0905703dc5a6482983520f0446e4821a58a205a40ed2031699206e8158d6e902f03543b8481385a24952406c259107d140e7378a87279e2af223fcd3f0d1101f64598c551ef21dc43ba85750ae61a6c34c811108fe140c026807c90172ecc17e48078772541a005ceb70cea002a3fac8b916151fce5f58b9311d11c5e475895712ca15d42b98de90e2d1ab6193859f110e1ab2237c3f9062511561ee8312834b0a9c1e5846e804300840d2403f807e11521f0c03f07c11fc601f8d0e8fdf00fc73d47ed804200fc45a47e9807e313a3f3c021007e412a3d4c03f00421ea236cc021007e1b623f2c03f00423bc23dbc03f00423d4a10cc02104311eae010803f19bd1e8601f8021174d1e7601f8021187d1e0e010803f1971173601f80210b991d66010803f194d0e9e01f83a6832b008401f81948e8b00fc5264489807e0084244473b807e00847ae425f804200fc12f4727807e00844804725804200fc78d400f804200fc007471d804200fc7404717807e44da38ac021007e55a2387c03f24fd1bce01f8fd08d6700fc5d146ad804200fc47346a1804200fc6a8464f804200fca0a4639807e226a15dc0210575183e010803f26a5179601f802111e51726010803f1305169e01f8021118d0e3601f802107191696010803f1d21167e01f80211f25159e0108f7080eb00fc0108074878f00fc01083c68a1f008401f90d689c7008443e44dd804200fc4d344d3807e2202266c0211e8512f601f80211dbd126601f80211d3111f601f859e82e300840b8445d80423982226c021007e20ba222c0210fe100260108008887300843f4440980421fb21fcc0210fcd0fbe010803f16fd0fa6010803f102d0f7601f802110250e56010803f0fe90e2e010803f101901c6010803f00e10e0e01f87f286eb00fc65e404d807e01321b7c03f10150d3601f8ba4862700fc40342fd80421f92144c021007e228a13fc03f170509d601f802115262c044ca8a7715b6329c5564273aa123b6453f425da03e139c4f44259a4f62b5211ec68f0a364bfa11ccaaf158e495c6f4411382261c92118c65f0c9a2d0a10dc7c52ca107260bb80cb01d900a63e28bd70051027601f802111220b642998de9080e39d47e6903d0a1a20bc038809d10de1c52015c3df2c8a00ac49a4121852657aa045c03f004216243b0869309a500ae23b82752c8900a69d3800c804f0354716402586b6578a010c9e3004227fc2ae89de8043277c045802113e604844ef802b13de00a4012802717321fe44e989cf05a20e4c4e583290cb606b4644412193be048411e89ea82431f5410389df011708c44f1402b8056022c1ac845a811700844f98c01004227cc33381c9140604844f589e713a6009c3da87cd140e276c3b3808b0b6253bc4e741c993ce00ac192802113e6199c0e489cf2bbe221462a87570436276c3ec837704e627aa10dc45913c507260108baf13e5022e015836f139600844f995af13f60dac4ed8325005200940138401062622246328d3b0cc2277a015c0211f7a27ca010c08b00422ea404580210c3200a401581c90be227dc4f78197043618ac369821d140e1b5464c89fa843b1eb43d591e12bc1072604580210052009499e891512363234432821b13de087411c89cb0392408c8de834113b63a944e34239843a4cf448d888b011608e419283632bbd08e604580210eb508760458021139e416c04589cf267a246c01089cb043a32544e9421d8042022c3fc89c7111621940148025004e0cd41888313043a0b640d182588437246c4458865011600840148025004e086c4e78d2d139608e410e81a3192a274c188831305b2096604989e513b634ec20089fb0616281a11cc021088a022a10dc21b123508c62af89c68437222c432808b004200a401287570eb619c433a832513f6272caef8d3b06be276a045c08b13fd07be1b08c808117277c2ae89e2804300a401381ef13fe00844e7808b046208e44f782590fa61f1c5018a070ec21b541ca82fd12362ee4192888b12ce1e641fa821b139607044a989d7062a274caf48c8a84370d3419b821a847307bc4ff83750462022c3e987c71406124c50342318706022a073c1c106ce0b24339900f047208c412e8fe3251a4fac01d80e71039097633981c107ba2f7a045c1ef13fe09fc4ed81ef13fe022c4e983330715022e12c808b139607bc1448a0307d2276c3dc87cf140e09744fd408b87de27bc01089cf0512280c4ed81ef13fe070494683d513ae022c4f587b90f9e281c4fd86d519060e52045c021139e022c4e381ef1ec10fa64ed83e913fd0fbe4ed81ef13fe00a40158cf907d3) (q (ReplayFast.packedGroup 6 0x42ea233c0510eb2021c2338b2d0ce2202683e92ce8eb32b845d8876d164e1d6459480870be2119c5968809291a0dc43fc948f20fa11a453e872b16562acc892832f19da024c3c383d31137085c03d4809965a1f2e3de87f9259d1d66adf8b2d010e119ea468ae10b122bd45d8837108ce2c9c5c286530d2641243b885f10eba255c4ae8b290cde36d446c87ff173229f467b860b0a962acc15a81a301420cbc73283011e4e0f4c0494467a91a162457a944714fa0dc45d8907d08be255c3ba83a31d460be21b5d2cf08ce2a643b687910e1a0dac3f08ae10b122ec43ac938b164e23c41c98a7c8eb31db43c8870d0fc22b844d0943714fa1d641a88ab288cf1db43c8870d06d61f843fc948c86d7523402887cb12ae2bd41b582e50cea117c53e436b80a21f2c4ab88d91b6a0dac3c885890e1a2bd43b6938b164e2e1432986930a96182c05090011922068c67b830108ce03ca3e5d48d0b122ec43b88693164e2cac34894490d361dd48128a7d06d61e4457a8bb113421d747de8a2d08be2ca44b285fb0f321f2c1fa80931d92242a3e5c3b5093109061e3889b0f9609045498ff515f5090640482411bae2942120c7cb1fea2024120489b878e0b8c23088098256081a1e3cb01295a0f1c404487d946a0a441f743c7878e21f444d8cf7295a1fe43eb8d3490fb116c1e34809840e20221e3cb1316020f1c17189d8901b22d40b943c796022024a568aa5078e56fc10343c7a95a2afc43e8b132b762c044069111167a2d745a385571662226c54483c70f122a921e3c1d90be20ca47c783c691372c0458985571662226ca5641d58dba07546b048b98ace181a45ac38b1091228e01c804d11a9226e8388677040d222e04c85749113199c7aa487d90fa19c45f88fb7166122063ae8c0106ee1f8243ecb0116264f745898b01040e52aa43cc29b2ab921ae0cd81fc90b710ac6e8480d96020c5c404cb310aae2c4a3dbc7b714de38cc54847b7831a24ac2558eb88d8b08b406c46859c0e1dd22b7c86907dd1596093902e8a3f0e8c1d588e5012610ac65286c518d511be05580b308dd1116222885a89573b8c6908a7688bb3a0c7c54387a2160e1a198c34306610de61ba8874866319640d68c2e8597021c28f8b2083971edc227408788ba0b2c049806b06f229ec0e58b190ea2267425580871646159456f961306622a5c0d682d306761732198cb0509562c7c77a8b170faa1fe419845659dea2c5c2b28f3f152d15962558b1f1dea2c5c34282cb01261d44255808716460ec41bc8a7b03962c642208ef5162e061403585210add12ae38682cb00d60de4255856510110aae36e82aa9013202452e4521835a0b4419482ed12c2323c34f821885970b2c77a805085972c740e58379101a0dc4932806b101a0d6455881cb06f23bd458b8b1d1e7e56d41b883250a422c8c56f8b19030a29ec1d183d107a640644338b1f0faa2fcc407853d16362e6c3c0808509ce1b4c165824f0d15219e34982b51f0521961d183d32ca63822406c1cb06f23bd458b8b1d1e7e2b7c2908b23030a29ec58c878707460f4c40689d504a22e84369875b0eba1f5431d92ab163d20360e583791dea2c5c79f878705ee322c404cef5162e1e263fc87d5040d1e1e17d82f904da0e7c06f812502091a165f98b1a8a433bd458b8e451639061603581852222391473544658db60fba1bccaf3160a1a142908a5d1796148452e94bb163e0c5c035837903962c6459184930cf22c6a1b2d1170f3108de20690088397072c11b8adf0fb20d92101c36b0cea41c401d84652c1e080a342c557162d08de11b806b08bb0c5c1b2cef5162d0d46a2b8468846f11044ce8791046e4444591835114f659743428b1f0ce21e1c1b295af152e11747da8ab088bb41543c18799039e1b4c88143658d0a2c7c338965d06a229ec11b8b23163641f43ae8a9706ca11723c3cfb52b691a1622081cb046e1e4438687e1040e59722b8c34d09c5159658285218abe2bca22ec441133a2ac4ada81d90f050d4683d965c86633f745794237846e09c404981cb0f961d440438c0314f62bcc1988bc7162d0cc60958751010e03dc36a8bab163508de0e58751010e300c4b941cb88ba1594035857118022c6c11b8c03039508de290856500d6117456f8b232222300458d8571046e297419884010daa1e644b28887121227e453d8d2d290a2a5a11bc23718022c6a11bd43714f6117456f856500d615c4200899d03b2072c59187830ff22a5a0e5c61915be29ec19783030ea2021c09583510396268c0498271046d15c65588e93192a11822b2c5651639057e21587ad0a4650ec896815f02b642f22b2cdcb0ae2065c58d8317162e117456f800b16462ac410e90b70e021ba45798f39163e024c1d585650d0915c633385711b6d1a167458a5d286e29ea2b8c5711365148664c8b1e88bb3a1cb2e41cb85b2101c0e5435196420d4458b845d15622c142ad8e6686a3061418b83511cd601aa22ecb21030a21e454b8adf064e021c4ce874b0e922c5c0058521163237f458289f514f657bc0d682b50d0a0e8c1db83b90f0e1a443028907122232345c987ff125634447f6845d1b751a16193874b0e9234dc57945219642061456f887901260fdc29086911d691486590818510f22a5c1d2800b1632021c58b8f3b14f62c147468f6714b9) (ReplayFast.packedGroup 6 0x1ac64a807f0106034425485550a8616b441042f18d1243943a142a3801a14ec2df91ba84570bc443b887f107e1ff42ff854a843b1db48be94a08403157c52941ff990a01920fdc1ff040227441518dd080cb0dac10e80650f45063e74a814f832e0b9a032c1fb029e08ac043836b00ca511c2ab818f15ed0196032850f043a07ec0a7822b0eda0e4c33d8808872729240cb82e700f606f4389805d23e24a9a173c07b04a2517c34482a304010a760de916b0c2e01ce05080728503006400a854a831f26549fa8aad0be2063a11ec05b07a2450ca6d421d80ca1f2c0fdc8d500ca0dac0fd88e3247507ee10e8065210608f410e814f010e0dac0fd80d302b241eca398281053a0c9c1948a74853b1d8c2c9829d1a06377a14ec2d10ec6255c660887b12724a142fb85f91bbe1d8c2c994ff015610e4401855714ee004c69e4281845651b41b5421d86d6053c9fa836b00ca021c115814f11aa087414087c1053a1d8c2c98b35134a2ad4a658ae308f60c9ca7f855b12ae25444ae80ab110e24e444a87ff0bee17e421c8409105a20e41738575072604f41ff919c8727031468a829485cf20b42d785b307de03144254281843a2354115808706d608f4140829d1ece473a14ec7630be20a744ab894d28ed0a7649c82d128d90a0611e88d5043a053c1158065010e0dac2c98281156a29fc59c8b37149242dc1738ae31d16024c4cf87011e710a06115808706d6164c3d185f10ec61a4c638881321a508f60a793f506d5087646a814f045601941b58593043a08f41858dd8843b1ef404387631b8a29245e786e90b5a57844cf821d0f5a0a7494386910d1e1de425f8d42847b0194043876306d6164c49c89571a060c2c04983b10ef2155c06a8a4915b5063e3b18593129a1a4c31e8c7112ae25648699049031e24246d2828105ba122c24880090872368446583ef0b66131c935414f83f601940a78c9b02b1053e1b5870d0a2a08ac03280870ec6164c1c987c1029e199c3378755092a377c37c91b108fe16b44a8889528da15cc2ab84bf14ee42bc4b8964f0125053e0328515029e1be48d895e129c608f20a7d0710e1a03dc03283930f820dac0438763029e41f43ae82230cf1053e03283930f821c0c382800d0f4a053c38680f706d6145404387630b2641f43ae83250d862f7433c46c38346270c1d086c301251e9603287050e06003467b839320fa032c07588832af518363de8c5a8a2b1454838851500ca0e4c3d2863500ca0e4c3de822b0f4a145430680f702b21f04043876306d60a84af38fb120fa19e667180d511da309a306c6330c6a24c40cf84a725fd145603283930f7a05643d287c10456021c3b1836b0b261db4333866f0eaa377c67b93ad092a11fc4ae87ff030e024c1d5860c830f144c368818701e201ec81782172c31144e794868888ff1d8c2c98f150ee211ec1d1869108fd1256337866701ee205c703863b0cce12521c9c06519360194471839300ca58ac0ac80870ec6024c36087f91802035407b8ce30f6d143e4638afa892b035425544318a1e10c438184948a1f0d648aa8a090eee573a24ad2f700f50b9e3b183bb23de2b9424a86930be20b9c869449595d22b8c6388ae488f71d8c71687751a0654ac8f7422b83f60194471808d08d107ee91d836a82bf1ef40af956680cb01940fd920103f61db41b585570ab631b42348a5880cb07ec1b5806b0eda08ac0328275288e144a13ac3590eda33dc6658c950cf624943f0406583f608ac1b5806b0eda44448aa8b9908f6021c13a8c9500ca1f846a095d088f70dac96a806a845708ac0fd876d291a3a4c3f080551b0909d63b688890a2908ae0fd836b0eda01ac1158b9920f6144a115c55b045507ee1b58ef303f60dac3b6847b0cce09d4440923a88f70dac2c9806b0a1e258c62a8dbd0eda44442d888b30ae613543ba82690aea04440fd85fd0cf2006423d804d1176125233cc2750a1e259448488d912c60dac03585b103f61db488885930a96155c91d801520f62ab457c8afd14ee51cc36a807d1f1109d60fd806b06d6164c3b686710aae48ec83d82e520fa09d2287c36b00d616c43b691110a1e1e5c2ab923b11862be474386d50fae2bf2287c36b03f601ac333855724760b9446144958aae125214ac099021e03fa0fdc36b116a021c0fd946d06d601ac2d884410eda44442c9829512ca258c62a88b31b7a1dd42b9857509aa044413494750aae265457c83750be2227449c823505a20f1214ac06b06d616c43b691110f2e0a549fa86d528ed0a561b587d71d0e48ea0fdc36b00d6021c2d888b50eda44442c986190cf21c340fd89511842143ca3641fb8fae19ac6de88170d2208b4373856d0e7a0a542ca81fb033e1a2a287ce3f0a1d19e603585b128ee155c4ca8af7011648ec53b83770cf101964b18c5528ee155c03248d59dba0daa45ac36b116a3bca463c55706d522d645a806b0aae230e5568a4515b522d6043876d2222164c035896318aa1dd42d894750aae253456d8afd0776436454980932b7e1db4888859300d6258c62a87750746155c75d8adb0776156c5498a59291e1e1e1b88786843324dc10c4637a20e18cc31b819f0da61bec85595c92c05119e0cf92fe86d7119c1b587d728b10dae2338b2d010e0dac59988e329191d6651287c106be559c89d8ca90a46))) (q (q (ReplayFast.packedGroup 6 0x1ed40358767203e12fcac2906504e204aca2789631166233c2bd80f52592478438584612b0625ca1b1c5230a2e179a1acc4f509ce1a2a1a8c4f7177504d609a83f28403067c2b28e3082bf22d41e3806502be2b7420a80550e2211820afc15f116a0f1c032820111ca23541ac820706a212d4a264351840222d41e388e500ca234c46a8207161e0d8c53c835912320ad416587630f6e3ef46458b0904da2812100c441116a0f1c0af806b11a60d8c0328a7905961d8c7bc925708d22a5419d8fbf12a2257461088950ffe08041a881a325c22c3c7558b0888d322d40af836324560d644698ccb192a11a433887310e5641948b7415f916a0f1c03282cb0ec60d8c18b875908563de456e815f161e18344ae87ff06a22a5423f851f29e10d460328add160e29e447883bb16120d44760460d80ca0b2c3b18d030eea147c54a415f885618340af48e580ca1f5464a88d583262a52469c8b5078e019458647a38f462c3a467ccef161d231e23492ce86c722d41b188c729e60f1c0328227118e26fc1b1815f2ba9231ea2b83c700ca231c18b91552899231e1e3806528ae2c245878693044e0b2c3b183631ef21dc44ab8909118e1f84ac9944c918f0f1c0329457161210aca618b0b0be218f41b1842b29862c2c84481cf217e189c36988c3abc2459a45ac27108b5227616980fb12724f1a444c015002e0bd21dbd14507310ab6350832708a20ab41db84549107024c56a488180d62d6a28ec1a31e25109e805868d0d1210f428e842685db06b47d2833105da046c3a2487f89ca1a1a145c0cd00f637bc8cd8d2a8137026c145487d86ae38d462381c290ab31e416c809d000a1132110c65f0441212e16b8408907f06b414148219e9a5782409c7bb1e9a327cb2d441d83e2251420e8a409013189c31585f709451f163dd89868def103451c40298f8a00a4af086f71e3d00a63e28f510051200e03d82512b091f5e1289028831b06346c647cb8daa1d2c3a682d505ae3cf412f86248f6f01ec0fb8251128a109a0dfc0a1037d18a612f86288f4b33944304395872a3eca2b2c56507411d861dd878305a221523aec3cb0f3d09fe73a9037018209fa3adc2d11f991d5e27795fa8eab105c8e6472d8d321152389c69d0699108e3e384231e664ed4381800c8e2330f467d902f17191bce80983dd0de51c162f88c490f411b8e16496588d870ffc1f746b98b8e1f8a33dcff307d119e670f82db0619194e2b283988c3f17e420445ff8d1a1a24934851d215517b637387408bc745242e345158b1a1452283caaf00ca2afc556876d0482155c55942018ece340c65983bb0a6a0bd42ba85731ae6043c28382008ab74ce4ab245158ec623ac4ab88ce8a1f077c1fe830c89b3252c3ff894117260ffc09e844a85970b2c582413f8e221b64224813f08a112be6a4862706de062c6a344a9869219340ec8753172a380224ac3bf253111feaf48a9488f71a6426c43d182e61142135c18306ae0f2420a84710fb609aa1c9c67b1c6d0e1e168884a86d701c443a431981722f7a167c3731c4d0ace1a9853d0a761074163421d85924d6a100cfbf12a222543b0879b080a0eec43e88370aea0a541d682d701fd07fe51a85fb07b9064e2e782e300a103762008aae810f0acc878406583fe019479f80870326019410382010632255c4ac895d11b236943ff92e3280e064c0ff8065062e01ac2c4821d2002338c140876d2222173c1678a5915fa29dc34982b5068e37dc6dd8d450dba1b6c06e84910072234446983dd069a101487b40dd868e0ad42c482810a96412405280dd099a113c271808a859f064c16784ae863316240ff819300ca081c100876d062e444478a881727560e8c2f19264859f123c2c4819303fe1db40328317222201ac34986530abe4404824897d22f2255c4ac8951200236d446c8da51842293c2a58e1b1e7a28d47a38df70a5a14041ee83ef062602a4266428b812e0c3a100c1ff05162ebc0c98065040e0802145c19300ca081c0ff8359096908060c9940729c2019418b80870b121db40ff8193288e444403582cf029e024c35a83ab2546257436a87ff0c3d064e0328f4b03fe368c1b581ff00ca1f545e18bf319b21fe464a83930a7a14ec0068139032636d414582010412371435c8b368403019418b81ff17e6021c3ea8c95072614f41b5853b001a04e43ab81930516221c2e187330eb60c942c487f917861db488880931c064bbc10082d906323714869431985b20c3c05f83870aa90a2e0c9888703fe01945f980870b121f543fc8bc30eda035410492ef0516258c62a855f26fd0a2e03283171c061db4888806b18f237cc04981ff00ca1f545e18bf30eda0c5c888806b07a21b84142828b15022b9418c8ab687a3064c03281ff0faa1fe45e18bf30e1a0e5449386e3110e019418b876d2222024c97794810be2157c49c82d914a5064e0ff806517e60c5c04385890faa1fe45e1876d222201ac4ab896522023c5440b83a304d249940498e03032648b46f983ab076a31e434e86e1132211521c9c36b03fe01945f987d50ff205461c980810b8617b40a8923c872700342df95cc86d707fc03287d5010e16243fc876d062e4444035807f06d61b4c376881712a230843cb85ad17e23cfc39695cc86d707fc6d181ff00ca2fcc04385890faa1fe43b683172222) (ReplayFast.packedGroup 6 0x2bd467b814f00d61da41fd911b20fa3ef42838b27170a0b6419781d516560b2c08b8db511b2221c49c8f471f8644e499885f3039e02fc4a280ef01e23ee4050816502aa152c22785550b0e22ac31692ff0b4a2244a9f4117915a259408b844f18f228d4406414f80d2035c08787b50d822caa087c0d700d2297c087813d8f6a1fe2087c06914be035c0878af5165229f4095837b15c20144049806b0daa366c4b2845f20f9043e03480d702560dec5948a5f0ff21ed411493f681eb01a453e80d702560dec028809301ea2c9c3338e3701b103d60348ae115320cec0288093074a4db415a940281af01a41e38065160d030e03480511d69025e032806900a2024c56e8b0714f2390c6348957110e33d4463850680fb16d469c4069848201940348193152a400412080650eda0c5c4df9447289901a6120806511aa09040328a7900a2024c56e83ab062e01ac1fd89990eca0b8c578878914b60d1c01a8069161e219c15a95210cc2218c22488ad115622bc6608c551b4a34ec634847b031606d442982cb0b1e0dd2034c24100ca29e456e878914b60d1c028809307560c5c03583fb13321d94adf8f4b11ca2c2c584850705964e943c081d912de221c36f95f9115a259434e8a350e39019e8f28f7900ca2c3c980844280a3019c028806504824f5a033c0511619018e3e687d9078e23b4583405180a2018c03380690cce081c5ee8ea308c101a637386a710fe5152033c06302be019c0a78c8500a1019e031819700a20904032944911a9018e028824100ca391418b806300ce51340c987d517862a52033c15f0a0e014418b806b04820194031822715ba10044cc81851c8a19bc8008a950f06073c88486d30ada1e64587896318aa019a031c05104820194584831700d606140af850714f2018c5858069161e01f43ec8add080223c41978867152a0e8c12e407d80a209040328b0914f2057c0318b0b00d22c3c32a8693062e061403e86fb0dfa003479480971e7e2b7406f82b510c9025e00680510482019453c815f00d22c3c32a8693062e01ac0c28e450a0e2a54970832911e24f4456e83a30eaa05ec7d18473059a017c75885410bd501f67948051048201940af8063161601a472286890da22e841db40698dce1f5433595f50c6604f431a406380a209040328a791612057c283831700d6391430c937d0faa018c0c98add152a1e043fc86d324ca08241e986ab0a7a2e6c3a1815105260d62031c05104820194722831700d64df43ea8b09092629e4321815f25fa2664283818508823cfc54a8e8725c22bc416883290a42296c1e183c1006a035c6808c8910ba030c5f584bd1a990146165815f0a0e0e0402883c700ca1d8c0318441044e29e407a80691612025c2f88a9525c20b4419484dd161e417c035852107820862034c0f50c3201441e3806500c6089c034810f00d601f436986d50d1241945878249210a0714755410f9492018a03ec051078e0194031822702be03d497e899905961d8c92b879712ca258c484810f0c7619c4315807d161d043e02883c700ca018c11380f50c3201a40af82e705ca118207ac051078e019403182271ef2057c585810f00d6495c07a86670c6e05a436986fb1ae61d540b7c3a30f3d05a63338dab17c204f643c910b0d1d03d602883c700ca018c585810f00d6495c58382cb0ec62c2407a807b20ca513c348916d12c5043e37c8a2481eb1b4c3738d050d262c3a04bc051078e0194031822707922794925826d073e0e64092914280c701441e3806501ea0c2c04b806316161be4b27807b20ca2f6411e8baf227d018e03183a3012e01441e3806501ea0c2c5878b070596057c30c818f161231c40d182f923a62f02031c09700a20f1c03280f506162c3c58382cb0ec63de40af877512b23694031818f16162c24349863d18e2068c087832505f20f4c5788d210da6226a087c051078e019404b80f502be018c0c78b091616141c16587631ef21dd44ac8da506162c3c4ab89090d2636846da8db9160e31c431e897515ba266408782db05ba04f41ff830707d232b423c8020827b1dd44ae87ff11b603a40b4816d09120fba031c2cb00a20f1c3b180651ef21dd44ae87ff012e03d418580630df253c45db8cf706e22ebc0c3410f859601441e3876300ca3de43ba8957012e057c30c818f1612040e2f88938812f01441e3806501ea0c2c5878add160e266416587631ef2057c28383810ea22a541688d0307760c9ca7f895712b225444ad895d173e221c6d2889511f61ffc0818b0b0a1e04f404d83f5021e16b42d787b307d20fbc3698851106e0a5404b89390af206442418408812f221c19382d10ec6001404b8939206a17c430d81d91a9206ca087c88b021e09c4710816f0a5e14ac156427184e202da087c10f0ae909c6411882507ba238436c852b0ad6176c2238d9081372b7454a832728f2201c04d8815016e444c062413d827a0ffc46d41038346018c9708fb1161103d602883c700ca3de4165876315ba057c283806b24ae33ac4b18c551a062a543ba83a301ea56fc0818a1d04bb1e1c932410382be51940a740f5878e01943b18add1a062a5458387e10ff2382a028c07b02be09440288bad171e388cb0c8129020637f4a6887b518cd01461288271059609743c287b500d603d42d8805081eb0b2c128825d0f0a)) (q (ReplayFast.packedGroup 6 0x216c5ec90651ba22afc34884e907ea106c576833300c658641d18ba120322a940328b3d0da2545478c8b470c7e487c46e894103462e4c607938480cb044c12892ff17b244446e8841b00c65864165876320ca13a480c8aa507462bb428c842d07ea216c55f86a70b5234a426b90a11512073ca66406380160b2c3b181132222216c55f8b591ba2106c576833317b2094497f8519085a0fd4832874b00c61a9c2d48d2909ae428454481cf172e2782031c00b2222044c20d914305961d8c5ac8aed06660fd4348874b0e922cf436880630e621a0c5a3863f243e250c4a08c8d1726181418681a3039e4e12031cbd7222101460058b4c803b0b646ed8d248017002c0338da30016019c6e480c302b20f1c031806516121a4c0498b070016007402888e300d6026c5cc90a3069e08e2031c0c302b2024c03380970016014406b83c700ca266458380f50f8201ac83e82030c76199c53c8b0b04ea0b2c92b86d50472018c4b289630d3224240e9806881eb030c3fc806681af002c6e4806681874b3c049c00b1e7e019e02880670482019418b80f700161f6406b8c5f2461019e005809301ae019ca69810e8127035c0499583259d024e07b83c700ca03d4033c0f701ae002c02880931e2e019c283812b078e3de40328a9514f20ca406181850a6904ae06b80ef0015019e00587c101ae0d7c605842119ce18ec4d98d5d00ce03bc1e3406781ee00743b6806681ef035c6d7800a81df208440940d781de002c91d837701ae0b043af88e301ed035e07785cf001648ec1bb8c2d01ae01440498b0d14921b14a2640f781ae03d6028923081df035c583800b0fb2035c07a8e8701dd03d6120876d062e002c3ec80510e1a026c62e923081df035c028809304822a54169800b003a2c3c7a5822d0fea2c2463181aa81af019412083c72a3a002a04bc00b00a2024c5788065078e09040958afd0596025c035960b01ae2a4c0778af90daa036474f964702bd03be028809301ae2bc40328241078e025c00594d301b1035e0058af100ca37241e34097812e002a061c051078e0194a07409b878e0194a26409794922bea034c5831166315400e805101263f6c60c8575070a346c2d2401d80a2024c3b582ca801703d403480510126007400580d8803b026c0a78675180641c4077400b813603dc07a8051029e007406180690126025c1e387b500161e8c30c89f115cd026e07b8619003a04f404d8393013604f40a880d68137014404982cb0ed6053c283801d01ea030c03483c71ef20194943877b24ee2a5456e895712ba0c9ca7f88870ffe3c3c04d41518f6a3d9a09ec051012603dc30c82cb0ed6053c07a90d5018601ac2d88df112ca05a449c40f78186374c00e80f502da035c0ac813d059603dc3338fbd1c6e088c1e386f902a22b9a07bc16d003a338c16580f70d821ed41e3806502a22b7207bc2cb003a03d4061806900a2055407b41858cce1c220b6c0c32b0648ea0aac7b51e5505460a7850700a2024c1fb876b003a03d406180650b062c3c54a8d7d14f1053e07a845a827b0144049806901ea036200ec12b078e019407a80c300d201440498751152a3de456e8c6905a60b2c4ab887b2b8622043de813d01de296c19e9083003a379209ec7bd02560f1c03280510126420ca0f939f161103d606180f528dd03de07b83c723ca01944768af081df0f1c077806528f903d606b814f027a014404982cb0ed603d40618069078e3de40328b0b15ba266457883ab18d2255c4ac895112b636d46d2888f11f641f404b863b0cee511c0ac930116121fd463a91771d5e1a4c8248f5b0da61b5c68f848702a2176c2d685b30f660fbc35083f510d203e47ba838c82a305b4417414f818601a4028809300d60b2c2d8814f02aa03d40db944900d6030c0288093025605640c28b0b0daa05420c2c0510126030c07a806b02aa06dca24812b0ed20b2c2d8839d12c622cc4b2888711b20dc42bf8557053a15cc97784bf243a21f20aac051012601ac07a80c3059616c40aa8507046a05a63fa855727ea057e2f88af682ab01a4114414f878e3de403290d915b903d6061805101ea04ac0a786d301ee055433780d70cce0dc43fc8b990f6a380c03582cb08ba16c473689631122057c39480b91925057e02880930a0e0b6411d826d2c3e0e220aac6d3025603dc7148635094e119c03d414f829e199c83e80d682a30544587414f829e03d40958b0f28ee030a0a7c0f50186014404980d720fa1fe4ac18b990c761ed4283806b0a6625944b1896711b222cc6d284ab059605442bf814e82a32b745788bc714f1053e2d887690aae15d411a82810b0a2bdc07e85670e8903d6034814f0cde33dc07a911b086256fc034922b01eb053c33786672b7e0f1c03280c300a20b2c2c180f502b22c243498d7681eb053c33780f4829f332c614907d01eb32c4077c3c700ca01a4028809324ee3862061c0c301a6035e03492ce8187030c06b812b00d2297c57080510126560c7b38c0316521ed4593845d00d617c427d8d9b12ca24e416c936d0452141a061c0d700d22b84028809314fa03bc9b68a99074a0cec0a787b501861a440a8954901ea2ca4595896100162c9a0a8c0d7029e1ed40348f76829f01a4077810f80a23612077c069160e035c095837b15c229f415a8a5f134201440498371021e) (ReplayFast.packedGroup 6 0x7cc7ce80cd092512be2e185e689570d5c80e44939c5e34c40ad44898eaa11c223fc55f01ed045646c81150a9511ee04c854a88f30f6c29e91ba88e70cac07b446f86ae403c00f446983e2331217fc3a307761e3409342fb87aa40a4637940905f60bfc1aa826c88cf0544231c5570245117607b808d02a902560878135045a0252147d54f051e2a1213bc7b90bc61eba121ceeb00cf2a7c0498aa100ce2a6c087827716de250c12193bd05963bec22e8a8f21aa398a22ec2430f72266a13bc243153e116c087822d1df62702121c46300ce2a6c54f809315422a9408782cb078e162454a406788ba2a7c1218a8f04ee2a94031810f08b62a8412e8a9d0596019c1168b731286315454a85891e2a35bc120c3a30d2205be03d88032c52388a033c243151e09dc552810f08b62a8454e806704822dcc4a18c55152a10ac165816f1e29090e13b8aa5021e116c548825d05962a542c482431b5909de7708a99153e1ee4b2686af2aee09dc726446388b6090c08744618b1231544598a1488bf2a4c9ae810e88b7116c775445d81262a7a22dc827153d111e7848f14865f2d9c09a832f02a903b61b98477026203b2219c71b09b61c82150d087054257a2218ca91045a39c41a2808d14ad10b6af29372857b191c3e540ad815a0af21f9c76d00c62e221f0c76d00c639621e9c76d00c61dd21e3c76d00c62df21dbc76d00c6340a1d0c017095d02162768084873b1004356430997d60c221cdc32d0eb5075620681d487331d3440543979dce1f921c9c5890a0907fe3b381fe82031f6c080438d8ec628da1bfc05d1c950df619f8b9086f71684ac6437784f64fea1b8d54b02250d86031920c86bf4ebc06b4359802a11ba0ccc4df0331007e1ab801e81bf580c06f434f82c23eaa1a3c76714690cee00b873a86531924ad4401980321c92193c0170e1d0c5e19385dc8617005c1f042679f822722053c267014d0c1e9c3812c85cf57b408942e5aa720542166d54502a10b069958122855b491c06b429fa652044a14ed31f11050a6e9218050852b4cb44414293a40a220213ad01700a109c6947888084bb2db4087403d807a055212cc6f1135509564e0833f1e59090e1168e7115220d2c0468a5084832a7c548834b14a208b419284f7086634ba11ecaa5024e0cfc57642398c8a189a11ac7690f35002e005881c845b002c5b042298016140a097c00b025d088e005851a8433002c12c403f801600fa104c00b1d8d081e00593028407002caf842018016551a0fec00b0b21079e005957c83a7002caba41c5801655320dbc00b2a1d06d600593508357002c9d1419d80164f120cbc00b25bd064e0059308831f002c8fa4187801648420c2c00b250105b6005921482d3002c8a3415f80163fe20adc00b06fd056600587de82ab002c543415180162cba0a7c00b1369050e0058aea827b002c1be413580162af2096c00b16a504ae00587dc824f002c5ac412580161f8a091c00b15fd044e0058b10821f002c55140f7801629a207ac00b0cfd03960058b4481af002c59d40c980161a02063c00b16bd030e0dc926c8137033c6214097a056484a049c06b16ee002c0358f2e80f3002c5de8abd13fa2baa035c7c31bf101a60058f2e804f024c01395e12acd009e028842b004e01a4100908900d60d5c063406b801610ac013806904024224035839b08c601e44d7406b8856009c034820100d601e40ce8157205e47a402e8125227a488c46180570dea47940288dc515062cdc7d28a9e80f301e46528097205d01e621590630a9e559c8b38355040233f4035819d048a04b409a80cf001601e204bc00b0856418c1b0854f2ace459c1008cfd00d606740ab8123025201e68f486f506c61f8a034cecf00f2194a013c42b0646025c005842b063a0c9419181cf00ae0b2c03481fd033e079c1d08cbf02b6038c8b386d3169a3714a99902b1286252462a8bb90c4e2d1c0138b2880d310ac8d74057885601a419180571c6201ea02bc42b00d20c8c02b819f05360e5c767409783d201ea02bc05708560e840f39185197d015e21583a1024e01a419186bd0126578402b8142812701a4a98807a80d301a403d40799d9e095402d902e80d310ac035824b00d101ae8e281e680d3002c2158201211201a41ab859080d301ac2e393b722ce091421582012112090c06480e500d20032035c0cd259d01a61b1813522c204146524063853e4444031811309ee10bc04b911100c613dc0ab807b0016444403186ff02260b2c3b186f909ee10bc0348b3d0b52407c49d8e2307462d1c5ac86e91a52191430b81a3033606f4191952480d301e400582cb0ec6444403186f9168e2d6408984f7085e026c035806902ae024a035c00b05961d8c88880630df22d1c5ac86e91a5219142fe86d3093601aa04dd1110226018c27b842f0f3d024e0498abf06660cb457683c9154901e603c911100c613dc04d815b0aa9026e089911100c613dc2178097a59201ea03cc1132222018c27b91c504a201e2034c2cb0ec64444031811309ee10bc1928069120a2afa034c00b00d22d62049c00b0da62d6418e8323064a46e2035cc1d16c501a6199832d15da31145524033806646b2033c42b272a019a031c06300f5019e00587ad0d721eca032c00b13661ae48d8406380160b2c3b18b59022644443a5874904a2))))) (q (q (q (ReplayFast.packedGroup 6 0x8a4102822d08820894294852d054e0ab40db86930ee2528c4ab8959081a103c6da8da500e20f7438d8875056e011c0e987e8854f013c11482a70c76114c03d42a78a0a04b414982cb0a5a14a409380630a06043c168814f04520afc3cb820312c601441e083c311660a9c0268d1b119632ba15fc505025a0a4c165852d0a52140c087812700c6053c11485bb00160a9c15f84b1122a2ee462a89671fb22ed411b85710f310afe18281df294620041f7869b07860d32112c5050a06043c0938293025e08b40868063024604b40278229064a0894323820100160a9e0728127222a220c14fc07b037607ac9c2427b800a03fa112c183029e081422082cb04f608944b1896718aa36947f38774844b08dc3cb85bb0b72089213dc051222a220c4018754844b110c34d869900e20fbc43a834d056e0f0c342872082cb01bc2de410d85261414281810f009e04bc1168229064a05440868565025a048c0a88531024e018c0a7853502c905c636e846482cb05942ed8c9d11ee23d436e86db18aa30847ec8dbd1c7e1cb20b2c3e10b3235b2086c151024e018c0b283c307c204640868951112a175c10186d310561a1c25f8577059505960a88127025a053c069844102ca174c2db85b502e21b7420694a30d321a6c3f7416582560544091812d02ca049c03180d308821764028827b01ca08943ba820312a21b7436d8c211c7e05c2112c3a3076211c423b88830eaa129c4a2822516e909ee03186d504061e5c1d1896708ee36941538d90828b1f4c9ad878f058a3342041c14507de1f9c07e84cd1271013e282804e80ff180c30585f504ca0c9a027c04f02a201ae2838122809f04bc192822d045201fc156804f0a06043c168829f059259647e087db0a9e177c0c1812304f6018c34882870e6e17bc36783cb02c21ccc035843f010603942f8864114610a7e03f81d284f70b2461887d1059d099e0498050825f140c87d8473021d013e005807f0a0a074c03f850502460ab409787490be2039402783e302a1013e133829300fe141408782ad0a0608a411683250082013a12bcc5500bf4404165404180822512027c05f024e060c1008123025a0cb402793e51ace003437e8542825f01fc10085050246140c08782d1055a1a44114822d07c6054402f80631461017e0c1812f02f9013e348825700be0b1413d846d0a461d5444180010762499c8d38ebd12c652bc4ab804f18f20514439856f047d04be35b812e809f013c0318236809f067434886dd046e259c6d28d210e36054415387d326b6013c028426780fe1414091822d053e099c3e2805084cf1b1c413855702a105f60c1817d0d8d06763b382ca82fb1f4c2a786cb09de1372097ccd10fa613741bf84ef00c101fe14f82c10a42140c087832b01ee08b403f817d0a5d01fe273819d00fe04ac0938063021e04bc348822d064a099c4b18c5500021dcc44183a30911099e273819d00fe04ac0a8812700c604b41498503021e0b44097822d064a38fc15f847104ce101c1e6888284cf099c0a842bf8d220fd43aa879b0f3231e444180510b621b741c583ef076241d48d38ebd1c2a20ec43489571eea042c43d8f0705e5099e2b2879a80ff139c093819d00c604b41498503021e0cac07b812f0d2208a41168325030601fc00682bf09d2258c288846d07ea099a288c325045a1a4408784e700c606740938503065603dc0c1812f00fe003411482bf09d2258c09682930a22220c20382668a2308b41e6c3cd0a5d13a662a80010ee6220c1d1841708d9099e3cc86d30daa099a03fc52f045a0c94281810f065603dc097807f1f02458c0e442678a3e03920cec22d025e0674281810f065603dc114832500d2060c3e3847504ce0afc00685c7285d0cb62778540825f1a442818229045a148427482cb08be0cb4168832b01ee04bc03181270a5617140c187c70a9e0a7c2c4856b0f620fd420d888307621de44a8888f071208ec87a85370a221a3c366456b8b8a1bfc28b94670bd5153e162827b26b514ae281845f065a01a21f1c557022504be63083e3025d13a627481230a0613a4087832b0a4204b429582930d2208b40058e150d5e018c093854f0acb16c4165454f8a62042c27c84410a9e1b7429a8dbd12a2256c61088fb1c7e05c42ed454f9ae214d62c9811289d313a4295c5050a550b062ae82c08a5714ac297ce15001514ae0a8822d0a4204b4348805d00b614ac15389550d9a08b4114815112aa049c0318503021e0cac07b8183052616fc29780e50daa14d41fa84070eba220a29ac7992946259c2be8da50bce149c38f452f8cd2129c5ba452b8a06043c19580f7045208b429587d3059f0f8c167452b80ba016c290812d0d22018c3668127064a08b4281805d021e0cac07b81830526148c11485bf0a561bec28f452b8306039409186470daa1e649c494a28a470fd4203846d0796220a290c6a70015147e02090a6896312c4315436b8b6e16d43c987950e42098c803836b0159146e049800a8a0f155c14f45058582157414f408380fe020ca6b4503858204d42ae8aae89eb0b248dd853d0bd203b460d85aa89db08b41d7800a89d3158c16044e78d5e002a26ec7d319a217ba26dc6490c8a055226bc2e3068600f225ecb4b031a2b42249c063024e2d1c5aa823d18f9092e95a9487063907ce03d824b2506) (q (ReplayFast.packedGroup 6 0x55416581fd008205fc046832d026a002c2f38b790b5a3e042fa85f31ac609f417d844510ee02ac04a410781be09d40fe8109022e38d41f385a1026e041c22b8436826f16fc37d84c90a6e149208bc78d19a2168403d925b048e0912084c6b7171e33441f380b902fe04dc5b58cf701d6055c0844107822e1bf47c0800d02f2032c0838162822f1d5c2a18179095d037e13a802101ae044c0e28201025a2204091814303e6043c0ad8135001607f42af811701be055403d82b5035a094466a83a3084d037e16587670a261b4c03d879904a2037c0f5896503420e8c0d18f7e822f0b441658767025a173c3488b8f02fe0bb40aa82b51df207546da811685db1adc6688041065a1fec2f3415b865e0bb40ad8512865f06d437d84a70c610bee3b38c21172631e479e83470cf641ba0f9c3d503e6240c03d825124c10bb65d6879e804300849bb42bd89ca1a1c93a92bd203e00bc7c08fa6855b549c03d424b866630d20f9c3d50f6d00867fb802107f607cc99641ed86aa07b20f9c27504961abc01083f5055a200c03d81f3001a37443eb815b24d10ab6200956c849700841fd8fe904ea0ab414a82010802100c20283f5049607f42ae8af706962ab44a4808d019a57a46328a771ce20c8c54982b5035a3c0a125caaf079a250c4a489410f1632346478bb9184233440f28a950526092c0ad964e84972c241be8af11332080458587f5182a357c15e831f07de0f74176834d10c20ee4672415b8dfa1bec125800d1b7e056c0678d08855b00841fd829504ea00841fa86d32c9d07961ea82fb188e4e3a010cfe904ea008435781e5006e259463f81fd065e15741a582ad00f50d2e3a9921f06920112197caf10cba1d4c90f834907962aba0f2c6af0da61a1c34484e51c1a3c4a0cec55d15f10086010819d202200840ce81e51282308401b428b91461c820cec201006e259463f921f079a2aba01bc19d0f3100867f48275006e40440f2894118420d94010422f8ed212820f2c2010aba487c65181fd008b29dc0468aac80431b7436d86d50da60804010804503ca0d242ae822f011a29da0f2c30307d221644028b6f0aba25244a08ac518ca1da473f81e503fa158404680131a7629da022c55d05162be2010c6db0dba0fa442c86d50da60084022833325b501165b7855d128625045628af9155a2e4c3b482d9008900860108325065e002c1ea95fe80431b6c36e83e910b21b54369820116de250c4a0894b191a2e4c3ff855d132a2be455695d719a20b2c3b380450e9a00842459056806f08045788b0906fe2abc1e68943129225044a58c8d1b4a231461087ff071a2b1c1b2803706920d2c1f040378dba1b6c36a817107d2201445f83a70a5a1a5418f848d1b7617cc2528036874f26641d390a5025e0f8653c808d14b50f365848ca303fa0f2e0468a78871b1b4c36a8b0b155e0a2e14581fc86ff2bc41008333243e250c4a0894b18422e4c3ff837f158e1da416c903d0ad221521bfc6d5161632345848af10dba1b6c36982012bae0d9466883e910b20b2c3b3804513321d34010848720ad01161868937008a587410280c886cb0d1c16542a58cd2554401882a508d10c6e03d803103ee0c6c6f740df8f1a33442d180de86370c6c066815a867f58a43818e78865714648d642fd85aa212a0c8c76b01f64f0a004c19105fa002421c82b512421b6438d84330d490c7e34a8d16855b18ec229828e852f10c41a5938285270cfc2184245ab0a132a0b3c19f0bfd04be224844b02ce04ba06fc24529b6037c082415d83720572117ca5906962b6a0f4caef06922a2a0aec1e920c60c7c117815d052e10ea148c32f16d2050a0b5c5f10dae305a097c16b0d4104063b385b1184501f61fe86c280d71624869404f97c61a1a005c06b0a3608a4116806b0592140c282804f025e0c94005808900c6049c19580e500fa1b8c2ef8101055a0a448ef853d0a760f2c2f8810f07ea0b448fc810f11064c9c11d84cb0d150a462ef86ed0dd63e642e183eb0aa904062ef87db06560b243398601288604047cc8f81247901f62828325045a08a4097804f00d6002c19580e501120a4c09182c9021e140c0a883cd06fe18ec33982ad00fa0b2a081c40d0dc2077c1b2407d80c617c409382d1029e01f47848bb480fb16c42f883e100fa040c4ab8965071a38fc148845482070b4408143e1a6d62dec7ad437f85920dfc3a043cd8112054409386d30dda1bac182817711061d5423683a30596160c2d8820286ff022409382c9021e16541bf805d0a720f3444183050da635e21e6c2c90eaa35e4376872f27310dfe2ca853f0e5e1a1a195c2c90cda0cac75f95fd1d3617b2195c66d0592060c37187db0bbe43e408086f11f32170c27a4305800243ba179cd1b1d6501ae282810d00d613b40a842cf849e1c0434442c1abc258847e341b7a03e01ea086c10d0a0a08b40db806b8a0a01aa15fc1dd057e17dc20442bf83ba189c31281df04bd0ade2628408836f0544413800a821b14140938063025a140c08782d1029e013c1148293021a173c0db86d310561b5436e86db01ca0adc15686930a26220c20380010762499c8d38963295e020c4ab42b78cd21a1c2728610854f162416541b7836e141409382cb0b12044a112c2370f2e138c3cc41b7852614140938063024604b4281810f029e) (ReplayFast.packedGroup 6 0x421a016c07b005a026cb00416b94b60d1454a41458ab2089a060c55d044d00ae0158b76814b1334301402b803a0ebc5a8816b0056007404ec18700da07f201ed325007900ae00e83af013a031c6e2921b014a00ac005875312922ee4999402b814a00743e9802b2491029604e8dc5018e0074052800b0ea6250c92480c1079e08bc86a8936814b00743e98367031633441bb8bee813b00741d7809d19c602945a5800b0ea625045c98c211286323c165876718a22c344d68b37153e2ae4541854505a230ac0ea81ad126e0fa47888194814b00743e981fd00570da40c1802a813b00741d78b4b014a002c0a2822f15a22c342b0855d15ee2dbc4a1894118422e4c73f809d1571051600e83cf044e158453280c1803a05f40a240a59896007204fc2d901fa0304052809e838b2aec5508b4305a239da0d0c3af003906562f9840883170f7c00e416b92aa00720a9c439105a0fbc0628386803b00740a9806882bf172cb10855482b7024c5864153803a2dda084cd1b0c3e24da00ec15b003a1ee408485c122ae373485b835100f6054c1bd93a10bd2132c6688fc124b50426084801d0f72057c2e09157127a3894866923c82bf00743dc8fa122ae37340af911f2c5201ec28b958b07ae56ac0bf8cd11f820414a6d4109803a1ee413b816b127a1e9c084416b8f720cfc13b415fa7722eda0adc01d0f72468c0fe4109869e10d204bc3550eed008645384e505590076010801d00d100b603d81f71a5618d42a8915d019100865bb801d8042007404b81431102044c084818b0d7e035c087819501ca17c40ad8883045e0b4c1d2802d0e9e055461b808d102203da084c051012f4ddc010827503161afc00e815f0ac207140ad809715c62b945618a910862295c2f8863f05a6023453a81ad085a152204bc021003a09d40af855d038a15840c586bf0342025c0b5820505261d4c084808d0c7e29820d0c021003a09d40af855d038a056c165822f03161afc3868943129225044a58c8f11222ee461087ff068e077c79b85fb07de21a4549829303420fec0f241a1991e301c646822f0ac22b3431f85f1025e24dc0d68d970e4d05ae0b581a083cb0b4c1d2820f1a15077e94a8acf153a169c3cc828526dd0716010819504e9057e0c586bf152a0a4c584815f16161fd431f875312863e847448ac682bf062c58486bf152a2b740af95f30b022b1a0dfc349090106863a982931525061e04681fc806b00d47eb401d804206844408197037e062c09a86bf021e0b4400581130286035c0ca80e50be23e84441822f074a0b2c49c874f19da00740fc889d112630dc0ef81870712370407e80c51eea21b441841bf80a206860109017031606849bb418b8d7e1aa43e78fa117fe062c6f189e883433fdc01081a105961d9c35f800b0e1a3e8470190d5037e06ec55a93b3156d06fe005894106e21d4c2ae951b15f106ee3b38c211726059c6f99293061a188c310861d061106860109017032b1aa4373868903171f3c510838f2741059e6108b93068e059a0c4cb090cae2bc20b5d0ff1535059e7e685a682bf1b9c35487cf136e537c668878f228214f4afa866d05e1056e7d0802082af050c09bc33d02be1172097ca73011a295208bc297011a39c2084ca63011a2a0206fc44f1ab6112a030c4330515008613a802102862204096811300c21abc06f80e50daa04241178747110603d41fd8d9b12ca258c43d8891022e043c16983a510220e2407b823b011a1a3409a84e50a3a359208bc0df004204b444080e50daa050c08488831b36258c448896511b20fec03082750e8e03d4117811303823c4c24284e5022e3e5c2be8cd10a9606fc0fe41178d5e1a3411d888307460f941c48253043207bc0f6410984ea018406f86af057a1abc789861101ea041e0dd807a81bf09d40308021025a22040a180df0e8e19a40aa82b502da1d1c3348155045e1abc08384e5022e49d434386fb001a1a3411d86d311060fec1d183e5139a094c09a809b064a355422441078d5e0ab206fc88103e6041c27280de820f1abc0db40df8d5e3c4c6cc88fd1386561406f85a10995037e3578f131b32270cac2810f0286055415a81a305fe335403d8135262e0c6a030c021022604b44408123028609d410081c501ae01841fa8197080a0fec20188830f16334416581e50ece043c0ad80e50daa037c34881fd019a0c8c0b3807a81bf17c463d8b79093e127416a82d7007d018601080d702260714100812d1102048c0a1814f00c2039406f810f059617c436a87670f3225944b3896b1b6a236448489391b4a1ffc5f38d5f05ae0ba40d681950a95037e01080d700c203942f8812d11021b5408981c50402048c0a1814f04ea037c11788830f3225944b58db512121ffc6dc8be7063e357c4a7816b0d2e068c0c581cf093a24e410c82e1210e322c20480f7064a0dbc1d4812e81bf0f5406f8cc919a2092421340df8daa1a446dc82cb120e1d9c6194061804204b4440814304ea186406f8883020e043c1d28109059605b410281fd0082023409a800b00f606240f582fb10ee35940d181a1048e33443c683a505a608bc6f185411b3e08ec137838900c2224c448817f110e258c2f3854d1419042601080df1106050c083810f074a0b4c440822f0c32035c0898201025a048c0a782750d221adc5c78f3b19a2))) (q (q (ReplayFast.packedGroup 6 0x254086814d00be1f1c07d414d801604340ab810e80bf0b2c00e810d01ae043c0898023025a220402f895711b236d409386930b12048c0e98f2505d6152a02fc01d00bd03ee1118050812b008c100801d0056043409380d7021e008c0968693022603ec16585890ee2255c0f58951112a25646d2888710f623646da8619029e21cc0a6885700a220640a1819311e2154c09a809505a23fb405980ab00d6078c2b385f3186a3b0c189840900fa20e426040fb8046080400e810d1102035c0938023025a1a4c089810f029e05ac455892b12c603ec0a1819307e64f444ab81a7035e36d446c814d00563cf40ad81c4829b05342ce80b303da152c16b848b0871056e0158bfc81f70074015816b12c624ac442810d1102035c0938023025a1a4c089810f029e07bc4ab8db511b207ac07d813505a240f411b81ed038a05361a683970b361244055854a81f7043406b8113004604b40b581ef12a2223c4ab888105960074015814d024e043c34981eb10f636d443980fa829b00740938693021e0f0c059959903ce25fc0aa40fb803a00ac22089631256173c0938693021e06b40aa897f1106079c1d89013014202c405580f7072e459442281c5017e056c104840b01f605320d6c1ad1df23c4400c41ef803a220402fc1270d26017a0f5c3c1035e2fe20e2c02b07de05c444b8eae82d70074086888101ae049c011812d0d26095c089410980560422086cb77003a00ac011810d152a2c245898b0f18ae1a4c56e816b0fea51347d28a79044e2b1c000894316de0044005416b821a2c2454a8023161e0b9c0e2800b03d605aa0e2c01d00562c4c54a8c5715ba1a4c4cc85cf078e2dbc4a189491282323462a88b30002319461085d10ee62b1c58683c3044e206453c92e1162a40ec7d2828308fa0d34189874d0be6159c62883ef07da0cc426380990b7615ea086c01d004604340e28b3d153647bc14981ee83c317e46d481e083df2ce4a88801d00562cf41538c58838b008c0868d1d03be00ac2ae8fe918ae2b6a08bc1170015043600e802b0046043416587c7038a2cf421180c7041e002c77b81ef1b8a4794035420f803a00ac59e82cb0b1235bc41380d4838b007408687c708be008c10781c5064a002c26b83451dee009c2108a6503060d748db8471058a171c66183f107b21c1a0e2c023041e031c08687c7043a00ac1658589078e158453387531286468c0e2421d904e0652107c42302190186015806f200e01820bac02b0e090436086901082b700ac0ba410d803a3474011815b021a061c26b415b804608043a9894318aa077c7f4855d0d26017c581402382b6008c034415b96ee008e0ad810f0046002c0fe815702633fec0468cf680c7007401581271ee61822011c01d0056056c06b806301ca17c4089810f024e053c09181d303fa1904098814300460b4409a808d059605542c487a8826300ac07281fd0be2043c3ed8213041e05542ef821d07ea24dc442822b026202f2115d1650fd602fc187813484270b4c168888300aa04d2011c01d0056043c09381430326008c63182ee804700ac2a38022841f00ac39c41f98b36349a0f6c02b0786167405983ac833b00ac370936882b7018c0ce8b090fea056c5858a9503fa07b400e802b162618fc4cc8753128625244a08c5500022ee46108b930ba22b1c62481f90f4230ac557805506ca2b720fcc02b176a0b2a0adc15b162907ce01583c318b2047410941ef803a117ca6582d3004e2b320cec19d0343024c13a419da022018c68e953703be06740d0875303fa07b600581eb811a135a0d0c943129225040008bb918422e4c0fe855d052a2c0c0158c5500ee1744a9b8c8d19c217c462487a118562ab404680550596135c0d08ada83bf00749ce41cd803a4d020d0c02b0b121d4c40d89431292250434f8c5517723084624834701221e82031c06304ce018c089810f01ae07f40e981df001607b406b81df026a05540d080d7039a01420d0c01d026a2204093814f0341073600e812305a205540d681eb0cb633dc09387db03060a9c00e85f30bea049c16881cd035a07bc77c8907121e24445c987fd186e152c5ed89dd01420e8c44180eb25ca02fc0659035001a073c4a241ef80561a741ac822a83db079402841eb805620f477441df803a00ac0918127029e02340aa8cf70596196c7fd85890f52050a0e6c1ad0d3e0f046e141a1832e1e740a14063839a007401581fd03d6266454a8b09162a2c4c0318af10cae1d4c4a189491282323462a8c8f000231946108b930ba22c3456381e5034229e49708cf7155e077c81d8ccd212623744af8c2b01422b741d1831307ba1f6c0c184f901d64b948b441eb803a09d468e80630aba07945808af7132a29dc0158659035a09e44a18c8d18aa323c2a285d100ee40ec7888313003222e20f2c6e70cda010a0efc02b073620fc53840638526002c03184d6839b1f0c3778dcc83431b9caf994df00f607340fb9384832b00745a740638fb60b241ad80d104b100ae031801d803a00ac1d7827481df1d54006817b08e102265bb806880572ddc00e829b011200aa068c17b083e11d2015c0690056007406880110329034600e802b0f7603bc0ca81a111be17046e6842519e61554858958b030603420cac02b24861f1400e40ef805603bc00e418b86d2385a0bec2a110d6) (ReplayFast.packedGroup 6 0xa640118665008e1aec24b8ed2808f008c3328741238e3652022c08900460114023810f110203b40a180510d4e03940a78127073a04d4040931110060032094cca1055d03b60448047008a008c0fe80510d4e4c44151841901d9017e06784290639011e02f82cb008e2d241298aa715de0eec581864b074e037e2c48b14808f4d7c02f82cb01be011c12c8ae515f22a041dd8663074e1624585404781be017c165808903be07f42e780d3008e1624ab583bb074e157441a40dfa5d6017c1658089025209f40d6864b0ea6250c4a0894b191e30843ff83df068e07fc421887102ce09f410285cf0e1a034c04683cf050609bc06f82d11e1605ca094c1fd011a04a42ae899515b60e74556412995e204a4325846a808f2b744cc8a79077619340df83a7128625044a5858d191e30843ff83df068e011c0f3412995ba26643f68aae80bf0114044805f083207f4076c5c302f61f6c06591bb0bd2058c29e81290869017e0ef80450112008c0fe87db03060a8c16192e526e20e8c65a82870c7615f41d3404585960224386805f008a049c0a7810f1102039444182d300020ec444288ab12c603b40a18d9b07f61734370844901d207fc43882b9010206aa076c0451106043c02f808902f61f6c0938001110a0b4c07288810b8607f48dd80cb08e617a429e82c901da10d2040c0810b86033c91e4045a6ee4d7c14a804503bd059e2b4827680bf02242e78167021e2204072888300be112c089405f8046022408781270002221416980e5110207f4239867300bd11ce0aa8cf71d523fec09a405f80be0142233c9690441059e16580230bfa1c342338167130a2a9c13c8a9d151e2a4c548864b07f61d4c6d6894312960ddc2c6836198aa1ffc4208a1082cf059c5a4825315b22c0c000864b0429059e23382cb02ce0ac412c827d043a0d6c0d682d30c961d4c4a18941112230841b081910bf631cc07e846982120fa20b3c295008b07f4975800112861d4c325864d02ce0112233d35f03be022401182950002250c3a9863b00be405a068c7db0ce60b24068805e8897049c000896311560ec4169814f028607b432783fb1b36056c22582eb0dc22032232cac3159e06fc53941df83be09ba230c64d0c9629da02fc6a700bd11761378001158d105620a832085cb00044a1875305ca158c5818af902ce2ab2229c72f0bcd111e2dd823482cf000444283050c3a425a015c02b02cd0bce01582f2844b00ac11241038056040a11bc02b046d01ae015806a803b007424940838056020a15bc02b056d11160158bb4888700ac22344378056118221ac01d0b5508f600e823c804f00740134057803a015a032c01d00c910c6015885483ab00ac0ea442d80563102212c01d0da1085e00e8216884300ac38b44058056219a1fec02b102d0fce0158e7e87e300ac6b740ad805602b21f6c02b18490fae0158fcc87cf00ac61543e58056236a1f1c02b18910f860158d7487bf00ac79b43d9803a391a1ebc02b173d0f560158f3c879f007474e43cd8056346a103c01d040d0ee60158e688407007410143af803a3aea1d6c02b0a110e9e0158c5887370074ad9430980560c221cbc01d2b750e460158df2871f00ac812438d80560eb21b0c01d06c10e2601594fe870f00ac6b0437f803a51321bec02b08850dee01593aa86f300749d8437780561df203bc02b00ed063e00e818e86cb00ac611435d803a49421adc01d24990d4600e9174869700ac2d3433f8056472219ec02b20710cc60158fee865f00ac7ff409180560242196c02b20910c7e0158992861f00ac4bc42ff805640f217dc02b1fb10bd6015900485e300ac60442ed80562e1a175c02b18f10ba6015893885cf00ac49b42d7805638fa162c02b19d50af60158896856300744dc42af80561e5a0acc01d02b10ab60158574853700ac2b94297805615e2145c02b0f3504ae00e812a8507007455f4127803a049a13ec01d15d909e600e8aa4824b00740924277803a29aa137c01d1625099600e8b5484b300745a34257803a2cc2129c01d16b909260158390848f00ac1c44245803a2cf2117c02b0ee108ae0158772844700ac3bc4221803a2a2210ec01d15ad086e34f8712841f158c009419d83060dcc2ef821b21e6171c29d90f480b300ac31f8753128230844a48bb9033a250c99f85f1191a3154104894b0ffe083c02c84050efa0de406f420f805618fc2f88c49033a05d403883bf10ea418462c420980561a7c3b982650c0907be015863f0ea6250461089491772250c0f783b51d9907be0158c5526ce18fc2f88c49267e1e8424c898e83d754dc3a9405f8fb61bb439e873f0a76017a0f3c02b0ea6250461081ff06260efc76641e3828e104a0d7c02b143106b600e8b00835300748f941a780561a642c68d6e82d72b8455984010b3d0526610802b080233ac3cc8c79029211320a6c4010ec1043656d87ed155902de336869101aa1b9c87c4047808e06a415789c505ea114416b81731ef602da07dc7db0bc23e0204ac02b078e1a4c5b7894318aa1dcc08f8941184219446288075129a163404a863906263cf41a383dc812b2dbc4a48c651b4a250c646865104ca0ac43058723044212e46a7405f85860032011c023021a04b402f80c7003a00ac09381130596162406b80e50be2074c824405f821a044c23380230402)) (q (ReplayFast.packedGroup 6 0x135c06c800b064a00e202bc263015a1c8201cc6d5025e00044b18bd507ea35ea00bc0d90026173c220804502f2015c4c2806704ba2a7455387531e8a0fb44a1894912820d9462a88b31b4a2ee4610814b0596069c6288017151a1bdc1f788c900c200e41a687f70b1e17dc1d384c702220a5a01cc7531282308437b83dd11a221c41f788c907d225245dc81a71b4a250c459819b015a163c39083a70072044415f8297000e131a030c69b0e360984115401780aa1efa00ac015002e33344c4405780260364165806100ae2adc0bc80ed1692545c1688753034e31440f98943128231546108b9305f62fa41f38eda80c3004c0bc80ed0596015c1c080d90b9e11043228b73034e250c4a4894118aa36946328bb917260bec222806102ca2a2cacd89bd158207641a682d1061a228445e814708260a240378e3b041a18ac095880882cb2dcc4a18c55088a0bec4a08c21191e19140d386d518a20abc2dd816505a21bdc602845482cb2dcc4a08c2112922ee46328da5131229c41a680c191420692030c0ed26ee08145b9894318aa111417d8941184225246d28645034e0e042e784410daa0fb462882af0b7605944c487ab018201820b2cb731286315417d8941184225246d28c8f02c9028e1f686450daa0d940a58b731286315417d8941184225245dc8da5191e0e3c03b80a305a2103460285e5033607641d6416585a230140cd40a3931205ec0b2405782f201549c8817900aa004c011805706060e042fe80d90b9e11043228b731286315417d8415059611140d3937b16e625046108949177231946d28943191e191436a83ed0bf60d942dd87ab03b60a3411c874d0bee3014189889f034a028c527417b85f60e3c03b834c82cb052c45088ef02ca10420bcc17901b2004c0338aa7008a09743a98985151e01d4165417981b2004c0bc81a1128625244a08c55191e00046d28c65177230845c982fb180e2b3c5398645059611140d3834d02f643545548ad103b22234413903515b2051c2fd81d507dd05ee32281a7069a22842e78441008a0c0c0bd81a58c8a1b541f683650b7610440d781d700c20834259862a834327845b98a8082f303640098205059605e40d090d5088201143228b73034e07cc4a189491282315464780011b4a308417d8c071552066c56c88270979066e32286d517d2066a0bcc0d9002605e40d0cacf0002250c0c6d5170ea505e60228b73128600040bc817b95b208cc25e417987da05161fa832080af08cc02b40ed8f8e106c72f40d9808a3fa2068c1951c5616a416040a386ea0dbc42981b3211a1022009d2cf035203440698045088203b411480d90f220b2c22d801313422ca459682cd156629f4892862f034e20a4168888d0146250c4a4894103e60f346d28c6517722e4c1ba804d0622229446081470512104c315806f1c760834251812b89661c82009c44101a6034407680d908b60b2c11485830256004c540865f01460fc41d38acf0d220e8c0b78b408027011406880ed045218bc4a08b93129231944a18c8f0882034c06c845b0596160c09584db074e0ec41e183f10d36069c3c88563155a0b44602837506de2294402801314ee0764446820d03c60c42095c04527190366114804501b237b40958a99134213ec5948b2d059a2acc53e912506ca18bc1f682d11052052c4a48941081a07cc5dc8c210c560eb426981a70bc904ae114804502563d1412e8a9d15420d948ea83ed129205144a0412b845204ac0bc8ab715020b444f0865f03aa07cc4a0882918420b5c1988edb0d32165c1f841798452011426d862f0daa0fb44a4894106ca05166d28bb9184216d42db86d50ac617540d7836b07d21eac0ec88bf101104ae114804516862aec542862f0c9a0b440ec888d12922504414840f081a31945dc8c21075a0fa415d8805041e087a076c0d1008a04ac22d805501da2b2c16680a314f903b6068812b008a116c165858309ae03b2095c0d101b204ac26b934e825701540228ded01a24a5c9fe83ed07ea3b2a068c1a901a2116c046800b00460114095814516522cb41668ab305a207cc16581a713422dcc4a18c5505f6013445d836f11ae17f4113855d0b120bcc0558108828b0514095c0d108b60234005804502562ca4565818d165904ae00582cb0b06116c02280ed8ac6547c25d8ac481a302340058205008a11046f680d107b2095c12c82650c8a0fb4076875281a302346f6800b01a205e454c40d1888202340688045025637b40058373040a05ec4d084fb16522cb41668ab307da1d4c168840d07ea250c4a4894103e631546d28c2105f6066c26781a50865066e1a686b3044a1c820bdc08d1bda002c0bcc205088201142b1951f15f22bf43a986d507da03b64a4894106ca369461085d506d503460228ded001603b4068835d02cf09641f6826481db002c0228a9d151a2a84547840707d903460228ded01a213ec565830515650346005856305ca2b12022c04500160224076810f02ae043c022800b064a04c407b834102aa008c068805082c7002c09887be82670ed42c792a481db0114044811701d70274005404798aa3c5402340458342011205ec583160d011e22e8a94808b008c0228089008e07f42e1866502f2032c03d91ab17ba33dc0cd80eb220602f409984530bd1011e011866518ee1bc40068cff1ede) (ReplayFast.packedGroup 6 0x4e0228005025a1b540a183d50606049c0c9810f029e021c16585890bf60fbc1f48013069a3c2c059874d05fa4ea42a5401387d222fc34c80bb063e1e9440440078226049c0028143021e11641654003808a0014001822d004617f40038253154e2d245ab89bd15de2b04322913307760b444a189491282252c26c83a711ba07cc62a8da517722e4c3ff82fb05da143c34c801d06de0d340ee885107de06cc0ec84fd1b51001e0028003045a001c2e7802500aa004c0378013000600141168055004a008c2fe80070b9e015c4d48b0b156e4b2c16880778fda003c2b0887b110e02ac0a68d13029222a202bc3bb000a08b436a86452266021c1f6805706ca0e9c4a189490802100c2cd859d18aa323c6d28bb913120dbc1a684d305da214427186251b52029c5ed406f800a08b40228ae515563c8c56e8645060a01bc05140578776001411686452266021c1f683a7128625244a0894b080231545dc8c210ffe262402b869905d9004e0018005045a015401280451362004c63f806daa3e1d4a001c045000a000c1298271154e2d245ab8aef0c8a0eec1d38067854e2c5200ed519027e04641a64003808a0014001825907b209bc00e8005047a011413283ed04fa09e48998949177216b41fa86450ac209dc066832319ba1552001c005022e0c0c0018045000a261412e8a9d15222a847a28a950ea6021c1f68403128625244a08c551b4a2ee4610838f012217241b782bd07c60eb442c81e08007001c00280d900ce06844a189491282252c63f8c551b4a30843ff82fb000626a45728b0b1502167c1dd815b071e05ec15a865f0b9205c415e87208007250c62a82fb12961ffc4a08c2112922ee46d28c8f0606173c36a864507da000c1dd83b705da222427080570b92024415e83e31b5201b2001c045000a250c62a82fb128230844a48bb918ca369400183030b9e264453a8add00ee05ec06082ca80cf03640c680d9000e019c046939080cf250c62a82fb12961ffc4a08c2112922ee464782050606173c32283ed011a019c1dd83b705da222427080570b9202441f1806d86162f6a033c0052395015e1dd815b07aa1b5432281e700ae11f415a849480af079c23e81f30e9a0b5411c83e310c100561ce8134800f01146f68007025a039436a8151024e00140c981130b26159410140079bda001412a8007002a01560028045079e059a00acded000a09540038015004b00140228a9d119a0fb45504015800a001c0228ded04aa547c3a98943191e31fc00a816b0ac60432009c005008a4b342cf8ae8800f4b3c0468ded0352001412a8045000e097454c8f450049001e0228e4f0462001412a80450ea6250c4a48c7f18aa369419f801305f61a6400389a115c213ec5838da906ca13fc30740078ea6250c62a8007004b04041654007800a01140038f22802700140228b2d15d225ec587400792f63e32002c06d01d600140368013104e0142002c01300ae0094165802300aa01b4022812d021e00140898051024e220409181550cc2162405d83810bfa053c033813505a207540f680070b7216ec1f7817b069a25646d28fce81771a64296837c800f162430c8129055e1a6434d896512c60dd41c182e9116610dc41d82ad05365804241813904f6207a002c01311020114036805500460b2c012812300ae05541c085fd0c3204b4087814f024e20ac36e86db0226019c09a82d1000a1e542dd817100e205ec4ab888705d20c340e8881f000e157c226400585a207b42c486db0dba1b4c21b888512c60bfc0b88071106e05ec4ab895105d22254156829b01fe120c002881e80af004c02a802500460a7c02840258046015402280131102043c0b68883024e00044428669004a04d41828c39212d01560098113008a04b4072810f0176015c0aa84db02460b2c02a81270b12220436a814f05a207640ea81ed085a0e1c2fb85f9081e03b42dc83ef007e05ec055895711b224242a584ad0c5503b6093858911021b540a782af040604a44b283c10d322424189832907b9015609a805503f9015e0fe82050026044c022812d01ca043c22080d3011a084c09a81230596191c09381ed11021b540a7858901da16e42dd805712ca258c43d888712120ba462a83cd03ba0e3c880815306163c4202bc6470daa08dc03883e907de21d40bd895712b223644848da5057e015c05584b70a9503b6093858903da220436a814f055e080c094896512c60f0434c887b05d20dbc1858f11021102ee0098881008a04b407286d5021e049c0b6888300020c144b18135028a00da036c01302a2044c0098462807b0b4c1d8838c8027004c01e842316ed00f601e81de80c3102c223403d808a2ddc009806d001603b426b803d154e015403080bb151d03b60098025004502b6168875303e6250c4a08c55191e30845c982fb002a02b2036d35f059603640369377008a004c01187c9051e1d4c4a1894118aa323c6108b9305f6111400a956d015b08dc1f3801680df16243a98c511286250446b8c5518422e4c140817b046e0f9c1f7406d80262ddc011806783fa0186012806c807338b41178589160d005e62881a708a9004e0ef8013002e002c54e84d7068a023453140138072004c0b180168073005c01c84d7002e10540054039802e002c009803909ae02341a2801114d900e600b83450686)))) (q (q (ReplayFast.packedGroup 6 0x18fc16c82f480130024975401587d60bac00a4009852a18fc3a98943191a3384004401585fe1792005c00b048a096431f826f04a608745bb87531286323400a827d06b6006c1cb91348037000c12282590c7e1d4c4a08c2107da17c44a48bb907c631cc4a587ff1286235c646826f05624164165806103fe0fcc17383ef1046247417084390d46122c02493430035005609881cc8017002c0118b35167e2b8c56689a5249e2c240128015205500961f687531b5a250c4a583770b360d82011c00b00462d2458a8ad915de18fc1538dac8047002c01189a9159e2b9494a8b0b2a6e0eac3a98dad128625044a583770b36315461087ff26ce3db46cd815b10be1122011c63f0ea6250c6468ce10012002c2f8863f0ea625245dc8941184228a44a18c8d18aa0824670933f1586079c165400b96ee002c584813120cd0056046906680174bac5bb800b162a003e0989378801718fc3a98943191a33845bb8009000217c41a98ac70262322c0d18be7158900260f782ca800f15741d7400580c207bc2fd8ab527c60b64203909708620f3413f400385c600060028009021e050c0008137001500060048113021e01140028001026a049c0a182cb0b120e2405880f70142064c78a895d0ffe008c09680030f92055409e8cf7056a3c840794001801200044408553000500063c88045001204b40028143021e053c09380030c32000409a819700460b44007859f0bfa21ec443814d115622a462a8c2105da0edc17d83d505d60bfc34c811d08a900060228009025a049c0028143021e008c0008155056a001c455905107ea0052000c003008a00143c881590012050c0878127011a554401882a5004e03dcb0083f51106000445584d1069e054200ac0050636000a003c00918aa001a004c45f03be008c001804500121f241474009804a000c00a80090776001414980230ea60e9c4a18c5505da1a4403382cb0b12011c58686f9136e4194019402581b2005400480050526008c2fe80030c32009432e8af1155a2654168840100ed009606c8025059500561658009077600141498023000601140298055007a0364002829300120eec165805300aa197432f80030aa6005202ac003074e16242a98b1480a703641658023000601143c880250cbe197400a803d851e009eaa8805319e200c2012c009077600141498753074e250c4a0894b0b1e31546478c210ffe0bec444815b07aa005a00acaf1004a00545454025811a467a00ac04522e10026002804515d20024022800515d2000c14980230ea6250c62a80011586005455582cb073602b41178aef0d222b9c45382cf0df20194832832b2c51005600282930ea6250c62a8add00022b0c165839b1e2a08bc1d1869115ce000c002855300273ca421340098cba2b6a001c045000a000c1658243001208b40098127029e050c0c9812d01ca04d41688023022617f422c85890886255c4ac895d07120f5c2fb85f9110e36943ff80ab01620fe421c884d105a0054013861b061a009481a40278bf200f40d98399004e0c7a01ed0f71a92009e36b807c802b1a6434d83588027077c0098005001208b40018243059601141dd801500aa2d0a00ac0030486004c1dd8005001208b401185fd0596009c3229133034e0e9c4a189491282252c2c4858f18aa323c6d28bb917261ffc4cc8aaf05f60bb4849831705a2007400a83cd0676076473e40278026000c12183bb0012001411682cb008a26c45878abb08b216242b082d112ae0e9c1c48443110e02ac2fb85f90c3610e41869035105a00961ff80c4802b0c2c1d04013800a002411680230bfa000c12182cb008a09f45728ae913222aac3228b7305a2069c4a181f311ae315417d836f116e2b741cd81090aba02ac179400980120394022812d024e00140a1800304860b2c011811308b2255c46c887b002a004c1928776802b0b2c09385890c76136c04680f716e202c40d1854b090a1852009c00900a2000c00985c1000a0024093824302860b2c089845912ae242407280151106459c3698024802b004c2e78045000a002409380030486050c165811308b225743ff8951111e255c43d858901ca04b40c9814f05a63c3401e81910886204405585f901ee0adc0468847004e0552009c009008a001400181251b960142004c003002a004c1218195004616a400483a3074a05bc10e400980060014022801504ca09643228013048644cc0ca8dcb024a17044a48bb90046002410e842b22ce03440124009800a0114001801504ca09643228013048644cc165826f129236944a18891191e0ac414980230bfa0b4c1978d0b03220f342b082ef04ee02ac04684670011009e15a83d0802b000c12180130776001414982cb002a009c02acb0b0b12545c1d34027802a000c12180130776001414982cb0c8a44cc0d383a7128625244a585830b1231540238bb90ffe2c1c4cc82fb05da10ac01385c1003a1ecc012c4f71316033c0e7862b0936057a00ac0030486004c1dd800505260b2c0228b0f0b12547c1d3401380060114002824304fa0a4c5748ae516e6250c0008ac3004e31541658add07363c54120822e800700140018127029e043c0a180e511020054001810f000a055c001888101ca044c022812d024e00140c98143000e255c4a8895d11b221ec4848c210ffe056c00986470245) (q (ReplayFast.packedGroup 6 0x14211800e8047014c0fe400f802a011c033894318aa003c3488023045d019e00087530c760a3c027c1c117b9003e0008047002a00146ff828f0ea6003c1658031052a000400a80051bfe0a3c3a989430b12235c140894117263084027807526e9003e0008047002a00146ff828f0ea62ddc165894311ae00c42c48281001e3fa402ac075052900860108000808f0004002801500731994b2540338002062c0fe402380660b2a00ac01504e9006e56d865715c5005601c80050df2005401182010ea6250c62a837b059622442a9835f00da006c14a40398046005416582010ea6250c62a837b00671624018c999006500560118093059600c413982950072005457740398596008c01882730ea6250c62a82950036252c3ff894118421c340028619007231a47fb403980c216241cd876f266e0fec7b684490a1a0a141ca403183ca0012016cc1f2c0d008e0118201000a1d4c4a18c550596011c064802d00621be440c863500ce00e2018c005004600b4100875312863154165803100aa2b62016c00106a600b2023c005004608043a9894318aa3234102841d010e00c440c8b76806308043a9894117263084165804f0062011c59f403192822e4c018404f800a18645ab807715a5008e00280290e1a0b2c0118691009e0794139875307e225042c48c21172601ba027c00100461aac1ed880f000a0d4c5bb87db03020b1c68c841f0e6a20ca011c2cb0e1a0014014804f04e6026c3a9894118422e4c037829500464dd2037c0050c322c54563806f155d026e0008005009e1b9c1a98b770fb60acc098821124a6322c13681c70d16026ca6e800c813f162405e404f8dce013a043d0cb000608bc115811f04022b4c5628ac7159a0e3c247807e80ef2aec037c2d9080e0fac17f834a80db1a44865876f0d261a2493e8abb04760b64123406790f21b22019cb1500662b1a02bcce307e1011e0238b1480ab2b1c8659100806300c403a8cb71ce900ce03a8b0e80170e6c2c4953c801303e42c583a9015d00160ef81fd00160024a8f82cb0ea6250c62a80050b124d5a00ec001011a03d4237400596ee00142e0800b0012547c7f4875312961ffc4a48da512863154019801d079500ce5b28adc803b002401982cb0cbe069c5bb8add161626645638a1107560ad46d68fdb003a11442be93f31b5100ce004800b05962d0c587864d0b12009a004cb77000a209c03380050066015402b82cb15a254d43a981a71286235c62a8fdb161a1624140800906de29945a08ab905b2027c084406780160154183405780020d4c3bb4055800a2ddc005805383061f1c2e090f52862448a019c00b0596031c0198753128631541bd858907362b1c5848efd161d011e2c483c68067002c5bb8005018e1d4c4a18c550596209cadb83fc804f2b4c6d68ae8801700140498195001618ec01380470065002e002800b012619f41654047a2fe01ea015d1b30001009ea9b8215000a024c0058c5501aa0b2c568801b87e228441cd400b805200160ef80270596002c0028b4915b22bbc5ab8645002b037c6d6400580160b2c00289a9159e2d0c03a806c800b002c1658027000a17f400a802b07f60fb44d8951f003500ae4c68ad30c8a0fb40d380870806079a00acac313222ba403a8b72801700041658027000a002c5a48ad900a62bbc58a85891b5a18ec32680671515002e1658027000a0154701800b159e2b9455b82d915f22d04000870d19ae00ac54089410985002e01380551c060b2c002805700de0eac00a800b0ea6011c4a882a8802b000402b83ab0e1a17f466b8015037e29c453c82d91e2a06ec4a8405780ae0002037cad100020154554898d00de009c70182cb000a335c2328a7300662b144a0888d09521fcc610874d05b60b7418486e1068e097a037c001004e0154701800500af2b0c55582d9111a29d466b8ae680ab00041658027000a01545678ae5161616246d6863b0ac2019c2378a6280ab0b2c013800500aa2b9c02b800b0ea606fc31d8a8300cf00040e08ce9063207f202bc001000a009c02a8ae7158e015c0e08ce90ce60c648f1400b87f6250c4a0894b0016315461087ff142231a42fd806118e64164270949680ab000438682cb004e00142fe86a719ae015402b80150ea606fc31d8a790c2615840be8a4e802b0fec1d589431296002c62a87ff1e2a284463489990029015e1658027131a2b1c2328a730b12250c4a08c7f0c9a0e9c1f888d718420ef41df85fb068e0f7c0f3838b0a2a137c41d847b01fd0156561899114ea0e6c32683a707e21d4c1d983b51286250463f87f1184214542fd806118e603f41c2846880a72b0470182d9111a2a2c66b8b50808f30845c9839115ce1874568824b1571006e1fd801a808b00041ed9072804f009c9bb403da4b20002013c0272a3e0004013800501ce00ce2308af90cc62a02018c98900ea2aea013c2cb052a00145bb8025004707f43a989411842018406980232ad900960008353026212d2011c941172630844a18407086214ca00dc3ed0ea636b44a1894b001631543ff8a11002b416427087f080170fec1bb40098b3a0ed41e94005800a002c12c821d048a006c141400580162ddc2e78009166a2cfc56689a5156a07ac4a1894118422e4c002840705b230845c980151bd10026005800916922b64560801b8be2) (ReplayFast.packedGroup 6 0x814040822f12ae31fc1b8855d1fee487c55640818016031c00385890b1a163c1cd8999161e2abc58483710fea2c2c1998943129225045df8c8d18aa36945dc8b93041236841a6800300fa19e200bc347077e005a035c00b1fd21a4c9aa401797d2005a02fcb7700160014016806b1d920334057805f085622c47c08555094e020202bc00700162da402b400182fa0002059c18b0001025e04b80008163549c00040af85420002056ccd7000102aeaaa8000814f3ff400040a381ce000200fc01f0001027eaf480008137506c00040959bfe0002001c003064d021e2798000810b517c000407f9226000203cd079000101d68c1800080df4254000406ba10e0002030cd9d000101761a9800080b30be4000404f800606c2024c3010001010e1e48000807706f400040398372000201bc367000100b61ab800080470db4000401186d20002005c00b000a038c5bb400b83be4ddc000800b002218ecb2540118002002c01c82cb0016008c2fe870d005a001c5b4875312822e4c61089491772004456e899914f22bc45578b0b00560d1c37b81d922722ecc3a682dd0c5100b600080050016008c1ab84ab0d76007c0be908700be4afc0cf9585202d00ae06e8adc804700041b6802a803705cc0a0813b055900460018753128622cc62a88d718fe001c06980050702162414091011e2a09a400880910fe2145426f84d50a960cf404c80b48023000c4a18c5522023c54134858911ae0a044a08c21116631fc002838115562b9400d84210dee17ec02485bb07de22641e2400b83be4ddc003800b04e6008c5b4875312961ffc4a08c2112922ee44a18c5516ee173c00282cb005a0e9c1f883fd0d2209a400886e70a2500469aa8c8d19c2001c7fb92eb068e0042016c00701a616242c7839b0b1a26645848aaf26920d1c1c1831308020b14424803702e6072a011cb770016011c0008357000a007c76480cd0542017c7c08555213e24bc5ec82748037000c134800507022b745728aab0c721bdc2fd8421023604442dd854b052e06641f74011877e05d2005c1df05964ddc00380110c76006ca9b800b031216242ae81e5155a035420080432945004604682050e1a001c03b8ff70022079413a4011a6aa1d4c4a18c8d25d6338402c400b80020db431d95371bf607c42854007800200141e4800b2aaa001c5bb8cf703060da407882750002032c1e4955506d2407402e800d1c2a584407a400b800a001c00580230022077a011c00106d20f24622841b1ffa09b4090830108da02e40bb810480230004003800b000a2ddc13582cb1fd2003c2c4855d009e0f1c57b400f8006266453c8b15161200b404a400b800200141e4800b08362ddc3e380da80170014113855d15f600040028227000e0f242ae807500821d543cf4007800e33dc000800507922ddc0c187db007a4b9406582a2800f0004002836907921b8c5bb400583fa001c002800b00d615747fb834914ed002e003800f0009001e003800b000a008c72e8011259e008e030800b83fa002c003802316ed002e003819d16ed001e00280070016156c5b4803b008f115c000403b800a001c005804716d2156c02a803a80d701bc56e400b800a001c035800b00f101ae0028007001f023403b4007800200141928007096a003c030c005013e00b42ae804f94ee0cdc556402d9ca229e2013c00107b6070a006c001201e01ea003c1fd004e003c04f80c919ee00140438e85053a0c940038b77030600f4079807b017e032c0168001001a535c14c961505ee11b2016c0c9094e52fc31981cf2c020d8c2be8084800f2ddc0078027000a0dfc09880071d09003e0ef80010136003c334804e801f4ddc0138201040a110414a8fe9001e25944b189671b6a31546d282cb005a44042ae869315ed00b60018fdb005a2bc458486931b7a08ac1da858d00fe12dc38c87230dba1aca007c275004e3fa400782952026028c2ae899515ee2ab434982d9080e14cc165806100d644040b885f5099a254443480fd111e096c12440a381362ddc02080271fd2003c14a90130b9e26648868aaf161208d401b82eb05b21a4c36982cb00c205c4051895712a2020c447824904764bfa051d3671b7a04cc2c6834c813f04c45bb409b83fa2ddc04d9017008b00040e08183008a1ac430b84eb09e2179c03d8f81049a030a04dc02701030dfc2ae8075875e2c0a013c02700ea0202021c6d30085021e1108337050502161fe8957110e0c5455c40758002003c03a80050016115c2ad4075804e01d4040c00500ef3fdc199956c80eb009c0028b77030e01542ad406f869229e202ac001054257a4040843a808f09f41a48220807700140f482cb013e00146ee8f2d21b20d242d88a7c804f077c0008b770fb600141928027001e3974742818319ee03c406582a3058611dc23a83a307b60fd40428286804f2ddc0028325001e00548cf8aaf0672296a00ac0010306177c371801502c210fc1ed853d1d8a0a1a00ac00108f21b8a007c09d16ed002e0008355011a00ec0ae807a800b077c0078015000a009c165804700ce250c62a800b0d2200c60108274804f003c00a804700ce250c62a82cb00623c5497c8001000a005402380671286315416580310b1208bc00786911bfe0a3c01388d705020152036c66500a5002e005822e80a7592c000400f96ee))) (q (q (ReplayFast.packedGroup 6 0x225411b800b024608040e98f25001e07142a585f5109e2324052804f00960e4a00fc00d03e2251400f4025800a000c02b80390596035c44080191106044c880895712a230844478187026a08642038025046e14cc6f483f300160bac0b8808310d237d412483b3047d00960018039287a253200fc00d000a06d403a4019800600e400680050d221a4c04a80d6802b1864006c001007200140068019002a09d400f800500720054083802502260b2c2c4822f12ae23640fe802300f201cc03f4025800200e4002801500320034028801f0072001400a80510d22044c083861709ca0b2c2c4868d047606dc0028039003204d40068143110608641d583f718d23ab4123401f8062061200cc0010032005404b8052803300140288019002a01ec000803b013605a49c24019800600e4002888101ca00340a181130daa0054441801921bd007600280031b8e050a00cc039000a014434882cb003a162410340158002001406380e501ae17c4165800f800a00e400180d70226074c2c4832c801b00140288005001a209c034400d800a01440008005031e048c00780f503fa0044006400f800a044c2ab8151008a11fa001c001000a04b2000c00100da00141338039000a000c00781971102050c09a81130596162400a90e9045e528c2dc85bb12ae36d44438051000a00040e981230006003c09a80d70c321c340f2839502aa0a4472a865b0e9a180a00ac005001e000c4408001028604d4165869100a21b9c0f28291002a16e42dd8513000a00e40078003028604d408982cb0b12000430c870d110608641038c69072a255c4438e54802b001401c80190225000e00280390006003c08982cb0b1207f400880890fb600a40c181d3002a02842a588d912ae088c1d1965908e21b8c1618cf7275a0a8a00ac183002203cc0e48cf70546177c20b8014800707f401c800500a2000404480b70dce1a44289888319ee024c440800f026a0b2c089803d0006032c0e7894524ba00ba007c0010013011c0fe4001800a099c002805100120004353801c8013001401c82cb0002220c08985890012050c13a8c69015a01a44ab8155110e06ac02a81fc8013001400080a302aa0b2c0898883110203940448025026a048c67b800503b211fc001c0390fb600440c1803d017e032c18a82a3110a0b0c62a938108ed00060fe800500ae00e4004800f0286039406b85f11102022400181550c8625bc1f0811303f20b2c2c48001026a0a440cb87810da6014436f81d3003e16ec1f7834d01220efc4ab811507c9007e002803911020066162843712c50006002802d015e033404f801f000233dc7c080f10aaa33c402c817f042e0142001c005001e050c07280d71102081404681350596000c2dd85b9000a00e408980d70be2048c0e9864102060fa41f7885100324ab4880401980ae00e434f821b01220efc4ab84431b6a0b6c0278be6800700e400281130b12023409a82050be20b14874896512c61a7c34e8db505d2315418782db0122000c00c81230c82181a004c0050072015c01b80f701ae2204072800f028600240aa896f0c86220c1fd83ab0be2044c0fc82cb0b123c5410390d912ba1b7c2dd87ff0e3900de00280090112173c441800f01ae22040698055007200140a180e502aa0f841fd83ab026a0a440d58781110a221c36f8891115a1c546fa4009800a00dc07280d7001e081407b82cb0072015c00281131102050c44183fb075617c422185891e2a0b8416f820721b2255c4ae86df0dc216ec46c87ff00120fa41f7803f10a2086c24580630a96013c07080e8806f001401c8113001e050c44183ab01ca035c2f8808d0432110c165400f800a022401b805103fa010c07d800f0fb600448dd853b01dd00de002803702aa220c04480e501ae17c4440809d026a086420381d905ce0ee44428335062a03dc05f8cf7007900de0448037013a00540fe4057800a053a01cc005024d00ae37c8093002d001600281fc803b01ec40180b11276407a00bd39500c9004e3698bd8801f105c12780a6801716ec207828a800f1be42e080412c521eca002c1df0016003c002863b010e0a3a002cb77000a011c1658013000e002c0158b6907e21d4c2be85890b1a163c1cd8943129225044a58999161e2abc53c8c551b4a30843ff82b5011e36ec11585270a020ef41a6801700fa17047a4844e800b002ca8f80050016003c00e8013000e00ac5b483f105961624586803183f6021403d402b8026003c00380ab074608ac7fb895718fe487cab64013801e1a4401c80310072003c34880050016001c04a804716d2019c4a587ff051e0b2c7f4802b074e0e8c0098274802f001c56e8999155e005c58a402b8b120e6c3b78a79162a00ac85240398072003c005805381ea014a01cc005001e1a44083861709ca01ec80f8274801f001c00580050596017c040806b0072338c5b480570ea616241cd8949161e003c5848a791b4a37dc3698bb70192082a01cc06b00be001c0058201007201dc1f840398596002c1008007004601ac02f858907362abc90f894318aa08ac1d1807b00720162040c05f05962ddc2e780070016031c03580b516d2015c3a98589073602044a1894913322c3c58487f516160ad46468c551b4a31945dc8dbb0c064bf46d0821f09720bc205ac06b0016031c02f82cb000e) (ReplayFast.packedGroup 4 0x44c35a895d0ffe007402380f68013022402e8001026201bc03d4001801a000400380090016003cb148013019252fa009c03900060034002800101ae002404488190286001c0aa800f07ea002c2158291080a0e8c21786f910f21a241cf84250209003e000800d0012022440c800b0df2005a005c00300720014006800901ae001c0aa8883011220640a18efd12ba1ffc83f8553026900260008057000a00e400180d70d26001c67181551102002c1c081230596002409a811303a6003c2c49101011617cc2fa895712b225442dc85bb11b23694610889500f6152c11b81c5007e20dc46480a9067a0e4c25f801301750026004800c8017000400280570072000c44080d70d26001c67181551106044c09181d305961624880800f12ae25443a685f30bea022c1558db511b2223c2dc85bb1e8e3c942a583dd00e200fc04c80a9062621bc05d8f750f2a0922003c00d00161be4003866900c22f8424b4007800a003400580190226048c2ab800702a1006601c8005001a000406b800b0df20b2c00c81130b1208bc4ab8db511b2048c10081d30aae3c942a5815103fa068c05088190082008c2e0804906f2016c1a8400b801a1f2400080050006015c01c88810032081406b82cb004a007c09a81130b1244044ab895912a236d446c8da51842)) (q (ReplayFast.packedGroup 3 0x2c015400f800600340028039000e05540058143056a002400082cb00f60214128811303ee07d421e81970522409a004c003001a001401c800702aa003c0a182b5002200244418553026a0a4488c4011801a000400486910041003e000800719ee003c0198e14801f003400080210013000c01c8057000a220c00381551102002409a8219080e002c0a1829120fe22b445588a9110e315461082eb05fe1bcc089400b83fa001c67b8001016638540068089000e33dc0008011007a02cc0659601004e01ec01d80b100b2251c27284eb26261a2c1268f80801300e4002800d1102220c00381550012050c1fd83ab0596) (ReplayFast.packedGroup 2 0x27500720034002800300ae005400381550002002400787910596044c2c4801100421a4470a822f0216255c4ac895112ba33046d288950ffe002c0a1802b05220ad41fa9629089e1dfc27c81230cc22b2468f8d330a5a01341a68927108a1b9401a801a8023003400780090856)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471401 : (runProg 6 (evenMask 217) (s2471401,get4 s2471401 0) p2471401).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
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
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1808 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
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
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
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
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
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
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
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
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h44 h53 h58 h59 h64 h100 h105 h107 h122 h123 h125
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u41 := (R u105 Z2064 105)
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u106 := (R u121 (R u107 (R u105 Z2093 105) 107) 121)
  have u109 := (R u121 (R u107 (R u105 Z2102 105) 107) 121)
  have u97 := (R u121 (R u107 (R u105 Z2104 105) 107) 121)
  have u73 := (R u121 (R u107 (R u105 Z2106 105) 107) 121)
  have good : Claims4 f s2471401 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3341,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z949,Z3974,Z949,Z949⟩,Z1541,Z2548⟩,⟨⟨(R u71 Z312 71),Z3570,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u7 Z1116 7),Z4042,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u1 Z1656 1),(R Z2699 u100 100)⟩,⟨⟨(R Z602 u5 5),Z3765,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1321 u122 122),(R Z4111 u100 100),(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u7 Z1968 7),Z2847⟩,⟨⟨Z781,Z3905,Z781,Z781⟩,Z1428,Z2331,Z3200⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3408,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z977,Z3990,Z977,Z977⟩,Z1567,Z2607⟩,⟨⟨Z421,Z3608,Z421,Z421⟩,⟨(R u71 Z1153 71),Z4059,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1758,(R Z2776 u53 53)⟩,⟨⟨Z656,Z3817,Z656,Z656⟩,⟨(R Z1373 u123 123),(R Z4137 u109 109),(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u71 Z2003 71),(R Z2884 u64 64)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3923,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R (R Z1480 u89 89) u125 125),Z2369,(R Z3237 u59 59)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3462,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1031,Z4008,Z1031,Z1031⟩,Z1587,Z2650⟩,⟨⟨Z477,Z3651,Z477,Z477⟩,⟨Z1196,Z4076,Z1196,Z1196⟩,Z1854,Z2794⟩,⟨⟨(R u7 Z695 7),Z3858,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1389,(R Z4153 u53 53),Z1389,Z1389⟩,(R Z2060 u100 100),Z2908⟩,⟨⟨Z886,Z3939,Z886,Z886⟩,Z1499,(R u107 Z2414 107),Z3297⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3510,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u6 Z1071 6),Z4025,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1625,Z2666⟩,⟨⟨(R u44 Z543 44),Z3726,(R u44 Z543 44),(R u44 Z543 44)⟩,⟨(R u57 Z1235 57),Z4094,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u6 Z1925 6),Z2824⟩,⟨⟨(R u71 Z732 71),Z3881,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1409,(R u44 Z2239 44),(R u57 Z3106 57)⟩,⟨⟨Z919,(R Z3956 u100 100),Z919,Z919⟩,Z1522,Z2470,Z3314⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3373,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z953,Z3978,Z953,Z953⟩,Z1549,(R Z2566 u58 58)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3577,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u7 Z1124 7),Z4046,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1699,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R (R (R Z632 u69 69) u73 73) u109 109),Z3776,(R (R (R Z632 u69 69) u73 73) u109 109),(R (R (R Z632 u69 69) u73 73) u109 109)⟩,⟨Z1336,(R Z4116 u106 106),Z1336,Z1336⟩,(R u7 Z1976 7),Z2856⟩,⟨⟨Z792,Z3909,Z792,Z792⟩,Z1450,Z2335,(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3417,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z987,(R Z3994 u106 106),Z987,Z987⟩,Z1572,(R Z2618 u59 59)⟩,⟨⟨Z428,Z3614,Z428,Z428⟩,⟨Z1168,Z4063,Z1168,Z1168⟩,(R (R Z1795 u97 97) u100 100),Z2781⟩,⟨⟨(R u70 Z668 70),Z3826,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1377,Z4141,Z1377,Z1377⟩,Z2017,Z2888⟩,⟨⟨Z856,Z3927,Z856,Z856⟩,Z1484,(R (R Z2378 u106 106) u109 109),Z3257⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3472,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1039,Z4012,Z1039,Z1039⟩,(R Z1609 u64 64),Z2654⟩,⟨⟨Z506,Z3663,Z506,Z506⟩,⟨Z1207,(R Z4081 u109 109),Z1207,Z1207⟩,Z1881,Z2801⟩,⟨⟨(R u7 Z704 7),Z3862,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1393,Z4157,Z1393,Z1393⟩,(R u44 Z2132 44),(R u57 Z2923 57)⟩,⟨⟨Z895,Z3944,Z895,Z895⟩,Z1508,(R u107 Z2425 107),Z3301⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3519,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u6 Z1077 6),Z4029,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1630,Z2677⟩,⟨⟨Z574,Z3735,Z574,Z574⟩,⟨Z1277,Z4098,Z1277,Z1277⟩,(R u70 Z1941 70),Z2834⟩,⟨⟨Z749,Z3885,Z749,Z749⟩,Z1413,(R u44 Z2243 44),(R u57 Z3118 57)⟩,⟨⟨Z926,(R Z3962 u109 109),Z926,Z926⟩,Z1528,(R Z2484 u108 108),Z3319⟩⟩⟩,⟨⟨⟨⟨Z35,Z3380,Z35,Z35⟩,⟨Z964,Z3982,Z964,Z964⟩,Z1555,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3591,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u7 Z1130 7),Z4050,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1710,Z2753⟩,⟨⟨(R u6 Z641 6),Z3783,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1346 u59 59),(R Z4120 u106 106),(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u71 Z1988 71),Z2863⟩,⟨⟨(R u1 Z802 1),Z3913,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1454,Z2340,Z3211⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3427,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z999,Z4000,Z999,Z999⟩,Z1578,Z2639⟩,⟨⟨Z437,Z3619,Z437,Z437⟩,⟨Z1176,(R Z4068 u109 109),Z1176,Z1176⟩,(R u44 Z1804 44),Z2785⟩,⟨⟨(R u70 Z676 70),Z3830,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1381,Z4145,Z1381,Z1381⟩,Z2028,Z2896⟩,⟨⟨Z866,Z3931,Z866,Z866⟩,Z1488,Z2385,(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3491,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1048,Z4016,Z1048,Z1048⟩,(R Z1613 u64 64),Z2658⟩,⟨⟨(R Z521 u73 73),Z3689,(R Z521 u73 73),(R Z521 u73 73)⟩,⟨(R u57 Z1220 57),(R Z4085 u53 53),(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u6 Z1909 6),Z2805⟩,⟨⟨(R u71 Z717 71),Z3873,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1400,(R Z4161 u53 53),Z1400,Z1400⟩,(R u107 (R u105 Z2211 105) 107),Z3052⟩,⟨⟨Z900,Z3948,Z900,Z900⟩,Z1512,Z2437,Z3305⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3545,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z1093 70),Z4033,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1636,Z2684⟩,⟨⟨(R Z578 u108 108),Z3756,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨(R Z1293 u58 58),(R (R Z4102 u100 100) u106 106),(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u70 Z1949 70),Z2838⟩,⟨⟨Z760,Z3897,Z760,Z760⟩,Z1417,Z2280,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z933,Z3966,Z933,Z933⟩,Z1532,(R u57 Z2490 57),Z3325⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3386,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z973,Z3986,Z973,Z973⟩,Z1563,Z2594⟩,⟨⟨(R u1 Z373 1),Z3599,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u71 Z1146 71),Z4055,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R (R (R Z1743 u97 97) u100 100) u106 106),Z2767⟩,⟨⟨(R u6 Z648 6),Z3789,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1365,(R Z4133 u109 109),Z1365,Z1365⟩,(R u71 Z1997 71),(R Z2880 u64 64)⟩,⟨⟨(R u1 Z811 1),(R Z3917 u106 106),(R u1 Z811 1),(R u1 Z811 1)⟩,(R (R Z1476 u89 89) u125 125),Z2345,(R (R Z3233 u59 59) u64 64)⟩⟩,⟨⟨⟨Z163,Z3445,Z163,Z163⟩,⟨Z1003,Z4004,Z1003,Z1003⟩,Z1583,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z459,Z3639,Z459,Z459⟩,⟨Z1186,(R Z4072 u53 53),Z1186,Z1186⟩,Z1812,Z2790⟩,⟨⟨Z686,Z3837,Z686,Z686⟩,⟨Z1385,Z4149,Z1385,Z1385⟩,Z2040,Z2902⟩,⟨⟨Z873,Z3935,Z873,Z873⟩,Z1493,Z2396,Z3293⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3501,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u6 Z1063 6),(R Z4020 u100 100),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1619,Z2662⟩,⟨⟨(R u44 Z531 44),Z3710,(R u44 Z531 44),(R u44 Z531 44)⟩,⟨(R u57 Z1229 57),Z4089,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u6 Z1920 6),Z2813⟩,⟨⟨(R u71 Z726 71),Z3877,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1405,Z4165,Z1405,Z1405⟩,(R u44 Z2235 44),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z907,Z3952,Z907,Z907⟩,Z1517,(R u44 Z2448 44),Z3309⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3564,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1102 70),(R Z4037 u106 106),(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u1 Z1644 1),(R Z2694 u100 100)⟩,⟨⟨Z590,Z3760,Z590,Z590⟩,⟨(R (R Z1317 u89 89) u122 122),(R Z4107 u100 100),(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,Z1958,Z2843⟩,⟨⟨Z772,Z3901,Z772,Z772⟩,Z1421,(R Z2301 u41 41),(R Z3183 u58 58)⟩,⟨⟨Z942,(R Z3970 u53 53),Z942,Z942⟩,Z1537,(R u57 Z2503 57),Z3333⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3352,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z950,Z3975,Z950,Z950⟩,Z1543,(R Z2562 u58 58)⟩,⟨⟨(R u71 Z313 71),Z3572,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u7 Z1118 7),(R Z4043 u53 53),(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u1 Z1659 1),Z2729⟩,⟨⟨Z609,Z3769,Z609,Z609⟩,⟨Z1322,(R Z4112 u100 100),Z1322,Z1322⟩,(R u7 Z1971 7),Z2849⟩,⟨⟨Z784,Z3906,Z784,Z784⟩,Z1431,Z2332,Z3204⟩⟩,⟨⟨⟨Z88,Z3412,Z88,Z88⟩,⟨Z979,(R Z3991 u100 100),Z979,Z979⟩,Z1569,Z2613⟩,⟨⟨Z424,Z3610,Z424,Z424⟩,⟨(R u71 Z1155 71),Z4060,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1768 u43 43),(R Z2777 u53 53)⟩,⟨⟨(R u70 Z661 70),Z3823,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R (R Z1374 u89 89) u123 123),(R Z4138 u109 109),(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u71 Z2004 71),(R Z2885 u64 64)⟩,⟨⟨Z845,Z3924,Z845,Z845⟩,Z1481,Z2371,Z3245⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3469,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1034,Z4009,Z1034,Z1034⟩,Z1589,Z2651⟩,⟨⟨Z480,Z3652,Z480,Z480⟩,⟨Z1198,Z4077,Z1198,Z1198⟩,Z1857,Z2796⟩,⟨⟨(R u7 Z700 7),Z3859,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1390,Z4154,Z1390,Z1390⟩,(R Z2062 u100 100),Z2909⟩,⟨⟨Z889,Z3941,Z889,Z889⟩,Z1500,(R u107 Z2415 107),Z3298⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3512,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u6 Z1073 6),Z4026,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1626,Z2667⟩,⟨⟨Z548,Z3729,Z548,Z548⟩,⟨Z1269,Z4095,Z1269,Z1269⟩,(R u70 Z1935 70),(R Z2829 u53 53)⟩,⟨⟨Z735,Z3882,Z735,Z735⟩,Z1410,(R u44 Z2240 44),(R u57 Z3111 57)⟩,⟨⟨Z921,(R Z3957 u106 106),Z921,Z921⟩,Z1523,Z2471,Z3316⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3375,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z955,Z3979,Z955,Z955⟩,Z1550,(R Z2567 u58 58)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3579,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u7 Z1126 7),Z4047,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1701,(R Z2750 u125 125)⟩,⟨⟨Z633,Z3778,Z633,Z633⟩,⟨Z1339,(R Z4117 u106 106),Z1339,Z1339⟩,(R u7 Z1977 7),Z2857⟩,⟨⟨(R u1 Z795 1),Z3910,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1451,Z2336,(R Z3208 u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3422,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z992,(R Z3997 u109 109),Z992,Z992⟩,Z1573,(R Z2619 u59 59)⟩,⟨⟨Z431,Z3615,Z431,Z431⟩,⟨Z1170,Z4064,Z1170,Z1170⟩,Z1800,Z2782⟩,⟨⟨(R u70 Z670 70),Z3827,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1378,(R Z4142 u53 53),Z1378,Z1378⟩,Z2019,Z2890⟩,⟨⟨Z858,Z3928,Z858,Z858⟩,Z1485,(R (R Z2380 u106 106) u109 109),(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3473,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1041,Z4013,Z1041,Z1041⟩,(R Z1610 u64 64),Z2655⟩,⟨⟨(R u107 Z507 107),Z3670,(R u107 Z507 107),(R u107 Z507 107)⟩,⟨Z1210,Z4082,Z1210,Z1210⟩,(R (R (R Z1900 u69 69) u97 97) u109 109),Z2802⟩,⟨⟨(R u7 Z706 7),Z3864,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1394,(R Z4158 u53 53),Z1394,Z1394⟩,(R (R Z2142 u41 41) u58 58),(R u57 Z2925 57)⟩,⟨⟨Z896,Z3945,Z896,Z896⟩,Z1509,(R u107 Z2427 107),Z3302⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3521,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u70 Z1086 70),Z4030,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1633,Z2678⟩,⟨⟨(R Z575 u108 108),Z3737,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨Z1283,Z4099,Z1283,Z1283⟩,(R u70 Z1944 70),Z2835⟩,⟨⟨Z751,Z3886,Z751,Z751⟩,Z1414,(R u44 (R Z2247 u43 43) 44),(R u57 Z3124 57)⟩,⟨⟨Z928,Z3963,Z928,Z928⟩,Z1529,Z2485,Z3320⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3382,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z966,Z3983,Z966,Z966⟩,Z1558,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3593,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z1139 71),(R Z4051 u100 100),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1715,Z2764⟩,⟨⟨(R u6 Z642 6),Z3784,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R Z1347 u59 59),(R Z4121 u106 106),(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u71 Z1991 71),Z2865⟩,⟨⟨(R u1 Z804 1),Z3914,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1456,Z2341,Z3227⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3434,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1000,Z4001,Z1000,Z1000⟩,Z1579,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z440,Z3620,Z440,Z440⟩,⟨Z1178,Z4069,Z1178,Z1178⟩,Z1806,Z2786⟩,⟨⟨(R u70 Z677 70),Z3832,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1382,Z4146,Z1382,Z1382⟩,Z2033,Z2897⟩,⟨⟨Z868,Z3932,Z868,Z868⟩,Z1490,Z2386,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3495,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z1051 u69 69),Z4017,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1614,Z2659⟩,⟨⟨Z527,Z3690,Z527,Z527⟩,⟨(R u57 Z1223 57),Z4086,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u6 Z1912 6),Z2806⟩,⟨⟨(R u71 Z720 71),Z3874,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1402,Z4162,Z1402,Z1402⟩,(R u107 Z2214 107),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨Z902,Z3949,Z902,Z902⟩,Z1513,Z2439,Z3306⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3546,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1097 70),Z4034,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1637,Z2686⟩,⟨⟨(R Z579 u108 108),Z3757,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨(R Z1294 u58 58),(R (R Z4104 u100 100) u109 109),(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u70 Z1950 70),Z2839⟩,⟨⟨Z761,Z3898,Z761,Z761⟩,Z1418,(R Z2297 u41 41),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z935,Z3967,Z935,Z935⟩,Z1533,(R u57 Z2496 57),Z3327⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3388,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z974,Z3987,Z974,Z974⟩,Z1564,Z2598⟩,⟨⟨(R u1 Z376 1),Z3602,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u71 Z1148 71),Z4056,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1746,Z2768⟩,⟨⟨(R u6 Z650 6),Z3792,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R (R Z1370 u89 89) u123 123),(R Z4134 u109 109),(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u71 Z1999 71),(R Z2881 u64 64)⟩,⟨⟨(R u65 Z821 65),(R Z3918 u106 106),(R u65 Z821 65),(R u65 Z821 65)⟩,(R (R Z1477 u89 89) u125 125),Z2346,(R (R Z3234 u59 59) u64 64)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3446,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1004,(R Z4005 u53 53),Z1004,Z1004⟩,Z1584,Z2647⟩,⟨⟨(R (R Z469 u73 73) u106 106),Z3641,(R (R Z469 u73 73) u106 106),(R (R Z469 u73 73) u106 106)⟩,⟨Z1187,Z4073,Z1187,Z1187⟩,(R u44 Z1817 44),Z2791⟩,⟨⟨(R u7 Z688 7),Z3839,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1386,Z4150,Z1386,Z1386⟩,Z2045,Z2904⟩,⟨⟨Z875,Z3936,Z875,Z875⟩,Z1494,Z2398,Z3294⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3505,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u6 Z1065 6),(R Z4021 u106 106),(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1620,Z2663⟩,⟨⟨(R u44 Z534 44),Z3712,(R u44 Z534 44),(R u44 Z534 44)⟩,⟨(R u57 Z1231 57),(R Z4090 u100 100),(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u6 Z1921 6),Z2814⟩,⟨⟨(R u71 Z727 71),Z3878,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1406,Z4166,Z1406,Z1406⟩,(R u44 Z2236 44),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨Z911,Z3953,Z911,Z911⟩,Z1518,(R Z2459 u64 64),Z3310⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3566,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1103 70),(R Z4039 u109 109),(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u1 Z1647 1),(R Z2696 u100 100)⟩,⟨⟨Z596,Z3762,Z596,Z596⟩,⟨(R (R Z1318 u89 89) u122 122),(R (R Z4108 u53 53) u100 100),(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u7 Z1962 7),Z2844⟩,⟨⟨Z775,Z3902,Z775,Z775⟩,Z1422,(R Z2302 u41 41),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z945,Z3971,Z945,Z945⟩,Z1538,(R Z2511 u53 53),Z3335⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3353,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z951,Z3976,Z951,Z951⟩,Z1544,(R Z2563 u58 58)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3574,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u7 Z1120 7),Z4044,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1693,Z2730⟩,⟨⟨(R (R (R Z628 u69 69) u73 73) u109 109),Z3773,(R (R (R Z628 u69 69) u73 73) u109 109),(R (R (R Z628 u69 69) u73 73) u109 109)⟩,⟨Z1327,(R (R Z4114 u106 106) u109 109),Z1327,Z1327⟩,(R u7 Z1973 7),Z2850⟩,⟨⟨Z786,Z3907,Z786,Z786⟩,Z1434,Z2333,(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3413,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z984,(R Z3992 u100 100),Z984,Z984⟩,Z1570,(R Z2615 u59 59)⟩,⟨⟨Z425,Z3611,Z425,Z425⟩,⟨(R u71 Z1156 71),Z4061,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1772 u43 43),(R Z2778 u53 53)⟩,⟨⟨(R u70 Z664 70),Z3824,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1375,(R Z4139 u109 109),Z1375,Z1375⟩,Z2005,Z2886⟩,⟨⟨Z847,Z3925,Z847,Z847⟩,Z1482,(R (R Z2376 u106 106) u109 109),Z3246⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3470,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z1035,Z4010,Z1035,Z1035⟩,Z1592,Z2652⟩,⟨⟨(R Z496 u43 43),Z3656,(R Z496 u43 43),(R Z496 u43 43)⟩,⟨Z1200,(R Z4078 u100 100),Z1200,Z1200⟩,Z1863,Z2797⟩,⟨⟨(R u7 Z701 7),Z3860,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1391,Z4155,Z1391,Z1391⟩,(R u44 Z2128 44),Z2910⟩,⟨⟨Z892,Z3942,Z892,Z892⟩,Z1502,Z2416,Z3299⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3515,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u6 Z1074 6),(R Z4027 u53 53),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1628,Z2674⟩,⟨⟨Z559,Z3730,Z559,Z559⟩,⟨Z1271,Z4096,Z1271,Z1271⟩,(R u70 Z1938 70),(R Z2832 u53 53)⟩,⟨⟨Z739,Z3883,Z739,Z739⟩,Z1411,(R u44 Z2241 44),(R u57 Z3112 57)⟩,⟨⟨Z924,(R Z3958 u106 106),Z924,Z924⟩,Z1525,(R Z2482 u108 108),Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3376,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z956,Z3980,Z956,Z956⟩,Z1552,Z2580⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3581,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u7 Z1127 7),Z4048,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1705,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u6 Z635 6),Z3780,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1344 u59 59),(R (R Z4118 u53 53) u106 106),(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u7 Z1978 7),Z2859⟩,⟨⟨(R u1 Z798 1),Z3911,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1452,Z2337,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3424,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z996,(R Z3998 u109 109),Z996,Z996⟩,Z1575,Z2626⟩,⟨⟨Z433,Z3616,Z433,Z433⟩,⟨Z1172,(R Z4065 u100 100),Z1172,Z1172⟩,(R u44 Z1801 44),Z2783⟩,⟨⟨(R u70 Z673 70),Z3828,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1379,Z4143,Z1379,Z1379⟩,Z2023,Z2891⟩,⟨⟨Z860,(R Z3929 u53 53),Z860,Z860⟩,Z1486,Z2382,(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3488,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1043,Z4014,Z1043,Z1043⟩,(R Z1611 u64 64),Z2656⟩,⟨⟨(R u107 Z510 107),Z3680,(R u107 Z510 107),(R u107 Z510 107)⟩,⟨Z1212,Z4083,Z1212,Z1212⟩,(R (R (R Z1904 u69 69) u97 97) u109 109),Z2803⟩,⟨⟨Z709,Z3866,Z709,Z709⟩,⟨Z1395,(R Z4159 u53 53),Z1395,Z1395⟩,(R u107 (R u105 Z2207 105) 107),(R u57 Z2927 57)⟩,⟨⟨Z897,Z3946,Z897,Z897⟩,Z1510,(R Z2432 u109 109),Z3303⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3522,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u70 Z1089 70),Z4031,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1634,Z2680⟩,⟨⟨(R Z576 u108 108),Z3746,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨(R Z1291 u58 58),Z4100,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u70 Z1946 70),Z2836⟩,⟨⟨Z755,Z3895,Z755,Z755⟩,Z1415,(R u44 (R Z2248 u43 43) 44),Z3158⟩,⟨⟨Z929,Z3964,Z929,Z929⟩,Z1530,(R Z2486 u108 108),Z3321⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3384,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z969,Z3984,Z969,Z969⟩,Z1561,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3596,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u71 Z1142 71),(R Z4052 u106 106),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1716,Z2765⟩,⟨⟨(R u6 Z644 6),Z3786,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1348 u59 59),(R Z4122 u106 106),(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u71 Z1993 71),Z2871⟩,⟨⟨(R u1 Z806 1),(R Z3915 u100 100),(R u1 Z806 1),(R u1 Z806 1)⟩,Z1457,Z2342,Z3231⟩⟩,⟨⟨⟨Z161,Z3441,Z161,Z161⟩,⟨Z1001,Z4002,Z1001,Z1001⟩,Z1581,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z442,Z3633,Z442,Z442⟩,⟨Z1181,Z4070,Z1181,Z1181⟩,(R u44 Z1808 44),Z2787⟩,⟨⟨(R u70 Z679 70),Z3833,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1383,Z4147,Z1383,Z1383⟩,Z2034,Z2898⟩,⟨⟨Z870,Z3933,Z870,Z870⟩,Z1491,Z2390,Z3291⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3498,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z1053 u69 69),Z4018,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1615,Z2660⟩,⟨⟨Z528,Z3696,Z528,Z528⟩,⟨(R u57 Z1225 57),Z4087,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u6 Z1915 6),Z2811⟩,⟨⟨(R u71 Z721 71),Z3875,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1403,Z4163,Z1403,Z1403⟩,(R (R (R u107 Z2221 107) u108 108) u123 123),Z3096⟩,⟨⟨Z903,Z3950,Z903,Z903⟩,Z1514,(R u44 Z2440 44),Z3307⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3550,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1099 70),Z4035,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1638,Z2688⟩,⟨⟨Z580,Z3758,Z580,Z580⟩,⟨(R Z1295 u58 58),(R Z4105 u100 100),(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u70 Z1951 70),Z2840⟩,⟨⟨Z763,Z3899,Z763,Z763⟩,Z1419,(R Z2299 u41 41),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z937,Z3968,Z937,Z937⟩,Z1534,(R u57 Z2497 57),Z3328⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3390,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z975,Z3988,Z975,Z975⟩,Z1565,Z2601⟩,⟨⟨(R u1 Z379 1),Z3603,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u71 Z1150 71),Z4057,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1749,Z2770⟩,⟨⟨(R u6 Z651 6),Z3810,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R (R Z1371 u89 89) u123 123),(R (R Z4135 u53 53) u109 109),(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u71 Z2000 71),Z2882⟩,⟨⟨(R u65 Z824 65),(R Z3921 u109 109),(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1478 u125 125),Z2348,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3456,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1009,(R Z4006 u53 53),Z1009,Z1009⟩,Z1585,Z2648⟩,⟨⟨(R (R Z472 u73 73) u106 106),Z3644,(R (R Z472 u73 73) u106 106),(R (R Z472 u73 73) u106 106)⟩,⟨Z1189,Z4074,Z1189,Z1189⟩,Z1822,Z2792⟩,⟨⟨(R u7 Z691 7),Z3841,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1387,Z4151,Z1387,Z1387⟩,Z2051,Z2906⟩,⟨⟨Z880,Z3937,Z880,Z880⟩,Z1496,(R Z2404 u43 43),Z3295⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3508,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1067 6),(R Z4023 u109 109),(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1621,Z2664⟩,⟨⟨(R u44 Z540 44),Z3713,(R u44 Z540 44),(R u44 Z540 44)⟩,⟨(R u57 Z1232 57),(R Z4091 u106 106),(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u6 Z1923 6),Z2815⟩,⟨⟨(R u71 Z729 71),Z3879,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1407,Z4167,Z1407,Z1407⟩,(R u44 Z2237 44),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨Z913,Z3954,Z913,Z913⟩,Z1519,Z2464,Z3311⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3568,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1110,Z4040,Z1110,Z1110⟩,(R u1 Z1650 1),(R Z2697 u100 100)⟩,⟨⟨Z599,Z3763,Z599,Z599⟩,⟨(R (R Z1319 u89 89) u122 122),(R Z4109 u100 100),(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u7 Z1965 7),Z2845⟩,⟨⟨Z777,Z3903,Z777,Z777⟩,Z1423,Z2329,Z3198⟩,⟨⟨Z947,Z3972,Z947,Z947⟩,Z1539,Z2541,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3372,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z952,Z3977,Z952,Z952⟩,Z1547,(R Z2565 u58 58)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3575,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u7 Z1122 7),Z4045,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1696,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R (R (R Z631 u69 69) u73 73) u109 109),Z3775,(R (R (R Z631 u69 69) u73 73) u109 109),(R (R (R Z631 u69 69) u73 73) u109 109)⟩,⟨Z1333,(R Z4115 u106 106),Z1333,Z1333⟩,(R u7 Z1974 7),Z2855⟩,⟨⟨Z789,Z3908,Z789,Z789⟩,Z1440,Z2334,(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3415,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z986,(R Z3993 u106 106),Z986,Z986⟩,Z1571,(R Z2616 u59 59)⟩,⟨⟨Z427,Z3613,Z427,Z427⟩,⟨Z1163,Z4062,Z1163,Z1163⟩,(R u107 Z1789 107),Z2780⟩,⟨⟨(R u70 Z667 70),Z3825,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1376,Z4140,Z1376,Z1376⟩,Z2011,Z2887⟩,⟨⟨Z854,Z3926,Z854,Z854⟩,Z1483,(R (R Z2377 u106 106) u109 109),Z3247⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3471,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1037,Z4011,Z1037,Z1037⟩,Z1595,Z2653⟩,⟨⟨(R Z498 u43 43),Z3661,(R Z498 u43 43),(R Z498 u43 43)⟩,⟨Z1204,(R Z4079 u106 106),Z1204,Z1204⟩,(R (R Z1875 u5 5) u53 53),Z2800⟩,⟨⟨(R u7 Z703 7),Z3861,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1392,Z4156,Z1392,Z1392⟩,(R u44 Z2130 44),Z2911⟩,⟨⟨Z894,Z3943,Z894,Z894⟩,Z1505,Z2418,Z3300⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3517,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u6 Z1076 6),Z4028,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1629,Z2675⟩,⟨⟨Z564,Z3733,Z564,Z564⟩,⟨Z1274,(R Z4097 u53 53),Z1274,Z1274⟩,(R u70 Z1940 70),Z2833⟩,⟨⟨Z745,Z3884,Z745,Z745⟩,Z1412,(R u44 Z2242 44),(R u57 Z3117 57)⟩,⟨⟨Z925,(R Z3961 u109 109),Z925,Z925⟩,Z1526,(R Z2483 u108 108),Z3318⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),Z3378,(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97)⟩,⟨Z962,Z3981,Z962,Z962⟩,Z1553,Z2586⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3589,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u7 Z1129 7),Z4049,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1707,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u6 Z638 6),Z3782,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1345 u59 59),(R Z4119 u106 106),(R Z1345 u59 59),(R Z1345 u59 59)⟩,Z1979,Z2860⟩,⟨⟨(R u1 Z800 1),Z3912,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1453,Z2339,(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3425,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z998,Z3999,Z998,Z998⟩,Z1576,Z2630⟩,⟨⟨Z434,Z3617,Z434,Z434⟩,⟨Z1174,(R Z4066 u106 106),Z1174,Z1174⟩,Z1803,Z2784⟩,⟨⟨(R u70 Z674 70),Z3829,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1380,Z4144,Z1380,Z1380⟩,Z2025,Z2893⟩,⟨⟨Z863,(R Z3930 u53 53),Z863,Z863⟩,Z1487,Z2384,(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3489,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1045,Z4015,Z1045,Z1045⟩,(R Z1612 u64 64),Z2657⟩,⟨⟨(R u107 Z519 107),Z3684,(R u107 Z519 107),(R u107 Z519 107)⟩,⟨Z1213,Z4084,Z1213,Z1213⟩,Z1905,Z2804⟩,⟨⟨(R u71 Z714 71),Z3868,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1399,(R Z4160 u53 53),Z1399,Z1399⟩,(R u107 (R u105 Z2209 105) 107),(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59)⟩,⟨⟨Z898,Z3947,Z898,Z898⟩,Z1511,Z2435,Z3304⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3524,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u70 Z1091 70),Z4032,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1635,Z2682⟩,⟨⟨(R Z577 u108 108),Z3752,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨(R Z1292 u58 58),Z4101,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u70 Z1947 70),Z2837⟩,⟨⟨Z758,Z3896,Z758,Z758⟩,Z1416,(R u44 Z2249 44),Z3178⟩,⟨⟨Z931,Z3965,Z931,Z931⟩,Z1531,(R Z2487 u108 108),Z3323⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3385,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z972,Z3985,Z972,Z972⟩,Z1562,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u1 Z370 1),Z3598,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u71 Z1144 71),(R Z4054 u109 109),(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R (R (R Z1741 u97 97) u100 100) u106 106),Z2766⟩,⟨⟨(R u6 Z647 6),Z3787,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1354,(R Z4132 u109 109),Z1354,Z1354⟩,(R u71 Z1994 71),Z2875⟩,⟨⟨(R u1 Z808 1),(R Z3916 u100 100),(R u1 Z808 1),(R u1 Z808 1)⟩,Z1462,Z2343,(R (R Z3232 u59 59) u64 64)⟩⟩,⟨⟨⟨Z162,Z3443,Z162,Z162⟩,⟨Z1002,Z4003,Z1002,Z1002⟩,Z1582,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z443,Z3635,Z443,Z443⟩,⟨Z1184,Z4071,Z1184,Z1184⟩,(R u44 Z1810 44),Z2788⟩,⟨⟨Z682,Z3835,Z682,Z682⟩,⟨Z1384,(R Z4148 u53 53),Z1384,Z1384⟩,Z2039,Z2899⟩,⟨⟨Z872,Z3934,Z872,Z872⟩,Z1492,Z2392,Z3292⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3500,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1057,Z4019,Z1057,Z1057⟩,Z1617,Z2661⟩,⟨⟨Z529,Z3708,Z529,Z529⟩,⟨(R u57 Z1226 57),Z4088,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u6 Z1918 6),Z2812⟩,⟨⟨(R u71 Z723 71),Z3876,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1404,Z4164,Z1404,Z1404⟩,(R u44 Z2234 44),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨Z905,Z3951,Z905,Z905⟩,Z1516,(R u44 Z2442 44),Z3308⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3563,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1100 70),(R Z4036 u100 100),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1639,Z2691⟩,⟨⟨Z587,Z3759,Z587,Z587⟩,⟨Z1312,(R Z4106 u100 100),Z1312,Z1312⟩,Z1952,Z2841⟩,⟨⟨Z771,Z3900,Z771,Z771⟩,Z1420,Z2300,(R Z3182 u64 64)⟩,⟨⟨Z939,(R Z3969 u53 53),Z939,Z939⟩,Z1535,(R u57 Z2502 57),Z3331⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3403,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z976,Z3989,Z976,Z976⟩,Z1566,Z2606⟩,⟨⟨(R Z391 u41 41),Z3606,(R Z391 u41 41),(R Z391 u41 41)⟩,⟨(R u71 Z1152 71),(R Z4058 u53 53),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1752,Z2771⟩,⟨⟨(R u6 Z653 6),Z3816,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R (R Z1372 u89 89) u123 123),(R Z4136 u109 109),(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u71 Z2002 71),(R Z2883 u64 64)⟩,⟨⟨(R u65 Z830 65),(R Z3922 u109 109),(R u65 Z830 65),(R u65 Z830 65)⟩,(R (R Z1479 u89 89) u125 125),Z2351,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3458,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R (R Z1027 u5 5) u53 53),Z4007,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1586,Z2649⟩,⟨⟨Z474,Z3645,Z474,Z474⟩,⟨Z1194,Z4075,Z1194,Z1194⟩,Z1852,Z2793⟩,⟨⟨(R u7 Z694 7),Z3854,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1388,Z4152,Z1388,Z1388⟩,(R Z2059 u100 100),Z2907⟩,⟨⟨Z882,Z3938,Z882,Z882⟩,Z1497,(R u107 Z2413 107),Z3296⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3509,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u6 Z1069 6),Z4024,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1623,Z2665⟩,⟨⟨(R u44 Z542 44),Z3725,(R u44 Z542 44),(R u44 Z542 44)⟩,⟨(R u57 Z1234 57),(R Z4093 u109 109),(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u6 Z1924 6),Z2823⟩,⟨⟨(R u71 Z730 71),Z3880,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1408,(R u44 Z2238 44),(R (R Z3104 u108 108) u122 122)⟩,⟨⟨Z916,(R Z3955 u100 100),Z916,Z916⟩,Z1520,Z2465,Z3312⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3569,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u7 Z1113 7),Z4041,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u1 Z1653 1),(R Z2698 u100 100)⟩,⟨⟨(R Z601 u5 5),Z3764,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R (R Z1320 u89 89) u122 122),(R Z4110 u100 100),(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u7 Z1967 7),Z2846⟩,⟨⟨Z778,Z3904,Z778,Z778⟩,Z1427,Z2330,Z3199⟩,⟨⟨Z948,Z3973,Z948,Z948⟩,Z1540,Z2547,Z3339⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471401 ok2471401)
