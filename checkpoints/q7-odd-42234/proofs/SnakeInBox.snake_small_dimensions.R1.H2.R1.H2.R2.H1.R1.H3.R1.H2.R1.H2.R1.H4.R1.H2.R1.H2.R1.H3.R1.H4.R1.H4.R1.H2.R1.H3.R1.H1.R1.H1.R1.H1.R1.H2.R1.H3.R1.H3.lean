import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2438096 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 125355600674856) (lf 548883) (lf 548883)) (lf 11879702695) (lf 14832771277) (lf 141303419363561)) (node (node (lf 1220629) (lf 16913072200) (lf 1220629) (lf 1220629)) (lf 35737953558581) (lf 8120967255) (lf 3227907)) (node (lf 12819095707) (lf 9298023808194401632412) (lf 1013431976714698912) (lf 3162451)) (node (lf 6715398561535624495238) (lf 55531042021443) (lf 9150634525732254580904) (lf 16107217008))) (node (node (node (lf 1122437) (lf 131953475846196) (lf 1122437) (lf 1122437)) (lf 106114751783085) (lf 16040730831) (lf 679987)) (node (node (lf 30238247673875) (lf 136353804124246) (lf 30238247673875) (lf 30238247673875)) (lf 35737953443865) (lf 14832853195) (lf 3260687)) (node (lf 2886000675) (lf 106115691405471) (lf 1603336999258325028) (lf 3457383)) (node (lf 101716168335497) (lf 8412670172895966150788) (lf 132507057873125) (lf 15301640199))) (node (node (node (lf 630829) (lf 105565599039546) (lf 630829) (lf 630829)) (lf 3557187603) (lf 132505178579145) (lf 1794235)) (node (node (lf 120407194837147) (lf 128658162139236) (lf 120407194837147) (lf 120407194837147)) (lf 1116998273120780456) (lf 123709890928797) (lf 3195179)) (node (lf 125905692565667) (lf 106115691421857) (lf 131407277777095) (lf 3539315)) (node (lf 837765199746654370) (lf 8486430125394151096454) (lf 9298240007368015970476) (lf 15033573472))) (node (node (node (lf 1695919) (lf 123158187999296) (lf 1695919) (lf 1695919)) (lf 846777897163456660) (lf 14295793812) (lf 141304224751841)) (node (lf 14832378013) (lf 11658630518499585654812) (lf 123710025195679) (lf 3391803)) (node (lf 56628540153895) (lf 9445602264933595545776) (lf 136904835915977) (lf 3506559)) (node (lf 15906250925) (lf 1486230763086635074) (lf 132507192090831) (lf 1785880)))) (node (node (node (node (lf 1335429) (lf 16912810024) (lf 1335429) (lf 1335429)) (lf 12819226795) (lf 15906611405) (lf 132507057660081)) (node (node (lf 46732801155093) (lf 125358553464916) (lf 46732801155093) (lf 46732801155093)) (lf 35737953558569) (lf 8120885273) (lf 3416479)) (node (lf 14966841503) (lf 35738356244535) (lf 1153045214430625952) (lf 3342687)) (node (lf 8486322024707295297670) (lf 117111478853827) (lf 13355938164705535475786) (lf 1187847))) (node (node (node (lf 73735) (lf 105565330604086) (lf 73735) (lf 73735)) (lf 106114751766697) (lf 14966972615) (lf 141303956185273)) (node (node (lf 100615985488019) (lf 15436824678) (lf 100615985488019) (lf 100615985488019)) (lf 106115288719541) (lf 999920078253801626) (lf 3227925)) (node (lf 11476983971) (lf 105015911309471) (lf 128108474179749) (lf 3342701)) (node (lf 8560118009301034123428) (lf 56630687883331) (lf 139104127639757) (lf 16107044871))) (node (node (node (lf 1417373) (lf 14631256122) (lf 1417373) (lf 1417373)) (lf 92484965266054652776169490) (lf 8855378520966094717072) (lf 16980484317)) (node (node (lf 837756402579759250) (lf 128658296356966) (lf 837756402579759250) (lf 837756402579759250)) (lf 34638576115755) (lf 139103053717661) (lf 3309873)) (node (lf 125906229469349) (lf 141300197744825) (lf 130857454854342) (lf 3424633)) (node (lf 1053944579064422562) (lf 12101424440460528091144) (lf 7584211051) (lf 16643981329))) (node (node (node (lf 401425) (lf 131954281152576) (lf 401425) (lf 401425)) (lf 11437233557518980268054) (lf 52232641470535) (lf 141304224555201)) (node (lf 2214846491) (lf 139101174472891) (lf 122610245099679) (lf 3309887)) (node (lf 88858040197222780681601030) (lf 9445602263833815416992) (lf 132506789388489) (lf 11275378728)) (node (lf 8707709976289488486564) (lf 981897982156300482) (lf 131407411994831) (lf 15704342552)))) (node (node (node (node (lf 1597575) (lf 109963242962996) (lf 1597575) (lf 1597575)) (lf 16040583343) (lf 6376005711) (lf 9445818464107210014928)) (node (node (lf 117108525670547) (lf 136353669906516) (lf 117108525670547) (lf 117108525670547)) (lf 66524279136297) (lf 8120868937) (lf 3383707)) (node (lf 53330676293657) (lf 4362592287) (lf 6778806307) (lf 3375461)) (node (lf 10920724719606218145828) (lf 125908377182403) (lf 1071986469458493610) (lf 12885426183))) (node (node (node (lf 1122439) (lf 14631223350) (lf 1122439) (lf 1122439)) (lf 7084346957107568115856) (lf 1712209) (lf 16712007864)) (node (node (lf 819742003734659206) (lf 2064602) (lf 819742003734659206) (lf 819742003734659206)) (lf 136902151184567) (lf 123709890977997) (lf 3277083)) (node (lf 55528894275619) (lf 860289795624386718) (lf 127558718357668) (lf 3441009)) (node (lf 8560118009301034107016) (lf 127007083520195) (lf 132507057823917) (lf 2064519))) (node (node (node (lf 9961593105864873607174) (lf 128655343566906) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11363446580124630417428) (lf 5839151171) (lf 7449862207)) (node (node (lf 2214830101) (lf 131957099724906) (lf 2214830101) (lf 2214830101)) (lf 11584825526706189451290) (lf 6510338135) (lf 3424565)) (node (lf 8412526037914533249156) (lf 106115557171361) (lf 130857387475110) (lf 3187075)) (node (lf 7315267629) (lf 128106595131529) (lf 7584210991) (lf 11274616856))) (node (node (node (lf 1712273) (lf 117661166649416) (lf 1712273) (lf 1712273)) (lf 105015777091735) (lf 14899929238) (lf 141303419248833)) (node (lf 6375596059) (lf 106115557138589) (lf 1843297) (lf 3440961)) (node (lf 127004935774371) (lf 5033746499) (lf 128108474212521) (lf 14228168788)) (node (lf 7449485359) (lf 5167996997) (lf 1080995317913600174) (lf 100066832859176)))) (node (node (node (node (lf 873787397950718084) (lf 123157382692916) (lf 873787397950718084) (lf 873787397950718084)) (lf 62126769446953) (lf 7449862223) (lf 9445818464106941382832)) (node (node (lf 954848892909928580) (lf 125358687682646) (lf 954848892909928580) (lf 954848892909928580)) (lf 66524816023605) (lf 6510157849) (lf 3326221)) (node (lf 123708011454621) (lf 4228309039) (lf 7181459523) (lf 3539301)) (node (lf 97318121824421) (lf 125908377247941) (lf 59930565189677) (lf 14362402902))) (node (node (node (lf 40134926082057) (lf 128655075131446) (lf 40134926082057) (lf 40134926082057)) (lf 8855301943827363070096) (lf 123709085573321) (lf 2072795)) (node (node (lf 2214797333) (lf 131956428636256) (lf 2214797333) (lf 2214797333)) (lf 136901614280873) (lf 139103053766869) (lf 3375401)) (node (lf 95119098552483) (lf 11806208975238779568160) (lf 1612349146651181126) (lf 3359091)) (node (lf 102815948431523) (lf 118211393151171) (lf 139104127590573) (lf 14228267092))) (node (node (node (lf 1433735) (lf 109964048269376) (lf 1433735) (lf 1433735)) (lf 103366442524836) (lf 46734814781461) (lf 210014103650366)) (node (node (lf 10537361557) (lf 16913399920) (lf 10537361557) (lf 10537361557)) (lf 33539064504365) (lf 6376054815) (lf 3408183)) (node (lf 30239321546787) (lf 106115288670369) (lf 128108608659625) (lf 3383707)) (node (lf 12684992683) (lf 1044945627757707400) (lf 7449960495) (lf 12885426200))) (node (node (node (lf 10134659219) (lf 126457259802696) (lf 10134659219) (lf 10134659219)) (lf 101167352037526) (lf 5839167561) (lf 1157563658807279808)) (node (lf 10805829783) (lf 139100905971885) (lf 141302345490641) (lf 3227975)) (node (lf 100617059360931) (lf 13624729795) (lf 136904835670185) (lf 15301640197)) (node (lf 4228243495) (lf 14027432139) (lf 1657386792662171728) (lf 116559507521576))))) (node (node (node (node (node (lf 548899) (lf 126455112319016) (lf 548899) (lf 548899)) (lf 12819243183) (lf 15906513101) (lf 132507191877809)) (node (node (lf 29138736029715) (lf 117661971955796) (lf 29138736029715) (lf 29138736029715)) (lf 31339772813353) (lf 6510272537) (lf 3260675)) (node (lf 14966579355) (lf 9298010295745849426076) (lf 1153045214564941984) (lf 3277149)) (node (lf 8486285992611741450374) (lf 55531042054213) (lf 9150666052579047833768) (lf 16644087928))) (node (node (node (lf 1220741) (lf 136351522422836) (lf 1220741) (lf 1220741)) (lf 106114751783081) (lf 13893198023) (lf 203416228479026)) (node (node (lf 30238650343447) (lf 16913186902) (lf 30238650343447) (lf 30238650343447)) (lf 66524816023593) (lf 14967070923) (lf 3293455)) (node (lf 3422871587) (lf 106115691372719) (lf 1603340847750348836) (lf 3539303)) (node (lf 128105521160359) (lf 8412670172896167501956) (lf 132507057873069) (lf 15301927012))) (node (node (node (lf 9887797121271134814212) (lf 109963645616186) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 3959873587) (lf 132506252353741) (lf 138554170359994)) (node (node (lf 102814874558611) (lf 131956697071716) (lf 102814874558611) (lf 102814874558611)) (lf 1116998273120764072) (lf 139103322218701) (lf 3178801)) (node (lf 125906229436579) (lf 141300197744829) (lf 131407277777063) (lf 3252619)) (node (lf 1053937981860438178) (lf 8486466154191170060422) (lf 9298226494919463764140) (lf 15301640209))) (node (node (node (lf 927837191354318982) (lf 125357211287616) (lf 927837191354318982) (lf 927837191354318982)) (lf 1499191) (lf 120960574849172) (lf 141304224751809)) (node (lf 12684861589) (lf 106115557187765) (lf 123710025162959) (lf 3440955)) (node (lf 56628003266595) (lf 9445602264933595545760) (lf 136904835915945) (lf 3539327)) (node (lf 12684992677) (lf 120410416455883) (lf 132507192090799) (lf 15033171992)))) (node (node (node (node (lf 1597573) (lf 100067638165556) (lf 1597573) (lf 1597573)) (lf 16040452267) (lf 8707854109071898132676) (lf 141303419314385)) (node (node (lf 46732801187861) (lf 126458065109076) (lf 46732801187861) (lf 46732801187861)) (lf 35737953558553) (lf 6510256201) (lf 3449251)) (node (lf 1318945) (lf 4362592315) (lf 6913040483) (lf 3375457)) (node (lf 1384489) (lf 125907571876035) (lf 13355938164705535475754) (lf 11275395112))) (node (node (node (lf 188423) (lf 109963377180726) (lf 188423) (lf 188423)) (lf 132503030833321) (lf 16040714439) (lf 17181909224)) (node (node (lf 118208171532435) (lf 15705260138) (lf 118208171532435) (lf 118208171532435)) (lf 101717107974313) (lf 1810525) (lf 3277077)) (node (lf 93469629776035) (lf 864796144299327662) (lf 130307497435301) (lf 3285391)) (node (lf 8560081976655523119240) (lf 56630687948871) (lf 139104127639725) (lf 16107233392))) (node (node (node (lf 1679517) (lf 123157785346106) (lf 1679517) (lf 1679517)) (lf 1482805) (lf 8855446076609906966672) (lf 141304224653533)) (node (node (lf 981871590655615122) (lf 131956831289446) (lf 981871590655615122) (lf 981871590655615122)) (lf 11584834534455804051498) (lf 8265136760400524181660) (lf 3195187)) (node (lf 125906229502117) (lf 106115691323553) (lf 130857454854310) (lf 3449251)) (node (lf 1417261) (lf 114912455614661) (lf 7584211047) (lf 16644186232))) (node (node (node (lf 663569) (lf 136352327729216) (lf 663569) (lf 663569)) (lf 11437260579666835849238) (lf 52232641470487) (lf 141303956250849)) (node (lf 4228128799) (lf 103916399665325) (lf 1008928926708908190) (lf 3350935)) (node (lf 88859811120685952352403462) (lf 4765294659) (lf 132506789388457) (lf 12080685108)) (node (lf 3288719403) (lf 1053955576194228418) (lf 131407411994799) (lf 16643981336)))) (node (node (node (node (lf 1335443) (lf 116560312827956) (lf 1335443) (lf 1335443)) (lf 8781505959783715651750) (lf 7449747535) (lf 9445818464107210014896)) (node (node (lf 117110136283283) (lf 16913170516) (lf 117110136283283) (lf 117110136283283)) (lf 66524279136281) (lf 5704851481) (lf 3178765)) (node (lf 87046200935750735069642768) (lf 4228341815) (lf 7181492323) (lf 3391845)) (node (lf 10920724715757726105608) (lf 117111747322053) (lf 1941613) (lf 13422878792))) (node (node (node (lf 1237127) (lf 123157516910646) (lf 1237127) (lf 1237127)) (lf 8855234388183685070992) (lf 62128917192783) (lf 140754200363192)) (node (node (lf 963857191810515078) (lf 125359358771296) (lf 963857191810515078) (lf 963857191810515078)) (lf 136901614297257) (lf 139103322218715) (lf 3277089)) (node (lf 29140078370853) (lf 1581121) (lf 129757741613220) (lf 3457393)) (node (lf 10994520702001000833058) (lf 118211393167559) (lf 139104396091597) (lf 12080783412))) (node (node (node (lf 1302673) (lf 131953878499386) (lf 1302673) (lf 1302673)) (lf 11363464594523139899412) (lf 5839151123) (lf 25636487262)) (node (node (lf 4093911069) (lf 136355146301546) (lf 4093911069) (lf 4093911069)) (lf 855787295844155546) (lf 6510338127) (lf 3473717)) (node (lf 8412526040113556504708) (lf 141300197728441) (lf 132506789404901) (lf 3219847)) (node (lf 7315365933) (lf 1044949476249747652) (lf 7449960551) (lf 12080021528))) (node (node (node (lf 1812111379) (lf 14631370824) (lf 1812111379) (lf 1812111379)) (lf 101717107859607) (lf 14430027926) (lf 1157563659344281824)) (node (lf 6375596055) (lf 139101174472885) (lf 12986944728738600452128) (lf 3522881)) (node (lf 100617059377319) (lf 5570617411) (lf 136905372803273) (lf 14362386518)) (node (lf 3154468903) (lf 7315497035) (lf 1080995317645164718) (lf 102265856147496)))) (node (node (node (node (lf 172037) (lf 125356405981236) (lf 172037) (lf 172037)) (lf 91880723694654925561987088) (lf 14027448523) (lf 9445818463007429755056)) (node (node (lf 7822230220957683957892) (lf 126458199326806) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 31339638497305) (lf 8120967193) (lf 3162383)) (node (lf 864779649745649808) (lf 4228309023) (lf 1876069) (lf 3359079)) (node (lf 101716168335525) (lf 7822338331541218279556) (lf 62129722662989) (lf 1785863))) (node (node (node (lf 756683911430455428) (lf 131953610063926) (lf 756683911430455428) (lf 756683911430455428)) (lf 3691421747) (lf 132505178595529) (lf 2072763)) (node (node (lf 1269787) (lf 136354475212896) (lf 1269787) (lf 1269787)) (lf 136902151184553) (lf 121510733455517) (lf 3408169)) (node (lf 99517145063587) (lf 11806208975238511067168) (lf 1612349146651181094) (lf 3391859)) (node (lf 129204227498147) (lf 127008023044291) (lf 9298240007368016167116) (lf 1785873))) (node (node (node (lf 1695879) (lf 116561118134336) (lf 1695879) (lf 1695879)) (lf 103366442524820) (lf 121510330671253) (lf 210014103650366)) (node (node (lf 12684861595) (lf 16913465464) (lf 12684861595) (lf 12684861595)) (lf 33539064504349) (lf 12913153249393488019486) (lf 3424567)) (node (lf 56627600613411) (lf 141300197695649) (lf 136905372803303) (lf 3408255)) (node (lf 15906218155) (lf 1044949476249747592) (lf 7449927759) (lf 13422362648))) (node (node (node (lf 10403094675) (lf 128656283091016) (lf 10403094675) (lf 10403094675)) (lf 855785096552431766) (lf 8120885333) (lf 3162371)) (node (lf 12819112095) (lf 139100905971869) (lf 123710025113761) (lf 3424585)) (node (lf 127005338427555) (lf 111063963566275) (lf 9150666052579048063176) (lf 15301910628)) (node (lf 7449468967) (lf 13758980293) (lf 1657386792662171696) (lf 117659019165736))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 128654135607336) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 16040468655) (lf 14832738501) (lf 132507057856721)) (node (node (lf 46732801122323) (lf 14631469140) (lf 46732801122323) (lf 46732801122323)) (lf 31339772813337) (lf 8120885321) (lf 3285391)) (node (lf 12819095703) (lf 9298023808193998979228) (lf 9445746397716005126304) (lf 3277151)) (node (lf 8486322021408760414342) (lf 55531042086981) (lf 9150666052578913616040) (lf 2064389))) (node (node (node (lf 1351813) (lf 16912908340) (lf 1351813) (lf 1351813)) (lf 132503030849705) (lf 14966972619) (lf 2039929)) (node (node (lf 47832447000599) (lf 15034171488) (lf 47832447000599) (lf 47832447000599)) (lf 66524816023577) (lf 14967070875) (lf 3326223)) (node (lf 11208532131) (lf 106115691372703) (lf 130307766132933) (lf 3391851)) (node (lf 101716705222793) (lf 1630279) (lf 130307900350669) (lf 15436144742))) (node (node (node (lf 1286289) (lf 116560715481146) (lf 1286289) (lf 1286289)) (lf 3959840803) (lf 132506252353737) (lf 17249050861)) (node (node (lf 120407060603027) (lf 136354743648356) (lf 120407060603027) (lf 120407060603027)) (lf 1531963) (lf 139103322218653) (lf 3211569)) (node (lf 99517413531813) (lf 106115691389105) (lf 128108608413863) (lf 3375481)) (node (lf 1053944579064430763) (lf 8486466157489704943750) (lf 1957999) (lf 15436226662))) (node (node (node (lf 139273) (lf 126456722931776) (lf 139273) (lf 139273)) (lf 11437260579666835947558) (lf 120960574849172) (lf 141304224686305)) (node (lf 14832345237) (lf 106115557187757) (lf 123710025162911) (lf 3277117)) (node (lf 56628540137507) (lf 9445602264933595480224) (lf 128108608430249) (lf 1089543)) (node (lf 15906218149) (lf 120410282221763) (lf 132507192058063) (lf 15301640216)))) (node (node (node (node (lf 1204359) (lf 102266661453876) (lf 1204359) (lf 1204359)) (lf 12819226791) (lf 1695823) (lf 141303419314353)) (node (node (lf 83418980732527781374738436) (lf 128657088397396) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 66524816023607) (lf 8120967253) (lf 3482023)) (node (lf 53330676293663) (lf 4362592311) (lf 7181475939) (lf 3490145)) (node (lf 26940786663461) (lf 117111747289283) (lf 13355938164155175485482) (lf 12080701492))) (node (node (node (lf 319495) (lf 116560447045686) (lf 319495) (lf 319495)) (lf 132504104607917) (lf 16040845519) (lf 140754200363192)) (node (node (lf 118209782145171) (lf 16107913328) (lf 118209782145171) (lf 118209782145171)) (lf 136901614297269) (lf 1567303803253391388) (lf 3195163)) (node (lf 1351717) (lf 864796144299327646) (lf 129757943210180) (lf 3375473)) (node (lf 8560118005452542083208) (lf 98530627489893313900199942) (lf 139104396091621) (lf 16643981319))) (node (node (node (lf 1679533) (lf 125356808634426) (lf 1679533) (lf 1679533)) (lf 11363464596172608782372) (lf 8855446076609772716176) (lf 141304224522429)) (node (node (lf 2214830107) (lf 136354877866086) (lf 2214830107) (lf 2214830107)) (lf 11584834534455804051482) (lf 9298167940976408625308) (lf 3375413)) (node (lf 6641602578041397330052) (lf 141300197744817) (lf 1071984270166769830) (lf 3473785)) (node (lf 3288703019) (lf 128106595147973) (lf 62129856897103) (lf 2064401))) (node (node (node (lf 1319057) (lf 16913006656) (lf 1319057) (lf 1319057)) (lf 11437260579116744491030) (lf 122609976533143) (lf 141303956250817)) (node (lf 6375612447) (lf 103916399665309) (lf 1008928926440472734) (lf 3375425)) (node (lf 96218610196643) (lf 5033730115) (lf 136904835899593) (lf 12483338298)) (node (lf 3288719399) (lf 1053962173398212802) (lf 1080995317913796814) (lf 2064408)))) (node (node (node (node (lf 1597587) (lf 117659824472116) (lf 1597587) (lf 1597587)) (lf 1450033) (lf 6375989323) (lf 8892402629997261095088)) (node (node (lf 117110136348821) (lf 14631485526) (lf 117110136348821) (lf 117110136348821)) (lf 35737953542185) (lf 8120868889) (lf 3195149)) (node (lf 123705863954589) (lf 4228341807) (lf 6913024067) (lf 3424613)) (node (lf 10920724719606218145800) (lf 125907840344261) (lf 62129722712165) (lf 14227767303))) (node (node (node (lf 1368199) (lf 125356540198966) (lf 1368199) (lf 1368199)) (lf 8855301943827497320592) (lf 62128917192781) (lf 140754200363192)) (node (node (lf 963870386419851398) (lf 126458870415456) (lf 963870386419851398) (lf 963870386419851398)) (lf 106115288703145) (lf 123709890977949) (lf 3211559)) (node (lf 55528894308389) (lf 35738221944865) (lf 1062977070777794724) (lf 3482023)) (node (lf 10994736874783114616866) (lf 127007486189767) (lf 139104396091565) (lf 12482723857))) (node (node (node (lf 1695889) (lf 136351925076026) (lf 1695889) (lf 1695889)) (lf 103916265447589) (lf 12470386349580669698066) (lf 25636487230)) (node (node (lf 4093878293) (lf 16913350762) (lf 4093878293) (lf 4093878293)) (lf 1548349) (lf 6510338079) (lf 3522869)) (node (lf 8412526040113757855876) (lf 106115557105825) (lf 136904835916005) (lf 3416479)) (node (lf 11879686315) (lf 936859236700815496) (lf 61030076833839) (lf 12214255640))) (node (node (node (lf 5570207763) (lf 123158724870216) (lf 5570207763) (lf 5570207763)) (lf 104465954168998) (lf 122060220711062) (lf 1157563659344281792)) (node (lf 6375858207) (lf 139101174472877) (lf 141302345490653) (lf 3547567)) (node (lf 127005338443943) (lf 13356277955) (lf 136905372803241) (lf 1785861)) (node (lf 4228243499) (lf 7315497029) (lf 1076488969238724782) (lf 105564391079976)))) (node (node (node (node (lf 303109) (lf 126455917625396) (lf 303109) (lf 303109)) (lf 91882494582086001678942224) (lf 14027448519) (lf 811091)) (node (node (lf 954862087519248516) (lf 128657222615126) (lf 954862087519248516) (lf 954862087519248516)) (lf 66524279119913) (lf 8120770585) (lf 3211535)) (node (lf 1008894837821505680) (lf 96111964126363120197550110) (lf 1603340847750594628) (lf 3408231)) (node (lf 128104447402149) (lf 8412634141899923931268) (lf 62129722662957) (lf 1785991))) (node (node (node (lf 900799099506311300) (lf 136351656640566) (lf 900799099506311300) (lf 900799099506311300)) (lf 3959857203) (lf 132506252353743) (lf 1925339)) (node (node (lf 1270031589472165906) (lf 16913268832) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 864792845495992488) (lf 123709890928845) (lf 3457321)) (node (lf 125905424130211) (lf 106115691421881) (lf 1612345298024710182) (lf 3424627)) (node (lf 102816082649251) (lf 127008023109831) (lf 9298240007368016167084) (lf 1786001))) (node (node (node (lf 1433759) (lf 117660629778496) (lf 1433759) (lf 1433759)) (lf 101167217803412) (lf 14765695172) (lf 210014103650366)) (node (lf 10805813397) (lf 35738221977645) (lf 123710025195735) (lf 3473719)) (node (lf 30239724216359) (lf 141300197630113) (lf 132506789404873) (lf 3441023)) (node (lf 11879686309) (lf 1044949476249731208) (lf 7449927727) (lf 14227767320))) (node (node (node (lf 10403111059) (lf 131954818023496) (lf 10403111059) (lf 10403111059)) (lf 104465886920854) (lf 5839167513) (lf 3195139)) (node (lf 14966595743) (lf 9298023808194401697964) (lf 123709890896033) (lf 3162443)) (node (lf 127005875298467) (lf 1613893) (lf 9150666052579048063144) (lf 15436128358)) (node (lf 7449600047) (lf 15906480331) (lf 1657386792661942320) (lf 14631108648))))) (node (node (node (node (node (lf 1204357) (lf 136350717116456) (lf 1204357) (lf 1204357)) (lf 11745452199) (lf 15906480325) (lf 141303419347153)) (node (node (lf 29139004497941) (lf 123159530176596) (lf 29139004497941) (lf 29139004497941)) (lf 66524279136309) (lf 5839069209) (lf 3350935)) (node (lf 14966579351) (lf 1564735) (lf 1153045214564843680) (lf 3318163)) (node (lf 8486322024707362447494) (lf 97926090784102505085681668) (lf 1925227) (lf 2064517))) (node (node (node (lf 1613957) (lf 102266795671606) (lf 1613957) (lf 1613957)) (lf 132504104607919) (lf 16040714443) (lf 25233924152)) (node (node (lf 47832446984211) (lf 15302606948) (lf 47832446984211) (lf 47832446984211)) (lf 66524279021593) (lf 14698504347) (lf 3178773)) (node (lf 11476967587) (lf 105015911309487) (lf 130307766132901) (lf 3441003)) (node (lf 6789194545579406164104) (lf 56630687899719) (lf 130307900350637) (lf 15704580202))) (node (node (node (lf 1679505) (lf 117660227125306) (lf 1679505) (lf 1679505)) (lf 3959840787) (lf 8265082710607389065360) (lf 17249050845)) (node (node (lf 120407194820755) (lf 16913301604) (lf 120407194820755) (lf 120407194820755)) (lf 34638710399019) (lf 139103053717709) (lf 3244337)) (node (lf 125905692598437) (lf 106115691389089) (lf 131407143297191) (lf 3408249)) (node (lf 1053944578930204834) (lf 1646665) (lf 62129856929895) (lf 16107044881))) (node (node (node (lf 270353) (lf 128655746220096) (lf 270353) (lf 270353)) (lf 11437260579666835947542) (lf 1761367) (lf 141304224686273)) (node (lf 14832607389) (lf 106115557187741) (lf 122610245099727) (lf 3277119)) (node (lf 56628540203047) (lf 9445602264933327044768) (lf 136905372803301) (lf 1089560)) (node (lf 15906349229) (lf 120410416439491) (lf 132507192058031) (lf 15435874328)))) (node (node (node (node (lf 1335431) (lf 105565196386356) (lf 1335431) (lf 1335431)) (lf 16040452263) (lf 5436465223) (lf 132506789224625)) (node (node (lf 99516339626131) (lf 131955623329876) (lf 99516339626131) (lf 99516339626131)) (lf 31339772715033) (lf 6510256153) (lf 3547567)) (node (lf 53330676293661) (lf 4362592303) (lf 6778806339) (lf 3514795)) (node (lf 31338833174565) (lf 125907840311491) (lf 16040960235) (lf 12483354682))) (node (node (node (lf 581639) (lf 117659958689846) (lf 581639) (lf 581639)) (lf 132504104607913) (lf 8781650092566125297862) (lf 17181909176)) (node (node (lf 118209782210711) (lf 16644784248) (lf 118209782210711) (lf 118209782210711)) (lf 106115288719529) (lf 123709890978005) (lf 3244315)) (node (lf 29139809902627) (lf 864796144299262110) (lf 129757943210148) (lf 3408241)) (node (lf 8560118009301034123400) (lf 118210990497987) (lf 132507057823949) (lf 2064391))) (node (node (node (lf 918828892453732484) (lf 126456320278586) (lf 918828892453732484) (lf 918828892453732484)) (lf 11363464596172608782356) (lf 5839167571) (lf 1153060608667254972)) (node (node (lf 1946378261) (lf 16913317990) (lf 1946378261) (lf 1946378261)) (lf 11584834534455803985946) (lf 1826911) (lf 3391797)) (node (lf 8412490009117514285188) (lf 141300197744801) (lf 127558852591782) (lf 3539321)) (node (lf 3288703013) (lf 128107132035269) (lf 7584211023) (lf 2064529))) (node (node (node (lf 1450129) (lf 116561655005256) (lf 1450129) (lf 1450129)) (lf 105015777091751) (lf 14899929286) (lf 141303956119745)) (node (lf 2080595991) (lf 106115557138605) (lf 1004422578034032798) (lf 3408193)) (node (lf 100616656707747) (lf 5570601027) (lf 136904835899561) (lf 13422862408)) (node (lf 4228259887) (lf 1679437) (lf 1080995317913796782) (lf 98967321215016)))) (node (node (node (node (lf 1597603) (lf 14631206964) (lf 1597603) (lf 1597603)) (lf 62125695688745) (lf 6375989319) (lf 9445818464107209818288)) (node (node (lf 810733704834072708) (lf 123159664394326) (lf 810733704834072708) (lf 810733704834072708)) (lf 35737953542169) (lf 8120967241) (lf 3260685)) (node (lf 123708011454623) (lf 4228341791) (lf 6913024035) (lf 3457381)) (node (lf 10920724719606218129416) (lf 125908377215173) (lf 59930565189709) (lf 14228185172))) (node (node (node (lf 1630343) (lf 126456051843126) (lf 1630343) (lf 1630343)) (lf 8855301943827497287824) (lf 62128917192777) (lf 2072811)) (node (node (lf 18143619768341) (lf 128657893703776) (lf 18143619768341) (lf 18143619768341)) (lf 136902151184565) (lf 121510733455565) (lf 3227943)) (node (lf 55528894341157) (lf 11806208975238779568176) (lf 1892455) (lf 3539313)) (node (lf 96218878664867) (lf 127008023060679) (lf 139104127590605) (lf 12885426193))) (node (node (node (lf 1302663) (lf 16912957498) (lf 1302663) (lf 1302663)) (lf 101716973625493) (lf 1744981) (lf 25636356158)) (node (node (lf 10805813403) (lf 136355548954736) (lf 10805813403) (lf 10805813403)) (lf 35738222026805) (lf 6376054863) (lf 3359031)) (node (lf 1368103) (lf 141300197728417) (lf 128108608659657) (lf 3359103)) (node (lf 11611234469) (lf 8560226109437932765320) (lf 7449960527) (lf 12482723864))) (node (node (node (lf 1812127763) (lf 125357748158536) (lf 1812127763) (lf 1812127763)) (lf 104465954168982) (lf 6510272597) (lf 1157563659344150720)) (node (lf 10805829787) (lf 139101174472861) (lf 123710025212065) (lf 3178821)) (node (lf 127005875314855) (lf 13624713411) (lf 132506789159081) (lf 1785989)) (node (lf 7449468971) (lf 7315628109) (lf 1974385) (lf 109962437656616)))) (node (node (node (node (lf 565253) (lf 128654940913716) (lf 565253) (lf 565253)) (lf 91882494649641645491191824) (lf 14966989007) (lf 811059)) (node (node (lf 1237015) (lf 131955757547606) (lf 1237015) (lf 1237015)) (lf 66524279119897) (lf 14967087323) (lf 3244303)) (node (lf 2617548835) (lf 106115691405487) (lf 1603340847750594596) (lf 3424615)) (node (lf 128104984289447) (lf 8412670170696942895236) (lf 13429734148749316948012) (lf 15033171975))) (node (node (node (lf 368669) (lf 16912924726) (lf 368669) (lf 368669)) (lf 3557187619) (lf 123709085556937) (lf 1925307)) (node (node (lf 87421711769747) (lf 126459138850916) (lf 87421711769747) (lf 87421711769747)) (lf 1116994424628740264) (lf 139103322218709) (lf 3522857)) (node (lf 99517413499043) (lf 106115691421873) (lf 1612349146650951718) (lf 3473779)) (node (lf 129204361715875) (lf 7896134315035445444742) (lf 8855504637150434525356) (lf 15033171985))) (node (node (node (lf 1695903) (lf 14631305280) (lf 1695903) (lf 1695903)) (lf 103366241058964) (lf 14765695124) (lf 141304224751857)) (node (lf 12684894365) (lf 35738221977629) (lf 123710025195727) (lf 3522871)) (node (lf 56628003282983) (lf 7121298999747529801888) (lf 132506789404841) (lf 3473791)) (node (lf 12685025453) (lf 1663051) (lf 132507192090855) (lf 14362001432))) (node (node (node (lf 84672462880915) (lf 136352864600136) (lf 84672462880915) (lf 84672462880915)) (lf 1515577) (lf 6510272585) (lf 3219847)) (node (lf 10671579287) (lf 9298023808194401697948) (lf 1153045214564942032) (lf 3195211)) (node (lf 127005875364007) (lf 55530236715075) (lf 8855486620552901755048) (lf 15704563818)) (node (lf 11879702699) (lf 14027432133) (lf 141303419363565) (lf 123156577386536))))))
set_option maxRecDepth 524288 in
private def p2438096 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c7a531c7ff1172212c10c830b066d29861df841d0856185252fc4c9098e013a52ec4c3098a013a52dc109065d296612e825901c60262486c90d14af009c2984a558512090c184826494a715d4504473b8e76188a528c13d0a5d290e0b08a430a71293e2d688a6931b00d44c64a4d8046009c230479d8f3a018a525c23d0476209a524c50b0a1a23224a7c3a70c46253c29c469b8ea21a6a523c37707d526ee29c89bb0a39291611e824c9487240c13247158e961c52520c7bd0c721f3a51dca3b0ebd28fe336898a947b19b44c246fb8e961bea37ac5130ba6278a36fc6f50dbd28ee3908538947305240d34911847a0b5c4884a37802a0eec0588474946b284c3294a3382e2152a39ac5550a951cce39a8732946305242ac8530945f0c2c32a4a2d874e265a515c595140128a62b4861a8d3f1a7c0284a278aa614b2512c5c50c2d1c3e50a82668e1b1c3c3864a23874a14f23abc2990c4d01562fc80538eae1d6439640458f9e011402a8053097212fc2754a218b8e13be2898538808f020402344cb8126097a023c37d08c10116023804509de127c2654a1f8b26147250ec3b70ac20f6a50dc08904a1278e0b0853a89df278c2774a1982c2188c29d894f929e1cea50bc265142b1d7436dc74b0db5284e3ae8a118e961c7a488c135049a24f448844ef80aa014c24f84ee832b08640ca4a0f843217ea506c5c90ca5282e2e28652936314342ca85c91362147a504c2b90c59281e482851e940b05f42a84a0382fa153a500c50d0a3d1bce3b183390d1f1a3c37949ff8ba614e24fec5c913f7134432949f9861a0992381c5c9060e1952342c2ad04b112b602186970d0a1c0c25649f7814a0c2413349f58cca193a29ec1610a7927ce132891f0db527c628689ef8b2a147233ec7530cf923e621b85c90bf119fe33f838111f123de47b805093db08ec13343f38b1a162c1f983e093d7174c4e04087810e093a4f4c5d30a75279e16b833893cb055c29d46938d26010a4f1c4dd0f792786044824e85ff0ddc1fd83a085fb0bfc02482fc8d231a443ab88ee9337110c4cd49df82ee06ba4a2c2f71289277620183ff0a59276e2f3817b0a952766157827493af046426285028d9f0ef436740c1818212a24eac4050735274e00b83bb0a92153c2f3818093a310141d049cf8c7222ba4e6c2f304b5272e1da85489393138c27f49c786ae0962367c5e50a911a2636786890e8e189a4e2c5c51301270e25f839708c927061868654928f172c4a349bf861a195a4dec6b9032526ee38d87109373014418e86a10e561b9a4dbc4310a0926d62898949874e14e2209c41108251a9615a89488d0f014434386a493671a84342870509b526c64d18652935f09fc31749ad86ea0f024d5c2ad0c6126a62d7804e8d7f1a3c35f49a78bb6194a4d2c657134724dc38849a1803e0074497499f872e14b24cec5b30b6a0374027499b8b5e186a4bec5b312f926662e589978a1614e24cac50b0b9614ea4c9c1770a9526462688656931f0edc2a4470b926e1c2a4c6c20d00c5262e2ad862a93130ab4317498793061bba209c4130ca5261615b862e9287250c31349838eaa1b3a4c0c9750ca525fe26e84708e271d54389497d8b6a013a49dc6270b9624ea48fc91f0ca925ee2b9862a8e930e4c22e46d78dae1d64376468b8d161d224bcc9750cad25de32a89758eae1a444b9c7450c4d25c63a4874b0de125be34587490c4d25b62bc893e92d7195c20c86548d5b1d4c356496792ce1b324b4c9390cad259e34887570cad25963a687210a751af615682768d1b1a3435e49638c461b343ac873892c30e3422e495f8b72013a4aec2bb0c59256e337862a92b305dc13c495789ca11c24aac5550c61254e15b862c92a31dd431c8784929f1a2438e494d855209da4a5c4e908e9252611783688dab1a3c36a49478d221d5c32a494585ea013a4a1c7470eaa1b3c1284941855609e249fc2b90c6124f638b86d29277195449cc745126f1d643ab493582920962499c71b0e8924c63a4874b0e6124be28585208d6f1d0c35b492d856218b2495c01d00360942494c2b10c5d249e1db8472924b15a41cb83dc8d3b0144490869c9247155431549218cfe1ab405e491f8e961d7248ec2b7123719b43164919876e153a37cc7430df1245e1568278922b156c489c66b0c551c6e3ac871a92230e0c29046fd85de013a05bc23b0eae1d74348868b0d9a1bb436d824f067202dc13346f78dfa1d4437b490f8a6214bc20385b1009d2436298852f080e0e6a484c42b1211242e28685950b1524261088062920f14342c646b98e361d6435c49058e261d543a349038dba1c8639a872082cf05940b388eb91d6001238bc68d0e2d2406052826691ff058413248fd88de237247dc6890d9e093a47cc67d000919ee00281370cf523de34e8695808619fc34a48f58b8e14ea33dc0430cf61d4434948f384ca23c63a285ab8eb21b5a2d4c5ab0b52013a477c3130ca923b61db846e91d7014433e87530d3923a634e805091c305dc2a748df91be2384474814910520a8c3f848e991c20a4414681490fe9239e46e845d072e23964728897092e21c2472c481090a21d2471c82b090a20ba470c27f04b2237e46f88290532202a46fc287051a203a46ec8dd11be220c240888691bf123423d889691bb224445084771175) (q (ReplayFast.packedGroup 6 0x1d743b18a110d1e2b8442e830b05ae0a5419b82190d5d2b861998637113a18ac2aa856d113621c43d3849902c22afc4174adf88fe21cc56ec56d0c552b6e10c8295066d2b662aa856d10f11abe44f86a98ace18aa066c24f059a2a7419c80cd00e603a405e801b0d521aba56bc31304cd2b5628985d30dc21d6c3294ad38f320ac44344ad18c6e21ea567cacb0b962b3631b88d0959718dc4644ac98aaa1522563c0051162205c5538ac711421fec14e89751567194c2e28637113a28342e9889f1566226a563c8a5090222ba55ac6530b8a114450685d311ae2334559c5ad0aa614b43088549072e0e6420e8446800b229c55a8005156622c2562c51f11d2165c34a4ab3902e2a9c11e8ab30eea1e6c3dd87fd115e04d414e86ab0e8e1d1431b8713130624dc455851f049a2b0e32b86530bae165c2cc82db11ef0c5c18a88f68d570a7431344518c6e234a002caa7112a115c3ba879b0ffa205c4588967026a08f442f863711561434560875d0da21b6c351845108a62b0c4188313050609941338a4504a2056405282db003600143554ac39252217a560c78d0ca6283441885d3115a0ac4454855b0c592afe31782b10fb12af6189863710712aee2b0862a8f3b1ef43ce46d784321b5a55cc23d0dc12ad655a8884956f1b843ad4ab5914a11dc44a4ab38a1a2ac631b88aa92cf0c2c4b3873e955f2abc15182990fdd2abe3fa829d101d2ab6185885e95571d743458aa98c4e1fc63f88291053a202a3f8c7ef050e1fc239fc2d70e7d2a9e45284d111292a961218264954711841ba8472886b107c21483da886710d421988f6953f0254178825a94d729ac3f882a70fa929ae14982910fa129861538039032d295e07e811c946f082c107812a93d305ec2a847b1806e00cc23943ed884a0fb23d5c11109e51e9e28989e88f271e8c3c947a586160c4c41447a38cae1e3453547998f1a20ec50688388f2f171c2c44793908226fc413478f8a1a1472012c02514ad1e3618986568f170174276478180b6015c276477f820e02ca3bdc77b0efe125c24e87e28eff21d424d87da8ef722ec3f5849910fd1d563ac87548ee71dcc3f8828b0fa11dce15082890fa91dbe459849b0fc91db63f080a510611d663ac889709121f8a3b5c46101ca11723b4c0ad04ed1d66240849b0fbd1d2e009874a8eab22ec45084830fd51d4e02580c88ea300dc01a85508e97024c3a1c25d04b6078c0a747418ac218c239fc23d052a04d412646d784860c24144816104ca1b5c19b40198f02006239ec7730e851cee3b887408e731e1c39f472b8efe1cf2383c76f0e751c063b587388dd71df439541ff8ef61c1a037c7690e01018e3b686ea806307fc0374021804200c201ec021007900460088062801f003c031400d801a018a00cc7ab00311d0e3cc80188e831e5c00c473f8f62006239ec7a700311cee3c980188e731e3400c472b8f4a0062383c7a300311c063c580188dd71e3c00c405980b2006202bc057003100de01b8018806b00d400c405b80b60062019c0330031010e375804280a31c1c02846978e561a5a341c72b0d05001639580048d031d0c34046a98e861aa2124c75304911bfe3a986fe8d831d4c36044558ea21152351c74b0d451b863aa873a8d971d5437046a18eb21a82311c7410c451a8e39e86228d431ce431146998e7e188a22ac70108a90926365824880a31a8c02846978d420142021c69900851a0e34b8042800b1a0c00246818d02001205bc285016d26ee28589ba93a700444e94167805a059a4ebc03714c125760088a3691cf189447343ad8b8e26d210fc56f12b9087633489d6822701a410f408d80d20872033c0670225006e00d808c843701a410d4169805a05a20b5c02d02d50e1e01783ac803f007c1c349d58ada18c2037c06f153d26b601b89ac93a3009c4ea444d804e27421e2c03707890efe01b83be878700dc1e143c1806e0f021cfc027073d112e038844c888f01c4223444980e2112a11cc0710891025e01180968133008c04c409b8046026a119c06f046508c60378230846f01bc11b411b80de08e201dc06d023500c6018803a807b00c401e411d80da0472484c037121102c601980b0816700cc05940b5806602d20c3c035030d060601a81808737009c1cd409d8046027211ac06f046905560128154830b00d40c24189806a06220c1c03503050e8601383a0873b009c1ce43a3804e0e8a0a9c02502a5053e012814e82a300940a8414d804a0532523c3fb148d0bfe01382fe954315bc3184a9f83aa08d254ec111052e0ce2182c04d06092a6e02986549533125c4374a97876611ba54ac28512012a4e1ba854e95231d1449b8a0c8da31d2c3684725828e14ba34dc7550e4907f634d805083f707f40fd8264936726cc0284055886e01544fd4a8f874a11ba546c11906c919f633e80049517172c4fd4a898102093a0b2c1650a2e14ea543c5d30ca52a161d784729507100c1ea4a81899e11ba53fc287102529f62ba862c94f715bc3164a798af218c253bc4e308dd29d633884450c3126a61ca852c8b7b16c44d445bb8b7601342de4a7382ee09d2538c637111929be1218313059929b6477865514d70c2c4144a6982fa09f2533c04b009216fa196c105021211c2195c32d00ba0caa532c05511dd28ee30f8a3b0ca9247e29f871f923e) (ReplayFast.packedGroup 6 0x9600280250c7222f2012c02515d62bce24787ec95e32b241dd890c95df159c2aa88d9119e2ace2e5816115661952094c12903812bb636c875b04ce115432b4aeb8c72001256cc2d715b12ba614f87d095cf2b940be847509ce2b42572c17d077a2b42571c029005a064a032c06500d2065a10bc5fb0bf2085c2194ad981122a7456ac987049d2b1e11e82db0116093a012c005004a18e45634ad381fa0d92568c011001a00d2563c8db158b126c3f642d18d5a1b040da82d100e602f23c3c5c50f0e28342e98ac511b2233c04885530a9614c40be839100692b163e78787141a174c46c88cf0b7a2b0e2a9852e957f18f446a458b8a1a165c2c545d98a1a176456244d3826a1a2452240e9826a148a012c0050c72224c40480e9004a133c26a84d309a2228c31584710c5e027c55f8ac3118e159c2aa88d9119e172c32a88ef061620fc158886c958718bc07487850f9a1ebc11e8135158621b415887ed107e0c4c47782670db2260c02382510a1e144428580830cfa233c474855b0ba22362561c30b0e7e0b5c4c186ef153a1fb255fc23d0eba033436d886d05622b5c41f4025901200944638abf0ca62b1c2b38555158323642e588ce957f1d7c3998abe819b1d8c347875b0d961d74368823d06160b5c0664abf8c5618bc2b3856d0aaa236444088cf086e2b7c2e5883f0bfa0ac410c886c81d30a6c3f640259012224c31280e9004a1fb44678abb157b12644404a9180e6033c34ec1f70d39001600288a4949b145428b88ea9363177c2a446bb8b9223ba002c0050d751ca614e8133847a04ca369c25108b3187422c85208d77221424787e08b3f18ac55f87e50faa155456f87e6800b00144524455899e114604f8470800b001440b436f86160a8c4bc4005800a01d2021c59f00861ca203acab1116100964b38adf004a236c4368929107d0096228850b12ce04d411e862f04fe011c3ad8657157a0ac43e240058ffa00940028075116103a64b3886d026a1e143e687af1362236407488db131618bc46782b115c503a609a850d053a189c3a387450e26260c49b851f1586291203ac23d00ea03a426788a7115e143409a846f0c5e0e9413f80470e3a1cbc4ff88a911da262c43988ad0b2a23e2074c075114e04d44d8836f0d761d6c32985d308aa03a455d897b119503a646b80e9119911564b386530ba611542eb8657062a0c5c09a850d0b0e293436987170a3e16645608a90949b115432985c50cae0c5418b823d148a094416c80811522117c52684610c5e13242638a4114be0e741ba8aa308de041c275841f15a6262c4be8617045a2192548c7ad0f9221fc3f5805100721b24089819686df01d4453836f08ab09fc14d862f0fd50dbe09a850d047a011a03ac23d08ae119c14e88a70eea1eec28681350c4e1d1c38989830dc2147c290824d04a201d42cb859906de0b6c22a869281d3157455340478e26260c290804704a100964528025099e03a400287fd102e22c4457829d0c6e22ac54888ed1152174c28986270e9a1c8454785389523125c439487d82be056c475440d85ae093a012c0e9000a103445e87ff1176206431b829d116e009445a87c18ba62602012c87d12ea1f0432b8653141a0c2c2e288b910c2263c012487d8aa6189c54888b8881b03a400288b1102e103443e875d0d16284456887cb08a2174c2898539074a11bc239810709d61dec010841f072e0f52568c62709360a743e8487d8ca6174c55847c58c6e219a206c87d081a0c2c32b875d0ec61b44345868f0eae0b5c4038acf052a16b4522812d0a5d103643e840d154e1dea206ca4d047a233440187c5081a125c14e875d10f21b441cb845d08c2297c04085b904a204b429a4aa791da249c4c7842d020e13aa012c0250b5a1b3c296877d0732186c4a2822d14be193a0a6c5310a5a07940a6477d93ba111a206c6530b8a1df43e28865154e16b43088613045a297c4ee840c959f201c56d88d6956b086419b487d90fa2b2c2ab8ad1092e114243ec87d0eba1a2c55a85570ef52ad646686ab100521f655a8a0d092e2b3c2a9855710f92b3e553856910f110364a2864e83d711743278399128904ce16c8133049903a600288b10c5615542b3862f01d2133c23783a5115a22a42e586371156144c29c87210ebe1954477830b10620ac442f40e98c5615b42aa85670c5e03a43f78819104220744088aa70b9610dc3ae875f14221ccc2fe8219101e18dc158881f0dea202a074c62b0aaa159c31780e915ca2b8455340e9847a18bc13f862b0ada15542b38aa70eba1d6c3b186d114221b2c347892b0c6e2b6457385d315aa144c3d38539005a0e942378473020e13ac2068acf06160b5c1278a4505960b3419b811f03d60ce4034807506e603a44754acf8c5e2ba456f8acf09322afc3ea4ae98fee12643e84ae790f612643f44ad98aaa2b6424c87e695cb09fc16287ff116a2b7c41982b110c20b5c5314acf90b20ac44154aa78ca62b3c50685d3119500160028aa711612b1e32b878d061620fc496886c954f237444a88170c6e2a9c11e86af157622142278477116e2b5445a4ac18cae2b0455646af8d5e221c23c88748d5f11dc23f886e800b001456386af11612b8e56f883e95c31a3c3b14adf8f1a0c4c141816115651abe35788169567285455246af914a2a9c56f87fb1566))) (q (ReplayFast.packedGroup 6 0x17142e585cf11d213cc467406581061acc03289ce84a708f416d8252810f0e142cd80e880cb08f414e86270e8e1d343a2871313061a3449b892b0cae194c50685c50b96173c3e38a7108f6021c3f2813500ca094422c808515c6091456b40838d66273c14d86270e8e1d343a2871313061a3449b86570ca628342e285cb0b9e1f1c0418489010e12544444087962a2c2456540838536021c11e892b026604d4032825101121e5456b808311ed1f1e11e84bf15ee1f1c548c13515fe09423e3c63711811f1646c87ad8c7222b2033c23d0d66019c56786750f921ea63e287ad0f9208f446b87a90f8e21a418582d70c4e1d1c3a289830d9624dc12782cd059625ac32a80f115211f163e48aed165221ac3138745126e1f12594c30b156a2b8432b4aed91ae0dbc4344acf8cd22afe44088db0e1312743f640678d662bb4384867500ce1f2614e829510d5019e55f80670caa1d743b1868b0d1e189c56740679652019a3d6cabf1656189c3d687c910d62b3c16b812f8de21bbc37686d10d9624dc0998a45059a04bc1654b2b8e8a24dc32a8b298b922c7a55ac2d715692c9625f8af6962b18dc44e4b0d90be1cfc4534abf8616270e31c885e80cf08f427888d70f521f1c434829d06160b5c4e186270e8e1d143a789830d9624dc347824f059a0b2c4b586550672034407881f700cd270e46b829d10d20b5c26988c3047a189c3a38983049e2afc04089c3111d1c2633488db11b212b43a3874d0e8a24dc209c4130caa172446a86878c7a22c2209c7ed0ca20c5418b89830e421ccc14e87cd0f5e08f42788b0d119e104c34387090912136a209c413082e22c42fe89990a7e231c0c68b1104a202244494b0d899e12245864b11895e2bda586c8ed11452bb657686570eba1d8c345868f095a19a43558acf90d60b5c5674aed86162bb43ae868b095a19a44358b03955e189a576c30b15da2ccc4364aed8ca6171433487af0f9a236c46c829d0b96173c31388cf15ae1d1c279c7ed13061c4c14e87850f9a1ebc11e84f30106231c2448b091145020e09a859b04a2147c041867c95b7156c3184a63854e1f4a3dfc2a102220cea3cfc16115491ace00285198a32209228bc51702b614ea2ecc37707f60e7228cc639102d06d628c8680817312e422f4005800a176405c81b51179019e3598066836b1ffc3df879f047a0b14331865f10c222e418582d7052a298c37886ef0dda1b4436589370266291416682cb0cae04be4b58655025e03c40fb88e90b9206d256cc52f0a6615b41cd4abf85362782556c98315d910ce237847108be01e4597406b80d610ca3b0c29715b102e605c82d19622202205cc5d9000a02e4168870d95e6224a358c561131d0b4611e86630cbe18e4456885f06160b5c14a8219066e1bc437786ed0da21b2c49b824f148a04cc16686570caa25ac067812f01e217442e4879b0f760b4447440cd886e17f205cc0b9019a22c2279c29b010e04cc34a44d58616085e16b8ada819b03343f0410b8616195a066c0050bb2198c06687630d1e2c6442f40cd8536197c33180cd047a195c32a896b09aa1e6c3dd885f115a0b5c58c8b150ba21bc434b86d10d62021c1278083017903363318aac8173176422b8005017218e4085875d0eb6033436d886d0fda08f414d8217107e099c132809f014a058445188cf124e2af210bc2b10536085c55e43f7874a11bc45142178e8227544678b25118d042e3f6865709aa25ac32a87cd0f5e08f414d810b11b219b443682d716322c5437886ef0da21b2c043824f16060b2a085c5c9157d02e605c829b161902e600285d916561d84386875f0e661d74368830b062618e4436866d1652236405c84cf09a22cc43f640b98fda0c2c43687cd0f5e04cc11e892b062a0c5c1838457010e10cc59a85fd042e08541fb84f3021602e41af82d5049d2cd62e588cf0e822af2595c30b16561f6433187ec966721a43e2ca0d0f892cae18583131656133c2688651166221b4536885d097211c423780ad165d2cc63318b29107e228c238846f0c6202b459784bb012e11841e68abc965f117c22e8b1b012e0dd4254804b0c7a2cb621183ea96572cac31c886c965719b433188d9141a2afa594c2b10cc620fa575caeb11212c9e14e8ae896330c2c54ec2d7153912b635588da819b0a5406643f787ee12b22eccb191615040e081807e8baf175c2ec47878102094409681350f0e231a592c1350a16011a359c6970d652c8e0bf85509643283458fc63915612c760bc82749637036403d809696332c4c58bc9cf11b52c5611e82d7153a0b3436586ee9627126c58748f182c2189c4788aa4962318e43fe4b0f8fc22c3631c87ec8bb304d42ec4b0b917a18e44524b098aae263a34ec23d049e0b34165808501e21a72583c639101106d636081b4810f08f416d808695b308f456c4ad7862e0c5447448f384862b5a3d9c81909361f4a167c2cb059e091c05e470182c223cc31340ef8f660034008800f0e0101de077807701791b8e36886e2960b1a24127401b80e6006a581c0830d392c06116861a95ff020422f4afd8562275257dc3970a692be61cb877a95ef0e5c22e4af587221172129c08b04a52bae246848f0fd518ce3908698804b15cc3194005800a009431c88248cff15744c742458cfa1a8429082450cfd19f6288850f0cf9) (q (ReplayFast.packedGroup 6 0x146e249887e89a70a7426944d7887a2722259c63d08b3291c254431788e610a44d642f7893a121c4504191893a21ba011c02b0d66008c0c8866b062620fc185892910d90916128893d125d064618583130c72135a0b5c6050a1100a61cc8a26804f12cc3de877714b9008e01586b300462c5c01484950fda0a7416a849509a6009c3f2404588861422013c665008a12541858027098612cc42f87671289009e11e829d061618e442f86270cca16b402282d50e8e1d144c18937049a04b42998027128a110c27f8509099e0d54512865280530a7401484d3092a1fb40b587e4805300a4089c4950fd900a62fb8313062a0c2c16c8191053a08f428d81350c4e1d1c3a687450e26260c346892b04a200a40428459048a1b8435a86c50a22142c0894191959605ae33285ad0c9e125425987e080470c2c189830700561acc01187830f96236c448883d10d6199425f845f02d6251417b84430a120d4414a827682d71994327819112f9008e01586b302d61ea414e823d0d120a7411e8023026a189c3a3898304a202043dd823d13061a8c128402385aa133c01187cf118e1fb40108317093a2202011c665097e008c3dd80450a062674327416b82d613ce27987cc82d70a741858313060e00ac359816b09a61c5c44987b90ee220b442d88890cca16b431b876505ea251452e84430a1213fc1a8835504ea266c30b8543041e10b42fa47658cca193c52e822d06ca13f44e286168e2f0a7411e86b30d131a2414e823d0c4e1d1c4c1824f0d4702040ae88b08d1312fc22f80811609175e1168616862f1114492416b853a0c2c183823d05aa0c5c2eb896f02d5175e14e868912550c5e3b287890f5e1e543c88665097e193c4be845f032303741b286090a1105ae14e86270e8e260c389831305aa05ac3ee875d0ca60b6416d829d062e08f433e87170bae1a8c0c88787107d1c5e58f87ec82d70a7431387a90e2e1ea433e874713060b5414e823d04a204d424e816b032319943278639149d05ae45888c716222202089c16b022606423d4c19711251c5e04086a388be19f625f84af1161167e33784fe89af217c0c68830852b01e404b418d8cde24a2053c627115d019e02f80b2805700ac1684065852e2782015c065047a1acc0c6802b014e1ebc3e688d910da0c2c16b829500cd029e3d686610c7226bc05389830dde217c0acc30b1569029e330885f161a0c2c55a89230dda251c454402b8cde00ac46c8159118e04d405388a30cde133c11e892912b618bc41f87ed04fe0c4c26b8aad04a1135e0408089112611bc235c45f08c212f410ec3cd036b0dd41ce40a79162135c26c866f02b2231c3c287cd0f5e08f4494883f06260a0c0da86cd0b5624dc13385d1014d06d609a823d04a202040ae889301121fb20aec4af08bd05664948923107e233c1898283156500ae3d6823d005608743ae87150da205642098aca82b318dc2cf40a791d211ac053867d0d4100ae337892900560a0c0f6402b8cde248c2678929047a08743ae86d10db624ac01581590626099c552809f02c211c444d41598cde24a40f6402b8db6136426b84f3163e07b41898267154a00ac23580a702ba056434f81b50d4508763378929163e172447781ed8c7220c20c6c0650d6607b40c688d9058e21b20c6c21d03190b1e14a8b28843b1984317827f1652270a0c6c66110d20c2c16b829512ce195c461875d0ec61b44508868f148a0cdc0c6862b0aaa232c3d38acc83db019435987c503da087446381350cde08f4494883f06260a0c3c68adf0eba233c36886db157609441338081013e1fb404480a51126228c22f8461154612f41ce421d8cde24a441f831305062bbc31541ed83da18dc10e875d0e2a1b4436d86370cde08f449482c70b3e104c44c87e5106a0a6c1898267013e1a664bf88a68b3f19bc49488c110721fa409a828304a2020404487bb11190b1e4948333047a0b1c209883506260a0c13380a50b3d104e09a8a2a858f24a411e883906260a0c13380a50fd1087633789290f3107b631c866f03da24a44548adf106107b63378922825f194c50685cb1191019603282d080e313942718ad080db27c44d18a0c80cb01943e481ed0f9208f43d44067825e2ad2032c06500ce1f1455f86b300da01c44e741eb8e2e1a62038c4cf053a189c3a2893703d601c458f85c90caa23bc1638899106a087443b84911111087610e87bb08e202b404b42c7853a189c3a3869b09a60b1c4854029805200b43d08135032501c603884130c721244442407188ae008c2678a4100e1174618a84ef8ba21952038c071043a12b62db895e882718e443941eb8c7212144394071897e07aa036c413139d01160228a908047008c0138771097e1192022c06d00e201142844413853a189c3a28937164107b646c886d095a0c2c4b88ab480cb01943e28b170d660a7431387470e9a1d1449b84130d6607b42774acb8c72229a277c29d0c4e1d3439084cf09de1f1a548c06d00e2141a538c6390eed13be31b86391156172423783a5076e13bc45447c78c7222523ddc4bf08bd07b623d81ec8f3718e43cd45cf8b921952279c6390f7507b614e86270e8e260c11e81ed032e12fc31c8a91114d07b659281978c722212041c197032607b408940658f8a01943d787cd11b612b43a38745126e195c3298317062a) (ReplayFast.packedGroup 6 0x2b32003ca41000d1e26520878880e3290403846a394821a8a256ca410959169e52085a69473290451c4a279482289a007ca41001d0036520800c802329040084a25948228922deca410b7925f6520897c928b29044a2490f9482243a010ca41004100f6520803c92132904484404f9482013a2d4ca410b512e662d08590972f290425d84b7009d2e560f2825e972710a42168a04972329040a487710a62101c55f4b8f851a189a434c30d10d12e364198161116910062818507080208e25c5c66b12f52b3e5208ace95e3290413c854f15e2152a5c4c471170f01e40584b85841e06025c1ca41097a1304027465b8cb6284c59b40639482003c006801100c5070610481c0970329041cb8af70a5a14c43b5840903ca013a545c7210ebe2a2a53ec2bb0cda29f25bfc42306f20fa25bec5630a9524662b2891896f702b413e4b6181fe2d82303c5030c0e14025bcc0dd00752dde2ab854a96eb03742804b738ba6207a5b8c29310152d9e0848b6695db19c45764b6f8aee186a50cca410c26184411684431432251432743c58156015a0d2c3c514820694010426d8626090c1364b6d822e140a5b5c6b3101904360b989d880d704340354383870626ea5b4c17f0a952d9e26f80ee8f2305fc1588274804b29042b98445004a13fc15d80210f220f6c1ba844c96cb2034121880a96c7213409a87f296c301f40644b5f948200343514b5d8c66288255ac17304e9240639f898715691e0e3c18900964b29040078011001a1ce2578c105121128ae107876693ff02bc2384767948228aa011c24b004500ae0c5802a8bdf16543b34005849600122f6c55513fd04de2cc8136826317b403085ee8047062c011401d803a04c21d4c02f07512b9e125802a90fb00b443e47cb853a1f2a4ffcb0915e116be2868ae6805316bc014482d8a2627fa38bc02f0e2d0db6157882c803f0db400f4129840e04a24e4c4231649049e09389c88ecb01f43b246eb9482003c00680110dd5272e4e58b5b94820034008800f0ea12636520898c9457003c5154b59912611dc4514b5786262a925aac0130286281a5a9c013012d2d465038b1100262b7a5a7c2b504b12d3622f807908e129161868a44969714fc11d8925924a1c8a5a4c14f04bd2d1e0b782748a23004c0928a0684d308ec134411f8a22047c28f4b458bba19540fc8b36952b08ec54a4b43930a025a5a0c015012d2cfe1e68472967b284c32d4b3b8cda25ea59cc0b315bd0f163c883c507b52cde285853a966b0ab456d4b33825a0962598c275165f04940a74b2b8b3a1a4a594c30d0a16058438f853a9537172454d8a0e964b0de41e04b218aea24fa58fc03903292c5e1578a72962b104420c85f891c315644704a0b926e282a588c25d00f2281a586c27d034609da33dc437070617e433d851c95ff090c319479d8c721e72577c2a904b52bb611786128c5b15d4159862c95cf16542c44ae5904e1bd44284ae38ec61a3c19b4adf84f2257c13b4ad781ca274400a8098957f097412c80e3157d2b4612c8acf85d60bb40274acd84ba0964297853101c6101c55fc1e7009d13be0f784ee9567158c49f4aad84220cc402f85f095231024073804e94e312a432080f701ae0322532c44509fd297e0ba854a94bb23b449381070161296632a896b01d607c44744a4f888a19c428449058c4e24144f84a4584760a0413246fd81c6025a003c0070df91e26003878880e3001c03846a3800e1a8a256c0070959169e00385a69473001c5724a2b800e2b42513c00715cd016600380588f03001c3c04057800e015a019c0070065016e003805a806b001c01a47b1800e1ec201bc007006d1d460038750944b001c52f45bd800e16f250cc00714b9281e0038a5892fb001c4be4945800e2512487c007121d013e003804e8b53001c2d44a01880e0e724f3c3fb07d1278606d80c8939f17142a849c983ae07024e2c2f3068e037412d49af81ba0d921c2c2b514710e0621b8a6482630e141c08130933b0abc13d499b815e09da4c9c55f132525c6330862a928f02bc27484708a1f251c29d437f8ba61952076c37f0a1e1482075c0eb01da195a4b2c2030469257e1068182928f055c13e493d822e1402485c2ab04b9048e091811f04990b7632f898a819b086406641cf85ba09340e783368f9f105c29c46e585020c244f346838ac618c218dc7cf0cad0096336802485c3172448540f383021542051c31b04ce03cc32b400b8636028c133400985c21a0c37240078012001c0058a710e7124c612e833d04bd24ae1b683e0924b1b7c13448fb82c20a444b2862691eb0bcc12f48eb8b8e144c50c40d38676034c19b482d82e60c8c13d41fb863207ec32a47cf92d626ca3e5c1350f93281c31347bd8cde26123dcc54f0bce06023d6c1ad0362080411a479583ca096209bc1371401169e2d385a5009d170e02580490b851e462b983dc87530ea41d588ea8f130be417d804e8f0f1b7c31143c586ea0f123c1c8fb0db11dde2fc89310c4d07ce0f9812103651dc60a4852e8ecf14342e4851d0e5f283c33dc7130e5d03f607e803a803f0fc400f41eb83d61472098c1310cf51456156827482cf16ac350826704ca145405080a302cd1d9607f80b08e2f105c07a88e88dfb2a7c37e46c58a2623d235ac5270a52102a351c00f002200ca344c4910fb5)))) (q (q (ReplayFast.packedGroup 6 0x12ce08481010965305e31e8209041a017461f8b9300260df45238c17187a31240954c618432218a62fc32304e2317633c862e987b30f42544c5b910222f462cc4990fd9305e1088c17079a27a260bcb93148e0834108805d002e004c183837d073a012c0268c17019204b42548639099e27a41df84dd08da1dec2ad856302aa245c62c8c5398a6231a62cc9a50a4621344618835118222cc43b83818b920e0261fc641187d315e0de812a98ab1474629c8d50b2a2362628c28d0c4d313e40088bf118220d41bf8a130de9312e46588c90bde219261fcb93187e14a460b863d148d22e63598aa910a9227e32b8655113e172c45c4c3f972630fc1e6801706fa0e8417f8c290096305c00980c9095218f4625800e988729246228c42989b19c430b4c45899e3112625c21113d231261838a490c72133c09689a50a42231a623ca49099e15f430b867709ba310c622c9a50a41310e4448899188311ec46d4c3f802e0e7c1cd852907f6305e60b8c29821204042544c17801e2634104812a9727190460b8c29079a0e5c1c9805f00c20cc45c9832e987b30dc22f4005800a215a5c9c05f002618e422f8c37172630e461e84e709be30fc5e84c3d88be30e431c846f187e30f40c68bd0987b30f42be4c3f802605bc15780b304f130f62bb8c3b0ce2299261dc63911b61acc4238481109530e66188095027e013a5c9ca051726109c2544c3781b20322614c05f0c820184198832f182e30a42948399186230cc61b84e709be18f44728c018ace15bc6004c378c7a017c030833118660cbc0098433186e182c2b7818d18031acc4218847109e21444258c0110a5182e01e860a986f018402f832f0ace239421e86710a0a29c41a584270c2d2f46359885691cb239443f88a108fe22ea305c5830c160abc0958bd1034d30d6211846e9867018402f80130c7a05f40958b93038a012406484a90846109c5024c2980be19040308331065e005c009839d00960fec1ff80c9095218f431c84e709be10b45c98c2918060d14336862e98231acc4068b63182130a647288da93e3231c46c89f111a9306640e8815103e0eb44084c178c82018402f8017183214a460b83e30846106c2128ad9065e308e23788dd069f13fc1a78500983b2de412f4b8d916a213c432881d153a1f9a2e3c8db11b22354404883f119e171c28988fa8fff2e343ff4c17983214a4320806100be005c198832f1846305c2b38ad9056230a427384df0c7215b42b78c1d04b230ae3598843108e121c3eb4c178c82306402f80610662305c60a8c2a98632eb4617c2a904b130b6423844f1089308600b839b0c163082615cc231853017c00b80130c7a12a409880c900960e6c1e683cf085d309e00b801309520324025839b184b0f342374c238a52018400b863d0aae05f41cd8c21825601340e24c178c82306400b85690736017c0098c16983f235451a88ce983b2d541814c198c82018402f801700260df41d082ff073e012c0648331065e30642b98561183718f431c89290952292433784e713453066320805f05fe004c00b83a1182f012c06484a9182b139c609c4df11b930466088a490e2a28442908c0e98231d7432b4c0f9182226445f8877074e20b21a2c349068a185a606c8d506fe233a605c8c10ba622fa604c2310cee185a603c1611469300e4408c0311b1301645184d111792ffe5ff8898917322d4268889a913f227c26888b89807228c46a88bd119e300654583ac93fb230451a88be9347236445188d5118e22f42ca851d134627f2524ca491182144c45f40558b9201525ffc4d111652ff646c88d500da231a447c889111a01b44474bfb9132227c4f8889c97f32fe45fd87dd0906221a5fdc47708fa1f8a5fcc8971106123c3ef4bf7902a208c5fac48510212fce2a2812a97e30ffc1cd4a4d895e2994222867102ba0c665bc850082cf059c350831914992fbe11c850107d629c225dc4bb08bd0c0e025804d06052fb659b89330c4d17560af85d50a750116338804497d70ffc202850896bb144c5ae4be986460d9a5f3c3ff04712f96055847497c704f4486406b80d60cea5f0c5590a952ece1db8bb297bf155c5c0472f882616543974bdd801a05fc5bd4bdb807a069a5ecc4610ed6025a5ebc4f508b92f561dd80368d1312543444bd3858609e24acc2af12b12c5e0bb82af0abe2bc458b4bcb8406185a501c17d140615442168bd314d2041c5af8bcb146e050c2c24bd3885a0424108800e97a308a40e24bcf864a2634154832316be09e25e6c5eb0bd22d7a5e5c5e50bce2d7a5e4c5bd0c292f1e1558a72978b0eec1de800d006d2f0e008800d001e1cf25e0c1af035a077411a4bbf85562ad25dec04f17770e6422e4bb9809603745dbc2390a01281e50380990092053a5dac1dd04652ece2b2854c8d6b097412d87430d6a2eb25d8c14b157e14ca5d7c20104652eb617882ef009d2eae19b898704992ea62bc8ba7856618c25d2c2ab157d0a365d287d9051a1f525d2c2a5052620a207ec50901fa13fa5d1c16f00692e860ec81c4973f05fc13a4a358ba628d43d347bf84321efa4b1c73f0a16258a0dfc1bf001d2e760308a370aa2152c2ab83be8c1705f40b7858285cf182c28142e585ce0b940274b9b85820962548c27f04ba1fc2520ca4115212afe5208abe95a329045684acd9482) (q (ReplayFast.packedGroup 6 0xdd41c5838f01b6154412f846f0966159c5db8c0089670cbc030830712ce12cc33a82390a0a239a259c32f041a0cac2b584b292cf224442a88d311422334411823d089e144c55b837e896725045e941ff90ce0dfc43241018c8218e408084b31726259c61d81ff066232342678c968f03117c5c3809317aa11ca0ffc4b306fa0c8c65084cf0f02137c0ff48b38ac6300a3c0cca1096632b4267837d0eaa0ac422f8929068622cc60183890af2328c3c048b398a60c1c2b085630cae1d743af87150e6622cc09682590d6623e65b1880c9167148c43b88c1116623e44614cad86463272650cca1195712cc6448a4708360d3a650c32309660c1c1be8ca1193231ea654c75d0e2a284428e8c0e994701e456f4c7b949231ec44f4ca18966328465185610bb23222651c37d194e32241be8a4706ee176402d856519461d2c3594ca790a22134423884b10a613440364ca384fe0aa43598c7c99430c8c2598c989877259c25983071876328419880610422083464684cf09ba321c65187bd19492dce5b9881c994704042598ca1066208446468c3b0406259c3388617079e13ec2678ca302b9329646a883f104a228c46787ed0ba62a5450a865c9947080c108861707fe0e7400a8307067e09fc1b48b330df9328661d896709660c8c65084df164932860808967187619c42598a650bb212a461b815c993f0aa43a14c3b820212cc5c98c3b06623234259833100c213b41068211193e117c65083cd071211cc03c8058994301844d68b8708e5327e2af845f0aa20dd401b809317a130ee4b3810109662e4c1918c3b193a326c3aa4c9d89ce004400687b0987730ec64dc66d125130ee2598c9b08be30dc2548a4706ee176402d80931875326e1918c9988e211bc5af83b9815a0ee401b496789660cbc64684cf12ce325e1be8bfc992b0f346424c91856618ba4b3c4b3065e32342678203042201841958c8f192215d4335898912cd324e43385d310c9259e42b88c710da20944b3880899230404259832f0422080c64683070656018464784dd099e083419f827f08be09e403c80b2990f15746434c8f888e185c33b857318b512ce02f84b2991b0404030805d1917291c644c4a9186e117a643c551190b0dd41df4c8391aa32062e988ce98fb21444268855120a214a223c3cf07fe111a080c641020105460a881e881e7158c0794c158916225a0ffc011001a1cac0ff806d00311d4e0b086c48b3f11ec2488870867f195c3ae868b0c4e236a080c6390b3e31bc63282ff17260cfc08084a516921d4c2178c150ae615840984c15894a11bc080832f066230dc60a81310a8631f463fc94104f131f663988dc983712344254753802200343a983a0982b11bc19783310aba15dc4af88d7085e180427f8c3b05521ad246bcb5f0bea0d1413c433f8b3e0bfc5c9837d09520424198832f11ae0ac419f85730ac215e456f8c1b16bd0cfe2cf82ff0952042419783311726235c2678c6f06fa0e7c1d18011009a139c26f842d067e304646388d50a1a268a19fc2b1060e19b42ba855b0c2e053c19f82591821235e084832f0662133c637830706fa3054008800d131a2d7c5e7839f0e761cac0ff82790a1a31cc3d888d7187715dc61d49ef8cce185a46bc6570eba1c545fd847b118a234c4f788d698e70d2463e4c3780f630da621c243089e23aa4a0c07d0165167e106821118ca0c1c31c85511282310c2cf8c7298fb0d1c284459f86fa167c2678c79949231e263dc75d0e2a31522cfcc6f18ca0df4237859f18d931ce1958c65041a08442a88a490c7231bc17f830706fa31cc2678c79934a315662a88c698e712a42378c6d09fe14043148a7100fa09e2636ca491345310e4a086390422080c6378b930ae615d430b83a30cda19ac314804d18ce053c12c86b3108a212c611c48f0fad250631c8c65041a08442a8820318de0c1c1be89410af615f41e88c7311b6308c09681a704fe0d241a386270a121d1449b889f1502195a611ca49060e236c61184cf1886311444784dd18d931ce31c8c7318ef133c5fe4c738cea11bc27f88dc928318e4632820d04221544101805d18de0c1c30b88db128231cc6268c759126123445e4c738c72236c17f8677188e15dc5a484a909ba224c23d88a298e321ec248888c988f236c55786270e8e1d144c189370caa302c42b882510da1cfc4044b49873e0e8c00a8752928325045a48c47065531be1e783ff0745311e5998c65041a08442a88a490c72080c183837d11b6311c2bb82b5074609641ff812d189a31144448c6d891a22ca623ca49060e0df42c083cf068a09640968c45189d2d264a0832b1666319410682110aa2017417f84a9169215dc15a839f04b6005461b4b49840608446328581079e11bc62688dc9667080c1088bad06860ffc30b494198ca083410885510c72080c02e82ff17260c1c1be832318da012c02683ff18ce185c33b89410952311c26e82ab1666310a4a0c0c916c201ec4a08b4898db31942a8863905fe0df41d083a3002a0f3c2bb86170cee311c635ca710a01311e31c88db099e311c09686570eba1a2c313827f18d32c4413c4c67809601341804c65879a0dd41cf4b938c822e4a60bc13f03d12e4e5c984b3001e08244c68c170a5204aa631c8811893228c61fc4870fd922e632b8939117130f644084851145) (ReplayFast.packedGroup 6 0x174108820d0406111c1048015002e0e242a888e509a2300c33685d689a30cac268857f0cf23242268c5750c2e18a459c42098032063c2578405043a11bc5cb84b9060e0df41ce87550ae615e42b086eb065608244c284d084130cac1018209060e0d0c1a481e909a204fc3a5805889a322f445184d119491bae524820304120c1c19186791312227c17e875d03d2231c38a812d0a410cc603083308daf215c41f886d119e236436b88088903236c45e84811145063e31c818e870b08b44f7418f803210141d1837d070a133c183818f0ae6158463c44b39006312c45f418f899e0c1c46388d517fa14342ae8577119e202451a833f031e31121c2c37d0032101417f8c6518de11341d1846f09660e142b985790ac22924098842f118e23544d188d9101200442f780fb10da19bc28344b3803210141d18c6506fa08441068551149212cc2b98579118e235446c8c5510121c442f7871b10da0c8c4bc44b398ca0e162378893068b310445141018e26315200cc63d0c82006206dca1306fd01be39e84850e0d006631c80db096604042948b93068a0e441cb83990032159c2aa806f0662018402c8a4704720f04644834f09da19bc639862e869f117c03c847280df15541918a7f031a300464e8c98803304041a28399072e0e4406d84b30a522e4c183806f00320cc4106820300b2132c1c284cf12d20d3c46d862704fe2f6a1c2c10101b60d145c984b300de1cec00cc397072212cc1838323070a133c45c8cad11ca195c26f875d001a1bac5e18a1100321cac1d6870691730c8c65e8cad0773137c472438586460e5c2598c99077101be080834507320e5c1c880db096614a45c983070ad601bc19880591556133c26588b909ba0e1465744cb975a132a555c4b30e770cc40308c8a80df04042a9856b068a0e641cb839101b612cc2948b93060e0c8c39d84cf14fe195c3ae868b195a0c1c473862711ca137c5b3800d053a01ba53fc2a9000e096239dc1010aa60d141cb80db196a0ee665588e4868b036c080852907720d142b385550ade15b439d8a7f17a213744754a7f856e09641a1898492f3235441f88cf0dea202239dc4b3066201844d68a47095230dc498873b11d723ac4bc881491d7292c5738851185a209c42787f311d6214a4bcc821101a202c40f88130fde310c40e434f9552328a1a2c3b901b60404183834f099e0d145558b330ff213744bc857111ce195c3ae868b0c4e238c2cf8a7e9667133c2ac838519452aae267856b0aa622e426e897992ce0e165558656868b2e4c08080db07720d3c259833100c20834108852918fe0d141c283cf072a25e45d684ed18e609621c2c203041a160c01e838492f314a41e6838b0f6211cc03c8930868b12cc1dc833100c2084406d81010a520c1c2b48b3304b209fc1a2844709ba25e2657c87f1142121c3f54c7f8aae15441ba83bf08da25fc3bd434f89660cc40308a470a520c1c2548c37126232cc63f834f195e15c44d6873a995f160c1e6873a98ff291c25485690ad626b439d8c0d91ce2aa4572c745126e303246bc84f15ca1fca39dc76508e90ee606d8323096604042948b930e76159c2aa856f0ada32dc1dc88d7182632fc6004c1385622d4246bc32309ce2c921dcc5550ade060c158856d09520ee463f473b81b60c8c259810117260c1c6578cad1972235c6098cc10ae2239c46e84df002200345e1847b0e75330646e8cbf89be2d9c57380629827304c65ec5f116b5235e08080db195e2e4c2598cad064615a42b58553030612cc19188e509be00445f888d69973304c5e74caf81b60c8c25981010a520c1c6588caf196632e41a7c34f0ae2239c65dc59f10de1214441434f8b0623741e7834e997315a4472867109fe0ffc21e8011073532ce2a98559192d32be25980db17260c8c6578c2507730ee46594cb787f60ddc1cd43b988e20ee42374cb5820212cc06d8b93064615a42b58cb30ef610f43388505069604641a38c4d15be109c5b084a899672d7c4d68474996330c415483fb04ba30dc2544caf89662f142374ca390aa2b9c4114ca1975a097a06dc63909660cbc5c982030412040429480db07220e6402c8bd588be09c6049809105fa07a402740db81b612cc197810104e2159c2b7856d17aa31d264bc85715ce2092646c84715ce205263ac89318bf228c61dc47911012f56106832b09ba317c5e9c91717a12ade3b087ec84e3036c26784b3065e0834108806102020c1c1388ab7192a15444b386570eba1a2c3138aaf0ae22fdc2cf829910b52ade06d84dd0ff331d446d427181b62e4c259832f041a04042948ab704e10dbe267859f108a216c1b787f884e312cc1978211041a018464a855109da0cac2528529060e31a413f827112f20f3c2b4838b0cea016407e8b3f811e01fa4bcc4cf12f2239a55bc32b09ba31a41958271167e1dea06dc4b3065e018452384a90c7230dc22f80da91cf234c43f88a1119a0dfc1d38a13105912ce02f8a471851036e19581010a522e4c183832f00c208441068a47095202ec61b80db002a01f4062827908e232542a884b30ada2b6448b8c010c520ffc27f44b384fe14a40ff825f18ce00ec1cd83cf0a0223720ffc9670c4e1d1c3a286cb126e19540ff8b7310ae0b3611e82d70599036e1978061148e12a461b820d042214a402c8a710192))) (q (ReplayFast.packedGroup 6 0x15f42a18585079a309423984e909ce133c65e8a3700662dec623434585fe11342c2837d192231dc1e78c2d09521404635867506b6004c03d86b4813716141e6857d0aa20d1404d8ca5099e138426f8b5b02fe328c3f88b72994b16146128a91994603bc250409b874201342be8585079a1544597804b06fa026c0098c7d184a11cc26780ad19462dcc5b28a9098fb1acc653409b8ea2026c0be8ca30d662a4463e4345874201342be8585079a154459782ff089a0f3c1be8c9106a6327c009807b16ca12a42678345111d327e3a889e918d6138426f800e86a7097412f8c6706a60d442844c918b0a0df446e8c771849001631e8004991721041868826990f1384616433d867a1d72640c117149d305e04a8093175a013c60b805696cb11cc03c87b08e030c4c38042c3858609d2598ca13145d27ee42e89fb10c1292e61b825e9417292c5b245d782c220f20d1c27704ea00cc0bc8b5e800b18e400c81a3000a282c1e7855d0aee06dc46d89ef09c2137c26e84cf16620e4c6408671149e04640278c870bad320619f827f155e1d2c0598276966327bc27084df099e0e840268b310ce2293c6408617190f1714515865304ea1d744b7c27f12dd32061ac822718ff2d7c13b4b31867e09fc5578b3116a10cfe19f862716721d1449b8c810ca5282e0d1800509ba133c00c839d009a282c6394c799102233c4518a4d167a2522639c8db16e6238c1498c558fbe312e24287da988f236c5358b73949a0cfa505c4dd09be13845b98581099e2c345af822502e609d413f877f11b6004c31381c70e8a282c1094c4582fe09f25b9cb7318870034351876704f92dce2f3817f190d2bae27384e908e61da45af8b1d0f6100160d180190ef60f342ae8577000a06da3b7c313107106de46d8c4314d6189a002c49f099e2bac1c9845f0eaa139c2748473015a1a8c0198b1d02f209fc46d8a4906fa00143b786270e8e1d1438989370a42194c0968b73025602540db804e95d70df41d08755099e139c2748473015a1a8c0198b1d188a22ee57588ba988b09fc0258a49000a189c3b787470e8a1c4c49b85210ca604b45b981510552319a621c745126e2f4a620c31310792f2e35988551086125c4254a4d90ae0c4c41f41a3834610144f7821d08de1d520d1c1a3179619c45268c2d879e13fa5e5cbcb183330943aa4bcb8bb22f2c1ce4bd390ae233c46a883f0ba623ba5e5c4a900962d8423888e49667309446e41a380322ccc4f781a3179615742bb8342979727bc526c5d9073a0e7c1ff886291f3213442888f90a1a1482431c4a90a0203dc64441a386fa068c1e7855d0aee140452488db1796268c6238aaf0c4e1d1c38988630a422d7447c4863909a0c2c43149a388be024c53889a314992f2e1d082ff009612a45e1c0f70075068e2ec839d0952012c1ff8b6104fa09dc0d1858114d215142a1817f006a10bc063800c972712a45b08b0c96672ccc3aa4b6790ae2d76185886c967321441858866966730942ec839d0096101457cc4a916c211c2555c1351049032600680c893df12bc226434390ae236c404883f10da0a4418483429347017c523497790ae22f44368825153a1fb200cc641003123264bb85cb0b9223224bbc8cb0ba623424afc2b704b524c626f842e91e3159c2b9839c917f1c5434585210c4e20d4143881a9173228c412883f152a1fb244fc10516bd006631e801890ff27ec423406385221c0200cc019093e018a409c4b5009d1e7e10885508e7b137407384cc8e770ab45a8472b91aa224c44088a3119e23642e983a7089e28ec5ae42098ab211bc0c7c18f191a2b9c40984791021054604c825e80c7018c31c815107220e2c1ba82088e0f2244450847910fd08262378c74831f21144218479108d039e07280e680c705442948019080a018c257839708b612e40c787070aaa0824195833112620f042378c00841314a4104871b8ade2f42104ca7f04111c1e2578af88663017c19846eb895e1dea0c7c01900c6116c0a884af0a520c1c2b585530ace1bac0c789310655063e18384af0dd6101453f818e8dd71acc428884f10aa1fcc40685d3053a25da0c7c4af09720e5c0c784d188de23920c7c3c100be10740c743ad983220821a3c8d51102228c46783ad11b1018e0a88529003210144e88ad9079a0f3c2ab85710ad218e420280630656134407284cd08de0d1c4758349975a09621a3c3470692141a268c32b08de24c44754063880a018c07284cd09a230c404e44d18cea141c07d8b7880c711bc09888dd096a1344191832500c512864228ae7102503be24a847b0fbd018e2508931085e018c57380ee89a319d428380fb0075039e073825e82a318f40a8434390ae20fc46788db11e2202219ec6db0d16189c42a8807119a1e7c41e41518032127c0a8426f975a09820c7c32f0cee08445e541518032063c25c845b095e101426881510ae615e45e88209056e2eb412d4209865619e44c4415189a2082400c8405043a063c23784b9172e116c257839d002e0cf41378c030392158c0a88aad01e505464948c9f069a0d0c0a8426f865e0cac33c805f0c5e17c413782b30aa215fa19ec1c90aea156c4af86eb045a19b43178985067a0542375c32f065604145e944d1831e0064202821d08de12bc3aa42098032101410e818f08de12e45cb84af00c2) (q (ReplayFast.packedGroup 6 0x12c4648c67117e2fdc3b781c9099e2e4a0e4c9810532217423d885a831f061c04e863d000a14a400c818f0732072453f8c96885f214c573882085872144573881e857f133c2544271883632220e4c005003214a431e809d030e063c1cc8583057e112c0e48447148e13b465e84a902fe2e7403ec07d006507265348c45046e32f40e4805b04fa09c42a2854300fe129c252842e857f001400c85290c7a02740c3818f0732160c15f82c3088f30cc1b6845e858719d40c7823911890afe00280190a5218f404e8187031e0e642c18a69188a08dc65e81c917aa016a0c7c58305860afc0c782a9129a32c412e84ed0852280c1b642bf87360ffc0258cb70b060afc5b084a9099e137c64a8cbd02fe15442e2827504fe0aa44c08ca2857f311415f8cbd09be09dc1ad850085870e6c33a8c6711ca0e6c1ff804b196e160c15f8b610952137c64a8cbd02fe1544105812b06da097c16142bf988a32f426f84fe830f02740028529079e0e5c2b88395030e30c454841878cea23742848a91183a037c07e409d8c7a0014294801900be017452381c5013a15a42a9856b0782252c4ce839913f6061c22388e509c219c408b888f0942183c5d682bf06cd111e02e8005013a15ac2a9863d00be291c0e285690782252c29489fb0bea2db425484e1088e302433b861703be2e6c6154b6d80ba061c063805702562e845cd8c0d13d21e9455786271266235a52bc67116d927ee02e85530ad6017c52381c5003209f40c180130ad227ec472476f90aa1dbc47349fb89c229c417384e118d5267602f8a47038a0f044a5839b07fe2674472888f8ce2223a4cec05d009a017c2fa8c0909c212a407b85008edf0c2c43540c1909e0c2c432409d8c7a017c52381c5000a006404e8399072e08e406085590782252c4ce876f11c9267633a888f11c9071608381c4818318f402f8a470032001404e8397073214a42c1899d13f613a425480c1018e03fc027805708ea25fc2a286730942076409549fb872e239402f8397073208e43b7499d800a006431e809d072e017c5238399047219d444788e509d212a407f8470927b0c34420409d80be291c04e85590ae20f041cd83ff133a1dbc49e49e990aa3104473499d8cea223c49ec8dd09d211d40e2c0ff0951027602f8a470a5202742c1839b07fe07143b7877a838b017402681c50cea223c46e84e90952031c07f805717e611d2447c4e1127a12a204ec09d00be291c02e8529079e155c1ca8187133a1dbc339888f13d2128625480c1018e03dc027805706ca0754095409d80ba14a404e85711842015c0548b0c813b017429489fb09420e6c610804b00ae031c054807f129a0272250c529079e0e543b78c31094127ee02f8a4700ba14a44ce8c2100ae031c25484e113d313a446e49af941a214a4cec675079a321c46e84e908dd21fe4fd8a2f10fe212a49ec0f70a091c0612182910e0123f601980351339231622f8b790a1122fe1558258911f0e5c2b88395175a128625086b31836328a3bfc2af001a05cc1118bda8edf138449e472781de2284448847d0fd503be077888309121f720cfc19f06bd16161e785008903038c4d740058c7200121efc5230bf6318440043d196b627a43a8436d80f200ca002c63d00090d5e143829f0fa90676427878d106d05b60b6812a819304e4095409b988605cc4a0827c800b001400c837d0136032420289ef043a0e742b28a4911921204080875b1502194a064c0c906fa06741b6845f0b0a31dc2b28a4907260f3c1e88c5306fa218c616850107be291c33a811906b60d5c1ae8061009e1d5404b88c911b6004c0c481a7025a22fc393875d0b1219543b788508eab051412c46a389ba11ba2c2cb0d068a01e433a8c2d09ba1dfa1b6c39d07fe0db22bec675178614121b6c5d906fa31dc431419d81920df40ce83cd0aca117c1b6846f08e613a42738b6500f21a8c0b68b87099e2bac4ec827f067f0cfc46d436d98f6329c185886d149a0d1658689d900f22e8a0cec0c9073a06742bd845f11ca133c025867309d2139c65e834511b62dcc13f8a57051a088c1b34345978e2f7404b419d873a012c2bd85d9019212a45b084a908be3224238807b00be017464a80570be205c42a840c9873e159452483a100963194629837d033a032426784dd111e2324329875d0e2a2fec28e847b118903262b281311492319417f8c6f18a60df4616850108de10bc2548c6b0cea045c1ad835701922d8403d836d04b6282c46388a31126113c0f5419d98ee23f20aacb0d055609d40ce816f006a01e4485409b800a006404d8585079e0f342be834502aa27bc0ae87550aa2271c43184cf09ba311c13e80790efd1d562be85850eaa133c27084df197a05fc6234755879e218c6168501148e19d408c835b00c2025c009807904ee06020aac345013616141e6857d06fa31f4612847309d2139c24f8b5f08be01e45b289e9146e05540248096868b161404d8393079e15f41a289ef02ba0254049804f0eaa150c4e3886309be17c41058059027e04aa4e3c427148d1d561e783cd0ea2327c09f84a3185a140433a835b138d0d1604d8585079a15f460c849f08be024c3aa83450a8610b413e82750be200cc12b8a368eab29743aa4c199832161235ac13f0256076412f4345940a1d4204dc3a1009a026c1a281551522) (ReplayFast.packedGroup 6 0xe7c2b085790ae60e8400c8319009a0e6c1e1830887a320d41898c4e87870adc28a8b2f16a10e6e33c898906110c660028067073e15842bc8019074209bc184c63d060509be02682ad0a2a1ef45978c6704b1019e31c80050ade15542b3852906120e64033845b04de0c621a9ca0b10ae233c46c8809104a20fc52681610b9623bc1418a16863312bc38d426f86320adc1374319895e19e44c4825f05aa1b5a0acc7f3109e21044138161061a247a033c309000a006403381590c7a117c18c835286df137443143538ade15541814349895213fc20d8a46863315b42aa818d0562300413b876906a602bc58d84a909ce068a0acc0050ade155431e8303000a159c2aa856f0612019c2b6863d0032117c58d8319069219e4317827f06a612a4267885711b220244368825025e2b840ac43539392128c237434992fe02bc1e843198ace1554098856d18020f0c22f83990ada159c58d825d06b612a449884e116f21424314827700f2068a12eca470946017c20d831880cf0c241cc80050a52019c15b834880cf0c24002856d0aaa159c294801900ce09742b6855508be02541a9835d95f213a42738b87078211ca1adc23900be107c64443538ada318a12ec0050ace15542b68309139218f4523805f084a106c237845f012a00ec2808c0280cf1af4156825d012618f44c4867900ce07141e880b280cf18f425189c9148e11bc0334309800a14a456c863d0612159c2b78c96867b18a407e43098ade1554294830918260c0a184cc6704b20766156830281df2194184883680df1abc4388c151105001631c800501de01bc2ab89d108b614a400c85530ab2325c2578b970aae239412f81df03b2127c238846f0a8a15041de82130d6a1d440558b5a81df01bc00280ef0ad20cf2077c8db00de0014077833d8dd6274213dc857119e236443681ff8b9628ba077c4050a520f341cb857101de07fc23784cf09ba1acc3f9884f10a620342e5829d130107fe39e8c24813b058452a406f8c7201ba04dcae1145d01be002863d013a026c2b4855304f607fc037430392f2284c5e941ff89420bdc4f4419d814a23ca037c27b000a026c2b585530ad218f4037819d10aa234c40388cd107a174c37a8a1311dd067665b839b00960d7405d84cf06b502ee05d884f106e200c0ce831305220cf205dc0bb146a1ffc2468a98817721444028701107101be002809b0ad2239431e80050136154c2b5827b0ad209c41cd83ff196e027400c806f0606111c1388aa90e9a1c8446b87f106de1e9425480bb03fd09c642a88d3100e2334448883d1142090c37a8513089e18ca037c005013615a42b5827b07360ffc04e82710ce213fc26784df00de089c62685c514d62602138c39b196e14a4633827084f718f4002809b0ad2154c2b5827b003214a404e84a107360d4c26784dd09ce0f0426586b310aa143e42887f3109e203414e87c08997012c5a882a918ce11cc056815086a70e6c0258cb7184e12a45b0847504fa0f04030818284f7001404d863d04f614a42b485530ad60e641a9850f099500be2e98513105a1e9c329802f03f2105c07a86970e0a1b9c26d831d12921fdc01188108a1f15a417b435398621dbc17bcc5505ee1224438427b800a026c2b488e5000a026c2b4839b07fe32dc2a9856b013a18f4294801904f60c0c1a984478ce213fc26784df088e132e42a880711ce129e0118822888f19c40378227189a0d842e2844680df003c006806e86a70e6c0258cb70ede2abc313874d0e8a1c8449b8353099e26041d6c657030f061c59c4353895202ec5b081ff167203042e985130a1d09ee1a98c370952137c0e482a918fe089c6268a2b146e0db413d41c986de1dba0c3c5d30181026e04e863d000a026c0c381c909420eb2252c429078112863bd83d189ba322461a8a46875b07240c38cb70736012c3fc835d89ba2be21adccb715f109c612c827f0c4e1d1449b8793099e292c25441c9830e14a40e483d1073212842ac88c913d2238c472845f094a09c4267834513021d741438a11075909c625282711912291c20d80610a0204641ad835d012e00f40d38013031112965d68b4e8943061c4728187039214a446d8399192e2eb425084cf068a1d744b7825889430e642658bad191209c45f7841b0a020d6c12c444b81de27a21e8c1870e0e061c2cf8892868b1e644d788508393061c0e48559068a0e6447289e9119219d413884cf051a26021a2c9e9119219d41cd88dd07fe319c27f84cf11be26020e4c1c90732236c4728345099e1e4c3ae868b18a10d1633a827189fe09c411c41c987360ffc46d88dd0cea0dbc27f418f89ba30920c3c5570ae2171a04dc09d0c7a001429480190136061c0e48583031e0d14157876911fa2c7430543458cea1dec0ae84dd16f2140a0c7c583196e0e6c1ff818f055e1da447e8b1d1841063e025818f0ef507262948019039202b40198c33148e32f451b83d108da322461341c9988a289c13e418f89ba15f42544187879a155c6128aeb04fe133c464898111b5026e04e863d000a14a400c8187031e15640e4809b068a117a04dc8c90cea1dbc586809b11ca137c22589410951112e20d88c48137291c5af809b02e612a413a84cf088f09fc4c041c9878604c465b839b07fe0724586844712622392223c2af0efe2d7c58e88fc8393))))) (q (q (q (ReplayFast.packedGroup 6 0x158c13742c398a623544048b6710da2a6c46c420984121422008c4cf071e0e7c008837d05863042008c4e709d20042161c0170ade15540c1838b067e1454600405598a61acc64682c3085e210c02a884a873f10b42f8438f89be1384008435391aa220444988c7079a22f219fc375002e03cc1dc875d142225e2173ca4919520ee2074cc530eba1c5446380e90f1e207a074c78f01d220120cfc6390176006418c80170c7a067c32082e70ab615d41818bd113121454300860d0306018464742e78ab615d433684cf0c5e24a415b863d0d66214442787f3180e209a0cfc639063218f400c80bb0c82067a137c8d51102233c4518b670ba62cf44da419f8ab619ac27085750ae6159c00a819f04120e8c025803b12520c0a104c01508be03745a1803a833f13743358567099e067c6378508833f19ac1be845f0a12183c0cf855b075a1d742b9855b0ace28446078715149215d42908209131225e2104ca110702303a0cfc481168502ee18c8019017609bc0cf833f033e0dd4268419f802a0ddc538858506ee12a4320801514e2067c1a9805f17ce14020cfc3770c7a1904254801514e20dd41c8838f033e0b9c29482710411067e31c84a914e2067c173c05f176d067e4f0846f033e19d4281419f8b06112c157819f13b109be18c80bb04de0b9c19fc38916650b9e1bb864106ea0cfc25482e706a730dc22f8b48867f0ddc32084a906ea0054294856b179609c4173c1c512962392138c9e1149509be18c801506ee02ec53882e70a0102ee31c831906fa02ec1a9838b0ef60e4426e87268393098413e40bb863202ec0e483890ff1072605d877a836f0f7c4378497110d02ee18c86410c7a133c00a801909be138400880bb079e15742bb81c9067e06dc13f827502ae307a0e4c4e109ba137c33882270c2e28ac059827d036d02ee18c86410c7a02ec1ba80190392137c270801109ba133c1378581067e31cc13f8ab483930c64320863d0176006426f84e1002213742678375039209be2af8446839316040868c728177133c00c852907160e441c785530ad6072413788db075a1d743458b030176189c13f8b5084df09bc42a88d3119a201c3598a351862175a137c0bb18621acc28741c989ba07241cf84e10022137400a822704de13ec62680b3145609f417b827084df19c41cf84e10022089c26e84cf084a0d9c5d6827f089a260463885d304dd113642a8967094e201a223c4cf09be00442f38b23188d109633884df06ca089c00843ad875a194a1e6c50d0b9219ea1a7c657079a28341a743df891a124443a43d1883e10b430b43cd90ce26fc41c43c98462185a1dcc8c90ca50e7e27383b8873706e40954381955620221aec5c911b10d3e434883a863319040aa425d91b62024467886d0ba609720bcc00f02f20bfe62b800e84df21e4242889a84bb0a8c4c041558c72019c002801906fa0bfc12e81550ac2156c2b185d9073a1014137845f0c7a0afc18c8c53163612a4267835886330ac413b827502fa0db215fc63d0d660b0c217884d0fe6203442085c90e5d09be2b085d9073a012c202855b0ac60df422f80930c7a09bc57c84e909ce1ec42678cbd02f614540588473074a0d143ae86fb1102236440487ed117a10dc01c83c884df117c31e8c530126098435e88571102236441f88d5070222f2130c1c50165075e629867913122364404886d149a2a6c46a415584ba001417f8067003205542b9857511e21764025840503ae117c1308af909ce0f041a7809684c318f418180971636004c03c84a904fa060c030878a83af23c42ba8a3d009a319c31e81d713120c0a0ebc63d0c52096459785150605055612e82ff00ce00641be81d70bb20e74202815508be2c6c15f831882ab17641ce804b080a15fc22f863d02aa0d7460141d784ba00142bc8bd104de0bfc1c980050af2019c15b8bad0e96075c22d8b9704c204fc39c41d784de0bfc1c98bad000a0adc12e801908be0254027825903ae07741af8c17023909be002857904ba09bc5e8436f919e231c46c880910da20fc2e58b2884df097400285790735097600282ff00ce00641be89ef04ba15842ad85630bb20e7402583ff0c7a218c1b78c53099e137c2708c95197a09bc19e818d06b30d641a2433d8ab618f46298563067a1e4c1acc2c30eba1c5447c878f15ce206a19ec33d173d09be0ae863d10c6137c2708cbd099e314c13780930f7a327c02c85c5146e04b43c9875d0ebe1c54399852307be230a12ec00505fe019c4f7825d0ae623c433585d900960ffc27f850906de133c31e862f149203f40c68359189a171463c425d85fe019c4f7837d04ba17641ce83ff10c60d4e26783198c7a2ff212ec0050af20c64223825c808f011c3ad425d863200142bc83cf05fe057403389ef0032097404880dd0a12140431484df09c22c9402c8b1d06a5097603380050af20f3c17f815d13de00641be863d04ba109218cc0050f7a001417f815d0126025403389ef0af20f3c1e6801906fa03f4314863d18a604c452488c904ba24c443184cf09c2194c0d1875d0e2a284446b851d07a10bfe0338005073e15e418c8bd106320014033839f0ac215e42b982ff088f06341a942ff800a019c1cf85610af215cc1d0804b05fe31bc226801906fa18f4212c303067a18f413b8b6118ee12a218cc00500ce) (q (ReplayFast.packedGroup 6 0xb402a87470e2600143f48067093622da002c37d143e001202ac80502a2189a016c88d092a1fa2000c0010c72233a011c4151255000601180190b0200045838a49078e00b431c8270805b18e43138745126e0dfc3a68721105a1d1c38989a10ba62fb40ad816102be2604125805506661f3407a84170d3605840af802d00a21a7c37486f9063a07cc08086e080ab03dc07a84170d3600b438b869f0d821be40f986e116ba015402081b30b1507ce20b846906e60e1a080c247059221f41b8890681ef1edc51786410f69015637f86c100a9000600c88010ba6008c5248581000203dc31389810e9a133c390825d17fe1114257850113461172000c3c7000203de15387e4800322243d087c30ef2174c524862713021d343a28721126e20b42ea851706fe105c07a869f0df200041d4810080032224000847b070d035e07b80d70075008e31c802280ab092400083e10b1216342cc81f28047006402a83330f5e1f3446788c711aa20246418825053a189c4c08bed0e9a1d140af81610e4224dc011882c84bb260429c8191874a2a02011c37f082e03d401189b8820312344d940558032292402a8b030e8e1d34389869b0e421f3446788c711aa2d9c436880904ba320c41287a7105a0e04162830f026e1f2c20b87170a42165c36086ff06d607cc1f08906803318e446d80190ae2076401786eb08b900be34481910fb9006600c86390c8200bc31e8c9706060404313880904e30a9c3f6410185521d343a28721126e0714183827502ae0404467874d0e421b1446a410191961e9c468402f8c7a19040ec80190ad615a4017863906060aa41048100836f2f3c13b4151854e1fa2080c10108ba06dc0a884dd197508260268bb082a319c4080850309fe0464221804e805f18e4320863d0f9a233c46a8857104a20245e885d30e020a74278802e803318e4320863d03b20b9c00c81510ae205242998271119208244364271974a319c45f420984121d743458b8f04e1054631c815110d9075e15387d882a318e4320863d06321d1449b8b670389006617381d90ad615a40eb85330b6216f40a8801883af052c00c8187972e117200cc63d03ae324c31c86410c7a0c640c38745126e0064467433d909e174c42841d783ae0cf442d849110b10cf6517875d0d160c6631382a385460a943e841d78c8218f4427885110821fcc42182a30c4e26043a684cf0e4220b44da83a503ad0b9e31c86410c7a0b9c2b588c910ae21b4517875d0d16189c14c882485cf18e4320863d16ce0152104ca6d04110b0e29385a5157d0afe58a84170e6228444164271905612743ea426f8486018a0a8c09502a1098614e8a6283b31494002402f8c4e1d343a28721126e28bc01741d788de211a0e2c8c90ca9055644083a7114505465cb846282032e5c05d81b681e7235451088d8817712c44094067895e117202acae5160500be017837e80330dfc63840118022101400c800500ce15542b0855b0ac603cc10e839d08b612e4257846f002e18f432080bb00aa0adc3a140bb8c8218f40eb805480cf0064008864102aa0dd42378727095e0712002c63900320014008840500ce0e8c0a88c250af202ec1be86410c7a0404636818d0f7a23aa080ca49119204043ad8b670ca9054603380050022101400c83a3184a1c9a033c63903b20044202800501761904033838b06ea0054294801908de18f413784cd04c206341388bad02a109c62b788ea84df12d4073871a84c32d9c395420990a2213c42089eb104d0766002864100ce0064393837508dd072627e8364833f25e450981c8800b004425784b900321014002819f043a11bc31e864102aa0e246014005800a004425784b908b610142b3857511e2005c31e864117a207643a14005802200642028005033e087423741c990da233c46a89eb107d001600884af0c8200140e2c38911c9067e1c8831881e715542b083a28177159c2b983a280df210c3fb88791056027442c4019893e004600c837d0632005400b837706ea02ec31e8639002212a4320819f01e60724037826f0ac23094636406f86ea0ddc00a852907161c6c13881c5129601ba0e4c641095229c4280846f079e0ffc11c8c6f00be018429485550ade09c40c181c911d503ce0cf8377002e190400a8a7106ea0e441c4846f071a0824459857f1912017c02e81c50be203cc13b86bd05620afa104c35b0a01067e1bb80170c8212a42b385730aea156c104819f169108262ad857506ee005c3208c89033f01740e2818304fa0c0a008c641033e0c6431e80bb002e005400c82090022098413785790ac20c0c5e889890cf20ac41e1804901321d0a137cc5306a62362130c5290aaa15bc38d873b060500461048011099e0ddc00b801506fa137416182e70af2158426e8a49099e09841b784b311920ee43ae80e91422279428a426184c209ba173cc6f18a60df41d1833d0ac60b9a19ec04d0afe053c025833f18ce054419e433f8f2209be3de826e85870e2c16142618562098456f42c389ba133c2aa83b90eba28441a342098022017403084cf06ea005c00a837d07220e2410484ed08e60b0c1ac833f0cf10d6631782b301610cfe02e810d01610b0e02e857f058605fc2a885150b8a03a432942c38f0209be6298358841300440308389071a08e41c8805d099e1374104866f0586) (ReplayFast.packedGroup 6 0x1242e044418092052c4874425857215bc5c8440f8ae22e421b9c14906e60fde0d881ad040206221f8c56d07550f8631c818287bf100c224435384760d4a1e7c4e919390f3620c869c80d301a452c40e581ca2ee2015c24b00550f0e3388a1884bb08a412e43858b6a0e121bbc17f147102ee19980ba85cf199c173402387e2008a17bc62505ed05661f8892a81b3116c56b408b86ee279a012c1e71481001e31c80010306001c237895b074a18ac31884710cd609fc04f8025055a0ae431e88c902b229b43ae86db11e620fa012c001000e18c4315866b004a0acc64b4025800e0004315866b12b6215c467886d104a2d9c3f6883f011607fa003c1830002036413f802505620adc15d80070c5611c4237866d013e0e945b5842f0d66172c41387f302c22d2a0d2c9030de9009606c8187055a0094000863d10ae21b45e98a15119e06941dcc83f013a20221d5c2b70c610e0e0a488be86e7050c566435381120a143c1430981c21fb20eccc3f110106960a482b9159904ce2e9894e817709b414587d2816f11f43ec408788ee22f2012c001016e00944ad846f074a231c46788570002244c43688d903b22cc44cc40259126233c05b80010176317c33788c70a16215c012863504fe0ac415b82bb06a6209404388090d9a04ca05dc8931146113c46788c70a16215c05b8001017607fc3ad8ab9104a0dcc31840bb914630ec33580bb0c690386121828b13ed00ee07c803a817719ac222850709fe038405d803b00be01740d2861b0c32168c2fa426d85020a143ec40b7816e036418488bd10ae224c4368b6704da0dce15682b906dd0c2615b82bb17a102de45e80d9016e215c449886d16ce09b415682b9061109b655b882481b3000431840b781b209b415d80b7117909b6000891a81b3000448e407b80f6036404c425388ee211a05bc0b70d66308a05bc6b31089000631c800081170b5c05b40078d66213a002c595153500064678001000a15bc136400584a600142388007011618f42dd801108c201e45ec40058002094c003808b000a15e45e88067002218f42dd434792062a52002c2530116236446388811146142c1d389990e3a2a2c38980051179094e000826d0af2022c31e8c5318ea11bc1d288c7112622040ec8382810f215c3c287af0f9a236446388931012228c1c081d9047a142c2278ab90c461a8438e875b0daa1c44016815b04a6021c47b86930cba13640fe426d8116001c64b41d98b9623620c3c857112622f43f6886d104a2d9c3b04183868e1fb2003c1830002001c2b78308800f00040c382b904da022c31e85bb0022019c22e862f096e2e5c0038678830f0c240c1c26d0002060c0ec82ad0412061a0c1c00104da022c156863d0b76004403383731752117423089890e9612dc33c8c3915be060c059805508dd060e02e8325030614521b9c63d0b760044033857f08ba262425b8b970cf2051453f426d800209b42b682719102224c24987ec84db022c000837311b2231c44985cb04da15e4440863d18a609c2136c8c70a16022c46c83730b96215c00088090c7a11c4629846f013e0e944cb871d0e461c4c36f851f025a1cec136883e870f0db43a143738692224c451808b11b2000423c88810af2202431e8c5311aa1ef44368b6715350d265ac88bc811718f4045433f824a00d2136c16104d9022e4678001011619b42b38a490ae6215c46a8881190621b4517875d142220b44a483f68117233c04580010aea15cc42b88d5110222f419f847f11450cfe238846f0c5e027c1d2827f105a1c8c36f88f3107e2624359433d9126220424588bc84e32a3c1c1408b811612bc27f845d0c0a0042045c8cf0002159c1388a490aea15cc04589890c5e09fc44988571102231c404886d12222092045c0010ace29242ba8573011611bc1d28857101221b419f883e8117022c4514271919e0004494833d0002159c1a4857511461ef4237862f14160e9413f837311aa224c404883f04e220921b9ca49106a21344008c0b0626290a1b8c01501610cf600083490ae60dc419e4349895e117c3de845d16360d221b8c0010aea159c2b9808b1252000219ec88b08f221e2045ca4d1492022c1c387f710f621bc421882b089e2bfc37a408b86e20dcc19e85d3089e0e9c402808b10710e8e2e9889c870f1c7c4a443738ba621ea1b8c5d31119001e00387548117090c319853c803b022c00e435b8292242a1acc5130f2d0d4e42b8893114620fc22782430d410d1e449847d11450cfe04e89030a79021608c8504803b021400e431d8de60dfa0f1c49b092a221a0c7c1e303be069a000c63900020bd446d40198eaa013a000c0010032236c2bd831d031e1fb424488a2863b236c0898892831f063c0334287850e27b217acac5117907fe46c886d03fe215a06fc0dd01be096a086c32302190016002806685d7042456942718476142c09a82830dea09c438e42e78b6a0bd432742c985ca0c7c1b242718e26260c36986e084bb0ad40a281a6800318e40004249855e2d1c3b488fc848f0b5c14c833683e708bc15a8671175a0d82000c8db000215dc0d9c7091101068e175875482bf19c435240018c72000446d415b8bb60eac29c4151855209d2080c40f0a7103de220840a80ab0aa41d983af179e1da40d1402d82be177459b40018c7a006452480011182))) (q (ReplayFast.packedGroup 6 0x151c4aa82ad030202d4030820700fe030c06283e91732190a055c55b006a1b3c08180ab0a1e00342938a2b076e081410385390b5a16f42d0855b1226023c1db837709d61d94176864309760cf2176c2ed05a513ae03f8471018a13aa29cc6150c2619ac3be40ab8ab61b3c2128441123a017405582310a72255c2be8b090efa2f22081c55b006a152c2a785e7178a02ac4ab857d0b7a040a2bec0bf167d040e2ad810315b514e6055854703022f9408486bc88ab02a406386bd00fe30a40478405009d113e52985ff0ee10cee315866b05ba22f2081cac30d9e050c12b80350206143c00683b70bce08142da41038156040c2384267862e26b402f8b8684cb08ec29c40d38afa1d7205cc8bd0fda20fc412886d10ae02e458c4097812e117c2308405073a00541ba8aa30162041c237409781a6133c237847100f22f6404b837500960e72069c631057600cc06982670d99034e019863104fe0aec04080d304ca190442f4265806618c413f82bb0102113c22a803d117a1fb441f811104760c34128833b025a08540d5815713f21b6c3ae826488ab20443e984991031113e3768267926e21b4132c9bf107d034e50580d30de202e4368880b1052103441340d396ce25da019c6d30c8e00ca05cc6ed126e1bc436d879308aa099a019c44f00661b4c31882b30cc2034c05c803d04fe24fc331869d08ba117c31c86590d420dd41de839d0096013404b8b4d099e13ac02e82350356055c31d863714160d3c3ae87630db61a3c19789f904ca0c4c42046a188e611bc08386a08cb3066c3258a930739192e025804d012e004c0a9444f80661b4c22783990722192c22f8659028e04f402780910f611966322852e8c972894325872481a700cc31882b30da6034c2278397062e191c22f864d8d5e2e1a227c0330da61174512864b089d14e616b8ad50dc9034e019893f0c620acc36986610cc61a74326847308e20e942678637149218ec3c988c90eba1d8c508868f0cb214e4069465990a621344cc884e865f0cbc419464d813e00cc49f8631056609fc36986610cc61a7431b863b0183282c46480c108f729b4645865481831d743b186db0d1e0304133832f90161f544148b19104d030640c886110660c34231403790be0c3441840338da600cc323845c8067158c36986290af215bc18b86b5018200cc512864d0ea900ce36986630af218a42b18317015a02bc01b846f0cc2117c04a80330f120062019c407071a004431d803309d62d1c0308a5a806f0dd44d6803700c22d1c31d832e818315e42b183170ade1ad405680c108de087402584c7012e117a060c56f0af218e42b183170d6a02bc36986290cc2198c34e84cf09d60184060864708bd0306056803d012e012c024839d046a005c31d8153034e055c31b89fd119211ec32c80c10fcd196651a8b390cb5030606088b5103a213c32c8ae115391b4e225862b0c5e15bc2b182b905661b0625286b5062f0c5c23846b58d421abe02f8107135a11ba350cb870162117c00a84c707391a762ba86938cbe18aa252c46117b201e400a8471094a11ca05cca5d124e23b403c80ab017213ac21a842d03422eca2cdc59b165519ee0a5804e8cef05dc48c4675891621d424987e28b17158c2c54667941e014c53643eb884e0faa32ec04f095a26a212ec25d009d06b609d816f0359195e539817715e118d63328a648c6715645c8460d85161faa305c1e103ce0d92302c14b0a5d12362ac877083af075c3fa41e38aa61522077c1e30fba12343f140d381de2e32035c0d300d518060bb8be08baf155428745d58ac616622e9c2d709a500960128b9486b3231c4cb88ce86af0d5c5b887d282b3235446c8359119d007e00f86f702b1171e46a850d118d0dee1d8837a8b6b1df430a45a5828214ba223c8c7104a1f2c40443fd884e291c296844707f9168e29280108b3f21b440488c710ae24044124491826a0b5c11e8baa889b1244515844c83470ae40d1414d87220532052c3a702c20a3c05289250a7916662f58a5e8b1b0efc287458b82ee0acc2c4caf114e50c2618488a28b0b281c3a140b7816e216a2c0c66d125915f636d8462801f276c007442990da0c3441f420b885210b42a44205840a08042a54207840e082c2a544818902231a29ac3bd08dd13f641f886d061a13f2182c04b0609149e287898d1212152a290c2110be100d601a80370a9d147e2a78549041e17c228ec56302ea153a287c54f14561522213c42708461522259c54b0856153a003c4b307c213743208006899b233c46c886d101220fc46a84cd14261d4a27ec8c711b221b4404800511a902de05b885c859305842e589f28443088416443fd89a214b41fe804e89db03ac19c44d18a62079429644cd91922702265c2bb154112e61428a1a896718e4253c89315e622f21dcc857077221b20c3c6410c72061a251c7b101622a12112c225035d122e245886f091e1f6a245c48b09321f72250c3db07b20ffc224426784ce23cc49e40659096221c43087e310320b5c03243738ade0ae41b94497922e263435e44918ece2f02242c2b314f5120646a882510da2364397880888f7219451a8866879f139c274800f079d11e61938ab481b7036c4164463850227b2227c1470a69113610281ae889715e43154033806600d413c4329865202a435e44478096) (q (ReplayFast.packedGroup 6 0x187430288ff0ca3036c40246058dba1c8430243a388de11cc3508107170e118204ec85d105e1fec44d8847013a1b7439089e30c6e0e8a125c6390d2615cc2ad85750cbe092c30f8647130a2052323c6930ae6156c2f18a3d0d81187e310861d10e61ff43f08831014a22a2125c6370c721a4c2b9855b0bc6092c36088310c721a4c2b9855b0aea187c05588710ff6226c44e87df026a0a0c01c8161137a1bd2319ca490dc1187e2f18aca8c0b14f43fe45ff8e7e261c58c41338fae1f7c3f487db0fce090c09945f190be0c2c424407f80fe015a2f6c8850bcf1f8424988728bc7159c349442d8ac20edc476842d05c517865f5821c8b9b2ba43f745b9844e2fa22c4c4bf13e91566179848d8cd2193a0d8c2b9029212340d881e102921eb20e9c1d308dd12862b68a1d076e2c2421084a08a8715bc5044521800e22c2047c08f00ad146e2dc860487970f2c5f8450f8cc6087a119c36306d2080c1194053819a014c51744b98ada1972093c1270b21116622c845c896705dc2af8588867f005c009833f0a8614ba226c5e10bc608c2080c5cd020217e2224c2430f0e2a9220fc3bd041611ba1fdca7900790fe6111845f15ea0246048805687ab08ec25c43a1975e0d9a1c3c0df02390c562ee83150ca90216338808483ab18f45bf859082732f0402e844c819304e40ea80c8837f08c40bd81bf0bd6084a1a2c17b146e152a177c3bb08de138c17141b9809a06e456782d285c711cc220846e84ab0bdc657422397062ef2106c23109ca11c407c8500830314bc296814b0732013a0a7c0950982117a077ca37073e17c4215846e80f302640178727044611cc23784cf020e13742718079046202c412d8b230aba17142f58521173e09fc4c088ae813303bc45d4079915e00bc1fd85650e4e088c23980ad14d611bc083801500f2143c04c80130c4e1d1449b818108e602b4010846f020e005403c850f002612cc1c3825f0582053c02681dd07420f5420f844909f213ec1188365041a1e7a0c0c02108de11cc08384b3099e0e1c160825519420b8c1778345179a15440c0812900c216441fc808b07a90fee111872707f611ba287c55d04b50266393822308e600bc2378107013212ce2ab825a81330264393822308e611bc083802f0966159412d44b3815a004c16081e28133004c393822308e611bc083802f0132008412d8557064212cc2038a82896701e4650432183ca053a12dc20b0a1d026600982b50132096c31985ba84b71c9c111847308de041c5e685490aa215940ba80710ef5088e39383b7005f00bc3f5851b11210666190823081330bcc2da82b50c8a02644e68259011e01e42d4897d12b218ec2f3825b0ab20d8411181990a9612cc2f8455981f60cc4293425b86d20d8c0cc8aad0a95026617982b504b6191417985b50132037431b85ed0d4a156453345ed85e60ad431b825b1722026453380df0d49179e31c85e70aca00bc45745e78ac6198c4a945d78abe08bc0d44059979e2f1a02bc05700b116d600c805b880e102422e4019856a2a7c5d6801880b3016c02c823085cb0b9419083648b47179c2f282308b0b01c423a45478cd225141b1453f908e090c417453b878226b400a8bd88a73270c43642918dea240c1484245826a12fc3dd845d01020df41224435880e1172128c2ad04b5074e21a84a08013094412680d503a60022148c29102c22d5a275c9a70bb6105c29f44bb8c3e08fc120868110fa1a7c2ee853a80c7188430e89e30ca2018a11ac1e1046907560ea81aa895708bc2bb8a7488ab08f44b142318f3a2c920cfc9cf0ca502e6118862e801b129c05c819f08aa156c56d800d0976117a22ac6791576316a05cc0b905722c8462e42818c7e2352118c6310aea19e205cc83f104a21b414088bd017211520cfc687033d003645e84550c621fb4255886d107e13ac2a38021057a274c230800d080a0e744768a1d099e10c411887aa89d7156c13f8a7d057214e4275457d88aa22f22a3c55b09760ae453e827f0a73244c05cc2dd107e209411d80b889d7262c22a866b117912ee2758093097513ae3f68915117a115452e8abc89770af4241c66d0c55115645184830fd9113e4be80950f75110623681070a1d0fee105850f020e11ca1f4c3b7143a1ac4210851e877f2b245c2854e867b12fc3dd86fd0c9d0cee2d180668653126443942ed90ae0b7632088b084a72bc413a42318e1626fa0f1c74300f216120e1c4871131040e24187e0818b0b7438689151179030e3d28c8a816b1b6c3ae847a806b1db444a400d931619ac00681431586156c48780e70bfe02d401a85ec816b039c5fc8035812a117a006c55b1356003401a83bb001a262c2ad865f016a318a01ac55b03c6113c01a40b587160ec45188034815721cc24387e081531e94552400d8ab6003431540358f72078a006c66b0cbe02ac2ad8035084a110448e800d00be017405a80bf0afa027c08280a90302152c2a785c50bbe17fc1df81c3133e0bb4449833b15b609fc41f887f0eba1b6c4798252816b003402e805f0cbe02ac2ad8035084a11042de804f0a5a0e541fd83bf1362153c0c0832908aa190a006c0ab0ab600d42128441123a030c00680b50b7a013c2968395190a275c0308230801b152c25985e70019030e0f185e50bad02d62ad8035011e012c32f80ab084a) (ReplayFast.packedGroup 6 0x180c22182e484f7138c272823084e312f422f426d8276175a132c5a30c2903fe1918325046100563388bad06c60d8408c822d009d004e00a80ff0025005603e80ff002906ee4d385db0f9d05ae29781810296050c0b5410580ce2e0c321813f037604aa059c1050165092e1bb827c848b1ef422e814f01fa0ffc0cb42378cde2aea100c3b70d4507a60dd81e90256080411b42218ace244a0f5c391015a0c5a0e1c3df133d02e615980b8836310640f881fc835f215c31c8848834b25b401081a1957628742b083b703a613e4237419f899e11b40cf40db87160dea05fc0db078901fe05f807e83370abc32b41978472107453b4193897a2e0c27a84f70441032e56383cc8153098c0544093897e18d202bc09300ad02fe05f8056815b02b402b4015802a032a009c013019502c600980b08167004c0594187902e2b9c424413d8c7a04f440b863d0b422b9c0c341918ffa0b2445441878c7e21220c2c8bd10da04443f6416d8ada2e020b5c4c107f105763b987d90fea0a3c4144159828604aa09ec63f0c7a16842c98425027a0b0c318413d856e0ab445488ad0ffa212442f85cb0ccd04961b4812506c504e646783b9142a09ea099c13d02d904be11885e9139504961018bb4821304940c24101915a190421740db87760b8a052c1090a4d025e2b080a480db18f400fc097011218e42dd806d0022019c00f40c7950e0644416406d8c72022404b863105720acc412883f0476036c03380c706fa01b445140db8c72030200fc639117a314c524801e80db314c52488d5118e236464188cf00da26ec23481ea818f12bc26e893f0865030631580ab8c620aec33c401f918e18e422b801f0156301200fc8d9119e320c46a812f00da1d743ad875f14221a6c3998101003d02ae31c88d9119e320c46a8457099e0afc23783a5133226ec38e8a110d361cc400fc1590bf210dc00f409d81561f5440582971051025e34182b3057618e400680970112158c315868305660aec31c8ab302ba019c257866b1636271c2548641099e1374061809d069d025e044868305660aec31c85630c56025c06080db0462152c2a481710762015c0638133095e138422c41338c72003206dc3b50a9a06841ed8439087619e204bc089012e030406d40978d060acc5598563012e1374257843281b702242b1868305660aec31c8ab3001a057403384af16361764254838f041613842c640c182ea2df2052c42d131d02261f080a50c720224003818709ba23b413840bb8fda124c44040a585761a0c003409d8eba1b6c45c40899566001a037c05f022e139420040658b3e2362030c06500c2005c00a8a79075e0acc2378473020e128a030c03300c2001c44280330ade25c433a40658c6e019405d863b014901962b7803317c6143c044856f007a018405d809d00660fdc096863b00de0192044c089006615bc0cd890c817700cc030800711520acc044816f00ae1da418386370066011c0308007119219543ae8a11115a022431b81570066018400386c5115502260198061000e143c2b789710176022445240bb808e0acc53c803d035e2f041018b1d16f6015a044c03300c2001c418850f00c20274055863b00ca00cc003885f102e1f84088808904ca2122055c0bb04da203a037c047000e232423d875d0da201ba052c061013a143c2b789710c6e011c01980c3000e29e413f80c11156071404f875d0ec611cc508868f074a20b45c6409d86e60ae41fd406580660184003888480c318ec287856f12e200cc02380650a9e2b2428e88e102ae10b401e86370362270c1cf8a0b013a2434096863900c102764ae805f0a3d019604e856f077a1cd41db803d008e04e415985c500660eec486814912e2282c052884b00ca20cc34886cc814b00cc1db848a813b0edc019856f077624340cd8aa080c301844c1888500df1f8440b83d51061018636c86ef065e02ec4fc40478cbe0184494863b0c72212402386390d26156c2ba85e300de229c3fe88a910be115440b406f8cbe2624030c0610d26156c31c88a880c318e441880a5013a1a4c2ad86370c7615cc2ba806100de1fdc0d2887a80c318ec349855b0bc618dc02386390ae615d403087fd02c22924099828f01560e9c4238313089102ae524853d0e3a18cc243853e80c31a4c2ad85e30cbe018431b8a490c7618e42b985750c8e18bc1d180c304fe0e94302865102c22a94424406180c2065a052c63b0c721a4c2ad88a900c218e4442863910621a4c31c85750ffa1a4c2b9863910e61a4c2b9855b0bc61b04055850b1416036c3e980a51029036e055850b1416011c31c813505061f840b0803903261afc31140ab80c21a4c2b9855b0bc621dc44487e50d82070a04ec65f1309011e02380618d2615cc31c85e6808f18e4442865f013a24a432f809d0d2615cc2ad80ab1312129418b80ad015e011c25f87bb067a2de40b54047813a02ac32f85e30d2615d42ad85731312129431d862f00c211bc267863704fe188430e86b3075a20344268b63008d018629d821d00c210ac20e804d0b660f22055c65f013a262432f86390d2615cc2ad85750bc618bc13f80ab0c42226443887fb11361f7c40a82450932225a04ec65f0d2615cc2ad85e30aea187431d824b0c72187c04e8637018618bc13f83a3074a194c41b80db1071194e45480c30c42)))) (q (q (ReplayFast.packedGroup 6 0x26ca0b3c18309e6059a034c18300d1082e2798716840713cc1d440cb89e6060c06541fd89e6060c47b41ed83061a020e9c18309e623a20e3c18309e61a7a0e1c4f3030607f20e0c18309e61a5a028c18309e601420dfc4f30d2902ce13c80b304e906e65c1845e836b15dc1e941a583da20fa0d1c2eb0a0d067e2718534832b0ae43174193856a24d42b5814905e2243a0c7c5711701062635c819483071e6c3d7415d915a011c457413d8b2a1dda098c2ab081d04be2db85588253009c08c897d0ab1049e1798c2e812b0e2422e4065812a0204032411d89de086a08dcc8306b10456114804e81d3013c5c1874881cf0a7c14c87d8814b082c05240e18c62117c13f8a88816f14b426885c080bb01740b7863d0a42069405b405d8a42069402e8561135602a643687ed085220fc45186550eba1b6c45880e1058500b601685dd061e1c7a02ec7bd0756158400388b1056e198c08e82f301d209641c3805d1769022e03f83f100fe02a40038641035e062455d407f80fe022c073863f192d039e03f81150042039c2904115811601fc64b8641016f2254442847d0fc1022e010807f0ada26ac045816f0152001c32080e7035e29b43ae86db016e0c2441f40e78ada0fa2054c07f1161022e010808b015212845fc40a98ada26ac045815d0c7e049c0a1852f068a169c09780e7022a046c2b681430a5e18f42988017035e0f2c280858f099e1cd43d181570eba1b6c0548830824f15b403f89ab01160efc1db8182811718fc03f813d0ada14bc296814b0286022c1ca80210252049c2c881d508360f6a093c42b08420f6a045c007011618fc09381290b22083c1088130825304a40e081318a2a04e2093c5f3024d046e1df854f1592163c19f407f8c7601fc0d786b3021315b44b8407f8ada01fc084852e80ff15b403f838b0a5a15b4084c6450c5501fe31d856d0a3618dc0a181c709720bec047895f04a2046c4b8832b17f200842b681d309420ecc0848131042608c41e2807e820f28fc171403b88de11cc083803a831319bc359417f95ba275433c82bb013b008404e411d8cc60adc179836106d203ec4e2811c82df05fc0b788d882ff172446a816f8c72054e45685c9115504b61978630820b1a443a240fd8b9216ba074c2f3024a0962064c5550ada129204ec3970ada0f741ec841d0385020651282f9144a052c12f8a2502961324256845b0a650196256864e806300f4058805f135a15544aa82bd02e20322009c01300ca00c427a84bd098211c42378295036a1182018c01300ca1984337803d08ba117c0408b1b01d20dd41ce804b009a192c1828b5306da11c418b8957099e2f1407e85630b1617540ba809d0356259401882d3035e282c1a7875d0da22094206886c81fb1174074837508be004c1ce804b16a60db40328471099e198464b845d06fa0412074c01308be11741be80650cc219bc237847301b2138c272804b009208c45c3839d002e054c0748631056621b446388d91012325c2f7828081d3020401e862901d211e40b981a7104a1fb40d78215047a21b416b830b052e093c4c3833681d315fc59185c50bd61202032c06508de11cc27280e9016a2e1c13840e980ca11bc27284e3046211cc315862f0026063415982730afe01bc26084bf01b211841be8b230bd603a40cf40d996822d4c5b2406f88ba117c5bc850917d6065a032c62f04fe18ac009846b00de063415983730afe2de41de8545080208c4236827d060e0c9c03285e108b9019625f806480df18bc315801300de0df41ba80d9043a099c500804b009a2fac1ff8563074e03f426783510c9e325c082c63f17f9030e46c82e111a901be317862b0026129422e876b0ac60ef41dd84bf16a60af41b6806f08e208c40c98c968027004c315862f048a262415c84bd170612fc2bf80b5043a0eec2a2846100ae095c1cd8104816b11bc23984e500772e1c1b8839d08c1004e0a7803d002611bc23984e309ca13d45eb823108be2e1c15689ab007615fc0bf8b9f0746154201dc173177e080c0d381450276013c1c680ac802719843de803b135624fc00981390c7e26ac330893f0f7a13f2009c03b0c620bbc1de801308ba117c1ce825700ae0ffc1a2820c80270bbc49f863104fe26ac330814f0f7a12bc27a84bd170611c41ce809f0026118402b8b89065a06e4061810502ae21b446c87ed107e09ac36e868d11022c7c404403b8cc2053c01e862900762f5c230806708ba11c45c18013016a0dcc0b7857f0a6a0eec2a28231025a015c193810482df1d540c7817302de326205ac067097a2dfc0a784710026027c5c186610c521ef401e8b8900be0174196812d0afe1fb41e081a3028a005c0d78189034e02d42f982350062164205ac83f119221b414580b511e504b65c186610776151402b81b9020900ee33087bd06fa08741ba804d097a0ffc203845f065e015c01d84cf09c6139423683c10462125c2b185410a8a046c0df863f037a0bfc6298213025a0c1c34c89a50a4506fe19581bf0c8500ee0a787bd08e200ec28043a7809e2e0c27f83ff08b90e8e108889e873f1b74390875311550e3e08b823086f7277411c437389ca27fa188c31109d90d8e0258443080a03f219ec2ad09490cbe008806685cb19ac4c442e3947a1292164c671045e11145b742c38c8206ba15fc1170ce2) (q (ReplayFast.packedGroup 6 0x5541be89bb0c7a314a023c09b192e19ac5e84031802e325c31f809c805b18fc42b4017802e228c02381d8804b190464b4017802e009451f8017004a159c0168267128e095a012c0170ace120c3f688cf004a202400b8567122621b40c28267054200b44d588250c7a190446a81af16ce0b5c18e402d802e159c489802d1179009600b856714fa2e9c1334017802e224c02380ba800f001c0024017802e00944ad833b000900960238c5a802f2364023888110da005c45e86790c56248c2b788cf1582202402980cd10ae031c1404017802e15542b78025027218fc2664025802e15bc2aa8047004a00c40f580c88063053c156822302120e44104402590da1fb400b856f10120a8446c82190aaa233c012814f0286088c342804d056e0b545b38ae303fd00960128373002e15bc404804710da236441280c9073214a40cb803108be0ae428084cf09c60b1c0bc88568063005c02380c90a521494012862f10da1fb42b788090542220401c833b0aaa13d45c1846f074a00c417e81e90c8500c640488cf10da236431f839b01e6055c0c4402586e6005c2b78555008e18a4156833d00de14a418b8b83192e09cc1cd4017808e21b446c86310c56015c00b802506e60acc1568809104a00c427a84e308be038c0d78b67047a0b5c10b86f10da20382018c631055a0dcc238846f04e600c419e853b073210740308b83009e2dd40dc4061828216940ed812a806314d42a580e5179a03bc0a081b8804b015c023806108e211bc058805f01f20dec2808b8309a21694018845b00490186315863109ea138c27280370462081c0bd815902660af202bc0470c5618c401e806109ea138c272845f15ea0fe4118805716ca02441e08205014a036415e814700e206aa030c63108e2018415982ad029a02b2030c46f074a11c404f88d90c6209fc436883f0852018417783c506da2f1422f81b9040e12f4260807f0eba1b6c2318825004a05aa03fc5cf0caa23542e285a703a901864678ac114761c3c32a40478ada2e040308add01a601fc33c886d008e0804003407f8ada244c0b684a680c30184110810280c3021c03f80610ada022c0ae895b069105763f68893107e228c43684291566209445883530c8202a616b81ae810f2f7c030407f80c22f7c4ea82b300c202a4451889300fe2e2c04340a985621d02030c0a915fa02a42b6810313aa0acc030862a820722f4451856d170211dc44940a98152034e2b6895b1676132c0bf40a98afa088456080a8813b05bc240409b8c82001203ac8ed076e13a412d4033853a00ca035c3b508760f6a01ac7c7114500ce09a8942800b189403585f7005a229401987bd000900ce1418033030d001614180330ffa00d4453885f0be2001403a40818c6e22c2016c625005a01ae0ae88b0805b22c401686630c7606bc4c284f100661aca016c85f00d618ec016406b80661ff415087e0805b17c40d78081106200cc3fe885f043200d44538775013622a42e5802d145e1d7c3b187330d1e283c2fe859d00d5026e2f881af00661ff442f8219006a229c04d8491102d026e15687e10e820ca2040c0330ffa217c01a88a7061a0014558403788ba092c22f4033806a229c0408885013a205c019844b10e61f8404d88ad01a6158c4548103114a004c31788950b960aec1598a2d106200dc1a3410380661f84225832881a700cc315409b806615d431540338102221445886610066026a04ec081110a027401988b0813b065404e86611161027644a896d048902063f08493091e21cc452857912e222c201ac035008e217c33188b080c319ac0b6807e808f22c404e8425006a0ccc31d85f10cc22294023889513221d8c347862502ba1ff43df87e0808f0ccc04e863b035e00d4330862502ba01843fe804710e6040c02988a4808f0184023807f01022bda04ec0350cc22294312815d0666205c06980610ffa040c04e8873019a1cdc34784d5046902760308047013a01fa081c0470c6e05ba069c0350cc2026e44a8103114900d6312821f10be026c131830d124622a4458815d0322172c03085430caa00d40698816832314dc42f87fd051218940ae81910469026e4188989102e22c40238831090a18dc0b7821f10be18940ae87fd0506026c0d742838c7622c210fc21f0d5222b210fc98505f2205c10f8add12461ff40c6883105060bac40b821f0ffa1f8414d892311520634418816110e617b42438895094a0c5c04f863f073e09a217cc8a50fc22b7419442eb835e0646121831303210b8e0e386b702d10b864a2848c85a719fc47689270aba179422042c3889e162215ccb7901f603e413b424b8c9a0c5a038c41f02e205d40388231037b0f1423840e384620c9c58d80d90122038c0de82d281b3036414a824b07810ade156814b15a1031e398872d142224dc0634109815a2b7a01dc405043a00ea04ec033008e042404e409b8616026c10b428b80ae117a07bc4c70b660e4c07b427d8dfe074a13ac5c50c0109c602886c90119039623880e50529099e315866b0019097e33d8c3084af1b3c2d18b69046109462b48afa848b229423f887282ff05fc04542358c7606ba0c1c18309e60c6a0d8c4f3030606c2114c18309e626e210dc4f30b35084e279818309750026279800880d7060c035404389e6010a00ec4f303060072106c4f30306) (ReplayFast.packedGroup 6 0x964588005115e019404b88730fc2009424a88848023001445784bf00ad001e00388b0801711142b48610800f001c00588ad00de19c4040801100ee13ec30483648023020400588ad0ce20044052864e8103002c4568671128a130c22185b30c2e0d54284406f8ce201bc4a284c3088616cc28283550c2d01be338806f00ee25f43048a8c80ef110c33883c305c2183c0e4406f8ce20044327808512f9002e458863b00160194037400b909217dc032881715ce01dc278800a80ef019440b8849047a020445588b10cd217dc0038005115e1dd404e83ef0986054c04f88310136229c00e813d13020b5416c82db082207f403b409b810222ac0038005115e18044ec88a902ae189c49987a6803b22ac00288af114e14342ca8905160a1f241be801d0135027e42488ab000a027c457400b800a22bc13f82af0015027e31389390d75027633489450a8e0d8408c8114800f00144578065102e019c458809d0cd2001c04f88ad189a0044052c97d0232142204fc307014901de00288af0096130c32785a9115625d42e74007860e00144578065102e027c07f8831047602a442480a705aa251422188ad160a189c3a387450d9624dc2d58a6f014617444b58287019e001c03b40a78cd2001445780ab014e22b42228091812221ca055c4c30806193a053c005115e17dc49d8239014e22a2054c31f0331029e00288af00ca205c11d84311562172409e89f3114e055c5bb409f800a22bc21e809f1159027604e8431014e183c30483c31161029e10a8005115e22b4313874d0e6617f40408152813b0c1c04e88b1115a029600288af013f189c3a289370b9e2ac204ec09d099e08bc3fe830700ca205c00288af12d21aaa04ec34b069a141a04bc005115e024624e87e0810f021c3f04065812e22c4048812710620194453863711560014457805d110a12fc3f0845d05260df448240979162024409388310c6e22ac00288af05e622b431d884904b20ad43fe82911152001404b4091916219a417980910c9e19f402e88848123019431b864903ca02442df840700ba026e22e88848123079403286490cd2024404d897d06422cbc41881190552004c2dc80b304f6021204dc63711560bcc00288af0c76212404887fd052222a404bc2c300f10246179815f028a04a2032c66905e613c400288af0c7601940a58149004e02442ac81190b5a049413f82a9001720c4005897280cb0bcc00288af11ea019402bc057110902460278027025d022e13d8a96801721242d58937000a22bc005824303f501c603888a481130aa407f835f070e03e40db408789122252039c019097a004c338804509fe01cc1a08b4700ff25841454073803208bc1b080ff086a0f42038c005093622ba037c005115e205c033c29f0fc1018600280a680a3001402888ae80370b5c11e82c5000a22bc14c83330be201b4517810b12d6003419c833701d606c40f886a703821c14033874700c2260c36584db049e032c166810f0222006a006c2d7047a1bc437786d10d96093c16582cd03ee03c403980cf001901b614c897480cf00143ab88ae80c3018400288af0532212411e82d70e8e260c127874f0d1e1d1449b86cb066617c426c833706720b34068806900e62482030c8490e8a24dc085405d800a22bc02bc4950fc1014e00288af0c4e014615287e0808f0a8c0eb403b936e17e201bc43d088619c40f98bad0d4a03ec08c898d04b9002e3f088490526067418982430016060a018c0510d9100962228665097e1424049863705ce117c08c8b41009e0fb407b401f8ad20e5c222801707ba051c010401797062bda009c2a9088610f407f801480230e14013400d817a001e35681d28003000431c80048003003400080c5000d00360008005001a1904044805d192d003600687ec800f0004003400d910200042498892800300340098001167615cc133400d8026004400080171102312401b802504ce15d400b88811892004c0008011006e009400684bd016a0e9421488cf118e20fc28587ed10120a3c0b0801f0486215c31f853d19061c8c32d86df099e114413540258cda041c01d862a803f004c41f8011119e05843f6828f1102312401b8017118e142c436800d13f212f436e80b50e42288a009c0010fda004c45e866b12f6220400f84871145007e0008013117a19ac3168809002e231c008897b031a21b41728381104a18ac46784a506fa0d8c497821d0e221c6423789370daa133c39f88570c7e2a1c46a40138fda126444084f10002326c05c85731356011c4bd4011802600444044013800229f42c5801280231fb40008915117a004441f855b0b0221b400b8b35118e20942ff82ec8023098c00880138002156c1334011947e000600b80010022007c2b180c1012e004a00fc011000200840d080170026316a008c0010fda228c2be8011046e0092008c011114600043f6801f00620ab43a08025890e220200fc011002e1a1c27e40118afa228c00087ed002e158c559858b12b6209441f842910da08ec54a86d9130622c433e801f01c218fc0544001800a014c44080570002112c2bc80aa8003009431e801700020b7418140018b7626ac008864108ba127c0004057802e2b0403380570c7a16ec008812d12b60dbc156848080af005c0364053802e231c4678ac1078e316445e801300ce))) (q (q (ReplayFast.packedGroup 6 0xdb42384101807200740708017000100b62d0802c81fb014c03040f396262c2a003c37f150e001c3d340ed8102007433880810cfa033408f815281c3000c00f405180a20382052c051014902de02880b681af01441ae40c380a22b02060c051018102ee02880f2816701441fe409f80a23012046c0511905021e028809e81070144526407580a22d9a036c051192d018602888d480870144043403f80a2233a019c051110100ae0288300803b19f43388093019a140c27f8a65023210f44d683c116821192001c051118e00e40288009119e142c412802b031613c4313874d0e8a1c8449b8b4500a6014446786270e8a24dc3a6872103761d1c3c28c8311aa046c4c0865501ea082c37f820d0376071c35b869b00060072016c671089a1844309843d026d00ae0288009119e142c1c08809104a1e14278862701761d1c3a687450e26260c3908937125e2d140dd8061005a23640158ac1132e24ec4ca88fb13020dac07a8213006608a2016c0510b0e233c4048381125e0fd441285f7005a01443c2803f0e52010a030c051119e142c0dd8b450f0a320c08d89810caa145c07a801d041901062ae8445027205045c181e703c218642d18117034500fe16d84d280130024013c6270e8e1c4c34d8745126e008e0298051118e17dc46a89f1018603f450685cf03ea105401180f504f9003633e850101ae02ac0298427148e1172004c0610316002428c803b00a221b43c2885716ce08f416b806d145e042c4b5800d048e0c4419c81f103621b0c046803f0082073c371802680c30024028851910da00ec030401185a60262004c009002200e602880b280230144040867d11b2157c58b813d107e041417b80cd02860bbc23885c314020532004c12f00a22364080814700a21acc28c88090702002405d80530b8d002602886270e9a1a343a389830e261e14199805311aa165c0048075110203b402887850666004436387ed007229840e8808280eb157403a41478eb20406040867d020219c409c8147019a054e237847109fe140c1dd844302320e740a6c29508c9051e04080510cfa04e461e41438abe0bbc2ef89b10b3228cc5e2827b03790416028822f0abe19c4576861b0b8a168c15f8627020a215a0a0c6710aba04e42228b01170504f65278103095504e62ae8c810042168c0358a75026f089c118413580de01c2097c051118d03de04880b9164d022e11784ab0ce20abc09780f702e6022c515408180a20204089c7a900a2044a099c11f005d02c6338822f055e02c4097c117064a0d9a096c2af007a277a083c0ff020d048e130809481cb067c47680e4823f0edc049400781ea001a049c0cd08dd01be049829700dd00ce313874713061c4c0e1803305c6047c0968122802308fc008412d85be086a094c811093a1f4a093c07f009d03de0d381a90aee00f2048c09106ae03dc03840a7877a029c237409186ae0242092c67d15ed01de03b829f0fbd041e5cf8106824305241558c68823b005c22f837315ea11bc5bc83c1087a140208ac3730223154c12b410f8192032c0274107933608c2081c1170b4503ee113820f0c2d033e21e80cf0a0903e62228a2881ef0a1403740f186f22cb2077c0cd08e103ae2b58a508007144c3d3816502b6058c00140e7814e11c2071c29b00dd007e0288080802f007c00b85b104a1038614f87ec81b31574129400587ce001206ac4b70009034e1f2800481a3138400240cf89be0012066c4dd0009032e25a8004819312c400240c789ce0012062c3e3000901ce15a807280eb01d455340c18366020205ec1e70f2902ee223808080d7157403540b98aca066a05ac2ab035902ce17a8080812b173404a40b18b46264a054c0e7015102ae25480048153203c15287d2814f0f3c00240a5904a020414c886c8003000412a4079800201e2017c001005d027e0008342813b0004393409b80022e6a04cc0010ef5025e00082c0812b00044034093800221aa048c0011079021e00086728103000446d407780022282038c001104501be00087ea80d300042c14067800215ea032c0010131018600088db10ae231c2e9880880bb0004146883d0c1a21aa02bc43f07ad014e31e800480a318e4002403b8c820012019c1350f9600cc12680d5043500c613c851115bd007610182410039000e0b4812100060fca013c30b00d20cd435681bf039a0b3a008c24103d9001e0fc8228800b1f84038805d000a22bc04880271152004445688b1000a22bc003885f0c7617c4028893a8023004444280931161009e00288af002223b40434011800a22bc0088086804b0254145401b8c2613e430a40119162001c42f8005115e09ec00884cf0c762124085801b0eba205c3458025171e20c2012c00710be00144578bbf06310046183800710be133c4b48052800f001445780070022133c2e28065102e1f8414f8980803b114c37040119162009c01288ad000a22bc03288170cd21f8414f80110c9e0b8416a82e9109208f424a88850c6e2eec00e4027800a22bc0328817004e019c03040278b2622c401288ad000e1714032881706661d1c3a68745004e1c4c3998937023216a425688ab114e104c50685cf026e17ec58a80f503de00c408e40278b2622c43348025115a001c2e2874d0e8a1ccc49b803b0cd2009445684c5004e16a430587031155) (ReplayFast.packedGroup 6 0x45c022401d800600cc16484ab175a102407785a2801b1d64005800514d60014003827f001a157c00e803d01d6029c11880bf01cd00761698006802306941498b0e801b000c0b8826c8017001c002827f001612cc023400b8006002c03c80068017001c002827f0022002c00680008017000c01a801d020e017c2f283bd09c60444502800a80231d640088006803b157c33b822f0259005e16882a7161d003e02e8004800f001400380098a720a945874007801e0014535800905ee001c004809d000619f4012845d08be0e4c61c400f8012001c00b800f0139006e0018bad03e6057c1988211071d005e00482f6801f008c0014009800a003c0048a6a801f001c007802f0ce20152007c0cd0ce219f40498a6509ae26b422e4009800e00d4015802e800f1d64002800714d6019404c801d0005001e002827f0132000c0328017153e2eb4618804f03ba02240638a96800b030400487c5000a020c4ba8006800b000c002800f17be155c00487c500a60184059862701ae1d144c08937099e173c1838075005225340a882a902fa2b3406d814b00fa021a007c009004e1f12004c0090059003633880308017078c00182a904f2253423a832506ed0026001800b000a002401c800f0036000c222855d0cfa053c012845d01d204fc04b800d0726026c55f80d103be099200dc005001200e400184450aba19f4006814f004a034402880e902e2168c095822b03b6006a007c003007200140048079007e008403584450aba19f4006802501a2003a01fc00302ee0aac06c4039800600140048671006201e2019c0030956040c0af403180060104011c5b50591002e03c8004801300141698758800b002401f80230016030c3e280310c4e260449d8745060e020c49b8029000a0272014c0430052027a018c02300720494016c033093a2c3a005c003035e00fc011819305a201243d48065001606941488061005a1a22005c023035e0124032800b006232ea024c003007e064c16880490e02069200ac00305522d54066802b02920d6c086812118622c4403d858501922724055401380060604299814900d1002e00580030ce20aa402581190196005406780fe8017000c0c9802100a615a400986710b7a097c07c800b01920e5411380570816108c2fa404980060aa454f825f0732035422e402980060aa4014825f009a05444a680af16220e1c0a483a0800b000c06682a900562d54024804b05e2032c577838300f6023c03480ab00a602dc0028a468093000c1548b55019a097c0648053038a0c1c13b8049015900c60018193019a0aa4009803116a22d54084814b021e021412f804996c2034c055402980060aa402482f101be0e0c1194009835e002429c4023804600a2012c0250005015600182b5019a299416480bd021d008e01181128013189c3a28937001228ba015c00306e60154049402381e6008c01f81af05a200ac0d2808304dd00d63388003029e0dcc01a80ff0646138c26b8c99074e12f409f8c30806b000c00982a9029e054400a804d00b60e9c07d827a805719f422f803508b9008e079803f025e142c0d784f108ce189c3a687450e4224dc2d583150376008c0d282430f1a028c1064023800604bc313874d0e42142c3a28937037606bc18a874f0d1e1d1c34d8713029e01440c588bf05aa008c29c807500560c4449d8337039609c2011c00300e6008c3e240518006051409d8b83024d00d60668373012630dc0558053148e0314078401d8032005e06a87488013014c0464003803e000c28c40078b9e03f2001c009003a069400380a9002e1f1400186270e8a16ac49b8539061a291432a85cf02ae17140308be10c7e01b200ec0070152000c3138745126e00ec00385390012005c0d7806d04ea28ba004c01f002e001c052803f0f8a24ec01d8074800f007c0048091003a00d4091881517ea02e400340358012007401a4009803a000400380dd00110076003801d0266033400b867d01ca117a00ec01d0eb100d600380f7053e312c03b401d806a048c00e4035800e0074048867701310076003800901322f7c0324007806a0b4400b803f0a322c3c14f86270e8a24dc3a6872112a2030c4c0865501ea007400381a4803b16ac49b829f0476058403184eb04d202840b34007802e1464587829f0c4e030c4c080510e9a1c8401f863f003a001a028c035002e01b2003c2c50e8a24dc3a68721007e0ccc1318006806b00ec28c8b0f053e005c3138745126e030c4c0865501060144244803480a3133c028849d00650146082846e800f001c31f8060803b105c05d4017802e007409a801701520076080801d002e0244058809504c2038c038401d803e007402880e0803b005c080808b00e201bc00e80808117040400b80910152048c02880ed025211141648105011614ac0da41018202007a082c3af076603fc12441018f660146028801681df034452b40eb82ea0892070c81509121f4a014c03509122c3a00bc029002e000407080dd97be0272014c039002e03842a980cd023e045401782ef01de00a433e87650156014c1f54087821e02aa00bc017003d00b63388569088a168401680f9022e0344116810f0a09005e089801f007600e4070801705ee040401c867d01c2117c066811d020a0374075808681bb16f406e8606820b19f457a80cd08be)) (q (ReplayFast.packedGroup 2 0x2c003800d026232ea005c007001a00540794007800600341c18bad05e2001c0c7800a801b2c3c00684950f5100360018005000e03cc13f8a9f0032013425e80e900ce00f405a807e80170e6402d8012800f002c007800b000a29ac001800b000e157c117800d0ce2007401e80370c32186c2d1801b0812) (ReplayFast.packedGroup 1 0xf803b000a002400080170009000600280110006001c03c8003000e0164079800504fe067c54f8019009a03a40004007800e004400240078006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438096 : (runProg 6 (evenMask 217) (s2438096,get4 s2438096 0) p2438096).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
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
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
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
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h44 h45 h52 h58 h59 h62 h63 h64 h76 h122 h125
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2438096 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z4041,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u71 Z1142 71),(R u70 Z1946 70),Z2890⟩,⟨⟨Z421,(R Z4111 u62 62),Z421,Z421⟩,Z1376,(R u44 Z2229 44),Z3321⟩,⟨(R u71 Z726 71),Z1531,(R Z2483 u108 108),Z3697⟩,⟨Z945,Z1701,Z2697,Z3932⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4059,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1191,(R u71 Z1994 71),(R u57 Z2928 57)⟩,⟨⟨Z477,Z4129,Z477,Z477⟩,Z1392,(R u125 Z2310 125),Z3386⟩,⟨(R u1 Z804 1),Z1563,(R (R Z2565 u52 52) u58 58),Z3789⟩,⟨Z985,Z1744,Z2780,Z3965⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4077,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u57 Z1226 57),Z2049,(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨Z610,Z4148,Z610,Z610⟩,(R Z1426 u76 76),Z2368,Z3519⟩,⟨Z878,Z1616,Z2626,Z3841⟩,⟨(R Z1051 u69 69),Z1795,Z2803,Z4000⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4094,(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1321 u122 122),(R (R (R Z2167 u105 105) u108 108) u122 122),Z3302⟩,⟨(R u70 Z674 70),(R Z1505 u62 62),Z2412,Z3591⟩,⟨Z907,Z1635,Z2681,Z3885⟩,⟨(R u70 Z1099 70),(R (R Z1874 u5 5) u45 45),Z2835,(R (R Z4023 u45 45) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4046 u62 62),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u71 Z1150 71),(R u70 Z1951 70),Z2901⟩,⟨⟨Z437,Z4116,Z437,Z437⟩,Z1380,(R u44 Z2233 44),Z3331⟩,⟨(R u71 Z732 71),Z1535,(R Z2487 u108 108),Z3757⟩,⟨Z950,Z1721,(R Z2721 u61 61),Z3940⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4064,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1200,(R u71 Z2002 71),Z3096⟩,⟨⟨Z512,(R Z4134 u45 45),Z512,Z512⟩,Z1402,(R Z2324 u105 105),Z3415⟩,⟨(R u65 Z830 65),Z1572,Z2583,Z3817⟩,⟨Z999,Z1760,Z2787,Z3971⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z4081 u45 45),(R u70 Z277 70),(R u70 Z277 70)⟩,Z1237,Z2060,(R u125 Z3192 125)⟩,⟨⟨(R Z627 u69 69),Z4153,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1439,Z2374,Z3550⟩,⟨Z886,Z1620,(R (R Z2641 u113 113) u123 123),Z3860⟩,⟨(R Z1056 u69 69),(R Z1822 u52 52),(R u63 Z2808 63),Z4009⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z4098,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R Z1346 u59 59),Z2181,Z3306⟩,⟨(R u7 Z688 7),Z1511,Z2421,Z3611⟩,⟨Z919,Z1639,Z2685,Z3906⟩,⟨Z1105,(R Z1900 u69 69),Z2844,(R Z4027 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4051,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u71 Z1156 71),(R u7 Z1967 7),Z2906⟩,⟨⟨Z454,Z4120,Z454,Z454⟩,Z1384,(R u44 Z2237 44),Z3341⟩,⟨Z758,(R u63 Z1544 63),(R u57 Z2497 57),Z3775⟩,⟨(R Z973 u52 52),Z1727,(R Z2749 u113 113),Z3953⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4068 u45 45),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1210,Z2011,(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨(R Z521 u76 76),(R (R Z4138 u45 45) u62 62),(R Z521 u76 76),(R Z521 u76 76)⟩,Z1408,Z2357,Z3446⟩,⟨Z854,(R Z1586 u127 127),(R (R Z2591 u113 113) u122 122),Z3828⟩,⟨Z1003,Z1775,Z2792,(R Z3976 u62 62)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4085,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R Z1293 u58 58),(R u57 Z2078 57),(R u63 Z3231 63)⟩,⟨⟨(R u6 Z644 6),Z4158,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1453 u61 61),(R u63 Z2388 63),Z3566⟩,⟨Z895,Z1625,(R (R Z2646 u113 113) u123 123),Z3866⟩,⟨(R u6 Z1073 6),Z1841,(R u63 Z2815 63),(R Z4015 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z4103,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1354,(R (R (R Z2219 u105 105) u108 108) u123 123),Z3310⟩,⟨(R u7 Z701 7),Z1519,Z2435,Z3616⟩,⟨Z928,(R u1 Z1653 1),Z2689,Z3918⟩,⟨(R u7 Z1120 7),(R u6 Z1912 6),(R Z2856 u127 127),Z4033⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4055,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1181,(R u7 Z1978 7),Z2910⟩,⟨⟨(R Z469 u76 76),Z4125,(R Z469 u76 76),(R Z469 u76 76)⟩,Z1388,(R u44 Z2241 44),Z3380⟩,⟨Z781,(R u63 Z1552 63),(R u57 Z2505 57),Z3783⟩,⟨Z978,Z1736,Z2760,Z3960⟩⟩,⟨⟨⟨Z161,Z4072,Z161,Z161⟩,Z1215,Z2042,(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨(R u44 Z540 44),Z4143,(R u44 Z540 44),(R u44 Z540 44)⟩,Z1416,Z2361,Z3508⟩,⟨Z872,(R Z1610 u64 64),(R (R Z2615 u52 52) u59 59),Z3833⟩,⟨Z1035,Z1783,Z2797,Z3994⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4090,(R u71 Z309 71),(R u71 Z309 71)⟩,(R (R Z1317 u89 89) u122 122),Z2126,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R u70 Z664 70),(R Z4163 u62 62),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1486,(R u63 Z2401 63),Z3574⟩,⟨Z900,Z1630,Z2677,Z3881⟩,⟨(R u70 Z1091 70),(R Z1849 u108 108),(R u63 Z2821 63),(R Z4019 u76 76)⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4107,(R u65 Z396 65),(R u65 Z396 65)⟩,(R (R Z1372 u89 89) u123 123),(R u44 Z2225 44),(R Z3314 u127 127)⟩,⟨(R u71 Z717 71),Z1525,Z2469,Z3645⟩,⟨Z935,(R u65 Z1679 65),Z2693,Z3925⟩,⟨(R u7 Z1127 7),(R u70 Z1935 70),(R (R Z2880 u52 52) u64 64),Z4037⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4042,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u71 Z1144 71),(R u70 Z1947 70),Z2895⟩,⟨⟨Z424,Z4113,Z424,Z424⟩,Z1377,(R u44 Z2230 44),Z3323⟩,⟨(R u71 Z727 71),Z1532,(R Z2484 u108 108),Z3746⟩,⟨Z947,Z1707,Z2698,Z3934⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4060,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1194,(R u71 Z1997 71),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z480,(R Z4130 u62 62),Z480,Z480⟩,Z1393,(R u125 Z2316 125),Z3388⟩,⟨(R u1 Z806 1),Z1565,(R (R Z2567 u52 52) u58 58),Z3792⟩,⟨Z986,Z1745,Z2783,Z3966⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4078,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u57 Z1229 57),Z2051,(R (R u125 Z3155 125) u127 127)⟩,⟨⟨Z612,Z4149,Z612,Z612⟩,(R Z1427 u76 76),Z2369,Z3545⟩,⟨Z880,Z1617,Z2627,Z3854⟩,⟨(R Z1053 u69 69),Z1796,Z2804,Z4001⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4095,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1322,(R (R Z2168 u105 105) u122 122),Z3303⟩,⟨(R u70 Z676 70),Z1508,Z2413,Z3593⟩,⟨Z911,Z1636,Z2682,Z3886⟩,⟨(R u70 Z1100 70),Z1880,Z2836,(R Z4024 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4048,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u71 Z1152 71),Z1952,Z2902⟩,⟨⟨Z440,Z4117,Z440,Z440⟩,Z1381,(R u44 Z2234 44),Z3333⟩,⟨Z739,(R u63 Z1538 63),(R u57 Z2490 57),Z3758⟩,⟨Z951,Z1722,(R Z2722 u61 61),Z3946⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4065,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1202,(R u71 Z2003 71),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨Z513,(R Z4135 u45 45),Z513,Z513⟩,Z1403,Z2329,Z3417⟩,⟨(R (R Z840 u89 89) u113 113),(R Z1582 u127 127),Z2586,Z3823⟩,⟨Z1000,Z1763,Z2788,Z3972⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4082,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1269,Z2061,Z3198⟩,⟨⟨(R Z628 u69 69),Z4154,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1450 u61 61),Z2377,Z3555⟩,⟨Z889,Z1621,(R (R Z2642 u113 113) u123 123),Z3861⟩,⟨Z1057,Z1826,(R u63 Z2811 63),Z4010⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z4099,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R Z1347 u59 59),Z2183,Z3307⟩,⟨(R u7 Z694 7),Z1512,(R Z2432 u127 127),Z3613⟩,⟨Z924,(R u1 Z1644 1),Z2686,Z3908⟩,⟨(R u7 Z1113 7),(R Z1901 u69 69),Z2845,(R Z4029 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4052,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1158,(R u7 Z1968 7),Z2907⟩,⟨⟨Z457,(R Z4121 u62 62),Z457,Z457⟩,Z1385,(R u44 Z2238 44),Z3372⟩,⟨Z761,(R u63 Z1547 63),(R u57 Z2499 57),Z3776⟩,⟨(R Z975 u52 52),Z1730,Z2753,Z3956⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4069,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1212,Z2019,(R (R Z3103 u108 108) u123 123)⟩,⟨⟨(R Z522 u76 76),Z4140,(R Z522 u76 76),(R Z522 u76 76)⟩,Z1410,Z2358,Z3472⟩,⟨Z856,Z1587,(R (R Z2592 u113 113) u122 122),Z3829⟩,⟨(R Z1025 u5 5),Z1777,Z2793,Z3984⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4086,(R u71 Z301 71),(R u71 Z301 71)⟩,(R Z1294 u58 58),(R u57 Z2080 57),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u6 Z647 6),Z4159,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1475 u89 89),(R u63 Z2390 63),Z3568⟩,⟨Z896,Z1626,Z2674,Z3868⟩,⟨(R u6 Z1077 6),(R Z1846 u108 108),(R u63 Z2817 63),(R Z4016 u76 76)⟩⟩,⟨⟨⟨(R u1 Z373 1),(R Z4104 u45 45),(R u1 Z373 1),(R u1 Z373 1)⟩,Z1356,(R (R (R Z2220 u105 105) u108 108) u123 123),(R Z3311 u127 127)⟩,⟨(R u7 Z704 7),Z1520,(R Z2459 u64 64),Z3619⟩,⟨Z929,(R u1 Z1655 1),Z2690,Z3920⟩,⟨(R u7 Z1122 7),(R u6 Z1915 6),(R Z2857 u127 127),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4056,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1184,(R u71 Z1988 71),Z2911⟩,⟨⟨Z472,Z4126,Z472,Z472⟩,Z1389,(R u44 Z2242 44),Z3382⟩,⟨(R Z786 u76 76),(R u63 Z1553 63),Z2541,Z3784⟩,⟨Z979,Z1741,Z2765,(R Z3961 u45 45)⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4073,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u57 Z1220 57),Z2043,(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨Z580,Z4144,Z580,Z580⟩,Z1419,Z2362,Z3509⟩,⟨Z873,(R Z1612 u64 64),(R (R Z2616 u52 52) u59 59),Z3835⟩,⟨Z1037,Z1786,Z2800,(R Z3997 u45 45)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4091,(R u71 Z310 71),(R u71 Z310 71)⟩,(R (R Z1318 u89 89) u122 122),Z2161,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨(R u70 Z667 70),(R Z4165 u62 62),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1487,(R Z2404 u45 45),Z3575⟩,⟨Z902,Z1632,Z2678,Z3882⟩,⟨(R u70 Z1093 70),(R Z1850 u108 108),(R u63 Z2823 63),(R Z4020 u76 76)⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4108,(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1373 u123 123),(R u44 Z2226 44),Z3317⟩,⟨(R u71 Z720 71),Z1526,Z2470,Z3654⟩,⟨Z937,(R (R Z1687 u105 105) u113 113),Z2694,Z3926⟩,⟨(R u7 Z1129 7),(R u70 Z1938 70),(R (R Z2881 u52 52) u64 64),Z4038⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4043,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u71 Z1146 71),(R u70 Z1949 70),Z2897⟩,⟨⟨Z431,(R Z4114 u45 45),Z431,Z431⟩,Z1378,(R u44 Z2231 44),Z3324⟩,⟨(R u71 Z729 71),Z1533,Z2485,Z3754⟩,⟨Z948,Z1710,Z2699,(R Z3935 u62 62)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z4061 u62 62),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1196,(R u71 Z1999 71),Z3052⟩,⟨⟨Z484,(R Z4132 u45 45),Z484,Z484⟩,Z1394,(R u125 Z2318 125),Z3390⟩,⟨(R u65 Z821 65),Z1566,Z2579,Z3803⟩,⟨Z994,Z1746,Z2785,Z3968⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4079,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u57 Z1234 57),Z2054,(R u125 Z3186 125)⟩,⟨⟨Z613,Z4150,Z613,Z613⟩,Z1428,Z2371,Z3546⟩,⟨Z882,Z1618,Z2630,Z3858⟩,⟨(R Z1054 u69 69),Z1798,Z2806,Z4004⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4096,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R Z1344 u59 59),(R (R Z2169 u108 108) u122 122),Z3304⟩,⟨(R u70 Z677 70),Z1509,Z2415,Z3602⟩,⟨Z913,Z1637,Z2683,Z3897⟩,⟨(R u70 Z1102 70),Z1883,Z2838,(R Z4025 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4049,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u71 Z1153 71),Z1958,Z2903⟩,⟨⟨Z443,Z4118,Z443,Z443⟩,Z1382,(R u44 Z2235 44),Z3335⟩,⟨Z749,(R u63 Z1541 63),(R u57 Z2493 57),Z3762⟩,⟨Z952,Z1724,(R Z2726 u61 61),Z3948⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4066,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1204,(R u71 Z2004 71),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z516,(R Z4136 u45 45),Z516,Z516⟩,Z1405,(R (R Z2354 u45 45) u62 62),Z3443⟩,⟨Z845,(R Z1583 u127 127),(R (R Z2588 u113 113) u122 122),Z3826⟩,⟨Z1001,Z1768,Z2790,Z3973⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4083,(R u70 Z279 70),(R u70 Z279 70)⟩,(R Z1291 u58 58),Z2063,Z3200⟩,⟨⟨(R u6 Z635 6),Z4155,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1451 u61 61),Z2381,Z3563⟩,⟨Z892,Z1622,(R Z2643 u113 113),Z3862⟩,⟨(R u6 Z1060 6),Z1828,Z2812,(R Z4011 u62 62)⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),(R Z4100 u62 62),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1348 u59 59),Z2214,Z3308⟩,⟨(R u7 Z695 7),Z1513,(R Z2433 u127 127),Z3614⟩,⟨Z925,(R u1 Z1647 1),Z2687,Z3912⟩,⟨(R u7 Z1116 7),(R Z1904 u69 69),(R Z2853 u127 127),(R (R Z4030 u62 62) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4053,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1163,(R u7 Z1973 7),Z2908⟩,⟨⟨Z466,(R Z4123 u45 45),Z466,Z466⟩,Z1386,(R u44 Z2239 44),Z3373⟩,⟨Z769,(R u63 Z1549 63),(R u57 Z2502 57),Z3778⟩,⟨(R Z976 u52 52),Z1731,Z2754,Z3957⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4070,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1213,Z2025,(R (R Z3104 u108 108) u122 122)⟩,⟨⟨(R Z525 u76 76),Z4141,(R Z525 u76 76),(R Z525 u76 76)⟩,Z1412,Z2359,Z3500⟩,⟨Z860,Z1601,(R Z2593 u122 122),Z3830⟩,⟨(R Z1027 u5 5),Z1778,Z2794,Z3987⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4087,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1306,(R Z2086 u45 45),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u6 Z650 6),(R Z4160 u62 62),(R u6 Z650 6),(R u6 Z650 6)⟩,Z1481,(R u63 Z2392 63),Z3570⟩,⟨Z897,Z1627,Z2675,Z3875⟩,⟨(R u70 Z1086 70),(R Z1847 u108 108),Z2819,(R Z4017 u76 76)⟩⟩,⟨⟨⟨(R u1 Z377 1),Z4105,(R u1 Z377 1),(R u1 Z377 1)⟩,(R (R Z1370 u89 89) u123 123),(R (R Z2222 u105 105) u123 123),(R Z3312 u127 127)⟩,⟨(R u7 Z706 7),Z1522,Z2464,Z3620⟩,⟨Z931,(R u65 Z1670 65),Z2691,(R Z3921 u45 45)⟩,⟨(R u7 Z1124 7),(R u6 Z1924 6),(R Z2858 u127 127),Z4035⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4057,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1186,(R u71 Z1991 71),(R u57 Z2926 57)⟩,⟨⟨(R Z473 u76 76),Z4127,(R Z473 u76 76),(R Z473 u76 76)⟩,Z1390,(R u44 Z2243 44),Z3384⟩,⟨(R Z787 u76 76),Z1555,(R (R Z2562 u52 52) u58 58),Z3786⟩,⟨Z981,Z1742,Z2766,(R Z3962 u45 45)⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4074,(R Z189 u76 76),(R Z189 u76 76)⟩,(R u57 Z1223 57),Z2045,(R u125 (R u121 Z3148 121) 125)⟩,⟨⟨(R (R Z602 u5 5) u45 45),(R Z4145 u62 62),(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,(R Z1422 u76 76),Z2366,Z3512⟩,⟨Z875,Z1614,(R (R Z2618 u52 52) u59 59),Z3837⟩,⟨Z1041,Z1789,Z2801,(R Z3998 u45 45)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4092,(R u71 Z311 71),(R u71 Z311 71)⟩,(R (R Z1319 u89 89) u122 122),(R (R (R Z2164 u105 105) u108 108) u122 122),(R u63 (R (R Z3237 u59 59) u61 61) 63)⟩,⟨(R u70 Z670 70),Z1492,Z2409,Z3577⟩,⟨Z903,Z1633,Z2679,Z3883⟩,⟨(R u70 Z1095 70),(R Z1851 u108 108),(R u63 Z2824 63),(R Z4021 u76 76)⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4109,(R u65 Z405 65),(R u65 Z405 65)⟩,(R (R Z1374 u89 89) u123 123),(R u44 Z2227 44),Z3319⟩,⟨(R u71 Z721 71),Z1529,Z2476,Z3661⟩,⟨Z939,Z1693,Z2695,Z3928⟩,⟨(R u7 Z1130 7),(R u70 Z1941 70),(R (R Z2884 u52 52) u64 64),(R Z4039 u45 45)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4045,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u71 Z1148 71),(R u70 Z1950 70),Z2899⟩,⟨⟨Z433,Z4115,Z433,Z433⟩,Z1379,(R u44 Z2232 44),Z3328⟩,⟨(R u71 Z730 71),Z1534,(R Z2486 u108 108),Z3756⟩,⟨Z949,Z1715,Z2700,(R Z3936 u62 62)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4063,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1198,(R u71 Z2000 71),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z490,(R Z4133 u45 45),Z490,Z490⟩,Z1395,(R u125 Z2322 125),Z3412⟩,⟨(R u65 Z824 65),Z1571,Z2580,Z3805⟩,⟨Z998,Z1754,Z2786,Z3970⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4080,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u57 Z1235 57),Z2059,(R u125 Z3187 125)⟩,⟨⟨Z619,(R Z4151 u62 62),Z619,Z619⟩,Z1430,Z2372,Z3547⟩,⟨Z884,Z1619,Z2639,Z3859⟩,⟨(R Z1055 u69 69),Z1799,Z2807,Z4007⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4097,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R Z1345 u59 59),Z2170,Z3305⟩,⟨(R u70 Z679 70),Z1510,Z2419,Z3610⟩,⟨Z916,Z1638,Z2684,(R Z3904 u76 76)⟩,⟨(R u70 Z1103 70),Z1889,Z2839,(R Z4026 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4050,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u71 Z1155 71),(R u7 Z1965 7),Z2904⟩,⟨⟨Z453,Z4119,Z453,Z453⟩,Z1383,(R u44 Z2236 44),Z3339⟩,⟨Z755,(R u63 Z1543 63),(R u57 Z2496 57),Z3763⟩,⟨Z953,Z1725,(R u125 Z2728 125),Z3952⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4067,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1207,Z2005,(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨Z519,(R Z4137 u45 45),Z519,Z519⟩,Z1406,Z2356,Z3445⟩,⟨Z847,(R Z1584 u127 127),(R (R Z2589 u113 113) u122 122),Z3827⟩,⟨Z1002,Z1774,Z2791,(R Z3975 u62 62)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4084,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R Z1292 u58 58),(R u57 Z2067 57),(R Z3210 u122 122)⟩,⟨⟨(R u6 Z638 6),(R Z4156 u62 62),(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1452 u61 61),Z2382,Z3564⟩,⟨Z894,Z1623,(R (R Z2644 u113 113) u123 123),Z3864⟩,⟨(R u6 Z1069 6),Z1837,(R u63 Z2814 63),(R Z4012 u62 62)⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z4102,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1353,(R (R (R Z2217 u105 105) u108 108) u123 123),Z3309⟩,⟨(R u7 Z697 7),Z1518,(R Z2434 u127 127),Z3615⟩,⟨Z926,(R u1 Z1649 1),Z2688,Z3916⟩,⟨(R u7 Z1118 7),Z1905,(R Z2854 u127 127),Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4054 u45 45),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1170,(R u7 Z1976 7),Z2909⟩,⟨⟨(R Z468 u76 76),Z4124,(R Z468 u76 76),(R Z468 u76 76)⟩,Z1387,(R u44 Z2240 44),Z3376⟩,⟨Z775,(R u63 Z1550 63),(R u57 Z2503 57),Z3780⟩,⟨(R Z977 u52 52),Z1733,Z2759,Z3958⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4071,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1214,Z2028,(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨Z528,Z4142,Z528,Z528⟩,Z1414,Z2360,Z3501⟩,⟨Z863,(R Z1609 u64 64),Z2594,Z3832⟩,⟨Z1031,Z1780,Z2796,Z3989⟩⟩,⟨⟨⟨(R u71 Z308 71),(R Z4088 u62 62),(R u71 Z308 71),(R u71 Z308 71)⟩,Z1309,Z2117,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u70 Z661 70),Z4162,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1482,(R u63 Z2399 63),Z3572⟩,⟨Z898,Z1629,Z2676,Z3880⟩,⟨(R u70 Z1089 70),Z1848,(R u63 Z2820 63),(R Z4018 u76 76)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4106,(R u1 Z379 1),(R u1 Z379 1)⟩,(R (R Z1371 u89 89) u123 123),(R u44 Z2224 44),(R Z3313 u127 127)⟩,⟨(R u71 Z714 71),Z1523,Z2465,Z3632⟩,⟨Z933,(R u65 Z1673 65),Z2692,(R Z3922 u45 45)⟩,⟨(R u7 Z1126 7),(R u6 Z1925 6),Z2859,Z4036⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4058,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1187,(R u71 Z1993 71),(R u57 Z2927 57)⟩,⟨⟨Z474,Z4128,Z474,Z474⟩,Z1391,(R u125 Z2305 125),Z3385⟩,⟨(R u1 Z795 1),Z1562,(R (R Z2563 u52 52) u58 58),Z3787⟩,⟨Z984,Z1743,(R Z2777 u62 62),Z3963⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z4075 u62 62),(R u6 Z261 6),(R u6 Z261 6)⟩,(R u57 Z1225 57),Z2048,(R u125 (R u121 Z3149 121) 125)⟩,⟨⟨Z607,Z4147,Z607,Z607⟩,(R Z1425 u76 76),Z2367,Z3515⟩,⟨Z876,Z1615,(R (R Z2619 u52 52) u59 59),Z3839⟩,⟨Z1043,Z1794,Z2802,Z3999⟩⟩,⟨⟨⟨(R u71 Z312 71),(R Z4093 u45 45),(R u71 Z312 71),(R u71 Z312 71)⟩,(R (R Z1320 u89 89) u122 122),(R (R (R Z2166 u105 105) u108 108) u122 122),Z3301⟩,⟨(R u70 Z673 70),Z1493,Z2410,Z3579⟩,⟨Z905,Z1634,Z2680,Z3884⟩,⟨(R u70 Z1097 70),Z1852,Z2833,(R Z4022 u76 76)⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z4110,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1375,(R u44 Z2228 44),Z3320⟩,⟨(R u71 Z723 71),Z1530,(R Z2482 u108 108),Z3663⟩,⟨Z942,Z1696,Z2696,Z3930⟩,⟨(R u71 Z1139 71),(R u70 Z1944 70),Z2887,Z4040⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438096 ok2438096)
