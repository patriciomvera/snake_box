import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s2460741 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 132507191877809) (lf 286725) (lf 286725)) (node (lf 2886000675) (lf 16912449543) (lf 2886000675) (lf 2886000675)) (lf 104466155389082) (lf 5839151123)) (node (node (lf 647185) (lf 17114718399) (lf 647185) (lf 647185)) (node (lf 8560081976655523119240) (lf 131953475846196) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 140200686117051) (lf 122060489179290)) (node (node (lf 7822122132367603810436) (lf 3195173) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12819226795) (lf 117111747322053) (lf 59380607778852)) (node (node (lf 981886983952629915) (lf 3342703) (lf 981886983952629915) (lf 981886983952629915)) (lf 3422871575) (lf 129207314768067) (lf 68726792478765))) (node (node (node (lf 1597603) (lf 679987) (lf 1597603) (lf 1597603)) (node (lf 3557105701) (lf 14227767313) (lf 3557105701) (lf 3557105701)) (lf 68723570810925) (lf 14497259668)) (node (node (lf 927837191354318982) (lf 1157564759124345024) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129205167038635) (lf 117660629778496) (lf 129205167038635) (lf 129205167038635)) (lf 292768064666533936) (lf 68725718556701)) (node (node (lf 711652314142883974) (lf 3277117) (lf 711652314142883974) (lf 711652314142883974)) (lf 91882494649641645491191824) (lf 118210990497987) (lf 7584161833)) (node (node (lf 12684861595) (lf 12482723845) (lf 12684861595) (lf 12684861595)) (lf 8120639529) (lf 13758980293) (lf 1135039063399416012))) (node (node (node (lf 1122439) (lf 136904835801273) (lf 1122439) (lf 1122439)) (node (lf 335911) (lf 92369177608216) (lf 335911) (lf 335911)) (lf 106115557138589) (lf 14967038103)) (node (node (lf 3422740499) (lf 3293449) (lf 3422740499) (lf 3422740499)) (node (lf 4094009381) (lf 119860995244116) (lf 4094009381) (lf 4094009381)) (lf 141300197728417) (lf 69825364451359)) (node (node (lf 119307817394327) (lf 3195211) (lf 119307817394327) (lf 119307817394327)) (lf 434227) (lf 128106595147973) (lf 132506789159081)) (node (node (lf 3468267126628559306774) (lf 16643981317) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 136901614280873) (lf 7449862223) (lf 7449960527))) (node (node (node (lf 368645) (lf 140754468831420) (lf 368645) (lf 368645)) (node (lf 3837174995301750325284) (lf 109962437656616) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 69823350956091) (lf 1117012018828214424)) (node (node (lf 46732801155093) (lf 3227925) (lf 46732801155093) (lf 46732801155093)) (node (lf 3288719403) (lf 139652607492186) (lf 3288719403) (lf 3288719403)) (lf 13356277955) (lf 6376104017)) (node (node (lf 50031738740763) (lf 3342685) (lf 50031738740763) (lf 50031738740763)) (lf 270246767524986900) (lf 8560262142083443753096) (lf 130307900137643)) (node (node (lf 4362346527) (lf 12885426183) (lf 4362346527) (lf 4362346527)) (lf 34638576115739) (lf 62127843418185) (lf 1080995317913600174)))) (node (node (node (node (lf 286739) (lf 141303419347153) (lf 286739) (lf 286739)) (node (lf 11208532131) (lf 10200743953) (lf 11208532131) (lf 11208532131)) (lf 35738222026781) (lf 1744981)) (node (node (lf 647199) (lf 141304359002361) (lf 647199) (lf 647199)) (node (lf 1400875) (lf 105565599039546) (lf 1400875) (lf 1400875)) (lf 140200551866527) (lf 6241869853)) (node (node (lf 47830433718291) (lf 3162411) (lf 47830433718291) (lf 47830433718291)) (lf 16040583343) (lf 954875284611965060) (lf 7382827046)) (node (node (lf 1946378261) (lf 1105925) (lf 1946378261) (lf 1946378261)) (lf 30789681332246) (lf 1679437) (lf 68727060930637))) (node (node (node (lf 172037) (lf 2089175) (lf 172037) (lf 172037)) (node (lf 99517145063587) (lf 14630469649) (lf 99517145063587) (lf 99517145063587)) (lf 95509714816837451367415836) (lf 52232641470535)) (node (node (lf 401425) (lf 3187075) (lf 401425) (lf 401425)) (node (lf 129205167022243) (lf 136352327729216) (lf 129205167022243) (lf 129205167022243)) (lf 292766964886405152) (lf 6376087631)) (node (node (lf 1253401) (lf 3350935) (lf 1253401) (lf 1253401)) (lf 132503030849709) (lf 963880284776317062) (lf 8121098345)) (node (node (lf 846764701413228692) (lf 13422362629) (lf 846764701413228692) (lf 846764701413228692)) (lf 66524816023605) (lf 15906480325) (lf 1135039063399170220))) (node (node (node (lf 1122313) (lf 8389492828) (lf 1122313) (lf 1122313)) (node (lf 385063) (lf 109961363914776) (lf 385063) (lf 385063)) (lf 139100905971885) (lf 136903762043093)) (node (node (lf 3025491222364862709779) (lf 3244301) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 11879686315) (lf 138552693194836) (lf 11879686315) (lf 11879686315)) (lf 9445602264933595545776) (lf 122610245099727)) (node (node (lf 119307280490633) (lf 3342667) (lf 119307280490633) (lf 119307280490633)) (lf 483379) (lf 128107132035269) (lf 131957033337000)) (node (node (lf 14966595743) (lf 17046683653) (lf 14966595743) (lf 14966595743)) (lf 136902151184537) (lf 13893198023) (lf 8523735119))) (node (node (node (lf 9887797121271134814212) (lf 8523726910) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 97318121824421) (lf 128654135607336) (lf 97318121824421) (lf 97318121824421)) (lf 69823350956079) (lf 51133398278219)) (node (node (lf 83418980840616371454885892) (lf 3211543) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 3154468903) (lf 139653681234026) (lf 3154468903) (lf 3154468903)) (lf 1613893) (lf 6308986960)) (node (node (lf 10404369013426501156891) (lf 3318163) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 103916265447573) (lf 58829979607107) (lf 1071986469458493610)) (node (node (lf 4362346521) (lf 14227767303) (lf 4362346521) (lf 4362346521)) (lf 279256166205636634) (lf 114912858317001) (lf 62129856946281)))) (node (node (node (node (lf 1204357) (lf 132506789224625) (lf 1204357) (lf 1204357)) (node (lf 1351717) (lf 12080021521) (lf 1351717) (lf 1351717)) (lf 68723570860085) (lf 51132995510293)) (node (node (lf 1433745) (lf 141304358969537) (lf 1433745) (lf 1433745)) (node (lf 58827831861283) (lf 119859250413626) (lf 58827831861283) (lf 58827831861283)) (lf 1144019871287591070) (lf 68725718605901)) (node (node (lf 2080563219) (lf 3309867) (lf 2080563219) (lf 2080563219)) (lf 62125695688745) (lf 47834058006599) (lf 7382548518)) (node (node (lf 4093911069) (lf 1089553) (lf 4093911069) (lf 4093911069)) (lf 4362543157) (lf 7315497035) (lf 110016824881924623630434348))) (node (node (node (lf 1220741) (lf 17249018073) (lf 1220741) (lf 1220741)) (node (lf 810740302977712260) (lf 16107044881) (lf 810740302977712260) (lf 810740302977712260)) (lf 106115557187741) (lf 51682885648454)) (node (node (lf 1450129) (lf 3260675) (lf 1450129) (lf 1450129)) (node (lf 1417261) (lf 117661166649416) (lf 1417261) (lf 1417261)) (lf 106115691389105) (lf 8523604055)) (node (node (lf 252219172996694036) (lf 3293509) (lf 252219172996694036) (lf 252219172996694036)) (lf 106114751766697) (lf 44535120453701) (lf 8121032745)) (node (node (lf 4228128799) (lf 14362001413) (lf 4228128799) (lf 4228128799)) (lf 35737953443865) (lf 5436465223) (lf 62129856929871))) (node (node (node (lf 79791760605864921497911300) (lf 68726725247036) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 95668720124038) (lf 128653061865496) (lf 95668720124038) (lf 95668720124038)) (lf 9298023808194401697948) (lf 136903762043033)) (node (node (lf 84672462880915) (lf 3162383) (lf 84672462880915) (lf 84672462880915)) (node (lf 11879686309) (lf 131955757547606) (lf 11879686309) (lf 11879686309)) (lf 9445602263833815416992) (lf 140202699612319)) (node (node (lf 7969714099905612644488) (lf 3260753) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3959840787) (lf 128106595131529) (lf 61030211084331)) (node (node (lf 12819095703) (lf 1187975) (lf 12819095703) (lf 12819095703)) (lf 1116994424494424216) (lf 16040714439) (lf 132507192090831))) (node (node (node (lf 1286277) (lf 69826371108926) (lf 1286277) (lf 1286277)) (node (lf 101716168335497) (lf 139649252048936) (lf 101716168335497) (lf 101716168335497)) (lf 8523341883) (lf 423388948615217178)) (node (node (lf 99516339626131) (lf 3195163) (lf 99516339626131) (lf 99516339626131)) (node (lf 7449468967) (lf 138555109113976) (lf 7449468967) (lf 7449468967)) (lf 5704818755) (lf 6174670880)) (node (node (lf 120407060603027) (lf 3244397) (lf 120407060603027) (lf 120407060603027)) (lf 101167217803412) (lf 120410416455883) (lf 7584194667)) (node (node (lf 725166411895472272) (lf 14630469639) (lf 725166411895472272) (lf 725166411895472272)) (lf 105016045559979) (lf 1080978823360118928) (lf 62129722499121)))) (node (node (node (node (lf 1335431) (lf 8892402629997261095088) (lf 1335431) (lf 1335431)) (node (lf 3020202019) (lf 12885426193) (lf 3020202019) (lf 3020202019)) (lf 35738221977629) (lf 50583239688212)) (node (node (lf 1695879) (lf 141304224686273) (lf 1695879) (lf 1695879)) (node (lf 102816082665643) (lf 138550948364346) (lf 102816082665643) (lf 102816082665643)) (lf 35738356162593) (lf 6241820701)) (node (node (lf 84023517438318590189256710) (lf 3260721) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 62126769446957) (lf 5839052867) (lf 860233)) (node (node (lf 6241624093) (lf 11274616837) (lf 6241624093) (lf 6241624093)) (lf 4362543145) (lf 6241755205) (lf 139104127639757))) (node (node (node (lf 73735) (lf 16711884985) (lf 73735) (lf 73735)) (node (lf 2751782947) (lf 16912449553) (lf 2751782947) (lf 2751782947)) (lf 139100906021045) (lf 14967054551)) (node (node (lf 1812111379) (lf 3350935) (lf 1812111379) (lf 1812111379)) (node (lf 7315234859) (lf 136352864600136) (lf 7315234859) (lf 7315234859)) (lf 141300197744801) (lf 52232909938767)) (node (node (lf 88520954929301) (lf 3227975) (lf 88520954929301) (lf 88520954929301)) (lf 7084346957107568115856) (lf 468418346611163204) (lf 62129453998121)) (node (node (lf 6375596059) (lf 15704342533) (lf 6375596059) (lf 6375596059)) (lf 106115288703145) (lf 6375989323) (lf 7584210991))) (node (node (node (lf 7379454313395251101828) (lf 140754468831420) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 22542605918217) (lf 139648178307096) (lf 22542605918217) (lf 22542605918217)) (lf 1564735) (lf 136903761928345)) (node (node (lf 46731190509587) (lf 3293455) (lf 46731190509587) (lf 46731190509587)) (node (lf 15906218149) (lf 128657491050586) (lf 15906218149) (lf 15906218149)) (lf 5570601027) (lf 1004422578034032798)) (node (node (lf 7969822190145161560200) (lf 3227987) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 29140480991253) (lf 7969930299079227113608) (lf 495455339819909162)) (node (node (lf 1318945) (lf 12080021511) (lf 1318945) (lf 1318945)) (lf 34638710399019) (lf 62127843434573) (lf 140203773485263))) (node (node (node (lf 1679533) (lf 141304358887647) (lf 1679533) (lf 1679533)) (node (lf 128105521160357) (lf 116560312827956) (lf 128105521160357) (lf 128105521160357)) (lf 8523341855) (lf 14899962058)) (node (node (lf 117108525703317) (lf 3211553) (lf 117108525703317) (lf 117108525703317)) (lf 11879702695) (lf 97926090784102505085681668) (lf 7248609348)) (node (node (lf 120409073901723) (lf 3211631) (lf 120409073901723) (lf 120409073901723)) (lf 4228325415) (lf 129207314784459) (lf 8389501035)) (node (node (lf 1335331) (lf 16107044871) (lf 1335331) (lf 1335331)) (lf 104466222637226) (lf 5704933443) (lf 508966138500743216))))) (node (node (node (node (node (lf 548869) (lf 141303419347177) (lf 548869) (lf 548869)) (node (lf 3422871587) (lf 16912539772) (lf 3422871587) (lf 3422871587)) (lf 1548349) (lf 6107586627)) (node (node (lf 253959) (lf 17114587327) (lf 253959) (lf 253959)) (node (lf 8560118005452542083208) (lf 136351522422836) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 140200686117039) (lf 6241869909)) (node (node (lf 7822230220957683957892) (lf 3227941) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 16040452267) (lf 918844288368394372) (lf 7047012391)) (node (node (lf 981886983818403986) (lf 3252619) (lf 981886983818403986) (lf 981886983818403986)) (lf 4228177943) (lf 981897982156300482) (lf 8389533805))) (node (node (node (lf 873787397950718084) (lf 671794) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 3557138469) (lf 14228267092) (lf 3557138469) (lf 3557138469)) (lf 68723570810909) (lf 118761551593620)) (node (node (lf 1187857) (lf 1157564758855909568) (lf 1187857) (lf 1187857)) (node (lf 102816082649251) (lf 119859653066816) (lf 102816082649251) (lf 102816082649251)) (lf 292768064666533920) (lf 105181121517887267174711324)) (node (node (lf 963853893275631750) (lf 3309885) (lf 963853893275631750) (lf 963853893275631750)) (lf 91882494649641645356941328) (lf 118211393167559) (lf 8121032777)) (node (node (lf 10805813397) (lf 12483338298) (lf 10805813397) (lf 10805813397)) (lf 8120639513) (lf 15906480331) (lf 1135039063399415980))) (node (node (node (lf 1237127) (lf 1153058409375531192) (lf 1237127) (lf 1237127)) (node (lf 3154436131) (lf 98966247473176) (lf 3154436131) (lf 3154436131)) (lf 139101174472885) (lf 14430036119)) (node (node (lf 5570224147) (lf 3326217) (lf 5570224147) (lf 5570224147)) (node (lf 7315234853) (lf 128657088397396) (lf 7315234853) (lf 7315234853)) (lf 141300197695665) (lf 69825364418639)) (node (node (lf 88520954912905) (lf 3244363) (lf 88520954912905) (lf 88520954912905)) (lf 3959857203) (lf 128107132035271) (lf 136904835670185)) (node (node (lf 10805829787) (lf 16644087928) (lf 10805829787) (lf 10805829787)) (lf 136901614280857) (lf 14027448523) (lf 7449960495))) (node (node (node (lf 368669) (lf 2089087) (lf 368669) (lf 368669)) (node (lf 3837174991453258285064) (lf 116559507521576) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 4362592303) (lf 1794139)) (node (node (lf 46732801187861) (lf 3277077) (lf 46732801187861) (lf 46732801187861)) (node (lf 3288719399) (lf 131957099724906) (lf 3288719399) (lf 3288719399)) (lf 13624713411) (lf 6376103969)) (node (node (lf 50031738707987) (lf 3162463) (lf 50031738707987) (lf 50031738707987)) (lf 252230719546621972) (lf 1663051) (lf 131407411765419)) (node (node (lf 35736342732825) (lf 12886007872) (lf 35736342732825) (lf 35736342732825)) (lf 34638576050203) (lf 7583965261) (lf 1144046262788145326)))) (node (node (node (node (lf 548883) (lf 141303419347121) (lf 548883) (lf 548883)) (node (lf 11476967587) (lf 10201735192) (lf 11476967587) (lf 11476967587)) (lf 68723839311931) (lf 51132995625029)) (node (node (lf 647215) (lf 141304359002353) (lf 647215) (lf 647215)) (node (lf 32438613270563) (lf 109963645616186) (lf 32438613270563) (lf 32438613270563)) (lf 864796144299262110) (lf 51133398294605)) (node (node (lf 2080579607) (lf 3195179) (lf 2080579607) (lf 2080579607)) (lf 8781505959783715651750) (lf 1630279) (lf 60480119423014)) (node (node (lf 4093878299) (lf 1089543) (lf 4093878299) (lf 4093878299)) (lf 34088618868758) (lf 5436448843) (lf 68727060930605))) (node (node (node (lf 303109) (lf 17047683286) (lf 303109) (lf 303109)) (node (lf 99517413499043) (lf 14630920282) (lf 99517413499043) (lf 99517413499043)) (lf 95509714830349899516968988) (lf 52232641470487)) (node (node (lf 663569) (lf 3195139) (lf 663569) (lf 663569)) (node (lf 837765199746654370) (lf 138551351017536) (lf 837765199746654370) (lf 837765199746654370)) (lf 106115691421873) (lf 8523604059)) (node (node (lf 18143619768341) (lf 3178821) (lf 18143619768341) (lf 18143619768341)) (lf 106114751783081) (lf 963883583378350214) (lf 7584161865)) (node (node (lf 1302559) (lf 13422862408) (lf 1302559) (lf 1302559)) (lf 31339638497305) (lf 1062963875027697860) (lf 1957999))) (node (node (node (lf 40134926082057) (lf 8389492796) (lf 40134926082057) (lf 40134926082057)) (node (lf 96218610196643) (lf 116558433779736) (lf 96218610196643) (lf 96218610196643)) (lf 139100905971869) (lf 119311441764505)) (node (node (lf 10134659219) (lf 3260685) (lf 10134659219) (lf 10134659219)) (node (lf 11611234469) (lf 139652204838996) (lf 11611234469) (lf 11611234469)) (lf 9445602264933595545760) (lf 140202699612375)) (node (node (lf 119309428007061) (lf 3178833) (lf 119309428007061) (lf 119309428007061)) (lf 417827) (lf 114912455598217) (lf 136355079848104)) (node (node (lf 10671579287) (lf 17046741118) (lf 10671579287) (lf 10671579287)) (lf 136901614182553) (lf 14966972619) (lf 8523735087))) (node (node (node (lf 1286289) (lf 8523595838) (lf 1286289) (lf 1286289)) (node (lf 128104447402149) (lf 131952670539816) (lf 128104447402149) (lf 128104447402149)) (lf 69823350956063) (lf 51133398278171)) (node (node (lf 86321931657363) (lf 3227927) (lf 86321931657363) (lf 86321931657363)) (node (lf 4228243499) (lf 136355548954736) (lf 4228243499) (lf 4228243499)) (lf 4899512387) (lf 6308986912)) (node (node (lf 102815008792731) (lf 3342687) (lf 102815008792731) (lf 102815008792731)) (lf 103915996881045) (lf 12175256455500821782594) (lf 129758144315562)) (node (node (lf 87045020344130017658339344) (lf 14228185172) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 279256166205571098) (lf 132505178595529) (lf 62129856946257)))) (node (node (node (node (lf 1335429) (lf 141303419117745) (lf 1335429) (lf 1335429)) (node (lf 24741763391523) (lf 12080783412) (lf 24741763391523) (lf 24741763391523)) (lf 68723570860077) (lf 50583239802948)) (node (node (lf 1695889) (lf 141304358904001) (lf 1695889) (lf 1695889)) (node (lf 10994520702001000833058) (lf 128655343566906) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1144019321196232862) (lf 68725718605853)) (node (node (lf 47830836371475) (lf 3178801) (lf 47830836371475) (lf 47830836371475)) (lf 62126769446959) (lf 5302198343) (lf 1908841)) (node (node (lf 6241394717) (lf 1187973) (lf 6241394717) (lf 6241394717)) (lf 3825639465) (lf 5436448837) (lf 139104396091627))) (node (node (node (lf 1351813) (lf 17249018041) (lf 1351813) (lf 1351813)) (node (lf 810742502000967812) (lf 16107315312) (lf 810742502000967812) (lf 810742502000967812)) (lf 139101174472891) (lf 51682885648406)) (node (node (lf 1712273) (lf 3293443) (lf 1712273) (lf 1712273)) (node (lf 3288703019) (lf 119860189937736) (lf 3288703019) (lf 3288703019)) (lf 141300197744825) (lf 6376054815)) (node (node (lf 252215324504653832) (lf 3342661) (lf 252215324504653832) (lf 252215324504653832)) (lf 132503030833321) (lf 40136939708425) (lf 7047028777)) (node (node (lf 6375612447) (lf 14362386518) (lf 6375612447) (lf 6375612447)) (lf 66524816023593) (lf 6376005711) (lf 62129856929839))) (node (node (node (lf 110512261243017) (lf 68726725247036) (lf 110512261243017) (lf 110512261243017)) (node (lf 1384489) (lf 131951596797976) (lf 1384489) (lf 1384489)) (lf 9298023808194401632412) (lf 136903762026697)) (node (node (lf 1220629) (lf 3211535) (lf 1220629) (lf 1220629)) (node (lf 12685025453) (lf 136353804124246) (lf 12685025453) (lf 12685025453)) (lf 1597507) (lf 140202699579599)) (node (node (lf 7969822190145161576596) (lf 3342673) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1482805) (lf 128107668971721) (lf 60480388161610)) (node (node (lf 14966579351) (lf 10201653272) (lf 14966579351) (lf 14966579351)) (lf 1116998273120665752) (lf 16040845519) (lf 132507192090799))) (node (node (node (lf 1417349) (lf 17249067247) (lf 1417349) (lf 1417349)) (node (lf 128105521160359) (lf 102266661453876) (lf 128105521160359) (lf 128105521160359)) (lf 69823216705583) (lf 414381199000682522)) (node (node (lf 117108525670547) (lf 3244315) (lf 117108525670547) (lf 117108525670547)) (node (lf 7449600047) (lf 139654620758136) (lf 7449600047) (lf 7449600047)) (lf 5167980613) (lf 7315726373)) (node (node (lf 120409073885339) (lf 3309933) (lf 120409073885339) (lf 120409073885339)) (lf 103366241058964) (lf 129206509478091) (lf 68727060930667)) (node (node (lf 864779649745649808) (lf 14630838362) (lf 864779649745649808) (lf 864779649745649808)) (lf 105016045559963) (lf 1080978823360086160) (lf 508967238281003088)))) (node (node (node (node (lf 1597575) (lf 9445818464107209818288) (lf 1597575) (lf 1597575)) (node (lf 3557072931) (lf 12886089792) (lf 3557072931) (lf 3557072931)) (lf 68723839311925) (lf 119311307415701)) (node (node (lf 1433759) (lf 141303956250817) (lf 1433759) (lf 1433759)) (node (lf 129204361732267) (lf 139650460008506) (lf 129204361732267) (lf 129204361732267)) (lf 35738222010417) (lf 8389369933)) (node (node (lf 87421443301523) (lf 3309873) (lf 87421443301523) (lf 87421443301523)) (lf 62126769446953) (lf 5839118407) (lf 860201)) (node (node (lf 3394471143134332141588) (lf 11275378728) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 4362543129) (lf 7315497029) (lf 139104127639725))) (node (node (node (lf 188423) (lf 141303956185305) (lf 188423) (lf 188423)) (node (lf 2751782947) (lf 16912621692) (lf 2751782947) (lf 2751782947)) (lf 139100906021037) (lf 14564384919)) (node (node (lf 3422724115) (lf 3178761) (lf 3422724115) (lf 3422724115)) (node (lf 3288703013) (lf 138551887888456) (lf 3288703013) (lf 3288703013)) (lf 141300197728441) (lf 69825364451415)) (node (node (lf 84122774184073) (lf 3293511) (lf 84122774184073) (lf 84122774184073)) (lf 8855234388183685070992) (lf 468414498119122952) (lf 66527500509225)) (node (node (lf 4228112407) (lf 15704563818) (lf 4228112407) (lf 4228112407)) (lf 106115288703129) (lf 7449731147) (lf 69826572574799))) (node (node (node (lf 237585) (lf 17181941948) (lf 237585) (lf 237585)) (node (lf 26940786663433) (lf 98967321215016) (lf 26940786663433) (lf 26940786663433)) (lf 4362592315) (lf 977398781112287384)) (node (node (lf 46732801122323) (lf 3326223) (lf 46732801122323) (lf 46732801122323)) (node (lf 15906349229) (lf 131956025983066) (lf 15906349229) (lf 15906349229)) (lf 5033746499) (lf 1144036915530088606)) (node (node (lf 1269787) (lf 3277139) (lf 1269787) (lf 1269787)) (lf 33538930286629) (lf 8560226109437932765320) (lf 59380809154602)) (node (node (lf 2214846493) (lf 12080701492) (lf 2214846493) (lf 2214846493)) (lf 33539064487979) (lf 5436465225) (lf 140203773485231))) (node (node (node (lf 918828892453732484) (lf 141304358887615) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128105521225897) (lf 117659824472116) (lf 128105521225897) (lf 128105521225897)) (lf 96114251527134608856825886) (lf 122060489179290)) (node (node (lf 117110136316053) (lf 3277089) (lf 117110136316053) (lf 117110136316053)) (lf 12819243183) (lf 112713432342723) (lf 7248609316)) (node (node (lf 120409073868947) (lf 3244399) (lf 120409073868947) (lf 120409073868947)) (lf 4228325399) (lf 120410416439491) (lf 7315742797)) (node (node (lf 2617548835) (lf 16107233392) (lf 2617548835) (lf 2617548835)) (lf 104466222637210) (lf 5704933395) (lf 141303419363561))))) (node (node (node (node (node (lf 155655) (lf 132507057856721) (lf 155655) (lf 155655)) (node (lf 3422904355) (lf 17046683655) (lf 3422904355) (lf 3422904355)) (lf 35738222026805) (lf 6107586579)) (node (node (lf 385031) (lf 140203773386943) (lf 385031) (lf 385031)) (node (lf 8560118009301034123400) (lf 138550545711156) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 140200686117023) (lf 6241869901)) (node (node (lf 1237015) (lf 3309861) (lf 1237015) (lf 1237015)) (lf 12819226791) (lf 954873085387358340) (lf 7449665575)) (node (node (lf 1286173) (lf 3187075) (lf 1286173) (lf 1286173)) (lf 34088618967078) (lf 1053955576194228418) (lf 7584194637))) (node (node (node (lf 1089541) (lf 2089209) (lf 1089541) (lf 1089541)) (node (lf 88253503491431971867082756) (lf 14362001425) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 95507501207548606221221916) (lf 14295793812)) (node (node (lf 139273) (lf 1157563659344281792) (lf 139273) (lf 139273)) (node (lf 129204361715875) (lf 128655746220096) (lf 129204361715875) (lf 129204361715875)) (lf 292768064666468384) (lf 1826911)) (node (node (lf 963857191877664902) (lf 3277119) (lf 963857191877664902) (lf 963857191877664902)) (lf 97318524526761) (lf 118211393151171) (lf 8121032745)) (node (node (lf 12684894365) (lf 12885426181) (lf 12684894365) (lf 12684894365)) (lf 35737953542185) (lf 14027432133) (lf 1080994218401956012))) (node (node (node (lf 1368199) (lf 2072701) (lf 1368199) (lf 1368199)) (node (lf 3154436131) (lf 102264782405656) (lf 3154436131) (lf 3154436131)) (lf 139101174472877) (lf 999917878962077846)) (node (node (lf 3422773267) (lf 3178765) (lf 3422773267) (lf 3422773267)) (node (lf 7315365933) (lf 131955623329876) (lf 7315365933) (lf 7315365933)) (lf 141300197630113) (lf 69825364418591)) (node (node (lf 101715631349909) (lf 3260747) (lf 101715631349909) (lf 101715631349909)) (lf 3557187619) (lf 128106595147913) (lf 136355549880520)) (node (node (lf 10805829783) (lf 16912449541) (lf 10805829783) (lf 10805829783)) (lf 106115288604825) (lf 14966989007) (lf 69826438324303))) (node (node (node (lf 630813) (lf 69826438225983) (lf 630813) (lf 630813)) (node (lf 3837174995301750325256) (lf 117659019165736) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 4362592287) (lf 52233044189267)) (node (node (lf 83417800140907063963435012) (lf 3326229) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4228259887) (lf 136355146301546) (lf 4228259887) (lf 4228259887)) (lf 13624729795) (lf 6376005665)) (node (node (lf 10404224882845128286226) (lf 3211615) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 270245118056103956) (lf 58829979623499) (lf 130857723322570)) (node (node (lf 2214830105) (lf 13422362631) (lf 2214830105) (lf 2214830105)) (lf 2287666513556575436826) (lf 7583965257) (lf 1144045712696787118)))) (node (node (node (node (lf 548899) (lf 141303419314385) (lf 548899) (lf 548899)) (node (lf 11476983971) (lf 11274616849) (lf 11476983971) (lf 11476983971)) (lf 33539064504365) (lf 51132995624981)) (node (node (lf 9961593105864873607174) (lf 141304359002305) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 58827831877675) (lf 116560715481146) (lf 58827831877675) (lf 58827831877675)) (lf 1144019871287689390) (lf 68725718605909)) (node (node (lf 47830836387863) (lf 3244331) (lf 47830836387863) (lf 47830836387863)) (lf 1450033) (lf 47833655337027) (lf 6979895334)) (node (node (lf 6241361947) (lf 1106053) (lf 6241361947) (lf 6241361947)) (lf 34088216215574) (lf 5167996997) (lf 8389501005))) (node (node (node (lf 565253) (lf 2039929) (lf 565253) (lf 565253)) (node (lf 99517413531813) (lf 15704342545) (lf 99517413531813) (lf 99517413531813)) (lf 106115557187765) (lf 47834326425623)) (node (node (lf 1187977) (lf 3219847) (lf 1187977) (lf 1187977)) (node (lf 1053937981860438178) (lf 139650862661696) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 106115691421857) (lf 6376087583)) (node (node (lf 18143619768329) (lf 3195205) (lf 18143619768329) (lf 18143619768329)) (lf 132503030849705) (lf 963883583311200390) (lf 7584161833)) (node (node (lf 2214846491) (lf 14227767301) (lf 2214846491) (lf 2214846491)) (lf 66524279119913) (lf 1695823) (lf 7584211051))) (node (node (node (lf 79790579942186610048679940) (lf 8389361724) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 92370185240710) (lf 117657945423896) (lf 92370185240710) (lf 92370185240710)) (lf 7084401006900703232156) (lf 136903762043081)) (node (node (lf 10403094675) (lf 3293453) (lf 10403094675) (lf 10403094675)) (node (lf 12684992683) (lf 119861129461846) (lf 12684992683) (lf 12684992683)) (lf 9445602264933595480224) (lf 122610245099679)) (node (node (lf 119309428007049) (lf 3211601) (lf 119309428007049) (lf 119309428007049)) (lf 417811) (lf 128107668906181) (lf 1925227)) (node (node (lf 12819095707) (lf 1187847) (lf 12819095707) (lf 12819095707)) (lf 1116998273120764072) (lf 16040714443) (lf 110621361578709332567638062))) (node (node (node (lf 1417361) (lf 69826371108926) (lf 1417361) (lf 1417361)) (node (lf 101716705222823) (lf 136350717116456) (lf 101716705222823) (lf 101716705222823)) (lf 4228341807) (lf 423388948615282762)) (node (node (lf 99516071190675) (lf 3277079) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449468971) (lf 138554572243056) (lf 7449468971) (lf 7449468971)) (lf 46734412128323) (lf 51683221176352)) (node (node (lf 120407194837147) (lf 3178861) (lf 120407194837147) (lf 120407194837147)) (lf 103366442524836) (lf 12175328513094859710530) (lf 130857655943338)) (node (node (lf 106113677910169) (lf 14362001415) (lf 106113677910169) (lf 106113677910169)) (lf 270248416591036442) (lf 132505178579145) (lf 62129856946225)))) (node (node (node (node (lf 1597573) (lf 9445818464107210014928) (lf 1597573) (lf 1597573)) (node (lf 29139809902627) (lf 12482723857) (lf 29139809902627) (lf 29139809902627)) (lf 68723570860061) (lf 50583239802900)) (node (node (lf 1302663) (lf 141304224751857) (lf 1302663) (lf 1302663)) (node (lf 10994736874783114616866) (lf 131953878499386) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1581121) (lf 6241820749)) (node (node (lf 5838659603) (lf 3211569) (lf 5838659603) (lf 5838659603)) (lf 35737416605737) (lf 5839069255) (lf 925801)) (node (node (lf 4093878293) (lf 10200743941) (lf 4093878293) (lf 4093878293)) (lf 3825639449) (lf 6241787981) (lf 132507057873101))) (node (node (node (lf 1613957) (lf 16712016089) (lf 1613957) (lf 1613957)) (node (lf 810742502202318980) (lf 16643981329) (lf 810742502202318980) (lf 810742502202318980)) (lf 103916399665325) (lf 47834259308566)) (node (node (lf 1204243) (lf 3318163) (lf 1204243) (lf 1204243)) (node (lf 3020251173) (lf 128656283091016) (lf 3020251173) (lf 3020251173)) (lf 106115691323553) (lf 8523604047)) (node (node (lf 252219172996694024) (lf 3162439) (lf 252219172996694024) (lf 252219172996694024)) (lf 132504104607917) (lf 44535120453641) (lf 66528037642313)) (node (node (lf 2080595991) (lf 14630469637) (lf 2080595991) (lf 2080595991)) (lf 66524816023577) (lf 7449747535) (lf 8523751535))) (node (node (node (lf 6198790635083801870468) (lf 141304224653501) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 26940786663461) (lf 136349643374616) (lf 26940786663461) (lf 26940786663461)) (lf 9298010295745849426076) (lf 119311307448473)) (node (node (lf 29138736029715) (lf 3244303) (lf 29138736029715) (lf 29138736029715)) (node (lf 15906250925) (lf 138552827412566) (lf 15906250925) (lf 15906250925)) (lf 4765294659) (lf 140202699579551)) (node (node (lf 7969822186296669536392) (lf 3162451) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 33538661834789) (lf 128107668906121) (lf 60480388161578)) (node (node (lf 14966841503) (lf 11274616839) (lf 14966841503) (lf 14966841503)) (lf 1531963) (lf 8781650092566125297862) (lf 140203907735759))) (node (node (node (lf 1417373) (lf 17249067231) (lf 1417373) (lf 1417373)) (node (lf 128104447402121) (lf 105565196386356) (lf 128104447402121) (lf 128104447402121)) (lf 69823216705567) (lf 423388398255423514)) (node (node (lf 117110136283283) (lf 3277083) (lf 117110136283283) (lf 117110136283283)) (node (lf 4058562945784431853606) (lf 139654889193596) (lf 4058562945784431853606) (lf 4058562945784431853606)) (lf 5704851525) (lf 7046996005)) (node (node (lf 102815008776339) (lf 3342701) (lf 102815008776339) (lf 102815008776339)) (lf 846777897163456660) (lf 120410282221763) (lf 62129722712141)) (node (node (lf 864779649745617040) (lf 15704342535) (lf 864779649745617040) (lf 864779649745617040)) (lf 103916399583387) (lf 5839167571) (lf 508967238281003056)))) (node (node (node (node (lf 1335443) (lf 9445818464106941382832) (lf 1335443) (lf 1335443)) (node (lf 29140078370853) (lf 13422362641) (lf 29140078370853) (lf 29140078370853)) (lf 68723839311917) (lf 14497259716)) (node (node (lf 1695903) (lf 1157564759124410608) (lf 1695903) (lf 1695903)) (node (lf 102815948431523) (lf 109964048269376) (lf 102815948431523) (lf 102815948431523)) (lf 35738222010401) (lf 8389369885)) (node (node (lf 118207768879251) (lf 3326257) (lf 118207768879251) (lf 118207768879251)) (lf 91880723694654925561987088) (lf 98530627489893313900199942) (lf 8121098345)) (node (node (lf 10805813403) (lf 12080021509) (lf 10805813403) (lf 10805813403)) (lf 8120705081) (lf 7315628109) (lf 139104396091597))) (node (node (node (lf 319495) (lf 141303956185273) (lf 319495) (lf 319495)) (node (lf 3154452519) (lf 17046683665) (lf 3154452519) (lf 3154452519)) (lf 139100906021021) (lf 14967038151)) (node (node (lf 5570207763) (lf 3211529) (lf 5570207763) (lf 5570207763)) (node (lf 4094042157) (lf 139651399532616) (lf 4094042157) (lf 4094042157)) (lf 106115557105825) (lf 52232909938719)) (node (node (lf 119307280507029) (lf 3342663) (lf 119307280507029) (lf 119307280507029)) (lf 8855301943827497320592) (lf 468418346611163144) (lf 136905372803273)) (node (node (lf 6375596055) (lf 16107044869) (lf 6375596055) (lf 6375596055)) (lf 136902151184565) (lf 6375989319) (lf 69826572574767))) (node (node (node (lf 368657) (lf 140754468831420) (lf 368657) (lf 368657)) (node (lf 26940786647049) (lf 102265856147496) (lf 26940786647049) (lf 26940786647049)) (lf 35738356244527) (lf 1117012018962530456)) (node (node (lf 29139004497941) (lf 3178773) (lf 29139004497941) (lf 29139004497941)) (node (lf 8707709976289488486564) (lf 136354072559706) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 5570617411) (lf 1144036915530023070)) (node (node (lf 17044376608787) (lf 3342675) (lf 17044376608787) (lf 17044376608787)) (lf 33538661720085) (lf 8560262138234951729288) (lf 60480320782378)) (node (node (lf 35736342749209) (lf 12482723847) (lf 35736342749209) (lf 35736342749209)) (lf 33539064487963) (lf 7583965263) (lf 1144046262788374734))) (node (node (node (lf 253969) (lf 141304358756543) (lf 253969) (lf 253969)) (node (lf 6789194545579406164104) (lf 119858847760436) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115691405487) (lf 14899962010)) (node (node (lf 117110136348821) (lf 3326241) (lf 117110136348821) (lf 117110136348821)) (lf 16040468655) (lf 117111478853827) (lf 6979878948)) (node (node (lf 837756402579759250) (lf 3285391) (lf 837756402579759250) (lf 837756402579759250)) (lf 4228276263) (lf 129206509461699) (lf 7315742765)) (node (node (lf 2885984291) (lf 16643981319) (lf 2885984291) (lf 2885984291)) (lf 855787295844155546) (lf 6107619411) (lf 132507192074449))))) (node (node (node (node (node (lf 286727) (lf 132507057856689) (lf 286727) (lf 286727)) (node (lf 225203073663139875) (lf 17046757502) (lf 225203073663139875) (lf 225203073663139875)) (lf 35738222026797) (lf 102157552558725185994768402)) (node (node (lf 385055) (lf 1153061708313116862) (lf 385055) (lf 385055)) (node (lf 8560118009301034107016) (lf 139650057355316) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 140200551866543) (lf 8389369947)) (node (node (lf 1677910035) (lf 3326245) (lf 1677910035) (lf 1677910035)) (lf 16040452263) (lf 954875284410613892) (lf 7382827078)) (node (node (lf 2214830107) (lf 3219847) (lf 2214830107) (lf 2214830107)) (lf 34088618967062) (lf 1053962173398221003) (lf 7584194605))) (node (node (node (lf 73733) (lf 2040023) (lf 73733) (lf 73733)) (node (lf 95119098552483) (lf 14362484822) (lf 95119098552483) (lf 95119098552483)) (lf 95509714830349899919622172) (lf 1761367)) (node (node (lf 270353) (lf 3162371) (lf 270353) (lf 270353)) (node (lf 129205167055019) (lf 131954281152576) (lf 129205167055019) (lf 129205167055019)) (lf 292768064398032928) (lf 6376087639)) (node (node (lf 963857191810515078) (lf 3309887) (lf 963857191810515078) (lf 963857191810515078)) (lf 106114751783085) (lf 927851487757353094) (lf 7047028777)) (node (node (lf 12684861589) (lf 12885991488) (lf 12684861589) (lf 12684861589)) (lf 35737953542169) (lf 15906513101) (lf 1135037413930401964))) (node (node (node (lf 1630343) (lf 68726792364093) (lf 1630343) (lf 1630343)) (node (lf 319523) (lf 105563317338136) (lf 319523) (lf 319523)) (lf 139101174472861) (lf 119311441764553)) (node (node (lf 5570256915) (lf 3195149) (lf 5570256915) (lf 5570256915)) (node (lf 3984766962290204688420) (lf 136353669906516) (lf 3984766962290204688420) (lf 3984766962290204688420)) (lf 7121298999747529801888) (lf 105785658223678075989245982)) (node (node (lf 119307817394325) (lf 3293515) (lf 119307817394325) (lf 119307817394325)) (lf 3557187603) (lf 119311039013061) (lf 136355549880488)) (node (node (lf 12819112095) (lf 16912523388) (lf 12819112095) (lf 12819112095)) (lf 136902151184553) (lf 16040730831) (lf 69826438324271))) (node (node (node (lf 630829) (lf 8523726942) (lf 630829) (lf 630829)) (node (lf 3837174995301750308872) (lf 119858042454056) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 8523358271) (lf 52233044189259)) (node (node (lf 83418980732527781374738436) (lf 3162391) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7449485359) (lf 138554169589866) (lf 7449485359) (lf 7449485359)) (lf 111063963566275) (lf 6241787937)) (node (node (lf 10404368998033204142098) (lf 3277151) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 270246767524872212) (lf 58829979639883) (lf 130857723322538)) (node (node (lf 4362346525) (lf 13422878792) (lf 4362346525) (lf 4362346525)) (lf 279256166205636650) (lf 101553901283135817486237712) (lf 1974385)))) (node (node (node (node (lf 9518817198302440767492) (lf 141303419314353) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 93469629776035) (lf 11275477032) (lf 93469629776035) (lf 93469629776035)) (lf 33539064504349) (lf 46734814781461)) (node (node (lf 1302673) (lf 141304358969585) (lf 1302673) (lf 1302673)) (node (lf 58827831894059) (lf 117660227125306) (lf 58827831894059) (lf 58827831894059)) (lf 1144019871287689374) (lf 51133398294557)) (node (node (lf 5838675991) (lf 3260715) (lf 5838675991) (lf 5838675991)) (lf 35737416622121) (lf 4899528771) (lf 60480119423014)) (node (node (lf 2214830101) (lf 1187845) (lf 2214830101) (lf 2214830101)) (lf 1515577) (lf 6241755211) (lf 8389500973))) (node (node (node (lf 1122437) (lf 17249018089) (lf 1122437) (lf 1122437)) (node (lf 774711505958748292) (lf 15704662122) (lf 774711505958748292) (lf 774711505958748292)) (lf 106115557187757) (lf 52232641372183)) (node (node (lf 1319057) (lf 3227907) (lf 1319057) (lf 1319057)) (node (lf 1053944578930204834) (lf 116561655005256) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 141300197744829) (lf 6376054863)) (node (node (lf 18143619751945) (lf 3227973) (lf 18143619751945) (lf 18143619751945)) (lf 132504104607919) (lf 1646665) (lf 8121032777)) (node (node (lf 2214846487) (lf 14228168788) (lf 2214846487) (lf 2214846487)) (lf 66524279119897) (lf 5436465227) (lf 69826572574827))) (node (node (node (lf 79791760533807327459983364) (lf 68726725247036) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 95668787273862) (lf 119856968712216) (lf 95668787273862) (lf 95668787273862)) (lf 9298023808194401697964) (lf 119311441666201)) (node (node (lf 10403111059) (lf 3326221) (lf 10403111059) (lf 10403111059)) (node (lf 15906218155) (lf 128657222615126) (lf 15906218155) (lf 15906218155)) (lf 9445602264933327044768) (lf 140202699612367)) (node (node (lf 6789122479188201341064) (lf 3244369) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 3959840803) (lf 119310502109321) (lf 61030211084363)) (node (node (lf 14966579355) (lf 1105937) (lf 14966579355) (lf 14966579355)) (lf 1116998273120764056) (lf 14966972615) (lf 140203907735787))) (node (node (node (lf 1679505) (lf 69826371108926) (lf 1679505) (lf 1679505)) (node (lf 128104984289447) (lf 138549740404776) (lf 128104984289447) (lf 128104984289447)) (lf 4228341791) (lf 423388948615282714)) (node (node (lf 117108257235091) (lf 3162395) (lf 117108257235091) (lf 117108257235091)) (node (lf 4228243495) (lf 139654083887216) (lf 4228243495) (lf 4228243495)) (lf 5167947843) (lf 6308888608)) (node (node (lf 102814874558611) (lf 3195245) (lf 102814874558611) (lf 102814874558611)) (lf 103366442524820) (lf 12175328519692063703115) (lf 1941613)) (node (node (lf 106113677893785) (lf 14362402902) (lf 106113677893785) (lf 106113677893785)) (lf 279255615845777434) (lf 941365585509941392) (lf 62129856716849)))) (node (node (node (node (lf 1204359) (lf 9445818464107210014896) (lf 1204359) (lf 1204359)) (node (lf 2751766563) (lf 12483436602) (lf 2751766563) (lf 2751766563)) (lf 35738221977645) (lf 46734747664404)) (node (node (lf 1433735) (lf 141304224751809) (lf 1433735) (lf 1433735)) (node (lf 10994736881380318609451) (lf 136351925076026) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 35738356260913) (lf 8389369941)) (node (node (lf 5838725143) (lf 3244337) (lf 5838725143) (lf 5838725143)) (lf 62125695672361) (lf 5302181955) (lf 991337)) (node (node (lf 6241361941) (lf 10201636888) (lf 6241361941) (lf 6241361941)) (lf 8120639541) (lf 7315529805) (lf 132507057873069))) (node (node (node (lf 1105927) (lf 16712016057) (lf 1105927) (lf 1105927)) (node (lf 1368103) (lf 16644186232) (lf 1368103) (lf 1368103)) (lf 103916399665309) (lf 51682885550102)) (node (node (lf 1543675923) (lf 3326211) (lf 1543675923) (lf 1543675923)) (node (lf 4094009387) (lf 131954818023496) (lf 4094009387) (lf 4094009387)) (lf 141300197744817) (lf 8523603999)) (node (node (lf 252219172996677640) (lf 3211591) (lf 252219172996677640) (lf 252219172996677640)) (lf 132504104607913) (lf 44535120437257) (lf 66528037642281)) (node (node (lf 4228112411) (lf 14630821978) (lf 4228112411) (lf 4228112411)) (lf 66524279021593) (lf 5302214727) (lf 7584211023))) (node (node (node (lf 7379382255801213173892) (lf 17181941996) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 31338833174565) (lf 138548666662936) (lf 31338833174565) (lf 31338833174565)) (lf 9298023808193998979228) (lf 136903762026649)) (node (node (lf 46730922074131) (lf 3260687) (lf 46730922074131) (lf 46730922074131)) (node (lf 12684992677) (lf 139652339056726) (lf 12684992677) (lf 12684992677)) (lf 5033730115) (lf 1144036915530088654)) (node (node (lf 7969822190145161576584) (lf 3195219) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 33538661834773) (lf 8560262142083443769540) (lf 495455339819909162)) (node (node (lf 8191210140627843104918) (lf 11275395112) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 34638710399027) (lf 1712209) (lf 140203907735727))) (node (node (node (lf 1679517) (lf 17249067199) (lf 1679517) (lf 1679517)) (node (lf 128104984289445) (lf 109963242962996) (lf 128104984289445) (lf 128104984289445)) (lf 8523341871) (lf 122610245001371)) (node (node (lf 99516339658901) (lf 3178785) (lf 99516339658901) (lf 99516339658901)) (lf 11879702699) (lf 5704884293) (lf 7315431461)) (node (node (lf 120407194820755) (lf 3162479) (lf 120407194820755) (lf 120407194820755)) (lf 3825623063) (lf 129206375243971) (lf 62129722712109)) (node (node (lf 864779649611399312) (lf 15704580202) (lf 864779649611399312) (lf 864779649611399312)) (lf 105015911211163) (lf 6107603027) (lf 508967238012370992)))) (node (node (node (node (lf 1597587) (lf 9445818463007429755056) (lf 1597587) (lf 1597587)) (node (lf 3020234789) (lf 13422960712) (lf 3020234789) (lf 3020234789)) (lf 68723839311901) (lf 118761551593620)) (node (node (lf 1695919) (lf 1157564759124410560) (lf 1695919) (lf 1695919)) (node (lf 129204227498147) (lf 116561118134336) (lf 129204227498147) (lf 129204227498147)) (lf 35738221944865) (lf 68725718556749)) (node (node (lf 118208171548823) (lf 3178813) (lf 118208171548823) (lf 118208171548823)) (lf 91882494582086001678942224) (lf 113812943986883) (lf 7584161865)) (node (node (lf 10537361557) (lf 12080685108) (lf 10537361557) (lf 10537361557)) (lf 3825541145) (lf 14027432139) (lf 139104396091565))) (node (node (node (lf 581639) (lf 141303956054201) (lf 581639) (lf 581639)) (node (lf 3154452519) (lf 17046839422) (lf 3154452519) (lf 3154452519)) (lf 106115557138605) (lf 122609976533143)) (node (node (lf 1812127763) (lf 3227913) (lf 1812127763) (lf 1812127763)) (node (lf 7315267629) (lf 117661971955796) (lf 7315267629) (lf 7315267629)) (lf 141300197728433) (lf 69825364451407)) (node (node (lf 88520954929289) (lf 3162443) (lf 88520954929289) (lf 88520954929289)) (lf 8855301943827497287824) (lf 468418346611146760) (lf 136905372803241)) (node (node (lf 6375858207) (lf 16107217008) (lf 6375858207) (lf 6375858207)) (lf 101716973658265) (lf 7449731143) (lf 8523735147))) (node (node (node (lf 630801) (lf 16980476092) (lf 630801) (lf 630801)) (node (lf 2066251531580122365960) (lf 105564391079976) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 35738356244511) (lf 1117012018962432152)) (node (node (lf 46731190542357) (lf 3195157) (lf 46731190542357) (lf 46731190542357)) (node (lf 1433647) (lf 138553095848026) (lf 1433647) (lf 1433647)) (lf 369335856072785987) (lf 1144036915261587614)) (node (node (lf 50031738724379) (lf 3277149) (lf 50031738724379) (lf 50031738724379)) (lf 270246767524986916) (lf 8560262142083443769480) (lf 131407546245323)) (node (node (lf 2214846489) (lf 12483354682) (lf 2214846489) (lf 2214846489)) (lf 34638576115755) (lf 5436448841) (lf 1144046262788374702))) (node (node (node (lf 385041) (lf 17114718431) (lf 385041) (lf 385041)) (node (lf 8560118009301034123428) (lf 128654940913716) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 106115691405471) (lf 14698496154)) (node (node (lf 6641530511650192507012) (lf 3178789) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11745452199) (lf 117111747289283) (lf 7248314404)) (node (node (lf 981871590655615122) (lf 3309935) (lf 981871590655615122) (lf 981871590655615122)) (lf 4228276247) (lf 129207314800843) (lf 68726792478797)) (node (node (lf 3422855203) (lf 16644104312) (lf 3422855203) (lf 3422855203)) (lf 103366643761306) (lf 5839151171) (lf 132507192074417))))))
set_option maxRecDepth 524288 in
private def p2460741 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x31f451f888b14761e9c3bc8c6d0df2287c27487410ab60a04634881898fb1efc60f4c6d8772286c41f8a37071e1f9c12989cd131e028c3bc884910961be46288599083e10742758a2300d231b446288c70f861f0445488ad11a22454046831f18f3078423284a698d702c4056827d050e08dc3a08c7d143d1c2e05980b10126024437a870b0ede206c40f87ab0fca1d0437a8c6b0e0d31c606e836098d731e450f46f5842202c405687130e2e1c6437a8287146e287c1e086530c9a19645098a23144e282c5dfc0e1177d1c2e10880b1015a1be42748c6b143e13d4511870b146e31c41c7827d046e1c241c780b3016202bc037806d0f56206c3d3839d072e286c5bd8a1298e328bc10884e918d6287c05880ad18e209f411b8c7d8e121c343df851518ee28fa63dc1e90ddd31c6517821109d231ac50f84f514461c2c27580b3016201bc0368c6d0f561efc40d8a3f0f4e31c43868c798a2a31de4148a2698eb10142514c718f8231d422c8c7107720f145098a0b068231bc1c34c758e0a1efc51f87c10f5627344c780a3110e20a43528a2716ae18da638c091011e11642458c71142631ce21c885a98e327344c780a306a60d041e783870c962d5c5134c6d8e0e1c2428a85330a26289c3258a0b18de04d463681e914260ee450d4c6f939a263c051810702162d52636c341139a263c0518387026a04cc0d880d516a91c2e05980b1015a192439f8a27103a0a0428a87ab046e1c2a635c0b3016202b43a0881d0502156c634c7ab046e142c3854c6787520d0c202835e98cb1dbc37d4c6387f2285a630c6a50cf9317e462806898bb0a045074c5b816202bc2668893146631663b9884898af12042664c558bea314e070861498a31cbc6214b099612231a627c3471655313622c83f8965722a45954c4b8a2a18c2624c81f1465311e20d884c988b03841b04c4389ea1be2620c3e91046031c0b3486d88c221b249fc985127d114627185a10a0d113e2288075089d30f644c8c3c973b111c5ce4c3f80da01bc05987a7103d30f642b879f0f3a01ec223885a9877012c09b4c3995ae19245654c378e321c6c5304c358b9a170c40e4c338faa17ac40e4c3188860dba617c6a510d530b63528c1698570cdc2644c29860e0a12613c24b0505309635386ea984711c45e74c218ef226e25c1c02d004e1c8c5c14c1f88ce21a25dacbb51382209c41289b113920dec5e74c1d87f20a1c142820b18370bfc1284bb593822ed45d8899c98331ac460bc46710d52ed65da8b8f132a305c60a8be4982f195c5f24c1581f61882609c713172930460ec8156924b235c4be8924981f1c74606c5150e0d2f762d98bdc97530ee45d44963930a258a605c02d004e1cd45fb4bfb805a00a45fd4c09885a0db2603c717172930161dc8337098d236e2338b989173023445c88da980710441f44c018bca1bba5ffc5fd0d4e19ba5fec8210c2d2fee34b861897f31f244334bf78bca14fa5fac6a50ddd2fce21c885e97e305ec2004bef8866216a5f6c6a50c892fae221836c97b71e745ed4be98f6a1c1a5f3c5150e192f965e089ac976700ac0148bb297c70c140504be18a161c1a5efc6b50dde2f762da886697b71e7c03d4bd98a0218725ebc98511dd2f560ea849097a721ac2e0886897a302340b388d311e3261c4784bcf8d6221aa5e6c6b117971ed44334bc98886216a5e3c6310b7e219a5e2c7bb10cd2f0e21c83fa978300b40148bbf8bea185a5dec40b10992eee3648bb98afe1a025dbc4ff0c392ed641389b096fb00b40148b7c97670d0c1b14bb1805600a45d7c34106c52eb62408b1497571aac4354ba9866e13425d3c3b906d92e3e0878b8e974b234c3e5808c971f2e544d88717171d2e8e1e38ba1866e0a125cfc43d10bd2e76222807a973700ac014836297331ed44344b978e821e0c4de4b95805a00ac37e4b938d0e21325c8c5130e0d2e3e41389c0971b223442b4b8b8056009c1334b898a3618c45c3c5c10e0d2e1646a8939930624e25c1c5150a752e063df886896ff17f435c851b0c612df62fb861696f7110c2684b7991ea243e4be890e96ef0d0c208835e96eb0d041c9836296e713d437e4b718f121e2c0344b6f8bee208a5b6c2e105252dae49f898512552da6154876c96cf1dc43aa4b658ef21d4a5b1c779161d2d860b9817b02f22d84011829d054601ec2b880a096c305cc0bc85750af601ec14c80a096bf168c167807a96bb168c33f4b5b84821c225acc5a310ad2d5e08b811516ab091c1248b0b9616003a5a9c8d101192d461fb8680969f034c30a4b4d82d60fea5a5c3fb03aa19f25a4c17b0cf92d1e0878386968b13d43094b4384820e125a0c48907f52cfe36886cf01412cf6455800e9647003c1118b229677121c2004b39887a2c6a59bc7670eda0b6c2d1807a966b1f6c3b34b3391a62cc60348b2f915a231a596c7ad0e112cae453800e965316043b54b2781c62c960078b2380d2229c4c288c496431ca437d4b1f91a226144a54b1d859e0fe258dc79b0f3201ea58cc57f162f1b3c33c4b15885a0fea589c47110d12c463c18b0f8836212a586c57b09cd2c2e04688ab130e234a584c8ad160f234c0464b0589c61d92581c22906e12c0607d862295ff03ec1b84afd8e3a2b1257dc397073a29d257cc7170e2a2baa57bc031019a067c0be808f00f5) (ReplayFast.packedGroup 6 0x229e5178403114e28dc662876f0ef21dc451d8a33198e10e42218a171436333c6648a3e999f0ed4666c461199707a42514cc99116215a663c8a7146e100c06986f5198d33164538a370806034c37a8cc5198f284c1d78366998b0dac1b486fb016202b43898731050e283a453c8a7104e289a453c403145e02cc05888a7198a1dbc3b88a33112a20d440f4cc5825220d431380b3015a024c4e8806f00d6264c6628a1f0ca6040400f85070a5a156a662c6f50e321bea661c7bf0e0d33063588866997f17d434b8614995b02c40578091011e133c412849297ef13d45fb4ca986920e1a4b2c5e50ff122b622c8471099a22ae2198a16909f1efc38448418f561c2237aca2f0dea283c1108a13108228dc398884f12ca22ac1b488ad1436110c51d8779193732d437c48ad945e1bd4507884112ca22ac456849507a522b620182211426326c1dd8a1b08060e3c10888ad0872208450b8ca788b60e1412a84a091571bd4507884f0442284c10888ab1416312607d837291571bd45078221142608441b988ab0dea283c4b28a2f01a6043c6244c9d89e61be264ac4eb0a1a14ea645c5ff1655316e352867898930e3c05880af026604c412c81e914360e241c5882108b218cc26686b10dc628fc4468c5b1475259637a8a0f0442284c108896506d9310622d838692cb100c10886f5141e0884509884f15fe282c4208a371892229e64d8a2e909f210451b88ab0dea283c39882211426085c10f8a2f1446327c51185f50c4e084432e88a70c26185437b80d306e20dcc4568403109e28ea453c5f5139a263c05186970d3228ec03488c51152229c4568c9d06da13c421c800f142e23be1a88822915b052c64a837291571bd45078841146e08845098217043e28bc4c780a3144e322c1c78ca90c9e192c1dd8ca7143e288c50d876f0ef21dec3b886f7147628cc45586830d3201a4462885f10ae22a42018439111623bc50b8a3f0692116c60b86b7188122ae4e6898f0146186430980bd0bf217dc00788a7115622a445688c512ca01a40f381950de21bac25185db08ce11943634ca9944e322c42086f5141e085c10f8221042228bc6548a23195a28ec65ec77919771a5c4244cad84221bd45078221043e085c4208a27191632a45118a0b146e1cc45098a2f012601bc0358993195a034c1b48101003e02d40668585193e27344c780a3196213c400788a711522314034869903ca18542fb8a2b0d0232e635286ea996332cc37c4cad90821bd450782110442289c6458a1306e6110c1e94ca99416289c5078a3714260f4c3988647143e012c5178cb106e6186c6548a3b195a321437c8a330ede32de44c8860995b13cc2758cac99531de442486f90b3213ac6544cb589d21892659c76f10bd32c62018443193532be120870c995b0e3c4e6898f014618940698137195a07945924cad871e32ae083813299530e3c4e6898f0146212434e862500d2034c46281331152229c083800e99171bd45078221142608445178c8b14761de46474ca78c9e192c50f8c511445322e37a8a0f108228dc39882211426085c10f8211145e27344c780a31916282c327864b143e288c27a8c9f06e2034c30c8ca58c2e328e34c8ca18bf217ec5924c8b8dea283c4208a370442284c108836d1893100c2218a1b1892322a64fc77b09ee1be2645c3b703d212a412e813690831bd45078221142608445178c8b10823284513864d143e1ccc64f4ca1993a288c3298a1f0e6628bc64fc6f90ede1de43b88a3b191a28ca64ec5f50c2e31260698370908328bc41f884118921be43998a1f0ca619345118a270bea3272624c0b301621dbc3b88c48993b28bc30b80d306e6100c6498a170872326e51d8c998ef2212a645c6f5141e085c10f89cd131e028c6448a271916287c32986591446282c27b84f10bea325c30a869900d2231445488a7001e0d344114c97939a263c05180d701be2c92646c89510ad322e37a8a0f09ea288c32b8a0b009613ac2798c89144e1bdc1108a13042e087c1088c8b191a323c1b68a3b192b10e450b8c938692208a646c3bd191a32460f48a1a991f212c201836c9917195c5058a27139a263c0518601001e229c45488c500d207945058a27073e322a646c38f1917043c09a4c898c9a192450f84f51445321e2338384990b1dc439486f89907078c06e81308383261c455415d83ce04540ae86b308ca070259ec8ad09e22cf2640c1e716672ccc0464c7f821e18d2634c2c1057612a245ac10f07111bd651786f514661dc43d6871504a608444e6898f016202b405186f90e121c1c3f987f5046e07ec26a85930a6216c415d827d18d20e3c5098225077e23fc4808905141622a445688b518de229c45e8931001e014427c80d7026531ae2f287f298d3094c4e6898f016202b405187090e0e1fcc3fa823709aa164c29885b104fa0e3c63488ad1156231c496800f00d213e41a380d90bf60d840cc861498d30b8c4e680a311a6245449b808d063a147423281170e170d041c346f5842228bc37a870b18d2284c10d822318d628fc3df89cd131e02c405680a30e121c1c11b82810e82287c287851310ce21a417781bf011a234c45688ab12162504007834708e2208c149860518db1d743aa85910ad531ae445889314762d8c50d4c69945e31ac05980b1015a01bc03683b91436)) (q (ReplayFast.packedGroup 6 0xaa41fc4bed95962fb44334e1787f638042634e0d8d4a219a60ecd85157e26bc327805302ae07b460e8e191592386c55f8e0d10522b2a60ec64f00a6055c4f584c50982385c3a08c1c9c2f193c0298157098a125451089ad158a20a456587b50a5e094c70387850f0e378c5f482370492142c13e82110dfa13a426a84f90ab224bc2eb89830fee245c18e4e0f83960fea6c2c9eb1446380c5638e09159636147078a4b0746387c5648e21158a0cdc70b84c9038a10c40f84e218f6a387270fc4330996360c0e281209c3b1e0c3fa884b061a100c2644e1b958a0cdc3a084c9050e0a14216842f041208ca70cc0530c9e27ac51189af08661324265832b066207bc050807b0a4617a42ac85a910b9385621684ca9b0b380c5638e0915962afc4f58e0f14960e8c70a8ac51b0a385e3a083371be6131c3d58403085a1c244348a79046e0df41af821104fd36160e284c11b09385656589eb144626bc3da8de310d20df470a8ac90f0634cc425882310ce1994201864115820fe41fd8b610cf1385621989eb1b0604840e581d310ce1aac33e8ac09c1f2afc4f589af0c9e014c08e8e0f158a0cdc3a08287050a084410480230a421574709c4e90df9383e0298e091596383c5648433196638463da8e069c1f2b2c706c7b50f06381a705c20d04a138264148abe9c0f1bec3fa870904220c34702c23704f9380e4138abe9c03070c0ce81f09bff1be43f98dfd89d2175c2ac4dfb8fea0844186827c9bf3100c4254df78afa139a6fac5fd158137ce51189af099e131c44c8403086210bc564884b00f61dbc6f8c5ed103137be2b9857d00f6008c218816f07f537b620083f903422cda6f5c42d098d1e8e0468daf11751e863d080790f4537a63c187f30fea1bec2ee82bb1bcf0c740468daf122537964898935930a24d26f1c7b50e1137863968cec9bbf0d2423883e89bbb01dc03a87a49bb7216c247c67d0cf20b6c0d08b5900f51236247809b0919376628a86369baf232c4be88fb118a2614468886b10ce0bcc23c808d17be16fc0f58dd5821e18da6e9c69d109a06443754dd188f2373e362886a9b9b01dc03c844c9b9717943d6871f0ee61fca6e4c7170e19371e549840b154937162d385ee9b870d246e0c45b07092f8e0228be29b7f0cb43eb881c9b7b00c401a86229b7717dc5a24db985a611326dbc6490c4136d64ff80a09b6720944148ad29b63068433f4daf930a23426d6c4e30b0936ae01881a717b536a601880350c4925de4c289769b4f1eac5ad4da586860d7a6d1c88d1a0d368627a85389b3f1eac6604d9d8e7a35f26cdc7791091366611b870c9b2f1dbc6cac31b0ff1364e27486f89a8702cc056850b0a2a350a6c8c7150df12dd61108b749b1f1c6c68d4d4188b235026c6c7bf16b5351e2388d4708b628fc4468a1a9b17038430c4d898f561d9a6c3c45910d136160908d83819e0fea6c0c1e90de135fe4148a3e9afb02cc05689d10126157c2b084fd0a5922b605880af115935ee1a08d798bfa208a6bbc71517d135d602582629ae71eac4344d718d56305a6b7c5fd189535b62fe86a70c6135ae3558d0c9ad31ed46af4d678e3e30326b2c5151ac7179429c4d618d4e34326afc6ab10cd357623088689ab7209451f4b7b816202bc1de8b7a9ab30d0c1b04d57870e2d5c1c24d07872e341c50948d591aa02326aac7ab1819354e28a86349aa3034c082814e9a9f17f43538c4a9a9b17f43538cf09a9717f43194d49820a18ca6a3c0b1015e116422d84cf143535162fe86a70c65350e2ac8a1e9a8304141c34d3f8f061be269ec5fd19e134ee208884c9a7321fc3b24d3784820e2269aca2f0f9e206a699c783109134c63f187649a5f116420184c69a5b02bc056838f072e0e8c5098a0b0c9603ec0ac4b538f5a1c1a454c8a904922d4a695c34106bd34a63b7885899d3142c6744d2781ea0dca692c3d306e1348e1e680fb07a5348627486229a3f088437d4d1d9a2e206a68dc2210df93466689881a9a2f1eac4334d158d4a2f2a689c76f0df1344607083629a1f1c4c3a18b5b141d34362f286e89a1708841af4d0988b221aa683c0b1015e0e3c1ce8b7b143534165e18a169a07063c3754d01880a0fa267fc70d0482283a67ec5f5189533ee2fa8cf099f307a43754cf78806213267ac50b0ab133ce2fa863299e3043c3194cef816602c43e78793103533b618d87f499d717d43094ce98f561c1a672c7af10cd32263b886fa914f1bd451780d3114e282c6728a231912194432c8a27143e17d4673c4f50c2d322651b8a2f0dea229c5058ce514463224513864f143e338e3978b72991328dc51786f5114e282c6448a3b0e2e338a672cc891476195c3258655146e289c50f872f19c71bec3b787711466332451f8cdf8d623352667c40310bd32263bc8cbb1446195c32a8a37143e1cbc37d48a78dea02cc058806f00da333c4538a3b0f4e334451b8cdf0e26322440f87151465322637a8c89144e1c4c05980b110921a5c5118653143e1cac5198819111e1eac6608a3e99c317d430a4cdf8dea1bea66ec1df0ddd336e034856b127e231266cc34919a717d441148a7914e334c42d4c8999121bfa66bc6ab19ab1efc4334cd3914e01bc0368cd3146e22543d2885e99a7333c37a8cd18e2e1bea667c8a7145e331e3b7877910be28ea662c88b10b1) (ReplayFast.packedGroup 6 0x392444e4e5188ee2cca492c4c3155e38bc1e28a4b077229e41a0838f092a0f5451089e9159617944148abf021e0e1c1c482ef1ca21acc35789249ca31bbc31b81df0a222492727c4231c962132726c7b51595392e0cb83609c8733c441083889c5f38bc56584c3155e392c7178be90fce390a717ce2f09862abc4f58a23135e223456488290bca2afc6aa85151b9614f456180491bda0a9c1548251050a0c343c189649c972b242198e498bca1ed465987f29c8f32cc3fc4e4593d6288c4d786ef0d4a1aac56086790cfa2d846f64e43908a2272466c06912d2233271ec6bb0bfa18c2717cbe90fce130c3a24dff8ee6212a6f4c68715812fa651189af078e209c6f48dff104a2b2c5f48ac5066e1324218842f00f60cdc55f8d9f1c57205c2d3881c97d320945658827157e130c557851517d1383e27485389c0707242674dff904e2afc2618aaf0e7e2b1428a882517d22b2a6f4c8271c5e2afa59fc341021e0e541c444c3967e0f142618de9158a0cdc3a08a231c0637fa6f4ce2b04a612542978b3f071e0f1452583b914f2130c7078acb17d2378c71e82490df213546f44e4189ba1c1a701ca23135e380a71fc783109538ae12984950a5e2cfc1c783c514960ee453c84c31c1e2b2c1a087ab0a5e28844d687bf0f6a2b0c56283370e82205c3b78793159238fc4114e0f86820f5451089ad13d2218c5c28e09021e0e241c382ef1c361c1c28d85191c1e06c44924e0f826a04c402880d5117a07060e0800e9bff30742664de9892a28844d68e3d0df61be411187f50fe60c742c9891b09f224c64b48930970b1eac44388290d4a2afc08783890e0a18da5a6c7670542206415385ed0bd601ec5a680a089872cfc1c783c7077229e41a083c514960f54261810f07120e1c5c28e4505de292c0878ac7092a094c51089e9112622345628ac91bd237fc0d88e0e970b189c4158495144227a443188931c562b12261cb3f077229e41a0852f144227a455f88291596130c384824910ce1adc35a808d170a390a261c82915962cfc1dc8a790976130c1a087b5158a1d0444c8e41159139166608aca965f0c740348b2f1229390e383882309ba1472720c7ab0a5e27ac51089ad13d2288c4d787c90f961efc4118ac31c7e1dbc3c6878f103217b42f583f9054e0a84050807b035606145994e3f9096212437c842308421a6c26c8e3180d213e4464892f930624ba716c2e505c60e126ffc627092a28844f48863111a38ac564865d0e0e1e0c2858dfe9c170a9c1fc4e0788060fe260dc40317db034c1b04b3f98362fb47038a4b021e382c56383a31c5a0cdc5628e3d06560c34313849507aa1fd441587ab110e1a9459f882119e124b64c3892c9c5b13242678403085a076453c8e0f06820d7c71883889c17381c60d8bed13d6288c4d788250e862b2c70583371c59388e60e84ca9c171324267842d086210bc70081f10802026c71b8e0b04fd381e60d80531c460cdc1958ac51c7a38fc4f58a23135e381c3d587ad158637b437d82a9042209441414e3f97da189c60d8e391c460cdc5628e3d06560c34563849507aa09dc4158c0914f20d041cb87f5167f218c4f58a2113d2288c3d588870d4a2cfc56085fd0c6618c408b87051b0a0e1271ec76f0f0638ee71a8ac89c47306c71c8ac700a62fb424a83d5144227a42648403085a29e41a083971c4538e63a18659108538d6219885c9c6308447024e2386be0844143827d0e8208dc56283891bc60e1408b8d850e11360e066819f0205306e60d84bf066e2b14262830d17da38c456386271b060f54711836f14f20d041cb8e331496043c1c383891c6a20aa71bc20b046538d624a8a2113d2218c4468ac90f0638ac3fa4e3380a6053a711cc1b097e0fec19b8ac517da38c431389af019a067c0818c09042220ac37d888d1c45306e5f68e310c4e20ac60d8a23112622345628ac91c2e1e0c6fc4c1b97da38c43138053105627ac51189af112622344398ac515921e0c37d8e0704221eb413e8ac31bda0aa460d4e3197da38be412889b159638b65e68ac49c57361438281bf0c6d38a615683f89c4f014c32c81569c4b1a1c4244e1d821e292a707c04900a6292c08783a30269360e5f6862713d6383c70e8d83159538866fc84c69c3b38840828891112622345638ac515921e0c37d821104fe302411b8a7906820e5c1c44d839c422fb431389eb1c3a2b1466087ab1be607142608d83024d38865f6862713d63884707c4bf1b06383c0934e238f062b22710c743158e1d04562810517da189c24a83d504a627ac51089e91c422b2c4468ac90f061bec1088c0914f20d041cb8389070e08dc124827d00a604940d58d851bd138863a08ac51c3b2f345f64e1b848e1c226c2c7b70f722496046892508f52fb655f8a23135e2fb44148acb1b0a2b1419b87410992380e2018433086210bc564807b0bda212c3b7881e9b0b1ed470e8ac9086613241868d290fe9307670083fa97db30746c28abf1c062fb44148acb1c362b1419b8ac511322b2451189af1c2e100c21884c1085e213464c807b1be61a1c56187ab1582387e70685790cf12c7e2f38b1f0119386e3da8de3046e386c18684bf0fea1dbc3c1885f1591386e511827f04221bec3c18ac90866385a5f6c741158a20a456587b517d2142c5f68555113a381c2198cb29c33))) (q (q (ReplayFast.packedGroup 6 0x39271bc2cb1c6d39ce44b8e349ce30ef46044b7b912e2dea6e2c0b31b8933be4458cee8be702cc2f9452d808e14b2294c0470a5114ae023852a8a4f011c2934505806a141202cc04100b117be05985ee8be302cc2f840ff806203fa080c0310201040e0188102867702c419d433981620ce219fc0b1067d07d605781f480ab010402a41f7815e07da02bc04100ad2db61598b6c83e302bc0f8412180860482092c0430249048e0218122849f011412741278086049a19ec0b1067908d6019823483e702bc0f9424d808a0932128c04504a1141e01a85068a0700d42814509806a1422119c033046508be019822e846300cc1184e01815e38026c1c0311b0536b62d08dac88a300d42284e6f845208b41564e6d8696089437d4e6b83d20e9c2514e6980f2115a733c89917dd307602981568987130c2408acb13d6288c23e847f0142116443487ab0f7e30745614e658f5e21a2731c459179d397e2bf86789cb317a42ac4e518d6221ba726c79310b139262bf87649c4707bc2684c1d88b22f3c4358abf0d5630726f9c5d30b8a207260ecac10afe2eec1fb876c97d315fc2ea4b61872a2d1a261c4c318392d3623b88688fd3014c0ac44c38986288c4d787e9169a100c2198431085e2b2403d8b610e262fa456283370bda207c3ca8c9915853076557871909852fa6412882715962f3455f4b4d8fd22d3419b84c314462bf456383c71c72388a5a6c7e916992d8638b8ac691231d8433f47e98fd22b1c38b84c28fd3224456587e9104e2c266608abe8fd3130c3f48337158a307458448d3833a132a3f4c4c311a61eac3898b610862288c4d7842f00f638ac56287e917d130764128e4c96c3234c5a6c4c9078a13345118c1c91a7130c3898b61158a0cdc44d8ac7169a12ec26088d30e5e2aba469c7ab1be5231e72a87c5011a234c4c388c71ca239225a6c4c316c22b1444d8ac70e462d32728c7810efe01a25a6caaf16c22b144498acb169a1efc5614b4d96c22b1444c8ac9066e1eac261871313d6288c4d78b4d0ede39144248687158205cc1fd4be9880610cc4258ac896c339343f384c311222c2657e8ac691a3073c1fd48c58bfa2afa261c8d11ca22fa456384c3155e2c241e28a4b077229e41c788c516c139465f78ac89c8b1e543cb807a9c772c6c42c4daf85420fe26aac19710992c265f48ac716c2234451089ad13d2288c4d78b09158a0cdc26484cf080610b42198431085e076453c8ac900f60d041cb8e5906be212c2c482c31c2e39544348bdf1ca12fd66d7808c96132fa456384c3155e2d844688a21135a27a42f28bf514f20d041cb8d550fe61fdc1868e2d0992133c21981d915921bbc35a8b089aab130c55785e517ea29e45b088d1144226b44f487ab0f7a1eec3d78ac31aaa0c343fc876f1c762c2670b8e551611355626781d91c892fd65b088d113d6288c4d7842d0992132c186832b06621fdc3fc8b150f561ebc3b781c3033a2b0c050807b0ae61d925c2c2cf05592d8656588d109862abc5b0838f078a0ee45258a7906822e144148c0d157d2d8646884c3155e2d842198ac917ea1dbc72f8ac5066e133c0ec8829157e3554443881b0d4a175c3774e5f89862abc4688b6108662b243c18bf589862abc4688bf5158a0cdc6fc84c89cbb1f3c72bc7951baf15e43b24bf58bca25943f9830d0f56133c44381d917e92d8626484cb061a0cdc0ec8ac50bca1fdc37789258f561a9444348d197d22b1c2618aaf124a2b14449889915962b245b0838f078a0ee45258a79118b231472a8e17144226b44f48dd710d2219c23b86b511a1375e1a08e171cb2375c35a85b50b7e1ba429e8847025e0d826ebc3411c5e395451089ad13d2234604688d3130e231c72b48c59c2e28844d689e91c9223144c288d11bae21a443384770d6a02326ebc9ad14423924462898511a20d0470b89e91c5e1f240464b6197d22b1c4928ac511322b244498acb066e125451089ad13d22d8455f8cc10d62374c6eb8e5f14f20d041cb8e591c92076472e8e6199ee131a72fc925158a224c56588991592130c5578b61157e28844f486b11ba612546eb89ad085a30140ec86ef1cae177c42580691cb70b0437d4b6197d22b1c4928ac511262b2c44c8ac91c2e0cdc51089ad13d2396c434886708ee1ad404688d3130e231c5b08a7906820e5c72a8e491cba213421080690806165c26381d90de1397634d884700d22dc6161835e96c30cdc4f58a23085a30145b88b1507f20c0c0e18b610ef202843e88ac29cb72fa45638925158a224c56588991592130c5578e17066e125451089ad13d21eac5b88a7906820e5c7178e551cb207642638403109621341b0835f0d361b9c1618069118a232c4c2897d11a223ec04681eb0b7e04bc29e4e599caa0d041cb8e2f1c2e28844d689e917be02344698987118e392472bc78d0f1e01a272ac69d1ca7108c4264e499096212421184210d3601a2717c2f305e20e1270bc4791bdf1adc4354b71866e27ac51189af085a30140ec8bdf16c21dbc3bc8ac307f2385c15082a9054e07b40508def0ec92d8621689eb144227a451189af10921a6c3438ac11c2e2c541fc81ed16c205ec14486790d4a1b2443580a108ee11e415382a3011a2b0c01188d309a6261c3ad89410ad52c265848b70924b24945f484c3155e38bc25d88630fce) (ReplayFast.packedGroup 6 0x236456f86ab1ef21cc47bb4f79938a28e45008f371eef209c5784f3784420eb437d8f371b493cce355882715b9236646c8f77104e1cb476f87331572191c6de8f329eef23641108c891dbe209c4e18f33946e3ccc55448d98686182431383ad1d1e1aac4da8a2904421cc441186fb0dfa0d7c1b180bd0ef61df426c840f11b2317a694cf25150e2bd4694882715e534a61a18a7104423ae41d6835f080634a437d4f758c06208a7b9c1eb0de13dc611f823b16153dbe20283609edb079c3754f6b97ea24aa7b4c64b0c393d9e323861c9ecb1a147b1c5df0dd13d860ec84cc9ebf0c6c2504f5d881a3d6e10e835e9eb32b8c2f28ab49eaf175c3744ee98d06314c7744f558d0618527a9c6831a193d4606986229e9f0c3c5994f4d88c221aa7a5c47116853d2618d83a509413d1e1e488429e8b11c41c34f4382be3ca27a0c7af1abd3cfe39b8f3d8636259279dc7bf159d3ce637d8b070ef62cc279bc86b10ce1f143bd877d081e3cd623a847316653cce61e8aea9e63270c51b8f0915c93cbe201835e9e4b3b6c7928ec09e5b04ac3754f259e4a3cae7478ae09e53039c45888e29e1b087c2038315051a3c32793c7130df53c967768c23150d3c8e2308bce9e4333945354f1f979e2bd278ec8e111913c6e2ce8c5e9e33272c51f8ae91e122ab278bc5e50a793c5605580a70ddd3c4e515801b002e00644ae4f11801e24ca773cee702c93c3e0d780bf030e0592786c77d058d3c2e3be89da9e13215c42d844716353c1e29886e89e0b23ac46a4f0383d63c0645b88fa9dff17d47754efd8d2a3bee27b86129df31cc45ad4ef7869239b277ac6a7151d3bce53e86a714f53bc656086a7157d3bbe3418ce09ddb17f4775c34310453ba62fb86830dd21bac5ee88cb11f607ac0c3866e9dcf23c45834ee58dd62f7c34a8b329dc73b8c1d983a914b53b8e52f83ad14e93b861d0839714b53b7e20289f29db73b6c76ec6ab0d622b3276dcad70d4e2b8276cc34907093b5e14d87689dab1a1c56e4ed38b8a173c2af4ed194be1cb45534ecf855237b2766c5e30bba2cca765ca93154a3b2622d83e89d8f151c2a688189d8b32644c34ec381fa11041b74ec19d1e2b5a75fc3a30742290275ec3b70096099a75dc68715c13ae63988a709d6f07240f84eb586060c1c1074eb3952e3a3c5794eb1855239143b34eaf9c8a1d92756c09f0b961db44f382aa9d57173c2e584e6824b074c0924ea98b8a17ca753c5cf0a593a963438ad89d473a3c7494ea18df23a7e3bc8ae89d3b2ba45778e9b8f5a1d4a74cc1cf02f93a5e049808f0dbd3a563bc86f89d27305c5444e918f061de45714e8f88e221aa746ccaf14e13a2e2e987e31d13026c36f46db806600c41b846d78db6027436b4e878132025436f4e858ff6200c3b24059815a0162741c39907362902740c0f90c4139fe0878a4e9cfb1a1c4ae4e7b89c613fc50349ff803a27fa73cc07702f939b612088230e1a38de3168388940f1d944f387a8940708845bb49ff81ea27ee1b8836f05ae08ba4fbc5810af2140c30e49f386860e9468549ef88b60e6425049eb8b02139a4f3c765059e1db24f1c1e9076212a24efc34908b60e645a149db843e1bea4ebc3411cd9008e4df802293a726cc4ed49d1935e275a4e7c9a713a5271e4e389d09377270c4e74989939626224c3c9bb130d26164d589849307267c4c1497d932e25f24b7c99b12dd25a64d1896892bb26dc4ae40a1932602824adc99312b525664c88958808300bc0204037931600da494c025125126360198e3680b300bc02c4055805e015202bc02f00ad013e052804e809b02940264051814a0142027c039009d013601c804c80a300e402840a1931a028200dc01b0141006600c80a0802f005c050402393f6008a4edc9ef0045275e4f5802293a7278c01149d19406008a4e7c9ff004526265038022930f27dc011498593ce008a4c1c9db004525f64e9802292df275c011496993be008a4aec9f30045256e4e8802292b3273c0114097812e008a04ac0950045011e0238022808b011401140418082008a01bc037004524a64c480228133026401140438086008a034c92900d1003e494800e923b24a448e48fd925223f2483c929120d230e49488c291cb24a4472408d92d20232459c9691165251e4b48946927725a449d48c192d22302465c97d119522de4be88b6916325f4458495192fa25424a2c97d128924664be8918919f260c46748af930622ba481c983120523ae4c188ea91c3260c47048bf930622fa4aac98712a9255e4c3896e9283261c4a0490b930e242a480c9871201237e4c388de91b3261446c4909930a2422473c98511cd181e4ad860692ab255c30348d992aa181a46bc95d0c0d233e4ac8606811b236404648cb91ae0232034c8cf00d123264648068916f232c034400f916e003a459c8b3001d22c6458800e915f22bc0074d858f6a361273bc71918852d5e01d8b5696ab00f45aa4d9d8ca63672641c3a7190530fe0588c3e981f1eb46074e39879638e26f1c7151bc5389e1e58e269ceb1c6c68f4bb1872e2ec208cc03b02310c860548320863f02a418f432381520c8a0f5c0a703d5039e01480e681d300a4074431d81520c72112c02b0449147601f851c89f300b427c404f804e013a026c0270099179e05585e680a3009c02840e58052)) (q (ReplayFast.packedGroup 6 0x3f6c58343e187aa0f844568a87133e284c5428b3d14f2123c3528f851a53215c42d8d29091d2cf659e8a831ff311c47fc50018f6a2a027ffca7f0f5e2a027fec0df026d3fe64358f958d62209c53d4b3d942227644ce8a5b1ff21cc4434886b0b821adc7ca8a751dc62cf410b821f0f963fee5fa8b071f323fcc30a861309ee13c462f80d903812cf650889d9133a3f845fa8b0711761ccc7fd8a4303d2128c20484071fae035c7c88b3c9ff704a4027824104c53e5652d8ff9150a1cc44348a13133e3e543e38f0914fd3e5643586b71f293fe6542847508e6118453a87311f293fde5fa8b071f323fdc7f986149fef037c06b8fdb98be13b40e04f959426267c50889d90cc6215c61e8f090ede2a0453f87af190a327c3a98ce509e216e42b58941160d2cf641186fd069e2cf2487c6b119e522b61f088ad121e29bc57a8f951fb6295a7facf9918a63fce2fc85fb03813fc6373853e9fdf2fd458388d5115e317c7cc84ec9fb703841d589c5147228041a186631e423d741b182151fb53fb610682aa9f2b29bc1c9866314de3e547ce8af09f2b28e45008f95155611847e7cba518cd3e564e28a39092a28040948fcf1f273d747908215174a3e4c23a847310ca3b92487c8ad07c2243c7ca4fe9880a39aa7caca711f2a2bcc1a18fe89fd7277c5564fe9904e208c7eec5f515ad3ec64138ad69f47116c556490f9f46243c7d88ee114d93ec61c9890f921e3f747d84fcf88e2097a772cfcf03d63b9212fc34306c6038406d8f5d1e422e6c434886b0d6e1ad47f48bd117ea2c1c45d88f71226317c4788f9903d6059c37883ef0bbe178c100804f0642097a7f4c2e705da0bc412f83ef04c2059c39d88f3117e013a7f3c0a50152099a145c28b07d93f9651b89c3187a3f8e3da8aea9fbb08847ee47338e662dca7eec3431fb93f8617382f104c13f7e1768b329fb73e4c5d2886508ea11cc5fc8bd0974b21ac35a86b710d23c8410a802b06863f6c10e802b1f322e927edcfd31fb617e44114fdb916222bc47a88d502ce3f6a7d8c3431f623f761b18eeb0c1e1bfc3b788569f6327544cc8a0d0446086c7d88f929fb70bb41f74fcd8c2a18647c384f718bd21767e6885c9fb3100c0ad83e89faf2fd45838c5f1f3213dc30c4f939e42219c43486b70d6a11cc5e8cbf511aa2c1c62f8f9909da3f4c457490f9f462f444878f9315513f4e2fd80db0c2913b62fc84ed0c25243e2028da517a23f4c35b846110d208744874fd586860d8406d89fd146a3c161c38e2f1e0a0462487c215080a11841a186631e420d8406d83e907ce059c17688f5121e1efc14a4fd3868621ac23a847308c228644f089a51e423d747728fcf03d603847e8c3610806216a7e7c8f711f22fd47cc8fb797ba1ba25e8c3430cc628344ea8a5f08c21014434886b0d6e1ad4790836107d20f9c06d8bd09f473edc1c98fa31f6d3f3620183e902b619f27e5c4f50e012de60b38b7905293f264138ad09f8f1ed45534fc5954a1ebc5534fc389ea18627e0c82713653efe4138aa09f6f3edc7dec6b11f77209c5324fb9853e1d9a7dbc8671ef23ec64cd8a0f187a29ac3d78fb09f6b10147d9c1e109453ec67848a689e430d0c2078ddb81c60d82456c3e1115a376c7908af49f5f006c00b80449e433c847d6c343162621945378af1075a2d0a7bfc95510453c867908a6e9e6f012c29f4f2195e20eb44338f97138a28e450087311f423cdc2078f7e9bb7376c5388af3075a3e8a6edcf211bb53eae3c28fa98bc61fca7c1c2211cea1f2c7c14f398f8e3ce20c3c34308c210140c34fa591be039a790cda91e423e941d683a5146e2aa47988c3d15d63e9e110872d19113e967908fa390b6100c7d0c2211b493e7e11087009a53111c5ce8b590b5219fc69486249e4336a4507848f0d4a21ac2308a5f1e1230f47908a68915b0f844568af51f3b3a3c358882715a93e2e03489610d4522b61ea88ad147e236456548ad915a376e6ed8a6297a30bb45e8418786c20fa42508e6b094602e40c3830f01ce238446a448f90b6123c42b4ddb935e288c1108edf153e30f4562872d19123e2a456c3d511b2209c4564db18b9636b2456c85b10ae0b6c1ea806b144e11344568bce91b3216c42b82db1b52376c46c81a700f62d6433f8d29819a3a6246cc2db1b52188431286530b52140c03d84e31b610f8646c8d29150e29e453e86830bee1aac337886b07c2208a7cdc7ab1c193e3e3d78b129a530d0c46c8d291e672b2c792cb6f15c134a646c8f251a523ccc7c786ab1f2a2b027ccc6990d2a2cc27cbc3ad1ebb0d0c7ae4f8f9a523e3c7cac3ad1f270d0c11087311dd60d8c7c8c60f0df93e3e6948ac910d6118454f89e9144226b44d78a230e623cdc7c5cf0915853cce7998f8a9f1b1ed45894f8b87aa209c7594f898d0617dc6294f878bf217ec5954f7b8d2a3d8a694c34314c62dbc53348d99a5223644cf8a13150a29f43558f7b14fe3c247c2cf4d14e93dee3558f4d14ea284c4cf8ce5187a2a02515cf75104626de30288ae91b334a446c8f7b1dbe3a3c35589b714562b7c56c8f0915453e0e37e8b070b362cc27c0c36301a618827bfc2211cea1ed437e859b1e2a3df63c8806912e93dee46c8d2914de283c4cd8a6714d21aac7848f799e9a297a46ccd2911b2335c5334f77904e29b246ccd291e4a) (q (ReplayFast.packedGroup 6 0x27c45148187154622643da8ada84bf0ebc5d28bb30d621a941a183d51c9619f40ad83ef07d2100c202885f04be029c0528a25026e191c1ae8a1d0e763f9a12fc2ed0d4a19e433e8da90d621ad435b8ee913da289c583825f12162b443d78acf052a160458d81f902e2274a774c2ed0d621ad435b86ab0c12191c79c87370f5e3ba4583890b052a00240068f7e9e733b9479c89f91132278279cc04b0e760ebc35a86b7011a246c1908f1784820992774c03f00723c5c4f24ee5953a226455b4e4b9b521874310867d0cf2034c0cf80cd02fa138c2d08361013a023c20185851636217a1d5c08506860eac7258a6e87571aac1a183ab14ce392e1d68f4a87574184352867d02b619e46d486b107aa283c5328a410c9618743108ddf09c6168407c80ef080605f442f809d16361612145c3431c95097e44c8793154a08843988f38810b0f84145808510d611d4239846104be28344ea8a6714c617dc774425f90d61184239847510ce097c1d58ee5159226b451089e9158e2b0454f88991f2e2b143dd8ba5209e2cc476686850dd13b967c4905915b9097e435846104be2b2454f889917962b1212fc86b20aa1a0c34c8695136a27c4514900b15b9021635586b70d6a26d44f88a2914ce2b7c5608add010a3e5c829825f08e6118482788cb15463e6447d889903d62b6c76686f085170f841458fcf10d611847728a6f14be22645e58a6a9dcb21ac230847308ea219c77283ab1eba2b244d68a2113d22b1c54f8f9711322b1439b87bb174a2c1c598859d0b323e7a7aec3ab10d61184239847510ce416457889c113fa28d4554889915d61eec7ae505990d611cc23a8f1517f24172772c86b08c2219c772905a9c97103c7254ee590ce21ac230869920b221ac230847308ea219c1d68f9717663c547728a0113c222643da89f89f9f0d0c3528fcf14c619f40ad89d51332283435a86b708e221a47eac3ef07d20adc1768f99160d3f3e37086b50d6e1a941a18fcf07563f5456489ad144227a45638f97030e19f454f815b174a2264562873720c621a41f787af0f7a2c1c4858b31052a166410a86fca0c7219482787f31fcb16745984fd587561b8c0708fd5014a04da7eac3ab0d6a1adc331808515e227044fe8fd510d23fa4554889915d61ef47aecf5d160d3f5604289fd13820eac35a904f1ebb3d747cc4fcf8d6a1adc35283431f9e2b2451089e9158e0eb47cb81870cfa2a7c0ad8899158a11c45898ed91c5e0fbc3d78239160e242c14a4fcf8cc63f3c8308a349f9f1ac435a86b71f9e2bc44e089fd08e20e4c5898fd5080a10345548f9911322c1c3de8aea85170f8474783430d6e1ad4358828b141a26644ea8a6d14c63b842388b131fa63c1476c8e2f01c2314c583836303f63fca145c6b50d6e198c1a18fe507560a2c5648a2113d22b1c7cb84711626061c54f8ba5070e3b647178899020e08e45838ac511e2242c3d78167052a0fba145c6631f260214578847105162c4a042c6b50d6e417423980849fcb3f945639061875a410a7f2cf930d621ad435b86631f9e2bc4238839316263f542028fe515513f3e1a1847104be00ec01e838c84bf0eb45d98fcf04bd31c610a8362974b0d0c2078c7085173fa4554889915d61ef435286631f2602144e089fd0d6e1ad4583828b1749417e82b83e6974b27f41d580e11f262c1c4e0834306c608547fa408581c20eac35a86b7068641740428ba506c50a2e1a1840d18a619f47f9815b0515417607083ab06863e5c5d98363042a3fdc01d80390265416e5648a9f113240da82acf1510ce21ac230905520b32bc47f1caa911323f8a82bc2890ecd4156435846108e611d41d68f9720a62ecc77286eb0dd228044f081eb113223e44fc85e316613e4e05580a70de1097e1d68f9304bd414e1d68f20a0170eb480542b98826212c15c83e6a09f11d42398b069ff3176c288853c87c30f845438ff9209d41463c789da9e8b0d247a2504f87c241168228a86a09b03cc0d4504b90d611cc23a884d10921ba459e84130b2e2cca824c3e707d60d440b3504784823b62822ca8314b63b84821c3491e9541062cf85eea07f102c665503d9426005c00d801913053dce59e8bf5203223dc2cb8f72a0773aec69d4de98d2e37a281ccedb10d540de3da8ac49eef1a1c69d43e19eee29c41c983e0a06b06d405f816687c33ddc1f09033940629c2818c1bb036204d2817c1bf0d5e2c1a815c71b0df93dde1f08471205240ac7bb886aa05b00644b74f778d6229947708f76a05721ac35a86b71caa27544cc8a0d1fbf104469d884b0d360d0c6d283e710d20b0c7ef50298726280a813c0191375401e43583430d622e6c8138e550686401c01d8386a04f209c51250078d6a1adc69d869b1eba2cc48038b06a04b3c740734f638d363d8a811c0b70c0218ca80ccb3120322c1a810c00901cd407e47c8b0703d640762ed86eea037192432b8a4ca0331ad459e8bdd202f1a6c78186ee971f00a40138b8f026540562bc85eea017118423984752015404e6d28f5d042a2c92808c601017e18ca805cf5d16622c1c35a900aa01f23d40b34bed97da1882806c009001a181a805c8f9160e2f740f586eea01306c4375500790d20d0c20882ed07cd401641389ec978f1b0c5e350038b7e18c27edc6c317f13ede34b8d3a967b1ad47db48ad97ea) (ReplayFast.packedGroup 6 0x129c0c884a0a2ef0c4c71787f6a2eb164c2ca8ceaa2e745c42518193031e33828b8c199032a33828b7c21b1fe545b61e28eb6a2d70c4c71787f48d871b0c5e251698822212a8b3c5e50de145963b083fca2c7088c20b835ea2c32cc48afcb0722bb11dc7178868a2b70a9c3b35159802a004c008869722af36a44e851558bea454e31289d0a2a33e1c411514f86c61bdc30c514d8bce452e0f286f0a28b00bc0199144a2931cc468f514783aa073c1fe5145866e0a1a8a1cf87228323fc112513f8482098289ec7b50fe927be18d89eea27714545a951398f261d9289bc24112dd44d63c18022a26713dc2788b24a263172c33f512f839207ca896c78f083a214a895c2230df544a61e1912781f60dba892c07700ea1e9a891c40306e5447e28a911b8e4e1c3288bc5190a362c2a885c449089601ea797cf2f09d2445c52c83cb2215445e88b8f2f104e2b5c419838f22362ab40878341147e272c620911f1535448646c911f90b6447642b843b087a16a403d511b904e2b5c0878341071e0f1c69b8a70a23305cc33f511795ea3cbc274834110720e3c88583c707962ab452c841b222e0d82270c4e10a59445e06980e10c422b2a888c6af1ba9442e6c78a709e5f0d041c78f2f15ea44441e583c914e22ab4110841b06bd3cbe419838f221629c4110885b06823cba887c50b0a2a443a885c83310720e3c1e5834114b2442c7e85115859e0ffa888c83914b2442c8888af4a2270fec20082cd08ad44461a0838f06c60d8420d8aad078e0884538510f8aba2af2886c3fb059a1002885c0d301c2188c565510985d20804149510787f60ffc1808b84a20b0c6c39b87f6a207107c0f184a8a2030e1c875846517e943fe2c684f89647086c59150fd884243ee3c7884aa1ef0d1441145318e2a1ed42988706a1eb00fc87b45318f6a219c2de8531007e21a487a81bf0e2a1e0c85788b9127a1be42de84d50d62147287cc827146943de59890ee8a631ed438a87830fe614c437c50f585de378a879c3bb181143c60e58120a1df16f4876c1bf160d43ae1c382ef071114362ff850d0c6943a606a834706c1439e029855ca1cb14047b350e38032006c02146bf8d7e2fe27d0c3ad1f4143862ff81c0a1bf13a430e50dd8156029429f8a1ca1b71afc43350d984420d8a86bc335099943562fb866ea1a7032c07f50d1866a206a867c32104c143362ff8822a1970f9c864c1fd056a0a52863c7b5215d431606d88aea1870bb458350c18f061fca85fcbd7206942f618984a0a1770e9c62250b982320e1a85bc2db089942d628a8aaea1671dc43f950b18442098a857c0ab01521fda856c47321313f9e1108fe6a157339457250a9807e00ec31a50a797ea22ec02750a584ce098c1718320a14701a44a950a189ee1e147cf509f8806132a84ec7710df1426e3458612a1232f2c7a68aa6a08b0eb41d28aa89f2b41141f08a871f2a424284cc7bd10d1425e846909518be1a6c3c48848a12b1a74849c415109942461f08e8f150d414e2f28d0d1ec61bbc34e9052a11f374c7b18c5ea11b104c845c78b1095422627581c0a10f099413182bb06410ec61d881e9094d3f561a483871e0a17ec05b80bf1faa1852822c3e1208942163c387f4a10708ec38450818c3a41ee27190338b42140a653c67d030e18921f0c08514e20f841c9903287c302141f08af520f6329a83fc7850f0e41f645f88c8a0f729c444b8aad080a2254577831b13de29c283cc1e901cd41de374907583661bc2839c5e30b361fca5c3c5bd170d41c63d687f2a0b717dc3094ca7810a29c457983ad15ea0d0c1f0905b11322ab42028ca718cd41be2868fbca0db079c0cb86eaa0d7034c3125069816e046282dc08515e6416c57750678c96188282dc08514e20eb482d8fa0a0cb19543114f8184423e02831c76f1a3d416e042905aa0c311bc583505d8442098282dc40314e21cdc57a822120b3319442f4fbb8c8e18827a4c1bb019102167a4808508e23eea803c5a10cfd3eee5e78fba9e933d2404284710726401a7dec5ff0c613e760558ecc9ef33c5447d86ee9e9302147a48fbd1e920f840428a6f112e3de27a4c08507c23d247ce50558bea18c27dfcbcb15d93d2644b889520aa2f2c3588fbf08c23d2282acaa708c22f3c7e44c118dde04146084f49880a3d22829c1df1665402e20183609c97392c33c4fe391c2039a7e7c2cd0ecd02167e7808514da0e4c5018a6c9fbf07048274fcf872e02147e789d513322834238886b17a61adc72a8fde9f9f280c0424fad8d32038c6704f7f8bc61ba27aec9090529057e344815e9e031bac37481af03d6178c7804f398bca34340c986ee9dd317843ba87f282bf057c3374085810a3a3a725c1cf0cfd23ee0f588cb11f50eae37785950dd5097e2b18764830f067c06680fe810b02141a183e107aa061c5368af108e221a412f8fe91fc5097e3558add0d622b4c3528a550726192c72541879f5a0eac1d78ba517661ac435a86b70d561a94042834307c20f540c38a0d13aa299c5328e4b0cfa191c0ad8a6104be21a41f783e9056e0bb42018405160e023442f8a5f1662246c3b788990bbe0c7453587350ff1097e4ea8a0d0d6a1adc239846110ca023452f891b113229ac2f287350fe61fdc15f831c830f0eac1d786b50d6e1aac042860907c23e5c238886904be))))) (q (q (q (ReplayFast.packedGroup 6 0xdcc20184a109460c6c0f4899b077e265a8acc9c3133e00c40199123002a00440098035134e270c4cf845b12d247844e391591099475e3f884a8a30736f44e1899f006200cc41c83709b7b004400980151386267c8eb834912d247844e391831b7a1a5c4d751e1806200cc8efc43906e547764be810f0715460e4e1899f006200cc8c151db89e2184a8ebc9c3133e00d44d38031002a004c008803323ae116c4b483730872271c8ac8cf6a3af475c36dc9c3133e0e3c36d51d98d1a21328ebc387020a270c4cf8035134e00c401780150026004401983730806128c0ec815123ab07a44be51d38bee1a3430a51d18bca1fda7adc4171eb5473e24383f8a39b105c1af8da9857612824e1c9c31b520d044d98cd3135d472e10d8206a393036c06451c780c610641b084a9032e459c18f51c5868234da8e1c4192383079c25149cb8c96188a4e1c9c3132e00540098011139646e44e851bf8d2e311a4e5c035134e20a44e5846713860d041c88991131600948df8e1710d621a45e986e31c5e128c58384171f3146fe31383411322262c7e98e1710d22f4c78251bd8c7e15628ddd07d009946e63258dbca36f16f438351b58612124259dc2a7167546ce1a08391168546c620d84a0a35f118c1248384a3330d041c884652313045c1c34ddb8832376a63ac39108b631d20e2c1c5024d455e0e090ee93870054009801122ae0d4c01a8129079e0d044d38391005e00cc0f489c3070a129c11b830d04fa44da4e1c0110026005401a89a708ce272c6d489af138646228abc015002600448cc8015002600448ab89c3821e00d44d389ab83d20e44070813093271e0c4294035802a004c0088993006a270c4d589c7235310cc8d1c89710b5455607090d89357004c00880151356455a8a2c6b119f526ae0098011002a00cc4c98035138639c44c191551396468c4cb83c9235226ac8d5899b228a008c8d6c6971a6546ae1108732a3530f2400a8013002219648d291a78a62008a8d2c89b0e7a210a8d1c013002200540198993006a270c738898322aa272c29889bf1d7a266c1e391458e7e451275ec0e116e900d64c98031006600d44cf842d06e50bd63d78b66806b264c8aa89cb002a004c008803505ea25ba65bc7c517e90bd61ea80150026004417a89c7086608841cb834106c60d7c8a481950022004c00a89c7092a2644012876f058a109c49188cd0f0a32dc4df42f584421cc41cb8341092a264401290fd06c60d7c211919d1662232448a892f23420bd4070919522921bf43c184d909f23af47168320a34311e41c3919f837a21aa8cec78d1f3e3dce2cc884885eb088439882f51ee5463e05c81649ee70e5c87e802506820d7c211899110921e3446488e106c612544c5917f01ce02dc8758f72a2ff3e4441142f5872e08841a0835f108e452201ac03522b20bd28b0c4212115454e23c8fd582160e1a17ac03522aa272c1cb83411322262c012884d1092395470b8b3d08421e348b040719a66008a01ac253132645544e58015002600444e3843300e225f401a89bf1132216a01ac011002600541ea8495006a00c417a915298571aac435866f08b2056c1fd42f5872e0d044c8802501c231141b182c118560bd434c869501410bd670b82c1167a0bd445d891f1f8207942134fc18de204dc2f2805085eb26444c580251f0e2fd40fd81fd08ee38b471782f4985703844c8802518a6185c0cc85990143109c039c8b7124101c600a801300220f14039802322aa272c1cb8341105a2644018802f004a00cc038814f02aa07b4615832b014216b43948fc105061d143da8de30e0e195432789af13661ac428c8b5719e53f0600982509857004c4c98433005e00cc13e8237070a11641fc82ff04a101ce4c98433005e004c019833700e609f423e825080e722646154071878a264c2198397068201cc038802f002600440198105070e0e2422c823707f60fe413e81cb05ee049c0bf82ad01421b2472f4993a2aa268c8c789931f82265c4e58015002600444dd89c722fe260c1cb919d08e226444c58025179e11d44348bd31fa946760098011002a45fc4c18397139611c41a48031005e274404283c5070e04140aa864b179e26ca7e0c015002600448ab89cb0022004c00a89c713760e8c8bf898308e20d2407083851f8200540098011139611c45cc80229f830d8c11b8991131600bc012803303f6088c110899b066e0a043898741135613d430b86190df23c847c38f1a9327264c4d183491af23f024c9c011002600548c789c7112e264c4ae88d9135e268c1a48cd31f81466e3588cfca333209c4e951978d3e21228c7c9a3002a004c0089197231e260a8cbd1551396268c23883491322262c018802500660dc41b9838f0806213484a82b907ce385c5e983850d36317c1748bf48b7716ec8bec4d70ad545560088013002a20944dd8035006220a44d991550026004400a8829136645f44c191958682208a8c9c51b0e0d40263599008a323045c319518f802a004c0088fb722ad45f6018801500260044019917d06e20dcc1dc83bb085a25bc4be89a3231b090408783490711462e45b89210849462641489d2a30f1b4433c518582f219f28c1ccf706e54606240843307f145fe018803308860dca8bec38f072e1b6c4cf517b885a0fe27dac45f1f6911d623a8deea2f3) (ReplayFast.packedGroup 6 0x4402240478022011a6f6c0111bd939160088e4497b700445ed4b9d80222e7261ec01118792d7e0088b5e80f7004403d4b3780222cda58dc01116352ce60088b38a4470d046695221939a028c4c7921f81c207a48ee9123026e3fd445e8050a43b208c4248e5509b21a6c34b8e30a43716a428152198a06189290bc5a30b09485632a80fea42719540a852118b42160a907c2d3067948260d0817ca3ff1e0c37d4c4d80222f244468989240e008c04b8c4d12d247fc904920b241e3e3c4c3520f93121d9c906c7ab1625482e16582aaa413110c904836ca3ff2f244468989112e26ec90391a323fd31365e4888d1312481c011844310be468c62687af130d48260088bc9111a262490380230886025c2598f8d12d20fe442f91a31709481e44c8bc8a40b068c2665203845e0dca900c3971a5543b62d990eca3ff008c4c387af0ede00dc4ac89290e52339443481bf0fe62f7437d86f90ea62d9c3fa81fd0b26135c17588b9011a2c1c46a8949122207042b58b6d06a228aa8d1c01123fe26ec4ad8b1b08961e4c011879b0ede216c8d189cf240a00443c9802323fe26ec394895b1636112c0c2879b0ede00dc4ac892910b6468c4e792030fe61fd46f08fab0bba0c4c18c8c5f119a480448289d7220148161c783b506de03dc4be51a3911a468a901c01123fe26ec3c9802312b62c6c3b7839d08961ca40c2803712b224a437d87b704220dcc06980f701fa25f44e881e918d21ee4098810b1fad48060088729030a010c020803712521fcc3fa8de10bca0c644b789851f3a042c08b897d13a60efc07b864f02a947fe008895b1636112c8ff888910b547fe008895b1636112c3c980230f361dbc04a80971312468c24889cf08ce47fc1b7819f178648028ffc02307860f044be896f06360ec28d1c44b131247fc8d189baa3ff1ca48ff92019f1a25a28ffc44b23fe0ee41178373033e216c2598bc2a3ff30248fec2110df531360088097170a313443451fb8d8a11ac43751f98d621ba2591c4f709e22c8a8fbcb890a3215bc26f51f3a3d2478c8f891f2a3eb18d42de8632a3c71bec4ed91e2a3e73dc45838261057e2cc28f8c23f1fc21c228f7c10d0c6647b60d98130a3d7097409951e9843e478e10b8b24a3c317d430b822123ba13c41b18367068e45c437d88af058a23228eec21b068a0d8a8eac10f0261460e39f8842a2b31aec7a65123882e088c1b34fcb862a087c1304f1b883e36f6349884c9b331b0443549af8bfa26ba4e1c5d7061a20624dfc4eb0df926ce2eb855a935f1aec31949a783d204c229dcb2b009a143c29d49a386263e724cfc46b1665266e35d886a932f14546cc827c93231744443498b8d2e33aa36dc697109900d62fa8634806719e4018c5d30ec900be0d881b310d500961a3882280270bbc0094015840607ec1af401385c61282008c015002600448f189bf22b21b6c4e1899f006a269c017803322461284251830d133626146de89b3004a1d047e58287046e0efc8ee4025806a269c36d9159002a004c00891230946266c4c28dbd136612844d182bf1322262c012896f061e47ac0f0803111aa232435785970b3a1ba2018c015002600448c189bb0db600d44d391592246128c4d184a1057e266c4c289971b7a26cc4b7830f006226bc8f58f1b0bea1cc44e1898b004a22fc470804f01ca185c37b84f104c646e611c88ae9e3717d48ac86db006a269c4c8898b004a043c0ee8cf1071618d42de823917ea3c6c4564dbd9b7a00d44d380150026004432791d4932f456400a8013002236f436d834d070e041c08a89970c9e274a89bc34d1a4b17ec41149a3802a0044009899b130a1b6c01a89a722b2448c250830d23c626fc4d182371f9644da018d1831b7a270c4cf8035006200cc32a8d249f9700bc01987410501266e00a80130022460c4dd872f133646e464e8fcaa37300540098011230626ec891899b0e5e1b6c01a89a722b2128415d86fa9f971b6c01a89a722b200540098011230626ec89184a11336268c171872f0946478c4c8802523d2064c598891523720c7c4d782551f95268e00a801300221b6c8ac89c3133e3b644b4884b23d9266e00a80130022460c4dd872f006a269c36d91592246128c25089c31322262c01282bf1336064c2ce88c918be240c4d1838b070a06bc1a6834b115e13ac37e822504ba0c3c29f853b0b622fd24d1c9911336167401286db006a269c8ac8015002600448c189bb2246128415f84a303262cc448a872f23c60b8c8dc831f135e096c27a8ff093371b6c01a89a722b200540098011230626ec89184a1057e1cbc25189c3133e00c401991ef23d213cc2cb878d0a7e271c12d91e113360dc44d183bf069225f40968386a3d300540098011230626ec89191ef0e5e00d44d386db22b2128c25091e9237227428f7c0150026004436d91591386267c76c8969109a47b68f089c6a37347ac01a89a705c607848dc51eb806a079c4d351b9806200cc4e1899f06e2478c8c180351322262c0128c5f16622fd448a831f04a6096c1e991b91ff226ca8f4c015002600448c189bb0e5e00d44d386db22b2448c25189911316009427a86190c26063c41085fb0bf23e44464838503f622ba891c9c3133e00c40199122a3cf07a467c91e58de216cc2f351e3806a269c8ac86db1386267c018803306e2)) (q (ReplayFast.packedGroup 6 0x30b450d8091011e024c2988a3311364c4c1c783bd078e0f2481e9155941e282c1a09154a62702c40578d87099d4c466168a1b016602c43d587b51466226c40d881d0ede1cf473b8a1ea61f024404780930d4a1aac789895b0cf94c3615f82c509514c2e2ce85970de14c2615e831ea03b1ad480e495b8b02256a983c77919324c1637d840304220db2981c6871b353416104822e985b30b45078d0524ed4c063c38c5ea4ef1c6c5ad4f4f8f26217a682c08f0122024c6b88f131e9e1eac6168a0f0732119c431849509221ed43df8241146628bc3c987650ece16044ad923f1db234145094f4f947649dc7a78467092a218c05980b11ae6206440d882f113d3d3e51d8c2d141e0e6423389cd0146263c3b788491096385c60b8bd303321a6c371841d1e9e129a97fc8350c3930b605980b1015a024446d8a33183e1eac6168a370e7e207440c88950ede28ec5878a1307820a1412880b1015a0a1c1048284a5fb0a1c1428209046530b646d8a33183e1eac1ce882d08ce125443189cd0146263c38b87c90f961efc51792fd0e82287c6168a3b193a385c60b8bf5249a107420f8c5e985b023c04880931ae23c4c3c987650ece16044ad8c2d0cf9256e047806b12b60074154817c92b70244036895b02f60aaa293c4e50a4d4bf605980b1103a20643c9889ea5f71e4c42b52f98326128a97bc0d306c203ec50952f58d4a3a3a979c34106c14bc661d831ea5df17f4976c6bb189541ae8358360a5d70aac95b52e9803a05f2973c76f1bf14b9643592e3837618ca970c0b3016202bc424884d0ede100c40d92d109994b7e20f92dd8d42213296dc41d10960afc25452d9873a0e2a916c31324594b5e3c583190fe94b565aa870ca5a719b442485630ede1d92968c4591ae54b3e28c9244a59b1ef45a652cba492128a964c41d2115400e2e09002a58f11a43e58868a58b1aec5e552ad8b024ab2961c40b10954b060808372a57f16cc2e087f2a57b47f41b652bb8b0219e295cc051026d4ade3f18766a56b158c33c52b388c22e62958c767145d4abe28a8d76a55b07e44ad52ab887232ca954d1d70ddd2ff61d78c4501c22ff2953c5f71ea94a960ef86eaa5470afc25052a18ede1fb442f840309414a7e7b3852ca53b05ec1ff529b8ef21bea94cc8e101c946e64c780a3119227348dc92989aab108c6aa8366a5332734051898f1192317c4578909068a0a5c10352978c4a033433e529581de197a949c18f2147428c2f35291929a179a941c6a50d4e4a0a947c68d10914a362018366a5171a5c62c52898e56310a942c71f18d54a060bd867ea4eb09441404d35816602c43b787791a693f6e3e78a2e9c0b02c40578c569a87133c240845498e30d146384d1982b2055c065812695ef0edc025813282131ac431388630126023c36f8717015e02b40518091131e20b40848a0b250a381431080d301f640f468c810502ae0e3c8ee8af70a32145428d8d43143e13a46be86fd0442283c5ab92749a331c5c05980b10c6e219c6a187ab0f6a13a468c8a329c0b437c37e92810422218c31380b1015a086c1108a0f15ee145450f8d7d0e8228cc4518de3078a381257bc9cd0146263c31886370e1a1c1c30085ff05e21f245e788af03762352084c8630c4e023c04986df250a188486f81290e2e27340518091011e263c04986f90dfa1dbc16181091e262bdc51d8cc10a62374c3c68fdb179e1f2c0348b3112a62c1c0dd802f1bb24a1e2f386ee95ef01b4037885f0cfa2bdc21c818682132734051898f0bfa266c4d78d5f104618c4179810d021207fc88b52858122023c0498a230bea18c46a184e908a2184c34192838cf23c4a940cc15142549fe2af84e10ac149f63da927b88ce21ba93cca3b24ef14c451952759b92145450f8de30e8228ca6f5c0b1015e37aa939c337102d49c62238b1aa4df10e41fc526d8ee21d4a71bc8211c6d40ce5829032a4d72a6c6c68a92a4d30aa43b5526386e20db40d39262a4cf0db4932c435086e01ea931c2db00f5498645c8980a4bf1a1c3558670966b0a9c59a525d854e0fe41848766a1330b9484c525b87820f0c02a4c438ee2310a4dbc603136d49660ce817ea4af0d3c41152558d56357c30984f709ea43544358b3d0dd206dc1798b1e9dcf19d433681b7031a3b9a929c85b10ae10f45ed52519636112c42d4c9d8f1a3272927cf630dd21bac2ed819116654936426924b8dc6128a924c86917a600bc1738b06a48f00b40158700a48b44dc1a588aea48703d407e817ea26344c433e49458ada251447a52419416006400d801712f948fe1a08391070948f62f1869523f148ee0f386990dd548e60d380fea46f1eb453f523594b629d44ef8a72a467411c5475231876a07a4917cccf094548b618c8b32a45713a40f492289f7b13547de52298c4a034c8ea453389d2182483584d503d227344c78131026e18bc084853319f2166427c892b12662cac461821700a1489e274862501a604dc7b38533143d48963b787ed2443217c20184a8a2430e3c129852f2442282c3279223144d00460089120a23b004488e510b8022442a871c01121c538ee0088e3a891f00442474faf80223eba694c0111a513c260088f089d6300447584ecf80223b3a04bc011012d3a1e0088e869d5f0044757409580220252021c011008502660088098808b) (q (ReplayFast.packedGroup 6 0x30b60378d5a96f71074425495b83f61bea1f0c7710fe904263948c8880df2dec51b871701260244047895b207a218c03783e1142e283c6168a1b1cea1dbc0848a3b18df10cc42f410998de024c048808f12b640f40378a0f1cea0884815859b0212282c4e680a3131e395487e853121ee208c62f8069068e2cac4a984d5137e1c1c3e48f830bce077c35b86ee98df024c048808f12b640f40378a0f1cea08845bd8a372056166c0848a0b075e47c443183e1104213641af836308060b1406e80d5198e46e2037cb7b146e01bc0498091011e256c81e83431046306c0848a0b075e2e9423a89cd014611c47478b13070e3b643558e2f0f7e31bc58384d911e2242c37e903521920fba037ca1700de306e35a8bf880df2dec51b80930122023c4ad903d0212282c0378a3b21fa3954051898f1bd61e345988c1a9cc31f2c43482ef0e11306e1d789cd0146306a6f5ce55075e2734051898f10921a6c5988c1b8682454c8af406f84a6024c048808f12b640f45bd8a370212282c1d78c2d143602c4057843300de306c2668899146637ac06980e1144632cc64d4deb81260244047895b207a0d045bd8a370212282c1d79153185a2734051898f06c60d841118cb31a8237ac3fa87f91c5e3b3446a8191033222fc7e04deb939a028c7168de69a8317743dd87f2983730b450d84b310b501be0498091011e40f42198341016202bc056806d00de131c22c8b47070a289c11b827d042208cc1b18d110042034c51186210c8e4862084cc2d1436024c048808f12b640f4084834114462dec51b839718360f145078d2f844234b68bf836298372dec51b80930122023c4ad903d072e30b450d8341016202bc0568d2f04220884507827d046e0e141c48459020a131c60d814e932f33cc5e788ab86fe334a084c0930122023c4ad903d16f628dc05880ad00da04243258655144e287c3588d2d071e0eb45078d41115607e411989969a83180462548ab96f628dc0498091011e256c81e8d2d075a0e3c084864b144e1ac432a8a1f20de04a46168a1b139a263c59581c1117601347fc8d4114762f3c4e680b1015e028c22c904f1156131a6a0c0930122023c4ad903d0146263c87e908e9a5b34b40498091011e256c81e8b7b146e30b450d80b1015e02b41a08d2f04220884507827d046e0e141c48459020a131c0a7840325ed34be1a080b1015e02b490083630806034c2638d41029d34b6084864b144e1ac45bd8a370caa287c83786090252024c048808f12b640f46168a1b139a028c4c783c5141e08841a0920106c6065481180e711ba237c5958239070a11dc23c901e8213024c048808f12b640f45bd8a37185a286c0848a271a5a0d0469783c51f02283a697c0b1015e02b40ab8159020a4bdc6978386995b104c87d495b96f628dc4ad8717195a28ec51787791cc2288c631c6fb0df21bd486f495b96f628dc38b8c2d1436256c3d58da710d22c4c5078459142e0ee46f5495b985a286c7308a23011e02440498cad1476497c3438f1310c6256c3b78c630cf23a5c31c92799b261872631ccad14761dbc42584031c2e497c34e869b0ec249e422c847118c549e64e680a3131e21a45e986fb0f960b04599495b8eca1d9c4ad930f10d63a3c22c8b15142d497e6168a1b16f628dc6568a3b109221346cd876f0f061e343c78403145e28cc9708b3d24f20e3c25983b9141e1cc4989925f142d4c4e70b89cd0146263c84a8b130692317c7178bf4a4f330b450d8e61144632b451d80b1015e0244047806b0126131c22c886b06de1a9435580f524f23c4c958c17d0cf939865bd8a37195a28ec34b8d33146630b450d80af1cc210b493c8c05141e1cc44248d9b0ede28bc92fc3f9162a256c6d3876492b7056c048808f0126158c92f895b1e2549e6048808f01261164434886b0f561a943558f130cfa0fdc4248d9b0ede4ac2730ccad1476285c23a8697185a286c43180b1015e02440478b131d1e124c35a9279071e398293cc47106921a5c4e680a3131e212484a82b91c5e1e345994cad985a286c221885f195a288c0578c2d1436110c0589313098e0ee450784cd113228cc93c8a0b139a028c035898f262a4c5c10f821706e6040406683fb142e2c4c23a90ad0f763fda98bcb7b146e30b450d80b1088602bc98984cd113228cc3948c64a62b30b450d876f16f628dc057844301624c4c2668899262a28ca989cb7b146e30b450d844326261dbc5e49207096628cc1b693158e5247f2989cc2d14364c46221885ea4f330b450d844316f628dc05880af0776134444c8a330e5245561b6821120b136761dd9126995b30b450d84431966481c5198cad185a2dec51b86090e521ed437d8d770e121fd43f98fab09aa0b8c15d8255063a179427c8d0f9262246a656cb7b146e30b450d920714661ca42218cb096f732b450f8b7b1446209c51386b10a2a343c32b8dd514152d861a08b609a1f32b46168a1b16f6288c6878827144e218c049808f0dbe02c4057809100de187428184e30cf23c4c2fe91951046284c1a483bd142e10b42684d7d803e03fa687cc2d1436225c44d9278995b2dec5118cad14661ed441386531a1e35f2656c8271b392dee6168a1b0122023c049931114762dec81e8cad071e0f1c1e49154995b30b450d93111476225c05880af09a210cc6565311a622) (ReplayFast.packedGroup 6 0x229e616806f147e280c48e884a8deb28dc4538a1f012602440478c43207a1bd4507906310ad1bd60498091011e310c81e85331416318c1e2834118ee1bd45118c838caa188237ac0930122023c81e83970dea28cc1a08a1b139a028c4c78ddb1a0e2184201920106c2088c10d8cef0f0a320a683c3411bb61dbc67fcca919df2734051898f01b61be459186fa9953376c4e680a3131e47748918fcd0d2a320e8a88c5e98ef024c048808f207a0e5c0698fd098c7024c048808f188640f41cb8c6301a6024c048808f190640f2631c0930122023c2998a0b015e02b47198159020a19543278a23144e33cc6a286a51e26049c067867c98871bd4519806f147e329442d8a1b080610e450b89ef141e341c2998a0b077e285c05880ad18860dac13e82371b85310e057853314160efc7198105187f116c6544aff877e195407d87e8914f28dc37a8a3300de28fc2f288570ede229c5078d1f142632946ca8a1a914f28dc42d840310ae1dbc2998a0b0122023c04988a714462bfc81e83970df213a41a092f70c492bfe4538a2310ae1dbc2998a0b077e47f457f48a790ae1dbc62846f580de28fc67780b3015a229c50f88570ede1be437d84e90dea15642b0850b0e8233fa453c06f147e33bc42b876f0df2314427488a7144530b60378a3f0f0634d4519488f88b640fa299cc2d00de28fc6218c630a6628cc61f8893111e28dc38b8a1b0dfa0ed49158c76987f28ec0378a3f1a6a3c9c61f4c63988628ec2998a3300de28fc048808f012637ac50d88931a6a3814631903c9c0b01bc51f8825146e0e8c6218a3b00de28fc6f58a1b0a6628cc4498e05142e34d405880af1096100c2668ba908b2411c5074e05885a38126f5c2110a6604a40378a3f139a028c24a81e910522094513839b021e04c463480d31bd6284c1b8837307a6100c12984a30952368c172846512263cde5fa8e978a3644426f5c06f147e20a44128a370e2e0e6c5138c2d1bd648ac37c4deb8a6628cc0378a3f188628ec69a888f146e0ed43c6878f03d2028c4c78221083639546634da3894612a4172831e998f128c2548b3105ca245418f4c63a2d2212c5878a170806286c4498e04988730b42998a3300de28fc677888b10ae1dbc6218a1f0e32318a621c06f147e222c42b876f19de310c37a865319a228da621cc4300de28fc44588570ede02cc05688250ac228dc64bc4e919231c5c37c4c4380de28fc6778cc71116215c3b780b3015a024c38986fb0df21bd4274929f0ab130b65118533146601bc51f8c43185a28dc1d1871719de28bc64f80b3015a368c50f8deb0df61be437a84e909e215842ac87410a16283c3868e7513b6085c12c8a13192e04dc6528c909bd701bc62e8a3e9b47288c2998a3300de28fc6218c2d146e314462ec76f1991310e6218a3a987f01bc51f80b3016220743e78c3e9887288c34b8533146601bc51f80a3131e32ec3c7878d1a6a224c50d92df166225348f384f519d631da299c53314761e0c38a86f909d201bc51f8c2d146e0e8c6998697144618940698829144e043c09886e30dce33c431b87f30e0a38da48eca1708063812299c533185a28da299c06f147e14cc1da8da3143514ce0378a3f0e2a310c48e8ca5143607a462e87070a661dbc42f84030872128c22d8a168a671bec29986f8994b22345e44c5d988620b438a87e7016202b40f492250df61be410884e90a661c3411b86250c3a48ac0698a27026e191c12c874518b924760378a3f0122023c049903d123a32943b78857111a286c0f49224994b024c048808f207a310c38a87e71cea1bec37c8a0f042213a4652870d1bd6286c299c1e90a66489c5134deb80de28fc446885b080610cc50b8d7f868641aa652c4e901260244047903d105a01bc51f80b1015a08dc14087450c4a3d9c0698a272456286c4468c8390b60d04805491d9886182438a89cd0146263c38487071f56329473a86fb0df21fcc3fa895b044613542f285dd05c613e4495893316562fd448e80690222320c18e4ca58e2a3eac383870900de28fc051898f0ede1e1c42f88570806223450d81e92552004c73590f50706320a621c091011e024c5118c430f56329481e8deb0ede35fa6f5c7150e1231443f987f50bba0b8c74b4d7f999e03845fe86f706cd329638a8c430f563eac3838709144601bc51f80a3131e0d4c652876f0f0e215c42f888d0806286c0f492a9002648c425490f50fe21a643784ca58e2a1c1c2858709144620b409480b3015a1bec62886f90fe61fd44ad8a1f09d213c42ee82bb04aa08942ac88ff0cba24d4313851c9887288c416806f147e1c5409480b3015a35fc6528a13188637ac0378a3f0ede215c42f888d0872286c50b845b2461310e41687150fce02c4056809100da287c3a28c4318a22dcc2f284f5145e1dbc1088f370ece217c50784391fda0a02652ca23139a028c4c780e123ba3f0450f8c5109ea3f0c3c2878719493f066bf882d00de28fc38a8129016602b47e08deb8df213a46f54fc1905a01bc51f8129016602b43b78771145e1d942288deb8ab220a432e4d7f944635fc6f54e9781c247744e680a3131e39d437d82231fea3fdc45e81df257135fe0378d7e9bd7289c2fa850b0122023c0498a270a5a18c427292829ab700842834cc789fa229a644c3410711229e30e88a70c49)))) (q (q (ReplayFast.packedGroup 6 0x1c548ff4d478efa44aa3efc06b033e01ea3eec7dd013e1f7a6a1cf151e0134d64318f949a571e0c3fa4d07805647a2591c02b164533fe01f9116810b218c0424cef807a3dc247dc0a711f532a61d28f5a99371cb485049db8e36276a640c5d31d59318e38d9050988702ac8764bf7807e43ba5f1c4d721fd2f164128f2e947f0bfc7f645278b92149a51dc20b241528de06790f0946701ac00c80170036273a513c0ef01a1288e0358be2943f00647d74a1b95922bd44878ad4942f11c476c4a1383d24752507c41b14170e4469549ef81a618624e6c957160d263e667835e914f078464047a38d561a1c37446f581aa0d8a299c71f227502ce3588ce48163007407f40af8d6a2f12056c5150a721b84625409381f6023e1df837080df119c91f406d91363d1a035c06f147e20943d1806f147e01ac059888d143601b4058808f08b2116c50b8093142610e4937836d0147082c117409380de28fc03580b3111a286c4458a330162283c18d8a37073a1bd4048c221227d023e0588a0f00de28fc03580b3111a286c51b839d0f4614cc50580af015a02440478093014640f41a08221070e35441b140a380de28fc03580b3111a286c51b839d0dea222c51980b1141e0c6c2508403094e31e43d1853314162734051836f10be034c07d876f144636546f085b50dce185467088210bf63c12058c06f147e01ac059888d143628dc1ce87a3114e285c0588237131e0e1491f89ef1426084421c836c931f229c50b87a30166263c5098439144e0db24c7c06f147e01ac059888d1436119423180b1046e28dc1ce87a30dea222c51985331416273405780ad0146263c1a08389020a053c069912306c2100c20c84971d9a391a058c8a7142e1e8c51b80b1015a0244047809304fa08444f78a1f08b2289c81e898d1c0e4802513c2110dea247405949ef81661bd41a089ee943f02b405887a304fa08444538a1700de28fc03580b3111a286c51b839d0dea14cc50580af070e04140a780d306c627be509891d88724162453c06f147e01ac059888d143628dc1ce87a30dea14cc50580b1015e02b46a38349070a0e1c11b810504fa053c1088c6714260dac82c47a3946e1bd40378a3f00d602cc4468a1b111628cc2998a0b016202bc0568091011e024c1c787a3142e0d2422d8385070e08dc082891d141e0efc81e8c67080a31d4108836103ce0a04069815113de229c5138a1e93df01ac0378a3f0166222c2998a0b144619543a2491d871e286c4e680a3131e27bc18d823d0806101c2048c7910be3b346cb47a387aa0e3c37a806f147e01ac059888d1436222c51985331416273405187a314260efc21c8a0f10be0c6c3b787f90fea25942da85e318f224745fa82411176013c132491d80de28fc03580b3111a286c4458a330636211437a80a3131e118c11e84a122f23f2c039c07308511e8e1c786f500de28fc03580b3111a286c1a087a31446376c48e8a3b19fd2f865f0855894770d040378a3f00d602cc4468a1b0dea376c4458a330a66282c4e680af015a028c4c787850f0e32a44648c5f01a6036c0a881050712440412387b7115e28be28b8706944f28dc035806f147e02cc4458a330dea14cc051898f09ea179429f8c5120fe013248ec34100de28fc03580b3111a286c37a838f1bb60d4c1e68253111628cc29980a3131e32a467787850f0e2cc445e804d114e2fdc50f48a780de28fc03580b3111a448450d47a380de28fc03580b3111a0d4c1e6825306820e3c51b86f51436222c51985331416273405188a70806480497b86210c9619545138a1f233217948bb891d0dee14e429f85110f460132453c0b310be1dbc453891d8dea14cc505814b1935229e059885f0ede1bd493c40b380d614cc5058091011e024c51d80b30fce1e0c45288a7207a24741e28e75141d247603580b30fce229451d878300de28fc05880af123a1204710491d8126024404788a7207a02cc51d878322d2285a453c06b01661f9c4528a3b0f0614cc50583bb114d02ce6218a331476341c0358533141601bc51f891d0ef228bc0598e850f1a1e3c3fd88031126286c69a8d430d2e318c5118c832065350e035806f147e224c50d891d0f1e1e343bc8a2f01663a1469a87fb10061d9c036884d177a100c50b82a9240534d62998a0b139a028c048808f131e024c06980fb01da288c34b92df0c2a474c62f8f87255a3c4a683c5331416310c0358a3b146624743bc8a2f01663a143fd88030dea1d041df8a1f2066318c4268403224e288c5b98c7789ea084430c80d306e9318e34b8a2301f61892621ca3b0122023c049903d146602cc48e806f147e01ac4498a1b146e0ea420d8c430442283c3a08a1f0dee1bd43c6878f0a66028c4c7884d1caa2334598891b117a368c0268ff098871e343c785330146263c6aa835f06ce213445b83470d2e238c0734c2d961e40f2501c2a90ecd02ce48e806f147e02cc058876f0ef23f6c40c491d909601bc51f806b1126286c37a841b123a284a37ac717146d01ae51b8717146e1bd451d806b185a24762998a0b0df60844425884908061a5c6248a22914f14cc505884b1092100c34b9127144501ae51d8c2d0122023c049903d00d62c3c50d406b80de28fc0498091011e40f41cb8a3b0a66282c03583c5114e283a035c0b1015e01b40358d4309a1) (ReplayFast.packedGroup 6 0x4fde9fb8ad6a7eb4fd457553f793162b2a9facae525162b1a9f6c6970c251f7693487dd0ba909be89883f707e64fb42b8817304de01ea9f9c6b115a54fc65358aeb22922a029f6d13107e6217c9ec84e924d219e49f693d684df09bc3a353ef97963a829f6c6a508b21c4c4358ea0a7d7042457353e990be215c21988a2a7cf0db41b983bf02014f965618ac5190a2b1a9f1cfa714c54f865698ad1190a2b3a9ecc82527b14f7e9a7885ea7bb2a145408a7f251629e29edc34116854f669ec83f322614f6636787470e8a3dc4898850107ee05cc03d826f844e0b74137820ea7af4f4c57853d5961e212434b8a9ea7a34f4454153d395da321457353d19502321453f53cf887a01ea320c863002e006c3d587bf130e37b49e482a10c8201ea9e5cb55070919060b988270cfa1a9436686410c72005c81393cf27960fea9e7c0170082100c93281a5034e40f43108151068227446229240a79b1e341628b32a79734247fe53c985420a9c15480770af24f249e38765163619fc0bc817b1ffa006c8d38f2ea7930a843649362a78f01ec2bc8eaea78b1d9c3ca8e452463499491853c38396033c09353c1846e4efe38b8708a0c311b483053bd87720dd29ddc1df0dd606f409a53b9847e4ede3e187089ffb00647fe53b589ea327c593cb731fa618645938612a76744c46d6867ea76344c433f8dad0c494ebe27d855b275b167c27353ab80f64d949b653a98c9630529d3c22d06e946ee0f381e923754e9645e804ca747063c47d4f5f87663d7a4e5c0fb13954e86228855aa73f222c9ac539d97ae05929cdc4111bfd4e6648d8da2a72f07a420d8b111b454e5610d8b2aa7270cac13e53918b021d929c7c41b09454e3649c88c8a7172e744304ffd802e006c4c441e383c63ff29c4c415165d4e1e48188c8a70b100c5c953838b024c5a9c0c40306dd4dfe00d80170032274a9becbf526f722ec028537988060dd29bbc28505060b4419e53759576326455a4d75876e35d29b9d21b0c494dc62918644a6df1f4c1968818996f1f1c65b536d81ee0dba9b5c43917e60dbc07b8bdaa6d31a343395367901e200c16e5365888210fc03d53638cfa19e40b991b18af201ea7f2c41b2362128c5878c47057e49240c98fe499970ed46655361887636ba9afc3a3073a291a9aeca51076a2a92831c68320c54d6e114836ca6b3216c42b93578f3a442a86dc7bb21b53d7622d8f5c854b0a9400c535587fe07340bf535387f20ffc244817ea6a310c4217807aa69f10f49a6c43b00f54d2e4459252a6930db46918372a68f490c1b952a3858a4a8a6d4c2c11b514d161cc834b0472321a9a1c29d07f14d063e887d3002d4cfe0778c82a4e31cc4537406b80d649c292dc06b24b5498e0359262a4cf01ac933525380d6494a008c06b00214476035911ca21701ac8854e3b80d638ea247c06b091d236603588d89a5301ac6944f0980d63c22758c06b1d613b3e0358ece9d5f01ac757401980d6006200bc06b002d006e035801a9bdb01ac6f64e4580d639126d5c06b1b552f6e0358bda973b01ac5ce4c3d80d630f25afc06b16bd0156035805480af01ac02b407b80d601ea59bc06b166d2c6e0358b1a967301ac59c533d858a462a99dc5f90bf62d5299cc35f06c61bf40ca859b11914cde38b82230df60b141af53358f261da2999c2d704654cc616c8372a04f01ac00d90269b6b01ac36786d11b694cbe0e08b31068a32a2996caef08ce2a9a7aec39d1eb949960359264a65703dc994c3bb06dd23e62fa86150dd6408c0c7812b03d6039446f88f8a64f1ba483690a2a64b116c7ae532380d62c6c3b3532180d601ec2ba8678a05b01ac00d902c91a30754468531f8a26176c29e531da48a232298dc6cf1bc62bd298cc06b002e006c8d153178ed61d9418182aaa10b0c64842531580d6006400b801b12d14c4e4408764a61f116c97bc39d1aad4b8618082aaa4a301ac9288856a57301ac44b8f08a237090488d5183878e226c8c152ad8b9213942c1529f804215f4156528382da19f292acd5f0d0617dc3da9254a017072c805525f83aa48da6d0c72f1b4148de0e6867ca46305cc1ff522b87ba19ba913c7bf14fd48963a08e6ca43309041238224a417107418c84a0a407317c4648bf51206275c8b54f5d88160d245de92c3211a3b641f483e70b3a06343b98c5f002608047ae51e980a619728c7c6730cda06e48c751e781e603428dcc2370e1145fe2428483207945de7ab881ca2bf0f2c3f451518b864102890c47106920e3288bc11b012943fe7ca8a72a1f71f6c3e98a8721e314c454050ef85920ce2062c0c502c943b63b78e76a1c70b5c1fc4205840a0a5286fcc5f12120a4a850c5150e321c1a83fc34914e5418e35386e898830e446205059952a365c52e50518442297280fc4e50a59402e067817c9feb29d45218a73111f0e6c4474ff18e56358e27a8d629fdb01ac00b90e29fb748dc5404fcd823a040c0ac4b278bf2086c5934fc18cf23ebe2e1859f0be13dc622886789eb707cc0fa81a300a605527a3c341168d3cbe03580190036005c4e34f278a5a3c062ae855f0b4a141a766c2111aa13ab602982869cdb014c1424e47860e287e0358a1e9c431de43c18acf0f9e2b42702cde9109137ae38d8e6c9b2f1e0c73a4d3584a634d2622c3af188902161a980849aa3)) (q (ReplayFast.packedGroup 6 0x2bba968d033095e09bc95d8b4926c60a84a63876725a22622a63c4af20664d8c15088810ecd531681984af08a2530e3b583f70cfd52e672f8016a89727444e3898b13a540cea5e826f095e512c92f94bf2972005c89885d328e250fc81954b98d4a09bc257944b24be530c22c94c509fa52e2a62d07b0cfe05f403a9316a98709bc257944b24be220ca5f54c18036005c38986fd0df21e0c011881b0e820c344b78221207a305407e897d00f60ec48688a32a06740cc3b254bf8cf219f483d9471287d52f6a2884ae9ab32a6c6ac8a86a8d72bcca358af0a8971144a2594bd1cf2320433c4e7988a239e2a5ec3090ec952ee6178988a97321ac4c454b7802e172c94054b5a7ee2bd2a59cb49285219e29cdca9715ca4e6c57854b195ce363453754af909a1a5c5618dff158952b6a168822a4d749ac52e544f95360d24a2754ab952e2bcc69a8a6c9fff3ffc54354a995ea2e64576539b95d64e6c54154a78f6a2a52919d23314c952969b28372a9472a5c541834307d1528655e8cfd15ad2e3e5c78994a93f2b0c55f8aaf0a662b12a4ed42d151e526e6788a44a9332a8454e8533154d34061a18d00a8e72b2c54d8ad71dfe2a1a5d9cbb3134151965c08aa4a8bf1a94a3944af895e09bc9d9817b285219e41f9885f08b213a4a2f9464a23f090488f5497913e206c3a2547389d2509aa14cdad09c60262257d42924be51cc42f93b310ae51c425786210a9a41ec33c887d091941468288a72a92b2a1456a8b6114ad52161cb8a86a8e75214a14845909d25194a395493a0f619e2a48c62128e24ecaa47c40328d952363df8ae6a90b220ca42548b877e0dbaa44c5490b4a17baa42d42928e74ecc0e694710cf21684271943f0a0550a6a398451285219fc1f9885ea8f7005c011542984de51eca42845108b213a43899428a90f3214011548588a2512c2748713162e006c00b8f2f29073a544c3548184822cb2a3dd47308a21164243867f0cf20fcc42f947aa8ff4374435803b15962ba455686fd1a8e48ec10d8c5f1f0e2cac05b8616a8fb2bec1c88aa8a8f713a4a32c6a528c951d65498a97190a2a5273cc67f0036005c73c8506a8e751cca3a8857095e217aa3cc899103551d6228867928e651d424654778342402aa3ac87d10ad51ce22886790d4a116427487131106509aa38c0cd28554fd69fa8af0a8df033c51b942b02b151b6748884aa8d714c457554698a92169428454678b4a206a229c07700f2114aa30c22b05b94fbe39e881b0b4a140a137d3ef04de497c00c945d09d25182a32c713284d4fbe137925f27de0062a31caeb15722b942998ad2a8372aec5738ad5181e2bb29f7d4510136506c00e93ef0a9a1884a1593b2a7df09bc6d6802127de140aa2cce9128b1518610887130df9517e4418678a8bb0c14a2dc2a3041d513624384890031506ea26826f09d2114433c81d50032288ca0d545995ce1dc4576545795e651565748c8515dd506e15187132835514e43588690f6a501aa28c30906021d9aa27ca7115e62a1c1d68b4314e15136010850708a24fbe03b93eea843508457953efa7de512e0ea81cd0cf54fbe00e93eea88f511ca24cf951531511e7ca94459536510e2988a94a857067c0be426f813a09bc04f942b092550eea1d8a80a88308a4107543d95ae2f9c55e542ba85609bc04e801d0d9e19e4898857102fa067ca1e943f8a9a1882601c343180550f60108502a87729ec53f853314ed50e63b987f4a86f05540ab81a3020550d654a8aa715023fa45295433958a17d45684bbf958a2a045df8a52a8632a2c547942d189550be5ce885ea85b2a3c2fa8a8ca85709bc04e8451003a0084283807727df05f433f426fa2620fcc42f826f00421164274871327de1cf428185a124d22c5ca14c6790d4a509e435941ea83b1454661540b8dfa3a5453f822114d14fbe9f7913107e6217ca0e85cb24d21c4c274826f2816507ca12c6a51a11508e25984b110355076137913107ee008438986790ae2140c3a084e9283950865c08ae4a83f3a8457a541d813e093ca0dc20f2833084437e540f8f7e2b92a05d13102e602740108b170ae2140c2a685510e8220a403d848103e618846918d19030e08ac93353ef84de00849f7873d0a09501657a93ed15954fbe22893ee9a37346c54347dd8fba2bd29f7c6790d921b3c4154d1b9a3629c29ecc339113e206a3eecaf314e23a7c8a48a8684df09bc3ee913107e6217c0b983f727b2007422c84e928161a9436485cb24d24fbc2a685510e861404310807b280a08aca079412a7df1c4c9f79400a82f0f049ad54019576500457653efa7de5042a0ac3c106d950465778ae315a24c6c661540b84de1f7489883f310be05cc1fb93d90042007422c84e90cf215c42bf850300f6209c2a685510e861884a02822b2826502ca07d411281d504e5378d8f150950465e59408a81f2bbc57187bf10dd502ea03940b281b2bd43588ad4a81714c4a04ca711b2e2a1aa03caef0d622b42a02c09f013a0b7419f84b1096a39c468c80fea8071454567540195aa14cc57353ffa63618c29fecaef109e2b8a98dc515156d1f7613793d9004213a428384510a0a01e42d285410e864c6c3ee509d95da4274573531b8d921a9422c867f07ee4fec11a8bf327fa2bb4537824126354ff643593f6a7f7027c9fcc24f041d) (q (ReplayFast.packedGroup 6 0x184a442c8851cf254e404e8e4b1b5a15e442f8b9d10ae228c44295391c96114483d854d0c42215c04e8dad0af21b444399530aaab2b4caaa8ac6aae72b5c5658cfb14b154e6ab988851cf21d14a9c850110ae52fca1788751145032e0658042aaef116c54f52a983d24aa2abac3d313f555ce44295190d4a39e4274954728ae55bea828866aaab33ec52a554790ea215aa9ec3b906e143eea9e8ac89d931d94181876a910b3b24aaa95471cf22214764955521f63a2c72486dea1f739e444287451d925554a35889d21f554de3da92eb9d1e2a5287dc54d2a6e140413784e90e26188436491a725d643ea8d3c017234d4bae352829b0ece1eac43394f8a34f3cbc00c91a71ff943ee03d80f901fa069c07981a301a64bac83f90faa5d7006497550fb812e553c17e8eb5099a08449af836321f62a12aaace7909d21c4caaa8e79110a1d142a685410a9253bc76486d12a6e140427486212ade01ec27495592ad555c61cb8360aad7005cab5556f81e655ac3ed956daa9e025aab5cf2f003255a601195678f063242a9bc50708a201dc03c9536aacb2bb456a8bcd15e9558e113820eaac3484c0aa83c503e5557e33c857f0c4252fca98955d81361f8aaadca951a762a02aacc7db2aaf0a6c3b3555595e234fc57555538f0645a2764c8850cfa19e47648e790e8a15347b885010e261884a5f95310fbe03343d58763012a554611391b9041d552e7dc807aaa8b516437c5533a8b2364a442ce79110a54cca8b53e5845a0db29ebc531154d09e61b7827906e52216274871327ca4f5c34b8884aa7b14c456255338a9a1d12a8bd52b2a2d538e2e68dac9d931d1c73ccec92a963b243a5854d1cf24bec61e885f0ff6551428086212216069c22682cd2645513e7ca944f21df119c5444e79a9c643bc76484e91cf2392c2bc845120f653d42a6953d0ffe1d8ca99862101fa03d49b2807b28c20252a9ecec91cf2392c83d854d0af253d422890ef09d21884a9980fd01ea54f273ccec92a9639e2821c41107d939e68778ec920861eac3e987d11ffa39e470694bea0873b243a5854d21de551428087670c4254ec2bf954f2a7e0a6c00b8ffd262a25bc4dd8f95182a3afc821554f854a1d9aaa6c1d301a1538e76494e32a9753d43a0807700f21684a9b9492aa5f392c2bc809b2a9219f40e980d12a5e4f62aa4c16d02ee54f6a97807aa9c743bc3a585410a9a54f472584510c42538caa3c6cd1055538e33e819f2016538aaa2c4510ec9550e5568cc1154154ce7ca9532aa7b3b243a5854d21de54e4310953b0afe1404a5f86a52a7a1f4c7fe93151e9a28caa9ec7672a7a0a94a9f829b2a83543c797553f80f60aac0798096aa7b03f407a807b1f7226244e78f4d12d154ee33c95290cfd54e6283845100ee01e433c95378cfe3a6400e9316aa6b116c554550f802e40b498a9027207a531c7d050ef9d921f3c1378b192a1e15248778893110e434440d86d1065e1d9c00c82aaaa672974828902aa1df543c3a085490a9a3b243e787650ece15e422886212a6221d440d82f721dd54c633e94bf0fbe0334a97cfb9012954b6a388372aa4f2b546258abaaa2b091ca48cb2b211d41fe1a0907e9d93549ca8c8ec90a9a54ac283807908a219fc03b8e99003a0abca48874104de093441581cf0d92544c42b87fb2a2954ae9d986212a53073ca384ec9aa4e5464352949120f619fc42f8c3d02b6100c7518a9b155a0d24764550d8d4a5432a93d5192922549aa8fc7bf2a3d549e35284e92a1b1c4ca0f94272a1a54962388a98aa1b11c4a8641c582b227fc0e28154aa472a642308aaaaa431efc6ae551f95261184552551d84422a12a48ccc92a1e15342a4874109d21c4ca4888932a3252f43eb951b865e206aa5ec6cf0da252f2a89c01702f9524638995190da25244a6284e92a255466a8b8f70a98b2a645788a6f15560e8422d94c4aa2f19e4a5f809d1b595456407830aaa273a546e395118db62b0aa87d07b0a061d2c03b85a50cfe2c5c8c3867902fa005c3eb832d2a1721d440d4ff5aa223fd41a0950f298e542c765550f952e2a2ca878a8eaa232aec5788ad52a1f14546e4550d9d2a2a4aa85d4c7193154264268d9b1b8d541e43495058f6a1efc57155038e7a140aa80c30105f60b725dfcbbf15a153fe6428ac2a9fb4f9467593e0a9f7121c367801aa9f32bbc69f8af4a9ef21249e954f58e82140aa79c6b1159d53c69ed8a68946f28dc32254ef8d9e1f645f454ed85421f3c3b354eba8a20a843b3876b0afe1f8aa74cceb13a1539e3d68ceca9cb330454754e38c8a20aaa70ca971a762a0aa6fc017207a4c547978fb713a153761d08b42a9b73e5454d4dcb95622b3c6e58ad0a9b32ef455054d79a762a0462c8a7ea9ab0eec1b654d3959233ac56a52d1813a4b42a68cc591525533e547810f148953369b2836ca997083c04b54c9951a2b2c0428a78a89f3e54a278bcf151d531e208840b14e9531654c904714dd530ea288492a9834d941b754bd9e5e520e00d8019002e520a442d459110952ee5728e9515e14b4604f8492a0675164424488590924272257d26506e509be44294c524be40cc96894bd296e12bc1378459298213f4a5d54c1a0f6530a442d4c524be4b44a5e84af04de13a443e88850d9e1d94a44857920f6153442b8f2f08b253043105409a812) (ReplayFast.packedGroup 6 0x2214ad2817302f2521c00e827b04de13a438987450a9a154441496130d4a1b3c00c82a307f2100ca99843b230201ec0f9850102064f0c9e881512aaa2efca7f8bfd190a2942b09c4e92c6a0a741fc8403087658bca3693d2a90f2214a5986a51b624a044c39613110a52cc6d89281290e025c2748713199252f2a43d4b31b624a04a4354b58d4a1b24aeb94b4a30f22148c396370d9e21d4a44945aac6f19e4b1a8dad053a4feab1ac6790cfa1684b19c17300f558c62338aa4ac5f2b945758dff15e158b6b10807aac572214b109362ac53305c5195615a50258543b25627960e438630090e0ac4b1bf437c877927dd588e5728a7f14d20884900548789d2521ab10c43b10bd587e14e820eac3b2f34571551d84d60c2a9f7d51d14dd3dc6af68ac49c2b01ec21793428c830aa4200427b84f620d47b8862101ea221413d8bf304de1904a498825104e3a1c13d84e9110a3dc45f98c1504de188432094930d4a41ec41292692c3203f475b850300f2392c36f809f0ba61cfc417883727de385419c56198e2654f6ab7941e8c8303d407e88250a021cf4932807b268657ba13dc88517e63dc427486410a9a186c83d8503292619fc94085a504f5525e2168d9c84f71a94389874b2c3250643a586a50e260dc4a9e808f04f6197c36594971a2e507ab0cd2690dfa08441b9808f07ea197c3b488292c2b1eac4338988ac171de455246419ee2188407a80fd110a2fcc13784e90e265864b0580790b42392c33c86a52c2a025c4e380991d2a261cb038e871ffa19044335615910a3dc438984e904de2fcc60a862101fa03d4b0585a10cf21a9433f8e010a02015c3a58e4b0b4a5864114961524d22c5c36485d3283e5874602836d04f6525ab0ec713283a100c216884b0ef2586e60b8aa4ac17499403d83f9053a0a84b05561989d21d14280960d24ca4d0c03d5487930e521c4dd5617821e3762b0ac22900320a8c125832d07f20da413e561399aa2622b07c6390cf1512e1b9814b06d9507657a8ad515ce507455d4f71910a11449408bf309d21c4c2828f710e7a583caf788292895584634b8ac29ee32214a34850508a21c4cb0887412c263dc2ac3ccd52a213dc65f984e92502141c2c4958700f201dca0c92c117e649a4b0a889f28b6027c9ec85d31ee1516e00c945b1d6a0be440d5615813a026c3f293d8ac272214228871309d22fcc94085070b121414b0887412b0e51a458b91870cf21bf410880190fae516c17c950aab0f27444b78097006e25644e38099012a1a5cac386fd0bf217ec6838619032a2132b08c88517e6114494084e90e265834b07d2692a8958364dd809701320254ab5560b930e3a544e356099cc22ccaa2dd45b00315086554846728414b0621690f32581581e3e793c6a9631d9476487e2910b2214b0194b0aabf363c52e54b1910a52c4b03955e9d13027c74456078e7a581aaafc8852962557cb03d07b2c0d5046a0f94010a625042b03c8352c0b54ec31055ef812e026404a91a6aabf22143a195ef2abe511aaf8c7b524ed557e2a694b10c4257e4a588501110a153431080fd00f603d4af7955f104e3a1c7458fb8a96357bc44285050e7a1d0ca2388850a0a1d0c39e85072bde1c4c27484512be20ef4a7c94b12a760dbaa58c4032be6516442594b0abe3114ca0c95f0ac0720bc42b5601aa0a2c4aa50d4a1159557fe7c68a80a9cb5414a7255fd96b6296aafdc10f026557e6a9d93b31b5a57de04e9470abeb2a944ef8a68abe73b240198d309fd72a6c7f58a70abe354ec1b955ef904a221282cd05914e555feabf8ad4abdb1a5c57655eb86e60db41e18100abd31ee45fa55e793be298a804d009249d579654c8af515aa3c8c55555e3909a5646a63959114e5563604a958cabc31a9467240ad95962b5c7ee80ad19d5577642b95dd10bd35ce1448d730ecd577e7e38866abbb2e7445155db9b1a29b2aecca8b08c22a72aebc8670f7e57565738acf13162b0aa88d51115cd574e352951f90ce547c43555d1962643bc43455cfa6ca2e9aadcce8f2b722a4aae6c0d306e5572e5448b0f14e55726805867cab8f034c09855c58d4a3a8aae1ca93010a29fa067c0cf00853e8e7d18a9aab832a6434b8a8cab7b074cade55bfa7e62bcaadec1cb0cf53f767ee8acaab7754dc43355b999ca2a52adbc20f0129550e0b8867ca9cb550c6ae94e4806715fc01955b586920e847a555b3854a532a018c57f006156c63588a8eab5f2aac7a68af4ab5b2a1c1d48aacab570ea47f255a985a61152a3bc67d28ee1912ad3ce8b0cf1532e3b38e4729961f8aa01cab51eb2500c29c55a58cfa19fc3678dacab470fb41f395a1836e059aacfc0b70a26143c5aa559d8fee0afc3f9559b87da0fa41758294ab3305b403d5597951e55fc69d559595da2b546b28abaa30f1b4404e91870cfa16846d687cf2a91564e00b81712ab201eaac8c41b1511563e3e78886ab1b409c00c93151e5e28cc011892912b23d725cdcb9b1339234e0d088d2ab17447c52e5589951e2a8422d9232ab0f006479793ed13a1561655f8c4b155d48160d392049a6f34dc531558381e25292ac0c07502e2025c155557f8d2e2afa69ccd390cf155f626484cd078a3802abdcdad29c61b3c4435579952e29b44ef8aa8aa731bf437c8787270f4e1c112553188b62a9a73cc617032e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19fc0b985051c9609bc86286cf00364d2c3a2874709f601ec21d832510c221e4a08547f8ee21ebc942534d94f20884531518190be13fc9a650c58206138c2828bf304f61a9426984e90e2646042c484fb09fe540c2018433218a2b9466a8af2a18b1a9457d947f147a27245028ae915962a1c55686fd2476351c10d8341119243141b0547f95f6335453f89b9154a119ca3f870aaa07217c28251818206138c33f81732c5a141608184e304f61c4ca99810309c619fc0b9827b0a0a1b2c72586cf003652248c054cb821e32228c0c6a509d21c4ca65918109f653d456a8ac90bea549aa7ace9528bd46063eb918100f5532e3eb84fd09fe1d2c03d83252a1552d6435961b19ca4cb2a33cac51ee233ac56845058a0a040c271900984f61a9427496188a0b040c271827b1c9619fc8048504a8b7119c55453fb99f6291a804c17320124fec216889ea7f71c4c274941f110a4d4427d84ff28b61d2a442c6a511090936126830aa01309bc27487132012507c1fc93fb09f613fc3a5889f0d4a130c60281d919aa2b9c34b86eaa7f71a94274807b05320b2c00d86c9113e4fec27e95d6a7f7573c3a55009901e1fec13784e90e264fec3a090090036504403d84ff283e516ea2d889ea8bf2ad45618cfd159d516e35284c32b0e219c91386fd0df20d74a46941d908e1862a08c2992a3a0b72804c6a509d21c4c364941f28be5074804962f10ce1bf410d9226a7f71a9401084e90e9608c43ee84fb09fa01ec9b3829900361b24aeb52b7873a0e8452f4d1d80360ce49a145058206138c33f8e4b04f605cc13792b70a0a13ec03d926507f20a64164934300351416352826f09d21c4c3a5941100360cb428283f924ca507c2d28d1ca56f040c271827b09d21c4c95b810309c619fc725827b02e61a9427487130e96507ca08801b29124feaa08c4e9296a4d0c27f833300f54fee1968d1ca68717142e9881aa56f1d04a7f4885a83e152643387bf2c35141614c830328ce01ea13dce4b00663b2400d4103820622142a4850504f619e433e94b32c6a36b41fa82d7013e524c3a193f884f7040cb01827a96eb5414606427b820620942a486a509d21c4c13d953c966b33ec528427b8a92221413d81030a0a2cd46d8867f07ea05cc725873f2a0601e42d28457046a4fec44d945a966b20946d88b3516e914162a48103110a09ec137885f0a0a52cc9a196348a0b20946d88e4b09d21c4c2828b7507f20a8c00c86c928221d0ca05909c96eb36c494084e90e26261c4e380230ee61be2282cdb11c961a9427487130e7a1cfc2828b3507f20a8c00c86c9106a18840698b75150e29dc53d922718192dd6a0f8b7519aa29a259ac73f25021c4c4c389891b1a25ba2a4c103110a152459a8b490cf219f49b1817907ea0b5c41285a12a0615fcad985a12a0615fc04b92b6966b040cb018549110a509c137888504f6168433b845120f64d442a68b34a90f069c8894b35a226069c3104549910a09bc2a485519b5e4d8a2a4c103104a15241378885290e57ca2a4c26f110a386408188850e7a41ec940873f12de13a413d8d8f1305040e081888504de2cd42a4855109d2509c2d0934f2a5e546c75a960c8aa31524137888502062cd4a9784e90066154494094b10eca21e4430960c8aa309bc442948716691526442810329961524a7a85a1284d1526a65826f110a040c59a952f04f61d2c2a48550aa5f49a433b86408aa313a4a1385a1269e54bc75a8550aa5f509c33b840105420a9c3b1807b0862069c2a8952f296d532e081888504de386459a8103110a09bca6587cf290e1d92a8dd4270cee1904352840105420a9c03d81a72a365534a5b551b80462f2c4c454cb8d4a5854a43c67707f5509e33f83f50ed53ad6368817b167652da59ac103110a09bc27486790cfa4d8cb1585a10afe0a8475a94f507f20a840bc8b4905ae532c0bc8b352ad6409a75ac27b020622149b182a10cfa05e433c857f04de13a41fc8b4905ae15447678eb5003115464c18d8f12dd040e2a887e70206521c442826f09d21c4ca8d86a51b6219fc7259427108a55543a094f50b12217c61e911d07ea1fec407963b003216b4364963910d6437437e86f90586219c4e6c2f30f7e27d4552879108d62732b1ec1e71b4558ee125830aac732af44e48a3d0d4a1b7c56b943d0b5a58de6ec9613a0de2d5aaaad51b020609ec38986a509d2346c43392270dfa08843df8a68a84f2214a8d8db11c961a942a88103290e07e413784e90e2655543a0963707f20a8c00c86c9283e509ca0e96132013437443386f90dfa3a54179878f108e00ac4fa8acf20122ad2b1bc5512aaa53d403c8741020609ec442951b1b6219fc0b98e4b0d4a521c0fc826f09d21c4c20183f508ae0cdca0f962f0d9200641258d17061558bea0e9613909643743bc878f13ea26e45678ab51bb241bc625908f01862caaaaac27b0e2613a4a7f551b8aa22214a43827b04de13a438994932c6a1d0414e83f9087653fea0593ef0df9461e5418ae515e22d8c55445518e26221408193e92a65040ea43888504de56940bc81030aa21d0483d8b1700321f5c151824b065a0c2a2a8c103110a521c13d826f0e261d2c2a48551199256940b984e9297a1f5c15183f9177e115c8c0c3292a152efe3eb88932a351546442826f2c6a0a7487191868207) (ReplayFast.packedGroup 6 0x1adc35a86b12dbe21a43e588d512725b8c7fd96e9a546276ab6fc3b30d6e1ad4432846921065b9c46a89db043e0afc16288bf04ce278c02750cf95ce29a438990cf07421a943588acf14d25b7c53487130c8e0904386838b0a16041432256df8e265b364328b5aa19f0e845618e6118c626e44fa8a2d0fce5b7cb668bd30d6e5b9c04682170476246c86756e78d6e3feab66cc632d995b96350917110995b7e5618e6118c626e44fa8a2d2d9a2f4cb6f56e3801a08ec28e870cadc313dc3c686f8adbf09049a2838b037a3feab66cac3137227d451688652d995b767cc96db83ce1bc2b6cc5b922f95b5e38987bf29e2219cb6b8c3d18fa297ab6bca0d133229bcb46d29b1d2a366c64c8cc31cc22e041608599033243d2a78c7bf1df14a362de862909ba14727cbc7e70e2653c4422968d145a27d44dc8a7f14d2452411083ad0ede040c37e928d0b362b0c2788cef154a2264b6a8f971c6a2a4ab6ac3ad0f2225b44b988cd01c631c4627836299df08841d686fd09e245242cd91f119de1f24b6b846b2da95b5e1d68bf512da1e440319337068e47cab6ad2a30f2225b44b98bf5119a00bc20c84a299df08841d686fd09e247c484187070e12219c43485bd037e2fdc6778ff300494a36312885f01a64a32b69c0e308320d9ab46d4f1187a5a32b65ccc30b7a213c6a38c9f170206fc17790f5160e038c8ee8ff323295a36389968cad8f18743128655030d5a364278b810f7e219c6618ee30cc65a34b63846714bd5b1e6a382ef0b7a3f9c238914904425b1aa78d4f114de523477c54f18e265b2ca7856d1926613e2b67c7791a8e502c94d8c99243b0d5490e564d8d2e39547e988cd1192244445782972c995b364338707210621a42de81bf1ff553c65348a7f075a45243c789b913ea28b4b1194f108462d6c23c8f838f923e0ab65c7bf10ce5b2635296c4ad8f2fdc37e877b1216250426a91090ad61d72b62d2b516c95b0e2908046ad8345a4a1d56bf8aea025ab5ec3b3076a2902b5dc7bf15255ae6451885aad6f03d431256b599fe1c1ab59ca8d1aba2a7ab58cae31eb21fcab57c3491a0231040da80bf16a95ab65898a94ac072c4cb0156ab8ac61d4ab54cb5b14d131866308866ad4f2fd484b56a58ac654eab51c6551601550eaa1807aad431f7c312569f872e29dab4ec39714f15a6e3b98c6aad3309041d08388ad2f0e7c1c4569581fa18926b9cd7307cd5a4e208834307cd5a462c4807aad1f0e8452e568d9b1a296ab43d2652d0d5a2e2338aaaad134d44b43c67f2d0b1d841ff56838d4a4d8ab40c86b10ce1ed4996567f8f6a31aa58ec42f163942ae57590ab15e559f62d18678acf7132426681ef07a159e607b83d2acef2c3c543545ba8b62bcab3ad67115752c5e2448487002e2c5ab39c17308ad59c634b8aaeacdf52dc5a456418fae0cbc1854b1788b2121c24496408af715ec58b5641a04e40b4b20903cacdb2aec28a8ad4abb72b9438995daa9e721ac5c094f2acd710041858179003159a6a788a7eaccf1d9cb32c2a126c5598e29084e6acc319f433c81730aea01eab2fc6a52add485631292150c395976b2b915b230a3ff29d5c3bb2755596e8c29659802e409a8adc7d322b5595e2bf87d10ec9595631c861caca7108442656518c3a189407d865eac9f1f2c5fa432197ea244c1904215842a59361a2823b040d15ee2bd8098ac9715ec00d564987f60ffc18082acac8f434403d53db94de2bc45558a8507664f6ab22c17b1629590e4c189bb12de59061d093daac7f006c0bc8680ac731e34424562faaaa2b9ab16c22d27cd58ae554841b15055866b0183e92c2b11c47d1560395262a6c63e8a88a1af435c03d55d796b62992a9ed53d159d56ce93295eaa9d30064a74937e91b72bb446d8aaaab0f0904531555594fe311c552554d988e2a82a9ecceb158554ce3e78b04aa5f092cab1551b808e010c3225517a6a20a8470c8231066a4d4416e551194e25204574550d951629844ef8a9caa1755bc577516d899a45b426454ff83c22c1aa33d4d328ce3164aea54a19b3629fa137ccf914ad09ae5de8aac8207040c271826b2c0609bc33c549995322b54a08ccd915914026a4c8aa484df09ac412810309c609bc8044d1d885a0ef4284488585a60fe2284c3f905ee1322137c10309c609bc135873d003e142413588350206138c13d826f2a2d142628480771d3219fa137c26b191a09ac39e826f0a1201e408184e31c96209444288270e7e1b7c04f882f1a392216135873d0206138c13d826f0e7e00842848079045e13a43898e7129fd09be08184e30cfe05cc27f826b104a09ec13784e90e26504444254898d4a1522a08c07b11364d4419a8837099109ae08184e304d619e27faca9715e22b9455488b58ef24b0a282d2092a5909ae08184e3003e1414135867f1c96482442f42afaa3e5282135c10309c61c4c13d826b2a6509d645a8a4a84d7504436794890206138c725801b0d96008413d8505003e19fc74c8075055e06740c292092a76134c13784e90e262efc13584fd0e821bf401582751532280451c8ac914de2b54a69821f042e1a5462f8b2b06a2334a13ace951b8e5442135c7d702b61d2c196830b046e09ac139827506ea4f0c0a78ff4aa07211c3bc8ecaa82313a4081850509c609eca8650c599e22962282c10309c6)) (q (ReplayFast.packedGroup 6 0x296c3e487cb1fca3dcc23597172a473954599519d8c1214bca918f951dc6219c3e487cb172a3f9cb7f96f114ea2aac72a919d21fa5bd2b78c86b08b21d342358b0717ea237c4ab894b2de22a6454293ef229240ac654859b068e5c843c8840300c60c5489189e301cd5bc67b98c632de1548e29796a3172a5bfc5fc886b08b2548cb928f7318c65cd450c96e715115cd67a68a15148a5cce67c88670d3a1a6c3e487cb2e2e5bd2705c74b1f2e0afc70597318f2a15e42f685010b55382e7cb82bf0d4a382c3cb867d0fbe5bcc3124e0b82061d2c15f8e0b0d623d9c5324f8386fa208a7a7cf732e2e3984b864e0b82061d2c7cb82bf0e26382c7a796cd1f055c4e1a88cfe9f075bfc5ca88692e263e54a248fe714e6318c72a86b71f055c4e43487ab2e613d3e9a88b9f0f563d3c4344e0b8e265c24b7f8b950e9614bc3f38e0b155628646318f732e25382e0818f97057e1c4c705846707665bfc5ca88690f565c04b988f9528923f9453957318d4a50aab80c0a70152129aa15c67d25765adc312954928553d3e22c97209c17119c081874b1f2e0afc43487ab173f1a945a493631ece1ac4b8042bf857e3e5c3a58b9f1c1533be9a78f4e973f1e4c081972f0a5e1f9c3898cef173e298ab96c01720592e7e50689d51332219c5fc87cb2e4e1a5434c971b2dea3e541588a5d173e01ea677c79302061c4c6774ca9a2920ecc1af8ca9205610642cd8f7cae3b16c43834cefae5e33bcb8e8f4d151a21ac22c93ce99df5cbc2978cef1e2a219c3e596ff2e5933be5ca96ff1e2a33bab97c7932e555cb65fc8b950f261f9cb9386950d325c6cb7a89db043e0b1481586112e5a4e2e44c938aae5b3b8c1b38a74ae4f1bac374802f17ea252c2f384f70b2e1be2677c86b08b21e4c422874d0fce3d3467797272e5715e42f685aaae4f5c6c53993cfae424d849e74e0b857e1d2c29787e70e26382c4cc89d5141a298c5378dd31ee632ec7308bf90f1e5bd2705c2bf1e2a0afc3a5852f0fce1c4c70589e9159226b47b98dd318c65c245fc96f4adfb2fe479a886aadcf425479a55179296179a705d6e7057e3e5c3a5852f0e26219c3d587c910d622acb9395171cae21ac22c852f0e265bf456a86c90d9a3cbcb95944926a2382aa8bc2bf10ce1eac7cb8e570e261d2c29782bf2dce5c9c43387c910d622ac22c8f972dfa5cac54294491cea1dbca8b9362ae571164b819524adfb5bfc5ca96fcae533cd4849c6a121255c9e5ca96ff10ce1f2443588ab15565bf67b996fd2dd55b9e15f8f970e9614bc3f38713172a5bfcb848f152dce2b24b8b8f7317f221ac2358b0717ea252cb7856e7892a227c3f388672dce1eac03c87950af217b49ecd3d910365c7e17b8768ac8f3914b235703a6ca5c0c58a56e7892a5bfc5ca874d10d65c7c63196e6ae4b4994b90c3fb2e070fe40b99702ae3f1254b8496ff172a1d345fc886b219e5b9ea918cef1509433e7b996de857f3e5c3a590cf0d4a1f9c38982bf133227545068a632e4229740428c3d14be5c7c6ae87cb073a5b9cb91cda925461beab73c6b70d6a2c1c46f97112dce3e6403280092e3203947eb57218f264d8c150843b253a595c92e83ff02f240b2b8fc45908c25c7c52e571190d21f2c5838bf51662244c18f9178857f0e8438982bf2e225c7661e8a9eae2328843c988450d4a1d3429787e72e425ba4b8e9710ae4311642308a8d2e3f4d849b1571d80ca162435b8a212dfe2e544348f8314f25c6e885885eae3307a498586f10b263242b88c6b72e125bfc35a8b0712ae24b45ca87911662324437d81e709f21354383870d10ca095425342bf8f260afc05380a9187a488450c42bf8e265c24b7f8b950a5e5c44031806713b6087c15f902b04ce13c435a86b723e62fd42fd88bb009e035c30a86e3104603040984fe19fc221a417282ef04c1453610b86f70c32184c0ca8ca0a19f1d2c29787e70e26433c4cc89d5141a298c53786b50d6e1a5c7b98cbb1cc21e3c5838bf52e1a5c54598894b22995c5e3c78b7aa19f1d2c1d090ceae2b1ad435b869717ea4064426894b03225c3e2f386f0a19f1c4c29787e72e1e28e456490cf13b6087c15f913eae1f5c3c6318f730e265c24b7f8b950a5e5c4e35a86b7160e2fd4598894b0d3a179c42681910de15c46389852f219f5c24b7f8b950d621ad435b96e7219e2352b87c0ab014e288434b86f0ae1b1ad435b8b0716625c2e34e841f10995c2611f87cb0e11548e22c952324ca0fe470c83fb054208bc3ef8372ae0f2b2427b94d32e0b167437c5703854201eab80c2a11f722ca44e952f9883e4be44264f738f1a3dcc64856ff807e00f438656fdadc2318c5ca822125ba1bf45988c5f119213c449b96e31f0e00944574fe794220eb47f356fb8f962d32b7cc5790b555b5e2cd8848a5bb108c96e50cf92725b8a7cbc74b0fce3e5cb6b8a69219e5be461e9359154a200c7a68bf315255be657388670f962fe44dc89f5145a14bc6318dd32dea5bde34d9638adeb01a45988953160e179c01786eeade71c4c2748d1302055bc659885e70d3a079c37656ef966201cc7d98b06addb0b2c05148ab915633cab75ccbb0d2e374c825933d10995b7e96f899ea19f5b5c53489b913ea28b47cb874b0a5e1c4c8678c3d154a1ac456796eb2dbe2b0ab75d3591ece200c08156df8766) (ReplayFast.packedGroup 6 0x2b2454c8ce32e920b0c80783532d430d0c10d897110463e1c2ce896d0f21403e5648abb19c65d2416184f5153228e450089c50e9a1f9c33186b50d6e403c77e8e791ef9403e41085fb228607ec0fe870910ca1f2c1f783e71196062c80752838cfa19e42bc96a0a363576c8dc93830d4a1c4c94197572b8246c4ba0975903561ad484a86970d3627a451089ad14f239845fa90fd18bd5d5e4268849058a5d5a941d1b92bb61a941029283236319f433c817123614a0e389874106a65d7c9c186a50d6a1adc94186972e8227a451089ad2eb23d3c33e8679153e07340e1857926ca3012941c71327064254426884908060b143c697612ec64a0cbacd6572eb20062bb2ce7911995d7e5458a8d2b8239dcbaf884ca70700849c1576384524f9abb0c03712b224a4b04575f8f1a2a2c54689a113ba285427a8f4f0c325d760ca933caeb7273c51997598fa6553a9a0c58109ce33a475751b98d4a576c9a08103040a1d04389867d23724ac40668624a56319f495d833300ea01e40be92b12a9207340e18227053e54843fd844f099e09cc10751b98cf20ccc03c942b045a59443d587630c4a272c16e836900ae46e413e5757909a21243c686b50d6e5d5469d8415142226744ec9608aeab268453989dd142a5d0a9a0c0750562576c35282050e82094c9a089c5140228e455d8ac9281a2a6467186b10d6a1adc33e867902b6402c29386450cc254940948349162644dc1f78f05104607f41cb9142a683081495d80752eaa4ac433e81772682555ca5c575586663ee4a9087ab0806213458995c0a56302549585521844e0a7c16e4971938a280455d8ac9150a13d46718613043617ec2fc88af1f0e1be44b888bb0c321e440709520aea7013429f57518b02279aba7ca8b177a2a72ba6c0cd06e55d2e4b48095013201040228bbd04fa0ee451955db8d4a576c3cb9362ae932aec6288ac8ae8f15e493450458d4a4112aedc2050e261a949b182a12bb61a949b183eb05625cf45a48983006e24a44ac89c72e8b1ad435b8f732e873954b0457418d2e2742b9ec5812cae456cb1f573980ee4f1ab44c1730d015a0e91885790ed548c6918807aabb7089c7dc820f0f564f02a90c04d0b2e14fa8cec2dd253a08441138ce3130941169b183eb886a0ccc150822d05b90afe885885a840b0fac102879310060afc929952087d70afcaed82bf07d608143a58e45208a3a3c54b5045952e29b4822943f1f29411654b8af1146a27f44e08713158e1ad435b96e118c646721f5c2bf2bb60afc102876f14da1d2c3cb8e450f2a4114a1f83eaa08b29b4b4181730e265a1cb448a83208a2bc2a90ca972a425bc661e8aa8aa43548457254aba7e6219a9ecd23b27231ba459885b1236725347cb4205857e081457287bf24ee29b2102c205187a0afc102874b02065cbcb8d8a8314da2aa4a2d91b2840b0afc10295da87d739d45414205857e0814a5593910e960afc1028a6d150608849ec83eb2de14e4615f82052e7229b25f4cecf272226ea1f5d73115e2040c3528f952b7e2a5c5f483eb26a2345c70c974087d70fac54153d9857e08145418af114da28d44fe89c10e9614bc3f38713158e5cf434b96e118c64f62ba0c9d513765cfe0bd8b491776100436682a7002d4f6672a8bf910ce01a459887cb12a62c1c2f3802f0dd94116554904518c62b1c5788a3513fa2704b708bf927b15cf65638af1020629b438986a51f2a56fcb708c630d6a2a5c4ea8be92e7a345c5a489bb24d238642bc9350ae7b2a0c51a89fd13822aa482293d8ae732a0c1108af107d758ac1f553d99fca11a4b6f43eb94162aa2102c2bf020629b43a5820507d62a5c9ec8e8e99bb01a4598895319b9464e3e4919299bb2c1c2f38cdca7b33d9cadf43ebae625c9422c83eb10d52e7e7de84f887d72e7c3d59276840b0afc5788a6d0e961c4c563820507d62a5c9ec8bf918c65b84a27ca3513fa2704b73886aa7b30afc5368af1158e1d2c1028c6307d62a5c38996e1146a27f44e086b50d6e4676b849027960e425459843eb885a409cb928b1507f215e41f58179054e595c00d5027acae345e23e847f2cb12fa63e885eb0a462fa2102ca6d1552081468b8f4d152d345e684972500f215e42f68d17113e4f627cbcb070bce0784376420582065cac10243eba4d205ec4dd420595e22b1c3528f97152e409c350869f081611843a68a3513fa27045e988690f96318c4668b3112222c1c0dc83eb040a0fa2813cbbd152d3e5e9328b49257619e44dd857f0552456c1ff8179204d382e14f946093ab1604b3142bf8e963e5c15f973113aa30f43c9810310be5c6c7b38625034e01ec21d944e93ab1d2c7cb82bf2e621f9c70589d51c8a1d2ca1f8f950ede1c4cb9a96892de64672b9aca7322922972b44c1732d1150feb4a80fd287d3f9e0d1862093ab1c4c3f3874b1f2e0afcb988e0b020646747f38a6f13aa3e5452e96f190d61164b9c49d5941a27544cc852f1ba63dcc7308bf92dea0ac4a24d69500f53f9e38987e70e963e5c15f97311c16040cb9a87e72e6246742978fe710d61164b9c94492e125bfc5ca96f0ae77013c1335739ae625cde9a89720ae6b1c4c081919d0a5e1c4c5ca96ff2e1221ac22c97032a4a3c54b78cc631ee62fe46e996f4a33b14bc8ce899913aa28345378a5f2e662904b518ee310ce))) (q (q (ReplayFast.packedGroup 6 0x21ac7b995db14e62a3c87e8dd903765d528f3d045201e06341028ea310d6116443387ab0e265bcc8f3952517f25bfc5ca8f1510d63dccaed8a7321fa11e4baa51e7a752189407e953b1c8a15e4a1593651d6e30127c2cf8514e54116822818d201e0814389960f2de65824433886b0f56116476789c702f62d24b9f910d07f63a24b37964f03a6479c22b560fa08a25c40c6900f040a1d04389886710d61eac22c944f2cfa593c43387ab10d6116478a8ecf05e62e54b7f8bf92c1e43f4b43564f8e820cdcb27861d0cbe0f149a884c7028e1892b43d08f17ea11ac0dd8dd91541583e22c960f14f605ec9408dd9221a15e408291e700f559f643584592e7e219c3d58f151d9e0bcc3898b952dfe2fe4b0790fd2c89593e3ca85790cfe16ac3b483f5101a55f2b22d08f08f22fd2b07c9832c13160488c9340a9c302ac0528a250a2a14f2a27c10320f644647224971a01e08143a08abb12e21d045458a1d13ca26a46568bf910d64254b73869b209525c610287411576063480787e712e229dc7b990fd1caa26a450e89e517f2219c3e596f492e31d041f589710f2a15e408196512c1e18724b8d725246201ec1fb96952d0e040a0c6c74d201e08143a087130cc606344e089fd146a2ae45788ac717f225c454184f516e65b8487e92dd0436317c464893f1f0e15bc4118347115e409e28784de92e32bc45638971158e2a5c3898bf92dc232b4a27497195e21c4c3a08ab917f213d45b996e10df20b0c3b78a3513fa2704433886b0f561f2c22c96df17d25914554418da01e08143a082530fce1c4ca7089710e9a06344e28a0115762b24ba48a99150a338c16196a0831b1d348138bf92c1227a451089ad151a29e41a184111ee634ec656886b209e3cd44858197031a0d9410d959aac132fe427a8ce300563dcc62890dd2dfe21ac3c795232e5229ca813c9a913ca28745458aaf14ee3dcc65692dd2df925c63a6874104a61f9c3899027138a280451c8abb15925d2454284f519c6088c10d89710b3a1e444b689731f0e5d92813c7410fce1c4c7b98b951cc25bfc5fc886b1e2a409cb0484c314f22a7c6e990fd133d58264358bf91ee613d46718c510586433ca9196eaa04f409c5575523a5ba086c62f8f8710460d6430b54e18e9a403c10287410fce4114a708a0114722aec564974915322fe467182c310d6413c4ab8f7b0f2153868228353201e1c4ca708bf91ee62e5473096ff10d63c54a918a8d2bb732b4b73552390d63dcc628878f219e5baaa70d04506a6403c10287410e262a2c5578a1d13ca26a4b3a8bbd2dc25baa822c20507d6403c433886b0f561164b9c9724a04f59d4b93500fa01e2bc48139044a83b45a454b5045ac122b92813d00f15e21a9410290451506409c54b941d0cfa4aec33c857900f605b40b889bb2eb251263b79168a83b0ac454b8a3513fa2704a70869b2839409e5418af1146a27f44e086a526c61e5c199973d204e10bc554945b28fa3f92822d0450d4a08143a095230cf2524c2bc9448aa47403c10286a52a462a5c57882b12dee28d44fe89c12839548e1f59362a08b403c8228a97158e2bc41028741157228d44fe89c10e265b8473b878f283941168078ac715e208143a08ab9146a27f44e08713208a2a0cb70869721fa2c9e27a8b26a1db186430980e3194141168078ac7040a1d0455c90ed208a08121f5c79707d5507635a86b7212a5b9c62f964f10d1409e150929d2a4226ea807d00f040a1d043898663204e28e45738abb291a4ad64278cc317020bbc2de8bf70a1e242c4a08c6d08e244243be82b50df5409ea0e900f204e08128f6c43527c9409e3528713204e47b4b3e87a6a3db1dbc42586fb058208443f391ed2c12576a8f6c07904a6548c257926701a603ec1dc960923d9409eb7987410e264ad4b048a93195a409ab18c4131095409e3899026a3db4d748f6552385625824813ca2d13ea26e45498f731cc21ad435b9026a56b1a943f39609145a27d44dc8f731cc24ad433e8b490cf259840b98179130e01ec2b88019065a092cb188a7f21fa548ab18c2530452189406980fb00ae09f41c783b9154a5c5c8f652b5ac121f9c19992b52bb5582635287bf2d89576e1588a2d13ea26e4ba28a7eaa471ad435b9522a56b01e415886a504a610d411684af24ce0b74ae780d301f60e3c14491ed0ef24ad43ad51ed945a27d44dc9631154a29447b98bd32e2206f48f6541da01e08143a08713283a576c4e28a0114722b9c55d8ac915325d244278cc31702338c27a8c9f0efa5d5aaedd68d2bb65a34b7083532ebe1ad435b9095197a32ec5fd8a2d13ea1e3cb04541da01e08143a08713283a27145008a3915ce2aec5649749109e330c5c08ce309ea327c3be9760a83b5a34a0e95db8d2e576aa0ed68d2dc20f541a98cbd0d2e32ec5fd8a2d13ea2ad44268f4f09ea5d74a0e5767acc2261ababc2ef03f616f487a9757209d5a365618a21135a5a32bb0c2ef03f643d45fb97579fe639e2aedcd9b109a2ad45618a7f16e613d41ae8618a36302642c2500fa36239143b795db0d4a08143a082530e26403c33e8679033e46e683d8624a01f06148079749109245a4ae0500fa48e403cbaf884b1092104c35a86b70d2e1a6c4f48a212c1146c68dc81032bb61d3435282050e82094c3f38713250646c44e28a011576) (ReplayFast.packedGroup 6 0x158c8134c71950e28144e48a711a360884278861118e20d8c1a388aea8f32ba43898c9f150e351c50289c9147a1f9ca3c552397e6200c92954799fa64ed455e874114e2346c11093b909e24f64b698f9798be2cc48f98935165625347cb86b32dc54f663e087070b7a4f629e0c29d04564d9a810c12f15e62bd4810840319322ba4a3c84532a46113c425876f257619e4081942b0c4a5adc3d5876306d626249e0820ea8f32bd42018c9915d251e416d9362a8f32bd42018c992cba2ba2810c12f15ea2ab457989c9147a51e454d840b258632643b78e9f0f1a1e3ca9186090cfa056c84a8c5f11922cc448488e1122a518454395ad1f420d0c1b093972042566aa30c6790af219f495d810328561ffc3b186252d6e1f7ca308988aa4704bc57a8aad15364b0c3c7878d08162bcc50289c9147a198c56592df18be23245eb89032d421d2c55e825309ea338cb93952304495c9e004834f03fa5bc61f383ed08be059ab50caad0e82277c5385479825e53cc097947915ea3a7c4258199155a107457483d5139228f438986790ac62d943ad86fb0d361f0cb01c1fd21bd555e14987550eb61f042b554f396924aec4c482a91c320ffc0e681731c8a5d62a3ccaf51d3e21229d8d7591ffa2624153929ca71705cc33f85cb256b345c1fd510986020fea844c85b201f4bec42b8bdb1b5606849d849e5a6a211f426647fd803a0402102c3b9045a09f20c6d2531006040cb2a412f831a04bc10287fc939b242488447fd95ca2e0461e945a840b04bc0c682050ffa1a944e68c3d2a3d273635288450e821f9c38989e5187a494c401810317e6217c3128403269e034c2c4900f1e2a33545ca96ff154a29fc1d4906b23ba448c1a3886b10ce2fe42358469139a2c1c8448c9093cb1f9c352900f108a33545ca96ff145a2b0c6718c510ede0b0c5f98f7b13ca29fa651c34304362c9c65188228ffb04bc3fe818d256a1efc61e9602a56b04bc3fe818d152619f4247815b1006217c2018dde8ffb0634102812f16921ff433e8679091e05e440187fb101e217c21d934f07ea0fccb30857119aa261cb1d801893cb1e4459389730d3223323fec18d0e2608143a0812f1692198c3fe867d0cf2123c0b9907b100618743128bf301fe192c77294f310ca538460692b5159d1ff63a082530fce1c4c33187fd13ca1efc95a8a211caf13d486e49e5972a21145168ac319c631441618e570d321a547be47fd9352279455a87bf0cf2158c3a9877d0ff9395e5ca96ff0ffa395c5618a212715395eb7f8b9509ea338c86e86190c260844069882123be395c9c5c7bf2569395e27a861914fe2c9c070916f10bb177c45e97528ffb287455a8aaf1702330c42786b10d6a1adc64f82ef11722fd462f893d0a3a4a342788e78825f0634097885d0ff933be3c981032e36494440696f88ffb1ff454b8f4d2de12176097818d040a395c42e47fd8f26040c677807700f25be43fe93c69caf1e4c0818e5710be215c312880d0ff6069cb7c8fcf00f5395e3a097270e26219c3d58e570f2651e45468f4d27162a7aa3cc7930e9a00c443387cb0f563c545fc886b2dfe21143f395570bde06ac58388df12ae5a84aec833728f15c9e433886b0f5611649e793612e7146769a7886090bb04bc0c682050e261d0442e88670f56467495d87930cfa19e42bc857f2a92555cb88ce8f1519555e2f7886b10ce1f2c3d58bf92dfe2e547478a8b262a3144671832d058651e478a8a8d15123dec91d899e825f04bc0c686a50f264aec33e86790af215fc97d87fb2a925d64b2c89bb02e2555c03d56fd83d203928b7c82322de1bf2097c18d025e0812b73c15b1a015b7e20283a9094104be352812f10bb1e4c081867d0cf2217c95d88570c4a15e43fd87df2a9210eca38412f8e261d043c9810310ba1c4c3a0812ead1b2a3c1a18a7a9dcb1ac4558412f972a1a943c9874d108a1f9c8ce8679025e3b942bc88690e0e1c24a708c0d2e365a1c1778a7b19c62fdc11188df12ae5a3242ec6a50f26217433e86790c3a18942bc864b2e36061a42ec6a5233a5bfc5ca8ee5025e21a43838709037e0bbcb4385bd09ea338c62890dd03f60b0c5838ff31f32184a097c6a50cf215e43c9971b1dca4674b7f8b950e9a21143f388650b821f2c35b885d09ea338c62890dd0586232c45c8b071f32238c4ba812e90bb19f40ad8a8d14f20d0c680885d11322a7ab50cb9519c63144161968d9f3204bab43cb13151904beb7f8b9509ea338c62886130c321e442fd8ff300ca177c985821b0a7e04bc0724ee58d4a4674b7f87930fce287454586b50d6e19e42bc971b14ee0d0c4118ee510ca11cc38388b9127a4a32772c3430cfa056c42e8d011dc959f637e859b0f2146763c9973d26c610ec19982a12a42467494e89d0ac9f180441156458326368a807ccd5156906360c6900f040a1d04389897110ce21ac5fc87bf0f9628b44fa89b9156a5914a27c78f0df6289e160884a92e35234433418da01e08143a0871312e22ae4578818d152e2fe451a89fd138221ac64e95da831b25c40c6900f040a1d04433886b0f56116488c817b16925cfc744966f289e074c513960f8cbe187288ccecf17d226ec72285812231479e6ec8bf920de41165ab870c92e341144b8818d201e08143a091e71e2a21ac38996f32ca254945fc96ff172a)) (q (ReplayFast.packedGroup 6 0x45242cd84f118e21d347a896d508b25ba2638caf314e22a1c8a487131a36166c1d989c9147a2ba4a3c8d4718e223227a8d72f279d382ea9187dd815a1a940978af3140a272451e87130cc62bd43ee8741157a5bcc7058f511596410454d8dd325062a1c208834321fa3264411908f17ae24249588ad7287a37648378601206a2cac1009042a5632a1c33186c90d9a3ff416f9485068610445bb83610436432405e959b2b425a4a941c337077259444e586250d921b3402b80fd1d6e4a0c74f86fb10960844201827d14463012941c62501fa3914941504195e62bd455e8f5115961a9450289c9147a410454392b115ae50f4625906f0c0243f4a8a5341848e2caa958c3d5157a2bd464e86a5139228f433186c90d9a3ff416f847d25623a7c574941f21fa1bec275908f0436242449f9556a56358243e9973f1d9e2622820c3b918124c1cb5b8ec3045241045744f518d2e13d4671884d0c32084420180d306ba4ef45434e0b825e1f743a08abd0e262bd45798c9d2de6094c05686a5139228f45568e0b0c123d4454d8dd308164b0c3b78e9f0f1e232459888e1122a4a0c54395ad06864e5c4118361252f02f40735283aca21894b5b86cd01fa4a0a820d34113113d46389812f015a1a943ee8741157a2bcc57a8aad113e5bcc50289c9147a3d4454395ad083643f48208ad7287a312c83780150c025242820c41b19322ba436486cd1ffa0cb43e982a720421dbc5875021903641043b44f518e261a943a08abd15ea32745568e0b2ca21a9455e8af5193a5954705caf5139228f45658697247613d46238cf9225a2324a02861911c22c9e2fd80e491f3106c83547dd825e2bd40568af30e261d2c538852f0fba2a6c7a88f9511f21824b0c8a59076e5bcc63193d91ece1894b2680fd2e6239149a0936500f63a1c19a8e0a91f32a6c5658697204221323eec74b0a5e04bc5388af5015a1a9457989c9147a1c4c7a888f90c122c9c54387dd04420eb48a497310ede1e343c7935102061bf4b04929715ae3ef4718cd551c614a5e36486cd27612c9e24a83d50d4a272451e871306a610b446896f318c65adc7b386df0b96174c5938e9f1ba6212c424869b23152c9eb048b69131123e61ea80ad0d4a04bc579871315961a5cb798d9b0dd62ba447c8a87075a2c9a47cc42d11a223e40b9817b1c8a4a0e9a09759131123e621688d106a6125435283fb08b211f41d082411ffa0e2c36481af11f22b5a7a8c74b0a5e04bc5388af5015a1a9457989c9147a1f9c3898aad07665bcc6319283163e2964b518655150e106c1108f5106cd2c7e67c81e90d361a7458f86eea5071a944e48a3d15965b8434b923b0dd22c7e598894d0bce16d4b8e40ad815a30f458f4c779132218426881ef17b52c7e0978af518ee2a6c58f96832de6518454391690ede3a7c94192972561518609787132d065bcc58f8c7715ea02b41dc862501fa4c1c5749461087e4a0ab50c43f27c95a0e0978b1f0c1231dc54d8af5015a1c4c3a58a711f2a14bcb798c630c4a03f4b26973126ca5182b26caf5212a272451e8e9f15d2507c42588490d3623244978be309f21d6c26c83db104551867229460ac33195460a53d994e203d43118647069237ac56b4b1f825e31dc54d8af5015a2bcc56586971a76213458f8a86a29b23bc62f4b1f880640843a083b9163d40865658713212a5b844e48a3d0826317c49a8849140a1d2c538852f229a1bf427888ef04760d3c841870d104616fc2fa851c91df3e1c4778b2a98ef04bc056871318ee2a1c81087dd0e8219e42b193d8a9e70ebc52c53d9957a2bd45748d471d3e0f544e48a3d283e13cc37d821b2d8a39543ad90278f86437a810cb4929e64aec9a889891e1b1e54ba34b278e26366cb708a87140a272451e90fd164e2af43a08a711a36088427891f12c9931de1ea812f15ea02b424a89c9147a1c4c1a9842d29e63a7c574884b0df60b04a0f8d9b0b321a748c54b1f957a31dc671485d845e082cb4140ad825e5a848138a9b08062bcc0568a872b5a0d0c7d0836114e2034cb7993370c4a2a6c5568a870e26319c3a08abd140a272451e8acb10ba1a5465140ad825e4084b50902708062ab4579910b0f3a040c056862501f629641da81e91f46128a056d6a12042442c09790270f3a040c42b880d0b56158c2c48cef15d20d4c54d8403155a2bcc3898acb0a2e1d2c55e852709ea338c056821128ee19f4330815b011e034c30b88212c31145e3898acb140a272451e874114e20ecc78693b9163e1a647cc8c5f119223849ec86fd042e3e1c30b882306a2341c07284df03d2145c251845f160d4f66278860b10460d441a78b2aa04f5a84810812f204e4084b50843d08764c840978b4913124d3c3ce8103087219f490a8679091e0fd41f981790e9615c43fd880f2c763ff2813d34f0f3a10f421d932116922624ba38af3087256b48138aac963f1c4c50289c9147a1f9c297874114e20ecc9dc93d922de079c20486f1163e128a8b7cc5f16622fd44a681e12e1d21763898acb15362ab450289c9147a2a1cad694db080a0d0c7e98edf18ce3c843a08c451646086c55e916f10ba43b258fc45f163d5a86810965d90b6200c42f5027950e1c4c5748af31a8e28144e48a3d1596327ca3c869918be23246388741157a13d4671821b1f0e185c06d86791656) (q (ReplayFast.packedGroup 6 0x1ed46fd86faa77b02b43a285172562507c9c980ad0e8e1d1402993bd0ede4de28decbbb0be219fc33e845123794e4e05687470e8a145c95890cf272650843279461a80e55baa10c0ad0e8e1d1428b90cf25624e4c5718a810e26508456296f30c3950864fc89bd146233541cb96caa7274e4ca0fcb9d00d615e408185ab27b317a4a585393a7264f643279405a80e219a9ecd393078a014c389885f0f322c6c0f7815902ae03e40cf8105158a5bcc383890f0a162b442ac8bbb0be14e4e54089f9137a28c438987c90f964e4c32a864f158a2b44a198efd121e217c3b78b1b0df632440c2822316462cc40898b06a7271f2c3e48a8113f226f451883c500a614bc389885f0ede2c6c0c281ef02b2034c07c8ac50df6088c7eb8c910d6e13dcb7a52b1a7264ac4a105393815a228c9c984030e261d1c3a290cf25622deca8280530a2e4f643b782db1bba113403d8b590b524a04a0286fb242a00ac10d822328c22a949bc864f283d518638983a926f24efc3f9864f007a004c0558d7718fa2b3c2d88ac323f63feaa02ca7f0ee25012a1ec6550c39507e0598aa0a80b29fc9bc864f016629ea958c517015a4ac45758aa92726228c9418b3910ad4a0e3da9282a77b217c28b52b18a2e4e4c95893d90ede2ce405687450e8e014c9bc855327794f6605688a310ae145a9dec7b500a62f84589864f15122a3c9ddc6b124f54ec65ab8c70a5634e4c8678517015a1c4cb7988a310ae2c6c59c81a70c4a4ac29c9c517015a5ae2958caa715024ac42028a94a6f31ed438987f30bae2f8638987b52de62f82965cb1b10bd4ac651889bd13f22a9c5408ac5152a0ea423083431a5a208c10d8ff325965b7a6b9c461080a0d0c6b952839aba2a5a867c517015a1d1c38990cf2453110c1dc9154912305cc4489230a43b15c42ba852ca407217ca45914b81ee2c6a867c517015a228c92895051c1a123a5bdcaa718fa2b8a4b1c22d00f5145e05687450a5e1d1c389946b0a2e28f44e48aef15ea1e0c4b18b7b150e2c841118c8f29f1410631a851916aa0e22807c9e726c5323e90e884a96f72bbc57a8783077247fc1088c8e92c7145c0568aef15ea1e0c55696770a2e02b45778af528d61d143a382530e26403c52c81e9076a5bcc4b18ad716f648a45654b7b8f060ed45bd8a05139228f412985f50d2e4b7cb708b8919f21acc90149638f062dec4e48a3d0a5e198c31389631ece2b2a4b1c3b50f061a5c96f96e119f2317c46492bf12c622fc36380512775403e28b8af5015a2bbc3a287470e260efc80791ff04225bccb518acb1fba1a5c30a899301a64de2807c7832de6272c65d8aca99eb240c1124517815a1c4c3a2852f28d6145c67a8531281a2f2a7a7c38310dd33d651889bd13f22bb4a038ad11ee6374ca2791931cc25bd24eac3590df9145e05687470e8a51ac28b8cf513aa2f2c2978531140228e454287b50d6a1adc1a093bf0492235449c8d7719474a3441149d595022bb43898f4f15da27e44de8a311ee65bcc87e8e5510ce55bc4358bf91e6a1eac4ea845919462a527a7c9f9137a28c435a86b71ee643f4ba14cf599ea3d3a7a8d3e500f53d3e5e5852f0e2628c44de89f915da3d3c5298f731ba6513c7308bf919b93d3e24a89f9137a28c41a98f732de65bac4e58ac499eb14bc3898cf51e9e0d4c313852f04a61c4c3da8531138a280451c8a570d6a1adcb798fab1aee378c7a88f6715913d4670d82491fee235403189392a7213c428e4f4f946226f44fc8aed14a61ad435b8f73289e39845fa894b18be179c34e914a99eb1254029864f0d4a14bc7a796f31aee3f0467a4f4f8e26398457689f9137a28c409487131ee65bcc4e590fb289e5c52705c5892e41346e125939299df263413e4ca39d9e5cfcaf74c71872e1c2a4cfc3a314a514ee154820e8a2f02b4a3587450a76145a3eec69b109114ee46d87130a6228c44de89f9154e14ec54083a91e9e3dcc7f28bf92e2e3954730899e8a7714c44fc89bd146214bc3898f4f2e665bccb518a528a2f02b4a35871321f6236c2988a31137a27e45538f4f17f22e54433886b1f8e1ed43e58a3115da513c86741a5834606941b7418d95a214c456a40ad8fba30f4056412f96e6088c65140ad825e145c3a08abd0fba02b43528af30a765974201900f1006040c6388a872b5a41ac410834318962a6c0c68ad698e31f7429d965d201e200c0818625101e145c3a080ad025e382c1b596b72e36594407d83692a761b24366805704fa15d47fe824b008914ee0978aad0a2e1d0455e8253015a1a945798a05139228f43898acb09ea338c628923b1ef60b0c62f88c9117e31c4543821b1f0e185c06d80e10a7531c609785170e822af45798acb015a1f7462886a51ef6338c16189c9147a2ab491d88c91206317c5eb82530cc60d4c705822515365c9c201965c8a2f1f7461e812f15e602b43ee874b0a5e29c43528a05147a1c4c55683b32de6145c30486252cba3d9c30e80d308062b5c32a8a5903d2332c4f183ab0dde04dc09881bb05ca097412d86fd0e123ef42da8f6b09f1145e0978af314e22ab438987dd0e965bcc5658c711536536c76f8cef2cba2ba4201910b193e145c3ce85ed0ac616aa638c12f155a2bcc05687dd0e9629c41d987130d4a2b2c91d96f3108a28144e48a3d0fce382c5438d1b0442) (ReplayFast.packedGroup 6 0x4f644e397412e95501605687cf02061d2cb95807b1f72485c8de96570ece1d94aac82cd059616049ec93f3938e5d049de53d9ae9a005c368867ca77b25a45de89ce82bb220c0ae5217815a46f43e78713242e01dc0c2807502e65c949188b3b08b212243b282a92cde15fc2c089c713a200dc4948959139e5d04414839d13a653a42fa84f709e244b45c488c9248a355a90bc0ad0f9e581c15093c4a37b222c92851578912513400d801713a1379eba78aba9ab30474021451787a60dd2174cf15180e318c5c4932682bb19f4aa483f7091502b605682e915de2bcc3a382530e8a1c4c0ae84951bce2ba48de8acb22ae145c6ee8d59190a13a4312818701fe44c433f801f242d356632a861d09d2515228bc2e922ae2a1c28b8713015a1d1c129815d092a379c8de8acb15e61d14081885f27d2187431284030caa034ca798d58a37b2bbc57487ad0ee22bcc50289c9147a042495894570fea2cb427882bb063a07ec4898915165624047cc8fd30449379e0ae849505d202b45778a05139228f428b87450e8e094c3899157150e46f43b78b1b030a349456593930df6088c95896f31ece18940c3867d22621b7c0d58f9d0fe61fe43db8de6a72703e4641537980a60f143279436a5631ee438482e30fe945963c2916518bd4a0e5d28c5ea45347dc5955165a3ba0d8c7c386f70c2d41de3dc87eb20ee2c1a8abc15d0a2e02b43a387132451057617480ad15de2bcc5028a3d0a2e1d14297874704a61c4c55688a322ae2ba43b887ad02ba2a1cad68c8516421fcc274821b0446175c2f185dd0fea2d4c189850b09aa459456584f91ece24ac56b9193a3322fd28b2ca05139228f429782531ff6487c52c80530ab2193c8cc8ad682bb2bbc57487ad0ee22bcc50289c9147a0d4c8678acb0212515c64f87f50fe62d4c59684f106260c642ee81fb044a23fc482893516562fd4466815d0a39455e5568aef140a28f49288a872b5a5bcc42b876f16363f7c5908c91030a2a6c2028d5901a6451c3128acaa28f036c59150ed8f0a43b2692cd15068e3492867c85b10ae10e488585a90b463fdea9d86249c23103415d8da49613251c48d42e985d202b45758b091c21345e1d386f90df6314c7e98b23177720846ed4b0985d202b457587b5161229548678a830a2e1d1438991bd16361e6c7fb806b17762b1ca5587b50c8e18840c38c60977706143b78a3513fa2eec54b8eeb0bf634525ddc17326c61a945dd8cfb15a52eee5dd867f1a2e45927fbcaeb11462aa49418fdf9672216a6fdc5792a75345637d8b230df1316e77f8ad2881f250462142e98e2602b43a387450a5e433c5848d150ede094c331840f2a0a455c7ef82e90c12316a5bdc62116f6187262dcdfb18b601945288c911aee0ebc0f280dd09aa04dc27c8051118624ca174d5051bf6018c3f982e90d321b8466a8ac29fbf1c4ca82915725624de49d9854d030e18825bdc1872765103e38980ad0e8e1d142978517219e34543b78253163606145bd840f1bf71ed45ca86fb192242bc3f990732dfe35dc11185dd00d21354499893d09f237ec28e440f815a1d143a382530a2e433c5848d150ede2c6c0c28b7b0e2628c44de89f90df6086cb798c91081e18947b38187034e501c568867d226219fc7de91930dbe1d848a38a951dd6514c3008fde881f1dbc52986fb04460ebc4fc89bd14622c6c0c28845158a103c27b8b2307aa2ce446690e910b6248c4518495084d2dee3898a81200228444ce86fb0fea3eac6f182bb12b64e1a174d5051fee4ac45bd82e9149627a451089ad1586130c1d78a8d190a35045cc904f20e62e945984ff7aa0a2a045088a7f14f21be464f926d0fea35dcab78b81015e45f484c894117ed345658490cf015a1d143898103237a5414297915726f23fdc31281871a2a19f27fbd50518b6378cb7f9505172a294456183af05d203848ee9505215e2f2ca8380af0dc21adc177959d1fed4de6a8292b11ece5012958d50525622b128abca8118b629fa174cb95215e5bfc6bb8de326f229443b88c8516ce33545c08fd312b613c41749156a56328c44de89f914a62b8c1d796cb10cd2dee5bd8b952dfe35dc9589379153e31f45615379875e038462991dd1fe62f2c49b928ca563291c63e8a50a37b040c0568745237a02b4aee8516a37b15e49ec96f8881f28c44de89f91502294c5628a95075e03841a188231a5a0d842fc85fb0436088c20788af1646232434a861897c329cc6298a44961302b45848aeb17c2384657287b518b50bfe17f820d04a137ee37d8b23022a243a5f0cb0917c202b49f98bcb15d52f8605687470e8a145c95883c500a6193c6fd80ad0e8a193c3a3851725620f140298be098b749b4672856318b537ee3cc8b1b03de05640ab80f9033e46f25f0c85f08662e7422385790cfe54ec8058154961302b43a392b1078a1d14029871327262c243b78e1096134ef49c987b5015a1d1c3a2851725620f14029871328422f8432a8b95215e378c6bb8b09046e37ec3b88acf121e464c608c51916ad2f8605687470e8a145c9589393277a508408183c500a61874a0f93790ee22f8456785d70d62304448754218c9e217c2198d771796142c3529476a83f1ed42619686a77b4e4c05687470e8a145c95883c500a61c4c9de85530a9a378c11b8dfb0ede217cb7c8b9c9bf7))))) (q (q (q (ReplayFast.packedGroup 6 0x1e4c3b780a30e26273c3528e5d0e825cd468594c49cbb3c5469b89c514022aac54c8abb150a549c56a86fb19220ea41a193370bfe180410d84f3164934deae58d0ba98e212a4e7c67d02da145ea5f823084f309e43a090b484f3578cba4415d82ba467405687cf02ba224ca3b8517187a040c0518e5d163209e43a08553139e3cba2a9cbbf0aa618724e7c017262a40f4816880d88223e8213cc0ad11261f3c3a58d37066e206a118d0150cf9057628b80a3015a1f3c3898231105242240ae82790e8209ec58c96670d4a1b4475a9759130a5d6c4ac8d0a82bb02b405185170462057413d86d12eb21b3c3528e5d0f9e20a4081880d0e825504bac844f04f6025c7e792172c0d20363a585ef10360cb47978f1525c10576056815d0463145c08180a3015a1f3c445880d139e113c118874b20421a9436786d10d9621f4bac8f1504f65be48de92e11e5d46f604b91bd00f603cc31251bd901e46f414d951ca5c3005c98a8a33207a4dfc4c2803712520ea45bb906f189643f484790d1843618045955021939e203428b8103015a1f3c95d867d2df24082402c01700362012118c0ad1116028c4e7844f0a2e040c3a090d10d9e1b44bac823104f65504b988097237a01ec90bc17101e6187c0d4865503e946f614d9366a1a3145cb9889cf020602b43e792bb0cfa4086aa49015a8e218924e7c0ad1116028c38982790e82273c35286cf0da21b2cbac8f151d6a09ec4c2975b1a17260c01b892913a6271c28a8c4b0752106c1a090fd20de1c34300835f03f652424e7c7cf2ccd09e605180ad1dc609e49b18eb504f62c64368975b2eb2260c4b789c70836342a28bc0ad0f9e145c3a089cf11260cdc40d8e5d1a6f34dc36785ee9a6f1f3c44393132cae40524e7c0ad199202b43e78d37139e145c3a0815d0d9e1b44bac827b27e6005c196881b204217bc14d80772c0d05763e7888726261d9ca2885790b02057269bc9cf015a222c43a8d369a7333f4564427b8b0209ea69bc7cf2cae1d942bc85810cfa5524ac9975927e5273e28b8741015a1f3c4e78893066e120440d88870d9e40543b249cf815a332405180ad0f9e34dc69c8ecf110e1b3c368915b00363cbc00b89ce9a7353b490b4d378f9e53b443b8ecf0ece0a9c9b186cf0da23ad400d8f2f139f5d044c18c47139d145e05180ad0e96145c8ce8c3d1a72224cb0393830f9e51dcbac88290ece4b841559581110e2efc19780970d4a175c90280d1020a41fc77086e92afe33cc69b4d398f9e224ca3b975921a217ac69c95590b02537a8cec0ad0f9e120413c87652c0e15e421897208a2f028c28b80ad216b3b8c414958920fe334c6f58a628a2f1d2c08180ad0a2e222cb97919c8a2f028c28b80ad2c0e05cc85a4d0b8682342a85ac7cf1a72595c3b3915b0cfa160415483390d4a1b4475a887510363cbcba08f568a2f02b428b80750f9e4c8c1668cc48a2f02b413c85171f9f1f3c03c8d392cae1d9caac94c50b020574a02950e8a2f02b413c844f0f9e3ee4118807926ce0a6c3e788752cae531495d867d2a92543a13cd4ed0159028e05680a304f2391441480fd2d2a50fc310907b0e9619fc0d094790cbd09e6051810304f25a543a08103015a145c03c96068a2f1f3c03d83eb2ca21b2ca1542798206028c05687cf0e965cc4b518d0500ea09e4449947726ca145c19a90d103e217ac2a984d1099a188c1c78459090603d4816904726293416a1f807a84f302b405187cf1f9e09e2402d3bd138d09e63b382cb2691028e05690b51006201c72287970f2a09e422080a307722ea40d1836e81471f3ca3b88051a0a08bc051876d0afe00642419640900b52940cf9205110619f228bc4812e4909e605691bd0f9e42d441487950f2e391440288070ede145c3a0941f2e92212c2018279004214a4a77822906e6498ca9d819f04e61d849ec427984f203c4a9d858127e552ae55d96752e9d51e607b948aa83f5c9490bc88326c5145e38980ad237a42d441487950f2e3914402876f0e96485c28b80210a0e5314425840328f2015432e941ea8f303dc8fe8372a7b319f436888830616006228bc829045e4f6402a865d28f21604a9d867f0342145aa3cc507283f156458c852ca7b303dc9ec85810cfe06841b953d981ee4fcc0b880d10cfa041408e86a5284253143198cf3285a4b0c54f52178f2a1e5c72284372462028c931967906e542d605687cf216a224ca3b975927b21d0419b881b242e01dc58c85eea42f485ca0f5477890a50163688886a7b302b485a81030e965cac9ec921700ea4e0c3e7822f0ece0aacac18096a7b342d4081874b2e564d940568893237a1f3cb23807b0bae20442f58fb9280a01ec9b287cf0ece556416593d902025292a02c3bb09a213240ec81ed09063cbc00d80172e821bc290bc4812e0615e469c50b5815a46f43e79217280a01dc03a93830ece51dc3a0947927e603c4ac093f30cfa034435286cb020a508467990b50c6d5086a108ad4a8ef02b43e79217280a01d49c18077237a51dca3c93f301e255d2a3bd40500ea02b43e78767242e4e0c03b91bd28ee51e6bac86d12a9219f2a3bc0f700ea0aacac080970cfa1a9436580d1020a5314a108cf3153e579c5465421aafe2a845de8a8ea80b485c0569405283f581c8de87cf1f7208b419996570ece1d94aac82cd0b02) (ReplayFast.packedGroup 6 0x470c359858f166551e6a3c812ea9bf0d0483554798e26366c74a8b950b322beca76415d95ce29fc5528ab5159e30341d487ab21fa221c22c8fcb0d5e05724e6c0ad10ea2732a1fc77d13b516ee6cd8e9519321de494d802d0b32100c0cc82c107f2317c144893f0eaa16ec3ad53d595ce29fc55290b5188d34e6a2f93572cea55fc69c94f50ef213d49ea8a789c6338c4a3c8ee3287e502c64c8b950b32066464c929b0582502c78a96cf119229ec4978b9e9c633b8c5738a7f145a26e45528a69159e502c6318b0f04423ef43c68e30a9a727145558abb150a2b54a938c0d0a2a466483786010f824b527e5cf1515ce29fc4fa89b9156a2b3c28a90fd20de312c38686012a292736056888b025e028c3f38713139a14bc3a094d329be20a417480ad0e82222c38994f3138a280451c8aab15922b54b838a6f073a4ee4120870d1f96146466991370696491467f88c90d6648eaa79c74129df1c4c74a8d9b005a166495b94ed9b363264389929b05820664201877907aa5b1433c85630eb60a240fe82ed05260fe44888459119a53a6b808a1885d32b9c51689b9154a2b0c5348acf216a0e74b7085f519c2318c12082e90e1a18bc1c592df08c643d2a6fc7411006040c44587132d460f4c75f88290c4a034c8ce93072625534e4e68741015a04bc44580a30e26437a9ecd29b197a4d3286fd3d907aa20a4a3c8ee3287e19e42b1940b19321de494d96c521be00b42cc81990eb60b043e18a112c0551e67718d9b287f2a1456a8a6f068237aa9eccae714fe4d9e552841b2c452736056888b1006040c0518713139a0d4c9ec882926ce507e9da96752afe485c74a8c992536327401684f503320b0451088c90a2a240c90c870ca80b1c349f9c38110454f66056931f9052594285ad61115cd2736056888b0e2604bc57d83d5014619e42b18829216a3dec8708a77150a28444ce8a7514f6327464c87790d3a145420e875b18be273438650e19ef6437c4e28a0114722aac55d8ad5181a14541a091991c5e1f043868823160e091c87050df9a8e3a5464c877916ca4a6c5ca85990846106c3ad87c30436286486f50b58e96094c44587e710c61c4c5738a7f145a26e45528ab508360ea464e90fd216a2b3c34e8c0d0a2a317c598870d12ee24541788da30f9a46ec98f53b59b362b2455d84f529a54e3e1238384a6cf2b0c55a84f5105257529abd62f1b3627145008a3915922aecba48a850efa4ed2989caab15aa284c52b519da33a2b3a85ac88b0e2658bc7bdcd9b138a28e45558abb150a2b546068515068246643e0870d18cb208c2ff860116a905765738a7f145a27d44dc8aa5156a4e3c64e923f0492229a097c0ad216a05748448713025e1d049b386cb1ef63324771907f2b12334c9a68c64825f02b485a815d21121c4c051882926ce1a9478a945f28623dec9ab812f20de376457d907f1736208c669862d14f22a7cabb93130e1a1f04b575357955e2ac477f8a769ef733249ab965c825f3c5455f89b113da29ec7bd812ea77b1eac3eb93838032005c00d937f181a26129b3d0b5091e0572989cabf181a2aba0aec0a3015a1c4c0ae91bd15ce20a4a109367242d05760ae931326cf1d04a6253138146057438980ad10522b54b798ae715322aac51c8a01138a2aec28a8c0d0e1a1f043e192e12ca22a12970c343075210147da8823002a589a868c6010381057698987410a5e057435280ad1052028c3f3950921a2586438996f325c25a94312531382ba1a940568829014643447e7d6f32ca1057605690b51052028c7e7874102ba586441486790ac619f438996f30c4a034ca3881cd110e1eacaeb8b651d7e46727e7c67920f659447e750b5815a21d485a52e19e2a4b8458f87791d2a4a6c64c8b652586491c3ad8599058210544f08a47051e1f0466e4b1f93722a945348b1f14a14b864d08a8914ba291458fcc63163d434638990d10a5e1d04771940b25c2342ca6387790dee369453f52e1a81600b45398a152d9e2a4a868d5091a6e211c78a93750ef21e3c53f89f513722a945498acf1896319c847906f21a142d605180ad111642d48de8a99159245fc66c9420a42f2b242fa8b89193e28e450089c515765d24a938515181a13d43be86b30e1a0bc473c8b32a37b5424ae096110ef24b0c65e8a9ea16b42d4056888b1006040c05187130c4a187406980fb1052197c3a083d3298a3afcac49307233b2a945098a50a2ff20a405650b5815a222c401810301461c4c7e790b5138a280451c8aab15322a145738ac91dbe327c0978a6f0e822aea85ad5092b82342c3bc8a7f1f6e2b0a7e7c15d1aff2aac54c8a8504f310141d48d7e82bb19f40ad95091a6e41fca8140a3815a1f3c051815d1006201c3c98e450f2a09e47e784812e6d3f3e0569477030a20a43b787131f9e1a9436790150906408478a90b50806212c5008ac9150a2b5467981151a2942d626484cd2cf60674139867f0ec20c2a80ad0151e5d40860568829240a1894310854d0cbe1d2c0f783c5099d405698a916920793f3ea3b888709062c6498a917f22d23cba13cc15d1c8a09e40b980ad0f9e1e5c3c9876f01464d8c58c867f0da23ad42c08e5d185b30b47974e5d890e3b3c04b4c2d985a28ca13cce5d02ba02b43c9876f014609e4ae08d0b298a1d04ba44e5d82ba39140c280ad1052)) (q (ReplayFast.packedGroup 6 0x2b921f9c0a3015a0ba424384892cb21f540568487091259646d380ad090e1224b2c8b490cfa19e42bd817307e60fdc2b8807b230e08ac9fc961f04e60db277bc7792c56212a6d3c57f201d36862b88678999310d49e042e981460ba4056888b105242244e7cad3158e17d4408cc93152d1ffe3c98cc885d3028c54b80ad10522b4c174834919a62b1a174c0a3015a0ba4578889310522b4c3ff89251b6a273c57280a3015a36d4b798c99080620424e7c0ad11260cbc8108e452ab2581a3ffc0a315e20ba40568485090659644498db5139e25f457294bf0ffd273630086b316a925f6722965692f3073411842e981462a5c5788aa90816326417449258e26221c3d58c0d0e122ae4120874114d90ba60518aa915e22a5c0568ae50f9e116c1a4840b25860f9c3b79056825f2b0c5678cd91525028e0978c3d025e02b44bc848105d21c4c41480a30cc6273469c892512fa1a9478a85bb138a28045648a6f0bea33cca1f93b917120e8408b8deb06963fea4bec8930e2625f458f8a6e924b34e424088930e261d0426193b52cea33f44928c0c939b1c4c44987e7145a26e45618acf15ce42d4aea8da12dc217d430a84f50e822e245348c63163e1a9437592930dd125e60978c3d05d21c4c0568829014625e469c89cd1aab504454c49cd8e2634e46cd8c992b82104434b89cd100e298a4e6c7130e82507a4bcca2d13ea26e45618acf15ce42d4aea8a932dc217d442484f1212a208c3c7834f2299201e1d08ef68aa71f043868349104617fc3008b5716aa1acc6ec42e9825e02b44bc8481100e1d2c174889321121c4cb7989cd14de2c7c36786d11e5e154c408876f085a45245424b1f9b4e221a4e6c0ad09020f5444984950e261de494d8e951b36326492385990332100c160897d0d9e1b4440894b70036006481689590442462a4bed6c50f56221a4bcc0ad025e224c84488070e9614bc174860910521c4cb79897915322b54537943f12fa5a8c4e68a5692fb29bc51c89c52c4a2a149f783ad22920d0c99c877b104624bc2ff84f892f302b4097889321125bcc403874b05d220a43bc8c990ffe100c36786d110224c549bf8017202a006c00c902d2d4625f475f918c902302b44498483065e408426484cd1d6e0514312480785d202b40978893211220a438986630e825bcc0ae9651100e12042dd89c515762b5460685150f561f0438688870d4a58da403c0ad025e224c844871310521d040ae82e9100e271454c8abb150a2b54606851506861eac3e0870d104617fc40886a516ae3762408c9c5110e11649d84807815a04bc44990892de60cdc17487791932100c3ff86cf0da24054241902122d91ffeb6287ab28ee08c2174c0a3015a04bc449908915ce20a456786090fce218c38996f305d21d2c2978b1f090225e42169497162a380426688070ffe204419a88871a0a19dc2d5497994d2318c4dc8a2d14fe502c1d68221229235548f8878d166201a44bc893309f2136426a8b891c631f343834b1f94d2224c8448ae71526203453f96a314a227361db83491bd50ba6056812f11264224051871310522b3cb798ae70e822ad428a8c0d193a1c343d5965114fe0ba424088870d4a3f2a174cae7137227d45168a931caa0d0c87e882318be08fe2ff860126810576a708a1c825f02b4097815d2a4608fc4148713163e1d0417489cd0d4a3c547188f151a7227145008aab159229bcb8385f519e648ec9dc943f1712045c5994e318da21b3c3318d9b0b76121ca7d944d2cde5d024e6c2e9163e1d0411f80ad139a05741a9812f269602b4389882907aa53bc69c89c5140228e45558ac914de5c1c2fa83b3277250fc5ad8b890f56221c22c91732ddd34e655f8cbd15a90ba658f87410a5e08fc38980ad105204bc05187e726960ba258fc713014602b4414823f1b4205741a9812f2696507a11fc0ad139a42240ae8829047e2c7c7e74ca986960d346544b1f8e822c7a654c11719fd2c7e38996f32d460f4c75f8625260e2c7a616d4932ca12c7e0699312847f02b44e6908902ba20a405187e70e2628b44fa89b9154a2b3c57396f32ca214bc3a096a314d22c7c9ae8a5118c61acc35781e9185a1a6c34e86251662034c5838131047e18bc3864c2d83d2318cb8c86f10bce252c4a68bf516620c3c881415d815a20a409780a30fce1c4c616815d0d4a34e4297874119524d2c7bd4ca99dc63c5453f89f513722a945618a69159e4f54110923b0bea2114654902b23e22e2477e834709e247849978611236534e638980ad185a05743528829025e028c9a58d3882bb04bc0ae87411f2e14bc61680ad1052028c3f387131ef638c27cbd34b01593dee77193d92c4a27145008a3915562b245428ad514de5c1c27885f51a8e4ee48f08b8901b618440718f969c634d2c9ea415d815a04bc9a5815c9b432b0c55a8acf28be145427a8da10dc254f20aec713185a02b44e68829014605749ab957f28f2485a616c0ad1ef61a943898c2d0e8214bc4e68829211218240518e309ef71c4c6168741015a2734844812f0146437a616c0ad139a20a4844812f01461c4c7bd86a51e2a3f2ca6986a51e2a1b4436786630ef230b424385ba9ef71c4c05689cd211220a409783d501460574a3c89c5140228e45558abb150a2b546068d4707521eac3e187c1110e1164a6990e11ef6) (q (ReplayFast.packedGroup 6 0x2094097451787262a0a097c12f0146145ca5f812f152e184478880ac8a2f184405693d50a2d184609780a30c224ce45754611a982184405693d91a0942f695d91b29a0b04bc30880ad22fe028c5758ad3152e2aa4541840506861f6c3ec965903561eac51a89c10e264aec33e8177137607e4a3e845b1a0a42f4b5a54c1825e2aa40518a9715d64cbc5784f11911a34a44148f11158d52fe5788aeb242e2b92a0ec0e3228d1846051812f15d6184499ccae50ee2438433c4f118692334c5694907920e0892308c0ad0a2e4f543084d05822a0e1a308c0ad0cf215e428b867d16324aec0518747025e123c7888b1b10aa05c44dd8611033e08a41b94611825e02b428b876f15522a5c99c8ac7146a27f43898a8328fa20a456984050692341430886f89a0b338406d8d049e23552478896589a0b33840718d148a2f04bc0518aeb15e21e0c54b87450e8e02b433e86790af24b0c554941d1506145c65d8ac68a2f4d941dc85171a0a12140e190dea83b04bc0518aeb15e21e0ca0e5479a8663bac540544194fe319c55253b594c6299477f8a5aa41f2a9c4ef8a6a9ff72b3c5a38a509a4b07a45284555911a123a139c109152904be05187471a4a1d1413980ad0e264ed465286791052158c2aa812e8eaf0e74552412f8eae04bca2091028eaf2a545498771190a04243d68ffb056a1d5a2aac6792a321c4c28b861d0c4a586404e809b0aaa034c9af919d171e4f04a3c885f08060dac1b4920f04fa08dc5968aa72a62332c52954b795a2514493654798ac61dbc2d187530b0a134ca288e9b146227e455387c1261d51463d68ad0a7832a245478a1314893fee01689dd152a28545468a93151e50b43b884f10f5a386c9588b2d17123fec5ab86b30c654ed60518d250e8a09cc05687132a32123c33e888d02b65b1c83f8afb10524ed4201885f0ede51449e0840527622a7aa28d07f152a29cc547942d28a22c841ae811501914ed657d907f276a2a34539947528f218463088360a76b41fc9da545193ba2a5450a8a8d152629cc544877128a1355e4f48a211aae2afaa3cc9dd152a28545468a9314e62a243b88fd328a3376c68a43e19fb60f8454054418f5a49b2692c0a31a4a1d1aa0fc1a100f544fe54a8a5d15120c6c89f5411a07a28cc63393149a4b02b4692827310e6123a9dad3b507d14f66439925096f3128425182e1035a2de2692c273015a34949eac88d1e11375e6eb971aa6af1664b824d25815a09cc9ab80ad04e64ce4389907f105252b49da867d02b60fa4201885f0ede2c6c0c28d25278329e46698a7a9a4b34044f08a191a4a2a7a9dad4ad2aee116c9d8ccd315414d7622d8a32a6af19f495d8b190cf215e4b8d8b1b0ec205b40b891a30032092ca2053398cfa145c95d867902da15e458d9548a527027404d87e0a3c32a545458a8f181e2a4a724c7d91c9144fe89f8a5ca36702540bb867ca1c3158c74d4f11aa9e564c04b4b97a9ae5344aad48a9890a4c5400d801926fe005c66c89d087e7173433c4273815a0fcc13991b287e7028c3a28747015a1c4c414827325260fcc3d587d90fb6438499c81ab11523dc495d867d0cf2354438481770ec6084411b95b691531c4c4268849082610545cb88a887e7028c1398713015a3c449498829110e4aec58c867d0cf20734a38857923c20fcca28876f0f520b6416d884b06e6531cae0902c84e7028c9ab935d04e61f8404d851684e702b4051935726ba145c4408f110e8e4ec495d867d0cf205dc0b681c30af21d8c04a807b0662558c13984ce91531eac38487831c421e34b7f87071462317c28d88a8a76302b43ed87ab01461d1c38992bb0cfa19e40bb816d0af21d8cac6955100f54d760568f11110e48dc28b5357813a145a9a0c57f140d4ce600d91e0a61f0d24987532f8f064b0a8b6d315146644d49614f119e22028c3a382530e26198c452849522da51649978aed15322b9c56487ad25624f4c64f87530eaa1fcc3fa85af22fa0a34584cb0906394cbe051916d1e2202b4949d459105204bc4248f71242f1eb4b6251e1802e006489a9741109144d600b8019226945b678880ad22da46ce4149498a31b0ee4a60516d814622947888747015a1c4c414867d0cf215e41f98d8322331f7c1dc96a087e7438488191ff1a661e0c1089169294a0fca881d4331925438654a91ad15193c4605190e10c121d1429780ad0e26440c54c8ae715da1eb450089c528b220a456a834910464f4c3a984d90c02386c7888be2a207028c45290e10f42040c3a28747015a145c242946d080619f4312861d038619540c383b9098e09dc1b650e181461d143a380ad114a5bcc43986790af219f495d85170c4a1874aa487df0caa0b64ae78186a1bf0cc42634dc79096371c3a987ad152a4b0c553502d9a66556a810c88b211140563eb8483110d403e5a480949f9f2efc155419d83860674a894fcb8ae201ea7cbca8d2b0e3b627bdd2330742299213ad58704e93ad681e841126292496a96867c87e71a5c53c42e98cfa18940e69470814702b4174934b014602b417483f31b6a2494572848715e228d438986630b752fa65878a82924b456c722817316750fde6da87d7090e3ad488c43f381460ba405683f311261204414892515a50fce05180ad05d22bc451a87130cc60fcc6d98b49124a200c3fd8be90b76) (ReplayFast.packedGroup 6 0x27c94f517d8b1a45f20e1c1c324b1138e2719210ad6b2cc462f8b07048a2caa756c3c51d595abe15d82c318d21b943fc4fb388be3eca517cc6707523ed41a1871d080a0d8407180db13da28944d896830e3a4cdc68a821b0f0a2f4462f87b7145e2caab52c0a7015212a2b50c6b32d0f078437542458f72091438456838f72004c384567b8a3215bab3cc7b7160d15be26f86310d5e15ba914caeb146a27f457c87711a29451e06d85f51dfa4cdc10d914700d2317c4a49228a9cb539499b800902262f42b3bc4690f9621bab2ec7171dfa4cdc5c48c5f17ea595e3e1963d84921c22b01c60118ce10141a183a91f424cdc10d8c8b11ba244cb1e80e6a9cb1c5c77e93bba66e3df468a510f8172566a135c82704d6443ca7288252572580cb2b9625151e2a243da93baacaf2a545539655a80e3d32b26cd5d1dfe2a82b12d61528a5539641296032c4604bcb0194c1104a2964135910f15ae4ae45568be11535443e413910ea8e72b5c959cae915de14cc55e510f825e09acb0188252c4a225c959947329ca443aa60c6590cf23ebca60510f95de2ba456b95110e2a1dc437c953916a613a432c8053221d51ce83f94ad2c062094a3949b38a1626cab23d43315a2294ca038cf0a567209c1359625104a225cb0196412a0a2c4c54792b31529590656b9637953629645f08aacac5f589c42f81a10899589e2d187a4ac472b2cb118aeea86b2a9c2309434a177296454390bb15595896247826aac472b5cb0ed4471579544638a9510ac131dc49425607912a4beab01c26b112a123ab00cbd702cd387670e8abe9917180464555ffabfe2a1aa39d60128e557c6547953795361ac4a9b8cc0a2bf19648af55e798462b2aa63c467298d579679d8d5cabaf08441ba50bb880a0d0c85d55cb81da0dbaae1cec914761daaaaed5c12bc555060d481c703e9532622d8a46a98f0e447f254c188a2155c27285c90a5952fe83f882297c3116c5f0519b953e292cabb8abf17c30d241cd8b4684d7209413588272aca09aca2294c129a1115638c8e9484d7209c22a95e508aa09ac5f0957e84d711548cd826b1535466eaae9551151d2f8634b87e59596306454f44558fca11541e383c9104e5324aa0869717c11d7e3b7881488ab209c097889b10861f9433e867920fe1154abf875f0cb23804a5f8cd315911d7e3af949888ab226c421919b298e196419b8e01186a134426781a1039a115451182d704fd466ea4c95c32a7a466c69d94d2ab87570c53c54bf8d2e2b2ca6483371cc6133a3afc697299252fc19b85790afe17bc40f875f1039570e5648d3b15191f9644d812f077a209c421867d0cf2570cadb93650af2168c2cf87e4ab87196c080836f26ca15e42d185ed0fcb15c440a881f05fa1f92080c0cd033e0402adbc36f028e51c40e684caab171c6c94d558390422d3c1b7426b84d62bd2ac0ccfb14ad55765de955b98462a82aabcb451579554660c8a88aa83358c56a54c7908619645f0d4c91f2a50b45f04d63a0fe334a41dc52d0ab51846a069526825f04bc3088d6311b220ec310867d0c3a067c0818b1b2bf1511e28a8ff0a41f297c12090b0a237483c54a50ff8ee229fa6b1c12f104a04bc4139447025e1c4c87f87430e7e41fc6b19551158943fea238611025e531c39e954121fe4ae488d519b94f6466c53b50ffa1fe2a1c5388fa715d143fe87f8f952b863e9c52e555199a62b42aa0d447025e531c39e9479a8f22a52a63d447298d54f655e8fdd1689531ea6d8f9529a5511e308812f0e26511c3a194c72a7354e46b1d53d15ae2af456585151ac554f63da8f8d151e303454555398e922a543a49102aa5b1ed454e8c0d1541511e09786110e92511ca9188272235548e44b8bc8a88f2a544139102a56702cc549511ba2362a6caf88a5ca237394488d95f11fd521b63da86b110d9446e9598a709ca32ab45508fc708e23942609d10315291d2644a93588c2304bc4138c130e9204bc3088743104a511a308c6111826446c5768abb15ea4abc56a511b8e92304ca22911b0f0614c48b48a86a237446c577551d860a0942a8ccaed0f6a2bd2a8ac09d2ab9544e565944395ae4bfe62a8a588e931d24a21812f0e86524c97f812e8e931d24a21550faa0a1eb4574474998261d24097950f020614043d482d9106e498aa87cc13025e1d24329861ca8f70064a3d5503ac3a2b3aa21c12f104e510aa7cc4f5157953d655d84f52b29510ea218c13025e2094ab25443825e304ca21882529a32bbc8d68acaa887304ca2194c190c614c488dd4071d1d304e09788250e7a1cfc38994c1025e1cfc39e8c13157629bc413911f15a93a0e7418b46838b03ec1e186570389304e097873d104e304ca688a8a982704bc39f8c132b162a3a823d11b14b9304e0978c13104a1cfc7ca94f31846411aa79c657182927ce5328aa113e629eaa77c10f04824482823ca65208e2932a76c36d04222dcaa6bc2090089304e097873d298e304ca69ca8f151a466c5454c138e7a304ca68cee51d1d304e39f87131826327484a8cad08ea53446118a64a9a35bfcb84911b0a2a144c5128b32a98f209c09754c1957a209c56b85151d19411e238839f208d52fe55f93d995963414660533988e22a328d9c515223629a279dcf3b15ad45fe9138a869e232ad43df8abc9a0b2b0c3df8aca8c23)))) (q (q (ReplayFast.packedGroup 6 0x1c5489543a5a4f61f9441283a5136228944f68ad715a21c543da8bb50bca4a143c287870fee0c4c24c86b70d6a2c1cb6e922c893312643774bb58fca0e94568882515ae1ed493d8bb524ee29925dacad715622ed43528ad10f6a27b45128c9b03ce1a6420c86f1210a29341d391d71a2d42163a194c099372b5c35a86b715a21c543da8fab13da28944d8922d0fee1fd437287871f3a07242348a4d074e129a5dacad124fa2b5a4d5c1e10ddd126643784990fed0e968fc927b0bea209487d90a913562f041d286b10f6a48ec78a9084874b17d485489c9147a29c45da86af0d660e943dc8b071cea1e143c387eb1f32313eb6d8b30874b0c6c1d287151cea1fdc3b786e524412ed62fa8715215248ec5da87b90f6e39d464d912b0fd62cc4a7f86ee976b48ec2fa8715215239d47d586310f0e146462f882321ee313a4d5d27b0bea47e485488251356587435887b5247633f478a89a9210926ae93d85f523f242a43f28825105a07249ff86b10f6a48ec78a9085176a26ac4ca4d178e2a1fcc3708d16a7ff296408789aaa3f349ec41290fb0fca4ffc53583a5280e48ec51889bd15de211466f932d1cea4a8c7be85970b3a47e29ffc7e5104a49eca03923b0bea4ffc3f28825280e2bbcb3b89f9137a14bc996886f0f92072452981e91cd60eac20b8cdc83931d0c0e494c0a4f71f944128abf15962b143da86b124f62a7aaf8c3130fe943ee3f290fb150a2a042988825150d43ee3f2882521f62b545648aab138a280451c951915da2bd4a06954da476421287dd54d2be243ea72ec4892d112cee72e817b16755a260bc86412c9b026c3689637201d58fe2438489146558de2c0963e9cbb1f6c1538e5d0b021db2b03c7150e0e47ec28d91931255455e2439156a3f71c5460687071f56146427c50858bea1c54318851b247a59dc8fd8bf5210a317aaf8d223031955365658aad15de1a5c20d89928fcb20b413587e52937225492947e5904a1f9453d8a7518322a1a3f2d49b0fca55fcaa647e5a4461f92af3c86b10ce11643d58ece8fcb20943f255afa83a0d7aa9cc57f2d1225f2a69cacb29a32bd474f8cbaa9372b549118ac89fd728cc60c937e8fcb1f9455f4f1fa1f62b2a17cc28705060be412849cf97c22952135c26b139d21b691d96fd0dd50abe0f481e701c909ae43682af04d53b068008cc084d73c7c4128feb2be2548c4128feb04d61a94701882504d61a9476088251fd6308ca684feb904a09ac7f58a9b151e50b435294d32b2e526a7f5c26b104a1a947608cd91fd55366678959714ad3fae4128acb04d61a94b884f1f84d61a945398f1f150220945e58a869e3f20947ca873f1be539462d8932690db21b413586a5104a3a8c54d486d855e56bca6c882504d61a94436968115ad21b678f82af04d656bca6c88250d4a581c728886d1fd53c7e157826b2b5e536441295e71e3e1a94b0396372a721c7c7c68abcac6f07247c69636ac0f5a0457755e78d4a3e1278fc8251e3d560e5ab8b2c99ef208c67b9582a9b309ac35288251e3e1d247c2cf85150d3c7ea3e94d91e3e2b52a6cccd929b156be13586a5153e2094b715537a4da327c2b54c5ba33248fc318824719fd0abe1578c5aa86b05c40d45431978a210a701caf52a32219a6f9c89b078e0cdc6f986df03aa380a77fc81d1b8a205a157d6d90d4a0abca1888251dfe2b5c5e58ad09dff2094a1895371dfe2094a1886a5158a2f2c56554318d4a50d45478a8d19f62914a189597879219648d25435987a2094a1a8eff2b2e2b52a1ad5e7157d42ee00b801b2b5d0abeb6c86a5055e42ec54a8a89104a49f454d50bbadb20abcb0386a506a620947ca90bb039250d48488ad6a86b424467e8abc8393196402987431da61b7c0e981c91c4d42ee1a990bb286a1ed4b2656098f5a5822b20c017003600644c256078d4a20948488acaab5f00644e84f298722282c1b0821b1e513ede3d68ac2855f0abc1a9907f29590abeb6c8fb70d4a0d4c4128f952c8256bc44a8e392c0e0abab20cea32c8127ce20289f2aabb169c2f84fb7908a0d4caae88251f6e5ba2a6cc8452afe5362b74c6a5153e5b8e7a68acaadb309ac62dcac718b62a5ab6ac0e30d321852b69cefd22562cc47cc96cf81c61852895c7872255323e0158c8ea64f00a499351e38e36478a463c7c7118d55863918c0ca8a7014cab051bb90c6514a724c1771c9135d605391ba8e771cec6ba532b88824caaa40c72129014da62fb9368a3930d1c8e4550f8fce543a9e5c387022e04549e551f38e3647ca970c03d25c1412e78a904aa2cb1e1c8b2521f874e487a9cbd7012ddd471e0f391c699bb3c5466e53279e2a4c9a927cf15249d4e2e1d39396a3c7491c8f14d57935a355a218c431271556de00d956aaa5b1c54a9648078e4a201a448c89100f552d643194b4aac31954ab0524981524922ac9c3bb2b6d3926724959293af491c4eb52b18e2a4ac2190c0a90641450e01591428a1311f4284546f839651baa95d52b0c39469e00d91a6a377009c8dd53c990524f22b65c7171cc134d61a98d34a26b006c89a4d1d88fa3472b5cc71b2e1147fe39491fea633006498c4c4186823102b0ac3a9238547262fd91c89cbb1f6c72e420586620812821c343208553ee0ea94faa8fb0f54b0a50159126405294fc58d2db149661a9947ca423) (ReplayFast.packedGroup 6 0x221419c4bc5978a2a1a442c2c9110954465a482a30532598404b54f595362a542988a9893cb0c9c4f254ed96c22962a75c42d06dd539e02b8286a9b3168c03d54d18a62294aa60d505183d509ea1381791692190404a542781360274b1b54158f062bba878ca8721e22a12a04c9b913ea28b4599498d80a63ab4142898d04124ccc1fc53d9872a3442018c8270061442688483fea78b1de453f52ff909a212c3bc90b4a53b08cc17c527792a6179a930c71916e548c642487792aa946a611b821105013fae2af855d0b4a17c27efc77116ce1bec146914310453a1e50f93769be743fc5404d1d87221c2a448caef157a5824574485d94be3634552423585ae08d217ec2fd0509184616d845684eb3f7c42b4031904a072455f8031105a09ac13a889b187a2b544488a7b1ce210b41de8d1d06de18445678e6f0ef20ffc73b81012b2e2ac2308ce7112fa184442e89d32dda08bc3cb8b28912307240188275187a2b5455f8891197a2b3a448c1c9006209d455f882d04d60d043088a6504421c6c1c98d2c84eb072456b8031105a09ac8d4818c8393209413a8031105a09ac2168e710392130c56596ed1cc60fe20e4c27500620ef4416826b085a0dbc06981c9113634747388c3d1be639bc1ff81012b2e2242737ce6f2dd937ce1de842d06de034c61e8df3112332fc4488aba9be70ef4216836f1ce2565c08083ff0c225bb2448c71929d909d6412827500620724416826b1122130c5618a631596561c38d884e912317d44488b35a32a2a1a448c6b119fa2244acb8cc10f7e2cd2308c89b066e1cfc1e38df32a724d8c33e807900ea1e5c217817922b6207c2688a1f0bde48940f84275839200c4416826b0c22130c53c8a6307260d04743959704e93a1e88f8aae8c2317d40e48031187a20b413586110d2e3a1c3588a872a7a314cacb8a589d0f33f444d88912b2e1cf434b85f5218a33043d59177066a4f1c03b8e632e6d22469118a76839320940188e872a463c7c1de882d04d610b41b780d3197e00c474395231e3e20b4135842d1ce22bd4a068aed2a321c54a7a958103925bb444883f89d0f20947438feb28b23c7c65d95649fd700c441691a904d53a1e412803125723c7cab286971d0e2a1ca04962303924bfa743cbcd24462a02308c5f5281a5364308489188b221ba1d2d4ff2c9a4dfa018c82500620e945678ad718fa2a821d2c03115ae2a841d2882d04d6224456a8abf13da28944d88cbb0f1a1e3c468c46710d2305c3e5970c91231d24448874929d500c601888d11586209466f8aca91a3209474383a511a21d2401892311fd632ea918caf5291a49da743c031104a4f641d288d10e9200c41e08e869fd73a7c3bc8f0d8d62586a743c5f51d0e1a5c67b4e8795ea25c6a0689708e431c84a7348d1904a23426f0cb492ecd26261a688ae91a300c474388d1006220b413583a50872505c5f989890ede2ab45778a712a1e37824c4c8d1074a20b41358439006200745f98ddd2bd6082c93784591311234601888d11d0f3c7c93094d093131ac474348d1905a09ac1d28439006223440bd929d2c92441c16594c110b12346416826b074a10e401888d1131205ccaf5822f05b22fca743d50510dd2626b2483ff00f201d4b7695b291a320b41358439282a08b49ff964917e616a42d181790cf254447434031905a09ac1d2803112fa2094468497d85523fac9e287d1003205e41ff8f0d24c923461d28031105a09ac7f588d112fa05ecb37885d1312509c9188b4aa84f499c2bc9280a4ef49dc53748d1905a09ac1d280311fd60f041f5897d2cde2344a0a92670f2a15e4a1348d182f62624a96836b11a24d8aa96c17b01a204945a4498981da046c068497d905a09ac1d280311fd625f44c44feb8fa60a9c9e2497d8b020e94018882d04d6392c00d849112fa01dcb9249899312025c04c80951fd500c64128030a9ff2cec00c944d2d1148c60bd926506d215e406881250d012176b76822f05ae4a72018c82d04d60e9401882a910ba083c918824f060a0c1c6f65231905a09aca0a8435086e53fc59b485d905a09ac1d28031055208a4115885d2462168c5b494ff9d164d8aa75c2a9003a10e4937941707fe05cc58d95eb29d62172018c82d04d60e94448952d00620db41b983c302020ffc1fd82a724be1242018d265086a15e4a7f95ef02f62d743408031296154b6416826b2a5a08bcb7682d905ae53ac1fc552d905a09ac11694ff2bde05ec5ae936300621b7ca5888d10af249925aecb5d0f5153fe2c094ff0f5216a495d8e4b2a233aac36f54ff8b0257ca448c43924a22244a60c83306d92246448822f05b253ac9b04891845a2fcc3cc8890a01f1b4480753ffa4ca01ec0b99648a7f74a044c4527daa222bba93dd505198149863589680a3a31c7c8e851f9a4c21f328ebccf114ad43ee7d68b30a10b44341564fa988c60c4c2534d178bca345a0b4c8f502d1345e91687f693c31464383421d9176317c027821d04cd1f963c48fa8874b1f9441283a5142227644ce8a7b14f229d45408a8720021ac4aa643a5a4f61f9441283a515422ab44d289e114322a9c7e385f50d62345c52f923d10de39d43c396d50d6217d4318851b16624214b5c8b06a10b06ec4874d17874a2a843f28aa724f6209455686b12a5a07249fd4c9b8d322ed60f286ea8933)) (q (ReplayFast.packedGroup 6 0x41fca848d37108e5d2211ac28f0aa619f433c817920f608d4449848111f2221a11ac825051e4084b2885530cf222d433e81792c9605cc5a483d50146158c47c823508b2274c2d685710b8615ec03d81f9056208f41998877103908f657d8c3727b608f40ae9357172a59a464c877916ca1d6c0cc902693a700647628a3291f31f549de4235904a40842a986790cfa05e4b2581731692028c33186250c3a061c0a5814911f215c42e1857b00f60a74ba183f9046a4fe247cd64100323cbc39194e12b490a3e41488b50aa619f40ad8679104a23e42aa89d3181e13a4afc8dad0b4216b4310865f051e4d946ce428fa3c25244a018a3113f226f45718aed15a25ce45cb869b0d660a34147869d1665303e2a986790cfa22d447c855513a6158c412965123c22be4a2c94a11fb645a4a0049d389022d240b981792c96274c00c85711c2923e660788250aa619e483d88f8981f20942a98679181e41eca7d4c0f8aa6123c45a867d0cf22d240b981791c0e21dcb2583f9269e15c49bf96410032303a703c3f516be217a45ac8290aa619e404f8dad013608c42a988b5202a19e404f8dad104a59442aa94010cfa2d24241809b0c4a18740c3814b028e5c1cb3089d3291e5cf245ac829116a209405190210aa619e404f8dad013619f4b2882310fae027c24381732a220fe430884571cd20ca4b8148b59052209445a85530cf2027c6d688f9aca223e245ac09f0aa619e46d6809b0cfa2094312861d0462034c0cf80cd090e544493780ff0c96121c703972a8c3f03ec1ba4553a13e408436886cf0d96209405185532cb25cfc55c91870e32594427494ba8aa7427c41280a323661b2c36886cf0c3e5cfcb71937f002e590400c93150a2a1c8c4c3892912b2154c383461fa366427c81088250d961b4436786a50c3e0b7cb71801700324c547978a33116a261a30fc61f09d25b04ba589b913ea28b45678ab515262a9438b85150e0e14e483785b5261d5d2e3bc8c908c3f5944ba396510c1241fc57d8d371046578c5cd8f150b3a211cba480d3032e02f430f865f0252039c471878f116d5d2657d836127895d1e4e28a3915aa2aec5738a99150a2aacb09c7230a2a372438392e18f824b828d9d09f20421b4436788250cc646ccb2c848715e2584c572573f8fae224c1978efeac272ae438c8a350b7546ce84f88250146408436886cf0cc621d4441887f1dfe46cc19783372dc6005c00c8f2f186e2564ad2c5bb130d52f6ba295a4a367427c3678825014621d443f8eff1106408436586d10d4a198cb0984e923660cb4b2087232979584e84f88250146408436586d10d9e1a9433196510c4a187432f814b01f20524b9f96c0a36730dc0ae91b32c254ef638b93bcae8b1b3c0b981a70cfe4424b718584ac272714b09573fae7e01ec38b973f0bde3c549de9743162e46caba1c333050e0b6440c573f9e2a01e4734973d253a2c5c61b91b38b762b3c8d98ab4ae7b0064151944d07f15b064e28a392c272b5455d8ae70e2e14546ec87071b921f04b095593a6ca564aa48c349280628c44fc89bd15a22adc5718aed2e7237641468291022a4334a485403ad825cf438e87ad28055cf638e95951bfe2b3cab08ab4ae732bb48218a80ad831c74aca8411287556a626595a9099d274e4c3802313a614cc4c248f995f65004a1d9009068223e284fd09f104a5b0427497331a5221d4b9ac85710b6433c85bcddd216d5cce57c9544ad83427c41286cb2ca25ccca2c939b23c25b04a005733a13e1b2c4128d2929f75944a3191e1287609e48044d29911a34a284fc82529f62be43658875213e13a488e9544a13f5944312861d01a6197c0a3814b2e5e518ca00943b06820e5cb7a906b213e4022b97cbef10b6100cb95d46315f64bcca1d511da23a216aa7dc6d10d9e1b2ca7d8487289a36d49bf80172c82303e4c38c0f00455ca69a883faae2b2a148a48a6eae231ca457657098cf2027c04d8dad04614fae9f58aeca94351643a996b0a0532bc45368a9720522a0a9b3ca991a022aaa11ec23d26ce528211ec9c51472280456a8abb15562a14537923f27de1bf4b0a9199047a13cc5995707885e0c9c26357059916423ab6ecdd32db94a5694a861ca6cf366c9b357038bde2062b7ecae50ef22bc2b7cc72f0e622982b7ac41b06c13b16797903d08363b12a64d4c9148959ceb398aaaaddf4dfc519924117c24c52b75c4af086a0b2c1ff568995da5a2455356e99fce3462270c4e11fd55b8e36786d100355b766458c5e97732ee459d903d2c9b1b3c3ec8da6a01f005c00d80409fcf3f9c0f94bb9813a59324c1cb3b201e260c81e817b17715b6e62f96d98436322a9aed35d26293a1eb9689df26290bf67438e4705f90c9614d832506155a5e1a4810f04825a5ab39ca9908b659cab44ca53111e2a52b39ca991556295c7f48a84acd741ec3b65637878247b2b11c0110c395876867885b002248e431255a5ab4a1892b0dd20501fd2ee63678bb8abdf3b6454a55eb834a07caad9cb592501561e56894330c6142168428400ab030a843cb87669cd301dc73455738f5e49b2ab2cab1156e02cc55a5555813e0274b2586789cdb1d0c1e58e6caa9b59ac1fc840105a659caa68d4d114ad54f62ba85aaa9db2b5ca768a86aa7321acab9552d9cea29c2a91c84915e922161538dec8673) (q (ReplayFast.packedGroup 6 0x1a94331815d13ee38544d48ab714ee2a2c84b909508220d0c8b48bd70ede09ecaa78985016a1d9c14495a29d8b56841f64e158d4a1b2c2298495046a154c69482df1c2a05744fb8de709d22e0c4d889ed15a229ec7b190950bca423437785391662144c58381b1035a300a5c1c15d1706303a70ac6a50d96209411a84530aa6057424a8d2905be27dc6f387db0d9e14ac36889eb1c2a29ec76291689c2b08d436586cf0a5627ac352882508a6154c0ae84951a520b7c4fb8de70fb61b445c185150e1a3854762c76f2a9e3b1270ad16910963d8c84a8a81082617944b2853d04b62cba6f3c9a113ba2a3c54a8a731ec614546ec8707189641bc79c8dc58bca1edc30086ef22c206bcb5a49f794022aec56a8aed181a14546ec8f390bca1edc29e86ef035e04b447d4553892a1b4436786cb0d4a2cecb7180172c8200649bf80370e46008c28a8dd9021e179408b87070f6e1ee479c8f7888a7209411a86cf0aa61f3c05184531b6a37141fb902115e21b2c36889f72ca213a4689827b198f41ec28187690b4a38524fbcdc515722b4c28a8a970a562a0c66389f69b8b1c6455c4cc789d22ae40518d130a72175c40c82f70ecd27de1a18ab915a628d44fe89c113d61c644119027193a1dbc72281850df6088cb6d44538d961b3c7ae84e90da21a946e2871708a6005cb20801926fe0574663445388a61c8c8094453846a1a9436586d1104a154c8108f5d09d227dc8f08dc51bce2a7454592c30ede5d644c280f50c42197c229950ca0271b2c3528f151eba13a491888250d961a9478a82350da2154c8108f5d09d227dc8f08dc50f9e028c6f390130ede5d6404b80f50c42197c22991b314ca0eccac451b38d4a14546ec8539020a175c06888190cee5c7a809d2c31342303c5474dc5846a20942a986cf0f9e028c2c0827b2dc61db46e282f71dc721d440e4de78da21b3c36586a5167653fcb3796e32c824dfc4ac8cc79252303a4fbcf5d09d208d43678553104a028c81087e70d961b4435289f7236647846f39315002e590400c937f146640f475a8959125200dc39185151bb20ea41a1884b06c202dc6e9880518ce14e48378f6305861b9c8098cc69bcf1d3433182df1dc626a450e8a9d156229dc54583a9080a0d0c69b8fb31ba6379c63383610d360b0c81188cd116e244447a90c902ce410a771c7cf0e4605747719231934a303c5504ee38e46057469b82df1ec63b8c4d889ed151e29ec84a8c6707520b0c7da8b31160e176c28985389dc71dbc39185150a72175caf1881926de211c373830d1dc612a28f0c9c514722aec6078ad4a36709ec84fc76f192127de36886cf0d961a9459d96e313ed3d7611a86cf0aa6209481086cb0a561b4435289eb2ca227dc29589eb1eba2aecb208d370ede409ebac8ec49ebb1c5c0ae852b13d635fc69b876f2eb23b1498a801726fe40f4a0890951ec624a401b8c4b21fa5b6a762cc0b012d385617b881898174a5431249f7967653fc00b964126fe28cc81e8f2f0682256449480370e4614541d4841b06be312c425870d058607ecb824553904a1b2c367852b046a154c55c8db515a62bac59d87db0a2a1c7c2f28a970a7a14e427489f72af2094cb2883491552116c5788a3513822a0c69d92590d361a748468b31117a0e1c087804c93ef189430e89eb2a76197c2bc80ef01f2025c58d954a8aa71b2c41285532ca213a411a8ec51c2a3d7439186a502ba21fc73d8c0b08a6197c4fb960488a703eca4584530a05302e95b911b2b12302c6074e15904a1b2c36886cf046a2ceca7f96e3002e59049bf80230e46383e28a85e51c1e59422a9d0271d8a1b2c11a85531eba1a942748e14a04f209436590272c1d3d764d48ab71576287454e8f5d1515409e11a86cb0d9e14ac4f586d1104a3b142a98ff70af2409c3128d7f01de03e469b807b0ede3ee4aac958ca04f1f6c98a8a3304f240f22a9c6d10d9e1b2c3528b3b29fe5b8c00b964126fe28cc81e8f2f12b224a401b80230e4614546ec83a906825bd42f28d0d016e065c34d870720de1edc37781e10aa53b1611a887510ae216c58d81a1034e46e433f4e158e46057457d907f1736303c5508ad1151e29ec62085e51f6a116c2028539247e567c1b04c0f8e4614546ec906f189614e438380c3022e16d496a4be98e3a25e63918ab68ebf11945aa4553a5925ad211ac829104a08d42a9946317d2224c70a875f0cf219f4b2895f90b421884ac9865e8ebf08d44128a83104a08d42a98c0f28c62fa470a8a97112640540518af10cf225e4a718dad0b861d7c8b44e15904a224c80a84811c0f221c3ea965a98cb2bc4b7e916897d308d44128aa9181e2bc42a9867920f65944b7e8be8981f08d42a98825091e222c4149462916b0ccc11682868963578c4e28a3915aa2aec5738aab150a2a643918515181a1c343e192e0851f0e3c893423d847a48c44e28a3915aa2aec5738aab150a1f048cc8515068231946e4423d847a366c56790a1156908f656a9561157508d64148825051e028c45a85530cfa19e411a823d11264f0c4bc95f91b5a55ec61a862109620cdc25a865f00b2053a4bcc5530cfa2094b2889791126408433e88870faa067411886250c3a05b40c3814b2b5108f62a9867920f608f247ccaab150a2a6422d9366847b209414790212ca208d431280d31afe) (ReplayFast.packedGroup 6 0x1bea7aecf3728b22094365817710fa586411a86d10c4a5a54069953b03e2158c7d78f5d0906373468583b9065621d42674f5dad124d7c74d919c9e6f261443e4dcd89ca3a9a6bfc77114a62f845534b978b32164c374487d846a05dc4128d7f267e2e5c27485012bf24ecc31081710a9a153c03d97330d962094694935f079e4f44a3a93e11b8e1dbc42f885708060b4c16b82cd10fa3e841858287046e532c5204dc795f21be25cbc82502ee02d400f86cf0d4a14bc31280d32a7616142c485a31b8e5164304907f172e5c446f3907f28da104450a8dcc9bcf1ca45404dcda8da10441cb8f7928e92e5eaa2802d1046136478a84f9125624bc6e68b9728da1a744648413084229ca6e6d3eb14024e545424dc79a52373442f4d7f846a1b444128d7f09d24ecc74c92091bba217cb994d7f8d9e05dc12c85f1046a209430e8625242a1954a9d81a71bba158c2c284e510be51646858875110635fc195961a9aff371c6bf4d0b8e8e01542ad425980ee140490a42358da21b3c36586a502ee08d4b71801700324dfc01189870e521dc408482110df213a468596190c4a490406983a3021e47546ea8cf1026607a471b8a3304b230241dc972c9a1713a436886cf002e05dc312921500ee5d1211ac6d10d9e121c6f3823524ca5cf41fc829927fd08d641286cb02ee58646859459046a121c36886a50cc601dc28081f10c4a034c57c8f151e6e2c54216867707f216ac17b85d7098e0e3c1dc8f5d15c62b3c5288ae714d247fc3fc810f23d53d762dd8aed0f5a42ca79bcaf926be4c4c2dd919c9bcf342c2438de71e6e4d447bd817b07f53cde0bb80770a024854312817b01a60fec2018f371eb93dee0bb86cf0da24d44b9e809709fa1894ba292149ef341ac1b182c1191d3d7653f8a811bfe2a1279bc39725e5388607790649bcf20946859459090e05dc6f38e21297a444a710caf902f605cc6c992149bcf01dc280911302f64852685d547046b1e846ee8235130b21d4867455384a64d22245c7ad165a1fd415d9218846b1b443678177046a114c2c2934f25025cf404b44538a02168cb63867e846b007c27e921482ef08d422981770f9e30b42a94177904a122c4c28ab908a620a4a498ad302ee1eac8504177846a122c22992bb104a19f40bb89bb0cf215e40b6807b053e027441496510136342c0ce81cd2a92221c59b932305aa0b6445284c7194e0f149fc4985904a122c55c8aeb0bca1c7c4148ad30a2a114c68588250916261455c45538aa6342e2458235104a2cec605d64d1cba59625f3cabb17ce2b524d4c9a91515122e229823509161f3c6058c2da57619e433e857902da3914aa44c0b8916302c2a9c4530aa5302e11a845317071f3c58bd58126c5122e414848a93ef043c1d190eb1e6d27ae4819218930b261429c448b904a114c6168829091514ae2f2959d23a24efc7d5870705c6317c2898bf489172c5c7ae848b0f5614ac5c187ab17d227ac8508ad093d7179486049a9a1422a3a295cabb21422b52245cb17135220942458f5d08a627dc11a8f63090a379c2958a771c422a2a295cbe902ba41fc2958d0b1c422a0453d899d0bca425c28a853909d227ac4ce89d914f6302c04a81f91916208a710d1690ede1d9495d867d0af25522685cbe920fe14ac5478a9514e614542f283970a7213a46854de797d23d8c83f852b150a565427483971a1727ac33c867d20d6189430e8c0b0af206740b684030fbe03fc0a5954905aa131a4d4cb190469122e4148453162e3d7411a848b17d21eac3a6866302ba342c4d48ab715762a7453b8a8b212e4b5c2028c67212a0d0c5eb89090cfa5c9c0ad959a9a172c5c2458be902ba3de40d587ab1ef6379c68590a11c41379e4d089dd151e2a545398a891bce1f943578e551a2d3dee58b8f5d09162fa43d58c0d15a93de64fb8b171eba08d424587d91ec74c54797903d226a45a2245cb171eba209445289f708a6221c91b848a9ebb114c11a848f0cfa4aec33c85530af2369e0b68b1b10e6552258bc453046a4d8c03c8b17090210bcb904b17846a27dc5f48b170f561f6472e882927052c5e412823508a64d8c70a88a500ea599c443861105aa0b642448da72e7a1d148078a1f05022c5a70ac79b2c412e0e55b8a772aa62a2a4fbc23508a6026c59d8552930b13a41184553a92608c2229c4530d9e20942a98db5130a2bac051973e930b20942a98ab90bca1c7c11a8db516762a5c3658ad30a2a114c9ea8af10a72554c27496511505154e11a8453104a1b2c36886cf0aa61f3c05188932e7e3bfcb20937f066e1c8c28a8caf2e59154e36586d10d9e1a945f4815d0aa65b8c00b964100324dfc6068929004614546ec906f1705154e2a989f70d96114c11a8b3b1a521f6c5f488250da21b3cb2884e91cf6486caa7898501ea188432f83bb28320dc2707c0fd29492e0e3db904493ef1a94365882508a60b7c11a8b3b1a52154c7079651092a2fa44fb815d09d22e0c4d889ed15a23d8c84a85e5211a1bbc29c853f1662144c45e8b0720a606c402682531ef52e0e5f48b829c1f2fa45478e0f1529371627496508aa71b2c5f484530da21b3c35282350aa634a470a96e3262a005cb20801926fe40f47978f63212a2564494803700463764625906f1b8a303270ac2350fb60b7c22986cb0aa634a424a86d10d9e))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b3c5dc87db012e553c4ddc76f1b8d0cfe36886cf167653fc6da95691e5d0bf641286cb02ee08d450986d10d9e13a49ea833f21c246c41e791190c42153c4dd87db05fa3a1c5195119a472217c3b79118937713f427491cf15d626ecaa791e18ede36428e7d07f15f6473c9bf924126ba2d1a8e7c097213e553a8d8ca1321c205dc2a68621247245b643a885aa23332444e750e182ee08d427e86d10d9e1b2c32a93931636215c081887909c2553c02050d1ac9a397400b5053a0fe2bb44e28a3915322b5452b8a8513ee3eac1d79282a05b40b47b1cad514ae2a141d794ca96bb0f3c13f4a1396ba08d40bb882516324aec33c867d0af23ebc7b196192d2a5adc7b3862500f6034c8298a1304620254115829f025e14b49fc820f2b9e156c11b827124c650ac3d593bf139d284e11a882502f25c94b2c84811425414e04d8b3b02f93d8e5ae8c1c9b9b27dc84b4bf1a4b22bec5414bb98da21b3c7b14b5d97722fc4365823502ee2d74b0c96952d6e1894a9d85810af23ebc6e6807b0da21b3c11a8177104a342c7bc8a1f00323cbc807820522d93de604b829b2a5d3ade83f8a8113b2290c5398a8514f6425c5a3846f13ed281e03b8075140e1ea42c0956c96bb2ee45f886d10d9e05dc412861d0caa2d746da8f2f262a40f49208eb506863de25aec88310ea08d43ed86cb17721894a9d8dcd1f5e15e42c080d302ee187432a8bf10da21b3c352882515f2342c5ae827901e60cac75b807b099a0b6caac4de1872e0e8c5214b5d8c3a19543128187242a025c03a8b5d2a9d2ee636886cf0d961a9411a8825167653fc6da96e3002e4dfc4ac8929046a2ceca7f81771bc22ee4b0c8d3f074649026f0c235167635fe0bb83971a7f1874312865501a649046788dd523aa180426e8e370a36077c5aa4bf18d9608d40bb88250c3a189432a833f2a7615e45f8969516365c6a5f8c0d327aa1a9457c827984f2273e54b8aa9139e2b4a13ccf1520fe2bec5cd93c12dfe2fc413c91dd1542291c6ea851b16c233c428c90d120c12fc65218a7b204e29d219fc87504e909660a18558846b05dc41282591bc20cfc575823509d2140457c8bf11a7e2bc211ac825067e2bac57287ad04b208d46f08a971afe5b14578501f9c02131a6bfc82502ee5a8c52a85551ece2aa45f08ad2867f20940bb833f04b237842808bf109d25cca5f8d5f917e10cfe4128d7f28b209640bb8de12d4608d433c867d2d6e08c41748f670c4a158c7d7809d2526221c452905328da100c19f901f1a150cfe1dc911906da08a419f505395ce3a6c5764d7f82ee3784b51835304b208d4412867d0aaa08c47b386250cf25adcb8481ab01a6158c9af8af927824674a5b8d7f20a61bec3ad82110512438412993f926920cfc88550e18eb60bb40fe82b5044a5bfc74d87c111fe28c45fa50538ea646726f0c259104a37849cd882504b2378454b8a83046a19f42aa815b15521014a9a94a29bc3414c6f084e9104a5cca829c1771bc20964afc84e9046a209433e85550c4219e4b848c830a9e15346d6962f013a01d40be801d079e0944a3a937722363214afa4de1846a30761368176886b0f1460e433f80ee15d404a817c84db50f4653425984b208d4412826d15d610d4274843102ee140441285552c3258d45548a551eba20a419f4435904a09b45728aeb04b208d4829882502ee5a8c52a85551ece1894554833f95a6034c813426d84b208d421a8de10f4205dc2809265296658d48d9829d04560fe416e9267090209b419f4de184b210d4274909f17e510d687087a1104a08d412c81772d4619e433e96b71f5e05e46f08079086a46ccb2591b10b0a0a7411585c924ce0b74685826d84da558a8d9d511239d378633e81790cf23ebc2b1862502ee3d9cb5b94592d4620943ef8571243a342c6f08019049608a4a88820e9bc359846f08e9b00454386412823504b22be40bb96a306a60f54297867d0aaa10e45f98f670c4a19e40bc935f0ede589c16782d901a6158c15883f92692121c129964b233a438437d81f9044a23fc48289091182014489a8ad12bf6294a89ac7ad25620a4c3ac50e197e619e4b5b85a32361414e90b8af0996312240bc910c84b308d433e8173169205dc412921509d22be4aa2882502ee2d2433e8173242a2be42748259269e32c2813c1e907364752509d37f248228cc1d18a129ef30ebc8354ef795da2a042088a9487b30f645a34d29a90e0fea218caf115f234fa11ac43104692fc6b8d89859eba1e921d3c1df1f3908d61d38235104a2b9457587710c4a3de44128ae515f236d451a8663090e26142dd8af0874f0e9c218c4e9104a08d45728aeb0ee2371a1d3c825046a2a0c218939b104a2a5c1a181772a561894694865501a62aa452a8405074e0d82218c825046a2b94813882515d63bdc41287711b6a121c5f8843102ed3bde4128ef715e110c6218921497e32fc494082890ac61d6a813c17710ea3dea5b5cbe316d645f211ac87f0469404e932973c9f4316dc8be4f7ba19e215c42d845305b61e9243ed45929ed08d636886cf046a21f4b7180170032008c4c387710e521be427486251ef34384a9d4f37adb23baa43ec177104a21f479b96b701ea13a428093b302e201ecb998f5dae36442c9984f37846a3cdc412945910fa1b447ae95f9276648241b9821115f2) (ReplayFast.packedGroup 6 0x30cc40a83350f4d0b4e4128235067e19f40ad82d309d200f4810843085a705dc19f84fd046a00f481082d329c61f5c3ea8681169205e44e942d5969220a409342d3846a05dc19f84e9104a00f481080a30cf219f46d685c90bd620a42c2818705a6116416a8a8315a6295492c8f4685ab2beca4a87171d2a1bf453f919d06b23fea169d63529660a7401e817707f20b6c16982d48b0b19542af80532826461c38b940a899f58aca5144578caa439a19fcc1d046b05dc01e86cf0da208d400b87d7099e36c422b850127664a04b02817100f60ca419f8ec68a9b014c14043cd8b0a0f3222bc03d0d9e1b4411a801702ee133c28093b302e201ec19484571b621f5cb0285470a9a3b8a2c2cd372e29133e11a96b7007a1b3c3688235002e1f5c00f882508ae133c449832f014638ac2c28ff6899f1b3c11a86d1002e115c41286cb02ee08d4710803d2042189406987a888af007c01e902102ee05ec940848707f616142f685a3177e39a211ac6d10d9e00f48108825099e13a422b84cf046a1b3c36881770a0213f404b90132bf236c401e9021104a4eccb0c8e9924125814282912506de151c1148bbf07a5133e11a86d10d9e133cb7180191252256436786d102ee5a8c92086cb26fe20946da86a5074634fa267c2352d2a1b440bb96a303e200f4312861111260cbc24184cf06d21332308c2350c4a034c0bb96a30d962094352803d2042198c30887a9aa760f6e2b183d9939e4d7c8ce931327821de464c92c30eb62a8452383db07b1184606984870c2219de5698aa9204e2952308d35f233a4c4c2ddcf1504f31c5c2dd42358da21b3c01e9021104a08d4274827908af36d4797871729050f365418e7514d909e601e87d7046a36c40bb85012042209413c8893065e120c051881d102e151c3d38b1d2c0909e611a93b302b605dc27e8097007a13a4412902104f20f34218cff520fe23e4a84871719223a544238eca879b4ecc0c3803d0fae05dc36886cf20425cf40b9861108ae0ca416acec70c4109e611a93b302ee13f404b8db10caa58140bb8655007a1f5c36886cf0d96408441284872e7a05cc151861108ae44bcaa681030652092c40c83cd0a96346211ac6d10d9e1a9401e902102ee209411a8db52dc63cbc00c89870032403c023903d0ef245244b787410ab6175c42584031d6a106c3778a3303b2224c19b8c56846b00f436586a5204205dc412861d242a189432a80d32472067c884823511260cbc2419204846b03fc5418c65152d03fe38b8278807b05dc5098501007a10c411a80ff05aa26ec19f87a885ab007485e82d4886320940bb8a1301fe00f428084fd046a397c2188677140e1eac4418e5d012a40a414f822b041e4fe411b95cf01265a249df8a9715e24cbc5544883942600f407f8677104a05dc11a84fd0a0210c472f84e91105281e509803d01fe19dc11a817709fa14042188e5f09d220944418e5d012a40a4414812f00ea0a7c1158b3706da0dcc10793f90c3609c42704883ab6e596233bc23502ee13f428084311cbe026c59d87db012e553c3d482d90a0a19f2218c177104a1554b8d910b2c322c6c8d180fd024b0dcc1b7822907a503fe01e81771426140411a86cb0d9e1b4407f80f5002e1f6c99f812501a219dc0b8807b1dae0cfe16d82d91a4d0b5607a817727aa5c6c885933f03ea50d458d40ff8da21b3c01e8177142613f42748235104a03fc16a956b1b690b5611a8177142613f4280803d01fe1b4436788250fb6025caa787a905aa0b6c16c8a0710ea220c93196191ef20dcc0f884cd1a4503fe43a9250807b209450984e902ee0cfc07f8235007a10c4280909f1377392433e433f81fe00f40bb8a130a0208d433e81711636392217ec73114d503fe50984e902ee08d4367803d0da2005c59d80ff104a1b2c17e8af908621a943ed801d067e120c274833f19225bcc4dd839715021e0c54249bb89d2324437e82c304225bfc5ca89bb1e2a0b7c2978eb704422ee41958bed046e40b47b187090e1a167414587830b7e33745294bed8a0213f4192830b050254fc82c4bb994de1e0c53549bb952a559c54c433fad1232443c1967285fb05dc99f803c81ff08d4367803d0da2005c59d86cb0d4a00745098177104a4f5499f82fd20fe13a457d8c910ede217c081840301fe0cfc2a78bec867f2a0452192a914e903fe1e780ff05fb2a0c54b8a551552116c7f440ff95f632443b7885f08064ccc17c92351772557a01ec23505fa397c412817714260bf428084fd09d208d419f89bb1cba025481480750862369c07f88290079369e11a8177142613f44dd8095067e397417e882510523a1a218c43115d500f62809029056204bc0d58af909d2369c3d58709046e00f48298dcd223241662a786209b9b00f483f8ebf20b22e6c1208a65141a29046e68a6aa233089c870c28105060cc41e75029ab3219f2743c12f15f2140427486552726138403d80532052369c3d58e8701a6320a743cee120fe57f437e836120a210449f74da7a13e3ee24ddc33f104a05dc50984fd09d208d4b068019054a1f6c4dd8766867f05dc50982fd0a0213f411a848f0cfa369c19f4bb99b4a56241108a4117c2297a19fc2fd0cfa284c0bb850109d208d4412833f034226ec42f433f80f638540be42fd904a08d450984e902ee13f417e833f0da2)) (q (ReplayFast.packedGroup 6 0x198c01e86a50d960494297817685a7146c28c930e83eb33cc82a8bc11e2a07d2138cb570c6505de16f8af9046a51e478a817714f229fc4ec899d1fb643fc53a8a7314f60f843848fab13c248ec18c895b229905de78a8177158626e44fa8acf154a2a4ca208fad075210141a1914706c105de78a81770212321413889ed151e2a84a0e834307523dba138c5f5215233ccb6a8115164508d678a82df04622b144fc89bd28662b445718aa715023eb477e8b891a8e464c62f42319e2a08c453c8a7f13b226747ed90ff14ea29ec1f087091f562784383923b0a3633cc18c922d12b6317c0898b2a84633c541188ac3137227d45678fad0bea4154679912b0a363bf428c8c5f2812044c87b8b2a84633c540f9817683eb2cb428d8c1083e71dc46428d47193e491c278817d28a22a845a990b32476177462f89350a3905f6084821b0ee2491c64f8d47190a0f542fa90a920aa33cca0e8fad1646317c0898909127e3f5c14987b102a105de4f48abf153e32143d6960682e3314455b415d90b642dc42b41518eb23e8437c41258d961a9401e8875024a4f74a4f94630682506c6698dca824b216c42b84030ede5caca318af902ba50ecb7f945f240203fca0e8dc681ff2afc562913b155d00f609280ff104a05dc01e817d2e621f3c58c867d185a59640a896191c0205c444993651752221cb968459090253741a4931482e305f407f803d0f9e30b40928b1902ee0544b0c92412972006495d88252cb2011c414937f20423cbc4ac80371252028c51983b505a607a40b89315100a4b0c84a903f0d364c34598845d205d05c60bb81512c3205f407f803d024a2c6495d88290cfa5cc49b1817307b2034c0f9415182fa2c64412812501fe00f43e78c2d20423cbc00c80a329724aec81e81511126221c22c84812c864c54a24927282a305f458c812501fe00f43e78c2d207a4084797867d02b6054498a935d180505460be80ff170600f2092c0ff007a05f43e790151676026c0bb9731104a4aec33e947102a25864118862103ea05c40d08125012d05460a880ff0cfa056c0be803d202a2cec8108825152e2bc4554845b099d05460bb8151007a03fc33e817d25761f3c59d84e9013651c4b98862103ea05c404b909f2eb105460be8b3b013608c407fc825007a028c0be86a50d961b3c36880ff02a236d4b71801700324dfc4948959007a20940bb80a302a21f3cb988235207a586492083a319e2375441085ff0c02146c71b8b4716aa11642379725262908d601e88250146224c6bf84e90e2e324437e876f044249ccb964151807a224c0bb97310f9e0cbc2418271103a481431285470c4103fe36886cf0d961a944128177007a028c0be87cf204203fc11a8db52dc63fb479780191466403c75382d3248203ec32a8fe702a10b4e00c900f076a33e40f486ef0bae156c93f84e919221dbc4238ec7061a12a211ac17d167603fc4128177007a028cb9887cf2042586443a827101fa5a543108547102a36fc3b783d306de37e4a6241f59c8a01ec1948ec681ff07d40bb80ff09fa13a4412803d20421b4436786cb0d4a36d481e80171e5e00649bf83410e2e24a401b895919221bf43c6878f04365b7441141f5807a05dc41280a302fa5cc43e7887504e24e4c01e817d0f9e05dcb988825014621d41389021046a113c07f84fd0da207d41e782d3012e5d643b783cd1b7e0cb4125854b050909c6722807b0652205a11ac17701fe13f427486d10d9e1b2c3528825007a05f43a690210cc60fdc59d94ff21a2260c797937f146624a401b895906822bec20d8c9106c248043c6878f20da408c10d8c5f127e2cac645967a81ff08d436586a5104a09c431280d301fe273a169c171209909c6a1e8176846b1b4436786a5104a05dc01e80a302fa2ceca7f90d12dc628cc80780470ab615742eb865518f649020a2c4cd028a13220bec03d204205dc41280a3046a05f41388501086109c611a803d02fa224c0bb82d32d4620a4b4a8825014619e433e8e0104e20ba416e936521ad0b762f685a3243a207c2ad833700a909c60bb96a3007a224c80a8481085a05e46028887099a592c02a87d5100220ea0f9c177104a499425796eb19620dbc116822b02f607cc1e980410086484a0bec2d3046a20940bb803d014619e433e961905ba09c4afc86210a9e57e46d6809d02ee140401e882502fa0f4c1b789ff241105f66d6809f013a05f40b89429045214120bec07b02fa08b4199801d24e909c641282d302ee08d433c82dd1b5a172401e85eb0a02028ca59963524ca08ac1b9836d2692186c2af82712c3d0b7616981772c3208d433e8679104a00f481086251ece034c16e87d70faa0f6c1ecc1790b090b76169862501a605dc7b382350cf2158cb0c8825007a40841ec823505a60f5431280d302ee3d9cb4a96b72c3219e42b18353104a00f405190210c2217acaaa85710b9202642ad807b24ca07e4115829d00aa0ac49f2833305ba094c1c7876f0cee4c4c8ce96c50eb61c5c3e18293253633d448646118cfa05e431280d302ee3d9cb0c8611090e1612308c67d02f2189406981771ece5adcb0c8679007a16148d9833f24ca01542f6921d0ab516169208a33204e4dfa19fd51123660cb4b1d96bf24c90b4e11a882502ee00f40519021067e140416984318cf2224ca718dad0bd6) (ReplayFast.packedGroup 6 0x22bc4bd46118cc600f435286cb024a2cec13583f78e9a16eca1085f50b0a1f9c16f861107ee00fc28d851917823c54987461193ba285454c95c107ee146c28a898b2d421ba445c8b9724ed16ee55f8a9f15922a342059577073a0d2497c82b907ce0fa476c820120222de22a3c2df09620fdc01f94210bea146c28c85470b0b324c544454797823c549878bc1152a2a64ae0923b13165a843748b971f3a151c845454f824a1ffc57c854f007a1a940928b3b0d963c5416f85710b0a336455045858b0a00f435286cb05be049459d826b1e2a15c42dd89bd15a254c428d8519073a0d249e545bb807a1a9436582df024a2cec1358f150ae21f6c30889b124760e7422d89df1db2091c5178a7b1bae1dbc2dd4611807a1a9436582df024a2cec1358f150ae22f0401f82d28b0b00f435286cb05be049459d826b1e2a15c4ac39055136227b4550839d08b6277c76c923b048e161438392a10b771bec6c88da9172e4e1a2c2c34908b60e747da91cd17a21edc3834571a85a268454786310c66045408b8cff0696334a2a7c12516761b2c01e826b05be1a94258cabf158a2bf454681f5953e27a451089ad2aee0e741a48ed9070e091c08a811719fe1c1c31887b70bfe4c3a092c03d0062049424186cf0d9600f40fa826b065a4fd43eb8893065e028c715881726a22c74b1992b483eb1b2c09284830d4a07d42588c3d0fae224c19780a315aa10c640b881d0ede175c21844b1807a1b2c0fa8abf159e049424a82df0cc62b44a28871d165a4f843b88109216613c43fa875504aa0ad42ee8b092a6d07d601e812509060b7c35281f5187a1f5c449832f0146205c40e876f0bae12c42fa8bc119e6415478a8ca9104512c6564843190961bbc2018f6083eb00f4092849505be1a9411e843103ea27e47b88aed15f217d46e98ce1171233cc2a586ea83eb12540fa89f5216a338467990550dd604ac28d81af274507d638e81f48863049401e86cb065a304c09286a505be08f457c8cf31e2a41542fa90a917822e2477e83cd0d32340c670432d911a2fba11ec495007a08665618ac515fa1eb43b88109190a1fd459691fb05760954687831c824b209409286cb007a028c11e821904d610c4a10803d157e2a3c550939f14f641fc202845b188a537452693b500a6319c91f832d235110c6365803d04321a9433184b108620fdc6798f150a362f0401f82df29321a5c4c586eb109a2e5c2a38dd319c2152e0d7812b11f5151e34b923b2d422fd420e8c5e886326b451089e915862a7c5468ac90816374c96187810efe317c28288230c620d441a784308a0b2f5c410860119160a44b7844b18d9600f410c826b024a0b7c352939f05d217d425889b9145a2a945498a7f19e6116c08a8c5a896300f435281250d960864135939f05d217d411e852f0fce3c542588a891dd629d2258d0550a32146c2fa90a917820b7c258930f14e512c691d84b085d31f9c4d689e915862a7c5468a790686208c1a183a9080a0d8463387171dbe351c79b960312260ba210cc125007a4d2c10c8ae5158e32f45784219824a4d2c24386cb0cc6086413cca25159e09e456a4219807a04949a5823d0a5e1f9c3528663090e133c2fa82df1782415467990a91e2a08642dd8aa5216a48ec38b96e1225a4e4210cc2df15ce2aac91d8717193e1c5c28d8115022e2c1c67f8b310efa0862267ca21158609e456444b18e2e327c6a380691662254c58385e7135510c628c8b2a85d307a46d1423d807a1b2c092823d273e0ba4a108663007a1a943658125047a4e7c174826b086217d462594aa886326b45108abf15862a7c5468aaf1592102c3918dd90a2a1c1c6e9884b2b0a1d443c0882107da42fc84742e9807a049411e939f0d960b7c35282e9136227b45508ab12afe2b5442686eb083a078492742e985d208f41ea803d024a4e7c1a986cb0fce1a942fa8bc128be4154a938f150d2e262c6e9884d10921ba46708b971e0e1e04728933c85d300f436586a5086108f6365803d05be08f413584cf05d25d1c34b84b085d308f409280a30fae1b3c4458eff065a0ba2267c9ad14422afc5618a9f151a2abcb098a78847b04949a59187007a04949a586a50d9610c411e967519fa55fa218cac7135a288455f8ac3153e2abc39185150e0e1c34625906f0f820f621fbd05528410ca65618c9915910ba601e82e906521b2c83f93b119a627cc53d4329952e2a2c8288ce285d32a7c5468a791dbe298a092c8250652049401e86cb158e2b941358cbd05d22bc21edd57f18b22b521ecc60110420e743af93ca86531b2c01e86a515f23c5419489b1157e2b3c568945115424f841e7d60924762d4c8598fab0ee213c42ee87f50a3a0c649c64329807a1a9457c8f15024a0d4c16f82dd0bea2f0482a8cf321520ca45718aa524762e2477e83cd8a32045c08a96b519fe1e1c10cc2190df50ca657c803d0d9604941a982dd065232f457682e918250ca657c803d0d4a04941a981f505b90ba621c916c85bb2b0c54f8ac50ee2042464287ad165a47ec67687f512b624cc18c890681ff3c54a2f8b9501fe17d482a8cf317124c6c28c9582824b00f4365812515ca2a0c554826b15f20f5401e8ac70d4a1b2c569923b0bea0b7c331863102a32bac3b887ad146a27049148d47193e002403488cd129224441498150824b))) (q (q (ReplayFast.packedGroup 6 0xb1472d43038eb203fc0928b3b05be2be418184950cba2b9c8d68ae28cbb197465e8aec8607121c45288870f560c0c1fc840310762aac553928b154920ee16f89e10bea2e248548bc1073a1844b5288d50ebf4914411475981fe121c59d803d0cc6133a368ccff070318d41c0870c8c231acc8c84219958628844d68ac515fa1dcc3d68c59295e3a6c3fa87f313c21a6c34e82bd0b5e336a0a8d1bd293103fe31386d1024a205c07f8151152903fe01e8627043217d4368826b024a205c57c90a9025e03fc16f809f0c224f54544944717122a740a6875885a71acc2fa862f022a1c341698b548eb30d2450c8bc10bea29d457d96d3160e41848c446119ac618446528aa48c23189c01e826b17820b7c30846d1824a205c07f821905be2cec3d386cf15522a9c57c83cc8d9f10cc8d943cd8bea2f048548b890cba28b453f883b1f5a18cc1e686308cbb2f04308c7ad165a05de85781090ee2327c0fd87f504aa0aec18e8b2f122a3eb4480822482a300f488140ff8432189c01e80ff04d617d416f8663178242a40a88a31152a0e741a48dc10ae209c43184151807a189c07f826b15f2054405580a9215e28543fc839d08b64a820a8c66305be00f4313821901fe09ac0a8874d0bea42a45e081770d661abc45c88d5129215c42b7414d807a19e47d784510b0215e4296910b0f52155c32e8149029a0dba2b8c6af08b64c3c00586ce8adf2f042fa86271dfa52b489b83e18696491467f82d389e215ba0bbc2df007a189c10c826b0bea42a45e0817684e72f043688b0682ef18c4169857082a300f431380ff182600f431382190bea03fc1358af921520b7c5c48151145a2a4c77e81770d662c1c5e084950eae116c3ac4177945a17d48548bc105be48ec3084151843217d401e862701fe09ac57c8663092a2e248548bc105be1eb4857815106a605dc359808d117224144a4875f04e61dc424541778f5a42bc5a98b2d178209c20a8c62715f21eb485785330bea2e248548bc105be05dc35988b9160e25243af96d314e503fe10c82df024a198c59d80ff15ca1e9c5418aeb146a27f44e085f515f2054435986af07c105461ea85f50c622be4b6a8150846b3ba468b40ff8432121c59d84950bea00f416f866315f22f0485482350f560c0c93780ff17120c2c41dc5f5145a2b8c53f86b307c35b4c583430b892a2bec5e085f5215227845c486b307c228c454088d5248a0c2a1f0c6b3092a2bec2fa90a9215e02345838905215e17d45e094811c3608f608496d32d5e089211ac5f521522f0459d8487092a049401e8663169246cc2018439087a10ec33e951115f64c840ad96a5012e07e407f86b3047a08d4540834106173eb4b2e423da44629fa11ac2df16a62cb43178cff046e4724185830d07c103fe31380ff0a5e08d210cc03d05be2b1c11e8a9f27aa30f410c423d824a08f440bc88b091d20164f0930e8ebf1eb45a989e10c5231b441182912e2508f601e8ac715fa1d7c5468125025e125411e86af14420b7c4f486b311aa22fc4d68627013e466cabb839d13be2f849878f97009a134c64a852d155e014c400c6790f533ebc9d0475f85be00f40928b3b090e1d7c17447a7887246ca174cac3158a1eb45638afd092a27a451082dd0ee2581c648423d807a2b1c16f82e9153e4f5461e823c85d31e9c01e8ac70c4e0b7c24a84b1007a4e7c3ff82e88f4f00f456382df024a2cec243875f0f4e08f454f47a7807a2b1c09284870ebe2bf45628b3b15861eb438384870ebe2b1451089ad158e2cb4138c5190a360f64138475f8fae222c44347598bea3bf4368d1730da11b3e35786b30bea0e745e090a922e65c044658b0717ea23d40b386cf06923b641f28be10ea2317a1f2c40709420acc1f247519196238c03386950c2a22b407281fb18cd1b46b80922d1662101c25046cf952a1ca477e8b312d5e1e1c37d46cb880e2cc22a3c31b2e75049641286d10d9e049400c96e3002e1b2c9bf803d0d4a36d42a38f2f2e8200f485d8019002e011c4ac8929006e01042a78023014617d467e86132c8213a47ab855a8a9f338467990550dd6063c1e64547824a36d4422803d0d9e1b4485d86cb26fe0064b71801712b224a401b85f50d4a151c011939f207a0e5c1a096d519e6045408b87171dfa59749dd4547807a1b3c36890bb0d964dfc00c96e3002e256449480370bea1a9467990550a8e28cc626903d2daa0f322a3d6e30da21b3c00b8019007a42ec4ac89290d964dfc3528cf320aa00dc91d83cd822a146c28c811716aa1c742fa8efd079a1ee438444318bea33e462386151ba6262c42690230dd203942c9841d1e390496412812516761b2c01e854727aa120c3ed82df0d4a153c547957f15aa1d442188ad08ea30d244f689b11ba6212484686e90dd61dbc7ce876708de06b414483ee8a9f153c0928b3b0a8e4f54352849505be1d442a5c6970bea374c670905519e642a437486eb0b62152a3a8ccd91531184682a85f50e3a2e241e68cf28a9f049459d86cb007a151c9ea849505be1a944d68a2113d22afc5648a8d0a9e08fe11f8ac48a9f00f4092854727aa2b2424187db0d4a10c6449832f014610c211fc3491ba6423484b854f0a362fd408b846f0c6608fc1c6454f8c6e375408b8d431f3a405a2a3c03d0d96153c3528125167609ac30885468cef) (ReplayFast.packedGroup 6 0x3bf451686150c22118c817940911aa250406c82d285631cac5e085f5024a28e457381f50c221c5c64f9657160e2fd441d865d150a0f3404e894b0e2e2b9c51c82d511063e6433e8679056205cc7e543cd81fe0494185d1851e5d08f601e8125153e00f45648ac30cc6133c1948d9b0e2e455c0cc823c85bb2b1451889f9137a2b445538ae315da57b41ce843119a61abc359834d069652bc96f8849083a3fbc3bf88c90492118c3e182dc85d317d477e912d09e222dc46488e3248a0e1c5a3811501c908f62d6803d15862b244f48a21135a198c19487791b361be420e869b169215ec598806918be07e44a48c8b22fa18445b290c30eb5086638e803d011608641ed8ace843300f404587e7114a198c0bb872b178207cc51690b515ce2a943ab95d503ea5a8410c845922e6482c11e87b911aa5024276924525ed08f64f09073263a4bda10cc0ff024a221c1f987e082ef0864564408b824a1554045416985960ab2045c03d011609ac0b4934b15d505a609280ff011600f4135965b15ca16b401e826b15a605a43f3803d158e17d43088af915062aa401e8ac70f5a27f43b886fb0422477c0698ce10d320ba20b4c7e715f22b4c01e8ac70bea5b5413583d50cc618441a087e70bea28d44e092292256327c08a80db116e05a4064408b908a00f40458177158626e44fa8a2d159e2a9457187570bea4e7c53f83411f5a07d49a58a931b82310412494e482ef022c01e8177136228944f68abf15a22a849cf839d14f60d046ed934b151e116c6e08eeb239a091c38b8c9f194105de045823d02ee00f4609939f1ac508f60458177047a4d2c57c42dd8e224b3c1c2423dacae4d2c2fa8611178228c4669834d06961b420bbc03d0cc626b44f48a9f158a0e749cf8a7906824d2c546845b1db2277c77584052c2a4734b6f8249063e1414489408b807a022c5618acf02ee07d628d881682ef00f4561871d0cc607d4b1e85f50c2228b44fa817683eb00f456185f50c2228b44fa86630f7205de58388d5128217d451689f51372208c89b8efd07c1022e3f3803d02ee022c4f68abf151e2a84a288a2f0692116c38e94dd1c363f7a045c08b0e3a1cac0f9c7ad215e17d45c48b2d178218441248b0712021dc408496d30915022e3f389ad144227a45468a9f15fa1eb4402808b0d5e07d20bbc03d01fe04940bb8abf0e3a2cb412482310b5a07cc38e8b530fce4f843b88109251213c4245851d127624120f9caa10fce514401e8abf073a27b4512866303e508c68c2937e82fb0c643bb87f482ef1c7411883530fce00f416e872b178205f43d68b2d049205da0bec03d06a61f9c16e8bc10bea198c42287ad16a62cb45c490af04e20e745ad8e1b049205f4817890104790ba68578bc10fea1fcc8ba922c846300f43f38af905d208c449283cc846300f433187ad0fce1dc494487f506260c2c118417dae0245cc1ea8109193e1f5c6d480870d6605f49cb42e98fce2be454f82e9124b1eb4b1e48f997ea2cac08a91f4902f1abc82a42738692116c2fa8e2f200609ca3ebc1091b521ca43b89247193e5c042fa91730fae2cc43d99003160d1f5e3b890b313461fd23d3c45b15251cae01f803b006a27b21fbc3f715250c9627a8ce30c2e084406991de85fb0c9417e8aea864b1cb43948a6c854b0a944bc8aea854b1ca43958ab884f313d455c40ff904a03fc6d9812504f20a9401e8325202a03fc41494208d9f48641c24325807a0a9407f88292afe2b54181cd3315a10a96414812504f2205c18180ff0fb600f457c8abf15a22a3c9ea8aa1073a116c1a48385054a1b3c11b94dd14ca1e9c19247a988a23ebc3d491e90aad1e9e43b848e864b1f6c33c83250af2550a367d2bb012d0a9622d839d144a26c404d809f054a553c991876f030a364437d84f71b5228bc4f588c8860720a418143f7a5122a2a181c27901fe2a3c5678ad10e3a00f455f945113da26c433183491c3644dc41185f9115e250c568871d28a252dc85985af2a6d09e607f86631676121c181882904f10f9656783db15a10c0e41481250f4e1b3c57d830301fe205c59d82df0cc628944f68acf14f62a84568945103e70d046ed871d0ee24a248598d1503e61b847e94303807a382407fc03d0c4e03fc181826b158e2cec5788cbd15c90cfe81a83e4860704941818627007a03fc16f88630cc60cfc3eb87e7202a05443a683f711f2241e38b85f50b0a262c27884f709ea1a5c67085f521521acc3578bc1177a44b450a916f117223541ce80d912920b4e92282d3208123e651c89c514022a6455586af0d661c5c8fc88048faf0cfc181803d01fe355431391ad18250cfe09283030c4e00f407f866315922a3419f9015153e46f4abb840b07ee1d661ce924c867f00f41818a8d01fe2b2404d8125158a1e0c6a8884b22d20844201892514f10c0e07f875906061c5c59d8125202a1f9c2fa862705be00f4b7f8b89067e28b4aea90b515ce2a9427a84f72d4244b445c940912a6079cb87433f824a405419f8cbd15550cfe65e85f517125bfc5e08487024a1f5c04d82d50fce2d2459d82df1472184464f88b9160e2fd44a9865d10762a144418f990cf250fc19f8a6e9107327c51c8bc10bea184c67084f501a64dd42f386f103b2079c0f48c5f14ae50fc53783bf1c6520ee64f8d4721f519765e0917118be)) (q (ReplayFast.packedGroup 6 0xf4451448b836206bc1c343db8bca34343f986ef03261dd43bb8f8a879f1a9401e90ab079e1a9401e950b07b612543528bcb15f200f45028ae911222b2ca878ef90ee214bc38381f3021242cc2ee92b128ae1fd427882bb063a379428e43db8d4a00f4a85965f0c122be4352803d15d20f6c229d50f147a28144e48ad70e0e146c28c94570e12386c8fd8b571256322c3194431807a56e443593e908b210341dc8c091cde49ba206c453163a1e921f9d17d05261d6a1f0c03d0cc656e474788671ba24fa43e287c70ede2c1c37d86f9121625048be875b03fa0ad414943db8d9a1b247fe82df0ee200f451e8a051392321459084e91ece187455e864b0bca13cc52c86ef21661fe40f281df0f620aec59943cf8d4a00f41e794b515e50f3e352803d2a160f6c1f08af90d4a00f41f98627296a1a9401e8acb139228f45748aad28aa543c1e743f3a96a2b2c5028ae903e62b5a1f0c03d11460f848678f7b10b644749a7861d0c4a2d64069867f2e5e192c0c343edab722ba21f2d4f9159509e613c8ac687c300f4451973487b72bd46728ae6874b0e6c52a433f803651ea174c1672b350b762cd859d19d509ce00d80170032261a135ca5f076e291a0bbc789232d054638e9070829b17d41cb93371f5a3bf40fa8611166500f64128829007904965648d331589012654a8a992b8234ca01ec03d02a20124135408bab5e184a024c08b024a397c024412f82ce07f41f640ff935a28844f48abf15922a3485d81ab090a08c457e8ac5212e03fc3db95e881ff0d2470d89e1191623e4595824908da04541c64049807a01240a8808b0e9a03fc331812f1152198c01e80ff01161d340a88049025e0494118814d2afe2b5416a8a8e829b00f402481250116198c07f874d02a204bc118814d02ee09cc34b82d59a66440a139c03d02a201246aa423f8f7258f20bbc177153108c6449958e82ef46b454a414d892a03fc01e89ad144227a455f8ac9151a42ec1a481ab0e2e208c84a814d0e1a1c2431686290f560e34a3b846d112608fa0a6c6010bfe09241238b55191633fc357911111ee1c1c0f585b50ddd04bea10814d0bea16140a6812f073a17d45e0872b03ea18441a4845b1b825c048b983870492091c583811511e20cfc7f7412f9342277450a8a992b824c540d5871719d613dc89681f5237e04bc2318b0717ea2cc432e923b1326241a0a6cac90b762a3454f957708161d62097c5f51342277450a8a992b820e7430a82d513150126092808b1cbe0124092808b02a203fc9bf803d0ffe2b440978a8f069206ac55f89ed144a26c49ea8aa1073a116c6e09233257614b40a68ab10f5219e20a6c7291fe213d42898705267639e42954049807a054404581250ffe4f5433c80ff0b0205dc0d590bd03f204bc296823115f211447d78273154e511c54e855b029a1ea40248afb241e29d2139c663007a0544045812527aa1ffc33c812f0b0214b407f8177035642f40fc823115f21cac3a6839d05ba09cc22d970084e70e740fa8bc104e63b6440282490e0a15c482a42dd8ffe2be433c85810a5a04bc9ea803d152a511c545814d0f52414489f427388b6118c58388d5128215ba118c563135a288454f8a8d073a116c1a48ed91f2e0e1c1248115096233fc357862b1aae137c3d484eb155d05de9ae93152176005c00c8a33069217d40118929006e25641ce871d22e62f846e0838703ea18441248115100a1d441394151811603fc605808b01fe054458c83a482a3022c0928177110205442bf8b510ed905460bb8489007a054407f8f2f002e006c00c974109123cbc01e9157090258fc4c5839d08b245cc2fa8615002e006400d8959006e24a48df82e882ef022c58c8151024a2d24045942701fe006c00c819d0f9e05dc011419dacca37b20bbc03d217646b47974151824a022c13a936310ee4d82045c03d02ee09ac0bb8151011603fc092803d09024fd44498e0682ef00f404581771a722b3a0bbc2310116054401e866302ee06742fa82dd29310f36756830b8412094216ec823197a0d24549419d824a04bc01e8ac9158600f4546889301fe04943bc880714c6212c8b48337080629e433c867d175230d40ce417782ee304c1e694988463054404580ff024a00f424082dd07ca224c44387d504610b76331803d024a022c0a882dd169203fc18583db0902224c44387ab007a0f842168b1507f205cc73792c087c31a5c2fa8ce110465b14426835714fd0f6e34b9032879b1a5c3f385f528b253f4670928b10a607d40ca86112562354427b82c128110c2e24080ff024a280457383cd15da224c44387d506150f3638e81f285bb120455f84c302ee298c4498725163d0b4e1cb8a7a85630e5c540423d9192317c45788f9022a43aa10ccb2b115e317c479828d081a059c1f6415182a2022c578803d158e1a5cb7e884882a300f40458151007a022c10c82dd014603fc4318663047a26c451289ed157e55fc56a8aa1159e0e7489b884d25be2124201841d0ede1dfc464806918be23ac4b582b126fe16b43ea82d317ea1b1c231824919f204641c542d383c231e44e186f0856305e45a0423d8116086411e82b1155632f455242b18cc61cac1588717073a2f042fa8b890d2e262c30a8cbd145a311c77e912d09ea4c9c16982d5a2e60ba2169c39d131613c434b912d0bea) (q (ReplayFast.packedGroup 6 0x1a5c780874100e1047607f80211052209c36e80ad05f24ebc4b140ff8db200f436f40cb8196010c02983c502aa03b407d872b0cba313421a81ed0a3e006c195852101fe120c5118e6d105503fe021843500a60f140aa80ed01f61cac32e8c4d03da147c00d832b0a42110c0a2888d112e20aa065c053078a010c0aa80ed01f61cac32e8c4d0886032cb16807a819713ec2ae85590e8217a4aae885e80870f14029813d024e1d0c08d80ff2c32047439580cb08861974021852118620db409c822d04ee01ec26384fb0ea2161c2ac40cb8196150c3a8c0ff023e04740938743023604f4395817f078a014c414875106560c1413e8205045201ec02184fb0aee598a3a8cfed0926148c21683ff05420aa403d804309f639622a1c0cb027a049c3a180ff2c32047c08e811b0e821c4c1e280530f421d442a184e9105251ac43e8de921391d4609e872b01fe586409387430236014c01085210b0e156427d936500f608b4102950104a11cae1e280f70b6b07bc3f44587a8d2139c2cf85c30b0d032e07f811f023a04f41e280530196150c2908559275a04f41e285b50fd207bc25e45b5878a03dc09c87108a87010c1148d1b1fda148c2ac85e92999032e07f811f023a0f1402980cb027207bc2a18fed097a13ec02182291a35150e04f8543004213ec128820500f5150e5818042819703fcb0c812709d21d0c08d8741027a0f143f480d301ee1c4427d80cb03f220a478f889d099610b430b80490bee17e456f89f1145226d456d88ef212d03feb0c81270e86046c3a0813d020a0f1402980ff1a32076409c8c31006b1cac316803515aa15063c18e04806b00d46a2850b15be37a44c58dfd0de1046e01e80ac81ff049c3a18741027a0f14029809d023607b43f480d301ee16d42a085430a5a139407f45bb9e3e00d425540ff83a21c440e9809b013a4f0c08295bd0b561d442dd87a1162a18a407f47518886131c13b93e68b6b074438880d3020a16d406584fb0ab2169c2cf95bd26221d422dac741020a19742da85591f5e56f43a8c6290e572afc6a28ac08c531b4431486148b6b197408284512b7a16d4bb140ff81fe2b1a368c5f70bea2b3232ec22908864f9a2ddc89d099616d6201865c824f04f40298127013a047c0f68aff0b6a008479345b5827a0f1409381ed0fd203dc57f811f00a6027493f81cb03a2032c2dd82f90aba08b41b584e500f630142d395bd07f6570c42f85b50da1049e0a0813d078a014c07d80ed01ee04e439580cb0b76157429081268e5700841148c270032049c2918f008b77032c27d936500f60cc42dd4711a6ca437c03d46f58bd2156a316cadb1a8a2b4209ec13d078a18b41b746d195922b5456f86830adf1a9c2b7462d8c5a00f43278655020a100c221865d8c862b546a28ade8c8737a4426462d878a04f43278655020a190c31683750806110c78f86db1435190e19b87410c5a3ab231dc3c5186118b6108864f0caa04f408283c5186218b43a081408c5b12ac78f85f50c66286c6a894068c5337a43418ade8b7715ec12882848af7027c04d832b050a288c26344bda6ca4e9c03d44ad8212304a255c18d15ad05061e2805306de050414284bf097a38e43f4864f1056014c1e2836f02820a1425e814f065646341b88229066e12ac25f8e390fd212b47f6864f024e007c2bd8ea7132112b657c864f0236074c4158043110e33a49d7414182820f141b882290b76026c1284141878a0dc4134822906de463402981ed095a130471c814102aa193c128809f060e20ac01e86d9110d0506029814104a2027c1838e2b1fd6190c296801f024d16ee1e2836f087e10b451f84411862014c8af8aff029e1fa431d882b04a200f404f83070db22cdc80a94990b6b37a4819457b878a15ec1b7843f085a30c40298337065612fc25e80171c722bfc0a787e90bd218ec2ad87a9105613a42d4803d262e519c6f494988af7046c0f68e328ae30ebc1a386f48adf33ac6b686e909d226ca2aac0bb032a2c92008d69501fa01dc008910b107e0dba282cabd14e2209c88f8ad689bf3b6c68644cf8bee2b82258c3c1178907ce410834d069618d43088cfe83932bbc55681e9073628140e48af311461c748ea84b1159603840f98a8724a22ba2258c84504ea04ca0e4caad03d2043c313839b0392194cae38620891f2a6c313845b29d910c61b7926701fa0b6403d440f9db633c21f0cb230c2d0f6e4f88a292d4e2a421e7c87910f6075a099c133007a2bd45768ae70f5e5c44a2c8a010cc649b485985af27a61d54672886922fa0bac2074133879e04cc571803d15de123c25883db15f219e426f83e0881b1dbca1743e18cf2158c30e864b194e110c42f876f2a0a1d4a1edc03d15de2b8c24784b113f228c4568940707c21cc43978a6b156e10c4adc951108fa4fa4937840c82670f3c2478679096204cc1ed872917961ac456784cf1ece137e27485a11a2650ba267c67920f618743258ca70886217c3b78453aa0a5ac21edc133079e19e42b19572826700f45028a3d15d21ca43b8810928ae13a430e862501a60f6c95f84530a5e3d9c32a8ad714b21acc1d1810f23aa04cc37290b30ff21ecc12e937c88a71ca401e8ae9157a1794a8790b287b700f4a2b84e90e5218241ed8abd1ece114a1edc03d15d21ca451e89c90c12198ca8783da8963) (ReplayFast.packedGroup 6 0x6400d8017008e0104413937f223e590439e86530aba13a46c7487b904e4dfa43ccc4d17e628cc4ef8968907701d41509322902f22647264813807a3ff422c8ded0542204c70f807a902700f47fe817318c112be21683f9002e1eac3da87bf067e09cc25793c92e4112be58a842d02fe070c03b819f180a5bb425748058e5e006400d80172d961f244ac8929006e385c402869b0d3a2c1ca278b30900b385c00c801b002e25bc4ac8929006e366c424884d167a09cc162878d2d962344583924f14662cc435286ab1caa42544ae903d12d21bd49b148018e5e005c00c801b12b224a401b89d12e8213d464e8cbb109a184c30c82c5080620842fc85fb01a606547c88c5f04220d74595903d03f60dd41c783b9190e28ca3f0c0170032006c4ac8929006e2744ba0886b1c2e11dc6e98cbb109a2cf49e647d7904e150a3e3c65700a638e41e596e9013a026c93f8813244a0c2e18582868f532b2c34b8af48eb3037c30a47518ba2157a395c0d301f6185456547118ace1f043a946f5877247b236fc27b27f51b66514803d14791b462fb91d91092184c16281950b3622dc47186d101ca0d5c41146d18176208a365c00b01724da486a865d8b7215b22bdca9b069215ea31dc4090d9517a657a86ab15bd161e6928aa484ef19b4337904b04ed150e2a18aaa8af712b45568ad71d0629622adcad50d0e2b322a1caf5281a305a27dcfdd007a0c0a25ec3ff07f207348da430386061b4455f44ad9f4651f487744939db2533c1c543ed9d3e2bd21edcadf0ef22b621e6ce7f15990cae27a8aba860b119c55143038da237d2180ca4d19f22a8216ad47d1db10a0e4148ad484ef2124426859103164cf2119d34f07f508263c29300840b00c457041d38a1e144c58541818d122ed20a0c6fb0fea256c15d8255270d04f66f48adf0d062b22093c1d301fd01c61428283066208ca022ccc11ff9010e10480350c9e195432c83c500a6010c0228071024e12f403d80ed028e081432e951d0e21049e1e28c310236110c1e28147024e0cac263830506120c0423e848304fa3b6c10893230281049e076865d189a051c08d8443078a049c1b6811b027a3b6c04e87e3042209dc263847f02822c6c0a2c5770ec905061f684ad2155049e076865d028e01e422183c502fe512c13b84c708860f1413b84d1111a124c901964880e3010c2218209006a193c32a8659078a014c0938331065601ec31d80ed028e19746268071105604f644684850995049e02183c518623ab411483c500a60a140218443006a051c2bd8250808b110c1e2833718ed010e01a86590c9e082432a8043078a011401480d31c6607640f681410e261d0408d813d024e53ac0c0413d95922b5456f86831849049e6f486eb0de23b6c2d98127159a2b6c359823f175a0f6a093c6a70605032e3c18e2480e313ec00d851f0de901160218053078a01c40ec814f01da00d432a864f0196142c09380451e3e12ac2fa86151ee21a5c3718af52a32286c7a78de2808b08241e283370e8248940228ead0042535a093c07103b200d43278655007a04f419b8741024d04f609e8629159104f66f4862909860b5454640cb80e200d432a864f019600f43148abf1ada2b02093c13d0239032e32786550cb20f14093823701960cdc91240cb9e3e12ac2fa86150dc64152038c0350c9e195432c83c500e2142c0658337244a08dc093c1271b922b4a093cdc9158e32fc57840cb819600f478f84ab0bea185482a8697281901c601a8209028a01c404f864f0caa196402981268413010c1e280f703de38ca0a2c053013600d432786550cb2049e093811d024e0c3419b80cb15f200f478f84ab0bea185c27486150ab63dc434b85d72a321fda08ec3c500a60f341424071806a193c32a8659078a014c03880ed002e12f4195811d024f046c065411d81fe0a14723811d0bda20642d4855a823b2004065407180a60f1409380350cb201c408e803d023601148d3813d8086014c1e2814f065615ec1b58eac823b00d43278655019501161e28053116a011403d407180a60f1409380350c9e19540a384bd00e2032e09e86291de101c632780ff0caa1964029811b100201161e28053066e17b4912855b09f6011201ac043078a014c0aa872b086a034c07d80ed03b207b40658071028a049c1048035023a00c408d8542823b04742a1d27f0aba3fac2d288b500f500d60218053078a05540768071086a07b40a281270412032c0ec80fb01a6011c2728679023a010c21a8053078a0554076872b01f6032c038814503da049c104804709ca19e40ec80d324fe0be4116807b0bda00d2104c6450a42546a0a2c07100864dc4038872b028a08241988da100f508260218053078a055407d8031023603b439582851d5a0824022822d0a3e4ebc03d41458196010c21a81d900a60f140aa80ed01f6034c08e8035078a014c19b85eb050a3ab42af82090a3e011208ec741006b00d409e8629157e2b043178d6c80e3032c021843503b2014c1e2815501f6034c35280711da6173c2e287410e86046c2ac84e9023a1b4c09ec6290dd637a4564411d9e3e185c2fb8ae115be14c456d4071808610d40f68053078a055407680ff024e5b0c02983c5008610d40f681270e56047403841278452346c00c40718196014c1e2804302aa03b407d89d1138e))))) (q (q (q (ReplayFast.packedGroup 6 0x5c00c824312d20d241404243838628cc0229659073a090c0568ffd007a3c4c2fb82530036006400b8929006e0f541408341069a0d2c30a86130cde19b40c484d709ea49144588b2b11e6238c45d816501ca01440ee81b502690a060568ffd007a2dbc78942438032006c00b80ad1ffa00f478985f70486324c4b44243808a59640e18a33073a02b47fe803d1e2617dc30a80d30032006c00b8281138e06741ea8437094612840c781b3048636a4505903d087212d2121c0ad1ffa00f478985f7008a596430981c314660e740ce801b0032005c4ac8929006e13b41218c5f11922f5c5fa918f1c5a135c92244ed815a3ff401e86a91e2510de1ea80452cb2070c519839d015a3ff401e8f130bee185406984ed015a3ff401e8f130bee0114b2c81c314660e7430a81950502067400d8019002e25644948037086e1aa412144ed880606740e18a33082e0af481e84a7096b522c0f49240848717dc30984ed0b1a19cc8c780b9037223cc47888af160e49141218384886f18540ca8959125246540394281815a3ff401e8f130bee070c519801b0032005c4ac8929006e474c30992df177a212442682c50b36317c4648bd7231e135c3af419d815a3ff44488459015a3ff401e81c30036006400b819d138e10dc9ae903d0036006400b828123462fca21bc0ad1ffa0d0401e8d791e2506760e1935d038628cc22c846308ca0672140c019002e40f4842817f00ea10dc714419d838628cc0568ffd007a3c4c2fe80190036005c4ac8929006e2dfc5fa819d0806107420f83fb18be056c34886730b2221220cec0170032006c0568ffd007a3c4c4ac8929109a212c34986910f1e317a056c1c31466305c0e184b5033a1eac0228a3310c6006c00c80170082287c355895d015a124463e87b504e60cfc3c987650ece15e49e782ab14760b24140419d8f560114b2c8a3310c6006c00c80171e5e58a435286ab10ca2574248839d18fa4934139840b033a25a225ac1c3183e28ca0e1c8050036006400b81c3100225a42168551008a12d47fe8c4d1e5e0ee443587e108b23b0c0f884cb180a2272402c01b0032005c0e184b51ffa011462683b90082287c355895d015a2e848d34801808a596425a8ffd002e006c00c81c3189a3cbc2a892410746385c1dc8959008224a401b8a1f06922c4c2388e2f11522eac5fa895d212e02b45d0833e8aa30114b2c84b51ffa005c00d8019038631347978253008659042a88969100a2c4a2a8c1c30086590400b801b0032313479784b51ffa0114b2c94971001070e0229659207a0e5c81e84b51ffa006c00c801712b224a401b81c312ba0d04468915311ee25a42a8842f08664d442018f2f0b120d7c4258e550ede0b0c62f88f904e6231c434886708ee1ad45fa48f98af24d8c33f86a507ea219c3d587688aa3006c00b8019096a3ff481e81c311a223dc4b4895d11f2241c13984b51ffa21a425a8ffd10ce11643528550920f40f446888f90036005c00c84b51ffa070c02288f712d225740948041143e1d34434845907f202b415682cb21c123e625a8ffd11f21efc13948f9808a12d47fe83411c5e006c00b8019038623dc4b4895d22a625640208929006e287c47c8459120e0cfc19b8c3d015a3cbc3e482811caa2fd4108835f0842382c62f4907896a1ed47fe48f98f5621ac3528b99162e0cfa47bc34122a6006c00c801712b200dc5898f4508e22e9476c8e2f17a62c1c478890b206a2e0412383ef1bbe0adc14a48d18032006c00b9241078a40f40e1895d008a010450f811b00e122a625a87c91ff9210678280c31045070e25a8ffd092a006c00c8017008200dc7f686630d562eac36e886708b20bcc1a091a11d1e25a44209241078a22a44e3843307f6070c0bf819f029d22a635586871caa229659e88fb0dd521061a091a117561aac43382f30032006c00b804712b224a401b8fed1f1235340c089d126fe191432396410d7e2f2c7b28bf5067e317c61e8f2f0a9f1a1cb2944b5808a596438b84b4898b006c00c801706820d2481e8bad12d112d625a88a52c8200f478988d11fda00f4789801b0032005c0208435078a053c327865501a64dfc77789d0896b2294b208a1f007a3c4c02296590036006400b8959008224a4454924100860f1481e8341072e153c0698363105208449bf80ff04fa35b46a28b7f096a131428c8b571082221a2a7c01b0032005c4529641008640f41a081ef1fda0114b2c8959125200dca29854f26f227443a0937f029a08fc01148a9807a22a478948d1a48222a66a688908a9f3fb401e8f13008a596400d8019002e25644948037008604740f7945326f20cdc4e8937f00461a0c353854e914b00f47898d4f112320a49bf4883808a1c74b2c487b821e4712022c8250032005c00d887b00463ff43da8827008a4dfa43dc82726fe20947fe887b183228ca43ec5f709ea1a34309487b904a287c00d8019002e0104440972d10fa1cf4b20887b0e26220a43ec87d1122590243eca1f0036006400b8041110221f481e882726fe0ef444d88431ffa565c329924100620c0c76e8cf09123287c00d8019002e0104440882726fe447cb9648838a2a32ba440c73f174521f644096410032006c00b887d13a246acb96488190fa00c478980190036005c4e895970dba49043418c5526fe1934a8d487dae5a) (ReplayFast.packedGroup 6 0x217a140c4fd0c3909ce04f8490848734f4529401198e62224020843904860044139836f02020fec22c8031104e0a045668d7115ad0a0676d8303218a0a045608e1d135d0a068a2899b149d09ce4198c7284c316a430e40ad815a2c6a121cc7317e610e441984310b520856418861c8427187431085a90fbd010621c885b08720f0c1b780f7224e00c4076804106da082c16588971112084c04d82ad1636053c03d809d112a15dc698421382fe442424883fa829f026404b80950089010621c804081432b046708acc8023225c00880a1154502b607e862080834d5493740118872225c4448aad112a2a9c0208bf300220f0441384310f3216a430e86532011004621c889711122ab444a8aa700822fcc7688827015a00443298b1b201102b65f9889711122ab431080fd16362172050c89711122ab4355889711122ab444a95de808300c454f8aa30d061aac2fb8f53153a1ba42eb8040808f5bb41b640418c26185427480d306de496c41e883f0ac100de3b88ab480471dfc424401b86c60d7c0ca82c5014100665cb8612802f0114b2c80412e5a008c51983b30e4a02b47fe80190036005c0238959125200dc7f6824108ce4d141c58c8710420d3460b81c310d21c34352862f037a1f2c9bf8b07119619140e088ed0a1e135408c96410c8e274430983b1062a3e62011c2150032006c00b814f138e084c4b48433015a3ff40118b99102e0cfa011c2150032006c00b814f138e084c4b48433015a3ff440b80230fc61ed44098d5f1e250856022965900825cb439280ad1ffa363413942138082005c00d8019029e271c626903d015a02147fe414f842a006400d8017029e2744022965900825cb439280ad1ffa24a401b821310d60e8412094dd07160674922940509aa4fb2109c2430032006c00b814f13a222ac0229659015a3ff4020972d0e4a090c5fc88670f96006c00c801712b200dc23c8b0704820e845e58215127223ac0a789d1092a24a4386913704c220847f985f90712147408c804b0e760994109832084c30114b2c80412e5a1c9400c801b002e2744120870d125200dc411924509aa5d043094243808a5964020972d0e4a02b4b668ffc842b02b47fe80190036005c4ac8037048621a45e982150f9625a423a88d4848702b47fe80412e5a0114b2c87250036006400b8959006e090423b84790386235210ac0ad1ffa006c00c801712b200dc434886b17022f4c3d587b50f961a94139833f11aa1b0458b895c829f0114b2c80412e5a1c940568ffd0036006400b8959125200dc1d082410386053c1a08349069a0d2c5ad903d12d21f2ca4b9241042a22bc46a847902160e2a10ac01b002e00640a7834912d20d0481e80452cb20104b9682410e4a02b47fe870d16b6143c28c964126fe191c25794252a35053e0a7882283872fe43e485bd0e1d053e022965900825cb439281c3029e137465741c390420104b9680452cb2030cb4c414f808a59640568ffd00825cb40a782731042006c00c801712b224a401b81c310ce2fe443587ab0f96116441583a123423a3c46a8969115e37b42578289042a40f20e1c0452cb20104b9680ad1ffa0676410872516b62194a6e414f815a3ff4020972d008a53c4b2c40ad807a3c4c05685fd112102b600d8019002e0114b2c814f1e5e208c43180412e5a24a401b80ad2b1640ac6a88725074209045ad834d069647c438685bf09aa19dc3e640ad8036006400b80452cb200f4789814f1e5e208c1a0903d00825cb4631872512b224a401b8211042e06744e881c32692100c05641c38036005c00c834912d20d0481e803d098a10b49a3419d8d1a474cb70861309e21bdc2aa8850829f0114b2c80412e5a1c940a7903d075a0d041108e7506be1dbc2018859111a28cc120923f092e09820a7c01b0032005c020972d189a28cc0a7876f263209cc390939f067d053e020972d002e006c00c8878815b39f44264041838628cc0229659073a02b47fe803d1e26006400d801700823cbc0e18a33008a59640a7882926fe17f4494884b083a067497c895910921a44464890304a6208c38b89d6829f070c519819d008a59640208f2f015a3ff401e8f1325f2005c00c801b029e094c4ac8929006e1e3495187790f06232462f8b31122a1c5c121884705020d2c9c7428192ee240c11289b70dfa208c1a68b2b09aa135c38687070cda09242e087cc8487128418f801305ce1c220a7c959125200dc1d48341239a311c20d92f90d220d7c464821b1455010602296590032006c00b819d015a3ff401e8f13038628cc4ac89290082053c3538d6d04e248fa0a7c0ad11223ff2020c1c30032005c00d824313a201047f6903d0502100c19e9241077e03ecaf5814e867b070c51980452cb2067466542818502070c81e8437067a0114b2c8a330032005c00d8023015a3ff4441824313a2067401e825312b201044948a1f10be1dbc98c8273170a37743d2810926a616241088969012609f4920838f03d236a476c84a312b610249c344378386006400b801b015a3ff412189d1007a01e403a822d08925c6c0bf80932632441c41496ee850302b47fe801b0032005c121888b26b240f41a081c314660114b2c83a910b6100c0ce803d1e2624a401b934b12d2208c7ba836106be0fa43028e6b04363d0a121c0ad1ffa00f478986830036)) (q (ReplayFast.packedGroup 6 0x501cb4040418c4e2a9c02089ed152a2224b2a8aee93db010471c911a93d7003cb6849d78902132a4e9cac515b62bb43438a31137a1b4431449d1925624cc4848bf5165601a45b686ad0c0a057a4ddc61d0c424ecc28087de8faf00f455e882715ae1414850803d00621f5c32486531e763c4438c89d313d60f0401e8ae9042a4c1c57a47d7842a00f401887ab0be627a44e883c10fae26ec8bf87bf13ea28b44dc94c71549274610a803d00621eac2f989e9104e1f5c79d89eb13a21efc4eb49d1806200f45748c990806187431093b3282e4f9407a89d10fbd27ae01e88271e7600c43d585f313d227ac7868ae893d700c43d585f313d200f410a87d70f7e26ea4f4c73f078e460c44d83370ca60c2c04f8efe93b3079c37749d3807a3c4410a948d0f7e1f243e589d913a6489a4ecc7bf0f5617cc01889d78e7e3064552809911360cdc71549d3a1fa26e451689f50d62423c6e88bf48be717cc3a1803d042a271c41384aa8be7085401e85f3078243c41e3803128b2209c450854313a6194c587898b286117ce01882150be600f441389d30ca6210c450861d0c4214049d984fd0fbe03340c380950662014c113828693a700f410a84ab138f49ec95945f3842a00c44e3941713a6210c32b86530be5274e4e3803d042a00c44e988a08be7015c3d082f9045a275cb5b86252d2a025403d85752a7a3aa42f996612bee19ea4ebc61b06dd274ea0b883106de026407a8bb70129274627f8094939f51646c88aec938f100c10a94591096085401e8af51f7e209ca0649c394ea119c54349bb955a2a1c1f68b0e93672ac4567947f15a1085610a803093572ab45388f3d1579264e03b8ddd2e350dae0d382d706d6113210ac99311b20854afc88310c4108564c9821511b1264e4138993007a2ba43a4950293471ac43774993904e264c3a4803d28c22bba4c9c9931062187427487711b21264e018962310b6195c9a795b32c3926463de959c93174f5c5554947a9a229623edc7d90fb6005a3cfc947150112c62588aca8e931d24a4d907f0f3e208a4c3cbcf1599260e3418dba92f7299c2fb8a6290e3213c567479f987a526c438879f0e7a1cfc4bc8827154229944ef8a8e92f317f4559911f14cd25be56b85fd15c1256699c8aca912b29846258a6490e3225484480309073266c53d479f8f3e32345ed889510b636ac223935924a61e4c41284ad10724224310865310e2141241cd07f104e00c44b4479f991a2f6c44a885b1b56111c9ac92530f3e1e4c41284ad107200c44ac8871029d25666468793112a494c41293590f3e216c6d58839104e00c41818bdb088e12b476d88712b0a12c44ac48398c42194c31288390cae015c90d802125390346068809492d30c0c411496395360d0c54344cf899e2b2a438c825104e3b6c43887bf154a35c456c495dab860dc24acc14f2aae2b2a4a3ca77251229e24a2c5b9052624444a3808d0d824a7a49dc77914d124a641182030e190e9e37583a70dd1234622588d0924b29ec77986b1007a2a1a39dc82515dd03c607880948677132c26882fb067504d639d8af481d304d409b80b701d115c63e887d3002d153607083af0f0e15c430b8bfd104215322b8c0e1075e477437b857106ce066489949078e2a1edcb8e87f284e7266c568409d813a09ca47cc1c109de2cc224bc741092d168e3b3876d0b46160a296c6310c6a1a9c73f44e1830e0fea26fcacb0062137c258c68315c1123e58d907b2be507266a78ae0829f1d0c0a78a8709622b2c41386532862225444b88f90392014cb74809d09c218720e4c4b11596194c3a1814f150e50c444b8aad112a209c56b8a590a5a072424748f9829e2f12296c72115ad12c625886090062182441384fb029e2a1c5708edb0d0614b455688971c72544a0a7c7430782209c56b814f1c72210c52c8653081f13ec018840e829f209c44a88f91596194c0a78bd9221523e60088a9b104e336456b452d8c121254018882715ae23e471c88951a9219640298743286e389c00f8f5b013a14b47f548f995c21a0ca218a8682831c548958787028123de55b8531157507361ff83f9039a12422d7c58d2d421ba40b285af128923466ee88589157122424380168dab1b5400b48a9955a2bbc2f28d8081e703cc04a489186824f62441d2bb169202520d2c1a503e121e615483fe90bb1f2c239886890a3367407d93650a02188a41fc573002d20f616c822e906f5ab457748338d562af2409c47f07f1201623f801690030e8c52c47e38e522b6a3f0c7af15d5025e56c810915b5025604a80968ebf043c4d7409987723b0c9b28f50812f026404b80168e77389457047219a9a2b82387c3e527ed167e2cf87648cef1a345654551812629622a6c19922c90c2e39f865700ae0c2c14244ed8ede1e0c7398af4898b296c25ac2411b9112be01e8acc892f15345ae444985920cea21bcef914d510c61a48a8e8763086c00491dd06be0654812433f955a00f4551433d90ce0bcc43543218bee4bb218acab714a638e453542ad8fda12a2130cfb71589053e41280110c42098404e9471029d098631080fd04c201e489485f1055a0db49f282d900aa2164417927e855b188407e826100f217c492d883724fd053e31080fd04c203d4140814f282e08ac1b683bd10be44c43cd8edb296a49f2130c07b04c2) (q (ReplayFast.packedGroup 6 0x315e6e990a30ddd3156610878d108a1b5601e83db10522fb418ac6a70d0e213416283148da71b4c36a43158bfa18cc18a86eb1f26208c33781af0182317c1ee939c989f1a4c7294c4d88fe05e41fd47a38bae1e8a619c78d1c2e30ca61ac779152517262e785c90cf130ce19e8bc493eb1de43c689f5145a26e4aed8a92985b27a40184c278d9a1b2400b4c1d904e2fb260ac82507d9304e1a58822978b1de43c7940884af095c49d8bc507425bf2608c7790f1e28b45854c0b8d8a4b925f6c779159d2f16605825717da2f14a2c9597104e2f9c02c8bfd00620f6c346803106062d12605c25712760e4c9e24bfd8ef22b0a5f3c7791569095e537825707262a1212bca6f17da2f14a2c83a12dfa565c02c8c371592209c55d8be704ae49825f6cbed14de0e645554bed92761de41cc8aa4978b2f1449d839f179b1de45284bc594de0e7c52b40cf819e072c50f40cf819e072c00f4bbf95322a245878c1514e5229e37486eb0b2e229a5dcc7b70fd6313c83b4ba990d60cf45fa81b71e912e8e5fc87c9236d2e8627a872f0dfa3144110822304363e1c45d8c5f0b3a165c30c853f01c201325c2ca7304ee2a5c83f957097070e5c1a091a096eb1f245c84b718d8211ac4354b6d84ee2a5c1ce8a8904ee2a5c1cb83a32d1e29cc0218a44967706ec43549dd904e196a190c6831ad501b632b806c84ef209413b8a9b0642209c4ee8a8b167629743298a8f0d623a8c8d283bd133629ca0f9c1f307112cee3298a8f230655424eeca9b06421c644138a8f181a1eac358851504ee3a8c4f4904686432a6ca228a9906422a4407a8a89104e306454749af951e533c4d74321953635a454a427780622a444128a9b06422a3452286830d563a8c24a85f7134228544ee95bb0e922a646e98c5304ed0c864138a8f151a00c4548882515361aec7498a910bee2a6c5b68a8b06422cea5b6d597288a2a6444b8bc9297d2d065a08a98947f086c51f90f696bb344c42b4b498b822d225a8c5e518d61fe495f8b4985ce2fd25a0c9a10bee1a0c30a884d032a184c424859b142a0b1462f8bd70cde02e40b281ad0dd51b2e2fb866f0cda1b2c0b280890ad92cee4138a8e964b1cbc37c4b1f8d421d6258cc69f2dae33aa585cf732d962cca581c78704462c8257fc46b1b9d2bee0658a9494c31adc01786ea94bf1adc95246d18da2474a51fc8211a5923e637d86f9043623e251dc1b9037e528a295c7170a550506033814094671c54b6947c7ab2e1f1a1ecc5ff07b118a63048628945f218cb4045558052155236fc03d0dbd28ae3e98cc6944700f4af9472198321c8211fc69710a5060e39490b282ff1c5411f40f5a572085204ac0f5012905be0b7809482eb05d404a40eb81d60252077c0ef012903b6076809482f705ec04a40cd819a025205ac0b50129007e00f817e803b00740c14a1f803a05fa090c01d0241048e00e812294371a0cb434a138d7a045c6794a0795be1a9c56a4a0194022b822f4c5e91c05280656d8ab30f6a4a124ffcadb15c22f3456649f990ce4244a534035806a294a4f9d68b15e927b655581e914ad26363558a6684e72e64413827315b5243e3da95d091fb1a5c629462d95f218b2437c6ab2add18b61a08a81088645522a5c8210c29123e42482638c161be2038c6270d4e01c4a0341eb8c4e010432a9433158a14bc24a81290c22098c01e8adb0d4e1a0c8318d6d19c21bac8ba85b10bce063c0f588fd12a50f2e23b8e2f10dd098e313940715de3a3c54a80410caa2b1401a8aeb20aa123c08a94330c220f2c2978495025228c44fc89bd03ea14645aa854b1502010c8798a6b04221c9477c82630f96429a2a5c627280e2bbc51889f9137a0d04b6a93cb08ee2fd447d894b07564a1a247c627121e18b401e8aee879700d457583a1072e29ac0218a8087930cf42a543158322066437541c588422dc44254041956e4c6c01a8aeb0c4e28c44de8d4f15b600f457794070e46479a01ac825008200c456d8ac5006a2adc7e4832115dd01060e2831515b65bcc32b94f315020104553831515b600f499683c9114248fc4218241079629aa1e4c657062a2b6c740803d038a00d42478214862b1cec0208aa708ce209c13942f988064b2a0e2c6570c3901c601e8ada80b3016441381c4808301c44128035156e1c6432b882715a230344e387ab00821872134d1951501010683d804080e320945778035156e1c6444b88271e122dd456840419cf6486c3b24035808200d456d803127260f24b0c8a810c1219642978129146227e44de83411046266c53583150e86209c44b8ad115da39542ff860121fa27b403896f7119101c60298a81025227e44de88e1115e039c0fc836500e20be4a8e8ef704d226324f6c21104363ab445783312d2223224cdc34107263e0201ac0350682209c6bc8ad0831b09041c9871b216100d602083c90cb22094577882715a21aec540803514d6090438d93fd25722bb47479445085a4cac331818d2dda572c21683ff102605fa0c6d0f325d501060208adb104e2b444128aef265a266a020c18d1c720104422803d11410636412932d008221145778a6b154e28c44fc89bd13da2a044448adb1336209c0c649ed87323f92444d619006101067e48aed154e14bc09480411502222418a839104821cec5408341190d2226313888915de) (ReplayFast.packedGroup 6 0x28140f488a90e721a243568b5118bd0d3e1a7858d155a228c1a8925128ae2ba45798aef0e522b8429788fd15d22bbc3b88a3d13922814a878e9d0e124ac47d58b6702fa1fd426b8be312b627421a8caf315de1ca42a38a9b069e2b84297858d06a62ab451e89c9140a1a0c2fb861309e2185492b873706a223bc00781c111ba24f44b7886d0d4e1aa44448779160d25be3568a1a911314742db85bd0cd91cde792834f8b1a151c54d8aad11462bcc5778a3d139228143319251219e2ba456587290ee21beca2b8737069e208c47e888903f62cb2444c5fb09e22724502800f1292222247ec5dd11671ec40c1488995d22bbc3b8866322fa3a721a7c4f10e521dc437d834f06a2152c0078699129244cc15a817d0eb61ec48be47378c1e324a2e4c4e923c116364518547150e2bccad689630b1a2b2c54d8aad15de10141b080d30c4a13a48f088568b1b2a6c556840506c2036c5568a9b15e63c846338aef147a28143948b2316b915ee87686f88a8f228c2a3827515d1151e4518af3155a2bbc2a38c73150d151e1a083a907aa28f44e48a051046151c05e8fd08a8f0ea46428729104613643b88b210436088c8a488b3001e244448d89330a8e15ec20c8ddb03ce13e42548313238d151e839858d0a8d15ee46688c9122222bc26b91348a8f1d6c3d982928a0b22dc46488f5115e135c8c744ed84421cdc1d68c15119a232449188bf0a8e109a258c191032a04da14dc7d30ece0a6c9e343c39db62f2a1c9c6ab15b502465298aa717c22b42008c5050122194c538801113362a1a0f9c73d113650c2048ca7100222a1c28281f315ea1d24577839329b60f0c5568a7106361c6c0488a8687871d245778011150e13b4a9641f380622b840658aef159600c42588c47155a133cacb88fd14b100464138c65155a29c41cc82410a0a07cc44483c30022370c13b43c392de0f0c32c8aad07322bd475d8bc504ee15ec67b8aca8af703ec89386230a0249920f9cad718ca2ab453883990482141451e89c900aa29640878c790062194c2bd81f315de17242f685eb24ca31ec22c838a98f75c841fc83fb13760a640bc80168b931cf4018865324fe17242af41f3821e0e6412081f298f32b5c76d896f21893196413850518ca565c10292b915ea565c5778783197658645654c6595ae0ef45388505147a272452c839f021e09042078653234a2bbc0f9c17f03e5103e2078ad698c3188430e80f918b72c6c8c041c995ae00c40e4473998022bba396c30510d117ce6358aee840b2ba457782050e722bd43b98acb0e76032c57085f314e21cb462d8abd0ca649e262dc72d2d35315e56b896f166b3b6c6254739842a209c4b78b351926004413b4205840a2bd4577873b0e722af44138d6715ad1ce60a7927c840b2ba457787730c12081442443178e720c5c3c5896498ab2b6c3d78ad8986b2a8c3438aaa8e771cec412950e8e77541439d42058d1a0812367c03d2a321c5ca7a803d1a6642343c19247109645a420a83490a6235443db8a05147a4d5c59888c920c2240c36748378e2e53d441b90af1626272457a93251a6642343c1817f26ae1fd44258b5b271122a64548abc81e303c40684b4b9696442433e867f0b96005a5a5c179169530ce3f987f905760b9c597433f8d4e1ac419f46bd81ce002488746b98d721af446a4c21ae4a25f42bc87950cfe09ec0bd4c1d8d4e3cb46a24c158f0e2c82608c82914f50bd657682f515cd2ff634988c897cf1ee4b3c4bcd949e03845604bc58482370a463ce17118d2cfe2fe86bd021a18ca580c68d0da121ee4228c5b0daa582c963878d183621ec49dc46b1bdd21eeb858bc48f471454a028d528ef31c3417887068dab21ec5f388450daa5bf43d18b010c922fb432b8057179a1de49e28e91223e2cfc49d823711012c0642286d52dfa307442286d52dfa3a448c1893b10f6447c5f3487b8ef24f1442286d52dfa1e8c74895970ca6209c5e6918317da24ec12b887a8ef31e8c42286d52dfa3a441de877917ce27d632991a480b301b439f80588ef33a4442286d52dfa1e8c4138bed0ef21dbc62589f50bfa2f341ed806d0cae040c58049f5908a1b54b7e882717da14543bc8dd48f47211436a96fd182a2ff442286d52dfa00c41ed85f70d1a3a443d1873d168a2f9a3d1c8450daa5bf401883db0ef23a4444d876f10ce1eac3d188148ef3211436a96fd0ef20fb43588c1c8ef3211436a88252df91b56610878d108a1b5460887790b8230cc5e68c57108a2f9c3c683ed2d961adc5e2869d1caa425442693c5186a0654a4b8fc317f91de66088c33179a315c38b884517ce1e3460687090e0e2fb4289882907da5b2c35b88690ef21e3c5e289f5145a39545fb93c512024864a4b8ce317f9304662a8c570e2e21145f383ed16ea1c5c4228dd307da5bfc6108e17182130ce62b8717108a2f9c3bc8c6118aa0fb46328dd31865319662b8717108a2f9c62a83ed0ef23184b7f882d18423a443b786ab0d6e0f6c608811b0d3a079442686f1032a175c63287ab10320cdc49d8257187531963838535074604da630c84516ea144c2ed83ed0e0e00f42e08ea50dd1316e1f6878d18421b5262bc7172dfe211462a83ed183614bc610878d1d221f9c3bc878f145a315c0178b0b0d3a06444264c57ad96306c62b86b716162fd434e894b2e1d)))) (q (q (ReplayFast.packedGroup 6 0x2b748b4887b0f9e10444268de90ede0d0c3b282ab08b2415cb4942ab807a221c2e584e3072e41aa0f9c41122d21e0c5c98ada820720940f98103207507ce081803d08220d0c1ea80310556188430e80d306c245a4b02878320f60e4457781f315590aae08182ab2aa62bba155c65714b200441ca8b77111e08444298aac820745a443d874d082221342ce8e5517261c2c32184a5010a43f408189b51546233445b891111c60aac108822110a6299a155c60908220d0c6d28365072a1af2081d16910f610443b7870b0c860d0c1ea827b0e560d9406986251b6e188408186530a0641ec515949300ee01e424d867f1c96174c97482ab2cd51cae8b48411109a43f43a6859d1caa02141a1802b04362334488959b02b64bd433e470b810a10448b4884d0b3a554c87e8c99006a26f45c9869d119a22dc48888f51bbe11c41ca969316ee43a4864808702cd190e01886428de73e3456d46438822190a252cb0f10f61dbc6b940858de628d43958085143202a4053841108c21292042c70b14421bcc51a8737010a2ddc108885304422832429d1830e7e0f1c19b86570ca6539a39bd553146102164128a3d010a460c32b839514111bce20883430de6034cab846f388221bcc5c98a288de71c2c51086630db245a4310862509d21bcc31083af1412320c3258a1d0e2e5382379cb770de6437478a86470d622892385c70b1a751cae4128a3c8e1718243468a290e1600c451a470b88220d0c775860d2ae11b3e26c88228c472b2c57a868d147a272436845f39fa6184cb6a9132844f00f43a480110ca6460c5568af50e7e209c56b87c714b2043c1cd888f153658dc543870b08b2444c0c3862309fa05ec113961f046e32222c6c73f29e6015c45a44ef8f822d6a267c3a114e10d5e1ab854a86a3177435486e883b7086c37e41b38a0241aa099cef904820e241c583491b0900965798aef0e520c441a78b210df2084427480250366175c2f285dd157a04cc0ed8a8715e62bbc394834f0622110ca6a835106da0ee468543518a1616320edcabd09d22bcc51e89c9140a088410d8a7103b618242788fad283a18547e981c115ae133c45e805106a22964029842a86a307942f941db86a62af42748acb06a23d9c3318065147a281456b8edb1f7a1bac27c81db25623daa1a8cae10c3a09b432a86a5176a2962099caef0bca2af40c2806509d22bcc4e48a050dc21a2434c8ae11596189430e81331ece19545438d7d15ae02c410d8fbd016a27aa0d9c18500c62bcc57787290df213a45908495147a28143fc87f305ce06cc0c986890d321bbc5708acb0d4a18740998a87194e0884325831d15ae244c3598b488267211422192cb026506ce39487f30ff20b9c0318b210422125451e89c9140a1bc437481e503b64afc52c808d160e246c18e9149042e2a1c22183bb06ea03ec3958ff3159500965778af30e522c8437c834f092a28f44e48a05004a019c2cc84ef0b263eac5cb86f10ff24afc0d982e711f62354046891b063a085c1db8255115e0d340efc107071100965798aef0e521be4590834f092a28f44e48a0506a2088410d82231866317c46485e5117e01440ef8acb16463e1c01245f3875e04da215c64f023615820efc5e5157a13a431280d303be50f452c41df875e2724502813703be21b21a8caef15e61ca459082110df20c441a78a8708860d4421584d50b1b0db41dc8e8c885718243948a3d13922814215838f07720eec5388a59043e341c464834d020e24bc1c484f904aa2592215c21117d50d461888a87069e110c5778af3164208441a8821f174e29c21a8c7290df22b2c2788a87164208444228495147a27245028c5f11922334598892308560d4441185fb1f0e341c0fe8a7118660ee42ee8c09153641841f3435193922814922431195de2bd43c1835115de0d3c57a878315e61ca424a8a3d13920c4455e85e50b1a2a1c42991ff22923274619458d95ea2bbc3c1834f15e61ca41888abd0be625942c682e715de2bd43c18e2515c21ca424a8a3d139247fc37c8c9d057613a427589cb14b21cdc54d9095165e0edc3674737842228f4502842d18120dcc1c783b901a629c412e8af7026e041c0f28d068b1b2bd4577878315e61ca41888dc50df10c4657a8aef069e2bcc2c688a915ae14bc3c186090e52125451e89c9140a47fc37c84e92d462964699884b0d3a1a6c160862518be232439b80d3125e0edc10b84f919163ef48f792bf0dc22fd418887f891532bd43c187290c8e49e2429c4230d3a214a436d2b11f391cde34d88c9186624bc3708b9e8b1b2bd45778783150e14bc51e8d510932323c6c8455188fa3b242bc97368a8f135c2b6449b9c9603fc33c43518f52548a1a7caef069e0d4424d8af515e636446998aad15ea1ea42a3869b0d3a1a5c2748729157a28f44e496a314b23d9c31283b503d22b5c0699717026e232445f892f00a213e46ca86e11f79151e5888a8689370d3c577878315e90d46579834f15de1cd457a852f155a1e0c4b2831906a20f9427984e9147a27245028b0f109634cc543849b0332127c62f87392ca218945a889cb01a606f40988a5886a31e0c6c8434f914616341a7835107ca4944a2b435195e60d3c55e8aef1146163439a90cf24a22b8457494570ee2042427989ab042215445568aef157a259418c8a3d1392) (ReplayFast.packedGroup 6 0x4cac1088c3d259629ac0848a6884af095c11d804314c604a438b828b007a29c45d186970076016c01e8a710a6229ac4cc884d10920b143b7887b2eb225f40d58a5d082a2c2a145c05b14c626645808a6684af09ec1dd836f01da034c021827b0476298c1dd836d04225bb441e828b165229a40848a6b187a29bc12b8cba8517298c533897b1ea909ee11d8043088629bc20186db14c508ee32a8850807f1cd4635403badfe00ec38b89fc8077401411d803b007e00f450286b10c6d08ee4f885fd2151089e1a5898882df2a3454c91d9152104d615482a102ea05ac2bb807a8157026c0e640a99132215a053c8991e1102963a0927281071a7c77d407d821e0e241c58821037e33c2013c05b004e41f4028403980b6009c01c8b3280b70a2c02d90f880bb0cdc03e405b80ba016c51e86d9142a20a451280818bfa324a02dc05d142a08ec23894e900ba28540538a1d00b628841558a311f261a5c054405b814a283423882ab14621d041a4805b0102286419b8c3d104628e40418b13170228443d58a2d01321e546f840a785d228944148a3d08e21c8c11d8b131db21c14113405d814e0172054cc3d1471029e22c80811432120451e847f055628c45c08a2d0ae25604054407d878a489202ec05d00fa28944148a3d170228b40538a3926c202a678a8bab0d4a4d8c514407d905a189c415886300fa1b62053cf150d4a09ec51288291f2628f43438b8110d22e645148a2d0f562c5c518408184765c0203fc16f00f5017602e8a3d0db220a4512807d8d4e3c5202fcb59269d017605380ab08ce286437786a50d562194514867d02e619e402e8b1d29b1017633c867d02f2158c054808100fe01f402f805b0156017438b87f7146230f409a8a3916ca5022174c7230a2a089a145ca251e2a09ee35386b10db108ee11d839d143108ee11d8a3104f628e4145888d147a0aae38e90c684f708ec518871d04f6431c36c428b872e2f24508423b84760e5c508423b8476218c36c828b04f628e2145c893179109ee3438f92847708ec1d18a08847728f411d8a1508e202945068043143a0cdc1c7872f04f628e42218c7684f7029c05590dd179e1bc42748a250d2e272c510423b814a28340218a1d292e28843978e56814b08ec51a8725015202941d08f168477029c0558827104a28944d18a3c844f0294055853c840b426418e41c995ea523438341b7a10608ec38685bf0a39053e8f286ea826b15fc8ad8016825f0ee460440c78aa2031c2bc857f26a2313400b40c7a4d21b7a022c0450d261a444664045909a212420f878d119900ce0b98b4a8023209c0228033040a031c008812f029e2af462b861d20f619e433f96051d1605cc5b48c5b02f504be0198aef15ea1e0c38a8045018e49e2022c827002200c4570803315de137c55e814f01962bd2019c03300620114019803115c21d245658af5139228f40948b0080670044063874915ea1cfc0198ae9025e209c3e38abd0c3a13a422a412f806600440639183155a1d2457a8a59025e0f0402287d7111e26ec8f68a9a825f031c0198b7b008900ce00880c723062ab4019812f14b21c847d8412f80662b84008873f104e2b5c76d87c71ade2af2022c82718f100ce00880c723062ab43108033153658142bc8581008a29640f48c75150e03f403d83c1044e1632022d1830e9253cc74080ef089e391403d83332a4100ce0638621025e29647408e4504f600cc8ad80ef008a0aa40bc925f080104be063862101a600448c18aad104e409c56b410384ea2362063c1030ca6195c02b8011025e0f1c0638337110227a4183830a818f04bc08186091872194c55e865714b20044577820525722bd40638a870f0604d40db86a52c2d06de33c8579013104be0818657025e031c543412f825e1d24102883124a104be081865714b22ab40f48653157a182461c801115ea353c570812f040a223c54d963726c61a9439c412f95ea004439f81030ca6195c02b83c1116a182461c8abd14b22ab46a78ae10c921f5c4478a9b26c630847448bd48207040c32c864d081e2962081c9dd157a19440e440c794b2272451e86090ca630e40038abc810b061c5a540078a2a043c1ca8c8918fe1434b0b8e97139900160028365005602142088343172645a442682c30b3a22dc47a88230106001c00481fd1d8900160f9800502062bcc2088353109a52141454083882221341b29693180607f43358006800b174c208884d000a0e5c1454005a2d21044426859d06ca0b0c0158085068622dc46688f51222208c00282ab000e0024097400786ca45a41618411109a1674042802b119a244445b88f506863264acd80c702ce021c0db84a4800b0014041800717263264174412f88ea04ba2e9c103082221341a18ed50cc639544118365005645a4208884d0b3a0b0c04288b711ea040c1a983d51bbe031c0b38a3b1d1d0aae1b2916905861044426859d005602141558bfc86cb0d0c2088365109a065c0148da51dd6183405e85d3072a039a2e9c411109a45a42ce808511c643f445b42ab882221341a182ab10451296864969287231e0c56242ab8cd626dc0fe904283e700f40818085082221141a181f31eee2b744da880d1caa45a442690fd1932167434b8b31119a232448a891111c20aac4498c3507520d849c586bc855700f40f981031eee)) (q (ReplayFast.packedGroup 6 0x5cdc23e847f002e4d042bf95a6820700c43a48215020620c430e907b144619fc3cd821284b310f401942579c2a01ea126c9e923060f1c19b87d30ca60c2a0bbc6250c42194c83d416f8042486a0a9c825039a51741fc4143885a204a09fd29b15920cac37e413b86922a5a09cc76d0b96168a067cd5f16262a42051d61906ca028c067842d080604f4426816f15be2b2408fc34916dd033e1dd836d019e01e4021822f0422033c0bb961906ca028c02183bb023e4ca431e87170d4a193c094882d1052384c09c874705be17b412c41398aba155c0a185ed027d047e1dd836f041605dc41483650042033c03b80a302ee5864313825700860eec094811f143e0ffc09d82b90a1604e209dc82d0c9e189c094840f0572142c322813b1e021d1c13d87952985047e32786270252047c40984a50c89033e05181770c9e0eec126882905d2033c0f686dd1da6050c1b740cf85d205dc05188290c9e0eec067815301ee0db403d82d1059608ac263842b03aa007c18486dc819f0ba414581770146093441496190c9e010c1dd811f0dba3b4c2e2813b0aae0dd414c83bb06ea028c03a82d10596033c263830987fe4b42174c28b02ee093432783bb0c8a0dbc1b6813b0422157438b8e12851705dc41483650c9e095c02183bb0a16148429182e903de01ec1b7828b06d90ba64168627077604a421582b905d2047c00b847d0996131c197889c85d3054c07b84848533356c117424d82ee0ba40f7807b1052010c416874703da028c0bb862704ae010c1dd8129066a093426482990dba005c09c847d09490a66291813906da0b649a1424d866a095c0bb96190e26028c0f68043077604a440184b90ff6093409c86a50dba172c1b682cb0ed20a641fc926a85330d247478f32849b1fec313850b0a460ae400b8cc905320932174c36502ee193c1dd882d05d2148429185450856055c0ac811f01ee005c03d83270456131c26895010906200c44e42e98e26028c1b281772c32193c12b8043077620b417488290c8a04141b7836d275603dc16582d905a2033c3a384c709a20ffc22c87fb070e1d9c1a4926a85d30eec09486a510520b7e09f827b08b221ac3118ae084f7132c40784c6827f20b4188889d04f5028e416811b077604fc051936502ee193c1b282df0a1a0cec21584b5002e0ba4b0c84df0d4a115419784c708b20c24283936d00f5141e01e975110d6534a26fc50d26ca0eec1b794710cf912d63649554867705dc3278365007a04fc051936505be1434b0c862704ae010c1dd81290042141c2ab833b081e137c25a450d823e1b3432244df8bd6171c9a044b58be2005cbac832f10121342207c71724d60a8ca69433b989a0ba461380170bd63f0216fc03d02ee189c12b80430252142c15c8c4d05bd028e09f8365105a00f40bb864f0c4e095c02183bb025201e4051889d08aa0cec21684a5081d10ae0768d5902a5103e03b95c90c89028e03c81770c9e0eec41680a30bda103c2168c4d05d20b7c61396350aad103e2f6882d014600f40bb864f0c4e095c02183bb0252103c0a9842b0aae129628582b8885701dc8059006881f17b441680a3007a193c31381290572142c2ab85a12a750ae638b8e8d054612d452e42a380b600ec1a48b131d1e11c47a291a10b82210209fc82d007a05dc02183bb03de07b415c80a3054604fc28585210a46005c197840f028603b438b8e8d094a17b421585a92eb22064906926a894b4d94242c07b04560db2207c1ed02ee20b405182a303de010c1dd863d13f64ba433e413f81460a8c0f6864f077604fc197840f0bda157c2ab81430b52207c260836e881f58641dd936506de193c0a1855d08a254ea09cc64f0c8a04e41b742a383da0b7c151813f984e005c2f5813e854710b41dd847d22120fe414c82a705464ffc1b7817b02864eba16fc42d0a42148c00b847d22120fe4151817a857307b40bb803d06ca0eec416889d08aa3f0409f85230572103c00b413f8c9e191408d813f0abd0ae612b817706ca07b401e81d92c3204a424a8523002e0b7c02d803b105a0c44add8f1f29ea20dc35b834908e2546465d930b17f6425415c901888ab05dc61386a5007a0d94416889d0776103c416803d2b760c42207c42d0a110d9698883bb0ede110c1b6821119a105de1b28ca502ed08ee446885a82ef095c1b2823b007a010c1dd812906a6125409e81770892129422a84590906121400b84df15222a3c353840e89bf00ec02d85ad0fce0c0c29783491db20e1c9198611022a09245fa894b09be01940c8814e89bf016c01d8bf511ba23ec07286eb0c2a143222ac03d094a100c449813d099613240ec81ed065e005c3ea8cb9110d1126449803d077610b45d6848108aa234c0f6801f143e03b41b74177807a04f44e984df02ee103c216848107f20aac26381d90dd50aae17b844882ef016c01e813d06060d4c24a8a07055626c455f8acd0c2a4764702819502ee4cf2155c03d027a0d4c24a850d109a21240bb82aa8a1b1a9c56044df869225a2252c13d02de2134537880715a9115621689d6889f110c99592ca882300ec19e8dd31149103e5488b4115190aae02d8bc105550d96416882a86670f9c1f7818b20690ba623e83f905ee131a155d1712679095e1d08256851708ac076427b9a12132a12bc043077609ec12b8a6f06da) (q (ReplayFast.packedGroup 6 0x209c76d92d2905b17f44128031104e2cd23a4c5fd104a00c44138edb0e9220b46258a76905b565c40fcd4d14851d264128ec1002109ce3a48825104e00c476d801104e628ba40ecc4b1565203e0f0811884e7203c3a48031104a09cc008480f912e2094008847117de09da406c29b0205202613d81028c9b1d244128011104e29ec404864d154120264138803a306266c532464d93622b543268a7a8e071c0c90c86fc844f219c008405b821e0e7c1c5403b8076089a022c05b0089001e02d80068be700ec02d85f2826700ec02d81328faf016c781457b80b600ec2bd45058076016c28244ed80b613b23e9c03b00b62e8235cc03b00b61ae23e3c05b16011e6e02d803b17511e5e02d803b17711db601d805b114d1da601d805b17cd1d8e01d805b118d1d4601d805b13a11d1e01d805b16a11d0e02d803b11f11cfe02d803b16911cf602d803b16151b4602d86d08e7300ec02d89448283016c0a0463b80b618ea2a6c03b00b61532104c05b04110ec602d83b0874f00ec1d341d38076016c0e945558076016c2aa473780b600ecad5472b80b6411238fc03b00b644ca1f0c05b00760f8200dc05b0035086602d803b04311c5602d803b13ed14ae02d803b0a551c2e02d938687b3016c1ec427180b609c211ec03b00b608f2045c05b0076022a0a6c03b00b6053211ac03b00b608d236fc05b181d1b7602d93ca8db300ec64546bd80b628ca32cc03b1e51195e02d8b2e8ca3016c7be421d80b60872326c05b0076531a324c03b00b648b2321c03b11dd18f602d803b2bb5188e02d803b2839183601d805b20ed17c602d803b1a29174e02d918a8ba3016c64745cf8076016c90f45c78076450a2e2c03b19b9163602d803b2e19155e02d803b20c1154601d805b196d151602d933c8a87016c99d407380b601ca291c05b0076495228fc03b00b63b9a286c03b136d141e01d924889bf00ec02d8d0689a300ec02d8b228973016c01d91f2896b00ec62144a580b600ec8f1449b80b600ec880448580b62fda241c05b212d115602d8cfe881f016c87a43c780763fca1e0c03b1f0d0d9602d8f98867f00ec02d8bd08677016c01d8fd6867300ec02d904e865f016c01d8f34864f00ec02d9018861700ec47d43098076016c45642e980763e7216fc03b20950b4601d805b1e090b2601d805b205d003e01d800e857300ec45841c18076070214ec03b115d0a6e01d8b2a853300ec02d8b06851700ec02d88d484f7016c01d8bf484b300ec02d88b884af00ec02d88ca811b00ec02d808c849f016c45b421580b62332034c05b00d105be02d88c882a7016c598410380b6317a07ac03b00b63612056c05b16ad021602d8b5480db1a94add40558ae23aba018c8270062209400881030ca601545ec806d01ea02b40a980850c3a188427e80fd012a01ec722829f04560a6c9fc41538062040c329874301ea0f04421882500da01545ec80ad1142004430e862109fa03f404a807b1c8a25f47dc920d04ed02b6056971a81eb01b441380310206194c5ec8055104a00440a9874901e9054e0368827104a00440428827104a01b40a980550022150c0b78aa105963a3c13b8d9f053105be02d803b104a00444138c191362531a0a9c01114f6306453a40f581ea589413b40f584b2095a042c4ab1832262a036c0310206194c5ec8055104a03d404281531f2a09dc9a8862104f62d2c0c3873d00d9054e412801101ea209c0188055049a12ac358827b2b75021601881030ca62f6404c882501ea209c01881030ca60ef48d284ab00aa209400886b1104e46ecadd8cc108b239c43d596ed1bd9015601881030ca60a2c02a82b9020601540188653137601e430e8621276613f4afc80cd24ca0a74115815280ab209c0188103059221ec145873d0ca626ec10a882500aa1f1cacb8f95177e02140b7861c83e321ec42440858e7a00c43298825013e17ac04e824f06724434042855709fa05ec14e90e32c3d02162f5851f0ba205ec40c82d92c3d0156081828b0e7a00c432989bb00ea01e44128085066a226c8c180551f2a09dc9a88c4d03e2279400b85eb0ea22072042c03102060b2443d865301090b2e19f8aa0810b212c2019591010a1882164c215104e20944b8801085730ef48d2428b904a0044413821524f612aa0bbd6b10e3e2ad20b7cdad0935040e413828b020605bc3e8849b0516040c0b785710f562094008876302ee05e46c3840082ef05bc3d5882500222c4c13b416f82060a2c4138031053205dc24d86790eca3fdc0b78c8082ef040c14582b9278e00c44128011053209dc238907b02ee5a5407c8c2f194d0ae63cb89e70ece4544164881b105e206214cc0312b024f1c0b9867f1696069c0bb41038532040c4138825159e2b5479d96c9104e20945678cd500210a66081882500220a6455d948d21410a6641280110d620a2c0188299057230da14cc82500221ac4145803105320ae62a4873f230630b41e3833700da0c2c02b8c2885330a6413b882500221ac42a4887b104a0044358886b10ce1164425840307f25bb4738917f00b600ec43d86fb248e08844638a688533209461180108517040c41288270956271c0818825104e12ac0088c19131609ec61194f484f7209c018882504f601e42bc867f26c6288c24d8e8b0b9e16a45b48625161a033213dc825104e) (ReplayFast.packedGroup 6 0x6143b783c315d659fc55c43c388da0f0c1b18a8088db2a2c2368a948787491c1a183c3156e294c23a8c1b075e2174648933704f613cc08143c387860ebc524846d8f6a00fa1e1cd35215a11d4057827b122644f4708820483cb2acc53e8a910bca1ed469a886717321adc35a847304f656743fb8913040904b60358b9d187a04b206acc3d1e12031c13f92b906c61d14020805727aa03541e181e5088b061496543c3888a12fc25d92fc86c729dc800803e83cb491c86d87b50e4e2f2c3f986c11066178413d8499020503563318bcb1cea2632063c04100ae4f5495c8c3d15de031c06a81e50ede00920f2d2b927aa30f49f4411b82a61832063d2b927aa3c2461e811b004a1dbc42f80c7088a12fc25d92fd29b5010613f93d5257230f4106804103ca2af456b8d651a9e13a4570862501f22c6c0638dfb2bb901060208ad083cb30f410681e51dca2f2a0f2c7b527aa4ae461e92af15a6357c566803f0ede5774096c579144503569ea92b9187a2bcc55e8ae11536258c5438f751a9e2b5c1068a59075e2e9406a868513922bcc01293370ede208c0b7885f0c0a0a74201821b06bd0356096882d04fe079406a427fa57230f415241e5a7aa30f46f0820d078504b69ea92b915e62af4a42873501ab41fc9ea8c3d10da2af45708a9b150e343476d820d14b204b406a810702c61814064412d957a179437881e515c234343548f750d5a2a1c4e4827f010a04ac096838506c60d8429f853d08da0b04279840e90db1ed4067482da5722ae46b58adc84ff272455e8ae11a1a3dd4356808507110836325820d0c9620b49ea92b927d2192c44093d510da2a545488d691535083641693d52572217c31093e90806034c1068f95170908361e28f092572217c30e8621097e2e7427f85a101de1dacae1820d0e8a09fa292c5251bed22064408871259643945ce4881a7aa3e52438c0f90b6921b67409605259615e45ce45ed875a43622b0c7410bda15822dac3c50b6917ae10a891a895f2b5456884ab019612ba2afc5eb0abd214e20d836701a6348437e47518f5a3a6c3aa8fab0fea1d445f148518f760a6217dc2fb1dfd03fe4148acc813f027c04d80fe909f17dc8ca438190420e0233dc6a50cf63b6a421c7e10ad920fe49f8102846b079c0f08234906b2f6c42f4831812a1882416ce811635209e88b80d080e301c4568482581f6522a401c6a50d5619e456e47e192820a623bfc08d12360c7a3a4c03115e11cee39a8c010b1e2592333c4a7057a01ca2c7c1e10c91044e089829a856f29f49378a9080071c746a08ce50e3a1cec5cc81bf04b2252414c87b51d361d54425884903320adc2c7866702a6000c2b5473b8f6a1fd4171884e8e4f1ed484c87f48ca71cec329472193921efc4dc46d5845204ba33acae5072e29fa00dc77b0035196e9df8af28ca71f84572464d89a602522f4c7b92be114ee11b80850a7602d228bc7810efe040a1decad32b7e1a9c01e8adc84e719d4338850d0d1205ba126cee10a2e29b2113c1e703c2580408140599c3611543834035a80a18d2018c825002209cc01a8059006230645554031806200d41268aa3044e04a402c8825104e3b6c3a48010849b01644128c190021089e1138825006a01640088c19148d089e02c8825006a00c40878d450e422a8a02cc825006a00c44138edb0022011e60b8aa0806b20940188011104e3b6c023812900b22f2c01a4059808e04a44138273044e2b54018855b159a565c1de8059049a29ea1dec9b10da22afa126c0470252209c113901b100506366f682a1110a0fec26588d303da3abc41f807a808f089c023882704e620942554047904e089c0c68a7b077a09cc56a80310ab6011c1268653060633dc55f424d808e209c113818d14f60ef41398ad5104a0044018855b1db6196c424884d0ede2fb4201824d06da5bb4132cd8910cd011e44d8827044e063453d83bd04e62b5441280110062156c76d918310862994389824110ce21c43d58849109a1dbc20180470ecd06361138827149a09cc4128031159a0d4c0c68f89157e194c32684aa831b20944138031044e09cc526855b1db62ac46868ad104ca460c532804b031909964128011104e00c411382731db6156c5268ab110ce1eac66a8acf1a1a2b441ca8831106a196c126917714ca0c34120804b0e4e0992113c273044e1b5441280311a9e2aec6a68a572b2e17a2113c227104a004436a85fd105a3ddc13b884d080630aa416c6870da91d2634385fd0c22104236ac8250062209c76d80110daa2b0467d8a4f0e92565c5e58ada8e9333f455946d580621b545598825104e27fc1138719232a30343d589e912f11b56113827300622b7c41280110ca614c456d91831336299a113c825104e00c476d822714fa0ef436a874913ea2acc02c85151baa293a3a4c031044e20944138edb0606207401882271582209c36a88251db6565c67d8a4e8dab00c4412882713fd089e41285fd0062209c76d8cf1104a1d2436a822700221ed401a4227904a00c44138edb044d1b564128031104e3b6c008882d0daa219a416c273105a565c417cd4d14ad1b563d5882d077a46943298825105e1b52420d6ed0ecd20be2fe882e8dab1b549478d04906f0a74145482d904a00c44138edb0022219c2fe882504e61eac4168abb1e2220be34388250062)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7740858130915306ec4544831817229f20dac9d50c2d059e22d84050682376c6208dc306c200541f480db036a059c41188f30bf20a72140c04b01d103ce14080f28e570a0441840ad8e46376428a906f181a1c343e080ac8c6f41bc28a87070c6e1edc39548d58202477a469cc6101dd21fe7cd887f15c1126624c871d1f4e1dc464287530fea241c9588b0922f913862708624919b3d148a981070109232e1a0915c826b0fe409a8764919301fc3b2413587f601fe15382a1026a005c2b9921100fd20fe41f856a8b4f4b3414c459f8b4e167a402c47d1009231e5668a4f079a390a264c3370772132245cc78d02a516563f389b515b231543b98dff18b250e43f98199057a16542e948b3994a2b82458cbb7106114c61ce8aa2893b00c456e849d0742299a24ec03115ba1c5c4598ac1108a04f429889b5116244b442487830f1a21341c78403083e127445c806909ea254c0a748b1954600c44598ac115ba211409e8531071e213420188b909ea2acc02188b09173184c30c80d32bae3e42459c253006214c456e89b511662acc1ce83a31546293ca4b8a9111722b6c19b88c710f61dbca4b8a9127522b346118ae111261f3c3b291511035231e07d884b0806522a45cd0950e5e17943c18d33211a43044b2869b05ce195a459c53100622b74b0c88b18746293a440d095195a1dfe23a85d997461cf2298c03115ba0e5c53e435b8df60d6c4254497800a2a42232ca4f0126299a1f0c10b04f509562328298835b256c1a58384826700c456e871d0df60844099841b14fa107420f803115ba100c38e92b1120e06b41f08ac0835b26d41b68373071e034c07d8a4f03d204dc098810b05d200e49ab86f0826714c4570803115ba100c4da8aa3035a29f48ff82112562241c12a8a4f1c0a0e8c0998a9109060d2413d846f1fa904ce527803115ba2a8c1d1812f175a0dcc5339243035604cc41483cc85c306542e942558422100c1f080d5158106b60188add0e3a1bec0188add0842108c38e89b5256206b44b285d0835b452432b8c9d0ba102e622d840500622b741d484a306860d840c782550942473463389b507ce34040fe81ad01720b845bc816711ea093c12b85d91165095656d840506860f540188add075231d422d84971102319c1b08dc3187e4734250801304aa02dc09588b0892f2a44202803115ba0ea41a187e7092e116c44091af29ba1abc8e6877f094122de489831e892f2a4424b862700622b74548840507520d0c3f38c6706c23ed422d8dc3187e47342508fe904aa004c05b88b182320c7c48c88ec892f00c456e840506a6116c1a4839d092a1f9c4da8acd18ce370c8e684a1042208dc0fd825500260c34533831f092e244c36c881c910707a4527452d937e2acc37e84d5159a17fc32a852c861326d416181030dee0f049f641c5868207140188add15c20d048ae8b8325ba18244da88b1048e22dc14c88831fa60c2245bcc1b15c122d660d8542916326d40188add15c20d048ae8b8325ba322460d860904f60a6412b8103110623b458c88491fa6166c6c58118915b22b434f9638915b00c456e841f073a0b0430489b5020622b44108303078207ec64388af90522b82456c9b50582107c0b7841b080608442a086172b9a29f22a0c4f10076208a1f0c6090a810d760188add0e521e0c24788ad14fa108c1ae913707c122b655182c100622b7439488ad15661e0c24789b506a6028c5278b1f0106324c2e948ad8f0600c456e8729091e182427a8de90c2522a60df8cf2914f185c73c80e484db1a941368eda81e71874310850101e601ea208ca6108211596343866d0aca0c52452c7b305310c5618a8e249143389444dc78d06291f5627586f88ea33a6c38885690ea10b7e6e986e91092213416f85970a890fc62448487002e1f543c9876707e2216202fccc500be44e244bcb6f158d09aeb5e826a9107220c348868d135a054a441c9b515821a7c0a9488188ca122c25147258fda1da4317c4a1036212a20cec46717a6305c39292c710da53740ce828b069a23aca02862f023121b612092d8907b0e741a08361239a31c4735816f016e3f8a416c39d08ce492c60b480b811a246a3cfc97d11051a2e2b2868b0cd91e6e1e28e228dbb131c40584ca8c3f1c5cb9140238d36008a306cb710d7e09ea2f0c29d1285140e05b838683131e7c53f4165817206240b244f39ae22a7225fc6eb03d21f1a25dcd7d2435068e0d181f688e713dc3458cea88db2dc419e829887872b2409e8dba875f2f7413d95168727242c14c436381b6038c406427facae11520f2cf750db904b61ce8aa6806700cc0968b1b0f3203f470786250a06008404c883c825b4c4401940d58776187a063c7b5072501069ea92b9187a4fa47848b1b0f323b0c07e80990966477cb76926e80674ae461e80c7008210cc01983c3187a09fc0638041086604b401993d525724fa4965876f030a280492380d5156e0e4c7b28bf919221bec27484eb0436088c312810302de034c14d850d068e1e6a019c033259504b6540885f0ede0d8a020c0c7187a04b402090011abe29f2020cc3d25720104063812d078607944de8ab714a60e4c54a8adb1756306c1d781811eca0d0c99b832e83cb09fc063812d092a35a40f243c395d635a456e412d818e010495c827f187a125409692cb10be) (ReplayFast.packedGroup 6 0x30f456d816b8f5a1262099c6c704ae259a090c8290605046eace831c815b01f453e849700622b7403e8a7d136a02b457080cf9caa306c87e8e170e7902ce3b29151103102b624e807d14fa26d44148acd024202b430085ff0d5e1acc3158085191102b6090803115ba12744148acd00fa29f44da80cf01662b640568ad900622b7442283db0e2e4a6c64890fd0ba1033e56686010bfe26d452788c716c23a5c0038241048e021436c937b206102ce0598adb0f9e56040678ac1018e01f453e834110522b3424088930062127456e89b502362acc36f84e920d61874312840302960632090c07d232a29f208dc65501e5033e03e8a7d093a1a5c067860910460c0c41481c4819f0d5c42640b3816638fc03e8a7d22c239543db89b502661e24423811a816702cc129803115ba01f453e871d092a033c3f291611caa00c456e871d136a195c1718708819f00c456e871d1a5502ce533807d1b2e29f203ec49500622b740678adf093a04e409083d501662b6c0b5949703be299c03e882915c21ed477c407d8482293c0188add136a2b341e681751df201f407a41df81662b6c09080cf15be3b340974175968e0e2c410834b069a0e04124861108a905ae0598adb019e2b7c24a823d158102ce09080b315b205d43e78829090205ac5668231060611243528cf1149d05d63f38121085a0f5409c80cf15be12740598ad906a612544da8ae11c2e306cb7d827b05320a2c13280c7292e293c0b587ab0fa215c470d8805162a38040ba8c0509a6299c0e0803b0482077a0b5c0b315b2031c090816b2b020d7472280fd03e50d7621687650ece170c2be807f012a2c54a11836e84cb2b7c560813d1976213406ac2c5123e252c2128065032a064406a4121952209945708e1718360482132ca91069220a44b4826515b620a4566889315220d240678adf093a02cc56c80c706ba367452783cd168e0e2422c82410992299a1aec7cf08824d9421f8b371c8a167c7e74265819e2b7c3c1884b026704cc6c8423d8f0635441ae823e83e710b41b9836f077208ba0b5c42d01662b644028e1922f62c54153807f1e2605ac7574121819e2b7c0188add136a099206ac61909ea053a067cca515c202cc56c812115b600c456e87b5019e3be453340cf877202cc56c812115b6329457087b50272033c6048211123902ce09c81f3159a1d341a98495136a02cc56f849d03e2326494d847f004604f434e8403042203542e983cd069243341c481fb047902ce0f98acd08ca2b6c05988b288cb07cc5668e671522308c9cf8ae0847b4254232810306921b64308909508ca08f223fc781144d11963c0963083e720a4570849506a604e40f98adf1c2e008c3a689b503e2326494d869d0582040c2e98551162507ce903813903e62b6c3a68353115e31547328f8f08b20adc1448b6683e72b6c1a9849515be22bc3a68f8f0b2904e6018871715b904862218816818f031c09093d5154604e40f98a91017229f443b925083e721dc13a412195be12740188add018e04e422c8121152207cc53e8829159a0d24403838714ce0f341148092824300c456e8717093a031c09c845903f226d4154944d09021f64551876725f2187c3b7884910961bec587869b08060844385855314f9031e09c845900622b744da8ae1018e0aa40908adf17322b6c43495e717a61eac35b8eb10ece06143b7884b0e2e396c39e41218062031c13a82a915c204e422c882b09c62b6c43588a31aee1a9423f803300820834285864702421912063c13908b22b84548846515be21ac43480c7187a1232232c03115ba26d443586b70d6a099684a8814827300c456e89b504ca2b7c09c8ae11836119453e8483152232b423a90950e79120e5708ecf05521eac8bd872c827300c456e871704ca2b7c01089b510522b3409c8ecf0f561f6c3e787090e0e27840d58adb0a363b3429d413980622b744148acd04ca2b7c09c81f9136a2a444188349100e29f44118a670db208a40498483149e2b6c5f08231154511960188add183626d487e80051caa2a4439e86b72bcd099623282651db6168c57084e315b63e344398a9089c700c456e8c3d0f262a8c182876b0ece217c2e684e3080618743258ccb149d09962d1846515c221d456d879304c921d65e58ae090e73b3c70c86412a2a10f450f45a388ca2b8414482a91522168c5518c3d0de5168e5708031092a02e453e925111461e4c42f840308c20d241f34465a7aa2a8c43f8a7d10522b344778a9111da168c10589df17c211922d1c87f14fa23bc5488829159a04e443a93d5154600c456e8021136a21cc2d185ad0692370c1ec882291df0aa4937487f827221d49ea8aa301722a444398ece90eb09d49288a9114fa20c605c8aa327aa08c456f955315b52056656873c827321fc0fc80211d9e04e4548820b10622b7c47786d710ea205447948ef8d4a20a4795481580622b7c24e8a91159a23bc3b280050b96160c1a48a7d09c6167cb2888150e8237ac53348f395221a944da8adb000a120c53e88f3159a1b6440e86332c320f32479c8292b762b82418ca910d4a3cac43a93d524a220c455148ef8ede2a4456f884b22d2100c2058a7d06da2a8c1dd83b9149e5a5c53348ed80622b741ce83a307420e5c5518a4f14ce29f4221822901a9074e0e9870691b308449558b2083bb)) (q (ReplayFast.packedGroup 6 0x2b7c24e860900622b7400a8a7d00fa2a8c4da8717016e34cc6cd8849109a44b43c68403083e05bc081806911c225dc4a98825149e07a467c80e90de2053c2d985350ef238c205bc01514fa014456f807d1546094c24e8ae10d3a1a6c05b84e9018e189406980fb149e07a409b92db004d02de0188add19221e0c3c780b6818f00c429784e9263d02de4da869d0d36054c48a803115ba1c5c03e8aa304a6127464886fd108e08446d180931105008e0188add0e2e014406383db15b2005453e81f915be00c403e89b51092008c34e93070df24a6c42584e90582189438580fb04a60f4a028c03115ba01f4551839d00622b74570801514fa4e7c56d80b706960d241a68a9100a20dfc07f88d923bd03fe03e8aa301a603ec4d38a4e80a329f421c803115ba4e7c56d807d15461f8c4da92ab16421be41088da923be4d2406980fb04a6293c11281e9026e23fc482829b118213ac02840b780622b74570801514fa4e7c56d807d15461f8c4da80b70ede1dc456c80c701fe2fcc54840ff8ede208c22d8dc3187e030c07f86fd0d9e48bc3c2878703ce089c10483ef04020a6a07fcc3f018604146e1845b0c1208440fd811709a60a6c007820901fe079c7d44117812a0dcc7ec80d0801f003c46b40ff818617fc36c81170c56070410482990bba276205bc03115ba2b8400a8a7d273e2b6c03e8aa310461f8c30489b516421be410886cf016e2a4422d8c3f1b5206b4061829b001e23fc49588d7044a18ac79f80f5972e13e205bc07d1546477c06980fb149e409c07f405f90be100c835401581ea2b7c570801500be02dc3b88ada816f01f455180b926962a4202fc34100fa2a8c0188add01722a441d489b526962b6c38e88230f5a054402f85e30bba002c05e83611d3605f420c883e80bf1c743d681510bc6177474d875516a62cb426d856b0402178200ac07d154600c456e80b915222b844da801508b2121c2448f130b5a0d0491f882307b203fa00acae100fa2a8c0188add01722a4407a8adf15b2017c56d871d002a17a44da80b702d6105c20c86f90df6241c1aa88230d9e05d430080fe82eb1bec10d86f90e8617c414d800f0532235c08186b3172d05ae1a0803115ba01f455183a901722a4402f8adb0e3a0d84222816b1582036c2f8416b80fa2a8c0188add0752364c83540b795c201f4551803115ba02e454880f515be2b6402f8adb0e3a00541d485e9136a4d3c2c480b70f561f6c01f87f30fea06ac2ee8649053224b41a08ddb0df21b3c27c40b780fa2a8c05c8a91087a4d3c59c807d154602e45488ecf08062cdc3b282a707ea15cc2bb85a1002e00c456e807d15460ea41a0836120d6034c4138bcc80bf1f3c445879300bd005656c80f515be01f455180b915222b843b78015156602dc56d87cf1116017a05bc07d154600c456e80b915220ea44da871d02d605d422c8487091239ac8e184a109464a8c78983130fda07842d683411c36347414c833f06c202dc7d2417582d600c456e807d15460ea438e8ad915be26d465981d30f561f6c0d58175068a0d1cb41870708aa03fa0bac07d154600c456e80b915222b7c9a78589075226d41af817503662b020bac2c31bb6040c10d817483a72b7c03e8aa300622b7405c8a9115b205ac659843d269e1dbc1d48ecf06820d840698885166e1d941fa85730aee1684068801720d6445c5e641758782208a00ac01502d7100c3b7885f15bd00560188add00fa2a8c1d4872315b22b7c570816b002a16742ef859b26163604374853f0a72078428a85bd0d8e25ac4618259009a004c187905c82d700c456e807d15460ea4391852f0ede26d48e181e708b212a418682e502d62b6c2f28c01055a1bc40df819706c20d141a381d282d71f3c445888710364d0c2cf85ee802b00c456e807d15462b6456f80b915222b844da816b038a2b6c3e7888b07e2221c442801482d700c456e807d15460ea456c8adf01722a4457089b504ea222c56d816b0586282a0b5c5e500d2054c4b087250d4614ac83a8d0c81eb2b840b5803115ba03d4391807d1546311c34d869d0836212c4da8a0f058605bc03481031052252410d86f7047a2b3200ac03115ba1c8c297807d15460ea44da86a50da62b3440e906f0a2a2084300870d06be0054161880c81eb00c456e807d154603d45598e55136a311c34d90fd00d2252410a891b02de24bc08183a9161e04e40ba938b149e1954429821b0dee03fc11ec6d923ee208c0efc347053905d6559860900622b7403e8aa307520884815885309f2191c296416b80fa2d8c55140f5908a01f4551813d188d02b617487d70ddd01f60568adf01ea05ac560817500fa29f44148e6715c22b6c3da886700622b7438e8ae10f6a26d435b86b50e1209242a186bd053103d60ba80ad15be399c56d8175015a2b7c07a832d20722b8207ac03115ba05ac5608acd03ea1c74181817507aa01f453e8495136a22a407a87090d7a0bbc14c416b815a2b7c0b580330a5e05d461e8adb065a2b843da803115ba1c7403e8a7d1732219c0df86b5068211dc145893919461c1a0b5c03115ba01f453e80ad15be30f456d8ad9092a05aa0e2c4f50e2e17946718c910442088c10d857b0a7e15341b293a4831b05fc0a6417582ea2b6454880ad15be4f5461e86f315c105d60188add015a2b7c03e8a7d092a) (q (ReplayFast.packedGroup 6 0xb260f3858e84e709cc3428670834b1d8c6604169841605a20a3c14703490b1e1c98292856f2a846a68a46855b29046a68a64852b207c53d42818d062a7a13bc4d70b5d09962ea801684c709dc54b401180222bca073c02b0fce088c10d8221104617dc28686030c0a245c0e082b911c6098c54d8aad080a368c1b081e903ce039a131c6ab1756219c3e4846d06722a2211fc8d30c4108f61d49162844f19443c891c303ce25cc2358469203a02320fcc7b32be1065e1d586eb0206065c20c836083a708848a485ed06be065410440b78dd227649ab8102812f054c948407da53205ba037c6e90c6216c43b64015802a01f4551809714fa02dc03741b388aa0d1cb2740b780fa2a8c00a80b7182d06762cd8650816f00c456e871700fa2a8c00a809714fa24ec9638c1b05320ea435880b70012003487b8a3f12a902de00a86b100622b7438b807d1546025c53e893b258e306c14c827b075226d40ba80b7238621a4081870526ae5c641a08d1d280a05f606182d082eb1c5c1d493370c3e088c1a388650dfa070426a870682d709ec0ba8dd30756040a04bc097016f01f41828014812f01f45518015127602dc527809710d621a45e9817d02d62b7a0bec07d154607a40188add076a00544da924d083a129c17381758b1a4c2c3ee416b80fa2a8c0f4803115ba0ed41a98845094e128c173873f057a244c48f894b085201940ca81990de21fbc97885e6816f025c5488353002a00c456e807d154604a418280b7108a10e40b5882514ce24ec0ce416b80622b7403e8aa3073a025c00a89b5158224ec05ccc17183221a45e980b90266185434c86e30d2a199c41641338266237409c80e5032a470209cc0bb0a0504ce473827b20d20bc41c540b9904202e2090c6150a9602e62fd82d0816f0d4c05b807d002a0c149d48986816f2b7c09e80b71099025e0188add00fa2a8c1ce809681431184283849f11e2054c1599048812f00c456e801500fa2a8c0508f4d1aba025c5308ac108c226d405c81e9199a129c378840708120b9c39f82e90206244c27b930b063e1cc437c40b9802a01f45518461179e0a8a050c09700fa2a8c05c8a7d002a218c5308f4d1db602849d48a4e814300c456e807d15463d346ae8461136a07a466684a7080e102439f97190205025e03e8aa3002a1184435807d154600c456e80970812101c23089b50d6e1b8c6ae84a70e7e040c2ce85991921025e230924b1e99008e1a4845b187e0f9c1f484a309420acc05f8226802b02840118ac100622b7403e8aa3012e293c0f483b5002a29f457089b515be04f496f92db1a662134424812100d2254c0a788ad19c503fe2d98132814300c456e807d1546025c52781e9076a005453e80a1080610e4251845b152102860188add0e2e32cc0118ac100622b7403e8aa3012e293c0f483b5002a29f457089b5273e2b6c37d821118d20dcc06981310df213dc27880a10bea182c67c92bf037a1b1c4b585e904b10286411861503fe030434c84df0e15025e0118ac1002a29f457080a101fe04e411f8adf02d62a4421c8175012e0efc533817d273e2b6a0bec03115ba01f455189b5063633b46ca8f5f095218bc179845903ce0adc1748289043e0b1a04bc03115ba0dbc1b680f70422216c44592cb012d05d61c792bc82d726d40188add00fa2a8c0118ac1014203fc09c839d0692116c61f84a309420fa41f381ad03ce02fc1598b79193e089a090c76f0b121e343c28adf15b6442c66240ff95c2008c09080ff004601f45518ac1014204a400a8a7d15c226d477e8823069244dc1a58a9102d6118c0ba815103ce48ec34c8e790de213c40e084b482eb1dbc3c7878715be2b6c21c8cc482d73bf425192a303ce05460b7871f11c2229a08bc1e11152128a07fc03115ba01f429840a1802a008c05b8adf14fa100c0188add15c2028442f885b0ede222c08b82c101fe452c04b411780622b745708adf002a100c42d888b0fc6217c3b7802315821a5434c89b500e6040c08b826324ad045e4da86f909e2190a063c295066502860118ac115c2028406381211df902860ca80a0818f008c5608015016e04a457089b5018e13c408b80730206028430792570c85028641480a0822f01f4551802300622b7400a80b715be2b8420382c1058a2a449a58b2115b503fe53e948b13b6299a063c6130c3217ec07288e3049e0b0416286fe816f04a4560807d154626d46f4841d083e21243c6816f11c202dc3098b270c3102de53e81291a6601f45518849016e299c1df841d136a107c3c6806912a605bc470810315b6211427484f509e22acc0a780530e82076406381f900120394314864f085614842ae40c790921e341e088230aaa185205bc07d154610744da841f0f1a01a44a9816f117e00c456e849d0e62014410b830880a31ccc0a7804f093e099a011c01514fa008c05b8a672c324ea4559911f1599008e03e8aa300a22b7c24e80b714ce008c00a8a7d0c1226d452781e925b6031c42689e309461a7434d830f02de054c47080e90096096c559872b0c8e2b3416488c6818f01f4551805115be00c456e849d016e299c0f492db0e62008c00a8a7d0c122b844da8403083e03fc34d884702de1bec37c892f0422031c1b9864d09f103fe0f492db1a6633e4b8c86f102de01a42d988e112a60a042f340b780a2) (ReplayFast.packedGroup 6 0x5228ac6810029141e38e87088a0708045bc44e581fa0dfa018c031281d138e018889689a700c433a44bf80622fc2126c03104990bf601882fc894b00c432d43bd80620ef224fc031100512760188810893300c4aba434f80620d3a188c031062104ee018813a892f00c4759402580620092246c0310c590a9601882a484f300c413c448980624fc2243c0312df9120e018945a88ff00c4b284473806253f2236c03128d51196018934888af00c49f4444580624f4221fc0311e610f4e01883d2885700c4536442580622702211c0311551101e01888a287e300c457243d180620f421e6c03115d50e96018889c871b00c444f430980622ae213bc0310cbd09be0188ad284bf00c433041bb80622b1a0dcc031150504f60188a54826b00c441540c580621d12049c0310e95021e0188af8807b00f4018803500221aac00a86a515e22b1c34b8c47177a2a0c3cf8262807b00d460b8010806b1f3c3ff8087006a20a404980c510c613ec01e813d002a1f9c0dc813515aa2b2418783a50e82014c2b741b9805a26b467589b0826b04d44508abe826b12fc3548b45109a184c20f841d09ee1b4404b8d80818b04d401e801510c61c5c5ca80c515aa281c564830914de25bc6b68b7f08e648ec80883b30a3212e2062c717027a213420e841f172a2ef442484fb0f1a040c4118bd704be02fe336867303720312049c829006a1ffc04387cf007a00543a687e70126134ca9987650ac6139409a80bf0d0e00f42ad80150fce271418781bb074a1d0422b40bf807a005405f8ad5140e17f433640bf807a0054431874d0e2e213420f841d172a2124022878d12fe05bc1ce803b07e1024e0188829006a1ffc04387cf007a1f9c04980bf04de2bc45418ed5188d09be01e80150e9a1c5c1e68b9507aa280c05a826f071a2b5450393ef0dd617f4336866f0dfa079c13b438d9c4a311c44d8a7a84df00f400a874d0ab6101c0dd40bf807a00543ff8087105218243f380bf071a108c2038c4704dd108e1d28ad4817f024c01e80150ffe20a405f855b0bfa465418e4407807a1a1c00a431d8d0e2a1205fc093007a00543ff8087105200d43e780bf00a619543b28741063a16842b0431d8b064ab42af40bf861e311c53d8d4f14ed024e01e80150ffe021c41480350f9e1f9c05f831d080e03ec04987170422108a187d66d061d108e7098624880f00f400a87ff010e20a43f3831d06a61824137855b0d0e0e9601e80150bfa281c8eb426f874a281c13743a5874a26c45268717076a07a467c884d2e321ab4354841f083a05bc08186f111c209ec04b80e907b714d43bc43a58d4e33e44ca88a0863b00c4569838d006258646a78ab8817f00c401e80150c1202fc5788ad3077a29b476a803113820c741d2912d1eda0f6c28c8d6c87b705bc49785fd09be312c27c902a874b1e34712431d8bfa404433740bf807a00543a68717172a02fc2ad868703750bbe28c83a513c106ee5bf85fd14de1a243428d6d1a8a0ecc28c8823018212e425281bb2546194205fc717172a00f400a82ef15aa281c53786eb0bfa35b45c48d452d421ba41d981e70cda19bc28c80bf0b1612e2177c031092a00f400a884d08060bbc18e8a03012a55d218ec495063a0f6a177c84105dd0fc638b8823235e14341f7c2471c3637242df87cc87bb18142fb83412402086c28689171b46079c0f4865887b733e452b8bbd14890f6604b86f0879f03b471943cd892a0f3454c8a6f1dbe2a121e6c03d002a56445c9438d80622bc476a8a55077a33e21bfc6210c4a191c90d4035905200d2118c8231eea2d0c302829b228100d61188e45030a1dbc3ff8087007a005471289c515aa281c64885fd073a1c5c01a86fb104614640ff834d053635145cb837f0c3e040a187cd6d15a908c601887ff15e21dbc01e830e810f00c43ff803d010e2bc4118876f00620c3e76a884884631ffc04388290f9e04d612f830e810f00f43a687e7026a2aac61a808700621c5c4d2803d002a218c92c8341109a212421184210f1a040c0b7882312ee14341238e1b0e1a16fc71787cc810f04d4043803d002a0f545558c3510522694165838c826b021c1ea87cf007a00544148481079a08c43528135150a2674343838d9c4a374c1c6884c826b3b3c01e8015232a17f456a855b109a2124201876f02690f363e7958109023b3c5d681f3060a067c7224087905200f400a808713422a6454785fd0d4e208c7128dd306822e4c1c6c78d0a89021e414803d002a218c3a687e7192620842fe86050c0626c456a87171c4a42545c9878d058a040c0a988e712ee0a6c1238e1b0e1a16fc2ab87cd071a3b6404383a302310ea61ee8822874b1de43e6439390520e2e6bc8aa086bb242414d90c9137d07965bf81e486af00c49af83a515510ce69af950d1a9e562218ec2cb177a3bd2187c031007a005456985fd077a2bc476a866c861300f400a8ac9027a435202cc17f00b10c16464876686070ed452c42f995aa503431842f18c26185406f871e85df00c4412934885d32bd41748aef187a2ab452c8011073a4ea4543834105de034c07c836117b6333a177d06714b10ba652c80110fce0bbca4282e885df00c4a4b834e85d32a1c3f38a5915ea0d04325801120ce187406980f909d20d8417c9454806f00dc55b42e3807a0052168c3cf0fb5)))) (q (q (ReplayFast.packedGroup 6 0x22ec2ae804d0a7d195e2af8397133a093403f8a870ad60ac43b78253097e125454285e5007e1fe43de8d330d3a1a6c32b82bd109510d632784348d93389417146c78c9e1fa2223c4470f351b162bf852a8d7b38943a441b182e6170a0c9c4590bca1cbc24a86b91a1a30040ec81930362131c18687f90fee1e1c3c287bd01591ae635b86b510ca1fdcace909910160812208c6ab0d0e1042345c60b0d0315e4295467fa1fa395439e453f89ea14fa2acc7b50e3a1c1c4118bcb0bf217d42fd85bd0d6e0912228c3c10c2d056632781591b0600542288faf0ab10c1e02e8741066e0c1c08e467d82e600520d7d23d0d621cd42f28f3918022f943618cf3035e1f5c4c8830a8a5b53c453543ad86a60eb42964679880e216a33ac80507f519c629983088cdf34a4068417b82f6170a333c3f904c518be31783f0873f0e7c7a54395872a04f232fc7490cbe098a331cd7904dd198641480108cbf00140dc465b8d4a170a32cc28922f50b1e17582c68c9b0fc463e84228c6318c40084649842a4e62321c43906de0db408080aa8c7b121c09e463384de146c00846318062175e24188688ac733941e644879a9a09ba1ebc6ab05bd0a362b1852a81531dbc243828d0152098c2eb83f107ae120c317cb810021174600f85d101d902ae1ff910902d1026e04d8169015518b63e286b510cd18ae2a888688baf226471a40a987ae0a34243876f002200c405485d68c1716c42d780168baf357421145ab8d321d622d0c4610b272e041f84569979e09ba2b2c52b2a5200522a3cdb11b5a57dc2e145399b62168483d94e30b865c6c76381a11b71146e66f83f08a2719545ec445f99be09ba04fd085013e170a214c1e703c220221ebc28d18ba121a1c1c51920a90c6e553877115490a361f88771079908d63b88ace8273351452641138bfa23fc481827b0d7218cc7de8112822317944ec873b0f6200fa064c7770eea079c11a8153114901fe0dc8717019200d4540807f0f6e0a34383407f827220840648035150206e42b28a750a260444422874d0e2e2674171831b07062c8495886f90ff213a42eb85930852129c2548c6908b20f5c2018a7300e64d841fc83fb030a01ec03f8b1b0b5510a62c981e10dce1b9414c866d1282151a1c1c31b0272032401a8a810372159453a85130222211438b899d05c61e143c3838303ce054c10a892303c2079c41082990ed25a0c3fb84290dce1b9491543838ede159453a85132442044218dc139019200d454081b90aca29d438b899d05c60c64189831b0f0a1fb43f882c9277e1c1c1c1828b12060d3404284d50e050e0e17186ad0ddd0c6e18d8313063206e459086f903fe089447f827b03c21ab45cb86eb0d1200aa18fc7b90f6e1c5c3b4827b125a03d464887870fd602da06cc717254e1a0c30984f112de1474122893d126a036412c820925610a3628d8c10848b147449b893d0382091412c4231870607ee41186050bee3dd438b8385048e0a6c49581610df61bf43c2820909f2079c344916682c30e141238da9046104e6411860b05c50446064803515022a1406582e281930b8c0648a8510f614e2064c2e30aca29d428980c911161f9c53f81b90e2e267408888212696216c53984030026116c4ef8dc3048e0f9c250850d051a245c18f41118a260b8c411856514ea0324088934b14e504461ea907e819329fc0dc8717133a2a047ed8df3277e2c840fd92b100c249b45b3871119da08942b488ff121209ec14d829302c2117c302834d02720444064401380264eda307c7c1172114f639187a28a730c7442445138aca12fa01cc5e5220a1fcc3fb83130072144c30786ad051622fc29c82c903d241ccba945398de24c2c3448648807317943fb83132b3a441429e853920e635d460086f10d5a1aa434480388c1f17943778f65059115964148495133a0b8c53d89251a9a35142b28a810c1e2a1418e8e251ba621341628d428acb0b8c01a8a7f0aca30f45424565933a29ec49285648c53445c00b460f8c1e0cb483f460f8fce15ac4ce82e327aa29fc87f86f9104617dc7ed9657165a31ac70d80610ea1182e2fe8c108acb17f42b24399873a0e6421543238d8a2cec6ec4205840a0c8a030c06300c105361a0814c836f1c6c0db4001868a00022f7c357278102fe41080be8bd31a747b643c98d620f222eec0791eb90c16501830480071dcc001401d8cc600722e8c663143d007e331801e8b9b198c36b40158cfe00522e1c67d002905ee0bd801482db05b400a417382e600520bcc179002915d62ba80148b631b3400a457f8afe00522d7c6c9002916062c080148af315e400a45058fce021a1d8c0290a09086634686ca82830d0c10c406180c2050210ecb8b043905de3f38176836f00340db400180020ec2045c08b06c1168e1cb88ca886f10dc1e6459f908a4bfa2ccd6f70c7916566e482628787198c1e1458f87aa56ea262c4c5037105c60b883cc8b17152c74645838bee1a2a1cdc3b7187507761cd81dc86c700a41b140ab902602aa2bec02d0e3d00ae015870a8af71954438407f855201fa096c12d079915ce38b80108adf2bf40dd456b9bce06e2169c2d304dd15863ab83f08abf5a7c184455dad3a06ea2add48500211556ad680108aa749c43a4454b9d72004229dcbb1084914c660384248a5b3b84215452b8cf2) (ReplayFast.packedGroup 6 0x29c21c5c50120c90dde0848aa686e3015c0628286851f0ddc147856b00210a3e1bb828f06ae4ea4137854f06e10dde1ab93a90a9e0e3c28783770ab60e745568aa106e3352c171428f86ae0e6407d8625051e442c27f8105071e0dc411480d102b6100c287813b04c60dec1f4428f851e0d5a1bbc56b06ae4ea41ce8aad05c60ddc1c5456b86ae4ea41c7850f0ab515761378f2304c5156e43184ad10d6153e1de839d0595143e21c912687330e6495b8422857f5864203847f10ae16a415f450587da2c3c57a44d38f6e2e42231c1bf25c5089e55a8aa510c626e420387e7044d10d6356829884ab118c12a42718d4e09c2183c31b0df106a63d2807b0c42069c42f419f975606a40cf8b9d10d621a4352852b0af254120cfc19f10d50b6e00a8b5f07f908ce42f92cb0f3205cc33e85cb100a08ca0cfcbab0d4a217c2e1852b2a0e4b2c2c0819f06fe46ea13cc6a3049e257a0d4c863080e30bc0d2c85710b60b6c29585c316b2507a03bd35b012901ae2bc876a801306a4004830705c6156c13781b9084a01dc26981a500d501de18382e3035212fc13c8076860f00240d48504801320a400442ff810a0a2c89088eb023100260d484bf00ee002413cc0a70e92156c0dc842518365bdc72a96fb1c2e0a6487e8152849b16043b241598e0e386c285850f053602d42c08b0509cd02963a48425189e1aacb7b8c1b0a9e385c19e8808801306a40dc800904c60014035c1a900ee12fc3a488990ab900260d48077097e00247338748801306a40548009061209e40dc4009849a12fc03b8337035206e4004806b0e820c1c02e80a5023a3ab417f824b2a3a22643a49333000a199a03bc1a9086a0044171807702b110d60d4807710c611b2158c579296101de00484bf285e12fc2ae807703520934035800905620e3c2b58435077915ae0d484bf0aba00244468457092d10d687284350982217a2afc2ff19dd10d632780531f9a10d22aec00910ad0e5e7c7826285630e5c2ad82b103520f340048f8d08ae098a29fc57f1009145e34c8695084e093c49044eb9f1a0f321cbc2b100122e3425f42b1856206a4171874906120f34414826f0d0e35821cad2cd10ce12d443442b18ab606a41e681b900d612fc15883950d6e1ad42d381a903721d241e6842509d61a7434d839689d706a40dc8749079a109442487890f16111e72a8152872b0f3418485e50e92109472a86ed0d360e541cbd16102a50e561ad83cc86f31ef4428435ba59a385c428886685631d2472a83cd0252125415886b70d6a4b3418542b1879a04a424a92cd1c2e219c3dd830a83df07bc3b241a9872e01fc54381a9056240041bc8de283531c5c1cb807f150e06a48bf8394863b105406a41a9872e01fc54381a900d612fc4ce80090252125461e8a8508223dccb658c1b1c2e09ec1ad831d0f560e56384837986f221a21adc84919a21a741608326863b26743c78103030a105453983058eca56040f7c57900f506a60d48397133a01fc54384bf03de1f2461e8a85040b212c4268e170f1e1a7439e41ef83520e5c03f9001150d06a638b839700fe2a1c00484bf162629cc0d48c6f150906a61cb824d00fe2a1c5898a73133a002412984bf092a2114425884d10d2219c70b831d0d3a11dc35286b50dc209ec35c85170b862a04269811b82f215c4182404d8bca046c8e8400983de09341cb807f150e12fc035804d040a2a144ce838f066e06a42af872f0ede04a412984950822212442596f719761a742ae86f909d213ac1ad8e4509a64a6c160802b0ba605bc0048c131846233a1adc0f90c4907be0f784bf049a01ac026838f066e06a4184876f0e321be20f7c24d00d6013425f82050e921dbc36481ee84f31c641ad41ef871e0934035804d097e0cdc0d4827903de13a47b441ef84de156c25f824d00d601340dc82050e9210941ca81ef1c8a06942694395897e01ac026838f0ab60ef41ca8d090db90e5625f824d00d6013410292e70e91081619b8bdb1132111a0d4c0530e824bf416c828680d737841ca81b8809b081403582a5009a1dbc25f853f0352083413c86f8835301340358309079a0a940d4855b0ede194c635453f835201342364533a32a06e2102c04d0352156c13783cd259a1b0c6e884bf009a06a42ad8495049a094c0dc806b054a0f343b7827b122614cc37d87f904460812299c04d00d60c242f283cc89c721243a441a9809a1dbc17186bd009a20a4137806b06120f3425f888d0a6610fa035c04d037212fc03582e303521e8429f84e3037643945ce823a89c70d0430484e28a7f01ac171804d0a0b06e41a08662835312fc03593d5009a01ac1718159879a032c3a4406b8ab601341e681b9035201ac26991951e821dbc07581bb0caa49e2075c4250bf617e46a08d910df655cc10d85e122f901ae25f824d009a156c23681b9071e2c6c035857b0aba213c2bd81ef00a603ac282864f086a0564a37863f0b85141613182d3984609ba0d4c04d0a0a0f32026c39700fe43c4158804d09a60e5c03f8a871cca0de46f1404d809a09341cb84bf163601ac0f7857b0aba06a416980eb14e50b4e03f95fe835301fc2918a8681d705cc43c81a901d6160400a404d871e12fc1268253072e2674094807f150e0ac42af86570ede00fc7ff806b032617942b58bcf1c2e21ac1698747041a)) (q (ReplayFast.packedGroup 6 0x2a1c25f8abd0e5e351c56b8aad139218240d0823108064d3c2c492f301a61884312827720f604a429580010d4a41bc83690231019069600e815d24a621140d28d5f175621940d3862509d2073c42f934f0b1206a20e7c4e9213d069e00e81a5039e03e4118840301a612fc5d58d5f10ca069a0e7c0d3003a12fc0d28bab08b2357c43282f30f56057492983d5108a09dc0c3861d09d20fec2008403269e10f442a858909fe16940589085016a0bdc40c8713039e306c37e86f90446089c1b0874f1042147a0d2c1a50c4a41eca44852a834b0684118934f0b12100c0ae9253003a21140d284e920f614ac35281a98e2e12fc37e88670df20b0c8bf8cd5044d069606984bf034a069e43592f313850696a6f8924834305cc2a386250c3a03e413b415d834a101c0ae885b10ae2c6c0d381a10c4a41ec33d89f9069d057600e815c834b101c13a834f10de101c13a81a50d4a06a20fdca7514f6456453941f7aa3e1aec55095e5151d073e53b92ef14f5044e53d86bb1f0901d630e850100ea061c08941a9aade51ca0b1c1a70342189483d801482bf41ec3b54139a10214aa09bc9c31071048e7c6826282274d3c0d4911510bd03ce3108075830e01d40d3843b016203ca03ad2cb10f201d407940c98c42061c2a3408f9bba12ea02ac187237100861638b66803b0a3c089910b003a0e2c02a939f054a4ea417181290b1210e401089a515122a8454e8aa7059617f46b685e502be30041a4848b0a220c2c3eb8e2f2b390086089910b003a0e2c02a939f054a4ea421c8021011e116c547408f88b60442010c28f0042044c20184392216007402a939f071603243a682a527520b8c2c484a10946023c4d88ab115a22a3c21881e71db238b418c83e907ce040c0b18312811f0a3c08984030042442c00e838b00aa4e7c21c80c90f320b8c6b6931b1ebe0b8c9d486a70bfa03ec23f907b2b86023c44a411185c61a9c4d08a950c6e2a2a064c38b27520324167848681934ea42c484a1094603244d88acf15a223f416440c98716128c17185890d4e032404082e28193078415289a1152a2a4c54588fd0192044202ac113003a4ea421c8055155a556c54440558226442c00e93a9087212b402a9251080e04dc3cc85790a5600540e785710ec901560898439095a00749d481370226442c00e93a901f6162421c8403051e0afc02a86250f3a14e429586a51d4627240118a9a8143176c35486ee81232e3c25084a3012207a452c4091805e07a40f380a114890156115822f0c410076089910b0872100c147805505c6007487282b703f6128c0f48a4d0272124c2fe93f2803b0154171801d10520ada00ec113087201549cf828f0042100c8858091299207a4254830d10520084089910b00aa4e7c15d879924a2112c0fb82e3087209dc4588123003a0b449918765041641ec312836906e20ce2048c2a505c616244148090862708041ae4091971e024415b8f5f0942128c18c81e9059235d45248ff914990aee02a939f05c6044c88585890872100c010828f0626439415d82b703f7116c0fd42bb85c6143c15b8b8f0575143e54a808115a10c4e171840310520c4a243d53115290c4e5c7858901220adc15d82cf8f4e169c64242bb8942128c18c83130b0e23f42144055822610e425684030042015428782ce80ab0aec92884070226442c22585790a5600540e780548577044c21c84ad0806008415d856b1756332c55642bb851e00840898439221616242018b8f095a0aec167caad1996296215dc54910d2519435b96bb0942128c0f380a0845708b431041fb948a353454741318692116c0fd411382264b2c07e885f0f261dbc31284e906e60844043870082271574243939f022603ec1c5898510bd044e0898487273e157442f86250a0204c43d24113890e20a442f84870ede4e7c08983d305fa4af2089c4870aba00849cf852f051e182412980d30ede0b8c1a98087248e1bec15b863d022602442f78b2d069208aa089c2e301a6021c3b79247056e18f437c83530576116445581ad0b5a36a4112890512622f8ca5b875b0ea60bb408942bb8ede034c1a9926f07f60a24167815b0fbe162415b863d0eb617843348c13057518f65289027159d17865ff8acf28a21d5215dc68900560aec63486e703d21fe452945dd88b249bc2564547802a36c42e143018b960c02118c8350cf108b62b285470c3908ae1188c3e826f2eac56b8081153504c61b9822b0459041e5c786ab0d5a1aa44198aad14b207a46c08131026e041c29a8499810a3722116c373045a12622e5c6a70d562b5a2aec487105215720b0ca952a620d240b0455d890e217c9cf876f0aba169e274847e8abb0a9437c409181222a52287c4ad1755121e010885b10be1dbc64b8486851b1a9414644878c4a03f4287438b81f60e2a117c5790ac900862ae848724a2101c2d380fb20ce09bc010910b07160c246a782e28043586442f92cb00ea03ec4128c49045e00849b945a78aba121c928840705c620a431e455d890e108c9cf87930022169c07d8bf320ce15722d3d39f0022121c3c98423051e04f45f9885f04c6100c66644878c9a00449cf83f11326121c07d85a70716177403d45a7a75209bc9cf86710799121e326801105c604f4243864d0cc115ae5d58a588a9f15c499a450f97b6101a1cccaad0766) (q (ReplayFast.packedGroup 6 0x2860508ac481630a9437d8ce3006d02860508823006e338c1ac8ce681430a9437d8223043602840108ab518a22b0a010cce51cca1ebc95f81bf004102860b88ac480bf1ff4080910680730d140ef401d803a017c01c82e31b6601662fe849c803b007401c805f05c641fc1c9805f105200e400e907f097e017c03f82e30a7602843a68035010e02c402c840518ce208c10d850d121a05fc22d90ca80b30b8c3048a8f02221a9c6b68d450a5e0162058cad1090e0792050c01d00be01fc01c907f097e08f429d82e30142208c3f3888b0bfa180c42d95890806094c1ee40a19af22a845478ad1159e23f47da80b080b3146402c403980be20a400e805f00fe00e4050826e807300e402f801d00fe12fc06480cd15424d2c56889b10a5e0b8c304872916060d048d788231eea037434286890cd219ac0b78273125e086c07a86fc81bb1bac37483510bc610a2066c05f003a0b8c2fe8823068201fa064c01d0072017c9a5807f05c601c435386ad0d5226c429782e30e520d047ba88230c0a091424c40b186821ca44d88acf046a208c0848f7522d6181410d88368073017c17180390612353c1374059a332045418f80588073017c171803915422a741658d6e8073007402f934b097e0a9401c807f172a0b8c0508ab115a23d946008b030682134c8d78428814335ec171409f83ce1a246124039803a017c9a582a507aa01fc17180710d4e1ab435489b115622c0c01c876928a21ee4485828b052e0d047ba88230c0a143404291ca80bf017c04f80a1003a258c2aa8a8715362ab4202836101a63eec00e89630aaa2a1c54d8aad080a0d840698011047a319c1a787e729b6094c56b80e71f6a10144e48609108a188432a8a5903d23fa45d281411b461174357880a8143027c0a280a1013e5712050c05f01423d9c27e86470c42027c11590e50b8651c406687df02da072c14f82310c8a4c8c1b5850b0f56083c11b8b130b29028600e84bf013e02840898bab1abe2ecc0588a891dda2a82058c2f310ca3d345b88a8f1ada17f406e40a1803a027c75186a5124a0b2cad885c308c25b9a04fc0c90022027c02f90e5269e3d9c0e7885e813f032402f8ad7013e17f46b685cb16fe146400e834f0fce004455689c9150e14bc87b8823068e02c40e08a59129a07a40a59286813f004455689c9003a2a1c3048845014202c452c81e9013e1164b0a80f91cd5032606486ab00be041c323801d0a9202c40794107820e0322005c00b09b6147a083c01d1756357c1798865026e14ec02385fd1c7a118c06ed0f70365032602f801d01ba02c4083864701923d9a083c05f0142342404f40f9882e0502058c6550a2618849a780f90461027e06e801d020e4d3c21e85010a2618940c380b1013d041e118817307f5037613a84070f26217c0d2934e8143007435285c302e608c49a7850104d9017e00e805f0142041c5438011155a15544b18a9b069e10141b08c67047a039c4e48a870c12211409c805514b21a940f480dd0281041e0508107028b1aac7514139a0ce3da483d8564820f0074050805f2b8a0152050c05f003a211409c8145150e1554174814900222af455681e901420d3c3f389c9068208f48d7814b020e065c1f0849a820f04a4356829912ae054c3c880dd0d1206840834149828a017c42282e90272007454385550291052e34297188293004455e872f1a8e2ab40f480a113920d040a481811eca065c0a9849b04aa042c0a541498682208c3028f750cca2af455680111b02177c35683410e5e351c0f480a10252272408391af010a037491f840f0e19051609c815d029209d420387930272017c0a2864b0d56219c3d58a03047d051600e814904ea101c3c987e70e9a04e4422814510be100c9a7858902c5068638b87d482c712fc4358b8f138613cc0b18d71148d058e397818106824804835822309d2194437c415d9ae2108a0a5c4a71c5a09ea0a4c549028b1aac09cc05f003a182442280550d4a16c4305814502722ba4543801113922ab42aa82e9157a33e40f4872f1a8e0504836819925e504e602f801d00aa16c43058139028b09d415384070a9e1e4c2bc93de82831bac1d582788273017c00e948900a90346b13845680ab04e42e1852b0c96015202fc01d02ba034402f8141150e2ab42aa8963153610140738da4828305740a0879300be034400e84bf03f6357c5d595d910ca0514073898e828b2084625968c828303440fb805f81a200740a2805f150e00444e48aad0aaa258c54d8ae9157a2b5c202872f1f6641ac4118361219a13a483d860118ce1be4295821b0ef61a948368140828b03440ae801d25f61e4c42f840302c611346dc82cd05ae057c312861d01a609dc0a4814b166e1fec1438f9520a229cc25f836680bf0344115827702ba017c312907b2ba614aa02fc01d097e08ac30d80f917b6547c49295b10686017a068c15d003a06843c9885f269e10f40d285cd01a203be55e8d4f15ad03460d28bab1abe11643d58ecf028a03bc310862504ee41ec2d2966b054e0fd429480d10baa18a2077cecf01de09dc0d181871afa434c30e81d720f61694b3582a70a5209920d2c579023600520d0c633003a12fc0d28a8713922ab45748abd15ae1cbc6a381a10b963d946a285fd1af241bc06090f7053a05bc20c906d25e506860d28ae9003a) (ReplayFast.packedGroup 6 0x194437d4115816e04542568bab153504560648115002504de29180f4816f02dc008848310d602dc09b81b90682002424180110846004c06487e70d4a1adc0a6826313be10141f384a11aba0bb4159873f116d05363c9811b0b8504e63528680826f02dc0088483026e21aa05bc0130e9a03243f3801d108a04e44e48aad159615cc1ce80b7095a2a6c30f82d513be091c0b28167029a3bf40a8416583ce1024251415180561944668414d8782171c4b68cd10dfa13dc3c840b7873a15cc4e4874d0fce211408a8a870682060499b9137147e208c0a685f1078e0f04328859704aa2e1c05b414d873a0d041c2824716860e1c8d7814d266e060489b88230be20f1c3e98651261623a42e7880e827303243f3801d027212fc0bc8151095a41fc060816514ea2a241c28eeb08ea22d20b2c4bf20fe05e449d8bd31046150c1c24151803a04e425f8179002603240b28a9f14ea0d040a8847708f2058e38b8c1b147e058a0bdc3c70531059600980c908ce05463c9886910d61eac352824d140605ea09cc0c90026045475181378192004c3c986a50d025c6a08cc1b7042e338a08bc82123b600ea060ca9f08ce0e7454696b31d1e277c611885d08ea1704151827b018104563c98bf280331a5400c410d91e217dc0b240f59ae22a7a060c1e912260442011c9510bcd004e318801d022a2b2c5748aad1392032400985f70d06260c06688230c2618542788023097e2a1c0c080c0804702ec556896f0d0617dc3f38353004648ec67c866d03461ba2011c0bb155a1f9c2e586a90e2e0e740698abd139203d425c802314e207640f48a59077e1b1a07ac1e7032a053c25484a312960b9413d40238de2072c04b4013803a04545658ae9155a2724011923b002612fc54380c18e2e03d46a38a3f01fd004e08a801300e70e745564013803a04545658aad004648ec57489c901921c5c64f80c100262a6c64984ad05aa187c12381388027189c5658717193e0d4c91d89c90fce21141ea810d0c1e3144192877d03ba01cc0e78013085104361ea862715961c5c64f923b13921f9c08681e103d229640d38a71287e4ee4081827b121224d43e081b70e0e0a4c2db875c821b0f545658717193e0d4c91d89c9108a1bbc0e581cf09de025a060c01d15961c5c64f8353155a48ec4e484fb15ae208c67980c1022e2a6c0d9925703c204340e58150822f007456590550a3233cc06081f50e2e327c1a98aad24762724064884507aa046452c81a714e250fc08b84b88233007467d8aca8047045438b801d15962ba455689c9004612fc5438a3f0302351c07a80ff8782208c06fc3470afa06d2011c115155a0e7408a8ae90352189c00e8acb0e2e327c55689c9019204dc2fd80ff1536037c61f8023037a046431d88e881bf045457481a9003a0324556813701fe2a6c410862715961c5c64f89c903d2072c0eb8a712772077434c840903c6037c37884a90946066c12d825d096a0f8c10383c683bb17ec2fc810309be24d41e08b73036d075e00e8115155a2ba438b81e90352032409b80ff1596327c3f3825315362ab44e484ad2cae008c088863b122903fe410801d15962ab44e480c90fce03fc52c81a70b1629c42de94dd048209542ee83c70512085c10340ff87aa0d4c3138acb108a1c5c0f481cb193e2724b2b80ff039e054c12994dd090a162a07fc1e90d32037c37881dd01fd073e0398648826f2b2c57488230e2e44dc60983491536073c52c81a714e250fc09b41cf8e2e07a409b81cb8efa31a437d4137826e2fca0d4c01d15961c5c4e484fb15ae1acc0d441b38e2e06a64118381226e304c13f41a7877e4daa0d1c5670bce0394472895282cb18540b290d4832f1ba453083ae822b04542a4411780e6045a08ac01d0d6a1adc08a89a5153e2a943df87170e1251940bac5431f05045600e81a3022a12fc0bc819710d2270c38b8174832f05e48bf8717032d068e00e8115108a03243f38c1f06a61c8443286b70d6a1ac43df85610f960a6430f8365034604a409981208347187c35a86b704b2254c046897314a2161cb8c814f0f2239da08acd05183d03d664f81148193068c1a788670192068c21180f5069e1a943558d5d04c61a040d8934f01ea101c71d41a381920f343da834e819303d4203834f003a03244d28a9f154e3f1c9288a75034307146f1886906fa15620c0cbbb2da903261a780c9183d05d63838a3f10d24b1c24283c702ea5b5477e840e81930d3c3da8181069e400400e90370f5603d425f8087172a101c29181972122032454a41978f961f2435b8865147e470c30f833e830303d42039250819320ec064843d02e619f4b42886082f314ec4ce416da476040c34a8f7e81eb0d3c07a8087069e541400e8179153e2a94553831b060e05b4ab78b6724da0ddc393850707aa080415a87388297052c6424179a9820d3a0b6c9a51f8a2a945538a8911fa2d9c23a90ad10d20f7c1488163853205761e38822829745f4ab941499e8229fa0a2c43910b105067ff892510cd04e61e08102826f1dbc5ed86f9030a15f208acd470205044e2fb868f2d9d041e54a89bd2bde0d248d081068223129c98484a2820f150c41140f9853209ec0a9820909ee364207ad5050bad008651f802081cf10e48ef836d077e017a06ec01702f2170a066c5f709ee426a064cb1b03dd))))) (q (q (q (ReplayFast.packedGroup 6 0x11e41a0807584f6074a01bc14d0026010400e82fd0866217c3b78037055a347c14a4037802601040798032803b00dc00e8075011e2b145298a9508e20e8c35a8106811f00dc03a801d0d6a1adc043806181423e345ca8a450f6a05fc38480610a8616ac07c4075ab7600de0098037077200743218c3102022c5422c8bab029900de00e817900ea00dcadc81150d6e1ad4073811f011d039e06d8ac4806f01d400e817900260f5426180e70d6e1ad401b808f80122a04529834101c2208c2d191dd02f500de00e807507aa004c26180e70d6a00dc297808f02a23ffc53f8183029625041ca4151803a01d400984c302f2047ea8281a080431dc46a3802081cf05e400480b715c62a0452983410796038462291531a22326c43382c10f8a0cea05bc1790012004c24a884519ca294453f8341079631146888c9b0582145c1d3408f80321aac3418ce5067a160c0cb4075803a01d483f808f0d6e028405b80dd801205e454085a302c502de0bc86b501ce1ed40d040a1958a3e34546408fab7601d63a6801d0026130c00c814c80db1b1406e4037803a004c12f806d006e0ee432195b90d4a1aac3588151136500de00e806d006e541408f96ad16260fda01bc013003a023c036817904be12541ea84c3014206240a880750d4a00da050d6472aca26cc3588cfb035d00de01b80b714a6028464d87d2816f3394686854d14a101d603a80d902e101d66288ab480db007405b806d2c8e3e340b0406d80ea02dc00e825f00da0542062ca8d18a22a2a03ac075016f004c0ad83b9003a015c05b8c3102022f2458a84b7018a54741424161ab6252720adc01d0026023c0a6815b2c8e1ed47c689a882b7004c00e808f029a05e412f81510d4a163c54a8a73151a071454541518a56170c2938a36829b004c2198150811f023c26180ab92b22eaa047c08f1f12294c1908a48811f2a041908a76803f023cadc401d8156007c00e814d02b656ec047c08f2b61056e32386212b76061c32d414d826a034600990e5013102ae00f80758d5656ea00fc013086601d41dc80410dea04bc36a8c3101a202ac04d80951d86007ca8281419c1a14aa03ac01d002600240bc814d10de115c03a814102b601c4ab7415b8ede008c5288acf0e520d048d0810f19121ac46ea8cf110ce0de44ad84dd0c02070203ac64700ea18820a8c23303624b2a0a6c01d026a03ce32380f2803b004c019801c826f2a54047c471033d00760a6813704ee1884047801d0459023e22b861d011e18820a6c137029a056c0a895b882b70a9422b876f08a633940a8c6a50d5601520a6c19f08b211c454a801308660a9422b876f0df213a42704137826e0a941298013092a0534adc819f0d561ae406c8f58829b004c1dc84430dea04bc36a80ab013607cc04a8ec308ae007c3b79505004605da09bc0130772110c0cf845908e22a54097917b178605a417b901e822b045454041318a5a2b8a08fcac512b22e6208aca7f1f1e29ca073d0010a0e2e645e581bf02e903960df85bd02e9038e5618a7909864f8a06dcac312b2399206ccce5051a55ca064c5f71189008e6728e650d4a11642958b1d2c4d0076287801d1f1e56e435d8ace803b26bc54d4013802620a4011801300fe218c00e84fb232902de21c88790452235204fc6a90869008e0098829004609bc009801d0376108c1de8425013e10ac05b8035079a0bf41c180c919a609ba064c34d0696032414d878702d902de00982e3004602a404f842b003a06ec34185f708460ef421280b7079a0bf423984f1104603261a6834b05361bec10f816c813f008c137801305c600740dd85f7077a33c409e849d0046004c171801d03761a0c2fb8439169e522a045ca6304c23be2011c09f0026022c1a982e3003a036406485f70b0a004c171803510520e744b785f70c262df4011816106a205fc2a0828a819300d41a982e3135a2b140648a9e81b3027c009808b05c600741408683006a0d4c17189ad158a0326546839d0261027e00988290192027c009808b006a0b8c55392a701b60d442fb82b705962a8409486eb0c22063c0bf830a813f004c41480c90026022c01a82e30bee036c1a9861501a6477c1088023810e17dc30a8b7d019a2d14668802315a20d443c380d90f2e1c1a011c5f70d4e35346b69063013e2e24811827101ca4efc47187eb0045036e06480130d060b8a064c01d0026022c43180db09f6032206dc829002503265f9876f08724b2c00e8013006a15bc1718abf0d4e33c452580f723fa477a045c08b016f4e7c009408b80260b8c05b85f71926007400982e306a6022c05b8b7d019a17dc0648a93254e1a0c21c80d30c260d448ef84f10156056c339856d1286045c41140c9803a004c171835301161ca405b8b7d0bee1dc464280c911fa150454481f912de0a2a064c01d00260b8c1a9808b016e042410891df01a64a9a05bc01d00260b8c1a9808b135a2b0c54f8109073a084405b8131151902de5f9801d15863774073948114c5022e55389bd158a17dc34192a7168a304c89b8823019a184c08b84f1129e0ae40a788e3055d006634186ab0bee298400c86130cda0cf435f84d71085004e05b80c900260074422808b022a04dc08f8aca811700243a687e7026e27245568acb150e17dc95386830ae60d0407180db0116184c268841709ee) (ReplayFast.packedGroup 6 0xf3417e885f01520fc400887af1b3a01d409e8023004a10ac131822b29de191c137406780ce0fc400886ab0066158a02fc067003a017c04782630026110c053823b09d60042047c05f029a00740338013088608ec00880b70375017e00e805900ce0fc4054801d002200cc1e68397004a0bf400984430df60844879836d06e604045e184b311a2017c0a240678066006a00ec0250026007421581b900ce223461e808f087d019e00980a1014e019a050c01d0372009401980a0815b3f4c2be40a187e210ac047cfa707990076019801c804b0094019cc3d0025009600d802504de00cc00882e30bfa14cc02ccca5002500ce00d803307e2009422f403380360094137801300660044171832d00b1015674782628067218c00d802504de0f341de92c5029a125a012c013187a0092013c0e118a61a5434c86171122088c26880271955009600980250036110c11d8011006602a43298055010e034403ac01b079a31ac1844055803600cc0098025088608ec008865301520ee41e692850612010c32180548067006c0098025088608ec019405582460042012c82900360f34008806707e200940dd80a903720d040438b6f01d64652012c01b00ce00441f880250036335c1e695e100a9019e00d803380220f343da8d5f029a048a012c01321ca2e7400d83cd1ece172442f401b8026006c652801d803a006c0098863105213ec19694be803b002400d801300fe22345c6832d20fe216c2018b9d0b5241aa00dc01b00260074221885f0ede009200ec01b15de007457487710049007600d8aef0e522a1c1a0800900ce007456580331a5e29c2019c01b00ce0074565807515de2a1c1a080091392004c0a68a9b1e4200cc55e808f031a2b5a047ca9b1e420d0457789c90c9e009499b817f0f0a082405080d3011d02865d791dd0dee1142047c053078a04a424a81550b6a04148058c710b8611bc35280ac80671f4c411401d80ea006c009814d29b600cc2bd8513003901d6094801b15de2a1c1a080091392211403a8a711f2a08842f6835f032a023c5658983019a13b2047c01b150e0d04009820d1af22b5a03ac01b150e01d44278aca80eb004c1e2874d0036125478c820d15ae351408280ef0af61954029815709824b2a033c01b14b22bbc5438341001227240338acb004a03842a6914e80cf006c5438aef0012296403a814d15362e941a089c90066019c56b94ed08de009438a820880cf019c0094075803629645438d4d1f122b2c00d8ad7002600cc033d0e5081a009200fc013088603f4965401d973a4b2a00dc01b0252007400f89bd152a11c443586b10d6e1ad409b8ac500c30d2442e8823226e17e417f401f803a006c00980610146019c00f80db1f1a0fda00fc06700360074adc86ab003d019e00d806700c100ce019801280c3007400d800920fe0184adc86ab00ea007e00f864b0455018600e800920fe018403ac729172a02bc96691a105323e3453980751519018600e801b033e11c4009820d2b6256ea00ec01b0026007403080a321e6525c0474061803a0184009843300362a041a080a1158a385c06e40a1814232cc24440a180260f1442f876f014213a42d48b250f4a2adc19882d900a609f411b9505277d02860098f690c3a07ac5684061803a006c009806101460104879808f956e2b141088ce280c3007400d814d0e9a004c030820d00322b12030cad10bfa09a2010c5e50d71007600e801b0252004c0478021014643cca4b821102122ad46718ac280430f5400980090042038c01b80a080431ca40048b9507aa182401080b101b229fc0578060816300240a490db00c1023e00e801b0026023c05190f3292e084405884c2811f007400d800900261ca45ca886f011e130c050c729172a02bc9668e1704b20a644a48075029629fa047c013078a094c2198129033e217c06c84590326377416d8ab50caa2c741094075868228fc0ae4067889e004a030d2cd0e52004c24a884506822e0c11085ed04f648040ca891f084e0af4104806704ce1fe47cf8537043900fe305806c806f1aac03a401d9ad2053200dc01d006e04c400d8037003a56e435b86ab015e4b3412c8949029600fa01bc01b003a00dc53595b5152900de00e801b006e0bf4add86b70d6a018203ac6831c2e04341ad4037803a3afc00d8037259a067c0578e1708e20a644d08a5d148a01d4ad88a8f1baa33c471b85ff0c02023a03ac013088656ec35286ab10be4b2c295858109c900de75f907f1f2a26845398a5d148a454c05792cd00e9006e00e82fd006e006c5718d8d14d5006e00d803700260074050803e816f17dc3418c2a814339943d784590cb22d9a047c239038100fe17e95052d5100865348ce50f5e55cc6428771015e1aac01f8b6a803700dc1ea801d1d7e004c24a884507a200844de8ae314d62a04244848d0442006a010c01d006e0f5475f8013011e038c05b82fd00423ffc6f98a7f088a296c966875316421d5478582170e7100860108a691d7a2942047c01d006e3afc0cf8459002610cc17e8b95011e217c06c876f1bba0b6c5348a7f1f3e061c65a408f88f211dc355814921b633941a0827b03a629a201bc0370d56053201bc14d003a00dc3a695e710d611640508019011e2b12050c013162a4d8408081f2811f3afc86d833d10d62e3c00c8a7914c6)) (q (ReplayFast.packedGroup 6 0x116441e400780261c5c0038a8514ea513c49d970b0bb1001e00987171cc22e8c3f380cf155624ec14c800f000e2b540578cdf0bfe180403381c0801f1c5c7308ba3127609ec489829912ae0a2c03180650832079c6d182211cea40ac1af87910072135466140078e2e39845d1893b0532237c304800704464cdc89186fb068e41e498640078e2e39845d1893b0532054c9ab97190c4e1c5c5d191951042119c434817d18e10006009801b001e1c5c5ca944f005e007c72a96f70206022456b800107da1bec425821b004d000610a897f020605bc38b87e70c121d3405e80410db2001c00040bd90462e24177803881131c5c5ca8341011202d671782490949022600987171046513c72a96f700d2252410a897f124e24440b7892f02060014304808907da2ba475086fb1c4a136427c821b0c1e0fca044c7171046189c54d87e70e9a022422c8805070a31c42d6824701861f34720829c81131c5c24a808908f60e14123850d016102263a689390fce06ac04485710f9a3b3c3838e1b09ba1474286829b02b202d472285810cf9007e38b8b95003d021672a80848163008cb9480758f2a069200fc717003d00be0078717289e2e5424a87e7003618245438ba32d9601d4410802f0c4e02c484a869d14e607c44268403003a008c43c91a10532095c05e8901201a094c11286fd09b2181c05a82df0b021a9428a40bd9042296c2628241071213740618606805f1c5c5d18f73289e249453d8dd30bb201a4017832312a64a1a03aca870e2e2e5400780750162425434e8a7303e221342018c2b00460fec88488050c1602de2bf851481632a1c38b944f0e2e021670b85d880eb1c5ca27892514f6374c60585d8801f004c24a87e7003618245428af50e2e2e8c73080850c4e4654410933701620f5403a91a104ae0964046900d1292244414980b70e9a008c0078c9109b2181c05e80c306c231c4201845910f20ff405a82a70b02182c28a400f80261c5c5d18e611042468412c897504ae403449088e3266e27143c8806526ae165c2138361017a4a5c00784dd26161ba4383812b10ca31c205bc01315ea2b9ca4681c909ba31b203ac7171cc22e8c66b8e1700e902c60098717232a208499b8e6117462a6423a8257011a23d44889525142e3d145c08bab048e031a03ac60300e902160098af50e2e39845d189c515aa02bc2ff86011ba2021471b8dc8815f208c87b834700262bd44e28ad505f2302c22a40ad8e2e39847b9944f015a00bc23592f90bd60442056c717174639842ec808d083e246cb22884c814f1b0423c886a811f023c050c4151b79023e656871717463dcc39e832f1b3101d60098717138a096414589750072208c99b850d043659f437d406780261c5c4e283450436477411e835f0df61bf40ca819c80bf183478d810280bb004c4174055a32a17f4141405380261f9c57389cf05ea55cc6728e6505d616e494f81bf0fc1013e3c48691109100ce43d884a804f0d5436c8822803b1aac6e9401b8026006c00e846d010e004c3a481bb05c60f343c181b90df2354431191d2803b004c00d801d15923c7c17186870249007600d8027001200cc043801c804f006c019800900262bb44e28087009e0b8c013404f947e17dc34192a70c2617cc3118c148067004c54291ad1501009e0098087172a546457a93bf10d21c1c07288668037002401380130036108c3a481b9237e06ea013c013003606ec01383090e921a5c0dc87191cee2d142fc8067009d009e00d81bb002614bc3a481b9006610ac3a08337004e04f4029805d078a0474756855f04965474108933316ee199a013c0e1004e013e00987490d2e213421092dd23ba017a019c69718c6088438d8d2d10420d141a392dd0afa184a00dc013006629e45648005151a006c02a84be8037004c0198a791592013c5578e5521fa26b43f3801b006a2b2cb7b815300ea2a7c49d873708d2306c14c407580262b2453c90fd1caa26b4b7b8153122a05bc0028a8d0e5e12542618a63269a42947f089bf00960c9c01c8a6106be211c73a4033801200ca00ecb95003901660098af5281a265c56a404f8012004c0198ac914f226b429787e7003600d456590fd2dee39540a9804f153e24ec39b84690b1a2fe414c404f80262b2453c8e552dee26b487e8153122a05bc45f8005151a12542618a63269a1cc47f090a5009e306c39e86b70b8900ce03a805905c600d401980130bee2b9c38b868321ee351c08980ad0c250166047805917361c5c00e405990421c5c02c408f8026271457a8717147e39841a0816310464cdc35b802f14c20f041d58699020501d6009807f150a26745438cbb0d2e29843c7884d167a01d420f873c80eb004c542869700fe2a1c59e884d0f1e29844ce87e70e2e398439e827b0639019e3c7878d147e0d8a02fc5fb0afa186202cca3f104643f496e80de80ab130c1d6401fa1fa2e8c8ca88211c9e007a020c5ff0c0201a40818933053613e40ed403390f64a3a012c5c3004705cc722811a803f2e0c39e401d947e43f496e96e101fe040a00dc013159221ec8a48a63065245a420d8a8d09862a7a009c013003a017c02c8023187a006c0088025077a1aac09c849f003e5c6c2c0837e804b007402f80590026008c61e801b0022010402a4023803a017c02c80130886009403380330036) (q (ReplayFast.packedGroup 6 0x269434b886b14c21ad403040c5802a05541ab40c386062ab2059c067076600c204cc015013202cc05bc3a300c902ce04c804d005e02dc094804d015e306c43580d10d621adc0aa806100c502ae1d18a4a8133026409a40a1802a56c45478a8b10d60dec6ec4099892a00540508ebf0252133c20880010142005475f80a32df22e5404981550252030c84a807d1d1e1a9435a80c501321eac295932b0af201ec72283350165026604c886881430004061801501da04a405180d50e2e2e5405087c702aa02ac03e40ed90020e8c23a9095132a306c40a40d58002028c38b812901aa030c84a807d1d1e1ad406280010186035409480a30e2e425403e8e8f0d4a00541c780ed04520db420184411c8a05c2076c52b000215e42c080ed231901f60a28b9501c60f94565944f226e1864b70807c81ab030c00a838f0e2e00740a640998d6a166200ec0011d860264722801c818b21ec84a81f11096038c34b96110d36104c23a89ad02e5030e0a284950fce00544d08a9b07462db45228c1b2df608140aa8e17151a030c062827b01a905ce081832f0c5505c642680c3162611c41a487ab20bd05b622c953882d3051442682e10c31059e04c800082cb1cbcb384163909606649ab809082c32a2c43e8a8c82af1e0c92340cf8f06033a00ac01502ad049e34192a7183a042a038c07104862b4200ac015024e0b8c57d8687172620a408985fd07522ffa0aed6190001056e4de87c71589032e0658d4f0225032e0658ab6824f049c0abc015005e0d240ab82e282b30d240abcd790215017602e810a82a3028c000414b8f8e292a0a4cb7d0f8d049e00a80b5806a21ec3644091828a513c2e9408d828a054203cc0d52df609ea00ac0150269007600085790aca257200ac01d00f212b400a808d15962a6c556871708160d248ec92f9226e513c64c83e707d2140c76c408d803a01e404684ad13422a2438b814b18c621b497c919f0bb10076313801c811f05148ec82e123a501e624a801500f22b2c08689c915361c5c65e87e7212a5bdc1a4944f00d2040c05a882313020fbc1e04079802a1c5c298944f024e051408e8a8d01861f9cb658cbb1836213406a8a6104f50056313801d002a1c5c5ca8079011a29c42c583492dee42546318b5b1686054c2df8556811b1c5c5ca888080f3000438b8b95023a2a6c52e87e72df6318cb7b8e1718361cf413d869d12962134201841f032206545448d9d148a0e6c0a7401d815e00bc02680b70e2e0d24b7d8bab17a62e0423a8a171e8a023412b82a3119a244447a86cf0666432437e401584a600540a5840b172600042058495095a2ef49d492c30b3a024200ac01d0292005438b8b951726104c20a808f021a0d243f396f7260602d4411816f042a14344bf83ee802b1c5c00083b9029a026403c85790d161a0400a8ec90c72084a0a6cb95029905569d48000803b047454489a115361c5ca278ba31c2e1cf40c2869d109a07c42018e45003a00041dc836d013215e4ae141518d0e0f5a0a6c001260e2204574414b823a268454d87e7015905264d28a89155a1c5c440414586a6000209fc42f1b5d04e632e8218826f2fec4d64131a1b6013c404412b85c604d2085c829007100261238e1b0712042c3b4400180120002093d0950efd049660c8038804f1a94009c0230a2a15fc33a400798fa0292000c001000e0b8c03f80130002001c01a80a900371b2403f40078002001c00d842300fe06e458883cc8037001c000807f084606e400d802701522c3a013c1b90846004403f8425004e1a943558024804f24ec60d9677004e0a62009c3cd0f061a1c0094027a1fa5bdc22340078002031c000802704de00440dc807f0036049428d8e25000d049603f878d0f1e109472a81032df6306c6e8827a804f000401380c6824715445a6827a804f000401340138026138a08fc0131f7d047600994f4807b004c01e411b80260c3a08ac0130785044e00984ae821b004c1884109802604fa083c013128d041600994a881ff004c4f640f9802627ca079c013131503be009952281d7004c47b40e780260caa072c0130b75038e00987a881c3004c25540df80260492024c01300910376009951881b7004c78f40d9802642d2068c0132819033e0098f70819b004ca4640c7802611b2061c0132b8102f60099458816f004ca9240b18026154a057c013138902960098ae68113004c1d2408580260e3203fc0130e91019e0098aaa80cb004c52b406380262b2202ac01315d901360098af48083004c55d403980262b52018c01314dd00be0098a98804f004c0088749004e02a41f880311c4a335435296ab0a55009e0dc801b003e004c0528010803f02c401188050b5e02da00dc0130cbd005e3c788b8801f35146128f0f17fd001e01180b10a7e0052002c03503e100060098005000201fc17188291af612ba002c01300020b8c03f803500aa21ec7124001802600040438b9521e20c445d18005131624ec33f88da800b004c0008311010e39845d190f1092a0014a8c8aed10ce1c1c35b827b04b2244c49e83411df2208c026928c800b004c1888087172a43f404240018026000400d86090e2e2e540038af5150e2ab40028e552dee311c2828a9b0d0e008c00a85c30b0215fc007860b002e049c0ea86410cdd003e0098af5000a2a6c20d82a70802) (ReplayFast.packedGroup 6 0x1a5c5308b3d02520e74233886901b2048203bc5190075000603b800081bf051c00040d9828a04ca06ac8b10001034e264800081a31cac00040cb83e60002062c6d5000102e68bd8000816b04bc00040b382860002058cbad0001025604a80008157051407440a38dea0002015c145005502760a285d281270fac000408588ca000203ec1450a8901ce932800080df3014000406b81fa000202fcb15000101661b78000809310b4000402f87720002012c025006a0b8c01780af014a012401c85fd1046304c1a68d6d0c22014638b827e809320a4012402f816a00960a2802f0092018c00a80250166013403380af025200141ea893b01f202e2024c001005e005402680f9179e4ea401c4037806e0132023cb71009100ce34682810d2226b45318c632d72017a017c015025200bc0238033000200940178093002a011c04280050d0e21342018c492dda0fe40e684bd013a0bea023c025005e5be400a87e700a2009c00a812914e22ab41cc804680a300049d48134805f009400a87e7025200bc2a58a71155a0e640ae8047adee27240718acb01de44b442692df002e040c45e894d00a21bdc10b83c10c2500be0178047002a04a438b8b950f8e03d2024c41f0bb1011e00a81290e2e2e540aa8bab1abe0bcc43280471c4a1a1c20885fd2e2e01ba017c015004a0574013c717005e0164013402f972a2a7c531893b2d72318cb7b806b0bb10096017804d004a005401bc0f9175500be0008025077e04a40178687109a02ac2019127159500be0178025006e1a1c00a8129015601ca01bc001077e4e1489340338d0e02ac0398aca805f000401281292c3200bc4e487c7159500be3f38687025202ac01740258066013400a8067000a03e460b88690d4a0094066403384a600540948037006601245658aad157a1cbc36d841f00f9012602c804902ca07c2024c14510f600141ea884b009207c420f841d01b20e7423381ad25364d5c0154059800a0084029c0010046014a010c005004600841ff910907f611645ea849110d214540e887ab00b100ce00083bf000a449c201926500ea00ca039c717172a2a7c55797172dee2dd449d8e610e7a01ae2c685e8806f000400280150fce04a42979619006e27240718acb155a01cc07792df225a21340f8878d002e05bc201802311d2253408b83fb029e208c22c81e10bea17ec85c40598b021d8406a8304806f1f9c017802700020014011803700a70aa443c92650f2a01aa01bc001000a008c00a9619077e008488483fb17aa12440e3851503a216041e7402f80020054b0c8253153e26b41ce80ac80430004002840324ca01d42cf40158002014c00280150042028c017804d292e018c02a83d5006d014e0008005002a0084051802f009a525c0318055077610b4044850900a600fc02c40a380020eec21682e3175a12048bd96ed05560dd426380f703da1742021c157137900be000801500420014a4b84950146010c058849505fa2e5434b802e81632adcb388d328087051400283d5135a298c55780df158a0c5c3c196f70d3a174c425402180020014a4b80430986008402080b113060b8a058c021002a000402680050086010402a80af04a60eec216812903260412010c001000a525c261801502520084171868d1a66056a010c001028a001424a949700860054152810d0986094c0758b950d2e32ec16f8a61109a01e40108b9880f3051434b8b3d000a0f5403c402f909a2124162800507aa1e3427a8168802b00040029497077600bc2248015006202c4031815101ce00040208063000a10b408a80b7014a042464f821106ea034c67386190bf217ec34c84de816f001400f8058802b0004002802f0892525c09481512df2125400283d50092005405b8b7d135902de3e38081811a2b2a024c14510f607c42cf92472ce20664a278c9d0ba500be0008005292e0eec21681290086130c024802f015e013402080e70e5e016408a8e17003e029431686f9193e04243be81230422040c1ba869913dd01260008337085a2eb424088932af900be00284c3004e052400a402790f632ea00ac001000a10b4011801f162a1c3c22c802710d5001600a800501a202040968783002a001406886c90091001600a80051d7e001400a80c5002a001401780ed009204a40a482e2815717dc309802d0f8d00be0008049002a03ec171838f0d0e4e044264005802a00bc02482e3016e032c055868d1a6600144cf402f80920b8c0788159005d03c600080430196012417181611052032464940cb802a020404380cb016e267c3c18015016e0e3c06140cb8002020402482e300860554065811a81870004982884a810301241718829018600bc0408038818702d40244099818603cc1da81068093005402480730132243c09640ed8742298a030c10d01c2036c35883c9023d012607680990092018400a80c5026e043417e888081db018400a8ebf02aa0264086811d18460382075c0eb1579018604c801500c20e8c08340a18d56023408f406180020264086804300c246ec23880a080c30004313809900862fa4094810d023a11c443586b50d6e055406d8b9500c103560788000818b0e8401840c180620edc0324099802a02642568073018200542ad80728183189c00a80d10fce031406040d1873a019a060c01501820e7400a83a31512)))) (q (q (ReplayFast.packedGroup 6 0xe42010c0030042009c4258403005347f40424027800600240108829001e09ac00982e310c61e0c01d4021801e2e54009800500120b8c1ea8495009202c42408e19027e032c3ef8589105201c43c1884910961bec34982c10139004e004803510f6000c0078013092a009a004c00910f6000c0078021004f0f4c06140218012005e24a8013972a21ec00283d502c62122004c0090006003c00b826b172a004a00bc009172a125400b80a10219005e09a800f0012000c5ca803f04d6004e021800f020e0d3c0f4893b25b62f7c963816a80131d3400480170026003c0068a4b15961d7c55f40138026000c007826b172a002400b8021159629c452c8aad15ae038c9fb8ce125be07d4b50971919a613c405d84b880270014011800f002e000c024801300be1a9422c886b14e2296456b824100b5005e004874d0006005c5ca80270052212442682c5001a2a7c0238aca805300cc33b4027802e000c0078b950c4e00243f38021159629c452c8aad01c644b467c81e92e324b7c0ee86f1168a16cc04b40218012000c0134017800a1d340048495003e00344d680808013001400180090042005c0078b950d0e212444d8300802f01d40118073002e0ffa010c005002a00243438003000a2124426876f080649740e68017adda0212004c135000600145ca8495003e005c42680210c8e0022010c00f1d7e00141ea88490f1a01f40c8808d0de2162c52c8abd0a6a12c200bc0050d0e007a004c0050c3a18840358e4500123ac415480b30ae1002606a80d100f60a840af4003800600241718253105221ec04f400980060b8c3a68009001b17dc346800507aa015c4268613083e107401691d31092166c034824f129223d48c784d70271002600b8003001a00d41718253001e2a7c4d68a4b158a0e441da804f1a662c84349944f02a600ac0ff8008801b00140078049005e02c408080588007005c1298041001a21ec01087e70006010ca3688491642107c20e869f005607fc24788228043003443d8041002e094c4248b95109601b40cc848f0106513c37d8045104500360208017001e01845ca800d020e038404c80db0bea5b94010869f021e03948fa80430052212c20e816f020601dc24d4029a82a2bfc014404381e62ab2010c0db2dca17d45ca800507aa2124426941505ba01f457f8bc700510036020800f002e01845ca874d04a600143f3806d001a014c010870f09f6296456b8aad01c607a474b85ab0a5e44b404183d8801b003c5ca800507aa010c064868d23a647640a592df083a184c42480d70b360ec4034824f001a24a4411894911ea08642de807880c301040308b95002e036c65d80db282a4f5c51792df0d6e1ad401440618c4e010400b82530fce01845ca806d0d1a17dc8ec8849058a1f1c02b91d320b64b7c06b859b05e205bc5a2882309e2080c49c88890e1901b60078a4b153e01b456540798ada02fa030c7e7000a010400b8253001e008c0298b9506ae00845658a59155a038c89696e125be21340f4816f042a100c08b891b07f646bc22c81108083005c0028495098601e400280170082130c24a8057011e018202bc68d00ae2122047c005001e0124011801300be1a940b64041892a001400b84c3008201e643d800507aa2124350869f172a02444254041800a005c2618041251e00fe002803f08fa0a9c05c4041800a005c26184950082015e2fb868d000a0f544268613058a00b42cd808e8083001400b84c3092a003c00f9415020e033c69980cf14be01e4426401781260b8c02b801704a6010404fc8490d261a4437d944f005607fc0fe88230bfa19a43ad8ace8083024c0208057002e094c01a800f172a0d5c17188490d261a4400786fb289e00ac0a981ff104617f4526800915a1024e09a8057802e389431380170c12094c4248b951096066437d944f26ae00ac127900d03fe208a020c017000a47f405a402582ce1e5402040178f0621ec00b82e3006a26f43c68829062a2b4200bc025002e015ca0a406d876a02b202bc9bd001e094c4cf80ad0119005e43d876f002e04d4007804106ad005e00b81348087003c5568a470ebe2a8200bcb9510f600943b780410c12003c0218d7114b21e3c3c68687109a107c00b816f11c225340f48cf90156053c37883db013d010e0468aac80830014049800f009200bc19b80c502ce032c000915b09fe15dc27382510a4a1484402805701a63a14142402590f61dbc129800f000a0094a0a8041013226f40568aa68083012401780c502ce028c06580010562497403684ff1d550096002800f012601d4011807302ce01ec1fd806b2a81005603a802300e6442401f400f80860104414800f002a0094043c08700a9010605e800f007217f40128055015e05fc29e882300820d2c1a6815d00c6284c06cc455070102f600a8025001e01541718087809a03e45cc40039596000c561404583fe00aa021c025010d00ee02180bd0e9a2a9c5358ad1086e1e3c3c680451bd609044bf870d0b7e14643e6803b05ce0bcc8bc816e80531e3c39e400f804a00a409580870086009400283d50d0e044c7128bff001e213435385fd031623d4162866d0b22093a014c15501b220a43438025002a04a41a780db27ae1aac953886b0bd2056c5308e25005211a43c5813081b305540128627002a0b8c1a780db27ae) (ReplayFast.packedGroup 4 0x19c12980f90221001e001800b000e029402680cd000601340028063015e2e8c3848cd517021adc0ba400b800601340028063015e015408f80dd020a1c1c0df85bd02ea378a003c74d000601340028063003202da002c003000e001404382e300aa003c03280af105200e42fe8b3f104605fc1a5834d01b100160058003000a003c02e400b80060014003804d01ba357a002c003000e0b8c0028049001e022408284590172017c70084cd099600bc15540078006002c052800d0026001c0858003001e019405785fd10460d2c1c0834d167e0142003c00300ce001c0264013801a000c00580a5001e019405780050092004c24088931052034c01c80310bfa043c4118ef90c6a0d2c1a687c3167e1152009c00d0006002c02680cd1abd0036001800b05c60134066800d183e019a006c00300160b8c02680cd001a3be4018400d800a0124001800b05c60134066802f018a059c02c80950aea0502005c003001600d401b800c8017000c0098031000a090400780c1092a003401a804d0fce019405783d52df637240e180a70ebe0a2c13d89391226421c02586ab175606dc28e850d0015004e01a80250269003601a80050013005409a400380120b8c0018013001a21eca36884908061a340458029002e0036009800905c61d340108e25001a)) (q (ReplayFast.packedGroup 3 0x8c00f805f1cc609ba002c1f1000d0006001800b00220004215871b001236341f840018006002c0248011005e031405a816700b201d406a80010136037c002942500dd002e001801104c6002c00181bb08e211d460d88690f9609ec00396f7000e14c48498cad0205002e001813b04c60044005842b073e04f40aa82d28017000c008826308e2164c017801c800f01fc001c717000500162ba852a8007003c0018065000a018c003812705c5001e0018007010e1f9c001804d000a018c0078065000e019c07f8bdf12760ed40578e61024a09ec12c82990c4e244c49e800b006204641e385ab1dfa040c98689da8017) (q (ReplayFast.packedGroup 2 0x4002826f1832108a002c0030002108c0088d71000600040028483002a000c31740058006000421182630012001401e4009800616840084005800a000c003813d0846223c13140058006098c211801108c205542b440018002125400180070a62023400840018006001c008800b000206ec34b8003000a) (ReplayFast.packedGroup 1 0x1400380030f06006c0008003018d0016000800307990006003800300020b8c343803501522122000c0030022))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2460741 : (runProg 6 (evenMask 217) (s2460741,get4 s2460741 0) p2460741).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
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
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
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
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h27 h44 h48 h50 h51 h58 h61 h64 h110 h123 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u91 := (R u27 Z1322 27)
  have u112 := (R u48 Z2435 48)
  have u114 := (R u50 Z2541 50)
  have u115 := (R u51 Z2594 51)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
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
  have u49 := (R u57 (R u51 (R u50 Z2490 50) 51) 57)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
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
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2460741 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z2895,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z804 1),Z3975,(R u1 Z804 1),(R u1 Z804 1)⟩,(R (R Z1480 u89 89) u125 125),(R u57 Z2080 57)⟩,⟨⟨(R u7 Z287 7),(R u123 Z3255 123),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1000,Z4059,Z1000,Z1000⟩,Z1564,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z469,Z3489,Z469,Z469⟩,(R u71 Z1150 71),Z1730,(R (R (R u50 Z2567 50) u58 58) u178 178)⟩,⟨⟨(R Z630 u69 69),Z3825,(R Z630 u69 69),(R Z630 u69 69)⟩,(R u27 Z1336 27),Z1895,Z2762⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u57 Z2928 57),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u50 Z860 50),Z3993,(R u50 Z860 50),(R u50 Z860 50)⟩,Z1499,(R (R (R Z2166 u105 105) u110 110) u122 122)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z3314 u112 112),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1039,Z4092,Z1039,Z1039⟩,(R (R Z1609 u64 64) u160 160),Z2348⟩,⟨⟨(R Z521 u91 91),Z3602,(R Z521 u91 91),(R Z521 u91 91)⟩,Z1187,Z1774,(R u51 Z2654 51)⟩,⟨⟨(R u70 Z667 70),Z3911,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u27 Z1384 27),(R u70 Z1938 70),(R Z2800 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3098,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u51 (R u27 Z907 27) 51),Z4015,(R u51 (R u27 Z907 27) 51),(R u51 (R u27 Z907 27) 51)⟩,Z1519,(R u123 Z2215 123)⟩,⟨⟨(R u1 Z382 1),Z3357,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1074 6),Z4114,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1629,Z2398⟩,⟨⟨Z560,Z3663,Z560,Z560⟩,(R u57 (R u27 Z1220 27) 57),Z1828,Z2692⟩,⟨⟨(R Z709 u143 143),Z3933,(R Z709 u143 143),(R Z709 u143 143)⟩,Z1416,(R u7 Z1978 7),(R u51 Z2818 51)⟩⟩,⟨⟨⟨(R u6 Z259 6),(R (R Z3210 u110 110) u122 122),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R Z973 u148 148),Z4036,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1538,(R Z2275 u112 112)⟩,⟨⟨Z437,Z3415,Z437,Z437⟩,⟨(R u7 Z1113 7),Z4139,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u65 Z1670 65),(R u48 Z2437 48)⟩,⟨⟨Z596,Z3749,Z596,Z596⟩,(R (R Z1292 u58 58) u154 154),Z1851,Z2736⟩,⟨⟨(R u48 Z749 48),Z3953,(R u48 Z749 48),(R u48 Z749 48)⟩,Z1440,Z2023,(R Z2855 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2899,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z821 65),Z3979,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1484,Z2117⟩,⟨⟨(R u7 Z296 7),Z3291,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1004,Z4077,Z1004,Z1004⟩,Z1576,(R u48 Z2333 48)⟩,⟨⟨Z478,Z3517,Z478,Z478⟩,(R u71 Z1156 71),(R Z1745 u114 114),(R (R (R u51 (R Z2616 u49 49) 51) u59 59) u179 179)⟩,⟨⟨(R u6 Z638 6),Z3896,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R (R u27 Z1346 27) u59 59) u155 155),Z1905,Z2767⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u123 (R u121 Z3037 121) 123),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z873,Z3997,Z873,Z873⟩,Z1506,Z2181⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3318,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1048,Z4099,Z1048,Z1048⟩,(R (R Z1613 u64 64) u160 160),(R u48 Z2384 48)⟩,⟨⟨Z527,Z3613,Z527,Z527⟩,Z1193,(R Z1796 u115 115),(R u50 Z2658 50)⟩,⟨⟨(R Z682 u110 110),Z3915,(R Z682 u110 110),(R Z682 u110 110)⟩,Z1388,(R u70 Z1950 70),(R Z2805 u114 114)⟩⟩,⟨⟨⟨Z141,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),Z141,Z141⟩,⟨(R u51 (R u27 Z916 27) 51),Z4020,(R u51 (R u27 Z916 27) 51),(R u51 (R u27 Z916 27) 51)⟩,Z1525,Z2252⟩,⟨⟨(R Z391 u137 137),Z3375,(R Z391 u137 137),(R Z391 u137 137)⟩,⟨(R u70 Z1086 70),Z4121,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1635,Z2419⟩,⟨⟨Z568,Z3670,Z568,Z568⟩,(R u57 (R u27 Z1229 27) 57),Z1837,(R (R Z2696 u114 114) u115 115)⟩,⟨⟨(R u71 Z721 71),Z3937,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1420,(R u71 Z1997 71),(R u51 Z2823 51)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z978,Z4043,Z978,Z978⟩,Z1543,Z2281⟩,⟨⟨Z446,Z3424,Z446,Z446⟩,⟨(R u7 Z1122 7),Z4161,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1693,(R (R (R u48 (R Z2456 u44 44) 48) u64 64) u176 176)⟩,⟨⟨(R Z604 u5 5),Z3756,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1307,Z1869,(R Z2750 u125 125)⟩,⟨⟨(R u48 Z758 48),Z3957,(R u48 Z758 48),(R u48 Z758 48)⟩,(R (R Z1451 u61 61) u157 157),Z2038,Z2860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2904,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z845,Z3983,Z845,Z845⟩,Z1488,Z2135⟩,⟨⟨(R u71 Z302 71),Z3297,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1022,Z4081,Z1022,Z1022⟩,(R Z1585 u91 91),Z2337⟩,⟨⟨(R u27 Z486 27),Z3524,(R u27 Z486 27),(R u27 Z486 27)⟩,Z1170,Z1751,(R (R (R u51 (R Z2620 u49 49) 51) u59 59) u179 179)⟩,⟨⟨(R u6 Z647 6),Z3901,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u27 Z1376 27),(R u6 Z1915 6),Z2777⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u123 Z3084 123),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z895 u114 114),Z4007,(R Z895 u114 114),(R Z895 u114 114)⟩,Z1510,(R (R (R Z2191 u44 44) u59 59) u171 171)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3323,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1057,Z4103,Z1057,Z1057⟩,Z1618,(R u48 Z2388 48)⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3639,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,Z1200,Z1800,(R u50 Z2662 50)⟩,⟨⟨(R u7 Z694 7),Z3919,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1392,(R u7 Z1965 7),Z2809⟩⟩,⟨⟨⟨Z164,(R (R (R Z3183 u58 58) u61 61) u190 190),Z164,Z164⟩,⟨(R (R Z950 u91 91) u115 115),Z4027,(R (R Z950 u91 91) u115 115),(R (R Z950 u91 91) u115 115)⟩,Z1530,Z2259⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3382,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u70 Z1095 70),Z4128,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1639,Z2424⟩,⟨⟨Z575,Z3692,Z575,Z575⟩,(R u57 Z1235 57),Z1841,Z2704⟩,⟨⟨(R u71 Z729 71),Z3942,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1425 u91 91),(R u71 Z2003 71),Z2835⟩⟩,⟨⟨⟨(R u70 Z274 70),(R (R (R Z3237 u59 59) u61 61) u191 191),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z985,Z4047,Z985,Z985⟩,(R u27 Z1547 27),(R (R Z2300 u61 61) u173 173)⟩,⟨⟨Z453,Z3443,Z453,Z453⟩,⟨(R u7 Z1129 7),Z4165,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u50 Z1701 50),(R (R (R u48 (R Z2461 u44 44) 48) u64 64) u176 176)⟩,⟨⟨Z613,Z3813,Z613,Z613⟩,(R (R Z1319 u89 89) u122 122),Z1880,(R u50 Z2754 50)⟩,⟨⟨(R Z787 u112 112),Z3961,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1456,(R Z2061 u112 112),Z2875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2908,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u50 Z852 50),Z3989,(R u50 Z852 50),(R u50 Z852 50)⟩,Z1493,(R (R (R Z2143 u44 44) u58 58) u170 170)⟩,⟨⟨(R u71 Z310 71),Z3305,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1032,Z4088,Z1032,Z1032⟩,Z1595,(R u48 Z2342 48)⟩,⟨⟨Z496,Z3548,Z496,Z496⟩,Z1178,(R u51 Z1760 51),(R u51 (R u50 Z2650 50) 51)⟩,⟨⟨(R u6 Z653 6),Z3905,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u27 Z1380 27),(R u6 Z1923 6),Z2787⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u123 Z3088 123),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u27 Z900 27),Z4011,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1514,(R u123 Z2202 123)⟩,⟨⟨(R u1 Z373 1),Z3328,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1067 6),Z4110,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1623,Z2393⟩,⟨⟨Z554,Z3645,Z554,Z554⟩,Z1210,(R (R Z1820 u44 44) u164 164),Z2666⟩,⟨⟨(R u7 Z701 7),Z3929,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1412,(R u7 Z1973 7),(R u51 Z2813 51)⟩⟩,⟨⟨⟨Z190,(R (R Z3206 u122 122) u125 125),Z190,Z190⟩,⟨Z954,Z4031,Z954,Z954⟩,Z1534,Z2269⟩,⟨⟨Z428,Z3388,Z428,Z428⟩,⟨(R u70 Z1102 70),Z4135,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u1 Z1649 1),(R Z2430 u112 112)⟩,⟨⟨Z579,Z3701,Z579,Z579⟩,Z1277,Z1847,(R (R Z2724 u61 61) u181 181)⟩,⟨⟨Z739,Z3947,Z739,Z739⟩,Z1430,Z2014,Z2846⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3245,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z992,Z4052,Z992,Z992⟩,(R u27 Z1553 27),(R (R (R Z2323 u105 105) u110 110) u125 125)⟩,⟨⟨Z460,Z3470,Z460,Z460⟩,(R u71 Z1142 71),Z1715,(R (R (R u50 (R Z2562 u49 49) 50) u58 58) u178 178)⟩,⟨⟨Z622,Z3820,Z622,Z622⟩,(R u27 Z1327 27),Z1886,(R u50 Z2758 50)⟩,⟨⟨Z792,Z3971,Z792,Z792⟩,(R (R Z1476 u89 89) u125 125),(R u57 Z2072 57),(R (R Z2885 u64 64) u184 184)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2896,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z806 1),Z3976,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1481,(R u57 Z2081 57)⟩,⟨⟨(R u7 Z292 7),(R u123 Z3256 123),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1001,Z4060,Z1001,Z1001⟩,Z1569,(R u48 Z2330 48)⟩,⟨⟨Z472,Z3491,Z472,Z472⟩,(R u71 Z1152 71),(R Z1742 u114 114),(R u51 Z2604 51)⟩,⟨⟨(R Z631 u69 69),Z3854,(R Z631 u69 69),(R Z631 u69 69)⟩,(R u27 Z1339 27),(R Z1900 u69 69),(R u50 Z2764 50)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61) u185 185),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u50 Z863 50),Z3994,(R u50 Z863 50),(R u50 Z863 50)⟩,Z1500,(R (R Z2167 u105 105) u122 122)⟩,⟨⟨Z315,(R Z3315 u112 112),Z315,Z315⟩,⟨Z1041,Z4093,Z1041,Z1041⟩,(R (R Z1610 u64 64) u160 160),Z2354⟩,⟨⟨(R Z524 u91 91),Z3603,(R Z524 u91 91),(R Z524 u91 91)⟩,Z1189,Z1777,(R u51 Z2655 51)⟩,⟨⟨(R u70 Z670 70),Z3912,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u27 Z1385 27),(R u70 Z1941 70),(R Z2801 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3104 u122 122),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u27 Z909 27),Z4016,(R u27 Z909 27),(R u27 Z909 27)⟩,Z1520,(R u123 Z2216 123)⟩,⟨⟨(R u1 Z383 1),Z3359,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1076 6),Z4118,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1631,Z2399⟩,⟨⟨Z564,Z3665,Z564,Z564⟩,(R u57 Z1223 57),Z1831,Z2693⟩,⟨⟨(R u71 Z714 71),Z3934,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1417,(R u71 Z1988 71),(R u51 Z2819 51)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3211,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z975 u148 148),Z4037,(R Z975 u148 148),(R Z975 u148 148)⟩,(R u27 Z1539 27),Z2276⟩,⟨⟨Z440,Z3417,Z440,Z440⟩,⟨(R u7 Z1116 7),Z4158,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u65 Z1673 65),(R u48 Z2439 48)⟩,⟨⟨Z599,Z3750,Z599,Z599⟩,(R (R Z1293 u58 58) u154 154),Z1852,Z2742⟩,⟨⟨Z751,Z3954,Z751,Z751⟩,Z1442,(R u48 Z2025 48),(R Z2857 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2900,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z824 65),Z3980,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1485,Z2122⟩,⟨⟨(R u7 Z297 7),Z3292,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1009,Z4078,Z1009,Z1009⟩,(R Z1581 u91 91),Z2334⟩,⟨⟨(R u27 Z480 27),Z3519,(R u27 Z480 27),(R u27 Z480 27)⟩,Z1158,Z1746,(R (R u51 (R Z2617 u49 49) 51) u179 179)⟩,⟨⟨(R u6 Z641 6),Z3897,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R (R u27 Z1347 27) u59 59) u155 155),(R u6 Z1909 6),Z2768⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u123 (R (R Z3050 u91 91) u115 115) 123),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z876,Z3998,Z876,Z876⟩,Z1507,Z2183⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3319,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1051 u69 69),Z4100,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1615,(R u48 Z2385 48)⟩,⟨⟨Z528,Z3632,Z528,Z528⟩,Z1194,(R Z1797 u115 115),(R u50 Z2659 50)⟩,⟨⟨Z686,Z3916,Z686,Z686⟩,Z1389,(R Z1952 u110 110),Z2806⟩⟩,⟨⟨⟨Z161,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),Z161,Z161⟩,⟨Z925,Z4021,Z925,Z925⟩,Z1526,Z2253⟩,⟨⟨(R u65 Z396 65),Z3376,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1089 70),Z4122,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1636,Z2420⟩,⟨⟨Z569,Z3689,Z569,Z569⟩,(R u57 (R u27 Z1231 27) 57),Z1838,(R (R Z2697 u114 114) u115 115)⟩,⟨⟨(R u71 Z723 71),Z3938,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1421,(R u71 Z1999 71),(R u51 Z2824 51)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z981,Z4044,Z981,Z981⟩,Z1544,Z2283⟩,⟨⟨Z448,Z3425,Z448,Z448⟩,⟨(R u7 Z1124 7),Z4162,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u50 Z1696 50),(R (R (R u48 (R Z2458 u44 44) 48) u64 64) u176 176)⟩,⟨⟨Z609,Z3757,Z609,Z609⟩,Z1312,(R Z1874 u5 5),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z760,Z3958,Z760,Z760⟩,(R (R Z1452 u61 61) u157 157),Z2043,Z2862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2905,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z846,Z3984,Z846,Z846⟩,Z1490,(R (R (R Z2138 u44 44) u58 58) u170 170)⟩,⟨⟨(R u71 Z303 71),Z3299,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1025 u5 5),Z4085,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R Z1586 u91 91),Z2339⟩,⟨⟨Z487,Z3545,Z487,Z487⟩,Z1172,(R u51 Z1752 51),Z2647⟩,⟨⟨(R u6 Z648 6),Z3902,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u27 Z1377 27),(R u6 Z1918 6),Z2781⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u123 Z3085 123),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z896 u114 114),Z4008,(R Z896 u114 114),(R Z896 u114 114)⟩,Z1511,(R (R (R Z2193 u44 44) u59 59) u171 171)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3325,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1060 6),Z4104,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1620,(R u48 Z2389 48)⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3641,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,Z1202,Z1803,(R u50 Z2663 50)⟩,⟨⟨(R u7 Z695 7),Z3920,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1393,(R u7 Z1967 7),Z2810⟩⟩,⟨⟨⟨Z187,(R (R (R Z3184 u58 58) u64 64) u190 190),Z187,Z187⟩,⟨Z951,Z4028,Z951,Z951⟩,Z1531,Z2263⟩,⟨⟨Z421,Z3384,Z421,Z421⟩,⟨(R u70 Z1097 70),Z4129,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1640,Z2425⟩,⟨⟨Z576,Z3696,Z576,Z576⟩,Z1269,Z1842,(R (R (R Z2721 u49 49) u61 61) u181 181)⟩,⟨⟨(R u71 Z730 71),Z3944,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1426 u91 91),(R u71 Z2004 71),Z2836⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u123 Z3242 123),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z986,Z4049,Z986,Z986⟩,Z1549,(R (R Z2301 u61 61) u173 173)⟩,⟨⟨Z454,Z3445,Z454,Z454⟩,⟨(R u7 Z1130 7),Z4166,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u50 Z1705 50),(R u50 Z2554 50)⟩,⟨⟨Z616,Z3816,Z616,Z616⟩,(R (R Z1320 u89 89) u122 122),Z1881,Z2755⟩,⟨⟨(R Z789 u112 112),Z3962,(R Z789 u112 112),(R Z789 u112 112)⟩,Z1457,(R Z2062 u112 112),(R (R Z2880 u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2909,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u50 Z854 50),Z3990,(R u50 Z854 50),(R u50 Z854 50)⟩,Z1494,Z2158⟩,⟨⟨(R u71 Z311 71),Z3308,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1034,Z4089,Z1034,Z1034⟩,Z1598,(R u48 Z2343 48)⟩,⟨⟨Z501,Z3550,Z501,Z501⟩,Z1181,(R u51 Z1763 51),(R u51 (R u50 Z2651 50) 51)⟩,⟨⟨(R Z656 u142 142),Z3906,(R Z656 u142 142),(R Z656 u142 142)⟩,(R u27 Z1381 27),(R u6 Z1924 6),Z2788⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3095,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u51 Z902 51),Z4012,(R u51 Z902 51),(R u51 Z902 51)⟩,Z1516,(R u123 Z2206 123)⟩,⟨⟨(R u1 Z376 1),Z3351,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1069 6),Z4111,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1626,Z2394⟩,⟨⟨Z555,Z3649,Z555,Z555⟩,Z1212,(R (R Z1823 u44 44) u164 164),Z2667⟩,⟨⟨(R u7 Z703 7),Z3930,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1413,(R u7 Z1974 7),Z2814⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R (R Z3207 u110 110) u122 122) u125 125),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z957,Z4032,Z957,Z957⟩,(R u27 Z1535 27),(R Z2271 u112 112)⟩,⟨⟨Z431,Z3390,Z431,Z431⟩,⟨(R u70 Z1103 70),Z4136,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u1 Z1653 1),(R Z2431 u112 112)⟩,⟨⟨Z580,Z3703,Z580,Z580⟩,Z1280,Z1848,(R (R (R Z2725 u49 49) u61 61) u181 181)⟩,⟨⟨(R u48 Z743 48),Z3948,(R u48 Z743 48),(R u48 Z743 48)⟩,Z1433,(R u48 Z2016 48),Z2847⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3246,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z995,Z4053,Z995,Z995⟩,Z1558,(R (R Z2324 u105 105) u110 110)⟩,⟨⟨Z463,Z3472,Z463,Z463⟩,(R u71 Z1144 71),Z1720,(R (R (R u50 (R Z2563 u49 49) 50) u58 58) u178 178)⟩,⟨⟨Z625,Z3821,Z625,Z625⟩,(R u27 Z1328 27),Z1889,(R u50 Z2759 50)⟩,⟨⟨(R u1 Z795 1),Z3972,(R u1 Z795 1),(R u1 Z795 1)⟩,(R (R Z1477 u89 89) u125 125),(R u57 Z2074 57),Z2890⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z2897,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u1 Z809 1),Z3977,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1482,(R u57 Z2083 57)⟩,⟨⟨(R u7 Z293 7),Z3257,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z1002,Z4061,Z1002,Z1002⟩,Z1570,(R u48 Z2331 48)⟩,⟨⟨Z474,Z3495,Z474,Z474⟩,(R u71 Z1153 71),(R Z1743 u114 114),(R u51 Z2613 51)⟩,⟨⟨Z633,Z3866,Z633,Z633⟩,(R (R (R u27 Z1344 27) u59 59) u155 155),(R Z1901 u69 69),(R u50 Z2765 50)⟩⟩,⟨⟨⟨Z35,(R u123 (R u121 Z3026 121) 123),Z35,Z35⟩,⟨Z866,Z3995,Z866,Z866⟩,Z1502,(R (R (R Z2168 u105 105) u110 110) u122 122)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R Z3316 u112 112),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1043,Z4097,Z1043,Z1043⟩,(R (R Z1611 u64 64) u160 160),Z2382⟩,⟨⟨(R Z525 u91 91),Z3610,(R Z525 u91 91),(R Z525 u91 91)⟩,Z1190,Z1783,(R u51 Z2656 51)⟩,⟨⟨(R u70 Z673 70),Z3913,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1386,(R u70 Z1944 70),(R Z2802 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3158,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u51 Z911 51),Z4018,(R u51 Z911 51),(R u51 Z911 51)⟩,Z1522,(R Z2218 u105 105)⟩,⟨⟨(R u1 Z385 1),Z3372,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1077 6),Z4119,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1633,Z2401⟩,⟨⟨Z565,Z3666,Z565,Z565⟩,(R u57 Z1225 57),Z1835,(R (R Z2694 u114 114) u115 115)⟩,⟨⟨(R u71 Z717 71),Z3935,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1418,(R u71 Z1993 71),Z2820⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3231,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z976 u148 148),Z4038,(R Z976 u148 148),(R Z976 u148 148)⟩,(R u27 Z1540 27),Z2277⟩,⟨⟨Z442,Z3420,Z442,Z442⟩,⟨(R u7 Z1118 7),Z4159,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u65 Z1679 65),(R u48 Z2444 48)⟩,⟨⟨(R Z601 u5 5),Z3752,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1294 u58 58) u154 154),Z1860,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u48 Z752 48),Z3955,(R u48 Z752 48),(R u48 Z752 48)⟩,(R Z1449 u157 157),(R u48 Z2028 48),(R Z2858 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2902,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z830 65),Z3981,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1486,Z2124⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3294,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1013,Z4079,Z1013,Z1013⟩,(R Z1582 u91 91),Z2335⟩,⟨⟨Z481,Z3521,Z481,Z481⟩,Z1163,Z1748,(R (R (R u51 (R Z2618 u49 49) 51) u59 59) u179 179)⟩,⟨⟨(R u6 Z642 6),Z3898,(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R (R u27 Z1348 27) u59 59) u155 155),(R u6 Z1912 6),(R u50 Z2770 50)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3052,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z882,Z4005,Z882,Z882⟩,Z1508,Z2185⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3320,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1053 u69 69),Z4101,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1616,(R u48 Z2386 48)⟩,⟨⟨Z532,Z3633,Z532,Z532⟩,Z1196,(R Z1798 u115 115),(R u50 Z2660 50)⟩,⟨⟨(R u7 Z688 7),Z3917,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1390,Z1958,(R u51 Z2807 51)⟩⟩,⟨⟨⟨Z162,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),Z162,Z162⟩,⟨(R (R Z948 u91 91) u115 115),Z4022,(R (R Z948 u91 91) u115 115),(R (R Z948 u91 91) u115 115)⟩,Z1528,Z2257⟩,⟨⟨(R u65 Z399 65),Z3378,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1091 70),Z4123,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1637,Z2421⟩,⟨⟨Z573,Z3690,Z573,Z573⟩,(R u57 (R u27 Z1232 27) 57),Z1839,Z2700⟩,⟨⟨(R u71 Z726 71),Z3940,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1423 u91 91),(R u71 Z2000 71),Z2830⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R (R Z3235 u61 61) u64 64) u191 191),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z982,Z4045,Z982,Z982⟩,(R u27 Z1545 27),(R (R Z2297 u61 61) u173 173)⟩,⟨⟨Z450,Z3427,Z450,Z450⟩,⟨(R u7 Z1126 7),Z4163,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1698,(R (R (R u48 Z2459 48) u64 64) u176 176)⟩,⟨⟨Z610,Z3810,Z610,Z610⟩,(R (R Z1317 u89 89) u122 122),(R Z1875 u5 5),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z771,Z3959,Z771,Z771⟩,(R (R Z1453 u61 61) u157 157),Z2049,Z2863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2906,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z847,Z3987,Z847,Z847⟩,Z1491,(R (R (R Z2140 u44 44) u58 58) u170 170)⟩,⟨⟨(R u71 Z308 71),Z3301,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1027 u5 5),Z4086,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1587,(R u48 Z2340 48)⟩,⟨⟨(R u27 Z490 27),Z3546,(R u27 Z490 27),(R u27 Z490 27)⟩,Z1174,(R u51 Z1754 51),(R u51 (R u50 Z2648 50) 51)⟩,⟨⟨(R u6 Z650 6),Z3903,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u27 Z1378 27),(R u6 Z1920 6),Z2782⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u123 Z3086 123),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z897 u114 114),Z4009,(R Z897 u114 114),(R Z897 u114 114)⟩,Z1512,(R (R (R Z2194 u44 44) u59 59) u171 171)⟩,⟨⟨Z368,Z3326,Z368,Z368⟩,⟨(R u6 Z1063 6),Z4108,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1621,(R u48 Z2390 48)⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3642,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,Z1204,Z1806,Z2664⟩,⟨⟨(R u7 Z697 7),Z3921,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1394,(R u7 Z1968 7),(R u51 Z2811 51)⟩⟩,⟨⟨⟨Z188,Z3199,Z188,Z188⟩,⟨Z952,Z4029,Z952,Z952⟩,Z1532,Z2264⟩,⟨⟨Z424,Z3385,Z424,Z424⟩,⟨(R u70 Z1099 70),Z4130,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u1 Z1644 1),Z2427⟩,⟨⟨Z577,Z3697,Z577,Z577⟩,Z1274,Z1845,(R (R (R Z2722 u49 49) u61 61) u181 181)⟩,⟨⟨(R u71 Z732 71),Z3945,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1428,Z2005,Z2840⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u123 Z3243 123),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z987,Z4050,Z987,Z987⟩,Z1550,(R (R Z2302 u61 61) u173 173)⟩,⟨⟨Z457,Z3446,Z457,Z457⟩,⟨(R Z1132 u151 151),Z4167,(R Z1132 u151 151),(R Z1132 u151 151)⟩,(R u50 Z1707 50),(R u50 Z2557 50)⟩,⟨⟨Z618,Z3817,Z618,Z618⟩,(R Z1321 u122 122),Z1883,Z2756⟩,⟨⟨(R Z790 u112 112),Z3969,(R Z790 u112 112),(R Z790 u112 112)⟩,Z1462,(R u57 Z2067 57),(R (R Z2881 u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2910,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z856,Z3991,Z856,Z856⟩,Z1496,(R (R (R Z2164 u105 105) u110 110) u122 122)⟩,⟨⟨(R u71 Z312 71),(R Z3311 u112 112),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1035,Z4090,Z1035,Z1035⟩,Z1599,(R u48 Z2345 48)⟩,⟨⟨Z504,Z3551,Z504,Z504⟩,Z1184,Z1768,(R u51 Z2652 51)⟩,⟨⟨(R u70 Z661 70),Z3907,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u27 Z1382 27),(R u6 Z1925 6),Z2793⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3096,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u27 Z903 27),Z4013,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1517,(R u123 Z2213 123)⟩,⟨⟨(R u1 Z377 1),Z3352,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1071 6),Z4112,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1627,Z2395⟩,⟨⟨Z557,Z3651,Z557,Z557⟩,Z1213,(R (R Z1824 u44 44) u164 164),Z2690⟩,⟨⟨(R u7 Z704 7),Z3931,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1414,(R u7 Z1976 7),Z2815⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R Z3208 u110 110) u125 125),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z963,Z4034,Z963,Z963⟩,Z1536,(R Z2272 u112 112)⟩,⟨⟨Z433,Z3412,Z433,Z433⟩,⟨Z1105,Z4137,Z1105,Z1105⟩,(R u1 Z1655 1),(R Z2432 u112 112)⟩,⟨⟨Z581,Z3706,Z581,Z581⟩,Z1286,Z1849,(R (R (R Z2726 u49 49) u61 61) u181 181)⟩,⟨⟨Z745,Z3951,Z745,Z745⟩,Z1434,(R u48 Z2019 48),(R Z2853 u115 115)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3247,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z998,Z4054,Z998,Z998⟩,Z1562,(R (R (R Z2325 u105 105) u110 110) u125 125)⟩,⟨⟨Z466,Z3475,Z466,Z466⟩,(R u71 Z1146 71),Z1721,(R (R (R u50 (R Z2565 u49 49) 50) u58 58) u178 178)⟩,⟨⟨(R Z627 u69 69),Z3823,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u27 Z1333 27),Z1890,(R u50 Z2760 50)⟩,⟨⟨(R u1 Z798 1),Z3973,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1478 u125 125),(R u57 Z2076 57),Z2891⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2898,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R Z814 u49 49) u145 145),Z3978,(R (R Z814 u49 49) u145 145),(R (R Z814 u49 49) u145 145)⟩,Z1483,Z2086⟩,⟨⟨(R u7 Z295 7),(R Z3261 u125 125),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1003,Z4062,Z1003,Z1003⟩,Z1575,(R u48 Z2332 48)⟩,⟨⟨(R u27 Z477 27),Z3496,(R u27 Z477 27),(R u27 Z477 27)⟩,(R u71 Z1155 71),(R Z1744 u114 114),(R (R (R u51 (R Z2615 u49 49) 51) u59 59) u179 179)⟩,⟨⟨(R u6 Z635 6),Z3868,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R (R u27 Z1345 27) u59 59) u155 155),(R Z1902 u69 69),(R u50 Z2766 50)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u123 (R u121 Z3028 121) 123),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z872,Z3996,Z872,Z872⟩,Z1505,Z2170⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3317,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1045,Z4098,Z1045,Z1045⟩,(R (R Z1612 u64 64) u160 160),(R u48 Z2383 48)⟩,⟨⟨(R Z526 u91 91),Z3611,(R Z526 u91 91),(R Z526 u91 91)⟩,Z1191,(R Z1795 u115 115),(R u51 Z2657 51)⟩,⟨⟨(R u70 Z676 70),Z3914,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1387,(R u70 Z1947 70),(R Z2804 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3178,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u51 (R u27 Z913 27) 51),Z4019,(R u51 (R u27 Z913 27) 51),(R u51 (R u27 Z913 27) 51)⟩,Z1523,Z2251⟩,⟨⟨(R u1 Z386 1),Z3373,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R Z1079 u150 150),Z4120,(R Z1079 u150 150),(R Z1079 u150 150)⟩,Z1634,Z2408⟩,⟨⟨Z566,Z3668,Z566,Z566⟩,(R u57 Z1226 57),Z1836,(R (R Z2695 u114 114) u115 115)⟩,⟨⟨(R u71 Z720 71),Z3936,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1419,(R u71 Z1994 71),Z2821⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z977 u148 148),Z4039,(R Z977 u148 148),(R Z977 u148 148)⟩,(R u27 Z1541 27),Z2278⟩,⟨⟨Z443,Z3422,Z443,Z443⟩,⟨(R u7 Z1120 7),Z4160,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R (R Z1687 u105 105) u113 113),(R u48 Z2450 48)⟩,⟨⟨(R Z602 u5 5),Z3754,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1295 u58 58) u154 154),Z1866,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u48 Z755 48),Z3956,(R u48 Z755 48),(R u48 Z755 48)⟩,(R (R Z1450 u61 61) u157 157),Z2034,Z2859⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2903,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R (R Z840 u89 89) u113 113),Z3982,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1487,Z2126⟩,⟨⟨(R u71 Z301 71),Z3295,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1019,Z4080,Z1019,Z1019⟩,(R Z1583 u91 91),Z2336⟩,⟨⟨(R u27 Z484 27),Z3522,(R u27 Z484 27),(R u27 Z484 27)⟩,Z1168,(R u51 Z1749 51),(R (R (R u51 Z2619 51) u59 59) u179 179)⟩,⟨⟨(R u6 Z644 6),Z3900,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1375,(R u6 Z1914 6),(R u50 Z2771 50)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u123 Z3083 123),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z894 u114 114),Z4006,(R Z894 u114 114),(R Z894 u114 114)⟩,Z1509,Z2188⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3321,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1055 u69 69),Z4102,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1617,(R u48 Z2387 48)⟩,⟨⟨Z538,Z3635,Z538,Z538⟩,Z1198,Z1799,(R u50 Z2661 50)⟩,⟨⟨(R u7 Z691 7),Z3918,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1391,(R u7 Z1962 7),Z2808⟩⟩,⟨⟨⟨Z163,(R (R (R Z3182 u61 61) u64 64) u190 190),Z163,Z163⟩,⟨(R (R Z949 u91 91) u115 115),Z4023,(R (R Z949 u91 91) u115 115),(R (R Z949 u91 91) u115 115)⟩,Z1529,Z2258⟩,⟨⟨(R u65 Z405 65),Z3380,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1093 70),Z4127,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1638,Z2422⟩,⟨⟨Z574,Z3691,Z574,Z574⟩,(R u57 Z1234 57),Z1840,Z2703⟩,⟨⟨(R u71 Z727 71),Z3941,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1424 u91 91),(R u71 Z2002 71),Z2834⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z984,Z4046,Z984,Z984⟩,(R u27 Z1546 27),(R (R Z2299 u61 61) u173 173)⟩,⟨⟨Z451,Z3441,Z451,Z451⟩,⟨(R u7 Z1127 7),Z4164,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u50 Z1699 50),(R (R (R u48 (R Z2460 u44 44) 48) u64 64) u176 176)⟩,⟨⟨Z612,Z3811,Z612,Z612⟩,(R (R Z1318 u89 89) u122 122),(R Z1876 u5 5),Z2753⟩,⟨⟨Z777,Z3960,Z777,Z777⟩,(R (R Z1454 u61 61) u157 157),(R Z2059 u112 112),Z2869⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2907,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u50 Z849 50),Z3988,(R u50 Z849 50),(R u50 Z849 50)⟩,Z1492,(R (R (R Z2141 u44 44) u58 58) u170 170)⟩,⟨⟨(R u71 Z309 71),Z3303,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1028 u5 5),Z4087,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1589,(R u48 Z2341 48)⟩,⟨⟨(R u27 Z493 27),Z3547,(R u27 Z493 27),(R u27 Z493 27)⟩,Z1176,(R u51 Z1758 51),(R u51 (R u50 Z2649 50) 51)⟩,⟨⟨(R u6 Z651 6),Z3904,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u27 Z1379 27),(R u6 Z1921 6),Z2783⟩⟩,⟨⟨⟨Z88,(R u123 Z3087 123),Z88,Z88⟩,⟨Z898,Z4010,Z898,Z898⟩,Z1513,(R (R (R Z2195 u44 44) u59 59) u171 171)⟩,⟨⟨(R u1 Z370 1),Z3327,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1065 6),Z4109,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1622,(R u48 Z2392 48)⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3644,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,Z1207,Z1812,Z2665⟩,⟨⟨(R u7 Z700 7),Z3922,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1395,(R u7 Z1971 7),(R u51 Z2812 51)⟩⟩,⟨⟨⟨Z189,(R (R (R Z3205 u110 110) u122 122) u125 125),Z189,Z189⟩,⟨Z953,Z4030,Z953,Z953⟩,Z1533,Z2265⟩,⟨⟨Z425,Z3386,Z425,Z425⟩,⟨(R u70 Z1100 70),Z4131,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u1 Z1647 1),(R Z2429 u112 112)⟩,⟨⟨Z578,Z3699,Z578,Z578⟩,Z1275,Z1846,(R (R Z2723 u49 49) u181 181)⟩,⟨⟨Z735,Z3946,Z735,Z735⟩,Z1429,Z2011,Z2841⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u123 Z3244 123),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z990,Z4051,Z990,Z990⟩,(R u27 Z1552 27),Z2317⟩,⟨⟨Z459,Z3469,Z459,Z459⟩,(R u71 Z1139 71),(R u50 Z1710 50),(R u50 Z2560 50)⟩,⟨⟨Z619,Z3818,Z619,Z619⟩,(R u27 Z1325 27),Z1884,Z2757⟩,⟨⟨(R Z791 u112 112),Z3970,(R Z791 u112 112),(R Z791 u112 112)⟩,Z1468,(R u57 Z2070 57),(R (R Z2884 u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2911,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u50 Z858 50),Z3992,(R u50 Z858 50),(R u50 Z858 50)⟩,Z1497,(R (R Z2165 u105 105) u110 110)⟩,⟨⟨(R u71 Z313 71),(R Z3313 u112 112),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1037,Z4091,Z1037,Z1037⟩,Z1601,Z2346⟩,⟨⟨Z507,Z3598,Z507,Z507⟩,Z1186,Z1773,(R u51 Z2653 51)⟩,⟨⟨(R u70 Z664 70),Z3908,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u27 Z1383 27),(R u70 Z1935 70),Z2794⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3097,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u51 Z905 51),Z4014,(R u51 Z905 51),(R u51 Z905 51)⟩,Z1518,Z2214⟩,⟨⟨(R u1 Z379 1),Z3353,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1073 6),Z4113,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1628,Z2396⟩,⟨⟨Z558,Z3661,Z558,Z558⟩,Z1214,(R (R Z1825 u44 44) u164 164),Z2691⟩,⟨⟨(R u7 Z706 7),Z3932,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1415,(R u7 Z1977 7),(R u51 Z2817 51)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R (R Z3209 u110 110) u122 122) u125 125),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z972 u148 148),Z4035,(R Z972 u148 148),(R Z972 u148 148)⟩,Z1537,(R Z2274 u112 112)⟩,⟨⟨Z434,Z3413,Z434,Z434⟩,⟨Z1110,Z4138,Z1110,Z1110⟩,(R (R Z1661 u49 49) u161 161),(R Z2433 u112 112)⟩,⟨⟨Z590,Z3746,Z590,Z590⟩,(R (R Z1291 u58 58) u154 154),Z1850,Z2729⟩,⟨⟨(R u48 Z746 48),Z3952,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1439,(R u48 Z2022 48),(R Z2854 u115 115)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u123 Z3254 123),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z999,Z4058,Z999,Z999⟩,Z1563,(R (R (R Z2327 u105 105) u110 110) u125 125)⟩,⟨⟨Z468,Z3488,Z468,Z468⟩,(R u71 Z1148 71),Z1724,(R (R (R u50 (R Z2566 u49 49) 50) u58 58) u178 178)⟩,⟨⟨(R Z628 u69 69),Z3824,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u27 Z1334 27),Z1892,Z2761⟩,⟨⟨(R u1 Z800 1),Z3974,(R u1 Z800 1),(R u1 Z800 1)⟩,(R (R Z1479 u89 89) u125 125),(R u57 Z2078 57),Z2892⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2460741 ok2460741)
