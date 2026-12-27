import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2158521 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3277079) (lf 286739) (lf 286739)) (node (lf 819750800968704134) (lf 117659019165736) (lf 819750800968704134) (lf 819750800968704134)) (lf 12953559225) (lf 9371954918371161194702)) (node (node (lf 927837191354318982) (lf 3211601) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11745452199) (lf 126457259802696) (lf 11745452199) (lf 11745452199)) (lf 129207314784459) (lf 7584129065)) (node (node (lf 118209782145171) (lf 1187845) (lf 118209782145171) (lf 118209782145171)) (lf 35737953558581) (lf 186922681532436) (lf 140203907735727)) (node (node (lf 6375612447) (lf 15436144742) (lf 6375612447) (lf 6375612447)) (lf 11658630518499585654812) (lf 122610245001371) (lf 17114783967))) (node (node (node (lf 1105927) (lf 3309861) (lf 1105927) (lf 1105927)) (node (lf 101716168319113) (lf 123157382692916) (lf 101716168319113) (lf 101716168319113)) (lf 97926681079912863791333380) (lf 15101321433)) (node (node (lf 12013707411) (lf 3178845) (lf 12013707411) (lf 12013707411)) (node (lf 132503030849705) (lf 125358687682646) (lf 132503030849705) (lf 132503030849705)) (lf 14832771277) (lf 130307900137643)) (node (node (lf 88520954912905) (lf 14227767301) (lf 88520954912905) (lf 88520954912905)) (lf 66524816023593) (lf 188022797295686) (lf 7583965233)) (node (node (lf 53330676293663) (lf 12215001142) (lf 53330676293663) (lf 53330676293663)) (lf 12685058221) (lf 123709890978005) (lf 17114603713))) (node (node (node (lf 7379454313395251101828) (lf 3522869) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 102266259734699) (lf 128655075131446) (lf 102266259734699) (lf 102266259734699)) (lf 98531217785703672605851654) (lf 129757741859012)) (node (node (lf 86321931657363) (lf 3309929) (lf 86321931657363) (lf 86321931657363)) (node (lf 1387141674337476644) (lf 131956428636256) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 16040730831) (lf 15906726117)) (node (node (lf 120407194837147) (lf 16643981317) (lf 120407194837147) (lf 120407194837147)) (lf 136901614280873) (lf 123709622509781) (lf 16712130775)) (node (node (lf 2617548835) (lf 15302008932) (lf 2617548835) (lf 2617548835)) (lf 106115691405487) (lf 8265136760400524181660) (lf 3350935))) (node (node (node (lf 918828892453732484) (lf 3359043) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 15906349229) (lf 109964048269376) (lf 15906349229) (lf 15906349229)) (lf 110514274869385) (lf 1071983720075411622)) (node (node (lf 47830433718291) (lf 3473785) (lf 47830433718291) (lf 47830433718291)) (node (lf 1396149973103861798) (lf 139654083887216) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 132505178595529) (lf 62129856929871)) (node (node (lf 6241624093) (lf 12483354682) (lf 6241624093) (lf 6241624093)) (lf 103916399583387) (lf 136904298930377) (lf 1040491)) (node (node (lf 1026915284316102788) (lf 109961363914776) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 9371810785588751548574) (lf 123710025195735) (lf 3293453)))) (node (node (node (node (lf 1204357) (lf 3424537) (lf 1204357) (lf 1204357)) (node (lf 1384489) (lf 126455112319016) (lf 1384489) (lf 1384489)) (lf 7121298999747529801888) (lf 9371954918370892693662)) (node (node (lf 401425) (lf 3424597) (lf 401425) (lf 401425)) (node (lf 16040452263) (lf 139651399532616) (lf 16040452263) (lf 16040452263)) (lf 1679437) (lf 8121098313)) (node (node (lf 7896026205551489900678) (lf 10201636888) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 35737953558569) (lf 121510330785989) (lf 140203773485263)) (node (node (lf 10805829783) (lf 16107233392) (lf 10805829783) (lf 10805829783)) (lf 106115557187741) (lf 990912328639266970) (lf 17114587327))) (node (node (node (lf 581639) (lf 3309863) (lf 581639) (lf 581639)) (node (lf 792726454291169416) (lf 131953475846196) (lf 792726454291169416) (lf 792726454291169416)) (lf 125908377247941) (lf 15101272225)) (node (node (lf 14161207443) (lf 3375457) (lf 14161207443) (lf 14161207443)) (node (lf 7084346957107568115856) (lf 136353804124246) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 15906611405) (lf 1071986469458690250)) (node (node (lf 6789122479188201341064) (lf 14630469637) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101717107974313) (lf 1540282755446259734) (lf 16175177937)) (node (node (lf 53330676293657) (lf 12886089792) (lf 53330676293657) (lf 53330676293657)) (lf 35738356244535) (lf 121510733455565) (lf 1974497))) (node (node (node (lf 368669) (lf 3473719) (lf 368669) (lf 368669)) (node (lf 3288703013) (lf 105565599039546) (lf 3288703013) (lf 3288703013)) (lf 127008023060679) (lf 129757741613220)) (node (node (lf 117108525670547) (lf 3285391) (lf 117108525670547) (lf 117108525670547)) (node (lf 101716973740197) (lf 128658162139236) (lf 101716973740197) (lf 101716973740197)) (lf 14966972615) (lf 15906726061)) (node (node (lf 102815008776339) (lf 1187847) (lf 102815008776339) (lf 102815008776339)) (lf 136901614182553) (lf 123709622509769) (lf 17114783927)) (node (node (lf 29139809902627) (lf 15704662122) (lf 29139809902627) (lf 29139809902627)) (lf 106115691372703) (lf 69825498701915) (lf 3547567))) (node (node (node (lf 385055) (lf 3342661) (lf 385055) (lf 385055)) (node (lf 4228259887) (lf 123158187999296) (lf 4228259887) (lf 4228259887)) (lf 972891882211819716) (lf 7584145509)) (node (node (lf 47832446984211) (lf 3219847) (lf 47832446984211) (lf 47832446984211)) (lf 1396149973036613654) (lf 8855446076609906966672) (lf 69826438324327)) (node (node (lf 14832345243) (lf 13422878792) (lf 14832345243) (lf 14832345243)) (lf 102816351084699) (lf 9150593986187843240136) (lf 876603)) (node (node (lf 56627600613411) (lf 125354526933016) (lf 56627600613411) (lf 56627600613411)) (lf 1581121) (lf 123710025162959) (lf 3244303)))) (node (node (node (node (lf 73733) (lf 3195163) (lf 73733) (lf 73733)) (node (lf 2751782921) (lf 139649252048936) (lf 2751782921) (lf 2751782921)) (lf 1450199766641705027) (lf 53332689952801)) (node (node (lf 1450129) (lf 3359063) (lf 1450129) (lf 1450129)) (node (lf 62126769446959) (lf 125358553464916) (lf 62126769446959) (lf 62126769446959)) (lf 6241787981) (lf 13282196221107966115880)) (node (node (lf 10330428900450345598996) (lf 12080685108) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 66524279136281) (lf 121510330671253) (lf 8855513644349823500462)) (node (node (lf 12819095707) (lf 17046757502) (lf 12819095707) (lf 12819095707)) (lf 12685107381) (lf 53332555817037) (lf 2089201))) (node (node (node (lf 1630343) (lf 3178801) (lf 1630343) (lf 1630343)) (node (lf 1400875) (lf 105565330604086) (lf 1400875) (lf 1400875)) (lf 1026937276964839556) (lf 15772475619)) (node (node (lf 1220629) (lf 3490145) (lf 1220629) (lf 1220629)) (node (lf 12550840499) (lf 126458467762266) (lf 12550840499) (lf 12550840499)) (lf 6376005711) (lf 1071985919098699946)) (node (node (lf 7969822190145161576584) (lf 15301640197) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 136902151184567) (lf 135804250415303) (lf 2023635)) (node (node (lf 106113677893785) (lf 14228267092) (lf 106113677893785) (lf 106113677893785)) (lf 35738356211759) (lf 14832853149) (lf 16175079617))) (node (node (node (lf 1417361) (lf 3277117) (lf 1417361) (lf 1417361)) (node (lf 11611234469) (lf 119859250413626) (lf 11611234469) (lf 11611234469)) (lf 1035945575865442438) (lf 1612349146650951718)) (node (node (lf 117110136316053) (lf 3482023) (lf 117110136316053) (lf 117110136316053)) (node (lf 103915996881045) (lf 128658296356966) (lf 103915996881045) (lf 103915996881045)) (lf 1712209) (lf 16175177933)) (node (node (lf 837756402579759250) (lf 10201653272) (lf 837756402579759250) (lf 837756402579759250)) (lf 9150449853405433495704) (lf 119311441666201) (lf 9372063017957162926262)) (node (node (lf 55528894308389) (lf 16644186232) (lf 55528894308389) (lf 55528894308389)) (lf 105015911309471) (lf 53332690001951) (lf 3227913))) (node (node (node (lf 1433745) (lf 3260743) (lf 1433745) (lf 1433745)) (node (lf 4228243495) (lf 131954281152576) (lf 4228243495) (lf 4228243495)) (lf 972891882211819656) (lf 8121098343)) (node (node (lf 87421443301523) (lf 3408255) (lf 87421443301523) (lf 87421443301523)) (lf 105015642742935) (lf 14295916691) (lf 110620845065368920025317422)) (node (node (lf 12684861589) (lf 14362402902) (lf 12684861589) (lf 12684861589)) (lf 846779546229620890) (lf 9150593986187708924056) (lf 1810621)) (node (node (lf 56628540137507) (lf 136349643374616) (lf 56628540137507) (lf 56628540137507)) (lf 11806208975238779568176) (lf 140202833862815) (lf 3522835)))) (node (node (node (node (lf 1122437) (lf 3293473) (lf 1122437) (lf 1122437)) (node (lf 92919941079177) (lf 109963242962996) (lf 92919941079177) (lf 92919941079177)) (lf 55531042021443) (lf 1585320401457250336)) (node (node (lf 1812127763) (lf 3490135) (lf 1812127763) (lf 1812127763)) (node (lf 91882494582086001678942224) (lf 136353669906516) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 13758980293) (lf 13355938164705535279146)) (node (node (lf 119307817394327) (lf 12483338298) (lf 119307817394327) (lf 119307817394327)) (lf 31339638497305) (lf 990909030104334484) (lf 1974385)) (node (node (lf 14966841503) (lf 11275477032) (lf 14966841503) (lf 14966841503)) (lf 106115557138589) (lf 53332555767885) (lf 17114800353))) (node (node (node (lf 79791760605864921497911300) (lf 3375413) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 102816082665643) (lf 119858981978166) (lf 102816082665643) (lf 102816082665643)) (lf 56630687899719) (lf 1603340847750348836)) (node (node (lf 46732801155093) (lf 3359079) (lf 46732801155093) (lf 46732801155093)) (node (lf 12550824083) (lf 139652607492186) (lf 12550824083) (lf 12550824083)) (lf 7449862223) (lf 132507057873125)) (node (node (lf 10404368998033204142098) (lf 15704342533) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 106115288703145) (lf 9076798002144061571222) (lf 1728691)) (node (node (lf 8264866511433774596240) (lf 14630920282) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 69823350956063) (lf 15101305037) (lf 3195139))) (node (node (node (lf 1679493) (lf 3440961) (lf 1679493) (lf 1679493)) (node (lf 12685025453) (lf 128655343566906) (lf 12685025453) (lf 12685025453)) (lf 5436416069) (lf 135805726941351)) (node (node (lf 7822230220957683957892) (lf 3375481) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 846776247694688404) (lf 131957099724906) (lf 846776247694688404) (lf 846776247694688404)) (lf 62128917192781) (lf 8855504637150434525356)) (node (node (lf 2214830101) (lf 12080701492) (lf 2214830101) (lf 2214830101)) (lf 105016045559979) (lf 123709622493337) (lf 16712130745)) (node (node (lf 125905692598437) (lf 98966247473176) (lf 125905692598437) (lf 125905692598437)) (lf 140200551833775) (lf 69825364451415) (lf 3178765))) (node (node (node (lf 1695879) (lf 3162443) (lf 1695879) (lf 1695879)) (node (lf 11879702699) (lf 117661166649416) (lf 11879702699) (lf 11879702699)) (lf 12175256455500821782594) (lf 8121016361)) (node (node (lf 118208171548823) (lf 3539327) (lf 118208171548823) (lf 118208171548823)) (lf 9076626847213796245654) (lf 1744981) (lf 132507192090799)) (node (node (lf 1302559) (lf 15033491552) (lf 1302559) (lf 1302559)) (lf 35738222026797) (lf 122610379350171) (lf 8523735103)) (node (node (lf 100617059377319) (lf 102265856147496) (lf 100617059377319) (lf 100617059377319)) (lf 12953575613) (lf 140202699612367) (lf 3326229))))) (node (node (node (node (node (lf 548883) (lf 3326231) (lf 548883) (lf 548883)) (node (lf 1035923583082487942) (lf 119858042454056) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 106115557105825) (lf 8265145767599913156766)) (node (node (lf 1187857) (lf 3342673) (lf 1187857) (lf 1187857)) (node (lf 12819226795) (lf 128656283091016) (lf 12819226795) (lf 12819226795)) (lf 129207314800843) (lf 8121000009)) (node (node (lf 118209782210711) (lf 1089553) (lf 118209782210711) (lf 118209782210711)) (lf 31339772813353) (lf 1531274456545656852) (lf 140203773485287)) (node (node (lf 4228112407) (lf 15704342535) (lf 4228112407) (lf 4228112407)) (lf 11658617006051033448476) (lf 999920078253867210) (lf 17114783935))) (node (node (node (lf 73735) (lf 3162407) (lf 73735) (lf 73735)) (node (lf 101716705222793) (lf 125356405981236) (lf 101716705222793) (lf 101716705222793)) (lf 117111747322053) (lf 15101321425)) (node (node (lf 14161191059) (lf 3277149) (lf 14161191059) (lf 14161191059)) (node (lf 106114751766697) (lf 126458199326806) (lf 106114751766697) (lf 106114751766697)) (lf 15906513101) (lf 131407411962027)) (node (node (lf 101715094446217) (lf 14228168788) (lf 101715094446217) (lf 101715094446217)) (lf 66524816023577) (lf 1540282755446259734) (lf 13577312605488510795824)) (node (node (lf 35736342732825) (lf 12482723857) (lf 35736342732825) (lf 35736342732825)) (lf 12685058205) (lf 123709890977997) (lf 2040049))) (node (node (node (lf 237585) (lf 3359031) (lf 237585) (lf 237585)) (node (lf 128654538801323) (lf 131953610063926) (lf 128654538801323) (lf 128654538801323)) (lf 98531217821735768159698950) (lf 129757741858980)) (node (node (lf 99516071190675) (lf 3391851) (lf 99516071190675) (lf 99516071190675)) (node (lf 1387141674337476628) (lf 136354475212896) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 13893198023) (lf 130307900350669)) (node (node (lf 102814874558611) (lf 16644087928) (lf 102814874558611) (lf 102814874558611)) (lf 136901614280857) (lf 119311441764553) (lf 16712130743)) (node (node (lf 2885984291) (lf 15435874321) (lf 2885984291) (lf 2885984291)) (lf 106115691405471) (lf 1826911) (lf 3416479))) (node (node (node (lf 253969) (lf 3457347) (lf 253969) (lf 253969)) (node (lf 8707709976289488486564) (lf 116561118134336) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 119311039013063) (lf 1108012517094375590)) (node (node (lf 30238650343447) (lf 3506553) (lf 30238650343447) (lf 30238650343447)) (node (lf 1396149973103861782) (lf 139654620758136) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 132505178579145) (lf 62129856929839)) (node (node (lf 10805813403) (lf 12885426183) (lf 10805813403) (lf 10805813403)) (lf 105015911276715) (lf 123709622395033) (lf 1040475)) (node (node (lf 1026919682631049348) (lf 116558433779736) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 9371810785588751483038) (lf 123710025195727) (lf 3326221)))) (node (node (node (node (lf 1204359) (lf 3490073) (lf 1204359) (lf 1204359)) (node (lf 26940786663461) (lf 128654135607336) (lf 26940786663461) (lf 26940786663461)) (lf 4765294659) (lf 9371950412022486253726)) (node (node (lf 663569) (lf 3473749) (lf 663569) (lf 663569)) (node (lf 16040583343) (lf 117661971955796) (lf 16040583343) (lf 16040583343)) (lf 5436448843) (lf 8121098281)) (node (node (lf 7896026205551422750854) (lf 11274616837) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 35737953558553) (lf 121510599237829) (lf 140203773485231)) (node (node (lf 12819112095) (lf 16643981319) (lf 12819112095) (lf 12819112095)) (lf 12953559227) (lf 999919527894007962) (lf 140203773386943))) (node (node (node (lf 1122439) (lf 3424553) (lf 1122439) (lf 1122439)) (node (lf 828755251310133384) (lf 136351522422836) (lf 828755251310133384) (lf 828755251310133384)) (lf 954875284611965060) (lf 8302034753247350751392)) (node (node (lf 12013756563) (lf 3408225) (lf 12013756563) (lf 12013756563)) (node (lf 8855234388183685070992) (lf 139652339056726) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 8707854109071898132676) (lf 1071986469458690218)) (node (node (lf 7969714099905612644488) (lf 14630821978) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 101717107974297) (lf 119311441748167) (lf 16175177905)) (node (node (lf 87045020344130017658339344) (lf 13422362641) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 35738356244527) (lf 14832853205) (lf 1974465))) (node (node (node (lf 630829) (lf 3506487) (lf 630829) (lf 630829)) (node (lf 4094042157) (lf 109963645616186) (lf 4094042157) (lf 4094042157)) (lf 127008023109831) (lf 1892455)) (node (node (lf 117110136283283) (lf 3309935) (lf 117110136283283) (lf 117110136283283)) (node (lf 103915996995733) (lf 131956697071716) (lf 103915996995733) (lf 103915996995733)) (lf 16040714439) (lf 16175177957)) (node (node (lf 120407194820755) (lf 1105937) (lf 120407194820755) (lf 120407194820755)) (lf 7084382990303170461848) (lf 136904298930391) (lf 16577781975)) (node (node (lf 29140078338083) (lf 16107044881) (lf 29140078338083) (lf 29140078338083)) (lf 140200686117047) (lf 53332690034719) (lf 3383707))) (node (node (node (lf 647199) (lf 3162439) (lf 647199) (lf 647199)) (node (lf 7449485359) (lf 125357211287616) (lf 7449485359) (lf 7449485359)) (lf 7969930299079227113608) (lf 8121016421)) (node (node (lf 47832447049751) (lf 3416479) (lf 47832447049751) (lf 47832447049751)) (lf 101717107957911) (lf 8855446076609906933904) (lf 61030076833871)) (node (node (lf 10805813397) (lf 14227767303) (lf 10805813397) (lf 10805813397)) (lf 855787295844221098) (lf 8265118743802991411352) (lf 745531)) (node (node (lf 30239724216359) (lf 126454038577176) (lf 30239724216359) (lf 30239724216359)) (lf 35738356260897) (lf 140202833862871) (lf 3260687)))) (node (node (node (node (lf 172037) (lf 3277083) (lf 172037) (lf 172037)) (node (lf 2751766537) (lf 100067638165556) (lf 2751766537) (lf 2751766537)) (lf 1613893) (lf 53332555735073)) (node (node (lf 1712273) (lf 3408215) (lf 1712273) (lf 1712273)) (node (lf 35737416605737) (lf 126458065109076) (lf 35737416605737) (lf 35737416605737)) (lf 6241755205) (lf 13282196226605524254760)) (node (node (lf 10330428896601853558792) (lf 12214255621) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 35737953542185) (lf 990910679573217476) (lf 9372026984762365821102)) (node (node (lf 14966579355) (lf 10200743953) (lf 14966579355) (lf 14966579355)) (lf 12685107373) (lf 53332555816989) (lf 2089185))) (node (node (node (lf 1122313) (lf 3211569) (lf 1122313) (lf 1122313)) (node (lf 58826892337187) (lf 109963377180726) (lf 58826892337187) (lf 58826892337187)) (lf 1630279) (lf 128658297356515)) (node (node (lf 46732801122323) (lf 3514795) (lf 46732801122323) (lf 46732801122323)) (node (lf 12148170899) (lf 128657491050586) (lf 12148170899) (lf 12148170899)) (lf 5302214727) (lf 1941613)) (node (node (lf 7969822190145161560200) (lf 15301910628) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 101717107875993) (lf 122609976533143) (lf 2023603)) (node (node (lf 123705863938201) (lf 14362001425) (lf 123705863938201) (lf 123705863938201)) (lf 35738356211743) (lf 123709890928845) (lf 1144050660901912768))) (node (node (node (lf 1679505) (lf 3350935) (lf 1679505) (lf 1679505)) (node (lf 12684992683) (lf 123157785346106) (lf 12684992683) (lf 12684992683)) (lf 1646665) (lf 131407143526599)) (node (node (lf 117110136348821) (lf 3506545) (lf 117110136348821) (lf 117110136348821)) (node (lf 846777897163571364) (lf 131956831289446) (lf 846777897163571364) (lf 846777897163571364)) (lf 53331750412361) (lf 16175177901)) (node (node (lf 981871590655615122) (lf 11274616839) (lf 981871590655615122) (lf 981871590655615122)) (lf 9150449853405299277976) (lf 136903762043033) (lf 2039929)) (node (node (lf 55528894341157) (lf 17046683665) (lf 55528894341157) (lf 55528894341157)) (lf 140200551866551) (lf 69825498701903) (lf 3260681))) (node (node (node (lf 1695889) (lf 3342663) (lf 1695889) (lf 1695889)) (node (lf 7449468967) (lf 136352327729216) (lf 7449468967) (lf 7449468967)) (lf 972891882211803272) (lf 7584145481)) (node (node (lf 100615582834835) (lf 3441023) (lf 100615582834835) (lf 100615582834835)) (lf 7010591510958326464662) (lf 14698602707) (lf 132507192090855)) (node (node (lf 14832345237) (lf 14630469639) (lf 14832345237) (lf 14832345237)) (lf 855786745484361882) (lf 1794139) (lf 15839494332)) (node (node (lf 56628540203047) (lf 139648178307096) (lf 56628540203047) (lf 56628540203047)) (lf 11806208975238779568160) (lf 122610245099727) (lf 3178773)))) (node (node (node (node (lf 1220741) (lf 3359011) (lf 1220741) (lf 1220741)) (node (lf 97318121824393) (lf 116560312827956) (lf 97318121824393) (lf 97318121824393)) (lf 46734412161093) (lf 1585320401323032608)) (node (node (lf 1234000593027235859) (lf 3539287) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 97318524526761) (lf 139652204838996) (lf 97318524526761) (lf 97318524526761)) (lf 14832738507) (lf 131407546245323)) (node (node (lf 101715094462601) (lf 12885426181) (lf 101715094462601) (lf 101715094462601)) (lf 66524279119913) (lf 990910679573102740) (lf 7584211025)) (node (node (lf 8191210140627843104918) (lf 12080021521) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 12953559221) (lf 53332555767837) (lf 17114800321))) (node (node (node (lf 110512261243017) (lf 3391797) (lf 110512261243017) (lf 110512261243017)) (node (lf 129204361732267) (lf 123157516910646) (lf 129204361732267) (lf 129204361732267)) (lf 47834057990211) (lf 130307497681093)) (node (node (lf 46732801187861) (lf 3424615) (lf 46732801187861) (lf 46732801187861)) (node (lf 837769598330101906) (lf 125359358771296) (lf 837769598330101906) (lf 837769598330101906)) (lf 14027448523) (lf 16175177963)) (node (node (lf 10404369013426501156891) (lf 15704563818) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 106115288703129) (lf 9076770979996205891734) (lf 135255098540210)) (node (node (lf 8265006124671624773776) (lf 15033171985) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 69823216705591) (lf 15101304989) (lf 3219847))) (node (node (node (lf 1417373) (lf 3506497) (lf 1417373) (lf 1417373)) (node (lf 15906250925) (lf 131953878499386) (lf 15906250925) (lf 15906250925)) (lf 12101424440460528091144) (lf 131407143297191)) (node (node (lf 7822230220957885309060) (lf 3408249) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 846777897163456660) (lf 136355146301546) (lf 846777897163456660) (lf 846777897163456660)) (lf 62128917192777) (lf 1957999)) (node (node (lf 6241394717) (lf 12214255623) (lf 6241394717) (lf 6241394717)) (lf 105016045559963) (lf 136903762026697) (lf 136905775325369)) (node (node (lf 125906229469349) (lf 100065759117336) (lf 125906229469349) (lf 125906229469349)) (lf 140200551833759) (lf 52232909938719) (lf 3195149))) (node (node (node (lf 1433759) (lf 3195211) (lf 1433759) (lf 1433759)) (node (lf 11879702695) (lf 119860189937736) (lf 11879702695) (lf 11879702695)) (lf 12175328513094859710530) (lf 6912811049)) (node (node (lf 118209782161559) (lf 1105925) (lf 118209782161559) (lf 118209782161559)) (lf 9076653869361651826838) (lf 51132995510293) (lf 140203907735783)) (node (node (lf 2214846491) (lf 15301640199) (lf 2214846491) (lf 2214846491)) (lf 33539064504349) (lf 121510733439179) (lf 8523604031)) (node (node (lf 127005338443943) (lf 105564391079976) (lf 127005338443943) (lf 127005338443943)) (lf 12953575609) (lf 140202699612319) (lf 3162391))))) (node (node (node (node (node (lf 548899) (lf 3375385) (lf 548899) (lf 548899)) (node (lf 1035927981128999046) (lf 123156577386536) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 12953559217) (lf 9371954918371161194654)) (node (node (lf 139273) (lf 3375445) (lf 139273) (lf 139273)) (node (lf 16040452267) (lf 131954818023496) (lf 16040452267) (lf 16040452267)) (lf 119860593524939) (lf 8120999977)) (node (node (lf 6715326495144419672198) (lf 1187973) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 31339772813337) (lf 1531274456545656852) (lf 131407411994831)) (node (node (lf 6375858207) (lf 15704580202) (lf 6375858207) (lf 6375858207)) (lf 106115557187765) (lf 999920078253867162) (lf 17114718431))) (node (node (node (lf 188423) (lf 3211559) (lf 188423) (lf 188423)) (node (lf 6789194545579406164104) (lf 126455917625396) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 125907840344261) (lf 15101305049)) (node (node (lf 10403111059) (lf 3342685) (lf 10403111059) (lf 10403111059)) (node (lf 132503030833321) (lf 128657222615126) (lf 132503030833321) (lf 132503030833321)) (lf 14832738501) (lf 131407411765419)) (node (node (lf 119307280490633) (lf 14362001413) (lf 119307280490633) (lf 119307280490633)) (lf 66524279021593) (lf 188022797295638) (lf 16175194349)) (node (node (lf 53328528777241) (lf 12483436602) (lf 53328528777241) (lf 53328528777241)) (lf 7084401006900703232156) (lf 15101305051) (lf 2040033))) (node (node (node (lf 368657) (lf 3408183) (lf 368657) (lf 368657)) (node (lf 1417261) (lf 136351656640566) (lf 1417261) (lf 1417261)) (lf 118211393167559) (lf 125909249589412)) (node (node (lf 117108257235091) (lf 3441003) (lf 117108257235091) (lf 117108257235091)) (node (lf 1387139475112755220) (lf 139653010145376) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 14966972619) (lf 130307900350637)) (node (node (lf 120407060603027) (lf 17046683653) (lf 120407060603027) (lf 120407060603027)) (lf 106115288604825) (lf 136903762043093) (lf 17114783975)) (node (node (lf 1306066984232058915) (lf 15436226662) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 140200686117051) (lf 53332690034775) (lf 3449251))) (node (node (node (lf 385041) (lf 3178821) (lf 385041) (lf 385041)) (node (lf 1433647) (lf 117660629778496) (lf 1433647) (lf 1433647)) (lf 114912455614601) (lf 1108016365720617126)) (node (node (lf 47830836387863) (lf 3539321) (lf 47830836387863) (lf 47830836387863)) (lf 1396146674501730326) (lf 132506252353737) (lf 69826572574823)) (node (node (lf 10537361557) (lf 12886007872) (lf 10537361557) (lf 10537361557)) (lf 105015911276699) (lf 136904298930329) (lf 1040443)) (node (node (lf 1368103) (lf 119856968712216) (lf 1368103) (lf 1368103)) (lf 9371810785588483047582) (lf 140202833862875) (lf 3162383)))) (node (node (node (node (lf 9798992004) (lf 3522841) (lf 9798992004) (lf 9798992004)) (node (lf 26940786663433) (lf 131952670539816) (lf 26940786663433) (lf 26940786663433)) (lf 5033730115) (lf 1843297)) (node (node (lf 1187977) (lf 3490133) (lf 1187977) (lf 1187977)) (node (lf 8781505959783715651750) (lf 119860995244116) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 5167996997) (lf 7583899689)) (node (node (lf 1253401) (lf 11275378728) (lf 1253401) (lf 1253401)) (lf 66524816023607) (lf 121510599237781) (lf 140203773452495)) (node (node (lf 14966595743) (lf 16644104312) (lf 14966595743) (lf 14966595743)) (lf 103916399665325) (lf 1810525) (lf 1148553160883421374))) (node (node (node (lf 1237127) (lf 3195179) (lf 1237127) (lf 1237127)) (node (lf 828759099802173576) (lf 139650057355316) (lf 828759099802173576) (lf 828759099802173576)) (lf 1026932878649892996) (lf 15504023779)) (node (node (lf 14161240211) (lf 3440993) (lf 14161240211) (lf 14161240211)) (node (lf 8855301943827497320592) (lf 123159932829786) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 1695823) (lf 1071986469458493610)) (node (node (lf 7969822190145161576596) (lf 15033171973) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 136901614297269) (lf 122610110881991) (lf 1085498367919390896)) (node (node (lf 87046200935750735069642768) (lf 13422960712) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 35738356244511) (lf 121510733455517) (lf 1843393))) (node (node (node (lf 9887797121271134814212) (lf 3522871) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 4094009381) (lf 116560715481146) (lf 4094009381) (lf 4094009381)) (lf 963883583378350214) (lf 6912794663)) (node (node (lf 99516339658901) (lf 3342703) (lf 99516339658901) (lf 99516339658901)) (node (lf 103916265447589) (lf 136354743648356) (lf 103916265447589) (lf 103916265447589)) (lf 16040845519) (lf 132507057823949)) (node (node (lf 120409073901723) (lf 1187975) (lf 120409073901723) (lf 120409073901723)) (lf 9150449853405433594024) (lf 123709622509721) (lf 16577781943)) (node (node (lf 55528894275619) (lf 16107315312) (lf 55528894275619) (lf 55528894275619)) (lf 140200686117023) (lf 53332690001999) (lf 3178761))) (node (node (node (lf 9961593105864873607174) (lf 3211591) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 3154468903) (lf 126456722931776) (lf 3154468903) (lf 3154468903)) (lf 936859236700815496) (lf 6913040457)) (node (node (lf 84022336846697872777953286) (lf 3359103) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 105015777091735) (lf 14430150867) (lf 69826438291535)) (node (node (lf 12684894365) (lf 14228185172) (lf 12684894365) (lf 12684894365)) (lf 855787295844221082) (lf 9150593986187843240088) (lf 1941725)) (node (node (lf 56628540153895) (lf 128653061865496) (lf 56628540153895) (lf 56628540153895)) (lf 35738356162593) (lf 123710025162911) (lf 3293455)))) (node (node (node (node (lf 303109) (lf 3178785) (lf 303109) (lf 303109)) (node (lf 89462576903014139050622984) (lf 102266661453876) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 55530236715075) (lf 1585320401457348688)) (node (node (lf 1204243) (lf 3424599) (lf 1204243) (lf 1204243)) (node (lf 62126769446957) (lf 128657088397396) (lf 62126769446957) (lf 62126769446957)) (lf 100344827939109294114947140) (lf 1925227)) (node (node (lf 10330428900450345598984) (lf 12214902838) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 35737953542169) (lf 990910679573217428) (lf 9372026984762097385646)) (node (node (lf 12819095703) (lf 10201735192) (lf 12819095703) (lf 12819095703)) (lf 12685107357) (lf 51133398294605) (lf 2089153))) (node (node (node (lf 40134926082057) (lf 3244337) (lf 40134926082057) (lf 40134926082057)) (node (lf 58827026554915) (lf 116560447045686) (lf 58827026554915) (lf 58827026554915)) (lf 47833655337027) (lf 1876069)) (node (node (lf 29139004497941) (lf 3539297) (lf 29139004497941) (lf 29139004497941)) (node (lf 12550856883) (lf 131956025983066) (lf 12550856883) (lf 12550856883)) (lf 6375989319) (lf 62129722712165)) (node (node (lf 1269787) (lf 15435874309) (lf 1269787) (lf 1269787)) (lf 136901614297257) (lf 9076798002144061571270) (lf 1859795)) (node (node (lf 123708011454617) (lf 14362484822) (lf 123708011454617) (lf 123708011454617)) (lf 69823350956087) (lf 15101305045) (lf 3162371))) (node (node (node (lf 1286277) (lf 3375425) (lf 1286277) (lf 1286277)) (node (lf 15906218155) (lf 125356808634426) (lf 15906218155) (lf 15906218155)) (lf 44535120453701) (lf 131407143526567)) (node (node (lf 6641530511650192507012) (lf 3539313) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 846777897163571348) (lf 136354877866086) (lf 846777897163571348) (lf 846777897163571348)) (lf 62128917192783) (lf 15906676941)) (node (node (lf 981886983952629915) (lf 11275395112) (lf 981886983952629915) (lf 981886983952629915)) (lf 1531963) (lf 123709622493385) (lf 25233924152)) (node (node (lf 88255274378863047984037892) (lf 17046839422) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 140200551866543) (lf 69825498701855) (lf 3293449))) (node (node (node (lf 1302663) (lf 3375433) (lf 1302663) (lf 1302663)) (node (lf 7449600047) (lf 139650862661696) (lf 7449600047) (lf 7449600047)) (lf 1663051) (lf 7584145449)) (node (node (lf 118207768879251) (lf 3473791) (lf 118207768879251) (lf 118207768879251)) (lf 9076653869361651925158) (lf 14430134419) (lf 140203907735787)) (node (node (lf 14832607389) (lf 14630838362) (lf 14832607389) (lf 14832607389)) (lf 1548349) (lf 12765570287955624935450) (lf 2089087)) (node (node (lf 88858040197222780681601030) (lf 98967321215016) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 11806208975238511067168) (lf 140202699612375) (lf 3195157)))) (node (node (node (node (lf 1351813) (lf 3391779) (lf 1351813) (lf 1351813)) (node (lf 101716168335497) (lf 117659824472116) (lf 101716168335497) (lf 101716168335497)) (lf 55531042054213) (lf 123710025212121)) (node (node (lf 10134659219) (lf 3359067) (lf 10134659219) (lf 10134659219)) (node (lf 106114751783085) (lf 119861129461846) (lf 106114751783085) (lf 106114751783085)) (lf 15906480331) (lf 131407546245291)) (node (node (lf 119307280507017) (lf 12885991488) (lf 119307280507017) (lf 119307280507017)) (lf 66524279119897) (lf 1761367) (lf 62129856716849)) (node (node (lf 1318945) (lf 12080783412) (lf 1318945) (lf 1318945)) (lf 12953559213) (lf 12839366271999406604316) (lf 17114734817))) (node (node (node (lf 6198790635083801870468) (lf 3424565) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 129205167038635) (lf 125356540198966) (lf 129205167038635) (lf 129205167038635)) (lf 56630687883331) (lf 125909316706469)) (node (node (lf 83417800140907063963435012) (lf 3457383) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1482805) (lf 126458870415456) (lf 1482805) (lf 1482805)) (lf 14027448519) (lf 132507057873101)) (node (node (lf 87421711769747) (lf 16107044869) (lf 87421711769747) (lf 87421711769747)) (lf 136902151184565) (lf 9076798002144061472918) (lf 17114800375)) (node (node (lf 8265006124671624741008) (lf 15033573472) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 69823216672815) (lf 14832804045) (lf 3227907))) (node (node (node (lf 1679517) (lf 3522881) (lf 1679517) (lf 1679517)) (node (lf 12684992677) (lf 136351925076026) (lf 12684992677) (lf 12684992677)) (lf 114912455614661) (lf 1108016365720846534)) (node (node (lf 1237015) (lf 3424633) (lf 1237015) (lf 1237015)) (node (lf 1499191) (lf 139653681234026) (lf 1499191) (lf 1499191)) (lf 101553901283135817486237712) (lf 62129856929895)) (node (node (lf 4093878293) (lf 12214919222) (lf 4093878293) (lf 4093878293)) (lf 103916399648939) (lf 119311307448473) (lf 16711884985)) (node (node (lf 125906229502117) (lf 102264782405656) (lf 125906229502117) (lf 125906229502117)) (lf 7084410014100092207262) (lf 69825364418639) (lf 3244301))) (node (node (node (lf 1695903) (lf 3440973) (lf 1695903) (lf 1695903)) (node (lf 12819243183) (lf 123158724870216) (lf 12819243183) (lf 12819243183)) (lf 120410416455883) (lf 8121098341)) (node (node (lf 100615985488019) (lf 1089543) (lf 100615985488019) (lf 100615985488019)) (lf 9076653868811560468630) (lf 186923151433796) (lf 132507192058063)) (node (node (lf 2214846487) (lf 15301927012) (lf 2214846487) (lf 2214846487)) (lf 35738221977645) (lf 121510733439131) (lf 1720444884026638398)) (node (node (lf 127005875314855) (lf 109962437656616) (lf 127005875314855) (lf 127005875314855)) (lf 12953575601) (lf 140202699579599) (lf 3211543))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3408153) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1035927981531652230) (lf 125355600674856) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 12953559201) (lf 9371954918371161129118)) (node (node (lf 270353) (lf 3391829) (lf 270353) (lf 270353)) (node (lf 12819226791) (lf 136352864600136) (lf 12819226791) (lf 12819226791)) (lf 128656686547147) (lf 6778593321)) (node (node (lf 7895918115861830975622) (lf 10200743941) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 66524279136309) (lf 119311307530437) (lf 131407411994799)) (node (node (lf 10805829787) (lf 16107044871) (lf 10805829787) (lf 10805829787)) (lf 106115557187757) (lf 999920078253801626) (lf 17114718399))) (node (node (node (lf 319495) (lf 3227943) (lf 319495) (lf 319495)) (node (lf 828759099802173604) (lf 128654940913716) (lf 828759099802173604) (lf 828759099802173604)) (lf 125908377215173) (lf 15101272273)) (node (node (lf 12013723795) (lf 3318163) (lf 12013723795) (lf 12013723795)) (node (lf 132504104607913) (lf 131955757547606) (lf 132504104607913) (lf 132504104607913)) (lf 15906480325) (lf 129207851638955)) (node (node (lf 119309428007061) (lf 14362386518) (lf 119309428007061) (lf 119309428007061)) (lf 106115288719541) (lf 188022327394326) (lf 16175194289)) (node (node (lf 53330676293661) (lf 12885426193) (lf 53330676293661) (lf 53330676293661)) (lf 1564735) (lf 123709890977949) (lf 2040001))) (node (node (node (lf 630801) (lf 3424567) (lf 630801) (lf 630801)) (node (lf 3288703019) (lf 139650191573046) (lf 3288703019) (lf 3288703019)) (lf 127007486189767) (lf 1062975421309026468)) (node (node (lf 99516339626131) (lf 3211631) (lf 99516339626131) (lf 99516339626131)) (node (lf 11363464596172608667668) (lf 126459138850916) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 16040714443) (lf 15906726093)) (node (node (lf 120409073885339) (lf 17046741118) (lf 120409073885339) (lf 120409073885339)) (lf 136902151184553) (lf 119311441764505) (lf 17114783959)) (node (node (lf 1351717) (lf 15704342545) (lf 1351717) (lf 1351717)) (lf 106115691372719) (lf 53332690034767) (lf 3514795))) (node (node (node (lf 647185) (lf 3293509) (lf 647185) (lf 647185)) (node (lf 3288719399) (lf 119859653066816) (lf 3288719399) (lf 3288719399)) (lf 119310502125705) (lf 9076870067985174806694)) (node (node (lf 47832447000599) (lf 3187075) (lf 47832447000599) (lf 47832447000599)) (lf 11437260579666835849238) (lf 8265082710607389065360) (lf 69826572574799)) (node (node (lf 12684861595) (lf 13422362631) (lf 12684861595) (lf 12684861595)) (lf 105015911211163) (lf 136903761928345) (lf 876635)) (node (node (lf 30239321546787) (lf 123155503644696) (lf 30239321546787) (lf 30239321546787)) (lf 9371806279240076607646) (lf 123710025195679) (lf 3211535)))) (node (node (node (node (lf 1089541) (lf 3162395) (lf 1089541) (lf 1089541)) (node (lf 3288670247) (lf 136350717116456) (lf 3288670247) (lf 3288670247)) (lf 5033746499) (lf 53332690051105)) (node (node (lf 1319057) (lf 3539285) (lf 1319057) (lf 1319057)) (node (lf 1450033) (lf 123159530176596) (lf 1450033) (lf 1450033)) (lf 5436448837) (lf 8120770601)) (node (node (lf 18143619768341) (lf 12080021509) (lf 18143619768341) (lf 18143619768341)) (lf 66524279136297) (lf 119311307415701) (lf 140203773452463)) (node (node (lf 10671579287) (lf 17046683655) (lf 10671579287) (lf 10671579287)) (lf 103916399665309) (lf 53332555817045) (lf 2089209))) (node (node (node (lf 1368199) (lf 3457327) (lf 1368199) (lf 1368199)) (node (lf 828759099802157192) (lf 102266795671606) (lf 828759099802157192) (lf 828759099802157192)) (lf 1026937276696404100) (lf 15772459235)) (node (node (lf 7748434236364146507923) (lf 3473761) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282405043) (lf 125358956118106) (lf 12282405043) (lf 12282405043)) (lf 5436465223) (lf 1062978719843958954)) (node (node (lf 7969822186296669536392) (lf 15033475168) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 106115288719529) (lf 122610110881943) (lf 2023651)) (node (node (lf 106113677910169) (lf 14227767313) (lf 106113677910169) (lf 106113677910169)) (lf 69823350956091) (lf 14832853197) (lf 16712081633))) (node (node (node (lf 1286289) (lf 3391803) (lf 1286289) (lf 1286289)) (node (lf 11879686315) (lf 117660227125306) (lf 11879686315) (lf 11879686315)) (lf 1035941177416278150) (lf 61029808136231)) (node (node (lf 117108525703317) (lf 3457393) (lf 117108525703317) (lf 117108525703317)) (node (lf 103916265447573) (lf 139653278580836) (lf 103916265447573) (lf 103916265447573)) (lf 8781650092566125297862) (lf 132507057823917)) (node (node (lf 120409073868947) (lf 10200743943) (lf 120409073868947) (lf 120409073868947)) (lf 9150449853405433594008) (lf 136903762043081) (lf 16577650871)) (node (node (lf 29140078370853) (lf 16643981329) (lf 29140078370853) (lf 29140078370853)) (lf 105015911309487) (lf 69825498701911) (lf 3211529))) (node (node (node (lf 1302673) (lf 3227975) (lf 1302673) (lf 1302673)) (node (lf 7449468971) (lf 128655746220096) (lf 7449468971) (lf 7449468971)) (lf 972888033719779464) (lf 6913040425)) (node (node (lf 84023517438318590189256710) (lf 3383707) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 105015642841239) (lf 14698586323) (lf 69826438291503)) (node (node (lf 14832378013) (lf 14362001415) (lf 14832378013) (lf 14832378013)) (lf 855787295844155546) (lf 9150593986187843141784) (lf 1941693)) (node (node (lf 30239724199971) (lf 131951596797976) (lf 30239724199971) (lf 30239724199971)) (lf 35738221944865) (lf 140202833862863) (lf 3326223)))) (node (node (node (node (lf 565253) (lf 3277089) (lf 565253) (lf 565253)) (node (lf 101716168335525) (lf 105565196386356) (lf 101716168335525) (lf 101716168335525)) (lf 46734412128323) (lf 1585320401457348640)) (node (node (lf 1543675923) (lf 3473751) (lf 1543675923) (lf 1543675923)) (node (lf 62126769446953) (lf 131955623329876) (lf 62126769446953) (lf 62126769446953)) (lf 14027432139) (lf 7315742763)) (node (node (lf 10330428900450345582600) (lf 12482723845) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 66524816023605) (lf 972894631594852500) (lf 9372022478413690945710)) (node (node (lf 14966579351) (lf 11274616849) (lf 14966579351) (lf 14966579351)) (lf 106115557138605) (lf 51133398294557) (lf 17114800369))) (node (node (node (lf 79790579942186610048679940) (lf 3309873) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 10994736881380318609451) (lf 117659958689846) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 47834058006599) (lf 6778560549)) (node (node (lf 46731190542357) (lf 3391845) (lf 46731190542357) (lf 46731190542357)) (node (lf 12282388627) (lf 136354072559706) (lf 12282388627) (lf 12282388627)) (lf 7449731143) (lf 62129722712141)) (node (node (lf 10404224882845128286226) (lf 15436128358) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 136901614297241) (lf 8191327264458147414166) (lf 1859763)) (node (node (lf 7084274890716363292816) (lf 14630469649) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 69823350956079) (lf 123709890928797) (lf 3187075))) (node (node (node (lf 1417349) (lf 3408193) (lf 1417349) (lf 1417349)) (node (lf 11879686309) (lf 126456320278586) (lf 11879686309) (lf 11879686309)) (lf 4899528713) (lf 127008828350631)) (node (node (lf 7822122132367603810436) (lf 3252619) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 828761849185206420) (lf 139653412798566) (lf 828761849185206420) (lf 828761849185206420)) (lf 53331750395977) (lf 15906676909)) (node (node (lf 1286173) (lf 12080021511) (lf 1286173) (lf 1286173)) (lf 11584834534455803985946) (lf 136904298930389) (lf 16712130777)) (node (node (lf 99517413531813) (lf 92369177608216) (lf 99517413531813) (lf 99517413531813)) (lf 140200551866527) (lf 52232909938767) (lf 3326217))) (node (node (node (lf 1433735) (lf 3457353) (lf 1433735) (lf 1433735)) (node (lf 91277957943850287122169894) (lf 116561655005256) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 58829040083011) (lf 8121016393)) (node (node (lf 100615985504407) (lf 3506559) (lf 100615985504407) (lf 100615985504407)) (lf 9076653869361651925142) (lf 14698569875) (lf 132507192090831)) (node (node (lf 8117414157133615939732) (lf 15033171975) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35738222026805) (lf 122610379350219) (lf 8523735135)) (node (node (lf 88859811084653856798556166) (lf 100066832859176) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 11806208974138999439392) (lf 122610245099679) (lf 3277077)))) (node (node (node (node (lf 1613957) (lf 3227941) (lf 1613957) (lf 1613957)) (node (lf 101716705222821) (lf 119858847760436) (lf 101716705222821) (lf 101716705222821)) (lf 55531042086981) (lf 15101321437)) (node (node (lf 10403094675) (lf 3391835) (lf 10403094675) (lf 10403094675)) (node (lf 106114751783081) (lf 123159664394326) (lf 106114751783081) (lf 106114751783081)) (lf 14027432133) (lf 130307900334251)) (node (node (lf 119309428007063) (lf 13422862408) (lf 119309428007063) (lf 119309428007063)) (lf 35737953443865) (lf 52232641372183) (lf 62129722499121)) (node (node (lf 53328528793625) (lf 12214255633) (lf 53328528793625) (lf 53328528793625)) (lf 12953559197) (lf 12839352759550854397980) (lf 17114734785))) (node (node (node (lf 7379382255801213173892) (lf 3506485) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 129205167055019) (lf 126456051843126) (lf 129205167055019) (lf 129205167055019)) (lf 56630687948871) (lf 130307497435301)) (node (node (lf 83418980732527781374738436) (lf 3211625) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 33538661720085) (lf 128657893703776) (lf 33538661720085) (lf 33538661720085)) (lf 14966989007) (lf 132507057873069)) (node (node (lf 102815008792731) (lf 16107217008) (lf 102815008792731) (lf 102815008792731)) (lf 101716973658265) (lf 9076798001593970114710) (lf 16712130791)) (node (node (lf 8265006124671490523280) (lf 15301640209) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 106115691405495) (lf 14832803997) (lf 3326211))) (node (node (node (lf 1679533) (lf 3547567) (lf 1679533) (lf 1679533)) (node (lf 15906218149) (lf 139650460008506) (lf 15906218149) (lf 15906218149)) (lf 119310502125765) (lf 1108016365720846502)) (node (node (lf 30238247673875) (lf 3449251) (lf 30238247673875) (lf 30238247673875)) (node (lf 34638307581975) (lf 136355548954736) (lf 34638307581975) (lf 34638307581975)) (lf 123709085573321) (lf 69826572574827)) (node (node (lf 6241361941) (lf 12482723847) (lf 6241361941) (lf 6241361941)) (lf 103916399648923) (lf 136903762026649) (lf 136905708208312)) (node (node (lf 810742502202318980) (lf 105563317338136) (lf 810742502202318980) (lf 810742502202318980)) (lf 9371810785588751548590) (lf 69825364418591) (lf 3260685))) (node (node (node (lf 1695919) (lf 3178833) (lf 1695919) (lf 1695919)) (node (lf 16040468655) (lf 125357748158536) (lf 16040468655) (lf 16040468655)) (lf 129206509478091) (lf 7584129097)) (node (node (lf 118208171532435) (lf 1106053) (lf 118208171532435) (lf 118208171532435)) (lf 1515577) (lf 186923151433748) (lf 132507192058031)) (node (node (lf 4228128799) (lf 15435874311) (lf 4228128799) (lf 4228128799)) (lf 35738221977629) (lf 121510733373595) (lf 17114783983)) (node (node (lf 127005875364007) (lf 116559507521576) (lf 127005875364007) (lf 127005875364007)) (lf 12953575585) (lf 140202699579551) (lf 3227927))))))
set_option maxRecDepth 524288 in
private def p2158521 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd7e39c835f0b092c963dd8584960708e41b747e78fce0ae45954afd882613f23f3c135157e1d9c55685af137a24bc2d8806107261d8456287e706da15f43c7879115862b045928ac115861d145a547e795fa04d455f8767155a16bc4de892f0b6201841c98761158a25e41ea8b4516060dc42be87830ec21f9c5624b2791d6236a586c0eb01d22c5a45ec8d111792c0e1b387bb0b152bf609a8abf0ece2ab42d789bd125e16c403083930ec22b142bd857f168e1f9e39d878f0f222b0c5818ac086c702c427f4135937a25e44978135047a08fc1b187e7158a2c9c04083d7161a1ccc57e849b00c20e5409f836c95fb1f9c5628b0d0e9228ec09a83630e7a2b0c3a28b4915761a9c350823d137a24bc3b9837507160e541c8879100c228845748afd0932236c32387c3038e20ec1604b0d8fce2b144de8979026a08fc593808107ae0d8c5a48abb0d4a1a9c350878d168a065c3ca878f0f2229a45618ac1160e236c3e1883b161a1dcc1ba835d07221214510849916a20b040e38646961b1f9c562813506c62d4c5868a8f16922aec35386a10b1a2d6a593cb53151e1f9c562813506c62d2455d86a70d4208f44de892f08fe01841ca87730b1a2c9c5adc4fd16af104c3204b558e8e0f5c2ff878c96a70d8c09a823d137a24bc5a9849b0b7e01825a9c7e7158a04d41b186a70d4208fc11e89bd12f224bc3b9835d06c20d641c58395001a0184278847f09321cec04085190f02027406281bf03351f9e1b18135047e08f44de8979125e1d8c3f38aad090612043dd800d010201840a782b90b622d0a5a7c0b105892d263c7879116ae2b02593c13506c608f44de892f093601842d88aad0ec62b14586c8870f86236c5868b26968f1ccc3c1836c96870db40cc8584967f053c2c24b3981ce0b8a594c41d09f91a7e0f682e08d3b149427f8369969e22421b1c92f12f20d8c3dd873506d21aa435d8ac10d822aec5a38b5686d324bc4bc83630f761a721b1c979125e0d8c1b48ac50ec610545564369826a0d8c1b48b430d3e1dcc5ac86c10d762cfa34fc13506c60da434f86a30efe1cea34fc9bd125e05a458f8b3886c704d45a18b290b162ab43b18ac506c61db434f8b290b162ab43b18ac516731aa4318879116a51a7e594858b0d3b2ab43b18b5515890d8e1b1836d0e661dcc34e878c86c70d8c3c187730d3e1cea594c135047a2ce45568b430ec62b145a487850d521aec56086c116522aea5abc67d15852d2639b878906d92ce64de8979125e162459c85b100c12d162fd85f901012d0e5a28ac5026a0d744de892f16862d5c3c88ac116922d663a286310e752d5e39a86a916ab1bd43818b5395822d265a48abc96a30bfc18082f714752d3e3e5888496931e3c3388ac29667001c0e98b32968b04d41b0823d137a25e44978763155a0e5459dc061167316bc2c487bb89ee003209ac9bd125e04d43dd87350e6e0dc459d8b39158a1d8c55683950726162459ec5af00c12ce659d81350f761cdc1b88373137a25e449783d716722d0c3564b3b826a1eec39b837106e626f44bc892f0fce2b141eb83d5010211fc59e47bb826a25e44978b3b12f226f43dd8ac5168a2ce4355892f16852d163dd8ac5026a25e449783d710c20dca5a1c395163d2cf61ca839300c11eee09a89bd12f224bc3b18aad0f761f9c59dc37110c30ae400647e7872a2cf23ddc6af163e0e542d883710e72162209ac979125e04d420ac14f001904d609a8167137a24bc58f8b42826b04d44de8979125e26ec4bb892d165602540a780a5057202b40a1809f02922ab41b58763074e2d1456283d307aa0f1458f8a3b010229a459d86ab095a11fc26184c508ea1cbc31786310a7e1dcc55d8abd153e16342e087910f1e2b04561830d160e23643e5884310c2227417082e30aea07c40f980eb01ce147c03689e70fce1eec3dc8007082210542098b4914f92d365608b4b8ce22af25a4c55d0a2d2d1e55687630f1e2b125a2c191137a25e4497828b01021c242638ac516761d8c5568147163d2d0e59d89bd12f224bc0b3839300c211fc5a1814900192d0e5568763158a26f44bc80810e161aac317863116831e4459fc78f15cd2cf64de892f0ec62ab41c9848100c12cee4de8979125e1ab4006814f02922ab43b18ac516731c2c3848080966f1f9c3edc04d0f761f6a3dac7b5000d2cd60038b33809a1ed447387d896630b8446c8b2f91de210a596c14f165725e4497800c965319f4593c78f15852c96581873a964710cc2904b218cfa2aea58fc6c90d8e018258ec4830bf2160a58dc7370e662c2258cc4490a692c5e0f881f3162b001c03687b911d21f9a589c7e700d92c4605880ae961f1d54338830d14e12c363ca87930f222b045838a68961713d40064b0983fa198a583c75505fe0c341908323062e28ec50289e7144219c433e8689157a2aec53e81fd03b600ec1154b0581a2145a581c6710cfa2af43168aba95fb2bf45368b018ce229c257ecafd14862bfe186875495fb1d541868afb8ce228fa57cc1db0c892bde512867114512bb65768aea95df0c5c5184aed95da2bbc0ed8af594622bce19089f695e32a4c3388a9695df2bb4187830d03b627ea576c2ff05a62bae5748a31062e284a574c307061a285a573cae5159a2b543348ade95cb2b94563867115952b96335867d15a5) (q (ReplayFast.packedGroup 6 0x30fe3c889cc987b163c27e47d98fb2013261dc76113a930e611681fd134130de17f8754986b159c4ca8c33817213fa618c31d0ea91ede1d3836a8f6b1edc3da4c2f88721482615cc2b11c530b633e89cc98572e0c27f4c2981720b0a613c46d13592ebe2798bae90f3239c43c4c25893210c2611c4ef0b0930860538104983f0cbc60ec1fd04592e261cf8b889837128c24f864098331294215454b983229f42a58a789833153c2b08a9e982f12942184c0f981e305c4fe868114fd305e346867f140d303e6078aca982b007400f891f0cf61a1c609c93712660c663168644806b0c6401a811698232aac2a28a9a981f2a143438a0c981b13cc2c585830a7e02942d8815088c714e4231853e967b16c459e4c0b87360b52604c4470cb92e9e2a38ba6980f0c5c3aa487791a221da5f9c5c50c2d2f060f282e0977f195c39d426b84d60fd25decb7b11b52ed62d78772974718c432e4b9196f614125c3c7cb11221482585c5530ebd24b6359872292372d8429048b791be225241dc5cf10170da429047c791de22421e5c0dd1202003c0868b0b128220ec073891307960bfc18e8323121e246c1578bf3128a2f043b287630ec2245c49489390722051c0a782d5163e2ddc06b43cb9076039c4898b0b128203743aa88b7128a1d24009801111c60f2c3e3891b1016045c0d48793125922de00a80130eca1d8c3b08917125224e45c88017002a0e443aa88db0f86221c45b8ba9124216ac3b986b30d8218e44984b6f8b7a1dca492c1db0c850f2e1e58ba3121e00540098b8691f718bc39d483b9616250406e892510760bfc18883231226246c3a78bb5177d20ee06e8b0b12821d544928b6f1236005c00a801311b61f0c41d8887058a1404487892109da2ef447d800f0eca1d8c48b892905620034065814f015d2dbe00b801500262dbc3a58747126a251433587650ec61d844988917125224e43aa86c111b61f0c41d8887058a1404487892107222dde2d5877296df1d5400b80130022236c47187c30f8e221c4058501022e24840d48b7712592da600a8013171d2cee0ed862f0d72190a3f7c2b1070a0b4a3e0c06d0f821fba585c0dd1616039c4898015002600443d3891b1676243c18a82c510761f0c4038b6f022d2cee3d3891b120223ec0078bb1055e0cb43d1878f127a25143b287630ec2245c494893907222da424182d505a6301c18f800d1216053c06381d71675301e5d883a7002600443d2892d0352173c08b880510121f2c3e288ed10b222b4602c77d07ea1c7430c4b8189b618625b6c7370d552c2e06e892516da2e0448988fb001e1e9c48d8315121e1e3c5d889450eca1d8c3b08b0b122e24a449c8b69001a17cc2418c03829e162a5edc4f317b52db63d3891b16da1d0447d8017002a004c008800f0352045c40388090f861f1441d8887115a0b14280890f124213b42a28b4b0b86185c2c68515019600325f2cbe50a0930064438bff91d622aa5fec7410ebd2fee0a7837297f31ae4396482b91be20aa5c0c30b17012fde2e9877c97eb109c32046d38da21b4a5f9c74907962e8a5dac3bf17692fc60fe865e97df0ad41e9836c97db112432e4beb96e622a25f4cbdd100d2f9e143808097cb222430d8be38f8a22b25f0cbdd10ad2f7e40587c711c61d525eec8eb10752f6e2f0853897b323ac45b46d38da601825ebc75517ab045c5e9c8e317a322cc4054bcf8e822d2a5e6c6e90ca12f2e211851290ab210c477885497931f1446e480f91ce203a5e3c37507e52f1646e88df10b12f0e0cc83e4902323a44084bc197820f2c1df89450eca245a5e0cbbb177f245c3b28bbd8f2a25125ddc2b507160db25dcc39106d92ede19a8bb5856a0bda5d9c2d10c8d2ec63a182af065a0bda5d7c5f30906162a5d6c6d700c12e863a38ba097572dcc41c4ba9802e004c2804ba789da14ea5d2cb2f10712e8e157832705ed2e8627685410bd614e25cfc5f70a7d2e761708b999732210a5cac4ef17292e6e5c682c097331f2c5cbc8d90ea92e562d0858490831f244204b93854e08b25c5cb8b110d2e464878b8f858a2e3641d8b8b8f86236c3aa4b89873a01825bacb750ea92e1e46d88eb10760b125c2c2af06520be25c1c7c711192e063d3891a96ff0b144468b7d916620fa5bdc8eb110d2de61a0875e96ef13b42a085390bd617844a2876312512dd646c8b7391de23b25b8c5f50a7d2dbe0d48b6d8f4a24b25b5c2b70019209e46b882696d3240447d83d1079e02025b3c01500260b125b2c44916b92d8e213847296c3225446f88f296bf1124331486f91ae21ba5aec4ed0a8614ea593cb2710752d4e1578743065a0be25a8c74b0892153c33187350a7522e647788b8969713b42a2853888f310342468479084221e447388649693191432184a70d9e01825a3c6450c86129c2154979899625e2596c70f09960202592c6f30d612c1e39f873a92f30a2c04047e7893a09540304135826a2afc3b38aad165a04d455f8b070fce1d9c5568979125e2c92583c135157e1d9c5568b2d026a2afc4bc8767155a24bc3dd8135157e1d84562892f0ece2ab43f389790f222b043c7879514d217d454f8ac3160e236c3e1883b11b21f2c44885c30b122d1c3b983750722288418b82c30162149406e8861015e00325a3c135157e1d845628767155a17e45a2c49d090d) (ReplayFast.packedGroup 6 0x27344e28c3f19d213cc038807316d6330439d87170c5e326a66cc9b5120a253468b4c3f997230fa63ac0a518e932e665c8cbb0a86333265cccd90e9632e268cc62f15cd336666c8d189a4f1cdc482894d0eca1d844d289c9001a053c2c58d1f8d4e0dca683c3a71342024404783bb076a26944d4838b0812047c6834d1999d213cc693873b0c3a33a4279853f1a3232ec037894d1a3e3082693ccb908923332692c06f009e348e05581509a33346465c4d218172141268cccbb1a32347e2a88ccc96d724144a68b6a9a3333a42d28cbb0ea61874482894d0ae2112468c4d1d934a346e3b489c89a331d3c279853f1a2f04040064d158c5a344e157873a9a230ad439d4d0f883a1412686c905129a317c39d4d0b868a1022683c06f129a04146108ced814a0db2675c4db0352186a65dc689197626b2674cce9138233b44e88ceb185933963a58ce49a0722f444b4ceb99d626e2676cced137133de095899499eb1a245b189ac99d71e446754cbb812602343388cbb08e12d8e049808d16c533a667489b919ee33d2467c8d1119d33de03980530d8218bc24286a899d301c4028804f120a2534039805319ee340c67489d10eda341c3c787150e7e19043d285c10a12121439d86af1a1321841204d0780e201cc3c7871299d333dc681876d19d1341609989949a0701c4039862f0c5a1c42674c9b919d233aa5decbbd09f933a63208053009e1e4c2e0842719d134062e28cff887232ac67ecae50a4133ee3a3853499f30acc39d4cf7937233dc37a8cea99ef26e467ac767139133ce276853496fb18b457c488d911a2df41614cf181ce0c2c64883b5194a0b8a677c2e3161a0b823f4c7e900d933b63c78cea99d333a44d64c8999121482675c76313a930e61928c39133133a63448c3e99cf2e6417148b1916622c2672c4ed16313366338867d19b22712671c14f18e932d64a689051969338633f89ac8f8b1f14058883d0585337e0a78c9e99bb03741714cdb929a24143dd4cd98c5a2702352c6a5090d335e3a3853899ab06a46488ae50c2d3346668899899a7043c1614cd1983e2712667c0dd0a492b963e388a88c3b2b9430e807300de16ac2da8602999b1a244d64ccb8e2a1aa2664c2b106d9331e068813295cb2b9430e807300de16ac2da860695cb1e444e6878f13a21a244d687910c3a1e3c4e88093011a150c2398471084e1124572482b905622b23e5c0cb05b11f0e07d8ba68c3b014c027861d0f8617ac2fa85c08f87170c029804f13aa187c2e085790f86273463d8091011a330436d86f3138a1dc43d187ab13a226a466188ed0f9623643aa866b0cf20bfc18b89c113322674662c1db045d330e3be8765074e0ed44d289a1056a0db2660c09301221db439647c38c3a187c4de8053009e1704279858d0f8532f633e89c0996f1d944d247c393aa26c42e18761139232dc4e88cbd135a32ac45587c3110e13f4209841d13821b0465fc62f0c8132f64ea8765134a1d844e48cb3138a1d044a6890510c21cec3178669138132ee22489c4996f1d944d28761139232dc65cc671138932de4a689050e9618c465ac8610e7532ce049808d0892153c2384cb18a9e1d7a657c1a90c2d32b605c82c49957136c30a484791be211a45dc8df117532a631886a8993b03ec098469d86461d5230ec07300de3274304861d0d39329e2198b86994b2264459884a993b187c34e85c30b1a1e5464e8c7c994310e420e852106d213f264ec9a9136226d4048808d0ea615a46508c070eaa267417f8321061a26644d0822f045a076c0fe8c9c9943024c04688d911b61f2c3e18891110e148427e8433082611b264fc94d120a003264ec9c5193719ac4e0469d9362326c4e8869d0b861634047808d00e601bc30f89bd0c121e544d48be3132a04c409582ff016230ae615875497c70c8c0d487550c2e2f8c46e4c9b80e601bc30f878f0c11202e40584fe8d3b26c42e1858d00e601bc30f860918fa26d406e8093011e023434e85250162224464d87cb133a221446c80b909fa301c4ca8413135204cc1a28c9c993703744da8093011e0234037894d0a4a22443e5888509fa104c64d810902660cfc64e4c9b8826326c1598c9f194226b420e89c105ae076c651c68f13313286049808d08e5327e049808d065232764cc868f08e626b264dc08f011a01bc4a6810702160cac0994c998f26170264bc7c711b1325632089c0992702b40a94c9181ce1492646c7cb01ba3232647c0e70f963236448852499170244046833518393226219846c987727243c78c3a990f0cd417c4c8586ea1dca641c19f0c3130e6048808d05fe0c4461c4c8198f61e3c4e88c7f8f2230b263ec78f13a131ee61d89c898f306a45c04c778f521b643b94c75890e162a639c79113a92dc63a38b7098e32e34163485d8c661cea3e4c7c910b931be048808d066a08ba636cc3f13a931ae0738c6987520b8a633c68513313196359877298c71a0c4d64c618162140262fc2b30019317642188ef1009068e3d189cc816b068c05a811098b7001c41287b991d21ee262cc1a907ed2cde59b806c98af093412483f698ab039c1724c5381220234038894d045208bc19a820698a30ecc07582e2989f06841d983f4989b0d041174c4b816a0b0a624c995188f02e42804c4586ee0fca621c31706ee0b02620c7611391))) (q (ReplayFast.packedGroup 6 0x10be00f842e808300ac02044e78126139a274c09309d1035600d80d481af006c06b40d980360362155c09105550aa604882a8836f023c0db41bd811e06f201ec02b007906fe04781be807f00ac01f4979806225e2082c02d0209041e0168106821300b40844201805e0802085c02d021510ae00f842a81b7006c06d42ad81220ab20ddc08f037508160178204840f00bc1034203805e080a218c01f086110b600f842c83c700740f141e1803a07820efc01d03bd06e604781b89b1712642434c25803e30926c4c1d70485093e12782ac9b0f0ad45a54d8583520c541f947bb8f561eea6c1c03b0261218624185828f7721841e28a9b12da26c41e083c301021eec3d38af115311eee4b689b112461d843b18a95151a18c438284830d521ac458f83670f7616c42c44d7989061aa25cec1e51739237e01d847090c3218453b87a711be2a62430c38b0f561e9c54c8a970cfa2a446bc862d12da26c44918795153621843608d509b0310cc3314d7591ca1d52430c6410c86218421281d900c12fb63a58bec9ac31a842c4486190c235d246fc6891ac120f646f883c9aff1d2c39d4d7d8c5a35ee0ec86429af31e9c54c87ab15e1230e47588c29aef071c5cd48dd91be23743aa4d7586da050c0064d73884a19226b8c6c30d5212643204d6f83260db26b6c6bd0d7e01826b5c23d06d51f963f2806c9ad3095412142758c9e0b82139c27504e60b826b3c5cf19211f8602688a70fc135962ec85209ac7039c18282e5194a14a23dcc7b9000d219e45388669ac31eac54b4b6d96da0daa6afc26904ce0b826aec23f06d5356e01d81289ab310cc32e4d578076159c0984b6196c232426aac5670ebd354e121836e9aa31d8454a4d4f84a2078a29bc7310a6d3536158836a9a970dd40e382c099631d046584d4983b61fba6a3c1c7044d33b615c8cec9a8b17d43c64d4389e61cea0dcc18702c606e26a0c763151934fe5468763153534f62e785249a771094320483180da1f94418486b91ce21aa5a5c1fd05e90f8602e805b0db10f7e0ca819916950bee1f0807b07bd0bce17d873305e52fc63a68bf099270ad439d836b06e20f446494d39889a12f4265872c9a6f16fc2de80609a6b16e42dd8060844308842394d338b9a186425785209a63017402f83a49a5f0b5c169817101ad2d1e5a38d2d803e191268bc3091a130ea41704be7805e2f9a661c01b003e145a660c2590749326e5f482c2992b13b42a28514986b26340404c27832a14fa5ffc4870b0d1f9647387e4929b2adc2ad8a7a91db006c00f8518912310544e889c11122271433e89cd0f2233044ea86f31881073e0e7889586fa0b02448c41519362742444c3d305f9221e3c789d4882b10543d18c3f19d216944de8887138a1474049808d129a01cc2c68bff135a10e43c789d51a2e173c67e44158f1e163461f8ce90b4a26f42d589b10f462734482805313aa173c3b887a71352105447988ed1122237c47784130856222444a88a90a0a159c2928617021e265220ac887138a1e8c4e686e519d216944de8c3f0b9e24144a68cc30eca10544d24bff88a211c2443cce919b6221a448c093011a23cc47688df11de22544548521195610cc613488799d216ac64a8d29137a30ec318873f187e163439d89c1136218c439f851d120a2534039805308622dac4d08c5f133a22444d6844d083a197427e86f30e06221c5ff8d169123024c046847308da159c61a8433132a221407388ef1122149a62fc905129a317a64acc3b0c6233a439f807100a224144a686c11a121c0c4ea8765134a218464a4d098c621eec6844bf9812602443798bf89a57156c5b14d298b4a33a2693c8df1111345e4e689d50b9e32aa64ac7bb0e7530fe4a6806f0c3a33a44da8c3f13a21d042798d270e76345c29f8c950aa62dac6104d27936a187461f89d119d2345c694861d19d226d42798c3f13a21d0468b853f1a4e271464a854f135a18bc33689c09a5313cc3a0853f00e6014c63a8c9e9a4f01cc0298c9f0c6231d268bc9b5187e274464a854f135a1d044a680731a2e113c694862d139a19fc4e04d17987e274467489b50e8213cc30e8905129a1cec68b858b10c2349268bcce9136a13cc61f89d10e821cec64a807100a224144a6807300a6121c43089a51a2e1db46844d178a9e2534039844f00a6121c381876513a9325661f89d10f1e24144a689b50c3a30fc4e8874119d213cc29c8d171929202646f8808992b187467489b5187e27442d5807100de1e9c1f2876d0f4627344ea874109e601c40288905129a01cc6938c950e2a34246204c9589e6349c4828053196626b4215867f1929341e482894d10c1339e1a5875e99cb1a9c2c54cdd8a86339266cc3a719b930fe4da8c3f13aa32e44e6807100de3364399874f0f560f943b88ce9120a25343b289a5082a0db266cc9b519b232e44e68c3f13aa33a44d084f30c3a34ac29a853f01ba341c3d589a9061a339a421c8ef10860b8a426c85f109934ae61f8cb9139a34a44e28ce90b5626c403880730b1a330438b86bb0f5626a4186875511b623ac44384fd0cd6104c65f89c09a131cec68486aa9a5333a4279861d00e20144482894d00e6014c695873b10c234942c584870d761bcc12086aa99b333a44da8cb9139a13cc30e8cd90a7e34a45b5873b1a57194c6604d299972) (q (ReplayFast.packedGroup 6 0x39761d78e5b86ee361272cce4f0b11395e0c985889cab186424886169ca707fc3334e518f562ad2727c165013e0352724ce490ea939363d58a429c9702e46154e4991c622c46df4e478d821dca722cdf71625312e360864686f70dec6254e438aba38ba720c49709cd38fe0d483f29c7b26740058898821f043c30b4e3b8c5a2fd271cc4ed0a2d38de0b781329c6b03ec3a782f6965b06142e68b1292272e3416144d3965a244a1e5c0970a49004e26986188023004c00883cb022538ce21386489bdf1d3c6f74e318c62197a717c4270a25026604c85249c5b02cc27f4e2b896e1482713c7e51c4e2c4a714c1a913b1389e3ec8e0b0f7138966fb8c329c47104c3224e218c5e190a70fc7e516261fa43de87d91bee382a70ec3771c05386e53a83a9148d223644684fe9c330adc4534e178e9a03ec70ac551089214ea709c44b1bf5383e3aa88db16f6383a708c7e516261f646fb841f0a09383e3f287e916261f646fb8e0b0f7a38360598c2a9c17105c27e4e0985c609cc6dc80ee9bdb1d3c6f64e0795961b7c5644e058a9e11ca701c0b91b0a38065f082c29bff0ddc0d083f29bfb02ec1614dfb801600ba465c8cb0e321bc26fcc62f0d8a191a6dac4c51b1516562ca8db49bef166c2cc87da96ff02e45bf8c329bcf16646f34df5938625fc59b4df3835204526f8c90512a227cc19b8a469bdf13b42a38ded81f614e26f5c5470a2537a62c88de789ae18526f2c1c70c91378e18d87549bc31914320825f03bd377e14b83f09bbb03ec17b486590d621926edc2971209376660084fc9baf375c3aa4b87970e23626ebcca711b1375600b80bd0ff221a26e9c501058a104c0e383189ba30eec1714dcf899611326e6cc911485372e316873f0cb9372632186cb1b8f1a2c5704dc58c5a19026e1c73705ed370606e82f69b7f022c0438618937326e40058852800f005c00388689b7b1d946ddc76b157136e63ff87e8902f1efc40b4db78b3236d620f84fc9b67287c2e28a1c9b6336c4190831713e936c64fd831b142d36be6d7830f0636284a6d7c9f5060e27da4aac37712a936b63b28dab8ec629426d3cda71b522ab42ec8a9e9b5317242e78a9c9b4f2b1455585c51571369611d86ac9b4712fc26484709b43136426a8b369b3f039c2944d9d9b3a27dc19289da9b3b0c4418789d69b37064c0a94d99959e365e3428a109adb35b43544d9580fe13146c9c6b1125609026c8c031005a14ea6c7c4c908a136361d783bb1461361e0c981509a9f01cc03786089a5b00746964bbb899a1c544c8c07b0c11181600e801b05ad1806302807d0c01263603c80750c1126260cb8106930b065c08549818d021a2c566497d83c20b6a020c08d008125d628b81730a25258615984f10e75187630e85a912c125c608082f692bb0acc4ae496d857600b401782f292d3007400d82da92cb00c4017866692c315dc2d6892b00c12576065895985ae0b5412e81e092ab0c4c0e882c092a30ea418483f09297156c3af492b8d520954358490583520c7c1fb48ff84a2077a477c85507e1003649f800c91cf249c47348d79246235a468c91d11a1232648a88c89167250c45948a7928e229a44fc93b113d227648f889c9133244444c487d921221f243dc93710f521c6499887090c72434431485f9232217a429c92b10a523ae1df8bba81032414040484f9206213a015c0190055008647e802091d300746a7424f84f2093a020c019008100f600c803c807f006401f4037810a00da01cc085007100de01180368073008c01c408191fe0202005c00b010100364c4800c91cf25c400648d792da0032468c965001923264ae800c9167263400648a79322003244fc985001922764b4800c91332564006487d92a2003243dc981001921c64be800c90c72554006485f92c20032429c9750019213e4a5800c80ef01dc006407580ea0032018c031001900be017800c805700ac00640218042003203cc079001900b6016800c809b214c026400790a6001a401c85310051f5e42987d68ff3214c3fc406d914e01b240cc8a710311f5645387d48fbf23243ef47bf91921efa417c8c910e11f4e46487d28f7b235c3de481f91ae207a3ffc8d70ffd1f4646b87d0905b23a443d482391d220b23fac8e90fe9207647388228ff7239c3fd41c591d6071240dc8eb113d2036475884e8fc723bc3f147f191de227204dc85f01351fb642f880c8fd722cc44c441191a2104213bc8d104ed125643e84948823218c2084277905e09da0e2c81d03891f8e40d81c481371fc404d406d8fda01b23efc7eb00d901363f1804c8fbb1f7402647bf8fbe0132003c7bf000d1ef63de8006961b00945864b17804e2c5a69cc0311a7131d627b8c7499c713dc6714d718c5e35c205ac3150169355e1a48d569a2b1d346c34b4b8e9a2d2a5dcc2b117712da63a68d14965b0c1c5b44b2580622cb2077c02501dd110e3188b248533022414c41ab810e06aa0d6c087035902fe00980be83ab00540ea40ed804a03b20fbc02703ed07d601381f4888300a422144218052110200bc017084111e600b8478806f004401b44dd8116137201cc011007102f600980bc87bf1d041ef424f8122093a6a4c3391a91306600f8c18982f007c60b4c21805a30825b2c74b16c913ae04984ea88a300c4228444d80621132227c031089d) (ReplayFast.packedGroup 6 0x3d7600487ab18252c5621a8b149d77002446b85591d753d6e5bd85009eb313b46614f578012235c2ab8eba974b2e941614ed58036006476a4c13982600327aac0eb0a49304e00f801d0cfa19c46094f53863224da7a7c0090e5e1d147a7887a9ea300e40894f4f803e0074335864512653cf600f8019001219cc79e4f4d87160daa7a5c3a70b861e326ffc3ad1bfd3cce06e80fb1e652fde3738bf69e8f1b9c2ee877c9e8b1e4c4a34491891e124427e4f3b9e760fcc0ad815909fd3cee0b0815d09fd3c662a885389e27079402b8019003a09940f582ad1e2308a44864f0d86ba0902696c5c5195525a63878080906b136c30d4833801220cc006896911661cdc33e8d2c906700244b488b300aa006c00c8791128e1ea43d5892f123a3c643aa88db11b22dec5978f4512463c4c79d89331e1a24541da82e301ba20cc7a3883501d2025c06f88e70a0230ac484841d0b1e227442985511e2204aa419cf3b12663d14491800912d222cc3d4892f0f56247478c875511b62f745bd8791128e240c007841909fa1d947a5885f10660ac46fb8f49113120d647e800f0f7a20d47a54f0d8f223c3279dc737003e007479d4f4b9e2600244b488b30f56247478c875511ca1f2446c8b2f11b62f743c889470e3200743b08765113e217c35d8e2105620ad43b98933113224541ba83b505c20b041f881d30416357c14c4f139e8a248c004896911661eac48e8f190eaa236c5ee8b7b0e6e240c47e801f001e00742c6876d0c8e24cc789885f056222647168c2b09fa02ec20f84191e8e1ef43ee8f4983a622527a3c0090e6e25a445987ab123a3c643aa8791128e1d8444f8f1310be0ad448a83b511b22cbc17081e50e6607c476989369e271e447894f4580121e444a38739003e006c79285189e8723241d782b510bd3c66004896911660c5c1868f189e8308fc3554f3f876a0b8279ec46d11393cee36586469e731bcc5f64f378eaa22ca696cd2d12653cd606e819d02513cce29289269e6306a41f9885917921a72797c68100193cb602a801b003204cc09780f903753cae02b8019003a3c7e115822f04f60ab24b4c0090f4600343d289690e6e34b4499867f113a153c78f4f298cde218a790c67f0019254614b895092d31e944b44f178bb2251a4c2c133025e06240dd49699e42249c49780091e2e26142c68f2912461e8c0068969123e32ac4568d270e6e34b4594893292d33c5c2c687330012355443e87a70ee224744b48f1d11313ca63c7894700123c944c24f278d761aa2790c9270f1e251c00489851e423c962d58f238ec6214a790c92f1e2e163439b801f0012007449187a30eda1d74006864712663c7c48f841d1bb232aa78fc01f0032016473bc46f1cee11ca78ec1a918663c6e60086169e33232415789109e2f173c78ac78f128d3c4e3b28946966b02ec20f841916693c3e14b8862930b1e9c3c78947124e24bc78789150b9e2474678890900aa006c00c80090ec6214c788898502521d7409549858e722614085818f0b093c4639c81bb030e3c1c2c24f0f8f1e3c364a382b51e171d9448c4f09898a1622783c18d03753ade2a08eb69e0b1b1436180609e070d0c780c0d105a93bfe25e84509dfb10f421f8b149df70e841d180609df309541b84ef786da094c1b94ef599920dc41418d689de70b8c76e83b30fc93bc6196874316a60bd404e83d1020d3bbe1e9836a9ddb04d43b58a529dd7076c36286c305a60b5c0b880609dd304d45294ee7937a002c5954b33839a2cca76fc0290fb63b7a772c33b0fdd3b8e3a385fd0e1a1e32770c18f02093b7e25a818516253b76171827105c93b6e21a85269db307f419a822a9daf00ec2374d938e6e364a76ac1b502653b4e379865e9da3006c00f851a9d9f14ec766c4c9089d3b2e21486409d9302e46188b2705853b1e33e8a069d8b1494761cc970ea93b0605c81129d7f1fb444d4ea981663aa2614c29107e1208618a8c28903313bc2d08514835b07540d6881910413af63d68dc898c3104c6304bad8daa2eb275dc01b003e248c2da851a9d7316d475bc4ed0a293ad601480250a4d3ace3168bec9d630c6c1898a729d5f15542d084ef1c5d2c662a48b189d5b1cfc3af4dc99b923aae3b28a2c9d5303b42924ea78b1a3212752c31f03520fd2751c6310d8239a673486aa9d43144c71fc499085937c61d78e3e9b931d945628dc914221e8c5708df11d3b1a045674df194221e9c53a87a315c20a5c1bb8ea117ba215c4a889051be2291c4f987431aaa3a72750ca110f4e29d418983770582071c3b48add1d3f1b047104e9d8d1a2a2274dc4811d1f1abc3548285048137263b28a1115c60c6c7478685159e1d5446d87ab14ea2f7462181c71d2e18bc6e44e99834e057c30b4e978ed22b7274ac4271d213a4e05885189d2313b42a185129d1f1d945718dc79b8e2842746c09701dd3a2e0e38b4e9d13151c28a4e8789de16ac28a4e85884e145a741c08b1b413a0639f8743147d387618a8e1c9cff1aa473ec76d0b0539ee2a78b189cf31cfc4a54e77897a13a273ac375058539ce2ad8e2e9ce332547278c229cdf130c2434e579cae160a736c6b90c8139ae47f86ae9cd323fc3214e678b36399605d84fe9cc7136430a4e6189ee0adc39d47c38e9e1f0a72fc62d0d96190a40bc6170c2a05f40d584d9102d)))) (q (q (ReplayFast.packedGroup 6 0x64004812b033a3c1c0c58187178e38c44a3878d1276311437a885e92773d7471889470012247448a830110b22f243c78f368deb20cc02b800906e6090c37a87030f1e003449d887a9c733d7448e8915060220cc00483f3188a0dd476d4e319eba00d44848beb03aa03e400480550032006c0958f07178e3e2c29c4bc7806a24240ea80f91eba006400d812b030e062c0ce891d122a0c0441980090e8e1d044a388b3076a1d943aa885f11ca0db43e48bc6903f151c71c41d5806a242400481d50882235a0eacf5d103e251c5f58035121220cc00487630ec2214c44f84f303aa1d042a9873b11f63cb4318893306923ca443d41d59c623d7448e8915103e251c1da8beb125e01540dd851d006a242418082bd0036006400488b31c1a30ac3aa80bb11b6238446c88e311ca2dec43b8b2f11621f2417182e11f1a03741be812b025207542a8834d07de247c10486170baa00da718c009103e251c3b1885309e61d8444f8f5d123a24541da8beb00aa06ec01a89090602006c00c8e311e5a04ac06e82e3109a239479b883300121d041a4873b11f6218c31889330cde21ea718c0091eba247448a881f128e0ed45f5892f00aa06ec01a890906020af448188fd00360064007855311661d5446c88e516e62cbc3e482e301ba04a41a68e310efa175430785d307e60fd41be8d5f1c8938c648a8f5d123a0ed418088d9165e0b840f288e50f9200243b0889f17d624bc28e8019003a38c47bc81a11ee938c636d86ed126e1d2c7184f799eba247448a830111b22cbc13988db17ba0ed45f5892f006a240c47e800f1c122c4c0598df71eb30df41614d9b86fa37da417c7a3127d207e004881f0bea214c2fe808100aa366c419876b10be3e0c4174e0b847e0dca49dc671116520be3b3893a903f1d1c7ae8beb00aa06ec7bc83751ef63e3c7ae891d06fe0df401a89090882248c48a8301057a006c00c801d0ea607543aa828f11b22cbc17182e101ba079409487d384520d32220c5471eb107563a9851d17d624bc01a8909122a3d7448e8301057a240c00d8019001e1d5446d88e111b2238c4728b7b17ba21dc59788b10f920b8c17083f501ba068409581290aa20d3448f8209006e00040598e0d0a020b142cc841d0fba207c0ea4037920623f400780ef0ffa20046fb87db0fa620bc26b8de70836382c01b87b908b607c425a84409ef33d745f58055037600247878f7911661e446094f0f97d600d448489151eba2474180801b0032002478782e301ba04ac2a988b30eaa23943e48f8c9e1f24740048847109a216447283f11e6e247400485530f2e3cb400683491e1d3e3e3c789429f1b3d7448e891506020fc401a89090036006400480dd0256154c459875511b22cbc10782e092d31c344b44f7b9eba247448a883300ae00241d383a910be0dac7bd878c97d700243d28bea9f1713cc7914f8985021aaa7c3c82703ed3e1614583e49f0708fc1ea83729f03090c1b84c51860231426fec37f1bf9083647e800f05be0704106420f851e079400c801d041e3c425e2c755178a0fca2eec5dd1eff10dc2904beb97d622ca7bacf7507e93df60ce812a988b0c041d48c449ef70a14040870904853dd614782289ee7245428e8f5d123a0c04419800901ba042c0c782e3032a0ea476dc36d10bd368600d8019001204bc0998cc38312042a106cedb0f7100d60048035116608344978beb8f52304a476c22b12191a963b18946841b002401a88b3122a0af47ae810d069e24741808019003a06a461888d911c6239459787c717a21f2435282e107ea0794147822510c60a5c106893f022e02e446b8f6511da214c2c68be30b921e444a346a5801200d445989151eba247461888e3116206a41da89470d4a2f8c30d8beb11ae3d9442985c511ce13b466185430f22247c26d800c97d7002401a88b30d4a30c446d8b7b18651a9600489151eba24741d4885f076a251c1d983b1074e00d44598c3111b21f1c1808833120623f400780590b1a23b44918f731d92163c2cc859b11ce0dd41be88530fb61d1c2fa836b09e62c4c2c1878d095a1a92476c0091eca23b442984ed124e038e2e28c9081bf1734009403580123dd447380df0a9e247c7bc87a5125e3ddc49180b91eba24740d489150602247400487a30eba00347958863052e00d41fa8bd110b5037e7ae891d122a0c043d2892f00123dd44738f7712463de4701837f06fa1e3c4a387a3001a02e43a081a91ef6037407180df17d6368430b85c30b9214e427988529b4324547ae891d0602240c47e800f115a22a445a8d27107a211c5b987c9058a0b845fb83f503820a447134beb920623f400780090b1e37dc42984f30a7614e426485c30bee02041328da1162618645f58bf69ef33d7448e8f7912293dee3d2892f00123dd44738f77124602e47ae891d035224541808111100a2cbc1718f79876a3c527bbc5451eb13dd67ae891d0f4a24bc48a80091ee6235c7b288530b8a33c478a4f73922a039c7ae891d03520c04481800f01720444403880516f62f7459787c718660b0c1718edd0a4a149c2cc859b1dbf0df476f4f5d9eba1e9c4a14f71822631741724f6f965e22a27b6c2010cbd3d4e3428933003e007433c8f529ed71d5464b85269ed3007c00e86489ecf3c8c7b2c01f00363d8e2d58f6189de14627afc7bf10a1) (q (ReplayFast.packedGroup 6 0x24dc3188660813702fc0c580351212006400d81950256026c09440bf9eba2fac01b8049006a242402a801b003200240dd810b07ca04ac094827d050e026e05f875d123e3d7448e89150092251c1da803717d6026a05fcf5d006a242415e8019003a159c3e9409b841e15a2024c78f0012245401b892717d624bc01a89091eba2474180801b003222cc3aa88e31162012404d88d71da2163405f812b033a37a430b40bf8092002404d88d71da23d7448e88b3122a00dc49383010eaa236459787711ee5026e00481d51eba24745f5892f1166245401b892706021d5446c8b2f11ca1f2402484d703ce1f1c46d8bdd16f6240c47e800f1bfa037c17285250a4e026c59680bf086e02cc27e820d08363b7c16040df806e249c00481d510be3d7448e8beb125e22cc48a83010eaa236459788e50f92012426b83a703ce314447188b10f8e236c5ee8035121220cc48188fd00aa006c00c800f01ba0b7c095813b033a06ec0c38d330c2e0db4589837501be37da26bc91517d600d44848f5d123a0c0402a801b00320b8c06e86f50255079e48a803512123d7448e8301003600641d88d5f1dba0fd406e8f7c8093245401b892717d624bc00488b31eba2474180875511c622c446c87c7165e00d448482bd0092248c26b8209069a20d40f383b103d60b820f3cf5d123a24541808037124e2fac497875511b62f740e78dfd11b22cbc62888e311622dec00481d510be240c47e800f1626383c6fb87db03ce124417082e50276185241ac01b003217346998f350a49135e48a800911663d7448e83010eaa236459784d707620b843c88f1289af24347ae891d122a0c0401b892717d624bc00488b30eaa236c5ee8049124637f446c8b2f18a223943e481d510be20cc02b8019003a135c17182e101d20794124883503820b041ba82290f22093c15683d506d520d63aa88d90f8e240c47e800f1c1e17342908efd0876316c0fb424986fa0b0412483f089af00dc5f580490ad2114c7ae891d122a0c04493892f001222cc3aa892311b2238c45887c703aa217c1d3809b05be04ec290843309ae21ec00488b3001220c63c887f58ce2003226bc92f003e006402c80090e8a11b426886150b1e214c26b85fb0bf225a404081fb0cc9135e3a2878d0f221c34274413b874e1d5447088bd1066015c00485c30b8a147c429813b126e1d143c689690e1e1c0c0a6824306e504ee32886db1e9e1e3204dcf5d123a24541808037124e2fac497875511b62f746fe88d9165e314447287c90f8e2dec48188fd001e0b9429285270b8a2cb42e688110fd204ec437809b086e13f42058b17084110de481800f0c1e37dc1be80df98ae0b0205fc903001e0b0c6cd84fe813702cc04d4049922a3d7448e8037124e2fac497800911660c043aa88d9165e31443e380351212240c47e855d123e083c1d884370092000407482e50a4a149c2e684391f0e1fa2024c75511ca1f2447188b111b21f1c46d8bdd120623f40248b2d1efe2c4a024c4f9120623f43fa80bf01be20c402440bf834e0fac05f82c280931fd427c8903001e002402480bf05860df43ed8f6509ae214c2e28618809301241bf82c307ee057c41a8298886f3d7448e89150012083c1d88037124e2fac49788b306021d5446c8b2f18a2238c45887c7006a242415e890311fa006c00c8209069a2f1c5968b13086e037c79a8528978f0af47ae8209069a002410783a709f2245401b892717d624bc459891d06021d5447188b111b62f743fa8edb178e0dfc1618de91d313b6e0048915006e249c5f5892f11663d7448e83011c8b1d5446c87c71c6314946f4c5c51eca214a5e3c915006e249c5f58f5d123a0c043aa88db17ba00240ea885f006a242441980550036006406e80e9025202fc0dd818705860dd41b6420f922a2fac497800911663d7448e8301086a083a37ac19d0376062c220c1871c7110d61bf81a71789083e01b8927122a3d7448e830117d624bc3aa88d9165e0b8c07482e118a2238c45887c7120623f40078009041e0df47b288530b8a37a429087db0fba10dc21a8b1303de1ef2107c9151eba2474180875511b2239459787c905c2082e10783f083ab3d7448e81d5180e3e3a0eacf5d123a2454180837711b62f7416083a911b22cbc17081e511ca1f2400c801d07e20a3c1058f10806f00d44848f5d123a245418080090dea154c459875511ca1f2401b891907520ddc3b28c45128e06747874037922a002401a89090dea154c4598f5d123a2fac49781d50882248c180875511b62dec2a8891f00f6015400f8059003a00dc0c8814d10a617042c784fd083a24cc5e3876f0c912f1e419805706d624ee7238242806f3d7448e8915060200d44848beb03aa03e4220892300121bd42a988b3125e1d5446d8bdd1bfa23943e488e31162236459788e110ee2dec2a8891f02f2147415e801b003224ec1d3819907ae062c17182e1128e04a41a687630412214c27985850b1a38347c6837d006d24ee0ea807b1eba247448a883300ae0dcc1b6824306ea2f1c1da893b128d2f1e7ae80351212247448a830100121bd42a988b30eaa23943e488d9165e38e4171819d1f1924ee01a890917d6075400486f500fa01642a884e70e8e17fc3c687910e06003443d844f1e791bd67ae803512122fac0ea80f900f6247448a80550036) (ReplayFast.packedGroup 6 0x11b200dc01b001222a445987d312322474004841b11320ddc45488b301be24cc1388019003a0e9c3aa868511ca24343e4822f051e0fc200dc01f0032002400d88e70c0a227437a808109c2111423646f5801222a43e988b2810300d41e883cf0101181600488a91166046606f86831265006e00488a91166037c49988350e3e002445488b304e21d5446c87c70c0a00d4419801b0866149c37a80dd126e0bdc17c81ff088e0f44040401b8a3a00d400f801b003211b423784e509c215b408c892f0252037407b8f331a7a02042e189470e020f3c3c64605801222a445980df126600d43a68604982719ac4594beb8bb214925e3cd3d124d248e0d48110915322a43d2892e91533c54004860d01be24cc3d1800d11522424491856717d5248e02a801b00322612454cbc7124e173c38f892300121e8c006841b1132247413880b903523c742cd88a90c32304c0888ebf1a79304e00484db113a13442e7841b113200d43a182711066007c00c80dd01ca0bdc1d38c1310b222dc6444c13835223f40078d8507ea0df41488e8291531c7c4918bc7124e173c004841b1132037c499891d1e3a166c0d480b90f46003401a874304e220cc48188fd001e22b445488b51a4e20245b987c90222037407282f7074e36141fa8bf706fa0a447084bc78f46002400680df12662f1c2a78beb8cfe247a5e3c035165b1d0c3af471f80121c7c7b38946962b03741d382f68e3f1e3c38f49698e062b9a38fc8ed0e3d245629287931e2d23b60048f6510a61d8c7a2471f801222cc38f887d123a09c400f8019125e06a44768915124e1d5446c88e30f8e22c47b288530b8a2f8c29086190b1a10cc2688ed108da15ba48ac0df126600d4419874f05f219ac342893703fa2432476c0df126600d400c801d0fa60bc434288ec906b1a0c48f47d381be24cc01a88330cd61a1449b8b4b12191ebe06e800904e2391238fc0090836226448e80350036006437a89370e9a1c7c2ac8547125e249c60388d90f8e046409480dd1c611d6e2e28524823300d44198055023206ec0c582f68e3f13e402a801b003204cc09781891d7606ea37ac0df0cd624ca302c66b10f5135e3b283bf10bd11064a38035077e3c2a138c00905fe09c44a1841b1132110443183130f4e2342220c27112860bfc3d187a71e5510de24186f70d51106e4198604855300d400c801d1db109c617f80df126600d400c801d0cd624dc7a9890d03fa08aa135c5631da9099e2c184cd0d51083e38485f90f19083613e82ac82770f4c3c640df803e007406f893f0d96192206fc0090276250c06f887b0e32083c3d38f2b0419083e004813b1286037c43d8035066a083633a886284170a1c101413b801204ec60941e784e2079a102c1c10581079e13383f083ab18bc625413b8d963da206fc01f003a0c6205fc68510c5026e30d84b109b900de38f83f6806b00d44888f5d123a2454419801b0012007401b83a910be01261c882d8806f00dc01a891110660bfc3024037806a24447ae891d1066006c004801d006e211c426885911ca1d544a182d705b20d041a1837510c621f41f983f1052e06a449f87af125d00de004803710b22f2479b891505c2079417180dd006a2444419801b0012007416b83410686218c43e81ed01ce24dc4738b51182900de48a82e1006a24447ae891d1066006c00e82d906ea082a01acf5d123a24540248947076a02fc04d803511f21f2426b4035817e00d448480190036245401b89271eba24741808049128e0ed404d82e301ba04ac0ce8c511b422fac49785cf120623f400780090efa1d8c13984d710a6216442d8f65107a22dc5e488b11246301c4a18d330c2e0d245898863039e37da04dc0bf013600dc4938beb125e01244a385cf1eba247448a83b5006a242402a801b0032212c42387eb10b2149406e80df025502fe01b892717d624bc02489470b9e3d7448e8915076a00d44848301120623f400d8019001e02fc09d8c071286157c2b38923123e0754422884b108e2dec5ee87eb116221644798f3b0a4a17746f382490efa037407587db02522c4c0ce826a83ab24545f5803512123d7448e80bf0092251c04d83b50602015400d801905c60374094819d0376061c0ea88f90f9238e20eacf5d17d6015405f801b006a242400c8915006e249c48e83010092251c1da82e301ba04a40dd8187033a03a41708c51125e04ec60389430ace247c04d85cf1066240c47e800f00121d943be885f04e60db471c837510b220f445b82c10bba14840e08b148277026c7ae891d122a01244a383b517d600d4484830100aa006c00c88d911ca2cbc3e482e301ba04a406fc19d088206ea05fc037124e2fac4978049128e173c7ae891d122a0ed41808009017e037c01a89090012159c1a48c1510c502fe01b892717d624bc02489470b9e3d7448e8915076a00d4484830100120794170884b108e21343f588f311ca1df460387610db6250c290889f0eb60d242198ba30409026e7ae891d122a01244a383b5006a2424180801b0032002405f807b032a062c094809b03ca08041708349109a35d4459409b817e062c01a89090032006c0ca812900f63d7448e8beb006e249c48a8049128e0ed449785cf0602015c004809b05520d2406fc8b30eaa23645b98b2f0f8e1df417085210ec21b6c3278433113e))) (q (ReplayFast.packedGroup 6 0xac2388009059601e4394800d09d21e9448149118012242439c8911116639cc44e82cb0d9600343998737005e00c4331867310f5244616586cb12320032486c55d01a924263b682cb921200341658903923222ca454c55d02550b2e45482cb11cd22a600487330e72249a165c009059616d42de8079121213a4018802b115222742ad84709153002416585ab10a616d459585c50b1a242400687330e6e00bc0188cab115a22dc61788a88597243442982cb0f1e240a165c00911661dcc48888d10e720b2c28c807712661cdc03c890d126e1abc44f876710a524de24c84849267094c786492f84b20ab248cc0090e661cdc01780310ce222a2165c2cb126622645ee88db180d2436004877312222344484800d0e661cdc03a89190b8624bc3c987a50c42229c4598819105e24344998bab0ef924be00480750ee624644888909001a1ccc39b892f0f1e1e1445989650ce221ea499c37501620b2c44c8317058524be00487330e7201d403c87b30c12249e2a28d90922300241cd83f908020e2c4b6490980121ccc03a802d006201e43d587a911a22cac48487730f221e8c1ba88a71166243448889190c122e9c43e891f86463cc248ec8dd10b1246639c858506be24560b3815092233c8c453490d876a3d0a484c5ab10a61e44481c763114d23f64798835861a23723c5c78b0a7d1396345867d10c6076c43842ab801200bc0168795114e20d415584d705e50aae3ca88a71192139415548ed84a20902417c009105d22a6331887a89cb20d43ca88a70f4e22cc1cd82b10fde0b5405884e50ee600242c68c9f0ec6214c59e85ab03ae235c431830f1855139627282a8906b00243ca88a7073601dc19d83fb0eca217c158883506d61dcc2728d68906b00241588bb900ea327c41a816902a60dac59e825105b120d60b98f2501ad20ce318874d0ccd1a9631887450ccd139635288b30d76003436084e4905f1b6c372896510f51a963c786a48f5f0b5416c834103c11a96004802d005e2d4c64f8b1f07461aec00686c100ea01dc45386a507ca1ebc41782d502ca2ee4155482f801a21c41a087d38d02218a3dbc5cf19e11ebe45382b105551a9627287a71165139633e8870896b18c420fc74b0ccd0cc619481e085571d9442f42a98ec2227a138c5df07721df20dcc5cf0c29038620f84191665037e004802f006219ac43d80bf8c621bcc33040598a4e12d4292405581ca14940c08110806b0c74764401f865e0efc68a401d839a0b1200dc32f05e500660738110801f18c43838f408013002406f8933006a006c00789090666218c19b86851165003e004801b006a003c488832d1166037c4998329017d003e00482ab126e09c40078bc91e6e002406f89330552218c3d18f2e801f007c00c88590012003c46b8035055624dc3a68833003a015402c82fd074e3614476892e80b3043400783e9057a0aac49b801b006a07f41a981b9105d0156004800f11ae20cc01a82ab126e1d3408686310e7613b44938f6500b2041c03e848500aa250c0dc893f0d761bcc354405581ba00247b2885304e21d543d788d9125e1f1c48a401d8012003c46b8833006a0aac49b874d021a18c439d84ed115a3d9442983e9057a006c1ba837710be00741a981fd00aa0bf41b68057831e041a02ac3310069007600488d7106600d415589370e9a18c439d84ed124e3d94429801b1eae007200cc8ad0012003c46b801f1eca214c00d80e106ea0ddc42f80191eee3d5c493801d925e17140d486a480330024086800f11ae21647b283e9057a00d415589370e9a006c419805506a607f4272892f035200643d983d317de0bf40c78152803300d4155893703fa09c4419805700320074114828f05420fd412187b689cb037c02b80590b6a31da070c0df12662164004800f003e0aac49b80e1001a06e433e88b2837300241548f5710c6376c49740e1803e1e8c42c810d07d20af401a82ab126e006c1388019003a0d4c0fe8229051e0fdc0d487a9125d007e00480df126600d400f801a801f037c499801b006a0024007801f83722342007c0b901be24cc15e810d003609c400f801900120fa4007837d0e3e2f7442b88db01c2218c1a98293120a1a1c497889d0ac211cc27287d30019003e00783e900360af4086820906a620bc3e9c0df0d0224ca007c2ab126e09c448680e111b6238c5e8800e81c3002401a801b066a22cc1388754801f02e406f89331206007c00c800f00122f741628dfd039a3d6c20f841d08321f6c44e80e10f9e239c01c8449022e11bc0d48549125d038648188fd001e1f643ed87b50f9e03847a8471f86fa074c163470188721bd62e285208557037c4998009006a006c155833518251a9630b858d0eba3b42040c4330101110607285db0a490cc61e986a48557002406f8f29126509ae08182fc83730cc4459832f017d006e004803500361d3443d80df12661d0c60941198dea080a00dc01b0f2a251c785800900361e9c45980df126609c43aa88d90f8e046401a883300ae0efc475838b06d60bd4140826b037210243d582ab001a07f4334887a84d71eb400d41198232006c3ca826b125e006c01a8833128e110417b80dd01f62f1a37ac2891f11046608c89430f4e006a08cc119123d1816268828f0e59006e06f8933001222a4459801b083719f4006408189a2) (q (ReplayFast.packedGroup 6 0x39a44e440e581ca177c292499d865e2d2a312c091011a19c43458cd0897312e471545dd89ee2cfa2a6cf110b0a1cec1588d248303024c0478d290f4a1ea43c989d10bba27542e1862b030226d42a68541132a26c44ce89c117d618943b9499d8f521e944e88793011e34a404985dd0b8618ac0c089b50a92318a312c375006a26741c88cb683031e944e887930f5217744ea89cd00e201bc03985d9137232f469485dd0b8606044d88c2313aa1d9466f89a4835b0ed459c41818bba1eb44ea89cd188234a44d489d50c1a391c1ba862513420c341da875511b623644728bdd165e1f241f883f3052a0a5c0c0830d06ea18d4038806f00e61d944d283911e7e38f41028035173637f40d646259352275465b8d291c8e0dd4360807100de01cc1c88e3d062e1d5446d8bdd199917763d689a913aa34a4038806f00e630b44e08625076e0ed41d783b9134226943b089c91c8e0dd41c88e3d062e1d5446d88d917ba1f1c6518cd3136204344a4808300e201bc0398763058626e465d854d0ac626d44d68ea90bba36e265dc093011e32ec3154cd38126023c038806f00e615647a84ca380e201bc0398995006a26c43b182c3137202c427785151d6e26d465189c50aaa3bfc4d64ccd9e2219c4344868b0c8627144d68999038e38ec77d82c7136232e605c89948c4b275461689c1139a189465c8994997717845a789b4997332e44da8b4f0ac6333265cc54d197518963d689a90126023c038806f00e60c8c31289b5187e32e4775862a8c4b1eb44d4832300e201bc0398b4f0c4a1a7446d88d911ca2f743e387c90ec227243b28e470a4a26941ba839107e6334c71e4cb9997201c403780730a8226c43b089c90eca391c4d283751d91328e788874d19453d4e66f85849ea318ac5a789b51dd717847754037806e1862764c3911d9238f2499c2d7013a24ca7a7c0f5193d3d1605285849e87030c0944f25876a2752788cf251382320478889d10c6219ac4e24f418b5633a279ec093011a109c2364f258c5a27143178f1113a2024c048807100e619c44e687910d963c9279bc14f06e13cd639b872f065e0bda799c88109b93cc634489d09e571d9c4dc4f119e563c444e04f2f8f8e1bd2795c1a30cd23caa796c375058d3cae4e2863118753ca63d18f1713993c9638b872c9e47181c29c4f178cd2271278ac14f0b113c4e10382289e231e3c4ea862f188118de31b8999169e27543c88f0f8d162732782c58d185533d65e0865e8c6f01cc038806f0a3a0b74784833f1c7a0bfc5a789d5011e023478280dd025602c431b89b10f2231fc4e68cf5138118de3aa88db16f62f7467b82c5082618dc0e3831913813c26047808d00de3c32782cb4f13aa024c04682ff0f22273434489ad08e210cc7b54efb812202340fe83330459328e15a8bab0e752d3e77d89c5169e18c46204b4f9a0a26b45a78683138130e61b08772969f2d3c5f5c6c118812d3e6828efb138a2fac06e8c390eaa236c5ee8b7b00e201bc03986410c86104c0e38ca31c7a33dc4d88b4f00e201bc0398e871dd533de047808d0a0202c405c8cf6994726b44928ca29873023c0468f0497d734144d68efb138a1474048808f011a01bc5f587550d1e0bfc61c8999132a08b4099813103fa3c225f5c07100de01cc5f54f0d826604c4784c09d02151996397866497f32fe46204beb91b21f1c2928beb1a7a3c244dc85a513793c1e3a6873a9a0b3bec68288911e122714049808d08e210cc7838f0b970e1d52784c093011e170c2e7862b13793c1e047808d05fe30e44ca81310266027464f4d059df62714049808f011a2d8c2388473136210cc2098f0711261fac5bd88e30a021d5405882ff18723412783cefb138a024c047808d0a42149c2e185cf01ba26f4315858d09fa2dec46d87551e0b0bfc0988c3913293bee28e8efa9dff1f1c6174efb8c96024c04680730cee3b6c4d64eeb8ec626e276fc0d10a293b6e22884709dab0e7c4814d4d87223532768c2f904160bda722c2d705a605c47224ebb85620b4c1c7c38d071e0182722c26100c138e615c88c89c631ccc1b6837302ea094c0304e2586820d0c01e4e1189da3842709c4f70bee052c2c24e118a8a144a6fdc4f7119137a61588f009bcf146431f82d89b4307ec32f4d9b9342002c4644d9199ba2d940cb81049aeb13bc7848c229adb02ec6448c01980213fa69bc0a9131134d64ca800b10f934be18082e09a2b13642cc81b89913069c2cd861698ef1ce439882f505f206540834c5b88e63bfc2374c4b82e2035260ac69f1545304e14a8b36978f102c2904bad80e201bc03984ef0a4217144dc4bab89e2327a004c0091df52e9e0048bac971300247824b4980123baa59ec0091c252cce0048dfa80ef002403b498d8012263258fc0091ad91876004861c80eb002403a402d801200b24b6c00912d901e60048078805f00240174031801200c24b2c00912c9251e0048d909287002469b493f801234d2499c0091a5d1b4e00486d2924f00245c4491180122cf23f3c0090fcd24260048b4880c30024030490380122c7a38fc0b903521c7c08b8e250f9e00e2165c009122221c401780310e661cdc331887b0596240c2ad8c1292070024488802f00621ccc39b866310f621c4336889c8e53129c21642cb80120b2c39c89090a26129c488842d0062) (ReplayFast.packedGroup 6 0x68c58a83091341068e0d189a90f4e274402989ad112227042958b4f13aa3ca4213869f193d2d3e0d1879513511a7e4e889b5034626a40c089bd011e02345a787550ada236419d80c30f8e3c5c094452b834626a47888c5f0a561cec3a389d50a3a30fc620452b8a56104c34f89b1030226f4038806f00e613cc4dc858f12a32e2c27e452b80a626b47888093011a14aa34fc51d187e014c4d688911d2a27022a6c3bb05c114c605882d483473c440d189d118be14c43a08d288a63068c4e88531162a014c4d68093011a26d46dc84710ace3012298cb1500a626b4659873f136a321467841a396ea15344da8053135a3c44049808d034614ae239846d0a6214ac68641a3834627442a689b500a626b444889c11e22104c21389b118be1d5446d88d916f62cbc4a8874713aa1d844e48f5d124a1a7c4cc4951830226f4788807100de01cc6a18c3d13711a7e2a689b5177a26843a3874b13aa27141da869e8a9b15343998bbd1342068c4e8889113823c4463089b10eaa236c4728b7b0f9230ec20984fd0a02163405889510c860b647ae83911a39254644889c103b618fc4cc877306ea0e444d2876512a231b261dc89113823c4461d4c618346274444889c100a626b47888427187515362a68c73136115360d189d11122270402989ad1e22024c046875511b21f1c630864108da10cc290876d0a9931860c089bd034627443aa88db16f63c44038806f00e6104c27e8c5f19a1068e5de89a100a626b463089b5190a068c678cd551809068e0c089bd0e7a1cfc4ea89c50b9e0ed40d1877c990b26d41a18c05932a26840c089bd0f462734443c88701ce06a42e78c051a79318662f87411e2234a25decbbd18c231ce7888961193d318644889c100a626b421387491e5227525decb1513a226c40c089bd055e22444e08f1100e201bc0398bbd136a1d3c6a189b90b1e1d5446d8b7b09fa104c61dc6450c82076c7958f0f13312ef658a89d1136206044de8053135a024c047808d0a3a1d5446d88d916f61f1c5de874913aa34142e78d3d0ada148406e832b086631825decb1513a226c40c089bd0eaa238c45882af18e62ef41958995035230ea5dec9b113a21d5446d8b7b18e623643e38053135a024c047808d177a1534290852508660374630c46d18c204a2639cf1119c233a25dec9d1136206044de875511c622c428e8053135a024c04689950ada06a42398c3b08262ef258ac2af1122270402989ad030226f420a8d2b189a1d0c19689b1133232c46aa89b5132a06a461d88ad116a22dc3e487a30f1e27344ea82971a7a2c547524c3b830226f4788807100de01cc2a68cf097570c04160405380a62eac6394bf9990a0b025d5c8911382014c3d189d10cee2fe44e2405380a63cc461d8eeb03023c44028804f1e821dcc3d98f5f0e7e2eac39d8d0d1a0d3d7e7b489cc80a73d7c029845308553da633989c49e6327343c78f309877273461d8f309a0f341c1d24eeb8f4e3baa7b3c74709da1cea620c89113820e6c7238c409dd727443d58eea9ecb27143a2865c977b16347a08755177a26c27afc89113823c443208f2b139a3cc478888911382190461dcf5d187515360c089bd00e201bc03985c30b8a26e466d854c9ebb224436089c09eaf1d2415a83d305e93d4e157874f01f63b427a8c1df0c8d3cae44886cb138131ee3ca8c7a9a3701cc038806f11b62dec44889c109fa104c7a989d51a363d4436089c919b63caa7a9c4131e5322444e0876113921b047a84d1b80e601c40378e3d11b62dec27e87951352346c4d288db16f613f4209889113823d443658f2913993d4644889c11e221902794cf110ce227146838ea89a37104c5ee889113823c4462181c70c8e1b0468d4d299a521cea78bc0dd1a793c2605c830505853bfe6938c32989b22444e08091011a313277dc0d1067e0b5a775c689139931360ed8c4c9d93076c19c82d29d6f325404e8bce9d531d1439d4d2581622f4408b48919a4a2242734c3910ee50e0e7af83829c57157428a4c7f81a21462448c9d1112231fc4ea4b7189e62dc2134c3f307ee09a414c4db980e61142694c4f5193d2eb60c089bd09da2eb44da4d259122221a616c7450df6197a448cd2513a222444d487ab185934964488d118f4e26a2678c61719a3163c67089b89917157c7564c8184960a62009c5d3002522464488f1119162744342866b0cfa26644e289cd17e21bcc6404c8b91223ca46458cd098cf26d4788807100de01cc3b28763134a26e415a84f30e9e1cea0d1c6e503452246633889119a1338666d873a99a326643d186811399319e4e88c671123224436d8cd1139a1d844e4809301221aec3964cdf83ca3cfa669c4f50e7522464d08cd313a20c345ba89a1076a01c40378181137a18d4039877d0eca1d8c2e185cf134a26e444889b509e63d4a669c1a319a3334466989d10e7e3c5a669c71903020fa43ba87530f65334638c818107d21dd43d98cd11e2201c403780730eca1d8c4d289b9196b13cc65a4c05876a226c45b87c9115a23cc6024cd1934206044de89b50b9e3344678899499a30d24784856719c133361038224997b1d3c68845038826140a06cc08f011a013c0998131013a036265dc3370ebd32de18682e699472524041890118270a446094c6384060bca5f5cb5307c92cfe78886db0dbe))))) (q (q (q (ReplayFast.packedGroup 6 0x2592029ca0f03fa2b52028cbe7009f1894039807100de068c71e8083009e0c5c18a89d113522652027c08300a227540278c6680a3023463e404f8a3a06044de86251122270404689d100e601c403781a31c7a014c4d68d2b1362020c4d489950e8610541f48051009e1e3c4ea8d4f0b9e1d8478e89c90b1e391c4dc83a506be336c47d408d811a020c312807300e201bc0d18e3d00a626b444889c11e22023c4d88f3d169e10cc7ae8c071392236c46c8bdd0f8e310c3b08bad134a275415a80918e921cea047c08f112227047888091139a3cac32084130eaa236c5bd8bdd138a163427e409180e601c403781a31c7a02345cd8719012218940c0875301060fa43a487b28123020c312807300e201bc0d18e3d06ee269415a8f110e760dd444889c100a2013c66d8ce91276324a047c1810c4a01cc038806f034638f43a9808d01060fa444889c11e220144321808f1e563d746218b6b134a0b041ba87b304863bba047c07300e201bc0d18e3d1122270402989ad1e22191421389b10106104c41f8bdd1706236c3aa89d113523122046c0831122270402989ad1e22071c32284271362104c047808d13a1023e039807100de068c71e8625030226f40e389a918de26544cc81a901723d6c4038213022d023644889c100a626b478881c70c8a109c4d884130eaa236c5bd84fd1e2222444e081c70c8a01cc038806f00a626b421389b1030226f4321858f1372020c5b58f5d13921d844ea874919c1020e31283e900e601c403781a31c7a014c4d68891138206044de8f110122023c04689a1060220ec4e880d90eaa236c47088d911c623945bd8bdd119e2cbc3e388b10f92221c4d88dfd0c6e15444da8c510126104c22f850109fa02c42c68599138a190c3598f2b1eba27344e4876113aa020c15f89010c1e184c29280dd02520d3411481e51a5e0fb439186710db63d92480c625030226f46998ca307ed020e039807100de068c71e8625060206044de875511b22cbc62888db17ba238c45887c712920244046808312020b041be868b1bee266411481e51a5e0ec41f58d3316252716039807100de068c71e88911382071c31f8bf8812701cc038806f034638f44d08625060220ec4e88181137a03643aa88d9165e014c4d68887136218dc2a889b518a2236c5ee8dfd11ca1f243e3889113823c444a48093011a020c48086450c8211b40e38f2b08660b0468d89cd0a420df42cc8df70b9a183c6518b1307620fd2443c62500e601c403781a31c7a2684180883b13a21d5446c87c711b62f7402989ad1122270478884271e7a3d043228433038e2eb474982c48c6f18940d1883b132a01cc038806f1c7a268418089d10eaa236c5ee889113823c4405c8cad038e19142098f5a81b3189441d89d100e601c403781a31c7a26841808053135a22444e08093011a11cc2388b63082626c43aa88db16f6036422489b50c6e042467b40d9907622444e08053135a2d8c049808d08e6104c06c89a10c4a01cc038806f034638f418089d10eaa236c5ee847107d202440478451177a0d3c7a7812b01620b140e38f1281b31894039807100de068c71e89a1060227444d8875511b60fa41a68f5b01b232e241dc1a300a626b444889c11a561e8c4e68887132a159c06c8349133220ec33a89c49077221c4ca81a31122270402989ad1a56159c06c83491e22268441d81c70c863d743d1807300e21cfc3c787131ed92c563f6888e910f26843d189cd0c4a01cc038806f034638f41808181137a2c5444389b4962b04344d0883b038e18940d18053135a0fa46588cb318a60d2a41dc181137a189444889c100e601c403781a31c7a014c4d68d2b13620c047888b7510b220ec2c789b9162a265405c81a9195a311441f89a517a2044407389b50e8232d258ac62516ea23cc0c089bd112227043d189cd00a626b469581a30ace03641a48999162a271465989b50f1e27541da85cf0ec21df44e48f5d167d2dd6039807100de068c71e88911382014c4d68d2b13621894180808f011a20f442382c5195a02c44ca8567025603743c78f2505c520ee3128891138201cc038806f034638f402989ad1a5626c4180883b16fe265241dc1a31122270402989ad1a5626c40c089bd012602342b380d908e611c41a484130866266458a89c5196626d43c784fd1076275258ac7a30cea27324d4c053135a1a7e3a183371aa918963128d1113a118964d4862513622c545a74625935201cc038806f034638f43d589cd0d3e0c1c312469f935222444e0869f133201cc038806f034638f47888091011a2dd42c6875511b62dec5ee8c3b038e08bc32283450826312261dc07300e201bc0d18e3d1122270416083751c8e31ea5bac7ab139a2dd4312c62513412dd644889c100e601c403781a31c7a3c44048808d0eaa236c46c8b7b165e2dd40e3822f0c8a0d142098d2113292dd65ee807300e201bc0d18e3d00a626b4048808f16ea0b14160899501620dd41a28d5b19b21022602c505038e104c3244bbd81220234038820704592e2e1ba8d7696eb2f74039807100de068c6568e3c969f014c4d6889113823c445fa469f93521eac787452b884e14620d1cc9f0a5627440d1869f13320c944ca830f13420bfc047808d01e63d0a58acf5d18f51a7e0d182ff11222704048808d198914ae6888c4d1332) (q (ReplayFast.packedGroup 6 0x35d46c585889fe33da416c49138a3202c44894f6580c23d747b24fef8e061e327f6c73b056600c27f5c73705ad3fa6316865c9fcf13d407f853e9fcb18c43818bec9fc7104c5be4fe19dde151c76f4fdf83ae0b6a67dccfb0a72112c07c89c09fbb034440f4fdb8c5a197a7ecc4490cc13f5e612846c9fa317fc7e84fd599ba2d942ff85fd13813f4e0168b709fa317f44b84fcf8c5a01c27e6c2b705953f2e3168c729f5b064c15a83731972094c12149499f5a17fc2fe87890f0a3f1c4a4873700dd3f1e2ff85fd1f8e07fc7d487370062199a7d4c1ff1f513f1e15b800b03fe31b27d6cfad1f3a3f1c1ec83db1f193f1e7ce82b70f1a196c6364fad9f8e1e347d680310a7e1ce47e4c02f05f93f1e1ec83db0f0e3f1603c8db89f833f041b94fc38b1e30ca7e0c28105f93efe05882c317d20442620c54318813ef63c88ad29f7707e417e4fb98a2e25d406a4fb783f20bca7d9c6211f653ed61998fb09f67187c2894fab9f3a17fc7d54ddd8e1a37723c5c1fd08922d7c58d86610e6a3ea47d6878a9f630f6c7d7c0f705e53eb60818f729f573e742fe800a9f530bf4636802c84d70f6c1354fa783522b127d2c9950cc52c263168b089f4721bc3ee4fa1820200b2692cd2511c53c6e78d84fe9f3f002c4534f9d820213d429f4f9b879201441578327078e270417c4f9989ea229a7cbc7070e0a27027cac6fd0dfe27027c9c5ff0206196c29f84f500e93e463c88aa69f1f0abc1948b4a9f1b112c00580309f17002c4734f89855e0ca429e4b3d83fe2cf429f4f878f9a00e27bfc22d0456095c1564f7d8e121e327bdc2af065226c27bcc4bd08993dde2ac85b30a293dd60ff83d905e93dce386870f138118a6020812f025218a42b44f6d8df20a843964f698566229a120c2410d593d9606682d49ebf0e4473482d5019a1b4a29ec1fd0e9a0be229bc5370a793d761cc839700c13d6e2c78c2a9e873d0c2c24f4f89de308c7a1c583028e12040304f418e6a1ac479ec92b03013cc627b887a9e570fc45f0cbe105813ca619b8335007933ce3a0854519e535ae1c98d6a9e4b156c78bc3350ebd3c4e78989df061a276a789c323062228c2788c7690ece294263bc02f18ed3c3e2c7841d1bb22d3a77ec2971d49373e32f8dcf0cc53bc65d3877282a70dc40c881529ddf13b427888e687130e241c380609dd71cd432384290a123b863b98ed5872a0e4c0304ebb953a3ae63b18aaa98c33184513436786ce31ea749c0c51c5539167228a070cf22b1a722c66b0d0a2822027c04f1da938960278e249c63013c7184e41809e391270ac04f1d7500260278008974f013c5d34b89809e2e225a4c04f16912cf60278b3c963f013c58f400b809e002a49fc04f127d1b4e02786d2924f013c4934911809e2442592c04f16491f9e02787e69213013c484403d809e00f201fc04f007d25e6027897880c3013c0304903809e240a6fac6fd1bbb111c3304db9809e25c400580310cc132761998c9c9b2b1aec356426f852209bc3914d77809e16b42d480609adf13c40164d4f81a205b40b78f010e721452662c25d03c52e8627682b50e8e2e842f585410202040c3c6853509962704662828506e6059c0a94d2b86663772694c25f05b130d602785f90bf630d24a1c04f1285348602781db124a19142538e449a3b2b841da8a709a370ed41714d118e5e1cc46394d0d89ea04121c7c04f071d341e130825f05b525f6066833b12f93416027846d08d2159c01e4cf7809e240c3554cf18a6a14fc2a8810486b7013c1ca839306b6018448884810b0d33be027800919d31b2c69d49a1809e1d3417c86631342197a670c4c719b713cc2c58b710b0633660b489c899a302740824cc587aa0dac142878c997306646b74cb585120802218c4311967017c0f14ca38a2a14642aa842c8b67013c2d985b700c1327e1da877c9927013c005885e990b31ec3564c7d861a33ba63dc283048131ce02784271c5e190432289750952097c0304c6f89861212636c10105f9319e387878c9393063c4e44c618ec228b262fc5d5162531360cc8c4c98a71d8c5164c4d83221612624c14706e131062228534987f0c445094c3b807615b2111c04f044600f2604c4bb1c812fe63b28a1485d30eec1744b23964619725f3c0f100e92ef62a780d8975b09741b54ba5829e01da5baca2d16d71e5c5144b638936121a5a7c5c50c292cfe1808c689667296c52a866914ad074652a81d113f12756180831313ed27462c5858302d205424e6c1a9061604524e4c0a502a12716336866915092706027800b005926f625d849709d126d66198b15124526c60fc82f4924702e418a8922935b06ec0de816b007604ba4d4c30101ce02e40d48b3918ba04424d2cba5167126860ca8978933300ec1174995851225c60278b329293013c2ff800b1b3600bc01682fc835b0c2c0d64817860a2ce2312c2b70c491996027816500c11986332866081c336fc40b4015802a038249dc0291df9240615a8ef0912324d46fa41cf8626073a443c6cd1d9520ee2668d948d4b1bfc6d0463b8e96385231bc73f1aa918963a78970882b1c0c35242bf8a823ae20d1c2b51ddd0606140824081b3130c22740938c761ca2047c0a51dc10236318889e8107013c005887a80e7013c00588d080e330240374057814a015a037c04f0016) (ReplayFast.packedGroup 6 0x39a40ee8910a32713dc459519185121c528c7cd770a3146362778d770a3224342894f6586763d928c5c00b1165426684c8f429c730ad471c4d5da07e357284cc5a321312eb65d681dea313168428951878a261464068856ea30b1d3c7ce91848fc73bdc6bb41e984ba35da0e4c1c903d21f8a8c2c72f230700b429f518199920dc41418242a2ff4074567517d8e8214fa6c6cd8d1c3544060209100a2f71ce42be8ef6a2f32a3c26d8a76a2ef0e3c1589138a2eb27fc0f68a34a2cf420c158825122cd0d76858823d0afe120c77b835d06dd45ce018802d0a6d45c62c58ef70572419a1c4c38906dd107e1428281083d2c0e1c98b02a15b1514856516f899a1c4a8b6c2b10e7545ae1a982f6a2d31e4474b4c55946a31544f150bda17a2952729c74d1ca5459e1c7836a853b0e1c11c829c95eb2bd4889c30d061e27ea68fc7370b02347a1aec2b906ba444a8b2c58922c70d8435751618b06161424c814700c1457e52083b514dd457615c873aa2b70e4c3b951598e66454a8abcacf22ab19bc508515380ee01e403a90729a3b3474521515194da0ed451f514f806a27aa1c2c2b1070a40aa8a6c07922971aa48758714a2933724871914794aa451634089f8932301fc4c8514389de433428a514181420b2a89fc4ef219a3fcc6c5913d80fa40ea665d0eb04ce332a89dc2af065a256289cc2d905a60d0c06b51378ed22a5268bc1ed1a2d44d607b89c0a26727e433c8a569f9b1d347e6873aa2631d94529512f94960ebc530512d92e22704179512b814a00b2894cdc914a5386e70d8a5e973f13cc5cf512794ae0ebc536511d832e4472892c3b51491406e80d8ae2a247063c29f51218eca293288fd07b15c544760c78586a237033c28a42678906099a14ec29d04c5006e016802f0035446652985cf149d445e516831714e94456157832905a5444e35580770e29444652d876915b1443e2c285890bf2362a886caa3192227aa885c769149d3f2639c87311f9144265298769157d441e8678584a20b002c0a290db00c1440e5198677147d44061a68128a1ff36fc4dd50fd89ee01d287dca710752290a879d0f3146943e6074893aa1ef291c64889f2a0db41b451750f5813a00b2879c3a914c543c664889dea1df0d444ac50ed8ec22902875c6a9050a1aba874c307063a276a873c76514a9439687086e521c71d9452d50e18eca295a86fc8a9025e0d140dd50dd80f61c5286dc70b04761aaa86cc2b700e93fbe3a28feea0bb07e417a82fd0666417286bc78d0b0643562638d8aa1a729241da8a2ea1a314ec04e8946a19f052c03a50cd8b0643142c450cb83020bf2864ca4b149e30bc52b4d378e721cc417e82f5065634da863c02d05ed0eee1dd8a34a18b064c81d4cc382662574661812ea18738fc21684a50b0543062d58c16a17f01f46c550bd875229aa374c6e90dca1b7c56846e995a61ba456c4c03980601e2856c4ef19e61d04856853aa1770ad485cc7430e753e061e782b51f0142de3a58534a16b28f41838a22a1670ad478350b1847a1aba857caa50b9e2afa856c5f3138142161f28199210942ae3a590a98e76429e15c8946a10f1cdc84350838562420a852d03f047a1aac35784830e29428e03c8714a14315dc35484cd0e29427e39d82b300e942763a48d12a1372b1454d8a2d14ea3c744f950998b4e018284bc761153505d60b9817505b142561949064a1273d747fb5091949a423e3b28a9aa11b0cac169508b86564192844c195032201d415b80aea10f02bc03a508580fa06446c5858a86b3391c1c9839506b2018424c86aea1070e3c16c486189ee21840055081832201d427b85849b4b0a2c6d28c8485530aa4453507f8bba419c2c1507d8016131478ac4f71e2941ee544867715ad41e67ae87cb85661f2a83bc53f0a6a154c04750759f3e1d9464950738e2601ba838c499085541be52e8c158eca2b8a483cc15140100460088906a0db293c64889dca0d7372452f50698ec229ba1eec07f07b9419e03c8d8aa0cb0abc16b506383a22852830ca47060e28b282fc765159d41760528106a0b7295452e90598cfa296a82bc33f05a940b63e38761150640b45684aef80160aa2574cae9148a0c045394ae995d22bba82ac2af1815414e2fc858320a313dc03c4e979d2e413e3b2904d8ec2296274bce9714bd412e567904995c219f4571503b813e40ea823c4f700ed4116296844ca0871d8456c504195222a4c33789fea07f0a2c14186aaa07b06640c88586a07705940a8503994ba40de3b48adaa06b296c5388a29158238744f75033952e28a462389eea063249c3b9502f864e0b4a816cc2f154940ae19d8f00a05323943e48761026a29bc5138d8513d9409e1a082d2a027404c550502595c22a9c2e78ac0a0471d84568502195122b8480fc67315ad40763b08ac8a0372aa42e78ac2a0332834565868515bd405e56d876115c540563b9838b0f65404e2e78abaa023354454d500f954219f4553500d9456402e514867d144540261ca8060905f127c215408d905e1b9436f808d10f5401e1588e4ea00b1d2c29d4b17962e0b82801c72f2003017424089030d513ffe0a780789ffb01842408b1e98930e3c6244ffb850e0f927fcc18f014a042a7fbc1db06720b6a766c7350c5a14ec76685389feb17b42f48f9e80930ac40244ff389de))) (q (ReplayFast.packedGroup 6 0x1cbc01d87a7252e16bc488876d241633342398c250d5d4b2e569867f15014b2639c84f7258f00bc01682f8a58b2b84961c67315114b0639a8b46a52f159c3af87310b0626f494b52bf95ae4af633a8a10977b1d0429c8bbd22f935ce3b78d730011359e51089d91ace284a6e6caa713de40946e6510da21a28fa95dd2b90ee6059c1d252b9893a1b628d8c539236214d295bca9b22ea297a81aca71075e40d28bacaab128a263c4e989f3145a29d456292a715c127565318a1b13aa45d2585c74116154ad63c78e96a56727cc5168e1d14e94ac65298a4f1492297c4ee87b7145d4abe957867b0ce62832957ca850cea27f2956c49d0c814aae0ed9114a5533da469049a581720c144d24e238172349c41e8c471c460b1a94ad29506162762953c377035202e418a8e1d104222341d683ab107220fc5ee87c71162215c69983f716260a546fb52a5a0e24a8e87588ed0d5d4a861a18d54a53f19d44fc529d9d06186a711c1c71c454a6e1ee878c96c716145b1858aa5330d246aa4c6b861631aa94bcc2508d2130c228529586020c144ef4d179a2e3bf2949c76515894a4612e806081af027c0b280d6a51f0d243af436386c60b52946c93b0a41343e05c8d0ea06b40d454b528b82023b42944ca971a3a40d2943ca6b14aa288c5678a91157627a41d78e1ca50b28b45448a9b14ea2b144f9841d09b602e40d48be4a507372452b52818eca2b5a93fc67f151149f68db91c0a4f72a9469e8abe940b2aec3378a0491df23bc69752799c321cea83bc74109e616142c180d920ed49de3a184f30b0603648be8f9d005949d68718ae0a4e72b2c3728ace999b23a411d824f1999437603e90dc88d700c403c846aa4e31ba436e8adc82130424057526f805a2d4a936d0f512b149ae3b28ae0a4d3002c4384d1790aa345a661c0d10686157c66152678e864992863c2af1f36431a91ec4f3247a14e2932c32d055e44ec87a8ed0a4c706a408b43bb8776293291ec53501b23362181c303145533662c18cd90b1548de3b48a5ca41f02ec907503b94e61e4c5618a5d246e48f491f8a2b231606ec70e848313e2162c19980f32076356a930c9110eda0774323525f8ed229ba92eca27188629ba92dca63142e32b44ef4e29852e38a292cca53149a2854524892313b9495e263848697673d846fd8ba717661dca92acad314e2290c68b8a0ca4a72b445378a411a2e282a928cba70ee6191c12e83a4a49f2afc0d489eca12b076c84a524d8b56308a925c769113d49260b181baa48f0e84919524594e219f45355059a0b22952921ca6f061a2902920c91f13dd0f7603e83dca47f1d241ec878ca47b1d241ed878c9c53475c1fa8e29144148ee723858504ba059c03051b3a366477291cca35142630cc4ed492ba3821204354457b8e6a24442bd892aa46f1d2491a878d163a0f641ed805113822e1291ac9110ee248ce0eb9114a4630a44707522f95b248b63458a0a9af31c246bc4ce18996338263ac0a518ea48ae2c5849b0b0948a60ec8df8a20b441403b5227890624aa098c18b032a04c2912c7110f19488e3a38c40a44318bc21b52198936162a8bad17505c228d2611d2191845487e317903f0d5623b432347e385721f8a8f7c48323dd35163a38d44a43b487453f47e38af21f8a09dc749027548765638c2f1541486e0d48018a43340ec7b04ce58e6a053c6728f369bf7016c6fd5217965e0b9a90ac73305a9484e39980cd20ad484607a802c86cf1e241b3858a81c30384292520f81660052906c515241a47723ebc7d710d148367278ff2a41726f427484c10d51482650a831d13b9481e11e8f36a40b0a0410352038ec22afa900c55d0a2547fe1db8e829c5713bc71551fd8b9e327a8fdc4811da947e64818772a3ef29b418b8a2485371b24127829b19ee1abc2638714a3eb13cc63b4c49828e358462451f385620e447349057019a240a235c4e908d547c60eb8060a3df24ac7a7459d809a22942ce4c7789ee31da8f6c8e9044947ae18382e2a3d31d944ee51e78aba3b7a8f2c28306d9478e11c836a97232e4446d51e18c6645728efc317122547762778512a3b71d8454151d9872608f4858873706e1475e1bb831707e1475604580870c35474e0fc8970a3a30e340eb82b105a5473e03c848698930ac46248060a39b08f448851cb829a3bdc8cd4c838bee08fc00544dd809a1f6c4418b1309ba320a8e4c4dd0c293d3e6bb8f4ea38f0ac41c791bea38b021c04483f4a387372452a44e38016218a255c4e3095540268df8d6b20114706004877290ff21fc26e51bf86da0dac0a391b8a37b1d944fc51bb9ad63d0a774c7651dd146e611e80609e8724447a151b7890212aa8c4c4ef0aaa46228dac25103c146ce7b0855d1c9d46c60808030a35f0c8419189d6a35b136c54451ab964e310a8d4c0cb1ec13a6e74d81dd1222391a74dc25d0d8218bc74d8008a34f07748d2c9110ee53bd61588ef4960b15745824b4983b618bc5a48646a34703cc01642db819a0b6a582c4ef1609463e50c8307146537ee277918e99f337ec67c88c8a31f034c8c751a1828a16128cfc31b064a27628cecf430b0e1ce43508370870f0e1c12a836aa33735dc611507da0fa17728ccc8471a5d0d76317825d214a0d74723519791fe1aaa857c761154940b68168761215d3cde15c8f36a32b) (q (ReplayFast.packedGroup 6 0x81a910cd9323b9417e0d4830b18d6317400c4e6d8c5e39b26c9cd9305d6417c50a87a314b61e3c334922114a948f667b8e96a0bf0bac3c78eab20be48869668e96a2d3030c431505f8f461e3c82f866924d532961ec8f7a977732446528c6a96af2d5c56742eb977629748b48bbb1552297456a89cf12820bac2e18a73182a0ddc61a826524421da456d862f11661e0404a8e61148a0ea491e8839175649860e38e9ea47b2cbc3e38c511a5e14840f8893a9f6f0ccc7db52219776297460a91dd8f222b9a8d9cacf0d822b725ddc7a5177545d653a882113e5423e3608e9f11da1aaa5ddcbbb1b27295c3c7928097771e9c5dd4d55986627ca5ddc2eb0b861e8c8478a4f14b629245dd878f14be364c3a183372366355487ccc771d2d364e37289a3122e28bc1da8301193e23cc42388b718a20b84171852103e607c487c4bbb94a629342e18a4914b6277478e858d0f1e2eec958929f0e86297c4c8833523ea45d464983e3098a162402b82f71b2641328bac199032e436417b508f85d61e8c84782bd0f1e37248ba91d90eca40828ecc5670076368c3048197031a355a8bac2bd0eca45d28e1c00b1139423e3c7908ea367296c3348a548947128c274519f9d0618628c9c2a303b22662175c2eb023629743c98c14a30b22cc27b9106a303109403042eb8236297417591698f2a3052175c11b15aa297415e82eb150e45a43398adea2e731dc5665169823629743c88c14a2931dd48a450df8076437a4a4c74b12910d663608358976749845d9512f857244ba7e3c3d91f8d3eb60cc8fac92fb0e644be51678d92476283bc71920ed31b615b8c6c962f0b8c07580e9162d1c7e18a871e89bb36fc26e4611810e1842714d19f1c5131266248060a1bf157486f4e03862a380a477c30111dd11ae015846aa2b30adc945513f8b5646ca863c327218d44be39b9158a1cf0ac48c0505d80f641727e3c70f1f8d2cf63a78b3c99f71d2c67d4fad80f63eb27afc2b11ebd25f602d897c9adb166c6b650a380be459a843c511227d42060cc90809f271cd484346598cb23e4a5a7c58f169d336e2fa8cda97430f4c5d04435862e10d283bc64b24e1415639a91849f571d1c7d54e9389e23a4a58cc74b16313b363978ecc8f171d243c54f758e923dd2620c4ed188109ae3a3826a9fc314747f04d2b8e9e34aa633c74518cd31b63a78c6c96bf1d2c5af4d8d86aa3632822c3e9252940ee2d591dc95d30af45744ff5864e41527cec4c920893c963a78f9c96131d345844eb18bd63fd262fc7431e49221e316888693330d144cc4b61875a06845e24861810e02241fb42eb96c2046c4a0898b139e2a645618aa9145629cc60a8adf254e27c41758c5f14562a6417f8eb115d2283c3a488b309ee0adc07982f705f20e9c1ed83d900a2218438485b1207518460d08611251940d62e88f298342185a62fc37715322b9c31786c10c8619040e38413084a0b0441f8b8309fa16348c9923a96c3046c8b486bb16c2295c52e8a4d14922854603831711b62dec5ee866b14aa18bc7108641038e104c1608be59d4e13f2377c3b70dde1df25b0c11b22d21e4435d8c1516c22ef63b28a7496c33aac18b875511b62f7462181c71c421d94595cad70cd62b3a298c76114e90bae08d903684431ae4910411b8f464ad43d387a516c21d0408d92cd044248f42a9875d177a41dc2c689110ee2317c59582eb149a29244ee8a4b14aa217c0d4841d09b60acc29842eb8eca0baa595cabd140a2cac0eb82b305a514c62988be498bf1e8c87182ea977b499c91a927685d74ad408d87a30f4a2d843a092cd044248f43ae855309e61e3c3d38a9b14ea2b145708acf1512107426d89f303520bac2c18585114e02945de42eb8b1a1dc45f280b11ed20b52110c4f30e82153c29c875f19b238944de8c2508e5046e3d192b50f4a2d843a0878f0f4e046c91e8c770aa64a1c110903505d619fc5254a7d9bee317a353d12f14fa298450c8e1d13c10bae3b28220844729f45308a191cba2782110c78f0f464ad43d28b61023631dc3d38741247a154c9438a9b14be2b1457092852566163493b8e1a823713cc3a087a50f4e153c29c875f19b226f41758c251c0a3ca408d834b011e088c110858512221dc43b6826322e61a9c0538d4285d71d043178d43014e0bac15d4b618f464ad495b8b6118ee3cb687089c521cd31de31786c10c824a943214b61a56a1e8c3c78f2d259a2d841a18567252e1d7c48887710eda1cbc399921505a6030c12886ab00ee428a5b0cf2d256e1e9c3d190e318ee1d9452b8a53149e29244ee8a2f0dca173c5b08c9e98ef4ad4966832d055e31dc93392350b0a160c06b848100120b52796d2b70f1e4ad43d191c31e5a333493ad2751b9227e433a92829e5b18bc36086410c86071c20987a70eca29345298a4f1492277450a85cf01720c546238f1d111e16344208f2d1c8d4b461bb8baaa3871e3c95a87a325a233348e192750cd24a0a968d2b70f1e1e9c3d1903525a2295c49a897f13862a4c55e8a6d1546289495389eaa5a340d43349286a06b40d452d52b78f1e4ad43d18ad715c24adc96692cf8cd22b3a966c62f0d823a6c32152b78f1e1e8c57092b50f4e41ac95b8ccd203e2a22666c3490ace1d7c3978731199a1b043208643084a0764488923a999b0d242b3875f0e86) (ReplayFast.packedGroup 6 0x1e3c1dbc67305bf1e8c57090250ec21df426e8ad880ab1e3c02a41f58bba00ba02ac21311e622b442c892101ca1d4c17582df10fa10440d483150172082431a875303ea221444787c70fda3ad4699892300aa045c06e808500721f343ea87e511821a4c14883f5074e0edc5238743176d10460d483150172039c00c8c87100a2cbc3e3851f0a4d07d6619858d041218d40fa85c30b9e177445341f5986616646238e67175206a418a80b91b7e104408b87d703ea340c5e34411900e20145ee87c7178e005c4348f59009907d601c87d70f9a1f3c002843d103a1f6c328837d03ce07d216fc0e5042623cc59683011242281c44788411bfa2d9c44287c71d6a2cbc62888b9111622b442c87a3183617342e78a8913a64a642b38ccd0e5e2b7445d84130a3e194429381f305be2c345898249082211dc3ed451f8c9a147c1724c1b9b7e14842928433087e10f406e92811dae2a22596c75305d631543b087a3165a28cc6668a40965b0d243a182b50d3e3d2a503c2dd23fa2a2494c85670e5e1e8c503487d93e6173c3b0877d13da0ed4317901313b5084e072875305d622dc109887d13f619d43d18a7090fb29a443e8673185e29c42e7879714e921f65348a6110fa4a6439e8a750b9e34f429080dd08661e8c76b487d94d2277c3c78a750b9e32445188743056a0cd48fa876111f629ba109c8b701ca1d4c17582130e321e3c43e8a21145a173c69e8c2f0a42037450c84330cea27d476b8d670e860ad419a8b2d23ea0bdc0fc83d1223a226243ec75305d604d410986730cea24843c788b7108e202469380e50c6a2ea443e8a11132e173c290843f087a4a044338d9f01720c540d48c33188e045c2cc87d690fb248445b82130ce61c643c780e50ea60bac43e8349183631542e78d3d0a4203742198ed714661d0c15a8f4ba59223ec8ed4ed7869200ec2b38d571dae11c44d6842500fa13a262aca890d3e291a60dcd2705ba0c048198a892532159c3978a079176104c27e85010b1a02c462a48bb80763b5c23984bd183613a243ec921042619cc33a878f117622dc4048d2701ca18d43a982eb140e21f405c8315035230cc4918c47022e166406e87d7087a2f1c32885cf1e9521f64f989db1a7a1d0c15a833501ba47d417b83cf07a221f488ed07d029e16c406d80ae940f22dc75a83012066274c50389f2a06722dc42385cf1e7e19342904f878ea604d41754d9f8cea275a62ac349253200ec8ec85670e6216147fc812e8faf00e43eb8016940f06a445b8847101241140738c910a4e016408a85d10c9a00e417387cd07621f924fbcf870229219e4fe869f13ed084e6cf878f20663154072892110ce22dc4238d271752084c3d189cb15c240949578a070a41084e189883d10121e8c4f780b90352045c1098caca0671e3c49080e50412219e4338c558f462b02433c8b7108e349c5d48c55116e349c31a87530f4627bc8199025186630bc5e385990d26005c43388c09e97291c0f28b2c9b3f1e8c5144c558f46272c5709025185e14845428a07887e10f434f9281148524863a982eb1526281c49088f31b3e1b9462a4d9f94c6281c6cf867513fd367e547911d18ab1e3c54d49218ea60bac0728a93140e286c5318847116e248436e86e5152a2a6c317873d0cea19cc4ff8a7725321cf436d89e3062a404c51a8c551e962ce262ac9e3146a367c3278c549243281c531878f0ea60bac5478a93153619d44ff911d11f21f2447b88b10ce629dc2e78719143625ac490872113c633346a84721862a06a430c872107ee0fd41be837f23ff0ee48ff511d8b9e1d8493b8a94a02742ec19a91f4940f1e8c54b4107895e1942072c7a301ca28945118669145103963d1878f0ea60bac9078107159e2b1c5358abb202649cc56580e50cea281a072c0e511e61d8464f877d159228f41d38743056a0cd46b5900905ee0bd4488848110e2447494140e5954235b44df897b12622b1c42388b7243a34f429080dd087e10f49408a3d0e860ad419a875f05ee159c1d389e90efa0c540d48f1d01ca23e42cc8c130f920fd2083c7a3020e29b43348a70834b166c0d28616820f1e8c0838aa30cd22a9a68ec4811e2a239a083d20f0f461e3c08392851a3a1a04504528b8342186268ec67f157a2b5c2e7875305d62a043b08ad1199a27ac78e8c8701ce163406e8a3f1d023472942c669020d347615a8335165a0bdc143802f07a241f2643c9231d7e1492596c743056a321a083c7a315a6041c3378a0c89bb0e9c68e82b51ad6402448884811e2a0032083c7a30f1e483c56090251ada2b4c5708b2d10b222b4479876115b227143d1878f204a2b4c57086ef130e24f4560875305d6114c083877d0dda33344f781a91b0a39541be84dc999b47646664107874e34743a182b5066a1d7c6b5900905ee0bd42b3891109024474083928383f241f2596c209139624f442388b7185e1484542926b087e10f44f792810692159c5968a42a41f1e8c9075281876a0c0458b5277993e1df451a83a70e860ad419a8d6b20120bdc48884811e2a00b2935cd27101220f438f4f8380ee0ae40a78f82a41f2a4454b86691525364e90782c0982b1cc42c442eb9b2629741758c1499df1b2c3218cef234d48860ed827a85d7364c1758a2b14ba49ac910527192221612935d2cd206d09ee117822b04f6)))) (q (q (ReplayFast.packedGroup 6 0x306c29791d318930be417982b700ee0f8a60dc33517fa01525f5c7651491281689389eb144a387452b42a9a55e2b4c504868d15010a6e14d80550e8213cc15491e1140a153c39080550a9e40744e292ca940b281402a4b458e82251a4d8c2b5079e26c2496c301061227d243ec30105c51c86567927f15c10aa614d82a9125a4042154c87d0e6e1c8414d80550aa6153c1548b450b5e16c44888c191daa2e9c79b82510c912d160a784f30bba3c542f9852f090e02bc02e80da965b16c44888c19174e26360ec8648925b21f439b8721053601543a084f3128e053c4c685f30bee002c596892d168a339a5f4c0b91ee12d163a084f3128e053c4c685f30bee002c39b80f51d9a02bc658812317d23c546c589bd1c0924b60a784f3125a04041e780af06da05c406d4b2d80aa1d0414d887d09e6251c0a7898d0be617dc00585c30e6e1c843af82ff066a0d245f48f15168a2cb25f4c9110ee208e479b4b2d829e3c543b98d8b06ea0e5432480db038e02bc06e8b2d145a29d45628a4713e62eac5dbcbe912452cb65868b2d11e52dae5098a311476248c4ed4b2da1da20f44238d1b24b52c36374876122bd263627985350a7231d4261858a90fb015427987410e76263415c887c940b1d042798946931b015427987410e7626342a9854f1409281e2d88911174e35ea502c03f057200bc03b875d1efd26362798741215115f6047858a85370154279888b053510be13f822c853715f402a829b085d24b615a874101f60cdc768442f925a1cdc217814f09d62ebc1b88c8319c924b63a084f30e760ae4217c86310f619bc438429b80aa242c02a892d0afa1d04279829b0e6e10bc2a78947029e13ac79b8ce506da08fc2fb83e489d71dc476a84811e2910be02a857d05361d04279803f085e26343ae8947029e2ebc275844f140a14ec29a8f37032e08fc4e0498d8e6e24b44c6814f175e13ac5028f3719ca0db4474824f0bee3fec1124a058ee23b543b791b6931b00bc03b8f7e853724b43a084f30e761a4c3ae854f007e09ec47481e300b61b24858829b19ee120c8c8822c925b1d0415a8335258e18940a7810107a22ebc02882f892170d24585469389e6429a2bec57d0c5e1b0476a86930ee5239e1ae90b0918336248da47cf8cd22b8202ac7a700a9001e24780068afb18bc36184810f9e41448a540558f1e15f45558055215d22260ed902680ab15f402a875305d6239c27b888a8afb1e8c2be47d58cd22b422bec78f11121f54319857c903b2b5c95e8ae08afb1d4c175805507222224158857d09ee053c79b873b21ce09443ac82d28afb1d4c1758055072222243ea82b1103a41044608147227246d40f08d4d04be0e9c734858d124215f4158873b0eb22564058890b0b9e4afc8124921940a2af2485c4ff110a2dcc374915715ad1ba6374877c91830ac4873837100be016c8da9176903b1d4c17583910562409c0eb8911103a39a424e88c1131a160a460cf31001a19a443848898f46222245dc3d101fa2ec245cca75035227ca444c78f0ea60bac02a88890e6a222a44cccb907c9222e15883911116481c6b5802f00ee01d40168bea9117244473486c7189122263ea875305d6015415888890722222c02482d306861d6406b873b177213dc823807507c9222e15888891116078412f90a51ad5222e1c882b10682075c16a891123e639a406b86c718922ee4823908107c922263a18e61005e49ba43ec00d10c619d443d4869828e4672433c05b03ba242240ec38f00c2051c87347d58ea60bac39080548f9f18bc361848121d6332c850858b029e45323e6c2b1071e385416a81dd019a0182390c2b107221e3c072872105be1db42d88911232a44e427b814f1e6e2ee411c90850c910b7e1c882df1cd11c86072839105620cb4169919505bf2e9c0a38ef481cb18bc36091950c8501563c78055155603943a982eb0f4642bc31786c105be1dc4349c911047a42c4852835d8afe0dba16fce471a3a3b5202ac0e512420154512878f14da1d4c1758ad706ba1b6c3d186e90c5e1b0435486ab090208f416f435d957a2b5c3d18ad306ba173c6b689c312fe24d48fe83b5060223cc47a88f711f2349c41e8847116e233c45887c918a234bc17185211a2a092407487dd0d2607bc14887bd0c26102c27e4693938624d43ee852112fe2244741843b1a6618543de861307de08121aeca3f1d020ad41ae90228c2716341f883f506ea184c496877286bb3cc447d40558ea60bac072835d00a913764b889c11b3638e444443b781d2149a1aec6db0f461e3c1db8ae10dd218bc360835c876f1e3c3d186db0c6a1b743729077236618bc1aec35d0d5241c4320405581ca1d4c1758055076d0d9e91384830d6241441b343b78f461e3c5388a750ec229bc1ae867314c10d76360862f0f1e3a7c320842506ba0b7e76a91a480ab01547c342139dee090a02ac78f042623cc0728055145a1d848fe8a27142618bc3a18e611131015602a82df08a61e8c95742df80aa084c479875305d60b7c1db91fd25790ede45688590cea2844433890b12a6275c2e7872080ab084c479875305d6015426e8a19076e19cc5b543b7876e286226ec78f09b9147e1d8829107e9137602a821311e603943a982eb145a173c3b0877d144e0ed43d1862f199a404c5094055842623cc3a982eb00aa) (q (ReplayFast.packedGroup 6 0x36863838da0a2c711348404e7b8e7e39ea8aec1fd066a26845a551599496296c8aac68d13f1454e018802f00ee429433086310e2545361708a42a2730d0c31b44678682119a7acc62d214937860fd8de09e4349a479091c29a0b01dc60bc7851b71194e3c780da8a5b0f5463341f5894213a206dcd1703ea3d6431880db029a066489240db8f461e9c06d44bf87ca084a06dcd171eb218b439b873503ea1cfc3d284bf0ca613240188db90c12053c22485330a5a1a1c057875f059e05c406d8349181d12fe68b8f590c5a18c439b81f5227201fc25f84cd00f2053c83e8213182e341289cd13900a243943305139a27236e4330807722970a045fd5139a2de37c61428df0a24b01ec03a82b9042542ae29690aaa183148451b4f599a2e1cfc860912500ea3d62897c521154d3d6668b873f21821cfc7ac421384260dca894c00b2149449e14082850cbd44960fa8d170e7e448626484cd0cb907d63d281f4a23b2a8451e881713d143e65558a2d148e205c4f94d559aaa2a6a35fc23d0d7e1aaa703ca850dbe2a0a671ce07159d07d63d181f4913b053c67185dc83eb227487c87351a2e01e40a7858b0986131c4de862d0bba305c03f807d03ea1e9c682c3e50cc207f46828c0ea1f3227468b873f218201e2671d21919c5377e53a8ddf142143c627b90a4a067420402889790cbd227668b90a70c5a18c481985af182e13a4671802b006211b444e50a7a14e345a872c28b0e25429e39f90a7218313dc8ae41f58f4607d2854c1bf0335429e39f90a5805e00c433150338bba345c39a86310c5a429444e41f59a2e07d481984f30e7e16bc76a90a7089645f46768c54a14f16bc279873f214e18c46718c54a14f16bc39f88e719c600c4842503389e6177439f8c5483eb07d4819873700f2053c2ee8ef7122140ce8538d1711ce1cfc81950a7a0ce07d27acc0311eb14216331865d05121c4a7d2c73f03f6198a7accfa512c907d60fa8d171eb2421439a8631214a16bc86084e919c600c4015846ca14b17742c1907f006200ac850c9bd08d9421668b873f210a24448bd873b225e239e2d78ed5122216c4481823d11cd421668b873f0bba0d7c8a9491b8b9e246a83bd0ed148d119e3af846704590d7e1af873920121b1c240877322c6161a1afc73b1e860d7c36487729eb307d468b8f590c62227467185af0bb9227600688710cfe22727accd170e7e41dc488917b0e760ae47ac491b923647f283bc5dd20ed420633189950cb941de39f8f5883eb345c39f862d03ea13cc39d835d857231520facd170c5a1cfc1ae81f52081419e2ee807883eb01fc316901320ce07d2839c4c709861972833c91122f642cc10050418cbe132c33150138c5a3dc650390510bba16142c181470906419c68e435d9a2e18b439f8f7120264104072835ca08318b439f9027206724448bd912f0e75409e5ff8147174e1904808cf870ee50d763608e9f20221dc447f835d0d5d404e3168a0720222ffc0a6814720e62e9c823907f0c8140463608ffb9c8e19047c3c4251da93dc668b873f1ee2345c31685af122210ac6414f718c5a3dc25ffc58717fe12649564f718bba3d66226802f0cc53d2e2638c0293630cd44d84f2d81ae0dc276bc2551e6d3a0653290f1146138163a18f169be301dc5fdc2b917f537461038f7e9b7f097c0f14d898e6238c42c24b898c5e08f45c486ae9acf00fc1174d1d9906190468dc49d00c1345e3d28bae9907191412f8640975f1e3c641436589e63152107c4f311f6083c1b28bae999b18548d68ae099071e9c08d4b379272260c4e38b36926324c44bd89bf166d31560189182938b0c14656492187c644b240ec2a103f208b208dc7a302351a1e8f283708afb4564963452f8172045a1ddc1c704510a6e27985350a7203642be411b853614bc62a89c50776248408d8a5f1c362b5c53a8ae1148e284468b89f28237315429783bb138a0a6c08d85c318ea23cc47c88470f92333464186868777315440e8c55138a14bc02a829b0236170c63a88f311f2211c3e483bb199a1a1c966929f0ec2494a502c47108de127c2744687957a29b48938a091dfa27aa1ddc68722520eec1a58a0519624aba666d25514b5320e3b289f90cde29524e2c29b138a315402a8741254249d2585c3430ebd27561a18b0a87772a4c1dd89d498ab14bc14d811b0b8601543a089c50a9e2de4485928919ce31d447988f9107a1f246728c8318aa4a1a641c29b0a5e01544e2854f0e822de44858ce70236170c65882ff19053156666866918a9340e1718dd12249339e52f8e1b15364acc5624c8398ea23cc41e8c8319cb294c5478a6913ce28841bb8820990731d46418e96999b0eec53189e31436396c5264c838c5e3a7c50381c71c8e0dd46414c75a1ca31d2641c8f311f220f43e4925b058228546f889d898eb1d94869877c938b0a6c87c8f2d15ae271456746a78d4e292a62aca0514d93126531887d14352ec65a980511761306e4b88f7e8a5f0a6c2978e968d0f3724524452f80aa1d04297854f1e2e0a6c08d868724ca17dc60d92871892455456b4c4997d644846248a05157931266e4866f13f1306e3a080fb066e31248ac802e8d0f13cc3178e61128d14be14d80550e8231dc29792650d0e0cdc5854687a50e3724525868713f114be02a829b023617dc2f98741066a) (ReplayFast.packedGroup 6 0xf54093878f006628ac61a83d515862b7c56d812500ae109c2778e2f1ec2323c2ae80b11c9e08c414089f10b1211d428682b9013a305c3438ad506ea1b743c785f51552170c3ca8a730f020c540d482fd148a006440388091186216445680370d3114363c788b288d715e42d48d77024a47f4130850d08d500ce2d58057131200ca5e9cee71f1634d403984dd01060c440d48b0f17a6006260bc62d1d5126262fa812509de38bc2ae8427235226246fd8f61016217ec2fc879517662e9c3c487810e6e01dc734802f05fa483a019c4ef00ae049421385fb0f2a1e143c080331896326c3388a2914e2305c52d4c9b944a29b460b8a568067015c3c48125084e3d842778e2f0aba393c2fd85f90066002c16582128067049402b8789084e323c13c82810bea13bc7b08e2f0aba393c2c485fb0f0a1e046258d8f0f2a26f43c780770572027417e834f239649fc2138f61016213bc717855d11c62f4446d8bdd15d6089c11681c70066498c1628a1d13b2039c0894c8f97f63a4a625c62d1fb637847e740578b56326c02b4b05a3820f8436c8d230155015e2d58056833f067c74140579896015c3c78adb158648dc3c78f61016217d40928b05235226244f882b10f1e30d41ea85f51552170c6a6879505021e0453982fd035229141858019191e2012625c5ab1896326e6da878f00ae2b6c91b8f151165312e2d5805718961e3c81c4c4b8f1e015c561878f186a0f5451585f515520494277903b1ec644fc2ae87810f2a02c42c48b0313e229cc95c831503521dcc1ba8c4b17f60ae404e828105fa291464d801880af1e1402b4e9389de144c7b0855d1c9e45da02bc5ab0bf617e48c680571a53002c48ad24b1925015e092805700ee0acc8d480cb08463fcc0a28061015747040048d2880af463409284ef122a3a4c90d90871fe61454055845f0bea015c3c78795201a1d241ec82f720ba0d4a806d1cb201a2364597911d15ce19f433081fb2031447651e90bd2239486e2fc84ef1ec24334243849d0f2a361e6988772922b46342fd921b1fe6361c48a83e10ee5486e2fc8125243646342778f61090e433293fc03d08d9486e02e8423121946362fd85f9231a002c20d9268921b13bc289890d1ec1463693f83d50bea04943ca8e690ee61e041ba8ed507260e54211918d1ec60ae47498bfb016243d414082fd1e26472c46d88e317ba2f441618a21143a276450b921b142549fe1ea927f174b2e945dc52639476276c9318a30a4ff17e4092927f090e3c5403b527f89de108c24e913f0b1149de8ad8f4e9bf307746fc52758c5e320a932c4ef0b0a393c7b0515b8b561b248ad44dd89ba1d246cd507d9c8e05c48f74d1f8cee2a043448ad298731e043c287890b5617ec2778f8320fa0b2c39d90091a3e1b1c3568c390b1134163388d04a4ab2b44709c67115b1049670981250f1e1e441ae521d854a075c1174e138f22049460dce130ce2306a598c75507522cc28f7cba700c21dcc12e864286c30d843f38772a3bf19ac0415123854a08bc12f872c9f8b0cfc6904f258ce22b42709cad31a0b19dc5424c1b8d122a0260bc37723bd0d765438adf0ce62b52092c12506ba17d45cfc5ab1fde18c43a284ef163a16140c8903286bb04945cf8c1706ba1d142fa85ab0c5a13bc39d85830b0a43540558c230062448a1aec7450c5a13bc39d85f506b9305e5cf8125183616ac6a287450c5a13bc39d85f50b0a305c0c880ab1f8927462fa8745089647cc79289d0973f16ac3a281250bea13bc2c28d050b0638fc611818f1c2600c45cf4d05824a17d43a284ef18361c3444e8c54983717d42968b551b7216ac83341258b56049438186310e8a13bc58e91f4981f0f3403741258f2634143168c0f024a1d143c784ef0b561e542c18c1b20e6362a682c7931a09472e78987549a0b16ac68250c38d1229fa682c125181e1e3c27785831c7e461c6824ed78cfe2b32682c4ef0b0638fc2c287910f2a493495d807d00be121a60dc4ef0b0a461c611814124a1305e277858300fe01ec6c58c22981f1e4492a87d30fc717ec2fc8c168fa717e4226870f181e1982092c745024a18c43818f830fa647bc7f783d700dd1f4e3a285f90bf601ba130c0cb23f9049e3f18076824b1d14277812524a6430c09287450bf217ec6da844d210218b490e8f151a0904963a292650a5a1f4c09286fb0f1a0f5c6dc90671b7213bc6bb8079029e162c25d84c30cc20804152872d04c23b5a092c745024e1e4c09247d38a5a1d1416e813b07a60ad438691cb09b9049e2779252824b4994296878f09de16ac81d85851ec617743ca856f029a049c092807924d2306c3e9800ca4e705345b14d0b835e342a92ac7450c5a4952937c1fb1fb5499681d878f0bca15bc2d585f90bf613bc28c80c51a09303e0fd8c0e99b333642438b6300ba272292ac5f90bf6458a929c62d0e760ae4852521d8b5210b290cc1fb0cc1483e6cd8f8b00e63b9c69a905f1925481e0d383f2a3fb0ac4841838d04a20dc28fac44d0cb947ce386929aa3cb469478649d1a39e27428ecc1fd1efd474e2288a04a36f015c17e4cbb8abe32ea8d6c55f251d46960dd816b02de14528cec00b001946563178c728577052c15d442f983626542175191818a145a585c55f1615460e2ad8b78a2fb46a403b517798960dba583c2b3160d))) (q (ReplayFast.packedGroup 6 0x1c3c296807709ee08cc55f85fb8c621aac67b876d234117e601b8c67050e1e44387874500662a6454b8fdb09bf19f45484037806617e42fd803712e2002c01884df1a2e194c20a89148beb18b484044df806e30d426f85f90bf617d4041461d9c7a2e1427145f58bf217ec005883089bf1f8c01bc78f006d0fb60f2865e86bb18c46d040378f2a1e4401b835d1a3200dc7c185f500660d741758ae70d824b3474f90db15ee071c48880771c8e2c141ba8aeb17350d763c880370c621d14385835d15be36848938a0f0d561b044c0435d806e18c43a2870b06ba1d546d0865f09be444c0ff8cf886bb00dc31885f50e163e0c2e188d9165e1f1c1ae8a7114b644bc21984151ca6079487d8a43061a45321aec8d90f8e00dc31887450bea17ec2fc85c30d1642046d084330a42280201bc7950f2200da0e2c62d22c504963418a4a806f1e3c2fa8033006e04940e282eb07aa0d7445941c58bea04940e28aa304f719c455341c5838a17d409280370b860fb45698d050cf228340ed861d15a6290c58788d90f8e324413d89ee87db19c4344868b14da2a0450483ed0c3b1d2465243ed83b628fc186875511b21f1c886827b867e00ec13d435d829e2ee20e2cae7024b00dc0929039006e049488887450bf617e433e81c50c3908ce3b48a52838b18b484090471fd904961ea8ba4806f0d7401b81c515aa2b7c33a8a0f0bea00cc17583d5208e2a645398aa914562b0c2e18b030f0208cc01d89f10822321c52280dd056a0492119c5f500660bac6c788b3029e3c5488790a0838b17d401b803304ca170c1f68a971396261c49e8ac1154e2b645388a2915a635b460388db11b2238c5bd8b2f0f8e1da445885210a4a296c21f80dd07aa19343c088c51486314407481c512762c4c11988e8918b0ad446241c5887e2dec6b68c5101d224ec58981c5039623a66fb87db0923124430a47d3a2162a921f6c03707da1b863388ad108c31da452b43ed8066170c2fa835d08a600dc57383d5208e2bc457b86710d1624d44e18aa312fe2b4455e8a6d23ee28246038d6d11b6238446c88e311ca2dec5ee88cf165e1f1c45887c90a42149406e8b0308c21f4c26a86e11a6618540d4859913d63edc51f80e907da092417086130fb20fbc10287b487db0fac1f68bab0e46071c35990110c91231603b914b05f91f4e20587d288c303742908eb5175209942308421178e1f4e03b8501029e0ae4588446190da21cc3e09035030609246fb4037806e40e401b870f0e8a0d742fa85fb0bf2170c3e98fdb0c5a07940ff81fb21022bac1a684df208e01dc21988d9165e1f1c625873b2182118422f80a1014e0b84097906d07523a023e9d1110e3b19f430ecac90ed22952127c76914b500de1ae85c307aa2c0c5c387d315b62b7c561898115be2b3435a8033153229cc51589cf12820f543878453141e01dc0fd814f05722fec78a86870462093c474847506ea00dc30e82ff13e249ac0d48859115a231430c83f70e3a1a625c3d04700ee0ae460b47d387aa1c3c2fa85c3201601dc5fd82810cc210cc3e98a71225e325c60347d38cfa2a845358b87180d0d7601985f506ba1f4c60d82ea97a745e454b47d38e1e17e42fa87450fa618b48fa47d38bea1f4a1aec78517a6306c1ae4b03922215e45814bd387aa17e42fa807717f611341408660973f19ac52a472b80f601fc3a28fef0c6240ca13cc72b04f21aaa5cac115132522a601d88a8963b07f46ee461d83f6179601d822889bf36c43aa412587b20492146c33300762072092c4df22d500ce3c88032806f089c474828c806700dc2f28125172a1554019809f103100ce0198037024a3abc27785a1163a01dc3c7807512e200c420a8ae6806f1e3c01b8125084e18745738b9f006518760198bd3024a00dc213878f15ce17e42fd800b0e16049427787450c622d6430e80a11846145261cca5313ba31645244c2388be19725e9c78f024a00cc01b8bd3084e2b9a5e9c7450c621c0c4b2441ba4d2106c8c54b058e92398201bc5ab006d05461a78226806f00dc019812509de2c742c1858509022c148f38dfb23523a447b080b102a22f4c03a8c2297a700cc3c784ef029a471c158918b078a2d645e9415180f63e0c0a84b05806e2434092450d95d22bac51544df87b23eea0dbd0e9187e276201bc0330f1e13bc2d58f63187243342408037036e37ec48191c0836f1e54573862f24a205c47234121a0be27c201bd14116b100ce09284ef006616842f28555172a160c01b8d8b00fa137c261862b08e21e840b181b70242206201bc125231200ce0928d83084e00cc01b850d0846421c27785ab0b0a160c85f8b049b07143401b80330b5646a403a924c8a1b1e3c01b9039024a1434213878f15ce143427780330b56160c6c590d5024a00dc8438e8708be38ac3ca84270f1e1d1433090d723e60e9c0fe8db10eaa416c47287c90ed22b645378e291415326e0ec8226991f18b4641450d8b56049427780330a1926261a28d82921b13bc286d20124c9049e2d58ba71cd100de01b803309de16ac83f4037806e00cc093446b87aa478a093c4ef0b5639a42c191a9093a473a02bc67d159100de2d584ef006616140a385dd024a41fc48640338f1e00cc56d92370f1e00cc61a812500ae109c01b846b22f900660d4830b003100de3c78033186a) (q (ReplayFast.packedGroup 6 0x1e1c0f982e701ce27f24aac1391f7a19dc33c875511b21f1c26e880d11b62dec5d488e50f922cbc5ee89cb150a283412383a71e760b840f281f10c9a149c07389ef00763dfc19f89551451091e5738139006e26a4388824693fb2a145068ae713de00ec12383a71a5e28a419f9220848f2b9c4d4878d0e5e091a4e3c79114e125561248e0e8dc71e4456045fb806615a63c88a9684db05041368f2489bb10fc2b4446183e60ec4170426d828211840a0826d0ce22a8a136c719028209b4158839115ce19c43458b4d15da29b451f8a090eaa076c471804905a62f44058833f003227aa136c14104da19c4536426d82822bac01b875511c2236459784dd0bf604d43e38a0111b62dec5d4863511ca1f2446788c317ba1c6409c85730ce21a243458af7147e2a045048e67101a255425687b50dc626a41d38d2f0492271c14881e704da184c1ba84fd082611e434c86b30ee619240ec8910938f270c3aa88e31162238446788db17ba2c4c70788911d0637dc10286b70e460fbc30d49a98f6a1e34833891122f63d2a371c4ad1412270c5d48719006e1b6c371878d16260e9c4d4824913d637dc01d84fd1e62104c60189bd098611b24aac711038a020a3dac72f1ee117ee38c803315e1137638c814115cd07160a683d70f1a1cc49158d8882831e543c881c52222071481c81c50bf61ed40a084dd0c5a2c1409c8b6920a201d44fe41418f6a13740e287910066050454a89391306271c55f8aa514b2289c95389ed245e24f63a28b0903fa22cc7da8b2482831ed426e81c5006e04e44aa807d02821a2c49e49558e8a27f43868fcf1166106a49ec76913f122ce0fe8fda8f6b137409c80370f6a0c8c18b832112aa0f6c3c8900b127a3e2445989c092ab0bfc3a2878d0e1a44b44aa82af1f1e0bdc07b89d692ab36c457989d88f6b00cc26e81c502721d5446d88d917ba1f1c3da8d2907b6231489b8a010ed22afc5528ac912aa289c7c7922c92ab271c49c8955254e282c4f68af383fa3ed2500c029004a149c4b747b5806613740e280370f221d14386878d074e416c89b87b5127a22ce7c4923500f241447a247b58eaa23943e491c5095a236c5ee8b7b22121da449c89831592289c92e8f3b039a37fc124923123ad13760e287912222137456d81c5246d1c763f287b501d2016226ec1c509ba00dc09c87910e8a47cc4fe88b315e61c745004af3828228063b4922e93fb18b43a29128916704e40e280370e8a47cc64984dd11661fdc38ec62d140e249438e8bfe916705043fbc68b13f105063168a0717fe05045d38d8723dd1c760a08ba68c531d147ed44dd838a1e4488881c509ba40e22b4c5cd0a4113760e2871c850742f451e41c5806e04e40e282dd02760f4c15a870d09ba053410941c5806e1e443a28139006607141d383d7050618b43c3806f1f9e404c459834d0ad218a420d8a9715822a9c5388a43145226a44f7462995861fdc54c4569808215a478681bb0b6205ac2ee810b0c5122ce828916c88371a2434589fc850707141eb879102720a0c386800b08350a0e3c881c507ae22cc14190190f2207141eb88b3127a0a0e3a28139006e00cc6dc8071088e1cd41418c02926b2a6449a8a9691671e4439544df89be2a5a3fbcaa914e6291451589a913e107163a280370f1a1c344598735038a1fdc813917b12211fde45984f70e8a00dc3c6879102721fdc20d4981a03224f64c08ec7141d22ce3a280370f1a1c3444e8f590e8a00dc3c6870d113a1e4409c927308371c3420d41c58e8a00dc3c6870d0f221cac0e287f7829a4492395c1c115be0d5e56586831509070649a8ed7150d04e63c7813903822aa41ab870b1a8a1cac31786c1207d1cae01b879106ae1cac573435783820d5c81c45f98ce62a1a1abc037038204e47c18aa909e601fc13dc89d1165070601b879104f607043fb8ae6850730944de8357187611a20e0c0370f2209ec3858c670506070403b427b84f644442fc8f2504f617e4230c67108c117e62fc874709e609ec03f803718ce1c3c1438cd916e211247ed9111126b19f486147d3949619fc52a45f984f604e43e9427b806e3e0c03f85f902721e4413d80370a5a3e0c09c8aa300fe17e627985f8922b00ec91048e992120764030480d8ba23d523c0c30d15e517ee92f8a4882731e4401b85fb0f021fdc09c91108fef01ec03f870b0c5e1b046b890db220a411c93841398066147409c85fb0dc20baa2fdc3d5006e37c42fd42478fee34143388679048e28323fbcad30d121a2c5408247141117ee1ea8f8300fe17ea3c0c13915cd17ee3c687310bf3227403b43798f1a1cbc3988e7e86af26f47eb4247940e409a09cc0370e8a319c38787910f2a0a1c7ed813914d629cc119c67d14e104e6387803718ce14b42fc82830f2208cc3c0813914ba01dc81b81c189ee17ea09cc7450e1e0a1c7ed83d9074e09942b98077012a20c42e685d1061a1d5446d88d911ca2dec4068b2f0f8e1f245d48eb51e7647143ef87e5102604e482c82e1048e31ac0e087d8848f0de41f8824706ad07063ef87f70eaa236c5ee8b7b009616646158e27017a070462148c58cfa29523c0c03718ce0f6414387910e1e1d147ed87810a5a29743b4872b15b51e063c0883194861f8e33e8a3c8f031c3c186875511b21f1c29084330cc108ce01b8c670506) (ReplayFast.packedGroup 6 0x4ea08fc3bb0f2a04840038747006e0a6c107811e853733841ee8d44823f1e5409080070e8e00dc03e84f3027200cc23c8b710a6a037408f855119e243d4789808f1842177410989110b5e0e9c8fe91cb11b2238c5978bd105d5047e003803709e61d1c09083bb08f214d45b8813908861e543c8829b023a047c6e882a888f313cc2618c0288871d1c225870d1fd10eee3c883bb15cd10468f08cf085371d1c019857105350eee09080070272112c1dd8fab1fa50eee00380370e8e04842258b7101ba1e5477183a7006601f48f982bb020a3c4c0478cd12396177446c88e3122216bc5978bd123fa0bae17582e316d50bae6248a348577112c5b880f500f1062e5948a548243048401b8139000e13cc3a3829105d6062c0ca8c4d16e214e4488844f08be49d41dd418b806e04e40038121031613cc3a38291006635143ca8357077618bc74f92cd18ee19046a18379084a436491d8c55057616c407f90a887770bac8ee43b7a1e610421bcc0f91e310d5e34d8e7c85d700dc09c80070242062c3c884f30e8e0a440198fef0e0618c403783cd032a31345b8858d0b5e1db4224842b213e487c575875511b62dec49a81c1150a2ca456542e783820d5a0a5c2dd1291048609c8007006e1d1c09084f3052233645b18b71029600c2148c00b18a9062e3a384f31e8608f41c98f3718a90486003803709e622743a38c54800f04e4019800705220b9c17587450e0618c40908483244e110c3588adf0302199c2238a870cfe1252090c007052200dc01982e705d62b0c09c863106f229cc0378a451fde462c0c8818b0e061d1452e8aa900662a641dd8481092a04841db8a2a8243427c004857b1256240c0bb80b1019a04821dbca4514e618c45748479076d12568478acc88f30ddc5ee82c3139e262c23b858d23090ede42283b688ef2dec5ee8d9309f9110e24186310886489c0c0865e86f31d147f78703181d0b9e00382e706f218bc3608d7886f31e44573800705ce1c2401b829109060de43189227082f31ec3584411951e298c50d8e5b13c50fbe0e392d086cf19f455042e7800e00dc3c8829102720b9c3ca806f06ce18bc9668e9f160a071c3fa8a6d14ae47dc51283eda3561d521b3c007006e1e4409c82e715ce01be3a48fef0e0618c41ed806e85cf001c01b8791052200cc09c83670e060fb43ca862f0d824b3474f8c770c822bac20984250eaa0b9c46d8b7b15e213f42c690fd24750fb6003879112d20d9e148800702720d9c8ee862f211d0d9e1488007027218c4847800706ce0e9c3c888310f2a1e4492286310e8a0c343aa88d9165e33d21ddd03d0af6162a1dbc3ed1a110d9e00380370f220a4409c8fef0f1a1cbc39882e7220e16c467b88ed1d3e2b9a173c00b0fea020a0e2c36705ce462c1eb83b703890b9e38482e6876f0d7c03a86a317f50a4601b800706ce0edc148862f0f0e0d7e473835e876f00dc003836705221e3431786c106b61aac8e68e4686cf1cc43998f430f0635aa148c037000e1e4409c829115cd0b9e241905120a63d0c3b6823d0d590a463a28fef0e0618c41eb836700dd09de52183071451091e3ee87d90f7a1c740748edc83e71d241ed800b258d05060ed8648800f1e540a08139006e00cc00381f315aa0bac3c8813b04da2b7c263867515ce283c60190670e6a281a0f9c1f30f2244440f9800702821e447de83d30cf2091c506426f82761e4438841f3828207cc370424f83b635cc88a41f3800e05043388719027200dc09d871107a607ca11ac251048507ce38c868b15ce26a45044007849e001c3c88ade800f0504019824f05d629145398139006e1c64136800715d20c2c1848a2b13e2283c158839120ae030c03c4007806e04e40a0824f00660bac38c826d15522b545228a7315b62b0c0038807108a215c4498675141e07cc51582b1072209ba0f9cadb15aa19cc5438675141e2b0c0198a99101a00dc09c871904da12b453989cf1316250411a888f1a4e21046fe8ae7082227c401d8277074e34bc58b824903e63a0c5898df70fb61adc20b8477092909de3da878d09961304833846d122245ec7ff9170846b20342568719006e399c57389a9074e34bc43e81f303e203a470f829506fa0fc2003c71900660bac56a8a7315522b0c0038a2b05620e4411a889b0fda19d4507826f95ce076c02482d301620cfc00c89f0846b28ac1c882b10e3200cc56a8a73158619d45738a0f03b6012416980b1067e27c406b80e700322ee42938805074e193490b41c383b60cfc1694007895a1c6401982eb15aa29cc5548a991586273c4c58941027200dc2b986750ce62b9c2088a0f150e27c44d4803b074e001c44d884d18a20b9a003c6730cd22dec7338bdd0e32203417388491096211c45888590492001c0f981f10c9a0edc70f400797ba092445e88cf16f61b74328843d03860a4413b86130d2e09bc11a8e2d000e13f20e1cb7b1cce230c5ee86dd16263a0c3ed8df70d6e38b427e861b0e4624ec23c83ef0d32070c16042e796f6399c5ee8d2f162e07940f981f10006387c122837d055a0eec160426d8e2207148c5424f84da093c3c88ad8849f09b47c8826d05ce1e4412742e784da0b9c3c88a4285cf09b4173830d138d0b9e01b814104da3ef42fd86e30eaa236459787c7140219e433b879114e228341238955074e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a6c3a080db14be0ddc4108839165e2cfc06e8bdb19cd115e5168a7513e62a6c4c789450c1a06a42c78fc321362dfc4478b7b0f46172c42087c911562b846fe851f18ae4a721b0ce0518be15842a78d1715362b145558b4f15710156570860d0f66183428e8ad700aa16ac2778e73259d049e09380dd145a297c3d38a7506ee27cc3068d17153645d45ee88570f46339c53a831503522b8470183f7074e0a5c17981fd1421049e5168a5f0f4e29d41bb8127153616ac27787a315c20d847398a8908ae04443a18e190e7618b480f4361945a297c3d38a7506ee049c1b08457955630445fe4361945a297c53a837713e60c540d48fbf14ea28b452f8377024e2a6c1b08e871ec634c42ad842c86c328b452f8a7506ee04443a18127153616ac2778e871ec61dcc2ad809324f1049e53a89f3176e45d2088ca4714be28b428e8377075211f201cca4714ea27cc18581a901ce183428e89d3131e1e8c57081270222297c6358bbb1096211c2e685d117a21fac42c81150a4e147c77e87e90fa2115c01c41118f462b844f981a90722036c2d5877306c215ec1a0875d14223a1c77e80b110b22024088457b85620b5470a80d304be01821b0c0db072216ac3b984ef13e6129c2bd8518824f1e8c1d38e1b056235345dc839101b6051c2d584ef024e0d843b98583120609544c886d91182129c169875d0a2517e62c78cd48af702c42bd81111d7e1d6a2bdcab901b6032c45344ad8e4a1dca24ac1f7104a20a43dc806d0b9a10ec290447d945a43e44f9884710b236121eec00714a10eee3c2878703350d5e28781651c9e240c93e42df8b5616d452885c914a50aee3168d7e84f70b7c1dd827b0f5a0f7415d827b000e41dc344868b0ce211f4256839b0af60d5c50481db06723fdc16980a110f50d5e1cd800706ae26448b785f90eaa236459787c7209e1d8424a45f98c5a0e6c17f83110bf2275c8b48201242a197a2fcc62d07362df46a48ff7140e34846da8739219915ee1cd86890ce2106c5408b7d1a92076c7fb862d1b6a4b0450390cc895b19c4345868908fa408c8ed8761144e0c1c3aa88d9165e1f1c827838b092911f60038ad7142218b423e8339255111f60038a8920c21d5446c8b2f0f8e11f21abc62d06ad12562e180070c5a0d5c4c88aa522de1484219865d0cc21ccc0f28cb905c218241d38fff06d911f60038add0b8618b41ab8991155645bc29084330cba198439981e505c20e9c3b48a5f071632e41b68fff0c110d5e003835688232034555417f82fe05f417143dd857609ec20883dd08f319c481143dd8c5a11e434490ed09de11f43aa88db17ba1d8451383dd150511f61838311231e27642ae8fca88f316ac1cd8bb30ee610a431f9079055510462088007088719c456b4411800e0aec13d862d08224184516868915122e341ee44118b5613bc003839b17661dcc6da8ff3174e18fc7f8814721990f7631684270c8a3a2c7b143bb95b2001c1bcc76115c109ee13d82df800e405a13dc27b0b86001c16f8ae115a6290c58688f317922c3a16fc27b0b86001c3388a3f15ae29b447e8b0c84f7001c13d800705be3a5a1abc5f30e96112484242df8576001c3d986210c46187c2f085e30bce0b7c80b85c315d61a2c344835706f223cc3b08a4114de2a9408f8a0b193e1d5436d88d9194e48621bccaeb11b90d5e2e1800715562844544875511b21f1c29090f70866237a15dc00704f6001c15d917e8537001c14d904f000e0bae3b48a5e857719f480b429ba09e2b7213dd04315c109be18589f084db07743214231938225c430e41c58e1648fa037cfef07b201ba09cc9dd1e12285208fc00b113d03d64fd832513bd001e3c98006806f18b47f640338e5e190a003c78f023e03d40198007038a1e4456f80370906336c222823122e500de0e280f5023e2b0c003874709e604e401b8033231609b4081806f07b62dc429c8d4506ae47743178c7708be1902136ca5d148a462c0198a990e8e13cc3ca8a73075209b49668c7714560de470e89f084db47748c5879115be3fbc3818631032a12545b88449046319fc54341c5823e2b6c91b80f5823e2b0c0038139006e03d41e9813b00662a6427981c50f2a29cc11884c70996160c2c58b710b1a244406e80fb13e2035c85189b5145508c615a813b231609bc107c65904d503d608f8a4500662a645618007027200dc0e2879514e61e44107823108f22dc406e826d08fa131c76a91cf21ea351479b814f01ea0e9c12189f123fa28ac43e8c5d124509b6279874708862b5423c807d15be162c0a78cf10bf108c600384f3006e04e408f81c504f5083e0e28adb159a1d1c2798adf0d6a083c5b8823104da19fc2088a8684db462c06e879514e629140198a9909e63b8c15d83a713e2023c668830b0b16161423e891123fa28ac4918843100908c606e879514e600cc54c84f307ae2d540a680f90db6162c2c28bb913e211d43b88a2b06de248c118880711861a62107cadf038a083c136867f088a2a1a107c4f3089649cc8c541218d9e1cb208fc121000e13cc01b83bb023e083c670829b090618bc73f429b806e001c090811f041e01f43a38139053630347d5847d239d0a6e01b800702420eec08f820f0f2a0a6c2798791006611142618583165a0aa214dc07d0e8e13cc22589d108fa3032107c4f31e96) (q (ReplayFast.packedGroup 6 0x218e423885907e913962da85148463002c01589710eaa0bfc272807304620c8418b808310c638f4335822b03b649a2272c2ff001600ac4b884e5010619c433c919d1726218a272c2ff001600ac4e08971161a218c5c9822b001a139448c8e3d060e14f44644b0d8016378c1878e3d11921d34863423180161d5457f8321062e23243a68230960b002c7cf876510be0f943b1900910a52c0e3b18f9e95e715542da8e2e95d31cbc005876510be2bac574874b23bd2bae02d823d19ed2ba6398800b0c061d8c7a1885281bf18343018007001600c406f90ad01b641d206fc00b10e2183430180071f3e01cc6cd83b50b86462c186875511b22dcc3be80df15030234372874b0105037e0038f9f0ec2047c00580df233929f60038f9f00e6366c1da83e50ec241d43be811f0db618bc4738d711daa391a009c013076a0fcc1fa824b0a3e136c30c8a7d0c35282631886f30d7d27f62a484490a6d279e1578d208d4f1e3c35349e38e9614cc0cb90808d4f2a2450c8a6109f218344f086a701b629ec2c785c91e39275e26d841d1bb2186a4e8ccb50cc5271e0fe874b0c5a31b485249b58e661cc40698de69353291c55589f314ea2eec52f49a58162034427f8a9a93333bbc28a498d936e001c4e949698b9e17145238007147125563b18a4692931d04585493b915a22dc64848dfa49e29ba46ecc6f0d51230e0d48dd90c2d229e6fa89c0913f29a451d89e718d6294a44ed07323e920861b8836b03223e123e2ce1b1b1a434a349ca39076a299a319cd8d05c1143e58a8116897f141c2879088830f1294030410582da061c0dd40ff9476172451c40d58a8a13b43a0878f0f4a1d7c4858b79066a03fc44e810501aa16f42d58771097e1cdc318842d0a2e43d48688bcf0896181c65c8e96897f151427687410e7610b428b80a11f710356082890b0f1e15143a0875f066a1e9407f889d007e2de43d387a309da384464a8e3f11fa12fc319844b085a017402f80d51d6e0284303807b055a2efc114463389da14ec29a8197118512fe659842c820b15143a080ff09da18cc3168429020a325434981d9097e0182349c62d09da190c5d384bf8192251a082c9430eda35ea07fc5450e821d7c19a890b0f4e1e3c0828633084e227c07f8c9511ba334207fc08f09da250c3b8876d03b2190c74f89470e6e03fc74b8687097d18ce70889430eda2632082c5450e821d7c19a82ff16f2242c3d287a70f1e1e8c27681051c22145c81d8fb90b7a250c0588e4f0142434439d8c6f0c66459c46f8a75158a27cc5168a4714be06a41bb8e011889041648587410a8a2de43af833505fe1e8c08288a70e822d74222878f179e1e94349860703260f7c21187a70f8a205e76a87f506d91f1645388df179e064c276874115c229d45628a2d14be386c4108377102e3e4c3e288588d27229c21187a50f4e1e3c2a284ed0e823a1c47e85f70162393c6da869311be2b8453a8ac5145a297c70d83771c02205a46fc765166521f646f8a3a8d271a4c76a91bf0d0e0f92082c5450e821d7c19a8b791216041474385ab1ce2065c668410592161d042a28b790ebe0cd417f87a3020a16fc87a8c94820b229c21181050e82310404787a70f1e018449d8eb701fe029c005887d0ee21a1c17d493b8a8a13b45a2487d8e8203743c787a50f4e029c77b8dad10a9041606e878f0f4a1e9c2a284ed0e82170c0cb8cd1020a181c28a807f0ee20f94676885518ea23cc47c88470f9221f468188df9426276c5188e5d145d21565708a75158a28b45238a5f1c362cfc42a8816914f151445388df113d21f65108a6914760ed443e49358ec21d8c559492b9b5a36ec52f48fd9d0e16ac72c489f8a8a13b43a0889e91bf151427688c311bb01f40cb844f19e5230e66888c18a2a16f421648a789da1d0428b8fb9013a227e7678bce913b36445b28cdd013a03fc74386071b46133410e8fd890f7157c278919090932b3c424868315c521263d184530e41210e3808ab89053077403048218ab61cec7b48a2d1c32297c3d2875f0f4e1e8c56282ff14ea386c5708377102e216441e82c301623a1c6de481794ea0ddc72d8ddf253227ca3fac2b905950b1e0e382c68fa320f44108a9a8f7b0df418a8c57058e02e454d8c5f1756291a3dac77307361eca3c1ceed15591c963b18ab48033205c62e80188e3b163c2e28ad319422a1494c873d0dc11c46211851a8dc718c48ae46e18ec62b8236ecead03fa14f408e8f7e8d9f107461e46b7832e180a32bd19323010f362808a9a826308b411582a303c503c63168bf116120f244bc402f80760d1414f869707fa08b44cc897102620f0c1e6855d11da03c40f1862d005e10c60308ba71a7503c602d81d9086211b432b865b247900be0178345018203c234bc697068a1ad660582b305551a66548866b15251a5e06182aa8c07180c0038608853f07ec14f822c8c9b424c2128b7c881301fc03d829f045a014420440f181e206bc6ad408191b623644718b7b0f8e22c427e86f50c2a104c04046238cfa2b8230fc4f1114d18762ad8d108267034c1a1855f1a9e04ca309c60d1556369c67f45fb8ba23ab468b45d1866a0d1c2fd80db1c3629d41a08a2d148e2a6c1a489f314be0ddc4d285d1155517ee1a08335148e0d241a382ff1572115c3d28ac48ba328b45238a7513e6) (ReplayFast.packedGroup 6 0x36c27782290bba3c548d4888b1b69135e0a982b107222ee404f90a30f5d097e6d382b104be0d9419682d509ae24021b2c36509c5097e15884f101961f2c16a87af065a1d7402f825f04a247f428a8821029216341f2807f090a1ab4901876113da335452044d789ae138e3b18aac89af0ac43b189e515621edc51c832d05e23e2416982d5236a3cb21b0cda709ae138c54d8ac515720d842c78c0089c71c9437286690efa2a4455d8aaf11ee22c45a744d7954e19a455044959d76100e6d3878306ca291c54d8ab90bf227ca1b2c36507cf1d8c51c43658f6e1d8c4f2435f8efa1d8c3728ab486b7097c0f042cb926a2ae4156c76715b90aae56b876315610a462898515094e1992118c007045316ac06d41ed85620e441a182d50186054e03c807700ea17d2041c2b10722020a08fc4ff1519006e3d3878f14ea006c006408382a6353200dc3910f4e1e3c53a801b0562020c1a082d501962342041c7a70f1e29d400d80830eba257446840838b5639a43d3878f14ea3a1c069890320d100ae2a2844919ba00866d18a048037194c006c76314cd002e4b8800d1f3e002c018811f1232020a006c00b0036138c2fa918b004201cc3d5868b001900863ba811f0106002c018897107d22bbc318822924d21b0401086db1066259435583e50e661d8c4298e9f200240244764021845249a457785f52316006c271832103da23645b983e900161d94015876310be008442980e51dce3a7c0ef85a50726391a114c5f52316006c34284e283db17d43aa918a82ff0c3c0f6854c823f006c27185f50cf2462a06fc05f03bd02fe3168662812f096c156408d81d2125200dc01b1f3e002c3c88b0f0019006e00580bf001a025c464894711b22dcc0468ee7003600c44e0897101be1d8408f883301061b9401587650b861d8c42f88531c7205fc6b58fc9213105fe2d2877507c6002c01889711066020c372802b0b860d6c3b989030d9221a206fc00b017e025c46487750e2a1d348a940bf811a1ea47734097811a3b9c04b8083017e1ea48ce40bf8bea19c48c540978036251c46c8b73011a3b9c04b877505ba0f943ba800b006225c433091530db61c4c39887330e961d940158f8b10be170c2ec8d6b2132214a04bc00b006225c405f8aee811b17d48c58231012e1b6c00d877500161d8c3b08853023e08a416e808d0e66400c582408d91b22cbc04b8779003601cc2fa918b04520c3417082dd0ec2047c005876310a605fc3e38b73006225c4046919d017e020c53e864f01be14841b28f8a84531d8408f800b0ec6214c04b87790eea006c039817f20ea23943e488e311621b6c306803112e2232471c883301061b948ce86bb04524b1c17f83331a6a06a41fa86050c3108a639787310e9e2bac3018f4282ff1ddc04bc01b004217d48c58073005623cc5e48aff0bea462c00d80730eea270400588c9012e248471c853d010619ac9348c071c7a04c61c892aa812f17d461b918a805701cc3ba89c112e2002c83a877d0ec61d841d383b510a6047c4648e3920123f2417e805d0d8e16bc240872f22ca2cfa010c7750016170c2e785c91f16214c27982910e661d3c1f287650ec2217c8dd811e8037002c15585f52316002c71e8021060e006c46440218f3e3e7c005876510be0e2c005879f1f3e2c0c010876510be214c0158097023e17d48c5879f1f3e1d5446c8b730036366c59788db17ba002c0bf8b390efa3e2c2e184f31e860a8c8ad813082ff006c2fa83a702fe402439b835f028e2cfa0bfc6c7176904c611488d6812f1e7c3b08f9e80571e7c7cf801b1b361de42fa918b0eaa2364597800b16723e2c3d58a810019008671e85f523161d5400d8d9b0016236c5ee802b138225c469a8021068a0dd416082c3038e02c411284030251006e3cf8f9f0016135c00d402180160b2c69a83451c7a2c0c429879f1f3e00ac4b880210eca217c1b5896d1222090c72381308043002c3d68ee70bea462c3cf8f9f0eaa238c45888d9165e2dcc1d380210baa05fc3be87610c2e1b6c08f858d0f56391c006887115d20232010c2dd0f3e0f9c1d3800b1606214c3d68ee70bea462c7cf875511b22dcc3b0811f00421df42e185cf1f1613cc62a8f430e5e1d2c57587ab0e2900863cf8f9f0bea462c3aa88d9165e0b8469a834500161f1c46d8bdd0062213c015802112e21b6c3bb8b2d012e1484327866101052cb63cf8f9f001600ac4b886e71726467204bc2e31c12025c16281c7045525b6151825104490b2e69a834500162c0c42985f523161e7c7cf875511b62f7439b82cb12da2cb40a38aef167f239c8fc42cb80160b2c46b83fd04512cb669a834500162c0c42985f5003625b41afc36f0e721cdc3d5835f04f6239c6b0877286bf1ccc39c873706be2d8a581cb030f3f2c3c3cf919c9623163c5bf4b0f8bea462c005803112e219f43389269010618b43a28662928f17d4118918a8453002c0158971045a08a417f8339068a071c71e8cad1a6917d62fa87a51dcd17d63c785f50c1a180c7cf800b0f46251c39f9152928f002c3b187610eca214c08f885f24ee345a48cc007082a26e43b3811e8beb24642a791c300161e8c00685f50ce6020a2fac9190a9e002c3a087a3006217d479049198f1e1d04005894709e62462586c58f1297171466a4919960626e230ec61d1295))) (q (ReplayFast.packedGroup 6 0x16de06985b70a291a96316864fa2424202319cb0700e9030e06180748bf31dac52645e587860daa27bc3c3001513ae3448a88892f0acc03a447d89ee01d2226c53f0a7211242b8421f8332309a10dc62d1a41081655781e78cfa2ad20bac075019613c428c408d8e9a3e6c7c7407985aa01de065807580ea01e403b800a8103146c28c84ed0add00c63d485f5148e1bcc3188ae30f561aec53a86ab0d520c3404086a50a9619748398031001602340ba805f0bf2060410d82b90e763e640f3844c82eb1aec31886f30d561aa4040854b0cba1a94839800b011a07942fa8a4715c61eac53a830d00c22bac5988a5e811b00c4318805d00b604f4637818121e216c42758585057232e2040c6310d761bcc35487ab14ea1ea42fa8ae301022a24604872d1eda0a3c152808d00ba05d45168c0711ca1f2423e8ed50ee605a471883e500fa08120bac05d0e6600248e0817502e6087c90a420580ba1ccc3988a750d76301c46d88e516f61f2423e8ed5197208147a18acf126e39b223eca7514be1f148eb420580ba3b543b9858d0b7e193a046c6bb0de61ea431886a90102302439682a515122b8c0308d710d062b3a040c7a90e962aac2fa8a4715c61eac53a830d0d7618c437986ab158a192c040808d13e600ec0f382a515d609443e28b9d0bc9079e55586bb0d522b8c0308ffd0932125c6d38dd708d90236571830d0d761aac046877304a63ff455c8ec301c502360d486bb0d52163424d8061054a2bac3968a5f09a231ac7b7861a81032aac5238a75061a2b1402d808113e6039c04687731222369c762408d80ba29d41ba83a31daa1f1423e408180b601745558a4714ea0c34562820913a6263c4a2803b0d8628b460388db11b223945ee8b2f0f8e1f2462880810ee60dd476a8a5f0c6631a40f38205011902065558ac50b1a250c4888a9b1572369c04046c380ba002490946a38d462b8a35ecacf0d471a0c544464f96522a6a2fcc6f30c621af439684970d5106d60da8563131117d63a681fd0a950da65558d5506d243da2a6c6ff0dfa002a2a5c6311da514163b2876b1556001c54e44e38c622c7a26bcaaf0d02280a0a8c5e502a1133e642878c894313bc3a08e11192a1cec71f90cd200e162224ac32b1c69105e3658924880703442ac84e487bf35dc8f343db865247444a18e6886cb1d943b5836394ea0d860038a6685531ee4205850084c30f641ed8b1d0015097e19f803b1f8a488439982b32149063601d8ded01f632740c689ac83db1d2c45989c703fa2c244bc819521b20be20a9c00702a61aac3548c7b00be31ba0a9c0070d861b146378416823f009401382e512b504261ed800a8037006c27881528037192c00d80cb02a50296253851280373c0c00682d51d0e145471285bf02a6474c03e8155021100361c882b10f4a1e9c3c787a302a6003432580a509ae006c27880cb04be0b543d7832d1c4a1d7402f851704c210b40a491d3015301fc1f2401b814a135c1d3801b001a192c27181530f461e3c3d387a503da0ac41c883630162035c05180c7013a0dc434383df06ca01844818e690b1a126c25080a90e761a8c08f82a907ca01f465c8fe70a72153c22742a9872207b43d2878f0f46054c271800d014a006c26b83a706c602c4051809d01ae0f7c06389031cd21634158837106ca018424d84a10c9602a439d86a3023e1474196926716f232c41b087210552172455a89e5151a2abc53d81a913ad0d8655d866d0a950aa61af88f311ee349c45882a9158219a455d42a98c2a185c5e981a90a0a27a420e89e0823f192c0548da70c023aec20188bb16a6499c5d881e516f2133c2b5843306c21484449889716f622f4328871b0dc2047a054c7430e821252052c00d0c96138c0a987a30f1e1e9c3d281ed05620e44444854d007a0294154868719920f7c72386c10c5e02a447d90bb0eae17d2054c8890406028c05482d516a61d742fac3e50c8201f48e98c188553138c2a687a503da003432583910562222401e81530f46050c04f8ba705aa39a43ae85c10942129423982a8814b07b41c882b1111200f42a684e302a61e943a084f50e7623ec1ef8143014a027c5d382d5009239a43ae863d0b8212842398ecc87bf0ac41c8837121ce016c1b2400d89c6054c3c782b1001a1d0427a873b07be18b415543df801a1d04158815309ea1cec271878f0f4a07b41c8801b04be0d8c05880d7018e0dc41b290e7120618c473489eb15ae2a4c55e8ab10b1a06a42e48f1a86cb017c12a85c11cd10d8e27187a505620e443d7805f00b61704055425f89ae054c27a874109c61e3c3d387a505620e4406587cb0a8a03541ef913b236a0f941b8807f014a3c8a006c4e30f1e3aec3d2878f09c6369c0a987a703da0ac41c8825f06c615341b2800c8a9b054c158839109e2032c3e582d503ba1d744a1851486cb0e4415881ed0f4a1e9c3c7815309c6369c12f83630a9a0b4c16a81dd01ae028c87388fb0e860d922a6c391056207b43d287a70f1e054c2718da704be0d8c196836486c72b1455c8a7513e62b5c316854d160e2a6c051858f05aa33541968a4684bf1e943c784e31b4e054c3d381ed05620e4400d84d704be2b1455c89f30352153454d858f19aa185c52388ad065a349c1b1454d89e2032c16a832d0eba291c28a858d19a9138e0a9878f0f4e) (q (ReplayFast.packedGroup 6 0x41cc49b47cb88ce32f23dec0cd06560b523dcc0071931031e063807484db1b5c13645ef88ba20ba113c5ef044d1ebe06b82d48d47133430145f190520b4a07fc5f10c5e194c76a84851c8e131c07f91968be318bc35792a311fe3b5407f8e4685d718c463b8e9f0d82003476a86410ee641c407f8e6a844f17c400541018dee1a1a079c4c9032e002a046c1fd1c321d3407982fd011a027417f8335005a03f47ca866108662b8c0808aab01ba3daa079c3a71c32023404e833515c60cbc53a833313e628b42fa81fd01e637d4113800b079e297c1bb87ae844f2b741e882ea81e72b3c0468e19013a0cd4351409d83fa2d2c29e81951f2a00b4330810101e602747bc803f2246078c115409d83fa19846fa800b0542207411384651b7e1cb2046ce1903fa0ca47c48f8f0f460e9c0ca8ae31f2a00b433080f3013a27cc16a83750f722e4c0468447007d1ee653a87af923e1ea4562479f86663eba3c1c63d0a31032631a86952366032431782bd0c8210a43ac85ab20fa3a1a3bbc68d15c103263bb862f0f061904321842903b2018403a80c90b7e14523c1c6350d2a46ca3bcc55b23291dde52f84ef1b791d6631786410c864a8c47f8721926e131c355461f8eb22b3c30f86f991f61bde15c80748dc31bdc37c800a8d4f119c15d40a980fa02a2309c2b106e113d635584c70d5d119e27a8074881b0f3c70541278abe0d0c068812e823701f403f83e281b7345c30980558b1e2ae200dd02100331e9406d8a9b01aa317c2ad87a30f4e006473c875f0e62006c01d86e123c9006e06d8a9b003239e400d8a2d0f4e29d43d18ae118be291c06a8aab0f4a2b144f980550235006600d8a2d01b62a6c62f8a470ab61e9c53a83010f462b8406a8aab0f4a2b141a4875913e6039c42a811b20763a1c21180b11c9e00641d3881682372b140d48aab01ce0c044c789451572369c0718cd51126226c45b859317ba21343e488ad1dba31443de919e81b7006c51687a5158a13e406d833506920d1c2e88a4713e629d42a780b91556006407387c5190e194c6d340db89f2006c3d28ac50236345c06d8637024d046e658801b0f4a369c23380398f4e29d200dc34119621e943d18039153639e48c18c5f0ab62b5c398873300361dc45e5800880731e9456287a7068232c4555800d09f210346d3811b0c6e0de401c440d868213e43d3800d14be103427c8d171b79119e27c83e908ce345c55c8cb1155628b43d28ac50b1e1a9c94c87430f46291c180871d01ba1494449889b116e1d9c42688ad15ba0b8c30b83eb0ef11c762b3803b1aae26b4370c07d23a51a9e55c8ac50b1e13e484d446789f218dc3d28ac5081a426c2c78ab901b6049a206c637196200344d483798f4644e439f82af1f123e3c0fe8933032a075c1f1820d0516119c33042ab963614f20fac2b919a503fe329800d0f1e0aac329878306f207d4329878f0f461e9c006858d081a1a9c07f87210ca6163400687a70f4607d41bc840d0f1e1d8c35346dd9f020db2353ca7515722b844f983151f86115c5bd8a4711560cd46758cb10d4d03fe2e48ab513ca02e42e48a67062a06a44b989290baa1d0436e8a7b0a9e3c5c07f86931c060dfc1be84ff111e2dec3e488ab0a3e4a7236ecceb1dfe22b2206c90b03e90de6329878f1a7d07d6329878f0f4e00342c68da703ea426c6a08da70ec61c820fac6530f1e00340fa82ab98a6287a0fac3490f1e10340fa8637212e194c3c78da70eda1e8c2c6878306f20aac316876714f612ce33f8aae86f31b8455a42ab896632ac4568d270cfe13f43b08b5683eb0de420686530ee21e3c3d187a70b1a1e0c15592990e6607d2155c69509661ddc15544b3896629ea246c37106d606441f241f5869200ec2b381f500fa01fc1f28f0d24920db20fac1f51db50de620686530f1e1e8c3d3858d0e860ad44d892990dba369c38e848d06f11c763b38a9c891b1e0c246871b8ec22b5a246ccff0ec22a22206c6530f1e369c3d187a70b1a10343a182b513624a6424686dd0e36194c94c876d0f462ad45608aa715b21c74565862f1832190236ec3490db91c6e6d382ab1d761c6c5568cff14f51c6e7768cff09671d8c544448d952e2a5438d86e315251036329878f1a7e194c3c7840d12aa28e2206c6530b1a1e9c3d1878f0f060d246d3876d081a24a44db8a67156a2a7455c8ab3060235b41da848d16f62f7427e8413096623cc47b88f9108e22dc45887c90a422f1c6558d150c2a092425792811f461082259c349076a12345bd835f156218dc318864114f62ca4557448d956a22ac4788cab06be29ec31b8ab0881b194c2c687a30f1e1e0c6d3840d112622ac75c85250c2e03740ce8d570ec63332206c78f1d721e9c3c7840d0ec629d2206c3550ca616343d1878f0f062dec27e84131cce38b45d4881b1b4e1db43b189d315c22b743bc837d081a15d4246813710261efc6db8cbf159d12362088ae520691036246840d0fb221e423d84d5096633f45a7477993a6263c1808b7b09fe2f7423b8bab24c22b3a3bbc7770ec21c9455947778c262b82392c76315b91c8650f8a67155a3c744f243d587ae0f5400545ff8bfe002a38dca77151a2a3c5458d2d15ca30ba38ac0c900e91bf631683190c86129c720442f9efe01ec21744f189e201d2362c18902ed1b0e80289e3216d) (ReplayFast.packedGroup 6 0x1e8c59942d185a2277212cc76314bd07a63c78a5f1b5a345c0f487a70abe06241a4801b120216ac81d8e87228608a41d282591d3e08bc01d8e3e83d307a468b48699b5a297a3dac6310535189e313829b853621a2313c8c50f5a36b43d28a5d0c4e28543da92cd14a9189e5248763062e189a3dac7a50f6a2972462c79314bd189e3aa88db17ba294400385a51d2e189c52a87b58cfa1ea452d46279d3e352c72343578eca296c3ba8e971b5a13bc2d587b514a61eb453b877306ae231474f8429247608a431084e486af16ac2778f6320763ecc2ac862706ae16123dacdad0b5613bc3b28a5b0eea3a5c3a9860d13b61ed47b190cd090229dc4ebc5ab13ad1ed62d58a5b1d2e1d4c53b87b50ee6278c50a920906ea1ecc5cd8927080a071c2118429007e08bc8314a778d8223124edc60d1b5a16ac52d87751d2e1d4c4ed8e2b146f1a2452549e38ee610043d949db8b5613bc06790cd120612044ebd0310f6522863f288a10b3d20363e3880c93a307f43a682b705f90f761ee8a5e938f125c16c49c18f1e297a4d8c1d9127d0b6e484839905b52676078899c831b0ccc2a8818c935b02cc16249a98eca28ba4c8c0c509c904f6016813d015d115622a84fc8a1f143c27f437998be0de23fac3010fe90d5e2d5835692f3001c66542e78ea60b9a47ec49724d917ee00385fa84ff13bc47e427984fe09e24bac1492249062627781888f7b0abc3de44e38de6138a1efc4ef07bd25b6276922292d3001c5d0440d856a103224ac2af0929050e3818ca880eb050c03a413d827a01d20a4c14900e903060608074818b031403a40a1814201d2056c0ad00e9028e0518074813f027c03a4095812a01d229dc4670a752596338867914192586233916c92bb163c794461f884e13c44ba41c580fe01ec30181c48193187c064477989e21de24aac76514a122ee45d8a12856f0adc03a4949985e29ea4a3c675140524ee4b0807492671d34730807481973684065487ba08210ba312c62500e905160a28074902b1d9483640c9819228b20a7c14f00e90b1e3b9864906ea0b1a065c00b0e0a01c2041c173128616ac06582510105049e28e860d0b8a049c81243bd877a09cc3be41ab8a4213f430b8615178e06ac257881510d610822d6c72f0e6e3b42159c49923dd062606785ad0a29049e0038ab4821703441a1855f008204cc6638127031221ec4a4810b19860acc2148f0125220b5a43dc1270686157c663818910f63f74085492181a2422a035c76b14b501a6034806b0de1246663b801a9203157c00d85ab1d0e033c8fc48f9a42218ea47bc25b003523c6233885e91af03444c241e9868213bc585855f01a23b7c399905703d20b5a03cc73700f1234660e83fd1f1d23262a6866090fb0cd443e48bb942e0ed4516488b947625a451b48898abe0d24756485f90be2fb243eced9183a095c0f14879866a3ab2438cdc9209a41aa3eac9dd14a6177651782d18f6e293a15cc73f16f108a60b8825d05a20e9200dc871000e3a5c329801b0abe0ae200dc871000e3a5c114800d0ca613bc3d185131d0e3fcc0a38e4f0bba21e41a48ead00361d8456c87d5159121e643c8ad915921a0450548798ec218265088e9d15c117762148ba71dc10ae643880071d2e194c2778229001a483443880071d2e194c3d282290a8a01d42778007029e0ae42ee8d7513221824626821290e31e3c165483f92761862298c53114dd1fd61da8f2a8cb71ce439a915c88af2fe451643b7a3d227ca1b0c76715b10bae5318c3313bd0b26384870b0015015602a8a9a84b71b0405387411d3e096c2a284ed0ebe23ec16491410fea3a1c3ac425b8c5e1b043208e9f18ee41c40068e6a83eb19cc53d41398ece2b42053c013014e035468b813918ee21a209cc01301aa07d468b8dac814f03540098d170f4e242c3d280a70c5e1e3c69f80d51a2e003409c878f0ece24d455c41f58f1e006209cca6f157e27b45598a270b1e3c742e4878f15b9029e3a080a680271d043168013014f07d403a40138c5a1d043d3890b0f4a035428e87a30026198c6e58fa516120794233885f007e31dc12d887910e214d429f80751fce029c7b98d430f8a04e45bd8bdd19ca222422b40138f4a004c529878f2525004e3d180d50e821e9448584490c5a2d1c0e381db05d6112c32f803f085e0bfc19a83b718ee004c92d8361195a285450983a910d2001c32d436193b6276496889dc80270edc00989df142e29bc58883610a61004e224883f17a200445ee885711622e0c3d183b71116296c4d1895f149628bc4ee887d0352001c0098a5e91170edc3c787c50cb71d9495943b794c6286c526837717c20eda175c44901aa18b403a87a50cb60bac3c7874103ea3a5a444c76510fb294452689dd1f86285222bcc112566297a09cc84510ae04e48228f3f1572115c562487994de1e3c29848719fa245ba1b2c36514910ebe53383af14a102be0578074827321f452340fd945e04e4526402d81fa00b2434cf1114b21dac559485f8a9e112473d84cd0d8521563d28a5290a70ac41c8804906e2027c0b28082909f18c4783483393a2197216dc33f05b5067e30b819f0c290bae6b882ea905328746d985cf000e28b212dc62d0682076c492822f04b620a2417c0cd1c6d20a60ed8f1e8043008450285350a6e01f46864813a546)))) (q (q (ReplayFast.packedGroup 6 0x1d8c3398b748a1f0d2c2878cb11439143e2508d17143e286c50989d90a0e1e646294507942e2c3451044a193ea28941a584a10cde288a250ca250c3a19ec50c446594261dd445d8679144a27643b1876518c2287c50a8631239623645b98b2f0efa2ce42e18a1d09e63d0c575823d07261bdc410425b8036119431887630eca287c009885f214e08c412d84a088cb27d451287a30cea28a220ec9e501722a321eec76500250f2619f88d6878f468c097434386563c0219ec5fd0bfd0cde2f485ed001501462a680510cc109f61e888c8832b07f46fa82b7169614f40ca800b0a9a09f440e921908ca1cb2185c5f70be6002a159c0b90a1d07a66e4801283771d2c29d418b8666062a0dcc467242240120c5c0fb056e14f20bdc3c70792002a0afc72f1b8504ce0bd8136821713fc27e8e2d1669004e0f48013056628ba015c3370c6d004e3d38a4902162774009802b149e0f7442a402b8266042c16e87a303d21cfc3d2802b0a9e1124010803d043a1ed45af402b82161e9452981330f1e29243d18a5b13ba004c5258ceb116a1f244568d2705ba00ac5268a5f0f8a1d8477e8a5913f2096c1a08a551a1e2852099c10b13ba292418582dd0f46296c00981e90e7e1d7c3d2878f14a6297c3e281a90faa153c525803f19d622b445a88470f923bf41fa89f9051e337c116410b8f46296c0158a4d002607a439f810b142a27541a19139149e1d7c525856514a6136c3c78a5f0372413c4568c771a4e062a085c7a7021607a43c78a5f026623e42798dac82671e3c48587a5057a1e8c52d887104b61f4a085c7a514a61e8c52d802b149a004c527815f0ace292c09984db14aa3c3c20e8a5109fa001c5bd810b14bd057e0f4873f0f4a0b745278a4914a60af43af83490f1e297c00d863102be3a8c36d8707123608046c0415f8f46451c52d413380562462085c8ab037100ae3d1885514b604cc0af803d13f207a4015810b0c1a06ec3468a4a82bf07a4015862d0f4e292409989dd00261cfc3d180a70f4a293c52983dd145e317c0fe88b3066a00fc43d402b80561e9c524813313ba004c06a8a4f0f4a294c1ee8a2f18be00fc01581e90f4e292408587a50f1e057c43e8a2e805704cc3d38a49007a0cf451787a314b61e94015433d83d20ace1598a511266006a159c78f04b106ee2ad842708de11cc22380de826707a40998337191504ce3d389c11492157c0f488890216413431881331d3e1b043ac92a30c8216ac0c482b2826728bc0f4888913f21e8c52d8297021628548318ae50fe9042e0f481330376222489c810a8377189c0dd833d14920d047128133145e278c015c9dd14a6004c0f4871907ba293c015915887bb1edc4a583dc837707a43d28a5313ba04cc51781bb13f20ae42a28a4f0a0e057c2ee45078026001c3cd8a51129629220ddc1e91cf2292c3d1868d14b504ce03b81e9065a39e4099803f0f460abc16a906504ba45647c78c1d11a20832099c32d1cf20abc444855f01a23c0c020812f0266331c07b84070f4a06ea0adc0770a31004e31389e314a6004c52681e90f1e297c0ad85070b222944277801b0c621b7c7e68a2e8dbf294c3c78a5f02b6141c2c88a5100262934373876f1202277400d86c103d218c43d38a490b1a057c3db89f9149e1b7c25046e7802629340f4873f14a61e3c52f815b0a0e164452884ef003618c439d87a7149212242c6877323820adc1ba8a15145e1f140af89f9052e1a044778a5503ca39cc168c25b1b9d057e52f8a5303d2222406a82d082b7004c52681e90e7e164c0ad816102be294427787a700362924318873b056e125c51787c5142a0c0470083f28a0f141c2eec7a71491141e5298013149a141c52586e713ba1b7c4fc8c5f01aa177236fca5313ba06a438c81e90e7e39e448b895f04120a5c01e802b149e173c3db8a2f065a285445088d309a2186457488ad0db61b7c45b8a590c622c8a469c1e91cf20cb42ad8473084e4522450c2970352234c46a88b10f9218644828efd06fa47fa373c1e90026293473c82ff07d21dd44449139066e27e450a8a2f0f8a0a5c55e88a109aa1b9c5fb88f5119e2ba639186810d6638ec52a48a183d2004c526888913f20a5c4d1895f11420fc4572c375120236b2450c859108e3cfc3b181eb11412af61f481e9189e21644238f3f1a0631440f280dd16a2293a283c4530e3207a40098a4d0a0e004c5268a5308a60fa438c81e90e7e277401f915501aa293c3db8a2f066a47643b0835d14b1141e44491588027163427c85070b1e29443d1801b14b6004c63b87d295031754945401383d218343d18a5b0e7e004c52a8a8125324512540c00714be07a400d863110be18343d38a490faa24ce318893290bf13cc42f401383d21e9c524801b0f46001c52f8a5b0e7e391c74f92cd06ea2a0400992990faa1b8e15b86e2950328540e381e9149218c40038a5f13f20a5c18987f5145e1a7c4ee8c391c46216253ec501162a044a53bc44909e6178485b49e38f46296a0f4c1e91381276e2c78d0083d307a468b8daa81bf109c25184e901be19220f4ca5703d227e43d1867514b507a60f480d5149d07a60f485078c4e294a1d2c54517f907a61d28a2f0f1e297c3d38a4903d21edc4ee43a59c0a1e3c15b8a5f0e860e943b08a590d8218bc32085070e75231603b9094874b) (q (ReplayFast.packedGroup 6 0x176e3b189b6818f18b43048449136610cc063899b06361e443d489d30bb63c2a063cce903ba33bc03080c70f2226dc3ac89d30bb23c2a3acc2ff06420b541cc89a68c1318ec4e7868b13960114033804700ca010c0318e5f0c111ae63d289ba8ccf1e3c4e9463b81fe006a319c01b139d182634289308bf718b421845db8b9e26ea2e8c0e7022916ce31886b9107d15ae3b289a286b318c441f40ff81fe269c3d387ab139e0b4634589ca81ff15ac4df86310d821904209820907d202844e7832105a20394734858d0aca25444d740e59d3e039413686c10c824a8c07f849920e2250c8e040e581ca3a6a168c2090ad626fc05086310d82190474f860911fe15cc00386ab0d5e263437984990eca1ecc4d185a50dee0d6480440a18c621cfc3c785b30c120b4405082968b671cfc31886c10c823a7c00692cd10250b463608e9f0c62182447f86ab0e0e0b44100847d0eb10b4639f86310d821904331845f05a115ae2b58681139515ae3d185458d0a273a1b4c7a7134d09fe31886671f2e0be2088c76312e500c6018862281b718c479c409b8136185a064c0610b662f2a01cc1470bb500663d28039158a04443d18ae10036036c1b4888910f23ab415c80c913e6035452383470c6a29d40d480191512136c31d903b1c7e09fa1b4c0db0f46006c5708ad706d22b3c3bc92c286d32b5c3d187ce81b7044401c836901b61d0494740db81b600e41b4834902223ab21b4cac5007204442fd80550ad6369c2e8873f10f20da42a245d18ad6036e01c8ac50f462b8406d8019151115ae3a08111007217443af4545822200e45bc8a2c82231e8c3ae87f50e7e00e400d835d0ad6156c5448ac515c2136c2af89f30f4e29d43198a2d062a06a401f84f9182215148ec8f7f148e0794073863b05ca0444425915b1e9e22c43cb46338fea15ac00d84f10c651fd62b587a315ae156c96247978b861fd22b5c039003215ac2a98797115a2aac5448a9b158a1e8c57084db169e2ae432989190cfe2b3a3cbcaab15122a6c5628d27116e212441089190036194c36080550f2e13f22b5ca89007215ac05388488c6718c431948ef8a9229da46ec2a7065e08ba3acc62f0eb121960038972802f005c432842091af119c70b465b8cb61d6246ac14f06e1234e33c8a108b8f18b448885c71905234637b83708c7b1a2457045c7894a104c2c680070b4a16ac54d85c70e6e18b431e8ad7175e2b8c45d89510ce2445c3d58ae09177002416982d905fe02c45c887548b8f24440038a0704da00e45088a2d15c60c6c3aa88db16f6001c2d58a9b0b1a2bf213dc6530c1a0b742c687b320920e2c5678e4704f640545d3814708fa161226ac4d50b8e1852450c68b142121f63a78b5c889b1d2c22647218c5e1c84321487b9cae180c2c1487189e2159463f485581a62e9a2e5c5cb12b9210e23e8171015d1f4606285168eef09740b88060814313bc39d80a11d0d1d6615b90b88e4307640308145233514ee23e814f0b1247ec2ed4297852e14ec00d86098c5e3a7c36088ff0bff190439086ae8a770a5c3d2853a852f17fc01c40ff8c5e3a7c36092a30c8224dc212807f11da1f4a01cc609003618bc43886430072003474d8842807328443d18ae10eee182400d87a714ea0a5c31788710c86071c32084250f4a215451680ff0072004c3ac83771e56345c3e2802b10be1f42438c6090d82006a42ac62f0d822fd201cc313007118263d186088fa32b8453a8a2d158a27cc42a865300260ddc3e888591bb521565628da700aa426a421cdbd00251dde5448a110f461dda41fc6f30d55036e06d8a9a90432b5c68b884281b7036c56b47f5958a2e0457047d583520c7c08a40c9959e0324756425384a61ab23e9c6ab0d5e131c24247b58db6006c46e865c874b0dac1e883cf0015048e21383a50246207a3cbc4131b891e0e1308335056e2d2a373c07f00f6180c29646df84c23e3a33dc55b09e23f2a337c94d13ca31e4533463b9556369c41f46378c5a249230ec73700ee25622ffc00d07b9177622e851a806318d43a98d990cd600c456b45db8bb61a1c2c28589098a002a2edc14d1685175e6b4836e88e7125c16b43638b8a173c1b1446f8bae176c3f440df884e156c239846f097a037a2c8c6f7182d159e2b3856592860e842b2456789e2159c5d380d30746146431f89c68acf39a41b245659286077403b89c68a1f0ac4287894303ba158603b82d88a1f0ac42788e69174e1b5406989b521061e0c39d410f8b8a043c3ad450780be1b547a844a18e9618ec2a880f90d4a42da1a5c6791449096e1a58a2504b628ac33c89f488cb1e4c510434b84b628ac4fa834b08ca1e44629446584b628ac4ec8a17143e1194250884d11ca1a72250ca1313b2001c51681ad142d119650e825b145627d45098a17125a287c0038a2d08ca1b6c25086310d1e2fb450c44a1943e001c630434b8d1628a212dc34b142627d42508507143a143c12d453b9b92194c009450f93b2285c2878a190f2e1a3451445079426285c4ec850f1432141c50d853b000e1e643cb8a1f144228a42e281a909b620fa29dc9d91426285c51687b71442155c7564507942613e42838a2d0ec6287c32983dc8a0f001c3cc8507143d143e39f875f0a9e158450e8a210f6e1e3c516425b84b628b2250c4a11a2e287c512850f1432) (ReplayFast.packedGroup 6 0x152c4e5875f018e265c31681b5124a266c37e8085010e38ec4d78033132630c405c8bd48067024c4cf80c7132e18b40da8925133600cc0f286fd094226cc41f88f11376236459782e501ba027a0dac54b139600cc0f28093133e1bf406389970112022c359856b133617444e1868913561d5447088d911c6233c5978bd10e460b9436d80dd1d6626cc41f83871376264c04fc1b5134e027c2b144a188ce112425045d18a9624022b5c56b134e031c4cb87790a96272c37e80c7132e0214043875511c61a243388bd11356270c08b80b10c9915ae01981e50126267c37e8089010e15ac4d183a910c634222b5c2b1018e265c0ed854b13961bf404280870ce2270c3168b7d1f8a129c4c990831a4a1a7204fc03303ca024c4cf809f076a466442c454b8f56269c3fa879113a509d62a1861e842b09d43be409f8126267c37e8089010e0ed41fa4033813e26ac033806500c6011c02180451042027c4d5803300ce019403180470086011433b86891386272c316854b185a085228bc433087202fc4e143c78ab2264210fc5650a3210a400489c6813f00cc033806500c6011c0218045013e270c1e389bb0a2e24c441f89b316be3f6422487350c6219f44e5854d0df6087c4e989750ad5145e1e389bb013e270c3168b5f107e26ca1e3c3c513960f1c28b807d00f617443c987128ba30f144e583c7013e270c38189d30126267c37e87ad0ba2269a28bc3c513960f1c04f89c300ce019403180470086011428b800b1bba1c1410a451780ce01940318047008601143878707042b08544e943c7813e270c019806700ca018c0238043008a3f6c3cb43c58126267c3d889a70bb620d442c409f91e20f144d3879d13761fd44c68093133e1bf4044806700ca018c02380870086011447188e511621f241fa8861074e0ea41ba89a3078e26bc04f866b12610f1e043808b0c11027e278809f0a860f1c4d9409f884e31cc28b8737013e0db23fac093133e1bf42e8c3b50ba11e763d489008bb7024c4cf86fd0112021c1fa83b50f3a274a1e2c7ab12010f0e0ed849705a500ce01983c3105626321e1c56b0067019c0328063008e010c0228033074e1fd44d383c107860f1400589d30bb626ac47a89cb0ce2270c22386610e0a085247ac033074e1fd43d589a68bb70e9c3fa89a70d121eac4e5403380661bf42ed85d1134d176e399838b06da1e544e9814f0bb51fd637e85d1923a4712019c03311c623c224ac07500c100ce458803313a626343a389b30f260f1e4dd85c521fd0e1e049899f0dfa021404385d0806722c439987310126267c033806500c6011c0438043011601141da89a7078e26ec30c91d50b8623e42e4858d136626dc3a58585028e160c4488033070e346a019c7310b0616140a3872f018e265c33589bf006634740ec9160878f024c4cf83b50f5a269a049c6fd0112019c0328063008e021c0218045078e266c24a89a701261d5447188e517a21f2443083f506ee0e9c4d182b50fea23d43a687a91122240633889ca91eb031c4cb8085010e0bd417e83330a891fd647a87f5139523d63d480928feb018c032804500ce010c02380c70fea265a049c9bb092a269c1e3899b0dfa031c4cb8089010a021c3aa875d11c623942e188f917a222c43e489b323aa21841fa874f0b1a0dd41bb83a713460ad41b68d2b1c9e264c08a811701ba02e44d784ed0a3214543b9873b0a7e117c049483f91f21d7637e8e48892b1eac3ae43c7818e265c41f83c70d2e269a1e3c0c7132e0ca441f83c713761bf447882af0112021c04588e311ca22c43e4861910c20fd41ba83a7068612544d789b3169e23d247cc5c511eb173c4c648f18dfa1d5241fc993018e265c37e8085010e20fc4df909501622f5a41fc9930dfa0214043883f01ba21265ef8114907f031c4cb806700ca018c0238043008a3e24335889090431a0c498463b89e218ea37ec6fd134e0c5c4cd830d133e0c8c4c980c7132e20844e191a31f1120ae3b589a290431bf44d3831713360c344cf83231326031c4cb866b137e204e06190948feb07f43e7c67111211e5e33e89308eb3076c31946fd8f56272c37e899b060e1d644cf46fd818e265c37e82af133e0c443bcc69713251bf606389970f56272c33e89bf03b60bfc33886fd13851d7e34489aa8ebb272c3acc0c7132e19f433889bf138619ee15b899c878f030c1e345638f26274a1e3c0c7132e019c0328063008e010c022909512620f1c34189aa878f158c01d83c68c77034477d81d71eed18ce157839b205d151606e8b94818f018c032804500ce010c02380c71122151433c89ce8567021404389af0b1e0aca304c58f0c3515160318065008a019c0218047018e22443d1867513950b46006856a81ff1d8c4e940c781fe18cc16885450412031c3c887a91b921bdc4d14545818e03fc158829a818f0114033804700ca010c03180c7126218ec2a240c781fe18cc063868f135508563b08b36818f0114033804700ca010c03180ff166e1d7407f8609018e0854316804500ce011c032804300c62cdc32e86fb0eb1085631681c704120224042808b05a2273c39f8dcb0cc60a240f2867b040226bc14b88f10f361a7c3ba87991366269c4c9898d13760c7c5a7882b0429031e07f80c71396006c34589ce8ebb1d143acc76113a5031e07f80c70c65))) (q (ReplayFast.packedGroup 6 0x152c4bd41b58056262c0da895b05720c34168c79512c50ae628e82618056262c7618a00836b1474015898b14021fac47187550a3a25ac015898b140222dc456889316f6001c4b982ab12fe06d44bb858f09fa1e544b18321062e254c4ab8b4f1f1e1164130896683e7468c4a741b5836a0bfc015898b055625fc1908323062e254c4a7895705720abc7c789671eea2c740f942b98056262c155897f056624f4341897a856700ac4c5868f12a500ae3d2897700561f1c159832d12dd00ae2b588050572259c159896f055625fc0138025005200ac4ad87a512ee0b444a7913912ae0c04172884b0fd61742196c025005214a43ad85cf0aa50b460118025139900ae3d283e9100a0aac4bf82b912ce008c01289770056255c89c832d129e1f544a98783001a0de2015c2d112d6201415c8967055625fc01289230056253a168c805055625fc15c89670e7e008c0128c5f1976254c4a787a50faa25da15cc2d1068e0aac4bf82b9129e22242a242b986d2263c159896f0572173c2b142b9856625bc1688025005214a444b887708b6255c15c89770cfe105c4bd42b985a20d1c155897f0aae0ae42a2445b80520acc4b782d1068e0aac4bf80271ac6256c22d89770aae21e42a2445b80520acc4b78369131e0094294889710ee0b44155897f0046136c3b0845b0cfe260c209897b0a471b046e2436985a20d1c159896f055625fc39f8023004a00a4003879912e625dc1b48523112e226c43b87ed0cfe1a344bd8953082e46b43cd8957129e258c18a8df2868f157c1a345d18a4634f41b485528ad71e9c4b1455f85a2157c2b1c7a512ed157e155897f056625bc4b580230052136c2af845b082637143c7898f0ec21b044c1455f804a21d443b87c7115e34f45a7855390ca263a2a5c62d03b62d1a1a3c34712f515163468952868f1e8c33f898685670d1c4bd82ab12fe1e8c4c382b312e6006c318885f0cfe259a1a3c347055625fc316885f11ed105e155897f004600a43d189870d1a136c4a98fe308b50f160118025035221221ccc33907860ce40ed82a7045e3d741cc86cd121219247f58425018600fa155c2ab12ae0f144c5866b12f619c433b8679130e259c4a984170d96076c39b8e330c9235cc4b58413084a1dcc2c688ba8a5f119c47d42ab878a262c155898f0ce2145e3c8898686830c1c4ad42ab8556258c1a084a18f56261a1a0c3c506810aae1558977078a262c33887a9130d0aae1e2898b062e0aac234cb99023d0aae1f48775078a18343d98029004e262c18b866b12f61b2c155896f0eaa236c4708bdd117a2f344c1862f0c86119c0e38cbd1886257a1e2c3c512f61e8c3348986878b0f144a987a30cea261a1e2c2ab014e25ba155c2ab131e1e3c4c58671130e0aac3c8898e870f38cc0ec894285570aac08843698bb2171400c879912ed0d1e4b982b38f1e1d8c4c742ab8556262c1a38977000e263c01480250b9e14a43f588e30cd625ec0138897117a2f344c186c10c5e0acc4c382210cee19e44b38953124a255c3aa8c31180e0bfc183894f12c6256c01d82a702f62374146800b035e03dc6858d5b19d21dda1a3c2ab1316001c4c7851d004e00940148347130e28047b586790cd6225c4a9897b117a2f344c186c10c5e1ec44928963062e255a1a3c2ab068319c44c542ab8f4a001c4c782ab112e22f415982d18f46261a159c02700521b9432842ab800e263c4bb85cf004a00a429441b58f42258a07fc4970c75031e316844917da11a426084670d85027e23e8145015d024e15783291f1243d416a408b90522882044c3d7010f05241b640858c822b9a033c07b00fa0e942464065956a1e8c55b4063835e2f9c4c44047880a3314117404580be0602021c33d19f500ce01989cf0112022c4db80431326157c0628e868087021c4d98033139e022c04487a513761e9c4d3898d0f46272c0318065008a019c0218047010a224406389970f6e267c62f86731355022e07f80330f1e273a044c033139e0da401989cf0112266c00680851a2e36b4333408987d200cc4e780851a2e26dc4d787a31396018c032804500ce010c0238891010e26cc06389970116024c05c899301120d244dd88f9169e276c45689ab116e333c38e40938066273c0428d17136e021c4d789b3011602244dd858f18022d3a044c0330f4a273a043c0850066273c063899701120bfc1a083491336264c06a8d17136e0acc35c4085812600cc4e7808505a2266a042c033139e1e8c04280c7132e1cfc3d287a71d5a269c4dd89cb010e022c04f83150602264c4cf92990aa607f44d589b311f2186445688b70a4219fc28b89be813f031c4cb8033139e02143d389a70f4a26ec0498087011602244d988f90c3222b445a88b70f9234f429091c501ba10cc1da82ab133d022606389970066273c3d189cb00ce01940318047008601140538cb1126219fc4d540858126031c4cb8033139e0224042808705fe0d041a48347066a266c4c989a7133e0ed41fa88591012211c0d689b301aa14bc4d740938066199c4e74033812626ec022804700c601940338043006624c433589c30d0626ac37e8085010e20fc4d984670e9611243aa875d11c6170c5e885350a7e15442a24093808a011c031806500ce010c01989310cfa0f144e5403380ce01940318047008601142a589cb0f9e) (q (ReplayFast.packedGroup 6 0x18408f80d3013e051435b919a823f1d0439f8d17035e1cc4360872f036a35dc133887b0902388408f81de836b06bc3608e210e7a1ccc0ec81dd04a2097446a81e8835f1cfc68b87310e5e1e8c00d85ab0eae40ec71f89790b121b24148418b8e7a00641ee873d00321d0c0c583e700730e543998731046200e20c5c7430e7a00640c583e70f461cfc398872f003608c4481897883171d0c39e80190e7e0f9c68b801b090205668ad8060823f1ccc398872103b21adc2c080610e2a02ba088c439101503c65cf8a56819718c406540e1889220ca02ac63117d9010e19c83c2805706bc07c812c804f0cec01580270aa2030c908812c8057030c24b833b080e0b52013c79500aa009c1ef839701e1009e013802b0f5a01540888697021a0fa41cd87ab0eaa236447187c71162010c08f858d122209140c587651dd2245c5278a4d0b9e30ac30b815901c2296a0c5c2b1047a235208fc39b23f2391c4be4043804e01543d587ad073600ac088833b023e2b643b28a5905623b9460580cd0086015a08fc02700aa1eb4015876102231d4c19d8ac50f561d5446d8b7b02220a6c158827b134a302a088c7ab07360cec08889a50d6904462c690491c8e2b3a02ac7ad004e044402a41158ec22aca02ac33b0eaa236c5bd839b12560ac460580b1019a015408f858d0229047e8fc82ca822b30ac6a04055958a01544d241138ed6297a088c33b01a21ad2078c497205500ae1cd8027067603c451c8111181640ac0588a351eb600aa088c0f1056228bc3b58a3881e3001c52380f1056226a2078c39b1c9a0cec60582d3019a1f8c021cba7234d009e013830f0d0a19e43458a3d147e0c94521402b8f5a28ea013c697004e0ac44fc802b1422001c3b58a0280571a5c15891bc804f0cec0618c0a804b163473440238046258c25082ab12fe0094013802b1c760d1c4b3402b804a008c4b186c113061e543b0898e804b25ec011818b12c5008e015898b0046256c18684688047009c27882ab12fe1d34015898b004a253c0118321062e254c4ab81fd0053468c5c2402380460982012c02312de00ac4c583230049008e011898f0056262c01489770086253c19183c480870aac4bf874d004e151c6f78fc7008500a6011898f000e25cc01389690ed6257a011c02b1316008c4a9802912de03c44bb82b3055625fc477811081e300ac4c5802312a60c8407883c5129d03c6015898b004e00a4777896f0046254c155897f1c2e0aca014c02312a600ac4c583210571009601280291ed5008e01182ab12fe18b401387650222257c27790b2804700ac4c5897b00461a0c4b3402381e2047c08a81f312de00ac4c58027004600940148323078a25dc3aa855511b2238c3e38bd11aca044c4b980b110310456078896f055625fc15b802b1316009c011802500523e2429e895705fe0ccc4a783c518621d8c4bb88d911c625cc2aa87c717a216842948113022a170c058819d0bba18aa08fc2ab12fe07f43a686630c620da2078c2ab12fe009c7d08b64804f00ac4c582ab12fe008c012896b036a0c6c4a980f1129e047c4b18323078a1d544bb88d911c61f1c5e88a0102260b443a580b112ae009c4ad81fd212a0ca41578f891f1e25ec08182a712ce11241968fd904fe17a42a690e4804f00ac4c581b5131e047c4b180f1129e0c8c3aa88d9165e009c0128340823f062c08f897a83171eac4c3802b0cfa262a08fc31b12a60aac4bf818b11b22cbc3e3811f14020cbc0f6418b855625fc316802b131603c44a7831b12a630c43aa895705fe0c4416d40f181e20c6c4a981b5131e00ac4c582ab12fe009c01288d9165e1f1c50082e90316258c4ad8341876a32da174c2ab12fe0c6c4a988d90f8e28040dc8967054e25ec597834503da047a153c02b0d06262a08fc95b05d2047a078c31b12a600ac4c582ab12fe03c44c3868912ce06e450087550cfa226c4bd884d054e258c33d82e912b50a9e155897f0c5a0bfc0158341131503c618d89530056262c155897f054e259c3aa82ff0d0625ec31680f112c60d0618b830d12ae0b6e4f3895a81e30aac4bf862d0056262c078895b060e255c0ed82da81e318b40fe8bf101e21e7c2a642e98636254c0da898f0056262c013802505d20c1c4af8d4912ad0a9e155897f0636254c015898b00761d541bc89630d2e0a9c4ab8c1f06810de6155897f0056262c18b830d12ae256c0fe8f89051a37d489a431b8056262c34786850d16259c4bd898706362e5c015898b036a263c34589870d1e259c155897f0f8e280406d83698ec2260a192c62d092e0da218dc2ab12fe18b4015898b061e0c9418d832112b6253c4ab8963055e0da667488671ec90b4601180251d8106d6015898b05a2254c0da82b38d1e259a0dac1b512de0aac4bf844905660b443a2836912f618b441943698056262c168868512a50ace015898b05a2254c0da896f055625fc159896706d21a144bd436988921d143168eb30e1a198c32c908085670acc168c1b512de25ac015898b055625fc0138023004a0b444ab836912ce1e2c0dc895b129e43a45f443698a2e0d1e015868913150cb62338b1885a306d44b782ab12fe0cb423382d112ee17ac58c42d1855625fc0da896f065a1e2c4ad802b131606e44a78311078a0b420dcc4490aa206e2196c2ab12fe00ac4c589670d06) (ReplayFast.packedGroup 6 0x8e07582e3030a3b12001c4a108a62a6c00180230b8e18b43a58eb3089213cc3318289061614fc04785848047291c4f98aab01ce28b405c801915c606dc325821d165e1f1c87c82e51dba43dc02c8527030a08c4413886f0842001420581f7042229f2001ca2d09422a6c4f980b900322b8c52381b7128a192c2298ab9096608743e384c11556039c87b84411dba01642938da7004609844378421000600143d682a914ea2dec46d869c8983128454d801915c602e4259862d0e963acc224866303ca0a2417280dd1c96163c5628eb113f912ce597821c89470d14060812882a71e1c0a9874524de3f3c1eb829a82a71d143168703019619741eb8152894318b42138c8f12860d8c38a843088ef393c3bb837088e7170c6d38d7712190bc617889a088bb13c4289851508461c54030444789e21282217c5ab0dee14ea20ec7450e062e8a1ffc66b1479045e2ae8116879310a443840f5a35e03d21e1c0c31fd50d7e0368836858f146405882c686933b5472389b11d3d0636233818c8677289c05c89ec866b030c4ac42979f8e0cf2116c46716b106fe1e18b7d084a3d720b5c16b037d087644288391ba508060f9887e83eb18c48594189a12a3b420b1c2810401049e0938ac0825f0b441fb412d82fa1492031c4291225011e3d387ab00c61caa015c4ed0f2a1eb43d3854708e604b40c48047128616f42d5812f005641ac8718dc9146e41ba097c23d0fa504b6276854708e61e543d687a7025e40541c58943047a1bdc062921106d60ffc1fd812c825f151c097879502c621a2023c4ed08e61e543d687a7202a011a015c4ed0056065e0628514805713b40c481630b7e250c2de80c5068a13b4015815524221f4c057823b0e66002c41d8538831318bc06288c10fa104be0c4834500760314908812e83131e5475e41638b5606248a191f90902249a023c7a700c6260439583450d2e157402340638f2a1eb43d3862f0d823a7c3208429124e275c3e98e4704a2250a023c03b0f5a1e9c573829f008e058c238844700c6002a0b1c16308ba111c73b84a316dd058e4de8631140a130423b8f3d0cc104763118ace822f109c5fa87350fa103560b180ae817f0ccc053d1a305f1019601d833f105e0f2201cc22b04ae08b2010c68514050036006802109ae1e8c55a4021814e1e3c00c80210dc60452010c78f003200e40328a7b253227943d28aad014e1e9c53387a314721edc54e854f196211240dd8467004242dc0cb821d0c0e13347ec40658ea602fc03240a78ea6019400680a7155d02fe00684b2814f19a4558400d801a1e9c533400d801a1e3c00c40a191fe2eb2006c0a1001a36b2050c75300ca1dd405080a7140602fc05380d5052d02fe3468a7a814300e408b8ab10c5a028436d801b1ae21b043da40a1822e2ac431687750f4a369c54e8a1f155a1e8c1f48039014207d41a4928f2532222405f8bf1161207f419a84cb023a10ba05fc3e914721a4c1808c9f123623cc2198847178202fa19ac62d0f4645745f88b0903fa0ad426582f318ee43920fac62d0f4a2ab44f287b70cb628e2050c1171562028400d4117943e1d4c03289470ea6019454e87750f4a369c55687a307d218d401c8209067628e419a8e0503ea279408b88ad11e619bc1af8dad151a0e9c15a8dc1190d045e4f283150352349c40488b70ce62534546841d1e3a311c08b8599178e1f5a0fac33b14721d4c032869f03e90cee3a980650dca192c3ba87a51b4e2a7455680390f6e327c4f288f3253222dc19d45518ce22ac22a5c4670a7d0e1e03f807b0c05094e15b857c8247109c62d40df84a6321206ac0d50f461e9406f8123007909d674a8275174e0e1a2a2c0d112861dc428b452b8bfa25b2294c4ed1d11146e15783428a2f0cfc7ef44ab87a646dc5f744a180ee145223bc7050d6111ce3b6911b1205049e0938aa688df1db41c341238246037a13fc27f13ed11a6068833f0aba00ec8f38d6f025d116e2de86d1084612aa22cc0d1067e076c239412ba42204aa084c3d90211105e1148646880f18bc5fa43e7832e30821efc3f5078b092c15343978aba146a1c1c4231d210de684e874902be1e3417e83290caa080a1b4c74d11650d8e278852a868f0ad400583d104250d0656d8a27060e2902181c14d06da3bdc240884300c10b6e5618aa9203617140038ab6831736bc5078303148900e63d180390e7a00643b18ab51b5a003450f8741153a1cfc55887a51dd2369c0c587430f4e1b944948a670d260c0464f891b11e610f421f884705b50cee4a48ab0864b227c54f431b86fe481a187c763003100ce0f9809e8047008c019846e821700cc011810a8553008c154419f8046067a123c0230066091a174c033004611da16dc033162d0b46011803318250ae6019859c856700cc38f42ab804600cc63e42a780660e0a00ac0230066005213fc03300463bca13dc0331bed099e01180331c1d09860118033162508c601180330fd107ce01980230fc907b601180330f8107a601180330fbd01b6011803300d9077e01987be836b00cc3f0404d806601320d7c0330fb9056601987da813f00cc3ec40398f4a1cfc68b809f0ab606bc00d873d00320f7439f8d17007205620d7c7310b522f2a08fca6906c6299204fc01b035e1d0439f8d170e661cc439786c1036a35dc133887b0902))))) (q (q (q (ReplayFast.packedGroup 6 0x2ae43c88ab5001a2adc12189e50386157a121c791156a003455b812d155a007c5338323022a280c0ed82d9222a02c451c905f153a0aa446c8b2f1a12079429d422785621d2419583d317de44ac17b41838342060c1f9420f81a2415a102c7910a9d05a63b9816911a106fe316812d037e1b9c296841f08ce42aa0dfc62d0486017c02d839304a21dcc32387b90a1216420d5c7450e06050c7f48d7118dd063e3b98b6d047a250a053c00d156e19ac0c7401f803e1e5455c81ab014e1d94528838b0dee32e2053c1bf1562007c0538a9d0f2a1d2c096860708961a920f3c227156906ae1088e50822b00343458ab6814f007c096851d0f2a180200fc00d156e06fc55880a70f2a2ae43d58ab51b5a007c2af40a794721eac0068ab7156a029c10281bf1562003455b84a1044d029e138800d156e029c50f81bf060e1d5446c879515721d8455988e31162045454e812d155a20343e388db16f61d94528838b07d22a346488e670cfa2abc723858d0d1206aa08ac7951572083c51c876514a2079c08a420f825a06fc55880a70f2a2ae41438dc914a21d841078ab2850f06fc558801f1b5909c63ca82cb0f2a2ae44aa81bf156204b45568da90b86079c51c820f856a119c42741e7871606fc558800d156e029c50f81e704e2112c107427188ce0c1c3a586310a7e03743aa88d9165e0b940f28662841f1bdc1b6836b029208fc4dc41e78e9618c427b8705089619720dfc00d156e1eac079418f880e2aba0bcc3c3155d029e05381bf1ca1029e558800d156e029c079c6711569029e0068ab7156219ac33c8399155d01660068ab7156a1a243388a7b09ae0812014c0a700b204b43a28297070e063c0bc802914a20ad417e80f3082a44ac109402982f2063c01480590e8a0a5c54e85c30966287c15782a905fa323446c41998f2208120c7c78900b100a63a2800d156e0bfc0c78a0303fa3d5c528879514ce12cc1918a1f005227920c7c00d156e0c84053405980b205e60fe8a03001a2adc3c8812f8d162ad202cc40b00b2029e3ca8a6680b3003455b805914a21d142598a1f055e029c1908323140602fc4f240a78552016452884b3143e0abc3a288e50f9204bc3c683a702f2279419580a682f304b4556800d156e1c6477e8a0306d20812097c00d156e12cc50f870d0212154a02cc745025a2ab40068ab7125214b415a83d302761c3437d800b156a05e41078a9d03323d5c17e82ff01ba063c07b8bef13ca0dd42008a6703520e4476a8a1f09121d5446c88e311ca1f1c5e887c900b202d40974199801a2adc09d86fb156a07f42af4185847a24fa096c12d0ab606640068ab70ce21a241448ab0825b156c0068ab7025a287c0f38aaf0d1619c45018ab1030a18b436b8924830b04b450f8185091200240f38aaf0f262ae449f8e47022906160068ab70ab61c64102812d143e003455b87ad14ce06141868321064628e4501881313c906160968a1f0f262ae4143800d156e0ce454e87ad14ce156c494875511b623644728b7b16e61f247a387611e762acc360862f030a0b441f883751c8e163449f8951082637e20c2c27112561b6c7348aeb127d04b6143800d156e0ce454e87ad14ce156c49483170eaa236c46c88e516f62dcc3e387c91e760ebc0f38aaf030a16e436a87930ee62ae41ba8f47178a0fc416885df0259079e00681e7156d0ebe0068ab70ab61c642448205030b1eb453384b314a23b543c98ab90ec22acc72386c10c5e16ec29341838306061429242878f5a0e9c3c98ab90d260ebc15a8287127e35ac16542878f5a1e4c55c83af001a2adc2ad8719050e0e4c1ca82050ab6003455b86710d122ac42fd8a7a850f1e4c1438e4705950a1e0068287156d154e7c7855e8aa318b427890b28a9f00341028ab686730ce453d800d156e1a242ad433986722ac42ad83e5801a19c455b4339951a003455b84a1050f2abc0f3c7a903cd06663d481988423084455742278d1229ea0ccc199156a2ae411385530671066655a800d156e15440068ab70f5a299c1438a9d0332154c2e1854f07ca1cd43988d591e15157e3458a028aaf0cac5dc80d700910f963d68a6703320f942a7c00d156e0c3419083171472280c7c78a1e87cb003455b87ad14ce0a1c54e85530b860aa446c8b2f0eca1d845288ab31e1610cc0fa8a391e7e079433042878f5217ac55c89550bd62ae42a78934833306641f2807f050e1ea43c4853b0c150f960cc87ad044e0f942ab855b8f522ad22abc00d156e154c38c868b040a19c450183691561154e3c287a9157224d4495854f956a003455b868b0d120814501834914f61b043178d3a8a772ad40068ab70d1219c41028a7b156218b45af4527a3721f4a24ac23f047a0524005847f09290ce60068ab70e3219c419c868b156207ec50144f7878213da19cc00d156e2ad43388ab10c5208120dfc719001a2adc102800d156e1a2c3448a0314f60ce40df43998732280a1e1c66b1561019634b855d00ca11a212fc1db0786279c12f44d789422ac2266c74712c10ece1d9826089830cfc48a44b3801a2adc25988db17ba310c0e384c106aa0a6c1088e9f155d13061aa840b125512ce0068c07156d11060dc8ab088171e4455a430b801a2adc342866b140617d455842a9801a1d5455b4289865a29ea10ec3eb01350846006867d156d) (q (ReplayFast.packedGroup 6 0x1902015c55d024500a627689f30a8e00a457087a90056291c15a8def0f8603ec26480c5015e3a1c0a48606805700a457087ab14ea27cc00c830d00562b3c0c68a2d0356236c5ee81990162033c34282c505861b4c50881c706ea2ddc3b98943009a0b2a0d5c7550031066637b89f30a52207c2df85bd00522b8401587a909da484421680af16ca052456b90df22ad0636015801905620e441078d98805700ac0c3c3910a1d00ae00c87ab14ea0c3416e854709da28b43aa88db17ba00ac0588e75033100ae00d86cb022e1eac3d4854709da14a42de85bf0dee484476680af0292469447491008053006c4f9854709da1c640c38029159e06343d9838b00562b740cc8e870ece00320ccc0cf174e1dcc28887d0831b13b41e3418780360e1420187b2805319f400c4007800e00a20bcd0b707ce40120b9c737066905a60b0801880371d4c00d878f0031006e00d83dc82c3001c3b58028808301044c2411594ca038c4ef401b822a006a096ca630b1e29a208ac115025905765508d2d14fd016611e8058814b12a405241158f1e10bc08a415385923e12097c38f0af504b63c78653022b0c3c00640b785a20c041fb851f06fa00ca009c01314b9029e03b821e80330064571404d872608f405b40219286117200fc1c703a9003601482cb003e299c0068ab70042287c0268aaf05ca236c5ee8317014e0dd493082c0814f00a4165801f14ce008450f84b314a2013455780a7047a1b0431782e511b62dec723858d12862d6c54640a780520b2c360862f0bfd0136096801f001a00a402687b28107357435786ab091a131c1d2404d801a2adc00f8a670042287c17288db17ba026c0418a7b00520b2c5bd812d155a12cc52886bb009a12246db8ed5151a1dcc4a1823d00520b2c35d8359014e2ac204dc3171e91013638c808314f604b4556801f14ce003455b8021143e0c5c17288db17ba238c45888e50f9200a455c80f317a223643e38b7b1252027c0da804d0d0a20dc44188a51406045404d89e5025e054c1dc869307d607cc0c68d331539026e0d482b30b3e026a0a9c12d155a007c533800d156e008450f831705ca236c5ee88e3116223943e48029157203cc494809f0e3229ec097815307862a040f9415380522ae40108a1f05ca23643e38b73025a2ab42e9877d09721bb42208a9c825f00a41658ab90042287c17288d916e604b400f8a67025e28e42fa818d1562369c377412f80522ae40108a1f05ca23645978b73001a2adc00f8a67062e04b41de84610882369a08aca030e32008450f82e511ca1f2446c8b2f11b62f740068ab7003e299c18b812d155a0b0413481c70352279401d811507e20a3c14c822f1abe0ccc51c4115803e00a41658ab906161a4a079c37f06360b0c3bd8e98816f0a941314083801a1a0c55b40298816084401487910d822ad41f281ab156100a601480831561018e3b9837500c63b52041c00d01e62ada014c01f14ce003455b8021143e12cc5288791156a045450180290daa1b5c5d38ed50d1229ec0a980830e1a1c3c4dc813f1aa5020e3a2926f1ad2016637b836a8053007c533800d156e008450f84b314a21e4455a8115140618b417288db17ba0c5c3208643038e076416081bf06ea05a40c387728043003455b8021140604bc3c880828043020c02c800d156e0084014909502f1008651c8021010601640068ab7003e299c1d48a510092076c0cc4021801a2adc00f8a67025a2ab451c8aff11ca1f2446c8b2f061a020c02c82e301ba00841ba83f3033a06a44f28791067e356c0f3402181061dd451c802114a2090c1024021801a2adc0108a8d003e299c0968aad15fe23943e488db16f60c3402c82bd12520d54158804920ae076c4f28aaf035236dc1f983f504960a9c0ae81611855020e02c800d156e04b45568021151a007c5338929157224ac16582b1072201243d982d50e321aec17f8e690eaa163446d88e311ca30ac5bd88b10f9213f420980830d2605cc82b81db13ca2abc0d480b717c62ca46db861b07e60fd42e9824b078505ce00f82cb0d7624ac0068ab7140619e4558800f091a39b48da4083801a2adc0968aad00422a3449582cb003e2ae43d986bb1cd21634533805907220ac416a82ff0eaa236c5bd84fd11ca1f2447188b1185636f415e892906520cac50189e5035202dc5f1861b0ef6123c75283c507e501660068ab7025a0084546801f14ce02c402c892b05960ac41c887b30d7639a42c681731856170417f830d0642129451c8a0316920aa45574059803e02c4041858d001a2adc0108a8d14ce016451c8aff11b62dec2808413033210047348773053608a40ea4401974e1b041d181651dea0a6a1ccc32b1ea501660068059156d03ce3c880f28107003455b8021151a007c5338c2b061a28e402cc0290f220e62010c0590aca08140108059128624ac1658083047a214a010c05912861594557800d156e1004495804903ae0082200c00d156e01642b2819880b31004734892b0f220162200c0590f221aec165421f8a32087c214863f23810f0e0ac8f32875f150c4cc439981e62ac219cc74d056a213c4ba8fa1167a0bf2172c00d156e007c6038a668553003455b866b01262ac2144c32b055e00243de85f0850f150c74242718e6a1594214815a831318b439780c323460cac0c44243892e) (ReplayFast.packedGroup 6 0xa94090453d8c861cdc0a7836c868f118c15a8cbd029e1a1c1a3848b20aa107c22280d88a771d94009452d89da37aa28bc4d70a2d061e0c3839105aa0b4c293c0d70a1d147e1e4828889830f9426081948577118c15d425396d2094a28bc4c700c1143e3098687046901ee03d823500cd133e1c88d4d1772035c16a82d9065246d2091c4631cd2135c2638061029e113c09180c321ea122c1e2449b89f20d3412183c501ba248a245c4bd091a002a232c19302a9112e03990c5001911066da8d8b227a13ca1ecc3f700310de62ae8bca86871d8400c42cf84260e1c279426b856a0e441a141a1863632bc1a64033834e068401941918e920f647bd807b00fe0abc003870b08ce3e8412982fd05023534356848500ba126c0aa8773059e02ba081c7671591037e19e8749055e001c06f84ed00ee3e8405783790a7e064408483d30f0e130c0aa805b099d037e3a482af01be0b243c3826b02060bdc194820281bf1e4c19e84670e921e34084813b1f4214fc66b8445098609bc06f84cf0732030c28b441b883628343478a84861304243a4816f08963e842a541738f220f8a037c2af0656468c29e8172808b18c438186ab02861d2415780070e7608b4184810900de12140228d36861318c438186ab02861d242628f7d08fe31ec8e0893b00b61ee2178c465000e1104184850f14321e5412580390e8a001c31887031fca0bc432e8a1d11b210cc7974099895e10844368873105a200c07680990aea1d9c245847a8a1f092c3c8868914510f2e21080bd0ff221ca0c7c52b0706150c1ea8ed500421b240c743098f22027217ac3cb1ba90bc63aa824a85db110c57041958f020b2c184834e82e718b40b94093855e1d3417c82f505da18b487a88fd032a1b4419481951a0e01841d1809285df1d2417840ab80be02aa10fc4f1043d0bb617682ee81ff03fc032450d80b62e22284c5730c0d12162b9848482ab15cc0aa400d8b120032279c585001913be867800c829f053c0064145828a003226fc5770019135e2d8800c89a715fc00644cb8af200320a3c147001905360a6800c899316ac00644c78b5e003225ec5f7001912ce2f3800c8957178c00644a98bc20032252c5a7001912562d2800c891f168c006448389060032246c5f300191206240800c88fb11f4006446389e6003222ec4ef00190ba6174888c85e30ad425540c98aaa032201bc74b006d087e2b2821e85df0bbc17842538e9e094a05fc2b7017d04f615b813c80cf1794033444f80be47f2226cd970031062624b818881cb18bc07244378c5a1872143c4ed050d097e19f825e885f134c19a43838b7a0e0a205c83105950c7626f8262862f402c1254303a4860c0214bd18f054d0a3685a8210841b418400c41e3a22e00620b7c745052d057e6cc801881ef2bc4131409d95ee092a01ccdb107ca0bfc07b8317063a277c01c8a6d013a29c406a868914c1035601d820c813b0f946d880f7062e00e453682ff0bea027437d8530807303dc18b80390cee2982039c583001901362c3800c80730f9407b8317063a277c8d180f7062e2c0401c80f71b620f9418b831d13be0bfc03e866b14d601cc026842502be0adc47482f70816030439880d4807300e46d883e503f225c407b831716020c0c07b403981ee0c5c6d883e5063a277c580828d00720c0c005403985fe0f9407b8317063a277c8d182f3160201f403980f7062e0c744ef82ff1b6200ec115803903c503de6d883e505fe285c19189d9085e03dc21b8a19007605bc15b853d041a207445344418ece289a21bc42f142e36c41f280f70cee28943418689144628a42a68368885f36c41f281fd23ee10bc33b8a18885f36c41f281fd142e0c8c4ec816f82de2bda07bc3e5062e0c8c4ec80f705fe3ec4179831707ca0f4422b441f8b160032181c79107ca0c5c18e89df01ee01ec17f91170ec600343b28a490ec20f44537815f0605102e0608d5a82df47dc0b78791145905be3ba8c6107ca36c417f8bf902de19ac5114303856a1aec21b800b07a2053418182f711ce30520b7c6bb007618bc6748ed511d2468c3b980c102de04a2106c1fd056e307401c820d169502760fe874d1fb62fc439b809c8517132c4ca871705160bf2203c53f097a118c2274401a03a19ac81143f78ec20c021f5c2a9044219cc15343e78e6e1d3c7d4434183520c8c30c860507ed006e00d834087cb006c286418b8036062a1f1c01b13010b6e00d82da8103006c04043dd803643ba1e2c01b08990ee600d904a810b006c04243a580361caa0a8c01b02a1070600d81c0871f006c8c3438d803641ba1c2c01b223d0dae00d901480a7006c029435180360d421a9c01b06a50d3e00d8a0e869b006c56143358036250218dc01b14e50c3e00d87b28617006c2b6430180362b6a172c01b069d0b4600d834c8597006c52242a980362b7a153c01b150d0a6600d856e851f006c554426f803615c2131c01b1531092e00d8a2a8487006c4f8423980361d42110c01b15a9084600d8acc840b006c57341ed8c62113a0f3c683146506fe00d8f13148a09bc53940878dee021a0dacd590de9066635584950d5106367c68fe8829307b4466403180620062091c38d0472184a039c01b14e619e44fd828d00e6048c52483d314ea1d8c00682210a61048e14683550f220f8a026c15f0d96))) (q (ReplayFast.packedGroup 6 0x2562064c0c909e2100a115c763070903263d4831f00be017405580f509e2032411581db074908ae18f805d00be0bfc07f80ab01ea13c406483b30f5200fc6b3822b03f224ba1d9c7a9015603fc15782ff0a360b4c07a81db248a0c8c4f7867d13d10c7e05580ff055e0bfc004851b05aa0b4c069806103ae03d2055c0ff06360c7c0554091855e13c4048431f8a3e090c18f88c5069d02ae18d80ff01560ecc1a7831f04862484068851b0aba097400489430e210ece17f80ff0156491c4a182af09e201dc0b441e78dbe08120b4c2d50a32108c00440ab815603ee3c883a481570c6c07f82af05fe02ac147874f09da05a439d81e7069e10dc2d6831f01f6090a0f3c4c909da03fc3a782af05fe01dc28c8e3f1f4201cc17c81f9091505a607f807709da0abc17f906505aa09741c883a31286145428c86251f4212fc0aa80ae815700643b1807708ba132428e801901fe0abc17f82d50156145428c8391001238fc253800d00e6064c31086a3070e09041fb40ff81fe06fc17f83c100260f940b440ff837e0bfc1e08365037e065407f83b303cd0f960df82ff07820f9417f81bf078214ea1f2cbeb061a26a21e0c3911bd1079e18681e7147906560ca8af506350ece0df856708b2065218bc45d060e393c00684f309323eca183c45d0a2a1464310849900e508366e28d7d0852250c81841df87620eca0b2c6d9025f01844a1851502e21dca052c12f014a0e2c1ab40a58ec604bc3ba80a50efa1d840ef835702ca062c3748ad9094219f4671418b89921dcc22e91f90d8e051c2bd84c509ee205a0b2c0a506ae077c3b184c90ee6062c0b291f90d8e051c40b41658ec21df4703868915b102963b184c90ee611742e185cf00e613cc1068165215e02941838ba6814b132422e84f300e604bc1f08e3f0fce144c28c8547014a393c6a6835682cb132422e91f91c8e059471f8518841b13243b9845d09e601cc10691f9060f051c1ab420d893a39bc3b08aa50a8644ac29b41df8ec6132422e877309e61dd43be876106ae051c5d391f919c619f456c41b78b3e077c451418b8ec604bc264845d0eea0d5c1b584f7098a15ec5d383a4825f1dd418740a58eea0d5c264845d06d613dc1e083fb03160a6428a80a5025e393c27984c50019062e264845d091615ca070c62d01c1013e24086ae805f003403981931a45006e1f287ab009e0f9418389270ee60f943ca820d0ec60f940c5830709ae01841518775062e249c0db804f0afa1eb401d801b05fe160c017838d0b1213d614f84f507110a7e39b814f06e100be01d829f0c620fe4905800b005e342a18bc3e5060e249c0c581b7009e15f48c9879500c2083418b8772860f006c18383e5009e1e543d6836b0719162690291ec860f0f943ca8307041915f600d83e50afa16222c3c4811d1d15f62be820d00360aa42c382a7009e062c3b1858b09ae131c030867f1afa08421c4c23d216213dc26983888b17006c2be820d009e18341b5853a8b0f006c1f545858ce608821c0c59b0b320e040ef88508b0308fc38586aa8adb43ac005847d096601ca247c4830a1a123a1fcc6310e0a161213bc2770d510c5e3b184d6860f1d8c26342978d521afc13bc48100c103063b9809d8ec6132200dc58104ee1a2414b81b70316006c18382f1145a013c1f2809d062e15b40dc862d23260a340d88dc507f203047fc876309ae05da2b6c27700360c1c0db818b07ca1a2404e83170b0e0a5a027c04f036f006c0db856d049516263d6834c809f0f943ca83e50b1608343b087650ec60c040098903009e06c426b85888b17006c18382f118c2006c18383e51206013c0d8858b0b22135c2c48a148b230bc4755458b85e2314a2c4c147018205da251c03b053e002c5f384a28aff051c279448f891e11f424184ab00e5006e165801b052e16043448276873f1204039428d873e10c200dc01b0afa08341f28765071628ba00dc2cb0afe09dc57d801b059606dc0c583e5051a161e8c985fa851b0b2c2bf82770cfa0a3200dc57f081615f410687630ec2006c26b8e468b0b120c35445838ec2006a2c0c7ab07c915fe1f287191c9915f63ca83e48af7051c00643f98076128c32b43638cea19c41a74305942219e456b42f780560f64250925512ca1c6a015c4f115e600ac18082f70f2a0d0a17bc109061d00ae015846f06c60bdc2138645038e2be40588b8f0af500ae13a802b08de0d8c21382f715f2393c18281b707f200e2182c275005611bc1b1842705ee2be4727824b04860c54182831b05960fe6475829a85ef11bc1b184f104ea00ac3978737014e1c5487a8ba70ee615f417b824b04860c54182831b05960fe479a42f785fe06dc01c83f905ed15f623783630e2a2e9c3b98375084e19240e384f1014e02c41b48c710af70bc4630402b894200ec01545798ec600622bbce690a7515ce0a784f28ae31d8c22e44a588ce0a3a195c32b0f99123e24784a500c115be24a8e688adb0c14121456b86021e4c1a14563884e02122afc7f11071156e3b982290a31154e1bb80128a9f0b5416c81db06a1152e003876706010da618083f7003204263b38006805b1d141b481fd16121c345928109056e00b417e44bb89e21642251c1b1094507ee31686ff03f60a84330872d0bde190220fc14f024313cc20f84d7098e121c92b80610976) (q (ReplayFast.packedGroup 6 0x117427983691f65037e2da83171da9024622e85b5057e12a472784f280cb289c4f68a4115ba039c8af91ea805f019400485bd04e200bc0c880fb01210326776800681571dac524409180ca00242de802f1fc202441d0839101be0c3c0f686c70b7a11742408073001a0e1c0c986e10481024603280090b7a00bc2ac844680eb1d8c08e402f80ca00242de827100ea1e4408d802e80ef079c1f1402f80ca00242de8075005e01dc211815b0e6a024203bc06500ea1e4c11c407580ca0e441b281150192019400480770706114c244839106ea01d4055875511b2238c0de87c711620edc3b1830f14be2aac562871907562d840ba81a91a66080430c411580ca002403b84230b7a0e4422e85190896120414d407780ca00bc107811504d61d3c27682af07460e4403b873b1f420554057411580ca0e4400483a1005e0abc08a820f05361d3c27686d10b7a12040398fa1097a122c0b48da52195083e0648306837b23943e483b70ec63e9c1f9411581920c3a017c065001216f4138839106ea01d4055802f000e1e440de820f0706045418f82830cfa087a08aca3114d21d5464b8114863f0c7c59091cb11ca1f241f981a90ed6277218fd2411581083e032802f0f22083a183c065047300242de8299088d087e87d8a5a837b1e4c017c06500120e4403a80ab01be0324187802f0706116c0de8480805f037c03280090b7a09c410f802e837b06f43aa402f8192037c187806500121b1c1c885bd04e20e8c22e8481089600bc03985190a2a127c14c848b1eda0f72064c0df00ca00242de82710192087e3b1821780622b3a107c0090b7a09c41d241bd91b22cbc3b180d194ea27cc0688a46819300242de839108ba120422580c881bf09ac03240d388ba0cc428a40d194be31ac55540c98b7a0c1a032c0d301a2087c24b820f02e6034c24b820f00ca034410f82d9236a01d406485b50eda0c3c1ac8e4481a7019406980df0b6a250c2de84f10eda06f41579233109e00f410b879101821584128831f047249fc2858470847311442618238863f13a44de82398e121ab210bc07501be15940de894324660c9426441bd81be15944a180770379075e158808905922baa06fc0c900ca1dcc35d8e4709e2125c5ac8204819301943b986bb01a60324187406581a6037c3c880a70f26075c03283e283af037c053879100ee075c15782d506520f8a0ebc07701be029c3c880d303ae06f44a141d789e21dcc28c84230db206f624b81bc81bf037c24b820f014e085c0eb84c8842f037c0698497014e083c8f3845d03af1d8c0af40df81a601dc19180a701be13244a184f103ae150c24b81bd0e9e3e8443e8539015e11140c9850883af037c4a184c901a601dc19180a700ea0d6c264858d00ea02ac0eb875511b2238c59788b1063d037e03b80d301be14741d740df81a601dc1c280a70ee612b406f84f10a2a146422f849705b20b541a882170cc208e442e438586460c3a1b4c00d1b6a13ca1add233064b1d8c6cc431f864a05d418f4343861e1b4c3b9433188ba112c2208512864716d406440d381a6159407d832283db1d8c089415588ca055429f807d03d90c8e0698565099201d43b186bc863f1d8c45c861685e71d8c15641d78aca16f40eb8942837b06f416c41d78562420c0dec1d707b905d62e285c91555037e15782d905aa0ca41ad40d381a6391c3b986bb0749034e0698791014e0e92069c0d30ee61ea41d28855043d034e05380750d7a13c406980a70ee60c3c369838f1c7e05d2069c0df01a613b42a085130e521dca069c2bf01a63bc206fc0a70ee60c3c06f86d1085905d614d87630af504a63358ad681bf13b428c851301a61504094407580ea0e44004877104e2037c2118174832303441cb40df81f60e32060c2af045a037a03ac079037a01d42da87930aaa47e400c85710b6d01d603a8079055e030400380a705e6250c9198561236a068c07f40df8322037a179c2af0ee60c7c8fc40c180f2006418786bb018106f603a8079055e0bcc0de85b50ee647e4723831f8d92034c16c833105a906f615482a7055e0c3c27881bc85e71e4435d80c1003101e62b5807884e300241c884f10daa10a413884170a3109ae1c8829a80f3152c18783010f220d0a03ac0750b6a01e4064c555088d01e61b480750f2600642da80a700f2034c8fc839100121d8c22e8481089501e63c980190b6a1d8c22e84e50a32188471f807280eb0324053807500f215141f1421982861c0c44e41bd96b2161203cc3a508d20f8a03ac0c9061e001c1a682cb0636090c03a858d12861dc44a5828f092e3d9c2b0807903ae0d4203ac0c906d20c3c03a8105800e03fe3b58012811f023c3628c2080eb0e44158808923f206f4069807502ed03263c8801906d21aec04e8576817f14ac23583d5067a3f5491240a78aca13c405340ab85fe03fc157831f019216f405f84f1015601dc08240ab863e16f427880ab014e1e4408dc383074902ae055811a82d31b846ca40ab815602fc07a831f0192017407f83db02531b4c187411b815602fc1db832306c904160b482990a2902fe18f85bd0192017407f82af05fe2484068826b0a363f841c284f10a3212648d180af020a04a410c80bf05e61d24844811b02aa180c039432194ea0c84508439788460e5a1c2c31f079203fc15780d105fe) (ReplayFast.packedGroup 6 0xe0c76a85430e8e1e440b286f7017d02063b38a8280af015c0088791040a02042a5405780221e4402b900e8067185c30a84d509b200ca040c6f716b1015e0088791040a00440038767013a00bc01c875511b21f1c04085210866107402b409d805e00e43aa88d90f8e004400380810a4210cc3c8876715b210741024081804200443c88007024e03242e2836680eb03ec008405385e20bfc00d831300a63d5a018c1a70b262fca008c075002200c452f8acf01021dac22e4081805e078c5168a5f14ea0ddc0d588db17ba0b0c05880810a8614543b584c8810300bc0f18a2d14be29d41bb80210356236c5ee82c30162006404d88e50f92238c458830f0e3241ac1048ac515561dac6ff8377128a13e426485150aba27cc0d48e5b06f6020413483ab0b9a0d7a018c0110a761d8c03a80310a86004426480d306ae1d9406d80f080631d8c017802100721d5447287c911c622c446c87c711b62f74008807509f2132414d802908ae2d9c1ab8ee90eca1aec5278a4914aa1dcc29280f301360dd406e808117360b0c0ce81a903a202c445489dc80531d9488c401189e201d40108011003229d41878ac500620e0c0148ed5013a02942c6894317c6170c3b386f715ba08f406f80670dc10296010803100ea0e0c76a85430a2a1c541a1409d818a0292018c02f0022078c56781ab11ca1f2447188b117a2236c5ee8075013a1d9c0188adc813b2aac00c8021158a29d44a2802f145a13e4264809d019e27cc0d480b5148e0ad40ba83a7086a06446c240b58352039c04d80b5010102962a1802f0992033c0524011804200443b180c4802300441fb40df847a0e0c5758d950e5e310424240118ec601d4010802f0992031406780110a86029674881710a29004601080750992033c062802f007213e404e875511b6238c4728bdd17a222c43e4816901be004405282b502ea0e9c3b090290a6203cc46f819186fa0202067c55d06f2145476a80cf068505d606284c9005e05d476a842306f2146472782ce82eb13241a1814706d90296017802100721d5446c87c7165e2dcc2988761154a29048af852118a20ef43be80a5042a12dc03688ca82d30084062802f18c10316264830f0d7603143b940df80423ba2062c1151da90276264802f0b8613cc0a3834307263b54211847280eb13c406f8763018a0274017802109f2132403a85c302ea05a412183350636092c1088013069a0c540d483771cba216442d883d11620dec16081d3010105a6010809d018a05d401780390eaa23943e481690446292a0b4c02f004200e404e80c50eaa23943e488e31162132403a829b0b8644c425e836502ea1d940b489dc82eb1324294852d1c7e112a0b4c4c90d12296c37086bb0ee60dd41a040c5818a037a0aac74f06720f3c1e88fa11f1a14fa062c763018a037e35e8018818b008404e802f099201d425e848b01be03141fb40df899208fc18781690d76120477040c58ec22a0c3418ac88103185c72a81b680eb01d427980730a8e393c71f8080813b027406281130ec6031604e829b0992027402f8021005e1aec3b98d31085a146428980c50531027602f8021005e037c264894302aa0274516801914ea2b145448aab180e23643e3870114122b5a0aac0df09920ab404e80df80be008401780df0d761dcc76a8395022a15e408a80390eaa23643e38155158a2a2455581750e022b5c0fa84e321ee38fc062851882ab1d8c08ac481029e003206fc11515ba1d9c06f41158ec6037e06f8519029e0da206fc021005e031406ac2991c9e0da428940d1828e0da428c8513019e0a6202fc30f00431e4c3d484f10041016e19980d48043016c0178021071a016c579802f00420d5c08e40218b6a15542728af3018a144c21180211c9e034202dc155003215c401781550032016c29d80190b6a017c0c887630229017e1e3805e80ff19b4110405f80321d8c2da80df00fe1dcc1f0805e82ab13c40aa805b074a064c3178fcd05d905560aa835683270a6c0aac5b502aa06462ac819682ab016c1d2811b005e08ac08a411b8c5a42ca08ac5b501be391c3b981150123051c5d3407f8b6a037c08d91f880bf0ad403f805f094e146472786dc80ff0ad4030825506e2393c651405b8f2616d402d855909e2065a03ac45d1d4201ca02dc7a900fe00bc00d805b06360b2c00c807503220a3a03ac24b048615542da81ad108a2f743b087630602117427280b10042154c161405b80fe00bc2da805b01223a5403a40d19daa1bdc0b28ef90ee5016e0c9807f0aaa16d48e588d9165e016c01080d080b7472c46c876302a9008602d83930041016e8fc805b00410556597819300fe15542da802f08ba1394727800d09e6120c259800b02aa037c080419380fe155401782f30b6a117428984e502e3393c1b4407f8f5201fc0b8801883231d8c0484171805e16d43b1876106020e9472380df0a7501fe03f876302b718f4544407f805e006c2da80910eaa2364597807f02b605c4723415b805e006c048875511b22cbc0ad817181be05520adc07f005e006c048875511b22cbc2da91f9023605561ab80d0823711742bd81471c7e3ecc279407f805e01fc06f829a812f11740b8816706d2146203fc3a5005e117401f82e50b6a1dcc18b86d7022a393c14885190c4218fc039848700fe025c117841a822b)))) (q (q (ReplayFast.packedGroup 6 0xad41c8809c80ff1d8c200901d00fe118c2e18003002202d401c875511b2238c5978bd10eca031c3b0915f14820b8c34180dd150606e41e240c782aa031c70b8124818f0f1406e9258816b019c001801101020a6a03fc07f012f173c857409383fa024a040c12307221b4c0a38ef480ff000c774406780060c3a032c4c7073d0166217890e809b2bfc20540419912027c2cc8e6280071ea4001402f8b2e3992001c041005e000c026806700b2019403f80b5060901fe03f802f00ce0134001805900ca18bc36085490022025c74f83751a621dc411491ef02da020406386711526453c51240c7952e28a401a89ee810300ec095407f809a00bc072805880cb18bc36085491d6611243a580c70e0a3a7c0798425090a4a8a02cc29b005f000c026806701021b04317802f00fe019486e80590f96054a02cc11b01b2391c02c893e81b318bc76a84250a0d020600180670a920204179874f08c612a48d8408181020bb4821808108f1025e3b989b10c8502060338003009a1124316874b01b220ca001c003003202d40018019009a025c1ec800380060134033808115c2045c0978443020203ea097c29b022f02045708003009a045c0178442823718bc3608d3b0691045e1568ae100a2110a040c0810169040631786c10e9a371474f8425254641cc24240fb856e11f44274081809a025c05a8763009a000c821805108f1000e02680670006006c0df825f0329000e0018041803202d400c804d012e0f62001c04d000601040408a75148e1d5446d8bdd0107297c0728e9f07de28b2040c0b50083000c017804105d9019631786c115d624fc7fd40418006025c026402f809a18bc360807f00ce371474f84251daa0d2437b88ff0105000e298829b00822b8422180410eaa236c5ee8b7b15ba1d9c026806700222a6c24a8081005e2e9c3b78a2d0006051c0d981770162374a020c041204619c482140418ec6013431680670c1a004424a804101022e9c3b78157028e1d846308939152a2a948af875511b623644728b7b17ba2cbc3e4824900ca06cc0bb80b109fe140424982b8810302047c38dc480830e44136804121cd03ce23184a90a6903b622484b480ab015410240eb87ea32041f9404d809a0ee206fc4af09623c2a026c04d0169031634089fe809b03143b1804d040903662248549065a17b419b81bb24321bdc8958fa1050a3e141b940c587b2047405fd0430cfa407204ecd4d1f1e133c8da908c80ff0ac41c88e69030a020a033c06700fe031405f801880ff0314153821100fe031400c8067016a1d8c026c631092a027402684b309562bac050800b072a051c08040c5818a056a069c7fb03e60ec407640cf861a3422026c7070e0a0134259800a818b019c1d280bf812e02d2026c7070e0a002c0a6804d09021a6c77040b58eca189a054c5df01d63b12050c90304ed027624a8020812f1d8c31786c1091e1254040856d09023b52011c02304e602460a486f0810312543b94073828e3bc2033c3d902b6410c031c68923b5014623e811a805f0e440174041812215ba017c56f0dae2e9c0a390e6804311f42b94011804200bc00887910082152c360862f0942158a020c02f002200843c88041020a1b041f5862f0b021d14381806316aa0632020c02f0a96008601780190a760084017801900821d8c22e80c480830f64017c041002200bc21384a10f22017c028402f8082058401740638c5e1d1410c402f805e28dc0208791005e01ac0034051853600be02080110f2200bc21384a100a2017e360862f0109014600880410f2200bc01584a1000e04e41b087670cea282a017c011005e0104178803900c61b0402882c900be1ce47758b8b011101463178aeb12860142031c041000e020403180410f22347a031c0410976004202fc62f00a2250c575877f0df1014631786c10ee63b2c76a4041808229d45f5804100ce29d2020c011004200bc02f86cb00c601042138bf5022e38cc39a855b0b1a11bc8358dc905be294c5f189dc8083018c0f6806300a2004401780390eaa236c0208bdd14be310c0e38e9f0535010601780210082018c264801100be1b2c3b980971a6201cc25e848b091a0a6c37084e70c5e09e439640739a621174279807302ce036403089c90a7e09743978908812f00e43aa88d90f8e00a43b290c880c70144008805f0d960104017803900c6025c2138bf5022e38cc39787350e6e02743aa88db11b22f7459782c7128611bc3b8825106a602841b883a7041644ac3b182f921f10276143838304ea23fc23b4097808241ec033c76300c70144008805f0d9600bc01c84c908ba018a028c051005e115a028c02f145a1d8c010802f08ba03146304041805e00e4008805f1cbe071c0208051012e0fb412c405180221b2c72f8887094200bc2a88ed50dee1dcc4a18d7d04ae094435380a100ce34e405480508083004402f86cb1b8a221c0178a2d00821d8c04bc6cb1cbe221c31684a1099211743b991ef04ba025c0b3812f06b21bcc2798f9d03021982020c0110942008401785511daa1dcc4a185bf0a1614446be825b05a2010202bc3ab18510046008809d00ae041204ec0570022001c04e80a58ed6295204ec05700221e44003867d00d5015e278805680eb001c3b38abe80af004402b8075070614ac76a83d5013a063c04382c8813b) (q (ReplayFast.packedGroup 6 0x22c3be83bd00d200040fb408b8b8617542798e8d1e09014600780110d31003e001800900721d5446c87c7165e2dcc0338005001e1f1434a87191dd21d945178a5500e21a0c52780db1495003e00280670d761bcc31886a90902053c00782970dee3b541b68bc309ae0082004c067000a014400480818eca03c2028c6bb029e0e44734861309ae131c8dc400980ce001435d80030de618c41fc8f270d56120424b80092382135c26f84d301420a5c128823b05f60b6400580c321ea05ac0cd4005800a0f62012c5990921001600287250ece001614d8081000a009405a80e6804b0d540408003004a2afc0088a9514de2b7449c8067000a1b2c55280510b9e2b440458039144e1d547858d6d11b6236447188e5087e10e45ee8b730f8e22c43e48a830dde045c04982611416208c0e782370392099a045ce690b1a131c5f1832b13d9020614d80250006019c38c8add157e457c520830314de2bfc46c8b73165e1f1c0388aa511b62f74002808115a2022c51380c70cf2282a045c0250006019c38c8add157e457c520830314de2bfc46c8b73165e1f1c0388aa508c60014365808b011a122a040c6f7057501c62e780a90efa3c2c25c8273042a0242012c071000a019c00180250ec229d404e80b501ce297c0408039145a41ac07a875506ee122c46d8035054207e45ee89f318860ccc6a340818ec20014012809d00ce02d40738a5f15ae1d3c0018ac514ea251403886cb00220abc06680810732170c245832114223e844f982650eaa06a45f188e111c623942c688bd11621f243b9861906ea24141f98293074e0eb413d82fd04c207943758106813b027414d40818d962494955909502821cd43b88080813b1d84012810115ae2aac0018067000a042c01c875511b21f1c04e8c2f1512024c4694117a06a3a9c0c140938d96024c23e8fad029e180c35184e1098a1cb400682a50a2d042e09888d282030014028829a81eb0adc2318067000a1b2c09080b501ce1d3c39d8fa120aa101c0a284ef05161cb41528cc100c203ce263877281cf1d3c15a8fa1029e039c010848b079e3f02073c771068d0336231874f1a263e840c486cb0a7e14e4137824f08be094c32482cd03ba145c3b940b5856e0aea040c44108950096038800500ce000c3b08a75004a020451680b505362b5c5238aff11b62f7406388d28003000407740c788c61b2c20f848b029e031c3b9868709ae131c39b88e8818f0dd43b88bab06d2379205acad7148e2b1457f88d9165e0c343e389451556137414d80b51e1610f415583a70dee053c109836d070e1dc401040b595ae02762e188d3012711f420f408194ea291c57f88db16f6019c00286cb0101023615883911cd2132c343408b80ce001436582b1072239a420f84d7098e01840ee804905a6030c1a84081853639a42c684d7098e053c27f80610162113a012ca75148e2bfc46d8bdd16f6019c00286cb1cbe37140e38413004a28b45f28baa804b13f4012829a80f71d5457f91cb0982440a038c011212d01be3a58fda8047125c06182d6800b0f64033802314ea2b3c002844d15fe024a002c02315ba1d9c0118acf000a04a200ec8e317a2236c5ee8b7b0d060aca002c02300de28b40018011153629d456288e317a2236c5ee8b7b159e251400286830d0a02d2002c64b004601bc51680030072004454d8a75158a238c458807119122f4446c87c711b62f745bd8bd9159e2b744a28067155636dc3b48ec51e16297c04d809f10d6057c3418685011a2a241598a47082201ec00281cd003a10845cd80df06ea18542c684fb18ca18e203dc0e911b62f7404d809f02b210cc46c803911ca1f243e38b2f00ce091c21d86f704c2034c6af8d2f07e207941ba88c90cc201ec393815080df008c56781290022008c0018ac500e2027414d8a7511b21f1c0338081155601bc87b808b02bd02765678a7500ce0c841868093948e0234094407180462b3c038812881170ac41c8833f20ae3d7c16980cd098e47c2038c02300ce022c046815e80df1d3454d8acf11b62dec6db8945013a1a0c04983d1079e2a244f9854d00de01c2045c01100462a6c0018ac5159e0a6c53a806701160204630868511c62f4446d8bdd16f6251434180b595120acc0dc89f28117008c53a8a47061a004454d8003158a2b3c46d8b7b1b6e0a6c47287c911b21f1c5978bdd128a2aac20885cd016a022c733809b013e05640f981df1abe34bc1fa81ef0c1e042a05ac02314ea291c1868003158a2b3c033868302be2a2410480c713e600ec19f921d0169031e4718bd111b22cbc0d480e704fd024e15e88e50f92236c5bd8355013a0e9c79d81a907be247a011c763004501fe47188b111b62dec2c786cf2391008e2008531203a01fc03380230e9a031c34e86830eaa0bfc01c82af08fa1cec03780f501262782063c07f00461d340338765018e118c3b08a59056a055425e848b0a9a07fc1e782fd07ce14cc72940c780fe000c46c87c700ce1d84552829b24f6148406e84330d0a282c0fe827d13a1008e01180c70d062bfc8e580d9837228ca063c02311b22dcc59787610606457c520877d0db63cfc34181e51fb22a0a011c64b00ce1c6401187550ec20c0a05acf5f07220ac487384c70cca0b52011c8d916e62cbc3e38761154a0c0c8af8a410a421df425b8022813b) (ReplayFast.packedGroup 6 0x4400182630002001c1478023000a0d3416d858f003a01940078071038a080c03b400f801e000401180030022098c147800505b6001c1a6858f003a01941a7831b055200f434682a6807b18b4131828f05b601941a6826d086201741448243061600f446184131ced019684a824f00ce02c415381110441007600080070006008c00e80fe8047000c0008007000a008c07f8003069a0004003801104c6163c165828f06360b6c66a824307220ac400781c3055201c4360806506c60882011c00102e6008c022c00f0409008e001828f000a0d3400080070022098c2c782cb06360b6c66a824304220114153833f0e8a01c4381863101960d7432f807d0046427c03688ed1e821aac24e848480e3000c03c404580060d3400080070022098c1478f0f09b61e441544031952619e44ff40038002000c3c980310e920abc03886c10c5e23ec060804500ea046403bc0e50722089c177407581464252022c0c1055e1c0c022814302760e442628cb90c0501c6001803105360abc000874900220e441e9822703462fbc0c38557046a0a0489582fc80d7047c53285250c2e05f4034c58f09fa13fc2e286f50eb62d3c0878bc708aa0262033c2af0652086a018c001000600c43178067099a0392033c00300620394000800700ce000c01886c100ca1e4c31782bd06aa0e441588e690b02075c0448aed1d3e1634164800b0eaa076c61586a9033211fc46d88d911c6025405884751772018440d8b2f1162153c1d38157021a02f43f9880f1dda01a430b81330ae901a62e289071115019e0088001000600c436080650f2203da032c62f0e8a1c0c31b86ab02c63f6a018c0310002001c3c8804982721d9c70940318062000c032829b0002001c1c882b100922bb40588f5a80cb00043c98074809318b41c882b11d520124056850e809b1d9c54a403180222a540848000800700043c880030002001c03280a500ca00140008009057a001c008806700d202ac000800700621dac51740318002001c3c88eed009a23645978031040a000434187910e0619f452d8a85019e07940764031809a238c45888db11b21f1c3358b7b09fa106427f868300d613540188505149d00c607186f50eb600c407483ca80cf01940028001000e004403380698bf2001a032c005000200243c882bd000e00440328a6b15762b2c5488a3d009a236c46c88e316f61f1c45880690b1e13f4535830d1eb6057455084530b8a038c0188bc7004a0bd2032c0010f2208cc00080090f220194034c02104090196032800100121e44034868300de013446d88d916f61f1c27f80b10092081400083910562022416480070e8a18c403681b514f101be00280c9000101b61c88001056202243a286310196075c0f0406980ca0004002800700cf163c776406580220004028c79106390086158822c803b0abc000801107220f4c11384ce801300043c88008801f1e4400040098002001c0818001000e19f41b040058f260002001c07705cd00060008579001e000c01c800100ce001435d80110eaa236c5bd800915362b142c784fd082632fc10b400f800215e4007800500ce002400e8321167617d4595401d800200440048a9b00062b142c78067000a1aec3aa88db16f613f42098cbf000200240898011000600240008a9b158a3d6c058800f055e0e4416a83291b31003e00085790042006c002800f000200740334021800215e40338005001e2cec0ca8001003b000c008800915362b143aa858f11b62dec27e84131cd9003e002821700131d8c000c00500ce000c008800100120084072800f1b920074009400f856e0144010862f0d7631dc74f847d19d24a8c0ec88e90906135c0a28773001e1ddc09e8602803b004403380050002002401080e5000600e415b80510eaa23943e488e3116223643e38b7311b62f745bd86bb14be29245298a152232293c07d811714ae1bbc00e405188c61d3c47d401d949a399c52b8917149e009426e82611d3e05640e38894801300241c6800500020024072801d177a004403380050d76000400480e5000600746e48e9f00a21d945238083164e01ea028c5b303f623b200ec00300721f14002869500ce1c640088a5f145e245c5248a4d14a6285457f88db11b2238c4728b7b17ba2dcc59787c711621f241248dfd1e7e0b8c03881e5149e014452b867908c207c400e877d18ee1bb4229802504ce0f0c540401d95fe23943e4801c80a31bcc0374001800a000400c8051004214ea028c001003214ec004c00500a2001403386bb029e3b5423e806500122f0c11f829f207d002676a836f047a00243b94065829e3b54007823d11a10006002821700ca001400080210eca2e7a032c0050002008407d90e08043053c0108051898e11f408a4021881a0ad476a836d06e211f41e8823d0016018424184d70af5003e03284f30013135c0304001800a085c0078081001e0004535866b14d90006007800122a20ed41ff4001800604d40028067029e003c00480390d2a1c64028800107fe00140a7875511b22cbc17180dd0dee11f405780b11856163401081151daa0db43438898803b174c2ea81e900da200441b80eb0352183c7468c2a80031d5447287c911b21f1c5978b7311b62f745bd8059158e28fc5128db700e20b841718e670492056455187fd104a231c3428463003a))) (q (q (ReplayFast.packedGroup 6 0xf40208bf8807b118c01c803d03b2145a020c02d004a00cc01a85c300361d543b1846311b62f740098041038e076428b80391aa232b48f44041805a009401980350b8600bc3b18013053600f62318001071600e43b6851705460a74103853d07f6326a01cc001071601cc279403580361d5447188b111b22cbc5b988db17ba00d40004033805e004c13a8c1a805f0094016801b000200bc3aa88db11b2238c5ee8b73165e22c401985c9006b413c3b280150f7500ce017801b002600b415d803303b2145c01a86f717f100d600180130eaa00cc0e382bb08c6236c5ee874b0c5a0b04162837501621dcc5d386d5011e0f1425e864f209e39bc2bd403388c618b432183190dae2e9c28b8369028e413a017c74b002600b42769253209d00b6009802d005e071c0ec801b0eaa236c5ee801305820dd472387630a2d00be74f8012805b1d943b1800b142900a6000814f11d5005e3b1801706ad00960018ee880470d2c4fa402192060004318836b07f2131c1c48060803b00041c582b10012135c2638061047a35ac30983fb0f5d005e26480088027004c05f401580b2006c00083e90ec229044f68a27077a00d465681a5049a0e040cf401380261d9482c40138ec6002a008c00107360ac43f785271815003e3b1800b00521f1c40a400b8016002623e8008801700041c584d7098e240c030823d09e90026000838b0ee647e42bd84830d421bdc27b8f4c800f00041c58763099211740c5857f23f10016000839b1d91000e3d6800180021e4400a8001000e000c002834d004603fc00b8221001218bc36080010e920aa40088263000e0ad41e988fb1ad6002c1ca8431054e276c252400b856a2fbc04482c90331000e00a82a90002001c008826306360cd400182f10596006c037858f0046002c0098377075222340078e03108a215c4558c691bfe015c1f884d5046207cc14a87ff00821714746400b8046002431786c10002000c17880070022005413182cb0636006c037858f004a0aa419a83550b02008444680b90166090c007884510ae224c45585cb09aa00b40258245052a02dc1f8819d074e0ec40ef8811105a04dc0178747003a0cf47be878d001603e41dd83eb027e10c2017c04b000e163c26a86950c1a0b2c19a828f05b62d3c2908433005e0884308843d039611ec5d5855f0ae900be31787450e061972007c00100220054131831b0012000c1788b7b17ba13f40078baa8043008c03780030036005416582a90042211444988ab002a0c6c00080070022098c2c7800900060bc41be802d1c5a223c4209261135900b600a831b0002001c00882630b1e002400182f1004a18d4016874708ce1be2016c58f09aa172c3068335051e0b6c66a875b1a5a2d3c020803301a6136423082e102b207ac45f869080430024000801500461b0431780070022098c037858f16f613f420980210109008e03c801580021e440018001007201bc3aa88db16f6001c011858f09fa104c00a800900be0122011c01101ee005600087910029005e004800300021c0c0168ea2802b0004003800300721d5446d8b7b002a0024037858f09fa104c0108767002d00862918008802f1d5446d8b7b11c622c47ad88d90f8e192c31a8ad90676005c552868903722a0a00ac01100020054010801d8012000400886c10e06050c75990711b89005600080030022001454780390eaa23643e380090c5a1d140038a8b0b8a1484219865d0e060132004c0010f220814000800700120c6c001864b002a014c07f401580020014004801100060bc43c88007069a098c2c7831b055200544038893115600740a5828f05b634b478e82a70046090a00ec2a90c96001c1a682630b1e084418d81c107c619fc00e81b908ce090c24d85c3034100761a6858f0596009426a85cb066a0a3c16d8c91169e1d6c290824309a213640748433007611b420984fd110a223c3f88841003a06bc04f886f101e10843b5840f026e15d2012c0bb06fe223200ac007069a163c108831b16f600bc7e186cf1c5a13f412182a7002a008e02d83e2802b084400a8bdd0e8a001c1658bab06ea0ddc00983e30ece0c0406583d7010d0026022800905ba000c00280390002001c3258023004a29ac55d875511b623644718b7b10361f1c45885cb00d2052c5504025804600440008009000600143c8864b05ba00e417880070eaa236c46c88e316f6206c3e388b1004a29a409682eb0d9e298446b806a804b00e43aa88db16f6238c45888d90f8e206c33e864b05ba001c56085cb00d2052c5534023802200240028a910022000c01c80010ad21d5446c87c7151e001c0108023082a10cc37a8a8b061205bc7f7402383fa0312010c04d000d00260018005000200440048791040a00e43c88051248a1d5446d8b7b000e3bb417887030c96238c45888d90f8e1e440118acb002e008455040178b1e135427e85c50dea34b45e38025002d008e3aa88e311623bb42e588db16f6163c7068fc3005e2f7446c80590b2a1a0c174809b013e05643fd888100461474077803d01b248e201ecb2f05c619f410e40238eaa236c5bd85950cfa163c47188b1024e2a9c03f80df0c29008602a81c0803b074c1be8baa801f104c00f400380060004082801d0002003c3a382b10a5e01c200ec0011682000c0008007001e01c401080fe801f) (ReplayFast.packedGroup 5 0x84009800f0ec6003401480070002464c28b801f0535003620d800d0006003c3b18013002e0a6c000838b077e23ac0a38ba706d6145c0ec853c802f005c00fc0010d8200243178e47124e0e742c3400f801e410c00f800f0ec248b200fc00f209e1d8c00380010026007c8c9851700760d14007801b00060e2c1b58ba70eaa06c40a388db081205dc5ee80b10ec2289c16281c7045e0ff42eb401f80c6003e3b180130012438c0098763001200340038003001e008200ec00106ea249c1608425003d002636080010012145c2638040801f18bc000800f2326007200ac5171c8d003e0058c76801b001c009876308ba13247218763002600bc0018007209e132422e836b032e2e9c2a380d0800f003400387630052438a006c0070026000c000800f002a1d647fa8633064e035c0ee876308fa145c5b48253001a13cc26286b7070e05ec6314015800e00543b18029209d0056001800f000e004c3b18029002a00866e487f6802b00a43178001065e005474f81d9003b145c01940158d8218bc01f80151c8e005e28b84c7085648a200ac001124e0e74202804f090206049518224801f001c3b1802906ad001e0079043000e003c0018a4313de0c443aa88d90f8e373459788db17ba2dec54b8013002228a40028a0d0ec600740108a5b02fe2b4a008c0b91e1227141ba8034800f003c821800721c5003e0098003002e003c00a8763053600041cd801105620fec1b680d7028e428c5d3851706d5008623182bb0e9600dc01e4015801e005c0098763003a0392007c003002e003c6ce875511c622c446c8b2f16e6236c5ee8dc90042009400a8097004a000c00b800f1b3a1d5446d8bdd11b22dcc59788e31162372401080150b861d8c0098463008644cc01c858d0eda00c40118d9d0eaa236c5ee8b7b2472011405c8c05138901166cf89ea802b1d8400a8a9480871d8c010801305761bdc14d403d81c209bc0bc4021801e005c0018dc90002004c36087631b3a1d5446d8bdd007a145c263804116f6008433890e0808318bc1c484830a1900f6723800906ea03f2010cdc9004203f48488a1513ba0dd465680b9006b391c0e3858d0a060752010c00909ae008200bc013014e004c00b82f7006a005c00182990ec6117426480d50a2900d600780130ec6132474a841a801f004c000800f005b0e6c0214005892e0012007c003005a003c01e8ee9012e00d201ec00f000600b400d801300561d5446c904f205a004c01580030002083427886d7174e250c3b180d0801f000c016801b0eaa003c46c4033851a391a017c62f0d8200045fa8046805b004c0168025005e00cc3b180350b86)) (q (ReplayFast.packedGroup 3 0x464c218851708fa128c14d857b098a00e2007c00502b500360028ae11142001451689f31862236c5ee8b7b148e001c570800d153627140e3844313e628b454d80b90632104c1e6400d800a000c0038ae1005613aa004c005055a000e0028ae111420034003862f0d820014516801b00062b14000802f15361d5446d8bdd001e00248c9801d00290026004802f18ed003e3aa88db16f6163c5ad400d800e00145238a2d13e630c446d8b7b17ba00440178a9a800f0474002c0010026001c006839b000a0a2436a876301e500160038001001a009c0098005083500360098763001a410c00490e2801b003c3b180030052) (ReplayFast.packedGroup 2 0x10f56000c00080050f2a0f62002c00300021e5400c8763001614ea001c0010f2a001457088a1000e00040168003000a371a001c003000e001457080010cf6110a001c00515c222840028ae10886000400683450012000c003862d001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2158521 : (runProg 6 (evenMask 217) (s2158521,get4 s2158521 0) p2158521).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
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
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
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
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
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
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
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
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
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
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h44 h52 h58 h59 h61 h81 h97 h122 h126 h128
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u125 := (R u61 Z3105 61)
  have u62 := (R u126 Z3158 126)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2158521 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3427,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z945 u81 81),Z4038,(R Z945 u81 81),(R Z945 u81 81)⟩,(R u128 Z1626 128),Z2429⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3690,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u71 Z1148 71),Z4107,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1886,(R u52 Z2660 52)⟩,⟨⟨Z516,Z3900,Z516,Z516⟩,Z1376,(R (R (R Z2141 u41 41) u44 44) u58 58),Z2841⟩,⟨⟨(R u7 Z695 7),Z3968,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1505 u62 62),Z2317,(R u128 Z3243 128)⟩⟩,⟨⟨⟨Z88,Z3495,Z88,Z88⟩,⟨Z991,Z4055,Z991,Z991⟩,Z1716,(R u128 Z2467 128)⟩,⟨⟨(R u65 Z402 65),Z3742,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1196,Z4125,Z1196,Z1196⟩,(R u70 Z1946 70),Z2736⟩,⟨⟨Z564,Z3917,Z564,Z564⟩,Z1393,(R (R (R Z2191 u41 41) u44 44) u59 59),(R u52 Z2878 52)⟩,⟨⟨Z749,Z3986,Z749,Z749⟩,(R u126 Z1525 126),Z2356,(R u128 Z3300 128)⟩⟩,⟨⟨⟨Z190,Z3570,Z190,Z190⟩,⟨(R (R Z1051 u69 69) u81 81),Z4072,(R (R Z1051 u69 69) u81 81),(R (R Z1051 u69 69) u81 81)⟩,Z1769,(R (R Z2588 u116 116) u122 122)⟩,⟨⟨Z448,Z3799,Z448,Z448⟩,⟨(R (R Z1291 u25 25) u58 58),Z4143,(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,(R u71 Z1994 71),(R u126 Z2784 126)⟩,⟨⟨Z610,Z3933,Z610,Z610⟩,Z1416,Z2250,(R u121 Z3028 121)⟩,⟨⟨(R u1 Z795 1),Z4002,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1562,Z2377,Z3328⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3621,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u70 Z1103 70),Z4090,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1829,(R Z2643 u116 116)⟩,⟨⟨Z478,Z3862,Z478,Z478⟩,⟨(R (R Z1344 u25 25) u59 59),Z4164,(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,Z2043,Z2809⟩,⟨⟨(R u6 Z653 6),Z3952,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1462,Z2266,(R u61 (R u57 Z3116 57) 61)⟩,⟨⟨(R Z894 u81 81),Z4020,(R Z894 u81 81),(R Z894 u81 81)⟩,Z1583,Z2409,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3434,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z951,Z4042,Z951,Z951⟩,Z1634,Z2433⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3710,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u71 Z1155 71),Z4112,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1905,(R u52 Z2664 52)⟩,⟨⟨Z525,Z3904,Z525,Z525⟩,Z1380,Z2148,Z2846⟩,⟨⟨(R u71 Z717 71),Z3972,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1510,(R Z2327 u125 125),(R u128 Z3247 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3505,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1000 u116 116),Z4059,(R Z1000 u116 116),(R Z1000 u116 116)⟩,Z1736,(R u128 Z2480 128)⟩,⟨⟨(R u65 Z409 65),Z3758,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨Z1210,Z4129,Z1210,Z1210⟩,(R u70 Z1951 70),(R Z2747 u125 125)⟩,⟨⟨Z574,Z3921,Z574,Z574⟩,Z1403,(R (R Z2195 u44 44) u59 59),(R u128 Z2899 128)⟩,⟨⟨Z758,Z3990,Z758,Z758⟩,Z1535,Z2360,(R u128 (R u126 Z3304 126) 128)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3577,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u6 Z1069 6),Z4077,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1780,(R (R Z2593 u116 116) u122 122)⟩,⟨⟨Z454,Z3823,Z454,Z454⟩,⟨Z1297,Z4148,Z1297,Z1297⟩,(R u71 Z2002 71),(R u126 Z2788 126)⟩,⟨⟨Z618,Z3940,Z618,Z618⟩,Z1421,Z2254,(R u121 Z3038 121)⟩,⟨⟨Z847,Z4006,Z847,Z847⟩,Z1566,Z2385,Z3339⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3641,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u7 Z1118 7),Z4094,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1846 u116 116),(R u52 Z2648 52)⟩,⟨⟨Z490,Z3868,Z490,Z490⟩,(R (R Z1348 u25 25) u59 59),Z2061,Z2817⟩,⟨⟨(R u70 Z668 70),Z3956,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1471,Z2270,(R u61 (R u57 Z3123 57) 61)⟩,⟨⟨Z902,Z4025,Z902,Z902⟩,Z1587,Z2413,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3443,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u52 Z961 52),Z4047,(R u52 Z961 52),(R u52 Z961 52)⟩,(R (R Z1661 u41 41) u49 49),Z2444⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3716,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1172,Z4116,Z1172,Z1172⟩,(R u6 Z1920 6),(R u52 Z2671 52)⟩,⟨⟨(R Z550 u44 44),Z3908,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1385,Z2161,Z2855⟩,⟨⟨(R u71 Z726 71),Z3978,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u126 Z1514 126),Z2331,(R u128 (R u126 Z3292 126) 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3545,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1004,Z4064,Z1004,Z1004⟩,(R Z1744 u97 97),(R u121 Z2525 121)⟩,⟨⟨Z421,Z3762,Z421,Z421⟩,⟨(R u121 Z1249 121),Z4134,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u7 Z1967 7),(R Z2752 u125 125)⟩,⟨⟨Z578,Z3925,Z578,Z578⟩,Z1408,Z2204,(R u121 Z2937 121)⟩,⟨⟨Z777,Z3994,Z777,Z777⟩,Z1539,(R u126 Z2365 126),(R u128 Z3310 128)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3602,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u70 Z1089 70),Z4081,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1798 u97 97),(R (R Z2620 u49 49) u59 59)⟩,⟨⟨Z463,Z3830,Z463,Z463⟩,⟨Z1312,Z4153,Z1312,Z1312⟩,Z2011,(R u126 Z2793 126)⟩,⟨⟨(R Z627 u69 69),Z3944,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1426,Z2258,Z3050⟩,⟨⟨Z860,Z4010,Z860,Z860⟩,Z1572,Z2389,Z3353⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3647,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u7 Z1127 7),Z4098,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1850 u116 116),(R u52 Z2652 52)⟩,⟨⟨Z501,Z3882,Z501,Z501⟩,Z1365,(R u121 Z2100 121),Z2829⟩,⟨⟨(R u70 Z676 70),Z3960,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1479 u125 125),Z2275,(R u128 (R u126 Z3200 126) 128)⟩,⟨⟨Z913,Z4029,Z913,Z913⟩,(R Z1609 u64 64),Z2418,Z3410⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3473,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z980,Z4051,Z980,Z980⟩,Z1701,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u1 Z379 1),Z3722,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1186,Z4120,Z1186,Z1186⟩,(R u70 Z1938 70),(R Z2723 u49 49)⟩,⟨⟨Z560,Z3912,Z560,Z560⟩,Z1389,(R Z2168 u122 122),Z2859⟩,⟨⟨(R u71 Z732 71),Z3982,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1519,Z2340,(R u128 Z3296 128)⟩⟩,⟨⟨⟨Z164,Z3563,Z164,Z164⟩,⟨Z1032,Z4068,Z1032,Z1032⟩,Z1754,(R (R Z2566 u49 49) u58 58)⟩,⟨⟨Z437,Z3784,Z437,Z437⟩,⟨(R u121 Z1261 121),Z4139,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u7 Z1978 7),Z2780⟩,⟨⟨(R Z602 u5 5),Z3929,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1412,Z2219,(R u121 Z2944 121)⟩,⟨⟨Z787,Z3998,Z787,Z787⟩,Z1544,(R u126 Z2369 126),Z3319⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3616,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u70 Z1097 70),Z4085,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u52 Z1811 52),Z2638⟩,⟨⟨Z472,Z3858,Z472,Z472⟩,⟨(R Z1320 u122 122),Z4158,(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z2025,Z2802⟩,⟨⟨(R u6 Z644 6),Z3948,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1456,Z2262,(R u128 Z3085 128)⟩,⟨⟨Z884,Z4016,Z884,Z884⟩,Z1578,Z2394,Z3372⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3661,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u71 Z1139 71),Z4103,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1874 u5 5),(R u52 Z2656 52)⟩,⟨⟨Z507,Z3886,Z507,Z507⟩,Z1372,Z2117,Z2836⟩,⟨⟨Z686,Z3964,Z686,Z686⟩,Z1483,Z2306,(R u61 Z3226 61)⟩,⟨⟨Z929,Z4034,Z929,Z929⟩,(R u128 Z1617 128),Z2422,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3430,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z947 u81 81),Z4039,(R Z947 u81 81),(R Z947 u81 81)⟩,Z1627,Z2430⟩,⟨⟨Z315,Z3696,Z315,Z315⟩,⟨(R u71 Z1150 71),Z4108,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1892,(R u52 Z2661 52)⟩,⟨⟨Z519,Z3901,Z519,Z519⟩,Z1377,(R (R Z2142 u41 41) u58 58),Z2843⟩,⟨⟨(R u7 Z703 7),Z3969,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1506 u62 62),(R Z2323 u125 125),(R u128 Z3244 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3498,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z994,Z4056,Z994,Z994⟩,Z1730,(R u128 Z2469 128)⟩,⟨⟨(R u65 Z403 65),Z3746,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨Z1200,Z4126,Z1200,Z1200⟩,(R u70 Z1947 70),Z2739⟩,⟨⟨Z567,Z3918,Z567,Z567⟩,Z1394,(R (R Z2192 u41 41) u44 44),(R Z2883 u64 64)⟩,⟨⟨Z751,Z3987,Z751,Z751⟩,(R u126 Z1526 126),Z2357,(R u128 (R u126 Z3301 126) 128)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3572,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R (R Z1053 u69 69) u81 81),Z4073,(R (R Z1053 u69 69) u81 81),(R (R Z1053 u69 69) u81 81)⟩,Z1772,(R (R Z2589 u116 116) u122 122)⟩,⟨⟨Z450,Z3803,Z450,Z450⟩,⟨(R (R Z1292 u25 25) u58 58),Z4144,(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,(R u71 Z1997 71),Z2785⟩,⟨⟨Z612,Z3934,Z612,Z612⟩,Z1417,Z2251,(R u121 Z3029 121)⟩,⟨⟨(R u1 Z798 1),Z4003,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1563,Z2382,Z3331⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3627,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1105,Z4091,Z1105,Z1105⟩,Z1830,(R Z2644 u116 116)⟩,⟨⟨Z480,Z3863,Z480,Z480⟩,⟨(R (R Z1345 u25 25) u59 59),Z4166,(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,Z2049,Z2810⟩,⟨⟨(R u70 Z661 70),Z3953,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1465,Z2267,(R u61 (R u57 Z3117 57) 61)⟩,⟨⟨(R Z896 u81 81),Z4021,(R Z896 u81 81),(R Z896 u81 81)⟩,Z1584,Z2410,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3437,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z952,Z4043,Z952,Z952⟩,(R u1 Z1644 1),Z2434⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3712,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u71 Z1156 71),Z4113,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u6 Z1909 6),(R u52 Z2665 52)⟩,⟨⟨Z526,Z3905,Z526,Z526⟩,Z1381,Z2154,Z2847⟩,⟨⟨(R u71 Z720 71),Z3973,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u126 Z1511 126),(R Z2328 u125 125),Z3257⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3510,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1001 u116 116),Z4060,(R Z1001 u116 116),(R Z1001 u116 116)⟩,(R Z1741 u97 97),Z2483⟩,⟨⟨(R u65 Z411 65),Z3759,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1212,Z4131,Z1212,Z1212⟩,Z1952,(R Z2748 u125 125)⟩,⟨⟨Z575,Z3922,Z575,Z575⟩,Z1404,Z2198,(R u128 Z2900 128)⟩,⟨⟨Z760,Z3991,Z760,Z760⟩,Z1536,(R u126 Z2361 126),(R u128 (R u126 Z3305 126) 128)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3578,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u6 Z1071 6),Z4078,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1789,Z2594⟩,⟨⟨Z457,Z3824,Z457,Z457⟩,⟨Z1301,Z4149,Z1301,Z1301⟩,(R u71 Z2003 71),(R u126 Z2790 126)⟩,⟨⟨Z619,Z3941,Z619,Z619⟩,Z1422,Z2255,(R u121 Z3039 121)⟩,⟨⟨Z850,Z4007,Z850,Z850⟩,Z1567,Z2386,Z3341⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3642,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u7 Z1120 7),Z4095,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1847,(R u52 Z2649 52)⟩,⟨⟨Z493,Z3875,Z493,Z493⟩,Z1351,Z2062,Z2818⟩,⟨⟨(R u70 Z670 70),Z3957,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1476 u125 125),Z2271,(R u61 (R u57 Z3124 57) 61)⟩,⟨⟨Z903,Z4026,Z903,Z903⟩,Z1590,Z2414,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3446,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u52 Z967 52),Z4048,(R u52 Z967 52),(R u52 Z967 52)⟩,Z1693,Z2450⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3718,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1174,Z4117,Z1174,Z1174⟩,(R u6 Z1923 6),(R u52 Z2673 52)⟩,⟨⟨(R Z551 u44 44),Z3909,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1386,(R Z2164 u122 122),Z2856⟩,⟨⟨(R u71 Z727 71),Z3979,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u126 Z1516 126),Z2333,(R u128 (R u126 Z3293 126) 128)⟩⟩,⟨⟨⟨Z141,Z3546,Z141,Z141⟩,⟨Z1011,Z4065,Z1011,Z1011⟩,Z1746,(R (R Z2537 u81 81) u97 97)⟩,⟨⟨Z431,Z3763,Z431,Z431⟩,⟨(R u121 Z1252 121),Z4135,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u7 Z1971 7),Z2753⟩,⟨⟨Z579,Z3926,Z579,Z579⟩,Z1409,Z2214,(R u121 Z2938 121)⟩,⟨⟨Z778,Z3995,Z778,Z778⟩,Z1540,Z2366,(R u128 Z3315 128)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3613,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u70 Z1091 70),Z4082,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1799,Z2632⟩,⟨⟨Z466,Z3831,Z466,Z466⟩,⟨(R Z1317 u122 122),Z4154,(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z2016,(R u126 Z2794 126)⟩,⟨⟨(R Z628 u69 69),Z3945,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1427,Z2259,Z3052⟩,⟨⟨Z863,Z4013,Z863,Z863⟩,Z1573,Z2390,Z3355⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3651,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u7 Z1129 7),Z4099,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1851 u116 116),(R u52 Z2653 52)⟩,⟨⟨Z503,Z3883,Z503,Z503⟩,Z1369,(R u121 Z2102 121),Z2833⟩,⟨⟨(R u70 Z677 70),Z3961,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1480 u125 125),Z2276,(R u126 (R (R Z3209 u122 122) u125 125) 126)⟩,⟨⟨Z916,Z4031,Z916,Z916⟩,(R Z1610 u64 64),Z2419,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3477,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z983,Z4052,Z983,Z983⟩,Z1704,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3724,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨Z1190,Z4122,Z1190,Z1190⟩,(R u70 Z1940 70),Z2729⟩,⟨⟨Z561,Z3913,Z561,Z561⟩,Z1390,(R Z2169 u122 122),(R u52 Z2865 52)⟩,⟨⟨Z735,Z3983,Z735,Z735⟩,(R u126 Z1520 126),Z2342,(R u128 Z3297 128)⟩⟩,⟨⟨⟨Z187,Z3564,Z187,Z187⟩,⟨Z1034,Z4069,Z1034,Z1034⟩,Z1757,Z2573⟩,⟨⟨Z440,Z3787,Z440,Z440⟩,⟨(R Z1263 u81 81),Z4140,(R Z1263 u81 81),(R Z1263 u81 81)⟩,(R u71 Z1988 71),(R u126 Z2781 126)⟩,⟨⟨(R Z604 u5 5),Z3930,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1413,Z2220,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨Z789,Z3999,Z789,Z789⟩,Z1547,(R u126 Z2371 126),Z3320⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3618,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u70 Z1099 70),Z4086,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1821 u44 44),Z2639⟩,⟨⟨Z473,Z3859,Z473,Z473⟩,⟨(R Z1321 u122 122),Z4159,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z2028,Z2806⟩,⟨⟨(R u6 Z648 6),Z3949,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1457,Z2263,Z3088⟩,⟨⟨Z886,Z4017,Z886,Z886⟩,Z1579,Z2395,Z3373⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3663,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u71 Z1142 71),Z4104,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1875 u5 5),(R u52 Z2657 52)⟩,⟨⟨Z510,Z3896,Z510,Z510⟩,Z1373,Z2135,Z2837⟩,⟨⟨(R u7 Z688 7),Z3965,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1487,Z2307,(R u61 Z3227 61)⟩,⟨⟨Z931,Z4035,Z931,Z931⟩,(R u128 Z1620 128),Z2424,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3432,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z948 u81 81),Z4040,(R Z948 u81 81),(R Z948 u81 81)⟩,(R u128 Z1628 128),Z2431⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3707,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u71 Z1152 71),Z4109,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R (R Z1900 u69 69) u97 97),(R u52 Z2662 52)⟩,⟨⟨Z521,Z3902,Z521,Z521⟩,Z1378,(R (R Z2143 u44 44) u58 58),Z2844⟩,⟨⟨(R u7 Z706 7),Z3970,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1508,(R Z2325 u125 125),(R u128 Z3245 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3500,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z998,Z4057,Z998,Z998⟩,Z1731,(R u128 Z2473 128)⟩,⟨⟨(R u65 Z405 65),Z3749,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1202,Z4127,Z1202,Z1202⟩,(R u70 Z1949 70),Z2742⟩,⟨⟨Z568,Z3919,Z568,Z568⟩,Z1395,(R (R (R Z2193 u41 41) u44 44) u59 59),(R u128 Z2887 128)⟩,⟨⟨Z752,Z3988,Z752,Z752⟩,Z1528,(R u126 Z2358 126),(R u128 (R u126 Z3302 126) 128)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3574,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1057,Z4074,Z1057,Z1057⟩,Z1777,(R (R Z2591 u116 116) u122 122)⟩,⟨⟨Z451,Z3805,Z451,Z451⟩,⟨(R (R Z1293 u25 25) u58 58),Z4146,(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,(R u71 Z1999 71),Z2786⟩,⟨⟨Z613,Z3937,Z613,Z613⟩,Z1418,Z2252,(R u121 Z3036 121)⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z4004,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1564,Z2383,Z3333⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3632,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1110,Z4092,Z1110,Z1110⟩,Z1832,(R Z2645 u116 116)⟩,⟨⟨Z481,Z3864,Z481,Z481⟩,(R (R Z1346 u25 25) u59 59),Z2054,Z2811⟩,⟨⟨(R u70 Z664 70),Z3954,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1466,Z2268,(R u61 (R u57 Z3118 57) 61)⟩,⟨⟨Z898,Z4023,Z898,Z898⟩,Z1585,Z2411,Z3382⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3439,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z957,Z4044,Z957,Z957⟩,(R u1 Z1647 1),Z2435⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3713,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1158,Z4114,Z1158,Z1158⟩,(R u6 Z1912 6),(R u52 Z2666 52)⟩,⟨⟨Z527,Z3906,Z527,Z527⟩,Z1382,Z2156,Z2849⟩,⟨⟨(R u71 Z721 71),Z3974,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1512,Z2329,(R Z3263 u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3519,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1002 u116 116),Z4062,(R Z1002 u116 116),(R Z1002 u116 116)⟩,(R Z1742 u97 97),(R u121 Z2516 121)⟩,⟨⟨(R u65 Z412 65),Z3760,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨Z1213,Z4132,Z1213,Z1213⟩,Z1958,(R Z2750 u125 125)⟩,⟨⟨Z576,Z3923,Z576,Z576⟩,Z1405,Z2201,(R Z2908 u116 116)⟩,⟨⟨Z761,Z3992,Z761,Z761⟩,Z1537,Z2362,(R u128 (R u126 Z3306 126) 128)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3579,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u6 Z1074 6),Z4079,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R Z1794 u97 97),(R u52 Z2604 52)⟩,⟨⟨Z459,Z3825,Z459,Z459⟩,⟨Z1306,Z4150,Z1306,Z1306⟩,(R u71 Z2004 71),Z2791⟩,⟨⟨Z622,Z3942,Z622,Z622⟩,Z1423,Z2256,(R u121 Z3040 121)⟩,⟨⟨Z854,Z4008,Z854,Z854⟩,Z1570,Z2387,Z3351⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3644,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u7 Z1122 7),Z4096,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1848 u116 116),(R u52 Z2650 52)⟩,⟨⟨Z495,Z3880,Z495,Z495⟩,Z1354,(R u121 Z2093 121),Z2823⟩,⟨⟨(R u70 Z673 70),Z3958,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1477 u125 125),Z2272,(R u128 (R u126 Z3198 126) 128)⟩,⟨⟨Z907,Z4027,Z907,Z907⟩,Z1595,Z2415,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3469,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z972,Z4049,Z972,Z972⟩,Z1696,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z368,Z3719,Z368,Z368⟩,⟨Z1178,Z4118,Z1178,Z1178⟩,Z1926,Z2700⟩,⟨⟨(R Z552 u44 44),Z3910,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1387,(R Z2166 u122 122),Z2857⟩,⟨⟨(R u71 Z729 71),Z3980,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u126 Z1517 126),Z2334,(R u128 (R u126 Z3294 126) 128)⟩⟩,⟨⟨⟨Z161,Z3547,Z161,Z161⟩,⟨Z1017,Z4066,Z1017,Z1017⟩,Z1748,Z2541⟩,⟨⟨Z433,Z3764,Z433,Z433⟩,⟨(R u121 Z1255 121),Z4136,(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R u7 Z1976 7),Z2754⟩,⟨⟨Z580,Z3927,Z580,Z580⟩,Z1410,Z2217,(R u121 Z2942 121)⟩,⟨⟨Z784,Z3996,Z784,Z784⟩,Z1541,(R u126 Z2367 126),Z3317⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3614,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u70 Z1093 70),Z4083,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1800,Z2633⟩,⟨⟨Z468,Z3832,Z468,Z468⟩,⟨(R Z1318 u122 122),Z4155,(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z2019,(R u126 Z2796 126)⟩,⟨⟨(R Z630 u69 69),Z3946,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1428,Z2260,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z868,Z4014,Z868,Z868⟩,Z1575,Z2392,Z3357⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3652,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u7 Z1130 7),Z4101,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1852,(R u52 Z2654 52)⟩,⟨⟨Z504,Z3884,Z504,Z504⟩,Z1370,(R u121 Z2106 121),Z2834⟩,⟨⟨(R u70 Z679 70),Z3962,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1481,(R Z2298 u41 41),Z3211⟩,⟨⟨Z919,Z4032,Z919,Z919⟩,(R Z1612 u64 64),Z2420,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3479,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z985,Z4053,Z985,Z985⟩,Z1707,Z2462⟩,⟨⟨(R u65 Z396 65),Z3733,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1191,Z4123,Z1191,Z1191⟩,(R u70 Z1941 70),Z2730⟩,⟨⟨Z562,Z3914,Z562,Z562⟩,Z1391,Z2170,Z2869⟩,⟨⟨Z739,Z3984,Z739,Z739⟩,(R u126 Z1522 126),(R Z2353 u62 62),(R u128 Z3298 128)⟩⟩,⟨⟨⟨Z188,Z3566,Z188,Z188⟩,⟨Z1039,Z4070,Z1039,Z1039⟩,Z1760,Z2577⟩,⟨⟨Z442,Z3789,Z442,Z442⟩,⟨Z1269,Z4141,Z1269,Z1269⟩,(R u71 Z1991 71),Z2782⟩,⟨⟨Z607,Z3931,Z607,Z607⟩,Z1414,Z2221,(R u121 Z3026 121)⟩,⟨⟨Z790,Z4000,Z790,Z790⟩,Z1552,(R u126 Z2372 126),Z3321⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3619,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u70 Z1100 70),Z4087,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1826,(R Z2641 u116 116)⟩,⟨⟨Z474,Z3860,Z474,Z474⟩,⟨Z1322,Z4161,Z1322,Z1322⟩,Z2034,Z2807⟩,⟨⟨(R u6 Z650 6),Z3950,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1459,Z2264,(R u128 Z3097 128)⟩,⟨⟨Z889,Z4018,Z889,Z889⟩,Z1581,Z2399,Z3375⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3674,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u71 Z1144 71),Z4105,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1880,(R u52 Z2658 52)⟩,⟨⟨Z512,Z3897,Z512,Z512⟩,Z1374,(R (R (R Z2138 u41 41) u44 44) u58 58),Z2838⟩,⟨⟨(R u7 Z691 7),Z3966,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1492,Z2309,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z933,Z4036,Z933,Z933⟩,(R u128 Z1622 128),Z2425,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3433,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z950 u81 81),Z4041,(R Z950 u81 81),(R Z950 u81 81)⟩,(R u128 Z1629 128),Z2432⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3708,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u71 Z1153 71),Z4110,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R (R Z1901 u69 69) u97 97),(R u52 Z2663 52)⟩,⟨⟨Z522,Z3903,Z522,Z522⟩,Z1379,Z2145,Z2845⟩,⟨⟨(R u71 Z714 71),Z3971,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1509,(R Z2326 u125 125),(R u128 Z3246 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3501,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z999 u116 116),Z4058,(R Z999 u116 116),(R Z999 u116 116)⟩,Z1733,(R u128 Z2478 128)⟩,⟨⟨(R u65 Z408 65),Z3756,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1207,Z4128,Z1207,Z1207⟩,(R u70 Z1950 70),Z2745⟩,⟨⟨Z569,Z3920,Z569,Z569⟩,Z1402,(R (R (R Z2194 u41 41) u44 44) u59 59),(R u128 Z2894 128)⟩,⟨⟨Z755,Z3989,Z755,Z755⟩,Z1534,Z2359,(R u128 (R u126 Z3303 126) 128)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3575,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u6 Z1060 6),Z4076,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1778,(R Z2592 u122 122)⟩,⟨⟨Z453,Z3820,Z453,Z453⟩,⟨(R Z1295 u58 58),Z4147,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u71 Z2000 71),(R u126 Z2787 126)⟩,⟨⟨Z616,Z3938,Z616,Z616⟩,Z1419,Z2253,(R u121 Z3037 121)⟩,⟨⟨Z845,Z4005,Z845,Z845⟩,Z1565,Z2384,Z3337⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3639,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u7 Z1116 7),Z4093,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1834,Z2646⟩,⟨⟨Z484,Z3866,Z484,Z484⟩,(R Z1347 u59 59),Z2059,Z2814⟩,⟨⟨(R u70 Z667 70),Z3955,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1468,Z2269,(R u61 (R u57 Z3122 57) 61)⟩,⟨⟨Z900,Z4024,Z900,Z900⟩,Z1586,Z2412,Z3384⟩⟩⟩,⟨⟨⟨⟨Z35,Z3441,Z35,Z35⟩,⟨(R u52 Z958 52),Z4045,(R u52 Z958 52),(R u52 Z958 52)⟩,(R u1 Z1653 1),Z2439⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3715,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1163,Z4115,Z1163,Z1163⟩,(R u6 Z1918 6),(R u52 Z2667 52)⟩,⟨⟨Z528,Z3907,Z528,Z528⟩,Z1384,Z2158,Z2850⟩,⟨⟨(R u71 Z723 71),Z3977,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1513,Z2330,(R u128 (R u126 Z3291 126) 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3540,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1003 u116 116),Z4063,(R Z1003 u116 116),(R Z1003 u116 116)⟩,(R Z1743 u97 97),(R u121 Z2519 121)⟩,⟨⟨Z417,Z3761,Z417,Z417⟩,⟨(R u121 Z1246 121),Z4133,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R u7 Z1965 7),(R Z2751 u125 125)⟩,⟨⟨Z577,Z3924,Z577,Z577⟩,Z1406,Z2203,(R u121 Z2936 121)⟩,⟨⟨Z771,Z3993,Z771,Z771⟩,Z1538,(R u126 Z2363 126),(R u128 Z3307 128)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3591,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u70 Z1086 70),Z4080,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1795 u97 97),Z2613⟩,⟨⟨Z460,Z3829,Z460,Z460⟩,⟨Z1307,Z4152,Z1307,Z1307⟩,Z2005,Z2792⟩,⟨⟨Z625,Z3943,Z625,Z625⟩,Z1424,Z2257,(R u121 Z3041 121)⟩,⟨⟨Z856,Z4009,Z856,Z856⟩,Z1571,Z2388,Z3352⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3645,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u7 Z1126 7),Z4097,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1849 u116 116),(R u52 Z2651 52)⟩,⟨⟨Z496,Z3881,Z496,Z496⟩,Z1360,(R u121 Z2096 121),Z2824⟩,⟨⟨(R u70 Z674 70),Z3959,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1478 u125 125),Z2274,(R u128 (R u126 Z3199 126) 128)⟩,⟨⟨Z909,Z4028,Z909,Z909⟩,Z1601,Z2416,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3472,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z979,Z4050,Z979,Z979⟩,Z1698,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R u1 Z370 1),Z3721,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1181,Z4119,Z1181,Z1181⟩,(R u70 Z1935 70),(R u61 Z2709 61)⟩,⟨⟨(R Z553 u44 44),Z3911,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1388,(R Z2167 u122 122),Z2858⟩,⟨⟨(R u71 Z730 71),Z3981,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1518,Z2336,(R u128 Z3295 128)⟩⟩,⟨⟨⟨Z162,Z3550,Z162,Z162⟩,⟨(R Z1028 u5 5),Z4067,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1751,(R u52 Z2557 52)⟩,⟨⟨Z434,Z3776,Z434,Z434⟩,⟨(R u121 Z1258 121),Z4137,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R u7 Z1977 7),Z2756⟩,⟨⟨(R Z601 u5 5),Z3928,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1411,Z2218,(R u121 Z2943 121)⟩,⟨⟨Z786,Z3997,Z786,Z786⟩,Z1543,Z2368,Z3318⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3615,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u70 Z1095 70),Z4084,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u52 Z1809 52),Z2636⟩,⟨⟨Z469,Z3854,Z469,Z469⟩,⟨(R Z1319 u122 122),Z4157,(R Z1319 u122 122),(R Z1319 u122 122)⟩,Z2022,(R u126 Z2797 126)⟩,⟨⟨Z633,Z3947,Z633,Z633⟩,(R Z1449 u25 25),Z2261,(R u128 Z3084 128)⟩,⟨⟨Z882,Z4015,Z882,Z882⟩,Z1576,Z2393,Z3359⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3656,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1132,Z4102,Z1132,Z1132⟩,Z1858,(R u52 Z2655 52)⟩,⟨⟨Z506,Z3885,Z506,Z506⟩,Z1371,(R u121 Z2109 121),Z2835⟩,⟨⟨Z682,Z3963,Z682,Z682⟩,Z1482,Z2304,(R u61 Z3225 61)⟩,⟨⟨Z921,Z4033,Z921,Z921⟩,(R Z1613 u64 64),Z2421,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3491,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z988,Z4054,Z988,Z988⟩,Z1710,(R u128 Z2464 128)⟩,⟨⟨(R u65 Z399 65),Z3735,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1194,Z4124,Z1194,Z1194⟩,(R u70 Z1944 70),Z2733⟩,⟨⟨Z563,Z3916,Z563,Z563⟩,Z1392,Z2188,Z2875⟩,⟨⟨Z746,Z3985,Z746,Z746⟩,(R u126 Z1523 126),(R Z2354 u62 62),(R u128 Z3299 128)⟩⟩,⟨⟨⟨Z189,Z3569,Z189,Z189⟩,⟨Z1045,Z4071,Z1045,Z1045⟩,Z1763,Z2586⟩,⟨⟨Z443,Z3794,Z443,Z443⟩,⟨Z1286,Z4142,Z1286,Z1286⟩,(R u71 Z1993 71),Z2783⟩,⟨⟨Z609,Z3932,Z609,Z609⟩,Z1415,Z2222,(R u121 Z3027 121)⟩,⟨⟨Z791,Z4001,Z791,Z791⟩,Z1561,(R u126 Z2374 126),Z3327⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3620,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u70 Z1102 70),Z4089,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1827,(R Z2642 u116 116)⟩,⟨⟨Z477,Z3861,Z477,Z477⟩,⟨Z1339,Z4162,Z1339,Z1339⟩,Z2042,Z2808⟩,⟨⟨(R u6 Z651 6),Z3951,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1460,Z2265,(R (R Z3102 u116 116) u122 122)⟩,⟨⟨(R Z892 u81 81),Z4019,(R Z892 u81 81),(R Z892 u81 81)⟩,Z1582,Z2401,Z3376⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3689,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u71 Z1146 71),Z4106,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1881,(R u52 Z2659 52)⟩,⟨⟨Z513,Z3898,Z513,Z513⟩,Z1375,(R (R (R Z2140 u41 41) u44 44) u58 58),Z2839⟩,⟨⟨(R u7 Z694 7),Z3967,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1493,Z2311,(R u128 Z3242 128)⟩,⟨⟨Z942,Z4037,Z942,Z942⟩,(R u128 Z1623 128),Z2427,Z3425⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2158521 ok2158521)
